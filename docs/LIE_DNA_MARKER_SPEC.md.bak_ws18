# Characteristic-2 Lie Algebra DNA Marker Specification (`C2DNA`)

**Document ID**: `CF-WASM-DB-WORKSTREAM-6-SPEC`
**Target System**: `char2_lie_hunter` (`C2LIEDB2` Static Binary Catalog, CLI, REST API, and Web Studio)
**Module**: `src/lie_dna_marker.rs`
**Engineering Constraints**: 100% pure `std` Rust, `0` external crates, `0` floating-point instructions, `#![deny(warnings)]`, pure 7-bit ASCII.

## 1. Purpose & Mathematical Guarantee

In characteristic $p = 2$, classical Killing-Cartan invariants frequently collapse: the Killing form $\kappa(x, y) = \mathrm{Tr}(\mathrm{ad}(x)\mathrm{ad}(y))$ vanishes identically on $\mathfrak{psl}_m(\mathbb{F}_2)$, outer derivations proliferate ($\mathrm{Der}(\mathfrak{g}) \supsetneq \mathrm{ad}(\mathfrak{g})$), non-restricted $[2]$-envelopes ($\mathfrak{g}_{[2]} \supsetneq \mathfrak{g}$) separate indigenous characteristic-2 families from restricted cores, and Galois/Steinberg twists match on geometric ranks while diverging in $\mathbb{F}_2$-toral geometry.

Think of `C2DNA` like a biological barcode for an algebraic structure: even if two researchers write down the exact same Lie algebra using completely scrambled coordinate bases, its `C2DNA` sequence stays bit-for-bit identical. Conversely, if an algebra undergoes a specific structural change (such as a Galois twist or a carry-diagonalized deformation), only the specific functional "genes" (exons) governing those properties mutate while the remaining exons stay conserved.

**Theorem 1.1 (Strict Basis-Invariance).** Let $\mathfrak{g}, \mathfrak{g}'$ be finite-dimensional characteristic-2 Lie algebras (or $\mathbb{Z}_2$-graded Lie superalgebras with odd squaring $s: \mathfrak{g}_{\bar{1}} \to \mathfrak{g}_{\bar{0}}$) related by an invertible graded linear isomorphism $P \in \mathrm{GL}(\mathfrak{g})$. Because every input field in `LieInvariantProfile` is defined via coordinate-free subspace dimensions, operator-algebra rank cascades ($\mathrm{SqSpan}^k(\mathrm{ad}(\mathfrak{g}))$), Weisfeiler filtration depths, characteristic-polynomial polarizations, radical Arf invariants, and maximal $[2]$-torus root-space nilpotency, we have:

$$\mathrm{encode\_lie\_dna}(\mathfrak{g}) = \mathrm{encode\_lie\_dna}(P \cdot \mathfrak{g})$$

across `dna_accession`, `dna_sequence_64`, `dna_packed_128`, and `dna_hash64`.

## 2. Canonical Human-Scannable Accession Tag (`dna_accession`)

Every structure receives a deterministic, printable 7-bit ASCII accession string:

- **Ordinary Characteristic-2 Lie Algebra (`C2L`)**:
  `C2L-D0014-G1-M06-T020.017-<64-BASE-ACGT-SEQUENCE>-<HEX8>`
- **`Z_2`-Graded Characteristic-2 Lie Superalgebra (`C2S`)**:
  `C2S-D0030(14|16)-G1-M10-T032.030-<64-BASE-ACGT-SEQUENCE>-<HEX8>`

| Segment | Syntax | Mathematical Definition |
| :--- | :--- | :--- |
| Kingdom / Phylum | `C2L` or `C2S` | `C2L` when odd sector $d_1 = 0$; `C2S` when $d = d_0 + d_1$ with $d_1 > 0$ and squaring $s: \mathfrak{g}_{\bar{1}} \to \mathfrak{g}_{\bar{0}}$. |
| Chromosome / Dimension | `D0003`..`D4096` or `D0030(14\|16)` | Zero-padded $\mathbb{F}_2$-dimension $d$ (plus explicit even/odd grading $(d_0 \mid d_1)$ for superalgebras). |
| Centroid Ploidy | `G1`..`G9` (`G{r}`) | $r = \dim_{\mathbb{F}_2} \Gamma(\mathfrak{g})$ where $\Gamma(\mathfrak{g}) = \mathrm{End}_{\mathrm{ad}(\mathfrak{g})}(\mathfrak{g})$ ($\Gamma \cong \mathbb{F}_{2^r}$ on simple algebras). |
| Mechanism Locus | `M01`..`M12` | Deterministic 12-locus structural classification (inferred automatically from invariants when omitted). |
| Tower / Envelope Pair | `T{:03}.{:03}` | Full derivation and $[2]$-closure dimensions $(\dim \mathrm{Der}(\mathfrak{g}), \dim \mathfrak{g}_{[2]})$, immediately exposing envelope deltas $(\mathrm{Der} - d, 2\mathrm{Cl} - d)$ against `D{:04}` (e.g., Shen's $\mathfrak{gs}(2)$ at $d = 14$ has $\mathrm{Der} = 20, 2\mathrm{Cl} = 17 \implies \text{\texttt{T020.017}}$, deltas $(6, 3)$). |
| Structural Sequence | 64 chars in `A,C,G,T` | Eight 8-base (16-bit) functional exons unpacked MSB-first from `dna_packed_128`. |
| Allele Digest | `<HEX8>` | 8-character uppercase hex digest `((dna_hash64 >> 32) as u32) ^ (dna_hash64 as u32)`. |

### Twelve Canonical Mechanism Loci (`M01`..`M12`)

| Code | Enum Variant | Structural Scope |
| :--- | :--- | :--- |
| `M01` | `M01ClassicalChevalleySteinberg` | Split Chevalley and outer Steinberg simple algebras (`psl_m`, `psu_m`, `sp_2n`, `f4`, `e6`, `e7`, `e8`). |
| `M02` | `M02CartanVectorial` | Divided-power Cartan-type vectorial families (`W`, `S`, `H`, `K`). |
| `M03` | `M03ExceptionalMelikyanBrown` | Melikyan, Skryabin, Brown, Frank, and Ermolaev characteristic-2 exceptionals. |
| `M04` | `M04KaplanskyKawasumiBlock` | Kaplansky (`Kap_1`, `Kap_2`, `Kap_3`), Kawasumi, and Block group-form algebras. |
| `M05` | `M05AlternatingFormCore` | Undeformed alternating, orthogonal, and symplectic bilinear/quadratic form cores (`Alt_H`, `O_I'`). |
| `M06` | `M06BgllsIndigenousDesup` | Indigenous BGLLS desuperized & characteristic-2 algebras (`gs(2)`, `svect`, `vas`, `vle`, `kas`, `sle`, `kle`, `mb`, `wk(4)`). |
| `M07` | `M07CarryDiagDeformation` | Stage 16 `CarryDiag` semilinear carry-bit deformations of form/Kummer cores. |
| `M08` | `M08TypeIiiUnipotentJordan` | Stage 16A/16C Type-III unipotent-Jordan filtered algebras (`d = 2^k - 1`). |
| `M09` | `M09WeilGaloisDescent` | Scalar Weil restrictions $R_{\mathbb{F}_{2^r}/\mathbb{F}_2}(\mathfrak{g}_0)$ and twisted Galois descents. |
| `M10` | `M10IndigenousSuperalgebra` | Indigenous characteristic-2 simple $\mathbb{Z}_2$-graded Lie superalgebras (`C2S`). |
| `M11` | `M11NonSimpleExtension` | Certified `--allow-nonsimple` extensions, central/quotient structures, and semidirect products. |
| `M12` | `M12DeNovoEmpirical` | De-novo simple discoveries whose invariant tuple lies outside `M01`..`M10`. |

## 3. Binary Packing & 8-Exon Bit Architecture (`dna_packed_128: [u8; 16]`)

Nucleotides use canonical 2-bit big-endian encoding within each byte:

- `00` (`0`) $\leftrightarrow$ `'A'`
- `01` (`1`) $\leftrightarrow$ `'C'`
- `10` (`2`) $\leftrightarrow$ `'G'`
- `11` (`3`) $\leftrightarrow$ `'T'`

Each Exon $e \in \{1,\dots,8\}$ is an exact `u16` word stored big-endian at `dna_packed_128[2*(e-1)..2*e]` and unpacked into `dna_sequence_64[8*(e-1)..8*e]`. All scaled ratios use strictly integer division `((val.min(d) as u64 * scale) / (d as u64)) as u16` (`0` floating-point instructions).

| Exon | Bases | Bit Layout inside `u16` (`bit 15` MSB .. `bit 0` LSB) | Algebraic Invariants Encoded |
| :--- | :--- | :--- | :--- |
| **Exon 1** | `0..7` | `[15..12]` $\lfloor\log_2 d\rfloor$; `[11..9]` $d \bmod 8$; `[8]` $(d+1 \text{ or } d+2) = 2^k$; `[7..6]` $\mathrm{popcnt}(d+1)-1$; `[5..4]` $\mathrm{popcnt}(d+2)-1$; `[3..0]` super $(1 \ll 3) \mid \lfloor 7 d_1 / d \rfloor$ (`0` on `C2L`) | Binary scale, Mersenne / Chevalley-core parity, popcount signature, and super grading ratio. |
| **Exon 2** | `8..15` | `[15..12]` $\min(r, 15)$; `[11..8]` $\min(\text{orbit}, 15)$; `[7..4]` `SteinbergTwist` (`0=Split`, `1=OuterSteinberg2`, `2=Triality3`, `3=ReeSuzuki`, `4=Weil`, `5=TwistedWeil`, `6=IndigenousDesup`); `[3..0]` centrality & $r$-parity | Centroid ploidy $r$, Galois orbit order, and split vs outer Steinberg / Weil tag. |
| **Exon 3** | `16..23` | `[15]` $(2\mathrm{Cl} == d)$; `[14]` $(\mathrm{Der} == d)$; `[13..7]` compressed $\mathrm{OutDer} = \mathrm{Der} - d$ (exact `0..63`, log-binned `64..127`); `[6..0]` compressed $2\mathrm{Cl} - d$ (exact `0..63`, log-binned `64..127`) | Outer derivation excess, $[2]$-closure excess, and restrictedness. |
| **Exon 4** | `24..31` | `[15..13]` stabilization index $s \in 0..7$; `[12]` $(\text{frob8}[7] == 0)$; `[11..9]` $\lfloor 7 f_0 / d \rfloor$; `[8..6]` $\lfloor 7 f_1 / d \rfloor$; `[5..3]` $\lfloor 7 f_2 / d \rfloor$; `[2..0]` $\lfloor 7 f_7 / d \rfloor$ | Normalized Frobenius semilinear squaring cascade `frob8`. |
| **Exon 5** | `32..39` | `[15..13]` Weisfeiler depth $- 1$; `[12]` contact-top flag ($w_{\text{last}} \in \{1, r\}$); `[11..8]` $\lfloor 15 w_0 / d \rfloor$; `[7..4]` $\lfloor 15 w_1 / d \rfloor$; `[3..0]` $\lfloor 15 \sum_{i \ge 2} w_i / d \rfloor$ | Weisfeiler maximal-subalgebra filtration depth and contraction ratios on `wp8`. |
| **Exon 6** | `40..47` | `[15]` $(\text{kill\_rk} > 0)$; `[14..12]` $\lfloor 7\,\text{kill\_rk}/d \rfloor$; `[11]` $(\text{minor2\_rk} > 0)$; `[10..8]` $\lfloor 7\,\text{minor2\_rk}/d \rfloor$; `[7]` `q2_rad0`; `[6..5]` radical code; `[4]` $(\text{e4\_rk} > 0)$; `[3..2]` $\lfloor 3\,\text{e4\_rk}/d \rfloor$; `[1..0]` `Arf(Q)` | Killing rank, degree-2 minor quadratic form & radical cleanliness, degree-4 characteristic rank, and `Arf(Q)`. |
| **Exon 7** | `48..55` | `[15..14]` `BorelTitsState` (`chev_split`); `[13..9]` $\min(\text{toral\_rank}, 31)$; `[8..5]` $\lfloor 15\,\text{engel\_corank}/d \rfloor$; `[4]` perfect lower-central flag; `[3..0]` `series8` digest | Borel-Tits root-space nilpotency (`chev_split`), $\mathbb{F}_2$-split toral rank, Engel corank, and `series8`. |
| **Exon 8** | `56..63` | 16-bit CCITT polynomial CRC (`0x1021`) XOR-folded with 64-bit FNV-1a + SplitMix64 `dna_hash64` over `"C2DNA_V2"` + full invariant tuple | Collision-free polymorphic allele checksum paired with `dna_hash64: u64`. |

## 4. Verified Comparative Alignment Benchmarks

1. **Shen's $\mathfrak{gs}(2)$ (`BGLLS-BASE-041`, $d = 14$) vs Kaplansky $\mathrm{Kap}_1(4) \cong H(4; \underline{1})^{(2)}$ ($d = 14$)**:
   - $\mathfrak{gs}(2) = F(\mathfrak{svect}_{1+u}(3))^{(1)}$ has $(\mathrm{Der}, 2\mathrm{Cl}) = (20, 17)$ (`T020.017`, non-restricted deltas $(6, 3)$, `M06`) and depth-2 Weisfeiler filtration `wp8 = [8, 6, 0, ...]`.
   - $\mathrm{Kap}_1(4)$ has $(\mathrm{Der}, 2\mathrm{Cl}) = (21, 14)$ (`T021.014`, restricted deltas $(7, 0)$, `M04`) and depth-1 filtration `wp8 = [14, 0, ...]`.
   - Alignment preserves **Exon 1** (`8/8` bases on `D0014`) while mutating sharply in **Exons 2, 3, 5, 7, and 8**, preventing any collapse with $\mathrm{Kap}_1(4)$ or $\mathfrak{psl}_4(\mathbb{F}_2)$.
2. **Chevalley $\mathfrak{psl}_5(\mathbb{F}_2)$ vs Steinberg Unitary $\mathfrak{psu}_5(\mathbb{F}_2)$ ($d = 24$)**:
   - Because $\mathfrak{psu}_5(\mathbb{F}_2) \otimes_{\mathbb{F}_2} \mathbb{F}_4 \cong \mathfrak{psl}_5(\mathbb{F}_4)$, Galois descent preserves $d = 24$, $\mathrm{Der} = 24$, $2\mathrm{Cl} = 24$, `frob8`, `wp8`, `kill_rk = 0`, `minor2_rk = 0`, `q2_rad0 = true`, and `e4_rk = 24`.
   - `dna_exon_alignment` proves `conserved_structural_exons == [1, 3, 4, 5, 6]` (`8/8` bases each) and `mutated_structural_exons == [2, 7]`, with **a single nucleotide point mutation (`A -> C`) at codon 2 of Exon 2** (Steinberg twist) plus the Borel-Tits / $\mathbb{F}_2$-split toral rank shift (`4 -> 2`) in **Exon 7**.
3. **Stage 16 `CarryDiag` Deformation vs Undeformed `Alt_H` Parent ($d = 63$)**:
   - `dna_exon_alignment` confirms `8/8` base conservation across **Exons 1, 2, and 3** (and Exons 6-7) while pinpointing structural mutations strictly in **Exon 4 (`frob8`) and Exon 5 (`wp8`)**.

## 5. Query & Motif Matching Grammar

- **Accession Wildcards (`matches_dna_query`)**: Linear-time non-recursive ASCII glob matcher (`*` and `?`, case-insensitive) tested against canonical accession, compact table accession, and delta-formatted tags (e.g., `C2L-D0014-*`, `C2S-D0030(14|16)-*`, `*-M06-T020.017-*`).
- **Codon & IUPAC Motifs (`matches_codon_motif`)**: Supports exact bases (`A, C, G, T`), single-base wildcards (`*`, `?`, `N`), full IUPAC ambiguity codes (`R, Y, S, W, K, M, B, D, H, V`), exon-start anchors (`[E1]`..`[E8]`), and trailing prefix ellipsis (`"ATG***..."`).

## 8. Superseding Non-Amino-Acid `LieGenome256` (`[u64; 4]`) & Phylogenetic Clade Extension

In `src/lie_genome_256.rs` and `Char2 Lie Structural Studio` View 5 (documented in `docs/LIE_GENOME_256_PHYLOGENETIC_STATE_SUMMARY.md`), traditional 20-letter amino-acid codes and `ACGT` nucleobase characters are replaced by **bijective $\mathbb{F}_4$-dyadic digits (`0, 1, 2, 3`)**, **structural intensity glyphs (`. : + #`)**, **octal stratum codes (`0..7`)**, and **16-operon `LG256[...]` algebraic descriptors**, eliminating all symbol collisions with Cartan-Killing-BGLLS family names (`A_n..G_2, W, S, H, K, M`) and powering `--audit-genome-phylogeny` Newick clade trees.

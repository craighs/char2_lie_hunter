# Extensible Drop-In Database Engine Guide (`C2LIEDB2`)

**Document ID**: `CF-WASM-DB-WORKSTREAM-5-GUIDE`
**Target Repository**: `/home/stevec/rust_projects/char2_lie_hunter`
**Modules**: `src/extensible_catalog_v2.rs`, `src/lie_dna_marker.rs`, `char2_db_v2_extensible_installer_patch.py`

## 1. Zero-Edit Drop-In Architecture

Upgrading from `C2LIEDB1` (`2,526` Stage 1..17 records) to `C2LIEDB2` decouples new mathematical discoveries from compiled Rust static arrays. Adding 1 or 10,000 new characteristic-2 Lie algebras or $\mathbb{Z}_2$-graded Lie superalgebras (at $d \le 512$ or $d > 512$ up to $d = 4096$) requires **zero manual edits to Rust source files**:

1. Drop one or more candidate JSON files into `discoveries/inbox/*.json` (or pass any file path explicitly).
2. Inspect and pre-certify without mutating packs:
   `cargo run --release --bin char2_lie_db_cli -- --inspect-candidate path/to/my_algebra.json`
3. Certify, append to chunked `<= 24.00 MiB` packs, and atomically update `assets/catalog_index.bin` + `dist/SHA256SUMS.txt`:
   `cargo run --release --bin pack_catalog -- --add path/to/my_algebra.json --verify-packs`
   or batch-ingest the entire drop-in inbox:
   `cargo run --release --bin pack_catalog -- --ingest-inbox --verify-packs`

## 2. Supported Candidate JSON Schemas (Gate 1)

All JSON files must be pure 7-bit ASCII with zero floating-point literals:

| Representation | Required JSON Keys | Notes |
| :--- | :--- | :--- |
| **Sparse `[i, j, k]` Triples (`C2L`)** | `{"name": "...", "stage": 18, "dim": 14, "brackets": [[0, 1, 2], ...]}` | Accepts upper-triangular $i < j$ triples (auto-mirrored over $\mathbb{F}_2$) or full symmetric triples (verified `[e_i, e_j] == [e_j, e_i]`). Multiple `[i, j, k_1], [i, j, k_2]` entries XOR-accumulate components of $[e_i, e_j]$. |
| **`Z_2`-Graded Superalgebra (`C2S`)** | `{"name": "...", "dim": 30, "is_super": true, "even_dim": 14, "odd_dim": 16, "brackets": [...], "squaring": [[14, 0], ...]}` | Indices `0..even_dim` span $\mathfrak{g}_{\bar{0}}$ and `even_dim..dim` span $\mathfrak{g}_{\bar{1}}$; `"squaring"` encodes $s(e_u) \in \mathfrak{g}_{\bar{0}}$. |
| **Dense Bit-Packed Upper Rows** | `{"name": "...", "dim": 64, "format": "dense", "dense_u64_upper": [[w0], ...]}` | $\binom{d}{2}$ upper-triangular bit-packed `u64` word arrays of length $\lceil d / 64 \rceil$. |
| **Procedural Export (`d <= 4096`)** | `{"name": "...", "dim": 2048, "format": "procedural", "generator": "...", "brackets": [...]}` | Supports procedural family tags plus optional certified envelope hints (`der_dim`, `cl2_dim`, `centroid_dim`) for $d > 512$. |

## 3. Five-Gate Pre-Ingestion Certification Pipeline

Every candidate submitted via `--inspect-candidate`, `--add`, or `discoveries/inbox/*.json` must pass all five deterministic gates in `src/extensible_catalog_v2.rs`:

1. **Gate 1 -- Schema & Basis Gate**: Validates dimension bounds ($1 \le d \le 4096$), pure 7-bit ASCII cleanliness, zero-float JSON compliance, and $\mathbb{Z}_2$ degree parity ($|e_i| + |e_j| \equiv |e_k| \pmod 2$ and $s(\mathfrak{g}_{\bar{1}}) \subseteq \mathfrak{g}_{\bar{0}}$).
2. **Gate 2 -- Bit-Packed `GF(2)` Axiom Gate**: Stores brackets in `u64` `BitRow` bitsets and verifies `[e_i, e_i] = 0` (`alt_errors == 0`) and the exact $\mathbb{F}_2$ Jacobi identity in $O(\mathrm{nnz} \cdot d / 64)$ word XORs (plus characteristic-2 super-Jacobi and quadratic squaring axioms $[x, s(u)] = [u, [x, u]]$ and $[s(u), y] = [u, [u, y]]$ for superalgebras). Any failing candidate is quarantined to `discoveries/inbox_quarantine.jsonl` with `File::sync_all()` (`fsync`) and its exact `first_failing_triple: [i, j, k]`.
3. **Gate 3 -- Simplicity / Structure Gate**: Computes exact `center_dim`, `derived_dim`, and Meat-axe / spun-ideal `is_simple` via bit-packed Gaussian RREF. Non-simple algebras are rejected and logged unless `--allow-nonsimple` is explicitly supplied (which tags `allow_nonsimple_flag = true` and `MechanismLocus::M11NonSimpleExtension`).
4. **Gate 4 -- Auto-Invariant & `C2DNA` Isomorphism Gate**: Computes basis-invariant structural profiles (`SqSpan` Frobenius cascade, Jacobson's linear `[2]`-kernel $\Phi_{[2]}: \mathfrak{g} \to \mathfrak{g}_{[2]}/\mathrm{ad}(\mathfrak{g})$ for Weisfeiler filtration `wp8`, principal minor / Krylov characteristic polynomial ranks, Arf invariant, and maximal $[2]$-torus Borel-Tits nilpotency), synthesizes `LieDnaMarker`, and checks the entire catalog in $O(1)$ via `dna_hash64` + `dna_packed_128`. Basis-scrambled duplicates of existing records (such as `BGLLS-BASE-041` $\mathfrak{gs}(2)$) are caught automatically before pack writes.
5. **Gate 5 -- Chunked `<= 25 MiB` Pack Appender & Atomic Index Sync**:
   - Appends self-framing `C2TNSR01` slices (with trailing 64-bit FNV-1a integrity words) to `assets/tensors/stage_XX_p01.bin`, automatically rolling over to `stage_XX_p02.bin`, `stage_XX_p03.bin`, ... whenever a shard approaches `24.00 MiB` (`25,165,824` bytes).
   - If a single high-dimensional tensor ($d = 2048$) exceeds `24.00 MiB`, its payload is automatically split across multi-shard `TensorSpanSlice` frames so **no file in `assets/` or `dist/` can ever exceed Cloudflare Pages' `25.00 MiB` (`26,214,400` bytes) hard limit**.
   - Updates `assets/catalog_index.bin` (`C2LIEDB2`) and `dist/SHA256SUMS.txt` (via built-in pure-`std` FIPS 180-4 SHA-256) using `.tmp_c2dbv2` + `sync_all()` + atomic `fs::rename`.

## 4. Installation & Rollback Protocol on `steve-imac131`

Copy `lie_dna_marker.rs`, `extensible_catalog_v2.rs`, and `char2_db_v2_extensible_installer_patch.py` into `/home/stevec/rust_projects/char2_lie_hunter` and execute:

```bash
python3 char2_db_v2_extensible_installer_patch.py --project-root /home/stevec/rust_projects/char2_lie_hunter
```

The installer verifies 7-bit ASCII and zero-float invariants, creates `.bak_c2dbv2` backups with `os.fsync()`, installs both modules into `src/`, wires CLI flags into `char2_lie_db_cli` and `pack_catalog`, runs standalone `rustc --edition 2021 --test` on both modules plus `cargo check --release --tests`, and automatically rolls back `.bak_c2dbv2` backups if any compiler error or warning occurs.

## 6. Interactive Structural Analysis Walkthrough (`Char2 Lie Structural Studio`)

When inspecting candidate algebras from `discoveries/inbox/*.json` or historical Stages 1--17B logs (`verified_h2_simple_d15.json`, `stage10_z2_graded_d31_audit.json`, `stage11_filtered_ext_d31_audit.json`, `Simple_H2(1,5)_u0_v1_Der69`, `Simple_H2(2,4)_u0_v3_Der69`, `Simple_H2(3,3)_u0_v7_Der69`) inside `dist/char2_lie_structural_studio.html` (dark theme `RGB(18, 20, 28)`, zero on-screen bio-jargon):

1. **Primary Spine (`Filtration` vs. `Contact Laplacian L = D - A`)**: Toggle `Spine: Weisfeiler Filtration` vs. `Spine: Contact Laplacian (L=D-A)` in View 1 to verify basis-independent spatial ordering from $A_{ij} = \mathrm{popcount}([e_i, e_j])$.
2. **Secondary Motifs (`Helices` vs. `Sheets`)**: Inspect View 2 and the Basis Inspector to separate cyclic Zassenhaus divided-power shift helices $[e_i, e_j] = \binom{i+j}{i} e_{i+j}$ from commuting/isotropic parallel sheets.
3. **Tertiary Subunits & Interfaces**: Inspect docked Zappa-Szep factors ($d = 31$), $\mathbb{Z}_2$ desuperizations ($\mathfrak{g}_{\bar 0} \oplus \mathfrak{g}_{\bar 1}$), and Fano 3-cocycle wings ($d = 63, 127$).
4. **2-Cocycle Cross-Links & Sandwich Pockets ($\mathrm{ad}_x^2 = 0$)**: Select `Bonds: 2-Cocycle / Carry Cross-Links` or `Bonds: Sandwich Pockets (ad^2=0)` to isolate non-split Maurer-Cartan 2-cocycles $\omega \in H^2(\mathfrak{g}, M)$ and dashed-teal Kostrikin sandwich pockets.
5. **Thermal Rank Coloring & Ramachandran 2D Phase Plot**: Switch `Color: Thermal rk(ad_x)` and inspect the `PHASE` panel ($\mathrm{rank}(\mathrm{ad}_x)$ vs. $\mathrm{rank}(\mathrm{ad}_x^2)$ or $\mathrm{rank}(\mathrm{ad}_x^3)$) alongside the $d \times d$ commutator matrix $M_{ij}$.

## 7. Basis-Free `LieGenome256` Barcodes (`[u64; 4]`), Non-Amino-Acid `F_4`-Dyadic Notation & Read-Only `--audit-genome-phylogeny`

To avoid colliding with Lie family letters (`A_n..G_2, W, S, H, K, M`) or losing `68.75%` of 6-bit state entropy under `64 -> 20` biological amino-acid translation, `src/lie_genome_256.rs` and `Char2 Lie Structural Studio` View 5 represent every 256-bit `LieGenome256` (`[u64; 4]`) record using:
1. **Base-4 `F_4`-Dyadic Quartets (`0, 1, 2, 3`) & Intensity Glyphs (`. : + #`)**: 128 letter-free base-4 digits (`32` per 64-bit locus) plus 22-digit octal stratum strings (`0..7`).
2. **16-Operon Algebraic Descriptors (`LG256[...]`)**: Explicit lowercase tagged fields (`d014.p00.z00.o06.g01.smp | u017.nr... | k014.q2... | e182...`).
3. **Read-Only Phylogenetic Clade Audit (`--audit-genome-phylogeny`)**:
   ```bash
   cargo run --release -- --audit-genome-phylogeny
   ```
   Opens `char2_big_checkpoint.log`, `char2_big_quarantine.log`, and `char2_big_discoveries.log` strictly in read-only mode (`File::open`), routes any `dist == 0` collisions to `char2_engel_dedup`, and atomically writes `discoveries/genome256_phylogeny_newick.tre`, `discoveries/genome256_distance_matrix.csv`, and `discoveries/genome256_clade_report.json`.

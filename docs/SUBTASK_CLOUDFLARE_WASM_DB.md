# SUBTASK HANDOFF: `char2_lie_db_studio` — Cloudflare Pages Static Wasm Database
**Parent Project:** `char2_lie_hunter` (Stages 1–17, 1,300+ Certified Algebras & Superalgebras)
**Subtask ID:** `CF-WASM-DB-STAGE17`
**Created:** 2026-11-30T04:07:12Z
**Target Deployment:** Cloudflare Pages (`wrangler pages deploy dist`) + 6-Target Cross-Compilation (`Linux x86_64`, `Pi ARM64`, `Win64`, `macOS`, `iPadOS/iOS staticlib`, `wasm32-unknown-unknown` via Trunk)

---

## 1. Executive Summary & Architectural Decision
We are building an LMFDB-style interactive web database and verification studio for the **Stages 1–17 characteristic-2 simple Lie algebra & superalgebra census (1,300+ certified classes across $d=3$ through $d=511$)**.

**Architectural Verdict:**
* **100% Static Two-Tier Rust Wasm Architecture on Cloudflare Pages** (skipping Cloudflare D1 and R2).
* **Why No D1/R2:**
  1. D1 enforces a hard 5M row-read/day failure limit on the free tier.
  2. The entire 1,300+ algebra metadata & invariant table compresses to **~300 KB raw (~85 KB Brotli)**. Embedding it via `include_bytes!("assets/catalog_index.bin")` enables **0.03 ms in-memory 60 FPS filtering** in Wasm RAM with zero network calls and zero quota risk.
  3. Cloudflare Pages supports 20,000 files (up to 25 MiB each) with unlimited free static bandwidth and native `HTTP 206 Partial Content` (`Range` requests).

---

## 2. Two-Tier Storage Specification

### Tier 1: Embedded In-Memory Metadata Index (`assets/catalog_index.bin`)
Compiled at build time by `src/bin/pack_catalog.rs` from `discoveries/stage*_audit.json` (Stages 1–17).
* **Per-Algebra Record (`AlgebraMeta`, ~220 bytes):**
  * `id`: Canonical ID (e.g., `s11_d31_zappa_szep_04`, `s12_d127_fano_02`, `s16c_mb38_svect5_09`)
  * `stage`: `u8` (1..=17, plus sub-stage tag like `12F`, `13G`, `14B`, `16C`)
  * `dimension`: `u16` ($d \in [3, 511]$)
  * `is_superalgebra`: `bool` ($\mathbb{Z}_2$-graded Lie superalgebra vs. ordinary Lie algebra)
  * `family`: Enum / String (`Zassenhaus`, `GrishkovGuerreiro`, `Jurman`, `HamiltonianSeed`, `Z2GradedD31`, `FilteredZappaSzep`, `TrialityFanoTower`, `CarryDiag`, `Galois510Double`, `Procedural510_511`, `MB38Svect5Deform`, etc.)
  * `invariants`:
    * `stratum_id`: `u16`
    * `derivation_dim`: `u16` ($\dim \mathfrak{der}(L)$)
    * `h1_dim`: `u16`, `h2_dim`: `u16`, `h3_dim`: `u16`
    * `killing_radical_dim`: `u16`, `centroid_dim`: `u16`
    * `engel_spectrum_hash`: `u64` + compact histogram summary
    * `gl_f2_orbit_certified`: `bool`
  * `lineage`: `parent_id: Option<String>`, `extension_type: String`
  * `sha256`: `[u8; 32]`
  * `tensor_locator`: `(stage_chunk_id: u8, byte_offset: u32, byte_len: u32, encoding: TensorEncoding)`

### Tier 2: Stage-Sharded Hybrid Tensor Packs (`assets/tensors/stage_01.bin` .. `stage_17.bin`)
To keep all 1,300+ structure tensors within ~5–12 MB total across all 17 stages:
* **`TensorEncoding::DenseBitPacked` ($d \le 31$):**
  * $\binom{d}{2}$ rows of bit-packed `u32`/`u64` masks (~0.2 to 1.8 KB per algebra).
* **`TensorEncoding::SparseTriples` ($32 \le d \le 511$):**
  * Sorted canonical list of non-zero brackets `(i: u16, j: u16, k: u16)` where $[e_i, e_j]$ has $e_k$ coefficient $1 \in \mathbb{F}_2$ ($i < j$, or $i \le j$ for odd superalgebra squaring $[x,x]$) (~3 to 36 KB per algebra).
* **On-Demand Wasm Loading:**
  * When a user clicks an algebra row, the Wasm client either fetches `assets/tensors/stage_XX.bin` once (caching the chunk in a `HashMap<u8, Vec<u8>>`) or issues an HTTP `Range: bytes=offset..offset+len` slice request.

---

## 3. Studio UI & Verification Requirements (`eframe/egui`)
Must adhere to the studio architectural standards:
1. **Hard-Locked Obsidian Dark Theme:** Background `RGB(18, 20, 28)` with high-contrast mathematical HUD accents.
2. **Instant Multi-Facet Filter Bar:** Filter the 1,300+ rows at 60 FPS by Stage (1–17), Dimension ($d$), Ordinary vs. Superalgebra, Family, $\dim \mathfrak{der}(L)$, $\dim H^2$, and Stratum.
3. **Live In-Browser Bitboard Verification Kernel:**
   * Reuses `char2_lie_hunter` bit-matrix routines (`u64` / `u128` / `BitVec256` / sparse adjoint) in `wasm32-unknown-unknown`.
   * Computes and displays live verification badges on click:
     * Characteristic-2 Jacobi Identity (or $\mathbb{Z}_2$-graded Super-Jacobi & $[x,x]$ squaring axioms).
     * Adjoint simplicity / MeatAxe ideal irreducibility check.
     * Engel 4-step / global adjoint rank & spectrum histogram.
     * SHA-256 payload integrity match against `catalog_index.bin`.
4. **1-Click Multi-CAS Pure-Rust Blob Exporter:**
   * Generates and triggers instant browser Blob downloads on the fly from the unpacked tensor:
     * **SageMath (`.sage`)** structure dictionary & verification script
     * **GAP4 / MeatAxe (`.g`)** `SCTable` definition
     * **Lean 4 (`.lean`)** basis bracket table
     * **LaTeX (`.tex`)** formatted invariant & bracket summary card
     * **Canonical Zenodo JSON (`.json`)**
5. **3-Tier Documentation Drawer:**
   * **ELI10:** Intuitive gear-and-clockwork analogies for modular char-2 symmetry.
   * **ELI20:** Computational discovery recipes, bitboard sieves, and CAS usage.
   * **ELI25+:** Graduate monograph notes (Maurer-Cartan cohomology, Zappa-Szép extensions, Fano towers, `CarryDiag` obstructions, `MB38`/`svect5` deformations).

---

## 4. Phased Implementation Plan (Next-Session Activation Tasks)
* **Phase A (`pack_catalog`):** Write `src/bin/pack_catalog.rs` to scan `discoveries/stage*_audit.json` (Stages 1–17), deduplicate/validate all 1,300+ algebras, and emit `assets/catalog_index.bin` + `assets/tensors/stage_01.bin..stage_17.bin`.
* **Phase B (`wasm_verifier_core`):** Extract `no_std`/Wasm-safe bitboard verification and CAS export generators (`sage`, `gap4`, `lean4`, `latex`, `json`) into a shared module.
* **Phase C (`egui_db_studio`):** Build the `eframe/egui` explorer with `RGB(18,20,28)` theme, filter table, lineage tree inspector, and live verification HUD.
* **Phase D (`deploy_cf_pages`):** Configure `Trunk.toml` and `wrangler.toml` for single-command deployment to Cloudflare Pages plus offline Zenodo bundle packaging.

---

## 5. Activation Prompt for Next Session
Copy and paste this prompt to activate the subtask in any new session:
> **"Activate subtask `CF-WASM-DB-STAGE17` from `docs/SUBTASK_CLOUDFLARE_WASM_DB.md`. Execute Phase A first: provide a token-saving `python3 << 'EOF'` installer that creates `src/catalog_schema.rs` and `src/bin/pack_catalog.rs` to ingest our Stages 1–17 `discoveries/*.json` files (1,300+ char-2 Lie algebras and superalgebras) into `assets/catalog_index.bin` and hybrid dense/sparse `assets/tensors/stage_01.bin..stage_17.bin`."**

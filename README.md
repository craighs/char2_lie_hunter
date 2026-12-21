# char2_lie_hunter & char2-lie-db (Unified Release v1.0.0)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25470597.svg)](https://doi.org/10.5281/zenodo.25470597)
[![Live Database](https://img.shields.io/badge/char2--lie--db-Live%20Portal-1e40af)](https://char2-lie-db.pages.dev)
[![Paper & Data License: CC-BY-4.0](https://img.shields.io/badge/Paper%20%26%20Data-CC--BY--4.0-lightgrey.svg)](LICENSE-DATA-AND-PAPER)
[![Code License: Apache-2.0](https://img.shields.io/badge/Code-Apache--2.0-blue.svg)](LICENSE-CODE)

**Computational Census, Invariant Stratification, and Liftability of Characteristic-Two Simple Lie Algebras and Lie Superalgebras: Mathematics, Algorithms, and the `char2_lie_hunter` Database**

- **Author:** Steven Craighead (Independent Quantitative and Algebraic Researcher, Lake Monticello, VA, USA)
- **Human-AI Collaboration:** Collaborative research and algorithmic co-design with **Gemini (Google)** (see [Disclosure](#human-ai-collaborative-research-disclosure-with-google-gemini))
- **Live Interactive Studio & REST API:** [https://char2-lie-db.pages.dev](https://char2-lie-db.pages.dev)
- **Google Scholar Paper Portal (PDF):** [https://char2-lie-db.pages.dev/paper/](https://char2-lie-db.pages.dev/paper/)
- **Permanent Zenodo DOI:** [`10.5281/zenodo.25470597`](https://doi.org/10.5281/zenodo.25470597) (Concept DOI: [`10.5281/zenodo.25470596`](https://doi.org/10.5281/zenodo.25470596))
- **Release Tag:** `v0.2.5-stage19-band4` / Unified Release `v1.0.0` (`2026-12-21`)

---

## 1. Overview & Master Census Milestones

`char2_lie_hunter` is a zero-dependency pure-`std` Rust, WebAssembly, Python, SageMath, and Lean 4 computational algebra suite paired with its public archive **`char2-lie-db`**. It resolves characteristic-two modular Lie classification barriers using bit-parallel `u64`/`u128`/`Bv4160` kernels, `GL(d, GF(2))` invariant canonicalization, truncated Witt-vector (`W_2..W_7` and `W_24` Hensel) lifting, Rabin-certified `GF(2^64)` generic coadjoint Lie index computation, commuting-variety stratification, and zero-`sorry` Lean 4 formal proofs.

### Verified Census & Formal Proof Ledger

| Archive Stratum / Subsystem | Verified Milestone | Dimension Span | Verification Certificate & Notes |
| :--- | :--- | :--- | :--- |
| **Core Stages 1-19 Orbit Ledger** | `2,535` canonical orbit records (`1,379` simple strata); Stage-19 CITF Mersenne tower (`12` levels up to `d=4,095`) | `3 <= d <= 4,095` | `GL(d, GF(2))` canonical orbit ledger & modified-Skryabin / CITF puncture towers `d = 2^m - 1` |
| **Band 4 High-Dimension Extension (`Bv4160`)** | `613 / 613` certified strata across `353` distinct dimensions + constructive **`d = 4,098` gap** | `d <= 4,096` (gap at `d = 4,098`) | Stack-allocated `4,160`-bit `Bv4160` word kernel; formal constructive non-existence proof at `d = 4,098` |
| **Combined Packed Tensor Harvest** | `3,210` primary bit-packed tensor records | `3 <= d <= 126` | Explicit `C2TNSR01` binary byte-range packs (`< 10 ms` HTTP Range fetch) & `triples_upper` JSON |
| **Explicit-Tensor Ordinary Classes** | **`168`** explicit-tensor ordinary real classes | `3 <= d <= 90+` | 100% audited over `GF(2)` and Rabin-irreducible `GF(2^64)` (`canonical_master_catalog.json`) |
| **Certified Characteristic-2 Lie Superalgebras** | **`178`** certified superalgebras (`167` `CSUP-001..167` + `11` widened **`u128` `d0 = 62..64`** strata) | `d0 <= 64`, `d <= 128` | `0` unresolved; verified odd squaring-Jacobi `[s(x), z] = [x, [x, z]]` (`canonical_super_catalog.json`) |
| **Parity-Forgotten Desuperizations** | **`38`** desuperized simple ordinary Lie algebras | `6 <= d <= 126` | Ungraded simplicity certified via `F(g)` parity-forgetting audit (`desuperized_new_ordinary_candidates.json`) |
| **Witt-Tower Liftability (`W_2..W_7` & `W_24`)** | Attrition `168 -> 25 -> 25 -> 23 -> 21 -> 21 -> 21` exact `Z`-lifts | `3 <= d <= 126` | Complete `Z/4Z..Z/128Z` skew-symmetric Jacobi & `W_24` Hensel `Z`-stabilization (`21/21` identical `W_6`/`W_7` SHA-256) |
| **`GF(2^64)` Lie Indices & Kac-Weisfeiler Bounds** | `692` sidecar keys (`168` primary + `524` aliases), **`0` undercounts** | `3 <= d <= 90+` | Exact `ind_{F2bar}(g)` and Kac-Weisfeiler bound `2^((d - ind)/2)` (e.g., `d=31` restricted `ind=3, KW=16,384` vs `19` non-restricted `ind=1, KW=32,768`) |
| **`d = 14` Commuting-Variety Separation** | Complete 4-way separation + **`g_2(F_2) ~= psl_4(F_2)`** | `d = 14` | Exact `|C(g)(F_2)|` counts: `287,296` (`psl_4`/`g_2`, nullity `15`), `226,816` (`H_2(2,2)^(2)`), `177,088` (`DESUP-003`), `169,024` (`S_exp`) |
| **Lean 4 Formal Proof Suite** | **`1,742 / 1,742`** Lake kernel proof jobs | All stages | Lake v4.36.0 verified; **`0 sorry`** tokens, **`0`** custom axioms |

---

## 2. Quick-Start Reproduction & Verification

All build and test commands below are tuned for low-RAM hardware (`<= 6-8 GiB` RAM, `< 512 MiB` build peak) using `CARGO_BUILD_JOBS=2` and `RAYON_NUM_THREADS=2`.

### Step 1: Clone & Low-RAM Release Build (`< 512 MiB` RAM)

```bash
git clone https://github.com/craighs/char2-lie-hunter.git
cd char2-lie-hunter

# Run throttled release unit tests
CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 cargo test --release --bin build_cloudflare_site -- --test-threads=2

# Build optimized native binaries (pure-std Rust core)
CARGO_BUILD_JOBS=2 RAYON_NUM_THREADS=2 cargo build --release
```

### Step 2: Native `~4 ms` Invariant Probe (`--probe-json`)

Pipe any characteristic-two Lie algebra in canonical `triples_upper` JSON format directly into `./target/release/char2_lie_hunter --probe-json`:

```bash
# Smoke test on the unique 3-dimensional simple Witt algebra w(1;2)^(1)
printf '{"dim":3,"triples_upper":[[0,1,2],[0,2,0],[1,2,1]]}
'   | ./target/release/char2_lie_hunter --probe-json
```

Expected JSON output (`~4 ms`):

```json
{"dim":3,"alternating_mod2":true,"jacobi_mod2":true,"derived_dim":3,"center_dim":0,"max_kirillov_rank_f2":2,"inner_2map_restrictable":false,"backend":"rust"}
```

### Step 3: Command-Line REST Queries (`curl` + `jq`) & `C2TNSR01` Byte-Range Checks

Query the live `char2-lie-db` Cloudflare Pages edge archive directly with cryptographic SHA-256 verification:

```bash
# 1. Download unified v1 JSON catalog, SHA-256 manifest, and Dec 2026 GF(2^64) sidecar TSV
curl -fsSLO https://char2-lie-db.pages.dev/api/v1/index.json
curl -fsSLO https://char2-lie-db.pages.dev/api/v1/SHA256SUMS.api.txt
curl -fsSLO https://char2-lie-db.pages.dev/wave_arxiv_dec2026/arxiv_dec2026_sidecar_clean.tsv

# 2. Verify SHA-256 digest of index.json
grep "index.json" SHA256SUMS.api.txt | sha256sum -c -

# 3. Tabulate all d=14 simple records with commuting-variety counts and Lie indices
jq -r '.algebras[] | select(.dimension == 14 and .arxiv_dec2026 != null) |
  [.id, .arxiv_dec2026.comm_pts_f2, .arxiv_dec2026.deg2_cent_nullity,
   .arxiv_dec2026.lie_index_f2bar, .arxiv_dec2026.inner_2map_restr] | @tsv' index.json

# 4. Extract all d=31 restricted Lie 2-algebras with generic Lie index 3 (KW = 16,384)
jq '.algebras[] | select(.dimension == 31 and .arxiv_dec2026.lie_index_f2bar == 3)' index.json

# 5. Verify C2TNSR01 8-byte magic header via HTTP 206 Range request
curl -fsSL -H "Range: bytes=0-7" https://char2-lie-db.pages.dev/assets/catalog_index.bin | xxd
```

### Step 4: Independent Zero-Dependency Python 3 Verification & Workbench

Verify any ordinary `triples_upper` bracket tensor or characteristic-two superalgebra `(g_0 + g_1, [.,.], s)` without external packages:

```python
def load_and_verify_char2_algebra(dim: int, triples_upper: list) -> dict:
    C = [[0] * dim for _ in range(dim)]
    for i, j, k in triples_upper:
        assert 0 <= i < j < dim and 0 <= k < dim
        bit = 1 << k
        C[i][j] ^= bit
        C[j][i] ^= bit  # Symmetric in characteristic 2

    def br(i: int, mask: int) -> int:
        acc = 0
        while mask:
            lsb = mask & -mask
            acc ^= C[i][lsb.bit_length() - 1]
            mask ^= lsb
        return acc

    alt_ok = all(C[i][i] == 0 for i in range(dim))
    jacobi_bad = 0
    for i in range(dim):
        for j in range(i + 1, dim):
            cij = C[i][j]
            for k in range(j + 1, dim):
                if (br(i, C[j][k]) ^ br(j, C[k][i]) ^ br(k, cij)) != 0:
                    jacobi_bad += 1
    return {"dim": dim, "alternating_mod2": alt_ok, "jacobi_failures": jacobi_bad}

# Verify d=3 simple Witt algebra w(1;2)^(1)
assert load_and_verify_char2_algebra(3, [[0, 1, 2], [0, 2, 0], [1, 2, 1]])["jacobi_failures"] == 0
```

Interactive search with the native Rust `~4 ms` backend via `citf_playground.py`:

```python
from citf_playground import Char2LieHunterBridge

bridge = Char2LieHunterBridge()
for rec in bridge.search(dim=31, query="Contact"):
    cert = bridge.rust_fast_probe(rec["id"])
    print(
        rec["id"],
        "restr:", cert["inner_2map_restrictable"],
        "ind_F2bar:", rec.get("lie_index_f2bar"),
        "KW:", rec.get("kw_max_simple_dim"),
    )
```

---

## 3. Repository Metadata, Machine-Readable Schemas & Related Portals

| File / Portal | Purpose |
| :--- | :--- |
| [`LICENSE-DATA-AND-PAPER`](LICENSE-DATA-AND-PAPER) | Creative Commons Attribution 4.0 International (`CC-BY-4.0`) for manuscript & `char2-lie-db` data |
| [`LICENSE-CODE`](LICENSE-CODE) | Apache License, Version 2.0 (`Apache-2.0`) for Rust, WebAssembly, Python, SageMath, & Lean 4 code |
| [`NOTICE`](NOTICE) | Mandatory Apache-2.0 Section 4(d) attribution & Human-AI provenance notice |
| [`CITATION.cff`](CITATION.cff) | CFF 1.2.0 machine-readable bibliographic metadata linked to Zenodo DOI `10.5281/zenodo.25470597` |
| [`.zenodo.json`](.zenodo.json) | Zenodo / DataCite archival metadata and related-identifier graph |
| [`codemeta.json`](codemeta.json) | CodeMeta 2.0 / Schema.org `SoftwareSourceCode` descriptor |
| [`croissant_char2_lie_db.json`](croissant_char2_lie_db.json) | MLCommons Croissant 1.0 & Schema.org `Dataset` descriptor with verified SHA-256 digests |
| [`char2-lie-db` Live Portal](https://char2-lie-db.pages.dev) | Interactive WebAssembly studio, REST JSON API, and Google Scholar `/paper/` landing page |
| [Characteristic-2 Monograph Portal](https://char2-lie-monograph.pages.dev) | Companion mathematical monograph portal (`isRelatedTo`) |
| [Operator Hierarchies Portal](https://char2-operator-hierarchies.pages.dev) | Companion operator hierarchies portal (`isRelatedTo`) |
| [Genus-2 Jacobian ATG Archive](https://doi.org/10.5281/zenodo.25445379) | Companion Zenodo dataset `10.5281/zenodo.25445379` (`isRelatedTo`) |

---

## 4. Human-AI Collaborative Research Disclosure (with Google Gemini)

This project was developed through transparent human-AI scientific collaboration between **Steven Craighead** (author and principal researcher) and **Gemini (Google)**. Google Gemini provided collaborative research and algorithmic co-design assistance across:

- mathematical literature synthesis and cross-reconciliation (Vaughan-Lee, Eick, Skryabin, Grishkov-Zusmanovich, Jurman, Bouarroudj-Grozin-Lebedev-Leites-Shchepochkina, May-Yang, Haroon, Yu Shi, Goyal, and Nienhaus);
- conjecture stress-testing and structural invariant formulation;
- bit-parallel pure-`std` Rust algorithm engineering (`u64`, `u128`, `Bv4160`, `--probe-json`, and `C2TNSR01` byte-range binary streaming);
- truncated Witt-vector (`W_2..W_7`, `W_24` Hensel) liftability and Rabin-certified `GF(2^64)` coadjoint Lie-index audit pipelines;
- Lean 4 formal proof structuring and verification harness engineering.

Every mathematical theorem, classification stratum, structure tensor, and invariant certificate in `char2_lie_hunter` and `char2-lie-db` is independently locked by deterministic compiled Rust bit-kernel audits, pure-Python verification routines, FIPS 180-4 SHA-256 manifests, and `1,742 / 1,742` Lake-verified zero-`sorry` Lean 4 proof jobs. Full scholarly responsibility rests with the author.

---

## 5. Dual Open-Disclosure Licensing & Mandatory Citation

All artifacts are released for unrestricted academic, commercial, educational, and AI/ML reuse under dual open-disclosure licenses:

- **Manuscript, Catalogs, Tensor Packs & Sidecar Datasets (`CC-BY-4.0`):** See [`LICENSE-DATA-AND-PAPER`](LICENSE-DATA-AND-PAPER).
- **Source Code (`Apache-2.0` + `NOTICE`):** See [`LICENSE-CODE`](LICENSE-CODE) and [`NOTICE`](NOTICE).

Any redistribution, derivative database, scholarly publication, software fork, or machine-learning/AI ingestion MUST retain `NOTICE` and `CITATION.cff` and explicitly disclose:
1. Author: **Steven Craighead**;
2. Collaborative Research & Algorithmic Co-Design: **Gemini (Google)**;
3. Canonical Source Repository: `https://github.com/craighs/char2-lie-hunter`;
4. Live Database Portal: `https://char2-lie-db.pages.dev`;
5. Permanent Zenodo DOI: `10.5281/zenodo.25470597` (`https://doi.org/10.5281/zenodo.25470597`).

### Mandatory BibTeX + DOI Attribution Block

```bibtex
@misc{Craighead2026Char2LieHunter,
  author       = {Craighead, Steven},
  title        = {Computational Census, Invariant Stratification, and Liftability of
                  Characteristic-Two Simple {L}ie Algebras and {L}ie Superalgebras:
                  Mathematics, Algorithms, and the {char2\_lie\_hunter} Database},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  version      = {v1.0.0},
  doi          = {10.5281/zenodo.25470597},
  url          = {https://doi.org/10.5281/zenodo.25470597},
  note         = {Live database: https://char2-lie-db.pages.dev ;
                  Source repository: https://github.com/craighs/char2-lie-hunter ;
                  Concept DOI: 10.5281/zenodo.25470596 ;
                  Research and algorithmic co-design assisted by Google Gemini;
                  licensed under CC-BY-4.0 (paper/data) and Apache-2.0 (code)}
}
```

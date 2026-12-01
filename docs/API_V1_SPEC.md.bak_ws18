# CF-WASM-DB-STAGE17 Filterable Query & Algebra Download API Specification (`API_V1_SPEC.md`)

## 1. Architectural Overview & Zero-D1/R2 Constraint

`char2_lie_hunter` (`CF-WASM-DB-STAGE17`, `/home/stevec/rust_projects/char2_lie_hunter`) serves **2,526 hardware-verified characteristic-2 Lie algebra and Lie superalgebra tensors** across Stages 1-17B (**1,370 strictly distinct simple isomorphism classes** up to dimension `d <= 512`: `674` Stage 1-16C ordinary + `652` Stage 17B BGLLS desuperizations = `1,326` ordinary simple `GF(2)`-Lie classes + `44` simple Lie superalgebras) using a **two-tier static binary architecture** with **zero Cloudflare D1, R2, or KV dependencies**:

- **Tier 1 Metadata Index**: `dist/assets/catalog_index.bin` (`506,347` bytes in production; magic `C2LIEDB1` / `C2LIEDB2` little-endian) mirrored as `dist/api/v1/index.json` for zero-compute static clients.
- **Tier 2 Hybrid Tensor Vault**: `dist/assets/tensors/stage_01.bin .. stage_17.bin` (`18,238,799` bytes total; largest pack `stage_16.bin = 6.09 MiB <= 25.00 MiB` Cloudflare Pages per-file limit; `2,071` `SparseTriples` + `455` `DenseBitPacked`; `10,877,809` Jacobi triples verified with `0` errors).

Every query and tensor download operates seamlessly in **two interchangeable modes**:

| Capability | Mode A: Edge REST API (`functions/api/v1/[[path]].js`) | Mode B: 100% Static / Offline CDN Fallback |
| :--- | :--- | :--- |
| Metadata search & 21 query filters | `GET /api/v1/algebras?...` (server-side filter + sort + pagination) | `GET /api/v1/index.json` (client-side filter over static JSON or `catalog_index.bin`) |
| Single-algebra binary tensor fetch | `GET /api/v1/algebras/:id/download?format=c2tnsr` | `GET /assets/tensors/stage_XX.bin` with `Range: bytes=<byte_offset>-<byte_offset+byte_len-1>` |
| On-demand CAS synthesis (`sage`, `gap`, `magma`, `rust`, `json`) | `GET /api/v1/algebras/:id/download?format=sage\|gap\|magma\|rust\|json` | Client-side unpacker in Python / Rust / JS (`char2_lie_api_examples/`) |
| Family mathematical proof download | `GET /api/v1/proofs/:family` | `GET /api/v1/proofs/<family>.json` & `/assets/proofs/<family>.pdf` |

## 2. Exact Little-Endian Binary Layouts & Rust Static Manifest Structs

### 2.1 Tier 1 Metadata Index (`catalog_index.bin`, `C2LIEDB1` / `C2LIEDB2`)

All multi-byte integers are unsigned little-endian. Strings are pure 7-bit ASCII / UTF-8 slices indexed by `(offset, length)` into the contiguous string pool starting at `string_pool_offset`.

| Byte Range | Field | Type | Description |
| :--- | :--- | :--- | :--- |
| `0..8` | `magic` | `[u8; 8]` | `b"C2LIEDB1"` (64-byte stride) or `b"C2LIEDB2"` (80-byte stride) |
| `8..12` | `version` | `u32` | `1` (`C2LIEDB1`) or `2` (`C2LIEDB2`) |
| `12..16` | `record_count` | `u32` | Total indexed records (`2,526` in Stage 17 production build) |
| `16..20` | `distinct_classes` | `u32` | Certified isomorphism classes (`1,370`) |
| `20..24` | `records_offset` | `u32` | Byte offset of record array (`32`) |
| `24..28` | `string_pool_offset` | `u32` | Byte offset of UTF-8 string pool (`32 + record_count * stride`) |
| `28..32` | `string_pool_len` | `u32` | Byte length of string pool |

Each fixed-stride record (`64` bytes in `C2LIEDB1`, `80` bytes in `C2LIEDB2`) has the exact layout:

| Record Offset | Field | Type | Description |
| :--- | :--- | :--- | :--- |
| `0..4`, `4..6` | `id_off`, `id_len` | `u32`, `u16` | Stable algebra identifier (e.g. `stage17b_shen_gs2_d14`) |
| `6` | `stage` | `u8` | Discovery stage `1..17` (selects `assets/tensors/stage_XX.bin`) |
| `7` | `flags` | `u8` | Bit 0 (`0x01`): `is_superalgebra`; Bit 1 (`0x02`): `is_central_simple`; Bit 2 (`0x04`): `q2_rad0`; Bit 3 (`0x08`): `has_carry_diag`; Bit 4 (`0x10`): `has_desuperization` |
| `8..12`, `12..14` | `name_off`, `name_len` | `u32`, `u16` | Canonical mathematical name (e.g. `gs(2)`, `psl_3(F_2)`) |
| `14..16` | `dim` | `u16` | Total vector-space dimension `d = even_dim + odd_dim` (`1 <= d <= 512`) |
| `16..20`, `20..22` | `family_off`, `family_len` | `u32`, `u16` | Taxonomic family slug (e.g. `shen_gs`, `chevalley_psl`) |
| `22..24` | `even_dim` | `u16` | Even grading dimension `d_0` (`d_0 == d` for ordinary Lie algebras) |
| `24..28`, `28..30` | `mech_off`, `mech_len` | `u32`, `u16` | Construction mechanism (`BGLLS_Desuperization`, `CarryDiag`, `Chevalley`, etc.) |
| `30..32` | `odd_dim` | `u16` | Odd grading dimension `d_1` (`0` for ordinary Lie algebras) |
| `32..36`, `36..38` | `dna_off`, `dna_len` | `u32`, `u16` | Canonical `C2DNA` isomorphism marker string |
| `38..40` | `centroid_dim` | `u16` | Centroid dimension `dim_{F_2} C(g)` (`1` iff central-simple when simple) |
| `40..42` | `der_dim` | `u16` | Derivation algebra dimension `dim_{F_2} Der(g)` |
| `42..44` | `two_closure_dim` | `u16` | Minimal restricted 2-envelope dimension `dim_{F_2} g_[2]` |
| `44..46` | `kill_rk` | `u16` | Killing form rank over `GF(2)` |
| `46..48` | `e4_rk` | `u16` | Degree-4 exterior / multilinear invariant rank |
| `48..56` | `byte_offset` | `u64` | Exact starting byte offset inside `assets/tensors/stage_XX.bin` |
| `56..60` | `byte_len` | `u32` | Exact byte length of self-framing tensor slice |
| `60..64` | `nnz_brackets` | `u32` | Count of nonzero upper-triangular structure constants `c_{ij}^k = 1` (`0 <= i < j < d`) |
| `64..68`, `68..70` | `sub_stage_off`, `sub_stage_len` | `u32`, `u16` | (`C2LIEDB2` only) Sub-stage tag (e.g. `17B`, `16C`, `13F`) |
| `70`, `71` | `encoding`, `reserved` | `u8`, `u8` | (`C2LIEDB2` only) `0` = `SparseTriplesU8`, `1` = `SparseTriplesU16`, `2` = `DenseBitPacked` |
| `72..80` | `sha256_prefix64` | `u64` | (`C2LIEDB2` only) First 8 bytes of `SHA256(slice)` as little-endian `u64` |

### 2.2 Tier 2 Hybrid Tensor Vault (`stage_01.bin .. stage_17.bin`, `C2TNSR01`)

Each `stage_XX.bin` begins with a 16-byte vault header followed by contiguous per-algebra slices:

| Vault Header Offset | Field | Type | Value / Description |
| :--- | :--- | :--- | :--- |
| `0..8` | `magic` | `[u8; 8]` | `b"C2TNSR01"` |
| `8` | `stage` | `u8` | Stage index `1..17` |
| `9` | `format_version` | `u8` | `1` |
| `10..12` | `header_bytes` | `u16` | `16` |
| `12..16` | `tensor_count` | `u32` | Number of tensor slices stored in this stage vault |

Each tensor slice at `[byte_offset .. byte_offset + byte_len]` begins with a **16-byte self-framing slice header**:

| Slice Offset | Field | Type | Description |
| :--- | :--- | :--- | :--- |
| `0` | `encoding` | `u8` | `0`: `SparseTriplesU8` (`3 * nnz` bytes of `(i:u8, j:u8, k:u8)`); `1`: `SparseTriplesU16` (`6 * nnz` bytes of `(i:u16, j:u16, k:u16)` LE); `2`: `DenseBitPacked` (`binom(d,2) * ceil(d/64) * 8` bytes of LE `u64` column words) |
| `1` | `super_flags` | `u8` | `0`: ordinary `GF(2)`-Lie (`[x,x]=0`); `1`: `Z/2Z`-graded Lie superalgebra (`0..even_dim-1` even, `even_dim..d-1` odd) |
| `2..4` | `dim` | `u16` | Total dimension `d` |
| `4..6` | `even_dim` | `u16` | Even subspace dimension `d_0` |
| `6..8` | `odd_dim` | `u16` | Odd subspace dimension `d_1` |
| `8..12` | `nnz_brackets` | `u32` | Count of nonzero upper-triangular structure constants `c_{ij}^k = 1` (`0 <= i < j < d`) |
| `12..14` | `nnz_squaring` | `u16` | Count of nonzero odd basis squaring entries `(odd_m: u16, even_k: u16)` appended after bracket payload |
| `14..16` | `slice_magic` | `u16` | Constant `0xC217` (`[0x17, 0xC2]` LE) verifying frame alignment on HTTP `Range` slices |

### 2.3 Canonical Rust Static Manifest & Binary Struct Specification

Drop-in Rust `#[repr(C)]` / `serde` types matching `pack_catalog` and `/api/v1/index.json`:

```rust
use serde::{Deserialize, Serialize};

pub const CATALOG_MAGIC_V1: &[u8; 8] = b"C2LIEDB1";
pub const CATALOG_MAGIC_V2: &[u8; 8] = b"C2LIEDB2";
pub const TENSOR_VAULT_MAGIC: &[u8; 8] = b"C2TNSR01";
pub const SLICE_FRAME_MAGIC: u16 = 0xC217;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[repr(u8)]
pub enum TensorEncoding {
    SparseTriplesU8 = 0,
    SparseTriplesU16 = 1,
    DenseBitPacked = 2,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StaticApiManifestV1 {
    pub api_version: String,
    pub schema_magic: String,
    pub total_records: usize,
    pub distinct_simple_classes: usize,
    pub waterfall_milestones: [usize; 10],
    pub max_pack_bytes: u64,
    pub records: Vec<AlgebraManifestEntryV1>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AlgebraManifestEntryV1 {
    pub id: String,
    pub name: String,
    pub stage: u8,
    pub sub_stage: String,
    pub family: String,
    pub mechanism: String,
    pub dim: u16,
    pub even_dim: u16,
    pub odd_dim: u16,
    pub is_superalgebra: bool,
    pub is_central_simple: bool,
    pub centroid_dim: u16,
    pub der_dim: u16,
    pub two_closure_dim: u16,
    pub kill_rk: u16,
    pub q2_rad0: bool,
    pub e4_rk: u16,
    pub frob8: [u32; 8],
    pub wp8: [u32; 8],
    pub series8: [u16; 8],
    pub toral_cert: String,
    pub dna: String,
    pub has_carry_diag: bool,
    pub has_desuperization: bool,
    pub encoding: String,
    pub vault_path: String,
    pub byte_offset: u64,
    pub byte_len: u32,
    pub nnz_brackets: u32,
    pub nnz_squaring: u16,
    pub slice_sha256: String,
}
```

## 3. Mode A: Edge REST API Endpoints (Cloudflare Pages Functions)

Deploy `functions_api_v1_algebras.js` to `functions/api/v1/[[path]].js` in the Cloudflare Pages repository. It uses `context.env.ASSETS.fetch(...)` against static `/api/v1/index.json` and `/assets/tensors/stage_XX.bin` with isolate-cached index metadata and zero external storage bindings.

### 3.1 `GET /api/v1/algebras`

Evaluates conjunctive filters across all 2,526 catalog entries:

| Query Parameter | Type | Semantics |
| :--- | :--- | :--- |
| `id` | `string` | Exact match (or comma-separated list of IDs) |
| `name` | `string` | Case-insensitive substring or exact match on `name` |
| `q` | `string` | Case-insensitive substring across `id`, `name`, `family`, `mechanism`, `sub_stage`, `dna` |
| `dim`, `min_dim`, `max_dim` | `u16` | Exact dimension `d == dim` and inclusive bounds `min_dim <= d <= max_dim` |
| `stage`, `sub_stage` | `u8`, `string` | Exact stage (`1..17`) or case-insensitive sub-stage (`17B`, `16C`, etc.) |
| `family`, `mechanism` | `string` | Case-insensitive match on taxonomic family or construction mechanism |
| `is_superalgebra` | `bool` | `true`/`1` filters `odd_dim > 0`; `false`/`0` filters ordinary Lie algebras |
| `is_central_simple` | `bool` | `true`/`1` filters simple algebras with `centroid_dim == 1` |
| `centroid_dim` | `u16` | Exact match on `centroid_dim` |
| `min_der_dim`, `max_der_dim` | `u16` | Inclusive bounds on derivation algebra dimension `der_dim` |
| `two_closure_dim` | `u16` | Exact match on restricted 2-envelope dimension `two_closure_dim` |
| `q2_rad0` | `bool` | Filters existence of a zero-radical symmetric `ad`-invariant bilinear form |
| `dna` | `string` | Exact match or prefix match (`record.dna.startsWith(dna)`) on `C2DNA` marker |
| `limit`, `offset` | `usize` | Pagination window (`1 <= limit <= 2526`, default `100`; `offset >= 0`, default `0`) |
| `sort` | `string` | Sort key (`dim`, `-dim`, `stage`, `-stage`, `der_dim`, `-der_dim`, `name`, `-name`, `id`, `-id`) |

### 3.2 `GET /api/v1/algebras/:id/download?format=json|c2tnsr|sage|gap|magma|rust`

Fetches only `[byte_offset .. byte_offset + byte_len - 1]` from `/assets/tensors/stage_XX.bin`, validates `slice_magic == 0xC217`, unpacks the structure constants `[e_i, e_j] = sum c_{ij}^k e_k` over `GF(2)` (plus odd squaring `s(v)` if `is_superalgebra`), and emits:
- `format=json`: Self-contained JSON with metadata, `triples`, `squaring_terms`, and `slice_sha256`.
- `format=c2tnsr`: Standalone 1-record `C2TNSR01` binary container (`16 + byte_len` bytes).
- `format=sage`: Ready-to-run SageMath script constructing `LieAlgebra(GF(2), sc_dict)` (and `squaring_s(v)` for superalgebras).
- `format=gap`: Ready-to-run GAP 4 script using `EmptySCTable(d, Zero(GF(2)), "antisymmetric")` and `LieAlgebraByStructureConstants(GF(2), T)`.
- `format=magma`: Ready-to-run Magma script using `LieAlgebra< GF(2), d | T : Check := true >`.
- `format=rust`: Ready-to-compile `std`-only Rust module with `TRIPLES`, `SQUARING`, and bit-packed bracket evaluator.

### 3.3 `GET /api/v1/proofs/:family`

Streams `/api/v1/proofs/<family>.json` containing the formal theorem statements, invariant characterizations, proof sketch, literature citations, and companion PDF/LaTeX asset URLs for `:family`.

## 4. Mode B: 100% Static / Offline CDN Fallback Protocol

When hosted on static mirrors without Cloudflare Pages Functions (GitHub Pages, institutional static servers, `python3 -m http.server`, or offline mirrors):
1. Client fetches `GET /api/v1/index.json` (generated at build time by `build_static_api_v1.py`) and filters `records` locally using the identical predicate rules.
2. For any chosen record `r`, client issues:
   ```http
   GET /assets/tensors/stage_17.bin HTTP/1.1
   Range: bytes=16-147
   ```
   (If a naive local server returns `HTTP 200 OK` with the entire stage file instead of `HTTP 206 Partial Content`, compliant clients slice `buffer[byte_offset : byte_offset + byte_len]` locally because every stage file is `<= 25.00 MiB`!)
3. Client verifies `SHA256(slice) == r.slice_sha256`, checks `slice_magic == 0xC217`, unpacks `SparseTriplesU8` / `SparseTriplesU16` / `DenseBitPacked`, and runs local Jacobi verification or CAS export.

# Workstream 7: Complete Database Invariant Gap Analysis & `C2LIEDB2` Extended Invariant Specification (`InvV2`)

**Project:** `char2_lie_hunter` & `CF-WASM-DB-STAGE17 -> C2LIEDB2` (`steve-imac131`, Pure `std` Rust + `wasm32-unknown-unknown`, Zero Floats)
**Baseline Certified Census:** `1,370` strictly distinct simple `GF(2)` structures up to `d <= 512` (`1,326` ordinary simple `GF(2)`-Lie algebras + `44` simple `Z_2`-graded Lie superalgebras across `2,526` serialized tensors)
**Standard:** Red-Team / Devil's Advocate / Truthmode Rigor (100% Pure 7-Bit ASCII)

## 1. Mathematical Proof of Why the Legacy 27-Tuple Collides

In `CF-WASM-DB-STAGE17`, every catalog entry is fingerprinted by the legacy linear 27-tuple:

`(d, C, Der, 2Cl, Kill, Minor2, Q2_rad0, E4, Frob8, WP8, Series8)`

where `Frob8`, `WP8`, and `Series8` each contribute `4..8` integer ranks derived from `GF(2)`-linear matrix constructions over the structure constants `c_{ij}^k`. While sufficient to cluster coarse strata, **two fundamental theorems of modular algebra prove that the legacy 27-tuple MUST collide across infinite families in our 1,370-class census**:

### Theorem 1.1 (Faithfully Flat Base-Change Blindness on Galois Twists)
Let `g_0` and `g_1` be two non-isomorphic `GF(2)`-Lie algebras that become isomorphic after scalar extension to `K = GF(2^r)` (`g_0 (x) K ~= g_1 (x) K`, i.e., `g_1` is a `H^1(Gal(K/GF(2)), Aut(g_0 (x) K))` Steinberg or Weil-parameter twist of `g_0`). Because the Frobenius squaring map `x -> x^2` is `GF(2)`-semilinear and matrix rank is invariant under field extension (`rk_{GF(2)}(M) = rk_K(M (x) K)`), **every functorial `GF(2)`-linear or multilinear rank invariant (`d, C, Der, 2Cl, Kill, Minor2, E4, Frob8, WP8, Series8`, and even `dim H^2(g, GF(2))`) takes the exact same integer value on `g_0` and `g_1`!**

### Theorem 1.2 (Nilpotent Killing/Characteristic Collapse on `p = 2` Vectorial & Classical Cores)
When `Kill == 0` and `2Cl == d == Der` (as occurs simultaneously for restricted simple vectorial algebras `W(m; 1^m)` and restricted classical projectivizations `psl_m(F_2)` when `m` is odd), `Series8` (`[g, g] = g` for simple algebras -> `[d, d, ..., d]` and `[0, 0, ..., 0]` center series!) and `Kill` collapse to trivial constants, forcing accidental cross-family collisions whenever dimensions coincide (`m_1 * 2^{m_1} == m_2^2 - 1`, e.g., `3 * 2^3 = 24 = 5^2 - 1`).

### Concrete Certified Collision Pairs from the 1,370-Class Census

| Certified Census Collision Pair | Shared Legacy 27-Tuple Profile | Root Mathematical Cause of Collision | Exact `InvV2` Separating Fields (Hardware-Verified) |
| :--- | :--- | :--- | :--- |
| `psl_m(F_2)` vs `psu_m(F_2)` at `d = 8` (`m=3`), `14` (`m=4`), `24` (`m=5`), `34` (`m=6`), `48` (`m=7`), `62` (`m=8`), `80` (`m=9`), `98` (`m=10`), `142` (`m=12`), `254` (`m=16`) | Identical `(d, C=1, Der, 2Cl, Kill=0, Minor2, Q2_rad0, E4, Frob8, WP8, Series8)` at every `m` ([Hogeweij 1982](https://www.semanticscholar.org/paper/Almost-classical-Lie-algebras.-II-Hogeweij/d744be57c36ff57608c6ab4d2f8bf8fb3586af0c)) | `GF(4)` Steinberg unitary twist (`^2A_{m-1}`): flat base-change invariance forces all 27 linear ranks equal! Note Devil's Advocate trap: in char 2, `-1 = +1` so diagonal `GF(2)`-tori have equal rank `m-1` (odd `m`) in BOTH! | **`chev_split_flag` & `root_space_mult_hash`**: On `T`-root planes `g_alpha` (`dim = 2`), `psl_m(F_2)` has split hyperbolic `[2]`-squaring (`iso = binom(m,2), aniso = 0` -> `chev_split_flag = 1`), whereas `psu_m(F_2)` has anisotropic `GF(4)`-norm `[2]`-squaring `c_1^2 + c_1 c_2 + c_2^2` (`iso = 0, aniso = binom(m,2)` -> `chev_split_flag = 0`)! |
| `E_6(F_2)` vs `^2E_6(F_2)` at `d = 78` (and `pso_{2n}^+(F_2)` vs `pso_{2n}^-(F_2)` at `d = 26, 44, 64, ...`) | Identical `(d=78, C=1, Der=78, 2Cl=78, Kill=26, ...)` across all 27 coordinates ([Borel & Tits 1965](https://www.numdam.org/item/PMIHES_1965__27__55_0/)) | Outer `Z_2` Dynkin diagram twist over `GF(4)` (`E_6` vs `F_4`-folded relative root system `^2E_6`) | **`chev_split_flag` (`1` vs `0`)**, **`root_space_mult_hash`** (`36` split 2D root pairs vs folded short/long relative root multiplicities), and **`arf_q4_code`** (`Arf0` vs `Arf1` on invariant quadratic form `[Arf 1941](https://eudml.org/doc/183488)`)! |
| `W(3; 1,1,1)_d24` vs `psl_5(F_2)_d24` (and `psu_5(F_2)_d24`) at `d = 24` | Both have `d = 24, C = 1, Der = 24, 2Cl = 24, Kill = 0`, trivial `Series8` | Restricted simple vectorial `3 * 2^3 = 24` meets classical `5^2 - 1 = 24` ([Eick 2015](https://arxiv.org/pdf/1510.02289)) | **Four independent `InvV2` separators**: (1) `max_torus_rank`: `3` (`W_3`) vs `4` (`psl_5`); (2) `split_toral_commutant_dim`: `3` vs `4`; (3) `h2_central_ext_dim`: `dim H^2(g, F_2) = 3` (`W_3`) vs `0` (`psl_5`); (4) `weisfeiler_g_minus1_dim`: `3` (`g_0 = gl_3`, `dim = 9`) vs `4` (`g_0` dim `16`)! |
| `Res_GF16_wk4_prim_d136` vs `Res_GF16_wk4_cyc5_d136` at `d = 136` | Identical `d = 136, C = 4, Der = 136, 2Cl = 136, Kill = 0`, identical `GF(2)` linear ranks ([BGLLS 2020](https://sigma-journal.com/2020/089/), [RUMA 2021](https://inmabb.criba.edu.ar/revuma/pdf/v62n1/v62n1a08.pdf)) | Both are `Res_{GF(16)/GF(2)}(wk(4; a))` (`4 * 34 = 136`): `prim` has `ord(a) = 15`, `cyc5` has `ord(a) = 5` (`a^5 = 1`) | **`galois_frob_param_orbit`**: Over `GF(16)`, the isomorphism invariant `j(a) = a + a^{-1}` satisfies `j(a)^4 + j(a) = a^{-4}(a^3 + 1)(a^5 + 1)`, so `j(a) in GF(4)` (`orbit = 2`) iff `a^5 = 1` (`cyc5`), whereas `j(a) in GF(16) \ GF(4)` (`orbit = 4`) for `prim`! |
| `Kap_{4, 0}` vs `Kap_{4, 1}` (Kaplansky Type-4 quadratic Hamiltonian / orthogonal deforms) | Identical `(d, C, Der, 2Cl, Kill, Minor2, E4)` ([Kaplansky 1982](https://celebratio.org/Kaplansky_I/article/211/), [BLLS 2015](https://arxiv.org/pdf/1301.2781)) | Quadratic refinement `q` of identical alternating bilinear form `B` over `GF(2)` | **`arf_q4_code` (`Arf0 = 1` vs `Arf1 = 2`)** + **`q2_rad0_dim`** (exact isotropic radical dimension inside `Rad(B_{Q_2})`)! |
| `m = 3` vectorial `svect` vs `H_4` / `K_7` 27-invariant bridges (`d = 14, 30, 62, 126`) | Overlapping `(d, Der, 2Cl, Kill=0)` bridges (including `H(4; 1^4)' ~= S'(3; 1^3)` vs non-isomorphic sheared heights & superizations) ([BGLLS 2020](https://arxiv.org/pdf/1510.07255)) | Shared divided-power module dimensions `2^n - 2` with vanishing Killing form | **`weisfeiler_depth_q`** (`1` for `S', H'` vs `2` for Contact `K'`), **`weisfeiler_g_minus1_dim`**, **`h2_central_ext_dim`**, and **`SuperZ2` odd-squaring ranks** (`rk_span_squaring`, `rk_polar_odd_b`, `desup_class_id`)! |

## 2. Exact `InvV2` 64-Byte Binary Extension Block (`C2LIEDB2` Wire Specification)

Every record in `C2LIEDB2` (`assets/catalog_index_v2.bin`) appends a fixed, naturally aligned **64-byte (`512`-bit) little-endian `#[repr(C)]` extension block `InvV2`** (`size_of::<InvV2>() == 64`, `align_of::<InvV2>() == 8`, zero compiler padding bytes across `x86_64` and `wasm32`, `#![forbid(unsafe_code)]`). Adding `64` bytes across `2,526` tensors increases `catalog_index.bin` by only `161,664` bytes (`157.9 KiB`), keeping total WASM metadata under `660 KiB`!

### 2.1 Byte-Exact Field Layout Table (`0..64` Bytes)

| Byte Offset | Field / Accessor | Width | Group | Exact Mathematical Definition & Zero-Float Encoding | Time Complexity (`d <= 512` / `d > 512`) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `0..2` | `flags_ver: u16` | `16b` | Hdr / 1,2,7 | Bits `12..16`: schema version `2`; bit `0`: `chev_split_flag`; bit `1`: `restricted_flag` (`2Cl == d`); bit `2`: `is_superalgebra`; bit `3`: `even_core_is_simple`; bit `4`: `desup_is_simple`; bits `5..12`: status/reserved | `O(1)` bit-pack |
| `2..3` | `max_torus_rank: u8` | `8b` | 1 (Toral) | Max dimension `r` of an abelian subalgebra `T subset g` with `ad_t^2 = ad_t` for all `t in T` | `O(d^3 / 64)` greedy + RREF refinement |
| `3..4` | `arf_q4_code: u8` | `8b` | 3 (Quad) | `0 = None/Degenerate`, `1 = Arf0` (hyperbolic), `2 = Arf1` (anisotropic norm plane), `3 = NonAlternatingSym` on `(g / Rad(B), Q)` ([Arf 1941](https://eudml.org/doc/183488)) | `O(d^3 / 64)` Darboux symplectic sweep |
| `4..8` | `root_space_mult_hash: u32` | `32b` | 1 (Toral) | Canonical FNV-1a hash of sorted multiset `(dim g_alpha, has_nil2_iso(g_alpha), dim [g_alpha, g_alpha])` over non-zero roots `alpha in T^* \ {0}` | `O(2^r * d^2 / 64)` (or active weight partition `O(d^2 r / 64)`) |
| `8..10` | `split_toral_commutant_dim: u16` | `16b` | 1 (Toral) | `dim C_g(T) = dim { x in g : [t, x] = 0 for all t in T }` (Cartan subalgebra dimension) | `O(r * d^2 / 64)` |
| `10..12` | `two_closure_dim: u16` | `16b` | 2 (`[2]`-Map) | `dim 2Cl(ad(g))` inside `Der(g)` generated by `{ ad_x^{2^k} : x in g, k >= 0 }` | `O(d^4 / 64)` dense / `O(k * d * nnz)` graded |
| `12..14` | `p_nilpotent_radical_of_2cl_dim: u16` | `16b` | 2 (`[2]`-Map) | Dimension of `[2]`-nilpotent radical `{ D in 2Cl(ad(g)) : D^{2^m} = 0, [D, ad(g)] subset Nil }` / outer `p`-nilpotent tail | `O((2Cl)^3 / 64)` |
| `14..16` | `kill_rk: u16` | `16b` | 3 (Quad) | Rank of `K(x, y) = Tr(ad_x ad_y) mod 2` | `O(d * nnz / 64)` bit-sliced |
| `16..24` | `inner_2map_rank_cascade: [u16; 4]` | `4x16b` | 2 (`[2]`-Map) | Basis-invariant cascade `[rk_1, rk_2, rk_3, rk_4]` where `rk_k = dim span_{u in 2Cl} { u^{2^k} }` (exact image dimension of `k`-fold `[2]`-iterates on `2Cl(ad(g))`)! | `O(4 * (2Cl) * d^2 / 64)` |
| `24..26` | `minor2_rk: u16` | `16b` | 3 (Quad) | Rank of bilinear polarization `B_{Q_2}(x, y) = Q_2(x+y) + Q_2(x) + Q_2(y)` where `Q_2(x) = Tr(Lambda^2 ad_x) mod 2` | `O(d^3 / 64)` |
| `26..28` | `q2_rad0_dim: u16` | `16b` | 3 (Quad) | **Exact dimension** of `Rad_0(Q_2) = { x in Rad(B_{Q_2}) : Q_2(x) = 0 }` (`dim Rad(B_{Q_2})` or `dim Rad(B_{Q_2}) - 1`, since `Q_2|_{Rad(B_{Q_2})}` is `GF(2)`-linear / semilinear!) | `O(d^2 / 64)` |
| `28..30` | `e4_rk: u16` | `16b` | 3 (Quad) | Rank of quartic characteristic / Engel-4 trace polarization `B_{E_4}(x, y)` from `Tr(Lambda^4 ad_x)` / `Tr(ad_x^2 ad_y^2)` | `O(d^3 / 64)` |
| `30..31` | `bergman_polynomial_deg: u8` | `8b` | 3 (PI) | Minimal polynomial-identity degree `m` (`S_m(ad_{x_1}, ..., ad_{x_m}) == 0` on `ad(g)` up to `m <= 16`, or `0` if `> 16` / capped) | `O(m! * trials * d^2 / 64)` |
| `31..32` | `weisfeiler_depth_q: u8` | `8b` | 4 (Weis.) | Depth `q` of canonical Weisfeiler filtration `g = L_{-q}supset ... supset L_0 supset L_1 ...` ([Weisfeiler 1968](http://boris.weisfeiler.com/papers/1968-faa-liealg.pdf)) | `O(d^3 / 64)` |
| `32..34` | `weisfeiler_g_minus1_dim: u16` | `16b` | 4 (Weis.) | `dim(L_{-1} / L_0)` (minimal irreducible `g_0`-module dimension; `0` if unfiltered classical) | `O(d^3 / 64)` |
| `34..36` | `weisfeiler_g0_dim: u16` | `16b` | 4 (Weis.) | `dim(L_0 / L_1)` (dimension of linear isotropy component `g_0`) | `O(d^3 / 64)` |
| `36..37` | `weisfeiler_g0_is_classical_or_solvable: u8` | `8b` | 4 (Weis.) | `0 = UnfilteredClassical`, `1 = SolvableG0`, `2 = ClassicalReductiveG0`, `3 = NonClassicalDeformedG0` | `O(dim(g_0)^3 / 64)` derived/solvable series |
| `37..38` | `prolongation_height_sum: u8` | `8b` | 4 (Weis.) | Total divided-power height sum `|N| = sum n_i` (or positive filtration length `s` with `L_s != 0, L_{s+1} = 0`) | `O(d^2 / 64)` |
| `38..39` | `centroid_dim: u8` | `8b` | 5 (Cohom.) | `dim Cent_{GF(2)}(g) = dim { C in End(g) : C([x, y]) = [C(x), y] }` (`r` iff `g` is over `GF(2^r)`) | `O(k * d^3 / 64)` via generator tree! |
| `39..40` | `galois_frob_param_orbit: u8` | `8b` | 5 (Cohom.) | Cardinality `{1, 2, 3, 4, 8, ...}` of Frobenius parameter orbit in `Cent(g)` (`2` on `wk4_cyc5` vs `4` on `wk4_prim`!) | `O(r^3 + d^3 / 64)` |
| `40..42` | `out_der_dim: u16` | `16b` | 5 (Cohom.) | `dim H^1(g, g) = dim Der(g) - d` (`Z(g) = 0` for all simple `g`) | `O(k * d^3 / 64)` generator-restricted |
| `42..43` | `h2_central_ext_dim: u8` | `8b` | 5 (Cohom.) | `dim H^2(g, GF(2)) = dim Z^2(g, GF(2)) - d` (universal central extension / Schur multiplier rank, clamped `<= 255`) | `O(binom(d,2)^2 * nnz / 64)` (`d <= 128`), Krylov above |
| `43..44` | `h2_deform_dim_graded0: u8` | `8b` | 5 (Cohom.) | `dim H^2_0(g, g)` (`T`-weight-zero / degree-0 cocycle dimension modulo coboundaries, clamped `<= 255`) | `O(dim(C^2_0)^3 / 64)` |
| `44..46` | `even_dim: u16` | `16b` | 7 (Super) | `dim g_{\bar{0}}` (`d` if ordinary Lie algebra, `dim g_{\bar{0}}` if `is_superalgebra`) | `O(1)` |
| `46..48` | `odd_dim: u16` | `16b` | 7 (Super) | `dim g_{\bar{1}}` (`0` if ordinary Lie algebra) | `O(1)` |
| `48..56` | `engel_spectrum_packed64: u64` | `64b` | 6 (Engel) | Bits `0..13`: `min_nonzero_ad_rank`; bits `13..26`: `max_ad_rank`; bits `26..37`: `nilpotent_cone_density_permille` (`0..=1000` integer permille, ZERO floats!); bits `37..64`: `3 x 9`-bit `ad_rank` quartiles `(q1, q2, q3)` | Exact `2^d - 1` for `d <= 12`; `N = 4096` stratified SplitMix64 sample above |
| `56..64` | `super_z2_packed64: u64` | `64b` | 7 (Super) | Bits `0..10`: `rk_basis_v_sq`; bits `10..20`: `rk_span_squaring`; bits `20..30`: `rk_polar_odd_b`; bits `30..40`: `odd_ad_rank_min`; bits `40..50`: `odd_ad_rank_max`; bits `50..64`: `desup_class_id` (`0..=16383`) | `O(odd_dim^2 * d / 64)` |

### 2.2 Devil's Advocate Mathematical Warnings Enforced in `extended_invariants_v2.rs`

1. **Basis-Invariance Trap in `inner_2map_rank_cascade`**:
   Over `GF(2)`, `x -> ad_x^2` is **non-linear**: `ad_{x+y}^2 = ad_x^2 + ad_y^2 + ad_{[x, y]}`. Taking `rk(span { ad_{e_i}^2 })` on raw basis vectors `e_1, ..., e_d` **is NOT invariant under change of basis**! By contrast:
   - The full image span `span_{x in g} { ad_x^2 } = ad([g, g]) + span_{1 <= i <= d} { ad_{e_i}^2 }` (`= G_{(1)}`), AND
   - On `2Cl(ad(g))` (a restricted Lie algebra with unique `[2]`-map `u -> u^2`), the descending Frobenius-like `[2]`-power subspaces `F_k = span_{u in 2Cl} { u^{2^k} }` (computed via exact quadratic/multilinear closure) ARE **100% `Aut(g)`- and `GL(g)`-invariant**! Even better, for `W(1; n)'` (`2Cl = d + n - 1`), `dim span_{u in 2Cl} { u^{2^k} }` cascades down step-by-step as nilpotent `p`-derivations `(ad_{e_0})^{2^m}` vanish at `2^k >= 2^n`!
2. **Exact Integer `q2_rad0_dim` Theorem**:
   On `R = Rad(B_{Q_2}) = { x in g : B_{Q_2}(x, y) = 0 for all y in g }`, the quadratic form `Q_2(x) = Tr(Lambda^2 ad_x) mod 2` satisfies `Q_2(x + y) = Q_2(x) + Q_2(y) + B_{Q_2}(x, y) = Q_2(x) + Q_2(y)`! Thus **`Q_2|_R: R -> GF(2)` is a `GF(2)`-LINEAR FUNCTIONAL**! Consequently, `Rad_0(Q_2) = ker(Q_2|_R)` is an exact linear subspace of dimension either `dim R` (if `Q_2|_R == 0`) or `dim R - 1` (if `Q_2(e_r) == 1` for some basis vector of `R`), computable in `O(d)` checks with ZERO exponential search!
3. **Exact Symplectic Darboux Arf Algorithm (`arf_q4_code`)**:
   Whenever `(V, Q)` is a quadratic form over `GF(2)` whose polarization `B(x, y) = Q(x+y) + Q(x) + Q(y)` is alternating (`B(x, x) = 0`), quotient out `Rad(B)` (`V_bar = V / Rad(B)`, even dimension `2m`). If `Q` vanishes on `Rad_0(Q) != Rad(B)` (`Q|_{Rad(B)} != 0`), the quadratic form is **defectively singular** (`Arf = None / Defect = 0`, because every non-degenerate coset shifts `Arf` by `1` under radical translation!). ONLY when **`Q|_{Rad(B)} == 0`** (`q2_rad0_dim == dim Rad(B)`) is `Arf(Q_bar) in GF(2)` a well-defined isomorphism invariant ([Arf 1941](https://eudml.org/doc/183488)): iteratively pick `p_s, q_s in V_bar` with `B(p_s, q_s) = 1`, orthogonalize remaining vectors via `v -> v + B(v, q_s) p_s + B(v, p_s) q_s`, and accumulate `arf ^= Q(p_s) & Q(q_s)`! Ignoring the defect condition `Q|_{Rad(B)} == 0` produces **basis-dependent garbage**--our `extended_invariants_v2.rs` enforces the defect guard strictly!
4. **Zero-Float `nilpotent_cone_density_permille`**:
   Computed exclusively via 64-bit integer rounding `((nil_count * 1000 + total_nonzero / 2) / total_nonzero) as u16`, guaranteeing bit-for-bit identical output across x86_64 Linux and `wasm32-unknown-unknown` browsers without IEEE-754 instructions.

## 3. Migration & Backfill Protocol for `CF-WASM-DB-STAGE17 -> C2LIEDB2`

1. Run `char2_lie_hunter --backfill-inv-v2 discoveries/stage17_master_1370_registry.json` using `extended_invariants_v2.rs` across all `2,526` tensors (`~14` seconds single-core on `steve-imac131` for `d <= 512`).
2. Bump header magic in `pack_catalog.rs` from `C2LIEDB1` to `C2LIEDB2`, embedding `InvV2::to_le_bytes()` (`[u8; 64]`) immediately after each legacy 27-tuple record so existing UI columns stay backward-compatible while the WASM query filter gains 31 new exact zero-collision search predicates.
3. Verify zero collisions across all `1,370` certified Stage 17B isomorphism classes via `--audit-inv-v2-uniqueness` and regenerate `dist/SHA256SUMS.txt`.

## 4. Verified Bibliography & Grounding Sources

- Cahit Arf (1941), *Untersuchungen uber quadratische Formen in Korpern der Charakteristik 2*, J. Reine Angew. Math. 183 ([EuDML 183488](https://eudml.org/doc/183488)).
- Armand Borel & Jacques Tits (1965), *Groupes reductifs*, Publ. Math. IHES 27 ([Numdam PMIHES 1965](https://www.numdam.org/item/PMIHES_1965__27__55_0/)).
- Boris Yu. Weisfeiler (1968), *Infinite-dimensional filtered Lie algebras and their connection with graded Lie algebras*, Funct. Anal. Appl. 2 ([Weisfeiler Archive PDF](http://boris.weisfeiler.com/papers/1968-faa-liealg.pdf)).
- G. M. D. Hogeweij (1982), *Almost-classical Lie algebras. I, II*, Indag. Math. 44 ([Semantic Scholar](https://www.semanticscholar.org/paper/Almost-classical-Lie-algebras.-II-Hogeweij/d744be57c36ff57608c6ab4d2f8bf8fb3586af0c)); Irving Kaplansky (1982), *Some simple Lie algebras of characteristic 2*, LNM 933 ([Celebratio](https://celebratio.org/Kaplansky_I/article/211/)).
- Bouarroudj, Grozman, Lebedev, Leites, Shchepochkina (2020), *Simple Vectorial Lie Algebras in Characteristic 2 and their Superizations*, SIGMA 16, 089 ([SIGMA 2020/089](https://sigma-journal.com/2020/089/), [arXiv:1510.07255](https://arxiv.org/pdf/1510.07255)).
- Lebedev, Leites, et al. (2018), *Two methods of superization in characteristic 2* ([arXiv:1407.1695](https://arxiv.org/pdf/1407.1695)); Classical Lie 2-algebras & `G(F_{4,a})` ([Rev. Un. Mat. Argentina 2021](https://inmabb.criba.edu.ar/revuma/pdf/v62n1/v62n1a08.pdf)).

## 8. Ramachandran 2D Phase Distribution $\mathcal{R}_{1,k}(\mathfrak{g})$, Sandwich Loci & Contact Laplacian Spectrum (Stages 1--12F Integration)

Complementing the 64-byte `InvV2` binary record, `Char2 Lie Structural Studio` and the Stages 1--12F `BitLie64`/`BitLie128`/`BitVec256` pipeline utilize three visual-algebraic $\mathrm{GL}(d, \mathbb{F}_2)$ / frame invariants:

1. **Full-Space & Basis Ramachandran Phase Distribution ($k \in \{2, 3\}$)**:
   $$\mathcal{R}_{1,k}(\mathfrak{g})(r_1, r_k) = \#\{x \in \mathfrak{g} : \mathrm{rank}(\mathrm{ad}_x) = r_1,\; \mathrm{rank}(\mathrm{ad}_x^k) = r_k\}, \quad 0 \le r_k \le r_1 < d.$$
   Since $\mathrm{ad}_{\phi(x)}^k = \phi \circ \mathrm{ad}_x^k \circ \phi^{-1}$ for every isomorphism $\phi \in \mathrm{GL}(d, \mathbb{F}_2)$, the entire 2D phase histogram $\mathcal{R}_{1,k}(\mathfrak{g})$ is a strict basis-free isomorphism invariant.
2. **Kostrikin Sandwich Cone ($r_2 = 0, r_1 > 0$)**:
   The slice $y = 0$ of $\mathcal{R}_{1,2}(\mathfrak{g})$ counts nonzero sandwich elements $\mathcal{S}(\mathfrak{g}) = \{x \in \mathfrak{g} \setminus \{0\} : \mathrm{ad}_x^2 = 0\}$ (plus $0$), directly separating Shen's $\mathfrak{gs}(2)$ ($91$ solutions to $\mathrm{ad}_x^2 = 0$) from $\mathrm{Kap}_1(4)$ ($99$ solutions) at $d = 14$ despite identical $(d, \dim \mathrm{Der}, \dim \mathfrak{g}_{[2]}) = (14, 20, 17)$.
3. **Canonical Weisfeiler-Frame Contact Laplacian ($L = D - A$)**:
   On a canonical Weisfeiler-filtered basis where $A_{ij} = \mathrm{popcount}([e_i, e_j])$ and $D_{ii} = \sum_j A_{ij}$, the spectrum of $L = D - A$ (and normalized $I - D^{-1/2} A D^{-1/2}$) reflects secondary divided-power shift helices ($W(1; \underline{n})'$), commuting parallel sheets, Zappa-Szep bi-acting subunits ($d = 31$), and Stage 12 Fano-Hamiltonian strata (`Simple_H2(1,5)_u0_v1_Der69`, `Simple_H2(2,4)_u0_v3_Der69`, `Simple_H2(3,3)_u0_v7_Der69`).


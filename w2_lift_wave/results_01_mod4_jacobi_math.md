# Exact Mod-4 Skew-Symmetric Jacobi Lift Formulation over W_2(F_2) = Z/4Z

- **Subtask:** `subtask_01_mod4_jacobi_math`
- **Target Repository:** `char2_lie_hunter`
- **Codebase Cross-Reference:** `src/anabelian_la2_sieve.rs` (Phase 1 lines 739-886; Phase 2 lines 4316-4593; restricted 2-envelope lines 556-601)
- **Encoding:** Strict 7-bit ASCII

---

## 1. Flat Skew-Symmetric Lift Parameterization over W_2(F_2) = Z/4Z

### 1.1 Base F_2 Lie Algebra Setup

Let `L` be a finite-dimensional Lie algebra of dimension `d >= 1` over `F_2` with ordered basis `{e_0, e_1, ..., e_{d-1}}` and sparse structure constants `c_{ij}^k in F_2 = {0, 1}` defined by:

```text
[e_i, e_j] = sum_{k=0}^{d-1} c_{ij}^k * e_k,    0 <= i, j < d.
```

Because `L` is a valid Lie algebra over `F_2`, its structure constants satisfy:

1. **Strict alternation (characteristic-2 skew-symmetry):**
   ```text
   c_{ii}^k = 0  (all i, k)     and     c_{ij}^k = c_{ji}^k  (all i, j, k).
   ```
   (Since `-1 = +1 (mod 2)`, `[x, x] = 0` for all `x in L` requires both diagonal vanishing `c_{ii}^k = 0` and symmetry `c_{ij}^k = c_{ji}^k`.)
2. **F_2 Jacobi identity:** For all `0 <= i, j, k, l < d`,
   ```text
   J_{ijk}^l(c) := sum_{m=0}^{d-1} ( c_{ij}^m * c_{mk}^l
                                   + c_{jk}^m * c_{mi}^l
                                   + c_{ki}^m * c_{mj}^l ) = 0 (mod 2).
   ```

### 1.2 Flatness and Strict Skew-Symmetry over Z/4Z

The length-2 Witt ring over `F_2` is `W_2(F_2) = Z/4Z`, fitting into the square-zero thickening exact sequence:

```text
0 ---> F_2 ---(*2)---> Z/4Z ---(mod 2)---> F_2 ---> 0.
```

A **flat, skew-symmetric Lie algebra lift** `L_tilde` of `L` over `Z/4Z` consists of:

1. **Flatness:** `L_tilde` is a flat (equivalently free, since `Z/4Z` is local Artinian) `Z/4Z`-module with reduction isomorphism `L_tilde (x)_{Z/4Z} F_2 ~= L`. Fixing a lifted `Z/4Z`-basis `{e_tilde_0, ..., e_tilde_{d-1}}`, we identify `L_tilde ~= (Z/4Z)^d`.
2. **Bracket reduction:** A `Z/4Z`-bilinear bracket `[e_tilde_i, e_tilde_j]_tilde = sum_{k=0}^{d-1} c_tilde_{ij}^k * e_tilde_k` with structure constants `c_tilde_{ij}^k in Z/4Z` satisfying
   ```text
   c_tilde_{ij}^k = c_{ij}^k (mod 2)    for all 0 <= i, j, k < d.
   ```
3. **Strict alternation (skew-symmetry over Z/4Z):** `[x, x]_tilde = 0 (mod 4)` for all `x = sum_i a_i e_tilde_i in L_tilde`. Expanding
   ```text
   [x, x]_tilde = sum_i a_i^2 [e_tilde_i, e_tilde_i]_tilde
                + sum_{i < j} a_i a_j ( [e_tilde_i, e_tilde_j]_tilde
                                      + [e_tilde_j, e_tilde_i]_tilde )
   ```
   shows that strict alternation over `Z/4Z` holds if and only if BOTH conditions hold:
   ```text
   (S1) c_tilde_{ii}^k = 0 (mod 4)                for all 0 <= i, k < d,
   (S2) c_tilde_{ij}^k + c_tilde_{ji}^k = 0 (mod 4)  for all 0 <= i, j, k < d.
   ```
   *(Remark on 2-torsion subtlety: Because `2` is not invertible in `Z/4Z`, weak anti-symmetry `c_tilde_{ij}^k = -c_tilde_{ji}^k (mod 4)` alone permits nonzero 2-torsion diagonal terms `c_tilde_{ii}^k = 2 (mod 4)`, which violate `[e_tilde_i, e_tilde_i]_tilde = 0 (mod 4)` and break strict alternation. Condition (S1) is mandatory for a genuine Lie algebra over `Z/4Z`.)*
4. **Mod-4 Jacobi identity:** For all `0 <= i, j, k, l < d`,
   ```text
   sum_{m=0}^{d-1} ( c_tilde_{ij}^m * c_tilde_{mk}^l
                   + c_tilde_{jk}^m * c_tilde_{mi}^l
                   + c_tilde_{ki}^m * c_tilde_{mj}^l ) = 0 (mod 4).
   ```

### 1.3 Carry-Bit Parameterization `c_tilde = s + 2 * x (mod 4)`

Fix any **skew-symmetric sign lift** `s_{ij}^k in {-1, 0, 1}` (viewed in `Z/4Z` as `{3, 0, 1}`) of `c_{ij}^k` satisfying:

```text
s_{ii}^k = 0,     s_{ji}^k = -s_{ij}^k,     s_{ij}^k = c_{ij}^k (mod 2).
```

The canonical ordered sign lift (implemented in `src/anabelian_la2_sieve.rs`, lines 772-780 and 4369-4399) is:

```text
s_{ij}^k =  0  if i == j or c_{ij}^k == 0,
            +1 if i < j  and c_{ij}^k == 1,
            -1 (= 3 mod 4) if i > j and c_{ij}^k == 1.
```

Since any lift `c_tilde_{ij}^k in Z/4Z` has the same parity as `s_{ij}^k`, every candidate bracket is uniquely parameterized as:

```text
c_tilde_{ij}^k = s_{ij}^k + 2 * x_{ij}^k (mod 4),      x_{ij}^k in F_2 = {0, 1},
```

where `x_{ij}^k` are the unknown **Witt-2 carry bits**. Enforcing (S1) and (S2) on `c_tilde_{ij}^k = s_{ij}^k + 2 * x_{ij}^k (mod 4)`:

- From (S1) and `s_{ii}^k = 0`:
  ```text
  2 * x_{ii}^k = 0 (mod 4)   <==>   x_{ii}^k = 0 in F_2.
  ```
- From (S2) and `s_{ij}^k + s_{ji}^k = 0`:
  ```text
  2 * (x_{ij}^k + x_{ji}^k) = 0 (mod 4)   <==>   x_{ij}^k + x_{ji}^k = 0 (mod 2)
                                          <==>   x_{ji}^k = x_{ij}^k in F_2.
  ```

Notice that because `-2 = +2 (mod 4)`, an alternating `2 * (Z/4Z)` perturbation `2 * x_{ij}^k` is automatically **symmetric** in `(i, j)` with zero diagonal over `F_2`. Consequently, the carry tensor `x` is canonically an alternating 2-cochain:

```text
x in C^2(L, L) = Hom_{F_2}(/\^2 L, L),
```

with exactly `N = C(d, 2) * d = d^2 * (d - 1) / 2` independent `F_2` unknowns:

```text
{ x_{uv}^r in F_2 : 0 <= u < v < d,  0 <= r < d },
```

extended by `x_{vu}^r := x_{uv}^r` and `x_{uu}^r := 0`.

---

## 2. Exact Inhomogeneous F_2 Linear System `A * x = b`

### 2.1 Mod-4 Expansion and Cancellation of the Quadratic Term

For any quadruple `(i, j, k, l) in {0, ..., d-1}^4`, define the lifted Jacobiator modulo 4:

```text
J_tilde_{ijk}^l := sum_{m=0}^{d-1} ( c_tilde_{ij}^m * c_tilde_{mk}^l
                                   + c_tilde_{jk}^m * c_tilde_{mi}^l
                                   + c_tilde_{ki}^m * c_tilde_{mj}^l ) (mod 4).
```

Substitute `c_tilde_{ab}^c = s_{ab}^c + 2 * x_{ab}^c` into each quadratic product:

```text
c_tilde_{ij}^m * c_tilde_{mk}^l
  = (s_{ij}^m + 2 * x_{ij}^m) * (s_{mk}^l + 2 * x_{mk}^l)
  = s_{ij}^m * s_{mk}^l
    + 2 * s_{ij}^m * x_{mk}^l
    + 2 * x_{ij}^m * s_{mk}^l
    + 4 * x_{ij}^m * x_{mk}^l.
```

Modulo 4, two exact simplifications occur:

1. **Quadratic collapse:** `4 * x_{ij}^m * x_{mk}^l = 0 (mod 4)` identically.
2. **Mod-2 projection on linear coefficients:** Since `s_{ab}^c = c_{ab}^c (mod 2)`, we have `2 * s_{ab}^c = 2 * c_{ab}^c (mod 4)`.

Therefore, modulo 4:

```text
c_tilde_{ij}^m * c_tilde_{mk}^l
  = s_{ij}^m * s_{mk}^l + 2 * ( c_{ij}^m * x_{mk}^l + x_{ij}^m * c_{mk}^l ) (mod 4).
```

Summing over `m = 0, ..., d-1` and cyclically over `(i, j, k)` gives:

```text
J_tilde_{ijk}^l = J_{ijk}^l(s)
                + 2 * sum_{m=0}^{d-1} ( c_{ij}^m * x_{mk}^l + x_{ij}^m * c_{mk}^l
                                      + c_{jk}^m * x_{mi}^l + x_{jk}^m * c_{mi}^l
                                      + c_{ki}^m * x_{mj}^l + x_{ki}^m * c_{mj}^l ) (mod 4),
```

where the fixed-lift integer Jacobiator is:

```text
J_{ijk}^l(s) := sum_{m=0}^{d-1} ( s_{ij}^m * s_{mk}^l
                                + s_{jk}^m * s_{mi}^l
                                + s_{ki}^m * s_{mj}^l ) in Z.
```

Because `s_{ab}^c = c_{ab}^c (mod 2)` and `L` satisfies the `F_2` Jacobi identity, `J_{ijk}^l(s) = J_{ijk}^l(c) = 0 (mod 2)` is **always an even integer**. Dividing the congruence `J_tilde_{ijk}^l = 0 (mod 4)` by `2` yields an exact linear equation over `F_2`:

```text
sum_{m=0}^{d-1} ( c_{ij}^m * x_{mk}^l + c_{jk}^m * x_{mi}^l + c_{ki}^m * x_{mj}^l
                + x_{ij}^m * c_{mk}^l + x_{jk}^m * c_{mi}^l + x_{ki}^m * c_{mj}^l )
  = (J_{ijk}^l(s) / 2) (mod 2).
```

*(Note on Jacobi sign convention: The alternative bracket convention `[e_i, [e_j, e_k]_tilde]_tilde + cyc` equals `sum_m (c_tilde_{jk}^m c_tilde_{im}^l + cyc) = -J_tilde_{ijk}^l (mod 4)` by (S2). Since `-0 = 0 (mod 4)` and `-2 = +2 (mod 4)`, both conventions produce the exact same residue mod 4 and the exact same right-hand side `b` in `F_2`.)*

### 2.2 Reduction from `d^4` Quadruples to `C(d, 3) * d` Ordered Triples

We check that strict skew-symmetry of `c_tilde` makes `J_tilde_{ijk}^l` strictly alternating in `(i, j, k)` over `Z/4Z`:

- **Cyclic invariance:** `J_tilde_{jki}^l = J_tilde_{ijk}^l` identically.
- **Transposition anti-symmetry:** Using `c_tilde_{ba}^m = -c_tilde_{ab}^m (mod 4)`,
  ```text
  J_tilde_{jik}^l = sum_m ( c_tilde_{ji}^m c_tilde_{mk}^l
                          + c_tilde_{ik}^m c_tilde_{mj}^l
                          + c_tilde_{kj}^m c_tilde_{mi}^l )
                  = -J_tilde_{ijk}^l (mod 4).
  ```
- **Repeated-index vanishing:** For `i = j` (and any `k`), `c_tilde_{ii}^m = 0` and `c_tilde_{ki}^m = -c_tilde_{ik}^m (mod 4)` yield:
  ```text
  J_tilde_{iik}^l = sum_m ( 0 * c_tilde_{mk}^l
                          + c_tilde_{ik}^m * c_tilde_{mi}^l
                          + (-c_tilde_{ik}^m) * c_tilde_{mi}^l ) = 0 (mod 4)
  ```
  identically (in fact identically `0` in `Z`), and similarly for `j = k` or `k = i`.

*(Contrast: A non-skew-symmetric lift `s_{ji}^k = +s_{ij}^k in {0, 1}` fails this cancellation because `J_{iik}^l(s) = 2 * sum_m c_{ik}^m c_{mi}^l` can be `2 (mod 4)`! Strict skew-symmetry `s_{ji}^k = -s_{ij}^k` is therefore essential for `Omega_2` to lie in `C^3(L, L) = Hom(/\^3 L, L)`.)*

Consequently, all `d^4` mod-4 Jacobi equations are completely equivalent to the `M = C(d, 3) * d` ordered-triple equations:

```text
0 <= i < j < k < d,      0 <= l < d.
```

### 2.3 Explicit Matrix `A`, Vector `b`, and Identification with `d_2`

Enumerate:

- The `P = C(d, 2)` ordered pairs `p = pid(u, v)` for `0 <= u < v < d`, indexing the `N = P * d` columns by `col(u, v; r) = pid(u, v) * d + r` (`0 <= r < d`).
- The `T = C(d, 3)` ordered triples `t = tid(i, j, k)` for `0 <= i < j < k < d`, indexing the `M = T * d` rows by `row(i, j, k; l) = tid(i, j, k) * d + l` (`0 <= l < d`).

Define the right-hand side vector `b in F_2^M` (equivalently the 3-cochain `Omega_2(s) in C^3(L, L)`):

```text
b_{row(i, j, k; l)} := ( J_{ijk}^l(s) / 2 ) mod 2
                     = ( (J_{ijk}^l(s) mod 4) >> 1 ) & 1.
```

Define the `M x N` matrix `A` over `F_2`. Using Kronecker delta notation `delta_{P}` (`1` if condition `P` holds, `0` otherwise) and remembering `c_{ab}^c = c_{ba}^c` over `F_2`, the `(row(i, j, k; l), col(u, v; r))` entry of `A` is:

```text
A_{(i,j,k; l), (u,v; r)} = [
    delta_{(u,v),(i,j)} * c_{rk}^l
  + delta_{(u,v),(j,k)} * c_{ri}^l
  + delta_{(u,v),(i,k)} * c_{rj}^l
  + delta_{r, l} * (
        delta_{u,k} * c_{ij}^v + delta_{v,k} * c_{ij}^u
      + delta_{u,i} * c_{jk}^v + delta_{v,i} * c_{jk}^u
      + delta_{u,j} * c_{ki}^v + delta_{v,j} * c_{ki}^u
    )
] (mod 2).
```

Comparing the left-hand side `(A * x)_{row(i, j, k; l)}` against the Chevalley-Eilenberg coboundary operator `d_2 : C^2(L, L) -> C^3(L, L)` for the adjoint module `L` over `F_2`:

```text
(d_2 x)(e_i, e_j, e_k)
  = [e_i, x(e_j, e_k)] + [e_j, x(e_k, e_i)] + [e_k, x(e_i, e_j)]
  + x([e_i, e_j], e_k) + x([e_j, e_k], e_i) + x([e_k, e_i], e_j),
```

its `e_l`-coordinate is identically:

```text
(d_2 x)_{ijk}^l = sum_{m=0}^{d-1} ( x_{jk}^m c_{im}^l + x_{ki}^m c_{jm}^l + x_{ij}^m c_{km}^l
                                  + c_{ij}^m x_{mk}^l + c_{jk}^m x_{mi}^l + c_{ki}^m x_{mj}^l ) (mod 2)
                = (A * x)_{row(i, j, k; l)}.
```

Hence:

```text
Theorem 1 (Exact Mod-4 Lift Linearization).
  A finite-dimensional F_2 Lie algebra L admits a flat, skew-symmetric Lie
  algebra lift to W_2(F_2) = Z/4Z if and only if the inhomogeneous F_2 linear
  system
      A * x = b    (equivalently, d_2(x) = Omega_2(s) in C^3(L, L))
  is consistent, i.e., if and only if
      b in col(A) = im(d_2) = B^3(L, L).
```

### 2.4 Affine Solution Space and `H^2(L, L)` Torsor Structure

When `A * x = b` is consistent with a particular solution `x_0`:

1. **All fixed-basis lifts:** The set of all carry-bit solutions is the affine subspace `x_0 + ker(A) = x_0 + Z^2(L, L)` of cardinality `2^{dim Z^2(L, L)}`.
2. **Equivalence under mod-2-trivial Z/4Z basis changes:** Any `Z/4Z`-automorphism of `(Z/4Z)^d` reducing to `id_L (mod 2)` has the form `e_tilde_i' = e_tilde_i + 2 * f(e_i)` for `f in C^1(L, L) = End_{F_2}(L)`, with inverse `e_tilde_k = e_tilde_k' + 2 * f(e_k') (mod 4)`. Recomputing the bracket in the new basis yields:
   ```text
   [e_tilde_i', e_tilde_j']_tilde
     = [e_tilde_i, e_tilde_j]_tilde + 2 * ( [f(e_i), e_j] + [e_i, f(e_j)] ) (mod 4)
     = sum_k ( c_tilde_{ij}^k
             + 2 * ( [e_i, f(e_j)]^k + [e_j, f(e_i)]^k + f([e_i, e_j])^k ) ) e_tilde_k' (mod 4)
     = sum_k ( c_tilde_{ij}^k + 2 * (d_1 f)_{ij}^k ) e_tilde_k' (mod 4).
   ```
   Thus two lifts `x, x'` are equivalent via a `Z/4Z`-isomorphism inducing `id_L (mod 2)` iff `x' - x in im(d_1) = B^2(L, L)`. Therefore, when the mod-4 obstruction vanishes, isomorphism classes of marked `W_2(F_2)`-lifts form an **affine torsor over `H^2(L, L) = Z^2(L, L) / B^2(L, L)`**.

### 2.5 Transpose / Column-Generation Formulation for Sparse Sweeps (Subtask 03)

For large `d` (e.g., `d <= 63` in `w2_lift_sweep`), `M = C(d, 3) * d` is much larger than `N = C(d, 2) * d` (at `d = 63`, `N = 123,039`, `M = 2,501,793`, whereas `c_{ij}^k` is very sparse). Because `A * x = b` is consistent iff `b` lies in the **column space** `col(A) = row_space(A^T)`:

- It is far more memory- and time-efficient to generate the `N` **columns** of `A` (equivalently, rows of `A^T`, one per `(pid(u, v), r)`) on the fly in sparse CSR / sorted-`u32` form:
  1. For fixed `(u, v)` (`u < v`) and `r in {0, ..., d-1}`, the column `A_{*, col(u, v; r)}` has nonzero entries only at:
     - `(tid(sort(u, v, w)), l)` for each `w not in {u, v}` and each `l` with `c_{rw}^l = 1` (the `cyc1` terms);
     - `(tid(i, j, k), r)` for each ordered triple `(i, j, k)` where `[e_i, e_j]` hits `u` with `v = k`, or hits `v` with `u = k`, etc., XOR-accumulated mod 2 (the `cyc2` terms).
  2. Insert columns of `A` into a sparse pivot table over active row indices (optionally sorted by ascending column weight / minimum-degree active-column ordering, as in Phase 2 of `src/anabelian_la2_sieve.rs`).
  3. Reduce `b = Omega_2(s)` against the pivot table. If `b` reduces to `0`, the system is consistent (`w2_jacobi_liftable = true`, `h3_bockstein_rank = 0`), and optionally back-tracking pivot combinations reconstructs an explicit carry vector `x` with `c_tilde = s + 2 * x (mod 4)`. If `b` leaves a nonzero remainder, `w2_jacobi_liftable = false` and `h3_bockstein_rank = 1`.

---

## 3. Bockstein Obstruction Class in `H^3(L, L)` and Basis Invariance

### 3.1 Proof that `b = Omega_2(s)` is a 3-Cocycle (`d_3 Omega_2(s) = 0`)

Let `[u, v]_s` denote the skew-symmetric integer bracket on `Z^d` defined by `[e_i, e_j]_s = sum_k s_{ij}^k e_k`, and let `J_s(x, y, z) = [[x, y]_s, z]_s + [[y, z]_s, x]_s + [[z, x]_s, y]_s` be its integer Jacobiator.

**Lemma (30-Term Integral Bianchi / Graded-Jacobi Identity).**
For ANY skew-symmetric bilinear bracket `[-, -]_s : Z^d x Z^d -> Z^d` (without assuming Jacobi!), the integral 4-argument Chevalley-Eilenberg expression

```text
D_s(J_s)(x_1, x_2, x_3, x_4)
  := sum_{p=1}^{4} (-1)^{p-1} [x_p, J_s(x_1, ..., hat{x_p}, ..., x_4)]_s
   + sum_{1 <= p < q <= 4} (-1)^{p+q} J_s([x_p, x_q]_s, x_1, ..., hat{x_p}, ..., hat{x_q}, ..., x_4)
```

vanishes **identically in `Z^d`** for all `x_1, x_2, x_3, x_4 in Z^d`.

*Proof.* Expand `D_s(J_s)` into its `4 * 3 + 6 * 3 = 30` triple-bracket terms:
1. In the second sum, for each pair `{p, q}` with ordered complement `{r, s}` (`r < s`),
   ```text
   J_s([x_p, x_q], x_r, x_s)
     = [[[x_p, x_q], x_r], x_s] + [[x_r, x_s], [x_p, x_q]] + [[x_s, [x_p, x_q]], x_r].
   ```
   The 6 middle terms `(-1)^{p+q} [[x_r, x_s], [x_p, x_q]]` pair into 3 complementary partitions `({p,q}, {r,s})` of `{1, 2, 3, 4}`. Because `p + q + r + s = 10` is even, `(-1)^{p+q} = (-1)^{r+s}`, so each pair sums to:
   ```text
   (-1)^{p+q} ( [[x_r, x_s], [x_p, x_q]] + [[x_p, x_q], [x_r, x_s]] ) = 0
   ```
   by skew-symmetry `[U, V]_s + [V, U]_s = 0`.
2. The remaining `6 * 2 = 12` iterated terms in the second sum are all of the form `+/- [[[x_a, x_b], x_c], x_d]` and cancel term-for-term with the `4 * 3 = 12` terms `+/- [x_d, [[x_a, x_b], x_c]] = -/+ [[[x_a, x_b], x_c], x_d]` from the first sum.
Hence `D_s(J_s) = 0` identically in `Z^d`. QED.

**Corollary (`Omega_2(s) in Z^3(L, L)`).**
Because `L` satisfies Jacobi mod 2, `J_s = 2 * Omega_tilde_2` for an alternating trilinear integer map `Omega_tilde_2 : (Z^d)^{/\ 3} -> Z^d` whose mod-2 reduction is `Omega_2(s) = b in C^3(L, L)`. Substituting `J_s = 2 * Omega_tilde_2` into the Lemma gives:

```text
2 * D_s(Omega_tilde_2)(x_1, x_2, x_3, x_4) = 0    in Z^d.
```

Because `Z^d` is torsion-free, dividing by `2` gives `D_s(Omega_tilde_2) = 0` in `Z^d`. Reducing modulo 2 (where `[-, -]_s -> [-, -]`, `Omega_tilde_2 -> Omega_2(s)`, and `(-1)^k -> 1`) produces:

```text
d_3(Omega_2(s))(x_1, x_2, x_3, x_4) = 0    in L.
```

Thus `Omega_2(s) in ker(d_3) = Z^3(L, L)`, defining a cohomology class:

```text
[Omega_2(L)] := [Omega_2(s)] in H^3(L, L) = Z^3(L, L) / B^3(L, L).
```

### 3.2 Cohomological Interpretation as the Witt-2 Bockstein Class

The class `[Omega_2(L)] in H^3(L, L)` admits two equivalent homological descriptions tied to the Witt-2 thickening `0 -> F_2 --(*2)--> Z/4Z --(mod 2)--> F_2 -> 0`:

1. **Nijenhuis-Richardson Maurer-Cartan Obstruction / Bockstein:**
   On the free `Z/4Z`-module `V_tilde = (Z/4Z)^d`, the divided self-bracket (squaring map) `Sq(mu)(x, y, z) := mu(mu(x, y), z) + mu(mu(y, z), x) + mu(mu(z, x), y)` is well-defined integrally without dividing by `2` (satisfying `2 * Sq(mu) = [mu, mu]_{NR}` in the Nijenhuis-Richardson dgLa). A mod-2 Lie structure `mu_0` satisfies `Sq(mu_0) = 0 (mod 2)`. Lifting `mu_0` to `mu_s` over `Z/4Z`, the Bockstein obstruction map sends `mu_0` to the carry cocycle `beta(mu_0) = (1/2) Sq(mu_s) mod 2 = Omega_2(s) in Z^3(L, L)`, whose class in `H^3(L, L)` is the exact obstruction in the Maurer-Cartan sequence:
   ```text
   MC(Z/4Z) ---(mod 2)---> MC(F_2) ---(obs = [Omega_2])---> H^3(L, L).
   ```
2. **Curvature of the Lifted Chevalley-Eilenberg Differential:**
   Let `d_tilde` be the Chevalley-Eilenberg differential on `Hom_{Z/4Z}(/\^* L_tilde, L_tilde)` formed from `[-, -]_s`. On any 0-cochain `v in L_tilde`,
   ```text
   (d_tilde_1 o d_tilde_0)(v)(x, y)
     = [x, [y, v]_s]_s - [y, [x, v]_s]_s - [[x, y]_s, v]_s
     = -J_s(x, y, v).
   ```
   Thus `d_tilde^2 = 0 (mod 2)`, and the mod-4 failure `(1/2) (d_tilde_1 o d_tilde_0) mod 2` is literally `Omega_2(s)`. Vanishing of `[Omega_2(L)]` in `H^3(L, L)` is precisely the condition that `[-, -]_s` can be perturbed by `2 * x` so that `d_tilde^2 = 0 (mod 4)`.

### 3.3 Sign-Lift Independence and Full `GL(d, F_2)` Basis Invariance

**Proposition 1 (Independence of Sign Lift `s`).**
Let `s` and `s'` be any two skew-symmetric sign lifts of `c_{ij}^k` in the same basis. Then `s'_{ij}^k = s_{ij}^k + 2 * psi_{ij}^k (mod 4)` for a unique `psi in C^2(L, L)`. By Section 2.1,

```text
J_{ijk}^l(s') = J_{ijk}^l(s) + 2 * (d_2 psi)_{ijk}^l (mod 4),
```

so dividing by `2` mod 2 yields `Omega_2(s') = Omega_2(s) + d_2(psi)`. Hence `[Omega_2(s')] = [Omega_2(s)]` in `H^3(L, L)`.

**Proposition 2 (`GL(d, F_2)` Basis Invariance).**
Let `P in GL(d, F_2)` be any change-of-basis matrix defining a new basis `e_i' = sum_a P_{ia} e_a` with transformed structure constants `c'` (yielding an isomorphic Lie algebra `L'` via `Phi_P : L' -> L`, `e_i' |-> sum_a P_{ia} e_a`). Then:

```text
[Omega_2(s')] = Phi_P^* [Omega_2(s)]    in H^3(L', L'),
```

where `s'` is the canonical sign lift of `c'`. In particular,

```text
witt2_bockstein_rank(L) := dim_{F_2} span([Omega_2(L)]) in {0, 1}
```

is a **strict `GL(d, F_2)`-isomorphism invariant** of `L`.

*Proof.* Lift `P in GL(d, F_2)` entrywise to any `{0, 1}`-matrix `P_tilde in M_d(Z/4Z)`. Since `det(P_tilde) = det(P) = 1 (mod 2)`, `det(P_tilde)` is odd and therefore a unit in `Z/4Z`, so `P_tilde in GL(d, Z/4Z)` always exists. Define the transported `Z/4Z`-bracket on `(Z/4Z)^d`:

```text
[u, v]_{trans} := P_tilde^{-1} [P_tilde u, P_tilde v]_s (mod 4).
```

1. **Strict alternation:** Because `[-, -]_s` satisfies `[w, w]_s = 0 (mod 4)` for all `w in (Z/4Z)^d` (using BOTH (S1) and (S2)!), we have `[u, u]_{trans} = P_tilde^{-1}(0) = 0 (mod 4)` for all `u`.
2. **Mod-2 reduction:** Since `P_tilde = P (mod 2)`, `[-, -]_{trans}` reduces mod 2 to `c'`.
3. **Jacobiator transport:** By `Z/4Z`-linearity of `P_tilde`, `J_{trans}(u, v, w) = P_tilde^{-1} J_s(P_tilde u, P_tilde v, P_tilde w) (mod 4)`. Dividing by `2` mod 2 gives `Omega_2(trans) = Phi_P^* Omega_2(s)` in `Z^3(L', L')`.
4. **Comparison with canonical lift `s'`:** Both `trans` and `s'` are strictly alternating `Z/4Z`-lifts of the SAME mod-2 bracket `c'`. By Proposition 1, there exists `psi in C^2(L', L')` such that
   ```text
   Omega_2(s') = Omega_2(trans) + d_2'(psi) = Phi_P^* Omega_2(s) + d_2'(psi).
   ```
5. Since `Phi_P^* : C^*(L, L) -> C^*(L', L')` is a cochain isomorphism (`Phi_P^* o d_2 = d_2' o Phi_P^*`), it maps `B^3(L, L)` isomorphically onto `B^3(L', L')`, hence `[Omega_2(s')] = Phi_P^* [Omega_2(s)]` in `H^3(L', L')`, and `Omega_2(s') in B^3(L', L')` iff `Omega_2(s) in B^3(L, L)`. QED.

### 3.4 Exact Verification Against `src/anabelian_la2_sieve.rs`

Both cohomology engines in `src/anabelian_la2_sieve.rs` implement the exact system `A * x = b` derived in Sections 1-2:

| Mathematical Object | Phase 1 (`d <= 64`, lines 739-886) | Phase 2 (sparse active-col, lines 4316-4593) |
|---|---|---|
| Sign lift `s_{xy}^m` | `t4_coeff(x, y, m)` (lines 772-780): `0` if `x==y` or `c==0`, `1` if `x<y`, `3` if `x>y` | `lift_pair` / `lift_br` (lines 4369-4400): `sign = 1u8` (`a<b`) or `3u8` (`a>b`) |
| RHS `b = Omega_2(s)` | `beta_row` (lines 786-797): `((acc >> 1) & 1) != 0` using `[e_i, [e_j, e_k]] + cyc` | `omega2` (lines 4404-4418): `(t1 + t2 + t3) & 3 == 2` using `[[e_i, e_j], e_k] + cyc` |
| Matrix `A^T` (`im(d_2)`) | `d2_rows[p_yz * d + m]` (`cyc1` lines 800-816, `cyc2` lines 819-836) | `build_d2(pid, m, &mut row)` (lines 4316-4366) |
| `B^3(L, L)` echelon basis | `b3_basis`, `b3_pivots` (lines 840-870) | `pivots` over `c3_active_cols` with min-degree ordering (lines 4421-4535) |
| Consistency test `b in B^3` | `witt2_rank` (lines 877-886): `0` iff `beta_row` reduces to `0` mod `b3_basis` | `witt2_bockstein_rank` (lines 4581-4593): `reduce_c3_with_pivots(&omega2, ...)` |
| `GL(d, F_2)` stress test | `test_d15_simple_suite_and_witt2_separation` (lines 2133-2154) | `build_d31_kap3_7_plus_5_scrambled` (lines 3188-3191): 8 `GL_31(F_2)` transvections create `874` raw `Omega_2` bits that cancel mod `B^3` to `W2 = 0` |

**Concrete End-to-End Numerical Verification (Exact Lift Reconstruction and `GL(d, F_2)` Scramble Invariance):**

Direct execution of the exact `A * x = b` solver over `F_2`, followed by reconstructing `c_tilde = s + 2 * x (mod 4)` and checking all `d^4` mod-4 Jacobi equations plus random `GL(d, F_2)` basis scrambles, confirms:

| Algebra | `d` | `dim B^3` | `raw_nnz(b)` (std basis) | `raw_nnz(b)` across `GL(d, F_2)` scrambles | `witt2_bockstein_rank` | Solvable (`A*x=b`) | Reconstructed `nnz(x)` | All `d^4` mod-4 Jacobi pass |
|---|---:|---:|---:|---|---:|---|---:|---|
| `LA2_001_Simple_Kaplansky3` | 3 | 3 | 0 | `[0, 1, 1, 2, 0, 0]` | 0 | Yes | 0 | Yes (81/81) |
| `LA2_002_Classical_sl2_F2` | 3 | 1 | 0 | `[0, 0, 0, 0, 0, 0]` | 0 | Yes | 0 | Yes (81/81) |
| `LA2_003_Jordan_Borel3_F2` | 3 | 3 | 0 | `[0, 0, 1, 1, 0, 1]` | 0 | Yes | 0 | Yes (81/81) |
| `sl_3(F_2)` | 8 | 168 | 18 | `[18, 184, 231, 203]` | 0 | Yes | 10 | Yes (4096/4096) |
| `W(1;3)'` | 7 | 101 | 5 | `[5, 122, 118, 113]` | 1 | No | N/A | Obstructed |

Notice `sl_3(F_2)`: the naive canonical sign lift `s` fails Jacobi mod 4 at 18 components (`raw_nnz(b) = 18`), yet `A * x = b` solves with a carry vector of weight `10` whose corrected bracket `c_tilde = s + 2 * x (mod 4)` satisfies all `8^4 = 4,096` mod-4 Jacobi congruences identically.

---

## 4. Restricted `[2]`-Mapping Integrality Condition (Post-Mod-4 Jacobi Gate)

Passing the mod-4 Jacobi gate (`w2_jacobi_liftable = true`) guarantees that `L` lifts as an *abstract* skew-symmetric Lie algebra to `W_2(F_2) = Z/4Z`, but does NOT guarantee that `L` arises as the Lie algebra of a smooth algebraic group scheme over `Z/4Z` or `Z_2` (such as a split Chevalley group scheme). Separating smooth/Chevalley-integrable lifts from non-restricted abstract lifts requires the **restricted `[2]`-mapping integrality condition**.

### 4.1 Primary Gate: Jacobson `[2]`-Restrictedness over `F_2`

A Lie algebra `L` over `F_2` is **restricted** (a `2`-Lie algebra) if it admits a `[2]`-mapping `x |-> x^{[2]} : L -> L` satisfying Jacobson's axioms for `p = 2`:

```text
(R1) (lambda * x)^{[2]} = lambda^2 * x^{[2]}        for all lambda in F_2 (and field extensions),
(R2) ad_L(x^{[2]})      = (ad_L x)^2                for all x in L,
(R3) (x + y)^{[2]}      = x^{[2]} + y^{[2]} + [x, y]  for all x, y in L.
```

(Here Jacobson's `p=2` Lie polynomial is `s_1(x, y) = [x, y]`, matching `(x + y)^2 = x^2 + y^2 + [x, y]` in characteristic 2.)

By Jacobson's theorem, `L` admits such a `[2]`-mapping **if and only if** for every basis element `e_i` (`0 <= i < d`), the derivation `(ad_L e_i)^2 in Der(L)` is an **inner derivation**:

```text
(ad_L e_i)^2 in Inn(L) = ad_L(L)        for all 0 <= i < d.
```

In coordinates, for each fixed `i in {0, ..., d-1}`, this is the `d^2 x d` linear system over `F_2` for `q_i = e_i^{[2]} = sum_{k=0}^{d-1} q_i^k e_k`:

```text
sum_{k=0}^{d-1} c_{kj}^l * q_i^k = sum_{m=0}^{d-1} c_{ij}^m * c_{im}^l (mod 2)
    for all 0 <= j, l < d.
```

Equivalently, in terms of the restricted `2`-envelope `L_{[2]} <= Der(L)` and Quotient Frobenius Cascade already computed in `src/anabelian_la2_sieve.rs` (lines 556-601):

```text
is_restricted_p2(L)  <==>  dim_{F_2} L_{[2]} == dim_{F_2} Inn(L) = d - dim_{F_2} Z(L)
                     <==>  frob_out_4[0] == 0.
```

- When `Z(L) = 0` (all simple and slim algebras), a `[2]`-mapping `q_i = e_i^{[2]}` is **unique** if it exists.
- When `Z(L) != 0`, any two `[2]`-mappings differ by a semilinear map `L -> Z(L)` (`2^{d * dim Z(L)}` choices over `F_2`).

**Why this gate is strictly independent of mod-4 Jacobi liftability:**

- `LA2_001_Simple_Kaplansky3` (`~= so_3(Z) mod 2`, `[e_0, e_1] = e_2`, `[e_1, e_2] = e_0`, `[e_2, e_0] = e_1`) lifts trivially to `Z` and `Z/4Z` (`w2_jacobi_liftable = true`, `x = 0`), YET `(ad e_0)^2 = diag(0, 1, 1) not in Inn(L)` (`dim Inn = 3`, `dim L_{[2]} = 5`, `frob_out_4[0] = 2`), so `is_restricted_p2 = false` (`NON_RESTRICTED_LIFTABLE`). Geometrically, `so_3(Z)` (skew-symmetric `3 x 3` integer matrices) is not closed under squaring (`X^T = -X ==> (X^2)^T = +X^2`) and is not the Chevalley lattice of a smooth group scheme at `p = 2`.
- `LA2_002_Classical_sl2_F2` (`[e_1, e_2] = e_0`, `e_0` central) and `sl_3(F_2)` pass BOTH gates (`w2_jacobi_liftable = true`, `is_restricted_p2 = true`, regime `CHEVALLEY_LIFTABLE`).
- `LA2_003_Jordan_Borel3_F2` passes the mod-4 Jacobi gate (`w2_jacobi_liftable = true`) yet fails restrictedness (`is_restricted_p2 = false`, regime `NON_RESTRICTED_LIFTABLE`).

### 4.2 Refined Mod-4 Compatibility Identity and Cohomological `[2]`-Integrality Theorem

For an algebra `L` that passes BOTH gates (admitting a flat skew-symmetric `Z/4Z`-lift `L_tilde` and a restricted `[2]`-mapping `q_i = e_i^{[2]} in L`), one must be careful about what holds modulo 4:

**Warning (Failure of Naive Mod-4 Adjoint Squaring):**
Over `Z/4Z`, `(ad_{L_tilde} x_tilde)^2` is **not** in general a derivation of `L_tilde`, and one does **not** require `(ad_{L_tilde} e_tilde_i)^2 = ad_{L_tilde}(q_tilde_i) (mod 4)`. (Indeed, even in Chevalley `sl_3(Z/4Z)`, `(ad H_{12})^2(E_{12}) = 4 E_{12} = 0 (mod 4)` while `ad(H_{12})(E_{12}) = 2 E_{12} != 0 (mod 4)`, and `(ad E_{12})^2(E_{21}) = -2 E_{12} = 2 E_{12} (mod 4)` while `E_{12}^{[2]} = 0`.)

Instead, applying the Leibniz rule twice to `D = ad_{L_tilde}(x_tilde)` over `Z/4Z` yields the exact mod-4 deviation from being a derivation:

```text
(ad_{L_tilde} x_tilde)^2([y_tilde, z_tilde]_tilde)
  - [(ad_{L_tilde} x_tilde)^2(y_tilde), z_tilde]_tilde
  - [y_tilde, (ad_{L_tilde} x_tilde)^2(z_tilde)]_tilde
  = 2 * [[x_tilde, y_tilde]_tilde, [x_tilde, z_tilde]_tilde]_tilde (mod 4).
```

Meanwhile, by the mod-4 Jacobi identity in `L_tilde`, `Q = ad_{L_tilde}(q_tilde)` (for any lift `q_tilde in L_tilde` of `x^{[2]} in L`) **is** an exact derivation of `L_tilde` mod 4:

```text
Q([y_tilde, z_tilde]_tilde) - [Q(y_tilde), z_tilde]_tilde - [y_tilde, Q(z_tilde)]_tilde = 0 (mod 4).
```

By restrictedness (R2), `D^2 - Q = 0 (mod 2)`, so there is a well-defined mod-2 carry endomorphism:

```text
phi_x := (1/2) * ( (ad_{L_tilde} x_tilde)^2 - ad_{L_tilde}(q_tilde) ) mod 2  in  End_{F_2}(L).
```

Subtracting the two mod-4 identities and dividing by `2` yields the exact **Witt-2 `[2]`-mapping integrality identity** in `L`:

```text
phi_x([y, z]) + [phi_x(y), z] + [y, phi_x(z)] = [[x, y], [x, z]]    for all y, z in L,
```

i.e.,

```text
(d_1 phi_x)(y, z) = kappa_x(y, z) := [[x, y], [x, z]]    in C^2(L, L).
```

**Theorem 2 (Cohomological `[2]`-Mapping Integrality Condition).**
For any Lie algebra `L` over `F_2` and any `x in L`, the alternating bilinear map `kappa_x(y, z) := [[x, y], [x, z]]` is a Chevalley-Eilenberg 2-cocycle (`kappa_x in Z^2(L, L)`). If `L` is BOTH `W_2(F_2)`-liftable (`[Omega_2(L)] = 0 in H^3(L, L)`) AND `[2]`-restricted (`(ad_L e_i)^2 in Inn(L)`), then for every `x in L`:

```text
[kappa_x] = 0 in H^2(L, L),     i.e.,     kappa_x in B^2(L, L) = im(d_1),
```

explicitly witnessed by the mod-4 carry operator `phi_x = (1/2)((ad_{L_tilde} x_tilde)^2 - ad_{L_tilde}(q_tilde)) mod 2`.

*Proof that `kappa_x in Z^2(L, L)` over `F_2`.* For any `u, v, w in L`, applying the `F_2` Jacobi identity to both `[u, [[x, v], [x, w]]]` and `[x, [u, v]]` gives:

```text
[u, [[x, v], [x, w]]] + [[x, [u, v]], [x, w]]
  = ( [[u, [x, v]], [x, w]] + [[x, v], [u, [x, w]]] )
  + ( [[[x, u], v], [x, w]] + [[u, [x, v]], [x, w]] )
  = [[x, v], [u, [x, w]]] + [[[x, u], v], [x, w]]    (mod 2).
```

Summing cyclically over `(u, v, w)`, the term `[[[x, u], v], [x, w]]` at `(u, v, w)` cancels identically modulo 2 with `[[x, w], [v, [x, u]]]` from the cyclic shift `(v, w, u)` of `[[x, v], [u, [x, w]]]`. Hence `d_2(kappa_x) = 0`. QED.

*(Verification note: Direct computation confirms `kappa_x in Z^2(L, L)` on all test algebras; `kappa_x in B^2(L, L)` holds for `sl_2(F_2)` and `sl_3(F_2)`, whereas for non-restricted `LA2_001_Simple_Kaplansky3`, `[kappa_x] != 0` in `H^2(L, L)`.)*

---

## 5. Exact Decision Gate Summary for Subtask 03 (`lift_regime`)

Combining the `F_2` Lie axiom verifier, the mod-4 Jacobi linear system `A * x = b`, and the restricted `[2]`-mapping integrality test yields the deterministic classification table consumed by `w2_lift_sweep` and `merge_w2_sidecar.py`:

| F_2 Axioms | `A * x = b` Solvable (`[Omega_2] = 0`) | `h3_bockstein_rank` | `is_restricted_p2` (`dim L_[2] == dim Inn`) | `lift_regime` |
|---|---|---:|---|---|
| Fail | `null` | `null` | `null` | `CORRUPTED_JACOBI` |
| Pass | `false` (`b not in B^3`) | `1` | `true` or `false` | `OBSTRUCTED_W2_JACOBI` |
| Pass | `true` (`b in B^3`) | `0` | `true` | `CHEVALLEY_LIFTABLE` |
| Pass | `true` (`b in B^3`) | `0` | `false` | `NON_RESTRICTED_LIFTABLE` |

*(Guardrail states `SKIPPED_NO_TENSOR`, `SKIPPED_DIM_CAP`, and `TIMEOUT_EXCEEDED` record `w2_jacobi_liftable = null`, `h3_bockstein_rank = null`, `is_restricted_p2 = null`.)*

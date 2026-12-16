# Subtask 01: Exact Mod-4 Skew-Symmetric Jacobi Lift Formulation

## Objective
Formulate the exact linear-algebra / mod-4 system for testing whether a finite-dimensional F_2 Lie algebra L with sparse structure constants c_{ij}^k lifts to a flat, skew-symmetric Lie algebra over W_2(F_2) = Z/4Z.

## Requirements
1. Parameterize the skew-symmetric lift as c_tilde_{ij}^k = s_{ij}^k + 2 * x_{ij}^k (mod 4), where s_{ij}^k in {-1, 0, 1} is a fixed skew-symmetric sign lift of c_{ij}^k (with s_{ii}^k = 0 and s_{ij}^k = -s_{ji}^k) and x_{ij}^k in F_2 are the unknown Witt-2 carry bits.
2. Derive the exact inhomogeneous F_2 linear system A * x = b encoding the Jacobi identity modulo 4:
   sum_m (c_tilde_{ij}^m c_tilde_{mk}^l + c_tilde_{jk}^m c_tilde_{mi}^l + c_tilde_{ki}^m c_tilde_{mj}^l) = 0 (mod 4).
3. Show explicitly how the right-hand side b represents the Bockstein obstruction class in H^3(L, L) and verify basis invariance against the coboundary image B^3(L, L) already implemented in `src/anabelian_la2_sieve.rs`.
4. Also state the restricted [2]-mapping integrality condition for algebras that pass the mod-4 Jacobi gate.
5. Output `results_01_mod4_jacobi_math.md` in `w2_lift_wave/` using strict 7-bit ASCII.

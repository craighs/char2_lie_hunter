# Subtask 02: Char-2 Simple Family W_2 Lift Classification

## Objective
Classify which known characteristic-2 simple Lie algebra families pass versus fail the Z/4Z skew-symmetric Jacobi lift, cross-referenced against the existing `char2_lie_hunter` catalog.

## Requirements
1. Analyze and tabulate liftability behavior for:
   - Classical Chevalley types (A_n, B_n, C_n, D_n, exceptional types mod 2)
   - Cartan-type algebras (Witt W(m; n), Special S, Hamiltonian H, Contact K)
   - Melikian / Skryabin / Shen / Kaplansky-3 (`LA2_001_Simple_Kaplansky3`)
   - Desuperized ordinary simple algebras (`DESUP_NEW_ORD_*`, including `d=28` and `d=31` strata)
2. Identify the exact mechanism of failure for obstructed families (non-vanishing H^3 Bockstein class vs. non-existence of skew-symmetric sign lifts vs. failure of restricted [2]-integrality).
3. Cross-check against existing Witt-2 Bockstein ranks in `src/anabelian_la2_sieve.rs` and `canonical_catalog/canonical_master_catalog.json`.
4. Output `results_02_family_classification.md` and `results_02_family_matrix.json` in `w2_lift_wave/`.

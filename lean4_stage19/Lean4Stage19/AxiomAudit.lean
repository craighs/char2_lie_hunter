import Lean4Stage19.DividedPowerF2
import Lean4Stage19.Theorem1_4
import Lean4Stage19.Theorem1_6

/-!
# Stage 19 Formalization Audit

Prints the complete dependency list of foundational postulates for the main
Theorem 1.4 (`thm:stage19_simplicity_general`), Corollary 1.5 (`cor:stage19_four_families`),
and Theorem 1.6 (`thm:stage19_nnz_theorem`) declarations.
-/

-- Theorem 1.4: Unconditional Simplicity, Trivial Center, Perfect Derived Subalgebra
#print axioms Stage19.stage19_isSimple
#print axioms Stage19.stage19_center_eq_bot
#print axioms Stage19.stage19_derivedSeries_one_eq_top
#print axioms Stage19.theorem_1_4_simplicity
#print axioms Stage19.ideal_eq_top_of_ne_bot

-- Corollary 1.5: The Four Stage-19 Infinite Families
#print axioms Stage19.shallowOrth_isSimple
#print axioms Stage19.decoupled_isSimple
#print axioms Stage19.coupled_isSimple
#print axioms Stage19.chainDet1_isSimple

-- Theorem 1.6: Exact MSB-Doubling Recurrences and Closed-Form nnz_m Laws
#print axioms Stage19.nnz_msb_doubling_recurrence
#print axioms Stage19.nnz_msb_doubling_ge_two
#print axioms Stage19.two_mul_nnz_closed_form
#print axioms Stage19.nnzRec_closed_form
#print axioms Stage19.nnzRec_shallowOrth
#print axioms Stage19.nnzRec_decoupled
#print axioms Stage19.nnzRec_coupled
#print axioms Stage19.nnzRec_chainDet1

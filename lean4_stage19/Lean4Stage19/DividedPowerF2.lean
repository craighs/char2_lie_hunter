import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Finite-Dimensional Divided-Power Algebras over 𝔽₂ and Symmetric Biderivation Brackets

This file formalizes Section 1–2 and Theorem Block #1 (`thm:stage19_quotient_well_defined`)
of Stage 19 (`stage19_citf_mersenne_tower.tex`):

1. The finite-dimensional truncated divided-power algebra `DPAlg n` ($\mathcal{O}_r(\mathbf{n})$)
   over `ZMod 2` with bitwise-disjoint multiplication (`a &&& b = 0 ↦ x^(a ||| b)`, else `0`),
   MSB flag packing $\iota(\mathbf{a})$, and Lucas's mod-2 binomial rule.
2. Partial special divided-power derivations `partialDeriv s` ($D_s$), proving linearity,
   pairwise commutativity ($D_s D_t = D_t D_s$), and the Leibniz product rule.
3. The symmetric orthogonal-symplectic biderivation bracket `biderivBracket B` ($[\cdot,\cdot]_B$).
4. **Theorem Block #1 (`thm:stage19_quotient_well_defined`)**:
   - Square-zero vanishing: $(x^{(\mathbf{a})})^2 = 0$ for $\mathbf{a} \neq \mathbf{0}$, and
     $w^2 \in \mathbb{F}_2 \cdot 1$ for every $w \in \mathcal{O}_r(\mathbf{n})$.
   - Centrality of constants: $\mathbb{F}_2 \cdot 1$ is a central ideal of $(\mathcal{O}_r(\mathbf{n}), [\cdot,\cdot]_B)$.
   - Alternating property: $[u, u]_B \in \mathbb{F}_2 \cdot 1$ for every $u$, so $[\bar{u}, \bar{u}]_B = 0$
     on the quotient $\mathfrak{L}(\mathbf{n}; B) = \mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$.
   - Jacobi identity on $\mathcal{O}_r(\mathbf{n})$ and on $\mathfrak{L}(\mathbf{n}; B)$, certifying
     a full `LieRing` and `LieAlgebra (ZMod 2)` structure of dimension $2^{\sum_s n_s} - 1$.
-/

namespace Stage19

/-! ## Section 1: Bitwise Arithmetic and Lucas's Mod-2 Binomial Rule -/

/-- In `ZMod 2`, every element added to itself vanishes. -/
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- In `ZMod 2`, negation is the identity. -/
lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  rw [← add_right_inj x, add_neg_cancel, zmod2_add_self]

/-- In `ZMod 2`, every element is idempotent under squaring. -/
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- Helper: bitwise AND of two naturals shifted by a bit `2 * a + r` and `2 * b + s`. -/
lemma nat_and_two_mul_add (a b r s : ℕ) (hr : r < 2) (hs : s < 2) :
    (2 * a + r) &&& (2 * b + s) = 2 * (a &&& b) + (r &&& s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    simp [Nat.add_mod]
  | succ k =>
    have h1 : (2 * a + r) / 2 = a := by omega
    have h2 : (2 * b + s) / 2 = b := by omega
    have hrs : r &&& s < 2 := by
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> decide
    have h3 : (2 * (a &&& b) + (r &&& s)) / 2 = a &&& b := by omega
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, h1, h2, h3,
      Nat.testBit_and]

/-- Helper: bitwise OR of two naturals shifted by a bit `2 * a + r` and `2 * b + s`. -/
lemma nat_or_two_mul_add (a b r s : ℕ) (hr : r < 2) (hs : s < 2) :
    (2 * a + r) ||| (2 * b + s) = 2 * (a ||| b) + (r ||| s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;>
    simp [Nat.add_mod]
  | succ k =>
    have h1 : (2 * a + r) / 2 = a := by omega
    have h2 : (2 * b + s) / 2 = b := by omega
    have hrs : r ||| s < 2 := by
      rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl <;>
      rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> decide
    have h3 : (2 * (a ||| b) + (r ||| s)) / 2 = a ||| b := by omega
    rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, h1, h2, h3,
      Nat.testBit_or]

/-- Bitwise disjoint naturals add without carry: `x &&& y = 0 → x + y = x ||| y`. -/
theorem nat_add_eq_or_of_and_eq_zero : ∀ x y : ℕ, x &&& y = 0 → x + y = x ||| y := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hxy
    by_cases hx : x = 0
    · subst hx; simp
    · have hxq : x / 2 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)
      have hx_eq : x = 2 * (x / 2) + x % 2 := by omega
      have hy_eq : y = 2 * (y / 2) + y % 2 := by omega
      have hxr : x % 2 < 2 := Nat.mod_lt x (by decide)
      have hyr : y % 2 < 2 := Nat.mod_lt y (by decide)
      rw [hx_eq, hy_eq, nat_and_two_mul_add _ _ _ _ hxr hyr] at hxy
      have hand_div : (x / 2) &&& (y / 2) = 0 := by omega
      have hand_mod : (x % 2) &&& (y % 2) = 0 := by omega
      have hrec := ih (x / 2) hxq (y / 2) hand_div
      have hmod_or : (x % 2) + (y % 2) = (x % 2) ||| (y % 2) := by
        have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hym : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hxm with h1 | h1 <;> rcases hym with h2 | h2
        · rw [h1, h2]; decide
        · rw [h1, h2]; decide
        · rw [h1, h2]; decide
        · rw [h1, h2] at hand_mod; exact absurd hand_mod (by decide)
      conv_lhs => rw [hx_eq, hy_eq]
      conv_rhs => rw [hx_eq, hy_eq, nat_or_two_mul_add _ _ _ _ hxr hyr]
      omega

/-- Disjointness indicator in `ZMod 2`: `1` iff `x &&& y = 0`, else `0`. -/
def bitDisjZ2 (x y : ℕ) : ZMod 2 :=
  if x &&& y = 0 then 1 else 0

lemma bitDisjZ2_zero_left (y : ℕ) : bitDisjZ2 0 y = 1 := by
  simp [bitDisjZ2]

lemma bitDisjZ2_zero_right (x : ℕ) : bitDisjZ2 x 0 = 1 := by
  simp [bitDisjZ2]

/-- Binary Pascal identity for `bitDisjZ2`: the 1D algebraic core of both
Lucas's mod-2 theorem and the divided-power Leibniz rule. -/
theorem bitDisjZ2_pascal :
    ∀ x y : ℕ, bitDisjZ2 (x + 1) (y + 1) = bitDisjZ2 x (y + 1) + bitDisjZ2 (x + 1) y := by
  intro x y
  induction hsum : x + y using Nat.strong_induction_on generalizing x y with
  | h s ih =>
    set a := x / 2
    set b := y / 2
    have hxm : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hym : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hxm with hxr | hxr <;> rcases hym with hyr | hyr
    · -- x = 2a, y = 2b
      have hx' : x = 2 * a + 0 := by omega
      have hy' : y = 2 * b + 0 := by omega
      have h1 : (x + 1) &&& (y + 1) = 2 * (a &&& b) + 1 := by
        have := nat_and_two_mul_add a b 1 1 (by decide) (by decide)
        simpa [hx', hy', Nat.add_assoc] using this
      have h2 : x &&& (y + 1) = 2 * (a &&& b) := by
        have := nat_and_two_mul_add a b 0 1 (by decide) (by decide)
        simpa [hx', hy'] using this
      have h3 : (x + 1) &&& y = 2 * (a &&& b) := by
        have := nat_and_two_mul_add a b 1 0 (by decide) (by decide)
        simpa [hx', hy'] using this
      simp [bitDisjZ2, h1, h2, h3, zmod2_add_self]
    · -- x = 2a, y = 2b + 1
      have hx' : x = 2 * a + 0 := by omega
      have hy' : y = 2 * b + 1 := by omega
      have hy1 : y + 1 = 2 * (b + 1) + 0 := by omega
      have h1 : (x + 1) &&& (y + 1) = 2 * (a &&& (b + 1)) := by
        have := nat_and_two_mul_add a (b + 1) 1 0 (by decide) (by decide)
        simpa [hx', hy1] using this
      have h2 : x &&& (y + 1) = 2 * (a &&& (b + 1)) := by
        have := nat_and_two_mul_add a (b + 1) 0 0 (by decide) (by decide)
        simpa [hx', hy1] using this
      have h3 : (x + 1) &&& y = 2 * (a &&& b) + 1 := by
        have := nat_and_two_mul_add a b 1 1 (by decide) (by decide)
        simpa [hx', hy'] using this
      simp [bitDisjZ2, h1, h2, h3]
    · -- x = 2a + 1, y = 2b
      have hx' : x = 2 * a + 1 := by omega
      have hy' : y = 2 * b + 0 := by omega
      have hx1 : x + 1 = 2 * (a + 1) + 0 := by omega
      have h1 : (x + 1) &&& (y + 1) = 2 * ((a + 1) &&& b) := by
        have := nat_and_two_mul_add (a + 1) b 0 1 (by decide) (by decide)
        simpa [hx1, hy'] using this
      have h2 : x &&& (y + 1) = 2 * (a &&& b) + 1 := by
        have := nat_and_two_mul_add a b 1 1 (by decide) (by decide)
        simpa [hx', hy'] using this
      have h3 : (x + 1) &&& y = 2 * ((a + 1) &&& b) := by
        have := nat_and_two_mul_add (a + 1) b 0 0 (by decide) (by decide)
        simpa [hx1, hy'] using this
      simp [bitDisjZ2, h1, h2, h3]
    · -- x = 2a + 1, y = 2b + 1
      have hx' : x = 2 * a + 1 := by omega
      have hy' : y = 2 * b + 1 := by omega
      have hx1 : x + 1 = 2 * (a + 1) + 0 := by omega
      have hy1 : y + 1 = 2 * (b + 1) + 0 := by omega
      have h1 : (x + 1) &&& (y + 1) = 2 * ((a + 1) &&& (b + 1)) := by
        have := nat_and_two_mul_add (a + 1) (b + 1) 0 0 (by decide) (by decide)
        simpa [hx1, hy1] using this
      have h2 : x &&& (y + 1) = 2 * (a &&& (b + 1)) := by
        have := nat_and_two_mul_add a (b + 1) 1 0 (by decide) (by decide)
        simpa [hx', hy1] using this
      have h3 : (x + 1) &&& y = 2 * ((a + 1) &&& b) := by
        have := nat_and_two_mul_add (a + 1) b 0 1 (by decide) (by decide)
        simpa [hx1, hy'] using this
      have hab_lt : a + b < s := by omega
      have hrec := ih (a + b) hab_lt a b rfl
      simpa [bitDisjZ2, h1, h2, h3] using hrec

/-- **Lucas's Mod-2 Binomial Rule**:
$\binom{x + y}{x} \equiv 1 \pmod 2$ if and only if $x \mathbin{\&} y = 0$. -/
theorem choose_add_cast_zmod2 (x y : ℕ) :
    (((x + y).choose x : ℕ) : ZMod 2) = bitDisjZ2 x y := by
  induction x generalizing y with
  | zero =>
    simp [bitDisjZ2_zero_left]
  | succ x ihx =>
    induction y with
    | zero =>
      simp [bitDisjZ2_zero_right]
    | succ y ihy =>
      have hadd : (x + 1) + (y + 1) = (x + y + 1) + 1 := by omega
      rw [hadd, Nat.choose_succ_succ, Nat.cast_add]
      have h1 : x + y + 1 = x + (y + 1) := by omega
      have h2 : x + y + 1 = (x + 1) + y := by omega
      rw [h1, ihx (y + 1), ← h1, h2, ihy]
      exact (bitDisjZ2_pascal x y).symm

/-- Low bits `i < w` of `a * 2^w + lo` depend only on `lo`. -/
lemma testBit_mul_two_pow_add_lt {w a lo i : ℕ} (hi : i < w) :
    (a * 2 ^ w + lo).testBit i = lo.testBit i := by
  have hw : 2 ^ w = 2 ^ (w - i) * 2 ^ i := by
    rw [← pow_add]; congr 1; omega
  have hdiv : (a * 2 ^ w + lo) / 2 ^ i = a * 2 ^ (w - i) + lo / 2 ^ i := by
    rw [hw, ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.add_comm]
  have heven : 2 ∣ 2 ^ (w - i) := dvd_pow_self 2 (by omega)
  rcases heven with ⟨k, hk⟩
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv, hk]
  have hmod : (a * (2 * k) + lo / 2 ^ i) % 2 = (lo / 2 ^ i) % 2 := by
    have hmul : a * (2 * k) = 2 * (a * k) := by ring
    rw [hmul, Nat.mul_add_mod]
  rw [hmod]

/-- High bits `w + j` of `a * 2^w + lo` (with `lo < 2^w`) equal bit `j` of `a`. -/
lemma testBit_mul_two_pow_add_ge {w a lo j : ℕ} (hlo : lo < 2 ^ w) :
    (a * 2 ^ w + lo).testBit (w + j) = a.testBit j := by
  rw [Nat.add_comm w j, Nat.testBit_add, Nat.add_comm (a * 2 ^ w) lo]
  have hdiv : (lo + a * 2 ^ w) / 2 ^ w = a := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hlo, Nat.zero_add]
  rw [hdiv]

/-- Bitwise AND on numbers packed at shift `2^w`: `(a * 2^w + lo1) &&& (b * 2^w + lo2)`. -/
lemma nat_and_mul_two_pow_add (w a b lo1 lo2 : ℕ) (h1 : lo1 < 2 ^ w) (h2 : lo2 < 2 ^ w) :
    (a * 2 ^ w + lo1) &&& (b * 2 ^ w + lo2) = (a &&& b) * 2 ^ w + (lo1 &&& lo2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  have hlo : lo1 &&& lo2 < 2 ^ w := Nat.and_lt_two_pow lo1 h2
  by_cases hi : i < w
  · rw [testBit_mul_two_pow_add_lt hi, testBit_mul_two_pow_add_lt hi,
      testBit_mul_two_pow_add_lt hi, Nat.testBit_and]
  · have hi_eq : i = w + (i - w) := by omega
    rw [hi_eq, testBit_mul_two_pow_add_ge h1, testBit_mul_two_pow_add_ge h2,
      testBit_mul_two_pow_add_ge hlo, Nat.testBit_and]

/-- Bitwise OR on numbers packed at shift `2^w`: `(a * 2^w + lo1) ||| (b * 2^w + lo2)`. -/
lemma nat_or_mul_two_pow_add (w a b lo1 lo2 : ℕ) (h1 : lo1 < 2 ^ w) (h2 : lo2 < 2 ^ w) :
    (a * 2 ^ w + lo1) ||| (b * 2 ^ w + lo2) = (a ||| b) * 2 ^ w + (lo1 ||| lo2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or]
  have hlo : lo1 ||| lo2 < 2 ^ w := Nat.or_lt_two_pow h1 h2
  by_cases hi : i < w
  · rw [testBit_mul_two_pow_add_lt hi, testBit_mul_two_pow_add_lt hi,
      testBit_mul_two_pow_add_lt hi, Nat.testBit_or]
  · have hi_eq : i = w + (i - w) := by omega
    rw [hi_eq, testBit_mul_two_pow_add_ge h1, testBit_mul_two_pow_add_ge h2,
      testBit_mul_two_pow_add_ge hlo, Nat.testBit_or]

/-! ## Section 2: Multi-Indices and MSB Flag Packing -/

/-- A multi-index $\mathbf{a} = (a_0, \dots, a_{r-1}) \in \prod_{s=0}^{r-1} \{0, \dots, 2^{n_s} - 1\}$. -/
abbrev MultiIdx {r : ℕ} (n : Fin r → ℕ) := (s : Fin r) → Fin (2 ^ n s)

instance {r : ℕ} {n : Fin r → ℕ} : Zero (MultiIdx n) :=
  ⟨fun s => ⟨0, Nat.two_pow_pos (n s)⟩⟩

@[simp] lemma MultiIdx.zero_apply {r : ℕ} {n : Fin r → ℕ} (s : Fin r) :
    ((0 : MultiIdx n) s).val = 0 := rfl

/-- Coordinatewise bitwise disjointness of multi-indices. -/
def DisjointIdx {r : ℕ} {n : Fin r → ℕ} (a b : MultiIdx n) : Prop :=
  ∀ s : Fin r, (a s).val &&& (b s).val = 0

instance {r : ℕ} {n : Fin r → ℕ} (a b : MultiIdx n) : Decidable (DisjointIdx a b) :=
  inferInstanceAs (Decidable (∀ s : Fin r, (a s).val &&& (b s).val = 0))

/-- Coordinatewise bitwise OR of multi-indices. -/
def orIdx {r : ℕ} {n : Fin r → ℕ} (a b : MultiIdx n) : MultiIdx n :=
  fun s => ⟨(a s).val ||| (b s).val, Nat.or_lt_two_pow (a s).isLt (b s).isLt⟩

@[simp] lemma orIdx_val {r : ℕ} {n : Fin r → ℕ} (a b : MultiIdx n) (s : Fin r) :
    (orIdx a b s).val = (a s).val ||| (b s).val := rfl

lemma DisjointIdx.symm {r : ℕ} {n : Fin r → ℕ} {a b : MultiIdx n}
    (h : DisjointIdx a b) : DisjointIdx b a := fun s => by
  rw [Nat.and_comm]; exact h s

lemma DisjointIdx.zero_left {r : ℕ} {n : Fin r → ℕ} (b : MultiIdx n) :
    DisjointIdx (0 : MultiIdx n) b := fun s => by simp

lemma DisjointIdx.zero_right {r : ℕ} {n : Fin r → ℕ} (a : MultiIdx n) :
    DisjointIdx a (0 : MultiIdx n) := fun s => by simp

lemma orIdx_comm {r : ℕ} {n : Fin r → ℕ} (a b : MultiIdx n) :
    orIdx a b = orIdx b a := by
  ext s; exact Nat.or_comm _ _

lemma orIdx_assoc {r : ℕ} {n : Fin r → ℕ} (a b c : MultiIdx n) :
    orIdx (orIdx a b) c = orIdx a (orIdx b c) := by
  ext s; exact Nat.or_assoc _ _ _

lemma orIdx_zero_left {r : ℕ} {n : Fin r → ℕ} (b : MultiIdx n) :
    orIdx (0 : MultiIdx n) b = b := by
  ext s; simp

lemma orIdx_zero_right {r : ℕ} {n : Fin r → ℕ} (a : MultiIdx n) :
    orIdx a (0 : MultiIdx n) = a := by
  ext s; simp

lemma disjoint_or_left_iff {r : ℕ} {n : Fin r → ℕ} (a b c : MultiIdx n) :
    DisjointIdx (orIdx a b) c ↔ DisjointIdx a c ∧ DisjointIdx b c := by
  constructor
  · intro h
    refine ⟨fun s => ?_, fun s => ?_⟩
    · apply Nat.eq_of_testBit_eq; intro k
      have hs := congrArg (fun x => x.testBit k) (h s)
      simp only [orIdx_val, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit,
        Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hs ⊢
      tauto
    · apply Nat.eq_of_testBit_eq; intro k
      have hs := congrArg (fun x => x.testBit k) (h s)
      simp only [orIdx_val, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit,
        Bool.and_eq_false_iff, Bool.or_eq_false_iff] at hs ⊢
      tauto
  · rintro ⟨hac, hbc⟩ s
    apply Nat.eq_of_testBit_eq; intro k
    have ha := congrArg (fun x => x.testBit k) (hac s)
    have hb := congrArg (fun x => x.testBit k) (hbc s)
    simp only [orIdx_val, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit,
      Bool.and_eq_false_iff, Bool.or_eq_false_iff] at ha hb ⊢
    tauto

lemma disjoint_or_right_iff {r : ℕ} {n : Fin r → ℕ} (a b c : MultiIdx n) :
    DisjointIdx a (orIdx b c) ↔ DisjointIdx a b ∧ DisjointIdx a c := by
  constructor
  · intro h
    have h' := (disjoint_or_left_iff b c a).mp h.symm
    exact ⟨h'.1.symm, h'.2.symm⟩
  · rintro ⟨hab, hac⟩
    exact ((disjoint_or_left_iff b c a).mpr ⟨hab.symm, hac.symm⟩).symm

/-- Most-significant-bit (MSB) flag packing $\iota(\mathbf{a}) \in \{0, \dots, 2^m - 1\}$. -/
def msbPack : ∀ {r : ℕ} (n : Fin r → ℕ), MultiIdx n → ℕ
  | 0, _, _ => 0
  | _ + 1, n, a =>
      (a 0).val * 2 ^ (∑ s : Fin _, n s.succ) + msbPack (fun s => n s.succ) (fun s => a s.succ)

lemma msbPack_lt : ∀ {r : ℕ} (n : Fin r → ℕ) (a : MultiIdx n),
    msbPack n a < 2 ^ (∑ s : Fin r, n s)
  | 0, _, _ => by simp [msbPack]
  | _ + 1, n, a => by
    simp only [msbPack, Fin.sum_univ_succ, pow_add]
    have h0 : (a 0).val < 2 ^ n 0 := (a 0).isLt
    have htail := msbPack_lt (fun s => n s.succ) (fun s => a s.succ)
    set w := 2 ^ (∑ s : Fin _, n s.succ)
    calc (a 0).val * w + msbPack (fun s => n s.succ) (fun s => a s.succ)
        < (a 0).val * w + w := Nat.add_lt_add_left htail _
      _ = ((a 0).val + 1) * w := by ring
      _ ≤ 2 ^ n 0 * w := Nat.mul_le_mul_right w h0

lemma msbPack_zero : ∀ {r : ℕ} (n : Fin r → ℕ), msbPack n 0 = 0
  | 0, _ => rfl
  | _ + 1, n => by
    simp only [msbPack, MultiIdx.zero_apply, Nat.zero_mul, Nat.zero_add]
    exact msbPack_zero (fun s => n s.succ)

lemma msbPack_injective : ∀ {r : ℕ} (n : Fin r → ℕ), Function.Injective (msbPack n)
  | 0, _, a, b, _ => by ext s; exact Fin.elim0 s
  | _ + 1, n, a, b, h => by
    simp only [msbPack] at h
    set w := ∑ s : Fin _, n s.succ
    have ha := msbPack_lt (fun s => n s.succ) (fun s => a s.succ)
    have hb := msbPack_lt (fun s => n s.succ) (fun s => b s.succ)
    have h0 : (a 0).val = (b 0).val := by
      have hdiv := congrArg (· / 2 ^ w) h
      have hd1 : ((a 0).val * 2 ^ w + msbPack (fun s => n s.succ) (fun s => a s.succ)) / 2 ^ w =
          (a 0).val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
          Nat.div_eq_of_lt ha, Nat.zero_add]
      have hd2 : ((b 0).val * 2 ^ w + msbPack (fun s => n s.succ) (fun s => b s.succ)) / 2 ^ w =
          (b 0).val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos w),
          Nat.div_eq_of_lt hb, Nat.zero_add]
      rw [hd1, hd2] at hdiv
      exact hdiv
    have htail_eq : msbPack (fun s => n s.succ) (fun s => a s.succ) =
        msbPack (fun s => n s.succ) (fun s => b s.succ) := by
      rw [h0] at h; omega
    have htail := msbPack_injective (fun s => n s.succ) htail_eq
    ext s
    refine Fin.cases h0 (fun t => ?_) s
    exact congrArg (fun f => (f t).val) htail

lemma msbPack_eq_zero_iff {r : ℕ} (n : Fin r → ℕ) (a : MultiIdx n) :
    msbPack n a = 0 ↔ a = 0 := by
  constructor
  · intro h; exact msbPack_injective n (h.trans (msbPack_zero n).symm)
  · intro h; subst h; exact msbPack_zero n

lemma msbPack_and : ∀ {r : ℕ} (n : Fin r → ℕ) (a b : MultiIdx n),
    msbPack n a &&& msbPack n b =
      msbPack n (fun s => ⟨(a s).val &&& (b s).val, Nat.and_lt_two_pow _ (b s).isLt⟩)
  | 0, _, _, _ => by simp [msbPack]
  | _ + 1, n, a, b => by
    simp only [msbPack]
    have ha := msbPack_lt (fun s => n s.succ) (fun s => a s.succ)
    have hb := msbPack_lt (fun s => n s.succ) (fun s => b s.succ)
    rw [nat_and_mul_two_pow_add _ _ _ _ _ ha hb]
    exact congrArg (_ + ·) (msbPack_and (fun s => n s.succ) (fun s => a s.succ) (fun s => b s.succ))

/-- MSB packing preserves bitwise disjointness: `ι(a) &&& ι(b) = 0 ↔ DisjointIdx a b`. -/
theorem msbPack_and_eq_zero_iff {r : ℕ} (n : Fin r → ℕ) (a b : MultiIdx n) :
    msbPack n a &&& msbPack n b = 0 ↔ DisjointIdx a b := by
  rw [msbPack_and, msbPack_eq_zero_iff]
  constructor
  · intro h s
    exact congrArg (fun f => (f s).val) h
  · intro h
    ext s
    exact h s

/-- MSB packing preserves bitwise OR: `ι(orIdx a b) = ι(a) ||| ι(b)`. -/
theorem msbPack_or : ∀ {r : ℕ} (n : Fin r → ℕ) (a b : MultiIdx n),
    msbPack n (orIdx a b) = msbPack n a ||| msbPack n b
  | 0, _, _, _ => by simp [msbPack]
  | _ + 1, n, a, b => by
    simp only [msbPack, orIdx_val]
    have ha := msbPack_lt (fun s => n s.succ) (fun s => a s.succ)
    have hb := msbPack_lt (fun s => n s.succ) (fun s => b s.succ)
    rw [nat_or_mul_two_pow_add _ _ _ _ _ ha hb]
    exact congrArg (_ + ·) (msbPack_or (fun s => n s.succ) (fun s => a s.succ) (fun s => b s.succ))

/-! ## Section 3: The Truncated Divided-Power Algebra `DPAlg n` over `ZMod 2` -/

/-- The finite-dimensional $r$-variable truncated divided-power algebra
$\mathcal{O}_r(n_0, \dots, n_{r-1})$ over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$. -/
@[ext]
structure DPAlg {r : ℕ} (n : Fin r → ℕ) where
  coeff : MultiIdx n → ZMod 2

namespace DPAlg

variable {r : ℕ} {n : Fin r → ℕ}

/-- Standard divided-power basis monomial $x^{(\mathbf{a})}$. -/
def basis (a : MultiIdx n) : DPAlg n :=
  ⟨fun c => if c = a then 1 else 0⟩

@[simp] lemma basis_coeff (a c : MultiIdx n) :
    (basis a).coeff c = if c = a then 1 else 0 := rfl

instance : Zero (DPAlg n) := ⟨⟨fun _ => 0⟩⟩
instance : Add (DPAlg n) := ⟨fun f g => ⟨fun c => f.coeff c + g.coeff c⟩⟩
instance : Neg (DPAlg n) := ⟨fun f => ⟨fun c => -f.coeff c⟩⟩
instance : Sub (DPAlg n) := ⟨fun f g => ⟨fun c => f.coeff c - g.coeff c⟩⟩
instance : SMul (ZMod 2) (DPAlg n) := ⟨fun s f => ⟨fun c => s * f.coeff c⟩⟩
instance : One (DPAlg n) := ⟨basis 0⟩

/-- Bitwise-disjoint divided-power multiplication on `DPAlg n`. -/
instance : Mul (DPAlg n) :=
  ⟨fun f g => ⟨fun c =>
    ∑ a : MultiIdx n, ∑ b : MultiIdx n,
      if DisjointIdx a b ∧ orIdx a b = c then f.coeff a * g.coeff b else 0⟩⟩

@[simp] lemma zero_coeff (c : MultiIdx n) : (0 : DPAlg n).coeff c = 0 := rfl
@[simp] lemma add_coeff (f g : DPAlg n) (c : MultiIdx n) :
    (f + g).coeff c = f.coeff c + g.coeff c := rfl
@[simp] lemma neg_coeff (f : DPAlg n) (c : MultiIdx n) :
    (-f).coeff c = -f.coeff c := rfl
@[simp] lemma sub_coeff (f g : DPAlg n) (c : MultiIdx n) :
    (f - g).coeff c = f.coeff c - g.coeff c := rfl
@[simp] lemma smul_coeff (s : ZMod 2) (f : DPAlg n) (c : MultiIdx n) :
    (s • f).coeff c = s * f.coeff c := rfl
@[simp] lemma one_coeff (c : MultiIdx n) :
    (1 : DPAlg n).coeff c = if c = 0 then 1 else 0 := rfl
lemma mul_coeff (f g : DPAlg n) (c : MultiIdx n) :
    (f * g).coeff c = ∑ a : MultiIdx n, ∑ b : MultiIdx n,
      if DisjointIdx a b ∧ orIdx a b = c then f.coeff a * g.coeff b else 0 := rfl

lemma add_self (f : DPAlg n) : f + f = 0 := by
  ext c; simp [zmod2_add_self]

lemma neg_eq (f : DPAlg n) : -f = f := by
  ext c; exact zmod2_neg_eq (f.coeff c)

instance : AddCommGroup (DPAlg n) where
  add_assoc f g h := by ext c; simp [add_assoc]
  zero_add f := by ext c; simp
  add_zero f := by ext c; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg f g := by ext c; exact sub_eq_add_neg (f.coeff c) (g.coeff c)
  neg_add_cancel f := by ext c; exact neg_add_cancel (f.coeff c)
  add_comm f g := by ext c; simp [add_comm]

instance : Module (ZMod 2) (DPAlg n) where
  one_smul f := by ext c; simp
  mul_smul s t f := by ext c; simp [mul_assoc]
  smul_zero s := by ext c; simp
  smul_add s f g := by ext c; simp [mul_add]
  add_smul s t f := by ext c; simp [add_mul]
  zero_smul f := by ext c; simp

@[simp] lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → DPAlg n) (c : MultiIdx n) :
    (∑ i ∈ s, f i).coeff c = ∑ i ∈ s, (f i).coeff c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every element expands uniquely in the divided-power basis $\{x^{(\mathbf{a})}\}$. -/
theorem eq_sum_basis (f : DPAlg n) : f = ∑ a : MultiIdx n, f.coeff a • basis a := by
  ext c
  rw [finset_sum_coeff]
  simp [basis_coeff]

lemma mul_comm' (f g : DPAlg n) : f * g = g * f := by
  ext c
  simp only [mul_coeff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hiff : (DisjointIdx a b ∧ orIdx a b = c) ↔ (DisjointIdx b a ∧ orIdx b a = c) := by
    constructor <;> rintro ⟨hd, ho⟩
    · exact ⟨hd.symm, by rw [orIdx_comm]; exact ho⟩
    · exact ⟨hd.symm, by rw [orIdx_comm]; exact ho⟩
  by_cases h : DisjointIdx a b ∧ orIdx a b = c
  · rw [if_pos h, if_pos (hiff.mp h), mul_comm]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

lemma one_mul' (f : DPAlg n) : (1 : DPAlg n) * f = f := by
  ext c
  simp only [mul_coeff, one_coeff]
  have h1 : ∀ a : MultiIdx n,
      (∑ b : MultiIdx n, if DisjointIdx a b ∧ orIdx a b = c
        then (if a = 0 then (1 : ZMod 2) else 0) * f.coeff b else 0) =
      if a = 0 then (∑ b : MultiIdx n, if DisjointIdx 0 b ∧ orIdx 0 b = c then f.coeff b else 0)
      else 0 := by
    intro a
    split_ifs with ha
    · subst ha; simp only [one_mul]
    · simp only [zero_mul, ite_self, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_ite_eq' Finset.univ (0 : MultiIdx n)]
  simp only [Finset.mem_univ, ite_true, DisjointIdx.zero_left, orIdx_zero_left, true_and]
  rw [Finset.sum_ite_eq' Finset.univ c]
  simp

lemma mul_assoc' (f g h : DPAlg n) : (f * g) * h = f * (g * h) := by
  ext d
  simp only [mul_coeff]
  have hL : (∑ x : MultiIdx n, ∑ c : MultiIdx n,
      if DisjointIdx x c ∧ orIdx x c = d then
        (∑ a : MultiIdx n, ∑ b : MultiIdx n,
          if DisjointIdx a b ∧ orIdx a b = x then f.coeff a * g.coeff b else 0) * h.coeff c
      else 0) =
      ∑ a : MultiIdx n, ∑ b : MultiIdx n, ∑ c : MultiIdx n,
        if DisjointIdx a b ∧ DisjointIdx (orIdx a b) c ∧ orIdx (orIdx a b) c = d
        then f.coeff a * g.coeff b * h.coeff c else 0 := by
    simp_rw [Finset.sum_mul]
    have step1 : ∀ x c : MultiIdx n,
        (if DisjointIdx x c ∧ orIdx x c = d then
          ∑ a : MultiIdx n, ∑ b : MultiIdx n,
            (if DisjointIdx a b ∧ orIdx a b = x then f.coeff a * g.coeff b else 0) * h.coeff c
        else 0) =
        ∑ a : MultiIdx n, ∑ b : MultiIdx n,
          if DisjointIdx x c ∧ orIdx x c = d ∧ DisjointIdx a b ∧ orIdx a b = x
          then f.coeff a * g.coeff b * h.coeff c else 0 := by
      intro x c
      by_cases hx : DisjointIdx x c ∧ orIdx x c = d
      · rw [if_pos hx]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : DisjointIdx a b ∧ orIdx a b = x
        · rw [if_pos hab, if_pos ⟨hx.1, hx.2, hab.1, hab.2⟩]
        · rw [if_neg hab, zero_mul, if_neg (fun hh => hab ⟨hh.2.2.1, hh.2.2.2⟩)]
      · rw [if_neg hx]
        symm
        apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro b _
        rw [if_neg (fun hh => hx ⟨hh.1, hh.2.1⟩)]
    simp_rw [step1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext c; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (orIdx a b)]
    · by_cases hcond : DisjointIdx a b ∧ DisjointIdx (orIdx a b) c ∧ orIdx (orIdx a b) c = d
      · rw [if_pos ⟨hcond.2.1, hcond.2.2, hcond.1, rfl⟩, if_pos hcond]
      · rw [if_neg (fun hh => hcond ⟨hh.2.2.1, hh.1, hh.2.1⟩), if_neg hcond]
    · intro x _ hxne
      rw [if_neg (fun hh => hxne hh.2.2.2.symm)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hR : (∑ a : MultiIdx n, ∑ y : MultiIdx n,
      if DisjointIdx a y ∧ orIdx a y = d then
        f.coeff a * (∑ b : MultiIdx n, ∑ c : MultiIdx n,
          if DisjointIdx b c ∧ orIdx b c = y then g.coeff b * h.coeff c else 0)
      else 0) =
      ∑ a : MultiIdx n, ∑ b : MultiIdx n, ∑ c : MultiIdx n,
        if DisjointIdx b c ∧ DisjointIdx a (orIdx b c) ∧ orIdx a (orIdx b c) = d
        then f.coeff a * (g.coeff b * h.coeff c) else 0 := by
    have step1 : ∀ a y : MultiIdx n,
        (if DisjointIdx a y ∧ orIdx a y = d then
          f.coeff a * ∑ b : MultiIdx n, ∑ c : MultiIdx n,
            if DisjointIdx b c ∧ orIdx b c = y then g.coeff b * h.coeff c else 0
        else 0) =
        ∑ b : MultiIdx n, ∑ c : MultiIdx n,
          if DisjointIdx a y ∧ orIdx a y = d ∧ DisjointIdx b c ∧ orIdx b c = y
          then f.coeff a * (g.coeff b * h.coeff c) else 0 := by
      intro a y
      by_cases hy : DisjointIdx a y ∧ orIdx a y = d
      · rw [if_pos hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hbc : DisjointIdx b c ∧ orIdx b c = y
        · rw [if_pos hbc, if_pos ⟨hy.1, hy.2, hbc.1, hbc.2⟩]
        · rw [if_neg hbc, mul_zero, if_neg (fun hh => hbc ⟨hh.2.2.1, hh.2.2.2⟩)]
      · rw [if_neg hy]
        symm
        apply Finset.sum_eq_zero; intro b _
        apply Finset.sum_eq_zero; intro c _
        rw [if_neg (fun hh => hy ⟨hh.1, hh.2.1⟩)]
    simp_rw [step1]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single (orIdx b c)]
    · by_cases hcond : DisjointIdx b c ∧ DisjointIdx a (orIdx b c) ∧ orIdx a (orIdx b c) = d
      · rw [if_pos ⟨hcond.2.1, hcond.2.2, hcond.1, rfl⟩, if_pos hcond]
      · rw [if_neg (fun hh => hcond ⟨hh.2.2.1, hh.1, hh.2.1⟩), if_neg hcond]
    · intro y _ hyne
      rw [if_neg (fun hh => hyne hh.2.2.2.symm)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  have hiff :
      (DisjointIdx a b ∧ DisjointIdx (orIdx a b) c ∧ orIdx (orIdx a b) c = d) ↔
      (DisjointIdx b c ∧ DisjointIdx a (orIdx b c) ∧ orIdx a (orIdx b c) = d) := by
    rw [disjoint_or_left_iff, disjoint_or_right_iff, orIdx_assoc]
    tauto
  by_cases hc : DisjointIdx a b ∧ DisjointIdx (orIdx a b) c ∧ orIdx (orIdx a b) c = d
  · rw [if_pos hc, if_pos (hiff.mp hc), mul_assoc]
  · rw [if_neg hc, if_neg (fun h' => hc (hiff.mpr h'))]

lemma left_distrib' (f g h : DPAlg n) : f * (g + h) = f * g + f * h := by
  ext c
  simp only [mul_coeff, add_coeff]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma right_distrib' (f g h : DPAlg n) : (f + g) * h = f * h + g * h := by
  rw [mul_comm', left_distrib', mul_comm' h f, mul_comm' h g]

lemma zero_mul' (f : DPAlg n) : (0 : DPAlg n) * f = 0 := by
  ext c; simp [mul_coeff]

lemma mul_zero' (f : DPAlg n) : f * (0 : DPAlg n) = 0 := by
  ext c; simp [mul_coeff]

instance : CommRing (DPAlg n) where
  mul_assoc := mul_assoc'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  one_mul := one_mul'
  mul_one f := by rw [mul_comm', one_mul']
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  mul_comm := mul_comm'

lemma smul_mul_assoc' (s : ZMod 2) (f g : DPAlg n) : (s • f) * g = s • (f * g) := by
  ext c
  simp only [mul_coeff, smul_coeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma mul_smul_comm' (s : ZMod 2) (f g : DPAlg n) : f * (s • g) = s • (f * g) := by
  rw [mul_comm, smul_mul_assoc', mul_comm]

instance : IsScalarTower (ZMod 2) (DPAlg n) (DPAlg n) := ⟨smul_mul_assoc'⟩
instance : SMulCommClass (ZMod 2) (DPAlg n) (DPAlg n) :=
  ⟨fun s f g => (mul_smul_comm' s f g).symm⟩

/-- Basis multiplication formula via bitwise disjointness:
$x^{(\mathbf{a})} \cdot x^{(\mathbf{b})} = x^{(\mathbf{a} \mid \mathbf{b})}$ if
$\mathbf{a} \mathbin{\&} \mathbf{b} = \mathbf{0}$, and $0$ otherwise. -/
theorem basis_mul (a b : MultiIdx n) :
    basis a * basis b = if DisjointIdx a b then basis (orIdx a b) else 0 := by
  ext c
  simp only [mul_coeff, basis_coeff]
  have hinner : ∀ x : MultiIdx n,
      (∑ y : MultiIdx n,
        if DisjointIdx x y ∧ orIdx x y = c then
          (if x = a then (1 : ZMod 2) else 0) * (if y = b then 1 else 0)
        else 0) =
      if x = a then (if DisjointIdx a b ∧ orIdx a b = c then 1 else 0) else 0 := by
    intro x
    by_cases hx : x = a
    · subst hx
      simp only [ite_true, one_mul]
      rw [Finset.sum_eq_single b]
      · simp
      · intro y _ hy; simp [hy]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · simp only [if_neg hx, zero_mul, ite_self, Finset.sum_const_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ a]
  simp only [Finset.mem_univ, ite_true]
  by_cases hd : DisjointIdx a b
  · rw [if_pos hd]; simp [hd, basis_coeff, eq_comm]
  · rw [if_neg hd]; simp [hd]

/-- **Theorem Block #1, Part (1) (MSB Bitwise Disjointness)**:
Under MSB packing, $x^{(\mathbf{a})} \cdot x^{(\mathbf{b})} = x^{(\mathbf{a} \mid \mathbf{b})}$
iff $(\iota(\mathbf{a}) \mathbin{\&} \iota(\mathbf{b})) = 0$, and $0$ otherwise. -/
theorem basis_mul_msbPack (a b : MultiIdx n) :
    basis a * basis b = if msbPack n a &&& msbPack n b = 0 then basis (orIdx a b) else 0 := by
  simp only [basis_mul, msbPack_and_eq_zero_iff]

/-- **Theorem Block #1, Part (1') (Lucas Binomial Rule)**:
The bitwise-disjoint multiplication coincides with the divided-power binomial product
$\left(\prod_s \binom{a_s + b_s}{a_s}\right) x^{(\mathbf{a} + \mathbf{b})}$. -/
theorem basis_mul_binomial (a b : MultiIdx n) :
    basis a * basis b =
      (∏ s : Fin r, (((a s).val + (b s).val).choose (a s).val : ZMod 2)) •
        (if h : ∀ s : Fin r, (a s).val + (b s).val < 2 ^ n s
         then basis (fun s => ⟨(a s).val + (b s).val, h s⟩) else 0) := by
  rw [basis_mul]
  have hprod : (∏ s : Fin r, (((a s).val + (b s).val).choose (a s).val : ZMod 2)) =
      if DisjointIdx a b then 1 else 0 := by
    simp_rw [choose_add_cast_zmod2, bitDisjZ2]
    by_cases hd : DisjointIdx a b
    · rw [if_pos hd]
      exact Finset.prod_eq_one fun s _ => if_pos (hd s)
    · rw [if_neg hd]
      have hex : ∃ s : Fin r, (a s).val &&& (b s).val ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hd hall
      rcases hex with ⟨s0, hs0⟩
      exact Finset.prod_eq_zero (Finset.mem_univ s0) (if_neg hs0)
  rw [hprod]
  by_cases hd : DisjointIdx a b
  · rw [if_pos hd, if_pos hd, one_smul]
    have hlt : ∀ s : Fin r, (a s).val + (b s).val < 2 ^ n s := fun s => by
      rw [nat_add_eq_or_of_and_eq_zero _ _ (hd s)]
      exact Nat.or_lt_two_pow (a s).isLt (b s).isLt
    rw [dif_pos hlt]
    congr 1
    ext s
    exact (nat_add_eq_or_of_and_eq_zero _ _ (hd s)).symm
  · rw [if_neg hd, if_neg hd, zero_smul]

/-! ## Section 4: Square-Zero Vanishing and Constant Submodule $\mathbb{F}_2 \cdot 1$ -/

/-- The one-dimensional constant subspace $\mathbb{F}_2 \cdot 1 \subseteq \mathcal{O}_r(\mathbf{n})$. -/
def constSubmodule (n : Fin r → ℕ) : Submodule (ZMod 2) (DPAlg n) :=
  Submodule.span (ZMod 2) {(1 : DPAlg n)}

lemma mem_constSubmodule_iff (f : DPAlg n) :
    f ∈ constSubmodule n ↔ ∃ c : ZMod 2, f = c • (1 : DPAlg n) := by
  simp [constSubmodule, Submodule.mem_span_singleton, eq_comm]

lemma mem_constSubmodule_iff_coeff (f : DPAlg n) :
    f ∈ constSubmodule n ↔ ∀ a : MultiIdx n, a ≠ 0 → f.coeff a = 0 := by
  rw [mem_constSubmodule_iff]
  constructor
  · rintro ⟨c, rfl⟩ a ha
    simp [ha]
  · intro h
    refine ⟨f.coeff 0, ?_⟩
    ext a
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha, h a ha]

lemma one_mem_constSubmodule : (1 : DPAlg n) ∈ constSubmodule n :=
  Submodule.subset_span (Set.mem_singleton 1)

/-- **Theorem Block #1, Part (2a) (Monomial Square-Zero Vanishing)**:
Every non-constant divided-power monomial satisfies $(x^{(\mathbf{a})})^2 = 0$. -/
theorem basis_sq_eq_zero {a : MultiIdx n} (ha : a ≠ 0) :
    basis a * basis a = 0 := by
  rw [basis_mul]
  have hnd : ¬ DisjointIdx a a := by
    intro hd
    apply ha
    ext s
    have hs := hd s
    simpa [Nat.and_self] using hs
  rw [if_neg hnd]

/-- Characteristic-2 Frobenius additivity: $(f + g)^2 = f^2 + g^2$. -/
lemma add_mul_self (f g : DPAlg n) : (f + g) * (f + g) = f * f + g * g := by
  have h : (f + g) * (f + g) = f * f + (f * g + f * g) + g * g := by ring
  rw [h, add_self, add_zero]

/-- Characteristic-2 Frobenius additivity over finite sums. -/
lemma finset_sum_mul_self {ι : Type*} (s : Finset ι) (f : ι → DPAlg n) :
    (∑ i ∈ s, f i) * (∑ i ∈ s, f i) = ∑ i ∈ s, f i * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_mul_self, ih, Finset.sum_insert ha]

/-- **Theorem Block #1, Part (2b) (Universal Square Collapse to $\mathbb{F}_2 \cdot 1$)**:
For every $w \in \mathcal{O}_r(\mathbf{n})$, $w^2 = w_{\mathbf{0}} \cdot 1 \in \mathbb{F}_2 \cdot 1$. -/
theorem mul_self_eq_const (w : DPAlg n) : w * w = w.coeff 0 • (1 : DPAlg n) := by
  conv_lhs => rw [eq_sum_basis w]
  rw [finset_sum_mul_self]
  rw [Finset.sum_eq_single (0 : MultiIdx n)]
  · rw [smul_mul_assoc', mul_smul_comm', smul_smul, zmod2_mul_self]
    change w.coeff 0 • ((1 : DPAlg n) * 1) = w.coeff 0 • 1
    rw [mul_one]
  · intro a _ ha
    rw [smul_mul_assoc', mul_smul_comm', basis_sq_eq_zero ha, smul_zero, smul_zero]
  · intro habs; exact absurd (Finset.mem_univ _) habs

theorem mul_self_mem_const (w : DPAlg n) : w * w ∈ constSubmodule n := by
  rw [mem_constSubmodule_iff]
  exact ⟨w.coeff 0, mul_self_eq_const w⟩

/-! ## Section 5: Partial Derivations $D_s$, Commutativity, and Leibniz Rule -/

/-- The $s$-th partial special divided-power derivation $D_s : \mathcal{O}_r(\mathbf{n}) \to \mathcal{O}_r(\mathbf{n})$. -/
def partialDeriv (s : Fin r) (f : DPAlg n) : DPAlg n :=
  ⟨fun c =>
    if h : (c s).val + 1 < 2 ^ n s then
      f.coeff (Function.update c s ⟨(c s).val + 1, h⟩)
    else 0⟩

lemma partialDeriv_coeff (s : Fin r) (f : DPAlg n) (c : MultiIdx n) :
    (partialDeriv s f).coeff c =
      if h : (c s).val + 1 < 2 ^ n s then
        f.coeff (Function.update c s ⟨(c s).val + 1, h⟩)
      else 0 := rfl

lemma partialDeriv_zero (s : Fin r) : partialDeriv s (0 : DPAlg n) = 0 := by
  ext c; simp [partialDeriv_coeff]

lemma partialDeriv_add (s : Fin r) (f g : DPAlg n) :
    partialDeriv s (f + g) = partialDeriv s f + partialDeriv s g := by
  ext c; simp only [partialDeriv_coeff, add_coeff]; split_ifs <;> simp

lemma partialDeriv_smul (s : Fin r) (a : ZMod 2) (f : DPAlg n) :
    partialDeriv s (a • f) = a • partialDeriv s f := by
  ext c; simp only [partialDeriv_coeff, smul_coeff]; split_ifs <;> simp

lemma partialDeriv_finset_sum {ι : Type*} (s : Fin r) (S : Finset ι) (f : ι → DPAlg n) :
    partialDeriv s (∑ i ∈ S, f i) = ∑ i ∈ S, partialDeriv s (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [partialDeriv_zero]
  | insert a S ha ih => simp [Finset.sum_insert ha, partialDeriv_add, ih]

/-- `partialDeriv s` packaged as a `ZMod 2`-linear map. -/
def partialDerivLin (s : Fin r) : DPAlg n →ₗ[ZMod 2] DPAlg n where
  toFun := partialDeriv s
  map_add' := partialDeriv_add s
  map_smul' := partialDeriv_smul s

/-- Action of $D_s$ on a basis monomial $x^{(\mathbf{a})}$:
$D_s(x^{(\mathbf{a})}) = x^{(\mathbf{a} - \mathbf{e}_s)}$ if $a_s \ge 1$, else $0$. -/
theorem partialDeriv_basis (s : Fin r) (a : MultiIdx n) :
    partialDeriv s (basis a) =
      if 0 < (a s).val then
        basis (Function.update a s ⟨(a s).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a s).isLt⟩)
      else 0 := by
  ext c
  simp only [partialDeriv_coeff, basis_coeff]
  by_cases ha : 0 < (a s).val
  · rw [if_pos ha]
    simp only [basis_coeff]
    by_cases hc : (c s).val + 1 < 2 ^ n s
    · rw [dif_pos hc]
      have hiff : Function.update c s ⟨(c s).val + 1, hc⟩ = a ↔
          c = Function.update a s ⟨(a s).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a s).isLt⟩ := by
        constructor
        · intro heq
          ext t
          by_cases ht : t = s
          · subst ht
            have hv := congrArg (fun f => (f t).val) heq
            simp only [Function.update_self] at hv ⊢
            omega
          · have hv := congrArg (fun f => (f t).val) heq
            simp only [Function.update_of_ne ht] at hv ⊢
            exact hv
        · intro heq
          ext t
          by_cases ht : t = s
          · subst ht
            have hv := congrArg (fun f => (f t).val) heq
            simp only [Function.update_self] at hv ⊢
            omega
          · have hv := congrArg (fun f => (f t).val) heq
            simp only [Function.update_of_ne ht] at hv ⊢
            exact hv
      by_cases heq : Function.update c s ⟨(c s).val + 1, hc⟩ = a
      · rw [if_pos heq, if_pos (hiff.mp heq)]
      · rw [if_neg heq, if_neg (fun h' => heq (hiff.mpr h'))]
    · rw [dif_neg hc]
      have hne : c ≠ Function.update a s ⟨(a s).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a s).isLt⟩ := by
        intro heq
        have hv := congrArg (fun f => (f s).val) heq
        simp only [Function.update_self] at hv
        have := (a s).isLt
        omega
      rw [if_neg hne]
  · rw [if_neg ha, zero_coeff]
    by_cases hc : (c s).val + 1 < 2 ^ n s
    · rw [dif_pos hc]
      have hne : Function.update c s ⟨(c s).val + 1, hc⟩ ≠ a := by
        intro heq
        have hv := congrArg (fun f => (f s).val) heq
        simp only [Function.update_self] at hv
        omega
      rw [if_neg hne]
    · rw [dif_neg hc]

/-- $D_s(1) = 0$ for every coordinate $s$. -/
theorem partialDeriv_one (s : Fin r) : partialDeriv s (1 : DPAlg n) = 0 := by
  change partialDeriv s (basis 0) = 0
  rw [partialDeriv_basis]
  simp

/-- Pairwise commutativity of partial derivations: $D_s D_t = D_t D_s$. -/
theorem partialDeriv_comm (s t : Fin r) (f : DPAlg n) :
    partialDeriv s (partialDeriv t f) = partialDeriv t (partialDeriv s f) := by
  by_cases hst : s = t
  · subst hst; rfl
  · ext c
    simp only [partialDeriv_coeff]
    by_cases hs : (c s).val + 1 < 2 ^ n s <;> by_cases ht : (c t).val + 1 < 2 ^ n t
    · rw [dif_pos hs, dif_pos ht]
      have ht' : (Function.update c s ⟨(c s).val + 1, hs⟩ t).val + 1 < 2 ^ n t := by
        simpa [Function.update_of_ne (Ne.symm hst)] using ht
      have hs' : (Function.update c t ⟨(c t).val + 1, ht⟩ s).val + 1 < 2 ^ n s := by
        simpa [Function.update_of_ne hst] using hs
      rw [dif_pos ht', dif_pos hs']
      congr 1
      ext u
      by_cases hu1 : u = t
      · subst hu1; simp [Function.update_of_ne (Ne.symm hst)]
      · by_cases hu2 : u = s
        · subst hu2; simp [Function.update_of_ne hst]
        · simp [Function.update_of_ne hu1, Function.update_of_ne hu2]
    · rw [dif_pos hs, dif_neg ht]
      have ht' : ¬ ((Function.update c s ⟨(c s).val + 1, hs⟩ t).val + 1 < 2 ^ n t) := by
        simpa [Function.update_of_ne (Ne.symm hst)] using ht
      rw [dif_neg ht']
    · rw [dif_neg hs, dif_pos ht]
      have hs' : ¬ ((Function.update c t ⟨(c t).val + 1, ht⟩ s).val + 1 < 2 ^ n s) := by
        simpa [Function.update_of_ne hst] using hs
      rw [dif_neg hs']
    · rw [dif_neg hs, dif_neg ht]

/-- Helper for the Leibniz rule on basis elements: 1D shift-disjointness identity in `ZMod 2`. -/
lemma bitDisjZ2_leibniz_1d (x y z : ℕ) :
    (if x &&& y = 0 ∧ (x ||| y) = z + 1 then (1 : ZMod 2) else 0) =
      (if 0 < x then
        if (x - 1) &&& y = 0 ∧ ((x - 1) ||| y) = z then (1 : ZMod 2) else 0
      else 0) +
      (if 0 < y then
        if x &&& (y - 1) = 0 ∧ (x ||| (y - 1)) = z then (1 : ZMod 2) else 0
      else 0) := by
  by_cases hsum : x + y = z + 1
  · have hL : (if x &&& y = 0 ∧ (x ||| y) = z + 1 then (1 : ZMod 2) else 0) = bitDisjZ2 x y := by
      simp only [bitDisjZ2]
      by_cases hd : x &&& y = 0
      · have hor : x ||| y = z + 1 := by
          rw [← nat_add_eq_or_of_and_eq_zero x y hd, hsum]
        rw [if_pos ⟨hd, hor⟩, if_pos hd]
      · rw [if_neg (fun h => hd h.1), if_neg hd]
    have hR1 : (if 0 < x then
        if (x - 1) &&& y = 0 ∧ ((x - 1) ||| y) = z then (1 : ZMod 2) else 0
      else 0) = if 0 < x then bitDisjZ2 (x - 1) y else 0 := by
      by_cases hx : 0 < x
      · rw [if_pos hx, if_pos hx]
        simp only [bitDisjZ2]
        by_cases hd : (x - 1) &&& y = 0
        · have hor : (x - 1) ||| y = z := by
            rw [← nat_add_eq_or_of_and_eq_zero (x - 1) y hd]; omega
          rw [if_pos ⟨hd, hor⟩, if_pos hd]
        · rw [if_neg (fun h => hd h.1), if_neg hd]
      · rw [if_neg hx, if_neg hx]
    have hR2 : (if 0 < y then
        if x &&& (y - 1) = 0 ∧ (x ||| (y - 1)) = z then (1 : ZMod 2) else 0
      else 0) = if 0 < y then bitDisjZ2 x (y - 1) else 0 := by
      by_cases hy : 0 < y
      · rw [if_pos hy, if_pos hy]
        simp only [bitDisjZ2]
        by_cases hd : x &&& (y - 1) = 0
        · have hor : x ||| (y - 1) = z := by
            rw [← nat_add_eq_or_of_and_eq_zero x (y - 1) hd]; omega
          rw [if_pos ⟨hd, hor⟩, if_pos hd]
        · rw [if_neg (fun h => hd h.1), if_neg hd]
      · rw [if_neg hy, if_neg hy]
    rw [hL, hR1, hR2]
    cases x with
    | zero =>
      cases y with
      | zero => omega
      | succ y' => simp [bitDisjZ2_zero_left]
    | succ x' =>
      cases y with
      | zero => simp [bitDisjZ2_zero_right]
      | succ y' =>
        simp only [Nat.succ_pos, ite_true, Nat.add_sub_cancel]
        exact bitDisjZ2_pascal x' y'
  · have hL : ¬ (x &&& y = 0 ∧ (x ||| y) = z + 1) := by
      rintro ⟨hd, hor⟩
      have := nat_add_eq_or_of_and_eq_zero x y hd
      omega
    have hR1 : (if 0 < x then
        if (x - 1) &&& y = 0 ∧ ((x - 1) ||| y) = z then (1 : ZMod 2) else 0
      else 0) = 0 := by
      split_ifs with hx hcond
      · have := nat_add_eq_or_of_and_eq_zero (x - 1) y hcond.1
        omega
      · rfl
      · rfl
    have hR2 : (if 0 < y then
        if x &&& (y - 1) = 0 ∧ (x ||| (y - 1)) = z then (1 : ZMod 2) else 0
      else 0) = 0 := by
      split_ifs with hy hcond
      · have := nat_add_eq_or_of_and_eq_zero x (y - 1) hcond.1
        omega
      · rfl
      · rfl
    rw [if_neg hL, hR1, hR2, add_zero]

/-- Leibniz rule for $D_s$ on basis monomials $x^{(\mathbf{a})} \cdot x^{(\mathbf{b})}$. -/
theorem partialDeriv_basis_mul (s : Fin r) (a b : MultiIdx n) :
    partialDeriv s (basis a * basis b) =
      partialDeriv s (basis a) * basis b + basis a * partialDeriv s (basis b) := by
  ext c
  rw [add_coeff]
  have hL : (partialDeriv s (basis a * basis b)).coeff c =
      (if ∀ t ≠ s, (a t).val &&& (b t).val = 0 ∧ ((a t).val ||| (b t).val) = (c t).val
       then (1 : ZMod 2) else 0) *
      (if (a s).val &&& (b s).val = 0 ∧ ((a s).val ||| (b s).val) = (c s).val + 1
       then (1 : ZMod 2) else 0) := by
    rw [basis_mul]
    by_cases hother : ∀ t ≠ s, (a t).val &&& (b t).val = 0 ∧ ((a t).val ||| (b t).val) = (c t).val
    · rw [if_pos hother, one_mul]
      by_cases hs : (a s).val &&& (b s).val = 0 ∧ ((a s).val ||| (b s).val) = (c s).val + 1
      · rw [if_pos hs]
        have hd : DisjointIdx a b := fun t => by
          by_cases ht : t = s
          · subst ht; exact hs.1
          · exact (hother t ht).1
        rw [if_pos hd, partialDeriv_coeff]
        have hlt : (c s).val + 1 < 2 ^ n s := by
          rw [← hs.2]; exact Nat.or_lt_two_pow (a s).isLt (b s).isLt
        rw [dif_pos hlt, basis_coeff]
        have heq : Function.update c s ⟨(c s).val + 1, hlt⟩ = orIdx a b := by
          ext t
          by_cases ht : t = s
          · subst ht; simp [hs.2]
          · simp [Function.update_of_ne ht, (hother t ht).2]
        rw [if_pos heq]
      · rw [if_neg hs]
        by_cases hd : DisjointIdx a b
        · rw [if_pos hd, partialDeriv_coeff]
          by_cases hlt : (c s).val + 1 < 2 ^ n s
          · rw [dif_pos hlt, basis_coeff]
            have hne : Function.update c s ⟨(c s).val + 1, hlt⟩ ≠ orIdx a b := by
              intro heq
              have hv := congrArg (fun f => (f s).val) heq
              simp only [Function.update_self, orIdx_val] at hv
              exact hs ⟨hd s, hv.symm⟩
            rw [if_neg hne]
          · rw [dif_neg hlt]
        · rw [if_neg hd, partialDeriv_zero, zero_coeff]
    · rw [if_neg hother, zero_mul]
      by_cases hd : DisjointIdx a b
      · rw [if_pos hd, partialDeriv_coeff]
        by_cases hlt : (c s).val + 1 < 2 ^ n s
        · rw [dif_pos hlt, basis_coeff]
          have hne : Function.update c s ⟨(c s).val + 1, hlt⟩ ≠ orIdx a b := by
            intro heq
            apply hother
            intro t ht
            have hv := congrArg (fun f => (f t).val) heq
            simp only [Function.update_of_ne ht, orIdx_val] at hv
            exact ⟨hd t, hv.symm⟩
          rw [if_neg hne]
        · rw [dif_neg hlt]
      · rw [if_neg hd, partialDeriv_zero, zero_coeff]
  have hR1 : (partialDeriv s (basis a) * basis b).coeff c =
      (if ∀ t ≠ s, (a t).val &&& (b t).val = 0 ∧ ((a t).val ||| (b t).val) = (c t).val
       then (1 : ZMod 2) else 0) *
      (if 0 < (a s).val then
        if ((a s).val - 1) &&& (b s).val = 0 ∧ (((a s).val - 1) ||| (b s).val) = (c s).val
        then (1 : ZMod 2) else 0
      else 0) := by
    rw [partialDeriv_basis]
    by_cases ha : 0 < (a s).val
    · rw [if_pos ha, if_pos ha, basis_mul]
      set a' : MultiIdx n := Function.update a s ⟨(a s).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a s).isLt⟩
      have ha'_s : (a' s).val = (a s).val - 1 := by simp [a']
      have ha'_ne : ∀ t ≠ s, (a' t).val = (a t).val := fun t ht => by simp [a', Function.update_of_ne ht]
      by_cases hother : ∀ t ≠ s, (a t).val &&& (b t).val = 0 ∧ ((a t).val ||| (b t).val) = (c t).val
      · rw [if_pos hother, one_mul]
        by_cases hs : ((a s).val - 1) &&& (b s).val = 0 ∧ (((a s).val - 1) ||| (b s).val) = (c s).val
        · rw [if_pos hs]
          have hd : DisjointIdx a' b := fun t => by
            by_cases ht : t = s
            · subst ht; rw [ha'_s]; exact hs.1
            · rw [ha'_ne t ht]; exact (hother t ht).1
          rw [if_pos hd, basis_coeff]
          have heq : c = orIdx a' b := by
            ext t
            by_cases ht : t = s
            · subst ht; simp [ha'_s, hs.2]
            · simp [ha'_ne t ht, (hother t ht).2]
          rw [if_pos heq]
        · rw [if_neg hs]
          by_cases hd : DisjointIdx a' b
          · rw [if_pos hd, basis_coeff]
            have hne : c ≠ orIdx a' b := by
              intro heq
              have hv := congrArg (fun f => (f s).val) heq
              simp only [orIdx_val, ha'_s] at hv
              have hds := hd s; rw [ha'_s] at hds
              exact hs ⟨hds, hv.symm⟩
            rw [if_neg hne]
          · rw [if_neg hd, zero_coeff]
      · rw [if_neg hother, zero_mul]
        by_cases hd : DisjointIdx a' b
        · rw [if_pos hd, basis_coeff]
          have hne : c ≠ orIdx a' b := by
            intro heq
            apply hother
            intro t ht
            have hv := congrArg (fun f => (f t).val) heq
            simp only [orIdx_val, ha'_ne t ht] at hv
            have hdt := hd t; rw [ha'_ne t ht] at hdt
            exact ⟨hdt, hv.symm⟩
          rw [if_neg hne]
        · rw [if_neg hd, zero_coeff]
    · rw [if_neg ha, if_neg ha, zero_mul, zero_coeff, mul_zero]
  have hR2 : (basis a * partialDeriv s (basis b)).coeff c =
      (if ∀ t ≠ s, (a t).val &&& (b t).val = 0 ∧ ((a t).val ||| (b t).val) = (c t).val
       then (1 : ZMod 2) else 0) *
      (if 0 < (b s).val then
        if (a s).val &&& ((b s).val - 1) = 0 ∧ ((a s).val ||| ((b s).val - 1)) = (c s).val
        then (1 : ZMod 2) else 0
      else 0) := by
    rw [partialDeriv_basis]
    by_cases hb : 0 < (b s).val
    · rw [if_pos hb, if_pos hb, basis_mul]
      set b' : MultiIdx n := Function.update b s ⟨(b s).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (b s).isLt⟩
      have hb'_s : (b' s).val = (b s).val - 1 := by simp [b']
      have hb'_ne : ∀ t ≠ s, (b' t).val = (b t).val := fun t ht => by simp [b', Function.update_of_ne ht]
      by_cases hother : ∀ t ≠ s, (a t).val &&& (b t).val = 0 ∧ ((a t).val ||| (b t).val) = (c t).val
      · rw [if_pos hother, one_mul]
        by_cases hs : (a s).val &&& ((b s).val - 1) = 0 ∧ ((a s).val ||| ((b s).val - 1)) = (c s).val
        · rw [if_pos hs]
          have hd : DisjointIdx a b' := fun t => by
            by_cases ht : t = s
            · subst ht; rw [hb'_s]; exact hs.1
            · rw [hb'_ne t ht]; exact (hother t ht).1
          rw [if_pos hd, basis_coeff]
          have heq : c = orIdx a b' := by
            ext t
            by_cases ht : t = s
            · subst ht; simp [hb'_s, hs.2]
            · simp [hb'_ne t ht, (hother t ht).2]
          rw [if_pos heq]
        · rw [if_neg hs]
          by_cases hd : DisjointIdx a b'
          · rw [if_pos hd, basis_coeff]
            have hne : c ≠ orIdx a b' := by
              intro heq
              have hv := congrArg (fun f => (f s).val) heq
              simp only [orIdx_val, hb'_s] at hv
              have hds := hd s; rw [hb'_s] at hds
              exact hs ⟨hds, hv.symm⟩
            rw [if_neg hne]
          · rw [if_neg hd, zero_coeff]
      · rw [if_neg hother, zero_mul]
        by_cases hd : DisjointIdx a b'
        · rw [if_pos hd, basis_coeff]
          have hne : c ≠ orIdx a b' := by
            intro heq
            apply hother
            intro t ht
            have hv := congrArg (fun f => (f t).val) heq
            simp only [orIdx_val, hb'_ne t ht] at hv
            have hdt := hd t; rw [hb'_ne t ht] at hdt
            exact ⟨hdt, hv.symm⟩
          rw [if_neg hne]
        · rw [if_neg hd, zero_coeff]
    · rw [if_neg hb, if_neg hb, mul_zero, zero_coeff, mul_zero]
  rw [hL, hR1, hR2, ← mul_add, ← bitDisjZ2_leibniz_1d (a s).val (b s).val (c s).val]

/-- **Leibniz Product Rule**: each $D_s$ is a derivation of $\mathcal{O}_r(\mathbf{n})$. -/
theorem partialDeriv_mul (s : Fin r) (f g : DPAlg n) :
    partialDeriv s (f * g) = partialDeriv s f * g + f * partialDeriv s g := by
  conv_lhs => rw [eq_sum_basis f, eq_sum_basis g]
  conv_rhs => rw [eq_sum_basis f, eq_sum_basis g]
  simp only [Finset.sum_mul, Finset.mul_sum, partialDeriv_finset_sum,
    smul_mul_assoc', mul_smul_comm', partialDeriv_smul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [partialDeriv_basis_mul, smul_add, smul_add]

/-- Corollary of Part (2): $(D_k u)^2 \in \mathbb{F}_2 \cdot 1$ for every $u$ and $k$. -/
theorem partialDeriv_sq_mem_const (k : Fin r) (u : DPAlg n) :
    partialDeriv k u * partialDeriv k u ∈ constSubmodule n :=
  mul_self_mem_const (partialDeriv k u)

/-! ## Section 6: Symmetric Biderivation Bracket and Theorem Block #1 -/

/-- Entrywise symmetry helper for $B^T = B$. -/
lemma symm_mat_apply {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (i j : Fin r) : B i j = B j i :=
  congrFun (congrFun hB j) i

/-- The symmetric orthogonal-symplectic biderivation bracket
$[f, g]_B := \sum_{i, j} B_{ij} D_i(f) D_j(g)$ on $\mathcal{O}_r(\mathbf{n})$. -/
def biderivBracket (B : Matrix (Fin r) (Fin r) (ZMod 2)) (f g : DPAlg n) : DPAlg n :=
  ∑ i : Fin r, ∑ j : Fin r, B i j • (partialDeriv i f * partialDeriv j g)

lemma biderivBracket_add_left (B : Matrix (Fin r) (Fin r) (ZMod 2)) (f₁ f₂ g : DPAlg n) :
    biderivBracket B (f₁ + f₂) g = biderivBracket B f₁ g + biderivBracket B f₂ g := by
  simp only [biderivBracket, partialDeriv_add, right_distrib, smul_add, Finset.sum_add_distrib]

lemma biderivBracket_add_right (B : Matrix (Fin r) (Fin r) (ZMod 2)) (f g₁ g₂ : DPAlg n) :
    biderivBracket B f (g₁ + g₂) = biderivBracket B f g₁ + biderivBracket B f g₂ := by
  simp only [biderivBracket, partialDeriv_add, left_distrib, smul_add, Finset.sum_add_distrib]

lemma biderivBracket_smul_left (B : Matrix (Fin r) (Fin r) (ZMod 2)) (c : ZMod 2) (f g : DPAlg n) :
    biderivBracket B (c • f) g = c • biderivBracket B f g := by
  simp only [biderivBracket, partialDeriv_smul, smul_mul_assoc', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

lemma biderivBracket_smul_right (B : Matrix (Fin r) (Fin r) (ZMod 2)) (c : ZMod 2) (f g : DPAlg n) :
    biderivBracket B f (c • g) = c • biderivBracket B f g := by
  simp only [biderivBracket, partialDeriv_smul, mul_smul_comm', Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

lemma biderivBracket_zero_left (B : Matrix (Fin r) (Fin r) (ZMod 2)) (g : DPAlg n) :
    biderivBracket B 0 g = 0 := by
  simp [biderivBracket, partialDeriv_zero]

lemma biderivBracket_zero_right (B : Matrix (Fin r) (Fin r) (ZMod 2)) (f : DPAlg n) :
    biderivBracket B f 0 = 0 := by
  simp [biderivBracket, partialDeriv_zero]

/-- Symmetry of $[\cdot, \cdot]_B$ when $B^T = B$. -/
theorem biderivBracket_comm {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (f g : DPAlg n) : biderivBracket B f g = biderivBracket B g f := by
  unfold biderivBracket
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [symm_mat_apply hB i j, mul_comm]

/-- **Theorem Block #1, Part (3) (Centrality of $\mathbb{F}_2 \cdot 1$)**:
$[1, g]_B = 0$ and $[f, 1]_B = 0$, hence $\mathbb{F}_2 \cdot 1$ is a central ideal. -/
theorem biderivBracket_one_left (B : Matrix (Fin r) (Fin r) (ZMod 2)) (g : DPAlg n) :
    biderivBracket B 1 g = 0 := by
  simp [biderivBracket, partialDeriv_one]

theorem biderivBracket_one_right (B : Matrix (Fin r) (Fin r) (ZMod 2)) (f : DPAlg n) :
    biderivBracket B f 1 = 0 := by
  simp [biderivBracket, partialDeriv_one]

theorem biderivBracket_const_left (B : Matrix (Fin r) (Fin r) (ZMod 2))
    {c : DPAlg n} (hc : c ∈ constSubmodule n) (g : DPAlg n) :
    biderivBracket B c g = 0 := by
  rcases (mem_constSubmodule_iff c).mp hc with ⟨α, rfl⟩
  rw [biderivBracket_smul_left, biderivBracket_one_left, smul_zero]

theorem biderivBracket_const_right (B : Matrix (Fin r) (Fin r) (ZMod 2))
    (f : DPAlg n) {c : DPAlg n} (hc : c ∈ constSubmodule n) :
    biderivBracket B f c = 0 := by
  rcases (mem_constSubmodule_iff c).mp hc with ⟨α, rfl⟩
  rw [biderivBracket_smul_right, biderivBracket_one_right, smul_zero]

/-- **Theorem Block #1, Part (4a) (Diagonal Collapse into $\mathbb{F}_2 \cdot 1$)**:
For every symmetric $B \in M_r(\mathbb{F}_2)$ and every $u \in \mathcal{O}_r(\mathbf{n})$,
$[u, u]_B = \sum_k B_{kk} (D_k u)^2 \in \mathbb{F}_2 \cdot 1$. -/
theorem biderivBracket_self_eq_diag {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (u : DPAlg n) :
    biderivBracket B u u = ∑ k : Fin r, B k k • (partialDeriv k u * partialDeriv k u) := by
  unfold biderivBracket
  let term : Fin r × Fin r → DPAlg n := fun p => B p.1 p.2 • (partialDeriv p.1 u * partialDeriv p.2 u)
  have hpair : (∑ i : Fin r, ∑ j : Fin r, term (i, j)) = ∑ p : Fin r × Fin r, term p :=
    (Fintype.sum_prod_type term).symm
  change (∑ i : Fin r, ∑ j : Fin r, term (i, j)) = ∑ k : Fin r, term (k, k)
  rw [hpair]
  have hpart : (∑ p : Fin r × Fin r, term p) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 = p.2), term p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2), term p) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1), term p) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin r × Fin r => p.1 = p.2) term]
    rw [add_assoc]
    congr 1
    have hsplit : Finset.univ.filter (fun p : Fin r × Fin r => ¬ p.1 = p.2) =
        Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2))
        (Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1)) := by
      rw [Finset.disjoint_filter]
      intro p _ h1 h2; exact lt_asymm h1 h2
    rw [hsplit, Finset.sum_union hdisj]
  rw [hpart]
  have htri : (∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.2 < p.1), term p) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2), term p := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by cases q; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq
    · intro p _
      simp only [term]
      rw [symm_mat_apply hB p.1 p.2, mul_comm]
  rw [htri, add_assoc, add_self, add_zero]
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Prod.ext heq (hp₁.symm.trans (heq.trans hp₂))
  · intro k _
    exact ⟨(k, k), by simp, rfl⟩
  · intro p hp
    cases p with
    | mk a b =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      subst hp
      rfl

theorem biderivBracket_self_mem_const {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (u : DPAlg n) : biderivBracket B u u ∈ constSubmodule n := by
  rw [biderivBracket_self_eq_diag hB]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (partialDeriv_sq_mem_const k u)

/-- First trilinear second-derivative sum $T(x; y, z)$ in the Jacobi identity proof. -/
private def jacobiT (B : Matrix (Fin r) (Fin r) (ZMod 2)) (x y z : DPAlg n) : DPAlg n :=
  ∑ i : Fin r, ∑ j : Fin r, ∑ s : Fin r, ∑ t : Fin r,
    (B i j * B s t) • (partialDeriv s (partialDeriv i x) * partialDeriv j y * partialDeriv t z)

/-- Second trilinear second-derivative sum $U(x; y, z)$ in the Jacobi identity proof. -/
private def jacobiU (B : Matrix (Fin r) (Fin r) (ZMod 2)) (x y z : DPAlg n) : DPAlg n :=
  ∑ i : Fin r, ∑ j : Fin r, ∑ s : Fin r, ∑ t : Fin r,
    (B i j * B s t) • (partialDeriv i y * partialDeriv s (partialDeriv j x) * partialDeriv t z)

private lemma biderivBracket_double_eq (B : Matrix (Fin r) (Fin r) (ZMod 2))
    (f g h : DPAlg n) :
    biderivBracket B (biderivBracket B f g) h = jacobiT B f g h + jacobiU B g f h := by
  unfold biderivBracket jacobiT jacobiU
  simp only [partialDeriv_finset_sum, partialDeriv_smul, partialDeriv_mul,
    Finset.sum_mul, smul_mul_assoc', Finset.smul_sum, smul_add, right_distrib]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext t
    rw [Finset.sum_comm]
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
    arg 2; ext j
    rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul, mul_comm (B s t) (B i j)]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul, mul_comm (B s t) (B i j)]

private lemma jacobiU_eq_jacobiT {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (f g h : DPAlg n) : jacobiU B f h g = jacobiT B f g h := by
  unfold jacobiU jacobiT
  let F : (Fin r × Fin r) × (Fin r × Fin r) → DPAlg n := fun p =>
    (B p.1.1 p.1.2 * B p.2.1 p.2.2) •
      (partialDeriv p.1.1 h * partialDeriv p.2.1 (partialDeriv p.1.2 f) * partialDeriv p.2.2 g)
  let G : (Fin r × Fin r) × (Fin r × Fin r) → DPAlg n := fun q =>
    (B q.1.1 q.1.2 * B q.2.1 q.2.2) •
      (partialDeriv q.2.1 (partialDeriv q.1.1 f) * partialDeriv q.1.2 g * partialDeriv q.2.2 h)
  have hLHS :
      (∑ i : Fin r, ∑ j : Fin r, ∑ s : Fin r, ∑ t : Fin r,
        (B i j * B s t) • (partialDeriv i h * partialDeriv s (partialDeriv j f) * partialDeriv t g)) =
      ∑ p : (Fin r × Fin r) × (Fin r × Fin r), F p := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, F]
  have hRHS :
      (∑ i : Fin r, ∑ j : Fin r, ∑ s : Fin r, ∑ t : Fin r,
        (B i j * B s t) • (partialDeriv s (partialDeriv i f) * partialDeriv j g * partialDeriv t h)) =
      ∑ q : (Fin r × Fin r) × (Fin r × Fin r), G q := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, G]
  rw [hLHS, hRHS]
  let e : ((Fin r × Fin r) × (Fin r × Fin r)) ≃ ((Fin r × Fin r) × (Fin r × Fin r)) :=
    { toFun := fun p => ((p.2.1, p.2.2), (p.1.2, p.1.1))
      invFun := fun q => ((q.2.2, q.2.1), (q.1.1, q.1.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  refine Fintype.sum_equiv e F G fun ⟨⟨i, j⟩, ⟨s, t⟩⟩ => ?_
  simp only [e, Equiv.coe_fn_mk, F, G]
  rw [symm_mat_apply hB i j, mul_comm (B j i) (B s t), partialDeriv_comm s j f]
  refine congrArg ((B s t * B j i) • ·) ?_
  rw [mul_assoc (partialDeriv i h), mul_comm (partialDeriv i h)]

/-- **Theorem Block #1, Part (4b) (Jacobi Identity on $\mathcal{O}_r(\mathbf{n})$)**:
For every symmetric $B \in M_r(\mathbb{F}_2)$, $[\cdot, \cdot]_B$ satisfies the Jacobi identity
identically on $\mathcal{O}_r(\mathbf{n})$. -/
theorem biderivBracket_jacobi {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (f g h : DPAlg n) :
    biderivBracket B (biderivBracket B f g) h +
    biderivBracket B (biderivBracket B g h) f +
    biderivBracket B (biderivBracket B h f) g = 0 := by
  rw [biderivBracket_double_eq, biderivBracket_double_eq, biderivBracket_double_eq]
  rw [jacobiU_eq_jacobiT hB g h f, jacobiU_eq_jacobiT hB h f g, jacobiU_eq_jacobiT hB f g h]
  have hrearr :
      (jacobiT B f g h + jacobiT B g h f) +
      (jacobiT B g h f + jacobiT B h f g) +
      (jacobiT B h f g + jacobiT B f g h) =
      (jacobiT B f g h + jacobiT B f g h) +
      (jacobiT B g h f + jacobiT B g h f) +
      (jacobiT B h f g + jacobiT B h f g) := by abel
  rw [hrearr]
  simp only [add_self, zero_add]

/-! ## Section 7: The Quotient Lie Algebra $\mathfrak{L}(\mathbf{n}; B) = \mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$ -/

/-- The underlying quotient vector space $\mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$. -/
abbrev QuotLie {r : ℕ} (n : Fin r → ℕ) := DPAlg n ⧸ constSubmodule n

lemma quotLie_add_self (x : QuotLie n) : x + x = 0 := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  rw [← Submodule.Quotient.mk_add, add_self, Submodule.Quotient.mk_zero]

/-- Well-definedness of $[\cdot, \cdot]_B$ modulo $\mathbb{F}_2 \cdot 1$. -/
lemma biderivBracket_congr (B : Matrix (Fin r) (Fin r) (ZMod 2))
    {f₁ f₂ g₁ g₂ : DPAlg n}
    (hf : (Submodule.Quotient.mk f₁ : QuotLie n) = Submodule.Quotient.mk f₂)
    (hg : (Submodule.Quotient.mk g₁ : QuotLie n) = Submodule.Quotient.mk g₂) :
    (Submodule.Quotient.mk (biderivBracket B f₁ g₁) : QuotLie n) =
      Submodule.Quotient.mk (biderivBracket B f₂ g₂) := by
  have hfd : f₁ - f₂ ∈ constSubmodule n := (Submodule.Quotient.eq (constSubmodule n)).mp hf
  have hgd : g₁ - g₂ ∈ constSubmodule n := (Submodule.Quotient.eq (constSubmodule n)).mp hg
  have hf_eq : f₁ = f₂ + (f₁ - f₂) := by abel
  have hg_eq : g₁ = g₂ + (g₁ - g₂) := by abel
  rw [hf_eq, hg_eq, biderivBracket_add_left, biderivBracket_add_right, biderivBracket_add_right,
    biderivBracket_const_left B hfd, biderivBracket_const_left B hfd,
    biderivBracket_const_right B f₂ hgd, add_zero, add_zero, add_zero]

/-- The induced Lie bracket on $\mathfrak{L}(\mathbf{n}; B) = \mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$. -/
def quotBracket (B : Matrix (Fin r) (Fin r) (ZMod 2)) :
    QuotLie n → QuotLie n → QuotLie n :=
  Quotient.lift₂
    (fun f g => (Submodule.Quotient.mk (biderivBracket B f g) : QuotLie n))
    (fun _ _ _ _ hf hg =>
      biderivBracket_congr B (Quotient.sound hf) (Quotient.sound hg))

@[simp] lemma quotBracket_mk (B : Matrix (Fin r) (Fin r) (ZMod 2)) (f g : DPAlg n) :
    quotBracket B (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      Submodule.Quotient.mk (biderivBracket B f g) := rfl

lemma quotBracket_add_left (B : Matrix (Fin r) (Fin r) (ZMod 2)) (x y z : QuotLie n) :
    quotBracket B (x + y) z = quotBracket B x z + quotBracket B y z := by
  refine Submodule.Quotient.induction_on _ x fun f₁ => ?_
  refine Submodule.Quotient.induction_on _ y fun f₂ => ?_
  refine Submodule.Quotient.induction_on _ z fun g => ?_
  simp [← Submodule.Quotient.mk_add, biderivBracket_add_left]

lemma quotBracket_add_right (B : Matrix (Fin r) (Fin r) (ZMod 2)) (x y z : QuotLie n) :
    quotBracket B x (y + z) = quotBracket B x y + quotBracket B x z := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  refine Submodule.Quotient.induction_on _ y fun g₁ => ?_
  refine Submodule.Quotient.induction_on _ z fun g₂ => ?_
  simp [← Submodule.Quotient.mk_add, biderivBracket_add_right]

lemma quotBracket_smul_left (B : Matrix (Fin r) (Fin r) (ZMod 2)) (c : ZMod 2) (x y : QuotLie n) :
    quotBracket B (c • x) y = c • quotBracket B x y := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  refine Submodule.Quotient.induction_on _ y fun g => ?_
  simp [← Submodule.Quotient.mk_smul, biderivBracket_smul_left]

lemma quotBracket_smul_right (B : Matrix (Fin r) (Fin r) (ZMod 2)) (c : ZMod 2) (x y : QuotLie n) :
    quotBracket B x (c • y) = c • quotBracket B x y := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  refine Submodule.Quotient.induction_on _ y fun g => ?_
  simp [← Submodule.Quotient.mk_smul, biderivBracket_smul_right]

lemma quotBracket_comm {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (x y : QuotLie n) : quotBracket B x y = quotBracket B y x := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  refine Submodule.Quotient.induction_on _ y fun g => ?_
  simp [biderivBracket_comm hB]

/-- **Theorem Block #1, Part (4) (Alternating Property on the Quotient)**:
$[\bar{u}, \bar{u}]_B = 0$ for every $\bar{u} \in \mathfrak{L}(\mathbf{n}; B)$. -/
theorem quotBracket_self {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (x : QuotLie n) : quotBracket B x x = 0 := by
  refine Submodule.Quotient.induction_on _ x fun u => ?_
  rw [quotBracket_mk, Submodule.Quotient.mk_eq_zero]
  exact biderivBracket_self_mem_const hB u

/-- **Theorem Block #1, Part (4) (Jacobi Identity on the Quotient)**:
$[[\bar{f}, \bar{g}]_B, \bar{h}]_B + [[\bar{g}, \bar{h}]_B, \bar{f}]_B + [[\bar{h}, \bar{f}]_B, \bar{g}]_B = 0$. -/
theorem quotBracket_jacobi {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (x y z : QuotLie n) :
    quotBracket B (quotBracket B x y) z +
    quotBracket B (quotBracket B y z) x +
    quotBracket B (quotBracket B z x) y = 0 := by
  refine Submodule.Quotient.induction_on _ x fun f => ?_
  refine Submodule.Quotient.induction_on _ y fun g => ?_
  refine Submodule.Quotient.induction_on _ z fun h => ?_
  simp only [quotBracket_mk, ← Submodule.Quotient.mk_add]
  rw [biderivBracket_jacobi hB, Submodule.Quotient.mk_zero]

/-- Type wrapper equipping $\mathfrak{L}(\mathbf{n}; B) = \mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$
with Mathlib's `LieRing` and `LieAlgebra (ZMod 2)` instances. -/
structure Stage19Lie {r : ℕ} (n : Fin r → ℕ)
    (B : Matrix (Fin r) (Fin r) (ZMod 2)) (hB : B.transpose = B) where
  toQuot : QuotLie n

namespace Stage19Lie

variable {B : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B}

@[ext] lemma ext {x y : Stage19Lie n B hB} (h : x.toQuot = y.toQuot) : x = y := by
  cases x; cases y; congr

instance : Zero (Stage19Lie n B hB) := ⟨⟨0⟩⟩
instance : Add (Stage19Lie n B hB) := ⟨fun x y => ⟨x.toQuot + y.toQuot⟩⟩
instance : Neg (Stage19Lie n B hB) := ⟨fun x => ⟨-x.toQuot⟩⟩
instance : Sub (Stage19Lie n B hB) := ⟨fun x y => ⟨x.toQuot - y.toQuot⟩⟩

instance : AddCommGroup (Stage19Lie n B hB) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

instance : Module (ZMod 2) (Stage19Lie n B hB) where
  smul c x := ⟨c • x.toQuot⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

instance : Bracket (Stage19Lie n B hB) (Stage19Lie n B hB) :=
  ⟨fun x y => ⟨quotBracket B x.toQuot y.toQuot⟩⟩

/-- Every symmetric $B \in M_r(\mathbb{F}_2)$ makes $\mathfrak{L}(\mathbf{n}; B)$ a `LieRing`. -/
instance : LieRing (Stage19Lie n B hB) where
  add_lie _ _ _ := ext (quotBracket_add_left B _ _ _)
  lie_add _ _ _ := ext (quotBracket_add_right B _ _ _)
  lie_self _ := ext (quotBracket_self hB _)
  leibniz_lie x y z := by
    apply ext
    change quotBracket B x.toQuot (quotBracket B y.toQuot z.toQuot) =
      quotBracket B (quotBracket B x.toQuot y.toQuot) z.toQuot +
      quotBracket B y.toQuot (quotBracket B x.toQuot z.toQuot)
    have hj := quotBracket_jacobi hB x.toQuot y.toQuot z.toQuot
    rw [quotBracket_comm hB x.toQuot (quotBracket B y.toQuot z.toQuot)]
    rw [quotBracket_comm hB y.toQuot (quotBracket B x.toQuot z.toQuot)]
    rw [quotBracket_comm hB x.toQuot z.toQuot]
    have hadd := congrArg (· + quotBracket B (quotBracket B y.toQuot z.toQuot) x.toQuot) hj
    simp only [zero_add] at hadd
    have hrearr :
        quotBracket B (quotBracket B x.toQuot y.toQuot) z.toQuot +
        quotBracket B (quotBracket B y.toQuot z.toQuot) x.toQuot +
        quotBracket B (quotBracket B z.toQuot x.toQuot) y.toQuot +
        quotBracket B (quotBracket B y.toQuot z.toQuot) x.toQuot =
        quotBracket B (quotBracket B x.toQuot y.toQuot) z.toQuot +
        quotBracket B (quotBracket B z.toQuot x.toQuot) y.toQuot +
        (quotBracket B (quotBracket B y.toQuot z.toQuot) x.toQuot +
         quotBracket B (quotBracket B y.toQuot z.toQuot) x.toQuot) := by abel
    rw [hrearr, quotLie_add_self, add_zero] at hadd
    exact hadd.symm

/-- Every symmetric $B \in M_r(\mathbb{F}_2)$ makes $\mathfrak{L}(\mathbf{n}; B)$ a `LieAlgebra (ZMod 2)`. -/
instance : LieAlgebra (ZMod 2) (Stage19Lie n B hB) where
  lie_smul t _ _ := ext (quotBracket_smul_right B t _ _)

end Stage19Lie

/-! ## Section 8: Exact Dimension $d = 2^m - 1$ of $\mathfrak{L}(\mathbf{n}; B)$ -/

/-- Canonical coordinate isomorphism $\mathfrak{L}(\mathbf{n}; B) \cong (\{\mathbf{a} \neq \mathbf{0}\} \to \mathbb{F}_2)$. -/
noncomputable def quotLieEquiv (n : Fin r → ℕ) :
    QuotLie n ≃ₗ[ZMod 2] ({a : MultiIdx n // a ≠ 0} → ZMod 2) :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (constSubmodule n)
      { toFun := fun f a => f.coeff a.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun f hf => by
        rw [LinearMap.mem_ker]
        ext a
        exact (mem_constSubmodule_iff_coeff f).mp hf a.val a.property))
    ⟨by
      intro x y hxy
      refine Submodule.Quotient.induction_on _ x (fun f h => ?_) hxy
      refine Submodule.Quotient.induction_on _ y (fun g h => ?_) h
      rw [Submodule.Quotient.eq, mem_constSubmodule_iff_coeff]
      intro a ha
      have hfg : f.coeff a = g.coeff a := congrFun h ⟨a, ha⟩
      simp [hfg],
     by
      intro v
      refine ⟨Submodule.Quotient.mk ⟨fun a => if ha : a = 0 then 0 else v ⟨a, ha⟩⟩, ?_⟩
      ext ⟨a, ha⟩
      change (if h : a = 0 then 0 else v ⟨a, h⟩) = v ⟨a, ha⟩
      rw [dif_neg ha]⟩

/-- Helper: `finrank (ZMod 2) (η → ZMod 2) = Fintype.card η` for any finite type `η`. -/
lemma finrank_fun_zmod2 (η : Type*) [Fintype η] [DecidableEq η] :
    Module.finrank (ZMod 2) (η → ZMod 2) = Fintype.card η := by
  set d := Fintype.card η
  have hle : (d : Cardinal) ≤ Module.rank (ZMod 2) (η → ZMod 2) := by
    rw [Module.le_rank_iff]
    let e := (Fintype.equivFin η).symm
    refine ⟨fun i j => if j = e i then 1 else 0, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hi := congrFun hg (e i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro k _ hki
      have hne : e i ≠ e k := fun h => hki (e.injective h).symm
      simp [hne]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have hlt : Module.rank (ZMod 2) (η → ZMod 2) < ((d + 1 : ℕ) : Cardinal) := by
    by_contra hge
    have hge' : ((d + 1 : ℕ) : Cardinal) ≤ Module.rank (ZMod 2) (η → ZMod 2) := not_lt.mp hge
    rw [Module.le_rank_iff] at hge'
    rcases hge' with ⟨w, hw⟩
    let φ : (Fin (d + 1) → ZMod 2) → (η → ZMod 2) := fun c => ∑ i : Fin (d + 1), c i • w i
    have hinj : Function.Injective φ := by
      intro c₁ c₂ hEq
      have hzero : ∑ i : Fin (d + 1), (c₁ i - c₂ i) • w i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib]
        exact sub_eq_zero.mpr hEq
      have hcoeff := (Fintype.linearIndependent_iff.mp hw) (fun i => c₁ i - c₂ i) hzero
      ext i
      exact sub_eq_zero.mp (hcoeff i)
    have hcard := Fintype.card_le_of_injective φ hinj
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    have hpow : 2 ^ Fintype.card η < 2 ^ (Fintype.card η + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    exact absurd hcard (not_le_of_gt hpow)
  have hlt_aleph : Module.rank (ZMod 2) (η → ZMod 2) < Cardinal.aleph0 :=
    lt_trans hlt (Cardinal.natCast_lt_aleph0)
  have hfin_ge : d ≤ Module.finrank (ZMod 2) (η → ZMod 2) := by
    change d ≤ Cardinal.toNat (Module.rank (ZMod 2) (η → ZMod 2))
    rw [← Cardinal.toNat_natCast d]
    exact (Cardinal.toNat_le_iff_le_of_lt_aleph0 Cardinal.natCast_lt_aleph0 hlt_aleph).mpr hle
  have hfin_lt : Module.finrank (ZMod 2) (η → ZMod 2) < d + 1 := by
    change Cardinal.toNat (Module.rank (ZMod 2) (η → ZMod 2)) < d + 1
    rw [← Cardinal.toNat_natCast (d + 1)]
    exact (Cardinal.toNat_lt_iff_lt_of_lt_aleph0 hlt_aleph Cardinal.natCast_lt_aleph0).mpr hlt
  omega

/-- The dimension of $\mathfrak{L}(\mathbf{n}; B)$ over $\mathbb{F}_2$ is exactly $2^m - 1$,
where $m = \sum_{s=0}^{r-1} n_s$. -/
theorem finrank_quotLie (n : Fin r → ℕ) :
    Module.finrank (ZMod 2) (QuotLie n) = 2 ^ (∑ s : Fin r, n s) - 1 := by
  rw [(quotLieEquiv n).finrank_eq, finrank_fun_zmod2]
  have hcard_all : Fintype.card (MultiIdx n) = 2 ^ (∑ s : Fin r, n s) := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [Finset.prod_pow_eq_pow_sum]
  have hcard_ne : Fintype.card {a : MultiIdx n // a ≠ 0} = Fintype.card (MultiIdx n) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hcard_ne, hcard_all]

end DPAlg

end Stage19

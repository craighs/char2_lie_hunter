import Lean4Stage19.DividedPowerF2

/-!
# Theorem 1.6: Exact MSB-Doubling Recurrences and Closed-Form `nnz_m` Laws

This file formalizes Theorem 1.6 (`thm:stage19_nnz_theorem`) of Stage 19
(`stage19_citf_mersenne_tower.tex`):

1. **Universal Affine Recurrence Closed-Form Lemma**:
   For `nnzRec a0 c` defined by `nnzRec a0 c 0 = a0` and `nnzRec a0 c (k + 1) = 3 * nnzRec a0 c k + c`,
   we prove `2 * nnzRec a0 c k + c = (2 * a0 + c) * 3 ^ k`, parity integrality
   `2 ∣ (2 * a0 + c) * 3 ^ k - c`, and exact division `nnzRec a0 c k = ((2 * a0 + c) * 3 ^ k - c) / 2`.
2. **All Four Stage-19C Infinite Family Laws**:
   - `ShallowOrth` ($a_0 = 249, c = 15$): `2 * nnzRec 249 15 k + 15 = 513 * 3 ^ k`
   - `Decoupled` ($a_0 = 192, c = 21$): `2 * nnzRec 192 21 k + 21 = 405 * 3 ^ k`
   - `Coupled` ($a_0 = 295, c = 85$): `2 * nnzRec 295 85 k + 85 = 675 * 3 ^ k`
   - `ChainDet1` ($a_0 = 1145, c = 275$): `2 * nnzRec 1145 275 k + 275 = 2565 * 3 ^ k`
3. **MSB Dyadic-Splitting Lemma on $\mathfrak{L}(n_0, \mathbf{n}'; B)$**:
   Formalizes `quotWt` and `nnz` directly on `DPAlg` and `biderivBracket`, proves the exact
   3-stratum decomposition into Strata $(0,0)$, $(0,1)$, and $(1,1)$ when incrementing
   $n_0 \mapsto n_0 + 1$, proves strict $n_0$-independence of the boundary constant $c(B; \mathbf{n}')$
   for all $n_0 \ge 1$ (hence all $n_0 \ge 2$), and derives
   $\operatorname{nnz}_{m+1} = 3\,\operatorname{nnz}_m + c(B; \mathbf{n}')$ and its closed form.
-/

namespace Stage19

/-! ## Section 1: Universal Affine Recurrence and the Four Stage-19C Family Laws -/

/-- The Stage-19C first-order affine recurrence $a_{k+1} = 3 a_k + c$ with $a_0$ given. -/
def nnzRec (a0 c : ℕ) : ℕ → ℕ
  | 0 => a0
  | k + 1 => 3 * nnzRec a0 c k + c

@[simp] lemma nnzRec_zero (a0 c : ℕ) : nnzRec a0 c 0 = a0 := rfl

@[simp] lemma nnzRec_succ (a0 c k : ℕ) : nnzRec a0 c (k + 1) = 3 * nnzRec a0 c k + c := rfl

/-- **Universal Affine Recurrence Closed-Form Lemma**:
$2\,\operatorname{nnzRec}(a_0, c, k) + c = (2 a_0 + c) \cdot 3^k$ for all $a_0, c, k \in \mathbb{N}$. -/
theorem nnzRec_closed_form (a0 c k : ℕ) :
    2 * nnzRec a0 c k + c = (2 * a0 + c) * 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [nnzRec_succ, pow_succ]
    calc 2 * (3 * nnzRec a0 c k + c) + c
        = 3 * (2 * nnzRec a0 c k + c) := by ring
      _ = 3 * ((2 * a0 + c) * 3 ^ k) := by rw [ih]
      _ = (2 * a0 + c) * (3 ^ k * 3) := by ring

/-- Parity / integrality lemma: $2 \mid ((2 a_0 + c) \cdot 3^k - c)$. -/
theorem two_dvd_nnzRec_numerator (a0 c k : ℕ) :
    2 ∣ (2 * a0 + c) * 3 ^ k - c := by
  refine ⟨nnzRec a0 c k, ?_⟩
  have h := nnzRec_closed_form a0 c k
  omega

/-- Exact division form: $\operatorname{nnzRec}(a_0, c, k) = ((2 a_0 + c) \cdot 3^k - c) / 2$. -/
theorem nnzRec_eq_div_two (a0 c k : ℕ) :
    nnzRec a0 c k = ((2 * a0 + c) * 3 ^ k - c) / 2 := by
  have h := nnzRec_closed_form a0 c k
  omega

/-- **Stage-19C Family Law 1 (`ShallowOrth`)**:
$a_0 = 249$ ($m = 5$), $c = 15$, yielding $2\,\operatorname{nnz}_m + 15 = 513 \cdot 3^{m-5}$. -/
theorem nnzRec_shallowOrth (k : ℕ) :
    2 * nnzRec 249 15 k + 15 = 513 * 3 ^ k := by
  simpa using nnzRec_closed_form 249 15 k

/-- Factored form for `ShallowOrth`: $2\,\operatorname{nnz}_m + 15 = 19 \cdot 3^{m-2}$ ($k = m - 5$). -/
theorem nnzRec_shallowOrth_factored (k : ℕ) :
    2 * nnzRec 249 15 k + 15 = 19 * 3 ^ (k + 3) := by
  rw [nnzRec_shallowOrth, pow_add]
  ring

/-- **Stage-19C Family Law 2 (`Decoupled`)**:
$a_0 = 192$ ($m = 5$), $c = 21$, yielding $2\,\operatorname{nnz}_m + 21 = 405 \cdot 3^{m-5}$. -/
theorem nnzRec_decoupled (k : ℕ) :
    2 * nnzRec 192 21 k + 21 = 405 * 3 ^ k := by
  simpa using nnzRec_closed_form 192 21 k

/-- Factored form for `Decoupled`: $2\,\operatorname{nnz}_m + 21 = 5 \cdot 3^{m-1}$ ($k = m - 5$). -/
theorem nnzRec_decoupled_factored (k : ℕ) :
    2 * nnzRec 192 21 k + 21 = 5 * 3 ^ (k + 4) := by
  rw [nnzRec_decoupled, pow_add]
  ring

/-- **Stage-19C Family Law 3 (`Coupled`)**:
$a_0 = 295$ ($m = 5$), $c = 85$, yielding $2\,\operatorname{nnz}_m + 85 = 675 \cdot 3^{m-5}$. -/
theorem nnzRec_coupled (k : ℕ) :
    2 * nnzRec 295 85 k + 85 = 675 * 3 ^ k := by
  simpa using nnzRec_closed_form 295 85 k

/-- Factored form for `Coupled`: $2\,\operatorname{nnz}_m + 85 = 25 \cdot 3^{m-2}$ ($k = m - 5$). -/
theorem nnzRec_coupled_factored (k : ℕ) :
    2 * nnzRec 295 85 k + 85 = 25 * 3 ^ (k + 3) := by
  rw [nnzRec_coupled, pow_add]
  ring

/-- **Stage-19C Family Law 4 (`ChainDet1`)**:
$a_0 = 1145$ ($m = 6$), $c = 275$, yielding $2\,\operatorname{nnz}_m + 275 = 2565 \cdot 3^{m-6}$. -/
theorem nnzRec_chainDet1 (k : ℕ) :
    2 * nnzRec 1145 275 k + 275 = 2565 * 3 ^ k := by
  simpa using nnzRec_closed_form 1145 275 k

/-- Factored form for `ChainDet1`: $2\,\operatorname{nnz}_m + 275 = 95 \cdot 3^{m-3}$ ($k = m - 6$). -/
theorem nnzRec_chainDet1_factored (k : ℕ) :
    2 * nnzRec 1145 275 k + 275 = 95 * 3 ^ (k + 3) := by
  rw [nnzRec_chainDet1, pow_add]
  ring

/-- Exact Table-1 verification at $m = 11$ ($d = 2047$) for all four Stage-19C families. -/
theorem stage19_table_m11_check :
    nnzRec 249 15 6 = 186981 ∧
    nnzRec 192 21 6 = 147612 ∧
    nnzRec 295 85 6 = 245995 ∧
    nnzRec 1145 275 5 = 311510 := by
  decide

/-! ## Section 2: Sparse Structure-Tensor Count `nnz` on $\mathfrak{L}(\mathbf{n}; B)$ -/

open DPAlg

/-- Non-constant Hamming weight $\operatorname{wt}_2(\bar{v})$ of $v \in \mathcal{O}_r(\mathbf{n})$
projected to $\mathfrak{L}(\mathbf{n}; B) = \mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$. -/
def quotWt {k : ℕ} {n : Fin k → ℕ} (v : DPAlg n) : ℕ :=
  (Finset.univ.filter fun c : MultiIdx n => c ≠ 0 ∧ v.coeff c ≠ 0).card

lemma quotWt_zero {k : ℕ} {n : Fin k → ℕ} : quotWt (0 : DPAlg n) = 0 := by
  simp [quotWt]

lemma quotWt_of_mem_const {k : ℕ} {n : Fin k → ℕ} {v : DPAlg n}
    (hv : v ∈ constSubmodule n) : quotWt v = 0 := by
  rw [quotWt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  exact hc.2 ((mem_constSubmodule_iff_coeff v).mp hv c hc.1)

/-- Exact sparse structure-tensor count over unordered pairs of non-constant basis vectors:
$\operatorname{nnz}(\mathfrak{L}(\mathbf{n}; B)) := \sum_{0 \le i < j < d} \operatorname{wt}_2([e_i, e_j]_B)$,
indexed by MSB packing $\iota(\mathbf{a}) < \iota(\mathbf{b})$. -/
def nnz {k : ℕ} (n : Fin k → ℕ) (B : Matrix (Fin k) (Fin k) (ZMod 2)) : ℕ :=
  ∑ a : MultiIdx n, ∑ b : MultiIdx n,
    if a ≠ 0 ∧ b ≠ 0 ∧ msbPack n a < msbPack n b then
      quotWt (biderivBracket B (basis a) (basis b))
    else 0

/-- Because $[\cdot, \cdot]_B$ is symmetric and alternating modulo $\mathbb{F}_2 \cdot 1$,
$2 \cdot \operatorname{nnz}(\mathfrak{L}(\mathbf{n}; B))$ equals the full ordered double sum
over all $a \neq 0$ and all $b$. -/
theorem two_mul_nnz_eq_sum_all_right {k : ℕ} (n : Fin k → ℕ)
    {B : Matrix (Fin k) (Fin k) (ZMod 2)} (hB : B.transpose = B) :
    2 * nnz n B =
      ∑ a : MultiIdx n, ∑ b : MultiIdx n,
        if a ≠ 0 then quotWt (biderivBracket B (basis a) (basis b)) else 0 := by
  let f : MultiIdx n → MultiIdx n → ℕ :=
    fun a b => quotWt (biderivBracket B (basis a) (basis b))
  have hf_comm : ∀ a b, f a b = f b a := fun a b => by
    simp only [f, biderivBracket_comm hB]
  have hf_self : ∀ a, f a a = 0 := fun a =>
    quotWt_of_mem_const (biderivBracket_self_mem_const hB (basis a))
  have hf_zero_right : ∀ a, f a 0 = 0 := fun a => by
    simp only [f]
    change quotWt (biderivBracket B (basis a) 1) = 0
    rw [biderivBracket_one_right, quotWt_zero]
  have hlt_eq_gt :
      (∑ a : MultiIdx n, ∑ b : MultiIdx n,
        if a ≠ 0 ∧ b ≠ 0 ∧ msbPack n b < msbPack n a then f a b else 0) = nnz n B := by
    unfold nnz
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    have hiff : (a ≠ 0 ∧ b ≠ 0 ∧ msbPack n b < msbPack n a) ↔
        (b ≠ 0 ∧ a ≠ 0 ∧ msbPack n b < msbPack n a) := by tauto
    by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ msbPack n b < msbPack n a
    · rw [if_pos h, if_pos (hiff.mp h), hf_comm]
    · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
  rw [two_mul]
  conv_lhs => arg 2; rw [← hlt_eq_gt]
  unfold nnz
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb
      simp only [ha, ne_eq, not_false_eq_true, not_true_eq_false, false_and, and_false,
        ite_false, add_zero, ite_true]
      exact (hf_zero_right a).symm
    · rw [if_pos ha]
      rcases lt_trichotomy (msbPack n a) (msbPack n b) with hlt | heq | hgt
      · have hnot : ¬ msbPack n b < msbPack n a := not_lt_of_gt hlt
        simp [ha, hb, hlt, hnot]
      · have hab : a = b := msbPack_injective n heq
        subst hab
        simp only [ha, ne_eq, not_false_eq_true, lt_self_iff_false, and_false, ite_false, add_zero]
        exact (hf_self a).symm
      · have hnot : ¬ msbPack n a < msbPack n b := not_lt_of_gt hgt
        simp only [ha, hb, ne_eq, not_false_eq_true, hnot, hgt, and_self, and_false,
          ite_false, ite_true, zero_add]
        rfl

/-! ## Section 3: MSB Dyadic Splitting ($n_0 \mapsto n_0 + 1$) -/

/-- Height tuple $(n_0, n_1, \dots, n_r)$ formed by prepending leading height $n_0$
to fixed tail heights $\mathbf{n}' = (n_1, \dots, n_r)$. -/
abbrev heights {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ) : Fin (r + 1) → ℕ :=
  Fin.cons n0 n'

@[simp] lemma heights_zero {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ) :
    heights n0 n' 0 = n0 := rfl

@[simp] lemma heights_succ {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ) (s : Fin r) :
    heights n0 n' s.succ = n' s := rfl

/-- Embed a level-$n_0$ multi-index into level $n_0 + 1$ with top MSB bit $0$. -/
def lift0 {r : ℕ} {n0 : ℕ} {n' : Fin r → ℕ}
    (a : MultiIdx (heights n0 n')) : MultiIdx (heights (n0 + 1) n') :=
  Fin.cases
    ⟨(a 0).val, lt_trans (a 0).isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n0))⟩
    (fun s => a s.succ)

/-- Embed a level-$n_0$ multi-index into level $n_0 + 1$ with top MSB bit $1$ (multiplying by $y = x_0^{(2^{n_0})}$). -/
def lift1 {r : ℕ} {n0 : ℕ} {n' : Fin r → ℕ}
    (a : MultiIdx (heights n0 n')) : MultiIdx (heights (n0 + 1) n') :=
  Fin.cases
    ⟨2 ^ n0 + (a 0).val, by
      have hlt : (a 0).val < 2 ^ n0 := (a 0).isLt
      change 2 ^ n0 + (a 0).val < 2 ^ (n0 + 1)
      have hpow : 2 ^ (n0 + 1) = 2 ^ n0 + 2 ^ n0 := by rw [pow_succ]; ring
      omega⟩
    (fun s => a s.succ)

@[simp] lemma lift0_zero_val {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    (lift0 a 0).val = (a 0).val := rfl

@[simp] lemma lift0_succ {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) (s : Fin r) :
    lift0 a s.succ = a s.succ := rfl

@[simp] lemma lift1_zero_val {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    (lift1 a 0).val = 2 ^ n0 + (a 0).val := rfl

@[simp] lemma lift1_succ {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) (s : Fin r) :
    lift1 a s.succ = a s.succ := rfl

lemma lift0_injective {r n0 : ℕ} {n' : Fin r → ℕ} :
    Function.Injective (@lift0 r n0 n') := by
  intro a b h
  ext s
  refine Fin.cases ?_ (fun t => ?_) s
  · exact congrArg (fun f => (f 0).val) h
  · exact congrArg (fun f => (f t.succ).val) h

lemma lift1_injective {r n0 : ℕ} {n' : Fin r → ℕ} :
    Function.Injective (@lift1 r n0 n') := by
  intro a b h
  ext s
  refine Fin.cases ?_ (fun t => ?_) s
  · have hv := congrArg (fun f => (f 0).val) h
    simp only [lift1_zero_val] at hv
    omega
  · exact congrArg (fun f => (f t.succ).val) h

lemma lift0_ne_lift1 {r n0 : ℕ} {n' : Fin r → ℕ} (a b : MultiIdx (heights n0 n')) :
    lift0 a ≠ lift1 b := by
  intro h
  have hv := congrArg (fun f => (f 0).val) h
  simp only [lift0_zero_val, lift1_zero_val] at hv
  have ha : (a 0).val < 2 ^ n0 := (a 0).isLt
  omega

lemma lift0_eq_zero_iff {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    lift0 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext s
    refine Fin.cases ?_ (fun t => ?_) s
    · exact congrArg (fun f => (f 0).val) h
    · exact congrArg (fun f => (f t.succ).val) h
  · intro h
    subst h
    ext s
    refine Fin.cases rfl (fun _ => rfl) s

lemma lift1_ne_zero {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    lift1 a ≠ 0 := by
  intro h
  have hv := congrArg (fun f => (f 0).val) h
  simp only [lift1_zero_val, MultiIdx.zero_apply] at hv
  have hpos : 0 < 2 ^ n0 := Nat.two_pow_pos n0
  omega

/-- Dyadic MSB equivalence `Bool × MultiIdx (heights n0 n') ≃ MultiIdx (heights (n0 + 1) n')`. -/
def dyadicEquiv {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ) :
    (Bool × MultiIdx (heights n0 n')) ≃ MultiIdx (heights (n0 + 1) n') where
  toFun p := if p.1 then lift1 p.2 else lift0 p.2
  invFun A :=
    (decide (2 ^ n0 ≤ (A 0).val),
      Fin.cases
        ⟨(A 0).val % 2 ^ n0, Nat.mod_lt _ (Nat.two_pow_pos n0)⟩
        (fun s => A s.succ))
  left_inv := fun ⟨α, a⟩ => by
    cases α with
    | false =>
      have hlt : (a 0).val < 2 ^ n0 := (a 0).isLt
      have hnot : ¬ (2 ^ n0 ≤ (a 0).val) := not_le_of_gt hlt
      refine Prod.ext (by simp [hnot]) ?_
      ext s
      refine Fin.cases ?_ (fun _ => rfl) s
      change (a 0).val % 2 ^ n0 = (a 0).val
      exact Nat.mod_eq_of_lt hlt
    | true =>
      have hlt : (a 0).val < 2 ^ n0 := (a 0).isLt
      have hge : 2 ^ n0 ≤ 2 ^ n0 + (a 0).val := Nat.le_add_right _ _
      refine Prod.ext (by simp [hge]) ?_
      ext s
      refine Fin.cases ?_ (fun _ => rfl) s
      change (2 ^ n0 + (a 0).val) % 2 ^ n0 = (a 0).val
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  right_inv A := by
    have hlt : (A 0).val < 2 ^ (n0 + 1) := (A 0).isLt
    have hpow : 2 ^ (n0 + 1) = 2 ^ n0 + 2 ^ n0 := by rw [pow_succ]; ring
    by_cases hge : 2 ^ n0 ≤ (A 0).val
    · simp only [decide_eq_true hge, ite_true]
      ext s
      refine Fin.cases ?_ (fun _ => rfl) s
      change 2 ^ n0 + (A 0).val % 2 ^ n0 = (A 0).val
      have hsub : (A 0).val = 2 ^ n0 + ((A 0).val - 2 ^ n0) := by omega
      have hlt' : (A 0).val - 2 ^ n0 < 2 ^ n0 := by omega
      have hmod : (A 0).val % 2 ^ n0 = (A 0).val - 2 ^ n0 := by
        conv_lhs => rw [hsub]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt']
      omega
    · simp only [decide_eq_false hge, Bool.false_eq_true, ite_false]
      ext s
      refine Fin.cases ?_ (fun _ => rfl) s
      change (A 0).val % 2 ^ n0 = (A 0).val
      exact Nat.mod_eq_of_lt (lt_of_not_ge hge)

lemma msbPack_lift0 {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    msbPack (heights (n0 + 1) n') (lift0 a) = msbPack (heights n0 n') a := rfl

lemma msbPack_lift1 {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    msbPack (heights (n0 + 1) n') (lift1 a) =
      2 ^ (n0 + ∑ s : Fin r, n' s) + msbPack (heights n0 n') a := by
  simp only [msbPack, heights_succ, lift1_zero_val, lift1_succ, pow_add, add_mul, add_assoc]

lemma msbPack_lt_two_pow_add {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    msbPack (heights n0 n') a < 2 ^ (n0 + ∑ s : Fin r, n' s) := by
  have h := msbPack_lt (heights n0 n') a
  simpa only [Fin.sum_univ_succ, heights_zero, heights_succ] using h

/-- Stratum $(0, 0)$ contribution to $\operatorname{nnz}_{m+1}$. -/
def stratum00 {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) : ℕ :=
  ∑ a : MultiIdx (heights n0 n'), ∑ b : MultiIdx (heights n0 n'),
    if a ≠ 0 ∧ b ≠ 0 ∧ msbPack (heights n0 n') a < msbPack (heights n0 n') b then
      quotWt (biderivBracket B (basis (lift0 a)) (basis (lift0 b)))
    else 0

/-- Stratum $(0, 1)$ contribution to $\operatorname{nnz}_{m+1}$. -/
def stratum01 {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) : ℕ :=
  ∑ a : MultiIdx (heights n0 n'), ∑ b : MultiIdx (heights n0 n'),
    if a ≠ 0 then
      quotWt (biderivBracket B (basis (lift0 a)) (basis (lift1 b)))
    else 0

/-- Stratum $(1, 1)$ contribution to $\operatorname{nnz}_{m+1}$. -/
def stratum11 {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) : ℕ :=
  ∑ a : MultiIdx (heights n0 n'), ∑ b : MultiIdx (heights n0 n'),
    if msbPack (heights n0 n') a < msbPack (heights n0 n') b then
      quotWt (biderivBracket B (basis (lift1 a)) (basis (lift1 b)))
    else 0

/-- **MSB Dyadic Stratum Partition**:
Incrementing $n_0 \mapsto n_0 + 1$ partitions unordered pairs cleanly into
Strata $(0,0)$, $(0,1)$, and $(1,1)$. -/
theorem nnz_succ_stratum_split {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) :
    nnz (heights (n0 + 1) n') B =
      stratum00 n0 n' B + stratum01 n0 n' B + stratum11 n0 n' B := by
  unfold nnz stratum00 stratum01 stratum11
  let e := dyadicEquiv n0 n'
  rw [← Equiv.sum_comp e]
  conv_lhs =>
    arg 2; ext p
    rw [← Equiv.sum_comp e]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, dyadicEquiv, Equiv.coe_fn_mk,
    ite_true, Bool.false_eq_true, ite_false]
  have h10 : ∀ a b : MultiIdx (heights n0 n'),
      ¬ (lift1 a ≠ 0 ∧ lift0 b ≠ 0 ∧
        msbPack (heights (n0 + 1) n') (lift1 a) < msbPack (heights (n0 + 1) n') (lift0 b)) := by
    intro a b h
    have hlt := h.2.2
    rw [msbPack_lift1, msbPack_lift0] at hlt
    have hb := msbPack_lt_two_pow_add b
    omega
  have h01 : ∀ a b : MultiIdx (heights n0 n'),
      (lift0 a ≠ 0 ∧ lift1 b ≠ 0 ∧
        msbPack (heights (n0 + 1) n') (lift0 a) < msbPack (heights (n0 + 1) n') (lift1 b)) ↔
      a ≠ 0 := by
    intro a b
    rw [ne_eq, lift0_eq_zero_iff, msbPack_lift0, msbPack_lift1]
    have ha := msbPack_lt_two_pow_add a
    refine ⟨fun h => h.1, fun ha' => ⟨ha', lift1_ne_zero b, by omega⟩⟩
  have h00 : ∀ a b : MultiIdx (heights n0 n'),
      (lift0 a ≠ 0 ∧ lift0 b ≠ 0 ∧
        msbPack (heights (n0 + 1) n') (lift0 a) < msbPack (heights (n0 + 1) n') (lift0 b)) ↔
      (a ≠ 0 ∧ b ≠ 0 ∧ msbPack (heights n0 n') a < msbPack (heights n0 n') b) := by
    intro a b
    simp [lift0_eq_zero_iff, msbPack_lift0]
  have h11 : ∀ a b : MultiIdx (heights n0 n'),
      (lift1 a ≠ 0 ∧ lift1 b ≠ 0 ∧
        msbPack (heights (n0 + 1) n') (lift1 a) < msbPack (heights (n0 + 1) n') (lift1 b)) ↔
      msbPack (heights n0 n') a < msbPack (heights n0 n') b := by
    intro a b
    simp [lift1_ne_zero, msbPack_lift1]
  simp_rw [Finset.sum_add_distrib]
  have hzero :
      (∑ a : MultiIdx (heights n0 n'), ∑ b : MultiIdx (heights n0 n'),
        if lift1 a ≠ 0 ∧ lift0 b ≠ 0 ∧
            msbPack (heights (n0 + 1) n') (lift1 a) < msbPack (heights (n0 + 1) n') (lift0 b)
        then quotWt (biderivBracket B (basis (lift1 a)) (basis (lift0 b))) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro a _
    apply Finset.sum_eq_zero; intro b _
    rw [if_neg (h10 a b)]
  rw [hzero, add_zero]
  simp_rw [h00, h01, h11]
  omega

/-! ## Section 4: Algebraic Splitting Embeddings `embed0` and `embed1` -/

/-- Embed `DPAlg (heights n0 n')` into the top-bit-$0$ half of `DPAlg (heights (n0 + 1) n')`. -/
def embed0 {r n0 : ℕ} {n' : Fin r → ℕ} (f : DPAlg (heights n0 n')) :
    DPAlg (heights (n0 + 1) n') :=
  ⟨fun A =>
    match (dyadicEquiv n0 n').symm A with
    | (false, a) => f.coeff a
    | (true, _) => 0⟩

/-- Embed `DPAlg (heights n0 n')` into the top-bit-$1$ half ($y \cdot f$) of `DPAlg (heights (n0 + 1) n')`. -/
def embed1 {r n0 : ℕ} {n' : Fin r → ℕ} (f : DPAlg (heights n0 n')) :
    DPAlg (heights (n0 + 1) n') :=
  ⟨fun A =>
    match (dyadicEquiv n0 n').symm A with
    | (false, _) => 0
    | (true, a) => f.coeff a⟩

@[simp] lemma embed0_coeff_lift0 {r n0 : ℕ} {n' : Fin r → ℕ} (f : DPAlg (heights n0 n'))
    (a : MultiIdx (heights n0 n')) : (embed0 f).coeff (lift0 a) = f.coeff a := by
  have h : (dyadicEquiv n0 n').symm (lift0 a) = (false, a) :=
    (dyadicEquiv n0 n').symm_apply_apply (false, a)
  simp [embed0, h]

@[simp] lemma embed0_coeff_lift1 {r n0 : ℕ} {n' : Fin r → ℕ} (f : DPAlg (heights n0 n'))
    (a : MultiIdx (heights n0 n')) : (embed0 f).coeff (lift1 a) = 0 := by
  have h : (dyadicEquiv n0 n').symm (lift1 a) = (true, a) :=
    (dyadicEquiv n0 n').symm_apply_apply (true, a)
  simp [embed0, h]

@[simp] lemma embed1_coeff_lift0 {r n0 : ℕ} {n' : Fin r → ℕ} (f : DPAlg (heights n0 n'))
    (a : MultiIdx (heights n0 n')) : (embed1 f).coeff (lift0 a) = 0 := by
  have h : (dyadicEquiv n0 n').symm (lift0 a) = (false, a) :=
    (dyadicEquiv n0 n').symm_apply_apply (false, a)
  simp [embed1, h]

@[simp] lemma embed1_coeff_lift1 {r n0 : ℕ} {n' : Fin r → ℕ} (f : DPAlg (heights n0 n'))
    (a : MultiIdx (heights n0 n')) : (embed1 f).coeff (lift1 a) = f.coeff a := by
  have h : (dyadicEquiv n0 n').symm (lift1 a) = (true, a) :=
    (dyadicEquiv n0 n').symm_apply_apply (true, a)
  simp [embed1, h]

lemma dpAlg_ext_dyadic {r n0 : ℕ} {n' : Fin r → ℕ} {f g : DPAlg (heights (n0 + 1) n')}
    (h0 : ∀ a, f.coeff (lift0 a) = g.coeff (lift0 a))
    (h1 : ∀ a, f.coeff (lift1 a) = g.coeff (lift1 a)) : f = g := by
  ext A
  have hA : A = dyadicEquiv n0 n' ((dyadicEquiv n0 n').symm A) :=
    ((dyadicEquiv n0 n').apply_symm_apply A).symm
  rw [hA]
  cases hp : (dyadicEquiv n0 n').symm A with
  | mk α a =>
    cases α
    · exact h0 a
    · exact h1 a

lemma embed0_zero {r n0 : ℕ} {n' : Fin r → ℕ} : embed0 (0 : DPAlg (heights n0 n')) = 0 :=
  dpAlg_ext_dyadic (fun _ => by simp) (fun _ => by simp)

lemma embed1_zero {r n0 : ℕ} {n' : Fin r → ℕ} : embed1 (0 : DPAlg (heights n0 n')) = 0 :=
  dpAlg_ext_dyadic (fun _ => by simp) (fun _ => by simp)

lemma embed0_add {r n0 : ℕ} {n' : Fin r → ℕ} (f g : DPAlg (heights n0 n')) :
    embed0 (f + g) = embed0 f + embed0 g :=
  dpAlg_ext_dyadic (fun _ => by simp) (fun _ => by simp)

lemma embed1_add {r n0 : ℕ} {n' : Fin r → ℕ} (f g : DPAlg (heights n0 n')) :
    embed1 (f + g) = embed1 f + embed1 g :=
  dpAlg_ext_dyadic (fun _ => by simp) (fun _ => by simp)

lemma embed0_smul {r n0 : ℕ} {n' : Fin r → ℕ} (c : ZMod 2) (f : DPAlg (heights n0 n')) :
    embed0 (c • f) = c • embed0 f :=
  dpAlg_ext_dyadic (fun _ => by simp) (fun _ => by simp)

lemma embed1_smul {r n0 : ℕ} {n' : Fin r → ℕ} (c : ZMod 2) (f : DPAlg (heights n0 n')) :
    embed1 (c • f) = c • embed1 f :=
  dpAlg_ext_dyadic (fun _ => by simp) (fun _ => by simp)

lemma embed0_sum {r n0 : ℕ} {n' : Fin r → ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → DPAlg (heights n0 n')) :
    embed0 (∑ i ∈ S, f i) = ∑ i ∈ S, embed0 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [embed0_zero]
  | insert a S ha ih => simp [Finset.sum_insert ha, embed0_add, ih]

lemma embed1_sum {r n0 : ℕ} {n' : Fin r → ℕ} {ι : Type*} (S : Finset ι)
    (f : ι → DPAlg (heights n0 n')) :
    embed1 (∑ i ∈ S, f i) = ∑ i ∈ S, embed1 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [embed1_zero]
  | insert a S ha ih => simp [Finset.sum_insert ha, embed1_add, ih]

lemma embed0_basis {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    embed0 (basis a) = basis (lift0 a) :=
  dpAlg_ext_dyadic
    (fun c => by simp [lift0_injective.eq_iff])
    (fun c => by simp [(lift0_ne_lift1 a c).symm])

lemma embed1_basis {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    embed1 (basis a) = basis (lift1 a) :=
  dpAlg_ext_dyadic
    (fun c => by simp [lift0_ne_lift1 c a])
    (fun c => by simp [lift1_injective.eq_iff])

lemma nat_and_two_pow_add_self_ne_zero {n0 x y : ℕ} (hx : x < 2 ^ n0) (hy : y < 2 ^ n0) :
    (2 ^ n0 + x) &&& (2 ^ n0 + y) ≠ 0 := by
  have h := nat_and_mul_two_pow_add n0 1 1 x y hx hy
  simp only [one_mul, Nat.and_self] at h
  rw [h]
  have hpos : 0 < 2 ^ n0 := Nat.two_pow_pos n0
  omega

lemma nat_and_two_pow_add_right {n0 x y : ℕ} (hx : x < 2 ^ n0) (hy : y < 2 ^ n0) :
    x &&& (2 ^ n0 + y) = x &&& y := by
  have h := nat_and_mul_two_pow_add n0 0 1 x y hx hy
  simpa using h

lemma nat_or_two_pow_add_right {n0 x y : ℕ} (hx : x < 2 ^ n0) (hy : y < 2 ^ n0) :
    x ||| (2 ^ n0 + y) = 2 ^ n0 + (x ||| y) := by
  have h := nat_or_mul_two_pow_add n0 0 1 x y hx hy
  simpa using h

lemma disjointIdx_lift0_lift0 {r n0 : ℕ} {n' : Fin r → ℕ} (a b : MultiIdx (heights n0 n')) :
    DisjointIdx (lift0 a) (lift0 b) ↔ DisjointIdx a b := by
  constructor
  · intro h s; refine Fin.cases (h 0) (fun t => h t.succ) s
  · intro h s; refine Fin.cases (h 0) (fun t => h t.succ) s

lemma disjointIdx_lift0_lift1 {r n0 : ℕ} {n' : Fin r → ℕ} (a b : MultiIdx (heights n0 n')) :
    DisjointIdx (lift0 a) (lift1 b) ↔ DisjointIdx a b := by
  have ha : (a 0).val < 2 ^ n0 := (a 0).isLt
  have hb : (b 0).val < 2 ^ n0 := (b 0).isLt
  constructor
  · intro h s
    refine Fin.cases ?_ (fun t => h t.succ) s
    have h0 := h 0
    simp only [lift0_zero_val, lift1_zero_val] at h0
    rwa [nat_and_two_pow_add_right ha hb] at h0
  · intro h s
    refine Fin.cases ?_ (fun t => h t.succ) s
    simp only [lift0_zero_val, lift1_zero_val]
    rw [nat_and_two_pow_add_right ha hb]
    exact h 0

lemma not_disjointIdx_lift1_lift1 {r n0 : ℕ} {n' : Fin r → ℕ} (a b : MultiIdx (heights n0 n')) :
    ¬ DisjointIdx (lift1 a) (lift1 b) := by
  intro h
  have h0 := h 0
  simp only [lift1_zero_val] at h0
  exact nat_and_two_pow_add_self_ne_zero (a 0).isLt (b 0).isLt h0

lemma orIdx_lift0_lift0 {r n0 : ℕ} {n' : Fin r → ℕ} (a b : MultiIdx (heights n0 n')) :
    orIdx (lift0 a) (lift0 b) = lift0 (orIdx a b) := by
  ext s; refine Fin.cases rfl (fun _ => rfl) s

lemma orIdx_lift0_lift1 {r n0 : ℕ} {n' : Fin r → ℕ} (a b : MultiIdx (heights n0 n')) :
    orIdx (lift0 a) (lift1 b) = lift1 (orIdx a b) := by
  ext s
  refine Fin.cases ?_ (fun _ => rfl) s
  simp only [orIdx_val, lift0_zero_val, lift1_zero_val]
  exact nat_or_two_pow_add_right (a 0).isLt (b 0).isLt

lemma embed0_mul_embed0 {r n0 : ℕ} {n' : Fin r → ℕ} (f g : DPAlg (heights n0 n')) :
    embed0 f * embed0 g = embed0 (f * g) := by
  conv_lhs => rw [eq_sum_basis f, eq_sum_basis g]
  conv_rhs => rw [eq_sum_basis f, eq_sum_basis g]
  simp only [embed0_sum, embed0_smul, embed0_basis, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc', mul_smul_comm']
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [basis_mul, basis_mul]
  by_cases hd : DisjointIdx a b
  · rw [if_pos ((disjointIdx_lift0_lift0 a b).mpr hd), if_pos hd, orIdx_lift0_lift0, embed0_basis]
  · rw [if_neg (fun h => hd ((disjointIdx_lift0_lift0 a b).mp h)), if_neg hd, embed0_zero]

lemma embed0_mul_embed1 {r n0 : ℕ} {n' : Fin r → ℕ} (f g : DPAlg (heights n0 n')) :
    embed0 f * embed1 g = embed1 (f * g) := by
  conv_lhs => rw [eq_sum_basis f, eq_sum_basis g]
  conv_rhs => rw [eq_sum_basis f, eq_sum_basis g]
  simp only [embed0_sum, embed0_smul, embed0_basis, embed1_sum, embed1_smul, embed1_basis,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc', mul_smul_comm']
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [basis_mul, basis_mul]
  by_cases hd : DisjointIdx a b
  · rw [if_pos ((disjointIdx_lift0_lift1 a b).mpr hd), if_pos hd, orIdx_lift0_lift1, embed1_basis]
  · rw [if_neg (fun h => hd ((disjointIdx_lift0_lift1 a b).mp h)), if_neg hd, embed1_zero]

lemma embed1_mul_embed0 {r n0 : ℕ} {n' : Fin r → ℕ} (f g : DPAlg (heights n0 n')) :
    embed1 f * embed0 g = embed1 (f * g) := by
  rw [mul_comm, embed0_mul_embed1, mul_comm]

lemma embed1_mul_embed1 {r n0 : ℕ} {n' : Fin r → ℕ} (f g : DPAlg (heights n0 n')) :
    embed1 f * embed1 g = 0 := by
  rw [eq_sum_basis f, eq_sum_basis g]
  simp only [embed1_sum, embed1_smul, embed1_basis, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc', mul_smul_comm']
  apply Finset.sum_eq_zero; intro b _
  apply Finset.sum_eq_zero; intro a _
  rw [basis_mul, if_neg (not_disjointIdx_lift1_lift1 a b), smul_zero, smul_zero]

/-- Disjoint-support weight formula for `embed0 f + embed1 g`:
$\operatorname{wt}_2^{\text{quot}}(\mathrm{embed}_0 f + \mathrm{embed}_1 g)
  = \operatorname{wt}_2^{\text{quot}}(f) + \operatorname{wt}_2^{\text{quot}}(g) + \mathbf{1}_{g_{\mathbf{0}} \neq 0}$. -/
theorem quotWt_embed0_add_embed1 {r n0 : ℕ} {n' : Fin r → ℕ}
    (f g : DPAlg (heights n0 n')) :
    quotWt (embed0 f + embed1 g) =
      quotWt f + quotWt g + (if g.coeff 0 ≠ 0 then 1 else 0) := by
  unfold quotWt
  let S := Finset.univ.filter fun A : MultiIdx (heights (n0 + 1) n') =>
    A ≠ 0 ∧ (embed0 f + embed1 g).coeff A ≠ 0
  let S0 := Finset.univ.filter fun a : MultiIdx (heights n0 n') => a ≠ 0 ∧ f.coeff a ≠ 0
  let S1 := Finset.univ.filter fun a : MultiIdx (heights n0 n') => g.coeff a ≠ 0
  have hS_eq : S.card = S0.card + S1.card := by
    have himg : S = S0.map ⟨lift0, lift0_injective⟩ ∪ S1.map ⟨lift1, lift1_injective⟩ := by
      ext A
      have hA : A = dyadicEquiv n0 n' ((dyadicEquiv n0 n').symm A) :=
        ((dyadicEquiv n0 n').apply_symm_apply A).symm
      rw [hA]
      cases hp : (dyadicEquiv n0 n').symm A with
      | mk α a =>
        cases α with
        | false =>
          simp only [dyadicEquiv, Equiv.coe_fn_mk, Bool.false_eq_true, ite_false,
            S, S0, S1, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk, add_coeff, embed0_coeff_lift0,
            embed1_coeff_lift0, add_zero, ne_eq, lift0_eq_zero_iff]
          constructor
          · intro h; exact Or.inl ⟨a, h, rfl⟩
          · rintro (⟨b, hb, hba⟩ | ⟨b, _, hba⟩)
            · rw [← lift0_injective hba]; exact hb
            · exact absurd hba.symm (lift0_ne_lift1 a b)
        | true =>
          simp only [dyadicEquiv, Equiv.coe_fn_mk, ite_true,
            S, S0, S1, Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk, add_coeff, embed0_coeff_lift1,
            embed1_coeff_lift1, zero_add]
          constructor
          · intro h; exact Or.inr ⟨a, h.2, rfl⟩
          · rintro (⟨b, _, hba⟩ | ⟨b, hb, hba⟩)
            · exact absurd hba (lift0_ne_lift1 b a)
            · rw [← lift1_injective hba]; exact ⟨lift1_ne_zero b, hb⟩
    have hdisj : Disjoint (S0.map ⟨lift0, lift0_injective⟩) (S1.map ⟨lift1, lift1_injective⟩) := by
      rw [Finset.disjoint_left]
      intro A h0 h1
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at h0 h1
      rcases h0 with ⟨a, _, rfl⟩
      rcases h1 with ⟨b, _, hb⟩
      exact lift0_ne_lift1 a b hb.symm
    rw [himg, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hS1_split : S1.card =
      (Finset.univ.filter fun a : MultiIdx (heights n0 n') => a ≠ 0 ∧ g.coeff a ≠ 0).card +
      (if g.coeff 0 ≠ 0 then 1 else 0) := by
    let S1_ne := Finset.univ.filter fun a : MultiIdx (heights n0 n') => a ≠ 0 ∧ g.coeff a ≠ 0
    by_cases hg0 : g.coeff 0 ≠ 0
    · rw [if_pos hg0]
      have hins : S1 = insert (0 : MultiIdx (heights n0 n')) S1_ne := by
        ext a
        simp only [S1, S1_ne, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases ha : a = 0
        · subst ha; simp [hg0]
        · simp [ha]
      have hnotmem : (0 : MultiIdx (heights n0 n')) ∉ S1_ne := by
        simp [S1_ne]
      rw [hins, Finset.card_insert_of_notMem hnotmem]
    · rw [if_neg hg0, add_zero]
      congr 1
      ext a
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ha : a = 0
      · subst ha; simp [hg0]
      · simp [ha]
  rw [hS_eq, hS1_split, add_assoc]

lemma quotWt_embed0 {r n0 : ℕ} {n' : Fin r → ℕ} (f : DPAlg (heights n0 n')) :
    quotWt (embed0 f) = quotWt f := by
  have h := quotWt_embed0_add_embed1 f 0
  simp only [embed1_zero, add_zero, quotWt_zero, zero_coeff, ne_eq, not_true_eq_false,
    ite_false] at h
  exact h

lemma quotWt_embed1 {r n0 : ℕ} {n' : Fin r → ℕ} (g : DPAlg (heights n0 n')) :
    quotWt (embed1 g) = quotWt g + (if g.coeff 0 ≠ 0 then 1 else 0) := by
  have h := quotWt_embed0_add_embed1 0 g
  simp only [embed0_zero, zero_add, quotWt_zero] at h
  exact h

/-! ## Section 5: Action of $D_s$ on `lift0` and `lift1` (Borrowing Rule) -/

/-- Replace the leading $x_0$-coordinate of `a` by $2^{n_0} - 1$ (all $n_0$ bits equal to $1$). -/
def topZero {r : ℕ} (n0 : ℕ) {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    MultiIdx (heights n0 n') :=
  Fin.cases ⟨2 ^ n0 - 1, Nat.sub_lt (Nat.two_pow_pos n0) Nat.one_pos⟩ (fun s => a s.succ)

@[simp] lemma topZero_zero_val {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) :
    (topZero n0 a 0).val = 2 ^ n0 - 1 := rfl

@[simp] lemma topZero_succ {r n0 : ℕ} {n' : Fin r → ℕ} (a : MultiIdx (heights n0 n')) (s : Fin r) :
    topZero n0 a s.succ = a s.succ := rfl

/-- $D_s$ commutes with `embed0` on basis elements for all $s$. -/
lemma partialDeriv_basis_lift0 {r n0 : ℕ} {n' : Fin r → ℕ} (s : Fin (r + 1))
    (a : MultiIdx (heights n0 n')) :
    partialDeriv s (basis (lift0 a)) = embed0 (partialDeriv s (basis a)) := by
  rw [partialDeriv_basis, partialDeriv_basis]
  refine Fin.cases ?_ (fun t => ?_) s
  · by_cases ha : 0 < (a 0).val
    · have ha' : 0 < (lift0 a 0).val := ha
      rw [if_pos ha', if_pos ha, embed0_basis]
      congr 1
      ext u
      refine Fin.cases ?_ (fun v => ?_) u
      · rw [Function.update_self]; dsimp only; rw [lift0_zero_val, lift0_zero_val, Function.update_self]
      · rw [Function.update_of_ne (Fin.succ_ne_zero v), lift0_succ, lift0_succ,
          Function.update_of_ne (Fin.succ_ne_zero v)]
    · have ha' : ¬ 0 < (lift0 a 0).val := ha
      rw [if_neg ha', if_neg ha, embed0_zero]
  · by_cases ha : 0 < (a t.succ).val
    · have ha' : 0 < (lift0 a t.succ).val := ha
      rw [if_pos ha', if_pos ha, embed0_basis]
      congr 1
      ext u
      refine Fin.cases ?_ (fun v => ?_) u
      · rw [Function.update_of_ne (Fin.succ_ne_zero t).symm, lift0_zero_val, lift0_zero_val,
          Function.update_of_ne (Fin.succ_ne_zero t).symm]
      · by_cases hvt : v = t
        · subst hvt
          rw [Function.update_self]; dsimp only; rw [lift0_succ, lift0_succ, Function.update_self]
        · have hne : v.succ ≠ t.succ := fun h => hvt (Fin.succ_injective _ h)
          rw [Function.update_of_ne hne, lift0_succ, lift0_succ, Function.update_of_ne hne]
    · have ha' : ¬ 0 < (lift0 a t.succ).val := ha
      rw [if_neg ha', if_neg ha, embed0_zero]

/-- $D_s$ on `lift1 a` for tail coordinates $s = t + 1$: preserves the top bit $y$. -/
lemma partialDeriv_succ_basis_lift1 {r n0 : ℕ} {n' : Fin r → ℕ} (t : Fin r)
    (a : MultiIdx (heights n0 n')) :
    partialDeriv t.succ (basis (lift1 a)) = embed1 (partialDeriv t.succ (basis a)) := by
  rw [partialDeriv_basis, partialDeriv_basis]
  by_cases ha : 0 < (a t.succ).val
  · have ha' : 0 < (lift1 a t.succ).val := ha
    rw [if_pos ha', if_pos ha, embed1_basis]
    congr 1
    ext u
    refine Fin.cases ?_ (fun v => ?_) u
    · rw [Function.update_of_ne (Fin.succ_ne_zero t).symm, lift1_zero_val, lift1_zero_val,
        Function.update_of_ne (Fin.succ_ne_zero t).symm]
    · by_cases hvt : v = t
      · subst hvt
        rw [Function.update_self]; dsimp only; rw [lift1_succ, lift1_succ, Function.update_self]
      · have hne : v.succ ≠ t.succ := fun h => hvt (Fin.succ_injective _ h)
        rw [Function.update_of_ne hne, lift1_succ, lift1_succ, Function.update_of_ne hne]
  · have ha' : ¬ 0 < (lift1 a t.succ).val := ha
    rw [if_neg ha', if_neg ha, embed1_zero]

/-- **Borrowing Rule for $D_0$ on $y \cdot x^{(\tilde{a})}$** (eq. `eq:stage19_D_on_y`):
- if $\tilde{a}_0 \ge 1$, $D_0(y \cdot x^{(\tilde{a})}) = y \cdot D_0(x^{(\tilde{a})})$;
- if $\tilde{a}_0 = 0$, $D_0(y \cdot x^{(\tilde{a})}) = x_0^{(2^{n_0}-1)} x^{(\mathbf{0}, \tilde{\mathbf{a}}')}$ (top bit drops to $0$). -/
theorem partialDeriv_zero_basis_lift1 {r n0 : ℕ} {n' : Fin r → ℕ}
    (a : MultiIdx (heights n0 n')) :
    partialDeriv 0 (basis (lift1 a)) =
      if (a 0).val = 0 then embed0 (basis (topZero n0 a))
      else embed1 (partialDeriv 0 (basis a)) := by
  rw [partialDeriv_basis, partialDeriv_basis]
  have hpos : 0 < (lift1 a 0).val := by
    simp only [lift1_zero_val]
    have := Nat.two_pow_pos n0
    omega
  rw [if_pos hpos]
  by_cases ha0 : (a 0).val = 0
  · rw [if_pos ha0, embed0_basis]
    congr 1
    ext u
    refine Fin.cases ?_ (fun v => ?_) u
    · rw [Function.update_self]; dsimp only; rw [lift1_zero_val, lift0_zero_val, topZero_zero_val, ha0, add_zero]
    · rw [Function.update_of_ne (Fin.succ_ne_zero v), lift1_succ, lift0_succ, topZero_succ]
  · have ha_pos : 0 < (a 0).val := Nat.pos_of_ne_zero ha0
    rw [if_neg ha0, if_pos ha_pos, embed1_basis]
    congr 1
    ext u
    refine Fin.cases ?_ (fun v => ?_) u
    · rw [Function.update_self]; dsimp only
      rw [lift1_zero_val, lift1_zero_val, Function.update_self]; dsimp only
      exact Nat.add_sub_assoc ha_pos (2 ^ n0)
    · rw [Function.update_of_ne (Fin.succ_ne_zero v), lift1_succ, lift1_succ,
        Function.update_of_ne (Fin.succ_ne_zero v)]

/-! ## Section 6: Exact Evaluation of Strata $(0, 0)$, $(0, 1)$, and $(1, 1)$ -/

/-- **Stratum $(0, 0)$ Identity**: $\mathrm{stratum00}(n_0, \mathbf{n}', B) = \operatorname{nnz}(n_0, \mathbf{n}', B)$. -/
theorem stratum00_eq_nnz {r n0 : ℕ} (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) :
    stratum00 n0 n' B = nnz (heights n0 n') B := by
  unfold stratum00 nnz
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a ≠ 0 ∧ b ≠ 0 ∧ msbPack (heights n0 n') a < msbPack (heights n0 n') b
  · rw [if_pos h, if_pos h]
    have hbr : biderivBracket B (basis (lift0 a)) (basis (lift0 b)) =
        embed0 (biderivBracket B (basis a) (basis b)) := by
      unfold biderivBracket
      simp only [partialDeriv_basis_lift0, embed0_mul_embed0, embed0_smul, embed0_sum]
    rw [hbr, quotWt_embed0]
  · rw [if_neg h, if_neg h]

/-- The borrowing term in the top-bit-$0$ half of $[x^{(\tilde{a})}, y x^{(\tilde{b})}]_B$. -/
def borrowElem {r n0 : ℕ} {n' : Fin r → ℕ}
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2))
    (a b : MultiIdx (heights n0 n')) : DPAlg (heights n0 n') :=
  if (b 0).val = 0 then
    ∑ i : Fin (r + 1), B i 0 • (partialDeriv i (basis a) * basis (topZero n0 b))
  else 0

/-- Exact bracket splitting in Stratum $(0, 1)$:
$[x^{(\tilde{a})}, y x^{(\tilde{b})}]_B = \mathrm{embed}_0(\mathrm{borrow}(\tilde{a}, \tilde{b}))
  + \mathrm{embed}_1([\tilde{a}, \tilde{b}]_B)$. -/
theorem biderivBracket_lift0_lift1 {r n0 : ℕ} {n' : Fin r → ℕ}
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2))
    (a b : MultiIdx (heights n0 n')) :
    biderivBracket B (basis (lift0 a)) (basis (lift1 b)) =
      embed0 (borrowElem B a b) + embed1 (biderivBracket B (basis a) (basis b)) := by
  unfold biderivBracket borrowElem
  simp only [partialDeriv_basis_lift0]
  conv_lhs =>
    arg 2; ext i
    rw [Fin.sum_univ_succ]
  simp only [partialDeriv_zero_basis_lift1, partialDeriv_succ_basis_lift1, embed0_mul_embed1]
  conv_rhs =>
    arg 2
    rw [embed1_sum]
    arg 2; ext i
    rw [Fin.sum_univ_succ, embed1_add, embed1_sum]
  by_cases hb0 : (b 0).val = 0
  · rw [if_pos hb0, if_pos hb0, embed0_sum]
    have hD0b : partialDeriv 0 (basis b) = 0 := by
      rw [partialDeriv_basis]; simp [hb0]
    simp only [hD0b, mul_zero, smul_zero, embed1_zero, zero_add]
    simp only [embed0_mul_embed0, embed0_smul, embed1_smul, Finset.sum_add_distrib]
  · rw [if_neg hb0, if_neg hb0, embed0_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [embed0_mul_embed1, embed1_smul]

/-- Boundary contribution from constant terms $y \cdot 1$ in Stratum $(0, 1)$. -/
def constDelta {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) : ℕ :=
  ∑ a : MultiIdx (heights n0 n'), ∑ b : MultiIdx (heights n0 n'),
    if a ≠ 0 ∧ (biderivBracket B (basis a) (basis b)).coeff 0 ≠ 0 then 1 else 0

/-- Boundary contribution from borrowing terms in Stratum $(0, 1)$. -/
def borrowDelta {r : ℕ} (n0 : ℕ) (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) : ℕ :=
  ∑ a : MultiIdx (heights n0 n'), ∑ b : MultiIdx (heights n0 n'),
    if a ≠ 0 then quotWt (borrowElem B a b) else 0

/-- **Stratum $(0, 1)$ Identity**:
$\mathrm{stratum01}(n_0, \mathbf{n}', B) = 2\,\operatorname{nnz}(n_0, \mathbf{n}', B) + \mathrm{constDelta} + \mathrm{borrowDelta}$. -/
theorem stratum01_eq {r n0 : ℕ} (n' : Fin r → ℕ)
    {B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)} (hB : B.transpose = B) :
    stratum01 n0 n' B =
      2 * nnz (heights n0 n') B + constDelta n0 n' B + borrowDelta n0 n' B := by
  rw [two_mul_nnz_eq_sum_all_right (heights n0 n') hB]
  unfold stratum01 constDelta borrowDelta
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : a ≠ 0
  · rw [if_pos ha, if_pos ha, if_pos ha, biderivBracket_lift0_lift1, quotWt_embed0_add_embed1]
    by_cases h0 : (biderivBracket B (basis a) (basis b)).coeff 0 ≠ 0
    · rw [if_pos h0, if_pos ⟨ha, h0⟩]; omega
    · rw [if_neg h0, if_neg (fun hh => h0 hh.2)]; omega
  · rw [if_neg ha, if_neg ha, if_neg ha, if_neg (fun hh => ha hh.1)]

/-- The Stratum $(1, 1)$ bracket element in level-$n_0$ coordinates (embedded via `embed1`). -/
def stratum11Elem {r n0 : ℕ} {n' : Fin r → ℕ}
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2))
    (a b : MultiIdx (heights n0 n')) : DPAlg (heights n0 n') :=
  (if (a 0).val = 0 then
    ∑ j : Fin (r + 1), B 0 j • (basis (topZero n0 a) * partialDeriv j (basis b))
  else 0) +
  (if (b 0).val = 0 then
    ∑ i : Fin (r + 1), B i 0 • (partialDeriv i (basis a) * basis (topZero n0 b))
  else 0)

/-- Exact bracket formula in Stratum $(1, 1)$ for all $n_0 \ge 1$:
$[y x^{(\tilde{a})}, y x^{(\tilde{b})}]_B = \mathrm{embed}_1(\mathrm{stratum11Elem}(\tilde{a}, \tilde{b}))$. -/
theorem biderivBracket_lift1_lift1 {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2))
    (a b : MultiIdx (heights n0 n')) :
    biderivBracket B (basis (lift1 a)) (basis (lift1 b)) =
      embed1 (stratum11Elem B a b) := by
  unfold biderivBracket stratum11Elem
  rw [Fin.sum_univ_succ]
  conv_lhs =>
    arg 1; rw [Fin.sum_univ_succ]
  conv_lhs =>
    arg 2; arg 2; ext i; rw [Fin.sum_univ_succ]
  simp only [partialDeriv_succ_basis_lift1, partialDeriv_zero_basis_lift1, embed1_mul_embed1,
    smul_zero, Finset.sum_const_zero, add_zero]
  rw [embed1_add]
  by_cases ha0 : (a 0).val = 0 <;> by_cases hb0 : (b 0).val = 0
  · have hD0a : partialDeriv 0 (basis a) = 0 := by rw [partialDeriv_basis]; simp [ha0]
    have hD0b : partialDeriv 0 (basis b) = 0 := by rw [partialDeriv_basis]; simp [hb0]
    have htop_mul : basis (topZero n0 a) * basis (topZero n0 b) = 0 := by
      rw [basis_mul]
      have hnd : ¬ DisjointIdx (topZero n0 a) (topZero n0 b) := by
        intro hd
        have h0 := hd 0
        simp only [topZero_zero_val, Nat.and_self] at h0
        have hpow : 2 ≤ 2 ^ n0 := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ n0 := Nat.pow_le_pow_right (by decide) hn0
        omega
      rw [if_neg hnd]
    simp only [if_pos ha0, if_pos hb0, embed0_mul_embed0, htop_mul, embed0_zero, smul_zero,
      zero_add, embed0_mul_embed1, embed1_mul_embed0, Fin.sum_univ_succ, hD0a, hD0b,
      mul_zero, zero_mul, embed1_sum, embed1_smul]
  · simp only [if_pos ha0, if_neg hb0, embed0_mul_embed1, embed1_mul_embed1, smul_zero,
      Finset.sum_const_zero, add_zero, embed1_zero, Fin.sum_univ_succ, embed1_add,
      embed1_sum, embed1_smul]
  · simp only [if_neg ha0, if_pos hb0, embed1_mul_embed0, embed1_mul_embed1, smul_zero,
      Finset.sum_const_zero, add_zero, zero_add, embed1_zero, Fin.sum_univ_succ, embed1_add,
      embed1_sum, embed1_smul]
  · simp only [if_neg ha0, if_neg hb0, embed1_mul_embed1, smul_zero,
      Finset.sum_const_zero, add_zero, embed1_zero]

/-! ## Section 7: $n_0$-Independence of the Three Boundary Constants ($n_0 \ge 1$) -/

/-- For $x < 2^{n_0}$, bitwise disjointness against $2^{n_0} - 1$ forces $x = 0$. -/
lemma and_two_pow_sub_one_eq_zero_iff {n0 x : ℕ} (hx : x < 2 ^ n0) :
    x &&& (2 ^ n0 - 1) = 0 ↔ x = 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- Embed the low $a_0 \in \{0, 1\}$ slice from level $n_0 = 1$ into any level $n_0 \ge 1$. -/
def lowEmbed {r : ℕ} (n0 : ℕ) (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (a : MultiIdx (heights 1 n')) : MultiIdx (heights n0 n') :=
  Fin.cases
    ⟨(a 0).val, lt_of_lt_of_le (a 0).isLt (Nat.pow_le_pow_right (by decide) hn0)⟩
    (fun s => a s.succ)

@[simp] lemma lowEmbed_zero_val {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (a : MultiIdx (heights 1 n')) : (lowEmbed n0 hn0 a 0).val = (a 0).val := rfl

@[simp] lemma lowEmbed_succ {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (a : MultiIdx (heights 1 n')) (s : Fin r) : lowEmbed n0 hn0 a s.succ = a s.succ := rfl

lemma lowEmbed_injective {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ} :
    Function.Injective (@lowEmbed r n0 hn0 n') := by
  intro a b h
  ext s
  refine Fin.cases ?_ (fun t => ?_) s
  · exact congrArg (fun f => (f 0).val) h
  · exact congrArg (fun f => (f t.succ).val) h

lemma lowEmbed_eq_zero_iff {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (a : MultiIdx (heights 1 n')) : lowEmbed n0 hn0 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    ext s
    refine Fin.cases ?_ (fun t => ?_) s
    · exact congrArg (fun f => (f 0).val) h
    · exact congrArg (fun f => (f t.succ).val) h
  · intro h; subst h; ext s; refine Fin.cases rfl (fun _ => rfl) s

lemma msbPack_lowEmbed {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (a : MultiIdx (heights 1 n')) :
    msbPack (heights n0 n') (lowEmbed n0 hn0 a) = msbPack (heights 1 n') a := rfl

lemma exists_lowEmbed_of_lt_two {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    {a : MultiIdx (heights n0 n')} (ha : (a 0).val < 2) :
    ∃ a₁ : MultiIdx (heights 1 n'), lowEmbed n0 hn0 a₁ = a := by
  refine ⟨Fin.cases ⟨(a 0).val, ha⟩ (fun s => a s.succ), ?_⟩
  ext s
  refine Fin.cases rfl (fun _ => rfl) s

/-- Helper: restrict a single sum over `MultiIdx (heights n0 n')` to `lowEmbed` when terms with
`a 0 ≥ 2` vanish. -/
lemma sum_eq_sum_lowEmbed {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (f : MultiIdx (heights n0 n') → ℕ)
    (hf : ∀ a, ¬ (a 0).val < 2 → f a = 0) :
    (∑ a : MultiIdx (heights n0 n'), f a) =
      ∑ a₁ : MultiIdx (heights 1 n'), f (lowEmbed n0 hn0 a₁) := by
  let emb : MultiIdx (heights 1 n') ↪ MultiIdx (heights n0 n') :=
    ⟨lowEmbed n0 hn0, lowEmbed_injective hn0⟩
  symm
  change ∑ a₁ : MultiIdx (heights 1 n'), f (emb a₁) = ∑ a : MultiIdx (heights n0 n'), f a
  rw [← Finset.sum_map Finset.univ emb f]
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro a _ ha_not
  apply hf a
  intro hlt
  apply ha_not
  rcases exists_lowEmbed_of_lt_two hn0 hlt with ⟨a₁, rfl⟩
  exact Finset.mem_map.mpr ⟨a₁, Finset.mem_univ _, rfl⟩

/-- Helper: restrict a double sum over `(a, b)` to `(lowEmbed a₁, lowEmbed b₁)` when terms with
`a 0 ≥ 2` or `b 0 ≥ 2` vanish. -/
lemma sum_pair_eq_sum_lowEmbed {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (f : MultiIdx (heights n0 n') → MultiIdx (heights n0 n') → ℕ)
    (hfa : ∀ a b, ¬ (a 0).val < 2 → f a b = 0)
    (hfb : ∀ a b, ¬ (b 0).val < 2 → f a b = 0) :
    (∑ a : MultiIdx (heights n0 n'), ∑ b : MultiIdx (heights n0 n'), f a b) =
      ∑ a₁ : MultiIdx (heights 1 n'), ∑ b₁ : MultiIdx (heights 1 n'),
        f (lowEmbed n0 hn0 a₁) (lowEmbed n0 hn0 b₁) := by
  rw [sum_eq_sum_lowEmbed hn0 (fun a => ∑ b, f a b)
    (fun a ha => Finset.sum_eq_zero fun b _ => hfa a b ha)]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  exact sum_eq_sum_lowEmbed hn0 (fun b => f (lowEmbed n0 hn0 a₁) b)
    (fun b hb => hfb (lowEmbed n0 hn0 a₁) b hb)

/-- Helper: `(basis a * basis b).coeff 0` is nonzero iff `a = 0 ∧ b = 0`. -/
lemma basis_mul_coeff_zero {k : ℕ} {n : Fin k → ℕ} (a b : MultiIdx n) :
    (basis a * basis b).coeff 0 = if a = 0 ∧ b = 0 then 1 else 0 := by
  rw [basis_mul]
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    simp [DisjointIdx.zero_left, orIdx_zero_left]
  · by_cases hd : DisjointIdx a b
    · rw [if_pos hd, if_neg hab, basis_coeff]
      have hne : (0 : MultiIdx n) ≠ orIdx a b := by
        intro heq
        apply hab
        have hzero : ∀ s : Fin k, (a s).val = 0 ∧ (b s).val = 0 := fun s => by
          have hv := congrArg (fun f => (f s).val) heq
          simp only [MultiIdx.zero_apply, orIdx_val] at hv
          constructor
          · apply Nat.eq_of_testBit_eq; intro bit
            have hb := congrArg (fun x => x.testBit bit) hv.symm
            simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hb ⊢
            exact hb.1
          · apply Nat.eq_of_testBit_eq; intro bit
            have hb := congrArg (fun x => x.testBit bit) hv.symm
            simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hb ⊢
            exact hb.2
        exact ⟨by ext s; exact (hzero s).1, by ext s; exact (hzero s).2⟩
      rw [if_neg hne]
    · rw [if_neg hd, if_neg hab, zero_coeff]

lemma partialDeriv_basis_coeff_zero_eq {r n0 : ℕ} {n' : Fin r → ℕ} (i : Fin (r + 1))
    (a : MultiIdx (heights n0 n')) :
    (partialDeriv i (basis a)).coeff 0 =
      if (a i).val = 1 ∧ ∀ t ≠ i, (a t).val = 0 then 1 else 0 := by
  rw [partialDeriv_basis]
  by_cases ha : 0 < (a i).val
  · rw [if_pos ha, basis_coeff]
    have hiff : (0 : MultiIdx (heights n0 n')) =
        Function.update a i ⟨(a i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a i).isLt⟩ ↔
        ((a i).val = 1 ∧ ∀ t ≠ i, (a t).val = 0) := by
      constructor
      · intro heq
        refine ⟨?_, fun t ht => ?_⟩
        · have hv := congrArg (fun f => (f i).val) heq
          simp only [MultiIdx.zero_apply, Function.update_self] at hv
          omega
        · have hv := congrArg (fun f => (f t).val) heq
          simp only [MultiIdx.zero_apply, Function.update_of_ne ht] at hv
          exact hv.symm
      · rintro ⟨hi1, hother⟩
        ext t
        by_cases ht : t = i
        · subst ht; simp [hi1]
        · simp [Function.update_of_ne ht, hother t ht]
    by_cases h : (a i).val = 1 ∧ ∀ t ≠ i, (a t).val = 0
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  · rw [if_neg ha, zero_coeff]
    have hnot : ¬ ((a i).val = 1 ∧ ∀ t ≠ i, (a t).val = 0) := by
      rintro ⟨h1, _⟩; omega
    rw [if_neg hnot]

lemma biderivBracket_basis_coeff_zero {r n0 : ℕ} {n' : Fin r → ℕ}
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2))
    (a b : MultiIdx (heights n0 n')) :
    (biderivBracket B (basis a) (basis b)).coeff 0 =
      ∑ i : Fin (r + 1), ∑ j : Fin (r + 1),
        B i j * ((partialDeriv i (basis a)).coeff 0 * (partialDeriv j (basis b)).coeff 0) := by
  unfold biderivBracket
  simp only [finset_sum_coeff, smul_coeff]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [partialDeriv_basis, partialDeriv_basis]
  split_ifs with ha hb
  · rw [basis_mul_coeff_zero, basis_coeff, basis_coeff]
    by_cases h1 : Function.update a i ⟨(a i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a i).isLt⟩ = 0 <;>
    by_cases h2 : Function.update b j ⟨(b j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (b j).isLt⟩ = 0
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · simp
  · simp
  · simp

/-- **`constDelta` is strictly independent of $n_0$ for all $n_0 \ge 1$**. -/
theorem constDelta_indep {r n0 : ℕ} (hn0 : 1 ≤ n0) (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) :
    constDelta n0 n' B = constDelta 1 n' B := by
  unfold constDelta
  have hvanish_a : ∀ a b : MultiIdx (heights n0 n'),
      ¬ (a 0).val < 2 → (biderivBracket B (basis a) (basis b)).coeff 0 = 0 := by
    intro a b ha
    rw [biderivBracket_basis_coeff_zero]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [partialDeriv_basis_coeff_zero_eq i a]
    have hnot : ¬ ((a i).val = 1 ∧ ∀ t ≠ i, (a t).val = 0) := by
      rintro ⟨hi1, hother⟩
      by_cases hi0 : i = 0
      · subst hi0; omega
      · have := hother 0 (Ne.symm hi0); omega
    rw [if_neg hnot, zero_mul, mul_zero]
  have hvanish_b : ∀ a b : MultiIdx (heights n0 n'),
      ¬ (b 0).val < 2 → (biderivBracket B (basis a) (basis b)).coeff 0 = 0 := by
    intro a b hb
    rw [biderivBracket_basis_coeff_zero]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    rw [partialDeriv_basis_coeff_zero_eq j b]
    have hnot : ¬ ((b j).val = 1 ∧ ∀ t ≠ j, (b t).val = 0) := by
      rintro ⟨hj1, hother⟩
      by_cases hj0 : j = 0
      · subst hj0; omega
      · have := hother 0 (Ne.symm hj0); omega
    rw [if_neg hnot, mul_zero, mul_zero]
  rw [sum_pair_eq_sum_lowEmbed hn0
    (fun a b => if a ≠ 0 ∧ (biderivBracket B (basis a) (basis b)).coeff 0 ≠ 0 then 1 else 0)
    (fun a b ha => by simp [hvanish_a a b ha])
    (fun a b hb => by simp [hvanish_b a b hb])]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  have hmatch :
      (biderivBracket B (basis (lowEmbed n0 hn0 a₁)) (basis (lowEmbed n0 hn0 b₁))).coeff 0 =
        (biderivBracket B (basis a₁) (basis b₁)).coeff 0 := by
    rw [biderivBracket_basis_coeff_zero, biderivBracket_basis_coeff_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv_basis_coeff_zero_eq, partialDeriv_basis_coeff_zero_eq,
      partialDeriv_basis_coeff_zero_eq, partialDeriv_basis_coeff_zero_eq]
    have heq_a : ∀ t : Fin (r + 1), (lowEmbed n0 hn0 a₁ t).val = (a₁ t).val := fun t => by
      refine Fin.cases rfl (fun _ => rfl) t
    have heq_b : ∀ t : Fin (r + 1), (lowEmbed n0 hn0 b₁ t).val = (b₁ t).val := fun t => by
      refine Fin.cases rfl (fun _ => rfl) t
    simp only [heq_a, heq_b]
  simp only [ne_eq, lowEmbed_eq_zero_iff, hmatch]

/-- Lift a tail multi-index `c' : MultiIdx n'` to the top-$x_0$ multi-index `(2^n0 - 1, c')`. -/
def topOf {r : ℕ} (n0 : ℕ) {n' : Fin r → ℕ} (c' : MultiIdx n') : MultiIdx (heights n0 n') :=
  Fin.cases ⟨2 ^ n0 - 1, Nat.sub_lt (Nat.two_pow_pos n0) Nat.one_pos⟩ c'

@[simp] lemma topOf_zero_val {r n0 : ℕ} {n' : Fin r → ℕ} (c' : MultiIdx n') :
    (topOf n0 c' 0).val = 2 ^ n0 - 1 := rfl

@[simp] lemma topOf_succ {r n0 : ℕ} {n' : Fin r → ℕ} (c' : MultiIdx n') (s : Fin r) :
    topOf n0 c' s.succ = c' s := rfl

lemma topOf_injective {r n0 : ℕ} {n' : Fin r → ℕ} :
    Function.Injective (@topOf r n0 n') := by
  intro c₁ c₂ h
  ext s
  exact congrArg (fun f => (f s.succ).val) h

lemma topOf_ne_zero {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ} (c' : MultiIdx n') :
    topOf n0 c' ≠ 0 := by
  intro h
  have hv := congrArg (fun f => (f 0).val) h
  simp only [topOf_zero_val, MultiIdx.zero_apply] at hv
  have hpow : 2 ≤ 2 ^ n0 := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n0 := Nat.pow_le_pow_right (by decide) hn0
  omega

/-- If every nonzero coordinate `c` of `v` has `(c 0).val = 2^n0 - 1` (with `n0 ≥ 1`), then
`v.coeff 0 = 0` and `quotWt v` equals the number of tail indices `c'` with `v.coeff (topOf n0 c') ≠ 0`. -/
lemma quotWt_of_supported_on_top {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (v : DPAlg (heights n0 n'))
    (hsupp : ∀ c : MultiIdx (heights n0 n'), (c 0).val ≠ 2 ^ n0 - 1 → v.coeff c = 0) :
    quotWt v = (Finset.univ.filter fun c' : MultiIdx n' => v.coeff (topOf n0 c') ≠ 0).card := by
  unfold quotWt
  let emb : MultiIdx n' ↪ MultiIdx (heights n0 n') := ⟨topOf n0, topOf_injective⟩
  rw [← Finset.card_map emb]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨_, hvc⟩
    have hc0 : (c 0).val = 2 ^ n0 - 1 := by
      by_contra hne
      exact hvc (hsupp c hne)
    let c' : MultiIdx n' := fun s => c s.succ
    have hceq : topOf n0 c' = c := by
      ext s; refine Fin.cases hc0.symm (fun _ => rfl) s
    refine ⟨c', ?_, hceq⟩
    rw [hceq]
    exact hvc
  · rintro ⟨c', hvc', rfl⟩
    exact ⟨topOf_ne_zero hn0 c', hvc'⟩

/-- Key borrowing-product lemma:
1. `(partialDeriv i (basis a) * basis (topZero n0 b)).coeff c = 0` unless `(c 0).val = 2^n0 - 1`;
2. `partialDeriv i (basis a) * basis (topZero n0 b) = 0` whenever `¬ (a 0).val < 2`. -/
lemma partialDeriv_mul_topZero_coeff_ne_top {r n0 : ℕ} {n' : Fin r → ℕ}
    (i : Fin (r + 1)) (a b c : MultiIdx (heights n0 n'))
    (hc : (c 0).val ≠ 2 ^ n0 - 1) :
    (partialDeriv i (basis a) * basis (topZero n0 b)).coeff c = 0 := by
  rw [partialDeriv_basis]
  split_ifs with ha
  · rw [basis_mul]
    set u : MultiIdx (heights n0 n') :=
      Function.update a i ⟨(a i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a i).isLt⟩
    split_ifs with hd
    · rw [basis_coeff]
      have hne : c ≠ orIdx u (topZero n0 b) := by
        intro heq
        apply hc
        have h0 := congrArg (fun f => (f 0).val) heq
        have hd0 := hd 0
        simp only [orIdx_val, topZero_zero_val] at h0 hd0
        have hz : (u 0).val = 0 :=
          (and_two_pow_sub_one_eq_zero_iff (u 0).isLt).mp hd0
        rw [hz, Nat.zero_or] at h0
        exact h0
      rw [if_neg hne]
    · simp
  · simp

lemma partialDeriv_mul_topZero_eq_zero_of_ge_two {r n0 : ℕ} {n' : Fin r → ℕ}
    (i : Fin (r + 1)) (a b : MultiIdx (heights n0 n'))
    (ha : ¬ (a 0).val < 2) :
    partialDeriv i (basis a) * basis (topZero n0 b) = 0 := by
  rw [partialDeriv_basis]
  split_ifs with hpos
  · rw [basis_mul]
    have hnd : ¬ DisjointIdx
        (Function.update a i ⟨(a i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a i).isLt⟩)
        (topZero n0 b) := by
      intro hd
      have hd0 := hd 0
      simp only [topZero_zero_val] at hd0
      have hz := (and_two_pow_sub_one_eq_zero_iff (Function.update a i _ 0).isLt).mp hd0
      by_cases hi : i = 0
      · subst hi; simp only [Function.update_self] at hz; omega
      · simp only [Function.update_of_ne (Ne.symm hi)] at hz; omega
    rw [if_neg hnd]
  · simp

/-- Exact $n_0$-invariance of `(partialDeriv i (basis a) * basis (topZero n0 b)).coeff (topOf n0 c')`
for $a, b$ in the `lowEmbed` slice ($a_0, b_0 < 2$). -/
lemma partialDeriv_mul_topZero_coeff_topOf_lowEmbed {r n0 : ℕ} (hn0 : 1 ≤ n0) {n' : Fin r → ℕ}
    (i : Fin (r + 1)) (a₁ b₁ : MultiIdx (heights 1 n')) (c' : MultiIdx n') :
    (partialDeriv i (basis (lowEmbed n0 hn0 a₁)) *
      basis (topZero n0 (lowEmbed n0 hn0 b₁))).coeff (topOf n0 c') =
    (partialDeriv i (basis a₁) * basis (topZero 1 b₁)).coeff (topOf 1 c') := by
  have heq_a : ∀ t : Fin (r + 1), (lowEmbed n0 hn0 a₁ t).val = (a₁ t).val := fun t => by
    refine Fin.cases rfl (fun _ => rfl) t
  rw [partialDeriv_basis, partialDeriv_basis]
  by_cases ha : 0 < (a₁ i).val
  · have ha' : 0 < (lowEmbed n0 hn0 a₁ i).val := by rwa [heq_a i]
    rw [if_pos ha', if_pos ha, basis_mul, basis_mul]
    set u := Function.update (lowEmbed n0 hn0 a₁) i
      ⟨(lowEmbed n0 hn0 a₁ i).val - 1,
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) (lowEmbed n0 hn0 a₁ i).isLt⟩
    set u₁ := Function.update a₁ i
      ⟨(a₁ i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a₁ i).isLt⟩
    have hu_val : ∀ t : Fin (r + 1), (u t).val = (u₁ t).val := fun t => by
      by_cases ht : t = i
      · subst ht; simp [u, u₁, heq_a t]
      · simp [u, u₁, Function.update_of_ne ht, heq_a t]
    have hd_iff : DisjointIdx u (topZero n0 (lowEmbed n0 hn0 b₁)) ↔
        DisjointIdx u₁ (topZero 1 b₁) := by
      constructor <;> intro hd s
      · refine Fin.cases ?_ (fun t => ?_) s
        · have h0 := hd 0
          simp only [topZero_zero_val] at h0 ⊢
          have hz := (and_two_pow_sub_one_eq_zero_iff (u 0).isLt).mp h0
          rw [hu_val 0] at hz
          rw [hz]; simp
        · have ht := hd t.succ
          simpa only [hu_val t.succ, topZero_succ, lowEmbed_succ] using ht
      · refine Fin.cases ?_ (fun t => ?_) s
        · have h0 := hd 0
          simp only [topZero_zero_val] at h0 ⊢
          have hz := (and_two_pow_sub_one_eq_zero_iff (u₁ 0).isLt).mp h0
          rw [← hu_val 0] at hz
          rw [hz]; simp
        · have ht := hd t.succ
          simpa only [← hu_val t.succ, topZero_succ, lowEmbed_succ] using ht
    by_cases hd : DisjointIdx u₁ (topZero 1 b₁)
    · rw [if_pos (hd_iff.mpr hd), if_pos hd, basis_coeff, basis_coeff]
      have hz₁ : (u₁ 0).val = 0 :=
        (and_two_pow_sub_one_eq_zero_iff (u₁ 0).isLt).mp (by simpa [topZero_zero_val] using hd 0)
      have hz : (u 0).val = 0 := by rw [hu_val 0]; exact hz₁
      have heq_iff : topOf n0 c' = orIdx u (topZero n0 (lowEmbed n0 hn0 b₁)) ↔
          topOf 1 c' = orIdx u₁ (topZero 1 b₁) := by
        constructor <;> intro heq <;> (ext s; refine Fin.cases ?_ (fun t => ?_) s)
        · simp [topOf_zero_val, orIdx_val, hz₁]
        · have hv := congrArg (fun f => (f t.succ).val) heq
          simpa only [topOf_succ, orIdx_val, hu_val t.succ, topZero_succ, lowEmbed_succ] using hv
        · simp [topOf_zero_val, orIdx_val, hz]
        · have hv := congrArg (fun f => (f t.succ).val) heq
          simpa only [topOf_succ, orIdx_val, ← hu_val t.succ, topZero_succ, lowEmbed_succ] using hv
      by_cases he : topOf 1 c' = orIdx u₁ (topZero 1 b₁)
      · rw [if_pos (heq_iff.mpr he), if_pos he]
      · rw [if_neg (fun h => he (heq_iff.mp h)), if_neg he]
    · rw [if_neg (fun h => hd (hd_iff.mp h)), if_neg hd]; rfl
  · have ha' : ¬ 0 < (lowEmbed n0 hn0 a₁ i).val := by rwa [heq_a i]
    rw [if_neg ha', if_neg ha]; simp

/-- **`borrowDelta` is strictly independent of $n_0$ for all $n_0 \ge 1$**. -/
theorem borrowDelta_indep {r n0 : ℕ} (hn0 : 1 ≤ n0) (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) :
    borrowDelta n0 n' B = borrowDelta 1 n' B := by
  unfold borrowDelta
  have hvanish_a : ∀ a b : MultiIdx (heights n0 n'),
      ¬ (a 0).val < 2 → borrowElem B a b = 0 := by
    intro a b ha
    unfold borrowElem
    split_ifs
    · apply Finset.sum_eq_zero; intro i _
      rw [partialDeriv_mul_topZero_eq_zero_of_ge_two i a b ha, smul_zero]
    · rfl
  have hvanish_b : ∀ a b : MultiIdx (heights n0 n'),
      ¬ (b 0).val < 2 → borrowElem B a b = 0 := by
    intro a b hb
    unfold borrowElem
    have hne : (b 0).val ≠ 0 := by omega
    rw [if_neg hne]
  rw [sum_pair_eq_sum_lowEmbed hn0
    (fun a b => if a ≠ 0 then quotWt (borrowElem B a b) else 0)
    (fun a b ha => by simp [hvanish_a a b ha, quotWt_zero])
    (fun a b hb => by simp [hvanish_b a b hb, quotWt_zero])]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  simp only [ne_eq, lowEmbed_eq_zero_iff]
  by_cases ha₁ : a₁ = 0
  · simp [ha₁]
  · simp only [ha₁, not_false_eq_true, ite_true]
    have hsupp_n0 : ∀ c : MultiIdx (heights n0 n'), (c 0).val ≠ 2 ^ n0 - 1 →
        (borrowElem B (lowEmbed n0 hn0 a₁) (lowEmbed n0 hn0 b₁)).coeff c = 0 := by
      intro c hc
      unfold borrowElem
      split_ifs
      · rw [finset_sum_coeff]
        apply Finset.sum_eq_zero; intro i _
        rw [smul_coeff, partialDeriv_mul_topZero_coeff_ne_top i _ _ c hc, mul_zero]
      · rfl
    have hsupp_1 : ∀ c : MultiIdx (heights 1 n'), (c 0).val ≠ 2 ^ 1 - 1 →
        (borrowElem B a₁ b₁).coeff c = 0 := by
      intro c hc
      unfold borrowElem
      split_ifs
      · rw [finset_sum_coeff]
        apply Finset.sum_eq_zero; intro i _
        rw [smul_coeff, partialDeriv_mul_topZero_coeff_ne_top i _ _ c hc, mul_zero]
      · rfl
    rw [quotWt_of_supported_on_top hn0 _ hsupp_n0, quotWt_of_supported_on_top le_rfl _ hsupp_1]
    congr 1
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcoeff_eq :
        (borrowElem B (lowEmbed n0 hn0 a₁) (lowEmbed n0 hn0 b₁)).coeff (topOf n0 c') =
          (borrowElem B a₁ b₁).coeff (topOf 1 c') := by
      unfold borrowElem
      by_cases hb0 : (b₁ 0).val = 0
      · have hb0' : (lowEmbed n0 hn0 b₁ 0).val = 0 := hb0
        rw [if_pos hb0', if_pos hb0]
        simp only [finset_sum_coeff, smul_coeff]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [partialDeriv_mul_topZero_coeff_topOf_lowEmbed hn0 i a₁ b₁ c']
      · have hb0' : (lowEmbed n0 hn0 b₁ 0).val ≠ 0 := hb0
        rw [if_neg hb0', if_neg hb0]
        rfl
    rw [hcoeff_eq]

/-- **`stratum11` is strictly independent of $n_0$ for all $n_0 \ge 1$**. -/
theorem stratum11_indep {r n0 : ℕ} (hn0 : 1 ≤ n0) (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) :
    stratum11 n0 n' B = stratum11 1 n' B := by
  unfold stratum11
  have hrew : ∀ (m0 : ℕ) (hm0 : 1 ≤ m0) (a b : MultiIdx (heights m0 n')),
      quotWt (biderivBracket B (basis (lift1 a)) (basis (lift1 b))) =
        quotWt (stratum11Elem B a b) := by
    intro m0 hm0 a b
    rw [biderivBracket_lift1_lift1 hm0, quotWt_embed1]
    have h0 : (stratum11Elem B a b).coeff 0 = 0 := by
      have hne : ((0 : MultiIdx (heights m0 n')) 0).val ≠ 2 ^ m0 - 1 := by
        simp only [MultiIdx.zero_apply]
        have hpow : 2 ≤ 2 ^ m0 := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ m0 := Nat.pow_le_pow_right (by decide) hm0
        omega
      unfold stratum11Elem
      rw [add_coeff]
      have h1 : (if (a 0).val = 0 then
          ∑ j : Fin (r + 1), B 0 j • (basis (topZero m0 a) * partialDeriv j (basis b))
        else 0).coeff 0 = 0 := by
        split_ifs
        · rw [finset_sum_coeff]
          apply Finset.sum_eq_zero; intro j _
          rw [smul_coeff, mul_comm (basis (topZero m0 a)),
            partialDeriv_mul_topZero_coeff_ne_top j b a 0 hne, mul_zero]
        · rfl
      have h2 : (if (b 0).val = 0 then
          ∑ i : Fin (r + 1), B i 0 • (partialDeriv i (basis a) * basis (topZero m0 b))
        else 0).coeff 0 = 0 := by
        split_ifs
        · rw [finset_sum_coeff]
          apply Finset.sum_eq_zero; intro i _
          rw [smul_coeff, partialDeriv_mul_topZero_coeff_ne_top i a b 0 hne, mul_zero]
        · rfl
      rw [h1, h2, add_zero]
    simp [h0]
  simp_rw [hrew n0 hn0, hrew 1 le_rfl]
  have hvanish_a : ∀ a b : MultiIdx (heights n0 n'),
      ¬ (a 0).val < 2 → stratum11Elem B a b = 0 := by
    intro a b ha
    unfold stratum11Elem
    have ha0 : (a 0).val ≠ 0 := by omega
    rw [if_neg ha0, zero_add]
    split_ifs
    · apply Finset.sum_eq_zero; intro i _
      rw [partialDeriv_mul_topZero_eq_zero_of_ge_two i a b ha, smul_zero]
    · rfl
  have hvanish_b : ∀ a b : MultiIdx (heights n0 n'),
      ¬ (b 0).val < 2 → stratum11Elem B a b = 0 := by
    intro a b hb
    unfold stratum11Elem
    have hb0 : (b 0).val ≠ 0 := by omega
    rw [if_neg hb0, add_zero]
    split_ifs
    · apply Finset.sum_eq_zero; intro j _
      rw [mul_comm, partialDeriv_mul_topZero_eq_zero_of_ge_two j b a hb, smul_zero]
    · rfl
  rw [sum_pair_eq_sum_lowEmbed hn0
    (fun a b => if msbPack (heights n0 n') a < msbPack (heights n0 n') b then
      quotWt (stratum11Elem B a b) else 0)
    (fun a b ha => by simp [hvanish_a a b ha, quotWt_zero])
    (fun a b hb => by simp [hvanish_b a b hb, quotWt_zero])]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  by_cases hlt : msbPack (heights 1 n') a₁ < msbPack (heights 1 n') b₁
  · have hlt' : msbPack (heights n0 n') (lowEmbed n0 hn0 a₁) <
        msbPack (heights n0 n') (lowEmbed n0 hn0 b₁) := hlt
    rw [if_pos hlt', if_pos hlt]
    have hsupp_n0 : ∀ c : MultiIdx (heights n0 n'), (c 0).val ≠ 2 ^ n0 - 1 →
        (stratum11Elem B (lowEmbed n0 hn0 a₁) (lowEmbed n0 hn0 b₁)).coeff c = 0 := by
      intro c hc
      unfold stratum11Elem
      rw [add_coeff]
      have h1 : (if (lowEmbed n0 hn0 a₁ 0).val = 0 then
          ∑ j : Fin (r + 1), B 0 j •
            (basis (topZero n0 (lowEmbed n0 hn0 a₁)) * partialDeriv j (basis (lowEmbed n0 hn0 b₁)))
        else 0).coeff c = 0 := by
        split_ifs
        · rw [finset_sum_coeff]
          apply Finset.sum_eq_zero; intro j _
          rw [smul_coeff, mul_comm (basis (topZero n0 _)),
            partialDeriv_mul_topZero_coeff_ne_top j _ _ c hc, mul_zero]
        · rfl
      have h2 : (if (lowEmbed n0 hn0 b₁ 0).val = 0 then
          ∑ i : Fin (r + 1), B i 0 •
            (partialDeriv i (basis (lowEmbed n0 hn0 a₁)) * basis (topZero n0 (lowEmbed n0 hn0 b₁)))
        else 0).coeff c = 0 := by
        split_ifs
        · rw [finset_sum_coeff]
          apply Finset.sum_eq_zero; intro i _
          rw [smul_coeff, partialDeriv_mul_topZero_coeff_ne_top i _ _ c hc, mul_zero]
        · rfl
      rw [h1, h2, add_zero]
    have hsupp_1 : ∀ c : MultiIdx (heights 1 n'), (c 0).val ≠ 2 ^ 1 - 1 →
        (stratum11Elem B a₁ b₁).coeff c = 0 := by
      intro c hc
      unfold stratum11Elem
      rw [add_coeff]
      have h1 : (if (a₁ 0).val = 0 then
          ∑ j : Fin (r + 1), B 0 j • (basis (topZero 1 a₁) * partialDeriv j (basis b₁))
        else 0).coeff c = 0 := by
        split_ifs
        · rw [finset_sum_coeff]
          apply Finset.sum_eq_zero; intro j _
          rw [smul_coeff, mul_comm (basis (topZero 1 _)),
            partialDeriv_mul_topZero_coeff_ne_top j _ _ c hc, mul_zero]
        · rfl
      have h2 : (if (b₁ 0).val = 0 then
          ∑ i : Fin (r + 1), B i 0 • (partialDeriv i (basis a₁) * basis (topZero 1 b₁))
        else 0).coeff c = 0 := by
        split_ifs
        · rw [finset_sum_coeff]
          apply Finset.sum_eq_zero; intro i _
          rw [smul_coeff, partialDeriv_mul_topZero_coeff_ne_top i _ _ c hc, mul_zero]
        · rfl
      rw [h1, h2, add_zero]
    rw [quotWt_of_supported_on_top hn0 _ hsupp_n0, quotWt_of_supported_on_top le_rfl _ hsupp_1]
    congr 1
    ext c'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcoeff_eq :
        (stratum11Elem B (lowEmbed n0 hn0 a₁) (lowEmbed n0 hn0 b₁)).coeff (topOf n0 c') =
          (stratum11Elem B a₁ b₁).coeff (topOf 1 c') := by
      unfold stratum11Elem
      simp only [add_coeff]
      congr 1
      · by_cases ha0 : (a₁ 0).val = 0
        · have ha0' : (lowEmbed n0 hn0 a₁ 0).val = 0 := ha0
          rw [if_pos ha0', if_pos ha0]
          simp only [finset_sum_coeff, smul_coeff]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm (basis (topZero n0 _)), mul_comm (basis (topZero 1 _)),
            partialDeriv_mul_topZero_coeff_topOf_lowEmbed hn0 j b₁ a₁ c']
        · have ha0' : (lowEmbed n0 hn0 a₁ 0).val ≠ 0 := ha0
          rw [if_neg ha0', if_neg ha0]
          rfl
      · by_cases hb0 : (b₁ 0).val = 0
        · have hb0' : (lowEmbed n0 hn0 b₁ 0).val = 0 := hb0
          rw [if_pos hb0', if_pos hb0]
          simp only [finset_sum_coeff, smul_coeff]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [partialDeriv_mul_topZero_coeff_topOf_lowEmbed hn0 i a₁ b₁ c']
        · have hb0' : (lowEmbed n0 hn0 b₁ 0).val ≠ 0 := hb0
          rw [if_neg hb0', if_neg hb0]
          rfl
    rw [hcoeff_eq]
  · have hlt' : ¬ msbPack (heights n0 n') (lowEmbed n0 hn0 a₁) <
        msbPack (heights n0 n') (lowEmbed n0 hn0 b₁) := hlt
    rw [if_neg hlt', if_neg hlt]

/-! ## Section 8: Master Theorem 1.6 (`thm:stage19_nnz_theorem`) -/

/-- The exact $n_0$-independent boundary constant $c(B; \mathbf{n}')$,
strictly independent of the leading flag height $n_0$. -/
def boundaryConst {r : ℕ} (n' : Fin r → ℕ)
    (B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)) : ℕ :=
  constDelta 1 n' B + borrowDelta 1 n' B + stratum11 1 n' B

/-- **Theorem 1.6 (MSB Dyadic-Splitting Master Recurrence, sharp for all $n_0 \ge 1$)**:
Incrementing the leading flag height $n_0 \mapsto n_0 + 1$ splits unordered pairs into
Strata $(0,0)$, $(0,1)$, and $(1,1)$, yielding
$\operatorname{nnz}_{m+1} = 3\,\operatorname{nnz}_m + c(B; \mathbf{n}')$. -/
theorem nnz_msb_doubling_recurrence {r : ℕ} (n' : Fin r → ℕ)
    {B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)} (hB : B.transpose = B)
    (n0 : ℕ) (hn0 : 1 ≤ n0) :
    nnz (heights (n0 + 1) n') B = 3 * nnz (heights n0 n') B + boundaryConst n' B := by
  rw [nnz_succ_stratum_split n0 n' B, stratum00_eq_nnz n' B, stratum01_eq n' hB,
    constDelta_indep hn0 n' B, borrowDelta_indep hn0 n' B, stratum11_indep hn0 n' B]
  unfold boundaryConst
  omega

/-- **Theorem 1.6 (Monograph Form for $n_0 \ge 2$)**:
For every $n_0 \ge 2$, $\operatorname{nnz}_{m+1} = 3\,\operatorname{nnz}_m + c(B; \mathbf{n}')$. -/
theorem nnz_msb_doubling_ge_two {r : ℕ} (n' : Fin r → ℕ)
    {B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)} (hB : B.transpose = B)
    (n0 : ℕ) (hn0 : 2 ≤ n0) :
    nnz (heights (n0 + 1) n') B = 3 * nnz (heights n0 n') B + boundaryConst n' B :=
  nnz_msb_doubling_recurrence n' hB n0 (by omega)

/-- Exact identification of the tower sequence $\operatorname{nnz}(n_0 + k, \mathbf{n}'; B)$
with the affine recurrence `nnzRec`. -/
theorem nnz_eq_nnzRec {r : ℕ} (n' : Fin r → ℕ)
    {B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)} (hB : B.transpose = B)
    (n0 : ℕ) (hn0 : 1 ≤ n0) (k : ℕ) :
    nnz (heights (n0 + k) n') B =
      nnzRec (nnz (heights n0 n') B) (boundaryConst n' B) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : n0 + (k + 1) = (n0 + k) + 1 := by omega
    rw [hstep, nnz_msb_doubling_recurrence n' hB (n0 + k) (by omega), ih, nnzRec_succ]

/-- **Theorem 1.6 (Full Closed-Form Structure-Tensor Law for Arbitrary Symmetric $B$ and Tail $\mathbf{n}'$)**:
$2\,\operatorname{nnz}(n_0 + k, \mathbf{n}'; B) + c(B; \mathbf{n}')
  = \big(2\,\operatorname{nnz}(n_0, \mathbf{n}'; B) + c(B; \mathbf{n}')\big) \cdot 3^k$. -/
theorem two_mul_nnz_closed_form {r : ℕ} (n' : Fin r → ℕ)
    {B : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod 2)} (hB : B.transpose = B)
    (n0 : ℕ) (hn0 : 1 ≤ n0) (k : ℕ) :
    2 * nnz (heights (n0 + k) n') B + boundaryConst n' B =
      (2 * nnz (heights n0 n') B + boundaryConst n' B) * 3 ^ k := by
  rw [nnz_eq_nnzRec n' hB n0 hn0 k]
  exact nnzRec_closed_form (nnz (heights n0 n') B) (boundaryConst n' B) k

end Stage19

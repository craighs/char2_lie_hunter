import Lean4Stage19.DividedPowerF2
import Mathlib.Algebra.Lie.Semisimple.Defs

/-!
# Theorem 1.4: Unconditional Simplicity of Non-Singular Orthogonal-Symplectic Biderivation Algebras

This file formalizes and proves **Theorem 1.4** (`thm:stage19_simplicity_general`) and
**Corollary 1.5** (`cor:stage19_four_families`) of Stage 19 (`stage19_citf_mersenne_tower.tex`)
on top of `Lean4Stage19/DividedPowerF2.lean`:

Given flag heights $\mathbf{n} = (n_0, \dots, n_{r-1})$ with $n_s \ge 1$ for all $s$ and a
symmetric binary matrix $B \in M_r(\mathbb{F}_2)$ satisfying:
- **(H1)** $B$ is invertible over `ZMod 2` ($\exists C, C \cdot B = 1$), and
- **(H2)** $\exists k, B_{kk} = 1 \land n_k \ge 2$,

the $(2^m - 1)$-dimensional characteristic-$2$ Lie algebra
$\mathfrak{L}(\mathbf{n}; B) = \mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$
is **simple** (`LieAlgebra.IsSimple (ZMod 2) (Stage19Lie n B hB)`), with trivial center
(`LieAlgebra.center (ZMod 2) (Stage19Lie n B hB) = ⊥`) and perfect derived subalgebra
(`LieAlgebra.derivedSeries (ZMod 2) (Stage19Lie n B hB) 1 = ⊤`).

## Proof Architecture (Steps 1–5)
1. **Step 1 (`innerDeriv_bracket_eq`)**: Using $C$ with $C \cdot B = 1$, construct
   $v_s = \sum_i C_{si} x_i^{(1)}$ and prove $[v_s, f]_B = D_s(f)$ (hence every Lie ideal is
   invariant under every partial derivation $D_s$).
2. **Step 2 (`exists_linear_mem_ideal`)**: By strong induction on quotient total degree
   $\deg(\bar{f}) := \max\{|\mathbf{a}| : \mathbf{a} \neq \mathbf{0},\, f_{\mathbf{a}} \neq 0\}$,
   every nonzero Lie ideal $I \trianglelefteq \mathfrak{L}(\mathbf{n}; B)$ contains a nonzero
   degree-$1$ element $u = \sum_s \lambda_s x_s^{(1)}$.
3. **Step 3 (`quad_mem_ideal`)**: Setting $\mu_j = \sum_s \lambda_s B_{sj}$, prove $\mu \neq 0$
   from (H1) and symmetry of $B$, and capture $x_k^{(2)} \in I$ in both cases:
   - Case 3a ($\mu_k = 1$): $[u, x_k^{(3)}]_B = x_k^{(2)} \in I$;
   - Case 3b ($\mu_k = 0$): pick $t \neq k$ with $\mu_t = 1$, then
     $[u, x_k^{(2)} x_t^{(1)}]_B = x_k^{(2)} \in I$.
4. **Step 4 (`top_mem_ideal`)**: By Lucas bitwise disjointness,
   $[x_k^{(2)}, x^{(\boldsymbol{\tau})}]_B = B_{kk}\, x^{(\boldsymbol{\tau})} = x^{(\boldsymbol{\tau})} \in I$.
5. **Step 5 (`ideal_eq_top_of_ne_bot`)**: Apply iterated $\operatorname{ad}(v_s) = D_s$ to
   $x^{(\boldsymbol{\tau})} \in I$ to generate every basis monomial $x^{(\mathbf{a})} \in I$,
   concluding $I = \top$.
-/

namespace Stage19

open DPAlg

section QuotientAPI

variable {r : ℕ} {n : Fin r → ℕ}
variable {B : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B}

/-- Canonical quotient map $\mathcal{O}_r(\mathbf{n}) \to \mathfrak{L}(\mathbf{n}; B)$. -/
def mkLie (B : Matrix (Fin r) (Fin r) (ZMod 2)) (hB : B.transpose = B) (f : DPAlg n) :
    Stage19Lie n B hB :=
  ⟨Submodule.Quotient.mk f⟩

@[simp] lemma mkLie_zero : mkLie B hB (0 : DPAlg n) = 0 := by
  apply Stage19Lie.ext
  exact Submodule.Quotient.mk_zero (constSubmodule n)

@[simp] lemma mkLie_add (f g : DPAlg n) :
    mkLie B hB (f + g) = mkLie B hB f + mkLie B hB g := by
  apply Stage19Lie.ext
  exact Submodule.Quotient.mk_add (constSubmodule n)

@[simp] lemma mkLie_smul (c : ZMod 2) (f : DPAlg n) :
    mkLie B hB (c • f) = c • mkLie B hB f := by
  apply Stage19Lie.ext
  exact Submodule.Quotient.mk_smul (constSubmodule n) c f

@[simp] lemma mkLie_finset_sum {ι : Type*} (S : Finset ι) (f : ι → DPAlg n) :
    mkLie B hB (∑ i ∈ S, f i) = ∑ i ∈ S, mkLie B hB (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

@[simp] lemma mkLie_bracket (f g : DPAlg n) :
    ⁅mkLie B hB f, mkLie B hB g⁆ = mkLie B hB (biderivBracket B f g) := rfl

lemma mkLie_eq_zero_iff (f : DPAlg n) :
    mkLie B hB f = 0 ↔ f ∈ constSubmodule n := by
  constructor
  · intro h
    have hq : (Submodule.Quotient.mk f : QuotLie n) = 0 := congrArg Stage19Lie.toQuot h
    exact (Submodule.Quotient.mk_eq_zero (constSubmodule n)).mp hq
  · intro hf
    apply Stage19Lie.ext
    exact (Submodule.Quotient.mk_eq_zero (constSubmodule n)).mpr hf

lemma mkLie_eq_zero_iff_coeff (f : DPAlg n) :
    mkLie B hB f = 0 ↔ ∀ a : MultiIdx n, a ≠ 0 → f.coeff a = 0 := by
  rw [mkLie_eq_zero_iff, mem_constSubmodule_iff_coeff]

lemma mkLie_eq_iff_coeff (f g : DPAlg n) :
    mkLie B hB f = mkLie B hB g ↔ ∀ a : MultiIdx n, a ≠ 0 → f.coeff a = g.coeff a := by
  constructor
  · intro h a ha
    have hsub : mkLie B hB (f - g) = 0 := by
      have : mkLie B hB (f - g) = mkLie B hB f - mkLie B hB g := by
        apply Stage19Lie.ext
        exact Submodule.Quotient.mk_sub (constSubmodule n)
      rw [this, h, sub_self]
    have hc := (mkLie_eq_zero_iff_coeff (f - g)).mp hsub a ha
    rw [sub_coeff] at hc
    exact sub_eq_zero.mp hc
  · intro h
    have hsub : mkLie B hB (f - g) = 0 := by
      rw [mkLie_eq_zero_iff_coeff]
      intro a ha
      rw [sub_coeff, h a ha, sub_self]
    have heq : mkLie B hB f - mkLie B hB g = 0 := by
      have : mkLie B hB (f - g) = mkLie B hB f - mkLie B hB g := by
        apply Stage19Lie.ext
        exact Submodule.Quotient.mk_sub (constSubmodule n)
      rwa [← this]
    exact sub_eq_zero.mp heq

lemma mkLie_basis_ne_zero {a : MultiIdx n} (ha : a ≠ 0) :
    mkLie B hB (basis a) ≠ 0 := by
  intro h
  have hc := (mkLie_eq_zero_iff_coeff (basis a)).mp h a ha
  simp [basis_coeff] at hc

lemma mkLie_surjective : Function.Surjective (mkLie (n := n) B hB) := by
  intro ⟨q⟩
  refine Submodule.Quotient.induction_on _ q fun f => ?_
  exact ⟨f, rfl⟩

/-- Every element of `ZMod 2` that is nonzero equals `1`. -/
lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  match c with
  | ⟨0, _⟩ => exact absurd rfl hc
  | ⟨1, _⟩ => rfl

/-- Every element of `ZMod 2` that is not `1` equals `0`. -/
lemma zmod2_eq_zero_of_ne_one {c : ZMod 2} (hc : c ≠ 1) : c = 0 := by
  match c with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => exact absurd rfl hc

end QuotientAPI

/-! ## Section 1: Standard Multi-Indices and Partial Derivative Evaluations -/

section MultiIdxHelpers

variable {r : ℕ} {n : Fin r → ℕ}

/-- Single-variable divided-power multi-index $m \cdot \mathbf{e}_s$ (monomial $x_s^{(m)}$). -/
def singleIdx (s : Fin r) (m : ℕ) (hm : m < 2 ^ n s) : MultiIdx n :=
  Function.update (0 : MultiIdx n) s ⟨m, hm⟩

@[simp] lemma singleIdx_self (s : Fin r) (m : ℕ) (hm : m < 2 ^ n s) :
    (singleIdx s m hm s).val = m := by
  simp [singleIdx]

@[simp] lemma singleIdx_ne {s t : Fin r} (hts : t ≠ s) (m : ℕ) (hm : m < 2 ^ n s) :
    (singleIdx s m hm t).val = 0 := by
  simp [singleIdx, Function.update_of_ne hts]

lemma singleIdx_zero (s : Fin r) (h0 : 0 < 2 ^ n s) :
    singleIdx (n := n) s 0 h0 = 0 := by
  ext t
  by_cases h : t = s
  · subst h; simp [singleIdx]
  · simp [singleIdx, Function.update_of_ne h]

lemma one_lt_two_pow_of_le {m : ℕ} (hm : 1 ≤ m) : 1 < 2 ^ m := by
  calc 1 < 2 ^ 1 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm

lemma two_lt_two_pow_of_le {m : ℕ} (hm : 2 ≤ m) : 2 < 2 ^ m := by
  calc 2 < 2 ^ 2 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm

lemma three_lt_two_pow_of_le {m : ℕ} (hm : 2 ≤ m) : 3 < 2 ^ m := by
  calc 3 < 2 ^ 2 := by decide
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm

/-- Standard unit multi-index $\mathbf{e}_s$ (monomial $x_s^{(1)}$), valid whenever $n_s \ge 1$. -/
def unitIdx (hn : ∀ s : Fin r, 1 ≤ n s) (s : Fin r) : MultiIdx n :=
  singleIdx s 1 (one_lt_two_pow_of_le (hn s))

@[simp] lemma unitIdx_self (hn : ∀ s : Fin r, 1 ≤ n s) (s : Fin r) :
    (unitIdx hn s s).val = 1 :=
  singleIdx_self s 1 _

@[simp] lemma unitIdx_ne (hn : ∀ s : Fin r, 1 ≤ n s) {s t : Fin r} (hts : t ≠ s) :
    (unitIdx hn s t).val = 0 :=
  singleIdx_ne hts 1 _

lemma unitIdx_ne_zero (hn : ∀ s : Fin r, 1 ≤ n s) (s : Fin r) :
    unitIdx hn s ≠ 0 := by
  intro h
  have hv := congrArg (fun f => (f s).val) h
  simp at hv

lemma unitIdx_injective (hn : ∀ s : Fin r, 1 ≤ n s) :
    Function.Injective (unitIdx hn) := by
  intro s t h
  by_contra hst
  have hv := congrArg (fun f => (f s).val) h
  simp [unitIdx_ne hn hst] at hv

/-- Unique top multi-index $\boldsymbol{\tau} = (2^{n_0} - 1, \dots, 2^{n_{r-1}} - 1)$. -/
def topIdx (n : Fin r → ℕ) : MultiIdx n :=
  fun s => ⟨2 ^ n s - 1, Nat.sub_lt (Nat.two_pow_pos (n s)) Nat.one_pos⟩

@[simp] lemma topIdx_apply (s : Fin r) : (topIdx n s).val = 2 ^ n s - 1 := rfl

lemma topIdx_ne_zero {k : Fin r} (hk : 1 ≤ n k) : topIdx n ≠ 0 := by
  intro h
  have hv := congrArg (fun f => (f k).val) h
  simp only [topIdx_apply, MultiIdx.zero_apply] at hv
  have h1 : 1 < 2 ^ n k := one_lt_two_pow_of_le hk
  omega

/-- $D_j(x_i^{(1)}) = \delta_{ij} \cdot 1$. -/
lemma partialDeriv_unitIdx (hn : ∀ s : Fin r, 1 ≤ n s) (j i : Fin r) :
    partialDeriv j (basis (unitIdx hn i)) = if j = i then (1 : DPAlg n) else 0 := by
  rw [partialDeriv_basis]
  by_cases hji : j = i
  · subst hji
    simp only [unitIdx_self, Nat.zero_lt_one, ite_true]
    change basis _ = basis 0
    congr 1
    ext t
    by_cases ht : t = j
    · subst ht; simp
    · simp [Function.update_of_ne ht, unitIdx_ne hn ht]
  · simp [hji]

/-- $D_j(x_k^{(m+1)}) = \delta_{jk} x_k^{(m)}$. -/
lemma partialDeriv_singleIdx_succ (j k : Fin r) (m : ℕ) (hm : m + 1 < 2 ^ n k) :
    partialDeriv j (basis (singleIdx k (m + 1) hm)) =
      if j = k then basis (singleIdx k m (Nat.lt_of_succ_lt hm)) else 0 := by
  rw [partialDeriv_basis]
  by_cases hjk : j = k
  · subst hjk
    simp only [singleIdx_self, Nat.succ_pos, ite_true]
    congr 1
    ext t
    by_cases ht : t = j
    · subst ht; simp
    · simp [Function.update_of_ne ht, singleIdx_ne ht]
  · simp [hjk]

/-- Mixed cubic multi-index $2 \mathbf{e}_k + \mathbf{e}_t$ for $t \neq k$ ($x_k^{(2)} x_t^{(1)}$). -/
def mixedCubicIdx (hn : ∀ s : Fin r, 1 ≤ n s) (k t : Fin r) (hk : 2 ≤ n k) : MultiIdx n :=
  Function.update (singleIdx k 2 (two_lt_two_pow_of_le hk)) t ⟨1, one_lt_two_pow_of_le (hn t)⟩

lemma partialDeriv_mixedCubicIdx_self (hn : ∀ s : Fin r, 1 ≤ n s)
    {k t : Fin r} (htk : t ≠ k) (hk : 2 ≤ n k) :
    partialDeriv t (basis (mixedCubicIdx hn k t hk)) =
      basis (singleIdx k 2 (two_lt_two_pow_of_le hk)) := by
  rw [partialDeriv_basis]
  have hpos : 0 < (mixedCubicIdx hn k t hk t).val := by
    simp [mixedCubicIdx]
  rw [if_pos hpos]
  congr 1
  ext u
  by_cases hut : u = t
  · subst hut
    simp [mixedCubicIdx, singleIdx_ne htk]
  · simp [mixedCubicIdx, Function.update_of_ne hut]

lemma partialDeriv_mixedCubicIdx_other (hn : ∀ s : Fin r, 1 ≤ n s)
    {k t j : Fin r} (hjk : j ≠ k) (hjt : j ≠ t) (hk : 2 ≤ n k) :
    partialDeriv j (basis (mixedCubicIdx hn k t hk)) = 0 := by
  rw [partialDeriv_basis]
  have hzero : (mixedCubicIdx hn k t hk j).val = 0 := by
    simp [mixedCubicIdx, Function.update_of_ne hjt, singleIdx_ne hjk]
  simp [hzero]

end MultiIdxHelpers

/-! ## Step 1: Inner Realization of All Partial Derivations $D_s$ -/

section Step1

variable {r : ℕ} {n : Fin r → ℕ}

/-- Linear generator $v_s := \sum_{i=0}^{r-1} C_{si}\, x_i^{(1)} \in \mathcal{O}_r(\mathbf{n})$. -/
def innerDerivGen (hn : ∀ s : Fin r, 1 ≤ n s) (C : Matrix (Fin r) (Fin r) (ZMod 2)) (s : Fin r) :
    DPAlg n :=
  ∑ i : Fin r, C s i • basis (unitIdx hn i)

/-- Bracket of any linear form $u = \sum_s \lambda_s x_s^{(1)}$ with an arbitrary $f$:
$[u, f]_B = \sum_j \left(\sum_s \lambda_s B_{sj}\right) D_j(f)$ identically in $\mathcal{O}_r(\mathbf{n})$. -/
theorem biderivBracket_linear_left (hn : ∀ s : Fin r, 1 ≤ n s)
    (B : Matrix (Fin r) (Fin r) (ZMod 2)) (lam : Fin r → ZMod 2) (f : DPAlg n) :
    biderivBracket B (∑ s : Fin r, lam s • basis (unitIdx hn s)) f =
      ∑ j : Fin r, (∑ s : Fin r, lam s * B s j) • partialDeriv j f := by
  unfold biderivBracket
  have hderiv : ∀ p : Fin r,
      partialDeriv p (∑ s : Fin r, lam s • basis (unitIdx hn s)) = lam p • (1 : DPAlg n) := by
    intro p
    rw [partialDeriv_finset_sum]
    simp_rw [partialDeriv_smul, partialDeriv_unitIdx]
    rw [Finset.sum_eq_single p]
    · simp
    · intro s _ hsp; simp [Ne.symm hsp]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  simp_rw [hderiv, smul_mul_assoc', one_mul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm]

/-- **Step 1 (Inner Realization of $D_s$ in $\mathcal{O}_r(\mathbf{n})$)**:
Whenever $C \cdot B = 1$, $[v_s, f]_B = D_s(f)$ holds identically in $\mathcal{O}_r(\mathbf{n})$. -/
theorem biderivBracket_innerDerivGen (hn : ∀ s : Fin r, 1 ≤ n s)
    {B C : Matrix (Fin r) (Fin r) (ZMod 2)} (hCB : C * B = 1) (s : Fin r) (f : DPAlg n) :
    biderivBracket B (innerDerivGen hn C s) f = partialDeriv s f := by
  unfold innerDerivGen
  rw [biderivBracket_linear_left]
  have hcb : ∀ j : Fin r, (∑ i : Fin r, C s i * B i j) = if s = j then 1 else 0 := by
    intro j
    have hEntry : (C * B) s j = (1 : Matrix (Fin r) (Fin r) (ZMod 2)) s j :=
      congrFun (congrFun hCB s) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using hEntry
  simp_rw [hcb]
  rw [Finset.sum_eq_single s]
  · simp
  · intro j _ hjs; simp [Ne.symm hjs]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- **Step 1 (Inner Realization of $D_s$ in $\mathfrak{L}(\mathbf{n}; B)$)**:
$\operatorname{ad}(\bar{v}_s)(\bar{f}) = [\bar{v}_s, \bar{f}]_B = \overline{D_s(f)}$. -/
theorem innerDeriv_bracket_eq (hn : ∀ s : Fin r, 1 ≤ n s)
    {B C : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B) (hCB : C * B = 1)
    (s : Fin r) (f : DPAlg n) :
    ⁅mkLie B hB (innerDerivGen hn C s), mkLie B hB f⁆ = mkLie B hB (partialDeriv s f) := by
  rw [mkLie_bracket, biderivBracket_innerDerivGen hn hCB s f]

/-- Every Lie ideal $I \trianglelefteq \mathfrak{L}(\mathbf{n}; B)$ is closed under every
partial derivation $D_s$ modulo $\mathbb{F}_2 \cdot 1$. -/
theorem partialDeriv_mem_ideal (hn : ∀ s : Fin r, 1 ≤ n s)
    {B C : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B} (hCB : C * B = 1)
    (I : LieIdeal (ZMod 2) (Stage19Lie n B hB)) (s : Fin r) {f : DPAlg n}
    (hf : mkLie B hB f ∈ I) :
    mkLie B hB (partialDeriv s f) ∈ I := by
  rw [← innerDeriv_bracket_eq hn hB hCB s f]
  exact I.lie_mem hf

/-- Iterated adjoint action of $\bar{v}_s$ equals iterated partial derivation $D_s^m$. -/
theorem iterate_ad_innerDerivGen (hn : ∀ s : Fin r, 1 ≤ n s)
    {B C : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B) (hCB : C * B = 1)
    (s : Fin r) (m : ℕ) (f : DPAlg n) :
    (fun x : Stage19Lie n B hB => ⁅mkLie B hB (innerDerivGen hn C s), x⁆)^[m] (mkLie B hB f) =
      mkLie B hB ((partialDeriv s)^[m] f) := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      innerDeriv_bracket_eq hn hB hCB s f, ih]

end Step1

/-! ## Step 2: Degree Descent to a Nonzero Degree-$1$ Element -/

section Step2

variable {r : ℕ} {n : Fin r → ℕ}

/-- Total divided-power degree $|\mathbf{a}| := \sum_{s=0}^{r-1} a_s$. -/
def totalDeg (a : MultiIdx n) : ℕ :=
  ∑ s : Fin r, (a s).val

lemma totalDeg_eq_zero_iff (a : MultiIdx n) : totalDeg a = 0 ↔ a = 0 := by
  unfold totalDeg
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext s
    exact h s (Finset.mem_univ s)
  · intro h s _
    subst h
    rfl

lemma one_le_totalDeg_of_ne_zero {a : MultiIdx n} (ha : a ≠ 0) : 1 ≤ totalDeg a := by
  have hne : totalDeg a ≠ 0 := fun h => ha ((totalDeg_eq_zero_iff a).mp h)
  omega

lemma totalDeg_update_add_one (a : MultiIdx n) (s : Fin r) (hs : (a s).val + 1 < 2 ^ n s) :
    totalDeg (Function.update a s ⟨(a s).val + 1, hs⟩) = totalDeg a + 1 := by
  unfold totalDeg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ (fun t => (a t).val) (Finset.mem_univ s)]
  have hrest : ∑ t ∈ Finset.univ.erase s, (Function.update a s ⟨(a s).val + 1, hs⟩ t).val =
      ∑ t ∈ Finset.univ.erase s, (a t).val := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  rw [hrest, Function.update_self]
  dsimp only
  omega

lemma totalDeg_update_sub_one (a : MultiIdx n) (s : Fin r) (hs : 0 < (a s).val) :
    totalDeg (Function.update a s ⟨(a s).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a s).isLt⟩) + 1 =
      totalDeg a := by
  set a' : MultiIdx n :=
    Function.update a s ⟨(a s).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a s).isLt⟩
  have hlt : (a' s).val + 1 < 2 ^ n s := by
    have : (a' s).val = (a s).val - 1 := by simp [a']
    have := (a s).isLt
    omega
  have ha_eq : Function.update a' s ⟨(a' s).val + 1, hlt⟩ = a := by
    ext t
    by_cases ht : t = s
    · subst ht; simp [a']; omega
    · simp [a', Function.update_of_ne ht]
  have h := totalDeg_update_add_one a' s hlt
  rw [ha_eq] at h
  exact h.symm

/-- Every multi-index of total degree $1$ is a standard unit multi-index $\mathbf{e}_s$. -/
lemma eq_unitIdx_of_totalDeg_eq_one (hn : ∀ s : Fin r, 1 ≤ n s)
    {a : MultiIdx n} (hdeg : totalDeg a = 1) :
    ∃ s : Fin r, a = unitIdx hn s := by
  have hne : a ≠ 0 := by
    intro h; rw [h] at hdeg
    have : totalDeg (0 : MultiIdx n) = 0 := (totalDeg_eq_zero_iff 0).mpr rfl
    omega
  have hex : ∃ s : Fin r, 0 < (a s).val := by
    by_contra hall
    push Not at hall
    apply hne
    ext s
    simp only [MultiIdx.zero_apply]
    have := hall s
    omega
  rcases hex with ⟨s, hs⟩
  refine ⟨s, ?_⟩
  have hsum := Finset.add_sum_erase Finset.univ (fun t => (a t).val) (Finset.mem_univ s)
  have htot : (a s).val + ∑ t ∈ Finset.univ.erase s, (a t).val = 1 := by
    simpa [totalDeg] using hsum.trans hdeg
  have has : (a s).val = 1 := by omega
  have hrest : ∑ t ∈ Finset.univ.erase s, (a t).val = 0 := by omega
  rw [Finset.sum_eq_zero_iff] at hrest
  ext t
  by_cases hts : t = s
  · subst hts; simp [has]
  · simp [unitIdx_ne hn hts, hrest t (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩)]

/-- Non-constant support of $f \in \mathcal{O}_r(\mathbf{n})$. -/
def quotSupport (f : DPAlg n) : Finset (MultiIdx n) :=
  Finset.univ.filter fun a : MultiIdx n => a ≠ 0 ∧ f.coeff a ≠ 0

/-- Quotient degree $\deg(\bar{f}) := \max\{|\mathbf{a}| : \mathbf{a} \neq \mathbf{0},\, f_{\mathbf{a}} \neq 0\}$. -/
def quotDeg (f : DPAlg n) : ℕ :=
  (quotSupport f).sup totalDeg

lemma quotSupport_nonempty_iff {B : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B}
    (f : DPAlg n) :
    (quotSupport f).Nonempty ↔ mkLie B hB f ≠ 0 := by
  rw [ne_eq, mkLie_eq_zero_iff_coeff]
  simp only [quotSupport, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, hfa⟩ hall
    exact hfa (hall a ha)
  · intro hnot
    by_contra hall
    push Not at hall
    exact hnot hall

lemma one_le_quotDeg {B : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B}
    {f : DPAlg n} (hf : mkLie B hB f ≠ 0) :
    1 ≤ quotDeg f := by
  have hne := (quotSupport_nonempty_iff (B := B) (hB := hB) f).mpr hf
  rcases hne with ⟨a, ha⟩
  have hmem := Finset.mem_filter.mp ha
  have h1 : 1 ≤ totalDeg a := one_le_totalDeg_of_ne_zero hmem.2.1
  have hle : totalDeg a ≤ quotDeg f := Finset.le_sup (f := totalDeg) ha
  omega

/-- Applying $D_s$ lowers the quotient degree strictly when $f$ has a maximal-degree term
with $a_s \ge 1$, while keeping the result nonzero modulo constants when $\deg(\bar{f}) \ge 2$. -/
lemma degree_descent_step {B : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B}
    {f : DPAlg n} (hf : mkLie B hB f ≠ 0) (hdeg : 2 ≤ quotDeg f) :
    ∃ s : Fin r, mkLie B hB (partialDeriv s f) ≠ 0 ∧ quotDeg (partialDeriv s f) < quotDeg f := by
  have hne := (quotSupport_nonempty_iff (B := B) (hB := hB) f).mpr hf
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_mem_eq_sup (quotSupport f) hne totalDeg
  have ha_prop := (Finset.mem_filter.mp ha_mem).2
  have ha_ne : a ≠ 0 := ha_prop.1
  have ha_coeff : f.coeff a ≠ 0 := ha_prop.2
  have ha_deg : 2 ≤ totalDeg a := by rw [← ha_max]; exact hdeg
  have hex : ∃ s : Fin r, 0 < (a s).val := by
    by_contra hall
    push Not at hall
    apply ha_ne
    ext s; simp only [MultiIdx.zero_apply]; have := hall s; omega
  rcases hex with ⟨s, hs⟩
  refine ⟨s, ?_, ?_⟩
  · -- Nonzero in quotient: a' = a - e_s has degree ≥ 1 and nonzero coefficient in D_s(f)
    set a' : MultiIdx n :=
      Function.update a s ⟨(a s).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (a s).isLt⟩
    have ha'_deg : totalDeg a' + 1 = totalDeg a := totalDeg_update_sub_one a s hs
    have ha'_ne : a' ≠ 0 := by
      intro h0
      have hdeg0 : totalDeg a' = 0 := (totalDeg_eq_zero_iff a').mpr h0
      omega
    have hlt : (a' s).val + 1 < 2 ^ n s := by
      have : (a' s).val = (a s).val - 1 := by simp [a']
      have := (a s).isLt
      omega
    have hupd : Function.update a' s ⟨(a' s).val + 1, hlt⟩ = a := by
      ext t
      by_cases ht : t = s
      · subst ht; simp [a']; omega
      · simp [a', Function.update_of_ne ht]
    have hcoeff_ne : (partialDeriv s f).coeff a' ≠ 0 := by
      rw [partialDeriv_coeff, dif_pos hlt, hupd]
      exact ha_coeff
    intro hzero
    exact hcoeff_ne ((mkLie_eq_zero_iff_coeff (partialDeriv s f)).mp hzero a' ha'_ne)
  · -- Strictly smaller quotient degree
    have hle : quotDeg (partialDeriv s f) ≤ quotDeg f - 1 := by
      unfold quotDeg
      rw [Finset.sup_le_iff]
      intro c hc
      have hc_coeff : (partialDeriv s f).coeff c ≠ 0 := (Finset.mem_filter.mp hc).2.2
      rw [partialDeriv_coeff] at hc_coeff
      by_cases hlt : (c s).val + 1 < 2 ^ n s
      · rw [dif_pos hlt] at hc_coeff
        set c' : MultiIdx n := Function.update c s ⟨(c s).val + 1, hlt⟩
        have hc'_ne : c' ≠ 0 := by
          intro h0
          have hv := congrArg (fun g => (g s).val) h0
          simp [c'] at hv
        have hc'_mem : c' ∈ quotSupport f :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'_ne, hc_coeff⟩
        have hc'_le : totalDeg c' ≤ (quotSupport f).sup totalDeg :=
          Finset.le_sup (f := totalDeg) hc'_mem
        have hc'_deg : totalDeg c' = totalDeg c + 1 := totalDeg_update_add_one c s hlt
        omega
      · rw [dif_neg hlt] at hc_coeff
        exact absurd rfl hc_coeff
    omega

/-- **Step 2 (Degree Descent)**: Every nonzero Lie ideal $I \trianglelefteq \mathfrak{L}(\mathbf{n}; B)$
contains a nonzero linear form $u = \sum_{s=0}^{r-1} \lambda_s x_s^{(1)}$ ($\boldsymbol{\lambda} \neq \mathbf{0}$). -/
theorem exists_linear_mem_ideal (hn : ∀ s : Fin r, 1 ≤ n s)
    {B C : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B} (hCB : C * B = 1)
    (I : LieIdeal (ZMod 2) (Stage19Lie n B hB)) (hI : I ≠ ⊥) :
    ∃ lam : Fin r → ZMod 2, lam ≠ 0 ∧
      mkLie B hB (∑ s : Fin r, lam s • basis (unitIdx hn s)) ∈ I := by
  -- Extract a nonzero element of I
  have hex_x : ∃ x : Stage19Lie n B hB, x ∈ I ∧ x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hI
    ext x
    simp only [LieSubmodule.mem_bot]
    exact ⟨fun hx => hall x hx, fun hx => hx ▸ I.zero_mem⟩
  rcases hex_x with ⟨x, hxI, hxne⟩
  rcases mkLie_surjective (B := B) (hB := hB) x with ⟨f₀, rfl⟩
  -- Strong induction on quotDeg f to reach degree 1
  have hdesc : ∀ d : ℕ, ∀ f : DPAlg n,
      quotDeg f = d → mkLie B hB f ∈ I → mkLie B hB f ≠ 0 →
      ∃ g : DPAlg n, mkLie B hB g ∈ I ∧ mkLie B hB g ≠ 0 ∧ quotDeg g = 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro f hd hfI hfne
      have h1 : 1 ≤ d := hd ▸ one_le_quotDeg hfne
      by_cases h1eq : d = 1
      · exact ⟨f, hfI, hfne, hd.trans h1eq⟩
      · have h2 : 2 ≤ quotDeg f := by omega
        rcases degree_descent_step hfne h2 with ⟨s, hne', hlt'⟩
        have hmem' : mkLie B hB (partialDeriv s f) ∈ I :=
          partialDeriv_mem_ideal hn hCB I s hfI
        exact ih (quotDeg (partialDeriv s f)) (hd ▸ hlt') (partialDeriv s f) rfl hmem' hne'
  obtain ⟨g, hgI, hgne, hgdeg⟩ := hdesc (quotDeg f₀) f₀ rfl hxI hxne
  let lam : Fin r → ZMod 2 := fun s => g.coeff (unitIdx hn s)
  have heq : mkLie B hB (∑ s : Fin r, lam s • basis (unitIdx hn s)) = mkLie B hB g := by
    rw [mkLie_eq_iff_coeff]
    intro a ha
    rw [finset_sum_coeff]
    simp_rw [smul_coeff, basis_coeff]
    by_cases h1 : totalDeg a = 1
    · rcases eq_unitIdx_of_totalDeg_eq_one hn h1 with ⟨s0, rfl⟩
      rw [Finset.sum_eq_single s0]
      · simp [lam]
      · intro s _ hsne
        have hne_idx : unitIdx hn s0 ≠ unitIdx hn s :=
          fun h => hsne (unitIdx_injective hn h).symm
        simp [hne_idx]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · have h2 : 2 ≤ totalDeg a := by
        have := one_le_totalDeg_of_ne_zero ha
        omega
      have hga : g.coeff a = 0 := by
        by_contra hne
        have hmem : a ∈ quotSupport g :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, hne⟩
        have hle : totalDeg a ≤ quotDeg g := Finset.le_sup (f := totalDeg) hmem
        omega
      rw [hga]
      apply Finset.sum_eq_zero
      intro s _
      have hne_idx : a ≠ unitIdx hn s := by
        intro heq_idx
        subst heq_idx
        have hdeg_u : totalDeg (unitIdx hn s) = 1 := by
          unfold totalDeg
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ hts; simp [unitIdx_ne hn hts]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        omega
      simp [hne_idx]
  refine ⟨lam, ?_, ?_⟩
  · intro hlam0
    apply hgne
    rw [← heq, hlam0]
    simp
  · rwa [heq]

end Step2

/-! ## Step 3: Capturing the Quadratic Generator $x_k^{(2)} \in I$ -/

section Step3

variable {r : ℕ} {n : Fin r → ℕ}

/-- Under (H1) ($C \cdot B = 1$) and symmetry ($B^T = B$), the row vector $\mu = \lambda B$ is
nonzero whenever $\lambda \neq 0$. -/
lemma vecMul_ne_zero_of_left_inv {B C : Matrix (Fin r) (Fin r) (ZMod 2)}
    (hB : B.transpose = B) (hCB : C * B = 1) {lam : Fin r → ZMod 2} (hlam : lam ≠ 0) :
    ∃ t : Fin r, (∑ s : Fin r, lam s * B s t) ≠ 0 := by
  by_contra hall
  push Not at hall
  apply hlam
  ext i
  have hzero : (∑ j : Fin r, (∑ s : Fin r, lam s * B s j) * C i j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hall j, zero_mul]
  have hcalc : (∑ j : Fin r, (∑ s : Fin r, lam s * B s j) * C i j) = lam i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin r,
        (∑ j : Fin r, lam s * B s j * C i j) = lam s * (C * B) i s := by
      intro s
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [symm_mat_apply hB s j]
      ring
    simp_rw [hinner, hCB, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro s _ hsi; simp [Ne.symm hsi]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hcalc] at hzero
  exact hzero

/-- **Step 3 (Quadratic Capture)**: Under (H1) and (H2), every nonzero ideal $I$ contains
$x_k^{(2)}$ where $B_{kk} = 1$ and $n_k \ge 2$. -/
theorem quad_mem_ideal (hn : ∀ s : Fin r, 1 ≤ n s)
    {B C : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B} (hCB : C * B = 1)
    {k : Fin r} (hk : 2 ≤ n k)
    (I : LieIdeal (ZMod 2) (Stage19Lie n B hB)) (hI : I ≠ ⊥) :
    mkLie B hB (basis (singleIdx k 2 (two_lt_two_pow_of_le hk))) ∈ I := by
  obtain ⟨lam, hlam, huI⟩ := exists_linear_mem_ideal hn hCB I hI
  let u : DPAlg n := ∑ s : Fin r, lam s • basis (unitIdx hn s)
  let mu : Fin r → ZMod 2 := fun j => ∑ s : Fin r, lam s * B s j
  have hmu_ne : ∃ t : Fin r, mu t ≠ 0 := vecMul_ne_zero_of_left_inv hB hCB hlam
  -- Helper: for any g, [u, g]_B = ∑ j, mu j • D_j(g) lies in I
  have hbr_mem : ∀ g : DPAlg n, mkLie B hB (∑ j : Fin r, mu j • partialDeriv j g) ∈ I := by
    intro g
    have hbr : biderivBracket B u g = ∑ j : Fin r, mu j • partialDeriv j g :=
      biderivBracket_linear_left hn B lam g
    rw [← hbr, ← mkLie_bracket]
    exact lie_mem_left (ZMod 2) (Stage19Lie n B hB) I (mkLie B hB u) (mkLie B hB g) huI
  by_cases hmuk : mu k = 1
  · -- Case 3a (μ_k = 1): bracket u with g = x_k^{(3)}
    let g3 : DPAlg n := basis (singleIdx k 3 (three_lt_two_pow_of_le hk))
    have hcalc : (∑ j : Fin r, mu j • partialDeriv j g3) =
        basis (singleIdx k 2 (two_lt_two_pow_of_le hk)) := by
      rw [Finset.sum_eq_single k]
      · simp only [g3, partialDeriv_singleIdx_succ k k 2 (three_lt_two_pow_of_le hk),
          ite_true, hmuk, one_smul]
      · intro j _ hjk
        simp [g3, partialDeriv_singleIdx_succ j k 2 (three_lt_two_pow_of_le hk), hjk]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    simpa only [hcalc] using hbr_mem g3
  · -- Case 3b (μ_k = 0): pick t ≠ k with μ_t = 1 and bracket u with g = x_k^{(2)} x_t^{(1)}
    have hmuk0 : mu k = 0 := zmod2_eq_zero_of_ne_one hmuk
    rcases hmu_ne with ⟨t, hmut_ne⟩
    have hmut1 : mu t = 1 := zmod2_eq_one_of_ne_zero hmut_ne
    have htk : t ≠ k := by
      intro heq
      rw [heq, hmuk0] at hmut1
      exact absurd hmut1 (by decide)
    let gm : DPAlg n := basis (mixedCubicIdx hn k t hk)
    have hcalc : (∑ j : Fin r, mu j • partialDeriv j gm) =
        basis (singleIdx k 2 (two_lt_two_pow_of_le hk)) := by
      rw [Finset.sum_eq_single t]
      · simp only [gm, partialDeriv_mixedCubicIdx_self hn htk hk, hmut1, one_smul]
      · intro j _ hjt
        by_cases hjk : j = k
        · subst hjk; simp [hmuk0]
        · simp [gm, partialDeriv_mixedCubicIdx_other hn hjk hjt hk]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    simpa only [hcalc] using hbr_mem gm

end Step3

/-! ## Step 4: Capturing the Top Monomial $x^{(\boldsymbol{\tau})} \in I$ -/

section Step4

variable {r : ℕ} {n : Fin r → ℕ}

/-- Bitwise AND with `1` extracts parity: `1 &&& m = m % 2`. -/
lemma one_and_eq_mod_two (m : ℕ) : 1 &&& m = m % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm with h | h <;> simp [h]
  | succ k =>
    rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have h1 : (1 : ℕ) / 2 = 0 := by decide
    have h2 : (m % 2) / 2 = 0 := by omega
    rw [h1, h2, Nat.zero_testBit, Bool.false_and]

/-- For $m \ge 1$, `1 &&& (2^m - 1) = 1` (since bit $0$ of $2^m - 1$ is $1$). -/
lemma one_and_two_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    1 &&& (2 ^ m - 1) = 1 := by
  rw [one_and_eq_mod_two]
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hpos : 0 < q := by
    have : 1 < 2 ^ m := one_lt_two_pow_of_le hm
    omega
  omega

/-- For $m \ge 2$, `1 &&& (2^m - 2) = 0` (since bit $0$ of $2^m - 2$ is $0$). -/
lemma one_and_two_pow_sub_two {m : ℕ} (hm : 2 ≤ m) :
    1 &&& (2 ^ m - 2) = 0 := by
  rw [one_and_eq_mod_two]
  have hdvd : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hge : 2 ≤ q := by
    have : 2 < 2 ^ m := two_lt_two_pow_of_le hm
    omega
  omega

/-- **Step 4 (Exact Top-Monomial Bracket Identity)**:
Whenever $B_{kk} = 1$ and $n_k \ge 2$,
$[x_k^{(2)}, x^{(\boldsymbol{\tau})}]_B = x^{(\boldsymbol{\tau})}$ identically in $\mathcal{O}_r(\mathbf{n})$. -/
theorem biderivBracket_quad_top (hn : ∀ s : Fin r, 1 ≤ n s)
    (B : Matrix (Fin r) (Fin r) (ZMod 2)) {k : Fin r} (hBkk : B k k = 1) (hk : 2 ≤ n k) :
    biderivBracket B (basis (singleIdx k 2 (two_lt_two_pow_of_le hk))) (basis (topIdx n)) =
      basis (topIdx n) := by
  unfold biderivBracket
  have hleft : ∀ i : Fin r,
      partialDeriv i (basis (singleIdx k 2 (two_lt_two_pow_of_le hk))) =
        if i = k then basis (singleIdx k 1 (one_lt_two_pow_of_le (hn k))) else 0 :=
    fun i => partialDeriv_singleIdx_succ i k 1 (two_lt_two_pow_of_le hk)
  simp_rw [hleft]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true]
    rw [Finset.sum_eq_single k]
    · -- j = k: 1 &&& (2^{n_k} - 2) = 0, so product is basis (topIdx n)
      rw [hBkk, one_smul, partialDeriv_basis]
      have hpos : 0 < (topIdx n k).val := by
        have := one_lt_two_pow_of_le (hn k); simp; omega
      rw [if_pos hpos, basis_mul]
      set τk : MultiIdx n :=
        Function.update (topIdx n) k
          ⟨(topIdx n k).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (topIdx n k).isLt⟩
      have hdisj : DisjointIdx (singleIdx k 1 (one_lt_two_pow_of_le (hn k))) τk := by
        intro s
        by_cases hsk : s = k
        · subst hsk
          simp only [singleIdx_self, τk, Function.update_self, topIdx_apply]
          have hsub : 2 ^ n s - 1 - 1 = 2 ^ n s - 2 := by omega
          rw [hsub]
          exact one_and_two_pow_sub_two hk
        · simp [singleIdx_ne hsk]
      rw [if_pos hdisj]
      congr 1
      ext s
      by_cases hsk : s = k
      · subst hsk
        simp only [orIdx_val, singleIdx_self, τk, Function.update_self, topIdx_apply]
        have hsub : 2 ^ n s - 1 - 1 = 2 ^ n s - 2 := by omega
        rw [hsub, ← nat_add_eq_or_of_and_eq_zero 1 (2 ^ n s - 2) (one_and_two_pow_sub_two hk)]
        have := two_lt_two_pow_of_le hk
        omega
      · simp [orIdx_val, singleIdx_ne hsk, τk, Function.update_of_ne hsk]
    · -- j ≠ k: 1 &&& (2^{n_k} - 1) = 1 ≠ 0, so product vanishes
      intro j _ hjk
      rw [partialDeriv_basis]
      have hpos : 0 < (topIdx n j).val := by
        have := one_lt_two_pow_of_le (hn j); simp only [topIdx_apply]; omega
      rw [if_pos hpos, basis_mul]
      set τj : MultiIdx n :=
        Function.update (topIdx n) j
          ⟨(topIdx n j).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (topIdx n j).isLt⟩
      have hndisj : ¬ DisjointIdx (singleIdx k 1 (one_lt_two_pow_of_le (hn k))) τj := by
        intro hd
        have hdk := hd k
        simp only [singleIdx_self, τj, Function.update_of_ne (Ne.symm hjk), topIdx_apply] at hdk
        rw [one_and_two_pow_sub_one (hn k)] at hdk
        exact absurd hdk (by decide)
      rw [if_neg hndisj, smul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · intro i _ hik
    simp [hik]
  · intro habs; exact absurd (Finset.mem_univ _) habs

/-- **Step 4 (Top-Monomial Capture in $I$)**: Every nonzero ideal $I$ contains $x^{(\boldsymbol{\tau})}$. -/
theorem top_mem_ideal (hn : ∀ s : Fin r, 1 ≤ n s)
    {B C : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B} (hCB : C * B = 1)
    {k : Fin r} (hBkk : B k k = 1) (hk : 2 ≤ n k)
    (I : LieIdeal (ZMod 2) (Stage19Lie n B hB)) (hI : I ≠ ⊥) :
    mkLie B hB (basis (topIdx n)) ∈ I := by
  have hquad := quad_mem_ideal hn hCB hk I hI
  rw [← biderivBracket_quad_top hn B hBkk hk, ← mkLie_bracket]
  exact lie_mem_left (ZMod 2) (Stage19Lie n B hB) I
    (mkLie B hB (basis (singleIdx k 2 (two_lt_two_pow_of_le hk))))
    (mkLie B hB (basis (topIdx n))) hquad

end Step4

/-! ## Step 5: Full Basis Generation and Theorem 1.4 (`thm:stage19_simplicity_general`) -/

section Step5

variable {r : ℕ} {n : Fin r → ℕ}

/-- Distance from a multi-index $\mathbf{a}$ up to the top multi-index $\boldsymbol{\tau}$:
$\sum_{s=0}^{r-1} (\tau_s - a_s)$. -/
def topGap (a : MultiIdx n) : ℕ :=
  ∑ s : Fin r, ((topIdx n s).val - (a s).val)

lemma topGap_eq_zero_iff (a : MultiIdx n) : topGap a = 0 ↔ a = topIdx n := by
  unfold topGap
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    ext s
    have hs := h s (Finset.mem_univ s)
    have hlt : (a s).val < 2 ^ n s := (a s).isLt
    simp only [topIdx_apply] at hs ⊢
    omega
  · intro h s _
    subst h
    exact Nat.sub_self _

/-- Every basis monomial $x^{(\mathbf{a})}$ belongs to $I$ once $x^{(\boldsymbol{\tau})} \in I$
and $I$ is invariant under all partial derivations $D_s$. -/
theorem basis_mem_ideal_of_top_mem (hn : ∀ s : Fin r, 1 ≤ n s)
    {B C : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B} (hCB : C * B = 1)
    (I : LieIdeal (ZMod 2) (Stage19Lie n B hB))
    (htop : mkLie B hB (basis (topIdx n)) ∈ I) (a : MultiIdx n) :
    mkLie B hB (basis a) ∈ I := by
  suffices h : ∀ d : ℕ, ∀ a : MultiIdx n, topGap a = d → mkLie B hB (basis a) ∈ I from
    h (topGap a) a rfl
  intro d
  induction d with
  | zero =>
    intro a ha
    have heq : a = topIdx n := (topGap_eq_zero_iff a).mp ha
    subst heq
    exact htop
  | succ d ih =>
    intro a ha
    have hne : a ≠ topIdx n := by
      intro h0
      have := (topGap_eq_zero_iff a).mpr h0
      omega
    have hex : ∃ s : Fin r, (a s).val < (topIdx n s).val := by
      by_contra hall
      push Not at hall
      apply hne
      ext s
      have hge := hall s
      have hlt := (a s).isLt
      simp only [topIdx_apply] at hge ⊢
      omega
    rcases hex with ⟨s, hs⟩
    have hlt_succ : (a s).val + 1 < 2 ^ n s := by
      simp only [topIdx_apply] at hs
      have hpos := Nat.two_pow_pos (n s)
      omega
    set b : MultiIdx n := Function.update a s ⟨(a s).val + 1, hlt_succ⟩
    have hgap_b : topGap b = d := by
      have hsum_a := Finset.add_sum_erase Finset.univ
        (fun t => (topIdx n t).val - (a t).val) (Finset.mem_univ s)
      have hsum_b := Finset.add_sum_erase Finset.univ
        (fun t => (topIdx n t).val - (b t).val) (Finset.mem_univ s)
      have hrest : ∑ t ∈ Finset.univ.erase s, ((topIdx n t).val - (b t).val) =
          ∑ t ∈ Finset.univ.erase s, ((topIdx n t).val - (a t).val) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        simp [b, Function.update_of_ne (Finset.ne_of_mem_erase ht)]
      have hbs : (b s).val = (a s).val + 1 := by simp [b]
      unfold topGap at ha ⊢
      omega
    have hb_mem : mkLie B hB (basis b) ∈ I := ih b hgap_b
    have hderiv : partialDeriv s (basis b) = basis a := by
      rw [partialDeriv_basis]
      have hb_pos : 0 < (b s).val := by simp [b]
      rw [if_pos hb_pos]
      congr 1
      ext t
      by_cases ht : t = s
      · subst ht; simp [b]
      · simp [b, Function.update_of_ne ht]
    rw [← hderiv]
    exact partialDeriv_mem_ideal hn hCB I s hb_mem

/-- **Step 5 (Ideal Maximality)**: Under (H1) and (H2), every nonzero Lie ideal
$I \trianglelefteq \mathfrak{L}(\mathbf{n}; B)$ equals $\top$. -/
theorem ideal_eq_top_of_ne_bot (hn : ∀ s : Fin r, 1 ≤ n s)
    {B : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B}
    (hH1 : ∃ C : Matrix (Fin r) (Fin r) (ZMod 2), C * B = 1)
    (hH2 : ∃ k : Fin r, B k k = 1 ∧ 2 ≤ n k)
    (I : LieIdeal (ZMod 2) (Stage19Lie n B hB)) (hI : I ≠ ⊥) :
    I = ⊤ := by
  rcases hH1 with ⟨C, hCB⟩
  rcases hH2 with ⟨k, hBkk, hk⟩
  have htop : mkLie B hB (basis (topIdx n)) ∈ I :=
    top_mem_ideal hn hCB hBkk hk I hI
  rw [eq_top_iff]
  intro x _
  rcases mkLie_surjective (B := B) (hB := hB) x with ⟨f, rfl⟩
  rw [eq_sum_basis f, mkLie_finset_sum]
  refine Submodule.sum_mem I.toSubmodule fun a _ => ?_
  rw [mkLie_smul]
  exact Submodule.smul_mem I.toSubmodule (f.coeff a)
    (basis_mem_ideal_of_top_mem hn hCB I htop a)

/-- Non-abelianness of $\mathfrak{L}(\mathbf{n}; B)$ under (H2):
$[x_k^{(2)}, x^{(\boldsymbol{\tau})}]_B = x^{(\boldsymbol{\tau})} \neq 0$. -/
theorem not_isLieAbelian (hn : ∀ s : Fin r, 1 ≤ n s)
    {B : Matrix (Fin r) (Fin r) (ZMod 2)} {hB : B.transpose = B}
    (hH2 : ∃ k : Fin r, B k k = 1 ∧ 2 ≤ n k) :
    ¬ IsLieAbelian (Stage19Lie n B hB) := by
  rcases hH2 with ⟨k, hBkk, hk⟩
  intro hab
  have hbr : ⁅mkLie B hB (basis (singleIdx k 2 (two_lt_two_pow_of_le hk))),
      mkLie B hB (basis (topIdx n))⁆ = 0 :=
    hab.trivial _ _
  rw [mkLie_bracket, biderivBracket_quad_top hn B hBkk hk] at hbr
  exact mkLie_basis_ne_zero (topIdx_ne_zero (hn k)) hbr

/-- **Theorem 1.4 (`thm:stage19_simplicity_general`, Simplicity)**:
Under hypotheses (H1) ($\exists C, C \cdot B = 1$) and (H2) ($\exists k, B_{kk} = 1 \land n_k \ge 2$),
$\mathfrak{L}(\mathbf{n}; B) = \mathcal{O}_r(\mathbf{n}) / (\mathbb{F}_2 \cdot 1)$
is a **simple** Lie algebra over $\mathbb{F}_2$. -/
theorem stage19_isSimple (hn : ∀ s : Fin r, 1 ≤ n s)
    {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (hH1 : ∃ C : Matrix (Fin r) (Fin r) (ZMod 2), C * B = 1)
    (hH2 : ∃ k : Fin r, B k k = 1 ∧ 2 ≤ n k) :
    LieAlgebra.IsSimple (ZMod 2) (Stage19Lie n B hB) where
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · exact Or.inr (ideal_eq_top_of_ne_bot hn hH1 hH2 I hI)
  non_abelian := not_isLieAbelian hn hH2

/-- **Theorem 1.4 (Trivial Center)**: $Z(\mathfrak{L}(\mathbf{n}; B)) = \{0\}$. -/
theorem stage19_center_eq_bot (hn : ∀ s : Fin r, 1 ≤ n s)
    {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (hH1 : ∃ C : Matrix (Fin r) (Fin r) (ZMod 2), C * B = 1)
    (hH2 : ∃ k : Fin r, B k k = 1 ∧ 2 ≤ n k) :
    LieAlgebra.center (ZMod 2) (Stage19Lie n B hB) = ⊥ := by
  have hS := stage19_isSimple hn hB hH1 hH2
  refine (hS.eq_bot_or_eq_top (LieAlgebra.center (ZMod 2) (Stage19Lie n B hB))).resolve_right ?_
  intro htop
  exact hS.non_abelian ((LieAlgebra.isLieAbelian_iff_center_eq_top (ZMod 2) _).mpr htop)

/-- **Theorem 1.4 (Perfect Derived Subalgebra)**:
$[\mathfrak{L}(\mathbf{n}; B), \mathfrak{L}(\mathbf{n}; B)]_B = \mathfrak{L}(\mathbf{n}; B)$. -/
theorem stage19_derivedSeries_one_eq_top (hn : ∀ s : Fin r, 1 ≤ n s)
    {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (hH1 : ∃ C : Matrix (Fin r) (Fin r) (ZMod 2), C * B = 1)
    (hH2 : ∃ k : Fin r, B k k = 1 ∧ 2 ≤ n k) :
    LieAlgebra.derivedSeries (ZMod 2) (Stage19Lie n B hB) 1 = ⊤ := by
  have hS := stage19_isSimple hn hB hH1 hH2
  refine (hS.eq_bot_or_eq_top
    (LieAlgebra.derivedSeries (ZMod 2) (Stage19Lie n B hB) 1)).resolve_left ?_
  intro hbot
  have hab_top : IsLieAbelian (⊤ : LieIdeal (ZMod 2) (Stage19Lie n B hB)) :=
    (LieSubmodule.lie_abelian_iff_lie_self_eq_bot _).mpr hbot
  have hab : IsLieAbelian (Stage19Lie n B hB) :=
    (lie_abelian_iff_equiv_lie_abelian LieIdeal.topEquiv).mp hab_top
  exact hS.non_abelian hab

/-- **Theorem 1.4 (Bundled Statement)**:
$\mathfrak{L}(\mathbf{n}; B)$ is simple, has trivial center $Z(\mathfrak{L}) = \bot$,
and is perfect ($[\mathfrak{L}, \mathfrak{L}]_B = \top$). -/
theorem theorem_1_4_simplicity (hn : ∀ s : Fin r, 1 ≤ n s)
    {B : Matrix (Fin r) (Fin r) (ZMod 2)} (hB : B.transpose = B)
    (hH1 : ∃ C : Matrix (Fin r) (Fin r) (ZMod 2), C * B = 1)
    (hH2 : ∃ k : Fin r, B k k = 1 ∧ 2 ≤ n k) :
    LieAlgebra.IsSimple (ZMod 2) (Stage19Lie n B hB) ∧
    LieAlgebra.center (ZMod 2) (Stage19Lie n B hB) = ⊥ ∧
    LieAlgebra.derivedSeries (ZMod 2) (Stage19Lie n B hB) 1 = ⊤ :=
  ⟨stage19_isSimple hn hB hH1 hH2,
   stage19_center_eq_bot hn hB hH1 hH2,
   stage19_derivedSeries_one_eq_top hn hB hH1 hH2⟩

end Step5

/-! ## Corollary 1.5: Unconditional Simplicity of the Four Stage-19 Infinite Families -/

section Corollary1_5

/-- Matrix $B$ for `ShallowOrth`: $D_0 \wedge D_1 + D_1 \odot D_1$. -/
def matShallowOrth : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![0, 1; 1, 1]

lemma matShallowOrth_symm : matShallowOrth.transpose = matShallowOrth := by
  decide

/-- Matrix $B$ for `Decoupled`: $D_0 \odot D_0 + D_1 \wedge D_2$. -/
def matDecoupled : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 0, 0; 0, 0, 1; 0, 1, 0]

lemma matDecoupled_symm : matDecoupled.transpose = matDecoupled := by
  decide

/-- Matrix $B$ for `Coupled`: $D_0 \odot D_0 + D_0 \wedge D_2 + D_1 \odot D_1$. -/
def matCoupled : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 0, 1; 0, 1, 0; 1, 0, 0]

lemma matCoupled_symm : matCoupled.transpose = matCoupled := by
  decide

/-- Matrix $B$ for `ChainDet1`: $D_0 \odot D_0 + D_0 \wedge D_1 + D_1 \wedge D_2$. -/
def matChainDet1 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, 1, 0; 1, 0, 1; 0, 1, 0]

lemma matChainDet1_symm : matChainDet1.transpose = matChainDet1 := by
  decide

/-- **Corollary 1.5(1)**: `ShallowOrth` with heights $(m - 2, 2)$ is unconditionally simple
for all $m \ge 5$ (indeed all $m \ge 3$). -/
theorem shallowOrth_isSimple (m : ℕ) (hm : 5 ≤ m) :
    LieAlgebra.IsSimple (ZMod 2) (Stage19Lie ![m - 2, 2] matShallowOrth matShallowOrth_symm) := by
  apply stage19_isSimple
  · intro s; fin_cases s <;> dsimp <;> omega
  · exact ⟨!![1, 1; 1, 0], by decide⟩
  · exact ⟨1, by decide, by dsimp; omega⟩

/-- **Corollary 1.5(2)**: `Decoupled` with heights $(m - 2, 1, 1)$ is unconditionally simple
for all $m \ge 5$ (indeed all $m \ge 4$). -/
theorem decoupled_isSimple (m : ℕ) (hm : 5 ≤ m) :
    LieAlgebra.IsSimple (ZMod 2) (Stage19Lie ![m - 2, 1, 1] matDecoupled matDecoupled_symm) := by
  apply stage19_isSimple
  · intro s; fin_cases s <;> dsimp <;> omega
  · exact ⟨matDecoupled, by decide⟩
  · exact ⟨0, by decide, by dsimp; omega⟩

/-- **Corollary 1.5(3)**: `Coupled` with heights $(m - 3, 2, 1)$ is unconditionally simple
for all $m \ge 5$. -/
theorem coupled_isSimple (m : ℕ) (hm : 5 ≤ m) :
    LieAlgebra.IsSimple (ZMod 2) (Stage19Lie ![m - 3, 2, 1] matCoupled matCoupled_symm) := by
  apply stage19_isSimple
  · intro s; fin_cases s <;> dsimp <;> omega
  · exact ⟨!![0, 0, 1; 0, 1, 0; 1, 0, 1], by decide⟩
  · exact ⟨0, by decide, by dsimp; omega⟩

/-- **Corollary 1.5(4)**: `ChainDet1` with heights $(m - 4, 2, 2)$ is unconditionally simple
for all $m \ge 6$. -/
theorem chainDet1_isSimple (m : ℕ) (hm : 6 ≤ m) :
    LieAlgebra.IsSimple (ZMod 2) (Stage19Lie ![m - 4, 2, 2] matChainDet1 matChainDet1_symm) := by
  apply stage19_isSimple
  · intro s; fin_cases s <;> dsimp <;> omega
  · exact ⟨!![1, 0, 1; 0, 0, 1; 1, 1, 1], by decide⟩
  · exact ⟨0, by decide, by dsimp; omega⟩

end Corollary1_5

end Stage19

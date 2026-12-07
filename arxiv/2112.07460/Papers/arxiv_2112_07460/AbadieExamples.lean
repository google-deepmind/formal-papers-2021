module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ewa M. Bednarczuk, Krzysztof W. Leśniewski,
   Krzysztof E. Rutkowski, "Abadie condition for infinite programming problems under Relaxed
   Constant Rank Constraint Qualification Plus", arXiv:2112.07460v5,
   https://arxiv.org/abs/2112.07460. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07460.Counterexamples
public import Papers.arxiv_2112_07460.TangentLinearized
public import TauCeti.Analysis.Normed.Lp.Basis

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Examples of Condition `(H1)`, Abadie CQ, and `RCRCQ+` Failure (`arXiv:2112.07460v5`, §7)

This module formalizes Examples 7.1 and 7.2 and the accompanying PMFCQ remark from Section 7 of
Bednarczuk–Leśniewski–Rutkowski (`arXiv:2112.07460v5`, L2060–2123), together with the boundary
analysis at `d = 0 ∈ Γ_ℱ(0)` documented in `README.md#formalization-notes` (Item 3):

1. **Example 7.1 (`\label{example:assumption:lemma}`, L2061–2092)**:
   For `1 ≤ p < ∞`, `lpStandardBasis p hp : SchauderBasis ℝ ℓ^p(ℕ, ℝ)`, and sequences
   `a, b, c ∈ ℓ^p(ℕ, ℝ)` with `a_i ≤ 0`, `b_i > 0`, `c_{2k} = 0`, and `c_{2k+1} < 0`, the smooth
   quadratic map `ex71Map : ℝ → ℓ^p(ℕ, ℝ)` given by `h_i(x) = a_i x^2 + b_i x + c_i` satisfies:
   - `0 ∈ feasibleSet`, `I(0) = {i : ℕ | Even i}`, and `Γ_ℱ(0) = (-∞, 0]`;
   - `-1 ∈ T_ℱ(0)`, `T_ℱ(0) = (-∞, 0]`, and `HoldsAbadieCQ` at `x₀ = 0`;
   - the `(H1)` remainder inequality along every strictly negative direction `d < 0`;
   - failure of the uniform strict-descent / PMFCQ condition at `x₀ = 0`
     (`0 ∈ cl{Dh_i(0) : i ∈ I(0)}`).
2. **Boundary analysis of Condition `(H1)` at `d = 0` (`README.md#formalization-notes` Item 3)**:
   - `ex71CounterMap : ℝ → ℓ^2(ℕ, ℝ)` (`a_i = 0`, `b_i = 2^{-(i+1)}`, `c_{2k} = 0`,
     `c_{2k+1} = -4^{-(2k+2)}`) satisfies all standing assumptions of Example 7.1, yet
     `¬ HoldsConditionH1 lpTwoBasis ∅ Set.univ ex71CounterMap 0` (refuted at `d = 0`, `r(t) = t^2`);
   - under the uniform odd-index ratio bound `∃ γ > 0, ∀ i, Odd i → c_i ≤ -γ b_i`,
     `HoldsConditionH1` holds on the entire linearized cone `Γ_ℱ(0) = (-∞, 0]`.
3. **Example 7.2 (L2096–2122)**:
   Both for the literal scalar constraint system `ex72Coord : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ`
   (`g_0(x) = -x_0`, `g_1(x) = -x_1`, `g_{k+2}(x) = (k + 3) x_0 x_1`) and for its smooth
   `ℓ^2(ℕ, ℝ)`-rescaled map `ex72Map`:
   - `ℱ = {x | (x_0 = 0 ∧ 0 ≤ x_1) ∨ (0 ≤ x_0 ∧ x_1 = 0)}`;
   - `T_ℱ(0) = {u | 0 ≤ u_0 ∧ 0 ≤ u_1 ∧ u_0 u_1 = 0}` while `Γ_ℱ(0) = {u | 0 ≤ u_0 ∧ 0 ≤ u_1}`,
     so `¬ HoldsAbadieCQ`;
   - `¬ HoldsRCRCQPlus` for every neighborhood `V` (witnessed on `J = {0, 2}`);
   - `HoldsConditionH1` holds at `0` because `ℕ \ I(0, d) ⊆ {0, 1}` is finite for every `d`.

## Source correspondence

Anchored to `atricle_arxiv.tex` (`arXiv:2112.07460v5`):
- Example 7.1 (`\label{example:assumption:lemma}`, L2061–2088) and PMFCQ remark (L2092).
- Example 7.2 (L2096–2122).
-/

public section

namespace Papers.arxiv_2112_07460

noncomputable section

open Filter Function Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology lp

/-! ### 1. Example 7.1: Quadratic `ℓ^p` Map, Abadie CQ, PMFCQ Failure, and `(H1)` at `d = 0` -/

section Example71

/-- Canonical coordinate Schauder basis of `ℓ^p(ℕ, ℝ)` for `1 ≤ p < ∞`. -/
def lpStandardBasis (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) : SchauderBasis ℝ ℓ^p(ℕ, ℝ) :=
  (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp).toSchauderBasis

@[simp]
theorem lpStandardBasis_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (i : ℕ) :
    lpStandardBasis p hp i = lp.single (E := fun _ : ℕ ↦ ℝ) p i 1 := by
  change (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp).toSchauderBasis i = _
  rw [UnconditionalSchauderBasis.coe_toSchauderBasis, lp.unconditionalBasis_apply]

@[simp]
theorem lpStandardBasis_coord_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) (i : ℕ)
    (y : ℓ^p(ℕ, ℝ)) :
    (lpStandardBasis p hp).coord i y = y i := by
  change (lp.unconditionalBasis (ι := ℕ) (𝕜 := ℝ) (p := p) hp).toSchauderBasis.coord i y = _
  rw [UnconditionalSchauderBasis.toSchauderBasis_coord, lp.unconditionalBasis_coord,
    lp.evalCLM_apply]

theorem lpStandardBasis_two_eq : lpStandardBasis 2 (by norm_num) = lpTwoBasis := by rfl

/-- Smooth quadratic map `h : ℝ → ℓ^p(ℕ, ℝ)` with coordinate functions
`h_i(x) = a_i x^2 + b_i x + c_i`. -/
def ex71Map {p : ℝ≥0∞} {a b c : ℕ → ℝ}
    (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p) (x : ℝ) : ℓ^p(ℕ, ℝ) :=
  (x ^ 2) • (⟨a, ha_lp⟩ : ℓ^p(ℕ, ℝ)) + x • (⟨b, hb_lp⟩ : ℓ^p(ℕ, ℝ)) + (⟨c, hc_lp⟩ : ℓ^p(ℕ, ℝ))

theorem ex71Map_def {p : ℝ≥0∞} {a b c : ℕ → ℝ}
    (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p) :
    ex71Map ha_lp hb_lp hc_lp = fun x : ℝ ↦
      (x ^ 2) • (⟨a, ha_lp⟩ : ℓ^p(ℕ, ℝ)) + x • (⟨b, hb_lp⟩ : ℓ^p(ℕ, ℝ)) +
        (⟨c, hc_lp⟩ : ℓ^p(ℕ, ℝ)) := by rfl

@[simp, grind =]
theorem ex71Map_apply {p : ℝ≥0∞} {a b c : ℕ → ℝ}
    (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p) (x : ℝ) (i : ℕ) :
    ex71Map ha_lp hb_lp hc_lp x i = a i * x ^ 2 + b i * x + c i := by
  simp only [ex71Map, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `ex71Map` is `C^∞` smooth on `ℝ` for all `1 ≤ p ≤ ∞`. -/
theorem contDiff_ex71Map {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b c : ℕ → ℝ}
    (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p) :
    ContDiff ℝ ⊤ (ex71Map ha_lp hb_lp hc_lp) :=
  (((contDiff_id.pow 2).smul contDiff_const).add (contDiff_id.smul contDiff_const)).add
    contDiff_const

/-- Explicit Fréchet derivative of `ex71Map` at every `x ∈ ℝ`. -/
theorem hasFDerivAt_ex71Map {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b c : ℕ → ℝ}
    (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p) (x : ℝ) :
    HasFDerivAt (ex71Map ha_lp hb_lp hc_lp)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        ((2 * x) • (⟨a, ha_lp⟩ : ℓ^p(ℕ, ℝ)) + (⟨b, hb_lp⟩ : ℓ^p(ℕ, ℝ)))) x := by
  have h1 := ((hasFDerivAt_id (𝕜 := ℝ) x).pow 2).smul_const (⟨a, ha_lp⟩ : ℓ^p(ℕ, ℝ))
  have h2 := (hasFDerivAt_id (𝕜 := ℝ) x).smul_const (⟨b, hb_lp⟩ : ℓ^p(ℕ, ℝ))
  have h3 := hasFDerivAt_const (𝕜 := ℝ) (⟨c, hc_lp⟩ : ℓ^p(ℕ, ℝ)) x
  refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    add_zero, smul_add, smul_smul, id_eq, nsmul_eq_mul, Nat.cast_ofNat, smul_apply, smul_eq_mul]
  congr 1; congr 1; ring

/-- `ex71Map` is Fréchet differentiable on `ℝ`. -/
theorem differentiable_ex71Map {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b c : ℕ → ℝ}
    (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p) :
    Differentiable ℝ (ex71Map ha_lp hb_lp hc_lp) :=
  fun x ↦ (hasFDerivAt_ex71Map ha_lp hb_lp hc_lp x).differentiableAt

theorem fderiv_ex71Map_zero_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {a b c : ℕ → ℝ}
    (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p) (d : ℝ) :
    fderiv ℝ (ex71Map ha_lp hb_lp hc_lp) 0 d = d • (⟨b, hb_lp⟩ : ℓ^p(ℕ, ℝ)) := by
  rw [(hasFDerivAt_ex71Map ha_lp hb_lp hc_lp 0).fderiv]
  simp

theorem coordConstraint_ex71Map {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) {a b c : ℕ → ℝ}
    (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p) (i : ℕ) (x : ℝ) :
    coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp) i x =
      a i * x ^ 2 + b i * x + c i := by
  rw [coordConstraint_apply, lpStandardBasis_coord_apply, ex71Map_apply]

theorem fderiv_coordConstraint_ex71Map_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (i : ℕ) (d : ℝ) :
    fderiv ℝ (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp) i) 0 d =
      b i * d := by
  rw [fderiv_coordConstraint_apply (lpStandardBasis p hp) i
    (differentiable_ex71Map ha_lp hb_lp hc_lp 0) d,
    fderiv_ex71Map_zero_apply, lpStandardBasis_coord_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, mul_comm]

private lemma ex71_c_nonpos {c : ℕ → ℝ} (hc_even : ∀ i, Even i → c i = 0)
    (hc_odd : ∀ i, Odd i → c i < 0) (i : ℕ) : c i ≤ 0 := by
  rcases Nat.even_or_odd i with he | ho
  · exact (hc_even i he).le
  · exact (hc_odd i ho).le

/-- `x₀ = 0` is feasible for `ex71Map` under the standing sign assumptions on `c`. -/
theorem zero_mem_feasibleSet_ex71Map {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (hc_even : ∀ i, Even i → c i = 0) (hc_odd : ∀ i, Odd i → c i < 0) :
    (0 : ℝ) ∈ feasibleSet (lpStandardBasis p hp) ∅ Set.univ (ex71Map ha_lp hb_lp hc_lp) := by
  rw [mem_feasibleSet_iff, mem_basisCone_iff_of_union_eq_univ (Set.empty_union Set.univ)]
  refine ⟨fun _ h ↦ False.elim h, fun i _ ↦ ?_⟩
  rw [lpStandardBasis_coord_apply, ex71Map_apply]
  simpa using ex71_c_nonpos hc_even hc_odd i

/-- The active index set `I(0)` of `ex71Map` equals `{i : ℕ | Even i}`. -/
theorem activeIndices_ex71Map_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (hc_even : ∀ i, Even i → c i = 0) (hc_odd : ∀ i, Odd i → c i < 0) :
    activeIndices Set.univ (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp)) 0 =
      {i : ℕ | Even i} := by
  ext i
  simp only [mem_activeIndices_iff, mem_univ, true_and, coordConstraint_ex71Map, sq, mul_zero,
    zero_add, mem_ofPred_eq]
  exact ⟨fun h0 ↦ Nat.not_odd_iff_even.mp fun ho ↦ (hc_odd i ho).ne h0, hc_even i⟩

/-- The linearized cone `Γ_ℱ(0)` of `ex71Map` equals `(-∞, 0]`. -/
theorem linearizedCone_ex71Map_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (hb : ∀ i, 0 < b i) (hc_even : ∀ i, Even i → c i = 0) (hc_odd : ∀ i, Odd i → c i < 0) :
    linearizedCone (lpStandardBasis p hp) ∅ Set.univ (ex71Map ha_lp hb_lp hc_lp) 0 =
      Set.Iic 0 := by
  rw [linearizedCone_eq_of_union_eq_univ (Set.empty_union Set.univ)
    (zero_mem_feasibleSet_ex71Map hp ha_lp hb_lp hc_lp hc_even hc_odd)
    (differentiable_ex71Map ha_lp hb_lp hc_lp 0),
    activeIndices_ex71Map_zero hp ha_lp hb_lp hc_lp hc_even hc_odd]
  ext d
  simp only [mem_ofPred_eq, fderiv_coordConstraint_ex71Map_zero, mem_Iic]
  refine ⟨fun ⟨_, h⟩ ↦ nonpos_of_mul_nonpos_right (h 0 ⟨0, rfl⟩) (hb 0),
    fun hd ↦ ⟨fun _ h ↦ False.elim h, fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hb i).le hd⟩⟩

/-- `-1` belongs to the tangent cone `T_ℱ(0)` of `ex71Map`. -/
theorem neg_one_mem_posTangentConeAt_ex71Map {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (ha : ∀ i, a i ≤ 0) (hb : ∀ i, 0 < b i)
    (hc_even : ∀ i, Even i → c i = 0) (hc_odd : ∀ i, Odd i → c i < 0) :
    (-1 : ℝ) ∈ posTangentConeAt
      (feasibleSet (lpStandardBasis p hp) ∅ Set.univ (ex71Map ha_lp hb_lp hc_lp)) 0 := by
  refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi
    (ξ := fun t : ℝ ↦ -t) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mem_feasibleSet_iff, mem_basisCone_iff_of_union_eq_univ (Set.empty_union Set.univ)]
    refine ⟨fun _ h ↦ False.elim h, fun i _ ↦ ?_⟩
    rw [lpStandardBasis_coord_apply, ex71Map_apply]
    have h1 : a i * (-t) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (ha i) (sq_nonneg _)
    have h2 : b i * (-t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hb i).le (neg_nonpos.mpr ht.le)
    linarith [ex71_c_nonpos hc_even hc_odd i]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [sub_zero, smul_eq_mul, mul_neg, inv_mul_cancel₀ ht.ne']

/-- The tangent cone `T_ℱ(0)` of `ex71Map` equals `(-∞, 0]`. -/
theorem posTangentConeAt_ex71Map_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (ha : ∀ i, a i ≤ 0) (hb : ∀ i, 0 < b i)
    (hc_even : ∀ i, Even i → c i = 0) (hc_odd : ∀ i, Odd i → c i < 0) :
    posTangentConeAt
      (feasibleSet (lpStandardBasis p hp) ∅ Set.univ (ex71Map ha_lp hb_lp hc_lp)) 0 =
      Set.Iic 0 := by
  refine Subset.antisymm ?_ fun d hd ↦ ?_
  · rw [← linearizedCone_ex71Map_zero hp ha_lp hb_lp hc_lp hb hc_even hc_odd]
    exact posTangentConeAt_feasibleSet_subset_linearizedCone
      (differentiable_ex71Map ha_lp hb_lp hc_lp 0)
  · have hneg1 :=
      neg_one_mem_posTangentConeAt_ex71Map hp ha_lp hb_lp hc_lp ha hb hc_even hc_odd
    have hsmul := VariationalAnalysis.smul_mem_posTangentConeAt hneg1 (neg_nonneg.mpr hd)
    simpa using hsmul

/-- Abadie's Constraint Qualification `T_ℱ(0) = Γ_ℱ(0)` holds for `ex71Map` at `x₀ = 0`. -/
theorem holdsAbadieCQ_ex71Map {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (ha : ∀ i, a i ≤ 0) (hb : ∀ i, 0 < b i)
    (hc_even : ∀ i, Even i → c i = 0) (hc_odd : ∀ i, Odd i → c i < 0) :
    HoldsAbadieCQ (lpStandardBasis p hp) ∅ Set.univ (ex71Map ha_lp hb_lp hc_lp) 0 := by
  rw [holdsAbadieCQ_iff,
    posTangentConeAt_ex71Map_zero hp ha_lp hb_lp hc_lp ha hb hc_even hc_odd,
    linearizedCone_ex71Map_zero hp ha_lp hb_lp hc_lp hb hc_even hc_odd]

/-- For every strictly negative direction `d < 0`, `I(0, d)` is empty for `ex71Map`. -/
theorem strictlyActiveIndices_ex71Map_of_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (hb : ∀ i, 0 < b i) {d : ℝ} (hd : d < 0) :
    strictlyActiveIndices Set.univ
      (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp)) 0 d = ∅ := by
  ext i
  simp only [mem_strictlyActiveIndices_iff, fderiv_coordConstraint_ex71Map_zero,
    mem_empty_iff_false, iff_false, not_and]
  intro _
  exact (mul_neg_of_pos_of_neg (hb i) hd).ne

/-- Every strictly negative direction `d < 0` in `Γ_ℱ(0)` satisfies the Condition `(H1)`
remainder estimate for `ex71Map`. -/
theorem ex71Map_conditionH1_of_neg {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (ha : ∀ i, a i ≤ 0) (hb : ∀ i, 0 < b i)
    (hc_even : ∀ i, Even i → c i = 0) (hc_odd : ∀ i, Odd i → c i < 0)
    {d : ℝ} (hd : d < 0) (r : ℝ → ℝ)
    (hr : Tendsto (fun t : ℝ ↦ ‖r t‖ / t) (𝓝[>] 0) (𝓝 0)) :
    ∃ ε₀ > 0, ∀ t ∈ Set.Ioo 0 ε₀,
      ∀ i ∈ Set.univ \ strictlyActiveIndices Set.univ
        (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp)) 0 d,
        coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp) i
          (0 + t • d + r t) ≤ 0 := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖r t‖ / t < -d / 2 :=
    hr.eventually (Iio_mem_nhds (by linarith))
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε₀, hε₀, hball⟩
  refine ⟨ε₀, hε₀, fun t ht i _ ↦ ?_⟩
  have hlt : ‖r t‖ / t < -d / 2 := by
    refine hball ⟨?_, ht.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2
  have hrt_lt : r t < (-d / 2) * t := by
    have hdiv : r t / t < -d / 2 :=
      (div_le_div_of_nonneg_right (le_abs_self (r t)) ht.1.le).trans_lt
        (by rwa [Real.norm_eq_abs] at hlt)
    exact (div_lt_iff₀ ht.1).mp hdiv
  have hx_neg : 0 + t • d + r t < 0 := by
    rw [zero_add, smul_eq_mul]
    nlinarith [ht.1]
  rw [coordConstraint_ex71Map]
  have h1 : a i * (0 + t • d + r t) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (ha i) (sq_nonneg _)
  have h2 : b i * (0 + t • d + r t) < 0 := mul_neg_of_pos_of_neg (hb i) hx_neg
  linarith [ex71_c_nonpos hc_even hc_odd i]

private lemma tendsto_atTop_zero_of_memℓp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {b : ℕ → ℝ} (hb_lp : Memℓp b p) : Tendsto b atTop (𝓝 0) := by
  have hp_pos : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne' hp
  have hsum : Summable (fun i : ℕ ↦ ‖b i‖ ^ p.toReal) := (memℓp_gen_iff hp_pos).mp hb_lp
  have hrpow := ((Real.continuous_rpow_const (inv_nonneg.mpr hp_pos.le)).tendsto 0).comp
    hsum.tendsto_atTop_zero
  simp only [Function.comp_def, Real.zero_rpow (inv_ne_zero hp_pos.ne')] at hrpow
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (hrpow.congr fun i ↦ ?_)
  rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]

/-- Failure of PMFCQ and uniform strict descent at `x₀ = 0` in Example 7.1: `0` lies in the norm
closure of `{Dh_i(0) | i ∈ I(0)}`, and no direction `d ∈ ℝ` satisfies `Dh_i(0) d ≤ -δ < 0`
uniformly over `i ∈ I(0)`. -/
theorem ex71Map_pmfcq_failure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (hc_even : ∀ i, Even i → c i = 0) (hc_odd : ∀ i, Odd i → c i < 0) :
    (0 : StrongDual ℝ ℝ) ∈ closure
      ((fun i ↦ fderiv ℝ
        (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp) i) 0) ''
        activeIndices Set.univ
          (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp)) 0) ∧
    ¬ ∃ (d : ℝ) (δ : ℝ), 0 < δ ∧
      ∀ i ∈ activeIndices Set.univ
        (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp)) 0,
        fderiv ℝ (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp) i) 0 d ≤
          -δ := by
  have hb0 : Tendsto (fun k : ℕ ↦ b (2 * k)) atTop (𝓝 0) :=
    (tendsto_atTop_zero_of_memℓp hp hb_lp).comp
      (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hact := activeIndices_ex71Map_zero hp ha_lp hb_lp hc_lp hc_even hc_odd
  refine ⟨?_, ?_⟩
  · have htend : Tendsto
        (fun k : ℕ ↦ fderiv ℝ
          (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp) (2 * k)) 0)
        atTop (𝓝 0) := by
      have hsmul : Tendsto
          (fun k : ℕ ↦ b (2 * k) • ContinuousLinearMap.id ℝ ℝ) atTop
          (𝓝 ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) :=
        hb0.smul_const (ContinuousLinearMap.id ℝ ℝ)
      rw [zero_smul] at hsmul
      refine hsmul.congr fun k ↦ ContinuousLinearMap.ext fun d ↦ ?_
      rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        fderiv_coordConstraint_ex71Map_zero]
    refine mem_closure_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    exact ⟨2 * k, by rw [hact]; exact ⟨k, two_mul k⟩, rfl⟩
  · rintro ⟨d, δ, hδ, hle⟩
    have hlim : Tendsto (fun k : ℕ ↦ b (2 * k) * d) atTop (𝓝 0) := by
      simpa using hb0.mul_const d
    rcases (hlim.eventually (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ)).exists with ⟨k, hk⟩
    have hmem : 2 * k ∈ activeIndices Set.univ
        (coordConstraint (lpStandardBasis p hp) (ex71Map ha_lp hb_lp hc_lp)) 0 := by
      rw [hact]; exact ⟨k, two_mul k⟩
    have hk_le := hle (2 * k) hmem
    rw [fderiv_coordConstraint_ex71Map_zero] at hk_le
    linarith [hk.1]

/-- Zero quadratic coefficient sequence `a_i = 0` for the `d = 0` counterexample in Example 7.1. -/
def ex71CounterA : ℕ → ℝ := fun _ ↦ 0

/-- Linear coefficient sequence `b_i = 2^{-(i + 1)}` for the `d = 0` counterexample. -/
def ex71CounterB (i : ℕ) : ℝ := (2 : ℝ)⁻¹ ^ (i + 1)

/-- Constant sequence `c_{2k} = 0`, `c_{2k+1} = -4^{-(2k+2)}` with `|c_{2k+1}| / b_{2k+1} → 0`. -/
def ex71CounterC (i : ℕ) : ℝ := if Even i then 0 else -((4 : ℝ)⁻¹ ^ (i + 1))

theorem memℓp_ex71CounterA : Memℓp ex71CounterA 2 := zero_memℓp

theorem memℓp_ex71CounterB : Memℓp ex71CounterB 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ex71CounterB]
  have hgeom : Summable (fun i : ℕ ↦ (1 / 4 : ℝ) ^ (i + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine hgeom.congr fun i ↦ ?_
  rw [← pow_mul, mul_comm _ 2, pow_mul]
  norm_num

theorem memℓp_ex71CounterC : Memℓp ex71CounterC 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hgeom : Summable (fun i : ℕ ↦ (1 / 16 : ℝ) ^ (i + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine hgeom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun i ↦ ?_
  dsimp [ex71CounterC]
  split_ifs
  · rw [sq, mul_zero]; positivity
  · refine le_of_eq ?_
    rw [neg_sq, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num

/-- Concrete `ℓ^2(ℕ, ℝ)` instance of Example 7.1 violating Condition `(H1)` at `d = 0`. -/
def ex71CounterMap : ℝ → ℓ^2(ℕ, ℝ) :=
  ex71Map memℓp_ex71CounterA memℓp_ex71CounterB memℓp_ex71CounterC

/-- `ex71CounterMap` satisfies all standing assumptions of Example 7.1 and `HoldsAbadieCQ` at
`x₀ = 0`. -/
theorem ex71CounterMap_satisfies_hypotheses :
    (∀ i, ex71CounterA i ≤ 0) ∧
    (∀ i, 0 < ex71CounterB i) ∧
    (∀ i, Even i → ex71CounterC i = 0) ∧
    (∀ i, Odd i → ex71CounterC i < 0) ∧
    (0 : ℝ) ∈ linearizedCone lpTwoBasis ∅ Set.univ ex71CounterMap 0 ∧
    HoldsAbadieCQ lpTwoBasis ∅ Set.univ ex71CounterMap 0 := by
  have ha : ∀ i, ex71CounterA i ≤ 0 := fun _ ↦ le_rfl
  have hb : ∀ i, 0 < ex71CounterB i := fun i ↦ by dsimp [ex71CounterB]; positivity
  have hc_even : ∀ i, Even i → ex71CounterC i = 0 := fun i hi ↦ by simp [ex71CounterC, hi]
  have hc_odd : ∀ i, Odd i → ex71CounterC i < 0 := fun i hi ↦ by
    have hne : ¬ Even i := Nat.not_even_iff_odd.mpr hi
    simp only [ex71CounterC, hne, ↓reduceIte, Left.neg_neg_iff]
    positivity
  refine ⟨ha, hb, hc_even, hc_odd, ?_, ?_⟩
  · rw [← lpStandardBasis_two_eq, ex71CounterMap,
      linearizedCone_ex71Map_zero _ _ _ _ hb hc_even hc_odd]
    exact le_rfl
  · rw [← lpStandardBasis_two_eq]
    exact holdsAbadieCQ_ex71Map _ _ _ _ ha hb hc_even hc_odd

/-- `ex71CounterMap` refutes `HoldsConditionH1` at `x₀ = 0` along the boundary direction
`d = 0 ∈ Γ_ℱ(0)` with remainder `r(t) = t^2`. -/
theorem not_holdsConditionH1_ex71CounterMap :
    ¬ HoldsConditionH1 lpTwoBasis ∅ Set.univ ex71CounterMap 0 := by
  intro hH1
  obtain ⟨_, _, _, hc_odd, hd0, -⟩ := ex71CounterMap_satisfies_hypotheses
  have hr : Tendsto (fun t : ℝ ↦ ‖t ^ 2‖ / t) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [id_eq, Real.norm_of_nonneg (sq_nonneg t), sq, mul_div_cancel_right₀ t ht.ne']
  obtain ⟨ε₀, hε₀, hcond⟩ := (holdsConditionH1_iff.mp hH1) 0 hd0 (fun t ↦ t ^ 2) hr
  let t : ℝ := min (ε₀ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε₀) (by norm_num)
  have ht_mem : t ∈ Set.Ioo 0 ε₀ := ⟨ht_pos, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩
  have hpow_zero : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (2 * k + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      ((tendsto_add_atTop_nat 2).comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2)))
  rcases (hpow_zero.eventually (Iio_mem_nhds (sq_pos_of_pos ht_pos))).exists with ⟨k, hk⟩
  let i : ℕ := 2 * k + 1
  have hi_odd : Odd i := ⟨k, rfl⟩
  have hi_not_strict :
      i ∉ strictlyActiveIndices Set.univ (coordConstraint lpTwoBasis ex71CounterMap) 0 0 := by
    rw [mem_strictlyActiveIndices_iff]
    rintro ⟨⟨-, hi0⟩, -⟩
    rw [← lpStandardBasis_two_eq, ex71CounterMap, coordConstraint_ex71Map] at hi0
    have hci0 : ex71CounterC i = 0 := by simpa using hi0
    exact (hc_odd i hi_odd).ne hci0
  have hle := hcond t ht_mem i ⟨mem_univ i, hi_not_strict⟩
  rw [← lpStandardBasis_two_eq, ex71CounterMap, coordConstraint_ex71Map] at hle
  have hne_even : ¬ Even i := Nat.not_even_iff_odd.mpr hi_odd
  simp only [ex71CounterA, ex71CounterB, ex71CounterC, hne_even, ↓reduceIte, zero_mul, zero_add,
    smul_zero] at hle
  have hi_succ : i + 1 = 2 * k + 2 := rfl
  rw [hi_succ] at hle
  have h4 : (4 : ℝ)⁻¹ ^ (2 * k + 2) = ((2 : ℝ)⁻¹ ^ (2 * k + 2)) ^ 2 := by
    rw [← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  rw [h4] at hle
  have hpos_b : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * k + 2) := by positivity
  nlinarith [mul_pos hpos_b (sub_pos.mpr hk)]

/-- Sharp repair of Example 7.1: under the uniform odd-index ratio bound
`c_i ≤ -γ b_i` (`γ > 0`, `Odd i`), `HoldsConditionH1` holds on all of `Γ_ℱ(0) = (-∞, 0]`. -/
theorem holdsConditionH1_ex71Map_of_odd_bound {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {a b c : ℕ → ℝ} (ha_lp : Memℓp a p) (hb_lp : Memℓp b p) (hc_lp : Memℓp c p)
    (ha : ∀ i, a i ≤ 0) (hb : ∀ i, 0 < b i)
    (hc_even : ∀ i, Even i → c i = 0) (hc_odd : ∀ i, Odd i → c i < 0)
    {γ : ℝ} (hγ : 0 < γ) (hc_bound : ∀ i, Odd i → c i ≤ -γ * b i) :
    HoldsConditionH1 (lpStandardBasis p hp) ∅ Set.univ (ex71Map ha_lp hb_lp hc_lp) 0 := by
  rw [holdsConditionH1_iff]
  intro d hd r hr
  rw [linearizedCone_ex71Map_zero hp ha_lp hb_lp hc_lp hb hc_even hc_odd, mem_Iic] at hd
  rcases lt_or_eq_of_le hd with hd_neg | rfl
  · exact ex71Map_conditionH1_of_neg hp ha_lp hb_lp hc_lp ha hb hc_even hc_odd hd_neg r hr
  · have hr_norm : Tendsto (fun t : ℝ ↦ ‖r t‖) (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun t : ℝ ↦ t * (‖r t‖ / t)) (𝓝[>] 0) (𝓝 (0 * 0)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).mul hr
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_div_cancel₀ _ ht.ne'
    rcases Metric.mem_nhdsWithin_iff.mp (hr_norm.eventually (Iio_mem_nhds hγ)) with
      ⟨ε₀, hε₀, hball⟩
    refine ⟨ε₀, hε₀, fun t ht i hi ↦ ?_⟩
    have hmem_ball : t ∈ Metric.ball (0 : ℝ) ε₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
      exact ht.2
    have hlt : ‖r t‖ < γ := hball ⟨hmem_ball, ht.1⟩
    rw [Real.norm_eq_abs] at hlt
    have hrt_le : r t ≤ γ := (le_abs_self (r t)).trans hlt.le
    have hi_odd : Odd i := by
      refine Nat.not_even_iff_odd.mp fun he ↦ hi.2 ?_
      rw [mem_strictlyActiveIndices_iff]
      refine ⟨⟨mem_univ i, ?_⟩, by simp⟩
      rw [coordConstraint_ex71Map]
      simpa using hc_even i he
    rw [coordConstraint_ex71Map]
    simp only [smul_zero, add_zero, zero_add]
    have h1 : a i * (r t) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (ha i) (sq_nonneg _)
    have h2 : b i * r t ≤ b i * γ := mul_le_mul_of_nonneg_left hrt_le (hb i).le
    linarith [hc_bound i hi_odd]

end Example71

/-! ### 2. Example 7.2: Failure of Abadie CQ and `RCRCQ+` under Condition `(H1)` -/

section Example72

private abbrev proj0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 0
private abbrev proj1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj 1

/-- Literal 0-indexed scalar constraint system of Example 7.2 on `ℝ²`:
`g_0(x) = -x_0`, `g_1(x) = -x_1`, and `g_{k+2}(x) = (k + 3) x_0 x_1`. -/
def ex72Coord : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ
  | 0 => fun x ↦ -x 0
  | 1 => fun x ↦ -x 1
  | k + 2 => fun x ↦ ((k : ℝ) + 3) * x 0 * x 1

@[simp]
theorem ex72Coord_zero (x : EuclideanSpace ℝ (Fin 2)) : ex72Coord 0 x = -x 0 := by rfl

@[simp]
theorem ex72Coord_one (x : EuclideanSpace ℝ (Fin 2)) : ex72Coord 1 x = -x 1 := by rfl

@[simp]
theorem ex72Coord_add_two (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex72Coord (k + 2) x = ((k : ℝ) + 3) * x 0 * x 1 := by rfl

/-- Every coordinate constraint `ex72Coord j` is smooth on `ℝ²`. -/
theorem contDiff_ex72Coord (j : ℕ) : ContDiff ℝ ⊤ (ex72Coord j) := by
  have hp0 := proj0.contDiff (n := ⊤)
  have hp1 := proj1.contDiff (n := ⊤)
  match j with
  | 0 => exact hp0.neg
  | 1 => exact hp1.neg
  | k + 2 => exact (contDiff_const.mul hp0).mul hp1

/-- Every coordinate constraint `ex72Coord j` is Fréchet differentiable on `ℝ²`. -/
theorem differentiable_ex72Coord (j : ℕ) : Differentiable ℝ (ex72Coord j) := by
  have hp0 := proj0.differentiable
  have hp1 := proj1.differentiable
  match j with
  | 0 => exact hp0.neg
  | 1 => exact hp1.neg
  | k + 2 => exact ((differentiable_const _).mul hp0).mul hp1

/-- Off the coordinate axes (`x_0 ≠ 0` and `x_1 ≠ 0`), the literal sequence `(ex72Coord j x)_j`
does not belong to `ℓ^2(ℕ, ℝ)`. -/
theorem not_memℓp_ex72Coord_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)}
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) : ¬ Memℓp (fun j : ℕ ↦ ex72Coord j x) 2 := by
  intro hmem
  have hzero : Tendsto (fun k : ℕ ↦ ex72Coord (k + 2) x) atTop (𝓝 0) :=
    (tendsto_atTop_zero_of_memℓp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hmem).comp
      (tendsto_add_atTop_nat 2)
  have habs0 : Tendsto (fun k : ℕ ↦ |ex72Coord (k + 2) x|) atTop (𝓝 0) := by
    simpa using hzero.abs
  have hprod : 0 < |x 0 * x 1| := abs_pos.mpr (mul_ne_zero hx0 hx1)
  rcases (habs0.eventually (Iio_mem_nhds hprod)).exists with ⟨k, hk⟩
  have hge : |x 0 * x 1| ≤ |ex72Coord (k + 2) x| := by
    rw [ex72Coord_add_two, mul_assoc, abs_mul ((k : ℝ) + 3),
      abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 3)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  linarith [mem_Iio.mp hk]

/-- Exact feasible set `{x ∈ ℝ² | (x_0 = 0 ∧ 0 ≤ x_1) ∨ (0 ≤ x_0 ∧ x_1 = 0)}` of `ex72Coord`. -/
theorem coordConstraintSet_ex72Coord :
    coordConstraintSet ∅ Set.univ ex72Coord =
      {x : EuclideanSpace ℝ (Fin 2) | (x 0 = 0 ∧ 0 ≤ x 1) ∨ (0 ≤ x 0 ∧ x 1 = 0)} := by
  ext x
  simp only [mem_coordConstraintSet_iff, mem_univ, forall_const, mem_ofPred_eq]
  constructor
  · rintro ⟨-, h⟩
    have hx0 : 0 ≤ x 0 := by have h0 := h 0; rw [ex72Coord_zero] at h0; linarith
    have hx1 : 0 ≤ x 1 := by have h1 := h 1; rw [ex72Coord_one] at h1; linarith
    have hx2 : (3 : ℝ) * x 0 * x 1 ≤ 0 := by simpa using h 2
    rcases eq_or_lt_of_le hx0 with h0 | h0_pos
    · exact Or.inl ⟨h0.symm, hx1⟩
    · rcases eq_or_lt_of_le hx1 with h1 | h1_pos
      · exact Or.inr ⟨hx0, h1.symm⟩
      · exfalso; nlinarith [mul_pos h0_pos h1_pos]
  · intro hx
    refine ⟨fun _ h ↦ False.elim h, fun j ↦ ?_⟩
    have hx_props : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 * x 1 = 0 := by
      rcases hx with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨h0.ge, h1, by simp [h0]⟩
      · exact ⟨h0, h1.ge, by simp [h1]⟩
    match j with
    | 0 => rw [ex72Coord_zero]; linarith [hx_props.1]
    | 1 => rw [ex72Coord_one]; linarith [hx_props.2.1]
    | k + 2 => rw [ex72Coord_add_two, mul_assoc, hx_props.2.2, mul_zero]

/-- Tangent cone `T_ℱ(0) = {u ∈ ℝ² | 0 ≤ u_0 ∧ 0 ≤ u_1 ∧ u_0 u_1 = 0}` in Example 7.2. -/
theorem posTangentConeAt_coordConstraintSet_ex72Coord :
    posTangentConeAt (coordConstraintSet ∅ Set.univ ex72Coord) 0 =
      {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 * u 1 = 0} := by
  let R₁ : Set (EuclideanSpace ℝ (Fin 2)) := {u | u 0 = 0 ∧ 0 ≤ u 1}
  let R₂ : Set (EuclideanSpace ℝ (Fin 2)) := {u | 0 ≤ u 0 ∧ u 1 = 0}
  have hR₁_cl : IsClosed R₁ := (isClosed_eq proj0.continuous continuous_const).inter
    (isClosed_le continuous_const proj1.continuous)
  have hR₂_cl : IsClosed R₂ := (isClosed_le continuous_const proj0.continuous).inter
    (isClosed_eq proj1.continuous continuous_const)
  have hR₁_cone : posTangentConeAt R₁ 0 = R₁ := by
    simpa using VariationalAnalysis.posTangentConeAt_cone_eq hR₁_cl
      (fun c hc v hv ↦ ⟨by simp [hv.1], mul_nonneg hc hv.2⟩) 0
  have hR₂_cone : posTangentConeAt R₂ 0 = R₂ := by
    simpa using VariationalAnalysis.posTangentConeAt_cone_eq hR₂_cl
      (fun c hc v hv ↦ ⟨mul_nonneg hc hv.1, by simp [hv.2]⟩) 0
  have hunion : coordConstraintSet ∅ Set.univ ex72Coord = R₁ ∪ R₂ := coordConstraintSet_ex72Coord
  rw [hunion, VariationalAnalysis.posTangentConeAt_union, hR₁_cone, hR₂_cone]
  ext u
  simp only [mem_union, R₁, R₂, mem_ofPred_eq, mul_eq_zero]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨h0.ge, h1, Or.inl h0⟩
    · exact ⟨h0, h1.ge, Or.inr h1⟩
  · rintro ⟨h0, h1, h0z | h1z⟩
    · exact Or.inl ⟨h0z, h1⟩
    · exact Or.inr ⟨h0, h1z⟩

/-- Tail sequence `(0, 0, 1/3, 1/4, …) ∈ ℓ^2(ℕ, ℝ)` rescaling Example 7.2 into `ℓ^2(ℕ, ℝ)`. -/
def ex72TailSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 => ((k : ℝ) + 3)⁻¹

theorem memℓp_ex72TailSeq : Memℓp ex72TailSeq 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← summable_nat_add_iff 2]
  have hbase : Summable (fun k : ℕ ↦ 1 / ((k + 3 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 3).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine hbase.congr fun k ↦ ?_
  simp only [ex72TailSeq, Nat.cast_add, Nat.cast_ofNat, one_div, inv_pow]

/-- Tail vector `(0, 0, 1/3, 1/4, …)` in `ℓ^2(ℕ, ℝ)`. -/
def ex72TailVec : ℓ^2(ℕ, ℝ) := ⟨ex72TailSeq, memℓp_ex72TailSeq⟩

/-- Smooth `ℓ^2(ℕ, ℝ)`-valued constraint map realizing Example 7.2 on `ℝ²`. -/
def ex72Map (x : EuclideanSpace ℝ (Fin 2)) : ℓ^2(ℕ, ℝ) :=
  -(x 0) • lpTwoBasis 0 - (x 1) • lpTwoBasis 1 + (x 0 * x 1) • ex72TailVec

@[simp]
theorem ex72Map_zero (x : EuclideanSpace ℝ (Fin 2)) : ex72Map x 0 = -x 0 := by
  simp only [ex72Map, lpTwoBasis_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  simp [ex72TailVec, ex72TailSeq]

@[simp]
theorem ex72Map_one (x : EuclideanSpace ℝ (Fin 2)) : ex72Map x 1 = -x 1 := by
  simp only [ex72Map, lpTwoBasis_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lp.single_apply]
  simp [ex72TailVec, ex72TailSeq]

@[simp]
theorem ex72Map_add_two (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    ex72Map x (k + 2) = ((k : ℝ) + 3)⁻¹ * (x 0 * x 1) := by
  have h0 : k + 2 ≠ 0 := by omega
  have h1 : k + 2 ≠ 1 := by omega
  simp only [ex72Map, lpTwoBasis_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
  simp [ex72TailVec, ex72TailSeq, mul_comm]

/-- `ex72Map` is `C^∞` smooth on `ℝ²`. -/
theorem contDiff_ex72Map : ContDiff ℝ ⊤ ex72Map := by
  have hp0 := proj0.contDiff (n := ⊤)
  have hp1 := proj1.contDiff (n := ⊤)
  exact ((hp0.neg.smul (contDiff_const (c := lpTwoBasis 0))).sub
    (hp1.smul (contDiff_const (c := lpTwoBasis 1)))).add
    ((hp0.mul hp1).smul (contDiff_const (c := ex72TailVec)))

/-- `ex72Map` is Fréchet differentiable on `ℝ²`. -/
theorem differentiable_ex72Map : Differentiable ℝ ex72Map :=
  contDiff_ex72Map.differentiable (by simp)

/-- `feasibleSet lpTwoBasis ∅ Set.univ ex72Map` coincides with the feasible set of `ex72Coord`. -/
theorem feasibleSet_ex72Map :
    feasibleSet lpTwoBasis ∅ Set.univ ex72Map =
      {x : EuclideanSpace ℝ (Fin 2) | (x 0 = 0 ∧ 0 ≤ x 1) ∨ (0 ≤ x 0 ∧ x 1 = 0)} := by
  rw [feasibleSet_eq_coordConstraintSet (Set.empty_union Set.univ), ← coordConstraintSet_ex72Coord]
  ext x
  simp only [mem_coordConstraintSet_iff, mem_univ, forall_const, coordConstraint_apply,
    lpTwoBasis_coord_apply]
  refine and_congr (by simp) (forall_congr' fun j ↦ ?_)
  match j with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    rw [ex72Map_add_two, ex72Coord_add_two, mul_assoc]
    have hpos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le
        (nonpos_of_mul_nonpos_right h (inv_pos.mpr hpos)),
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le)
        (nonpos_of_mul_nonpos_right h hpos)⟩

theorem zero_mem_feasibleSet_ex72Map :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet lpTwoBasis ∅ Set.univ ex72Map := by
  rw [feasibleSet_ex72Map]; simp

/-- Tangent cone `T_ℱ(0)` of `ex72Map` at `0`. -/
theorem posTangentConeAt_ex72Map_zero :
    posTangentConeAt (feasibleSet lpTwoBasis ∅ Set.univ ex72Map) 0 =
      {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0 ∧ 0 ≤ u 1 ∧ u 0 * u 1 = 0} := by
  rw [feasibleSet_ex72Map, ← coordConstraintSet_ex72Coord,
    posTangentConeAt_coordConstraintSet_ex72Coord]

private lemma hasFDerivAt_prod_coords {c : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ c * (z 0 * z 1))
      ((c * x 1) • proj0 + (c * x 0) • proj1) x := by
  have hp0 := proj0.hasFDerivAt (x := x)
  have hp1 := proj1.hasFDerivAt (x := x)
  refine ((hp0.mul hp1).const_mul c).congr_fderiv ?_
  ext v
  simp only [smul_apply, add_apply, smul_eq_mul, proj0, proj1, PiLp.proj_apply]
  ring

private lemma fderiv_ex72Map_coord_zero (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (coordConstraint lpTwoBasis ex72Map 0) x = -proj0 := by
  refine ((proj0.hasFDerivAt (x := x)).neg.congr_of_eventuallyEq ?_).fderiv
  exact Eventually.of_forall fun z ↦ by simp

private lemma fderiv_ex72Map_coord_one (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (coordConstraint lpTwoBasis ex72Map 1) x = -proj1 := by
  refine ((proj1.hasFDerivAt (x := x)).neg.congr_of_eventuallyEq ?_).fderiv
  exact Eventually.of_forall fun z ↦ by simp

private lemma fderiv_ex72Map_coord_add_two (k : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (coordConstraint lpTwoBasis ex72Map (k + 2)) x =
      (((k : ℝ) + 3)⁻¹ * x 1) • proj0 + (((k : ℝ) + 3)⁻¹ * x 0) • proj1 := by
  refine ((hasFDerivAt_prod_coords (c := ((k : ℝ) + 3)⁻¹) x).congr_of_eventuallyEq ?_).fderiv
  exact Eventually.of_forall fun z ↦ by simp

/-- Linearized cone `Γ_ℱ(0) = ℝ_+^2` of `ex72Map` at `0`. -/
theorem linearizedCone_ex72Map_zero :
    linearizedCone lpTwoBasis ∅ Set.univ ex72Map 0 =
      {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0 ∧ 0 ≤ u 1} := by
  rw [linearizedCone_eq_of_union_eq_univ (Set.empty_union Set.univ)
    zero_mem_feasibleSet_ex72Map (differentiable_ex72Map 0)]
  have hact : activeIndices Set.univ (coordConstraint lpTwoBasis ex72Map) 0 = Set.univ := by
    ext j
    simp only [mem_activeIndices_iff, mem_univ, true_and, coordConstraint_apply,
      lpTwoBasis_coord_apply, iff_true]
    match j with
    | 0 => simp
    | 1 => simp
    | k + 2 => simp
  rw [hact]
  ext u
  simp only [mem_ofPred_eq, mem_univ, forall_const]
  constructor
  · rintro ⟨-, h⟩
    have h0 : -u 0 ≤ 0 := by simpa [fderiv_ex72Map_coord_zero 0] using h 0
    have h1 : -u 1 ≤ 0 := by simpa [fderiv_ex72Map_coord_one 0] using h 1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hu0, hu1⟩
    refine ⟨fun _ h ↦ False.elim h, fun j ↦ ?_⟩
    match j with
    | 0 =>
      rw [fderiv_ex72Map_coord_zero 0]
      simp [hu0]
    | 1 =>
      rw [fderiv_ex72Map_coord_one 0]
      simp [hu1]
    | k + 2 =>
      rw [fderiv_ex72Map_coord_add_two k 0]
      simp

/-- Abadie's Constraint Qualification fails at `x₀ = 0` in Example 7.2
(`!₂[1, 1] ∈ Γ_ℱ(0) \ T_ℱ(0)`). -/
theorem not_holdsAbadieCQ_ex72Map : ¬ HoldsAbadieCQ lpTwoBasis ∅ Set.univ ex72Map 0 := by
  rw [holdsAbadieCQ_iff, posTangentConeAt_ex72Map_zero, linearizedCone_ex72Map_zero]
  intro heq
  let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hu_lin : u ∈ {v : EuclideanSpace ℝ (Fin 2) | 0 ≤ v 0 ∧ 0 ≤ v 1} := by simp [u]
  rw [← heq] at hu_lin
  have hprod : u 0 * u 1 = 0 := hu_lin.2.2
  simp [u] at hprod

private lemma not_holdsCRC_pair_zero_two {g : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hg0 : ∀ x, fderiv ℝ (g 0) x = -proj0)
    (hg2 : ∀ x, fderiv ℝ (g 2) x = (c * x 1) • proj0 + (c * x 0) • proj1)
    (V : Set (EuclideanSpace ℝ (Fin 2))) (J₂ : Set ℕ) :
    ¬ HoldsCRC g {0, 2} 0 V J₂ := by
  rintro ⟨hV, hJ₂sub, hB, -⟩
  have hB₀ := hB 0 (mem_of_mem_nhds hV)
  have h2_not : (2 : ℕ) ∉ J₂ := fun h2 ↦ hB₀.ne_zero h2 (by simp [hg2 0])
  have hJ₂_sub0 : J₂ ⊆ {0} := fun i hi ↦ by
    rcases hJ₂sub hi with rfl | rfl
    · exact mem_singleton 0
    · exact False.elim (h2_not hi)
  rcases Metric.mem_nhds_iff.mp hV with ⟨r, hr_pos, hball⟩
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  let x : EuclideanSpace ℝ (Fin 2) := δ • e₀
  have hxV : x ∈ V := hball <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ_pos.le, he₀_norm,
      mul_one]
    exact half_lt_self hr_pos
  let wx := fun i : ℕ ↦ fderiv ℝ (g i) x
  have hspan_le : closedFamilySpan wx {0, 2} ≤ closedFamilySpan wx {0} := by
    have heq := (hB x hxV).eq_closedFamilySpan (isClosed_closedFamilySpan wx {0, 2})
    exact heq.trans_le (closedFamilySpan_mono wx hJ₂_sub0)
  have hmem2 : wx 2 ∈ closedFamilySpan wx {0} :=
    hspan_le (mem_closedFamilySpan_of_mem wx (by simp))
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let K : Submodule ℝ (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
    LinearMap.ker (ContinuousLinearMap.apply ℝ ℝ e₁).toLinearMap
  have hsubK : closedFamilySpan wx {0} ≤ K := by
    refine Submodule.topologicalClosure_minimal _ ?_
      (ContinuousLinearMap.apply ℝ ℝ e₁).isClosed_ker
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    rw [mem_singleton_iff.mp hi]
    change wx 0 e₁ = 0
    simp [wx, hg0 x, e₁]
  have heval0 : wx 2 e₁ = 0 := hsubK hmem2
  have heval_ne : wx 2 e₁ = c * δ := by
    simp [wx, hg2 x, x, e₀, e₁]
  exact mul_ne_zero hc hδ_pos.ne' (heval_ne.symm.trans heval0)

/-- `HoldsRCRCQPlus` fails at `x₀ = 0` for the literal system `ex72Coord` on every `V`. -/
theorem not_holdsRCRCQPlus_ex72Coord (V : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ HoldsRCRCQPlus lpTwoBasis ∅ Set.univ ex72Coord 0 V := by
  rintro ⟨-, hJ⟩
  have hact : (0 : ℕ) ∈ activeIndices Set.univ ex72Coord 0 ∧
      (2 : ℕ) ∈ activeIndices Set.univ ex72Coord 0 := by simp
  have hsub : ({0, 2} : Set ℕ) ⊆ ∅ ∪ activeIndices Set.univ ex72Coord 0 := by
    rintro i (rfl | rfl) <;> simp [hact.1, hact.2]
  obtain ⟨J₂, hCRCPlus⟩ := hJ {0, 2} (empty_subset _) hsub
  refine not_holdsCRC_pair_zero_two (c := 3) (by norm_num) (fun x ↦ ?_) (fun x ↦ ?_) V J₂
    hCRCPlus.1
  · exact (proj0.hasFDerivAt (x := x)).neg.fderiv
  · exact ((hasFDerivAt_prod_coords (c := 3) x).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [mul_assoc])).fderiv

/-- `HoldsRCRCQPlus` fails at `x₀ = 0` for `ex72Map` on every neighborhood `V`. -/
theorem not_holdsRCRCQPlus_ex72Map (V : Set (EuclideanSpace ℝ (Fin 2))) :
    ¬ HoldsRCRCQPlus lpTwoBasis ∅ Set.univ (coordConstraint lpTwoBasis ex72Map) 0 V := by
  rintro ⟨-, hJ⟩
  have hsub : ({0, 2} : Set ℕ) ⊆ ∅ ∪ activeIndices Set.univ
      (coordConstraint lpTwoBasis ex72Map) 0 := by
    rintro i (rfl | rfl) <;> simp
  obtain ⟨J₂, hCRCPlus⟩ := hJ {0, 2} (empty_subset _) hsub
  refine not_holdsCRC_pair_zero_two (c := (3 : ℝ)⁻¹) (by norm_num)
    fderiv_ex72Map_coord_zero
    (fun x ↦ by simpa using fderiv_ex72Map_coord_add_two 0 x) V J₂ hCRCPlus.1

/-- Condition `(H1)` holds at `x₀ = 0` for `ex72Map` because `ℕ \ I(0, d) ⊆ {0, 1}` is finite
for every `d ∈ Γ_ℱ(0)`. -/
theorem holdsConditionH1_ex72Map : HoldsConditionH1 lpTwoBasis ∅ Set.univ ex72Map 0 := by
  refine holdsConditionH1_of_finite_diff zero_mem_feasibleSet_ex72Map (differentiable_ex72Map 0)
    fun d _ ↦ (({0, 1} : Set ℕ).toFinite).subset fun j hj ↦ ?_
  match j with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    exfalso
    refine hj.2 ⟨⟨mem_univ _, by simp⟩, ?_⟩
    rw [fderiv_ex72Map_coord_add_two k 0]
    simp

end Example72

end

end Papers.arxiv_2112_07460

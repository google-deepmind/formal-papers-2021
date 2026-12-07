module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Feyzmahdavian, Mikael Johansson,
   "Asynchronous Iterations in Optimization: New Sequence Results and Sharper Algorithmic
   Guarantees", arXiv:2109.04522 (v1), https://arxiv.org/abs/2109.04522. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Papers.arxiv_2109_04522.ProbTools
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Proximal Incremental Aggregated Gradient (PIAG) Method: Setup and Key Inequalities

Composite finite-sum problem setup, average convexity and smoothness properties, proximal
incremental aggregated gradient (PIAG) updates with bounded and deterministic cyclic delay
schedules, optimal solution set and quadratic functional growth (via canonical Hilbert projection
`Optimization.metricProj`), and foundational proximal three-point and delayed descent inequalities.

## Main declarations

* `Papers.arxiv_2109_04522.avgObj`, `Papers.arxiv_2109_04522.avgLip`,
  `Papers.arxiv_2109_04522.avgGrad`: average smooth objective, average Lipschitz constant, and
  average gradient field, with convexity (`Papers.arxiv_2109_04522.convexOn_avgObj`) and
  smoothness (`Papers.arxiv_2109_04522.hasLipschitzGrad_avgObj`).
* `Papers.arxiv_2109_04522.piagGrad`, `Papers.arxiv_2109_04522.IsBoundedDelaySchedule`,
  `Papers.arxiv_2109_04522.cyclicDelaySchedule`,
  `Papers.arxiv_2109_04522.isBoundedDelaySchedule_cyclicDelaySchedule`: aggregated delayed
  gradient, bounded-delay schedule predicate, deterministic cyclic schedule, and its `n - 1` delay
  bound.
* `Papers.arxiv_2109_04522.IsPIAGIter`, `Papers.arxiv_2109_04522.piagIter`,
  `Papers.arxiv_2109_04522.apply_isPIAGIter_ne_top`: PIAG iterate predicate, constructive total
  recursion, and effective-domain invariance.
* `Papers.arxiv_2109_04522.compositeOptSet`, `Papers.arxiv_2109_04522.HasQuadraticGrowth`,
  `Papers.arxiv_2109_04522.hasQuadraticGrowth_iff_proj`: optimal solution set (closedness,
  convexity, domain membership) and quadratic functional growth characterized via
  `Optimization.metricProj`.
* `Papers.arxiv_2109_04522.piag_three_point_le`,
  `Papers.arxiv_2109_04522.piag_descent_unscaled_le`,
  `Papers.arxiv_2109_04522.piag_descent_le`: proximal three-point inequality and delayed
  sufficient descent inequalities.

## Source correspondence

Formalizes the problem formulation, algorithm specification, standing assumptions, and foundational
descent lemmas in Section 4.1 (``) and Appendix C (``)
of `PIAG1.tex` (`arXiv:2109.04522v2`):

* Problem & algorithm (``, ``,
  ``): `avgObj`, `avgLip`, `avgGrad`, `piagGrad`,
  `IsBoundedDelaySchedule`, `cyclicDelaySchedule`, `isBoundedDelaySchedule_cyclicDelaySchedule`,
  `IsPIAGIter`, `piagIter`.
* Assumptions 4.1, 4.2, and 4.6 (``, ``,
  ``): `compositeOptSet`, `convexOn_avgObj`, `hasLipschitzGrad_avgObj`,
  `HasQuadraticGrowth`, `hasQuadraticGrowth_iff_proj`.
* Lemma C.1 (``): `piag_three_point_le`.
* Lemma C.2 (``): `piag_descent_unscaled_le`, `piag_descent_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2109_04522

/-! ### Private algebraic helpers -/

private lemma sum_Ico_sub_eq_sub {E : Type*} [AddCommGroup E] {a b : ℕ} (hab : a ≤ b)
    (x : ℕ → E) : ∑ l ∈ Finset.Ico a b, (x (l + 1) - x l) = x b - x a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ n hle ih => rw [Finset.sum_Ico_succ_top hle, ih]; abel

/-! ### Finite-sum objective, average smoothness, and PIAG iteration -/

section AverageObjective

/-- Average objective `avgObj f x = n⁻¹ * ∑ i : Fin n, f i x` of `n` component functions. -/
noncomputable def avgObj {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (x : H) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, f i x

/-- Definitional unfolding of `avgObj`. -/
theorem avgObj_def {H : Type*} {n : ℕ} (f : Fin n → H → ℝ) (x : H) :
    avgObj f x = (n : ℝ)⁻¹ * ∑ i : Fin n, f i x := rfl

/-- Average smoothness constant `avgLip L = n⁻¹ * ∑ i : Fin n, L i`. -/
noncomputable def avgLip {n : ℕ} (L : Fin n → ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, L i

/-- Definitional unfolding of `avgLip`. -/
theorem avgLip_def {n : ℕ} (L : Fin n → ℝ) : avgLip L = (n : ℝ)⁻¹ * ∑ i : Fin n, L i := rfl

/-- If every component smoothness constant `L i` is nonnegative, so is `avgLip L`. -/
theorem avgLip_nonneg {n : ℕ} {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i) : 0 ≤ avgLip L :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hL i)

/-- Average gradient field `avgGrad g x = n⁻¹ • ∑ i : Fin n, g i x`. -/
noncomputable def avgGrad {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (g : Fin n → H → H) (x : H) : H := (n : ℝ)⁻¹ • ∑ i : Fin n, g i x

/-- Definitional unfolding of `avgGrad`. -/
theorem avgGrad_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (g : Fin n → H → H) (x : H) : avgGrad g x = (n : ℝ)⁻¹ • ∑ i : Fin n, g i x := rfl

/-- If every component `f i` is convex on `Set.univ`, then `avgObj f` is convex on `Set.univ`. -/
theorem convexOn_avgObj {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    {f : Fin n → H → ℝ} (hf : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (avgObj f) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [avgObj_def, smul_eq_mul]
  have hsum : ∑ i : Fin n, f i (a • x + b • y) ≤ ∑ i : Fin n, (a * f i x + b * f i y) :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa only [smul_eq_mul] using (hf i).2 (mem_univ x) (mem_univ y) ha hb hab
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- If each component `(f i, g i)` has `L i`-Lipschitz gradient, then `(avgObj f, avgGrad g)` has
`avgLip L`-Lipschitz gradient. -/
theorem hasLipschitzGrad_avgObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} {L : Fin n → ℝ} {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i)) :
    TauCeti.HasLipschitzGrad (avgLip L) (avgObj f) (avgGrad g) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨avgLip_nonneg fun i ↦ (hsmooth i).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum : HasFDerivAt (fun z ↦ ∑ i : Fin n, f i z) (∑ i : Fin n, innerSL ℝ (g i x)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hsmooth i).hasFDerivAt x
    refine (hsum.const_mul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
      smul_eq_mul, avgGrad_def, real_inner_smul_left]
    rw [sum_inner]
  · rw [avgGrad_def, avgGrad_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), avgLip_def, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le Finset.univ fun i ↦ g i x - g i y).trans
      (Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz x y)

end AverageObjective

section PIAGAlgorithm

/-- Aggregated delayed gradient `piagGrad g s x k = n⁻¹ • ∑ i : Fin n, g i (x (s i k))`. -/
noncomputable def piagGrad {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (g : Fin n → H → H) (s : Fin n → ℕ → ℕ) (x : ℕ → H) (k : ℕ) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, g i (x (s i k))

/-- Definitional unfolding of `piagGrad`. -/
theorem piagGrad_def {H : Type*} [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (g : Fin n → H → H) (s : Fin n → ℕ → ℕ) (x : ℕ → H) (k : ℕ) :
    piagGrad g s x k = (n : ℝ)⁻¹ • ∑ i : Fin n, g i (x (s i k)) := rfl

/-- Bounded-delay schedule predicate: every component gradient index `s i k` lies in
`[(k - τ)_+, k]`. -/
def IsBoundedDelaySchedule {n : ℕ} (τ : ℕ) (s : Fin n → ℕ → ℕ) : Prop :=
  ∀ i : Fin n, ∀ k : ℕ, k - τ ≤ s i k ∧ s i k ≤ k

/-- Definitional unfolding of `IsBoundedDelaySchedule`. -/
theorem isBoundedDelaySchedule_def {n : ℕ} (τ : ℕ) (s : Fin n → ℕ → ℕ) :
    IsBoundedDelaySchedule τ s = (∀ i : Fin n, ∀ k : ℕ, k - τ ≤ s i k ∧ s i k ≤ k) := rfl

/-- Characterization of `IsBoundedDelaySchedule`. -/
@[simp, grind =]
theorem isBoundedDelaySchedule_iff {n : ℕ} {τ : ℕ} {s : Fin n → ℕ → ℕ} :
    IsBoundedDelaySchedule τ s ↔ ∀ i : Fin n, ∀ k : ℕ, k - τ ≤ s i k ∧ s i k ≤ k := Iff.rfl

/-- Deterministic cyclic component-selection schedule for `n` components: before component `i`'s
first turn (`k < i.1`), its stored gradient index is `0`; thereafter (`i.1 ≤ k`), it is the most
recent iterate `k - (k - i.1) % n ≤ k` congruent to `i.1` modulo `n`. -/
def cyclicDelaySchedule (n : ℕ) (i : Fin n) (k : ℕ) : ℕ :=
  if k < i.1 then 0 else k - (k - i.1) % n

/-- Definitional unfolding of `cyclicDelaySchedule`. -/
theorem cyclicDelaySchedule_def (n : ℕ) (i : Fin n) (k : ℕ) :
    cyclicDelaySchedule n i k = if k < i.1 then 0 else k - (k - i.1) % n := rfl

/-- On component `i`'s active turn (`k % n = i.1`), `cyclicDelaySchedule n i k` evaluates at the
current iterate `k`. -/
theorem cyclicDelaySchedule_of_mod_eq (n : ℕ) (i : Fin n) {k : ℕ}
    (hk : k % n = i.1) : cyclicDelaySchedule n i k = k := by
  have hk_eq : k = n * (k / n) + i.1 := by
    have hdiv := Nat.div_add_mod k n; omega
  have hle : ¬ k < i.1 := by omega
  have hsub : k - i.1 = n * (k / n) := by omega
  rw [cyclicDelaySchedule_def, ite_eq_right hle, hsub, Nat.mul_mod_right, Nat.sub_zero]

/-- Once component `i` has had its first turn (`i.1 ≤ k`), `cyclicDelaySchedule n i k` is congruent
to `i.1` modulo `n`. -/
theorem cyclicDelaySchedule_mod_eq (n : ℕ) (i : Fin n) {k : ℕ} (hk : i.1 ≤ k) :
    cyclicDelaySchedule n i k % n = i.1 := by
  rw [cyclicDelaySchedule_def, ite_eq_right (not_lt.mpr hk)]
  have hdiv := Nat.div_add_mod (k - i.1) n
  have hsub : k - (k - i.1) % n = i.1 + n * ((k - i.1) / n) := by omega
  rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- Under deterministic cyclic component selection over `n` components, `cyclicDelaySchedule n`
satisfies `IsBoundedDelaySchedule (n - 1) (cyclicDelaySchedule n)`. -/
theorem isBoundedDelaySchedule_cyclicDelaySchedule (n : ℕ) :
    IsBoundedDelaySchedule (n - 1) (cyclicDelaySchedule n) := by
  intro i k
  rw [cyclicDelaySchedule_def]
  have hi : i.1 < n := i.isLt
  have hmod : (k - i.1) % n < n := Nat.mod_lt _ (Nat.zero_lt_of_lt hi)
  split_ifs with hlt <;> omega

section Iter

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {n : ℕ}

/-- Predicate characterizing a sequence `x : ℕ → H` generated by the PIAG update
`x (k + 1) = prox_{γ R}(x k - γ • piagGrad g s x k)`. -/
def IsPIAGIter (g : Fin n → H → H) (R : H → EReal) (s : Fin n → ℕ → ℕ) (γ : ℝ≥0)
    (x : ℕ → H) : Prop :=
  ∀ k : ℕ, x (k + 1) = TauCeti.proximalMap R γ (x k - (γ : ℝ) • piagGrad g s x k)

/-- Definitional unfolding of `IsPIAGIter`. -/
theorem isPIAGIter_def (g : Fin n → H → H) (R : H → EReal) (s : Fin n → ℕ → ℕ) (γ : ℝ≥0)
    (x : ℕ → H) : IsPIAGIter g R s γ x =
      (∀ k : ℕ, x (k + 1) = TauCeti.proximalMap R γ (x k - (γ : ℝ) • piagGrad g s x k)) := rfl

/-- Characterization of `IsPIAGIter`. -/
@[simp, grind =]
theorem isPIAGIter_iff {g : Fin n → H → H} {R : H → EReal} {s : Fin n → ℕ → ℕ} {γ : ℝ≥0}
    {x : ℕ → H} : IsPIAGIter g R s γ x ↔
      ∀ k : ℕ, x (k + 1) = TauCeti.proximalMap R γ (x k - (γ : ℝ) • piagGrad g s x k) := Iff.rfl

/-- Constructive total PIAG iterate sequence from `x₀`, clamping each delay index to `min (s i k) k`
so well-founded recursion terminates unconditionally. -/
noncomputable def piagIter (g : Fin n → H → H) (R : H → EReal) (s : Fin n → ℕ → ℕ) (γ : ℝ≥0)
    (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 =>
    let xk : H := piagIter g R s γ x₀ k
    let gk : H := (n : ℝ)⁻¹ • ∑ i : Fin n, g i (piagIter g R s γ x₀ (min (s i k) k))
    TauCeti.proximalMap R γ (xk - (γ : ℝ) • gk)
termination_by k => k
decreasing_by all_goals omega

/-- Initial iterate of `piagIter`. -/
@[simp, grind =]
theorem piagIter_zero (g : Fin n → H → H) (R : H → EReal) (s : Fin n → ℕ → ℕ) (γ : ℝ≥0)
    (x₀ : H) : piagIter g R s γ x₀ 0 = x₀ := by rw [piagIter]

/-- One-step update formula for `piagIter` whenever `s i k ≤ k` for all `i : Fin n`. -/
theorem piagIter_succ_of_le (g : Fin n → H → H) (R : H → EReal) (s : Fin n → ℕ → ℕ) (γ : ℝ≥0)
    (x₀ : H) {k : ℕ} (hs : ∀ i : Fin n, s i k ≤ k) :
    piagIter g R s γ x₀ (k + 1) = TauCeti.proximalMap R γ
      (piagIter g R s γ x₀ k - (γ : ℝ) • piagGrad g s (piagIter g R s γ x₀) k) := by
  rw [piagIter, piagGrad_def]
  have hsum : ∑ i : Fin n, g i (piagIter g R s γ x₀ (min (s i k) k)) =
      ∑ i : Fin n, g i (piagIter g R s γ x₀ (s i k)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [min_eq_left (hs i)]
  rw [hsum]

/-- Whenever `∀ i k, s i k ≤ k`, `piagIter` satisfies `IsPIAGIter`. -/
theorem isPIAGIter_piagIter (g : Fin n → H → H) (R : H → EReal) (s : Fin n → ℕ → ℕ) (γ : ℝ≥0)
    (x₀ : H) (hs : ∀ i : Fin n, ∀ k : ℕ, s i k ≤ k) :
    IsPIAGIter g R s γ (piagIter g R s γ x₀) :=
  fun k ↦ piagIter_succ_of_le g R s γ x₀ fun i ↦ hs i k

end Iter

section IterDomain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n : ℕ} {g : Fin n → H → H} {R : H → EReal} {s : Fin n → ℕ → ℕ} {γ : ℝ≥0} {x : ℕ → H}

/-- Every positive-index PIAG iterate `x (k + 1)` lies in the effective domain `{y | R y ≠ ⊤}`. -/
theorem apply_isPIAGIter_succ_ne_top (hR_proper : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R) (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2})
    (hγ : 0 < γ) (hx : IsPIAGIter g R s γ x) (k : ℕ) : R (x (k + 1)) ≠ ⊤ := by
  rw [hx k]; exact TauCeti.apply_proximalMap_ne_top hR_proper hR_conv hR_lsc hγ _

/-- If `R (x 0) ≠ ⊤`, every PIAG iterate `x k` lies in `{y | R y ≠ ⊤}`. -/
theorem apply_isPIAGIter_ne_top (hR_proper : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R) (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2})
    (hγ : 0 < γ) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤) (k : ℕ) : R (x k) ≠ ⊤ := by
  cases k with
  | zero => exact hx0
  | succ m => exact apply_isPIAGIter_succ_ne_top hR_proper hR_lsc hR_conv hγ hx m

end IterDomain

end PIAGAlgorithm

/-! ### Optimal set and quadratic functional growth -/

section OptimalSetAndGrowth

/-- Optimal solution set `compositeOptSet F R` consisting of global minimizers of
`TauCeti.erealCompositeObj F R`. -/
def compositeOptSet {H : Type*} (F : H → ℝ) (R : H → EReal) : Set H :=
  {x : H | ∀ z : H, TauCeti.erealCompositeObj F R x ≤ TauCeti.erealCompositeObj F R z}

/-- Definitional unfolding of `compositeOptSet`. -/
theorem compositeOptSet_def {H : Type*} (F : H → ℝ) (R : H → EReal) :
    compositeOptSet F R =
      {x : H | ∀ z : H, TauCeti.erealCompositeObj F R x ≤ TauCeti.erealCompositeObj F R z} := rfl

/-- Characterization of membership in `compositeOptSet F R`. -/
@[simp, grind =]
theorem mem_compositeOptSet_iff {H : Type*} {F : H → ℝ} {R : H → EReal} {x : H} :
    x ∈ compositeOptSet F R ↔
      ∀ z : H, TauCeti.erealCompositeObj F R x ≤ TauCeti.erealCompositeObj F R z := Iff.rfl

/-- If `R` is proper, every optimal solution `x ∈ compositeOptSet F R` lies in `{y | R y ≠ ⊤}`. -/
theorem ne_top_of_mem_compositeOptSet {H : Type*} {F : H → ℝ} {R : H → EReal}
    (hR : TauCeti.IsProper R) {x : H} (hx : x ∈ compositeOptSet F R) : R x ≠ ⊤ := by
  obtain ⟨z₀, hz₀⟩ := hR.exists_ne_top
  intro htop
  have hle := mem_compositeOptSet_iff.mp hx z₀
  rw [TauCeti.erealCompositeObj_def, htop, EReal.coe_add_top, TauCeti.erealCompositeObj_def,
    top_le_iff] at hle
  exact EReal.add_ne_top (EReal.coe_ne_top (F z₀)) hz₀ hle

/-- Real-valued optimality inequality: if `R` is proper, `xStar ∈ compositeOptSet F R`, and
`R x ≠ ⊤`, then `compositeObj F R xStar ≤ compositeObj F R x`. -/
theorem compositeObj_le_of_mem_compositeOptSet {H : Type*} {F : H → ℝ} {R : H → EReal}
    (hR : TauCeti.IsProper R) {xStar x : H} (hxStar : xStar ∈ compositeOptSet F R)
    (hx : R x ≠ ⊤) : TauCeti.compositeObj F R xStar ≤ TauCeti.compositeObj F R x := by
  have hle := mem_compositeOptSet_iff.mp hxStar x
  rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hR.ne_bot xStar)
      (ne_top_of_mem_compositeOptSet hR hxStar),
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hR.ne_bot x) hx, EReal.coe_le_coe_iff] at hle

/-- All optimal solutions in `compositeOptSet F R` share the same real objective value when `R` is
proper. -/
theorem compositeObj_eq_of_mem_compositeOptSet {H : Type*} {F : H → ℝ} {R : H → EReal}
    (hR : TauCeti.IsProper R) {u v : H} (hu : u ∈ compositeOptSet F R)
    (hv : v ∈ compositeOptSet F R) : TauCeti.compositeObj F R u = TauCeti.compositeObj F R v :=
  le_antisymm (compositeObj_le_of_mem_compositeOptSet hR hu (ne_top_of_mem_compositeOptSet hR hv))
    (compositeObj_le_of_mem_compositeOptSet hR hv (ne_top_of_mem_compositeOptSet hR hu))

private lemma lowerSemicontinuous_erealCompositeObj {H : Type*} [TopologicalSpace H]
    {F : H → ℝ} {R : H → EReal} (hF : Continuous F) (hR : LowerSemicontinuous R) :
    LowerSemicontinuous (TauCeti.erealCompositeObj F R) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y; rw [isOpen_iff_mem_nhds]; intro x hx
  simp only [Set.mem_preimage, Set.mem_Ioi, TauCeti.erealCompositeObj_def] at hx ⊢
  induction y with
  | bot =>
    have hRx : R x ≠ ⊥ := fun hbot ↦ by rw [hbot, EReal.add_bot] at hx; exact lt_irrefl ⊥ hx
    filter_upwards [(hR.isOpen_preimage ⊥).mem_nhds (lt_of_le_of_ne bot_le hRx.symm)] with z hz
    have hne : (F z : EReal) + R z ≠ ⊥ := fun hbot ↦
      (EReal.add_eq_bot_iff.mp hbot).elim (EReal.coe_ne_bot _) (ne_of_gt hz)
    exact lt_of_le_of_ne bot_le hne.symm
  | top => exact absurd hx not_top_lt
  | coe r =>
    have hRx_gt : ((r - F x : ℝ) : EReal) < R x := by
      induction hRx : R x with
      | bot => rw [hRx, EReal.add_bot] at hx; exact absurd hx (not_lt_of_ge bot_le)
      | top => exact EReal.coe_lt_top _
      | coe s =>
        rw [hRx, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hx; rw [EReal.coe_lt_coe_iff]; linarith
    obtain ⟨t, hlt_t, ht_lt⟩ := EReal.lt_iff_exists_real_btwn.mp hRx_gt
    rw [EReal.coe_lt_coe_iff] at hlt_t
    filter_upwards [hF.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith : r - t < F x)),
      (hR.isOpen_preimage (t : EReal)).mem_nhds ht_lt] with z hFz hRz
    rw [Set.mem_preimage, Set.mem_Ioi] at hFz hRz
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith : r < F z + t))
      (by rw [EReal.coe_add]; exact add_le_add le_rfl (le_of_lt hRz))

/-- When `F : H → ℝ` is continuous and `R : H → EReal` is lower semicontinuous,
`compositeOptSet F R` is closed. -/
theorem isClosed_compositeOptSet {H : Type*} [TopologicalSpace H] {F : H → ℝ} {R : H → EReal}
    (hF : Continuous F) (hR : LowerSemicontinuous R) : IsClosed (compositeOptSet F R) := by
  have heq : compositeOptSet F R =
      ⋂ z : H, TauCeti.erealCompositeObj F R ⁻¹' Set.Iic (TauCeti.erealCompositeObj F R z) := by
    ext x; simp [compositeOptSet_def]
  rw [heq]
  exact isClosed_iInter fun z ↦ (lowerSemicontinuous_erealCompositeObj hF hR).isClosed_preimage _

/-- When `F : H → ℝ` is convex on `Set.univ` and `R : H → EReal` is proper with convex real
epigraph, `compositeOptSet F R` is convex. -/
theorem convex_compositeOptSet {H : Type*} [AddCommMonoid H] [Module ℝ H] {F : H → ℝ}
    {R : H → EReal} (hF : ConvexOn ℝ Set.univ F) (hR_proper : TauCeti.IsProper R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) : Convex ℝ (compositeOptSet F R) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab z
  rw [mem_compositeOptSet_iff] at hx₁ hx₂
  have hRx₁ := ne_top_of_mem_compositeOptSet hR_proper hx₁
  have hRx₂ := ne_top_of_mem_compositeOptSet hR_proper hx₂
  have hw_top := TauCeti.convex_setOf_ne_top hR_conv hRx₁ hRx₂ ha hb hab
  rcases eq_or_ne (R z) ⊤ with hz | hz
  · simp only [TauCeti.erealCompositeObj_def, hz, EReal.coe_add_top, le_top]
  · have hconv := (TauCeti.convexOn_compositeObj hF hR_conv hR_proper.ne_bot).2 hRx₁ hRx₂ ha hb hab
    have h1 := compositeObj_le_of_mem_compositeOptSet hR_proper hx₁ hz
    have h2 := compositeObj_le_of_mem_compositeOptSet hR_proper hx₂ hz
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hR_proper.ne_bot _) hw_top,
      TauCeti.erealCompositeObj_eq_coe_compositeObj (hR_proper.ne_bot z) hz, EReal.coe_le_coe_iff]
    simp only [smul_eq_mul] at hconv
    calc TauCeti.compositeObj F R (a • x₁ + b • x₂)
        ≤ a * TauCeti.compositeObj F R x₁ + b * TauCeti.compositeObj F R x₂ := hconv
      _ ≤ a * TauCeti.compositeObj F R z + b * TauCeti.compositeObj F R z :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = TauCeti.compositeObj F R z := by rw [← add_mul, hab, one_mul]

private lemma norm_sub_metricProj_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Ω : Set H} (hne : Ω.Nonempty)
    (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω) (y : H) {u : H} (hu : u ∈ Ω) :
    ‖y - Optimization.metricProj Ω y‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
  have hvi := Optimization.inner_sub_metricProj_le_zero hne hclosed hconv y hu
  set p := Optimization.metricProj Ω y
  rw [show y - u = (y - p) + (p - u) by abel, norm_add_sq_real,
    show p - u = -(u - p) by abel, inner_neg_right, norm_neg]
  linarith [sq_nonneg ‖u - p‖]

/-- Quadratic functional growth condition: `0 < μ` and for every `x` with `R x ≠ ⊤` and every
closest optimal point `u ∈ compositeOptSet F R`,
`(μ / 2) * ‖x - u‖ ^ 2 ≤ TauCeti.compositeObj F R x - PStar`. -/
def HasQuadraticGrowth {H : Type*} [NormedAddCommGroup H] (F : H → ℝ) (R : H → EReal)
    (μ PStar : ℝ) : Prop :=
  0 < μ ∧ ∀ x : H, R x ≠ ⊤ → ∀ u ∈ compositeOptSet F R,
    (∀ v ∈ compositeOptSet F R, ‖x - u‖ ≤ ‖x - v‖) →
    μ / 2 * ‖x - u‖ ^ 2 ≤ TauCeti.compositeObj F R x - PStar

/-- Definitional unfolding of `HasQuadraticGrowth`. -/
theorem hasQuadraticGrowth_def {H : Type*} [NormedAddCommGroup H] (F : H → ℝ) (R : H → EReal)
    (μ PStar : ℝ) : HasQuadraticGrowth F R μ PStar =
      (0 < μ ∧ ∀ x : H, R x ≠ ⊤ → ∀ u ∈ compositeOptSet F R,
        (∀ v ∈ compositeOptSet F R, ‖x - u‖ ≤ ‖x - v‖) →
        μ / 2 * ‖x - u‖ ^ 2 ≤ TauCeti.compositeObj F R x - PStar) := rfl

/-- Characterization of `HasQuadraticGrowth`. -/
@[simp, grind =]
theorem hasQuadraticGrowth_iff {H : Type*} [NormedAddCommGroup H] {F : H → ℝ} {R : H → EReal}
    {μ PStar : ℝ} : HasQuadraticGrowth F R μ PStar ↔
      0 < μ ∧ ∀ x : H, R x ≠ ⊤ → ∀ u ∈ compositeOptSet F R,
        (∀ v ∈ compositeOptSet F R, ‖x - u‖ ≤ ‖x - v‖) →
        μ / 2 * ‖x - u‖ ^ 2 ≤ TauCeti.compositeObj F R x - PStar := Iff.rfl

/-- Equivalence between `HasQuadraticGrowth` and the projected formulation via canonical Hilbert
projection `Optimization.metricProj (compositeOptSet F R)`. -/
theorem hasQuadraticGrowth_iff_proj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {F : H → ℝ} {R : H → EReal}
    (hne : (compositeOptSet F R).Nonempty) (hclosed : IsClosed (compositeOptSet F R))
    (hconv : Convex ℝ (compositeOptSet F R)) {μ PStar : ℝ} :
    HasQuadraticGrowth F R μ PStar ↔ 0 < μ ∧ ∀ x : H, R x ≠ ⊤ →
      μ / 2 * ‖x - Optimization.metricProj (compositeOptSet F R) x‖ ^ 2 ≤
        TauCeti.compositeObj F R x - PStar := by
  refine ⟨fun ⟨hμ, hq⟩ ↦ ⟨hμ, fun x hx ↦ hq x hx _ (Optimization.metricProj_mem hne hclosed hconv x)
    fun v hv ↦ by
      have hsq := norm_sub_metricProj_sq_le hne hclosed hconv x hv
      nlinarith [norm_nonneg (x - Optimization.metricProj (compositeOptSet F R) x),
        norm_nonneg (x - v)]⟩,
    fun ⟨hμ, hq⟩ ↦ ⟨hμ, fun x hx u _ hu_min ↦ ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (hu_min _ (Optimization.metricProj_mem hne hclosed hconv x)) 2) (by positivity)).trans (hq x hx)

end OptimalSetAndGrowth

/-! ### Proximal three-point and delayed descent inequalities -/

section KeyLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {n : ℕ} {g : Fin n → H → H} {R : H → EReal} {s : Fin n → ℕ → ℕ} {γ : ℝ≥0} {x : ℕ → H}

private lemma piag_prox_subdiff_bound (hR_proper : TauCeti.IsProper R)
    (hR_lsc : LowerSemicontinuous R) (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2})
    (hγ : 0 < γ) (hx : IsPIAGIter g R s γ x) {k : ℕ} {z : H} (hz : R z ≠ ⊤) :
    (R (x (k + 1))).toReal - (R z).toReal ≤
      (γ : ℝ)⁻¹ * ⟪x k - x (k + 1), x (k + 1) - z⟫ - ⟪piagGrad g s x k, x (k + 1) - z⟫ := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hR_proper hR_conv hR_lsc hγ
    (x k - (γ : ℝ) • piagGrad g s x k)
  rw [← hx k] at hsub
  have hR_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hz
  have hsplit : x k - (γ : ℝ) • piagGrad g s x k - x (k + 1) =
      (x k - x (k + 1)) - (γ : ℝ) • piagGrad g s x k := by abel
  have h1 : ⟪z - x (k + 1), x k - x (k + 1)⟫ = -⟪x k - x (k + 1), x (k + 1) - z⟫ := by
    rw [real_inner_comm, show z - x (k + 1) = -(x (k + 1) - z) by abel, inner_neg_right]
  have h2 : ⟪z - x (k + 1), piagGrad g s x k⟫ = -⟪piagGrad g s x k, x (k + 1) - z⟫ := by
    rw [real_inner_comm, show z - x (k + 1) = -(x (k + 1) - z) by abel, inner_neg_right]
  rw [innerₗ_apply_apply, real_inner_smul_right, hsplit, inner_sub_right, real_inner_smul_right,
    mul_sub, inv_mul_cancel_left₀ hγ'.ne', h1, h2] at hR_sub
  linarith

/-- **Three-point PIAG inequality:** for convex `L i`-smooth components `(f i, g i)`, proper
lower semicontinuous convex `R`, `0 < γ`, bounded delays `IsBoundedDelaySchedule τ s`, PIAG
iterates `x`, and `xStar ∈ compositeOptSet (avgObj f) R`,
`P(x_{k+1}) - P(xStar) + (1 / (2 γ)) ‖x_{k+1} - xStar‖ ^ 2 ≤
  (1 / (2 γ)) ‖x_k - xStar‖ ^ 2 + (L (τ + 1) / 2) ∑_{l = (k - τ)_+}^k ‖x_{l+1} - x_l‖ ^ 2 -
  (1 / (2 γ)) ‖x_{k+1} - x_k‖ ^ 2`. -/
theorem piag_three_point_le {τ : ℕ} {L : Fin n → ℝ} {f : Fin n → H → ℝ} {xStar : H}
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hγ : 0 < γ)
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x)
    (hxStar : xStar ∈ compositeOptSet (avgObj f) R) (k : ℕ) :
    TauCeti.compositeObj (avgObj f) R (x (k + 1)) - TauCeti.compositeObj (avgObj f) R xStar +
        (1 / (2 * (γ : ℝ))) * ‖x (k + 1) - xStar‖ ^ 2 ≤
      (1 / (2 * (γ : ℝ))) * ‖x k - xStar‖ ^ 2 +
        (avgLip L * ((τ : ℝ) + 1) / 2) *
          (∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) -
        (1 / (2 * (γ : ℝ))) * ‖x (k + 1) - x k‖ ^ 2 := by
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hR_raw := piag_prox_subdiff_bound hR_proper hR_lsc hR_conv hγ hx
    (ne_top_of_mem_compositeOptSet hR_proper hxStar) (k := k)
  have hthree := two_mul_inner_sub_eq (x k) (x (k + 1)) xStar
  rw [norm_sub_rev (x k) (x (k + 1))] at hthree
  have hid : (γ : ℝ)⁻¹ * ⟪x k - x (k + 1), x (k + 1) - xStar⟫ =
      (1 / (2 * (γ : ℝ))) *
        (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - x k‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) := by
    calc (γ : ℝ)⁻¹ * ⟪x k - x (k + 1), x (k + 1) - xStar⟫
        = (1 / (2 * (γ : ℝ))) * (2 * ⟪x k - x (k + 1), x (k + 1) - xStar⟫) := by
          field_simp [hγ'.ne']
      _ = _ := by rw [hthree]
  have hcomp : ∀ i : Fin n, f i (x (k + 1)) ≤ f i xStar + ⟪g i (x (s i k)), x (k + 1) - xStar⟫ +
      L i / 2 * ‖x (k + 1) - x (s i k)‖ ^ 2 := fun i ↦ by
    have hsm := (hsmooth i).apply_le_add_inner_add_div_norm_sq (x (s i k)) (x (k + 1))
    have hcv := (hf_conv i).add_inner_le_of_hasFDerivAt ((hsmooth i).hasFDerivAt (x (s i k))) xStar
    have hin : ⟪g i (x (s i k)), x (k + 1) - x (s i k)⟫ -
        ⟪g i (x (s i k)), xStar - x (s i k)⟫ = ⟪g i (x (s i k)), x (k + 1) - xStar⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hH_term : ∀ i : Fin n, ‖x (k + 1) - x (s i k)‖ ^ 2 ≤
      ((τ : ℝ) + 1) * ∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2 := fun i ↦ by
    obtain ⟨hsi_lo, hsi_hi⟩ := hs i k
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (Finset.Ico (s i k) (k + 1))
      (fun l ↦ x (l + 1) - x l)
    rw [sum_Ico_sub_eq_sub (Nat.le_succ_of_le hsi_hi) x] at hcs
    have hcard : ((Finset.Ico (s i k) (k + 1)).card : ℝ) ≤ (τ : ℝ) + 1 := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : k + 1 - s i k ≤ τ + 1)
    have hsum_le : ∑ l ∈ Finset.Ico (s i k) (k + 1), ‖x (l + 1) - x l‖ ^ 2 ≤
        ∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ by
        rw [Finset.mem_Ico] at hl; rw [Finset.mem_Icc]
        exact ⟨le_trans hsi_lo hl.1, Nat.lt_succ_iff.mp hl.2⟩) fun _ _ _ ↦ sq_nonneg _
    exact hcs.trans ((mul_le_mul_of_nonneg_right hcard
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
  have hF_sum : avgObj f (x (k + 1)) ≤ avgObj f xStar + ⟪piagGrad g s x k, x (k + 1) - xStar⟫ +
      (avgLip L * ((τ : ℝ) + 1) / 2) * ∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2 := by
    have hsum_i : ∑ i : Fin n, f i (x (k + 1)) ≤
        ∑ i : Fin n, (f i xStar + ⟪g i (x (s i k)), x (k + 1) - xStar⟫ +
          L i / 2 * (((τ : ℝ) + 1) * ∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2)) :=
      Finset.sum_le_sum fun i _ ↦ (hcomp i).trans (by
        have hLi : 0 ≤ L i / 2 := div_nonneg (hsmooth i).nonneg (by norm_num)
        gcongr; exact hH_term i)
    have hmul_n := mul_le_mul_of_nonneg_left hsum_i (inv_nonneg.mpr (Nat.cast_nonneg n))
    rw [← avgObj_def] at hmul_n
    refine hmul_n.trans_eq (by
      simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
      rw [avgObj_def, piagGrad_def, avgLip_def, real_inner_smul_left, sum_inner]; ring)
  simp only [TauCeti.compositeObj_def]; linarith

/-- **Unscaled delayed sufficient descent inequality** without convexity of `f i`: for
`L i`-smooth `(f i, g i)`, proper lower semicontinuous convex `R`, `0 < γ`, bounded delays
`IsBoundedDelaySchedule τ s`, PIAG iterates `x` with `R (x 0) ≠ ⊤`, and any `k : ℕ`,
`P(x_{k+1}) ≤ P(x_k) + (L / 2) ∑_{l = (k - τ)_+}^k ‖x_{l+1} - x_l‖ ^ 2 -
  (1 / γ - L τ / 2) ‖x_{k+1} - x_k‖ ^ 2`. -/
theorem piag_descent_unscaled_le {τ : ℕ} {L : Fin n → ℝ} {f : Fin n → H → ℝ}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hγ : 0 < γ)
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤)
    (k : ℕ) :
    TauCeti.compositeObj (avgObj f) R (x (k + 1)) ≤
      TauCeti.compositeObj (avgObj f) R (x k) +
        (avgLip L / 2) * (∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) -
        (1 / (γ : ℝ) - avgLip L * (τ : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
  have hR_raw := piag_prox_subdiff_bound hR_proper hR_lsc hR_conv hγ hx
    (apply_isPIAGIter_ne_top hR_proper hR_lsc hR_conv hγ hx hx0 k) (k := k)
  rw [show ⟪x k - x (k + 1), x (k + 1) - x k⟫ = -‖x (k + 1) - x k‖ ^ 2 by
    rw [show x k - x (k + 1) = -(x (k + 1) - x k) by abel, inner_neg_left,
      real_inner_self_eq_norm_sq]] at hR_raw
  have hR_bound : (R (x (k + 1))).toReal - (R (x k)).toReal ≤
      -(1 / (γ : ℝ)) * ‖x (k + 1) - x k‖ ^ 2 - ⟪piagGrad g s x k, x (k + 1) - x k⟫ := by
    rw [one_div]; linarith
  have hF_smooth := (hasLipschitzGrad_avgObj hsmooth).apply_le_add_inner_add_div_norm_sq
    (x k) (x (k + 1))
  have hcomp_inner : ∀ i : Fin n, ⟪g i (x k) - g i (x (s i k)), x (k + 1) - x k⟫ ≤
      (L i / 2) * (∑ l ∈ Finset.Ico (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) +
        (L i * (τ : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ 2 := fun i ↦ by
    obtain ⟨hsi_lo, hsi_hi⟩ := hs i k
    have hcs := (real_inner_le_norm (g i (x k) - g i (x (s i k))) (x (k + 1) - x k)).trans
      (mul_le_mul_of_nonneg_right ((hsmooth i).lipschitz (x k) (x (s i k))) (norm_nonneg _))
    have hnorm_sum : ‖x k - x (s i k)‖ ≤ ∑ l ∈ Finset.Ico (k - τ) k, ‖x (l + 1) - x l‖ := by
      rw [← sum_Ico_sub_eq_sub hsi_hi x]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Ico_subset_Ico hsi_lo le_rfl) fun _ _ _ ↦ norm_nonneg _)
    have ham : ∑ l ∈ Finset.Ico (k - τ) k, ‖x (l + 1) - x l‖ * ‖x (k + 1) - x k‖ ≤
        ∑ l ∈ Finset.Ico (k - τ) k, ((‖x (l + 1) - x l‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2) / 2) :=
      Finset.sum_le_sum fun l _ ↦ by
        nlinarith [sq_nonneg (‖x (l + 1) - x l‖ - ‖x (k + 1) - x k‖)]
    have hcard : ((Finset.Ico (k - τ) k).card : ℝ) ≤ (τ : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (by omega : k - (k - τ) ≤ τ)
    have hstep1 := (mul_le_mul_of_nonneg_right hnorm_sum (norm_nonneg _)).trans_eq
      (Finset.sum_mul ..) |>.trans ham
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hstep1
    have hprod_le : ‖x k - x (s i k)‖ * ‖x (k + 1) - x k‖ ≤
        (1 / 2) * (∑ l ∈ Finset.Ico (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) +
          ((τ : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hcard (sq_nonneg ‖x (k + 1) - x k‖)]
    linarith [mul_le_mul_of_nonneg_left hprod_le (hsmooth i).nonneg]
  have hgrad_inner : ⟪avgGrad g (x k) - piagGrad g s x k, x (k + 1) - x k⟫ ≤
      (avgLip L / 2) * (∑ l ∈ Finset.Ico (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) +
        (avgLip L * (τ : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
    rw [show avgGrad g (x k) - piagGrad g s x k = (n : ℝ)⁻¹ • ∑ i : Fin n,
        (g i (x k) - g i (x (s i k))) by
        rw [avgGrad_def, piagGrad_def, ← smul_sub, Finset.sum_sub_distrib],
      real_inner_smul_left, sum_inner]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcomp_inner i)
      (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq ?_
    simp only [Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul, avgLip_def]; ring
  have hinner_split : ⟪avgGrad g (x k), x (k + 1) - x k⟫ -
      ⟪piagGrad g s x k, x (k + 1) - x k⟫ =
      ⟪avgGrad g (x k) - piagGrad g s x k, x (k + 1) - x k⟫ := by rw [inner_sub_left]
  rw [show ∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2 =
      (∑ l ∈ Finset.Ico (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) + ‖x (k + 1) - x k‖ ^ 2 by
    rw [show Finset.Icc (k - τ) k = Finset.Ico (k - τ) (k + 1) by
        ext l; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
      Finset.sum_Ico_succ_top (Nat.sub_le k τ)]]
  simp only [TauCeti.compositeObj_def]; linarith

/-- **Scaled delayed sufficient descent inequality:** for `L i`-smooth `(f i, g i)`, proper lower
semicontinuous convex `R`, `0 < γ`, bounded delays `IsBoundedDelaySchedule τ s`, PIAG iterates `x`
with `R (x 0) ≠ ⊤`, any reference value `PStar : ℝ`, and nonnegative weights `α : ℕ → ℝ`,
`α k * (P(x_{k+1}) - PStar) ≤ α k * (P(x_k) - PStar) +
  (L α_k / 2) ∑_{l = (k - τ)_+}^k ‖x_{l+1} - x_l‖ ^ 2 -
  α_k (1 / γ - L τ / 2) ‖x_{k+1} - x_k‖ ^ 2`. -/
theorem piag_descent_le {τ : ℕ} {L : Fin n → ℝ} {f : Fin n → H → ℝ}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    (hR_proper : TauCeti.IsProper R) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {p : H × ℝ | R p.1 ≤ p.2}) (hγ : 0 < γ)
    (hs : IsBoundedDelaySchedule τ s) (hx : IsPIAGIter g R s γ x) (hx0 : R (x 0) ≠ ⊤)
    (PStar : ℝ) {α : ℕ → ℝ} (hα : ∀ j, 0 ≤ α j) (k : ℕ) :
    α k * (TauCeti.compositeObj (avgObj f) R (x (k + 1)) - PStar) ≤
      α k * (TauCeti.compositeObj (avgObj f) R (x k) - PStar) +
        (avgLip L * α k / 2) *
          (∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) -
        α k * (1 / (γ : ℝ) - avgLip L * (τ : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ 2 := by
  have hdesc := piag_descent_unscaled_le hsmooth hR_proper hR_lsc hR_conv hγ hs hx hx0 k
  have hsub : TauCeti.compositeObj (avgObj f) R (x (k + 1)) - PStar ≤
      TauCeti.compositeObj (avgObj f) R (x k) - PStar +
        (avgLip L / 2) * (∑ l ∈ Finset.Icc (k - τ) k, ‖x (l + 1) - x l‖ ^ 2) -
        (1 / (γ : ℝ) - avgLip L * (τ : ℝ) / 2) * ‖x (k + 1) - x k‖ ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (hα k)
  linarith

end KeyLemmas

end Papers.arxiv_2109_04522

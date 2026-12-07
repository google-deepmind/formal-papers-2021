module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luofeng Liao, Li Shen, Jia Duan, Mladen
   Kolar, Dacheng Tao, "Local AdaGrad-Type Algorithm for Stochastic Convex-Concave
   Optimization", arXiv:2106.10022 (v2), https://arxiv.org/abs/2106.10022. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10022.SaddleProblem
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Topology.Sion
import PaperLib.Probability.LogSobolev.Gaussian
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Minimax Duality, Gaussian Maxima Concentration, and Stochastic Bilinear Games

This module formalizes minimax saddle-point duality and expectation-form objectives, concentration
and expectation bounds for maxima of independent standard normal random variables, and the
box-constrained stochastic bilinear minimax game with its KKT residual characterization under
standard Lean axioms.

## Main declarations
- `ConvexConcaveProblem.primalValue`, `ConvexConcaveProblem.dualValue`,
  `ConvexConcaveProblem.exists_isSaddlePointOn`, `ConvexConcaveProblem.dualValue_eq_primalValue`,
  `ConvexConcaveProblem.isSaddlePointOn_iff_primal_dual_opt`, and `stochasticObjective`.
- `hasSubgaussianMGF_of_hasLaw_gaussianReal`, `measureReal_sup'_gt_integral_add_le_exp`,
  `integral_sup'_abs_gaussianReal_le`, and `measureReal_sup'_abs_ge_sqrt_add_le_two_mul_exp`.
- `unitBox`, `projUnitBox`, `projUnitBox_eq_hilbertProjection`, `bilinearObj`,
  `stochasticBilinearSample`, `bilinearSaddleProblem`, `bilinearKKTResidual`,
  `bilinearSymmKKTResidual`, `bilinearKKTResidual_eq_zero_iff_isSaddlePointOn`, and
  `bilinearSymmKKTResidual_eq_zero_iff_isSaddlePointOn`.

## Source correspondence
Anchored to `sn-article.tex` (`arXiv:2106.10022v2`):
- Section 1 (`\eqref{spp}`) & Section 3.1: minimax duality and
  `stochasticObjective`.
- Appendix B.1: standard normal maxima concentration and expectation bounds.
- Section 4.1 (`\eqref{spp-bilinear}`): stochastic bilinear minimax game and KKT residual.

## Formalization Notes
None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace NNReal

namespace Papers.arxiv_2106_10022

/-! ### Minimax duality and expectation-form objectives -/

section MinimaxDuality

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  (P : ConvexConcaveProblem X Y)

/-- Primal optimal value `inf_{x ∈ domX} sup_{y ∈ domY} P.obj x y`. -/
noncomputable def ConvexConcaveProblem.primalValue : ℝ :=
  sInf ((fun x ↦ sSup ((fun y ↦ P.obj x y) '' P.domY)) '' P.domX)
/-- Definitional equality for `ConvexConcaveProblem.primalValue`. -/
lemma ConvexConcaveProblem.primalValue_def :
    P.primalValue = sInf ((fun x ↦ sSup ((fun y ↦ P.obj x y) '' P.domY)) '' P.domX) := by rfl
/-- Dual optimal value `sup_{y ∈ domY} inf_{x ∈ domX} P.obj x y`. -/
noncomputable def ConvexConcaveProblem.dualValue : ℝ :=
  sSup ((fun y ↦ sInf ((fun x ↦ P.obj x y) '' P.domX)) '' P.domY)
/-- Definitional equality for `ConvexConcaveProblem.dualValue`. -/
lemma ConvexConcaveProblem.dualValue_def :
    P.dualValue = sSup ((fun y ↦ sInf ((fun x ↦ P.obj x y) '' P.domX)) '' P.domY) := by rfl

private lemma continuousOn_obj_left {y : Y} (hy : y ∈ P.domY) :
    ContinuousOn (fun x ↦ P.obj x y) P.domX :=
  P.obj_continuous.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, hy⟩
private lemma continuousOn_obj_right {x : X} (hx : x ∈ P.domX) :
    ContinuousOn (fun y ↦ P.obj x y) P.domY :=
  P.obj_continuous.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hx, hy⟩
private lemma bddAbove_image_domY {x : X} (hx : x ∈ P.domX) :
    BddAbove ((fun y ↦ P.obj x y) '' P.domY) :=
  (P.domY_compact.image_of_continuousOn (continuousOn_obj_right P hx)).bddAbove
private lemma bddBelow_image_domX {y : Y} (hy : y ∈ P.domY) :
    BddBelow ((fun x ↦ P.obj x y) '' P.domX) :=
  (P.domX_compact.image_of_continuousOn (continuousOn_obj_left P hy)).bddBelow
private lemma sInf_domX_le_sSup_domY {x : X} (hx : x ∈ P.domX) {y : Y} (hy : y ∈ P.domY) :
    sInf ((fun x' ↦ P.obj x' y) '' P.domX) ≤ sSup ((fun y' ↦ P.obj x y') '' P.domY) :=
  (csInf_le (bddBelow_image_domX P hy) ⟨x, hx, rfl⟩).trans
    (le_csSup (bddAbove_image_domY P hx) ⟨y, hy, rfl⟩)
private lemma bddBelow_primal_image :
    BddBelow ((fun x ↦ sSup ((fun y ↦ P.obj x y) '' P.domY)) '' P.domX) :=
  let ⟨y₀, hy₀⟩ := P.domY_nonempty
  ⟨sInf ((fun x' ↦ P.obj x' y₀) '' P.domX), by
    rintro _ ⟨x, hx, rfl⟩; exact sInf_domX_le_sSup_domY P hx hy₀⟩
private lemma bddAbove_dual_image :
    BddAbove ((fun y ↦ sInf ((fun x ↦ P.obj x y) '' P.domX)) '' P.domY) :=
  let ⟨x₀, hx₀⟩ := P.domX_nonempty
  ⟨sSup ((fun y' ↦ P.obj x₀ y') '' P.domY), by
    rintro _ ⟨y, hy, rfl⟩; exact sInf_domX_le_sSup_domY P hx₀ hy⟩

/-- Weak minimax inequality `P.dualValue ≤ P.primalValue`. -/
theorem ConvexConcaveProblem.dualValue_le_primalValue : P.dualValue ≤ P.primalValue := by
  rw [ConvexConcaveProblem.dualValue_def, ConvexConcaveProblem.primalValue_def]
  refine csSup_le (P.domY_nonempty.image _) ?_; rintro _ ⟨y, hy, rfl⟩
  refine le_csInf (P.domX_nonempty.image _) ?_; rintro _ ⟨x, hx, rfl⟩
  exact sInf_domX_le_sSup_domY P hx hy

/-- Existence of a saddle point `(xStar, yStar) ∈ P.domX × P.domY` via Sion's minimax theorem. -/
theorem ConvexConcaveProblem.exists_isSaddlePointOn :
    ∃ xStar ∈ P.domX, ∃ yStar ∈ P.domY, IsSaddlePointOn P.domX P.domY P.obj xStar yStar :=
  Sion.exists_isSaddlePointOn P.domX_nonempty P.domX_convex P.domX_compact
    (fun _ hy ↦ (continuousOn_obj_left P hy).lowerSemicontinuousOn)
    (fun y hy ↦ (P.obj_convex y hy).quasiconvexOn) P.domY_convex P.domY_nonempty P.domY_compact
    (fun _ hx ↦ (continuousOn_obj_right P hx).upperSemicontinuousOn)
    (fun x hx ↦ (P.obj_concave x hx).quasiconcaveOn)

private lemma sSup_eq_obj_and_sInf_eq_obj_of_isSaddlePointOn
    {xStar : X} (hx : xStar ∈ P.domX) {yStar : Y} (hy : yStar ∈ P.domY)
    (hs : IsSaddlePointOn P.domX P.domY P.obj xStar yStar) :
    sSup ((fun y ↦ P.obj xStar y) '' P.domY) = P.obj xStar yStar ∧
      sInf ((fun x ↦ P.obj x yStar) '' P.domX) = P.obj xStar yStar := by
  refine ⟨le_antisymm ?_ (le_csSup (bddAbove_image_domY P hx) ⟨yStar, hy, rfl⟩),
    le_antisymm (csInf_le (bddBelow_image_domX P hy) ⟨xStar, hx, rfl⟩) ?_⟩
  · refine csSup_le (P.domY_nonempty.image _) ?_; rintro _ ⟨y, hy', rfl⟩; exact hs xStar hx y hy'
  · refine le_csInf (P.domX_nonempty.image _) ?_; rintro _ ⟨x, hx', rfl⟩; exact hs x hx' yStar hy

/-- Strong minimax duality: the dual and primal optimal values of `P` coincide. -/
theorem ConvexConcaveProblem.dualValue_eq_primalValue : P.dualValue = P.primalValue := by
  obtain ⟨xStar, hx, yStar, hy, hs⟩ := P.exists_isSaddlePointOn
  obtain ⟨hSup, hInf⟩ := sSup_eq_obj_and_sInf_eq_obj_of_isSaddlePointOn P hx hy hs
  refine le_antisymm P.dualValue_le_primalValue ?_
  calc P.primalValue ≤ sSup ((fun y ↦ P.obj xStar y) '' P.domY) :=
        csInf_le (bddBelow_primal_image P) ⟨xStar, hx, rfl⟩
    _ = sInf ((fun x ↦ P.obj x yStar) '' P.domX) := hSup.trans hInf.symm
    _ ≤ P.dualValue := le_csSup (bddAbove_dual_image P) ⟨yStar, hy, rfl⟩

/-- At any saddle point `(xStar, yStar) ∈ P.domX × P.domY`, `P.obj xStar yStar = P.primalValue`. -/
theorem ConvexConcaveProblem.obj_eq_primalValue_of_isSaddlePointOn
    {xStar : X} (hx : xStar ∈ P.domX) {yStar : Y} (hy : yStar ∈ P.domY)
    (hs : IsSaddlePointOn P.domX P.domY P.obj xStar yStar) :
    P.obj xStar yStar = P.primalValue := by
  obtain ⟨hSup, hInf⟩ := sSup_eq_obj_and_sInf_eq_obj_of_isSaddlePointOn P hx hy hs
  refine le_antisymm ?_ ?_
  · rw [← P.dualValue_eq_primalValue, ← hInf]
    exact le_csSup (bddAbove_dual_image P) ⟨yStar, hy, rfl⟩
  · rw [← hSup]; exact csInf_le (bddBelow_primal_image P) ⟨xStar, hx, rfl⟩

/-- Existence of an optimal solution to the primal minimax problem. -/
theorem ConvexConcaveProblem.exists_primal_opt :
    ∃ xStar ∈ P.domX, sSup ((fun y ↦ P.obj xStar y) '' P.domY) = P.primalValue := by
  obtain ⟨xStar, hx, yStar, hy, hs⟩ := P.exists_isSaddlePointOn
  obtain ⟨hSup, _⟩ := sSup_eq_obj_and_sInf_eq_obj_of_isSaddlePointOn P hx hy hs
  exact ⟨xStar, hx, hSup.trans (P.obj_eq_primalValue_of_isSaddlePointOn hx hy hs)⟩

/-- Existence of an optimal solution to the dual maximin problem. -/
theorem ConvexConcaveProblem.exists_dual_opt :
    ∃ yStar ∈ P.domY, sInf ((fun x ↦ P.obj x yStar) '' P.domX) = P.dualValue := by
  obtain ⟨xStar, hx, yStar, hy, hs⟩ := P.exists_isSaddlePointOn
  obtain ⟨_, hInf⟩ := sSup_eq_obj_and_sInf_eq_obj_of_isSaddlePointOn P hx hy hs
  exact ⟨yStar, hy, hInf.trans
    ((P.obj_eq_primalValue_of_isSaddlePointOn hx hy hs).trans P.dualValue_eq_primalValue.symm)⟩

/-- Equivalence between saddle points and pairs of primal and dual optimal solutions. -/
theorem ConvexConcaveProblem.isSaddlePointOn_iff_primal_dual_opt
    {xStar : X} (hx : xStar ∈ P.domX) {yStar : Y} (hy : yStar ∈ P.domY) :
    IsSaddlePointOn P.domX P.domY P.obj xStar yStar ↔
      sSup ((fun y ↦ P.obj xStar y) '' P.domY) = P.primalValue ∧
        sInf ((fun x ↦ P.obj x yStar) '' P.domX) = P.dualValue := by
  refine ⟨fun hs ↦ ?_, fun ⟨hPrimal, hDual⟩ x hx' y hy' ↦ ?_⟩
  · obtain ⟨hSup, hInf⟩ := sSup_eq_obj_and_sInf_eq_obj_of_isSaddlePointOn P hx hy hs
    have hVal := P.obj_eq_primalValue_of_isSaddlePointOn hx hy hs
    exact ⟨hSup.trans hVal, hInf.trans (hVal.trans P.dualValue_eq_primalValue.symm)⟩
  · calc P.obj xStar y ≤ sSup ((fun y' ↦ P.obj xStar y') '' P.domY) :=
          le_csSup (bddAbove_image_domY P hx) ⟨y, hy', rfl⟩
      _ = sInf ((fun x' ↦ P.obj x' yStar) '' P.domX) :=
          hPrimal.trans (P.dualValue_eq_primalValue.symm.trans hDual.symm)
      _ ≤ P.obj x yStar := csInf_le (bddBelow_image_domX P hy) ⟨x, hx', rfl⟩

end MinimaxDuality

section StochasticObjective

/-- Expectation-form saddle-point objective `F(x, y) = ∫ ξ, f x y ξ ∂ν`. -/
noncomputable def stochasticObjective {X Y Ξ : Type*} [MeasurableSpace Ξ]
    (f : X → Y → Ξ → ℝ) (ν : Measure Ξ) (x : X) (y : Y) : ℝ := ∫ ξ, f x y ξ ∂ν
/-- Unapplied definitional equality for `stochasticObjective`. -/
lemma stochasticObjective_def {X Y Ξ : Type*} [MeasurableSpace Ξ]
    (f : X → Y → Ξ → ℝ) (ν : Measure Ξ) :
    stochasticObjective f ν = fun x y ↦ ∫ ξ, f x y ξ ∂ν := by rfl
/-- Pointwise evaluation of `stochasticObjective`. -/
@[simp, grind =] lemma stochasticObjective_apply {X Y Ξ : Type*} [MeasurableSpace Ξ]
    (f : X → Y → Ξ → ℝ) (ν : Measure Ξ) (x : X) (y : Y) :
    stochasticObjective f ν x y = ∫ ξ, f x y ξ ∂ν := by rfl

private lemma nonempty_of_isProbabilityMeasure {Ξ : Type*} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν] : Nonempty Ξ := by
  by_contra! h
  have hempty : (Set.univ : Set Ξ) = ∅ := Set.eq_empty_of_forall_notMem fun ξ _ ↦ h.false ξ
  have h1 : ν Set.univ = 1 := measure_univ
  rw [hempty, measure_empty] at h1; exact zero_ne_one h1

/-- Convexity of `x ↦ stochasticObjective f ν x y` on `domX` under slicewise convexity. -/
theorem convexOn_stochasticObjective {X Y Ξ : Type*}
    [AddCommMonoid X] [Module ℝ X] [MeasurableSpace Ξ]
    {domX : Set X} {f : X → Y → Ξ → ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν] {y : Y}
    (hconv : ∀ ξ, ConvexOn ℝ domX (fun x ↦ f x y ξ)) (hint : ∀ x ∈ domX, Integrable (f x y) ν) :
    ConvexOn ℝ domX (fun x ↦ stochasticObjective f ν x y) := by
  obtain ⟨ξ₀⟩ := nonempty_of_isProbabilityMeasure ν
  have hdom : Convex ℝ domX := (hconv ξ₀).1
  refine ⟨hdom, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  simp only [stochasticObjective_apply, smul_eq_mul]
  have h1 := (hint x₁ hx₁).const_mul a; have h2 := (hint x₂ hx₂).const_mul b
  calc ∫ ξ, f (a • x₁ + b • x₂) y ξ ∂ν ≤ ∫ ξ, (a * f x₁ y ξ + b * f x₂ y ξ) ∂ν :=
        integral_mono (hint _ (hdom hx₁ hx₂ ha hb hab)) (h1.add h2) fun ξ ↦ by
          simpa only [smul_eq_mul] using (hconv ξ).2 hx₁ hx₂ ha hb hab
    _ = a * ∫ ξ, f x₁ y ξ ∂ν + b * ∫ ξ, f x₂ y ξ ∂ν := by
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul]

/-- Concavity of `y ↦ stochasticObjective f ν x y` on `domY` under slicewise concavity. -/
theorem concaveOn_stochasticObjective {X Y Ξ : Type*}
    [AddCommMonoid Y] [Module ℝ Y] [MeasurableSpace Ξ]
    {domY : Set Y} {f : X → Y → Ξ → ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν] {x : X}
    (hconc : ∀ ξ, ConcaveOn ℝ domY (fun y ↦ f x y ξ)) (hint : ∀ y ∈ domY, Integrable (f x y) ν) :
    ConcaveOn ℝ domY (fun y ↦ stochasticObjective f ν x y) := by
  rw [← neg_convexOn_iff]
  have h := convexOn_stochasticObjective (domX := domY) (f := fun y x' ξ ↦ -f x' y ξ)
    (ν := ν) (y := x) (fun ξ ↦ (hconc ξ).neg) (fun y hy ↦ (hint y hy).neg)
  simpa only [Pi.neg_def, stochasticObjective_apply, integral_neg] using h

/-- `K`-Lipschitz continuity of `stochasticObjective f ν` on `domX ×ˢ domY`. -/
theorem lipschitzOnWith_stochasticObjective {X Y Ξ : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace Ξ]
    {domX : Set X} {domY : Set Y} {f : X → Y → Ξ → ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {K : ℝ≥0} (hlip : ∀ ξ, LipschitzOnWith K (fun p : X × Y ↦ f p.1 p.2 ξ) (domX ×ˢ domY))
    (hint : ∀ x ∈ domX, ∀ y ∈ domY, Integrable (f x y) ν) :
    LipschitzOnWith K (fun p : X × Y ↦ stochasticObjective f ν p.1 p.2) (domX ×ˢ domY) := by
  refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
  simp only [stochasticObjective_apply, Real.dist_eq]
  have hp_int := hint p.1 hp.1 p.2 hp.2; have hq_int := hint q.1 hq.1 q.2 hq.2
  calc |∫ ξ, f p.1 p.2 ξ ∂ν - ∫ ξ, f q.1 q.2 ξ ∂ν|
      = ‖∫ ξ, (f p.1 p.2 ξ - f q.1 q.2 ξ) ∂ν‖ := by
        rw [← integral_sub hp_int hq_int, Real.norm_eq_abs]
    _ ≤ ∫ ξ, ‖f p.1 p.2 ξ - f q.1 q.2 ξ‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _ξ, ((K : ℝ) * dist p q) ∂ν :=
        integral_mono (hp_int.sub hq_int).norm (integrable_const _) fun ξ ↦ by
          simpa only [Real.norm_eq_abs, ← Real.dist_eq] using (hlip ξ).dist_le_mul p hp q hq
    _ = (K : ℝ) * dist p q := by simp

/-- Continuity of `stochasticObjective f ν` on `domX ×ˢ domY` under slicewise Lipschitz bounds. -/
theorem continuousOn_stochasticObjective {X Y Ξ : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace Ξ]
    {domX : Set X} {domY : Set Y} {f : X → Y → Ξ → ℝ} {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {K : ℝ≥0} (hlip : ∀ ξ, LipschitzOnWith K (fun p : X × Y ↦ f p.1 p.2 ξ) (domX ×ˢ domY))
    (hint : ∀ x ∈ domX, ∀ y ∈ domY, Integrable (f x y) ν) :
    ContinuousOn (fun p : X × Y ↦ stochasticObjective f ν p.1 p.2) (domX ×ˢ domY) :=
  (lipschitzOnWith_stochasticObjective hlip hint).continuousOn

end StochasticObjective

/-! ### Maxima of independent standard normal random variables -/

section GaussianMaxima

/-- A standard normal random variable `X` with law `gaussianReal 0 1` has `1`-sub-Gaussian MGF. -/
theorem hasSubgaussianMGF_of_hasLaw_gaussianReal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hLaw : HasLaw X (gaussianReal 0 1) μ) : HasSubgaussianMGF X 1 μ := by
  refine ⟨fun t ↦ hLaw.integrable_comp (integrable_exp_mul_gaussianReal t), fun t ↦ ?_⟩
  rw [mgf_gaussianReal hLaw t]; simp

/-- Each variable in a family of standard normal random variables on `s` has `1`-sub-Gaussian MGF.
-/
theorem hasSubgaussianMGF_gaussianReal_of_mem
    {ι : Type*} {s : Finset ι} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : ι → Ω → ℝ}
    (hLaw : ∀ i ∈ s, HasLaw (Z i) (gaussianReal 0 1) μ) {i : ι} (hi : i ∈ s) :
    HasSubgaussianMGF (Z i) 1 μ := hasSubgaussianMGF_of_hasLaw_gaussianReal (hLaw i hi)

private lemma univ_subtype_nonempty {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    (Finset.univ : Finset ↥s).Nonempty := let ⟨i₀, hi₀⟩ := hs; ⟨⟨i₀, hi₀⟩, Finset.mem_univ _⟩
private lemma sup'_univ_subtype_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (g : ι → ℝ) :
    (Finset.univ : Finset ↥s).sup' (univ_subtype_nonempty hs) (fun i : ↥s ↦ g i.1) =
      s.sup' hs g :=
  le_antisymm (Finset.sup'_le _ _ fun i _ ↦ Finset.le_sup' g i.2)
    (Finset.sup'_le _ _ fun i hi ↦ Finset.le_sup' (fun j : ↥s ↦ g j.1) (Finset.mem_univ ⟨i, hi⟩))

private lemma lipschitzWith_one_sup'_comp {J : Type*} [Fintype J]
    (hJ : (Finset.univ : Finset J).Nonempty) {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) :
    LipschitzWith 1 (fun x : EuclideanSpace ℝ J ↦
      (Finset.univ : Finset J).sup' hJ (fun j ↦ φ (x j))) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
  have haux : ∀ u v : EuclideanSpace ℝ J,
      (Finset.univ : Finset J).sup' hJ (fun j ↦ φ (u j)) -
        (Finset.univ : Finset J).sup' hJ (fun j ↦ φ (v j)) ≤ ‖u - v‖ := fun u v ↦ by
    rw [sub_le_iff_le_add]; refine Finset.sup'_le _ _ fun j hj ↦ ?_
    have h1 : φ (u j) - φ (v j) ≤ ‖u - v‖ := by
      calc φ (u j) - φ (v j) ≤ dist (φ (u j)) (φ (v j)) := by rw [Real.dist_eq]; exact le_abs_self _
        _ ≤ (1 : ℝ) * dist (u j) (v j) := by simpa using hφ.dist_le_mul (u j) (v j)
        _ = ‖(u - v) j‖ := by rw [one_mul, dist_eq_norm, PiLp.sub_apply]
        _ ≤ ‖u - v‖ := PiLp.norm_apply_le (u - v) j
    linarith [Finset.le_sup' (fun k ↦ φ (v k)) hj]
  exact ⟨by simpa only [dist_eq_norm] using haux x y,
    by simpa only [dist_eq_norm, norm_sub_rev] using haux y x⟩

variable {ι : Type*} {s : Finset ι} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : ι → Ω → ℝ}

private lemma measureReal_sup'_comp_ge_integral_add_le_exp (hs : s.Nonempty)
    (hIndep : iIndepFun (fun i : ↥s ↦ Z i) μ) (hLaw : ∀ i ∈ s, HasLaw (Z i) (gaussianReal 0 1) μ)
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', s.sup' hs (fun i ↦ φ (Z i ω')) ∂μ + t ≤
        s.sup' hs (fun i ↦ φ (Z i ω))} ≤ Real.exp (-t ^ 2 / 2) := by
  let ν : Measure (↥s → ℝ) := Measure.pi fun _ : ↥s ↦ gaussianReal 0 1
  let hU := univ_subtype_nonempty hs
  let M : (↥s → ℝ) → ℝ := fun x ↦ (Finset.univ : Finset ↥s).sup' hU (fun i ↦ φ (x i))
  let Φ : Ω → (↥s → ℝ) := fun ω i ↦ Z i.1 ω
  have hPi : HasLaw Φ ν μ := hIndep.hasLaw_pi fun i ↦ hLaw i.1 i.2
  have hcontM : Continuous M :=
    Continuous.finset_sup'_apply hU fun i _ ↦ hφ.continuous.comp (continuous_apply i)
  have hcomp : ∀ ω, M (Φ ω) = s.sup' hs (fun i ↦ φ (Z i ω)) := fun ω ↦
    sup'_univ_subtype_eq hs (fun i ↦ φ (Z i ω))
  have hmean : ∫ ω', s.sup' hs (fun i ↦ φ (Z i ω')) ∂μ = ∫ y, M y ∂ν := by
    rw [show (fun ω' ↦ s.sup' hs (fun i ↦ φ (Z i ω'))) = M ∘ Φ from
      funext fun ω' ↦ (hcomp ω').symm]
    exact hPi.integral_comp hcontM.aestronglyMeasurable
  have hmeas_set : MeasurableSet {x : ↥s → ℝ | t ≤ M x - ∫ y, M y ∂ν} :=
    (isClosed_le continuous_const (hcontM.sub continuous_const)).measurableSet
  have hev : {ω | ∫ ω', s.sup' hs (fun i ↦ φ (Z i ω')) ∂μ + t ≤ s.sup' hs (fun i ↦ φ (Z i ω))} =
      {ω | t ≤ M (Φ ω) - ∫ y, M y ∂ν} := by
    ext ω; simp only [Set.mem_ofPred_eq, hmean, hcomp ω]; constructor <;> intro h <;> linarith
  have hlipM : LipschitzWith 1 (fun x : EuclideanSpace ℝ ↥s ↦ M x.ofLp) :=
    lipschitzWith_one_sup'_comp hU hφ
  rw [hev, hPi.measureReal_eq hmeas_set]
  simpa using
    ProbabilityTheory.measureReal_pi_gaussianReal_sub_integral_ge_le_of_lipschitzWith hlipM ht

/-- One-sided Gaussian concentration (`≤` form) for the maximum of independent standard normals. -/
theorem measureReal_sup'_ge_integral_add_le_exp (hs : s.Nonempty)
    (hIndep : iIndepFun (fun i : ↥s ↦ Z i) μ) (hLaw : ∀ i ∈ s, HasLaw (Z i) (gaussianReal 0 1) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', s.sup' hs (fun i ↦ Z i ω') ∂μ + t ≤ s.sup' hs (fun i ↦ Z i ω)} ≤
      Real.exp (-t ^ 2 / 2) :=
  measureReal_sup'_comp_ge_integral_add_le_exp hs hIndep hLaw LipschitzWith.id ht

/-- One-sided Gaussian concentration (`<` form) for the maximum of independent standard normals. -/
theorem measureReal_sup'_gt_integral_add_le_exp (hs : s.Nonempty)
    (hIndep : iIndepFun (fun i : ↥s ↦ Z i) μ) (hLaw : ∀ i ∈ s, HasLaw (Z i) (gaussianReal 0 1) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | ∫ ω', s.sup' hs (fun i ↦ Z i ω') ∂μ + t < s.sup' hs (fun i ↦ Z i ω)} ≤
      Real.exp (-t ^ 2 / 2) := by
  obtain ⟨i₀, hi₀⟩ := hs
  have : IsProbabilityMeasure μ := (hLaw i₀ hi₀).isProbabilityMeasure
  refine (measureReal_mono ?_).trans
    (measureReal_sup'_ge_integral_add_le_exp ⟨i₀, hi₀⟩ hIndep hLaw ht)
  intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; exact hω.le

/-- Strict-positivity corollary (`0 < t`) for the upper tail of `max_{i ∈ s} Z_i`. -/
theorem measureReal_sup'_gt_integral_add_le_exp_of_pos (hs : s.Nonempty)
    (hIndep : iIndepFun (fun i : ↥s ↦ Z i) μ) (hLaw : ∀ i ∈ s, HasLaw (Z i) (gaussianReal 0 1) μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | ∫ ω', s.sup' hs (fun i ↦ Z i ω') ∂μ + t < s.sup' hs (fun i ↦ Z i ω)} ≤
      Real.exp (-t ^ 2 / 2) := measureReal_sup'_gt_integral_add_le_exp hs hIndep hLaw ht.le

/-- Expected maximum absolute value bound `∫ ω, max_{i ∈ s} |Z_i(ω)| ∂μ ≤ √(2 log (2 |s|))`. -/
theorem integral_sup'_abs_gaussianReal_le [IsProbabilityMeasure μ] (hs : s.Nonempty)
    (hLaw : ∀ i ∈ s, HasLaw (Z i) (gaussianReal 0 1) μ) :
    ∫ ω, s.sup' hs (fun i ↦ |Z i ω|) ∂μ ≤ Real.sqrt (2 * Real.log (2 * s.card)) := by
  simpa using ProbabilityTheory.integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF hs
    (fun i hi ↦ hasSubgaussianMGF_gaussianReal_of_mem hLaw hi)

/-- Upper tail bound `μ.real {ω | √(2 log(2 |s|)) + t ≤ max_{i ∈ s} |Z_i|} ≤ 2 exp(-t² / 2)`. -/
theorem measureReal_sup'_abs_ge_sqrt_add_le_two_mul_exp [IsProbabilityMeasure μ] (hs : s.Nonempty)
    (hIndep : iIndepFun (fun i : ↥s ↦ Z i) μ) (hLaw : ∀ i ∈ s, HasLaw (Z i) (gaussianReal 0 1) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | Real.sqrt (2 * Real.log (2 * s.card)) + t ≤ s.sup' hs (fun i ↦ |Z i ω|)} ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have hmean := integral_sup'_abs_gaussianReal_le hs hLaw
  have hsub_set : {ω | Real.sqrt (2 * Real.log (2 * s.card)) + t ≤ s.sup' hs (fun i ↦ |Z i ω|)} ⊆
      {ω | ∫ ω', s.sup' hs (fun i ↦ |Z i ω'|) ∂μ + t ≤ s.sup' hs (fun i ↦ |Z i ω|)} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
  have hlip_abs : LipschitzWith 1 (fun r : ℝ ↦ |r|) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
    exact ⟨abs_sub_abs_le_abs_sub x y,
      by simpa only [abs_sub_comm] using abs_sub_abs_le_abs_sub y x⟩
  exact (measureReal_mono hsub_set).trans <|
    (measureReal_sup'_comp_ge_integral_add_le_exp hs hIndep hLaw hlip_abs ht).trans
      (by linarith [Real.exp_pos (-t ^ 2 / 2)])

end GaussianMaxima

/-! ### Box-constrained stochastic bilinear minimax problem and KKT residual -/

section BilinearGame

/-- The `n`-dimensional unit hypercube `[-1, 1]^n ⊆ EuclideanSpace ℝ (Fin n)`. -/
def unitBox (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}
/-- Definitional equality for `unitBox`. -/
lemma unitBox_def (n : ℕ) :
    unitBox n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1} := by rfl
/-- Coordinatewise membership characterization for `unitBox`. -/
@[simp, grind =] lemma mem_unitBox_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitBox n ↔ ∀ i : Fin n, x i ∈ Set.Icc (-1 : ℝ) 1 := by rfl
/-- The origin belongs to `unitBox n`. -/
lemma zero_mem_unitBox (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitBox n := by
  rw [mem_unitBox_iff]; exact fun _ ↦ ⟨by norm_num, by norm_num⟩
/-- Nonemptiness of `unitBox n`. -/
lemma unitBox_nonempty (n : ℕ) : (unitBox n).Nonempty := ⟨0, zero_mem_unitBox n⟩
/-- Convexity of `unitBox n`. -/
lemma unitBox_convex (n : ℕ) : Convex ℝ (unitBox n) := by
  intro x hx y hy a b ha hb hab; rw [mem_unitBox_iff] at hx hy ⊢
  exact fun i ↦ convex_Icc (-1 : ℝ) 1 (hx i) (hy i) ha hb hab
/-- Compactness of `unitBox n` in `EuclideanSpace ℝ (Fin n)`. -/
lemma unitBox_compact (n : ℕ) : IsCompact (unitBox n) := by
  have hpre : unitBox n = (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)) ⁻¹'
      (Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [mem_unitBox_iff, Set.mem_preimage, Set.mem_univ_pi, PiLp.coe_continuousLinearEquiv]
  rw [hpre]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
/-- Completeness of `unitBox n`. -/
lemma unitBox_complete (n : ℕ) : IsComplete (unitBox n) := (unitBox_compact n).isComplete

private lemma norm_sq_le_of_mem_unitBox {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ unitBox n) : ‖x‖ ^ 2 ≤ n := by
  rw [mem_unitBox_iff] at hx; rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by simp)
  rcases hx i with ⟨_, _⟩; rw [Real.norm_eq_abs, sq_abs]; nlinarith

/-- Coordinatewise Euclidean clipping projection onto `unitBox n = [-1, 1]^n`. -/
def projUnitBox (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ max (-1 : ℝ) (min 1 (x i)))
/-- Unapplied definitional equality for `projUnitBox`. -/
lemma projUnitBox_def (n : ℕ) : projUnitBox n =
    fun x : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (fun i ↦ max (-1 : ℝ) (min 1 (x i))) := by rfl
/-- Coordinatewise evaluation of `projUnitBox`. -/
@[simp, grind =] lemma projUnitBox_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projUnitBox n x i = max (-1 : ℝ) (min 1 (x i)) := by rfl
/-- The clipped vector `projUnitBox n x` belongs to `unitBox n`. -/
lemma projUnitBox_mem_unitBox (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projUnitBox n x ∈ unitBox n := by
  rw [mem_unitBox_iff]; intro i; rw [projUnitBox_apply]
  exact ⟨le_max_left (-1 : ℝ) (min 1 (x i)), max_le (by norm_num) (min_le_left 1 (x i))⟩

/-- Obtuse-angle variational characterization of `projUnitBox n` on `unitBox n`. -/
theorem inner_sub_projUnitBox_le_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ unitBox n) :
    inner ℝ (x - projUnitBox n x) (y - projUnitBox n x) ≤ 0 := by
  rw [mem_unitBox_iff] at hy; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  simp only [Pi.star_apply, star_trivial, PiLp.sub_apply, projUnitBox_apply]
  rcases hy i with ⟨hylo, hyhi⟩
  rcases lt_trichotomy (x i) (-1 : ℝ) with hlt | heq | hgt
  · rw [min_eq_right (by linarith), max_eq_left hlt.le]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  · rw [heq]; norm_num
  · rcases le_or_gt (x i) 1 with hle1 | hgt1
    · rw [min_eq_right hle1, max_eq_right hgt.le]; simp
    · have hmax : max (-1 : ℝ) 1 = 1 := by norm_num
      rw [min_eq_left hgt1.le, hmax]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- Identification of `projUnitBox n` with the canonical Hilbert projection onto `unitBox n`. -/
theorem projUnitBox_eq_hilbertProjection (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    projUnitBox n x = GameTheory.hilbertProjection (unitBox n)
      (unitBox_nonempty n) (unitBox_complete n) (unitBox_convex n) x :=
  (GameTheory.eq_hilbertProjection_iff
    (unitBox_nonempty n) (unitBox_complete n) (unitBox_convex n)).mpr
    ⟨projUnitBox_mem_unitBox n x, fun _ hy ↦ inner_sub_projUnitBox_le_zero n x hy⟩

variable {n : ℕ}

private lemma inner_toEuclideanLin_eq_inner_transpose
    (A : Matrix (Fin n) (Fin n) ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin A y) = inner ℝ (Matrix.toEuclideanLin A.transpose x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose, dotProduct_comm]

/-- Deterministic bilinear minimax objective `xᵀ A y + bᵀ x + cᵀ y`. -/
noncomputable def bilinearObj (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (Matrix.toEuclideanLin A y) + inner ℝ b x + inner ℝ c y
/-- Unapplied definitional equality for `bilinearObj`. -/
lemma bilinearObj_def (A : Matrix (Fin n) (Fin n) ℝ) (b c : EuclideanSpace ℝ (Fin n)) :
    bilinearObj A b c =
      fun x y ↦ inner ℝ x (Matrix.toEuclideanLin A y) + inner ℝ b x + inner ℝ c y := by rfl
/-- Pointwise evaluation of `bilinearObj`. -/
@[simp, grind =] lemma bilinearObj_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) : bilinearObj A b c x y =
      inner ℝ x (Matrix.toEuclideanLin A y) + inner ℝ b x + inner ℝ c y := by rfl

/-- Sample objective `xᵀ A y + (b + ξx)ᵀ x + (c + ξy)ᵀ y` for the stochastic bilinear game. -/
noncomputable def stochasticBilinearSample (A : Matrix (Fin n) (Fin n) ℝ)
    (b c ξx ξy x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (Matrix.toEuclideanLin A y) + inner ℝ (b + ξx) x + inner ℝ (c + ξy) y
/-- Unapplied definitional equality for `stochasticBilinearSample`. -/
lemma stochasticBilinearSample_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : EuclideanSpace ℝ (Fin n)) : stochasticBilinearSample A b c = fun ξx ξy x y ↦
      inner ℝ x (Matrix.toEuclideanLin A y) + inner ℝ (b + ξx) x + inner ℝ (c + ξy) y := by rfl
/-- Pointwise evaluation of `stochasticBilinearSample`. -/
@[simp, grind =] lemma stochasticBilinearSample_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (b c ξx ξy x y : EuclideanSpace ℝ (Fin n)) : stochasticBilinearSample A b c ξx ξy x y =
      inner ℝ x (Matrix.toEuclideanLin A y) + inner ℝ (b + ξx) x + inner ℝ (c + ξy) y := by rfl

/-- Single-perturbation bilinear sample `xᵀ A y + (b + ξ)ᵀ x + (c + ξ)ᵀ y`. -/
noncomputable def stochasticBilinearPerturb (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y ξ : EuclideanSpace ℝ (Fin n)) : ℝ := stochasticBilinearSample A b c ξ ξ x y
/-- Unapplied definitional equality for `stochasticBilinearPerturb`. -/
lemma stochasticBilinearPerturb_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : EuclideanSpace ℝ (Fin n)) :
    stochasticBilinearPerturb A b c = fun x y ξ ↦ stochasticBilinearSample A b c ξ ξ x y := by rfl
/-- Pointwise evaluation of `stochasticBilinearPerturb`. -/
@[simp, grind =] lemma stochasticBilinearPerturb_apply (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y ξ : EuclideanSpace ℝ (Fin n)) : stochasticBilinearPerturb A b c x y ξ =
      inner ℝ x (Matrix.toEuclideanLin A y) + inner ℝ (b + ξ) x + inner ℝ (c + ξ) y := by rfl

/-- Under zero-mean integrable noise `(ξx, ξy)`, `E[stochasticBilinearSample] = bilinearObj`. -/
theorem stochasticObjective_stochasticBilinearSample_eq
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (A : Matrix (Fin n) (Fin n) ℝ) (b c : EuclideanSpace ℝ (Fin n))
    {ξx ξy : Ξ → EuclideanSpace ℝ (Fin n)} (hIntX : Integrable ξx ν) (hIntY : Integrable ξy ν)
    (hMeanX : ∫ ω, ξx ω ∂ν = 0) (hMeanY : ∫ ω, ξy ω ∂ν = 0) (x y : EuclideanSpace ℝ (Fin n)) :
    stochasticObjective (fun x' y' ω ↦ stochasticBilinearSample A b c (ξx ω) (ξy ω) x' y') ν x y =
      bilinearObj A b c x y := by
  rw [stochasticObjective_apply, bilinearObj_apply]
  let c₀ : ℝ := inner ℝ x (Matrix.toEuclideanLin A y) + inner ℝ b x + inner ℝ c y
  have hlinX : Integrable (fun ω ↦ inner ℝ x (ξx ω)) ν := (innerSL ℝ x).integrable_comp hIntX
  have hlinY : Integrable (fun ω ↦ inner ℝ y (ξy ω)) ν := (innerSL ℝ y).integrable_comp hIntY
  have hintX : ∫ ω, inner ℝ x (ξx ω) ∂ν = 0 := by
    simpa [hMeanX] using (innerSL ℝ x).integral_comp_comm hIntX
  have hintY : ∫ ω, inner ℝ y (ξy ω) ∂ν = 0 := by
    simpa [hMeanY] using (innerSL ℝ y).integral_comp_comm hIntY
  have heq : (fun ω ↦ stochasticBilinearSample A b c (ξx ω) (ξy ω) x y) =
      fun ω ↦ c₀ + (inner ℝ x (ξx ω) + inner ℝ y (ξy ω)) := funext fun ω ↦ by
    rw [stochasticBilinearSample_apply, inner_add_left, inner_add_left,
      real_inner_comm (ξx ω) x, real_inner_comm (ξy ω) y]; dsimp [c₀]; ring
  have hsplit := integral_add (μ := ν) (integrable_const c₀) (hlinX.add hlinY)
  rw [heq]; refine hsplit.trans ?_; dsimp only [Pi.add_apply]
  rw [integral_const, probReal_univ, one_smul, integral_add hlinX hlinY, hintX, hintY]; ring

/-- Under zero-mean integrable perturbation `ν`, `E[stochasticBilinearPerturb] = bilinearObj`. -/
theorem stochasticObjective_stochasticBilinearPerturb_eq
    {ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure ν]
    (A : Matrix (Fin n) (Fin n) ℝ) (b c : EuclideanSpace ℝ (Fin n))
    (hInt : Integrable id ν) (hMean : ∫ ξ, ξ ∂ν = 0) (x y : EuclideanSpace ℝ (Fin n)) :
    stochasticObjective (stochasticBilinearPerturb A b c) ν x y = bilinearObj A b c x y :=
  stochasticObjective_stochasticBilinearSample_eq A b c hInt hInt hMean hMean x y

private lemma bilinearObj_sub_left (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x x' y : EuclideanSpace ℝ (Fin n)) :
    bilinearObj A b c x' y - bilinearObj A b c x y =
      inner ℝ (Matrix.toEuclideanLin A y + b) (x' - x) := by
  simp only [bilinearObj_apply]; rw [inner_add_left, inner_sub_right, inner_sub_right,
    real_inner_comm (Matrix.toEuclideanLin A y) x', real_inner_comm (Matrix.toEuclideanLin A y) x]
  ring
private lemma bilinearObj_sub_right (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y y' : EuclideanSpace ℝ (Fin n)) :
    bilinearObj A b c x y' - bilinearObj A b c x y =
      inner ℝ (Matrix.toEuclideanLin A.transpose x + c) (y' - y) := by
  simp only [bilinearObj_apply]; rw [inner_toEuclideanLin_eq_inner_transpose A x y',
    inner_toEuclideanLin_eq_inner_transpose A x y, inner_add_left, inner_sub_right, inner_sub_right]
  ring

/-- Box-constrained bilinear minimax game packaged as a `ConvexConcaveProblem` for `0 < n`. -/
noncomputable def bilinearSaddleProblem (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (b c : EuclideanSpace ℝ (Fin n)) :
    ConvexConcaveProblem (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) where
  domX := unitBox n
  domY := unitBox n
  domX_nonempty := unitBox_nonempty n
  domX_compact := unitBox_compact n
  domX_convex := unitBox_convex n
  domY_nonempty := unitBox_nonempty n
  domY_compact := unitBox_compact n
  domY_convex := unitBox_convex n
  zero_mem_domX := zero_mem_unitBox n
  zero_mem_domY := zero_mem_unitBox n
  obj := bilinearObj A b c
  obj_convex y _ := ⟨unitBox_convex n, fun x₁ _ x₂ _ α β _ _ hαβ ↦ by
    simp only [bilinearObj_apply, inner_add_left, inner_smul_left, inner_add_right,
      inner_smul_right, conj_trivial, smul_eq_mul]
    have h1 : α * inner ℝ c y + β * inner ℝ c y = inner ℝ c y := by rw [← add_mul, hαβ, one_mul]
    linarith⟩
  obj_concave x _ := ⟨unitBox_convex n, fun y₁ _ y₂ _ α β _ _ hαβ ↦ by
    simp only [bilinearObj_apply, map_add, map_smul, inner_add_right, inner_smul_right,
      smul_eq_mul]
    have h1 : α * inner ℝ b x + β * inner ℝ b x = inner ℝ b x := by rw [← add_mul, hαβ, one_mul]
    linarith⟩
  obj_continuous := Continuous.continuousOn <| by
    have hA := (Matrix.toEuclideanLin A).continuous_of_finiteDimensional
    exact ((continuous_fst.inner (hA.comp continuous_snd)).add
      (continuous_const.inner continuous_fst)).add (continuous_const.inner continuous_snd)
  gradOp z := WithLp.toLp 2 (Matrix.toEuclideanLin A (WithLp.ofLp z).2 + b,
    -(Matrix.toEuclideanLin A.transpose (WithLp.ofLp z).1 + c))
  gradOp_subgrad x _ y _ := ⟨fun x' _ ↦ by linarith [bilinearObj_sub_left A b c x x' y],
    fun y' _ ↦ by
      change bilinearObj A b c x y' ≤
        bilinearObj A b c x y + inner ℝ (-(Matrix.toEuclideanLin A.transpose x + c)) (y - y')
      rw [inner_neg_left, show y - y' = -(y' - y) by abel, inner_neg_right, neg_neg]
      linarith [bilinearObj_sub_right A b c x y y']⟩
  domRadius := Real.sqrt n
  domRadius_pos := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  half_norm_sq_le x hx y hy := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.toLp_fst, WithLp.toLp_snd]
    linarith [norm_sq_le_of_mem_unitBox hx, norm_sq_le_of_mem_unitBox hy]

/-- Minimization domain of `bilinearSaddleProblem`. -/
@[simp] lemma bilinearSaddleProblem_domX (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : EuclideanSpace ℝ (Fin n)) : (bilinearSaddleProblem hn A b c).domX = unitBox n := by rfl
/-- Maximization domain of `bilinearSaddleProblem`. -/
@[simp] lemma bilinearSaddleProblem_domY (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : EuclideanSpace ℝ (Fin n)) : (bilinearSaddleProblem hn A b c).domY = unitBox n := by rfl
/-- Objective function of `bilinearSaddleProblem`. -/
@[simp] lemma bilinearSaddleProblem_obj (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : EuclideanSpace ℝ (Fin n)) :
    (bilinearSaddleProblem hn A b c).obj = bilinearObj A b c := by rfl
/-- Saddle gradient operator of `bilinearSaddleProblem`. -/
@[simp] lemma bilinearSaddleProblem_gradOp (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : EuclideanSpace ℝ (Fin n))
    (z : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    (bilinearSaddleProblem hn A b c).gradOp z = WithLp.toLp 2
      (Matrix.toEuclideanLin A (WithLp.ofLp z).2 + b,
       -(Matrix.toEuclideanLin A.transpose (WithLp.ofLp z).1 + c)) := by rfl
/-- Domain radius of `bilinearSaddleProblem`. -/
@[simp] lemma bilinearSaddleProblem_domRadius (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (b c : EuclideanSpace ℝ (Fin n)) :
    (bilinearSaddleProblem hn A b c).domRadius = Real.sqrt n := by rfl

/-- Squared KKT residual `‖x - Π_{C^n}(x - (A y + b))‖² + ‖y - Π_{C^n}(y + (Aᵀ x + c))‖²`. -/
noncomputable def bilinearKKTResidualSq (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - projUnitBox n (x - (Matrix.toEuclideanLin A y + b))‖ ^ 2 +
    ‖y - projUnitBox n (y + (Matrix.toEuclideanLin A.transpose x + c))‖ ^ 2
/-- Definitional equality for `bilinearKKTResidualSq`. -/
lemma bilinearKKTResidualSq_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) : bilinearKKTResidualSq A b c x y =
      ‖x - projUnitBox n (x - (Matrix.toEuclideanLin A y + b))‖ ^ 2 +
        ‖y - projUnitBox n (y + (Matrix.toEuclideanLin A.transpose x + c))‖ ^ 2 := by rfl
/-- KKT residual `√(bilinearKKTResidualSq A b c x y)` for the box-constrained bilinear game. -/
noncomputable def bilinearKKTResidual (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) : ℝ := Real.sqrt (bilinearKKTResidualSq A b c x y)
/-- Definitional equality for `bilinearKKTResidual`. -/
lemma bilinearKKTResidual_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) :
    bilinearKKTResidual A b c x y = Real.sqrt (bilinearKKTResidualSq A b c x y) := by rfl
/-- Squared identity `bilinearKKTResidual A b c x y ^ 2 = bilinearKKTResidualSq A b c x y`. -/
@[simp] lemma sq_bilinearKKTResidual (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) :
    bilinearKKTResidual A b c x y ^ 2 = bilinearKKTResidualSq A b c x y := by
  rw [bilinearKKTResidual_def, bilinearKKTResidualSq_def]; exact Real.sq_sqrt (by positivity)

/-- Symmetric-matrix squared KKT residual `‖x - Π(x - (A y + b))‖² + ‖y - Π(y + (A x + c))‖²`. -/
noncomputable def bilinearSymmKKTResidualSq (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x - projUnitBox n (x - (Matrix.toEuclideanLin A y + b))‖ ^ 2 +
    ‖y - projUnitBox n (y + (Matrix.toEuclideanLin A x + c))‖ ^ 2
/-- Definitional equality for `bilinearSymmKKTResidualSq`. -/
lemma bilinearSymmKKTResidualSq_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) : bilinearSymmKKTResidualSq A b c x y =
      ‖x - projUnitBox n (x - (Matrix.toEuclideanLin A y + b))‖ ^ 2 +
        ‖y - projUnitBox n (y + (Matrix.toEuclideanLin A x + c))‖ ^ 2 := by rfl
/-- Symmetric-matrix KKT residual `√(bilinearSymmKKTResidualSq A b c x y)`. -/
noncomputable def bilinearSymmKKTResidual (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) : ℝ := Real.sqrt (bilinearSymmKKTResidualSq A b c x y)
/-- Definitional equality for `bilinearSymmKKTResidual`. -/
lemma bilinearSymmKKTResidual_def (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) :
    bilinearSymmKKTResidual A b c x y = Real.sqrt (bilinearSymmKKTResidualSq A b c x y) := by rfl
/-- Squared identity `bilinearSymmKKTResidual A b c x y ^ 2 = bilinearSymmKKTResidualSq A b c x y`.
-/
@[simp] lemma sq_bilinearSymmKKTResidual (A : Matrix (Fin n) (Fin n) ℝ)
    (b c x y : EuclideanSpace ℝ (Fin n)) :
    bilinearSymmKKTResidual A b c x y ^ 2 = bilinearSymmKKTResidualSq A b c x y := by
  rw [bilinearSymmKKTResidual_def, bilinearSymmKKTResidualSq_def]
  exact Real.sq_sqrt (by positivity)
/-- When `A` is symmetric, `bilinearSymmKKTResidual` agrees with `bilinearKKTResidual`. -/
theorem bilinearSymmKKTResidual_eq_of_isSymm {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (b c x y : EuclideanSpace ℝ (Fin n)) :
    bilinearSymmKKTResidual A b c x y = bilinearKKTResidual A b c x y := by
  rw [bilinearSymmKKTResidual_def, bilinearKKTResidual_def,
    bilinearSymmKKTResidualSq_def, bilinearKKTResidualSq_def, hA.eq]

private lemma projUnitBox_sub_eq_self_iff (g x : EuclideanSpace ℝ (Fin n)) :
    projUnitBox n (x - g) = x ↔ x ∈ unitBox n ∧ ∀ x' ∈ unitBox n, 0 ≤ inner ℝ g (x' - x) := by
  have hv := GameTheory.isVariationalInequalitySol_iff_hilbertProjection_eq
    (K := unitBox n) (unitBox_nonempty n) (unitBox_complete n) (unitBox_convex n)
    (G := fun _ ↦ g) zero_lt_one (x := x)
  rw [one_smul, ← projUnitBox_eq_hilbertProjection, GameTheory.isVariationalInequalitySol_iff] at hv
  exact hv.symm

/-- Vanishing of `bilinearKKTResidual A b c x y` is equivalent to `(x, y)` belonging to
`unitBox n × unitBox n` and forming a saddle point of `bilinearObj A b c`. -/
theorem bilinearKKTResidual_eq_zero_iff_isSaddlePointOn
    (A : Matrix (Fin n) (Fin n) ℝ) (b c x y : EuclideanSpace ℝ (Fin n)) :
    bilinearKKTResidual A b c x y = 0 ↔
      x ∈ unitBox n ∧ y ∈ unitBox n ∧
        IsSaddlePointOn (unitBox n) (unitBox n) (bilinearObj A b c) x y := by
  have hnn : 0 ≤ bilinearKKTResidualSq A b c x y := by rw [bilinearKKTResidualSq_def]; positivity
  rw [bilinearKKTResidual_def, Real.sqrt_eq_zero hnn, bilinearKKTResidualSq_def]
  let gx : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin A y + b
  let gy : EuclideanSpace ℝ (Fin n) := -(Matrix.toEuclideanLin A.transpose x + c)
  rw [show y + (Matrix.toEuclideanLin A.transpose x + c) = y - gy by dsimp [gy]; abel]
  have hsq : ‖x - projUnitBox n (x - gx)‖ ^ 2 + ‖y - projUnitBox n (y - gy)‖ ^ 2 = 0 ↔
      projUnitBox n (x - gx) = x ∧ projUnitBox n (y - gy) = y := by
    refine ⟨fun h ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy]; simp⟩
    have h1 : ‖x - projUnitBox n (x - gx)‖ = 0 := by
      nlinarith [sq_nonneg ‖x - projUnitBox n (x - gx)‖, sq_nonneg ‖y - projUnitBox n (y - gy)‖,
        norm_nonneg (x - projUnitBox n (x - gx))]
    have h2 : ‖y - projUnitBox n (y - gy)‖ = 0 := by
      nlinarith [sq_nonneg ‖x - projUnitBox n (x - gx)‖, sq_nonneg ‖y - projUnitBox n (y - gy)‖,
        norm_nonneg (y - projUnitBox n (y - gy))]
    exact ⟨(sub_eq_zero.mp (norm_eq_zero.mp h1)).symm, (sub_eq_zero.mp (norm_eq_zero.mp h2)).symm⟩
  rw [hsq, projUnitBox_sub_eq_self_iff, projUnitBox_sub_eq_self_iff]
  refine ⟨fun ⟨⟨hx, hxmin⟩, ⟨hy, hymax⟩⟩ ↦ ⟨hx, hy, fun x' hx' y' hy' ↦ ?_⟩,
    fun ⟨hx, hy, hs⟩ ↦ ⟨⟨hx, fun x' hx' ↦ ?_⟩, ⟨hy, fun y' hy' ↦ ?_⟩⟩⟩
  · have h1 := hxmin x' hx'; have h2 := hymax y' hy'
    dsimp [gx] at h1; dsimp [gy] at h2
    rw [← bilinearObj_sub_left A b c x x' y] at h1
    rw [inner_neg_left, ← bilinearObj_sub_right A b c x y y'] at h2; linarith
  · dsimp [gx]; rw [← bilinearObj_sub_left A b c x x' y]; linarith [hs x' hx' y hy]
  · dsimp [gy]; rw [inner_neg_left, ← bilinearObj_sub_right A b c x y y']; linarith [hs x hx y' hy']

/-- For symmetric `A`, vanishing of `bilinearSymmKKTResidual A b c x y` is equivalent to `(x, y)`
belonging to `unitBox n × unitBox n` and forming a saddle point of `bilinearObj A b c`. -/
theorem bilinearSymmKKTResidual_eq_zero_iff_isSaddlePointOn
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (b c x y : EuclideanSpace ℝ (Fin n)) :
    bilinearSymmKKTResidual A b c x y = 0 ↔
      x ∈ unitBox n ∧ y ∈ unitBox n ∧
        IsSaddlePointOn (unitBox n) (unitBox n) (bilinearObj A b c) x y := by
  rw [bilinearSymmKKTResidual_eq_of_isSymm hA, bilinearKKTResidual_eq_zero_iff_isSaddlePointOn]

end BilinearGame

end Papers.arxiv_2106_10022

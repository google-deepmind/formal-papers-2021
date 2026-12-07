module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Cameron, Jason Hartford, Taylor
   Lundy, Kevin Leyton-Brown, "The Perils of Learning Before Optimizing", arXiv:2106.10349 (v2),
   https://arxiv.org/abs/2106.10349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.PriceOfCorrelation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision-Focused vs. Two-Stage Optimization, Price of Correlation, and Suboptimality

Core framework definitions and foundational results comparing decision-focused (end-to-end)
learning against two-stage (predict-then-optimize) stochastic programming under standard Lean
axioms, formalizing the opening theory of Cameron, Hartford, Lundy, and Leyton-Brown
(*The Perils of Learning Before Optimizing*, `arXiv:2106.10349v2`).

## Main declarations

- `taskLoss`, `measureTaskLoss`, `IsStochasticOptimal`, `IsMeasureStochasticOptimal`,
  `twoStageProxyLoss`, `IsTwoStageOptimal`, `IsEndToEndOptimal`, `IsMeasureEndToEndOptimal`,
  `priceOfCorrelation`, `elementwiseObjective`, `mse_minimized_at_expectation`: stochastic,
  two-stage proxy, and end-to-end optimality framework, Price of Correlation, elementwise
  bivariate objective, and Bayes optimality of the expectation under mean squared error.
- `lemma_corr_gap_proxy_eq`, `lemma_corr_gap`, `lemma_corr_gap_multilinear_ext`: identity of the
  two-stage multilinear proxy and independent-marginal stochastic program over Boolean targets.
- `prop_e2e_not_opt_inf_cost`, `prop_e2e_not_opt_bool`, `prop_e2e_not_opt_real`,
  `prop_e2e_not_opt`: strict suboptimality of end-to-end learning under extended-real
  $\infty$-cost matrices, finite Boolean cost matrices ($\Omega(C)$ gap for $C > 2$), and real
  objectives.

## Source correspondence

Corresponds to `main.tex` (`\ref{sec:theory}`, `\ref{eqn:1}`,
Price of Correlation definition, `\ref{lemma:corr_gap}`, `\ref{prop:e2e-not-opt}`,
`\ref{eqn:element_wise}`) and `appendix.tex` (proofs of
`\ref{lemma:corr_gap}` and `\ref{prop:e2e-not-opt}` in `arXiv:2106.10349v2`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2106_10349

/-! ### 1. Decision-Focused vs. Two-Stage Framework and Price of Correlation -/

section Framework
variable {Y Z : Type*}

/-- Downstream discrete stochastic loss $\mathcal{L}(z; x) = \mathbb{E}_{y \sim \mu}[f(y, z)]$
for target distribution `μ : PMF Y`, objective `f : Y → Z → ℝ`, and decision `z : Z`. -/
noncomputable def taskLoss (μ : PMF Y) (f : Y → Z → ℝ) (z : Z) : ℝ :=
  Optimization.stochasticLoss μ f z
theorem taskLoss_def (μ : PMF Y) (f : Y → Z → ℝ) :
    taskLoss μ f = Optimization.stochasticLoss μ f := by rfl
@[simp, grind =] theorem taskLoss_apply (μ : PMF Y) (f : Y → Z → ℝ) (z : Z) :
    taskLoss μ f z = Optimization.stochasticLoss μ f z := by rfl
/-- Finite-outcome sum formula for `taskLoss` when `[Fintype Y]`. -/
theorem taskLoss_eq_sum [Fintype Y] (μ : PMF Y) (f : Y → Z → ℝ) (z : Z) :
    taskLoss μ f z = ∑ y : Y, (μ y).toReal * f y z := Optimization.stochasticLoss_eq_sum μ f z

/-- Measure-theoretic downstream stochastic task loss $z \mapsto \int_Y f(y, z) \, d\mu(y)$. -/
noncomputable def measureTaskLoss [MeasurableSpace Y] (μ : Measure Y) (f : Y → Z → ℝ)
    (z : Z) : ℝ := Optimization.measureStochasticLoss μ f z
theorem measureTaskLoss_def [MeasurableSpace Y] (μ : Measure Y) (f : Y → Z → ℝ) :
    measureTaskLoss μ f = Optimization.measureStochasticLoss μ f := by rfl
@[simp, grind =] theorem measureTaskLoss_apply [MeasurableSpace Y] (μ : Measure Y)
    (f : Y → Z → ℝ) (z : Z) : measureTaskLoss μ f z = ∫ y, f y z ∂μ := by
  exact Optimization.measureStochasticLoss_apply μ f z
/-- Compatibility of `measureTaskLoss` on `μ.toMeasure` with discrete `taskLoss`. -/
theorem measureTaskLoss_toMeasure [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (μ : PMF Y) (f : Y → Z → ℝ) (z : Z) (hf : Integrable (fun y ↦ f y z) μ.toMeasure) :
    measureTaskLoss μ.toMeasure f z = taskLoss μ f z := by
  exact Optimization.measureStochasticLoss_toMeasure μ f z hf

/-- Decision `zStar` minimizes the discrete stochastic task loss `taskLoss μ f` over `G`. -/
def IsStochasticOptimal (μ : PMF Y) (f : Y → Z → ℝ) (G : Set Z) (zStar : Z) : Prop :=
  Optimization.IsStochasticOpt μ f G zStar
theorem isStochasticOptimal_def (μ : PMF Y) (f : Y → Z → ℝ) (G : Set Z) (zStar : Z) :
    IsStochasticOptimal μ f G zStar = Optimization.IsStochasticOpt μ f G zStar := by rfl
@[simp, grind =] theorem isStochasticOptimal_iff {μ : PMF Y} {f : Y → Z → ℝ} {G : Set Z}
    {zStar : Z} : IsStochasticOptimal μ f G zStar ↔
      zStar ∈ G ∧ ∀ w ∈ G, taskLoss μ f zStar ≤ taskLoss μ f w :=
  Optimization.isStochasticOpt_iff

/-- Decision `zStar` minimizes the measure-theoretic task loss `measureTaskLoss μ f` over `G`. -/
def IsMeasureStochasticOptimal [MeasurableSpace Y] (μ : Measure Y) (f : Y → Z → ℝ)
    (G : Set Z) (zStar : Z) : Prop := Optimization.IsMeasureStochasticOpt μ f G zStar
theorem isMeasureStochasticOptimal_def [MeasurableSpace Y] (μ : Measure Y) (f : Y → Z → ℝ)
    (G : Set Z) (zStar : Z) :
    IsMeasureStochasticOptimal μ f G zStar = Optimization.IsMeasureStochasticOpt μ f G zStar := by
  rfl
@[simp, grind =] theorem isMeasureStochasticOptimal_iff [MeasurableSpace Y] {μ : Measure Y}
    {f : Y → Z → ℝ} {G : Set Z} {zStar : Z} : IsMeasureStochasticOptimal μ f G zStar ↔
      zStar ∈ G ∧ ∀ w ∈ G, measureTaskLoss μ f zStar ≤ measureTaskLoss μ f w :=
  Optimization.isMeasureStochasticOpt_iff

/-- Deterministic two-stage proxy objective $\tilde{\mathcal{L}}(z; x) = f(\hat{y}, z)$. -/
def twoStageProxyLoss (f : Y → Z → ℝ) (yHat : Y) (z : Z) : ℝ := f yHat z
theorem twoStageProxyLoss_def (f : Y → Z → ℝ) (yHat : Y) :
    twoStageProxyLoss f yHat = f yHat := by rfl
@[simp, grind =] theorem twoStageProxyLoss_apply (f : Y → Z → ℝ) (yHat : Y) (z : Z) :
    twoStageProxyLoss f yHat z = f yHat z := by rfl

/-- Decision `zTwoStage` minimizes the deterministic proxy `f yHat` over feasible set `G`. -/
def IsTwoStageOptimal (f : Y → Z → ℝ) (yHat : Y) (G : Set Z) (zTwoStage : Z) : Prop :=
  Optimization.IsProxyOpt f yHat G zTwoStage
theorem isTwoStageOptimal_def (f : Y → Z → ℝ) (yHat : Y) (G : Set Z) (zTwoStage : Z) :
    IsTwoStageOptimal f yHat G zTwoStage = Optimization.IsProxyOpt f yHat G zTwoStage := by rfl
@[simp, grind =] theorem isTwoStageOptimal_iff {f : Y → Z → ℝ} {yHat : Y} {G : Set Z}
    {zTwoStage : Z} : IsTwoStageOptimal f yHat G zTwoStage ↔
      zTwoStage ∈ G ∧ ∀ w ∈ G, f yHat zTwoStage ≤ f yHat w :=
  Optimization.isProxyOpt_iff

/-- When `f₁ yHat` agrees on `G` with `taskLoss μ f₂`, two-stage proxy optimality is equivalent to
discrete stochastic optimality. -/
theorem isTwoStageOptimal_iff_isStochasticOptimal_of_eqOn {Y₁ Y₂ : Type*} {μ : PMF Y₂}
    {f₁ : Y₁ → Z → ℝ} {f₂ : Y₂ → Z → ℝ} {yHat : Y₁} {G : Set Z} {z : Z}
    (hEq : ∀ w ∈ G, f₁ yHat w = taskLoss μ f₂ w) :
    IsTwoStageOptimal f₁ yHat G z ↔ IsStochasticOptimal μ f₂ G z := by
  rw [isTwoStageOptimal_iff, isStochasticOptimal_iff]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun w hw ↦ by rw [← hEq z hz, ← hEq w hw]; exact h w hw⟩,
    fun ⟨hz, h⟩ ↦ ⟨hz, fun w hw ↦ by rw [hEq z hz, hEq w hw]; exact h w hw⟩⟩

/-- Measure-theoretic counterpart of `isTwoStageOptimal_iff_isStochasticOptimal_of_eqOn`. -/
theorem isTwoStageOptimal_iff_isMeasureStochasticOptimal_of_eqOn {Y₁ Y₂ : Type*}
    [MeasurableSpace Y₂] {μ : Measure Y₂} {f₁ : Y₁ → Z → ℝ} {f₂ : Y₂ → Z → ℝ} {yHat : Y₁}
    {G : Set Z} {z : Z} (hEq : ∀ w ∈ G, f₁ yHat w = measureTaskLoss μ f₂ w) :
    IsTwoStageOptimal f₁ yHat G z ↔ IsMeasureStochasticOptimal μ f₂ G z := by
  rw [isTwoStageOptimal_iff, isMeasureStochasticOptimal_iff]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, fun w hw ↦ by rw [← hEq z hz, ← hEq w hw]; exact h w hw⟩,
    fun ⟨hz, h⟩ ↦ ⟨hz, fun w hw ↦ by rw [hEq z hz, hEq w hw]; exact h w hw⟩⟩

/-- Decision `zE2E` is end-to-end optimal on `G` under `μ : PMF Y` if it is feasible, elicited as
a proxy minimizer of `f yHat` for some prediction `yHat`, and achieves minimal `taskLoss` among
all proxy-elicitable feasible decisions. -/
def IsEndToEndOptimal (μ : PMF Y) (f : Y → Z → ℝ) (G : Set Z) (zE2E : Z) : Prop :=
  zE2E ∈ G ∧ (∃ yHat, IsTwoStageOptimal f yHat G zE2E) ∧
    ∀ y' z', z' ∈ G → IsTwoStageOptimal f y' G z' → taskLoss μ f zE2E ≤ taskLoss μ f z'
theorem isEndToEndOptimal_def (μ : PMF Y) (f : Y → Z → ℝ) (G : Set Z) (zE2E : Z) :
    IsEndToEndOptimal μ f G zE2E = (zE2E ∈ G ∧ (∃ yHat, IsTwoStageOptimal f yHat G zE2E) ∧
      ∀ y' z', z' ∈ G → IsTwoStageOptimal f y' G z' →
        taskLoss μ f zE2E ≤ taskLoss μ f z') := by rfl
@[simp, grind =] theorem isEndToEndOptimal_iff {μ : PMF Y} {f : Y → Z → ℝ} {G : Set Z}
    {zE2E : Z} : IsEndToEndOptimal μ f G zE2E ↔
      zE2E ∈ G ∧ (∃ yHat, IsTwoStageOptimal f yHat G zE2E) ∧
        ∀ y' z', z' ∈ G → IsTwoStageOptimal f y' G z' →
          taskLoss μ f zE2E ≤ taskLoss μ f z' := by rfl

/-- If `f yHat` agrees with `taskLoss μ f` on `G`, any stochastically optimal `z ∈ G` is
end-to-end optimal. -/
theorem isEndToEndOptimal_of_isStochasticOptimal_of_eqOn {μ : PMF Y} {f : Y → Z → ℝ}
    {yHat : Y} {G : Set Z} {z : Z} (hzG : z ∈ G) (hz : IsStochasticOptimal μ f G z)
    (hEq : ∀ w ∈ G, f yHat w = taskLoss μ f w) : IsEndToEndOptimal μ f G z :=
  ⟨hzG, ⟨yHat, (isTwoStageOptimal_iff_isStochasticOptimal_of_eqOn hEq).2 hz⟩,
    fun _ z' hz' _ ↦ (isStochasticOptimal_iff.1 hz).2 z' hz'⟩

/-- If `f yHat` agrees globally with `taskLoss μ f`, any stochastically optimal `z ∈ G` is
end-to-end optimal. -/
theorem isEndToEndOptimal_of_isStochasticOptimal_of_eq {μ : PMF Y} {f : Y → Z → ℝ}
    {yHat : Y} {G : Set Z} {z : Z} (hzG : z ∈ G) (hz : IsStochasticOptimal μ f G z)
    (hEq : ∀ w, f yHat w = taskLoss μ f w) : IsEndToEndOptimal μ f G z :=
  isEndToEndOptimal_of_isStochasticOptimal_of_eqOn hzG hz fun w _ ↦ hEq w

/-- Measure-theoretic end-to-end optimality on `G` under `μ : Measure Y`. -/
def IsMeasureEndToEndOptimal [MeasurableSpace Y] (μ : Measure Y) (f : Y → Z → ℝ)
    (G : Set Z) (zE2E : Z) : Prop :=
  zE2E ∈ G ∧ (∃ yHat, IsTwoStageOptimal f yHat G zE2E) ∧
    ∀ y' z', z' ∈ G → IsTwoStageOptimal f y' G z' →
      measureTaskLoss μ f zE2E ≤ measureTaskLoss μ f z'
theorem isMeasureEndToEndOptimal_def [MeasurableSpace Y] (μ : Measure Y) (f : Y → Z → ℝ)
    (G : Set Z) (zE2E : Z) :
    IsMeasureEndToEndOptimal μ f G zE2E = (zE2E ∈ G ∧ (∃ yHat, IsTwoStageOptimal f yHat G zE2E) ∧
      ∀ y' z', z' ∈ G → IsTwoStageOptimal f y' G z' →
        measureTaskLoss μ f zE2E ≤ measureTaskLoss μ f z') := by rfl
@[simp, grind =] theorem isMeasureEndToEndOptimal_iff [MeasurableSpace Y] {μ : Measure Y}
    {f : Y → Z → ℝ} {G : Set Z} {zE2E : Z} : IsMeasureEndToEndOptimal μ f G zE2E ↔
      zE2E ∈ G ∧ (∃ yHat, IsTwoStageOptimal f yHat G zE2E) ∧
        ∀ y' z', z' ∈ G → IsTwoStageOptimal f y' G z' →
          measureTaskLoss μ f zE2E ≤ measureTaskLoss μ f z' := by rfl

/-- If `f yHat` agrees with `measureTaskLoss μ f` on `G`, any measure-stochastically optimal
`z ∈ G` is end-to-end optimal. -/
theorem isMeasureEndToEndOptimal_of_isMeasureStochasticOptimal_of_eqOn [MeasurableSpace Y]
    {μ : Measure Y} {f : Y → Z → ℝ} {yHat : Y} {G : Set Z} {z : Z} (hzG : z ∈ G)
    (hz : IsMeasureStochasticOptimal μ f G z)
    (hEq : ∀ w ∈ G, f yHat w = measureTaskLoss μ f w) : IsMeasureEndToEndOptimal μ f G z :=
  ⟨hzG, ⟨yHat, (isTwoStageOptimal_iff_isMeasureStochasticOptimal_of_eqOn hEq).2 hz⟩,
    fun _ z' hz' _ ↦ (isMeasureStochasticOptimal_iff.1 hz).2 z' hz'⟩

/-- If `f yHat` agrees globally with `measureTaskLoss μ f`, any measure-stochastically optimal
`z ∈ G` is end-to-end optimal. -/
theorem isMeasureEndToEndOptimal_of_isMeasureStochasticOptimal_of_eq [MeasurableSpace Y]
    {μ : Measure Y} {f : Y → Z → ℝ} {yHat : Y} {G : Set Z} {z : Z} (hzG : z ∈ G)
    (hz : IsMeasureStochasticOptimal μ f G z)
    (hEq : ∀ w, f yHat w = measureTaskLoss μ f w) : IsMeasureEndToEndOptimal μ f G z :=
  isMeasureEndToEndOptimal_of_isMeasureStochasticOptimal_of_eqOn hzG hz fun w _ ↦ hEq w

/-- Price of Correlation $\mathrm{POC} = \mathcal{L}(z') / \mathcal{L}(z^*)$, comparing an
independent-marginal surrogate solution `zIndep` against a stochastic optimum `zStar`. -/
noncomputable def priceOfCorrelation (μ : PMF Y) (f : Y → Z → ℝ) (zIndep zStar : Z) : ℝ :=
  Optimization.priceOfCorrelation μ f zIndep zStar
theorem priceOfCorrelation_def (μ : PMF Y) (f : Y → Z → ℝ) :
    priceOfCorrelation μ f = Optimization.priceOfCorrelation μ f := by rfl
@[simp, grind =] theorem priceOfCorrelation_apply (μ : PMF Y) (f : Y → Z → ℝ) (zIndep zStar : Z) :
    priceOfCorrelation μ f zIndep zStar = taskLoss μ f zIndep / taskLoss μ f zStar := by
  rw [priceOfCorrelation_def, Optimization.priceOfCorrelation_apply, taskLoss_apply,
    taskLoss_apply]

/-- Elementwise bivariate target-parameterized objective
$f((y_1, y_2), z) = \sum_{i=1}^d \gamma(y_{1,i}, y_{2,i}) f_i(z) + C$. -/
def elementwiseObjective {d : ℕ} {Z : Type*} (γ : ℝ × ℝ → ℝ) (f : Fin d → Z → ℝ) (C : ℝ)
    (y : (Fin d → ℝ) × (Fin d → ℝ)) (z : Z) : ℝ := ∑ i : Fin d, γ (y.1 i, y.2 i) * f i z + C
theorem elementwiseObjective_def {d : ℕ} {Z : Type*} (γ : ℝ × ℝ → ℝ) (f : Fin d → Z → ℝ) (C : ℝ) :
    elementwiseObjective γ f C = fun y z ↦ ∑ i : Fin d, γ (y.1 i, y.2 i) * f i z + C := by rfl
@[simp, grind =] theorem elementwiseObjective_apply {d : ℕ} {Z : Type*} (γ : ℝ × ℝ → ℝ)
    (f : Fin d → Z → ℝ) (C : ℝ) (y : (Fin d → ℝ) × (Fin d → ℝ)) (z : Z) :
    elementwiseObjective γ f C y z = ∑ i : Fin d, γ (y.1 i, y.2 i) * f i z + C := by rfl

/-- Bayes optimality of the expectation under mean squared error: for any square-integrable
real probability measure `μ`, `m = ∫ u, u ∂μ` uniquely minimizes `c ↦ ∫ y, (y - c) ^ 2 ∂μ`. -/
theorem mse_minimized_at_expectation (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hInt2 : Integrable (fun y : ℝ ↦ y ^ 2) μ) (hInt1 : Integrable id μ) (c : ℝ) :
    ((∫ y, (y - ∫ u, u ∂μ) ^ 2 ∂μ) ≤ ∫ y, (y - c) ^ 2 ∂μ) ∧
      (c ≠ ∫ u, u ∂μ → (∫ y, (y - ∫ u, u ∂μ) ^ 2 ∂μ) < ∫ y, (y - c) ^ 2 ∂μ) := by
  set m : ℝ := ∫ u, u ∂μ; have hIntY : Integrable (fun y : ℝ ↦ y) μ := hInt1
  have hSqM : Integrable (fun y : ℝ ↦ (y - m) ^ 2) μ := by
    have hEq : (fun y : ℝ ↦ (y - m) ^ 2) = fun y : ℝ ↦ (y ^ 2 - (2 * m) * y) + m ^ 2 :=
      funext fun y ↦ by ring
    rw [hEq]; exact (hInt2.sub (hIntY.const_mul (2 * m))).add (integrable_const (m ^ 2))
  have hLinInt : Integrable (fun y : ℝ ↦ 2 * (m - c) * (y - m)) μ :=
    (hIntY.sub (integrable_const m)).const_mul (2 * (m - c))
  have hZero : ∫ y, (y - m) ∂μ = 0 := by
    rw [integral_sub hIntY (integrable_const m), integral_const]; simp [m]
  have hDecomp : (∫ y, (y - c) ^ 2 ∂μ) = (∫ y, (y - m) ^ 2 ∂μ) + (m - c) ^ 2 := by
    have hShift : (fun y : ℝ ↦ (y - c) ^ 2) =
        fun y : ℝ ↦ (y - m) ^ 2 + (2 * (m - c) * (y - m) + (m - c) ^ 2) := funext fun y ↦ by ring
    rw [hShift, integral_add (f := fun y ↦ (y - m) ^ 2)
      (g := fun y ↦ 2 * (m - c) * (y - m) + (m - c) ^ 2) hSqM
      (hLinInt.add (integrable_const ((m - c) ^ 2))),
      integral_add (f := fun y ↦ 2 * (m - c) * (y - m)) (g := fun _ ↦ (m - c) ^ 2)
      hLinInt (integrable_const ((m - c) ^ 2)), integral_const_mul, hZero, integral_const]; simp
  exact ⟨by linarith [sq_nonneg (m - c)],
    fun hc ↦ by linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc.symm)]⟩

end Framework

/-! ### 2. Boolean Price of Correlation and Two-Stage Equivalence (`lemma:corr_gap`) -/

section BooleanPriceOfCorrelation

/-- Over Boolean random variables `Fin d → Bool`, the multilinear proxy objective evaluated at the
marginal expectation vector `pmfVecExpect μ boolVecToReal` is identical as a function of `z` to
the independent-marginal stochastic task loss `taskLoss (indepProductPMF μ) g`. -/
theorem lemma_corr_gap_proxy_eq {d : ℕ} {Z : Type*} (μ : PMF (Fin d → Bool))
    (g : (Fin d → Bool) → Z → ℝ) :
    (fun z ↦ Optimization.boolMultilinearExtension (fun b ↦ g b z)
      (Optimization.pmfVecExpect μ Optimization.boolVecToReal)) =
      taskLoss (Optimization.indepProductPMF μ) g := by
  funext z; rw [Optimization.boolMultilinearExtension_eq_pmfExpect_indepProductPMF,
    taskLoss_apply, Optimization.stochasticLoss_apply]

/-- Over Boolean random variables, two-stage optimality for the multilinear extension at the
marginal expectation equals stochastic optimality under `indepProductPMF μ`, so under any shared
tie-breaking selector `select : (Z → ℝ) → Z`, the two-stage-to-optimum loss ratio equals the
Price of Correlation. -/
theorem lemma_corr_gap {d : ℕ} {Z : Type*} (μ : PMF (Fin d → Bool))
    (g : (Fin d → Bool) → Z → ℝ) (G : Set Z) (select : (Z → ℝ) → Z) (zStar : Z) :
    let twoStageObj : Z → ℝ := fun z ↦ Optimization.boolMultilinearExtension (fun b ↦ g b z)
      (Optimization.pmfVecExpect μ Optimization.boolVecToReal)
    let indepObj : Z → ℝ := taskLoss (Optimization.indepProductPMF μ) g
    (∀ z,
      IsTwoStageOptimal (fun p w ↦ Optimization.boolMultilinearExtension (fun b ↦ g b w) p)
        (Optimization.pmfVecExpect μ Optimization.boolVecToReal) G z ↔
      IsStochasticOptimal (Optimization.indepProductPMF μ) g G z) ∧
    select twoStageObj = select indepObj ∧
    taskLoss μ g (select twoStageObj) / taskLoss μ g zStar =
      priceOfCorrelation μ g (select indepObj) zStar := by
  intro twoStageObj indepObj; have hObj : twoStageObj = indepObj := lemma_corr_gap_proxy_eq μ g
  refine ⟨fun _ ↦ isTwoStageOptimal_iff_isStochasticOptimal_of_eqOn
    (fun w _ ↦ congrFun hObj w), congrArg select hObj, ?_⟩
  rw [hObj, priceOfCorrelation_apply]

/-- Continuous-extension form of the Boolean Price of Correlation equivalence when `f` agrees on
`[0, 1]^d × G` with the multilinear extension of `g`. -/
theorem lemma_corr_gap_multilinear_ext {d : ℕ} {Z : Type*} (μ : PMF (Fin d → Bool))
    (g : (Fin d → Bool) → Z → ℝ) (f : (Fin d → ℝ) → Z → ℝ) (G : Set Z)
    (hf : ∀ p : Fin d → ℝ, (∀ i, p i ∈ Set.Icc (0 : ℝ) 1) → ∀ w ∈ G,
      f p w = Optimization.boolMultilinearExtension (fun b ↦ g b w) p)
    (select : (G → ℝ) → Z) (zStar : Z) :
    let yMean := Optimization.pmfVecExpect μ Optimization.boolVecToReal
    let twoStageOnG : G → ℝ := fun w ↦ f yMean w.1
    let indepOnG : G → ℝ := fun w ↦ taskLoss (Optimization.indepProductPMF μ) g w.1
    (∀ w ∈ G, f yMean w = taskLoss (Optimization.indepProductPMF μ) g w) ∧
    (∀ z, IsTwoStageOptimal f yMean G z ↔
      IsStochasticOptimal (Optimization.indepProductPMF μ) g G z) ∧
    select twoStageOnG = select indepOnG ∧
    taskLoss μ g (select twoStageOnG) / taskLoss μ g zStar =
      priceOfCorrelation μ g (select indepOnG) zStar := by
  intro yMean twoStageOnG indepOnG
  have hEqOn : ∀ w ∈ G, f yMean w = taskLoss (Optimization.indepProductPMF μ) g w := fun w hw ↦ by
    rw [hf yMean (Optimization.pmfVecExpect_boolVecToReal_mem_Icc μ) w hw]
    exact congrFun (lemma_corr_gap_proxy_eq μ g) w
  have hRestr : twoStageOnG = indepOnG := funext fun ⟨w, hw⟩ ↦ hEqOn w hw
  refine ⟨hEqOn, fun _ ↦ isTwoStageOptimal_iff_isStochasticOptimal_of_eqOn hEqOn,
    congrArg select hRestr, ?_⟩
  rw [hRestr, priceOfCorrelation_apply]

end BooleanPriceOfCorrelation

/-! ### 3. Strict Suboptimality of End-to-End Learning (`prop:e2e-not-opt`) -/

section EndToEndSuboptimality

private lemma sum_fin_two_bool_addCommMonoid {M : Type*} [AddCommMonoid M]
    (f : (Fin 2 → Bool) → M) : (∑ b : Fin 2 → Bool, f b) =
      (f (fun i ↦ if i = 0 then true else true) + f (fun i ↦ if i = 0 then true else false)) +
      (f (fun i ↦ if i = 0 then false else true) +
        f (fun i ↦ if i = 0 then false else false)) := by
  let e : Bool × Bool ≃ (Fin 2 → Bool) :=
    ⟨fun p i ↦ if i = 0 then p.1 else p.2, fun b ↦ (b 0, b 1),
      fun ⟨_, _⟩ ↦ rfl, fun b ↦ funext fun i ↦ by fin_cases i <;> rfl⟩
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; rfl

private noncomputable def correlatedDiagPMF : PMF (Fin 2 → Bool) :=
  (Optimization.bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).map
    (fun q : Bool ↦ fun _ : Fin 2 ↦ q)

private lemma correlatedDiagPMF_apply_tt : (correlatedDiagPMF (fun _ ↦ true)).toReal = 1 / 2 := by
  rw [correlatedDiagPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hne : (fun _ : Fin 2 ↦ true) ≠ (fun _ : Fin 2 ↦ false) :=
    fun h ↦ Bool.noConfusion (congrFun h 0)
  simp [hne, Optimization.bernoulliPMF_apply]

private lemma correlatedDiagPMF_apply_ff :
    (correlatedDiagPMF (fun _ ↦ false)).toReal = 1 / 2 := by
  rw [correlatedDiagPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hne : (fun _ : Fin 2 ↦ false) ≠ (fun _ : Fin 2 ↦ true) :=
    fun h ↦ Bool.noConfusion (congrFun h 0)
  simp [hne, Optimization.bernoulliPMF_apply]; norm_num

private lemma correlatedDiagPMF_apply_other {b : Fin 2 → Bool}
    (hTT : b ≠ fun _ ↦ true) (hFF : b ≠ fun _ ↦ false) : correlatedDiagPMF b = 0 := by
  rw [correlatedDiagPMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp [hTT, hFF]

private lemma correlatedDiagPMF_apply_tf :
    (correlatedDiagPMF (fun i ↦ if i = 0 then true else false)).toReal = 0 := by
  rw [correlatedDiagPMF_apply_other (fun h ↦ Bool.noConfusion (congrFun h 1))
    (fun h ↦ Bool.noConfusion (congrFun h 0)), ENNReal.toReal_zero]

private lemma correlatedDiagPMF_apply_ft :
    (correlatedDiagPMF (fun i ↦ if i = 0 then false else true)).toReal = 0 := by
  rw [correlatedDiagPMF_apply_other (fun h ↦ Bool.noConfusion (congrFun h 0))
    (fun h ↦ Bool.noConfusion (congrFun h 1)), ENNReal.toReal_zero]

/-- Extended-real $\infty$-cost matrix construction: for any $C > 2$ and $\varepsilon \in (0, 1)$,
under the distribution placing mass $1 / 2$ each on $(T, T)$ and $(F, F)$, decision $z^* = 0$
achieves optimal expected cost $1$, whereas for every product-Bernoulli surrogate
$p \in [0, 1]^2$, every surrogate minimizer $z'$ incurs true expected cost
$(C + \varepsilon) / 2 > C / 2$. -/
theorem prop_e2e_not_opt_inf_cost {C ε : ℝ} (hC : 2 < C) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ D : PMF (Fin 2 → Bool),
      let costMat : (Fin 2 → Bool) → Fin 3 → WithTop ℝ := fun b z ↦ match z with
        | 0 => if b 0 == b 1 then ((1 : ℝ) : WithTop ℝ) else ⊤
        | 1 => if !b 0 && !b 1 then ((C : ℝ) : WithTop ℝ) else ((ε : ℝ) : WithTop ℝ)
        | 2 => if b 0 && b 1 then ((C : ℝ) : WithTop ℝ) else ((ε : ℝ) : WithTop ℝ)
      let wCost : ℝ → WithTop ℝ → WithTop ℝ := fun w c ↦
        if w = 0 then 0 else match c with | ⊤ => ⊤ | (r : ℝ) => ((w * r : ℝ) : WithTop ℝ)
      let trueExp : Fin 3 → WithTop ℝ := fun z ↦ ∑ b, wCost (D b).toReal (costMat b z)
      let surrExp : (Fin 2 → ℝ) → Fin 3 → WithTop ℝ := fun p z ↦
        ∑ b, wCost (∏ i : Fin 2, if b i then p i else 1 - p i) (costMat b z)
      (D (fun _ ↦ true)).toReal = 1 / 2 ∧ (D (fun _ ↦ false)).toReal = 1 / 2 ∧
      (∀ b, b ≠ (fun _ ↦ true) → b ≠ (fun _ ↦ false) → D b = 0) ∧
      trueExp 0 = ((1 : ℝ) : WithTop ℝ) ∧ (∀ z : Fin 3, trueExp 0 ≤ trueExp z) ∧
      ∀ (p : Fin 2 → ℝ), (∀ i, p i ∈ Set.Icc 0 1) →
        ∀ (z' : Fin 3), (∀ z : Fin 3, surrExp p z' ≤ surrExp p z) →
          trueExp z' = (((C + ε) / 2 : ℝ) : WithTop ℝ) ∧
          (((C / 2 : ℝ) : WithTop ℝ) < trueExp z') := by
  refine ⟨correlatedDiagPMF, ?_⟩; intro costMat wCost trueExp surrExp
  have htrue_eval : ∀ z : Fin 3, trueExp z =
      if z = 0 then ((1 : ℝ) : WithTop ℝ) else (((C + ε) / 2 : ℝ) : WithTop ℝ) := fun z ↦ by
    dsimp only [trueExp]; rw [sum_fin_two_bool_addCommMonoid]; simp only [ite_self]
    rw [correlatedDiagPMF_apply_tt, correlatedDiagPMF_apply_ff,
      correlatedDiagPMF_apply_tf, correlatedDiagPMF_apply_ft]
    fin_cases z <;> (simp [costMat, wCost, -WithTop.coe_mul, ← WithTop.coe_add]; ring)
  refine ⟨correlatedDiagPMF_apply_tt, correlatedDiagPMF_apply_ff,
    fun _ h1 h2 ↦ correlatedDiagPMF_apply_other h1 h2, by rw [htrue_eval 0]; simp,
    fun z ↦ ?_, fun p hp z' hz' ↦ ?_⟩
  · rw [htrue_eval 0, htrue_eval z]; by_cases hz0 : z = 0
    · simp [hz0]
    · simp only [hz0, ↓reduceIte, WithTop.coe_le_coe]; linarith
  · have hp0 := hp 0; have hp1 := hp 1
    have hne0 : z' ≠ 0 := by
      rintro rfl
      by_cases hmix : p 0 * (1 - p 1) = 0 ∧ (1 - p 0) * p 1 = 0
      · have hp_eq : p 0 = p 1 := by linarith [hmix.1, hmix.2]
        have hp_idemp : p 0 * (1 - p 0) = 0 := by
          have : p 0 * (1 - p 0) = p 0 * (1 - p 1) := by rw [hp_eq]
          exact this.trans hmix.1
        rcases mul_eq_zero.mp hp_idemp with hp0_zero | hp0_one
        · have hp1_zero : p 1 = 0 := by linarith
          have h02 := hz' 2; dsimp only [surrExp, costMat, wCost] at h02
          rw [sum_fin_two_bool_addCommMonoid, sum_fin_two_bool_addCommMonoid] at h02
          simp only [Fin.prod_univ_two, hp0_zero, hp1_zero] at h02; norm_num at h02; linarith
        · have hp0_val : p 0 = 1 := by linarith
          have hp1_val : p 1 = 1 := by linarith
          have h01 := hz' 1; dsimp only [surrExp, costMat, wCost] at h01
          rw [sum_fin_two_bool_addCommMonoid, sum_fin_two_bool_addCommMonoid] at h01
          simp only [Fin.prod_univ_two, hp0_val, hp1_val] at h01; norm_num at h01; linarith
      · have htop : surrExp p 0 = ⊤ := by
          dsimp only [surrExp]; rw [sum_fin_two_bool_addCommMonoid]
          simp only [Fin.prod_univ_two, costMat, wCost,
            ite_true, ite_false, Bool.beq_eq_decide_eq, Bool.false_eq_true]
          by_cases hTF_zero : p 0 * (1 - p 1) = 0
          · have hFT_ne : (1 - p 0) * p 1 ≠ 0 := fun h ↦ hmix ⟨hTF_zero, h⟩
            simp [hTF_zero, hFT_ne]
          · simp [hTF_zero]
        have hfin1 : ∀ (b : Fin 2 → Bool) (w : ℝ), wCost w (costMat b 1) ≠ ⊤ := fun b w ↦ by
          dsimp only [wCost, costMat]
          split_ifs <;>
            simp only [ne_eq, WithTop.coe_ne_top, WithTop.zero_ne_top, not_false_eq_true]
        have hsum_fin1 : surrExp p 1 ≠ ⊤ := by
          dsimp only [surrExp]; rw [sum_fin_two_bool_addCommMonoid]
          simp only [ne_eq, WithTop.add_eq_top, hfin1, or_self, not_false_eq_true]
        have h01 := hz' 1; rw [htop, top_le_iff] at h01; exact hsum_fin1 h01
    rw [htrue_eval z']; simp only [hne0, ↓reduceIte]
    exact ⟨trivial, WithTop.coe_lt_coe.mpr (by linarith)⟩

private lemma not_le_of_small_prod {C q r b : ℝ} (hC : 2 < C) (hq0 : 0 ≤ q) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hb : 0 ≤ b) (hqC : 2 * C * q ≤ 1) :
    ¬(1 + 4 * C ^ 2 * b ≤ 1 / 2 + (C - 1 / 2) * (q * r)) := by
  intro hle; set u : ℝ := q * r
  have hu0 : 0 ≤ u := mul_nonneg hq0 hr0
  have hu_le : u ≤ q := mul_le_of_le_one_right hq0 hr1
  have hCu : C * u ≤ 1 / 2 := by
    have : 2 * (C * u) ≤ 2 * C * q := by nlinarith
    linarith
  have hSub : (C - 1 / 2) * u = C * u - u / 2 := by ring
  have hC2 : 0 ≤ 4 * C ^ 2 * b := mul_nonneg (by positivity) hb
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · rw [← hu_eq] at hle; linarith
  · linarith

/-- Finite-valued Boolean cost construction: for any $C > 2$, there exist a distribution `D` on
`Fin 2 → Bool` and finite cost `cost` where `zStar = 0` achieves optimal expected cost `1`, while
for every product-Bernoulli prediction `p ∈ [0, 1]^2`, every multilinear-proxy minimizer `z'`
incurs true expected cost `(C + 1 / 2) / 2 > C / 2`. -/
theorem prop_e2e_not_opt_bool {C : ℝ} (hC : 2 < C) :
    ∃ (D : PMF (Fin 2 → Bool)) (cost : (Fin 2 → Bool) → Fin 3 → ℝ) (zStar : Fin 3),
      taskLoss D cost zStar = 1 ∧ IsStochasticOptimal D cost Set.univ zStar ∧
      ∀ (p : Fin 2 → ℝ), (∀ i, p i ∈ Set.Icc 0 1) → ∀ (z' : Fin 3),
        IsTwoStageOptimal (fun q z ↦ Optimization.boolMultilinearExtension (fun b ↦ cost b z) q)
          p Set.univ z' → taskLoss D cost z' = (C + 1 / 2) / 2 ∧ C / 2 < taskLoss D cost z' := by
  let cost : (Fin 2 → Bool) → Fin 3 → ℝ := fun b z ↦ match z with
    | 0 => if b 0 == b 1 then 1 else 4 * C ^ 2 + 1
    | 1 => if !b 0 && !b 1 then C else 1 / 2
    | 2 => if b 0 && b 1 then C else 1 / 2
  have htrue : ∀ z : Fin 3, taskLoss correlatedDiagPMF cost z =
      if z = 0 then 1 else (C + 1 / 2) / 2 := fun z ↦ by
    rw [taskLoss_eq_sum, sum_fin_two_bool_addCommMonoid]; simp only [ite_self]
    rw [correlatedDiagPMF_apply_tt, correlatedDiagPMF_apply_ff,
      correlatedDiagPMF_apply_tf, correlatedDiagPMF_apply_ft]
    fin_cases z <;> (simp [cost]; ring)
  refine ⟨correlatedDiagPMF, cost, 0, by rw [htrue]; simp, ?_, fun p hp z' hz' ↦ ?_⟩
  · rw [isStochasticOptimal_iff]; refine ⟨Set.mem_univ _, fun z _ ↦ ?_⟩; rw [htrue 0, htrue z]
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp [hz0]; linarith
  · have hp0 := hp 0; have hp1 := hp 1
    let surr : Fin 3 → ℝ := fun z ↦ Optimization.boolMultilinearExtension (fun b ↦ cost b z) p
    have hz_min : ∀ z : Fin 3, surr z' ≤ surr z :=
      fun z ↦ (isTwoStageOptimal_iff.1 hz').2 z (Set.mem_univ z)
    set b : ℝ := p 0 * (1 - p 1) + (1 - p 0) * p 1
    have hs0 : surr 0 = 1 + 4 * C ^ 2 * b := by
      dsimp only [surr, b]
      rw [Optimization.boolMultilinearExtension_apply, sum_fin_two_bool_addCommMonoid]
      simp only [Fin.prod_univ_two]; norm_num [cost]; ring
    have hs1 : surr 1 = 1 / 2 + (C - 1 / 2) * ((1 - p 0) * (1 - p 1)) := by
      dsimp only [surr]
      rw [Optimization.boolMultilinearExtension_apply, sum_fin_two_bool_addCommMonoid]
      simp only [Fin.prod_univ_two]; norm_num [cost]; ring
    have hs2 : surr 2 = 1 / 2 + (C - 1 / 2) * (p 0 * p 1) := by
      dsimp only [surr]
      rw [Optimization.boolMultilinearExtension_apply, sum_fin_two_bool_addCommMonoid]
      simp only [Fin.prod_univ_two]; norm_num [cost]; ring
    have hb_ge : p 0 * (1 - p 0) ≤ b := by
      have hid : b - p 0 * (1 - p 0) = p 1 * (1 - p 1) + (p 0 - p 1) ^ 2 := by
        dsimp only [b]; ring
      nlinarith [hp1.1, hp1.2, sq_nonneg (p 0 - p 1)]
    have hb_nonneg : 0 ≤ b := by nlinarith [hp0.1, hp0.2, hb_ge]
    have hne0 : z' ≠ 0 := by
      rintro rfl; have h01 := hz_min 1; have h02 := hz_min 2
      rcases le_or_gt (2 * C * p 0) 1 with hLow | hMid1
      · rw [hs0, hs2] at h02
        exact not_le_of_small_prod hC hp0.1 hp1.1 hp1.2 hb_nonneg hLow h02
      · rcases le_or_gt (2 * C * (1 - p 0)) 1 with hHigh | hMid2
        · rw [hs0, hs1] at h01
          exact not_le_of_small_prod hC (sub_nonneg.mpr hp0.2) (sub_nonneg.mpr hp1.2)
            (sub_le_self 1 hp1.1) hb_nonneg hHigh h01
        · have hquad : 2 * C - 1 < 4 * C ^ 2 * (p 0 * (1 - p 0)) := by
            have hpos := mul_pos (sub_pos.mpr hMid1) (sub_pos.mpr hMid2)
            have hid : (2 * C * p 0 - 1) * (2 * C * (1 - p 0) - 1) =
                4 * C ^ 2 * (p 0 * (1 - p 0)) - (2 * C - 1) := by ring
            linarith
          have hb_big := lt_of_lt_of_le hquad (mul_le_mul_of_nonneg_left hb_ge (by positivity))
          have hv1 : (1 - p 0) * (1 - p 1) ≤ 1 := by nlinarith [hp0.1, hp0.2, hp1.1, hp1.2]
          have hs1_le : (C - 1 / 2) * ((1 - p 0) * (1 - p 1)) ≤ C - 1 / 2 := by nlinarith
          rw [hs0, hs1] at h01; linarith
    rw [htrue z']; simp only [hne0, ↓reduceIte]; exact ⟨trivial, by linarith⟩

private noncomputable def realSuboptCost (y : Fin 2 → ℝ) (z : Fin 3) : ℝ :=
  match z with
  | 0 => 2 + (y 0 ^ 2 - 1) ^ 2 + (y 0 - y 1) ^ 2
  | 1 => 1 / 2 + (7 / 8) * (y 0 - 1) ^ 2
  | 2 => 1 / 2 + (7 / 8) * (y 0 + 1) ^ 2

/-- Polynomial real-vector construction: there exist a distribution `μ` on `Fin 2 → ℝ` and
objective `f` where `zStar = 0` has optimal expected loss `2`, `zE2E = 1` is end-to-end optimal,
and every proxy-optimal decision `z'` for any deterministic prediction `yHat ∈ ℝ^2` incurs true
expected loss `9 / 4 > 2`. -/
theorem prop_e2e_not_opt_real :
    ∃ (μ : PMF (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 3 → ℝ) (zStar zE2E : Fin 3),
      taskLoss μ f zStar = 2 ∧ IsStochasticOptimal μ f Set.univ zStar ∧
      IsEndToEndOptimal μ f Set.univ zE2E ∧
      ∀ (yHat : Fin 2 → ℝ) (z' : Fin 3), IsTwoStageOptimal f yHat Set.univ z' →
        taskLoss μ f z' = 9 / 4 := by
  let yPlus : Fin 2 → ℝ := fun _ ↦ 1; let yMinus : Fin 2 → ℝ := fun _ ↦ -1
  let μ : PMF (Fin 2 → ℝ) := (Optimization.bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).map
    (fun q : Bool ↦ if q then yPlus else yMinus)
  have hexp : ∀ z : Fin 3, taskLoss μ realSuboptCost z = if z = 0 then 2 else 9 / 4 := fun z ↦ by
    rw [taskLoss_apply, Optimization.stochasticLoss_apply,
      Optimization.pmfExpect_map_of_finite_support (Set.toFinite _),
      Optimization.pmfExpect_eq_sum, Fintype.sum_bool,
      Optimization.bernoulliPMF_apply, Optimization.bernoulliPMF_apply]
    fin_cases z <;> norm_num [realSuboptCost, yPlus, yMinus]
  have hProxyLoss : ∀ (yHat : Fin 2 → ℝ) (z' : Fin 3),
      IsTwoStageOptimal realSuboptCost yHat Set.univ z' →
      taskLoss μ realSuboptCost z' = 9 / 4 := fun yHat z' hz' ↦ by
    have hne0 : z' ≠ 0 := by
      rintro rfl; have hsq := sq_nonneg (yHat 0 - yHat 1)
      rcases le_total 0 (yHat 0) with hx | hx
      · have h01 := (isTwoStageOptimal_iff.1 hz').2 1 (Set.mem_univ 1)
        have h2 := mul_le_mul_of_nonneg_right (by nlinarith : (7 / 8 : ℝ) ≤ (yHat 0 + 1) ^ 2)
          (sq_nonneg (yHat 0 - 1))
        have hid : (yHat 0 + 1) ^ 2 * (yHat 0 - 1) ^ 2 = (yHat 0 ^ 2 - 1) ^ 2 := by ring
        dsimp only [realSuboptCost] at h01; linarith
      · have h02 := (isTwoStageOptimal_iff.1 hz').2 2 (Set.mem_univ 2)
        have h2 := mul_le_mul_of_nonneg_right (by nlinarith : (7 / 8 : ℝ) ≤ (yHat 0 - 1) ^ 2)
          (sq_nonneg (yHat 0 + 1))
        have hid : (yHat 0 - 1) ^ 2 * (yHat 0 + 1) ^ 2 = (yHat 0 ^ 2 - 1) ^ 2 := by ring
        dsimp only [realSuboptCost] at h02; linarith
    rw [hexp z']; simp [hne0]
  have hProxy1 : IsTwoStageOptimal realSuboptCost yPlus Set.univ 1 := by
    rw [isTwoStageOptimal_iff]; refine ⟨Set.mem_univ _, fun w _ ↦ ?_⟩
    fin_cases w <;> norm_num [realSuboptCost, yPlus]
  refine ⟨μ, realSuboptCost, 0, 1, by rw [hexp]; simp, ?_, ?_, hProxyLoss⟩
  · rw [isStochasticOptimal_iff]; refine ⟨Set.mem_univ _, fun z _ ↦ ?_⟩; rw [hexp 0, hexp z]
    by_cases hz0 : z = 0
    · simp [hz0]
    · simp [hz0]; norm_num
  · rw [isEndToEndOptimal_iff]
    refine ⟨Set.mem_univ 1, ⟨yPlus, hProxy1⟩, fun y' z' _ hz' ↦ ?_⟩
    rw [hexp 1, hProxyLoss y' z' hz']; norm_num

/-- Existence of a stochastic optimization problem on real target vectors for which the global
stochastic optimum strictly outperforms every end-to-end optimal solution:
$\mathcal{L}(z^*; x) < \mathcal{L}(z^*_{\mathrm{end\text{-}to\text{-}end}}; x)$. -/
theorem prop_e2e_not_opt :
    ∃ (μ : PMF (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → Fin 3 → ℝ) (G : Set (Fin 3))
      (zStar zE2E : Fin 3),
      zStar ∈ G ∧ IsStochasticOptimal μ f G zStar ∧ IsEndToEndOptimal μ f G zE2E ∧
      ∀ z, IsEndToEndOptimal μ f G z → taskLoss μ f zStar < taskLoss μ f z := by
  obtain ⟨μ, f, zStar, zE2E, hLossStar, hStoch, hE2E, hAllProxy⟩ := prop_e2e_not_opt_real
  refine ⟨μ, f, Set.univ, zStar, zE2E, Set.mem_univ zStar, hStoch, hE2E, fun z hz ↦ ?_⟩
  obtain ⟨_, ⟨yHat, hyHat⟩, _⟩ := isEndToEndOptimal_iff.1 hz
  rw [hLossStar, hAllProxy yHat z hyHat]; norm_num

end EndToEndSuboptimality

end Papers.arxiv_2106_10349

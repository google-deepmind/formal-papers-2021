module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olof Zetterqvist, Rebecka Jörnsten, Johan
   Jonasson, "Robust Neural Network Classification via Double Regularization", arXiv:2112.08102
   (v1), https://arxiv.org/abs/2112.08102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_08102.Defs
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Multivariate Gaussian Results for Logistic Regression and DRFit

Formalizes the sound multivariate Gaussian results of Theorem 1
(`\label{thm:exactly_right_multivariate}`, `main.tex:514-569`) from `arXiv:2112.08102v2`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2112_08102.multivariateGaussian_map_inner`,
  `Papers.arxiv_2112_08102.integral_mul_exp_neg_div_exp_add_exp_neg_gaussianReal`,
  `Papers.arxiv_2112_08102.indepFun_inner_multivariateGaussian_of_inner_cov_eq_zero`
- `Papers.arxiv_2112_08102.thm_exactly_right_clean_mle`,
  `Papers.arxiv_2112_08102.thm_exactly_right_clean_mle_onesVec`
- `Papers.arxiv_2112_08102.hasDerivAt_multivariateDRFitExpObj_add_smul`,
  `Papers.arxiv_2112_08102.not_integral_drfitGradKernel_both_zero`,
  `Papers.arxiv_2112_08102.multivariateDRFit_stationary_collinear`,
  `Papers.arxiv_2112_08102.multivariateDRFit_hasFDerivAt_zero_collinear`,
  `Papers.arxiv_2112_08102.multivariateDRFit_isMaxOn_collinear`

## Source correspondence

- Section 4, Theorem 1 (`\label{thm:exactly_right_multivariate}`,
  `main.tex:514-569`): part (ii) clean MLE `Σ⁻¹ 1` and general-mean
  `Σ⁻¹ μ` remark (`main.tex:569`), Gaussian independence under `⟪v, Σ w⟫ = 0`, single-crossing
  lemma (`main.tex:545-547`), and collinearity of critical points / global maximizers along
  `Σ⁻¹ μ / ‖Σ⁻¹ μ‖` (`eq:gradient_condition_for_independent_linear_combinations`).

## Formalization Notes

- Theorem 1 part (i), the half-line claim, and the existence of `b* ∈ [0, 1)` with
  `ŝ(b*) = ŝ*` (`main.tex:516-521`) are false on `EuclideanSpace ℝ (Fin 2)` with `μ = onesVec`,
  `cov = (1/450) • 1`, `q = 1/50`; see `Papers/arxiv_2112_08102/GaussianCounterexample.lean` and
  `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Real Filter Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2112_08102

private abbrev E (ι : Type*) := EuclideanSpace ℝ ι

private lemma hasDerivAt_add_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s v : F) (t : ℝ) : HasDerivAt (fun u : ℝ ↦ s + u • v) v t := by
  simpa using (hasDerivAt_const t s).fun_add ((hasDerivAt_id' t).smul_const v)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section GaussianHelpers

private lemma integrable_inner_gaussian (μ : E ι) (cov : Matrix ι ι ℝ) (w : E ι) :
    Integrable (fun x ↦ ⟪w, x⟫) (multivariateGaussian μ cov) := by
  simpa [innerSL_apply_apply] using IsGaussian.integrable_dual _ (innerSL ℝ w)
private lemma integral_inner_gaussian (μ : E ι) (cov : Matrix ι ι ℝ) (w : E ι) :
    ∫ x, ⟪w, x⟫ ∂(multivariateGaussian μ cov) = ⟪w, μ⟫ := by
  simpa [innerSL_apply_apply] using (innerSL ℝ w).integral_comp_id_comm
    (IsGaussian.integrable_id (μ := multivariateGaussian μ cov))
private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix ι ι ℝ) (v w : E ι) :
    ⟪v, A.toEuclideanLin w⟫ = v.ofLp ⬝ᵥ A *ᵥ w.ofLp := by
  rw [PiLp.inner_apply]; simp [Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct, mul_comm]
private lemma toEuclideanLin_inv_cancel_left {cov : Matrix ι ι ℝ} (hcov : cov.PosDef) (x : E ι) :
    cov.toEuclideanLin (cov⁻¹.toEuclideanLin x) = x := by
  simpa using (cov.toEuclideanCLE hcov.det_pos.ne').apply_symm_apply x
omit [DecidableEq ι] in
private lemma dotProduct_mulVec_pos_of_posDef {cov : Matrix ι ι ℝ} (hcov : cov.PosDef)
    {w : E ι} (hw : w ≠ 0) : 0 < w.ofLp ⬝ᵥ cov *ᵥ w.ofLp := by
  simpa using hcov.dotProduct_mulVec_pos fun h ↦ hw (WithLp.ofLp_injective 2 h)

/-- Any linear functional `x ↦ ⟪w, x⟫` of `N(μ, cov)` (`cov.PosSemidef`) is
`N(⟪w, μ⟫, wᵀ cov w)`. -/
theorem multivariateGaussian_map_inner (μ : EuclideanSpace ℝ ι) {cov : Matrix ι ι ℝ}
    (hcov : cov.PosSemidef) (w : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ cov).map (fun x ↦ ⟪w, x⟫) =
      gaussianReal ⟪w, μ⟫ (w.ofLp ⬝ᵥ cov *ᵥ w.ofLp).toNNReal := by
  let L : StrongDual ℝ (E ι) := innerSL ℝ w
  have hL : (fun x ↦ ⟪w, x⟫) = ⇑L := by ext x; exact (innerSL_apply_apply ℝ w x).symm
  rw [hL, IsGaussian.map_eq_gaussianReal L, show (multivariateGaussian μ cov)[L] = ⟪w, μ⟫ from
      hL ▸ integral_inner_gaussian _ _ _, show Var[L; multivariateGaussian μ cov] =
      w.ofLp ⬝ᵥ cov *ᵥ w.ofLp from by rw [← hL, ← covarianceBilin_self IsGaussian.memLp_two_id w,
        covarianceBilin_multivariateGaussian hcov w w]]

private lemma integral_comp_inner_gaussian (μ : E ι) {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef)
    (u : E ι) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f ⟪u, x⟫ ∂(multivariateGaussian μ cov) =
      ∫ y, f y ∂(gaussianReal ⟪u, μ⟫ (u.ofLp ⬝ᵥ cov *ᵥ u.ofLp).toNNReal) := by
  rw [← multivariateGaussian_map_inner μ hcov u,
    integral_map (Measurable.aemeasurable (by fun_prop)) hf.aestronglyMeasurable]

/-- Gaussian-shift oddness identity (`main.tex:560-566`): for `a > 0` and `W ~ N(a, a)`,
`E[W e^{-W} / (e^W + e^{-W})] = 0`. -/
theorem integral_mul_exp_neg_div_exp_add_exp_neg_gaussianReal {a : ℝ} (ha : 0 < a) :
    ∫ w, w * (Real.exp (-w) / (Real.exp w + Real.exp (-w))) ∂(gaussianReal a a.toNNReal) =
      0 := by
  rw [integral_gaussianReal_eq_integral_smul (toNNReal_pos.mpr ha).ne']
  have hpdf (w : ℝ) : gaussianPDFReal a a.toNNReal w * (w * (exp (-w) / (exp w + exp (-w)))) =
      exp (-a / 2) * (w * (exp w + exp (-w))⁻¹ * gaussianPDFReal 0 a.toNNReal w) := by
    simp only [gaussianPDFReal_def, coe_toNNReal a ha.le, sub_zero, div_eq_mul_inv]
    have hexp : exp (-(w - a) ^ 2 * (2 * a)⁻¹) * exp (-w) = exp (-a * 2⁻¹) *
        exp (-w ^ 2 * (2 * a)⁻¹) := by rw [← exp_add, ← exp_add]; congr 1; field_simp; ring
    linear_combination (√(2 * π * a))⁻¹ * w * (exp w + exp (-w))⁻¹ * hexp
  let h := fun w ↦ w * (exp w + exp (-w))⁻¹ * gaussianPDFReal 0 a.toNNReal w
  have h_neg : ∫ w, h (-w) = -∫ w, h w := by
    rw [← integral_neg]; congr 1; ext w
    simp only [h, gaussianPDFReal_def, sub_zero, neg_sq, neg_neg, add_comm (exp (-w))]; ring
  simp_rw [smul_eq_mul, hpdf, integral_const_mul]; change exp (-a / 2) * ∫ w, h w = 0
  rw [show ∫ w, h w = 0 by linarith [integral_neg_eq_self h volume], mul_zero]

/-- Under `N(μ, cov)` with `cov.PosSemidef`, `⟪v, cov w⟫ = 0` implies independence of
`⟪v, ·⟫` and `⟪w, ·⟫`. -/
theorem indepFun_inner_multivariateGaussian_of_inner_cov_eq_zero (μ : EuclideanSpace ℝ ι)
    {cov : Matrix ι ι ℝ} (hcov : cov.PosSemidef) {v w : EuclideanSpace ℝ ι}
    (horth : ⟪v, cov.toEuclideanLin w⟫ = 0) :
    IndepFun (fun x ↦ ⟪v, x⟫) (fun x ↦ ⟪w, x⟫) (multivariateGaussian μ cov) := by
  let L : E ι →L[ℝ] ℝ × ℝ := (innerSL ℝ v).prod (innerSL ℝ w)
  have hlaw : HasGaussianLaw (fun x ↦ (⟪v, x⟫, ⟪w, x⟫)) (multivariateGaussian μ cov) :=
    (show ⇑L = fun x ↦ (⟪v, x⟫, ⟪w, x⟫) by ext x <;> simp [L, innerSL_apply_apply]) ▸
      (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian μ cov)).map_fun L
  exact hlaw.indepFun_of_covariance_eq_zero (by rw [← covarianceBilin_apply_eq_cov
    IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hcov v w,
    ← inner_toEuclideanLin_eq_dotProduct, horth])

end GaussianHelpers

section CleanLogisticMLE

private lemma log_sigmoid_two_mul_eq (y : ℝ) :
    log (sigmoid (2 * y)) = y - log (exp y + exp (-y)) := by
  rw [show sigmoid (2 * y) = exp y / (exp y + exp (-y)) by
    rw [sigmoid_def, eq_div_iff (by positivity), ← show exp y * (1 + exp (-(2 * y))) =
      exp y + exp (-y) by rw [mul_add, mul_one, ← exp_add]; congr 1; ring_nf]; field_simp,
    log_div (exp_pos y).ne' (by positivity), log_exp]
private lemma abs_tanh_le_one (y : ℝ) : |tanh y| ≤ 1 :=
  abs_le.mpr ⟨(neg_one_lt_tanh y).le, (tanh_lt_one y).le⟩
private lemma hasDerivAt_log_sigmoid_two_mul (y : ℝ) :
    HasDerivAt (fun t ↦ log (sigmoid (2 * t))) (1 - tanh y) y := by
  have h := (hasDerivAt_exp y).fun_add (hasDerivAt_neg y).exp
  simpa [tanh_eq, sub_eq_add_neg, funext log_sigmoid_two_mul_eq] using
    (hasDerivAt_id' y).fun_sub (h.log (by positivity))
omit [DecidableEq ι] in
private lemma continuous_log_sigmoid_inner (s : E ι) :
    Continuous (fun x ↦ log (sigmoid (2 * ⟪s, x⟫))) :=
  (continuous_sigmoid.comp (by fun_prop)).log fun _ ↦ (sigmoid_pos _).ne'
private lemma integrable_log_sigmoid_two_mul_inner (μ : E ι) (cov : Matrix ι ι ℝ) (s : E ι) :
    Integrable (fun x ↦ log (sigmoid (2 * ⟪s, x⟫))) (multivariateGaussian μ cov) := by
  refine ((integrable_const (log 2)).add
    ((integrable_inner_gaussian μ cov s).abs.const_mul 2)).mono'
    (continuous_log_sigmoid_inner s).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hlog := (log_le_log (by positivity) (show exp ⟪s, x⟫ + exp (-⟪s, x⟫) ≤ 2 * exp |⟪s, x⟫|
    by linarith [exp_le_exp.mpr (le_abs_self ⟪s, x⟫), exp_le_exp.mpr (neg_le_abs ⟪s, x⟫)])
    ).trans_eq (by rw [log_mul (by norm_num) (exp_pos _).ne', log_exp])
  rw [norm_eq_abs, abs_of_nonpos (log_nonpos (sigmoid_pos _).le (sigmoid_le_one _)),
    log_sigmoid_two_mul_eq, neg_sub]
  dsimp only [Pi.add_apply]; linarith [hlog, neg_le_abs ⟪s, x⟫]

/-- Under `N(μ, cov)`, the clean logistic log-likelihood splits as
`⟪s, μ⟫ - E[log(e^{⟪s, X⟫} + e^{-⟪s, X⟫})]`. -/
theorem multivariateCleanLogLik_eq_log_sub (μ : EuclideanSpace ℝ ι) (cov : Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι) : multivariateCleanLogLik (multivariateGaussian μ cov) s =
      ⟪s, μ⟫ - ∫ x, Real.log (Real.exp ⟪s, x⟫ + Real.exp (-⟪s, x⟫))
        ∂(multivariateGaussian μ cov) := by
  rw [multivariateCleanLogLik_def]; simp_rw [log_sigmoid_two_mul_eq]
  rw [integral_sub (integrable_inner_gaussian μ cov s) (((integrable_inner_gaussian μ cov s).sub
    (integrable_log_sigmoid_two_mul_inner μ cov s)).congr (Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; rw [log_sigmoid_two_mul_eq]; ring)), integral_inner_gaussian]

omit [DecidableEq ι] in
private lemma norm_one_sub_tanh_smul_innerSL_le (s x : E ι) :
    ‖(1 - tanh ⟪s, x⟫) • innerSL ℝ x‖ ≤ 2 * ‖x‖ := by
  rw [norm_smul, norm_eq_abs]
  exact mul_le_mul ((abs_sub _ _).trans (by rw [abs_one]; linarith [abs_tanh_le_one ⟪s, x⟫]))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun y ↦ by
      rw [innerSL_apply_apply, norm_eq_abs]; exact abs_real_inner_le_norm x y)
    (norm_nonneg _) (by norm_num)
private lemma integrable_one_sub_tanh_smul_innerSL (μ : E ι) (cov : Matrix ι ι ℝ) (s : E ι) :
    Integrable (fun x ↦ (1 - tanh ⟪s, x⟫) • innerSL ℝ x) (multivariateGaussian μ cov) :=
  ((IsGaussian.integrable_id (μ := multivariateGaussian μ cov)).norm.const_mul 2).mono'
    ((continuous_const.sub (continuous_tanh.comp (continuous_const.inner continuous_id))).smul
      (innerSL ℝ (E := E ι)).continuous).aestronglyMeasurable
    (Eventually.of_forall (norm_one_sub_tanh_smul_innerSL_le s))
private lemma hasFDerivAt_multivariateCleanLogLik_explicit (μ : E ι) (cov : Matrix ι ι ℝ)
    (s : E ι) : HasFDerivAt (multivariateCleanLogLik (multivariateGaussian μ cov))
      (∫ x, (1 - tanh ⟪s, x⟫) • innerSL ℝ x ∂(multivariateGaussian μ cov)) s := by
  let μ₁ := multivariateGaussian μ cov; rw [funext (multivariateCleanLogLik_def μ₁)]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := fun s' x ↦
    (1 - tanh ⟪s', x⟫) • innerSL ℝ x) univ_mem (Eventually.of_forall fun s' ↦
    (continuous_log_sigmoid_inner s').aestronglyMeasurable) (integrable_log_sigmoid_two_mul_inner
    μ cov s) (integrable_one_sub_tanh_smul_innerSL μ cov s).aestronglyMeasurable
    (Eventually.of_forall fun x s' _ ↦ norm_one_sub_tanh_smul_innerSL_le s' x)
    ((IsGaussian.integrable_id (μ := μ₁)).norm.const_mul 2) (Eventually.of_forall fun x s' _ ↦ ?_)
  refine ((hasDerivAt_log_sigmoid_two_mul ⟪s', x⟫).hasFDerivAt.comp s' ((show ⇑(innerSL ℝ x) =
    fun u ↦ ⟪u, x⟫ by ext u; rw [innerSL_apply_apply, real_inner_comm]) ▸
      (innerSL ℝ x).hasFDerivAt)).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

/-- The clean multivariate logistic log-likelihood `multivariateCleanLogLik (N(μ, cov))` is
everywhere Fréchet differentiable. -/
theorem exists_hasFDerivAt_multivariateCleanLogLik (μ : EuclideanSpace ℝ ι) (cov : Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι) : ∃ f' : EuclideanSpace ℝ ι →L[ℝ] ℝ,
      HasFDerivAt (multivariateCleanLogLik (multivariateGaussian μ cov)) f' s :=
  ⟨_, hasFDerivAt_multivariateCleanLogLik_explicit μ cov s⟩

private lemma integrable_tanh_inner_mul_inner (μ : E ι) (cov : Matrix ι ι ℝ) (s v : E ι) :
    Integrable (fun x ↦ ⟪v, x⟫ * tanh ⟪s, x⟫) (multivariateGaussian μ cov) :=
  (integrable_inner_gaussian μ cov v).abs.mono' (by fun_prop) (Eventually.of_forall fun x ↦ by
    rw [norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_tanh_le_one _))

/-- Directional derivative formula:
`d/dt |_{t=0} L(s + t • v) = ⟪v, μ⟫ - E[⟪v, X⟫ tanh ⟪s, X⟫]`. -/
theorem hasDerivAt_multivariateCleanLogLik_add_smul (μ : EuclideanSpace ℝ ι) (cov : Matrix ι ι ℝ)
    (s v : EuclideanSpace ℝ ι) : HasDerivAt (fun t : ℝ ↦
      multivariateCleanLogLik (multivariateGaussian μ cov) (s + t • v))
      (⟪v, μ⟫ - ∫ x, ⟪v, x⟫ * Real.tanh ⟪s, x⟫ ∂(multivariateGaussian μ cov)) (0 : ℝ) := by
  have hcomp := (hasFDerivAt_multivariateCleanLogLik_explicit μ cov
    (s + (0 : ℝ) • v)).comp_hasDerivAt (0 : ℝ) (hasDerivAt_add_smul s v 0)
  simp only [zero_smul, add_zero] at hcomp
  rwa [ContinuousLinearMap.integral_apply (integrable_one_sub_tanh_smul_innerSL μ cov s) v,
    show (fun x ↦ ((1 - tanh ⟪s, x⟫) • innerSL ℝ x) v) = fun x ↦ ⟪v, x⟫ - ⟪v, x⟫ * tanh ⟪s, x⟫
      by ext x; simp [innerSL_apply_apply, real_inner_comm x v]; ring,
    integral_sub (integrable_inner_gaussian μ cov v) (integrable_tanh_inner_mul_inner μ cov s v),
    integral_inner_gaussian] at hcomp

/-- For positive-definite covariance `cov`, `multivariateCleanLogLik (N(μ, cov))` is strictly
concave on `EuclideanSpace ℝ ι`. -/
theorem strictConcaveOn_multivariateCleanLogLik (μ : EuclideanSpace ℝ ι) {cov : Matrix ι ι ℝ}
    (hcov : cov.PosDef) :
    StrictConcaveOn ℝ Set.univ (multivariateCleanLogLik (multivariateGaussian μ cov)) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ hne a b ha hb hab ↦ ?_⟩
  let μ₁ := multivariateGaussian μ cov; let φ := fun y : ℝ ↦ log (sigmoid (2 * y))
  have hconc1 : StrictConcaveOn ℝ univ φ := StrictAnti.strictConcaveOn_univ_of_deriv
    ((continuous_sigmoid.comp (by fun_prop)).log fun _ ↦ (sigmoid_pos _).ne') fun x y hxy ↦ by
      rw [(hasDerivAt_log_sigmoid_two_mul x).deriv, (hasDerivAt_log_sigmoid_two_mul y).deriv]
      exact sub_lt_sub_left (tanh_strictMono hxy) 1
  let h : E ι → ℝ := fun x ↦ φ ⟪a • s₁ + b • s₂, x⟫ - (a * φ ⟪s₁, x⟫ + b * φ ⟪s₂, x⟫)
  have h_nn (x : E ι) : 0 ≤ h x := sub_nonneg.mpr <| by
    simpa [smul_eq_mul, inner_add_left, real_inner_smul_left] using
      hconc1.concaveOn.2 (mem_univ ⟪s₁, x⟫) (mem_univ ⟪s₂, x⟫) ha.le hb.le hab
  have h_pos (x : E ι) (hx : ⟪s₁ - s₂, x⟫ ≠ 0) : 0 < h x := sub_pos.mpr <| by
    simpa [smul_eq_mul, inner_add_left, real_inner_smul_left] using hconc1.2 (mem_univ ⟪s₁, x⟫)
      (mem_univ ⟪s₂, x⟫) (fun heq ↦ hx (by rw [inner_sub_left, heq, sub_self])) ha hb hab
  let I := integrable_log_sigmoid_two_mul_inner μ cov
  have h12 : Integrable (fun x ↦ a * φ ⟪s₁, x⟫ + b * φ ⟪s₂, x⟫) μ₁ :=
    ((I s₁).const_mul a).add ((I s₂).const_mul b)
  have h_int_pos : 0 < ∫ x, h x ∂μ₁ := by
    refine lt_of_le_of_ne (integral_nonneg h_nn) (Ne.symm fun hz ↦ ?_)
    rw [integral_eq_zero_iff_of_nonneg h_nn ((I (a • s₁ + b • s₂)).sub h12)] at hz
    have hsing : μ₁ {x | ⟪s₁ - s₂, x⟫ = 0} = 0 := by
      rw [show {x | ⟪s₁ - s₂, x⟫ = 0} = (fun x ↦ ⟪s₁ - s₂, x⟫) ⁻¹' {0} from rfl,
        ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
        multivariateGaussian_map_inner μ hcov.posSemidef]
      exact (nullSingletonClass_gaussianReal (toNNReal_pos.mpr
        (dotProduct_mulVec_pos_of_posDef hcov (sub_ne_zero.mpr hne))).ne').measure_singleton 0
    exact absurd ((hz.and (ae_iff.mpr (by simpa using hsing))).mono fun x ⟨hx, hnx⟩ ↦
      (h_pos x hnx).ne' hx).exists (by simp)
  dsimp only [h] at h_int_pos
  rw [integral_sub (I (a • s₁ + b • s₂)) h12, integral_add ((I s₁).const_mul a)
      ((I s₂).const_mul b), integral_const_mul, integral_const_mul] at h_int_pos
  simp only [multivariateCleanLogLik_def, smul_eq_mul] at h_int_pos ⊢; linarith

private lemma clean_mle_hasDerivAt_zero (μ : E ι) {cov : Matrix ι ι ℝ} (hcov : cov.PosDef)
    (v : E ι) : HasDerivAt (fun t : ℝ ↦ multivariateCleanLogLik (multivariateGaussian μ cov)
      (cov⁻¹.toEuclideanLin μ + t • v)) 0 (0 : ℝ) := by
  let μ₁ := multivariateGaussian μ cov; let sStar := cov⁻¹.toEuclideanLin μ
  have hderiv := hasDerivAt_multivariateCleanLogLik_add_smul μ cov sStar v
  suffices hval : ⟪v, μ⟫ - ∫ x, ⟪v, x⟫ * tanh ⟪sStar, x⟫ ∂μ₁ = 0 by rwa [hval] at hderiv
  by_cases hμ : μ = 0; · simp [hμ, sStar]
  have hcov_s : cov.toEuclideanLin sStar = μ := toEuclideanLin_inv_cancel_left hcov μ
  have ha_pos : 0 < ⟪sStar, μ⟫ := (real_inner_comm sStar μ ▸ inner_toEuclideanLin_eq_dotProduct
    cov⁻¹ μ μ).symm ▸ dotProduct_mulVec_pos_of_posDef hcov.inv hμ
  let c := ⟪v, μ⟫ / ⟪sStar, μ⟫; let v₀ := v - c • sStar
  have hv₀_orth_μ : ⟪v₀, μ⟫ = 0 := by
    simp only [v₀, inner_sub_left, real_inner_smul_left, c]; field_simp [ha_pos.ne']; ring
  have hzero_v₀ : ∫ x, ⟪v₀, x⟫ * (1 - tanh ⟪sStar, x⟫) ∂μ₁ = 0 := by
    have hmul := ((indepFun_inner_multivariateGaussian_of_inner_cov_eq_zero μ hcov.posSemidef
      (hcov_s ▸ hv₀_orth_μ)).comp measurable_id (by fun_prop : Measurable fun y : ℝ ↦
        1 - tanh y)).integral_mul_eq_mul_integral (by fun_prop : Continuous fun x : E ι ↦
      id ⟪v₀, x⟫).aestronglyMeasurable (by fun_prop : Continuous fun x : E ι ↦
        (1 - tanh ·) ⟪sStar, x⟫).aestronglyMeasurable
    simp only [Function.comp_def, id_eq] at hmul
    rw [show ∫ x, ⟪v₀, x⟫ * (1 - tanh ⟪sStar, x⟫) ∂μ₁ = _ from hmul, integral_inner_gaussian,
      hv₀_orth_μ, zero_mul]
  have hzero_sStar : ∫ x, ⟪sStar, x⟫ * (1 - tanh ⟪sStar, x⟫) ∂μ₁ = 0 := by
    have hm := integral_comp_inner_gaussian μ hcov.posSemidef sStar (fun y ↦ y * (1 - tanh y))
      (by fun_prop)
    rw [← inner_toEuclideanLin_eq_dotProduct cov sStar sStar, hcov_s] at hm
    rwa [show (fun w : ℝ ↦ w * (1 - tanh w)) = fun w ↦ 2 * (w * (exp (-w) / (exp w +
      exp (-w)))) by ext w; rw [tanh_eq]; field_simp; ring, integral_const_mul,
      integral_mul_exp_neg_div_exp_add_exp_neg_gaussianReal ha_pos, mul_zero] at hm
  have hsub (u : E ι) : Integrable (fun x ↦ ⟪u, x⟫ * (1 - tanh ⟪sStar, x⟫)) μ₁ :=
    ((integrable_inner_gaussian μ cov u).sub (integrable_tanh_inner_mul_inner μ cov sStar
      u)).congr (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [← integral_inner_gaussian μ cov v, ← integral_sub (integrable_inner_gaussian μ cov v)
      (integrable_tanh_inner_mul_inner μ cov sStar v), show (fun x ↦ ⟪v, x⟫ - ⟪v, x⟫ *
      tanh ⟪sStar, x⟫) = fun x ↦ c * (⟪sStar, x⟫ * (1 - tanh ⟪sStar, x⟫)) + ⟪v₀, x⟫ *
      (1 - tanh ⟪sStar, x⟫) by ext x; simp only [v₀, inner_sub_left, real_inner_smul_left]; ring,
    integral_add ((hsub sStar).const_mul c) (hsub v₀), integral_const_mul, hzero_sStar, hzero_v₀,
    mul_zero, add_zero]

/-- Theorem 1(ii) and Remark (`\label{thm:exactly_right_multivariate}`, `main.tex:519, 569`):
under `N(μ, cov)` with positive-definite `cov`, `ŝ* = cov⁻¹ μ` is the unique global maximizer
of the clean-data multivariate logistic log-likelihood. -/
theorem thm_exactly_right_clean_mle (μ : EuclideanSpace ℝ ι) {cov : Matrix ι ι ℝ}
    (hcov : cov.PosDef) : IsMaxOn (multivariateCleanLogLik (multivariateGaussian μ cov)) Set.univ
        (cov⁻¹.toEuclideanLin μ) ∧
      ∀ s : EuclideanSpace ℝ ι,
        IsMaxOn (multivariateCleanLogLik (multivariateGaussian μ cov)) Set.univ s →
          s = cov⁻¹.toEuclideanLin μ := by
  let L := multivariateCleanLogLik (multivariateGaussian μ cov)
  let sStar := cov⁻¹.toEuclideanLin μ
  have hconc := strictConcaveOn_multivariateCleanLogLik μ hcov
  have hmax : IsMaxOn L univ sStar := fun s _ ↦ by
    have ht := (clean_mle_hasDerivAt_zero μ hcov (s - sStar)).hasDerivWithinAt (s := Ioi 0)
    rw [hasDerivWithinAt_iff_tendsto_slope, show Ioi (0 : ℝ) \ {0} = Ioi 0 by ext; simp] at ht
    refine sub_nonpos.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
      (ht.congr fun t ↦ by simp [slope_def_field, sStar]; rfl) ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    have hconv := hconc.concaveOn.2 (mem_univ sStar) (mem_univ s) (by linarith [ht.2]) ht.1.le
      (by ring : (1 - t) + t = 1)
    rw [show sStar + t • (s - sStar) = (1 - t) • sStar + t • s by module]
    exact (le_div_iff₀' ht.1).mpr (by simp only [smul_eq_mul] at hconv; linarith)
  refine ⟨hmax, fun s hs ↦ by_contra fun hne ↦ ?_⟩
  have hstrict := hconc.2 (mem_univ s) (mem_univ sStar) hne (by norm_num) (by norm_num)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have h1 : L s ≤ L sStar := hmax (mem_univ s); have h2 : L sStar ≤ L s := hs (mem_univ sStar)
  have h3 : L ((1 / 2 : ℝ) • s + (1 / 2 : ℝ) • sStar) ≤ L sStar := hmax (mem_univ _)
  simp only [smul_eq_mul] at hstrict; linarith

/-- Theorem 1(ii) (`\label{thm:exactly_right_multivariate}`, `main.tex:519`):
when `μ = onesVec ι`, the unique clean-data logistic MLE is `cov⁻¹ (onesVec ι)`. -/
theorem thm_exactly_right_clean_mle_onesVec {cov : Matrix ι ι ℝ} (hcov : cov.PosDef) :
    IsMaxOn (multivariateCleanLogLik (multivariateGaussian (onesVec ι) cov)) Set.univ
        (cov⁻¹.toEuclideanLin (onesVec ι)) ∧
      ∀ s : EuclideanSpace ℝ ι,
        IsMaxOn (multivariateCleanLogLik (multivariateGaussian (onesVec ι) cov)) Set.univ s →
          s = cov⁻¹.toEuclideanLin (onesVec ι) :=
  thm_exactly_right_clean_mle (onesVec ι) hcov

end CleanLogisticMLE

section DRFitCollinearity

private lemma drfitGradKernel_pos (t b : ℝ) : 0 < drfitGradKernel t b := by
  rw [drfitGradKernel_def]; positivity
private lemma drfitGradKernel_neg_eq (t b : ℝ) :
    drfitGradKernel (-t) b = exp (2 * (1 - b) * t) * drfitGradKernel t b := by
  simp only [drfitGradKernel_def, show -2 * -t = 2 * t by ring]
  rw [show 1 + exp (2 * t) = exp (2 * t) * (1 + exp (-2 * t)) by simp [mul_add, ← exp_add,
      add_comm], mul_rpow (exp_pos _).le (by positivity), ← exp_mul, ← div_div, show exp (2 * t)
      / exp (2 * t * (b + 1)) = exp (2 * (1 - b) * t) * exp (-2 * t) by
    rw [div_eq_mul_inv, ← exp_neg, ← exp_add, ← exp_add]; congr 1; ring]; ring
private lemma continuous_drfitGradKernel (b : ℝ) : Continuous (fun t ↦ drfitGradKernel t b) := by
  simp_rw [drfitGradKernel_def]
  exact (continuous_exp.comp (by fun_prop)).div ((continuous_const.add (continuous_exp.comp
    (by fun_prop))).rpow continuous_const fun _ ↦ Or.inl (add_pos zero_lt_one (exp_pos _)).ne')
    fun _ ↦ (rpow_pos_of_pos (add_pos zero_lt_one (exp_pos _)) _).ne'
private lemma continuous_drfitPsi (p q b : ℝ) :
    Continuous (fun y ↦ p * drfitGradKernel y b - q * drfitGradKernel (-y) b) :=
  (continuous_const.mul (continuous_drfitGradKernel b)).sub
    (continuous_const.mul ((continuous_drfitGradKernel b).comp continuous_neg))
private lemma abs_drfitGradKernel_diff_le {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (t₁ t₂ : ℝ) : |p * drfitGradKernel t₁ b - q * drfitGradKernel t₂ b| ≤ p + q := by
  have hle (t : ℝ) : drfitGradKernel t b ≤ 1 := by
    rw [drfitGradKernel_def, rpow_add (by positivity), rpow_one]
    exact (div_le_one (by positivity)).mpr <| (by linarith : exp (-2 * t) ≤
      1 * (1 + exp (-2 * t))).trans (mul_le_mul_of_nonneg_right
      (one_le_rpow (by linarith [exp_pos (-2 * t)]) hb) (by positivity))
  refine (abs_sub _ _).trans ?_; rw [abs_of_nonneg (mul_nonneg hp (drfitGradKernel_pos _ _).le),
    abs_of_nonneg (mul_nonneg hq (drfitGradKernel_pos _ _).le)]
  linarith [mul_le_of_le_one_right hp (hle t₁), mul_le_of_le_one_right hq (hle t₂)]
private lemma multivariateGaussian_map_neg (μ : E ι) (cov : Matrix ι ι ℝ) :
    (multivariateGaussian μ cov).map Neg.neg = multivariateGaussian (-μ) cov := by
  by_cases hcov : cov.PosSemidef
  · simpa [show (fun x : E ι ↦ (0 : E ι) + (-1 : ℝ) • x) = Neg.neg by ext x; simp] using
      TauCeti.Probability.map_add_smul_multivariateGaussian μ hcov 0 (-1)
  · rw [multivariateGaussian_of_not_posSemidef μ hcov,
      multivariateGaussian_of_not_posSemidef (-μ) hcov]; exact Measure.map_dirac μ
private lemma hasDerivAt_sigmoid_two_rpow (b t : ℝ) :
    HasDerivAt (fun u ↦ (sigmoid (2 * u)) ^ b) (2 * b * drfitGradKernel t b) t := by
  have hs := (hasDerivAt_sigmoid (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 2)
  dsimp only [Function.comp_def] at hs; let s := sigmoid (2 * t)
  refine (hs.rpow_const (p := b) (Or.inl (sigmoid_pos (2 * t)).ne')).congr_deriv ?_
  change s * (1 - s) * 2 * b * s ^ (b - 1) = 2 * b * drfitGradKernel t b
  have h1s : 1 - s = s * exp (-2 * t) := by
    simp only [s]; rw [← sigmoid_neg, ← sigmoid_mul_rexp_neg]; simp
  rw [h1s, show s * (s * exp (-2 * t)) * 2 * b * s ^ (b - 1) = 2 * b * (exp (-2 * t) *
      (s ^ (b - 1) * (s * s))) by ring, ← sq, ← rpow_two s, ← rpow_add (sigmoid_pos (2 * t)),
    show (b - 1) + 2 = b + 1 by ring, drfitGradKernel_def, sigmoid_def (2 * t),
    inv_rpow (by positivity), div_eq_mul_inv, neg_mul]
omit [DecidableEq ι] in
private lemma sigmoid_neg_two_inner_eq (b : ℝ) (u : E ι) :
    (fun x ↦ (sigmoid (-2 * ⟪u, x⟫)) ^ b) = fun x ↦ (sigmoid (2 * ⟪-u, x⟫)) ^ b := by
  ext x; rw [inner_neg_left]; ring_nf
omit [DecidableEq ι] in
private lemma continuous_sigmoid_two_mul_rpow (b : ℝ) (s : E ι) :
    Continuous (fun x : E ι ↦ (sigmoid (2 * ⟪s, x⟫)) ^ b) :=
  (continuous_sigmoid.comp (by fun_prop)).rpow continuous_const fun _ ↦ Or.inl (sigmoid_pos _).ne'
private lemma integrable_sigmoid_two_rpow (μ : E ι) (cov : Matrix ι ι ℝ) {b : ℝ} (hb : 0 ≤ b)
    (s : E ι) : Integrable (fun x ↦ (sigmoid (2 * ⟪s, x⟫)) ^ b) (multivariateGaussian μ cov) :=
  (integrable_const (1 : ℝ)).mono' (continuous_sigmoid_two_mul_rpow b s).aestronglyMeasurable
    (Eventually.of_forall fun _ ↦ (norm_eq_abs _).trans_le <| (abs_of_nonneg (rpow_nonneg
      (sigmoid_nonneg _) _)).trans_le (rpow_le_one (sigmoid_nonneg _) (sigmoid_le_one _) hb))

/-- Directional derivative formula for the contaminated multivariate Gaussian DRFit objective:
`d/dt |_{t=0} ℰ_b(s + t • v) = 2 b E[⟪v, X⟫ (p g(⟪s, X⟫; b) - q g(-⟪s, X⟫; b))]`. -/
theorem hasDerivAt_multivariateDRFitExpObj_add_smul (μ : EuclideanSpace ℝ ι)
    (cov : Matrix ι ι ℝ) {p q b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (s v : EuclideanSpace ℝ ι) : HasDerivAt (fun t : ℝ ↦ multivariateDRFitExpObj
      (ENNReal.ofReal p • multivariateGaussian μ cov +
        ENNReal.ofReal q • multivariateGaussian (-μ) cov) b (s + t • v))
      (2 * b * ∫ x, ⟪v, x⟫ * (p * drfitGradKernel ⟪s, x⟫ b -
        q * drfitGradKernel (-⟪s, x⟫) b) ∂(multivariateGaussian μ cov)) (0 : ℝ) := by
  let μ₁ := multivariateGaussian μ cov; let I := integrable_sigmoid_two_rpow (ι := ι)
  let F : ℝ → E ι → ℝ := fun t x ↦
    p * (sigmoid (2 * ⟪s + t • v, x⟫)) ^ b + q * (sigmoid (-2 * ⟪s + t • v, x⟫)) ^ b
  let F' : ℝ → E ι → ℝ := fun t x ↦ 2 * b * (⟪v, x⟫ *
    (p * drfitGradKernel ⟪s + t • v, x⟫ b - q * drfitGradKernel (-⟪s + t • v, x⟫) b))
  rw [show (fun t : ℝ ↦ multivariateDRFitExpObj _ b (s + t • v)) = fun t : ℝ ↦ ∫ x, F t x ∂μ₁
      from funext fun t ↦ by
    let u := s + t • v
    rw [multivariateDRFitExpObj_def, integral_add_measure ((I μ cov hb u).smul_measure
        ENNReal.ofReal_ne_top) ((I (-μ) cov hb u).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq, ← multivariateGaussian_map_neg μ cov,
      integral_map measurable_neg.aemeasurable
        (continuous_sigmoid_two_mul_rpow b u).aestronglyMeasurable]
    simp_rw [inner_neg_right, mul_neg, ← neg_mul]; rw [← integral_const_mul,
      ← integral_const_mul, ← integral_add ((I μ cov hb u).const_mul p)
        (((sigmoid_neg_two_inner_eq b u) ▸ I μ cov hb (-u)).const_mul q)]]
  have hF_meas : ∀ᶠ t in nhds 0, AEStronglyMeasurable (F t) μ₁ := Eventually.of_forall fun t ↦
    ((continuous_const.mul (continuous_sigmoid_two_mul_rpow b (s + t • v))).add
      (continuous_const.mul (sigmoid_neg_two_inner_eq b (s + t • v) ▸
        continuous_sigmoid_two_mul_rpow b (-(s + t • v))))).aestronglyMeasurable
  have hF_int : Integrable (F 0) μ₁ := (((I μ cov hb s).const_mul p).add
    ((sigmoid_neg_two_inner_eq b s ▸ I μ cov hb (-s)).const_mul q)).congr
    (Eventually.of_forall fun x ↦ by simp [F])
  have hF'_meas : AEStronglyMeasurable (F' 0) μ₁ := by
    have hcont : Continuous (fun x : E ι ↦ 2 * b * (⟪v, x⟫ * (p * drfitGradKernel ⟪s, x⟫ b -
        q * drfitGradKernel (-⟪s, x⟫) b))) := continuous_const.mul ((continuous_const.inner
      continuous_id).mul ((continuous_drfitPsi p q b).comp
        (continuous_const.inner continuous_id)))
    exact hcont.aestronglyMeasurable.congr (Eventually.of_forall fun x ↦ by simp [F'])
  have h_bound : ∀ x, ∀ t ∈ (Set.univ : Set ℝ), ‖F' t x‖ ≤ (2 * b * (p + q)) * |⟪v, x⟫| := by
    intro x t _; rw [norm_eq_abs, abs_mul (2 * b), abs_mul ⟪v, x⟫, abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_drfitGradKernel_diff_le
      hp hq hb _ _) (abs_nonneg _)) (by positivity)).trans_eq (by ring)
  have h_diff : ∀ x, ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (F · x) (F' t x) t := fun x t _ ↦ by
    have hin : HasDerivAt (fun u : ℝ ↦ ⟪s + u • v, x⟫) ⟪v, x⟫ t := by
      simpa [inner_add_left, real_inner_smul_left] using
        (hasDerivAt_const t ⟪s, x⟫).fun_add ((hasDerivAt_id' t).mul_const ⟪v, x⟫)
    have hneg : HasDerivAt (fun u : ℝ ↦ q * (sigmoid (-2 * ⟪s + u • v, x⟫)) ^ b)
        (q * (2 * b * drfitGradKernel (-⟪s + t • v, x⟫) b * (-⟪v, x⟫))) t := by
      rw [show (fun u : ℝ ↦ q * (sigmoid (-2 * ⟪s + u • v, x⟫)) ^ b) =
          fun u ↦ q * (sigmoid (2 * (-⟪s + u • v, x⟫))) ^ b by ext u; ring_nf]
      exact ((hasDerivAt_sigmoid_two_rpow b (-⟪s + t • v, x⟫)).comp t hin.neg).const_mul q
    refine ((((hasDerivAt_sigmoid_two_rpow b ⟪s + t • v, x⟫).comp t hin).const_mul p).fun_add
      hneg).congr_deriv ?_; simp only [F']; ring
  simpa [F', integral_const_mul] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem
    hF_meas hF_int hF'_meas (Eventually.of_forall h_bound)
    ((integrable_inner_gaussian μ cov v).abs.const_mul _) (Eventually.of_forall h_diff)).2

/-- Single-crossing helper (`main.tex:545-547`): for `0 ≤ b < 1`, `0 ≤ q < 1/2`, `p + q = 1`,
and atomless `ν` with finite first moment, `E[Y (p g(Y; b) - q g(-Y; b))] = 0` and
`E[p g(Y; b) - q g(-Y; b)] = 0` cannot both hold. -/
theorem not_integral_drfitGradKernel_both_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hnoatom : ∀ t : ℝ, ν {t} = 0) (hint : Integrable id ν)
    {p q b : ℝ} (hpq : p + q = 1) (hq0 : 0 ≤ q) (hq : q < 1 / 2) (hb0 : 0 ≤ b) (hb1 : b < 1) :
    ¬ (∫ y, y * (p * drfitGradKernel y b - q * drfitGradKernel (-y) b) ∂ν = 0 ∧
        ∫ y, (p * drfitGradKernel y b - q * drfitGradKernel (-y) b) ∂ν = 0) := by
  rintro ⟨h1, h0⟩; let ψ : ℝ → ℝ := fun y ↦ p * drfitGradKernel y b - q * drfitGradKernel (-y) b
  have hp_pos : 0 < p := by linarith
  have hψ_cont := continuous_drfitPsi p q b
  have hint_ψ : Integrable ψ ν := (integrable_const (p + q)).mono' hψ_cont.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ (norm_eq_abs _).trans_le
      (abs_drfitGradKernel_diff_le hp_pos.le hq0 hb0 y (-y)))
  have hint_yψ : Integrable (fun y ↦ y * ψ y) ν := hint.abs.mono'
    (continuous_id.mul hψ_cont).aestronglyMeasurable (Eventually.of_forall fun y ↦ by
      rw [norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg y)
        ((abs_drfitGradKernel_diff_le hp_pos.le hq0 hb0 y (-y)).trans_eq hpq))
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have hψ_pos : ∀ y, 0 < ψ y := fun y ↦ by simp [ψ, hp_pos, drfitGradKernel_pos]
    exact absurd (((integral_eq_zero_iff_of_nonneg (fun y ↦ (hψ_pos y).le) hint_ψ).mp h0).mono
      fun y hy ↦ (hψ_pos y).ne' hy).exists (by simp)
  · let t₀ := log (p / q) / (2 * (1 - b)); have h1b : 0 < 2 * (1 - b) := by linarith
    have hψ_fac (y : ℝ) : ψ y = q * drfitGradKernel y b *
        (exp (2 * (1 - b) * t₀) - exp (2 * (1 - b) * y)) := by
      simp only [ψ, drfitGradKernel_neg_eq, t₀, mul_div_cancel₀ _ h1b.ne',
        exp_log (div_pos hp_pos hq_pos)]; field_simp [hq_pos.ne']
    let f : ℝ → ℝ := fun y ↦ t₀ * ψ y - y * ψ y
    have hf_pos (y : ℝ) (hy : y ≠ t₀) : 0 < f y := by
      have hg := mul_pos hq_pos (drfitGradKernel_pos y b)
      rw [show f y = (t₀ - y) * ψ y by dsimp only [f]; ring, hψ_fac]
      rcases lt_or_gt_of_ne hy with h | h <;> [exact mul_pos (sub_pos.mpr h) (mul_pos hg
        (sub_pos.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h h1b))));
        exact mul_pos_of_neg_of_neg (sub_neg.mpr h) (mul_neg_of_pos_of_neg hg
          (sub_neg.mpr (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h h1b))))]
    have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ if h : y = t₀ then by simp [f, h] else
      (hf_pos y h).le) ((hint_ψ.const_mul t₀).sub hint_yψ)).mp (by
        rw [integral_sub (hint_ψ.const_mul t₀) hint_yψ, integral_const_mul, h0, h1]; ring)
    exact absurd ((hae.and (ae_iff.mpr (by simpa using hnoatom t₀))).mono fun y ⟨hfy, hy⟩ ↦
      (hf_pos y hy).ne' hfy).exists (by simp)

/-- Collinearity / alignment theorem (`main.tex:530-551`): under contaminated multivariate
Gaussian data (`cov.PosDef`, `μ ≠ 0`, `p + q = 1`, `0 ≤ q < 1/2`, `0 < b < 1`), every stationary
point `s` satisfies `s = c • gaussianNormalizedDir cov μ` for some `c > 0`. -/
theorem multivariateDRFit_stationary_collinear (μ : EuclideanSpace ℝ ι) {cov : Matrix ι ι ℝ}
    (hcov : cov.PosDef) (hμ : μ ≠ 0) {p q b : ℝ} (hpq : p + q = 1) (hq0 : 0 ≤ q) (hq : q < 1 / 2)
    (hb0 : 0 < b) (hb1 : b < 1) {s : EuclideanSpace ℝ ι} (hs : ∀ v : EuclideanSpace ℝ ι,
      ∫ x, ⟪v, x⟫ * (p * drfitGradKernel ⟪s, x⟫ b - q * drfitGradKernel (-⟪s, x⟫) b)
        ∂(multivariateGaussian μ cov) = 0) :
    ∃ c : ℝ, 0 < c ∧ s = c • gaussianNormalizedDir cov μ := by
  let μ₁ := multivariateGaussian μ cov; have hp_pos : 0 < p := by linarith
  let ψ : ℝ → ℝ := fun y ↦ p * drfitGradKernel y b - q * drfitGradKernel (-y) b
  have hψ_cont := continuous_drfitPsi p q b
  have hs_ne : s ≠ 0 := fun hs0 ↦ by
    have hμ_int := hs μ; simp_rw [hs0, inner_zero_left, neg_zero, ← sub_mul] at hμ_int
    rw [integral_mul_const, integral_inner_gaussian, real_inner_self_eq_norm_sq] at hμ_int
    linarith [mul_pos (mul_pos (by linarith : 0 < p - q) (drfitGradKernel_pos 0 b))
      (sq_pos_of_pos (norm_pos_iff.mpr hμ))]
  have hψ_ne_zero : ∫ x, ψ ⟪s, x⟫ ∂μ₁ ≠ 0 := fun hzero ↦
    not_integral_drfitGradKernel_both_zero (fun t ↦ (nullSingletonClass_gaussianReal
      (toNNReal_pos.mpr (dotProduct_mulVec_pos_of_posDef hcov hs_ne)).ne').measure_singleton t)
      IsGaussian.integrable_id hpq hq0 hq hb0.le hb1
      ⟨(integral_comp_inner_gaussian μ hcov.posSemidef s (fun y ↦ y * ψ y)
        (continuous_id.mul hψ_cont)).symm.trans (hs s),
       (integral_comp_inner_gaussian μ hcov.posSemidef s ψ hψ_cont).symm.trans hzero⟩
  have horth_imp (v : E ι) (hv : ⟪v, cov.toEuclideanLin s⟫ = 0) : ⟪v, μ⟫ = 0 := by
    have hmul := ((indepFun_inner_multivariateGaussian_of_inner_cov_eq_zero μ hcov.posSemidef
      hv).comp measurable_id hψ_cont.measurable).integral_mul_eq_mul_integral
      (by fun_prop : Continuous fun x : E ι ↦ id ⟪v, x⟫).aestronglyMeasurable
      (hψ_cont.comp (continuous_const.inner continuous_id)).aestronglyMeasurable
    simp only [Function.comp_def, id_eq] at hmul
    have hsv := (show ∫ x, ⟪v, x⟫ * ψ ⟪s, x⟫ ∂μ₁ = _ from hmul).symm.trans (hs v)
    rw [integral_inner_gaussian] at hsv; exact (mul_eq_zero.mp hsv).resolve_right hψ_ne_zero
  let wcov := cov.toEuclideanLin s; let a := ⟪wcov, μ⟫ / ⟪wcov, wcov⟫
  have hww_ne : ⟪wcov, wcov⟫ ≠ 0 := fun h ↦ by
    have hp : 0 < ⟪s, wcov⟫ := (inner_toEuclideanLin_eq_dotProduct cov s s).symm ▸
      dotProduct_mulVec_pos_of_posDef hcov hs_ne
    simp [inner_self_eq_zero.mp h] at hp
  have hdiff_orth : ⟪μ - a • wcov, wcov⟫ = 0 := by
    simp only [a, inner_sub_left, real_inner_smul_left]; field_simp [hww_ne]
    rw [real_inner_comm μ wcov, sub_self]
  have hμ_eq : μ = a • cov.toEuclideanLin s := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [← real_inner_self_eq_norm_sq, inner_sub_right, horth_imp _ hdiff_orth,
      real_inner_smul_right, hdiff_orth]; ring)))
  have ha_ne : a ≠ 0 := fun ha0 ↦ hμ (by rw [hμ_eq, ha0, zero_smul])
  let w := cov⁻¹.toEuclideanLin μ; let d := a⁻¹
  have hs_eq_dw : s = d • w := by
    rw [show w = cov⁻¹.toEuclideanLin (a • wcov) from congrArg cov⁻¹.toEuclideanLin hμ_eq,
      map_smul, show cov⁻¹.toEuclideanLin wcov = s by simpa [wcov] using
        (cov.toEuclideanCLE hcov.det_pos.ne').symm_apply_apply s, smul_smul,
      inv_mul_cancel₀ ha_ne, one_smul]
  have hm_pos : 0 < ⟪w, μ⟫ := (real_inner_comm w μ ▸ inner_toEuclideanLin_eq_dotProduct cov⁻¹ μ
    μ).symm ▸ dotProduct_mulVec_pos_of_posDef hcov.inv hμ
  have hd_pos : 0 < d := by
    by_contra hd_le; have hd_lt : d < 0 := lt_of_le_of_ne (not_lt.mp hd_le) (inv_ne_zero ha_ne)
    let k := -d; let m := ⟪w, μ⟫; let g := gaussianPDFReal m m.toNNReal
    let G : ℝ → ℝ := fun u ↦ g u * (u * ψ (d * u))
    have hψ_mul : Continuous fun y : ℝ ↦ y * ψ (d * y) :=
      continuous_id.mul (hψ_cont.comp (continuous_const.mul continuous_id))
    have hw_zero : ∫ u, G u = 0 := by
      have hm1 := integral_comp_inner_gaussian μ hcov.posSemidef w (fun y ↦ y * ψ (d * y)) hψ_mul
      rw [← inner_toEuclideanLin_eq_dotProduct cov w w,
        toEuclideanLin_inv_cancel_left hcov] at hm1
      rw [show ∫ u, G u = ∫ u, u * ψ (d * u) ∂(gaussianReal m m.toNNReal) from
        (integral_gaussianReal_eq_integral_smul (toNNReal_pos.mpr hm_pos).ne').symm, ← hm1]
      simpa [hs_eq_dw, real_inner_smul_left] using hs w
    have hG_int : Integrable G volume := by
      have h := (IsGaussian.integrable_id (μ := gaussianReal m m.toNNReal)).abs
      rw [gaussianReal_of_var_ne_zero m (toNNReal_pos.mpr hm_pos).ne', integrable_withDensity_iff
        (measurable_gaussianPDF m m.toNNReal) (Eventually.of_forall fun _ ↦
          gaussianPDF_lt_top)] at h
      simp only [toReal_gaussianPDF, id_eq] at h
      refine h.mono' ((measurable_gaussianPDFReal m m.toNNReal).aestronglyMeasurable.mul
        hψ_mul.aestronglyMeasurable) (Eventually.of_forall fun u ↦ ?_)
      rw [norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        mul_comm (g u)]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg u)
        ((abs_drfitGradKernel_diff_le hp_pos.le hq0 hb0.le _ _).trans_eq hpq))
        (gaussianPDFReal_nonneg _ _ _)
    have hG_sum_zero : ∫ u in Set.Ioi 0, (G u + G (-u)) = 0 := by
      have h1 := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hG_int
      have h2 := (integral_comp_neg_Ioi (0 : ℝ) G).symm; rw [neg_zero] at h2
      rw [Set.compl_Ioi, h2] at h1
      rw [integral_add hG_int.integrableOn hG_int.comp_neg.integrableOn]; linarith
    have hG_pos (u : ℝ) (hu : u ∈ Set.Ioi (0 : ℝ)) : 0 < G u + G (-u) := by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu; let e := exp (2 * u)
      let g₁ := drfitGradKernel (k * u) b; let g₂ := drfitGradKernel (-(k * u)) b
      have hpdf_rel : g u = e * g (-u) := by
        have hm_ne : m ≠ 0 := hm_pos.ne'; simp only [g, e, gaussianPDFReal_def, coe_toNNReal m
          hm_pos.le]; rw [mul_left_comm (exp (2 * u)), ← exp_add]; congr 2; field_simp; ring
      have hg_lt : g₁ < g₂ := by
        simp only [g₁, g₂, drfitGradKernel_neg_eq]
        exact lt_mul_of_one_lt_left (drfitGradKernel_pos _ _)
          (one_lt_exp_iff.mpr (by nlinarith [mul_pos (neg_pos.mpr hd_lt) hu_pos]))
      have hdiff_pos : 0 < e * ψ (-(k * u)) - ψ (k * u) := by
        rw [show e * ψ (-(k * u)) - ψ (k * u) = (p * e + q) * g₂ - (q * e + p) * g₁ by
          simp only [ψ, g₁, g₂, neg_neg]; ring]
        linarith [mul_lt_mul'' (by nlinarith [one_lt_exp_iff.mpr (by linarith : 0 < 2 * u)] :
          q * e + p < p * e + q) hg_lt (by positivity) (drfitGradKernel_pos _ _).le]
      rw [show G u + G (-u) = u * g (-u) * (e * ψ (-(k * u)) - ψ (k * u)) by
        simp only [G, hpdf_rel, k, neg_mul, neg_neg, mul_neg]; ring]
      exact mul_pos (mul_pos hu_pos (gaussianPDFReal_pos m m.toNNReal (-u)
        (toNNReal_pos.mpr hm_pos).ne')) hdiff_pos
    have hpos_int : 0 < ∫ u in Set.Ioi 0, (G u + G (-u)) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
          fun u hu ↦ (hG_pos u hu).le) (hG_int.add hG_int.comp_neg).integrableOn, show
        Function.support (fun u ↦ G u + G (-u)) ∩ Set.Ioi 0 = Set.Ioi 0 by ext u; exact
        ⟨fun h ↦ h.2, fun hu ↦ ⟨(hG_pos u hu).ne', hu⟩⟩, volume_Ioi]; simp
    linarith
  have hw_ne : w ≠ 0 := fun hw0 ↦ by simp [hw0] at hm_pos
  refine ⟨d * ‖w‖, mul_pos hd_pos (norm_pos_iff.mpr hw_ne), ?_⟩
  rw [gaussianNormalizedDir_def, hs_eq_dw, smul_smul, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_ne), mul_one]

/-- Every critical point (`HasFDerivAt ... 0 s`) of the contaminated multivariate Gaussian
DRFit objective (`0 < b < 1`, `0 ≤ q < 1/2`) is a positive multiple of
`gaussianNormalizedDir cov μ`. -/
theorem multivariateDRFit_hasFDerivAt_zero_collinear (μ : EuclideanSpace ℝ ι)
    {cov : Matrix ι ι ℝ} (hcov : cov.PosDef) (hμ : μ ≠ 0) {p q b : ℝ} (hpq : p + q = 1)
    (hq0 : 0 ≤ q) (hq : q < 1 / 2) (hb0 : 0 < b) (hb1 : b < 1) {s : EuclideanSpace ℝ ι}
    (hs : HasFDerivAt (multivariateDRFitExpObj
      (ENNReal.ofReal p • multivariateGaussian μ cov +
        ENNReal.ofReal q • multivariateGaussian (-μ) cov) b)
      (0 : EuclideanSpace ℝ ι →L[ℝ] ℝ) s) :
    ∃ c : ℝ, 0 < c ∧ s = c • gaussianNormalizedDir cov μ := by
  refine multivariateDRFit_stationary_collinear μ hcov hμ hpq hq0 hq hb0 hb1 fun v ↦ ?_
  have h0 := ((by simpa only [zero_smul, add_zero] using hs : HasFDerivAt _ (0 : E ι →L[ℝ] ℝ)
    (s + (0 : ℝ) • v)).comp_hasDerivAt 0 (hasDerivAt_add_smul s v 0)).congr_deriv (zero_apply v)
  exact (mul_eq_zero.mp (h0.unique (hasDerivAt_multivariateDRFitExpObj_add_smul μ cov
    (by linarith) hq0 hb0.le s v)).symm).resolve_left (by positivity)

/-- Every global maximizer of the contaminated multivariate Gaussian DRFit objective
(`0 < b < 1`, `0 ≤ q < 1/2`) is a positive multiple of `gaussianNormalizedDir cov μ`. -/
theorem multivariateDRFit_isMaxOn_collinear (μ : EuclideanSpace ℝ ι) {cov : Matrix ι ι ℝ}
    (hcov : cov.PosDef) (hμ : μ ≠ 0) {p q b : ℝ} (hpq : p + q = 1) (hq0 : 0 ≤ q) (hq : q < 1 / 2)
    (hb0 : 0 < b) (hb1 : b < 1) {s : EuclideanSpace ℝ ι}
    (hs : IsMaxOn (multivariateDRFitExpObj
      (ENNReal.ofReal p • multivariateGaussian μ cov +
        ENNReal.ofReal q • multivariateGaussian (-μ) cov) b) Set.univ s) :
    ∃ c : ℝ, 0 < c ∧ s = c • gaussianNormalizedDir cov μ := by
  refine multivariateDRFit_stationary_collinear μ hcov hμ hpq hq0 hq hb0 hb1 fun v ↦ ?_
  have hmax_t : IsMaxOn (fun t : ℝ ↦ multivariateDRFitExpObj _ b (s + t • v)) Set.univ (0 : ℝ) :=
    fun t _ ↦ (hs (Set.mem_univ (s + t • v))).trans_eq (by simp)
  exact (mul_eq_zero.mp ((hmax_t.isLocalMax univ_mem).hasDerivAt_eq_zero
    (hasDerivAt_multivariateDRFitExpObj_add_smul μ cov (by linarith) hq0
      hb0.le s v))).resolve_left (by positivity)

end DRFitCollinearity

end Papers.arxiv_2112_08102

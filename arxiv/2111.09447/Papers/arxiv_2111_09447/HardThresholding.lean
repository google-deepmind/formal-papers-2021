module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia L. Oliveira, Jing Lei, Ryan J.
   Tibshirani, "Unbiased Risk Estimation in the Normal Means Problem via Coupled Bootstrap
   Techniques", arXiv:2111.09447v1, https://arxiv.org/abs/2111.09447. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2111_09447.Basic
public import Papers.arxiv_2111_09447.NoiselessLimit
public import Papers.arxiv_2111_09447.SURE

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2111_09447.GaussianApprox
import TauCeti.Analysis.Sobolev.WeakDeriv.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Hard-Thresholding Estimator: Noiseless Limit, SURE Bias, and Domination Failure

Exact finite-`α` evaluation of `cbSteinTerm` for coordinatewise hard thresholding
`hardThreshold t`, pointwise and almost-sure noiseless limits as `α → 0⁺`, failure of diagonal
weak differentiability (`HasDiagWeakPartials`), exact bias of the limiting SURE functional, and
failure of the `L²`-domination condition, formalized under standard Lean axioms.

## Main declarations

- `hardThreshold`, `hardThreshold_def`, `hardThreshold_apply`, `measurable_hardThreshold`,
  `norm_hardThreshold_le`, `memLp_hardThreshold`
- `integral_Iic_id_gaussianReal`, `integral_Iio_id_gaussianReal`,
  `integral_Ici_id_gaussianReal`, `integral_Iic_sq_gaussianReal`, `integral_Ici_sq_gaussianReal`
- `cbSteinTerm_hardThreshold_eq`, `cbSteinTerm_hardThreshold_eq_of_pos`,
  `appendixD_intermediate_step_ne`
- `tendsto_cbSteinTerm_hardThreshold`, `ae_tendsto_cbSteinTerm_hardThreshold`,
  `ae_volume_tendsto_cbSteinTerm_hardThreshold`, `ae_tendsto_cbInfEstimator_hardThreshold`,
  `tendsto_byInfEstimator_hardThreshold`, `ae_tendsto_byInfEstimator_hardThreshold`
- `not_hasDiagWeakPartials_hardThreshold`, `risk_hardThreshold_sub_integral_sureEstimator`,
  `integral_sureEstimator_hardThreshold_ne_risk`
- `not_exists_dominating_cbSteinTerm_hardThreshold`

## Source correspondence

- `arXiv:2111.09447v3` (`paper_revised_toarxiv.tex`): Section 3
  (`\label{rem:cb_noiseless_ht}`, `\eqref{eq:cb_noiseless_ht}`), Section 4.3
  (`\label{rem:cb_ivar_ht}`, `\eqref{eq:h_dominate}`), and Appendix D.

## Formalization Notes

- In `arXiv:2111.09447v3` Appendix D (`\label{app:cb_noiseless_ht}`, lines 2150–2188), line 2152
  writes `y / √α` while omitting `1 / √α` on the `ω_i²` term, and lines 2173–2187 equate
  `E[ω_i (y_i + √α ω_i) 1{|y_i + √α ω_i| > t}]` to the formula for
  `(1 / √α) E[ω_i (y_i + √α ω_i) 1{...}]` (omitting the outer `1 / √α` factor from the LHS and
  the outer `2 / √α` factor from line 2146); see `appendixD_intermediate_step_ne` and
  `cbSteinTerm_hardThreshold_eq`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace WithLp Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology Distributions

namespace Papers.arxiv_2111_09447

/-! ### 1. Hard-thresholding estimator and basic integrability properties -/

/-- Coordinatewise hard-thresholding estimator $g_t(y)_i = y_i \mathbf{1}\{|y_i| \ge t\}$ on
`Euc n`. -/
def hardThreshold {n : ℕ} (t : ℝ) (y : Euc n) : Euc n :=
  WithLp.toLp 2 fun i ↦ if t ≤ |y i| then y i else 0

theorem hardThreshold_def {n : ℕ} (t : ℝ) :
    hardThreshold (n := n) t = fun y ↦ WithLp.toLp 2 fun i ↦ if t ≤ |y i| then y i else 0 := by
  rfl

@[simp, grind =] theorem hardThreshold_apply {n : ℕ} (t : ℝ) (y : Euc n) (i : Fin n) :
    hardThreshold t y i = if t ≤ |y i| then y i else 0 := by rfl

/-- Hard thresholding is Borel measurable on `Euc n`. -/
theorem measurable_hardThreshold {n : ℕ} (t : ℝ) : Measurable (hardThreshold (n := n) t) := by
  rw [hardThreshold_def]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  have hi : Measurable fun y : Euc n ↦ y i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
  exact Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp hi))
    hi measurable_const

/-- Hard thresholding is a contraction toward the origin: `‖hardThreshold t y‖ ≤ ‖y‖`. -/
theorem norm_hardThreshold_le {n : ℕ} (t : ℝ) (y : Euc n) : ‖hardThreshold t y‖ ≤ ‖y‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (hardThreshold t y)), ← Real.sqrt_sq (norm_nonneg y)]
  refine Real.sqrt_le_sqrt ?_
  simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hardThreshold_apply]
  split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]; exact sq_nonneg _

/-- Under any Gaussian measure on `Euc n`, `hardThreshold t` belongs to `Lᵖ` for all `p ≠ ⊤`. -/
theorem memLp_hardThreshold {n : ℕ} (μ : Measure (Euc n)) [IsGaussian μ] (t : ℝ) {p : ℝ≥0∞}
    (hp : p ≠ ⊤) : MemLp (hardThreshold t) p μ :=
  (IsGaussian.memLp_id μ p hp).mono (measurable_hardThreshold t).aestronglyMeasurable
    (.of_forall fun y ↦ norm_hardThreshold_le t y)

private lemma memLp_hardThreshold_shift {n : ℕ} (σ α t : ℝ) (y : Euc n) :
    MemLp (fun z : Euc n ↦ hardThreshold t (y + Real.sqrt α • z)) 2 (normalMeansLaw 0 σ) := by
  have hlin : MemLp (fun z : Euc n ↦ y + Real.sqrt α • z) 2 (normalMeansLaw 0 σ) :=
    (memLp_const y).add
      ((IsGaussian.memLp_id (normalMeansLaw 0 σ) 2 (by simp)).const_smul (Real.sqrt α))
  have hmeas : Measurable fun z : Euc n ↦ hardThreshold t (y + Real.sqrt α • z) :=
    (measurable_hardThreshold t).comp (measurable_const.add (measurable_const_smul _))
  exact hlin.mono hmeas.aestronglyMeasurable (.of_forall fun z ↦ norm_hardThreshold_le t _)

/-! ### 2. Truncated one-dimensional Gaussian moments -/

private lemma var_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (v : ℝ) * gaussianPDFReal 0 v x = √(v : ℝ) * gaussianPDFReal 0 1 (x / √(v : ℝ)) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsq : (v : ℝ) / √(v : ℝ) = √(v : ℝ) :=
    (div_eq_iff (Real.sqrt_ne_zero'.mpr hv_pos)).mpr (Real.mul_self_sqrt hv_pos.le).symm
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 v x, sub_zero]
  calc (v : ℝ) * (gaussianPDFReal 0 1 (x / √(v : ℝ)) / √(v : ℝ))
    _ = ((v : ℝ) / √(v : ℝ)) * gaussianPDFReal 0 1 (x / √(v : ℝ)) := by ring
    _ = √(v : ℝ) * gaussianPDFReal 0 1 (x / √(v : ℝ)) := by rw [hsq]

private lemma tendsto_gaussianPDFReal_zero_atTop {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal 0 v) atTop (𝓝 0) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hdiv : Tendsto (fun x : ℝ ↦ -(x ^ 2) / (2 * (v : ℝ))) atTop atBot :=
    ((tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero)).atBot_div_const
      (by positivity : (0 : ℝ) < 2 * (v : ℝ))).congr (fun _ ↦ rfl)
  have hlim := (Real.tendsto_exp_atBot.comp hdiv).const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹
  rw [mul_zero] at hlim
  refine hlim.congr fun x ↦ ?_
  dsimp only [Function.comp_def]
  rw [gaussianPDFReal_def]
  simp only [sub_zero]

private lemma tendsto_gaussianPDFReal_zero_atBot {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (gaussianPDFReal 0 v) atBot (𝓝 0) := by
  have hneg : gaussianPDFReal 0 v = fun x ↦ gaussianPDFReal 0 v (-x) :=
    funext fun x ↦ (TauCeti.Probability.gaussianPDFReal_zero_neg v x).symm
  rw [hneg]
  exact (tendsto_gaussianPDFReal_zero_atTop hv).comp tendsto_neg_atBot_atTop

private lemma setIntegral_gaussianReal_eq_volume {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) {s : Set ℝ}
    (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ z in s, f z ∂gaussianReal m v = ∫ z in s, f z * gaussianPDFReal m v z ∂volume := by
  rw [gaussianReal_of_var_ne_zero m hv,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF m v)
      (.of_forall fun _ ↦ gaussianPDF_lt_top) f hs]
  refine setIntegral_congr_fun hs fun z _ ↦ ?_
  rw [smul_eq_mul, toReal_gaussianPDF, mul_comm]

private lemma integrable_id_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 v z) volume := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal' (μ := 0) (v := v) 1 (by simp)).integrable le_rfl
  exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
    hid).congr (.of_forall fun z ↦ by simp [smul_eq_mul, mul_comm])

private lemma integrable_sq_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (fun z : ℝ ↦ z ^ 2 * gaussianPDFReal 0 v z) volume := by
  have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 v) := by
    have h := (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by simp)).integrable_sq
    exact h.congr (.of_forall fun z ↦ by simp)
  exact ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
    hsq).congr (.of_forall fun z ↦ by simp [smul_eq_mul, mul_comm])

private lemma hasDerivAt_neg_var_mul_gaussianPDFReal {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    HasDerivAt (fun x ↦ -(v : ℝ) * gaussianPDFReal 0 v x) (z * gaussianPDFReal 0 v z) z := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hd := (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v z).const_mul (-(v : ℝ))
  refine hd.congr_deriv ?_
  field_simp [hv_ne]
  ring

/-- Lower truncated first moment of `N(0, v)` (`v ≠ 0`) on `Iic a`:
`∫ z in Iic a, z ∂gaussianReal 0 v = -√v * φ(a / √v)`. -/
theorem integral_Iic_id_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ z in Iic a, z ∂gaussianReal 0 v = -√(v : ℝ) * gaussianPDFReal 0 1 (a / √(v : ℝ)) := by
  have hlim : Tendsto (fun z ↦ -(v : ℝ) * gaussianPDFReal 0 v z) atBot (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_gaussianPDFReal_zero_atBot hv).const_mul (-(v : ℝ))
  have hint := integral_Iic_of_hasDerivAt_of_tendsto' (a := a)
    (fun x _ ↦ hasDerivAt_neg_var_mul_gaussianPDFReal hv x)
    (integrable_id_mul_gaussianPDFReal hv).integrableOn hlim
  rw [setIntegral_gaussianReal_eq_volume hv measurableSet_Iic, hint, sub_zero,
    neg_mul, var_mul_gaussianPDFReal hv a, neg_mul]

/-- Lower truncated first moment of `N(0, v)` (`v ≠ 0`) on `Iio a`:
`∫ z in Iio a, z ∂gaussianReal 0 v = -√v * φ(a / √v)`. -/
theorem integral_Iio_id_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ z in Iio a, z ∂gaussianReal 0 v = -√(v : ℝ) * gaussianPDFReal 0 1 (a / √(v : ℝ)) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  rw [setIntegral_congr_set Iio_ae_eq_Iic]
  exact integral_Iic_id_gaussianReal hv a

/-- Upper truncated first moment of `N(0, v)` (`v ≠ 0`) on `Ici b`:
`∫ z in Ici b, z ∂gaussianReal 0 v = √v * φ(b / √v)`. -/
theorem integral_Ici_id_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (b : ℝ) :
    ∫ z in Ici b, z ∂gaussianReal 0 v = √(v : ℝ) * gaussianPDFReal 0 1 (b / √(v : ℝ)) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hlim : Tendsto (fun z ↦ -(v : ℝ) * gaussianPDFReal 0 v z) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_gaussianPDFReal_zero_atTop hv).const_mul (-(v : ℝ))
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' (a := b)
    (fun x _ ↦ hasDerivAt_neg_var_mul_gaussianPDFReal hv x)
    (integrable_id_mul_gaussianPDFReal hv).integrableOn hlim
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    setIntegral_gaussianReal_eq_volume hv measurableSet_Ioi, hint, zero_sub, neg_mul, neg_neg,
    var_mul_gaussianPDFReal hv b]

private lemma hasDerivAt_truncSqAntideriv {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    HasDerivAt (fun x ↦ -(v : ℝ) * x * gaussianPDFReal 0 v x + (v : ℝ) * cdf (gaussianReal 0 v) x)
      (z ^ 2 * gaussianPDFReal 0 v z) z := by
  have hv_ne : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have h1 : HasDerivAt (fun x : ℝ ↦ -(v : ℝ) * x) (-(v : ℝ)) z := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (-(v : ℝ))
  have h2 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v z
  have h12 : HasDerivAt (fun x ↦ -(v : ℝ) * x * gaussianPDFReal 0 v x)
      (-(v : ℝ) * gaussianPDFReal 0 v z +
        (-(v : ℝ) * z) * (-(z - 0) / (v : ℝ) * gaussianPDFReal 0 v z)) z :=
    h1.mul h2
  have h3 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 hv z).const_mul (v : ℝ)
  refine (h12.add h3).congr_deriv ?_
  field_simp [hv_ne]
  ring

private lemma tendsto_neg_var_mul_id_mul_gaussianPDFReal_atTop {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun z ↦ -(v : ℝ) * z * gaussianPDFReal 0 v z) atTop (𝓝 0) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsc : Tendsto (fun z : ℝ ↦ z / √(v : ℝ)) atTop atTop :=
    tendsto_id.atTop_div_const (Real.sqrt_pos.mpr hv_pos)
  have hlim := ((TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
    atTop_le_cocompact).comp hsc).const_mul (-(v : ℝ))
  rw [mul_zero] at hlim
  refine hlim.congr fun z ↦ ?_
  dsimp only [Function.comp_def]
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 v z, sub_zero]
  ring

private lemma tendsto_neg_var_mul_id_mul_gaussianPDFReal_atBot {v : ℝ≥0} (hv : v ≠ 0) :
    Tendsto (fun z ↦ -(v : ℝ) * z * gaussianPDFReal 0 v z) atBot (𝓝 0) := by
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hsc : Tendsto (fun z : ℝ ↦ z / √(v : ℝ)) atBot atBot :=
    tendsto_id.atBot_div_const (Real.sqrt_pos.mpr hv_pos)
  have hlim := ((TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.mono_left
    atBot_le_cocompact).comp hsc).const_mul (-(v : ℝ))
  rw [mul_zero] at hlim
  refine hlim.congr fun z ↦ ?_
  dsimp only [Function.comp_def]
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one 0 v z, sub_zero]
  ring

/-- Lower truncated second moment of `N(0, v)` (`v ≠ 0`) on `Iic a`:
`∫ z in Iic a, z ^ 2 ∂gaussianReal 0 v = -√v * a * φ(a / √v) + v * Φ(a / √v)`. -/
theorem integral_Iic_sq_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (a : ℝ) :
    ∫ z in Iic a, z ^ 2 ∂gaussianReal 0 v =
      -√(v : ℝ) * a * gaussianPDFReal 0 1 (a / √(v : ℝ)) +
        (v : ℝ) * cdf (gaussianReal 0 1) (a / √(v : ℝ)) := by
  have hlim2 : Tendsto (fun z ↦ (v : ℝ) * cdf (gaussianReal 0 v) z) atBot (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_cdf_atBot (μ := gaussianReal 0 v)).const_mul (v : ℝ)
  have hlim : Tendsto (fun z ↦ -(v : ℝ) * z * gaussianPDFReal 0 v z +
      (v : ℝ) * cdf (gaussianReal 0 v) z) atBot (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_neg_var_mul_id_mul_gaussianPDFReal_atBot hv).add hlim2
  have hint := integral_Iic_of_hasDerivAt_of_tendsto' (a := a)
    (fun x _ ↦ hasDerivAt_truncSqAntideriv hv x)
    (integrable_sq_mul_gaussianPDFReal hv).integrableOn hlim
  rw [setIntegral_gaussianReal_eq_volume hv measurableSet_Iic, hint, sub_zero,
    neg_mul, neg_mul, mul_right_comm (v : ℝ) a _, var_mul_gaussianPDFReal hv a,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv a, sub_zero]
  ring

/-- Upper truncated second moment of `N(0, v)` (`v ≠ 0`) on `Ici b`:
`∫ z in Ici b, z ^ 2 ∂gaussianReal 0 v = √v * b * φ(b / √v) + v * (1 - Φ(b / √v))`. -/
theorem integral_Ici_sq_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) (b : ℝ) :
    ∫ z in Ici b, z ^ 2 ∂gaussianReal 0 v =
      √(v : ℝ) * b * gaussianPDFReal 0 1 (b / √(v : ℝ)) +
        (v : ℝ) * (1 - cdf (gaussianReal 0 1) (b / √(v : ℝ))) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
  have hlim2 : Tendsto (fun z ↦ (v : ℝ) * cdf (gaussianReal 0 v) z) atTop (𝓝 (v : ℝ)) := by
    simpa only [mul_one] using (tendsto_cdf_atTop (μ := gaussianReal 0 v)).const_mul (v : ℝ)
  have hlim : Tendsto (fun z ↦ -(v : ℝ) * z * gaussianPDFReal 0 v z +
      (v : ℝ) * cdf (gaussianReal 0 v) z) atTop (𝓝 (v : ℝ)) := by
    simpa only [zero_add] using
      (tendsto_neg_var_mul_id_mul_gaussianPDFReal_atTop hv).add hlim2
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto' (a := b)
    (fun x _ ↦ hasDerivAt_truncSqAntideriv hv x)
    (integrable_sq_mul_gaussianPDFReal hv).integrableOn hlim
  rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm,
    setIntegral_gaussianReal_eq_volume hv measurableSet_Ioi, hint,
    neg_mul, neg_mul, mul_right_comm (v : ℝ) b _, var_mul_gaussianPDFReal hv b,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv b, sub_zero]
  ring

/-! ### 3. Exact finite-`α` CB Stein term (`app:cb_noiseless_ht`) -/

private lemma integral_mul_hardThreshold_coord_1d {σ c t : ℝ} (hσ : σ ≠ 0) (hc : 0 < c)
    (ht : 0 < t) (y : ℝ) :
    ∫ w : ℝ, (if t ≤ |y + c * w| then w * (y + c * w) else 0)
        ∂gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
      |σ| * t * (gaussianPDFReal 0 1 ((t + y) / (c * |σ|)) +
          gaussianPDFReal 0 1 ((t - y) / (c * |σ|))) +
        c * σ ^ 2 * (cdf (gaussianReal 0 1) ((-y - t) / (c * |σ|)) +
          cdf (gaussianReal 0 1) ((y - t) / (c * |σ|))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hσ (congrArg NNReal.toReal h)
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hsqrt_v : √(v : ℝ) = |σ| := Real.sqrt_sq_eq_abs σ
  let a : ℝ := -(t + y) / c
  let b : ℝ := (t - y) / c
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hc
  have hdisj : Disjoint (Iic a) (Ici b) := Set.disjoint_left.mpr fun w hwa hwb ↦ by
    have : b ≤ a := hwb.trans hwa
    linarith
  have hset : {w : ℝ | t ≤ |y + c * w|} = Iic a ∪ Ici b := by
    ext w
    simp only [Set.mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · right; exact (div_le_iff₀ hc).mpr (by linarith [mul_comm w c])
      · left; exact (le_div_iff₀ hc).mpr (by linarith [mul_comm w c])
    · rintro (h | h)
      · right; linarith [(le_div_iff₀ hc).mp h, mul_comm w c]
      · left; linarith [(div_le_iff₀ hc).mp h, mul_comm w c]
  have hid_mem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by simp)
  have hint_w : Integrable (fun w : ℝ ↦ y * w) (gaussianReal 0 v) :=
    (hid_mem.integrable one_le_two).const_mul y
  have hint_w2 : Integrable (fun w : ℝ ↦ c * w ^ 2) (gaussianReal 0 v) :=
    (hid_mem.integrable_sq.congr (.of_forall fun w ↦ by simp)).const_mul c
  have hint_full : Integrable (fun w : ℝ ↦ w * (y + c * w)) (gaussianReal 0 v) :=
    (hint_w.add hint_w2).congr (.of_forall fun w ↦ by dsimp; ring)
  have hint_union : (fun w : ℝ ↦ if t ≤ |y + c * w| then w * (y + c * w) else 0) =
      (Iic a ∪ Ici b).indicator fun w ↦ w * (y + c * w) := by
    ext w
    by_cases hw : t ≤ |y + c * w|
    · have hw' : w ∈ Iic a ∪ Ici b := by rwa [← hset]
      simp [hw, hw']
    · have hw' : w ∉ Iic a ∪ Ici b := by rwa [← hset]
      simp [hw, hw']
  have hsplit_int (s : Set ℝ) (hs : MeasurableSet s) :
      ∫ w in s, w * (y + c * w) ∂gaussianReal 0 v =
        y * (∫ w in s, w ∂gaussianReal 0 v) + c * (∫ w in s, w ^ 2 ∂gaussianReal 0 v) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hint_w.integrableOn
      hint_w2.integrableOn]
    refine setIntegral_congr_fun hs fun w _ ↦ by ring
  rw [hint_union, integral_indicator (measurableSet_Iic.union measurableSet_Ici),
    setIntegral_union hdisj measurableSet_Ici hint_full.integrableOn hint_full.integrableOn,
    hsplit_int (Iic a) measurableSet_Iic, hsplit_int (Ici b) measurableSet_Ici,
    integral_Iic_id_gaussianReal hv a, integral_Ici_id_gaussianReal hv b,
    integral_Iic_sq_gaussianReal hv a, integral_Ici_sq_gaussianReal hv b,
    hsqrt_v, hv_coe]
  have ha_div : a / |σ| = -((t + y) / (c * |σ|)) := by dsimp [a]; ring
  have hb_div : b / |σ| = (t - y) / (c * |σ|) := by dsimp [b]; rw [div_div]
  have hcdf_a : cdf (gaussianReal 0 1) (-((t + y) / (c * |σ|))) =
      cdf (gaussianReal 0 1) ((-y - t) / (c * |σ|)) := by
    congr 2; ring
  have hcdf_b : 1 - cdf (gaussianReal 0 1) ((t - y) / (c * |σ|)) =
      cdf (gaussianReal 0 1) ((y - t) / (c * |σ|)) := by
    rw [← TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    congr 2; ring
  rw [ha_div, hb_div, TauCeti.Probability.gaussianPDFReal_zero_neg, hcdf_a, hcdf_b]
  have hc_ne : c ≠ 0 := hc.ne'
  dsimp [a, b]
  field_simp [hc_ne]
  ring

private lemma measurePreserving_eval_normalMeansLaw {n : ℕ} (θ : Euc n) (σ : ℝ) (i : Fin n) :
    MeasurePreserving (fun y : Euc n ↦ y i) (normalMeansLaw θ σ)
      (gaussianReal (θ i) ⟨σ ^ 2, sq_nonneg σ⟩) := by
  have hS : ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hmp := measurePreserving_eval_multivariateGaussian (μ := θ) hS (i := i)
  have hv : (((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) i i).toNNReal = ⟨σ ^ 2, sq_nonneg σ⟩ := by
    ext; simp [Real.coe_toNNReal _ (sq_nonneg σ)]; rfl
  rwa [← normalMeansLaw_def, hv] at hmp

/-- Exact finite-`α` formula for `cbSteinTerm σ α (hardThreshold t) y` (`σ ≠ 0`, `0 < α`,
`0 < t`; Appendix D `\label{app:cb_noiseless_ht}` with the corrected `2 / √α` factor). -/
theorem cbSteinTerm_hardThreshold_eq {n : ℕ} {σ α t : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) (ht : 0 < t)
    (y : Euc n) :
    cbSteinTerm σ α (hardThreshold t) y =
      ∑ i : Fin n,
        ((2 * |σ| * t / Real.sqrt α) *
            (gaussianPDFReal 0 1 ((t + y i) / (Real.sqrt α * |σ|)) +
              gaussianPDFReal 0 1 ((t - y i) / (Real.sqrt α * |σ|))) +
          2 * σ ^ 2 *
            (cdf (gaussianReal 0 1) ((-y i - t) / (Real.sqrt α * |σ|)) +
              cdf (gaussianReal 0 1) ((y i - t) / (Real.sqrt α * |σ|)))) := by
  have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hz_mem (i : Fin n) : MemLp (fun z : Euc n ↦ z i) 2 (normalMeansLaw 0 σ) := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id)
  have hgt_mem := memLp_hardThreshold_shift σ α t y
  have hg_i_mem (i : Fin n) :
      MemLp (fun z : Euc n ↦ hardThreshold t (y + Real.sqrt α • z) i) 2 (normalMeansLaw 0 σ) := by
    simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hgt_mem
  have hint_i (i : Fin n) :
      Integrable (fun z : Euc n ↦ z i * hardThreshold t (y + Real.sqrt α • z) i)
        (normalMeansLaw 0 σ) :=
    (hz_mem i).integrable_mul (hg_i_mem i)
  have hinner_eq :
      (∫ z : Euc n, ⟪z, hardThreshold t (y + Real.sqrt α • z)⟫ ∂normalMeansLaw 0 σ) =
        ∑ i : Fin n, ∫ z : Euc n, z i * hardThreshold t (y + Real.sqrt α • z) i
          ∂normalMeansLaw 0 σ := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_i i]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hcoord_eq (i : Fin n) :
      ∫ z : Euc n, z i * hardThreshold t (y + Real.sqrt α • z) i ∂normalMeansLaw 0 σ =
        |σ| * t * (gaussianPDFReal 0 1 ((t + y i) / (Real.sqrt α * |σ|)) +
            gaussianPDFReal 0 1 ((t - y i) / (Real.sqrt α * |σ|))) +
          Real.sqrt α * σ ^ 2 *
            (cdf (gaussianReal 0 1) ((-y i - t) / (Real.sqrt α * |σ|)) +
              cdf (gaussianReal 0 1) ((y i - t) / (Real.sqrt α * |σ|))) := by
    let f_i : ℝ → ℝ :=
      fun w ↦ if t ≤ |y i + Real.sqrt α * w| then w * (y i + Real.sqrt α * w) else 0
    have hf_meas : Measurable f_i := by
      have hm : Measurable fun w : ℝ ↦ y i + Real.sqrt α * w :=
        measurable_const.add (measurable_const.mul measurable_id)
      exact Measurable.ite
        (measurableSet_le measurable_const (continuous_abs.measurable.comp hm))
        (measurable_id.mul hm) measurable_const
    have hcomp :
        (fun z : Euc n ↦ z i * hardThreshold t (y + Real.sqrt α • z) i) =
          f_i ∘ fun z : Euc n ↦ z i := by
      ext z
      dsimp only [Function.comp_def, f_i]
      rw [hardThreshold_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hcomp, (measurePreserving_eval_normalMeansLaw (0 : Euc n) σ i).hasLaw.integral_comp
      hf_meas.aestronglyMeasurable, PiLp.zero_apply]
    exact integral_mul_hardThreshold_coord_1d hσ hsqrt_pos ht (y i)
  rw [cbSteinTerm_apply, hinner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcoord_eq i]
  field_simp [hsqrt_pos.ne']

/-- Specialization of `cbSteinTerm_hardThreshold_eq` when `0 < σ`. -/
theorem cbSteinTerm_hardThreshold_eq_of_pos {n : ℕ} {σ α t : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (ht : 0 < t) (y : Euc n) :
    cbSteinTerm σ α (hardThreshold t) y =
      ∑ i : Fin n,
        ((2 * σ * t / Real.sqrt α) *
            (gaussianPDFReal 0 1 ((t + y i) / (Real.sqrt α * σ)) +
              gaussianPDFReal 0 1 ((t - y i) / (Real.sqrt α * σ))) +
          2 * σ ^ 2 *
            (cdf (gaussianReal 0 1) ((-y i - t) / (Real.sqrt α * σ)) +
              cdf (gaussianReal 0 1) ((y i - t) / (Real.sqrt α * σ)))) := by
  simpa only [abs_of_pos hσ] using cbSteinTerm_hardThreshold_eq hσ.ne' hα ht y

/-- Erratum witness for Appendix D (`\label{app:cb_noiseless_ht}`, lines 2173–2183): at `n = 1`,
`σ = 1`, `α = 1/4`, `t = 1`, `y = e₀`, the displayed intermediate expression without `2 / √α`
differs from both `∫ z, ⟪z, hardThreshold 1 (y + √α • z)⟫` and
`cbSteinTerm 1 α (hardThreshold 1) y` (lacking `√α` and `2`, respectively). -/
theorem appendixD_intermediate_step_ne :
    let y : Euc 1 := EuclideanSpace.single 0 1
    let rhs : ℝ :=
      (1 * 1 / Real.sqrt (1 / 4)) *
          (gaussianPDFReal 0 1 ((1 + y 0) / (Real.sqrt (1 / 4) * 1)) +
            gaussianPDFReal 0 1 ((1 - y 0) / (Real.sqrt (1 / 4) * 1))) +
        1 ^ 2 *
          (cdf (gaussianReal 0 1) ((-y 0 - 1) / (Real.sqrt (1 / 4) * 1)) +
            cdf (gaussianReal 0 1) ((y 0 - 1) / (Real.sqrt (1 / 4) * 1)))
    (∫ z, ⟪z, hardThreshold 1 (y + Real.sqrt (1 / 4) • z)⟫ ∂normalMeansLaw 0 1 ≠ rhs) ∧
      cbSteinTerm 1 (1 / 4) (hardThreshold 1) y ≠ rhs := by
  intro y rhs
  have hcb := cbSteinTerm_hardThreshold_eq_of_pos (σ := 1) (α := 1 / 4) (t := 1)
    one_pos (by norm_num) one_pos y
  have hrhs_pos : 0 < rhs := by
    dsimp only [rhs]
    have hp1 : 0 < gaussianPDFReal 0 1 ((1 + y 0) / (Real.sqrt (1 / 4) * 1)) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hp2 : 0 < gaussianPDFReal 0 1 ((1 - y 0) / (Real.sqrt (1 / 4) * 1)) :=
      gaussianPDFReal_pos 0 1 _ one_ne_zero
    have hc1 : 0 < cdf (gaussianReal 0 1) ((-y 0 - 1) / (Real.sqrt (1 / 4) * 1)) :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    have hc2 : 0 < cdf (gaussianReal 0 1) ((y 0 - 1) / (Real.sqrt (1 / 4) * 1)) :=
      TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
    have hsq : 0 < Real.sqrt (1 / 4) := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hcb_eq : cbSteinTerm 1 (1 / 4) (hardThreshold 1) y = 2 * rhs := by
    rw [hcb, Fin.sum_univ_one]
    dsimp only [rhs]
    ring
  have hint_eq :
      ∫ z, ⟪z, hardThreshold 1 (y + Real.sqrt (1 / 4) • z)⟫ ∂normalMeansLaw 0 1 =
        (1 / 2) * rhs := by
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hcb_def := cbSteinTerm_apply (1 : ℝ) (1 / 4 : ℝ) (hardThreshold 1) y
    rw [hcb_eq, show (2 : ℝ) / Real.sqrt (1 / 4) = 4 by rw [hsqrt]; norm_num] at hcb_def
    linarith
  exact ⟨by linarith, by linarith⟩

/-! ### 4. Noiseless limit (`rem:cb_noiseless_ht`, `\eqref{eq:cb_noiseless_ht}`) -/

private lemma tendsto_sqrt_mul_abs_nhdsGT_zero {σ : ℝ} (hσ : σ ≠ 0) :
    Tendsto (fun α : ℝ ↦ Real.sqrt α * |σ|) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((((Continuous.sqrt continuous_id).mul continuous_const).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ hα ↦ mul_pos (Real.sqrt_pos.mpr hα) (abs_pos.mpr hσ))

private lemma tendsto_div_sqrt_mul_abs {c σ : ℝ} (hc : c ≠ 0) (hσ : σ ≠ 0) :
    Tendsto (fun α : ℝ ↦ c / (Real.sqrt α * |σ|)) (𝓝[>] 0) (cocompact ℝ) := by
  have hinv : Tendsto (fun α : ℝ ↦ (Real.sqrt α * |σ|)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_mul_abs_nhdsGT_zero hσ)
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hbot : Tendsto (fun α : ℝ ↦ c / (Real.sqrt α * |σ|)) (𝓝[>] 0) atBot := by
      simpa only [div_eq_mul_inv] using hinv.const_mul_atTop_of_neg hc_neg
    exact hbot.mono_right atBot_le_cocompact
  · have htop : Tendsto (fun α : ℝ ↦ c / (Real.sqrt α * |σ|)) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hc_pos
    exact htop.mono_right atTop_le_cocompact

private lemma tendsto_scaled_gaussianPDFReal_zero {c σ t : ℝ} (hc : c ≠ 0) (hσ : σ ≠ 0) :
    Tendsto (fun α : ℝ ↦ (2 * |σ| * t / Real.sqrt α) *
        gaussianPDFReal 0 1 (c / (Real.sqrt α * |σ|))) (𝓝[>] 0) (𝓝 0) := by
  have hlim := (TauCeti.Probability.tendsto_mul_gaussianPDFReal_zero_one_cocompact.comp
    (tendsto_div_sqrt_mul_abs hc hσ)).const_mul (2 * σ ^ 2 * t / c)
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  dsimp only [Function.comp_def]
  have hs : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  field_simp [hc, hs, abs_ne_zero.mpr hσ]
  rw [sq_abs]
  ring

private lemma tendsto_cdf_div_sqrt_mul_abs {c σ : ℝ} (hc : c ≠ 0) (hσ : σ ≠ 0) :
    Tendsto (fun α : ℝ ↦ cdf (gaussianReal 0 1) (c / (Real.sqrt α * |σ|))) (𝓝[>] 0)
      (𝓝 (if 0 < c then (1 : ℝ) else 0)) := by
  have hinv : Tendsto (fun α : ℝ ↦ (Real.sqrt α * |σ|)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_mul_abs_nhdsGT_zero hσ)
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hc_neg.le))]
    have hbot : Tendsto (fun α : ℝ ↦ c / (Real.sqrt α * |σ|)) (𝓝[>] 0) atBot := by
      simpa only [div_eq_mul_inv] using hinv.const_mul_atTop_of_neg hc_neg
    exact (tendsto_cdf_atBot (μ := gaussianReal 0 1)).comp hbot
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc_pos h)]
    have htop : Tendsto (fun α : ℝ ↦ c / (Real.sqrt α * |σ|)) (𝓝[>] 0) atTop := by
      simpa only [div_eq_mul_inv] using hinv.const_mul_atTop hc_pos
    exact (tendsto_cdf_atTop (μ := gaussianReal 0 1)).comp htop

/-- Pointwise noiseless limit of `cbSteinTerm σ α (hardThreshold t) y` as `α → 0⁺`
(`\eqref{eq:cb_noiseless_ht}`): for `0 < t` and `y` avoiding the jump hyperplanes `y i = ±t`,
`cbSteinTerm σ α (hardThreshold t) y → 2 * σ ^ 2 * ∑ i, 1{|y_i| ≥ t}`. -/
theorem tendsto_cbSteinTerm_hardThreshold {n : ℕ} (σ : ℝ) {t : ℝ} (ht : 0 < t) (y : Euc n)
    (hy : ∀ i : Fin n, y i ≠ t ∧ y i ≠ -t) :
    Tendsto (fun α : ℝ ↦ cbSteinTerm σ α (hardThreshold t) y) (𝓝[>] 0)
      (𝓝 (2 * σ ^ 2 * ∑ i : Fin n, if t ≤ |y i| then (1 : ℝ) else 0)) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp only [cbSteinTerm_apply, normalMeansLaw_eq_dirac_zero, integral_dirac, inner_zero_left,
      mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      tendsto_const_nhds]
  have hterm (i : Fin n) :
      Tendsto (fun α : ℝ ↦
        (2 * |σ| * t / Real.sqrt α) *
            (gaussianPDFReal 0 1 ((t + y i) / (Real.sqrt α * |σ|)) +
              gaussianPDFReal 0 1 ((t - y i) / (Real.sqrt α * |σ|))) +
          2 * σ ^ 2 *
            (cdf (gaussianReal 0 1) ((-y i - t) / (Real.sqrt α * |σ|)) +
              cdf (gaussianReal 0 1) ((y i - t) / (Real.sqrt α * |σ|))))
        (𝓝[>] 0) (𝓝 (2 * σ ^ 2 * if t ≤ |y i| then (1 : ℝ) else 0)) := by
    have hty1 : t + y i ≠ 0 := fun h ↦ (hy i).2 (by linarith)
    have hty2 : t - y i ≠ 0 := fun h ↦ (hy i).1 (by linarith)
    have hty3 : -y i - t ≠ 0 := fun h ↦ (hy i).2 (by linarith)
    have hty4 : y i - t ≠ 0 := fun h ↦ (hy i).1 (by linarith)
    have hp1 := tendsto_scaled_gaussianPDFReal_zero (c := t + y i) (t := t) hty1 hσ
    have hp2 := tendsto_scaled_gaussianPDFReal_zero (c := t - y i) (t := t) hty2 hσ
    have hp : Tendsto (fun α : ℝ ↦ (2 * |σ| * t / Real.sqrt α) *
        (gaussianPDFReal 0 1 ((t + y i) / (Real.sqrt α * |σ|)) +
          gaussianPDFReal 0 1 ((t - y i) / (Real.sqrt α * |σ|)))) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_add, add_zero] using hp1.add hp2
    have hc1 := tendsto_cdf_div_sqrt_mul_abs hty3 hσ
    have hc2 := tendsto_cdf_div_sqrt_mul_abs hty4 hσ
    have hsum_ind :
        (if 0 < -y i - t then (1 : ℝ) else 0) + (if 0 < y i - t then (1 : ℝ) else 0) =
          if t ≤ |y i| then (1 : ℝ) else 0 := by
      by_cases h1 : y i < -t
      · have h3 : t ≤ |y i| := le_abs.mpr (Or.inr (by linarith))
        simp [h3, show 0 < -y i - t by linarith, show ¬ 0 < y i - t by linarith]
      · by_cases h2 : t < y i
        · have h3 : t ≤ |y i| := le_abs.mpr (Or.inl h2.le)
          simp [h3, show ¬ 0 < -y i - t by linarith, show 0 < y i - t by linarith]
        · have hlt : |y i| < t := abs_lt.mpr ⟨lt_of_le_of_ne (not_lt.mp h1) (hy i).2.symm,
            lt_of_le_of_ne (not_lt.mp h2) (hy i).1⟩
          simp [not_le.mpr hlt, show ¬ 0 < -y i - t by linarith, show ¬ 0 < y i - t by linarith]
    have hc : Tendsto (fun α : ℝ ↦ 2 * σ ^ 2 *
        (cdf (gaussianReal 0 1) ((-y i - t) / (Real.sqrt α * |σ|)) +
          cdf (gaussianReal 0 1) ((y i - t) / (Real.sqrt α * |σ|))))
        (𝓝[>] 0) (𝓝 (2 * σ ^ 2 * if t ≤ |y i| then (1 : ℝ) else 0)) := by
      rw [← hsum_ind]
      exact (hc1.add hc2).const_mul _
    simpa only [zero_add] using hp.add hc
  have hsum := tendsto_finsetSum Finset.univ fun i _ ↦ hterm i
  rw [← Finset.mul_sum] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  exact (cbSteinTerm_hardThreshold_eq hσ hα ht y).symm

private lemma ae_avoid_pm_normalMeansLaw {n : ℕ} (θ : Euc n) {σ : ℝ} (hσ : σ ≠ 0) (t : ℝ) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ, ∀ i : Fin n, y i ≠ t ∧ y i ≠ -t := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hσ (congrArg NNReal.toReal h)
  have hcoord (i : Fin n) (c : ℝ) :
      normalMeansLaw θ σ {y : Euc n | y i = c} = 0 := by
    have hmp := measurePreserving_eval_normalMeansLaw θ σ i
    have : NullSingletonClass (gaussianReal (θ i) v) := nullSingletonClass_gaussianReal hv
    change (normalMeansLaw θ σ) ((fun y : Euc n ↦ y i) ⁻¹' {c}) = 0
    rw [hmp.measure_preimage (MeasurableSet.singleton c).nullMeasurableSet, measure_singleton]
  have hunion : (normalMeansLaw θ σ) {y : Euc n | ¬ ∀ i : Fin n, y i ≠ t ∧ y i ≠ -t} = 0 := by
    have hsub : {y : Euc n | ¬ ∀ i : Fin n, y i ≠ t ∧ y i ≠ -t} ⊆
        ⋃ i : Fin n, ({y : Euc n | y i = t} ∪ {y : Euc n | y i = -t}) := by
      intro y hy
      simp only [Set.mem_ofPred_eq, not_forall, not_and, not_not, mem_iUnion, mem_union] at hy ⊢
      rcases hy with ⟨i, hi⟩
      by_cases ht_eq : y i = t
      · exact ⟨i, Or.inl ht_eq⟩
      · exact ⟨i, Or.inr (hi ht_eq)⟩
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    refine (measure_iUnion_le _).trans ?_
    simp [hcoord]
  exact ae_iff.mpr hunion

/-- Almost-sure noiseless limit of `cbSteinTerm σ α (hardThreshold t) y` under
`normalMeansLaw θ σ` (Remark `\ref{rem:cb_noiseless_ht}`). -/
theorem ae_tendsto_cbSteinTerm_hardThreshold {n : ℕ} (θ : Euc n) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ cbSteinTerm σ α (hardThreshold t) y) (𝓝[>] 0)
        (𝓝 (2 * σ ^ 2 * ∑ i : Fin n, if t ≤ |y i| then (1 : ℝ) else 0)) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · refine .of_forall fun y ↦ ?_
    simp [cbSteinTerm_apply, normalMeansLaw_eq_dirac_zero]
  filter_upwards [ae_avoid_pm_normalMeansLaw θ hσ t] with y hy
  exact tendsto_cbSteinTerm_hardThreshold σ ht y hy

/-- Lebesgue-a.e. noiseless limit of `cbSteinTerm σ α (hardThreshold t) y`
(`\eqref{eq:cb_noiseless_ht}`). -/
theorem ae_volume_tendsto_cbSteinTerm_hardThreshold {n : ℕ} (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y : Euc n ∂volume,
      Tendsto (fun α : ℝ ↦ cbSteinTerm σ α (hardThreshold t) y) (𝓝[>] 0)
        (𝓝 (2 * σ ^ 2 * ∑ i : Fin n, if t ≤ |y i| then (1 : ℝ) else 0)) := by
  have hac : (volume : Measure (Euc n)) ≪ normalMeansLaw 0 1 :=
    volume_absolutelyContinuous_normalMeansLaw 0 one_ne_zero
  filter_upwards [hac.ae_le (ae_avoid_pm_normalMeansLaw (0 : Euc n) one_ne_zero t)] with y hy
  exact tendsto_cbSteinTerm_hardThreshold σ ht y hy

/-- Almost-sure noiseless limit of `cbInfEstimator σ α (hardThreshold t) y` under
`normalMeansLaw θ σ` to `sureEstimator` evaluated at the a.e. divergence `∑ i, 1{|y_i| ≥ t}`. -/
theorem ae_tendsto_cbInfEstimator_hardThreshold {n : ℕ} (θ : Euc n) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ cbInfEstimator σ α (hardThreshold t) y) (𝓝[>] 0)
        (𝓝 (sureEstimator σ (hardThreshold t)
          (fun u ↦ ∑ i : Fin n, if t ≤ |u i| then (1 : ℝ) else 0) y)) := by
  have hmem : MemLp (hardThreshold t) 2 (normalMeansLaw θ σ) :=
    memLp_hardThreshold (normalMeansLaw θ σ) t (by simp)
  filter_upwards [ae_tendsto_cbTrainTerm_of_memLp_two θ σ hmem,
    ae_tendsto_cbSteinTerm_hardThreshold θ σ ht] with y htrain hstein
  have hlim := (htrain.add hstein).sub_const ((n : ℝ) * σ ^ 2)
  rw [← sureEstimator_apply σ (hardThreshold t)
    (fun u ↦ ∑ i : Fin n, if t ≤ |u i| then (1 : ℝ) else 0) y] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  exact (cbInfEstimator_eq_expanded σ hα (measurable_hardThreshold t)
    (memLp_hardThreshold_shift σ α t y)).symm

/-- Pointwise noiseless limit of `byInfEstimator σ α (hardThreshold t) y` as `α → 0⁺` for `y`
avoiding `y i = ±t`. -/
theorem tendsto_byInfEstimator_hardThreshold {n : ℕ} (σ : ℝ) {t : ℝ} (ht : 0 < t) (y : Euc n)
    (hy : ∀ i : Fin n, y i ≠ t ∧ y i ≠ -t) :
    Tendsto (fun α : ℝ ↦ byInfEstimator σ α (hardThreshold t) y) (𝓝[>] 0)
      (𝓝 (sureEstimator σ (hardThreshold t)
        (fun u ↦ ∑ i : Fin n, if t ≤ |u i| then (1 : ℝ) else 0) y)) := by
  simpa only [byInfEstimator_apply, sureEstimator_apply] using
    ((tendsto_const_nhds (x := ‖y - hardThreshold t y‖ ^ 2)).add
      (tendsto_cbSteinTerm_hardThreshold σ ht y hy)).sub_const ((n : ℝ) * σ ^ 2)

/-- Almost-sure noiseless limit of `byInfEstimator σ α (hardThreshold t) y` under
`normalMeansLaw θ σ`. -/
theorem ae_tendsto_byInfEstimator_hardThreshold {n : ℕ} (θ : Euc n) (σ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ y : Euc n ∂normalMeansLaw θ σ,
      Tendsto (fun α : ℝ ↦ byInfEstimator σ α (hardThreshold t) y) (𝓝[>] 0)
        (𝓝 (sureEstimator σ (hardThreshold t)
          (fun u ↦ ∑ i : Fin n, if t ≤ |u i| then (1 : ℝ) else 0) y)) := by
  filter_upwards [ae_tendsto_cbSteinTerm_hardThreshold θ σ ht] with y hstein
  simpa only [byInfEstimator_apply, sureEstimator_apply] using
    ((tendsto_const_nhds (x := ‖y - hardThreshold t y‖ ^ 2)).add hstein).sub_const
      ((n : ℝ) * σ ^ 2)

/-! ### 5. Failure of weak differentiability and exact SURE bias (`rem:cb_noiseless_ht`) -/

/-- For `n > 0` and `t > 0`, `hardThreshold t` is not diagonally weakly differentiable. -/
theorem not_hasDiagWeakPartials_hardThreshold {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t)
    (dgDiag : Fin n → Euc n → ℝ) : ¬ HasDiagWeakPartials (hardThreshold t) dgDiag := by
  intro hweak
  let i : Fin n := ⟨0, hn⟩
  let e : Euc n := EuclideanSpace.single i 1
  obtain ⟨y, v, hv_ae, hv_ac, _⟩ :=
    ((hasDiagWeakPartials_iff_ae_slice.mp hweak) i).2.2.exists
  have hy_coord : (y : Euc n) i = 0 := by
    have hmem : ⟪e, (y : Euc n)⟫ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_right).mp y.2
    simpa [e, PiLp.inner_apply] using hmem
  have hv_cont : Continuous v := by
    rw [continuous_iff_continuousAt]
    intro x
    have hc : ContinuousOn v (Icc (x - 1) (x + 1)) := by
      simpa only [uIcc_of_le (by linarith : x - 1 ≤ x + 1)] using
        (hv_ac (x - 1) (x + 1) (by linarith)).continuousOn
    exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hslice_eq (u : ℝ) :
      hardThreshold t ((y : Euc n) + u • e) i = if t ≤ |u| then u else 0 := by
    have hcoord : ((y : Euc n) + u • e) i = u := by
      simp [e, PiLp.add_apply, PiLp.smul_apply, hy_coord]
    rw [hardThreshold_apply, hcoord]
  have hleft_zero : ∀ u ∈ Ioo 0 t, v u = 0 := by
    let U₁ : Set ℝ := Ioo 0 t ∩ {u | v u ≠ 0}
    have hU₁_open : IsOpen U₁ :=
      isOpen_Ioo.inter (isOpen_ne_fun hv_cont continuous_const)
    have hU₁_zero : volume U₁ = 0 := by
      have hae : ∀ᵐ u ∂volume, u ∉ U₁ := by
        filter_upwards [hv_ae] with u hu hmem
        have h0 : hardThreshold t ((y : Euc n) + u • e) i = 0 := by
          rw [hslice_eq u, ite_eq_right_iff.mpr]
          intro hle
          exact absurd hle (not_le.mpr (abs_lt.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩))
        exact hmem.2 (hu.symm.trans h0)
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae
    have hU₁_empty := hU₁_open.eq_empty_of_measure_zero hU₁_zero
    intro u hu
    by_contra hne
    exact absurd (hU₁_empty ▸ ⟨hu, hne⟩ : u ∈ (∅ : Set ℝ)) (notMem_empty u)
  have hright_id : ∀ u ∈ Ioo t (2 * t), v u = u := by
    let U₂ : Set ℝ := Ioo t (2 * t) ∩ {u | v u ≠ u}
    have hU₂_open : IsOpen U₂ :=
      isOpen_Ioo.inter (isOpen_ne_fun hv_cont continuous_id)
    have hU₂_zero : volume U₂ = 0 := by
      have hae : ∀ᵐ u ∂volume, u ∉ U₂ := by
        filter_upwards [hv_ae] with u hu hmem
        have hu_eq : hardThreshold t ((y : Euc n) + u • e) i = u := by
          rw [hslice_eq u, ite_eq_left_iff.mpr]
          intro hnot
          exact absurd (le_trans hmem.1.1.le (le_abs_self u)) hnot
        exact hmem.2 (hu.symm.trans hu_eq)
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hae
    have hU₂_empty := hU₂_open.eq_empty_of_measure_zero hU₂_zero
    intro u hu
    by_contra hne
    exact absurd (hU₂_empty ▸ ⟨hu, hne⟩ : u ∈ (∅ : Set ℝ)) (notMem_empty u)
  have hlim_left : Tendsto v (𝓝[<] t) (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℝ))).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht) fun u hu ↦ (hleft_zero u hu).symm)
  have hlim_right : Tendsto v (𝓝[>] t) (𝓝 t) :=
    (continuous_id.continuousWithinAt.tendsto).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by linarith : t < 2 * t)) fun u hu ↦
        (hright_id u hu).symm)
  have hv0 : v t = 0 :=
    tendsto_nhds_unique (hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim_left
  have hvt : v t = t :=
    tendsto_nhds_unique (hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim_right
  linarith

/-- Exact bias of the limiting SURE functional for hard thresholding: when `σ ≠ 0` and `0 < t`,
`R(g_t) - E[SURE(g_t)(Y)] = 2|σ|t ∑ᵢ (φ((t + θᵢ)/|σ|) + φ((t - θᵢ)/|σ|))`. -/
theorem risk_hardThreshold_sub_integral_sureEstimator {n : ℕ} (θ : Euc n) {σ t : ℝ} (hσ : σ ≠ 0)
    (ht : 0 < t) :
    risk θ σ (hardThreshold t) -
        ∫ y, sureEstimator σ (hardThreshold t)
          (fun u ↦ ∑ i : Fin n, if t ≤ |u i| then (1 : ℝ) else 0) y ∂normalMeansLaw θ σ =
      2 * |σ| * t * ∑ i : Fin n,
        (gaussianPDFReal 0 1 ((t + θ i) / |σ|) + gaussianPDFReal 0 1 ((t - θ i) / |σ|)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hσ (congrArg NNReal.toReal h)
  have hg2 : MemLp (hardThreshold t) 2 (normalMeansLaw θ σ) :=
    memLp_hardThreshold (normalMeansLaw θ σ) t (by simp)
  have htrain_int : Integrable (fun y : Euc n ↦ ‖y - hardThreshold t y‖ ^ 2)
      (normalMeansLaw θ σ) :=
    ((IsGaussian.memLp_two_id (μ := normalMeansLaw θ σ)).sub hg2).norm.integrable_sq
  have hdiv_i_int (i : Fin n) :
      Integrable (fun y : Euc n ↦ if t ≤ |y i| then (1 : ℝ) else 0) (normalMeansLaw θ σ) := by
    have hm : Measurable fun y : Euc n ↦ y i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable
    have hmi : Measurable fun y : Euc n ↦ if t ≤ |y i| then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_le measurable_const (continuous_abs.measurable.comp hm))
        measurable_const measurable_const
    exact (integrable_const (1 : ℝ)).mono' hmi.aestronglyMeasurable
      (.of_forall fun y ↦ by split_ifs <;> norm_num)
  have hdiv_int : Integrable (fun y : Euc n ↦ 2 * σ ^ 2 * ∑ i : Fin n,
      if t ≤ |y i| then (1 : ℝ) else 0) (normalMeansLaw θ σ) :=
    (integrable_finsetSum _ fun i _ ↦ hdiv_i_int i).const_mul (2 * σ ^ 2)
  have hsure_eq :
      ∫ y, sureEstimator σ (hardThreshold t)
          (fun u ↦ ∑ i : Fin n, if t ≤ |u i| then (1 : ℝ) else 0) y ∂normalMeansLaw θ σ =
        (∫ y, ‖y - hardThreshold t y‖ ^ 2 ∂normalMeansLaw θ σ) +
          2 * σ ^ 2 * ∑ i : Fin n, ∫ y, (if t ≤ |y i| then (1 : ℝ) else 0) ∂normalMeansLaw θ σ -
          (n : ℝ) * σ ^ 2 := by
    simp_rw [sureEstimator_apply]
    rw [integral_sub (f := fun y ↦ ‖y - hardThreshold t y‖ ^ 2 + 2 * σ ^ 2 *
        ∑ i : Fin n, if t ≤ |y i| then (1 : ℝ) else 0) (htrain_int.add hdiv_int)
        (integrable_const _),
      integral_add htrain_int hdiv_int, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hdiv_i_int i, integral_const, probReal_univ, one_smul]
  have hcoord_diff (i : Fin n) :
      cov[fun y : Euc n ↦ y i, fun y ↦ hardThreshold t y i; normalMeansLaw θ σ] -
          σ ^ 2 * ∫ y, (if t ≤ |y i| then (1 : ℝ) else 0) ∂normalMeansLaw θ σ =
        |σ| * t * (gaussianPDFReal 0 1 ((t + θ i) / |σ|) +
          gaussianPDFReal 0 1 ((t - θ i) / |σ|)) := by
    have hmp := measurePreserving_eval_normalMeansLaw θ σ i
    have hlaw_add : (gaussianReal 0 v).map (fun z : ℝ ↦ θ i + z) = gaussianReal (θ i) v := by
      rw [gaussianReal_map_const_add, zero_add]
    have hyi : MemLp (fun y : Euc n ↦ y i) 2 (normalMeansLaw θ σ) := by
      simpa [Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id)
    have hgi : MemLp (fun y : Euc n ↦ hardThreshold t y i) 2 (normalMeansLaw θ σ) := by
      simpa [Function.comp_def] using (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hg2
    have hmean : ∫ y : Euc n, (y i - θ i) ∂normalMeansLaw θ σ = 0 := by
      rw [integral_sub (hyi.integrable one_le_two) (integrable_const _), normalMeansLaw_def,
        TauCeti.Probability.integral_eval_multivariateGaussian, integral_const, probReal_univ,
        one_smul, sub_self]
    have hcov_int :
        cov[fun y : Euc n ↦ y i, fun y ↦ hardThreshold t y i; normalMeansLaw θ σ] =
          ∫ y : Euc n, (y i - θ i) * hardThreshold t y i ∂normalMeansLaw θ σ := by
      rw [← covariance_add_const_left (hyi.integrable one_le_two) (-θ i)]
      have hsub_mem : MemLp (fun y : Euc n ↦ y i - θ i) 2 (normalMeansLaw θ σ) :=
        hyi.sub (memLp_const _)
      exact (covariance_eq_sub hsub_mem hgi).trans (by rw [hmean, zero_mul, sub_zero]; rfl)
    have hcov_1d :
        ∫ y : Euc n, (y i - θ i) * hardThreshold t y i ∂normalMeansLaw θ σ =
          ∫ z : ℝ, (if t ≤ |θ i + 1 * z| then z * (θ i + 1 * z) else 0) ∂gaussianReal 0 v := by
      let f₁ : ℝ → ℝ := fun w ↦ (w - θ i) * (if t ≤ |w| then w else 0)
      have hf₁_meas : Measurable f₁ :=
        (measurable_id.sub measurable_const).mul
          (Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
            measurable_id measurable_const)
      have hcomp1 :
          (fun y : Euc n ↦ (y i - θ i) * hardThreshold t y i) = f₁ ∘ fun y : Euc n ↦ y i := by
        ext y; simp [f₁, hardThreshold_apply]
      rw [hcomp1, hmp.hasLaw.integral_comp hf₁_meas.aestronglyMeasurable, ← hlaw_add,
        integral_map (by fun_prop) hf₁_meas.aestronglyMeasurable]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only [Function.comp_def, f₁]
      rw [one_mul, add_sub_cancel_left]
      split_ifs <;> ring
    have hcov_eval :=
      hcov_int.trans (hcov_1d.trans (integral_mul_hardThreshold_coord_1d hσ one_pos ht (θ i)))
    have hind_eval :
        ∫ y : Euc n, (if t ≤ |y i| then (1 : ℝ) else 0) ∂normalMeansLaw θ σ =
          cdf (gaussianReal 0 1) ((-θ i - t) / |σ|) +
            cdf (gaussianReal 0 1) ((θ i - t) / |σ|) := by
      let g₁ : ℝ → ℝ := fun w ↦ if t ≤ |w| then 1 else 0
      have hg₁_meas : Measurable g₁ :=
        Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
          measurable_const measurable_const
      have hcomp2 :
          (fun y : Euc n ↦ if t ≤ |y i| then (1 : ℝ) else 0) = g₁ ∘ fun y : Euc n ↦ y i := rfl
      let a : ℝ := -(t + θ i)
      let b : ℝ := t - θ i
      have hdisj : Disjoint (Iic a) (Ici b) := Set.disjoint_left.mpr fun z hza hzb ↦ by
        have : b ≤ a := hzb.trans hza
        linarith
      have hset : {z : ℝ | t ≤ |θ i + z|} = Iic a ∪ Ici b := by
        ext z
        simp only [Set.mem_ofPred_eq, mem_union, mem_Iic, mem_Ici, le_abs]
        constructor
        · rintro (h | h)
          · right; dsimp [b]; linarith
          · left; dsimp [a]; linarith
        · rintro (h | h)
          · right; dsimp [a] at h; linarith
          · left; dsimp [b] at h; linarith
      have hind_eq : (fun z : ℝ ↦ g₁ (θ i + z)) = (Iic a ∪ Ici b).indicator fun _ ↦ (1 : ℝ) := by
        ext z
        dsimp only [g₁]
        by_cases hz : t ≤ |θ i + z|
        · have hz' : z ∈ Iic a ∪ Ici b := by rwa [← hset]
          simp [hz, hz']
        · have hz' : z ∉ Iic a ∪ Ici b := by rwa [← hset]
          simp [hz, hz']
      have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv
      rw [hcomp2, hmp.hasLaw.integral_comp hg₁_meas.aestronglyMeasurable, ← hlaw_add,
        integral_map (by fun_prop) hg₁_meas.aestronglyMeasurable]
      change ∫ z : ℝ, g₁ (θ i + z) ∂gaussianReal 0 v = _
      rw [hind_eq, integral_indicator (measurableSet_Iic.union measurableSet_Ici),
        setIntegral_union hdisj measurableSet_Ici (integrableOn_const (hs := measure_ne_top _ _))
          (integrableOn_const (hs := measure_ne_top _ _)),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
        ← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv a,
        measureReal_congr Ioi_ae_eq_Ici.symm,
        TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv b]
      have hv_sqrt : √(v : ℝ) = |σ| := Real.sqrt_sq_eq_abs σ
      have hc1 : (a - 0) / √(v : ℝ) = (-θ i - t) / |σ| := by dsimp [a]; rw [hv_sqrt]; ring
      have hc2 : (0 - b) / √(v : ℝ) = (θ i - t) / |σ| := by dsimp [b]; rw [hv_sqrt]; ring
      rw [hc1, hc2]
    rw [hcov_eval, hind_eval, one_mul]
    ring
  have hdiff_alg (A B C D : ℝ) : (A + B - D) - (A + C - D) = B - C := by ring
  rw [efron_covariance_decomposition θ σ hg2, hsure_eq, hdiff_alg,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp_rw [mul_assoc 2 (σ ^ 2), ← mul_sub, hcoord_diff, ← Finset.mul_sum]
  ring

/-- Whenever `0 < n`, `σ ≠ 0`, and `0 < t`, the limiting SURE functional for hard thresholding is
strictly biased for the true risk `risk θ σ (hardThreshold t)`. -/
theorem integral_sureEstimator_hardThreshold_ne_risk {n : ℕ} (hn : 0 < n) (θ : Euc n) {σ t : ℝ}
    (hσ : σ ≠ 0) (ht : 0 < t) :
    ∫ y, sureEstimator σ (hardThreshold t)
      (fun u ↦ ∑ i : Fin n, if t ≤ |u i| then (1 : ℝ) else 0) y ∂normalMeansLaw θ σ ≠
      risk θ σ (hardThreshold t) := by
  have hsub := risk_hardThreshold_sub_integral_sureEstimator θ hσ ht
  have hsum_pos :
      0 < ∑ i : Fin n,
        (gaussianPDFReal 0 1 ((t + θ i) / |σ|) + gaussianPDFReal 0 1 ((t - θ i) / |σ|)) :=
    Finset.sum_pos (fun i _ ↦ add_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero)
      (gaussianPDFReal_pos 0 1 _ one_ne_zero)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos :
      0 < 2 * |σ| * t * ∑ i : Fin n,
        (gaussianPDFReal 0 1 ((t + θ i) / |σ|) + gaussianPDFReal 0 1 ((t - θ i) / |σ|)) :=
    mul_pos (mul_pos (mul_pos two_pos (abs_pos.mpr hσ)) ht) hsum_pos
  linarith

/-! ### 6. Failure of the dominating condition `\eqref{eq:h_dominate}` (`rem:cb_ivar_ht`) -/

/-- For `0 < n`, `σ ≠ 0`, and `0 < t`, the dominating condition `\eqref{eq:h_dominate}` fails for
`hardThreshold t`: no `normalMeansLaw θ σ`-integrable `H` can dominate
`(cbSteinTerm σ α (hardThreshold t) y) ^ 2` a.e. uniformly for `α ∈ (0, β]`. -/
theorem not_exists_dominating_cbSteinTerm_hardThreshold {n : ℕ} (hn : 0 < n) (θ : Euc n) {σ t : ℝ}
    (hσ : σ ≠ 0) (ht : 0 < t) :
    ¬ ∃ (H : Euc n → ℝ) (β : ℝ), Integrable H (normalMeansLaw θ σ) ∧ 0 < β ∧
      ∀ α ∈ Set.Ioc 0 β, ∀ᵐ y ∂normalMeansLaw θ σ,
        (cbSteinTerm σ α (hardThreshold t) y) ^ 2 ≤ H y := by
  rintro ⟨H, β, hH, hβ, hdom⟩
  let i₀ : Fin n := ⟨0, hn⟩
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    exact pow_ne_zero 2 hσ (congrArg NNReal.toReal h)
  let c₁ : ℝ := 2 * |σ| * t * gaussianPDFReal 0 1 1
  have hc₁ : 0 < c₁ := mul_pos
    (mul_pos (mul_pos two_pos (abs_pos.mpr hσ)) ht) (gaussianPDFReal_pos 0 1 1 one_ne_zero)
  let c₀ : ℝ := gaussianPDFReal (θ i₀) v (θ i₀ + (|t - θ i₀| + |σ|))
  have hc₀ : 0 < c₀ := gaussianPDFReal_pos (θ i₀) v _ hv
  let c₂ : ℝ := 2 * |σ| * c₀
  have hc₂ : 0 < c₂ := mul_pos (mul_pos two_pos (abs_pos.mpr hσ)) hc₀
  let S : ℝ → Set (Euc n) := fun α ↦ {y : Euc n | |y i₀ - t| ≤ Real.sqrt α * |σ|}
  have hS_meas (α : ℝ) : MeasurableSet (S α) :=
    (measurableSet_Iic.preimage (continuous_abs.measurable.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.measurable).sub measurable_const)))
  have hstein_lb {α : ℝ} (hα : 0 < α) {y : Euc n} (hy : y ∈ S α) :
      c₁ / Real.sqrt α ≤ cbSteinTerm σ α (hardThreshold t) y := by
    rw [cbSteinTerm_hardThreshold_eq hσ hα ht y]
    have hterm_nn (i : Fin n) :
        0 ≤ (2 * |σ| * t / Real.sqrt α) *
              (gaussianPDFReal 0 1 ((t + y i) / (Real.sqrt α * |σ|)) +
                gaussianPDFReal 0 1 ((t - y i) / (Real.sqrt α * |σ|))) +
            2 * σ ^ 2 *
              (cdf (gaussianReal 0 1) ((-y i - t) / (Real.sqrt α * |σ|)) +
                cdf (gaussianReal 0 1) ((y i - t) / (Real.sqrt α * |σ|))) :=
      add_nonneg
        (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg σ)) ht.le)
          (Real.sqrt_nonneg α))
          (add_nonneg (gaussianPDFReal_nonneg 0 1 _) (gaussianPDFReal_nonneg 0 1 _)))
        (mul_nonneg (mul_nonneg zero_le_two (sq_nonneg σ))
          (add_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _)))
    have hsingle :
        (2 * |σ| * t / Real.sqrt α) * gaussianPDFReal 0 1 ((t - y i₀) / (Real.sqrt α * |σ|)) ≤
          ∑ i : Fin n,
            ((2 * |σ| * t / Real.sqrt α) *
                (gaussianPDFReal 0 1 ((t + y i) / (Real.sqrt α * |σ|)) +
                  gaussianPDFReal 0 1 ((t - y i) / (Real.sqrt α * |σ|))) +
              2 * σ ^ 2 *
                (cdf (gaussianReal 0 1) ((-y i - t) / (Real.sqrt α * |σ|)) +
                  cdf (gaussianReal 0 1) ((y i - t) / (Real.sqrt α * |σ|)))) := by
      refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ hterm_nn i) (Finset.mem_univ i₀))
      have h1 : 0 ≤ (2 * |σ| * t / Real.sqrt α) *
          gaussianPDFReal 0 1 ((t + y i₀) / (Real.sqrt α * |σ|)) :=
        mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg σ)) ht.le)
          (Real.sqrt_nonneg α)) (gaussianPDFReal_nonneg 0 1 _)
      have h2 : 0 ≤ 2 * σ ^ 2 *
          (cdf (gaussianReal 0 1) ((-y i₀ - t) / (Real.sqrt α * |σ|)) +
            cdf (gaussianReal 0 1) ((y i₀ - t) / (Real.sqrt α * |σ|))) :=
        mul_nonneg (mul_nonneg zero_le_two (sq_nonneg σ))
          (add_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _))
      rw [mul_add]
      linarith
    have hden_pos : 0 < Real.sqrt α * |σ| := mul_pos (Real.sqrt_pos.mpr hα) (abs_pos.mpr hσ)
    have harg_le : |(t - y i₀) / (Real.sqrt α * |σ|)| ≤ 1 := by
      rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos, abs_sub_comm]
      exact hy
    have hpdf_lb :
        gaussianPDFReal 0 1 1 ≤ gaussianPDFReal 0 1 ((t - y i₀) / (Real.sqrt α * |σ|)) := by
      have hanti := TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1
      have hle := hanti (show (0 : ℝ) ≤ |(t - y i₀) / (Real.sqrt α * |σ|)| from abs_nonneg _)
        zero_le_one harg_le
      rcases le_or_gt 0 ((t - y i₀) / (Real.sqrt α * |σ|)) with hnn | hneg
      · rwa [abs_of_nonneg hnn] at hle
      · rwa [abs_of_neg hneg, TauCeti.Probability.gaussianPDFReal_zero_neg] at hle
    have hmul := mul_le_mul_of_nonneg_left hpdf_lb (div_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (abs_nonneg σ)) ht.le) (Real.sqrt_nonneg α))
    rw [show (2 * |σ| * t / Real.sqrt α) * gaussianPDFReal 0 1 1 = c₁ / Real.sqrt α by
      dsimp [c₁]; ring] at hmul
    exact hmul.trans hsingle
  have hmeas_lb {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
      c₂ * Real.sqrt α ≤ (normalMeansLaw θ σ).real (S α) := by
    let l : ℝ := t - Real.sqrt α * |σ|
    let r : ℝ := t + Real.sqrt α * |σ|
    have hlr : l ≤ r := by
      dsimp [l, r]
      linarith [mul_nonneg (Real.sqrt_nonneg α) (abs_nonneg σ)]
    have hpre : S α = (fun y : Euc n ↦ y i₀) ⁻¹' Icc l r := by
      ext y
      simp only [S, Set.mem_ofPred_eq, mem_preimage, mem_Icc, abs_sub_le_iff, l, r]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hmp := measurePreserving_eval_normalMeansLaw θ σ i₀
    rw [hpre, hmp.measureReal_preimage measurableSet_Icc.nullMeasurableSet,
      show (gaussianReal (θ i₀) v).real (Icc l r) =
        ∫ _ in Icc l r, (1 : ℝ) ∂gaussianReal (θ i₀) v by simp,
      setIntegral_gaussianReal_eq_volume hv measurableSet_Icc]
    have hc₀_le : ∀ x ∈ Icc l r, c₀ ≤ gaussianPDFReal (θ i₀) v x := by
      intro x hx
      have hsq_sqrt : Real.sqrt α ≤ 1 := Real.sqrt_le_one.mpr hα1
      have hxt : |x - t| ≤ |σ| := by
        rw [abs_sub_le_iff]
        have h1 : x - t ≤ Real.sqrt α * |σ| := by linarith [hx.2]
        have h2 : t - x ≤ Real.sqrt α * |σ| := by linarith [hx.1]
        have h3 : Real.sqrt α * |σ| ≤ |σ| := mul_le_of_le_one_left (abs_nonneg σ) hsq_sqrt
        exact ⟨h1.trans h3, h2.trans h3⟩
      have hxθ : |x - θ i₀| ≤ |t - θ i₀| + |σ| := by
        calc |x - θ i₀| = |(x - t) + (t - θ i₀)| := by ring_nf
          _ ≤ |x - t| + |t - θ i₀| := abs_add_le _ _
          _ ≤ |σ| + |t - θ i₀| := add_le_add hxt le_rfl
          _ = |t - θ i₀| + |σ| := add_comm _ _
      have hsq_le : (x - θ i₀) ^ 2 ≤ ((θ i₀ + (|t - θ i₀| + |σ|)) - θ i₀) ^ 2 := by
        rw [add_sub_cancel_left, ← sq_abs (x - θ i₀)]
        exact sq_le_sq' (by linarith [abs_nonneg (x - θ i₀)]) hxθ
      have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      dsimp only [c₀]
      simp only [gaussianPDFReal_def]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      exact div_le_div_of_nonneg_right (neg_le_neg hsq_le) (by positivity)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ c₀) (Icc l r) volume :=
      integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    have hmono := setIntegral_mono_on hconst_int
      (integrable_gaussianPDFReal (θ i₀) v).integrableOn
      measurableSet_Icc (fun x hx ↦ hc₀_le x hx)
    rw [setIntegral_const, Real.volume_real_Icc_of_le hlr, smul_eq_mul] at hmono
    refine le_trans ?_ (hmono.trans_eq (setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      (one_mul _).symm))
    dsimp [c₂, l, r]
    linarith [Real.sqrt_nonneg α, hα0]
  have hbound {α : ℝ} (hα : α ∈ Set.Ioc 0 (min β 1)) :
      c₁ ^ 2 * c₂ / Real.sqrt α ≤ ∫ y, |H y| ∂normalMeansLaw θ σ := by
    have hα_β : α ∈ Set.Ioc 0 β := ⟨hα.1, hα.2.trans (min_le_left β 1)⟩
    have hα1 : α ≤ 1 := hα.2.trans (min_le_right β 1)
    have hS_ae : ∀ᵐ y ∂(normalMeansLaw θ σ).restrict (S α), c₁ ^ 2 / α ≤ |H y| := by
      filter_upwards [ae_restrict_of_ae (hdom α hα_β),
        ae_restrict_mem (hS_meas α)] with y hyH hyS
      have h1 : c₁ / Real.sqrt α ≤ cbSteinTerm σ α (hardThreshold t) y := hstein_lb hα.1 hyS
      have h2 : (c₁ / Real.sqrt α) ^ 2 ≤ (cbSteinTerm σ α (hardThreshold t) y) ^ 2 :=
        sq_le_sq' (by linarith [div_nonneg hc₁.le (Real.sqrt_nonneg α)]) h1
      rw [div_pow, Real.sq_sqrt hα.1.le] at h2
      exact h2.trans (hyH.trans (le_abs_self (H y)))
    have h_int1 := setIntegral_mono_ae_restrict
      (integrableOn_const (hs := measure_ne_top _ _)) hH.norm.integrableOn hS_ae
    rw [setIntegral_const, smul_eq_mul] at h_int1
    have h_int2 : ∫ y in S α, |H y| ∂normalMeansLaw θ σ ≤ ∫ y, |H y| ∂normalMeansLaw θ σ :=
      setIntegral_le_integral hH.norm (.of_forall fun y ↦ abs_nonneg (H y))
    have h_prod : c₁ ^ 2 * c₂ / Real.sqrt α ≤ (normalMeansLaw θ σ).real (S α) * (c₁ ^ 2 / α) := by
      calc c₁ ^ 2 * c₂ / Real.sqrt α
        _ = (c₁ ^ 2 / α) * (c₂ * Real.sqrt α) := by
            field_simp [Real.sqrt_ne_zero'.mpr hα.1, hα.1.ne']
            rw [Real.sq_sqrt hα.1.le]
        _ ≤ (c₁ ^ 2 / α) * (normalMeansLaw θ σ).real (S α) :=
            mul_le_mul_of_nonneg_left (hmeas_lb hα.1 hα1) (div_nonneg (sq_nonneg c₁) hα.1.le)
        _ = (normalMeansLaw θ σ).real (S α) * (c₁ ^ 2 / α) := mul_comm _ _
    exact h_prod.trans (h_int1.trans h_int2)
  let M : ℝ := max (∫ y, |H y| ∂normalMeansLaw θ σ) 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := (c₁ ^ 2 * c₂ / (2 * M)) ^ 2
  have hδ : 0 < δ :=
    sq_pos_of_pos (div_pos (mul_pos (sq_pos_of_ne_zero hc₁.ne') hc₂) (by linarith))
  let α : ℝ := min (min β 1) δ
  have hα : α ∈ Set.Ioc 0 (min β 1) := ⟨lt_min (lt_min hβ one_pos) hδ, min_le_left _ _⟩
  have hsqrt_le : Real.sqrt α ≤ c₁ ^ 2 * c₂ / (2 * M) := by
    have h1 : Real.sqrt α ≤ Real.sqrt δ := Real.sqrt_le_sqrt (min_le_right _ _)
    rwa [Real.sqrt_sq (div_nonneg (mul_nonneg (sq_nonneg c₁) hc₂.le) (by linarith))] at h1
  have hbig : 2 * M ≤ c₁ ^ 2 * c₂ / Real.sqrt α := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hα.1)]
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ 2 * M)
    rwa [mul_div_cancel₀ _ (by linarith : 2 * M ≠ 0)] at h1
  have hcontra := hbig.trans (hbound hα)
  linarith [le_max_left (∫ y, |H y| ∂normalMeansLaw θ σ) 0]

end Papers.arxiv_2111_09447

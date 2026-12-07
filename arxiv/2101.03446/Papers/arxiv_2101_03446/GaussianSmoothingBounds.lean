module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Foster, Terry Lyons, Harald
   Oberhauser, "The shifted ODE method for underdamped Langevin MCMC", arXiv:2101.03446 (v2),
   https://arxiv.org/abs/2101.03446. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03446.GaussianSmoothing

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Smooth ULD Rates and `C^1` Gradient Moments Under `posGibbs`

Combines `GaussianSmoothing` with `GradientMoments` to prove:
* `hasULDBounds_gaussianSmooth` & `contDiff_three_gaussianSmooth`: `gaussianSmooth ε f` (`ε > 0`)
  is `C^3` and inherits `HasULDBounds m M`.
* `exists_bound_iteratedFDeriv_two_grad_gaussianSmooth`: uniform deterministic bound on
  `‖iteratedFDeriv ℝ 2 (gradient (gaussianSmooth ε f)) x‖`.
* `quad_lower_bound_gaussianSmooth`, `norm_gradient_gaussianSmooth_le`: uniform coercivity and
  linear gradient bounds for `|ε| ≤ 1`.
* `integral_grad_sq_posGibbs`, `integral_grad_norm_four_posGibbs`: `eq:global_fx_bound_1` and
  `eq:global_fx_bound_2` (`thm:global_bounds`) for general `HasC1ULDBounds m M f`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped InnerProductSpace ENNReal NNReal Real Topology

namespace Papers.arxiv_2101_03446

section SmoothULDRates

/-- Any Gaussian smoothing `gaussianSmooth ε f` (`ε > 0`) is `C^3` on `Euc d`. -/
theorem contDiff_three_gaussianSmooth {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 3 (gaussianSmooth ε f) := by
  have hconv := conv_smooth_hasFDerivAt_and_c2 hε hf.lipschitzWith_gradient.continuous
    (norm_nonneg (gradient f 0)) hf.hM hf.norm_gradient_le_linear
  have hgrad_eq : (fun x ↦ ∫ y : Euc d, gaussKernel ε (x - y) • gradient f y) =
      gradient (gaussianSmooth ε f) :=
    funext fun x ↦ (gradient_gaussianSmooth_eq_conv hf hε x).symm
  have hc2_grad : ContDiff ℝ 2 (gradient (gaussianSmooth ε f)) := by
    rw [← hgrad_eq]; exact hconv.2.2
  have hc2_fd : ContDiff ℝ 2 (fderiv ℝ (gaussianSmooth ε f)) := by
    have hfd : fderiv ℝ (gaussianSmooth ε f) =
        fun x ↦ (innerSL ℝ : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ)) (gradient (gaussianSmooth ε f) x) :=
      funext fun x ↦ (hasLipschitzGrad_gaussianSmooth hf ε).hasFDerivAt x |>.fderiv
    rw [hfd]
    exact (innerSL ℝ : Euc d →L[ℝ] (Euc d →L[ℝ] ℝ)).contDiff.comp hc2_grad
  exact (contDiff_succ_iff_fderiv (n := 2)).mpr
    ⟨fun x ↦ (hasFDerivAt_gaussianSmooth hf ε x).differentiableAt, by simp, hc2_fd⟩

/-- Any Gaussian smoothing `gaussianSmooth ε f` (`ε > 0`) of a `C^1` strongly convex `M`-smooth
potential satisfies `HasULDBounds m M` (same `(m, M)` parameters and `C^2` regularity). -/
theorem hasULDBounds_gaussianSmooth {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {ε : ℝ} (hε : 0 < ε) :
    HasULDBounds m M (gaussianSmooth ε f) :=
  ⟨hf.hm, hf.hM, (contDiff_three_gaussianSmooth hf hε).of_le (by norm_num),
    strongConvexOn_gaussianSmooth hf ε, hasLipschitzGrad_gaussianSmooth hf ε⟩

private lemma norm_smulRight_le_aux {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (v : F) :
    ‖c.smulRight v‖ ≤ ‖c‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
  calc |c u| * ‖v‖ ≤ (‖c‖ * ‖u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (c.le_opNorm u) (norm_nonneg v)
    _ = ‖c‖ * ‖v‖ * ‖u‖ := by ring

/-- Uniform deterministic bound on `‖iteratedFDeriv ℝ 2 (gradient (gaussianSmooth ε f)) x‖`
for all `x : Euc d`. -/
theorem exists_bound_iteratedFDeriv_two_grad_gaussianSmooth {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₂ : ℝ, 0 ≤ L₂ ∧ ∀ x : Euc d,
      ‖iteratedFDeriv ℝ 2 (gradient (gaussianSmooth ε f)) x‖ ≤ L₂ := by
  let L₂ : ℝ := M * ((ε ^ 2)⁻¹ * ∫ u : Euc d, ‖u‖ * gaussKernel ε u) +
    M * ((ε ^ 2)⁻¹ ^ 2 * ∫ u : Euc d, ‖u‖ ^ (3 : ℝ) * gaussKernel ε u)
  have hint1 : Integrable (fun u : Euc d ↦ ‖u‖ * gaussKernel ε u) volume := by
    simpa using integrable_poly_gaussKernel (d := d) hε zero_le_one
  have hint3 : Integrable (fun u : Euc d ↦ ‖u‖ ^ (3 : ℝ) * gaussKernel ε u) volume :=
    integrable_poly_gaussKernel (d := d) hε (by norm_num : (0 : ℝ) ≤ 3)
  have hM := hf.hM
  have hL₂_nn : 0 ≤ L₂ := by
    have h1 : 0 ≤ ∫ u : Euc d, ‖u‖ * gaussKernel ε u :=
      integral_nonneg fun u ↦ mul_nonneg (norm_nonneg _) (gaussKernel_nonneg hε _)
    have h3 : 0 ≤ ∫ u : Euc d, ‖u‖ ^ (3 : ℝ) * gaussKernel ε u :=
      integral_nonneg fun u ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (gaussKernel_nonneg hε _)
    dsimp only [L₂]; positivity
  refine ⟨L₂, hL₂_nn, fun x₀ ↦ ?_⟩
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  let g : Euc d → Euc d := fun y ↦ gradient f y - gradient f x₀
  have hg_cont : Continuous g := hf.lipschitzWith_gradient.continuous.sub continuous_const
  have hg_lin : ∀ y : Euc d, ‖g y‖ ≤ (‖gradient f x₀‖ + ‖gradient f 0‖) + M * ‖y‖ := fun y ↦ by
    have htri : ‖g y‖ ≤ ‖gradient f y‖ + ‖gradient f x₀‖ := norm_sub_le _ _
    linarith [hf.norm_gradient_le_linear y]
  have hconv := conv_smooth_hasFDerivAt_and_c2 hε hg_cont (by positivity) hf.hM hg_lin
  have hint_g : ∀ x : Euc d,
      Integrable (fun y : Euc d ↦ gaussKernel ε (x - y) • g y) volume :=
    conv_smooth_integrable hε hg_cont hf.hM hg_lin
  have hk_int1 : ∀ x : Euc d,
      Integrable (fun y : Euc d ↦ gaussKernel ε (x - y)) volume := fun x ↦ by
    have h1 : Integrable (fun u : Euc d ↦ gaussKernel ε u) volume := by
      simpa using integrable_poly_gaussKernel (d := d) hε le_rfl
    exact (h1.comp_sub_left x).congr (.of_forall fun y ↦ rfl)
  have hk_const : ∀ x : Euc d,
      ∫ y : Euc d, gaussKernel ε (x - y) • gradient f x₀ = gradient f x₀ := fun x ↦ by
    rw [integral_smul_const]
    have h1 : ∫ y : Euc d, gaussKernel ε (x - y) = ∫ u : Euc d, gaussKernel ε u :=
      MeasureTheory.integral_sub_left_eq_self (μ := volume) (fun u : Euc d ↦ gaussKernel ε u) x
    rw [h1, integral_gaussKernel_eq_one hε, one_smul]
  have hshift : gradient (gaussianSmooth ε f) =
      fun x ↦ (∫ y : Euc d, gaussKernel ε (x - y) • g y) + gradient f x₀ := by
    ext1 x
    rw [gradient_gaussianSmooth_eq_conv hf hε x]
    have heq : (fun y : Euc d ↦ gaussKernel ε (x - y) • gradient f y) =
        fun y : Euc d ↦ gaussKernel ε (x - y) • g y + gaussKernel ε (x - y) • gradient f x₀ := by
      ext y; dsimp only [g]; rw [← smul_add, sub_add_cancel]
    rw [heq, integral_add (hint_g x) ((hk_int1 x).smul_const (gradient f x₀)), hk_const x]
  have hfd1_eq : fderiv ℝ (gradient (gaussianSmooth ε f)) =
      fderiv ℝ (fun x ↦ ∫ y : Euc d, gaussKernel ε (x - y) • g y) := by
    ext1 x
    have h1 := (hconv.1 x).add_const (gradient f x₀)
    have h2 := hconv.1 x
    change HasFDerivAt (fun x ↦ (∫ y, gaussKernel ε (x - y) • g y) + gradient f x₀) _ x at h1
    rw [← hshift] at h1
    rw [h1.fderiv, h2.fderiv]
  rw [hfd1_eq, (hconv.2.1 x₀).fderiv]
  let Φ₂ : Euc d → Euc d → (Euc d →L[ℝ] (Euc d →L[ℝ] Euc d)) := fun x y ↦
    ((ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y)).comp
      (gaussKernelD2 ε (x - y))
  have hbd_dom : Integrable (fun y : Euc d ↦
      M * ((ε ^ 2)⁻¹ * (‖x₀ - y‖ * gaussKernel ε (x₀ - y)) +
        (ε ^ 2)⁻¹ ^ 2 * (‖x₀ - y‖ ^ (3 : ℝ) * gaussKernel ε (x₀ - y)))) volume := by
    have h1 := (hint1.const_mul (ε ^ 2)⁻¹).comp_sub_left x₀
    have h3 := (hint3.const_mul ((ε ^ 2)⁻¹ ^ 2)).comp_sub_left x₀
    exact (h1.add h3).const_mul M
  have hnorm_le := norm_integral_le_of_norm_le hbd_dom (.of_forall fun y ↦ by
    have hsm_norm : ‖(ContinuousLinearMap.smulRightL ℝ (Euc d) (Euc d)).flip (g y)‖ ≤ ‖g y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T ↦ ?_
      exact (norm_smulRight_le_aux T (g y)).trans_eq (mul_comm _ _)
    have hφ2 : ‖Φ₂ x₀ y‖ ≤ ‖g y‖ * ‖gaussKernelD2 ε (x₀ - y)‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hsm_norm (norm_nonneg _))
    have hlip_y : ‖g y‖ ≤ M * ‖x₀ - y‖ := by
      simpa only [g, norm_sub_rev y x₀] using hf.norm_gradient_sub_le y x₀
    have hd2 := norm_gaussKernelD2_le hε (x₀ - y)
    have hcube : ‖x₀ - y‖ * ‖x₀ - y‖ ^ 2 = ‖x₀ - y‖ ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    calc ‖Φ₂ x₀ y‖ ≤ (M * ‖x₀ - y‖) *
          (((ε ^ 2)⁻¹ + (ε ^ 2)⁻¹ ^ 2 * ‖x₀ - y‖ ^ 2) * gaussKernel ε (x₀ - y)) :=
          hφ2.trans (mul_le_mul hlip_y hd2 (norm_nonneg _) (by positivity))
      _ = M * ((ε ^ 2)⁻¹ * (‖x₀ - y‖ * gaussKernel ε (x₀ - y)) +
            (ε ^ 2)⁻¹ ^ 2 * ((‖x₀ - y‖ * ‖x₀ - y‖ ^ 2) * gaussKernel ε (x₀ - y))) := by ring
      _ = M * ((ε ^ 2)⁻¹ * (‖x₀ - y‖ * gaussKernel ε (x₀ - y)) +
            (ε ^ 2)⁻¹ ^ 2 * (‖x₀ - y‖ ^ (3 : ℝ) * gaussKernel ε (x₀ - y))) := by rw [hcube])
  have hint_eq : ∫ y : Euc d, M * ((ε ^ 2)⁻¹ * (‖x₀ - y‖ * gaussKernel ε (x₀ - y)) +
        (ε ^ 2)⁻¹ ^ 2 * (‖x₀ - y‖ ^ (3 : ℝ) * gaussKernel ε (x₀ - y))) = L₂ := by
    have h1 : Integrable (fun y : Euc d ↦ (ε ^ 2)⁻¹ * (‖x₀ - y‖ * gaussKernel ε (x₀ - y)))
        volume := (hint1.const_mul _).comp_sub_left x₀
    have h3 : Integrable (fun y : Euc d ↦
        (ε ^ 2)⁻¹ ^ 2 * (‖x₀ - y‖ ^ (3 : ℝ) * gaussKernel ε (x₀ - y))) volume :=
      (hint3.const_mul _).comp_sub_left x₀
    rw [integral_const_mul, integral_add h1 h3, integral_const_mul, integral_const_mul]
    have ht1 : ∫ y : Euc d, ‖x₀ - y‖ * gaussKernel ε (x₀ - y) =
        ∫ u : Euc d, ‖u‖ * gaussKernel ε u :=
      MeasureTheory.integral_sub_left_eq_self (μ := volume)
        (fun u : Euc d ↦ ‖u‖ * gaussKernel ε u) x₀
    have ht3 : ∫ y : Euc d, ‖x₀ - y‖ ^ (3 : ℝ) * gaussKernel ε (x₀ - y) =
        ∫ u : Euc d, ‖u‖ ^ (3 : ℝ) * gaussKernel ε u :=
      MeasureTheory.integral_sub_left_eq_self (μ := volume)
        (fun u : Euc d ↦ ‖u‖ ^ (3 : ℝ) * gaussKernel ε u) x₀
    rw [ht1, ht3]
    dsimp only [L₂]; ring
  exact hnorm_le.trans_eq hint_eq

end SmoothULDRates

section PosGibbsMomentsLimit

/-- Uniform coercivity of `gaussianSmooth ε f` for all `ε : ℝ`, independent of `ε`. -/
lemma quad_lower_bound_gaussianSmooth {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (ε : ℝ) (x : Euc d) :
    (m / 4) * ‖x‖ ^ 2 + (f 0 - ‖gradient f 0‖ ^ 2 / m) ≤ gaussianSmooth ε f x := by
  let C₀ := f 0 - ‖gradient f 0‖ ^ 2 / m
  have hint_id : Integrable (fun z : Euc d ↦ z) (stdGaussian (Euc d)) := integrable_id_stdGaussian
  have h_innx : ∫ z : Euc d, ⟪x, ε • z⟫_ℝ ∂(stdGaussian (Euc d)) = 0 := by
    let L : Euc d →L[ℝ] ℝ := innerSL ℝ x
    have h1 : (fun z : Euc d ↦ ⟪x, ε • z⟫_ℝ) = fun z ↦ ε * L z := funext fun z ↦ by
      rw [real_inner_smul_right]; rfl
    rw [h1, integral_const_mul, L.integral_comp_comm hint_id, integral_id_stdGaussian, map_zero,
      mul_zero]
  have hz2 : Integrable (fun z : Euc d ↦ ⟪x, ε • z⟫_ℝ) (stdGaussian (Euc d)) :=
    ((innerSL ℝ x).integrable_comp hint_id).const_mul ε |>.congr
      (.of_forall fun z ↦ (real_inner_smul_right x z ε).symm)
  have hz3 : Integrable (fun z : Euc d ↦ ‖ε • z‖ ^ 2) (stdGaussian (Euc d)) := by
    have h2 := integrable_rpow_norm_stdGaussian (d := d) (by norm_num : (0 : ℝ) ≤ 2)
    refine (h2.const_mul (ε ^ 2)).congr (.of_forall fun z ↦ ?_)
    simp [norm_smul, Real.norm_eq_abs, mul_pow]
  have hadd1 : Integrable (fun z : Euc d ↦ ‖x‖ ^ 2 + 2 * ⟪x, ε • z⟫_ℝ) (stdGaussian (Euc d)) :=
    (integrable_const _).add (hz2.const_mul 2)
  have hadd2 : Integrable (fun z : Euc d ↦ ‖x‖ ^ 2 + 2 * ⟪x, ε • z⟫_ℝ + ‖ε • z‖ ^ 2)
      (stdGaussian (Euc d)) := hadd1.add hz3
  have hint_low : Integrable (fun z : Euc d ↦
      (m / 4) * (‖x‖ ^ 2 + 2 * ⟪x, ε • z⟫_ℝ + ‖ε • z‖ ^ 2) + C₀) (stdGaussian (Euc d)) :=
    (hadd2.const_mul (m / 4)).add (integrable_const C₀)
  have hpt : ∀ z : Euc d,
      (m / 4) * (‖x‖ ^ 2 + 2 * ⟪x, ε • z⟫_ℝ + ‖ε • z‖ ^ 2) + C₀ ≤ f (x + ε • z) := fun z ↦ by
    have hq := hf.quad_lower_bound (x + ε • z)
    rw [norm_add_sq_real] at hq
    exact hq
  have hint_mono := integral_mono hint_low (integrable_stdGaussian_apply_add_smul hf x ε) hpt
  have hlow_eq :
      (∫ z : Euc d, (m / 4) * (‖x‖ ^ 2 + 2 * ⟪x, ε • z⟫_ℝ + ‖ε • z‖ ^ 2) + C₀
          ∂(stdGaussian (Euc d))) =
        (m / 4) * (‖x‖ ^ 2 + ∫ z : Euc d, ‖ε • z‖ ^ 2 ∂(stdGaussian (Euc d))) + C₀ := by
    rw [integral_add (hadd2.const_mul (m / 4)) (integrable_const C₀),
      integral_const_mul, integral_add hadd1 hz3, integral_add (integrable_const _)
        (hz2.const_mul 2),
      integral_const, integral_const, probReal_univ, one_smul, one_smul,
      integral_const_mul, h_innx, mul_zero, add_zero]
  rw [hlow_eq] at hint_mono
  have hsq_nn : 0 ≤ (m / 4) * ∫ z : Euc d, ‖ε • z‖ ^ 2 ∂(stdGaussian (Euc d)) :=
    mul_nonneg (by linarith [hf.hm]) (integral_nonneg fun z ↦ sq_nonneg _)
  rw [gaussianSmooth_def]
  change (m / 4) * ‖x‖ ^ 2 + C₀ ≤ ∫ z : Euc d, f (x + ε • z) ∂(stdGaussian (Euc d))
  nlinarith

lemma norm_gradient_gaussianSmooth_le {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) {ε : ℝ} (hε : |ε| ≤ 1) (x : Euc d) :
    ‖gradient (gaussianSmooth ε f) x‖ ≤
      (‖gradient f 0‖ + M * ∫ z : Euc d, ‖z‖ ∂(stdGaussian (Euc d))) + M * ‖x‖ := by
  rw [gradient_gaussianSmooth_eq hf ε x]
  have hint_bd : Integrable (fun z : Euc d ↦
      (‖gradient f 0‖ + M * ‖x‖) + M * ‖z‖) (stdGaussian (Euc d)) :=
    (integrable_const _).add ((integrable_rpow_norm_stdGaussian zero_le_one).congr
      (.of_forall fun z ↦ by simp) |>.const_mul M)
  have hnorm : ‖∫ z : Euc d, gradient f (x + ε • z) ∂(stdGaussian (Euc d))‖ ≤
      ∫ z : Euc d, (‖gradient f 0‖ + M * ‖x‖) + M * ‖z‖ ∂(stdGaussian (Euc d)) :=
    norm_integral_le_of_norm_le hint_bd (.of_forall fun z ↦ ?_)
  · rw [integral_add (integrable_const _)
        (((integrable_rpow_norm_stdGaussian zero_le_one).congr
          (.of_forall fun z ↦ by simp)).const_mul M),
      integral_const, probReal_univ, one_smul, integral_const_mul] at hnorm
    linarith
  · have h1 := hf.norm_gradient_le_linear (x + ε • z)
    have h2 : ‖x + ε • z‖ ≤ ‖x‖ + ‖z‖ := by
      calc ‖x + ε • z‖ ≤ ‖x‖ + ‖ε • z‖ := norm_add_le _ _
        _ = ‖x‖ + |ε| * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖x‖ + 1 * ‖z‖ := by gcongr
        _ = ‖x‖ + ‖z‖ := by ring
    have hM := hf.hM
    nlinarith

private lemma tendsto_gaussianSmooth {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) :
    Tendsto (fun n : ℕ ↦ gaussianSmooth (((n : ℝ) + 1)⁻¹) f x) atTop (𝓝 (f x)) := by
  have hm := hf.hm
  have hM := hf.hM
  let C₀ := f 0 - ‖gradient f 0‖ ^ 2 / m
  let B₀ := |C₀| + |f 0| + ‖gradient f 0‖ * ‖x‖ + M * ‖x‖ ^ 2
  let B₁ := ‖gradient f 0‖
  let B₂ := M
  let bound : Euc d → ℝ := fun z ↦ B₀ + B₁ * ‖z‖ + B₂ * ‖z‖ ^ 2
  have hint_bound : Integrable bound (stdGaussian (Euc d)) :=
    ((integrable_const B₀).add ((integrable_rpow_norm_stdGaussian zero_le_one).congr
      (.of_forall fun z ↦ by simp) |>.const_mul B₁)).add
      ((integrable_rpow_norm_stdGaussian (by norm_num : (0 : ℝ) ≤ 2)).congr
        (.of_forall fun z ↦ by simp) |>.const_mul B₂)
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hconv : Tendsto (fun n : ℕ ↦ ∫ z : Euc d, f (x + ((n : ℝ) + 1)⁻¹ • z) ∂(stdGaussian (Euc d)))
      atTop (𝓝 (∫ _z : Euc d, f x ∂(stdGaussian (Euc d)))) :=
    tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (hf.contDiff.continuous.comp (continuous_const.add
        (continuous_id.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)))).aestronglyMeasurable)
      hint_bound ?_ (.of_forall fun z ↦ ?_)
  · simpa [gaussianSmooth_def] using hconv
  · intro n
    refine .of_forall fun z ↦ ?_
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have hε_le : ε ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have hlow := hf.quad_lower_bound (x + ε • z)
    have hupp := hf.quad_upper_bound (x + ε • z)
    have hnorm_tri : ‖x + ε • z‖ ≤ ‖x‖ + ‖z‖ := by
      calc ‖x + ε • z‖ ≤ ‖x‖ + ‖ε • z‖ := norm_add_le _ _
        _ = ‖x‖ + ε * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        _ ≤ ‖x‖ + 1 * ‖z‖ := by gcongr
        _ = ‖x‖ + ‖z‖ := by ring
    have hnorm_sq : ‖x + ε • z‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
      calc ‖x + ε • z‖ ^ 2 ≤ (‖x‖ + ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_tri 2
        _ ≤ 2 * ‖x‖ ^ 2 + 2 * ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - ‖z‖)]
    have hcs : ⟪gradient f 0, x + ε • z⟫_ℝ ≤ ‖gradient f 0‖ * (‖x‖ + ‖z‖) :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hnorm_tri (norm_nonneg _))
    have h_absC₀ : -|C₀| ≤ C₀ := neg_abs_le C₀
    have h_absf₀ : f 0 ≤ |f 0| := le_abs_self _
    have hlow' : -bound z ≤ f (x + ε • z) := by
      have h1 : 0 ≤ (m / 4) * ‖x + ε • z‖ ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have h2 : |C₀| ≤ bound z := by
        dsimp only [bound, B₀, B₁, B₂]
        have ha : 0 ≤ |f 0| + ‖gradient f 0‖ * ‖x‖ + M * ‖x‖ ^ 2 := by positivity
        have hb : 0 ≤ ‖gradient f 0‖ * ‖z‖ := by positivity
        have hc : 0 ≤ M * ‖z‖ ^ 2 := by positivity
        linarith
      linarith
    have hupp' : f (x + ε • z) ≤ bound z := by
      have h2 : (M / 2) * ‖x + ε • z‖ ^ 2 ≤ (M / 2) * (2 * ‖x‖ ^ 2 + 2 * ‖z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
      have h3 : 0 ≤ |C₀| := abs_nonneg _
      dsimp only [bound, B₀, B₁, B₂]
      linarith
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hlow', hupp'⟩
  · have htend_arg : Tendsto (fun n : ℕ ↦ x + (((n : ℝ) + 1)⁻¹) • z) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hlim.smul_const z)
    exact (hf.contDiff.continuous.continuousAt (x := x)).tendsto.comp htend_arg

private lemma tendsto_gradient_gaussianSmooth {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (x : Euc d) :
    Tendsto (fun n : ℕ ↦ gradient (gaussianSmooth (((n : ℝ) + 1)⁻¹) f) x) atTop
      (𝓝 (gradient f x)) := by
  let bound : Euc d → ℝ := fun z ↦ (‖gradient f 0‖ + M * ‖x‖) + M * ‖z‖
  have hint_bound : Integrable bound (stdGaussian (Euc d)) :=
    (integrable_const _).add ((integrable_rpow_norm_stdGaussian zero_le_one).congr
      (.of_forall fun z ↦ by simp) |>.const_mul M)
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hconv : Tendsto (fun n : ℕ ↦ ∫ z : Euc d, gradient f (x + ((n : ℝ) + 1)⁻¹ • z)
        ∂(stdGaussian (Euc d)))
      atTop (𝓝 (∫ _z : Euc d, gradient f x ∂(stdGaussian (Euc d)))) :=
    tendsto_integral_of_dominated_convergence bound
      (fun n ↦ (hf.lipschitzWith_gradient.continuous.comp (continuous_const.add
        (continuous_id.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)))).aestronglyMeasurable)
      hint_bound ?_ (.of_forall fun z ↦ ?_)
  · simp only [integral_const] at hconv
    simpa [gradient_gaussianSmooth_eq hf _ x] using hconv
  · intro n
    refine .of_forall fun z ↦ ?_
    let ε : ℝ := ((n : ℝ) + 1)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have hε_le : ε ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
    have h1 := hf.norm_gradient_le_linear (x + ε • z)
    have h2 : ‖x + ε • z‖ ≤ ‖x‖ + ‖z‖ := by
      calc ‖x + ε • z‖ ≤ ‖x‖ + ‖ε • z‖ := norm_add_le _ _
        _ = ‖x‖ + ε * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
        _ ≤ ‖x‖ + 1 * ‖z‖ := by gcongr
        _ = ‖x‖ + ‖z‖ := by ring
    have hM := hf.hM
    dsimp only [bound]
    nlinarith
  · have htend_arg : Tendsto (fun n : ℕ ↦ x + (((n : ℝ) + 1)⁻¹) • z) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hlim.smul_const z)
    exact (hf.lipschitzWith_gradient.continuous.continuousAt (x := x)).tendsto.comp htend_arg

private theorem integral_grad_pow_posGibbs_of_c2_bound {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) (k : ℕ) (C : ℝ)
    (hC : ∀ {g : Euc d → ℝ}, HasULDBounds m M g →
      ∫ x : Euc d, ‖gradient g x‖ ^ k ∂(posGibbs g) ≤ C) :
    ∫ x : Euc d, ‖gradient f x‖ ^ k ∂(posGibbs f) ≤ C := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ inv_pos.mpr (by positivity)
  have hε_le : ∀ n : ℕ, |ε n| ≤ 1 := fun n ↦ by
    rw [abs_of_pos (hε_pos n)]
    exact inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  let C₀ := f 0 - ‖gradient f 0‖ ^ 2 / m
  have hm4 : 0 < m / 4 := by linarith [hf.hm]
  have hM := hf.hM
  have hZ_dom : Integrable (fun x : Euc d ↦ Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2))
      volume :=
    (integrable_rpow_norm_mul_exp_neg_sq (d := d) hm4 le_rfl).congr
      (.of_forall fun x ↦ by simp) |>.const_mul _
  have hZ_lim : Tendsto (fun n : ℕ ↦ gibbsPartition volume 1 (gaussianSmooth (ε n) f)) atTop
      (𝓝 (gibbsPartition volume 1 f)) := by
    simp_rw [gibbsPartition_def, one_mul]
    refine tendsto_integral_of_dominated_convergence _
      (fun n ↦ (Real.continuous_exp.comp
        ((hasULDBounds_gaussianSmooth hf (hε_pos n)).contDiff.continuous.neg)).aestronglyMeasurable)
      hZ_dom ?_ (.of_forall fun x ↦ ?_)
    · intro n
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hlow := quad_lower_bound_gaussianSmooth hf (ε n) x
      calc Real.exp (-gaussianSmooth (ε n) f x)
          ≤ Real.exp (-((m / 4) * ‖x‖ ^ 2 + C₀)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2) := by
            rw [neg_add, Real.exp_add, neg_mul, mul_comm]
    · exact (Real.continuous_exp.continuousAt).tendsto.comp (tendsto_gaussianSmooth hf x).neg
  let I₁ := ∫ z : Euc d, ‖z‖ ∂(stdGaussian (Euc d))
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let a := ‖gradient f 0‖ + M * I₁
  have ha : 0 ≤ a := by positivity
  have hG_dom : Integrable (fun x : Euc d ↦
      (a + M * ‖x‖) ^ k * (Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2))) volume := by
    have hbd : ∀ x : Euc d,
        (a + M * ‖x‖) ^ k * (Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2)) =
          Real.exp (-C₀) * ∑ j ∈ Finset.range (k + 1),
            ((k.choose j : ℝ) * a ^ (k - j) * M ^ j) *
              (‖x‖ ^ (j : ℝ) * Real.exp (-(m / 4) * ‖x‖ ^ 2)) := fun x ↦ by
      have hpow : (a + M * ‖x‖) ^ k =
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : ℝ) * a ^ (k - j) * M ^ j * ‖x‖ ^ (j : ℝ) := by
        rw [add_comm a (M * ‖x‖), add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, Real.rpow_natCast]; ring
      rw [hpow, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hbd]
    refine (integrable_finsetSum _ fun j _ ↦ ?_).const_mul _
    exact (integrable_rpow_norm_mul_exp_neg_sq (d := d) hm4 (Nat.cast_nonneg j)).const_mul _
  have hG_lim : Tendsto (fun n : ℕ ↦
      ∫ x : Euc d, ‖gradient (gaussianSmooth (ε n) f) x‖ ^ k *
        Real.exp (-gaussianSmooth (ε n) f x)) atTop
      (𝓝 (∫ x : Euc d, ‖gradient f x‖ ^ k * Real.exp (-f x))) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n ↦ ?_) hG_dom ?_
      (.of_forall fun x ↦ ?_)
    · have hfn := hasULDBounds_gaussianSmooth hf (hε_pos n)
      exact ((hfn.continuous_gradient.norm.pow k).mul
        (Real.continuous_exp.comp hfn.contDiff.continuous.neg)).aestronglyMeasurable
    · intro n
      refine .of_forall fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) k)
        (Real.exp_pos _).le)]
      have h1 : ‖gradient (gaussianSmooth (ε n) f) x‖ ≤ a + M * ‖x‖ :=
        norm_gradient_gaussianSmooth_le hf (hε_le n) x
      have h2 : Real.exp (-gaussianSmooth (ε n) f x) ≤
          Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2) := by
        calc Real.exp (-gaussianSmooth (ε n) f x)
            ≤ Real.exp (-((m / 4) * ‖x‖ ^ 2 + C₀)) :=
              Real.exp_le_exp.mpr (by linarith [quad_lower_bound_gaussianSmooth hf (ε n) x])
          _ = Real.exp (-C₀) * Real.exp (-(m / 4) * ‖x‖ ^ 2) := by
              rw [neg_add, Real.exp_add, neg_mul, mul_comm]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 k) h2
        (Real.exp_pos _).le (by positivity)
    · exact (((tendsto_gradient_gaussianSmooth hf x).norm.pow k).mul
        ((Real.continuous_exp.continuousAt).tendsto.comp (tendsto_gaussianSmooth hf x).neg))
  have h_ineq : ∀ n : ℕ,
      ∫ x : Euc d, ‖gradient (gaussianSmooth (ε n) f) x‖ ^ k *
        Real.exp (-gaussianSmooth (ε n) f x) ≤
      C * gibbsPartition volume 1 (gaussianSmooth (ε n) f) := fun n ↦ by
    have hfn := hasULDBounds_gaussianSmooth hf (hε_pos n)
    have hZ_pos : 0 < gibbsPartition volume 1 (gaussianSmooth (ε n) f) :=
      gibbsPartition_pos (by simpa using integrable_exp_neg_posGibbs hfn.toHasC1ULDBounds)
    have hc := hC hfn
    rw [posGibbs_def, integral_gibbsMeasure] at hc
    simp_rw [one_mul, smul_eq_mul, div_mul_eq_mul_div, integral_div] at hc
    rw [div_le_iff₀ hZ_pos] at hc
    have heq : ∫ x : Euc d, ‖gradient (gaussianSmooth (ε n) f) x‖ ^ k *
          Real.exp (-gaussianSmooth (ε n) f x) =
        ∫ x : Euc d, Real.exp (-gaussianSmooth (ε n) f x) *
          ‖gradient (gaussianSmooth (ε n) f) x‖ ^ k :=
      integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
    exact heq.trans_le hc
  have h_pass : ∫ x : Euc d, ‖gradient f x‖ ^ k * Real.exp (-f x) ≤
      C * gibbsPartition volume 1 f :=
    le_of_tendsto_of_tendsto' hG_lim (hZ_lim.const_mul C) h_ineq
  have hZ_pos : 0 < gibbsPartition volume 1 f :=
    gibbsPartition_pos (by simpa using integrable_exp_neg_posGibbs hf)
  rw [posGibbs_def, integral_gibbsMeasure]
  simp_rw [one_mul, smul_eq_mul, div_mul_eq_mul_div, integral_div, div_le_iff₀ hZ_pos]
  have heq : ∫ x : Euc d, Real.exp (-f x) * ‖gradient f x‖ ^ k =
      ∫ x : Euc d, ‖gradient f x‖ ^ k * Real.exp (-f x) :=
    integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)
  exact heq.trans_le h_pass

/-- First stationary gradient moment bound (`eq:global_fx_bound_1`, `thm:global_bounds`) for any
`C^1` `m`-strongly convex `M`-smooth potential `f`. -/
theorem integral_grad_sq_posGibbs {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) :
    ∫ x : Euc d, ‖gradient f x‖ ^ 2 ∂(posGibbs f) ≤ M * (d : ℝ) :=
  integral_grad_pow_posGibbs_of_c2_bound hf 2 (M * (d : ℝ)) fun hg ↦
    integral_grad_sq_posGibbs_of_hasULDBounds hg

/-- Second stationary gradient moment bound (`eq:global_fx_bound_2`, `thm:global_bounds`) for any
`C^1` `m`-strongly convex `M`-smooth potential `f`. -/
theorem integral_grad_norm_four_posGibbs {d : ℕ} {m M : ℝ} {f : Euc d → ℝ}
    (hf : HasC1ULDBounds m M f) :
    ∫ x : Euc d, ‖gradient f x‖ ^ 4 ∂(posGibbs f) ≤ 3 * M ^ 2 * (d : ℝ) ^ 2 :=
  integral_grad_pow_posGibbs_of_c2_bound hf 4 (3 * M ^ 2 * (d : ℝ) ^ 2) fun hg ↦
    integral_grad_norm_four_posGibbs_of_hasULDBounds hg

end PosGibbsMomentsLimit

end Papers.arxiv_2101_03446

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajil Jalal, Marius Arvinte, Giannis Daras,
   Eric Price, Alexandros G. Dimakis, Jonathan I. Tamir, "Robust Compressed Sensing MRI with
   Deep Generative Priors", arXiv:2108.01368 (v2), https://arxiv.org/abs/2108.01368. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01368.CoveringDecomp

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Componentwise Posterior Failure Bound via Mixture TV Separation

This module formalizes the core componentwise posterior error estimate in the proof of
Theorem 3.3 (`\label{thm: main}`, Appendix B, `main.tex:1037-1080`) of Jalal et al.
(`arXiv:2108.01368v2`):

* `component_posterior_failure_expectation_le`: if `Γ₀` is supported in the `η`-ball around
  `xTilde` (`η ≥ σ`) and `(1 - α) q • Γ₀ ≤ ν` with `q > 0` and `α < 1`, then
  `q * E_{A, w}[Pr_{z^* ~ Γ₀, ẑ ~ ν(· | A, A z^* + w)}[‖z^* - ẑ‖ ≥ (2 c + 1) η]]`
  is at most `(4 / (1 - α)) * exp(-(m / 2) * log(c / (4 e^2)))` for all `c ≥ 4 e^2`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2108_01368

private lemma posterior_ball_out_real_eq {m n : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 0 < σ)
    (ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure ν]
    {B_out : Set (EuclideanSpace ℝ (Fin n))} (hB_out : MeasurableSet B_out)
    {w₂ : ℝ} (hw₂_pos : 0 < w₂) (hw₂_eq : w₂ = ν.real B_out)
    (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    let P_out : Measure (EuclideanSpace ℝ (Fin n)) := (ENNReal.ofReal w₂)⁻¹ • ν.restrict B_out
    (gaussianPosteriorKernel hm hσ ν (A, y)).real B_out =
      (w₂ * mixtureMeasDensity P_out σ A y) / mixtureMeasDensity ν σ A y := by
  intro P_out
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hden_pos : 0 < mixtureMeasDensity ν σ A y := mixtureMeasDensity_pos hm hσ ν A y
  have hint_pdf := integrable_gaussianPDF_x_on_finite hm hσ ν A y
  have hw₂_ofReal : ENNReal.ofReal w₂ = ν B_out := by
    rw [hw₂_eq, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have h_rest : ENNReal.ofReal w₂ • P_out = ν.restrict B_out := by
    dsimp only [P_out]
    rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hw₂_pos).ne'
      ENNReal.ofReal_ne_top, one_smul]
  have hint_div : Integrable (fun x =>
      TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x) S y /
        mixtureMeasDensity ν σ A y) ν :=
    hint_pdf.div_const _
  rw [Measure.real, gaussianPosteriorKernel_apply, withDensity_apply _ hB_out]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_div.restrict (ae_of_all _ fun _ =>
    div_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) hden_pos.le)]
  rw [ENNReal.toReal_ofReal (integral_nonneg fun _ =>
    div_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) hden_pos.le)]
  rw [integral_div, ← h_rest, integral_smul_measure, ENNReal.toReal_ofReal hw₂_pos.le, smul_eq_mul]
  dsimp only [S]
  rw [mixtureMeasDensity_apply P_out]

private lemma integral_w_posteriorFailureProbAt_le_y {m n : ℕ} (hm : 1 ≤ m) {σ η r : ℝ}
    (hσ : 0 < σ) (xTilde : EuclideanSpace ℝ (Fin n))
    (Γ₀ : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Γ₀]
    (hΓ_ae : ∀ᵐ z ∂Γ₀, ‖z - xTilde‖ ≤ η)
    {B_out : Set (EuclideanSpace ℝ (Fin n))} (hB_out : MeasurableSet B_out)
    (h_sub : ∀ z : EuclideanSpace ℝ (Fin n), ‖z - xTilde‖ ≤ η →
      {xHat : EuclideanSpace ℝ (Fin n) | r ≤ ‖z - xHat‖} ⊆ B_out)
    (K : Kernel (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
    [IsMarkovKernel K]
    (A : Matrix (Fin m) (Fin n) ℝ) :
    ∫ w, posteriorFailureProbAt Γ₀ K A w r ∂(gaussianNoiseMeasure m σ) ≤
      ∫ y, (K (A, y)).real B_out * mixtureMeasDensity Γ₀ σ A y ∂volume := by
  let μW := gaussianNoiseMeasure m σ
  let S : Matrix (Fin m) (Fin m) ℝ := (σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hmeas_fail : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
      (K (A, Matrix.toEuclideanLin A q.2 + q.1)).real {xHat | r ≤ ‖q.2 - xHat‖}) := by
    have hmap : Continuous (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        ((A, Matrix.toEuclideanLin A q.2 + q.1), q.2)) :=
      (continuous_const.prodMk
        (((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.comp continuous_snd).add
          continuous_fst)).prodMk continuous_snd
    exact (measurable_kernel_tail_eval K r).comp hmap.measurable
  have hint_fail : Integrable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
      (K (A, Matrix.toEuclideanLin A q.2 + q.1)).real {xHat | r ≤ ‖q.2 - xHat‖})
      (μW.prod Γ₀) :=
    Integrable.of_bound hmeas_fail.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_Bout_meas_y : Measurable (fun y : EuclideanSpace ℝ (Fin m) => (K (A, y)).real B_out) := by
    let K' : Kernel (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) :=
      K.comap (Prod.mk A) measurable_prodMk_left
    exact (K'.measurable_coe hB_out).ennreal_toReal
  have hmeas_Bout : Measurable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
      (K (A, Matrix.toEuclideanLin A q.2 + q.1)).real B_out) := by
    have hmap : Continuous (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
        Matrix.toEuclideanLin A q.2 + q.1) :=
      ((Matrix.toEuclideanLin A).toContinuousLinearMap.continuous.comp continuous_snd).add
        continuous_fst
    exact h_Bout_meas_y.comp hmap.measurable
  have hint_Bout : Integrable (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) =>
      (K (A, Matrix.toEuclideanLin A q.2 + q.1)).real B_out) (μW.prod Γ₀) :=
    Integrable.of_bound hmeas_Bout.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have h_step1 : ∫ w, posteriorFailureProbAt Γ₀ K A w r ∂μW ≤
      ∫ z, ∫ w, (K (A, Matrix.toEuclideanLin A z + w)).real B_out ∂μW ∂Γ₀ := by
    calc
      ∫ w, posteriorFailureProbAt Γ₀ K A w r ∂μW
          = ∫ q, (K (A, Matrix.toEuclideanLin A q.2 + q.1)).real {xHat | r ≤ ‖q.2 - xHat‖}
              ∂(μW.prod Γ₀) := by
            simpa only [posteriorFailureProbAt_def] using (integral_prod _ hint_fail).symm
      _ ≤ ∫ q, (K (A, Matrix.toEuclideanLin A q.2 + q.1)).real B_out ∂(μW.prod Γ₀) := by
        refine integral_mono_ae hint_fail hint_Bout ?_
        have hae_q : ∀ᵐ q ∂(μW.prod Γ₀), ‖q.2 - xTilde‖ ≤ η := by
          have hsnd : (μW.prod Γ₀).map Prod.snd = Γ₀ := by
            change (μW.prod Γ₀).snd = Γ₀
            rw [Measure.snd_prod]
          have hball : MeasurableSet {z : EuclideanSpace ℝ (Fin n) | ‖z - xTilde‖ ≤ η} :=
            (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
              continuous_const).measurableSet
          exact (ae_map_iff measurable_snd.aemeasurable hball).mp (hsnd.symm ▸ hΓ_ae)
        filter_upwards [hae_q] with q hq
        exact measureReal_mono (h_sub q.2 hq)
      _ = ∫ z, ∫ w, (K (A, Matrix.toEuclideanLin A z + w)).real B_out ∂μW ∂Γ₀ :=
        integral_prod_symm _ hint_Bout
  have hmap_law : ∀ z : EuclideanSpace ℝ (Fin n),
      gaussianMeasKernel A σ z = μW.map (fun w => w + Matrix.toEuclideanLin A z) := by
    intro z
    have hmap := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin m))
      (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ σ ^ 2 / m))
      (1 : Matrix (Fin m) (Fin m) ℝ) (Matrix.toEuclideanLin A z)
    have h1 : ∀ u : EuclideanSpace ℝ (Fin m),
        Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) u = u := fun u => by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
    simp only [h1, one_mul, Matrix.transpose_one, mul_one, zero_add] at hmap
    rw [gaussianMeasKernel_apply, show μW = gaussianNoiseMeasure m σ from rfl,
      gaussianNoiseMeasure_def]
    exact hmap.symm
  have h_inner_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      ∫ w, (K (A, Matrix.toEuclideanLin A z + w)).real B_out ∂μW =
        ∫ y, (K (A, y)).real B_out *
          TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A z) S y
            ∂volume := by
    intro z
    have hcomm : (fun w => (K (A, Matrix.toEuclideanLin A z + w)).real B_out) =
        fun w => (K (A, w + Matrix.toEuclideanLin A z)).real B_out := by
      ext w; rw [add_comm]
    rw [hcomm, ← integral_map (by fun_prop) h_Bout_meas_y.aestronglyMeasurable,
      ← hmap_law z, gaussianMeasKernel_eq_withDensity hm hσ A z]
    rw [integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF (Matrix.toEuclideanLin A z) S)
      (ae_of_all _ fun _ => TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul, mul_comm]
  have h_prod_meas : Measurable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (K (A, q.2)).real B_out *
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A q.1) S q.2) := by
    have hpdf_cont : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A q.1) S q.2) :=
      (continuous_multivariateGaussianPDFReal_scalar m n σ).comp
        ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    exact (h_Bout_meas_y.comp measurable_snd).mul hpdf_cont.measurable
  have h_prod_int : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) =>
      (K (A, q.2)).real B_out *
        TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A q.1) S q.2)
      (Γ₀.prod volume) := by
    rw [integrable_prod_iff h_prod_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun z => ?_, ?_⟩
    · refine (integrable_scalar_gaussianPDF hm hσ A z).mono (h_Bout_meas_y.mul (by fun_prop :
        Measurable fun y => TauCeti.Probability.multivariateGaussianPDFReal
          (Matrix.toEuclideanLin A z) S y)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg,
        Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
      exact mul_le_of_le_one_left (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
        measureReal_le_one
    · refine Integrable.mono' (integrable_const (1 : ℝ))
        (h_prod_meas.aestronglyMeasurable.norm.integral_prod_right') (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have h_norm_le : ∫ y, ‖(K (A, y)).real B_out *
          TauCeti.Probability.multivariateGaussianPDFReal
            (Matrix.toEuclideanLin A z) S y‖ ∂volume ≤
          ∫ y, TauCeti.Probability.multivariateGaussianPDFReal
            (Matrix.toEuclideanLin A z) S y ∂volume := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          (integrable_scalar_gaussianPDF hm hσ A z) (ae_of_all _ fun y => ?_)
        dsimp only
        rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg,
          Real.norm_of_nonneg (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
        exact mul_le_of_le_one_left
          (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) measureReal_le_one
      linarith [integral_scalar_gaussianPDF_eq_one hm hσ A z]
  have h_step2 : ∫ z, ∫ w, (K (A, Matrix.toEuclideanLin A z + w)).real B_out ∂μW ∂Γ₀ =
      ∫ y, (K (A, y)).real B_out * mixtureMeasDensity Γ₀ σ A y ∂volume := by
    simp_rw [h_inner_eq]
    rw [← integral_prod _ h_prod_int, integral_prod_symm _ h_prod_int]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [integral_const_mul, mixtureMeasDensity_apply]
  exact h_step1.trans_eq h_step2

/-- Componentwise expected posterior failure bound (`main.tex:1037-1080`): for any component
`Γ₀` supported in the closed `η`-ball around `xTilde` (`η ≥ σ`) satisfying
`(1 - α) q • Γ₀ ≤ ν`, the `q`-weighted expected failure probability at threshold `(2 c + 1) η`
is bounded by `(4 / (1 - α)) * exp(-(m / 2) * log(c / (4 e^2)))`. -/
theorem component_posterior_failure_expectation_le {m n : ℕ} (hm : 1 ≤ m)
    {σ η c α q : ℝ} (hσ : 0 < σ) (hση : σ ≤ η) (hc : 4 * Real.exp 2 ≤ c)
    (hα1 : α < 1) (hq : 0 < q)
    (xTilde : EuclideanSpace ℝ (Fin n))
    (Γ₀ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure Γ₀] [IsProbabilityMeasure ν]
    (h_le : ENNReal.ofReal ((1 - α) * q) • Γ₀ ≤ ν)
    (hΓ_ae : ∀ᵐ z ∂Γ₀, ‖z - xTilde‖ ≤ η) :
    q * ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) p.1 p.2 ((2 * c + 1) * η)
        ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) ≤
      (4 / (1 - α)) * Real.exp (-((m : ℝ) / 2) * Real.log (c / (4 * Real.exp 2))) := by
  let μA := gaussianMatrixMeasure m n
  let μW := gaussianNoiseMeasure m σ
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have hη_pos : 0 < η := lt_of_lt_of_le hσ hση
  have hc_gt1 : 1 < c := by
    have h2 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr zero_lt_two
    linarith
  let B_out : Set (EuclideanSpace ℝ (Fin n)) := {x | 2 * c * η ≤ ‖x - xTilde‖}
  have hB_out : MeasurableSet B_out :=
    (isClosed_le continuous_const (continuous_norm.comp
      (continuous_id.sub continuous_const))).measurableSet
  have h_sub : ∀ z : EuclideanSpace ℝ (Fin n), ‖z - xTilde‖ ≤ η →
      {xHat : EuclideanSpace ℝ (Fin n) | (2 * c + 1) * η ≤ ‖z - xHat‖} ⊆ B_out := by
    intro z hz xHat hxHat
    change (2 * c + 1) * η ≤ ‖z - xHat‖ at hxHat
    change 2 * c * η ≤ ‖xHat - xTilde‖
    have htri : ‖z - xHat‖ ≤ ‖z - xTilde‖ + ‖xTilde - xHat‖ :=
      norm_sub_le_norm_sub_add_norm_sub z xTilde xHat
    rw [norm_sub_rev xTilde xHat] at htri
    linarith
  let w₀ : ℝ := (1 - α) * q
  have hw₀_pos : 0 < w₀ := mul_pos h1α_pos hq
  let w₂ : ℝ := ν.real B_out
  have hw₂_nn : 0 ≤ w₂ := measureReal_nonneg
  by_cases hw₂_zero : w₂ = 0
  · have hνB : ν B_out = 0 := by
      have h1 : (ν B_out).toReal = 0 := hw₂_zero
      rw [ENNReal.toReal_eq_zero_iff] at h1
      exact h1.resolve_right (measure_ne_top _ _)
    have hK_zero : ∀ (A : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m)),
        (gaussianPosteriorKernel hm hσ ν (A, y)).real B_out = 0 := by
      intro A y
      rw [gaussianPosteriorKernel_apply]
      have h_ac : ν.withDensity (fun x => ENNReal.ofReal
          (TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
            ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y /
            mixtureMeasDensity ν σ A y)) ≪ ν :=
        withDensity_absolutelyContinuous _ _
      simp [Measure.real, h_ac hνB]
    have h_int_w_le0 : ∀ A : Matrix (Fin m) (Fin n) ℝ,
        ∫ w, posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) A w ((2 * c + 1) * η)
          ∂μW ≤ 0 := by
      intro A
      refine (integral_w_posteriorFailureProbAt_le_y hm hσ xTilde Γ₀ hΓ_ae hB_out h_sub
        (gaussianPosteriorKernel hm hσ ν) A).trans_eq ?_
      simp [hK_zero A]
    have h_int_AW_le0 : ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) p.1 p.2 ((2 * c + 1) * η)
        ∂(μA.prod μW) ≤ 0 := by
      have hint := integrable_posteriorFailureProbAt (m := m) (n := n) σ Γ₀
        (gaussianPosteriorKernel hm hσ ν) ((2 * c + 1) * η)
      rw [integral_prod _ hint]
      exact integral_nonpos fun A => h_int_w_le0 A
    have hlhs_le0 : q * ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) p.1 p.2 ((2 * c + 1) * η)
        ∂(μA.prod μW) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq.le h_int_AW_le0
    exact hlhs_le0.trans (by positivity)
  · have hw₂_pos : 0 < w₂ := lt_of_le_of_ne hw₂_nn (Ne.symm hw₂_zero)
    let P_out : Measure (EuclideanSpace ℝ (Fin n)) := (ENNReal.ofReal w₂)⁻¹ • ν.restrict B_out
    have hP_out_prob : IsProbabilityMeasure P_out := by
      refine ⟨?_⟩
      have hw₂_ofReal : ENNReal.ofReal w₂ = ν B_out := by
        rw [show w₂ = ν.real B_out from rfl, Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, ← hw₂_ofReal,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hw₂_pos).ne' ENNReal.ofReal_ne_top]
    have hP_out_ae : ∀ᵐ x ∂P_out, c * (η + σ) ≤ ‖x - xTilde‖ := by
      have hae_mem : ∀ᵐ x ∂P_out, x ∈ B_out :=
        (Measure.AbsolutelyContinuous.rfl.smul_left _).ae_le (ae_restrict_mem hB_out)
      filter_upwards [hae_mem] with x hx
      have hc_nn : 0 ≤ c := by positivity
      have h1 : c * (η + σ) ≤ 2 * c * η := by nlinarith
      exact h1.trans hx
    have hΓ₀_B_out : Γ₀ B_out = 0 := by
      have hsub : B_out ⊆ {z : EuclideanSpace ℝ (Fin n) | ¬ ‖z - xTilde‖ ≤ η} := by
        intro z hz hle
        change 2 * c * η ≤ ‖z - xTilde‖ at hz
        nlinarith
      exact measure_mono_null hsub (ae_iff.mp hΓ_ae)
    have hΓ₀_rest : Γ₀ = Γ₀.restrict B_outᶜ := by
      ext s hs
      rw [Measure.restrict_apply hs]
      have hsp := measure_inter_add_sdiff s hB_out.compl (μ := Γ₀)
      have h0 : Γ₀ (s \ B_outᶜ) = 0 := by
        refine measure_mono_null (fun x hx => ?_) hΓ₀_B_out
        simpa using hx.2
      rw [h0, add_zero] at hsp
      exact hsp.symm
    have h_meas_le : ENNReal.ofReal w₀ • Γ₀ + ENNReal.ofReal w₂ • P_out ≤ ν := by
      have h1 : ENNReal.ofReal w₀ • Γ₀ ≤ ν.restrict B_outᶜ := by
        rw [Measure.le_iff]
        intro s hs
        calc
          (ENNReal.ofReal w₀ • Γ₀) s
              = (ENNReal.ofReal w₀ • Γ₀.restrict B_outᶜ) s := by rw [← hΓ₀_rest]
          _ = (ENNReal.ofReal w₀ • Γ₀) (s ∩ B_outᶜ) := by
              rw [smul_apply, Measure.restrict_apply hs, smul_apply]
          _ ≤ ν (s ∩ B_outᶜ) := h_le (s ∩ B_outᶜ)
          _ = (ν.restrict B_outᶜ) s := (Measure.restrict_apply hs).symm
      have h2 : ENNReal.ofReal w₂ • P_out = ν.restrict B_out := by
        dsimp only [P_out]
        rw [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hw₂_pos).ne'
          ENNReal.ofReal_ne_top, one_smul]
      calc
        ENNReal.ofReal w₀ • Γ₀ + ENNReal.ofReal w₂ • P_out
            ≤ ν.restrict B_outᶜ + ν.restrict B_out := add_le_add h1 h2.le
        _ = ν := Measure.restrict_compl_add_restrict hB_out
    have hw_sum_le : w₀ + w₂ ≤ 1 := by
      have h_univ := h_meas_le Set.univ
      simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_add hw₀_pos.le hw₂_pos.le] at h_univ
      exact ENNReal.ofReal_le_one.mp h_univ
    have hw_sum_pos : 0 < w₀ + w₂ := add_pos hw₀_pos hw₂_pos
    let c_mix : ℝ := w₂ / (w₀ + w₂)
    have hc_mix_nn : 0 ≤ c_mix := div_nonneg hw₂_pos.le hw_sum_pos.le
    have hc_mix_le1 : c_mix ≤ 1 := (div_le_one hw_sum_pos).mpr (by linarith)
    have h_pointwise_A : ∀ A : Matrix (Fin m) (Fin n) ℝ,
        w₀ * ∫ w, posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) A w
          ((2 * c + 1) * η) ∂μW ≤
          1 - tvDistHalf (Γ₀.bind (gaussianMeasKernel A σ))
            (P_out.bind (gaussianMeasKernel A σ)) := by
      intro A
      let p₀ := mixtureMeasDensity Γ₀ σ A
      let p₂ := mixtureMeasDensity P_out σ A
      let pν := mixtureMeasDensity ν σ A
      have h_dens_le : ∀ y : EuclideanSpace ℝ (Fin m),
          w₀ * p₀ y + w₂ * p₂ y ≤ pν y := by
        intro y
        have hfin1 : IsFiniteMeasure (ENNReal.ofReal w₀ • Γ₀) := isFiniteMeasure_ofReal_smul _ _
        have hfin2 : IsFiniteMeasure (ENNReal.ofReal w₂ • P_out) :=
          isFiniteMeasure_ofReal_smul _ _
        have h1 : Integrable (fun x =>
            TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
              ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y)
            (ENNReal.ofReal w₀ • Γ₀) := integrable_gaussianPDF_x_on_finite hm hσ _ A y
        have h2 : Integrable (fun x =>
            TauCeti.Probability.multivariateGaussianPDFReal (Matrix.toEuclideanLin A x)
              ((σ ^ 2 / (m : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) y)
            (ENNReal.ofReal w₂ • P_out) := integrable_gaussianPDF_x_on_finite hm hσ _ A y
        have h3 := integrable_gaussianPDF_x_on_finite hm hσ ν A y
        have hmono := integral_mono_measure_of_nonneg h_meas_le
          (fun x => TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)
          (h1.add_measure h2) h3
        rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
          ENNReal.toReal_ofReal hw₀_pos.le, ENNReal.toReal_ofReal hw₂_pos.le, smul_eq_mul,
          smul_eq_mul] at hmono
        simpa only [p₀, p₂, pν, mixtureMeasDensity_apply] using hmono
      have hp₀_nn : ∀ y, 0 ≤ p₀ y := fun y => mixtureMeasDensity_nonneg Γ₀ σ A y
      have hp₂_nn : ∀ y, 0 ≤ p₂ y := fun y => mixtureMeasDensity_nonneg P_out σ A y
      have h_K_meas_y : Measurable (fun y : EuclideanSpace ℝ (Fin m) =>
          (gaussianPosteriorKernel hm hσ ν (A, y)).real B_out) := by
        let K' : Kernel (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)) :=
          (gaussianPosteriorKernel hm hσ ν).comap (Prod.mk A) measurable_prodMk_left
        exact (K'.measurable_coe hB_out).ennreal_toReal
      have hp₀_meas : Measurable p₀ :=
        ((stronglyMeasurable_mixtureMeasDensity_uncurry Γ₀ σ).comp_measurable
          (measurable_const.prodMk measurable_id)).measurable
      have hp₂_meas : Measurable p₂ :=
        ((stronglyMeasurable_mixtureMeasDensity_uncurry P_out σ).comp_measurable
          (measurable_const.prodMk measurable_id)).measurable
      have hint_p₀ := integrable_mixtureMeasDensity hm hσ Γ₀ A
      have hint_p₂ := integrable_mixtureMeasDensity hm hσ P_out A
      have hint_lhs_y : Integrable (fun y =>
          w₀ * ((gaussianPosteriorKernel hm hσ ν (A, y)).real B_out * p₀ y)) volume := by
        refine (hint_p₀.const_mul w₀).mono
          ((h_K_meas_y.mul hp₀_meas).const_mul w₀).aestronglyMeasurable
          (ae_of_all _ fun y => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg hw₀_pos.le (mul_nonneg measureReal_nonneg (hp₀_nn y))),
          Real.norm_of_nonneg (mul_nonneg hw₀_pos.le (hp₀_nn y))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (hp₀_nn y) measureReal_le_one) hw₀_pos.le
      have hint_rhs_y : Integrable (fun y =>
          (w₀ + w₂) * ((1 - c_mix) * p₀ y * posteriorBernoulliProb c_mix p₀ p₂ y)) volume := by
        refine (hint_p₀.const_mul w₀).mono ?_ (ae_of_all _ fun y => ?_)
        · have hm_ber : Measurable (posteriorBernoulliProb c_mix p₀ p₂) := by
            simp only [posteriorBernoulliProb_def]
            refine Measurable.ite (measurableSet_eq_fun ((hp₀_meas.const_mul _).add
              (hp₂_meas.const_mul _)) measurable_const) measurable_const
              ((hp₂_meas.const_mul _).div ((hp₀_meas.const_mul _).add (hp₂_meas.const_mul _)))
          exact ((((hp₀_meas.const_mul _).mul hm_ber)).const_mul _).aestronglyMeasurable
        · have h1c_nn : 0 ≤ 1 - c_mix := sub_nonneg.mpr hc_mix_le1
          have hber_nn : 0 ≤ posteriorBernoulliProb c_mix p₀ p₂ y := by
            rw [posteriorBernoulliProb_apply]
            split_ifs
            · exact le_rfl
            · exact div_nonneg (mul_nonneg hc_mix_nn (hp₂_nn y))
                (add_nonneg (mul_nonneg h1c_nn (hp₀_nn y)) (mul_nonneg hc_mix_nn (hp₂_nn y)))
          have hber_le1 : posteriorBernoulliProb c_mix p₀ p₂ y ≤ 1 := by
            rw [posteriorBernoulliProb_apply]
            split_ifs with hz
            · exact zero_le_one
            · have hden_pos : 0 < (1 - c_mix) * p₀ y + c_mix * p₂ y :=
                lt_of_le_of_ne (add_nonneg (mul_nonneg h1c_nn (hp₀_nn y))
                  (mul_nonneg hc_mix_nn (hp₂_nn y))) (Ne.symm hz)
              rw [div_le_one hden_pos]
              linarith [mul_nonneg h1c_nn (hp₀_nn y)]
          have hw_eq : (w₀ + w₂) * (1 - c_mix) = w₀ := by
            dsimp only [c_mix]
            field_simp [hw_sum_pos.ne']
            ring
          rw [Real.norm_of_nonneg (mul_nonneg hw_sum_pos.le
              (mul_nonneg (mul_nonneg h1c_nn (hp₀_nn y)) hber_nn)),
            Real.norm_of_nonneg (mul_nonneg hw₀_pos.le (hp₀_nn y))]
          calc
            (w₀ + w₂) * ((1 - c_mix) * p₀ y * posteriorBernoulliProb c_mix p₀ p₂ y)
                = ((w₀ + w₂) * (1 - c_mix)) * p₀ y * posteriorBernoulliProb c_mix p₀ p₂ y := by
                  ring
            _ = w₀ * p₀ y * posteriorBernoulliProb c_mix p₀ p₂ y := by rw [hw_eq]
            _ ≤ w₀ * p₀ y * 1 :=
                mul_le_mul_of_nonneg_left hber_le1 (mul_nonneg hw₀_pos.le (hp₀_nn y))
            _ = w₀ * p₀ y := mul_one _
      have h_y_mono : ∫ y, w₀ * ((gaussianPosteriorKernel hm hσ ν (A, y)).real B_out * p₀ y)
            ∂volume ≤
          ∫ y, (w₀ + w₂) * ((1 - c_mix) * p₀ y * posteriorBernoulliProb c_mix p₀ p₂ y) ∂volume := by
        refine integral_mono hint_lhs_y hint_rhs_y fun y => ?_
        rw [posterior_ball_out_real_eq hm hσ ν hB_out hw₂_pos rfl A y]
        have hden_pos : 0 < pν y := mixtureMeasDensity_pos hm hσ ν A y
        have hmix_pos : 0 < w₀ * p₀ y + w₂ * p₂ y := by
          rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hw₀_pos.le (hp₀_nn y))
              (mul_nonneg hw₂_pos.le (hp₂_nn y))) with hz | hpos
          · have h1c : (1 - c_mix) * p₀ y + c_mix * p₂ y = 0 := by
              dsimp only [c_mix]
              field_simp [hw_sum_pos.ne']
              linarith
            exfalso
            have hp₀0 : p₀ y = 0 := by nlinarith [hp₀_nn y, hp₂_nn y]
            exact (mixtureMeasDensity_pos hm hσ Γ₀ A y).ne' hp₀0
          · exact hpos
        have h_eq_ber : (w₀ + w₂) * ((1 - c_mix) * p₀ y * posteriorBernoulliProb c_mix p₀ p₂ y) =
            w₀ * ((w₂ * p₂ y) / (w₀ * p₀ y + w₂ * p₂ y) * p₀ y) := by
          have hden_ne : (1 - c_mix) * p₀ y + c_mix * p₂ y ≠ 0 := by
            have heq : (1 - c_mix) * p₀ y + c_mix * p₂ y = (w₀ * p₀ y + w₂ * p₂ y) / (w₀ + w₂) := by
              dsimp only [c_mix]; field_simp [hw_sum_pos.ne']; ring
            rw [heq]
            exact (div_pos hmix_pos hw_sum_pos).ne'
          rw [posteriorBernoulliProb_apply]
          split_ifs with hzero
          · exact absurd hzero hden_ne
          · dsimp only [c_mix]
            field_simp [hw_sum_pos.ne', hmix_pos.ne']
            ring
        rw [h_eq_ber]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (hp₀_nn y)) hw₀_pos.le
        exact div_le_div_of_nonneg_left (mul_nonneg hw₂_pos.le (hp₂_nn y)) hmix_pos (h_dens_le y)
      have h_ber := bernoulli_mixture_posterior_error_le hc_mix_nn hc_mix_le1 hp₀_meas hp₂_meas
        hp₀_nn hp₂_nn hint_p₀ hint_p₂
        (integral_mixtureMeasDensity_eq_one hm hσ Γ₀ A)
        (integral_mixtureMeasDensity_eq_one hm hσ P_out A)
      rw [← bind_gaussianMeasKernel_eq_withDensity hm hσ Γ₀ A,
        ← bind_gaussianMeasKernel_eq_withDensity hm hσ P_out A] at h_ber
      have h1 : w₀ * ∫ w, posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) A w
            ((2 * c + 1) * η) ∂μW ≤
          (w₀ + w₂) * (1 - tvDistHalf (Γ₀.bind (gaussianMeasKernel A σ))
            (P_out.bind (gaussianMeasKernel A σ))) := by
        calc
          w₀ * ∫ w, posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) A w
              ((2 * c + 1) * η) ∂μW
              ≤ w₀ * ∫ y, (gaussianPosteriorKernel hm hσ ν (A, y)).real B_out * p₀ y ∂volume :=
                mul_le_mul_of_nonneg_left (integral_w_posteriorFailureProbAt_le_y hm hσ xTilde Γ₀
                  hΓ_ae hB_out h_sub (gaussianPosteriorKernel hm hσ ν) A) hw₀_pos.le
          _ = ∫ y, w₀ * ((gaussianPosteriorKernel hm hσ ν (A, y)).real B_out * p₀ y) ∂volume :=
              (integral_const_mul _ _).symm
          _ ≤ ∫ y, (w₀ + w₂) * ((1 - c_mix) * p₀ y * posteriorBernoulliProb c_mix p₀ p₂ y)
                ∂volume := h_y_mono
          _ = (w₀ + w₂) * ∫ y, (1 - c_mix) * p₀ y * posteriorBernoulliProb c_mix p₀ p₂ y
                ∂volume := integral_const_mul _ _
          _ ≤ (w₀ + w₂) * (1 - tvDistHalf (Γ₀.bind (gaussianMeasKernel A σ))
                (P_out.bind (gaussianMeasKernel A σ))) :=
              mul_le_mul_of_nonneg_left h_ber hw_sum_pos.le
      have h_tv_le1 : tvDistHalf (Γ₀.bind (gaussianMeasKernel A σ))
          (P_out.bind (gaussianMeasKernel A σ)) ≤ 1 := by
        have : IsProbabilityMeasure (Γ₀.bind (gaussianMeasKernel A σ)) :=
          MeasureTheory.isProbabilityMeasure_bind (gaussianMeasKernel A σ).aemeasurable
            (ae_of_all _ fun _ => inferInstance)
        have : IsProbabilityMeasure (P_out.bind (gaussianMeasKernel A σ)) :=
          MeasureTheory.isProbabilityMeasure_bind (gaussianMeasKernel A σ).aemeasurable
            (ae_of_all _ fun _ => inferInstance)
        exact tvDistHalf_le_one _ _
      exact h1.trans (mul_le_of_le_one_left (sub_nonneg.mpr h_tv_le1) hw_sum_le)
    have hint_fail := integrable_posteriorFailureProbAt (m := m) (n := n) σ Γ₀
      (gaussianPosteriorKernel hm hσ ν) ((2 * c + 1) * η)
    have hint_tv := integrable_tvDistHalf_bind_gaussian hm hσ Γ₀ P_out
    have h_sep := gaussian_measurement_tv_separation hm xTilde hη_pos.le hσ hc Γ₀ P_out
      hΓ_ae hP_out_ae
    have h_int_A : w₀ * ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) p.1 p.2 ((2 * c + 1) * η)
          ∂(μA.prod μW) ≤
        4 * Real.exp (-((m : ℝ) / 2) * Real.log (c / (4 * Real.exp 2))) := by
      rw [integral_prod _ hint_fail, ← integral_const_mul]
      calc
        ∫ A, w₀ * ∫ w, posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) A w
            ((2 * c + 1) * η) ∂μW ∂μA
            ≤ ∫ A, (1 - tvDistHalf (Γ₀.bind (gaussianMeasKernel A σ))
                (P_out.bind (gaussianMeasKernel A σ))) ∂μA :=
              integral_mono (hint_fail.integral_prod_left.const_mul w₀)
                ((integrable_const 1).sub hint_tv) h_pointwise_A
        _ = 1 - ∫ A, tvDistHalf (Γ₀.bind (gaussianMeasKernel A σ))
                (P_out.bind (gaussianMeasKernel A σ)) ∂μA := by
              rw [integral_sub (integrable_const 1) hint_tv]
              simp [μA, probReal_univ]
        _ ≤ 4 * Real.exp (-((m : ℝ) / 2) * Real.log (c / (4 * Real.exp 2))) := by linarith
    have hdiv : q * ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) p.1 p.2 ((2 * c + 1) * η)
          ∂(μA.prod μW) =
        (w₀ * ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
          posteriorFailureProbAt Γ₀ (gaussianPosteriorKernel hm hσ ν) p.1 p.2 ((2 * c + 1) * η)
          ∂(μA.prod μW)) / (1 - α) := by
      dsimp only [w₀]
      field_simp [h1α_pos.ne']
    rw [hdiv, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h_int_A h1α_pos.le

end Papers.arxiv_2108_01368

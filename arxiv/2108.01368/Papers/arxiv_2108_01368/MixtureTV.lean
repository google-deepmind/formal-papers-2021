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

public import Papers.arxiv_2108_01368.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Mixture Posterior Error and Gaussian Quadratic-Form Tail Bounds

This module formalizes Appendix B.1 (`\label{lemma: ajil1}`) and the Gaussian $\chi^2_m$ tail
and linear-projection identities used in Appendix B.1 of Jalal et al. (`arXiv:2108.01368v2`):

* `posteriorBernoulliProb`, `bernoulli_mixture_posterior_error_le`, and
  `bernoulli_mixture_posterior_error_le_general` (Lemma B.2): for a mixture
  `(1 - c) H₀ + c H₁` with `c ∈ [0, 1]`, the false-positive posterior probability
  `Pr[z* = 0, ẑ = 1]` is bounded above by `1 - TV(H₀, H₁)`.
* `gaussianReal_sq_mgf`, `stdGaussian_exp_mul_norm_sq_mgf`, `stdGaussian_norm_sq_upper_tail`,
  and `stdGaussian_norm_sq_lower_tail`: exact moment generating function and two-sided
  Chernoff bounds for `‖g‖^2` when `g ~ N(0, I_m)`.
* `gaussianMatrix_mulVec_law`: for `A` with i.i.d. `N(0, 1 / M)` entries and fixed
  `v ∈ ℝ^N`, `A v ~ N(0, (‖v‖^2 / M) I_M)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2108_01368

/-! ### Lemma B.2: Bernoulli Mixture Posterior Error Bound -/

/-- Posterior Bernoulli parameter `ĉ_y = c h₁(y) / ((1 - c) h₀(y) + c h₁(y))` for a two-component
mixture `(1 - c) H₀ + c H₁` (Appendix B.1, Lemma B.2, `\label{lemma: ajil1}`). -/
@[expose]
def posteriorBernoulliProb {α : Type*} (c : ℝ) (h₀ h₁ : α → ℝ) (y : α) : ℝ :=
  if (1 - c) * h₀ y + c * h₁ y = 0 then 0 else (c * h₁ y) / ((1 - c) * h₀ y + c * h₁ y)

theorem posteriorBernoulliProb_def {α : Type*} (c : ℝ) (h₀ h₁ : α → ℝ) :
    posteriorBernoulliProb c h₀ h₁ =
      fun y => if (1 - c) * h₀ y + c * h₁ y = 0 then 0
        else (c * h₁ y) / ((1 - c) * h₀ y + c * h₁ y) := rfl

@[simp]
theorem posteriorBernoulliProb_apply {α : Type*} (c : ℝ) (h₀ h₁ : α → ℝ) (y : α) :
    posteriorBernoulliProb c h₀ h₁ y =
      if (1 - c) * h₀ y + c * h₁ y = 0 then 0
        else (c * h₁ y) / ((1 - c) * h₀ y + c * h₁ y) := rfl

private lemma pointwise_posterior_error_nonneg {c a b : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (1 - c) * a *
      (if (1 - c) * a + c * b = 0 then 0 else (c * b) / ((1 - c) * a + c * b)) := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  split_ifs with h0
  · simp
  · positivity

private lemma pointwise_posterior_error_le_min {c a b : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (1 - c) * a *
      (if (1 - c) * a + c * b = 0 then 0 else (c * b) / ((1 - c) * a + c * b)) ≤ min a b := by
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hmin_nn : 0 ≤ min a b := le_min ha hb
  split_ifs with h0
  · simpa using hmin_nn
  · have hden_nn : 0 ≤ (1 - c) * a + c * b := by positivity
    have hden_pos : 0 < (1 - c) * a + c * b := lt_of_le_of_ne hden_nn (Ne.symm h0)
    rw [← mul_div_assoc, div_le_iff₀ hden_pos]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]
      have h1 : (1 - c) * a * (c * b) ≤ a * (c * b) := by
        have hcb : 0 ≤ a * (c * b) := by positivity
        nlinarith
      have h2 : 0 ≤ a * ((1 - c) * a) := by positivity
      linarith
    · rw [min_eq_right hba]
      have h1 : (1 - c) * a * (c * b) ≤ (1 - c) * a * b := by
        have hcab : 0 ≤ (1 - c) * a * b := by positivity
        nlinarith
      have h2 : 0 ≤ b * (c * b) := by positivity
      linarith

private lemma min_eq_half_add_sub_abs (a b : ℝ) :
    min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    ring
  · rw [min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    ring

private lemma isFiniteMeasure_withDensity_ofReal_of_integrable {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {h : α → ℝ} (hnn : ∀ y, 0 ≤ h y) (hint : Integrable h ρ) :
    IsFiniteMeasure (ρ.withDensity fun y => ENNReal.ofReal (h y)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have heq : (fun x => ENNReal.ofReal (h x)) = fun x => ‖h x‖ₑ := by
    ext x
    rw [← ofReal_norm, Real.norm_of_nonneg (hnn x)]
  rw [heq]
  exact hint.2

private lemma withDensity_ofReal_real_apply {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {h : α → ℝ} (hnn : ∀ y, 0 ≤ h y) (hint : Integrable h ρ)
    {s : Set α} (hs : MeasurableSet s) :
    (ρ.withDensity fun y => ENNReal.ofReal (h y)).real s = ∫ y in s, h y ∂ρ := by
  rw [Measure.real, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint.restrict (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn)]

private lemma tvDist_withDensity_ofReal_eq_integral_abs {α : Type*} [MeasurableSpace α]
    {ρ : Measure α} {h₀ h₁ : α → ℝ} (hm₀ : Measurable h₀) (hm₁ : Measurable h₁)
    (hnn₀ : ∀ y, 0 ≤ h₀ y) (hnn₁ : ∀ y, 0 ≤ h₁ y)
    (hint₀ : Integrable h₀ ρ) (hint₁ : Integrable h₁ ρ) :
    MeasureTheory.tvDist
      (ρ.withDensity fun y => ENNReal.ofReal (h₀ y))
      (ρ.withDensity fun y => ENNReal.ofReal (h₁ y)) =
      ∫ y, |h₀ y - h₁ y| ∂ρ := by
  let H₀ := ρ.withDensity fun y => ENNReal.ofReal (h₀ y)
  let H₁ := ρ.withDensity fun y => ENNReal.ofReal (h₁ y)
  have : IsFiniteMeasure H₀ := isFiniteMeasure_withDensity_ofReal_of_integrable hnn₀ hint₀
  have : IsFiniteMeasure H₁ := isFiniteMeasure_withDensity_ofReal_of_integrable hnn₁ hint₁
  let s : Set α := {y | h₀ y ≤ h₁ y}
  have hs : MeasurableSet s := measurableSet_le hm₀ hm₁
  have hHahn : IsHahnDecomposition H₀ H₁ s := by
    refine ⟨hs, ?_, ?_⟩
    · rw [Measure.le_iff]
      intro t ht
      simp only [H₀, H₁, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs)]
      refine setLIntegral_mono' (ht.inter hs) fun y hy => ?_
      exact ENNReal.ofReal_le_ofReal hy.2
    · rw [Measure.le_iff]
      intro t ht
      simp only [H₀, H₁, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs.compl)]
      refine setLIntegral_mono' (ht.inter hs.compl) fun y hy => ?_
      exact ENNReal.ofReal_le_ofReal (le_of_not_ge hy.2)
  rw [hHahn.tvDist_eq,
    withDensity_ofReal_real_apply hnn₁ hint₁ hs,
    withDensity_ofReal_real_apply hnn₀ hint₀ hs,
    withDensity_ofReal_real_apply hnn₀ hint₀ hs.compl,
    withDensity_ofReal_real_apply hnn₁ hint₁ hs.compl,
    ← integral_sub hint₁.integrableOn hint₀.integrableOn,
    ← integral_sub hint₀.integrableOn hint₁.integrableOn]
  have h1 : ∫ y in s, (h₁ y - h₀ y) ∂ρ = ∫ y in s, |h₀ y - h₁ y| ∂ρ := by
    refine setIntegral_congr_fun hs fun y hy => ?_
    rw [abs_of_nonpos (sub_nonpos.mpr hy), neg_sub]
  have h2 : ∫ y in sᶜ, (h₀ y - h₁ y) ∂ρ = ∫ y in sᶜ, |h₀ y - h₁ y| ∂ρ := by
    refine setIntegral_congr_fun hs.compl fun y hy => ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hy))]
  rw [h1, h2]
  exact integral_add_compl hs (hint₀.sub hint₁).abs

/-- Lemma B.2 (`\label{lemma: ajil1}`, density form): for `c ∈ [0, 1]` and two distributions
`H₀ = h₀ ρ`, `H₁ = h₁ ρ` with densities `h₀, h₁` relative to `ρ`, the posterior false-positive
error satisfies `∫ (1 - c) h₀(y) ĉ_y dρ(y) ≤ 1 - TV(H₀, H₁)`. -/
theorem bernoulli_mixture_posterior_error_le {α : Type*} [MeasurableSpace α]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {ρ : Measure α}
    {h₀ h₁ : α → ℝ} (hm₀ : Measurable h₀) (hm₁ : Measurable h₁)
    (hnn₀ : ∀ y, 0 ≤ h₀ y) (hnn₁ : ∀ y, 0 ≤ h₁ y)
    (hint₀ : Integrable h₀ ρ) (hint₁ : Integrable h₁ ρ)
    (hone₀ : ∫ y, h₀ y ∂ρ = 1) (hone₁ : ∫ y, h₁ y ∂ρ = 1) :
    ∫ y, (1 - c) * h₀ y * posteriorBernoulliProb c h₀ h₁ y ∂ρ ≤
      1 - tvDistHalf (ρ.withDensity fun y => ENNReal.ofReal (h₀ y))
        (ρ.withDensity fun y => ENNReal.ofReal (h₁ y)) := by
  have hint_min : Integrable (fun y => min (h₀ y) (h₁ y)) ρ := by
    have heq : (fun y => min (h₀ y) (h₁ y)) = fun y => (h₀ y + h₁ y - |h₀ y - h₁ y|) / 2 := by
      ext y; exact min_eq_half_add_sub_abs (h₀ y) (h₁ y)
    rw [heq]
    exact ((hint₀.add hint₁).sub (hint₀.sub hint₁).abs).div_const 2
  calc
    ∫ y, (1 - c) * h₀ y * posteriorBernoulliProb c h₀ h₁ y ∂ρ
    _ ≤ ∫ y, min (h₀ y) (h₁ y) ∂ρ := by
      refine integral_mono_of_nonneg ?_ hint_min ?_
      · exact ae_of_all _ fun y => pointwise_posterior_error_nonneg hc0 hc1 (hnn₀ y) (hnn₁ y)
      · exact ae_of_all _ fun y => pointwise_posterior_error_le_min hc0 hc1 (hnn₀ y) (hnn₁ y)
    _ = ∫ y, (h₀ y + h₁ y - |h₀ y - h₁ y|) / 2 ∂ρ := by
      congr with y
      exact min_eq_half_add_sub_abs (h₀ y) (h₁ y)
    _ = ((∫ y, h₀ y ∂ρ) + (∫ y, h₁ y ∂ρ) - ∫ y, |h₀ y - h₁ y| ∂ρ) / 2 := by
      rw [integral_div]
      congr 1
      have hsub := integral_sub (hint₀.add hint₁) (hint₀.sub hint₁).abs
      have hadd := integral_add hint₀ hint₁
      dsimp only [Pi.add_apply, Pi.sub_apply] at hsub hadd
      linarith
    _ = 1 - tvDistHalf (ρ.withDensity fun y => ENNReal.ofReal (h₀ y))
          (ρ.withDensity fun y => ENNReal.ofReal (h₁ y)) := by
      rw [hone₀, hone₁, tvDistHalf_def,
        tvDist_withDensity_ofReal_eq_integral_abs hm₀ hm₁ hnn₀ hnn₁ hint₀ hint₁]
      ring

/-- Lemma B.2 (`\label{lemma: ajil1}`, general probability-measure form): for arbitrary
probability measures `H₀, H₁` on `α`, using the dominating measure `ρ = H₀ + H₁` and the
Radon-Nikodym derivatives `hᵢ = dHᵢ/d(H₀ + H₁)`, the posterior false-positive error satisfies
`∫ (1 - c) h₀(y) ĉ_y d(H₀ + H₁)(y) ≤ 1 - TV(H₀, H₁)`. -/
theorem bernoulli_mixture_posterior_error_le_general {α : Type*} [MeasurableSpace α]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (H₀ H₁ : Measure α) [IsProbabilityMeasure H₀] [IsProbabilityMeasure H₁] :
    ∫ y, (1 - c) * (H₀.rnDeriv (H₀ + H₁) y).toReal *
      posteriorBernoulliProb c
        (fun z => (H₀.rnDeriv (H₀ + H₁) z).toReal)
        (fun z => (H₁.rnDeriv (H₀ + H₁) z).toReal) y ∂(H₀ + H₁) ≤
      1 - tvDistHalf H₀ H₁ := by
  let ρ : Measure α := H₀ + H₁
  have hH₀ρ : H₀ ≪ ρ := (Measure.le_add_right le_rfl).absolutelyContinuous
  have hH₁ρ : H₁ ≪ ρ := (Measure.le_add_left le_rfl).absolutelyContinuous
  let h₀ : α → ℝ := fun y => (H₀.rnDeriv ρ y).toReal
  let h₁ : α → ℝ := fun y => (H₁.rnDeriv ρ y).toReal
  have hw₀ : ρ.withDensity (fun y => ENNReal.ofReal (h₀ y)) = H₀ := by
    calc
      ρ.withDensity (fun y => ENNReal.ofReal (h₀ y))
      _ = ρ.withDensity (H₀.rnDeriv ρ) := by
        refine withDensity_congr_ae ?_
        filter_upwards [H₀.rnDeriv_lt_top ρ] with y hy
        exact ENNReal.ofReal_toReal hy.ne
      _ = H₀ := H₀.withDensity_rnDeriv_eq ρ hH₀ρ
  have hw₁ : ρ.withDensity (fun y => ENNReal.ofReal (h₁ y)) = H₁ := by
    calc
      ρ.withDensity (fun y => ENNReal.ofReal (h₁ y))
      _ = ρ.withDensity (H₁.rnDeriv ρ) := by
        refine withDensity_congr_ae ?_
        filter_upwards [H₁.rnDeriv_lt_top ρ] with y hy
        exact ENNReal.ofReal_toReal hy.ne
      _ = H₁ := H₁.withDensity_rnDeriv_eq ρ hH₁ρ
  have hone₀ : ∫ y, h₀ y ∂ρ = 1 := by
    rw [Measure.integral_toReal_rnDeriv hH₀ρ, probReal_univ]
  have hone₁ : ∫ y, h₁ y ∂ρ = 1 := by
    rw [Measure.integral_toReal_rnDeriv hH₁ρ, probReal_univ]
  have hmain := bernoulli_mixture_posterior_error_le hc0 hc1
    (H₀.measurable_rnDeriv ρ).ennreal_toReal (H₁.measurable_rnDeriv ρ).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
    Measure.integrable_toReal_rnDeriv Measure.integrable_toReal_rnDeriv
    hone₀ hone₁
  rwa [hw₀, hw₁] at hmain

/-! ### Gaussian $\chi^2_m$ Moment Generating Function and Tail Bounds -/

private lemma integrable_exp_mul_sq_gaussianReal {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun x => Real.exp (s * x ^ 2)) (ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hfun : (fun x => Real.exp (s * x ^ 2) * (gaussianPDF 0 1 x).toReal) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * s) / 2) * x ^ 2) := by
    ext x
    simp only [toReal_gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_comm, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun]
  exact (integrable_exp_neg_mul_sq (by linarith)).const_mul _

/-- Moment generating function of `X^2` for `X ~ N(0, 1)`:
`E[exp(s X^2)] = (1 - 2 s)^(-1/2)` for `s < 1 / 2`. -/
theorem gaussianReal_sq_mgf {s : ℝ} (hs : s < 1 / 2) :
    ∫ x, Real.exp (s * x ^ 2) ∂(ProbabilityTheory.gaussianReal 0 1) =
      (1 - 2 * s) ^ (-(1 : ℝ) / 2) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hfun : (fun x => gaussianPDFReal 0 1 x • Real.exp (s * x ^ 2)) =
      fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * s) / 2) * x ^ 2) := by
    ext x
    simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hfun, integral_const_mul, integral_gaussian ((1 - 2 * s) / 2)]
  have h12s : 0 < 1 - 2 * s := by linarith
  have hdiv : Real.pi / ((1 - 2 * s) / 2) = (2 * Real.pi) / (1 - 2 * s) := by
    field_simp [h12s.ne']
  rw [hdiv, Real.sqrt_div (by positivity), inv_mul_eq_div, div_div,
    mul_comm (Real.sqrt (1 - 2 * s)), ← div_div,
    div_self (Real.sqrt_ne_zero'.mpr (by positivity)), one_div, Real.sqrt_eq_rpow,
    ← Real.rpow_neg h12s.le]
  congr 1
  ring

private lemma integrable_exp_mul_norm_sq_stdGaussian (m : ℕ) {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin m) => Real.exp (s * ‖x‖ ^ 2))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))) := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  have hfun : ((fun x : EuclideanSpace ℝ (Fin m) => Real.exp (s * ‖x‖ ^ 2)) ∘ WithLp.toLp 2) =
      fun y : Fin m → ℝ => ∏ i : Fin m, Real.exp (s * (y i) ^ 2) := by
    ext y
    simp [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  rw [hfun]
  exact Integrable.fintype_prod fun _ => integrable_exp_mul_sq_gaussianReal hs

/-- Moment generating function of `‖g‖^2` for `g ~ N(0, I_m)`:
`E[exp(s ‖g‖^2)] = ((1 - 2 s)^(-1/2))^m` for `s < 1 / 2`. -/
theorem stdGaussian_exp_mul_norm_sq_mgf (m : ℕ) {s : ℝ} (hs : s < 1 / 2) :
    ∫ x, Real.exp (s * ‖x‖ ^ 2) ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))) =
      ((1 - 2 * s) ^ (-(1 : ℝ) / 2)) ^ m := by
  rw [← ProbabilityTheory.map_pi_eq_stdGaussian,
    integral_map (by fun_prop) (by fun_prop)]
  have hfun : (fun y : Fin m → ℝ => Real.exp (s * ‖WithLp.toLp 2 y‖ ^ 2)) =
      fun y => ∏ i : Fin m, Real.exp (s * (y i) ^ 2) := by
    ext y
    simp [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  rw [hfun, MeasureTheory.integral_fintype_prod_eq_pow (fun u => Real.exp (s * u ^ 2)),
    Fintype.card_fin, gaussianReal_sq_mgf hs]

/-- Upper $\chi^2_m$ tail bound for `g ~ N(0, I_m)`: for `t ≥ 1`,
`Pr[‖g‖^2 ≥ t m] ≤ (t exp(1 - t))^(m / 2)`. -/
theorem stdGaussian_norm_sq_upper_tail (m : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).real
        {x | t * (m : ℝ) ≤ ‖x‖ ^ 2} ≤
      (t * Real.exp (1 - t)) ^ ((m : ℝ) / 2) := by
  let μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))
  let s : ℝ := (1 - 1 / t) / 2
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hs_nn : 0 ≤ s := by
    have : 1 / t ≤ 1 := (div_le_one ht_pos).mpr ht
    dsimp only [s]
    linarith
  have h12s : 1 - 2 * s = 1 / t := by simp only [s]; ring
  have hs_lt : s < 1 / 2 := by
    have : 0 < 1 - 2 * s := by rw [h12s]; positivity
    linarith
  have hsub : {x : EuclideanSpace ℝ (Fin m) | t * (m : ℝ) ≤ ‖x‖ ^ 2} ⊆
      {x | Real.exp (s * (t * (m : ℝ))) ≤ Real.exp (s * ‖x‖ ^ 2)} := by
    intro x hx
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hs_nn)
  have hmarkov : Real.exp (s * (t * (m : ℝ))) * μ.real {x | t * (m : ℝ) ≤ ‖x‖ ^ 2} ≤
      ∫ x, Real.exp (s * ‖x‖ ^ 2) ∂μ := by
    calc
      Real.exp (s * (t * (m : ℝ))) * μ.real {x | t * (m : ℝ) ≤ ‖x‖ ^ 2}
      _ ≤ Real.exp (s * (t * (m : ℝ))) *
          μ.real {x | Real.exp (s * (t * (m : ℝ))) ≤ Real.exp (s * ‖x‖ ^ 2)} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
      _ ≤ ∫ x, Real.exp (s * ‖x‖ ^ 2) ∂μ :=
        mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun _ => Real.exp_nonneg _)
          (integrable_exp_mul_norm_sq_stdGaussian m hs_lt) _
  rw [stdGaussian_exp_mul_norm_sq_mgf m hs_lt, h12s] at hmarkov
  have hle : μ.real {x | t * (m : ℝ) ≤ ‖x‖ ^ 2} ≤
      Real.exp (-(s * (t * (m : ℝ)))) * ((1 / t) ^ (-(1 : ℝ) / 2)) ^ m := by
    have := mul_le_mul_of_nonneg_left hmarkov (Real.exp_nonneg (-(s * (t * (m : ℝ)))))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  refine hle.trans_eq ?_
  have hexp_eq : Real.exp (-(s * (t * (m : ℝ)))) = (Real.exp (1 - t)) ^ ((m : ℝ) / 2) := by
    rw [← Real.exp_mul]
    congr 1
    simp only [s]
    field_simp [ht_pos.ne']
    ring
  have hpow_eq : ((1 / t) ^ (-(1 : ℝ) / 2)) ^ m = t ^ ((m : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow ht_pos.le, ← Real.rpow_neg_one, ← Real.rpow_mul ht_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    congr 1
    ring
  rw [hexp_eq, hpow_eq, mul_comm, ← Real.mul_rpow ht_pos.le (Real.exp_nonneg _)]

/-- Lower $\chi^2_m$ tail bound for `g ~ N(0, I_m)`: for `c ≥ 1`,
`Pr[‖g‖^2 ≤ m / c] ≤ (exp(1 - 1 / c) / c)^(m / 2)`. -/
theorem stdGaussian_norm_sq_lower_tail (m : ℕ) {c : ℝ} (hc : 1 ≤ c) :
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))).real
        {x | ‖x‖ ^ 2 ≤ (m : ℝ) / c} ≤
      (Real.exp (1 - 1 / c) / c) ^ ((m : ℝ) / 2) := by
  let μ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin m))
  let s : ℝ := -(c - 1) / 2
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have h12s : 1 - 2 * s = c := by simp only [s]; ring
  have hs_lt : s < 1 / 2 := by
    have : 0 < 1 - 2 * s := by rw [h12s]; positivity
    linarith
  have hsub : {x : EuclideanSpace ℝ (Fin m) | ‖x‖ ^ 2 ≤ (m : ℝ) / c} ⊆
      {x | Real.exp (s * ((m : ℝ) / c)) ≤ Real.exp (s * ‖x‖ ^ 2)} := by
    intro x hx
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ (c - 1) / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hx this
    simp only [s]
    linarith
  have hmarkov : Real.exp (s * ((m : ℝ) / c)) * μ.real {x | ‖x‖ ^ 2 ≤ (m : ℝ) / c} ≤
      ∫ x, Real.exp (s * ‖x‖ ^ 2) ∂μ := by
    calc
      Real.exp (s * ((m : ℝ) / c)) * μ.real {x | ‖x‖ ^ 2 ≤ (m : ℝ) / c}
      _ ≤ Real.exp (s * ((m : ℝ) / c)) *
          μ.real {x | Real.exp (s * ((m : ℝ) / c)) ≤ Real.exp (s * ‖x‖ ^ 2)} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_nonneg _)
      _ ≤ ∫ x, Real.exp (s * ‖x‖ ^ 2) ∂μ :=
        mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun _ => Real.exp_nonneg _)
          (integrable_exp_mul_norm_sq_stdGaussian m hs_lt) _
  rw [stdGaussian_exp_mul_norm_sq_mgf m hs_lt, h12s] at hmarkov
  have hle : μ.real {x | ‖x‖ ^ 2 ≤ (m : ℝ) / c} ≤
      Real.exp (-(s * ((m : ℝ) / c))) * (c ^ (-(1 : ℝ) / 2)) ^ m := by
    have := mul_le_mul_of_nonneg_left hmarkov (Real.exp_nonneg (-(s * ((m : ℝ) / c))))
    rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
  refine hle.trans_eq ?_
  have hexp_eq : Real.exp (-(s * ((m : ℝ) / c))) = (Real.exp (1 - 1 / c)) ^ ((m : ℝ) / 2) := by
    rw [← Real.exp_mul]
    congr 1
    simp only [s]
    field_simp [hc_pos.ne']
  have hpow_eq : (c ^ (-(1 : ℝ) / 2)) ^ m = (c⁻¹) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le,
      show (-(1 : ℝ) / 2) * (m : ℝ) = -((m : ℝ) / 2) by ring,
      Real.rpow_neg hc_pos.le]
    exact (Real.inv_rpow hc_pos.le ((m : ℝ) / 2)).symm
  rw [hexp_eq, hpow_eq,
    ← Real.mul_rpow (Real.exp_nonneg _) (inv_nonneg.mpr hc_pos.le), ← div_eq_mul_inv]

/-! ### Gaussian Matrix Linear Projection Law -/

/-- For an `M × N` matrix `A` with i.i.d. `N(0, 1 / M)` entries (`M ≥ 1`) and any fixed vector
`v ∈ ℝ^N`, the random vector `A v` is distributed as `N(0, (‖v‖^2 / M) I_M)`. -/
theorem piGaussianMatrix_mulVec_law {M N : ℕ} (hM : 1 ≤ M)
    (v : EuclideanSpace ℝ (Fin N)) :
    ((Measure.pi fun _ : Fin M × Fin N =>
        ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 / (M : ℝ)))).map
        (fun f : Fin M × Fin N → ℝ => Matrix.of fun i j => f (i, j))).map
      (fun A => Matrix.toEuclideanLin A v) =
      ProbabilityTheory.multivariateGaussian 0
        ((‖v‖ ^ 2 / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  have hm_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let v₀ : ℝ≥0 := Real.toNNReal (1 / (M : ℝ))
  let S : Matrix (Fin M) (Fin M) ℝ := (‖v‖ ^ 2 / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ)
  have hS : S.PosSemidef := Matrix.PosSemidef.one.smul (div_nonneg (sq_nonneg _) hm_pos.le)
  let evalV : Matrix (Fin M) (Fin N) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
    { toFun := fun A => Matrix.toEuclideanLin A v
      map_add' := fun A B => by simp [map_add]
      map_smul' := fun r A => by simp [map_smul] }
  have hlin_meas : Measurable (fun A : Matrix (Fin M) (Fin N) ℝ => Matrix.toEuclideanLin A v) :=
    evalV.continuous_of_finiteDimensional.measurable
  let mkMat : (Fin M × Fin N → ℝ) → Matrix (Fin M) (Fin N) ℝ :=
    fun f => Matrix.of fun i j => f (i, j)
  have hmkMat_meas : Measurable mkMat :=
    measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have : IsProbabilityMeasure
      (((Measure.pi fun _ : Fin M × Fin N =>
          ProbabilityTheory.gaussianReal 0 v₀).map mkMat).map
        (fun A => Matrix.toEuclideanLin A v)) :=
    ⟨by
      rw [Measure.map_apply hlin_meas MeasurableSet.univ,
        Measure.map_apply hmkMat_meas (hlin_meas MeasurableSet.univ),
        Set.preimage_univ, Set.preimage_univ, Measure.pi_univ]
      exact Finset.prod_eq_one fun _ _ => measure_univ⟩
  apply Measure.ext_of_charFun
  ext t
  rw [ProbabilityTheory.charFun_multivariateGaussian hS t]
  rw [charFun_apply, integral_map hlin_meas.aemeasurable (by fun_prop),
    integral_map hmkMat_meas.aemeasurable (by fun_prop)]
  have hinner : ∀ f : Fin M × Fin N → ℝ,
      ⟪Matrix.toEuclideanLin (mkMat f) v, t⟫ =
        ∑ p : Fin M × Fin N, (t p.1 * v p.2) * f p := by
    intro f
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      mkMat, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hprod_fn : (fun f : Fin M × Fin N → ℝ =>
      Complex.exp ((⟪Matrix.toEuclideanLin (mkMat f) v, t⟫ : ℂ) * Complex.I)) =
      fun f => ∏ p : Fin M × Fin N,
        Complex.exp (((t p.1 * v p.2) * f p : ℝ) * Complex.I) := by
    ext f
    rw [hinner f, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [hprod_fn, MeasureTheory.integral_fintype_prod_eq_prod
    (fun (p : Fin M × Fin N) (u : ℝ) =>
      Complex.exp (((t p.1 * v p.2) * u : ℝ) * Complex.I))]
  have hfactor : ∀ p : Fin M × Fin N,
      ∫ u, Complex.exp (((t p.1 * v p.2) * u : ℝ) * Complex.I)
        ∂(ProbabilityTheory.gaussianReal 0 v₀) =
        Complex.exp (-(((v₀ : ℝ) * (t p.1 * v p.2) ^ 2 : ℝ) : ℂ) / 2) := by
    intro p
    simp_rw [Complex.ofReal_mul (t p.1 * v p.2)]
    rw [← charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
    congr 1
    push_cast
    ring
  rw [Finset.prod_congr rfl fun p _ => hfactor p, ← Complex.exp_sum]
  congr 1
  rw [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hv₀ : (v₀ : ℝ) = 1 / (M : ℝ) := Real.coe_toNNReal _ (by positivity)
  have hquad : (t.ofLp ⬝ᵥ Matrix.mulVec S t.ofLp : ℝ) =
      ∑ p : Fin M × Fin N, (v₀ : ℝ) * (t p.1 * v p.2) ^ 2 := by
    have hSt : t.ofLp ⬝ᵥ Matrix.mulVec S t.ofLp = (‖v‖ ^ 2 / (M : ℝ)) * ‖t‖ ^ 2 := by
      simp only [S, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hSt, div_eq_mul_inv, mul_comm (‖v‖ ^ 2),
      Fintype.sum_prod_type, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [hv₀, one_div]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hquad, Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div]

/-- Version of `piGaussianMatrix_mulVec_law` expressed directly on `gaussianMatrixMeasure M N`:
for `M ≥ 1` and any fixed `v ∈ ℝ^N`, pushing `gaussianMatrixMeasure M N` forward by
`A ↦ A v` yields `N(0, (‖v‖^2 / M) I_M)`. -/
theorem gaussianMatrixMeasure_mulVec_law {M N : ℕ} (hM : 1 ≤ M)
    (v : EuclideanSpace ℝ (Fin N)) :
    (gaussianMatrixMeasure M N).map (fun A => Matrix.toEuclideanLin A v) =
      ProbabilityTheory.multivariateGaussian 0
        ((‖v‖ ^ 2 / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
  have hm : matrixEntryVariance M = Real.toNNReal (1 / (M : ℝ)) := by
    rw [matrixEntryVariance_def]
    ext
    exact (Real.coe_toNNReal (1 / (M : ℝ)) (by positivity)).symm
  rw [gaussianMatrixMeasure_def, hm]
  exact piGaussianMatrix_mulVec_law hM v

end Papers.arxiv_2108_01368

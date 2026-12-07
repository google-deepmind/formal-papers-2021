module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adel Javanmard and Mohammad Mehrabi, "Adversarial robustness for latent models: Revisiting the
robust-standard accuracies tradeoff", arXiv:2110.11950 (v2), https://arxiv.org/abs/2110.11950.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_11950.BayesOptimal
public import Papers.arxiv_2110_11950.Defs

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Boundary Risk for Generalized Linear Models (`arXiv:2110.11950`)

This module formalizes Theorem `thm: generative_new` from Section 3.2 and Appendix A.5 of Adel
Javanmard and Mohammad Mehrabi, *"Adversarial robustness for latent models: Revisiting the
robust-standard accuracies tradeoff"* (`arXiv:2110.11950v2`):

1. `Papers.arxiv_2110_11950.boundaryRisk_glmBayesClassifier_le` and
   `Papers.arxiv_2110_11950.lpBoundaryRisk_glmBayesClassifier_le`: non-asymptotic upper bounds on
   the `ℓ₂` and `ℓ_p` (`p ≥ 2`) boundary risks of the GLM Bayes-optimal classifier
   `glmBayesClassifier`.
2. `Papers.arxiv_2110_11950.tendsto_lpBoundaryRisk_glmBayesClassifier`: asymptotic vanishing of
   `lpBoundaryRisk` under `ε_p d ^ (1 / 2 - 1 / p) / σ_min(W) → 0`.
3. `Papers.arxiv_2110_11950.tendsto_lpBoundaryRisk_logistic_const`: concrete instantiation for
   the logistic link function.

## Source correspondence

- `\label{thm: generative_new}` (`sample_paper_aj8.tex:455-464`, `supplement2.tex:285-340`):
  `Papers.arxiv_2110_11950.boundaryRisk_glmBayesClassifier_le`,
  `Papers.arxiv_2110_11950.lpBoundaryRisk_glmBayesClassifier_le`,
  `Papers.arxiv_2110_11950.tendsto_lpBoundaryRisk_glmBayesClassifier`.
- Logistic link instantiation (`sample_paper_aj8.tex:341`):
  `Papers.arxiv_2110_11950.tendsto_lpBoundaryRisk_logistic_const`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2110_11950

/-! ### Gaussian CDF Lipschitz bound and linear projections -/

section GaussianBounds

private lemma cdf_gaussianReal_zero_one_sub_le {a b : ℝ} (hab : a ≤ b) :
    cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hderiv : ∀ t : ℝ,
      HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t :=
    fun t ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
  have hcont : ContinuousOn (cdf (gaussianReal 0 1)) (Set.Icc a b) :=
    fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
  obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1))
    (gaussianPDFReal 0 1) hlt hcont (fun t _ ↦ hderiv t)
  have hpdf : gaussianPDFReal 0 1 ξ ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : Real.exp (-(ξ ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp
  have hslope : (cdf (gaussianReal 0 1) b - cdf (gaussianReal 0 1) a) / (b - a) ≤
      (Real.sqrt (2 * Real.pi))⁻¹ := hξ ▸ hpdf
  have hba : 0 < b - a := sub_pos.mpr hlt
  have hmul := (div_le_iff₀ hba).mp hslope
  simpa [div_eq_mul_inv, mul_comm] using hmul

private lemma measureReal_multivariateGaussian_inner_Icc_le {k : ℕ}
    (β : EuclideanSpace ℝ (Fin k)) (hβ : β ≠ 0) {l r : ℝ} (hlr : l ≤ r) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)).real
        {z | ⟪z, β⟫ ∈ Set.Icc l r} ≤
      (r - l) / (Real.sqrt (2 * Real.pi) * ‖β‖) := by
  let μZ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ)
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪β, z⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hpre : {z : EuclideanSpace ℝ (Fin k) | ⟪z, β⟫ ∈ Set.Icc l r} =
      (fun z ↦ ⟪β, z⟫) ⁻¹' Set.Icc l r := by
    ext z
    simp [real_inner_comm]
  rw [show multivariateGaussian (0 : EuclideanSpace ℝ (Fin k))
      (1 : Matrix (Fin k) (Fin k) ℝ) = μZ from rfl,
    hpre, ← map_measureReal_apply hmeas measurableSet_Icc,
    TauCeti.Probability.map_inner_multivariateGaussian 0 β Matrix.PosSemidef.one]
  have hinner0 : ⟪β, (0 : EuclideanSpace ℝ (Fin k))⟫ = 0 := inner_zero_right β
  have hinner1 : ⟪β, (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin β⟫ = ‖β‖ ^ 2 := by
    rw [Matrix.toLpLin_one 2, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [hinner0, hinner1]
  have hnorm_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hv_ne : (‖β‖ ^ 2).toNNReal ≠ 0 := by
    intro h0
    have hcoe : (((‖β‖ ^ 2).toNNReal : ℝ≥0) : ℝ) = 0 := by rw [h0]; rfl
    rw [Real.coe_toNNReal _ (sq_nonneg _)] at hcoe
    nlinarith
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv_ne hlr
    Set.Ioo_subset_Icc_self Set.Subset.rfl]
  have hsqrt : Real.sqrt (((‖β‖ ^ 2).toNNReal : ℝ≥0) : ℝ) = ‖β‖ := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.sqrt_sq hnorm_pos.le]
  simp only [sub_zero, hsqrt]
  have hdiv : l / ‖β‖ ≤ r / ‖β‖ := div_le_div_of_nonneg_right hlr hnorm_pos.le
  have hbound := cdf_gaussianReal_zero_one_sub_le hdiv
  refine hbound.trans_eq ?_
  field_simp [hnorm_pos.ne']

end GaussianBounds

/-! ### Reduction of GLM boundary risk to a latent slab event -/

section BoundaryRiskReduction

private lemma glmScore_coordMap_mul {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) (β : EuclideanSpace ℝ (Fin k))
    (z : EuclideanSpace ℝ (Fin k)) :
    ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin
      (coordMap (coordInv φ) (coordMap φ (W.toEuclideanLin z))), β⟫ = ⟪z, β⟫ := by
  rw [coordInv_coordMap hφ hc0 hc, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2]
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hW)
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.toLpLin_one 2, LinearMap.id_apply]

private lemma abs_glmScore_sub_le {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t) (β : EuclideanSpace ℝ (Fin k))
    {ε : ℝ} {x x' : EuclideanSpace ℝ (Fin d)} (hx' : x' ∈ Metric.closedBall x ε) :
    |⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x'), β⟫ -
      ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x), β⟫| ≤
      (ε / c) * ‖((W * Wᵀ).pinv * W).toEuclideanLin β‖ := by
  let v : EuclideanSpace ℝ (Fin d) := ((W * Wᵀ).pinv * W).toEuclideanLin β
  have h1 : ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x'), β⟫ =
      ⟪coordMap (coordInv φ) x', v⟫ :=
    (inner_pinv_mul_self_mulVec hW (coordMap (coordInv φ) x') β).symm
  have h2 : ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x), β⟫ =
      ⟪coordMap (coordInv φ) x, v⟫ :=
    (inner_pinv_mul_self_mulVec hW (coordMap (coordInv φ) x) β).symm
  rw [h1, h2, ← inner_sub_left]
  have hdist : ‖x' - x‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx'
  have hinv : ‖coordMap (coordInv φ) x' - coordMap (coordInv φ) x‖ ≤ ε / c := by
    refine (norm_coordMap_coordInv_sub_le hφ hc0 hc x' x).trans ?_
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hc0.le)
  exact (abs_real_inner_le_norm _ v).trans (mul_le_mul_of_nonneg_right hinv (norm_nonneg v))

private lemma exists_mem_closedBall_mul_le_zero {d : ℕ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : ∀ x, h x = 1 ∨ h x = -1) {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    (hinf : sInf ((fun x' ↦ h x * h x') '' Metric.closedBall x ε) ≤ 0) :
    ∃ x' ∈ Metric.closedBall x ε, h x * h x' ≤ 0 := by
  by_contra hnot
  push Not at hnot
  have hne : ((fun x' ↦ h x * h x') '' Metric.closedBall x ε).Nonempty :=
    ⟨h x * h x, x, Metric.mem_closedBall_self hε, rfl⟩
  have hge1 : ∀ r ∈ (fun x' ↦ h x * h x') '' Metric.closedBall x ε, (1 : ℝ) ≤ r := by
    rintro _ ⟨x', hx', rfl⟩
    have hpos := hnot x' hx'
    dsimp only
    rcases hh x with hx1 | hx1 <;> rcases hh x' with hx'1 | hx'1 <;>
      rw [hx1, hx'1] at hpos ⊢ <;> linarith
  linarith [le_csInf hne hge1]

private lemma monotone_cut_le_sInf {f : ℝ → ℝ} (hf : Monotone f)
    {A : Set ℝ} (hA_def : A = {s : ℝ | 1 / 2 < f s})
    (hA : A.Nonempty) (hbdd : BddBelow A) {s : ℝ} (hs : f s ≤ 1 / 2) :
    s ≤ sInf A := by
  by_contra hgt
  rw [not_le] at hgt
  obtain ⟨a, haA, has⟩ := (csInf_lt_iff hbdd hA).mp hgt
  rw [hA_def, Set.mem_ofPred_eq] at haA
  linarith [hf has.le]

end BoundaryRiskReduction

/-! ### Non-asymptotic and asymptotic boundary risk bounds -/

section MainTheorems

/-- Non-asymptotic `ℓ₂` boundary risk bound (`supplement2.tex:338`):
for any tall full-rank `W : Matrix (Fin d) (Fin k) ℝ`, monotone link `f : ℝ → [0, 1]`,
entrywise map `φ` with `deriv φ ≥ c > 0`, linear predictor `β`, and `ε ≥ 0`,
`boundaryRisk (glmJointMeasure W φ f β) ε (glmBayesClassifier W φ f β) ≤
  2 * ε / (c * Real.sqrt (2 * Real.pi) * minSingularValue W)`. -/
theorem boundaryRisk_glmBayesClassifier_le {d k : ℕ}
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : Function.Injective W.mulVec)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    {f : ℝ → ℝ} (hf : Monotone f) (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (β : EuclideanSpace ℝ (Fin k)) {ε : ℝ} (hε : 0 ≤ ε) :
    boundaryRisk (glmJointMeasure W φ f β) ε (glmBayesClassifier W φ f β) ≤
      2 * ε / (c * Real.sqrt (2 * Real.pi) * minSingularValue W) := by
  have hφ_meas : Measurable φ := hφ.continuous.measurable
  have hf_meas : Measurable f := hf.measurable
  have : IsProbabilityMeasure (glmJointMeasure W φ f β) :=
    isProbabilityMeasure_glmJointMeasure W hφ_meas hf_meas β
  have hstar_meas : Measurable (glmBayesClassifier W φ f β) :=
    measurable_glmBayesClassifier W hφ hc0 hc hf_meas β
  have hy : ∀ᵐ q ∂glmJointMeasure W φ f β, q.2 = 1 ∨ q.2 = -1 :=
    ae_snd_glmJointMeasure W hφ_meas hf_meas β
  have hbr := boundaryRisk_eq (glmJointMeasure W φ f β) hε hstar_meas
    (glmBayesClassifier_mem W φ f β) hy
  rw [hbr]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hσ_nn : 0 ≤ minSingularValue W := LinearMap.singularValues_nonneg _ _
  have hrhs_nn : 0 ≤ 2 * ε / (c * Real.sqrt (2 * Real.pi) * minSingularValue W) := by positivity
  let score : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ⟪((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (coordMap (coordInv φ) x), β⟫
  by_cases hβ : β = 0
  · have hconst : ∀ x, glmBayesClassifier W φ f β x = binarySign (f 0 - 1 / 2) := by
      intro x
      simp [glmBayesClassifier_apply, hβ]
    have hempty : {q : EuclideanSpace ℝ (Fin d) × ℝ |
        0 ≤ glmBayesClassifier W φ f β q.1 * q.2 ∧
        sInf ((fun x' ↦ glmBayesClassifier W φ f β q.1 * glmBayesClassifier W φ f β x') ''
          Metric.closedBall q.1 ε) ≤ 0} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hinf
      obtain ⟨x', _, hx'⟩ := exists_mem_closedBall_mul_le_zero
        (glmBayesClassifier_mem W φ f β) hε hinf
      rw [hconst q.1, hconst x', ← sq, binarySign_sq] at hx'
      linarith
    rw [hempty, measureReal_empty]
    exact hrhs_nn
  let A : Set ℝ := {s : ℝ | 1 / 2 < f s}
  by_cases hA_ne : ¬ A.Nonempty
  · have hconst : ∀ x, glmBayesClassifier W φ f β x = -1 := by
      intro x
      rw [glmBayesClassifier_apply, binarySign_nonpos]
      have hnot : ¬ (1 / 2 < f (score x)) := fun hs ↦ hA_ne ⟨score x, hs⟩
      linarith
    have hempty : {q : EuclideanSpace ℝ (Fin d) × ℝ |
        0 ≤ glmBayesClassifier W φ f β q.1 * q.2 ∧
        sInf ((fun x' ↦ glmBayesClassifier W φ f β q.1 * glmBayesClassifier W φ f β x') ''
          Metric.closedBall q.1 ε) ≤ 0} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hinf
      obtain ⟨x', _, hx'⟩ := exists_mem_closedBall_mul_le_zero
        (glmBayesClassifier_mem W φ f β) hε hinf
      rw [hconst q.1, hconst x'] at hx'
      linarith
    rw [hempty, measureReal_empty]
    exact hrhs_nn
  by_cases hAc_ne : ¬ Aᶜ.Nonempty
  · have hconst : ∀ x, glmBayesClassifier W φ f β x = 1 := by
      intro x
      rw [glmBayesClassifier_apply, binarySign_pos]
      by_contra hle
      exact hAc_ne ⟨score x, fun hs ↦ hle (sub_pos.mpr hs)⟩
    have hempty : {q : EuclideanSpace ℝ (Fin d) × ℝ |
        0 ≤ glmBayesClassifier W φ f β q.1 * q.2 ∧
        sInf ((fun x' ↦ glmBayesClassifier W φ f β q.1 * glmBayesClassifier W φ f β x') ''
          Metric.closedBall q.1 ε) ≤ 0} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hinf
      obtain ⟨x', _, hx'⟩ := exists_mem_closedBall_mul_le_zero
        (glmBayesClassifier_mem W φ f β) hε hinf
      rw [hconst q.1, hconst x'] at hx'
      linarith
    rw [hempty, measureReal_empty]
    exact hrhs_nn
  push Not at hA_ne hAc_ne
  have hbdd : BddBelow A := by
    obtain ⟨b, hb⟩ := hAc_ne
    refine ⟨b, fun a ha ↦ ?_⟩
    have hfb : f b ≤ 1 / 2 := not_lt.mp hb
    have hfa : 1 / 2 < f a := ha
    by_contra hlt
    exact absurd (hf (not_le.mp hlt).le) (not_le.mpr (lt_of_le_of_lt hfb hfa))
  let c₀ : ℝ := sInf A
  let r : ℝ := (ε / c) * ‖((W * Wᵀ).pinv * W).toEuclideanLin β‖
  have hr_nn : 0 ≤ r := mul_nonneg (div_nonneg hε hc0.le) (norm_nonneg _)
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {q | score q.1 ∈ Set.Icc (c₀ - r) (c₀ + r)}
  have hscore_meas : Measurable score :=
    (continuous_id.inner continuous_const).measurable.comp
      ((LinearMap.continuous_of_finiteDimensional
        ((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin).measurable.comp
        (measurable_coordMap (measurable_coordInv hφ hc0 hc) d))
  have hS_meas : MeasurableSet S := measurableSet_Icc.preimage (hscore_meas.comp measurable_fst)
  have hsub : {q : EuclideanSpace ℝ (Fin d) × ℝ |
      0 ≤ glmBayesClassifier W φ f β q.1 * q.2 ∧
      sInf ((fun x' ↦ glmBayesClassifier W φ f β q.1 * glmBayesClassifier W φ f β x') ''
        Metric.closedBall q.1 ε) ≤ 0} ⊆ S := by
    intro q ⟨_, hinf⟩
    obtain ⟨x', hx'_ball, hx'_mul⟩ := exists_mem_closedBall_mul_le_zero
      (glmBayesClassifier_mem W φ f β) hε hinf
    have hdiff : |score x' - score q.1| ≤ r :=
      abs_glmScore_sub_le hW hφ hc0 hc β hx'_ball
    rcases glmBayesClassifier_mem W φ f β q.1 with hq1 | hq1
    · have hq_score : 1 / 2 < f (score q.1) := by
        have h1 : 0 < f (score q.1) - 1 / 2 := by
          simpa [glmBayesClassifier_apply, binarySign_eq_one_iff, score] using hq1
        linarith
      have hx'_neg : glmBayesClassifier W φ f β x' = -1 := by
        rcases glmBayesClassifier_mem W φ f β x' with hx1 | hx1
        · exfalso; rw [hq1, hx1] at hx'_mul; linarith
        · exact hx1
      have hx'_score : f (score x') ≤ 1 / 2 := by
        have h1 : f (score x') - 1 / 2 ≤ 0 := by
          simpa [glmBayesClassifier_apply, binarySign_eq_neg_one_iff, score] using hx'_neg
        linarith
      have hlo : c₀ ≤ score q.1 := csInf_le hbdd hq_score
      have hx'_le : score x' ≤ c₀ := monotone_cut_le_sInf hf rfl hA_ne hbdd hx'_score
      have hhi : score q.1 ≤ c₀ + r := by linarith [(abs_le.mp hdiff).1]
      exact ⟨by linarith, hhi⟩
    · have hq_score : f (score q.1) ≤ 1 / 2 := by
        have h1 : f (score q.1) - 1 / 2 ≤ 0 := by
          simpa [glmBayesClassifier_apply, binarySign_eq_neg_one_iff, score] using hq1
        linarith
      have hx'_pos : glmBayesClassifier W φ f β x' = 1 := by
        rcases glmBayesClassifier_mem W φ f β x' with hx1 | hx1
        · exact hx1
        · exfalso; rw [hq1, hx1] at hx'_mul; linarith
      have hx'_score : 1 / 2 < f (score x') := by
        have h1 : 0 < f (score x') - 1 / 2 := by
          simpa [glmBayesClassifier_apply, binarySign_eq_one_iff, score] using hx'_pos
        linarith
      have hq_le : score q.1 ≤ c₀ := monotone_cut_le_sInf hf rfl hA_ne hbdd hq_score
      have hx'_ge : c₀ ≤ score x' := csInf_le hbdd hx'_score
      have hlo : c₀ - r ≤ score q.1 := by linarith [(abs_le.mp hdiff).2]
      exact ⟨hlo, by linarith⟩
  calc (glmJointMeasure W φ f β).real {q |
      0 ≤ glmBayesClassifier W φ f β q.1 * q.2 ∧
      sInf ((fun x' ↦ glmBayesClassifier W φ f β q.1 * glmBayesClassifier W φ f β x') ''
        Metric.closedBall q.1 ε) ≤ 0}
      ≤ (glmJointMeasure W φ f β).real S := measureReal_mono hsub
    _ = ∫ z, (S.indicator (fun _ ↦ f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) +
          S.indicator (fun _ ↦ 1 - f ⟪z, β⟫) (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)))
          ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin k)) (1 : Matrix (Fin k) (Fin k) ℝ) :=
        measureReal_glmJointMeasure W hφ_meas hf_meas hf01 β hS_meas
    _ = ∫ z, ({z : EuclideanSpace ℝ (Fin k) |
          ⟪z, β⟫ ∈ Set.Icc (c₀ - r) (c₀ + r)}).indicator
            (1 : EuclideanSpace ℝ (Fin k) → ℝ) z
          ∂multivariateGaussian (0 : EuclideanSpace ℝ (Fin k))
            (1 : Matrix (Fin k) (Fin k) ℝ) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        have hscore_z : score (coordMap φ (W.toEuclideanLin z)) = ⟪z, β⟫ :=
          glmScore_coordMap_mul hW hφ hc0 hc β z
        dsimp only
        by_cases hz : ⟪z, β⟫ ∈ Set.Icc (c₀ - r) (c₀ + r)
        · have h1 : (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) ∈ S := by
            simpa [S, hscore_z] using hz
          have h2 : (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)) ∈ S := by
            simpa [S, hscore_z] using hz
          have hz' : z ∈ {z : EuclideanSpace ℝ (Fin k) | ⟪z, β⟫ ∈ Set.Icc (c₀ - r) (c₀ + r)} := hz
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_mem hz']
          change f ⟪z, β⟫ + (1 - f ⟪z, β⟫) = 1
          ring
        · have h1 : (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) ∉ S := by
            simpa [S, hscore_z] using hz
          have h2 : (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)) ∉ S := by
            simpa [S, hscore_z] using hz
          have hz' : z ∉ {z : EuclideanSpace ℝ (Fin k) | ⟪z, β⟫ ∈ Set.Icc (c₀ - r) (c₀ + r)} :=
            hz
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem hz', add_zero]
    _ = (multivariateGaussian (0 : EuclideanSpace ℝ (Fin k))
          (1 : Matrix (Fin k) (Fin k) ℝ)).real {z | ⟪z, β⟫ ∈ Set.Icc (c₀ - r) (c₀ + r)} := by
        have hT_meas : MeasurableSet
            {z : EuclideanSpace ℝ (Fin k) | ⟪z, β⟫ ∈ Set.Icc (c₀ - r) (c₀ + r)} :=
          measurableSet_Icc.preimage (continuous_id.inner continuous_const).measurable
        rw [integral_indicator_one hT_meas, Measure.real]
    _ ≤ ((c₀ + r) - (c₀ - r)) / (Real.sqrt (2 * Real.pi) * ‖β‖) :=
        measureReal_multivariateGaussian_inner_Icc_le β hβ (by linarith)
    _ ≤ 2 * ε / (c * Real.sqrt (2 * Real.pi) * minSingularValue W) := by
        have hk : NeZero k := ⟨fun hk0 ↦ hβ (by subst hk0; exact Subsingleton.elim β 0)⟩
        have hσ_pos : 0 < minSingularValue W := minSingularValue_pos hW
        have hnorm_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
        have hpinv : ‖((W * Wᵀ).pinv * W).toEuclideanLin β‖ ≤ ‖β‖ / minSingularValue W :=
          norm_pinv_mul_self_mulVec_le hW β
        have hr_le : r ≤ (ε / c) * (‖β‖ / minSingularValue W) :=
          mul_le_mul_of_nonneg_left hpinv (div_nonneg hε hc0.le)
        calc ((c₀ + r) - (c₀ - r)) / (Real.sqrt (2 * Real.pi) * ‖β‖)
            = (2 * r) / (Real.sqrt (2 * Real.pi) * ‖β‖) := by ring
          _ ≤ (2 * ((ε / c) * (‖β‖ / minSingularValue W))) /
                (Real.sqrt (2 * Real.pi) * ‖β‖) := by
              gcongr
          _ = 2 * ε / (c * Real.sqrt (2 * Real.pi) * minSingularValue W) := by
              field_simp [hc0.ne', hsqrt_pos.ne', hnorm_pos.ne', hσ_pos.ne']

/-- Non-asymptotic `ℓ_p` (`p ≥ 2`) boundary risk bound (`thm: generative_new`, finite `d`):
`lpBoundaryRisk (glmJointMeasure W φ f β) p ε (glmBayesClassifier W φ f β) ≤
  2 * ε * d ^ (1 / 2 - 1 / p) / (c * √(2π) * minSingularValue W)`. -/
theorem lpBoundaryRisk_glmBayesClassifier_le {d k : ℕ}
    {W : Matrix (Fin d) (Fin k) ℝ} (hW : Function.Injective W.mulVec)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    {f : ℝ → ℝ} (hf : Monotone f) (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (β : EuclideanSpace ℝ (Fin k)) {p : ℝ} (hp : 2 ≤ p) {ε : ℝ} (hε : 0 ≤ ε) :
    lpBoundaryRisk (glmJointMeasure W φ f β) p ε (glmBayesClassifier W φ f β) ≤
      2 * ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) /
        (c * Real.sqrt (2 * Real.pi) * minSingularValue W) := by
  have hφ_meas : Measurable φ := hφ.continuous.measurable
  have hf_meas : Measurable f := hf.measurable
  have : IsProbabilityMeasure (glmJointMeasure W φ f β) :=
    isProbabilityMeasure_glmJointMeasure W hφ_meas hf_meas β
  have hy : ∀ᵐ q ∂glmJointMeasure W φ f β, q.2 = 1 ∨ q.2 = -1 :=
    ae_snd_glmJointMeasure W hφ_meas hf_meas β
  have h1 := lpBoundaryRisk_le_boundaryRisk_mul (glmJointMeasure W φ f β) hp hε
    (glmBayesClassifier_mem W φ f β) hy
  have hε' : 0 ≤ ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
    mul_nonneg hε (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  have h2 := boundaryRisk_glmBayesClassifier_le hW hφ hc0 hc hf hf01 β hε'
  refine h1.trans (h2.trans_eq ?_)
  ring

/-- Asymptotic vanishing of `lpBoundaryRisk` for the GLM Bayes-optimal classifier
(`\label{thm: generative_new}`, `sample_paper_aj8.tex:455-464`, `supplement2.tex:285-340`). -/
theorem tendsto_lpBoundaryRisk_glmBayesClassifier
    {k : ℕ → ℕ} {W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ}
    (hW : ∀ᶠ d in atTop, Function.Injective (W d).mulVec)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    {f : ℝ → ℝ} (hf : Monotone f) (hf01 : ∀ t, f t ∈ Set.Icc (0 : ℝ) 1)
    (β : ∀ d, EuclideanSpace ℝ (Fin (k d))) {p : ℝ} (hp : 2 ≤ p) {ε : ℕ → ℝ}
    (hε : ∀ᶠ d in atTop, 0 ≤ ε d)
    (hrate : Tendsto
      (fun d ↦ ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue (W d))
      atTop (𝓝 0)) :
    Tendsto (fun d ↦
      lpBoundaryRisk (glmJointMeasure (W d) φ f (β d)) p (ε d)
        (glmBayesClassifier (W d) φ f (β d))) atTop (𝓝 0) := by
  have hφ_meas : Measurable φ := hφ.continuous.measurable
  have hf_meas : Measurable f := hf.measurable
  have hlo : ∀ᶠ d in atTop,
      0 ≤ lpBoundaryRisk (glmJointMeasure (W d) φ f (β d)) p (ε d)
        (glmBayesClassifier (W d) φ f (β d)) := by
    filter_upwards [hε] with d hdε
    have : IsProbabilityMeasure (glmJointMeasure (W d) φ f (β d)) :=
      isProbabilityMeasure_glmJointMeasure (W d) hφ_meas hf_meas (β d)
    exact lpBoundaryRisk_nonneg (glmJointMeasure (W d) φ f (β d)) p hdε
      (measurable_glmBayesClassifier (W d) hφ hc0 hc hf_meas (β d))
      (glmBayesClassifier_mem (W d) φ f (β d))
      (ae_snd_glmJointMeasure (W d) hφ_meas hf_meas (β d))
  have hhi : ∀ᶠ d in atTop,
      lpBoundaryRisk (glmJointMeasure (W d) φ f (β d)) p (ε d)
        (glmBayesClassifier (W d) φ f (β d)) ≤
      (2 / (c * Real.sqrt (2 * Real.pi))) *
        (ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue (W d)) := by
    filter_upwards [hW, hε] with d hdW hdε
    have hle := lpBoundaryRisk_glmBayesClassifier_le hdW hφ hc0 hc hf hf01 (β d) hp hdε
    refine hle.trans_eq ?_
    ring
  have hlim : Tendsto (fun d ↦
      (2 / (c * Real.sqrt (2 * Real.pi))) *
        (ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue (W d))) atTop (𝓝 0) := by
    simpa [mul_zero] using hrate.const_mul (2 / (c * Real.sqrt (2 * Real.pi)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlo hhi

end MainTheorems

/-! ### Logistic link instantiation (non-vacuity check) -/

section LogisticExample

/-- Standard logistic link function `t ↦ (1 + exp (-t))⁻¹` (`sample_paper_aj8.tex:341`). -/
noncomputable def logisticLink (t : ℝ) : ℝ :=
  (1 + Real.exp (-t))⁻¹

/-- Definitional unfolding of `logisticLink`. -/
theorem logisticLink_def (t : ℝ) : logisticLink t = (1 + Real.exp (-t))⁻¹ :=
  (rfl)

/-- `logisticLink` is monotonically nondecreasing. -/
theorem logisticLink_monotone : Monotone logisticLink := by
  intro a b hab
  rw [logisticLink_def, logisticLink_def]
  have ha : 0 < 1 + Real.exp (-b) := by positivity
  exact inv_anti₀ ha (by gcongr)

/-- `logisticLink` takes values in `[0, 1]`. -/
theorem logisticLink_mem_Icc (t : ℝ) : logisticLink t ∈ Set.Icc (0 : ℝ) 1 := by
  rw [logisticLink_def]
  refine ⟨by positivity, ?_⟩
  have h1 : 1 ≤ 1 + Real.exp (-t) := by linarith [Real.exp_pos (-t)]
  exact inv_le_one_of_one_le₀ h1

/-- Concrete non-vacuity instantiation of `tendsto_lpBoundaryRisk_glmBayesClassifier`:
for `k = 1`, `W d` the all-ones column matrix of size `d × 1`, `φ = id`, the logistic link,
nonvanishing `β d = EuclideanSpace.single 0 1`, `p = 2`, and constant radius `ε₀ ≥ 0`,
the boundary risk converges to `0` as `d → ∞`. -/
theorem tendsto_lpBoundaryRisk_logistic_const (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) :
    Tendsto (fun d ↦
      lpBoundaryRisk
        (glmJointMeasure (Matrix.of (fun (_ : Fin d) (_ : Fin 1) ↦ (1 : ℝ))) id
          logisticLink (EuclideanSpace.single (0 : Fin 1) 1))
        2 ε₀
        (glmBayesClassifier (Matrix.of (fun (_ : Fin d) (_ : Fin 1) ↦ (1 : ℝ))) id
          logisticLink (EuclideanSpace.single (0 : Fin 1) 1)))
      atTop (𝓝 0) := by
  let W : ∀ d, Matrix (Fin d) (Fin 1) ℝ :=
    fun d ↦ Matrix.of (fun (_ : Fin d) (_ : Fin 1) ↦ (1 : ℝ))
  have hW : ∀ᶠ d in atTop, Function.Injective (W d).mulVec := by
    rw [eventually_atTop]
    refine ⟨1, fun d hd u v huv ↦ ?_⟩
    ext j
    fin_cases j
    have h0 := congrFun huv ⟨0, hd⟩
    simpa [W, Matrix.mulVec, dotProduct] using h0
  have hmin : ∀ d ≥ 1, minSingularValue (W d) = Real.sqrt (d : ℝ) := by
    intro d hd
    have hinj : Function.Injective (W d).toEuclideanLin :=
      injective_toEuclideanLin_of_injective_mulVec (by
        intro u v huv
        ext j
        fin_cases j
        have h0 := congrFun huv ⟨0, hd⟩
        simpa [W, Matrix.mulVec, dotProduct] using h0)
    have hrange : Module.finrank ℝ (LinearMap.range (W d).toEuclideanLin) = 1 := by
      have := LinearMap.finrank_range_add_finrank_ker (W d).toEuclideanLin
      rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero,
        finrank_euclideanSpace_fin] at this
      exact this
    rw [minSingularValue_def, hrange, Nat.sub_self]
    set T := (W d).toEuclideanLin
    set H := LinearMap.adjoint T ∘ₗ T
    have hH : H.IsSymmetric := T.isSymmetric_adjoint_comp_self
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    have hsq : (T.singularValues 0) ^ 2 = (d : ℝ) := by
      change (T.singularValues ((0 : Fin 1) : ℕ)) ^ 2 = (d : ℝ)
      rw [T.sq_singularValues_fin hn (0 : Fin 1)]
      set b0 := hH.eigenvectorBasis hn 0
      have hWTW : (W d)ᵀ * W d = (d : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        fin_cases i; fin_cases j
        simp [W, Matrix.mul_apply]
      have hH_eq : H = (d : ℝ) • LinearMap.id := by
        ext u i
        change (LinearMap.adjoint T (T u)) i = ((d : ℝ) • u) i
        have hWT : LinearMap.adjoint T = (W d)ᵀ.toEuclideanLin := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        rw [hWT, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2, hWTW,
          map_smul, Matrix.toLpLin_one 2]
        rfl
      have hnorm : ‖b0‖ = 1 := (hH.eigenvectorBasis hn).orthonormal.1 0
      have hb0_sq : ⟪b0, H b0⟫ = hH.eigenvalues hn 0 := by
        have heig := hH.apply_eigenvectorBasis hn 0
        change H b0 = hH.eigenvalues hn 0 • b0 at heig
        rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
      have hb0_d : ⟪b0, H b0⟫ = (d : ℝ) := by
        rw [hH_eq, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
      linarith
    have hnn : 0 ≤ T.singularValues 0 := LinearMap.singularValues_nonneg _ _
    rw [← Real.sqrt_sq hnn, hsq]
  have hrate : Tendsto
      (fun d : ℕ ↦ ε₀ * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 : ℝ)) / minSingularValue (W d))
      atTop (𝓝 0) := by
    have hexp : (1 : ℝ) / 2 - 1 / (2 : ℝ) = 0 := by norm_num
    have hlim : Tendsto (fun d : ℕ ↦ ε₀ / Real.sqrt (d : ℝ)) atTop (𝓝 0) := by
      have hsqrt : Tendsto (fun d : ℕ ↦ Real.sqrt (d : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsqrt).const_mul ε₀
    refine hlim.congr' ?_
    rw [Filter.EventuallyEq, eventually_atTop]
    refine ⟨1, fun d hd ↦ ?_⟩
    rw [hmin d hd, hexp, Real.rpow_zero, mul_one]
  exact tendsto_lpBoundaryRisk_glmBayesClassifier hW differentiable_id one_pos
    (fun t ↦ by simp) logisticLink_monotone logisticLink_mem_Icc
    (fun _ ↦ EuclideanSpace.single (0 : Fin 1) 1) le_rfl
    (Eventually.of_forall fun _ ↦ hε₀) hrate

end LogisticExample

end Papers.arxiv_2110_11950

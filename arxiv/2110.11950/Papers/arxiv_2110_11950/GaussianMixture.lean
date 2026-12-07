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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Boundary Risk under Latent Gaussian Mixture Models (`arXiv:2110.11950`)

This module formalizes Theorem `thm: Gaussian-mix` and its accompanying equal-singular-value
`Example` from Adel Javanmard and Mohammad Mehrabi, *"Adversarial robustness for latent models:
Revisiting the robust-standard accuracies tradeoff"* (`arXiv:2110.11950v2`), under standard Lean
axioms:

1. **Non-asymptotic boundary risk bounds** (`boundaryRisk_gmmBayes_le_pinv_norm`,
   `boundaryRisk_gmmBayes_le`, `lpBoundaryRisk_gmmBayes_le`):
   For the latent Gaussian mixture model `gmmJointMeasure π W φ μ` with tall full-column-rank
   lifting matrix `W : Matrix (Fin d) (Fin k) ℝ` and coordinatewise feature map `φ` satisfying
   `φ'(t) ≥ c > 0`, the Bayes-optimal classifier
   `h^*(x) = binarySign (⟪coordMap (coordInv φ) x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ - q / 2)`
   with `q = log ((1 - π) / π)` satisfies
   `BR(h^*) ≤ ε * ‖((W * Wᵀ).pinv * W) μ‖ / (c * √(2π) * ‖μ‖) ≤ ε / (c * √(2π) * σ_min(W))`
   under `ℓ₂` perturbations of radius `ε`, and
   `BR_p(h^*) ≤ ε * d ^ (1 / 2 - 1 / p) / (c * √(2π) * σ_min(W))`
   under `ℓ_p` perturbations for `p ≥ 2`.
2. **Asymptotic convergence** (`tendsto_lpBoundaryRisk_gmmBayes`,
   `tendsto_boundaryRisk_gmmBayes`):
   When `ε_p d ^ (1 / 2 - 1 / p) / σ_min(W) → 0` as `d → ∞`, the `ℓ_p` boundary risk of `h^*`
   converges to `0`.
3. **Equal-singular-value example** (`minSingularValue_eq_sqrt_div_of_transpose_mul_self`,
   `boundaryRisk_gmmBayes_equalSingularValues_le`,
   `tendsto_boundaryRisk_gmmBayes_equalSingularValues`,
   `tendsto_boundaryRisk_gmmBayes_of_dimRatio_tendsto`):
   When `φ = id`, `p = 2`, and `Wᵀ * W = (d / k) • I_k`, we have `σ_min(W) = √(d / k)`, so
   `ε_2 = o(√(d / k))` (in particular `ε_2 = O(1)` and `d / k → ∞`) gives vanishing risk.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2110_11950

private lemma measurable_gmmBayesFormula {d k : ℕ} (W : Matrix (Fin d) (Fin k) ℝ)
    {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k)) (q : ℝ) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      binarySign (⟪coordMap (coordInv φ) x,
        ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ - q / 2)) := by
  have hm_inv : Measurable (coordMap (coordInv φ) (d := d)) :=
    measurable_coordMap (measurable_coordInv hφ hc0 hc) d
  have hm_inn : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ⟪u, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫) :=
    (continuous_id.inner continuous_const).measurable
  exact measurable_binarySign.comp ((hm_inn.comp hm_inv).sub measurable_const)

private lemma inner_toEuclideanLin_pinv_mul_self {d k : ℕ} {W : Matrix (Fin d) (Fin k) ℝ}
    (hW : Function.Injective W.mulVec) (z μ : EuclideanSpace ℝ (Fin k)) :
    ⟪W.toEuclideanLin z, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ = ⟪z, μ⟫ := by
  rw [inner_pinv_mul_self_mulVec hW]
  have hunit : IsUnit (Wᵀ * W).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_injective hW)
  have hz : ((Wᵀ * W)⁻¹ * Wᵀ).toEuclideanLin (W.toEuclideanLin z) = z := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same 2, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hunit, Matrix.toLpLin_one 2, LinearMap.id_apply]
  rw [hz]

private lemma gaussianReal_real_Icc_le (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal m v).real (Set.Icc a b) ≤ (b - a) / Real.sqrt (2 * Real.pi * v) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral m hv (Set.Icc a b)]
  have hnonneg : 0 ≤ ∫ x in Set.Icc a b, gaussianPDFReal m v x :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦ gaussianPDFReal_nonneg m v x
  rw [ENNReal.toReal_ofReal hnonneg]
  have hle : ∀ x, gaussianPDFReal m v x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    intro x
    rw [gaussianPDFReal_def]
    have hexp_le : Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ)))
        ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = (Real.sqrt (2 * Real.pi * v))⁻¹ := mul_one _
  have hint : Integrable (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi * v))⁻¹)
      (volume.restrict (Set.Icc a b)) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hbound : ∫ x in Set.Icc a b, gaussianPDFReal m v x ≤
      ∫ _ in Set.Icc a b, (Real.sqrt (2 * Real.pi * v))⁻¹ :=
    integral_mono_of_nonneg (ae_of_all _ (gaussianPDFReal_nonneg m v)) hint (ae_of_all _ hle)
  have hconst : ∫ _ in Set.Icc a b, (Real.sqrt (2 * Real.pi * v))⁻¹ =
      (b - a) / Real.sqrt (2 * Real.pi * v) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ← div_eq_mul_inv]
  exact hbound.trans_eq hconst

private lemma exists_mul_le_zero_of_sInf_ball_le_zero {E : Type*} {B : Set E} {x : E}
    (hx : x ∈ B) {h : E → ℝ} (hh : ∀ u, h u = 1 ∨ h u = -1)
    (hinf : sInf ((fun x' ↦ h x * h x') '' B) ≤ 0) :
    ∃ x' ∈ B, h x * h x' ≤ 0 := by
  by_contra hnot
  push Not at hnot
  have hne : ((fun x' ↦ h x * h x') '' B).Nonempty := ⟨h x * h x, x, hx, rfl⟩
  have hge1 : ∀ r ∈ (fun x' ↦ h x * h x') '' B, (1 : ℝ) ≤ r := by
    rintro _ ⟨x', hx', rfl⟩
    have hpos := hnot x' hx'
    dsimp only
    rcases hh x with hx1 | hx1 <;> rcases hh x' with hx'1 | hx'1 <;>
      rw [hx1, hx'1] at hpos ⊢ <;> linarith
  have h1 : (1 : ℝ) ≤ sInf ((fun x' ↦ h x * h x') '' B) := le_csInf hne hge1
  linarith

/-- When the latent mean `μ` is `0`, the Bayes-optimal classifier for the latent Gaussian mixture
model is constant and its `ℓ₂` boundary risk vanishes identically. -/
theorem boundaryRisk_gmmBayes_eq_zero_of_mean_eq_zero {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    {ε : ℝ} (hε : 0 ≤ ε) :
    boundaryRisk (gmmJointMeasure π W φ (0 : EuclideanSpace ℝ (Fin k))) ε
      (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
        ((W * Wᵀ).pinv * W).toEuclideanLin (0 : EuclideanSpace ℝ (Fin k))⟫ -
        Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)) = 0 := by
  set P := gmmJointMeasure π W φ (0 : EuclideanSpace ℝ (Fin k))
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_gmmJointMeasure π W hφ.continuous.measurable 0
  set q : ℝ := Real.log ((1 - (π : ℝ)) / (π : ℝ))
  set hStar : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
      ((W * Wᵀ).pinv * W).toEuclideanLin (0 : EuclideanSpace ℝ (Fin k))⟫ - q / 2)
  have hm : Measurable hStar := measurable_gmmBayesFormula W hφ hc0 hc 0 q
  have hh : ∀ x, hStar x = 1 ∨ hStar x = -1 := fun x ↦ binarySign_mem _
  have hy : ∀ᵐ p ∂P, p.2 = 1 ∨ p.2 = -1 :=
    ae_snd_gmmJointMeasure π W hφ.continuous.measurable 0
  rw [boundaryRisk_eq P hε hm hh hy]
  have hempty : {p : EuclideanSpace ℝ (Fin d) × ℝ | 0 ≤ hStar p.1 * p.2 ∧
      sInf ((fun x' ↦ hStar p.1 * hStar x') '' Metric.closedBall p.1 ε) ≤ 0} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    have hconst : ∀ x, hStar x = binarySign (-q / 2) := by
      intro x
      simp [hStar, map_zero, inner_zero_right, zero_sub, neg_div]
    have hne : ((fun x' ↦ hStar p.1 * hStar x') '' Metric.closedBall p.1 ε).Nonempty :=
      ⟨hStar p.1 * hStar p.1, p.1, Metric.mem_closedBall_self hε, rfl⟩
    have hge1 : ∀ r ∈ (fun x' ↦ hStar p.1 * hStar x') '' Metric.closedBall p.1 ε,
        (1 : ℝ) ≤ r := by
      rintro _ ⟨x', _, rfl⟩
      dsimp only
      rw [hconst p.1, hconst x', ← sq, binarySign_sq]
    exact lt_of_lt_of_le zero_lt_one (le_csInf hne hge1)
  rw [hempty, measureReal_empty]

/-- When the latent mean `μ` is `0`, the `ℓ_p` boundary risk of the Bayes-optimal classifier
vanishes identically for every `ε ≥ 0`. -/
theorem lpBoundaryRisk_gmmBayes_eq_zero_of_mean_eq_zero {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    {c : ℝ} (hc0 : 0 < c) (hc : ∀ t, c ≤ deriv φ t)
    (p : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    lpBoundaryRisk (gmmJointMeasure π W φ (0 : EuclideanSpace ℝ (Fin k))) p ε
      (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
        ((W * Wᵀ).pinv * W).toEuclideanLin (0 : EuclideanSpace ℝ (Fin k))⟫ -
        Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)) = 0 := by
  set P := gmmJointMeasure π W φ (0 : EuclideanSpace ℝ (Fin k))
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_gmmJointMeasure π W hφ.continuous.measurable 0
  set q : ℝ := Real.log ((1 - (π : ℝ)) / (π : ℝ))
  set hStar : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
      ((W * Wᵀ).pinv * W).toEuclideanLin (0 : EuclideanSpace ℝ (Fin k))⟫ - q / 2)
  have hm : Measurable hStar := measurable_gmmBayesFormula W hφ hc0 hc 0 q
  have hh : ∀ x, hStar x = 1 ∨ hStar x = -1 := fun x ↦ binarySign_mem _
  have hy : ∀ᵐ p' ∂P, p'.2 = 1 ∨ p'.2 = -1 :=
    ae_snd_gmmJointMeasure π W hφ.continuous.measurable 0
  rw [lpBoundaryRisk_eq P p hε hm hh hy]
  have hempty : {p' : EuclideanSpace ℝ (Fin d) × ℝ | 0 ≤ hStar p'.1 * p'.2 ∧
      sInf ((fun x' ↦ hStar p'.1 * hStar x') '' lpClosedBall p'.1 p ε) ≤ 0} = ∅ := by
    ext p'
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    have hconst : ∀ x, hStar x = binarySign (-q / 2) := by
      intro x
      simp [hStar, map_zero, inner_zero_right, zero_sub, neg_div]
    have hne : ((fun x' ↦ hStar p'.1 * hStar x') '' lpClosedBall p'.1 p ε).Nonempty :=
      ⟨hStar p'.1 * hStar p'.1, p'.1, self_mem_lpClosedBall p'.1 p hε, rfl⟩
    have hge1 : ∀ r ∈ (fun x' ↦ hStar p'.1 * hStar x') '' lpClosedBall p'.1 p ε,
        (1 : ℝ) ≤ r := by
      rintro _ ⟨x', _, rfl⟩
      dsimp only
      rw [hconst p'.1, hconst x', ← sq, binarySign_sq]
    exact lt_of_lt_of_le zero_lt_one (le_csInf hne hge1)
  rw [hempty, measureReal_empty]

private lemma boundaryRisk_gmmBayes_mul_le {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (hW : Function.Injective W.mulVec)
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k))
    {ε : ℝ} (hε : 0 ≤ ε) :
    c * Real.sqrt (2 * Real.pi) * ‖μ‖ *
      boundaryRisk (gmmJointMeasure π W φ μ) ε
        (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
          ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
          Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)) ≤
      ε * ‖((W * Wᵀ).pinv * W).toEuclideanLin μ‖ := by
  by_cases hμ : μ = 0
  · subst hμ
    rw [boundaryRisk_gmmBayes_eq_zero_of_mean_eq_zero π W φ hφ hc0 hc hε, mul_zero]
    exact mul_nonneg hε (norm_nonneg _)
  set P := gmmJointMeasure π W φ μ
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_gmmJointMeasure π W hφ.continuous.measurable μ
  set q : ℝ := Real.log ((1 - (π : ℝ)) / (π : ℝ))
  set v : EuclideanSpace ℝ (Fin d) := ((W * Wᵀ).pinv * W).toEuclideanLin μ
  set hStar : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ binarySign (⟪coordMap (coordInv φ) x, v⟫ - q / 2)
  have hm : Measurable hStar := measurable_gmmBayesFormula W hφ hc0 hc μ q
  have hh : ∀ x, hStar x = 1 ∨ hStar x = -1 := fun x ↦ binarySign_mem _
  have hy : ∀ᵐ p ∂P, p.2 = 1 ∨ p.2 = -1 :=
    ae_snd_gmmJointMeasure π W hφ.continuous.measurable μ
  rw [boundaryRisk_eq P hε hm hh hy]
  set r : ℝ := (ε / c) * ‖v‖
  have hr_nonneg : 0 ≤ r := mul_nonneg (div_nonneg hε hc0.le) (norm_nonneg v)
  set S : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p | (p.2 = 1 ∧ ⟪coordMap (coordInv φ) p.1, v⟫ ∈ Set.Icc (q / 2) (q / 2 + r)) ∨
         (p.2 = -1 ∧ ⟪coordMap (coordInv φ) p.1, v⟫ ∈ Set.Icc (q / 2 - r) (q / 2))}
  have hf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ⟪coordMap (coordInv φ) p.1, v⟫) :=
    ((continuous_id.inner continuous_const).measurable.comp
      (measurable_coordMap (measurable_coordInv hφ hc0 hc) d)).comp measurable_fst
  have hS_meas : MeasurableSet S := by
    have h1 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ | p.2 = 1} :=
      measurableSet_eq_fun measurable_snd measurable_const
    have h2 : MeasurableSet {p : EuclideanSpace ℝ (Fin d) × ℝ | p.2 = -1} :=
      measurableSet_eq_fun measurable_snd measurable_const
    exact (h1.inter (measurableSet_Icc.preimage hf_meas)).union
      (h2.inter (measurableSet_Icc.preimage hf_meas))
  have hBR_le_S :
      P.real {p | 0 ≤ hStar p.1 * p.2 ∧
        sInf ((fun x' ↦ hStar p.1 * hStar x') '' Metric.closedBall p.1 ε) ≤ 0} ≤ P.real S := by
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae (hy.mono fun p hp_y hp ↦ ?_))
    rcases hp with ⟨hp1, hp2⟩
    obtain ⟨x', hx'B, hx'le⟩ :=
      exists_mul_le_zero_of_sInf_ball_le_zero (Metric.mem_closedBall_self hε) hh hp2
    rw [Metric.mem_closedBall, dist_eq_norm] at hx'B
    rcases hp_y with hp_pos | hp_neg
    · left
      refine ⟨hp_pos, ?_⟩
      have hh_p : hStar p.1 = 1 := by
        rcases hh p.1 with h1 | h1
        · exact h1
        · exfalso; rw [h1, hp_pos] at hp1; linarith
      have hh_x' : hStar x' = -1 := by
        rcases hh x' with h1 | h1
        · exfalso; rw [hh_p, h1] at hx'le; linarith
        · exact h1
      have hp_gt : 0 < ⟪coordMap (coordInv φ) p.1, v⟫ - q / 2 :=
        binarySign_eq_one_iff.mp hh_p
      have hx'_le : ⟪coordMap (coordInv φ) x', v⟫ - q / 2 ≤ 0 :=
        binarySign_eq_neg_one_iff.mp hh_x'
      have hdiff : ⟪coordMap (coordInv φ) p.1, v⟫ - ⟪coordMap (coordInv φ) x', v⟫ ≤ r := by
        calc ⟪coordMap (coordInv φ) p.1, v⟫ - ⟪coordMap (coordInv φ) x', v⟫
            = ⟪coordMap (coordInv φ) p.1 - coordMap (coordInv φ) x', v⟫ :=
                (inner_sub_left _ _ _).symm
          _ ≤ ‖coordMap (coordInv φ) p.1 - coordMap (coordInv φ) x'‖ * ‖v‖ :=
                real_inner_le_norm _ _
          _ ≤ (c⁻¹ * ‖p.1 - x'‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (norm_coordMap_coordInv_sub_le hφ hc0 hc p.1 x')
                  (norm_nonneg v)
          _ ≤ (c⁻¹ * ε) * ‖v‖ := by
                rw [norm_sub_rev]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hx'B (inv_nonneg.mpr hc0.le)) (norm_nonneg v)
          _ = r := by simp [r, inv_mul_eq_div]
      exact ⟨by linarith, by linarith⟩
    · right
      refine ⟨hp_neg, ?_⟩
      have hh_p : hStar p.1 = -1 := by
        rcases hh p.1 with h1 | h1
        · exfalso; rw [h1, hp_neg] at hp1; linarith
        · exact h1
      have hh_x' : hStar x' = 1 := by
        rcases hh x' with h1 | h1
        · exact h1
        · exfalso; rw [hh_p, h1] at hx'le; linarith
      have hp_le : ⟪coordMap (coordInv φ) p.1, v⟫ - q / 2 ≤ 0 :=
        binarySign_eq_neg_one_iff.mp hh_p
      have hx'_gt : 0 < ⟪coordMap (coordInv φ) x', v⟫ - q / 2 :=
        binarySign_eq_one_iff.mp hh_x'
      have hdiff : ⟪coordMap (coordInv φ) x', v⟫ - ⟪coordMap (coordInv φ) p.1, v⟫ ≤ r := by
        calc ⟪coordMap (coordInv φ) x', v⟫ - ⟪coordMap (coordInv φ) p.1, v⟫
            = ⟪coordMap (coordInv φ) x' - coordMap (coordInv φ) p.1, v⟫ :=
                (inner_sub_left _ _ _).symm
          _ ≤ ‖coordMap (coordInv φ) x' - coordMap (coordInv φ) p.1‖ * ‖v‖ :=
                real_inner_le_norm _ _
          _ ≤ (c⁻¹ * ‖x' - p.1‖) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (norm_coordMap_coordInv_sub_le hφ hc0 hc x' p.1)
                  (norm_nonneg v)
          _ ≤ (c⁻¹ * ε) * ‖v‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hx'B (inv_nonneg.mpr hc0.le)) (norm_nonneg v)
          _ = r := by simp [r, inv_mul_eq_div]
      exact ⟨by linarith, by linarith⟩
  have hS_decomp : P.real S =
      (π : ℝ) * (multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ)).real
        ((fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪μ, z⟫) ⁻¹' Set.Icc (q / 2) (q / 2 + r)) +
      (1 - (π : ℝ)) * (multivariateGaussian (-μ) (1 : Matrix (Fin k) (Fin k) ℝ)).real
        ((fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪μ, z⟫) ⁻¹' Set.Icc (q / 2 - r) (q / 2)) := by
    have hS1 : {z : EuclideanSpace ℝ (Fin k) |
        (coordMap φ (W.toEuclideanLin z), (1 : ℝ)) ∈ S} =
        (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪μ, z⟫) ⁻¹' Set.Icc (q / 2) (q / 2 + r) := by
      ext z
      have hv : ⟪W.toEuclideanLin z, v⟫ = ⟪z, μ⟫ :=
        inner_toEuclideanLin_pinv_mul_self hW z μ
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, coordInv_coordMap hφ hc0 hc,
        hv, real_inner_comm z μ]
      norm_num
    have hS2 : {z : EuclideanSpace ℝ (Fin k) |
        (coordMap φ (W.toEuclideanLin z), (-1 : ℝ)) ∈ S} =
        (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪μ, z⟫) ⁻¹' Set.Icc (q / 2 - r) (q / 2) := by
      ext z
      have hv : ⟪W.toEuclideanLin z, v⟫ = ⟪z, μ⟫ :=
        inner_toEuclideanLin_pinv_mul_self hW z μ
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, coordInv_coordMap hφ hc0 hc,
        hv, real_inner_comm z μ]
      norm_num
    rw [measureReal_gmmJointMeasure π W hφ.continuous.measurable μ hS_meas, hS1, hS2]
  have hL_meas : Measurable (fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪μ, z⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hpsd : (1 : Matrix (Fin k) (Fin k) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hvar_eq : ⟪μ, (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin μ⟫ = ‖μ‖ ^ 2 := by
    rw [Matrix.toLpLin_one 2, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  set v0 : ℝ≥0 := (‖μ‖ ^ 2).toNNReal
  have hv0_coe : (v0 : ℝ) = ‖μ‖ ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  have hnorm_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have : (v0 : ℝ) = 0 := congrArg NNReal.toReal h0
    rw [hv0_coe] at this
    exact (sq_pos_of_pos hnorm_pos).ne' this
  have hsqrt_v0 : Real.sqrt (2 * Real.pi * v0) = Real.sqrt (2 * Real.pi) * ‖μ‖ := by
    rw [hv0_coe, Real.sqrt_mul (by positivity), Real.sqrt_sq hnorm_pos.le]
  have hterm1 : (multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ)).real
      ((fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪μ, z⟫) ⁻¹' Set.Icc (q / 2) (q / 2 + r)) ≤
      r / (Real.sqrt (2 * Real.pi) * ‖μ‖) := by
    rw [← map_measureReal_apply hL_meas measurableSet_Icc,
      TauCeti.Probability.map_inner_multivariateGaussian μ μ hpsd, hvar_eq]
    have h1 := gaussianReal_real_Icc_le ⟪μ, μ⟫ hv0_ne (by linarith : q / 2 ≤ q / 2 + r)
    simpa [hsqrt_v0] using h1
  have hterm2 : (multivariateGaussian (-μ) (1 : Matrix (Fin k) (Fin k) ℝ)).real
      ((fun z : EuclideanSpace ℝ (Fin k) ↦ ⟪μ, z⟫) ⁻¹' Set.Icc (q / 2 - r) (q / 2)) ≤
      r / (Real.sqrt (2 * Real.pi) * ‖μ‖) := by
    rw [← map_measureReal_apply hL_meas measurableSet_Icc,
      TauCeti.Probability.map_inner_multivariateGaussian (-μ) μ hpsd, hvar_eq]
    have h2 := gaussianReal_real_Icc_le ⟪μ, -μ⟫ hv0_ne (by linarith : q / 2 - r ≤ q / 2)
    simpa [hsqrt_v0] using h2
  have hS_le : P.real S ≤ r / (Real.sqrt (2 * Real.pi) * ‖μ‖) := by
    rw [hS_decomp]
    calc (π : ℝ) * (multivariateGaussian μ (1 : Matrix (Fin k) (Fin k) ℝ)).real _ +
          (1 - (π : ℝ)) * (multivariateGaussian (-μ) (1 : Matrix (Fin k) (Fin k) ℝ)).real _
        ≤ (π : ℝ) * (r / (Real.sqrt (2 * Real.pi) * ‖μ‖)) +
          (1 - (π : ℝ)) * (r / (Real.sqrt (2 * Real.pi) * ‖μ‖)) :=
            add_le_add (mul_le_mul_of_nonneg_left hterm1 π.2.1)
              (mul_le_mul_of_nonneg_left hterm2 (sub_nonneg.mpr π.2.2))
      _ = r / (Real.sqrt (2 * Real.pi) * ‖μ‖) := by ring
  have hBR_le :
      P.real {p | 0 ≤ hStar p.1 * p.2 ∧
        sInf ((fun x' ↦ hStar p.1 * hStar x') '' Metric.closedBall p.1 ε) ≤ 0} ≤
      r / (Real.sqrt (2 * Real.pi) * ‖μ‖) :=
    hBR_le_S.trans hS_le
  have hden_pos : 0 < c * Real.sqrt (2 * Real.pi) * ‖μ‖ := by positivity
  have hr_eq : r / (Real.sqrt (2 * Real.pi) * ‖μ‖) =
      (ε * ‖v‖) / (c * Real.sqrt (2 * Real.pi) * ‖μ‖) := by
    simp only [r]
    ring
  rw [hr_eq] at hBR_le
  exact (le_div_iff₀' hden_pos).mp hBR_le

/-- Intermediate non-asymptotic `ℓ₂` boundary risk bound in terms of the pseudoinverse norm
`‖((W * Wᵀ).pinv * W) μ‖` (`\label{eq: tmp1}` in `supplement2.tex`):
`BR(h^*) ≤ ε * ‖((W * Wᵀ).pinv * W) μ‖ / (c * √(2π) * ‖μ‖)`. -/
theorem boundaryRisk_gmmBayes_le_pinv_norm {d k : ℕ} (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (hW : Function.Injective W.mulVec)
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k)) (hμ : μ ≠ 0)
    {ε : ℝ} (hε : 0 ≤ ε) :
    boundaryRisk (gmmJointMeasure π W φ μ) ε
      (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
        ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
        Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)) ≤
      ε * ‖((W * Wᵀ).pinv * W).toEuclideanLin μ‖ /
        (c * Real.sqrt (2 * Real.pi) * ‖μ‖) := by
  have hnorm_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hden_pos : 0 < c * Real.sqrt (2 * Real.pi) * ‖μ‖ := by positivity
  exact (le_div_iff₀' hden_pos).mpr (boundaryRisk_gmmBayes_mul_le π W hW φ hφ hc0 hc μ hε)

/-- Non-asymptotic `ℓ₂` boundary risk bound for the Bayes-optimal classifier under the latent
Gaussian mixture model:
`BR(h^*) ≤ ε / (c * √(2π) * σ_min(W))`. -/
theorem boundaryRisk_gmmBayes_le {d k : ℕ} [NeZero k] (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (hW : Function.Injective W.mulVec)
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k))
    {ε : ℝ} (hε : 0 ≤ ε) :
    boundaryRisk (gmmJointMeasure π W φ μ) ε
      (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
        ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
        Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)) ≤
      ε / (c * Real.sqrt (2 * Real.pi) * minSingularValue W) := by
  have hσ_pos : 0 < minSingularValue W := minSingularValue_pos hW
  have hden_pos : 0 < c * Real.sqrt (2 * Real.pi) * minSingularValue W := by positivity
  by_cases hμ : μ = 0
  · subst hμ
    rw [boundaryRisk_gmmBayes_eq_zero_of_mean_eq_zero π W φ hφ hc0 hc hε]
    exact div_nonneg hε hden_pos.le
  · have hnorm_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
    have hmul := boundaryRisk_gmmBayes_mul_le π W hW φ hφ hc0 hc μ hε
    have hpinv := norm_pinv_mul_self_mulVec_le hW μ
    have hle1 : c * Real.sqrt (2 * Real.pi) * ‖μ‖ *
        boundaryRisk (gmmJointMeasure π W φ μ) ε
          (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
            ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
            Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)) ≤
        (ε / minSingularValue W) * ‖μ‖ := by
      calc c * Real.sqrt (2 * Real.pi) * ‖μ‖ *
            boundaryRisk (gmmJointMeasure π W φ μ) ε _
          ≤ ε * ‖((W * Wᵀ).pinv * W).toEuclideanLin μ‖ := hmul
        _ ≤ ε * (‖μ‖ / minSingularValue W) := mul_le_mul_of_nonneg_left hpinv hε
        _ = (ε / minSingularValue W) * ‖μ‖ := by ring
    have hle2 : (c * Real.sqrt (2 * Real.pi) *
        boundaryRisk (gmmJointMeasure π W φ μ) ε
          (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
            ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
            Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2))) * ‖μ‖ ≤
        (ε / minSingularValue W) * ‖μ‖ := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hle1
    have hle3 := le_of_mul_le_mul_right hle2 hnorm_pos
    have hle4 := (le_div_iff₀' (by positivity : 0 < c * Real.sqrt (2 * Real.pi))).mpr hle3
    have hdiv : (ε / minSingularValue W) / (c * Real.sqrt (2 * Real.pi)) =
        ε / (c * Real.sqrt (2 * Real.pi) * minSingularValue W) := by
      ring
    rwa [hdiv] at hle4

/-- Non-asymptotic `ℓ_p` boundary risk bound (`p ≥ 2`) for the Bayes-optimal classifier under the
latent Gaussian mixture model:
`BR_p(h^*) ≤ ε * d ^ (1 / 2 - 1 / p) / (c * √(2π) * σ_min(W))`. -/
theorem lpBoundaryRisk_gmmBayes_le {d k : ℕ} [NeZero k] (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (hW : Function.Injective W.mulVec)
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k))
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 ≤ ε) :
    lpBoundaryRisk (gmmJointMeasure π W φ μ) p ε
      (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
        ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
        Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)) ≤
      ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) /
        (c * Real.sqrt (2 * Real.pi) * minSingularValue W) := by
  set P := gmmJointMeasure π W φ μ
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_gmmJointMeasure π W hφ.continuous.measurable μ
  have hh : ∀ x, binarySign (⟪coordMap (coordInv φ) x,
      ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
      Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2) = 1 ∨
      binarySign (⟪coordMap (coordInv φ) x,
      ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
      Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2) = -1 :=
    fun x ↦ binarySign_mem _
  have hy : ∀ᵐ q ∂P, q.2 = 1 ∨ q.2 = -1 :=
    ae_snd_gmmJointMeasure π W hφ.continuous.measurable μ
  have hred := lpBoundaryRisk_le_boundaryRisk_mul P hp hε hh hy
  have hε2 : 0 ≤ ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) :=
    mul_nonneg hε (Real.rpow_nonneg (Nat.cast_nonneg d) _)
  exact hred.trans (boundaryRisk_gmmBayes_le π W hW φ hφ hc0 hc μ hε2)

/-- Theorem (`thm: Gaussian-mix` in `sample_paper_aj8.tex`): under the latent Gaussian mixture
model with `p ≥ 2`, if `ε_p d ^ (1 / 2 - 1 / p) / σ_min(W) → 0` as the ambient dimension
`d → ∞`, then the `ℓ_p` boundary risk of the Bayes-optimal classifier converges to `0`. -/
theorem tendsto_lpBoundaryRisk_gmmBayes
    (k : ℕ → ℕ)
    (π : ℕ → unitInterval)
    (W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ)
    (hW : ∀ᶠ d in Filter.atTop, Function.Injective (W d).mulVec)
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t)
    (μ : ∀ d, EuclideanSpace ℝ (Fin (k d)))
    {p : ℝ} (hp : 2 ≤ p)
    (ε : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (hcond : Filter.Tendsto
      (fun d ↦ ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue (W d))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun d ↦ lpBoundaryRisk (gmmJointMeasure (π d) (W d) φ (μ d)) p (ε d)
        (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
          ((W d * (W d)ᵀ).pinv * W d).toEuclideanLin (μ d)⟫ -
          Real.log ((1 - (π d : ℝ)) / (π d : ℝ)) / 2)))
      Filter.atTop (𝓝 0) := by
  let BR : ℕ → ℝ := fun d ↦
    lpBoundaryRisk (gmmJointMeasure (π d) (W d) φ (μ d)) p (ε d)
      (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
        ((W d * (W d)ᵀ).pinv * W d).toEuclideanLin (μ d)⟫ -
        Real.log ((1 - (π d : ℝ)) / (π d : ℝ)) / 2))
  let G : ℕ → ℝ := fun d ↦
    (c * Real.sqrt (2 * Real.pi))⁻¹ *
      (ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue (W d))
  have hnonneg : ∀ᶠ d in Filter.atTop, 0 ≤ BR d := by
    filter_upwards [hε] with d hdε
    have : IsProbabilityMeasure (gmmJointMeasure (π d) (W d) φ (μ d)) :=
      isProbabilityMeasure_gmmJointMeasure (π d) (W d) hφ.continuous.measurable (μ d)
    exact lpBoundaryRisk_nonneg _ p hdε
      (measurable_gmmBayesFormula (W d) hφ hc0 hc (μ d) _)
      (fun _ ↦ binarySign_mem _)
      (ae_snd_gmmJointMeasure (π d) (W d) hφ.continuous.measurable (μ d))
  have hle : ∀ᶠ d in Filter.atTop, BR d ≤ G d := by
    filter_upwards [hW, hε] with d hdW hdε
    by_cases hμ : μ d = 0
    · rw [show BR d = 0 by simpa [BR, hμ] using
        lpBoundaryRisk_gmmBayes_eq_zero_of_mean_eq_zero (π d) (W d) φ hφ hc0 hc p hdε]
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        (div_nonneg (mul_nonneg hdε (Real.rpow_nonneg (Nat.cast_nonneg d) _))
          (LinearMap.singularValues_nonneg _ _))
    · have hk_pos : 0 < k d := by
        by_contra h0
        have hk0 : k d = 0 := Nat.eq_zero_of_not_pos h0
        apply hμ
        ext i
        exact (Fin.cast hk0 i).elim0
      have : NeZero (k d) := ⟨hk_pos.ne'⟩
      have hbound := lpBoundaryRisk_gmmBayes_le (π d) (W d) hdW φ hφ hc0 hc (μ d) hp hdε
      have hG_eq : ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) /
          (c * Real.sqrt (2 * Real.pi) * minSingularValue (W d)) = G d := by
        simp only [G]
        ring
      rwa [hG_eq] at hbound
  have hG_tendsto : Filter.Tendsto G Filter.atTop (𝓝 0) := by
    have h := hcond.const_mul (c * Real.sqrt (2 * Real.pi))⁻¹
    simpa [G] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG_tendsto hnonneg hle

/-- Non-asymptotic `ℓ_p` (`p ≥ 2`) boundary risk bound stated directly on the named
Bayes-optimal classifier `gmmBayesClassifier` from `\label{coro: optimals}`. -/
theorem lpBoundaryRisk_gmmBayesClassifier_le {d k : ℕ} [NeZero k] (π : unitInterval)
    (W : Matrix (Fin d) (Fin k) ℝ) (hW : Function.Injective W.mulVec)
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t) (μ : EuclideanSpace ℝ (Fin k))
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 ≤ ε) :
    lpBoundaryRisk (gmmJointMeasure π W φ μ) p ε (gmmBayesClassifier π W φ μ) ≤
      ε * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) /
        (c * Real.sqrt (2 * Real.pi) * minSingularValue W) :=
  lpBoundaryRisk_gmmBayes_le π W hW φ hφ hc0 hc μ hp hε

/-- Theorem (`\label{thm: Gaussian-mix}`) stated directly on `gmmBayesClassifier`:
as `d → ∞`, under `ε_p d ^ (1 / 2 - 1 / p) / σ_min(W) → 0`, the `ℓ_p` boundary risk of
`gmmBayesClassifier` converges to `0`. -/
theorem tendsto_lpBoundaryRisk_gmmBayesClassifier
    (k : ℕ → ℕ)
    (π : ℕ → unitInterval)
    (W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ)
    (hW : ∀ᶠ d in Filter.atTop, Function.Injective (W d).mulVec)
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t)
    (μ : ∀ d, EuclideanSpace ℝ (Fin (k d)))
    {p : ℝ} (hp : 2 ≤ p)
    (ε : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (hcond : Filter.Tendsto
      (fun d ↦ ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) / minSingularValue (W d))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun d ↦ lpBoundaryRisk (gmmJointMeasure (π d) (W d) φ (μ d)) p (ε d)
        (gmmBayesClassifier (π d) (W d) φ (μ d)))
      Filter.atTop (𝓝 0) :=
  tendsto_lpBoundaryRisk_gmmBayes k π W hW φ hφ hc0 hc μ hp ε hε hcond

/-- Specialization of `tendsto_lpBoundaryRisk_gmmBayes` to `ℓ₂` perturbations (`p = 2`): if
`ε_2 / σ_min(W) → 0` as `d → ∞`, the `ℓ₂` boundary risk of the Bayes-optimal classifier converges
to `0`. -/
theorem tendsto_boundaryRisk_gmmBayes
    (k : ℕ → ℕ)
    (π : ℕ → unitInterval)
    (W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ)
    (hW : ∀ᶠ d in Filter.atTop, Function.Injective (W d).mulVec)
    (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ t, c ≤ deriv φ t)
    (μ : ∀ d, EuclideanSpace ℝ (Fin (k d)))
    (ε : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (hcond : Filter.Tendsto (fun d ↦ ε d / minSingularValue (W d)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun d ↦ boundaryRisk (gmmJointMeasure (π d) (W d) φ (μ d)) (ε d)
        (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
          ((W d * (W d)ᵀ).pinv * W d).toEuclideanLin (μ d)⟫ -
          Real.log ((1 - (π d : ℝ)) / (π d : ℝ)) / 2)))
      Filter.atTop (𝓝 0) := by
  have hcond' : Filter.Tendsto
      (fun d ↦ ε d * (d : ℝ) ^ ((1 : ℝ) / 2 - 1 / (2 : ℝ)) / minSingularValue (W d))
      Filter.atTop (𝓝 0) := by
    simpa using hcond
  have ht := tendsto_lpBoundaryRisk_gmmBayes k π W hW φ hφ hc0 hc μ (p := 2) le_rfl
    ε hε hcond'
  simpa only [lpBoundaryRisk_two_eq] using ht

/-! ### Equal-singular-value example (`Example` in `sample_paper_aj8.tex`) -/

/-- If `W : Matrix (Fin d) (Fin k) ℝ` satisfies `Wᵀ * W = (d / k) • I_k` with `0 < d` and `0 < k`,
then `W.mulVec` is injective. -/
theorem injective_mulVec_of_transpose_mul_self {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {W : Matrix (Fin d) (Fin k) ℝ}
    (hWTW : Wᵀ * W = ((d : ℝ) / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ)) :
    Function.Injective W.mulVec := by
  intro u v huv
  have hmul : (Wᵀ * W).mulVec u = (Wᵀ * W).mulVec v := by
    rw [← Matrix.mulVec_mulVec, huv, Matrix.mulVec_mulVec]
  rw [hWTW, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmul
  have hr : (d : ℝ) / (k : ℝ) ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hd.ne')
    (Nat.cast_ne_zero.mpr hk.ne')
  exact smul_right_injective (Fin k → ℝ) hr hmul

/-- If `W : Matrix (Fin d) (Fin k) ℝ` satisfies `Wᵀ * W = (d / k) • I_k` with `0 < d` and `0 < k`,
then all nonzero singular values equal `√(d / k)`, so `minSingularValue W = √(d / k)`. -/
theorem minSingularValue_eq_sqrt_div_of_transpose_mul_self {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {W : Matrix (Fin d) (Fin k) ℝ}
    (hWTW : Wᵀ * W = ((d : ℝ) / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ)) :
    minSingularValue W = Real.sqrt ((d : ℝ) / (k : ℝ)) := by
  have hinj : Function.Injective W.toEuclideanLin :=
    injective_toEuclideanLin_of_injective_mulVec
      (injective_mulVec_of_transpose_mul_self hd hk hWTW)
  set T := W.toEuclideanLin
  have hrange : Module.finrank ℝ (LinearMap.range T) = k := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.ker_eq_bot.mpr hinj, finrank_bot, add_zero, finrank_euclideanSpace_fin] at h
    exact h
  rw [minSingularValue_def, hrange]
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := finrank_euclideanSpace_fin
  have hlt : k - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
    rw [hn]
    exact Nat.sub_lt hk zero_lt_one
  have heig : Module.End.HasEigenvalue (LinearMap.adjoint T ∘ₗ T)
      (T.singularValues (k - 1) ^ 2) :=
    T.hasEigenvalue_adjoint_comp_self_sq_singularValues hlt
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have happly : (LinearMap.adjoint T ∘ₗ T) v = (T.singularValues (k - 1) ^ 2) • v :=
    hv.apply_eq_smul
  have hadj : (LinearMap.adjoint T ∘ₗ T) v = ((d : ℝ) / (k : ℝ)) • v := by
    change LinearMap.adjoint W.toEuclideanLin (W.toEuclideanLin v) = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
      ← Matrix.toLpLin_mul_same 2]
    have hWTW' : Wᴴ * W = ((d : ℝ) / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hWTW
    rw [hWTW']
    ext i
    simp
  have hsq : T.singularValues (k - 1) ^ 2 = (d : ℝ) / (k : ℝ) :=
    smul_left_injective ℝ hv.2 (happly.symm.trans hadj)
  rw [← hsq, Real.sqrt_sq (T.singularValues_nonneg _)]

/-- Non-asymptotic `Example` (`sample_paper_aj8.tex`): when `φ = id`, `p = 2`, and
`Wᵀ * W = (d / k) • I_k` with `0 < d`, `0 < k`, the `ℓ₂` boundary risk of the Bayes-optimal
classifier satisfies `BR(h^*) ≤ ε / (√(2π) * √(d / k))`. -/
theorem boundaryRisk_gmmBayes_equalSingularValues_le {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    (π : unitInterval) (W : Matrix (Fin d) (Fin k) ℝ)
    (hWTW : Wᵀ * W = ((d : ℝ) / (k : ℝ)) • (1 : Matrix (Fin k) (Fin k) ℝ))
    (μ : EuclideanSpace ℝ (Fin k)) {ε : ℝ} (hε : 0 ≤ ε) :
    boundaryRisk (gmmJointMeasure π W id μ) ε
      (fun x ↦ binarySign (⟪x, ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
        Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)) ≤
      ε / (Real.sqrt (2 * Real.pi) * Real.sqrt ((d : ℝ) / (k : ℝ))) := by
  have : NeZero k := ⟨hk.ne'⟩
  have hW : Function.Injective W.mulVec :=
    injective_mulVec_of_transpose_mul_self hd hk hWTW
  have hmin : minSingularValue W = Real.sqrt ((d : ℝ) / (k : ℝ)) :=
    minSingularValue_eq_sqrt_div_of_transpose_mul_self hd hk hWTW
  have hbound := boundaryRisk_gmmBayes_le π W hW id differentiable_id (c := 1) zero_lt_one
    (fun t ↦ by simp) μ hε
  simpa [coordMap_id, coordInv_id, hmin] using hbound

/-- Asymptotic `Example` (`sample_paper_aj8.tex`): when `φ = id`, `p = 2`, and
`Wᵀ * W = (d / k) • I_k`, condition `\eqref{eq:W-cond}` reduces to `ε_2 / √(d / k) → 0`,
under which the boundary risk of the Bayes-optimal classifier converges to `0`. -/
theorem tendsto_boundaryRisk_gmmBayes_equalSingularValues
    (k : ℕ → ℕ) (hk : ∀ᶠ d in Filter.atTop, 0 < k d)
    (π : ℕ → unitInterval)
    (W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ)
    (hWTW : ∀ᶠ d in Filter.atTop,
      (W d)ᵀ * W d = ((d : ℝ) / (k d : ℝ)) • (1 : Matrix (Fin (k d)) (Fin (k d)) ℝ))
    (μ : ∀ d, EuclideanSpace ℝ (Fin (k d)))
    (ε : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (hcond : Filter.Tendsto (fun d : ℕ ↦ ε d / Real.sqrt ((d : ℝ) / (k d : ℝ)))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto
      (fun d ↦ boundaryRisk (gmmJointMeasure (π d) (W d) id (μ d)) (ε d)
        (fun x ↦ binarySign (⟪x, ((W d * (W d)ᵀ).pinv * W d).toEuclideanLin (μ d)⟫ -
          Real.log ((1 - (π d : ℝ)) / (π d : ℝ)) / 2)))
      Filter.atTop (𝓝 0) := by
  have hd_pos : ∀ᶠ d in Filter.atTop, 0 < d :=
    Filter.eventually_atTop.mpr ⟨1, fun _ hd ↦ hd⟩
  have hW : ∀ᶠ d in Filter.atTop, Function.Injective (W d).mulVec := by
    filter_upwards [hd_pos, hk, hWTW] with d hd hdk hdWTW
    exact injective_mulVec_of_transpose_mul_self hd hdk hdWTW
  have hcond' : Filter.Tendsto (fun d ↦ ε d / minSingularValue (W d)) Filter.atTop (𝓝 0) := by
    refine hcond.congr' ?_
    filter_upwards [hd_pos, hk, hWTW] with d hd hdk hdWTW
    rw [minSingularValue_eq_sqrt_div_of_transpose_mul_self hd hdk hdWTW]
  have ht := tendsto_boundaryRisk_gmmBayes k π W hW id differentiable_id (c := 1)
    zero_lt_one (fun t ↦ by simp) μ ε hε hcond'
  simpa only [coordMap_id, coordInv_id, id_eq] using ht

/-- Corollary of the `Example` (`sample_paper_aj8.tex`): when `φ = id`, `p = 2`,
`Wᵀ * W = (d / k) • I_k`, `ε_2` is bounded above (`ε_2 = O(1)`), and the dimension ratio
`d / k → ∞`, the boundary risk of the Bayes-optimal classifier converges to `0`. -/
theorem tendsto_boundaryRisk_gmmBayes_of_dimRatio_tendsto
    (k : ℕ → ℕ) (hk : ∀ᶠ d in Filter.atTop, 0 < k d)
    (π : ℕ → unitInterval)
    (W : ∀ d, Matrix (Fin d) (Fin (k d)) ℝ)
    (hWTW : ∀ᶠ d in Filter.atTop,
      (W d)ᵀ * W d = ((d : ℝ) / (k d : ℝ)) • (1 : Matrix (Fin (k d)) (Fin (k d)) ℝ))
    (μ : ∀ d, EuclideanSpace ℝ (Fin (k d)))
    (ε : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (hε_bdd : ∃ C : ℝ, ∀ᶠ d in Filter.atTop, ε d ≤ C)
    (hratio : Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) / (k d : ℝ)) Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun d ↦ boundaryRisk (gmmJointMeasure (π d) (W d) id (μ d)) (ε d)
        (fun x ↦ binarySign (⟪x, ((W d * (W d)ᵀ).pinv * W d).toEuclideanLin (μ d)⟫ -
          Real.log ((1 - (π d : ℝ)) / (π d : ℝ)) / 2)))
      Filter.atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hε_bdd
  have hsqrt_top : Filter.Tendsto (fun d : ℕ ↦ Real.sqrt ((d : ℝ) / (k d : ℝ)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp hratio
  have hC_div : Filter.Tendsto (fun d : ℕ ↦ C / Real.sqrt ((d : ℝ) / (k d : ℝ)))
      Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have h0_le : ∀ᶠ d in Filter.atTop, (0 : ℝ) ≤ ε d / Real.sqrt ((d : ℝ) / (k d : ℝ)) := by
    filter_upwards [hε] with d hdε
    exact div_nonneg hdε (Real.sqrt_nonneg _)
  have hle_C : ∀ᶠ d in Filter.atTop,
      ε d / Real.sqrt ((d : ℝ) / (k d : ℝ)) ≤ C / Real.sqrt ((d : ℝ) / (k d : ℝ)) := by
    filter_upwards [hC] with d hdC
    exact div_le_div_of_nonneg_right hdC (Real.sqrt_nonneg _)
  have hcond : Filter.Tendsto (fun d : ℕ ↦ ε d / Real.sqrt ((d : ℝ) / (k d : ℝ)))
      Filter.atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_div h0_le hle_C
  exact tendsto_boundaryRisk_gmmBayes_equalSingularValues k hk π W hWTW μ ε hε hcond

/-- Explicit witness for the equal-singular-value `Example` (`k = 1`, `W` the `d × 1` all-ones
column vector): every row has unit Euclidean norm and `Wᵀ * W = (d / 1) • I_1`, so for any
bounded adversary power `ε_2`, the boundary risk converges to `0` as `d → ∞`. -/
theorem tendsto_boundaryRisk_gmmBayes_allOnes
    (π : ℕ → unitInterval)
    (μ : ℕ → EuclideanSpace ℝ (Fin 1))
    (ε : ℕ → ℝ) (hε : ∀ᶠ d in Filter.atTop, 0 ≤ ε d)
    (hε_bdd : ∃ C : ℝ, ∀ᶠ d in Filter.atTop, ε d ≤ C) :
    Filter.Tendsto
      (fun d ↦ boundaryRisk
        (gmmJointMeasure (π d) (Matrix.of (fun (_ : Fin d) (_ : Fin 1) ↦ (1 : ℝ))) id (μ d))
        (ε d)
        (fun x ↦ binarySign
          (⟪x, ((Matrix.of (fun (_ : Fin d) (_ : Fin 1) ↦ (1 : ℝ)) *
            (Matrix.of (fun (_ : Fin d) (_ : Fin 1) ↦ (1 : ℝ)))ᵀ).pinv *
            Matrix.of (fun (_ : Fin d) (_ : Fin 1) ↦ (1 : ℝ))).toEuclideanLin (μ d)⟫ -
          Real.log ((1 - (π d : ℝ)) / (π d : ℝ)) / 2)))
      Filter.atTop (𝓝 0) := by
  let W : ∀ d, Matrix (Fin d) (Fin 1) ℝ := fun _ ↦ Matrix.of (fun _ _ ↦ 1)
  have hWTW : ∀ᶠ d in Filter.atTop,
      (W d)ᵀ * W d = ((d : ℝ) / ((1 : ℕ) : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    refine Filter.Eventually.of_forall fun d ↦ ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [W, Matrix.mul_apply]
  have hratio : Filter.Tendsto (fun d : ℕ ↦ (d : ℝ) / ((1 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ))
  exact tendsto_boundaryRisk_gmmBayes_of_dimRatio_tendsto (fun _ ↦ 1)
    (Filter.Eventually.of_forall fun _ ↦ zero_lt_one) π W hWTW μ ε hε hε_bdd hratio

/-- Non-vacuity witness for `lpBoundaryRisk_gmmBayes_le` on a genuine 2-dimensional latent
Gaussian mixture embedded into ℝ³ with non-identity `φ(t) = 2t + sin t` (`φ'(t) ≥ 1`). -/
theorem nonvacuity_gmmBayes_bound :
    ∃ (π : unitInterval) (W : Matrix (Fin 3) (Fin 2) ℝ) (φ : ℝ → ℝ)
      (μ : EuclideanSpace ℝ (Fin 2)),
      Function.Injective W.mulVec ∧ Differentiable ℝ φ ∧ (∀ t, (1 : ℝ) ≤ deriv φ t) ∧
      lpBoundaryRisk (gmmJointMeasure π W φ μ) 3 (1 / 2)
        (fun x ↦ binarySign (⟪coordMap (coordInv φ) x,
          ((W * Wᵀ).pinv * W).toEuclideanLin μ⟫ -
          Real.log ((1 - (π : ℝ)) / (π : ℝ)) / 2)) ≤
        (1 / 2) * (3 : ℝ) ^ ((1 : ℝ) / 2 - 1 / (3 : ℝ)) /
          (1 * Real.sqrt (2 * Real.pi) * minSingularValue W) := by
  let π : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let W : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]
  let φ : ℝ → ℝ := fun t ↦ 2 * t + Real.sin t
  let μ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  have hW : Function.Injective W.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [W, Matrix.mulVec, Matrix.of_apply, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add] at h0 h1
    ext i
    fin_cases i
    · exact h0
    · exact h1
  have hφ : Differentiable ℝ φ :=
    (differentiable_const 2 |>.mul differentiable_id).add Real.differentiable_sin
  have hderiv : ∀ t, (1 : ℝ) ≤ deriv φ t := by
    intro t
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s + Real.sin s) (2 * 1 + Real.cos t) t :=
      ((hasDerivAt_id t).const_mul (2 : ℝ)).add (Real.hasDerivAt_sin t)
    change 1 ≤ deriv (fun s : ℝ ↦ 2 * s + Real.sin s) t
    rw [hd.deriv]
    linarith [Real.neg_one_le_cos t]
  exact ⟨π, W, φ, μ, hW, hφ, hderiv,
    lpBoundaryRisk_gmmBayes_le π W hW φ hφ zero_lt_one hderiv μ (by norm_num) (by norm_num)⟩

end Papers.arxiv_2110_11950

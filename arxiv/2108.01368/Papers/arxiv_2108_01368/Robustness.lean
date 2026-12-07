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

public import Papers.arxiv_2108_01368.ComponentBound

/-!
# Distributional Robustness of Posterior Sampling Under Gaussian Measurements

This module formalizes the proof-faithful version of Theorem 3.3 (`\label{thm: main}`,
Section 3, `main.tex:631-650`; proof in Appendix B, `main.tex:991-1111`) of Jalal et al.
(`arXiv:2108.01368v2`):

* `main_theorem_inlier_covering`: given `μ = (1 - δ) μ' + δ μ''`, `ν = (1 - α) ν' + α ν''`,
  `W_∞(μ', ν') ≤ ε` (`0 ≤ ε ≤ κ σ`), and `min (Cov_{σ, 0}(μ')) (Cov_{σ, 0}(ν')) ≤ k`, if
  `m ≥ 16 * (1 + log (1 / (1 - α)) + log k)`, then with probability at least `1 - exp(-m / 16)`
  over `(A, w)`, posterior sampling with respect to `ν` satisfies
  `Pr[‖x^* - x̂‖ ≥ (8 * exp(3 + 8 κ (κ + 2)) + 2) * (ε + σ)] ≤ δ + exp(-m / 16)`.
* `main_theorem_inlier_covering_posterior`: specialization to Mathlib's abstract posterior
  kernel `(gaussianMeasKernel A σ)†ν` over the random measurement matrix `A`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2108_01368

/-! ### Proof-Faithful Theorem 3.3 (`\label{thm: main}`): Inlier Covering -/

private lemma four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have h2 : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have hexp2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
  linarith

private lemma inlier_expectation_le_of_nu_decomp {m n : ℕ} (hm : 1 ≤ m)
    {α σ ε η κ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hσ : 0 < σ) (hε0 : 0 ≤ ε)
    (hεκ : ε ≤ κ * σ) (hση : σ ≤ η)
    (μ' ν ν' ν'' : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ν']
    (hν : ν = ENNReal.ofReal (1 - α) • ν' + ENNReal.ofReal α • ν'')
    (hW : TauCeti.wassersteinEDist ⊤ μ' ν' ≤ ENNReal.ofReal ε)
    {k : ℕ} (hk1 : 1 ≤ k)
    {m₀ : ℕ} (I : Finset (Fin m₀)) (xTilde : Fin m₀ → EuclideanSpace ℝ (Fin n))
    (q : Fin m₀ → ℝ) (Γ : Fin m₀ → Measure (EuclideanSpace ℝ (Fin n)))
    (hm₀k : m₀ ≤ k)
    (hq_pos : ∀ i ∈ I, 0 < q i)
    (_hq_sum : ∑ i ∈ I, q i = 1)
    (hν'_eq : ν' = ∑ i ∈ I, ENNReal.ofReal (q i) • Γ i)
    (hΓ_prob : ∀ i ∈ I, IsProbabilityMeasure (Γ i))
    (hΓ_ae : ∀ i ∈ I, ∀ᵐ z ∂(Γ i), ‖z - xTilde i‖ ≤ η)
    (hm_meas : 16 * (1 + Real.log (1 / (1 - α)) + Real.log (k : ℝ)) ≤ (m : ℝ)) :
    let c₀ : ℝ := 4 * Real.exp (3 + 8 * κ * (κ + 2))
    ∫ p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m),
        posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          ((2 * c₀ + 1) * η + ε)
        ∂((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)) ≤
      Real.exp (-(m : ℝ) / 8) := by
  intro c₀
  let μAW := (gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)
  have hκ0 : 0 ≤ κ := by nlinarith
  have hc₀_ge : 4 * Real.exp 2 ≤ c₀ := by
    dsimp only [c₀]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_four
    nlinarith
  have hlog_c₀ : Real.log (c₀ / (4 * Real.exp 2)) = 1 + 8 * κ * (κ + 2) := by
    dsimp only [c₀]
    have h2 : (4 * Real.exp (3 + 8 * κ * (κ + 2))) / (4 * Real.exp 2) =
        Real.exp (1 + 8 * κ * (κ + 2)) := by
      have hexp : Real.exp (3 + 8 * κ * (κ + 2)) =
          Real.exp 2 * Real.exp (1 + 8 * κ * (κ + 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]
      field_simp [(Real.exp_pos 2).ne']
    rw [h2, Real.log_exp]
  have h_comp : ∀ i ∈ I,
      q i * ∫ p, posteriorFailureProbAt (Γ i) (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          ((2 * c₀ + 1) * η) ∂μAW ≤
        (4 / (1 - α)) * Real.exp (-((m : ℝ) / 2) * (1 + 8 * κ * (κ + 2))) := by
    intro i hi
    have : IsProbabilityMeasure (Γ i) := hΓ_prob i hi
    have h_le_ν' : ENNReal.ofReal (q i) • Γ i ≤ ν' := by
      rw [hν'_eq]
      exact Finset.single_le_sum (f := fun j => ENNReal.ofReal (q j) • Γ j)
        (fun _ _ => Measure.zero_le _) hi
    have h_le_ν : ENNReal.ofReal ((1 - α) * q i) • Γ i ≤ ν := by
      rw [ENNReal.ofReal_mul (sub_nonneg.mpr hα1.le), ← smul_smul]
      have h1 : ENNReal.ofReal (1 - α) • (ENNReal.ofReal (q i) • Γ i) ≤
          ENNReal.ofReal (1 - α) • ν' := Measure.le_iff.mpr fun s _ => by
        simp only [smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (h_le_ν' s) zero_le
      rw [hν]
      exact h1.trans (Measure.le_add_right le_rfl)
    simpa only [hlog_c₀] using component_posterior_failure_expectation_le hm hσ hση hc₀_ge hα1
      (hq_pos i hi) (xTilde i) (Γ i) ν h_le_ν (hΓ_ae i hi)
  have h_split_ν' :
      ∫ p, posteriorFailureProbAt ν' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          ((2 * c₀ + 1) * η) ∂μAW =
        ∑ i ∈ I, q i * ∫ p, posteriorFailureProbAt (Γ i) (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          ((2 * c₀ + 1) * η) ∂μAW :=
    integral_posteriorFailureProbAt_finsetSum σ (gaussianPosteriorKernel hm hσ ν) I q
      (fun i hi => (hq_pos i hi).le) Γ hΓ_prob ν' hν'_eq ((2 * c₀ + 1) * η)
  have h1α_pos : 0 < 1 - α := sub_pos.mpr hα1
  have h1α_le1 : 1 - α ≤ 1 := by linarith
  have hlog_1α : 0 ≤ Real.log (1 / (1 - α)) :=
    Real.log_nonneg ((one_le_div h1α_pos).mpr h1α_le1)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hlog_k : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hk_ge1
  have hI_le : (I.card : ℝ) ≤ k := by
    have h1 : I.card ≤ m₀ := by
      simpa using Finset.card_le_univ I
    exact_mod_cast h1.trans hm₀k
  have hm_div4 : 2 + Real.log (1 / (1 - α)) + Real.log (k : ℝ) ≤ (m : ℝ) / 4 := by linarith
  have h_pref_le : (I.card : ℝ) * (4 / (1 - α)) ≤ Real.exp ((m : ℝ) / 4) := by
    have h_exp : Real.exp (2 + Real.log (1 / (1 - α)) + Real.log (k : ℝ)) =
        Real.exp 2 * (1 / (1 - α)) * (k : ℝ) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (one_div_pos.mpr h1α_pos),
        Real.exp_log (by linarith)]
    have h4 : (k : ℝ) * (4 / (1 - α)) ≤ Real.exp 2 * (1 / (1 - α)) * (k : ℝ) := by
      calc
        (k : ℝ) * (4 / (1 - α)) = 4 * ((1 / (1 - α)) * (k : ℝ)) := by ring
        _ ≤ Real.exp 2 * ((1 / (1 - α)) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right four_le_exp_two (by positivity)
        _ = Real.exp 2 * (1 / (1 - α)) * (k : ℝ) := by ring
    have hcard_mul : (I.card : ℝ) * (4 / (1 - α)) ≤ (k : ℝ) * (4 / (1 - α)) :=
      mul_le_mul_of_nonneg_right hI_le (by positivity)
    exact hcard_mul.trans (h4.trans (h_exp.symm ▸ Real.exp_le_exp.mpr hm_div4))
  have h_ν'_bound :
      ∫ p, posteriorFailureProbAt ν' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          ((2 * c₀ + 1) * η) ∂μAW ≤
        Real.exp (-((m : ℝ) / 4) * (1 + 8 * κ * (κ + 2))) := by
    calc
      ∫ p, posteriorFailureProbAt ν' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          ((2 * c₀ + 1) * η) ∂μAW
          = ∑ i ∈ I, q i * ∫ p, posteriorFailureProbAt (Γ i)
              (gaussianPosteriorKernel hm hσ ν) p.1 p.2 ((2 * c₀ + 1) * η) ∂μAW := h_split_ν'
      _ ≤ ∑ _i ∈ I, (4 / (1 - α)) * Real.exp (-((m : ℝ) / 2) * (1 + 8 * κ * (κ + 2))) :=
          Finset.sum_le_sum h_comp
      _ = ((I.card : ℝ) * (4 / (1 - α))) *
            Real.exp (-((m : ℝ) / 2) * (1 + 8 * κ * (κ + 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ Real.exp ((m : ℝ) / 4) * Real.exp (-((m : ℝ) / 2) * (1 + 8 * κ * (κ + 2))) :=
          mul_le_mul_of_nonneg_right h_pref_le (Real.exp_nonneg _)
      _ ≤ Real.exp (-((m : ℝ) / 4) * (1 + 8 * κ * (κ + 2))) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1κ : 1 ≤ 1 + 8 * κ * (κ + 2) := by nlinarith
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) / 4 := by positivity
          have hmul : (m : ℝ) / 4 * 1 ≤ (m : ℝ) / 4 * (1 + 8 * κ * (κ + 2)) :=
            mul_le_mul_of_nonneg_left h1κ hm_nn
          linarith
  have h_transfer := wassersteinInf_posterior_transfer_kernel hm hε0 hσ μ' ν' hW
    (gaussianPosteriorKernel hm hσ ν) (d := (2 * c₀ + 1) * η)
  have h_exp_pref : 4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2) ≤
      ((m : ℝ) / 4) * (8 * κ * (κ + 2)) := by
    have h_ratio : ε * (ε + 2 * σ) ≤ (κ * σ) * ((κ + 2) * σ) :=
      mul_le_mul hεκ (by linarith) (by positivity) (by positivity)
    have hmul : 4 * ε * (ε + 2 * σ) * (m : ℝ) ≤ 2 * (m : ℝ) * κ * (κ + 2) * (2 * σ ^ 2) := by
      have h1 : 4 * ((κ * σ) * ((κ + 2) * σ)) * (m : ℝ) =
          2 * (m : ℝ) * κ * (κ + 2) * (2 * σ ^ 2) := by ring
      have h2 := mul_le_mul_of_nonneg_left h_ratio (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ))
      linarith
    rw [div_le_iff₀ (by positivity : 0 < 2 * σ ^ 2)]
    linarith [show 2 * (m : ℝ) * κ * (κ + 2) = ((m : ℝ) / 4) * (8 * κ * (κ + 2)) from by ring]
  have h_second : Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2)) *
        ∫ p, posteriorFailureProbAt ν' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          ((2 * c₀ + 1) * η) ∂μAW ≤
      Real.exp (-(m : ℝ) / 4) := by
    calc
      Real.exp (4 * ε * (ε + 2 * σ) * (m : ℝ) / (2 * σ ^ 2)) *
          ∫ p, posteriorFailureProbAt ν' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
            ((2 * c₀ + 1) * η) ∂μAW
          ≤ Real.exp (((m : ℝ) / 4) * (8 * κ * (κ + 2))) *
              Real.exp (-((m : ℝ) / 4) * (1 + 8 * κ * (κ + 2))) :=
            mul_le_mul (Real.exp_le_exp.mpr h_exp_pref) h_ν'_bound
              (integral_nonneg fun _ => posteriorFailureProbAt_nonneg _ _ _ _ _)
              (Real.exp_nonneg _)
      _ = Real.exp (-(m : ℝ) / 4) := by rw [← Real.exp_add]; congr 1; ring
  have h_first : 2 * (4 * Real.exp (-3)) ^ ((m : ℝ) / 2) ≤ 2 * Real.exp (-(m : ℝ) / 4) := by
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have h4e : 4 * Real.exp (-3) ≤ Real.exp (-1) := by
      have hexp : Real.exp 2 * Real.exp (-3) = Real.exp (-1) := by
        rw [← Real.exp_add]; norm_num
      have hmul := mul_le_mul_of_nonneg_right four_le_exp_two (Real.exp_pos (-3)).le
      linarith
    calc
      (4 * Real.exp (-3)) ^ ((m : ℝ) / 2)
          ≤ (Real.exp (-1)) ^ ((m : ℝ) / 2) :=
            Real.rpow_le_rpow (by positivity) h4e (by positivity)
      _ = Real.exp (-(m : ℝ) / 2) := by
          rw [← Real.exp_mul]
          congr 1; ring
      _ ≤ Real.exp (-(m : ℝ) / 4) := Real.exp_le_exp.mpr (by linarith)
  have hm_ge16 : (16 : ℝ) ≤ m := by linarith
  have h3_le_exp : (3 : ℝ) ≤ Real.exp ((m : ℝ) / 8) := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) / 8 := by linarith
    exact (by linarith [four_le_exp_two] : (3 : ℝ) ≤ Real.exp 2).trans (Real.exp_le_exp.mpr h2)
  have h_final : 3 * Real.exp (-(m : ℝ) / 4) ≤ Real.exp (-(m : ℝ) / 8) := by
    have hmul : 3 * Real.exp (-(m : ℝ) / 8) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h3_le_exp (Real.exp_nonneg (-(m : ℝ) / 8))
      rwa [← Real.exp_add, show (m : ℝ) / 8 + -(m : ℝ) / 8 = 0 by ring, Real.exp_zero] at this
    calc
      3 * Real.exp (-(m : ℝ) / 4)
          = (3 * Real.exp (-(m : ℝ) / 8)) * Real.exp (-(m : ℝ) / 8) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 1 * Real.exp (-(m : ℝ) / 8) := mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)
      _ = Real.exp (-(m : ℝ) / 8) := one_mul _
  exact (h_transfer.trans (add_le_add h_first h_second)).trans (by linarith)

private lemma one_le_of_approxCoveringNumber_le {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] {r δ : ℝ} (hδ : δ < 1) {μ : Measure E}
    {k : ℕ} (hk : approxCoveringNumber r δ μ ≤ k) :
    1 ≤ k := by
  obtain ⟨m₀, hm₀k, x, hx⟩ := exists_centers_of_approxCoveringNumber_le hk
  have hm₀_pos : 1 ≤ m₀ := by
    by_contra hm0
    have hz : m₀ = 0 := by omega
    subst hz
    simp only [Set.iUnion_of_empty, measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hx
    linarith
  exact hm₀_pos.trans hm₀k

/-- Proof-faithful Theorem 3.3 (`\label{thm: main}`, Section 3, `main.tex:631-650`; proof in
Appendix B, `main.tex:991-1111`): given `μ = (1 - δ) μ' + δ μ''`, `ν = (1 - α) ν' + α ν''`,
`W_∞(μ', ν') ≤ ε` with `0 ≤ ε ≤ κ σ`, and `min (Cov_{σ, 0}(μ')) (Cov_{σ, 0}(ν')) ≤ k`, if
`m ≥ 16 * (1 + log (1 / (1 - α)) + log k)`, then with probability at least `1 - exp(-m / 16)`
over `(A, w)`, posterior sampling with respect to `ν` satisfies
`Pr[‖x^* - x̂‖ ≥ (8 * exp(3 + 8 κ (κ + 2)) + 2) * (ε + σ)] ≤ δ + exp(-m / 16)`. -/
theorem main_theorem_inlier_covering {m n : ℕ} (hm : 1 ≤ m)
    {δ α σ ε κ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hεκ : ε ≤ κ * σ)
    (μ ν μ' μ'' ν' ν'' : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [IsProbabilityMeasure ν']
    (hμ : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'')
    (hν : ν = ENNReal.ofReal (1 - α) • ν' + ENNReal.ofReal α • ν'')
    (hW : TauCeti.wassersteinEDist ⊤ μ' ν' ≤ ENNReal.ofReal ε)
    {k : ℕ} (hcov : min (approxCoveringNumber σ 0 μ') (approxCoveringNumber σ 0 ν') ≤ k)
    (hm_meas : 16 * (1 + Real.log (1 / (1 - α)) + Real.log (k : ℝ)) ≤ (m : ℝ)) :
    let c_rad : ℝ := 8 * Real.exp (3 + 8 * κ * (κ + 2)) + 2
    1 - Real.exp (-(m : ℝ) / 16) ≤
      ((gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)).real
        {p | posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          (c_rad * (ε + σ)) ≤ δ + Real.exp (-(m : ℝ) / 16)} := by
  intro c_rad
  let μAW := (gaussianMatrixMeasure m n).prod (gaussianNoiseMeasure m σ)
  let c₀ : ℝ := 4 * Real.exp (3 + 8 * κ * (κ + 2))
  have hc₀_pos : 0 < c₀ := by positivity
  have hc_rad_eq : c_rad = 2 * c₀ + 2 := by dsimp only [c_rad, c₀]; ring
  have hk1 : 1 ≤ k := by
    rw [min_le_iff] at hcov
    rcases hcov with h1 | h2
    · exact one_le_of_approxCoveringNumber_le zero_lt_one h1
    · exact one_le_of_approxCoveringNumber_le zero_lt_one h2
  have h_inlier_exp :
      ∫ p, posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          (c_rad * (ε + σ)) ∂μAW ≤
        Real.exp (-(m : ℝ) / 8) := by
    have h_mono : ∀ (η : ℝ) (hη : (2 * c₀ + 1) * η + ε ≤ c_rad * (ε + σ)),
        ∫ p, posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
            (c_rad * (ε + σ)) ∂μAW ≤
          ∫ p, posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
            ((2 * c₀ + 1) * η + ε) ∂μAW := by
      intro η hη
      exact integral_mono
        (integrable_posteriorFailureProbAt σ μ' (gaussianPosteriorKernel hm hσ ν) _)
        (integrable_posteriorFailureProbAt σ μ' (gaussianPosteriorKernel hm hσ ν) _)
        fun p => posteriorFailureProbAt_antitone_radius μ' (gaussianPosteriorKernel hm hσ ν)
          p.1 p.2 hη
    rw [min_le_iff] at hcov
    rcases hcov with hcov_μ' | hcov_ν'
    · obtain ⟨m₀, I, xTilde, q, Γ, hm₀k, _, hq_pos, hq_sum, hν'_eq, hΓ_prob, hΓ_ae⟩ :=
        covering_coupling_mixture_decomp hε0 hcov_μ' hW
      have hΓ_ae_norm : ∀ i ∈ I, ∀ᵐ z ∂(Γ i), ‖z - xTilde i‖ ≤ σ + ε := fun i hi =>
        (hΓ_ae i hi).mono fun z hz => by simpa [dist_eq_norm] using hz
      have hrad : (2 * c₀ + 1) * (σ + ε) + ε ≤ c_rad * (ε + σ) := by
        rw [hc_rad_eq]; nlinarith
      exact (h_mono (σ + ε) hrad).trans (inlier_expectation_le_of_nu_decomp hm hα0 hα1 hσ hε0
        hεκ (by linarith) μ' ν ν' ν'' hν hW hk1 I xTilde q Γ hm₀k hq_pos hq_sum hν'_eq
        hΓ_prob hΓ_ae_norm hm_meas)
    · have hW_self : TauCeti.wassersteinEDist ⊤ ν' ν' ≤ ENNReal.ofReal 0 := by
        rw [TauCeti.wassersteinEDist_self_of_measurable_edist continuous_edist.measurable]
        simp
      obtain ⟨m₀, I, xTilde, q, Γ, hm₀k, _, hq_pos, hq_sum, hν'_eq, hΓ_prob, hΓ_ae⟩ :=
        covering_coupling_mixture_decomp le_rfl hcov_ν' hW_self
      have hΓ_ae_norm : ∀ i ∈ I, ∀ᵐ z ∂(Γ i), ‖z - xTilde i‖ ≤ σ := fun i hi =>
        (hΓ_ae i hi).mono fun z hz => by simpa [dist_eq_norm, add_zero] using hz
      have hrad : (2 * c₀ + 1) * σ + ε ≤ c_rad * (ε + σ) := by
        rw [hc_rad_eq]; nlinarith
      exact (h_mono σ hrad).trans (inlier_expectation_le_of_nu_decomp hm hα0 hα1 hσ hε0
        hεκ le_rfl μ' ν ν' ν'' hν hW hk1 I xTilde q Γ hm₀k hq_pos hq_sum hν'_eq
        hΓ_prob hΓ_ae_norm hm_meas)
  let t : ℝ := Real.exp (-(m : ℝ) / 16)
  have ht_pos : 0 < t := Real.exp_pos _
  have h_markov :
      t * μAW.real {p | t ≤ posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν)
          p.1 p.2 (c_rad * (ε + σ))} ≤
        Real.exp (-(m : ℝ) / 8) :=
    (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) =>
        posteriorFailureProbAt_nonneg μ' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
          (c_rad * (ε + σ)))
      (integrable_posteriorFailureProbAt σ μ' (gaussianPosteriorKernel hm hσ ν)
        (c_rad * (ε + σ))) t).trans h_inlier_exp
  have h_bad_le :
      μAW.real {p | t ≤ posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν)
          p.1 p.2 (c_rad * (ε + σ))} ≤ t := by
    have hdiv : Real.exp (-(m : ℝ) / 8) / t = t := by
      dsimp only [t]
      rw [← Real.exp_sub]
      congr 1; ring
    calc
      μAW.real {p | t ≤ posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν)
          p.1 p.2 (c_rad * (ε + σ))}
          = (t * μAW.real {p | t ≤ posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν)
              p.1 p.2 (c_rad * (ε + σ))}) / t := by field_simp [ht_pos.ne']
      _ ≤ Real.exp (-(m : ℝ) / 8) / t := div_le_div_of_nonneg_right h_markov ht_pos.le
      _ = t := hdiv
  let Good : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) :=
    {p | posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
      (c_rad * (ε + σ)) ≤ δ + t}
  let Bad' : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) :=
    {p | t ≤ posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
      (c_rad * (ε + σ))}
  have hBad'_meas : MeasurableSet Bad' :=
    measurableSet_le measurable_const
      (measurable_posteriorFailureProbAt_uncurry μ' (gaussianPosteriorKernel hm hσ ν)
        (c_rad * (ε + σ)))
  have h_sub : Bad'ᶜ ⊆ Good := by
    intro p hp
    change ¬ t ≤ posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
      (c_rad * (ε + σ)) at hp
    push Not at hp
    change posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
      (c_rad * (ε + σ)) ≤ δ + t
    rw [posteriorFailureProbAt_add_smul μ μ' μ'' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
      (c_rad * (ε + σ)) hδ0 hδ1 hμ]
    have h1 : (1 - δ) * posteriorFailureProbAt μ' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
        (c_rad * (ε + σ)) ≤ 1 * t :=
      mul_le_mul (by linarith) hp.le (posteriorFailureProbAt_nonneg _ _ _ _ _) zero_le_one
    have h2 : δ * posteriorFailureProbAt μ'' (gaussianPosteriorKernel hm hσ ν) p.1 p.2
        (c_rad * (ε + σ)) ≤ δ * 1 :=
      mul_le_mul_of_nonneg_left (posteriorFailureProbAt_le_one _ _ _ _ _) hδ0
    linarith
  have h_compl : μAW.real Bad'ᶜ = 1 - μAW.real Bad' := by
    have h1 := measureReal_add_measureReal_compl hBad'_meas (μ := μAW)
    rw [probReal_univ] at h1
    linarith
  have h_final : 1 - t ≤ μAW.real Bad'ᶜ := by linarith
  exact h_final.trans (measureReal_mono h_sub)

/-- Specialization of `main_theorem_inlier_covering` expressed in terms of Mathlib's abstract
posterior kernel `(gaussianMeasKernel A σ)†ν`: with probability at least `1 - exp(-m / 32)` over
the Gaussian measurement matrix `A`, the noise-averaged failure probability is at most
`δ + exp(-m / 16) + exp(-m / 32)`. -/
theorem main_theorem_inlier_covering_posterior {m n : ℕ} (hm : 1 ≤ m)
    {δ α σ ε κ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hσ : 0 < σ) (hε0 : 0 ≤ ε) (hεκ : ε ≤ κ * σ)
    (μ ν μ' μ'' ν' ν'' : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ'] [IsProbabilityMeasure μ'']
    [IsProbabilityMeasure ν']
    (hμ : μ = ENNReal.ofReal (1 - δ) • μ' + ENNReal.ofReal δ • μ'')
    (hν : ν = ENNReal.ofReal (1 - α) • ν' + ENNReal.ofReal α • ν'')
    (hW : TauCeti.wassersteinEDist ⊤ μ' ν' ≤ ENNReal.ofReal ε)
    {k : ℕ} (hcov : min (approxCoveringNumber σ 0 μ') (approxCoveringNumber σ 0 ν') ≤ k)
    (hm_meas : 16 * (1 + Real.log (1 / (1 - α)) + Real.log (k : ℝ)) ≤ (m : ℝ)) :
    let c_rad : ℝ := 8 * Real.exp (3 + 8 * κ * (κ + 2)) + 2
    1 - Real.exp (-(m : ℝ) / 32) ≤
      (gaussianMatrixMeasure m n).real
        {A | ∫ x, ∫ y, (((gaussianMeasKernel A σ)†ν) y).real
            {xHat | c_rad * (ε + σ) ≤ ‖x - xHat‖}
            ∂(gaussianMeasKernel A σ x) ∂μ ≤
          δ + Real.exp (-(m : ℝ) / 16) + Real.exp (-(m : ℝ) / 32)} := by
  intro c_rad
  let μA := gaussianMatrixMeasure m n
  let μW := gaussianNoiseMeasure m σ
  let r := c_rad * (ε + σ)
  let t := Real.exp (-(m : ℝ) / 16)
  let s := Real.exp (-(m : ℝ) / 32)
  have hs_pos : 0 < s := Real.exp_pos _
  have h_main := main_theorem_inlier_covering hm hδ0 hδ1 hα0 hα1 hσ hε0 hεκ μ ν μ' μ'' ν' ν''
    hμ hν hW hcov hm_meas
  let Bad : Set (Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m)) :=
    {p | δ + t < posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2 r}
  have hBad_meas : MeasurableSet Bad :=
    measurableSet_lt measurable_const
      (measurable_posteriorFailureProbAt_uncurry μ (gaussianPosteriorKernel hm hσ ν) r)
  have hGood_eq : {p : Matrix (Fin m) (Fin n) ℝ × EuclideanSpace ℝ (Fin m) |
      posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) p.1 p.2
        (c_rad * (ε + σ)) ≤ δ + Real.exp (-(m : ℝ) / 16)} = Badᶜ := by
    ext p; simp [Bad, r, t]
  have hBad_le : (μA.prod μW).real Bad ≤ t := by
    have h1 := measureReal_add_measureReal_compl hBad_meas (μ := μA.prod μW)
    rw [probReal_univ] at h1
    dsimp only at h_main
    rw [hGood_eq] at h_main
    linarith
  let f : Matrix (Fin m) (Fin n) ℝ → ℝ := fun A => μW.real (Prod.mk A ⁻¹' Bad)
  have hf_meas : Measurable f :=
    (measurable_measure_prodMk_left hBad_meas).ennreal_toReal
  have hf_int : Integrable f μA :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 (ae_of_all _ fun _ => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hf_eq : ∫ A, f A ∂μA = (μA.prod μW).real Bad := by
    have hl : ∫⁻ A, μW (Prod.mk A ⁻¹' Bad) ∂μA = ENNReal.ofReal (∫ A, f A ∂μA) := by
      rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun _ => measureReal_nonneg)]
      refine lintegral_congr fun A => ?_
      dsimp only [f]
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [Measure.real, Measure.prod_apply hBad_meas, hl,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => measureReal_nonneg)]
  have h_markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg)
    hf_int s
  have hA_bad_le : μA.real {A | s ≤ f A} ≤ s := by
    have hdiv : t / s = s := by
      dsimp only [t, s]
      rw [← Real.exp_sub]
      congr 1; ring
    have h1 : s * μA.real {A | s ≤ f A} ≤ t := h_markov.trans (hf_eq.symm ▸ hBad_le)
    calc
      μA.real {A | s ≤ f A} = (s * μA.real {A | s ≤ f A}) / s := by field_simp [hs_pos.ne']
      _ ≤ t / s := div_le_div_of_nonneg_right h1 hs_pos.le
      _ = s := hdiv
  have hA_bad_meas : MeasurableSet {A | s ≤ f A} := measurableSet_le measurable_const hf_meas
  have h_A_good : 1 - s ≤ μA.real {A | s ≤ f A}ᶜ := by
    have h1 := measureReal_add_measureReal_compl hA_bad_meas (μ := μA)
    rw [probReal_univ] at h1
    linarith
  refine h_A_good.trans (measureReal_mono fun A hA => ?_)
  change ¬ s ≤ f A at hA
  push Not at hA
  change ∫ x, ∫ y, (((gaussianMeasKernel A σ)†ν) y).real {xHat | r ≤ ‖x - xHat‖}
      ∂(gaussianMeasKernel A σ x) ∂μ ≤ δ + t + s
  rw [← integral_noise_posteriorFailureProbAt_eq_posterior hm hσ ν μ A r]
  let failA : EuclideanSpace ℝ (Fin m) → ℝ := fun w =>
    posteriorFailureProbAt μ (gaussianPosteriorKernel hm hσ ν) A w r
  have hfailA_meas : Measurable failA :=
    (measurable_posteriorFailureProbAt_uncurry μ (gaussianPosteriorKernel hm hσ ν) r).comp
      (measurable_const.prodMk measurable_id)
  have hfailA_int : Integrable failA μW :=
    Integrable.of_bound hfailA_meas.aestronglyMeasurable 1 (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (posteriorFailureProbAt_nonneg _ _ _ _ _)]
      exact posteriorFailureProbAt_le_one _ _ _ _ _)
  let BA : Set (EuclideanSpace ℝ (Fin m)) := Prod.mk A ⁻¹' Bad
  have hBA : MeasurableSet BA := measurable_prodMk_left hBad_meas
  have h_bound : ∀ w, failA w ≤ BA.indicator (fun _ => (1 : ℝ)) w + (δ + t) := by
    intro w
    by_cases hw : w ∈ BA
    · rw [Set.indicator_of_mem hw]
      have h1 : failA w ≤ 1 := posteriorFailureProbAt_le_one _ _ _ _ _
      have h2 : 0 ≤ δ + t := by linarith [Real.exp_pos (-(m : ℝ) / 16)]
      linarith
    · rw [Set.indicator_of_notMem hw, zero_add]
      have hnot : ¬ δ + t < failA w := hw
      exact not_lt.mp hnot
  have hint_rhs : Integrable (fun w => BA.indicator (fun _ => (1 : ℝ)) w + (δ + t)) μW :=
    ((integrable_const (1 : ℝ)).indicator hBA).add (integrable_const _)
  calc
    ∫ w, failA w ∂μW
        ≤ ∫ w, (BA.indicator (fun _ => (1 : ℝ)) w + (δ + t)) ∂μW :=
          integral_mono hfailA_int hint_rhs h_bound
    _ = μW.real BA + (δ + t) := by
          rw [integral_add ((integrable_const (1 : ℝ)).indicator hBA) (integrable_const _),
            integral_indicator hBA, setIntegral_const, smul_eq_mul, mul_one,
            integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ δ + t + s := by linarith

end Papers.arxiv_2108_01368

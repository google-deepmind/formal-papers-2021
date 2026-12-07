module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2107_01833.BufferPreempt.Distribution
public import Papers.arxiv_2107_01833.Moments.Bufferless

/-!
# Buffered Preemptive Relay AoI Moments, Variances, and Analytical Comparisons

This module formalizes the steady-state Age of Information (AoI) expectation, second moment, and
variance of the size-1 buffered preemptive relay status updating system ($\Delta_B^P$) from
Section V (Corollary 1, Equation (26), and Equation (27)) and Appendix F (Equations (95)–(96)) of
`arXiv:2107.01833v2`, together with universal mean comparisons across $(0, 1)^4$, complete
benchmark verification of Section VI's four-way mean and variance chains (Equations (31)–(32)) at
$(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, and genuine-carrier parameter-dependence
counterexamples under standard Lean axioms.

Because Corollary 1, Equation (26) inherits apparent simple poles on the resonant locus
$\delta = (\delta + \eta)(1 - P_3)$ from Theorem 9 (Equations (21)–(22)), we prove both:
1. Unconditional pole-free rational closed forms for the first and second moments of `aoiPMFBP`
   valid across every $(p, P_1, P_2, P_3) \in (0, 1)^4$, and
2. Exact agreement with Equation (26) and the corresponding non-resonant second-moment and
   variance expressions whenever $\delta \ne (\delta + \eta)(1 - P_3)$, bridged to canonical
   Bochner integrals `∫` and `ProbabilityTheory.variance` on `(aoiDistributionBP ...).toMeasure`
   and `(stationaryPMFBP ...).toMeasure`.

## Main declarations

* $\Delta_B^P$ moments, variance, and canonical measure-theoretic bridges:
  `hasSum_aoiMean_aoiPMFBP`, `summable_aoiMean_aoiPMFBP`, `aoiMean_aoiPMFBP_poleFree`,
  `aoiMean_aoiPMFBP_eq`, `hasSum_aoiSecondMoment_aoiPMFBP`, `summable_aoiSecondMoment_aoiPMFBP`,
  `aoiSecondMoment_aoiPMFBP_poleFree`, `aoiSecondMoment_aoiPMFBP_eq`,
  `aoiVariance_aoiPMFBP_eq_sub`, `integral_aoiDistributionBP_eq_poleFree`,
  `integral_aoiDistributionBP_eq`, `integral_stationaryPMFBP_fst_eq_poleFree`,
  `integral_stationaryPMFBP_fst_eq`, `integral_sq_aoiDistributionBP_eq_poleFree`,
  `integral_sq_aoiDistributionBP_eq`, `variance_aoiDistributionBP_eq_aoiVariance`,
  `variance_aoiDistributionBP_eq`, `variance_stationaryPMFBP_fst_eq`.
* Universal strict mean inequalities across all $(p, P_1, P_2, P_3) \in (0, 1)^4$:
  `aoiMean_bp_sub_nbp`, `aoiMean_nbp_lt_bp`, `integral_aoiDistributionNBP_lt_BP`,
  `aoiMean_nonRelay_sub_bp`, `aoiMean_bp_lt_nonRelay`, `integral_aoiDistributionBP_lt_nonRelay`.
* Benchmark $(2/5, 1/4, 1/3, 1/3)$ evaluations, four-way chains, and counterexamples:
  `aoiMean_bp_benchmark`, `aoiSecondMoment_bp_benchmark`, `aoiVariance_bp_benchmark`,
  `integral_aoiDistribution_chain_benchmark`, `variance_aoiDistribution_chain_benchmark`,
  `integral_aoiDistributionNBNP_lt_BP_counterexample`,
  `variance_aoiDistributionBP_lt_NBP_counterexample`.

## Source correspondence

* Section V, Corollary 1, Equation (26) and Appendix F, Equations (95)–(96): average AoI
  $\mathbb{E}[\Delta_B^P]$ (`aoiMean_aoiPMFBP_eq`, `integral_aoiDistributionBP_eq`,
  `aoiMean_aoiPMFBP_poleFree`).
* Section V, Equation (27): second moment $\mathbb{E}[(\Delta_B^P)^2]$ and variance
  $\mathrm{Var}[\Delta_B^P]$ (`aoiSecondMoment_aoiPMFBP_eq`, `integral_sq_aoiDistributionBP_eq`,
  `aoiVariance_aoiPMFBP_eq_sub`, `variance_aoiDistributionBP_eq`).
* Section VI, Equations (31)–(32): universal strict inequalities
  $\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta_B^P] < \mathbb{E}[\Delta]$ across $(0, 1)^4$ and
  the complete four-way mean and variance chains at $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$.

## Formalization Notes

* Corollary 1, Equation (26) divides individual terms by $\delta - (\delta + \eta)(1 - P_3)$
  without stating non-resonance; canceling the singular parts yields the smooth pole-free rational
  expectation `aoiMean_aoiPMFBP_poleFree` valid across all $(p, P_1, P_2, P_3) \in (0, 1)^4$.
* Section VI, Equations (31) and (32) display the four-way simulation orderings
  $\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta_B^P] < \mathbb{E}[\Delta_{NB}^{NP}] <
  \mathbb{E}[\Delta]$ and
  $\mathrm{Var}[\Delta_{NB}^P] < \mathrm{Var}[\Delta_B^P] < \mathrm{Var}[\Delta_{NB}^{NP}] <
  \mathrm{Var}[\Delta]$ without restricting to the plotted parameter regime. While
  $\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta_B^P] < \mathbb{E}[\Delta]$ holds for all
  $(p, P_1, P_2, P_3) \in (0, 1)^4$, `integral_aoiDistributionNBNP_lt_BP_counterexample` exhibits
  $\mathbb{E}[\Delta_{NB}^{NP}] < \mathbb{E}[\Delta_B^P]$ at $(1/2, 1/30, 1/2, 1/15)$ and
  `variance_aoiDistributionBP_lt_NBP_counterexample` exhibits
  $\mathrm{Var}[\Delta_B^P] < \mathrm{Var}[\Delta_{NB}^P]$ at $(1/5, 1/20, 9/20, 2/5)$ (both
  satisfying $0 < P_1 < P_3 < P_2 < 1$).
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Auxiliary Parameter Bounds and Reduced Identities for `sBP` and `sTildeBP` -/

private lemma bp_rate_bounds {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    |delta p P₁ P₂| < 1 ∧
      |(delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)| < 1 ∧
      |delta p P₁ P₂ * (1 - P₃)| < 1 ∧
      1 - delta p P₁ P₂ ≠ 0 ∧
      1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0 ∧
      1 - delta p P₁ P₂ * (1 - P₃) ≠ 0 ∧
      1 - P₃ ≠ 0 := by
  have hδ_abs := abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
  have hq_abs : |(delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)| < 1 := by
    rw [delta_add_eta]
    exact abs_one_sub_p_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₃₀ hP₃₁
  have hr_abs : |delta p P₁ P₂ * (1 - P₃)| < 1 := by
    simpa only [delta₁_def, mul_comm (1 - P₃)] using
      abs_delta₁_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have h1δ : 1 - delta p P₁ P₂ ≠ 0 := (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀).ne'
  have h1q : 1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0 := by
    rw [delta_add_eta]
    exact (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁).ne'
  have h1r : 1 - delta p P₁ P₂ * (1 - P₃) ≠ 0 := by
    have hpos := one_sub_delta₁_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁
    rw [delta₁_def, mul_comm (1 - P₃)] at hpos
    exact hpos.ne'
  exact ⟨hδ_abs, hq_abs, hr_abs, h1δ, h1q, h1r, (sub_pos.mpr hP₃₁).ne'⟩

private def denomSBPRed (p P₁ P₂ P₃ : ℝ) : ℝ :=
  (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 - delta p P₁ P₂ * eta p P₁ P₂ * P₃ * (1 - P₃)

private lemma denomSBP_eq_mul_red (p P₁ P₂ P₃ : ℝ) :
    denomSBP p P₁ P₂ P₃ = (1 - delta p P₁ P₂) * denomSBPRed p P₁ P₂ P₃ := by
  rw [denomSBP_def, denomSBPRed, delta₁_def]; ring

private lemma denomSBPRed_pos {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) :
    0 < denomSBPRed p P₁ P₂ P₃ := by
  have hpos := denomSBP_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀
  rw [denomSBP_eq_mul_red] at hpos
  exact pos_of_mul_pos_right hpos (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀).le

private lemma one_sub_sBP_eq_red {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) :
    1 - sBP p P₁ P₂ P₃ =
      eta p P₁ P₂ * (1 - delta p P₁ P₂ * (1 - P₃)) / denomSBPRed p P₁ P₂ P₃ := by
  have h1δ : 1 - delta p P₁ P₂ ≠ 0 := (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀).ne'
  have hD : denomSBPRed p P₁ P₂ P₃ ≠ 0 :=
    (denomSBPRed_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀).ne'
  rw [one_sub_sBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀, denomSBP_eq_mul_red, delta₁_def]
  field_simp

private lemma sTildeBP_eq_red {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1) (hP₃₀ : 0 < P₃) :
    sTildeBP p P₁ P₂ P₃ =
      eta p P₁ P₂ * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
        (1 - delta p P₁ P₂ * (1 - P₃) + delta p P₁ P₂ * P₃) /
        denomSBPRed p P₁ P₂ P₃ := by
  have hD : denomSBPRed p P₁ P₂ P₃ ≠ 0 :=
    (denomSBPRed_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀).ne'
  have hs : sBP p P₁ P₂ P₃ = 1 - (1 - sBP p P₁ P₂ P₃) := by ring
  rw [sTildeBP_def, hs, one_sub_sBP_eq_red hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀]
  field_simp
  rw [denomSBPRed]; ring

private lemma mul_eq_one_sub_delta_sub_eta (p P₁ P₂ : ℝ) :
    p * P₁ = 1 - delta p P₁ P₂ - eta p P₁ P₂ := by
  linarith [one_sub_delta p P₁ P₂]

private lemma bp_singular_mean_eq {p P₁ P₂ P₃ : ℝ} (h1δ : 1 - delta p P₁ P₂ ≠ 0)
    (h1q : 1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0) (h1P₃ : 1 - P₃ ≠ 0)
    (hsub : delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0) :
    (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
        ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
          (1 - delta p P₁ P₂) ^ 2) -
      ((p * P₁ * eta p P₁ P₂ * (1 - P₃) + delta p P₁ P₂ * eta p P₁ P₂ * P₃) /
        ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) * (1 - P₃))) /
        (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 =
    1 / (1 - delta p P₁ P₂) +
      eta p P₁ P₂ * (2 - delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
        ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) -
      (eta p P₁ P₂ / (1 - P₃)) /
        (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 := by
  rw [← one_sub_delta p P₁ P₂, mul_eq_one_sub_delta_sub_eta p P₁ P₂]
  field_simp; ring

private lemma bp_singular_secondMoment_eq {p P₁ P₂ P₃ : ℝ} (h1δ : 1 - delta p P₁ P₂ ≠ 0)
    (h1q : 1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0) (h1P₃ : 1 - P₃ ≠ 0)
    (hsub : delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0) :
    (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) *
        (1 + delta p P₁ P₂) /
        ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
          (1 - delta p P₁ P₂) ^ 3) -
      ((p * P₁ * eta p P₁ P₂ * (1 - P₃) + delta p P₁ P₂ * eta p P₁ P₂ * P₃) /
        ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) * (1 - P₃))) *
        (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
        (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 =
    (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
      eta p P₁ P₂ * (1 - delta p P₁ P₂) *
        ((1 + delta p P₁ P₂) /
            ((1 - delta p P₁ P₂) ^ 3 * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))) +
          2 / ((1 - delta p P₁ P₂) ^ 2 *
            (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) +
          (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
            ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3)) -
      (eta p P₁ P₂ / (1 - P₃)) *
        (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
        (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 := by
  rw [← one_sub_delta p P₁ P₂, mul_eq_one_sub_delta_sub_eta p P₁ P₂]
  field_simp; ring

/-! ### Mean, Second Moment, and Variance of $\Delta_B^P$ (Corollary 1 Eq. (26), Eq. (27)) -/

private lemma hasSum_aoiMean_aoiPMFBP_raw {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFBP p P₁ P₂ P₃ (m + 1))
      (1 / (1 - delta p P₁ P₂) +
        eta p P₁ P₂ * (2 - delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) -
        (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) /
          (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 +
        c₂BP p P₁ P₂ P₃ / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + delta p P₁ P₂ * (1 - P₃)) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
        P₃ * sTildeBP p P₁ P₂ P₃ *
          (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3)) := by
  obtain ⟨hδ_abs, hq_abs, hr_abs, h1δ, h1q, h1r, h1P₃⟩ :=
    bp_rate_bounds hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  by_cases hres : delta p P₁ P₂ = (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)
  · have hδ_ne : delta p P₁ P₂ ≠ 0 := (delta_pos hp₀ hp₁ hP₁₁ hP₂₁).ne'
    set a₀ := 1 - delta p P₁ P₂ - eta p P₁ P₂ * (1 - delta p P₁ P₂) / delta p P₁ P₂ -
      (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃)
    set a₁ := c₂BP p P₁ P₂ P₃
    set a₂ := (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃)
    set a₃ := P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃) +
      eta p P₁ P₂ * (1 - delta p P₁ P₂) / delta p P₁ P₂
    have hsum := ((((hasSum_succ_mul_pow hδ_abs).mul_left a₀).add
      ((hasSum_succ_mul_pow hr_abs).mul_left a₁)).add
      ((hasSum_succ_sq_mul_pow hr_abs).mul_left a₂)).add
      ((hasSum_succ_sq_mul_pow hδ_abs).mul_left a₃)
    have hval :
        a₀ * (1 / (1 - delta p P₁ P₂) ^ 2) +
          a₁ * (1 / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2) +
          a₂ * ((1 + delta p P₁ P₂ * (1 - P₃)) / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
          a₃ * ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) =
        1 / (1 - delta p P₁ P₂) +
          eta p P₁ P₂ * (2 - delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
            ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) -
          (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) /
            (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 +
          c₂BP p P₁ P₂ P₃ / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
          (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
            (1 + delta p P₁ P₂ * (1 - P₃)) /
            ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
          P₃ * sTildeBP p P₁ P₂ P₃ *
            (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
            ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3) := by
      dsimp [a₀, a₁, a₂, a₃]
      rw [← hres]; field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFBP_eq_resonant hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hres (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel]
    dsimp [a₀, a₁, a₂, a₃]; ring
  · have hsub : delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0 :=
      sub_ne_zero.mpr hres
    set a₀ := (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
      (delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))
    set a₁ := c₁BP p P₁ P₂ P₃
    set a₂ := c₂BP p P₁ P₂ P₃
    set a₃ := (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃)
    set a₄ := P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃)
    have hsum := (((((hasSum_succ_mul_pow hδ_abs).mul_left a₀).sub
      ((hasSum_succ_mul_pow hq_abs).mul_left a₁)).add
      ((hasSum_succ_mul_pow hr_abs).mul_left a₂)).add
      ((hasSum_succ_sq_mul_pow hr_abs).mul_left a₃)).add
      ((hasSum_succ_sq_mul_pow hq_abs).mul_left a₄)
    have hval :
        a₀ * (1 / (1 - delta p P₁ P₂) ^ 2) -
          a₁ * (1 / (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) +
          a₂ * (1 / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2) +
          a₃ * ((1 + delta p P₁ P₂ * (1 - P₃)) / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
          a₄ * ((1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
            (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3) =
        1 / (1 - delta p P₁ P₂) +
          eta p P₁ P₂ * (2 - delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
            ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) -
          (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) /
            (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 +
          c₂BP p P₁ P₂ P₃ / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
          (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
            (1 + delta p P₁ P₂ * (1 - P₃)) /
            ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
          P₃ * sTildeBP p P₁ P₂ P₃ *
            (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
            ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3) := by
      dsimp [a₀, a₁, a₂, a₃, a₄]
      rw [div_mul_div_comm, mul_one, mul_one_div, mul_one_div, div_mul_div_comm, div_mul_div_comm,
        c₁BP_eq_add_c₁BPReg]
      linear_combination bp_singular_mean_eq h1δ h1q h1P₃ hsub
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFBP_eq hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hres (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel]
    dsimp [a₀, a₁, a₂, a₃, a₄]; ring

/-- Unconditional `HasSum` evaluation of the first-moment series of `aoiPMFBP` to its compact
pole-free rational closed form across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_aoiMean_aoiPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFBP p P₁ P₂ P₃ (m + 1))
      (1 / (1 - (1 - p * P₁) * (1 - P₃)) +
        (1 - p * P₁) * P₃ / (1 - (1 - p * P₁) * (1 - P₃)) *
          (1 / (1 - delta p P₁ P₂) -
            (eta p P₁ P₂ - (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃) /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 -
            (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
            sTildeBP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 -
            (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * P₃ /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2)) := by
  have hraw := hasSum_aoiMean_aoiPMFBP_raw hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  obtain ⟨_, _, _, h1δ, h1q, h1r, h1P₃⟩ :=
    bp_rate_bounds hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hη : eta p P₁ P₂ ≠ 0 := (eta_pos hp₀ hP₁₁ hP₂₀).ne'
  have hD : denomSBPRed p P₁ P₂ P₃ ≠ 0 :=
    (denomSBPRed_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀).ne'
  convert hraw using 1
  rw [← delta_add_eta p P₁ P₂, c₁BPReg_def, c₂BP_def,
    one_sub_sBP_eq_red hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀,
    sTildeBP_eq_red hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀]
  have hD_def : denomSBPRed p P₁ P₂ P₃ =
      (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 - delta p P₁ P₂ * eta p P₁ P₂ * P₃ * (1 - P₃) := rfl
  rw [hD_def] at hD ⊢
  set δ := delta p P₁ P₂
  set η := eta p P₁ P₂
  field_simp; ring

/-- Unconditional summability of the first-moment series of `aoiPMFBP` on $(0, 1)^4$. -/
theorem summable_aoiMean_aoiPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFBP p P₁ P₂ P₃ (m + 1)) :=
  (hasSum_aoiMean_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).summable

/-- Pole-free closed-form average Age of Information $\mathbb{E}[\Delta_B^P]$ for the size-1
buffered preemptive relay system across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiMean_aoiPMFBP_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFBP p P₁ P₂ P₃) =
      1 / (1 - (1 - p * P₁) * (1 - P₃)) +
        (1 - p * P₁) * P₃ / (1 - (1 - p * P₁) * (1 - P₃)) *
          (1 / (1 - delta p P₁ P₂) -
            (eta p P₁ P₂ - (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃) /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 -
            (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
            sTildeBP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 -
            (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * P₃ /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2) := by
  rw [aoiMean_def]
  exact (hasSum_aoiMean_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Closed-form average Age of Information $\mathbb{E}[\Delta_B^P]$ for the size-1 buffered
preemptive relay system in the non-resonant regime $\delta \ne (\delta + \eta)(1 - P_3)$ on
$(0, 1)^4$. -/
theorem aoiMean_aoiPMFBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) :
    aoiMean (aoiPMFBP p P₁ P₂ P₃) =
      (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
            (1 - delta p P₁ P₂) ^ 2) -
        c₁BP p P₁ P₂ P₃ / (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 +
        c₂BP p P₁ P₂ P₃ / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + delta p P₁ P₂ * (1 - P₃)) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
        P₃ * sTildeBP p P₁ P₂ P₃ * (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3) := by
  rw [aoiMean_def, (hasSum_aoiMean_aoiPMFBP_raw hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq]
  obtain ⟨_, _, _, h1δ, h1q, h1r, h1P₃⟩ :=
    bp_rate_bounds hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hsub : delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0 :=
    sub_ne_zero.mpr hden
  rw [c₁BP_eq_add_c₁BPReg]
  linear_combination -(bp_singular_mean_eq h1δ h1q h1P₃ hsub)

/-- Unconditional `HasSum` evaluation of the second-moment series of `aoiPMFBP` to its pole-free
rational closed form across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_aoiSecondMoment_aoiPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * aoiPMFBP p P₁ P₂ P₃ (m + 1))
      ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
        eta p P₁ P₂ * (1 - delta p P₁ P₂) *
          ((1 + delta p P₁ P₂) /
              ((1 - delta p P₁ P₂) ^ 3 * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))) +
            2 / ((1 - delta p P₁ P₂) ^ 2 *
              (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) +
            (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
              ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3)) -
        (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) *
          (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 +
        c₂BP p P₁ P₂ P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
          (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
        P₃ * sTildeBP p P₁ P₂ P₃ *
          (1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4)) := by
  obtain ⟨hδ_abs, hq_abs, hr_abs, h1δ, h1q, h1r, h1P₃⟩ :=
    bp_rate_bounds hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  by_cases hres : delta p P₁ P₂ = (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)
  · have hδ_ne : delta p P₁ P₂ ≠ 0 := (delta_pos hp₀ hp₁ hP₁₁ hP₂₁).ne'
    set a₀ := 1 - delta p P₁ P₂ - eta p P₁ P₂ * (1 - delta p P₁ P₂) / delta p P₁ P₂ -
      (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃)
    set a₁ := c₂BP p P₁ P₂ P₃
    set a₂ := (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃)
    set a₃ := P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃) +
      eta p P₁ P₂ * (1 - delta p P₁ P₂) / delta p P₁ P₂
    have hsum := ((((hasSum_succ_sq_mul_pow hδ_abs).mul_left a₀).add
      ((hasSum_succ_sq_mul_pow hr_abs).mul_left a₁)).add
      ((hasSum_succ_cube_mul_pow hr_abs).mul_left a₂)).add
      ((hasSum_succ_cube_mul_pow hδ_abs).mul_left a₃)
    have hval :
        a₀ * ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) +
          a₁ * ((1 + delta p P₁ P₂ * (1 - P₃)) / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
          a₂ * ((1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
            (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
          a₃ * ((1 + 4 * delta p P₁ P₂ + (delta p P₁ P₂) ^ 2) /
            (1 - delta p P₁ P₂) ^ 4) =
        (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
          eta p P₁ P₂ * (1 - delta p P₁ P₂) *
            ((1 + delta p P₁ P₂) /
                ((1 - delta p P₁ P₂) ^ 3 * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))) +
              2 / ((1 - delta p P₁ P₂) ^ 2 *
                (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) +
              (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
                ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3)) -
          (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) *
            (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
            (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 +
          c₂BP p P₁ P₂ P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
            (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
          (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
            (1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
            ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
          P₃ * sTildeBP p P₁ P₂ P₃ *
            (1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
              ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
            ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4) := by
      dsimp [a₀, a₁, a₂, a₃]
      rw [← hres]; field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFBP_eq_resonant hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hres (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel]
    dsimp [a₀, a₁, a₂, a₃]; ring
  · have hsub : delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0 :=
      sub_ne_zero.mpr hres
    set a₀ := (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
      (delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))
    set a₁ := c₁BP p P₁ P₂ P₃
    set a₂ := c₂BP p P₁ P₂ P₃
    set a₃ := (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 / (1 - P₃)
    set a₄ := P₃ * sTildeBP p P₁ P₂ P₃ / (1 - P₃)
    have hsum := (((((hasSum_succ_sq_mul_pow hδ_abs).mul_left a₀).sub
      ((hasSum_succ_sq_mul_pow hq_abs).mul_left a₁)).add
      ((hasSum_succ_sq_mul_pow hr_abs).mul_left a₂)).add
      ((hasSum_succ_cube_mul_pow hr_abs).mul_left a₃)).add
      ((hasSum_succ_cube_mul_pow hq_abs).mul_left a₄)
    have hval :
        a₀ * ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) -
          a₁ * ((1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
            (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3) +
          a₂ * ((1 + delta p P₁ P₂ * (1 - P₃)) / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
          a₃ * ((1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
            (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
          a₄ * ((1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
              ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
            (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4) =
        (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
          eta p P₁ P₂ * (1 - delta p P₁ P₂) *
            ((1 + delta p P₁ P₂) /
                ((1 - delta p P₁ P₂) ^ 3 * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))) +
              2 / ((1 - delta p P₁ P₂) ^ 2 *
                (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) +
              (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
                ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3)) -
          (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) *
            (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
            (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 +
          c₂BP p P₁ P₂ P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
            (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
          (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
            (1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
            ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
          P₃ * sTildeBP p P₁ P₂ P₃ *
            (1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
              ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
            ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4) := by
      dsimp [a₀, a₁, a₂, a₃, a₄]
      rw [div_mul_div_comm, mul_div_assoc', mul_div_assoc', div_mul_div_comm, div_mul_div_comm,
        c₁BP_eq_add_c₁BPReg]
      linear_combination bp_singular_secondMoment_eq h1δ h1q h1P₃ hsub
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFBP_eq hp₀ hp₁ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hres (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel]
    dsimp [a₀, a₁, a₂, a₃, a₄]; ring

/-- Unconditional summability of the second-moment series of `aoiPMFBP` on $(0, 1)^4$. -/
theorem summable_aoiSecondMoment_aoiPMFBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * aoiPMFBP p P₁ P₂ P₃ (m + 1)) :=
  (hasSum_aoiSecondMoment_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).summable

/-- Pole-free closed-form second moment $\mathbb{E}[(\Delta_B^P)^2]$ of the size-1 buffered
preemptive relay system across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiSecondMoment_aoiPMFBP_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiSecondMoment (aoiPMFBP p P₁ P₂ P₃) =
      (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
        eta p P₁ P₂ * (1 - delta p P₁ P₂) *
          ((1 + delta p P₁ P₂) /
              ((1 - delta p P₁ P₂) ^ 3 * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))) +
            2 / ((1 - delta p P₁ P₂) ^ 2 *
              (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) +
            (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
              ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3)) -
        (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) *
          (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 +
        c₂BP p P₁ P₂ P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
          (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
        P₃ * sTildeBP p P₁ P₂ P₃ *
          (1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4) := by
  rw [aoiSecondMoment_def]
  exact (hasSum_aoiSecondMoment_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Closed-form second moment $\mathbb{E}[(\Delta_B^P)^2]$ of the size-1 buffered preemptive relay
system in the non-resonant regime $\delta \ne (\delta + \eta)(1 - P_3)$ on $(0, 1)^4$. -/
theorem aoiSecondMoment_aoiPMFBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) :
    aoiSecondMoment (aoiPMFBP p P₁ P₂ P₃) =
      (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) * (1 + delta p P₁ P₂) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
            (1 - delta p P₁ P₂) ^ 3) -
        c₁BP p P₁ P₂ P₃ * (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 +
        c₂BP p P₁ P₂ P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
          (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
        P₃ * sTildeBP p P₁ P₂ P₃ *
          (1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4) := by
  rw [aoiSecondMoment_aoiPMFBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  obtain ⟨_, _, _, h1δ, h1q, h1r, h1P₃⟩ :=
    bp_rate_bounds hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hsub : delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃) ≠ 0 :=
    sub_ne_zero.mpr hden
  rw [c₁BP_eq_add_c₁BPReg]
  linear_combination -(bp_singular_secondMoment_eq h1δ h1q h1P₃ hsub)

/-- Variance decomposition $\mathrm{Var}[\Delta_B^P] = \mathbb{E}[(\Delta_B^P)^2] -
(\mathbb{E}[\Delta_B^P])^2$ in terms of the non-resonant closed-form moments when
$\delta \ne (\delta + \eta)(1 - P_3)$ on $(0, 1)^4$. -/
theorem aoiVariance_aoiPMFBP_eq_sub {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) :
    aoiVariance (aoiPMFBP p P₁ P₂ P₃) =
      ((delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) * (1 + delta p P₁ P₂) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
            (1 - delta p P₁ P₂) ^ 3) -
        c₁BP p P₁ P₂ P₃ * (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 +
        c₂BP p P₁ P₂ P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
          (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
        P₃ * sTildeBP p P₁ P₂ P₃ *
          (1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4)) -
      ((delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
            (1 - delta p P₁ P₂) ^ 2) -
        c₁BP p P₁ P₂ P₃ / (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 +
        c₂BP p P₁ P₂ P₃ / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + delta p P₁ P₂ * (1 - P₃)) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
        P₃ * sTildeBP p P₁ P₂ P₃ * (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3)) ^ 2 := by
  rw [aoiVariance_def,
    aoiSecondMoment_aoiPMFBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden,
    aoiMean_aoiPMFBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-! ### Canonical Bochner `∫` and `ProbabilityTheory.variance` Bridges for $\Delta_B^P$ -/

/-- Canonical Bochner expectation of `aoiDistributionBP` in pole-free rational form across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem integral_aoiDistributionBP_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      1 / (1 - (1 - p * P₁) * (1 - P₃)) +
        (1 - p * P₁) * P₃ / (1 - (1 - p * P₁) * (1 - P₃)) *
          (1 / (1 - delta p P₁ P₂) -
            (eta p P₁ P₂ - (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃) /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 -
            (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
            sTildeBP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 -
            (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * P₃ /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2) := by
  rw [aoiDistributionBP_def,
    integral_aoiPMFOfSeries_eq_aoiMean _ _ _
      (summable_aoiMean_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁),
    aoiMean_aoiPMFBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]

/-- Canonical Bochner expectation of `aoiDistributionBP` in non-resonant closed form when
$\delta \ne (\delta + \eta)(1 - P_3)$ on $(0, 1)^4$. -/
theorem integral_aoiDistributionBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
            (1 - delta p P₁ P₂) ^ 2) -
        c₁BP p P₁ P₂ P₃ / (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 +
        c₂BP p P₁ P₂ P₃ / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + delta p P₁ P₂ * (1 - P₃)) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
        P₃ * sTildeBP p P₁ P₂ P₃ * (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3) := by
  rw [integral_aoiDistributionBP_eq_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    ← aoiMean_aoiPMFBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiMean_aoiPMFBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical Bochner expectation of the destination-age coordinate `s.1.1` directly under
`(stationaryPMFBP ...).toMeasure` on `State3D` across all $(0, 1)^4$. -/
theorem integral_stationaryPMFBP_fst_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ s : State3D, (s.1.1 : ℝ)
        ∂(stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      1 / (1 - (1 - p * P₁) * (1 - P₃)) +
        (1 - p * P₁) * P₃ / (1 - (1 - p * P₁) * (1 - P₃)) *
          (1 / (1 - delta p P₁ P₂) -
            (eta p P₁ P₂ - (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃) /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 -
            (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
            sTildeBP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 -
            (1 - sBP p P₁ P₂ P₃) * delta p P₁ P₂ * P₃ /
              (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2) := by
  rw [← integral_map (measurable_of_countable (fun s : State3D ↦ s.1.1)).aemeasurable
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable,
    map_fst_toMeasure_stationaryPMFBP, integral_aoiDistributionBP_eq_poleFree]

/-- Non-resonant Bochner expectation of `s.1.1` under `(stationaryPMFBP ...).toMeasure` when
$\delta \ne (\delta + \eta)(1 - P_3)$. -/
theorem integral_stationaryPMFBP_fst_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) :
    (∫ s : State3D, (s.1.1 : ℝ)
        ∂(stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
            (1 - delta p P₁ P₂) ^ 2) -
        c₁BP p P₁ P₂ P₃ / (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 +
        c₂BP p P₁ P₂ P₃ / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + delta p P₁ P₂ * (1 - P₃)) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
        P₃ * sTildeBP p P₁ P₂ P₃ * (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3) := by
  rw [← integral_map (measurable_of_countable (fun s : State3D ↦ s.1.1)).aemeasurable
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable,
    map_fst_toMeasure_stationaryPMFBP,
    integral_aoiDistributionBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical Bochner second moment of `aoiDistributionBP` in pole-free rational form across
$(0, 1)^4$. -/
theorem integral_sq_aoiDistributionBP_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ^ 2
        ∂(aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
        eta p P₁ P₂ * (1 - delta p P₁ P₂) *
          ((1 + delta p P₁ P₂) /
              ((1 - delta p P₁ P₂) ^ 3 * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃))) +
            2 / ((1 - delta p P₁ P₂) ^ 2 *
              (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) +
            (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
              ((1 - delta p P₁ P₂) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3)) -
        (eta p P₁ P₂ / (1 - P₃) + c₁BPReg p P₁ P₂ P₃) *
          (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 +
        c₂BP p P₁ P₂ P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
          (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
        P₃ * sTildeBP p P₁ P₂ P₃ *
          (1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4) := by
  rw [aoiDistributionBP_def,
    integral_sq_aoiPMFOfSeries_eq_aoiSecondMoment _ _ _
      (summable_aoiSecondMoment_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁),
    aoiSecondMoment_aoiPMFBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]

/-- Canonical Bochner second moment of `aoiDistributionBP` in non-resonant closed form when
$\delta \ne (\delta + \eta)(1 - P_3)$ on $(0, 1)^4$. -/
theorem integral_sq_aoiDistributionBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) :
    (∫ n : ℕ, (n : ℝ) ^ 2
        ∂(aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) * (1 + delta p P₁ P₂) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
            (1 - delta p P₁ P₂) ^ 3) -
        c₁BP p P₁ P₂ P₃ * (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 +
        c₂BP p P₁ P₂ P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
          (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
        P₃ * sTildeBP p P₁ P₂ P₃ *
          (1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4) := by
  rw [integral_sq_aoiDistributionBP_eq_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    ← aoiSecondMoment_aoiPMFBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiSecondMoment_aoiPMFBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Identification of `ProbabilityTheory.variance` on `(aoiDistributionBP ...).toMeasure` with
`aoiVariance (aoiPMFBP p P₁ P₂ P₃)` across all $(0, 1)^4$. -/
theorem variance_aoiDistributionBP_eq_aoiVariance {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      aoiVariance (aoiPMFBP p P₁ P₂ P₃) := by
  rw [aoiDistributionBP_def]
  exact variance_aoiPMFOfSeries_eq_aoiVariance _ _ _
    (summable_aoiSecondMoment_aoiPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Closed-form `ProbabilityTheory.variance` of `aoiDistributionBP` in the non-resonant regime
$\delta \ne (\delta + \eta)(1 - P_3)$ on $(0, 1)^4$. -/
theorem variance_aoiDistributionBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) :
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      ((delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) * (1 + delta p P₁ P₂) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
            (1 - delta p P₁ P₂) ^ 3) -
        c₁BP p P₁ P₂ P₃ * (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3 +
        c₂BP p P₁ P₂ P₃ * (1 + delta p P₁ P₂ * (1 - P₃)) /
          (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + 4 * (delta p P₁ P₂ * (1 - P₃)) + (delta p P₁ P₂ * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 4) +
        P₃ * sTildeBP p P₁ P₂ P₃ *
          (1 + 4 * ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) +
            ((delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 4)) -
      ((delta p P₁ P₂ + eta p P₁ P₂) * P₃ * (p * P₁ + eta p P₁ P₂) /
          ((delta p P₁ P₂ - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) *
            (1 - delta p P₁ P₂) ^ 2) -
        c₁BP p P₁ P₂ P₃ / (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 2 +
        c₂BP p P₁ P₂ P₃ / (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
        (1 - sBP p P₁ P₂ P₃) * (delta p P₁ P₂ + eta p P₁ P₂) * P₃ ^ 2 *
          (1 + delta p P₁ P₂ * (1 - P₃)) /
          ((1 - P₃) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) +
        P₃ * sTildeBP p P₁ P₂ P₃ * (1 + (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) /
          ((1 - P₃) * (1 - (delta p P₁ P₂ + eta p P₁ P₂) * (1 - P₃)) ^ 3)) ^ 2 := by
  rw [variance_aoiDistributionBP_eq_aoiVariance,
    aoiVariance_aoiPMFBP_eq_sub hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical `ProbabilityTheory.variance` of the destination-age coordinate `s.1.1` under
`(stationaryPMFBP ...).toMeasure` on `State3D` across all $(0, 1)^4$. -/
theorem variance_stationaryPMFBP_fst_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    variance (fun s : State3D ↦ (s.1.1 : ℝ))
        (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      aoiVariance (aoiPMFBP p P₁ P₂ P₃) := by
  change variance ((fun n : ℕ ↦ (n : ℝ)) ∘ (fun s : State3D ↦ s.1.1))
    (stationaryPMFBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure = _
  rw [← variance_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable,
    map_fst_toMeasure_stationaryPMFBP, variance_aoiDistributionBP_eq_aoiVariance]

/-! ### Universal Mean Inequalities Across $(0, 1)^4$ (Section VI, Equation (31)) -/

/-- Exact rational identity for the average-AoI gap
$\mathbb{E}[\Delta_B^P] - \mathbb{E}[\Delta_{NB}^P]$ across all $(p, P_1, P_2, P_3) \in (0, 1)^4$.
-/
theorem aoiMean_bp_sub_nbp {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFBP p P₁ P₂ P₃) - aoiMean (aoiPMFNBP p P₁ P₂ P₃) =
      (1 - p * P₁) * P₃ * (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * (1 - P₃) *
        ((1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
          delta p P₁ P₂ * P₃ * eta p P₁ P₂ * (1 - P₃)) /
        ((1 - (1 - p * P₁) * (1 - P₃)) ^ 2 * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3) := by
  rw [aoiMean_aoiPMFBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiMean_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    ← delta_add_eta p P₁ P₂,
    one_sub_sBP_eq_red hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀,
    sTildeBP_eq_red hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀]
  obtain ⟨_, _, _, h1δ, h1q, h1r, _⟩ :=
    bp_rate_bounds hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hD : denomSBPRed p P₁ P₂ P₃ ≠ 0 :=
    (denomSBPRed_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀).ne'
  have hD_def : denomSBPRed p P₁ P₂ P₃ =
      (1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 - delta p P₁ P₂ * eta p P₁ P₂ * P₃ * (1 - P₃) := rfl
  rw [hD_def] at hD ⊢
  set δ := delta p P₁ P₂
  set η := eta p P₁ P₂
  field_simp; ring

/-- Universal strict inequality $\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta_B^P]$ across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$: adding a size-1 buffer to a preemptive relay strictly increases
steady-state average AoI. -/
theorem aoiMean_nbp_lt_bp {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFNBP p P₁ P₂ P₃) < aoiMean (aoiPMFBP p P₁ P₂ P₃) := by
  rw [← sub_pos, aoiMean_bp_sub_nbp hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  have h1p : 0 < 1 - p * P₁ := one_sub_p_mul_pos hp₀ hp₁ hP₁₁
  have h1S : 0 < 1 - sBP p P₁ P₂ P₃ :=
    sub_pos.mpr (sBP_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
  have hδ : 0 < delta p P₁ P₂ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have hη : 0 < eta p P₁ P₂ := eta_pos hp₀ hP₁₁ hP₂₀
  have h1P₃ : 0 < 1 - P₃ := sub_pos.mpr hP₃₁
  have h1q : 0 < 1 - (1 - p * P₁) * (1 - P₃) :=
    one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁
  have h1r : 0 < 1 - delta p P₁ P₂ * (1 - P₃) := by
    simpa only [delta₁_def, mul_comm (1 - P₃)] using
      one_sub_delta₁_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁
  positivity

/-- Canonical Bochner-integral formulation of $\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta_B^P]$
across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem integral_aoiDistributionNBP_lt_BP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) <
      ∫ n : ℕ, (n : ℝ) ∂(aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [integral_aoiDistributionNBP_eq_poleFree, integral_aoiDistributionBP_eq_poleFree,
    ← aoiMean_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    ← aoiMean_aoiPMFBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  exact aoiMean_nbp_lt_bp hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- Exact rational identity for the average-AoI improvement
$\mathbb{E}[\Delta] - \mathbb{E}[\Delta_B^P]$ of the size-1 buffered preemptive relay system over
the non-relay baseline across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiMean_nonRelay_sub_bp {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFNonRelay p P₁) - aoiMean (aoiPMFBP p P₁ P₂ P₃) =
      (1 - p * P₁) * P₃ / (1 - (1 - p * P₁) * (1 - P₃)) *
        (eta p P₁ P₂ / (p * P₁ * (1 - delta p P₁ P₂)) -
          (1 - sBP p P₁ P₂ P₃) * eta p P₁ P₂ * (1 - P₃) *
            ((1 - delta p P₁ P₂ * (1 - P₃)) ^ 2 +
              delta p P₁ P₂ * P₃ * eta p P₁ P₂ * (1 - P₃)) /
            ((1 - (1 - p * P₁) * (1 - P₃)) * (1 - delta p P₁ P₂ * (1 - P₃)) ^ 3)) := by
  have hbp : aoiMean (aoiPMFBP p P₁ P₂ P₃) =
      aoiMean (aoiPMFNBP p P₁ P₂ P₃) +
        (aoiMean (aoiPMFBP p P₁ P₂ P₃) - aoiMean (aoiPMFNBP p P₁ P₂ P₃)) := by ring
  rw [hbp, aoiMean_bp_sub_nbp hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiMean_aoiPMFNonRelay hp₀ hp₁.le hP₁₀ hP₁₁.le,
    aoiMean_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  obtain ⟨_, _, _, h1δ, h1q, h1r, _⟩ :=
    bp_rate_bounds hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  rw [delta_add_eta] at h1q
  have hpP₁ : p * P₁ ≠ 0 := (mul_pos hp₀ hP₁₀).ne'
  have h1δ_eq : p * P₁ = 1 - delta p P₁ P₂ - eta p P₁ P₂ := by
    linarith [one_sub_delta p P₁ P₂]
  set u := 1 - sBP p P₁ P₂ P₃
  set δ := delta p P₁ P₂
  set η := eta p P₁ P₂
  rw [h1δ_eq] at hpP₁ h1q ⊢
  field_simp; ring

/-- Universal strict inequality $\mathbb{E}[\Delta_B^P] < \mathbb{E}[\Delta]$ across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$: adding a size-1 buffered preemptive relay strictly improves
steady-state average AoI over the non-relay system. -/
theorem aoiMean_bp_lt_nonRelay {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFBP p P₁ P₂ P₃) < aoiMean (aoiPMFNonRelay p P₁) := by
  rw [← sub_pos, aoiMean_nonRelay_sub_bp hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  set δ := delta p P₁ P₂
  set η := eta p P₁ P₂
  set q := (1 - p * P₁) * (1 - P₃)
  set r := δ * (1 - P₃)
  have hpP₁ : 0 < p * P₁ := mul_pos hp₀ hP₁₀
  have h1p : 0 < 1 - p * P₁ := one_sub_p_mul_pos hp₀ hp₁ hP₁₁
  have hδ : 0 < δ := delta_pos hp₀ hp₁ hP₁₁ hP₂₁
  have h1δ : 0 < 1 - δ := one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀
  have hη : 0 < η := eta_pos hp₀ hP₁₁ hP₂₀
  have h1P₃ : 0 < 1 - P₃ := sub_pos.mpr hP₃₁
  have h1q : 0 < 1 - q := one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁
  have h1r : 0 < 1 - r := by
    simpa only [delta₁_def, mul_comm (1 - P₃)] using
      one_sub_delta₁_pos hp₀ hP₁₀ hP₁₁ hP₂₀ hP₃₀ hP₃₁
  have h1S_pos : 0 < 1 - sBP p P₁ P₂ P₃ :=
    sub_pos.mpr (sBP_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)
  have h1S_lt : 1 - sBP p P₁ P₂ P₃ < η / (1 - δ) := by
    rw [one_sub_sBP_eq_red hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀,
      div_lt_div_iff₀ (denomSBPRed_pos hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀) h1δ]
    have hdiff : η * denomSBPRed p P₁ P₂ P₃ - η * (1 - r) * (1 - δ) =
        η * δ * P₃ * (1 - q) := by
      have hd_add : 1 - p * P₁ = δ + η := (delta_add_eta p P₁ P₂).symm
      dsimp [denomSBPRed, q, r]; rw [hd_add]; ring
    linarith [show 0 < η * δ * P₃ * (1 - q) by positivity]
  have hP₃_lt : (1 - P₃) / (1 - q) < 1 / (p * P₁) := by
    rw [div_lt_div_iff₀ h1q hpP₁]
    have hq_id : 1 * (1 - q) - (1 - P₃) * (p * P₁) = P₃ := by dsimp [q]; ring
    linarith
  have hcube_lt : η * ((1 - r) ^ 2 + δ * P₃ * η * (1 - P₃)) / (1 - r) ^ 3 < 1 := by
    rw [div_lt_one (pow_pos h1r 3)]
    have h1r_decomp : 1 - r = p * P₁ + η + δ * P₃ := by
      have hpart := delta_add_eta_add_mul p P₁ P₂
      dsimp [r, δ, η]; nlinarith
    have hcube_diff :
        (1 - r) ^ 3 - η * ((1 - r) ^ 2 + δ * P₃ * η * (1 - P₃)) =
          p * P₁ * (1 - r) ^ 2 +
            δ * P₃ * ((p * P₁ + δ * P₃) * (p * P₁ + 2 * η + δ * P₃) + P₃ * η ^ 2) := by
      rw [h1r_decomp]; ring
    have hpos_rhs : 0 < p * P₁ * (1 - r) ^ 2 +
        δ * P₃ * ((p * P₁ + δ * P₃) * (p * P₁ + 2 * η + δ * P₃) + P₃ * η ^ 2) := by positivity
    linarith
  have hprod1 : (1 - sBP p P₁ P₂ P₃) * ((1 - P₃) / (1 - q)) <
      (η / (1 - δ)) * (1 / (p * P₁)) :=
    mul_lt_mul'' h1S_lt hP₃_lt h1S_pos.le (by positivity)
  have hprod2 :
      ((1 - sBP p P₁ P₂ P₃) * ((1 - P₃) / (1 - q))) *
          (η * ((1 - r) ^ 2 + δ * P₃ * η * (1 - P₃)) / (1 - r) ^ 3) <
        ((η / (1 - δ)) * (1 / (p * P₁))) * 1 :=
    mul_lt_mul'' hprod1 hcube_lt (by positivity) (by positivity)
  have hlhs :
      ((1 - sBP p P₁ P₂ P₃) * ((1 - P₃) / (1 - q))) *
          (η * ((1 - r) ^ 2 + δ * P₃ * η * (1 - P₃)) / (1 - r) ^ 3) =
        (1 - sBP p P₁ P₂ P₃) * η * (1 - P₃) * ((1 - r) ^ 2 + δ * P₃ * η * (1 - P₃)) /
          ((1 - q) * (1 - r) ^ 3) := by field_simp
  have hrhs : ((η / (1 - δ)) * (1 / (p * P₁))) * 1 = η / (p * P₁ * (1 - δ)) := by field_simp
  rw [hlhs, hrhs] at hprod2
  have hinner : 0 < η / (p * P₁ * (1 - δ)) -
      (1 - sBP p P₁ P₂ P₃) * η * (1 - P₃) * ((1 - r) ^ 2 + δ * P₃ * η * (1 - P₃)) /
        ((1 - q) * (1 - r) ^ 3) := sub_pos.mpr hprod2
  exact mul_pos (div_pos (mul_pos h1p hP₃₀) h1q) hinner

/-- Canonical Bochner-integral formulation of $\mathbb{E}[\Delta_B^P] < \mathbb{E}[\Delta]$ across
all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem integral_aoiDistributionBP_lt_nonRelay {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) <
      ∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNonRelay hp₀ hp₁.le hP₁₀ hP₁₁.le).toMeasure := by
  rw [integral_aoiDistributionBP_eq_poleFree,
    ← aoiMean_aoiPMFBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    integral_aoiDistributionNonRelay_eq, ← aoiMean_aoiPMFNonRelay hp₀ hp₁.le hP₁₀ hP₁₁.le]
  exact aoiMean_bp_lt_nonRelay hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-! ### Benchmark Evaluations, Four-Way Chains (Eqs. (31)–(32)), and Counterexamples -/

private lemma sBP_benchmark : sBP (2 / 5) (1 / 4) (1 / 3) (1 / 3) = 23 / 30 := by
  rw [sBP_def, denomSBP_def, delta₁_def, delta_def, eta_def]; norm_num

private lemma sTildeBP_benchmark : sTildeBP (2 / 5) (1 / 4) (1 / 3) (1 / 3) = 11 / 75 := by
  rw [sTildeBP_def, sBP_benchmark, delta_def, eta_def]; norm_num

/-- At benchmark parameters $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, the average AoI of the
size-1 buffered preemptive relay system equals $\frac{4953}{784} \approx 6.3176$. -/
theorem aoiMean_bp_benchmark :
    aoiMean (aoiPMFBP (2 / 5) (1 / 4) (1 / 3) (1 / 3)) = 4953 / 784 := by
  rw [aoiMean_aoiPMFBP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    sBP_benchmark, sTildeBP_benchmark, delta_def, eta_def]
  norm_num

/-- At benchmark parameters $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, the second moment of AoI
for the size-1 buffered preemptive relay system equals $\frac{348049}{5488} \approx 63.4199$. -/
theorem aoiSecondMoment_bp_benchmark :
    aoiSecondMoment (aoiPMFBP (2 / 5) (1 / 4) (1 / 3) (1 / 3)) = 348049 / 5488 := by
  rw [aoiSecondMoment_aoiPMFBP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    c₁BPReg_def, c₂BP_def, sBP_benchmark, sTildeBP_benchmark, delta_def, eta_def]
  norm_num

/-- At benchmark parameters $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, the AoI variance of the
size-1 buffered preemptive relay system equals $\frac{14449279}{614656} \approx 23.5079$. -/
theorem aoiVariance_bp_benchmark :
    aoiVariance (aoiPMFBP (2 / 5) (1 / 4) (1 / 3) (1 / 3)) = 14449279 / 614656 := by
  rw [aoiVariance_def, aoiSecondMoment_bp_benchmark, aoiMean_bp_benchmark]
  norm_num

/-- Complete four-way strict average-AoI chain
$\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta_B^P] < \mathbb{E}[\Delta_{NB}^{NP}] <
\mathbb{E}[\Delta]$ on canonical Bochner integrals at the benchmark tuple
$(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$. -/
theorem integral_aoiDistribution_chain_benchmark :
    (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionNBP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure) <
      (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionBP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure) ∧
    (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionBP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure) <
      (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionNBNP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure) ∧
    (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionNBNP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure) <
      (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionNonRelay (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)).toMeasure) := by
  have hnbp :
      (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionNBP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure) =
        25 / 4 := by
    rw [integral_aoiDistributionNBP_eq_poleFree,
      ← aoiMean_aoiPMFNBP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), aoiMean_nbp_benchmark]
  have hbp :
      (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionBP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure) =
        4953 / 784 := by
    rw [integral_aoiDistributionBP_eq_poleFree,
      ← aoiMean_aoiPMFBP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), aoiMean_bp_benchmark]
  have hnbnp :
      (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionNBNP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure) =
        103 / 16 := by
    rw [integral_aoiDistributionNBNP_eq_poleFree,
      ← aoiMean_aoiPMFNBNP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num), aoiMean_nbnp_benchmark]
  have hnr :
      (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionNonRelay (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)).toMeasure) = 10 := by
    rw [integral_aoiDistributionNonRelay_eq]; norm_num
  rw [hnbp, hbp, hnbnp, hnr]
  norm_num

/-- Complete four-way strict AoI-variance chain
$\mathrm{Var}[\Delta_{NB}^P] < \mathrm{Var}[\Delta_B^P] < \mathrm{Var}[\Delta_{NB}^{NP}] <
\mathrm{Var}[\Delta]$ on `ProbabilityTheory.variance` at the benchmark tuple
$(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$. -/
theorem variance_aoiDistribution_chain_benchmark :
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNBP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure <
      variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionBP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure ∧
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionBP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure <
      variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNBNP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure ∧
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNBNP (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)).toMeasure <
      variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNonRelay (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) ≤ 1)
          (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)).toMeasure := by
  rw [variance_aoiDistributionNBP_eq_aoiVariance, variance_aoiDistributionBP_eq_aoiVariance,
    variance_aoiDistributionNBNP_eq_aoiVariance, variance_aoiDistributionNonRelay_eq,
    aoiVariance_nbp_benchmark, aoiVariance_bp_benchmark, aoiVariance_nbnp_benchmark]
  norm_num

/-- Genuine-carrier counterexample at $(p, P_1, P_2, P_3) = (1/2, 1/30, 1/2, 1/15) \in (0, 1)^4$
(satisfying $0 < P_1 < P_3 < P_2 < 1$) showing that $\mathbb{E}[\Delta_{NB}^{NP}] <
\mathbb{E}[\Delta_B^P]$, so the middle mean inequality $\mathbb{E}[\Delta_B^P] <
\mathbb{E}[\Delta_{NB}^{NP}]$ is parameter-dependent. -/
theorem integral_aoiDistributionNBNP_lt_BP_counterexample :
    (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionNBNP (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 30) (by norm_num : (1 / 30 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 15) (by norm_num : (1 / 15 : ℝ) < 1)).toMeasure) <
      (∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionBP (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 30) (by norm_num : (1 / 30 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 15) (by norm_num : (1 / 15 : ℝ) < 1)).toMeasure) := by
  have hs : sBP (1 / 2) (1 / 30) (1 / 2) (1 / 15) = 14896 / 135391 := by
    rw [sBP_def, denomSBP_def, delta₁_def, delta_def, eta_def]; norm_num
  have hst : sTildeBP (1 / 2) (1 / 30) (1 / 2) (1 / 15) = 689939 / 8123460 := by
    rw [sTildeBP_def, hs, delta_def, eta_def]; norm_num
  rw [integral_aoiDistributionNBNP_eq_poleFree, integral_aoiDistributionBP_eq_poleFree,
    hs, hst, delta_def, eta_def]
  norm_num

/-- Genuine-carrier counterexample at $(p, P_1, P_2, P_3) = (1/5, 1/20, 9/20, 2/5) \in (0, 1)^4$
(satisfying $0 < P_1 < P_3 < P_2 < 1$) showing that $\mathrm{Var}[\Delta_B^P] <
\mathrm{Var}[\Delta_{NB}^P]$, so the ordering between $\mathrm{Var}[\Delta_{NB}^P]$ and
$\mathrm{Var}[\Delta_B^P]$ is parameter-dependent. -/
theorem variance_aoiDistributionBP_lt_NBP_counterexample :
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionBP (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (9 / 20 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)).toMeasure <
      variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNBP (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 1 / 20) (by norm_num : (1 / 20 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 9 / 20) (by norm_num : (9 / 20 : ℝ) < 1)
          (by norm_num : (0 : ℝ) < 2 / 5) (by norm_num : (2 / 5 : ℝ) < 1)).toMeasure := by
  have hs : sBP (1 / 5) (1 / 20) (9 / 20) (2 / 5) = 3029276 / 3811259 := by
    rw [sBP_def, denomSBP_def, delta₁_def, delta_def, eta_def]; norm_num
  have hst : sTildeBP (1 / 5) (1 / 20) (9 / 20) (2 / 5) = 284334183 / 1905629500 := by
    rw [sTildeBP_def, hs, delta_def, eta_def]; norm_num
  have hc1 : c₁BPReg (1 / 5) (1 / 20) (9 / 20) (2 / 5) = 7045211517 / 3811259000 := by
    rw [c₁BPReg_def, hs, hst, delta_def, eta_def]; norm_num
  have hc2 : c₂BP (1 / 5) (1 / 20) (9 / 20) (2 / 5) = 1669224381 / 952814750 := by
    rw [c₂BP_def, hs, delta_def, eta_def]; norm_num
  rw [variance_aoiDistributionBP_eq_aoiVariance, variance_aoiDistributionNBP_eq_poleFree,
    aoiVariance_def,
    aoiSecondMoment_aoiPMFBP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    aoiMean_aoiPMFBP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hc1, hc2, hs, hst, delta_def, eta_def]
  norm_num

end Papers.arxiv_2107_01833

end

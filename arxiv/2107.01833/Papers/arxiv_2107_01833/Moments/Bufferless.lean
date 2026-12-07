module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jixiang Zhang and Yinfei Xu, "Age of Information in Relay-Assisted Status Updating Systems",
arXiv:2107.01833 (v2), https://arxiv.org/abs/2107.01833. Original paper copyright (c) 2021 Jixiang
Zhang and Yinfei Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2107_01833.NoBufferPreempt.Distribution
public import Papers.arxiv_2107_01833.NoBufferNoPreempt.Distribution
public import Papers.arxiv_2107_01833.NonRelay

/-!
# Bufferless Relay AoI Moments, Variances, and Universal Mean Comparisons

This module formalizes the steady-state Age of Information (AoI) expectations, second moments, and
variances of the two bufferless relay-assisted status updating systems ($\Delta_{NB}^P$ with
preemption and $\Delta_{NB}^{NP}$ without preemption) from Section V (Corollary 1, Equations
(24)–(25), and Equations (27)–(28)) and Appendix F (Equations (92)–(94)) of `arXiv:2107.01833v2`,
together with universal strict mean inequalities across $(0, 1)^4$ and benchmark evaluations from
Section VI under standard Lean axioms.

Because the paper's closed-form expressions in Equations (24), (25), and (28) inherit apparent
simple poles at the resonant locus $\delta = (1 - p P_1)(1 - P_3)$ from Theorem 3 (Equation (5))
and Theorem 6 (Equation (11)), we establish both:
1. Unconditional pole-free rational closed forms valid across every $(p, P_1, P_2, P_3) \in
   (0, 1)^4$ (proved uniformly across the non-resonant and resonant regimes), and
2. Exact agreement with the paper's Equations (24), (25), (27), and (28) whenever
   $\delta \ne (1 - p P_1)(1 - P_3)$, bridged to canonical Bochner integrals `∫` and
   `ProbabilityTheory.variance` on `(aoiDistributionNBP ...).toMeasure`,
   `(stationaryPMFNBP ...).toMeasure`, `(aoiDistributionNBNP ...).toMeasure`, and
   `(stationaryPMFNBNP ...).toMeasure`.

Using the pole-free closed forms, we prove unconditionally for all $(p, P_1, P_2, P_3) \in
(0, 1)^4$ that packet preemption strictly reduces average AoI in a bufferless relay and that
adding a bufferless relay strictly improves timeliness over the non-relay baseline:
$$\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta_{NB}^{NP}] < \mathbb{E}[\Delta].$$

## Main declarations

* $\Delta_{NB}^P$ moments, variance, and canonical measure-theoretic bridges:
  `map_fst_toMeasure_stationaryPMFNBP`, `hasSum_aoiMean_aoiPMFNBP`, `summable_aoiMean_aoiPMFNBP`,
  `aoiMean_aoiPMFNBP_poleFree`, `aoiMean_aoiPMFNBP_eq`, `hasSum_aoiSecondMoment_aoiPMFNBP`,
  `summable_aoiSecondMoment_aoiPMFNBP`, `aoiSecondMoment_aoiPMFNBP_poleFree`,
  `aoiSecondMoment_aoiPMFNBP_eq`, `aoiVariance_aoiPMFNBP_poleFree`,
  `aoiVariance_aoiPMFNBP_eq_sub`, `integral_aoiDistributionNBP_eq_poleFree`,
  `integral_aoiDistributionNBP_eq`, `integral_stationaryPMFNBP_fst_eq_poleFree`,
  `integral_stationaryPMFNBP_fst_eq`, `integral_sq_aoiDistributionNBP_eq_poleFree`,
  `integral_sq_aoiDistributionNBP_eq`, `variance_aoiDistributionNBP_eq_aoiVariance`,
  `variance_aoiDistributionNBP_eq_poleFree`, `variance_aoiDistributionNBP_eq`,
  `variance_stationaryPMFNBP_fst_eq`.
* $\Delta_{NB}^{NP}$ moments, variance, and canonical measure-theoretic bridges:
  `hasSum_aoiMean_aoiPMFNBNP`, `summable_aoiMean_aoiPMFNBNP`, `aoiMean_aoiPMFNBNP_poleFree`,
  `aoiMean_aoiPMFNBNP_eq`, `hasSum_aoiSecondMoment_aoiPMFNBNP`,
  `summable_aoiSecondMoment_aoiPMFNBNP`, `aoiSecondMoment_aoiPMFNBNP_poleFree`,
  `aoiSecondMoment_aoiPMFNBNP_eq`, `integral_aoiDistributionNBNP_eq_poleFree`,
  `integral_aoiDistributionNBNP_eq`, `integral_stationaryPMFNBNP_fst_eq_poleFree`,
  `integral_stationaryPMFNBNP_fst_eq`, `integral_sq_aoiDistributionNBNP_eq_poleFree`,
  `integral_sq_aoiDistributionNBNP_eq`, `variance_aoiDistributionNBNP_eq_aoiVariance`,
  `variance_aoiDistributionNBNP_eq`, `variance_stationaryPMFNBNP_fst_eq`.
* Universal strict mean inequalities on $(0, 1)^4$ and benchmark evaluations:
  `aoiMean_nbnp_sub_nbp`, `aoiMean_nbp_lt_nbnp`, `integral_aoiDistributionNBP_lt_NBNP`,
  `aoiMean_nonRelay_sub_nbnp`, `aoiMean_nbnp_lt_nonRelay`,
  `integral_aoiDistributionNBNP_lt_nonRelay`, `aoiMean_nbp_lt_nonRelay`,
  `integral_aoiDistributionNBP_lt_nonRelay`, `aoiMean_nbp_benchmark`,
  `aoiSecondMoment_nbp_benchmark`, `aoiVariance_nbp_benchmark`, `aoiMean_nbnp_benchmark`,
  `aoiSecondMoment_nbnp_benchmark`, `aoiVariance_nbnp_benchmark`.

## Source correspondence

* Section V, Corollary 1, Equation (24) and Appendix F, Equations (92)–(93): average AoI
  $\mathbb{E}[\Delta_{NB}^P]$ (`aoiMean_aoiPMFNBP_eq`, `integral_aoiDistributionNBP_eq`,
  `aoiMean_aoiPMFNBP_poleFree`).
* Section V, Corollary 1, Equation (25) and Appendix F, Equation (94): average AoI
  $\mathbb{E}[\Delta_{NB}^{NP}]$ (`aoiMean_aoiPMFNBNP_eq`, `integral_aoiDistributionNBNP_eq`,
  `aoiMean_aoiPMFNBNP_poleFree`).
* Section V, Equations (27)–(28): second moment $\mathbb{E}[(\Delta_{NB}^{NP})^2]$ and AoI
  variance functional (`aoiSecondMoment_aoiPMFNBNP_eq`, `integral_sq_aoiDistributionNBNP_eq`,
  `variance_aoiDistributionNBNP_eq`, `aoiVariance_aoiPMFNBP_eq_sub`).
* Section VI (lines 1533 and 1554–1564, Equation (31)): universal strict ordering
  $\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta_{NB}^{NP}] < \mathbb{E}[\Delta]$ on $(0, 1)^4$
  and exact benchmark moments at $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$.

## Formalization Notes

* Corollary 1, Equations (24)–(25) and Section V, Equation (28) of `arXiv:2107.01833v2` write
  individual terms with denominators $(1 - p P_1) P_3 - p (1 - P_1) P_2 =
  \delta - (1 - p P_1)(1 - P_3)$ without noting that these individual fractions have removable
  singularities on the resonant locus $\delta = (1 - p P_1)(1 - P_3) \subset (0, 1)^4$. Canceling
  the singular parts yields smooth pole-free rational formulas (`aoiMean_aoiPMFNBP_poleFree`,
  `aoiSecondMoment_aoiPMFNBP_poleFree`, `aoiMean_aoiPMFNBNP_poleFree`,
  `aoiSecondMoment_aoiPMFNBNP_poleFree`) that agree with the resonant arithmetico-geometric series
  sums on $\delta = (1 - p P_1)(1 - P_3)$ and with Equations (24), (25), and (28) off the resonant
  locus.
-/

public section

namespace Papers.arxiv_2107_01833

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

/-! ### Auxiliary Higher-Order Power-Series Identities for Resonant Convolution Terms -/

private lemma descFactorial_three_shift (n : ℕ) :
    (n + 3).descFactorial 3 = (n + 3) * (n + 2) * (n + 1) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Nat.sub_zero]
  have h1 : n + 3 - 1 = n + 2 := by omega
  have h2 : n + 3 - 2 = n + 1 := by omega
  rw [h1, h2, mul_one]; ring

private lemma descFactorial_four_shift (n : ℕ) :
    (n + 4).descFactorial 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
  have h1 : n + 4 - 1 = n + 3 := by omega
  have h2 : n + 4 - 2 = n + 2 := by omega
  have h3 : n + 4 - 3 = n + 1 := by omega
  rw [h1, h2, h3, mul_one]; ring

private lemma hasSum_succ_mul_quad_pow_sub_two {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2) * x ^ (m - 2))
      (3 / (1 - x) ^ 4) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  rw [← hasSum_nat_add_iff' 2]
  have hinit : (∑ i ∈ Finset.range 2,
      ((i + 1 : ℕ) : ℝ) * ((i : ℝ) * ((i - 1 : ℕ) : ℝ) / 2) * x ^ (i - 2)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hinit, sub_zero]
  have h3 := (hasSum_choose_mul_geometric_of_norm_lt_one 3 hnorm).mul_left
    (((3 : ℕ).factorial : ℝ) / 2)
  have hval : (((3 : ℕ).factorial : ℝ) / 2) * (1 / (1 - x) ^ (3 + 1)) = 3 / (1 - x) ^ 4 := by
    simp only [Nat.factorial, Nat.mul_one]; push_cast; ring
  rw [← hval]
  refine h3.congr_fun fun n ↦ ?_
  have hd3 : ((3 : ℕ).factorial : ℝ) * ((n + 3).choose 3 : ℝ) =
      ((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3,
      descFactorial_three_shift, Nat.cast_mul, Nat.cast_mul]
  have hsub1 : n + 2 - 1 = n + 1 := by omega
  rw [hsub1, Nat.add_sub_cancel]
  have hlin : (((3 : ℕ).factorial : ℝ) / 2) * (((n + 3).choose 3 : ℝ) * x ^ n) =
      (((3 : ℕ).factorial : ℝ) * ((n + 3).choose 3 : ℝ)) / 2 * x ^ n := by ring
  rw [hlin, hd3]
  push_cast; ring

private lemma hasSum_succ_sq_mul_quad_pow_sub_two {x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * ((m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2) * x ^ (m - 2))
      ((9 + 3 * x) / (1 - x) ^ 5) := by
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hx).2)
  rw [← hasSum_nat_add_iff' 2]
  have hinit : (∑ i ∈ Finset.range 2,
      ((i + 1 : ℕ) : ℝ) ^ 2 * ((i : ℝ) * ((i - 1 : ℕ) : ℝ) / 2) * x ^ (i - 2)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  rw [hinit, sub_zero]
  have h4 := (hasSum_choose_mul_geometric_of_norm_lt_one 4 hnorm).mul_left
    (((4 : ℕ).factorial : ℝ) / 2)
  have h3 := (hasSum_choose_mul_geometric_of_norm_lt_one 3 hnorm).mul_left
    (((3 : ℕ).factorial : ℝ) / 2)
  have hval : (((4 : ℕ).factorial : ℝ) / 2) * (1 / (1 - x) ^ (4 + 1)) -
      (((3 : ℕ).factorial : ℝ) / 2) * (1 / (1 - x) ^ (3 + 1)) = (9 + 3 * x) / (1 - x) ^ 5 := by
    simp only [Nat.factorial, Nat.mul_one]; push_cast; field_simp; ring
  rw [← hval]
  refine (h4.sub h3).congr_fun fun n ↦ ?_
  have hd4 : ((4 : ℕ).factorial : ℝ) * ((n + 4).choose 4 : ℝ) =
      ((n + 4 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose (n + 4) 4,
      descFactorial_four_shift, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hd3 : ((3 : ℕ).factorial : ℝ) * ((n + 3).choose 3 : ℝ) =
      ((n + 3 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3,
      descFactorial_three_shift, Nat.cast_mul, Nat.cast_mul]
  have hsub1 : n + 2 - 1 = n + 1 := by omega
  rw [hsub1, Nat.add_sub_cancel]
  have hlin4 : (((4 : ℕ).factorial : ℝ) / 2) * (((n + 4).choose 4 : ℝ) * x ^ n) =
      (((4 : ℕ).factorial : ℝ) * ((n + 4).choose 4 : ℝ)) / 2 * x ^ n := by ring
  have hlin3 : (((3 : ℕ).factorial : ℝ) / 2) * (((n + 3).choose 3 : ℝ) * x ^ n) =
      (((3 : ℕ).factorial : ℝ) * ((n + 3).choose 3 : ℝ)) / 2 * x ^ n := by ring
  rw [hlin4, hlin3, hd4, hd3]
  push_cast; ring

/-! ### Mean, Second Moment, and Variance of $\Delta_{NB}^P$ (Corollary 1 Eq. (24), Eq. (27)) -/

private lemma rate_bounds_and_denoms_ne_zero {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    |delta p P₁ P₂| < 1 ∧ |(1 - p * P₁) * (1 - P₃)| < 1 ∧
      1 - delta p P₁ P₂ ≠ 0 ∧ 1 - (1 - p * P₁) * (1 - P₃) ≠ 0 :=
  ⟨abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁,
   abs_one_sub_p_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₃₀ hP₃₁,
   (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀).ne',
   (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁).ne'⟩

/-- Measure-level pushforward identification between `(stationaryPMFNBP ...).toMeasure` along the
destination-age projection `fun s : State2D ↦ s.1.1` and `(aoiDistributionNBP ...).toMeasure`. -/
theorem map_fst_toMeasure_stationaryPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Measure.map (fun s : State2D ↦ s.1.1)
        (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      (aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [PMF.toMeasure_map (f := fun s : State2D ↦ s.1.1) _ (measurable_of_countable _),
    map_fst_stationaryPMFNBP]

/-- Unconditional `HasSum` evaluation of the first-moment series of `aoiPMFNBP` to its pole-free
rational closed form across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_aoiMean_aoiPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFNBP p P₁ P₂ P₃ (m + 1))
      (1 / (1 - delta p P₁ P₂) +
        eta p P₁ P₂ / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)))) := by
  obtain ⟨hδ_abs, hq_abs, h1δ, h1q⟩ :=
    rate_bounds_and_denoms_ne_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  by_cases hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)
  · have hsum := ((hasSum_succ_mul_pow hδ_abs).mul_left (p * P₁)).add
      ((hasSum_succ_mul_nat_mul_pow_sub_one hδ_abs).mul_left
        (p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂)))
    have hval : p * P₁ * (1 / (1 - delta p P₁ P₂) ^ 2) +
        p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) * (2 / (1 - delta p P₁ P₂) ^ 3) =
        1 / (1 - delta p P₁ P₂) +
          eta p P₁ P₂ / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃))) := by
      rw [← hres]
      have h1d : p * P₁ = 1 - delta p P₁ P₂ - eta p P₁ P₂ := by
        linarith [one_sub_delta p P₁ P₂]
      have heta : p * (1 - P₁) * P₂ = eta p P₁ P₂ := (eta_def p P₁ P₂).symm
      rw [heta, h1d]; field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFNBP_eq_resonant hP₃₀ hres (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
      show m + 1 - 2 = m - 1 by omega]; ring
  · have hP₃_ne : 1 - P₃ ≠ 0 := (sub_pos.mpr hP₃₁).ne'
    have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hres
    have hden_eq : (1 - p * P₁) * P₃ - p * (1 - P₁) * P₂ =
        delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) := by
      rw [← eta_def, delta_sub_one_sub_mul]
    set c₁ := (1 - p * P₁) * P₃ * (1 - delta p P₁ P₂) /
      ((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂)
    have hsum := ((hasSum_succ_mul_pow hδ_abs).mul_left c₁).add
      ((hasSum_succ_mul_pow hq_abs).mul_left (xiNBP p P₁ P₂ P₃))
    have hval : c₁ * (1 / (1 - delta p P₁ P₂) ^ 2) +
        xiNBP p P₁ P₂ P₃ * (1 / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) =
        1 / (1 - delta p P₁ P₂) +
          eta p P₁ P₂ / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃))) := by
      dsimp [c₁]
      rw [hden_eq, xiNBP_eq_neg_one_sub_mul_eta_div hP₃_ne hres]
      have hB : (1 - p * P₁) * P₃ =
          (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) + eta p P₁ P₂ := by
        linarith [delta_sub_one_sub_mul p P₁ P₂ P₃]
      rw [hB]; field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFNBP_eq hp₀ hp₁ hP₁₁ hP₂₀ hP₃₀ hP₃₁ hres (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel]; dsimp [c₁]; ring

/-- Unconditional summability of the first-moment series of `aoiPMFNBP` on $(0, 1)^4$. -/
theorem summable_aoiMean_aoiPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFNBP p P₁ P₂ P₃ (m + 1)) :=
  (hasSum_aoiMean_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).summable

/-- Pole-free closed-form average Age of Information $\mathbb{E}[\Delta_{NB}^P]$ for the
bufferless preemptive relay system across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiMean_aoiPMFNBP_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFNBP p P₁ P₂ P₃) =
      1 / (1 - delta p P₁ P₂) +
        eta p P₁ P₂ / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃))) := by
  rw [aoiMean_def]
  exact (hasSum_aoiMean_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Closed-form average Age of Information $\mathbb{E}[\Delta_{NB}^P]$ in the non-resonant regime
$\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem aoiMean_aoiPMFNBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    aoiMean (aoiPMFNBP p P₁ P₂ P₃) =
      (1 - p * P₁) * P₃ /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - delta p P₁ P₂)) +
        xiNBP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 := by
  rw [aoiMean_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  have hP₃_ne : 1 - P₃ ≠ 0 := (sub_pos.mpr hP₃₁).ne'
  have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
  have h1δ : 1 - delta p P₁ P₂ ≠ 0 := (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀).ne'
  have h1q : 1 - (1 - p * P₁) * (1 - P₃) ≠ 0 :=
    (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁).ne'
  have hden_eq : (1 - p * P₁) * P₃ - p * (1 - P₁) * P₂ =
      delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) := by
    rw [← eta_def, delta_sub_one_sub_mul]
  rw [hden_eq, xiNBP_eq_neg_one_sub_mul_eta_div hP₃_ne hden]
  have hB : (1 - p * P₁) * P₃ =
      (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) + eta p P₁ P₂ := by
    linarith [delta_sub_one_sub_mul p P₁ P₂ P₃]
  rw [hB]; field_simp; ring

/-- Unconditional `HasSum` evaluation of the second-moment series of `aoiPMFNBP` to its pole-free
rational closed form across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_aoiSecondMoment_aoiPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * aoiPMFNBP p P₁ P₂ P₃ (m + 1))
      ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
        eta p P₁ P₂ *
          (3 - delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) -
            delta p P₁ P₂ * ((1 - p * P₁) * (1 - P₃))) /
          ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2)) := by
  obtain ⟨hδ_abs, hq_abs, h1δ, h1q⟩ :=
    rate_bounds_and_denoms_ne_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  by_cases hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)
  · have hsum := ((hasSum_succ_sq_mul_pow hδ_abs).mul_left (p * P₁)).add
      ((hasSum_succ_sq_mul_nat_mul_pow_sub_one hδ_abs).mul_left
        (p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂)))
    have hval : p * P₁ * ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) +
        p * (1 - P₁) * P₂ * (1 - delta p P₁ P₂) *
          ((4 + 2 * delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 4) =
        (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
          eta p P₁ P₂ *
            (3 - delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) -
              delta p P₁ P₂ * ((1 - p * P₁) * (1 - P₃))) /
            ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) := by
      rw [← hres]
      have h1d : p * P₁ = 1 - delta p P₁ P₂ - eta p P₁ P₂ := by
        linarith [one_sub_delta p P₁ P₂]
      have heta : p * (1 - P₁) * P₂ = eta p P₁ P₂ := (eta_def p P₁ P₂).symm
      rw [heta, h1d]; field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFNBP_eq_resonant hP₃₀ hres (by omega : 1 ≤ m + 1), Nat.add_sub_cancel,
      show m + 1 - 2 = m - 1 by omega]; ring
  · have hP₃_ne : 1 - P₃ ≠ 0 := (sub_pos.mpr hP₃₁).ne'
    have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hres
    have hden_eq : (1 - p * P₁) * P₃ - p * (1 - P₁) * P₂ =
        delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) := by
      rw [← eta_def, delta_sub_one_sub_mul]
    set c₁ := (1 - p * P₁) * P₃ * (1 - delta p P₁ P₂) /
      ((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂)
    have hsum := ((hasSum_succ_sq_mul_pow hδ_abs).mul_left c₁).add
      ((hasSum_succ_sq_mul_pow hq_abs).mul_left (xiNBP p P₁ P₂ P₃))
    have hval : c₁ * ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) +
        xiNBP p P₁ P₂ P₃ *
          ((1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) =
        (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
          eta p P₁ P₂ *
            (3 - delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) -
              delta p P₁ P₂ * ((1 - p * P₁) * (1 - P₃))) /
            ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) := by
      dsimp [c₁]
      rw [hden_eq, xiNBP_eq_neg_one_sub_mul_eta_div hP₃_ne hres]
      have hB : (1 - p * P₁) * P₃ =
          (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) + eta p P₁ P₂ := by
        linarith [delta_sub_one_sub_mul p P₁ P₂ P₃]
      rw [hB]; field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFNBP_eq hp₀ hp₁ hP₁₁ hP₂₀ hP₃₀ hP₃₁ hres (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel]; dsimp [c₁]; ring

/-- Unconditional summability of the second-moment series of `aoiPMFNBP` on $(0, 1)^4$. -/
theorem summable_aoiSecondMoment_aoiPMFNBP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * aoiPMFNBP p P₁ P₂ P₃ (m + 1)) :=
  (hasSum_aoiSecondMoment_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).summable

/-- Pole-free closed-form second moment $\mathbb{E}[(\Delta_{NB}^P)^2]$ of the bufferless
preemptive relay system across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiSecondMoment_aoiPMFNBP_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiSecondMoment (aoiPMFNBP p P₁ P₂ P₃) =
      (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
        eta p P₁ P₂ *
          (3 - delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) -
            delta p P₁ P₂ * ((1 - p * P₁) * (1 - P₃))) /
          ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) := by
  rw [aoiSecondMoment_def]
  exact (hasSum_aoiSecondMoment_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Non-resonant closed-form second moment $\mathbb{E}[(\Delta_{NB}^P)^2]$ when
$\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem aoiSecondMoment_aoiPMFNBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    aoiSecondMoment (aoiPMFNBP p P₁ P₂ P₃) =
      (1 - p * P₁) * P₃ * (1 + delta p P₁ P₂) /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - delta p P₁ P₂) ^ 2) +
        xiNBP p P₁ P₂ P₃ * (1 + (1 - p * P₁) * (1 - P₃)) /
          (1 - (1 - p * P₁) * (1 - P₃)) ^ 3 := by
  rw [aoiSecondMoment_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  have hP₃_ne : 1 - P₃ ≠ 0 := (sub_pos.mpr hP₃₁).ne'
  have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
  have h1δ : 1 - delta p P₁ P₂ ≠ 0 := (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀).ne'
  have h1q : 1 - (1 - p * P₁) * (1 - P₃) ≠ 0 :=
    (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁).ne'
  have hden_eq : (1 - p * P₁) * P₃ - p * (1 - P₁) * P₂ =
      delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) := by
    rw [← eta_def, delta_sub_one_sub_mul]
  rw [hden_eq, xiNBP_eq_neg_one_sub_mul_eta_div hP₃_ne hden]
  have hB : (1 - p * P₁) * P₃ =
      (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) + eta p P₁ P₂ := by
    linarith [delta_sub_one_sub_mul p P₁ P₂ P₃]
  rw [hB]; field_simp; ring

/-- Pole-free closed-form variance $\mathrm{Var}[\Delta_{NB}^P]$ of the bufferless preemptive
relay system across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiVariance_aoiPMFNBP_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiVariance (aoiPMFNBP p P₁ P₂ P₃) =
      delta p P₁ P₂ / (1 - delta p P₁ P₂) ^ 2 +
        (eta p P₁ P₂ * (1 - delta p P₁ P₂) * (1 + (1 - p * P₁) * (1 - P₃)) -
            (eta p P₁ P₂) ^ 2) /
          ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) := by
  have h1δ : 1 - delta p P₁ P₂ ≠ 0 := (one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀).ne'
  have h1q : 1 - (1 - p * P₁) * (1 - P₃) ≠ 0 :=
    (one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁).ne'
  rw [aoiVariance_def,
    aoiSecondMoment_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiMean_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  field_simp; ring

/-- Variance decomposition $\mathrm{Var}[\Delta_{NB}^P] = \mathbb{E}[(\Delta_{NB}^P)^2] -
(\mathbb{E}[\Delta_{NB}^P])^2$ in terms of the non-resonant closed-form moments when
$\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem aoiVariance_aoiPMFNBP_eq_sub {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    aoiVariance (aoiPMFNBP p P₁ P₂ P₃) =
      ((1 - p * P₁) * P₃ * (1 + delta p P₁ P₂) /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - delta p P₁ P₂) ^ 2) +
        xiNBP p P₁ P₂ P₃ * (1 + (1 - p * P₁) * (1 - P₃)) /
          (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) -
      ((1 - p * P₁) * P₃ /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - delta p P₁ P₂)) +
        xiNBP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) ^ 2 := by
  rw [aoiVariance_def,
    aoiSecondMoment_aoiPMFNBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden,
    aoiMean_aoiPMFNBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical Bochner expectation of `aoiDistributionNBP` in pole-free rational form across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem integral_aoiDistributionNBP_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      1 / (1 - delta p P₁ P₂) +
        eta p P₁ P₂ / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃))) := by
  rw [aoiDistributionNBP_def,
    integral_aoiPMFOfSeries_eq_aoiMean _ _ _
      (summable_aoiMean_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁),
    aoiMean_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]

/-- Canonical Bochner expectation of `aoiDistributionNBP` in non-resonant closed form when
$\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem integral_aoiDistributionNBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (1 - p * P₁) * P₃ /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - delta p P₁ P₂)) +
        xiNBP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 := by
  rw [integral_aoiDistributionNBP_eq_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    ← aoiMean_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiMean_aoiPMFNBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical Bochner expectation of the destination-age coordinate `s.1.1` directly under
`(stationaryPMFNBP ...).toMeasure` on `State2D` across all $(0, 1)^4$. -/
theorem integral_stationaryPMFNBP_fst_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ s : State2D, (s.1.1 : ℝ)
        ∂(stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      1 / (1 - delta p P₁ P₂) +
        eta p P₁ P₂ / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃))) := by
  rw [← integral_map (measurable_of_countable (fun s : State2D ↦ s.1.1)).aemeasurable
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable,
    map_fst_toMeasure_stationaryPMFNBP, integral_aoiDistributionNBP_eq_poleFree]

/-- Non-resonant Bochner expectation of `s.1.1` under `(stationaryPMFNBP ...).toMeasure` when
$\delta \ne (1 - p P_1)(1 - P_3)$. -/
theorem integral_stationaryPMFNBP_fst_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    (∫ s : State2D, (s.1.1 : ℝ)
        ∂(stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (1 - p * P₁) * P₃ /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - delta p P₁ P₂)) +
        xiNBP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 := by
  rw [← integral_map (measurable_of_countable (fun s : State2D ↦ s.1.1)).aemeasurable
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable,
    map_fst_toMeasure_stationaryPMFNBP,
    integral_aoiDistributionNBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical Bochner second moment of `aoiDistributionNBP` in pole-free rational form on
$(0, 1)^4$. -/
theorem integral_sq_aoiDistributionNBP_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ^ 2
        ∂(aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
        eta p P₁ P₂ *
          (3 - delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) -
            delta p P₁ P₂ * ((1 - p * P₁) * (1 - P₃))) /
          ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) := by
  rw [aoiDistributionNBP_def,
    integral_sq_aoiPMFOfSeries_eq_aoiSecondMoment _ _ _
      (summable_aoiSecondMoment_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁),
    aoiSecondMoment_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]

/-- Canonical Bochner second moment of `aoiDistributionNBP` in non-resonant closed form when
$\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem integral_sq_aoiDistributionNBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    (∫ n : ℕ, (n : ℝ) ^ 2
        ∂(aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (1 - p * P₁) * P₃ * (1 + delta p P₁ P₂) /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - delta p P₁ P₂) ^ 2) +
        xiNBP p P₁ P₂ P₃ * (1 + (1 - p * P₁) * (1 - P₃)) /
          (1 - (1 - p * P₁) * (1 - P₃)) ^ 3 := by
  rw [integral_sq_aoiDistributionNBP_eq_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    ← aoiSecondMoment_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiSecondMoment_aoiPMFNBP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Identification of `ProbabilityTheory.variance` on `(aoiDistributionNBP ...).toMeasure` with
`aoiVariance (aoiPMFNBP p P₁ P₂ P₃)` across $(0, 1)^4$. -/
theorem variance_aoiDistributionNBP_eq_aoiVariance {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      aoiVariance (aoiPMFNBP p P₁ P₂ P₃) := by
  rw [aoiDistributionNBP_def]
  exact variance_aoiPMFOfSeries_eq_aoiVariance _ _ _
    (summable_aoiSecondMoment_aoiPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Pole-free closed-form `ProbabilityTheory.variance` of `aoiDistributionNBP` across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem variance_aoiDistributionNBP_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      delta p P₁ P₂ / (1 - delta p P₁ P₂) ^ 2 +
        (eta p P₁ P₂ * (1 - delta p P₁ P₂) * (1 + (1 - p * P₁) * (1 - P₃)) -
            (eta p P₁ P₂) ^ 2) /
          ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) := by
  rw [variance_aoiDistributionNBP_eq_aoiVariance,
    aoiVariance_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]

/-- Closed-form `ProbabilityTheory.variance` of `aoiDistributionNBP` in the non-resonant regime
$\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem variance_aoiDistributionNBP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      ((1 - p * P₁) * P₃ * (1 + delta p P₁ P₂) /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - delta p P₁ P₂) ^ 2) +
        xiNBP p P₁ P₂ P₃ * (1 + (1 - p * P₁) * (1 - P₃)) /
          (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) -
      ((1 - p * P₁) * P₃ /
          (((1 - p * P₁) * P₃ - p * (1 - P₁) * P₂) * (1 - delta p P₁ P₂)) +
        xiNBP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) ^ 2 := by
  rw [variance_aoiDistributionNBP_eq_aoiVariance,
    aoiVariance_aoiPMFNBP_eq_sub hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical `ProbabilityTheory.variance` of the destination-age coordinate `s.1.1` under
`(stationaryPMFNBP ...).toMeasure` on `State2D` across all $(0, 1)^4$. -/
theorem variance_stationaryPMFNBP_fst_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    variance (fun s : State2D ↦ (s.1.1 : ℝ))
        (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      aoiVariance (aoiPMFNBP p P₁ P₂ P₃) := by
  change variance ((fun n : ℕ ↦ (n : ℝ)) ∘ (fun s : State2D ↦ s.1.1))
    (stationaryPMFNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure = _
  rw [← variance_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable,
    map_fst_toMeasure_stationaryPMFNBP, variance_aoiDistributionNBP_eq_aoiVariance]

/-! ### Mean, Second Moment, and Variance of $\Delta_{NB}^{NP}$ (Eqs. (25), (27)–(28)) -/

private lemma beta2NBNP_eq_threeVar (p P₁ P₂ P₃ : ℝ) :
    beta2NBNP p P₁ P₂ P₃ =
      ((1 - (1 - p * P₁) * (1 - P₃)) * eta p P₁ P₂ * ((1 - p * P₁) * P₃)) /
        ((1 - (1 - p * P₁) * (1 - P₃) + eta p P₁ P₂) *
          ((1 - p * P₁) * (1 - P₃) - delta p P₁ P₂)) := by
  rw [beta2NBNP_def, eta_def, div_mul_div_comm]
  congr 1; ring

/-- Unconditional `HasSum` evaluation of the first-moment series of `aoiPMFNBNP` to its pole-free
rational closed form across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_aoiMean_aoiPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFNBNP p P₁ P₂ P₃ (m + 1))
      (1 / (1 - delta p P₁ P₂) +
        eta p P₁ P₂ * (1 - p * P₁) * P₃ /
          ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
        eta p P₁ P₂ /
          ((1 - (1 - p * P₁) * (1 - P₃) + eta p P₁ P₂) *
            (1 - (1 - p * P₁) * (1 - P₃)))) := by
  have hδ_abs := abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
  have hq_abs := abs_one_sub_p_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₃₀ hP₃₁
  set A : ℝ := p * P₁
  set B : ℝ := (1 - p * P₁) * P₃
  set η : ℝ := eta p P₁ P₂
  have hA_pos : 0 < A := mul_pos hp₀ hP₁₀
  have hB_pos : 0 < B := mul_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) hP₃₀
  have hη_pos : 0 < η := eta_pos hp₀ hP₁₁ hP₂₀
  have h1δ_eq : 1 - delta p P₁ P₂ = A + η := one_sub_delta p P₁ P₂
  have h1q_eq : 1 - (1 - p * P₁) * (1 - P₃) = A + B := by dsimp [A, B]; ring
  have hAη : A + η ≠ 0 := (add_pos hA_pos hη_pos).ne'
  have hAB : A + B ≠ 0 := (add_pos hA_pos hB_pos).ne'
  have hABη : A + B + η ≠ 0 := (add_pos (add_pos hA_pos hB_pos) hη_pos).ne'
  by_cases hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)
  · have hB_eq_η : B = η := by
      have h0 : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) = 0 := sub_eq_zero.mpr hres
      have hd := delta_sub_one_sub_mul p P₁ P₂ P₃
      dsimp [B, η]; linarith
    set c₁ := (p * (1 - P₁) * P₂) * (p * P₁ + sumZeroNBNP p P₁ P₂ P₃ * ((1 - p * P₁) * P₃))
    set c₂ := sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) ^ 2 * ((1 - p * P₁) * P₃)
    have hsum := (((hasSum_succ_mul_pow hδ_abs).mul_left (p * P₁)).add
      ((hasSum_succ_mul_nat_mul_pow_sub_one hδ_abs).mul_left c₁)).add
      ((hasSum_succ_mul_quad_pow_sub_two hδ_abs).mul_left c₂)
    have hval : p * P₁ * (1 / (1 - delta p P₁ P₂) ^ 2) +
        c₁ * (2 / (1 - delta p P₁ P₂) ^ 3) + c₂ * (3 / (1 - delta p P₁ P₂) ^ 4) =
        1 / (1 - delta p P₁ P₂) +
          η * (1 - p * P₁) * P₃ /
            ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
          η / ((1 - (1 - p * P₁) * (1 - P₃) + η) * (1 - (1 - p * P₁) * (1 - P₃))) := by
      have hc1 : c₁ = η * (A + ((A + B) / (A + B + η)) * B) := by
        dsimp [c₁]; rw [sumZeroNBNP_def, ← eta_def, h1q_eq]
      have hc2 : c₂ = ((A + B) / (A + B + η)) * η ^ 2 * B := by
        dsimp [c₂]; rw [sumZeroNBNP_def, ← eta_def, h1q_eq]
      have hpP₁ : p * P₁ = A := rfl
      have hmulB : η * (1 - p * P₁) * P₃ = η * B := by dsimp [B]; ring
      rw [hc1, hc2, hpP₁, hmulB, h1δ_eq, h1q_eq, hB_eq_η]
      have hAη2 : A + η + η ≠ 0 := by linarith
      field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFNBNP_eq_resonant p P₁ P₂ P₃ (by omega : 1 ≤ m + 1) hres, Nat.add_sub_cancel,
      show m + 1 - 2 = m - 1 by omega, show m + 1 - 3 = m - 2 by omega]
    dsimp [c₁, c₂]; ring
  · set c₁ := beta1NBNP p P₁ P₂ P₃ +
      (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        beta1NBNP p P₁ P₂ P₃
    set c₂ := beta2NBNP p P₁ P₂ P₃ -
      (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        beta1NBNP p P₁ P₂ P₃
    set c₃ := p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃
    have hsum := (((hasSum_succ_mul_pow hδ_abs).mul_left c₁).add
      ((hasSum_succ_mul_pow hq_abs).mul_left c₂)).add
      ((hasSum_succ_mul_nat_mul_pow_sub_one hq_abs).mul_left c₃)
    have hsub1 : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) = B - η := by
      dsimp [B, η]; exact delta_sub_one_sub_mul p P₁ P₂ P₃
    have hsub2 : (1 - p * P₁) * (1 - P₃) - delta p P₁ P₂ = η - B := by linarith
    have hBη : B - η ≠ 0 := by rw [← hsub1]; exact sub_ne_zero.mpr hres
    have hηB : η - B ≠ 0 := by rw [← hsub2]; exact sub_ne_zero.mpr (Ne.symm hres)
    have hval : c₁ * (1 / (1 - delta p P₁ P₂) ^ 2) +
        c₂ * (1 / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
        c₃ * (2 / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) =
        1 / (1 - delta p P₁ P₂) +
          η * (1 - p * P₁) * P₃ /
            ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
          η / ((1 - (1 - p * P₁) * (1 - P₃) + η) * (1 - (1 - p * P₁) * (1 - P₃))) := by
      dsimp [c₁, c₂, c₃]
      rw [beta1NBNP_def, beta2NBNP_eq_threeVar, ← eta_def, h1δ_eq, h1q_eq, hsub1, hsub2]
      have hpP₁ : p * P₁ = A := rfl
      have hmulB : η * (1 - p * P₁) * P₃ = η * B := by dsimp [B]; ring
      rw [hpP₁, hmulB]
      change ((A - (A + B) * η * B / ((A + B + η) * (η - B)) +
            η / (B - η) * (A - (A + B) * η * B / ((A + B + η) * (η - B)))) *
          (1 / (A + η) ^ 2) +
        ((A + B) * η * B / ((A + B + η) * (η - B)) -
            η / (B - η) * (A - (A + B) * η * B / ((A + B + η) * (η - B)))) *
          (1 / (A + B) ^ 2) +
        η * ((A + B) * η * B / ((A + B + η) * (η - B))) * (2 / (A + B) ^ 3)) =
        1 / (A + η) + η * B / ((A + η) * (A + B) ^ 2) + η / ((A + B + η) * (A + B))
      field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFNBNP_succ_eq p P₁ P₂ P₃ m hres]; dsimp [c₁, c₂, c₃]; ring

/-- Unconditional summability of the first-moment series of `aoiPMFNBNP` on $(0, 1)^4$. -/
theorem summable_aoiMean_aoiPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFNBNP p P₁ P₂ P₃ (m + 1)) :=
  (hasSum_aoiMean_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).summable

/-- Pole-free closed-form average Age of Information $\mathbb{E}[\Delta_{NB}^{NP}]$ for the
bufferless non-preemptive relay system across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiMean_aoiPMFNBNP_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFNBNP p P₁ P₂ P₃) =
      1 / (1 - delta p P₁ P₂) +
        eta p P₁ P₂ * (1 - p * P₁) * P₃ /
          ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
        eta p P₁ P₂ /
          ((1 - (1 - p * P₁) * (1 - P₃) + eta p P₁ P₂) *
            (1 - (1 - p * P₁) * (1 - P₃))) := by
  rw [aoiMean_def]
  exact (hasSum_aoiMean_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Closed-form average Age of Information $\mathbb{E}[\Delta_{NB}^{NP}]$ in terms of $\beta_1$
and $\beta_2$ in the non-resonant regime $\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem aoiMean_aoiPMFNBNP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    aoiMean (aoiPMFNBNP p P₁ P₂ P₃) =
      beta1NBNP p P₁ P₂ P₃ / (1 - delta p P₁ P₂) ^ 2 +
        beta2NBNP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 +
        p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ *
          (2 - delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) /
          ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
        2 * p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ /
          (1 - (1 - p * P₁) * (1 - P₃)) ^ 3 := by
  obtain ⟨hδ_abs, hq_abs, h1δ, h1q⟩ :=
    rate_bounds_and_denoms_ne_zero hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁
  have hsub : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) ≠ 0 := sub_ne_zero.mpr hden
  set c₁ := beta1NBNP p P₁ P₂ P₃ +
    (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) * beta1NBNP p P₁ P₂ P₃
  set c₂ := beta2NBNP p P₁ P₂ P₃ -
    (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) * beta1NBNP p P₁ P₂ P₃
  set c₃ := p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃
  have hsum := (((hasSum_succ_mul_pow hδ_abs).mul_left c₁).add
    ((hasSum_succ_mul_pow hq_abs).mul_left c₂)).add
    ((hasSum_succ_mul_nat_mul_pow_sub_one hq_abs).mul_left c₃)
  have hcongr : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * aoiPMFNBNP p P₁ P₂ P₃ (m + 1)) =
      fun m ↦ c₁ * (((m + 1 : ℕ) : ℝ) * (delta p P₁ P₂) ^ m) +
        c₂ * (((m + 1 : ℕ) : ℝ) * ((1 - p * P₁) * (1 - P₃)) ^ m) +
        c₃ * (((m + 1 : ℕ) : ℝ) * (m : ℝ) * ((1 - p * P₁) * (1 - P₃)) ^ (m - 1)) := by
    ext m; rw [aoiPMFNBNP_succ_eq p P₁ P₂ P₃ m hden]; dsimp [c₁, c₂, c₃]; ring
  rw [aoiMean_def, hcongr, hsum.tsum_eq]
  dsimp [c₁, c₂, c₃]
  set δ := delta p P₁ P₂
  set q := (1 - p * P₁) * (1 - P₃)
  set η := p * (1 - P₁) * P₂
  set β₁ := beta1NBNP p P₁ P₂ P₃
  set β₂ := beta2NBNP p P₁ P₂ P₃
  have h2 : 2 - δ - q = (1 - δ) + (1 - q) := by ring
  rw [h2]; field_simp; ring

/-- Unconditional `HasSum` evaluation of the second-moment series of `aoiPMFNBNP` to a pole-free
rational closed form across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem hasSum_aoiSecondMoment_aoiPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * aoiPMFNBNP p P₁ P₂ P₃ (m + 1))
      ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
        eta p P₁ P₂ * ((1 - p * P₁) * P₃) *
          (2 / ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
            (1 + (1 - p * P₁) * (1 - P₃)) /
              ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 3)) +
        sumZeroNBNP p P₁ P₂ P₃ * eta p P₁ P₂ *
          (2 / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
            2 * eta p P₁ P₂ * ((1 - p * P₁) * P₃) /
              ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 4) +
            (1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3)) := by
  have hδ_abs := abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
  have hq_abs := abs_one_sub_p_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₃₀ hP₃₁
  set A : ℝ := p * P₁
  set B : ℝ := (1 - p * P₁) * P₃
  set η : ℝ := eta p P₁ P₂
  have hA_pos : 0 < A := mul_pos hp₀ hP₁₀
  have hB_pos : 0 < B := mul_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) hP₃₀
  have hη_pos : 0 < η := eta_pos hp₀ hP₁₁ hP₂₀
  have h1δ_eq : 1 - delta p P₁ P₂ = A + η := one_sub_delta p P₁ P₂
  have h1pδ_eq : 1 + delta p P₁ P₂ = 2 - A - η := by linarith
  have h1q_eq : 1 - (1 - p * P₁) * (1 - P₃) = A + B := by dsimp [A, B]; ring
  have h1pq_eq : 1 + (1 - p * P₁) * (1 - P₃) = 2 - A - B := by linarith
  have hAη : A + η ≠ 0 := (add_pos hA_pos hη_pos).ne'
  have hAB : A + B ≠ 0 := (add_pos hA_pos hB_pos).ne'
  have hABη : A + B + η ≠ 0 := (add_pos (add_pos hA_pos hB_pos) hη_pos).ne'
  by_cases hres : delta p P₁ P₂ = (1 - p * P₁) * (1 - P₃)
  · have hB_eq_η : B = η := by
      have h0 : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) = 0 := sub_eq_zero.mpr hres
      have hd := delta_sub_one_sub_mul p P₁ P₂ P₃
      dsimp [B, η]; linarith
    set c₁ := (p * (1 - P₁) * P₂) * (p * P₁ + sumZeroNBNP p P₁ P₂ P₃ * ((1 - p * P₁) * P₃))
    set c₂ := sumZeroNBNP p P₁ P₂ P₃ * (p * (1 - P₁) * P₂) ^ 2 * ((1 - p * P₁) * P₃)
    have hsum := (((hasSum_succ_sq_mul_pow hδ_abs).mul_left (p * P₁)).add
      ((hasSum_succ_sq_mul_nat_mul_pow_sub_one hδ_abs).mul_left c₁)).add
      ((hasSum_succ_sq_mul_quad_pow_sub_two hδ_abs).mul_left c₂)
    have hval : p * P₁ * ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) +
        c₁ * ((4 + 2 * delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 4) +
        c₂ * ((9 + 3 * delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 5) =
        (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
          η * B * (2 / ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
            (1 + (1 - p * P₁) * (1 - P₃)) /
              ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 3)) +
          sumZeroNBNP p P₁ P₂ P₃ * η *
            (2 / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
              2 * η * B / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 4) +
              (1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) := by
      have hc1 : c₁ = η * (A + ((A + B) / (A + B + η)) * B) := by
        dsimp [c₁]; rw [sumZeroNBNP_def, ← eta_def, h1q_eq]
      have hc2 : c₂ = ((A + B) / (A + B + η)) * η ^ 2 * B := by
        dsimp [c₂]; rw [sumZeroNBNP_def, ← eta_def, h1q_eq]
      have hpP₁ : p * P₁ = A := rfl
      have hδ_sub : delta p P₁ P₂ = 1 - A - η := by linarith
      rw [hc1, hc2, hpP₁, sumZeroNBNP_def, ← eta_def, h1δ_eq, h1pδ_eq, h1q_eq, h1pq_eq,
        hδ_sub]
      change A * ((2 - A - η) / (A + η) ^ 3) +
          η * (A + (A + B) / (A + B + η) * B) * ((4 + 2 * (1 - A - η)) / (A + η) ^ 4) +
          (A + B) / (A + B + η) * η ^ 2 * B * ((9 + 3 * (1 - A - η)) / (A + η) ^ 5) =
        (2 - A - η) / (A + η) ^ 2 +
          η * B * (2 / ((A + η) ^ 2 * (A + B) ^ 2) + (2 - A - B) / ((A + η) * (A + B) ^ 3)) +
          (A + B) / (A + B + η) * η *
            (2 / ((A + η) * (A + B) ^ 2) + 2 * η * B / ((A + η) * (A + B) ^ 4) +
              (2 - A - B) / (A + B) ^ 3)
      rw [hB_eq_η]
      have hAη2 : A + η + η ≠ 0 := by linarith
      field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFNBNP_eq_resonant p P₁ P₂ P₃ (by omega : 1 ≤ m + 1) hres, Nat.add_sub_cancel,
      show m + 1 - 2 = m - 1 by omega, show m + 1 - 3 = m - 2 by omega]
    dsimp [c₁, c₂]; ring
  · set c₁ := beta1NBNP p P₁ P₂ P₃ +
      (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        beta1NBNP p P₁ P₂ P₃
    set c₂ := beta2NBNP p P₁ P₂ P₃ -
      (p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        beta1NBNP p P₁ P₂ P₃
    set c₃ := p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃
    have hsum := (((hasSum_succ_sq_mul_pow hδ_abs).mul_left c₁).add
      ((hasSum_succ_sq_mul_pow hq_abs).mul_left c₂)).add
      ((hasSum_succ_sq_mul_nat_mul_pow_sub_one hq_abs).mul_left c₃)
    have hsub1 : delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃) = B - η := by
      dsimp [B, η]; exact delta_sub_one_sub_mul p P₁ P₂ P₃
    have hsub2 : (1 - p * P₁) * (1 - P₃) - delta p P₁ P₂ = η - B := by linarith
    have hBη : B - η ≠ 0 := by rw [← hsub1]; exact sub_ne_zero.mpr hres
    have hηB : η - B ≠ 0 := by rw [← hsub2]; exact sub_ne_zero.mpr (Ne.symm hres)
    have hq_sub : 4 + 2 * ((1 - p * P₁) * (1 - P₃)) = 6 - 2 * A - 2 * B := by linarith
    have hval : c₁ * ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) +
        c₂ * ((1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) +
        c₃ * ((4 + 2 * ((1 - p * P₁) * (1 - P₃))) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 4) =
        (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
          η * B * (2 / ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
            (1 + (1 - p * P₁) * (1 - P₃)) /
              ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 3)) +
          sumZeroNBNP p P₁ P₂ P₃ * η *
            (2 / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
              2 * η * B / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 4) +
              (1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) := by
      dsimp [c₁, c₂, c₃]
      rw [beta1NBNP_def, beta2NBNP_eq_threeVar, sumZeroNBNP_def, ← eta_def, h1δ_eq, h1pδ_eq,
        hq_sub, h1q_eq, h1pq_eq, hsub1, hsub2]
      have hpP₁ : p * P₁ = A := rfl
      rw [hpP₁]
      change ((A - (A + B) * η * B / ((A + B + η) * (η - B)) +
            η / (B - η) * (A - (A + B) * η * B / ((A + B + η) * (η - B)))) *
          ((2 - A - η) / (A + η) ^ 3) +
        ((A + B) * η * B / ((A + B + η) * (η - B)) -
            η / (B - η) * (A - (A + B) * η * B / ((A + B + η) * (η - B)))) *
          ((2 - A - B) / (A + B) ^ 3) +
        η * ((A + B) * η * B / ((A + B + η) * (η - B))) *
          ((6 - 2 * A - 2 * B) / (A + B) ^ 4)) =
        (2 - A - η) / (A + η) ^ 2 +
          η * B * (2 / ((A + η) ^ 2 * (A + B) ^ 2) + (2 - A - B) / ((A + η) * (A + B) ^ 3)) +
          (A + B) / (A + B + η) * η *
            (2 / ((A + η) * (A + B) ^ 2) + 2 * η * B / ((A + η) * (A + B) ^ 4) +
              (2 - A - B) / (A + B) ^ 3)
      field_simp; ring
    rw [hval] at hsum
    refine hsum.congr_fun fun m ↦ ?_
    rw [aoiPMFNBNP_succ_eq p P₁ P₂ P₃ m hres]; dsimp [c₁, c₂, c₃]; ring

/-- Unconditional summability of the second-moment series of `aoiPMFNBNP` on $(0, 1)^4$. -/
theorem summable_aoiSecondMoment_aoiPMFNBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * aoiPMFNBNP p P₁ P₂ P₃ (m + 1)) :=
  (hasSum_aoiSecondMoment_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).summable

/-- Pole-free closed-form second moment $\mathbb{E}[(\Delta_{NB}^{NP})^2]$ of the bufferless
non-preemptive relay system across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiSecondMoment_aoiPMFNBNP_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiSecondMoment (aoiPMFNBNP p P₁ P₂ P₃) =
      (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
        eta p P₁ P₂ * ((1 - p * P₁) * P₃) *
          (2 / ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
            (1 + (1 - p * P₁) * (1 - P₃)) /
              ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 3)) +
        sumZeroNBNP p P₁ P₂ P₃ * eta p P₁ P₂ *
          (2 / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
            2 * eta p P₁ P₂ * ((1 - p * P₁) * P₃) /
              ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 4) +
            (1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) := by
  rw [aoiSecondMoment_def]
  exact (hasSum_aoiSecondMoment_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).tsum_eq

/-- Closed-form second moment $\mathbb{E}[(\Delta_{NB}^{NP})^2]$ in terms of $\beta_1$ and
$\beta_2$ in the non-resonant regime $\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem aoiSecondMoment_aoiPMFNBNP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    aoiSecondMoment (aoiPMFNBNP p P₁ P₂ P₃) =
      (beta1NBNP p P₁ P₂ P₃ +
          p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) +
      (beta2NBNP p P₁ P₂ P₃ -
          p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        ((1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) +
      p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ *
        ((4 + 2 * ((1 - p * P₁) * (1 - P₃))) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 4) := by
  have hδ_abs := abs_delta_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁
  have hq_abs := abs_one_sub_p_mul_one_sub_lt_one hp₀ hp₁ hP₁₀ hP₁₁ hP₃₀ hP₃₁
  set c₁ := beta1NBNP p P₁ P₂ P₃ +
    p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))
  set c₂ := beta2NBNP p P₁ P₂ P₃ -
    p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))
  set c₃ := p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃
  have hsum := (((hasSum_succ_sq_mul_pow hδ_abs).mul_left c₁).add
    ((hasSum_succ_sq_mul_pow hq_abs).mul_left c₂)).add
    ((hasSum_succ_sq_mul_nat_mul_pow_sub_one hq_abs).mul_left c₃)
  have hcongr : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ 2 * aoiPMFNBNP p P₁ P₂ P₃ (m + 1)) =
      fun m ↦ c₁ * (((m + 1 : ℕ) : ℝ) ^ 2 * (delta p P₁ P₂) ^ m) +
        c₂ * (((m + 1 : ℕ) : ℝ) ^ 2 * ((1 - p * P₁) * (1 - P₃)) ^ m) +
        c₃ * (((m + 1 : ℕ) : ℝ) ^ 2 * (m : ℝ) * ((1 - p * P₁) * (1 - P₃)) ^ (m - 1)) := by
    ext m
    rw [aoiPMFNBNP_succ_eq p P₁ P₂ P₃ m hden]; dsimp [c₁, c₂, c₃]
    have hdiv : p * (1 - P₁) * P₂ / (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) *
        beta1NBNP p P₁ P₂ P₃ =
        p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ /
          (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) := div_mul_eq_mul_div _ _ _
    rw [hdiv]; ring
  rw [aoiSecondMoment_def, hcongr, hsum.tsum_eq]

/-- Canonical Bochner expectation of `aoiDistributionNBNP` in pole-free rational form across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem integral_aoiDistributionNBNP_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      1 / (1 - delta p P₁ P₂) +
        eta p P₁ P₂ * (1 - p * P₁) * P₃ /
          ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
        eta p P₁ P₂ /
          ((1 - (1 - p * P₁) * (1 - P₃) + eta p P₁ P₂) *
            (1 - (1 - p * P₁) * (1 - P₃))) := by
  rw [aoiDistributionNBNP_def,
    integral_aoiPMFOfSeries_eq_aoiMean _ _ _
      (summable_aoiMean_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁),
    aoiMean_aoiPMFNBNP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]

/-- Canonical Bochner expectation of `aoiDistributionNBNP` in non-resonant closed form when
$\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem integral_aoiDistributionNBNP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      beta1NBNP p P₁ P₂ P₃ / (1 - delta p P₁ P₂) ^ 2 +
        beta2NBNP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 +
        p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ *
          (2 - delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) /
          ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
        2 * p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ /
          (1 - (1 - p * P₁) * (1 - P₃)) ^ 3 := by
  rw [integral_aoiDistributionNBNP_eq_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    ← aoiMean_aoiPMFNBNP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiMean_aoiPMFNBNP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical Bochner expectation of the destination-age coordinate `s.1.1` directly under
`(stationaryPMFNBNP ...).toMeasure` on `State2D` across all $(0, 1)^4$. -/
theorem integral_stationaryPMFNBNP_fst_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ s : State2D, (s.1.1 : ℝ)
        ∂(stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      1 / (1 - delta p P₁ P₂) +
        eta p P₁ P₂ * (1 - p * P₁) * P₃ /
          ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
        eta p P₁ P₂ /
          ((1 - (1 - p * P₁) * (1 - P₃) + eta p P₁ P₂) *
            (1 - (1 - p * P₁) * (1 - P₃))) := by
  rw [← integral_map (measurable_of_countable (fun s : State2D ↦ s.1.1)).aemeasurable
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable,
    map_fst_toMeasure_stationaryPMFNBNP, integral_aoiDistributionNBNP_eq_poleFree]

/-- Non-resonant Bochner expectation of `s.1.1` under `(stationaryPMFNBNP ...).toMeasure` when
$\delta \ne (1 - p P_1)(1 - P_3)$. -/
theorem integral_stationaryPMFNBNP_fst_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    (∫ s : State2D, (s.1.1 : ℝ)
        ∂(stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      beta1NBNP p P₁ P₂ P₃ / (1 - delta p P₁ P₂) ^ 2 +
        beta2NBNP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 +
        p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ *
          (2 - delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) /
          ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
        2 * p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ /
          (1 - (1 - p * P₁) * (1 - P₃)) ^ 3 := by
  rw [← integral_map (measurable_of_countable (fun s : State2D ↦ s.1.1)).aemeasurable
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).aestronglyMeasurable,
    map_fst_toMeasure_stationaryPMFNBNP,
    integral_aoiDistributionNBNP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical Bochner second moment of `aoiDistributionNBNP` in pole-free rational form across
$(0, 1)^4$. -/
theorem integral_sq_aoiDistributionNBNP_eq_poleFree {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ^ 2
        ∂(aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 2 +
        eta p P₁ P₂ * ((1 - p * P₁) * P₃) *
          (2 / ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
            (1 + (1 - p * P₁) * (1 - P₃)) /
              ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 3)) +
        sumZeroNBNP p P₁ P₂ P₃ * eta p P₁ P₂ *
          (2 / ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
            2 * eta p P₁ P₂ * ((1 - p * P₁) * P₃) /
              ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 4) +
            (1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) := by
  rw [aoiDistributionNBNP_def,
    integral_sq_aoiPMFOfSeries_eq_aoiSecondMoment _ _ _
      (summable_aoiSecondMoment_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁),
    aoiSecondMoment_aoiPMFNBNP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]

/-- Canonical Bochner second moment of `aoiDistributionNBNP` in non-resonant closed form when
$\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem integral_sq_aoiDistributionNBNP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    (∫ n : ℕ, (n : ℝ) ^ 2
        ∂(aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) =
      (beta1NBNP p P₁ P₂ P₃ +
          p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) +
      (beta2NBNP p P₁ P₂ P₃ -
          p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        ((1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) +
      p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ *
        ((4 + 2 * ((1 - p * P₁) * (1 - P₃))) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 4) := by
  rw [integral_sq_aoiDistributionNBNP_eq_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    ← aoiSecondMoment_aoiPMFNBNP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiSecondMoment_aoiPMFNBNP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Identification of `ProbabilityTheory.variance` on `(aoiDistributionNBNP ...).toMeasure` with
`aoiVariance (aoiPMFNBNP p P₁ P₂ P₃)` across all $(0, 1)^4$. -/
theorem variance_aoiDistributionNBNP_eq_aoiVariance {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      aoiVariance (aoiPMFNBNP p P₁ P₂ P₃) := by
  rw [aoiDistributionNBNP_def]
  exact variance_aoiPMFOfSeries_eq_aoiVariance _ _ _
    (summable_aoiSecondMoment_aoiPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Closed-form `ProbabilityTheory.variance` of `aoiDistributionNBNP` in the non-resonant regime
$\delta \ne (1 - p P_1)(1 - P_3)$ on $(0, 1)^4$. -/
theorem variance_aoiDistributionNBNP_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1)
    (hden : delta p P₁ P₂ ≠ (1 - p * P₁) * (1 - P₃)) :
    variance (fun n : ℕ ↦ (n : ℝ))
        (aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      ((beta1NBNP p P₁ P₂ P₃ +
          p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        ((1 + delta p P₁ P₂) / (1 - delta p P₁ P₂) ^ 3) +
      (beta2NBNP p P₁ P₂ P₃ -
          p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ /
            (delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃))) *
        ((1 + (1 - p * P₁) * (1 - P₃)) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) +
      p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ *
        ((4 + 2 * ((1 - p * P₁) * (1 - P₃))) / (1 - (1 - p * P₁) * (1 - P₃)) ^ 4)) -
      (beta1NBNP p P₁ P₂ P₃ / (1 - delta p P₁ P₂) ^ 2 +
        beta2NBNP p P₁ P₂ P₃ / (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 +
        p * (1 - P₁) * P₂ * beta1NBNP p P₁ P₂ P₃ *
          (2 - delta p P₁ P₂ - (1 - p * P₁) * (1 - P₃)) /
          ((1 - delta p P₁ P₂) ^ 2 * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2) +
        2 * p * (1 - P₁) * P₂ * beta2NBNP p P₁ P₂ P₃ /
          (1 - (1 - p * P₁) * (1 - P₃)) ^ 3) ^ 2 := by
  rw [variance_aoiDistributionNBNP_eq_aoiVariance, aoiVariance_def,
    aoiSecondMoment_aoiPMFNBNP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden,
    aoiMean_aoiPMFNBNP_eq hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁ hden]

/-- Canonical `ProbabilityTheory.variance` of the destination-age coordinate `s.1.1` under
`(stationaryPMFNBNP ...).toMeasure` on `State2D` across all $(0, 1)^4$. -/
theorem variance_stationaryPMFNBNP_fst_eq {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    variance (fun s : State2D ↦ (s.1.1 : ℝ))
        (stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure =
      aoiVariance (aoiPMFNBNP p P₁ P₂ P₃) := by
  change variance ((fun n : ℕ ↦ (n : ℝ)) ∘ (fun s : State2D ↦ s.1.1))
    (stationaryPMFNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure = _
  rw [← variance_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aemeasurable,
    map_fst_toMeasure_stationaryPMFNBNP, variance_aoiDistributionNBNP_eq_aoiVariance]

/-! ### Universal Mean Comparisons Across $(0, 1)^4$ (Section VI, Equation (31)) -/

/-- Exact rational identity for the average-AoI gap
$\mathbb{E}[\Delta_{NB}^{NP}] - \mathbb{E}[\Delta_{NB}^P]$ across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiMean_nbnp_sub_nbp {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFNBNP p P₁ P₂ P₃) - aoiMean (aoiPMFNBP p P₁ P₂ P₃) =
      (eta p P₁ P₂) ^ 2 * (1 - p * P₁) * P₃ /
        ((1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 *
          (1 - (1 - p * P₁) * (1 - P₃) + eta p P₁ P₂)) := by
  rw [aoiMean_aoiPMFNBNP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    aoiMean_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  set A : ℝ := p * P₁
  set B : ℝ := (1 - p * P₁) * P₃
  set η : ℝ := eta p P₁ P₂
  have h1δ_eq : 1 - delta p P₁ P₂ = A + η := one_sub_delta p P₁ P₂
  have h1q_eq : 1 - (1 - p * P₁) * (1 - P₃) = A + B := by dsimp [A, B]; ring
  have hAη : A + η ≠ 0 := (add_pos (mul_pos hp₀ hP₁₀) (eta_pos hp₀ hP₁₁ hP₂₀)).ne'
  have hAB : A + B ≠ 0 :=
    (add_pos (mul_pos hp₀ hP₁₀) (mul_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) hP₃₀)).ne'
  have hABη : A + B + η ≠ 0 :=
    (add_pos (add_pos (mul_pos hp₀ hP₁₀) (mul_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) hP₃₀))
      (eta_pos hp₀ hP₁₁ hP₂₀)).ne'
  have hmul1 : η * (1 - p * P₁) * P₃ = η * B := by dsimp [B]; ring
  have hmul2 : η ^ 2 * (1 - p * P₁) * P₃ = η ^ 2 * B := by dsimp [B]; ring
  rw [h1δ_eq, h1q_eq, hmul1, hmul2]
  field_simp; ring

/-- Universal strict inequality $\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta_{NB}^{NP}]$ across
all $(p, P_1, P_2, P_3) \in (0, 1)^4$ (with no non-resonance assumption required). -/
theorem aoiMean_nbp_lt_nbnp {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFNBP p P₁ P₂ P₃) < aoiMean (aoiPMFNBNP p P₁ P₂ P₃) := by
  rw [← sub_pos, aoiMean_nbnp_sub_nbp hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  have hη : 0 < eta p P₁ P₂ := eta_pos hp₀ hP₁₁ hP₂₀
  have h1p : 0 < 1 - p * P₁ := one_sub_p_mul_pos hp₀ hp₁ hP₁₁
  have h1δ : 0 < 1 - delta p P₁ P₂ := one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀
  have h1q : 0 < 1 - (1 - p * P₁) * (1 - P₃) :=
    one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁
  positivity

/-- Canonical Bochner-integral formulation of $\mathbb{E}[\Delta_{NB}^P] <
\mathbb{E}[\Delta_{NB}^{NP}]$ across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem integral_aoiDistributionNBP_lt_NBNP {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) <
      ∫ n : ℕ, (n : ℝ)
        ∂(aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure := by
  rw [integral_aoiDistributionNBP_eq_poleFree, integral_aoiDistributionNBNP_eq_poleFree,
    ← aoiMean_aoiPMFNBP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    ← aoiMean_aoiPMFNBNP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  exact aoiMean_nbp_lt_nbnp hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- Exact rational identity for the average-AoI improvement
$\mathbb{E}[\Delta] - \mathbb{E}[\Delta_{NB}^{NP}]$ of the bufferless non-preemptive relay system
over the non-relay baseline across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiMean_nonRelay_sub_nbnp {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFNonRelay p P₁) - aoiMean (aoiPMFNBNP p P₁ P₂ P₃) =
      eta p P₁ P₂ * ((1 - p * P₁) * P₃) *
        ((1 - (1 - p * P₁) * (1 - P₃)) ^ 2 + eta p P₁ P₂ * ((1 - p * P₁) * P₃)) /
        ((p * P₁) * (1 - delta p P₁ P₂) * (1 - (1 - p * P₁) * (1 - P₃)) ^ 2 *
          (1 - (1 - p * P₁) * (1 - P₃) + eta p P₁ P₂)) := by
  rw [aoiMean_aoiPMFNonRelay hp₀ hp₁.le hP₁₀ hP₁₁.le,
    aoiMean_aoiPMFNBNP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  set A : ℝ := p * P₁
  set B : ℝ := (1 - p * P₁) * P₃
  set η : ℝ := eta p P₁ P₂
  have h1δ_eq : 1 - delta p P₁ P₂ = A + η := one_sub_delta p P₁ P₂
  have h1q_eq : 1 - (1 - p * P₁) * (1 - P₃) = A + B := by dsimp [A, B]; ring
  have hA : A ≠ 0 := (mul_pos hp₀ hP₁₀).ne'
  have hAη : A + η ≠ 0 := (add_pos (mul_pos hp₀ hP₁₀) (eta_pos hp₀ hP₁₁ hP₂₀)).ne'
  have hAB : A + B ≠ 0 :=
    (add_pos (mul_pos hp₀ hP₁₀) (mul_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) hP₃₀)).ne'
  have hABη : A + B + η ≠ 0 :=
    (add_pos (add_pos (mul_pos hp₀ hP₁₀) (mul_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) hP₃₀))
      (eta_pos hp₀ hP₁₁ hP₂₀)).ne'
  have hmul : η * (1 - p * P₁) * P₃ = η * B := by dsimp [B]; ring
  rw [h1δ_eq, h1q_eq, hmul]
  change 1 / A - (1 / (A + η) + η * B / ((A + η) * (A + B) ^ 2) + η / ((A + B + η) * (A + B))) =
    η * B * ((A + B) ^ 2 + η * B) / (A * (A + η) * (A + B) ^ 2 * (A + B + η))
  field_simp; ring

/-- Universal strict inequality $\mathbb{E}[\Delta_{NB}^{NP}] < \mathbb{E}[\Delta]$ across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$: adding a bufferless non-preemptive relay strictly lowers
average AoI compared to the direct-link non-relay system. -/
theorem aoiMean_nbnp_lt_nonRelay {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFNBNP p P₁ P₂ P₃) < aoiMean (aoiPMFNonRelay p P₁) := by
  rw [← sub_pos, aoiMean_nonRelay_sub_nbnp hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁]
  have hη : 0 < eta p P₁ P₂ := eta_pos hp₀ hP₁₁ hP₂₀
  have hB : 0 < (1 - p * P₁) * P₃ := mul_pos (one_sub_p_mul_pos hp₀ hp₁ hP₁₁) hP₃₀
  have h1δ : 0 < 1 - delta p P₁ P₂ := one_sub_delta_pos hp₀ hP₁₀ hP₁₁ hP₂₀
  have h1q : 0 < 1 - (1 - p * P₁) * (1 - P₃) :=
    one_sub_one_sub_p_mul_one_sub_pos hp₀ hP₁₀ hP₃₀ hP₃₁
  positivity

/-- Canonical Bochner-integral formulation of $\mathbb{E}[\Delta_{NB}^{NP}] < \mathbb{E}[\Delta]$
across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem integral_aoiDistributionNBNP_lt_nonRelay {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) <
      ∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNonRelay hp₀ hp₁.le hP₁₀ hP₁₁.le).toMeasure := by
  rw [integral_aoiDistributionNBNP_eq_poleFree,
    ← aoiMean_aoiPMFNBNP_poleFree hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁,
    integral_aoiDistributionNonRelay_eq, ← aoiMean_aoiPMFNonRelay hp₀ hp₁.le hP₁₀ hP₁₁.le]
  exact aoiMean_nbnp_lt_nonRelay hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁

/-- Universal strict inequality $\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta]$ across all
$(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem aoiMean_nbp_lt_nonRelay {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    aoiMean (aoiPMFNBP p P₁ P₂ P₃) < aoiMean (aoiPMFNonRelay p P₁) :=
  (aoiMean_nbp_lt_nbnp hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).trans
    (aoiMean_nbnp_lt_nonRelay hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-- Canonical Bochner-integral formulation of $\mathbb{E}[\Delta_{NB}^P] < \mathbb{E}[\Delta]$
across all $(p, P_1, P_2, P_3) \in (0, 1)^4$. -/
theorem integral_aoiDistributionNBP_lt_nonRelay {p P₁ P₂ P₃ : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (hP₁₀ : 0 < P₁) (hP₁₁ : P₁ < 1) (hP₂₀ : 0 < P₂) (hP₂₁ : P₂ < 1)
    (hP₃₀ : 0 < P₃) (hP₃₁ : P₃ < 1) :
    (∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNBP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).toMeasure) <
      ∫ n : ℕ, (n : ℝ) ∂(aoiDistributionNonRelay hp₀ hp₁.le hP₁₀ hP₁₁.le).toMeasure :=
  (integral_aoiDistributionNBP_lt_NBNP hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁).trans
    (integral_aoiDistributionNBNP_lt_nonRelay hp₀ hp₁ hP₁₀ hP₁₁ hP₂₀ hP₂₁ hP₃₀ hP₃₁)

/-! ### Exact Rational Benchmark Evaluations at $(2/5, 1/4, 1/3, 1/3)$ (Section VI) -/

/-- At benchmark parameters $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, the average AoI of the
bufferless preemptive relay system equals $\frac{25}{4} = 6.25$. -/
theorem aoiMean_nbp_benchmark :
    aoiMean (aoiPMFNBP (2 / 5) (1 / 4) (1 / 3) (1 / 3)) = 25 / 4 := by
  rw [aoiMean_aoiPMFNBP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), delta_def, eta_def]
  norm_num

/-- At benchmark parameters $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, the second moment of AoI
for the bufferless preemptive relay system equals $\frac{125}{2} = 62.5$. -/
theorem aoiSecondMoment_nbp_benchmark :
    aoiSecondMoment (aoiPMFNBP (2 / 5) (1 / 4) (1 / 3) (1 / 3)) = 125 / 2 := by
  rw [aoiSecondMoment_aoiPMFNBP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), delta_def, eta_def]
  norm_num

/-- At benchmark parameters $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, the AoI variance of the
bufferless preemptive relay system equals $\frac{375}{16} = 23.4375$. -/
theorem aoiVariance_nbp_benchmark :
    aoiVariance (aoiPMFNBP (2 / 5) (1 / 4) (1 / 3) (1 / 3)) = 375 / 16 := by
  rw [aoiVariance_def, aoiSecondMoment_nbp_benchmark, aoiMean_nbp_benchmark]
  norm_num

/-- At benchmark parameters $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, the average AoI of the
bufferless non-preemptive relay system equals $\frac{103}{16} = 6.4375$. -/
theorem aoiMean_nbnp_benchmark :
    aoiMean (aoiPMFNBNP (2 / 5) (1 / 4) (1 / 3) (1 / 3)) = 103 / 16 := by
  rw [aoiMean_aoiPMFNBNP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), delta_def, eta_def]
  norm_num

/-- At benchmark parameters $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, the second moment of AoI
for the bufferless non-preemptive relay system equals $\frac{1057}{16} = 66.0625$. -/
theorem aoiSecondMoment_nbnp_benchmark :
    aoiSecondMoment (aoiPMFNBNP (2 / 5) (1 / 4) (1 / 3) (1 / 3)) = 1057 / 16 := by
  rw [aoiSecondMoment_aoiPMFNBNP_poleFree (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num), sumZeroNBNP_def, delta_def, eta_def]
  norm_num

/-- At benchmark parameters $(p, P_1, P_2, P_3) = (2/5, 1/4, 1/3, 1/3)$, the AoI variance of the
bufferless non-preemptive relay system equals $\frac{6303}{256} \approx 24.621$. -/
theorem aoiVariance_nbnp_benchmark :
    aoiVariance (aoiPMFNBNP (2 / 5) (1 / 4) (1 / 3) (1 / 3)) = 6303 / 256 := by
  rw [aoiVariance_def, aoiSecondMoment_nbnp_benchmark, aoiMean_nbnp_benchmark]
  norm_num

end Papers.arxiv_2107_01833

end

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yue You, Mark van der Laan, Philip Collender, Qu Cheng, Alan Hubbard, Nicholas P Jewell,
Zhiyue Tom Hu, Robin Mejia, Justin Remais, "Estimation of population size based on capture
recapture designs and evaluation of the estimation reliability", arXiv:2105.05373 (v1),
https://arxiv.org/abs/2105.05373. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2105_05373.PlugInNPMLE
public import Papers.arxiv_2105_05373.WaldInference

import Mathlib.Probability.Independence.InfinitePi

/-!
# Empirical EIF Variance Consistency and Infinite-Product Witnesses

This module establishes consistency of the empirical EIF variance estimator, the Algorithm 2
stopping bridge for plug-in initial variance estimators, and the joint intended-domain witnesses on
the Section 5.3.1 i.i.d. product space `(ℕ → ObservedHistory 3, Measure.infinitePi _)` from
Sections 3–4 and Appendix A.6 of `main.tex` (`arXiv:2105.05373v1`):

- Empirical EIF variance estimator `empiricalVariance`
  ($\hat{\sigma}_n^2 = n^{-1} \sum_{i < n} \hat{D}_n(B_i)^2$, Section 3 line 419), consistency
  `empiricalVariance_tendstoInMeasure` and `empiricalStdDev_tendstoInMeasure`, and specialization
  to the log-linear EIF (`empiricalStdDev_eifLogLinear_tendstoInMeasure`).
- Algorithm 2 initial-variance stopping bridge `isLittleOPInvSqrt_of_algo2_stopping`: combining
  `empiricalStdDev_tendstoInMeasure` and `isLittleOPInvSqrt_of_tmle_stopping` directly shows that
  Algorithm 2's threshold yields $P_n D^*_{\Phi_I}(P_n^*) = o_P(n^{-1/2})$ for any cellwise
  consistent initial estimator $P_n^0$.
- Joint intended-domain witnesses (`exists_tmle_asymptotic_witness_three`,
  `exists_waldInterval_coverage_witness_three`) verifying all hypotheses of Appendix A.6
  Theorem 1 and Section 3 Wald confidence interval coverage simultaneously on
  `Measure.infinitePi`.

## Main declarations

- `Papers.arxiv_2105_05373.empiricalVariance`,
  `Papers.arxiv_2105_05373.empiricalVariance_eq_sample_avg`,
  `Papers.arxiv_2105_05373.empiricalVariance_tendstoInMeasure`,
  `Papers.arxiv_2105_05373.empiricalStdDev_tendstoInMeasure`,
  `Papers.arxiv_2105_05373.empiricalStdDev_eifLogLinear_tendstoInMeasure`:
  empirical EIF variance and standard-error consistency (Section 3 line 419).
- `Papers.arxiv_2105_05373.isLittleOPInvSqrt_of_algo2_stopping`:
  Algorithm 2 stopping criterion with empirical initial EIF standard error.
- `Papers.arxiv_2105_05373.exists_tmle_asymptotic_witness_three`,
  `Papers.arxiv_2105_05373.exists_waldInterval_coverage_witness_three`:
  joint intended-domain witnesses for Theorem 1 and Wald CI coverage.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.05373v1`):
- Section 3 (lines 414–420): `empiricalVariance`, `empiricalVariance_tendstoInMeasure`,
  `empiricalStdDev_tendstoInMeasure`, `empiricalStdDev_eifLogLinear_tendstoInMeasure`,
  `exists_waldInterval_coverage_witness_three`.
- Section 4 (lines 476–480, Algorithm 2): `isLittleOPInvSqrt_of_algo2_stopping`.
- Section 5.3.1 & Appendix A.6 (lines 597–622, 1500–1548):
  `exists_tmle_asymptotic_witness_three`.
-/

public section

namespace Papers.arxiv_2105_05373

open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory

section EmpiricalVarianceConsistency

/-- Empirical influence-function variance estimator
$\hat{\sigma}_n^2 = \frac{1}{n} \sum_{i = 0}^{n - 1} \hat{D}_n(B_i)^2$ (Section 3 line 419),
expressed as the empirical expectation $P_n[\hat{D}_n^2]$. -/
noncomputable def empiricalVariance {K : ℕ} {Ω : Type*}
    (B : ℕ → Ω → ObservedHistory K) (Dhat : ℕ → Ω → ObservedHistory K → ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  observedExpectation (empiricalCellDist B n ω) (fun b ↦ Dhat n ω b ^ 2)

/-- Definitional unfolding of `empiricalVariance`. -/
lemma empiricalVariance_def {K : ℕ} {Ω : Type*}
    (B : ℕ → Ω → ObservedHistory K) (Dhat : ℕ → Ω → ObservedHistory K → ℝ)
    (n : ℕ) (ω : Ω) :
    empiricalVariance B Dhat n ω =
      observedExpectation (empiricalCellDist B n ω) (fun b ↦ Dhat n ω b ^ 2) := by rfl

/-- Exact sample-average formula $\hat{\sigma}_n^2 = \frac{1}{n} \sum_{i < n} \hat{D}_n(B_i)^2$
matching Section 3 line 419. -/
theorem empiricalVariance_eq_sample_avg {K : ℕ} {Ω : Type*}
    (B : ℕ → Ω → ObservedHistory K) (Dhat : ℕ → Ω → ObservedHistory K → ℝ)
    (n : ℕ) (ω : Ω) :
    empiricalVariance B Dhat n ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Dhat n ω (B i ω) ^ 2 := by
  rw [empiricalVariance_def, observedExpectation_empiricalCellDist]

/-- Nonnegativity of `empiricalVariance` for all $n, \omega$. -/
theorem empiricalVariance_nonneg {K : ℕ} {Ω : Type*}
    (B : ℕ → Ω → ObservedHistory K) (Dhat : ℕ → Ω → ObservedHistory K → ℝ)
    (n : ℕ) (ω : Ω) : 0 ≤ empiricalVariance B Dhat n ω := by
  rw [empiricalVariance_eq_sample_avg]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- **Consistency of the empirical EIF variance estimator $\hat{\sigma}_n^2$** (Section 3
line 419): for an i.i.d. capture–recapture sample $B_i \sim P_0$ and any consistent EIF
estimator $\hat{D}_n(b) \xrightarrow{P} D_0(b)$ on `ObservedHistory K`,
$$\hat{\sigma}_n^2 = \frac{1}{n} \sum_{i < n} \hat{D}_n(B_i)^2 \xrightarrow{P}
\sigma_0^2 = E_{P_0}[D_0^2].$$ -/
theorem empiricalVariance_tendstoInMeasure {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b)
    (D₀ : ObservedHistory K → ℝ)
    (Dhat : ℕ → Ω → ObservedHistory K → ℝ)
    (hD_cons : ∀ b : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ Dhat n ω b) atTop (fun _ ↦ D₀ b)) :
    TendstoInMeasure μ (empiricalVariance B Dhat) atTop
      (fun _ ↦ observedExpectation P₀ (fun b ↦ D₀ b ^ 2)) := by
  have hcell_cons : ∀ b : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ empiricalCellDist B n ω b - P₀ b) atTop 0 := fun b ↦
    (isLittleOPInvFourthRoot_empiricalCellDist_sub hB_meas hB_indep hB_law b).tendstoInMeasure_zero
  have hterm_cons : ∀ b ∈ (Finset.univ : Finset (ObservedHistory K)),
      TendstoInMeasure μ (fun n ω ↦
        Dhat n ω b ^ 2 * empiricalCellDist B n ω b - D₀ b ^ 2 * P₀ b) atTop 0 := by
    intro b _
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
    let M : ℝ := 1 + |D₀ b|
    let r : ℝ := min 1 (ε / (3 * (M ^ 2 + (2 * M + 1))))
    have hr_pos : 0 < r := by positivity
    have hDr : Tendsto (fun n : ℕ ↦ μ {ω | r ≤ |Dhat n ω b - D₀ b|}) atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using tendstoInMeasure_iff_norm.mp (hD_cons b) r hr_pos
    have hcr : Tendsto (fun n : ℕ ↦ μ {ω | r ≤ |empiricalCellDist B n ω b - P₀ b|})
        atTop (𝓝 0) := by
      have h := tendstoInMeasure_iff_norm.mp (hcell_cons b) r hr_pos
      simpa only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] using h
    have hsum : Tendsto (fun n : ℕ ↦
        μ {ω | r ≤ |Dhat n ω b - D₀ b|} + μ {ω | r ≤ |empiricalCellDist B n ω b - P₀ b|})
        atTop (𝓝 (0 + 0)) := hDr.add hcr
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
    calc
      μ {ω | ε ≤ |Dhat n ω b ^ 2 * empiricalCellDist B n ω b - D₀ b ^ 2 * P₀ b|}
        ≤ μ ({ω | r ≤ |Dhat n ω b - D₀ b|} ∪ {ω | r ≤ |empiricalCellDist B n ω b - P₀ b|}) := by
          refine measure_mono fun ω hω ↦ ?_
          by_contra h
          rw [Set.mem_union, not_or] at h
          have hd : |Dhat n ω b - D₀ b| < r := lt_of_not_ge h.1
          have hc : |empiricalCellDist B n ω b - P₀ b| < r := lt_of_not_ge h.2
          have hr_le1 : r ≤ 1 := min_le_left _ _
          have hr_leε : r ≤ ε / (3 * (M ^ 2 + (2 * M + 1))) := min_le_right _ _
          have hPn := isObservedDist_empiricalCellDist B hn ω
          have hPnb_le : |empiricalCellDist B n ω b| ≤ 1 := by
            rw [abs_of_nonneg (hPn.1 b)]
            have hle := Finset.single_le_sum (f := fun c ↦ empiricalCellDist B n ω c)
              (fun c _ ↦ hPn.1 c) (Finset.mem_univ b)
            linarith [hPn.2]
          have hDsum : |Dhat n ω b + D₀ b| ≤ 2 * M := by
            have h1 : |Dhat n ω b| ≤ |Dhat n ω b - D₀ b| + |D₀ b| := by
              have hs : Dhat n ω b = (Dhat n ω b - D₀ b) + D₀ b := by ring
              have hle := abs_add_le (Dhat n ω b - D₀ b) (D₀ b)
              rwa [← hs] at hle
            have h2 := abs_add_le (Dhat n ω b) (D₀ b)
            have hd1 : |Dhat n ω b - D₀ b| ≤ 1 := hd.le.trans hr_le1
            change |Dhat n ω b + D₀ b| ≤ 2 * (1 + |D₀ b|)
            linarith
          have hsplit :
              Dhat n ω b ^ 2 * empiricalCellDist B n ω b - D₀ b ^ 2 * P₀ b =
                (Dhat n ω b - D₀ b) * (Dhat n ω b + D₀ b) * empiricalCellDist B n ω b +
                D₀ b ^ 2 * (empiricalCellDist B n ω b - P₀ b) := by ring
          have htri := abs_add_le
            ((Dhat n ω b - D₀ b) * (Dhat n ω b + D₀ b) * empiricalCellDist B n ω b)
            (D₀ b ^ 2 * (empiricalCellDist B n ω b - P₀ b))
          rw [abs_mul, abs_mul] at htri
          rw [abs_mul, abs_of_nonneg (sq_nonneg (D₀ b))] at htri
          have h1 : |Dhat n ω b - D₀ b| * |Dhat n ω b + D₀ b| * |empiricalCellDist B n ω b| ≤
              r * (2 * M) * 1 := by
            have ha := mul_le_mul hd.le hDsum (abs_nonneg _) hr_pos.le
            exact mul_le_mul ha hPnb_le (abs_nonneg _) (by positivity)
          have h2 : D₀ b ^ 2 * |empiricalCellDist B n ω b - P₀ b| ≤ M ^ 2 * r := by
            have hD0_M : D₀ b ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs (D₀ b)]
              have hdm : |D₀ b| ≤ M := by simp only [M]; linarith
              exact pow_le_pow_left₀ (abs_nonneg _) hdm 2
            exact mul_le_mul hD0_M hc.le (abs_nonneg _) (by positivity)
          have hr_mul : (M ^ 2 + (2 * M + 1)) * r ≤ ε / 3 := by
            have hm := mul_le_mul_of_nonneg_left hr_leε (by positivity : 0 ≤ M ^ 2 + (2 * M + 1))
            have hne : M ^ 2 + (2 * M + 1) ≠ 0 := by positivity
            have heq : (M ^ 2 + (2 * M + 1)) * (ε / (3 * (M ^ 2 + (2 * M + 1)))) = ε / 3 := by
              rw [← mul_div_assoc, mul_comm (M ^ 2 + (2 * M + 1)) ε, mul_div_mul_right _ _ hne]
            linarith
          have hmem : ε ≤ |Dhat n ω b ^ 2 * empiricalCellDist B n ω b - D₀ b ^ 2 * P₀ b| := hω
          rw [hsplit] at hmem
          nlinarith
      _ ≤ μ {ω | r ≤ |Dhat n ω b - D₀ b|} + μ {ω | r ≤ |empiricalCellDist B n ω b - P₀ b|} :=
          measure_union_le _ _
  have hsum := tendstoInMeasure_zero_sum Finset.univ hterm_cons
  have heq :
      (fun n ω ↦ ∑ b : ObservedHistory K,
          (Dhat n ω b ^ 2 * empiricalCellDist B n ω b - D₀ b ^ 2 * P₀ b)) =
        fun n ω ↦ empiricalVariance B Dhat n ω - observedExpectation P₀ (fun b ↦ D₀ b ^ 2) := by
    ext n ω
    rw [empiricalVariance_def, observedExpectation_def, observedExpectation_def,
      ← Finset.sum_sub_distrib]
  rw [heq, tendstoInMeasure_iff_norm] at hsum
  rw [tendstoInMeasure_iff_norm]
  simpa only [Pi.zero_apply, sub_zero] using hsum

/-- **Consistency of the empirical EIF standard-error estimator $\hat{\sigma}_n$**: if
$\hat{D}_n(b) \xrightarrow{P} D_0(b)$ for every observable cell $b$, then
$$\hat{\sigma}_n = \sqrt{\frac{1}{n} \sum_{i < n} \hat{D}_n(B_i)^2} \xrightarrow{P}
\sigma_0 = \sqrt{E_{P_0}[D_0^2]}.$$ -/
theorem empiricalStdDev_tendstoInMeasure {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b)
    (D₀ : ObservedHistory K → ℝ)
    (Dhat : ℕ → Ω → ObservedHistory K → ℝ)
    (hD_cons : ∀ b : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ Dhat n ω b) atTop (fun _ ↦ D₀ b)) :
    TendstoInMeasure μ (fun n ω ↦ Real.sqrt (empiricalVariance B Dhat n ω)) atTop
      (fun _ ↦ Real.sqrt (observedExpectation P₀ (fun b ↦ D₀ b ^ 2))) := by
  have hvar := empiricalVariance_tendstoInMeasure hB_meas hB_indep hB_law D₀ Dhat hD_cons
  set σ₀sq := observedExpectation P₀ (fun b ↦ D₀ b ^ 2)
  have hσ₀sq_nn : 0 ≤ σ₀sq := by
    simp only [σ₀sq, observedExpectation_def]
    refine Finset.sum_nonneg fun b _ ↦ mul_nonneg (sq_nonneg _) ?_
    rw [← hB_law 0 b]; exact ENNReal.toReal_nonneg
  rw [tendstoInMeasure_iff_norm] at hvar ⊢
  intro ε hε
  have hvarε := hvar (ε ^ 2) (sq_pos_of_pos hε)
  simp only [Real.norm_eq_abs] at hvarε ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hvarε
    (Eventually.of_forall fun _ ↦ bot_le)
    (Eventually.of_forall fun n ↦ measure_mono fun ω hω ↦ ?_)
  have ha := empiricalVariance_nonneg B Dhat n ω
  have hsq_le : |Real.sqrt (empiricalVariance B Dhat n ω) - Real.sqrt σ₀sq| ^ 2 ≤
      |empiricalVariance B Dhat n ω - σ₀sq| := by
    rw [sq_abs]
    have hid : empiricalVariance B Dhat n ω - σ₀sq =
        (Real.sqrt (empiricalVariance B Dhat n ω) - Real.sqrt σ₀sq) *
          (Real.sqrt (empiricalVariance B Dhat n ω) + Real.sqrt σ₀sq) := by
      nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hσ₀sq_nn]
    by_cases hle : Real.sqrt σ₀sq ≤ Real.sqrt (empiricalVariance B Dhat n ω)
    · have hdiff_nn : 0 ≤ Real.sqrt (empiricalVariance B Dhat n ω) - Real.sqrt σ₀sq := by linarith
      have hsum_ge : Real.sqrt (empiricalVariance B Dhat n ω) - Real.sqrt σ₀sq ≤
          Real.sqrt (empiricalVariance B Dhat n ω) + Real.sqrt σ₀sq := by
        linarith [Real.sqrt_nonneg σ₀sq]
      have h1 : (Real.sqrt (empiricalVariance B Dhat n ω) - Real.sqrt σ₀sq) ^ 2 ≤
          empiricalVariance B Dhat n ω - σ₀sq := by
        rw [sq, hid]
        exact mul_le_mul_of_nonneg_left hsum_ge hdiff_nn
      exact h1.trans (le_abs_self _)
    · have hdiff_nn : 0 ≤ Real.sqrt σ₀sq - Real.sqrt (empiricalVariance B Dhat n ω) := by linarith
      have hsum_ge : Real.sqrt σ₀sq - Real.sqrt (empiricalVariance B Dhat n ω) ≤
          Real.sqrt (empiricalVariance B Dhat n ω) + Real.sqrt σ₀sq := by
        linarith [Real.sqrt_nonneg (empiricalVariance B Dhat n ω)]
      have h1 : (Real.sqrt (empiricalVariance B Dhat n ω) - Real.sqrt σ₀sq) ^ 2 ≤
          σ₀sq - empiricalVariance B Dhat n ω := by
        have hs : (Real.sqrt (empiricalVariance B Dhat n ω) - Real.sqrt σ₀sq) ^ 2 =
            (Real.sqrt σ₀sq - Real.sqrt (empiricalVariance B Dhat n ω)) ^ 2 := by ring
        rw [hs, sq]
        calc
          (Real.sqrt σ₀sq - Real.sqrt (empiricalVariance B Dhat n ω)) *
              (Real.sqrt σ₀sq - Real.sqrt (empiricalVariance B Dhat n ω))
            ≤ (Real.sqrt σ₀sq - Real.sqrt (empiricalVariance B Dhat n ω)) *
                (Real.sqrt (empiricalVariance B Dhat n ω) + Real.sqrt σ₀sq) :=
              mul_le_mul_of_nonneg_left hsum_ge hdiff_nn
          _ = σ₀sq - empiricalVariance B Dhat n ω := by
              nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hσ₀sq_nn]
      rw [← abs_neg, neg_sub]
      exact h1.trans (le_abs_self _)
  have hmem : ε ≤ |Real.sqrt (empiricalVariance B Dhat n ω) - Real.sqrt σ₀sq| := hω
  exact (pow_le_pow_left₀ hε.le hmem 2).trans hsq_le

/-- Consistency of the plug-in empirical log-linear EIF standard-error estimator
$\hat{\sigma}_n = \sqrt{\frac{1}{n} \sum_{i < n} D^*_{\Phi_I}(P_n)(B_i)^2}$ whenever $P_0 > 0$
everywhere on `ObservedHistory K`. -/
theorem empiricalStdDev_eifLogLinear_tendstoInMeasure {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hP₀_pos : ∀ b : ObservedHistory K, 0 < P₀ b)
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b) :
    TendstoInMeasure μ
      (fun n ω ↦ Real.sqrt
        (empiricalVariance B (fun m ω' ↦ eifLogLinear (empiricalCellDist B m ω')) n ω))
      atTop (fun _ ↦ Real.sqrt (observedExpectation P₀ (fun b ↦ eifLogLinear P₀ b ^ 2))) := by
  refine empiricalStdDev_tendstoInMeasure hB_meas hB_indep hB_law (eifLogLinear P₀)
    (fun m ω' ↦ eifLogLinear (empiricalCellDist B m ω')) (fun b ↦ ?_)
  have hcell : ∀ c : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ empiricalCellDist B n ω c - P₀ c) atTop 0 := fun c ↦
    (isLittleOPInvFourthRoot_empiricalCellDist_sub hB_meas hB_indep hB_law c).tendstoInMeasure_zero
  have hsub := tendstoInMeasure_eifLogLinear_sub hP₀_pos (empiricalCellDist B) hcell b
  rw [tendstoInMeasure_iff_norm] at hsub ⊢
  simpa only [Pi.zero_apply, sub_zero] using hsub

/-- **Algorithm 2 stopping criterion with empirical initial EIF standard error** (Section 4
lines 476–480): for any cellwise consistent initial estimator $P_n^0 \xrightarrow{P} P_0 > 0$,
stopping Algorithm 2 once $|P_n D^*_{\Phi_I}(P_n^*)| \le
\sqrt{\mathrm{empiricalVariance}\,B\,(D^*_{\Phi_I} \circ P_n^0)\,n\,\omega} /
(\max(\log n, C)\sqrt{n})$ yields $P_n D^*_{\Phi_I}(P_n^*) = o_P(n^{-1/2})$. -/
theorem isLittleOPInvSqrt_of_algo2_stopping {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : ℕ → Ω → ObservedHistory K} {P₀ : ObservedHistory K → ℝ}
    (hP₀_pos : ∀ b : ObservedHistory K, 0 < P₀ b)
    (hB_meas : ∀ i, Measurable (B i))
    (hB_indep : iIndepFun B μ)
    (hB_law : ∀ i (b : ObservedHistory K), (μ {ω | B i ω = b}).toReal = P₀ b)
    (Pinit Pstar : ℕ → Ω → ObservedHistory K → ℝ)
    (hPinit_cons : ∀ b : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ Pinit n ω b) atTop (fun _ ↦ P₀ b))
    {C : ℝ} (hC : 0 < C)
    (hstop : ∀ᶠ (n : ℕ) in atTop, ∀ ω,
      |observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω))| ≤
        Real.sqrt (empiricalVariance B (fun m ω' ↦ eifLogLinear (Pinit m ω')) n ω) /
          (max (Real.log (n : ℝ)) C * Real.sqrt (n : ℝ))) :
    IsLittleOPInvSqrt μ
      (fun n ω ↦ observedExpectation (empiricalCellDist B n ω) (eifLogLinear (Pstar n ω))) := by
  have hPinit_zero : ∀ c : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ Pinit n ω c - P₀ c) atTop 0 := fun c ↦ by
    have hc := tendstoInMeasure_iff_norm.mp (hPinit_cons c)
    rw [tendstoInMeasure_iff_norm]
    simpa only [Pi.zero_apply, sub_zero] using hc
  have hD_cons : ∀ b : ObservedHistory K,
      TendstoInMeasure μ (fun n ω ↦ eifLogLinear (Pinit n ω) b) atTop
        (fun _ ↦ eifLogLinear P₀ b) := fun b ↦ by
    have hsub := tendstoInMeasure_eifLogLinear_sub hP₀_pos Pinit hPinit_zero b
    rw [tendstoInMeasure_iff_norm] at hsub ⊢
    simpa only [Pi.zero_apply, sub_zero] using hsub
  exact isLittleOPInvSqrt_of_tmle_stopping hC
    (empiricalStdDev_tendstoInMeasure hB_meas hB_indep hB_law (eifLogLinear P₀)
      (fun m ω' ↦ eifLogLinear (Pinit m ω')) hD_cons)
    hstop

/-- **Joint intended-domain non-vacuity witness for Appendix A.6 Theorem 1** on the genuine
infinite i.i.d. product probability space `(ℕ → ObservedHistory 3, Measure.infinitePi _)` with
marginal `P₀ = observedDist logLinearSimFullDist` (Section 5.3.1): all hypotheses of
`tmle_asymptotically_linear` and `tmle_asymptotically_normal` hold simultaneously on this
non-degenerate infinite-sample space. -/
theorem exists_tmle_asymptotic_witness_three :
    ∃ (μ : Measure (ℕ → ObservedHistory 3)),
      IsProbabilityMeasure μ ∧
      let P₀ := observedDist logLinearSimFullDist
      IsObservedDist P₀ ∧
      (∀ b : ObservedHistory 3, 0 < P₀ b) ∧
      IsLittleOPInvSqrt μ (fun n ω ↦
        (psiLogLinear (empiricalCellDist (fun i (ω : ℕ → ObservedHistory 3) ↦ ω i) n ω) -
          psiLogLinear P₀) -
        (observedExpectation (empiricalCellDist (fun i (ω : ℕ → ObservedHistory 3) ↦ ω i) n ω)
          (eifLogLinear P₀) -
          observedExpectation P₀ (eifLogLinear P₀))) := by
  have hw := exists_logLinearModel_witness_three
  have hP₀ : IsObservedDist (observedDist logLinearSimFullDist) :=
    isObservedDist_observedDist hw.1.1
  have hP₀_pos : ∀ b : ObservedHistory 3, 0 < observedDist logLinearSimFullDist b := fun b ↦
    div_pos (hw.1.2.1 b.1) (fullTarget_pos hw.1.1)
  let ν : Measure (ObservedHistory 3) := (hP₀.toPMF).toMeasure
  have hν_prob : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  let μ : Measure (ℕ → ObservedHistory 3) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let B : ℕ → (ℕ → ObservedHistory 3) → ObservedHistory 3 := fun i ω ↦ ω i
  have hB_meas : ∀ i, Measurable (B i) := fun i ↦ measurable_pi_apply i
  have hB_indep : iIndepFun B μ := ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hB_law : ∀ i (b : ObservedHistory 3),
      (μ {ω | B i ω = b}).toReal = observedDist logLinearSimFullDist b := by
    intro i b
    have hmap : μ.map (B i) = ν := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) i
    have hms : MeasurableSet ({b} : Set (ObservedHistory 3)) := MeasurableSet.singleton b
    have hpre : μ {ω | B i ω = b} = ν {b} := by
      rw [← hmap, Measure.map_apply (hB_meas i) hms]
      rfl
    rw [hpre]
    simp only [ν, PMF.toMeasure_apply_singleton _ b hms]
    exact hP₀.toReal_toPMF_apply b
  exact ⟨μ, hμ_prob, hP₀, hP₀_pos,
    npmleLogLinear_asymptotically_linear (by omega) hP₀ hP₀_pos hB_meas hB_indep hB_law⟩

/-- **Joint intended-domain witness for asymptotic Wald CI coverage** (Section 3 lines 414–420):
on the Section 5.3.1 i.i.d. product space `(ℕ → ObservedHistory 3, Measure.infinitePi _)`, the
empirical plug-in estimator $\hat{\psi}_n = \Psi_I(P_n)$ with sample EIF standard error
$\hat{\sigma}_n = \sqrt{n^{-1} \sum_{i < n} D^*_{\Phi_I}(P_n)(B_i)^2}$ has nondegenerate
asymptotic variance $\sigma_0^2 > 0$ and achieves exact $(1 - \alpha)$ asymptotic coverage for
every $\alpha \in (0, 1)$. -/
theorem exists_waldInterval_coverage_witness_three :
    ∃ (μ : Measure (ℕ → ObservedHistory 3)),
      IsProbabilityMeasure μ ∧
      let P₀ := observedDist logLinearSimFullDist
      let B : ℕ → (ℕ → ObservedHistory 3) → ObservedHistory 3 := fun i ω ↦ ω i
      let psiHat : ℕ → (ℕ → ObservedHistory 3) → ℝ := fun n ω ↦
        psiLogLinear (empiricalCellDist B n ω)
      let sigmaHat : ℕ → (ℕ → ObservedHistory 3) → ℝ := fun n ω ↦
        Real.sqrt (empiricalVariance B (fun m ω' ↦ eifLogLinear (empiricalCellDist B m ω')) n ω)
      0 < observedExpectation P₀ (fun b ↦ eifLogLinear P₀ b ^ 2) ∧
      ∀ {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
        Tendsto (fun n : ℕ ↦ μ.real
            {ω | fullTarget logLinearSimFullDist ∈ waldInterval (psiHat n ω) (sigmaHat n ω) n
              ((gaussianReal 0 1).quantile (1 - α / 2))})
          atTop (𝓝 (1 - α)) := by
  have hw := exists_logLinearModel_witness_three
  have hP₀ : IsObservedDist (observedDist logLinearSimFullDist) :=
    isObservedDist_observedDist hw.1.1
  have hP₀_pos : ∀ b : ObservedHistory 3, 0 < observedDist logLinearSimFullDist b := fun b ↦
    div_pos (hw.1.2.1 b.1) (fullTarget_pos hw.1.1)
  let ν : Measure (ObservedHistory 3) := (hP₀.toPMF).toMeasure
  have hν_prob : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  let μ : Measure (ℕ → ObservedHistory 3) := Measure.infinitePi (fun _ : ℕ ↦ ν)
  have hμ_prob : IsProbabilityMeasure μ := inferInstance
  let B : ℕ → (ℕ → ObservedHistory 3) → ObservedHistory 3 := fun i ω ↦ ω i
  have hB_meas : ∀ i, Measurable (B i) := fun i ↦ measurable_pi_apply i
  have hB_indep : iIndepFun B μ := ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
  have hB_ident : ∀ i, IdentDistrib (B i) (B 0) μ μ := fun i ↦ by
    refine ⟨(hB_meas i).aemeasurable, (hB_meas 0).aemeasurable, ?_⟩
    rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  have hB_law : ∀ i (b : ObservedHistory 3),
      (μ {ω | B i ω = b}).toReal = observedDist logLinearSimFullDist b := by
    intro i b
    have hmap : μ.map (B i) = ν := Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν) i
    have hms : MeasurableSet ({b} : Set (ObservedHistory 3)) := MeasurableSet.singleton b
    have hpre : μ {ω | B i ω = b} = ν {b} := by
      rw [← hmap, Measure.map_apply (hB_meas i) hms]
      rfl
    rw [hpre]
    simp only [ν, PMF.toMeasure_apply_singleton _ b hms]
    exact hP₀.toReal_toPMF_apply b
  let b1 : ObservedHistory 3 := ⟨![false, false, true], by
    intro h; have := congrFun h 2; simp at this⟩
  let b2 : ObservedHistory 3 := ⟨![false, true, true], by
    intro h; have := congrFun h 1; simp at this⟩
  have heif_diff : eifLogLinear (observedDist logLinearSimFullDist) b1 ≠
      eifLogLinear (observedDist logLinearSimFullDist) b2 := by
    rw [eifLogLinear_def, eifLogLinear_def]
    intro heq
    have hpsi0 : 0 < psiLogLinear (observedDist logLinearSimFullDist) := psiLogLinear_pos _
    have hpsi1 : psiLogLinear (observedDist logLinearSimFullDist) < 1 := psiLogLinear_lt_one _
    have hfac_ne :
        (-1 : ℝ) ^ 3 * psiLogLinear (observedDist logLinearSimFullDist) *
          (1 - psiLogLinear (observedDist logLinearSimFullDist)) ≠ 0 := by
      have : (-1 : ℝ) ^ 3 = -1 := by norm_num
      nlinarith
    have hrat := mul_left_cancel₀ hfac_ne heq
    have hadd := add_right_cancel hrat
    have hs1 : interactionSign 3 b1.1 = 1 := by
      simp only [b1, interactionSign_def, captureCount_def]
      have hc : (Finset.univ.filter fun k : Fin 3 ↦
          (![false, false, true] : CaptureHistory 3) k = true).card = 1 := by decide
      rw [hc]; norm_num
    have hs2 : interactionSign 3 b2.1 = -1 := by
      simp only [b2, interactionSign_def, captureCount_def]
      have hc : (Finset.univ.filter fun k : Fin 3 ↦
          (![false, true, true] : CaptureHistory 3) k = true).card = 2 := by decide
      rw [hc]; norm_num
    rw [hs1, hs2] at hadd
    have hp1 : 0 < observedDist logLinearSimFullDist b1 := hP₀_pos b1
    have hp2 : 0 < observedDist logLinearSimFullDist b2 := hP₀_pos b2
    have hneg : -1 / observedDist logLinearSimFullDist b2 < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hp2
    have hpos : 0 < 1 / observedDist logLinearSimFullDist b1 := div_pos one_pos hp1
    linarith
  have hv_pos : 0 < observedExpectation (observedDist logLinearSimFullDist)
      (fun b ↦ eifLogLinear (observedDist logLinearSimFullDist) b ^ 2) := by
    by_contra hle
    push Not at hle
    rw [observedExpectation_def] at hle
    have hnonneg : ∀ b ∈ (Finset.univ : Finset (ObservedHistory 3)),
        0 ≤ eifLogLinear (observedDist logLinearSimFullDist) b ^ 2 *
          observedDist logLinearSimFullDist b := fun b _ ↦
      mul_nonneg (sq_nonneg _) (hP₀_pos b).le
    have hsum_nn :
        0 ≤ ∑ b : ObservedHistory 3, eifLogLinear (observedDist logLinearSimFullDist) b ^ 2 *
          observedDist logLinearSimFullDist b := Finset.sum_nonneg hnonneg
    have hsum_zero :
        ∑ b : ObservedHistory 3, eifLogLinear (observedDist logLinearSimFullDist) b ^ 2 *
          observedDist logLinearSimFullDist b = 0 := le_antisymm hle hsum_nn
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
    have h1 : eifLogLinear (observedDist logLinearSimFullDist) b1 ^ 2 *
        observedDist logLinearSimFullDist b1 = 0 := hzero b1 (Finset.mem_univ b1)
    have h2 : eifLogLinear (observedDist logLinearSimFullDist) b2 ^ 2 *
        observedDist logLinearSimFullDist b2 = 0 := hzero b2 (Finset.mem_univ b2)
    have hb1 : eifLogLinear (observedDist logLinearSimFullDist) b1 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_right (hP₀_pos b1).ne')
    have hb2 : eifLogLinear (observedDist logLinearSimFullDist) b2 = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_right (hP₀_pos b2).ne')
    exact heif_diff (hb1.trans hb2.symm)
  let psiHat : ℕ → (ℕ → ObservedHistory 3) → ℝ := fun n ω ↦
    psiLogLinear (empiricalCellDist B n ω)
  let sigmaHat : ℕ → (ℕ → ObservedHistory 3) → ℝ := fun n ω ↦
    Real.sqrt (empiricalVariance B (fun m ω' ↦ eifLogLinear (empiricalCellDist B m ω')) n ω)
  have hcell_meas : ∀ n (b : ObservedHistory 3),
      Measurable (fun ω ↦ empiricalCellDist B n ω b) := fun n b ↦ by
    simp_rw [empiricalCellDist_def]
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    have heq : (fun ω ↦ if B i ω = b then (1 : ℝ) else 0) =
        Set.indicator {ω | B i ω = b} (fun _ ↦ (1 : ℝ)) := by
      ext ω; simp [Set.indicator]
    rw [heq]
    exact measurable_const.indicator ((hB_meas i) (MeasurableSet.singleton b))
  have hpsi_meas : ∀ n, AEMeasurable (psiHat n) μ := fun n ↦ by
    have hmeas : Measurable (psiHat n) := by
      simp_rw [psiHat, psiLogLinear_def, logLinearExponent_def]
      refine measurable_const.div (measurable_const.add (Real.measurable_exp.comp
        (measurable_const.mul (Finset.measurable_sum _ fun b _ ↦
          measurable_const.mul (Real.measurable_log.comp (hcell_meas n b))))))
    exact hmeas.aemeasurable
  have hσ_meas : ∀ n, AEMeasurable (sigmaHat n) μ := fun n ↦ by
    have hmeas : Measurable (sigmaHat n) := by
      simp_rw [sigmaHat, empiricalVariance_def, observedExpectation_def, eifLogLinear_def,
        psiLogLinear_def, logLinearExponent_def]
      refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun b _ ↦ ?_)
      have hpsi_m : Measurable (fun ω ↦
          1 / (1 + Real.exp ((-1 : ℝ) ^ (3 + 1) *
            ∑ c : ObservedHistory 3,
              interactionSign 3 c.1 * Real.log (empiricalCellDist B n ω c)))) :=
        measurable_const.div (measurable_const.add (Real.measurable_exp.comp
          (measurable_const.mul (Finset.measurable_sum _ fun c _ ↦
            measurable_const.mul (Real.measurable_log.comp (hcell_meas n c))))))
      have heif_m : Measurable (fun ω ↦
          (-1 : ℝ) ^ 3 * (1 / (1 + Real.exp ((-1 : ℝ) ^ (3 + 1) *
            ∑ c : ObservedHistory 3,
              interactionSign 3 c.1 * Real.log (empiricalCellDist B n ω c)))) *
            (1 - 1 / (1 + Real.exp ((-1 : ℝ) ^ (3 + 1) *
              ∑ c : ObservedHistory 3,
                interactionSign 3 c.1 * Real.log (empiricalCellDist B n ω c)))) *
            (interactionSign 3 b.1 / empiricalCellDist B n ω b +
              interactionSign 3 (zeroHistory 3))) :=
        ((measurable_const.mul hpsi_m).mul (measurable_const.sub hpsi_m)).mul
          ((measurable_const.div (hcell_meas n b)).add measurable_const)
      exact (heif_m.pow_const 2).mul (hcell_meas n b)
    exact hmeas.aemeasurable
  have hD₀_zero := observedExpectation_eifLogLinear (by omega) hP₀ hP₀_pos
  have hal := npmleLogLinear_asymptotically_linear (by omega) hP₀ hP₀_pos hB_meas hB_indep hB_law
  rw [hD₀_zero] at hal
  simp only [sub_zero] at hal
  have hnorm : TendstoInDistribution
      (fun (n : ℕ) ω ↦ Real.sqrt (n : ℝ) * (psiHat n ω - fullTarget logLinearSimFullDist))
      atTop (fun x : ℝ ↦ x) (fun _ ↦ μ)
      (gaussianReal 0 (observedExpectation (observedDist logLinearSimFullDist)
        (fun b ↦ eifLogLinear (observedDist logLinearSimFullDist) b ^ 2)).toNNReal) := by
    rw [← hw.2.1]
    exact tendstoInDistribution_sqrt_mul_of_asymptotically_linear hB_meas hB_indep hB_ident
      (hB_law 0) (eifLogLinear _) hD₀_zero psiHat hpsi_meas _ hal
  set v : ℝ≥0 := (observedExpectation (observedDist logLinearSimFullDist)
    (fun b ↦ eifLogLinear (observedDist logLinearSimFullDist) b ^ 2)).toNNReal
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hcoef : (v : ℝ) = 0 := by exact_mod_cast hv0
    rw [Real.coe_toNNReal _ hv_pos.le] at hcoef
    linarith
  have hsqrt_v_eq : Real.sqrt (v : ℝ) = Real.sqrt (observedExpectation
      (observedDist logLinearSimFullDist)
      (fun b ↦ eifLogLinear (observedDist logLinearSimFullDist) b ^ 2)) := by
    rw [Real.coe_toNNReal _ hv_pos.le]
  have hσ_cons : TendstoInMeasure μ sigmaHat atTop (fun _ ↦ Real.sqrt (v : ℝ)) := by
    rw [hsqrt_v_eq]
    exact empiricalStdDev_eifLogLinear_tendstoInMeasure hP₀_pos hB_meas hB_indep hB_law
  refine ⟨μ, hμ_prob, hv_pos, fun hα ↦ ?_⟩
  exact tendsto_waldInterval_coverage hv_ne hnorm hσ_meas hσ_cons hα

end EmpiricalVarianceConsistency

end Papers.arxiv_2105_05373

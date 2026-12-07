module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Gallagher, Rebecca Killick, Robert
   Lund, Xueheng Shi, "Autocovariance Estimation in the Presence of Changepoints",
   arXiv:2102.10669v2, https://arxiv.org/abs/2102.10669. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_10669.Model
public import Papers.arxiv_2102_10669.YuleWalkerAlgebra
public import PaperLib.Statistics.TimeSeries.Autocovariance
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Changepoint Jump Bounds and Weak Consistency of Difference Estimators

This module formalizes the changepoint jump decomposition, $L^1$/$L^2$ bounds on the sample mean
of first differences, quantitative $L^1$ and probability negligibility of the changepoint
contamination $\hat{\gamma}_d(h) - \tilde{\gamma}_d(h)$ under $m(N)/N \to 0$ and
$m(N)/\sqrt{N} \to 0$, and weak consistency of $\hat{\rho}_d(h)$, $\hat{\boldsymbol{\phi}}_N$,
and the repaired innovation-variance estimator $\hat{\sigma}^2_N$ from Sections 3–4 of
Gallagher–Killick–Lund–Shi (`arXiv:2102.10669v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_10669.changepointJump`,
  `Papers.arxiv_2102_10669.diffSeries_meanShiftProcess_eq`,
  `Papers.arxiv_2102_10669.changepointJump_eq_zero_of_forall_ne`,
  `Papers.arxiv_2102_10669.changepointJump_at_changepoint`,
  `Papers.arxiv_2102_10669.abs_changepointJump_le`,
  `Papers.arxiv_2102_10669.card_changepointJump_ne_zero_le`,
  `Papers.arxiv_2102_10669.sum_abs_changepointJump_le`: first-difference changepoint jump
  decomposition and sparsity/magnitude bounds under Assumption A.1.
- `Papers.arxiv_2102_10669.sampleDiffMean_meanShiftProcess_eq`,
  `Papers.arxiv_2102_10669.integral_abs_sampleDiffMean_le`,
  `Papers.arxiv_2102_10669.integral_sq_sampleDiffMean_le`: telescoping representation and
  $L^1$/$L^2$ bounds for the sample difference mean $\bar{d}_X$.
- `Papers.arxiv_2102_10669.changepointCovErrorConst`,
  `Papers.arxiv_2102_10669.integral_abs_sampleDiffCov_sub_errorDiffSampleCov_le`,
  `Papers.arxiv_2102_10669.tendstoInMeasure_sampleDiffCov_sub_errorDiffSampleCov_of_div_nat`,
  `Papers.arxiv_2102_10669.tendstoInMeasure_sqrt_mul_sampleDiffCov_sub_errorDiffSampleCov`:
  quantitative $L^1$ bound and convergence in probability of $\hat{\gamma}_d(h) -
  \tilde{\gamma}_d(h)$ and $\sqrt{N}(\hat{\gamma}_d(h) - \tilde{\gamma}_d(h))$.
- `Papers.arxiv_2102_10669.tendstoInMeasure_sampleDiffCorr`,
  `Papers.arxiv_2102_10669.tendstoInMeasure_yuleWalkerDiffEstimator`,
  `Papers.arxiv_2102_10669.tendstoInMeasure_repairedSigmaSqEstimator`: weak consistency of the
  sample autocorrelations, Yule–Walker difference estimator, and repaired variance estimator.

## Source correspondence

Corresponds to `arxiv_temp.tex` (`arXiv:2102.10669v2`):
- Section 3 (line 252): `diffSeries_meanShiftProcess_eq`, `changepointJump_eq_zero_of_forall_ne`.
- Section 3 (line 263) & Section 4 (line 267): `tendstoInMeasure_sampleDiffCorr`,
  `tendstoInMeasure_yuleWalkerDiffEstimator`, `tendstoInMeasure_repairedSigmaSqEstimator`.
- Section 4 (lines 268–271, Assumption A.1 and repaired Assumption A.2): `abs_changepointJump_le`,
  `card_changepointJump_ne_zero_le`, `sum_abs_changepointJump_le`,
  `tendstoInMeasure_sqrt_mul_sampleDiffCov_sub_errorDiffSampleCov`.
- Section 4 (`` proof, lines 303–316): `changepointJump`,
  `changepointJump_at_changepoint`, `sampleDiffMean_meanShiftProcess_eq`,
  `integral_abs_sampleDiffMean_le`, `integral_sq_sampleDiffMean_le`,
  `changepointCovErrorConst`, `integral_abs_sampleDiffCov_sub_errorDiffSampleCov_le`,
  `tendstoInMeasure_sampleDiffCov_sub_errorDiffSampleCov_of_div_nat`.

## Formalization Notes

- Section 4 (line 270, Assumption A.2) states $m(n) = O(\sqrt{n})$ whereas the proof of
  `` (lines 312–316) requires $N^{-1/2} m(N) \to 0$, i.e., $m(N) = o(\sqrt{N})$;
  `tendstoInMeasure_sqrt_mul_sampleDiffCov_sub_errorDiffSampleCov` assumes $m(N)/\sqrt{N} \to 0$.
- Section 4 (line 303) writes $I_{t = \tau_{k+1}}$ instead of $I_{t = \tau_k + 1}$;
  `changepointJump_at_changepoint` evaluates at $(\tau_k : \mathbb{Z}) + 1$.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2102_10669

/-! ### 1. Moment and Probability Helpers -/

section ProbabilityHelpers

private lemma diffSeries_eval_eq {Ω : Type*} (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    diffSeries (fun s ↦ ε s ω) t = diffSeries ε t ω := by
  simp only [diffSeries_apply, Pi.sub_apply]

private lemma integral_abs_le_sqrt_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    ∫ ω, |Y ω| ∂μ ≤ Real.sqrt (∫ ω, Y ω ^ 2 ∂μ) := by
  let c : ℝ := Real.sqrt (∫ ω, Y ω ^ 2 ∂μ)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hY1 : Integrable (fun ω ↦ |Y ω|) μ := (hY.integrable one_le_two).abs
  have hpt : ∀ ω, 2 * c * |Y ω| ≤ Y ω ^ 2 + c ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (|Y ω| - c), sq_abs (Y ω)]
  have hint := integral_mono (hY1.const_mul (2 * c)) (hY2.add (integrable_const (c ^ 2))) hpt
  have hadd := integral_add hY2 (integrable_const (c ^ 2))
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd
  simp only [Pi.add_apply] at hint
  rw [integral_const_mul, hadd] at hint
  have hcsq : c ^ 2 = ∫ ω, Y ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have hzero_int : ∫ ω, Y ω ^ 2 ∂μ = 0 := by rw [← hcsq, ← hc0]; norm_num
    have hae0 : (fun ω ↦ Y ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hY2).mp hzero_int
    have hae_abs : (fun ω ↦ |Y ω|) =ᵐ[μ] 0 :=
      hae0.mono fun ω hω ↦ by simp [sq_eq_zero_iff.mp hω]
    rw [integral_congr_ae hae_abs]
    simp
  · nlinarith

private lemma integral_sub_mean_sq_eq_autocovariance_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (t : ℤ) :
    ∫ ω, (ε t ω - ∫ ω', ε 0 ω' ∂μ) ^ 2 ∂μ = autocovariance ε μ 0 := by
  rw [hε.autocovariance_zero_eq_variance t, variance_eq_integral (hε.memLp t).aemeasurable]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  rw [hε.integral_eq t]

private lemma integral_abs_sub_mean_le_sqrt_autocovariance_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (t : ℤ) :
    ∫ ω, |ε t ω - ∫ ω', ε 0 ω' ∂μ| ∂μ ≤ Real.sqrt (autocovariance ε μ 0) :=
  (integral_abs_le_sqrt_integral_sq ((hε.memLp t).sub (memLp_const _))).trans_eq
    (congrArg Real.sqrt (integral_sub_mean_sq_eq_autocovariance_zero hε t))

private lemma integral_diffSeries_sq_eq_autocovariance_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (t : ℤ) :
    ∫ ω, (diffSeries ε t ω) ^ 2 ∂μ = autocovariance (diffSeries ε) μ 0 := by
  have hd := isWeaklyStationary_diffSeries hε
  have h0 : ∫ ω, diffSeries ε 0 ω ∂μ = 0 := by
    simp only [diffSeries_apply, Pi.sub_apply, zero_sub]
    rw [integral_sub ((hε.memLp 0).integrable one_le_two) ((hε.memLp (-1)).integrable one_le_two),
      hε.integral_eq (-1), sub_self]
  simpa only [h0, sub_zero] using integral_sub_mean_sq_eq_autocovariance_zero hd t

private lemma integral_abs_diffSeries_le_sqrt_autocovariance_zero {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (t : ℤ) :
    ∫ ω, |diffSeries ε t ω| ∂μ ≤ Real.sqrt (autocovariance (diffSeries ε) μ 0) :=
  (integral_abs_le_sqrt_integral_sq ((isWeaklyStationary_diffSeries hε).memLp t)).trans_eq
    (congrArg Real.sqrt (integral_diffSeries_sq_eq_autocovariance_zero hε t))

private lemma measureReal_ge_le_div_integral_abs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |f ω|} ≤ ε⁻¹ * ∫ ω, |f ω| ∂μ := by
  let E : Set Ω := {ω | ε ≤ |f ω|}
  have hE : NullMeasurableSet E μ :=
    (continuous_abs.measurable.comp_aemeasurable hf.aemeasurable).nullMeasurable measurableSet_Ici
  have hle : ε * μ.real E ≤ ∫ ω, |f ω| ∂μ := by
    calc ε * μ.real E
        = ∫ _ in E, ε ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E, |f ω| ∂μ :=
          setIntegral_mono_on₀ (integrable_const ε) hf.abs.integrableOn hE fun _ hω ↦ hω
      _ ≤ ∫ ω, |f ω| ∂μ := setIntegral_le_integral hf.abs (.of_forall fun _ ↦ abs_nonneg _)
  exact (le_inv_mul_iff₀ hε).mpr (by linarith)

private lemma tendstoInMeasure_zero_of_tendsto_integral_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hInt : ∀ᶠ N in atTop, Integrable (X N) μ)
    (hb : ∀ᶠ N in atTop, ∫ ω, |X N ω| ∂μ ≤ b N)
    (hlim : Tendsto b atTop (𝓝 0)) :
    TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hlim.const_mul ε⁻¹)
  filter_upwards [hInt, hb] with N hIntN hbN
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  exact (measureReal_ge_le_div_integral_abs hIntN hε).trans
    (mul_le_mul_of_nonneg_left hbN (inv_nonneg.mpr hε.le))

private lemma tendstoInMeasure_const_add {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure μ Y atTop (fun _ ↦ b)) :
    TendstoInMeasure μ (fun N ω ↦ X N ω + Y N ω) atTop (fun _ ↦ a + b) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hX hY ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  have hsub : {ω | ε ≤ dist (X N ω + Y N ω) (a + b)} ⊆
      {ω | ε / 2 ≤ dist (X N ω) a} ∪ {ω | ε / 2 ≤ dist (Y N ω) b} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have htri := abs_add_le (X N ω - a) (Y N ω - b)
    have heq : (X N ω + Y N ω) - (a + b) = (X N ω - a) + (Y N ω - b) := by ring
    rw [heq] at hω
    linarith [hlt.1, hlt.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendstoInMeasure_const_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure μ Y atTop (fun _ ↦ b)) :
    TendstoInMeasure μ (fun N ω ↦ X N ω - Y N ω) atTop (fun _ ↦ a - b) := by
  have hneg : TendstoInMeasure μ (fun N ω ↦ -Y N ω) atTop (fun _ ↦ -b) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hY ⊢
    intro ε hε
    refine (hY ε hε).congr fun N ↦ ?_
    congr 1; ext ω
    simp only [Set.mem_ofPred_eq, Real.dist_eq]
    rw [show -Y N ω - -b = -(Y N ω - b) by ring, abs_neg]
  simpa only [sub_eq_add_neg] using tendstoInMeasure_const_add hX hneg

private lemma tendstoInMeasure_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {a b : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure μ Y atTop (fun _ ↦ b)) :
    TendstoInMeasure μ (fun N ω ↦ X N ω * Y N ω) atTop (fun _ ↦ a * b) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hX hY ⊢
  intro ε hε
  let δ₁ : ℝ := min 1 (ε / (3 * (|b| + 1)))
  let δ₂ : ℝ := min 1 (ε / (3 * (|a| + 1)))
  have hδ₁ : 0 < δ₁ := lt_min zero_lt_one (by positivity)
  have hδ₂ : 0 < δ₂ := lt_min zero_lt_one (by positivity)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
    (by simpa using (hX δ₁ hδ₁).add (hY δ₂ hδ₂))
  have hsub : {ω | ε ≤ dist (X N ω * Y N ω) (a * b)} ⊆
      {ω | δ₁ ≤ dist (X N ω) a} ∪ {ω | δ₂ ≤ dist (Y N ω) b} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have hx1 : |X N ω - a| < 1 := hlt.1.trans_le (min_le_left _ _)
    have hx2 : |X N ω - a| < ε / (3 * (|b| + 1)) := hlt.1.trans_le (min_le_right _ _)
    have hy2 : |Y N ω - b| < ε / (3 * (|a| + 1)) := hlt.2.trans_le (min_le_right _ _)
    have h1 : |X N ω - a| * |Y N ω - b| < ε / 3 := by
      calc |X N ω - a| * |Y N ω - b|
          ≤ 1 * |Y N ω - b| := mul_le_mul_of_nonneg_right hx1.le (abs_nonneg _)
        _ < ε / (3 * (|a| + 1)) := by linarith
        _ ≤ ε / 3 := div_le_div_of_nonneg_left hε.le (by positivity) (by linarith [abs_nonneg a])
    have h2 : |a| * |Y N ω - b| < ε / 3 := by
      calc |a| * |Y N ω - b|
          ≤ (|a| + 1) * |Y N ω - b| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (|a| + 1) * (ε / (3 * (|a| + 1))) := mul_lt_mul_of_pos_left hy2 (by positivity)
        _ = ε / 3 := by field_simp
    have h3 : |X N ω - a| * |b| < ε / 3 := by
      calc |X N ω - a| * |b|
          ≤ |X N ω - a| * (|b| + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (3 * (|b| + 1))) * (|b| + 1) := mul_lt_mul_of_pos_right hx2 (by positivity)
        _ = ε / 3 := by field_simp
    have hid : X N ω * Y N ω - a * b =
        (X N ω - a) * (Y N ω - b) + a * (Y N ω - b) + (X N ω - a) * b := by ring
    have htri : |X N ω * Y N ω - a * b| ≤
        |X N ω - a| * |Y N ω - b| + |a| * |Y N ω - b| + |X N ω - a| * |b| := by
      rw [hid, ← abs_mul, ← abs_mul, ← abs_mul]
      calc |(X N ω - a) * (Y N ω - b) + a * (Y N ω - b) + (X N ω - a) * b|
          ≤ |(X N ω - a) * (Y N ω - b) + a * (Y N ω - b)| + |(X N ω - a) * b| := abs_add_le _ _
        _ ≤ (|(X N ω - a) * (Y N ω - b)| + |a * (Y N ω - b)|) + |(X N ω - a) * b| :=
            add_le_add_left (abs_add_le _ _) _
    linarith
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendstoInMeasure_const_finset_sum {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι)
    {X : ι → ℕ → Ω → ℝ} {a : ι → ℝ}
    (hX : ∀ i ∈ s, TendstoInMeasure μ (X i) atTop (fun _ ↦ a i)) :
    TendstoInMeasure μ (fun N ω ↦ ∑ i ∈ s, X i N ω) atTop (fun _ ↦ ∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [tendstoInMeasure_iff_measureReal_dist]
    intro ε hε
    refine tendsto_const_nhds.congr fun _ ↦ ?_
    simp [not_le.mpr hε]
  | insert i s hi ih =>
    have hsum : (fun N ω ↦ ∑ j ∈ insert i s, X j N ω) =
        fun N ω ↦ X i N ω + ∑ j ∈ s, X j N ω := by
      ext N ω; exact Finset.sum_insert hi
    rw [hsum, Finset.sum_insert hi]
    exact tendstoInMeasure_const_add (hX i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

private lemma tendstoInMeasure_const_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {a c : ℝ}
    (hc : c ≠ 0) (hX : TendstoInMeasure μ X atTop (fun _ ↦ a))
    (hY : TendstoInMeasure μ Y atTop (fun _ ↦ c)) :
    TendstoInMeasure μ (fun N ω ↦ X N ω / Y N ω) atTop (fun _ ↦ a / c) := by
  have hinv : TendstoInMeasure μ (fun N ω ↦ (Y N ω)⁻¹) atTop (fun _ ↦ c⁻¹) := by
    rw [tendstoInMeasure_iff_measureReal_dist] at hY ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδ_map⟩ := Metric.continuousAt_iff.mp (continuousAt_inv₀ hc) ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono ?_) (hY δ hδ)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra hlt
    exact not_le_of_gt (hδ_map (lt_of_not_ge hlt)) hω
  simpa only [div_eq_mul_inv] using tendstoInMeasure_const_mul hX hinv

private lemma tendstoInMeasure_matrix_inv_entry {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℕ}
    {A : ℕ → Ω → Matrix (Fin p) (Fin p) ℝ} {A₀ : Matrix (Fin p) (Fin p) ℝ}
    (hdet : IsUnit A₀.det)
    (hA : ∀ r c : Fin p, TendstoInMeasure μ (fun N ω ↦ A N ω r c) atTop (fun _ ↦ A₀ r c))
    (r c : Fin p) :
    TendstoInMeasure μ (fun N ω ↦ (A N ω)⁻¹ r c) atTop (fun _ ↦ A₀⁻¹ r c) := by
  have : Nonempty (Fin p) := ⟨r⟩
  simp_rw [tendstoInMeasure_iff_measureReal_dist] at hA ⊢
  intro ε hε
  have hcont_inv : ContinuousAt Inv.inv A₀ := by
    apply continuousAt_matrix_inv A₀
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_iff_ne_zero.mp hdet)
  have hcont_elem : ContinuousAt (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹ r c) A₀ :=
    ((Continuous.matrix_elem continuous_id r c).continuousAt).comp hcont_inv
  have hnhds :
      {M : Fin p → Fin p → ℝ | dist ((Matrix.of M)⁻¹ r c) (A₀⁻¹ r c) < ε} ∈
        𝓝 (fun i j ↦ A₀ i j) :=
    hcont_elem.tendsto (Metric.ball_mem_nhds _ hε)
  rw [nhds_pi] at hnhds
  obtain ⟨I₁, _, t₁, ht₁, hsub₁⟩ := Filter.mem_pi.mp hnhds
  have hδ_ex : ∀ i : Fin p, ∃ δ > 0, ∀ v : Fin p → ℝ,
      (∀ j : Fin p, dist (v j) (A₀ i j) < δ) → v ∈ t₁ i := by
    intro i
    have hi : t₁ i ∈ 𝓝 (fun j ↦ A₀ i j) := ht₁ i
    rw [nhds_pi] at hi
    obtain ⟨I₂, _, t₂, ht₂, hsub₂⟩ := Filter.mem_pi.mp hi
    have hδj : ∀ j : Fin p, ∃ δ > 0, Metric.ball (A₀ i j) δ ⊆ t₂ j := fun j ↦
      Metric.mem_nhds_iff.mp (ht₂ j)
    choose δj hδj_pos hδj_sub using hδj
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
    refine ⟨δ, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j, fun v hv ↦ ?_⟩
    refine hsub₂ fun k _ ↦ hδj_sub k ?_
    exact Metric.ball_subset_ball (Finset.inf'_le _ (Finset.mem_univ k))
      (Metric.mem_ball.mpr (hv k))
  choose δi hδi_pos hδi_sub using hδ_ex
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δi
  have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδi_pos i
  have hsum_lim : Tendsto (fun N ↦ ∑ q ∈ (Finset.univ : Finset (Fin p × Fin p)),
      μ.real {ω | δ ≤ dist (A N ω q.1 q.2) (A₀ q.1 q.2)}) atTop (𝓝 0) := by
    suffices ∀ s : Finset (Fin p × Fin p),
        Tendsto (fun N ↦ ∑ q ∈ s, μ.real {ω | δ ≤ dist (A N ω q.1 q.2) (A₀ q.1 q.2)})
          atTop (𝓝 0) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      simpa only [Finset.sum_insert hq, add_zero] using (hA q.1 q.2 δ hδ).add ih
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum_lim
  have hsub : {ω | ε ≤ dist ((A N ω)⁻¹ r c) (A₀⁻¹ r c)} ⊆
      ⋃ q : Fin p × Fin p, {ω | δ ≤ dist (A N ω q.1 q.2) (A₀ q.1 q.2)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hlt
    have hmemU : (fun i j ↦ A N ω i j) ∈
        {M : Fin p → Fin p → ℝ | dist ((Matrix.of M)⁻¹ r c) (A₀⁻¹ r c) < ε} :=
      hsub₁ fun i _ ↦ hδi_sub i (A N ω i) fun j ↦
        lt_of_lt_of_le (hlt (i, j)) (Finset.inf'_le _ (Finset.mem_univ i))
    exact not_le_of_gt hmemU hω
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

end ProbabilityHelpers

/-! ### 2. Changepoint Jump Decomposition and Assumption A.1 Bounds -/

section ChangepointJumpBounds

/-- First-difference changepoint jump $\delta_t = \kappa_{s(t)} - \kappa_{s(t-1)}$ at integer time
$t$. -/
@[expose] def changepointJump {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ) (t : ℤ) : ℝ :=
  piecewiseMean τ μSeg t.toNat - piecewiseMean τ μSeg (t - 1).toNat

/-- Definitional equality for `changepointJump`. -/
theorem changepointJump_def {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ) :
    changepointJump τ μSeg =
      fun t ↦ piecewiseMean τ μSeg t.toNat - piecewiseMean τ μSeg (t - 1).toNat :=
  rfl

/-- Pointwise evaluation of `changepointJump`. -/
@[simp, grind =]
theorem changepointJump_apply {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ) (t : ℤ) :
    changepointJump τ μSeg t =
      piecewiseMean τ μSeg t.toNat - piecewiseMean τ μSeg (t - 1).toNat :=
  rfl

/-- First-difference decomposition $X_t - X_{t-1} = (\epsilon_t - \epsilon_{t-1}) + \delta_t$
for the mean-shift changepoint process. -/
theorem diffSeries_meanShiftProcess_eq {Ω : Type*} {m : ℕ} (τ : Fin m → ℕ)
    (μSeg : Fin (m + 1) → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    diffSeries (fun s ↦ meanShiftProcess τ μSeg ε s ω) t =
      diffSeries (fun s ↦ ε s ω) t + changepointJump τ μSeg t := by
  simp only [diffSeries_apply, meanShiftProcess_apply, changepointJump_apply]
  ring

/-- Outside the changepoint times $\tau_i + 1$, the first-difference jump $\delta_t$ vanishes
for $t \ge 2$. -/
theorem changepointJump_eq_zero_of_forall_ne {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ)
    {t : ℤ} (ht2 : 2 ≤ t) (ht : ∀ i : Fin m, τ i ≠ (t - 1).toNat) :
    changepointJump τ μSeg t = 0 := by
  have hsucc : t.toNat = (t - 1).toNat + 1 := by omega
  simp only [changepointJump_apply, piecewiseMean_apply, hsucc,
    segmentIndex_succ_eq_self_of_forall_ne τ ht, sub_self]

/-- At the changepoint time $t = \tau_k + 1$ for strictly increasing changepoints $\tau$,
$\delta_{\tau_k + 1} = \mu_{k+1} - \mu_k$. -/
theorem changepointJump_at_changepoint {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    (μSeg : Fin (m + 1) → ℝ) (k : Fin m) :
    changepointJump τ μSeg ((τ k : ℤ) + 1) = μSeg k.succ - μSeg k.castSucc := by
  have h1 : ((τ k : ℤ) + 1).toNat = τ k + 1 := by omega
  have h2 : (((τ k : ℤ) + 1) - 1).toNat = τ k := by omega
  obtain ⟨hprev, hcurr⟩ := segmentIndex_at_changepoint hτ k
  simp only [changepointJump_apply, piecewiseMean_apply, h1, h2, hprev, hcurr]

/-- Uniform bound $|\delta_t| \le B$ for all $t \ge 2$ under Assumption A.1. -/
theorem abs_changepointJump_le {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    {μSeg : Fin (m + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hjump : ∀ k : Fin m, |μSeg k.succ - μSeg k.castSucc| ≤ B) {t : ℤ} (ht2 : 2 ≤ t) :
    |changepointJump τ μSeg t| ≤ B := by
  by_cases hex : ∃ k : Fin m, τ k = (t - 1).toNat
  · obtain ⟨k, hk⟩ := hex
    have ht_eq : t = (τ k : ℤ) + 1 := by omega
    rw [ht_eq, changepointJump_at_changepoint hτ μSeg k]
    exact hjump k
  · push Not at hex
    rw [changepointJump_eq_zero_of_forall_ne τ μSeg ht2 hex, abs_zero]
    exact hB

/-- At most $m$ indices $t \in \{2, \dots, N\}$ have nonzero jump $\delta_t \ne 0$. -/
theorem card_changepointJump_ne_zero_le {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ)
    (N : ℕ) :
    ((Finset.Icc (2 : ℤ) (N : ℤ)).filter fun t ↦ changepointJump τ μSeg t ≠ 0).card ≤ m := by
  have hsub : ((Finset.Icc (2 : ℤ) (N : ℤ)).filter fun t ↦ changepointJump τ μSeg t ≠ 0) ⊆
      Finset.univ.image (fun i : Fin m ↦ (τ i : ℤ) + 1) := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_Icc] at ht
    by_contra hnot
    rw [Finset.mem_image] at hnot
    push Not at hnot
    exact ht.2 (changepointJump_eq_zero_of_forall_ne τ μSeg ht.1.1 fun i hi ↦
      hnot i (Finset.mem_univ i) (by omega))
  calc ((Finset.Icc (2 : ℤ) (N : ℤ)).filter fun t ↦ changepointJump τ μSeg t ≠ 0).card
      ≤ (Finset.univ.image (fun i : Fin m ↦ (τ i : ℤ) + 1)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
    _ = m := by simp

/-- $\ell^1$ jump sum bound $\sum_{t=2}^N |\delta_t| \le m B$ under Assumption A.1. -/
theorem sum_abs_changepointJump_le {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    {μSeg : Fin (m + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hjump : ∀ k : Fin m, |μSeg k.succ - μSeg k.castSucc| ≤ B) (N : ℕ) :
    ∑ t ∈ Finset.Icc (2 : ℤ) (N : ℤ), |changepointJump τ μSeg t| ≤ (m : ℝ) * B := by
  let S := (Finset.Icc (2 : ℤ) (N : ℤ)).filter fun t ↦ changepointJump τ μSeg t ≠ 0
  have hsum_eq : ∑ t ∈ Finset.Icc (2 : ℤ) (N : ℤ), |changepointJump τ μSeg t| =
      ∑ t ∈ S, |changepointJump τ μSeg t| := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot ↦ ?_
    simp only [S, Finset.mem_filter, not_and, Classical.not_not] at hnot
    rw [hnot ht, abs_zero]
  rw [hsum_eq]
  calc ∑ t ∈ S, |changepointJump τ μSeg t|
      ≤ ∑ _ ∈ S, B := Finset.sum_le_sum fun t ht ↦
        abs_changepointJump_le hτ hB hjump (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).1
    _ = (S.card : ℝ) * B := by simp
    _ ≤ (m : ℝ) * B := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_changepointJump_ne_zero_le τ μSeg N)) hB

end ChangepointJumpBounds

/-! ### 3. Telescoping Difference Mean and $L^1$/$L^2$ Bounds -/

section DifferenceMeanBounds

/-- Telescoping decomposition of the sample mean of first differences for $N \ge 2$:
$\bar{d}_X = \bar{d}_\epsilon + (N - 1)^{-1}(\kappa_{s(N)} - \kappa_{s(1)})$. -/
theorem sampleDiffMean_meanShiftProcess_eq {Ω : Type*} {m : ℕ} (τ : Fin m → ℕ)
    (μSeg : Fin (m + 1) → ℝ) (ε : ℤ → Ω → ℝ) {N : ℕ} (hN : 2 ≤ N) (ω : Ω) :
    sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N =
      sampleDiffMean (fun t ↦ ε t ω) N +
        ((N : ℝ) - 1)⁻¹ * (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1) := by
  rw [sampleDiffMean_eq_div _ hN, sampleDiffMean_eq_div _ hN]
  have hN1 : ((1 : ℤ)).toNat = 1 := rfl
  have hNN : ((N : ℤ)).toNat = N := Int.toNat_natCast N
  simp only [meanShiftProcess_apply, hN1, hNN, div_eq_inv_mul]
  ring

private lemma abs_piecewiseMean_sub_le {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    {μSeg : Fin (m + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hjump : ∀ k : Fin m, |μSeg k.succ - μSeg k.castSucc| ≤ B) {N : ℕ} (hN : 2 ≤ N) :
    |piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1| ≤ (m : ℝ) * B := by
  have hNpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  have htele := sampleDiffMean_eq_div (fun t : ℤ ↦ piecewiseMean τ μSeg t.toNat) hN
  rw [sampleDiffMean_def] at htele
  have hsum_eq : ∑ t ∈ Finset.Icc (2 : ℤ) (N : ℤ), changepointJump τ μSeg t =
      piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1 := by
    have hmul := congrArg (fun z ↦ ((N : ℝ) - 1) * z) htele
    rw [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul, mul_div_cancel₀ _ hNpos.ne'] at hmul
    simpa [diffSeries_apply, changepointJump_def, Int.toNat_natCast] using hmul
  rw [← hsum_eq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_abs_changepointJump_le hτ hB hjump N)

/-- $L^1$ bound $\int |\bar{d}_X| \, d\mu \le (2\sqrt{\gamma_\epsilon(0)} + m B) / (N - 1)$
for $N \ge 2$. -/
theorem integral_abs_sampleDiffMean_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    {μSeg : Fin (m + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hjump : ∀ k : Fin m, |μSeg k.succ - μSeg k.castSucc| ≤ B) {N : ℕ} (hN : 2 ≤ N) :
    ∫ ω, |sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N| ∂μ ≤
      (2 * Real.sqrt (autocovariance ε μ 0) + (m : ℝ) * B) / ((N : ℝ) - 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  let μ₀ : ℝ := ∫ ω', ε 0 ω' ∂μ
  let Y₁ : Ω → ℝ := fun ω ↦ |ε (N : ℤ) ω - μ₀|
  let Y₂ : Ω → ℝ := fun ω ↦ |ε 1 ω - μ₀|
  let Y₃ : Ω → ℝ := fun _ ↦ (m : ℝ) * B
  have hY₁ : Integrable Y₁ μ :=
    (((hε.memLp (N : ℤ)).sub (memLp_const μ₀)).integrable one_le_two).abs
  have hY₂ : Integrable Y₂ μ :=
    (((hε.memLp 1).sub (memLp_const μ₀)).integrable one_le_two).abs
  have hY₃ : Integrable Y₃ μ := integrable_const _
  have hLHS_int : Integrable
      (fun ω ↦ |sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N|) μ := by
    have hfun : ∀ ω, sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N =
        (((N : ℝ) - 1)⁻¹ • (ε (N : ℤ) - ε 1) +
          (fun _ : Ω ↦ ((N : ℝ) - 1)⁻¹ *
            (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1))) ω := by
      intro ω
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [sampleDiffMean_meanShiftProcess_eq τ μSeg ε hN ω, sampleDiffMean_eq_div _ hN,
        div_eq_inv_mul]
    simp_rw [hfun]
    exact (((((hε.memLp (N : ℤ)).sub (hε.memLp 1)).const_mul _).add
      (memLp_const _)).integrable one_le_two).abs
  have hpt : ∀ ω, |sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N| ≤
      ((N : ℝ) - 1)⁻¹ * (Y₁ ω + Y₂ ω + Y₃ ω) := fun ω ↦ by
    rw [sampleDiffMean_meanShiftProcess_eq τ μSeg ε hN ω, sampleDiffMean_eq_div _ hN,
      div_eq_inv_mul, ← mul_add, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
    have hsplit : ε (N : ℤ) ω - ε 1 ω + (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1) =
        (ε (N : ℤ) ω - μ₀) - (ε 1 ω - μ₀) + (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1) := by
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans
      (add_le_add (abs_sub _ _) (abs_piecewiseMean_sub_le hτ hB hjump hN))
  have hint := integral_mono hLHS_int (((hY₁.add hY₂).add hY₃).const_mul _) hpt
  have hadd1 := integral_add (hY₁.add hY₂) hY₃
  have hadd2 := integral_add hY₁ hY₂
  simp only [Pi.add_apply] at hint hadd1
  rw [integral_const_mul, hadd1, hadd2] at hint
  rw [div_eq_inv_mul]
  refine hint.trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le))
  have hbN := integral_abs_sub_mean_le_sqrt_autocovariance_zero hε (N : ℤ)
  have hb1 := integral_abs_sub_mean_le_sqrt_autocovariance_zero hε 1
  dsimp only [Y₁, Y₂, Y₃, μ₀] at hbN hb1 ⊢
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith

/-- $L^2$ bound $\int \bar{d}_X^2 \, d\mu \le (8 \gamma_\epsilon(0) + 2 m^2 B^2) / (N - 1)^2$
for $N \ge 2$. -/
theorem integral_sq_sampleDiffMean_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    {μSeg : Fin (m + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hjump : ∀ k : Fin m, |μSeg k.succ - μSeg k.castSucc| ≤ B) {N : ℕ} (hN : 2 ≤ N) :
    ∫ ω, (sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N) ^ 2 ∂μ ≤
      (8 * autocovariance ε μ 0 + 2 * (m : ℝ) ^ 2 * B ^ 2) / ((N : ℝ) - 1) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  let μ₀ : ℝ := ∫ ω', ε 0 ω' ∂μ
  let Z₁ : Ω → ℝ := fun ω ↦ (ε (N : ℤ) ω - μ₀) ^ 2
  let Z₂ : Ω → ℝ := fun ω ↦ (ε 1 ω - μ₀) ^ 2
  let Z₃ : Ω → ℝ := fun _ ↦ 2 * (m : ℝ) ^ 2 * B ^ 2
  have hZ₁ : Integrable Z₁ μ := ((hε.memLp (N : ℤ)).sub (memLp_const μ₀)).integrable_sq
  have hZ₂ : Integrable Z₂ μ := ((hε.memLp 1).sub (memLp_const μ₀)).integrable_sq
  have hZ₃ : Integrable Z₃ μ := integrable_const _
  have hX_mem : MemLp (fun ω ↦ sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N) 2 μ := by
    have hfun : (fun ω ↦ sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N) =
        ((N : ℝ) - 1)⁻¹ • (ε (N : ℤ) - ε 1) +
          fun _ ↦ ((N : ℝ) - 1)⁻¹ * (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1) := by
      ext ω
      rw [sampleDiffMean_meanShiftProcess_eq τ μSeg ε hN ω, sampleDiffMean_eq_div _ hN,
        div_eq_inv_mul]
      simp [smul_eq_mul]
    rw [hfun]
    exact (((hε.memLp (N : ℤ)).sub (hε.memLp 1)).const_mul _).add (memLp_const _)
  have hjump_sq : (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1) ^ 2 ≤ ((m : ℝ) * B) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_piecewiseMean_sub_le hτ hB hjump hN) 2
  have hpt : ∀ ω, (sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N) ^ 2 ≤
      (((N : ℝ) - 1) ^ 2)⁻¹ * (4 * Z₁ ω + 4 * Z₂ ω + Z₃ ω) := fun ω ↦ by
    rw [sampleDiffMean_meanShiftProcess_eq τ μSeg ε hN ω, sampleDiffMean_eq_div _ hN,
      div_eq_inv_mul, ← mul_add, mul_pow, inv_pow]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
    set a := (ε (N : ℤ) ω - μ₀) - (ε 1 ω - μ₀)
    set b := piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1
    have h1 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have h2 : a ^ 2 ≤ 2 * Z₁ ω + 2 * Z₂ ω := by
      dsimp only [a, Z₁, Z₂]; nlinarith [sq_nonneg ((ε (N : ℤ) ω - μ₀) + (ε 1 ω - μ₀))]
    have h3 : 2 * b ^ 2 ≤ Z₃ ω := by
      dsimp only [Z₃]; linarith [hjump_sq, show ((m : ℝ) * B) ^ 2 = (m : ℝ) ^ 2 * B ^ 2 by ring]
    have hsum_eq : ε (N : ℤ) ω - ε 1 ω + (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1) =
        a + b := by dsimp only [a, b]; ring
    rw [hsum_eq]; linarith
  have hint := integral_mono hX_mem.integrable_sq
    (((hZ₁.const_mul 4).add (hZ₂.const_mul 4)).add hZ₃ |>.const_mul _) hpt
  have hadd1 := integral_add ((hZ₁.const_mul 4).add (hZ₂.const_mul 4)) hZ₃
  have hadd2 := integral_add (hZ₁.const_mul 4) (hZ₂.const_mul 4)
  simp only [Pi.add_apply, integral_const_mul] at hint hadd1 hadd2
  rw [hadd1, hadd2] at hint
  rw [div_eq_inv_mul]
  have hint' : ∫ ω, (sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N) ^ 2 ∂μ ≤
      (((N : ℝ) - 1) ^ 2)⁻¹ * (4 * ∫ ω, Z₁ ω ∂μ + 4 * ∫ ω, Z₂ ω ∂μ + ∫ ω, Z₃ ω ∂μ) := by
    linarith [hint]
  dsimp only [Z₁, Z₂, Z₃, μ₀] at hint'
  rw [integral_sub_mean_sq_eq_autocovariance_zero hε (N : ℤ),
    integral_sub_mean_sq_eq_autocovariance_zero hε 1,
    integral_const, probReal_univ, smul_eq_mul, one_mul] at hint'
  linarith

end DifferenceMeanBounds

/-! ### 4. Quantitative $L^1$ and Probability Negligibility of
$\hat{\gamma}_d(h) - \tilde{\gamma}_d(h)$ -/

section AutocovarianceDifferenceNegligibility

/-- Explicit nonnegative constant $C(\gamma_\epsilon(0), \gamma_d(0), B)$ governing the $L^1$
contamination bound $\mathbb{E}[|\hat{\gamma}_d(h) - \tilde{\gamma}_d(h)|] \le C \cdot (m + 1)/N$.
-/
@[expose] noncomputable def changepointCovErrorConst (γEps0 γDiff0 B : ℝ) : ℝ :=
  64 * γEps0 + γDiff0 + 2 * B * Real.sqrt γDiff0 + 8 * B * Real.sqrt γEps0 + 21 * B ^ 2

/-- Definitional equality for `changepointCovErrorConst`. -/
theorem changepointCovErrorConst_def (γEps0 γDiff0 B : ℝ) :
    changepointCovErrorConst γEps0 γDiff0 B =
      64 * γEps0 + γDiff0 + 2 * B * Real.sqrt γDiff0 + 8 * B * Real.sqrt γEps0 + 21 * B ^ 2 :=
  rfl

/-- Nonnegativity of `changepointCovErrorConst` whenever $\gamma_\epsilon(0), \gamma_d(0), B \ge 0$.
-/
theorem changepointCovErrorConst_nonneg {γEps0 γDiff0 B : ℝ}
    (hγEps0 : 0 ≤ γEps0) (hγDiff0 : 0 ≤ γDiff0) (hB : 0 ≤ B) :
    0 ≤ changepointCovErrorConst γEps0 γDiff0 B := by
  rw [changepointCovErrorConst_def]
  positivity

private lemma card_Icc_two_sub_le (N h : ℕ) :
    ((Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ))).card : ℝ) ≤ (N : ℝ) := by
  have hsub : Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ)) ⊆ Finset.Icc (1 : ℤ) (N : ℤ) :=
    Finset.Icc_subset_Icc (by omega) (by omega)
  have hcard : (Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ))).card ≤ N :=
    (Finset.card_le_card hsub).trans (by simp [Int.card_Icc])
  exact Nat.cast_le.mpr hcard

private lemma sum_Icc_abs_changepointJump_shift_le {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    {μSeg : Fin (m + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hjump : ∀ k : Fin m, |μSeg k.succ - μSeg k.castSucc| ≤ B) (N h : ℕ) :
    ∑ t ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ)),
      |changepointJump τ μSeg (t + (h : ℤ))| ≤ (m : ℝ) * B := by
  let g : ℤ → ℝ := fun s ↦ |changepointJump τ μSeg s|
  have himg : ∑ t ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ)), g (t + (h : ℤ)) =
      ∑ s ∈ (Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ))).image (fun t : ℤ ↦ t + (h : ℤ)), g s :=
    (Finset.sum_image fun _ _ _ _ heq ↦ add_right_cancel heq).symm
  have hsub : (Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ))).image (fun t : ℤ ↦ t + (h : ℤ)) ⊆
      Finset.Icc (2 : ℤ) (N : ℤ) := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_Icc] at ht ⊢; omega
  rw [himg]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans
    (sum_abs_changepointJump_le hτ hB hjump N)

private lemma integral_abs_sampleDiffMean_mul_abs_diffSeries_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    {μSeg : Fin (m + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hjump : ∀ k : Fin m, |μSeg k.succ - μSeg k.castSucc| ≤ B)
    {N : ℕ} (hN : 2 ≤ N) (s : ℤ) :
    ∫ ω, |sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N| *
      |diffSeries ε s ω| ∂μ ≤
      (16 * autocovariance ε μ 0 + 4 * B ^ 2 +
        (1 / 2) * autocovariance (diffSeries ε) μ 0) * (((m : ℝ) + 1) / (N : ℝ)) := by
  have hd := isWeaklyStationary_diffSeries hε
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let α : ℝ := Real.sqrt ((N : ℝ) / ((m : ℝ) + 1))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hNpos hm1_pos)
  have hα_sq : α ^ 2 = (N : ℝ) / ((m : ℝ) + 1) := Real.sq_sqrt (div_nonneg hNpos.le hm1_pos.le)
  have hα_inv_sq : (α ^ 2)⁻¹ = ((m : ℝ) + 1) / (N : ℝ) := by rw [hα_sq, inv_div]
  let dX : Ω → ℝ := fun ω ↦ sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N
  have hdX_mem : MemLp dX 2 μ := by
    have hfun : dX = ((N : ℝ) - 1)⁻¹ • (ε (N : ℤ) - ε 1) +
        fun _ ↦ ((N : ℝ) - 1)⁻¹ * (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1) := by
      ext ω; dsimp only [dX]
      rw [sampleDiffMean_meanShiftProcess_eq τ μSeg ε hN ω, sampleDiffMean_eq_div _ hN,
        div_eq_inv_mul]
      simp [smul_eq_mul]
    rw [hfun]
    exact (((hε.memLp (N : ℤ)).sub (hε.memLp 1)).const_mul _).add (memLp_const _)
  have hpt : ∀ ω, |dX ω| * |diffSeries ε s ω| ≤
      ((1 / 2) * α ^ 2) * (dX ω) ^ 2 + ((1 / 2) * (α ^ 2)⁻¹) * (diffSeries ε s ω) ^ 2 :=
    fun ω ↦ by
      have hsq : 0 ≤ (α * |dX ω| - α⁻¹ * |diffSeries ε s ω|) ^ 2 := sq_nonneg _
      have hsc : α * α⁻¹ = 1 := mul_inv_cancel₀ hα_pos.ne'
      rw [sub_sq, mul_pow, mul_pow, inv_pow, sq_abs, sq_abs] at hsq
      have hcross : 2 * (α * |dX ω|) * (α⁻¹ * |diffSeries ε s ω|) =
          2 * (|dX ω| * |diffSeries ε s ω|) := by
        calc 2 * (α * |dX ω|) * (α⁻¹ * |diffSeries ε s ω|)
            = 2 * (α * α⁻¹) * (|dX ω| * |diffSeries ε s ω|) := by ring
          _ = 2 * (|dX ω| * |diffSeries ε s ω|) := by rw [hsc, mul_one]
      linarith
  have hint := integral_mono (hdX_mem.abs.integrable_mul (hd.memLp s).abs)
    (((hdX_mem.integrable_sq.const_mul _).add ((hd.memLp s).integrable_sq.const_mul _))) hpt
  have hadd := integral_add (hdX_mem.integrable_sq.const_mul ((1 / 2) * α ^ 2))
    ((hd.memLp s).integrable_sq.const_mul ((1 / 2) * (α ^ 2)⁻¹))
  simp only [Pi.add_apply, Pi.mul_apply, integral_const_mul,
    integral_diffSeries_sq_eq_autocovariance_zero hε s, hα_sq] at hint hadd
  rw [hadd, inv_div] at hint
  have hint' : ∫ ω, |dX ω| * |diffSeries ε s ω| ∂μ ≤
      (1 / 2) * ((N : ℝ) / ((m : ℝ) + 1)) * ∫ ω, (dX ω) ^ 2 ∂μ +
        (1 / 2) * (((m : ℝ) + 1) / (N : ℝ)) * autocovariance (diffSeries ε) μ 0 := hint
  have hN1_bound : (N : ℝ) / ((m : ℝ) + 1) * (1 / ((N : ℝ) - 1) ^ 2) ≤
      4 / ((N : ℝ) * ((m : ℝ) + 1)) := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hN_le : (N : ℝ) ≤ 2 * ((N : ℝ) - 1) := by linarith
    have hsq_ge : (N : ℝ) ^ 2 ≤ 4 * ((N : ℝ) - 1) ^ 2 := by nlinarith
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hm_bound : ((m : ℝ) ^ 2 * B ^ 2) / ((N : ℝ) * ((m : ℝ) + 1)) ≤
      B ^ 2 * (((m : ℝ) + 1) / (N : ℝ)) := by
    have hm_le1 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hB2_nn : 0 ≤ B ^ 2 := sq_nonneg B
    have hsq_le : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : (m : ℝ) ^ 2 * (B ^ 2 * (N : ℝ)) ≤ ((m : ℝ) + 1) ^ 2 * (B ^ 2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hsq_le (by positivity)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hNpos]
    linarith [show (m : ℝ) ^ 2 * B ^ 2 * (N : ℝ) = (m : ℝ) ^ 2 * (B ^ 2 * (N : ℝ)) by ring,
      show B ^ 2 * ((m : ℝ) + 1) * ((N : ℝ) * ((m : ℝ) + 1)) =
        ((m : ℝ) + 1) ^ 2 * (B ^ 2 * (N : ℝ)) by ring]
  have h1_bound : autocovariance ε μ 0 / ((N : ℝ) * ((m : ℝ) + 1)) ≤
      autocovariance ε μ 0 * (((m : ℝ) + 1) / (N : ℝ)) := by
    have hγ_nn : 0 ≤ autocovariance ε μ 0 := autocovariance_zero_nonneg ε μ
    have hm1_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    have hsq1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    have hrew : autocovariance ε μ 0 * (((m : ℝ) + 1) / (N : ℝ)) * ((N : ℝ) * ((m : ℝ) + 1)) =
        autocovariance ε μ 0 * ((m : ℝ) + 1) ^ 2 := by field_simp [hNpos.ne']
    rw [hrew]
    nlinarith
  have hdX_sq := integral_sq_sampleDiffMean_le hε hτ hB hjump hN
  have hterm1 : (1 / 2) * ((N : ℝ) / ((m : ℝ) + 1)) * ∫ ω, (dX ω) ^ 2 ∂μ ≤
      (16 * autocovariance ε μ 0 + 4 * B ^ 2) * (((m : ℝ) + 1) / (N : ℝ)) := by
    calc (1 / 2) * ((N : ℝ) / ((m : ℝ) + 1)) * ∫ ω, (dX ω) ^ 2 ∂μ
        ≤ (1 / 2) * ((N : ℝ) / ((m : ℝ) + 1)) *
            ((8 * autocovariance ε μ 0 + 2 * (m : ℝ) ^ 2 * B ^ 2) / ((N : ℝ) - 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hdX_sq (by positivity)
      _ = (4 * autocovariance ε μ 0 + (m : ℝ) ^ 2 * B ^ 2) *
            ((N : ℝ) / ((m : ℝ) + 1) * (1 / ((N : ℝ) - 1) ^ 2)) := by ring
      _ ≤ (4 * autocovariance ε μ 0 + (m : ℝ) ^ 2 * B ^ 2) *
            (4 / ((N : ℝ) * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hN1_bound (by positivity [autocovariance_zero_nonneg ε μ])
      _ = 16 * (autocovariance ε μ 0 / ((N : ℝ) * ((m : ℝ) + 1))) +
            4 * (((m : ℝ) ^ 2 * B ^ 2) / ((N : ℝ) * ((m : ℝ) + 1))) := by ring
      _ ≤ 16 * (autocovariance ε μ 0 * (((m : ℝ) + 1) / (N : ℝ))) +
            4 * (B ^ 2 * (((m : ℝ) + 1) / (N : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left h1_bound (by norm_num))
            (mul_le_mul_of_nonneg_left hm_bound (by norm_num))
      _ = (16 * autocovariance ε μ 0 + 4 * B ^ 2) * (((m : ℝ) + 1) / (N : ℝ)) := by ring
  linarith [hint', hterm1]

private lemma integrable_sampleDiffCov_sub_errorDiffSampleCov {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ)
    {N : ℕ} (hN2 : 2 ≤ N) (h : ℕ) :
    Integrable (fun ω ↦ sampleDiffCov (fun t ↦ meanShiftProcess τ μSeg ε t ω) N h -
      errorDiffSampleCov (fun t ↦ ε t ω) N h) μ := by
  have hd := isWeaklyStationary_diffSeries hε
  let I : Finset ℤ := Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ))
  let δ : ℤ → ℝ := changepointJump τ μSeg
  let dX : Ω → ℝ := fun ω ↦ sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N
  have hdX_mem : MemLp dX 2 μ := by
    have hfun : dX = ((N : ℝ) - 1)⁻¹ • (ε (N : ℤ) - ε 1) +
        fun _ ↦ ((N : ℝ) - 1)⁻¹ * (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1) := by
      ext ω; dsimp only [dX]
      rw [sampleDiffMean_meanShiftProcess_eq τ μSeg ε hN2 ω, sampleDiffMean_eq_div _ hN2,
        div_eq_inv_mul]
      simp [smul_eq_mul]
    rw [hfun]
    exact (((hε.memLp (N : ℤ)).sub (hε.memLp 1)).const_mul _).add (memLp_const _)
  have hdiff_mem (s : ℤ) :
      MemLp (fun ω ↦ diffSeries (fun t ↦ meanShiftProcess τ μSeg ε t ω) s) 2 μ := by
    have heq : (fun ω ↦ diffSeries (fun t ↦ meanShiftProcess τ μSeg ε t ω) s) =
        diffSeries ε s + fun _ ↦ δ s := by
      ext ω
      rw [Pi.add_apply, diffSeries_meanShiftProcess_eq, diffSeries_eval_eq]
    rw [heq]; exact (hd.memLp s).add (memLp_const _)
  have hcov1 : Integrable
      (fun ω ↦ sampleDiffCov (fun t ↦ meanShiftProcess τ μSeg ε t ω) N h) μ := by
    simp only [sampleDiffCov_def]
    exact (integrable_finsetSum I fun t _ ↦
      ((hdiff_mem t).sub hdX_mem).integrable_mul
        ((hdiff_mem (t + (h : ℤ))).sub hdX_mem)).const_mul _
  have hcov2 : Integrable (fun ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h) μ := by
    have heq : (fun ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h) =
        fun ω ↦ (N : ℝ)⁻¹ * ∑ t ∈ I, diffSeries ε t ω * diffSeries ε (t + (h : ℤ)) ω := by
      ext ω; dsimp only [I]; simp only [errorDiffSampleCov_def, diffSeries_eval_eq]
    rw [heq]
    exact (integrable_finsetSum I fun t _ ↦
      (hd.memLp t).integrable_mul (hd.memLp (t + (h : ℤ)))).const_mul _
  exact hcov1.sub hcov2

/-- Quantitative $L^1$ bound on $\hat{\gamma}_d(h) - \tilde{\gamma}_d(h)$ in the proof of
Theorem 1: for $h \le k$, $N \ge k + 2$, and $m \le N$,
$$\int |\hat{\gamma}_d(h) - \tilde{\gamma}_d(h)| \, d\mu \le
C(\gamma_\epsilon(0), \gamma_d(0), B) \cdot \frac{m + 1}{N}.$$ -/
theorem integral_abs_sampleDiffCov_sub_errorDiffSampleCov_le {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    {μSeg : Fin (m + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hjump : ∀ k : Fin m, |μSeg k.succ - μSeg k.castSucc| ≤ B)
    {h k N : ℕ} (hhk : h ≤ k) (hNk : k + 2 ≤ N) (hmN : m ≤ N) :
    ∫ ω, |sampleDiffCov (fun t ↦ meanShiftProcess τ μSeg ε t ω) N h -
      errorDiffSampleCov (fun t ↦ ε t ω) N h| ∂μ ≤
      changepointCovErrorConst (autocovariance ε μ 0) (autocovariance (diffSeries ε) μ 0) B *
        (((m : ℝ) + 1) / (N : ℝ)) := by
  have hd := isWeaklyStationary_diffSeries hε
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2
    linarith
  let I : Finset ℤ := Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ))
  let δ : ℤ → ℝ := changepointJump τ μSeg
  let dX : Ω → ℝ := fun ω ↦ sampleDiffMean (fun t ↦ meanShiftProcess τ μSeg ε t ω) N
  let maj : Ω → ℝ := fun ω ↦ (N : ℝ)⁻¹ * ∑ t ∈ I,
    (|δ t| * |diffSeries ε (t + (h : ℤ)) ω| +
     |δ (t + (h : ℤ))| * |diffSeries ε t ω| +
     |δ t * δ (t + (h : ℤ))| +
     |dX ω| * |diffSeries ε t ω| +
     |dX ω| * |diffSeries ε (t + (h : ℤ)) ω| +
     |dX ω| * (|δ t| + |δ (t + (h : ℤ))|) +
     (dX ω) ^ 2)
  have hdX_mem : MemLp dX 2 μ := by
    have hfun : dX = ((N : ℝ) - 1)⁻¹ • (ε (N : ℤ) - ε 1) +
        fun _ ↦ ((N : ℝ) - 1)⁻¹ * (piecewiseMean τ μSeg N - piecewiseMean τ μSeg 1) := by
      ext ω; dsimp only [dX]
      rw [sampleDiffMean_meanShiftProcess_eq τ μSeg ε hN2 ω, sampleDiffMean_eq_div _ hN2,
        div_eq_inv_mul]
      simp [smul_eq_mul]
    rw [hfun]
    exact (((hε.memLp (N : ℤ)).sub (hε.memLp 1)).const_mul _).add (memLp_const _)
  have hpt : ∀ ω, |sampleDiffCov (fun t ↦ meanShiftProcess τ μSeg ε t ω) N h -
      errorDiffSampleCov (fun t ↦ ε t ω) N h| ≤ maj ω := fun ω ↦ by
    rw [sampleDiffCov_def, errorDiffSampleCov_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr hNpos)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ ↦ ?_)) (inv_nonneg.mpr hNpos.le)
    rw [diffSeries_meanShiftProcess_eq τ μSeg ε t ω,
      diffSeries_meanShiftProcess_eq τ μSeg ε (t + (h : ℤ)) ω,
      diffSeries_eval_eq ε t ω, diffSeries_eval_eq ε (t + (h : ℤ)) ω]
    set u₁ := diffSeries ε t ω
    set u₂ := diffSeries ε (t + (h : ℤ)) ω
    set c₁ := δ t
    set c₂ := δ (t + (h : ℤ))
    set mX := dX ω
    have hid : (u₁ + c₁ - mX) * (u₂ + c₂ - mX) - u₁ * u₂ =
        (c₁ * u₂ + u₁ * c₂) + c₁ * c₂ - mX * u₁ - mX * u₂ - mX * (c₁ + c₂) + mX ^ 2 := by ring
    rw [hid]
    have t1 := abs_add_le ((c₁ * u₂ + u₁ * c₂) + c₁ * c₂ - mX * u₁ - mX * u₂ - mX * (c₁ + c₂))
      (mX ^ 2)
    have t2 := abs_sub ((c₁ * u₂ + u₁ * c₂) + c₁ * c₂ - mX * u₁ - mX * u₂) (mX * (c₁ + c₂))
    have t3 := abs_sub ((c₁ * u₂ + u₁ * c₂) + c₁ * c₂ - mX * u₁) (mX * u₂)
    have t4 := abs_sub ((c₁ * u₂ + u₁ * c₂) + c₁ * c₂) (mX * u₁)
    have t5 := abs_add_le (c₁ * u₂ + u₁ * c₂) (c₁ * c₂)
    have t6 := abs_add_le (c₁ * u₂) (u₁ * c₂)
    rw [abs_of_nonneg (sq_nonneg mX)] at t1
    rw [abs_mul] at t2 t3 t4
    rw [abs_mul, abs_mul] at t6
    rw [mul_comm |u₁| |c₂|] at t6
    have habs_add : |c₁ + c₂| ≤ |c₁| + |c₂| := abs_add_le _ _
    nlinarith [abs_nonneg mX]
  have hint_term : ∀ t ∈ I, Integrable (fun ω ↦
      |δ t| * |diffSeries ε (t + (h : ℤ)) ω| +
      |δ (t + (h : ℤ))| * |diffSeries ε t ω| +
      |δ t * δ (t + (h : ℤ))| +
      |dX ω| * |diffSeries ε t ω| +
      |dX ω| * |diffSeries ε (t + (h : ℤ)) ω| +
      |dX ω| * (|δ t| + |δ (t + (h : ℤ))|) +
      (dX ω) ^ 2) μ := fun t _ ↦
    (((((((((hd.memLp (t + (h : ℤ))).integrable one_le_two).abs.const_mul _).add
      (((hd.memLp t).integrable one_le_two).abs.const_mul _)).add
      (integrable_const _)).add
      (hdX_mem.abs.integrable_mul (hd.memLp t).abs)).add
      (hdX_mem.abs.integrable_mul (hd.memLp (t + (h : ℤ))).abs)).add
      ((hdX_mem.integrable one_le_two).abs.mul_const _)).add
      hdX_mem.integrable_sq)
  have hmono := integral_mono (integrable_sampleDiffCov_sub_errorDiffSampleCov hε τ μSeg hN2 h).abs
    ((integrable_finsetSum I hint_term).const_mul (N : ℝ)⁻¹) hpt
  have hint_maj : ∫ ω, maj ω ∂μ =
      (N : ℝ)⁻¹ * ∑ t ∈ I,
        (|δ t| * ∫ ω, |diffSeries ε (t + (h : ℤ)) ω| ∂μ +
         |δ (t + (h : ℤ))| * ∫ ω, |diffSeries ε t ω| ∂μ +
         |δ t * δ (t + (h : ℤ))| +
         ∫ ω, |dX ω| * |diffSeries ε t ω| ∂μ +
         ∫ ω, |dX ω| * |diffSeries ε (t + (h : ℤ)) ω| ∂μ +
         (∫ ω, |dX ω| ∂μ) * (|δ t| + |δ (t + (h : ℤ))|) +
         ∫ ω, (dX ω) ^ 2 ∂μ) := by
    dsimp only [maj]
    rw [integral_const_mul, integral_finsetSum I hint_term]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h1 := ((hd.memLp (t + (h : ℤ))).integrable one_le_two).abs.const_mul (|δ t|)
    have h2 := ((hd.memLp t).integrable one_le_two).abs.const_mul (|δ (t + (h : ℤ))|)
    have h3 : Integrable (fun _ : Ω ↦ |δ t * δ (t + (h : ℤ))|) μ := integrable_const _
    have h4 := hdX_mem.abs.integrable_mul (hd.memLp t).abs
    have h5 := hdX_mem.abs.integrable_mul (hd.memLp (t + (h : ℤ))).abs
    have h6 := (hdX_mem.integrable one_le_two).abs.mul_const (|δ t| + |δ (t + (h : ℤ))|)
    have h7 := hdX_mem.integrable_sq
    have hadd1 := integral_add (((((h1.add h2).add h3).add h4).add h5).add h6) h7
    have hadd2 := integral_add ((((h1.add h2).add h3).add h4).add h5) h6
    have hadd3 := integral_add (((h1.add h2).add h3).add h4) h5
    have hadd4 := integral_add ((h1.add h2).add h3) h4
    have hadd5 := integral_add (h1.add h2) h3
    have hadd6 := integral_add h1 h2
    simp only [Pi.add_apply, Pi.mul_apply, Pi.abs_apply, integral_const_mul, integral_mul_const,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd1 hadd2 hadd3 hadd4 hadd5 hadd6
    linarith
  rw [hint_maj] at hmono
  set γE := autocovariance ε μ 0
  set γD := autocovariance (diffSeries ε) μ 0
  have hγE_nn : 0 ≤ γE := autocovariance_zero_nonneg ε μ
  have hγD_nn : 0 ≤ γD := autocovariance_zero_nonneg (diffSeries ε) μ
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_le_m1 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have h2N : (2 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN2
  let Ccross := 16 * γE + 4 * B ^ 2 + (1 / 2) * γD
  have hCcross_nn : 0 ≤ Ccross := by positivity
  have hdX_L1_le : ∫ ω, |dX ω| ∂μ ≤ 4 * Real.sqrt γE + 2 * B := by
    calc ∫ ω, |dX ω| ∂μ
        ≤ (2 * Real.sqrt γE + (m : ℝ) * B) / ((N : ℝ) - 1) :=
          integral_abs_sampleDiffMean_le hε hτ hB hjump hN2
      _ ≤ (2 * Real.sqrt γE + (N : ℝ) * B) / ((N : ℝ) - 1) := by gcongr
      _ ≤ 4 * Real.sqrt γE + 2 * B := by
          rw [div_le_iff₀ hN1_pos]; nlinarith [Real.sqrt_nonneg γE]
  have hdX_L2_le : ∫ ω, (dX ω) ^ 2 ∂μ ≤ (32 * γE + 8 * B ^ 2) * (((m : ℝ) + 1) / (N : ℝ)) := by
    have hsq_ge : (N : ℝ) ^ 2 ≤ 4 * ((N : ℝ) - 1) ^ 2 := by nlinarith
    have hm_sq : (m : ℝ) ^ 2 ≤ (N : ℝ) * ((m : ℝ) + 1) := by
      have hmN_r : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hmN
      nlinarith
    calc ∫ ω, (dX ω) ^ 2 ∂μ
        ≤ (8 * γE + 2 * (m : ℝ) ^ 2 * B ^ 2) / ((N : ℝ) - 1) ^ 2 :=
          integral_sq_sampleDiffMean_le hε hτ hB hjump hN2
      _ ≤ (32 * γE + 8 * B ^ 2) * (((m : ℝ) + 1) / (N : ℝ)) := by
          rw [div_le_iff₀ (sq_pos_of_pos hN1_pos)]
          have hrew : (32 * γE + 8 * B ^ 2) * (((m : ℝ) + 1) / (N : ℝ)) * ((N : ℝ) - 1) ^ 2 =
              (8 * γE * ((m : ℝ) + 1) + 2 * B ^ 2 * ((m : ℝ) + 1)) *
                (4 * ((N : ℝ) - 1) ^ 2 / (N : ℝ)) := by ring
          rw [hrew]
          have hratio : (N : ℝ) ≤ 4 * ((N : ℝ) - 1) ^ 2 / (N : ℝ) := by
            rw [le_div_iff₀ hNpos]; nlinarith
          have h1N : (1 : ℝ) ≤ (N : ℝ) := by linarith
          have hprod_nn : 0 ≤ 8 * γE * ((m : ℝ) + 1) := by positivity
          have hrew2 : (8 * γE * ((m : ℝ) + 1) + 2 * B ^ 2 * ((m : ℝ) + 1)) * (N : ℝ) =
              8 * γE * ((m : ℝ) + 1) * (N : ℝ) + 2 * B ^ 2 * ((N : ℝ) * ((m : ℝ) + 1)) := by
            ring
          calc 8 * γE + 2 * (m : ℝ) ^ 2 * B ^ 2
              ≤ 8 * γE * ((m : ℝ) + 1) + 2 * B ^ 2 * ((N : ℝ) * ((m : ℝ) + 1)) := by
                nlinarith [sq_nonneg B]
            _ ≤ (8 * γE * ((m : ℝ) + 1) + 2 * B ^ 2 * ((m : ℝ) + 1)) * (N : ℝ) := by
                rw [hrew2]; nlinarith
            _ ≤ (8 * γE * ((m : ℝ) + 1) + 2 * B ^ 2 * ((m : ℝ) + 1)) *
                  (4 * ((N : ℝ) - 1) ^ 2 / (N : ℝ)) :=
                mul_le_mul_of_nonneg_left hratio (by positivity [sq_nonneg B])
  have hsum_bound : ∑ t ∈ I,
      (|δ t| * ∫ ω, |diffSeries ε (t + (h : ℤ)) ω| ∂μ +
       |δ (t + (h : ℤ))| * ∫ ω, |diffSeries ε t ω| ∂μ +
       |δ t * δ (t + (h : ℤ))| +
       ∫ ω, |dX ω| * |diffSeries ε t ω| ∂μ +
       ∫ ω, |dX ω| * |diffSeries ε (t + (h : ℤ)) ω| ∂μ +
       (∫ ω, |dX ω| ∂μ) * (|δ t| + |δ (t + (h : ℤ))|) +
       ∫ ω, (dX ω) ^ 2 ∂μ) ≤
      (∑ t ∈ I, |δ t|) * Real.sqrt γD +
      (∑ t ∈ I, |δ (t + (h : ℤ))|) * Real.sqrt γD +
      (∑ t ∈ I, |δ t|) * B +
      (I.card : ℝ) * (2 * (Ccross * (((m : ℝ) + 1) / (N : ℝ)))) +
      (4 * Real.sqrt γE + 2 * B) * ((∑ t ∈ I, |δ t|) + ∑ t ∈ I, |δ (t + (h : ℤ))|) +
      (I.card : ℝ) * ((32 * γE + 8 * B ^ 2) * (((m : ℝ) + 1) / (N : ℝ))) := by
    simp only [Finset.sum_add_distrib]
    have hb1 : ∑ t ∈ I, |δ t| * ∫ ω, |diffSeries ε (t + (h : ℤ)) ω| ∂μ ≤
        (∑ t ∈ I, |δ t|) * Real.sqrt γD := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
        (integral_abs_diffSeries_le_sqrt_autocovariance_zero hε _) (abs_nonneg _)
    have hb2 : ∑ t ∈ I, |δ (t + (h : ℤ))| * ∫ ω, |diffSeries ε t ω| ∂μ ≤
        (∑ t ∈ I, |δ (t + (h : ℤ))|) * Real.sqrt γD := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
        (integral_abs_diffSeries_le_sqrt_autocovariance_zero hε _) (abs_nonneg _)
    have hb3 : ∑ t ∈ I, |δ t * δ (t + (h : ℤ))| ≤ (∑ t ∈ I, |δ t|) * B := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_changepointJump_le hτ hB hjump (by have := (Finset.mem_Icc.mp ht).1; omega))
        (abs_nonneg _)
    have hb4 : ∑ t ∈ I, ∫ ω, |dX ω| * |diffSeries ε t ω| ∂μ ≤
        (I.card : ℝ) * (Ccross * (((m : ℝ) + 1) / (N : ℝ))) := by
      calc ∑ t ∈ I, ∫ ω, |dX ω| * |diffSeries ε t ω| ∂μ
          ≤ ∑ _ ∈ I, (Ccross * (((m : ℝ) + 1) / (N : ℝ))) :=
            Finset.sum_le_sum fun t _ ↦
              integral_abs_sampleDiffMean_mul_abs_diffSeries_le hε hτ hB hjump hN2 t
        _ = (I.card : ℝ) * (Ccross * (((m : ℝ) + 1) / (N : ℝ))) := by simp
    have hb5 : ∑ t ∈ I, ∫ ω, |dX ω| * |diffSeries ε (t + (h : ℤ)) ω| ∂μ ≤
        (I.card : ℝ) * (Ccross * (((m : ℝ) + 1) / (N : ℝ))) := by
      calc ∑ t ∈ I, ∫ ω, |dX ω| * |diffSeries ε (t + (h : ℤ)) ω| ∂μ
          ≤ ∑ _ ∈ I, (Ccross * (((m : ℝ) + 1) / (N : ℝ))) :=
            Finset.sum_le_sum fun t _ ↦
              integral_abs_sampleDiffMean_mul_abs_diffSeries_le hε hτ hB hjump hN2 (t + (h : ℤ))
        _ = (I.card : ℝ) * (Ccross * (((m : ℝ) + 1) / (N : ℝ))) := by simp
    have hb6 : ∑ t ∈ I, (∫ ω, |dX ω| ∂μ) * (|δ t| + |δ (t + (h : ℤ))|) ≤
        (4 * Real.sqrt γE + 2 * B) * ((∑ t ∈ I, |δ t|) + ∑ t ∈ I, |δ (t + (h : ℤ))|) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_right hdX_L1_le
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hb7 : ∑ _ ∈ I, ∫ ω, (dX ω) ^ 2 ∂μ ≤
        (I.card : ℝ) * ((32 * γE + 8 * B ^ 2) * (((m : ℝ) + 1) / (N : ℝ))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hdX_L2_le (Nat.cast_nonneg _)
    linarith
  have hsum_δ1 : ∑ t ∈ I, |δ t| ≤ (m : ℝ) * B :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      fun _ _ _ ↦ abs_nonneg _).trans (sum_abs_changepointJump_le hτ hB hjump N)
  have hsum_δ2 : ∑ t ∈ I, |δ (t + (h : ℤ))| ≤ (m : ℝ) * B :=
    sum_Icc_abs_changepointJump_shift_le hτ hB hjump N h
  have hcardI : (I.card : ℝ) ≤ (N : ℝ) := card_Icc_two_sub_le N h
  refine hmono.trans ?_
  calc (N : ℝ)⁻¹ * ∑ t ∈ I,
        (|δ t| * ∫ ω, |diffSeries ε (t + (h : ℤ)) ω| ∂μ +
         |δ (t + (h : ℤ))| * ∫ ω, |diffSeries ε t ω| ∂μ +
         |δ t * δ (t + (h : ℤ))| +
         ∫ ω, |dX ω| * |diffSeries ε t ω| ∂μ +
         ∫ ω, |dX ω| * |diffSeries ε (t + (h : ℤ)) ω| ∂μ +
         (∫ ω, |dX ω| ∂μ) * (|δ t| + |δ (t + (h : ℤ))|) +
         ∫ ω, (dX ω) ^ 2 ∂μ)
      ≤ (N : ℝ)⁻¹ *
          (((m : ℝ) * B) * Real.sqrt γD + ((m : ℝ) * B) * Real.sqrt γD + ((m : ℝ) * B) * B +
           (N : ℝ) * (2 * (Ccross * (((m : ℝ) + 1) / (N : ℝ)))) +
           (4 * Real.sqrt γE + 2 * B) * ((m : ℝ) * B + (m : ℝ) * B) +
           (N : ℝ) * ((32 * γE + 8 * B ^ 2) * (((m : ℝ) + 1) / (N : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left (hsum_bound.trans ?_) (inv_nonneg.mpr hNpos.le)
        gcongr
    _ ≤ changepointCovErrorConst γE γD B * (((m : ℝ) + 1) / (N : ℝ)) := by
        have hcancel1 : (N : ℝ)⁻¹ * ((N : ℝ) * (2 * (Ccross * (((m : ℝ) + 1) / (N : ℝ))))) =
            2 * Ccross * (((m : ℝ) + 1) / (N : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]; ring
        have hcancel2 : (N : ℝ)⁻¹ * ((N : ℝ) * ((32 * γE + 8 * B ^ 2) *
            (((m : ℝ) + 1) / (N : ℝ)))) =
            (32 * γE + 8 * B ^ 2) * (((m : ℝ) + 1) / (N : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hNpos.ne', one_mul]
        have hrest : (N : ℝ)⁻¹ *
            (((m : ℝ) * B) * Real.sqrt γD + ((m : ℝ) * B) * Real.sqrt γD + ((m : ℝ) * B) * B +
              (4 * Real.sqrt γE + 2 * B) * ((m : ℝ) * B + (m : ℝ) * B)) ≤
            (2 * B * Real.sqrt γD + B ^ 2 + 8 * B * Real.sqrt γE + 4 * B ^ 2) *
              (((m : ℝ) + 1) / (N : ℝ)) := by
          have hlin : ((m : ℝ) * B) * Real.sqrt γD + ((m : ℝ) * B) * Real.sqrt γD +
              ((m : ℝ) * B) * B + (4 * Real.sqrt γE + 2 * B) * ((m : ℝ) * B + (m : ℝ) * B) =
              (2 * B * Real.sqrt γD + B ^ 2 + 8 * B * Real.sqrt γE + 4 * B ^ 2) * (m : ℝ) := by
            ring
          rw [hlin, mul_comm (N : ℝ)⁻¹, mul_assoc, ← div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_
            (by positivity [Real.sqrt_nonneg γD, Real.sqrt_nonneg γE])
          exact div_le_div_of_nonneg_right hm_le_m1 hNpos.le
        rw [changepointCovErrorConst_def]
        dsimp only [Ccross] at hcancel1 ⊢
        linarith [hcancel1, hcancel2, hrest]

/-- Asymptotic negligibility in probability $\hat{\gamma}_d(h) - \tilde{\gamma}_d(h) \to 0$
when $m(N) / N \to 0$ as $N \to \infty$. -/
theorem tendstoInMeasure_sampleDiffCov_sub_errorDiffSampleCov_of_div_nat {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ}
    {μSeg : ∀ N, Fin (m N + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ N, StrictMono (τ N))
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0)) (h : ℕ) :
    TendstoInMeasure μ
      (fun N ω ↦ sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h -
        errorDiffSampleCov (fun t ↦ ε t ω) N h) atTop 0 := by
  let C := changepointCovErrorConst (autocovariance ε μ 0) (autocovariance (diffSeries ε) μ 0) B
  refine tendstoInMeasure_zero_of_tendsto_integral_abs_le
    (b := fun N : ℕ ↦ C * ((m N : ℝ) / (N : ℝ) + ((N : ℝ))⁻¹)) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (h + 2)] with N hN
    exact integrable_sampleDiffCov_sub_errorDiffSampleCov hε (τ N) (μSeg N) (by omega) h
  · filter_upwards [eventually_ge_atTop (h + 2), hm_le] with N hN hmN
    have hbd := integral_abs_sampleDiffCov_sub_errorDiffSampleCov_le hε (hτ N) hB (hjump N)
      le_rfl hN hmN
    have hsplit : ((m N : ℝ) + 1) / (N : ℝ) = (m N : ℝ) / (N : ℝ) + ((N : ℝ))⁻¹ := by
      rw [add_div, one_div]
    rwa [hsplit] at hbd
  · have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [add_zero, mul_zero] using (hm_div.add hinv).const_mul C

/-- Asymptotic negligibility in probability $\sqrt{N}(\hat{\gamma}_d(h) - \tilde{\gamma}_d(h))
\to 0$ under the repaired rate assumption $m(N) / \sqrt{N} \to 0$ (Assumption A.2). -/
theorem tendstoInMeasure_sqrt_mul_sampleDiffCov_sub_errorDiffSampleCov {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ}
    {μSeg : ∀ N, Fin (m N + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ N, StrictMono (τ N))
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_sqrt : Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0)) (h : ℕ) :
    TendstoInMeasure μ
      (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) *
        (sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h -
          errorDiffSampleCov (fun t ↦ ε t ω) N h)) atTop 0 := by
  let C := changepointCovErrorConst (autocovariance ε μ 0) (autocovariance (diffSeries ε) μ 0) B
  refine tendstoInMeasure_zero_of_tendsto_integral_abs_le
    (b := fun N : ℕ ↦ C * ((m N : ℝ) / Real.sqrt (N : ℝ) + (Real.sqrt (N : ℝ))⁻¹)) ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (h + 2)] with N hN
    exact (integrable_sampleDiffCov_sub_errorDiffSampleCov hε (τ N) (μSeg N) (by omega) h).const_mul
      _
  · filter_upwards [eventually_ge_atTop (h + 2), hm_le] with N hN hmN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hbd := integral_abs_sampleDiffCov_sub_errorDiffSampleCov_le hε (hτ N) hB (hjump N)
      le_rfl hN hmN
    have hlin : ∫ ω, |Real.sqrt (N : ℝ) *
        (sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h -
          errorDiffSampleCov (fun t ↦ ε t ω) N h)| ∂μ =
        Real.sqrt (N : ℝ) * ∫ ω,
          |sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h -
            errorDiffSampleCov (fun t ↦ ε t ω) N h| ∂μ := by
      simp_rw [abs_mul, abs_of_pos hsqrt_pos]
      exact integral_const_mul _ _
    rw [hlin]
    have hrat : Real.sqrt (N : ℝ) * (((m N : ℝ) + 1) / (N : ℝ)) =
        (m N : ℝ) / Real.sqrt (N : ℝ) + (Real.sqrt (N : ℝ))⁻¹ := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      calc Real.sqrt (N : ℝ) * (((m N : ℝ) + 1) / (N : ℝ))
          = (Real.sqrt (N : ℝ) * ((m N : ℝ) + 1)) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
            rw [mul_div_assoc', hsq]
        _ = ((m N : ℝ) + 1) / Real.sqrt (N : ℝ) := mul_div_mul_left _ _ hsqrt_pos.ne'
        _ = (m N : ℝ) / Real.sqrt (N : ℝ) + (Real.sqrt (N : ℝ))⁻¹ := by rw [add_div, one_div]
    calc Real.sqrt (N : ℝ) * ∫ ω,
          |sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h -
            errorDiffSampleCov (fun t ↦ ε t ω) N h| ∂μ
        ≤ Real.sqrt (N : ℝ) * (C * (((m N : ℝ) + 1) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hbd hsqrt_pos.le
      _ = C * ((m N : ℝ) / Real.sqrt (N : ℝ) + (Real.sqrt (N : ℝ))⁻¹) := by
          rw [← mul_assoc, mul_comm (Real.sqrt (N : ℝ)) C, mul_assoc, hrat]
  · have hinv_sqrt : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa only [add_zero, mul_zero] using (hm_sqrt.add hinv_sqrt).const_mul C

end AutocovarianceDifferenceNegligibility

/-! ### 5. Weak Consistency of $\hat{\rho}_d(h)$, $\hat{\boldsymbol{\phi}}_N$, and Repaired
$\hat{\sigma}^2_N$ -/

section EstimatorConsistency

private lemma tendstoInMeasure_sampleDiffCov_of_errorConv {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ}
    {μSeg : ∀ N, Fin (m N + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ N, StrictMono (τ N))
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0)) {h : ℕ}
    (herr : TendstoInMeasure μ (fun N ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ))) :
    TendstoInMeasure μ
      (fun N ω ↦ sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ)) := by
  have hsub := tendstoInMeasure_sampleDiffCov_sub_errorDiffSampleCov_of_div_nat
    hε hB hτ hjump hm_le hm_div h
  have hadd := tendstoInMeasure_const_add hsub herr
  have hfun : (fun N ω ↦
      (sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h -
        errorDiffSampleCov (fun t ↦ ε t ω) N h) +
      errorDiffSampleCov (fun t ↦ ε t ω) N h) =
      fun N ω ↦ sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h := by
    ext N ω; ring
  rw [hfun] at hadd
  convert hadd using 1
  ext _; exact (zero_add _).symm

/-- Weak consistency $\hat{\rho}_d(h) \to \rho_d(h)$ in probability for all lags $h \le p$
under $m(N) / N \to 0$. -/
theorem tendstoInMeasure_sampleDiffCorr {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ}
    {μSeg : ∀ N, Fin (m N + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ N, StrictMono (τ N))
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0)) {p : ℕ}
    (herr_conv : ∀ h ≤ p, TendstoInMeasure μ (fun N ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h)
      atTop (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ)))
    (hg0 : 0 < autocovariance (diffSeries ε) μ 0) {h : ℕ} (hh : h ≤ p) :
    TendstoInMeasure μ
      (fun N ω ↦ sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ) / autocovariance (diffSeries ε) μ 0) := by
  have hcov_h := tendstoInMeasure_sampleDiffCov_of_errorConv hε hB hτ hjump hm_le hm_div
    (herr_conv h hh)
  have hcov_0 : TendstoInMeasure μ
      (fun N ω ↦ sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N 0) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ 0) :=
    tendstoInMeasure_sampleDiffCov_of_errorConv hε hB hτ hjump hm_le hm_div
      (herr_conv 0 (Nat.zero_le p))
  simp only [sampleDiffCorr_def]
  exact tendstoInMeasure_const_div hg0.ne' hcov_h hcov_0

private lemma tendstoInMeasure_sampleDiffCorrInt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ}
    {μSeg : ∀ N, Fin (m N + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ N, StrictMono (τ N))
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0)) {p : ℕ}
    (herr_conv : ∀ h ≤ p, TendstoInMeasure μ (fun N ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h)
      atTop (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ)))
    (hg0 : 0 < autocovariance (diffSeries ε) μ 0) (h : ℤ) (hh : h.natAbs ≤ p) :
    TendstoInMeasure μ
      (fun N ω ↦ sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0) := by
  have hd := isWeaklyStationary_diffSeries hε
  by_cases h0 : h = 0
  · subst h0
    rw [div_self hg0.ne', tendstoInMeasure_iff_measureReal_dist]
    intro ε' hε'
    refine tendsto_const_nhds.congr fun _ ↦ ?_
    simp [not_le_of_gt hε']
  · have hlim := tendstoInMeasure_sampleDiffCorr hε hB hτ hjump hm_le hm_div herr_conv hg0 hh
    have hautocov_abs : autocovariance (diffSeries ε) μ (h.natAbs : ℤ) =
        autocovariance (diffSeries ε) μ h := by
      rcases Int.natAbs_eq h with hpos | hneg
      · exact congrArg (autocovariance (diffSeries ε) μ) hpos.symm
      · rw [hneg, hd.autocovariance_neg (h.natAbs : ℤ)]
        simp [Int.natAbs_neg]
    have hfun :
        (fun N ω ↦ sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h) =
        fun N ω ↦ sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h.natAbs := by
      ext N ω; simp [sampleDiffCorrInt_def, h0]
    rw [hfun, ← hautocov_abs]
    exact hlim

/-- Weak consistency $\hat{\boldsymbol{\phi}}_N \to \boldsymbol{\phi}$ entrywise in
probability for the Yule–Walker difference estimator under $m(N) / N \to 0$. -/
theorem tendstoInMeasure_yuleWalkerDiffEstimator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ}
    {μSeg : ∀ N, Fin (m N + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ N, StrictMono (τ N))
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0))
    {p : ℕ} (ϕ : Fin p → ℝ)
    (herr_conv : ∀ h ≤ p, TendstoInMeasure μ (fun N ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h)
      atTop (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ)))
    (hg0 : 0 < autocovariance (diffSeries ε) μ 0)
    (hpos : (Matrix.toeplitz p
      (fun h : ℤ ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0)).PosDef)
    (hϕ : (yuleWalkerDiffMatrix p
      (fun h : ℤ ↦
        autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0)).mulVec ϕ =
      yuleWalkerDiffRhs p
        (fun h : ℤ ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0))
    (j : Fin p) :
    TendstoInMeasure μ
      (fun N ω ↦ yuleWalkerDiffEstimator p (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N j)
      atTop (fun _ ↦ ϕ j) := by
  have hd := isWeaklyStationary_diffSeries hε
  let rd : ℤ → ℝ := fun h ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0
  have hrd0 : rd 0 = 1 := div_self hg0.ne'
  have hrd_neg : ∀ h : ℤ, rd (-h) = rd h := fun h ↦ by
    dsimp only [rd]; rw [hd.autocovariance_neg h]
  have hdet : IsUnit (yuleWalkerDiffMatrix p rd).det :=
    isUnit_det_yuleWalkerDiffMatrix_of_posDef_toeplitz p hrd0 hrd_neg hpos
  have hϕ_eq : (yuleWalkerDiffMatrix p rd)⁻¹.mulVec (yuleWalkerDiffRhs p rd) = ϕ :=
    inv_mulVec_yuleWalkerDiffRhs_eq hdet hϕ
  have hM_entry : ∀ r c : Fin p,
      TendstoInMeasure μ
        (fun N ω ↦ yuleWalkerDiffMatrix p
          (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) r c)
        atTop (fun _ ↦ yuleWalkerDiffMatrix p rd r c) := by
    intro r c
    by_cases hr : r.1 = 0
    · by_cases hc : c.1 = 0
      · have hfun : (fun N ω ↦ yuleWalkerDiffMatrix p
            (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) r c) =
            fun _ _ ↦ (1 / 2 : ℝ) := by
          ext N ω; exact yuleWalkerDiffMatrix_zero_zero _ r c hr hc
        rw [hfun, yuleWalkerDiffMatrix_zero_zero rd r c hr hc,
          tendstoInMeasure_iff_measureReal_dist]
        intro ε' hε'
        refine tendsto_const_nhds.congr fun _ ↦ ?_
        simp [not_le.mpr hε']
      · have hfun : (fun N ω ↦ yuleWalkerDiffMatrix p
            (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) r c) =
            fun N ω ↦ -(1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1),
              sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (l : ℤ)) := by
          ext N ω; exact yuleWalkerDiffMatrix_zero_succ _ r c hr hc
        rw [hfun, yuleWalkerDiffMatrix_zero_succ rd r c hr hc]
        have hhalf : TendstoInMeasure μ (fun (_ : ℕ) (_ : Ω) ↦ (1 / 2 : ℝ))
            atTop (fun _ ↦ (1 / 2 : ℝ)) := by
          rw [tendstoInMeasure_iff_measureReal_dist]
          intro ε' hε'
          refine tendsto_const_nhds.congr fun _ ↦ ?_
          simp [not_le.mpr hε']
        have hinner := tendstoInMeasure_const_add hhalf
          (tendstoInMeasure_const_finset_sum (Finset.Icc 1 (c.1 - 1)) fun l hl ↦
            tendstoInMeasure_sampleDiffCorrInt hε hB hτ hjump hm_le hm_div herr_conv hg0
              (l : ℤ) (by have := (Finset.mem_Icc.mp hl).2; have := c.isLt; omega))
        rw [tendstoInMeasure_iff_measureReal_dist] at hinner ⊢
        intro ε' hε'
        refine (hinner ε' hε').congr fun N ↦ ?_
        congr 1; ext ω
        simp only [Set.mem_ofPred_eq, Real.dist_eq]
        rw [show -(1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1),
            sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (l : ℤ)) -
            -(1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd (l : ℤ)) =
            -((1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1),
              sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (l : ℤ)) -
              (1 / 2 + ∑ l ∈ Finset.Icc 1 (c.1 - 1), rd (l : ℤ))) by ring, abs_neg]
    · have hfun : (fun N ω ↦ yuleWalkerDiffMatrix p
          (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) r c) =
          fun N ω ↦ sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N
            ((r : ℤ) - (c : ℤ)) := by
        ext N ω; exact yuleWalkerDiffMatrix_succ_apply _ r c hr
      rw [hfun, yuleWalkerDiffMatrix_succ_apply rd r c hr]
      exact tendstoInMeasure_sampleDiffCorrInt hε hB hτ hjump hm_le hm_div herr_conv hg0
        ((r : ℤ) - (c : ℤ)) (by have := r.isLt; have := c.isLt; omega)
  have hMinv_entry := tendstoInMeasure_matrix_inv_entry hdet hM_entry
  have hrhs_entry : ∀ c : Fin p,
      TendstoInMeasure μ
        (fun N ω ↦ yuleWalkerDiffRhs p
          (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) c)
        atTop (fun _ ↦ yuleWalkerDiffRhs p rd c) := by
    intro c
    by_cases hc : c.1 = 0
    · have hfun : (fun N ω ↦ yuleWalkerDiffRhs p
          (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) c) =
          fun N ω ↦
            sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N 1 + 1 / 2 := by
        ext N ω; exact yuleWalkerDiffRhs_zero _ c hc
      rw [hfun, yuleWalkerDiffRhs_zero rd c hc]
      refine tendstoInMeasure_const_add
        (tendstoInMeasure_sampleDiffCorrInt hε hB hτ hjump hm_le hm_div herr_conv hg0
          1 (by have := c.isLt; omega)) ?_
      rw [tendstoInMeasure_iff_measureReal_dist]
      intro ε' hε'
      refine tendsto_const_nhds.congr fun _ ↦ ?_
      simp [not_le.mpr hε']
    · have hfun : (fun N ω ↦ yuleWalkerDiffRhs p
          (sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) c) =
          fun N ω ↦ sampleDiffCorrInt (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N
            ((c.1 : ℤ) + 1) := by
        ext N ω; exact yuleWalkerDiffRhs_succ _ c hc
      rw [hfun, yuleWalkerDiffRhs_succ rd c hc]
      exact tendstoInMeasure_sampleDiffCorrInt hε hB hτ hjump hm_le hm_div herr_conv hg0
        ((c.1 : ℤ) + 1) (by have := c.isLt; omega)
  have hlim_vec := tendstoInMeasure_const_finset_sum (Finset.univ : Finset (Fin p)) fun c _ ↦
    tendstoInMeasure_const_mul (hMinv_entry j c) (hrhs_entry c)
  have hgoal_eq : ϕ j =
      ∑ c : Fin p, (yuleWalkerDiffMatrix p rd)⁻¹ j c * yuleWalkerDiffRhs p rd c := by
    rw [← hϕ_eq]; simp [Matrix.mulVec, dotProduct]
  rw [hgoal_eq]
  simpa only [yuleWalkerDiffEstimator_def, Matrix.mulVec, dotProduct] using hlim_vec

/-- Weak consistency $\hat{\sigma}^2_N \to \sigma^2$ in probability for the repaired
innovation-variance estimator under $m(N) / N \to 0$. -/
theorem tendstoInMeasure_repairedSigmaSqEstimator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ}
    {μSeg : ∀ N, Fin (m N + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ N, StrictMono (τ N))
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_le : ∀ᶠ N in atTop, m N ≤ N)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0))
    {p : ℕ} (hp : 1 ≤ p) (ϕ : Fin p → ℝ) (σSq : ℝ)
    (herr_conv : ∀ h ≤ p, TendstoInMeasure μ (fun N ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h)
      atTop (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ)))
    (hg0 : 0 < autocovariance (diffSeries ε) μ 0)
    (hpos : (Matrix.toeplitz p
      (fun h : ℤ ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0)).PosDef)
    (hϕ : (yuleWalkerDiffMatrix p
      (fun h : ℤ ↦
        autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0)).mulVec ϕ =
      yuleWalkerDiffRhs p
        (fun h : ℤ ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0))
    (hσ : σSq = (∑ j : Fin p, ϕ j * autocovariance (diffSeries ε) μ (j.1 : ℤ)) -
      autocovariance (diffSeries ε) μ 1) :
    TendstoInMeasure μ
      (fun N ω ↦ repairedSigmaSqEstimator p
        (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N) atTop (fun _ ↦ σSq) := by
  have hsum := tendstoInMeasure_const_finset_sum (Finset.univ : Finset (Fin p)) fun j _ ↦
    tendstoInMeasure_const_mul
      (tendstoInMeasure_yuleWalkerDiffEstimator hε hB hτ hjump hm_le hm_div ϕ
        herr_conv hg0 hpos hϕ j)
      (tendstoInMeasure_sampleDiffCov_of_errorConv hε hB hτ hjump hm_le hm_div
        (herr_conv j.1 (Nat.le_of_lt j.isLt)))
  have hcov1 : TendstoInMeasure μ
      (fun N ω ↦ sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N 1) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ 1) :=
    tendstoInMeasure_sampleDiffCov_of_errorConv hε hB hτ hjump hm_le hm_div (herr_conv 1 hp)
  have hsub := tendstoInMeasure_const_sub hsum hcov1
  rw [hσ]
  simpa only [repairedSigmaSqEstimator_def] using hsub

end EstimatorConsistency

end Papers.arxiv_2102_10669

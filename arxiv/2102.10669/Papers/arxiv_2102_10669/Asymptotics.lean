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

public import Papers.arxiv_2102_10669.Consistency
public import Papers.arxiv_2102_10669.ErrataCounterexamples
public import PaperLib.Statistics.TimeSeries.SampleAutocorrelationCLT
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Probability.Moments.Variance

/-!
# Repaired Asymptotic Normality for First-Differenced Sample Autocorrelations (Theorem 1)

This module proves the repaired version of Theorem 1 (``) from Section 4 of
Gallagher–Killick–Lund–Shi (`arXiv:2102.10669v2`), establishing multivariate asymptotic normality
$$\sqrt{N}\bigl(\hat{\rho}_d(1) - \rho_d(1), \dots, \hat{\rho}_d(k) - \rho_d(k)\bigr)^\top
\xrightarrow{d} \mathcal{N}_k(\mathbf{0}, \mathbf{J}\mathbf{W}_{k+1}\mathbf{J}^\top)$$
under Assumption A.1 ($|\mu_{k+1} - \mu_k| \le B$) and the repaired changepoint-rate assumption
A.2 ($m(N) / \sqrt{N} \to 0$). It proves the theorem for general $\ell^1$ causal linear processes
(and hence general causal $\mathrm{ARMA}(p, q)$ error processes, matching the Section 4 remark)
and specializes directly to causal $\mathrm{AR}(p)$ errors with $\sigma^2 > 0$. All results
hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_10669.repairedTheorem1Cov`: limiting covariance matrix
  $\mathbf{J}\mathbf{W}_{k+1}\mathbf{J}^\top$ in Theorem 1.
- `Papers.arxiv_2102_10669.repairedTheorem1_causalLinearProcess`: asymptotic normality of
  $(\hat{\rho}_d(1), \dots, \hat{\rho}_d(k))$ for any $\ell^1$ causal linear process with
  $\gamma_d(0) > 0$ under $m(N)/\sqrt{N} \to 0$.
- `Papers.arxiv_2102_10669.repairedTheorem1_causalARMA`: specialization to general causal
  $\mathrm{ARMA}(p, q)$ errors with $\gamma_d(0) > 0$.
- `Papers.arxiv_2102_10669.repairedTheorem1`: exact repaired Theorem 1 for causal
  $\mathrm{AR}(p)$ errors with $\sigma^2 > 0$.

## Source correspondence

Corresponds to `arxiv_temp.tex` (`arXiv:2102.10669v2`, Section 4):
- Lines 268–323 (`` and proof, including the $\mathrm{ARMA}(p,q)$ remark on
  line 272): `repairedTheorem1_causalLinearProcess`, `repairedTheorem1_causalARMA`,
  `repairedTheorem1`.

## Formalization Notes

- Assumption A.2 (line 270) is strengthened from $m(n) = O(\sqrt{n})$ to $m(N)/\sqrt{N} \to 0$ as
  required in lines 312–316 (`erratum_assumption_a2_counterexample` in `ErrataCounterexamples`).
- The $k \times k$ matrix $\mathbf{B}$ (lines 290–300) is replaced by the $(k \times (k+1))$ exact
  Jacobian `repairedTheorem1J` together with the $(k+1) \times (k+1)$ Bartlett autocorrelation
  matrix `bartlettAutocorrCovMatrix (k + 1)` (`erratum_theorem1_jacobian_counterexample`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2102_10669

/-! ### 1. Private Stationarity, Measurability, Rate, and Slutsky Helpers -/

section PrivateHelpers

private lemma iid_isWhiteNoise_asym {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0)
    (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ) :
    IsWhiteNoise Z σSq μ := by
  have hmem2 : ∀ t : ℤ, MemLp (Z t) 2 μ := fun t ↦
    ((hZ_ident t).symm.memLp_snd hZ_mem4).mono_exponent (by norm_num)
  exact ⟨hmem2, fun t ↦ (hZ_ident t).integral_eq.trans hZ_mean,
    fun t ↦ (hZ_ident t).variance_eq.trans hZ_var,
    fun t s hts ↦ (hZ_indep.indepFun hts).covariance_eq_zero (hmem2 t) (hmem2 s)⟩

private lemma autocovariance_pos_and_one_sub_rho_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ)
    (hgd0 : 0 < autocovariance (diffSeries ε) μ 0) :
    0 < autocovariance ε μ 0 ∧
      0 < 1 - autocovariance ε μ 1 / autocovariance ε μ 0 := by
  have hv : 0 ≤ Var[ε 1 + ε 0; μ] := variance_nonneg _ μ
  rw [variance_add (hε.memLp 1) (hε.memLp 0),
    ← hε.autocovariance_zero_eq_variance 1, ← hε.autocovariance_zero_eq_variance 0,
    hε.cov_eq_autocovariance 1 0, sub_zero] at hv
  have hgd0_eq : autocovariance (diffSeries ε) μ 0 =
      2 * autocovariance ε μ 0 - 2 * autocovariance ε μ 1 := by
    rw [autocovariance_diffSeries_eq hε 0, zero_add, zero_sub, hε.autocovariance_neg 1]; ring
  have hge0 : 0 < autocovariance ε μ 0 := by linarith [hgd0_eq, hv, hgd0]
  refine ⟨hge0, ?_⟩
  have hmul : 2 * autocovariance ε μ 0 *
      (1 - autocovariance ε μ 1 / autocovariance ε μ 0) =
      autocovariance (diffSeries ε) μ 0 := by
    rw [hgd0_eq]; field_simp [hge0.ne']
  nlinarith

private lemma sigmaSq_pos_of_autocovariance_causalLinearProcess_pos {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℤ → Ω → ℝ} {σSq : ℝ} (hZ : IsWhiteNoise Z σSq μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    (hγ0 : 0 < autocovariance (causalLinearProcess ψ Z) μ 0) :
    0 < σSq := by
  have hvar_nn : 0 ≤ σSq := by
    rw [← hZ.variance_eq 0]
    exact variance_nonneg _ μ
  have hσ_ne : σSq ≠ 0 := by
    intro h0
    rw [hZ.autocovariance_causalLinearProcess_eq hψ 0, h0, zero_mul] at hγ0
    exact lt_irrefl 0 hγ0
  exact lt_of_le_of_ne hvar_nn hσ_ne.symm

private lemma tendsto_div_nat_of_div_sqrt {m : ℕ → ℕ}
    (hm_sqrt : Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have hinv_sqrt : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hprod : Tendsto (fun N : ℕ ↦
      ((m N : ℝ) / Real.sqrt (N : ℝ)) * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 (0 * 0)) :=
    hm_sqrt.mul hinv_sqrt
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_eq_mul_inv, mul_assoc, ← mul_inv, Real.mul_self_sqrt hNpos.le, div_eq_mul_inv]

private lemma aemeasurable_linearSampleAutocov_asym {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {ψ : ℕ → ℝ} (hψ : Summable (fun k : ℕ ↦ |ψ k|))
    (N h : ℕ) :
    AEMeasurable (fun ω ↦ linearSampleAutocov (causalLinearProcess ψ Z) N h ω) μ := by
  have hws := hZ.isWeaklyStationary_causalLinearProcess hψ
  simp_rw [linearSampleAutocov_def]
  exact (Finset.aemeasurable_fun_sum _ fun t _ ↦
    (hws.memLp t).aestronglyMeasurable.aemeasurable.mul
      (hws.memLp (t + (h : ℤ))).aestronglyMeasurable.aemeasurable).const_mul _

private lemma aemeasurable_sampleDiffCov_meanShift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ)
    (N h : ℕ) :
    AEMeasurable (fun ω ↦
      sampleDiffCov (fun t ↦ meanShiftProcess τ μSeg ε t ω) N h) μ := by
  have hX (t : ℤ) : AEMeasurable (fun ω ↦ meanShiftProcess τ μSeg ε t ω) μ := by
    simp only [meanShiftProcess_apply]
    exact aemeasurable_const.add (hε.memLp t).aestronglyMeasurable.aemeasurable
  have hd (t : ℤ) : AEMeasurable
      (fun ω ↦ diffSeries (fun s ↦ meanShiftProcess τ μSeg ε s ω) t) μ := by
    simp only [diffSeries_apply]
    exact (hX t).sub (hX (t - 1))
  have hmean : AEMeasurable
      (fun ω ↦ sampleDiffMean (fun s ↦ meanShiftProcess τ μSeg ε s ω) N) μ := by
    simp only [sampleDiffMean_def]
    exact (Finset.aemeasurable_fun_sum _ fun t _ ↦ hd t).const_mul _
  simp only [sampleDiffCov_def]
  exact (Finset.aemeasurable_fun_sum _ fun t _ ↦
    ((hd t).sub hmean).mul ((hd (t + (h : ℤ))).sub hmean)).const_mul _

private lemma aemeasurable_sampleDiffCorr_meanShift {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) {m : ℕ} (τ : Fin m → ℕ) (μSeg : Fin (m + 1) → ℝ)
    (N h : ℕ) :
    AEMeasurable (fun ω ↦
      sampleDiffCorr (fun t ↦ meanShiftProcess τ μSeg ε t ω) N h) μ := by
  simp only [sampleDiffCorr_def]
  exact (aemeasurable_sampleDiffCov_meanShift hε τ μSeg N h).div
    (aemeasurable_sampleDiffCov_meanShift hε τ μSeg N 0)

private lemma tendsto_measureReal_abs_ge_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {c : ℝ}
    (hX : TendstoInMeasure μ X atTop (fun _ ↦ c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ μ.real {ω | ε ≤ |X N ω - c|}) atTop (𝓝 0) := by
  have hlim := tendstoInMeasure_iff_measureReal_dist.mp hX ε hε
  refine hlim.congr fun N ↦ ?_
  congr 1

private lemma tendsto_measureReal_abs_ge_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure μ X atTop 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ μ.real {ω | ε ≤ |X N ω|}) atTop (𝓝 0) := by
  simpa only [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs] using
    tendstoInMeasure_iff_measureReal_dist.mp hX ε hε

private lemma tendsto_measureReal_abs_ge_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ}
    (hX : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ.real {ω | ε ≤ |X N ω|}) atTop (𝓝 0))
    (hY : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ.real {ω | ε ≤ |Y N ω|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ μ.real {ω | ε ≤ |X N ω + Y N ω|}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
    (by simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  have hsub : {ω | ε ≤ |X N ω + Y N ω|} ⊆
      {ω | ε / 2 ≤ |X N ω|} ∪ {ω | ε / 2 ≤ |Y N ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    linarith [abs_add_le (X N ω) (Y N ω), hlt.1, hlt.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

private lemma tendsto_measureReal_linearComb3_diff {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A B C : ℕ → Ω → ℝ} {a b c : ℝ}
    (hA : TendstoInMeasure μ A atTop (fun _ ↦ a))
    (hB : TendstoInMeasure μ B atTop (fun _ ↦ b))
    (hC : TendstoInMeasure μ C atTop (fun _ ↦ c)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ μ.real
        {ω | ε ≤ |(2 * A N ω - B N ω - C N ω) - (2 * a - b - c)|}) atTop (𝓝 0) := by
  have h6 : (0 : ℝ) < ε / 6 := div_pos hε (by norm_num)
  have h3 : (0 : ℝ) < ε / 3 := div_pos hε (by norm_num)
  have hsum : Tendsto (fun N ↦
      μ.real {ω | ε / 6 ≤ |A N ω - a|} + μ.real {ω | ε / 3 ≤ |B N ω - b|} +
      μ.real {ω | ε / 3 ≤ |C N ω - c|}) atTop (𝓝 0) := by
    simpa only [add_zero] using ((tendsto_measureReal_abs_ge_of_tendstoInMeasure hA h6).add
      (tendsto_measureReal_abs_ge_of_tendstoInMeasure hB h3)).add
      (tendsto_measureReal_abs_ge_of_tendstoInMeasure hC h3)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum
  have hsub : {ω | ε ≤ |(2 * A N ω - B N ω - C N ω) - (2 * a - b - c)|} ⊆
      ({ω | ε / 6 ≤ |A N ω - a|} ∪ {ω | ε / 3 ≤ |B N ω - b|}) ∪
        {ω | ε / 3 ≤ |C N ω - c|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have hid : (2 * A N ω - B N ω - C N ω) - (2 * a - b - c) =
        2 * (A N ω - a) + (-(B N ω - b)) + (-(C N ω - c)) := by ring
    have htri : |(2 * A N ω - B N ω - C N ω) - (2 * a - b - c)| ≤
        2 * |A N ω - a| + |B N ω - b| + |C N ω - c| := by
      rw [hid]
      calc |2 * (A N ω - a) + -(B N ω - b) + -(C N ω - c)|
          ≤ |2 * (A N ω - a) + -(B N ω - b)| + |-(C N ω - c)| := abs_add_le _ _
        _ ≤ (|2 * (A N ω - a)| + |-(B N ω - b)|) + |-(C N ω - c)| :=
            add_le_add_left (abs_add_le _ _) _
        _ = 2 * |A N ω - a| + |B N ω - b| + |C N ω - c| := by
            rw [abs_mul, abs_neg, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
    linarith [hlt.1.1, hlt.1.2, hlt.2]
  exact (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

private lemma tendsto_measureReal_sqrt_ratio_diff_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {r : ℕ → ℝ} {U V A B C D : ℕ → Ω → ℝ} {b₀ d₀ c₀ : ℝ}
    (hb₀ : b₀ ≠ 0) (hd₀ : d₀ ≠ 0)
    (hG : Tendsto (fun N ↦ μ.real {ω | B N ω = 0 ∨ D N ω = 0 ∨
      U N ω - V N ω ≠ (A N ω - C N ω) / B N ω -
        (C N ω / (B N ω * D N ω)) * (B N ω - D N ω)}) atTop (𝓝 0))
    (hE1 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ μ.real {ω | ε ≤ |r N * (A N ω - C N ω)|}) atTop (𝓝 0))
    (hE2 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N ↦ μ.real {ω | ε ≤ |r N * (B N ω - D N ω)|}) atTop (𝓝 0))
    (hB_lim : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ.real {ω | ε ≤ |B N ω - b₀|}) atTop (𝓝 0))
    (hD_lim : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ.real {ω | ε ≤ |D N ω - d₀|}) atTop (𝓝 0))
    (hC_lim : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ μ.real {ω | ε ≤ |C N ω - c₀|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ μ.real {ω | ε ≤ |r N * (U N ω - V N ω)|}) atTop (𝓝 0) := by
  let δb : ℝ := |b₀| / 2
  let δd : ℝ := |d₀| / 2
  let ε₁ : ℝ := ε * |b₀| / 4
  let ε₂ : ℝ := ε * |b₀| * |d₀| / (8 * (|c₀| + 1))
  have hδb : 0 < δb := half_pos (abs_pos.mpr hb₀)
  have hδd : 0 < δd := half_pos (abs_pos.mpr hd₀)
  have hε₁ : 0 < ε₁ := div_pos (mul_pos hε (abs_pos.mpr hb₀)) (by norm_num)
  have hε₂ : 0 < ε₂ :=
    div_pos (mul_pos (mul_pos hε (abs_pos.mpr hb₀)) (abs_pos.mpr hd₀)) (by positivity)
  have hsum : Tendsto (fun N ↦
      μ.real {ω | B N ω = 0 ∨ D N ω = 0 ∨
        U N ω - V N ω ≠ (A N ω - C N ω) / B N ω -
          (C N ω / (B N ω * D N ω)) * (B N ω - D N ω)} +
      μ.real {ω | δb ≤ |B N ω - b₀|} + μ.real {ω | δd ≤ |D N ω - d₀|} +
      μ.real {ω | 1 ≤ |C N ω - c₀|} +
      μ.real {ω | ε₁ ≤ |r N * (A N ω - C N ω)|} +
      μ.real {ω | ε₂ ≤ |r N * (B N ω - D N ω)|}) atTop (𝓝 0) := by
    simpa using ((((hG.add (hB_lim δb hδb)).add (hD_lim δd hδd)).add
      (hC_lim 1 zero_lt_one)).add (hE1 ε₁ hε₁)).add (hE2 ε₂ hε₂)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum
  have hsub : {ω | ε ≤ |r N * (U N ω - V N ω)|} ⊆
      ({ω | B N ω = 0 ∨ D N ω = 0 ∨
        U N ω - V N ω ≠ (A N ω - C N ω) / B N ω -
          (C N ω / (B N ω * D N ω)) * (B N ω - D N ω)} ∪
       {ω | δb ≤ |B N ω - b₀|} ∪ {ω | δd ≤ |D N ω - d₀|} ∪
       {ω | 1 ≤ |C N ω - c₀|} ∪ {ω | ε₁ ≤ |r N * (A N ω - C N ω)|}) ∪
      {ω | ε₂ ≤ |r N * (B N ω - D N ω)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    rcases hlt with ⟨⟨⟨⟨⟨hbad, hB⟩, hD⟩, hC⟩, h1⟩, h2⟩
    rcases hbad with ⟨hB0, hD0, huv⟩
    have hB_ge : δb ≤ |B N ω| := by
      have htri := (abs_sub_abs_le_abs_sub b₀ (B N ω)).trans_eq (abs_sub_comm b₀ (B N ω))
      dsimp only [δb] at hB ⊢; linarith
    have hD_ge : δd ≤ |D N ω| := by
      have htri := (abs_sub_abs_le_abs_sub d₀ (D N ω)).trans_eq (abs_sub_comm d₀ (D N ω))
      dsimp only [δd] at hD ⊢; linarith
    have hC_le : |C N ω| ≤ |c₀| + 1 := by linarith [abs_sub_abs_le_abs_sub (C N ω) c₀]
    have hrew : r N * (U N ω - V N ω) =
        (r N * (A N ω - C N ω)) / B N ω -
          (C N ω / (B N ω * D N ω)) * (r N * (B N ω - D N ω)) := by
      rw [huv]; ring
    have ht1 : |(r N * (A N ω - C N ω)) / B N ω| < ε / 2 := by
      rw [abs_div, div_lt_iff₀ (abs_pos.mpr hB0)]
      calc |r N * (A N ω - C N ω)|
          < ε * |b₀| / 4 := h1
        _ = (ε / 2) * δb := by dsimp only [δb]; ring
        _ ≤ (ε / 2) * |B N ω| := mul_le_mul_of_nonneg_left hB_ge (by positivity)
    have ht2 : |(C N ω / (B N ω * D N ω)) * (r N * (B N ω - D N ω))| < ε / 2 := by
      have hbd_pos : 0 < |B N ω| * |D N ω| := mul_pos (abs_pos.mpr hB0) (abs_pos.mpr hD0)
      have hc1_pos : 0 < |c₀| + 1 := by positivity
      rw [abs_mul, abs_div, abs_mul, div_mul_eq_mul_div, div_lt_iff₀ hbd_pos]
      calc |C N ω| * |r N * (B N ω - D N ω)|
          ≤ (|c₀| + 1) * |r N * (B N ω - D N ω)| :=
            mul_le_mul_of_nonneg_right hC_le (abs_nonneg _)
        _ < (|c₀| + 1) * (ε * |b₀| * |d₀| / (8 * (|c₀| + 1))) :=
            mul_lt_mul_of_pos_left h2 hc1_pos
        _ = (ε / 2) * (δb * δd) := by
            dsimp only [δb, δd]; field_simp [hc1_pos.ne']; norm_num
        _ ≤ (ε / 2) * (|B N ω| * |D N ω|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hB_ge hD_ge hδd.le (abs_nonneg _)) (by positivity)
    have htri : |r N * (U N ω - V N ω)| ≤
        |(r N * (A N ω - C N ω)) / B N ω| +
          |(C N ω / (B N ω * D N ω)) * (r N * (B N ω - D N ω))| := by
      rw [hrew]; exact abs_sub _ _
    linarith
  exact (measureReal_mono hsub).trans
    (le_trans (measureReal_union_le _ _)
      (add_le_add (le_trans (measureReal_union_le _ _)
        (add_le_add (le_trans (measureReal_union_le _ _)
          (add_le_add (le_trans (measureReal_union_le _ _)
            (add_le_add (measureReal_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl))

end PrivateHelpers

/-! ### 2. Smooth Difference Autocorrelation Mapping and Derivative -/

section DiffAutocorrMapping

private noncomputable def diffAutocorrMap (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun h : Fin k ↦
    let prev : ℝ := if h0 : h.1 = 0 then 1 else x ⟨h.1 - 1, by omega⟩
    (2 * x h.castSucc - prev - x h.succ) / (2 * (1 - x 0))

private lemma diffAutocorrMap_measurable (k : ℕ) :
    Measurable (diffAutocorrMap k) := by
  refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun h ↦ ?_)
  have hp_meas : ∀ j : Fin (k + 1), Measurable (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ x j) :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable
  have hprev : Measurable (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
      if h0 : h.1 = 0 then (1 : ℝ) else x ⟨h.1 - 1, by omega⟩) := by
    by_cases h0 : h.1 = 0
    · simp only [h0, ↓reduceDIte]; exact measurable_const
    · simp only [h0, ↓reduceDIte]; exact hp_meas ⟨h.1 - 1, by omega⟩
  exact (((((hp_meas h.castSucc).const_mul 2).sub hprev).sub (hp_meas h.succ)).div
    ((measurable_const.sub (hp_meas 0)).const_mul 2))

private lemma diffAutocorrMap_apply_eq_repairedTheorem1J {k : ℕ}
    {ρε : ℤ → ℝ} {ρd : ℤ → ℝ} (hρε0 : ρε 0 = 1) (hden : 1 - ρε 1 ≠ 0)
    (hρd : ∀ h : Fin k,
      ρd ((h.1 : ℤ) + 1) =
        (2 * ρε ((h.1 : ℤ) + 1) - ρε (h.1 : ℤ) - ρε ((h.1 : ℤ) + 2)) /
          (2 * (1 - ρε 1))) :
    let θ : EuclideanSpace ℝ (Fin (k + 1)) :=
      WithLp.toLp 2 fun i : Fin (k + 1) ↦ ρε ((i.1 : ℤ) + 1)
    diffAutocorrMap k θ = WithLp.toLp 2 (fun h : Fin k ↦ ρd ((h.1 : ℤ) + 1)) ∧
      HasFDerivAt (diffAutocorrMap k)
        (LinearMap.toContinuousLinearMap
          (repairedTheorem1J k (fun n ↦ ρε (n : ℤ))).toEuclideanLin) θ := by
  intro θ
  have hθ_eval : diffAutocorrMap k θ = WithLp.toLp 2 (fun h : Fin k ↦ ρd ((h.1 : ℤ) + 1)) := by
    ext h
    simp only [diffAutocorrMap, θ, Fin.val_castSucc, Fin.val_succ]
    rw [hρd h]
    by_cases h0 : h.1 = 0
    · simp only [h0, ↓reduceDIte, Fin.val_zero, Nat.cast_zero, zero_add, hρε0]
      norm_num
    · simp only [h0, ↓reduceDIte, Fin.val_zero, Nat.cast_zero, zero_add]
      rw [show (((h.1 - 1 : ℕ) : ℤ) + 1) = (h.1 : ℤ) by omega,
        show (((h.1 + 1 : ℕ) : ℤ) + 1) = (h.1 : ℤ) + 2 by push_cast; ring]
  refine ⟨hθ_eval, ?_⟩
  let J := repairedTheorem1J k (fun n ↦ ρε (n : ℤ))
  have hden2 : 2 * (1 - ρε 1) ≠ 0 := mul_ne_zero two_ne_zero hden
  have hθ0 : θ 0 = ρε 1 := by simp [θ]
  have hdenF : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ 2 * (1 - x 0))
      ((-2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))) θ := by
    have hsub := (hasFDerivAt_const (1 : ℝ) θ).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).hasFDerivAt
    have hmul := hsub.const_mul (2 : ℝ)
    refine hmul.congr_fderiv ?_
    ext u; simp [smul_eq_mul]
  have hinv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦ (2 * (1 - x 0))⁻¹)
      ((2 / (2 * (1 - ρε 1)) ^ 2) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))) θ := by
    have hcomp := (hasDerivAt_inv (show 2 * (1 - θ 0) ≠ 0 by
        rw [hθ0]; exact hden2)).hasFDerivAt.comp θ hdenF
    refine hcomp.congr_fderiv ?_
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, EuclideanSpace.coe_proj, hθ0, smul_eq_mul]
    ring
  have hcoord (h : Fin k) :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
          let prev : ℝ := if h0 : h.1 = 0 then 1 else x ⟨h.1 - 1, by omega⟩
          (2 * x h.castSucc - prev - x h.succ) / (2 * (1 - x 0)))
        ((2 * (1 - ρε 1))⁻¹ •
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) h.castSucc -
            (if h0 : h.1 = 0 then (0 : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)
              else EuclideanSpace.proj (𝕜 := ℝ) ⟨h.1 - 1, by omega⟩) -
            EuclideanSpace.proj (𝕜 := ℝ) h.succ) +
          (2 * ρd ((h.1 : ℤ) + 1) / (2 * (1 - ρε 1))) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))) θ := by
    let prevF : EuclideanSpace ℝ (Fin (k + 1)) → ℝ :=
      fun x ↦ if h0 : h.1 = 0 then 1 else x ⟨h.1 - 1, by omega⟩
    let Dprev : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ :=
      if h0 : h.1 = 0 then 0 else EuclideanSpace.proj (𝕜 := ℝ) ⟨h.1 - 1, by omega⟩
    have hprev : HasFDerivAt prevF Dprev θ := by
      by_cases h0 : h.1 = 0
      · simp only [prevF, Dprev, h0, ↓reduceDIte]; exact hasFDerivAt_const _ _
      · simp only [prevF, Dprev, h0, ↓reduceDIte]
        exact (EuclideanSpace.proj (𝕜 := ℝ) (⟨h.1 - 1, by omega⟩ : Fin (k + 1))).hasFDerivAt
    have hnum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
          2 * x h.castSucc - prevF x - x h.succ)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) h.castSucc - Dprev -
          EuclideanSpace.proj (𝕜 := ℝ) h.succ) θ :=
      (((EuclideanSpace.proj (𝕜 := ℝ) h.castSucc).hasFDerivAt.const_mul 2).sub hprev).sub
        (EuclideanSpace.proj (𝕜 := ℝ) h.succ).hasFDerivAt
    have hmul := hnum.mul hinv
    have hdiv_eq : (fun x : EuclideanSpace ℝ (Fin (k + 1)) ↦
        (2 * x h.castSucc - prevF x - x h.succ) / (2 * (1 - x 0))) =
        fun x ↦ (2 * x h.castSucc - prevF x - x h.succ) * (2 * (1 - x 0))⁻¹ := by
      ext x; simp [div_eq_mul_inv]
    rw [hdiv_eq]
    refine hmul.congr_fderiv ?_
    ext u
    have hnumθ : 2 * θ h.castSucc - prevF θ - θ h.succ =
        (2 * (1 - ρε 1)) * ρd ((h.1 : ℤ) + 1) := by
      rw [hρd h, mul_div_cancel₀ _ hden2]
      simp only [prevF, θ, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      by_cases h0 : h.1 = 0
      · simp [h0, hρε0]
      · simp only [h0, ↓reduceDIte]
        rw [show (((h.1 - 1 : ℕ) : ℤ) + 1) = (h.1 : ℤ) by omega,
          show (h.1 : ℤ) + 1 + 1 = (h.1 : ℤ) + 2 by ring]
    simp only [add_apply, smul_apply, sub_apply, EuclideanSpace.coe_proj, smul_eq_mul, hθ0]
    rw [hnumθ]
    field_simp [hden2]; ring
  have hpi := hasFDerivAt_pi.mpr hcoord
  have he := (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp θ hpi
  refine he.congr_fderiv ?_
  ext u h
  have hlhs :
      (((EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j : Fin k ↦
          (2 * (1 - ρε 1))⁻¹ •
            ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) j.castSucc -
              (if h0 : j.1 = 0 then (0 : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ)
                else EuclideanSpace.proj (𝕜 := ℝ) ⟨j.1 - 1, by omega⟩) -
              EuclideanSpace.proj (𝕜 := ℝ) j.succ) +
          (2 * ρd ((j.1 : ℤ) + 1) / (2 * (1 - ρε 1))) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1)))) u).ofLp h =
      (2 * u.ofLp h.castSucc - (if h0 : h.1 = 0 then 0 else u.ofLp ⟨h.1 - 1, by omega⟩) -
        u.ofLp h.succ + 2 * ρd ((h.1 : ℤ) + 1) * u.ofLp 0) / (2 * (1 - ρε 1)) := by
    simp only [EuclideanSpace.equiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      sub_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    split_ifs <;> simp <;> field_simp [hden, hden2]
  have hrhs : ((LinearMap.toContinuousLinearMap J.toEuclideanLin) u).ofLp h =
      (2 * u.ofLp h.castSucc - (if h0 : h.1 = 0 then 0 else u.ofLp ⟨h.1 - 1, by omega⟩) -
        u.ofLp h.succ + 2 * ρd ((h.1 : ℤ) + 1) * u.ofLp 0) / (2 * (1 - ρε 1)) := by
    have hρdh : (2 * ρε ((h.1 + 1 : ℕ) : ℤ) - ρε (h.1 : ℤ) - ρε ((h.1 + 2 : ℕ) : ℤ)) /
        (2 * (1 - ρε 1)) = ρd ((h.1 : ℤ) + 1) := by
      rw [hρd h]
      push_cast; rfl
    have hJ_row (j : Fin (k + 1)) : J h j * u.ofLp j =
        ((if j.1 + 1 = h.1 then -u.ofLp j else 0) +
          (if j.1 = h.1 then 2 * u.ofLp j else 0) +
          (if j.1 = h.1 + 1 then -u.ofLp j else 0) +
          (if j.1 = 0 then 2 * ρd ((h.1 : ℤ) + 1) * u.ofLp j else 0)) /
            (2 * (1 - ρε 1)) := by
      dsimp only [J]
      rw [repairedTheorem1J_apply, Int.natCast_one, hρdh]
      split_ifs <;> ring
    have hs1 : (∑ j : Fin (k + 1), if j.1 + 1 = h.1 then -u.ofLp j else 0) =
        -(if h0 : h.1 = 0 then 0 else u.ofLp ⟨h.1 - 1, by omega⟩) := by
      by_cases h0 : h.1 = 0
      · simp only [h0, show ∀ j : Fin (k + 1), j.1 + 1 ≠ 0 from fun j ↦ Nat.succ_ne_zero j.1,
          ↓reduceIte, Finset.sum_const_zero, ↓reduceDIte, neg_zero]
      · simp only [h0, ↓reduceDIte]
        rw [Finset.sum_eq_single (⟨h.1 - 1, by omega⟩ : Fin (k + 1))]
        · simp [show h.1 - 1 + 1 = h.1 by omega]
        · intro j _ hne
          rw [ite_eq_right_iff]; intro hjeq
          exact absurd (Fin.ext (by dsimp; omega)) hne
        · intro hm; exact absurd (Finset.mem_univ _) hm
    have hs2 : (∑ j : Fin (k + 1), if j.1 = h.1 then 2 * u.ofLp j else 0) =
        2 * u.ofLp h.castSucc := by
      rw [Finset.sum_eq_single h.castSucc]
      · simp
      · intro j _ hne
        rw [ite_eq_right_iff]; intro hjeq
        exact absurd (Fin.ext hjeq) hne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hs3 : (∑ j : Fin (k + 1), if j.1 = h.1 + 1 then -u.ofLp j else 0) =
        -u.ofLp h.succ := by
      rw [Finset.sum_eq_single h.succ]
      · simp
      · intro j _ hne
        rw [ite_eq_right_iff]; intro hjeq
        exact absurd (Fin.ext hjeq) hne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hs4 : (∑ j : Fin (k + 1), if j.1 = 0 then 2 * ρd ((h.1 : ℤ) + 1) * u.ofLp j else 0) =
        2 * ρd ((h.1 : ℤ) + 1) * u.ofLp 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hne
        rw [ite_eq_right_iff]; intro hjeq
        exact absurd (Fin.ext hjeq) hne
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct]
    simp_rw [hJ_row, ← Finset.sum_div, Finset.sum_add_distrib, hs1, hs2, hs3, hs4]
    ring
  rw [hlhs, hrhs]

end DiffAutocorrMapping

/-! ### 3. Repaired Theorem 1 (General Causal Linear, ARMA(p,q), and AR(p)) -/

section RepairedTheorem1

/-- Limiting covariance matrix $\mathbf{J}\,\mathbf{W}_{k+1}\,\mathbf{J}^\top$ appearing in
repaired Theorem 1 (``), evaluated at the stationary lag autocorrelation
function $\rho_\epsilon(h) = \gamma_\epsilon(h) / \gamma_\epsilon(0)$. -/
noncomputable def repairedTheorem1Cov (k : ℕ) (ρ : ℤ → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  repairedTheorem1J k (fun h : ℕ ↦ ρ (h : ℤ)) *
    bartlettAutocorrCovMatrix (k + 1) ρ *
    (repairedTheorem1J k (fun h : ℕ ↦ ρ (h : ℤ))).transpose

/-- Definitional equality for `repairedTheorem1Cov`. -/
theorem repairedTheorem1Cov_def (k : ℕ) (ρ : ℤ → ℝ) :
    repairedTheorem1Cov k ρ =
      repairedTheorem1J k (fun h : ℕ ↦ ρ (h : ℤ)) *
        bartlettAutocorrCovMatrix (k + 1) ρ *
        (repairedTheorem1J k (fun h : ℕ ↦ ρ (h : ℤ))).transpose := by
  rfl

/-- **Repaired Theorem 1 (general causal linear / $\mathrm{ARMA}(p,q)$ error process)**:
for any $\ell^1$ causal linear process $\epsilon_t = \sum_{j=0}^\infty \psi_j Z_{t-j}$ driven by
i.i.d. zero-mean finite-fourth-moment innovations with $\gamma_d(0) > 0$, contaminated by
mean-shift changepoints satisfying Assumption A.1 ($|\mu_{k+1} - \mu_k| \le B$) and repaired
Assumption A.2 ($m(N)/\sqrt{N} \to 0$),
$$\sqrt{N}\bigl(\hat{\rho}_d(1) - \rho_d(1), \dots, \hat{\rho}_d(k) - \rho_d(k)\bigr)^\top
\xrightarrow{d} \mathcal{N}_k(\mathbf{0}, \mathbf{J}\mathbf{W}_{k+1}\mathbf{J}^\top),$$
where $\mathbf{J} = \text{repairedTheorem1J}(k, \rho_\epsilon)$ and
$\mathbf{W}_{k+1} = \text{bartlettAutocorrCovMatrix}(k + 1, \rho_\epsilon)$. -/
theorem repairedTheorem1_causalLinearProcess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    {ψ : ℕ → ℝ} (hψ : Summable (fun j : ℕ ↦ |ψ j|))
    (hγd0 : 0 < autocovariance (diffSeries (causalLinearProcess ψ Z)) μ 0)
    {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ} {μSeg : ∀ N, Fin (m N + 1) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ N, StrictMono (τ N))
    (hτ_bounds : ∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N)
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_sqrt : Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0))
    (k : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → EuclideanSpace ℝ (Fin k)}
    (hW : HasLaw W (multivariateGaussian 0 (repairedTheorem1Cov k (fun h : ℤ ↦
      autocovariance (causalLinearProcess ψ Z) μ h /
        autocovariance (causalLinearProcess ψ Z) μ 0))) P') :
    let ε := causalLinearProcess ψ Z
    let ρd : ℤ → ℝ := fun h ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0
    TendstoInDistribution (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun h : Fin k ↦
      sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
        ρd ((h.1 : ℤ) + 1)) atTop W (fun _ ↦ μ) P' := by
  intro ε ρd
  rw [repairedTheorem1Cov_def] at hW
  have hWN := iid_isWhiteNoise_asym hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hε := hWN.isWeaklyStationary_causalLinearProcess hψ
  obtain ⟨hγε0_pos, h1mρ1_pos⟩ := autocovariance_pos_and_one_sub_rho_pos hε hγd0
  have hσ : 0 < σSq := sigmaSq_pos_of_autocovariance_causalLinearProcess_pos hWN hψ hγε0_pos
  let η : ℝ := (∫ ω, (Z 0 ω) ^ 4 ∂μ) / σSq ^ 2
  have hη : (∫ ω, (Z 0 ω) ^ 4 ∂μ) - 3 * σSq ^ 2 = (η - 3) * σSq ^ 2 := by
    dsimp only [η]; field_simp [hσ.ne']
  let γε : ℤ → ℝ := autocovariance ε μ
  let ρε : ℤ → ℝ := fun h ↦ γε h / γε 0
  let Wε := bartlettAutocorrCovMatrix (k + 1) ρε
  have hWε_psd : Wε.PosSemidef := by
    refine posSemidef_bartlettAutocorrCovMatrix (k + 1) ?_
    have hsq := summable_sq_autocovariance_causalLinearProcess hWN hψ
    have heq : (fun h : ℤ ↦ ρε h ^ 2) = fun h ↦ (γε 0)⁻¹ ^ 2 * γε h ^ 2 := by
      ext h; dsimp only [ρε, γε]; rw [div_eq_inv_mul, mul_pow]
    rw [heq]; exact hsq.mul_left _
  have hclt_eps : TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin (k + 1) ↦
        linearSampleAutocorr ε N (i.1 + 1) ω - ρε ((i.1 : ℤ) + 1))
      atTop (id : EuclideanSpace ℝ (Fin (k + 1)) → _) (fun _ ↦ μ)
      (multivariateGaussian 0 Wε) :=
    tendstoInDistribution_sqrt_mul_linearSampleAutocorr hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hη hψ hγε0_pos (K := k + 1) HasLaw.id
  let YN : ℕ → Ω → EuclideanSpace ℝ (Fin (k + 1)) := fun N ω ↦
    WithLp.toLp 2 fun i : Fin (k + 1) ↦ linearSampleAutocorr ε N (i.1 + 1) ω
  let θ : EuclideanSpace ℝ (Fin (k + 1)) :=
    WithLp.toLp 2 fun i : Fin (k + 1) ↦ ρε ((i.1 : ℤ) + 1)
  have hYN_aem (N : ℕ) : AEMeasurable (YN N) μ :=
    (EuclideanSpace.equiv (Fin (k + 1)) ℝ).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦
        (aemeasurable_linearSampleAutocov_asym hWN hψ N (i.1 + 1)).div
          (aemeasurable_linearSampleAutocov_asym hWN hψ N 0))
  have hρε0 : ρε 0 = 1 := div_self hγε0_pos.ne'
  have hρd_eq (h : Fin k) :
      ρd ((h.1 : ℤ) + 1) =
        (2 * ρε ((h.1 : ℤ) + 1) - ρε (h.1 : ℤ) - ρε ((h.1 : ℤ) + 2)) /
          (2 * (1 - ρε 1)) := by
    dsimp only [ρd, ρε, γε, ε]
    rw [autocovariance_diffSeries_eq hε ((h.1 : ℤ) + 1),
      autocovariance_diffSeries_eq hε 0, zero_add, zero_sub, hε.autocovariance_neg 1]
    have h1 : ((h.1 : ℤ) + 1 + 1) = (h.1 : ℤ) + 2 := by ring
    have h2 : ((h.1 : ℤ) + 1 - 1) = (h.1 : ℤ) := by ring
    have hγε_ne : autocovariance (causalLinearProcess ψ Z) μ 0 ≠ 0 := hγε0_pos.ne'
    have hdiff_ne : autocovariance (causalLinearProcess ψ Z) μ 0 -
        autocovariance (causalLinearProcess ψ Z) μ 1 ≠ 0 := by
      have hmul : 2 * autocovariance (causalLinearProcess ψ Z) μ 0 *
          (1 - autocovariance (causalLinearProcess ψ Z) μ 1 /
            autocovariance (causalLinearProcess ψ Z) μ 0) =
          2 * (autocovariance (causalLinearProcess ψ Z) μ 0 -
            autocovariance (causalLinearProcess ψ Z) μ 1) := by
        field_simp [hγε_ne]
      have hpos : 0 < 2 * autocovariance (causalLinearProcess ψ Z) μ 0 *
          (1 - autocovariance (causalLinearProcess ψ Z) μ 1 /
            autocovariance (causalLinearProcess ψ Z) μ 0) :=
        mul_pos (mul_pos two_pos hγε0_pos) h1mρ1_pos
      intro h0; linarith
    rw [h1, h2,
      show 2 * autocovariance (causalLinearProcess ψ Z) μ 0 -
          autocovariance (causalLinearProcess ψ Z) μ 1 -
          autocovariance (causalLinearProcess ψ Z) μ 1 =
        2 * (autocovariance (causalLinearProcess ψ Z) μ 0 -
          autocovariance (causalLinearProcess ψ Z) μ 1) by ring]
    field_simp [hγε_ne, hdiff_ne]
    ring
  obtain ⟨hg_eval, hg_fderiv⟩ :=
    diffAutocorrMap_apply_eq_repairedTheorem1J hρε0 h1mρ1_pos.ne' hρd_eq
  have hr : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hXZ : TendstoInDistribution
      (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • (YN N ω - θ)) atTop
      (id : EuclideanSpace ℝ (Fin (k + 1)) → _) (fun _ ↦ μ) (multivariateGaussian 0 Wε) := by
    have heq : (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • (YN N ω - θ)) =
        fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun i : Fin (k + 1) ↦
          linearSampleAutocorr ε N (i.1 + 1) ω - ρε ((i.1 : ℤ) + 1) := by
      ext N ω i; simp [YN, θ]
    simpa only [heq] using hclt_eps
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    hWε_psd hr hXZ (HasLaw.id (μ := multivariateGaussian 0 Wε))
    (fun N ↦ (diffAutocorrMap_measurable k).comp_aemeasurable (hYN_aem N))
    hg_fderiv hW
  let ZN : ℕ → Ω → EuclideanSpace ℝ (Fin k) := fun N ω ↦
    Real.sqrt (N : ℝ) • WithLp.toLp 2 fun h : Fin k ↦
      sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
        ρd ((h.1 : ℤ) + 1)
  have hZN_aem (N : ℕ) : AEMeasurable (ZN N) μ := by
    refine (measurable_const_smul (Real.sqrt (N : ℝ))).comp_aemeasurable ?_
    exact (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun h ↦
        (aemeasurable_sampleDiffCorr_meanShift hε (τ N) (μSeg N) N (h.1 + 1)).sub_const _)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hdelta hZN_aem fun ε' hε' ↦ ?_
  have hm_le : ∀ᶠ N in atTop, m N ≤ N :=
    Eventually.of_forall fun N ↦ card_le_of_strictMono_Ioc (hτ N) (hτ_bounds N)
  have hm_div := tendsto_div_nat_of_div_sqrt hm_sqrt
  let δ' : ℝ := ε' / Real.sqrt ((k : ℝ) + 1)
  have hδ' : 0 < δ' := div_pos hε' (Real.sqrt_pos.mpr (by positivity))
  have hcoord_lim (h : Fin k) : Tendsto (fun N : ℕ ↦ μ.real
      {ω | δ' ≤ |Real.sqrt (N : ℝ) *
        (sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
          diffAutocorrMap k (YN N ω) h)|}) atTop (𝓝 0) := by
    let l : ℕ := h.1 + 1
    let A : ℕ → Ω → ℝ := fun N ω ↦
      sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N l
    let B : ℕ → Ω → ℝ := fun N ω ↦
      sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N 0
    let C : ℕ → Ω → ℝ := fun N ω ↦
      2 * linearSampleAutocov ε N l ω -
        linearSampleAutocov ε N ((l : ℤ) - 1).natAbs ω -
        linearSampleAutocov ε N (l + 1) ω
    let D : ℕ → Ω → ℝ := fun N ω ↦
      2 * linearSampleAutocov ε N 0 ω -
        linearSampleAutocov ε N ((0 : ℤ) - 1).natAbs ω -
        linearSampleAutocov ε N 1 ω
    have hE_lim (j : ℕ) : ∀ η' : ℝ, 0 < η' → Tendsto (fun N : ℕ ↦ μ.real
        {ω | η' ≤ |Real.sqrt (N : ℝ) *
          (sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N j -
            (2 * linearSampleAutocov ε N j ω -
              linearSampleAutocov ε N ((j : ℤ) - 1).natAbs ω -
              linearSampleAutocov ε N (j + 1) ω))|}) atTop (𝓝 0) := by
      intro η' hη'
      have hX_lim : ∀ α : ℝ, 0 < α → Tendsto (fun N : ℕ ↦ μ.real
          {ω | α ≤ |Real.sqrt (N : ℝ) *
            (sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N j -
              errorDiffSampleCov (fun t ↦ ε t ω) N j)|}) atTop (𝓝 0) := fun α hα ↦
        tendsto_measureReal_abs_ge_zero
          (tendstoInMeasure_sqrt_mul_sampleDiffCov_sub_errorDiffSampleCov hε hB hτ hjump hm_le
            hm_sqrt j) hα
      have hY_lim : ∀ α : ℝ, 0 < α → Tendsto (fun N : ℕ ↦ μ.real
          {ω | α ≤ |Real.sqrt (N : ℝ) *
            (errorDiffSampleCov (fun t ↦ ε t ω) N j -
              (2 * linearSampleAutocov ε N j ω -
                linearSampleAutocov ε N ((j : ℤ) - 1).natAbs ω -
                linearSampleAutocov ε N (j + 1) ω))|}) atTop (𝓝 0) := fun α hα ↦
        tendsto_measureReal_abs_ge_zero
          (tendstoInMeasure_sqrt_mul_errorDiffSampleCov_sub_linearSampleAutocov hε j) hα
      refine (tendsto_measureReal_abs_ge_add hX_lim hY_lim hη').congr fun N ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      rw [← mul_add, sub_add_sub_cancel]
    have hcov_lim (j : ℕ) : TendstoInMeasure μ
        (fun N ω ↦ linearSampleAutocov ε N j ω) atTop (fun _ ↦ γε (j : ℤ)) :=
      tendstoInMeasure_linearSampleAutocov hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hψ j
    have hγd_pos : 0 < autocovariance (diffSeries ε) μ 0 := hγd0
    have hB_lim : ∀ η' : ℝ, 0 < η' → Tendsto (fun N : ℕ ↦ μ.real
        {ω | η' ≤ |B N ω - autocovariance (diffSeries ε) μ 0|}) atTop (𝓝 0) := by
      intro η' hη'
      have herr0 : TendstoInMeasure μ (fun N ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N 0) atTop
          (fun _ ↦ autocovariance (diffSeries ε) μ 0) := by
        have hsqrt0 := tendstoInMeasure_sqrt_mul_errorDiffSampleCov_sub_linearSampleAutocov hε 0
        have hl0 := hcov_lim 0
        have hl1 := hcov_lim 1
        have hD_conv : TendstoInMeasure μ D atTop (fun _ ↦ autocovariance (diffSeries ε) μ 0) := by
          rw [tendstoInMeasure_iff_measureReal_dist]
          intro α hα
          have ht := tendsto_measureReal_linearComb3_diff hl0 hl1 hl1 hα
          refine ht.congr fun N ↦ ?_
          congr 1; ext ω; simp only [Set.mem_ofPred_eq, Real.dist_eq, D, ε, γε, Nat.cast_zero,
            Nat.cast_one, zero_sub]
          rw [autocovariance_diffSeries_eq hε 0, zero_add, zero_sub, hε.autocovariance_neg 1,
            show ((-1 : ℤ)).natAbs = 1 by decide]
        have hdiff_zero : TendstoInMeasure μ
            (fun N ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N 0 - D N ω) atTop 0 := by
          rw [tendstoInMeasure_iff_measureReal_dist]
          intro α hα
          refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
            (tendsto_measureReal_abs_ge_zero hsqrt0 hα)
          filter_upwards [eventually_ge_atTop 1] with N hN
          refine measureReal_mono fun ω hω ↦ ?_
          simp only [Set.mem_ofPred_eq, Pi.zero_apply, dist_zero_right, Real.norm_eq_abs, D, ε,
            Nat.cast_zero, zero_sub, zero_add] at hω ⊢
          have hsq1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
            simpa using Real.sqrt_le_sqrt (by exact_mod_cast hN : (1 : ℝ) ≤ (N : ℝ))
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          nlinarith [abs_nonneg (errorDiffSampleCov (fun t ↦ causalLinearProcess ψ Z t ω) N 0 -
            (2 * linearSampleAutocov (causalLinearProcess ψ Z) N 0 ω -
              linearSampleAutocov (causalLinearProcess ψ Z) N (-1 : ℤ).natAbs ω -
              linearSampleAutocov (causalLinearProcess ψ Z) N 1 ω))]
        rw [tendstoInMeasure_iff_measureReal_dist]
        intro α hα
        have ha : Tendsto (fun N : ℕ ↦
            μ.real {ω | α / 2 ≤ |errorDiffSampleCov (fun t ↦ ε t ω) N 0 - D N ω|})
            atTop (𝓝 0) :=
          tendsto_measureReal_abs_ge_zero hdiff_zero (half_pos hα)
        have hb : Tendsto (fun N : ℕ ↦
            μ.real {ω | α / 2 ≤ |D N ω - autocovariance (diffSeries ε) μ 0|})
            atTop (𝓝 0) :=
          tendsto_measureReal_abs_ge_of_tendstoInMeasure hD_conv (half_pos hα)
        have hsum_lim0 : Tendsto (fun N : ℕ ↦
            μ.real {ω | α / 2 ≤ |errorDiffSampleCov (fun t ↦ ε t ω) N 0 - D N ω|} +
            μ.real {ω | α / 2 ≤ |D N ω - autocovariance (diffSeries ε) μ 0|}) atTop (𝓝 0) := by
          simpa only [add_zero] using ha.add hb
        refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum_lim0
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro ω hω
        simp only [Set.mem_ofPred_eq, Real.dist_eq, Set.mem_union] at hω ⊢
        by_contra! hlt
        have heq : errorDiffSampleCov (fun t ↦ ε t ω) N 0 -
            autocovariance (diffSeries ε) μ 0 =
            (errorDiffSampleCov (fun t ↦ ε t ω) N 0 - D N ω) +
              (D N ω - autocovariance (diffSeries ε) μ 0) := by ring
        rw [heq] at hω; linarith [abs_add_le (errorDiffSampleCov (fun t ↦ ε t ω) N 0 - D N ω)
          (D N ω - autocovariance (diffSeries ε) μ 0), hlt.1, hlt.2]
      have hsub := tendstoInMeasure_sampleDiffCov_sub_errorDiffSampleCov_of_div_nat
        hε hB hτ hjump hm_le hm_div 0
      have hsub_lim : ∀ α : ℝ, 0 < α → Tendsto (fun N : ℕ ↦ μ.real
          {ω | α ≤ |B N ω - errorDiffSampleCov (fun t ↦ ε t ω) N 0|}) atTop (𝓝 0) :=
        fun α hα ↦ tendsto_measureReal_abs_ge_zero hsub hα
      have herr0_lim : ∀ α : ℝ, 0 < α → Tendsto (fun N : ℕ ↦ μ.real
          {ω | α ≤ |errorDiffSampleCov (fun t ↦ ε t ω) N 0 -
            autocovariance (diffSeries ε) μ 0|}) atTop (𝓝 0) :=
        fun α hα ↦ tendsto_measureReal_abs_ge_of_tendstoInMeasure herr0 hα
      refine (tendsto_measureReal_abs_ge_add hsub_lim herr0_lim hη').congr fun N ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq]
      rw [show (B N ω - errorDiffSampleCov (fun t ↦ ε t ω) N 0) +
            (errorDiffSampleCov (fun t ↦ ε t ω) N 0 - autocovariance (diffSeries ε) μ 0) =
          B N ω - autocovariance (diffSeries ε) μ 0 by ring]
    have hD_lim : ∀ η' : ℝ, 0 < η' → Tendsto (fun N : ℕ ↦ μ.real
        {ω | η' ≤ |D N ω - autocovariance (diffSeries ε) μ 0|}) atTop (𝓝 0) := by
      intro η' hη'
      have ht := tendsto_measureReal_linearComb3_diff (hcov_lim 0) (hcov_lim 1) (hcov_lim 1) hη'
      refine ht.congr fun N ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, D, ε, γε, Nat.cast_zero, Nat.cast_one,
        zero_sub]
      rw [autocovariance_diffSeries_eq hε 0, zero_add, zero_sub, hε.autocovariance_neg 1,
        show ((-1 : ℤ)).natAbs = 1 by decide]
    have hC_lim : ∀ η' : ℝ, 0 < η' → Tendsto (fun N : ℕ ↦ μ.real
        {ω | η' ≤ |C N ω - autocovariance (diffSeries ε) μ (l : ℤ)|}) atTop (𝓝 0) := by
      intro η' hη'
      have hnat_l : ((l : ℤ) - 1).natAbs = h.1 := by dsimp [l]; omega
      have ht := tendsto_measureReal_linearComb3_diff
        (hcov_lim l) (hcov_lim h.1) (hcov_lim (l + 1)) hη'
      refine ht.congr fun N ↦ ?_
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, C, ε, γε, hnat_l]
      rw [autocovariance_diffSeries_eq hε (l : ℤ)]
      have hl1 : (l : ℤ) + 1 = ((l + 1 : ℕ) : ℤ) := by push_cast; ring
      have hl2 : (l : ℤ) - 1 = (h.1 : ℤ) := by dsimp [l]; omega
      rw [hl1, hl2, sub_right_comm (2 * autocovariance (causalLinearProcess ψ Z) μ (l : ℤ))]
    have hG_lim : Tendsto (fun N : ℕ ↦ μ.real
        {ω | B N ω = 0 ∨ D N ω = 0 ∨
          sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N l -
              diffAutocorrMap k (YN N ω) h ≠
            (A N ω - C N ω) / B N ω - (C N ω / (B N ω * D N ω)) * (B N ω - D N ω)})
        atTop (𝓝 0) := by
      have hγe0_lim := tendsto_measureReal_abs_ge_of_tendstoInMeasure (hcov_lim 0)
        (half_pos hγε0_pos)
      have hB0_lim := hB_lim (autocovariance (diffSeries ε) μ 0 / 2) (half_pos hγd_pos)
      have hD0_lim := hD_lim (autocovariance (diffSeries ε) μ 0 / 2) (half_pos hγd_pos)
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
        (by simpa using (hγe0_lim.add hB0_lim).add hD0_lim)
      refine (measureReal_mono ?_).trans
        (le_trans (measureReal_union_le _ _)
          (add_le_add (measureReal_union_le _ _) le_rfl))
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hgood
      rcases hgood with ⟨⟨hge0, hB_bd⟩, hD_bd⟩
      have hge0_ne : linearSampleAutocov ε N 0 ω ≠ 0 := by
        intro hz
        rw [linearSampleAutocov_def] at hz
        simp only [Nat.cast_zero, add_zero, Int.sub_zero] at hz
        have hcov0 : cov[causalLinearProcess ψ Z 0, causalLinearProcess ψ Z 0; μ] =
            autocovariance (causalLinearProcess ψ Z) μ 0 := (autocovariance_apply _ _ 0).symm
        rw [hz, hcov0, zero_sub, abs_neg, abs_of_pos hγε0_pos] at hge0
        linarith [hγε0_pos]
      have hcov_pos : 0 < cov[ε 0 - ε (-1), ε 0 - ε (-1); μ] := by
        simpa [autocovariance_apply, diffSeries_apply] using hγd_pos
      have hB_ne : B N ω ≠ 0 := by
        intro hz
        rw [hz, zero_sub, abs_neg, abs_of_pos hcov_pos] at hB_bd
        linarith
      have hD_ne : D N ω ≠ 0 := by
        intro hz
        rw [hz, zero_sub, abs_neg, abs_of_pos hcov_pos] at hD_bd
        linarith
      have hdiff_eq : diffAutocorrMap k (YN N ω) h = C N ω / D N ω := by
        simp only [diffAutocorrMap, YN, Fin.val_castSucc, Fin.val_succ,
          linearSampleAutocorr_apply]
        have hprev_eq : (if h0 : h.1 = 0 then (1 : ℝ) else
            linearSampleAutocov ε N (⟨h.1 - 1, by omega⟩ : Fin (k + 1)).1.succ ω /
              linearSampleAutocov ε N 0 ω) =
            linearSampleAutocov ε N ((l : ℤ) - 1).natAbs ω /
              linearSampleAutocov ε N 0 ω := by
          by_cases h0 : h.1 = 0
          · simp only [h0, ↓reduceDIte, l, zero_add, Int.natCast_one, sub_self, Int.natAbs_zero]
            exact (div_self hge0_ne).symm
          · simp only [h0, ↓reduceDIte, l]
            congr 2; omega
        rw [hprev_eq]
        dsimp only [C, D, l]
        rw [show ((0 : ℤ) - 1).natAbs = 1 by decide]
        have hden_eq : 2 * (1 - linearSampleAutocov ε N 1 ω / linearSampleAutocov ε N 0 ω) =
            (2 * linearSampleAutocov ε N 0 ω - linearSampleAutocov ε N 1 ω -
              linearSampleAutocov ε N 1 ω) / linearSampleAutocov ε N 0 ω := by
          field_simp [hge0_ne]; ring
        have hnum_eq :
            2 * (linearSampleAutocov ε N (h.1 + 1) ω / linearSampleAutocov ε N 0 ω) -
              linearSampleAutocov ε N (h.1 + 1 - 1) ω / linearSampleAutocov ε N 0 ω -
              linearSampleAutocov ε N (h.1 + 1 + 1) ω / linearSampleAutocov ε N 0 ω =
            (2 * linearSampleAutocov ε N (h.1 + 1) ω -
              linearSampleAutocov ε N (h.1 + 1 - 1) ω -
              linearSampleAutocov ε N (h.1 + 1 + 1) ω) / linearSampleAutocov ε N 0 ω := by
          field_simp [hge0_ne]
        rw [show (⟨h.1, by omega⟩ : Fin (k + 1)).1 + 1 = h.1 + 1 from rfl,
          show (⟨h.1 + 1, by omega⟩ : Fin (k + 1)).1 + 1 = h.1 + 1 + 1 from rfl,
          show (0 : Fin (k + 1)).1 + 1 = 1 from rfl, hden_eq,
          show (((h.1 + 1 : ℕ) : ℤ) - 1).natAbs = h.1 + 1 - 1 by omega, hnum_eq,
          div_div_div_cancel_right₀ hge0_ne]
      rcases hω with hzB | hzD | hne
      · exact hB_ne hzB
      · exact hD_ne hzD
      · apply hne
        rw [sampleDiffCorr_def]
        change A N ω / B N ω - diffAutocorrMap k (YN N ω) h = _
        rw [hdiff_eq]
        field_simp [hB_ne, hD_ne]
        ring
    have hE1_lim : ∀ η' : ℝ, 0 < η' →
        Tendsto (fun N : ℕ ↦ μ.real {ω | η' ≤ |Real.sqrt (N : ℝ) * (A N ω - C N ω)|})
          atTop (𝓝 0) := fun η' hη' ↦ by
      simpa only [A, C] using hE_lim l η' hη'
    have hE2_lim : ∀ η' : ℝ, 0 < η' →
        Tendsto (fun N : ℕ ↦ μ.real {ω | η' ≤ |Real.sqrt (N : ℝ) * (B N ω - D N ω)|})
          atTop (𝓝 0) := fun η' hη' ↦ by
      simpa only [B, D, Nat.cast_zero, zero_add] using hE_lim 0 η' hη'
    exact tendsto_measureReal_sqrt_ratio_diff_zero hγd_pos.ne' hγd_pos.ne' hG_lim
      hE1_lim hE2_lim hB_lim hD_lim hC_lim hδ'
  have hsum_lim : Tendsto (fun N : ℕ ↦ ∑ h : Fin k, μ.real
      {ω | δ' ≤ |Real.sqrt (N : ℝ) *
        (sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
          diffAutocorrMap k (YN N ω) h)|}) atTop (𝓝 0) := by
    simpa only [Finset.sum_const, nsmul_zero] using
      tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun h _ ↦ hcoord_lim h
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hsum_lim
  have hsub : {ω | ε' ≤ dist (ZN N ω) (Real.sqrt (N : ℝ) • (diffAutocorrMap k (YN N ω) -
        diffAutocorrMap k θ))} ⊆
      ⋃ h : Fin k, {ω | δ' ≤ |Real.sqrt (N : ℝ) *
        (sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
          diffAutocorrMap k (YN N ω) h)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra! hlt
    have hsq : dist (ZN N ω)
        (Real.sqrt (N : ℝ) • (diffAutocorrMap k (YN N ω) - diffAutocorrMap k θ)) ^ 2 <
        ε' ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
      have hcoord_sq : ∑ h : Fin k,
          (ZN N ω h -
            (Real.sqrt (N : ℝ) • (diffAutocorrMap k (YN N ω) - diffAutocorrMap k θ)) h) ^ 2 ≤
          (k : ℝ) * δ' ^ 2 := by
        calc ∑ h : Fin k,
              (ZN N ω h -
                (Real.sqrt (N : ℝ) • (diffAutocorrMap k (YN N ω) - diffAutocorrMap k θ)) h) ^ 2
            ≤ ∑ _ : Fin k, δ' ^ 2 := by
              refine Finset.sum_le_sum fun h _ ↦ ?_
              have hdiff_h : ZN N ω h -
                  (Real.sqrt (N : ℝ) • (diffAutocorrMap k (YN N ω) - diffAutocorrMap k θ)) h =
                  Real.sqrt (N : ℝ) *
                    (sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
                      diffAutocorrMap k (YN N ω) h) := by
                have hθh : (diffAutocorrMap k θ) h = ρd ((h.1 : ℤ) + 1) := by
                  rw [hg_eval]
                simp only [ZN, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hθh]
                ring
              rw [hdiff_h, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hlt h).le 2
          _ = (k : ℝ) * δ' ^ 2 := by simp [nsmul_eq_mul]
      have hstrict : (k : ℝ) * δ' ^ 2 < ε' ^ 2 := by
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        dsimp only [δ']
        rw [div_pow, Real.sq_sqrt hk1.le, mul_div_assoc', div_lt_iff₀ hk1]
        nlinarith [sq_pos_of_pos hε']
      exact hcoord_sq.trans_lt hstrict
    have hlt_dist : dist (ZN N ω)
        (Real.sqrt (N : ℝ) • (diffAutocorrMap k (YN N ω) - diffAutocorrMap k θ)) < ε' := by
      nlinarith [dist_nonneg (x := ZN N ω)
        (y := Real.sqrt (N : ℝ) • (diffAutocorrMap k (YN N ω) - diffAutocorrMap k θ))]
    exact not_le_of_gt hlt_dist hω
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

/-- **Repaired Theorem 1 (general causal $\mathrm{ARMA}(p, q)$ error process)**:
if $\{\epsilon_t\}$ is any causal $\mathrm{ARMA}(p, q)$ process `causalLinearProcess
(armaTransferCoeff C D) Z` (`IsCausalARPoly C`) with $\gamma_d(0) > 0$, then under Assumption A.1
and repaired Assumption A.2 ($m(N)/\sqrt{N} \to 0$), the normalized first-differenced sample
autocorrelations converge in distribution to $\mathcal{N}_k(\mathbf{0}, \mathbf{J}\mathbf{W}_{k+1}
\mathbf{J}^\top)$. -/
theorem repairedTheorem1_causalARMA {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    {C D : Polynomial ℝ} (hC : IsCausalARPoly C)
    (hγd0 : 0 < autocovariance (diffSeries
      (causalLinearProcess (armaTransferCoeff C D) Z)) μ 0)
    {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ} {μSeg : ∀ N, Fin (m N + 1) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ N, StrictMono (τ N))
    (hτ_bounds : ∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N)
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_sqrt : Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0))
    (k : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → EuclideanSpace ℝ (Fin k)}
    (hW : HasLaw W (multivariateGaussian 0 (repairedTheorem1Cov k (fun h : ℤ ↦
      autocovariance (causalLinearProcess (armaTransferCoeff C D) Z) μ h /
        autocovariance (causalLinearProcess (armaTransferCoeff C D) Z) μ 0))) P') :
    let ε := causalLinearProcess (armaTransferCoeff C D) Z
    let ρd : ℤ → ℝ := fun h ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0
    TendstoInDistribution (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun h : Fin k ↦
      sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
        ρd ((h.1 : ℤ) + 1)) atTop W (fun _ ↦ μ) P' :=
  repairedTheorem1_causalLinearProcess hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
    (hC.summable_abs_armaTransferCoeff D) hγd0 hB hτ hτ_bounds hjump hm_sqrt k hW

/-- **Repaired Theorem 1 (`` for causal $\mathrm{AR}(p)$ errors)**:
if $\{X_t\}_{t=1}^N$ follows the changepoint mean-shift model with causal $\mathrm{AR}(p)$ errors
$\epsilon_t$ driven by i.i.d. zero-mean finite-fourth-moment innovations with variance
$\sigma^2 > 0$, Assumption A.1 ($|\mu_{k+1} - \mu_k| \le B$), and repaired Assumption A.2
($m(N)/\sqrt{N} \to 0$), then for every $k \in \mathbb{N}$,
$$\sqrt{N}\bigl(\hat{\rho}_d(1) - \rho_d(1), \dots, \hat{\rho}_d(k) - \rho_d(k)\bigr)^\top
\xrightarrow{d}
  \mathcal{N}_k\bigl(\mathbf{0}, \mathbf{J}\,\mathbf{W}_{k+1}\,\mathbf{J}^\top\bigr),$$
where $\mathbf{J} = \text{repairedTheorem1J}(k, \rho_\epsilon)$ includes the quotient-rule
column-$1$ corrections and column $k+1$, and $\mathbf{W}_{k+1} =
\text{bartlettAutocorrCovMatrix}(k + 1, \rho_\epsilon)$. -/
theorem repairedTheorem1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hσ : 0 < σSq) {p : ℕ} {ϕ : Fin p → ℝ} (hϕ : IsCausalARPoly (arCharPoly ϕ))
    {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ} {μSeg : ∀ N, Fin (m N + 1) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ N, StrictMono (τ N))
    (hτ_bounds : ∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N)
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_sqrt : Tendsto (fun N : ℕ ↦ (m N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 0))
    (k : ℕ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : Ω' → EuclideanSpace ℝ (Fin k)}
    (hW : HasLaw W (multivariateGaussian 0 (repairedTheorem1Cov k (fun h : ℤ ↦
      autocovariance (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z) μ h /
        autocovariance (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z) μ 0)))
      P') :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    let ρd : ℤ → ℝ := fun h ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0
    TendstoInDistribution (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) • WithLp.toLp 2 fun h : Fin k ↦
      sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N (h.1 + 1) -
        ρd ((h.1 : ℤ) + 1)) atTop W (fun _ ↦ μ) P' := by
  have hWN := iid_isWhiteNoise_asym hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hγd0 : 0 < autocovariance
      (diffSeries (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z)) μ 0 := by
    have heq : diffSeries (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z) =
        fun t ω ↦ causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z t ω -
          causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z (t - 1) ω := by
      ext t ω; simp [diffSeries_apply]
    rw [heq]
    exact hϕ.autocovariance_sub_lag_one_zero_pos hWN hσ
  exact repairedTheorem1_causalARMA hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hϕ hγd0
    hB hτ hτ_bounds hjump hm_sqrt k hW

end RepairedTheorem1

end Papers.arxiv_2102_10669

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
public import Papers.arxiv_2102_10669.ChangepointConsistency
public import PaperLib.Statistics.TimeSeries.CausalARMA
public import PaperLib.Statistics.TimeSeries.CausalARMAToeplitz
public import PaperLib.Statistics.TimeSeries.SampleAutocovarianceConsistency

import TauCeti.Probability.Moments.Covariance

/-!
# Unconditional AR(p) Consistency and O(N^(-1/2)) Boundary Equivalence

This module proves unconditional weak consistency for the differenced sample autocovariance,
sample autocorrelation, Yule–Walker difference estimator, and repaired innovation-variance
estimator of a causal $\mathrm{AR}(p)$ process contaminated by mean-shift changepoints, together
with the $O_{L^1}(N^{-1/2})$ boundary equivalence between `errorDiffSampleCov` and the differenced
linear combination of `linearSampleAutocov`, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_10669.diffLinearFilter`, `Papers.arxiv_2102_10669.diffLinearFilter_def`,
  `Papers.arxiv_2102_10669.diffLinearFilter_zero`,
  `Papers.arxiv_2102_10669.diffLinearFilter_succ`,
  `Papers.arxiv_2102_10669.summable_abs_diffLinearFilter`,
  `Papers.arxiv_2102_10669.diffSeries_causalLinearProcess_ae_eq`: $\ell^1$ causal linear-process
  representation of first differences of an $\mathrm{AR}(p)$ process.
- `Papers.arxiv_2102_10669.yuleWalkerDiffMatrix_mulVec_eq_rhs_causalAR`: Yule–Walker
  difference linear system $\mathbf{M}\boldsymbol{\phi} = \boldsymbol{\rho}_d$ for $p \ge 1$.
- `Papers.arxiv_2102_10669.card_le_of_strictMono_Ioc`,
  `Papers.arxiv_2102_10669.tendstoInMeasure_errorDiffSampleCov_ar`,
  `Papers.arxiv_2102_10669.tendstoInMeasure_sampleDiffCov_ar`,
  `Papers.arxiv_2102_10669.tendstoInMeasure_sampleDiffCorr_ar`,
  `Papers.arxiv_2102_10669.tendstoInMeasure_yuleWalkerDiffEstimator_ar`,
  `Papers.arxiv_2102_10669.tendstoInMeasure_repairedSigmaSqEstimator_ar`: unconditional weak
  consistency in probability under $m(N)/N \to 0$.
- `Papers.arxiv_2102_10669.tendstoInMeasure_sqrt_mul_errorDiffSampleCov_sub_linearSampleAutocov`
  : $O_{L^1}(N^{-1/2})$ boundary equivalence for any weakly stationary process.

## Source correspondence

Corresponds to `arxiv_temp.tex` (`arXiv:2102.10669v2`):
- Section 3 (``, ``, ``):
  `yuleWalkerDiffMatrix_mulVec_eq_rhs_causalAR`, `tendstoInMeasure_sampleDiffCorr_ar`,
  `tendstoInMeasure_yuleWalkerDiffEstimator_ar`, `tendstoInMeasure_repairedSigmaSqEstimator_ar`.
- Section 4 (`` proof, lines 305–323): `tendstoInMeasure_errorDiffSampleCov_ar`,
  `tendstoInMeasure_sampleDiffCov_ar`,
  `tendstoInMeasure_sqrt_mul_errorDiffSampleCov_sub_linearSampleAutocov`.

## Formalization Notes

None beyond the repaired `repairedSigmaSqEstimator` documented in `Model` and `YuleWalkerAlgebra`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory Topology

namespace Papers.arxiv_2102_10669

/-! ### 1. Private Probability, Summability, and Stationarity Helpers -/

section Helpers

private lemma diffSeries_eval_eq {Ω : Type*} (ε : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    diffSeries (fun s ↦ ε s ω) t = diffSeries ε t ω := by
  simp only [diffSeries_apply, Pi.sub_apply]

private lemma iid_isWhiteNoise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ} (hZ_indep : iIndepFun Z μ)
    (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ) (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0)
    (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ) :
    IsWhiteNoise Z σSq μ := by
  have hmem2 : ∀ t : ℤ, MemLp (Z t) 2 μ := fun t ↦
    ((hZ_ident t).symm.memLp_snd hZ_mem4).mono_exponent (by norm_num)
  refine ⟨hmem2, fun t ↦ ?_, fun t ↦ ?_, fun t s hts ↦ ?_⟩
  · exact (hZ_ident t).integral_eq.trans hZ_mean
  · exact (hZ_ident t).variance_eq.trans hZ_var
  · exact (hZ_indep.indepFun hts).covariance_eq_zero (hmem2 t) (hmem2 s)

private lemma autocovariance_diffSeries_eq_sub_lag_one {Ω : Type*} [MeasurableSpace Ω]
    (ε : ℤ → Ω → ℝ) (μ : Measure Ω) (h : ℤ) :
    autocovariance (diffSeries ε) μ h =
      autocovariance (fun u ω ↦ ε u ω - ε (u - 1) ω) μ h := by
  have heq : diffSeries ε = fun u ω ↦ ε u ω - ε (u - 1) ω := by
    ext u ω; simp [diffSeries_apply]
  rw [heq]

private lemma sum_Icc_cons {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ) :
    ∑ t ∈ Finset.Icc a b, f t = f a + ∑ t ∈ Finset.Icc (a + 1) b, f t := by
  have hIcc : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

private lemma sum_Icc_snoc {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ) :
    ∑ t ∈ Finset.Icc a b, f t = (∑ t ∈ Finset.Icc a (b - 1), f t) + f b := by
  have hIcc : Finset.Icc a b = insert b (Finset.Icc a (b - 1)) := by
    ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]

private lemma tendstoInMeasure_zero_of_tendsto_integral_abs_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hInt : ∀ᶠ N in atTop, Integrable (X N) μ)
    (hb : ∀ᶠ N in atTop, ∫ ω, |X N ω| ∂μ ≤ b N) (hlim : Tendsto b atTop (𝓝 0)) :
    TendstoInMeasure μ X atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hlim.const_mul ε⁻¹)
  filter_upwards [hInt, hb] with N hIntN hbN
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs]
  let E : Set Ω := {ω | ε ≤ |X N ω|}
  have hE : NullMeasurableSet E μ :=
    (continuous_abs.measurable.comp_aemeasurable hIntN.aemeasurable).nullMeasurable
      measurableSet_Ici
  have hle : ε * μ.real E ≤ ∫ ω, |X N ω| ∂μ := by
    calc ε * μ.real E
        = ∫ _ in E, ε ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E, |X N ω| ∂μ :=
          setIntegral_mono_on₀ (integrable_const ε) hIntN.abs.integrableOn hE fun _ hω ↦ hω
      _ ≤ ∫ ω, |X N ω| ∂μ := setIntegral_le_integral hIntN.abs (.of_forall fun _ ↦ abs_nonneg _)
  exact ((le_inv_mul_iff₀ hε).mpr (by linarith)).trans
    (mul_le_mul_of_nonneg_left hbN (inv_nonneg.mpr hε.le))

private lemma tendstoInMeasure_of_sub_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : ℕ → Ω → ℝ} {a : ℝ}
    (hsub : TendstoInMeasure μ (fun N ω ↦ X N ω - Y N ω) atTop 0)
    (hY : TendstoInMeasure μ Y atTop (fun _ ↦ a)) :
    TendstoInMeasure μ X atTop (fun _ ↦ a) := by
  rw [tendstoInMeasure_iff_measureReal_dist] at hsub hY ⊢
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_)
    (by simpa only [Pi.zero_apply, add_zero] using
      (hsub (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε)))
  have hsub_set : {ω | ε ≤ dist (X N ω) a} ⊆
      {ω | ε / 2 ≤ dist (X N ω - Y N ω) 0} ∪ {ω | ε / 2 ≤ dist (Y N ω) a} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, Set.mem_union] at hω ⊢
    by_contra! hlt
    have htri := abs_add_le (X N ω - Y N ω) (Y N ω - a)
    have heq : X N ω - a = (X N ω - Y N ω) + (Y N ω - a) := by ring
    rw [heq] at hω; linarith [hlt.1, hlt.2]
  exact (measureReal_mono hsub_set).trans (measureReal_union_le _ _)

private lemma integrable_errorDiffSampleCov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (N h : ℕ) :
    Integrable (fun ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h) μ := by
  have hd := isWeaklyStationary_diffSeries hε
  have heq : (fun ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h) = fun ω ↦ (N : ℝ)⁻¹ *
      ∑ t ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ)),
        diffSeries ε t ω * diffSeries ε (t + (h : ℤ)) ω := by
    ext ω; simp [errorDiffSampleCov_def, diffSeries_apply]
  rw [heq]
  exact (integrable_finsetSum _ fun t _ ↦
    (hd.memLp t).integrable_mul (hd.memLp (t + (h : ℤ)))).const_mul _

private lemma integrable_linearSampleAutocov {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (N k : ℕ) :
    Integrable (fun ω ↦ linearSampleAutocov ε N k ω) μ := by
  simp only [linearSampleAutocov_def]
  exact (integrable_finsetSum _ fun t _ ↦
    (hε.memLp t).integrable_mul (hε.memLp (t + (k : ℤ)))).const_mul _

end Helpers

/-! ### 2. Differenced Causal Linear Filter Representation -/

section DiffLinearFilter

/-- First-differenced transfer filter $\psi^d_0 = \psi_0$, $\psi^d_k = \psi_k - \psi_{k-1}$
for $k \ge 1$ associated with an $\mathrm{AR}(p)$ characteristic polynomial $\Phi(X)$. -/
noncomputable def diffLinearFilter {p : ℕ} (ϕ : Fin p → ℝ) : ℕ → ℝ := fun k ↦
  if k = 0 then armaTransferCoeff (arCharPoly ϕ) 1 0
  else armaTransferCoeff (arCharPoly ϕ) 1 k - armaTransferCoeff (arCharPoly ϕ) 1 (k - 1)

/-- Definitional equality for `diffLinearFilter`. -/
theorem diffLinearFilter_def {p : ℕ} (ϕ : Fin p → ℝ) :
    diffLinearFilter ϕ = fun k ↦
      if k = 0 then armaTransferCoeff (arCharPoly ϕ) 1 0
      else armaTransferCoeff (arCharPoly ϕ) 1 k - armaTransferCoeff (arCharPoly ϕ) 1 (k - 1) := by
  rfl

/-- Initial value $\psi^d_0 = 1$ of `diffLinearFilter`. -/
@[simp, grind =]
theorem diffLinearFilter_zero {p : ℕ} (ϕ : Fin p → ℝ) : diffLinearFilter ϕ 0 = 1 := by
  rw [diffLinearFilter_def]; simp [armaTransferCoeff_zero (coeff_arCharPoly_zero ϕ) 1]

/-- Successor value $\psi^d_{k+1} = \psi_{k+1} - \psi_k$ of `diffLinearFilter`. -/
@[simp, grind =]
theorem diffLinearFilter_succ {p : ℕ} (ϕ : Fin p → ℝ) (k : ℕ) :
    diffLinearFilter ϕ (k + 1) =
      armaTransferCoeff (arCharPoly ϕ) 1 (k + 1) - armaTransferCoeff (arCharPoly ϕ) 1 k := by
  simp [diffLinearFilter_def]

/-- Absolute summability $\sum_{k=0}^\infty |\psi^d_k| < \infty$ of `diffLinearFilter ϕ` for any
causal $\mathrm{AR}(p)$ characteristic polynomial. -/
theorem summable_abs_diffLinearFilter {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) :
    Summable (fun k : ℕ ↦ |diffLinearFilter ϕ k|) := by
  have hψ := hϕ.summable_abs_armaTransferCoeff 1
  have hshift : Summable (fun k : ℕ ↦ |armaTransferCoeff (arCharPoly ϕ) 1 (k - 1)|) :=
    (summable_nat_add_iff 1).mp (by simpa using hψ)
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) (hψ.add hshift)
  rcases k with _ | k
  · rw [diffLinearFilter_def]; simp only [↓reduceIte, Nat.zero_sub]
    linarith [abs_nonneg (armaTransferCoeff (arCharPoly ϕ) 1 0)]
  · rw [diffLinearFilter_succ]
    exact (abs_sub _ _).trans (by simp only [Nat.add_sub_cancel]; exact le_rfl)

/-- Almost-sure representation of the first differences $d_t = \epsilon_t - \epsilon_{t-1}$ of a
causal $\mathrm{AR}(p)$ process as `causalLinearProcess (diffLinearFilter ϕ) Z`. -/
theorem diffSeries_causalLinearProcess_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) :
    ∀ᵐ ω ∂μ, ∀ t : ℤ,
      diffSeries (fun s ↦ causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z s ω) t =
        causalLinearProcess (diffLinearFilter ϕ) Z t ω := by
  rw [ae_all_iff]
  intro t
  have hψ := hϕ.summable_abs_armaTransferCoeff 1
  filter_upwards [hZ.ae_summable_mul_lag hψ t, hZ.ae_summable_mul_lag hψ (t - 1),
    hZ.ae_summable_mul_lag (summable_abs_diffLinearFilter hϕ) t] with ω ht ht1 htd
  simp only [diffSeries_apply, causalLinearProcess_apply]
  rw [ht.tsum_eq_zero_add, htd.tsum_eq_zero_add]
  have hs1 := (summable_nat_add_iff 1).mpr ht
  have hs2 : Summable (fun k : ℕ ↦
      armaTransferCoeff (arCharPoly ϕ) 1 k * Z (t - ((k + 1 : ℕ) : ℤ)) ω) :=
    ht1.congr fun k ↦ by congr 2; push_cast; ring
  have hrew : ∑' j : ℕ, armaTransferCoeff (arCharPoly ϕ) 1 j * Z (t - 1 - (j : ℤ)) ω =
      ∑' k : ℕ, armaTransferCoeff (arCharPoly ϕ) 1 k * Z (t - ((k + 1 : ℕ) : ℤ)) ω :=
    tsum_congr fun k ↦ by congr 2; push_cast; ring
  have htail :
      (∑' k : ℕ, armaTransferCoeff (arCharPoly ϕ) 1 (k + 1) * Z (t - ((k + 1 : ℕ) : ℤ)) ω) -
        ∑' j : ℕ, armaTransferCoeff (arCharPoly ϕ) 1 j * Z (t - 1 - (j : ℤ)) ω =
      ∑' k : ℕ, diffLinearFilter ϕ (k + 1) * Z (t - ((k + 1 : ℕ) : ℤ)) ω := by
    rw [hrew, ← hs1.tsum_sub hs2]
    exact tsum_congr fun k ↦ by rw [diffLinearFilter_succ]; ring
  rw [show diffLinearFilter ϕ 0 = armaTransferCoeff (arCharPoly ϕ) 1 0 by
    rw [diffLinearFilter_def]; simp, Nat.cast_zero, sub_zero]
  linarith

end DiffLinearFilter

/-! ### 3. Yule–Walker Difference Equations for All Causal AR(p) Orders -/

section CausalARYuleWalkerSystem

/-- Full Yule–Walker difference system $\mathbf{M}\boldsymbol{\phi} = \boldsymbol{\rho}_d$ for
any causal $\mathrm{AR}(p)$ process of order $p \ge 1$ with $\sigma^2 > 0$. -/
theorem yuleWalkerDiffMatrix_mulVec_eq_rhs_causalAR {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (hσ : 0 < σSq) {p : ℕ} (hp : 1 ≤ p)
    {ϕ : Fin p → ℝ} (hϕ : IsCausalARPoly (arCharPoly ϕ)) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    let rd : ℤ → ℝ :=
      fun h ↦ autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0
    (yuleWalkerDiffMatrix p rd).mulVec ϕ = yuleWalkerDiffRhs p rd := by
  intro ε rd
  have hψ := hϕ.summable_abs_armaTransferCoeff 1
  have hε := hZ.isWeaklyStationary_causalLinearProcess hψ
  have hg0_pos : 0 < autocovariance (diffSeries ε) μ 0 := by
    rw [autocovariance_diffSeries_eq_sub_lag_one]
    exact hϕ.autocovariance_sub_lag_one_zero_pos hZ hσ
  rcases hp.eq_or_lt with h1 | hp2
  · subst h1
    have hyw1 : autocovariance ε μ 1 = ϕ 0 * autocovariance ε μ 0 := by
      simpa using hϕ.yuleWalker_autocovariance hZ (by norm_num : 1 ≤ 1) (by norm_num : 1 ≤ 1)
    have hyw2 : autocovariance ε μ 2 = ϕ 0 * autocovariance ε μ 1 := by
      have hrec : ε 2 =ᵐ[μ] (fun ω ↦ ϕ 0 * ε 1 ω) + Z 2 := by
        filter_upwards [hϕ.ar_recursion_ae hZ 2] with ω hω
        simpa [ε, Fin.sum_univ_one] using hω
      rw [autocovariance_apply, TauCeti.covariance_congr_ae hrec EventuallyEq.rfl,
        covariance_add_left ((hε.memLp 1).const_mul (ϕ 0)) (hZ.memLp 2) (hε.memLp 0),
        covariance_const_mul_left, hε.cov_eq_autocovariance 1 0, sub_zero,
        hZ.cov_causalLinearProcess_eq_zero_of_lt hψ (by norm_num : (0 : ℤ) < 2), add_zero]
    have hg0_eq : autocovariance (diffSeries ε) μ 0 =
        2 * autocovariance ε μ 0 - 2 * autocovariance ε μ 1 := by
      rw [autocovariance_diffSeries_eq hε 0, zero_add, zero_sub, hε.autocovariance_neg 1]; ring
    have hg1_eq : autocovariance (diffSeries ε) μ 1 =
        2 * autocovariance ε μ 1 - autocovariance ε μ 2 - autocovariance ε μ 0 := by
      rw [autocovariance_diffSeries_eq hε 1]; dsimp only [ε]; norm_num
    have hdenom : 2 * autocovariance ε μ 0 - 2 * autocovariance ε μ 1 ≠ 0 := by
      linarith [hg0_pos, hg0_eq]
    ext r; fin_cases r
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.zero_eta]
    rw [yuleWalkerDiffMatrix_zero_zero rd 0 0 rfl rfl, yuleWalkerDiffRhs_zero rd 0 rfl]
    dsimp only [rd]
    rw [hg1_eq, hg0_eq, show (2 * autocovariance ε μ 1 - autocovariance ε μ 2 -
        autocovariance ε μ 0) / (2 * autocovariance ε μ 0 - 2 * autocovariance ε μ 1) =
        (ϕ 0 - 1) / 2 by
      rw [hyw1] at hdenom; rw [hyw2, hyw1, div_eq_div_iff hdenom two_ne_zero]; ring]
    ring
  · refine yuleWalkerDiffMatrix_mulVec_eq_rhs hε (by omega) ϕ (fun _ ↦ rfl) hg0_pos.ne'
      (fun h hh ↦ hϕ.yuleWalker_autocovariance hZ (Finset.mem_Icc.mp hh).1
        (Finset.mem_Icc.mp hh).2)
      (fun h hh ↦ ?_)
    simp only [autocovariance_diffSeries_eq_sub_lag_one]
    exact hϕ.yuleWalker_sub_lag_one hZ (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2

end CausalARYuleWalkerSystem

/-! ### 4. Unconditional Consistency in Probability of AR(p) Changepoint Estimators -/

section UnconditionalARConsistency

private lemma autocovariance_diffSeries_pos {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (hσ : 0 < σSq) {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) :
    0 < autocovariance
      (diffSeries (causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z)) μ 0 := by
  rw [autocovariance_diffSeries_eq_sub_lag_one]
  exact hϕ.autocovariance_sub_lag_one_zero_pos hZ hσ

private lemma posDef_toeplitz_diffSeries {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ : IsWhiteNoise Z σSq μ) (hσ : 0 < σSq) {p : ℕ} {ϕ : Fin p → ℝ}
    (hϕ : IsCausalARPoly (arCharPoly ϕ)) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    (Matrix.toeplitz p (fun h : ℤ ↦
      autocovariance (diffSeries ε) μ h / autocovariance (diffSeries ε) μ 0)).PosDef := by
  intro ε
  simp_rw [autocovariance_diffSeries_eq_sub_lag_one]
  exact hϕ.posDef_toeplitz_sub_lag_one_autocorrelation hZ hσ p

/-- Any strictly monotone sequence of $m$ changepoint times in $\{2, \dots, N\}$ satisfies
$m \le N$. -/
theorem card_le_of_strictMono_Ioc {m N : ℕ} {τ : Fin m → ℕ} (hτ : StrictMono τ)
    (hbounds : ∀ i : Fin m, 1 < τ i ∧ τ i ≤ N) : m ≤ N := by
  have hcard : (Finset.univ : Finset (Fin m)).card ≤ (Finset.Ioc 1 N).card :=
    Finset.card_le_card_of_injOn τ
      (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_Ioc.mpr (hbounds i)))
      (fun _ _ _ _ h ↦ hτ.injective h)
  rw [Finset.card_univ, Fintype.card_fin, Nat.card_Ioc] at hcard
  exact hcard.trans (Nat.sub_le N 1)

/-- Consistency in probability of `errorDiffSampleCov` for any causal $\mathrm{AR}(p)$ process
driven by zero-mean i.i.d. innovations with finite fourth moment. -/
theorem tendstoInMeasure_errorDiffSampleCov_ar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    {p : ℕ} {ϕ : Fin p → ℝ} (hϕ : IsCausalARPoly (arCharPoly ϕ)) (h : ℕ) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    TendstoInMeasure μ (fun N ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ)) := by
  intro ε
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hd := isWeaklyStationary_diffSeries
    (hWN.isWeaklyStationary_causalLinearProcess (hϕ.summable_abs_armaTransferCoeff 1))
  have hae := diffSeries_causalLinearProcess_ae_eq hWN hϕ
  have hcov_eq : autocovariance (diffSeries ε) μ (h : ℤ) =
      autocovariance (causalLinearProcess (diffLinearFilter ϕ) Z) μ (h : ℤ) := by
    rw [autocovariance_apply, autocovariance_apply]
    exact TauCeti.covariance_congr_ae
      (hae.mono fun ω hω ↦ (diffSeries_eval_eq ε _ ω).symm.trans (hω (h : ℤ)))
      (hae.mono fun ω hω ↦ (diffSeries_eval_eq ε 0 ω).symm.trans (hω 0))
  have hlin_d : TendstoInMeasure μ (fun N ω ↦ linearSampleAutocov (diffSeries ε) N h ω) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ)) := by
    have hbase := tendstoInMeasure_linearSampleAutocov hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      (summable_abs_diffLinearFilter hϕ) h
    rw [← hcov_eq] at hbase
    refine hbase.congr_left fun N ↦ ?_
    filter_upwards [hae] with ω hω
    simp only [linearSampleAutocov_apply]
    exact congrArg _ (Finset.sum_congr rfl fun t _ ↦ by
      rw [(diffSeries_eval_eq ε t ω).symm.trans (hω t),
        (diffSeries_eval_eq ε (t + (h : ℤ)) ω).symm.trans (hω (t + (h : ℤ)))])
  have hdiff_pt (N : ℕ) (hN : h + 1 ≤ N) (ω : Ω) :
      errorDiffSampleCov (fun t ↦ ε t ω) N h - linearSampleAutocov (diffSeries ε) N h ω =
        -(N : ℝ)⁻¹ * (diffSeries ε 1 ω * diffSeries ε (1 + (h : ℤ)) ω) := by
    rw [errorDiffSampleCov_def, linearSampleAutocov_apply,
      sum_Icc_cons (by omega : (1 : ℤ) ≤ (N : ℤ) - (h : ℤ)), show (1 : ℤ) + 1 = 2 by rfl]
    simp only [diffSeries_eval_eq]; ring
  let C : ℝ := ∫ ω, |diffSeries ε 1 ω * diffSeries ε (1 + (h : ℤ)) ω| ∂μ
  refine tendstoInMeasure_of_sub_zero ?_ hlin_d
  refine tendstoInMeasure_zero_of_tendsto_integral_abs_le (b := fun N : ℕ ↦ (N : ℝ)⁻¹ * C)
    ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (h + 1)] with N hN
    rw [show (fun ω ↦ errorDiffSampleCov (fun t ↦ ε t ω) N h -
        linearSampleAutocov (diffSeries ε) N h ω) =
        fun ω ↦ -(N : ℝ)⁻¹ * (diffSeries ε 1 ω * diffSeries ε (1 + (h : ℤ)) ω) from
      funext (hdiff_pt N hN)]
    exact ((hd.memLp 1).integrable_mul (hd.memLp (1 + (h : ℤ)))).const_mul _
  · filter_upwards [eventually_ge_atTop (h + 1)] with N hN
    have hpt : (fun ω ↦ |errorDiffSampleCov (fun t ↦ ε t ω) N h -
          linearSampleAutocov (diffSeries ε) N h ω|) =
        fun ω ↦ (N : ℝ)⁻¹ * |diffSeries ε 1 ω * diffSeries ε (1 + (h : ℤ)) ω| := by
      ext ω
      rw [hdiff_pt N hN ω, abs_mul, abs_neg, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
    rw [hpt, integral_const_mul]
  · simpa only [Function.comp_apply, zero_mul] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C

/-- Unconditional weak consistency $\hat{\gamma}_d(h) \to \gamma_d(h)$ in probability for a
changepoint-contaminated causal $\mathrm{AR}(p)$ series when $m(N)/N \to 0$. -/
theorem tendstoInMeasure_sampleDiffCov_ar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    {p : ℕ} {ϕ : Fin p → ℝ} (hϕ : IsCausalARPoly (arCharPoly ϕ))
    {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ} {μSeg : ∀ N, Fin (m N + 1) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ N, StrictMono (τ N))
    (hτ_bounds : ∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N)
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0)) (h : ℕ) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    TendstoInMeasure μ
      (fun N ω ↦ sampleDiffCov (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ)) := by
  intro ε
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hε := hWN.isWeaklyStationary_causalLinearProcess (hϕ.summable_abs_armaTransferCoeff 1)
  have hm_le : ∀ᶠ N in atTop, m N ≤ N :=
    Eventually.of_forall fun N ↦ card_le_of_strictMono_Ioc (hτ N) (hτ_bounds N)
  exact tendstoInMeasure_of_sub_zero
    (tendstoInMeasure_sampleDiffCov_sub_errorDiffSampleCov_of_div_nat
      hε hB hτ hjump hm_le hm_div h)
    (tendstoInMeasure_errorDiffSampleCov_ar hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4 hϕ h)

/-- Unconditional weak consistency $\hat{\rho}_d(h) \to \rho_d(h)$ in probability for a
changepoint-contaminated causal $\mathrm{AR}(p)$ series with $\sigma^2 > 0$ and $m(N)/N \to 0$. -/
theorem tendstoInMeasure_sampleDiffCorr_ar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hσ : 0 < σSq) {p : ℕ} {ϕ : Fin p → ℝ} (hϕ : IsCausalARPoly (arCharPoly ϕ))
    {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ} {μSeg : ∀ N, Fin (m N + 1) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ N, StrictMono (τ N))
    (hτ_bounds : ∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N)
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0)) (h : ℕ) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    TendstoInMeasure μ
      (fun N ω ↦ sampleDiffCorr (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N h) atTop
      (fun _ ↦ autocovariance (diffSeries ε) μ (h : ℤ) / autocovariance (diffSeries ε) μ 0) := by
  intro ε
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hε := hWN.isWeaklyStationary_causalLinearProcess (hϕ.summable_abs_armaTransferCoeff 1)
  have hm_le : ∀ᶠ N in atTop, m N ≤ N :=
    Eventually.of_forall fun N ↦ card_le_of_strictMono_Ioc (hτ N) (hτ_bounds N)
  exact tendstoInMeasure_sampleDiffCorr hε hB hτ hjump hm_le hm_div
    (fun l _ ↦ tendstoInMeasure_errorDiffSampleCov_ar hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hϕ l)
    (autocovariance_diffSeries_pos hWN hσ hϕ) (le_refl h)

/-- Unconditional weak consistency $\hat{\boldsymbol{\phi}}_N \to \boldsymbol{\phi}$ in
probability for the Yule–Walker difference estimator of any changepoint-contaminated causal
$\mathrm{AR}(p)$ series with $\sigma^2 > 0$ and $m(N)/N \to 0$. -/
theorem tendstoInMeasure_yuleWalkerDiffEstimator_ar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hσ : 0 < σSq) {p : ℕ} {ϕ : Fin p → ℝ} (hϕ : IsCausalARPoly (arCharPoly ϕ))
    {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ} {μSeg : ∀ N, Fin (m N + 1) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ N, StrictMono (τ N))
    (hτ_bounds : ∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N)
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0)) (j : Fin p) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    TendstoInMeasure μ
      (fun N ω ↦
        yuleWalkerDiffEstimator p (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N j)
      atTop (fun _ ↦ ϕ j) := by
  intro ε
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hε := hWN.isWeaklyStationary_causalLinearProcess (hϕ.summable_abs_armaTransferCoeff 1)
  have hm_le : ∀ᶠ N in atTop, m N ≤ N :=
    Eventually.of_forall fun N ↦ card_le_of_strictMono_Ioc (hτ N) (hτ_bounds N)
  have hp : 1 ≤ p := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
  exact tendstoInMeasure_yuleWalkerDiffEstimator hε hB hτ hjump hm_le hm_div ϕ
    (fun l _ ↦ tendstoInMeasure_errorDiffSampleCov_ar hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hϕ l)
    (autocovariance_diffSeries_pos hWN hσ hϕ) (posDef_toeplitz_diffSeries hWN hσ hϕ)
    (yuleWalkerDiffMatrix_mulVec_eq_rhs_causalAR hWN hσ hp hϕ) j

/-- Unconditional weak consistency $\hat{\sigma}^2_N \to \sigma^2$ in probability for the
repaired innovation-variance estimator of any changepoint-contaminated causal $\mathrm{AR}(p)$
series ($p \ge 1$) with $\sigma^2 > 0$ and $m(N)/N \to 0$. -/
theorem tendstoInMeasure_repairedSigmaSqEstimator_ar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : ℤ → Ω → ℝ} {σSq : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_ident : ∀ t : ℤ, IdentDistrib (Z t) (Z 0) μ μ)
    (hZ_mean : ∫ ω, Z 0 ω ∂μ = 0) (hZ_var : Var[Z 0; μ] = σSq) (hZ_mem4 : MemLp (Z 0) 4 μ)
    (hσ : 0 < σSq) {p : ℕ} (hp : 1 ≤ p) {ϕ : Fin p → ℝ} (hϕ : IsCausalARPoly (arCharPoly ϕ))
    {m : ℕ → ℕ} {τ : ∀ N, Fin (m N) → ℕ} {μSeg : ∀ N, Fin (m N + 1) → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ N, StrictMono (τ N))
    (hτ_bounds : ∀ N (i : Fin (m N)), 1 < τ N i ∧ τ N i ≤ N)
    (hjump : ∀ N (k : Fin (m N)), |μSeg N k.succ - μSeg N k.castSucc| ≤ B)
    (hm_div : Tendsto (fun N : ℕ ↦ (m N : ℝ) / (N : ℝ)) atTop (𝓝 0)) :
    let ε := causalLinearProcess (armaTransferCoeff (arCharPoly ϕ) 1) Z
    TendstoInMeasure μ
      (fun N ω ↦
        repairedSigmaSqEstimator p (fun t ↦ meanShiftProcess (τ N) (μSeg N) ε t ω) N)
      atTop (fun _ ↦ σSq) := by
  intro ε
  have hWN := iid_isWhiteNoise hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
  have hε := hWN.isWeaklyStationary_causalLinearProcess (hϕ.summable_abs_armaTransferCoeff 1)
  have hm_le : ∀ᶠ N in atTop, m N ≤ N :=
    Eventually.of_forall fun N ↦ card_le_of_strictMono_Ioc (hτ N) (hτ_bounds N)
  have hσ_eq :
      σSq = (∑ j : Fin p, ϕ j * autocovariance (diffSeries ε) μ (j.1 : ℤ)) -
        autocovariance (diffSeries ε) μ 1 := by
    simp_rw [autocovariance_diffSeries_eq_sub_lag_one]
    exact hϕ.sigmaSq_eq_sub_lag_one_autocovariance hWN
  exact tendstoInMeasure_repairedSigmaSqEstimator hε hB hτ hjump hm_le hm_div hp ϕ σSq
    (fun l _ ↦ tendstoInMeasure_errorDiffSampleCov_ar hZ_indep hZ_ident hZ_mean hZ_var hZ_mem4
      hϕ l)
    (autocovariance_diffSeries_pos hWN hσ hϕ) (posDef_toeplitz_diffSeries hWN hσ hϕ)
    (yuleWalkerDiffMatrix_mulVec_eq_rhs_causalAR hWN hσ hp hϕ) hσ_eq

end UnconditionalARConsistency

/-! ### 5. O(N^(-1/2)) Boundary Equivalence for Weakly Stationary Processes -/

section BoundaryEquivalence

private lemma sum_Icc_shift_one (f : ℤ → ℝ) (b : ℤ) :
    ∑ t ∈ Finset.Icc (2 : ℤ) b, f (t - 1) = ∑ s ∈ Finset.Icc (1 : ℤ) (b - 1), f s := by
  refine Finset.sum_bij (fun t _ ↦ t - 1) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Icc] at ht ⊢; omega
  · simp only [Finset.mem_Icc] at hs
    exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

private lemma integral_abs_mul_le_of_isWeaklyStationary {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (a b : ℤ) :
    ∫ ω, |ε a ω * ε b ω| ∂μ ≤ autocovariance ε μ 0 + (∫ ω, ε 0 ω ∂μ) ^ 2 := by
  have hsq_eq : ∀ t : ℤ, ∫ ω, (ε t ω) ^ 2 ∂μ =
      autocovariance ε μ 0 + (∫ ω, ε 0 ω ∂μ) ^ 2 := fun t ↦ by
    have hv := variance_eq_sub (hε.memLp t)
    rw [← hε.autocovariance_zero_eq_variance t, hε.integral_eq t] at hv
    simp only [Pi.pow_apply] at hv; linarith
  have hpt : ∀ ω, |ε a ω * ε b ω| ≤ (1 / 2 : ℝ) * ((ε a ω) ^ 2 + (ε b ω) ^ 2) := fun ω ↦ by
    rw [abs_mul]; nlinarith [sq_nonneg (|ε a ω| - |ε b ω|), sq_abs (ε a ω), sq_abs (ε b ω)]
  have hmono := integral_mono ((hε.memLp a).integrable_mul (hε.memLp b)).abs
    (((hε.memLp a).integrable_sq.add (hε.memLp b).integrable_sq).const_mul (1 / 2)) hpt
  simp only [Pi.add_apply, Pi.mul_apply] at hmono
  rw [integral_const_mul, integral_add (hε.memLp a).integrable_sq (hε.memLp b).integrable_sq,
    hsq_eq a, hsq_eq b] at hmono
  linarith

private lemma integral_four_abs_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ}
    (hε : IsWeaklyStationary ε μ) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℤ) :
    Integrable (fun ω ↦ |ε a₁ ω * ε b₁ ω| + |ε a₂ ω * ε b₂ ω| +
        |ε a₃ ω * ε b₃ ω| + |ε a₄ ω * ε b₄ ω|) μ ∧
      ∫ ω, (|ε a₁ ω * ε b₁ ω| + |ε a₂ ω * ε b₂ ω| +
        |ε a₃ ω * ε b₃ ω| + |ε a₄ ω * ε b₄ ω|) ∂μ ≤
        4 * (autocovariance ε μ 0 + (∫ ω, ε 0 ω ∂μ) ^ 2) := by
  have hi (a b : ℤ) : Integrable (fun ω ↦ |ε a ω * ε b ω|) μ :=
    ((hε.memLp a).integrable_mul (hε.memLp b)).abs
  have hi1 := hi a₁ b₁; have hi2 := hi a₂ b₂; have hi3 := hi a₃ b₃; have hi4 := hi a₄ b₄
  refine ⟨((hi1.add hi2).add hi3).add hi4, ?_⟩
  have ha1 := integral_add ((hi1.add hi2).add hi3) hi4
  have ha2 := integral_add (hi1.add hi2) hi3
  have ha3 := integral_add hi1 hi2
  simp only [Pi.add_apply] at ha1 ha2 ha3
  rw [ha1, ha2, ha3]
  linarith [integral_abs_mul_le_of_isWeaklyStationary hε a₁ b₁,
    integral_abs_mul_le_of_isWeaklyStationary hε a₂ b₂,
    integral_abs_mul_le_of_isWeaklyStationary hε a₃ b₃,
    integral_abs_mul_le_of_isWeaklyStationary hε a₄ b₄]

private lemma errorDiffSampleCov_sub_linearSampleAutocov_eq {Ω : Type*} (ε : ℤ → Ω → ℝ)
    {N h : ℕ} (hN : h + 2 ≤ N) (ω : Ω) :
    |errorDiffSampleCov (fun t ↦ ε t ω) N h -
        (2 * linearSampleAutocov ε N h ω -
          linearSampleAutocov ε N ((h : ℤ) - 1).natAbs ω -
          linearSampleAutocov ε N (h + 1) ω)| ≤
      (N : ℝ)⁻¹ *
        (|ε 1 ω * ε (1 + (h : ℤ)) ω| + |ε ((N : ℤ) - (h : ℤ)) ω * ε (N : ℤ) ω| +
          |ε 1 ω * ε (h : ℤ) ω| + |ε ((N : ℤ) - (h : ℤ) + 1) ω * ε (N : ℤ) ω|) := by
  let x : ℤ → ℝ := fun t ↦ ε t ω
  let I : Finset ℤ := Finset.Icc (2 : ℤ) ((N : ℤ) - (h : ℤ))
  have hS1 : ∑ t ∈ I, x t * x (t + (h : ℤ)) =
      (∑ s ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ)), x s * x (s + (h : ℤ))) -
        x 1 * x (1 + (h : ℤ)) := by
    rw [sum_Icc_cons (by omega : (1 : ℤ) ≤ (N : ℤ) - (h : ℤ)), show (1 : ℤ) + 1 = 2 by rfl]
    change _ = _ + ∑ t ∈ I, x t * x (t + (h : ℤ)) - _; ring
  have hS2 : ∑ t ∈ I, x (t - 1) * x (t + (h : ℤ) - 1) =
      (∑ s ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (h : ℤ)), x s * x (s + (h : ℤ))) -
        x ((N : ℤ) - (h : ℤ)) * x (N : ℤ) := by
    have hshift := sum_Icc_shift_one (fun s ↦ x s * x (s + (h : ℤ))) ((N : ℤ) - (h : ℤ))
    have hsnoc := sum_Icc_snoc (by omega : (1 : ℤ) ≤ (N : ℤ) - (h : ℤ))
      (fun s ↦ x s * x (s + (h : ℤ)))
    have hcongr : ∑ t ∈ I, x (t - 1) * x (t + (h : ℤ) - 1) =
        ∑ t ∈ I, x (t - 1) * x (t - 1 + (h : ℤ)) :=
      Finset.sum_congr rfl fun t _ ↦ by congr 2; ring
    rw [hcongr, hshift, hsnoc, show (N : ℤ) - (h : ℤ) + (h : ℤ) = (N : ℤ) by ring]; ring
  have hS4 : ∑ t ∈ I, x (t - 1) * x (t + (h : ℤ)) =
      ∑ s ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - ((h + 1 : ℕ) : ℤ)),
        x s * x (s + ((h + 1 : ℕ) : ℤ)) := by
    have hshift := sum_Icc_shift_one (fun s ↦ x s * x (s + ((h + 1 : ℕ) : ℤ))) ((N : ℤ) - (h : ℤ))
    rw [show (N : ℤ) - (h : ℤ) - 1 = (N : ℤ) - ((h + 1 : ℕ) : ℤ) by push_cast; ring] at hshift
    exact (Finset.sum_congr rfl fun t _ ↦ by congr 2; push_cast; ring).trans hshift
  have hsplit : ∑ t ∈ I, diffSeries x t * diffSeries x (t + (h : ℤ)) =
      (∑ t ∈ I, x t * x (t + (h : ℤ))) + (∑ t ∈ I, x (t - 1) * x (t + (h : ℤ) - 1)) -
        (∑ t ∈ I, x t * x (t + (h : ℤ) - 1)) - (∑ t ∈ I, x (t - 1) * x (t + (h : ℤ))) := by
    simp only [diffSeries_apply]
    rw [Finset.sum_congr rfl (fun t _ ↦ by ring : ∀ t ∈ I,
      (x t - x (t - 1)) * (x (t + (h : ℤ)) - x (t + (h : ℤ) - 1)) =
        x t * x (t + (h : ℤ)) + x (t - 1) * x (t + (h : ℤ) - 1) -
          x t * x (t + (h : ℤ) - 1) - x (t - 1) * x (t + (h : ℤ))),
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hInv_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  rcases h with _ | k
  · have hnat0 : (((0 : ℕ) : ℤ) - 1).natAbs = 1 := by decide
    have hS3 : ∑ t ∈ I, x t * x (t + ((0 : ℕ) : ℤ) - 1) =
        ∑ s ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - ((1 : ℕ) : ℤ)), x s * x (s + ((1 : ℕ) : ℤ)) := by
      have hcongr : ∑ t ∈ I, x t * x (t + ((0 : ℕ) : ℤ) - 1) =
          ∑ t ∈ I, x (t - 1) * x (t - 1 + 1) :=
        Finset.sum_congr rfl fun t _ ↦ by
          rw [show t + ((0 : ℕ) : ℤ) - 1 = t - 1 by simp, show t - 1 + 1 = t by ring, mul_comm]
      simpa [I] using hcongr.trans (sum_Icc_shift_one (fun s ↦ x s * x (s + 1)) (N : ℤ))
    have heq_diff :
        errorDiffSampleCov (fun t ↦ ε t ω) N 0 -
            (2 * linearSampleAutocov ε N 0 ω -
              linearSampleAutocov ε N (((0 : ℕ) : ℤ) - 1).natAbs ω -
              linearSampleAutocov ε N (0 + 1) ω) =
          (N : ℝ)⁻¹ * (-(x 1 * x (1 + ((0 : ℕ) : ℤ))) -
            x ((N : ℤ) - ((0 : ℕ) : ℤ)) * x (N : ℤ)) := by
      rw [errorDiffSampleCov_def, linearSampleAutocov_apply, linearSampleAutocov_apply,
        linearSampleAutocov_apply, hnat0]
      change (N : ℝ)⁻¹ * ∑ t ∈ I, diffSeries x t * diffSeries x (t + ((0 : ℕ) : ℤ)) - _ = _
      rw [hsplit, hS1, hS2, hS3, hS4]; ring
    rw [heq_diff, abs_mul, abs_of_nonneg hInv_nn]
    refine mul_le_mul_of_nonneg_left ?_ hInv_nn
    dsimp only [x]; simp only [Nat.cast_zero, add_zero, sub_zero]
    linarith [abs_sub (-(ε 1 ω * ε 1 ω)) (ε (N : ℤ) ω * ε (N : ℤ) ω),
      abs_neg (ε 1 ω * ε 1 ω), abs_nonneg (ε 1 ω * ε 0 ω),
      abs_nonneg (ε ((N : ℤ) + 1) ω * ε (N : ℤ) ω)]
  · have hnatk : (((k + 1 : ℕ) : ℤ) - 1).natAbs = k := by omega
    have hS3 : ∑ t ∈ I, x t * x (t + ((k + 1 : ℕ) : ℤ) - 1) =
        (∑ s ∈ Finset.Icc (1 : ℤ) ((N : ℤ) - (k : ℤ)), x s * x (s + (k : ℤ))) -
          x 1 * x ((k + 1 : ℕ) : ℤ) - x ((N : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) * x (N : ℤ) := by
      rw [sum_Icc_cons (by omega : (1 : ℤ) ≤ (N : ℤ) - (k : ℤ)), show (1 : ℤ) + 1 = 2 by rfl,
        sum_Icc_snoc (by omega : (2 : ℤ) ≤ (N : ℤ) - (k : ℤ))]
      have hmid : ∑ t ∈ Finset.Icc (2 : ℤ) ((N : ℤ) - (k : ℤ) - 1), x t * x (t + (k : ℤ)) =
          ∑ t ∈ I, x t * x (t + ((k + 1 : ℕ) : ℤ) - 1) := by
        rw [show (N : ℤ) - (k : ℤ) - 1 = (N : ℤ) - ((k + 1 : ℕ) : ℤ) by push_cast; ring]
        exact Finset.sum_congr rfl fun t _ ↦ by congr 2; push_cast; ring
      have h1 : x 1 * x (1 + (k : ℤ)) = x 1 * x ((k + 1 : ℕ) : ℤ) := by
        congr 2; push_cast; ring
      have h2 : x ((N : ℤ) - (k : ℤ)) * x ((N : ℤ) - (k : ℤ) + (k : ℤ)) =
          x ((N : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) * x (N : ℤ) := by
        congr 2 <;> (push_cast; ring)
      rw [hmid, h1, h2]; ring
    have heq_diff :
        errorDiffSampleCov (fun t ↦ ε t ω) N (k + 1) -
            (2 * linearSampleAutocov ε N (k + 1) ω -
              linearSampleAutocov ε N (((k + 1 : ℕ) : ℤ) - 1).natAbs ω -
              linearSampleAutocov ε N (k + 1 + 1) ω) =
          (N : ℝ)⁻¹ * (-(x 1 * x (1 + ((k + 1 : ℕ) : ℤ))) -
            x ((N : ℤ) - ((k + 1 : ℕ) : ℤ)) * x (N : ℤ) +
            x 1 * x ((k + 1 : ℕ) : ℤ) + x ((N : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) * x (N : ℤ)) := by
      rw [errorDiffSampleCov_def, linearSampleAutocov_apply, linearSampleAutocov_apply,
        linearSampleAutocov_apply, hnatk]
      change (N : ℝ)⁻¹ * ∑ t ∈ I, diffSeries x t * diffSeries x (t + ((k + 1 : ℕ) : ℤ)) - _ = _
      rw [hsplit, hS1, hS2, hS3, hS4]; ring
    rw [heq_diff, abs_mul, abs_of_nonneg hInv_nn]
    refine mul_le_mul_of_nonneg_left ?_ hInv_nn
    set a := x 1 * x (1 + ((k + 1 : ℕ) : ℤ))
    set b := x ((N : ℤ) - ((k + 1 : ℕ) : ℤ)) * x (N : ℤ)
    set c := x 1 * x ((k + 1 : ℕ) : ℤ)
    set d := x ((N : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) * x (N : ℤ)
    linarith [abs_add_le (-a - b + c) d, abs_add_le (-a - b) c, abs_sub (-a) b, abs_neg a]

/-- $O_{L^1}(N^{-1/2})$ boundary equivalence in probability between `errorDiffSampleCov` and the
second-difference linear combination of `linearSampleAutocov` for any weakly stationary
process. -/
theorem tendstoInMeasure_sqrt_mul_errorDiffSampleCov_sub_linearSampleAutocov
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ε : ℤ → Ω → ℝ} (hε : IsWeaklyStationary ε μ) (h : ℕ) :
    TendstoInMeasure μ
      (fun (N : ℕ) (ω : Ω) ↦ Real.sqrt (N : ℝ) *
        (errorDiffSampleCov (fun t ↦ ε t ω) N h -
          (2 * linearSampleAutocov ε N h ω -
            linearSampleAutocov ε N ((h : ℤ) - 1).natAbs ω -
            linearSampleAutocov ε N (h + 1) ω))) atTop 0 := by
  let M : ℝ := 4 * (autocovariance ε μ 0 + (∫ ω, ε 0 ω ∂μ) ^ 2)
  have hInt (N : ℕ) : Integrable (fun ω ↦ Real.sqrt (N : ℝ) *
      (errorDiffSampleCov (fun t ↦ ε t ω) N h -
        (2 * linearSampleAutocov ε N h ω -
          linearSampleAutocov ε N ((h : ℤ) - 1).natAbs ω -
          linearSampleAutocov ε N (h + 1) ω))) μ :=
    ((integrable_errorDiffSampleCov hε N h).sub
      ((((integrable_linearSampleAutocov hε N h).const_mul 2).sub
        (integrable_linearSampleAutocov hε N ((h : ℤ) - 1).natAbs)).sub
        (integrable_linearSampleAutocov hε N (h + 1)))).const_mul _
  refine tendstoInMeasure_zero_of_tendsto_integral_abs_le
    (b := fun N : ℕ ↦ M * (Real.sqrt (N : ℝ))⁻¹) (Eventually.of_forall hInt) ?_ ?_
  · filter_upwards [eventually_ge_atTop (h + 2)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    obtain ⟨hIntSum, hSumBd⟩ := integral_four_abs_mul_le hε
      1 (1 + (h : ℤ)) ((N : ℤ) - (h : ℤ)) (N : ℤ) 1 (h : ℤ) ((N : ℤ) - (h : ℤ) + 1) (N : ℤ)
    have hpt : ∀ ω, |Real.sqrt (N : ℝ) *
          (errorDiffSampleCov (fun t ↦ ε t ω) N h -
            (2 * linearSampleAutocov ε N h ω -
              linearSampleAutocov ε N ((h : ℤ) - 1).natAbs ω -
              linearSampleAutocov ε N (h + 1) ω))| ≤
        (Real.sqrt (N : ℝ))⁻¹ *
          (|ε 1 ω * ε (1 + (h : ℤ)) ω| + |ε ((N : ℤ) - (h : ℤ)) ω * ε (N : ℤ) ω| +
            |ε 1 ω * ε (h : ℤ) ω| + |ε ((N : ℤ) - (h : ℤ) + 1) ω * ε (N : ℤ) ω|) := fun ω ↦ by
      rw [abs_mul, abs_of_pos hsqrt_pos]
      have hmul := mul_le_mul_of_nonneg_left
        (errorDiffSampleCov_sub_linearSampleAutocov_eq ε hN ω) hsqrt_pos.le
      have hsqrt_inv : Real.sqrt (N : ℝ) * (N : ℝ)⁻¹ = (Real.sqrt (N : ℝ))⁻¹ := by
        rw [mul_inv_eq_iff_eq_mul₀ hNpos.ne', eq_comm, inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne',
          Real.mul_self_sqrt hNpos.le]
      rwa [← mul_assoc, hsqrt_inv] at hmul
    have hmono := integral_mono (hInt N).abs (hIntSum.const_mul (Real.sqrt (N : ℝ))⁻¹) hpt
    rw [integral_const_mul] at hmono
    exact hmono.trans ((mul_le_mul_of_nonneg_left hSumBd (inv_nonneg.mpr hsqrt_pos.le)).trans_eq
      (mul_comm _ _))
  · simpa only [Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop)).const_mul M

end BoundaryEquivalence

end Papers.arxiv_2102_10669

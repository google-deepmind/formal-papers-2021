module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyue Han, "A Gladyshev theorem for
   trifractional Brownian motion and $n$-th order fractional Brownian motion", arXiv:2105.02385,
   https://arxiv.org/abs/2105.02385, DOI: https://doi.org/10.1214/21-ecp422. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Process.TrifractionalSmoothness
public import Papers.arxiv_2105_02385.GaussianLpConvergence
public import Papers.arxiv_2105_02385.TrifractionalDoubleSumBounds

public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Trifractional Brownian Motion: Main Limit Theorems and Index Estimator

Formalization of Theorem 2.1, Theorem 2.4, Corollary 2.6, and joint non-vacuity instantiations
on the canonical continuous realization (`exists_continuous_isTrifractionalBrownianMotion`) for Han
(`arXiv:2105.02385`).

## Main declarations

* `Papers.arxiv_2105_02385.trifbm_scale_cov`,
  `Papers.arxiv_2105_02385.IsTrifractionalBrownianMotion.scale`:
  `(H * K)`-self-similarity time-scaling invariance of trifractional Brownian covariance.
* `Papers.arxiv_2105_02385.thm_tri_new_a`,
  `Papers.arxiv_2105_02385.thm_tri_new_b`,
  `Papers.arxiv_2105_02385.thm_tri_new`:
  Theorem 2.1, establishing `HasCriticalExponentOn Z P T (2 * H * K)`
  for `H * K < 1 / 2` and `HasCriticalExponentOn Z P T 1` for `1 / 2 ≤ H * K`.
* `Papers.arxiv_2105_02385.thm_tri_ip_a`,
  `Papers.arxiv_2105_02385.thm_tri_ip_b`,
  `Papers.arxiv_2105_02385.thm_tri_ip`:
  Theorem 2.4, establishing non-convergence in probability at `α = 2 * H * K`
  when `H * K < 1 / 2` and `L^p` convergence to a non-constant limit at `α = 1` when
  `1 / 2 < H * K`.
* `Papers.arxiv_2105_02385.cor_estimate`,
  `Papers.arxiv_2105_02385.cor_estimate_estimator`:
  Corollary 2.6, strong consistency of the dyadic self-similarity index
  estimator when `H * K ≤ 1 / 2`.
* `Papers.arxiv_2105_02385.trifractional_exists_thm_and_ip_subcritical`,
  `Papers.arxiv_2105_02385.trifractional_exists_thm_and_ip_critical`:
  joint non-vacuity instantiations on canonical continuous realizations.

## Source correspondence

* `TriGladysehv_210504.tex` (`arXiv:2105.02385`):
  * Theorem 2.1: `Papers.arxiv_2105_02385.thm_tri_new`.
  * Theorem 2.4: `Papers.arxiv_2105_02385.thm_tri_ip`.
  * Corollary 2.6: `Papers.arxiv_2105_02385.cor_estimate`,
    `Papers.arxiv_2105_02385.cor_estimate_estimator`.

## Formalization Notes

None in this module (Theorem 2.1, Theorem 2.4, and Corollary 2.6 hold under the Section 1
centered Gaussian and covariance definition without sample-path continuity; see
`Papers.arxiv_2105_02385.GaussianLpConvergence` and
`Papers.arxiv_2105_02385.TrifractionalBoundaryBounds` for upstream repairs).
-/

namespace Papers.arxiv_2105_02385

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Real

section ScalingAndReductions

/-- Rescaling a process with covariance `trifbmCov H K` by `T > 0` and `(T : ℝ) ^ (-(H * K))`
preserves `trifbmCov H K` via `(H * K)`-self-similarity. -/
theorem trifbm_scale_cov {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) (s t : ℝ≥0) :
    cov[fun ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * s) ω,
        fun ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω; P] = trifbmCov H K s t := by
  rw [covariance_const_mul_left, covariance_const_mul_right, hZ_cov (T * s) (T * t),
    trifbmCov_smul hH0 hK0 T s t]
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hpow :
      (T : ℝ) ^ (-(H * K)) * ((T : ℝ) ^ (-(H * K)) * (T : ℝ) ^ (2 * H * K)) = 1 := by
    rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
    simp [show -(H * K) + (-(H * K) + 2 * H * K) = 0 by ring]
  calc (T : ℝ) ^ (-(H * K)) * ((T : ℝ) ^ (-(H * K)) *
          ((T : ℝ) ^ (2 * H * K) * trifbmCov H K s t))
      = ((T : ℝ) ^ (-(H * K)) * ((T : ℝ) ^ (-(H * K)) * (T : ℝ) ^ (2 * H * K))) *
          trifbmCov H K s t := by ring
    _ = trifbmCov H K s t := by rw [hpow, one_mul]

/-- Rescaling a trifractional Brownian motion by `T > 0` yields a trifractional Brownian motion
with the same parameters `(H, K)` via `(H * K)`-self-similarity. -/
theorem IsTrifractionalBrownianMotion.scale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsTrifractionalBrownianMotion H K Z P) {T : ℝ≥0} (hT : 0 < T) :
    IsTrifractionalBrownianMotion H K (fun t ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω) P where
  isGaussianProcess := isGaussianProcess_scale hZ.isGaussianProcess ((T : ℝ) ^ (-(H * K))) T
  integral_eval t := by rw [integral_const_mul, hZ.integral_eval (T * t), mul_zero]
  covariance_eval s t := trifbm_scale_cov hH0 hK0 hZ.covariance_eval hT s t
  ae_continuous :=
    hZ.ae_continuous.mono fun ω hω ↦
      continuous_const.mul (hω.comp (continuous_const.mul continuous_id))

private lemma weightedQuadraticVar_scale_eq {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (H K : ℝ)
    {T : ℝ≥0} (hT : 0 < T) (α : ℝ) (n : ℕ) :
    weightedQuadraticVar Z T α n =
      fun ω ↦ (T : ℝ) ^ (2 * H * K) *
        weightedQuadraticVar (fun t ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω) 1 α n ω := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hpow : (T : ℝ) ^ (2 * H * K) * ((T : ℝ) ^ (-(H * K))) ^ 2 = 1 := by
    rw [← Real.rpow_natCast ((T : ℝ) ^ _), ← Real.rpow_mul hT_pos.le,
      ← Real.rpow_add hT_pos, Nat.cast_ofNat,
      show 2 * H * K + -(H * K) * 2 = 0 by ring, Real.rpow_zero]
  ext ω
  simp only [weightedQuadraticVar_apply, mul_one]
  have hterm (k : ℕ) :
      ((T : ℝ) ^ (-(H * K)) * Z (T * ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)) ω -
        (T : ℝ) ^ (-(H * K)) * Z (T * (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)) ω) ^ 2 =
      ((T : ℝ) ^ (-(H * K))) ^ 2 *
        (Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
          Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2 := by
    rw [← mul_div_assoc T (k : ℝ≥0), mul_comm T (k : ℝ≥0),
      ← mul_div_assoc T (((k - 1 : ℕ) : ℝ≥0)), mul_comm T (((k - 1 : ℕ) : ℝ≥0))]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  calc (2 : ℝ) ^ (α * (n : ℝ)) *
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          (Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
            Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2
      = ((T : ℝ) ^ (2 * H * K) * ((T : ℝ) ^ (-(H * K))) ^ 2) *
          ((2 : ℝ) ^ (α * (n : ℝ)) *
            ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
              (Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
                Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2) := by rw [hpow, one_mul]
    _ = _ := by ring

private lemma not_tendstoInMeasure_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {S : ℕ → Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hNo : ∀ Y : Ω → ℝ, ¬ TendstoInMeasure P S atTop Y) :
    ∀ Y : Ω → ℝ, ¬ TendstoInMeasure P (fun n ω ↦ c * S n ω) atTop Y := by
  intro Y hConv
  apply hNo (fun ω ↦ c⁻¹ * Y ω)
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at hConv ⊢
  intro ε hε
  have heq (n : ℕ) :
      {ω | ε ≤ ‖S n ω - c⁻¹ * Y ω‖} = {ω | c * ε ≤ ‖c * S n ω - Y ω‖} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs]
    have hnorm : |c * S n ω - Y ω| = c * |S n ω - c⁻¹ * Y ω| := by
      have hid : c * S n ω - Y ω = c * (S n ω - c⁻¹ * Y ω) := by
        rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      rw [hid, abs_mul, abs_of_pos hc]
    rw [hnorm]
    exact (mul_le_mul_iff_of_pos_left hc).symm
  simp_rw [heq]
  exact hConv (c * ε) (mul_pos hc hε)

private lemma two_sub_two_rpow_pos {K : ℝ} (hK1 : K < 1) : 0 < 2 - (2 : ℝ) ^ K := by
  linarith [show (2 : ℝ) ^ K < 2 by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hK1]

private lemma scaledTrifbm_cov_setup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) :
    IsProbabilityMeasure P ∧
      IsGaussianProcess (fun t ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω) P ∧
      (∀ t : ℝ≥0, ∫ ω, (T : ℝ) ^ (-(H * K)) * Z (T * t) ω ∂P = 0) ∧
      (∀ s t : ℝ≥0, cov[fun ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * s) ω,
        fun ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω; P] = trifbmCov H K s t) ∧
      (0 : ℝ) < (T : ℝ) ^ (2 * H * K) :=
  ⟨hZ_gp.isProbabilityMeasure,
    isGaussianProcess_scale hZ_gp ((T : ℝ) ^ (-(H * K))) T,
    fun t ↦ by rw [integral_const_mul, hZ_mean (T * t), mul_zero],
    trifbm_scale_cov hH0 hK0 hZ_cov hT,
    Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hT) _⟩

private lemma trifbm_tendsto_zero_of_lt_min {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) {α : ℝ} (hα : α < min (2 * H * K) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar Z T α n ω) atTop (𝓝 0) := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω
  obtain ⟨hP, hV_gp, hV_mean, hV_cov, _⟩ :=
    scaledTrifbm_cov_setup hH0 hK0 hZ_gp hZ_mean hZ_cov hT
  have hmean :=
    tendsto_integral_weightedQuadraticVar_trifbm_zero hH0 hH1 hK0 hK1 hV_gp hV_mean hV_cov hα
  have hvar :=
    summable_variance_weightedQuadraticVar_trifbm hH0 hH1 hK0 hK1 hV_gp hV_mean hV_cov hα
  have hmem (n : ℕ) : MemLp (weightedQuadraticVar V 1 α n) 2 P :=
    memLp_weightedQuadraticVar hV_gp 1 α n
  filter_upwards [tendsto_zero_ae_of_tendsto_integral_of_summable_variance hmem hmean hvar] with
    ω hω
  have hscale (n : ℕ) :
      weightedQuadraticVar Z T α n ω = (T : ℝ) ^ (2 * H * K) * weightedQuadraticVar V 1 α n ω :=
    congrFun (weightedQuadraticVar_scale_eq Z H K hT α n) ω
  simp_rw [hscale]
  simpa only [mul_zero] using hω.const_mul ((T : ℝ) ^ (2 * H * K))

end ScalingAndReductions

section Theorem21

/-- **Theorem 2.1(a)**: for `0 < H < 1`, `0 < K < 1` with
`H * K < 1 / 2`, and `T > 0`, `Z` has critical exponent `2 * H * K` on `[0, T]`. -/
theorem thm_tri_new_a {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : H * K < 1 / 2) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) :
    HasCriticalExponentOn Z P T (2 * H * K) := by
  rw [hasCriticalExponentOn_iff]
  refine ⟨fun α hα ↦ trifbm_tendsto_zero_of_lt_min hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov hT
      (lt_min hα (by linarith)),
    fun α hα ↦ ?_⟩
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω
  obtain ⟨_, hV_gp, hV_mean, hV_cov, hc_pos⟩ :=
    scaledTrifbm_cov_setup hH0 hK0 hZ_gp hZ_mean hZ_cov hT
  filter_upwards [tendsto_atTop_ae_weightedQuadraticVar_trifbm_of_lt_half hH0 hK0 hK1
    hV_gp hV_mean hV_cov hα] with ω hω
  have hscale (n : ℕ) :
      weightedQuadraticVar Z T α n ω = (T : ℝ) ^ (2 * H * K) * weightedQuadraticVar V 1 α n ω :=
    congrFun (weightedQuadraticVar_scale_eq Z H K hT α n) ω
  simp_rw [hscale]
  exact Tendsto.const_mul_atTop hc_pos hω

/-- **Theorem 2.1(b)**: for `0 < H < 1`, `0 < K < 1` with
`1 / 2 ≤ H * K`, and `T > 0`, `Z` has critical exponent `1` on `[0, T]`. -/
theorem thm_tri_new_b {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : 1 / 2 ≤ H * K) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) :
    HasCriticalExponentOn Z P T 1 := by
  rw [hasCriticalExponentOn_iff]
  refine ⟨fun α hα ↦ trifbm_tendsto_zero_of_lt_min hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov hT
      (lt_min (by linarith) hα),
    fun α hα ↦ ?_⟩
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω
  obtain ⟨_, hV_gp, hV_mean, hV_cov, hc_pos⟩ :=
    scaledTrifbm_cov_setup hH0 hK0 hZ_gp hZ_mean hZ_cov hT
  obtain ⟨P', _, W, hW, _, _, _⟩ :=
    exists_continuous_isTrifractionalBrownianMotion hH0 hH1.le hK0 hK1
  have hW1_var : 0 < Var[W 1; P'] := by
    rw [hW.variance_eval hH0.ne' hK0.ne' 1, NNReal.coe_one, Real.one_rpow, mul_one]
    exact two_sub_two_rpow_pos hK1
  have hW1_ne0 : ∀ᵐ ω ∂P', W 1 ω ≠ 0 :=
    ae_ne_zero_of_hasGaussianLaw_of_variance_pos (hW.isGaussianProcess.hasGaussianLaw_eval 1)
      hW1_var
  have hW0_eq0 : ∀ᵐ ω ∂P', W 0 ω = 0 := hW.eval_zero_ae_eq_zero hH0 hK0
  have hNonconst : ∀ᵐ ω ∂P',
      ¬ (∀ s ∈ Icc (0 : ℝ≥0) 1, ∀ t ∈ Icc (0 : ℝ≥0) 1, W s ω = W t ω) := by
    filter_upwards [hW0_eq0, hW1_ne0] with ω h0 h1 hconst
    exact h1 (hconst 0 (by simp) 1 (by simp) ▸ h0)
  have hW_div := tendsto_atTop_ae_of_contDiffOn_Ioi_two hW.ae_continuous
    (hW.ae_contDiffOn_Ioi hH0 hK0 hK1) hNonconst hα
  have hdiv := tendsto_atTop_ae_weightedQuadraticVar_of_cov_eq
    hV_gp hV_mean hV_cov hW.isGaussianProcess hW.integral_eval hW.covariance_eval hW_div
  filter_upwards [hdiv] with ω hω
  have hscale (n : ℕ) :
      weightedQuadraticVar Z T α n ω = (T : ℝ) ^ (2 * H * K) * weightedQuadraticVar V 1 α n ω :=
    congrFun (weightedQuadraticVar_scale_eq Z H K hT α n) ω
  simp_rw [hscale]
  exact Tendsto.const_mul_atTop hc_pos hω

/-- **Theorem 2.1**: critical exponents for trifractional Brownian motion
in both regimes `H * K < 1 / 2` (`γ = 2 * H * K`) and `1 / 2 ≤ H * K` (`γ = 1`). -/
theorem thm_tri_new {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) :
    (H * K < 1 / 2 → HasCriticalExponentOn Z P T (2 * H * K)) ∧
      (1 / 2 ≤ H * K → HasCriticalExponentOn Z P T 1) :=
  ⟨fun hHK ↦ thm_tri_new_a hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov hT,
   fun hHK ↦ thm_tri_new_b hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov hT⟩

end Theorem21

section Theorem24

/-- **Theorem 2.4(a)**: for `0 < H < 1`, `0 < K < 1` with
`H * K < 1 / 2`, and `T > 0`, `weightedQuadraticVar Z T (2 * H * K) n` does not converge in
probability as `n → ∞`. -/
theorem thm_tri_ip_a {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : H * K < 1 / 2) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) :
    ∀ Y : Ω → ℝ, ¬ TendstoInMeasure P (weightedQuadraticVar Z T (2 * H * K)) atTop Y := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω
  obtain ⟨hP, hV_gp, hV_mean, hV_cov, hc_pos⟩ :=
    scaledTrifbm_cov_setup hH0 hK0 hZ_gp hZ_mean hZ_cov hT
  have hNoV : ∀ Y : Ω → ℝ, ¬ TendstoInMeasure P (weightedQuadraticVar V 1 (2 * H * K)) atTop Y := by
    obtain ⟨M, _, hM⟩ := trifbm_diag_sum_bdd_of_lt_half hH0 hH1 hK0 hK1 hHK hV_gp hV_mean hV_cov
    have hS4 (n : ℕ) : MemLp (weightedQuadraticVar V 1 (2 * H * K) n) 4 P :=
      memLp_weightedQuadraticVar_of_ne_top hV_gp 1 (2 * H * K) n (by simp)
    have hBdd : ∃ C : ℝ, ∀ n : ℕ, ∫ ω, weightedQuadraticVar V 1 (2 * H * K) n ω ^ 4 ∂P ≤ C := by
      refine ⟨105 * M ^ 4, fun n ↦ ?_⟩
      have h4 := integral_pow_four_weightedQuadraticVar_le hV_gp hV_mean 1 (2 * H * K) n
      have hmean_nn : 0 ≤ ∫ ω, weightedQuadraticVar V 1 (2 * H * K) n ω ∂P :=
        integral_nonneg (weightedQuadraticVar_nonneg V 1 (2 * H * K) n)
      have hmean_le : ∫ ω, weightedQuadraticVar V 1 (2 * H * K) n ω ∂P ≤ M := by
        rw [integral_weightedQuadraticVar_one hV_gp]
        exact hM n
      have hpow4 : (∫ ω, weightedQuadraticVar V 1 (2 * H * K) n ω ∂P) ^ 4 ≤ M ^ 4 :=
        pow_le_pow_left₀ hmean_nn hmean_le 4
      exact h4.trans (mul_le_mul_of_nonneg_left hpow4 (by norm_num))
    have hVar : ∃ b : ℝ, 0 < b ∧
        ∀ᶠ n in atTop, b ≤ Var[weightedQuadraticVar V 1 (2 * H * K) n; P] := by
      refine ⟨2 * (2 - (2 : ℝ) ^ K) ^ 2,
        mul_pos two_pos (sq_pos_of_pos (two_sub_two_rpow_pos hK1)),
        Eventually.of_forall fun n ↦ ?_⟩
      rw [variance_weightedQuadraticVar_one hV_gp hV_mean]
      have hdiag := scaledDoubleIncrCovSum_trifbm_diag_ge hH0 hK0 hK1 hV_gp hV_mean hV_cov n
      rw [scaledDoubleIncrCovSum_apply] at hdiag
      have hpow_eq : (2 : ℝ) * (2 * H * K) * (n : ℝ) = 2 * H * K * ((n + n : ℕ) : ℝ) := by
        push_cast; ring
      rw [hpow_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hdiag (by positivity)
    have hCov (n : ℕ) :
        Tendsto (fun m : ℕ ↦
          cov[weightedQuadraticVar V 1 (2 * H * K) m,
            weightedQuadraticVar V 1 (2 * H * K) n; P]) atTop (𝓝 0) := by
      have heq (m : ℕ) :
          cov[weightedQuadraticVar V 1 (2 * H * K) m,
            weightedQuadraticVar V 1 (2 * H * K) n; P] =
          2 * scaledDoubleIncrCovSum (2 * H * K) V P m n := by
        rw [cov_weightedQuadraticVar_one hV_gp hV_mean, scaledDoubleIncrCovSum_apply]
        have hpow_eq : 2 * H * K * (m : ℝ) + 2 * H * K * (n : ℝ) =
            2 * H * K * ((m + n : ℕ) : ℝ) := by push_cast; ring
        rw [hpow_eq, mul_assoc]
      simp_rw [heq]
      simpa only [mul_zero] using
        (tendsto_scaledDoubleIncrCovSum_trifbm_left
          hH0 hH1 hK0 hK1 hHK hV_gp hV_mean hV_cov n).const_mul 2
    exact not_tendstoInMeasure_of_l2_covariance_gap hS4 hBdd hVar hCov
  have hfun : (weightedQuadraticVar Z T (2 * H * K) : ℕ → Ω → ℝ) =
      fun n ω ↦ (T : ℝ) ^ (2 * H * K) * weightedQuadraticVar V 1 (2 * H * K) n ω := by
    ext n ω
    exact congrFun (weightedQuadraticVar_scale_eq Z H K hT (2 * H * K) n) ω
  rw [hfun]
  exact not_tendstoInMeasure_const_mul hc_pos hNoV

/-- **Theorem 2.4(b)**: for `0 < H < 1`, `0 < K < 1` with
`1 / 2 < H * K`, and `T > 0`, `weightedQuadraticVar Z T 1 n` converges in `L^p(P)` for all
`p ∈ (1, ∞)` to a non-constant random variable. -/
theorem thm_tri_ip_b {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : 1 / 2 < H * K) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) :
    ∃ Y : Ω → ℝ, AEMeasurable Y P ∧
      0 < Var[Y; P] ∧
      (∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) ∧
      ∀ p : ℝ, 1 < p →
        MemLp Y (ENNReal.ofReal p) P ∧
        Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar Z T 1 n - Y) (ENNReal.ofReal p) P)
          atTop (𝓝 0) := by
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ (T : ℝ) ^ (-(H * K)) * Z (T * t) ω
  obtain ⟨hP, hV_gp, hV_mean, hV_cov, hc_pos⟩ :=
    scaledTrifbm_cov_setup hH0 hK0 hZ_gp hZ_mean hZ_cov hT
  let c : ℝ := (T : ℝ) ^ (2 * H * K)
  have hBdd : ∃ M : ℝ, ∀ n : ℕ,
      (2 : ℝ) ^ (n : ℝ) * ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov V P n n k k ≤ M :=
    ⟨_, trifbm_diag_sum_bdd_of_half_lt hH0 hH1 hK0 hK1 hHK hV_gp hV_mean hV_cov⟩
  have hPos : 0 < incrCov V P 0 0 1 1 := by
    rw [incrCov_trifbm_one_one hH0 hK0 hV_gp hV_mean hV_cov 0 0, pow_zero, div_one,
      trifbmCov_self hH0.ne' hK0.ne', NNReal.coe_one, Real.one_rpow, mul_one]
    exact two_sub_two_rpow_pos hK1
  obtain ⟨Y₀, hY₀_ae, hY₀_var, hY₀_nc, hY₀_lp⟩ :=
    prop_lp_convergence_of_var_zero_one_pos hV_gp hV_mean hBdd hPos
  let Y : Ω → ℝ := fun ω ↦ c * Y₀ ω
  refine ⟨Y, hY₀_ae.const_mul c, ?_, ?_, fun p hp ↦ ?_⟩
  · dsimp only [Y]; rw [variance_const_mul]
    exact mul_pos (sq_pos_of_pos hc_pos) hY₀_var
  · intro a ha
    apply hY₀_nc (c⁻¹ * a)
    filter_upwards [ha] with ω hω
    calc Y₀ ω = c⁻¹ * (c * Y₀ ω) := (inv_mul_cancel_left₀ (hc_pos.ne' : c ≠ 0) _).symm
      _ = c⁻¹ * a := by rw [show c * Y₀ ω = Y ω by rfl, hω]
  · obtain ⟨hmem, hlim⟩ := hY₀_lp p hp
    refine ⟨hmem.const_mul c, ?_⟩
    have hsmul (n : ℕ) :
        weightedQuadraticVar Z T 1 n - Y = c • (weightedQuadraticVar V 1 1 n - Y₀) := by
      ext ω
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Y]
      rw [congrFun (weightedQuadraticVar_scale_eq Z H K hT 1 n) ω]
      dsimp only [c]; ring
    have heq (n : ℕ) :
        eLpNorm (weightedQuadraticVar Z T 1 n - Y) (ENNReal.ofReal p) P =
          ‖c‖ₑ * eLpNorm (weightedQuadraticVar V 1 1 n - Y₀) (ENNReal.ofReal p) P := by
      rw [hsmul n, eLpNorm_const_smul]
    simp_rw [heq]
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr eNorm_ne_top)

/-- **Theorem 2.4**: critical-case convergence/non-convergence in `L^p` and
in probability for trifractional Brownian motion. -/
theorem thm_tri_ip {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) :
    (H * K < 1 / 2 →
      ∀ Y : Ω → ℝ, ¬ TendstoInMeasure P (weightedQuadraticVar Z T (2 * H * K)) atTop Y) ∧
    (1 / 2 < H * K →
      ∃ Y : Ω → ℝ, AEMeasurable Y P ∧ 0 < Var[Y; P] ∧ (∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) ∧
        ∀ p : ℝ, 1 < p → MemLp Y (ENNReal.ofReal p) P ∧
          Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar Z T 1 n - Y) (ENNReal.ofReal p) P)
            atTop (𝓝 0)) :=
  ⟨fun hHK ↦ thm_tri_ip_a hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov hT,
   fun hHK ↦ thm_tri_ip_b hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov hT⟩

end Theorem24

section Corollary26

private lemma sum_Icc_dyadic_telescope {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (n : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
        (Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
          Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) =
      Z T ω - Z 0 ω := by
  have htele (N : ℕ) :
      ∑ k ∈ Finset.Icc (1 : ℕ) N,
          (Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
            Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) =
        Z (((N : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω - Z 0 ω := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih, Nat.add_sub_cancel]
      ring
  have h2n : (((2 ^ n : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n = T := by
    push_cast
    rw [mul_div_cancel_left₀ _ (pow_ne_zero n (by norm_num : (2 : ℝ≥0) ≠ 0))]
  rw [htele (2 ^ n), h2n]

/-- **Corollary 2.6**: for `0 < H < 1`, `0 < K < 1`, `H * K ≤ 1 / 2`,
and `T > 0`, almost surely all dyadic quadratic variations are strictly positive and any finite
limit of `-log₂(Q_n) / (2 n)` equals `H * K`. -/
theorem cor_estimate {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : H * K ≤ 1 / 2) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) :
    ∀ᵐ ω ∂P,
      (∀ n : ℕ, 0 < ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
        (Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
          Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2) ∧
      ∀ ℓ : ℝ,
        Tendsto (fun n : ℕ ↦
          -Real.logb 2 (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
            (Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
              Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2) / (2 * (n : ℝ)))
          atTop (𝓝 ℓ) →
        ℓ = H * K := by
  have hP := hZ_gp.isProbabilityMeasure
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have h2K_pos : 0 < 2 - (2 : ℝ) ^ K := two_sub_two_rpow_pos hK1
  have hvar_pos : 0 < Var[Z T - Z 0; P] := by
    have hcov0 : trifbmCov H K 0 T = 0 := trifbmCov_zero_left hH0.ne' hK0.ne' T
    have hv : Var[Z T - Z 0; P] = (2 - (2 : ℝ) ^ K) * (T : ℝ) ^ (2 * H * K) := by
      have h1 := integral_sub_sq_of_cov hZ_gp hZ_mean hZ_cov 0 T
      have hT_meas := hZ_gp.hasGaussianLaw_eval T
      have h0_meas := hZ_gp.hasGaussianLaw_eval 0
      have hmean0 : ∫ ω, (Z T - Z 0) ω ∂P = 0 := by
        change ∫ ω, (Z T ω - Z 0 ω) ∂P = 0
        rw [integral_sub hT_meas.integrable h0_meas.integrable, hZ_mean T, hZ_mean 0, sub_self]
      rw [variance_of_integral_eq_zero (hT_meas.aemeasurable.sub h0_meas.aemeasurable) hmean0]
      change ∫ ω, (Z T ω - Z 0 ω) ^ 2 ∂P = _
      rw [h1, hcov0, trifbmCov_zero_left hH0.ne' hK0.ne' 0,
        trifbmCov_self hH0.ne' hK0.ne']
      ring
    rw [hv]
    positivity
  have hne0 : ∀ᵐ ω ∂P, Z T ω - Z 0 ω ≠ 0 :=
    ae_ne_zero_of_hasGaussianLaw_of_variance_pos (hZ_gp.hasGaussianLaw_sub) hvar_pos
  have hcrit : HasCriticalExponentOn Z P T (2 * H * K) := by
    rcases hHK.eq_or_lt with hEq | hLt
    · have h1 := thm_tri_new_b hH0 hH1 hK0 hK1 (by linarith) hZ_gp hZ_mean hZ_cov hT
      rwa [show 2 * H * K = 1 by linarith]
    · exact thm_tri_new_a hH0 hH1 hK0 hK1 hLt hZ_gp hZ_mean hZ_cov hT
  have hsub_rat : ∀ q : ℚ, (q : ℝ) < 2 * H * K →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar Z T (q : ℝ) n ω) atTop (𝓝 0) :=
    fun q hq ↦ (hasCriticalExponentOn_iff.mp hcrit).1 q hq
  have hsup_rat : ∀ q : ℚ, 2 * H * K < (q : ℝ) →
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar Z T (q : ℝ) n ω) atTop atTop :=
    fun q hq ↦ (hasCriticalExponentOn_iff.mp hcrit).2 q hq
  have hae_sub : ∀ᵐ ω ∂P, ∀ q : ℚ, (q : ℝ) < 2 * H * K →
      Tendsto (fun n : ℕ ↦ weightedQuadraticVar Z T (q : ℝ) n ω) atTop (𝓝 0) :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : (q : ℝ) < 2 * H * K
      · exact (hsub_rat q hq).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ absurd h hq
  have hae_sup : ∀ᵐ ω ∂P, ∀ q : ℚ, 2 * H * K < (q : ℝ) →
      Tendsto (fun n : ℕ ↦ weightedQuadraticVar Z T (q : ℝ) n ω) atTop atTop :=
    ae_all_iff.mpr fun q ↦ by
      by_cases hq : 2 * H * K < (q : ℝ)
      · exact (hsup_rat q hq).mono fun _ h _ ↦ h
      · exact .of_forall fun _ h ↦ absurd h hq
  filter_upwards [hne0, hae_sub, hae_sup] with ω hω_ne hω_sub hω_sup
  let Q (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
    (Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
      Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2
  have hQ_pos (n : ℕ) : 0 < Q n := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc (1 : ℕ) (2 ^ n))
      (f := fun k ↦ Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
        Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω)
    rw [sum_Icc_dyadic_telescope] at hcs
    have hdiff_pos : 0 < (Z T ω - Z 0 ω) ^ 2 := sq_pos_of_ne_zero hω_ne
    have hcard_pos : (0 : ℝ) < ((Finset.Icc (1 : ℕ) (2 ^ n)).card : ℝ) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; positivity
    nlinarith
  refine ⟨hQ_pos, fun ℓ hℓ ↦ ?_⟩
  have hlog_eq (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
      Real.logb 2 (weightedQuadraticVar Z T α n ω) =
        (2 * (n : ℝ)) * (α / 2 - (-Real.logb 2 (Q n) / (2 * (n : ℝ)))) := by
    rw [weightedQuadraticVar_apply]
    change Real.logb 2 ((2 : ℝ) ^ (α * (n : ℝ)) * Q n) = _
    rw [Real.logb_mul (by positivity) (hQ_pos n).ne',
      Real.logb_rpow two_pos (by norm_num)]
    have hn0 : (2 * (n : ℝ)) ≠ 0 := by positivity
    field_simp [hn0]; ring
  rcases lt_trichotomy ℓ (H * K) with hlt | rfl | hgt
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : 2 * ℓ < 2 * H * K)
    have hdiff : Tendsto (fun n : ℕ ↦ (q : ℝ) / 2 - (-Real.logb 2 (Q n) / (2 * (n : ℝ))))
        atTop (𝓝 ((q : ℝ) / 2 - ℓ)) := tendsto_const_nhds.sub hℓ
    have hpos_lim : 0 < (q : ℝ) / 2 - ℓ := by linarith
    have h2n : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
    have hlog_inf : Tendsto (fun n : ℕ ↦ Real.logb 2 (weightedQuadraticVar Z T q n ω))
        atTop atTop := by
      refine (Tendsto.atTop_mul_pos hpos_lim h2n hdiff).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hlog_eq q hn).symm
    have hexp_inf : Tendsto (fun n : ℕ ↦ weightedQuadraticVar Z T q n ω) atTop atTop := by
      have heq (n : ℕ) : weightedQuadraticVar Z T q n ω =
          Real.exp (Real.log 2 * Real.logb 2 (weightedQuadraticVar Z T q n ω)) := by
        have hw_pos : 0 < weightedQuadraticVar Z T q n ω := by
          rw [weightedQuadraticVar_apply]; exact mul_pos (by positivity) (hQ_pos n)
        rw [← Real.rpow_def_of_pos two_pos, Real.rpow_logb two_pos (by norm_num) hw_pos]
      rw [show (fun n : ℕ ↦ weightedQuadraticVar Z T q n ω) =
          fun n ↦ Real.exp (Real.log 2 * Real.logb 2 (weightedQuadraticVar Z T q n ω)) from
        funext heq]
      exact Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (Real.log_pos one_lt_two) hlog_inf)
    have hzero := hω_sub q hq2
    obtain ⟨n, hn1, hn2⟩ :=
      ((hexp_inf.eventually (eventually_gt_atTop (1 : ℝ))).and
        (hzero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    rw [Real.dist_eq, sub_zero] at hn2
    linarith [le_abs_self (weightedQuadraticVar Z T q n ω)]
  · rfl
  · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : 2 * H * K < 2 * ℓ)
    have hdiff : Tendsto (fun n : ℕ ↦ (q : ℝ) / 2 - (-Real.logb 2 (Q n) / (2 * (n : ℝ))))
        atTop (𝓝 ((q : ℝ) / 2 - ℓ)) := tendsto_const_nhds.sub hℓ
    have hneg_lim : (q : ℝ) / 2 - ℓ < 0 := by linarith
    have h2n : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
    have hlog_neg_inf : Tendsto (fun n : ℕ ↦ Real.logb 2 (weightedQuadraticVar Z T q n ω))
        atTop atBot := by
      refine (Tendsto.atTop_mul_neg hneg_lim h2n hdiff).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hlog_eq q hn).symm
    have hexp_zero : Tendsto (fun n : ℕ ↦ weightedQuadraticVar Z T q n ω) atTop (𝓝 0) := by
      have heq (n : ℕ) : weightedQuadraticVar Z T q n ω =
          Real.exp (Real.log 2 * Real.logb 2 (weightedQuadraticVar Z T q n ω)) := by
        have hw_pos : 0 < weightedQuadraticVar Z T q n ω := by
          rw [weightedQuadraticVar_apply]; exact mul_pos (by positivity) (hQ_pos n)
        rw [← Real.rpow_def_of_pos two_pos, Real.rpow_logb two_pos (by norm_num) hw_pos]
      rw [show (fun n : ℕ ↦ weightedQuadraticVar Z T q n ω) =
          fun n ↦ Real.exp (Real.log 2 * Real.logb 2 (weightedQuadraticVar Z T q n ω)) from
        funext heq]
      exact Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atBot (Real.log_pos one_lt_two) hlog_neg_inf)
    have hinf := hω_sup q hq1
    obtain ⟨n, hn1, hn2⟩ :=
      ((hinf.eventually (eventually_gt_atTop (1 : ℝ))).and
        (hexp_zero.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)))).exists
    rw [Real.dist_eq, sub_zero] at hn2
    linarith [le_abs_self (weightedQuadraticVar Z T q n ω)]

/-- **Corollary 2.6** (measurable estimator form): if an estimator `ℓ : Ω → ℝ` equals
`-lim_{n → ∞} log₂(Q_n(ω)) / (2 n)` almost surely, then `ℓ = H * K` almost surely. -/
theorem cor_estimate_estimator {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : H * K ≤ 1 / 2) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {T : ℝ≥0} (hT : 0 < T) (ℓ : Ω → ℝ)
    (hℓ : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
        -Real.logb 2 (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
          (Z (((k : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω -
            Z ((((k - 1 : ℕ) : ℝ≥0) * T) / (2 : ℝ≥0) ^ n) ω) ^ 2) / (2 * (n : ℝ)))
        atTop (𝓝 (ℓ ω))) :
    ∀ᵐ ω ∂P, ℓ ω = H * K := by
  filter_upwards [cor_estimate hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov hT, hℓ] with
    ω ⟨_, hω⟩ hlim
  exact hω (ℓ ω) hlim

end Corollary26

section NonVacuity

/-- Joint non-vacuity instantiation in the subcritical regime `H * K < 1 / 2` (`H = 1 / 2`,
`K = 1 / 2`, `T = 1`) on the canonical continuous trifractional Brownian motion realization. -/
theorem trifractional_exists_thm_and_ip_subcritical :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsTrifractionalBrownianMotion (1 / 2) (1 / 2) Z P ∧
      HasCriticalExponentOn Z P 1 (1 / 2) ∧
      (∀ Y : (ℝ≥0 → ℝ) → ℝ,
        ¬ TendstoInMeasure P (weightedQuadraticVar Z 1 (1 / 2)) atTop Y) ∧
      (∀ᵐ ω ∂P, ∀ ℓ : ℝ,
        Tendsto (fun n : ℕ ↦
          -Real.logb 2 (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
            (Z ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ω -
              Z (((k - 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) ω) ^ 2) / (2 * (n : ℝ)))
          atTop (𝓝 ℓ) →
        ℓ = 1 / 4) := by
  obtain ⟨P, hP, Z, hZ, _, _, _⟩ := exists_continuous_isTrifractionalBrownianMotion
    (H := 1 / 2) (K := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := thm_tri_new_a (H := 1 / 2) (K := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hZ.isGaussianProcess hZ.integral_eval hZ.covariance_eval zero_lt_one
  have h2 := thm_tri_ip_a (H := 1 / 2) (K := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hZ.isGaussianProcess hZ.integral_eval hZ.covariance_eval zero_lt_one
  have h3 := cor_estimate (H := 1 / 2) (K := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hZ.isGaussianProcess hZ.integral_eval hZ.covariance_eval zero_lt_one
  have h1' : HasCriticalExponentOn Z P 1 (1 / 2) := by
    rwa [show 2 * (1 / 2 : ℝ) * (1 / 2) = 1 / 2 by norm_num] at h1
  have h2' : ∀ Y : (ℝ≥0 → ℝ) → ℝ,
      ¬ TendstoInMeasure P (weightedQuadraticVar Z 1 (1 / 2)) atTop Y := by
    rwa [show 2 * (1 / 2 : ℝ) * (1 / 2) = 1 / 2 by norm_num] at h2
  rw [show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at h3
  refine ⟨P, hP, Z, hZ, h1', h2', h3.mono fun ω hω ℓ hlim ↦ hω.2 ℓ (by simpa using hlim)⟩

/-- Joint non-vacuity instantiation in the supercritical regime `1 / 2 < H * K` (`H = 4 / 5`,
`K = 3 / 4`, `T = 1`) on the canonical continuous trifractional Brownian motion realization. -/
theorem trifractional_exists_thm_and_ip_critical :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (Z : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsTrifractionalBrownianMotion (4 / 5) (3 / 4) Z P ∧
      HasCriticalExponentOn Z P 1 1 ∧
      ∃ Y : (ℝ≥0 → ℝ) → ℝ, AEMeasurable Y P ∧ 0 < Var[Y; P] ∧ (∀ c : ℝ, ¬ (Y =ᵐ[P] fun _ ↦ c)) ∧
        ∀ p : ℝ, 1 < p → MemLp Y (ENNReal.ofReal p) P ∧
          Tendsto (fun n ↦ eLpNorm (weightedQuadraticVar Z 1 1 n - Y) (ENNReal.ofReal p) P)
            atTop (𝓝 0) := by
  obtain ⟨P, hP, Z, hZ, _, _, _⟩ := exists_continuous_isTrifractionalBrownianMotion
    (H := 4 / 5) (K := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := thm_tri_new_b (H := 4 / 5) (K := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hZ.isGaussianProcess hZ.integral_eval hZ.covariance_eval zero_lt_one
  have h2 := thm_tri_ip_b (H := 4 / 5) (K := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hZ.isGaussianProcess hZ.integral_eval hZ.covariance_eval zero_lt_one
  exact ⟨P, hP, Z, hZ, h1, h2⟩

end NonVacuity

end

end

end Papers.arxiv_2105_02385

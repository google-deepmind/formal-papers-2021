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

public import Papers.arxiv_2105_02385.TrifractionalMomentBounds

import Mathlib.Analysis.PSeries
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Trifractional Brownian Motion: Gaussian Lower-Tail Divergence and Double-Sum Limits

Formalization of the Gaussian lower-tail divergence (Theorem 2.1(a) divergence step) and the
double-limit non-existence estimates (Eq. (3.16)) for trifractional Brownian motion with
`H * K < 1 / 2` in Han (`arXiv:2105.02385`).

## Main declarations

* `Papers.arxiv_2105_02385.tendsto_atTop_ae_weightedQuadraticVar_trifbm_of_lt_half`:
  almost-sure divergence for `H * K < 1 / 2` and `α > 2 * H * K`.
* `Papers.arxiv_2105_02385.scaledDoubleIncrCovSum_trifbm_diag_ge`,
  `Papers.arxiv_2105_02385.tendsto_scaledDoubleIncrCovSum_trifbm_left`:
  positive diagonal lower bound and off-diagonal limit `lim_{m → ∞} a_{m,n} = 0` for
  `H * K < 1 / 2`.

## Source correspondence

* `TriGladysehv_210504.tex` (`arXiv:2105.02385`):
  * Proof of Theorem 2.1(a) lower-tail divergence step:
    `Papers.arxiv_2105_02385.tendsto_atTop_ae_weightedQuadraticVar_trifbm_of_lt_half`.
  * Proof of Theorem 2.4(a) (Eq. (3.16)):
    `Papers.arxiv_2105_02385.scaledDoubleIncrCovSum_trifbm_diag_ge`,
    `Papers.arxiv_2105_02385.tendsto_scaledDoubleIncrCovSum_trifbm_left`.

## Formalization Notes

None in this module.
-/

namespace Papers.arxiv_2105_02385

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Real

section GaussianTailDivergence

/-- Almost-sure divergence `S_n^α → +∞` (Theorem 2.1(a) divergence step) when `H * K < 1 / 2` and
`α > 2 * H * K`, via Gaussian small-ball bounds and the Borel-Cantelli lemma. -/
theorem tendsto_atTop_ae_weightedQuadraticVar_trifbm_of_lt_half {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K)
    (hK1 : K < 1) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    {α : ℝ} (hα : 2 * H * K < α) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ weightedQuadraticVar Z 1 α n ω) atTop atTop := by
  have hP := hZ_gp.isProbabilityMeasure
  have h2K : 0 < 2 - (2 : ℝ) ^ K := by
    linarith [show (2 : ℝ) ^ K < 2 by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hK1]
  have hband (M : ℕ) :
      ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, (M : ℝ) < weightedQuadraticVar Z 1 α n ω := by
    let r : ℝ := (2 : ℝ) ^ (-((α - 2 * H * K) / 2))
    let C : ℝ := √2 * √((M : ℝ) / (Real.pi * (2 - (2 : ℝ) ^ K)))
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hmeas_le (n : ℕ) :
        P {ω | weightedQuadraticVar Z 1 α n ω ≤ (M : ℝ)} ≤ ENNReal.ofReal (C * r ^ n) := by
      let t_n : ℝ≥0 := 1 / (2 : ℝ≥0) ^ n
      let v : ℝ≥0 := ((2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ)))).toNNReal
      let δ : ℝ := √((M : ℝ) * (2 : ℝ) ^ (-(α * (n : ℝ))))
      have hv_val : (v : ℝ) = (2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
        rw [Real.coe_toNNReal _ (by positivity)]
      have hv_pos : 0 < (v : ℝ) := by rw [hv_val]; positivity
      have hv_ne0 : v ≠ 0 := by exact_mod_cast hv_pos.ne'
      have hlaw : HasLaw (Z t_n - Z 0) (gaussianReal 0 v) P := by
        have hsub := hZ_gp.hasGaussianLaw_sub (s := t_n) (t := 0)
        have hmean : ∫ ω, (Z t_n - Z 0) ω ∂P = 0 := by
          change ∫ ω, (Z t_n ω - Z 0 ω) ∂P = 0
          rw [integral_sub (hZ_gp.hasGaussianLaw_eval t_n).integrable
            (hZ_gp.hasGaussianLaw_eval 0).integrable, hZ_mean t_n, hZ_mean 0, sub_self]
        have hcast : (t_n : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by
          dsimp only [t_n]; push_cast
          rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
        have hpow : (t_n : ℝ) ^ (2 * H * K) = (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
          rw [hcast, ← Real.rpow_mul two_pos.le]; congr 1; ring
        have hvar : Var[Z t_n - Z 0; P] = (v : ℝ) := by
          rw [variance_sub (hZ_gp.hasGaussianLaw_eval t_n).memLp_two
              (hZ_gp.hasGaussianLaw_eval 0).memLp_two,
            ← covariance_self (hZ_gp.hasGaussianLaw_eval t_n).aemeasurable,
            ← covariance_self (hZ_gp.hasGaussianLaw_eval 0).aemeasurable,
            hZ_cov t_n t_n, hZ_cov 0 0, covariance_comm, hZ_cov 0 t_n,
            trifbmCov_zero_left hH0.ne' hK0.ne' 0, trifbmCov_zero_left hH0.ne' hK0.ne' t_n,
            trifbmCov_self hH0.ne' hK0.ne', hpow, hv_val]
          ring
        exact ⟨hsub.aemeasurable, by rw [hsub.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_coe]⟩
      have hsub_set :
          {ω | weightedQuadraticVar Z 1 α n ω ≤ (M : ℝ)} ⊆
            {ω | (Z t_n - Z 0) ω ∈ Icc (-δ) δ} := by
        intro ω hω
        rw [Set.mem_ofPred_eq, weightedQuadraticVar_apply] at hω
        have h1mem : 1 ∈ Finset.Icc (1 : ℕ) (2 ^ n) :=
          Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩
        have hterm_le :
            (2 : ℝ) ^ (α * (n : ℝ)) * (Z t_n ω - Z 0 ω) ^ 2 ≤ (M : ℝ) := by
          have hsingle : (Z t_n ω - Z 0 ω) ^ 2 ≤
              ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
                (Z (((k : ℝ≥0) * 1) / (2 : ℝ≥0) ^ n) ω -
                  Z ((((k - 1 : ℕ) : ℝ≥0) * 1) / (2 : ℝ≥0) ^ n) ω) ^ 2 :=
            Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) h1mem |>.trans_eq' (by simp [t_n])
          exact (mul_le_mul_of_nonneg_left hsingle (by positivity)).trans hω
        have hsq_le : (Z t_n ω - Z 0 ω) ^ 2 ≤ δ ^ 2 := by
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (α * (n : ℝ)) := by positivity
          rw [Real.sq_sqrt (by positivity),
            show (M : ℝ) * (2 : ℝ) ^ (-(α * (n : ℝ))) = (M : ℝ) / (2 : ℝ) ^ (α * (n : ℝ)) by
              rw [div_eq_mul_inv, ← Real.rpow_neg two_pos.le]]
          exact (le_div_iff₀' hpos2).mpr hterm_le
        have habs : |Z t_n ω - Z 0 ω| ≤ δ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ δ)]
          exact Real.sqrt_le_sqrt hsq_le
        exact abs_le.mp habs
      have hmeas_eq :
          P ((Z t_n - Z 0) ⁻¹' Icc (-δ) δ) = gaussianReal 0 v (Icc (-δ) δ) := by
        rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Icc, hlaw.map_eq]
      have hgauss_le :
          gaussianReal 0 v (Icc (-δ) δ) ≤ ENNReal.ofReal (C * r ^ n) := by
        rw [gaussianReal_of_var_ne_zero 0 hv_ne0, withDensity_apply _ measurableSet_Icc]
        have hpdf_le (x : ℝ) :
            gaussianPDF 0 v x ≤ ENNReal.ofReal (1 / √(2 * Real.pi * (v : ℝ))) := by
          rw [gaussianPDF_def]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [gaussianPDFReal_def]
          dsimp only
          have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ))) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
          calc (√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v : ℝ)))
              ≤ (√(2 * Real.pi * (v : ℝ)))⁻¹ * 1 :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = 1 / √(2 * Real.pi * (v : ℝ)) := by ring
        have hmono_lint :
            ∫⁻ x in Icc (-δ) δ, gaussianPDF 0 v x ≤
              ∫⁻ _ in Icc (-δ) δ, ENNReal.ofReal (1 / √(2 * Real.pi * (v : ℝ))) :=
          setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x _ ↦ hpdf_le x)
        refine hmono_lint.trans ?_
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
        have hlen : δ - -δ = 2 * δ := by ring
        have hpow_r : (2 : ℝ) ^ (-(α * (n : ℝ)) / 2 + H * K * (n : ℝ)) = r ^ n := by
          dsimp only [r]
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
          congr 1; ring
        have hsqrt_pow :
            √((2 : ℝ) ^ (-(α * (n : ℝ)) + 2 * H * K * (n : ℝ))) = r ^ n := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le, ← hpow_r]
          congr 1; ring
        have hpi_eq : 2 * Real.pi * (v : ℝ) =
            2 * (Real.pi * (2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ)))) := by
          rw [hv_val]; ring
        have h2s : (2 : ℝ) / √2 = √2 := by
          rw [div_eq_iff (Real.sqrt_ne_zero'.mpr two_pos), Real.mul_self_sqrt zero_le_two]
        have hcalc : (2 * δ) * (1 / √(2 * Real.pi * (v : ℝ))) = C * r ^ n := by
          calc (2 * δ) * (1 / √(2 * Real.pi * (v : ℝ)))
              = 2 * (√((M : ℝ) * (2 : ℝ) ^ (-(α * (n : ℝ)))) /
                  (√2 * √(Real.pi * (2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ)))))) := by
                rw [hpi_eq, Real.sqrt_mul zero_le_two]; ring
            _ = (2 / √2) * √((M : ℝ) * (2 : ℝ) ^ (-(α * (n : ℝ))) /
                  (Real.pi * (2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))))) := by
                rw [Real.sqrt_div (by positivity)]; ring
            _ = √2 * √(((M : ℝ) / (Real.pi * (2 - (2 : ℝ) ^ K))) *
                  (2 : ℝ) ^ (-(α * (n : ℝ)) + 2 * H * K * (n : ℝ))) := by
                rw [h2s]
                congr 2
                rw [div_eq_mul_inv, mul_inv, ← Real.rpow_neg two_pos.le, neg_neg,
                  show (M : ℝ) * (2 : ℝ) ^ (-(α * (n : ℝ))) *
                      ((Real.pi * (2 - (2 : ℝ) ^ K))⁻¹ * (2 : ℝ) ^ (2 * H * K * (n : ℝ))) =
                    ((M : ℝ) / (Real.pi * (2 - (2 : ℝ) ^ K))) *
                      ((2 : ℝ) ^ (-(α * (n : ℝ))) * (2 : ℝ) ^ (2 * H * K * (n : ℝ))) by ring,
                  ← Real.rpow_add two_pos]
            _ = √2 * (√((M : ℝ) / (Real.pi * (2 - (2 : ℝ) ^ K))) *
                  √((2 : ℝ) ^ (-(α * (n : ℝ)) + 2 * H * K * (n : ℝ)))) := by
                rw [Real.sqrt_mul (by positivity)]
            _ = C * r ^ n := by rw [hsqrt_pow]; dsimp only [C]; ring
        rw [hlen, mul_comm]
        exact hcalc.le
      exact (measure_mono hsub_set).trans (hmeas_eq.symm ▸ hgauss_le)
    have hs : Summable (fun n : ℕ ↦ C * r ^ n) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left C
    have htsum_ne : ∑' n : ℕ, P {ω | weightedQuadraticVar Z 1 α n ω ≤ (M : ℝ)} ≠ ∞ := by
      refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hmeas_le) ?_)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
      exact ENNReal.ofReal_lt_top
    filter_upwards [ae_eventually_notMem htsum_ne] with ω hω
    filter_upwards [hω] with n hn
    simpa only [Set.mem_ofPred_eq, not_le] using hn
  filter_upwards [ae_all_iff.mpr hband] with ω hω
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt B
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω M)
  exact ⟨N, fun n hn ↦ (hM.trans (hN n hn)).le⟩

end GaussianTailDivergence

section DoubleSumLimits

/-- Positive diagonal lower bound `(2 - 2 ^ K) ^ 2 ≤ scaledDoubleIncrCovSum (2 * H * K) Z P n n`
for trifractional Brownian motion with `0 < H`, `0 < K < 1`. -/
theorem scaledDoubleIncrCovSum_trifbm_diag_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K) (_hK1 : K < 1)
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t) (n : ℕ) :
    (2 - (2 : ℝ) ^ K) ^ 2 ≤ scaledDoubleIncrCovSum (2 * H * K) Z P n n := by
  rw [scaledDoubleIncrCovSum_apply]
  have h1 : 1 ∈ Finset.Icc (1 : ℕ) (2 ^ n) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_two_pow⟩
  have hsingle : incrCov Z P n n 1 1 ^ 2 ≤
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ n),
        ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n), incrCov Z P n n j k ^ 2 :=
    (Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) h1).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) h1)
  have hdiag1 : incrCov Z P n n 1 1 = (2 - (2 : ℝ) ^ K) * (2 : ℝ) ^ (-(2 * H * K * (n : ℝ))) := by
    rw [incrCov_trifbm_one_one hH0 hK0 hZ_gp hZ_mean hZ_cov n n, trifbmCov_self hH0.ne' hK0.ne']
    have hcast : ((1 / (2 : ℝ≥0) ^ n : ℝ≥0) : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by
      push_cast; rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    rw [hcast, ← Real.rpow_mul two_pos.le]; congr 2; ring
  have hpow : (2 : ℝ) ^ (2 * H * K * ((n + n : ℕ) : ℝ)) *
      ((2 : ℝ) ^ (-(2 * H * K * (n : ℝ)))) ^ 2 = 1 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
      ← Real.rpow_add two_pos,
      show 2 * H * K * ((n + n : ℕ) : ℝ) + -(2 * H * K * (n : ℝ)) * (2 : ℕ) = 0 by
        push_cast; ring,
      Real.rpow_zero]
  calc (2 - (2 : ℝ) ^ K) ^ 2
      = (2 : ℝ) ^ (2 * H * K * ((n + n : ℕ) : ℝ)) * incrCov Z P n n 1 1 ^ 2 := by
        rw [hdiag1, mul_pow, ← mul_assoc, mul_comm ((2 : ℝ) ^ _), mul_assoc, hpow, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsingle (by positivity)

private lemma tendsto_scaled_row_k1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : H * K < 1 / 2) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    (n : ℕ) :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2) atTop (𝓝 0) := by
  have hsplit (m : ℕ) :
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2 =
        incrCov Z P m n 1 1 ^ 2 +
          ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2 := by
    have hset : Finset.Icc (1 : ℕ) (2 ^ m) = insert 1 (Finset.Icc 2 (2 ^ m)) := by
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
  have hlim1 :
      Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * incrCov Z P m n 1 1 ^ 2)
        atTop (𝓝 0) := by
    have hbound (m : ℕ) :
        0 ≤ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * incrCov Z P m n 1 1 ^ 2 ∧
          (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * incrCov Z P m n 1 1 ^ 2 ≤
            (2 : ℝ) ^ (2 * H * K * (n : ℝ)) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by
      have hi := incrCov_trifbm_one_one_le hH0 hK0 hK1 hZ_gp hZ_mean hZ_cov m n
      refine ⟨mul_nonneg (by positivity) (sq_nonneg _), ?_⟩
      have hsq := pow_le_pow_left₀ hi.1 hi.2 2
      have hpow :
          (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * ((2 : ℝ) ^ (-(2 * H * K * (m : ℝ)))) ^ 2 =
            (2 : ℝ) ^ (2 * H * K * (n : ℝ)) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
          ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq hpow
    have hr : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * (n : ℝ)) *
        (2 : ℝ) ^ (-(2 * H * K * (m : ℝ)))) atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * (n : ℝ)) *
          (2 : ℝ) ^ (-(2 * H * K * (m : ℝ)))) =
          fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * (n : ℝ)) * ((2 : ℝ) ^ (-(2 * H * K))) ^ m := by
        ext m; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]; ring_nf
      rw [heq]
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)))
    exact squeeze_zero (fun m ↦ (hbound m).1) (fun m ↦ (hbound m).2) hr
  have hlim2 :
      Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2) atTop (𝓝 0) := by
    have hterm_le (m : ℕ) :
        ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2 ≤
          (2 * H * K) ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) *
            ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), (j : ℝ) ^ (4 * H * K - 2) := by
      have hterm (j : ℕ) (hj : j ∈ Finset.Icc (2 : ℕ) (2 ^ m)) :
          incrCov Z P m n j 1 ^ 2 ≤
            (2 * H * K) ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) *
              ((j - 1 : ℕ) : ℝ) ^ (4 * H * K - 2) := by
        have hj1 : 1 < j := (Finset.mem_Icc.mp hj).1
        rw [incrCov_symm]
        have hlo := (lemma_upper_bound_1c hH0 hK0 hK1 hZ_gp hZ_mean hZ_cov n m hj1).1
        have hhi :=
          lemma_upper_bound_1d_of_le_half hH0 hK0 hK1 hHK.le hZ_gp hZ_mean hZ_cov n m hj1
        have hsq := pow_le_pow_left₀ hlo hhi 2
        have hj_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj1
        have hpow1 : (((j - 1 : ℕ) : ℝ) ^ (2 * H * K - 1)) ^ 2 =
            ((j - 1 : ℕ) : ℝ) ^ (4 * H * K - 2) := by
          rw [← Real.rpow_natCast (((j - 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hj_pos.le]
          congr 1; norm_num; ring
        have hpow2 : ((2 : ℝ) ^ (-(2 * H * K * (m : ℝ)))) ^ 2 =
            (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
          congr 1; ring
        refine hsq.trans_eq ?_
        rw [mul_pow, mul_pow, hpow1, hpow2]; ring
      calc ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2
          ≤ ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m),
              (2 * H * K) ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) *
                ((j - 1 : ℕ) : ℝ) ^ (4 * H * K - 2) := Finset.sum_le_sum hterm
        _ = (2 * H * K) ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) *
              ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), ((j - 1 : ℕ) : ℝ) ^ (4 * H * K - 2) := by
            rw [← Finset.mul_sum]
        _ ≤ _ := by
            gcongr
            exact sum_Icc_pred_le (fun j ↦ (j : ℝ) ^ (4 * H * K - 2))
              fun j ↦ Real.rpow_nonneg j.cast_nonneg _
    have hnn (m : ℕ) : 0 ≤ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rcases lt_trichotomy (H * K) (1 / 4) with hq | hq | hq
    · obtain ⟨C, hC0, hC⟩ := sum_Icc_rpow_le_of_lt_neg_one (p := 4 * H * K - 2) (by linarith)
      let B : ℝ := (2 * H * K) ^ 2 * C * (2 : ℝ) ^ (2 * H * K * (n : ℝ))
      have hlim : Tendsto (fun m : ℕ ↦ B * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ)))) atTop (𝓝 0) := by
        have heq : (fun m : ℕ ↦ B * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ)))) =
            fun m : ℕ ↦ B * ((2 : ℝ) ^ (-(2 * H * K))) ^ m := by
          ext m; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]; ring_nf
        rw [heq]
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)))
      refine squeeze_zero hnn (fun m ↦ ?_) hlim
      have hpow : (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) =
          (2 : ℝ) ^ (2 * H * K * (n : ℝ)) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
      calc (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
            ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2
          ≤ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
              ((2 * H * K) ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) * C) := by
            gcongr; exact (hterm_le m).trans (by gcongr; exact hC (2 ^ m))
        _ = (2 * H * K) ^ 2 * C * ((2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-(4 * H * K * (m : ℝ)))) := by ring
        _ = B * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by rw [hpow]; dsimp only [B]; ring
    · let B : ℝ := (2 * H * K) ^ 2 * (2 : ℝ) ^ (2 * H * K * (n : ℝ))
      have hlim : Tendsto (fun m : ℕ ↦ B * (((m : ℝ) + 1) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ)))))
          atTop (𝓝 0) := by
        have hs := (summable_mul_rpow_two_neg (by nlinarith : 0 < 2 * H * K)).tendsto_atTop_zero
        have hm1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))))
            atTop (𝓝 0) := by
          refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hs
          have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
          have hp : 0 ≤ (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by positivity
          calc ((m : ℝ) + 1) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ)))
              = 1 * ((m : ℝ) + 1) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by ring
            _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by gcongr
            _ = ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by ring
            _ = ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (-(2 * H * K) * (m : ℝ)) := by congr 2; ring
        simpa using tendsto_const_nhds.mul hm1
      refine squeeze_zero hnn (fun m ↦ ?_) hlim
      have hharm := sum_Icc_rpow_neg_one_le m
      have hpow : (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) =
          (2 : ℝ) ^ (2 * H * K * (n : ℝ)) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ))) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
      have hsum_eq := hterm_le m
      rw [show 4 * H * K - 2 = -1 by linarith] at hsum_eq
      calc (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
            ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2
          ≤ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
              ((2 * H * K) ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) * ((m : ℝ) + 1)) := by
            gcongr; exact hsum_eq.trans (by gcongr)
        _ = (2 * H * K) ^ 2 * ((m : ℝ) + 1) * ((2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-(4 * H * K * (m : ℝ)))) := by ring
        _ = B * (((m : ℝ) + 1) * (2 : ℝ) ^ (-(2 * H * K * (m : ℝ)))) := by
            rw [hpow]; dsimp only [B]; ring
    · let B : ℝ := (2 * H * K) ^ 2 / (4 * H * K - 1) * (2 : ℝ) ^ (2 * H * K * (n : ℝ))
      have hlim : Tendsto (fun m : ℕ ↦ B * (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ)))
          atTop (𝓝 0) := by
        have heq : (fun m : ℕ ↦ B * (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ))) =
            fun m : ℕ ↦ B * ((2 : ℝ) ^ (2 * H * K - 1)) ^ m := by
          ext m; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
        rw [heq]
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
      refine squeeze_zero hnn (fun m ↦ ?_) hlim
      have hsum_bd := sum_Icc_rpow_le_of_neg_one_lt_nonpos (p := 4 * H * K - 2)
        (by linarith) (by linarith) (2 ^ m)
      have hpow_s : ((2 ^ m : ℕ) : ℝ) ^ (4 * H * K - 2 + 1) / (4 * H * K - 2 + 1) =
          (2 : ℝ) ^ ((4 * H * K - 1) * (m : ℝ)) / (4 * H * K - 1) := by
        rw [show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) by push_cast; rw [Real.rpow_natCast],
          ← Real.rpow_mul two_pos.le,
          show (m : ℝ) * (4 * H * K - 2 + 1) = (4 * H * K - 1) * (m : ℝ) by ring,
          show 4 * H * K - 2 + 1 = 4 * H * K - 1 by ring]
      rw [hpow_s] at hsum_bd
      have hpow : (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
          (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) * (2 : ℝ) ^ ((4 * H * K - 1) * (m : ℝ)) =
          (2 : ℝ) ^ (2 * H * K * (n : ℝ)) * (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      calc (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
            ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j 1 ^ 2
          ≤ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
              ((2 * H * K) ^ 2 * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) *
                ((2 : ℝ) ^ ((4 * H * K - 1) * (m : ℝ)) / (4 * H * K - 1))) := by
            gcongr; exact (hterm_le m).trans (by gcongr)
        _ = (2 * H * K) ^ 2 / (4 * H * K - 1) *
              ((2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * (2 : ℝ) ^ (-(4 * H * K * (m : ℝ))) *
                (2 : ℝ) ^ ((4 * H * K - 1) * (m : ℝ))) := by ring
        _ = B * (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ)) := by rw [hpow]; dsimp only [B]; ring
  simp_rw [hsplit, mul_add]
  simpa using hlim1.add hlim2

private lemma tendsto_scaled_row_kgt1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : H * K < 1 / 2) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    (n : ℕ) {k : ℕ} (hk : 1 < k) :
    Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2) atTop (𝓝 0) := by
  have hsplit (m : ℕ) :
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2 =
        incrCov Z P m n 1 k ^ 2 +
          ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2 := by
    have hset : Finset.Icc (1 : ℕ) (2 ^ m) = insert 1 (Finset.Icc 2 (2 ^ m)) := by
      have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      ext j; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)]
  have hlim1 :
      Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * incrCov Z P m n 1 k ^ 2)
        atTop (𝓝 0) := by
    let C₁ : ℝ := trifbmBoundConst₃ H K ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (2 * (2 * H * K - 1 - 2 * H)) *
      (2 : ℝ) ^ ((4 * H - 2 * H * K) * (n : ℝ))
    have hbd (m : ℕ) :
        0 ≤ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * incrCov Z P m n 1 k ^ 2 ∧
          (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * incrCov Z P m n 1 k ^ 2 ≤
            C₁ * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) := by
      refine ⟨mul_nonneg (by positivity) (sq_nonneg _), ?_⟩
      have hc := lemma_upper_bound_1c hH0 hK0 hK1 hZ_gp hZ_mean hZ_cov m n hk
      have hsq := pow_le_pow_left₀ hc.1 hc.2 2
      have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
      have hpow_k : (((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 1 - 2 * H)) ^ 2 =
          ((k - 1 : ℕ) : ℝ) ^ (2 * (2 * H * K - 1 - 2 * H)) := by
        rw [← Real.rpow_natCast (((k - 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]; congr 1
        norm_num; ring
      have hpow2 : ((2 : ℝ) ^ (-2 * H * (m : ℝ) + (2 * H - 2 * H * K) * (n : ℝ))) ^ 2 =
          (2 : ℝ) ^ (-4 * H * (m : ℝ) + (4 * H - 4 * H * K) * (n : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]; congr 1
        norm_num; ring
      have hpow_m : (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
          (2 : ℝ) ^ (-4 * H * (m : ℝ) + (4 * H - 4 * H * K) * (n : ℝ)) =
          (2 : ℝ) ^ ((4 * H - 2 * H * K) * (n : ℝ)) *
            (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
      rw [mul_pow, mul_pow, hpow_k, hpow2] at hsq
      calc (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) * incrCov Z P m n 1 k ^ 2
          ≤ trifbmBoundConst₃ H K ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (2 * (2 * H * K - 1 - 2 * H)) *
              ((2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
                (2 : ℝ) ^ (-4 * H * (m : ℝ) + (4 * H - 4 * H * K) * (n : ℝ))) := by
            have := mul_le_mul_of_nonneg_left hsq (by positivity :
              0 ≤ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)))
            exact this.trans_eq (by ring)
        _ = _ := by rw [hpow_m]; dsimp only [C₁]; ring
    have hlim : Tendsto (fun m : ℕ ↦ C₁ * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)))
        atTop (𝓝 0) := by
      have heq : (fun m : ℕ ↦ C₁ * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ))) =
          fun m : ℕ ↦ C₁ * ((2 : ℝ) ^ (2 * H * K - 4 * H)) ^ m := by
        ext m; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
      rw [heq]
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)))
    exact squeeze_zero (fun m ↦ (hbd m).1) (fun m ↦ (hbd m).2) hlim
  have hlim2 :
      Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2) atTop (𝓝 0) := by
    have hnn (m : ℕ) : 0 ≤ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rcases le_or_gt (1 / 2) H with hH_ge | hH_lt
    · let Ck : ℝ := trifbmBoundConst₂ H K ^ 2 * (k : ℝ) ^ (4 * H - 2) *
        ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) * (2 : ℝ) ^ ((4 * H - 2 * H * K) * (n : ℝ))
      have hterm_le (m : ℕ) :
          ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2 ≤
            trifbmBoundConst₂ H K ^ 2 * (k : ℝ) ^ (4 * H - 2) *
              ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
              (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ)) *
              (2 : ℝ) ^ ((4 * H - 1) * (m : ℝ) - 4 * H * (m : ℝ)) := by
        have hterm (j : ℕ) (hj : j ∈ Finset.Icc (2 : ℕ) (2 ^ m)) :
            incrCov Z P m n j k ^ 2 ≤
              trifbmBoundConst₂ H K ^ 2 * (k : ℝ) ^ (4 * H - 2) *
                ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
                (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ)) *
                (2 : ℝ) ^ ((4 * H - 2) * (m : ℝ) - 4 * H * (m : ℝ)) := by
          have hj1 : 1 < j := (Finset.mem_Icc.mp hj).1
          have hj_le : j ≤ 2 ^ m := (Finset.mem_Icc.mp hj).2
          have hlo :=
            (lemma_upper_bound_1a hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov (m := m) (n := n) hj1 hk).1
          have hb :=
            (lemma_upper_bound_1b_ge hH_ge hK0 hK1 hZ_gp hZ_mean hZ_cov
              (m := m) (n := n) hj1 hk).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _)
              (mul_nonneg (trifbmBoundConst₂_pos hH0 hK0 hK1).le (by positivity)))
          have hsq := pow_le_pow_left₀ hlo hb 2
          have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
          have hpow_j : (j : ℝ) ^ (4 * H - 2) ≤ (2 : ℝ) ^ ((4 * H - 2) * (m : ℝ)) := by
            calc (j : ℝ) ^ (4 * H - 2) ≤ ((2 ^ m : ℕ) : ℝ) ^ (4 * H - 2) :=
                  Real.rpow_le_rpow (Nat.cast_nonneg j) (by exact_mod_cast hj_le) (by linarith)
              _ = (2 : ℝ) ^ ((4 * H - 2) * (m : ℝ)) := by
                  push_cast
                  rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul two_pos.le, mul_comm]
          have hjk_sq : (((j : ℝ) * (k : ℝ)) ^ (2 * H - 1)) ^ 2 =
              (j : ℝ) ^ (4 * H - 2) * (k : ℝ) ^ (4 * H - 2) := by
            rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_pow,
              ← Real.rpow_natCast ((j : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _),
              ← Real.rpow_natCast ((k : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _)]
            congr 2 <;> norm_num <;> ring
          have hk_num_sq : (((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 4 * H)) ^ 2 =
              ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) := by
            rw [← Real.rpow_natCast (((k - 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
            congr 1; norm_num; ring
          have hden_sq :
              (((2 : ℝ) ^ (2 * H * (m : ℝ) + (2 * H * K - 2 * H) * (n : ℝ))) ^ 2)⁻¹ =
                (2 : ℝ) ^ (-4 * H * (m : ℝ) + (4 * H - 4 * H * K) * (n : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
              ← Real.rpow_neg two_pos.le]
            congr 1; ring
          rw [mul_pow, mul_pow, div_pow, hjk_sq, hk_num_sq, div_eq_mul_inv, hden_sq] at hsq
          have hpow_exp :
              (2 : ℝ) ^ ((4 * H - 2) * (m : ℝ)) *
                  (2 : ℝ) ^ (-4 * H * (m : ℝ) + (4 * H - 4 * H * K) * (n : ℝ)) =
                (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ)) *
                  (2 : ℝ) ^ ((4 * H - 2) * (m : ℝ) - 4 * H * (m : ℝ)) := by
            rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; ring
          calc incrCov Z P m n j k ^ 2
              ≤ trifbmBoundConst₂ H K ^ 2 * ((j : ℝ) ^ (4 * H - 2) * (k : ℝ) ^ (4 * H - 2)) *
                  (((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
                    (2 : ℝ) ^ (-4 * H * (m : ℝ) + (4 * H - 4 * H * K) * (n : ℝ))) := hsq
            _ ≤ trifbmBoundConst₂ H K ^ 2 * ((2 : ℝ) ^ ((4 * H - 2) * (m : ℝ)) *
                  (k : ℝ) ^ (4 * H - 2)) * (((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
                    (2 : ℝ) ^ (-4 * H * (m : ℝ) + (4 * H - 4 * H * K) * (n : ℝ))) := by
                gcongr
            _ = trifbmBoundConst₂ H K ^ 2 * (k : ℝ) ^ (4 * H - 2) *
                  ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
                  ((2 : ℝ) ^ ((4 * H - 2) * (m : ℝ)) *
                    (2 : ℝ) ^ (-4 * H * (m : ℝ) + (4 * H - 4 * H * K) * (n : ℝ))) := by ring
            _ = _ := by rw [hpow_exp]; ring
        have hcard : ((Finset.Icc (2 : ℕ) (2 ^ m)).card : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
          have h1 : (Finset.Icc (2 : ℕ) (2 ^ m)).card ≤ 2 ^ m :=
            (Finset.card_le_card (Finset.Icc_subset_Icc_left (by omega : 1 ≤ 2))).trans
              (by rw [Nat.card_Icc, Nat.add_sub_cancel])
          rw [Real.rpow_natCast]
          exact_mod_cast h1
        have hpow_card : (2 : ℝ) ^ (m : ℝ) *
            (2 : ℝ) ^ ((4 * H - 2) * (m : ℝ) - 4 * H * (m : ℝ)) =
            (2 : ℝ) ^ ((4 * H - 1) * (m : ℝ) - 4 * H * (m : ℝ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        calc ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2
            ≤ ∑ _ ∈ Finset.Icc (2 : ℕ) (2 ^ m),
                (trifbmBoundConst₂ H K ^ 2 * (k : ℝ) ^ (4 * H - 2) *
                  ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
                  (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ)) *
                  (2 : ℝ) ^ ((4 * H - 2) * (m : ℝ) - 4 * H * (m : ℝ))) := Finset.sum_le_sum hterm
          _ = (trifbmBoundConst₂ H K ^ 2 * (k : ℝ) ^ (4 * H - 2) *
                  ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
                  (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ))) *
                (((Finset.Icc (2 : ℕ) (2 ^ m)).card : ℝ) *
                  (2 : ℝ) ^ ((4 * H - 2) * (m : ℝ) - 4 * H * (m : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (trifbmBoundConst₂ H K ^ 2 * (k : ℝ) ^ (4 * H - 2) *
                  ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
                  (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ))) *
                ((2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ ((4 * H - 2) * (m : ℝ) - 4 * H * (m : ℝ))) := by
              gcongr
          _ = _ := by rw [hpow_card]
      have hlim : Tendsto (fun m : ℕ ↦ Ck * (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ)))
          atTop (𝓝 0) := by
        have heq : (fun m : ℕ ↦ Ck * (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ))) =
            fun m : ℕ ↦ Ck * ((2 : ℝ) ^ (2 * H * K - 1)) ^ m := by
          ext m; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
        rw [heq]
        simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
      refine squeeze_zero hnn (fun m ↦ ?_) hlim
      have hpow : (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
          (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ)) *
          (2 : ℝ) ^ ((4 * H - 1) * (m : ℝ) - 4 * H * (m : ℝ)) =
          (2 : ℝ) ^ ((4 * H - 2 * H * K) * (n : ℝ)) *
            (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
        congr 1; push_cast; ring
      calc (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
            ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2
          ≤ trifbmBoundConst₂ H K ^ 2 * (k : ℝ) ^ (4 * H - 2) *
              ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
              ((2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
                (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ)) *
                (2 : ℝ) ^ ((4 * H - 1) * (m : ℝ) - 4 * H * (m : ℝ))) :=
            (mul_le_mul_of_nonneg_left (hterm_le m) (by positivity)).trans_eq (by ring)
        _ = Ck * (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ)) := by rw [hpow]; dsimp only [Ck]; ring
    · let A_nk : ℝ := trifbmBoundConst₂ H K ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 4 * H - 2) *
        (2 : ℝ) ^ ((4 * H - 2 * H * K) * (n : ℝ))
      have hterm_le (m : ℕ) :
          (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
            ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2 ≤
            A_nk * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) *
              ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), (j : ℝ) ^ (4 * H - 2) := by
        have hterm (j : ℕ) (hj : j ∈ Finset.Icc (2 : ℕ) (2 ^ m)) :
            incrCov Z P m n j k ^ 2 ≤
              trifbmBoundConst₂ H K ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 4 * H - 2) *
                (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ) - 4 * H * (m : ℝ)) *
                ((j - 1 : ℕ) : ℝ) ^ (4 * H - 2) := by
          have hj1 : 1 < j := (Finset.mem_Icc.mp hj).1
          have hlo :=
            (lemma_upper_bound_1a hH0 hH1 hK0 hK1 hZ_gp hZ_mean hZ_cov (m := m) (n := n) hj1 hk).1
          have hb :=
            (lemma_upper_bound_1b_lt hH0 hH_lt hK0 hK1 hZ_gp hZ_mean hZ_cov
              (m := m) (n := n) hj1 hk).trans
            (mul_le_mul_of_nonneg_left (min_le_right _ _)
              (mul_nonneg (trifbmBoundConst₂_pos hH0 hK0 hK1).le (by positivity)))
          have hsq := pow_le_pow_left₀ hlo hb 2
          have hj_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj1
          have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
          have hjk_sq :
              ((((j - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) ^ (2 * H - 1)) ^ 2 =
                ((j - 1 : ℕ) : ℝ) ^ (4 * H - 2) * ((k - 1 : ℕ) : ℝ) ^ (4 * H - 2) := by
            rw [Real.mul_rpow hj_pos.le hk_pos.le, mul_pow,
              ← Real.rpow_natCast (((j - 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hj_pos.le,
              ← Real.rpow_natCast (((k - 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
            congr 2 <;> norm_num <;> ring
          have hk_num_sq : (((k - 1 : ℕ) : ℝ) ^ (2 * H * K - 4 * H)) ^ 2 =
              ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) := by
            rw [← Real.rpow_natCast (((k - 1 : ℕ) : ℝ) ^ _), ← Real.rpow_mul hk_pos.le]
            congr 1; norm_num; ring
          have hk_comb : ((k - 1 : ℕ) : ℝ) ^ (4 * H - 2) *
              ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) =
              ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 4 * H - 2) := by
            rw [← Real.rpow_add hk_pos]; congr 1; ring
          have hden_sq :
              (((2 : ℝ) ^ (2 * H * (m : ℝ) + (2 * H * K - 2 * H) * (n : ℝ))) ^ 2)⁻¹ =
                (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ) - 4 * H * (m : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le,
              ← Real.rpow_neg two_pos.le]
            congr 1; ring
          refine hsq.trans_eq ?_
          rw [mul_pow, mul_pow, div_pow, div_eq_mul_inv, hjk_sq, hk_num_sq, hden_sq]
          calc trifbmBoundConst₂ H K ^ 2 *
                  (((j - 1 : ℕ) : ℝ) ^ (4 * H - 2) * ((k - 1 : ℕ) : ℝ) ^ (4 * H - 2)) *
                  (((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H) *
                    (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ) - 4 * H * (m : ℝ)))
              = trifbmBoundConst₂ H K ^ 2 *
                  (((k - 1 : ℕ) : ℝ) ^ (4 * H - 2) * ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 8 * H)) *
                  (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ) - 4 * H * (m : ℝ)) *
                  ((j - 1 : ℕ) : ℝ) ^ (4 * H - 2) := by ring
            _ = _ := by rw [hk_comb]
        have hsum := Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at hsum
        have hsum2 : ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), ((j - 1 : ℕ) : ℝ) ^ (4 * H - 2) ≤
            ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), (j : ℝ) ^ (4 * H - 2) :=
          sum_Icc_pred_le (fun j ↦ (j : ℝ) ^ (4 * H - 2))
            fun j ↦ Real.rpow_nonneg j.cast_nonneg _
        have hpow : (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
            (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ) - 4 * H * (m : ℝ)) =
            (2 : ℝ) ^ ((4 * H - 2 * H * K) * (n : ℝ)) *
              (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) := by
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]; congr 1; push_cast; ring
        calc (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
              ∑ j ∈ Finset.Icc (2 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2
            ≤ trifbmBoundConst₂ H K ^ 2 * ((k - 1 : ℕ) : ℝ) ^ (4 * H * K - 4 * H - 2) *
                ((2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
                  (2 : ℝ) ^ ((4 * H - 4 * H * K) * (n : ℝ) - 4 * H * (m : ℝ))) *
                ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), (j : ℝ) ^ (4 * H - 2) := by
              have hmul1 := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hsum2
                (by positivity))) (by positivity : 0 ≤ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)))
              exact hmul1.trans_eq (by ring)
          _ = _ := by rw [hpow]; dsimp only [A_nk]; ring
      rcases lt_trichotomy H (1 / 4) with hq | hq | hq
      · obtain ⟨C, hC0, hC⟩ := sum_Icc_rpow_le_of_lt_neg_one (p := 4 * H - 2) (by linarith)
        have hlim : Tendsto (fun m : ℕ ↦ (A_nk * C) * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)))
            atTop (𝓝 0) := by
          have heq : (fun m : ℕ ↦ (A_nk * C) * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ))) =
              fun m : ℕ ↦ (A_nk * C) * ((2 : ℝ) ^ (2 * H * K - 4 * H)) ^ m := by
            ext m; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
          rw [heq]
          simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)))
        refine squeeze_zero hnn (fun m ↦ (hterm_le m).trans ?_) hlim
        calc A_nk * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) *
              ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), (j : ℝ) ^ (4 * H - 2)
            ≤ A_nk * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) * C := by gcongr; exact hC (2 ^ m)
          _ = (A_nk * C) * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) := by ring
      · have hlim : Tendsto (fun m : ℕ ↦ A_nk * (((m : ℝ) + 1) *
            (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)))) atTop (𝓝 0) := by
          have hpos : 0 < 4 * H - 2 * H * K := by nlinarith
          have hs := (summable_mul_rpow_two_neg hpos).tendsto_atTop_zero
          have hm1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) *
              (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ))) atTop (𝓝 0) := by
            refine squeeze_zero (fun m ↦ by positivity) (fun m ↦ ?_) hs
            rw [show -(4 * H - 2 * H * K) = 2 * H * K - 4 * H by ring]
            have hm_ge : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
            have hp : 0 ≤ (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) := by positivity
            calc ((m : ℝ) + 1) * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ))
                = 1 * ((m : ℝ) + 1) * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) := by ring
              _ ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) := by
                  gcongr
              _ = ((m : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) := by ring
          simpa using tendsto_const_nhds.mul hm1
        refine squeeze_zero hnn (fun m ↦ (hterm_le m).trans ?_) hlim
        have hharm := sum_Icc_rpow_neg_one_le m
        rw [show 4 * H - 2 = -1 by linarith]
        calc A_nk * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) *
              ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), (j : ℝ) ^ (-1 : ℝ)
            ≤ A_nk * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) * ((m : ℝ) + 1) := by gcongr
          _ = A_nk * (((m : ℝ) + 1) * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ))) := by ring
      · have hlim : Tendsto (fun m : ℕ ↦ (A_nk / (4 * H - 1)) *
            (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ))) atTop (𝓝 0) := by
          have heq : (fun m : ℕ ↦ (A_nk / (4 * H - 1)) *
              (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ))) =
              fun m : ℕ ↦ (A_nk / (4 * H - 1)) * ((2 : ℝ) ^ (2 * H * K - 1)) ^ m := by
            ext m; rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
          rw [heq]
          simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)))
        refine squeeze_zero hnn (fun m ↦ (hterm_le m).trans ?_) hlim
        have hsum_bd := sum_Icc_rpow_le_of_neg_one_lt_nonpos (p := 4 * H - 2)
          (by linarith) (by linarith) (2 ^ m)
        have hpow_s : ((2 ^ m : ℕ) : ℝ) ^ (4 * H - 2 + 1) / (4 * H - 2 + 1) =
            (2 : ℝ) ^ ((4 * H - 1) * (m : ℝ)) / (4 * H - 1) := by
          rw [show ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) by push_cast; rw [Real.rpow_natCast],
            ← Real.rpow_mul two_pos.le,
            show (m : ℝ) * (4 * H - 2 + 1) = (4 * H - 1) * (m : ℝ) by ring,
            show 4 * H - 2 + 1 = 4 * H - 1 by ring]
        rw [hpow_s] at hsum_bd
        have hpow : (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) *
            (2 : ℝ) ^ ((4 * H - 1) * (m : ℝ)) = (2 : ℝ) ^ ((2 * H * K - 1) * (m : ℝ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        calc A_nk * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) *
              ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), (j : ℝ) ^ (4 * H - 2)
            ≤ A_nk * (2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) *
                ((2 : ℝ) ^ ((4 * H - 1) * (m : ℝ)) / (4 * H - 1)) := by gcongr
          _ = (A_nk / (4 * H - 1)) * ((2 : ℝ) ^ ((2 * H * K - 4 * H) * (m : ℝ)) *
                (2 : ℝ) ^ ((4 * H - 1) * (m : ℝ))) := by ring
          _ = _ := by rw [hpow]
  simp_rw [hsplit, mul_add]
  simpa using hlim1.add hlim2

/-- Row-limit theorem `lim_{m → ∞} scaledDoubleIncrCovSum (2 * H * K) Z P m n = 0` for
`0 < H < 1`, `0 < K < 1`, `H * K < 1 / 2`, and fixed `n : ℕ`. -/
theorem tendsto_scaledDoubleIncrCovSum_trifbm_left {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H K : ℝ} (hH0 : 0 < H) (hH1 : H < 1) (hK0 : 0 < K) (hK1 : K < 1)
    (hHK : H * K < 1 / 2) {Z : ℝ≥0 → Ω → ℝ}
    (hZ_gp : IsGaussianProcess Z P) (hZ_mean : ∀ t : ℝ≥0, ∫ ω, Z t ω ∂P = 0)
    (hZ_cov : ∀ s t : ℝ≥0, cov[Z s, Z t; P] = trifbmCov H K s t)
    (n : ℕ) :
    Tendsto (fun m : ℕ ↦ scaledDoubleIncrCovSum (2 * H * K) Z P m n) atTop (𝓝 0) := by
  have heq (m : ℕ) : scaledDoubleIncrCovSum (2 * H * K) Z P m n =
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ n),
        (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
          ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2 := by
    rw [scaledDoubleIncrCovSum_apply, Finset.sum_comm, Finset.mul_sum]
  simp_rw [heq]
  have hsum : ∀ s : Finset ℕ, (∀ k ∈ s,
      Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2) atTop (𝓝 0)) →
      Tendsto (fun m : ℕ ↦ ∑ k ∈ s,
        (2 : ℝ) ^ (2 * H * K * ((m + n : ℕ) : ℝ)) *
          ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), incrCov Z P m n j k ^ 2) atTop (𝓝 0) := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hs a (Finset.mem_insert_self a s)).add
        (ih fun k hk ↦ hs k (Finset.mem_insert_of_mem hk))
  refine hsum _ fun k hk ↦ ?_
  have hk_ge : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rcases eq_or_lt_of_le hk_ge with rfl | hk_gt
  · exact tendsto_scaled_row_k1 hH0 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov n
  · exact tendsto_scaled_row_kgt1 hH0 hH1 hK0 hK1 hHK hZ_gp hZ_mean hZ_cov n hk_gt

end DoubleSumLimits

end

end

end Papers.arxiv_2105_02385

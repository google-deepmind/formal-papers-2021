module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingya Long, Zhengbang Li, Wei Zhang,
   Qizhai Li, "The Cauchy Combination Test under Arbitrary Dependence Structures",
   arXiv:2107.06040 (v4), https://arxiv.org/abs/2107.06040. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_06040.PowerAux

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Probability.Independence.CharacteristicFunction
import Papers.arxiv_2107_06040.GaussianLemmas
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Cramér Quantile Threshold, Cauchy Remainder Tail Bounds, and Detectable-Signal Convergence

Supporting bounds for the callback-free Theorem 3 power comparisons (`ArkivCCT.tex:213–221,
753–817`) under standard Lean axioms:

1. Sharp Cramér extreme-value quantile comparison (`cramer_quantile_le_maxAbs_threshold`,
   using the exact constant `π` rather than `2π`).
2. Distributional law of `twoSidedNormalPValue` and its Cauchy transform on `gaussianReal 0 1`
   (`hasLaw_twoSidedNormalPValue_gaussianReal`,
   `hasLaw_cauchyTransform_twoSidedNormalPValue_gaussianReal`), exact Cauchy convolution law for
   independent weighted null coordinates (`hasLaw_sum_cauchyTransform_null_indep`), and
   non-central Gaussian lower-tail bounds (`measureReal_cauchyTransform_twoSidedNormalPValue_le`,
   `multivariateGaussian_sum_cauchyTransform_le_prob`).
3. Shared signal/null tail helpers (`cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le`,
   `tendsto_prob_abs_le_one_zero`, `tendsto_cct_power_one_of_single_signal_rpow`).

## Main declarations

- `Papers.«arxiv-2107.06040».cramer_quantile_le_maxAbs_threshold`
- `Papers.«arxiv-2107.06040».hasLaw_twoSidedNormalPValue_gaussianReal`,
  `Papers.«arxiv-2107.06040».hasLaw_cauchyTransform_twoSidedNormalPValue_gaussianReal`
- `Papers.«arxiv-2107.06040».measureReal_cauchyTransform_twoSidedNormalPValue_le`,
  `Papers.«arxiv-2107.06040».multivariateGaussian_sum_cauchyTransform_le_prob`,
  `Papers.«arxiv-2107.06040».hasLaw_sum_cauchyTransform_null_indep`
- `Papers.«arxiv-2107.06040».cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le`,
  `Papers.«arxiv-2107.06040».tendsto_prob_abs_le_one_zero`,
  `Papers.«arxiv-2107.06040».tendsto_cct_power_one_of_single_signal_rpow`
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped Topology Matrix NNReal

/-! ### 1. Sharp Cramér Extreme-Value Quantile Comparison (`ArkivCCT.tex:775 vs 812`) -/

/-- **Cramér extreme-value quantile comparison (`ArkivCCT.tex:775 vs 812`)**:
for any `c₀ > 0`, `B > 0`, and `G : ℝ` satisfying `0 < Real.log (c₀ / (π * B)) + G`, and any
remainder `rem = O(1 / log m_n)` with `m_n → ∞`, eventually for all large `n`:
$$\Phi^{-1}\!\left(1 - \frac{1}{2\pi} \arctan\!\left(\frac{c_0}{B m_n}\right)\right)
  \le a_{m_n} + b_{m_n} G + \mathrm{rem}_n.$$ -/
theorem cramer_quantile_le_maxAbs_threshold {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    {c₀ B G : ℝ} (hc₀ : 0 < c₀) (hB : 0 < B)
    (h_slack : 0 < Real.log (c₀ / (π * B)) + G)
    {rem : ℕ → ℝ}
    (hrem : rem =O[atTop] (fun n ↦ 1 / Real.log (m n))) :
    ∀ᶠ n in atTop,
      (gaussianReal 0 1).quantile (1 - (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ)))) ≤
        maxAbsLocation (m n) + maxAbsScale (m n) * G + rem n := by
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  let gap : ℝ := Real.log (c₀ / (π * B)) + G
  let θ : ℝ := Real.exp (-gap / 2)
  have hθ_pos : 0 < θ := Real.exp_pos _
  have hθ_lt1 : θ < 1 := Real.exp_lt_one_iff.mpr (by dsimp only [gap]; linarith)
  let x₀ : ℝ := Real.sqrt (1 / θ - 1)
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (sub_pos.mpr (one_lt_one_div hθ_pos hθ_lt1))
  let a : ℝ := θ * c₀ / (2 * π * B)
  have ha : 0 < a := by positivity
  have h_cramer := (cramerQuantileApprox_nat_isBigO ha).comp_tendsto hm_top
  rw [Asymptotics.isBigO_iff] at h_cramer hrem
  obtain ⟨C_cr, hcr_bound⟩ := h_cramer
  obtain ⟨C_rem, hrem_bound⟩ := hrem
  let C_tot : ℝ := max C_cr 0 + max C_rem 0
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  have h_lim_zero : Tendsto (fun n ↦ C_tot / Real.sqrt (Real.log (m n))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hm_real))
  have h_gap_pos : 0 < gap / (4 * Real.sqrt 2) := by dsimp only [gap]; positivity
  have h_small_arg : ∀ᶠ n in atTop, c₀ / (B * (m n : ℝ)) ≤ x₀ := by
    have h_lim : Tendsto (fun n ↦ c₀ / (B * (m n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hm_real.const_mul_atTop hB)
    exact (h_lim.eventually (Iio_mem_nhds hx₀_pos)).mono fun _ h ↦ h.le
  have h_a_lt_m : ∀ᶠ n in atTop, a / (m n : ℝ) < 1 / 2 := by
    have h_lim : Tendsto (fun n ↦ a / (m n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hm_real
    exact h_lim.eventually (Iio_mem_nhds (by norm_num))
  have h_atan_lt : ∀ᶠ n in atTop,
      (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) < 1 / 2 := by
    have h_lim : Tendsto (fun n ↦ (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ c₀ / (B * (m n : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (hm_real.const_mul_atTop hB)
      simpa using ((Real.continuous_arctan.tendsto 0).comp h1).const_mul (1 / (2 * π))
    exact h_lim.eventually (Iio_mem_nhds (by norm_num))
  have h_θ_le_arctan : ∀ x ∈ Icc (0 : ℝ) x₀, θ * x ≤ Real.arctan x := by
    intro x hx
    have hmono : MonotoneOn (fun t : ℝ ↦ Real.arctan t - θ * t) (Icc 0 x₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x₀)
        (Real.continuous_arctan.sub (continuous_const.mul continuous_id)).continuousOn
        (fun t _ ↦
          ((Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).const_mul θ) :
            HasDerivAt (fun s : ℝ ↦ Real.arctan s - θ * s) _ t)
            |>.differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hderiv : deriv (fun s : ℝ ↦ Real.arctan s - θ * s) t = (1 + t ^ 2)⁻¹ - θ := by
        have hd : deriv (Real.arctan - fun s : ℝ ↦ θ * s) t = 1 / (1 + t ^ 2) - θ * 1 :=
          ((Real.hasDerivAt_arctan t).sub ((hasDerivAt_id t).const_mul θ)).deriv
        change deriv (fun s : ℝ ↦ Real.arctan s - θ * s) t = 1 / (1 + t ^ 2) - θ * 1 at hd
        simpa [one_div, mul_one] using hd
      rw [hderiv]
      have htsq : t ^ 2 ≤ x₀ ^ 2 := pow_le_pow_left₀ ht.1.le ht.2.le 2
      have hx0sq : x₀ ^ 2 = 1 / θ - 1 :=
        Real.sq_sqrt (sub_nonneg.mpr (one_lt_one_div hθ_pos hθ_lt1).le)
      have hinv : θ ≤ (1 + t ^ 2)⁻¹ := by
        rw [← inv_inv θ]
        exact inv_anti₀ (by positivity) (by rw [one_div] at hx0sq; linarith)
      linarith
    have h0 := hmono ⟨le_rfl, hx₀_pos.le⟩ hx hx.1
    simp only [Real.arctan_zero, mul_zero, sub_self] at h0
    linarith
  have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  filter_upwards [hm_ge3, hcr_bound, hrem_bound, h_small_arg, h_a_lt_m, h_atan_lt,
    h_lim_zero.eventually (Iio_mem_nhds h_gap_pos)] with
    n hn hcr hrem_n harg_le h_am h_at hsmall
  have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
  have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
  have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
  have h_atan_ge : a / (m n : ℝ) ≤ (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) := by
    have h1 := h_θ_le_arctan (c₀ / (B * (m n : ℝ))) ⟨by positivity, harg_le⟩
    calc a / (m n : ℝ) = (1 / (2 * π)) * (θ * (c₀ / (B * (m n : ℝ)))) := by
          dsimp only [a]; ring
      _ ≤ (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have h_prob_le : 1 - (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) ≤
      1 - a / (m n : ℝ) := by linarith
  have h_u1_pos : 0 < 1 - (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ))) := by linarith
  have h_u2_lt1 : 1 - a / (m n : ℝ) < 1 := by linarith [show 0 < a / (m n : ℝ) by positivity]
  have h_quant_mono :
      (gaussianReal 0 1).quantile (1 - (1 / (2 * π)) * Real.arctan (c₀ / (B * (m n : ℝ)))) ≤
        (gaussianReal 0 1).quantile (1 - a / (m n : ℝ)) := by
    rw [← (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
      Measure.cdf_quantile (gaussianReal 0 1) h_cdf_cont h_u1_pos (h_prob_le.trans_lt h_u2_lt1),
      Measure.cdf_quantile (gaussianReal 0 1) h_cdf_cont (lt_of_lt_of_le h_u1_pos h_prob_le)
        h_u2_lt1]
    exact h_prob_le
  dsimp only [Function.comp_apply] at hcr
  have hinv_pos : 0 < 1 / Real.log (m n) := one_div_pos.mpr hlog_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hinv_pos] at hcr hrem_n
  have hcr_abs : |(gaussianReal 0 1).quantile (1 - a / (m n : ℝ)) -
      cramerQuantileApprox a (m n)| ≤ C_tot / Real.log (m n) := by
    calc |(gaussianReal 0 1).quantile (1 - a / (m n : ℝ)) - cramerQuantileApprox a (m n)|
        ≤ C_cr * (1 / Real.log (m n)) := hcr
      _ ≤ C_tot * (1 / Real.log (m n)) :=
          mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))) (by positivity)
      _ = C_tot / Real.log (m n) := by ring
  have hrem_abs : |rem n| ≤ C_tot / Real.log (m n) := by
    calc |rem n| ≤ C_rem * (1 / Real.log (m n)) := hrem_n
      _ ≤ C_tot * (1 / Real.log (m n)) :=
          mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))) (by positivity)
      _ = C_tot / Real.log (m n) := by ring
  have h_cr_le : (gaussianReal 0 1).quantile (1 - a / (m n : ℝ)) ≤
      cramerQuantileApprox a (m n) + C_tot / Real.log (m n) := by
    linarith [(abs_le.mp hcr_abs).2]
  have h_rem_ge : -rem n ≤ C_tot / Real.log (m n) := by
    linarith [(abs_le.mp hrem_abs).1]
  have h_log_2a : Real.log (2 * a) = -gap / 2 + Real.log (c₀ / (π * B)) := by
    have h2a : 2 * a = θ * (c₀ / (π * B)) := by dsimp only [a]; ring
    rw [h2a, Real.log_mul hθ_pos.ne' (by positivity), Real.log_exp]
  have h_log_a : -Real.log a = Real.log 2 - (-gap / 2 + Real.log (c₀ / (π * B))) := by
    rw [← h_log_2a, Real.log_mul two_ne_zero ha.ne']; ring
  have h8 : Real.sqrt (8 * Real.log (m n)) = 2 * Real.sqrt (2 * Real.log (m n)) := by
    rw [show 8 * Real.log (m n) = 4 * (2 * Real.log (m n)) by ring,
      Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2L : Real.sqrt (2 * Real.log (m n)) = Real.sqrt 2 * Real.sqrt (Real.log (m n)) :=
    Real.sqrt_mul zero_le_two (Real.log (m n))
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h_cramer_rw : cramerQuantileApprox a (m n) =
      Real.sqrt (2 * Real.log (m n)) -
        (Real.log (Real.log (m n)) + Real.log (4 * π)) / Real.sqrt (8 * Real.log (m n)) +
        (-Real.log a) / Real.sqrt (2 * Real.log (m n)) := by
    rw [cramerQuantileApprox_def]; ring
  have h_cr_diff : (maxAbsLocation (m n) + maxAbsScale (m n) * G) - cramerQuantileApprox a (m n) =
      (gap / (2 * Real.sqrt 2)) / Real.sqrt (Real.log (m n)) := by
    rw [maxAbsLocation_def, maxAbsScale_def, h_cramer_rw, h_log_a, h8, h2L, hlog4]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsl : Real.sqrt (Real.log (m n)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
    dsimp only [gap]
    field_simp [hs2, hsl]
    ring
  have h_slack_ge : 2 * (C_tot / Real.log (m n)) <
      (maxAbsLocation (m n) + maxAbsScale (m n) * G) - cramerQuantileApprox a (m n) := by
    rw [h_cr_diff]
    have h2_lt : 2 * (C_tot / Real.sqrt (Real.log (m n))) < gap / (2 * Real.sqrt 2) := by
      linarith [show gap / (2 * Real.sqrt 2) = 2 * (gap / (4 * Real.sqrt 2)) by ring]
    have hdiv := div_lt_div_of_pos_right h2_lt (Real.sqrt_pos.mpr hlog_pos)
    have hsqL : Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (m n)) = Real.log (m n) :=
      Real.mul_self_sqrt hlog_pos.le
    have hlhs_eq : 2 * (C_tot / Real.sqrt (Real.log (m n))) / Real.sqrt (Real.log (m n)) =
        2 * (C_tot / Real.log (m n)) := by
      rw [mul_div_assoc, div_div, hsqL]
    linarith
  linarith [h_quant_mono]

/-! ### 2. Gaussian p-Value Cauchy Law and Lower-Tail Remainder Bounds -/

/-- Under the null standard normal distribution `gaussianReal 0 1`, `twoSidedNormalPValue` has
exact law `unitUniformMeasure`. -/
theorem hasLaw_twoSidedNormalPValue_gaussianReal :
    HasLaw twoSidedNormalPValue unitUniformMeasure (gaussianReal 0 1) := by
  have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  have hm : Measurable twoSidedNormalPValue := by
    have hfun : twoSidedNormalPValue = fun z : ℝ ↦ 2 * (1 - cdf (gaussianReal 0 1) |z|) :=
      funext twoSidedNormalPValue_apply
    rw [hfun]
    exact measurable_const.mul (measurable_const.sub (h_cdf_cont.comp continuous_abs).measurable)
  refine ⟨hm.aemeasurable, ?_⟩
  have hprob : IsProbabilityMeasure ((gaussianReal 0 1).map twoSidedNormalPValue) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, map_measureReal_apply hm measurableSet_Iic, cdf_unitUniformMeasure]
  rcases le_or_gt x 0 with hx0 | hx0
  · have h_empty : twoSidedNormalPValue ⁻¹' Iic x = ∅ := by
      ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      rw [twoSidedNormalPValue_apply]
      linarith [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero |z|]
    rw [h_empty, measureReal_empty, max_eq_left (min_le_of_left_le hx0)]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have h_univ : twoSidedNormalPValue ⁻¹' Iic x = univ := by
        ext z; simp only [mem_preimage, mem_Iic, mem_univ, iff_true, twoSidedNormalPValue_apply]
        have hhalf : (1 / 2 : ℝ) ≤ cdf (gaussianReal 0 1) |z| := by
          rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
          exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
            (abs_nonneg z)
        linarith
      rw [h_univ, probReal_univ, min_eq_right hx1, max_eq_right zero_le_one]
    · let q : ℝ := (gaussianReal 0 1).quantile (1 - x / 2)
      have hq_cdf : cdf (gaussianReal 0 1) q = 1 - x / 2 :=
        Measure.cdf_quantile _ h_cdf_cont (by linarith) (by linarith)
      have hq_pos : 0 < q := by
        have h0 : cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) q := by
          rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, hq_cdf]; linarith
        exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp h0
      have hpre : twoSidedNormalPValue ⁻¹' Iic x = Iic (-q) ∪ Ici q := by
        ext z
        simp only [mem_preimage, mem_Iic, mem_union, mem_Ici, twoSidedNormalPValue_apply]
        have h1 : 2 * (1 - cdf (gaussianReal 0 1) |z|) ≤ x ↔
            cdf (gaussianReal 0 1) q ≤ cdf (gaussianReal 0 1) |z| := by
          rw [hq_cdf]; constructor <;> intro h <;> linarith
        rw [h1, (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le]
        simp only [le_abs]
        constructor
        · rintro (hpos | hneg)
          · exact Or.inr hpos
          · exact Or.inl (by linarith)
        · rintro (hneg | hpos)
          · exact Or.inr (by linarith)
          · exact Or.inl hpos
      have hdisj : Disjoint (Iic (-q)) (Ici q) :=
        Set.disjoint_iff.mpr fun z ⟨h1, h2⟩ ↦ by
          simp only [mem_Iic, mem_Ici] at h1 h2; linarith
      have hns : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
        ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
      have h_lo : (gaussianReal 0 1).real (Iic (-q)) = x / 2 := by
        rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hq_cdf]; ring
      have h_hi : (gaussianReal 0 1).real (Ici q) = x / 2 := by
        rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
          measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 1)),
          ← cdf_eq_real, hq_cdf]
        ring
      rw [hpre, measureReal_union hdisj measurableSet_Ici, h_lo, h_hi,
        min_eq_left hx1.le, max_eq_right hx0.le]
      ring

/-- Under `gaussianReal 0 1`, `cauchyTransform (twoSidedNormalPValue z)` follows
`cauchyMeasure 0 1`. -/
theorem hasLaw_cauchyTransform_twoSidedNormalPValue_gaussianReal :
    HasLaw (fun z : ℝ ↦ cauchyTransform (twoSidedNormalPValue z))
      (cauchyMeasure 0 1) (gaussianReal 0 1) :=
  hasLaw_cauchyTransform_of_unitUniformMeasure hasLaw_twoSidedNormalPValue_gaussianReal

/-- For ANY mean `μ : ℝ` and `t > 0`, the lower tail `P_{Z ~ N(μ, 1)}(cauchyTransform (p(Z)) ≤ -t)`
is bounded above by the null standard Cauchy tail `stdCauchyTail t` (`< 1 / (π * t)`). -/
theorem measureReal_cauchyTransform_twoSidedNormalPValue_le (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    (gaussianReal μ 1).real {z : ℝ | cauchyTransform (twoSidedNormalPValue z) ≤ -t} ≤
      stdCauchyTail t := by
  let u₀ : ℝ := 1 / 2 + stdCauchyTail t / 2
  have hst_pos : 0 < stdCauchyTail t := stdCauchyTail_pos t
  have hst_lt_half : stdCauchyTail t < 1 / 2 := by
    rw [stdCauchyTail_eq_arctan_inv_div_pi ht, div_lt_iff₀ pi_pos]
    linarith [Real.arctan_lt_pi_div_two (1 / t)]
  have hu₀_mem : u₀ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [u₀]; linarith, by dsimp only [u₀]; linarith⟩
  have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  let q : ℝ := (gaussianReal 0 1).quantile u₀
  have hq_cdf : cdf (gaussianReal 0 1) q = u₀ :=
    Measure.cdf_quantile _ h_cdf_cont hu₀_mem.1 hu₀_mem.2
  have hq_pos : 0 < q := by
    have h0 : cdf (gaussianReal 0 1) 0 < cdf (gaussianReal 0 1) q := by
      rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, hq_cdf]
      dsimp only [u₀]; linarith
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt.mp h0
  have hsub : {z : ℝ | cauchyTransform (twoSidedNormalPValue z) ≤ -t} ⊆ Icc (-q) q := by
    intro z hz
    simp only [mem_ofPred_eq] at hz
    have hz_ne0 : z ≠ 0 := by
      intro h0
      rw [h0, twoSidedNormalPValue_apply, abs_zero,
        TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero,
        show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, cauchyTransform_apply,
        show (1 / 2 - (1 : ℝ)) * π = -(π / 2) by ring,
        Real.tan_neg, Real.tan_pi_div_two, neg_zero] at hz
      linarith
    have hp_mem : twoSidedNormalPValue z ∈ Ioo (0 : ℝ) 1 := by
      simpa only [twoSidedNormalPValue_apply, abs_abs] using
        twoSidedNormalPValue_mem_Ioo_of_pos (abs_pos.mpr hz_ne0)
    have hle := (cauchyTransform_le_iff_of_mem_Ioo hp_mem).mp hz
    rw [Real.arctan_neg, neg_div, sub_neg_eq_add, twoSidedNormalPValue_apply] at hle
    have hcdf_le : cdf (gaussianReal 0 1) |z| ≤ cdf (gaussianReal 0 1) q := by
      rw [hq_cdf]
      dsimp only [u₀]
      rw [stdCauchyTail_def]
      linarith
    have habs_le : |z| ≤ q :=
      (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le.mp hcdf_le
    exact abs_le.mp habs_le
  have h_meas_eq : (gaussianReal μ 1).real (Icc (-q) q) =
      cdf (gaussianReal 0 1) (q - μ) - cdf (gaussianReal 0 1) (-q - μ) := by
    have h1 := TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one μ one_ne_zero
      (by linarith : -q ≤ q) Ioo_subset_Icc_self Subset.rfl
    simpa using h1
  let g : ℝ → ℝ := fun u ↦ cdf (gaussianReal 0 1) (q - u) - cdf (gaussianReal 0 1) (-q - u)
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by
    dsimp only [g]
    rw [show q - -u = -(-q - u) by ring, show -q - -u = -(q - u) by ring,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
    ring
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ fun u hu ↦ ?_
    · exact ((h_cdf_cont.comp (continuous_const.sub continuous_id)).sub
        (h_cdf_cont.comp (continuous_const.sub continuous_id))).continuousOn
    · intro u _
      have hd1 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (q - u)).comp u
        ((hasDerivAt_const u q).sub (hasDerivAt_id u))
      have hd2 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-q - u)).comp u
        ((hasDerivAt_const u (-q)).sub (hasDerivAt_id u))
      exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hu
      have hd1 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (q - u)).comp u
        ((hasDerivAt_const u q).sub (hasDerivAt_id u))
      have hd2 := (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-q - u)).comp u
        ((hasDerivAt_const u (-q)).sub (hasDerivAt_id u))
      have hderiv : deriv g u = gaussianPDFReal 0 1 (-q - u) - gaussianPDFReal 0 1 (q - u) := by
        have h1 : deriv g u =
            gaussianPDFReal 0 1 (q - u) * (0 - 1) - gaussianPDFReal 0 1 (-q - u) * (0 - 1) :=
          (hd1.sub hd2).deriv
        linarith
      rw [hderiv, sub_nonpos]
      simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hu' : 0 < u := hu
      have hsq : (q - u) ^ 2 ≤ (-q - u) ^ 2 := by nlinarith [hq_pos, hu']
      linarith
  have hg_abs : g μ = g |μ| := by
    rcases le_or_gt 0 μ with hμ | hμ
    · rw [abs_of_nonneg hμ]
    · rw [abs_of_neg hμ, hg_even]
  have hg_le0 : g μ ≤ g 0 := by
    rw [hg_abs]
    exact hg_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr (abs_nonneg μ)) (abs_nonneg μ)
  have hg0 : g 0 = stdCauchyTail t := by
    dsimp only [g]
    rw [sub_zero, sub_zero, TauCeti.Probability.cdf_gaussianReal_zero_one_neg, hq_cdf]
    dsimp only [u₀]; ring
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans (h_meas_eq ▸ hg_le0.trans_eq hg0)

/-- Union-bound lower-tail estimate for ANY weighted sum of Cauchy-transformed normal variates
under arbitrary positive-semidefinite correlation matrices `R` with unit diagonal:
`P(∑_{j ∈ S} ω_j T(Z_j) ≤ -M) ≤ |S| * (∑_{j ∈ S} ω_j) / (π * M)`. -/
theorem multivariateGaussian_sum_cauchyTransform_le_prob {m : ℕ}
    {μ : EuclideanSpace ℝ (Fin m)} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i = 1)
    {S : Finset (Fin m)} {ω : Fin m → ℝ} (hω : ∀ j ∈ S, 0 ≤ ω j)
    {M : ℝ} (hM : 0 < M) :
    (multivariateGaussian μ R).real {z : EuclideanSpace ℝ (Fin m) |
        ∑ j ∈ S, ω j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -M} ≤
      (S.card : ℝ) * (∑ j ∈ S, ω j) / (π * M) := by
  let W : ℝ := ∑ j ∈ S, ω j
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hω
  rcases hW_nn.eq_or_lt with hW0 | hW_pos
  · have h_all0 : ∀ j ∈ S, ω j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j hj ↦ hω j hj).mp hW0.symm
    have h_empty : {z : EuclideanSpace ℝ (Fin m) |
        ∑ j ∈ S, ω j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -M} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      rw [Finset.sum_eq_zero fun j hj ↦ by rw [h_all0 j hj, zero_mul]]
      linarith
    rw [h_empty, measureReal_empty]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hW_nn) (by positivity)
  · have h_ex_pos : ∃ j₀ ∈ S, 0 < ω j₀ := by
      by_contra hnone
      push Not at hnone
      have hle0 : W ≤ 0 := Finset.sum_nonpos hnone
      linarith
    obtain ⟨j₀, hj₀_mem, hj₀_pos⟩ := h_ex_pos
    have hsub : {z : EuclideanSpace ℝ (Fin m) |
        ∑ j ∈ S, ω j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -M} ⊆
        ⋃ j ∈ S, {z : EuclideanSpace ℝ (Fin m) |
          cauchyTransform (twoSidedNormalPValue (z j)) ≤ -(M / W)} := by
      intro z hz
      simp only [mem_ofPred_eq, mem_iUnion] at hz ⊢
      by_contra hnot
      push Not at hnot
      have h_lt : -M < ∑ j ∈ S, ω j * cauchyTransform (twoSidedNormalPValue (z j)) := by
        have hsum_eq : -M = ∑ j ∈ S, ω j * (-(M / W)) := by
          rw [← Finset.sum_mul]
          change -M = W * (-(M / W))
          field_simp [hW_pos.ne']
        rw [hsum_eq]
        exact Finset.sum_lt_sum
          (fun j hj ↦ mul_le_mul_of_nonneg_left (hnot j hj).le (hω j hj))
          ⟨j₀, hj₀_mem, mul_lt_mul_of_pos_left (hnot j₀ hj₀_mem) hj₀_pos⟩
      linarith
    have h_union_le : ∀ (T : Finset (Fin m)) (E : Fin m → Set (EuclideanSpace ℝ (Fin m))),
        (multivariateGaussian μ R).real (⋃ j ∈ T, E j) ≤
          ∑ j ∈ T, (multivariateGaussian μ R).real (E j) := by
      intro T E
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert has]
        exact (measureReal_union_le (μ := multivariateGaussian μ R) _ _).trans
          (add_le_add le_rfl ih)
    have h_term : ∀ j ∈ S, (multivariateGaussian μ R).real
        {z : EuclideanSpace ℝ (Fin m) |
          cauchyTransform (twoSidedNormalPValue (z j)) ≤ -(M / W)} ≤ W / (π * M) := by
      intro j _
      have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := μ) hR (i := j)
      have hpre : {z : EuclideanSpace ℝ (Fin m) |
          cauchyTransform (twoSidedNormalPValue (z j)) ≤ -(M / W)} =
          (fun z : EuclideanSpace ℝ (Fin m) ↦ z j) ⁻¹'
            {x : ℝ | cauchyTransform (twoSidedNormalPValue x) ≤ -(M / W)} := rfl
      have hm_set :
          MeasurableSet {x : ℝ | cauchyTransform (twoSidedNormalPValue x) ≤ -(M / W)} := by
        have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
          (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
        have hm_p : Measurable twoSidedNormalPValue := by
          have hfun : twoSidedNormalPValue = fun x : ℝ ↦ 2 * (1 - cdf (gaussianReal 0 1) |x|) :=
            funext twoSidedNormalPValue_apply
          rw [hfun]
          exact measurable_const.mul
            (measurable_const.sub (h_cdf_cont.comp continuous_abs).measurable)
        exact measurableSet_Iic.preimage (measurable_cauchyTransform.comp hm_p)
      rw [hpre, measureReal_def, hmp.measure_preimage hm_set.nullMeasurableSet, ← measureReal_def]
      have hv : (R j j).toNNReal = 1 := by rw [hdiag j]; simp
      rw [hv]
      have hle := measureReal_cauchyTransform_twoSidedNormalPValue_le (μ j) (div_pos hM hW_pos)
      have hlt := stdCauchyTail_lt_inv_pi_mul (div_pos hM hW_pos)
      have heq : 1 / (π * (M / W)) = W / (π * M) := by
        field_simp [pi_ne_zero, hM.ne', hW_pos.ne']
      exact hle.trans (hlt.le.trans_eq heq)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    refine (h_union_le S _).trans ?_
    calc ∑ j ∈ S, (multivariateGaussian μ R).real {z |
            cauchyTransform (twoSidedNormalPValue (z j)) ≤ -(M / W)}
        ≤ ∑ _j ∈ S, W / (π * M) := Finset.sum_le_sum h_term
      _ = (S.card : ℝ) * W / (π * M) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- For independent standard normal coordinates (`R = 1` and `μ_j = 0` on `S`), a nonnegative
weighted sum `∑_{j ∈ S} ω_j T(Z_j)` follows the exact scaled Cauchy distribution
`cauchyMeasure 0 ⟨∑_{j ∈ S} ω_j, ...⟩`. -/
theorem hasLaw_sum_cauchyTransform_null_indep {m : ℕ}
    {μ : EuclideanSpace ℝ (Fin m)} {S : Finset (Fin m)}
    (hμ : ∀ j ∈ S, μ j = 0) {ω : Fin m → ℝ} (hω : ∀ j ∈ S, 0 ≤ ω j) :
    HasLaw (fun z : EuclideanSpace ℝ (Fin m) ↦
        ∑ j ∈ S, ω j * cauchyTransform (twoSidedNormalPValue (z j)))
      (cauchyMeasure 0 ⟨∑ j ∈ S, ω j, Finset.sum_nonneg hω⟩)
      (multivariateGaussian μ 1) := by
  have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
  have hm_p : Measurable twoSidedNormalPValue := by
    have hfun : twoSidedNormalPValue = fun x : ℝ ↦ 2 * (1 - cdf (gaussianReal 0 1) |x|) :=
      funext twoSidedNormalPValue_apply
    rw [hfun]
    exact measurable_const.mul (measurable_const.sub (h_cdf_cont.comp continuous_abs).measurable)
  have hm_T : Measurable (fun x : ℝ ↦ cauchyTransform (twoSidedNormalPValue x)) :=
    measurable_cauchyTransform.comp hm_p
  have hm_sum : Measurable (fun z : EuclideanSpace ℝ (Fin m) ↦
      ∑ j ∈ S, ω j * cauchyTransform (twoSidedNormalPValue (z j))) :=
    Finset.measurable_sum S fun j _ ↦
      measurable_const.mul (hm_T.comp (PiLp.continuous_apply 2 _ j).measurable)
  refine ⟨hm_sum.aemeasurable, ?_⟩
  let ν : Fin m → Measure ℝ := fun i ↦ gaussianReal (μ i) 1
  have hmap_pi : (multivariateGaussian μ (1 : Matrix (Fin m) (Fin m) ℝ)).map
      (fun z : EuclideanSpace ℝ (Fin m) ↦
        ∑ j ∈ S, ω j * cauchyTransform (twoSidedNormalPValue (z j))) =
      (Measure.pi ν).map (fun x : Fin m → ℝ ↦
        ∑ j ∈ S, ω j * cauchyTransform (twoSidedNormalPValue (x j))) := by
    rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi μ,
      Measure.map_map hm_sum (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).measurable]
    rfl
  rw [hmap_pi]
  have : IsProbabilityMeasure (cauchyMeasure 0 ⟨∑ j ∈ S, ω j, Finset.sum_nonneg hω⟩) :=
    ProbabilityTheory.instIsProbabilityMeasure_cauchyMeasure _ _
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  let X : Fin m → (Fin m → ℝ) → ℝ :=
    fun j x ↦ ω j * cauchyTransform (twoSidedNormalPValue (x j))
  have hmX : ∀ j : Fin m, Measurable (fun y : ℝ ↦ ω j * cauchyTransform (twoSidedNormalPValue y)) :=
    fun j ↦ measurable_const.mul hm_T
  have hind : iIndepFun (S.restrict X) (Measure.pi ν) :=
    (ProbabilityTheory.iIndepFun_pi (fun j ↦ (hmX j).aemeasurable)).restrict S
  have hcf_prod :
      charFun ((Measure.pi ν).map (fun x : Fin m → ℝ ↦ ∑ j ∈ S, X j x)) =
        ∏ j ∈ S, charFun ((Measure.pi ν).map (X j)) :=
    hind.charFun_map_fun_finsetSum_eq_prod
      (fun j _ ↦ (hmX j |>.comp (measurable_pi_apply j)).aemeasurable)
  have hcf_term : ∀ j ∈ S, charFun ((Measure.pi ν).map (X j)) t =
      Complex.exp (-((ω j * |t| : ℝ) : ℂ)) := by
    intro j hj
    have hmap_j : (Measure.pi ν).map (X j) =
        (cauchyMeasure 0 1).map (fun c : ℝ ↦ ω j * c) := by
      have heval := (MeasureTheory.measurePreserving_eval ν j).map_eq
      have hcomp : (Measure.pi ν).map (X j) =
          ((Measure.pi ν).map (fun x : Fin m → ℝ ↦ x j)).map
            (fun y : ℝ ↦ ω j * cauchyTransform (twoSidedNormalPValue y)) := by
        rw [Measure.map_map (hmX j) (measurable_pi_apply j)]
        rfl
      rw [hcomp, heval]
      dsimp only [ν]
      rw [hμ j hj, ← hasLaw_cauchyTransform_twoSidedNormalPValue_gaussianReal.map_eq,
        Measure.map_map (measurable_const_mul (ω j)) hm_T]
      rfl
    rw [hmap_j, MeasureTheory.charFun_apply_real,
      MeasureTheory.integral_map (measurable_const_mul (ω j)).aemeasurable (by fun_prop)]
    have h_cf_c :
        (∫ x : ℝ, Complex.exp ((t : ℂ) * ↑(ω j * x) * Complex.I) ∂cauchyMeasure 0 1) =
          charFun (cauchyMeasure 0 1) (t * ω j) := by
      rw [MeasureTheory.charFun_apply_real]
      congr 1; ext x; congr 1; push_cast; ring
    rw [h_cf_c, TauCeti.Probability.charFun_cauchyMeasure 0 1 (t * ω j)]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_one,
      Complex.ofReal_one, one_mul]
    rw [abs_mul, abs_of_nonneg (hω j hj), mul_comm |t| (ω j)]
  have hcf_lhs :
      charFun ((Measure.pi ν).map
        (fun x : Fin m → ℝ ↦ ∑ j ∈ S, ω j * cauchyTransform (twoSidedNormalPValue (x j)))) t =
        Complex.exp (-(((∑ j ∈ S, ω j) * |t| : ℝ) : ℂ)) := by
    calc charFun ((Measure.pi ν).map (fun x : Fin m → ℝ ↦ ∑ j ∈ S, X j x)) t
        = (∏ j ∈ S, charFun ((Measure.pi ν).map (X j))) t := congrArg (fun f ↦ f t) hcf_prod
      _ = ∏ j ∈ S, charFun ((Measure.pi ν).map (X j)) t := Finset.prod_apply t S _
      _ = ∏ j ∈ S, Complex.exp (-((ω j * |t| : ℝ) : ℂ)) := Finset.prod_congr rfl hcf_term
      _ = Complex.exp (∑ j ∈ S, -((ω j * |t| : ℝ) : ℂ)) := (Complex.exp_sum _ _).symm
      _ = Complex.exp (-(((∑ j ∈ S, ω j) * |t| : ℝ) : ℂ)) := by
          congr 1
          push_cast
          rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hcf_rhs :
      charFun (cauchyMeasure 0 ⟨∑ j ∈ S, ω j, Finset.sum_nonneg hω⟩) t =
        Complex.exp (-(((∑ j ∈ S, ω j) * |t| : ℝ) : ℂ)) := by
    have h := TauCeti.Probability.charFun_cauchyMeasure 0 ⟨∑ j ∈ S, ω j, Finset.sum_nonneg hω⟩ t
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] at h
    rw [Complex.ofReal_mul]
    exact h
  exact hcf_lhs.trans hcf_rhs.symm

/-! ### 3. Shared Signal/Null Tail Helpers for Theorem 3 -/

private lemma gaussianQ_one_lt_quarter : gaussianQ 1 < 1 / 4 := by
  have hq : gaussianQ 1 = millsRatio 1 * gaussianPDFReal 0 1 1 :=
    gaussianQ_eq_millsRatio_mul_gaussianPDFReal 1
  have hm : millsRatio 1 < 1 := by simpa using millsRatio_lt_inv zero_lt_one
  have hpdf_pos : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
  have h_prod : 4 < Real.sqrt (2 * π) * Real.exp (1 / 2) := by
    have hsq16 : (16 : ℝ) < (Real.sqrt (2 * π) * Real.exp (1 / 2)) ^ 2 := by
      have hexp : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [mul_pow, Real.sq_sqrt (by positivity), hexp]
      nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
    have hnn : 0 ≤ Real.sqrt (2 * π) * Real.exp (1 / 2) := by positivity
    exact lt_of_pow_lt_pow_left₀ 2 hnn (by linarith [hsq16])
  have hpdf_lt : gaussianPDFReal 0 1 1 < 1 / 4 := by
    simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, one_pow]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg (1 / 2), ← mul_inv,
      show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by positivity) (by norm_num)]
    exact h_prod
  rw [hq]
  exact (mul_lt_of_lt_one_left hpdf_pos hm).trans hpdf_lt

/-- Whenever `|x| ≥ 1`, `cauchyTransform (twoSidedNormalPValue x) ≥ 0`. -/
lemma cauchyTransform_twoSidedNormalPValue_nonneg_of_one_le {x : ℝ} (hx : 1 ≤ |x|) :
    0 ≤ cauchyTransform (twoSidedNormalPValue x) := by
  have hx0 : 0 < |x| := zero_lt_one.trans_le hx
  have hp_mem := twoSidedNormalPValue_mem_Ioo_of_pos hx0
  have hp_rw : twoSidedNormalPValue x = twoSidedNormalPValue |x| := by
    simp [twoSidedNormalPValue_apply]
  have hq_anti : gaussianQ |x| ≤ gaussianQ 1 := by
    rw [gaussianQ_eq_one_sub_cdf, gaussianQ_eq_one_sub_cdf]
    linarith [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hx]
  have hp_lt : twoSidedNormalPValue |x| < 1 / 2 := by
    rw [twoSidedNormalPValue_apply, abs_abs, ← gaussianQ_eq_one_sub_cdf]
    linarith [hq_anti.trans_lt gaussianQ_one_lt_quarter]
  rw [hp_rw, cauchyTransform_apply]
  exact Real.tan_nonneg_of_nonneg_of_le_pi_div_two
    (mul_nonneg (by linarith [hp_lt]) pi_pos.le)
    (by nlinarith [hp_mem.1, pi_pos])

/-- If every `j ∈ Ω n` has `|μ_{n,j}| ≥ √(2 log m_n) + 1`, then `P(∃ j ∈ Ω n, |Z_j| ≤ 1) → 0`. -/
lemma tendsto_prob_abs_le_one_zero {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    {μ : ∀ n, EuclideanSpace ℝ (Fin (m n))}
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    {Ω : ∀ n, Finset (Fin (m n))}
    (hμ_sig : ∀ᶠ n in atTop, ∀ j ∈ Ω n, Real.sqrt (2 * Real.log (m n)) + 1 ≤ |μ n j|) :
    Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) | ∃ j ∈ Ω n, |z j| ≤ 1})
      atTop (𝓝 0) := by
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  have h_lim_rhs : Tendsto (fun n ↦ 2 / (Real.sqrt (2 * Real.log (m n)) * Real.sqrt (2 * π)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((Real.tendsto_sqrt_atTop.comp
        ((Real.tendsto_log_atTop.comp hm_real).const_mul_atTop zero_lt_two)).atTop_mul_const
        (Real.sqrt_pos.mpr (by positivity)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim_rhs
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hm_ge3, hμ_sig] with n hm3 hsig
  have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
  have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
  have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
  let L : ℝ := Real.sqrt (2 * Real.log (m n))
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hqL_lt : gaussianQ L < 1 / (L * Real.sqrt (2 * π) * (m n : ℝ)) := by
    have h1 := gaussianQ_eq_millsRatio_mul_gaussianPDFReal L
    have h2 : millsRatio L < L⁻¹ := millsRatio_lt_inv hL_pos
    have hpdf : gaussianPDFReal 0 1 L = (Real.sqrt (2 * π))⁻¹ * (m n : ℝ)⁻¹ := by
      simp only [ProbabilityTheory.gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
      have hsq : L ^ 2 = 2 * Real.log (m n) := Real.sq_sqrt (by positivity)
      rw [hsq, show -(2 * Real.log (m n)) / 2 = -Real.log (m n) by ring, Real.exp_neg,
        Real.exp_log hm_pos]
    have hpdf_pos : 0 < gaussianPDFReal 0 1 L := by rw [hpdf]; positivity
    calc gaussianQ L = millsRatio L * gaussianPDFReal 0 1 L := h1
      _ < L⁻¹ * ((Real.sqrt (2 * π))⁻¹ * (m n : ℝ)⁻¹) := by
          rw [← hpdf]; exact mul_lt_mul_of_pos_right h2 hpdf_pos
      _ = 1 / (L * Real.sqrt (2 * π) * (m n : ℝ)) := by
          rw [one_div, mul_inv, mul_inv, mul_assoc]
  have h_union_le :
      ∀ (T : Finset (Fin (m n))) (E : Fin (m n) → Set (EuclideanSpace ℝ (Fin (m n)))),
        (multivariateGaussian (μ n) (R n)).real (⋃ j ∈ T, E j) ≤
          ∑ j ∈ T, (multivariateGaussian (μ n) (R n)).real (E j) := by
    intro T E
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has]
      exact (measureReal_union_le (μ := multivariateGaussian (μ n) (R n)) _ _).trans
        (add_le_add le_rfl ih)
  have hset_eq : {z : EuclideanSpace ℝ (Fin (m n)) | ∃ j ∈ Ω n, |z j| ≤ 1} =
      ⋃ j ∈ Ω n, {z : EuclideanSpace ℝ (Fin (m n)) | |z j| ≤ 1} := by
    ext z; simp
  have h_each : ∀ j ∈ Ω n, (multivariateGaussian (μ n) (R n)).real
      {z : EuclideanSpace ℝ (Fin (m n)) | |z j| ≤ 1} ≤ 2 * gaussianQ L := by
    intro j hj
    have hμj := hsig j hj
    have hsub : {z : EuclideanSpace ℝ (Fin (m n)) | |z j| ≤ 1} ⊆
        (fun z : EuclideanSpace ℝ (Fin (m n)) ↦ z j) ⁻¹'
          (Iic (μ n j - L) ∪ Ici (μ n j + L)) := by
      intro z hz
      simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_Iic, mem_Ici] at hz ⊢
      have hzb := abs_le.mp hz
      rcases le_or_gt 0 (μ n j) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hμj
        exact Or.inl (by linarith)
      · rw [abs_of_neg hneg] at hμj
        exact Or.inr (by linarith)
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := μ n) (hR n).posSemidef (i := j)
    have hv : (R n j j).toNNReal = 1 := by rw [hdiag n j]; simp
    have h_meas_u : MeasurableSet (Iic (μ n j - L) ∪ Ici (μ n j + L)) :=
      measurableSet_Iic.union measurableSet_Ici
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [measureReal_def, hmp.measure_preimage h_meas_u.nullMeasurableSet, ← measureReal_def, hv]
    refine (measureReal_union_le (μ := gaussianReal (μ n j) 1) _ _).trans ?_
    have hns : NullSingletonClass (gaussianReal (μ n j) 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    have h1 : (gaussianReal (μ n j) 1).real (Iic (μ n j - L)) = gaussianQ L := by
      rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (μ n j) one_ne_zero,
        NNReal.coe_one, Real.sqrt_one, div_one, show (μ n j - L) - μ n j = -L by ring,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg, gaussianQ_eq_one_sub_cdf]
    have h2 : (gaussianReal (μ n j) 1).real (Ici (μ n j + L)) = gaussianQ L := by
      rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
        measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal (μ n j) 1)), ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one (μ n j) one_ne_zero,
        NNReal.coe_one, Real.sqrt_one, div_one, show (μ n j + L) - μ n j = L by ring,
        gaussianQ_eq_one_sub_cdf]
    linarith
  rw [hset_eq]
  refine (h_union_le (Ω n) _).trans ?_
  calc ∑ j ∈ Ω n, (multivariateGaussian (μ n) (R n)).real {z | |z j| ≤ 1}
      ≤ ∑ _j ∈ Ω n, 2 * gaussianQ L := Finset.sum_le_sum h_each
    _ = ((Ω n).card : ℝ) * (2 * gaussianQ L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m n : ℝ) * (2 * (1 / (L * Real.sqrt (2 * π) * (m n : ℝ)))) := by
        refine mul_le_mul (by exact_mod_cast (Ω n).card_le_univ.trans_eq (Fintype.card_fin (m n)))
          (by linarith [hqL_lt]) (by rw [gaussianQ_eq_one_sub_cdf]; linarith
            [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero L]) (by positivity)
    _ = 2 / (L * Real.sqrt (2 * π)) := by field_simp [hm_pos.ne']

/-- Unified detectable-signal driver for CCT asymptotic power `β_CCT → 1`: if a single
coordinate `j₀ n` satisfies `ω_{n,j₀} ≥ c₀ / m_n` and `|μ_{n,j₀}| ≥ √(2 r log m_n)` while the
remaining sum `∑_{j ≠ j₀} ω_{n,j} T(Z_j)` exceeds `-m_n^p` with probability `→ 1` for some
`0 < p` and `p + 1 < r' < r`, then `P(C_α < CCT) → 1` for every `α ∈ (0, 1)`. -/
lemma tendsto_cct_power_one_of_single_signal_rpow {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    {μ : ∀ n, EuclideanSpace ℝ (Fin (m n))}
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    {ω : ∀ n, Fin (m n) → ℝ}
    {j₀ : ∀ n, Fin (m n)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hj₀_lo : ∀ᶠ n in atTop, c₀ / (m n : ℝ) ≤ ω n (j₀ n))
    {r p r' : ℝ} (hp_pos : 0 < p) (hp1_lt : p + 1 < r') (hr'_lt : r' < r)
    (hμ_j₀ : ∀ᶠ n in atTop, Real.sqrt (2 * r * Real.log (m n)) ≤ |μ n (j₀ n)|)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (h_rem_tail : Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          ∑ j ∈ Finset.univ.erase (j₀ n),
            ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)})
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          cauchyUpperQuantile α <
            cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))})
      atTop (𝓝 1) := by
  let C_α : ℝ := Real.cot (π * α)
  rw [cauchyUpperQuantile_eq_cot hα]
  change Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
    {z | C_α < cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))}) atTop (𝓝 1)
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  have hr'_pos : 0 < r' := by linarith
  have hr_pos : 0 < r := hr'_pos.trans hr'_lt
  have h_sig_prob : Tendsto (fun n ↦ (multivariateGaussian (μ n) (R n)).real
      {z : EuclideanSpace ℝ (Fin (m n)) |
        |z (j₀ n)| ≤ Real.sqrt (2 * r' * Real.log (m n))}) atTop (𝓝 0) := by
    have hgap_pos : 0 < Real.sqrt (2 * r) - Real.sqrt (2 * r') :=
      sub_pos.mpr (Real.sqrt_lt_sqrt (by positivity) (by linarith))
    have h_diff_top : Tendsto (fun n ↦
        (Real.sqrt (2 * r) - Real.sqrt (2 * r')) * Real.sqrt (Real.log (m n))) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hm_real)).const_mul_atTop hgap_pos
    have h_lim_q : Tendsto (fun n ↦ 2 * gaussianQ
        ((Real.sqrt (2 * r) - Real.sqrt (2 * r')) * Real.sqrt (Real.log (m n)))) atTop (𝓝 0) := by
      have h_q0 : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot := by
          have hpow := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_mul_const_of_neg
            (by norm_num : (-1 / 2 : ℝ) < 0)
          simpa [div_eq_mul_inv, mul_comm] using hpow
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (1 / 2 : ℝ)
      have h_2q := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_q0
        (Eventually.of_forall fun x ↦ by rw [gaussianQ_eq_one_sub_cdf]; linarith
          [TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero x])
        ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦
          (gaussianQ_lt_half_mul_exp_neg_sq_div_two hx).le)
      simpa using (h_2q.comp h_diff_top).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim_q
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hm_ge3, hμ_j₀] with n hm3 hμ0
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
    let d : ℝ := (Real.sqrt (2 * r) - Real.sqrt (2 * r')) * Real.sqrt (Real.log (m n))
    have hd_eq : Real.sqrt (2 * r * Real.log (m n)) - Real.sqrt (2 * r' * Real.log (m n)) = d := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * r),
        Real.sqrt_mul (by positivity : 0 ≤ 2 * r')]
      dsimp only [d]; ring
    have hsub : {z : EuclideanSpace ℝ (Fin (m n)) |
        |z (j₀ n)| ≤ Real.sqrt (2 * r' * Real.log (m n))} ⊆
        (fun z : EuclideanSpace ℝ (Fin (m n)) ↦ z (j₀ n)) ⁻¹'
          (Iic (μ n (j₀ n) - d) ∪ Ici (μ n (j₀ n) + d)) := by
      intro z hz
      simp only [mem_ofPred_eq, mem_preimage, mem_union, mem_Iic, mem_Ici] at hz ⊢
      have hzb := abs_le.mp hz
      rcases le_or_gt 0 (μ n (j₀ n)) with hnn | hneg
      · rw [abs_of_nonneg hnn] at hμ0
        exact Or.inl (by linarith)
      · rw [abs_of_neg hneg] at hμ0
        exact Or.inr (by linarith)
    have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
      (μ := μ n) (hR n).posSemidef (i := j₀ n)
    have hv : (R n (j₀ n) (j₀ n)).toNNReal = 1 := by rw [hdiag n (j₀ n)]; simp
    have hns : NullSingletonClass (gaussianReal (μ n (j₀ n)) 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
    rw [measureReal_def,
      hmp.measure_preimage (measurableSet_Iic.union measurableSet_Ici).nullMeasurableSet,
      ← measureReal_def, hv]
    refine (measureReal_union_le (μ := gaussianReal (μ n (j₀ n)) 1) _ _).trans ?_
    have h1 : (gaussianReal (μ n (j₀ n)) 1).real (Iic (μ n (j₀ n) - d)) = gaussianQ d := by
      rw [← cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ one_ne_zero,
        NNReal.coe_one, Real.sqrt_one, div_one, show (μ n (j₀ n) - d) - μ n (j₀ n) = -d by ring,
        TauCeti.Probability.cdf_gaussianReal_zero_one_neg, gaussianQ_eq_one_sub_cdf]
    have h2 : (gaussianReal (μ n (j₀ n)) 1).real (Ici (μ n (j₀ n) + d)) = gaussianQ d := by
      rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
        measureReal_congr (Iio_ae_eq_Iic (μ := gaussianReal (μ n (j₀ n)) 1)), ← cdf_eq_real,
        TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ one_ne_zero,
        NNReal.coe_one, Real.sqrt_one, div_one, show (μ n (j₀ n) + d) - μ n (j₀ n) = d by ring,
        gaussianQ_eq_one_sub_cdf]
    linarith
  have h_ev_thr : ∀ᶠ n in atTop,
      0 < (C_α + (m n : ℝ) ^ p) * (m n : ℝ) / c₀ ∧
      (m n : ℝ) ^ (-r') <
        stdCauchyTail ((C_α + (m n : ℝ) ^ p) * (m n : ℝ) / c₀) := by
    have h_m_rpow : Tendsto (fun n ↦ (m n : ℝ) ^ p) atTop atTop :=
      (tendsto_rpow_atTop hp_pos).comp hm_real
    have h_ratio_zero : Tendsto (fun n ↦ (m n : ℝ) ^ (p + 1 - r') *
        (2 * π * ((|C_α| + 1) / c₀))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (p + 1 - r')) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < r' - p - 1)).congr fun x ↦ by
          rw [show -(r' - p - 1) = p + 1 - r' by ring]
      exact ((h1.comp hm_real).mul_const _).trans (by simp)
    have h_y_top : Tendsto (fun n ↦ (C_α + (m n : ℝ) ^ p) * (m n : ℝ) / c₀) atTop atTop := by
      have h1 := ((tendsto_const_nhds (x := C_α)).add_atTop h_m_rpow).atTop_mul_atTop₀ hm_real
      exact (h1.atTop_div_const hc₀)
    filter_upwards [hm_ge3, h_m_rpow.eventually (eventually_gt_atTop (max (-C_α) 0)),
      h_y_top.eventually (eventually_ge_atTop (1 : ℝ)),
      h_ratio_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hm3 hm_p hy1 hrat
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
    let y : ℝ := (C_α + (m n : ℝ) ^ p) * (m n : ℝ) / c₀
    have hy_pos : 0 < y := by
      have hC_pos : 0 < C_α + (m n : ℝ) ^ p := by
        linarith [le_max_left (-C_α) 0, hm_p]
      exact div_pos (mul_pos hC_pos hm_pos) hc₀
    refine ⟨hy_pos, ?_⟩
    have hy_le : y ≤ ((|C_α| + 1) / c₀) * (m n : ℝ) ^ (p + 1) := by
      have h1 : 1 ≤ (m n : ℝ) ^ p := Real.one_le_rpow hm1.le hp_pos.le
      have hC_le : C_α + (m n : ℝ) ^ p ≤ (|C_α| + 1) * (m n : ℝ) ^ p := by
        linarith [le_abs_self C_α, le_mul_of_one_le_right (abs_nonneg C_α) h1]
      have hmul := mul_le_mul_of_nonneg_right hC_le hm_pos.le
      have hdiv := div_le_div_of_nonneg_right hmul hc₀.le
      calc y ≤ ((|C_α| + 1) * (m n : ℝ) ^ p * (m n : ℝ)) / c₀ := hdiv
        _ = ((|C_α| + 1) / c₀) * ((m n : ℝ) ^ p * (m n : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = ((|C_α| + 1) / c₀) * (m n : ℝ) ^ (p + 1) := by
            rw [← Real.rpow_add hm_pos]
    have hst_ge : 1 / (2 * π * y) ≤ stdCauchyTail y := by
      have h1 : 1 / (3 * π * y ^ 3) ≤ 1 / (2 * π * y) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have : y ≤ y ^ 3 := by nlinarith [mul_le_mul_of_nonneg_left hy1 hy_pos.le]
        nlinarith [pi_pos]
      have h2 := inv_pi_mul_sub_le_stdCauchyTail hy_pos
      linarith [show 1 / (π * y) - 1 / (2 * π * y) = 1 / (2 * π * y) by
        field_simp [pi_ne_zero, hy_pos.ne']; ring]
    have h_lt_inv : (m n : ℝ) ^ (-r') < 1 / (2 * π * y) := by
      have h_pow_eq : (m n : ℝ) ^ (-r') * (m n : ℝ) ^ (p + 1) = (m n : ℝ) ^ (p + 1 - r') := by
        rw [← Real.rpow_add hm_pos]; congr 1; ring
      have hmul_lt : 2 * π * y * (m n : ℝ) ^ (-r') < 1 := by
        calc 2 * π * y * (m n : ℝ) ^ (-r')
            ≤ 2 * π * (((|C_α| + 1) / c₀) * (m n : ℝ) ^ (p + 1)) * (m n : ℝ) ^ (-r') := by
              gcongr
          _ = (m n : ℝ) ^ (p + 1 - r') * (2 * π * ((|C_α| + 1) / c₀)) := by
              rw [← h_pow_eq]; ring
          _ < 1 / 2 := hrat
          _ < 1 := by norm_num
      rw [lt_div_iff₀' (by positivity)]
      linarith
    exact h_lt_inv.trans_le hst_ge
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev_all := hm_ge3.and (hj₀_lo.and (h_ev_thr.and
    ((h_sig_prob.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))).and
      (h_rem_tail.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))))))
  rw [eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hm3, hj_lo, ⟨hy_pos, hst_gt⟩, hsig_sm, hrem_sm⟩ := hN n hn
  have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
  have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
  have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
  let thr : ℝ := Real.sqrt (2 * r' * Real.log (m n))
  have hthr_pos : 0 < thr := Real.sqrt_pos.mpr (by positivity)
  let E_cct : Set (EuclideanSpace ℝ (Fin (m n))) :=
    {z | C_α < cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))}
  let E_sig : Set (EuclideanSpace ℝ (Fin (m n))) := {z | |z (j₀ n)| ≤ thr}
  let E_rem : Set (EuclideanSpace ℝ (Fin (m n))) :=
    {z | ∑ j ∈ Finset.univ.erase (j₀ n),
      ω n j * cauchyTransform (twoSidedNormalPValue (z j)) ≤ -((m n : ℝ) ^ p)}
  have h_compl_sub : E_cctᶜ ⊆ E_sig ∪ E_rem := by
    intro z hz
    by_cases hzs : |z (j₀ n)| ≤ thr
    · left; exact hzs
    · right
      push Not at hzs
      by_contra hzrem
      have hzrem' : -((m n : ℝ) ^ p) < ∑ j ∈ Finset.univ.erase (j₀ n),
          ω n j * cauchyTransform (twoSidedNormalPValue (z j)) := not_le.mp hzrem
      have hzj_pos : 0 < |z (j₀ n)| := hthr_pos.trans hzs
      have hp_lt : twoSidedNormalPValue (z (j₀ n)) <
          stdCauchyTail ((C_α + (m n : ℝ) ^ p) * (m n : ℝ) / c₀) := by
        rw [twoSidedNormalPValue_apply, ← gaussianQ_eq_one_sub_cdf]
        have hq_lt : gaussianQ |z (j₀ n)| < gaussianQ thr := by
          rw [gaussianQ_eq_one_sub_cdf, gaussianQ_eq_one_sub_cdf]
          linarith [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero) hzs]
        have hq_thr : 2 * gaussianQ thr < (m n : ℝ) ^ (-r') := by
          have h1 := gaussianQ_lt_half_mul_exp_neg_sq_div_two hthr_pos
          have hsq : thr ^ 2 = 2 * r' * Real.log (m n) := Real.sq_sqrt (by positivity)
          have hexp : Real.exp (-thr ^ 2 / 2) = (m n : ℝ) ^ (-r') := by
            rw [hsq, show -(2 * r' * Real.log (m n)) / 2 = Real.log (m n) * (-r') by ring,
              ← Real.rpow_def_of_pos hm_pos]
          linarith
        linarith
      have hT_gt : (C_α + (m n : ℝ) ^ p) * (m n : ℝ) / c₀ <
          cauchyTransform (twoSidedNormalPValue (z (j₀ n))) := by
        have hp_mem : twoSidedNormalPValue (z (j₀ n)) ∈ Ioo (0 : ℝ) 1 := by
          simpa only [twoSidedNormalPValue_apply, abs_abs] using
            twoSidedNormalPValue_mem_Ioo_of_pos hzj_pos
        rw [cauchyTransform_gt_iff_of_mem_Ioo hp_mem]
        exact hp_lt
      have hlead_gt : C_α + (m n : ℝ) ^ p <
          ω n (j₀ n) * cauchyTransform (twoSidedNormalPValue (z (j₀ n))) := by
        have h1 : C_α + (m n : ℝ) ^ p <
            (c₀ / (m n : ℝ)) * cauchyTransform (twoSidedNormalPValue (z (j₀ n))) := by
          have hmul := mul_lt_mul_of_pos_left hT_gt (by positivity : 0 < c₀ / (m n : ℝ))
          have heq : (c₀ / (m n : ℝ)) * ((C_α + (m n : ℝ) ^ p) * (m n : ℝ) / c₀) =
              C_α + (m n : ℝ) ^ p := by
            field_simp [hc₀.ne', hm_pos.ne']
          linarith
        have hT_pos : 0 < cauchyTransform (twoSidedNormalPValue (z (j₀ n))) := hy_pos.trans hT_gt
        exact h1.trans_le (mul_le_mul_of_nonneg_right hj_lo hT_pos.le)
      have hcct_eq : cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j)) =
          ω n (j₀ n) * cauchyTransform (twoSidedNormalPValue (z (j₀ n))) +
          ∑ j ∈ Finset.univ.erase (j₀ n),
            ω n j * cauchyTransform (twoSidedNormalPValue (z j)) := by
        rw [cctStatistic_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (j₀ n))]
      have hz_cct : C_α < cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j)) := by
        rw [hcct_eq]; linarith
      exact hz hz_cct
  have hmeas_cct : MeasurableSet E_cct := by
    have hm_p : Measurable twoSidedNormalPValue := by
      have h_cdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
        (TauCeti.Probability.contDiff_cdf_gaussianReal 0 one_ne_zero (n := 1)).continuous
      have hfun : twoSidedNormalPValue = fun x : ℝ ↦ 2 * (1 - cdf (gaussianReal 0 1) |x|) :=
        funext twoSidedNormalPValue_apply
      rw [hfun]
      exact measurable_const.mul (measurable_const.sub (h_cdf_cont.comp continuous_abs).measurable)
    have hm_cct : Measurable (fun z : EuclideanSpace ℝ (Fin (m n)) ↦
        cctStatistic (ω n) (fun j ↦ twoSidedNormalPValue (z j))) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul
        ((measurable_cauchyTransform.comp hm_p).comp (PiLp.continuous_apply 2 _ j).measurable)
    exact measurableSet_Ioi.preimage hm_cct
  have hP_compl : 1 - (multivariateGaussian (μ n) (R n)).real E_cct =
      (multivariateGaussian (μ n) (R n)).real (E_cctᶜ) := by
    rw [measureReal_compl hmeas_cct, probReal_univ]
  have hP_le : (multivariateGaussian (μ n) (R n)).real (E_cctᶜ) ≤
      (multivariateGaussian (μ n) (R n)).real E_sig +
        (multivariateGaussian (μ n) (R n)).real E_rem :=
    (measureReal_mono h_compl_sub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one), hP_compl]
  linarith

end Papers.arxiv_2107_06040

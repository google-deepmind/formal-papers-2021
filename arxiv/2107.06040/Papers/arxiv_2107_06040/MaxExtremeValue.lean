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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2107_06040.ConditionD3
public import Papers.arxiv_2107_06040.Defs
public import TauCeti.Probability.Distributions.Gaussian.Basic

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2107_06040.BermanComparison
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Extreme-Value Gumbel Limit for MAX under Condition (D3) (Corollary 1)

Formalization of Corollary 1 (`\label{cl1}`, `ArkivCCT.tex:199–211, 707–751`) of
`arXiv:2107.06040v4` (*The Cauchy Combination Test under Arbitrary Dependence Structures* by
Mingya Long, Zhengbang Li, Wei Zhang, and Qizhai Li), proved under standard Lean axioms:

1. Extreme-value centering and scaling sequences `maxSqLocation` ($\tilde{a}_m$), `maxSqScale`
   ($\tilde{b}_m$), `maxAbsLocation` ($a_m$), and `maxAbsScale` ($b_m$).
2. Berman (1964, 1971) off-diagonal normal comparison sum decay under Condition (D3)
   (`SatisfiesCondD3`).
3. Corollary 1 (`corollary1_max_gumbel_limit` and `corollary1_maxAbs_gumbel_limit`):
   convergence in distribution of $(\mathrm{MAX} - \tilde{a}_m - O(1/\log m)) / \tilde{b}_m$
   and $(\max_{1 \le i \le m} |Z_i| - a_m - O(1/\log m)) / b_m$ to the standard Gumbel CDF
   $\exp(-\exp(-t))$, together with `not_tendsto_prob_exp_exp_neg` (`ArkivCCT.tex:202, 209`)
   and `not_tendsto_maxAbs_gumbel_limit_paper_typo` (`ArkivCCT.tex:210, 787`).

## Main declarations

- `Papers.«arxiv-2107.06040».maxSqLocation`, `Papers.«arxiv-2107.06040».maxSqScale`,
  `Papers.«arxiv-2107.06040».maxAbsLocation`, `Papers.«arxiv-2107.06040».maxAbsScale`
- `Papers.«arxiv-2107.06040».corollary1_maxAbs_gumbel_limit`,
  `Papers.«arxiv-2107.06040».corollary1_max_gumbel_limit`,
  `Papers.«arxiv-2107.06040».not_tendsto_prob_exp_exp_neg`,
  `Papers.«arxiv-2107.06040».not_tendsto_maxAbs_gumbel_limit_paper_typo`

## Source correspondence

- `ArkivCCT.tex` (`arXiv:2107.06040v4`), Section 2.3 & Section 5,
  Corollary 1 (`\label{cl1}`, `ArkivCCT.tex:199–211, 707–751`): `maxSqLocation`, `maxSqScale`,
  `maxAbsLocation`, `maxAbsScale`, `corollary1_maxAbs_gumbel_limit`,
  `corollary1_max_gumbel_limit`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_06040

open Filter MeasureTheory ProbabilityTheory Real Set Asymptotics TauCeti.Probability
open scoped Topology Matrix NNReal

/-! ### 1. Extreme-Value Centering and Scaling Sequences -/

/-- Extreme-value location centering sequence `\tilde{a}_m` (`ArkivCCT.tex:203`) for
`MAX = max_{1 ≤ i ≤ m} Z_i^2`:
`\tilde{a}_m = 2 \log m - (\log(\log m) + \log(4\pi) - \log 4)
  + (\log(\log m) + \log(4\pi) - \log 4) / (2 \log m)`. -/
def maxSqLocation (m : ℕ) : ℝ :=
  2 * Real.log m - (Real.log (Real.log m) + Real.log (4 * π) - Real.log 4) +
    (Real.log (Real.log m) + Real.log (4 * π) - Real.log 4) / (2 * Real.log m)

/-- Definitional unfolding of `maxSqLocation`. -/
theorem maxSqLocation_def (m : ℕ) :
    maxSqLocation m =
      2 * Real.log m - (Real.log (Real.log m) + Real.log (4 * π) - Real.log 4) +
        (Real.log (Real.log m) + Real.log (4 * π) - Real.log 4) / (2 * Real.log m) := by
  rw [maxSqLocation]

/-- Pointwise evaluation of `maxSqLocation`. -/
@[simp, grind =]
theorem maxSqLocation_apply (m : ℕ) :
    maxSqLocation m =
      2 * Real.log m - (Real.log (Real.log m) + Real.log (4 * π) - Real.log 4) +
        (Real.log (Real.log m) + Real.log (4 * π) - Real.log 4) / (2 * Real.log m) := by
  rw [maxSqLocation]

/-- Extreme-value scale sequence `\tilde{b}_m = 2 - 1 / \log m` (`ArkivCCT.tex:203`) for
`MAX = max_{1 ≤ i ≤ m} Z_i^2`. -/
def maxSqScale (m : ℕ) : ℝ :=
  2 - 1 / Real.log m

/-- Definitional unfolding of `maxSqScale`. -/
theorem maxSqScale_def (m : ℕ) :
    maxSqScale m = 2 - 1 / Real.log m := by
  rw [maxSqScale]

/-- Pointwise evaluation of `maxSqScale`. -/
@[simp, grind =]
theorem maxSqScale_apply (m : ℕ) :
    maxSqScale m = 2 - 1 / Real.log m := by
  rw [maxSqScale]

/-- Extreme-value location centering sequence `a_m` (`ArkivCCT.tex:210`) for
`max_{1 ≤ i ≤ m} |Z_i|`:
`a_m = (2 \log m)^{1/2} - (\log(\log m) + \log(4\pi) - \log 4) / (8 \log m)^{1/2}`. -/
def maxAbsLocation (m : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log m) -
    (Real.log (Real.log m) + Real.log (4 * π) - Real.log 4) / Real.sqrt (8 * Real.log m)

/-- Definitional unfolding of `maxAbsLocation`. -/
theorem maxAbsLocation_def (m : ℕ) :
    maxAbsLocation m =
      Real.sqrt (2 * Real.log m) -
        (Real.log (Real.log m) + Real.log (4 * π) - Real.log 4) /
          Real.sqrt (8 * Real.log m) := by
  rw [maxAbsLocation]

/-- Pointwise evaluation of `maxAbsLocation`. -/
@[simp, grind =]
theorem maxAbsLocation_apply (m : ℕ) :
    maxAbsLocation m =
      Real.sqrt (2 * Real.log m) -
        (Real.log (Real.log m) + Real.log (4 * π) - Real.log 4) /
          Real.sqrt (8 * Real.log m) := by
  rw [maxAbsLocation]

/-- Extreme-value scale sequence `b_m = (2 \log m)^{-1/2}` (`ArkivCCT.tex:210`) for
`max_{1 ≤ i ≤ m} |Z_i|`. -/
def maxAbsScale (m : ℕ) : ℝ :=
  (Real.sqrt (2 * Real.log m))⁻¹

/-- Definitional unfolding of `maxAbsScale`. -/
theorem maxAbsScale_def (m : ℕ) :
    maxAbsScale m = (Real.sqrt (2 * Real.log m))⁻¹ := by
  rw [maxAbsScale]

/-- Pointwise evaluation of `maxAbsScale`. -/
@[simp, grind =]
theorem maxAbsScale_apply (m : ℕ) :
    maxAbsScale m = (Real.sqrt (2 * Real.log m))⁻¹ := by
  rw [maxAbsScale]

private lemma log_ll_four_pi_sub_log_four (x : ℝ) :
    Real.log x + Real.log (4 * π) - Real.log 4 = Real.log x + Real.log π := by
  rw [Real.log_mul (by norm_num) pi_ne_zero]
  ring

private lemma tendsto_log_log_div_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  exact h1.comp Real.tendsto_log_atTop

private lemma tendsto_log_div_rpow_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ ↦ Real.log x / x ^ a) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ (-a) * Real.log x) atTop (𝓝 0) := by
    have hev : ∀ᶠ x : ℝ in atTop, 0 ≤ x ^ (-a) * Real.log x ∧
        x ^ (-a) * Real.log x ≤ (2 / a) * x ^ (-a / 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx1
      have hx : 0 < x := zero_lt_one.trans_le hx1
      refine ⟨mul_nonneg (Real.rpow_nonneg hx.le _) (Real.log_nonneg hx1), ?_⟩
      have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (a / 2))
      rw [Real.log_rpow hx] at hlog
      have hle : Real.log x ≤ (2 / a) * x ^ (a / 2) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ ha]; linarith
      calc x ^ (-a) * Real.log x ≤ x ^ (-a) * ((2 / a) * x ^ (a / 2)) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hx.le _)
        _ = (2 / a) * (x ^ (-a) * x ^ (a / 2)) := by ring
        _ = (2 / a) * x ^ (-a / 2) := by
            rw [← Real.rpow_add hx]; congr 2; ring
    have hlim : Tendsto (fun x : ℝ ↦ (2 / a) * x ^ (-a / 2)) atTop (𝓝 0) := by
      simpa [neg_div] using
        (tendsto_rpow_neg_atTop (by positivity : 0 < a / 2)).const_mul (2 / a)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
  rw [Real.rpow_neg hx.le, inv_mul_eq_div]

/-! ### 2. Independent Standard Normal Box Limit -/

private lemma tendsto_one_sub_pow_of_tendsto_mul {m : ℕ → ℕ} {q : ℕ → ℝ} {c : ℝ}
    (hm_top : Tendsto m atTop atTop)
    (hq0 : ∀ᶠ n in atTop, 0 ≤ q n)
    (hq_half : ∀ᶠ n in atTop, q n ≤ 1 / 2)
    (hmq : Tendsto (fun n ↦ (m n : ℝ) * q n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (1 - q n) ^ (m n)) atTop (𝓝 (Real.exp (-c))) := by
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_pos : ∀ᶠ n in atTop, (0 : ℝ) < m n := hm_real.eventually (eventually_gt_atTop 0)
  have h_log_sand : ∀ᶠ n in atTop,
      -(m n : ℝ) * q n - 2 * ((m n : ℝ) * q n) ^ 2 / (m n : ℝ) ≤
        (m n : ℝ) * Real.log (1 - q n) ∧
      (m n : ℝ) * Real.log (1 - q n) ≤ -(m n : ℝ) * q n := by
    filter_upwards [hm_pos, hq0, hq_half] with n hmn hqn0 hqnh
    have h1q_pos : 0 < 1 - q n := by linarith
    have h_upper : Real.log (1 - q n) ≤ -q n := by
      linarith [Real.log_le_sub_one_of_pos h1q_pos]
    have h_lower : -q n - 2 * (q n) ^ 2 ≤ Real.log (1 - q n) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1q_pos)
      rw [Real.log_inv] at hinv
      have hsub : (1 - q n)⁻¹ - 1 ≤ q n + 2 * (q n) ^ 2 := by
        rw [inv_eq_one_div, sub_le_iff_le_add, div_le_iff₀ h1q_pos]
        nlinarith [sq_nonneg (q n)]
      linarith
    refine ⟨?_, ?_⟩
    · have hm_mul := mul_le_mul_of_nonneg_left h_lower hmn.le
      calc -(m n : ℝ) * q n - 2 * ((m n : ℝ) * q n) ^ 2 / (m n : ℝ)
          = (m n : ℝ) * (-q n - 2 * (q n) ^ 2) := by field_simp [hmn.ne']
        _ ≤ (m n : ℝ) * Real.log (1 - q n) := hm_mul
    · calc (m n : ℝ) * Real.log (1 - q n) ≤ (m n : ℝ) * (-q n) :=
            mul_le_mul_of_nonneg_left h_upper hmn.le
        _ = -(m n : ℝ) * q n := by ring
  have h_lim_upper : Tendsto (fun n ↦ -(m n : ℝ) * q n) atTop (𝓝 (-c)) := by
    simpa [neg_mul] using hmq.neg
  have h_lim_lower :
      Tendsto (fun n ↦ -(m n : ℝ) * q n - 2 * ((m n : ℝ) * q n) ^ 2 / (m n : ℝ))
        atTop (𝓝 (-c)) := by
    have h_err : Tendsto (fun n ↦ 2 * ((m n : ℝ) * q n) ^ 2 / (m n : ℝ)) atTop (𝓝 0) :=
      ((hmq.pow 2).const_mul 2).div_atTop hm_real
    simpa using h_lim_upper.sub h_err
  have h_log_lim : Tendsto (fun n ↦ (m n : ℝ) * Real.log (1 - q n)) atTop (𝓝 (-c)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lim_lower h_lim_upper
      (h_log_sand.mono fun _ h ↦ h.1) (h_log_sand.mono fun _ h ↦ h.2)
  have h_exp_lim : Tendsto (fun n ↦ Real.exp ((m n : ℝ) * Real.log (1 - q n)))
      atTop (𝓝 (Real.exp (-c))) :=
    (Real.continuous_exp.tendsto (-c)).comp h_log_lim
  refine h_exp_lim.congr' ?_
  filter_upwards [hq_half] with n hqnh
  have h1q_pos : 0 < 1 - q n := by linarith
  rw [mul_comm, Real.exp_mul, Real.exp_log h1q_pos, Real.rpow_natCast]

private lemma tendsto_iid_box_prob_of_sq_asymp {m : ℕ → ℕ} {u : ℕ → ℝ}
    (hm_top : Tendsto m atTop atTop)
    (hu_nn : ∀ᶠ n in atTop, 0 ≤ u n)
    {t : ℝ}
    (hu_sq : Tendsto (fun n ↦ u n ^ 2 - (2 * Real.log (m n) - Real.log (Real.log (m n)) -
        Real.log π + 2 * t)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (multivariateGaussian 0 (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)).real
        {y : EuclideanSpace ℝ (Fin (m n)) | ∀ s : Fin (m n), |y s| < u n})
      atTop (𝓝 (Real.exp (-Real.exp (-t)))) := by
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  have h_base : Tendsto (fun n ↦ 2 * Real.log (m n) - Real.log (Real.log (m n)) -
      Real.log π + 2 * t) atTop atTop := by
    have hlog_top : Tendsto (fun n ↦ Real.log (m n)) atTop atTop :=
      Real.tendsto_log_atTop.comp hm_real
    have h2_lim : Tendsto (fun n ↦ 2 - Real.log (Real.log (m n)) / Real.log (m n))
        atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub (tendsto_log_log_div_log_atTop.comp hm_real)
    have hfactor : Tendsto (fun n ↦ Real.log (m n) *
        (2 - Real.log (Real.log (m n)) / Real.log (m n))) atTop atTop :=
      hlog_top.atTop_mul_pos (by norm_num : (0 : ℝ) < 2) h2_lim
    have hsub := hfactor.atTop_add (tendsto_const_nhds (x := -Real.log π + 2 * t))
    refine hsub.congr' (hm_ge3.mono fun n hn ↦ ?_)
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hlog_ne : Real.log (m n) ≠ 0 := (Real.log_pos hm1).ne'
    field_simp [hlog_ne]; ring
  have husq_top : Tendsto (fun n ↦ u n ^ 2) atTop atTop := by
    have hsum := hu_sq.add_atTop h_base
    exact hsum.congr fun n ↦ by ring
  have husq_pos : ∀ᶠ n in atTop, 0 < u n ^ 2 := husq_top.eventually (eventually_gt_atTop 0)
  let v : ℕ → ℝ := fun n ↦ Real.sqrt (u n ^ 2)
  have hv_top : Tendsto v atTop atTop := Real.tendsto_sqrt_atTop.comp husq_top
  have hv_pos : ∀ᶠ n in atTop, 0 < v n := hv_top.eventually (eventually_gt_atTop 0)
  have hv_sq : ∀ᶠ n in atTop, v n ^ 2 = u n ^ 2 :=
    husq_pos.mono fun n hn ↦ Real.sq_sqrt hn.le
  have h_prod_eq : ∀ᶠ n in atTop,
      (multivariateGaussian 0 (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)).real
        {y : EuclideanSpace ℝ (Fin (m n)) | ∀ s : Fin (m n), |y s| < u n} =
      (1 - 2 * gaussianQ (v n)) ^ (m n) := by
    filter_upwards [hu_nn] with n hunn
    have habs_iff : ∀ x : ℝ, |x| < u n ↔ |x| < v n := by
      intro x
      have heq : v n = u n := Real.sqrt_sq hunn
      rw [heq]
    have hset_eq : {y : EuclideanSpace ℝ (Fin (m n)) | ∀ s : Fin (m n), |y s| < u n} =
        {y : EuclideanSpace ℝ (Fin (m n)) | ∀ s : Fin (m n), |y s| < v n} := by
      ext y; exact forall_congr' fun s ↦ habs_iff (y s)
    have hmeas_box : MeasurableSet
        {y : EuclideanSpace ℝ (Fin (m n)) | ∀ s : Fin (m n), |y s| < v n} := by
      have heq_inter : {y : EuclideanSpace ℝ (Fin (m n)) | ∀ s : Fin (m n), |y s| < v n} =
          ⋂ s : Fin (m n), {y : EuclideanSpace ℝ (Fin (m n)) | |y s| < v n} := by
        ext y; simp
      rw [heq_inter]
      exact MeasurableSet.iInter fun s ↦
        (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) s).continuous)
          continuous_const).measurableSet
    rw [hset_eq, TauCeti.Probability.multivariateGaussian_one_eq_map_pi, measureReal_def,
      Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin (m n) ↦ ℝ)).measurable hmeas_box]
    have hpre : (WithLp.toLp 2 : (Fin (m n) → ℝ) → EuclideanSpace ℝ (Fin (m n))) ⁻¹'
        {y | ∀ s, |y s| < v n} = Set.univ.pi fun _ ↦ Ioo (-v n) (v n) := by
      ext x; simp [abs_lt]
    rw [hpre, Measure.pi_pi]
    simp only [WithLp.ofLp_zero, Pi.zero_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def]
    congr 1
    have hv_nn : 0 ≤ v n := Real.sqrt_nonneg _
    rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith) Subset.rfl Ioo_subset_Icc_self,
      sub_zero, sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, div_one,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg, gaussianQ_eq_one_sub_cdf]
    ring
  have h_mq : Tendsto (fun n ↦ (m n : ℝ) * (2 * gaussianQ (v n))) atTop (𝓝 (Real.exp (-t))) := by
    have h_ratio : Tendsto (fun n ↦ Real.sqrt (2 * Real.log (m n)) / v n) atTop (𝓝 1) := by
      have h_sq_ratio :
          Tendsto (fun n ↦ 2 * Real.log (m n) / v n ^ 2) atTop (𝓝 1) := by
        have h_diff_div :
            Tendsto (fun n ↦ (v n ^ 2 - 2 * Real.log (m n)) / (2 * Real.log (m n)))
              atTop (𝓝 0) := by
          have h1 : Tendsto (fun n ↦ (v n ^ 2 - 2 * Real.log (m n)) / Real.log (m n))
              atTop (𝓝 0) := by
            have h_r : Tendsto (fun n ↦
                (v n ^ 2 - (2 * Real.log (m n) - Real.log (Real.log (m n)) -
                  Real.log π + 2 * t)) / Real.log (m n)) atTop (𝓝 0) :=
              (hu_sq.congr' (hv_sq.mono fun n hn ↦ by rw [hn])).div_atTop
                (Real.tendsto_log_atTop.comp hm_real)
            have h_ll : Tendsto (fun n ↦
                (-Real.log (Real.log (m n)) - Real.log π + 2 * t) / Real.log (m n))
                atTop (𝓝 0) := by
              have h_c : Tendsto (fun n ↦ (-Real.log π + 2 * t) / Real.log (m n)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hm_real)
              have h_a : Tendsto (fun n ↦ -(Real.log (Real.log (m n)) / Real.log (m n)))
                  atTop (𝓝 (-0)) :=
                (tendsto_log_log_div_log_atTop.comp hm_real).neg
              rw [neg_zero] at h_a
              have hsum0 := h_a.add h_c
              rw [add_zero] at hsum0
              refine hsum0.congr fun n ↦ by ring
            have hsum := h_r.add h_ll
            rw [add_zero] at hsum
            refine hsum.congr' (hm_ge3.mono fun n hn ↦ ?_)
            have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
            have hlog_ne : Real.log (m n) ≠ 0 := (Real.log_pos hm1).ne'
            field_simp [hlog_ne]; ring
          have h2 := h1.const_mul (1 / 2 : ℝ)
          rw [mul_zero] at h2
          refine h2.congr fun n ↦ ?_
          ring
        have h_inv : Tendsto (fun n ↦ 1 + (v n ^ 2 - 2 * Real.log (m n)) / (2 * Real.log (m n)))
            atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add h_diff_div
        rw [add_zero] at h_inv
        have h_eq : Tendsto (fun n ↦ v n ^ 2 / (2 * Real.log (m n))) atTop (𝓝 1) := by
          refine h_inv.congr' (hm_ge3.mono fun n hn ↦ ?_)
          have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
          have hlog_ne : Real.log (m n) ≠ 0 := (Real.log_pos hm1).ne'
          field_simp [hlog_ne]; ring
        simpa using h_eq.inv₀ one_ne_zero
      have hsqrt := (Real.continuous_sqrt.tendsto 1).comp h_sq_ratio
      rw [Real.sqrt_one] at hsqrt
      refine hsqrt.congr' (hm_ge3.mono fun n hn ↦ ?_)
      have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
      have hlog_nn : 0 ≤ 2 * Real.log (m n) := mul_nonneg zero_le_two (Real.log_nonneg hm1.le)
      have hv_nn : 0 ≤ v n := Real.sqrt_nonneg _
      rw [Function.comp_apply, Real.sqrt_div hlog_nn, Real.sqrt_sq hv_nn]
    have h_mills : Tendsto (fun n ↦ v n * millsRatio (v n)) atTop (𝓝 1) :=
      tendsto_mul_millsRatio_atTop.comp hv_top
    have h_exp_r : Tendsto (fun n ↦
        Real.exp (-(v n ^ 2 - (2 * Real.log (m n) - Real.log (Real.log (m n)) -
          Real.log π + 2 * t)) / 2)) atTop (𝓝 (Real.exp (-0 / 2))) := by
      have h_arg : Tendsto (fun n ↦
          -(v n ^ 2 - (2 * Real.log (m n) - Real.log (Real.log (m n)) -
            Real.log π + 2 * t)) / 2) atTop (𝓝 (-0 / 2)) :=
        ((hu_sq.congr' (hv_sq.mono fun n hn ↦ by rw [hn])).neg).div_const 2
      exact (Real.continuous_exp.tendsto _).comp h_arg
    rw [neg_zero, zero_div, Real.exp_zero] at h_exp_r
    have h_prod3 := (h_mills.mul h_ratio).mul (h_exp_r.const_mul (Real.exp (-t)))
    rw [one_mul, one_mul, mul_one] at h_prod3
    refine h_prod3.congr' ?_
    filter_upwards [hm_ge3, hv_pos] with n hn hvp
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
    have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
    have hsqrt_log_m : Real.sqrt (Real.log (m n)) = Real.exp (Real.log (Real.log (m n)) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlog_pos, mul_one_div]
    have hsqrt_pi : Real.sqrt π = Real.exp (Real.log π / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos pi_pos, mul_one_div]
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal, ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, mul_comm (2 : ℝ) π]
    have hexp_split : Real.exp (-v n ^ 2 / 2) =
        (Real.sqrt (Real.log (m n)) * Real.sqrt π / (m n : ℝ)) *
          (Real.exp (-t) * Real.exp (-(v n ^ 2 - (2 * Real.log (m n) -
            Real.log (Real.log (m n)) - Real.log π + 2 * t)) / 2)) := by
      have hm_inv : ((m n : ℝ))⁻¹ = Real.exp (-Real.log (m n)) := by
        rw [Real.exp_neg, Real.exp_log hm_pos]
      rw [div_eq_mul_inv _ (m n : ℝ), hm_inv, hsqrt_log_m, hsqrt_pi, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hsqrt2pi : Real.sqrt (π * 2) = Real.sqrt π * Real.sqrt 2 :=
      Real.sqrt_mul pi_pos.le 2
    have hsqrt2log : Real.sqrt (2 * Real.log (m n)) = Real.sqrt 2 * Real.sqrt (Real.log (m n)) :=
      Real.sqrt_mul zero_le_two (Real.log (m n))
    rw [hexp_split, hsqrt2pi, hsqrt2log]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hspi : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr pi_pos).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [hvp.ne', hm_pos.ne', hs2, hspi]
    rw [hsq2]
  have hq_lim : Tendsto (fun n ↦ 2 * gaussianQ (v n)) atTop (𝓝 0) := by
    have h2 := (tendsto_gaussianQ_atTop.comp hv_top).const_mul 2
    rw [mul_zero] at h2
    exact h2
  have h_pow := tendsto_one_sub_pow_of_tendsto_mul hm_top
    (Eventually.of_forall fun n ↦ mul_nonneg zero_le_two (gaussianQ_nonneg (v n)))
    (hq_lim.eventually (Iic_mem_nhds (by norm_num))) h_mq
  exact h_pow.congr' (h_prod_eq.mono fun _ h ↦ h.symm)

/-! ### 3. Berman Off-Diagonal Sum Decay under Condition (D3) -/

private lemma lagSupCorr_anti {m : ℕ} (R : Matrix (Fin m) (Fin m) ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    lagSupCorr R k₂ ≤ lagSupCorr R k₁ := by
  rw [lagSupCorr_def]
  set S₂ := {x : ℝ | ∃ i j : Fin m, k₂ ≤ ((i : ℤ) - (j : ℤ)).natAbs ∧ x = |R i j|}
  rcases S₂.eq_empty_or_nonempty with hS₂ | hne
  · simp only [hS₂, Real.sSup_empty]
    exact lagSupCorr_nonneg R k₁
  · refine csSup_le hne ?_
    rintro x ⟨i, j, hk₂, rfl⟩
    exact abs_entry_le_lagSupCorr R (hk.trans hk₂)

private lemma berman_error_sum_tendsto_zero {m : ℕ → ℕ}
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hdiag : ∀ n i, R n i i = 1)
    (hD3 : SatisfiesCondD3 m R)
    (hm_top : Tendsto m atTop atTop)
    {u : ℕ → ℝ} {t : ℝ}
    (hu_sq : Tendsto (fun n ↦ u n ^ 2 - (2 * Real.log (m n) - Real.log (Real.log (m n)) -
        Real.log π + 2 * t)) atTop (𝓝 0)) :
    Tendsto (fun n ↦
        2 * ∑ q : Fin (m n), ∑ s ∈ Finset.Ioi q, |R n q s| *
          ((2 * π * Real.sqrt (1 - (R n q s) ^ 2))⁻¹ *
            (Real.exp (-u n ^ 2 / (1 + |R n q s|)) + Real.exp (-u n ^ 2 / (1 - |R n q s|)))))
      atTop (𝓝 0) := by
  rw [satisfiesCondD3_def] at hD3
  obtain ⟨⟨ρ₁, hρ₁_lt1, hρ₁_bound⟩, d, hd_pos, h_d3_lim⟩ := hD3
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  let ρ₁' : ℝ := max ρ₁ 0
  have hρ₁'_nn : 0 ≤ ρ₁' := le_max_right ρ₁ 0
  have hρ₁'_lt1 : ρ₁' < 1 := max_lt hρ₁_lt1 zero_lt_one
  have hρ₁'_bound : ∀ n (i j : Fin (m n)), i ≠ j → |R n i j| ≤ ρ₁' :=
    fun n i j hij ↦ (hρ₁_bound n i j hij).trans (le_max_left ρ₁ 0)
  have h_all_le_one : ∀ n (i j : Fin (m n)), |R n i j| ≤ 1 := by
    intro n i j
    by_cases hij : i = j
    · subst hij; rw [hdiag n i, abs_one]
    · exact (hρ₁'_bound n i j hij).trans hρ₁'_lt1.le
  have h_bdd_range : ∀ k : ℕ, BddAbove (Set.range fun n ↦ lagSupCorr (R n) k) := by
    intro k
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact lagSupCorr_le _ zero_le_one fun i j _ ↦ h_all_le_one n i j
  let C₁ : ℝ := (2 * π * Real.sqrt (1 - ρ₁' ^ 2))⁻¹
  have h1ρ₁_pos : 0 < 1 - ρ₁' ^ 2 := by nlinarith [hρ₁'_nn, hρ₁'_lt1]
  have hC₁_pos : 0 < C₁ := by positivity
  have hu_ge : ∀ᶠ n in atTop,
      2 * Real.log (m n) - Real.log (Real.log (m n)) - (|Real.log π| + 2 * |t| + 1) ≤ u n ^ 2 := by
    filter_upwards [hu_sq.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with n hn
    rw [Real.dist_eq, sub_zero, abs_lt] at hn
    have hpi : Real.log π ≤ |Real.log π| := le_abs_self _
    have ht_le : -|t| ≤ t := neg_abs_le _
    linarith [hn.1]
  let C₂ : ℝ := 4 * C₁ * Real.exp (|Real.log π| + 2 * |t| + 1)
  have hC₂_pos : 0 < C₂ := by positivity
  have h_pair_bound : ∀ᶠ n in atTop, ∀ (q s : Fin (m n)), q < s →
      2 * (|R n q s| * ((2 * π * Real.sqrt (1 - (R n q s) ^ 2))⁻¹ *
        (Real.exp (-u n ^ 2 / (1 + |R n q s|)) + Real.exp (-u n ^ 2 / (1 - |R n q s|))))) ≤
      C₂ * Real.log (m n) * |R n q s| * (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n)
        ((q : ℤ) - (s : ℤ)).natAbs)) := by
    filter_upwards [hm_ge3, hu_ge] with n hn hu_n q s hqs
    have hq_ne_s : q ≠ s := hqs.ne
    have hρ_nn : 0 ≤ |R n q s| := abs_nonneg _
    have hρ_le_ρ₁ : |R n q s| ≤ ρ₁' := hρ₁'_bound n q s hq_ne_s
    have hρ_lt1 : |R n q s| < 1 := hρ_le_ρ₁.trans_lt hρ₁'_lt1
    have h_sqrt_ge : Real.sqrt (1 - ρ₁' ^ 2) ≤ Real.sqrt (1 - (R n q s) ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [← sq_abs (R n q s)]
      nlinarith
    have h_inv_le : (2 * π * Real.sqrt (1 - (R n q s) ^ 2))⁻¹ ≤ C₁ := by
      dsimp only [C₁]
      refine inv_anti₀ (by positivity) ?_
      exact mul_le_mul_of_nonneg_left h_sqrt_ge (by positivity)
    have h_usq_nn : 0 ≤ u n ^ 2 := sq_nonneg (u n)
    have h_exp2_le : Real.exp (-u n ^ 2 / (1 - |R n q s|)) ≤
        Real.exp (-u n ^ 2 / (1 + |R n q s|)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      have h1m : 0 < 1 - |R n q s| := sub_pos.mpr hρ_lt1
      have h1p : 0 < 1 + |R n q s| := by linarith
      exact div_le_div_of_nonneg_left h_usq_nn h1m (by linarith)
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hm_pos : (0 : ℝ) < m n := zero_lt_one.trans hm1
    have hlogm_pos : 0 < Real.log (m n) := Real.log_pos hm1
    have hlogm_gt1 : 1 < Real.log (m n) := by
      have hm3 : (3 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by omega : 3 ≤ m n)
      have he3 : Real.exp 1 < (m n : ℝ) := Real.exp_one_lt_d9.trans_le (by linarith)
      simpa using Real.log_lt_log (Real.exp_pos 1) he3
    have hll_pos : 0 < Real.log (Real.log (m n)) := Real.log_pos hlogm_gt1
    have h_exp1_le : Real.exp (-u n ^ 2 / (1 + |R n q s|)) ≤
        Real.exp (|Real.log π| + 2 * |t| + 1) * Real.log (m n) *
          (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) := by
      have h1p_pos : 0 < 1 + |R n q s| := by linarith
      have hlag_le : |R n q s| ≤ lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs :=
        abs_entry_le_lagSupCorr (R n) le_rfl
      have h1lag_pos : 0 < 1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs := by
        linarith [lagSupCorr_nonneg (R n) ((q : ℤ) - (s : ℤ)).natAbs]
      have h_arg_le : -u n ^ 2 / (1 + |R n q s|) ≤
          (|Real.log π| + 2 * |t| + 1) + Real.log (Real.log (m n)) +
            (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) * Real.log (m n) := by
        have h1 : -u n ^ 2 / (1 + |R n q s|) ≤
            (-2 * Real.log (m n) + Real.log (Real.log (m n)) +
              (|Real.log π| + 2 * |t| + 1)) / (1 + |R n q s|) := by
          refine div_le_div_of_nonneg_right ?_ h1p_pos.le
          linarith
        have h_c_le : (|Real.log π| + 2 * |t| + 1) / (1 + |R n q s|) ≤
            |Real.log π| + 2 * |t| + 1 :=
          div_le_self (by positivity) (by linarith)
        have h_ll_le : Real.log (Real.log (m n)) / (1 + |R n q s|) ≤
            Real.log (Real.log (m n)) :=
          div_le_self hll_pos.le (by linarith)
        have h_log_le : (-2 * Real.log (m n)) / (1 + |R n q s|) ≤
            (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) * Real.log (m n) := by
          rw [neg_mul, neg_div, neg_div, neg_mul, neg_le_neg_iff, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_left (by positivity) h1p_pos (by linarith)
        calc -u n ^ 2 / (1 + |R n q s|)
            ≤ (-2 * Real.log (m n)) / (1 + |R n q s|) +
                Real.log (Real.log (m n)) / (1 + |R n q s|) +
                (|Real.log π| + 2 * |t| + 1) / (1 + |R n q s|) := by
              convert h1 using 1; ring
          _ ≤ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) * Real.log (m n) +
                Real.log (Real.log (m n)) + (|Real.log π| + 2 * |t| + 1) := by
              linarith
          _ = (|Real.log π| + 2 * |t| + 1) + Real.log (Real.log (m n)) +
                (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) * Real.log (m n) := by
              ring
      calc Real.exp (-u n ^ 2 / (1 + |R n q s|))
          ≤ Real.exp ((|Real.log π| + 2 * |t| + 1) + Real.log (Real.log (m n)) +
              (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) * Real.log (m n)) :=
            Real.exp_le_exp.mpr h_arg_le
        _ = Real.exp (|Real.log π| + 2 * |t| + 1) * Real.exp (Real.log (Real.log (m n))) *
              Real.exp (Real.log (m n) *
                (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs))) := by
            rw [Real.exp_add, Real.exp_add]; ring_nf
        _ = Real.exp (|Real.log π| + 2 * |t| + 1) * Real.log (m n) *
              (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) := by
            rw [Real.exp_log hlogm_pos, Real.rpow_def_of_pos hm_pos]
    calc 2 * (|R n q s| * ((2 * π * Real.sqrt (1 - (R n q s) ^ 2))⁻¹ *
          (Real.exp (-u n ^ 2 / (1 + |R n q s|)) + Real.exp (-u n ^ 2 / (1 - |R n q s|)))))
        ≤ 2 * (|R n q s| * (C₁ * (2 * Real.exp (-u n ^ 2 / (1 + |R n q s|))))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left ?_ hρ_nn) zero_le_two
          exact mul_le_mul h_inv_le (by linarith) (by positivity) hC₁_pos.le
      _ ≤ 2 * (|R n q s| * (C₁ * (2 * (Real.exp (|Real.log π| + 2 * |t| + 1) * Real.log (m n) *
            (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_exp1_le zero_le_two)
              hC₁_pos.le) hρ_nn) zero_le_two
      _ = C₂ * Real.log (m n) * |R n q s| *
            (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) := by
          dsimp only [C₂]; ring
  let β : ℝ := (1 - ρ₁') / (4 * (1 + ρ₁'))
  have hβ_pos : 0 < β := by
    have : 0 < 1 - ρ₁' := sub_pos.mpr hρ₁'_lt1
    positivity
  let K : ℕ → ℕ := fun n ↦ ⌊(m n : ℝ) ^ β⌋₊
  have hK_top : Tendsto K atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hβ_pos).comp hm_real)
  let η : ℕ → ℝ := fun n ↦ sSup (Set.range fun r ↦ lagSupCorr (R r) (K n + 1))
  have hη_nn : ∀ n, 0 ≤ η n := fun n ↦
    Real.sSup_nonneg (by rintro _ ⟨r, rfl⟩; exact lagSupCorr_nonneg _ _)
  have hη_log_lim : Tendsto (fun n ↦ η n * Real.log (m n)) atTop (𝓝 0) := by
    have hK_ge2 : ∀ᶠ n in atTop, 2 ≤ K n := hK_top.eventually (eventually_ge_atTop 2)
    have h_comp : Tendsto
        (fun n ↦ β ^ (-(2 + d)) * (η n * (Real.log ((K n : ℝ) + 1)) ^ (2 + d)))
        atTop (𝓝 0) := by
      have h1 := (h_d3_lim.comp ((tendsto_add_atTop_nat 1).comp hK_top)).const_mul (β ^ (-(2 + d)))
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      have hcast : (((K n + 1 : ℕ) : ℝ)) = (K n : ℝ) + 1 := Nat.cast_succ (K n)
      rw [hcast]
    have h_dom : ∀ᶠ n in atTop, 0 ≤ η n * Real.log (m n) ∧
        η n * Real.log (m n) ≤
          β ^ (-(2 + d)) * (η n * (Real.log ((K n : ℝ) + 1)) ^ (2 + d)) := by
      filter_upwards [hm_ge3, hK_ge2] with n hmn hKn
      have hm_pos : (0 : ℝ) < m n := by positivity
      have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
      have hlogm_pos : 0 < Real.log (m n) := Real.log_pos hm1
      have hK1_ge : (m n : ℝ) ^ β ≤ (K n : ℝ) + 1 :=
        (Nat.lt_floor_add_one ((m n : ℝ) ^ β)).le
      have hlogK_ge : β * Real.log (m n) ≤ Real.log ((K n : ℝ) + 1) := by
        rw [← Real.log_rpow hm_pos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hm_pos β) hK1_ge
      have hlogK_pos : 0 < Real.log ((K n : ℝ) + 1) :=
        lt_of_lt_of_le (mul_pos hβ_pos hlogm_pos) hlogK_ge
      have hlogm_le : Real.log (m n) ≤ β⁻¹ * Real.log ((K n : ℝ) + 1) := by
        rw [inv_mul_eq_div, le_div_iff₀' hβ_pos]; exact hlogK_ge
      have h_beta_le : β⁻¹ ≤ β ^ (-(2 + d)) := by
        have hβ_lt1 : β < 1 := by
          dsimp only [β]
          rw [div_lt_one (by linarith)]
          linarith
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hβ_pos hβ_lt1.le (by linarith)
      refine ⟨mul_nonneg (hη_nn n) hlogm_pos.le, ?_⟩
      calc η n * Real.log (m n)
          ≤ η n * (β⁻¹ * Real.log ((K n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hlogm_le (hη_nn n)
        _ ≤ η n * (β ^ (-(2 + d)) * (Real.log ((K n : ℝ) + 1)) ^ (2 + d)) := by
            refine mul_le_mul_of_nonneg_left ?_ (hη_nn n)
            refine mul_le_mul h_beta_le ?_ hlogK_pos.le (Real.rpow_nonneg hβ_pos.le _)
            have h2d : 1 ≤ (Real.log ((K n : ℝ) + 1)) ^ (1 + d) := by
              have hK1_ge3 : (3 : ℝ) ≤ (K n : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ K n + 1)
              have he3 : Real.exp 1 ≤ (K n : ℝ) + 1 := Real.exp_one_lt_d9.le.trans (by linarith)
              have hlog1 : 1 ≤ Real.log ((K n : ℝ) + 1) := by
                simpa using Real.log_le_log (Real.exp_pos 1) he3
              exact Real.one_le_rpow hlog1 (by positivity)
            calc Real.log ((K n : ℝ) + 1)
                = (Real.log ((K n : ℝ) + 1)) ^ (1 : ℝ) * 1 := by simp
              _ ≤ (Real.log ((K n : ℝ) + 1)) ^ (1 : ℝ) *
                    (Real.log ((K n : ℝ) + 1)) ^ (1 + d) :=
                  mul_le_mul_of_nonneg_left h2d (by positivity)
              _ = (Real.log ((K n : ℝ) + 1)) ^ (2 + d) := by
                  rw [← Real.rpow_add hlogK_pos]; congr 1; ring
        _ = β ^ (-(2 + d)) * (η n * (Real.log ((K n : ℝ) + 1)) ^ (2 + d)) := by ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_comp
      (h_dom.mono fun _ h ↦ h.1) (h_dom.mono fun _ h ↦ h.2)
  let shortTerm : ℕ → ℝ := fun n ↦
    C₂ * ρ₁' * Real.log (m n) * (m n : ℝ) ^ (-(3 * (1 - ρ₁')) / (4 * (1 + ρ₁')))
  let longTerm : ℕ → ℝ := fun n ↦
    C₂ * Real.exp 1 * (η n * Real.log (m n))
  have h_short_lim : Tendsto shortTerm atTop (𝓝 0) := by
    have h_exp_pos : 0 < 3 * (1 - ρ₁') / (4 * (1 + ρ₁')) := by
      have : 0 < 1 - ρ₁' := sub_pos.mpr hρ₁'_lt1
      positivity
    have h1 := (tendsto_log_div_rpow_atTop h_exp_pos).comp hm_real
    have h2 := h1.const_mul (C₂ * ρ₁')
    rw [mul_zero] at h2
    refine h2.congr' (hm_ge3.mono fun n hn ↦ ?_)
    have hm_pos : (0 : ℝ) < m n := by positivity
    dsimp only [shortTerm, Function.comp_apply]
    rw [neg_div, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    ring
  have h_long_lim : Tendsto longTerm atTop (𝓝 0) := by
    simpa [longTerm] using hη_log_lim.const_mul (C₂ * Real.exp 1)
  have h_rhs_lim : Tendsto (fun n ↦ shortTerm n + longTerm n) atTop (𝓝 0) := by
    have h1 := h_short_lim.add h_long_lim
    rw [add_zero] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_lim
    (Eventually.of_forall fun n ↦ ?_) ?_
  · refine mul_nonneg zero_le_two (Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun s hs ↦ ?_)
    have hqs : q ≠ s := (Finset.mem_Ioi.mp hs).ne
    have hρ1 : |R n q s| < 1 := (hρ₁'_bound n q s hqs).trans_lt hρ₁'_lt1
    have h1ρ : 0 ≤ 1 - (R n q s) ^ 2 := by rw [← sq_abs (R n q s)]; nlinarith [abs_nonneg (R n q s)]
    positivity
  · filter_upwards [hm_ge3, h_pair_bound,
      hη_log_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
      n hn hpb hη_small
    have hm_pos : (0 : ℝ) < m n := by positivity
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hlogm_pos : 0 < Real.log (m n) := Real.log_pos hm1
    have h_split :
        2 * ∑ q : Fin (m n), ∑ s ∈ Finset.Ioi q, |R n q s| *
          ((2 * π * Real.sqrt (1 - (R n q s) ^ 2))⁻¹ *
            (Real.exp (-u n ^ 2 / (1 + |R n q s|)) + Real.exp (-u n ^ 2 / (1 - |R n q s|)))) ≤
        (∑ q : Fin (m n), ∑ s ∈ (Finset.Ioi q).filter
          (fun s : Fin (m n) ↦ ((q : ℤ) - (s : ℤ)).natAbs ≤ K n),
          C₂ * Real.log (m n) * |R n q s| *
            (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs))) +
        (∑ q : Fin (m n), ∑ s ∈ (Finset.Ioi q).filter
          (fun s : Fin (m n) ↦ ¬((q : ℤ) - (s : ℤ)).natAbs ≤ K n),
          C₂ * Real.log (m n) * |R n q s| *
            (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Ioi q)
        (fun s : Fin (m n) ↦ ((q : ℤ) - (s : ℤ)).natAbs ≤ K n)]
      refine add_le_add (Finset.sum_le_sum fun s hs ↦ ?_) (Finset.sum_le_sum fun s hs ↦ ?_)
      · exact hpb q s (Finset.mem_Ioi.mp (Finset.mem_filter.mp hs).1)
      · exact hpb q s (Finset.mem_Ioi.mp (Finset.mem_filter.mp hs).1)
    have h_short_bound :
        (∑ q : Fin (m n), ∑ s ∈ (Finset.Ioi q).filter
          (fun s : Fin (m n) ↦ ((q : ℤ) - (s : ℤ)).natAbs ≤ K n),
          C₂ * Real.log (m n) * |R n q s| *
            (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs))) ≤
        shortTerm n := by
      let termS : ℝ := C₂ * Real.log (m n) * ρ₁' * (m n : ℝ) ^ (-2 / (1 + ρ₁'))
      have htermS_nn : 0 ≤ termS := by positivity
      have h_each : ∀ q : Fin (m n), ∀ s ∈ (Finset.Ioi q).filter
          (fun s : Fin (m n) ↦ ((q : ℤ) - (s : ℤ)).natAbs ≤ K n),
          C₂ * Real.log (m n) * |R n q s| *
            (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) ≤ termS := by
        intro q s hs
        have hqs : q < s := Finset.mem_Ioi.mp (Finset.mem_filter.mp hs).1
        have hlag_ρ₁ : lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs ≤ ρ₁' := by
          refine lagSupCorr_le _ hρ₁'_nn fun i j hkd ↦ hρ₁'_bound n i j ?_
          intro hij; subst hij; simp at hkd
          have : 1 ≤ ((q : ℤ) - (s : ℤ)).natAbs := by
            have : (q : ℤ) - (s : ℤ) ≠ 0 := by
              intro h0; apply hqs.ne; ext; omega
            exact Int.natAbs_pos.mpr this
          omega
        have hexp_le : (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) ≤
            (m n : ℝ) ^ (-2 / (1 + ρ₁')) := by
          refine Real.rpow_le_rpow_of_exponent_le hm1.le ?_
          rw [neg_div, neg_div, neg_le_neg_iff]
          have h1l : 0 < 1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs := by
            linarith [lagSupCorr_nonneg (R n) ((q : ℤ) - (s : ℤ)).natAbs]
          exact div_le_div_of_nonneg_left zero_le_two h1l (by linarith)
        dsimp only [termS]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hρ₁'_bound n q s hqs.ne) (by positivity))
          hexp_le (Real.rpow_nonneg hm_pos.le _) (by positivity)
      have h_card_inner : ∀ q : Fin (m n),
          (((Finset.Ioi q).filter
            (fun s : Fin (m n) ↦ ((q : ℤ) - (s : ℤ)).natAbs ≤ K n)).card : ℝ) ≤
            (m n : ℝ) ^ β := by
        intro q
        have hsub : ((Finset.Ioi q).filter
            (fun s : Fin (m n) ↦ ((q : ℤ) - (s : ℤ)).natAbs ≤ K n)).image
            (fun s : Fin (m n) ↦ (s : ℕ)) ⊆ Finset.Icc ((q : ℕ) + 1) ((q : ℕ) + K n) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
          rw [Finset.mem_filter, Finset.mem_Ioi] at hs
          rw [Finset.mem_Icc]
          have hqs_nat : (q : ℕ) < (s : ℕ) := hs.1
          have hdiff : ((q : ℤ) - (s : ℤ)).natAbs = (s : ℕ) - (q : ℕ) := by omega
          omega
        have hcard1 : ((Finset.Ioi q).filter
            (fun s : Fin (m n) ↦ ((q : ℤ) - (s : ℤ)).natAbs ≤ K n)).card ≤ K n := by
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
        exact (Nat.cast_le.mpr hcard1).trans
          (Nat.floor_le (Real.rpow_nonneg hm_pos.le β))
      calc (∑ q : Fin (m n), ∑ s ∈ (Finset.Ioi q).filter
              (fun s : Fin (m n) ↦ ((q : ℤ) - (s : ℤ)).natAbs ≤ K n),
              C₂ * Real.log (m n) * |R n q s| *
                (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)))
          ≤ ∑ q : Fin (m n), ∑ _ ∈ (Finset.Ioi q).filter
              (fun s : Fin (m n) ↦ ((q : ℤ) - (s : ℤ)).natAbs ≤ K n), termS :=
            Finset.sum_le_sum fun q _ ↦ Finset.sum_le_sum fun s hs ↦ h_each q s hs
        _ ≤ ∑ _ : Fin (m n), (m n : ℝ) ^ β * termS := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (h_card_inner q) htermS_nn
        _ = (m n : ℝ) * ((m n : ℝ) ^ β * termS) := by simp
        _ = shortTerm n := by
            dsimp only [shortTerm, termS]
            have h1 : (m n : ℝ) * ((m n : ℝ) ^ β * (m n : ℝ) ^ (-2 / (1 + ρ₁'))) =
                (m n : ℝ) ^ (-(3 * (1 - ρ₁')) / (4 * (1 + ρ₁'))) := by
              calc (m n : ℝ) * ((m n : ℝ) ^ β * (m n : ℝ) ^ (-2 / (1 + ρ₁')))
                  = (m n : ℝ) ^ (1 : ℝ) * ((m n : ℝ) ^ β * (m n : ℝ) ^ (-2 / (1 + ρ₁'))) := by
                    rw [Real.rpow_one]
                _ = (m n : ℝ) ^ (1 + (β + -2 / (1 + ρ₁'))) := by
                    rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
                _ = (m n : ℝ) ^ (-(3 * (1 - ρ₁')) / (4 * (1 + ρ₁'))) := by
                    congr 1; dsimp only [β]
                    have h1ρ : (1 + ρ₁') ≠ 0 := by linarith
                    field_simp [h1ρ]; ring
            calc (m n : ℝ) * ((m n : ℝ) ^ β *
                    (C₂ * Real.log (m n) * ρ₁' * (m n : ℝ) ^ (-2 / (1 + ρ₁'))))
                = C₂ * ρ₁' * Real.log (m n) *
                    ((m n : ℝ) * ((m n : ℝ) ^ β * (m n : ℝ) ^ (-2 / (1 + ρ₁')))) := by ring
              _ = C₂ * ρ₁' * Real.log (m n) *
                    (m n : ℝ) ^ (-(3 * (1 - ρ₁')) / (4 * (1 + ρ₁'))) := by rw [h1]
    have h_long_bound :
        (∑ q : Fin (m n), ∑ s ∈ (Finset.Ioi q).filter
          (fun s : Fin (m n) ↦ ¬((q : ℤ) - (s : ℤ)).natAbs ≤ K n),
          C₂ * Real.log (m n) * |R n q s| *
            (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs))) ≤
        longTerm n := by
      let termL : ℝ := C₂ * Real.log (m n) * η n * (Real.exp 1 * (m n : ℝ) ^ (-2 : ℝ))
      have htermL_nn : 0 ≤ termL := by
        dsimp only [termL]
        exact mul_nonneg (mul_nonneg (mul_nonneg hC₂_pos.le hlogm_pos.le) (hη_nn n))
          (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg hm_pos.le _))
      have h_each_L : ∀ q : Fin (m n), ∀ s ∈ (Finset.Ioi q).filter
          (fun s : Fin (m n) ↦ ¬((q : ℤ) - (s : ℤ)).natAbs ≤ K n),
          C₂ * Real.log (m n) * |R n q s| *
            (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) ≤ termL := by
        intro q s hs
        have hgtK : K n + 1 ≤ ((q : ℤ) - (s : ℤ)).natAbs := by
          have := (Finset.mem_filter.mp hs).2; omega
        have hlag_le_η : lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs ≤ η n :=
          (lagSupCorr_anti (R n) hgtK).trans
            (le_csSup (h_bdd_range (K n + 1)) ⟨n, rfl⟩)
        have hρ_le_η : |R n q s| ≤ η n :=
          (abs_entry_le_lagSupCorr (R n) le_rfl).trans hlag_le_η
        have hexp_L : (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) ≤
            Real.exp 1 * (m n : ℝ) ^ (-2 : ℝ) := by
          have h1 : (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)) ≤
              (m n : ℝ) ^ (-2 / (1 + η n)) := by
            refine Real.rpow_le_rpow_of_exponent_le hm1.le ?_
            rw [neg_div, neg_div, neg_le_neg_iff]
            have h1l : 0 < 1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs := by
              linarith [lagSupCorr_nonneg (R n) ((q : ℤ) - (s : ℤ)).natAbs]
            exact div_le_div_of_nonneg_left zero_le_two h1l (by linarith)
          have h2 : (m n : ℝ) ^ (-2 / (1 + η n)) ≤ Real.exp 1 * (m n : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_def_of_pos hm_pos, Real.rpow_def_of_pos hm_pos, ← Real.exp_add]
            refine Real.exp_le_exp.mpr ?_
            have h1η : 0 < 1 + η n := by linarith [hη_nn n]
            have hdiff : Real.log (m n) * (-2 / (1 + η n)) - (1 + Real.log (m n) * (-2)) =
                (2 * (η n * Real.log (m n)) - (1 + η n)) / (1 + η n) := by
              field_simp [h1η.ne']; ring
            have hnonpos : (2 * (η n * Real.log (m n)) - (1 + η n)) / (1 + η n) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith [hη_nn n]) h1η.le
            linarith
          exact h1.trans h2
        dsimp only [termL]
        have h_coeff_nn : 0 ≤ C₂ * Real.log (m n) * η n := by
          have := hη_nn n; positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hρ_le_η (by positivity))
          hexp_L (Real.rpow_nonneg hm_pos.le _) h_coeff_nn
      calc (∑ q : Fin (m n), ∑ s ∈ (Finset.Ioi q).filter
              (fun s : Fin (m n) ↦ ¬((q : ℤ) - (s : ℤ)).natAbs ≤ K n),
              C₂ * Real.log (m n) * |R n q s| *
                (m n : ℝ) ^ (-2 / (1 + lagSupCorr (R n) ((q : ℤ) - (s : ℤ)).natAbs)))
          ≤ ∑ _ : Fin (m n), ∑ _ : Fin (m n), termL := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            exact (Finset.sum_le_sum fun s hs ↦ h_each_L q s hs).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ htermL_nn)
        _ = (m n : ℝ) * ((m n : ℝ) * termL) := by simp
        _ = longTerm n := by
            dsimp only [longTerm, termL]
            have hm2 : (m n : ℝ) * ((m n : ℝ) * (m n : ℝ) ^ (-2 : ℝ)) = 1 := by
              rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hm_pos.le,
                Real.rpow_natCast]
              field_simp [hm_pos.ne']
            calc (m n : ℝ) * ((m n : ℝ) * (C₂ * Real.log (m n) * η n *
                    (Real.exp 1 * (m n : ℝ) ^ (-2 : ℝ))))
                = C₂ * Real.exp 1 * (η n * Real.log (m n)) *
                    ((m n : ℝ) * ((m n : ℝ) * (m n : ℝ) ^ (-2 : ℝ))) := by ring
              _ = longTerm n := by dsimp only [longTerm]; rw [hm2, mul_one]
    exact h_split.trans (add_le_add h_short_bound h_long_bound)

private lemma tendsto_gumbel_box_of_sq_asymp {m : ℕ → ℕ}
    (hm_top : Tendsto m atTop atTop)
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    (hD3 : SatisfiesCondD3 m R)
    {u : ℕ → ℝ} (hu_nn : ∀ᶠ n in atTop, 0 ≤ u n) {t : ℝ}
    (hu_sq : Tendsto (fun n ↦ u n ^ 2 - (2 * Real.log (m n) - Real.log (Real.log (m n)) -
        Real.log π + 2 * t)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (multivariateGaussian 0 (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) | ∀ s : Fin (m n), |z s| < u n})
      atTop (𝓝 (Real.exp (-Real.exp (-t)))) := by
  let pR : ℕ → ℝ := fun n ↦ (multivariateGaussian 0 (R n)).real
    {z : EuclideanSpace ℝ (Fin (m n)) | ∀ s : Fin (m n), |z s| < u n}
  let pI : ℕ → ℝ := fun n ↦
    (multivariateGaussian 0 (1 : Matrix (Fin (m n)) (Fin (m n)) ℝ)).real
      {y : EuclideanSpace ℝ (Fin (m n)) | ∀ s : Fin (m n), |y s| < u n}
  let errB : ℕ → ℝ := fun n ↦
    2 * ∑ q : Fin (m n), ∑ s ∈ Finset.Ioi q, |R n q s| *
      ((2 * π * Real.sqrt (1 - (R n q s) ^ 2))⁻¹ *
        (Real.exp (-u n ^ 2 / (1 + |R n q s|)) + Real.exp (-u n ^ 2 / (1 - |R n q s|))))
  have hpI_lim : Tendsto pI atTop (𝓝 (Real.exp (-Real.exp (-t)))) :=
    tendsto_iid_box_prob_of_sq_asymp hm_top hu_nn hu_sq
  have herr_lim : Tendsto errB atTop (𝓝 0) :=
    berman_error_sum_tendsto_zero hdiag hD3 hm_top hu_sq
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hpI_lim.sub herr_lim) (by simpa using hpI_lim.add herr_lim)
    (Eventually.of_forall fun n ↦ ?_) (Eventually.of_forall fun n ↦ ?_)
  · have hb := berman_normal_comparison_inequality (hR n) (hdiag n) (u n)
    have habs := abs_sub_le_iff.mp hb
    linarith [habs.2]
  · have hb := berman_normal_comparison_inequality (hR n) (hdiag n) (u n)
    have habs := abs_sub_le_iff.mp hb
    linarith [habs.1]

/-! ### 4. Corollary 1 (`\label{cl1}`, `ArkivCCT.tex:199–211, 707–751`) -/

/-- **Corollary 1, maximum absolute statistic (`ArkivCCT.tex:206–210, 718–723`)**:
under Condition (D3) (`SatisfiesCondD3 m R`) with positive definite unit-diagonal correlation
matrices `R n`, for any `rem = O(1 / log m_n)` and any `t : ℝ`,
$$\lim_{n \to \infty}
  P\!\left(\frac{\max_{1 \le i \le m_n} |Z_{n,i}| - a_{m_n} - \mathrm{rem}_n}{b_{m_n}} < t\right)
  = \exp(-\exp(-t)).$$ -/
theorem corollary1_maxAbs_gumbel_limit {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm_top : Tendsto m atTop atTop)
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    (hD3 : SatisfiesCondD3 m R)
    {rem : ℕ → ℝ}
    (hrem : rem =O[atTop] (fun n ↦ 1 / Real.log (m n)))
    (t : ℝ) :
    Tendsto (fun n ↦ (multivariateGaussian 0 (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          (maxAbsStatistic z - maxAbsLocation (m n) - rem n) / maxAbsScale (m n) < t})
      atTop (𝓝 (Real.exp (-Real.exp (-t)))) := by
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  rw [Asymptotics.isBigO_iff] at hrem
  obtain ⟨C_rem, hrem_bound⟩ := hrem
  let C_rem' : ℝ := max C_rem 1
  have hC_rem'_pos : 0 < C_rem' := by positivity
  let u : ℕ → ℝ := fun n ↦ maxAbsLocation (m n) + maxAbsScale (m n) * t + rem n
  have hu_sq : Tendsto (fun n ↦ u n ^ 2 - (2 * Real.log (m n) - Real.log (Real.log (m n)) -
      Real.log π + 2 * t)) atTop (𝓝 0) := by
    have h_ll_sq_div : Tendsto (fun n ↦
        (Real.log (Real.log (m n)) + Real.log π - 2 * t) ^ 2 / (8 * Real.log (m n)))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦
          ((Real.log (Real.log (m n)) + Real.log π - 2 * t) / Real.sqrt (Real.log (m n))) ^ 2)
          atTop (𝓝 (0 ^ 2)) := by
        refine Tendsto.pow ?_ 2
        have h_a : Tendsto (fun n ↦ Real.log (Real.log (m n)) / Real.sqrt (Real.log (m n)))
            atTop (𝓝 0) := by
          have h_half := (tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            (Real.tendsto_log_atTop.comp hm_real)
          refine h_half.congr' (hm_ge3.mono fun n hn ↦ ?_)
          simp only [Function.comp_apply, Real.sqrt_eq_rpow]
        have h_b : Tendsto (fun n ↦ (Real.log π - 2 * t) / Real.sqrt (Real.log (m n)))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hm_real))
        have hab := h_a.add h_b
        rw [add_zero] at hab
        exact hab.congr fun n ↦ by ring
      rw [zero_pow two_ne_zero] at h1
      have h2 := h1.div_const (8 : ℝ)
      rw [zero_div] at h2
      refine h2.congr' (hm_ge3.mono fun n hn ↦ ?_)
      have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
      have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
      rw [div_pow, Real.sq_sqrt hlog_pos.le]; ring
    have h_rem_lim : Tendsto rem atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := C_rem')).div_atTop (Real.tendsto_log_atTop.comp hm_real))
      filter_upwards [hm_ge3, hrem_bound] with n hn hrb
      have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
      have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
      have hinv_pos : 0 < 1 / Real.log (m n) := one_div_pos.mpr hlog_pos
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hinv_pos] at hrb
      calc ‖rem n‖ ≤ C_rem * (1 / Real.log (m n)) := hrb
        _ ≤ C_rem' * (1 / Real.log (m n)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = C_rem' / Real.log (m n) := by ring
    have h_sqrt_rem : Tendsto (fun n ↦ Real.sqrt (2 * Real.log (m n)) * rem n) atTop (𝓝 0) := by
      have h_maj : Tendsto (fun n ↦ C_rem' * Real.sqrt 2 / Real.sqrt (Real.log (m n)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hm_real))
      refine squeeze_zero_norm' ?_ h_maj
      filter_upwards [hm_ge3, hrem_bound] with n hn hrb
      have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
      have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
      have hinv_pos : 0 < 1 / Real.log (m n) := one_div_pos.mpr hlog_pos
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hinv_pos] at hrb
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sqrt_mul zero_le_two]
      have hsq : Real.sqrt (Real.log (m n)) ≠ 0 := (Real.sqrt_pos.mpr hlog_pos).ne'
      have hsq2 : Real.sqrt (Real.log (m n)) * Real.sqrt (Real.log (m n)) = Real.log (m n) :=
        Real.mul_self_sqrt hlog_pos.le
      calc Real.sqrt 2 * Real.sqrt (Real.log (m n)) * |rem n|
          ≤ Real.sqrt 2 * Real.sqrt (Real.log (m n)) * (C_rem' * (1 / Real.log (m n))) :=
            mul_le_mul_of_nonneg_left
              (hrb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
              (by positivity)
        _ = C_rem' * Real.sqrt 2 / Real.sqrt (Real.log (m n)) := by
            rw [eq_div_iff hsq]
            calc Real.sqrt 2 * Real.sqrt (Real.log (m n)) * (C_rem' * (1 / Real.log (m n))) *
                  Real.sqrt (Real.log (m n))
                = C_rem' * Real.sqrt 2 * (Real.sqrt (Real.log (m n)) *
                    Real.sqrt (Real.log (m n))) * (1 / Real.log (m n)) := by ring
              _ = C_rem' * Real.sqrt 2 * Real.log (m n) * (1 / Real.log (m n)) := by rw [hsq2]
              _ = C_rem' * Real.sqrt 2 * 1 := by field_simp [hlog_pos.ne']
              _ = C_rem' * Real.sqrt 2 := mul_one _
    have h_ll_div_sqrt : Tendsto (fun n ↦
        (Real.log (Real.log (m n)) + Real.log π - 2 * t) / Real.sqrt (8 * Real.log (m n)))
        atTop (𝓝 0) := by
      have h_a : Tendsto (fun n ↦ Real.log (Real.log (m n)) / Real.sqrt (Real.log (m n)))
          atTop (𝓝 0) := by
        have h_half := (tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (Real.tendsto_log_atTop.comp hm_real)
        refine h_half.congr' (hm_ge3.mono fun n hn ↦ ?_)
        simp only [Function.comp_apply, Real.sqrt_eq_rpow]
      have h_b : Tendsto (fun n ↦ (Real.log π - 2 * t) / Real.sqrt (Real.log (m n)))
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hm_real))
      have hab := (h_a.add h_b).div_const (Real.sqrt 8)
      rw [add_zero, zero_div] at hab
      refine hab.congr' (hm_ge3.mono fun n hn ↦ ?_)
      have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
      have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
      have h8_eq : Real.sqrt (8 * Real.log (m n)) = Real.sqrt 8 * Real.sqrt (Real.log (m n)) :=
        Real.sqrt_mul (by norm_num) (Real.log (m n))
      dsimp only
      rw [h8_eq, ← add_div, div_div, mul_comm (Real.sqrt 8)]
      ring
    have h_comb := ((h_ll_sq_div.add (h_sqrt_rem.const_mul 2)).sub
      ((h_ll_div_sqrt.mul h_rem_lim).const_mul 2)).add (h_rem_lim.pow 2)
    simp only [add_zero, sub_zero, mul_zero, zero_pow two_ne_zero] at h_comb
    refine h_comb.congr' (hm_ge3.mono fun n hn ↦ ?_)
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
    have h8 : Real.sqrt (8 * Real.log (m n)) = 2 * Real.sqrt (2 * Real.log (m n)) := by
      rw [show 8 * Real.log (m n) = 4 * (2 * Real.log (m n)) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq2L : Real.sqrt (2 * Real.log (m n)) ^ 2 = 2 * Real.log (m n) :=
      Real.sq_sqrt (by positivity)
    have hsq4 : Real.sqrt (2 * Real.log (m n)) ^ 4 = (2 * Real.log (m n)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hsq2L]
    have hs2L_ne : Real.sqrt (2 * Real.log (m n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    dsimp only [u]
    rw [maxAbsLocation_def, maxAbsScale_def, log_ll_four_pi_sub_log_four, h8]
    field_simp [hs2L_ne, hlog_pos.ne']
    ring_nf
    rw [mul_comm (Real.log (m n)) 2, hsq2L, hsq4]; ring
  have hu_nn : ∀ᶠ n in atTop, 0 ≤ u n := by
    have hu_top : Tendsto u atTop atTop := by
      have hlead : Tendsto (fun n ↦ Real.sqrt (2 * Real.log (m n))) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          ((Real.tendsto_log_atTop.comp hm_real).const_mul_atTop zero_lt_two)
      have h_err : Tendsto (fun n ↦
          -((Real.log (Real.log (m n)) + Real.log π - 2 * t) / Real.sqrt (8 * Real.log (m n))) +
            rem n) atTop (𝓝 (-0 + 0)) := by
        have h_a : Tendsto (fun n ↦ Real.log (Real.log (m n)) / Real.sqrt (Real.log (m n)))
            atTop (𝓝 0) := by
          have h_half := (tendsto_log_div_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            (Real.tendsto_log_atTop.comp hm_real)
          refine h_half.congr' (hm_ge3.mono fun n hn ↦ ?_)
          simp only [Function.comp_apply, Real.sqrt_eq_rpow]
        have h_b : Tendsto (fun n ↦ (Real.log π - 2 * t) / Real.sqrt (Real.log (m n)))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hm_real))
        have hab := (h_a.add h_b).div_const (Real.sqrt 8)
        rw [add_zero, zero_div] at hab
        have h_rem_lim : Tendsto rem atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_
            ((tendsto_const_nhds (x := C_rem')).div_atTop (Real.tendsto_log_atTop.comp hm_real))
          filter_upwards [hm_ge3, hrem_bound] with n hn hrb
          have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
          have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
          have hinv_pos : 0 < 1 / Real.log (m n) := one_div_pos.mpr hlog_pos
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hinv_pos] at hrb
          calc ‖rem n‖ ≤ C_rem * (1 / Real.log (m n)) := hrb
            _ ≤ C_rem' * (1 / Real.log (m n)) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
            _ = C_rem' / Real.log (m n) := by ring
        refine (hab.neg.add h_rem_lim).congr' (hm_ge3.mono fun n hn ↦ ?_)
        have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
        have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
        have h8_eq : Real.sqrt (8 * Real.log (m n)) = Real.sqrt 8 * Real.sqrt (Real.log (m n)) :=
          Real.sqrt_mul (by norm_num) (Real.log (m n))
        dsimp only
        rw [h8_eq, ← add_div, div_div, mul_comm (Real.sqrt 8)]
        ring
      rw [neg_zero, add_zero] at h_err
      refine (hlead.atTop_add h_err).congr' (hm_ge3.mono fun n hn ↦ ?_)
      have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
      have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
      have h8 : Real.sqrt (8 * Real.log (m n)) = 2 * Real.sqrt (2 * Real.log (m n)) := by
        rw [show 8 * Real.log (m n) = 4 * (2 * Real.log (m n)) by ring,
          Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsq2L : Real.sqrt (2 * Real.log (m n)) ^ 2 = 2 * Real.log (m n) :=
        Real.sq_sqrt (by positivity)
      have hs2L_ne : Real.sqrt (2 * Real.log (m n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      dsimp only [u]
      rw [maxAbsLocation_def, maxAbsScale_def, log_ll_four_pi_sub_log_four, h8]
      field_simp [hs2L_ne]
      linarith [show Real.sqrt (2 * Real.log (m n)) * 2 * Real.sqrt (2 * Real.log (m n)) =
        2 * Real.sqrt (2 * Real.log (m n)) ^ 2 by ring]
    exact hu_top.eventually (eventually_ge_atTop 0)
  have h_gumbel := tendsto_gumbel_box_of_sq_asymp hm_top hR hdiag hD3 hu_nn hu_sq
  refine h_gumbel.congr' (hm_ge3.mono fun n hn ↦ ?_)
  have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
  have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
  have hb_pos : 0 < maxAbsScale (m n) := by
    rw [maxAbsScale_def]; exact inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  congr 1; ext z
  simp only [mem_ofPred_eq, div_lt_iff₀ hb_pos, sub_lt_iff_lt_add']
  rw [mul_comm t, add_comm (rem n), ← add_assoc]
  change (∀ s : Fin (m n), |z s| < u n) ↔ maxAbsStatistic z < u n
  rw [maxAbsStatistic_def]
  simp [Finset.sup'_lt_iff]

/-- **Corollary 1, maximum squared statistic (`\label{cl1}`, `ArkivCCT.tex:199–204, 707–716`)**:
under Condition (D3) (`SatisfiesCondD3 m R`) with positive definite unit-diagonal correlation
matrices `R n`, for any `rem = O(1 / log m_n)` and any `t : ℝ`,
$$\lim_{n \to \infty}
  P\!\left(\frac{\max_{1 \le i \le m_n} Z_{n,i}^2 - \tilde{a}_{m_n} - \mathrm{rem}_n}
    {\tilde{b}_{m_n}} < t\right)
  = \exp(-\exp(-t)).$$ -/
theorem corollary1_max_gumbel_limit {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm_top : Tendsto m atTop atTop)
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    (hD3 : SatisfiesCondD3 m R)
    {rem : ℕ → ℝ}
    (hrem : rem =O[atTop] (fun n ↦ 1 / Real.log (m n)))
    (t : ℝ) :
    Tendsto (fun n ↦ (multivariateGaussian 0 (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          (maxStatistic z - maxSqLocation (m n) - rem n) / maxSqScale (m n) < t})
      atTop (𝓝 (Real.exp (-Real.exp (-t)))) := by
  have hm_real : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  rw [Asymptotics.isBigO_iff] at hrem
  obtain ⟨C_rem, hrem_bound⟩ := hrem
  let C_rem' : ℝ := max C_rem 1
  have hC_rem'_pos : 0 < C_rem' := by positivity
  let w : ℕ → ℝ := fun n ↦ maxSqLocation (m n) + maxSqScale (m n) * t + rem n
  have hw_lim : Tendsto (fun n ↦ w n - (2 * Real.log (m n) - Real.log (Real.log (m n)) -
      Real.log π + 2 * t)) atTop (𝓝 0) := by
    have h_ll_div : Tendsto (fun n ↦
        (Real.log (Real.log (m n)) + Real.log π - 2 * t) / (2 * Real.log (m n)))
        atTop (𝓝 0) := by
      have h1 := ((tendsto_log_log_div_log_atTop.comp hm_real).add
        (tendsto_const_nhds (x := Real.log π - 2 * t) |>.div_atTop
          (Real.tendsto_log_atTop.comp hm_real))).div_const (2 : ℝ)
      rw [add_zero, zero_div] at h1
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]; ring
    have h_rem_lim : Tendsto rem atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := C_rem')).div_atTop (Real.tendsto_log_atTop.comp hm_real))
      filter_upwards [hm_ge3, hrem_bound] with n hn hrb
      have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
      have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
      have hinv_pos : 0 < 1 / Real.log (m n) := one_div_pos.mpr hlog_pos
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hinv_pos] at hrb
      calc ‖rem n‖ ≤ C_rem * (1 / Real.log (m n)) := hrb
        _ ≤ C_rem' * (1 / Real.log (m n)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ = C_rem' / Real.log (m n) := by ring
    have hsum := h_ll_div.add h_rem_lim
    rw [add_zero] at hsum
    refine hsum.congr' (hm_ge3.mono fun n hn ↦ ?_)
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hlog_ne : Real.log (m n) ≠ 0 := (Real.log_pos hm1).ne'
    dsimp only [w]
    rw [maxSqLocation_def, maxSqScale_def, log_ll_four_pi_sub_log_four]
    field_simp [hlog_ne]; ring
  have h_base : Tendsto (fun n ↦ 2 * Real.log (m n) - Real.log (Real.log (m n)) -
      Real.log π + 2 * t) atTop atTop := by
    have hlog_top : Tendsto (fun n ↦ Real.log (m n)) atTop atTop :=
      Real.tendsto_log_atTop.comp hm_real
    have h2_lim : Tendsto (fun n ↦ 2 - Real.log (Real.log (m n)) / Real.log (m n))
        atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub (tendsto_log_log_div_log_atTop.comp hm_real)
    have hfactor : Tendsto (fun n ↦ Real.log (m n) *
        (2 - Real.log (Real.log (m n)) / Real.log (m n))) atTop atTop :=
      hlog_top.atTop_mul_pos (by norm_num : (0 : ℝ) < 2) h2_lim
    have hsub := hfactor.atTop_add (tendsto_const_nhds (x := -Real.log π + 2 * t))
    refine hsub.congr' (hm_ge3.mono fun n hn ↦ ?_)
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hlog_ne : Real.log (m n) ≠ 0 := (Real.log_pos hm1).ne'
    field_simp [hlog_ne]; ring
  have hw_pos : ∀ᶠ n in atTop, 0 < w n :=
    ((hw_lim.add_atTop h_base).congr fun n ↦ by ring).eventually (eventually_gt_atTop 0)
  let u : ℕ → ℝ := fun n ↦ Real.sqrt (w n)
  have hu_sq : Tendsto (fun n ↦ u n ^ 2 - (2 * Real.log (m n) - Real.log (Real.log (m n)) -
      Real.log π + 2 * t)) atTop (𝓝 0) :=
    hw_lim.congr' (hw_pos.mono fun n hn ↦ by dsimp only [u]; rw [Real.sq_sqrt hn.le])
  have h_gumbel := tendsto_gumbel_box_of_sq_asymp hm_top hR hdiag hD3
    (Eventually.of_forall fun n ↦ Real.sqrt_nonneg _) hu_sq
  refine h_gumbel.congr' (hm_ge3.and hw_pos |>.mono fun n ⟨hn, hwp⟩ ↦ ?_)
  have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
  have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
  have hb_pos : 0 < maxSqScale (m n) := by
    rw [maxSqScale_def]
    have hlog_ge1 : 1 ≤ Real.log (m n) := by
      have hm3 : (3 : ℝ) ≤ (m n : ℝ) := by exact_mod_cast (by omega : 3 ≤ m n)
      have he3 : Real.exp 1 ≤ (m n : ℝ) := Real.exp_one_lt_d9.le.trans (by linarith)
      simpa using Real.log_le_log (Real.exp_pos 1) he3
    have : 1 / Real.log (m n) ≤ 1 := div_le_one_of_le₀ hlog_ge1 hlog_pos.le
    linarith
  congr 1; ext z
  simp only [mem_ofPred_eq, div_lt_iff₀ hb_pos, sub_lt_iff_lt_add']
  rw [mul_comm t, add_comm (rem n), ← add_assoc]
  change (∀ s : Fin (m n), |z s| < u n) ↔ maxStatistic z < w n
  rw [maxStatistic_eq_sq_maxAbsStatistic]
  have h_sq_iff : (maxAbsStatistic z) ^ 2 < w n ↔ maxAbsStatistic z < u n := by
    dsimp only [u]
    constructor
    · intro hlt
      exact Real.lt_sqrt_of_sq_lt hlt
    · intro hlt
      have hsq := pow_lt_pow_left₀ hlt (maxAbsStatistic_nonneg z) two_ne_zero
      rwa [Real.sq_sqrt hwp.le] at hsq
  rw [h_sq_iff, maxAbsStatistic_def]
  simp [Finset.sup'_lt_iff]

/-- Counterexample witness for the typographical sign omission in `ArkivCCT.tex:202, 209`:
`exp(exp(-t)) > 1` for every `t : ℝ`, so no sequence of probabilities `p n ≤ 1` can converge to
`exp(exp(-t))`. -/
theorem not_tendsto_prob_exp_exp_neg (t : ℝ) {p : ℕ → ℝ} (hp : ∀ n, p n ≤ 1) :
    ¬Tendsto p atTop (𝓝 (Real.exp (Real.exp (-t)))) := by
  intro hlim
  have hgt1 : 1 < Real.exp (Real.exp (-t)) := Real.one_lt_exp_iff.mpr (Real.exp_pos (-t))
  have hle1 : Real.exp (Real.exp (-t)) ≤ 1 := le_of_tendsto hlim (Eventually.of_forall hp)
  linarith

/-- Counterexample witness for the typographical omission of `\log` in `a_m` at
`ArkivCCT.tex:210, 787` (writing `4\pi - 4` instead of `\log(4\pi) - \log 4 = \log \pi`):
replacing `maxAbsLocation` by `aTypo` shifts the normalized variable by
`(4\pi - 4 - \log \pi) / 2 > 0`, so the limiting CDF is strictly smaller than `\exp(-\exp(-t))`
for every `t : ℝ`. -/
theorem not_tendsto_maxAbs_gumbel_limit_paper_typo {m : ℕ → ℕ} [∀ n, NeZero (m n)]
    (hm_top : Tendsto m atTop atTop)
    {R : ∀ n, Matrix (Fin (m n)) (Fin (m n)) ℝ}
    (hR : ∀ n, (R n).PosDef)
    (hdiag : ∀ n i, R n i i = 1)
    (hD3 : SatisfiesCondD3 m R)
    {rem : ℕ → ℝ}
    (hrem : rem =O[atTop] (fun n ↦ 1 / Real.log (m n)))
    (t : ℝ) :
    let aTypo : ℕ → ℝ := fun k ↦
      Real.sqrt (2 * Real.log k) -
        (Real.log (Real.log k) + 4 * π - 4) / Real.sqrt (8 * Real.log k)
    ¬ Tendsto (fun n ↦ (multivariateGaussian 0 (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          (maxAbsStatistic z - aTypo (m n) - rem n) / maxAbsScale (m n) < t})
      atTop (𝓝 (Real.exp (-Real.exp (-t)))) := by
  intro aTypo hlim
  let shift : ℝ := (4 * π - 4 - Real.log π) / 2
  have hshift_pos : 0 < shift := by
    have hlog_pi : Real.log π ≤ π - 1 := Real.log_le_sub_one_of_pos pi_pos
    have hpi2 : 2 ≤ π := Real.two_le_pi
    dsimp only [shift]
    linarith
  have hlim_true := corollary1_maxAbs_gumbel_limit hm_top hR hdiag hD3 hrem (t - shift)
  have hm_ge3 : ∀ᶠ n in atTop, 3 ≤ m n := hm_top.eventually (eventually_ge_atTop 3)
  have heq : (fun n ↦ (multivariateGaussian 0 (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          (maxAbsStatistic z - maxAbsLocation (m n) - rem n) / maxAbsScale (m n) < t - shift})
      =ᶠ[atTop]
      (fun n ↦ (multivariateGaussian 0 (R n)).real
        {z : EuclideanSpace ℝ (Fin (m n)) |
          (maxAbsStatistic z - aTypo (m n) - rem n) / maxAbsScale (m n) < t}) := by
    refine hm_ge3.mono fun n hn ↦ ?_
    have hm1 : (1 : ℝ) < m n := by exact_mod_cast (by omega : 1 < m n)
    have hlog_pos : 0 < Real.log (m n) := Real.log_pos hm1
    have h8 : Real.sqrt (8 * Real.log (m n)) = 2 * Real.sqrt (2 * Real.log (m n)) := by
      rw [show 8 * Real.log (m n) = 4 * (2 * Real.log (m n)) by ring,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hs2L_ne : Real.sqrt (2 * Real.log (m n)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    refine congrArg (multivariateGaussian 0 (R n)).real (Set.ext fun z ↦ ?_)
    simp only [mem_ofPred_eq]
    have h_id : (maxAbsStatistic z - aTypo (m n) - rem n) / maxAbsScale (m n) =
        (maxAbsStatistic z - maxAbsLocation (m n) - rem n) / maxAbsScale (m n) + shift := by
      dsimp only [aTypo, shift]
      rw [maxAbsLocation_def, maxAbsScale_def, log_ll_four_pi_sub_log_four, h8]
      field_simp [hs2L_ne]
      ring
    rw [h_id, lt_sub_iff_add_lt]
  have hlim2 := hlim_true.congr' heq
  have heq_lim : Real.exp (-Real.exp (-(t - shift))) = Real.exp (-Real.exp (-t)) :=
    tendsto_nhds_unique hlim2 hlim
  have hstrict : Real.exp (-Real.exp (-(t - shift))) < Real.exp (-Real.exp (-t)) := by
    refine Real.exp_lt_exp.mpr (neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg ?_)))
    linarith
  exact hstrict.ne heq_lim

end Papers.arxiv_2107_06040

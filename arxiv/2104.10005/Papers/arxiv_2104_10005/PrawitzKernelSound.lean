module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Dvorak, Ohad Klein, "Probability
   Mass of Rademacher Sums Beyond One Standard Deviation", arXiv:2104.10005v4,
   https://arxiv.org/abs/2104.10005, DOI: https://doi.org/10.1137/21m1428212. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10005.PrawitzCert
public import Papers.arxiv_2104_10005.PrawitzJetSound

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Prawitz Kernel Jets and Midpoint-Rule Quadrature Soundness

This module proves the analytic soundness of the `sinc` jet combinator (`jSincLin`), the smooth
Prawitz kernel extensions (`prawitzKernelJet`, `prawitzKernelRevJet`), the second-order midpoint
quadrature bound (`midUb`), and the sign-detected absolute-product bound (`absMulUb`) defined in
`PrawitzCert.lean`, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2104_10005

open MeasureTheory ProbabilityTheory Set

/-! ## Sinc Derivatives and `jSincLin` Soundness -/

private noncomputable def sincDeriv1 (y : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..1, t * Real.sin (t * y)

private noncomputable def sincDeriv2 (y : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..1, t ^ 2 * Real.cos (t * y)

private lemma sinc_eq_integral_cos (y : ℝ) :
    Real.sinc y = ∫ t in (0 : ℝ)..1, Real.cos (t * y) := by
  by_cases hy : y = 0
  · subst hy; simp [Real.sinc_zero]
  · have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.sin (s * y) / y) (Real.cos (t * y)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s * y) y t := by
        simpa using (hasDerivAt_id t).mul_const y
      exact (h1.sin.div_const y).congr_deriv (by field_simp [hy])
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (t * y)) volume 0 1 :=
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.sinc_of_ne_zero hy]

private lemma sincDeriv1_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    sincDeriv1 y = (y * Real.cos y - Real.sin y) / y ^ 2 := by
  change -∫ t in (0 : ℝ)..1, t * Real.sin (t * y) = _
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (Real.sin (s * y) - s * y * Real.cos (s * y)) / y ^ 2)
        (t * Real.sin (t * y)) t := fun t _ ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ s * y) y t := by
      simpa using (hasDerivAt_id t).mul_const y
    have hnum := hs.sin.fun_sub (hs.fun_mul hs.cos)
    exact (hnum.div_const (y ^ 2)).congr_deriv (by field_simp [hy]; ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.sin (t * y)) volume 0 1 :=
    (continuous_id.mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_mul, zero_mul, Real.sin_zero, sub_self, zero_div, sub_zero]
  ring

private lemma sincDeriv2_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    sincDeriv2 y = (-(y ^ 2 * Real.sin y) - 2 * y * Real.cos y + 2 * Real.sin y) / y ^ 3 := by
  change -∫ t in (0 : ℝ)..1, t ^ 2 * Real.cos (t * y) = _
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt
        (fun s : ℝ ↦ (((s * y) ^ 2 - 2) * Real.sin (s * y) + 2 * (s * y) * Real.cos (s * y)) /
          y ^ 3)
        (t ^ 2 * Real.cos (t * y)) t := fun t _ ↦ by
    have hs : HasDerivAt (fun s : ℝ ↦ s * y) y t := by
      simpa using (hasDerivAt_id t).mul_const y
    have h1 : HasDerivAt (fun s : ℝ ↦ (s * y) ^ 2 - 2) (2 * (t * y) * y) t :=
      ((hs.pow 2).fun_sub (hasDerivAt_const t (2 : ℝ))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ 2 * (s * y)) (2 * y) t :=
      (hs.const_mul 2).congr_deriv (by ring)
    have hnum := (h1.fun_mul hs.sin).fun_add (h2.fun_mul hs.cos)
    exact (hnum.div_const (y ^ 3)).congr_deriv (by field_simp [hy]; ring)
  have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * Real.cos (t * y)) volume 0 1 :=
    ((continuous_pow 2).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [one_mul, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sin_zero, mul_zero, add_zero, zero_div, sub_zero]
  ring

private lemma sincDeriv1_zero : sincDeriv1 0 = 0 := by
  change -∫ t in (0 : ℝ)..1, t * Real.sin (t * 0) = 0
  simp

private lemma sincDeriv2_zero : sincDeriv2 0 = -1 / 3 := by
  change -∫ t in (0 : ℝ)..1, t ^ 2 * Real.cos (t * 0) = -1 / 3
  simp only [mul_zero, Real.cos_zero, mul_one, integral_pow]
  norm_num

private lemma abs_cos_sub_one_le (u : ℝ) : |Real.cos u - 1| ≤ u ^ 2 / 2 := by
  have h1 : Real.cos u ≤ 1 := Real.cos_le_one u
  have h2 : 1 - u ^ 2 / 2 ≤ Real.cos u := by
    have h := (cos_taylor6_bounds u).1
    have hq : u ^ 4 / 24 - u ^ 6 / 720 = u ^ 4 * (30 - u ^ 2) / 720 := by ring
    by_cases hu : |u| ≤ 2
    · have hu2 : u ^ 2 ≤ 4 := by nlinarith [sq_abs u, abs_nonneg u]
      have h4 : 0 ≤ u ^ 4 / 24 - u ^ 6 / 720 := by
        rw [hq]; exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
      linarith
    · have hu2 : 4 ≤ u ^ 2 := by nlinarith [sq_abs u, not_le.mp hu, abs_nonneg u]
      linarith [Real.neg_one_le_cos u]
  rw [abs_le]; constructor <;> linarith

private lemma hasDerivAt_sinc (y : ℝ) : HasDerivAt Real.sinc (sincDeriv1 y) y := by
  by_cases hy : y = 0
  · subst hy
    rw [sincDeriv1_zero, hasDerivAt_iff_tendsto]
    have hzero : Filter.Tendsto (fun x : ℝ ↦ |x| / 2) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun x : ℝ ↦ |x| / 2) := continuous_abs.div_const 2
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    refine squeeze_zero_norm' ?_ hzero
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs, abs_mul, abs_inv, abs_abs]
    by_cases hx : x = 0
    · simp [hx]
    · have hsub : Real.sinc x - Real.sinc 0 = ∫ t in (0 : ℝ)..1, (Real.cos (t * x) - 1) := by
        have hint1 : IntervalIntegrable (fun t : ℝ ↦ Real.cos (t * x)) volume 0 1 :=
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
        rw [sinc_eq_integral_cos, Real.sinc_zero,
          intervalIntegral.integral_sub hint1 intervalIntegrable_const]
        simp
      have hbd : |Real.sinc x - Real.sinc 0| ≤ x ^ 2 / 2 := by
        rw [hsub]
        calc |∫ t in (0 : ℝ)..1, (Real.cos (t * x) - 1)|
            ≤ ∫ t in (0 : ℝ)..1, |Real.cos (t * x) - 1| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ t in (0 : ℝ)..1, (x ^ 2 / 2) := by
              refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const
                fun t ht ↦ ?_
              · exact (((Real.continuous_cos.comp
                  (continuous_id.mul continuous_const)).sub
                    continuous_const).abs).intervalIntegrable 0 1
              · calc |Real.cos (t * x) - 1| ≤ (t * x) ^ 2 / 2 := abs_cos_sub_one_le (t * x)
                  _ = t ^ 2 * (x ^ 2 / 2) := by ring
                  _ ≤ 1 * (x ^ 2 / 2) := by gcongr; nlinarith [ht.1, ht.2]
                  _ = x ^ 2 / 2 := one_mul _
          _ = x ^ 2 / 2 := by simp
      have habs : 0 < |x| := abs_pos.mpr hx
      calc |x|⁻¹ * |Real.sinc x - Real.sinc 0|
          ≤ |x|⁻¹ * (x ^ 2 / 2) := by gcongr
        _ = |x| / 2 := by rw [← sq_abs x]; field_simp [habs.ne']
  · have hev : Real.sinc =ᶠ[nhds y] fun z : ℝ ↦ Real.sin z / z := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      exact Real.sinc_of_ne_zero hz
    rw [hev.hasDerivAt_iff, sincDeriv1_of_ne_zero hy]
    exact ((Real.hasDerivAt_sin y).div (hasDerivAt_id y) hy).congr_deriv (by dsimp; ring)

private lemma hasDerivAt_sincDeriv1 (y : ℝ) : HasDerivAt sincDeriv1 (sincDeriv2 y) y := by
  by_cases hy : y = 0
  · subst hy
    rw [sincDeriv2_zero, hasDerivAt_iff_tendsto]
    have hzero : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun x : ℝ ↦ x ^ 2) := continuous_pow 2
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    simp only [sub_zero, sincDeriv1_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
      abs_abs]
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hsub : sincDeriv1 x - x * (-1 / 3) =
          -∫ t in (0 : ℝ)..1, t * (Real.sin (t * x) - t * x) := by
        have hint1 : IntervalIntegrable (fun t : ℝ ↦ t * Real.sin (t * x)) volume 0 1 :=
          (continuous_id.mul
            (Real.continuous_sin.comp (continuous_id.mul continuous_const))).intervalIntegrable
            0 1
        have hint2 : IntervalIntegrable (fun t : ℝ ↦ t * (t * x)) volume 0 1 :=
          (continuous_id.mul (continuous_id.mul continuous_const)).intervalIntegrable 0 1
        have hlin : ∫ t in (0 : ℝ)..1, t * (t * x) = x / 3 := by
          have : (fun t : ℝ ↦ t * (t * x)) = fun t ↦ x * t ^ 2 := by ext t; ring
          rw [this, intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring
        have hdiff : ∫ t in (0 : ℝ)..1, t * (Real.sin (t * x) - t * x) =
            (∫ t in (0 : ℝ)..1, t * Real.sin (t * x)) - ∫ t in (0 : ℝ)..1, t * (t * x) := by
          have : (fun t : ℝ ↦ t * (Real.sin (t * x) - t * x)) =
              fun t ↦ t * Real.sin (t * x) - t * (t * x) := by ext t; ring
          rw [this, intervalIntegral.integral_sub hint1 hint2]
        change (-∫ t in (0 : ℝ)..1, t * Real.sin (t * x)) - x * (-1 / 3) = _
        rw [hdiff, hlin]; ring
      have hbd : |sincDeriv1 x - x * (-1 / 3)| ≤ |x| ^ 3 := by
        rw [hsub, abs_neg]
        calc |∫ t in (0 : ℝ)..1, t * (Real.sin (t * x) - t * x)|
            ≤ ∫ t in (0 : ℝ)..1, |t * (Real.sin (t * x) - t * x)| :=
              intervalIntegral.abs_integral_le_integral_abs (by norm_num)
          _ ≤ ∫ t in (0 : ℝ)..1, |x| ^ 3 := by
              refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const
                fun t ht ↦ ?_
              · exact ((continuous_id.mul
                  ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).sub
                    (continuous_id.mul continuous_const))).abs).intervalIntegrable 0 1
              · have htx : |t * x| ≤ |x| := by
                  rw [abs_mul, abs_of_nonneg ht.1]
                  exact mul_le_of_le_one_left (abs_nonneg x) ht.2
                have htx1 : |t * x| ≤ 1 := le_trans htx hx.le
                have hs5 := abs_le.mp (sin_taylor5_err (t * x))
                have h3 : |(t * x) ^ 3| = |t * x| ^ 3 := abs_pow _ 3
                have h5 : |(t * x) ^ 5| = |t * x| ^ 5 := abs_pow _ 5
                have hsin : |Real.sin (t * x) - t * x| ≤ |t * x| ^ 3 := by
                  have ha5 : |t * x| ^ 5 ≤ |t * x| ^ 3 := by
                    have : |t * x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (t * x)]
                    nlinarith [pow_nonneg (abs_nonneg (t * x)) 3]
                  have ha7 : |t * x| ^ 7 ≤ |t * x| ^ 3 := by
                    have : |t * x| ^ 4 ≤ 1 := by
                      have h2 : |t * x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (t * x)]
                      nlinarith [sq_nonneg (|t * x| ^ 2)]
                    nlinarith [pow_nonneg (abs_nonneg (t * x)) 3]
                  have hb3 : -(|t * x| ^ 3) ≤ (t * x) ^ 3 ∧ (t * x) ^ 3 ≤ |t * x| ^ 3 :=
                    abs_le.mp (by rw [h3])
                  have hb5 : -(|t * x| ^ 5) ≤ (t * x) ^ 5 ∧ (t * x) ^ 5 ≤ |t * x| ^ 5 :=
                    abs_le.mp (by rw [h5])
                  rw [abs_le]
                  constructor <;> linarith [hs5.1, hs5.2, hb3.1, hb3.2, hb5.1, hb5.2]
                rw [abs_mul, abs_of_nonneg ht.1]
                calc t * |Real.sin (t * x) - t * x|
                    ≤ 1 * |t * x| ^ 3 := mul_le_mul ht.2 hsin (abs_nonneg _) zero_le_one
                  _ ≤ |x| ^ 3 := by rw [one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) htx 3
          _ = |x| ^ 3 := by simp
      have habs : 0 < |x| := abs_pos.mpr hx0
      calc |x|⁻¹ * |sincDeriv1 x - x * (-1 / 3)|
          ≤ |x|⁻¹ * |x| ^ 3 := by gcongr
        _ = x ^ 2 := by rw [← sq_abs x]; field_simp [habs.ne']
  · have hev : sincDeriv1 =ᶠ[nhds y] fun z : ℝ ↦ (z * Real.cos z - Real.sin z) / z ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz
      exact sincDeriv1_of_ne_zero hz
    rw [hev.hasDerivAt_iff, sincDeriv2_of_ne_zero hy]
    have hnum : HasDerivAt (fun z : ℝ ↦ z * Real.cos z - Real.sin z) (-y * Real.sin y) y := by
      exact (((hasDerivAt_id y).fun_mul (Real.hasDerivAt_cos y)).fun_sub
        (Real.hasDerivAt_sin y)).congr_deriv (by dsimp; ring)
    have hden : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    exact (hnum.div hden (pow_ne_zero 2 hy)).congr_deriv (by field_simp [hy]; ring)

private lemma sinc_taylor_bounds (y : ℝ) :
    1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040 ≤ Real.sinc y ∧
      Real.sinc y ≤ 1 - y ^ 2 / 6 + y ^ 4 / 120 := by
  rw [sinc_eq_integral_cos]
  have hcos_int : IntervalIntegrable (fun t : ℝ ↦ Real.cos (t * y)) volume 0 1 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1
  have hlo_int : IntervalIntegrable
      (fun t : ℝ ↦ 1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24 - (t * y) ^ 6 / 720) volume 0 1 :=
    ((continuous_const.sub (((continuous_id.mul continuous_const).pow 2).div_const 2)).add
      (((continuous_id.mul continuous_const).pow 4).div_const 24) |>.sub
      (((continuous_id.mul continuous_const).pow 6).div_const 720)).intervalIntegrable 0 1
  have hhi_int : IntervalIntegrable
      (fun t : ℝ ↦ 1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24) volume 0 1 :=
    ((continuous_const.sub (((continuous_id.mul continuous_const).pow 2).div_const 2)).add
      (((continuous_id.mul continuous_const).pow 4).div_const 24)).intervalIntegrable 0 1
  have hlo_val :
      ∫ t in (0 : ℝ)..1, (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24 - (t * y) ^ 6 / 720) =
        1 - y ^ 2 / 6 + y ^ 4 / 120 - y ^ 6 / 5040 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun s : ℝ ↦ s - s ^ 3 * y ^ 2 / 6 + s ^ 5 * y ^ 4 / 120 - s ^ 7 * y ^ 6 / 5040)
          (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24 - (t * y) ^ 6 / 720) t := fun t _ ↦ by
      have h1 := (((hasDerivAt_id t).fun_sub
        (((hasDerivAt_pow 3 t).mul_const (y ^ 2)).div_const 6)).fun_add
        (((hasDerivAt_pow 5 t).mul_const (y ^ 4)).div_const 120)).fun_sub
        (((hasDerivAt_pow 7 t).mul_const (y ^ 6)).div_const 5040)
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlo_int]; norm_num
  have hhi_val :
      ∫ t in (0 : ℝ)..1, (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24) =
        1 - y ^ 2 / 6 + y ^ 4 / 120 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s - s ^ 3 * y ^ 2 / 6 + s ^ 5 * y ^ 4 / 120)
          (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24) t := fun t _ ↦ by
      have h1 := ((hasDerivAt_id t).fun_sub
        (((hasDerivAt_pow 3 t).mul_const (y ^ 2)).div_const 6)).fun_add
        (((hasDerivAt_pow 5 t).mul_const (y ^ 4)).div_const 120)
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hhi_int]; norm_num
  constructor
  · rw [← hlo_val]
    exact intervalIntegral.integral_mono_on (by norm_num) hlo_int hcos_int
      fun t _ ↦ (cos_taylor6_bounds (t * y)).1
  · rw [← hhi_val]
    exact intervalIntegral.integral_mono_on (by norm_num) hcos_int hhi_int
      fun t _ ↦ (cos_taylor6_bounds (t * y)).2

private lemma sincDeriv1_taylor_err (y : ℝ) :
    |sincDeriv1 y - (-y / 3 + y ^ 3 / 30 - y ^ 5 / 840)| ≤ |y| ^ 7 / 45360 := by
  have hint_sin : IntervalIntegrable (fun t : ℝ ↦ t * Real.sin (t * y)) volume 0 1 :=
    (continuous_id.mul
      (Real.continuous_sin.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hint_poly : IntervalIntegrable
      (fun t : ℝ ↦ t * (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120)) volume 0 1 :=
    (continuous_id.mul
      (((continuous_id.mul continuous_const).sub
        (((continuous_id.mul continuous_const).pow 3).div_const 6)).add
        (((continuous_id.mul continuous_const).pow 5).div_const 120))).intervalIntegrable 0 1
  have hpoly_val :
      ∫ t in (0 : ℝ)..1, t * (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120) =
        y / 3 - y ^ 3 / 30 + y ^ 5 / 840 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 3 * y / 3 - s ^ 5 * y ^ 3 / 30 + s ^ 7 * y ^ 5 / 840)
          (t * (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120)) t := fun t _ ↦ by
      have h1 := ((((hasDerivAt_pow 3 t).mul_const y).div_const 3).fun_sub
        (((hasDerivAt_pow 5 t).mul_const (y ^ 3)).div_const 30)).fun_add
        (((hasDerivAt_pow 7 t).mul_const (y ^ 5)).div_const 840)
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_poly]; norm_num
  have hdiff : sincDeriv1 y - (-y / 3 + y ^ 3 / 30 - y ^ 5 / 840) =
      -∫ t in (0 : ℝ)..1,
        t * (Real.sin (t * y) - (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120)) := by
    have hsplit : ∫ t in (0 : ℝ)..1,
        t * (Real.sin (t * y) - (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120)) =
        (∫ t in (0 : ℝ)..1, t * Real.sin (t * y)) -
          ∫ t in (0 : ℝ)..1, t * (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120) := by
      have : (fun t : ℝ ↦
            t * (Real.sin (t * y) - (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120))) =
          fun t ↦ t * Real.sin (t * y) - t * (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120) := by
        ext t; ring
      rw [this, intervalIntegral.integral_sub hint_sin hint_poly]
    change (-∫ t in (0 : ℝ)..1, t * Real.sin (t * y)) - _ = _
    rw [hsplit, hpoly_val]; ring
  have herr_val : ∫ t in (0 : ℝ)..1, t ^ 8 * (|y| ^ 7 / 5040) = |y| ^ 7 / 45360 := by
    rw [intervalIntegral.integral_mul_const, integral_pow]; norm_num; ring
  rw [hdiff, abs_neg, ← herr_val]
  calc |∫ t in (0 : ℝ)..1,
        t * (Real.sin (t * y) - (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120))|
      ≤ ∫ t in (0 : ℝ)..1,
          |t * (Real.sin (t * y) - (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120))| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, t ^ 8 * (|y| ^ 7 / 5040) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht ↦ ?_
        · have hc : Continuous (fun t : ℝ ↦
              |t * (Real.sin (t * y) - (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120))|) :=
            ((continuous_id.mul
              ((Real.continuous_sin.comp (continuous_id.mul continuous_const)).sub
                (((continuous_id.mul continuous_const).sub
                  (((continuous_id.mul continuous_const).pow 3).div_const 6)).add
                  (((continuous_id.mul continuous_const).pow 5).div_const 120)))).abs)
          exact hc.intervalIntegrable 0 1
        · exact ((continuous_pow 8).mul continuous_const).intervalIntegrable 0 1
        · rw [abs_mul, abs_of_nonneg ht.1]
          calc t * |Real.sin (t * y) - (t * y - (t * y) ^ 3 / 6 + (t * y) ^ 5 / 120)|
              ≤ t * (|t * y| ^ 7 / 5040) :=
                mul_le_mul_of_nonneg_left (sin_taylor5_err (t * y)) ht.1
            _ = t ^ 8 * (|y| ^ 7 / 5040) := by
                rw [abs_mul, abs_of_nonneg ht.1, mul_pow]; ring

private lemma sincDeriv2_taylor_bounds (y : ℝ) :
    (-1 : ℝ) / 3 + y ^ 2 / 10 - y ^ 4 / 168 ≤ sincDeriv2 y ∧
      sincDeriv2 y ≤ (-1 : ℝ) / 3 + y ^ 2 / 10 - y ^ 4 / 168 + y ^ 6 / 6480 := by
  change _ ≤ -∫ t in (0 : ℝ)..1, t ^ 2 * Real.cos (t * y) ∧
    -∫ t in (0 : ℝ)..1, t ^ 2 * Real.cos (t * y) ≤ _
  have hcos_int : IntervalIntegrable (fun t : ℝ ↦ t ^ 2 * Real.cos (t * y)) volume 0 1 :=
    ((continuous_pow 2).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
  have hlo_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ 2 * (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24 - (t * y) ^ 6 / 720))
      volume 0 1 :=
    ((continuous_pow 2).mul
      (((continuous_const.sub (((continuous_id.mul continuous_const).pow 2).div_const 2)).add
        (((continuous_id.mul continuous_const).pow 4).div_const 24)).sub
        (((continuous_id.mul continuous_const).pow 6).div_const 720))).intervalIntegrable 0 1
  have hhi_int : IntervalIntegrable
      (fun t : ℝ ↦ t ^ 2 * (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24)) volume 0 1 :=
    ((continuous_pow 2).mul
      ((continuous_const.sub (((continuous_id.mul continuous_const).pow 2).div_const 2)).add
        (((continuous_id.mul continuous_const).pow 4).div_const 24))).intervalIntegrable 0 1
  have hlo_val :
      ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24 - (t * y) ^ 6 / 720) =
        1 / 3 - y ^ 2 / 10 + y ^ 4 / 168 - y ^ 6 / 6480 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt
          (fun s : ℝ ↦ s ^ 3 / 3 - s ^ 5 * y ^ 2 / 10 + s ^ 7 * y ^ 4 / 168 -
            s ^ 9 * y ^ 6 / 6480)
          (t ^ 2 * (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24 - (t * y) ^ 6 / 720)) t :=
      fun t _ ↦ by
        have h1 := ((((hasDerivAt_pow 3 t).div_const 3).fun_sub
          (((hasDerivAt_pow 5 t).mul_const (y ^ 2)).div_const 10)).fun_add
          (((hasDerivAt_pow 7 t).mul_const (y ^ 4)).div_const 168)).fun_sub
          (((hasDerivAt_pow 9 t).mul_const (y ^ 6)).div_const 6480)
        exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hlo_int]; norm_num
  have hhi_val :
      ∫ t in (0 : ℝ)..1, t ^ 2 * (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24) =
        1 / 3 - y ^ 2 / 10 + y ^ 4 / 168 := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s ^ 5 * y ^ 2 / 10 + s ^ 7 * y ^ 4 / 168)
          (t ^ 2 * (1 - (t * y) ^ 2 / 2 + (t * y) ^ 4 / 24)) t := fun t _ ↦ by
      have h1 := (((hasDerivAt_pow 3 t).div_const 3).fun_sub
        (((hasDerivAt_pow 5 t).mul_const (y ^ 2)).div_const 10)).fun_add
        (((hasDerivAt_pow 7 t).mul_const (y ^ 4)).div_const 168)
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hhi_int]; norm_num
  have h1 : 1 / 3 - y ^ 2 / 10 + y ^ 4 / 168 - y ^ 6 / 6480 ≤
      ∫ t in (0 : ℝ)..1, t ^ 2 * Real.cos (t * y) := by
    rw [← hlo_val]
    exact intervalIntegral.integral_mono_on (by norm_num) hlo_int hcos_int
      fun t _ ↦ mul_le_mul_of_nonneg_left (cos_taylor6_bounds (t * y)).1 (sq_nonneg t)
  have h2 : ∫ t in (0 : ℝ)..1, t ^ 2 * Real.cos (t * y) ≤
      1 / 3 - y ^ 2 / 10 + y ^ 4 / 168 := by
    rw [← hhi_val]
    exact intervalIntegral.integral_mono_on (by norm_num) hcos_int hhi_int
      fun t _ ↦ mul_le_mul_of_nonneg_left (cos_taylor6_bounds (t * y)).2 (sq_nonneg t)
  constructor <;> linarith

private lemma abs_sinc_le_one (y : ℝ) : |Real.sinc y| ≤ 1 := by
  rw [sinc_eq_integral_cos]
  calc |∫ t in (0 : ℝ)..1, Real.cos (t * y)|
      ≤ ∫ t in (0 : ℝ)..1, |Real.cos (t * y)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_ intervalIntegrable_const
          fun t _ ↦ Real.abs_cos_le_one (t * y)
        exact ((Real.continuous_cos.comp
          (continuous_id.mul continuous_const)).abs).intervalIntegrable 0 1
    _ = 1 := by simp

private lemma abs_sincDeriv1_le_half (y : ℝ) : |sincDeriv1 y| ≤ 1 / 2 := by
  change |-∫ t in (0 : ℝ)..1, t * Real.sin (t * y)| ≤ 1 / 2
  rw [abs_neg]
  calc |∫ t in (0 : ℝ)..1, t * Real.sin (t * y)|
      ≤ ∫ t in (0 : ℝ)..1, |t * Real.sin (t * y)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, t := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_
          (continuous_id.intervalIntegrable 0 1) fun t ht ↦ ?_
        · exact ((continuous_id.mul
            (Real.continuous_sin.comp
              (continuous_id.mul continuous_const))).abs).intervalIntegrable 0 1
        · rw [abs_mul, abs_of_nonneg ht.1]
          exact mul_le_of_le_one_right ht.1 (Real.abs_sin_le_one (t * y))
    _ = 1 / 2 := by simp [integral_id]

private lemma abs_sincDeriv2_le_third (y : ℝ) : |sincDeriv2 y| ≤ 1 / 3 := by
  change |-∫ t in (0 : ℝ)..1, t ^ 2 * Real.cos (t * y)| ≤ 1 / 3
  rw [abs_neg]
  calc |∫ t in (0 : ℝ)..1, t ^ 2 * Real.cos (t * y)|
      ≤ ∫ t in (0 : ℝ)..1, |t ^ 2 * Real.cos (t * y)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ t in (0 : ℝ)..1, t ^ 2 := by
        refine intervalIntegral.integral_mono_on (by norm_num) ?_
          ((continuous_pow 2).intervalIntegrable 0 1) fun t _ ↦ ?_
        · exact (((continuous_pow 2).mul
            (Real.continuous_cos.comp
              (continuous_id.mul continuous_const))).abs).intervalIntegrable 0 1
        · rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
          exact mul_le_of_le_one_right (sq_nonneg t) (Real.abs_cos_le_one (t * y))
    _ = 1 / 3 := by simp [integral_pow]; norm_num

private lemma memJet2_jSincLin_aux {c : ℝ} {cIv uIv : FIv} {I : Set ℝ}
    (hc : MemFIv c cIv) (hu : ∀ u ∈ I, MemFIv u uIv) :
    MemJet2 (fun u ↦ Real.sinc (c * u)) (fun u ↦ c * sincDeriv1 (c * u))
      (fun u ↦ c * c * sincDeriv2 (c * u)) I (jSincLin cIv uIv) := by
  rw [jSincLin_def]; dsimp only
  set yIv := fMul cIv uIv
  have hderiv1 : ∀ u, HasDerivAt (fun t ↦ Real.sinc (c * t)) (c * sincDeriv1 (c * u)) u :=
    fun u ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c u := by
        simpa using (hasDerivAt_id u).const_mul c
      exact ((hasDerivAt_sinc (c * u)).comp u hlin).congr_deriv (by ring)
  have hderiv2 : ∀ u, HasDerivAt (fun t ↦ c * sincDeriv1 (c * t))
      (c * c * sincDeriv2 (c * u)) u := fun u ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c u := by
      simpa using (hasDerivAt_id u).const_mul c
    exact (((hasDerivAt_sincDeriv1 (c * u)).comp u hlin).const_mul c).congr_deriv (by ring)
  split_ifs with h1 h2
  · rw [memJet2_iff]
    intro u huI
    have hy : MemFIv (c * u) yIv := memFIv_fMul hc (hu u huI)
    set y := c * u
    set y2Iv := fMul yIv yIv
    set y4Iv := fMul y2Iv y2Iv
    set y6Iv := fMul y4Iv y2Iv
    have hy2 := memFIv_fMul hy hy
    have hy3 := memFIv_fMul hy2 hy
    have hy4 := memFIv_fMul hy2 hy2
    have hy5 := memFIv_fMul hy4 hy
    have hy6 := memFIv_fMul hy4 hy2
    have hy6_le : y ^ 6 ≤ (iMax 0 y6Iv.hi : ℝ) / (fpScale : ℝ) := by
      rw [iMax_eq_max]; push_cast [Int.cast_max]
      have h6eq : y * y * (y * y) * (y * y) = y ^ 6 := by ring
      rw [memFIv_iff] at hy6
      exact le_trans (by linarith [h6eq, hy6.2])
        (div_le_div_of_nonneg_right (le_max_right _ _) fpScale_pos.le)
    have hs0Base := memFIv_fAdd
      (memFIv_fSub memFIv_one (memFIv_fDivPos hy2 (by norm_num : (0 : ℤ) < 6)))
      (memFIv_fDivPos hy4 (by norm_num : (0 : ℤ) < 120))
    have hs0 : MemFIv (Real.sinc y)
        ⟨(fAdd (fSub ⟨fpScaleZ, fpScaleZ⟩ (fDivPos y2Iv 6)) (fDivPos y4Iv 120)).lo -
            fCeil (iMax 0 y6Iv.hi) 5040,
         (fAdd (fSub ⟨fpScaleZ, fpScaleZ⟩ (fDivPos y2Iv 6)) (fDivPos y4Iv 120)).hi⟩ := by
      have ht0 := sinc_taylor_bounds y
      have he0 := ceil_div_bound hy6_le (by norm_num : (0 : ℤ) < 5040)
      have hp0 : 1 - y * y / (6 : ℤ) + y * y * (y * y) / (120 : ℤ) =
          1 - y ^ 2 / 6 + y ^ 4 / 120 := by push_cast; ring
      rw [memFIv_iff] at hs0Base ⊢
      push_cast; rw [sub_div]
      exact ⟨by linarith [hs0Base.1, ht0.1, he0, hp0], by linarith [hs0Base.2, ht0.2, hp0]⟩
    have hm := abs_le_max_endpoints hy
    have hm2 := ceil_mul_bound (abs_nonneg y) (abs_nonneg y) hm hm
    have hm4 := ceil_mul_bound (by positivity) (by positivity) hm2 hm2
    have hm6 := ceil_mul_bound (by positivity) (by positivity) hm4 hm2
    have hm7 := ceil_mul_bound (by positivity) (abs_nonneg y) hm6 hm
    have he1 := ceil_div_bound hm7 (by norm_num : (0 : ℤ) < 45360)
    have hpow7 : |y| * |y| * (|y| * |y|) * (|y| * |y|) * |y| = |y| ^ 7 := by ring
    rw [hpow7] at he1
    have hs1Base := memFIv_fSub
      (memFIv_fAdd (memFIv_fNeg (memFIv_fDivPos hy (by norm_num : (0 : ℤ) < 3)))
        (memFIv_fDivPos hy3 (by norm_num : (0 : ℤ) < 30)))
      (memFIv_fDivPos hy5 (by norm_num : (0 : ℤ) < 840))
    set mZ : ℤ := iMax (iAbs yIv.lo) (iAbs yIv.hi)
    set m2Z : ℤ := fCeil (mZ * mZ) fpScaleZ
    set m4Z : ℤ := fCeil (m2Z * m2Z) fpScaleZ
    set m6Z : ℤ := fCeil (m4Z * m2Z) fpScaleZ
    set m7Z : ℤ := fCeil (m6Z * mZ) fpScaleZ
    have hs1 : MemFIv (sincDeriv1 y)
        ⟨(fSub (fAdd (fNeg (fDivPos yIv 3)) (fDivPos (fMul y2Iv yIv) 30))
          (fDivPos (fMul y4Iv yIv) 840)).lo - fCeil m7Z 45360,
         (fSub (fAdd (fNeg (fDivPos yIv 3)) (fDivPos (fMul y2Iv yIv) 30))
          (fDivPos (fMul y4Iv yIv) 840)).hi + fCeil m7Z 45360⟩ := by
      have ht1 := abs_le.mp (sincDeriv1_taylor_err y)
      have hp1 : -(y / (3 : ℤ)) + y * y * y / (30 : ℤ) - y * y * (y * y) * y / (840 : ℤ) =
          -y / 3 + y ^ 3 / 30 - y ^ 5 / 840 := by push_cast; ring
      rw [memFIv_iff] at hs1Base ⊢
      push_cast; rw [sub_div, add_div]
      exact ⟨by linarith [hs1Base.1, ht1.1, he1, hp1], by linarith [hs1Base.2, ht1.2, he1, hp1]⟩
    have hs2Base := memFIv_fSub
      (memFIv_fAdd (memFIv_fConst (-1) (by norm_num : 0 < 3))
        (memFIv_fDivPos hy2 (by norm_num : (0 : ℤ) < 10)))
      (memFIv_fDivPos hy4 (by norm_num : (0 : ℤ) < 168))
    have hs2 : MemFIv (sincDeriv2 y)
        ⟨(fSub (fAdd (fConst (-1) 3) (fDivPos y2Iv 10)) (fDivPos y4Iv 168)).lo,
         (fSub (fAdd (fConst (-1) 3) (fDivPos y2Iv 10)) (fDivPos y4Iv 168)).hi +
            fCeil (iMax 0 y6Iv.hi) 6480⟩ := by
      have ht2 := sincDeriv2_taylor_bounds y
      have he2 := ceil_div_bound hy6_le (by norm_num : (0 : ℤ) < 6480)
      have hp2 : ((-1 : ℤ) : ℝ) / (3 : ℕ) + y * y / (10 : ℤ) - y * y * (y * y) / (168 : ℤ) =
          (-1 : ℝ) / 3 + y ^ 2 / 10 - y ^ 4 / 168 := by push_cast; ring
      rw [memFIv_iff] at hs2Base ⊢
      push_cast; rw [add_div]
      exact ⟨by linarith [hs2Base.1, ht2.1, hp2], by linarith [hs2Base.2, ht2.2, he2, hp2]⟩
    exact ⟨hderiv1 u, hderiv2 u, hs0, memFIv_fMul hc hs1, memFIv_fMul (memFIv_fMul hc hc) hs2⟩
  · have h0 : 0 < yIv.lo ∨ yIv.hi < 0 := by
      simpa [Bool.or_eq_true, decide_eq_true_eq] using h2
    let jy : Jet2 := ⟨yIv, cIv, ⟨0, 0⟩⟩
    have hjy : MemJet2 (fun u ↦ c * u) (fun _ ↦ c) (fun _ ↦ 0) I jy := by
      rw [memJet2_iff]
      intro u huI
      have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c u := by
        simpa using (hasDerivAt_id u).const_mul c
      exact ⟨hlin, hasDerivAt_const u c, memFIv_fMul hc (hu u huI), hc, memFIv_zero⟩
    have hprod := (memJet2_iff _ _ _ _ _).mp (memJet2_jMul (memJet2_jSin hjy) (memJet2_jInv hjy h0))
    rw [memJet2_iff]
    intro u huI
    rcases hprod u huI with ⟨_, _, hv, hd1, hd2⟩
    have hy : MemFIv (c * u) yIv := memFIv_fMul hc (hu u huI)
    have hne : c * u ≠ 0 := by
      rw [memFIv_iff] at hy
      rcases h0 with hp | hn
      · exact (lt_of_lt_of_le (div_pos (by exact_mod_cast hp) fpScale_pos) hy.1).ne'
      · exact (lt_of_le_of_lt hy.2 (div_neg_of_neg_of_pos (by exact_mod_cast hn) fpScale_pos)).ne
    have hv' : Real.sinc (c * u) = Real.sin (c * u) * (c * u)⁻¹ := by
      rw [Real.sinc_of_ne_zero hne, div_eq_mul_inv]
    have hd1' : c * sincDeriv1 (c * u) =
        Real.cos (c * u) * c * (c * u)⁻¹ +
          Real.sin (c * u) * -(c * ((c * u)⁻¹ * (c * u)⁻¹)) := by
      rw [sincDeriv1_of_ne_zero hne]; field_simp [hne]; ring
    have hd2' : c * c * sincDeriv2 (c * u) =
        (Real.cos (c * u) * 0 - Real.sin (c * u) * (c * c)) * (c * u)⁻¹ +
          (Real.cos (c * u) * c * -(c * ((c * u)⁻¹ * (c * u)⁻¹)) +
            Real.cos (c * u) * c * -(c * ((c * u)⁻¹ * (c * u)⁻¹))) +
          Real.sin (c * u) *
            ((c * c + c * c) * ((c * u)⁻¹ * (c * u)⁻¹ * (c * u)⁻¹) -
              0 * ((c * u)⁻¹ * (c * u)⁻¹)) := by
      have hc0 : c ≠ 0 := left_ne_zero_of_mul hne
      have hu0 : u ≠ 0 := right_ne_zero_of_mul hne
      rw [sincDeriv2_of_ne_zero hne]; field_simp [hne, hc0, hu0]; ring
    refine ⟨hderiv1 u, hderiv2 u, ?_, ?_, ?_⟩
    · rwa [hv']
    · rwa [hd1']
    · rwa [hd2']
  · rw [memJet2_iff]
    intro u _
    have hS : (fpScale : ℝ) = 1000000000 := by rw [fpScale_def]; norm_num
    have hs0 : MemFIv (Real.sinc (c * u)) ⟨-fpScaleZ, fpScaleZ⟩ := by
      rw [memFIv_iff]; push_cast
      have h1 : (-fpScaleZ : ℝ) / (fpScale : ℝ) = -1 := by
        rw [fpScaleZ_cast, neg_div, div_self fpScale_pos.ne']
      have h2 : (fpScaleZ : ℝ) / (fpScale : ℝ) = 1 := by
        rw [fpScaleZ_cast, div_self fpScale_pos.ne']
      rw [h1, h2]; exact abs_le.mp (abs_sinc_le_one (c * u))
    have hs1 : MemFIv (sincDeriv1 (c * u)) ⟨-500000000, 500000000⟩ := by
      rw [memFIv_iff, hS]
      have h := abs_le.mp (abs_sincDeriv1_le_half (c * u))
      constructor <;> norm_num <;> linarith
    have hs2 : MemFIv (sincDeriv2 (c * u)) ⟨-333333334, 333333334⟩ := by
      rw [memFIv_iff, hS]
      have h := abs_le.mp (abs_sincDeriv2_le_third (c * u))
      constructor <;> norm_num <;> linarith
    exact ⟨hderiv1 u, hderiv2 u, hs0, memFIv_fMul hc hs1, memFIv_fMul (memFIv_fMul hc hc) hs2⟩

/-- Soundness of `jSincLin` for `u ↦ Real.sinc (c * u)`. -/
theorem memJet2_jSincLin {c : ℝ} {cIv uIv : FIv} {I : Set ℝ}
    (hc : MemFIv c cIv) (hu : ∀ u ∈ I, MemFIv u uIv) :
    ∃ f' f'' : ℝ → ℝ, MemJet2 (fun u ↦ Real.sinc (c * u)) f' f'' I (jSincLin cIv uIv) :=
  ⟨_, _, memJet2_jSincLin_aux hc hu⟩

/-! ## Smooth Prawitz Kernel Extensions and Jet Soundness -/

/-- Smooth extension of `u ↦ prawitzKernel u x (π * aInv)` valid on `[0, 1/2]`. -/
noncomputable def prawitzKernelSmooth (aInv : ℕ) (x u : ℝ) : ℝ :=
  (1 - u) * Real.cos (Real.pi * (aInv : ℝ) * x * u) +
    ((1 - u) * Real.cos (Real.pi * u) * (Real.sinc (Real.pi * u))⁻¹) *
      ((aInv : ℝ) * x * Real.sinc (Real.pi * (aInv : ℝ) * x * u)) +
    (1 / Real.pi) * Real.sin (Real.pi * (aInv : ℝ) * x * u)

/-- Unapplied definitional equality for `prawitzKernelSmooth`. -/
theorem prawitzKernelSmooth_def (aInv : ℕ) (x : ℝ) :
    prawitzKernelSmooth aInv x = fun u ↦
      (1 - u) * Real.cos (Real.pi * (aInv : ℝ) * x * u) +
        ((1 - u) * Real.cos (Real.pi * u) * (Real.sinc (Real.pi * u))⁻¹) *
          ((aInv : ℝ) * x * Real.sinc (Real.pi * (aInv : ℝ) * x * u)) +
        (1 / Real.pi) * Real.sin (Real.pi * (aInv : ℝ) * x * u) := by exact rfl

/-- Evaluation formula for `prawitzKernelSmooth`. -/
@[simp]
theorem prawitzKernelSmooth_apply (aInv : ℕ) (x u : ℝ) :
    prawitzKernelSmooth aInv x u =
      (1 - u) * Real.cos (Real.pi * (aInv : ℝ) * x * u) +
        ((1 - u) * Real.cos (Real.pi * u) * (Real.sinc (Real.pi * u))⁻¹) *
          ((aInv : ℝ) * x * Real.sinc (Real.pi * (aInv : ℝ) * x * u)) +
        (1 / Real.pi) * Real.sin (Real.pi * (aInv : ℝ) * x * u) := by exact rfl

/-- Smooth extension of `v ↦ prawitzKernel (1 - v) x (π * aInv)` valid on `[0, 1/2]`. -/
noncomputable def prawitzKernelRevSmooth (aInv : ℕ) (x v : ℝ) : ℝ :=
  v * Real.cos (Real.pi * (aInv : ℝ) * x * (1 - v)) +
    (1 / Real.pi) * (1 - Real.cos (Real.pi * v) * (Real.sinc (Real.pi * v))⁻¹) *
      Real.sin (Real.pi * (aInv : ℝ) * x * (1 - v))

/-- Unapplied definitional equality for `prawitzKernelRevSmooth`. -/
theorem prawitzKernelRevSmooth_def (aInv : ℕ) (x : ℝ) :
    prawitzKernelRevSmooth aInv x = fun v ↦
      v * Real.cos (Real.pi * (aInv : ℝ) * x * (1 - v)) +
        (1 / Real.pi) * (1 - Real.cos (Real.pi * v) * (Real.sinc (Real.pi * v))⁻¹) *
          Real.sin (Real.pi * (aInv : ℝ) * x * (1 - v)) := by exact rfl

/-- Evaluation formula for `prawitzKernelRevSmooth`. -/
@[simp]
theorem prawitzKernelRevSmooth_apply (aInv : ℕ) (x v : ℝ) :
    prawitzKernelRevSmooth aInv x v =
      v * Real.cos (Real.pi * (aInv : ℝ) * x * (1 - v)) +
        (1 / Real.pi) * (1 - Real.cos (Real.pi * v) * (Real.sinc (Real.pi * v))⁻¹) *
          Real.sin (Real.pi * (aInv : ℝ) * x * (1 - v)) := by exact rfl

private lemma half_le_sinc_pi_mul {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    (1 : ℝ) / 2 ≤ Real.sinc (Real.pi * u) := by
  have hy0 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu.1
  have hyhi : Real.pi * u ≤ Real.pi / 2 := by nlinarith [hu.2, Real.pi_pos]
  have hpi : Real.pi < 3.2 := lt_trans Real.pi_lt_d2 (by norm_num)
  have h1 := (sinc_taylor_bounds (Real.pi * u)).1
  have hsq : (Real.pi * u) ^ 2 ≤ (1.6 : ℝ) ^ 2 := by
    have : Real.pi * u ≤ 1.6 := by linarith
    nlinarith
  have h46 : 0 ≤ (Real.pi * u) ^ 4 / 120 - (Real.pi * u) ^ 6 / 5040 := by
    have : (Real.pi * u) ^ 4 / 120 - (Real.pi * u) ^ 6 / 5040 =
        (Real.pi * u) ^ 4 * (42 - (Real.pi * u) ^ 2) / 5040 := by ring
    rw [this]; exact div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by norm_num)
  linarith

/-- On `[0, 1/2]`, `prawitzKernelSmooth` agrees with `prawitzKernel`. -/
theorem prawitzKernelSmooth_eq {aInv : ℕ} {x u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    prawitzKernelSmooth aInv x u = prawitzKernel u x (Real.pi * (aInv : ℝ)) := by
  rw [prawitzKernelSmooth_apply]
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [prawitzKernel_zero_left]
    simp only [sub_zero, mul_zero, Real.cos_zero, Real.sinc_zero, inv_one, mul_one, Real.sin_zero,
      add_zero, one_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
  · have huIoo : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, by linarith [hu.2]⟩
    rw [prawitzKernel_of_mem_Ioo huIoo]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hpiu : Real.pi * u ≠ 0 := mul_ne_zero hpi hu0.ne'
    have hsin_pos : 0 < Real.sin (Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu0) (by nlinarith [hu.2, Real.pi_pos])
    have hsinc_pi : Real.sinc (Real.pi * u) = Real.sin (Real.pi * u) / (Real.pi * u) :=
      Real.sinc_of_ne_zero hpiu
    have hsinc_tx : Real.pi * (aInv : ℝ) * x * u * Real.sinc (Real.pi * (aInv : ℝ) * x * u) =
        Real.sin (Real.pi * (aInv : ℝ) * x * u) := by
      by_cases hz : Real.pi * (aInv : ℝ) * x * u = 0
      · rw [hz, zero_mul, Real.sin_zero]
      · rw [Real.sinc_of_ne_zero hz, mul_div_cancel₀ _ hz]
    have harg : Real.pi * (aInv : ℝ) * u * x = Real.pi * (aInv : ℝ) * x * u := by ring
    rw [harg, Real.sin_add, hsinc_pi]
    have hsin_ne : Real.sin (Real.pi * u) ≠ 0 := hsin_pos.ne'
    have hmid :
        ((1 - u) * Real.cos (Real.pi * u) * (Real.sin (Real.pi * u) / (Real.pi * u))⁻¹) *
          ((aInv : ℝ) * x * Real.sinc (Real.pi * (aInv : ℝ) * x * u)) =
        (1 - u) * Real.cos (Real.pi * u) * Real.sin (Real.pi * (aInv : ℝ) * x * u) /
          Real.sin (Real.pi * u) := by
      rw [← hsinc_tx]
      field_simp [hsin_ne, hpi, hu0.ne']
    rw [hmid]
    have hsin_ne' : Real.sin (u * Real.pi) ≠ 0 := by rwa [mul_comm]
    field_simp [hsin_ne, hsin_ne', hpi]

/-- On `[0, 1/2]`, `prawitzKernelRevSmooth` agrees with `v ↦ prawitzKernel (1 - v) x (π * aInv)`. -/
theorem prawitzKernelRevSmooth_eq {aInv : ℕ} {x v : ℝ} (hv : v ∈ Icc (0 : ℝ) (1 / 2)) :
    prawitzKernelRevSmooth aInv x v = prawitzKernel (1 - v) x (Real.pi * (aInv : ℝ)) := by
  rw [prawitzKernelRevSmooth_apply]
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · simp [prawitzKernel_one_left]
  · have huIoo : 1 - v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith⟩
    rw [prawitzKernel_of_mem_Ioo huIoo]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hpiv : Real.pi * v ≠ 0 := mul_ne_zero hpi hv0.ne'
    have hsin_pos : 0 < Real.sin (Real.pi * v) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hv0) (by nlinarith [hv.2, Real.pi_pos])
    have hsin_ne : Real.sin (Real.pi * v) ≠ 0 := hsin_pos.ne'
    have h1 : Real.sin (Real.pi * (1 - v)) = Real.sin (Real.pi * v) := by
      have : Real.pi * (1 - v) = Real.pi - Real.pi * v := by ring
      rw [this, Real.sin_pi_sub]
    have h2 : Real.sin (Real.pi * (1 - v) + Real.pi * (aInv : ℝ) * (1 - v) * x) =
        Real.sin (Real.pi * v) * Real.cos (Real.pi * (aInv : ℝ) * x * (1 - v)) -
          Real.cos (Real.pi * v) * Real.sin (Real.pi * (aInv : ℝ) * x * (1 - v)) := by
      have : Real.pi * (1 - v) + Real.pi * (aInv : ℝ) * (1 - v) * x =
          Real.pi - (Real.pi * v - Real.pi * (aInv : ℝ) * x * (1 - v)) := by ring
      rw [this, Real.sin_pi_sub, Real.sin_sub]
    have harg : Real.pi * (aInv : ℝ) * (1 - v) * x = Real.pi * (aInv : ℝ) * x * (1 - v) := by ring
    rw [h1, h2, harg, Real.sinc_of_ne_zero hpiv]
    have hsin_ne' : Real.sin (v * Real.pi) ≠ 0 := by rwa [mul_comm]
    field_simp [hsin_ne, hsin_ne', hpi, hv0.ne']
    ring

/-- Soundness of `prawitzKernelJet` on any `I ⊆ [0, 1/2]`. -/
theorem memJet2_prawitzKernelJet (aInv : ℕ) {x : ℝ} {xIv uIv : FIv} {I : Set ℝ}
    (hx : MemFIv x xIv) (hu : ∀ u ∈ I, MemFIv u uIv) (hI : I ⊆ Icc (0 : ℝ) (1 / 2)) :
    ∃ f' f'' : ℝ → ℝ, MemJet2 (prawitzKernelSmooth aInv x) f' f'' I
      (prawitzKernelJet aInv xIv uIv) := by
  rw [prawitzKernelJet_def]; dsimp only
  have haIv : MemFIv (aInv : ℝ) (fOfInt (aInv : ℤ)) := by simpa using memFIv_fOfInt (aInv : ℤ)
  have htIv : MemFIv (Real.pi * (aInv : ℝ)) (fMul fPi (fOfInt (aInv : ℤ))) :=
    memFIv_fMul memFIv_fPi haIv
  have htxIv : MemFIv (Real.pi * (aInv : ℝ) * x) (fMul (fMul fPi (fOfInt (aInv : ℤ))) xIv) :=
    memFIv_fMul htIv hx
  have haxIv : MemFIv ((aInv : ℝ) * x) (fMul (fOfInt (aInv : ℤ)) xIv) := memFIv_fMul haIv hx
  have hjU := memJet2_jVar hu
  have hj1mU := memJet2_jSub (memJet2_jConst memFIv_one I) hjU
  have hjTxU := memJet2_jScale htxIv hjU
  have hjPiU := memJet2_jScale memFIv_fPi hjU
  have hterm1 := memJet2_jMul hj1mU (memJet2_jCos hjTxU)
  have hjSincPi0 := memJet2_jSincLin_aux memFIv_fPi hu
  have hhalf : ((500000000 : ℤ) : ℝ) / (fpScale : ℝ) = 1 / 2 := by
    rw [fpScale_def]; norm_num
  have hjSincPi := memJet2_jClampLo hjSincPi0 fun u huI ↦ by
    rw [hhalf]; exact half_le_sinc_pi_mul (hI huI)
  have hpos_lo : 0 < (jClampLo (jSincLin fPi uIv) 500000000).v.lo := by
    have hle := le_fClampLo_lo (jSincLin fPi uIv).v 500000000
    exact lt_of_lt_of_le (by norm_num) hle
  have hjInvSinc := memJet2_jInv hjSincPi (Or.inl hpos_lo)
  have hjSincTx := memJet2_jSincLin_aux htxIv hu
  have hterm2 := memJet2_jMul (memJet2_jMul (memJet2_jMul hj1mU (memJet2_jCos hjPiU)) hjInvSinc)
    (memJet2_jScale haxIv hjSincTx)
  have hterm3 := memJet2_jScale memFIv_fInvPi (memJet2_jSin hjTxU)
  exact ⟨_, _, memJet2_jAdd (memJet2_jAdd hterm1 hterm2) hterm3⟩

/-- Soundness of `prawitzKernelRevJet` on any `I ⊆ [0, 1/2]`. -/
theorem memJet2_prawitzKernelRevJet (aInv : ℕ) {x : ℝ} {xIv vIv : FIv} {I : Set ℝ}
    (hx : MemFIv x xIv) (hv : ∀ v ∈ I, MemFIv v vIv) (hI : I ⊆ Icc (0 : ℝ) (1 / 2)) :
    ∃ f' f'' : ℝ → ℝ, MemJet2 (prawitzKernelRevSmooth aInv x) f' f'' I
      (prawitzKernelRevJet aInv xIv vIv) := by
  rw [prawitzKernelRevJet_def]; dsimp only
  have haIv : MemFIv (aInv : ℝ) (fOfInt (aInv : ℤ)) := by simpa using memFIv_fOfInt (aInv : ℤ)
  have htIv : MemFIv (Real.pi * (aInv : ℝ)) (fMul fPi (fOfInt (aInv : ℤ))) :=
    memFIv_fMul memFIv_fPi haIv
  have htxIv : MemFIv (Real.pi * (aInv : ℝ) * x) (fMul (fMul fPi (fOfInt (aInv : ℤ))) xIv) :=
    memFIv_fMul htIv hx
  have hjV := memJet2_jVar hv
  have hj1mV := memJet2_jSub (memJet2_jConst memFIv_one I) hjV
  have hjArg := memJet2_jScale htxIv hj1mV
  have hjPiV := memJet2_jScale memFIv_fPi hjV
  have hterm1 := memJet2_jMul hjV (memJet2_jCos hjArg)
  have hjSincPi0 := memJet2_jSincLin_aux memFIv_fPi hv
  have hhalf : ((500000000 : ℤ) : ℝ) / (fpScale : ℝ) = 1 / 2 := by
    rw [fpScale_def]; norm_num
  have hjSincPi := memJet2_jClampLo hjSincPi0 fun v hvI ↦ by
    rw [hhalf]; exact half_le_sinc_pi_mul (hI hvI)
  have hpos_lo : 0 < (jClampLo (jSincLin fPi vIv) 500000000).v.lo := by
    have hle := le_fClampLo_lo (jSincLin fPi vIv).v 500000000
    exact lt_of_lt_of_le (by norm_num) hle
  have hratio := memJet2_jMul (memJet2_jCos hjPiV) (memJet2_jInv hjSincPi (Or.inl hpos_lo))
  have hterm2 := memJet2_jMul
    (memJet2_jScale memFIv_fInvPi (memJet2_jSub (memJet2_jConst memFIv_one I) hratio))
    (memJet2_jSin hjArg)
  exact ⟨_, _, memJet2_jAdd hterm1 hterm2⟩

/-! ## Midpoint Quadrature and Sign-Detected Absolute-Product Bounds -/

/-- A function with a valid second-order jet enclosure on `I` is continuous on `I`. -/
theorem MemJet2.continuousOn {f f' f'' : ℝ → ℝ} {I : Set ℝ} {j : Jet2}
    (hf : MemJet2 f f' f'' I j) : ContinuousOn f I :=
  fun u hu ↦ ((memJet2_iff _ _ _ _ _).mp hf u hu).1.continuousAt.continuousWithinAt

/-- Midpoint-rule upper bound soundness for `midUb`. -/
theorem integral_le_midUb {f f' f'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {hIv fmIv : FIv} {jf : Jet2}
    (hh : MemFIv (b - a) hIv)
    (hf : MemJet2 f f' f'' (Icc a b) jf)
    (hfm : MemFIv (f ((a + b) / 2)) fmIv) :
    ∫ u in a..b, f u ≤ (midUb hIv fmIv jf.d2.hi : ℝ) / (fpScale : ℝ) := by
  set m : ℝ := (a + b) / 2
  set h : ℝ := b - a
  set M : ℝ := (jf.d2.hi : ℝ) / (fpScale : ℝ)
  have hm_mem : m ∈ Icc a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hf_cont : ContinuousOn f (Icc a b) := hf.continuousOn
  have hf' := (memJet2_iff _ _ _ _ _).mp hf
  let g : ℝ → ℝ := fun u ↦ f u - f m - f' m * (u - m) - M * (u - m) ^ 2 / 2
  let g' : ℝ → ℝ := fun u ↦ f' u - f' m - M * (u - m)
  have hg_deriv : ∀ u ∈ Icc a b, HasDerivAt g (g' u) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - m) 1 u := by
      simpa using (hasDerivAt_id u).sub_const m
    have h1 := (((hf' u hu).1.sub_const (f m)).fun_sub (hlin.const_mul (f' m))).fun_sub
      (((hlin.pow 2).const_mul M).div_const 2)
    exact h1.congr_deriv (by dsimp only [g']; ring)
  have hg'_deriv : ∀ u ∈ Icc a b, HasDerivAt g' (f'' u - M) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - m) 1 u := by
      simpa using (hasDerivAt_id u).sub_const m
    exact (((hf' u hu).2.1.sub_const (f' m)).fun_sub (hlin.const_mul M)).congr_deriv (by ring)
  have hg'_anti : AntitoneOn g' (Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun u hu ↦ (hg'_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg'_deriv u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ by
        have hbd := ((memFIv_iff _ _).mp (hf' u (interior_subset hu)).2.2.2.2).2
        linarith)
  have hg'_m : g' m = 0 := by simp [g']
  have hg_m : g m = 0 := by simp [g]
  have hg_le : ∀ u ∈ Icc a b, f u ≤ f m + f' m * (u - m) + M * (u - m) ^ 2 / 2 := by
    intro u hu
    have hgu : g u ≤ 0 := by
      rcases le_total u m with hum | hmu
      · have hmono : MonotoneOn g (Icc a m) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a m)
            (fun t ht ↦
              (hg_deriv t ⟨ht.1, le_trans ht.2 hm_mem.2⟩).continuousAt.continuousWithinAt)
            (fun t ht ↦ (hg_deriv t ⟨(interior_subset ht).1,
              le_trans (interior_subset ht).2 hm_mem.2⟩).hasDerivWithinAt)
            (fun t ht ↦ by
              have ht' := interior_subset ht
              have := hg'_anti ⟨ht'.1, le_trans ht'.2 hm_mem.2⟩ hm_mem ht'.2
              linarith)
        calc g u ≤ g m := hmono ⟨hu.1, hum⟩ ⟨hm_mem.1, le_rfl⟩ hum
          _ = 0 := hg_m
      · have hanti : AntitoneOn g (Icc m b) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc m b)
            (fun t ht ↦
              (hg_deriv t ⟨le_trans hm_mem.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
            (fun t ht ↦ (hg_deriv t ⟨le_trans hm_mem.1 (interior_subset ht).1,
              (interior_subset ht).2⟩).hasDerivWithinAt)
            (fun t ht ↦ by
              have ht' := interior_subset ht
              have := hg'_anti hm_mem ⟨le_trans hm_mem.1 ht'.1, ht'.2⟩ ht'.1
              linarith)
        calc g u ≤ g m := hanti ⟨le_rfl, hm_mem.2⟩ ⟨hmu, hu.2⟩ hmu
          _ = 0 := hg_m
    dsimp only [g] at hgu; linarith
  have hf_int : IntervalIntegrable f volume a b :=
    hf_cont.intervalIntegrable_of_Icc hab
  have hrhs_int : IntervalIntegrable
      (fun u : ℝ ↦ f m + f' m * (u - m) + M * (u - m) ^ 2 / 2) volume a b :=
    ((continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).add
      ((continuous_const.mul
        ((continuous_id.sub continuous_const).pow 2)).div_const 2)).intervalIntegrable a b
  have hrhs_val :
      ∫ u in a..b, (f m + f' m * (u - m) + M * (u - m) ^ 2 / 2) =
        h * f m + M * (h * h * h / (24 : ℤ)) := by
    have hderiv : ∀ u ∈ uIcc a b,
        HasDerivAt
          (fun t : ℝ ↦ f m * (t - m) + f' m * (t - m) ^ 2 / 2 + M * (t - m) ^ 3 / 6)
          (f m + f' m * (u - m) + M * (u - m) ^ 2 / 2) u := fun u _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ t - m) 1 u := by
        simpa using (hasDerivAt_id u).sub_const m
      have h1 := ((hlin.const_mul (f m)).fun_add
        (((hlin.pow 2).const_mul (f' m)).div_const 2)).fun_add
        (((hlin.pow 3).const_mul M).div_const 6)
      exact h1.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hrhs_int]
    have hbm : b - m = h / 2 := by dsimp only [m, h]; ring
    have ham : a - m = -(h / 2) := by dsimp only [m, h]; ring
    rw [hbm, ham]; push_cast; ring
  have hint_le : ∫ u in a..b, f u ≤ h * f m + M * (h * h * h / (24 : ℤ)) := by
    rw [← hrhs_val]
    exact intervalIntegral.integral_mono_on hab hf_int hrhs_int hg_le
  have hM : MemFIv M ⟨jf.d2.hi, jf.d2.hi⟩ := memFIv_pt jf.d2.hi
  have h3 := memFIv_fMul (memFIv_fMul hh hh) hh
  have henc := memFIv_fAdd (memFIv_fMul hh hfm)
    (memFIv_fMul hM (memFIv_fDivPos h3 (by norm_num : (0 : ℤ) < 24)))
  rw [midUb_def]
  exact le_trans hint_le ((memFIv_iff _ _).mp henc).2

/-- Soundness of sign-detected absolute-product quadrature `absMulUb`. -/
theorem integral_abs_mul_le_absMulUb {k k' k'' pos pos' pos'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {hIv jkmV posM : FIv} {jk jPos : Jet2}
    (hh : MemFIv (b - a) hIv)
    (hk : MemJet2 k k' k'' (Icc a b) jk) (hkm : MemFIv (k ((a + b) / 2)) jkmV)
    (hpos : MemJet2 pos pos' pos'' (Icc a b) jPos) (hposm : MemFIv (pos ((a + b) / 2)) posM)
    (hpos_nn : ∀ u ∈ Icc a b, 0 ≤ pos u) :
    ∫ u in a..b, |k u| * pos u ≤ (absMulUb hIv jk jkmV jPos posM : ℝ) / (fpScale : ℝ) := by
  set m : ℝ := (a + b) / 2
  set h : ℝ := b - a
  have hm_mem : m ∈ Icc a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hk_ev := (memJet2_iff _ _ _ _ _).mp hk
  rw [absMulUb_def]; dsimp only
  set rad : ℤ := (fMul (fDivPos hIv 2) (fAbs jk.d1)).hi
  set kLo : ℤ := iMax jk.v.lo (jkmV.lo - rad)
  set kHi : ℤ := iMin jk.v.hi (jkmV.hi + rad)
  have hrad_bd : ∀ u ∈ Icc a b, |k u - k m| ≤ (rad : ℝ) / (fpScale : ℝ) := by
    intro u hu
    rcases eq_or_ne u m with rfl | hum
    · rw [sub_self, abs_zero]
      have h0 := memFIv_fMul (memFIv_fDivPos hh (by norm_num : (0 : ℤ) < 2))
        (memFIv_fAbs (hk_ev m hm_mem).2.2.2.1)
      have hnn : 0 ≤ h / (2 : ℤ) * |k' m| := by
        have : 0 ≤ h := sub_nonneg.mpr hab
        push_cast; positivity
      exact le_trans hnn ((memFIv_iff _ _).mp h0).2
    · have hslope : ∃ c ∈ Icc a b, k u - k m = k' c * (u - m) := by
        rcases lt_or_gt_of_ne hum with hlt | hgt
        · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope k k' hlt
            (hk.continuousOn.mono (Icc_subset_Icc hu.1 hm_mem.2))
            (fun t ht ↦ (hk_ev t ⟨le_trans hu.1 ht.1.le, le_trans ht.2.le hm_mem.2⟩).1)
          refine ⟨c, ⟨le_trans hu.1 hc.1.le, le_trans hc.2.le hm_mem.2⟩, ?_⟩
          have hne : m - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
          rw [eq_div_iff hne] at hce; linarith
        · obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope k k' hgt
            (hk.continuousOn.mono (Icc_subset_Icc hm_mem.1 hu.2))
            (fun t ht ↦ (hk_ev t ⟨le_trans hm_mem.1 ht.1.le, le_trans ht.2.le hu.2⟩).1)
          refine ⟨c, ⟨le_trans hm_mem.1 hc.1.le, le_trans hc.2.le hu.2⟩, ?_⟩
          have hne : u - m ≠ 0 := sub_ne_zero.mpr hgt.ne'
          rw [eq_div_iff hne] at hce; linarith
      rcases hslope with ⟨c, hc, heq⟩
      have hdist : |u - m| ≤ h / (2 : ℤ) := by
        rw [abs_le]; dsimp only [m, h]; push_cast; constructor <;> linarith [hu.1, hu.2]
      have hmul := memFIv_fMul (memFIv_fDivPos hh (by norm_num : (0 : ℤ) < 2))
        (memFIv_fAbs (hk_ev c hc).2.2.2.1)
      calc |k u - k m| = |u - m| * |k' c| := by rw [heq, abs_mul, mul_comm]
        _ ≤ h / (2 : ℤ) * |k' c| := mul_le_mul_of_nonneg_right hdist (abs_nonneg _)
        _ ≤ (rad : ℝ) / (fpScale : ℝ) := ((memFIv_iff _ _).mp hmul).2
  have hk_bounds : ∀ u ∈ Icc a b,
      (kLo : ℝ) / (fpScale : ℝ) ≤ k u ∧ k u ≤ (kHi : ℝ) / (fpScale : ℝ) := by
    intro u hu
    have hkv := (hk_ev u hu).2.2.1
    have hdiff := abs_le.mp (hrad_bd u hu)
    rw [memFIv_iff] at hkv hkm
    constructor
    · dsimp only [kLo]; rw [iMax_eq_max]; push_cast [Int.cast_max]
      rw [div_le_iff₀ fpScale_pos, max_le_iff]
      refine ⟨(div_le_iff₀ fpScale_pos).mp hkv.1,
        (div_le_iff₀ fpScale_pos).mp (by rw [sub_div]; linarith [hkm.1, hdiff.1])⟩
    · dsimp only [kHi]; rw [iMin_eq_min]; push_cast [Int.cast_min]
      rw [le_div_iff₀ fpScale_pos, le_min_iff]
      refine ⟨(le_div_iff₀ fpScale_pos).mp hkv.2,
        (le_div_iff₀ fpScale_pos).mp (by rw [add_div]; linarith [hkm.2, hdiff.2])⟩
  split_ifs with h1 h2
  · have hcongr : ∫ u in a..b, |k u| * pos u = ∫ u in a..b, k u * pos u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hab] at hu
      have hnn : 0 ≤ k u :=
        le_trans (div_nonneg (by exact_mod_cast h1) fpScale_pos.le) (hk_bounds u hu).1
      rw [abs_of_nonneg hnn]
    rw [hcongr]
    have hmid := integral_le_midUb hab hh (memJet2_jMul hk hpos) (memFIv_fMul hkm hposm)
    rw [iMax_eq_max]; push_cast [Int.cast_max]
    exact le_trans hmid (div_le_div_of_nonneg_right (le_max_right _ _) fpScale_pos.le)
  · have hcongr : ∫ u in a..b, |k u| * pos u = ∫ u in a..b, -(k u * pos u) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hab] at hu
      have hnp : k u ≤ 0 :=
        le_trans (hk_bounds u hu).2
          (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) fpScale_pos.le)
      rw [abs_of_nonpos hnp, neg_mul]
    rw [hcongr]
    have hmid := integral_le_midUb hab hh (memJet2_jNeg (memJet2_jMul hk hpos))
      (memFIv_fNeg (memFIv_fMul hkm hposm))
    rw [iMax_eq_max]; push_cast [Int.cast_max]
    exact le_trans hmid (div_le_div_of_nonneg_right (le_max_right _ _) fpScale_pos.le)
  · set kAbs : ℤ := iMax (-kLo) kHi
    set intPos : ℤ := iMax 0 (midUb hIv posM jPos.d2.hi)
    have hkAbs_bd : ∀ u ∈ Icc a b, |k u| ≤ (kAbs : ℝ) / (fpScale : ℝ) := by
      intro u hu
      have hb := hk_bounds u hu
      dsimp only [kAbs]; rw [iMax_eq_max]; push_cast [Int.cast_max]; rw [abs_le]
      constructor
      · rw [neg_le]
        calc -k u ≤ -(kLo : ℝ) / (fpScale : ℝ) := by rw [neg_div]; exact neg_le_neg hb.1
          _ ≤ max (-(kLo : ℝ)) (kHi : ℝ) / (fpScale : ℝ) :=
              div_le_div_of_nonneg_right (le_max_left _ _) fpScale_pos.le
      · exact le_trans hb.2 (div_le_div_of_nonneg_right (le_max_right _ _) fpScale_pos.le)
    have hkAbs_nn : (0 : ℝ) ≤ (kAbs : ℝ) / (fpScale : ℝ) :=
      le_trans (abs_nonneg (k m)) (hkAbs_bd m hm_mem)
    have hint_pos_nn : 0 ≤ ∫ u in a..b, pos u :=
      intervalIntegral.integral_nonneg hab hpos_nn
    have hint_pos_le : ∫ u in a..b, pos u ≤ (intPos : ℝ) / (fpScale : ℝ) := by
      dsimp only [intPos]; rw [iMax_eq_max]; push_cast [Int.cast_max]
      exact le_trans (integral_le_midUb hab hh hpos hposm)
        (div_le_div_of_nonneg_right (le_max_right _ _) fpScale_pos.le)
    have hint_le : ∫ u in a..b, |k u| * pos u ≤
        ((kAbs : ℝ) / (fpScale : ℝ)) * (∫ u in a..b, pos u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hab ?_ ?_ fun u hu ↦
        mul_le_mul_of_nonneg_right (hkAbs_bd u hu) (hpos_nn u hu)
      · exact (hk.continuousOn.abs.mul hpos.continuousOn).intervalIntegrable_of_Icc hab
      · exact (hpos.continuousOn.const_mul _).intervalIntegrable_of_Icc hab
    have hm1 : MemFIv ((kAbs : ℝ) / (fpScale : ℝ)) ⟨0, kAbs⟩ := by
      rw [memFIv_iff]; exact ⟨by simpa using hkAbs_nn, le_rfl⟩
    have hm2 : MemFIv (∫ u in a..b, pos u) ⟨0, intPos⟩ := by
      rw [memFIv_iff]; exact ⟨by simpa using hint_pos_nn, hint_pos_le⟩
    exact le_trans hint_le ((memFIv_iff _ _).mp (memFIv_fMul hm1 hm2)).2

end Papers.arxiv_2104_10005

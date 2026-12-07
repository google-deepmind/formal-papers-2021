module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification and testing in a stochastic block model with two unequal communities",
   arXiv:2105.08478 (v2), https://arxiv.org/abs/2105.08478. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Folded Bernoulli and Beta Weight-Ratio Bounds

Establishes two-sided ratio bounds for folded Bernoulli class-size weights and upper bounds,
closed-form `n = 2` identities, and sharpness counterexamples for folded Beta-Bernoulli weights
for the planted bisection model with two unequal communities (`arXiv:2105.08478v2`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08478.bernoulliFoldedWeight_ratio_bounds`: two-sided factor-`2` bound on
  the ratio of folded Bernoulli weights for `m₁, m₂ ≤ n / 2` and `r ∈ (0, 1)`.
- `Papers.arxiv_2105_08478.betaFoldedRatio_le_two_mul_exp_pow`: repaired `(2 e)^n` upper bound
  on the ratio of folded Beta weights under `1 ≤ α`, `1 ≤ β`, `α + β - 2 ≤ n`, and
  `m₁, m₂ ≤ n / 2`.
- `Papers.arxiv_2105_08478.eventually_betaFoldedRatio_le_two_mul_exp_pow`: asymptotic `(2 e)^n`
  upper bound on the ratio of folded Beta weights for all fixed `α > 0` and `β > 0`.
- `Papers.arxiv_2105_08478.betaFoldedRatio_two_symm`: closed-form `n = 2` symmetric folded Beta
  ratio `(a + 1) / a` for `0 < a`.
- `Papers.arxiv_2105_08478.betaFoldedRatio_two_beta_one`: closed-form `n = 2` folded Beta ratio
  `1 / a + (a + 1) / 2` for `α = a > 0` and `β = 1`.
- `Papers.arxiv_2105_08478.betaFoldedRatio_counterexample_of_lt_one`: counterexample showing
  the `(2 e)^n` bound fails when `0 < α, β < 1` (`n = 2`, `m₁ = 0`, `m₂ = 1`, `α = β = 1 / 100`).
- `Papers.arxiv_2105_08478.betaFoldedRatio_counterexample_of_gt_n`: counterexample showing the
  `(2 e)^n` bound fails when `1 ≤ α, β` and `n < α + β - 2` (`n = 2`, `m₁ = 0`, `m₂ = 1`,
  `α = 100`, `β = 1`).

## Source correspondence

- `withmorepriors.tex`, Appendix C.5
  and Appendix C.6, `arXiv:2105.08478v2`.

## Formalization Notes

- Statement discrepancy in Lemma D.6 (`withmorepriors.tex:2777-2792`, `arXiv:2105.08478v2`):
  the lemma assumes `\alpha, \beta > 0` and `n \ge \alpha + \beta - 2`, whereas the `(2 e)^n`
  upper bound requires `1 \le \alpha, \beta`
  (`Papers.arxiv_2105_08478.betaFoldedRatio_counterexample_of_lt_one` witnesses failure at
  `n = 2, m_1 = 0, m_2 = 1, \alpha = \beta = 1 / 100`, where the ratio equals `101 > (2 e)^2`,
  and `Papers.arxiv_2105_08478.betaFoldedRatio_le_two_mul_exp_pow` proves the bound under
  `1 \le \alpha, \beta` and `\alpha + \beta - 2 \le n`).
- Sharpness of `n \ge \alpha + \beta - 2` when `1 \le \alpha, \beta`:
  `Papers.arxiv_2105_08478.betaFoldedRatio_counterexample_of_gt_n` witnesses failure of the
  `(2 e)^n` bound at `n = 2, m_1 = 0, m_2 = 1, \alpha = 100, \beta = 1` (where
  `2 < \alpha + \beta - 2 = 99` and the ratio equals `5051 / 100 > (2 e)^2`), recording that
  `n \ge \alpha + \beta - 2` is also indispensable in downstream main-text Beta specializations
  that omit this hypothesis.
-/

public section

namespace Papers.arxiv_2105_08478

/-! ### Folded Bernoulli weight ratio bounds -/

private lemma pow_mul_pow_le_of_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) {n m : ℕ}
    (hm : m ≤ n / 2) : u ^ (n - m) * v ^ m ≤ u ^ m * v ^ (n - m) := by
  have h_eq1 : u ^ (n - m) * v ^ m = (u ^ m * v ^ m) * u ^ (n - 2 * m) := by
    rw [mul_assoc, mul_comm (v ^ m) (u ^ (n - 2 * m)), ← mul_assoc, ← pow_add]; congr 2; omega
  have h_eq2 : u ^ m * v ^ (n - m) = (u ^ m * v ^ m) * v ^ (n - 2 * m) := by
    rw [mul_assoc, ← pow_add]; congr 2; omega
  have hv : 0 < v := lt_of_lt_of_le hu huv
  rw [h_eq1, h_eq2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le huv _) (by positivity)

private lemma bernoulliFoldedWeight_max_ratio {n m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n / 2)
    (hm₂ : m₂ ≤ n / 2) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    max (r ^ m₁ * (1 - r) ^ (n - m₁)) (r ^ (n - m₁) * (1 - r) ^ m₁) /
        max (r ^ m₂ * (1 - r) ^ (n - m₂)) (r ^ (n - m₂) * (1 - r) ^ m₂) =
      max (r / (1 - r)) ((1 - r) / r) ^ ((m₂ : ℤ) - m₁) := by
  set s : ℝ := 1 - r
  have hs0 : 0 < s := sub_pos.mpr hr1
  set a₁ := r ^ m₁ * s ^ (n - m₁)
  set b₁ := r ^ (n - m₁) * s ^ m₁
  set a₂ := r ^ m₂ * s ^ (n - m₂)
  set b₂ := r ^ (n - m₂) * s ^ m₂
  have hm₁_le : m₁ ≤ n := by omega
  have hm₂_le : m₂ ≤ n := by omega
  have hsub_eq : (((n - m₁ : ℕ) : ℤ) - (n - m₂ : ℕ)) = (m₂ : ℤ) - m₁ := by omega
  rcases le_or_gt r s with hrs | hsr
  · have ha1b1 : b₁ ≤ a₁ := pow_mul_pow_le_of_le hr0 hrs hm₁
    have ha2b2 : b₂ ≤ a₂ := pow_mul_pow_le_of_le hr0 hrs hm₂
    have hmax_rs : max (r / s) (s / r) = s / r :=
      max_eq_right (((div_le_one hs0).mpr hrs).trans ((one_le_div hr0).mpr hrs))
    rw [max_eq_left ha1b1, max_eq_left ha2b2, hmax_rs, div_zpow]
    have hr_pow : (r ^ m₁ : ℝ) / r ^ m₂ = (r ^ ((m₂ : ℤ) - m₁))⁻¹ := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hr0.ne', ← zpow_neg]; congr 1; omega
    have hs_pow : (s ^ (n - m₁) : ℝ) / s ^ (n - m₂) = s ^ ((m₂ : ℤ) - m₁) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hs0.ne', hsub_eq]
    calc
      a₁ / a₂ = (r ^ m₁ / r ^ m₂) * (s ^ (n - m₁) / s ^ (n - m₂)) := by simp only [a₁, a₂]; ring
      _ = (r ^ ((m₂ : ℤ) - m₁))⁻¹ * s ^ ((m₂ : ℤ) - m₁) := by rw [hr_pow, hs_pow]
      _ = s ^ ((m₂ : ℤ) - m₁) / r ^ ((m₂ : ℤ) - m₁) := by ring
  · have hb1a1 : a₁ ≤ b₁ := by
      simpa [a₁, b₁, mul_comm] using pow_mul_pow_le_of_le hs0 hsr.le hm₁
    have hb2a2 : a₂ ≤ b₂ := by
      simpa [a₂, b₂, mul_comm] using pow_mul_pow_le_of_le hs0 hsr.le hm₂
    have hmax_rs : max (r / s) (s / r) = r / s :=
      max_eq_left (((div_le_one hr0).mpr hsr.le).trans ((one_le_div hs0).mpr hsr.le))
    rw [max_eq_right hb1a1, max_eq_right hb2a2, hmax_rs, div_zpow]
    have hr_pow : (r ^ (n - m₁) : ℝ) / r ^ (n - m₂) = r ^ ((m₂ : ℤ) - m₁) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hr0.ne', hsub_eq]
    have hs_pow : (s ^ m₁ : ℝ) / s ^ m₂ = (s ^ ((m₂ : ℤ) - m₁))⁻¹ := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hs0.ne', ← zpow_neg]; congr 1; omega
    calc
      b₁ / b₂ = (r ^ (n - m₁) / r ^ (n - m₂)) * (s ^ m₁ / s ^ m₂) := by simp only [b₁, b₂]; ring
      _ = r ^ ((m₂ : ℤ) - m₁) * (s ^ ((m₂ : ℤ) - m₁))⁻¹ := by rw [hr_pow, hs_pow]
      _ = r ^ ((m₂ : ℤ) - m₁) / s ^ ((m₂ : ℤ) - m₁) := by ring

/-- Two-sided factor-`2` bound on the ratio of folded Bernoulli weights for `m₁, m₂ ≤ n / 2`
and `r ∈ (0, 1)`. -/
theorem bernoulliFoldedWeight_ratio_bounds {n m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n / 2) (hm₂ : m₂ ≤ n / 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 / 2 : ℝ) * max (r / (1 - r)) ((1 - r) / r) ^ ((m₂ : ℤ) - m₁) ≤
        (r ^ m₁ * (1 - r) ^ (n - m₁) + r ^ (n - m₁) * (1 - r) ^ m₁) /
          (r ^ m₂ * (1 - r) ^ (n - m₂) + r ^ (n - m₂) * (1 - r) ^ m₂) ∧
      (r ^ m₁ * (1 - r) ^ (n - m₁) + r ^ (n - m₁) * (1 - r) ^ m₁) /
          (r ^ m₂ * (1 - r) ^ (n - m₂) + r ^ (n - m₂) * (1 - r) ^ m₂) ≤
        2 * max (r / (1 - r)) ((1 - r) / r) ^ ((m₂ : ℤ) - m₁) := by
  have hs0 : 0 < 1 - r := sub_pos.mpr hr1
  set a₁ := r ^ m₁ * (1 - r) ^ (n - m₁)
  set b₁ := r ^ (n - m₁) * (1 - r) ^ m₁
  set a₂ := r ^ m₂ * (1 - r) ^ (n - m₂)
  set b₂ := r ^ (n - m₂) * (1 - r) ^ m₂
  have ha₁ : 0 < a₁ := by positivity
  have hb₁ : 0 < b₁ := by positivity
  have ha₂ : 0 < a₂ := by positivity
  have hb₂ : 0 < b₂ := by positivity
  have hmax2_pos : 0 < max a₂ b₂ := lt_max_of_lt_left ha₂
  have h_lower : max a₁ b₁ / (2 * max a₂ b₂) ≤ (a₁ + b₁) / (a₂ + b₂) :=
    div_le_div₀ (by positivity)
      (max_le (le_add_of_nonneg_right hb₁.le) (le_add_of_nonneg_left ha₁.le))
      (by positivity) (by linarith [le_max_left a₂ b₂, le_max_right a₂ b₂])
  have h_upper : (a₁ + b₁) / (a₂ + b₂) ≤ (2 * max a₁ b₁) / max a₂ b₂ :=
    div_le_div₀ (by positivity) (by linarith [le_max_left a₁ b₁, le_max_right a₁ b₁])
      hmax2_pos (max_le (le_add_of_nonneg_right hb₂.le) (le_add_of_nonneg_left ha₂.le))
  have hmax_eq : max a₁ b₁ / max a₂ b₂ =
      max (r / (1 - r)) ((1 - r) / r) ^ ((m₂ : ℤ) - m₁) :=
    bernoulliFoldedWeight_max_ratio hm₁ hm₂ hr0 hr1
  refine ⟨?_, ?_⟩
  · exact (show (1 / 2 : ℝ) * max (r / (1 - r)) ((1 - r) / r) ^ ((m₂ : ℤ) - m₁) =
        max a₁ b₁ / (2 * max a₂ b₂) by rw [← hmax_eq]; ring).le.trans h_lower
  · exact h_upper.trans (show (2 * max a₁ b₁) / max a₂ b₂ =
        2 * max (r / (1 - r)) ((1 - r) / r) ^ ((m₂ : ℤ) - m₁) by rw [← hmax_eq]; ring).le

/-! ### Beta function integral estimates and repaired `(2 e)^n` ratio bound -/

private lemma beta_eq_real_integral {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ProbabilityTheory.beta x y = ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [ProbabilityTheory.beta_eq_betaIntegralReal x y hx0 hy0, Complex.betaIntegral,
    intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    ← RCLike.re_to_complex, ← integral_re]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    simp_rw [RCLike.re_to_complex, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow ht1,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  · have hconv := Complex.betaIntegral_convergent (u := (x : ℂ)) (v := (y : ℂ))
      (by simpa) (by simpa)
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hconv

private lemma beta_continuousOn_integrand {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousOn (fun t : ℝ ↦ t ^ a * (1 - t) ^ b) (Set.Icc 0 1) :=
  (continuousOn_of_forall_continuousAt fun t _ ↦
    Real.continuousAt_rpow_const t a (Or.inr ha)).mul
    (continuousOn_of_forall_continuousAt fun t _ ↦
      (Real.continuousAt_rpow_const (1 - t) b (Or.inr hb)).comp
        (continuous_const.sub continuous_id).continuousAt)

private lemma beta_le_one_div_add_sub_one {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ProbabilityTheory.beta x y ≤ 1 / (x + y - 1) := by
  rw [beta_eq_real_integral hx hy]
  set a : ℝ := x - 1
  set b : ℝ := y - 1
  have ha : 0 ≤ a := sub_nonneg.mpr hx
  have hb : 0 ≤ b := sub_nonneg.mpr hy
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hxy : x + y - 1 = 1 := by linarith [show x - 1 = 0 from ha0, show y - 1 = 0 from hb0]
    rw [ha0, hb0, hxy]; simp
  · have h_lhs_int : IntervalIntegrable (fun t : ℝ ↦ t ^ a * (1 - t) ^ b)
        MeasureTheory.volume 0 1 :=
      (beta_continuousOn_integrand ha hb).intervalIntegrable_of_Icc zero_le_one
    have h_r1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a + b)) MeasureTheory.volume 0 1 :=
      (continuousOn_of_forall_continuousAt fun t _ ↦
        Real.continuousAt_rpow_const t (a + b) (Or.inr hab_pos.le)).intervalIntegrable_of_Icc
        zero_le_one
    have h_r2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (a + b)) MeasureTheory.volume 0 1 :=
      (continuousOn_of_forall_continuousAt fun t _ ↦
        (Real.continuousAt_rpow_const (1 - t) (a + b) (Or.inr hab_pos.le)).comp
          (continuous_const.sub continuous_id).continuousAt).intervalIntegrable_of_Icc
        zero_le_one
    set w₁ : ℝ := a / (a + b)
    set w₂ : ℝ := b / (a + b)
    have hw₁ : 0 ≤ w₁ := div_nonneg ha hab_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg hb hab_pos.le
    have hw : w₁ + w₂ = 1 := by simp only [w₁, w₂]; field_simp [hab_pos.ne']
    have h_rhs_int : IntervalIntegrable (fun t : ℝ ↦ w₁ * t ^ (a + b) + w₂ * (1 - t) ^ (a + b))
        MeasureTheory.volume 0 1 :=
      (h_r1.const_mul w₁).add (h_r2.const_mul w₂)
    have h_pw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        t ^ a * (1 - t) ^ b ≤ w₁ * t ^ (a + b) + w₂ * (1 - t) ^ (a + b) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have h1 : t ^ a = (t ^ (a + b)) ^ w₁ := by
        rw [← Real.rpow_mul ht0]; congr 1; simp only [w₁]; field_simp [hab_pos.ne']
      have h2 : (1 - t) ^ b = ((1 - t) ^ (a + b)) ^ w₂ := by
        rw [← Real.rpow_mul ht1]; congr 1; simp only [w₂]; field_simp [hab_pos.ne']
      rw [h1, h2]
      exact Real.geom_mean_le_arith_mean2_weighted hw₁ hw₂
        (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg ht1 _) hw
    have h_mono := intervalIntegral.integral_mono_on zero_le_one h_lhs_int h_rhs_int h_pw
    have hi1 : ∫ t in (0 : ℝ)..1, t ^ (a + b) = 1 / (a + b + 1) := by
      rw [integral_rpow (Or.inl (by linarith)),
        Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    have hi2 : ∫ t in (0 : ℝ)..1, (1 - t) ^ (a + b) = 1 / (a + b + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ (a + b)) 1]; simpa using hi1
    have h_eval : ∫ t in (0 : ℝ)..1, (w₁ * t ^ (a + b) + w₂ * (1 - t) ^ (a + b)) =
        1 / (x + y - 1) := by
      rw [intervalIntegral.integral_add (h_r1.const_mul w₁) (h_r2.const_mul w₂),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hi1, hi2,
        ← add_mul, hw, one_mul]
      congr 1; ring
    linarith

private lemma beta_symm_half_le_beta {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ProbabilityTheory.beta ((x + y) / 2) ((x + y) / 2) ≤ ProbabilityTheory.beta x y := by
  have hz : 1 ≤ (x + y) / 2 := by linarith
  rw [beta_eq_real_integral hz hz, beta_eq_real_integral hx hy]
  set p : ℝ := (x - 1) / 2
  set q : ℝ := (y - 1) / 2
  have hp : 0 ≤ p := by simp only [p]; linarith
  have hq : 0 ≤ q := by simp only [q]; linarith
  let f : ℝ → ℝ := fun t ↦ t ^ p * (1 - t) ^ q
  let g : ℝ → ℝ := fun t ↦ t ^ q * (1 - t) ^ p
  have hf_int : IntervalIntegrable (fun t ↦ f t ^ 2) MeasureTheory.volume 0 1 :=
    ((beta_continuousOn_integrand hp hq).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg_int : IntervalIntegrable (fun t ↦ g t ^ 2) MeasureTheory.volume 0 1 :=
    ((beta_continuousOn_integrand hq hp).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg_int : IntervalIntegrable (fun t ↦ 2 * (f t * g t)) MeasureTheory.volume 0 1 :=
    ((beta_continuousOn_integrand hp hq).mul (beta_continuousOn_integrand hq hp)).const_mul 2
      |>.intervalIntegrable_of_Icc zero_le_one
  have h_pw : ∀ t ∈ Set.Icc (0 : ℝ) 1, 2 * (f t * g t) ≤ f t ^ 2 + g t ^ 2 := fun t _ ↦ by
    nlinarith [sq_nonneg (f t - g t)]
  have h_mono := intervalIntegral.integral_mono_on zero_le_one hfg_int (hf_int.add hg_int) h_pw
  have hfg_eq : ∫ t in (0 : ℝ)..1, f t * g t =
      ∫ t in (0 : ℝ)..1, t ^ ((x + y) / 2 - 1) * (1 - t) ^ ((x + y) / 2 - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have h_exp : p + q = (x + y) / 2 - 1 := by simp only [p, q]; ring
    simp only [f, g]
    calc
      (t ^ p * (1 - t) ^ q) * (t ^ q * (1 - t) ^ p)
          = (t ^ p * t ^ q) * ((1 - t) ^ q * (1 - t) ^ p) := by ring
      _ = t ^ (p + q) * (1 - t) ^ (q + p) := by
        rw [← Real.rpow_add ht.1, ← Real.rpow_add (sub_pos.mpr ht.2)]
      _ = t ^ ((x + y) / 2 - 1) * (1 - t) ^ ((x + y) / 2 - 1) := by rw [add_comm q p, h_exp]
  have hf2_eq : ∫ t in (0 : ℝ)..1, f t ^ 2 =
      ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    simp only [f, mul_pow]
    rw [← Real.rpow_natCast (t ^ p) 2, ← Real.rpow_natCast ((1 - t) ^ q) 2,
      ← Real.rpow_mul ht.1.le, ← Real.rpow_mul (sub_nonneg.mpr ht.2),
      show p * (2 : ℕ) = x - 1 by simp only [p]; ring,
      show q * (2 : ℕ) = y - 1 by simp only [q]; ring]
  have hg2_eq : ∫ t in (0 : ℝ)..1, g t ^ 2 =
      ∫ t in (0 : ℝ)..1, t ^ (x - 1) * (1 - t) ^ (y - 1) := by
    have hg_step : ∫ t in (0 : ℝ)..1, g t ^ 2 =
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (x - 1) * t ^ (y - 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      simp only [g, mul_pow]
      rw [← Real.rpow_natCast (t ^ q) 2, ← Real.rpow_natCast ((1 - t) ^ p) 2,
        ← Real.rpow_mul ht.1.le, ← Real.rpow_mul (sub_nonneg.mpr ht.2),
        show p * (2 : ℕ) = x - 1 by simp only [p]; ring,
        show q * (2 : ℕ) = y - 1 by simp only [q]; ring, mul_comm]
    have h_comp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ (y - 1)) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_sub_cancel, sub_self, sub_zero] at h_comp
    rw [hg_step, ← h_comp]
  rw [intervalIntegral.integral_add hf_int hg_int, intervalIntegral.integral_const_mul,
    hfg_eq, hf2_eq, hg2_eq] at h_mono
  linarith

private lemma beta_ge_two_rpow_div {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2 ^ (3 - (x + y)) / (x + y) ≤ ProbabilityTheory.beta x y := by
  refine le_trans ?_ (beta_symm_half_le_beta hx hy)
  have hz : 1 ≤ (x + y) / 2 := by linarith
  rw [beta_eq_real_integral hz hz]
  set p : ℝ := (x + y) / 2 - 1
  have hp : 0 ≤ p := by simp only [p]; linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p * (1 - t) ^ p) (Set.Icc 0 1) :=
    beta_continuousOn_integrand hp hp
  have hint01 : IntervalIntegrable (fun t : ℝ ↦ t ^ p * (1 - t) ^ p)
      MeasureTheory.volume 0 (1 / 2) :=
    hcont.mono (Set.Icc_subset_Icc_right (by norm_num)) |>.intervalIntegrable_of_Icc (by norm_num)
  have hint12 : IntervalIntegrable (fun t : ℝ ↦ t ^ p * (1 - t) ^ p)
      MeasureTheory.volume (1 / 2) 1 :=
    hcont.mono (Set.Icc_subset_Icc_left (by norm_num)) |>.intervalIntegrable_of_Icc (by norm_num)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
  have hsymm : ∫ t in (0 : ℝ)..(1 / 2), t ^ p * (1 - t) ^ p =
      ∫ t in (1 / 2 : ℝ)..1, t ^ p * (1 - t) ^ p := by
    have h_comp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ t ^ p * (1 - t) ^ p) (a := (0 : ℝ)) (b := 1 / 2) 1
    rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h_comp
    rw [← h_comp]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t _; rw [sub_sub_cancel, mul_comm]
  have h_sub : ∫ t in (1 / 2 : ℝ)..1, t ^ p * (1 - t) ^ p =
      (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, ((1 - u ^ 2) / 4) ^ p := by
    have hmul := intervalIntegral.integral_comp_mul_add
      (fun t : ℝ ↦ t ^ p * (1 - t) ^ p) (a := (0 : ℝ)) (b := 1)
      (c := (1 / 2 : ℝ)) (by norm_num) (1 / 2)
    rw [show (1 / 2 : ℝ) * 0 + 1 / 2 = 1 / 2 by norm_num,
      show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, smul_eq_mul,
      show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hmul
    have heq : ∫ u in (0 : ℝ)..1, (1 / 2 * u + 1 / 2) ^ p * (1 - (1 / 2 * u + 1 / 2)) ^ p =
        ∫ u in (0 : ℝ)..1, ((1 - u ^ 2) / 4) ^ p := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      rw [show 1 / 2 * u + 1 / 2 = (1 + u) / 2 by ring,
        show 1 - (1 + u) / 2 = (1 - u) / 2 by ring,
        ← Real.mul_rpow (by linarith [hu.1]) (by linarith [hu.2]),
        show (1 + u) / 2 * ((1 - u) / 2) = (1 - u ^ 2) / 4 by ring]
    rw [← heq]; linarith
  have h_low_int : IntervalIntegrable (fun u : ℝ ↦ (4 : ℝ) ^ (-p) * (1 - u) ^ p)
      MeasureTheory.volume 0 1 :=
    ((continuousOn_of_forall_continuousAt fun u _ ↦
      (Real.continuousAt_rpow_const (1 - u) p (Or.inr hp)).comp
        (continuous_const.sub continuous_id).continuousAt).intervalIntegrable_of_Icc
        zero_le_one).const_mul _
  have h_hi_int : IntervalIntegrable (fun u : ℝ ↦ ((1 - u ^ 2) / 4) ^ p)
      MeasureTheory.volume 0 1 :=
    (((continuous_const.sub (continuous_pow 2)).div_const 4).rpow_const
      (fun _ ↦ Or.inr hp)).continuousOn.intervalIntegrable_of_Icc zero_le_one
  have h_pw : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (4 : ℝ) ^ (-p) * (1 - u) ^ p ≤ ((1 - u ^ 2) / 4) ^ p := by
    intro u hu
    have hu_sub : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    rw [show (4 : ℝ) ^ (-p) * (1 - u) ^ p = ((1 - u) / 4) ^ p by
      rw [div_eq_inv_mul, Real.mul_rpow (by positivity) hu_sub,
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [hu.1, hu.2]) hp
  have h_mono := intervalIntegral.integral_mono_on zero_le_one h_low_int h_hi_int h_pw
  have h_eval : ∫ u in (0 : ℝ)..1, (4 : ℝ) ^ (-p) * (1 - u) ^ p = (4 : ℝ) ^ (-p) / (p + 1) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ p) 1]
    simp only [sub_zero, sub_self]
    rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by linarith), sub_zero]; ring
  have h_pow_eq : (4 : ℝ) ^ (-p) / (p + 1) = 2 ^ (3 - (x + y)) / (x + y) := by
    have h4 : (4 : ℝ) ^ (-p) = (2 : ℝ) ^ (2 - (x + y)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by positivity)]
      congr 1; simp only [p]; ring
    have hp1 : p + 1 = (x + y) / 2 := by simp only [p]; ring
    have h23 : (2 : ℝ) ^ (3 - (x + y)) = 2 * (2 : ℝ) ^ (2 - (x + y)) := by
      rw [show 3 - (x + y) = 1 + (2 - (x + y)) by ring, Real.rpow_add (by positivity),
        Real.rpow_one]
    have hxy_pos : 0 < x + y := by linarith
    rw [h4, hp1, h23]; field_simp
  rw [← hsplit, hsymm, h_sub]
  linarith

private lemma beta_folded_sum_bounds {n m : ℕ} (hm : m ≤ n) {α β : ℝ} (hα : 1 ≤ α)
    (hβ : 1 ≤ β) :
    2 * (2 ^ (3 - ((n : ℝ) + α + β)) / ((n : ℝ) + α + β)) ≤
        ProbabilityTheory.beta (m + α) ((n - m : ℕ) + β) +
          ProbabilityTheory.beta ((n - m : ℕ) + α) (m + β) ∧
      ProbabilityTheory.beta (m + α) ((n - m : ℕ) + β) +
          ProbabilityTheory.beta ((n - m : ℕ) + α) (m + β) ≤
        2 * (1 / ((n : ℝ) + α + β - 1)) := by
  have hs1 : (m : ℝ) + α + (((n - m : ℕ) : ℝ) + β) = (n : ℝ) + α + β := by
    rw [Nat.cast_sub hm]; ring
  have hs2 : ((n - m : ℕ) : ℝ) + α + ((m : ℝ) + β) = (n : ℝ) + α + β := by
    rw [Nat.cast_sub hm]; ring
  have hx1 : 1 ≤ (m : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hy1 : 1 ≤ ((n - m : ℕ) : ℝ) + β := by linarith [Nat.cast_nonneg (α := ℝ) (n - m)]
  have hx2 : 1 ≤ ((n - m : ℕ) : ℝ) + α := by linarith [Nat.cast_nonneg (α := ℝ) (n - m)]
  have hy2 : 1 ≤ (m : ℝ) + β := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hl1 := beta_ge_two_rpow_div hx1 hy1
  have hl2 := beta_ge_two_rpow_div hx2 hy2
  have hu1 := beta_le_one_div_add_sub_one hx1 hy1
  have hu2 := beta_le_one_div_add_sub_one hx2 hy2
  rw [hs1] at hl1 hu1
  rw [hs2] at hl2 hu2
  exact ⟨by linarith, by linarith⟩

/-- Repaired Beta-folded weight ratio bound: for `1 ≤ α`, `1 ≤ β`, `α + β - 2 ≤ n`, and
`m₁, m₂ ≤ n / 2`, the ratio of folded Beta weights is at most `(2 * exp 1) ^ n`. -/
theorem betaFoldedRatio_le_two_mul_exp_pow {n m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n / 2) (hm₂ : m₂ ≤ n / 2)
    {α β : ℝ} (hα : 1 ≤ α) (hβ : 1 ≤ β) (hn : α + β - 2 ≤ n) :
    (ProbabilityTheory.beta (m₁ + α) ((n - m₁ : ℕ) + β) +
        ProbabilityTheory.beta ((n - m₁ : ℕ) + α) (m₁ + β)) /
      (ProbabilityTheory.beta (m₂ + α) ((n - m₂ : ℕ) + β) +
        ProbabilityTheory.beta ((n - m₂ : ℕ) + α) (m₂ + β)) ≤
      (2 * Real.exp 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hm1_zero : m₁ = 0 := by omega
    have hm2_zero : m₂ = 0 := by omega
    subst hm1_zero hm2_zero
    have hden_pos : 0 < ProbabilityTheory.beta (0 + α) ((0 - 0 : ℕ) + β) +
        ProbabilityTheory.beta ((0 - 0 : ℕ) + α) (0 + β) :=
      add_pos (ProbabilityTheory.beta_pos (by linarith) (by linarith))
        (ProbabilityTheory.beta_pos (by linarith) (by linarith))
    simp only [Nat.cast_zero] at hden_pos ⊢
    rw [div_self hden_pos.ne', pow_zero]
  set S : ℝ := n + α + β
  have hS_ge : 3 ≤ S := by
    have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    simp only [S]; linarith
  have hS_le : S ≤ 2 * n + 2 := by simp only [S]; linarith
  have hnum := (beta_folded_sum_bounds (show m₁ ≤ n by omega) hα hβ).2
  have hden := (beta_folded_sum_bounds (show m₂ ≤ n by omega) hα hβ).1
  have hS1_pos : 0 < S - 1 := by linarith
  have hden_pos : 0 < 2 * (2 ^ (3 - S) / S) := by positivity
  have h_ratio :
      (ProbabilityTheory.beta (m₁ + α) ((n - m₁ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₁ : ℕ) + α) (m₁ + β)) /
        (ProbabilityTheory.beta (m₂ + α) ((n - m₂ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₂ : ℕ) + α) (m₂ + β)) ≤
        (S / (S - 1)) * 2 ^ (S - 3) := by
    have h1 := div_le_div₀ (by positivity) hnum hden_pos hden
    have h2 : (2 * (1 / (S - 1))) / (2 * (2 ^ (3 - S) / S)) = (S / (S - 1)) * 2 ^ (S - 3) := by
      rw [show (2 ^ (3 - S) : ℝ) = (2 ^ (S - 3) : ℝ)⁻¹ by
        rw [← Real.rpow_neg (by positivity)]; ring_nf]
      field_simp
    linarith
  have hS_ratio : S / (S - 1) ≤ 3 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hpow2 : (2 : ℝ) ^ (S - 3) ≤ (4 : ℝ) ^ n / 2 := by
    have hmono : (2 : ℝ) ^ (S - 3) ≤ (2 : ℝ) ^ (2 * (n : ℝ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h_eq : (2 : ℝ) ^ (2 * (n : ℝ) - 1) = (4 : ℝ) ^ n / 2 := by
      rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_mul (by positivity)]; norm_num
    linarith
  have h_prod : (S / (S - 1)) * 2 ^ (S - 3) ≤ (4 : ℝ) ^ n := by
    have h1 := mul_le_mul hS_ratio hpow2 (by positivity) (by norm_num)
    linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ n by positivity]
  have h4e : (4 : ℝ) ^ n ≤ (2 * Real.exp 1) ^ n :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n
  linarith

private lemma beta_eq_add_div_mul_beta_add_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ProbabilityTheory.beta x y = ((x + y) / x) * ProbabilityTheory.beta (x + 1) y := by
  have hxy : 0 < x + y := add_pos hx hy
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta,
    show x + 1 + y = (x + y) + 1 by ring,
    Real.Gamma_add_one hx.ne', Real.Gamma_add_one hxy.ne']
  have hGx : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hGy : Real.Gamma y ≠ 0 := (Real.Gamma_pos_of_pos hy).ne'
  have hGxy : Real.Gamma (x + y) ≠ 0 := (Real.Gamma_pos_of_pos hxy).ne'
  field_simp

private lemma beta_comm (x y : ℝ) :
    ProbabilityTheory.beta x y = ProbabilityTheory.beta y x := by
  simp only [ProbabilityTheory.beta, mul_comm, add_comm]

private lemma beta_le_of_add_ge_two {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : 2 ≤ x + y) :
    ProbabilityTheory.beta x y ≤ max (1 / x) (max (1 / y) 1) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · rcases le_or_gt 1 y with hy1 | hy1
    · have h1 := beta_le_one_div_add_sub_one hx1 hy1
      have h2 : 1 / (x + y - 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
      exact h1.trans (h2.trans (le_trans (le_max_right _ _) (le_max_right _ _)))
    · rw [beta_comm, beta_eq_add_div_mul_beta_add_one hy hx]
      have hy1' : 1 ≤ y + 1 := by linarith
      have h1 := beta_le_one_div_add_sub_one hy1' hx1
      rw [show y + 1 + x - 1 = y + x by ring] at h1
      have hmul : ((y + x) / y) * ProbabilityTheory.beta (y + 1) x ≤
          ((y + x) / y) * (1 / (y + x)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      have hEq : ((y + x) / y) * (1 / (y + x)) = 1 / y := by
        have hyx_ne : y + x ≠ 0 := by linarith
        field_simp
      exact (hmul.trans_eq hEq).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · have hy1 : 1 ≤ y := by linarith
    rw [beta_eq_add_div_mul_beta_add_one hx hy]
    have hx1' : 1 ≤ x + 1 := by linarith
    have h1 := beta_le_one_div_add_sub_one hx1' hy1
    rw [show x + 1 + y - 1 = x + y by ring] at h1
    have hmul : ((x + y) / x) * ProbabilityTheory.beta (x + 1) y ≤
        ((x + y) / x) * (1 / (x + y)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hEq : ((x + y) / x) * (1 / (x + y)) = 1 / x := by
      have hxy_ne : x + y ≠ 0 := by linarith
      field_simp
    exact (hmul.trans_eq hEq).trans (le_max_left _ _)

private lemma beta_term_le_const {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    ProbabilityTheory.beta (m + α) ((n - m : ℕ) + β) ≤ max (1 / α) (max (1 / β) 1) := by
  have hx : 0 < (m : ℝ) + α := by positivity
  have hy : 0 < ((n - m : ℕ) : ℝ) + β := by positivity
  have hsum : 2 ≤ (m : ℝ) + α + (((n - m : ℕ) : ℝ) + β) := by
    have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub hm]; linarith
  have hle := beta_le_of_add_ge_two hx hy hsum
  refine hle.trans (max_le ?_ (max_le ?_ (le_trans (le_max_right _ _) (le_max_right _ _))))
  · have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hdiv : 1 / ((m : ℝ) + α) ≤ 1 / α := one_div_le_one_div_of_le hα (by linarith)
    exact hdiv.trans (le_max_left _ _)
  · have hnm_nonneg : (0 : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_nonneg (n - m)
    have hdiv : 1 / (((n - m : ℕ) : ℝ) + β) ≤ 1 / β := one_div_le_one_div_of_le hβ (by linarith)
    exact hdiv.trans (le_trans (le_max_left _ _) (le_max_right _ _))

private lemma beta_ge_two_rpow_div_four_mul_of_lt_one {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hy : 1 ≤ y) :
    2 ^ (3 - (x + y)) / (4 * (x + y)) ≤ ProbabilityTheory.beta x y := by
  set S : ℝ := x + y
  have hS_pos : 0 < S := by linarith
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  rw [beta_eq_add_div_mul_beta_add_one hx hy0]
  have h1 := beta_ge_two_rpow_div (show 1 ≤ x + 1 by linarith) hy
  rw [show x + 1 + y = S + 1 by simp only [S]; ring] at h1
  have hS_le : S ≤ (x + y) / x := le_div_self hS_pos.le hx hx1
  have hmul : S * (2 ^ (3 - (S + 1)) / (S + 1)) ≤
      ((x + y) / x) * ProbabilityTheory.beta (x + 1) y :=
    mul_le_mul hS_le h1 (by positivity) (by positivity)
  have h2pow : (2 : ℝ) ^ (3 - (S + 1)) = 2 ^ (3 - S) / 2 := by
    rw [show 3 - (S + 1) = (3 - S) - 1 by ring, Real.rpow_sub (by positivity), Real.rpow_one]
  have hfrac : 2 ^ (3 - S) / (4 * S) ≤ S * (2 ^ (3 - (S + 1)) / (S + 1)) := by
    rw [h2pow]
    rw [show S * (2 ^ (3 - S) / 2 / (S + 1)) = 2 ^ (3 - S) * (S / (2 * (S + 1))) by field_simp,
      show 2 ^ (3 - S) / (4 * S) = 2 ^ (3 - S) * (1 / (4 * S)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact hfrac.trans hmul

private lemma beta_ge_two_rpow_div_four_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hxy : 3 ≤ x + y) :
    2 ^ (3 - (x + y)) / (4 * (x + y)) ≤ ProbabilityTheory.beta x y := by
  rcases le_or_gt 1 x with hx1 | hx1
  · rcases le_or_gt 1 y with hy1 | hy1
    · have hS_pos : 0 < x + y := by linarith
      have h1 := beta_ge_two_rpow_div hx1 hy1
      have h2 : 2 ^ (3 - (x + y)) / (4 * (x + y)) ≤ 2 ^ (3 - (x + y)) / (x + y) :=
        div_le_div_of_nonneg_left (by positivity) hS_pos (by linarith)
      exact h2.trans h1
    · rw [beta_comm, add_comm x y]
      exact beta_ge_two_rpow_div_four_mul_of_lt_one hy hy1.le hx1
  · have hy1 : 1 ≤ y := by linarith
    exact beta_ge_two_rpow_div_four_mul_of_lt_one hx hx1.le hy1

/-- Asymptotic Beta-folded weight ratio bound: for all fixed `α > 0` and `β > 0`, the ratio of
folded Beta weights for `m₁, m₂ ≤ n / 2` is eventually at most `(2 * exp 1) ^ n` as `n → ∞`. -/
theorem eventually_betaFoldedRatio_le_two_mul_exp_pow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ m₁ m₂ : ℕ, m₁ ≤ n / 2 → m₂ ≤ n / 2 →
      (ProbabilityTheory.beta (m₁ + α) ((n - m₁ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₁ : ℕ) + α) (m₁ + β)) /
        (ProbabilityTheory.beta (m₂ + α) ((n - m₂ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₂ : ℕ) + α) (m₂ + β)) ≤
        (2 * Real.exp 1) ^ n := by
  set C : ℝ := max (1 / α) (max (1 / β) 1)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  set K : ℝ := 4 * C * (2 : ℝ) ^ (α + β - 3)
  have hK_pos : 0 < K := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (3 : ℝ) (4 * K * (1 + α + β)))
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  have hn_real : max (3 : ℝ) (4 * K * (1 + α + β)) < (n : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hn3 : 3 ≤ n := by
    have : (3 : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn_real
    exact_mod_cast this.le
  have hn2 : 2 ≤ n := by omega
  have hm1_le : m₁ ≤ n := by omega
  have hm2_le : m₂ ≤ n := by omega
  set S : ℝ := (n : ℝ) + α + β
  have hS_ge : 3 ≤ S := by
    have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    simp only [S]; linarith
  have hnum1 := beta_term_le_const hn2 hm1_le hα hβ
  have hnum2 := beta_term_le_const hn2 (Nat.sub_le n m₁) hα hβ
  rw [Nat.sub_sub_self hm1_le] at hnum2
  have hnum :
      ProbabilityTheory.beta (m₁ + α) ((n - m₁ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₁ : ℕ) + α) (m₁ + β) ≤
        2 * C := by linarith
  have hs1 : (m₂ : ℝ) + α + (((n - m₂ : ℕ) : ℝ) + β) = S := by
    rw [Nat.cast_sub hm2_le]; simp only [S]; ring
  have hs2 : ((n - m₂ : ℕ) : ℝ) + α + ((m₂ : ℝ) + β) = S := by
    rw [Nat.cast_sub hm2_le]; simp only [S]; ring
  have hden1 := beta_ge_two_rpow_div_four_mul (x := (m₂ : ℝ) + α) (y := ((n - m₂ : ℕ) : ℝ) + β)
    (by positivity) (by positivity) (by rw [hs1]; exact hS_ge)
  have hden2 := beta_ge_two_rpow_div_four_mul (x := ((n - m₂ : ℕ) : ℝ) + α) (y := (m₂ : ℝ) + β)
    (by positivity) (by positivity) (by rw [hs2]; exact hS_ge)
  rw [hs1] at hden1
  rw [hs2] at hden2
  have hden :
      2 * (2 ^ (3 - S) / (4 * S)) ≤
        ProbabilityTheory.beta (m₂ + α) ((n - m₂ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₂ : ℕ) + α) (m₂ + β) := by linarith
  have hden_pos : 0 < 2 * (2 ^ (3 - S) / (4 * S)) := by positivity
  have hratio :
      (ProbabilityTheory.beta (m₁ + α) ((n - m₁ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₁ : ℕ) + α) (m₁ + β)) /
        (ProbabilityTheory.beta (m₂ + α) ((n - m₂ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₂ : ℕ) + α) (m₂ + β)) ≤
        K * S * (2 : ℝ) ^ n := by
    have h1 := div_le_div₀ (by positivity) hnum hden_pos hden
    have h2 : (2 * C) / (2 * (2 ^ (3 - S) / (4 * S))) = K * S * (2 : ℝ) ^ n := by
      have hpow : (2 : ℝ) ^ (3 - S) = ((2 : ℝ) ^ (α + β - 3) * (2 : ℝ) ^ n)⁻¹ := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by positivity),
          ← Real.rpow_neg (by positivity)]
        congr 1; simp only [S]; ring
      rw [hpow]
      have hS_ne : S ≠ 0 := by linarith
      have h2_ne : (2 : ℝ) ^ (α + β - 3) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have h2n_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      simp only [K]
      field_simp
    linarith
  have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hS_le : S ≤ (1 + α + β) * (n : ℝ) := by
    have hαβ_pos : 0 < α + β := add_pos hα hβ
    have h1 : α + β ≤ (α + β) * (n : ℝ) := le_mul_of_one_le_right hαβ_pos.le hn_ge_one
    simp only [S]; linarith
  have hn_big : 4 * K * (1 + α + β) ≤ (n : ℝ) := (lt_of_le_of_lt (le_max_right _ _) hn_real).le
  have hKS_le : K * S ≤ (n : ℝ) ^ 2 / 4 := by
    have h1 : K * S ≤ K * ((1 + α + β) * (n : ℝ)) := mul_le_mul_of_nonneg_left hS_le hK_pos.le
    have h2 : K * ((1 + α + β) * (n : ℝ)) ≤ ((n : ℝ) / 4) * (n : ℝ) := by nlinarith
    linarith
  have hexp_sq : (n : ℝ) ^ 2 / 4 ≤ Real.exp (n : ℝ) := by
    have h1 : 1 + (n : ℝ) / 2 ≤ Real.exp ((n : ℝ) / 2) := by
      linarith [Real.add_one_le_exp ((n : ℝ) / 2)]
    have h2 : (1 + (n : ℝ) / 2) ^ 2 ≤ Real.exp ((n : ℝ) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : Real.exp ((n : ℝ) / 2) ^ 2 = Real.exp (n : ℝ) := by
      rw [sq, ← Real.exp_add, add_halves]
    nlinarith
  have hKS_exp : K * S ≤ Real.exp (n : ℝ) := hKS_le.trans hexp_sq
  have hmul_exp : K * S * (2 : ℝ) ^ n ≤ (2 * Real.exp 1) ^ n := by
    have h_eq : (2 * Real.exp 1) ^ n = Real.exp (n : ℝ) * (2 : ℝ) ^ n := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]
    rw [h_eq]
    exact mul_le_mul_of_nonneg_right hKS_exp (by positivity)
  exact hratio.trans hmul_exp

/-! ### Closed-form `n = 2` Beta-folded ratios and sharpness counterexamples -/

private lemma gamma_one_two_add {a : ℝ} (ha : 0 < a) :
    Real.Gamma (1 + a) = a * Real.Gamma a ∧
      Real.Gamma (2 + a) = (a + 1) * a * Real.Gamma a := by
  have hG1 : Real.Gamma (1 + a) = a * Real.Gamma a := by
    rw [add_comm 1 a]; exact Real.Gamma_add_one ha.ne'
  refine ⟨hG1, ?_⟩
  rw [show (2 : ℝ) + a = (a + 1) + 1 by ring, Real.Gamma_add_one (by positivity),
    add_comm a 1, hG1]
  ring

/-- Closed-form `n = 2` symmetric Beta-folded ratio: at `n = 2`, `m₁ = 0`, `m₂ = 1`, and
`α = β = a > 0`, the ratio of folded Beta weights equals `(a + 1) / a`. -/
theorem betaFoldedRatio_two_symm {a : ℝ} (ha : 0 < a) :
    (ProbabilityTheory.beta (0 + a) (((2 - 0 : ℕ) : ℝ) + a) +
        ProbabilityTheory.beta (((2 - 0 : ℕ) : ℝ) + a) (0 + a)) /
      (ProbabilityTheory.beta (1 + a) (((2 - 1 : ℕ) : ℝ) + a) +
        ProbabilityTheory.beta (((2 - 1 : ℕ) : ℝ) + a) (1 + a)) =
      (a + 1) / a := by
  obtain ⟨hG1, hG2⟩ := gamma_one_two_add ha
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hG2a_ne : Real.Gamma (2 + 2 * a) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  simp only [ProbabilityTheory.beta, Nat.sub_zero, Nat.reduceSub, zero_add, Nat.cast_one,
    Nat.cast_ofNat]
  rw [hG1, hG2, show a + (2 + a) = 2 + 2 * a by ring,
    show 2 + a + a = 2 + 2 * a by ring, show 1 + a + (1 + a) = 2 + 2 * a by ring]
  field_simp

/-- Closed-form `n = 2` Beta-folded ratio at `β = 1`: for `n = 2`, `m₁ = 0`, `m₂ = 1`,
`α = a > 0`, and `β = 1`, the ratio of folded Beta weights equals `1 / a + (a + 1) / 2`. -/
theorem betaFoldedRatio_two_beta_one {a : ℝ} (ha : 0 < a) :
    (ProbabilityTheory.beta (0 + a) (((2 - 0 : ℕ) : ℝ) + 1) +
        ProbabilityTheory.beta (((2 - 0 : ℕ) : ℝ) + a) (0 + 1)) /
      (ProbabilityTheory.beta (1 + a) (((2 - 1 : ℕ) : ℝ) + 1) +
        ProbabilityTheory.beta (((2 - 1 : ℕ) : ℝ) + a) (1 + 1)) =
      1 / a + (a + 1) / 2 := by
  obtain ⟨hG1, hG2⟩ := gamma_one_two_add ha
  have hGa_ne : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGa3_ne : Real.Gamma (a + 3) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have ha_ne : a ≠ 0 := ha.ne'
  have hGamma2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have hGamma3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, hGamma2, mul_one]
  simp only [ProbabilityTheory.beta, Nat.sub_zero, Nat.reduceSub, zero_add, Nat.cast_one,
    Nat.cast_ofNat]
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num,
    Real.Gamma_one, hGamma2, hGamma3, hG1, hG2,
    show 2 + a + 1 = a + 3 by ring, show 1 + a + 2 = a + 3 by ring]
  field_simp; ring

private lemma two_mul_exp_one_sq_lt_36 : (2 * Real.exp 1) ^ 2 < 36 := by
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos (1 : ℝ)]

/-- Counterexample showing the Beta-folded weight ratio bound `(2 e) ^ n` fails when
`0 < α, β < 1` even under `α + β - 2 ≤ n`: at `n = 2`, `m₁ = 0`, `m₂ = 1`, `α = β = 1 / 100`,
the ratio equals `101 > (2 e) ^ 2`. -/
theorem betaFoldedRatio_counterexample_of_lt_one :
    ∃ (n m₁ m₂ : ℕ) (α β : ℝ),
      2 ≤ n ∧ m₁ ≤ n / 2 ∧ m₂ ≤ n / 2 ∧ 0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ α + β - 2 ≤ n ∧
      (2 * Real.exp 1) ^ n <
        (ProbabilityTheory.beta (m₁ + α) ((n - m₁ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₁ : ℕ) + α) (m₁ + β)) /
        (ProbabilityTheory.beta (m₂ + α) ((n - m₂ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₂ : ℕ) + α) (m₂ + β)) := by
  refine ⟨2, 0, 1, 1 / 100, 1 / 100, by decide, by decide, by decide, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, ?_⟩
  have h_eq := betaFoldedRatio_two_symm (a := (1 / 100 : ℝ)) (by norm_num)
  simp only [Nat.cast_zero, Nat.cast_one]; rw [h_eq]; linarith [two_mul_exp_one_sq_lt_36]

/-- Counterexample showing the Beta-folded weight ratio bound `(2 e) ^ n` fails when
`1 ≤ α`, `1 ≤ β`, and `n < α + β - 2`: at `n = 2`, `m₁ = 0`, `m₂ = 1`, `α = 100`, `β = 1`, the
ratio equals `5051 / 100 > (2 e) ^ 2`. -/
theorem betaFoldedRatio_counterexample_of_gt_n :
    ∃ (n m₁ m₂ : ℕ) (α β : ℝ),
      2 ≤ n ∧ m₁ ≤ n / 2 ∧ m₂ ≤ n / 2 ∧ 1 ≤ α ∧ 1 ≤ β ∧ (n : ℝ) < α + β - 2 ∧
      (2 * Real.exp 1) ^ n <
        (ProbabilityTheory.beta (m₁ + α) ((n - m₁ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₁ : ℕ) + α) (m₁ + β)) /
        (ProbabilityTheory.beta (m₂ + α) ((n - m₂ : ℕ) + β) +
          ProbabilityTheory.beta ((n - m₂ : ℕ) + α) (m₂ + β)) := by
  refine ⟨2, 0, 1, 100, 1, by decide, by decide, by decide, by norm_num, by norm_num,
    by norm_num, ?_⟩
  have h_eq := betaFoldedRatio_two_beta_one (a := (100 : ℝ)) (by norm_num)
  simp only [Nat.cast_zero, Nat.cast_one]; rw [h_eq]; linarith [two_mul_exp_one_sq_lt_36]

end Papers.arxiv_2105_08478

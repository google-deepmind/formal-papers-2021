module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "The asymptotic expansion of a
   Mathieu-exponential series", arXiv:2111.09623 (v2), https://arxiv.org/abs/2111.09623. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09623.BesselSumsPolar
public import Papers.arxiv_2111_09623.BranchPointIntegrals
public import Papers.arxiv_2111_09623.ContourDecompositionsPlus

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Sectorial and Stokes Counterexamples for $S_\mu^+(a; \lambda)$ and $H_\mu^+(a; \lambda)$

This module establishes in Lean with standard Lean axioms the two Section 3 sharpness
counterexamples complementing `BesselSumsPolar`, `ContourDecompositions`, and
`AsymptoticExpansions`:

1. Non-real sectorial failure of the naive polar Bessel formula `` / ``:
   for $\mu = 1 / 2$, $a = 1 + i / 2 \in \Sigma_{\pi / 2}$, and $\lambda = 4$, the polar sum
   `besselSumPlusPolar` is purely real whereas `besselSumPlusHol` has strictly negative imaginary
   part, yielding `mathieuExpSeriesPlus_polar_ne` and `exists_mathieuExpSeriesPlus_polar_ne`.
2. Stokes-sector failure of the Poincaré expansion `` for $H_\mu^+(a; \lambda)$:
   along the ray $w = 1 + 2000 i \in \Sigma_{\pi / 2}$ outside the Stokes subsector
   $|\arg a| < \arctan(2\pi / 2000)$, $H_{1/2}^+(r w; 2000)$ grows exponentially as
   $r \to +\infty$ (`not_hasPoincareExpansion_branchIntegralPlus_outside_stokes`).

## Main declarations

* `Papers.arxiv_2111_09623.besselSumPlusPolar_one_half_one_add_half_I_im`,
  `Papers.arxiv_2111_09623.besselSumPlusHol_one_half_one_add_half_I_im_neg`,
  `Papers.arxiv_2111_09623.besselSumPlusPolar_one_half_one_add_half_I_ne_hol`,
  `Papers.arxiv_2111_09623.mathieuExpSeriesPlus_polar_ne`,
  `Papers.arxiv_2111_09623.exists_mathieuExpSeriesPlus_polar_ne`.
* `Papers.arxiv_2111_09623.not_hasPoincareExpansion_branchIntegralPlus_outside_stokes`.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 3 (``,
  ``, ``, lines 332–356).

## Formalization Notes

* Section 3 (``, ``, lines 345–356): the polar formula
  $\hat{T}_\mu(a;\lambda)$ fails for non-real $a \in \Sigma_{\pi / 2}$; the formalization repairs
  `` across all of $\Sigma_{\pi / 2}$ using `besselSumPlusHol`
  (`mathieuExpSeriesPlus_eq`).
* Section 3 (``, lines 332–334) and Section 4 (``, line 427): while the
  composite expansion of $S_\mu^+(a; \lambda) - J_\mu(a; \lambda)$ holds across all of
  $\Sigma_{\pi / 2}$, the Poincaré expansion of $H_\mu^+(a; \lambda)$ holds only on the Stokes
  subsector $|\arg a| < \arctan(2\pi / \lambda)$ and fails outside it
  (`not_hasPoincareExpansion_branchIntegralPlus_outside_stokes`).
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 1. Non-Real Failure of Polar Formula `` / `` -/

/-- At $\mu = 1 / 2$, $a = 1 + i / 2$, and $\lambda = 4$, the polar expression `besselSumPlusPolar`
`` has vanishing imaginary part. -/
theorem besselSumPlusPolar_one_half_one_add_half_I_im :
    (besselSumPlusPolar (1 / 2) (1 + (1 / 2 : ℂ) * Complex.I) 4).im = 0 := by
  rw [besselSumPlusPolar_def]
  have hpref : (2 : ℂ) ^ ((3 / 2 - (1 / 2 : ℝ) : ℝ) : ℂ) * (Real.sqrt Real.pi : ℂ) /
      ((1 + (1 / 2 : ℂ) * Complex.I) ^ ((2 * (1 / 2 : ℝ) - 1 : ℝ) : ℂ) *
        (Real.Gamma (1 / 2) : ℂ)) = 2 := by
    rw [show ((3 / 2 - (1 / 2 : ℝ) : ℝ) : ℂ) = 1 by norm_num,
      show ((2 * (1 / 2 : ℝ) - 1 : ℝ) : ℂ) = 0 by norm_num,
      Complex.cpow_one, Complex.cpow_zero, one_mul, Real.Gamma_one_half_eq]
    have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hsqrt]
  rw [hpref]
  set r : ℕ → ℝ := fun k ↦
    Real.sin (Real.pi * (1 / 2) - besselPhasePlus (1 / 2) (1 + (1 / 2 : ℂ) * Complex.I) 4 k) /
      Real.sin (Real.pi * (1 / 2)) *
    ‖besselKSlit (1 / 2 - (1 / 2 : ℝ)) (besselArgPlusPlus (1 + (1 / 2 : ℂ) * Complex.I) 4 k) /
      (besselArgPlusPlus (1 + (1 / 2 : ℂ) * Complex.I) 4 k) ^ ((1 / 2 - (1 / 2 : ℝ) : ℝ) : ℂ)‖
  have hfun : besselSumPlusPolarTerm (1 / 2) (1 + (1 / 2 : ℂ) * Complex.I) 4 =
      fun k : ℕ ↦ (r k : ℂ) :=
    funext fun k ↦ besselSumPlusPolarTerm_def (1 / 2) (1 + (1 / 2 : ℂ) * Complex.I) 4 k
  rw [hfun]
  dsimp only
  rw [← Complex.ofReal_tsum, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma besselK_zero_im_eq_local {z : ℂ} (hz : 0 < z.re) :
    (Complex.besselK 0 z).im = -∫ t in Ioi (0 : ℝ), Real.exp (-z.re * Real.cosh t) *
      Real.sin (z.im * Real.cosh t) := by
  rw [Complex.besselK_def 0 z]
  have him := Complex.imCLM.integral_comp_comm (Complex.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hz)
  change Complex.imCLM (∫ t in Ioi (0 : ℝ),
    Complex.exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (0 * t) : ℂ)) = _
  rw [← him, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [zero_mul, Real.cosh_zero, Complex.ofReal_one, mul_one, Complex.imCLM_apply,
    Complex.exp_im]
  have hre : (-z * (Real.cosh t : ℂ)).re = -z.re * Real.cosh t := by simp
  have him' : (-z * (Real.cosh t : ℂ)).im = -(z.im * Real.cosh t) := by simp
  rw [hre, him', Real.sin_neg]; ring

private lemma norm_besselK_zero_tail_le_local {z : ℂ} {r : ℝ} (hr : 8 ≤ r) (hz : r ≤ z.re) :
    ‖Complex.besselK 0 z‖ ≤ (1 / 2 : ℝ) * Real.exp (-r) := by
  have hz_pos : 0 < z.re := by linarith
  calc ‖Complex.besselK 0 z‖
      ≤ Real.besselK 0 z.re := Complex.norm_besselK_le 0 z
    _ ≤ Real.sqrt (2 / z.re) * Real.exp (-z.re) :=
        Real.besselK_zero_le_sqrt_two_div_mul_exp_neg hz_pos
    _ ≤ (1 / 2 : ℝ) * Real.exp (-r) := by
        have hs : Real.sqrt (2 / z.re) ≤ 1 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2),
            show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
          refine Real.sqrt_le_sqrt ?_
          rw [div_le_div_iff₀ hz_pos (by norm_num)]; linarith
        have he : Real.exp (-z.re) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith)
        gcongr

private lemma cosh_ge_one_local (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]; linarith [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]

private lemma cosh_ub_local {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) :
    Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 16 := by
  have hb := Real.exp_bound' ht0 (by linarith) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, pow_zero, pow_one] at hb
  norm_num at hb
  have hab := Real.exp_bound (x := -t) (n := 4)
    (by rw [abs_neg, abs_of_nonneg ht0]; linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, pow_zero, pow_one, abs_neg] at hab
  norm_num at hab
  rw [abs_of_nonneg ht0] at hab
  have hb_neg := (abs_le.mp hab).2
  have hneg3 : (-t) ^ 3 = -t ^ 3 := by ring
  rw [hneg3] at hb_neg
  rw [Real.cosh_eq]; nlinarith [sq_nonneg (t ^ 2)]

private lemma cosh_lb_three_quarter_one {t : ℝ} (ht0 : 3 / 4 < t) (ht1 : t ≤ 1) :
    41 / 32 + (3 / 4 : ℝ) * (t - 3 / 4) ≤ Real.cosh t := by
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, pow_zero, pow_one] at hsum
  norm_num at hsum
  have hab := Real.exp_bound (x := -t) (n := 5)
    (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact ht1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, pow_zero, pow_one, abs_neg] at hab
  norm_num at hab
  rw [abs_of_nonneg (by linarith : 0 ≤ t)] at hab
  have hb_neg := (abs_le.mp hab).1
  have hneg3 : (-t) ^ 3 = -t ^ 3 := by ring
  have hneg4 : (-t) ^ 4 = t ^ 4 := by ring
  rw [hneg3, hneg4] at hb_neg
  have ht5 : t ^ 5 ≤ t ^ 4 := by nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hcosh_lb : 1 + t ^ 2 / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]; linarith [pow_nonneg (by linarith : 0 ≤ t) 4]
  linarith [sq_nonneg (t - 3 / 4)]

private lemma cosh_lb_ge_one {t : ℝ} (ht : 1 ≤ t) :
    1358 / 1000 + (135 / 100 : ℝ) * (t - 1) ≤ Real.cosh t := by
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ t) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
    Nat.factorial_succ, pow_zero, pow_one] at hsum
  norm_num at hsum
  have hexp_half : Real.exp t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]; linarith [Real.exp_pos (-t)]
  set u : ℝ := t - 1
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hpoly : 0 ≤ (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) / 2 -
      (1358 / 1000 + (135 / 100 : ℝ) * u) := by
    have hre : (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120) / 2 -
        (1358 / 1000 + (135 / 100 : ℝ) * u) =
        1 / 3000 + (1 / 240) * u + (2 / 3) * u ^ 2 + (5 / 24) * u ^ 3 +
          (1 / 24) * u ^ 4 + (1 / 240) * u ^ 5 := by
      dsimp only [u]; ring
    rw [hre]; positivity
  linarith

private lemma sin_y0_im_cosh_ge {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    (7 / 10 : ℝ) ≤ Real.sin ((Real.pi + 4) * Real.cosh t) := by
  have hc1 := cosh_ge_one_local t
  have hc2 : Real.cosh t ≤ 1129 / 1000 := by
    have h1 := cosh_ub_local (t := t) ht.1 (by linarith [ht.2])
    have hsq : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
    have h4 : t ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
    linarith
  set u : ℝ := (Real.pi + 4) * Real.cosh t - 2 * Real.pi
  have hu_lo : Real.pi / 4 ≤ u := by
    dsimp only [u]; nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
  have hu_hi : u ≤ 3 * Real.pi / 4 := by
    dsimp only [u]; nlinarith [Real.pi_gt_d4, Real.pi_lt_d4]
  rw [show (Real.pi + 4) * Real.cosh t = u + 2 * Real.pi by dsimp only [u]; ring,
    Real.sin_add_two_pi]
  have hsin_pi4 : (7 / 10 : ℝ) ≤ Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]
    have hsq : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  rcases le_or_gt u (Real.pi / 2) with hu2 | hu2
  · exact hsin_pi4.trans
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hu2 hu_lo)
  · have hv := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith : Real.pi - u ≤ Real.pi / 2)
      (by linarith : Real.pi / 4 ≤ Real.pi - u)
    rw [Real.sin_pi_sub] at hv; linarith

private lemma lead_integrable :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(2 * Real.pi - 2) * Real.cosh t) *
        Real.sin ((Real.pi + 4) * Real.cosh t))
      (Ioi 0) := by
  have hdom0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(2 * Real.pi - 2) * Real.cosh t)) (Ioi 0) := by
    simpa using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0
      (by linarith [Real.pi_gt_three] : 0 < 2 * Real.pi - 2)
  refine hdom0.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)

private lemma lead_p1_ge :
    (7 / 40 : ℝ) * Real.exp (-9 / 2) ≤
      ∫ t in Ioc (0 : ℝ) (1 / 4),
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t) := by
  have hconst : ∫ _ in Ioc (0 : ℝ) (1 / 4), (Real.exp (-9 / 2) * (7 / 10 : ℝ)) =
      (7 / 40 : ℝ) * Real.exp (-9 / 2) := by simp; norm_num; ring
  rw [← hconst]
  refine setIntegral_mono_on (integrableOn_const (by simp))
    (lead_integrable.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
  have hc2 : Real.cosh t ≤ 1032 / 1000 := by
    have h1 := cosh_ub_local (t := t) ht.1.le (by linarith [ht.2])
    have hsq : t ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
    have h4 : t ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
    linarith
  have hmul_le : (2 * Real.pi - 2) * Real.cosh t ≤ 9 / 2 := by
    have hre_hi : 2 * Real.pi - 2 ≤ 4284 / 1000 := by linarith [Real.pi_lt_d4]
    have h1 : (2 * Real.pi - 2) * Real.cosh t ≤ (4284 / 1000 : ℝ) * (1032 / 1000) :=
      mul_le_mul hre_hi hc2 (cosh_ge_one_local t |> le_trans zero_le_one) (by norm_num)
    linarith
  have hexp_lo : Real.exp (-9 / 2) ≤ Real.exp (-(2 * Real.pi - 2) * Real.cosh t) :=
    Real.exp_le_exp.mpr (by linarith)
  exact mul_le_mul hexp_lo (sin_y0_im_cosh_ge ⟨ht.1.le, by linarith [ht.2]⟩)
    (by norm_num) (Real.exp_pos _).le

private lemma lead_p2_ge :
    (49 / 400 : ℝ) * Real.exp (-9 / 2) ≤
      ∫ t in Ioc (1 / 4 : ℝ) (1 / 2),
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t) := by
  have hconst : ∫ _ in Ioc (1 / 4 : ℝ) (1 / 2), ((49 / 100 : ℝ) * Real.exp (-9 / 2)) =
      (49 / 400 : ℝ) * Real.exp (-9 / 2) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
    norm_num; ring
  rw [← hconst]
  refine setIntegral_mono_on (integrableOn_const (by simp))
    (lead_integrable.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))
    measurableSet_Ioc fun t ht ↦ ?_
  have hc2 : Real.cosh t ≤ 1129 / 1000 := by
    have h1 := cosh_ub_local (t := t) (by linarith [ht.1]) (by linarith [ht.2])
    have hsq : t ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
    have h4 : t ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
    linarith
  have hexp034 : Real.exp (34 / 100 : ℝ) ≤ 10 / 7 := by
    have hb := Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 34 / 100) (by norm_num) (n := 3)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
      Nat.factorial_succ, pow_zero, pow_one] at hb
    norm_num at hb; linarith
  have hexp_lo : (7 / 10 : ℝ) * Real.exp (-9 / 2) ≤
      Real.exp (-(2 * Real.pi - 2) * Real.cosh t) := by
    have hmul_le : (2 * Real.pi - 2) * Real.cosh t ≤ 484 / 100 := by
      have hre_hi : 2 * Real.pi - 2 ≤ 4284 / 1000 := by linarith [Real.pi_lt_d4]
      have h1 : (2 * Real.pi - 2) * Real.cosh t ≤ (4284 / 1000 : ℝ) * (1129 / 1000) :=
        mul_le_mul hre_hi hc2 (cosh_ge_one_local t |> le_trans zero_le_one) (by norm_num)
      linarith
    have h1 : Real.exp (-(34 / 100 : ℝ)) * Real.exp (-9 / 2) ≤
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : (7 / 10 : ℝ) ≤ Real.exp (-(34 / 100 : ℝ)) := by
      rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _)]; linarith
    nlinarith [Real.exp_pos (-9 / 2 : ℝ)]
  have hs := sin_y0_im_cosh_ge ⟨by linarith [ht.1], ht.2⟩
  calc (49 / 100 : ℝ) * Real.exp (-9 / 2)
      = (7 / 10 : ℝ) * Real.exp (-9 / 2) * (7 / 10 : ℝ) := by ring
    _ ≤ Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t) :=
        mul_le_mul hexp_lo hs (by norm_num) (Real.exp_pos _).le

private lemma lead_p3_nonneg :
    0 ≤ ∫ t in Ioc (1 / 2 : ℝ) (3 / 4),
      Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t) := by
  refine setIntegral_nonneg measurableSet_Ioc fun t ht ↦ mul_nonneg (Real.exp_pos _).le ?_
  have hc1 := cosh_ge_one_local t
  have hc2 : Real.cosh t ≤ 1302 / 1000 := by
    have h1 := cosh_ub_local (t := t) (by linarith [ht.1]) ht.2
    have hsq : t ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith [ht.1, ht.2]
    have h4 : t ^ 4 ≤ (3 / 4 : ℝ) ^ 4 := by nlinarith [ht.1, ht.2, sq_nonneg t]
    linarith
  have hY_lo : (71415 / 10000 : ℝ) ≤ Real.pi + 4 := by linarith [Real.pi_gt_d4]
  have hY_hi : Real.pi + 4 ≤ 71416 / 10000 := by linarith [Real.pi_lt_d4]
  have hYc_lo : 2 * Real.pi ≤ (Real.pi + 4) * Real.cosh t := by
    have hpi_hi : 2 * Real.pi ≤ 62832 / 10000 := by linarith [Real.pi_lt_d4]
    have h1 : (71415 / 10000 : ℝ) * 1 ≤ (Real.pi + 4) * Real.cosh t :=
      mul_le_mul hY_lo hc1 zero_le_one (by positivity)
    linarith
  have hYc_hi : (Real.pi + 4) * Real.cosh t ≤ 3 * Real.pi := by
    have hpi_lo : (94245 / 10000 : ℝ) ≤ 3 * Real.pi := by linarith [Real.pi_gt_d4]
    have h1 : (Real.pi + 4) * Real.cosh t ≤ (71416 / 10000 : ℝ) * (1302 / 1000) :=
      mul_le_mul hY_hi hc2 (cosh_ge_one_local t |> le_trans zero_le_one) (by positivity)
    linarith
  rw [← Real.sin_sub_two_pi]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

private lemma lead_t1_abs_le :
    |∫ t in Ioc (3 / 4 : ℝ) 1,
      Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)| ≤
      (13 / 100 : ℝ) * Real.exp (-9 / 2) := by
  have hre_lo : (4283 / 1000 : ℝ) ≤ 2 * Real.pi - 2 := by linarith [Real.pi_gt_d4]
  have hre_pos : 0 < 2 * Real.pi - 2 := by linarith
  have heq : (fun t : ℝ ↦
        Real.exp (-(4283 / 1000) * (41 / 32 + (3 / 4 : ℝ) * (t - 3 / 4)))) =
      fun t : ℝ ↦
        Real.exp (-(4283 / 1000) * (41 / 32 - (3 / 4) * (3 / 4))) *
          Real.exp (-(12849 / 4000) * t) := by
    ext t; rw [← Real.exp_add]; congr 1; ring
  have hdom_tail : IntegrableOn (fun t : ℝ ↦
        Real.exp (-(4283 / 1000) * (41 / 32 + (3 / 4 : ℝ) * (t - 3 / 4))))
      (Ioi (3 / 4)) := by
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (by norm_num : -(12849 / 4000 : ℝ) < 0) (3 / 4)).const_mul _
  have hmono_1 :
      ∫ t in Ioc (3 / 4 : ℝ) 1,
        ‖Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)‖ ≤
      ∫ t in Ioc (3 / 4 : ℝ) 1,
        Real.exp (-(4283 / 1000) * (41 / 32 + (3 / 4 : ℝ) * (t - 3 / 4))) := by
    refine setIntegral_mono_on
      (lead_integrable.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))).norm
      (hdom_tail.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hmul_le : (4283 / 1000 : ℝ) * (41 / 32 + (3 / 4 : ℝ) * (t - 3 / 4)) ≤
        (2 * Real.pi - 2) * Real.cosh t :=
      mul_le_mul hre_lo (cosh_lb_three_quarter_one ht.1 ht.2) (by linarith [ht.1]) hre_pos.le
    calc Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * |Real.sin ((Real.pi + 4) * Real.cosh t)|
        ≤ Real.exp (-(2 * Real.pi - 2) * Real.cosh t) :=
          mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
      _ ≤ Real.exp (-(4283 / 1000) * (41 / 32 + (3 / 4 : ℝ) * (t - 3 / 4))) :=
          Real.exp_le_exp.mpr (by linarith)
  have hsub_set : ∫ t in Ioc (3 / 4 : ℝ) 1,
        Real.exp (-(4283 / 1000) * (41 / 32 + (3 / 4 : ℝ) * (t - 3 / 4))) ≤
      ∫ t in Ioi (3 / 4 : ℝ),
        Real.exp (-(4283 / 1000) * (41 / 32 + (3 / 4 : ℝ) * (t - 3 / 4))) :=
    setIntegral_mono_set hdom_tail
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) Ioc_subset_Ioi_self.eventuallySubset
  have hint_val : ∫ t in Ioi (3 / 4 : ℝ),
        Real.exp (-(4283 / 1000) * (41 / 32 + (3 / 4 : ℝ) * (t - 3 / 4))) =
      (4000 / 12849 : ℝ) * Real.exp (-(4283 / 1000) * (41 / 32)) := by
    rw [heq, integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : -(12849 / 4000 : ℝ) < 0) (3 / 4)]
    have hexp_comb :
        Real.exp (-(4283 / 1000) * (41 / 32 - (3 / 4) * (3 / 4))) *
          Real.exp (-(12849 / 4000) * (3 / 4)) =
        Real.exp (-(4283 / 1000) * (41 / 32)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(4283 / 1000) * (41 / 32 - (3 / 4) * (3 / 4))) *
            (-Real.exp (-(12849 / 4000) * (3 / 4)) / -(12849 / 4000))
        = (4000 / 12849 : ℝ) *
            (Real.exp (-(4283 / 1000) * (41 / 32 - (3 / 4) * (3 / 4))) *
              Real.exp (-(12849 / 4000) * (3 / 4))) := by ring
      _ = (4000 / 12849 : ℝ) * Real.exp (-(4283 / 1000) * (41 / 32)) := by rw [hexp_comb]
  have hnum_1 : (4000 / 12849 : ℝ) * Real.exp (-(4283 / 1000) * (41 / 32)) ≤
      (13 / 100 : ℝ) * Real.exp (-9 / 2) := by
    have he098 : (26 / 10 : ℝ) ≤ Real.exp (98 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 98 / 100) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_succ, pow_zero, pow_one] at hsum
      norm_num at hsum; linarith
    have he_le : Real.exp (-(4283 / 1000) * (41 / 32)) ≤
        Real.exp (-(98 / 100 : ℝ)) * Real.exp (-9 / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
    have hinv : Real.exp (-(98 / 100 : ℝ)) ≤ 10 / 26 := by
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h4000 : (4000 / 12849 : ℝ) ≤ 1 / 3 := by norm_num
    calc (4000 / 12849 : ℝ) * Real.exp (-(4283 / 1000) * (41 / 32))
        ≤ (1 / 3 : ℝ) * (Real.exp (-(98 / 100 : ℝ)) * Real.exp (-9 / 2)) :=
          mul_le_mul h4000 he_le (Real.exp_pos _).le (by norm_num)
      _ ≤ (1 / 3 : ℝ) * ((10 / 26 : ℝ) * Real.exp (-9 / 2)) := by gcongr
      _ ≤ (13 / 100 : ℝ) * Real.exp (-9 / 2) := by
          have := Real.exp_pos (-9 / 2 : ℝ); linarith
  calc |∫ t in Ioc (3 / 4 : ℝ) 1,
          Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)|
      = ‖∫ t in Ioc (3 / 4 : ℝ) 1,
          Real.exp (-(2 * Real.pi - 2) * Real.cosh t) *
            Real.sin ((Real.pi + 4) * Real.cosh t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioc (3 / 4 : ℝ) 1,
          ‖Real.exp (-(2 * Real.pi - 2) * Real.cosh t) *
            Real.sin ((Real.pi + 4) * Real.cosh t)‖ := norm_integral_le_integral_norm _
    _ ≤ (4000 / 12849 : ℝ) * Real.exp (-(4283 / 1000) * (41 / 32)) :=
        (hmono_1.trans hsub_set).trans_eq hint_val
    _ ≤ (13 / 100 : ℝ) * Real.exp (-9 / 2) := hnum_1

private lemma lead_t2_abs_le :
    |∫ t in Ioi (1 : ℝ),
      Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)| ≤
      (6 / 100 : ℝ) * Real.exp (-9 / 2) := by
  have hre_lo : (4283 / 1000 : ℝ) ≤ 2 * Real.pi - 2 := by linarith [Real.pi_gt_d4]
  have hre_pos : 0 < 2 * Real.pi - 2 := by linarith
  have heq : (fun t : ℝ ↦
        Real.exp (-(4283 / 1000) * (1358 / 1000 + (135 / 100 : ℝ) * (t - 1)))) =
      fun t : ℝ ↦
        Real.exp (-(4283 / 1000) * (1358 / 1000 - (135 / 100))) *
          Real.exp (-(115641 / 20000) * t) := by
    ext t; rw [← Real.exp_add]; congr 1; ring
  have hdom_tail : IntegrableOn (fun t : ℝ ↦
        Real.exp (-(4283 / 1000) * (1358 / 1000 + (135 / 100 : ℝ) * (t - 1))))
      (Ioi 1) := by
    rw [heq]
    exact (integrableOn_exp_mul_Ioi (by norm_num : -(115641 / 20000 : ℝ) < 0) 1).const_mul _
  have hmono_2 :
      ∫ t in Ioi (1 : ℝ),
        ‖Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)‖ ≤
      ∫ t in Ioi (1 : ℝ),
        Real.exp (-(4283 / 1000) * (1358 / 1000 + (135 / 100 : ℝ) * (t - 1))) := by
    refine setIntegral_mono_on (lead_integrable.mono_set (Ioi_subset_Ioi (by norm_num))).norm
      hdom_tail measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * |Real.sin ((Real.pi + 4) * Real.cosh t)|
        ≤ Real.exp (-(2 * Real.pi - 2) * Real.cosh t) :=
          mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
      _ ≤ Real.exp (-(4283 / 1000) * (1358 / 1000 + (135 / 100 : ℝ) * (t - 1))) := by
          have hmul_le : (4283 / 1000 : ℝ) * (1358 / 1000 + (135 / 100 : ℝ) * (t - 1)) ≤
              (2 * Real.pi - 2) * Real.cosh t :=
            mul_le_mul hre_lo (cosh_lb_ge_one ht.le) (by linarith) hre_pos.le
          exact Real.exp_le_exp.mpr (by linarith)
  have hint_val : ∫ t in Ioi (1 : ℝ),
        Real.exp (-(4283 / 1000) * (1358 / 1000 + (135 / 100 : ℝ) * (t - 1))) =
      (20000 / 115641 : ℝ) * Real.exp (-(4283 / 1000) * (1358 / 1000)) := by
    rw [heq, integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : -(115641 / 20000 : ℝ) < 0) 1]
    have hexp_comb :
        Real.exp (-(4283 / 1000) * (1358 / 1000 - (135 / 100))) *
          Real.exp (-(115641 / 20000) * 1) =
        Real.exp (-(4283 / 1000) * (1358 / 1000)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(4283 / 1000) * (1358 / 1000 - (135 / 100))) *
            (-Real.exp (-(115641 / 20000) * 1) / -(115641 / 20000))
        = (20000 / 115641 : ℝ) *
            (Real.exp (-(4283 / 1000) * (1358 / 1000 - (135 / 100))) *
              Real.exp (-(115641 / 20000) * 1)) := by ring
      _ = (20000 / 115641 : ℝ) * Real.exp (-(4283 / 1000) * (1358 / 1000)) := by rw [hexp_comb]
  have hnum_2 : (20000 / 115641 : ℝ) * Real.exp (-(4283 / 1000) * (1358 / 1000)) ≤
      (6 / 100 : ℝ) * Real.exp (-9 / 2) := by
    have he131 : (35 / 10 : ℝ) ≤ Real.exp (131 / 100 : ℝ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 131 / 100) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero,
        Nat.factorial_succ, pow_zero, pow_one] at hsum
      norm_num at hsum; linarith
    have he_le : Real.exp (-(4283 / 1000) * (1358 / 1000)) ≤
        Real.exp (-(131 / 100 : ℝ)) * Real.exp (-9 / 2) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by norm_num)
    have hinv : Real.exp (-(131 / 100 : ℝ)) ≤ 10 / 35 := by
      rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have h20k : (20000 / 115641 : ℝ) ≤ 1 / 5 := by norm_num
    calc (20000 / 115641 : ℝ) * Real.exp (-(4283 / 1000) * (1358 / 1000))
        ≤ (1 / 5 : ℝ) * (Real.exp (-(131 / 100 : ℝ)) * Real.exp (-9 / 2)) :=
          mul_le_mul h20k he_le (Real.exp_pos _).le (by norm_num)
      _ ≤ (1 / 5 : ℝ) * ((10 / 35 : ℝ) * Real.exp (-9 / 2)) := by gcongr
      _ ≤ (6 / 100 : ℝ) * Real.exp (-9 / 2) := by
          have := Real.exp_pos (-9 / 2 : ℝ); linarith
  calc |∫ t in Ioi (1 : ℝ),
          Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)|
      = ‖∫ t in Ioi (1 : ℝ),
          Real.exp (-(2 * Real.pi - 2) * Real.cosh t) *
            Real.sin ((Real.pi + 4) * Real.cosh t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioi (1 : ℝ),
          ‖Real.exp (-(2 * Real.pi - 2) * Real.cosh t) *
            Real.sin ((Real.pi + 4) * Real.cosh t)‖ := norm_integral_le_integral_norm _
    _ ≤ (20000 / 115641 : ℝ) * Real.exp (-(4283 / 1000) * (1358 / 1000)) :=
        hmono_2.trans_eq hint_val
    _ ≤ (6 / 100 : ℝ) * Real.exp (-9 / 2) := hnum_2

private lemma besselK_zero_plus_lead_neg :
    (Complex.besselK 0 (besselArgPlusPlus (1 + (1 / 2 : ℂ) * Complex.I) 4 0)).im +
      (Complex.besselK 0 (besselArgPlusMinus (1 + (1 / 2 : ℂ) * Complex.I) 4 0)).im <
      -(1 / 25 : ℝ) * Real.exp (-9 / 2) := by
  let a : ℂ := 1 + (1 / 2 : ℂ) * Complex.I
  let Y₀ : ℂ := besselArgPlusPlus a 4 0
  let Z₀ : ℂ := besselArgPlusMinus a 4 0
  have hY₀_re : Y₀.re = 2 * Real.pi - 2 := by
    simp [Y₀, besselArgPlusPlus_def, a, Complex.mul_re]; ring
  have hY₀_im : Y₀.im = Real.pi + 4 := by
    simp [Y₀, besselArgPlusPlus_def, a, Complex.mul_im]; ring
  have hZ₀_re : Z₀.re = 2 * Real.pi + 2 := by
    simp [Z₀, besselArgPlusMinus_def, a, Complex.mul_re]; ring
  have hY₀_pos : 0 < Y₀.re := by rw [hY₀_re]; linarith [Real.pi_gt_three]
  have hZ₀_8 : (8 : ℝ) ≤ Z₀.re := by rw [hZ₀_re]; linarith [Real.pi_gt_three]
  have hZ₀_bd : |(Complex.besselK 0 Z₀).im| ≤ (1 / 56 : ℝ) * Real.exp (-9 / 2) := by
    have h1 :=
      (Complex.abs_im_le_norm _).trans (norm_besselK_zero_tail_le_local (r := 8) le_rfl hZ₀_8)
    have he72 : (28 : ℝ) ≤ Real.exp (7 / 2 : ℝ) := by
      have he3 : (19 : ℝ) ≤ Real.exp 3 := by
        calc (19 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
          _ ≤ (Real.exp 1) ^ 3 := by gcongr; linarith [Real.exp_one_gt_d9]
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have heh : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
      rw [show (7 / 2 : ℝ) = 3 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 3, Real.exp_pos (1 / 2 : ℝ)]
    have he_neg8 : Real.exp (-8) ≤ (1 / 28 : ℝ) * Real.exp (-9 / 2) := by
      rw [show (-8 : ℝ) = -(7 / 2 : ℝ) + (-9 / 2) by norm_num, Real.exp_add, Real.exp_neg]
      have hinv : (Real.exp (7 / 2 : ℝ))⁻¹ ≤ 1 / 28 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
      exact mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    nlinarith [Real.exp_pos (-9 / 2 : ℝ)]
  rw [besselK_zero_im_eq_local hY₀_pos]
  have hfn :
      (fun t : ℝ ↦ Real.exp (-Y₀.re * Real.cosh t) * Real.sin (Y₀.im * Real.cosh t)) =
      fun t : ℝ ↦
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t) := by
    ext t; rw [hY₀_re, hY₀_im]
  change -(∫ t in Ioi (0 : ℝ), _) + (Complex.besselK 0 Z₀).im < -(1 / 25 : ℝ) * Real.exp (-9 / 2)
  rw [hfn]
  have hg_int := lead_integrable
  have hsplit_all :
      ∫ t in Ioi (0 : ℝ),
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t) =
      (∫ t in Ioc (0 : ℝ) (1 / 4),
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)) +
      (∫ t in Ioc (1 / 4 : ℝ) (1 / 2),
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)) +
      (∫ t in Ioc (1 / 2 : ℝ) (3 / 4),
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)) +
      (∫ t in Ioc (3 / 4 : ℝ) 1,
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t)) +
      ∫ t in Ioi (1 : ℝ),
        Real.exp (-(2 * Real.pi - 2) * Real.cosh t) * Real.sin ((Real.pi + 4) * Real.cosh t) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1),
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self) (hg_int.mono_set (Ioi_subset_Ioi (by norm_num))),
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) ≤ 1),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_int.mono_set Ioc_subset_Ioi_self)
        (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))),
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_int.mono_set Ioc_subset_Ioi_self)
        (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))),
      ← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hg_int.mono_set Ioc_subset_Ioi_self)
        (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num))))]
  have hexp92 : 0 < Real.exp (-9 / 2 : ℝ) := Real.exp_pos _
  linarith [lead_p1_ge, lead_p2_ge, lead_p3_nonneg,
    abs_le.mp lead_t1_abs_le, abs_le.mp lead_t2_abs_le, abs_le.mp hZ₀_bd]

/-- For $a = 1 + i / 2$, $\lambda = 4$, and $\mu = 1 / 2$, `besselSumPlusHol` has strictly
negative imaginary part. -/
theorem besselSumPlusHol_one_half_one_add_half_I_im_neg :
    (besselSumPlusHol (1 / 2) (1 + (1 / 2 : ℂ) * Complex.I) 4).im < 0 := by
  let a : ℂ := 1 + (1 / 2 : ℂ) * Complex.I
  have ha_sec : a ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by simp [a])
  have hpref : (Real.Gamma (1 - (1 / 2 : ℝ)) : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ)) *
      a ^ ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 1 := by
    rw [show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num,
      show (((1 / 2 : ℝ) - 1 / 2 : ℝ) : ℂ) = 0 by norm_num,
      show ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 0 by norm_num,
      Real.Gamma_one_half_eq, Complex.cpow_zero, Complex.cpow_zero, mul_one, mul_one]
    exact div_self (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
  set f : ℕ → ℂ := fun k ↦
    Complex.besselK 0 (besselArgPlusPlus a 4 k) + Complex.besselK 0 (besselArgPlusMinus a 4 k)
  have hf_eq : f = besselSumPlusHolTerm (1 / 2) a 4 := by
    ext k
    have hre1 : 0 < (besselArgPlusPlus a 4 k).re := by
      have hre_eq : (besselArgPlusPlus a 4 k).re = ((2 * k + 2 : ℕ) : ℝ) * Real.pi - 2 := by
        simp [besselArgPlusPlus_def, a]; ring
      have hk2 : (2 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k + 2)
      rw [hre_eq]; nlinarith [Real.pi_gt_three]
    have hre2 : 0 < (besselArgPlusMinus a 4 k).re := by
      have hre_eq : (besselArgPlusMinus a 4 k).re = ((2 * k + 2 : ℕ) : ℝ) * Real.pi + 2 := by
        simp [besselArgPlusMinus_def, a]; ring
      have hk2 : (2 : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k + 2)
      rw [hre_eq]; nlinarith [Real.pi_pos]
    have he1 : Complex.I * Complex.exp (-Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = -(Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]
      simp
    have he2 : Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ)) = -1 := by
      rw [show Complex.I * (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by
        push_cast; ring, Complex.exp_pi_div_two_mul_I]
      simp
    dsimp [f]
    rw [besselSumPlusHolTerm_def, show (1 / 2 - (1 / 2 : ℝ) : ℝ) = 0 by norm_num]
    simp only [Complex.ofReal_zero, Complex.cpow_zero, div_one]
    rw [besselKSlit_eq_besselK 0 hre1, besselKSlit_eq_besselK 0 hre2, he1, he2, one_mul]; ring
  have hsum_f : Summable f :=
    hf_eq ▸ Summable.of_norm (summable_besselSumPlusHol_term (1 / 2) ha_sec 4)
  have hsum_im : Summable (fun k : ℕ ↦ (f k).im) := Complex.imCLM.summable hsum_f
  change (besselSumPlusHol (1 / 2) a 4).im < 0
  rw [besselSumPlusHol_def, hpref, one_mul, ← tsum_congr (fun k ↦ congrFun hf_eq k),
    Complex.im_tsum hsum_f, ← hsum_im.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one]
  have hlead := besselK_zero_plus_lead_neg
  have htail_bd : ∀ k : ℕ, |(f (k + 1)).im| ≤
      Real.exp (-6) * Real.exp (-9 / 2) * (Real.exp (-6)) ^ k := by
    intro k
    have hre1 : 6 * (k : ℝ) + 21 / 2 ≤ (besselArgPlusPlus a 4 (k + 1)).re := by
      have hre_eq : (besselArgPlusPlus a 4 (k + 1)).re =
          ((2 * (k + 1) + 2 : ℕ) : ℝ) * Real.pi - 2 := by
        simp [besselArgPlusPlus_def, a]; ring
      rw [hre_eq]; push_cast; nlinarith [Real.pi_gt_d4, Nat.cast_nonneg (α := ℝ) k]
    have hre2 : 6 * (k : ℝ) + 21 / 2 ≤ (besselArgPlusMinus a 4 (k + 1)).re := by
      have hre_eq : (besselArgPlusMinus a 4 (k + 1)).re =
          ((2 * (k + 1) + 2 : ℕ) : ℝ) * Real.pi + 2 := by
        simp [besselArgPlusMinus_def, a]; ring
      rw [hre_eq]; push_cast; nlinarith [Real.pi_gt_d4, Nat.cast_nonneg (α := ℝ) k]
    have hk8 : (8 : ℝ) ≤ 6 * (k : ℝ) + 21 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc |(f (k + 1)).im|
        ≤ ‖f (k + 1)‖ := Complex.abs_im_le_norm _
      _ ≤ ‖Complex.besselK 0 (besselArgPlusPlus a 4 (k + 1))‖ +
            ‖Complex.besselK 0 (besselArgPlusMinus a 4 (k + 1))‖ := norm_add_le _ _
      _ ≤ Real.exp (-(6 * (k + 1) + 9 / 2)) := by
          have hadd := add_le_add (norm_besselK_zero_tail_le_local hk8 hre1)
            (norm_besselK_zero_tail_le_local hk8 hre2)
          convert hadd using 2; ring
      _ = Real.exp (-6) * Real.exp (-9 / 2) * (Real.exp (-6)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hgeom : Summable (fun k : ℕ ↦ Real.exp (-6) * Real.exp (-9 / 2) * (Real.exp (-6)) ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
  have hsum_abs : Summable (fun k : ℕ ↦ |(f (k + 1)).im|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) htail_bd hgeom
  have htail_sum : |∑' k : ℕ, (f (k + 1)).im| ≤ (1 / 63 : ℝ) * Real.exp (-9 / 2) := by
    have hsum_norm : Summable (fun k : ℕ ↦ ‖(f (k + 1)).im‖) := by
      simpa [Real.norm_eq_abs] using hsum_abs
    calc |∑' k : ℕ, (f (k + 1)).im|
        = ‖∑' k : ℕ, (f (k + 1)).im‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖(f (k + 1)).im‖ := norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' k : ℕ, |(f (k + 1)).im| := by simp [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, Real.exp (-6) * Real.exp (-9 / 2) * (Real.exp (-6)) ^ k :=
          hsum_abs.tsum_le_tsum htail_bd hgeom
      _ = Real.exp (-6) * Real.exp (-9 / 2) * (1 - Real.exp (-6))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_nonneg _)
            (Real.exp_lt_one_iff.mpr (by norm_num))]
      _ ≤ (1 / 63 : ℝ) * Real.exp (-9 / 2) := by
          have he6 : (64 : ℝ) ≤ Real.exp 6 := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
              _ ≤ (Real.exp 1) ^ 6 := by gcongr
              _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
          have he_neg6 : Real.exp (-6) ≤ 1 / 64 := by
            rw [Real.exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
          have hinv : (1 - Real.exp (-6))⁻¹ ≤ 64 / 63 :=
            inv_le_of_inv_le₀ (by norm_num) (by linarith)
          have h1 : Real.exp (-6) * (1 - Real.exp (-6))⁻¹ ≤ 1 / 63 := by
            nlinarith [Real.exp_pos (-6 : ℝ)]
          calc Real.exp (-6) * Real.exp (-9 / 2) * (1 - Real.exp (-6))⁻¹
              = (Real.exp (-6) * (1 - Real.exp (-6))⁻¹) * Real.exp (-9 / 2) := by ring
            _ ≤ (1 / 63 : ℝ) * Real.exp (-9 / 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hexp92 : 0 < Real.exp (-9 / 2 : ℝ) := Real.exp_pos _
  have hf0_eq : (f 0).im =
      (Complex.besselK 0 (besselArgPlusPlus (1 + (1 / 2 : ℂ) * Complex.I) 4 0)).im +
        (Complex.besselK 0 (besselArgPlusMinus (1 + (1 / 2 : ℂ) * Complex.I) 4 0)).im := rfl
  linarith [abs_le.mp htail_sum]

/-- Concrete counterexample to the polar formula `` for non-real
$a \in \Sigma_{\pi / 2}$: at $a = 1 + i / 2$, $\lambda = 4$, $\mu = 1 / 2$, `besselSumPlusPolar`
is purely real whereas `besselSumPlusHol` has strictly negative imaginary part. -/
theorem besselSumPlusPolar_one_half_one_add_half_I_ne_hol :
    besselSumPlusPolar (1 / 2) (1 + (1 / 2 : ℂ) * Complex.I) 4 ≠
      besselSumPlusHol (1 / 2) (1 + (1 / 2 : ℂ) * Complex.I) 4 := by
  intro heq
  have him := congrArg Complex.im heq
  rw [besselSumPlusPolar_one_half_one_add_half_I_im] at him
  linarith [besselSumPlusHol_one_half_one_add_half_I_im_neg]

/-- Concrete refutation of `` using the polar sum `besselSumPlusPolar` for non-real
$a \in \Sigma_{\pi / 2}$ at $\mu = 1 / 2$, $a = 1 + i / 2$, $\lambda = 4$. -/
theorem mathieuExpSeriesPlus_polar_ne :
    let a : ℂ := 1 + (1 / 2 : ℂ) * Complex.I
    mathieuExpSeriesPlus (1 / 2) a 4 ≠
      1 / (2 * a ^ ((2 * (1 / 2 : ℝ) : ℝ) : ℂ)) + laplaceMathieuIntegral (1 / 2) a 4 +
        branchIntegralPlus (1 / 2) a 4 + besselSumPlusPolar (1 / 2) a 4 := by
  intro a
  have ha : a ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by simp [a])
  rw [mathieuExpSeriesPlus_eq (by norm_num) (by norm_num) (by norm_num) ha]
  intro heq
  exact besselSumPlusPolar_one_half_one_add_half_I_ne_hol (by linear_combination -heq)

/-- Existence of parameters $0 < \mu < 1$, $\lambda > 0$, and $a \in \Sigma_{\pi / 2}$ where
`` written with the polar expression $\hat{T}_\mu$ fails. -/
theorem exists_mathieuExpSeriesPlus_polar_ne :
    ∃ (μ : ℝ) (a : ℂ) (lam : ℝ),
      0 < μ ∧ μ < 1 ∧ 0 < lam ∧ a ∈ Complex.openSector (Real.pi / 2) ∧
        mathieuExpSeriesPlus μ a lam ≠
          1 / (2 * a ^ ((2 * μ : ℝ) : ℂ)) + laplaceMathieuIntegral μ a lam +
            branchIntegralPlus μ a lam + besselSumPlusPolar μ a lam :=
  ⟨1 / 2, 1 + (1 / 2 : ℂ) * Complex.I, 4, by norm_num, by norm_num, by norm_num,
    Complex.mem_openSector_pi_div_two_iff.mpr (by simp), mathieuExpSeriesPlus_polar_ne⟩

/-! ### 2. Stokes-Sector Failure Counterexample for $H_\mu^+(a; \lambda)$ (``) -/

private lemma exp_six_ge_hundred_local : (100 : ℝ) ≤ Real.exp 6 := by
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  calc (100 : ℝ) ≤ (2.7182818283 : ℝ) ^ 6 := by norm_num
    _ ≤ (Real.exp 1) ^ 6 := by gcongr
    _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num

private lemma exp_sin_div_sinh_counterexample_decomp {r t₀ t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    let w : ℂ := 1 + 2000 * Complex.I
    let a : ℂ := (r : ℂ) * w
    let α : ℝ := 4000000 - 2 * Real.pi
    let β : ℝ := 2000 + 4000 * Real.pi
    let u₀ : ℂ := -Complex.exp (((β * r * t₀ : ℝ) : ℂ) * Complex.I)
    let E : ℂ := Complex.exp (-(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I))
    let A : ℂ :=
      1 - Complex.exp (((-(8000000 * r * t) : ℝ) : ℂ) + (((4000 * r * t : ℝ) : ℂ) * Complex.I))
    let B : ℂ :=
      1 - Complex.exp
        (((-(2 * Real.pi * r * t) : ℝ) : ℂ) - (((4000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I))
    Complex.I * u₀ *
        (Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
          (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))) =
      ((Real.exp (α * r * t) : ℝ) : ℂ) * (E * A / B) := by
  intro w a α β u₀ E A B
  have ha_open : a ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by dsimp [a, w]; simp [hr])
  have hsh_ne : Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)) ≠ 0 :=
    sinh_pi_mul_ofReal_ne_zero ha_open ht
  have hz1 : 2000 * a * (t : ℂ) * Complex.I =
      ((-(4000000 * r * t) : ℝ) : ℂ) + (((2000 * r * t : ℝ) : ℂ) * Complex.I) := by
    dsimp [a, w]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hnz1 : -(2000 * a * (t : ℂ) * Complex.I) =
      (((4000000 * r * t : ℝ) : ℂ) - (((2000 * r * t : ℝ) : ℂ) * Complex.I)) := by
    dsimp [a, w]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hz2 : (Real.pi : ℂ) * a * (t : ℂ) =
      (((Real.pi * r * t : ℝ) : ℂ) + (((2000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I)) := by
    dsimp [a, w]; push_cast; ring
  have hsin_eq : Complex.I * Complex.sin (2000 * a * (t : ℂ)) =
      (Complex.exp (2000 * a * (t : ℂ) * Complex.I) -
        Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))) / 2 := by
    rw [Complex.sin]
    calc Complex.I * ((Complex.exp (-(2000 * a * (t : ℂ)) * Complex.I) -
            Complex.exp (2000 * a * (t : ℂ) * Complex.I)) * Complex.I / 2)
        = (Complex.I * Complex.I) * (Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) -
            Complex.exp (2000 * a * (t : ℂ) * Complex.I)) / 2 := by rw [neg_mul]; ring
      _ = (Complex.exp (2000 * a * (t : ℂ) * Complex.I) -
            Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))) / 2 := by
          rw [Complex.I_mul_I]; ring
  have hnum_fac :
      Complex.exp (2000 * a * (t : ℂ) * Complex.I) -
        Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) =
      -Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) * A := by
    have hexp_mul :
        Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) * A =
          Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) -
            Complex.exp (2000 * a * (t : ℂ) * Complex.I) := by
      dsimp [A]; rw [mul_sub, mul_one, ← Complex.exp_add, hnz1, hz1]
      congr 2; push_cast; ring
    rw [neg_mul, hexp_mul, neg_sub]
  have hden_fac :
      Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) -
        Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ))) =
      Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) * B := by
    have hexp_mul :
        Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) * B =
          Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) -
            Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ))) := by
      dsimp [B]; rw [mul_sub, mul_one, ← Complex.exp_add, hz2]
      congr 2; push_cast; ring
    exact hexp_mul.symm
  have hB_ne : B ≠ 0 := by
    intro hB0
    have hmul0 : Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) * B = 0 := by rw [hB0, mul_zero]
    rw [← hden_fac] at hmul0; apply hsh_ne; rw [Complex.sinh, hmul0, zero_div]
  have hlead :
      u₀ * (Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
        (-Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)))) /
        Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) =
      ((Real.exp (α * r * t) : ℝ) : ℂ) * E := by
    rw [show -(Real.pi : ℂ) * a * (t : ℂ) = -((Real.pi : ℂ) * a * (t : ℂ)) by ring, hz2, hnz1,
      Complex.ofReal_exp]
    dsimp [u₀, E, α, β]
    rw [mul_neg, mul_neg, neg_mul, neg_neg, div_eq_mul_inv, ← Complex.exp_neg]
    simp_rw [← Complex.exp_add]
    congr 1; push_cast; ring
  calc Complex.I * u₀ * (Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
          (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))))
      = u₀ * Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
          (Complex.I * Complex.sin (2000 * a * (t : ℂ))) /
          Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)) := by ring
    _ = u₀ * Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
          (-Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)) * A / 2) /
          (Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) * B / 2) := by
        rw [hsin_eq, hnum_fac, Complex.sinh, hden_fac]
    _ = (u₀ * (Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
          (-Complex.exp (-(2000 * a * (t : ℂ) * Complex.I)))) /
          Complex.exp ((Real.pi : ℂ) * a * (t : ℂ))) * (A / B) := by
        field_simp [Complex.exp_ne_zero _, hB_ne]
    _ = ((Real.exp (α * r * t) : ℝ) : ℂ) * (E * A / B) := by rw [hlead]; ring

private lemma re_phase_ratio_plus_ge_quarter {r t₀ t : ℝ} (hr : 2 ≤ r) (ht : 1 / 2 ≤ t)
    (ht0_le : t₀ ≤ t) (ht_diff : (2000 + 4000 * Real.pi) * r * (t - t₀) ≤ 1) :
    let β : ℝ := 2000 + 4000 * Real.pi
    let E : ℂ := Complex.exp (-(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I))
    let A : ℂ :=
      1 - Complex.exp (((-(8000000 * r * t) : ℝ) : ℂ) + (((4000 * r * t : ℝ) : ℂ) * Complex.I))
    let B : ℂ :=
      1 - Complex.exp
        (((-(2 * Real.pi * r * t) : ℝ) : ℂ) - (((4000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I))
    (1 / 4 : ℝ) ≤ (E * A / B).re := by
  intro β E A B
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  have hθ_nn : 0 ≤ β * r * (t - t₀) := mul_nonneg (by positivity) (sub_nonneg.mpr ht0_le)
  have hrt : 1 ≤ r * t := by nlinarith
  have hE_re : (7 / 25 : ℝ) ≤ E.re := by
    dsimp [E]
    rw [show -(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I) =
      (((-(β * r * (t - t₀)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero, Real.cos_neg]
    set θ := β * r * (t - t₀)
    have hb := Real.cos_bound (x := θ) (by rwa [abs_of_nonneg hθ_nn])
    rw [abs_of_nonneg hθ_nn] at hb
    have hsq : θ ^ 2 ≤ 1 := by nlinarith
    have h4 : θ ^ 4 ≤ 1 := by nlinarith [sq_nonneg θ]
    linarith [(abs_le.mp hb).1]
  have hE_norm : ‖E‖ = 1 := by
    dsimp [E]
    rw [show -(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I) =
      (((-(β * r * (t - t₀)) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hneg6 : Real.exp (-6) ≤ 1 / 100 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [exp_six_ge_hundred_local])
  have hA_sub : ‖A - 1‖ ≤ 1 / 100 := by
    dsimp [A]; rw [sub_sub_cancel_left, norm_neg, Complex.norm_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero]
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans hneg6
  have hB_sub : ‖B - 1‖ ≤ 1 / 100 := by
    dsimp [B]; rw [sub_sub_cancel_left, norm_neg, Complex.norm_exp]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.I_re, Complex.I_im, mul_zero]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    exact (Real.exp_le_exp.mpr (by nlinarith)).trans hneg6
  have hB_norm : 99 / 100 ≤ ‖B‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) B
    rw [norm_one] at h1
    have hrev : ‖(1 : ℂ) - B‖ = ‖B - 1‖ := norm_sub_rev 1 B
    linarith
  have hB_pos : 0 < ‖B‖ := by linarith
  have hdiff_norm : ‖E * A / B - E‖ ≤ 3 / 100 := by
    rw [show E * A / B - E = (E * (A - 1) - E * (B - 1)) / B by
      field_simp [norm_pos_iff.mp hB_pos]; ring, norm_div]
    have hnum : ‖E * (A - 1) - E * (B - 1)‖ ≤ 2 / 100 := by
      calc ‖E * (A - 1) - E * (B - 1)‖
          ≤ ‖E * (A - 1)‖ + ‖E * (B - 1)‖ := norm_sub_le _ _
        _ = 1 * ‖A - 1‖ + 1 * ‖B - 1‖ := by rw [norm_mul, norm_mul, hE_norm]
        _ ≤ 1 * (1 / 100) + 1 * (1 / 100) := by gcongr
        _ = 2 / 100 := by ring
    exact (div_le_div₀ (by norm_num) hnum (by norm_num) hB_norm).trans (by norm_num)
  have hre_diff : |(E * A / B).re - E.re| ≤ 3 / 100 := by
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hdiff_norm
  linarith [(abs_le.mp hre_diff).1]

private lemma norm_exp_sin_div_sinh_counterexample_le {r t : ℝ} (hr : 2 ≤ r) (ht : 0 < t) :
    let w : ℂ := 1 + 2000 * Complex.I
    let a : ℂ := (r : ℂ) * w
    let α : ℝ := 4000000 - 2 * Real.pi
    ‖Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
        (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))‖ ≤
      (if 1 / 2 ≤ Real.pi * r * t then (4 : ℝ) else 4002000) * Real.exp (α * r * t) := by
  intro w a α
  have hrt : 0 < r * t := mul_pos (by linarith) ht
  have hexp_pi_norm : ‖Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ))‖ =
      Real.exp (-Real.pi * r * t) := by
    rw [Complex.norm_exp]; congr 1
    dsimp [a, w]; simp [Complex.mul_re]
  have hsin_bd : ‖Complex.sin (2000 * a * (t : ℂ))‖ ≤ Real.exp (4000000 * r * t) := by
    rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have h1 : ‖Complex.exp (2000 * a * (t : ℂ) * Complex.I)‖ ≤ Real.exp (4000000 * r * t) := by
      rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
      have hre : (2000 * a * (t : ℂ) * Complex.I).re = -(4000000 * r * t) := by
        dsimp [a, w]
        simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [hre]; nlinarith
    have h2 : ‖Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))‖ = Real.exp (4000000 * r * t) := by
      rw [Complex.norm_exp]; congr 1
      dsimp [a, w]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
      ring
    calc ‖Complex.exp (-(2000 * a * (t : ℂ)) * Complex.I) -
            Complex.exp (2000 * a * (t : ℂ) * Complex.I)‖ / 2
        ≤ (‖Complex.exp (-(2000 * a * (t : ℂ) * Complex.I))‖ +
            ‖Complex.exp (2000 * a * (t : ℂ) * Complex.I)‖) / 2 := by
          rw [neg_mul]; gcongr; exact norm_sub_le _ _
      _ ≤ (Real.exp (4000000 * r * t) + Real.exp (4000000 * r * t)) / 2 := by rw [h2]; gcongr
      _ = Real.exp (4000000 * r * t) := by ring
  have hsinh_bd : Real.sinh (Real.pi * r * t) ≤
      ‖Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ := by
    rw [Complex.sinh, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Real.sinh_eq]
    refine div_le_div_of_nonneg_right ?_ zero_le_two
    calc Real.exp (Real.pi * r * t) - Real.exp (-(Real.pi * r * t))
        = ‖Complex.exp ((Real.pi : ℂ) * a * (t : ℂ))‖ -
            ‖Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ)))‖ := by
          rw [Complex.norm_exp, Complex.norm_exp]; congr 2 <;>
            (dsimp [a, w]; simp [Complex.mul_re])
      _ ≤ ‖Complex.exp ((Real.pi : ℂ) * a * (t : ℂ)) -
            Complex.exp (-((Real.pi : ℂ) * a * (t : ℂ)))‖ := norm_sub_norm_le _ _
  have hdiv_le : ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ ≤
      Real.exp (4000000 * r * t) / Real.sinh (Real.pi * r * t) := by
    rw [norm_div]
    exact div_le_div₀ (by positivity) hsin_bd
      (Real.sinh_pos_iff.mpr (by positivity [Real.pi_pos])) hsinh_bd
  rw [norm_mul, hexp_pi_norm]
  have hcomb : ∀ c : ℝ, Real.exp (-Real.pi * r * t) * (c * Real.exp ((4000000 - Real.pi) * r * t)) =
      c * Real.exp (α * r * t) := fun c ↦ by
    dsimp [α]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hmid : ‖Complex.sin (2000 * a * (t : ℂ)) /
      Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ ≤
      (if 1 / 2 ≤ Real.pi * r * t then (4 : ℝ) else 4002000) *
        Real.exp ((4000000 - Real.pi) * r * t) := by
    split_ifs with hbig
    · have hsh_low : (1 / 4 : ℝ) * Real.exp (Real.pi * r * t) ≤ Real.sinh (Real.pi * r * t) := by
        have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hneg1 : Real.exp (-(2 * (Real.pi * r * t))) ≤ 1 / 2 := by
          calc Real.exp (-(2 * (Real.pi * r * t))) ≤ Real.exp (-1) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
            _ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
        rw [Real.sinh_eq]
        have hfac : Real.exp (Real.pi * r * t) - Real.exp (-(Real.pi * r * t)) =
            Real.exp (Real.pi * r * t) * (1 - Real.exp (-(2 * (Real.pi * r * t)))) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
        rw [hfac]; nlinarith [Real.exp_pos (Real.pi * r * t)]
      calc ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖
          ≤ Real.exp (4000000 * r * t) / Real.sinh (Real.pi * r * t) := hdiv_le
        _ ≤ Real.exp (4000000 * r * t) / ((1 / 4 : ℝ) * Real.exp (Real.pi * r * t)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsh_low
        _ = 4 * Real.exp ((4000000 - Real.pi) * r * t) := by
            rw [show (4000000 - Real.pi) * r * t = 4000000 * r * t + -(Real.pi * r * t) by ring,
              Real.exp_add, Real.exp_neg]
            field_simp [(Real.exp_pos _).ne']
    · rw [not_le] at hbig
      have hhw : ‖w‖ ≤ 2001 := by
        dsimp [w]
        exact (norm_add_le (1 : ℂ) (2000 * Complex.I)).trans (by simp; norm_num)
      have ha_norm : ‖a‖ ≤ 2001 * r := by
        dsimp [a]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), mul_comm 2001 r]
        exact mul_le_mul_of_nonneg_left hhw (by linarith)
      have h2a : ‖(2000 : ℂ) * a‖ ≤ 2000 * (2001 * r) := by
        rw [norm_mul, show ‖(2000 : ℂ)‖ = 2000 by norm_num]; gcongr
      have hcos_bd : ∀ s ∈ uIoc (0 : ℝ) 1,
          ‖Complex.cos ((s : ℂ) * (2000 * a * (t : ℂ)))‖ ≤ Real.exp (4000000 * r * t) := by
        intro s hs
        rw [uIoc_of_le zero_le_one] at hs
        rw [Complex.cos, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have he1 : ‖Complex.exp ((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I)‖ ≤
            Real.exp (4000000 * r * t) := by
          rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
          have hre : ((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I).re =
              -(4000000 * r * t * s) := by dsimp [a, w]; simp [Complex.mul_re]; ring
          rw [hre]; nlinarith [hs.1, hs.2]
        have he2 : ‖Complex.exp (-((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I))‖ ≤
            Real.exp (4000000 * r * t) := by
          rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
          have hre : (-((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I)).re =
              4000000 * r * t * s := by dsimp [a, w]; simp [Complex.mul_re]; ring
          rw [hre]; nlinarith [hs.1, hs.2]
        have hsum := norm_add_le (Complex.exp ((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I))
          (Complex.exp (-((s : ℂ) * (2000 * a * (t : ℂ)) * Complex.I)))
        rw [neg_mul]; linarith
      have hsin_lin : ‖Complex.sin (2000 * a * (t : ℂ))‖ ≤
          2000 * (2001 * r) * t * Real.exp (4000000 * r * t) := by
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ Complex.sin ((s : ℂ) * (2000 * a * (t : ℂ))))
          (f' := fun s : ℝ ↦
            (2000 * a * (t : ℂ)) * Complex.cos ((s : ℂ) * (2000 * a * (t : ℂ))))
          (a := 0) (b := 1)
          (fun s _ ↦ by
            have hlin : HasDerivAt (fun x : ℝ ↦ (x : ℂ) * (2000 * a * (t : ℂ)))
                (2000 * a * (t : ℂ)) s := by
              simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (2000 * a * (t : ℂ))
            exact ((Complex.hasDerivAt_sin ((s : ℂ) * (2000 * a * (t : ℂ)))).comp s
              hlin).congr_deriv (mul_comm _ _))
          ((by fun_prop : Continuous fun s : ℝ ↦
            (2000 * a * (t : ℂ)) *
              Complex.cos ((s : ℂ) * (2000 * a * (t : ℂ)))).intervalIntegrable 0 1)
        simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.sin_zero,
          sub_zero] at hftc
        rw [← hftc]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := 2000 * (2001 * r) * t * Real.exp (4000000 * r * t)) fun s hs ↦ ?_).trans
          (by simp)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        have hcos_s := hcos_bd s hs
        have h2at : ‖(2000 : ℂ) * a‖ * t ≤ 2000 * (2001 * r) * t :=
          mul_le_mul_of_nonneg_right h2a ht.le
        exact mul_le_mul h2at hcos_s (norm_nonneg _) (by positivity)
      have hsh_ge : Real.pi * r * t ≤ ‖Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ :=
        (Real.self_le_sinh_iff.mpr (by positivity)).trans hsinh_bd
      have h4m_le : Real.exp (4000000 * r * t) ≤
          3 * Real.exp ((4000000 - Real.pi) * r * t) := by
        have he1 : Real.exp (Real.pi * r * t) ≤ 3 := by
          have : Real.exp (Real.pi * r * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
          linarith [Real.exp_one_lt_d9]
        have hexp_split : Real.exp (4000000 * r * t) =
            Real.exp (Real.pi * r * t) * Real.exp ((4000000 - Real.pi) * r * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_split]
        exact mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
      have hstep1 :
          ‖Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))‖ ≤
            (2000 * (2001 * r) * t * Real.exp (4000000 * r * t)) / (Real.pi * r * t) := by
        rw [norm_div]
        exact div_le_div₀ (by positivity) hsin_lin (by positivity) hsh_ge
      have hstep2 :
          (2000 * (2001 * r) * t * Real.exp (4000000 * r * t)) / (Real.pi * r * t) =
            (4002000 / Real.pi) * Real.exp (4000000 * r * t) := by
        have hr0 : r ≠ 0 := by linarith
        field_simp [Real.pi_ne_zero, hr0, ht.ne']; ring
      have hstep3 : (4002000 / Real.pi) * Real.exp (4000000 * r * t) ≤
          1334000 * (3 * Real.exp ((4000000 - Real.pi) * r * t)) := by
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have h1334 : 4002000 / Real.pi ≤ 1334000 := by rw [div_le_iff₀ Real.pi_pos]; linarith
        exact mul_le_mul h1334 h4m_le (Real.exp_pos _).le (by positivity)
      linarith
  have hmul := mul_le_mul_of_nonneg_left hmid (Real.exp_pos (-Real.pi * r * t)).le
  refine hmul.trans_eq ?_
  split_ifs <;> exact hcomb _

private lemma norm_branchIntegralPlus_counterexample_ge {r : ℝ} (hr : 2 ≤ r) :
    let w : ℂ := 1 + 2000 * Complex.I
    let α : ℝ := 4000000 - 2 * Real.pi
    let δ : ℝ := (1 / 20000 : ℝ) / r
    (1 / 3 : ℝ) * Real.sqrt δ * Real.exp (α * r * (1 - δ)) -
        (4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) -
        8004000 * Real.exp (α * r / 2) ≤
      ‖branchIntegralPlus (1 / 2) ((r : ℂ) * w) 2000‖ := by
  intro w α δ
  let a : ℂ := (r : ℂ) * w
  let β : ℝ := 2000 + 4000 * Real.pi
  let t₀ : ℝ := 1 - δ
  let u₀ : ℂ := -Complex.exp (((β * r * t₀ : ℝ) : ℂ) * Complex.I)
  have ha_open : a ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by dsimp [a, w]; simp; linarith)
  have hα_gt : (3999992 : ℝ) < α := by dsimp [α]; linarith [Real.pi_lt_four]
  have hα_pos : 0 < α := by linarith
  have hβ_lt : β < 18000 := by dsimp [β]; linarith [Real.pi_lt_four]
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < 1 / 20000 := by
    dsimp [δ]
    calc (1 / 20000 : ℝ) / r ≤ (1 / 20000) / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hr
      _ < 1 / 20000 := by norm_num
  have ht₀_gt : 1 / 2 < t₀ := by dsimp [t₀]; linarith
  have ht₀_pos : 0 < t₀ := by linarith
  have ht₀_le1 : t₀ ≤ 1 := by dsimp [t₀]; linarith
  let f : ℝ → ℂ := fun t ↦
    Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
      (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
      (((1 - t ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)
  have hf_int : IntegrableOn f (Set.Ioo 0 1) :=
    integrableOn_branchIntegralPlus_integrand (μ := 1 / 2) 2000 (by norm_num) ha_open
  have hbranch_eq : branchIntegralPlus (1 / 2) a 2000 = ∫ t in Set.Ioo (0 : ℝ) 1, f t := by
    dsimp [f]
    rw [branchIntegralPlus_def, show ((1 - 2 * (1 / 2 : ℝ) : ℝ) : ℂ) = 0 by norm_num,
      Complex.cpow_zero, one_mul]
    simp
  let g : ℝ → ℂ := fun t ↦ Complex.I * u₀ * f t
  have hg_int : IntegrableOn g (Set.Ioo 0 1) := hf_int.const_mul (Complex.I * u₀)
  have hu₀_norm : ‖Complex.I * u₀‖ = 1 := by
    dsimp [u₀]; rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have hnorm_ge : ∫ t in Set.Ioo (0 : ℝ) 1, (g t).re ≤ ‖branchIntegralPlus (1 / 2) a 2000‖ := by
    rw [hbranch_eq]
    calc ∫ t in Set.Ioo (0 : ℝ) 1, (g t).re
        = (∫ t in Set.Ioo (0 : ℝ) 1, g t).re := by
            simp_rw [← Complex.reCLM_apply]
            exact Complex.reCLM.integral_comp_comm hg_int
      _ ≤ ‖∫ t in Set.Ioo (0 : ℝ) 1, g t‖ := Complex.re_le_norm _
      _ = ‖Complex.I * u₀ * ∫ t in Set.Ioo (0 : ℝ) 1, f t‖ := by rw [integral_const_mul]
      _ = ‖∫ t in Set.Ioo (0 : ℝ) 1, f t‖ := by rw [norm_mul, hu₀_norm, one_mul]
  have hg_re_int : IntegrableOn (fun t : ℝ ↦ (g t).re) (Set.Ioo 0 1) :=
    Complex.reCLM.integrable_comp hg_int
  have hsplit :
      ∫ t in Set.Ioo (0 : ℝ) 1, (g t).re =
        (∫ t in Set.Ioo (0 : ℝ) t₀, (g t).re) + ∫ t in Set.Ioo t₀ 1, (g t).re := by
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) t₀) (Set.Ioo t₀ 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2.1
    have h1 := setIntegral_union hdisj measurableSet_Ioo
      (hg_re_int.mono_set (Ioo_subset_Ioo_right ht₀_le1))
      (hg_re_int.mono_set (Ioo_subset_Ioo_left ht₀_pos.le))
    have h2 : Set.Ioo (0 : ℝ) 1 \ {t₀} = Set.Ioo 0 t₀ ∪ Set.Ioo t₀ 1 := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_union]
      constructor
      · rintro ⟨⟨h0, h1x⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr ⟨hgt, h1x⟩
      · rintro (⟨h0, hlt⟩ | ⟨hgt, h1x⟩) <;> refine ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have h3 := setIntegral_sdiff (MeasurableSet.singleton t₀) hg_re_int
      (Set.singleton_subset_iff.mpr ⟨ht₀_pos, by dsimp [t₀]; linarith⟩)
    simp only [integral_singleton, Measure.real_def, measure_singleton, ENNReal.toReal_zero,
      zero_smul, sub_zero] at h3
    rw [← h1, ← h2, h3]
  have h_left :
      -(4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) - 8004000 * Real.exp (α * r / 2) ≤
        ∫ t in Set.Ioo (0 : ℝ) t₀, (g t).re := by
    have hsub : Set.Ioo (0 : ℝ) t₀ ⊆ Set.Ioo 0 1 := Ioo_subset_Ioo_right ht₀_le1
    let M₁ : ℝ := 4 / Real.sqrt δ
    let C₁ : ℝ := 8004000 * Real.exp (α * r / 2)
    have hM₁_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
    have hC₁_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hdom_int : IntegrableOn (fun t : ℝ ↦ M₁ * Real.exp (α * r * t) + C₁) (Set.Ioo 0 t₀) :=
      (((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id'))).integrableOn_Icc.mono_set Ioo_subset_Icc_self).add
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)))
    have hbd : ∀ t ∈ Set.Ioo (0 : ℝ) t₀, ‖g t‖ ≤ M₁ * Real.exp (α * r * t) + C₁ := by
      intro t ht
      have hq :
          ‖Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
              (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))‖ ≤
            (if 1 / 2 ≤ Real.pi * r * t then (4 : ℝ) else 4002000) * Real.exp (α * r * t) :=
        norm_exp_sin_div_sinh_counterexample_le hr ht.1
      dsimp only [g, f, M₁, C₁]
      rw [← mul_assoc, norm_mul, hu₀_norm, one_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (by nlinarith [ht.1, ht.2, ht₀_le1]) _),
        show -(Real.pi : ℂ) * (r : ℂ) * w * (t : ℂ) = -(Real.pi : ℂ) * a * (t : ℂ) by
          dsimp [a]; ring]
      split_ifs at hq with hbig
      · have hden : Real.sqrt δ ≤ (1 - t ^ 2) ^ (1 / 2 : ℝ) := by
          have h1 : δ ≤ 1 - t ^ 2 := by
            have h1t : δ ≤ 1 - t := by dsimp [t₀] at ht ⊢; linarith [ht.2]
            nlinarith [ht.1, ht.2, ht₀_le1]
          rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hδ_pos.le h1 (by norm_num)
        have h1 : ‖Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
              (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))‖ /
              (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ (4 / Real.sqrt δ) * Real.exp (α * r * t) := by
          calc ‖Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
                  (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))‖ /
                  (1 - t ^ 2) ^ (1 / 2 : ℝ)
              ≤ (4 * Real.exp (α * r * t)) / Real.sqrt δ :=
                div_le_div₀ (by positivity) hq (Real.sqrt_pos.mpr hδ_pos) hden
            _ = (4 / Real.sqrt δ) * Real.exp (α * r * t) := by ring
        exact h1.trans (le_add_of_nonneg_right hC₁_nn)
      · push Not at hbig
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have ht_half : t ≤ 1 / 2 := by nlinarith [ht.1, mul_pos (by linarith : (0 : ℝ) < r) ht.1]
        have hden : (1 / 2 : ℝ) ≤ (1 - t ^ 2) ^ (1 / 2 : ℝ) := by
          calc (1 / 2 : ℝ) = ((1 / 4 : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
                  Real.sqrt_sq (by norm_num)]
            _ ≤ (1 - t ^ 2) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (by norm_num) (by nlinarith [ht.1]) (by norm_num)
        have hexp : Real.exp (α * r * t) ≤ Real.exp (α * r / 2) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_pos hα_pos (show 0 < r by linarith)])
        have h2 : ‖Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
              (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))‖ /
              (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ 8004000 * Real.exp (α * r / 2) := by
          calc ‖Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
                  (Complex.sin (2000 * a * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))‖ /
                  (1 - t ^ 2) ^ (1 / 2 : ℝ)
              ≤ (4002000 * Real.exp (α * r * t)) / (1 / 2 : ℝ) :=
                div_le_div₀ (by positivity) hq (by norm_num) hden
            _ ≤ (4002000 * Real.exp (α * r / 2)) / (1 / 2 : ℝ) := by gcongr
            _ = 8004000 * Real.exp (α * r / 2) := by ring
        exact h2.trans (le_add_of_nonneg_left (mul_nonneg hM₁_nn (Real.exp_pos _).le))
    have hint_exp_le : ∫ t in Set.Ioo (0 : ℝ) t₀, Real.exp (α * r * t) ≤
        Real.exp (α * r * (1 - δ)) / (α * r) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ Real.exp (α * r * t) / (α * r))
        (f' := fun t : ℝ ↦ Real.exp (α * r * t))
        (a := 0) (b := t₀)
        (fun t _ ↦ by
          have hlin : HasDerivAt (fun x : ℝ ↦ α * r * x) (α * r) t := by
            simpa using (hasDerivAt_id' t).const_mul (α * r)
          refine ((hlin.exp).div_const (α * r)).congr_deriv ?_
          field_simp [hα_pos.ne', (show 0 < r by linarith).ne'])
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _)
      rw [intervalIntegral.integral_of_le ht₀_pos.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hftc
      rw [hftc]; dsimp [t₀]; linarith [show 0 ≤ Real.exp (α * r * 0) / (α * r) by positivity]
    have hnorm_le : ‖∫ t in Set.Ioo (0 : ℝ) t₀, g t‖ ≤
        (4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) +
          8004000 * Real.exp (α * r / 2) := by
      calc ‖∫ t in Set.Ioo (0 : ℝ) t₀, g t‖
          ≤ ∫ t in Set.Ioo (0 : ℝ) t₀, ‖g t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Set.Ioo (0 : ℝ) t₀, (M₁ * Real.exp (α * r * t) + C₁) :=
            setIntegral_mono_on (hg_int.mono_set hsub).norm hdom_int measurableSet_Ioo hbd
        _ = M₁ * (∫ t in Set.Ioo (0 : ℝ) t₀, Real.exp (α * r * t)) +
              (∫ _ in Set.Ioo (0 : ℝ) t₀, C₁) := by
            rw [integral_add (f := fun t : ℝ ↦ M₁ * Real.exp (α * r * t)) (g := fun _ : ℝ ↦ C₁)
              ((continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul continuous_id'))).integrableOn_Icc.mono_set
                  Ioo_subset_Icc_self)
              (integrableOn_const (hs := measure_Ioo_lt_top.ne)), integral_const_mul]
        _ ≤ M₁ * (Real.exp (α * r * (1 - δ)) / (α * r)) + 1 * C₁ := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht₀_pos.le, sub_zero]
            exact add_le_add (mul_le_mul_of_nonneg_left hint_exp_le hM₁_nn)
              (mul_le_mul_of_nonneg_right ht₀_le1 hC₁_nn)
        _ = (4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) +
              8004000 * Real.exp (α * r / 2) := by
              dsimp [M₁, C₁]
              rw [div_mul_div_comm, one_mul, mul_comm (Real.sqrt δ) (α * r)]; ring
    have hre_abs : |∫ t in Set.Ioo (0 : ℝ) t₀, (g t).re| ≤
        (4 / (α * r * Real.sqrt δ)) * Real.exp (α * r * (1 - δ)) +
          8004000 * Real.exp (α * r / 2) := by
      simp_rw [← Complex.reCLM_apply]
      rw [Complex.reCLM.integral_comp_comm (hg_int.mono_set hsub)]
      exact (Complex.abs_re_le_norm _).trans hnorm_le
    linarith [(abs_le.mp hre_abs).1]
  have h_right :
      (1 / 3 : ℝ) * Real.sqrt δ * Real.exp (α * r * (1 - δ)) ≤
        ∫ t in Set.Ioo t₀ 1, (g t).re := by
    have hsub : Set.Ioo t₀ 1 ⊆ Set.Ioo 0 1 := Ioo_subset_Ioo_left ht₀_pos.le
    let c₀ : ℝ := (1 / 6 : ℝ) * Real.exp (α * r * (1 - δ))
    have hdom_rpow : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) (Set.Ioo t₀ 1) := by
      have hi := (intervalIntegral.intervalIntegrable_rpow'
        (a := (0 : ℝ)) (b := 1 - t₀) (r := -(1 / 2 : ℝ)) (by norm_num)).comp_sub_left 1
      rw [sub_zero, sub_sub_cancel] at hi
      exact hi.2.mono_set Ioo_subset_Ioc_self
    have hpt_ge : ∀ t ∈ Set.Ioo t₀ 1, c₀ * (1 - t) ^ (-(1 / 2 : ℝ)) ≤ (g t).re := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
      have h1t2_pos : 0 < 1 - t ^ 2 := by nlinarith [ht_pos, ht.2]
      have hdecomp :=
        exp_sin_div_sinh_counterexample_decomp (r := r) (t₀ := t₀) (by linarith) ht_pos
      have hdiff_le : β * r * (t - t₀) ≤ 1 := by
        have hsub_δ : t - t₀ ≤ δ := by dsimp [t₀] at ht ⊢; linarith [ht.2]
        have hβδ : β * r * δ ≤ 1 := by
          dsimp [δ]; rw [mul_assoc, mul_div_cancel₀ _ (by linarith : r ≠ 0)]; linarith
        nlinarith [ht.1]
      have hre_q := re_phase_ratio_plus_ge_quarter hr (by linarith [ht.1]) ht.1.le hdiff_le
      have hg_eq : (g t).re = Real.exp (α * r * t) *
          (Complex.exp (-(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I)) *
            (1 - Complex.exp (((-(8000000 * r * t) : ℝ) : ℂ) +
              (((4000 * r * t : ℝ) : ℂ) * Complex.I))) /
            (1 - Complex.exp (((-(2 * Real.pi * r * t) : ℝ) : ℂ) -
              (((4000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I)))).re /
          (1 - t ^ 2) ^ (1 / 2 : ℝ) := by
        change (Complex.I * u₀ * (Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
          (Complex.sin (2000 * a * (t : ℂ)) /
            Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
          (((1 - t ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ))).re = _
        have hdecomp' : Complex.I * u₀ *
            (Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
              (Complex.sin (2000 * a * (t : ℂ)) /
                Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ)))) =
          ((Real.exp (α * r * t) : ℝ) : ℂ) *
            (Complex.exp (-(((β * r * (t - t₀) : ℝ) : ℂ) * Complex.I)) *
              (1 - Complex.exp (((-(8000000 * r * t) : ℝ) : ℂ) +
                (((4000 * r * t : ℝ) : ℂ) * Complex.I))) /
              (1 - Complex.exp (((-(2 * Real.pi * r * t) : ℝ) : ℂ) -
                (((4000 * Real.pi * r * t : ℝ) : ℂ) * Complex.I)))) := hdecomp
        rw [show Complex.I * u₀ * (Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
            (Complex.sin (2000 * a * (t : ℂ)) /
              Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))) /
            (((1 - t ^ 2) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
            ((((1 - t ^ 2) ^ (1 / 2 : ℝ))⁻¹ : ℝ) : ℂ) *
              (Complex.I * u₀ * (Complex.exp (-(Real.pi : ℂ) * a * (t : ℂ)) *
                (Complex.sin (2000 * a * (t : ℂ)) /
                  Complex.sinh ((Real.pi : ℂ) * a * (t : ℂ))))) by
            rw [Complex.ofReal_inv, div_eq_mul_inv]; ring,
          hdecomp', ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      have hexp_ge : Real.exp (α * r * (1 - δ)) ≤ Real.exp (α * r * t) := by
        have ht_ge : 1 - δ ≤ t := ht.1.le
        exact Real.exp_le_exp.mpr (by nlinarith [mul_pos hα_pos (show 0 < r by linarith)])
      have hden_le : (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) := by
        calc (1 - t ^ 2) ^ (1 / 2 : ℝ) ≤ ((9 / 4 : ℝ) * (1 - t)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow h1t2_pos.le (by nlinarith [ht_pos, ht.2]) (by norm_num)
          _ = ((9 / 4 : ℝ)) ^ (1 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by norm_num) h1t_pos.le
          _ = (3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ) := by
              rw [← Real.sqrt_eq_rpow, show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
      have hinv_ge : (2 / 3 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) ≤ ((1 - t ^ 2) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [Real.rpow_neg h1t_pos.le]
        calc (2 / 3 : ℝ) * ((1 - t) ^ (1 / 2 : ℝ))⁻¹
            = ((3 / 2 : ℝ) * (1 - t) ^ (1 / 2 : ℝ))⁻¹ := by ring
          _ ≤ ((1 - t ^ 2) ^ (1 / 2 : ℝ))⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos h1t2_pos _) hden_le
      rw [hg_eq, div_eq_mul_inv]; dsimp [c₀]
      calc (1 / 6 : ℝ) * Real.exp (α * r * (1 - δ)) * (1 - t) ^ (-(1 / 2 : ℝ))
          = (Real.exp (α * r * (1 - δ)) * (1 / 4 : ℝ)) *
              ((2 / 3 : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (Real.exp (α * r * t) * _) * ((1 - t ^ 2) ^ (1 / 2 : ℝ))⁻¹ :=
            mul_le_mul (mul_le_mul hexp_ge hre_q (by norm_num) (Real.exp_pos _).le) hinv_ge
              (by positivity) (by positivity)
    have hint_rpow : ∫ t in Set.Ioo t₀ 1, (1 - t) ^ (-(1 / 2 : ℝ)) = 2 * Real.sqrt δ := by
      have hi := integral_rpow (a := (0 : ℝ)) (b := 1 - t₀) (r := -(1 / 2 : ℝ))
        (Or.inl (by norm_num))
      have hic := (intervalIntegral.integral_comp_sub_left
        (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (1 : ℝ) (a := t₀) (b := 1)).trans (by
          simpa [Real.zero_rpow (by norm_num : (-(1 / 2 : ℝ) + 1) ≠ 0)] using hi)
      rw [intervalIntegral.integral_of_le ht₀_le1,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hic
      rw [hic, show (1 - t₀) = δ by dsimp [t₀]; ring,
        show (-2⁻¹ + 1 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]; ring
    calc (1 / 3 : ℝ) * Real.sqrt δ * Real.exp (α * r * (1 - δ))
        = c₀ * (2 * Real.sqrt δ) := by dsimp [c₀]; ring
      _ = ∫ t in Set.Ioo t₀ 1, c₀ * (1 - t) ^ (-(1 / 2 : ℝ)) := by
          rw [integral_const_mul, hint_rpow]
      _ ≤ ∫ t in Set.Ioo t₀ 1, (g t).re :=
          setIntegral_mono_on (hdom_rpow.const_mul c₀) (hg_re_int.mono_set hsub)
            measurableSet_Ioo hpt_ge
  linarith

/-- Stokes-sector failure counterexample for $H_\mu^+(a; \lambda)$ (``): for
$\mu = 1 / 2$, $\lambda = 2000$, and the ray $w = 1 + 2000 i \in \Sigma_{\pi / 2}$ with
$|\arg w| = \arctan 2000 > \arctan(2\pi / 2000)$, $H_{1/2}^+(r w; 2000)$ grows exponentially as
$r \to +\infty$ and therefore does not admit the Poincaré expansion (``) outside the
Stokes sector $|\arg a| < \arctan(2\pi / \lambda)$. -/
theorem not_hasPoincareExpansion_branchIntegralPlus_outside_stokes :
    let w : ℂ := 1 + 2000 * Complex.I
    w ∈ Complex.openSector (Real.pi / 2) ∧
      Real.arctan (2 * Real.pi / 2000) < |w.arg| ∧
      ¬ HasPoincareExpansion atTop
        (fun k (r : ℝ) ↦ ((r : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) + 2 * (k : ℝ) : ℝ) : ℂ))
        (fun r : ℝ ↦ branchIntegralPlus (1 / 2) ((r : ℂ) * w) 2000)
        (fun k ↦ (branchPlusAsympCoeff (1 / 2) 2000 k : ℂ)) 1 := by
  intro w
  have hw_open : w ∈ Complex.openSector (Real.pi / 2) :=
    Complex.mem_openSector_pi_div_two_iff.mpr (by dsimp [w]; simp)
  have hw_arg : Real.arctan (2 * Real.pi / 2000) < |w.arg| := by
    have hw_arg_eq : w.arg = Real.arctan 2000 := by
      have htan : Real.tan w.arg = 2000 := by rw [Complex.tan_arg]; dsimp [w]; simp
      have hmem := (Complex.mem_openSector_iff.mp hw_open).2
      rw [abs_lt] at hmem; rw [← htan, Real.arctan_tan hmem.1 hmem.2]
    rw [hw_arg_eq, abs_of_pos (Real.arctan_pos.mpr (by norm_num))]
    exact Real.arctan_strictMono (by linarith [Real.pi_lt_four])
  refine ⟨hw_open, hw_arg, fun hexp ↦ ?_⟩
  rw [Asymptotics.hasPoincareExpansion_iff, Asymptotics.isBigO_iff] at hexp
  obtain ⟨C, hC⟩ := hexp
  rw [eventually_atTop] at hC
  obtain ⟨R₀, hR₀⟩ := hC
  let α : ℝ := 4000000 - 2 * Real.pi
  have hα_gt : (3999992 : ℝ) < α := by dsimp [α]; linarith [Real.pi_lt_four]
  have hα_pos : 0 < α := by linarith
  let c₀ : ℂ := (branchPlusAsympCoeff (1 / 2) 2000 0 : ℂ)
  let R : ℝ := max (max R₀ 20000) (|C| + ‖c₀‖ + 1)
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left R₀ 20000).trans (le_max_left _ _)
  have hR_ge_20k : 20000 ≤ R := (le_max_right R₀ 20000).trans (le_max_left _ _)
  have hR_large : |C| + ‖c₀‖ + 1 ≤ R := le_max_right _ _
  have hbigO := hR₀ R hR_ge_R₀
  simp only [Finset.sum_range_one, Nat.cast_zero, mul_zero, add_zero, Nat.cast_one,
    smul_eq_mul] at hbigO
  have hwn_ge1 : 1 ≤ ‖w‖ := by
    have : w.re ≤ ‖w‖ := Complex.re_le_norm w
    have hwre : w.re = 1 := by dsimp [w]; simp
    linarith
  have hnorm_m1 : ‖((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real,
      show -(2 * (1 / 2 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hnorm_m3 : ‖((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) + 2 * (1 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_cpow_real,
      show -(2 * (1 / 2 : ℝ) + 2 * (1 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
  have hbranch_upp : ‖branchIntegralPlus (1 / 2) ((R : ℂ) * w) 2000‖ ≤ |C| + ‖c₀‖ := by
    have h1 := norm_sub_norm_le (branchIntegralPlus (1 / 2) ((R : ℂ) * w) 2000)
      (((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) : ℝ) : ℂ) * c₀)
    have h2 : C * ‖((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) + 2 * (1 : ℝ) : ℝ) : ℂ)‖ ≤ |C| :=
      (mul_le_mul (le_abs_self C) hnorm_m3 (norm_nonneg _) (abs_nonneg C)).trans
        (le_of_eq (mul_one _))
    have h3 : ‖((R : ℂ) * w) ^ (-(2 * (1 / 2 : ℝ) : ℝ) : ℂ) * c₀‖ ≤ ‖c₀‖ := by
      rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hnorm_m1 (norm_nonneg _)).trans
        (le_of_eq (one_mul _))
    linarith
  have hbranch_low := norm_branchIntegralPlus_counterexample_ge (by linarith : 2 ≤ R)
  dsimp only at hbranch_low
  let δ : ℝ := (1 / 20000 : ℝ) / R
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ_pos.le
  have hRδ : R * δ = 1 / 20000 := by dsimp [δ]; field_simp [(show 0 < R by linarith).ne']
  have hsqrt_ge : 1 ≤ R * Real.sqrt δ := by
    have hsq2 : 1 ≤ (R * Real.sqrt δ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_pos.le, show R ^ 2 * δ = R * (R * δ) by ring, hRδ]; linarith
    nlinarith [show 0 < R * Real.sqrt δ by positivity]
  have hlead_ge : (1 / (4 * R)) * Real.exp (α * R * (1 - δ)) ≤
      ((1 / 3 : ℝ) * Real.sqrt δ - 4 / (α * R * Real.sqrt δ)) * Real.exp (α * R * (1 - δ)) := by
    have h1 : 4 / (α * R * Real.sqrt δ) = (4 / (α * (1 / 20000))) * Real.sqrt δ := by
      rw [div_eq_iff (by positivity)]
      calc (4 : ℝ) = (4 / (α * (1 / 20000))) * (α * (R * (Real.sqrt δ * Real.sqrt δ))) := by
            rw [hsq, hRδ]; field_simp [hα_pos.ne']
        _ = (4 / (α * (1 / 20000))) * Real.sqrt δ * (α * R * Real.sqrt δ) := by ring
    have hsub_c : (1 / 4 : ℝ) ≤ (1 / 3 : ℝ) - 4 / (α * (1 / 20000)) := by
      have : 4 ≤ (1 / 12 : ℝ) * (α * (1 / 20000)) := by linarith
      have : 4 / (α * (1 / 20000)) ≤ 1 / 12 := (div_le_iff₀ (by positivity)).mpr this
      linarith
    have hcoeff : 1 / (4 * R) ≤ ((1 / 3 : ℝ) - 4 / (α * (1 / 20000))) * Real.sqrt δ := by
      rw [div_le_iff₀ (by linarith)]
      have hmul : (1 / 4 : ℝ) * 1 ≤ ((1 / 3 : ℝ) - 4 / (α * (1 / 20000))) * (R * Real.sqrt δ) :=
        mul_le_mul hsub_c hsqrt_ge zero_le_one (by linarith)
      linarith [show ((1 / 3 : ℝ) - 4 / (α * (1 / 20000))) * (R * Real.sqrt δ) =
        ((1 / 3 : ℝ) - 4 / (α * (1 / 20000))) * Real.sqrt δ * R by ring]
    rw [h1, ← sub_mul]
    exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  have hexp_gap : 8004001 * Real.exp (α * R / 2) ≤ (1 / (4 * R)) * Real.exp (α * R * (1 - δ)) := by
    have hsplit_exp : Real.exp (α * R * (1 - δ)) =
        Real.exp (α * R / 2) * Real.exp (α * R * (1 / 2 - δ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hδ_small : δ ≤ 1 / 100 := by dsimp [δ]; rw [div_le_iff₀ (by linarith)]; linarith
    have hy_ge : 1000000 * R ≤ α * R * (1 / 2 - δ) := by nlinarith
    have hbig_exp : 4 * (8004001 * R) ≤ Real.exp (α * R * (1 / 2 - δ)) := by
      have hy2 := Real.add_one_le_exp (α * R * (1 / 2 - δ) / 2)
      have hsq_exp : Real.exp (α * R * (1 / 2 - δ)) =
          Real.exp (α * R * (1 / 2 - δ) / 2) * Real.exp (α * R * (1 / 2 - δ) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsq_exp]; nlinarith
    rw [hsplit_exp, ← mul_assoc, one_div, inv_mul_eq_div, div_mul_eq_mul_div,
      le_div_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (α * R / 2)]
  have hexp_half_gt : |C| + ‖c₀‖ + 1 ≤ Real.exp (α * R / 2) := by
    have := Real.add_one_le_exp (α * R / 2); nlinarith
  linarith

end Papers.arxiv_2111_09623

end

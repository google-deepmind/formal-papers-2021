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

public import Papers.arxiv_2111_09623.ContourRepresentations

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sectorial Holomorphy of Branch-Point Integrals

This module establishes in Lean with standard Lean axioms the holomorphy of the branch-point
integrals `branchIntegralMinus` ($H_\mu^-$) and `branchIntegralPlus` ($H_\mu^+$) on the open right
half-plane sector $\Sigma_{\pi / 2} = \{a \in \mathbb{C} : |\arg a| < \pi / 2\}$ for all $\mu < 1$
and $\lambda \in \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2111_09623.analyticOnNhd_branchIntegralMinus`,
  `Papers.arxiv_2111_09623.analyticOnNhd_branchIntegralPlus`: holomorphy on $\Sigma_{\pi / 2}$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Sections 2.1 and 3
  (``, lines 206–207, 279, 309, 356).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

private lemma norm_sinh_ge_of_re_pos {z : ℂ} (hz : 0 ≤ z.re) : z.re ≤ ‖Complex.sinh z‖ :=
  (Real.self_le_sinh_iff.mpr hz).trans
    ((le_abs_self (Real.sinh z.re)).trans (abs_sinh_re_le_norm_sinh z))

private lemma norm_cosh_le_cosh_norm (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.cosh ‖z‖ := by
  have h1 : Complex.cosh z = Complex.cos (z * Complex.I) := (Complex.cos_mul_I z).symm
  have h2 : ‖Complex.cos (z * Complex.I)‖ ≤ Real.cosh (z * Complex.I).im := norm_cos_le_cosh_im _
  have him : (z * Complex.I).im = z.re := by simp
  rw [h1]
  rw [him] at h2
  exact h2.trans (Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (norm_nonneg z)]; exact Complex.abs_re_le_norm z))

private def branchKer (d : ℕ) (lam : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ)) *
    (Complex.sin ((lam : ℂ) * w * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ)))

private def branchKerDeriv (d : ℕ) (lam : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  let e := Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ))
  let s := Complex.sin ((lam : ℂ) * w * (t : ℂ))
  let c := Complex.cos ((lam : ℂ) * w * (t : ℂ))
  let sh := Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ))
  let ch := Complex.cosh ((Real.pi : ℂ) * w * (t : ℂ))
  (t : ℂ) * e * (-(d : ℂ) * (Real.pi : ℂ) * (s / sh) +
    ((lam : ℂ) * (c / sh) - (Real.pi : ℂ) * ((s * ch) / (sh * sh))))

private lemma integrableOn_branchKer_aux {d : ℕ} (lam : ℝ) {μ : ℝ} (hμ : μ < 1) {w : ℂ}
    (hw : w ∈ Complex.openSector (Real.pi / 2)) :
    IntegrableOn (fun t : ℝ ↦ branchKer d lam w t / (((1 - t ^ 2) ^ μ : ℝ) : ℂ)) (Ioo 0 1) := by
  have hint := integrableOn_branchIntegralMinus_integrand lam hμ hw
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ)))
      (Ioo 0 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ))).continuousOn
  refine hint.norm.mono' ?_ ?_
  · refine ((hcont.aestronglyMeasurable measurableSet_Ioo).mul hint.aestronglyMeasurable).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp [branchKer]; ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hre : 0 < w.re := Complex.mem_openSector_pi_div_two_iff.mp hw
    have hexp_le : ‖Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp]
      refine Real.exp_le_one_iff.mpr ?_
      have hre' : (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ)).re =
          -((d : ℝ) * Real.pi * w.re * t) := by simp [Complex.mul_re]
      rw [hre']
      have h0 : 0 ≤ (d : ℝ) * Real.pi * w.re * t :=
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) Real.pi_pos.le) hre.le) ht.1.le
      linarith
    have heq : branchKer d lam w t / (((1 - t ^ 2) ^ μ : ℝ) : ℂ) =
        Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ)) *
          ((Complex.sin ((lam : ℂ) * w * (t : ℂ)) / Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ))) /
            (((1 - t ^ 2) ^ μ : ℝ) : ℂ)) := by dsimp [branchKer]; ring
    rw [heq, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hexp_le

private lemma hasDerivAt_branchKer {d : ℕ} (lam : ℝ) {w : ℂ}
    (hw : w ∈ Complex.openSector (Real.pi / 2)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun z : ℂ ↦ branchKer d lam z t) (branchKerDeriv d lam w t) w := by
  have hsh_ne : Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ)) ≠ 0 :=
    sinh_pi_mul_ofReal_ne_zero hw ht
  have hd_e : HasDerivAt (fun z : ℂ ↦ Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ)))
      ((-(d : ℂ) * (Real.pi : ℂ) * (t : ℂ)) *
        Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ))) w := by
    have hl : HasDerivAt (fun z : ℂ ↦ -(d : ℂ) * (Real.pi : ℂ) * z * (t : ℂ))
        (-(d : ℂ) * (Real.pi : ℂ) * (t : ℂ)) w := by
      have h1 : HasDerivAt (fun z : ℂ ↦ (-(d : ℂ) * (Real.pi : ℂ) * (t : ℂ)) * z)
          (-(d : ℂ) * (Real.pi : ℂ) * (t : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul (-(d : ℂ) * (Real.pi : ℂ) * (t : ℂ))
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)
    exact (hl.cexp).congr_deriv (mul_comm _ _)
  have hd_s : HasDerivAt (fun z : ℂ ↦ Complex.sin ((lam : ℂ) * z * (t : ℂ)))
      ((lam : ℂ) * (t : ℂ) * Complex.cos ((lam : ℂ) * w * (t : ℂ))) w := by
    have hl : HasDerivAt (fun z : ℂ ↦ (lam : ℂ) * z * (t : ℂ)) ((lam : ℂ) * (t : ℂ)) w := by
      have h1 : HasDerivAt (fun z : ℂ ↦ ((lam : ℂ) * (t : ℂ)) * z) ((lam : ℂ) * (t : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul ((lam : ℂ) * (t : ℂ))
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)
    exact (hl.csin).congr_deriv (mul_comm _ _)
  have hd_sh : HasDerivAt (fun z : ℂ ↦ Complex.sinh ((Real.pi : ℂ) * z * (t : ℂ)))
      ((Real.pi : ℂ) * (t : ℂ) * Complex.cosh ((Real.pi : ℂ) * w * (t : ℂ))) w := by
    have hl : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z * (t : ℂ)) ((Real.pi : ℂ) * (t : ℂ)) w := by
      have h1 : HasDerivAt (fun z : ℂ ↦ ((Real.pi : ℂ) * (t : ℂ)) * z)
          ((Real.pi : ℂ) * (t : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul ((Real.pi : ℂ) * (t : ℂ))
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by ring)
    exact ((Complex.hasDerivAt_sinh _).comp w hl).congr_deriv (mul_comm _ _)
  have hd_q := hd_s.div hd_sh hsh_ne
  refine (hd_e.mul hd_q).congr_deriv ?_
  dsimp [branchKerDeriv]
  field_simp [hsh_ne]

private lemma norm_branchKerDeriv_le {d : ℕ} {lam r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    {w : ℂ} (hw_re : r ≤ w.re) (hw_norm : ‖w‖ ≤ R) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ‖branchKerDeriv d lam w t‖ ≤
      (d : ℝ) * (|lam| * R * Real.cosh (|lam| * R) / r) +
        |lam| * Real.cosh (|lam| * R) / (Real.pi * r) +
        |lam| * R * Real.cosh (|lam| * R) * Real.cosh (Real.pi * R) / (Real.pi * r ^ 2) := by
  have hre_pos : 0 < w.re := hr.trans_le hw_re
  have hpi_wt : r * Real.pi * t ≤ ‖Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ))‖ := by
    have h2 : ((Real.pi : ℂ) * w * (t : ℂ)).re = Real.pi * w.re * t := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_im, add_zero, mul_zero]
    have h1 := norm_sinh_ge_of_re_pos (z := (Real.pi : ℂ) * w * (t : ℂ))
      (by rw [h2]; positivity)
    rw [h2] at h1
    have h3 : r * Real.pi * t ≤ Real.pi * w.re * t := by
      calc r * Real.pi * t = Real.pi * r * t := by ring
        _ ≤ Real.pi * w.re * t := by gcongr
    exact h3.trans h1
  have hsh_pos : 0 < r * Real.pi * t := by positivity
  have hexp_le : ‖Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp]
    refine Real.exp_le_one_iff.mpr ?_
    have hre' : (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ)).re =
        -((d : ℝ) * Real.pi * w.re * t) := by simp [Complex.mul_re]
    rw [hre']
    have h0 : 0 ≤ (d : ℝ) * Real.pi * w.re * t :=
      mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) Real.pi_pos.le) hre_pos.le) ht0.le
    linarith
  have hlam_norm : ‖(lam : ℂ) * w * (t : ℂ)‖ ≤ |lam| * R * t := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw_norm (abs_nonneg lam)) ht0.le
  have hlam_R : ‖(lam : ℂ) * w * (t : ℂ)‖ ≤ |lam| * R :=
    hlam_norm.trans (mul_le_of_le_one_right (by positivity) ht1.le)
  have hpi_R : ‖(Real.pi : ℂ) * w * (t : ℂ)‖ ≤ Real.pi * R := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h1 : Real.pi * ‖w‖ * t ≤ Real.pi * R * 1 := by gcongr
    linarith
  have hcosh_lam : Real.cosh ‖(lam : ℂ) * w * (t : ℂ)‖ ≤ Real.cosh (|lam| * R) :=
    Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hlam_R)
  have hsin_le : ‖Complex.sin ((lam : ℂ) * w * (t : ℂ))‖ ≤
      |lam| * R * Real.cosh (|lam| * R) * t := by
    have hs := norm_sin_le_norm_mul_cosh ((lam : ℂ) * w * (t : ℂ))
    have hc : 0 ≤ Real.cosh ‖(lam : ℂ) * w * (t : ℂ)‖ := (Real.cosh_pos _).le
    have hp : ‖(lam : ℂ) * w * (t : ℂ)‖ * Real.cosh ‖(lam : ℂ) * w * (t : ℂ)‖ ≤
        (|lam| * R * t) * Real.cosh (|lam| * R) :=
      mul_le_mul hlam_norm hcosh_lam hc (by positivity)
    linarith
  have hcos_le : ‖Complex.cos ((lam : ℂ) * w * (t : ℂ))‖ ≤ Real.cosh (|lam| * R) := by
    refine (norm_cos_le_cosh_im _).trans ?_
    have him : |((lam : ℂ) * w * (t : ℂ)).im| ≤ |lam| * R :=
      (Complex.abs_im_le_norm _).trans hlam_R
    exact Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg (by positivity : 0 ≤ |lam| * R)])
  have hcosh_pi_le : ‖Complex.cosh ((Real.pi : ℂ) * w * (t : ℂ))‖ ≤ Real.cosh (Real.pi * R) :=
    (norm_cosh_le_cosh_norm _).trans (Real.cosh_le_cosh.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact hpi_R))
  have hdiv_s : ‖Complex.sin ((lam : ℂ) * w * (t : ℂ)) /
      Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ))‖ ≤
      |lam| * R * Real.cosh (|lam| * R) / (Real.pi * r) := by
    rw [norm_div]
    have h1 := div_le_div₀ (by positivity) hsin_le hsh_pos hpi_wt
    have heq : (|lam| * R * Real.cosh (|lam| * R) * t) / (r * Real.pi * t) =
        |lam| * R * Real.cosh (|lam| * R) / (Real.pi * r) := by
      field_simp [ht0.ne', hr.ne', Real.pi_ne_zero]
    exact h1.trans_eq heq
  have ht_s_div : t * ‖Complex.cos ((lam : ℂ) * w * (t : ℂ)) /
      Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ))‖ ≤ Real.cosh (|lam| * R) / (Real.pi * r) := by
    rw [norm_div]
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) hcos_le hsh_pos hpi_wt) ht0.le
    have heq : t * (Real.cosh (|lam| * R) / (r * Real.pi * t)) =
        Real.cosh (|lam| * R) / (Real.pi * r) := by
      field_simp [ht0.ne', hr.ne', Real.pi_ne_zero]
    exact h1.trans_eq heq
  have ht_sch_div : t * ‖(Complex.sin ((lam : ℂ) * w * (t : ℂ)) *
      Complex.cosh ((Real.pi : ℂ) * w * (t : ℂ))) /
      (Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ)) *
        Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ)))‖ ≤
      |lam| * R * Real.cosh (|lam| * R) * Real.cosh (Real.pi * R) / (Real.pi ^ 2 * r ^ 2) := by
    rw [norm_div, norm_mul, norm_mul]
    have hnum : ‖Complex.sin ((lam : ℂ) * w * (t : ℂ))‖ *
        ‖Complex.cosh ((Real.pi : ℂ) * w * (t : ℂ))‖ ≤
        (|lam| * R * Real.cosh (|lam| * R) * t) * Real.cosh (Real.pi * R) :=
      mul_le_mul hsin_le hcosh_pi_le (norm_nonneg _) (by positivity)
    have hden_lb : (r * Real.pi * t) * (r * Real.pi * t) ≤
        ‖Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ))‖ *
          ‖Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ))‖ :=
      mul_le_mul hpi_wt hpi_wt hsh_pos.le (norm_nonneg _)
    have hq := div_le_div₀ (by positivity) hnum (mul_pos hsh_pos hsh_pos) hden_lb
    have hm := mul_le_mul_of_nonneg_left hq ht0.le
    have heq : t * (((|lam| * R * Real.cosh (|lam| * R) * t) * Real.cosh (Real.pi * R)) /
        ((r * Real.pi * t) * (r * Real.pi * t))) =
        |lam| * R * Real.cosh (|lam| * R) * Real.cosh (Real.pi * R) / (Real.pi ^ 2 * r ^ 2) *
          (1 : ℝ) := by
      field_simp [ht0.ne', hr.ne', Real.pi_ne_zero]
    rw [heq, mul_one] at hm
    exact hm
  dsimp [branchKerDeriv]
  set e := Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * w * (t : ℂ))
  set s := Complex.sin ((lam : ℂ) * w * (t : ℂ))
  set c := Complex.cos ((lam : ℂ) * w * (t : ℂ))
  set sh := Complex.sinh ((Real.pi : ℂ) * w * (t : ℂ))
  set ch := Complex.cosh ((Real.pi : ℂ) * w * (t : ℂ))
  have hsplit : (t : ℂ) * e * (-(d : ℂ) * (Real.pi : ℂ) * (s / sh) +
      ((lam : ℂ) * (c / sh) - (Real.pi : ℂ) * ((s * ch) / (sh * sh)))) =
      e * (-(d : ℂ) * (Real.pi : ℂ) * (t : ℂ) * (s / sh) +
        ((lam : ℂ) * ((t : ℂ) * (c / sh)) -
          (Real.pi : ℂ) * ((t : ℂ) * ((s * ch) / (sh * sh))))) := by
    ring
  rw [hsplit, norm_mul]
  have hn1 : ‖-(d : ℂ) * (Real.pi : ℂ) * (t : ℂ) * (s / sh)‖ ≤
      (d : ℝ) * (|lam| * R * Real.cosh (|lam| * R) / r) := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h1 : (d : ℝ) * Real.pi * t * ‖s / sh‖ ≤
        (d : ℝ) * Real.pi * 1 * (|lam| * R * Real.cosh (|lam| * R) / (Real.pi * r)) := by
      gcongr
    have heq : (d : ℝ) * Real.pi * 1 * (|lam| * R * Real.cosh (|lam| * R) / (Real.pi * r)) =
        (d : ℝ) * (|lam| * R * Real.cosh (|lam| * R) / r) := by
      field_simp [hr.ne', Real.pi_ne_zero]
    exact h1.trans_eq heq
  have hn2 : ‖(lam : ℂ) * ((t : ℂ) * (c / sh))‖ ≤
      |lam| * Real.cosh (|lam| * R) / (Real.pi * r) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg ht0.le]
    have h1 := mul_le_mul_of_nonneg_left ht_s_div (abs_nonneg lam)
    linarith [show |lam| * (Real.cosh (|lam| * R) / (Real.pi * r)) =
      |lam| * Real.cosh (|lam| * R) / (Real.pi * r) by ring]
  have hn3 : ‖(Real.pi : ℂ) * ((t : ℂ) * ((s * ch) / (sh * sh)))‖ ≤
      |lam| * R * Real.cosh (|lam| * R) * Real.cosh (Real.pi * R) / (Real.pi * r ^ 2) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_real, Real.norm_of_nonneg ht0.le]
    have h1 := mul_le_mul_of_nonneg_left ht_sch_div Real.pi_pos.le
    have heq : Real.pi * (|lam| * R * Real.cosh (|lam| * R) * Real.cosh (Real.pi * R) /
        (Real.pi ^ 2 * r ^ 2)) =
        |lam| * R * Real.cosh (|lam| * R) * Real.cosh (Real.pi * R) / (Real.pi * r ^ 2) := by
      field_simp [Real.pi_ne_zero, hr.ne']
    exact h1.trans_eq heq
  have htri : ‖-(d : ℂ) * (Real.pi : ℂ) * (t : ℂ) * (s / sh) +
      ((lam : ℂ) * ((t : ℂ) * (c / sh)) -
        (Real.pi : ℂ) * ((t : ℂ) * ((s * ch) / (sh * sh))))‖ ≤
      (d : ℝ) * (|lam| * R * Real.cosh (|lam| * R) / r) +
        |lam| * Real.cosh (|lam| * R) / (Real.pi * r) +
        |lam| * R * Real.cosh (|lam| * R) * Real.cosh (Real.pi * R) / (Real.pi * r ^ 2) := by
    have h1 := norm_add_le (-(d : ℂ) * (Real.pi : ℂ) * (t : ℂ) * (s / sh))
      ((lam : ℂ) * ((t : ℂ) * (c / sh)) - (Real.pi : ℂ) * ((t : ℂ) * ((s * ch) / (sh * sh))))
    have h2 := norm_sub_le ((lam : ℂ) * ((t : ℂ) * (c / sh)))
      ((Real.pi : ℂ) * ((t : ℂ) * ((s * ch) / (sh * sh))))
    linarith
  exact (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans (by linarith)

private lemma analyticOnNhd_branchIntegral_aux {d : ℕ} {μ : ℝ} (hμ : μ < 1) (lam : ℝ) :
    AnalyticOnNhd ℂ
      (fun a : ℂ ↦ a ^ ((1 - 2 * μ : ℝ) : ℂ) *
        ∫ t in Ioo (0 : ℝ) 1, branchKer d lam a t / (((1 - t ^ 2) ^ μ : ℝ) : ℂ))
      (Complex.openSector (Real.pi / 2)) := by
  have hI_diff : DifferentiableOn ℂ
      (fun a : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1,
        branchKer d lam a t / (((1 - t ^ 2) ^ μ : ℝ) : ℂ))
      {a : ℂ | 0 < a.re} := by
    intro a₀ (ha₀ : 0 < a₀.re)
    let r : ℝ := a₀.re / 2
    have hr_def : r = a₀.re / 2 := rfl
    have hr : 0 < r := half_pos ha₀
    let R : ℝ := ‖a₀‖ + r
    have hR : 0 < R := by positivity
    let s : Set ℂ := Metric.ball a₀ r
    have hs_sub : ∀ w ∈ s, r ≤ w.re ∧ ‖w‖ ≤ R := fun w hw ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hre_diff : a₀.re - w.re ≤ ‖w - a₀‖ := by
        rw [norm_sub_rev, ← Complex.sub_re]
        exact (abs_le.mp (Complex.abs_re_le_norm (a₀ - w))).2
      have hnorm : ‖w‖ ≤ ‖a₀‖ + r := by
        have ht := norm_add_le (w - a₀) a₀
        rw [sub_add_cancel] at ht
        linarith
      exact ⟨by linarith [hr_def], hnorm⟩
    let M : ℝ := (d : ℝ) * (|lam| * R * Real.cosh (|lam| * R) / r) +
      |lam| * Real.cosh (|lam| * R) / (Real.pi * r) +
      |lam| * R * Real.cosh (|lam| * R) * Real.cosh (Real.pi * R) / (Real.pi * r ^ 2)
    have hM_nn : 0 ≤ M := by positivity
    let bound : ℝ → ℝ := fun t ↦ M / (1 - t ^ 2) ^ μ
    have hint_neg : IntegrableOn (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ)) (Ioo 0 1) := by
      have hint_sub : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (-μ)) (Ioo 0 1) := by
        rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-μ)) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        simpa using h1.symm.comp_sub_left 1
      have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (1 - t ^ 2) ^ (-μ))
          (volume.restrict (Ioo 0 1)) := by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        exact (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun t ht ↦
          Or.inl (by dsimp; nlinarith [ht.1, ht.2])
      refine (hint_sub.const_mul (max 1 (2 ^ (-μ)))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hsub_pos : 0 < 1 - t := sub_pos.mpr ht.2
      have hadd_pos : 0 < 1 + t := by linarith [ht.1]
      have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hfac : (1 - t ^ 2) ^ (-μ) = (1 + t) ^ (-μ) * (1 - t) ^ (-μ) := by
        rw [show 1 - t ^ 2 = (1 + t) * (1 - t) by ring, Real.mul_rpow hadd_pos.le hsub_pos.le]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq_pos.le _), hfac]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hsub_pos.le _)
      rcases le_or_gt 0 (-μ) with hneg | hneg
      · exact (Real.rpow_le_rpow hadd_pos.le (by linarith [ht.2]) hneg).trans (le_max_right _ _)
      · exact ((Real.rpow_le_rpow_of_exponent_le (by linarith [ht.1]) hneg.le).trans_eq
          (Real.rpow_zero _)).trans (le_max_left _ _)
    have hbound_int : IntegrableOn bound (Ioo 0 1) := by
      refine IntegrableOn.congr_fun (hint_neg.const_mul M) (fun t ht ↦ ?_) measurableSet_Ioo
      have hsq_pos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      dsimp [bound]
      rw [div_eq_mul_inv, Real.rpow_neg hsq_pos.le]
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioo (0 : ℝ) 1)) (s := s)
      (F := fun w t ↦ branchKer d lam w t / (((1 - t ^ 2) ^ μ : ℝ) : ℂ))
      (F' := fun w t ↦ branchKerDeriv d lam w t / (((1 - t ^ 2) ^ μ : ℝ) : ℂ))
      (bound := bound)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
        have hw_sec : w ∈ Complex.openSector (Real.pi / 2) :=
          Complex.mem_openSector_pi_div_two_iff.mpr (hr.trans_le (hs_sub w hw).1)
        exact (integrableOn_branchKer_aux lam hμ hw_sec).aestronglyMeasurable)
      (integrableOn_branchKer_aux lam hμ (Complex.mem_openSector_pi_div_two_iff.mpr ha₀))
      (by
        have hcont_F' : ContinuousOn
            (fun t : ℝ ↦ branchKerDeriv d lam a₀ t / (((1 - t ^ 2) ^ μ : ℝ) : ℂ)) (Ioo 0 1) := by
          refine ContinuousOn.div ?_ ?_ fun t ht ↦
            Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) μ).ne'
          · have hc_e : Continuous (fun t : ℝ ↦
                Complex.exp (-(d : ℂ) * (Real.pi : ℂ) * a₀ * (t : ℂ))) := by fun_prop
            have hc_s : Continuous (fun t : ℝ ↦ Complex.sin ((lam : ℂ) * a₀ * (t : ℂ))) := by
              fun_prop
            have hc_c : Continuous (fun t : ℝ ↦ Complex.cos ((lam : ℂ) * a₀ * (t : ℂ))) := by
              fun_prop
            have hc_sh : Continuous (fun t : ℝ ↦ Complex.sinh ((Real.pi : ℂ) * a₀ * (t : ℂ))) := by
              fun_prop
            have hc_ch : Continuous (fun t : ℝ ↦ Complex.cosh ((Real.pi : ℂ) * a₀ * (t : ℂ))) := by
              fun_prop
            have hne : ∀ t ∈ Ioo (0 : ℝ) 1,
                Complex.sinh ((Real.pi : ℂ) * a₀ * (t : ℂ)) ≠ 0 := fun t ht ↦
              sinh_pi_mul_ofReal_ne_zero (Complex.mem_openSector_pi_div_two_iff.mpr ha₀) ht.1
            refine ((Complex.continuous_ofReal.continuousOn.mul hc_e.continuousOn).mul ?_)
            refine (continuousOn_const.mul (hc_s.continuousOn.div hc_sh.continuousOn hne)).add
              ((continuousOn_const.mul (hc_c.continuousOn.div hc_sh.continuousOn hne)).sub
                (continuousOn_const.mul ((hc_s.continuousOn.mul hc_ch.continuousOn).div
                  (hc_sh.continuousOn.mul hc_sh.continuousOn) fun t ht ↦
                  mul_ne_zero (hne t ht) (hne t ht))))
          · exact Complex.continuous_ofReal.comp_continuousOn <|
              (continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun t ht ↦
                Or.inl (by dsimp; nlinarith [ht.1, ht.2])
        exact hcont_F'.aestronglyMeasurable measurableSet_Ioo)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht w hw
        have ⟨hw_re, hw_norm⟩ := hs_sub w hw
        have hpos : 0 < (1 - t ^ 2) ^ μ := Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) μ
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le]
        exact div_le_div_of_nonneg_right
          (norm_branchKerDeriv_le hr hR hw_re hw_norm ht.1 ht.2) hpos.le)
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht w hw
        have hw_sec : w ∈ Complex.openSector (Real.pi / 2) :=
          Complex.mem_openSector_pi_div_two_iff.mpr (hr.trans_le (hs_sub w hw).1)
        exact (hasDerivAt_branchKer lam hw_sec ht.1).div_const _)).2
    exact hd.differentiableAt.differentiableWithinAt
  have hI_ana : AnalyticOnNhd ℂ
      (fun a : ℂ ↦ ∫ t in Ioo (0 : ℝ) 1, branchKer d lam a t / (((1 - t ^ 2) ^ μ : ℝ) : ℂ))
      (Complex.openSector (Real.pi / 2)) :=
    (hI_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)).mono fun w hw ↦
      Complex.mem_openSector_pi_div_two_iff.mp hw
  have hpow_ana : AnalyticOnNhd ℂ (fun a : ℂ ↦ a ^ ((1 - 2 * μ : ℝ) : ℂ))
      (Complex.openSector (Real.pi / 2)) := fun w hw ↦
    analyticAt_id.cpow analyticAt_const
      (Complex.openSector_subset_slitPlane
        (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi) hw)
  exact hpow_ana.mul hI_ana

/-- Holomorphy of $a \mapsto H_\mu^-(a; \lambda)$ on $\Sigma_{\pi / 2}$ for $\mu < 1$ and any
$\lambda \in \mathbb{R}$. -/
@[fun_prop]
theorem analyticOnNhd_branchIntegralMinus {μ : ℝ} (hμ : μ < 1) (lam : ℝ) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ branchIntegralMinus μ a lam)
      (Complex.openSector (Real.pi / 2)) := by
  refine (analyticOnNhd_branchIntegral_aux (d := 0) hμ lam).congr
    (Complex.isOpen_openSector (Real.pi / 2)) fun a _ ↦ ?_
  rw [branchIntegralMinus_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp [branchKer]

/-- Holomorphy of $a \mapsto H_\mu^+(a; \lambda)$ on $\Sigma_{\pi / 2}$ for $\mu < 1$ and any
$\lambda \in \mathbb{R}$. -/
@[fun_prop]
theorem analyticOnNhd_branchIntegralPlus {μ : ℝ} (hμ : μ < 1) (lam : ℝ) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ branchIntegralPlus μ a lam)
      (Complex.openSector (Real.pi / 2)) := by
  refine (analyticOnNhd_branchIntegral_aux (d := 1) hμ lam).congr
    (Complex.isOpen_openSector (Real.pi / 2)) fun a _ ↦ ?_
  rw [branchIntegralPlus_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  simp [branchKer]


end Papers.arxiv_2111_09623

end

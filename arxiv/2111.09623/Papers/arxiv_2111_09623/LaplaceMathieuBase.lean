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

public import PaperLib.Analysis.Asymptotics.SectorCauchy
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Foundations of the Laplace–Mathieu Integral $J_\mu(a; \lambda)$

This module defines in Lean with standard axioms the Laplace–Mathieu integral
$$J_\mu(a; \lambda) = \int_0^\infty \frac{e^{-\lambda t}}{(t^2 + a^2)^\mu}\,\mathrm{d}t$$
and proves its basic analytic properties:

1. Absolute integrability and holomorphy of $a \mapsto J_\mu(a; \lambda)$ on the open right
   half-plane sector $\Sigma_{\pi / 2}$ for all $\mu \in \mathbb{R}$ and $\lambda > 0$.
2. Exact beta-function evaluation of $(t^2 + 1)^{-\alpha}$ on $(0, \infty)$ for $\alpha > 1 / 2$
   and the $\lambda = 0$ evaluation
   $J_\mu(a; 0) = \frac{\sqrt{\pi}\,\Gamma(\mu - 1/2)}{2 a^{2\mu - 1}\Gamma(\mu)}$ for
   $\mu > 1 / 2$, together with non-integrability for $\mu \le 1 / 2$.

## Main declarations

* `Papers.arxiv_2111_09623.laplaceMathieuIntegral`,
  `Papers.arxiv_2111_09623.laplaceMathieuIntegral_def`.
* `Papers.arxiv_2111_09623.integrableOn_laplaceMathieuIntegral`,
  `Papers.arxiv_2111_09623.analyticOnNhd_laplaceMathieuIntegral`.
* `Papers.arxiv_2111_09623.laplaceMathieuIntegral_zero`,
  `Papers.arxiv_2111_09623.not_integrableOn_laplaceMathieuIntegral_zero_of_le_half`.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`):
  - Section 3 (``, lines 301–302): definition of $J_\mu(a; \lambda)$.
  - Section 4 (lines 477–481): closed form of $J_\mu(a; 0)$ for $\mu > 1 / 2$ and
    non-integrability for $\mu \le 1 / 2$.

## Formalization Notes

* In Section 4 (lines 478–481), the evaluation
  $J_\mu(a; 0) = \sqrt{\pi}\,\Gamma(\mu - 1 / 2) / (2 a^{2\mu - 1} \Gamma(\mu))$ requires
  $\mu > 1 / 2$ for convergence of $\int_0^\infty (t^2 + a^2)^{-\mu}\,\mathrm{d}t$ at infinity
  rather than merely $\mu > 0$; this sharpness is proved in
  `not_integrableOn_laplaceMathieuIntegral_zero_of_le_half`.
-/

public section

noncomputable section

open Filter Set MeasureTheory Asymptotics
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-- The Laplace–Mathieu integral
$J_\mu(a; \lambda) = \int_0^\infty e^{-\lambda t} / (t^2 + a^2)^\mu\,\mathrm{d}t$. -/
noncomputable def laplaceMathieuIntegral (μ : ℝ) (a : ℂ) (lam : ℝ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ),
    Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)

/-- Unfolding formula for `laplaceMathieuIntegral`. -/
theorem laplaceMathieuIntegral_def (μ : ℝ) (a : ℂ) (lam : ℝ) :
    laplaceMathieuIntegral μ a lam =
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ) := by
  rfl

lemma re_mul_norm_le_norm_sq_add_sq (z : ℂ) (t : ℝ) :
    z.re * ‖z‖ ≤ ‖(t : ℂ) ^ 2 + z ^ 2‖ := by
  have hsq : (z.re * ‖z‖) ^ 2 ≤ ‖(t : ℂ) ^ 2 + z ^ 2‖ ^ 2 := by
    have hlhs : (z.re * ‖z‖) ^ 2 = z.re ^ 2 * (z.re ^ 2 + z.im ^ 2) := by
      rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]; ring
    have hrhs : ‖(t : ℂ) ^ 2 + z ^ 2‖ ^ 2 =
        (t ^ 2 + z.re ^ 2 - z.im ^ 2) ^ 2 + (2 * z.re * z.im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hlhs, hrhs]
    have hdiff : ((t ^ 2 + z.re ^ 2 - z.im ^ 2) ^ 2 + (2 * z.re * z.im) ^ 2) -
        z.re ^ 2 * (z.re ^ 2 + z.im ^ 2) =
        (t ^ 2 - z.im ^ 2) ^ 2 + 2 * t ^ 2 * z.re ^ 2 + z.re ^ 2 * z.im ^ 2 := by ring
    linarith [sq_nonneg (t ^ 2 - z.im ^ 2), mul_nonneg (sq_nonneg t) (sq_nonneg z.re),
      mul_nonneg (sq_nonneg z.re) (sq_nonneg z.im)]
  nlinarith [norm_nonneg ((t : ℂ) ^ 2 + z ^ 2), norm_nonneg z]

lemma norm_sq_add_sq_mem_slitPlane {w : ℂ} (hw : 0 < w.re) (t : ℝ) :
    (t : ℂ) ^ 2 + w ^ 2 ∈ Complex.slitPlane := by
  have h2 : w ^ 2 ∈ Complex.openSector (Real.pi / 2 + Real.pi / 2) := by
    rw [sq]; exact Complex.mul_mem_openSector_add
      (Complex.mem_openSector_pi_div_two_iff.mpr hw)
      (Complex.mem_openSector_pi_div_two_iff.mpr hw) (by linarith [Real.pi_pos])
  rw [add_halves] at h2
  have hsp : w ^ 2 ∈ Complex.slitPlane := Complex.openSector_subset_slitPlane le_rfl h2
  rw [Complex.mem_slitPlane_iff] at hsp ⊢
  rcases hsp with hre | him
  · left; simp only [Complex.add_re, sq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hre ⊢; nlinarith [sq_nonneg t]
  · right; simpa [sq] using him

private lemma norm_inv_sq_add_sq_cpow_le {w : ℂ} (hw : 0 < w.re) (μ : ℝ) (t : ℝ) :
    ‖(((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹‖ ≤
      max ((w.re * ‖w‖) ^ (-μ)) ((t ^ 2 + ‖w‖ ^ 2) ^ (-μ)) := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hw
  have hlow : 0 < w.re * ‖w‖ := mul_pos hw hwn
  have hne : (t : ℂ) ^ 2 + w ^ 2 ≠ 0 :=
    Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw t)
  have hnorm_pos : 0 < ‖(t : ℂ) ^ 2 + w ^ 2‖ := norm_pos_iff.mpr hne
  have hcpow : ‖(((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹‖ = ‖(t : ℂ) ^ 2 + w ^ 2‖ ^ (-μ) := by
    rw [norm_inv, Complex.norm_cpow_real, Real.rpow_neg hnorm_pos.le]
  rw [hcpow]
  rcases le_or_gt 0 μ with hμ | hμ
  · refine (Real.rpow_le_rpow_of_nonpos hlow (re_mul_norm_le_norm_sq_add_sq w t)
      (by linarith)).trans (le_max_left _ _)
  · have hupp : ‖(t : ℂ) ^ 2 + w ^ 2‖ ≤ t ^ 2 + ‖w‖ ^ 2 :=
      (norm_add_le _ _).trans (by simp [norm_pow, Complex.norm_real, sq_abs])
    exact (Real.rpow_le_rpow hnorm_pos.le hupp (by linarith)).trans (le_max_right _ _)

lemma integrableOn_exp_neg_mul_one_add_sq_pow {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * (t ^ 2 + 1) ^ M) (Ioi 0) := by
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.range (M + 1),
      (M.choose j : ℝ) * (t ^ (2 * j) * Real.exp (-lam * t))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ by
      have hg := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2 * (j : ℝ)) (b := lam)
        (by linarith [j.cast_nonneg (α := ℝ)]) one_pos hlam).const_mul (M.choose j : ℝ)
      exact hg.congr (Eventually.of_forall fun t ↦ by
        dsimp; rw [Real.rpow_one, show (2 * (j : ℝ)) = ((2 * j : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast])
  refine hsum.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, mul_one, ← pow_mul, mul_comm 2 j]; ring

/-- Absolute integrability of the integrand of `laplaceMathieuIntegral μ a lam` on $(0, \infty)$
for every $\mu \in \mathbb{R}$, $\lambda > 0$, and $a \in \Sigma_{\pi / 2}$. -/
theorem integrableOn_laplaceMathieuIntegral (μ : ℝ) {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ))
      (Ioi 0) := by
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  set M : ℕ := ⌈max 0 (-μ)⌉₊
  have hM : max 0 (-μ) ≤ (M : ℝ) := Nat.le_ceil _
  set C : ℝ := max ((a.re * ‖a‖) ^ (-μ)) (max 1 (‖a‖ ^ 2) ^ (-μ))
  refine ((integrableOn_exp_neg_mul_one_add_sq_pow hlam M).const_mul C).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-(lam : ℂ) * (t : ℂ))).continuousOn.div
      ?_ fun t _ ↦ ?_
    · intro t _
      exact (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2 + a ^ 2).continuousAt).cpow
        continuousAt_const (Complex.mem_slitPlane_iff.mp
          (norm_sq_add_sq_mem_slitPlane hre t))).continuousWithinAt
    · have hne := Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hre t)
      rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [div_eq_mul_inv, norm_mul, Complex.norm_exp,
      show (-(lam : ℂ) * (t : ℂ)).re = -lam * t by simp]
    have hbd := norm_inv_sq_add_sq_cpow_le hre μ t
    have hpow : ‖(((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ))⁻¹‖ ≤ C * (t ^ 2 + 1) ^ M := by
      have h1 : (a.re * ‖a‖) ^ (-μ) ≤ C * (t ^ 2 + 1) ^ M := by
        have h1M : 1 ≤ (t ^ 2 + 1) ^ M := one_le_pow₀ (by linarith [sq_nonneg t])
        calc (a.re * ‖a‖) ^ (-μ) ≤ C := le_max_left _ _
          _ ≤ C * (t ^ 2 + 1) ^ M := le_mul_of_one_le_right (by positivity) h1M
      have h2 : (t ^ 2 + ‖a‖ ^ 2) ^ (-μ) ≤ C * (t ^ 2 + 1) ^ M := by
        rcases le_or_gt 0 μ with hμ | hμ
        · have ha_pos : 0 < a.re * ‖a‖ :=
            mul_pos hre (norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre)
          have hle1 : (t ^ 2 + ‖a‖ ^ 2) ^ (-μ) ≤ (a.re * ‖a‖) ^ (-μ) :=
            Real.rpow_le_rpow_of_nonpos ha_pos
              (by nlinarith [Complex.re_le_norm a, sq_nonneg t]) (by linarith)
          exact hle1.trans h1
        · have hmax_ge : 1 ≤ max 1 (‖a‖ ^ 2) := le_max_left _ _
          have hbase : t ^ 2 + ‖a‖ ^ 2 ≤ max 1 (‖a‖ ^ 2) * (t ^ 2 + 1) := by
            have : ‖a‖ ^ 2 ≤ max 1 (‖a‖ ^ 2) := le_max_right _ _
            nlinarith [sq_nonneg t]
          have hr1 : (t ^ 2 + ‖a‖ ^ 2) ^ (-μ) ≤
              (max 1 (‖a‖ ^ 2)) ^ (-μ) * (t ^ 2 + 1) ^ (-μ) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
          have hr2 : (t ^ 2 + 1) ^ (-μ) ≤ (t ^ 2 + 1) ^ M := by
            rw [← Real.rpow_natCast (t ^ 2 + 1) M]
            exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t])
              (hM.trans' (le_max_right 0 _))
          have hr3 : (max 1 (‖a‖ ^ 2)) ^ (-μ) ≤ C := le_max_right _ _
          calc (t ^ 2 + ‖a‖ ^ 2) ^ (-μ) ≤ (max 1 (‖a‖ ^ 2)) ^ (-μ) * (t ^ 2 + 1) ^ (-μ) := hr1
            _ ≤ C * (t ^ 2 + 1) ^ M :=
                mul_le_mul hr3 hr2 (by positivity) (by positivity)
      exact hbd.trans (max_le h1 h2)
    calc Real.exp (-lam * t) * ‖(((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ))⁻¹‖
        ≤ Real.exp (-lam * t) * (C * (t ^ 2 + 1) ^ M) :=
          mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = C * (Real.exp (-lam * t) * (t ^ 2 + 1) ^ M) := by ring

/-- Holomorphy of $a \mapsto J_\mu(a; \lambda)$ on the open right half-plane sector
$\Sigma_{\pi / 2}$ for every $\mu \in \mathbb{R}$ and $\lambda > 0$. -/
@[fun_prop]
theorem analyticOnNhd_laplaceMathieuIntegral (μ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    AnalyticOnNhd ℂ (fun a : ℂ ↦ laplaceMathieuIntegral μ a lam)
      (Complex.openSector (Real.pi / 2)) := by
  have hdiff : DifferentiableOn ℂ (fun a : ℂ ↦ laplaceMathieuIntegral μ a lam)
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
        calc ‖w‖ = ‖(w - a₀) + a₀‖ := by ring_nf
          _ ≤ ‖w - a₀‖ + ‖a₀‖ := norm_add_le _ _
          _ ≤ ‖a₀‖ + r := by linarith
      exact ⟨by linarith [hr_def], hnorm⟩
    let M : ℕ := ⌈max 0 (-μ)⌉₊
    have hM : max 0 (-μ) ≤ (M : ℝ) := Nat.le_ceil _
    let C₀ : ℝ := max ((r * r) ^ (-μ)) (max 1 (R ^ 2) ^ (-μ))
    let C : ℝ := 2 * |μ| * R / (r * r) * C₀
    let bound : ℝ → ℝ := fun t ↦ C * (Real.exp (-lam * t) * (t ^ 2 + 1) ^ M)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (s := s)
      (F := fun w t ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))
      (F' := fun w t ↦
        -2 * (μ : ℂ) * w * Complex.exp (-(lam : ℂ) * (t : ℂ)) /
          ((t : ℂ) ^ 2 + w ^ 2) ^ ((μ + 1 : ℝ) : ℂ))
      (bound := bound)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
        have hw0 : 0 < w.re := hr.trans_le (hs_sub w hw).1
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (by fun_prop : Continuous fun t : ℝ ↦
            Complex.exp (-(lam : ℂ) * (t : ℂ))).continuousOn.div ?_ fun t _ ↦ ?_
        · intro t _
          exact (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2 + w ^ 2).continuousAt).cpow
            continuousAt_const (Complex.mem_slitPlane_iff.mp
              (norm_sq_add_sq_mem_slitPlane hw0 t))).continuousWithinAt
        · have hne := Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw0 t)
          rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _)
      (integrableOn_laplaceMathieuIntegral μ hlam (Complex.mem_openSector_pi_div_two_iff.mpr ha₀))
      (by
        have hF'_int := (integrableOn_laplaceMathieuIntegral (μ + 1) hlam
          (Complex.mem_openSector_pi_div_two_iff.mpr ha₀)).const_mul (-2 * (μ : ℂ) * a₀)
        exact (hF'_int.congr (Eventually.of_forall fun t ↦ by
          dsimp; rw [Complex.ofReal_add, Complex.ofReal_one]; ring)).1)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w hw
        have ⟨hw_re, hw_norm⟩ := hs_sub w hw
        have hw0 : 0 < w.re := hr.trans_le hw_re
        have hne : (t : ℂ) ^ 2 + w ^ 2 ≠ 0 :=
          Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw0 t)
        have hlow : r * r ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := by
          have hrn : r ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
          calc r * r ≤ w.re * ‖w‖ := mul_le_mul hw_re hrn hr.le (hr.le.trans hw_re)
            _ ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := re_mul_norm_le_norm_sq_add_sq w t
        have hcpow_split : ((t : ℂ) ^ 2 + w ^ 2) ^ ((μ + 1 : ℝ) : ℂ) =
            ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ) * ((t : ℂ) ^ 2 + w ^ 2) := by
          rw [Complex.ofReal_add, Complex.ofReal_one, Complex.cpow_add _ _ hne, Complex.cpow_one]
        have hrew : -2 * (μ : ℂ) * w * Complex.exp (-(lam : ℂ) * (t : ℂ)) /
              (((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ) * ((t : ℂ) ^ 2 + w ^ 2)) =
            (-2 * (μ : ℂ) * w / ((t : ℂ) ^ 2 + w ^ 2)) *
              (Complex.exp (-(lam : ℂ) * (t : ℂ)) * (((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹) := by
          have hpow_ne : ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ) ≠ 0 := by
            rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
          field_simp [hne, hpow_ne]
        rw [hcpow_split, hrew,
          norm_mul, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, norm_mul, Complex.norm_exp,
          show (-(lam : ℂ) * (t : ℂ)).re = -lam * t by simp]
        have hpref : 2 * |μ| * ‖w‖ / ‖(t : ℂ) ^ 2 + w ^ 2‖ ≤ 2 * |μ| * R / (r * r) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hlow
        have hinv_le : ‖(((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹‖ ≤ C₀ * (t ^ 2 + 1) ^ M := by
          have hbd := norm_inv_sq_add_sq_cpow_le hw0 μ t
          have h1 : (w.re * ‖w‖) ^ (-μ) ≤ C₀ * (t ^ 2 + 1) ^ M := by
            have h1M : 1 ≤ (t ^ 2 + 1) ^ M := one_le_pow₀ (by linarith [sq_nonneg t])
            rcases le_or_gt 0 μ with hμ | hμ
            · have hle : (w.re * ‖w‖) ^ (-μ) ≤ (r * r) ^ (-μ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity)
                  (mul_le_mul hw_re (hw_re.trans (Complex.re_le_norm w)) hr.le
                    (hr.le.trans hw_re)) (by linarith)
              exact hle.trans ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) h1M))
            · have hle : (w.re * ‖w‖) ^ (-μ) ≤ (R * R) ^ (-μ) :=
                Real.rpow_le_rpow (by positivity)
                  (mul_le_mul ((Complex.abs_re_le_norm w).trans hw_norm |>.trans' (le_abs_self _))
                    hw_norm (norm_nonneg w) hR.le) (by linarith)
              have hR1 : (R * R) ^ (-μ) ≤ max 1 (R ^ 2) ^ (-μ) := by
                rw [← sq]
                exact Real.rpow_le_rpow (sq_nonneg R) (le_max_right 1 (R ^ 2)) (by linarith)
              exact (hle.trans hR1).trans
                ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) h1M))
          have h2 : (t ^ 2 + ‖w‖ ^ 2) ^ (-μ) ≤ C₀ * (t ^ 2 + 1) ^ M := by
            rcases le_or_gt 0 μ with hμ | hμ
            · have hle : (t ^ 2 + ‖w‖ ^ 2) ^ (-μ) ≤ (r * r) ^ (-μ) :=
                Real.rpow_le_rpow_of_nonpos (by positivity)
                  (by nlinarith [sq_nonneg t, hw_re.trans (Complex.re_le_norm w)]) (by linarith)
              have h1M : 1 ≤ (t ^ 2 + 1) ^ M := one_le_pow₀ (by linarith [sq_nonneg t])
              exact hle.trans ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) h1M))
            · have hbase : t ^ 2 + ‖w‖ ^ 2 ≤ max 1 (R ^ 2) * (t ^ 2 + 1) := by
                have h1m : 1 ≤ max 1 (R ^ 2) := le_max_left _ _
                have hRm : ‖w‖ ^ 2 ≤ max 1 (R ^ 2) :=
                  (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2).trans (le_max_right _ _)
                nlinarith [sq_nonneg t]
              have hr1 : (t ^ 2 + ‖w‖ ^ 2) ^ (-μ) ≤ max 1 (R ^ 2) ^ (-μ) * (t ^ 2 + 1) ^ (-μ) := by
                rw [← Real.mul_rpow (by positivity) (by positivity)]
                exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
              have hr2 : (t ^ 2 + 1) ^ (-μ) ≤ (t ^ 2 + 1) ^ M := by
                rw [← Real.rpow_natCast (t ^ 2 + 1) M]
                exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t])
                  (hM.trans' (le_max_right 0 _))
              exact hr1.trans (mul_le_mul (le_max_right _ _) hr2 (by positivity) (by positivity))
          exact hbd.trans (max_le h1 h2)
        dsimp only [bound, C]
        calc 2 * |μ| * ‖w‖ / ‖(t : ℂ) ^ 2 + w ^ 2‖ *
              (Real.exp (-lam * t) * ‖(((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹‖)
            ≤ (2 * |μ| * R / (r * r)) * (Real.exp (-lam * t) * (C₀ * (t ^ 2 + 1) ^ M)) :=
              mul_le_mul hpref (mul_le_mul_of_nonneg_left hinv_le (Real.exp_pos _).le)
                (by positivity) (by positivity)
          _ = 2 * |μ| * R / (r * r) * C₀ * (Real.exp (-lam * t) * (t ^ 2 + 1) ^ M) := by ring)
      ((integrableOn_exp_neg_mul_one_add_sq_pow hlam M).const_mul C)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w hw
        have hw0 : 0 < w.re := hr.trans_le (hs_sub w hw).1
        have hsp := norm_sq_add_sq_mem_slitPlane hw0 t
        have hd_base : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ 2 + z ^ 2) (2 * w) w :=
          ((hasDerivAt_pow 2 w).const_add _).congr_deriv (by ring)
        have hd_cpow : HasDerivAt (fun z : ℂ ↦ ((t : ℂ) ^ 2 + z ^ 2) ^ (-(μ : ℂ)))
            ((-(μ : ℂ)) * ((t : ℂ) ^ 2 + w ^ 2) ^ (-(μ : ℂ) - 1) * (2 * w)) w := by
          have hc := ((hasDerivAt_id ((t : ℂ) ^ 2 + w ^ 2)).cpow_const (c := -(μ : ℂ)) hsp).comp w
            hd_base
          exact hc.congr_deriv (by rw [id_eq]; ring)
        have hfun : (fun z : ℂ ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) /
              ((t : ℂ) ^ 2 + z ^ 2) ^ (μ : ℂ)) =
            fun z ↦ Complex.exp (-(lam : ℂ) * (t : ℂ)) * ((t : ℂ) ^ 2 + z ^ 2) ^ (-(μ : ℂ)) := by
          ext z; rw [div_eq_mul_inv, Complex.cpow_neg]
        rw [hfun]
        refine (hd_cpow.const_mul _).congr_deriv ?_
        have heq : (-(μ : ℂ) - 1) = -((μ + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.cpow_neg, ← div_eq_mul_inv]; ring)).2
    exact hd.differentiableAt.differentiableWithinAt
  have heq : {a : ℂ | 0 < a.re} = Complex.openSector (Real.pi / 2) := by
    ext a; rw [Set.mem_ofPred_eq, Complex.mem_openSector_pi_div_two_iff]
  rw [heq] at hdiff
  exact hdiff.analyticOnNhd (Complex.isOpen_openSector (Real.pi / 2))

lemma real_integral_sq_add_one_rpow_neg {α : ℝ} (hα : 1 / 2 < α) :
    IntegrableOn (fun t : ℝ ↦ (t ^ 2 + 1) ^ (-α)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), (t ^ 2 + 1) ^ (-α) =
        Real.sqrt Real.pi * Real.Gamma (α - 1 / 2) / (2 * Real.Gamma α) := by
  have himg : (fun u : ℝ ↦ ((u⁻¹ - 1) ^ (1 / 2 : ℝ))) '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      exact Real.rpow_pos_of_pos (sub_pos.mpr (one_lt_inv_iff₀.mpr ⟨hu0, hu1⟩)) _
    · intro ht
      have hpos : 0 < t ^ 2 + 1 := by positivity
      refine ⟨(t ^ 2 + 1)⁻¹, ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ (by nlinarith)⟩, ?_⟩
      rw [inv_inv, add_sub_cancel_right, ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
      simp
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun v : ℝ ↦ (v⁻¹ - 1) ^ (1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * u ^ (-2 : ℝ) * (u⁻¹ - 1) ^ (-1 / 2 : ℝ)) (Ioo 0 1) u := by
    intro u hu
    have hu1 : 0 < u⁻¹ - 1 := sub_pos.mpr (one_lt_inv_iff₀.mpr hu)
    have h1 : HasDerivAt (fun v : ℝ ↦ v⁻¹ - 1) (-(u ^ 2)⁻¹) u :=
      (hasDerivAt_inv hu.1.ne').sub_const 1
    have h2 : HasDerivAt (fun v : ℝ ↦ (v⁻¹ - 1) ^ (1 / 2 : ℝ))
        ((-(u ^ 2)⁻¹) * (1 / 2 : ℝ) * (u⁻¹ - 1) ^ (1 / 2 - 1 : ℝ)) u :=
      h1.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hu1.ne')
    refine (h2.congr_deriv ?_).hasDerivWithinAt
    rw [show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num,
      show (u : ℝ) ^ (-2 : ℝ) = ((u ^ 2)⁻¹ : ℝ) by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.1.le, Real.rpow_natCast]]
    ring
  have hinj : InjOn (fun v : ℝ ↦ (v⁻¹ - 1) ^ (1 / 2 : ℝ)) (Ioo 0 1) := by
    intro u hu v hv huv
    have hu1 : 0 < u⁻¹ - 1 := sub_pos.mpr (one_lt_inv_iff₀.mpr hu)
    have hv1 : 0 < v⁻¹ - 1 := sub_pos.mpr (one_lt_inv_iff₀.mpr hv)
    have hsq : ((u⁻¹ - 1) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = ((v⁻¹ - 1) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
      dsimp only at huv; rw [huv]
    rw [← Real.rpow_mul hu1.le, ← Real.rpow_mul hv1.le, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
      Real.rpow_one, Real.rpow_one] at hsq
    have hinv : u⁻¹ = v⁻¹ := by linarith
    exact inv_injective hinv
  have hbeta_int : IntegrableOn (fun u : ℝ ↦ (1 / 2 : ℝ) * (u ^ ((α - 1 / 2) - 1) *
      (1 - u) ^ ((1 / 2 : ℝ) - 1))) (Ioo 0 1) :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
      (a := α - 1 / 2) (b := 1 / 2)).mpr ⟨by linarith, by norm_num⟩).const_mul (1 / 2)
  have hcongr_pt : ∀ u ∈ Ioo (0 : ℝ) 1,
      |(-1 / 2 : ℝ) * u ^ (-2 : ℝ) * (u⁻¹ - 1) ^ (-1 / 2 : ℝ)| •
        (((u⁻¹ - 1) ^ (1 / 2 : ℝ)) ^ 2 + 1) ^ (-α) =
      (1 / 2 : ℝ) * (u ^ ((α - 1 / 2) - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hu1 : 0 < u⁻¹ - 1 := sub_pos.mpr (one_lt_inv_iff₀.mpr hu)
    have hsq : ((u⁻¹ - 1) ^ (1 / 2 : ℝ)) ^ 2 + 1 = u⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu1.le,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]; ring
    have hfac : u⁻¹ - 1 = (1 - u) * u⁻¹ := by field_simp [hu0.ne']
    have hsq_pow : (((u⁻¹ - 1) ^ (1 / 2 : ℝ)) ^ 2 + 1) ^ (-α) = u ^ α := by
      rw [hsq, ← Real.rpow_neg_one u, ← Real.rpow_mul hu0.le]
      simp
    rw [smul_eq_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
      show -((-1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
      abs_of_pos (Real.rpow_pos_of_pos hu0 _), abs_of_pos (Real.rpow_pos_of_pos hu1 _),
      hsq_pow, hfac, show (-1 / 2 : ℝ) = (1 / 2 : ℝ) - 1 by norm_num,
      Real.mul_rpow h1u.le (inv_nonneg.mpr hu0.le), Real.inv_rpow hu0.le,
      ← Real.rpow_neg hu0.le]
    have hp : u ^ (-2 : ℝ) * u ^ (-((1 / 2 : ℝ) - 1)) * u ^ α = u ^ (α - 1 / 2 - 1) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
    rw [← hp]; ring
  have hint_t : IntegrableOn (fun t : ℝ ↦ (t ^ 2 + 1) ^ (-α)) (Ioi 0) := by
    rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv hinj]
    exact hbeta_int.congr_fun (fun u hu ↦ (hcongr_pt u hu).symm) measurableSet_Ioo
  refine ⟨hint_t, ?_⟩
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioo hcongr_pt, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by norm_num),
    ProbabilityTheory.beta, Real.Gamma_one_half_eq, show α - 1 / 2 + 1 / 2 = α by ring]
  ring

private lemma const_mul_sq_add_one_le_norm_sq_add_sq {r R : ℝ} (hr : 0 < r) {w : ℂ}
    (hw_re : r ≤ w.re) (hw_norm : ‖w‖ ≤ R) (t : ℝ) :
    min (r * r / (2 * (R ^ 2 + 1))) (1 / 2) * (t ^ 2 + 1) ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := by
  by_cases ht : t ^ 2 ≤ 2 * R ^ 2 + 1
  · have h1 : t ^ 2 + 1 ≤ 2 * (R ^ 2 + 1) := by linarith
    have hlow : r * r ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := by
      have hrn : r ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
      calc r * r ≤ w.re * ‖w‖ := mul_le_mul hw_re hrn hr.le (hr.le.trans hw_re)
        _ ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := re_mul_norm_le_norm_sq_add_sq w t
    calc min (r * r / (2 * (R ^ 2 + 1))) (1 / 2) * (t ^ 2 + 1)
        ≤ (r * r / (2 * (R ^ 2 + 1))) * (2 * (R ^ 2 + 1)) :=
          mul_le_mul (min_le_left _ _) h1 (by positivity) (by positivity)
      _ = r * r := by field_simp
      _ ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := hlow
  · push Not at ht
    have hwn : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
    have htri : t ^ 2 - ‖w‖ ^ 2 ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := by
      have h1 := norm_sub_norm_le ((t : ℂ) ^ 2) (-(w ^ 2))
      rw [sub_neg_eq_add, norm_neg, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs] at h1
      exact h1
    calc min (r * r / (2 * (R ^ 2 + 1))) (1 / 2) * (t ^ 2 + 1)
        ≤ (1 / 2) * (t ^ 2 + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ t ^ 2 - ‖w‖ ^ 2 := by nlinarith
      _ ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := htri

/-- Closed-form evaluation of $J_\mu(a; 0)$ for $\mu > 1 / 2$ and $a \in \Sigma_{\pi / 2}$:
$J_\mu(a; 0) = \frac{\sqrt{\pi}\,\Gamma(\mu - 1 / 2)}{2 a^{2\mu - 1}\,\Gamma(\mu)}$. -/
theorem laplaceMathieuIntegral_zero {μ : ℝ} (hμ : 1 / 2 < μ) {a : ℂ}
    (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    IntegrableOn (fun t : ℝ ↦ (1 : ℂ) / ((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) (Ioi 0) ∧
      laplaceMathieuIntegral μ a 0 =
        (Real.sqrt Real.pi : ℂ) * (Real.Gamma (μ - 1 / 2) : ℂ) /
          (2 * a ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) := by
  have hreal_int := (real_integral_sq_add_one_rpow_neg hμ).1
  have hreal_val := (real_integral_sq_add_one_rpow_neg hμ).2
  have hint_fn : ∀ {w : ℂ}, 0 < w.re →
      IntegrableOn (fun t : ℝ ↦ (1 : ℂ) / ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ)) (Ioi 0) := by
    intro w hw
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hw
    set c : ℝ := min (w.re * w.re / (2 * (‖w‖ ^ 2 + 1))) (1 / 2)
    have hc_pos : 0 < c := by positivity
    refine (hreal_int.const_mul (c ^ (-μ))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine continuousOn_const.div (fun t _ ↦ ?_) fun t _ ↦ ?_
      · exact (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2 + w ^ 2).continuousAt).cpow
          continuousAt_const (Complex.mem_slitPlane_iff.mp
            (norm_sq_add_sq_mem_slitPlane hw t))).continuousWithinAt
      · have hne := Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw t)
        rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hne : (t : ℂ) ^ 2 + w ^ 2 ≠ 0 :=
        Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw t)
      rw [one_div, norm_inv, Complex.norm_cpow_real,
        ← Real.rpow_neg (norm_nonneg ((t : ℂ) ^ 2 + w ^ 2)),
        ← Real.mul_rpow hc_pos.le (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (const_mul_sq_add_one_le_norm_sq_add_sq hw le_rfl le_rfl t) (by linarith)
  have hL_diff : DifferentiableOn ℂ (fun w : ℂ ↦ laplaceMathieuIntegral μ w 0)
      {w : ℂ | 0 < w.re} := by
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
        calc ‖w‖ = ‖(w - a₀) + a₀‖ := by ring_nf
          _ ≤ ‖w - a₀‖ + ‖a₀‖ := norm_add_le _ _
          _ ≤ ‖a₀‖ + r := by linarith
      exact ⟨by linarith [hr_def], hnorm⟩
    let c₀ : ℝ := min (r * r / (2 * (R ^ 2 + 1))) (1 / 2)
    have hc₀ : 0 < c₀ := by positivity
    let C : ℝ := 2 * |μ| * R / (r * r) * c₀ ^ (-μ)
    let bound : ℝ → ℝ := fun t ↦ C * (t ^ 2 + 1) ^ (-μ)
    have hF0 : IntegrableOn
        (fun t : ℝ ↦ Complex.exp (-(0 : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + a₀ ^ 2) ^ (μ : ℂ))
        (Ioi 0) := by
      simpa using hint_fn ha₀
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (0 : ℝ))) (s := s)
      (F := fun w t ↦ Complex.exp (-(0 : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))
      (F' := fun w t ↦
        -2 * (μ : ℂ) * w / ((t : ℂ) ^ 2 + w ^ 2) ^ ((μ + 1 : ℝ) : ℂ))
      (bound := bound)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      (by
        filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
        have hw0 : 0 < w.re := hr.trans_le (hs_sub w hw).1
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (by fun_prop : Continuous fun t : ℝ ↦
            Complex.exp (-(0 : ℂ) * (t : ℂ))).continuousOn.div (fun t _ ↦ ?_) fun t _ ↦ ?_
        · exact (((by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) ^ 2 + w ^ 2).continuousAt).cpow
            continuousAt_const (Complex.mem_slitPlane_iff.mp
              (norm_sq_add_sq_mem_slitPlane hw0 t))).continuousWithinAt
        · have hne := Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw0 t)
          rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _)
      hF0
      (by
        have hi := (real_integral_sq_add_one_rpow_neg (by linarith : 1 / 2 < μ + 1)).1
        have hF'_int : IntegrableOn
            (fun t : ℝ ↦ -2 * (μ : ℂ) * a₀ / ((t : ℂ) ^ 2 + a₀ ^ 2) ^ ((μ + 1 : ℝ) : ℂ))
            (Ioi 0) := by
          set ca : ℝ := min (a₀.re * a₀.re / (2 * (‖a₀‖ ^ 2 + 1))) (1 / 2)
          have hca : 0 < ca := by positivity
          refine ((hi.const_mul (2 * |μ| * ‖a₀‖ * ca ^ (-(μ + 1))))).mono' ?_ ?_
          · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
            refine continuousOn_const.div (fun t _ ↦ ?_) fun t _ ↦ ?_
            · exact (((by fun_prop :
                Continuous fun x : ℝ ↦ (x : ℂ) ^ 2 + a₀ ^ 2).continuousAt).cpow
                continuousAt_const (Complex.mem_slitPlane_iff.mp
                  (norm_sq_add_sq_mem_slitPlane ha₀ t))).continuousWithinAt
            · have hne := Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane ha₀ t)
              rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
            have hne : (t : ℂ) ^ 2 + a₀ ^ 2 ≠ 0 :=
              Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane ha₀ t)
            rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_cpow_real, div_eq_mul_inv,
              ← Real.rpow_neg (norm_nonneg ((t : ℂ) ^ 2 + a₀ ^ 2))]
            simp only [mul_assoc]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ?_ (norm_nonneg a₀)) (abs_nonneg μ)) zero_le_two
            rw [← Real.mul_rpow hca.le (by positivity)]
            exact Real.rpow_le_rpow_of_nonpos (by positivity)
              (const_mul_sq_add_one_le_norm_sq_add_sq ha₀ le_rfl le_rfl t) (by linarith)
        exact hF'_int.1)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w hw
        have ⟨hw_re, hw_norm⟩ := hs_sub w hw
        have hw0 : 0 < w.re := hr.trans_le hw_re
        have hne : (t : ℂ) ^ 2 + w ^ 2 ≠ 0 :=
          Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hw0 t)
        have hlow : r * r ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := by
          have hrn : r ≤ ‖w‖ := hw_re.trans (Complex.re_le_norm w)
          calc r * r ≤ w.re * ‖w‖ := mul_le_mul hw_re hrn hr.le (hr.le.trans hw_re)
            _ ≤ ‖(t : ℂ) ^ 2 + w ^ 2‖ := re_mul_norm_le_norm_sq_add_sq w t
        have hcpow_split : ((t : ℂ) ^ 2 + w ^ 2) ^ ((μ + 1 : ℝ) : ℂ) =
            ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ) * ((t : ℂ) ^ 2 + w ^ 2) := by
          rw [Complex.ofReal_add, Complex.ofReal_one, Complex.cpow_add _ _ hne, Complex.cpow_one]
        have hrew : -2 * (μ : ℂ) * w /
              (((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ) * ((t : ℂ) ^ 2 + w ^ 2)) =
            (-2 * (μ : ℂ) * w / ((t : ℂ) ^ 2 + w ^ 2)) *
              (((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ))⁻¹ := by
          have hpow_ne : ((t : ℂ) ^ 2 + w ^ 2) ^ (μ : ℂ) ≠ 0 := by
            rw [Complex.cpow_def_of_ne_zero hne]; exact Complex.exp_ne_zero _
          field_simp [hne, hpow_ne]
        rw [hcpow_split, hrew,
          norm_mul, norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, norm_inv, Complex.norm_cpow_real,
          ← Real.rpow_neg (norm_nonneg _)]
        have hpref : 2 * |μ| * ‖w‖ / ‖(t : ℂ) ^ 2 + w ^ 2‖ ≤ 2 * |μ| * R / (r * r) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hlow
        have hinv_le : ‖(t : ℂ) ^ 2 + w ^ 2‖ ^ (-μ) ≤ c₀ ^ (-μ) * (t ^ 2 + 1) ^ (-μ) := by
          rw [← Real.mul_rpow hc₀.le (by positivity)]
          exact Real.rpow_le_rpow_of_nonpos (by positivity)
            (const_mul_sq_add_one_le_norm_sq_add_sq hr hw_re hw_norm t) (by linarith)
        dsimp only [bound, C]
        calc 2 * |μ| * ‖w‖ / ‖(t : ℂ) ^ 2 + w ^ 2‖ * ‖(t : ℂ) ^ 2 + w ^ 2‖ ^ (-μ)
            ≤ (2 * |μ| * R / (r * r)) * (c₀ ^ (-μ) * (t ^ 2 + 1) ^ (-μ)) :=
              mul_le_mul hpref hinv_le (by positivity) (by positivity)
          _ = 2 * |μ| * R / (r * r) * c₀ ^ (-μ) * (t ^ 2 + 1) ^ (-μ) := by ring)
      (hreal_int.const_mul C)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w hw
        have hw0 : 0 < w.re := hr.trans_le (hs_sub w hw).1
        have hsp := norm_sq_add_sq_mem_slitPlane hw0 t
        have hne := Complex.slitPlane_ne_zero hsp
        have hd_base : HasDerivAt (fun z : ℂ ↦ (t : ℂ) ^ 2 + z ^ 2) (2 * w) w :=
          ((hasDerivAt_pow 2 w).const_add _).congr_deriv (by ring)
        have hd_cpow : HasDerivAt (fun z : ℂ ↦ ((t : ℂ) ^ 2 + z ^ 2) ^ (-(μ : ℂ)))
            ((-(μ : ℂ)) * ((t : ℂ) ^ 2 + w ^ 2) ^ (-(μ : ℂ) - 1) * (2 * w)) w := by
          have hc := ((hasDerivAt_id ((t : ℂ) ^ 2 + w ^ 2)).cpow_const (c := -(μ : ℂ)) hsp).comp w
            hd_base
          exact hc.congr_deriv (by rw [id_eq]; ring)
        have hfun : (fun z : ℂ ↦ Complex.exp (-(0 : ℂ) * (t : ℂ)) /
              ((t : ℂ) ^ 2 + z ^ 2) ^ (μ : ℂ)) =
            fun z ↦ ((t : ℂ) ^ 2 + z ^ 2) ^ (-(μ : ℂ)) := by
          ext z; simp [Complex.cpow_neg]
        rw [hfun]
        refine hd_cpow.congr_deriv ?_
        have heq : (-(μ : ℂ) - 1) = -((μ + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [heq, Complex.cpow_neg, ← div_eq_mul_inv]; ring)).2
    simpa [laplaceMathieuIntegral_def] using hd.differentiableAt.differentiableWithinAt
  have hL_ana : AnalyticOnNhd ℂ (fun w : ℂ ↦ laplaceMathieuIntegral μ w 0) {w : ℂ | 0 < w.re} :=
    hL_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hR_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (Real.sqrt Real.pi : ℂ) * (Real.Gamma (μ - 1 / 2) : ℂ) /
        (2 * w ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)))
      {w : ℂ | 0 < w.re} := by
    intro w (hw : 0 < w.re)
    have hw_sp : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hpow_ne : w ^ ((2 * μ - 1 : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw_sp)]
      exact Complex.exp_ne_zero _
    have hG_ne : (Real.Gamma μ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
    exact analyticAt_const.div ((analyticAt_const.mul
      (analyticAt_id.cpow analyticAt_const hw_sp)).mul analyticAt_const)
      (mul_ne_zero (mul_ne_zero two_ne_zero hpow_ne) hG_ne)
  have hpos_eq : ∀ x : ℝ, 0 < x → laplaceMathieuIntegral μ (x : ℂ) 0 =
      (Real.sqrt Real.pi : ℂ) * (Real.Gamma (μ - 1 / 2) : ℂ) /
        (2 * (x : ℂ) ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) := by
    intro x hx
    rw [laplaceMathieuIntegral_def]
    have hcongr : (fun t : ℝ ↦ Complex.exp (-(0 : ℂ) * (t : ℂ)) /
          ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ)) =
        fun t : ℝ ↦ (((t ^ 2 + x ^ 2) ^ (-μ) : ℝ) : ℂ) := by
      ext t
      have hpos : 0 < t ^ 2 + x ^ 2 := by positivity
      rw [neg_zero, zero_mul, Complex.exp_zero,
        show (t : ℂ) ^ 2 + (x : ℂ) ^ 2 = ((t ^ 2 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hpos.le, one_div, ← Complex.ofReal_inv, Real.rpow_neg hpos.le]
    have hint_sub := integral_comp_mul_left_Ioi (fun t : ℝ ↦ (t ^ 2 + x ^ 2) ^ (-μ)) 0 hx
    rw [mul_zero, smul_eq_mul] at hint_sub
    have hcongr_u : ∫ u in Ioi (0 : ℝ), ((x * u) ^ 2 + x ^ 2) ^ (-μ) =
        x ^ (-2 * μ) * ∫ u in Ioi (0 : ℝ), (u ^ 2 + 1) ^ (-μ) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [show (x * u) ^ 2 + x ^ 2 = x ^ 2 * (u ^ 2 + 1) by ring,
        Real.mul_rpow (sq_nonneg x) (by positivity), ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx.le]
      congr 1; ring_nf
    have hreal_x : ∫ t in Ioi (0 : ℝ), (t ^ 2 + x ^ 2) ^ (-μ) =
        x ^ (-(2 * μ - 1)) * (Real.sqrt Real.pi * Real.Gamma (μ - 1 / 2) / (2 * Real.Gamma μ)) := by
      have hmul := congrArg (x * ·) hint_sub
      rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, hcongr_u, hreal_val] at hmul
      rw [← hmul, ← mul_assoc, show x * x ^ (-2 * μ) = x ^ (-(2 * μ - 1)) by
        nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring]
    rw [Complex.ofReal_zero]
    rw [hcongr, integral_complex_ofReal, hreal_x, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_mul, Real.rpow_neg hx.le, Complex.ofReal_inv,
      Complex.ofReal_cpow hx.le]
    norm_num; ring
  refine ⟨hint_fn (Complex.mem_openSector_pi_div_two_iff.mp ha), ?_⟩
  have hpre : IsPreconnected {w : ℂ | 0 < w.re} :=
    (convex_halfSpace_re_gt 0).isPreconnected
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), laplaceMathieuIntegral μ w 0 =
      (Real.sqrt Real.pi : ℂ) * (Real.Gamma (μ - 1 / 2) : ℂ) /
        (2 * w ^ ((2 * μ - 1 : ℝ) : ℂ) * (Real.Gamma μ : ℂ)) := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ 1 + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
          have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by
              rw [one_div, Nat.cast_add, Nat.cast_one]
          simpa using tendsto_const_nhds.add hinv
        have h1 : Tendsto (fun n : ℕ ↦ seq n) atTop (𝓝 (1 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 1).comp h0
        exact h1
      · filter_upwards with n h1
        have hr : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := Complex.ofReal_inj.mp (by simpa [seq] using h1)
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦ hpos_eq _ (by positivity))
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana hpre (by simp : (1 : ℂ) ∈ _) hfreq
    (Complex.mem_openSector_pi_div_two_iff.mp ha)

/-- Sharpness of `laplaceMathieuIntegral_zero`: for every $\mu \le 1 / 2$ and
$a \in \Sigma_{\pi / 2}$, the $\lambda = 0$ integrand $t \mapsto (t^2 + a^2)^{-\mu}$ fails to be
integrable on $(0, \infty)$. -/
theorem not_integrableOn_laplaceMathieuIntegral_zero_of_le_half {μ : ℝ} (hμ : μ ≤ 1 / 2)
    {a : ℂ} (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    ¬ IntegrableOn (fun t : ℝ ↦ (1 : ℂ) / ((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) (Ioi 0) := by
  intro hint
  have hre : 0 < a.re := Complex.mem_openSector_pi_div_two_iff.mp ha
  have hwn : 0 < ‖a‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hre
  set T : ℝ := max 1 ‖a‖
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := by linarith
  have hint_T : IntegrableOn (fun t : ℝ ↦ (1 : ℂ) / ((t : ℂ) ^ 2 + a ^ 2) ^ (μ : ℂ)) (Ioi T) :=
    hint.mono_set (Ioi_subset_Ioi hT0.le)
  rcases le_or_gt 0 μ with hμ0 | hμ0
  · have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Ioi T) := by
      refine (hint_T.norm.const_mul (2 ^ μ)).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : T < t)
      have ht1 : 1 ≤ t := hT1.trans ht.le
      have hta : ‖a‖ ≤ t := (le_max_right 1 ‖a‖).trans ht.le
      have hne : (t : ℂ) ^ 2 + a ^ 2 ≠ 0 :=
        Complex.slitPlane_ne_zero (norm_sq_add_sq_mem_slitPlane hre t)
      have hupp : ‖(t : ℂ) ^ 2 + a ^ 2‖ ≤ 2 * t ^ 2 := by
        calc ‖(t : ℂ) ^ 2 + a ^ 2‖ ≤ ‖(t : ℂ) ^ 2‖ + ‖a ^ 2‖ := norm_add_le _ _
          _ = t ^ 2 + ‖a‖ ^ 2 := by
              rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
          _ ≤ 2 * t ^ 2 := by nlinarith
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_div, norm_inv,
        Complex.norm_cpow_real, ← Real.rpow_neg (norm_nonneg _)]
      have hlow1 : t ^ (-1 : ℝ) ≤ t ^ (-2 * μ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      have hlow2 : t ^ (-2 * μ) = 2 ^ μ * (2 * t ^ 2) ^ (-μ) := by
        rw [Real.mul_rpow zero_le_two (sq_nonneg t), ← Real.rpow_natCast t 2,
          ← Real.rpow_mul (by linarith), ← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel,
          Real.rpow_zero, one_mul]; ring_nf
      have hlow3 : (2 * t ^ 2) ^ (-μ) ≤ ‖(t : ℂ) ^ 2 + a ^ 2‖ ^ (-μ) :=
        Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hne) hupp (by linarith)
      calc t ^ (-1 : ℝ) ≤ 2 ^ μ * (2 * t ^ 2) ^ (-μ) := hlow1.trans_eq hlow2
        _ ≤ 2 ^ μ * ‖(t : ℂ) ^ 2 + a ^ 2‖ ^ (-μ) := mul_le_mul_of_nonneg_left hlow3 (by positivity)
    exact absurd ((integrableOn_Ioi_rpow_iff hT0).mp hrpow) (lt_irrefl _)
  · have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi T) := by
      have hc_pos : 0 < (a.re * ‖a‖) ^ (-μ) := by positivity
      refine (hint_T.norm.const_mul ((a.re * ‖a‖) ^ μ)).mono'
        measurable_const.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hlow : a.re * ‖a‖ ≤ ‖(t : ℂ) ^ 2 + a ^ 2‖ := re_mul_norm_le_norm_sq_add_sq a t
      rw [norm_one, one_div, norm_inv, Complex.norm_cpow_real,
        ← Real.rpow_neg (norm_nonneg _)]
      have hle := Real.rpow_le_rpow (by positivity) hlow (by linarith : 0 ≤ -μ)
      have h1 : (a.re * ‖a‖) ^ μ * (a.re * ‖a‖) ^ (-μ) = 1 := by
        rw [← Real.rpow_add (mul_pos hre hwn), add_neg_cancel, Real.rpow_zero]
      calc (1 : ℝ) = (a.re * ‖a‖) ^ μ * (a.re * ‖a‖) ^ (-μ) := h1.symm
        _ ≤ (a.re * ‖a‖) ^ μ * ‖(t : ℂ) ^ 2 + a ^ 2‖ ^ (-μ) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
    have hfin : volume (Ioi T) < ⊤ :=
      ((integrableOn_const_iff (C := (1 : ℝ))).mp hconst).resolve_left (by simp)
    exact absurd hfin (by simp)


end Papers.arxiv_2111_09623

end

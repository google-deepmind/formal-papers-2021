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

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Poisson–Basset Hyperbolic Integral for Macdonald's Modified Bessel Function

This module establishes in Lean with standard axioms the Poisson–Basset hyperbolic integral
representation of Macdonald's modified Bessel function `Complex.besselK` on the right half-plane
$\{X \in \mathbb{C} : \mathrm{Re}\,X > 0\}$:
$$\int_1^\infty \frac{e^{-X t}}{(t^2 - 1)^\mu}\,\mathrm{d}t =
  \frac{\Gamma(1 - \mu)}{\sqrt{\pi}\,2^{\mu - 1/2}} \frac{K_{1/2 - \mu}(X)}{X^{1/2 - \mu}} =
  \frac{\sqrt{\pi}\,2^{1/2 - \mu}}{\Gamma(\mu)\,\sin(\pi\mu)}
  \frac{K_{1/2 - \mu}(X)}{X^{1/2 - \mu}}.$$

## Main declarations

* `Papers.arxiv_2111_09623.integrableOn_exp_neg_mul_sq_sub_one_rpow`: Lebesgue integrability of
  $t \mapsto e^{-X t} / (t^2 - 1)^\mu$ on $(1, \infty)$ for $\mu < 1$ and $\mathrm{Re}\,X > 0$.
* `Papers.arxiv_2111_09623.integral_exp_neg_mul_sq_sub_one_rpow_eq_besselK`: exact evaluation in
  terms of $\Gamma(1 - \mu)$ for all $\mu < 1$ and $\mathrm{Re}\,X > 0$.
* `Papers.arxiv_2111_09623.integral_exp_neg_mul_sq_sub_one_rpow_eq_besselK_sin`: Euler-reflected
  form for $0 < \mu < 1$ and $\mathrm{Re}\,X > 0$.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Sections 2.2 and 3
  (``, lines 259–263 and 337–338).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

private lemma integrableOn_exp_neg_mul_sq_sub_one_rpow_real {μ x : ℝ} (hμ : μ < 1) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t) / (t ^ 2 - 1) ^ μ) (Ioi 1) := by
  have hsplit : Ioi (1 : ℝ) = Ioc 1 2 ∪ Ioi 2 := (Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  rw [hsplit, integrableOn_union]
  constructor
  · have hrpow : IntegrableOn (fun t : ℝ ↦ (t - 1) ^ (-μ)) (Ioc 1 2) := by
      have hi : IntervalIntegrable (fun u : ℝ ↦ u ^ (-μ)) volume 0 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hi2 : IntervalIntegrable (fun t : ℝ ↦ (t - 1) ^ (-μ)) volume 1 2 := by
        have hcomp := hi.comp_add_right (-1)
        rw [show (0 : ℝ) - (-1) = 1 by norm_num, show (1 : ℝ) - (-1) = 2 by norm_num] at hcomp
        exact hcomp.congr fun t _ ↦ by rw [sub_eq_add_neg]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi2
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.exp (-x * t) * (t + 1) ^ (-μ)) (Icc 1 2) := by
      refine (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-x * t)).continuousOn.mul ?_
      exact (continuousOn_id.add continuousOn_const).rpow_const fun t ht ↦
        Or.inl (by dsimp; linarith [ht.1])
    refine ((hrpow.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc
      Ioc_subset_Icc_self)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    dsimp only
    have ht1 : 0 < t - 1 := sub_pos.mpr ht.1
    have ht2 : 0 < t + 1 := by linarith [ht.1]
    rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring, Real.mul_rpow ht1.le ht2.le,
      Real.rpow_neg ht1.le, Real.rpow_neg ht2.le]
    field_simp [(Real.rpow_pos_of_pos ht1 μ).ne', (Real.rpow_pos_of_pos ht2 μ).ne']
  · set m : ℝ := max 0 (-2 * μ)
    have hdom : IntegrableOn (fun t : ℝ ↦ Real.exp (-x * t) * t ^ m) (Ioi 2) := by
      have hg := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m) (b := x)
        (by linarith [le_max_left 0 (-2 * μ)]) one_pos hx).mono_set
        (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 2))
      exact hg.congr_fun (fun t _ ↦ by dsimp; rw [Real.rpow_one]; ring) measurableSet_Ioi
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-x * t)).continuousOn.div ?_ ?_
      · exact ((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t (ht : 2 < t) ↦
          Or.inl (by dsimp; nlinarith)
      · exact fun t (ht : 2 < t) ↦ (Real.rpow_pos_of_pos (by nlinarith) μ).ne'
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 2 < t)
      have ht21 : 3 < t ^ 2 - 1 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _)
        (Real.rpow_pos_of_pos (by linarith) μ)), div_eq_mul_inv,
        ← Real.rpow_neg (by linarith : 0 ≤ t ^ 2 - 1)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rcases le_or_gt 0 μ with hμ0 | hμ0
      · calc (t ^ 2 - 1) ^ (-μ) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
          _ ≤ t ^ m := Real.one_le_rpow (by linarith) (le_max_left 0 _)
      · calc (t ^ 2 - 1) ^ (-μ) ≤ (t ^ 2) ^ (-μ) :=
              Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
          _ = t ^ (-2 * μ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
          _ ≤ t ^ m := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right 0 _)

/-- Integrability of the complex hyperbolic Poisson integrand
$t \mapsto e^{-X t} / (t^2 - 1)^\mu$ on $(1, \infty)$ for $\mu < 1$ and $\mathrm{Re}\,X > 0$. -/
theorem integrableOn_exp_neg_mul_sq_sub_one_rpow {μ : ℝ} (hμ : μ < 1) {X : ℂ} (hX : 0 < X.re) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-X * (t : ℂ)) / (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)) (Ioi 1) := by
  refine (integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ hX).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-X * (t : ℂ))).continuousOn.div ?_ ?_
    · exact Complex.continuous_ofReal.continuousOn.comp
        (((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t (ht : 1 < t) ↦
          Or.inl (by dsimp; nlinarith)) (mapsTo_univ _ _)
    · exact fun t (ht : 1 < t) ↦
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by nlinarith) μ).ne'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hpos : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
    rw [norm_div, Complex.norm_exp, show (-X * (t : ℂ)).re = -X.re * t by simp,
      Complex.norm_real, Real.norm_of_nonneg hpos.le]

private lemma real_poisson_besselK {μ x : ℝ} (hμ : μ < 1) (hx : 0 < x) :
    ∫ t in Ioi (1 : ℝ), Real.exp (-x * t) / (t ^ 2 - 1) ^ μ =
      Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) *
        (Real.besselK (1 / 2 - μ) x / x ^ (1 / 2 - μ)) := by
  set ν : ℝ := 1 / 2 - μ
  have hν : -1 / 2 < ν := by dsimp [ν]; linarith
  let h : ℝ → ℝ := fun y ↦ ∫ t in Ioi (1 : ℝ), Real.exp (-y * t) / (t ^ 2 - 1) ^ μ
  have hd1 : ∀ y > 0, ∀ k : ℕ, IntegrableOn
      (fun t : ℝ ↦ t ^ k * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) (Ioi 1) := by
    intro y hy k
    have hy2 : 0 < y / 2 := half_pos hy
    have hbase := integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ hy2
    have hpow_exp : ∀ t : ℝ, 1 < t → t ^ k * Real.exp (-(y / 2) * t) ≤
        (k.factorial : ℝ) / (y / 2) ^ k := fun t ht ↦ by
      have h1 := Real.pow_div_factorial_le_exp (y / 2 * t) (by positivity) k
      have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
      rw [div_le_iff₀ hfac, mul_pow] at h1
      rw [show -(y / 2) * t = -(y / 2 * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_div_iff₀ (Real.exp_pos _) (pow_pos hy2 k)]
      linarith
    refine (hbase.const_mul ((k.factorial : ℝ) / (y / 2) ^ k)).mono' ?_ ?_
    · refine ((by fun_prop : Continuous fun t : ℝ ↦ t ^ k).continuousOn.aestronglyMeasurable
        measurableSet_Ioi).mul
        (integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ hy).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have hden : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
      rw [Real.norm_eq_abs, abs_of_pos (by positivity),
        show -y * t = -(y / 2) * t + -(y / 2) * t by ring, Real.exp_add]
      calc t ^ k * (Real.exp (-(y / 2) * t) * Real.exp (-(y / 2) * t) / (t ^ 2 - 1) ^ μ)
          = (t ^ k * Real.exp (-(y / 2) * t)) * (Real.exp (-(y / 2) * t) / (t ^ 2 - 1) ^ μ) := by
            ring
        _ ≤ (k.factorial : ℝ) / (y / 2) ^ k * (Real.exp (-(y / 2) * t) / (t ^ 2 - 1) ^ μ) :=
            mul_le_mul_of_nonneg_right (hpow_exp t ht) (by positivity)
  have h_deriv1 : ∀ y > 0, HasDerivAt h
      (∫ t in Ioi (1 : ℝ), -t * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) y := by
    intro y hy
    have hy2 : 0 < y / 2 := half_pos hy
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (1 : ℝ))) (s := Ioi (y / 2))
      (F := fun w t ↦ Real.exp (-w * t) / (t ^ 2 - 1) ^ μ)
      (F' := fun w t ↦ -t * (Real.exp (-w * t) / (t ^ 2 - 1) ^ μ))
      (bound := fun t ↦ t ^ 1 * (Real.exp (-(y / 2) * t) / (t ^ 2 - 1) ^ μ))
      (Ioi_mem_nhds (half_lt_self hy))
      (Eventually.of_forall fun w ↦ by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-w * t)).continuousOn.div
          (((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t (ht : 1 < t) ↦
            Or.inl (by dsimp; nlinarith))
          fun t (ht : 1 < t) ↦ (Real.rpow_pos_of_pos (by nlinarith) μ).ne')
      (integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ hy)
      (((hd1 y hy 1).neg).congr_fun (fun t _ ↦ by simp [pow_one]) measurableSet_Ioi).1
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w (hw : y / 2 < w)
        have hden : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < t),
          abs_of_pos (div_pos (Real.exp_pos _) hden), pow_one]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hden.le) (by linarith))
      (hd1 (y / 2) hy2 1)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
        have hd := (((hasDerivAt_id w).neg.mul_const t).exp.div_const ((t ^ 2 - 1) ^ μ))
        exact hd.congr_deriv (by dsimp; ring))).2
  have h_deriv2 : ∀ y > 0, HasDerivAt (deriv h)
      (∫ t in Ioi (1 : ℝ), t ^ 2 * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) y := by
    intro y hy
    have hy2 : 0 < y / 2 := half_pos hy
    have hev : deriv h =ᶠ[𝓝 y]
        fun w ↦ ∫ t in Ioi (1 : ℝ), -t * (Real.exp (-w * t) / (t ^ 2 - 1) ^ μ) := by
      filter_upwards [eventually_gt_nhds hy] with w hw using (h_deriv1 w hw).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (1 : ℝ))) (s := Ioi (y / 2))
      (F := fun w t ↦ -t * (Real.exp (-w * t) / (t ^ 2 - 1) ^ μ))
      (F' := fun w t ↦ t ^ 2 * (Real.exp (-w * t) / (t ^ 2 - 1) ^ μ))
      (bound := fun t ↦ t ^ 2 * (Real.exp (-(y / 2) * t) / (t ^ 2 - 1) ^ μ))
      (Ioi_mem_nhds (half_lt_self hy))
      (Eventually.of_forall fun w ↦ by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        exact (continuousOn_id.neg).mul
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-w * t)).continuousOn.div
            (((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t (ht : 1 < t) ↦
              Or.inl (by dsimp; nlinarith))
            fun t (ht : 1 < t) ↦ (Real.rpow_pos_of_pos (by nlinarith) μ).ne'))
      (((hd1 y hy 1).neg).congr_fun (fun t _ ↦ by simp [pow_one]) measurableSet_Ioi)
      (hd1 y hy 2).1
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w (hw : y / 2 < w)
        have hden : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hden.le) (by positivity))
      (hd1 (y / 2) hy2 2)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
        have hd := ((((hasDerivAt_id w).neg.mul_const t).exp.div_const
          ((t ^ 2 - 1) ^ μ)).const_mul (-t))
        exact hd.congr_deriv (by dsimp; ring))).2
  have h_ode_h : ∀ y > 0, y * deriv (deriv h) y + 2 * (1 - μ) * deriv h y - y * h y = 0 := by
    intro y hy
    let P : ℝ → ℝ := fun t ↦ Real.exp (-y * t) * (t ^ 2 - 1) ^ (1 - μ)
    let p' : ℝ → ℝ := fun t ↦
      (-y * (t ^ 2 - 1) + 2 * (1 - μ) * t) * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)
    have hP_cont : ContinuousOn P (Ici 1) := by
      refine (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-y * t)).continuousOn.mul ?_
      exact ((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t _ ↦
        Or.inr (by linarith)
    have hP_deriv : ∀ t ∈ Ioi (1 : ℝ), HasDerivAt P (p' t) t := by
      intro t (ht : 1 < t)
      have ht21 : 0 < t ^ 2 - 1 := by nlinarith
      have hd_exp : HasDerivAt (fun u : ℝ ↦ Real.exp (-y * u)) (-y * Real.exp (-y * t)) t :=
        (((hasDerivAt_id t).const_mul (-y)).exp).congr_deriv (by dsimp; ring)
      have hd_rpow : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - 1) ^ (1 - μ))
          ((1 - μ) * (t ^ 2 - 1) ^ (-μ) * (2 * t)) t := by
        have hq : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * t) t :=
          ((hasDerivAt_pow 2 t).sub_const 1).congr_deriv (by ring)
        exact (hq.rpow_const (Or.inl ht21.ne')).congr_deriv (by
          rw [show 1 - μ - 1 = -μ by ring]; ring)
      refine (hd_exp.mul hd_rpow).congr_deriv ?_
      dsimp only [p']
      have hpow1 : (t ^ 2 - 1) ^ (1 - μ) = (t ^ 2 - 1) * (t ^ 2 - 1) ^ (-μ) := by
        conv_lhs => rw [show 1 - μ = 1 + -μ by ring, Real.rpow_add ht21, Real.rpow_one]
      rw [hpow1, Real.rpow_neg ht21.le]
      field_simp [(Real.rpow_pos_of_pos ht21 μ).ne']
    have hp'_int : IntegrableOn p' (Ioi 1) := by
      have hi0 := integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ hy
      have hi1 := hd1 y hy 1
      have hi2 := hd1 y hy 2
      refine IntegrableOn.congr_fun
        (((hi2.const_mul (-y)).sub (hi0.const_mul (-y))).add (hi1.const_mul (2 * (1 - μ))))
        (fun t _ ↦ by dsimp only [p', Pi.add_apply, Pi.sub_apply]; rw [pow_one]; ring)
        measurableSet_Ioi
    have hP_top : Tendsto P atTop (𝓝 0) := by
      set k : ℕ := ⌈max 0 (2 * (1 - μ))⌉₊
      have hk : 2 * (1 - μ) ≤ (k : ℝ) :=
        (le_max_right 0 _).trans (Nat.le_ceil _)
      have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) y hy
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
      have ht21 : 0 < t ^ 2 - 1 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos ht21 _)),
        mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc (t ^ 2 - 1) ^ (1 - μ) ≤ (t ^ 2) ^ (1 - μ) :=
            Real.rpow_le_rpow ht21.le (by linarith) (by linarith)
        _ = t ^ (2 * (1 - μ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
        _ ≤ t ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le ht.le hk
    have h_ibp := integral_Ioi_of_hasDerivAt_of_tendsto (hP_cont 1 (mem_Ici.mpr le_rfl)) hP_deriv
      hp'_int hP_top
    have hP1 : P 1 = 0 := by
      dsimp [P]; rw [one_pow, sub_self, Real.zero_rpow (by linarith), mul_zero]
    rw [hP1, sub_zero] at h_ibp
    have hsplit_eq : ∫ t in Ioi (1 : ℝ), p' t =
        -(y * deriv (deriv h) y + 2 * (1 - μ) * deriv h y - y * h y) := by
      rw [(h_deriv2 y hy).deriv, (h_deriv1 y hy).deriv, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul]
      have hi0 := (integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ hy).const_mul y
      have hi1 : IntegrableOn
          (fun t : ℝ ↦ 2 * (1 - μ) * (-t * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ))) (Ioi 1) := by
        refine IntegrableOn.congr_fun (((hd1 y hy 1).neg).const_mul (2 * (1 - μ))) ?_
          measurableSet_Ioi
        intro t _; dsimp only [Pi.neg_apply]; rw [pow_one]; ring
      have hi2 := (hd1 y hy 2).const_mul y
      have hadd : ∫ t in Ioi (1 : ℝ),
            (y * (t ^ 2 * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) +
              2 * (1 - μ) * (-t * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ))) =
          (∫ t in Ioi (1 : ℝ), y * (t ^ 2 * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ))) +
            ∫ t in Ioi (1 : ℝ), 2 * (1 - μ) * (-t * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) :=
        integral_add hi2 hi1
      have hsub : ∫ t in Ioi (1 : ℝ),
            ((y * (t ^ 2 * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) +
              2 * (1 - μ) * (-t * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ))) -
              y * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) =
          (∫ t in Ioi (1 : ℝ),
            (y * (t ^ 2 * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) +
              2 * (1 - μ) * (-t * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)))) -
            ∫ t in Ioi (1 : ℝ), y * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ) :=
        integral_sub (hi2.add hi1) hi0
      rw [← hadd, ← hsub, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [p', h]; ring
    linarith
  let w : ℝ → ℝ := fun y ↦ y ^ ν * h y
  have hw_d1 : ∀ y > 0, HasDerivAt w (ν * y ^ (ν - 1) * h y + y ^ ν * deriv h y) y := fun y hy ↦
    (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hy.ne')).mul
      (h_deriv1 y hy).differentiableAt.hasDerivAt
  have hw_d2 : ∀ y > 0, HasDerivAt (deriv w)
      (ν * (ν - 1) * y ^ (ν - 2) * h y + 2 * ν * y ^ (ν - 1) * deriv h y +
        y ^ ν * deriv (deriv h) y) y := by
    intro y hy
    have hev : deriv w =ᶠ[𝓝 y] fun u ↦ ν * u ^ (ν - 1) * h u + u ^ ν * deriv h u := by
      filter_upwards [eventually_gt_nhds hy] with u hu using (hw_d1 u hu).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_a := (((Real.hasDerivAt_rpow_const (p := ν - 1) (Or.inl hy.ne')).const_mul ν).mul
      (h_deriv1 y hy).differentiableAt.hasDerivAt)
    have hd_b := (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hy.ne')).mul
      (h_deriv2 y hy).differentiableAt.hasDerivAt
    exact (hd_a.add hd_b).congr_deriv (by rw [show ν - 1 - 1 = ν - 2 by ring]; ring)
  have hw_ode : ∀ y > 0, y ^ 2 * deriv (deriv w) y + y * deriv w y - (y ^ 2 + ν ^ 2) * w y = 0 := by
    intro y hy
    rw [(hw_d2 y hy).deriv, (hw_d1 y hy).deriv]
    have hp1 : y ^ 2 * y ^ (ν - 2) = y ^ ν := by
      rw [← Real.rpow_two, ← Real.rpow_add hy]; congr 1; ring
    have hp2 : y * y ^ (ν - 1) = y ^ ν := by
      nth_rw 1 [← Real.rpow_one y]; rw [← Real.rpow_add hy]; congr 1; ring
    have hp2' : y ^ 2 * y ^ (ν - 1) = y ^ ν * y := by
      rw [show y ^ 2 * y ^ (ν - 1) = y * (y * y ^ (ν - 1)) by ring, hp2, mul_comm]
    have hode := h_ode_h y hy
    have h2ν : 2 * ν + 1 = 2 * (1 - μ) := by dsimp [ν]; ring
    calc y ^ 2 * (ν * (ν - 1) * y ^ (ν - 2) * h y + 2 * ν * y ^ (ν - 1) * deriv h y +
            y ^ ν * deriv (deriv h) y) +
          y * (ν * y ^ (ν - 1) * h y + y ^ ν * deriv h y) - (y ^ 2 + ν ^ 2) * (y ^ ν * h y)
        = ν * (ν - 1) * (y ^ 2 * y ^ (ν - 2)) * h y + 2 * ν * (y ^ 2 * y ^ (ν - 1)) * deriv h y +
            y ^ ν * (y * (y * deriv (deriv h) y)) + ν * (y * y ^ (ν - 1)) * h y +
            y ^ ν * (y * deriv h y) - (y ^ 2 + ν ^ 2) * (y ^ ν * h y) := by ring
      _ = y ^ ν * y * (y * deriv (deriv h) y + (2 * ν + 1) * deriv h y - y * h y) := by
          rw [hp1, hp2, hp2']; ring
      _ = 0 := by rw [h2ν, hode, mul_zero]
  have hw_lin : ∃ A B : ℝ, ∀ y > 0, w y = A * Real.besselI ν y + B * Real.besselK ν y := by
    let cI : ℝ → ℝ := fun y ↦ y * (w y * deriv (Real.besselK ν) y - deriv w y * Real.besselK ν y)
    let cK : ℝ → ℝ := fun y ↦ -(y * (w y * deriv (Real.besselI ν) y - deriv w y * Real.besselI ν y))
    have hcI_deriv : ∀ y > 0, HasDerivAt cI 0 y := by
      intro y hy
      have hdK_ev : deriv (Real.besselK ν) =ᶠ[𝓝 y]
          fun u ↦ -(Real.besselK (ν - 1) u + Real.besselK (ν + 1) u) / 2 := by
        filter_upwards [eventually_gt_nhds hy] with u hu using
          Real.deriv_besselK_eq_neg_add_div ν hu
      have hdK2 : DifferentiableAt ℝ (deriv (Real.besselK ν)) y :=
        ((((Real.hasDerivAt_besselK (ν - 1) hy).add
          (Real.hasDerivAt_besselK (ν + 1) hy)).neg.div_const 2).congr_of_eventuallyEq
          hdK_ev).differentiableAt
      have hprod := (hasDerivAt_id y).mul
        ((((hw_d1 y hy).differentiableAt.hasDerivAt).mul hdK2.hasDerivAt).sub
          (((hw_d2 y hy).differentiableAt.hasDerivAt).mul
            (Real.hasDerivAt_besselK ν hy).differentiableAt.hasDerivAt))
      refine hprod.congr_deriv ?_
      have hodeK := Real.sq_mul_deriv_deriv_besselK_sub ν hy
      have hodeW := hw_ode y hy
      dsimp only [id_eq, Pi.mul_apply, Pi.sub_apply]
      apply mul_left_cancel₀ hy.ne'
      linear_combination w y * hodeK - Real.besselK ν y * hodeW
    have hcK_deriv : ∀ y > 0, HasDerivAt cK 0 y := by
      intro y hy
      have hdI_ev : deriv (Real.besselI ν) =ᶠ[𝓝 y]
          fun u ↦ (Real.besselI (ν - 1) u + Real.besselI (ν + 1) u) / 2 := by
        filter_upwards [eventually_gt_nhds hy] with u hu using
          Real.deriv_besselI_eq_add_div ν hu.ne'
      have hdI2 : DifferentiableAt ℝ (deriv (Real.besselI ν)) y :=
        ((((Real.hasDerivAt_besselI_div (ν - 1) hy.ne').add
          (Real.hasDerivAt_besselI_div (ν + 1) hy.ne')).div_const 2).congr_of_eventuallyEq
          hdI_ev).differentiableAt
      have hprod := ((hasDerivAt_id y).mul
        ((((hw_d1 y hy).differentiableAt.hasDerivAt).mul hdI2.hasDerivAt).sub
          (((hw_d2 y hy).differentiableAt.hasDerivAt).mul
            (Real.hasDerivAt_besselI ν hy.ne').differentiableAt.hasDerivAt))).neg
      refine hprod.congr_deriv ?_
      have hodeI := Real.sq_mul_deriv_deriv_besselI_sub ν hy.ne'
      have hodeW := hw_ode y hy
      dsimp only [id_eq, Pi.mul_apply, Pi.sub_apply]
      apply mul_left_cancel₀ hy.ne'
      linear_combination -w y * hodeI + Real.besselI ν y * hodeW
    refine ⟨-cI 1, -cK 1, fun y hy ↦ ?_⟩
    have hcI_eq : cI y = cI 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu ↦ (hcI_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hcI_deriv u hu).deriv) hy one_pos
    have hcK_eq : cK y = cK 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun u hu ↦ (hcK_deriv u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hcK_deriv u hu).deriv) hy one_pos
    rw [← hcI_eq, ← hcK_eq]
    have hwr := Real.wronskian_besselI_besselK ν hy
    dsimp only [cI, cK]
    have hwr' : y * (Real.besselI ν y * deriv (Real.besselK ν) y -
        deriv (Real.besselI ν) y * Real.besselK ν y) = -1 := by
      rw [hwr]; field_simp [hy.ne']
    have h_alg : -(y * (w y * deriv (Real.besselK ν) y - deriv w y * Real.besselK ν y)) *
          Real.besselI ν y +
        -(-(y * (w y * deriv (Real.besselI ν) y - deriv w y * Real.besselI ν y))) *
          Real.besselK ν y =
        -(w y * (y * (Real.besselI ν y * deriv (Real.besselK ν) y -
          deriv (Real.besselI ν) y * Real.besselK ν y))) := by ring
    rw [hwr'] at h_alg
    linarith
  obtain ⟨A, B, hwAB⟩ := hw_lin
  have hA0 : A = 0 := by
    have hw_zero : Tendsto w atTop (𝓝 0) := by
      have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ν (1 / 2)
        (by norm_num)).mul_const (h (1 / 2))
      rw [zero_mul] at hlim
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have hy0 : 0 < y := zero_lt_one.trans_le hy
      have hh_nonneg : 0 ≤ h y := setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) ↦
        div_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by nlinarith) μ)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy0.le ν) hh_nonneg)]
      have hh_le : h y ≤ Real.exp (-(1 / 2) * y) * h (1 / 2) := by
        dsimp only [h]
        rw [← integral_const_mul]
        refine setIntegral_mono_on
          (integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ hy0)
          ((integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ (by norm_num)).const_mul _)
          measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
        have hden : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
        rw [← mul_div_assoc, ← Real.exp_add]
        refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hden.le
        nlinarith
      calc y ^ ν * h y ≤ y ^ ν * (Real.exp (-(1 / 2) * y) * h (1 / 2)) :=
            mul_le_mul_of_nonneg_left hh_le (Real.rpow_nonneg hy0.le ν)
        _ = y ^ ν * Real.exp (-(1 / 2) * y) * h (1 / 2) := by ring
    have hK_zero : Tendsto (Real.besselK ν) atTop (𝓝 0) := by
      have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_atTop_add_const_right _ (-1 : ℝ) tendsto_id)).mul_const (Real.besselK ν 1)
      rw [zero_mul] at hlim
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have hy0 : 0 < y := zero_lt_one.trans_le hy
      dsimp only [Function.comp_apply, id_eq]
      rw [Real.norm_eq_abs, abs_of_pos (Real.besselK_pos ν hy0), Real.besselK_def, Real.besselK_def,
        ← integral_const_mul]
      refine setIntegral_mono_on (Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν hy0)
        ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh ν one_pos).const_mul _)
        measurableSet_Ioi fun t _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.cosh_pos _).le
      have hc1 : 1 ≤ Real.cosh t := by
        rw [Real.cosh_eq, le_div_iff₀ two_pos]
        have hsq : 0 ≤ (Real.exp t - 1) ^ 2 := sq_nonneg _
        have hexp_pos : 0 < Real.exp t := Real.exp_pos t
        rw [Real.exp_neg]
        nlinarith [mul_inv_cancel₀ hexp_pos.ne']
      have hprod : 0 ≤ (y - 1) * (Real.cosh t - 1) :=
        mul_nonneg (by linarith) (sub_nonneg.mpr hc1)
      nlinarith
    have hI_asymp : Tendsto (fun y : ℝ ↦
        Real.sqrt (2 * Real.pi * y) * Real.exp (-y) * Real.besselI ν y) atTop (𝓝 1) := by
      have hc := Complex.tendsto_cpow_half_mul_cexp_neg_mul_besselI (ν := ν) (w := 1)
        (by simp : 0 < (1 : ℂ).re)
      have hre := (Complex.continuous_re.tendsto 1).comp hc
      rw [Complex.one_re] at hre
      refine hre.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      dsimp only [Function.comp_apply]
      rw [mul_one, show (2 : ℂ) * (Real.pi : ℂ) * (y : ℂ) = ((2 * Real.pi * y : ℝ) : ℂ) by
        push_cast; ring, ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow,
        ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Real.ofReal_besselI_of_pos ν hy,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have h_factor_zero : Tendsto (fun y : ℝ ↦ Real.sqrt (2 * Real.pi * y) * Real.exp (-y))
        atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) 1 one_pos).const_mul
        (Real.sqrt (2 * Real.pi))
      rw [mul_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hsq : Real.sqrt (2 * Real.pi * y) = Real.sqrt (2 * Real.pi) * y ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow y]
      rw [hsq, neg_one_mul]; ring
    have hlhs : Tendsto (fun y : ℝ ↦
        Real.sqrt (2 * Real.pi * y) * Real.exp (-y) * (w y - B * Real.besselK ν y))
        atTop (𝓝 0) := by
      simpa using h_factor_zero.mul (hw_zero.sub (hK_zero.const_mul B))
    have hrhs : Tendsto (fun y : ℝ ↦
        Real.sqrt (2 * Real.pi * y) * Real.exp (-y) * (A * Real.besselI ν y))
        atTop (𝓝 A) := by
      simpa [mul_left_comm, mul_assoc] using hI_asymp.const_mul A
    refine tendsto_nhds_unique (hrhs.congr' ?_) hlhs
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [hwAB y hy]; ring
  set m : ℝ := |ν| + |μ| + 2
  have hm_abs : |ν| < m := by
    have h1 : 0 ≤ |μ| := abs_nonneg μ
    dsimp [m]; linarith
  have hmnu_pos : 0 < m + ν := by
    have h1 : 0 ≤ |ν| + ν := by linarith [neg_abs_le ν]
    have h2 : 0 ≤ |μ| := abs_nonneg μ
    dsimp [m]; linarith
  have h_tail_pos : 0 < (m + ν + 2 * μ - 1) / 2 := by
    have h1 : 0 ≤ |μ| + μ := by linarith [neg_abs_le μ]
    have h2 : ν + 2 * μ = 1 / 2 + μ := by dsimp [ν]; ring
    dsimp [m]; linarith [abs_nonneg ν]
  have himg_u : (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) '' Ioo (0 : ℝ) 1 = Ioi (1 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hu0.le]
      exact one_lt_inv_iff₀.mpr
        ⟨Real.rpow_pos_of_pos hu0 _, Real.rpow_lt_one hu0.le hu1 (by norm_num)⟩
    · intro ht
      refine ⟨t ^ (-2 : ℝ), ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩, ?_⟩
      · rw [Real.rpow_neg (by linarith)]
        exact inv_lt_one_of_one_lt₀ (by rw [Real.rpow_two]; nlinarith)
      · rw [← Real.rpow_mul (by linarith)]; norm_num
  have hderiv_u : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun v : ℝ ↦ v ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * u ^ (-3 / 2 : ℝ))
        (Ioo 0 1) u := fun u hu ↦
    ((Real.hasDerivAt_rpow_const (p := -1 / 2) (Or.inl hu.1.ne')).congr_deriv
      (by norm_num)).hasDerivWithinAt
  have hinj_u : InjOn (fun v : ℝ ↦ v ^ (-1 / 2 : ℝ)) (Ioo 0 1) := by
    intro u hu v hv huv
    have h1 : (u ^ (-1 / 2 : ℝ)) ^ (-2 : ℝ) = (v ^ (-1 / 2 : ℝ)) ^ (-2 : ℝ) := by
      dsimp only at huv; rw [huv]
    rwa [← Real.rpow_mul hu.1.le, ← Real.rpow_mul hv.1.le,
      show (-1 / 2 : ℝ) * (-2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one] at h1
  have ht_beta_int : IntegrableOn (fun t : ℝ ↦ t ^ (-(m + ν)) * (t ^ 2 - 1) ^ (-μ)) (Ioi 1) := by
    rw [← himg_u, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hderiv_u hinj_u]
    have hbeta := (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff
      (a := (m + ν + 2 * μ - 1) / 2) (b := 1 - μ)).mpr ⟨h_tail_pos, by linarith⟩
    refine IntegrableOn.congr_fun (hbeta.const_mul (1 / 2)) (fun u hu ↦ ?_) measurableSet_Ioo
    have hu0 : 0 < u := hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hsq_u : (u ^ (-1 / 2 : ℝ)) ^ 2 - 1 = (1 - u) * u⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le,
        show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
      field_simp [hu0.ne']
    rw [smul_eq_mul, abs_mul, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
      show -((-1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
      abs_of_pos (Real.rpow_pos_of_pos hu0 _), ← Real.rpow_mul hu0.le, hsq_u,
      Real.mul_rpow h1u.le (inv_nonneg.mpr hu0.le), Real.inv_rpow hu0.le,
      ← Real.rpow_neg hu0.le, neg_neg]
    have hexp_u : u ^ (-3 / 2 : ℝ) * (u ^ ((-1 / 2 : ℝ) * -(m + ν)) * u ^ μ) =
        u ^ ((m + ν + 2 * μ - 1) / 2 - 1) := by
      rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
    calc 1 / 2 * (u ^ ((m + ν + 2 * μ - 1) / 2 - 1) * (1 - u) ^ (1 - μ - 1))
        = 1 / 2 * ((u ^ (-3 / 2 : ℝ) * (u ^ ((-1 / 2 : ℝ) * -(m + ν)) * u ^ μ)) *
            (1 - u) ^ (-μ)) := by rw [hexp_u, show 1 - μ - 1 = -μ by ring]
      _ = 1 / 2 * u ^ (-3 / 2 : ℝ) *
            (u ^ ((-1 / 2 : ℝ) * -(m + ν)) * ((1 - u) ^ (-μ) * u ^ μ)) := by ring
  have ht_beta_val : ∫ t in Ioi (1 : ℝ), t ^ (-(m + ν)) * (t ^ 2 - 1) ^ (-μ) =
      (1 / 2 : ℝ) * ProbabilityTheory.beta ((m + ν + 2 * μ - 1) / 2) (1 - μ) := by
    rw [← himg_u, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv_u hinj_u]
    have hcongr : ∫ u in Ioo (0 : ℝ) 1,
          |(-1 / 2 : ℝ) * u ^ (-3 / 2 : ℝ)| •
            ((u ^ (-1 / 2 : ℝ)) ^ (-(m + ν)) * ((u ^ (-1 / 2 : ℝ)) ^ 2 - 1) ^ (-μ)) =
        (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1,
          u ^ ((m + ν + 2 * μ - 1) / 2 - 1) * (1 - u) ^ (1 - μ - 1) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu0 : 0 < u := hu.1
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have hsq_u : (u ^ (-1 / 2 : ℝ)) ^ 2 - 1 = (1 - u) * u⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le,
          show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        field_simp [hu0.ne']
      rw [smul_eq_mul, abs_mul, abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
        show -((-1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num,
        abs_of_pos (Real.rpow_pos_of_pos hu0 _), ← Real.rpow_mul hu0.le, hsq_u,
        Real.mul_rpow h1u.le (inv_nonneg.mpr hu0.le), Real.inv_rpow hu0.le,
        ← Real.rpow_neg hu0.le, neg_neg]
      have hexp_u : u ^ (-3 / 2 : ℝ) * (u ^ ((-1 / 2 : ℝ) * -(m + ν)) * u ^ μ) =
          u ^ ((m + ν + 2 * μ - 1) / 2 - 1) := by
        rw [← Real.rpow_add hu0, ← Real.rpow_add hu0]; congr 1; ring
      rw [show 1 - μ - 1 = -μ by ring, ← hexp_u]; ring
    rw [hcongr, TauCeti.integral_rpow_mul_one_sub_rpow h_tail_pos (by linarith)]
  have hgamma_int : ∀ t : ℝ, 0 < t →
      ∫ y in Ioi (0 : ℝ), y ^ (m + ν - 1) * Real.exp (-(t * y)) =
        Real.Gamma (m + ν) * t ^ (-(m + ν)) := by
    intro t ht0
    have himg_y : (fun y : ℝ ↦ t * y) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
      ext u; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨y, hy, hyu⟩ ↦ hyu ▸ mul_pos ht0 hy,
        fun hu ↦ ⟨u / t, div_pos hu ht0, mul_div_cancel₀ u ht0.ne'⟩⟩
    have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ)) measurableSet_Ioi
      (fun y _ ↦ ((hasDerivAt_id y).const_mul t).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ mul_left_cancel₀ ht0.ne' h) (fun u : ℝ ↦ u ^ (m + ν - 1) * Real.exp (-u))
    simp only [id_eq, mul_one] at hsub
    rw [himg_y] at hsub
    have hgam : ∫ x in Ioi (0 : ℝ), x ^ (m + ν - 1) * Real.exp (-x) = Real.Gamma (m + ν) := by
      rw [Real.Gamma_eq_integral hmnu_pos]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _
    rw [hgam] at hsub
    have hcongr : ∫ y in Ioi (0 : ℝ), |t| • ((t * y) ^ (m + ν - 1) * Real.exp (-(t * y))) =
        t ^ (m + ν) * ∫ y in Ioi (0 : ℝ), y ^ (m + ν - 1) * Real.exp (-(t * y)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      rw [smul_eq_mul, abs_of_pos ht0, Real.mul_rpow ht0.le hy.le]
      have hp : t * t ^ (m + ν - 1) = t ^ (m + ν) := by
        nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht0]; congr 1; ring
      rw [← mul_assoc, ← mul_assoc, hp, mul_assoc]
    rw [hcongr] at hsub
    rw [Real.rpow_neg ht0.le]
    field_simp [(Real.rpow_pos_of_pos ht0 (m + ν)).ne']
    linarith
  have hprod_int : Integrable
      (Function.uncurry fun y t : ℝ ↦ y ^ (m + ν - 1) * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (1 : ℝ)))) := by
    have hmeas : Measurable (Function.uncurry fun y t : ℝ ↦
        y ^ (m + ν - 1) * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) := by fun_prop
    rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hg := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m + ν - 1) (b := t)
        (by linarith) one_pos ht0).div_const ((t ^ 2 - 1) ^ μ)
      refine IntegrableOn.congr_fun hg (fun y _ ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry_apply_pair]; rw [Real.rpow_one]; ring_nf
    · refine IntegrableOn.congr_fun (ht_beta_int.const_mul (Real.Gamma (m + ν)))
        (fun t (ht : 1 < t) ↦ ?_) measurableSet_Ioi
      dsimp only [Function.uncurry_apply_pair]
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hden : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
      have hnorm : (∫ y in Ioi (0 : ℝ),
            ‖y ^ (m + ν - 1) * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)‖) =
          ((t ^ 2 - 1) ^ (-μ)) * ∫ y in Ioi (0 : ℝ), y ^ (m + ν - 1) * Real.exp (-(t * y)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
        rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg (by nlinarith),
          div_eq_mul_inv, show -y * t = -(t * y) by ring]; ring
      rw [hnorm, hgamma_int t ht0]; ring
  have hswap := integral_integral_swap hprod_int
  have hlhs_fub : (∫ y in Ioi (0 : ℝ), ∫ t in Ioi (1 : ℝ),
        y ^ (m + ν - 1) * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) =
      B * ((2 : ℝ) ^ (m - 2) * Real.Gamma ((m - ν) / 2) * Real.Gamma ((m + ν) / 2)) := by
    rw [← Real.integral_rpow_mul_besselK hm_abs, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
    have hy_pow : y ^ (m + ν - 1) = y ^ (m - 1) * y ^ ν := by
      rw [← Real.rpow_add hy]; congr 1; ring
    have hint_t : (∫ t in Ioi (1 : ℝ), y ^ (m + ν - 1) * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) =
        y ^ (m - 1) * w y := by
      dsimp only [w, h]
      rw [← mul_assoc, ← hy_pow, ← integral_const_mul]
    rw [hint_t, hwAB y hy, hA0, zero_mul, zero_add]; ring
  have hrhs_fub : (∫ t in Ioi (1 : ℝ), ∫ y in Ioi (0 : ℝ),
        y ^ (m + ν - 1) * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) =
      Real.Gamma (m + ν) * ((1 / 2 : ℝ) *
        ProbabilityTheory.beta ((m + ν + 2 * μ - 1) / 2) (1 - μ)) := by
    rw [← ht_beta_val, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hcongr_y : (∫ y in Ioi (0 : ℝ),
          y ^ (m + ν - 1) * (Real.exp (-y * t) / (t ^ 2 - 1) ^ μ)) =
        (t ^ 2 - 1) ^ (-μ) * ∫ y in Ioi (0 : ℝ), y ^ (m + ν - 1) * Real.exp (-(t * y)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [Real.rpow_neg (by nlinarith), div_eq_mul_inv, show -y * t = -(t * y) by ring]; ring
    rw [hcongr_y, hgamma_int t ht0]; ring
  rw [hlhs_fub, hrhs_fub] at hswap
  have h_arg1 : (m + ν + 2 * μ - 1) / 2 = (m - ν) / 2 := by dsimp [ν]; ring
  have h_arg2 : (m - ν) / 2 + (1 - μ) = (m + ν) / 2 + 1 / 2 := by dsimp [ν]; ring
  rw [ProbabilityTheory.beta, h_arg1, h_arg2] at hswap
  have hdup := Real.Gamma_mul_Gamma_add_half ((m + ν) / 2)
  rw [show 2 * ((m + ν) / 2) = m + ν by ring] at hdup
  have hG1_ne : Real.Gamma ((m - ν) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by rw [← h_arg1]; exact h_tail_pos)).ne'
  have hG2_ne : Real.Gamma ((m + ν) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG3_ne : Real.Gamma ((m + ν) / 2 + 1 / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2m_ne : (2 : ℝ) ^ (m - 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have h2dup_ne : (2 : ℝ) ^ (1 - (m + ν)) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hB_val : B = Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) := by
    have hpow2 : (2 : ℝ) ^ (1 - (m + ν)) * (2 : ℝ) ^ (m - 2) * 2 =
        (2 : ℝ) ^ (μ - 1 / 2) := by
      have h_mul1 : (2 : ℝ) ^ (1 - (m + ν)) * (2 : ℝ) ^ (m - 2) =
          (2 : ℝ) ^ (1 - (m + ν) + (m - 2)) :=
        (Real.rpow_add two_pos _ _).symm
      rw [h_mul1, show (2 : ℝ) ^ (1 - (m + ν) + (m - 2)) * 2 =
          (2 : ℝ) ^ (1 - (m + ν) + (m - 2)) * (2 : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_add two_pos]
      congr 1; dsimp [ν]; ring
    have hGm : Real.Gamma (m + ν) =
        Real.Gamma ((m + ν) / 2) * Real.Gamma ((m + ν) / 2 + 1 / 2) /
          ((2 : ℝ) ^ (1 - (m + ν)) * Real.sqrt Real.pi) := by
      rw [eq_div_iff (mul_ne_zero h2dup_ne hsqrt_ne)]
      calc Real.Gamma (m + ν) * ((2 : ℝ) ^ (1 - (m + ν)) * Real.sqrt Real.pi)
          = Real.Gamma (m + ν) * (2 : ℝ) ^ (1 - (m + ν)) * Real.sqrt Real.pi := by ring
        _ = Real.Gamma ((m + ν) / 2) * Real.Gamma ((m + ν) / 2 + 1 / 2) := hdup.symm
    rw [hGm] at hswap
    have hswap' : B * ((2 : ℝ) ^ (1 - (m + ν)) * (2 : ℝ) ^ (m - 2) * 2) * Real.sqrt Real.pi =
        Real.Gamma (1 - μ) := by
      field_simp [hG1_ne, hG2_ne, hG3_ne, h2m_ne, h2dup_ne, hsqrt_ne] at hswap
      linarith
    rw [hpow2] at hswap'
    have h2mu_ne : (2 : ℝ) ^ (μ - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [eq_div_iff (mul_ne_zero hsqrt_ne h2mu_ne)]
    linarith
  have hwx := hwAB x hx
  rw [hA0, zero_mul, zero_add, hB_val] at hwx
  dsimp only [w, h] at hwx
  change x ^ ν * ∫ (t : ℝ) in Ioi 1, Real.exp (-x * t) / (t ^ 2 - 1) ^ μ =
    Real.Gamma (1 - μ) / (Real.sqrt Real.pi * 2 ^ (μ - 1 / 2)) * Real.besselK ν x at hwx
  have hx_pow_ne : x ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  change ∫ (t : ℝ) in Ioi 1, Real.exp (-x * t) / (t ^ 2 - 1) ^ μ =
    Real.Gamma (1 - μ) / (Real.sqrt Real.pi * 2 ^ (μ - 1 / 2)) * (Real.besselK ν x / x ^ ν)
  field_simp [hx_pow_ne] at hwx ⊢
  linarith

/-- **Poisson–Basset hyperbolic integral representation** for `Complex.besselK`:
for $\mu < 1$ and $X \in \mathbb{C}$ with $\mathrm{Re}\,X > 0$,
$\int_1^\infty e^{-X t} / (t^2 - 1)^\mu\,dt =
\frac{\Gamma(1 - \mu)}{\sqrt{\pi}\,2^{\mu - 1 / 2}} \frac{K_{1/2 - \mu}(X)}{X^{1/2 - \mu}}$. -/
theorem integral_exp_neg_mul_sq_sub_one_rpow_eq_besselK {μ : ℝ} (hμ : μ < 1)
    {X : ℂ} (hX : 0 < X.re) :
    ∫ t in Ioi (1 : ℝ), Complex.exp (-X * (t : ℂ)) / (((t ^ 2 - 1) ^ μ : ℝ) : ℂ) =
      (Real.Gamma (1 - μ) : ℂ) /
        ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
        (Complex.besselK (1 / 2 - μ) X / X ^ ((1 / 2 - μ : ℝ) : ℂ)) := by
  let L : ℂ → ℂ := fun z ↦
    ∫ t in Ioi (1 : ℝ), Complex.exp (-z * (t : ℂ)) / (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)
  let R : ℂ → ℂ := fun z ↦
    (Real.Gamma (1 - μ) : ℂ) /
      ((Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((μ - 1 / 2 : ℝ) : ℂ)) *
      (Complex.besselK (1 / 2 - μ) z / z ^ ((1 / 2 - μ : ℝ) : ℂ))
  have hL_diff : DifferentiableOn ℂ L {z : ℂ | 0 < z.re} := by
    intro z₀ (hz₀ : 0 < z₀.re)
    have hz2 : 0 < z₀.re / 2 := half_pos hz₀
    have hbound_int : IntegrableOn
        (fun t : ℝ ↦ t * (Real.exp (-(z₀.re / 2) * t) / (t ^ 2 - 1) ^ μ)) (Ioi 1) := by
      have hbase := integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ (half_pos hz2)
      have hpow_exp : ∀ t : ℝ, 1 < t → t * Real.exp (-(z₀.re / 4) * t) ≤ 1 / (z₀.re / 4) :=
        fun t ht ↦ by
          have h1 := Real.pow_div_factorial_le_exp (z₀.re / 4 * t) (by positivity) 1
          simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
          rw [show -(z₀.re / 4) * t = -(z₀.re / 4 * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
            div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
          linarith
      refine (hbase.const_mul (1 / (z₀.re / 4))).mono' ?_ ?_
      · exact (continuousOn_id.aestronglyMeasurable measurableSet_Ioi).mul
          (integrableOn_exp_neg_mul_sq_sub_one_rpow_real hμ hz2).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        have hden : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
        rw [Real.norm_eq_abs, abs_of_pos (by positivity),
          show -(z₀.re / 2) * t = -(z₀.re / 4) * t + -(z₀.re / 4) * t by ring, Real.exp_add,
          show z₀.re / 2 / 2 = z₀.re / 4 by ring]
        calc t * (Real.exp (-(z₀.re / 4) * t) * Real.exp (-(z₀.re / 4) * t) / (t ^ 2 - 1) ^ μ)
            = (t * Real.exp (-(z₀.re / 4) * t)) *
                (Real.exp (-(z₀.re / 4) * t) / (t ^ 2 - 1) ^ μ) := by ring
          _ ≤ 1 / (z₀.re / 4) * (Real.exp (-(z₀.re / 4) * t) / (t ^ 2 - 1) ^ μ) :=
              mul_le_mul_of_nonneg_right (hpow_exp t ht) (by positivity)
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioi (1 : ℝ))) (s := {w : ℂ | z₀.re / 2 < w.re})
      (F := fun w t ↦ Complex.exp (-w * (t : ℂ)) / (((t ^ 2 - 1) ^ μ : ℝ) : ℂ))
      (F' := fun w t ↦
        -(t : ℂ) * (Complex.exp (-w * (t : ℂ)) / (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)))
      (bound := fun t ↦ t * (Real.exp (-(z₀.re / 2) * t) / (t ^ 2 - 1) ^ μ))
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (half_lt_self hz₀))
      (Eventually.of_forall fun w ↦ by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-w * (t : ℂ))).continuousOn.div
          (Complex.continuous_ofReal.continuousOn.comp
            (((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t (ht : 1 < t) ↦
              Or.inl (by dsimp; nlinarith)) (mapsTo_univ _ _))
          fun t (ht : 1 < t) ↦
            Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by nlinarith) μ).ne')
      (integrableOn_exp_neg_mul_sq_sub_one_rpow hμ hz₀)
      (by
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        refine (Complex.continuous_ofReal.neg.continuousOn).mul ?_
        exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-z₀ * (t : ℂ))).continuousOn.div
          (Complex.continuous_ofReal.continuousOn.comp
            (((continuousOn_id.pow 2).sub continuousOn_const).rpow_const fun t (ht : 1 < t) ↦
              Or.inl (by dsimp; nlinarith)) (mapsTo_univ _ _))
          fun t (ht : 1 < t) ↦
            Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by nlinarith) μ).ne')
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
          w (hw : z₀.re / 2 < w.re)
        have hden : 0 < (t ^ 2 - 1) ^ μ := Real.rpow_pos_of_pos (by nlinarith) μ
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ t),
          norm_div, Complex.norm_exp, show (-w * (t : ℂ)).re = -w.re * t by simp,
          Complex.norm_real, Real.norm_of_nonneg hden.le]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hden.le) (by linarith))
      hbound_int
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
        exact ((((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).div_const _).congr_deriv
          (by dsimp; ring))).2
    exact hd.differentiableAt.differentiableWithinAt
  have hL_ana : AnalyticOnNhd ℂ L {z : ℂ | 0 < z.re} :=
    hL_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have hR_ana : AnalyticOnNhd ℂ R {z : ℂ | 0 < z.re} := fun z (hz : 0 < z.re) ↦ by
    have hz_slit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    have hz_ne : z ^ ((1 / 2 - μ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz_slit)]
      exact Complex.exp_ne_zero _
    exact analyticAt_const.mul ((Complex.analyticAt_besselK _ hz).div
      (analyticAt_id.cpow analyticAt_const hz_slit) hz_ne)
  have hre_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have htend : Tendsto (fun n : ℕ ↦ ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Complex.continuous_ofReal.tendsto 1).comp hre_seq)
      (Eventually.of_forall fun n heq ↦ by
        have h1 := congrArg Complex.re heq
        simp only [Complex.ofReal_re, Complex.one_re] at h1
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  have hpos_eq : ∀ x : ℝ, 0 < x → L (x : ℂ) = R (x : ℂ) := fun x hx ↦ by
    have hl : L (x : ℂ) =
        ((∫ t in Ioi (1 : ℝ), Real.exp (-x * t) / (t ^ 2 - 1) ^ μ : ℝ) : ℂ) := by
      dsimp only [L]
      have hcongr : (fun t : ℝ ↦
            Complex.exp (-(x : ℂ) * (t : ℂ)) / (((t ^ 2 - 1) ^ μ : ℝ) : ℂ)) =
          fun t : ℝ ↦ ((Real.exp (-x * t) / (t ^ 2 - 1) ^ μ : ℝ) : ℂ) := by
        ext t; rw [Complex.ofReal_div, Complex.ofReal_exp]; push_cast; rfl
      rw [hcongr]
      exact integral_ofReal
    rw [hl, real_poisson_besselK hμ hx]
    dsimp only [R]
    rw [Complex.besselK_ofReal, ← Complex.ofReal_cpow hx.le,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two]
    push_cast; rfl
  exact hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana
    (convex_halfSpace_re_gt 0).isPreconnected (by simp)
    (htend.frequently (Frequently.of_forall fun n ↦ hpos_eq _ (by positivity))) hX

/-- **Reflected Poisson–Basset hyperbolic integral** for `Complex.besselK`:
for $0 < \mu < 1$ and $X \in \mathbb{C}$ with $\mathrm{Re}\,X > 0$,
$\int_1^\infty e^{-X t} / (t^2 - 1)^\mu\,dt =
\frac{\sqrt{\pi}\,2^{1 / 2 - \mu}}{\Gamma(\mu)\,\sin(\pi \mu)}
\frac{K_{1/2 - \mu}(X)}{X^{1/2 - \mu}}$. -/
theorem integral_exp_neg_mul_sq_sub_one_rpow_eq_besselK_sin {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {X : ℂ} (hX : 0 < X.re) :
    ∫ t in Ioi (1 : ℝ), Complex.exp (-X * (t : ℂ)) / (((t ^ 2 - 1) ^ μ : ℝ) : ℂ) =
      (Real.sqrt Real.pi : ℂ) * (2 : ℂ) ^ ((1 / 2 - μ : ℝ) : ℂ) /
        ((Real.Gamma μ : ℂ) * Complex.sin ((Real.pi : ℂ) * (μ : ℂ))) *
        (Complex.besselK (1 / 2 - μ) X / X ^ ((1 / 2 - μ : ℝ) : ℂ)) := by
  rw [integral_exp_neg_mul_sq_sub_one_rpow_eq_besselK hμ1 hX]
  congr 1
  have hsin_pos : 0 < Real.sin (Real.pi * μ) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hμ0) (by nlinarith [Real.pi_pos])
  have href := Real.Gamma_mul_Gamma_one_sub μ
  have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ0).ne'
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have h2pow : (2 : ℝ) ^ (1 / 2 - μ) = ((2 : ℝ) ^ (μ - 1 / 2))⁻¹ := by
    rw [show 1 / 2 - μ = -(μ - 1 / 2) by ring, Real.rpow_neg zero_le_two]
  have hreal : Real.Gamma (1 - μ) / (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2)) =
      Real.sqrt Real.pi * (2 : ℝ) ^ (1 / 2 - μ) / (Real.Gamma μ * Real.sin (Real.pi * μ)) := by
    have hG1 : Real.Gamma (1 - μ) = Real.pi / (Real.Gamma μ * Real.sin (Real.pi * μ)) := by
      rw [eq_div_iff (mul_ne_zero hGμ hsin_pos.ne')]
      calc Real.Gamma (1 - μ) * (Real.Gamma μ * Real.sin (Real.pi * μ))
          = (Real.Gamma μ * Real.Gamma (1 - μ)) * Real.sin (Real.pi * μ) := by ring
        _ = Real.pi := by rw [href, div_mul_cancel₀ _ hsin_pos.ne']
    rw [hG1, h2pow]
    have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have h2mu_ne : (2 : ℝ) ^ (μ - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [div_div, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hGμ hsin_pos.ne') (mul_ne_zero hsqrt_ne h2mu_ne))
      (mul_ne_zero hGμ hsin_pos.ne')]
    calc Real.pi * (Real.Gamma μ * Real.sin (Real.pi * μ))
        = (Real.sqrt Real.pi * Real.sqrt Real.pi) * (Real.Gamma μ * Real.sin (Real.pi * μ)) := by
            rw [hpi_sq]
      _ = Real.sqrt Real.pi * Real.sqrt Real.pi * 1 * (Real.Gamma μ * Real.sin (Real.pi * μ)) := by
            ring
      _ = Real.sqrt Real.pi * Real.sqrt Real.pi *
            (((2 : ℝ) ^ (μ - 1 / 2))⁻¹ * (2 : ℝ) ^ (μ - 1 / 2)) *
            (Real.Gamma μ * Real.sin (Real.pi * μ)) := by
            rw [inv_mul_cancel₀ h2mu_ne]
      _ = Real.sqrt Real.pi * ((2 : ℝ) ^ (μ - 1 / 2))⁻¹ *
            (Real.Gamma μ * Real.sin (Real.pi * μ) *
              (Real.sqrt Real.pi * (2 : ℝ) ^ (μ - 1 / 2))) := by ring
  have hc := congrArg (Complex.ofReal) hreal
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow zero_le_two,
    ← Complex.ofReal_cpow zero_le_two]
  simpa only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat] using hc

end Papers.arxiv_2111_09623

end

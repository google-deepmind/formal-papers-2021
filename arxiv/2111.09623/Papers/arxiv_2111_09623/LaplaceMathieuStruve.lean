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

public import Papers.arxiv_2111_09623.LaplaceMathieuBase
public import Papers.arxiv_2111_09623.Struve

import PaperLib.Analysis.SpecialFunctions.HankelAsymptotics
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Struve–Weber Evaluation of the Laplace–Mathieu Integral $J_\mu(a; \lambda)$

This module proves in Lean with standard axioms the exact evaluation
$$J_\mu(a; \lambda) = \frac{\sqrt{\pi}\,a^{1 - 2\mu}\,\Gamma(1 - \mu)}{2
(\tfrac{1}{2}\lambda a)^{1/2 - \mu}}\,\mathbf{K}_{1/2 - \mu}(\lambda a)$$
for all $\mu < 1$, $\lambda > 0$, and $a \in \Sigma_{\pi / 2}$.

## Main declarations

* `Papers.arxiv_2111_09623.laplaceMathieuIntegral_eq_struveK`.

## Source correspondence

* `main.tex` (`arXiv:2111.09623v2`), Section 3 (``,
  lines 300–305).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Papers.arxiv_2111_09623

/-! ### 2.1. Exact Struve–Weber evaluation of $J_\mu(a; \lambda)$ for $\mu < 1$ -/

private noncomputable def laplaceUnit (μ y : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-y * t) * (t ^ 2 + 1) ^ (-μ)

private lemma integrableOn_pow_mul_exp_neg_mul_sq_add_one {μ y : ℝ} (hy : 0 < y) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (-μ))) (Ioi 0) := by
  set M : ℕ := ⌈max 0 (-μ)⌉₊
  have hM : max 0 (-μ) ≤ (M : ℝ) := Nat.le_ceil _
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.range (M + 1),
      (M.choose j : ℝ) * (t ^ (k + 2 * j) * Real.exp (-y * t))) (Ioi 0) :=
    integrable_finsetSum _ fun j _ ↦ by
      have hg := (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ((k + 2 * j : ℕ) : ℝ))
        (b := y) (by linarith [Nat.cast_nonneg (α := ℝ) (k + 2 * j)]) one_pos hy).const_mul
        (M.choose j : ℝ)
      exact hg.congr (Eventually.of_forall fun t ↦ by
        dsimp; rw [Real.rpow_one, Real.rpow_natCast])
  refine hsum.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hpow_le : (t ^ 2 + 1) ^ (-μ) ≤ (t ^ 2 + 1) ^ M := by
    rcases le_or_gt 0 μ with hμ | hμ
    · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg t])
        (by linarith)).trans (one_le_pow₀ (by linarith [sq_nonneg t]))
    · rw [← Real.rpow_natCast (t ^ 2 + 1) M]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t])
        (hM.trans' (le_max_right 0 _))
  have hsum_eq : ∑ j ∈ Finset.range (M + 1),
      (M.choose j : ℝ) * (t ^ (k + 2 * j) * Real.exp (-y * t)) =
      t ^ k * (Real.exp (-y * t) * (t ^ 2 + 1) ^ M) := by
    rw [add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm 2 j, pow_add]; ring_nf
  rw [Real.norm_of_nonneg (by positivity), hsum_eq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos _).le)
    (pow_nonneg ht.le k)

private lemma hasDerivAt_laplaceUnit_first (μ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (laplaceUnit μ)
      (∫ t in Ioi (0 : ℝ), -t * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (-μ))) y := by
  let a : ℝ := y / 2
  have ha : 0 < a := half_pos hy
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi a)
    (F := fun w t ↦ Real.exp (-w * t) * (t ^ 2 + 1) ^ (-μ))
    (F' := fun w t ↦ -t * (Real.exp (-w * t) * (t ^ 2 + 1) ^ (-μ)))
    (bound := fun t ↦ t ^ 1 * (Real.exp (-a * t) * (t ^ 2 + 1) ^ (-μ)))
    (isOpen_Ioi.mem_nhds (half_lt_self hy))
    (Eventually.of_forall fun w ↦ by fun_prop)
    ((integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 0).congr
      (Eventually.of_forall fun t ↦ by simp))
    (by
      have h1 := (integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 1).neg
      exact (h1.congr (Eventually.of_forall fun t ↦ by dsimp; rw [pow_one]; ring)).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w (hw : a < w)
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ht,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _)),
        pow_one]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.rpow_nonneg (by positivity) _)) ht.le)
    (integrableOn_pow_mul_exp_neg_mul_sq_add_one ha 1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
      have hd1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z * t)) (-t * Real.exp (-w * t)) w :=
        (((hasDerivAt_id' w).neg.mul_const t).exp).congr_deriv (by dsimp; ring)
      exact (hd1.mul_const _).congr_deriv (by ring))).2
  exact hd

private lemma hasDerivAt_laplaceUnit_second (μ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (laplaceUnit μ))
      (∫ t in Ioi (0 : ℝ), t ^ 2 * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (-μ))) y := by
  let a : ℝ := y / 2
  have ha : 0 < a := half_pos hy
  have hev : deriv (laplaceUnit μ) =ᶠ[𝓝 y]
      fun w ↦ ∫ t in Ioi (0 : ℝ), -t * (Real.exp (-w * t) * (t ^ 2 + 1) ^ (-μ)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with w hw using
      (hasDerivAt_laplaceUnit_first μ hw).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (s := Ioi a)
    (F := fun w t ↦ -t * (Real.exp (-w * t) * (t ^ 2 + 1) ^ (-μ)))
    (F' := fun w t ↦ t ^ 2 * (Real.exp (-w * t) * (t ^ 2 + 1) ^ (-μ)))
    (bound := fun t ↦ t ^ 2 * (Real.exp (-a * t) * (t ^ 2 + 1) ^ (-μ)))
    (isOpen_Ioi.mem_nhds (half_lt_self hy))
    (Eventually.of_forall fun w ↦ by fun_prop)
    (by
      have h1 := (integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 1).neg
      exact h1.congr (Eventually.of_forall fun t ↦ by dsimp; rw [pow_one]; ring))
    ((integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 2).1)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) w (hw : a < w)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith)) (Real.rpow_nonneg (by positivity) _)) (sq_nonneg t))
    (integrableOn_pow_mul_exp_neg_mul_sq_add_one ha 2)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
      have hd1 : HasDerivAt (fun z : ℝ ↦ Real.exp (-z * t)) (-t * Real.exp (-w * t)) w :=
        (((hasDerivAt_id' w).neg.mul_const t).exp).congr_deriv (by dsimp; ring)
      exact ((hd1.mul_const _).const_mul (-t)).congr_deriv (by ring))).2
  exact hd

private lemma laplaceUnit_ode {μ y : ℝ} (hy : 0 < y) :
    y * deriv (deriv (laplaceUnit μ)) y + 2 * (1 - μ) * deriv (laplaceUnit μ) y +
      y * laplaceUnit μ y = 1 := by
  let P : ℝ → ℝ := fun t ↦ Real.exp (-y * t) * (t ^ 2 + 1) ^ (1 - μ)
  let p' : ℝ → ℝ := fun t ↦
    (-y * (t ^ 2 + 1) + 2 * (1 - μ) * t) * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (-μ))
  have hP_cont : ContinuousOn P (Ici 0) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuous_pow 2 |>.add continuous_const).continuousOn.rpow_const fun t _ ↦
        Or.inl (by linarith [sq_nonneg t] : t ^ 2 + 1 ≠ 0))
  have hP_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt P (p' t) t := by
    intro t _
    have hpos : 0 < t ^ 2 + 1 := by positivity
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-y * u)) (-y * Real.exp (-y * t)) t :=
      (((hasDerivAt_id' t).const_mul (-y)).exp).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 + 1) ^ (1 - μ))
        ((1 - μ) * (t ^ 2 + 1) ^ ((1 - μ) - 1) * (2 * t)) t :=
      (((hasDerivAt_pow 2 t).add_const 1).rpow_const (Or.inl hpos.ne')).congr_deriv (by ring)
    have hpow : (t ^ 2 + 1) ^ (1 - μ) = (t ^ 2 + 1) * (t ^ 2 + 1) ^ (-μ) := by
      nth_rw 2 [← Real.rpow_one (t ^ 2 + 1)]
      rw [← Real.rpow_add hpos]; congr 1
    refine (h1.mul h2).congr_deriv ?_
    rw [show (1 - μ) - 1 = -μ by ring, hpow]
    dsimp only [p']; ring
  have hp'_int : IntegrableOn p' (Ioi 0) := by
    have h0 := (integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 0).const_mul (-y)
    have h1 := (integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 1).const_mul (2 * (1 - μ))
    have h2 := (integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 2).const_mul (-y)
    refine ((h2.add h0).add h1).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [p']; simp only [Pi.add_apply, pow_zero, one_mul, pow_one]; ring
  have hP_top : Tendsto P atTop (𝓝 0) := by
    set M : ℕ := ⌈max 0 (1 - μ)⌉₊
    have hM : max 0 (1 - μ) ≤ (M : ℝ) := Nat.le_ceil _
    have hlim : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range (M + 1),
        (M.choose j : ℝ) * (t ^ (2 * j : ℝ) * Real.exp (-y * t))) atTop (𝓝 0) := by
      have hz : ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) * (0 : ℝ) = 0 := by simp
      rw [← hz]
      exact tendsto_finsetSum _ fun j _ ↦
        ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * j : ℝ) y hy).const_mul _).congr
          fun t ↦ by simp [neg_mul]
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hpow : (t ^ 2 + 1) ^ (1 - μ) ≤ (t ^ 2 + 1) ^ M := by
      rcases le_or_gt (1 - μ) 0 with hle | hlt
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg t]) hle).trans
          (one_le_pow₀ (by linarith [sq_nonneg t]))
      · rw [← Real.rpow_natCast (t ^ 2 + 1) M]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg t])
          (hM.trans' (le_max_right 0 _))
    rw [Real.norm_of_nonneg (by positivity)]
    have hsum_eq : ∑ j ∈ Finset.range (M + 1),
        (M.choose j : ℝ) * (t ^ (2 * j : ℝ) * Real.exp (-y * t)) =
        Real.exp (-y * t) * (t ^ 2 + 1) ^ M := by
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [one_pow, mul_one, ← pow_mul, mul_comm 2 j, ← Real.rpow_natCast t (j * 2),
        Nat.cast_mul, Nat.cast_ofNat, mul_comm (j : ℝ) 2]
      ring
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
  have h_ibp := integral_Ioi_of_hasDerivAt_of_tendsto (hP_cont 0 (by simp)) hP_deriv
    hp'_int hP_top
  have hP0 : P 0 = 1 := by simp [P]
  rw [hP0, zero_sub] at h_ibp
  have hi0 : IntegrableOn (fun t : ℝ ↦ y * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (-μ))) (Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 0).const_mul y).congr
      (Eventually.of_forall fun t ↦ by simp)
  have hi1 : IntegrableOn (fun t : ℝ ↦
      2 * (1 - μ) * (-t * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (-μ)))) (Ioi 0) := by
    refine ((integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 1).neg.const_mul
      (2 * (1 - μ))).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp; rw [pow_one]; ring
  have hi2 := (integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hy 2).const_mul y
  have hi21 : IntegrableOn (fun t : ℝ ↦
      y * (t ^ 2 * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (-μ))) +
        2 * (1 - μ) * (-t * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (-μ)))) (Ioi 0) :=
    hi2.add hi1
  have h_eq : ∫ t in Ioi (0 : ℝ), p' t =
      -(y * deriv (deriv (laplaceUnit μ)) y + 2 * (1 - μ) * deriv (laplaceUnit μ) y +
        y * laplaceUnit μ y) := by
    dsimp only [laplaceUnit]
    rw [(hasDerivAt_laplaceUnit_second μ hy).deriv, (hasDerivAt_laplaceUnit_first μ hy).deriv,
      ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add hi2 hi1,
      ← integral_add hi21 hi0, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [p']; ring
  linarith

private lemma laplaceUnit_eq_struveK_of_Ioo {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1 / 2)
    {y : ℝ} (hy : 0 < y) :
    (laplaceUnit μ y : ℂ) =
      (Real.sqrt Real.pi : ℂ) * (Real.Gamma (1 - μ) : ℂ) /
        (2 * ((y / 2 : ℝ) : ℂ) ^ ((1 / 2 - μ : ℝ) : ℂ)) *
        struveK ((1 / 2 - μ : ℝ) : ℂ) (y : ℂ) := by
  let ν : ℝ := 1 / 2 - μ
  have hν0 : 0 < ν := by dsimp [ν]; linarith
  have hν1 : ν < 1 / 2 := by dsimp [ν]; linarith
  have hsin : Real.sin (Real.pi * ν) ≠ 0 := by
    refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hν0) ?_).ne'
    nlinarith [Real.pi_pos]
  let c : ℝ := Real.sqrt Real.pi * (2 : ℝ) ^ (ν - 1) * Real.Gamma (ν + 1 / 2)
  have hc_pos : 0 < c := by
    have : 0 < Real.Gamma (ν + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  let w : ℝ → ℝ := fun z ↦ z ^ ν * laplaceUnit μ z
  let u : ℝ → ℂ := fun z ↦ (w z : ℂ) - (c : ℂ) * struveK (ν : ℂ) (z : ℂ)
  have hw_d1 : ∀ z > 0, HasDerivAt w
      (ν * z ^ (ν - 1) * laplaceUnit μ z + z ^ ν * deriv (laplaceUnit μ) z) z := fun z hz ↦
    (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hz.ne')).mul
      (hasDerivAt_laplaceUnit_first μ hz).differentiableAt.hasDerivAt
  have hw_d2 : ∀ z > 0, HasDerivAt (deriv w)
      (ν * (ν - 1) * z ^ (ν - 2) * laplaceUnit μ z +
        2 * ν * z ^ (ν - 1) * deriv (laplaceUnit μ) z +
        z ^ ν * deriv (deriv (laplaceUnit μ)) z) z := by
    intro z hz
    have hev : deriv w =ᶠ[𝓝 z] fun t ↦
        ν * t ^ (ν - 1) * laplaceUnit μ t + t ^ ν * deriv (laplaceUnit μ) t := by
      filter_upwards [eventually_gt_nhds hz] with t ht using (hw_d1 t ht).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_a := (((Real.hasDerivAt_rpow_const (p := ν - 1) (Or.inl hz.ne')).const_mul ν).mul
      (hasDerivAt_laplaceUnit_first μ hz).differentiableAt.hasDerivAt)
    have hd_b := (Real.hasDerivAt_rpow_const (p := ν) (Or.inl hz.ne')).mul
      (hasDerivAt_laplaceUnit_second μ hz).differentiableAt.hasDerivAt
    exact (hd_a.add hd_b).congr_deriv (by rw [show ν - 1 - 1 = ν - 2 by ring]; ring)
  have hw_ode : ∀ z > 0, z ^ 2 * deriv (deriv w) z + z * deriv w z + (z ^ 2 - ν ^ 2) * w z =
      z ^ (ν + 1) := by
    intro z hz
    rw [(hw_d2 z hz).deriv, (hw_d1 z hz).deriv]
    have hp1 : z ^ 2 * z ^ (ν - 2) = z ^ ν := by
      rw [← Real.rpow_two, ← Real.rpow_add hz]; congr 1; ring
    have hp2 : z * z ^ (ν - 1) = z ^ ν := by
      nth_rw 1 [← Real.rpow_one z]; rw [← Real.rpow_add hz]; congr 1; ring
    have hp2' : z ^ 2 * z ^ (ν - 1) = z ^ ν * z := by
      rw [show z ^ 2 * z ^ (ν - 1) = z * (z * z ^ (ν - 1)) by ring, hp2, mul_comm]
    have hp3 : z ^ ν * z = z ^ (ν + 1) := by
      nth_rw 2 [← Real.rpow_one z]; rw [← Real.rpow_add hz]
    have h2ν : 2 * ν + 1 = 2 * (1 - μ) := by dsimp [ν]; ring
    calc z ^ 2 * (ν * (ν - 1) * z ^ (ν - 2) * laplaceUnit μ z +
            2 * ν * z ^ (ν - 1) * deriv (laplaceUnit μ) z +
            z ^ ν * deriv (deriv (laplaceUnit μ)) z) +
          z * (ν * z ^ (ν - 1) * laplaceUnit μ z + z ^ ν * deriv (laplaceUnit μ) z) +
          (z ^ 2 - ν ^ 2) * (z ^ ν * laplaceUnit μ z)
        = ν * (ν - 1) * (z ^ 2 * z ^ (ν - 2)) * laplaceUnit μ z +
            2 * ν * (z ^ 2 * z ^ (ν - 1)) * deriv (laplaceUnit μ) z +
            z ^ ν * (z * (z * deriv (deriv (laplaceUnit μ)) z)) +
            ν * (z * z ^ (ν - 1)) * laplaceUnit μ z +
            z ^ ν * (z * deriv (laplaceUnit μ) z) +
            (z ^ 2 - ν ^ 2) * (z ^ ν * laplaceUnit μ z) := by ring
      _ = (z ^ ν * z) * (z * deriv (deriv (laplaceUnit μ)) z +
            (2 * ν + 1) * deriv (laplaceUnit μ) z + z * laplaceUnit μ z) := by
          rw [hp1, hp2, hp2']; ring
      _ = z ^ (ν + 1) := by rw [hp3, h2ν, laplaceUnit_ode hz, mul_one]
  have hderiv_comp_ofReal : ∀ (f : ℂ → ℂ) {z : ℝ}, DifferentiableAt ℂ f (z : ℂ) →
      deriv (fun t : ℝ ↦ f (t : ℂ)) z = deriv f (z : ℂ) := fun f z hf ↦
    (hf.hasDerivAt.comp_ofReal).deriv
  have hK_deriv1 : ∀ z : ℝ, 0 < z → HasDerivAt (fun t : ℝ ↦ struveK (ν : ℂ) (t : ℂ))
      (deriv (struveK (ν : ℂ)) (z : ℂ)) z := fun z hz ↦
    ((analyticOnNhd_struveK (ν : ℂ) (z : ℂ)
      (Complex.ofReal_mem_slitPlane.mpr hz)).differentiableAt.hasDerivAt).comp_ofReal
  have hK_deriv2 : ∀ z : ℝ, 0 < z → HasDerivAt (deriv fun t : ℝ ↦ struveK (ν : ℂ) (t : ℂ))
      (deriv (deriv (struveK (ν : ℂ))) (z : ℂ)) z := fun z hz ↦ by
    have hev : (deriv fun t : ℝ ↦ struveK (ν : ℂ) (t : ℂ)) =ᶠ[𝓝 z]
        fun t : ℝ ↦ deriv (struveK (ν : ℂ)) (t : ℂ) := by
      filter_upwards [eventually_gt_nhds hz] with t ht using (hK_deriv1 t ht).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    exact ((analyticOnNhd_struveK (ν : ℂ) (z : ℂ)
      (Complex.ofReal_mem_slitPlane.mpr hz)).deriv.differentiableAt.hasDerivAt).comp_ofReal
  have hu_d1 : ∀ z : ℝ, 0 < z → HasDerivAt u
      (((deriv w z : ℝ) : ℂ) - (c : ℂ) * deriv (struveK (ν : ℂ)) (z : ℂ)) z := fun z hz ↦
    ((hw_d1 z hz).differentiableAt.hasDerivAt.ofReal_comp.congr_deriv
      (by rw [(hw_d1 z hz).deriv])).sub ((hK_deriv1 z hz).const_mul (c : ℂ))
  have hu_d2 : ∀ z : ℝ, 0 < z → HasDerivAt (deriv u)
      (((deriv (deriv w) z : ℝ) : ℂ) - (c : ℂ) * deriv (deriv (struveK (ν : ℂ))) (z : ℂ)) z := by
    intro z hz
    have hev : deriv u =ᶠ[𝓝 z] fun t : ℝ ↦
        ((deriv w t : ℝ) : ℂ) - (c : ℂ) * deriv (struveK (ν : ℂ)) (t : ℂ) := by
      filter_upwards [eventually_gt_nhds hz] with t ht using (hu_d1 t ht).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_w : HasDerivAt (fun t : ℝ ↦ ((deriv (w : ℝ → ℝ) t : ℝ) : ℂ))
        ((deriv (deriv w) z : ℝ) : ℂ) z :=
      (hw_d2 z hz).differentiableAt.hasDerivAt.ofReal_comp
    have hd_k := (((analyticOnNhd_struveK (ν : ℂ) (z : ℂ)
      (Complex.ofReal_mem_slitPlane.mpr
        hz)).deriv.differentiableAt.hasDerivAt).comp_ofReal).const_mul
      (c : ℂ)
    exact hd_w.sub hd_k
  have hu_ode : ∀ z : ℝ, 0 < z → (z : ℂ) ^ 2 * deriv (deriv u) z + (z : ℂ) * deriv u z +
      ((z : ℂ) ^ 2 - (ν : ℂ) ^ 2) * u z = 0 := by
    intro z hz
    rw [(hu_d2 z hz).deriv, (hu_d1 z hz).deriv]
    have h1 : (z : ℂ) ^ 2 * ((deriv (deriv w) z : ℝ) : ℂ) + (z : ℂ) * ((deriv w z : ℝ) : ℂ) +
        ((z : ℂ) ^ 2 - (ν : ℂ) ^ 2) * (w z : ℂ) = ((z ^ (ν + 1) : ℝ) : ℂ) := by
      have hc := congrArg (Complex.ofReal) (hw_ode z hz)
      push_cast at hc; exact hc
    have hK := sq_mul_deriv_deriv_struveK_add (ν : ℂ) (Complex.ofReal_mem_slitPlane.mpr hz)
    have hrhs_eq : (c : ℂ) * (4 * ((z : ℂ) / 2) ^ ((ν : ℂ) + 1) /
        ((Real.sqrt Real.pi : ℂ) * Complex.Gamma ((ν : ℂ) + 1 / 2))) = ((z ^ (ν + 1) : ℝ) : ℂ) := by
      have hG : Complex.Gamma ((ν : ℂ) + 1 / 2) = (Real.Gamma (ν + 1 / 2) : ℂ) := by
        rw [show (ν : ℂ) + 1 / 2 = ((ν + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal]
      have hz2 : (z : ℂ) / 2 = ((z / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hG, hz2, show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow (half_pos hz).le]
      have hreal_rhs : c * (4 * (z / 2) ^ (ν + 1) /
          (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2))) = z ^ (ν + 1) := by
        dsimp only [c]
        have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hGne : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        have hreal_pow : 4 * (2 : ℝ) ^ (ν - 1) * (z / 2) ^ (ν + 1) = z ^ (ν + 1) := by
          rw [div_eq_mul_inv, Real.mul_rpow hz.le (by positivity),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
          calc 4 * (2 : ℝ) ^ (ν - 1) * (z ^ (ν + 1) * (2 : ℝ) ^ (-(ν + 1)))
              = ((2 : ℝ) ^ (2 : ℝ) * (2 : ℝ) ^ (ν - 1) * (2 : ℝ) ^ (-(ν + 1))) * z ^ (ν + 1) := by
                  norm_num; ring
            _ = z ^ (ν + 1) := by
                  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
                    show (2 : ℝ) + (ν - 1) + -(ν + 1) = 0 by ring, Real.rpow_zero, one_mul]
        calc Real.sqrt Real.pi * (2 : ℝ) ^ (ν - 1) * Real.Gamma (ν + 1 / 2) *
                (4 * (z / 2) ^ (ν + 1) / (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)))
            = (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) /
                (Real.sqrt Real.pi * Real.Gamma (ν + 1 / 2)) *
                (4 * (2 : ℝ) ^ (ν - 1) * (z / 2) ^ (ν + 1)) := by ring
          _ = z ^ (ν + 1) := by rw [div_self (mul_ne_zero hsqpi hGne), one_mul, hreal_pow]
      have hC := congrArg Complex.ofReal hreal_rhs
      simpa only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat] using hC
    dsimp only [u]
    calc (z : ℂ) ^ 2 * (((deriv (deriv w) z : ℝ) : ℂ) -
              (c : ℂ) * deriv (deriv (struveK (ν : ℂ))) (z : ℂ)) +
            (z : ℂ) * (((deriv w z : ℝ) : ℂ) - (c : ℂ) * deriv (struveK (ν : ℂ)) (z : ℂ)) +
            ((z : ℂ) ^ 2 - (ν : ℂ) ^ 2) * ((w z : ℂ) - (c : ℂ) * struveK (ν : ℂ) (z : ℂ))
        = ((z : ℂ) ^ 2 * ((deriv (deriv w) z : ℝ) : ℂ) + (z : ℂ) * ((deriv w z : ℝ) : ℂ) +
              ((z : ℂ) ^ 2 - (ν : ℂ) ^ 2) * (w z : ℂ)) -
            (c : ℂ) * ((z : ℂ) ^ 2 * deriv (deriv (struveK (ν : ℂ))) (z : ℂ) +
              (z : ℂ) * deriv (struveK (ν : ℂ)) (z : ℂ) +
              ((z : ℂ) ^ 2 - (ν : ℂ) ^ 2) * struveK (ν : ℂ) (z : ℂ)) := by ring
      _ = ((z ^ (ν + 1) : ℝ) : ℂ) - ((z ^ (ν + 1) : ℝ) : ℂ) := by rw [h1, hK, hrhs_eq]
      _ = 0 := sub_self _
  have hu_lin : ∃ A B : ℂ, ∀ z : ℝ, 0 < z →
      u z = A * Complex.besselJ (ν : ℂ) (z : ℂ) + B * Complex.besselY (ν : ℂ) (z : ℂ) := by
    let cJ : ℝ → ℂ := fun z ↦
      (z : ℂ) * (u z * deriv (Complex.besselY (ν : ℂ)) (z : ℂ) -
        deriv u z * Complex.besselY (ν : ℂ) (z : ℂ))
    let cY : ℝ → ℂ := fun z ↦
      -((z : ℂ) * (u z * deriv (Complex.besselJ (ν : ℂ)) (z : ℂ) -
        deriv u z * Complex.besselJ (ν : ℂ) (z : ℂ)))
    have hwr : ∀ z : ℝ, 0 < z → (z : ℂ) *
        (Complex.besselJ (ν : ℂ) (z : ℂ) * deriv (Complex.besselY (ν : ℂ)) (z : ℂ) -
          deriv (Complex.besselJ (ν : ℂ)) (z : ℂ) * Complex.besselY (ν : ℂ) (z : ℂ)) =
        2 / (Real.pi : ℂ) := by
      intro z hz
      have hsp := Complex.ofReal_mem_slitPlane.mpr hz
      have hz0 : (z : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hsp
      rw [(Complex.hasDerivAt_besselY (ν : ℂ) hsp).deriv,
        (Complex.hasDerivAt_besselJ (ν : ℂ) hsp).deriv]
      have hsub := Complex.besselJ_mul_besselY_sub (ν : ℂ) hsp
      have hid : Complex.besselJ (ν : ℂ) (z : ℂ) *
            ((ν : ℂ) / (z : ℂ) * Complex.besselY (ν : ℂ) (z : ℂ) -
              Complex.besselY ((ν : ℂ) + 1) (z : ℂ)) -
          ((ν : ℂ) / (z : ℂ) * Complex.besselJ (ν : ℂ) (z : ℂ) -
            Complex.besselJ ((ν : ℂ) + 1) (z : ℂ)) * Complex.besselY (ν : ℂ) (z : ℂ) =
          -(Complex.besselJ (ν : ℂ) (z : ℂ) * Complex.besselY ((ν : ℂ) + 1) (z : ℂ) -
            Complex.besselJ ((ν : ℂ) + 1) (z : ℂ) * Complex.besselY (ν : ℂ) (z : ℂ)) := by ring
      rw [hid, hsub]
      field_simp [hz0]
    have hcJ_d : ∀ z : ℝ, 0 < z → HasDerivAt cJ 0 z := by
      intro z hz
      have hsp := Complex.ofReal_mem_slitPlane.mpr hz
      have hz0 : (z : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hsp
      have hdY1 := ((Complex.analyticOnNhd_besselY (ν : ℂ) (z : ℂ)
        hsp).differentiableAt.hasDerivAt).comp_ofReal
      have hdY2 := ((Complex.analyticOnNhd_besselY (ν : ℂ) (z : ℂ)
        hsp).deriv.differentiableAt.hasDerivAt).comp_ofReal
      have hlin := Complex.ofRealCLM.hasDerivAt (x := z)
      have hprod := hlin.mul (((hu_d1 z hz).differentiableAt.hasDerivAt.mul hdY2).sub
        ((hu_d2 z hz).differentiableAt.hasDerivAt.mul hdY1))
      refine hprod.congr_deriv ?_
      have hodeY := Complex.sq_mul_deriv_deriv_besselY_add (ν : ℂ) hsp
      have hodeU := hu_ode z hz
      dsimp only [Pi.sub_apply, Pi.mul_apply]
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
      apply mul_left_cancel₀ hz0
      linear_combination u z * hodeY - Complex.besselY (ν : ℂ) (z : ℂ) * hodeU
    have hcY_d : ∀ z : ℝ, 0 < z → HasDerivAt cY 0 z := by
      intro z hz
      have hsp := Complex.ofReal_mem_slitPlane.mpr hz
      have hz0 : (z : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hsp
      have hdJ1 := ((Complex.analyticOnNhd_besselJ (ν : ℂ) (z : ℂ)
        hsp).differentiableAt.hasDerivAt).comp_ofReal
      have hdJ2 := ((Complex.analyticOnNhd_besselJ (ν : ℂ) (z : ℂ)
        hsp).deriv.differentiableAt.hasDerivAt).comp_ofReal
      have hlin := Complex.ofRealCLM.hasDerivAt (x := z)
      have hprod := (hlin.mul (((hu_d1 z hz).differentiableAt.hasDerivAt.mul hdJ2).sub
        ((hu_d2 z hz).differentiableAt.hasDerivAt.mul hdJ1))).neg
      refine hprod.congr_deriv ?_
      have hodeJ := Complex.sq_mul_deriv_deriv_besselJ_add (ν : ℂ) hsp
      have hodeU := hu_ode z hz
      dsimp only [Pi.sub_apply, Pi.mul_apply]
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul]
      apply mul_left_cancel₀ hz0
      linear_combination -(u z * hodeJ - Complex.besselJ (ν : ℂ) (z : ℂ) * hodeU)
    refine ⟨(Real.pi : ℂ) / 2 * cJ 1, (Real.pi : ℂ) / 2 * cY 1, fun z hz ↦ ?_⟩
    have hcJ_eq : cJ z = cJ 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hcJ_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hcJ_d t ht).deriv) hz one_pos
    have hcY_eq : cY z = cY 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht ↦ (hcY_d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hcY_d t ht).deriv) hz one_pos
    rw [← hcJ_eq, ← hcY_eq]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hwz := hwr z hz
    dsimp only [cJ, cY]
    have halg : (z : ℂ) * (u z * deriv (Complex.besselY (ν : ℂ)) (z : ℂ) -
          deriv u z * Complex.besselY (ν : ℂ) (z : ℂ)) * Complex.besselJ (ν : ℂ) (z : ℂ) +
        -((z : ℂ) * (u z * deriv (Complex.besselJ (ν : ℂ)) (z : ℂ) -
          deriv u z * Complex.besselJ (ν : ℂ) (z : ℂ))) * Complex.besselY (ν : ℂ) (z : ℂ) =
        u z * ((z : ℂ) * (Complex.besselJ (ν : ℂ) (z : ℂ) *
          deriv (Complex.besselY (ν : ℂ)) (z : ℂ) -
          deriv (Complex.besselJ (ν : ℂ)) (z : ℂ) * Complex.besselY (ν : ℂ) (z : ℂ))) := by ring
    rw [mul_assoc ((Real.pi : ℂ) / 2), mul_assoc ((Real.pi : ℂ) / 2), ← mul_add, halg, hwz]
    field_simp [hpi]
  obtain ⟨A, B, huAB⟩ := hu_lin
  have hGamma_dup : c * (2 : ℝ) ^ ν / (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν)) =
      Real.Gamma (2 * ν) := by
    have hdup := Real.Gamma_mul_Gamma_add_half ν
    have href := Real.Gamma_mul_Gamma_one_sub ν
    have hG1 : Real.Gamma (1 - ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hGν : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν0).ne'
    have h2pow : (2 : ℝ) ^ (ν - 1) * (2 : ℝ) ^ ν = (2 : ℝ) ^ (2 * ν - 1) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    have h2neg : (2 : ℝ) ^ (1 - 2 * ν) * (2 : ℝ) ^ (2 * ν - 1) = 1 := by
      rw [← Real.rpow_add two_pos, show 1 - 2 * ν + (2 * ν - 1) = 0 by ring, Real.rpow_zero]
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    dsimp only [c]
    have hdup' : (2 : ℝ) ^ (2 * ν - 1) * (Real.Gamma ν * Real.Gamma (ν + 1 / 2)) =
        Real.sqrt Real.pi * Real.Gamma (2 * ν) := by
      apply mul_left_cancel₀ (Real.rpow_pos_of_pos two_pos (1 - 2 * ν)).ne'
      rw [← mul_assoc, h2neg, one_mul]; linarith
    have href' : Real.Gamma ν * Real.Gamma (1 - ν) * Real.sin (Real.pi * ν) = Real.pi := by
      rw [href]; field_simp [hsin]
    rw [show Real.sqrt Real.pi * (2 : ℝ) ^ (ν - 1) * Real.Gamma (ν + 1 / 2) * (2 : ℝ) ^ ν =
      Real.sqrt Real.pi * ((2 : ℝ) ^ (ν - 1) * (2 : ℝ) ^ ν) * Real.Gamma (ν + 1 / 2) by ring, h2pow]
    rw [div_eq_iff (mul_ne_zero hsin hG1)]
    apply mul_left_cancel₀ hGν
    calc Real.Gamma ν * (Real.sqrt Real.pi * (2 : ℝ) ^ (2 * ν - 1) * Real.Gamma (ν + 1 / 2))
        = Real.sqrt Real.pi *
            ((2 : ℝ) ^ (2 * ν - 1) * (Real.Gamma ν * Real.Gamma (ν + 1 / 2))) := by ring
      _ = (Real.sqrt Real.pi * Real.sqrt Real.pi) * Real.Gamma (2 * ν) := by rw [hdup']; ring
      _ = Real.Gamma (2 * ν) * (Real.Gamma ν * Real.Gamma (1 - ν) * Real.sin (Real.pi * ν)) := by
            rw [hsqpi, href']; ring
      _ = Real.Gamma ν * (Real.Gamma (2 * ν) * (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν))) := by
            ring
  have hB0 : B = 0 := by
    have hw_lim : Tendsto (fun z : ℝ ↦ z ^ ν * w z) (𝓝[>] 0) (𝓝 (Real.Gamma (2 * ν))) := by
      have heq : ∀ z ∈ Ioi (0 : ℝ), z ^ ν * w z =
          ∫ s in Ioi (0 : ℝ), Real.exp (-s) * (s ^ 2 + z ^ 2) ^ (-μ) := by
        intro z (hz : 0 < z)
        have hcomp := integral_comp_mul_left_Ioi
          (fun s : ℝ ↦ Real.exp (-s) * (s ^ 2 + z ^ 2) ^ (-μ)) 0 hz
        rw [mul_zero, smul_eq_mul] at hcomp
        have hsub : ∫ t in Ioi (0 : ℝ), Real.exp (-(z * t)) * ((z * t) ^ 2 + z ^ 2) ^ (-μ) =
            z ^ (-2 * μ) * laplaceUnit μ z := by
          rw [laplaceUnit, ← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [show (z * t) ^ 2 + z ^ 2 = z ^ 2 * (t ^ 2 + 1) by ring,
            Real.mul_rpow (sq_nonneg z) (by positivity), ← Real.rpow_natCast z 2,
            ← Real.rpow_mul hz.le, neg_mul_eq_neg_mul]
          ring_nf
        have hmul := congrArg (z * ·) hcomp
        rw [← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul] at hmul
        rw [← hmul, hsub, show w z = z ^ ν * laplaceUnit μ z from rfl, ← mul_assoc,
          ← Real.rpow_add hz, show ν + ν = 1 - 2 * μ by dsimp [ν]; ring,
          ← mul_assoc, show z * z ^ (-2 * μ) = z ^ (1 - 2 * μ) by
            nth_rw 1 [← Real.rpow_one z]; rw [← Real.rpow_add hz]; ring_nf]
      have hdom_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ (-2 * μ)) (Ioi 0) := by
        simpa [show (2 * ν : ℝ) - 1 = -2 * μ by dsimp [ν]; ring, mul_comm] using
          Real.GammaIntegral_convergent (s := 2 * ν) (by positivity)
      have hlim_int : Tendsto
          (fun z : ℝ ↦ ∫ s in Ioi (0 : ℝ), Real.exp (-s) * (s ^ 2 + z ^ 2) ^ (-μ))
          (𝓝[>] 0) (𝓝 (∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (-2 * μ))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun s ↦ Real.exp (-s) * s ^ (-2 * μ)) ?_ ?_ hdom_int ?_
        · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
          exact ((Real.continuous_exp.comp continuous_neg).mul
            ((continuous_pow 2 |>.add continuous_const).rpow_const fun s ↦
              Or.inl (by positivity : s ^ 2 + z ^ 2 ≠ 0))).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with z _
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          rw [Real.norm_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hs2 : s ^ (-2 * μ) = (s ^ 2) ^ (-μ) := by
            rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]; congr 1; push_cast; ring
          rw [hs2]
          exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hs) (by linarith [sq_nonneg z])
            (by linarith)
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
          have hc : ContinuousAt (fun z : ℝ ↦ Real.exp (-s) * (s ^ 2 + z ^ 2) ^ (-μ)) 0 :=
            continuousAt_const.mul ((continuousAt_const.add (continuousAt_id.pow 2)).rpow_const
              (Or.inl (by positivity : s ^ 2 + (0 : ℝ) ^ 2 ≠ 0)))
          have h0 : Real.exp (-s) * (s ^ 2 + (0 : ℝ) ^ 2) ^ (-μ) =
              Real.exp (-s) * s ^ (-2 * μ) := by
            rw [zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast s 2,
              ← Real.rpow_mul hs.le]; congr 1; push_cast; ring_nf
          rw [← h0]
          exact hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      have hgam_eq : ∫ s in Ioi (0 : ℝ), Real.exp (-s) * s ^ (-2 * μ) = Real.Gamma (2 * ν) := by
        rw [Real.Gamma_eq_integral (by positivity : 0 < 2 * ν)]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
          rw [show (2 * ν : ℝ) - 1 = -2 * μ by dsimp [ν]; ring]
      rw [hgam_eq] at hlim_int
      exact hlim_int.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (heq z hz).symm)
    have hH_lim : Tendsto (fun z : ℝ ↦ ((z ^ ν : ℝ) : ℂ) * struveH (ν : ℂ) (z : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have hcore : Tendsto (fun z : ℝ ↦
          ((z / 2 : ℝ) ^ (ν + 1) * z ^ ν : ℝ) *
            Complex.modStruveLCore (ν : ℂ) (-(((z : ℂ) / 2) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
        have h0 : (0 : ℂ) * Complex.modStruveLCore (ν : ℂ) (-(((0 : ℂ) / 2) ^ 2)) = 0 := by simp
        rw [← h0]
        refine Tendsto.mul ?_ ?_
        · have hz1 : Tendsto (fun z : ℝ ↦ (z / 2) ^ (ν + 1)) (𝓝[>] 0) (𝓝 0) := by
            simpa [Real.zero_rpow (by linarith : ν + 1 ≠ 0)] using
              (((continuous_id.div_const 2).continuousAt (x := 0)).rpow_const
                (Or.inr (by linarith : 0 ≤ ν + 1))).tendsto.mono_left nhdsWithin_le_nhds
          have hz2 : Tendsto (fun z : ℝ ↦ z ^ ν) (𝓝[>] 0) (𝓝 0) := by
            have hc : ContinuousAt (fun x : ℝ ↦ x ^ ν) 0 :=
              continuousAt_id.rpow_const (Or.inr hν0.le)
            simpa [Real.zero_rpow hν0.ne'] using
              hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
          exact (Complex.continuous_ofReal.tendsto 0).comp (by simpa using hz1.mul hz2)
        · exact ((Complex.analyticAt_modStruveLCore (ν : ℂ) _).continuousAt.comp
            (((Complex.continuous_ofReal.div_const 2).pow 2).neg.continuousAt)).tendsto.mono_left
            nhdsWithin_le_nhds
      refine hcore.congr' (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ ?_)
      dsimp only
      rw [struveH_eq_cpow_mul_core (ν : ℂ) (Complex.ofReal_ne_zero.mpr hz.ne')]
      have hcpow : ((z : ℂ) / 2) ^ ((ν : ℂ) + 1) = (((z / 2) ^ (ν + 1) : ℝ) : ℂ) := by
        rw [show (z : ℂ) / 2 = ((z / 2 : ℝ) : ℂ) by push_cast; rfl,
          show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl,
          ← Complex.ofReal_cpow (half_pos hz).le]
      rw [hcpow]
      push_cast; ring
    have hJ_pos_lim : Tendsto (fun z : ℝ ↦ ((z ^ ν : ℝ) : ℂ) * Complex.besselJ (ν : ℂ) (z : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ ↦ (z ^ (2 * ν) : ℝ) * (z ^ (-ν) * Real.besselJ ν z))
          (𝓝[>] 0) (𝓝 (0 * ((2 : ℝ) ^ ν * Real.Gamma (ν + 1))⁻¹)) := by
        refine Tendsto.mul ?_ (Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν)
        have hc : ContinuousAt (fun x : ℝ ↦ x ^ (2 * ν)) 0 :=
          continuousAt_id.rpow_const (Or.inr (by positivity : 0 ≤ 2 * ν))
        simpa [Real.zero_rpow (by positivity : 2 * ν ≠ 0)] using
          hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rw [zero_mul] at h1
      refine ((Complex.continuous_ofReal.tendsto 0).comp h1).congr'
        (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [← Real.ofReal_besselJ_of_pos ν hz, ← Complex.ofReal_mul, ← mul_assoc,
        ← Real.rpow_add hz, show 2 * ν + -ν = ν by ring, Complex.ofReal_mul]
    have hJ_neg_rem : Tendsto (fun z : ℝ ↦ ((z ^ ν : ℝ) : ℂ) * Complex.besselJ (-(ν : ℂ)) (z : ℂ))
        (𝓝[>] 0) (𝓝 (((2 : ℝ) ^ ν / Real.Gamma (1 - ν) : ℝ) : ℂ)) := by
      have h1 := Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero (-ν)
      rw [neg_neg, show ((2 : ℝ) ^ (-ν) * Real.Gamma (-ν + 1))⁻¹ =
          (2 : ℝ) ^ ν / Real.Gamma (1 - ν) by
        rw [Real.rpow_neg zero_le_two, mul_inv, inv_inv, show -ν + 1 = 1 - ν by ring,
          div_eq_mul_inv]] at h1
      refine ((Complex.continuous_ofReal.tendsto _).comp h1).congr'
        (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring,
        ← Real.ofReal_besselJ_of_pos (-ν) hz, Complex.ofReal_mul]
    have hY_lim : Tendsto (fun z : ℝ ↦ ((z ^ ν : ℝ) : ℂ) * Complex.besselY (ν : ℂ) (z : ℂ))
        (𝓝[>] 0)
        (𝓝 (-(((2 : ℝ) ^ ν / (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν)) : ℝ) : ℂ))) := by
      have hsin_c : Complex.sin ((ν : ℂ) * Real.pi) = (Real.sin (Real.pi * ν) : ℂ) := by
        rw [mul_comm, ← Complex.ofReal_mul, Complex.ofReal_sin]
      have hcos_c : Complex.cos ((ν : ℂ) * Real.pi) = (Real.cos (Real.pi * ν) : ℂ) := by
        rw [mul_comm, ← Complex.ofReal_mul, Complex.ofReal_cos]
      have hlim := ((hJ_pos_lim.const_mul (Real.cos (Real.pi * ν) : ℂ)).sub hJ_neg_rem).div_const
        (Real.sin (Real.pi * ν) : ℂ)
      rw [mul_zero, zero_sub, neg_div] at hlim
      refine (hlim.congr' (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ ?_)).trans_eq ?_
      · rw [Complex.besselY_eq_of_sin_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne')
          (by rw [mul_comm (Real.pi : ℂ) (ν : ℂ), hsin_c]; exact Complex.ofReal_ne_zero.mpr hsin),
          mul_comm (Real.pi : ℂ) (ν : ℂ), hcos_c, hsin_c]
        ring
      · push_cast; ring_nf
    have hu_lim : Tendsto (fun z : ℝ ↦ ((z ^ ν : ℝ) : ℂ) * u z) (𝓝[>] 0) (𝓝 0) := by
      have h1 := ((Complex.continuous_ofReal.tendsto _).comp hw_lim).sub
        ((hH_lim.sub hY_lim).const_mul (c : ℂ))
      have h0 : (Real.Gamma (2 * ν) : ℂ) - (c : ℂ) * (0 -
          -(((2 : ℝ) ^ ν / (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν)) : ℝ) : ℂ)) = 0 := by
        have hreal0 : Real.Gamma (2 * ν) - c * (0 -
            -((2 : ℝ) ^ ν / (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν)))) = 0 := by
          rw [zero_sub, neg_neg, ← mul_div_assoc, hGamma_dup, sub_self]
        simpa only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
          Complex.ofReal_zero] using congrArg Complex.ofReal hreal0
      rw [h0] at h1
      refine h1.congr' (eventually_nhdsWithin_of_forall fun z _ ↦ ?_)
      dsimp only [Function.comp_apply, u]
      rw [Complex.ofReal_mul, struveK_def]; ring
    have huAB_lim : Tendsto (fun z : ℝ ↦ ((z ^ ν : ℝ) : ℂ) * u z) (𝓝[>] 0)
        (𝓝 (B * -(((2 : ℝ) ^ ν / (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν)) : ℝ) : ℂ))) := by
      have h1 := (hJ_pos_lim.const_mul A).add (hY_lim.const_mul B)
      rw [mul_zero, zero_add] at h1
      refine h1.congr' (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ ?_)
      change A * (((z ^ ν : ℝ) : ℂ) * Complex.besselJ (ν : ℂ) (z : ℂ)) +
        B * (((z ^ ν : ℝ) : ℂ) * Complex.besselY (ν : ℂ) (z : ℂ)) = ((z ^ ν : ℝ) : ℂ) * u z
      rw [huAB z hz]; ring
    have hB_mul := tendsto_nhds_unique huAB_lim hu_lim
    have hcoeff_ne :
        -(((2 : ℝ) ^ ν / (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν)) : ℝ) : ℂ) ≠ 0 := by
      rw [neg_ne_zero, Complex.ofReal_ne_zero]
      exact div_ne_zero (Real.rpow_pos_of_pos two_pos _).ne'
        (mul_ne_zero hsin (Real.Gamma_pos_of_pos (by linarith)).ne')
    exact (mul_eq_zero.mp hB_mul).resolve_right hcoeff_ne
  have hA0 : A = 0 := by
    let D : ℝ → ℝ := fun t ↦ (t ^ 2 + 1) ^ (-μ) - t ^ (-2 * μ)
    have hD_int : IntegrableOn D (Ioi 0) := by
      have h01 : IntegrableOn D (Ioc 0 1) := by
        have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (-2 * μ)) (Ioc 0 1) := by
          rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
          exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
        refine (h1.add h2).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hsq_le : (t ^ 2 + 1) ^ (-μ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg t]) (by linarith)
        have hpow_nn : 0 ≤ t ^ (-2 * μ) := Real.rpow_nonneg ht.1.le _
        have hsq_nn : 0 ≤ (t ^ 2 + 1) ^ (-μ) := Real.rpow_nonneg (by positivity) _
        rw [Real.norm_eq_abs]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hsq_nn, abs_of_nonneg hpow_nn]
        dsimp only [Pi.add_apply]
        linarith
      have h1inf : IntegrableOn D (Ioi 1) := by
        have hpow : IntegrableOn (fun t : ℝ ↦ μ * t ^ (-2 * μ - 2)) (Ioi 1) :=
          ((integrableOn_Ioi_rpow_iff zero_lt_one).mpr (by linarith)).const_mul μ
        refine hpow.mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hmv : ‖(t ^ 2 + 1) ^ (-μ) - (t ^ 2 + 0) ^ (-μ)‖ ≤
            (μ * (t ^ 2) ^ (-μ - 1)) * ‖(1 : ℝ) - 0‖ := by
          refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
            (f := fun s : ℝ ↦ (t ^ 2 + s) ^ (-μ)) (C := μ * (t ^ 2) ^ (-μ - 1)) ?_ ?_
            (convex_Icc 0 1) (by simp) (by simp)
          · intro s hs
            have hpos : 0 < t ^ 2 + s := by linarith [sq_pos_of_pos ht0, hs.1]
            exact (((hasDerivAt_id' s).const_add (t ^ 2)).rpow_const
              (Or.inl hpos.ne')).differentiableAt
          · intro s hs
            have hpos : 0 < t ^ 2 + s := by linarith [sq_pos_of_pos ht0, hs.1]
            have hd : HasDerivAt (fun x : ℝ ↦ (t ^ 2 + x) ^ (-μ))
                (-μ * (t ^ 2 + s) ^ (-μ - 1)) s :=
              (((hasDerivAt_id' s).const_add (t ^ 2)).rpow_const
                (Or.inl hpos.ne')).congr_deriv (by ring)
            rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hμ0,
              abs_of_pos (Real.rpow_pos_of_pos hpos _)]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) (by linarith [hs.1]) (by linarith))
              hμ0.le
        rw [add_zero, show (t ^ 2) ^ (-μ) = t ^ (-2 * μ) by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring,
          show (t ^ 2) ^ (-μ - 1) = t ^ (-2 * μ - 2) by
          rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring,
          sub_zero, norm_one, mul_one] at hmv
        exact hmv
      rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
      exact h01.union h1inf
    have hD_val : ∫ t in Ioi (0 : ℝ), D t =
        Real.sqrt Real.pi * Real.Gamma (μ - 1 / 2) / (2 * Real.Gamma μ) := by
      let Q : ℝ → ℝ := fun t ↦ t * (t ^ 2 + 1) ^ (-μ) - t ^ (1 - 2 * μ)
      let q' : ℝ → ℝ := fun t ↦ (1 - 2 * μ) * D t + 2 * μ * (t ^ 2 + 1) ^ (-(μ + 1))
      have hQ_cont : ContinuousOn Q (Ici 0) :=
        ((continuous_id.mul ((continuous_pow 2 |>.add continuous_const).rpow_const
          fun t ↦ Or.inl (by linarith [sq_nonneg t] : t ^ 2 + 1 ≠ 0))).sub
          (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith))).continuousOn
      have hQ_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt Q (q' t) t := by
        intro t (ht : 0 < t)
        have hpos : 0 < t ^ 2 + 1 := by positivity
        have h1 : HasDerivAt (fun u : ℝ ↦ u * (u ^ 2 + 1) ^ (-μ))
            (1 * (t ^ 2 + 1) ^ (-μ) + t * (-μ * (t ^ 2 + 1) ^ (-μ - 1) * (2 * t))) t :=
          (hasDerivAt_id' t).mul (((hasDerivAt_pow 2 t).add_const 1).rpow_const
            (Or.inl hpos.ne') |>.congr_deriv (by ring))
        have h2 : HasDerivAt (fun u : ℝ ↦ u ^ (1 - 2 * μ))
            ((1 - 2 * μ) * t ^ ((1 - 2 * μ) - 1)) t :=
          Real.hasDerivAt_rpow_const (p := 1 - 2 * μ) (Or.inl ht.ne')
        refine (h1.sub h2).congr_deriv ?_
        have hsplit : (t ^ 2 + 1) ^ (-μ) = (t ^ 2 + 1) * (t ^ 2 + 1) ^ (-μ - 1) := by
          nth_rw 2 [← Real.rpow_one (t ^ 2 + 1)]
          rw [← Real.rpow_add hpos]; congr 1; ring
        rw [show (1 - 2 * μ) - 1 = -2 * μ by ring]
        dsimp only [q', D]
        rw [show -(μ + 1) = -μ - 1 by ring]
        linear_combination 2 * μ * hsplit
      have hq'_int : IntegrableOn q' (Ioi 0) :=
        (hD_int.const_mul (1 - 2 * μ)).add
          ((real_integral_sq_add_one_rpow_neg (by linarith : 1 / 2 < μ + 1)).1.const_mul (2 * μ))
      have hQ_top : Tendsto Q atTop (𝓝 0) := by
        have hbd : ∀ᶠ t : ℝ in atTop, ‖Q t‖ ≤ μ * t ^ (-2 * μ - 1) := by
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with t (ht : 1 ≤ t)
          have ht0 : 0 < t := zero_lt_one.trans_le ht
          have hmv : ‖(t ^ 2 + 1) ^ (-μ) - (t ^ 2 + 0) ^ (-μ)‖ ≤
              (μ * (t ^ 2) ^ (-μ - 1)) * ‖(1 : ℝ) - 0‖ := by
            refine Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
              (f := fun s : ℝ ↦ (t ^ 2 + s) ^ (-μ)) (C := μ * (t ^ 2) ^ (-μ - 1)) ?_ ?_
              (convex_Icc 0 1) (by simp) (by simp)
            · intro s hs
              have hpos : 0 < t ^ 2 + s := by linarith [sq_pos_of_pos ht0, hs.1]
              exact (((hasDerivAt_id' s).const_add (t ^ 2)).rpow_const
                (Or.inl hpos.ne')).differentiableAt
            · intro s hs
              have hpos : 0 < t ^ 2 + s := by linarith [sq_pos_of_pos ht0, hs.1]
              have hd : HasDerivAt (fun x : ℝ ↦ (t ^ 2 + x) ^ (-μ))
                  (-μ * (t ^ 2 + s) ^ (-μ - 1)) s :=
                (((hasDerivAt_id' s).const_add (t ^ 2)).rpow_const
                  (Or.inl hpos.ne')).congr_deriv (by ring)
              rw [hd.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hμ0,
                abs_of_pos (Real.rpow_pos_of_pos hpos _)]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) (by linarith [hs.1]) (by linarith))
                hμ0.le
          rw [add_zero, show (t ^ 2) ^ (-μ) = t ^ (-2 * μ) by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring,
            show (t ^ 2) ^ (-μ - 1) = t ^ (-2 * μ - 2) by
            rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; push_cast; ring,
            sub_zero, norm_one, mul_one] at hmv
          have hQt : Q t = t * ((t ^ 2 + 1) ^ (-μ) - t ^ (-2 * μ)) := by
            dsimp [Q]; rw [show 1 - 2 * μ = 1 + (-2 * μ) by ring, Real.rpow_add ht0, Real.rpow_one]
            ring
          rw [hQt, norm_mul, Real.norm_of_nonneg ht0.le]
          calc t * ‖(t ^ 2 + 1) ^ (-μ) - t ^ (-2 * μ)‖
              ≤ t * (μ * t ^ (-2 * μ - 2)) := mul_le_mul_of_nonneg_left hmv ht0.le
            _ = μ * t ^ (-2 * μ - 1) := by
                have hp : t * t ^ (-2 * μ - 2) = t ^ (-2 * μ - 1) := by
                  nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht0]; congr 1; ring
                linear_combination μ * hp
        refine squeeze_zero_norm' hbd ?_
        have hlim := (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * μ + 1)).const_mul μ
        rw [mul_zero] at hlim
        exact hlim.congr fun t ↦ by rw [show -(2 * μ + 1) = -2 * μ - 1 by ring]
      have hibp := integral_Ioi_of_hasDerivAt_of_tendsto (hQ_cont 0 (by simp))
        hQ_deriv hq'_int hQ_top
      have hQ0 : Q 0 = 0 := by simp [Q, Real.zero_rpow (by linarith : 1 - 2 * μ ≠ 0)]
      rw [hQ0, sub_zero] at hibp
      have hadd : ∫ t in Ioi (0 : ℝ), q' t =
          (1 - 2 * μ) * (∫ t in Ioi (0 : ℝ), D t) +
            2 * μ * (∫ t in Ioi (0 : ℝ), (t ^ 2 + 1) ^ (-(μ + 1))) := by
        have hq_split : (∫ t in Ioi (0 : ℝ), (1 - 2 * μ) * D t + 2 * μ * (t ^ 2 + 1) ^ (-(μ + 1))) =
            (∫ t in Ioi (0 : ℝ), (1 - 2 * μ) * D t) +
              (∫ t in Ioi (0 : ℝ), 2 * μ * (t ^ 2 + 1) ^ (-(μ + 1))) :=
          integral_add (hD_int.const_mul (1 - 2 * μ))
            ((real_integral_sq_add_one_rpow_neg (by linarith : 1 / 2 < μ + 1)).1.const_mul (2 * μ))
        change (∫ t in Ioi (0 : ℝ), (1 - 2 * μ) * D t + 2 * μ * (t ^ 2 + 1) ^ (-(μ + 1))) = _
        rw [hq_split, integral_const_mul, integral_const_mul]
      rw [hadd] at hibp
      have hval := (real_integral_sq_add_one_rpow_neg (by linarith : 1 / 2 < μ + 1)).2
      rw [show μ + 1 - 1 / 2 = (μ - 1 / 2) + 1 by ring,
        Real.Gamma_add_one (by linarith : μ - 1 / 2 ≠ 0),
        Real.Gamma_add_one hμ0.ne'] at hval
      rw [hval] at hibp
      have h12 : 1 - 2 * μ ≠ 0 := by linarith
      have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ0).ne'
      have hval_simp : 2 * μ * (Real.sqrt Real.pi * ((μ - 1 / 2) * Real.Gamma (μ - 1 / 2)) /
          (2 * (μ * Real.Gamma μ))) =
          -(1 - 2 * μ) * (Real.sqrt Real.pi * Real.Gamma (μ - 1 / 2) / (2 * Real.Gamma μ)) := by
        field_simp [hμ0.ne', hGμ]; ring
      rw [hval_simp] at hibp
      have hfactor : (1 - 2 * μ) * ((∫ t in Ioi (0 : ℝ), D t) -
          Real.sqrt Real.pi * Real.Gamma (μ - 1 / 2) / (2 * Real.Gamma μ)) = 0 := by
        linarith [hibp]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left h12)
    have hD_lim : Tendsto
        (fun z : ℝ ↦ laplaceUnit μ z - Real.Gamma (2 * ν) * z ^ (-2 * ν)) (𝓝[>] 0)
        (𝓝 (Real.sqrt Real.pi * Real.Gamma (μ - 1 / 2) / (2 * Real.Gamma μ))) := by
      have heq : ∀ z ∈ Ioi (0 : ℝ),
          laplaceUnit μ z - Real.Gamma (2 * ν) * z ^ (-2 * ν) =
            ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * D t := by
        intro z (hz : 0 < z)
        have hi_pow : IntegrableOn (fun t : ℝ ↦ Real.exp (-z * t) * t ^ (-2 * μ)) (Ioi 0) := by
          simpa [show (2 * ν : ℝ) - 1 = -2 * μ by dsimp [ν]; ring, mul_comm] using
            integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -2 * μ) (b := z)
              (by linarith) one_pos hz
        have hi_pow_val : ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * t ^ (-2 * μ) =
            Real.Gamma (2 * ν) * z ^ (-2 * ν) := by
          have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < 2 * ν) hz
          have h2 : ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * t ^ (-2 * μ) =
              ∫ t in Ioi (0 : ℝ), t ^ (2 * ν - 1) * Real.exp (-(z * t)) :=
            setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
              rw [show 2 * ν - 1 = -2 * μ by dsimp [ν]; ring]; ring_nf
          rw [h2, h1, one_div, Real.inv_rpow hz.le, ← Real.rpow_neg hz.le,
            show -(2 * ν) = -2 * ν by ring, mul_comm]
        have hi_lap := integrableOn_pow_mul_exp_neg_mul_sq_add_one (μ := μ) hz 0
        have hi_lap' : IntegrableOn (fun t : ℝ ↦ Real.exp (-z * t) * (t ^ 2 + 1) ^ (-μ)) (Ioi 0) :=
          hi_lap.congr (Eventually.of_forall fun t ↦ by dsimp; rw [pow_zero, one_mul])
        rw [laplaceUnit, ← hi_pow_val, ← integral_sub hi_lap' hi_pow]
        exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [D]; ring
      have hdom : Tendsto (fun z : ℝ ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * D t) (𝓝[>] 0)
          (𝓝 (∫ t in Ioi (0 : ℝ), D t)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖D t‖) ?_ ?_ hD_int.norm ?_
        · filter_upwards [self_mem_nhdsWithin] with z _
          exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-z * t)).aestronglyMeasurable).mul
            hD_int.aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          have hc : Continuous (fun z : ℝ ↦ Real.exp (-z * t) * D t) :=
            (Real.continuous_exp.comp (continuous_neg.mul continuous_const)).mul continuous_const
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      rw [hD_val] at hdom
      exact hdom.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (heq z hz).symm)
    have hH_neg_lim : Tendsto (fun z : ℝ ↦ ((z ^ (-ν) : ℝ) : ℂ) * struveH (ν : ℂ) (z : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have hcore : Tendsto (fun z : ℝ ↦
          ((2 : ℝ) ^ (-(ν + 1)) * z : ℝ) *
            Complex.modStruveLCore (ν : ℂ) (-(((z : ℂ) / 2) ^ 2))) (𝓝[>] 0) (𝓝 0) := by
        have h0 : (0 : ℂ) * Complex.modStruveLCore (ν : ℂ) (-(((0 : ℂ) / 2) ^ 2)) = 0 := by simp
        rw [← h0]
        refine Tendsto.mul ?_ ?_
        · have hz0 : Tendsto (fun z : ℝ ↦ (2 : ℝ) ^ (-(ν + 1)) * z) (𝓝[>] 0) (𝓝 0) := by
            have h := (continuous_const.mul continuous_id :
              Continuous fun z : ℝ ↦ (2 : ℝ) ^ (-(ν + 1)) * z).continuousAt (x := 0)
            have ht : Tendsto (fun z : ℝ ↦ (2 : ℝ) ^ (-(ν + 1)) * z) (𝓝[>] 0)
                (𝓝 ((2 : ℝ) ^ (-(ν + 1)) * 0)) := h.tendsto.mono_left nhdsWithin_le_nhds
            simpa using ht
          exact (Complex.continuous_ofReal.tendsto 0).comp hz0
        · exact ((Complex.analyticAt_modStruveLCore (ν : ℂ) _).continuousAt.comp
            (((Complex.continuous_ofReal.div_const 2).pow 2).neg.continuousAt)).tendsto.mono_left
            nhdsWithin_le_nhds
      refine hcore.congr' (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ ?_)
      dsimp only
      rw [struveH_eq_cpow_mul_core (ν : ℂ) (Complex.ofReal_ne_zero.mpr hz.ne'),
        show ((z : ℂ) / 2) ^ ((ν : ℂ) + 1) = (((z / 2 : ℝ) ^ (ν + 1) : ℝ) : ℂ) by
          rw [show (z : ℂ) / 2 = ((z / 2 : ℝ) : ℂ) by push_cast; rfl,
            show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (half_pos hz).le],
        ← mul_assoc, ← Complex.ofReal_mul]
      have hpow : z ^ (-ν) * (z / 2) ^ (ν + 1) = (2 : ℝ) ^ (-(ν + 1)) * z := by
        rw [div_eq_mul_inv, Real.mul_rpow hz.le (by positivity), Real.inv_rpow zero_le_two,
          ← Real.rpow_neg zero_le_two]
        calc z ^ (-ν) * (z ^ (ν + 1) * (2 : ℝ) ^ (-(ν + 1)))
            = (2 : ℝ) ^ (-(ν + 1)) * (z ^ (-ν) * z ^ (ν + 1)) := by ring
          _ = (2 : ℝ) ^ (-(ν + 1)) * z := by
                rw [← Real.rpow_add hz, show -ν + (ν + 1) = 1 by ring, Real.rpow_one]
      rw [hpow]
    have hJ_pos_lim : Tendsto
        (fun z : ℝ ↦ ((z ^ (-ν) : ℝ) : ℂ) * Complex.besselJ (ν : ℂ) (z : ℂ))
        (𝓝[>] 0) (𝓝 ((((2 : ℝ) ^ ν * Real.Gamma (ν + 1))⁻¹ : ℝ) : ℂ)) := by
      refine ((Complex.continuous_ofReal.tendsto _).comp
        (Real.tendsto_rpow_neg_mul_besselJ_nhdsGT_zero ν)).congr'
        (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Complex.ofReal_mul, Real.ofReal_besselJ_of_pos ν hz]
    have hJ_neg_rem : Tendsto (fun z : ℝ ↦
        ((z ^ (-ν) : ℝ) : ℂ) * Complex.besselJ (-(ν : ℂ)) (z : ℂ) -
          (((2 : ℝ) ^ ν / Real.Gamma (1 - ν) * z ^ (-2 * ν) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ ↦ z ^ (-ν) * Real.besselJRemainder (-ν) z) (𝓝[>] 0) (𝓝 0) := by
        have ho := (Real.isBigO_besselJRemainder_nhdsGT_zero (-ν)).bound
        obtain ⟨M, hM⟩ := ho
        have hlim : Tendsto (fun z : ℝ ↦ M * z ^ (2 - 2 * ν)) (𝓝[>] 0)
            (𝓝 (M * (0 : ℝ) ^ (2 - 2 * ν))) :=
          (((continuousAt_id (x := (0 : ℝ))).rpow_const
            (Or.inr (by linarith : 0 ≤ 2 - 2 * ν))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Ioi 0))).const_mul M
        rw [Real.zero_rpow (by linarith : 2 - 2 * ν ≠ 0), mul_zero] at hlim
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [self_mem_nhdsWithin, hM] with z (hz : 0 < z) hbd
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)]
        have h1 : ‖Real.besselJRemainder (-ν) z‖ ≤ M * z ^ (-ν + 2) := by
          simpa [Real.norm_of_nonneg (Real.rpow_nonneg hz.le _)] using hbd
        calc z ^ (-ν) * ‖Real.besselJRemainder (-ν) z‖
            ≤ z ^ (-ν) * (M * z ^ (-ν + 2)) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hz.le _)
          _ = M * z ^ (2 - 2 * ν) := by
              rw [mul_left_comm, ← Real.rpow_add hz]; congr 2; ring
      refine ((Complex.continuous_ofReal.tendsto 0).comp h1).congr'
        (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [show -(ν : ℂ) = ((-ν : ℝ) : ℂ) by push_cast; ring, ← Real.ofReal_besselJ_of_pos (-ν) hz,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1
      rw [Real.besselJ_eq_leading_add_remainder (-ν) z, mul_add]
      have hlead : z ^ (-ν) * ((z / 2) ^ (-ν) / Real.Gamma (-ν + 1)) =
          (2 : ℝ) ^ ν / Real.Gamma (1 - ν) * z ^ (-2 * ν) := by
        rw [Real.div_rpow hz.le zero_le_two, Real.rpow_neg zero_le_two,
          show -ν + 1 = 1 - ν by ring]
        have h2v : ((2 : ℝ) ^ ν)⁻¹ ≠ 0 := inv_ne_zero (Real.rpow_pos_of_pos two_pos _).ne'
        have hG1 : Real.Gamma (1 - ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        calc z ^ (-ν) * (z ^ (-ν) / ((2 : ℝ) ^ ν)⁻¹ / Real.Gamma (1 - ν))
            = (2 : ℝ) ^ ν / Real.Gamma (1 - ν) * (z ^ (-ν) * z ^ (-ν)) := by
                field_simp [h2v, hG1]
          _ = (2 : ℝ) ^ ν / Real.Gamma (1 - ν) * z ^ (-2 * ν) := by
                rw [← Real.rpow_add hz]; congr 2; ring
      rw [hlead, add_sub_cancel_left]
    have href_const : Real.sqrt Real.pi * Real.Gamma (μ - 1 / 2) / (2 * Real.Gamma μ) +
        c * Real.cos (Real.pi * ν) / (Real.sin (Real.pi * ν) * (2 : ℝ) ^ ν * Real.Gamma (ν + 1)) =
        0 := by
      have href1 := Real.Gamma_mul_Gamma_one_sub (-ν)
      have href2 := Real.Gamma_mul_Gamma_one_sub (ν + 1 / 2)
      have hGμ : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ0).ne'
      have hGν1 : Real.Gamma (ν + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hGνh : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
      have hcos_eq : Real.sin (Real.pi * (ν + 1 / 2)) = Real.cos (Real.pi * ν) := by
        rw [mul_add, mul_comm Real.pi (1 / 2), ← Real.sin_add_pi_div_two]
        congr 1; ring
      have hsin_neg : Real.sin (Real.pi * (-ν)) = -Real.sin (Real.pi * ν) := by
        rw [mul_neg, Real.sin_neg]
      rw [show 1 - -ν = ν + 1 by ring, hsin_neg] at href1
      rw [show 1 - (ν + 1 / 2) = μ by dsimp [ν]; ring, hcos_eq] at href2
      have hG_mnh : Real.Gamma (μ - 1 / 2) = Real.Gamma (-ν) := by congr 1; dsimp [ν]; ring
      have h2_cancel : (2 : ℝ) ^ (ν - 1) / (2 : ℝ) ^ ν = 2⁻¹ := by
        rw [div_eq_mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos,
          show ν - 1 + -ν = -1 by ring, Real.rpow_neg_one]
      have hc_simp : c * Real.cos (Real.pi * ν) /
          (Real.sin (Real.pi * ν) * (2 : ℝ) ^ ν * Real.Gamma (ν + 1)) =
          Real.sqrt Real.pi / 2 * ((Real.Gamma (ν + 1 / 2) * Real.cos (Real.pi * ν)) /
            (Real.sin (Real.pi * ν) * Real.Gamma (ν + 1))) := by
        dsimp only [c]
        calc Real.sqrt Real.pi * (2 : ℝ) ^ (ν - 1) * Real.Gamma (ν + 1 / 2) *
              Real.cos (Real.pi * ν) /
              (Real.sin (Real.pi * ν) * (2 : ℝ) ^ ν * Real.Gamma (ν + 1))
            = Real.sqrt Real.pi * ((2 : ℝ) ^ (ν - 1) / (2 : ℝ) ^ ν) *
                ((Real.Gamma (ν + 1 / 2) * Real.cos (Real.pi * ν)) /
                  (Real.sin (Real.pi * ν) * Real.Gamma (ν + 1))) := by ring
          _ = Real.sqrt Real.pi / 2 * ((Real.Gamma (ν + 1 / 2) * Real.cos (Real.pi * ν)) /
                (Real.sin (Real.pi * ν) * Real.Gamma (ν + 1))) := by rw [h2_cancel]; ring
      rw [hG_mnh, hc_simp]
      have hrat : Real.Gamma (ν + 1 / 2) * Real.cos (Real.pi * ν) /
          (Real.sin (Real.pi * ν) * Real.Gamma (ν + 1)) = -(Real.Gamma (-ν) / Real.Gamma μ) := by
        have h1 : Real.Gamma (-ν) = -Real.pi / (Real.sin (Real.pi * ν) * Real.Gamma (ν + 1)) := by
          field_simp [hsin, hGν1] at href1 ⊢; linarith
        have hcos_ne : Real.cos (Real.pi * ν) ≠ 0 := by
          intro hc0; rw [hc0, div_zero] at href2; exact mul_ne_zero hGνh hGμ href2
        have h2 : Real.Gamma (ν + 1 / 2) * Real.cos (Real.pi * ν) = Real.pi / Real.Gamma μ := by
          rw [eq_div_iff hGμ]
          have h2' := (eq_div_iff hcos_ne).mp href2
          linarith
        rw [h1, h2]; ring
      rw [hrat]; ring
    have hu_neg_lim : Tendsto (fun z : ℝ ↦ ((z ^ (-ν) : ℝ) : ℂ) * u z) (𝓝[>] 0) (𝓝 0) := by
      have hsin_c : Complex.sin ((ν : ℂ) * Real.pi) = (Real.sin (Real.pi * ν) : ℂ) := by
        rw [mul_comm, ← Complex.ofReal_mul, Complex.ofReal_sin]
      have hcos_c : Complex.cos ((ν : ℂ) * Real.pi) = (Real.cos (Real.pi * ν) : ℂ) := by
        rw [mul_comm, ← Complex.ofReal_mul, Complex.ofReal_cos]
      have heq_u : ∀ z ∈ Ioi (0 : ℝ), ((z ^ (-ν) : ℝ) : ℂ) * u z =
          ((laplaceUnit μ z - Real.Gamma (2 * ν) * z ^ (-2 * ν) : ℝ) : ℂ) -
            (c : ℂ) * (((z ^ (-ν) : ℝ) : ℂ) * struveH (ν : ℂ) (z : ℂ)) +
            (c : ℂ) * (Real.cos (Real.pi * ν) : ℂ) / (Real.sin (Real.pi * ν) : ℂ) *
              (((z ^ (-ν) : ℝ) : ℂ) * Complex.besselJ (ν : ℂ) (z : ℂ)) -
            (c : ℂ) / (Real.sin (Real.pi * ν) : ℂ) *
              (((z ^ (-ν) : ℝ) : ℂ) * Complex.besselJ (-(ν : ℂ)) (z : ℂ) -
                (((2 : ℝ) ^ ν / Real.Gamma (1 - ν) * z ^ (-2 * ν) : ℝ) : ℂ)) := by
        intro z (hz : 0 < z)
        have hY := Complex.besselY_eq_of_sin_ne_zero (Complex.ofReal_ne_zero.mpr hz.ne')
          (by rw [mul_comm (Real.pi : ℂ) (ν : ℂ), hsin_c]; exact Complex.ofReal_ne_zero.mpr hsin)
        rw [mul_comm (Real.pi : ℂ) (ν : ℂ), hcos_c, hsin_c] at hY
        have hgam_c : (c : ℂ) / (Real.sin (Real.pi * ν) : ℂ) *
            (((2 : ℝ) ^ ν / Real.Gamma (1 - ν) * z ^ (-2 * ν) : ℝ) : ℂ) =
            ((Real.Gamma (2 * ν) * z ^ (-2 * ν) : ℝ) : ℂ) := by
          have hg := congrArg (fun r : ℝ ↦ (r * z ^ (-2 * ν) : ℝ)) hGamma_dup
          have h1 : (c * (2 : ℝ) ^ ν / (Real.sin (Real.pi * ν) * Real.Gamma (1 - ν))) *
              z ^ (-2 * ν) = c / Real.sin (Real.pi * ν) *
                ((2 : ℝ) ^ ν / Real.Gamma (1 - ν) * z ^ (-2 * ν)) := by ring
          rw [h1] at hg
          exact_mod_cast hg
        have hw_eq : ((z ^ (-ν) : ℝ) : ℂ) * (w z : ℂ) = (laplaceUnit μ z : ℂ) := by
          rw [← Complex.ofReal_mul]; congr 1
          dsimp [w]; rw [← mul_assoc, ← Real.rpow_add hz, neg_add_cancel, Real.rpow_zero, one_mul]
        have hY' : struveK (ν : ℂ) (z : ℂ) = struveH (ν : ℂ) (z : ℂ) -
            (((Real.cos (Real.pi * ν) : ℂ) * Complex.besselJ (ν : ℂ) (z : ℂ) -
              Complex.besselJ (-(ν : ℂ)) (z : ℂ)) / (Real.sin (Real.pi * ν) : ℂ)) := by
          rw [struveK_def, hY]
        have hsin_neC : (Real.sin (Real.pi * ν) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
        have hsum_eq : (laplaceUnit μ z : ℂ) -
            (c : ℂ) * (((z ^ (-ν) : ℝ) : ℂ) * struveH (ν : ℂ) (z : ℂ)) +
            (c : ℂ) * (Real.cos (Real.pi * ν) : ℂ) / (Real.sin (Real.pi * ν) : ℂ) *
              (((z ^ (-ν) : ℝ) : ℂ) * Complex.besselJ (ν : ℂ) (z : ℂ)) -
            (c : ℂ) / (Real.sin (Real.pi * ν) : ℂ) *
              (((z ^ (-ν) : ℝ) : ℂ) * Complex.besselJ (-(ν : ℂ)) (z : ℂ)) =
            (laplaceUnit μ z : ℂ) -
              (c : ℂ) * (((z ^ (-ν) : ℝ) : ℂ) * struveH (ν : ℂ) (z : ℂ) -
                ((z ^ (-ν) : ℝ) : ℂ) * (((Real.cos (Real.pi * ν) : ℂ) *
                  Complex.besselJ (ν : ℂ) (z : ℂ) - Complex.besselJ (-(ν : ℂ)) (z : ℂ)) /
                  (Real.sin (Real.pi * ν) : ℂ))) := by
          field_simp [hsin_neC]; ring
        have hleft : ((z ^ (-ν) : ℝ) : ℂ) * u z =
            (laplaceUnit μ z : ℂ) - (c : ℂ) * (((z ^ (-ν) : ℝ) : ℂ) * struveH (ν : ℂ) (z : ℂ) -
              ((z ^ (-ν) : ℝ) : ℂ) * (((Real.cos (Real.pi * ν) : ℂ) *
                Complex.besselJ (ν : ℂ) (z : ℂ) - Complex.besselJ (-(ν : ℂ)) (z : ℂ)) /
                (Real.sin (Real.pi * ν) : ℂ))) := by
          dsimp only [u]; rw [mul_sub, hw_eq, hY']; ring
        have hsub_c : ((laplaceUnit μ z - Real.Gamma (2 * ν) * z ^ (-2 * ν) : ℝ) : ℂ) =
            (laplaceUnit μ z : ℂ) - ((Real.Gamma (2 * ν) * z ^ (-2 * ν) : ℝ) : ℂ) :=
          Complex.ofReal_sub _ _
        rw [hleft, ← hsum_eq, hsub_c, ← hgam_c]; ring
      have htot := ((((Complex.continuous_ofReal.tendsto _).comp hD_lim).sub
          (hH_neg_lim.const_mul (c : ℂ))).add
          (hJ_pos_lim.const_mul ((c : ℂ) * (Real.cos (Real.pi * ν) : ℂ) /
            (Real.sin (Real.pi * ν) : ℂ)))).sub
          (hJ_neg_rem.const_mul ((c : ℂ) / (Real.sin (Real.pi * ν) : ℂ)))
      have h0 : ((Real.sqrt Real.pi * Real.Gamma (μ - 1 / 2) / (2 * Real.Gamma μ) : ℝ) : ℂ) -
          (c : ℂ) * 0 + (c : ℂ) * (Real.cos (Real.pi * ν) : ℂ) / (Real.sin (Real.pi * ν) : ℂ) *
          ((((2 : ℝ) ^ ν * Real.Gamma (ν + 1))⁻¹ : ℝ) : ℂ) -
          (c : ℂ) / (Real.sin (Real.pi * ν) : ℂ) * 0 = 0 := by
        have hcr := congrArg Complex.ofReal href_const
        push_cast at hcr ⊢
        linear_combination hcr
      rw [h0] at htot
      exact htot.congr' (eventually_nhdsWithin_of_forall fun z hz ↦ (heq_u z hz).symm)
    have huA_lim : Tendsto (fun z : ℝ ↦ ((z ^ (-ν) : ℝ) : ℂ) * u z) (𝓝[>] 0)
        (𝓝 (A * ((((2 : ℝ) ^ ν * Real.Gamma (ν + 1))⁻¹ : ℝ) : ℂ))) := by
      refine (hJ_pos_lim.const_mul A).congr'
        (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) ↦ ?_)
      dsimp only
      rw [huAB z hz, hB0, zero_mul, add_zero]; ring
    have hA_mul := tendsto_nhds_unique huA_lim hu_neg_lim
    have hcA_ne : ((((2 : ℝ) ^ ν * Real.Gamma (ν + 1))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact inv_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos two_pos _).ne'
        (Real.Gamma_pos_of_pos (by positivity)).ne')
    exact (mul_eq_zero.mp hA_mul).resolve_right hcA_ne
  have hu0 : u y = 0 := by rw [huAB y hy, hA0, hB0]; simp
  have hcw := sub_eq_zero.mp hu0
  have hy_ne : (((y ^ ν : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hy _).ne'
  have h2_c : (c : ℂ) / ((y ^ ν : ℝ) : ℂ) =
      (Real.sqrt Real.pi : ℂ) * (Real.Gamma (1 - μ) : ℂ) /
        (2 * ((y / 2 : ℝ) : ℂ) ^ ((1 / 2 - μ : ℝ) : ℂ)) := by
    have hreal : c / y ^ ν =
        Real.sqrt Real.pi * Real.Gamma (1 - μ) / (2 * (y / 2) ^ (1 / 2 - μ)) := by
      dsimp only [c, ν]
      have hG : (1 / 2 - μ : ℝ) + 1 / 2 = 1 - μ := by ring
      rw [hG, Real.div_rpow hy.le zero_le_two,
        show (2 : ℝ) ^ ((1 / 2 - μ) - 1) = (2 : ℝ) ^ (1 / 2 - μ) * 2⁻¹ by
          rw [sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_neg_one]]
      have h2ne : (2 : ℝ) ^ (1 / 2 - μ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have hyne : y ^ (1 / 2 - μ) ≠ 0 := (Real.rpow_pos_of_pos hy _).ne'
      field_simp [h2ne, hyne]
    have hc := congrArg Complex.ofReal hreal
    rw [← Complex.ofReal_cpow (half_pos hy).le]
    push_cast at hc ⊢
    exact hc
  rw [show (laplaceUnit μ y : ℂ) = (w y : ℂ) / ((y ^ ν : ℝ) : ℂ) by
    exact (eq_div_iff hy_ne).mpr (by rw [← Complex.ofReal_mul]; congr 1; dsimp [w]; ring),
    hcw, mul_div_right_comm, h2_c]

/-- Exact evaluation of $J_\mu(a; \lambda)$ in terms of Struve's difference function
$\mathbf{K}_{1/2 - \mu}(\lambda a)$ for all $\mu < 1$, $\lambda > 0$, and $a \in \Sigma_{\pi / 2}$
(`main.tex` ``). -/
theorem laplaceMathieuIntegral_eq_struveK {μ : ℝ} (hμ : μ < 1) {a : ℂ} {lam : ℝ}
    (hlam : 0 < lam) (ha : a ∈ Complex.openSector (Real.pi / 2)) :
    laplaceMathieuIntegral μ a lam =
      (Real.sqrt Real.pi : ℂ) * a ^ ((1 - 2 * μ : ℝ) : ℂ) * (Real.Gamma (1 - μ) : ℂ) /
        (2 * ((1 / 2 : ℂ) * (lam : ℂ) * a) ^ ((1 / 2 - μ : ℝ) : ℂ)) *
        struveK ((1 / 2 - μ : ℝ) : ℂ) ((lam : ℂ) * a) := by
  -- Step 1: extend from μ ∈ (0, 1/2) to all μ < 1 at a = 1 for any y > 0 by analyticity in μ
  have hunit_all : ∀ {μ₀ y : ℝ}, μ₀ < 1 → 0 < y →
      (laplaceUnit μ₀ y : ℂ) =
        (Real.sqrt Real.pi : ℂ) * (Real.Gamma (1 - μ₀) : ℂ) /
          (2 * ((y / 2 : ℝ) : ℂ) ^ ((1 / 2 - μ₀ : ℝ) : ℂ)) *
          struveK ((1 / 2 - μ₀ : ℝ) : ℂ) (y : ℂ) := by
    intro μ₀ y hμ₀ hy
    let F : ℂ → ℂ := fun z ↦
      ∫ t in Ioi (0 : ℝ), (Real.exp (-y * t) : ℂ) * ((t ^ 2 + 1 : ℝ) : ℂ) ^ (-z)
    let G : ℂ → ℂ := fun z ↦
      (Real.sqrt Real.pi : ℂ) * Complex.Gamma (1 - z) /
        (2 * ((y / 2 : ℝ) : ℂ) ^ (1 / 2 - z)) * struveK (1 / 2 - z) (y : ℂ)
    have hF_diff : Differentiable ℂ F := fun z₀ ↦ by
      let R : ℝ := |z₀.re| + 1
      let M : ℕ := ⌈R⌉₊ + 1
      have hM : R ≤ (M : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast Nat.le_succ ⌈R⌉₊)
      let bound : ℝ → ℝ := fun t ↦ Real.exp (-y * t) * (t ^ 2 + 1) ^ M
      have hbd_int : IntegrableOn bound (Ioi 0) :=
        integrableOn_exp_neg_mul_one_add_sq_pow hy M
      have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := volume.restrict (Ioi (0 : ℝ))) (s := Metric.ball z₀ 1)
        (F := fun z t ↦ (Real.exp (-y * t) : ℂ) * ((t ^ 2 + 1 : ℝ) : ℂ) ^ (-z))
        (F' := fun z t ↦ -((Real.log (t ^ 2 + 1) : ℝ) : ℂ) *
          ((Real.exp (-y * t) : ℂ) * ((t ^ 2 + 1 : ℝ) : ℂ) ^ (-z)))
        (bound := bound)
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
        (Eventually.of_forall fun z ↦ by
          refine Continuous.aestronglyMeasurable ?_
          refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).mul ?_
          exact Continuous.cpow (Complex.continuous_ofReal.comp (by fun_prop)) continuous_const
            fun t ↦ Complex.ofReal_mem_slitPlane.mpr (by positivity))
        (by
          refine hbd_int.mono' ?_ ?_
          · refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).aestronglyMeasurable.mul ?_
            exact (Continuous.cpow (Complex.continuous_ofReal.comp (by fun_prop)) continuous_const
              fun t ↦ Complex.ofReal_mem_slitPlane.mpr (by positivity)).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
            have ht1 : 1 ≤ t ^ 2 + 1 := by linarith [sq_nonneg t]
            dsimp only [bound]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
              Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re,
              ← Real.rpow_natCast (t ^ 2 + 1) M]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [neg_le_abs z₀.re, hM]))
        (by
          refine ((Complex.continuous_ofReal.comp ((continuous_pow 2 |>.add continuous_const).log
            fun t ↦ (by positivity : 0 < t ^ 2 + 1).ne')).neg.mul
              ?_).aestronglyMeasurable
          refine (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).mul ?_
          exact Continuous.cpow (Complex.continuous_ofReal.comp (by fun_prop)) continuous_const
            fun t ↦ Complex.ofReal_mem_slitPlane.mpr (by positivity))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ z hz
          have ht1 : 1 ≤ t ^ 2 + 1 := by linarith [sq_nonneg t]
          have hlog_le : Real.log (t ^ 2 + 1) ≤ t ^ 2 + 1 :=
            (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
          have hre_le : -z.re ≤ R := by
            rw [Metric.mem_ball, dist_eq_norm] at hz
            have h1 := Complex.abs_re_le_norm (z - z₀)
            rw [Complex.sub_re] at h1
            linarith [abs_le.mp h1, neg_le_abs z₀.re]
          rw [norm_mul, norm_neg, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.log_nonneg ht1), Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le,
            Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
          have hexp_le : (t ^ 2 + 1) ^ (-z.re) ≤ (t ^ 2 + 1) ^ (M - 1) := by
            rw [← Real.rpow_natCast (t ^ 2 + 1) (M - 1)]
            have hM1 : R ≤ ((M - 1 : ℕ) : ℝ) := by
              have hle := Nat.le_ceil R
              dsimp [M]; exact hle
            exact Real.rpow_le_rpow_of_exponent_le ht1 (hre_le.trans hM1)
          dsimp only [bound]
          calc Real.log (t ^ 2 + 1) * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (-z.re))
              ≤ (t ^ 2 + 1) * (Real.exp (-y * t) * (t ^ 2 + 1) ^ (M - 1)) :=
                mul_le_mul hlog_le (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le)
                  (by positivity) (by positivity)
            _ = Real.exp (-y * t) * (t ^ 2 + 1) ^ M := by
                rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ M)])
        hbd_int
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ z _
          have hpos : 0 < t ^ 2 + 1 := by positivity
          have hd1 : HasDerivAt (fun w : ℂ ↦ ((t ^ 2 + 1 : ℝ) : ℂ) ^ (-w))
              (((t ^ 2 + 1 : ℝ) : ℂ) ^ (-z) * Complex.log ((t ^ 2 + 1 : ℝ) : ℂ) * (-1)) z :=
            (hasDerivAt_id z).neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))
          refine (hd1.const_mul (Real.exp (-y * t) : ℂ)).congr_deriv ?_
          rw [← Complex.ofReal_log hpos.le]; ring)).2
      exact hd.differentiableAt
    have hF_ana : AnalyticOnNhd ℂ F {z : ℂ | z.re < 1} :=
      (hF_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
    have hG_ana : AnalyticOnNhd ℂ G {z : ℂ | z.re < 1} := by
      have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
      refine (DifferentiableOn.analyticOnNhd ?_ hopen)
      intro z (hz : z.re < 1)
      have hgam_diff : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 - w)) z := by
        have hre : ∀ m : ℕ, 1 - z ≠ -(m : ℂ) := fun m hm ↦ by
          have h1 := congrArg Complex.re hm
          simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at h1
          linarith [m.cast_nonneg (α := ℝ)]
        exact (Complex.differentiableAt_Gamma _ hre).comp z
          (differentiableAt_const 1 |>.sub differentiableAt_id)
      have hy2_ne : ((y / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hy).ne'
      have hpow_diff : DifferentiableAt ℂ (fun w : ℂ ↦ ((y / 2 : ℝ) : ℂ) ^ (1 / 2 - w)) z :=
        (differentiableAt_const (1 / 2 : ℂ) |>.sub differentiableAt_id).const_cpow (Or.inl hy2_ne)
      have hden_ne : 2 * ((y / 2 : ℝ) : ℂ) ^ (1 / 2 - z) ≠ 0 := by
        refine mul_ne_zero two_ne_zero ?_
        rw [Complex.cpow_def_of_ne_zero hy2_ne]; exact Complex.exp_ne_zero _
      have hK_diff : DifferentiableAt ℂ (fun w : ℂ ↦ struveK (1 / 2 - w) (y : ℂ)) z :=
        ((analyticOnNhd_struveK_order (Complex.ofReal_ne_zero.mpr hy.ne') (1 / 2 - z)
          (mem_univ _)).differentiableAt).comp z
          (differentiableAt_const (1 / 2 : ℂ) |>.sub differentiableAt_id)
      exact ((((differentiableAt_const _).mul hgam_diff).div (hpow_diff.const_mul 2) hden_ne).mul
        hK_diff).differentiableWithinAt
    have hpre : IsPreconnected {z : ℂ | z.re < 1} := (convex_halfSpace_re_lt 1).isPreconnected
    have hfreq : ∃ᶠ z in 𝓝[≠] ((1 / 4 : ℝ) : ℂ), F z = G z := by
      let seq : ℕ → ℂ := fun n ↦ ((1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
      have htend : Tendsto seq atTop (𝓝[≠] ((1 / 4 : ℝ) : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have h0 : Tendsto (fun n : ℕ ↦ 1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹) atTop (𝓝 (1 / 4)) := by
            have hinv : Tendsto (fun n : ℕ ↦ ((n + 10 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 9)).congr
                fun n ↦ by dsimp; rw [one_div]; congr 1; push_cast; ring
            simpa using tendsto_const_nhds.add hinv
          exact (Complex.continuous_ofReal.tendsto (1 / 4)).comp h0
        · filter_upwards with n h1
          have hr : 1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹ = 1 / 4 :=
            Complex.ofReal_inj.mp (by simpa [seq] using h1)
          have hpos : (0 : ℝ) < ((n + 10 : ℕ) : ℝ)⁻¹ := by positivity
          linarith
      refine htend.frequently (Frequently.of_forall fun n ↦ ?_)
      have h0 : 0 < 1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹ := by positivity
      have h1 : 1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹ < 1 / 2 := by
        have h4 : (4 : ℝ) < ((n + 10 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 < n + 10)
        have hinv : ((n + 10 : ℕ) : ℝ)⁻¹ < 1 / 4 :=
          (inv_lt_iff_one_lt_mul₀ (by positivity)).mpr (by linarith)
        linarith
      have heq := laplaceUnit_eq_struveK_of_Ioo h0 h1 hy
      have hF_eq : F (seq n) = (laplaceUnit (1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹) y : ℂ) := by
        dsimp [F, seq, laplaceUnit]
        rw [← integral_complex_ofReal]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        rw [Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
      rw [hF_eq, heq]
      dsimp [G, seq]
      rw [show (1 : ℂ) - ((1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) =
          ((1 - (1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
        show (1 / 2 : ℂ) - ((1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) =
          ((1 / 2 - (1 / 4 + ((n + 10 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) by push_cast; ring]
    have hmem : ((1 / 4 : ℝ) : ℂ) ∈ {z : ℂ | z.re < 1} := by simp; norm_num
    have heq_μ := hF_ana.eqOn_of_preconnected_of_frequently_eq hG_ana hpre hmem hfreq
      (by simp [hμ₀] : (μ₀ : ℂ) ∈ _)
    have hF_eq : F (μ₀ : ℂ) = (laplaceUnit μ₀ y : ℂ) := by
      dsimp [F, laplaceUnit]; rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
    rw [← hF_eq, heq_μ]
    dsimp [G]
    rw [show (1 : ℂ) - (μ₀ : ℂ) = ((1 - μ₀ : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
      show (1 / 2 : ℂ) - (μ₀ : ℂ) = ((1 / 2 - μ₀ : ℝ) : ℂ) by push_cast; ring]
  -- Step 2: prove for positive real a = x > 0 by substitution t = x * u
  have hreal_a : ∀ x : ℝ, 0 < x → laplaceMathieuIntegral μ (x : ℂ) lam =
      (Real.sqrt Real.pi : ℂ) * (x : ℂ) ^ ((1 - 2 * μ : ℝ) : ℂ) * (Real.Gamma (1 - μ) : ℂ) /
        (2 * ((1 / 2 : ℂ) * (lam : ℂ) * (x : ℂ)) ^ ((1 / 2 - μ : ℝ) : ℂ)) *
        struveK ((1 / 2 - μ : ℝ) : ℂ) ((lam : ℂ) * (x : ℂ)) := by
    intro x hx
    rw [laplaceMathieuIntegral_def]
    have hint_sub := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ Real.exp (-lam * t) * (t ^ 2 + x ^ 2) ^ (-μ)) 0 hx
    rw [mul_zero, smul_eq_mul] at hint_sub
    have hcongr_u : ∫ u in Ioi (0 : ℝ), Real.exp (-lam * (x * u)) * ((x * u) ^ 2 + x ^ 2) ^ (-μ) =
        x ^ (-2 * μ) * laplaceUnit μ (lam * x) := by
      rw [laplaceUnit, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [show (x * u) ^ 2 + x ^ 2 = x ^ 2 * (u ^ 2 + 1) by ring,
        Real.mul_rpow (sq_nonneg x) (by positivity), ← Real.rpow_natCast x 2,
        ← Real.rpow_mul hx.le, show -lam * (x * u) = -(lam * x) * u by ring]
      ring_nf
    have hmul := congrArg (x * ·) hint_sub
    rw [← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul, hcongr_u] at hmul
    have hreal_pow : x * x ^ (-2 * μ) = x ^ (1 - 2 * μ) := by
      nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx]; congr 1; ring
    have hcongr_C : ∫ t in Ioi (0 : ℝ),
          Complex.exp (-(lam : ℂ) * (t : ℂ)) / ((t : ℂ) ^ 2 + (x : ℂ) ^ 2) ^ (μ : ℂ) =
        ((∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (t ^ 2 + x ^ 2) ^ (-μ) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      have hpos : 0 < t ^ 2 + x ^ 2 := by positivity
      rw [show (t : ℂ) ^ 2 + (x : ℂ) ^ 2 = ((t ^ 2 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hpos.le, show -(lam : ℂ) * (t : ℂ) = ((-lam * t : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_exp, div_eq_mul_inv, ← Complex.ofReal_inv, Real.rpow_neg hpos.le,
        ← Complex.ofReal_mul]
    rw [hcongr_C, ← hmul, ← mul_assoc, hreal_pow, Complex.ofReal_mul,
      hunit_all hμ (mul_pos hlam hx), Complex.ofReal_cpow hx.le]
    rw [show (1 / 2 : ℂ) * (lam : ℂ) * (x : ℂ) = ((lam * x / 2 : ℝ) : ℂ) by push_cast; ring,
      show (lam : ℂ) * (x : ℂ) = ((lam * x : ℝ) : ℂ) by push_cast; ring]
    ring
  -- Step 3: extend from x > 0 to all a ∈ Complex.openSector (Real.pi / 2)
  let R_fn : ℂ → ℂ := fun w ↦
    (Real.sqrt Real.pi : ℂ) * w ^ ((1 - 2 * μ : ℝ) : ℂ) * (Real.Gamma (1 - μ) : ℂ) /
      (2 * ((1 / 2 : ℂ) * (lam : ℂ) * w) ^ ((1 / 2 - μ : ℝ) : ℂ)) *
      struveK ((1 / 2 - μ : ℝ) : ℂ) ((lam : ℂ) * w)
  have hR_ana : AnalyticOnNhd ℂ R_fn (Complex.openSector (Real.pi / 2)) := by
    intro w hw
    have hre : 0 < w.re := Complex.mem_openSector_pi_div_two_iff.mp hw
    have hw_sp : w ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane (by linarith [Real.pi_pos]) hw
    have hlamw_sp : (lam : ℂ) * w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [mul_pos hlam hre]))
    have hhalf_sp : (1 / 2 : ℂ) * (lam : ℂ) * w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by
        have : ((1 / 2 : ℂ) * (lam : ℂ) * w).re = 1 / 2 * lam * w.re := by simp [mul_assoc]
        rw [this]; positivity))
    have hden_ne : 2 * ((1 / 2 : ℂ) * (lam : ℂ) * w) ^ ((1 / 2 - μ : ℝ) : ℂ) ≠ 0 := by
      refine mul_ne_zero two_ne_zero ?_
      rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hhalf_sp)]
      exact Complex.exp_ne_zero _
    have hnum : AnalyticAt ℂ (fun z : ℂ ↦
        (Real.sqrt Real.pi : ℂ) * z ^ ((1 - 2 * μ : ℝ) : ℂ) * (Real.Gamma (1 - μ) : ℂ)) w :=
      (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hw_sp)).mul analyticAt_const
    have hden : AnalyticAt ℂ (fun z : ℂ ↦
        2 * ((1 / 2 : ℂ) * (lam : ℂ) * z) ^ ((1 / 2 - μ : ℝ) : ℂ)) w :=
      analyticAt_const.mul
        ((analyticAt_const.mul analyticAt_id).cpow analyticAt_const hhalf_sp)
    have hK : AnalyticAt ℂ (fun z : ℂ ↦ struveK ((1 / 2 - μ : ℝ) : ℂ) ((lam : ℂ) * z)) w :=
      (analyticOnNhd_struveK ((1 / 2 - μ : ℝ) : ℂ) ((lam : ℂ) * w) hlamw_sp).comp
        (analyticAt_const.mul analyticAt_id)
    exact (hnum.div hden hden_ne).mul hK
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), laplaceMathieuIntegral μ w lam = R_fn w := by
    let seq : ℕ → ℂ := fun n ↦ ((1 + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
    have htend : Tendsto seq atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ 1 + ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
          have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ by
              rw [one_div, Nat.cast_add, Nat.cast_one]
          simpa using tendsto_const_nhds.add hinv
        exact (Complex.continuous_ofReal.tendsto 1).comp h0
      · filter_upwards with n h1
        have hr : 1 + ((n + 1 : ℕ) : ℝ)⁻¹ = 1 := Complex.ofReal_inj.mp (by simpa [seq] using h1)
        have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
        linarith
    exact htend.frequently (Frequently.of_forall fun n ↦ hreal_a _ (by positivity))
  have hpre : IsPreconnected (Complex.openSector (Real.pi / 2)) := by
    have heq : Complex.openSector (Real.pi / 2) = {w : ℂ | 0 < w.re} := by
      ext w; rw [Complex.mem_openSector_pi_div_two_iff, Set.mem_ofPred_eq]
    rw [heq]; exact (convex_halfSpace_re_gt 0).isPreconnected
  exact (analyticOnNhd_laplaceMathieuIntegral μ hlam).eqOn_of_preconnected_of_frequently_eq
    hR_ana hpre (Complex.mem_openSector_pi_div_two_iff.mpr one_pos) hfreq ha


end Papers.arxiv_2111_09623

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Shiva Sheybani, Hamid
   Reza Moradi, "Matrix Fej\'{e}r and Levin-Ste\v{c}kin Inequalities", arXiv:2102.07335v2,
   https://arxiv.org/abs/2102.07335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Basic
public import PaperLib.Analysis.InnerProductSpace.OperatorConvex.Kantorovich
public import Papers.arxiv_2102_07335.Defs

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Scalar and Matrix Levin–Stečkin Inequalities

This module formalizes the classical scalar Levin–Stečkin inequality from Section 1 (Eq. (1.1))
and all results of Section 4 of Sababheh–Sheybani–Moradi (`arXiv:2102.07335v2`):

1. **Classical scalar Levin–Stečkin inequality** (Eq. (1.1), Section 1 lines 55–59 and Section 4
   line 228): antitonicity of the symmetrized convex profile
   $g(t) = \frac{f(t) + f(1 - t)}{2}$ on $[0, \frac{1}{2}]$ and the inequality
   $\int_0^1 p(t) f(t) \, dt \le \left(\int_0^1 p(t) \, dt\right)\left(\int_0^1 f(t) \, dt\right)$
   for convex continuous $f : [0, 1] \to \mathbb{R}$ and symmetric continuous
   $p : [0, 1] \to \mathbb{R}$ non-decreasing on $[0, \frac{1}{2}]$.
2. **Supporting-line inequalities and Theorem 4.1** (Section 4 lines
   185–216): subgradient supporting-line bound $f(s) + f'(s)(t - s) \le f(t)$ (Eq. (4.1)),
   its integral form $f(s) + f'(s)(\frac{1}{2} - s) \le \int_0^1 f(t) \, dt$, and the two general
   Levin–Stečkin-type bounds for nonnegative continuous weights $p : [0, 1] \to [0, \infty)$
   without symmetry or monotonicity assumptions.
3. **Corollary 4.1** (Section 4 lines 220–229): the first-moment derivative inequality
   $\left(\int_0^1 f'(t) \, dt\right)\left(\int_0^1 t p(t) \, dt\right) \le
   \left(\int_0^1 t f'(t) \, dt\right)\left(\int_0^1 p(t) \, dt\right)$
   when $p$ is also symmetric about $\frac{1}{2}$ and non-decreasing on $[0, \frac{1}{2}]$.
4. **Theorem 4.2** (Section 4 lines 234–247): convexity of the Rayleigh-quotient curve
   $F(t) = \mathrm{re}\langle f((1 - t)A + tB)x, x\rangle$ for operator convex $f$
   (Dragomir 2011, Theorem 1) and the Loewner-order operator Levin–Stečkin inequality
   $\int_0^1 p(t) f((1 - t)A + tB) \, dt \le
   \left(\int_0^1 p(t) \, dt\right) \int_0^1 f((1 - t)A + tB) \, dt$.
5. **Theorem 4.3** (Section 4 lines 250–282): the Mond–Pečarić reverse operator Levin–Stečkin
   inequality on $[m, M]$ in the Loewner partial order.

## Main declarations

* `Papers.arxiv_2102_07335.convexOn_symmetrized_antitoneOn_half`
* `Papers.arxiv_2102_07335.scalar_levinSteckin_le`
* `Papers.arxiv_2102_07335.convexOn_add_deriv_mul_sub_le`,
  `Papers.arxiv_2102_07335.convexOn_add_deriv_mul_half_sub_le_integral`
* `Papers.arxiv_2102_07335.levinSteckin_general_lower_le`,
  `Papers.arxiv_2102_07335.levinSteckin_general_upper_le`,
  `Papers.arxiv_2102_07335.levinSteckin_general_bounds`,
  `Papers.arxiv_2102_07335.levinSteckin_general_deriv_bounds`
* `Papers.arxiv_2102_07335.levinSteckin_deriv_moment_le`,
  `Papers.arxiv_2102_07335.levinSteckin_deriv_moment_le_of_differentiableOn`
* `Papers.arxiv_2102_07335.convexOn_re_inner_cfc_segment`,
  `Papers.arxiv_2102_07335.operator_levinSteckin_le`
* `Papers.arxiv_2102_07335.cfc_le_secantSlope_smul_add_secantIntercept`,
  `Papers.arxiv_2102_07335.matrixIntervalIntegral_cfc_segment_le_secant`,
  `Papers.arxiv_2102_07335.reverse_operator_levinSteckin_le`,
  `Papers.arxiv_2102_07335.reverse_operator_levinSteckin_sSup_le`

## Source correspondence

Read against `main.tex` (`arXiv:2102.07335v2`):

* Section 1, lines 55–59 (Eq. (1.1)) and Section 4, line 228:
  `convexOn_symmetrized_antitoneOn_half`, `scalar_levinSteckin_le`.
* Section 4, Theorem 4.1, lines 185–216 and Eq. (4.1) (line 197):
  `convexOn_add_deriv_mul_sub_le`, `convexOn_add_deriv_mul_half_sub_le_integral`,
  `levinSteckin_general_lower_le`, `levinSteckin_general_upper_le`,
  `levinSteckin_general_bounds`, `levinSteckin_general_deriv_bounds`.
* Section 4, Corollary 4.1, lines 220–229: `levinSteckin_deriv_moment_le`,
  `levinSteckin_deriv_moment_le_of_differentiableOn`.
* Section 4, Theorem 4.2, lines 234–247: `convexOn_re_inner_cfc_segment`,
  `operator_levinSteckin_le`.
* Section 4, Theorem 4.3, lines 250–282: `cfc_le_secantSlope_smul_add_secantIntercept`,
  `matrixIntervalIntegral_cfc_segment_le_secant`, `reverse_operator_levinSteckin_le`,
  `reverse_operator_levinSteckin_sSup_le`.

## Formalization Notes

None in this module (line 253 of `main.tex` has a minor typographic slip writing $a_f$ twice where
the intercept formula $\frac{M f(m) - m f(M)}{M - m}$ defines $b_f$, which is used as $b_f$
throughout lines 257–271).
-/

public section

namespace Papers.arxiv_2102_07335

open MeasureTheory Set Matrix PaperLib
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### Classical Scalar Levin–Stečkin Inequality -/

/-- If $f : \mathbb{R} \to \mathbb{R}$ is convex on $[0, 1]$, then its symmetrization
$g(t) = \frac{f(t) + f(1 - t)}{2}$ is non-increasing (`AntitoneOn`) on $[0, \frac{1}{2}]$. -/
theorem convexOn_symmetrized_antitoneOn_half {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) :
    AntitoneOn (fun t ↦ (f t + f (1 - t)) / 2) (Icc (0 : ℝ) (1 / 2)) := by
  intro s hs t ht hst
  dsimp only
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hden : 0 < 1 - 2 * s := by linarith [ht.2]
    set θ : ℝ := (t - s) / (1 - 2 * s)
    have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hst) hden.le
    have hθ₁ : 0 ≤ 1 - θ := by
      have hle : t - s ≤ 1 - 2 * s := by linarith [ht.2]
      exact sub_nonneg.mpr ((div_le_one hden).mpr hle)
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
    have h1s_mem : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hθ_mul : θ * (1 - 2 * s) = t - s := div_mul_cancel₀ (t - s) hden.ne'
    have ht_eq : (1 - θ) • s + θ • (1 - s) = t := by
      simp only [smul_eq_mul]
      linarith
    have h1t_eq : θ • s + (1 - θ) • (1 - s) = 1 - t := by
      simp only [smul_eq_mul]
      linarith
    have h1 := @hf.2 _ hs_mem _ h1s_mem (1 - θ) θ hθ₁ hθ₀ (sub_add_cancel 1 θ)
    have h2 := @hf.2 _ hs_mem _ h1s_mem θ (1 - θ) hθ₀ hθ₁ (add_sub_cancel θ 1)
    rw [ht_eq, smul_eq_mul, smul_eq_mul] at h1
    rw [h1t_eq, smul_eq_mul, smul_eq_mul] at h2
    linarith

/-- Classical scalar Levin–Stečkin inequality (Eq. (1.1), Section 1 lines 55–59 and Section 4
line 228): if $f : \mathbb{R} \to \mathbb{R}$ is convex and continuous on $[0, 1]$, and
$p : \mathbb{R} \to \mathbb{R}$ is symmetric about $t = \frac{1}{2}$ on $[0, 1]$, non-decreasing
on $[0, \frac{1}{2}]$, and continuous on $[0, 1]$, then
$\int_0^1 p(t) f(t) \, dt \le \left(\int_0^1 p(t) \, dt\right) \left(\int_0^1 f(t) \, dt\right)$. -/
theorem scalar_levinSteckin_le {f p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f) (hfc : ContinuousOn f (Icc (0 : ℝ) 1))
    (hp_symm : IsSymmetricOnUnit p) (hp_mono : MonotoneOn p (Icc (0 : ℝ) (1 / 2)))
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1)) :
    (∫ t in (0 : ℝ)..1, p t * f t) ≤
      (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) := by
  let g : ℝ → ℝ := fun t ↦ (f t + f (1 - t)) / 2
  have hhalf_sub : Icc (0 : ℝ) (1 / 2) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc_right (by norm_num)
  have hhalf_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmaps : MapsTo (fun t : ℝ ↦ 1 - t) (Icc 0 1) (Icc 0 1) :=
    fun t ht ↦ ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hf1c : ContinuousOn (fun t : ℝ ↦ f (1 - t)) (Icc 0 1) :=
    hfc.comp (by fun_prop) hmaps
  have hgc : ContinuousOn g (Icc 0 1) := (hfc.add hf1c).div_const 2
  have hg_symm : IsSymmetricOnUnit g := by
    rw [isSymmetricOnUnit_iff]
    intro t _
    dsimp only [g]
    ring_nf
  have hpg_symm : IsSymmetricOnUnit (fun t ↦ p t * g t) := by
    rw [isSymmetricOnUnit_iff]
    intro t ht
    rw [isSymmetricOnUnit_iff.mp hp_symm t ht, isSymmetricOnUnit_iff.mp hg_symm t ht]
  have hg_anti : AntitoneOn g (Icc (0 : ℝ) (1 / 2)) :=
    convexOn_symmetrized_antitoneOn_half hf
  have hpf_eq : (∫ t in (0 : ℝ)..1, p t * f t) = ∫ t in (0 : ℝ)..1, p t * g t := by
    have hrew : (fun t : ℝ ↦ p t * g t) =
        fun t : ℝ ↦ (p t * f t + p t * f (1 - t)) / 2 := by
      ext t
      dsimp only [g]
      ring
    have hint1 : IntervalIntegrable (fun t ↦ p t * f t) volume 0 1 :=
      (hpc.mul hfc).intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun t ↦ p t * f (1 - t)) volume 0 1 :=
      (hpc.mul hf1c).intervalIntegrable_of_Icc zero_le_one
    rw [hrew, intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2,
      hp_symm.integral_mul_comp_one_sub f]
    ring
  have hf_eq : (∫ t in (0 : ℝ)..1, f t) = ∫ t in (0 : ℝ)..1, g t := by
    have h := (isSymmetricOnUnit_const 1).integral_mul_comp_one_sub f
    simp only [one_mul] at h
    have hint1 : IntervalIntegrable f volume 0 1 :=
      hfc.intervalIntegrable_of_Icc zero_le_one
    have hint2 : IntervalIntegrable (fun t ↦ f (1 - t)) volume 0 1 :=
      hf1c.intervalIntegrable_of_Icc zero_le_one
    dsimp only [g]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2, h]
    ring
  have hpg_unit : (∫ t in (0 : ℝ)..1, p t * g t) = 2 * ∫ t in (0 : ℝ)..(1 / 2), p t * g t :=
    hpg_symm.integral_unit_eq_two_mul_half
      ((hpc.mul hgc).intervalIntegrable_of_Icc zero_le_one)
  have hp_unit : (∫ t in (0 : ℝ)..1, p t) = 2 * ∫ t in (0 : ℝ)..(1 / 2), p t :=
    hp_symm.integral_unit_eq_two_mul_half (hpc.intervalIntegrable_of_Icc zero_le_one)
  have hg_unit : (∫ t in (0 : ℝ)..1, g t) = 2 * ∫ t in (0 : ℝ)..(1 / 2), g t :=
    hg_symm.integral_unit_eq_two_mul_half (hgc.intervalIntegrable_of_Icc zero_le_one)
  have hint_p : IntervalIntegrable p volume 0 (1 / 2) :=
    (hpc.mono hhalf_sub).intervalIntegrable_of_Icc hhalf_le
  have hint_g : IntervalIntegrable g volume 0 (1 / 2) :=
    (hgc.mono hhalf_sub).intervalIntegrable_of_Icc hhalf_le
  have hint_pg : IntervalIntegrable (fun t ↦ p t * g t) volume 0 (1 / 2) :=
    ((hpc.mul hgc).mono hhalf_sub).intervalIntegrable_of_Icc hhalf_le
  have hpoint : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      p t * g t + p s * g s ≤ p s * g t + g s * p t := by
    intro s hs t ht
    have hprod : (p t - p s) * (g t - g s) ≤ 0 := by
      rcases le_total s t with hst | hts
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hp_mono hs ht hst)) (sub_nonpos.mpr (hg_anti hs ht hst))
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hp_mono ht hs hts)) (sub_nonneg.mpr (hg_anti ht hs hts))
    linarith
  have hinner : ∀ s ∈ Icc (0 : ℝ) (1 / 2),
      (∫ t in (0 : ℝ)..(1 / 2), p t * g t) + (1 / 2 : ℝ) * (p s * g s) ≤
        p s * (∫ t in (0 : ℝ)..(1 / 2), g t) + g s * (∫ t in (0 : ℝ)..(1 / 2), p t) := by
    intro s hs
    have hm := intervalIntegral.integral_mono_on hhalf_le
      (hint_pg.add intervalIntegrable_const)
      ((hint_g.const_mul (p s)).add (hint_p.const_mul (g s)))
      (fun t ht ↦ hpoint s hs t ht)
    rw [intervalIntegral.integral_add hint_pg intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_add (hint_g.const_mul (p s)) (hint_p.const_mul (g s)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    exact hm
  have houter := intervalIntegral.integral_mono_on hhalf_le
    (intervalIntegrable_const.add (hint_pg.const_mul (1 / 2 : ℝ)))
    ((hint_p.mul_const (∫ t in (0 : ℝ)..(1 / 2), g t)).add
      (hint_g.mul_const (∫ t in (0 : ℝ)..(1 / 2), p t)))
    hinner
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint_pg.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add
      (hint_p.mul_const (∫ t in (0 : ℝ)..(1 / 2), g t))
      (hint_g.mul_const (∫ t in (0 : ℝ)..(1 / 2), p t)),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at houter
  rw [hpf_eq, hf_eq, hpg_unit, hp_unit, hg_unit]
  linarith

/-! ### Supporting-Line Inequality and Theorem 4.1 -/

/-- Supporting-line (subgradient) inequality for a convex differentiable function (Eq. (4.1),
Section 4 line 197): if $f$ is convex on a convex set $S \subseteq \mathbb{R}$ and has derivative
$f'(s)$ within $S$ at $s \in S$, then $f(s) + f'(s)(t - s) \le f(t)$ for all $t \in S$. -/
theorem convexOn_add_deriv_mul_sub_le {S : Set ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ S f)
    {s t f's : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hfd : HasDerivWithinAt f f's S s) :
    f s + f's * (t - s) ≤ f t := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hslope := hf.le_slope_of_hasDerivWithinAt hs ht hst hfd
    rw [slope_def_field] at hslope
    have hmul := (le_div_iff₀ (sub_pos.mpr hst)).mp hslope
    linarith
  · simp
  · have hslope := hf.slope_le_of_hasDerivWithinAt ht hs hts hfd
    rw [slope_def_field] at hslope
    have hmul := (div_le_iff₀ (sub_pos.mpr hts)).mp hslope
    linarith

private lemma continuousOn_and_monotoneOn_of_convexOn_hasDerivWithinAt
    {f f' : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s) :
    ContinuousOn f (Icc (0 : ℝ) 1) ∧ MonotoneOn f' (Icc (0 : ℝ) 1) := by
  refine ⟨fun s hs ↦ (hfd s hs).continuousWithinAt, fun s hs t ht hst ↦ ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact (hf.le_slope_of_hasDerivWithinAt hs ht hlt (hfd s hs)).trans
      (hf.slope_le_of_hasDerivWithinAt hs ht hlt (hfd t ht))

private lemma intervalIntegrable_of_convexOn_hasDerivWithinAt
    {f f' : ℝ → ℝ} (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s) :
    IntervalIntegrable f volume 0 1 ∧ IntervalIntegrable f' volume 0 1 := by
  obtain ⟨hfc, hf'm⟩ := continuousOn_and_monotoneOn_of_convexOn_hasDerivWithinAt hf hfd
  refine ⟨hfc.intervalIntegrable_of_Icc zero_le_one, ?_⟩
  have hm : MonotoneOn f' (uIcc (0 : ℝ) 1) := by
    rwa [uIcc_of_le zero_le_one]
  exact hm.intervalIntegrable

/-- Integrated supporting-line inequality on $[0, 1]$ (Section 4, lines 208–210): if $f$ is convex
and differentiable on $[0, 1]$, then for every $s \in [0, 1]$,
$f(s) + f'(s)\left(\frac{1}{2} - s\right) \le \int_0^1 f(t) \, dt$. -/
theorem convexOn_add_deriv_mul_half_sub_le_integral {f f' : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    f s + f' s * (1 / 2 - s) ≤ ∫ t in (0 : ℝ)..1, f t := by
  obtain ⟨hfi, _⟩ := intervalIntegrable_of_convexOn_hasDerivWithinAt hf hfd
  have haff : IntervalIntegrable (fun t : ℝ ↦ (f s - f' s * s) + f' s * t) volume 0 1 :=
    intervalIntegrable_const.add (intervalIntegral.intervalIntegrable_id.const_mul (f' s))
  have hm := intervalIntegral.integral_mono_on zero_le_one haff hfi fun t ht ↦ by
    have h8 := convexOn_add_deriv_mul_sub_le hf hs ht (hfd s hs)
    linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul (f' s)),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    intervalIntegral.integral_const_mul, integral_id] at hm
  linarith

/-- **Theorem 4.1, first inequality** (Section 4, lines 188, 195–205):
for convex differentiable $f : [0, 1] \to \mathbb{R}$ and nonnegative continuous
$p : [0, 1] \to [0, \infty)$,
$\left(\int_0^1 f(t) \, dt\right)\left(\int_0^1 p(t) \, dt\right) +
\left(\left(\int_0^1 f'(t) \, dt\right)\left(\int_0^1 t p(t) \, dt\right) -
\left(\int_0^1 t f'(t) \, dt\right)\left(\int_0^1 p(t) \, dt\right)\right) \le
\int_0^1 f(t) p(t) \, dt$. -/
theorem levinSteckin_general_lower_le {f f' p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) :
    (∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, p t) +
        ((∫ t in (0 : ℝ)..1, f' t) * (∫ t in (0 : ℝ)..1, t * p t) -
          (∫ t in (0 : ℝ)..1, t * f' t) * (∫ t in (0 : ℝ)..1, p t)) ≤
      ∫ t in (0 : ℝ)..1, f t * p t := by
  obtain ⟨hfc, _⟩ := continuousOn_and_monotoneOn_of_convexOn_hasDerivWithinAt hf hfd
  obtain ⟨hfi, hf'i⟩ := intervalIntegrable_of_convexOn_hasDerivWithinAt hf hfd
  have hpi : IntervalIntegrable p volume 0 1 := hpc.intervalIntegrable_of_Icc zero_le_one
  have htpi : IntervalIntegrable (fun t : ℝ ↦ t * p t) volume 0 1 :=
    (continuousOn_id.mul hpc).intervalIntegrable_of_Icc zero_le_one
  have hfpi : IntervalIntegrable (fun t : ℝ ↦ f t * p t) volume 0 1 :=
    (hfc.mul hpc).intervalIntegrable_of_Icc zero_le_one
  have htf'i : IntervalIntegrable (fun s : ℝ ↦ s * f' s) volume 0 1 :=
    hf'i.continuousOn_mul continuousOn_id
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1,
      f s * (∫ t in (0 : ℝ)..1, p t) +
          (f' s * (∫ t in (0 : ℝ)..1, t * p t) - (s * f' s) * (∫ t in (0 : ℝ)..1, p t)) ≤
        ∫ t in (0 : ℝ)..1, f t * p t := by
    intro s hs
    have h1 : IntervalIntegrable (fun t : ℝ ↦ f s * p t) volume 0 1 := hpi.const_mul (f s)
    have h2 : IntervalIntegrable (fun t : ℝ ↦ f' s * (t * p t)) volume 0 1 :=
      htpi.const_mul (f' s)
    have h3 : IntervalIntegrable (fun t : ℝ ↦ (s * f' s) * p t) volume 0 1 :=
      hpi.const_mul (s * f' s)
    have hm := intervalIntegral.integral_mono_on zero_le_one
      (h1.add (h2.sub h3)) hfpi fun t ht ↦ by
        have h8 := convexOn_add_deriv_mul_sub_le hf hs ht (hfd s hs)
        have hmul := mul_le_mul_of_nonneg_right h8 (hp_nonneg t ht)
        linarith
    rw [intervalIntegral.integral_add h1 (h2.sub h3),
      intervalIntegral.integral_sub h2 h3,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hm
    exact hm
  have hS1 : IntervalIntegrable (fun s : ℝ ↦ f s * ∫ t in (0 : ℝ)..1, p t) volume 0 1 :=
    hfi.mul_const _
  have hS2 : IntervalIntegrable (fun s : ℝ ↦ f' s * ∫ t in (0 : ℝ)..1, t * p t) volume 0 1 :=
    hf'i.mul_const _
  have hS3 : IntervalIntegrable (fun s : ℝ ↦ (s * f' s) * ∫ t in (0 : ℝ)..1, p t) volume 0 1 :=
    htf'i.mul_const _
  have houter := intervalIntegral.integral_mono_on zero_le_one
    (hS1.add (hS2.sub hS3)) intervalIntegrable_const hinner
  rw [intervalIntegral.integral_add hS1 (hS2.sub hS3),
    intervalIntegral.integral_sub hS2 hS3,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at houter
  exact houter

/-- **Theorem 4.1, second inequality** (Section 4, lines 191, 207–215):
for convex differentiable $f : [0, 1] \to \mathbb{R}$ and nonnegative continuous
$p : [0, 1] \to [0, \infty)$,
$\int_0^1 p(t) f(t) \, dt + \frac{1}{2} \int_0^1 p(t) f'(t) \, dt -
\int_0^1 p(t) t f'(t) \, dt \le
\left(\int_0^1 p(t) \, dt\right)\left(\int_0^1 f(t) \, dt\right)$. -/
theorem levinSteckin_general_upper_le {f f' p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) :
    (∫ t in (0 : ℝ)..1, p t * f t) +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, p t * f' t) -
        (∫ t in (0 : ℝ)..1, p t * t * f' t) ≤
      (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t) := by
  obtain ⟨hfc, _⟩ := continuousOn_and_monotoneOn_of_convexOn_hasDerivWithinAt hf hfd
  obtain ⟨_, hf'i⟩ := intervalIntegrable_of_convexOn_hasDerivWithinAt hf hfd
  have hpc_u : ContinuousOn p (uIcc (0 : ℝ) 1) := by
    rwa [uIcc_of_le zero_le_one]
  have hpi : IntervalIntegrable p volume 0 1 := hpc.intervalIntegrable_of_Icc zero_le_one
  have hpfi : IntervalIntegrable (fun t : ℝ ↦ p t * f t) volume 0 1 :=
    (hpc.mul hfc).intervalIntegrable_of_Icc zero_le_one
  have hpf'i : IntervalIntegrable (fun t : ℝ ↦ p t * f' t) volume 0 1 :=
    hf'i.continuousOn_mul hpc_u
  have hptf'i : IntervalIntegrable (fun t : ℝ ↦ p t * t * f' t) volume 0 1 :=
    hf'i.continuousOn_mul (hpc_u.mul continuousOn_id)
  have hm := intervalIntegral.integral_mono_on zero_le_one
    ((hpfi.add (hpf'i.const_mul (1 / 2 : ℝ))).sub hptf'i)
    (hpi.mul_const (∫ u in (0 : ℝ)..1, f u)) fun t ht ↦ by
      have hhalf := convexOn_add_deriv_mul_half_sub_le_integral hf hfd ht
      have hmul := mul_le_mul_of_nonneg_left hhalf (hp_nonneg t ht)
      linarith
  rw [intervalIntegral.integral_sub (hpfi.add (hpf'i.const_mul (1 / 2 : ℝ))) hptf'i,
    intervalIntegral.integral_add hpfi (hpf'i.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const] at hm
  exact hm

/-- **Theorem 4.1** (Section 4, lines 185–216): combined lower and upper
general Levin–Stečkin inequalities for convex differentiable $f : [0, 1] \to \mathbb{R}$ and
nonnegative continuous $p : [0, 1] \to [0, \infty)$. -/
theorem levinSteckin_general_bounds {f f' p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) :
    ((∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, p t) +
        ((∫ t in (0 : ℝ)..1, f' t) * (∫ t in (0 : ℝ)..1, t * p t) -
          (∫ t in (0 : ℝ)..1, t * f' t) * (∫ t in (0 : ℝ)..1, p t)) ≤
      ∫ t in (0 : ℝ)..1, f t * p t) ∧
      ((∫ t in (0 : ℝ)..1, p t * f t) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, p t * f' t) -
          (∫ t in (0 : ℝ)..1, p t * t * f' t) ≤
        (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t)) :=
  ⟨levinSteckin_general_lower_le hf hfd hpc hp_nonneg,
    levinSteckin_general_upper_le hf hfd hpc hp_nonneg⟩

/-- Specialization of **Theorem 4.1** to `deriv f` when $f$ is
differentiable at every point of $[0, 1]$. -/
theorem levinSteckin_general_deriv_bounds {f p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hfd : ∀ s ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f s)
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t) :
    ((∫ t in (0 : ℝ)..1, f t) * (∫ t in (0 : ℝ)..1, p t) +
        ((∫ t in (0 : ℝ)..1, deriv f t) * (∫ t in (0 : ℝ)..1, t * p t) -
          (∫ t in (0 : ℝ)..1, t * deriv f t) * (∫ t in (0 : ℝ)..1, p t)) ≤
      ∫ t in (0 : ℝ)..1, f t * p t) ∧
      ((∫ t in (0 : ℝ)..1, p t * f t) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, p t * deriv f t) -
          (∫ t in (0 : ℝ)..1, p t * t * deriv f t) ≤
        (∫ t in (0 : ℝ)..1, p t) * (∫ t in (0 : ℝ)..1, f t)) :=
  levinSteckin_general_bounds hf (fun s hs ↦ (hfd s hs).hasDerivAt.hasDerivWithinAt) hpc hp_nonneg

/-! ### Corollary 4.1: First-Moment Derivative Inequality -/

/-- **Corollary 4.1** (Section 4, lines 220–229): if $f : [0, 1] \to \mathbb{R}$ is convex and
differentiable on $[0, 1]$, and $p : [0, 1] \to [0, \infty)$ is continuous, symmetric about
$\frac{1}{2}$, and non-decreasing on $[0, \frac{1}{2}]$, then
$\left(\int_0^1 f'(t) \, dt\right)\left(\int_0^1 t p(t) \, dt\right) \le
\left(\int_0^1 t f'(t) \, dt\right)\left(\int_0^1 p(t) \, dt\right)$. -/
theorem levinSteckin_deriv_moment_le {f f' p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hp_symm : IsSymmetricOnUnit p)
    (hp_mono : MonotoneOn p (Icc (0 : ℝ) (1 / 2))) :
    (∫ t in (0 : ℝ)..1, f' t) * (∫ t in (0 : ℝ)..1, t * p t) ≤
      (∫ t in (0 : ℝ)..1, t * f' t) * (∫ t in (0 : ℝ)..1, p t) := by
  obtain ⟨hfc, _⟩ := continuousOn_and_monotoneOn_of_convexOn_hasDerivWithinAt hf hfd
  have hlow := levinSteckin_general_lower_le hf hfd hpc hp_nonneg
  have hls := scalar_levinSteckin_le hf hfc hp_symm hp_mono hpc
  have hcomm : (∫ t in (0 : ℝ)..1, f t * p t) = ∫ t in (0 : ℝ)..1, p t * f t := by
    refine intervalIntegral.integral_congr fun t _ ↦ mul_comm (f t) (p t)
  linarith

/-- Specialization of **Corollary 4.1** to `derivWithin f (Icc 0 1)` under
`DifferentiableOn ℝ f (Icc 0 1)`. -/
theorem levinSteckin_deriv_moment_le_of_differentiableOn {f p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc (0 : ℝ) 1) f)
    (hfd : DifferentiableOn ℝ f (Icc (0 : ℝ) 1))
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1))
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hp_symm : IsSymmetricOnUnit p)
    (hp_mono : MonotoneOn p (Icc (0 : ℝ) (1 / 2))) :
    (∫ t in (0 : ℝ)..1, derivWithin f (Icc (0 : ℝ) 1) t) * (∫ t in (0 : ℝ)..1, t * p t) ≤
      (∫ t in (0 : ℝ)..1, t * derivWithin f (Icc (0 : ℝ) 1) t) * (∫ t in (0 : ℝ)..1, p t) :=
  levinSteckin_deriv_moment_le hf (fun s hs ↦ (hfd s hs).hasDerivWithinAt)
    hpc hp_nonneg hp_symm hp_mono

/-! ### Theorem 4.2: Operator Levin–Stečkin Inequality -/

private lemma re_inner_toEuclideanLin_real_smul {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (c : ℝ) (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    RCLike.re ⟪toEuclideanLin (c • M) x, x⟫_𝕜 = c * RCLike.re ⟪toEuclideanLin M x, x⟫_𝕜 := by
  have hsmul : toEuclideanLin (c • M) x = (c : 𝕜) • toEuclideanLin M x := by
    ext i
    simp [toLpLin_apply, smul_mulVec, RCLike.real_smul_eq_coe_mul]
  rw [hsmul, inner_smul_left, RCLike.conj_ofReal,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]

private lemma continuous_matrix_apply {m n α : Type*} [TopologicalSpace α] (i : m) (j : n) :
    Continuous (fun M : Matrix m n α ↦ M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private lemma continuous_re_inner_toEuclideanLin {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] (x : EuclideanSpace 𝕜 n) :
    Continuous (fun M : Matrix n n 𝕜 ↦ RCLike.re ⟪toEuclideanLin M x, x⟫_𝕜) := by
  simp_rw [re_inner_toEuclideanLin_eq_re_dotProduct]
  change Continuous (fun M : Matrix n n 𝕜 ↦
    RCLike.re (∑ i : n, star (x.ofLp i) * ∑ j : n, M i j * x.ofLp j))
  have hM : ∀ i j : n, Continuous (fun M : Matrix n n 𝕜 ↦ M i j) := continuous_matrix_apply
  fun_prop

/-- Quadratic-form characterization of the Loewner partial order on Hermitian matrices:
$A \le B$ if and only if $\mathrm{re}\langle A x, x\rangle \le \mathrm{re}\langle B x, x\rangle$
for every vector $x \in \mathrm{EuclideanSpace}\, \mathbb{K}\, n$. -/
theorem isHermitian_le_iff_re_inner_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : EuclideanSpace 𝕜 n,
      RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 ≤ RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜 := by
  have hBA : (B - A).IsHermitian := hB.sub hA
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun h x ↦ ?_, fun h ↦ ⟨hBA, fun v ↦ ?_⟩⟩
  · have hre := (RCLike.nonneg_iff.mp (h.2 x.ofLp)).1
    rw [re_inner_toEuclideanLin_eq_re_dotProduct, re_inner_toEuclideanLin_eq_re_dotProduct]
    simp only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at hre
    exact hre
  · rw [RCLike.nonneg_iff]
    refine ⟨?_, ?_⟩
    · let x : EuclideanSpace 𝕜 n := WithLp.toLp 2 v
      have hx := h x
      rw [re_inner_toEuclideanLin_eq_re_dotProduct,
        re_inner_toEuclideanLin_eq_re_dotProduct] at hx
      change 0 ≤ RCLike.re (star x.ofLp ⬝ᵥ ((B - A) *ᵥ x.ofLp))
      simp only [sub_mulVec, dotProduct_sub, map_sub, sub_nonneg]
      exact hx
    · have hself : star (star v ⬝ᵥ ((B - A) *ᵥ v)) = star v ⬝ᵥ ((B - A) *ᵥ v) := by
        rw [← Matrix.star_dotProduct, Matrix.star_mulVec, hBA.eq, Matrix.dotProduct_mulVec]
      exact RCLike.conj_eq_iff_im.mp hself

/-- Unit-vector quadratic-form characterization of the Loewner partial order on Hermitian matrices:
$A \le B$ if and only if $\mathrm{re}\langle A x, x\rangle \le \mathrm{re}\langle B x, x\rangle$
for every unit vector $x \in \mathrm{EuclideanSpace}\, \mathbb{K}\, n$ ($\|x\| = 1$). -/
theorem isHermitian_le_iff_re_inner_le_of_norm_eq_one {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : EuclideanSpace 𝕜 n, ‖x‖ = 1 →
      RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜 ≤ RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜 := by
  rw [isHermitian_le_iff_re_inner_le hA hB]
  refine ⟨fun h x _ ↦ h x, fun h y ↦ ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  · have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let u : EuclideanSpace 𝕜 n := (‖y‖⁻¹ : ℝ) • y
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, _root_.Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ hny.ne']
    have hyu : y = (‖y‖ : ℝ) • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hny.ne']
    have hscale (M : Matrix n n 𝕜) :
        RCLike.re ⟪toEuclideanLin M y, y⟫_𝕜 = ‖y‖ ^ 2 * RCLike.re ⟪toEuclideanLin M u, u⟫_𝕜 := by
      conv_lhs => rw [hyu]
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜) ‖y‖ u, map_smul, inner_smul_left,
        inner_smul_right, RCLike.conj_ofReal, ← mul_assoc, ← RCLike.ofReal_mul, RCLike.mul_re,
        RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero, sq]
    have key := mul_le_mul_of_nonneg_left (h u hu) (sq_nonneg ‖y‖)
    linarith [hscale A, hscale B]

private def rclikeToComplex (𝕜 : Type*) [RCLike 𝕜] : 𝕜 →⋆ₐ[ℝ] ℂ where
  toFun x := (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  map_one' := by simp
  map_mul' x y := by
    simp only [RCLike.mul_re, Complex.ofReal_sub, Complex.ofReal_mul, RCLike.mul_im,
      Complex.ofReal_add]
    ring_nf
    rw [Complex.I_sq]
    ring
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add, Complex.ofReal_add]
    ring
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, RCLike.smul_re, RCLike.smul_im]
  map_star' x := by
    simp only [RCLike.star_def, RCLike.conj_re, RCLike.conj_im, Complex.ofReal_neg, map_add,
      map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring

private lemma rclikeToComplex_re {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜) :
    (rclikeToComplex 𝕜 x).re = RCLike.re x := by
  change ((RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I).re = RCLike.re x
  simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

private lemma continuous_rclikeToComplex (𝕜 : Type*) [RCLike 𝕜] :
    Continuous (rclikeToComplex 𝕜) := by
  change Continuous fun x : 𝕜 ↦ (RCLike.re x : ℂ) + (RCLike.im x : ℂ) * Complex.I
  fun_prop

universe u

private def matrixToComplex {n : Type u} [Fintype n] [DecidableEq n] (𝕜 : Type*) [RCLike 𝕜] :
    Matrix n n 𝕜 →⋆ₐ[ℝ] Matrix n n ℂ where
  toFun M := M.map (rclikeToComplex 𝕜)
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' M N := by
    ext i j
    simp [Matrix.mul_apply]
  map_zero' := by
    ext i j
    simp
  map_add' M N := by
    ext i j
    simp
  commutes' r := by
    ext i j
    by_cases h : i = j
    · subst h
      simpa [Algebra.algebraMap_eq_smul_one] using (rclikeToComplex 𝕜).commutes r
    · simp [Algebra.algebraMap_eq_smul_one, h]
  map_star' M := by
    ext i j
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, ← map_star]

private lemma continuous_matrixToComplex {n : Type u} [Fintype n] [DecidableEq n]
    (𝕜 : Type*) [RCLike 𝕜] : Continuous (matrixToComplex (n := n) 𝕜) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuous_rclikeToComplex 𝕜).comp (continuous_matrix_apply i j)

private noncomputable def matrixToComplexCLM {n : Type u} [Fintype n] [DecidableEq n]
    (𝕜 : Type*) [RCLike 𝕜] :
    Matrix n n 𝕜 →⋆ₐ[ℝ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
  ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).toStarAlgHom.restrictScalars ℝ).comp
    (matrixToComplex (n := n) 𝕜)

private lemma continuous_matrixToComplexCLM {n : Type u} [Fintype n] [DecidableEq n]
    (𝕜 : Type*) [RCLike 𝕜] : Continuous (matrixToComplexCLM (n := n) 𝕜) :=
  (Matrix.continuous_toEuclideanCLM (ι := n) (𝕜 := ℂ)).comp (continuous_matrixToComplex 𝕜)

private lemma re_inner_matrixToComplexCLM {n : Type u} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] (M : Matrix n n 𝕜) (x : EuclideanSpace 𝕜 n) :
    let xC : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i ↦ rclikeToComplex 𝕜 (x.ofLp i))
    RCLike.re ⟪matrixToComplexCLM 𝕜 M xC, xC⟫_ℂ = RCLike.re ⟪toEuclideanLin M x, x⟫_𝕜 := by
  intro xC
  have hcoe : (matrixToComplexCLM 𝕜 M : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) =
      toEuclideanLin (M.map (rclikeToComplex 𝕜)) :=
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (M.map (rclikeToComplex 𝕜))
  change RCLike.re ⟪(matrixToComplexCLM 𝕜 M :
      EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n) xC, xC⟫_ℂ =
    RCLike.re ⟪toEuclideanLin M x, x⟫_𝕜
  rw [hcoe, re_inner_toEuclideanLin_eq_re_dotProduct, re_inner_toEuclideanLin_eq_re_dotProduct]
  have hdot : star xC.ofLp ⬝ᵥ (M.map (rclikeToComplex 𝕜) *ᵥ xC.ofLp) =
      rclikeToComplex 𝕜 (star x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)) := by
    simp only [dotProduct, mulVec, Matrix.map_apply, Pi.star_apply, xC, map_sum, map_mul, map_star]
  rw [hdot]
  exact rclikeToComplex_re _

/-- Matrix Loewner-order operator convexity from `ContinuousLinearMap.IsOperatorConvexOn`:
for Hermitian matrices $A, B \in \mathcal{M}_n(\mathbb{K})$ with spectra in $J$ and
$v \in [0, 1]$, $f((1 - v)A + vB) \le (1 - v)f(A) + v f(B)$. -/
theorem matrix_cfc_convex_combo_le {n : Type u} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {J : Set ℝ} {f : ℝ → ℝ}
    (hf_op : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J)
    {v : ℝ} (hv₀ : 0 ≤ v) (hv₁ : v ≤ 1) :
    cfc f ((1 - v) • A + v • B) ≤ (1 - v) • cfc f A + v • cfc f B := by
  let Φ := matrixToComplexCLM (n := n) 𝕜
  have hΦ_cont : Continuous Φ := continuous_matrixToComplexCLM 𝕜
  have hC : ((1 - v) • A + v • B).IsHermitian :=
    (isHermitian_real_smul hA (1 - v)).add (isHermitian_real_smul hB v)
  have hΦA : IsSelfAdjoint (Φ A) := hA.isSelfAdjoint.map Φ
  have hΦB : IsSelfAdjoint (Φ B) := hB.isSelfAdjoint.map Φ
  have hΦC : IsSelfAdjoint (Φ ((1 - v) • A + v • B)) := hC.isSelfAdjoint.map Φ
  have hsΦA : spectrum ℝ (Φ A) ⊆ J := (AlgHom.spectrum_apply_subset Φ A).trans hsA
  have hsΦB : spectrum ℝ (Φ B) ⊆ J := (AlgHom.spectrum_apply_subset Φ B).trans hsB
  have hop := hf_op.apply_le hΦA hΦB hsΦA hsΦB hv₀ hv₁
  have hmapA : Φ (cfc f A) = cfc f (Φ A) :=
    Φ.map_cfc f A (A.finite_real_spectrum.continuousOn f) hΦ_cont hA.isSelfAdjoint hΦA
  have hmapB : Φ (cfc f B) = cfc f (Φ B) :=
    Φ.map_cfc f B (B.finite_real_spectrum.continuousOn f) hΦ_cont hB.isSelfAdjoint hΦB
  have hmapC : Φ (cfc f ((1 - v) • A + v • B)) = cfc f ((1 - v) • Φ A + v • Φ B) := by
    have hlin : Φ ((1 - v) • A + v • B) = (1 - v) • Φ A + v • Φ B := by
      rw [map_add, map_smul, map_smul]
    rw [← hlin]
    exact Φ.map_cfc f ((1 - v) • A + v • B)
      (((1 - v) • A + v • B).finite_real_spectrum.continuousOn f) hΦ_cont hC.isSelfAdjoint hΦC
  rw [← hmapA, ← hmapB, ← hmapC, ← map_smul, ← map_smul, ← map_add] at hop
  have hLHS_H : (cfc f ((1 - v) • A + v • B)).IsHermitian :=
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f _)
  have hRHS_H : ((1 - v) • cfc f A + v • cfc f B).IsHermitian :=
    (isHermitian_real_smul (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f A))
      (1 - v)).add
      (isHermitian_real_smul (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f B)) v)
  rw [isHermitian_le_iff_re_inner_le_of_norm_eq_one hLHS_H hRHS_H]
  intro x _
  let xC : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i ↦ rclikeToComplex 𝕜 (x.ofLp i))
  have hpair := (ContinuousLinearMap.le_iff_re_inner_le
    (hLHS_H.isSelfAdjoint.map Φ) (hRHS_H.isSelfAdjoint.map Φ)).mp hop xC
  rwa [re_inner_matrixToComplexCLM, re_inner_matrixToComplexCLM] at hpair

/-- Continuity of the functional calculus curve $t \mapsto f((1 - t)A + tB)$ on $[0, 1]$ for
Hermitian matrices $A, B$ with spectra in a convex set $J \subseteq \mathbb{R}$ and $f$ continuous
on $J$. -/
theorem continuousOn_cfc_segment {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ} (hfc : ContinuousOn f J)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) :
    ContinuousOn (fun t : ℝ ↦ cfc f ((1 - t) • A + t • B)) (Icc (0 : ℝ) 1) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i₀⟩⟩
  · have hconst : (fun t : ℝ ↦ cfc f ((1 - t) • A + t • B)) = fun _ ↦ (0 : Matrix n n 𝕜) := by
      ext t i
      exact hn.elim i
    rw [hconst]
    exact continuousOn_const
  · classical
    let S : Finset ℝ := A.finite_real_spectrum.toFinset ∪ B.finite_real_spectrum.toFinset
    have hi₀ : hA.eigenvalues i₀ ∈ S :=
      Finset.mem_union_left _
        (A.finite_real_spectrum.mem_toFinset.mpr (hA.eigenvalues_mem_spectrum_real i₀))
    have hSne : S.Nonempty := ⟨hA.eigenvalues i₀, hi₀⟩
    let m₀ : ℝ := S.min' hSne
    let M₀ : ℝ := S.max' hSne
    have hS_sub_J : (S : Set ℝ) ⊆ J := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_union, Set.Finite.mem_toFinset,
        Set.Finite.mem_toFinset] at hx
      exact hx.elim (fun h ↦ hsA h) (fun h ↦ hsB h)
    have hm₀_J : m₀ ∈ J := hS_sub_J (S.min'_mem hSne)
    have hM₀_J : M₀ ∈ J := hS_sub_J (S.max'_mem hSne)
    have hIcc_J : Icc m₀ M₀ ⊆ J := hJ.ordConnected.out hm₀_J hM₀_J
    have hsA_Icc : spectrum ℝ A ⊆ Icc m₀ M₀ := fun x hx ↦
      have hxS : x ∈ S :=
        Finset.mem_union_left _ (A.finite_real_spectrum.mem_toFinset.mpr hx)
      ⟨S.min'_le x hxS, S.le_max' x hxS⟩
    have hsB_Icc : spectrum ℝ B ⊆ Icc m₀ M₀ := fun x hx ↦
      have hxS : x ∈ S :=
        Finset.mem_union_right _ (B.finite_real_spectrum.mem_toFinset.mpr hx)
      ⟨S.min'_le x hxS, S.le_max' x hxS⟩
    have hseg_cont : Continuous (fun t : ℝ ↦ (1 - t) • A + t • B) := by fun_prop
    open scoped Matrix.Norms.L2Operator in
    let := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
    exact ContinuousOn.cfc' isCompact_Icc f hseg_cont.continuousOn
      (fun t ht ↦
        (isHermitian_and_spectrum_convex_combo_subset hA hB (convex_Icc m₀ M₀) hsA_Icc hsB_Icc
          ht).2)
      (fun t ht ↦
        (isHermitian_and_spectrum_convex_combo_subset hA hB (convex_Icc m₀ M₀) hsA_Icc hsB_Icc
          ht).1.isSelfAdjoint)
      (hfc.mono hIcc_J)

/-- Dragomir's convexity property (Dragomir 2011, Theorem 1; Section 4 line 239): if $f$ is
operator convex on a convex set $J \subseteq \mathbb{R}$ and $A, B \in \mathcal{M}_n(\mathbb{K})$
are Hermitian with spectra in $J$, then for every vector
$x \in \mathrm{EuclideanSpace}\, \mathbb{K}\, n$, the function
$F(t) = \mathrm{re}\langle f((1 - t)A + tB)x, x\rangle$ is convex and continuous on $[0, 1]$. -/
theorem convexOn_re_inner_cfc_segment {n : Type u} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {J : Set ℝ} (hJ : Convex ℝ J) {f : ℝ → ℝ}
    (hf_op : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) (x : EuclideanSpace 𝕜 n) :
    ConvexOn ℝ (Icc (0 : ℝ) 1)
        (fun t ↦ RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜) ∧
      ContinuousOn (fun t ↦ RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜)
        (Icc (0 : ℝ) 1) := by
  refine ⟨⟨convex_Icc 0 1, fun s hs t ht u v hu hv huv ↦ ?_⟩, ?_⟩
  · dsimp only
    have hu_eq : u = 1 - v := by linarith
    have hv₁ : v ≤ 1 := by linarith
    let As := (1 - s) • A + s • B
    let At := (1 - t) • A + t • B
    obtain ⟨hAs, hsAs⟩ := isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB hs
    obtain ⟨hAt, hsAt⟩ := isHermitian_and_spectrum_convex_combo_subset hA hB hJ hsA hsB ht
    have hcomb : (1 - (u • s + v • t)) • A + (u • s + v • t) • B = (1 - v) • As + v • At := by
      dsimp only [As, At]
      rw [smul_eq_mul, smul_eq_mul, hu_eq]
      module
    rw [hcomb]
    have hle := matrix_cfc_convex_combo_le hf_op hAs hAt hsAs hsAt hv hv₁
    have hLHS_H : (cfc f ((1 - v) • As + v • At)).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f _)
    have hRHS_H : ((1 - v) • cfc f As + v • cfc f At).IsHermitian :=
      (isHermitian_real_smul (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f As))
        (1 - v)).add
        (isHermitian_real_smul (Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f At)) v)
    have hre := (isHermitian_le_iff_re_inner_le hLHS_H hRHS_H).mp hle x
    rw [re_inner_toEuclideanLin_convex_combo] at hre
    dsimp only [As, At] at hre ⊢
    simp only [smul_eq_mul, hu_eq]
    exact hre
  · exact (continuous_re_inner_toEuclideanLin x).comp_continuousOn
      (continuousOn_cfc_segment hJ hf_op.continuousOn hA hB hsA hsB)

/-- **Theorem 4.2: Operator Levin–Stečkin inequality** (Section 4, lines 234–247):
if $f$ is operator convex on a convex set $J \subseteq \mathbb{R}$,
$p : [0, 1] \to \mathbb{R}$ is continuous, symmetric about $t = \frac{1}{2}$, and non-decreasing on
$[0, \frac{1}{2}]$, and $A, B \in \mathcal{M}_n(\mathbb{K})$ are Hermitian matrices with spectra in
$J$, then
$$\int_0^1 p(t) f((1 - t)A + tB) \, dt \le
  \left(\int_0^1 p(t) \, dt\right) \int_0^1 f((1 - t)A + tB) \, dt$$
in the Loewner partial order.
(Note: the codomain restriction $p(t) \ge 0$ written in line 235 is not needed for this proof, as
the classical Levin–Stečkin inequality Eq. (1.1) holds for every symmetric weight non-decreasing
on $[0, \frac{1}{2}]$.) -/
theorem operator_levinSteckin_le {n : Type u} [Fintype n] [DecidableEq n]
    {𝕜 : Type*} [RCLike 𝕜] {J : Set ℝ} (hJ : Convex ℝ J) {f p : ℝ → ℝ}
    (hf_op : ContinuousLinearMap.IsOperatorConvexOn.{u} J f)
    (hp_symm : IsSymmetricOnUnit p) (hp_mono : MonotoneOn p (Icc (0 : ℝ) (1 / 2)))
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1))
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ J) (hsB : spectrum ℝ B ⊆ J) :
    matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 ≤
      (∫ t in (0 : ℝ)..1, p t) •
        matrixIntervalIntegral (fun t ↦ cfc f ((1 - t) • A + t • B)) 0 1 := by
  have hcfc_cont := continuousOn_cfc_segment hJ hf_op.continuousOn hA hB hsA hsB
  have hint_cfc : ∀ i j,
      IntervalIntegrable (fun t ↦ cfc f ((1 - t) • A + t • B) i j) volume 0 1 := fun i j ↦
    ((continuous_matrix_apply i j).comp_continuousOn
      hcfc_cont).intervalIntegrable_of_Icc zero_le_one
  have hint_pcfc : ∀ i j,
      IntervalIntegrable (fun t ↦ (p t • cfc f ((1 - t) • A + t • B)) i j) volume 0 1 :=
    fun i j ↦ (hpc.smul ((continuous_matrix_apply i j).comp_continuousOn
      hcfc_cont)).intervalIntegrable_of_Icc zero_le_one
  have hH_cfc : ∀ t ∈ Icc (0 : ℝ) 1, (cfc f ((1 - t) • A + t • B)).IsHermitian :=
    fun t _ ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f _)
  have hLHS_H : (matrixIntervalIntegral
      (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1).IsHermitian :=
    isHermitian_matrixIntervalIntegral zero_le_one
      (fun t ht ↦ isHermitian_real_smul (hH_cfc t ht) (p t)) hint_pcfc
  have hRHS_H : ((∫ t in (0 : ℝ)..1, p t) •
      matrixIntervalIntegral (fun t ↦ cfc f ((1 - t) • A + t • B)) 0 1).IsHermitian :=
    isHermitian_real_smul
      (isHermitian_matrixIntervalIntegral zero_le_one hH_cfc hint_cfc) _
  rw [isHermitian_le_iff_re_inner_le_of_norm_eq_one hLHS_H hRHS_H]
  intro x _
  obtain ⟨hF_conv, hF_cont⟩ := convexOn_re_inner_cfc_segment hJ hf_op hA hB hsA hsB x
  rw [re_inner_toEuclideanLin_matrixIntervalIntegral hint_pcfc x,
    re_inner_toEuclideanLin_real_smul, re_inner_toEuclideanLin_matrixIntervalIntegral hint_cfc x]
  have hcongr : (∫ t in (0 : ℝ)..1,
      RCLike.re ⟪toEuclideanLin (p t • cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜) =
      ∫ t in (0 : ℝ)..1,
        p t * RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜 :=
    intervalIntegral.integral_congr fun t _ ↦ re_inner_toEuclideanLin_real_smul (p t) _ x
  rw [hcongr]
  exact scalar_levinSteckin_le hF_conv hF_cont hp_symm hp_mono hpc

/-! ### Theorem 4.3: Reverse Operator Levin–Stečkin Inequality -/

/-- Scalar secant chord upper bound on $[m, M]$ (Section 4, line 257): if $m < M$ and
$f : \mathbb{R} \to \mathbb{R}$ is convex on $[m, M]$, then
$f(x) \le a_f x + b_f$ for every $x \in [m, M]$, where $a_f = \mathrm{secantSlope}\, f\, m\, M$
and $b_f = \mathrm{secantIntercept}\, f\, m\, M$. -/
theorem convexOn_le_secantSlope_mul_add_secantIntercept {f : ℝ → ℝ} {m M : ℝ} (hmM : m < M)
    (hf : ConvexOn ℝ (Icc m M) f) {x : ℝ} (hx : x ∈ Icc m M) :
    f x ≤ Real.secantSlope f m M * x + Real.secantIntercept f m M := by
  have hMm : 0 < M - m := sub_pos.mpr hmM
  set u : ℝ := (M - x) / (M - m)
  set v : ℝ := (x - m) / (M - m)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hx.2) hMm.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hx.1) hMm.le
  have huv : u + v = 1 := by
    dsimp only [u, v]
    rw [← add_div, sub_add_sub_cancel, div_self hMm.ne']
  have hx_eq : u • m + v • M = x := by
    simp only [smul_eq_mul, u, v]
    field_simp [hMm.ne']
    ring
  have hconv := @hf.2 _ (left_mem_Icc.mpr hmM.le) _ (right_mem_Icc.mpr hmM.le) u v hu hv huv
  rw [hx_eq, smul_eq_mul, smul_eq_mul] at hconv
  rw [Real.secantSlope_mul_add_secantIntercept]
  exact hconv

/-- Functional calculus secant chord upper bound (Section 4, line 259): if $m < M$,
$f : \mathbb{R} \to \mathbb{R}$ is convex on $[m, M]$, and $C \in \mathcal{M}_n(\mathbb{K})$ is
Hermitian with $\sigma_{\mathbb{R}}(C) \subseteq [m, M]$, then
$f(C) \le a_f C + b_f I$ in the Loewner partial order. -/
theorem cfc_le_secantSlope_smul_add_secantIntercept {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {m M : ℝ} (hmM : m < M) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Icc m M) f)
    {C : Matrix n n 𝕜} (hC : C.IsHermitian) (hsC : spectrum ℝ C ⊆ Icc m M) :
    cfc f C ≤ Real.secantSlope f m M • C + Real.secantIntercept f m M • (1 : Matrix n n 𝕜) := by
  set af := Real.secantSlope f m M
  set bf := Real.secantIntercept f m M
  have hmono : cfc f C ≤ cfc (fun x : ℝ ↦ af * x + bf) C :=
    cfc_mono (hf := C.finite_real_spectrum.continuousOn f)
      (hg := C.finite_real_spectrum.continuousOn _)
      (fun x hx ↦ convexOn_le_secantSlope_mul_add_secantIntercept hmM hf (hsC hx))
  have haff : cfc (fun x : ℝ ↦ af * x + bf) C = af • C + bf • (1 : Matrix n n 𝕜) := by
    rw [cfc_add (a := C) (fun x : ℝ ↦ af * x) (fun _ : ℝ ↦ bf)
        (C.finite_real_spectrum.continuousOn _) (C.finite_real_spectrum.continuousOn _),
      cfc_const_mul_id af C hC.isSelfAdjoint, cfc_const bf C hC.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rwa [haff] at hmono

/-- Integrated functional calculus secant upper bound on $[0, 1]$ (Section 4, line 261):
if $m < M$, $f : \mathbb{R} \to \mathbb{R}$ is convex and continuous on $[m, M]$, and
$A, B \in \mathcal{M}_n(\mathbb{K})$ are Hermitian with spectra in $[m, M]$, then
$$\int_0^1 f((1 - t)A + tB) \, dt \le a_f \left(\frac{A + B}{2}\right) + b_f I.$$ -/
theorem matrixIntervalIntegral_cfc_segment_le_secant {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {m M : ℝ} (hmM : m < M) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc m M) f) (hfc : ContinuousOn f (Icc m M))
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ Icc m M) (hsB : spectrum ℝ B ⊆ Icc m M) :
    matrixIntervalIntegral (fun t ↦ cfc f ((1 - t) • A + t • B)) 0 1 ≤
      Real.secantSlope f m M • ((1 / 2 : ℝ) • (A + B)) +
        Real.secantIntercept f m M • (1 : Matrix n n 𝕜) := by
  set af := Real.secantSlope f m M
  set bf := Real.secantIntercept f m M
  have hcfc_cont := continuousOn_cfc_segment (convex_Icc m M) hfc hA hB hsA hsB
  have hint_lhs : ∀ i j,
      IntervalIntegrable (fun t ↦ cfc f ((1 - t) • A + t • B) i j) volume 0 1 := fun i j ↦
    ((continuous_matrix_apply i j).comp_continuousOn
      hcfc_cont).intervalIntegrable_of_Icc zero_le_one
  let rhsCurve : ℝ → Matrix n n 𝕜 := fun t ↦ af • ((1 - t) • A + t • B) + bf • (1 : Matrix n n 𝕜)
  have hrhs_cont : Continuous rhsCurve := by fun_prop
  have hint_rhs : ∀ i j, IntervalIntegrable (fun t ↦ rhsCurve t i j) volume 0 1 := fun i j ↦
    ((continuous_matrix_apply i j).comp hrhs_cont).intervalIntegrable 0 1
  have hmono := matrixIntervalIntegral_mono zero_le_one
    (fun t ht ↦ by
      obtain ⟨hCt, hsCt⟩ :=
        isHermitian_and_spectrum_convex_combo_subset hA hB (convex_Icc m M) hsA hsB ht
      exact cfc_le_secantSlope_smul_add_secantIntercept hmM hf hCt hsCt)
    hint_lhs hint_rhs
  have hint_segA : ∀ i j, IntervalIntegrable (fun t : ℝ ↦ ((1 - t) • A) i j) volume 0 1 :=
    fun i j ↦ ((continuous_matrix_apply i j).comp (by fun_prop)).intervalIntegrable 0 1
  have hint_segB : ∀ i j, IntervalIntegrable (fun t : ℝ ↦ (t • B) i j) volume 0 1 :=
    fun i j ↦ ((continuous_matrix_apply i j).comp (by fun_prop)).intervalIntegrable 0 1
  have hint_af_seg : ∀ i j,
      IntervalIntegrable (fun t : ℝ ↦ (af • ((1 - t) • A + t • B)) i j) volume 0 1 :=
    fun i j ↦ ((continuous_matrix_apply i j).comp (by fun_prop)).intervalIntegrable 0 1
  have hint_bf : ∀ i j,
      IntervalIntegrable (fun _ : ℝ ↦ (bf • (1 : Matrix n n 𝕜)) i j) volume 0 1 :=
    fun _ _ ↦ intervalIntegrable_const
  have hint_1t : (∫ t in (0 : ℝ)..1, (1 - t)) = 1 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    ring
  have hrhs_int : matrixIntervalIntegral rhsCurve 0 1 =
      af • ((1 / 2 : ℝ) • (A + B)) + bf • (1 : Matrix n n 𝕜) := by
    dsimp only [rhsCurve]
    rw [matrixIntervalIntegral_add hint_af_seg hint_bf,
      matrixIntervalIntegral_smul,
      matrixIntervalIntegral_add hint_segA hint_segB,
      matrixIntervalIntegral_const_mul_smul,
      matrixIntervalIntegral_const_mul_smul,
      matrixIntervalIntegral_const,
      hint_1t, integral_id]
    have hhalf : ((1 : ℝ) ^ 2 - 0 ^ 2) / 2 = 1 / 2 := by ring
    rw [hhalf, sub_zero, one_smul, ← smul_add]
  rwa [hrhs_int] at hmono

/-- **Theorem 4.3: Reverse operator Levin–Stečkin inequality** (Section 4, lines 250–282, general
upper bound parameter $\beta$):
if $m < M$, $f : [m, M] \to \mathbb{R}$ is convex and continuous on $[m, M]$,
$p : [0, 1] \to [0, \infty)$ is continuous and symmetric about $t = \frac{1}{2}$,
$A, B \in \mathcal{M}_n(\mathbb{K})$ are Hermitian with spectra in $[m, M]$, $\alpha \ge 0$, and
$a_f x + b_f - \alpha f(x) \le \beta$ for all $x \in [m, M]$, then
$$\left(\int_0^1 p(t) \, dt\right) \int_0^1 f((1 - t)A + tB) \, dt \le
  \beta \left(\int_0^1 p(t) \, dt\right) I +
  \alpha \int_0^1 p(t) f((1 - t)A + tB) \, dt$$
in the Loewner partial order. -/
theorem reverse_operator_levinSteckin_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {m M : ℝ} (hmM : m < M) {f p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc m M) f) (hfc : ContinuousOn f (Icc m M))
    (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1))
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ Icc m M) (hsB : spectrum ℝ B ⊆ Icc m M)
    {α β : ℝ} (hα : 0 ≤ α)
    (hβ : ∀ x ∈ Icc m M, Real.secantSlope f m M * x + Real.secantIntercept f m M - α * f x ≤ β) :
    (∫ t in (0 : ℝ)..1, p t) •
        matrixIntervalIntegral (fun t ↦ cfc f ((1 - t) • A + t • B)) 0 1 ≤
      (β * ∫ t in (0 : ℝ)..1, p t) • (1 : Matrix n n 𝕜) +
        α • matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
  set af := Real.secantSlope f m M
  set bf := Real.secantIntercept f m M
  set Ip : ℝ := ∫ t in (0 : ℝ)..1, p t
  have hIp_nonneg : 0 ≤ Ip := intervalIntegral.integral_nonneg zero_le_one hp_nonneg
  have hcfc_cont := continuousOn_cfc_segment (convex_Icc m M) hfc hA hB hsA hsB
  have hint_cfc : ∀ i j,
      IntervalIntegrable (fun t ↦ cfc f ((1 - t) • A + t • B) i j) volume 0 1 := fun i j ↦
    ((continuous_matrix_apply i j).comp_continuousOn
      hcfc_cont).intervalIntegrable_of_Icc zero_le_one
  have hint_pcfc : ∀ i j,
      IntervalIntegrable (fun t ↦ (p t • cfc f ((1 - t) • A + t • B)) i j) volume 0 1 :=
    fun i j ↦ (hpc.smul ((continuous_matrix_apply i j).comp_continuousOn
      hcfc_cont)).intervalIntegrable_of_Icc zero_le_one
  have hH_cfc : ∀ t ∈ Icc (0 : ℝ) 1, (cfc f ((1 - t) • A + t • B)).IsHermitian :=
    fun t _ ↦ Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate f _)
  have hLHS_H : (Ip •
      matrixIntervalIntegral (fun t ↦ cfc f ((1 - t) • A + t • B)) 0 1).IsHermitian :=
    isHermitian_real_smul
      (isHermitian_matrixIntervalIntegral zero_le_one hH_cfc hint_cfc) Ip
  have hRHS_H : ((β * Ip) • (1 : Matrix n n 𝕜) +
      α • matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1).IsHermitian :=
    (isHermitian_real_smul Matrix.isHermitian_one (β * Ip)).add
      (isHermitian_real_smul
        (isHermitian_matrixIntervalIntegral zero_le_one
          (fun t ht ↦ isHermitian_real_smul (hH_cfc t ht) (p t)) hint_pcfc) α)
  rw [isHermitian_le_iff_re_inner_le_of_norm_eq_one hLHS_H hRHS_H]
  intro x hx
  have hone_re : RCLike.re ⟪toEuclideanLin (1 : Matrix n n 𝕜) x, x⟫_𝕜 = 1 := by
    have h1 : toEuclideanLin (1 : Matrix n n 𝕜) x = x := by
      ext i
      simp
    rw [h1, inner_self_eq_norm_sq, hx, one_pow]
  set a : ℝ := RCLike.re ⟪toEuclideanLin A x, x⟫_𝕜
  set b : ℝ := RCLike.re ⟪toEuclideanLin B x, x⟫_𝕜
  have ha : a ∈ Icc m M := re_inner_mem_of_spectrum_subset hA (convex_Icc m M) hsA hx
  have hb : b ∈ Icc m M := re_inner_mem_of_spectrum_subset hB (convex_Icc m M) hsB hx
  have hmid_mem : (a + b) / 2 ∈ Icc m M := ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have hsec := matrixIntervalIntegral_cfc_segment_le_secant hmM hf hfc hA hB hsA hsB
  have hsec_H : (af • ((1 / 2 : ℝ) • (A + B)) + bf • (1 : Matrix n n 𝕜)).IsHermitian :=
    (isHermitian_real_smul (isHermitian_real_smul (hA.add hB) (1 / 2 : ℝ)) af).add
      (isHermitian_real_smul Matrix.isHermitian_one bf)
  have hstep1 := (isHermitian_le_iff_re_inner_le_of_norm_eq_one
    (isHermitian_matrixIntervalIntegral zero_le_one hH_cfc hint_cfc) hsec_H).mp hsec x hx
  have hmid_re : RCLike.re ⟪toEuclideanLin (af • ((1 / 2 : ℝ) • (A + B)) +
      bf • (1 : Matrix n n 𝕜)) x, x⟫_𝕜 = af * ((a + b) / 2) + bf := by
    rw [map_add, LinearMap.add_apply, inner_add_left, map_add,
      re_inner_toEuclideanLin_real_smul, re_inner_toEuclideanLin_real_smul,
      re_inner_toEuclideanLin_real_smul, hone_re, map_add, LinearMap.add_apply, inner_add_left,
      map_add]
    change af * ((1 / 2 : ℝ) * (a + b)) + bf * 1 = af * ((a + b) / 2) + bf
    ring
  rw [hmid_re] at hstep1
  have hfejer := scalar_fejer_lower_le hf hfc ha hb hp_symm hp_nonneg hpc
  have hmax := hβ ((a + b) / 2) hmid_mem
  have hmaps_ab : MapsTo (fun t : ℝ ↦ (1 - t) * a + t * b) (Icc 0 1) (Icc m M) := fun t ht ↦ by
    simpa [smul_eq_mul] using (convex_Icc m M) ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hint_pf_ab : IntervalIntegrable (fun t : ℝ ↦ p t * f ((1 - t) * a + t * b)) volume 0 1 :=
    (hpc.mul (hfc.comp (by fun_prop) hmaps_ab)).intervalIntegrable_of_Icc zero_le_one
  have hF_cfc_cont : ContinuousOn
      (fun t : ℝ ↦ RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜)
      (Icc 0 1) :=
    (continuous_re_inner_toEuclideanLin x).comp_continuousOn hcfc_cont
  have hint_pF : IntervalIntegrable
      (fun t : ℝ ↦ p t * RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜)
      volume 0 1 :=
    (hpc.mul hF_cfc_cont).intervalIntegrable_of_Icc zero_le_one
  have hMP_int : (∫ t in (0 : ℝ)..1, p t * f ((1 - t) * a + t * b)) ≤
      ∫ t in (0 : ℝ)..1,
        p t * RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜 := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_pf_ab hint_pF fun t ht ↦ ?_
    obtain ⟨hCt, hsCt⟩ :=
      isHermitian_and_spectrum_convex_combo_subset hA hB (convex_Icc m M) hsA hsB ht
    have hMP := apply_re_inner_le_re_inner_cfc hCt hsCt hf hx
    rw [re_inner_toEuclideanLin_convex_combo] at hMP
    exact mul_le_mul_of_nonneg_left hMP (hp_nonneg t ht)
  have hLHS_eq : RCLike.re ⟪toEuclideanLin (Ip •
      matrixIntervalIntegral (fun t ↦ cfc f ((1 - t) • A + t • B)) 0 1) x, x⟫_𝕜 =
      Ip * RCLike.re ⟪toEuclideanLin
        (matrixIntervalIntegral (fun t ↦ cfc f ((1 - t) • A + t • B)) 0 1) x, x⟫_𝕜 :=
    re_inner_toEuclideanLin_real_smul Ip _ x
  have hRHS_eq : RCLike.re ⟪toEuclideanLin ((β * Ip) • (1 : Matrix n n 𝕜) +
      α • matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1) x, x⟫_𝕜 =
      β * Ip + α * ∫ t in (0 : ℝ)..1,
        p t * RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜 := by
    rw [map_add, LinearMap.add_apply, inner_add_left, map_add,
      re_inner_toEuclideanLin_real_smul, re_inner_toEuclideanLin_real_smul, hone_re, mul_one,
      re_inner_toEuclideanLin_matrixIntervalIntegral hint_pcfc x]
    have hcongr : (∫ t in (0 : ℝ)..1,
        RCLike.re ⟪toEuclideanLin (p t • cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜) =
        ∫ t in (0 : ℝ)..1,
          p t * RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜 :=
      intervalIntegral.integral_congr fun t _ ↦ re_inner_toEuclideanLin_real_smul (p t) _ x
    rw [hcongr]
  rw [hLHS_eq, hRHS_eq]
  have h1 : Ip * RCLike.re ⟪toEuclideanLin
      (matrixIntervalIntegral (fun t ↦ cfc f ((1 - t) • A + t • B)) 0 1) x, x⟫_𝕜 ≤
      Ip * (af * ((a + b) / 2) + bf) :=
    mul_le_mul_of_nonneg_left hstep1 hIp_nonneg
  have h2 : Ip * (af * ((a + b) / 2) + bf - α * f ((a + b) / 2)) ≤ Ip * β :=
    mul_le_mul_of_nonneg_left hmax hIp_nonneg
  have h3 : α * (Ip * f ((a + b) / 2)) ≤ α * ∫ t in (0 : ℝ)..1, p t * f ((1 - t) * a + t * b) :=
    mul_le_mul_of_nonneg_left hfejer hα
  have h4 : α * (∫ t in (0 : ℝ)..1, p t * f ((1 - t) * a + t * b)) ≤
      α * ∫ t in (0 : ℝ)..1,
        p t * RCLike.re ⟪toEuclideanLin (cfc f ((1 - t) • A + t • B)) x, x⟫_𝕜 :=
    mul_le_mul_of_nonneg_left hMP_int hα
  linarith

/-- **Theorem 4.3: Reverse operator Levin–Stečkin inequality** (Section 4, lines 250–254, with
the exact supremum constant
$\beta = \sup_{x \in [m, M]} \{a_f x + b_f - \alpha f(x)\}$). -/
theorem reverse_operator_levinSteckin_sSup_le {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    {m M : ℝ} (hmM : m < M) {f p : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc m M) f) (hfc : ContinuousOn f (Icc m M))
    (hp_symm : IsSymmetricOnUnit p) (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ p t)
    (hpc : ContinuousOn p (Icc (0 : ℝ) 1))
    {A B : Matrix n n 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsA : spectrum ℝ A ⊆ Icc m M) (hsB : spectrum ℝ B ⊆ Icc m M)
    {α : ℝ} (hα : 0 ≤ α) :
    let β := sSup ((fun x ↦
      Real.secantSlope f m M * x + Real.secantIntercept f m M - α * f x) '' Icc m M)
    (∫ t in (0 : ℝ)..1, p t) •
        matrixIntervalIntegral (fun t ↦ cfc f ((1 - t) • A + t • B)) 0 1 ≤
      (β * ∫ t in (0 : ℝ)..1, p t) • (1 : Matrix n n 𝕜) +
        α • matrixIntervalIntegral (fun t ↦ p t • cfc f ((1 - t) • A + t • B)) 0 1 := by
  intro β
  have hφ_cont : ContinuousOn
      (fun x ↦ Real.secantSlope f m M * x + Real.secantIntercept f m M - α * f x) (Icc m M) :=
    ((continuousOn_const.mul continuousOn_id).add continuousOn_const).sub
      (continuousOn_const.mul hfc)
  have hbdd : BddAbove ((fun x ↦
      Real.secantSlope f m M * x + Real.secantIntercept f m M - α * f x) '' Icc m M) :=
    (isCompact_Icc.image_of_continuousOn hφ_cont).bddAbove
  exact reverse_operator_levinSteckin_le hmM hf hfc hp_symm hp_nonneg hpc hA hB hsA hsB hα
    (fun x hx ↦ le_csSup hbdd (mem_image_of_mem _ hx))

end Papers.arxiv_2102_07335

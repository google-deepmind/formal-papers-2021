module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, "The Boundary
   Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations",
   arXiv:2111.02384, https://arxiv.org/abs/2111.02384. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02384.ExtremalDerivatives

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Kalaj's Constant and Radial Derivative Profile (`arxiv-2111.02384`)

This module formalizes the radial derivative profile and sharp constants for the harmonic extremal
function `harmonicExtremalUpper m (1 / 2)` from Section 2 of M. Mateljević and N. Mutavdžić,
*"The Boundary Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations"*
(`arXiv:2111.02384v5`, source `SchNM_MM_Malay.tex`):

1. Explicit profile `kalajProfile` (`V_m(r) = d/dr harmonicExtremalUpper m (1 / 2) r`).
2. Lemma 2.11 (`\label{Kalaj2016}`, `SchNM_MM_Malay.tex:718-724`): identification
   `burgethConstant m 0 = kalajConstant m`, positivity `0 < kalajConstant m`, strict antitonicity
   of `kalajProfile m` on `[0, 1]`, and sharp lower bound `kalajConstant m ≤ V_m(r)`.

## Main declarations

* `Papers.«arxiv-2111.02384».kalajProfile`,
  `Papers.«arxiv-2111.02384».hasDerivAt_harmonicExtremalUpper_half`,
  `Papers.«arxiv-2111.02384».burgethConstant_zero_eq_kalajConstant`,
  `Papers.«arxiv-2111.02384».strictAntiOn_kalajProfile`: Lemma 2.11 (`\label{Kalaj2016}`) and
  `D_m(0) = C_m`.

## Source correspondence

* `SchNM_MM_Malay.tex:718-724` (`\label{Kalaj2016}`), `L722` (`\label{Cn}`): Lemma 2.11 and `C_m`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open Filter MeasureTheory Set Real
open scoped Topology

/-! ### 1. Radial Derivative Profile of `harmonicExtremalUpper m (1 / 2)` -/

section KalajProfile

private lemma radial_denom_pos_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (t : ℝ) :
    0 < 1 - 2 * r * Real.cos t + r ^ 2 := by
  have hprod : r * Real.cos t ≤ |r| := (le_abs_self _).trans
    ((abs_mul r _).symm ▸ (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg r)).trans
      (mul_one _).le)
  have habs : |r| < 1 := abs_lt.mpr hr
  have hsq : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr habs)
  have hr2 : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith

/-- Explicit formula for `V_m(r) = d/dr harmonicExtremalUpper m (1 / 2) r` (`\label{Kalaj2016}`). -/
def kalajProfile (m : ℕ) (r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(m : ℝ) / 2) *
    (4 * sphereSurfaceConstant m -
      2 * ((m : ℝ) - 2) * sphereSurfaceConstant m *
        ∫ u in (0 : ℝ)..1,
          u ^ (m - 2) * ((1 + r ^ 2) / (1 + r ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2))

theorem kalajProfile_def (m : ℕ) (r : ℝ) :
    kalajProfile m r =
      (1 + r ^ 2) ^ (-(m : ℝ) / 2) *
        (4 * sphereSurfaceConstant m -
          2 * ((m : ℝ) - 2) * sphereSurfaceConstant m *
            ∫ u in (0 : ℝ)..1,
              u ^ (m - 2) * ((1 + r ^ 2) / (1 + r ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2)) := by
  rfl

theorem kalajProfile_neg (m : ℕ) (r : ℝ) : kalajProfile m (-r) = kalajProfile m r := by
  simp [kalajProfile_def]

theorem continuous_kalajProfile (m : ℕ) : Continuous (kalajProfile m) := by
  let f : ℝ → ℝ → ℝ := fun r u ↦
    u ^ (m - 2) * ((1 + r ^ 2) / (1 + r ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2)
  have hcont_un : Continuous (Function.uncurry f) := by
    refine (continuous_snd.pow _).mul (Continuous.rpow_const ?_ ?_)
    · exact Continuous.div (by fun_prop) (by fun_prop) fun p ↦ by positivity
    · intro p
      exact Or.inl (div_pos (by positivity) (by positivity)).ne'
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hcont_un 0 1
  have hpref : Continuous (fun r : ℝ ↦ (1 + r ^ 2) ^ (-(m : ℝ) / 2)) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  exact hpref.mul (continuous_const.sub (continuous_const.mul hint))

private noncomputable def kalajRawDeriv (m : ℕ) (r : ℝ) : ℝ :=
  2 * sphereSurfaceConstant m *
    ∫ t in (0 : ℝ)..(Real.pi / 2),
      Real.sin t ^ (m - 2) * (1 - 2 * r * Real.cos t + r ^ 2) ^ (-(m : ℝ) / 2 - 1) *
        (-2 * r * (1 - 2 * r * Real.cos t + r ^ 2) -
          (m : ℝ) * (1 - r ^ 2) * (r - Real.cos t))

private lemma rpow_eq_rpow_sub_one_mul {b : ℝ} (hb : 0 < b) (p : ℝ) :
    b ^ p = b ^ (p - 1) * b := by
  conv_lhs => rw [show p = (p - 1) + 1 by ring]
  rw [Real.rpow_add hb, Real.rpow_one]

private lemma hasDerivAt_radialDenom (r t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 1 - 2 * x * Real.cos t + x ^ 2) (2 * (r - Real.cos t)) r := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 - 2 * x * Real.cos t) (-2 * Real.cos t) r := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.cos t * x) (2 * Real.cos t) r := by
      simpa using (hasDerivAt_id r).const_mul (2 * Real.cos t)
    exact (hlin.const_sub 1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by ring)
      |>.congr_deriv (by ring)
  exact (h1.fun_add (hasDerivAt_pow 2 r)).congr_deriv (by ring)

private lemma hasDerivAt_harmonicExtremalUpper_half_raw {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (harmonicExtremalUpper m (1 / 2)) (kalajRawDeriv m r) r := by
  let U : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ univ
  let G : ℝ × ℝ → ℝ := fun p ↦
    Real.sin p.2 ^ (m - 2) * (1 - p.1 ^ 2) *
      (1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2) ^ (-(m : ℝ) / 2)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hp1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hp2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.contDiff_cos.comp contDiff_snd
  have hD_cont : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ 1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2) U :=
    ((contDiff_const.sub ((contDiff_const.mul hp1).mul hp2)).add (hp1.pow 2)).contDiffOn
  have hG_cont : ContDiffOn ℝ 1 G U :=
    (((Real.contDiff_sin.comp contDiff_snd).pow _).contDiffOn.mul
      (contDiff_const.sub (hp1.pow 2)).contDiffOn).mul
      (hD_cont.rpow_const_of_ne fun p hp ↦ (radial_denom_pos_of_mem_Ioo hp.1 p.2).ne')
  have hpar := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (a := 0) (b := Real.pi / 2)
    hU hG_cont (fun p hp ↦ ⟨hp.1.symm ▸ hr, mem_univ _⟩)
  have hderiv_pt : ∀ t,
      fderiv ℝ G (r, t) (1, 0) =
        Real.sin t ^ (m - 2) * (1 - 2 * r * Real.cos t + r ^ 2) ^ (-(m : ℝ) / 2 - 1) *
          (-2 * r * (1 - 2 * r * Real.cos t + r ^ 2) -
            (m : ℝ) * (1 - r ^ 2) * (r - Real.cos t)) := by
    intro t
    have hD := radial_denom_pos_of_mem_Ioo hr t
    have hGz : HasFDerivAt G (fderiv ℝ G (r, t)) (r, t) :=
      ((hG_cont.differentiableOn one_ne_zero (r, t) ⟨hr, mem_univ _⟩).differentiableAt
        (hU.mem_nhds ⟨hr, mem_univ _⟩)).hasFDerivAt
    have hline : HasDerivAt (fun x ↦ G (x, t)) (fderiv ℝ G (r, t) (1, 0)) r := by
      change HasDerivAt (G ∘ fun x : ℝ ↦ (x, t)) (fderiv ℝ G (r, t) (1, 0)) r
      exact ((hGz.comp r ((hasFDerivAt_id (𝕜 := ℝ) r).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) t r))).hasDerivAt).congr_deriv (by simp)
    have hnum : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-2 * r) r :=
      ((hasDerivAt_pow 2 r).const_sub 1).congr_deriv (by ring)
    have hpow := (hasDerivAt_radialDenom r t).rpow_const (p := -(m : ℝ) / 2) (Or.inl hD.ne')
    have hline2 : HasDerivAt (fun x ↦ G (x, t))
        (Real.sin t ^ (m - 2) * (-2 * r * (1 - 2 * r * Real.cos t + r ^ 2) ^ (-(m : ℝ) / 2) +
          (1 - r ^ 2) * (2 * (r - Real.cos t) * (-(m : ℝ) / 2) *
            (1 - 2 * r * Real.cos t + r ^ 2) ^ (-(m : ℝ) / 2 - 1)))) r :=
      ((hnum.fun_mul hpow).const_mul (Real.sin t ^ (m - 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by dsimp [G]; ring)
    rw [hline.unique hline2, rpow_eq_rpow_sub_one_mul hD (-(m : ℝ) / 2)]
    ring
  have hEq : harmonicExtremalUpper m (1 / 2) =ᶠ[𝓝 r]
      fun x ↦ 2 * sphereSurfaceConstant m * (∫ t in (0 : ℝ)..(Real.pi / 2), G (x, t)) - 1 := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
    rw [harmonicExtremalUpper_def, realSphericalCapAngle_half hm]
    have hint_eq :
        (1 - x ^ 2) * (∫ t in (0 : ℝ)..(Real.pi / 2),
            Real.sin t ^ (m - 2) / (1 - 2 * x * Real.cos t + x ^ 2) ^ ((m : ℝ) / 2)) =
          ∫ t in (0 : ℝ)..(Real.pi / 2), G (x, t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp [G]
      rw [div_eq_mul_inv, (Real.rpow_neg (radial_denom_pos_of_mem_Ioo hx t).le _).symm,
        show -((m : ℝ) / 2) = -(m : ℝ) / 2 by ring]
      ring
    rw [mul_assoc (2 * sphereSurfaceConstant m), hint_eq]
  refine (((hpar.2.const_mul (2 * sphereSurfaceConstant m)).sub_const 1).congr_of_eventuallyEq
    hEq).congr_deriv ?_
  rw [kalajRawDeriv]
  congr 1
  exact intervalIntegral.integral_congr fun t _ ↦ hderiv_pt t

private lemma continuous_kalajRawDeriv (m : ℕ) :
    ContinuousOn (kalajRawDeriv m) (Ioo (-1 : ℝ) 1) := by
  intro r hr
  set R := (1 + |r|) / 2
  have hR0 : |r| < R := by dsimp [R]; linarith [abs_lt.mpr hr]
  have hR1 : R < 1 := by dsimp [R]; linarith [abs_lt.mpr hr]
  set c₀ := (1 - R) ^ 2
  have hc₀ : 0 < c₀ := sq_pos_of_pos (sub_pos.mpr hR1)
  set M := c₀ ^ (-(m : ℝ) / 2 - 1) * (8 + (m : ℝ) * 2)
  have hint : ContinuousAt (fun x ↦ ∫ t in (0 : ℝ)..(Real.pi / 2),
      Real.sin t ^ (m - 2) * (1 - 2 * x * Real.cos t + x ^ 2) ^ (-(m : ℝ) / 2 - 1) *
        (-2 * x * (1 - 2 * x * Real.cos t + x ^ 2) -
          (m : ℝ) * (1 - x ^ 2) * (x - Real.cos t))) r := by
    refine intervalIntegral.continuousAt_of_dominated_interval (μ := volume)
      (bound := fun _ ↦ M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [isOpen_Ioo.mem_nhds hr] with x hx
      refine Continuous.aestronglyMeasurable ?_
      exact ((Real.continuous_sin.pow _).mul (Continuous.rpow_const (by fun_prop) fun t ↦
        Or.inl (radial_denom_pos_of_mem_Ioo hx t).ne')).mul (by fun_prop)
    · filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hR0)] with x hx
      refine Filter.Eventually.of_forall fun t _ ↦ ?_
      have hx1 : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1, hR1], by linarith [hx.2, hR1]⟩
      have hx_abs : |x| ≤ R := (abs_lt.mpr hx).le
      have hcos : x * Real.cos t ≤ |x| := (le_abs_self _).trans
        (((abs_mul x (Real.cos t)).symm ▸ (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t)
          (abs_nonneg x))).trans (mul_one _).le)
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      have hD : c₀ ≤ 1 - 2 * x * Real.cos t + x ^ 2 := by
        nlinarith [sq_nonneg (1 - R), sq_nonneg (1 - |x|)]
      have hD_le : 1 - 2 * x * Real.cos t + x ^ 2 ≤ 4 := by
        nlinarith [hx1.1, hx1.2, Real.neg_one_le_cos t, Real.cos_le_one t]
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hrpow_le : (1 - 2 * x * Real.cos t + x ^ 2) ^ (-(m : ℝ) / 2 - 1) ≤
          c₀ ^ (-(m : ℝ) / 2 - 1) :=
        Real.rpow_le_rpow_of_nonpos hc₀ hD (by linarith)
      have hsin_le : |Real.sin t ^ (m - 2)| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
      have h1x : |1 - x ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [hx1.1, hx1.2],
        by nlinarith [sq_nonneg x]⟩
      have hxc : |x - Real.cos t| ≤ 2 := abs_le.mpr
        ⟨by linarith [hx1.1, Real.cos_le_one t], by linarith [hx1.2, Real.neg_one_le_cos t]⟩
      have h1 : |-2 * x * (1 - 2 * x * Real.cos t + x ^ 2)| ≤ 8 := by
        rw [abs_mul, abs_mul, abs_neg, abs_two, abs_of_pos (lt_of_lt_of_le hc₀ hD)]
        have : |x| ≤ 1 := (abs_lt.mpr hx1).le
        nlinarith
      have h2 : |(m : ℝ) * (1 - x ^ 2) * (x - Real.cos t)| ≤ (m : ℝ) * 2 := by
        calc |(m : ℝ) * (1 - x ^ 2) * (x - Real.cos t)|
            = (m : ℝ) * |1 - x ^ 2| * |x - Real.cos t| := by
              rw [abs_mul, abs_mul, Nat.abs_cast]
          _ ≤ (m : ℝ) * 1 * 2 := by gcongr
          _ = (m : ℝ) * 2 := by ring
      have hnum_le := (abs_sub _ _).trans (add_le_add h1 h2)
      have hrpow_nn : 0 ≤ (1 - 2 * x * Real.cos t + x ^ 2) ^ (-(m : ℝ) / 2 - 1) :=
        Real.rpow_nonneg (lt_of_lt_of_le hc₀ hD).le _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hrpow_nn]
      calc |Real.sin t ^ (m - 2)| * (1 - 2 * x * Real.cos t + x ^ 2) ^ (-(m : ℝ) / 2 - 1) *
            |-2 * x * (1 - 2 * x * Real.cos t + x ^ 2) -
              (m : ℝ) * (1 - x ^ 2) * (x - Real.cos t)|
          ≤ 1 * c₀ ^ (-(m : ℝ) / 2 - 1) * (8 + (m : ℝ) * 2) := by gcongr
        _ = M := by simp [M]
    · refine Filter.Eventually.of_forall fun t _ ↦ ?_
      have hD_pos := radial_denom_pos_of_mem_Ioo hr t
      have hcontD : ContinuousAt (fun x : ℝ ↦ 1 - 2 * x * Real.cos t + x ^ 2) r :=
        ((continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).mul
          continuousAt_const)).add (continuous_pow 2).continuousAt)
      exact ((continuousAt_const.mul (hcontD.rpow_const (Or.inl hD_pos.ne'))).mul (by fun_prop))
  exact (hint.const_mul (2 * sphereSurfaceConstant m)).continuousWithinAt

private lemma hasDerivAt_mul_kalajRawDeriv {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ x ^ (m - 1) * kalajRawDeriv m x)
      (2 * (m : ℝ) * sphereSurfaceConstant m * r ^ (m - 2) * (1 - r ^ 2) *
        (1 + r ^ 2) ^ (-(m : ℝ) / 2 - 1)) r := by
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ
  let A : ℝ → ℝ → ℝ := fun x t ↦
    -2 * x * (1 - 2 * x * Real.cos t + x ^ 2) - (m : ℝ) * (1 - x ^ 2) * (x - Real.cos t)
  let G : ℝ × ℝ → ℝ := fun p ↦
    p.1 ^ (m - 1) * Real.sin p.2 ^ (m - 2) *
      (1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2) ^ (-(m : ℝ) / 2 - 1) * A p.1 p.2
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hp1 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
  have hp2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.cos p.2) := Real.contDiff_cos.comp contDiff_snd
  have hD_cont : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ 1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2) U :=
    ((contDiff_const.sub ((contDiff_const.mul hp1).mul hp2)).add (hp1.pow 2)).contDiffOn
  have hA_cont : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ A p.1 p.2) U :=
    ((((contDiff_const.mul hp1).mul
      ((contDiff_const.sub ((contDiff_const.mul hp1).mul hp2)).add (hp1.pow 2))).sub
      ((contDiff_const.mul (contDiff_const.sub (hp1.pow 2))).mul (hp1.sub hp2)))).contDiffOn
  have hG_cont : ContDiffOn ℝ 1 G U :=
    (((hp1.pow _).mul ((Real.contDiff_sin.comp contDiff_snd).pow _)).contDiffOn.mul
      (hD_cont.rpow_const_of_ne fun p hp ↦
        (radial_denom_pos_of_mem_Ioo ⟨by linarith [hp.1.1], hp.1.2⟩ p.2).ne')).mul hA_cont
  have hpar := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn (a := 0) (b := Real.pi / 2)
    hU hG_cont (fun p hp ↦ ⟨hp.1.symm ▸ hr, mem_univ _⟩)
  let Φ : ℝ → ℝ := fun t ↦
    (m : ℝ) * r ^ (m - 2) * (1 - r ^ 2) * Real.sin t ^ (m - 1) *
      (1 - 2 * r * Real.cos t + r ^ 2) ^ (-(m : ℝ) / 2 - 1)
  have hΦ_deriv : ∀ t ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt Φ (fderiv ℝ G (r, t) (1, 0)) t := by
    intro t _
    have hD := radial_denom_pos_of_mem_Ioo ⟨by linarith [hr.1], hr.2⟩ t
    have hGz : HasFDerivAt G (fderiv ℝ G (r, t)) (r, t) :=
      ((hG_cont.differentiableOn one_ne_zero (r, t) ⟨hr, mem_univ _⟩).differentiableAt
        (hU.mem_nhds ⟨hr, mem_univ _⟩)).hasFDerivAt
    have hline : HasDerivAt (fun x ↦ G (x, t)) (fderiv ℝ G (r, t) (1, 0)) r := by
      change HasDerivAt (G ∘ fun x : ℝ ↦ (x, t)) (fderiv ℝ G (r, t) (1, 0)) r
      exact ((hGz.comp r ((hasFDerivAt_id (𝕜 := ℝ) r).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) t r))).hasDerivAt).congr_deriv (by simp)
    have hx_pow : HasDerivAt (fun x : ℝ ↦ x ^ (m - 1)) (((m : ℝ) - 1) * r ^ (m - 2)) r := by
      have h := hasDerivAt_pow (m - 1) r
      rwa [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
    have hD_d := hasDerivAt_radialDenom r t
    have hpow_d := hD_d.rpow_const (p := -(m : ℝ) / 2 - 1) (Or.inl hD.ne')
    have hm2x : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) r := by
      simpa using (hasDerivAt_id r).const_mul (-2)
    have hm_1x2 : HasDerivAt (fun x : ℝ ↦ (m : ℝ) * (1 - x ^ 2)) ((m : ℝ) * (-2 * r)) r :=
      (((hasDerivAt_pow 2 r).const_sub 1).const_mul (m : ℝ)).congr_deriv (by ring)
    have hA_d : HasDerivAt (fun x : ℝ ↦ A x t)
        (-2 * (1 - 2 * r * Real.cos t + r ^ 2) + -2 * r * (2 * (r - Real.cos t)) -
          ((m : ℝ) * (-2 * r) * (r - Real.cos t) + (m : ℝ) * (1 - r ^ 2) * 1)) r :=
      (hm2x.fun_mul hD_d).fun_sub (hm_1x2.fun_mul ((hasDerivAt_id r).sub_const (Real.cos t)))
    have hG_d := ((hx_pow.mul_const (Real.sin t ^ (m - 2))).fun_mul hpow_d).fun_mul hA_d
    have hD_t : HasDerivAt (fun u : ℝ ↦ 1 - 2 * r * Real.cos u + r ^ 2)
        (2 * r * Real.sin t) t := by
      have h1 := ((Real.hasDerivAt_cos t).const_mul (2 * r)).const_sub 1
      exact (h1.add_const (r ^ 2)).congr_deriv (by ring)
    have hsin_pow : HasDerivAt (fun u : ℝ ↦ Real.sin u ^ (m - 1))
        (((m : ℝ) - 1) * Real.sin t ^ (m - 2) * Real.cos t) t := by
      have h := (Real.hasDerivAt_sin t).fun_pow (m - 1)
      rw [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
      exact h.congr_deriv (by ring)
    refine ((hsin_pow.fun_mul (hD_t.rpow_const (p := -(m : ℝ) / 2 - 1)
      (Or.inl hD.ne'))).const_mul ((m : ℝ) * r ^ (m - 2) * (1 - r ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by dsimp [Φ]; ring) |>.congr_deriv ?_
    rw [hline.unique hG_d]
    rw [rpow_eq_rpow_sub_one_mul hD (-(m : ℝ) / 2 - 1),
      show -(m : ℝ) / 2 - 1 - 1 = -(m : ℝ) / 2 - 2 by ring]
    have hr_split : r ^ (m - 1) = r ^ (m - 2) * r := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_add, pow_one]
    have hsin_split : Real.sin t ^ (m - 1) * Real.sin t =
        Real.sin t ^ (m - 2) * (1 - Real.cos t ^ 2) := by
      have hsq : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq t]
      rw [show m - 1 = (m - 2) + 1 by omega, pow_add, pow_one, mul_assoc, ← sq, hsq]
    have h_lhs_simp :
        (m : ℝ) * r ^ (m - 2) * (1 - r ^ 2) *
          (((m : ℝ) - 1) * Real.sin t ^ (m - 2) * Real.cos t *
            ((1 - 2 * r * Real.cos t + r ^ 2) ^ (-(m : ℝ) / 2 - 2) *
              (1 - 2 * r * Real.cos t + r ^ 2)) +
          Real.sin t ^ (m - 1) * (2 * r * Real.sin t * (-(m : ℝ) / 2 - 1) *
            (1 - 2 * r * Real.cos t + r ^ 2) ^ (-(m : ℝ) / 2 - 2))) =
        (m : ℝ) * r ^ (m - 2) * (1 - r ^ 2) *
          (1 - 2 * r * Real.cos t + r ^ 2) ^ (-(m : ℝ) / 2 - 2) *
          (((m : ℝ) - 1) * Real.sin t ^ (m - 2) * Real.cos t * (1 - 2 * r * Real.cos t + r ^ 2) -
            ((m : ℝ) + 2) * r * (Real.sin t ^ (m - 1) * Real.sin t)) := by ring
    rw [h_lhs_simp, hsin_split, hr_split]
    dsimp [A]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv hpar.1
  have hΦ0 : Φ 0 = 0 := by
    have hne : m - 1 ≠ 0 := by omega
    simp [Φ, hne]
  have hΦpi : Φ (Real.pi / 2) =
      (m : ℝ) * r ^ (m - 2) * (1 - r ^ 2) * (1 + r ^ 2) ^ (-(m : ℝ) / 2 - 1) := by simp [Φ]
  have hEq : (fun x : ℝ ↦ x ^ (m - 1) * kalajRawDeriv m x) =
      fun x ↦ 2 * sphereSurfaceConstant m * ∫ t in (0 : ℝ)..(Real.pi / 2), G (x, t) := by
    ext x
    rw [kalajRawDeriv, ← mul_assoc, mul_comm (x ^ (m - 1)), mul_assoc,
      ← intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp [G, A]; ring
  rw [hEq]
  refine (hpar.2.const_mul (2 * sphereSurfaceConstant m)).congr_deriv ?_
  rw [hftc, hΦpi, hΦ0, sub_zero]
  ring

private lemma kalajRawDeriv_eq_kalajProfile {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    kalajRawDeriv m r = kalajProfile m r := by
  let h : ℝ → ℝ := fun s ↦ s ^ (m - 2) * (1 - s ^ 2) * (1 + s ^ 2) ^ (-(m : ℝ) / 2 - 1)
  let g : ℝ → ℝ := fun x ↦ x ^ (m - 1) * kalajRawDeriv m x
  let g' : ℝ → ℝ := fun s ↦ 2 * (m : ℝ) * sphereSurfaceConstant m * h s
  have hg_cont : ContinuousOn g (Icc 0 r) := (Continuous.continuousOn (by fun_prop)).mul
    ((continuous_kalajRawDeriv m).mono fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2, hr.2]⟩)
  have hh_cont : Continuous h := ((continuous_pow _).mul (by fun_prop)).mul
    (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := g) (f' := g')
    hr.1.le hg_cont
    (fun s hs ↦ by
      simpa [g, g', h, mul_assoc] using
        hasDerivAt_mul_kalajRawDeriv hm (r := s) ⟨hs.1, hs.2.trans hr.2⟩)
    ((hh_cont.const_mul _).intervalIntegrable 0 r)
  have hg0 : g 0 = 0 := by
    have hne : m - 1 ≠ 0 := by omega
    simp [g, hne]
  rw [hg0, sub_zero, intervalIntegral.integral_const_mul] at hftc
  have hsub := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (c := r) (f := h)
  rw [mul_zero, mul_one] at hsub
  have hr_pow_eq : r * r ^ (m - 2) = r ^ (m - 1) := by
    rw [show m - 1 = 1 + (m - 2) by omega, pow_add, pow_one]
  let I : ℝ := ∫ u in (0 : ℝ)..1,
    u ^ (m - 2) * (1 - r ^ 2 * u ^ 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1)
  have pull : (∫ u in (0 : ℝ)..1, h (r * u)) = r ^ (m - 2) * I := by
    dsimp [I]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [h]; rw [mul_pow, mul_pow]; ring
  have hg_int : r ^ (m - 1) * kalajRawDeriv m r =
      r ^ (m - 1) * (2 * sphereSurfaceConstant m * ∫ u in (0 : ℝ)..1,
        (m : ℝ) * u ^ (m - 2) * (1 - r ^ 2 * u ^ 2) *
          (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1)) := by
    change g r = _
    have heq : (m : ℝ) * I =
        ∫ u in (0 : ℝ)..1, (m : ℝ) * u ^ (m - 2) * (1 - r ^ 2 * u ^ 2) *
          (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1) := by
      dsimp [I]
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [← hftc, ← hsub, pull, ← heq, ← hr_pow_eq]
    ring
  have hraw : kalajRawDeriv m r = 2 * sphereSurfaceConstant m * ∫ u in (0 : ℝ)..1,
      (m : ℝ) * u ^ (m - 2) * (1 - r ^ 2 * u ^ 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1) :=
    mul_left_cancel₀ (pow_pos hr.1 (m - 1)).ne' hg_int
  let F : ℝ → ℝ := fun u ↦ u ^ (m - 1) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2)
  have hF_deriv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt F (u ^ (m - 2) *
      (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1) * (((m : ℝ) - 1) - r ^ 2 * u ^ 2)) u := by
    intro u _
    have hbase : 0 < 1 + r ^ 2 * u ^ 2 := by positivity
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (m - 1)) (((m : ℝ) - 1) * u ^ (m - 2)) u := by
      have h := hasDerivAt_pow (m - 1) u
      rwa [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
    have harg : HasDerivAt (fun x : ℝ ↦ 1 + r ^ 2 * x ^ 2) (2 * r ^ 2 * u) u :=
      (((hasDerivAt_pow 2 u).const_mul (r ^ 2)).const_add 1).congr_deriv (by ring)
    refine (h1.fun_mul (harg.rpow_const (p := -(m : ℝ) / 2) (Or.inl hbase.ne'))).congr_deriv ?_
    have hu_split : u ^ (m - 1) * u = u ^ (m - 2) * u ^ 2 := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_add, pow_one, mul_assoc, sq]
    rw [rpow_eq_rpow_sub_one_mul hbase (-(m : ℝ) / 2)]
    calc ((m : ℝ) - 1) * u ^ (m - 2) *
          ((1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1) * (1 + r ^ 2 * u ^ 2)) +
          u ^ (m - 1) * (2 * r ^ 2 * u * (-(m : ℝ) / 2) *
            (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1))
        = ((m : ℝ) - 1) * u ^ (m - 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1) *
            (1 + r ^ 2 * u ^ 2) -
          (m : ℝ) * r ^ 2 * (u ^ (m - 1) * u) *
            (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1) := by ring
      _ = _ := by rw [hu_split]; ring
  have hF'_cont : Continuous (fun u : ℝ ↦
      u ^ (m - 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1) * (((m : ℝ) - 1) - r ^ 2 * u ^ 2)) :=
    ((continuous_pow _).mul (Continuous.rpow_const (by fun_prop) fun _ ↦
      Or.inl (by positivity))).mul (by fun_prop)
  have hftc_F := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hF'_cont.intervalIntegrable 0 1)
  have hF0 : F 0 = 0 := by
    have hne : m - 1 ≠ 0 := by omega
    simp [F, hne]
  have hF1 : F 1 = (1 + r ^ 2) ^ (-(m : ℝ) / 2) := by simp [F]
  rw [hF1, hF0, sub_zero] at hftc_F
  have hrem_cont : Continuous (fun u : ℝ ↦ u ^ (m - 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2)) :=
    (continuous_pow _).mul (Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity))
  have hdecomp :
      (∫ u in (0 : ℝ)..1,
          (m : ℝ) * u ^ (m - 2) * (1 - r ^ 2 * u ^ 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1)) =
        (∫ u in (0 : ℝ)..1, 2 * (u ^ (m - 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2 - 1) *
            (((m : ℝ) - 1) - r ^ 2 * u ^ 2))) -
          ∫ u in (0 : ℝ)..1,
            ((m : ℝ) - 2) * (u ^ (m - 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2)) := by
    rw [← intervalIntegral.integral_sub ((hF'_cont.const_mul 2).intervalIntegrable 0 1)
      ((hrem_cont.const_mul _).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [rpow_eq_rpow_sub_one_mul (by positivity : 0 < 1 + r ^ 2 * u ^ 2) (-(m : ℝ) / 2)]
    ring
  rw [hraw, hdecomp, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hftc_F, kalajProfile_def]
  have hpull :
      (1 + r ^ 2) ^ (-(m : ℝ) / 2) *
          ∫ u in (0 : ℝ)..1, u ^ (m - 2) * ((1 + r ^ 2) / (1 + r ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2) =
        ∫ u in (0 : ℝ)..1, u ^ (m - 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have h2 : (0 : ℝ) < 1 + r ^ 2 * u ^ 2 := by positivity
    have hdiv : ((1 + r ^ 2) / (1 + r ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2) =
        (1 + r ^ 2) ^ ((m : ℝ) / 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2) := by
      rw [Real.div_rpow h1.le h2.le, div_eq_mul_inv ((1 + r ^ 2) ^ ((m : ℝ) / 2)),
        ← Real.rpow_neg h2.le, show -((m : ℝ) / 2) = -(m : ℝ) / 2 by ring]
    have hcancel : (1 + r ^ 2) ^ (-(m : ℝ) / 2) * (1 + r ^ 2) ^ ((m : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h1, show -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    rw [hdiv]
    linear_combination (u ^ (m - 2) * (1 + r ^ 2 * u ^ 2) ^ (-(m : ℝ) / 2)) * hcancel
  rw [← hpull]; ring

private lemma harmonicExtremalUpper_half_neg {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    harmonicExtremalUpper m (1 / 2) (-r) = -harmonicExtremalUpper m (1 / 2) r := by
  have hsub :
      (∫ t in (0 : ℝ)..(Real.pi / 2),
          Real.sin t ^ (m - 2) / (1 - 2 * (-r) * Real.cos t + (-r) ^ 2) ^ ((m : ℝ) / 2)) =
        ∫ t in (Real.pi / 2)..Real.pi,
          Real.sin t ^ (m - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((m : ℝ) / 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ Real.sin t ^ (m - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((m : ℝ) / 2))
      Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Real.sin_pi_sub, Real.cos_pi_sub,
      show 1 - 2 * (-r) * Real.cos t + (-r) ^ 2 = 1 - 2 * r * (-Real.cos t) + r ^ 2 by ring]
  have hpi :
      sphereSurfaceConstant m * (1 - r ^ 2) *
        ∫ t in (0 : ℝ)..Real.pi,
          Real.sin t ^ (m - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((m : ℝ) / 2) = 1 := by
    rcases le_total 0 r with hr0 | hr0
    · exact integral_ballPoissonKernel_radial hm hr0 hr.2
    · have hpos := integral_ballPoissonKernel_radial hm (neg_nonneg.mpr hr0) (by linarith [hr.1])
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ Real.sin t ^ (m - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((m : ℝ) / 2))
        Real.pi (a := 0) (b := Real.pi)
      rw [sub_zero, sub_self] at hcomp
      have heq :
          (∫ t in (0 : ℝ)..Real.pi,
              Real.sin t ^ (m - 2) / (1 - 2 * (-r) * Real.cos t + (-r) ^ 2) ^ ((m : ℝ) / 2)) =
            ∫ t in (0 : ℝ)..Real.pi,
              Real.sin t ^ (m - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((m : ℝ) / 2) := by
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [Real.sin_pi_sub, Real.cos_pi_sub,
          show 1 - 2 * (-r) * Real.cos t + (-r) ^ 2 = 1 - 2 * r * (-Real.cos t) + r ^ 2 by ring]
      rw [neg_sq] at hpos heq
      rw [heq] at hpos
      exact hpos
  have hcont : ContinuousOn
      (fun t : ℝ ↦ Real.sin t ^ (m - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((m : ℝ) / 2))
      (Icc 0 Real.pi) :=
    ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add
        continuous_const).continuousOn.rpow_const fun t _ ↦
          Or.inl (radial_denom_pos_of_mem_Ioo hr t).ne')
      fun t _ ↦ (Real.rpow_pos_of_pos (radial_denom_pos_of_mem_Ioo hr t) _).ne'
  have hsplit :
      (∫ t in (0 : ℝ)..(Real.pi / 2),
          Real.sin t ^ (m - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((m : ℝ) / 2)) +
        (∫ t in (Real.pi / 2)..Real.pi,
          Real.sin t ^ (m - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((m : ℝ) / 2)) =
      ∫ t in (0 : ℝ)..Real.pi,
        Real.sin t ^ (m - 2) / (1 - 2 * r * Real.cos t + r ^ 2) ^ ((m : ℝ) / 2) :=
    intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 2)
      ((hcont.mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith [Real.pi_pos]))
      ((hcont.mono (Icc_subset_Icc_left (by linarith [Real.pi_pos]))).intervalIntegrable_of_Icc
        (μ := volume) (by linarith [Real.pi_pos]))
  rw [harmonicExtremalUpper_def, harmonicExtremalUpper_def, realSphericalCapAngle_half hm, hsub]
  simp only [neg_sq]
  rw [← hsplit] at hpi
  linear_combination 2 * hpi

/-- For `2 ≤ m` and `r ∈ (-1, 1)`, `harmonicExtremalUpper m (1 / 2)` is differentiable at `r`
with derivative `kalajProfile m r`. -/
theorem hasDerivAt_harmonicExtremalUpper_half {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (harmonicExtremalUpper m (1 / 2)) (kalajProfile m r) r := by
  have hraw_eq : ∀ x ∈ Ioo (-1 : ℝ) 1, kalajRawDeriv m x = kalajProfile m x := by
    intro x hx
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · have hpos : -x ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.mpr hx_neg, by linarith [hx.1]⟩
      have hd_neg := hasDerivAt_harmonicExtremalUpper_half_raw hm ⟨by linarith [hpos.1], hpos.2⟩
      have hev : harmonicExtremalUpper m (1 / 2) =ᶠ[𝓝 x]
          fun y ↦ -harmonicExtremalUpper m (1 / 2) (-y) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        rw [harmonicExtremalUpper_half_neg hm hy, neg_neg]
      have hd_comp : HasDerivAt (fun y ↦ -harmonicExtremalUpper m (1 / 2) (-y))
          (-(kalajRawDeriv m (-x) * (-1))) x :=
        (hd_neg.comp x (hasDerivAt_neg x)).neg
      have heq_raw := (hd_comp.congr_of_eventuallyEq hev).unique
        (hasDerivAt_harmonicExtremalUpper_half_raw hm hx)
      rw [mul_neg_one, neg_neg] at heq_raw
      rw [← heq_raw, kalajRawDeriv_eq_kalajProfile hm hpos, kalajProfile_neg]
    · have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ioo (-1 : ℝ) 1] 0 := nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ hy ↦ ⟨by linarith [hy.1], hy.2⟩)
      have hlim1 := ((continuous_kalajRawDeriv m).continuousWithinAt
        (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)).tendsto.mono_left hnhds
      have hlim2 := (continuous_kalajProfile m).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      exact tendsto_nhds_unique hlim1 (hlim2.congr'
        (eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one)
          fun y hy ↦ (kalajRawDeriv_eq_kalajProfile hm hy).symm))
    · exact kalajRawDeriv_eq_kalajProfile hm ⟨hx_pos, hx.2⟩
  rw [← hraw_eq r hr]
  exact hasDerivAt_harmonicExtremalUpper_half_raw hm hr

/-- `kalajProfile m 1` equals `burgethConstant m 0` for `2 ≤ m`. -/
theorem kalajProfile_one_eq_burgethConstant_zero {m : ℕ} (hm : 2 ≤ m) :
    kalajProfile m 1 = burgethConstant m 0 := by
  have hc : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hcont := continuousOn_harmonicExtremalUpperCl hm hc
  have hdiff : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (harmonicExtremalUpperCl m (1 / 2)) (kalajProfile m r) r := fun r hr ↦ by
    have hev : harmonicExtremalUpperCl m (1 / 2) =ᶠ[𝓝 r] harmonicExtremalUpper m (1 / 2) := by
      filter_upwards [Iio_mem_nhds hr.2] with x hx
      exact harmonicExtremalUpperCl_of_lt hx
    exact (hasDerivAt_harmonicExtremalUpper_half hm ⟨by linarith [hr.1], hr.2⟩)
      |>.congr_of_eventuallyEq hev
  have hslope : ∀ r ∈ Ico (0 : ℝ) 1, ∃ ξ ∈ Ioo r 1,
      (1 - harmonicExtremalUpper m (1 / 2) r) / (1 - r) = kalajProfile m ξ := by
    intro r hr
    obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (harmonicExtremalUpperCl m (1 / 2))
      (kalajProfile m) hr.2 (hcont.mono (Icc_subset_Icc_left hr.1))
      (fun x hx ↦ hdiff x ⟨lt_of_le_of_lt hr.1 hx.1, hx.2⟩)
    rw [harmonicExtremalUpperCl_one, harmonicExtremalUpperCl_of_lt hr.2] at hmv
    exact ⟨ξ, hξ, hmv.symm⟩
  choose ξ hξ_mem hξ_eq using hslope
  let ξ' : ℝ → ℝ := fun r ↦ if hr : r ∈ Ico (0 : ℝ) 1 then ξ r hr else 1
  have hξ_lim : Tendsto ξ' (𝓝[<] 1) (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (1 - ε) < 1 by simp [hε])] with r hr
    have hr_ico : r ∈ Ico (0 : ℝ) 1 := ⟨(le_max_left 0 _).trans hr.1.le, hr.2⟩
    have hξr := hξ_mem r hr_ico
    have hξ_eq' : ξ' r = ξ r hr_ico := dite_eq_left hr_ico
    rw [Real.dist_eq, hξ_eq', abs_of_neg (sub_neg.mpr hξr.2)]
    linarith [le_max_right 0 (1 - ε), hr.1, hξr.1]
  have hlim1 : Tendsto (fun r ↦ (1 - harmonicExtremalUpper m (1 / 2) r) / (1 - r)) (𝓝[<] 1)
      (𝓝 (burgethConstant m 0)) := by
    simpa [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num] using
      tendsto_one_sub_harmonicExtremalUpper_div hm hc
  have hlim2 : Tendsto (fun r ↦ kalajProfile m (ξ' r)) (𝓝[<] 1) (𝓝 (kalajProfile m 1)) :=
    (continuous_kalajProfile m).continuousAt.tendsto.comp hξ_lim
  have heq : (fun r ↦ (1 - harmonicExtremalUpper m (1 / 2) r) / (1 - r)) =ᶠ[𝓝[<] 1]
      (fun r ↦ kalajProfile m (ξ' r)) := by
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    rw [show ξ' r = ξ r hr from dite_eq_left hr]
    exact hξ_eq r hr
  exact tendsto_nhds_unique hlim2 (hlim1.congr' heq)

/-- **Lemma 2.11 (differentiability on `[0, 1]`)**: for `2 ≤ m` and `r ∈ [0, 1]`,
`harmonicExtremalUpperCl m (1 / 2)` has within-`[0, 1]` derivative `kalajProfile m r`. -/
theorem hasDerivWithinAt_harmonicExtremalUpperCl_Icc {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (harmonicExtremalUpperCl m (1 / 2)) (kalajProfile m r) (Icc (0 : ℝ) 1) r := by
  rcases eq_or_lt_of_le hr.2 with rfl | hr1
  · rw [kalajProfile_one_eq_burgethConstant_zero hm]
    simpa [show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num] using
      hasDerivWithinAt_harmonicExtremalUpperCl_one hm (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  · have hev : harmonicExtremalUpperCl m (1 / 2) =ᶠ[𝓝[Icc (0 : ℝ) 1] r]
        harmonicExtremalUpper m (1 / 2) := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr1)] with x hx
      exact harmonicExtremalUpperCl_of_lt hx
    exact (hasDerivAt_harmonicExtremalUpper_half hm
      ⟨by linarith [hr.1], hr1⟩).hasDerivWithinAt.congr_of_eventuallyEq hev
      (harmonicExtremalUpperCl_of_lt hr1)

end KalajProfile

/-! ### 2. Identification `D_m(0) = C_m`, Positivity, and Monotonicity (`\label{Kalaj2016}`) -/

section KalajConstant

private lemma ascPochhammer_eval_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    0 ≤ (ascPochhammer ℝ n).eval a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_nonneg ih (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma ascPochhammer_eval_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ) :
    (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact mul_le_mul ih (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (ascPochhammer_eval_nonneg (ha.trans hab) n)

private lemma ordinaryHypergeometricCoefficient_le_bound {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ‖ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 ((3 + (m : ℝ)) / 2) n‖ ≤
      3 * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3)) / 2 := by
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have h52 : (5 / 2 : ℝ) ≤ (3 + (m : ℝ)) / 2 := by linarith
  have hpoch52_pos : 0 < (ascPochhammer ℝ n).eval (5 / 2 : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)
  have hpoch52_le := ascPochhammer_eval_mono (by norm_num) h52 n
  have hc_pos := lt_of_lt_of_le hpoch52_pos hpoch52_le
  have h12_nn := ascPochhammer_eval_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n
  have hfac_ne : ((Nat.factorial n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcoeff_eq : ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 ((3 + (m : ℝ)) / 2) n =
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (ascPochhammer ℝ n).eval ((3 + (m : ℝ)) / 2) := by
    rw [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
    field_simp [hfac_ne, hc_pos.ne']
  have hstep1 : (ascPochhammer ℝ (n + 2)).eval (1 / 2 : ℝ) =
      (3 / 4 : ℝ) * (ascPochhammer ℝ n).eval (5 / 2 : ℝ) := by
    have h1 := congrArg (Polynomial.eval (1 / 2 : ℝ)) (ascPochhammer_succ_left (S := ℝ) (n + 1))
    have h2 := congrArg (Polynomial.eval (3 / 2 : ℝ)) (ascPochhammer_succ_left (S := ℝ) n)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_one] at h1 h2
    rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h1
    rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at h2
    rw [show n + 2 = n + 1 + 1 by rfl, h1, h2]; ring
  have hstep2 : (ascPochhammer ℝ (n + 2)).eval (1 / 2 : ℝ) =
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) := by
    rw [show n + 2 = (n + 1) + 1 by rfl, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast; ring
  have hratio_eq : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) /
      (ascPochhammer ℝ n).eval (5 / 2 : ℝ) = 3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) := by
    have hd1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    have hd2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hpoch52_pos.ne', hd1, hd2]
    nlinarith [hstep1.symm.trans hstep2]
  have hle : ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 ((3 + (m : ℝ)) / 2) n ≤
      3 / ((2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 3)) := by
    rw [hcoeff_eq, ← hratio_eq]
    exact div_le_div_of_nonneg_left h12_nn hpoch52_pos hpoch52_le
  have hnn : 0 ≤ ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 ((3 + (m : ℝ)) / 2) n := by
    rw [hcoeff_eq]; exact div_nonneg h12_nn hc_pos.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  refine hle.trans_eq ?_
  have hd1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hd2 : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
  field_simp [hd1, hd2]; ring

private lemma summable_odd_recip_diff :
    Summable (fun n : ℕ ↦ 3 * (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3)) / 2) := by
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3)) =
      1 - 1 / (2 * (N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos |>.atTop_add tendsto_const_nhds)
  have hlim0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 1 / (2 * (N : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hlim : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, (1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3))) atTop (𝓝 1) :=
    hlim0.congr fun N ↦ (hsum N).symm
  have hnonneg : ∀ n : ℕ, 0 ≤ 1 / (2 * (n : ℝ) + 1) - 1 / (2 * (n : ℝ) + 3) := fun n ↦ by
    rw [sub_nonneg, one_div_le_one_div (by positivity) (by positivity)]; linarith
  exact (((hasSum_iff_tendsto_nat_of_nonneg hnonneg 1).mpr hlim).summable.mul_left 3).div_const 2

private lemma ordinaryHypergeometric_at_neg_one_eq_integral {m : ℕ} (hm : 2 ≤ m) :
    ordinaryHypergeometric (1 / 2 : ℝ) 1 ((3 + (m : ℝ)) / 2) (-1 : ℝ) =
      ((m : ℝ) + 1) / 2 *
        ∫ s in (0 : ℝ)..1, s ^ (((m : ℝ) - 1) / 2) * (2 - s) ^ (-(1 / 2 : ℝ)) := by
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  let c : ℝ := (3 + (m : ℝ)) / 2
  let f : ℕ → ℝ → ℝ := fun n x ↦ ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 c n * x ^ n
  have hcont_lhs : ContinuousOn (ordinaryHypergeometric (1 / 2 : ℝ) 1 c) (Icc (-1 : ℝ) 0) := by
    have htsum : ordinaryHypergeometric (1 / 2 : ℝ) 1 c = fun x ↦ ∑' n : ℕ, f n x := by
      ext x
      rw [ordinaryHypergeometric_eq_tsum]
      refine tsum_congr fun n ↦ ?_
      simp [f, ordinaryHypergeometricCoefficient, div_eq_mul_inv]
    rw [htsum]
    refine continuousOn_tsum (fun n ↦ Continuous.continuousOn (by fun_prop))
      summable_odd_recip_diff fun n x hx ↦ ?_
    dsimp [f]
    rw [abs_mul, abs_pow]
    have hpow_le : |x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg x) (abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩)
    calc |ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 c n| * |x| ^ n
        ≤ |ordinaryHypergeometricCoefficient (1 / 2 : ℝ) 1 c n| * 1 := by gcongr
      _ ≤ _ := by
        simpa [Real.norm_eq_abs, mul_one, c] using ordinaryHypergeometricCoefficient_le_bound hm n
  let G : ℝ → ℝ → ℝ := fun x t ↦ (1 - t) ^ (((m : ℝ) - 1) / 2) * (1 - x * t) ^ (-(1 / 2 : ℝ))
  have hcont_rhs : ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..1, G x t) (Icc (-1 : ℝ) 0) := by
    intro x₀ hx₀
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (μ := volume)
      (s := Icc (-1 : ℝ) 0) (x₀ := x₀) (bound := fun _ ↦ (1 : ℝ)) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have h1 : Continuous (fun t : ℝ ↦ (1 - t) ^ (((m : ℝ) - 1) / 2)) :=
        (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
      have h2 : ContinuousOn (fun t : ℝ ↦ (1 - x * t) ^ (-(1 / 2 : ℝ))) (Icc 0 1) :=
        ContinuousOn.rpow_const (f := fun t ↦ 1 - x * t) (by fun_prop)
          fun t ht ↦ Or.inl (by nlinarith [hx.2, ht.1])
      exact ((h1.continuousOn.mul h2).mono
        (by rw [← uIcc_of_le zero_le_one]; exact uIoc_subset_uIcc)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with x hx
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      have hxt : 1 ≤ 1 - x * t := by nlinarith [hx.2, ht.1]
      have hpow1 := Real.rpow_le_one h1t (by linarith [ht.1]) (by linarith : 0 ≤ ((m : ℝ) - 1) / 2)
      have hpow2 := Real.rpow_le_one_of_one_le_of_nonpos hxt (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have hnn := mul_nonneg (Real.rpow_nonneg h1t (((m : ℝ) - 1) / 2))
        (Real.rpow_nonneg (by linarith : 0 ≤ 1 - x * t) (-(1 / 2 : ℝ)))
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg (by linarith) _) zero_le_one).trans_eq
        (mul_one 1)
    · refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le zero_le_one] at ht
      have h1xt : 0 < 1 - x₀ * t := by nlinarith [hx₀.2, ht.1]
      exact ContinuousWithinAt.mul continuousWithinAt_const
        ((continuous_const.sub (continuous_id.mul continuous_const)).continuousWithinAt.rpow_const
          (Or.inl h1xt.ne'))
  have hEq : EqOn (ordinaryHypergeometric (1 / 2 : ℝ) 1 c)
      (fun x ↦ (((m : ℝ) + 1) / 2) * ∫ t in (0 : ℝ)..1, G x t) (Ioo (-1 : ℝ) 0) := by
    intro x hx
    rw [ordinaryHypergeometric_symm,
      Real.ordinaryHypergeometric_eq_euler_integral (1 / 2 : ℝ) zero_lt_one (by dsimp [c]; linarith)
        (abs_lt.mpr ⟨hx.1, by linarith [hx.2]⟩)]
    have hGc : Real.Gamma c = (c - 1) * Real.Gamma (c - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one (by dsimp [c]; linarith : c - 1 ≠ 0)
    have hgam : Real.Gamma c / (Real.Gamma 1 * Real.Gamma (c - 1)) = ((m : ℝ) + 1) / 2 := by
      rw [Real.Gamma_one, one_mul, hGc,
        mul_div_cancel_right₀ _ (Real.Gamma_pos_of_pos (by dsimp [c]; linarith)).ne']
      dsimp [c]; ring
    rw [hgam]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [G, show c - 1 - 1 = ((m : ℝ) - 1) / 2 by dsimp [c]; ring]
  have hnhds : 𝓝[>] (-1 : ℝ) ≤ 𝓝[Icc (-1 : ℝ) 0] (-1 : ℝ) := nhdsWithin_le_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)) fun _ hy ↦ ⟨hy.1.le, hy.2.le⟩)
  have hlim1 := (hcont_lhs.continuousWithinAt ⟨le_rfl, by norm_num⟩).tendsto.mono_left hnhds
  have hlim2 := ((hcont_rhs.continuousWithinAt ⟨le_rfl, by norm_num⟩).const_mul
    (((m : ℝ) + 1) / 2)).tendsto.mono_left hnhds
  have hat1 := tendsto_nhds_unique hlim1 (hlim2.congr'
    (eventuallyEq_of_mem (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 0)) hEq).symm)
  rw [hat1]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ s ^ (((m : ℝ) - 1) / 2) * (2 - s) ^ (-(1 / 2 : ℝ))) 1 (a := 0) (b := 1)
  rw [sub_zero, sub_self] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [G, neg_one_mul, sub_neg_eq_add, show 2 - (1 - t) = 1 + t by ring]

private lemma kalajProfile_one_eq_ibp {m : ℕ} (hm : 2 ≤ m) :
    kalajProfile m 1 =
      (2 * (m : ℝ) * sphereSurfaceConstant m * (2 : ℝ) ^ (-(m : ℝ) / 2) /
          (((m : ℝ) - 1) * ((m : ℝ) + 1))) *
        (1 + (m : ℝ) - ((m : ℝ) - 2) *
          ordinaryHypergeometric (1 / 2 : ℝ) 1 ((3 + (m : ℝ)) / 2) (-1 : ℝ)) := by
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  let J : ℝ := ∫ u in (0 : ℝ)..1, u ^ m * (1 + u ^ 2) ^ (-(m : ℝ) / 2 - 1)
  have hsubst :
      ∫ s in (0 : ℝ)..1, s ^ (((m : ℝ) - 1) / 2) * (2 - s) ^ (-(1 / 2 : ℝ)) =
        (2 : ℝ) ^ ((m : ℝ) / 2 + 1) * J := by
    let φ : ℝ → ℝ := fun u ↦ 2 * u ^ 2 / (1 + u ^ 2)
    let φ' : ℝ → ℝ := fun u ↦ 4 * u / (1 + u ^ 2) ^ 2
    let g : ℝ → ℝ := fun s ↦ s ^ (((m : ℝ) - 1) / 2) * (2 - s) ^ (-(1 / 2 : ℝ))
    have hφ : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' u) u := fun u _ ↦ by
      have hden : 1 + u ^ 2 ≠ 0 := by positivity
      have hnum : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2) (4 * u) u :=
        ((hasDerivAt_pow 2 u).const_mul 2).congr_deriv (by ring)
      have hden_d : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u :=
        ((hasDerivAt_pow 2 u).const_add 1).congr_deriv (by ring)
      refine (hnum.fun_div hden_d hden).congr_deriv ?_
      dsimp [φ']; field_simp [hden]; ring
    have hφ' : ContinuousOn φ' (uIcc (0 : ℝ) 1) :=
      ContinuousOn.div (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop)) fun _ _ ↦ by positivity
    have hg : ContinuousOn g (φ '' uIcc 0 1) := by
      refine ContinuousOn.mono ?_ ?_ (s := Icc 0 1)
      · exact (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn.mul
          ((continuous_const.sub continuous_id).continuousOn.rpow_const fun s hs ↦
            Or.inl (by dsimp at *; linarith [hs.2]))
      · rintro _ ⟨u, hu, rfl⟩
        rw [uIcc_of_le zero_le_one] at hu
        exact ⟨div_nonneg (by positivity) (by positivity),
          (div_le_one (by positivity)).mpr (by nlinarith [hu.1, hu.2])⟩
    have hc := intervalIntegral.integral_comp_mul_deriv' hφ hφ' hg
    rw [show φ 0 = 0 by simp [φ], show φ 1 = 1 by norm_num [φ]] at hc
    rw [← hc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le zero_le_one] at hu
    have hden_pos : 0 < 1 + u ^ 2 := by positivity
    have h2_sub : 2 - φ u = 2 / (1 + u ^ 2) := by
      dsimp [φ]; field_simp [hden_pos.ne']; ring
    have hu2_pow : (u ^ 2) ^ (((m : ℝ) - 1) / 2) = u ^ (m - 1) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu.1,
        show ((2 : ℕ) : ℝ) * (((m : ℝ) - 1) / 2) = ((m - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring,
        Real.rpow_natCast]
    have hden_neg : ((1 + u ^ 2) ^ (((m : ℝ) - 1) / 2))⁻¹ =
        (1 + u ^ 2) ^ (-(((m : ℝ) - 1) / 2)) := (Real.rpow_neg hden_pos.le _).symm
    have hu_pow : (2 * u ^ 2 / (1 + u ^ 2)) ^ (((m : ℝ) - 1) / 2) =
        (2 : ℝ) ^ (((m : ℝ) - 1) / 2) * u ^ (m - 1) * (1 + u ^ 2) ^ (-(((m : ℝ) - 1) / 2)) := by
      rw [Real.div_rpow (by positivity) hden_pos.le, Real.mul_rpow (by norm_num) (sq_nonneg u),
        hu2_pow, div_eq_mul_inv, hden_neg]
    have h2_pow : (2 / (1 + u ^ 2)) ^ (-(1 / 2 : ℝ)) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + u ^ 2) ^ (1 / 2 : ℝ) := by
      have hinv2 : ((1 + u ^ 2) ^ (-(1 / 2 : ℝ)))⁻¹ = (1 + u ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_neg hden_pos.le, neg_neg]
      rw [Real.div_rpow (by norm_num) hden_pos.le, div_eq_mul_inv, hinv2]
    have h4u : 4 * u / (1 + u ^ 2) ^ 2 = 4 * u * (1 + u ^ 2) ^ (-2 : ℝ) := by
      have hden_inv : ((1 + u ^ 2) ^ 2)⁻¹ = (1 + u ^ 2) ^ (-2 : ℝ) := by
        rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hden_pos.le,
          Real.rpow_natCast]
      rw [div_eq_mul_inv, hden_inv]
    have hcomb2 : (2 : ℝ) ^ (((m : ℝ) - 1) / 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 4 =
        (2 : ℝ) ^ ((m : ℝ) / 2 + 1) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add two_pos,
        ← Real.rpow_add two_pos]
      congr 1; ring
    have hcombd : (1 + u ^ 2) ^ (-(((m : ℝ) - 1) / 2)) * (1 + u ^ 2) ^ (1 / 2 : ℝ) *
        (1 + u ^ 2) ^ (-2 : ℝ) = (1 + u ^ 2) ^ (-(m : ℝ) / 2 - 1) := by
      rw [← Real.rpow_add hden_pos, ← Real.rpow_add hden_pos]; congr 1; ring
    have hcombu : u ^ (m - 1) * u = u ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_add, pow_one]
    dsimp [g, φ, φ']
    rw [h2_sub, hu_pow, h2_pow, h4u]
    calc (2 : ℝ) ^ (((m : ℝ) - 1) / 2) * u ^ (m - 1) * (1 + u ^ 2) ^ (-(((m : ℝ) - 1) / 2)) *
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 + u ^ 2) ^ (1 / 2 : ℝ)) *
          (4 * u * (1 + u ^ 2) ^ (-2 : ℝ))
        = ((2 : ℝ) ^ (((m : ℝ) - 1) / 2) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) * 4) *
            (u ^ (m - 1) * u) *
            ((1 + u ^ 2) ^ (-(((m : ℝ) - 1) / 2)) * (1 + u ^ 2) ^ (1 / 2 : ℝ) *
              (1 + u ^ 2) ^ (-2 : ℝ)) := by ring
      _ = _ := by rw [hcomb2, hcombu, hcombd]; ring
  have h2F1_J : ordinaryHypergeometric (1 / 2 : ℝ) 1 ((3 + (m : ℝ)) / 2) (-1 : ℝ) =
      ((m : ℝ) + 1) * (2 : ℝ) ^ ((m : ℝ) / 2) * J := by
    rw [ordinaryHypergeometric_at_neg_one_eq_integral hm, hsubst,
      show (2 : ℝ) ^ ((m : ℝ) / 2 + 1) = 2 * (2 : ℝ) ^ ((m : ℝ) / 2) by
        rw [Real.rpow_add two_pos, Real.rpow_one]; ring]
    ring
  let p : ℝ → ℝ := fun u ↦ u ^ (m - 1) / ((m : ℝ) - 1)
  let p' : ℝ → ℝ := fun u ↦ u ^ (m - 2)
  let q : ℝ → ℝ := fun u ↦ (1 + u ^ 2) ^ (-(m : ℝ) / 2)
  let q' : ℝ → ℝ := fun u ↦ -(m : ℝ) * u * (1 + u ^ 2) ^ (-(m : ℝ) / 2 - 1)
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hp_deriv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt p (p' u) u := fun u _ ↦ by
    have hd := (hasDerivAt_pow (m - 1) u).div_const ((m : ℝ) - 1)
    rw [show m - 1 - 1 = m - 2 by omega, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at hd
    exact hd.congr_deriv (by dsimp [p']; field_simp [hm1_ne])
  have hq_deriv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt q (q' u) u := fun u _ ↦
    (((hasDerivAt_pow 2 u).const_add 1).rpow_const (p := -(m : ℝ) / 2)
      (Or.inl (by positivity))).congr_deriv (by dsimp [q']; ring)
  have hp'_cont : Continuous p' := continuous_pow _
  have hq_cont : Continuous q := Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  have hq'_cont : Continuous q' :=
    (continuous_const.mul continuous_id).mul (Continuous.rpow_const (by fun_prop) fun _ ↦
      Or.inl (by positivity))
  have hp_cont : Continuous p := (continuous_pow _).div_const _
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hp_deriv hq_deriv
    (hp'_cont.intervalIntegrable 0 1) (hq'_cont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (f := fun x ↦ p' x * q x) (g := fun x ↦ p x * q' x)
    ((hp'_cont.mul hq_cont).intervalIntegrable 0 1)
    ((hp_cont.mul hq'_cont).intervalIntegrable 0 1)] at hibp
  have hrhs : (∫ u in (0 : ℝ)..1, p u * q' u) = -(((m : ℝ) / ((m : ℝ) - 1)) * J) := by
    dsimp [J, p, q']
    rw [← neg_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hu : u ^ (m - 1) * u = u ^ m := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_add, pow_one]
    calc u ^ (m - 1) / ((m : ℝ) - 1) * (-(m : ℝ) * u * (1 + u ^ 2) ^ (-(m : ℝ) / 2 - 1))
        = -((m : ℝ) / ((m : ℝ) - 1)) * ((u ^ (m - 1) * u) *
            (1 + u ^ 2) ^ (-(m : ℝ) / 2 - 1)) := by ring
      _ = _ := by rw [hu]
  have hp0 : p 0 = 0 := by
    have hne : m - 1 ≠ 0 := by omega
    simp [p, hne]
  have hibp_eq :
      (∫ u in (0 : ℝ)..1, u ^ (m - 2) * (1 + u ^ 2) ^ (-(m : ℝ) / 2)) =
        ((m : ℝ) - 1)⁻¹ * (2 : ℝ) ^ (-(m : ℝ) / 2) + ((m : ℝ) / ((m : ℝ) - 1)) * J := by
    have hp1 : p 1 = ((m : ℝ) - 1)⁻¹ := by simp [p]
    have hq1 : q 1 = (2 : ℝ) ^ (-(m : ℝ) / 2) := by norm_num [q]
    rw [hrhs, hp0, zero_mul, sub_zero, hp1, hq1] at hibp
    dsimp [p', q] at hibp
    linarith [hibp]
  have hV1 : kalajProfile m 1 =
      4 * sphereSurfaceConstant m * (2 : ℝ) ^ (-(m : ℝ) / 2) -
        2 * ((m : ℝ) - 2) * sphereSurfaceConstant m *
          ∫ u in (0 : ℝ)..1, u ^ (m - 2) * (1 + u ^ 2) ^ (-(m : ℝ) / 2) := by
    rw [kalajProfile_def, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]
    have hpull :
        (2 : ℝ) ^ (-(m : ℝ) / 2) *
            ∫ u in (0 : ℝ)..1, u ^ (m - 2) * (2 / (1 + 1 ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2) =
          ∫ u in (0 : ℝ)..1, u ^ (m - 2) * (1 + u ^ 2) ^ (-(m : ℝ) / 2) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have h2 : (0 : ℝ) < 1 + u ^ 2 := by positivity
      have hdiv : (2 / (1 + u ^ 2)) ^ ((m : ℝ) / 2) =
          (2 : ℝ) ^ ((m : ℝ) / 2) * (1 + u ^ 2) ^ (-(m : ℝ) / 2) := by
        rw [Real.div_rpow (by norm_num) h2.le, div_eq_mul_inv ((2 : ℝ) ^ ((m : ℝ) / 2)),
          ← Real.rpow_neg h2.le, show -((m : ℝ) / 2) = -(m : ℝ) / 2 by ring]
      have hcancel : (2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add two_pos, show -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      rw [one_pow, one_mul, hdiv]
      linear_combination (u ^ (m - 2) * (1 + u ^ 2) ^ (-(m : ℝ) / 2)) * hcancel
    linear_combination (-(2 * ((m : ℝ) - 2) * sphereSurfaceConstant m)) * hpull
  have hm1p : (m : ℝ) + 1 ≠ 0 := by positivity
  have hJ_val : J = ((m : ℝ) + 1)⁻¹ * (2 : ℝ) ^ (-(m : ℝ) / 2) *
      ordinaryHypergeometric (1 / 2 : ℝ) 1 ((3 + (m : ℝ)) / 2) (-1 : ℝ) := by
    rw [h2F1_J]
    have hcancel : (2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add two_pos, show -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 by ring, Real.rpow_zero]
    calc J = ((m : ℝ) + 1)⁻¹ * ((m : ℝ) + 1) *
          ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ ((m : ℝ) / 2)) * J := by
          rw [inv_mul_cancel₀ hm1p, hcancel, mul_one, one_mul]
      _ = _ := by ring
  rw [hV1, hibp_eq, hJ_val]
  field_simp [hm1_ne, hm1p]
  ring

/-- `kalajProfile m 1` equals `kalajConstant m` for `2 ≤ m`. -/
theorem kalajProfile_one_eq_kalajConstant {m : ℕ} (hm : 2 ≤ m) :
    kalajProfile m 1 = kalajConstant m := by
  rw [kalajProfile_one_eq_ibp hm, kalajConstant_def]
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hG_m1 : Real.Gamma (((m : ℝ) - 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG_p1 : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG_p3 : Real.Gamma (((m : ℝ) + 3) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hstep1 : Real.Gamma (((m : ℝ) + 1) / 2) =
      (((m : ℝ) - 1) / 2) * Real.Gamma (((m : ℝ) - 1) / 2) := by
    simpa [show (((m : ℝ) - 1) / 2) + 1 = ((m : ℝ) + 1) / 2 by ring] using
      Real.Gamma_add_one (show (((m : ℝ) - 1) / 2) ≠ 0 by linarith)
  have hstep2 : Real.Gamma (((m : ℝ) + 3) / 2) =
      (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 1) / 2) := by
    simpa [show (((m : ℝ) + 1) / 2) + 1 = ((m : ℝ) + 3) / 2 by ring] using
      Real.Gamma_add_one (show (((m : ℝ) + 1) / 2) ≠ 0 by linarith)
  have hdup := Real.Gamma_mul_Gamma_add_half ((m : ℝ) / 2)
  rw [show (m : ℝ) / 2 + 1 / 2 = ((m : ℝ) + 1) / 2 by ring,
    show 2 * ((m : ℝ) / 2) = (m : ℝ) by ring] at hdup
  have hG_nat : Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
    have h := Real.Gamma_nat_eq_factorial (m - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_add_cancel] at h
  have hfac : (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
    have : m * (m - 1).factorial = m.factorial := by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, Nat.factorial_succ]
      rw [show (m - 1) + 1 = m by omega]
    exact_mod_cast this
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hm1p : (m : ℝ) + 1 ≠ 0 := by linarith
  have h2_3m : (2 : ℝ) ^ (3 * (m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hpow2 : (2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (1 - (m : ℝ)) * (2 : ℝ) ^ (3 * (m : ℝ) / 2) =
      2 := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos,
      show -(m : ℝ) / 2 + (1 - (m : ℝ)) + 3 * (m : ℝ) / 2 = 1 by ring, Real.rpow_one]
  have hstep1' : Real.Gamma (((m : ℝ) - 1) / 2) * ((m : ℝ) - 1) =
      2 * Real.Gamma (((m : ℝ) + 1) / 2) := by linarith [hstep1]
  have hstep2' : 2 * Real.Gamma (((m : ℝ) + 3) / 2) =
      ((m : ℝ) + 1) * Real.Gamma (((m : ℝ) + 1) / 2) := by linarith [hstep2]
  have hG_prod : Real.Gamma (((m : ℝ) - 1) / 2) * (((m : ℝ) - 1) * ((m : ℝ) + 1)) *
      Real.Gamma (((m : ℝ) + 1) / 2) =
      4 * Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 3) / 2) := by
    calc Real.Gamma (((m : ℝ) - 1) / 2) * (((m : ℝ) - 1) * ((m : ℝ) + 1)) *
          Real.Gamma (((m : ℝ) + 1) / 2)
        = (Real.Gamma (((m : ℝ) - 1) / 2) * ((m : ℝ) - 1)) *
            (((m : ℝ) + 1) * Real.Gamma (((m : ℝ) + 1) / 2)) := by ring
      _ = (2 * Real.Gamma (((m : ℝ) + 1) / 2)) * (2 * Real.Gamma (((m : ℝ) + 3) / 2)) := by
            rw [hstep1', hstep2']
      _ = _ := by ring
  have hcoeff :
      2 * (m : ℝ) * sphereSurfaceConstant m * (2 : ℝ) ^ (-(m : ℝ) / 2) /
          (((m : ℝ) - 1) * ((m : ℝ) + 1)) =
        (m.factorial : ℝ) /
          ((2 : ℝ) ^ (3 * (m : ℝ) / 2) *
            Real.Gamma ((1 + (m : ℝ)) / 2) * Real.Gamma ((3 + (m : ℝ)) / 2)) := by
    rw [sphereSurfaceConstant_def,
      show (1 + (m : ℝ)) / 2 = ((m : ℝ) + 1) / 2 by ring,
      show (3 + (m : ℝ)) / 2 = ((m : ℝ) + 3) / 2 by ring]
    have hnum_eq :
        2 * (m : ℝ) * ((Real.sqrt Real.pi)⁻¹ *
            (Real.Gamma ((m : ℝ) / 2) / Real.Gamma (((m : ℝ) - 1) / 2))) *
          (2 : ℝ) ^ (-(m : ℝ) / 2) / (((m : ℝ) - 1) * ((m : ℝ) + 1)) *
          ((2 : ℝ) ^ (3 * (m : ℝ) / 2) *
            Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 3) / 2)) =
          (m.factorial : ℝ) := by
      have hG_half_m1 : Real.Gamma ((m : ℝ) / 2) =
          ((m - 1).factorial : ℝ) * (2 : ℝ) ^ (1 - (m : ℝ)) * Real.sqrt Real.pi /
            Real.Gamma (((m : ℝ) + 1) / 2) := by
        rw [← hG_nat, ← hdup, mul_div_cancel_right₀ _ hG_p1]
      have hdiv_step :
          Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) - 1) / 2) =
            ((m : ℝ) - 1) / 2 := by
        rw [hstep1, mul_div_cancel_right₀ _ hG_m1]
      calc 2 * (m : ℝ) * ((Real.sqrt Real.pi)⁻¹ *
              (Real.Gamma ((m : ℝ) / 2) / Real.Gamma (((m : ℝ) - 1) / 2))) *
            (2 : ℝ) ^ (-(m : ℝ) / 2) / (((m : ℝ) - 1) * ((m : ℝ) + 1)) *
            ((2 : ℝ) ^ (3 * (m : ℝ) / 2) *
              Real.Gamma (((m : ℝ) + 1) / 2) * Real.Gamma (((m : ℝ) + 3) / 2))
          = 2 * (m : ℝ) * (Real.sqrt Real.pi)⁻¹ *
              (Real.Gamma ((m : ℝ) / 2) * Real.Gamma (((m : ℝ) + 1) / 2)) *
              (Real.Gamma (((m : ℝ) + 3) / 2) / Real.Gamma (((m : ℝ) - 1) / 2)) *
              ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (3 * (m : ℝ) / 2)) /
              (((m : ℝ) - 1) * ((m : ℝ) + 1)) := by
            field_simp [hpi, hG_m1, hm1_ne, hm1p]
        _ = 2 * (m : ℝ) * (Real.sqrt Real.pi)⁻¹ *
              (((m - 1).factorial : ℝ) * (2 : ℝ) ^ (1 - (m : ℝ)) * Real.sqrt Real.pi) *
              (((m : ℝ) - 1) * ((m : ℝ) + 1) / 4) *
              ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (3 * (m : ℝ) / 2)) /
              (((m : ℝ) - 1) * ((m : ℝ) + 1)) := by
            rw [hdup, hG_nat, show Real.Gamma (((m : ℝ) + 3) / 2) /
                Real.Gamma (((m : ℝ) - 1) / 2) = ((m : ℝ) - 1) * ((m : ℝ) + 1) / 4 by
              rw [hstep2, hstep1]; field_simp [hG_m1]; ring]
        _ = (m : ℝ) * ((m - 1).factorial : ℝ) * ((Real.sqrt Real.pi)⁻¹ * Real.sqrt Real.pi) *
              ((2 : ℝ) ^ (-(m : ℝ) / 2) * (2 : ℝ) ^ (1 - (m : ℝ)) * (2 : ℝ) ^ (3 * (m : ℝ) / 2)) /
              2 := by
            field_simp [hm1_ne, hm1p]; ring
        _ = (m.factorial : ℝ) := by
            rw [hfac, inv_mul_cancel₀ hpi, hpow2]; ring
    rw [eq_div_iff (by positivity)]
    exact hnum_eq
  rw [hcoeff]
  ring

/-- **Burgeth–Kalaj identification**: for `2 ≤ m`, `burgethConstant m 0 = kalajConstant m`. -/
theorem burgethConstant_zero_eq_kalajConstant {m : ℕ} (hm : 2 ≤ m) :
    burgethConstant m 0 = kalajConstant m :=
  (kalajProfile_one_eq_burgethConstant_zero hm).symm.trans (kalajProfile_one_eq_kalajConstant hm)

/-- **Positivity of Kalaj's constant**: for `2 ≤ m`, `0 < kalajConstant m`. -/
theorem kalajConstant_pos {m : ℕ} (hm : 2 ≤ m) : 0 < kalajConstant m := by
  rw [← burgethConstant_zero_eq_kalajConstant hm]
  exact burgethConstant_pos hm (by norm_num)

private noncomputable def kalajBracket (m : ℕ) (r : ℝ) : ℝ :=
  4 * sphereSurfaceConstant m -
    2 * ((m : ℝ) - 2) * sphereSurfaceConstant m *
      ∫ u in (0 : ℝ)..1,
        u ^ (m - 2) * ((1 + r ^ 2) / (1 + r ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2)

private lemma antitoneOn_kalajBracket {m : ℕ} (hm : 2 ≤ m) :
    AntitoneOn (kalajBracket m) (Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  dsimp [kalajBracket]
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hcoef : 0 ≤ 2 * ((m : ℝ) - 2) * sphereSurfaceConstant m := by
    have hσ := sphereSurfaceConstant_pos hm; positivity
  have hcont : ∀ r : ℝ, Continuous (fun u : ℝ ↦
      u ^ (m - 2) * ((1 + r ^ 2) / (1 + r ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2)) := fun r ↦
    (continuous_pow _).mul (Continuous.rpow_const (Continuous.div (by fun_prop) (by fun_prop)
      fun _ ↦ by positivity) fun _ ↦ Or.inl (by positivity))
  have hint_le :
      (∫ u in (0 : ℝ)..1,
          u ^ (m - 2) * ((1 + r₁ ^ 2) / (1 + r₁ ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2)) ≤
        ∫ u in (0 : ℝ)..1,
          u ^ (m - 2) * ((1 + r₂ ^ 2) / (1 + r₂ ^ 2 * u ^ 2)) ^ ((m : ℝ) / 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one ((hcont r₁).intervalIntegrable 0 1)
      ((hcont r₂).intervalIntegrable 0 1) fun u hu ↦ ?_
    have hr_sq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁.1 hr₁₂ 2
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    have hfrac : (1 + r₁ ^ 2) / (1 + r₁ ^ 2 * u ^ 2) ≤ (1 + r₂ ^ 2) / (1 + r₂ ^ 2 * u ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hfrac (by positivity)) (pow_nonneg hu.1 _)
  linarith [mul_le_mul_of_nonneg_left hint_le hcoef]

/-- **Lemma 2.11 (strict antitonicity of the derivative profile)**: for `2 ≤ m`, `kalajProfile m`
is strictly antitone on `[0, 1]`. -/
theorem strictAntiOn_kalajProfile {m : ℕ} (hm : 2 ≤ m) :
    StrictAntiOn (kalajProfile m) (Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  have hm' : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have h1 : (0 : ℝ) < 1 + r₁ ^ 2 := by positivity
  have hpref : (1 + r₂ ^ 2) ^ (-(m : ℝ) / 2) < (1 + r₁ ^ 2) ^ (-(m : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_neg h1 (by nlinarith [hr₁.1, hr₂.1]) (by linarith)
  have hpref_pos : 0 < (1 + r₁ ^ 2) ^ (-(m : ℝ) / 2) := Real.rpow_pos_of_pos h1 _
  have hW_one : 0 < kalajBracket m 1 := by
    have hpos1 : 0 < kalajProfile m 1 := by
      rw [kalajProfile_one_eq_kalajConstant hm]; exact kalajConstant_pos hm
    have hp : 0 < (1 + (1 : ℝ) ^ 2) ^ (-(m : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    exact (mul_pos_iff_of_pos_left hp).mp (show (1 + (1 : ℝ) ^ 2) ^ (-(m : ℝ) / 2) *
      kalajBracket m 1 > 0 from by simpa [kalajProfile, kalajBracket] using hpos1)
  have hW_le := antitoneOn_kalajBracket hm hr₁ hr₂ hr₁₂.le
  have hW_pos := lt_of_lt_of_le hW_one
    (antitoneOn_kalajBracket hm hr₂ (right_mem_Icc.mpr zero_le_one) hr₂.2)
  have hrel : ∀ r, kalajProfile m r = (1 + r ^ 2) ^ (-(m : ℝ) / 2) * kalajBracket m r :=
    fun r ↦ by simp [kalajProfile, kalajBracket]
  rw [hrel r₂, hrel r₁]
  calc (1 + r₂ ^ 2) ^ (-(m : ℝ) / 2) * kalajBracket m r₂
      < (1 + r₁ ^ 2) ^ (-(m : ℝ) / 2) * kalajBracket m r₂ := mul_lt_mul_of_pos_right hpref hW_pos
    _ ≤ (1 + r₁ ^ 2) ^ (-(m : ℝ) / 2) * kalajBracket m r₁ :=
        mul_le_mul_of_nonneg_left hW_le hpref_pos.le

/-- **Lemma 2.11 (lower bound on `[0, 1]`)**: for `2 ≤ m` and `r ∈ [0, 1]`,
`kalajConstant m ≤ kalajProfile m r`. -/
theorem kalajProfile_ge_kalajConstant {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    kalajConstant m ≤ kalajProfile m r := by
  rw [← kalajProfile_one_eq_kalajConstant hm]
  exact (strictAntiOn_kalajProfile hm).antitoneOn hr (right_mem_Icc.mpr zero_le_one) hr.2

/-- **Lemma 2.11 (strict lower bound on `[0, 1)`)**: for `2 ≤ m` and `r ∈ [0, 1)`,
`kalajConstant m < kalajProfile m r`. -/
theorem kalajConstant_lt_kalajProfile {m : ℕ} (hm : 2 ≤ m) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    kalajConstant m < kalajProfile m r := by
  rw [← kalajProfile_one_eq_kalajConstant hm]
  exact strictAntiOn_kalajProfile hm (Ico_subset_Icc_self hr) (right_mem_Icc.mpr zero_le_one) hr.2

/-- On `(-1, 1)`, `deriv (harmonicExtremalUpper m (1 / 2)) r = kalajProfile m r`. -/
theorem deriv_harmonicExtremalUpper_half_eq {m : ℕ} (hm : 2 ≤ m) {r : ℝ}
    (hr : r ∈ Ioo (-1 : ℝ) 1) :
    deriv (harmonicExtremalUpper m (1 / 2)) r = kalajProfile m r :=
  (hasDerivAt_harmonicExtremalUpper_half hm hr).deriv

/-- **Lemma 2.11 (`deriv` form)**: for `2 ≤ m`, `deriv (harmonicExtremalUpper m (1 / 2))` is
strictly antitone on `[0, 1)`. -/
theorem strictAntiOn_deriv_harmonicExtremalUpper_half {m : ℕ} (hm : 2 ≤ m) :
    StrictAntiOn (deriv (harmonicExtremalUpper m (1 / 2))) (Ico (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [deriv_harmonicExtremalUpper_half_eq hm ⟨by linarith [hr₁.1], hr₁.2⟩,
    deriv_harmonicExtremalUpper_half_eq hm ⟨by linarith [hr₂.1], hr₂.2⟩]
  exact strictAntiOn_kalajProfile hm (Ico_subset_Icc_self hr₁) (Ico_subset_Icc_self hr₂) hr₁₂

/-- **Lemma 2.11 (`deriv` lower bound)**: for `2 ≤ m` and `r ∈ [0, 1)`,
`kalajConstant m < deriv (harmonicExtremalUpper m (1 / 2)) r`. -/
theorem kalajConstant_lt_deriv_harmonicExtremalUpper_half {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    kalajConstant m < deriv (harmonicExtremalUpper m (1 / 2)) r := by
  rw [deriv_harmonicExtremalUpper_half_eq hm ⟨by linarith [hr.1], hr.2⟩]
  exact kalajConstant_lt_kalajProfile hm hr

/-- On `[0, 1]`, `derivWithin (harmonicExtremalUpperCl m (1 / 2)) (Icc 0 1) r = kalajProfile m r`.
-/
theorem derivWithin_harmonicExtremalUpperCl_half_eq {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    derivWithin (harmonicExtremalUpperCl m (1 / 2)) (Icc (0 : ℝ) 1) r = kalajProfile m r :=
  (hasDerivWithinAt_harmonicExtremalUpperCl_Icc hm hr).derivWithin
    (uniqueDiffOn_Icc (zero_lt_one' ℝ) r hr)

/-- **Lemma 2.11 (`derivWithin` form)**: for `2 ≤ m`,
`derivWithin (harmonicExtremalUpperCl m (1 / 2)) (Icc 0 1)` is strictly antitone on `[0, 1]`. -/
theorem strictAntiOn_derivWithin_harmonicExtremalUpperCl_half {m : ℕ} (hm : 2 ≤ m) :
    StrictAntiOn (derivWithin (harmonicExtremalUpperCl m (1 / 2)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) := by
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [derivWithin_harmonicExtremalUpperCl_half_eq hm hr₁,
    derivWithin_harmonicExtremalUpperCl_half_eq hm hr₂]
  exact strictAntiOn_kalajProfile hm hr₁ hr₂ hr₁₂

/-- **Lemma 2.11 (`derivWithin` lower bound)**: for `2 ≤ m` and `r ∈ [0, 1]`,
`kalajConstant m ≤ derivWithin (harmonicExtremalUpperCl m (1 / 2)) (Icc 0 1) r`. -/
theorem kalajConstant_le_derivWithin_harmonicExtremalUpperCl_half {m : ℕ} (hm : 2 ≤ m)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    kalajConstant m ≤ derivWithin (harmonicExtremalUpperCl m (1 / 2)) (Icc (0 : ℝ) 1) r := by
  rw [derivWithin_harmonicExtremalUpperCl_half_eq hm hr]
  exact kalajProfile_ge_kalajConstant hm hr

end KalajConstant

end Papers.arxiv_2111_02384
end

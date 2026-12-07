module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hermann Karcher, Ekkehard-H. Tjaden,
   "ccc-Autoevolutes", arXiv:2102.00832 (v2), https://arxiv.org/abs/2102.00832. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2102_00832.ModifiedFrenet

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Smoothed Exponential Velocities, Lyapunov Stability, and Exact Helix Limit

This module establishes the three analytic and asymptotic building blocks used to prove
unconditional existence of closed `ccc`-autoevolutes from Hermann Karcher and Ekkehard-H. Tjaden,
*ccc-Autoevolutes*, `arXiv:2102.00832v2`, under standard Lean axioms:

1. **Smoothed exponential autoevolute velocity**: `smoothedExpVelocity ε lam t` satisfies
   `IsAutoevoluteVelocity` for all `ε > 0`, `lam > 0`, is non-constant whenever `1 < lam`,
   and converges uniformly to `lam` on `[π / 2, π - σ]` with explicit rate
   `lam * log lam * (ε / sin σ)`.
2. **Lyapunov frame and two-interval curve stability**: `frameLyapunov` bounds the frame
   deviation `‖X₁ t i - X₂ t i‖` and curve endpoint error `‖c₁ π - c₂ π‖` between two
   solutions of Tjaden's modified Frenet ODE across `[π / 2, π - σ]` and `[π - σ, π]`.
3. **Exact limiting constant-velocity helix solution**: `helixGamma`, `helixLam`, `helixOmega`,
   `helixKappa`, `helixFrame`, `helixCurve`, `helixShootK`, and `helixShootH` give the closed-form
   limiting helix solving the modified Frenet ODE with constant velocity `v ≡ helixLam ψ` and
   compute its exact shooting coordinates (`helixShootK_eq_inner`,
   `helixShootH_eq_tripleProduct3`).

## Main declarations

- `Papers.«arxiv-2102.00832».smoothedExpVelocity`,
  `Papers.«arxiv-2102.00832».isAutoevoluteVelocity_smoothedExpVelocity`,
  `Papers.«arxiv-2102.00832».smoothedExpVelocity_zero_ne_pi_div_two`,
  `Papers.«arxiv-2102.00832».abs_smoothedExpVelocity_sub_le`: smoothed exponential autoevolute
  velocity family and uniform boundary-layer estimate.
- `Papers.«arxiv-2102.00832».frameLyapunov`,
  `Papers.«arxiv-2102.00832».norm_frame_sub_sq_le_frameLyapunov`,
  `Papers.«arxiv-2102.00832».frameLyapunov_two_interval_bound`,
  `Papers.«arxiv-2102.00832».curve_pi_sub_norm_le`: Lyapunov frame and curve perturbation
  estimates.
- `Papers.«arxiv-2102.00832».helixGamma`, `Papers.«arxiv-2102.00832».helixLam`,
  `Papers.«arxiv-2102.00832».helixOmega`, `Papers.«arxiv-2102.00832».helixKappa`,
  `Papers.«arxiv-2102.00832».helixFrame`, `Papers.«arxiv-2102.00832».helixCurve`,
  `Papers.«arxiv-2102.00832».helixShootK`, `Papers.«arxiv-2102.00832».helixShootH`,
  `Papers.«arxiv-2102.00832».helixShootK_eq_inner`,
  `Papers.«arxiv-2102.00832».helixShootH_eq_tripleProduct3`: closed-form limiting helix and
  exact shooting formulas.

## Source correspondence

- `autoevolute3.tex`, lines 169–188: `smoothedExpVelocity`, `frameLyapunov`, `helixFrame`,
  `helixCurve`, `helixShootK`, `helixShootH`.

## Formalization notes

None.
-/

@[expose] public section

open Filter InnerProductGeometry Metric Set Topology
open scoped ContDiff EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2102_00832

section SmoothedVelocity

/-- Smoothed exponential autoevolute velocity profile
`exp (log lam * sin t / √(ε ^ 2 + sin t ^ 2))`, interpolating smoothly toward the step profile
`lam ^ (sign (sin t))` as `ε → 0⁺`. -/
noncomputable def smoothedExpVelocity (ε lam t : ℝ) : ℝ :=
  Real.exp (Real.log lam * Real.sin t / √(ε ^ 2 + Real.sin t ^ 2))

lemma smoothedExpVelocity_def (ε lam t : ℝ) :
    smoothedExpVelocity ε lam t =
      Real.exp (Real.log lam * Real.sin t / √(ε ^ 2 + Real.sin t ^ 2)) := rfl

private lemma smoothedExpVelocity_arg_contDiff {ε lam : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (fun t ↦ Real.log lam * Real.sin t / √(ε ^ 2 + Real.sin t ^ 2)) := by
  have hden : ContDiff ℝ ∞ (fun t ↦ ε ^ 2 + Real.sin t ^ 2) :=
    contDiff_const.add (Real.contDiff_sin.pow 2)
  exact (contDiff_const.mul Real.contDiff_sin).div
    (ContDiff.sqrt hden fun t ↦ by positivity)
    fun t ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

/-- For `0 < ε` and `0 < lam`, `smoothedExpVelocity ε lam` is an `IsAutoevoluteVelocity`. -/
theorem isAutoevoluteVelocity_smoothedExpVelocity {ε lam : ℝ} (hε : 0 < ε) (_hlam : 0 < lam) :
    IsAutoevoluteVelocity (smoothedExpVelocity ε lam) := by
  refine ⟨?_, fun _ ↦ Real.exp_pos _, fun t ↦ ?_, fun t ↦ ?_, fun u ↦ ?_⟩
  · rw [funext (smoothedExpVelocity_def ε lam)]
    exact Real.contDiff_exp.comp (smoothedExpVelocity_arg_contDiff hε)
  · simp only [smoothedExpVelocity_def, Real.sin_add_two_pi]
  · simp only [smoothedExpVelocity_def, Real.sin_add_pi, mul_neg, neg_div, neg_sq,
      Real.exp_neg]
  · have h1 : Real.sin (Real.pi / 2 + u) = Real.cos u := by
      rw [add_comm, Real.sin_add_pi_div_two]
    simp only [smoothedExpVelocity_def, Real.sin_pi_div_two_sub, h1]

/-- For `0 < ε` and `1 < lam`, `smoothedExpVelocity ε lam` is non-constant: its values at `0`
and `π / 2` differ. -/
theorem smoothedExpVelocity_zero_ne_pi_div_two {ε lam : ℝ} (hε : 0 < ε) (hlam : 1 < lam) :
    smoothedExpVelocity ε lam 0 ≠ smoothedExpVelocity ε lam (Real.pi / 2) := by
  simp only [smoothedExpVelocity_def, Real.sin_zero, mul_zero, zero_div, Real.exp_zero,
    Real.sin_pi_div_two, mul_one, one_pow, ne_eq]
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hden : 0 < √(ε ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  exact (Real.one_lt_exp_iff.mpr (div_pos hlog hden)).ne

theorem smoothedExpVelocity_pos (ε lam t : ℝ) : 0 < smoothedExpVelocity ε lam t :=
  Real.exp_pos _

private lemma sin_nonneg_of_mem_Icc_pi_div_two_pi {t : ℝ} (ht : t ∈ Icc (Real.pi / 2) Real.pi) :
    0 ≤ Real.sin t :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos, ht.1]) ht.2

private lemma sin_div_sqrt_le_one (ε s : ℝ) (hs : 0 ≤ s) :
    s / √(ε ^ 2 + s ^ 2) ≤ 1 := by
  by_cases h0 : √(ε ^ 2 + s ^ 2) = 0
  · simp [h0]
  · have hpos : 0 < √(ε ^ 2 + s ^ 2) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    rw [div_le_one hpos]
    calc
      s = √(s ^ 2) := (Real.sqrt_sq hs).symm
      _ ≤ √(ε ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

theorem one_le_smoothedExpVelocity_of_mem {ε lam t : ℝ} (hlam : 1 ≤ lam)
    (ht : t ∈ Icc (Real.pi / 2) Real.pi) : 1 ≤ smoothedExpVelocity ε lam t := by
  rw [smoothedExpVelocity_def, Real.one_le_exp_iff]
  have hsin := sin_nonneg_of_mem_Icc_pi_div_two_pi ht
  have hlog := Real.log_nonneg hlam
  exact div_nonneg (mul_nonneg hlog hsin) (Real.sqrt_nonneg _)

theorem smoothedExpVelocity_le_of_mem {ε lam t : ℝ} (hlam : 1 ≤ lam)
    (ht : t ∈ Icc (Real.pi / 2) Real.pi) : smoothedExpVelocity ε lam t ≤ lam := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  rw [smoothedExpVelocity_def]
  conv_rhs => rw [← Real.exp_log hlam_pos]
  rw [Real.exp_le_exp]
  have hsin := sin_nonneg_of_mem_Icc_pi_div_two_pi ht
  have hlog := Real.log_nonneg hlam
  rw [mul_div_assoc]
  exact mul_le_of_le_one_right hlog (sin_div_sqrt_le_one ε _ hsin)

private lemma sin_ge_sin_sigma {σ t : ℝ} (hσ0 : 0 < σ) (hσ : σ ≤ Real.pi / 4)
    (ht : t ∈ Icc (Real.pi / 2) (Real.pi - σ)) :
    0 < Real.sin σ ∧ Real.sin σ ≤ Real.sin t := by
  have hsin_pos : 0 < Real.sin σ :=
    Real.sin_pos_of_pos_of_lt_pi hσ0 (by linarith [Real.pi_pos])
  refine ⟨hsin_pos, ?_⟩
  rw [← Real.sin_pi_sub t]
  have h1 : -(Real.pi / 2) ≤ σ := by linarith [Real.pi_pos]
  have h2 : Real.pi - t ≤ Real.pi / 2 := by linarith [ht.1]
  have h3 : σ ≤ Real.pi - t := by linarith [ht.2]
  exact Real.strictMonoOn_sin.monotoneOn
    ⟨h1, by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos, h3], h2⟩ h3

private lemma one_sub_div_sqrt_le {ε s : ℝ} (hε : 0 ≤ ε) (hs : 0 < s) :
    0 ≤ 1 - s / √(ε ^ 2 + s ^ 2) ∧ 1 - s / √(ε ^ 2 + s ^ 2) ≤ ε / s := by
  have hr_pos : 0 < √(ε ^ 2 + s ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs_le : s ≤ √(ε ^ 2 + s ^ 2) := by
    calc
      s = √(s ^ 2) := (Real.sqrt_sq hs.le).symm
      _ ≤ √(ε ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have hε_le : ε ≤ √(ε ^ 2 + s ^ 2) := by
    calc
      ε = √(ε ^ 2) := (Real.sqrt_sq hε).symm
      _ ≤ √(ε ^ 2 + s ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
  have hnonneg : 0 ≤ 1 - s / √(ε ^ 2 + s ^ 2) :=
    sub_nonneg.mpr ((div_le_one hr_pos).mpr hs_le)
  refine ⟨hnonneg, ?_⟩
  have hsum_pos : 0 < √(ε ^ 2 + s ^ 2) + s := by linarith
  have hsq : √(ε ^ 2 + s ^ 2) ^ 2 = ε ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hid : 1 - s / √(ε ^ 2 + s ^ 2) = ε ^ 2 / (√(ε ^ 2 + s ^ 2) * (√(ε ^ 2 + s ^ 2) + s)) := by
    field_simp [hr_pos.ne', hsum_pos.ne']
    linarith [hsq]
  rw [hid]
  by_cases hε0 : ε = 0
  · simp [hε0]
  · have hεp : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
    have hden : ε * s ≤ √(ε ^ 2 + s ^ 2) * (√(ε ^ 2 + s ^ 2) + s) := by
      have h1 : ε ≤ √(ε ^ 2 + s ^ 2) := hε_le
      have h2 : s ≤ √(ε ^ 2 + s ^ 2) + s := by linarith [hr_pos]
      exact mul_le_mul h1 h2 hs.le hr_pos.le
    calc
      ε ^ 2 / (√(ε ^ 2 + s ^ 2) * (√(ε ^ 2 + s ^ 2) + s)) ≤ ε ^ 2 / (ε * s) :=
        div_le_div_of_nonneg_left (sq_nonneg ε) (mul_pos hεp hs) hden
      _ = ε / s := by field_simp [hεp.ne', hs.ne']

/-- Uniform convergence bound for `smoothedExpVelocity ε lam t` toward `lam` on `[π / 2, π - σ]`
when `0 ≤ ε`, `1 ≤ lam`, and `0 < σ ≤ π / 4`. -/
theorem abs_smoothedExpVelocity_sub_le {ε lam σ t : ℝ} (hε : 0 ≤ ε) (hlam : 1 ≤ lam)
    (hσ0 : 0 < σ) (hσ : σ ≤ Real.pi / 4) (ht : t ∈ Icc (Real.pi / 2) (Real.pi - σ)) :
    |smoothedExpVelocity ε lam t - lam| ≤ lam * Real.log lam * (ε / Real.sin σ) := by
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  have hlog : 0 ≤ Real.log lam := Real.log_nonneg hlam
  obtain ⟨hsinσ_pos, hsinσ_le⟩ := sin_ge_sin_sigma hσ0 hσ ht
  have hsin_pos : 0 < Real.sin t := lt_of_lt_of_le hsinσ_pos hsinσ_le
  set x : ℝ := Real.log lam * Real.sin t / √(ε ^ 2 + Real.sin t ^ 2)
  set y : ℝ := Real.log lam
  have hx_le : x ≤ y := by
    dsimp [x, y]
    rw [mul_div_assoc]
    exact mul_le_of_le_one_right hlog (sin_div_sqrt_le_one ε _ hsin_pos.le)
  have hexp_bound : ‖Real.exp x - Real.exp y‖ ≤ lam * ‖x - y‖ := by
    have hderiv : ∀ u ∈ Icc x y, ‖deriv Real.exp u‖ ≤ lam := fun u hu ↦ by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_log hlam_pos,
        Real.exp_le_exp]
      exact hu.2
    have hmv := (convex_Icc x y).norm_image_sub_le_of_norm_deriv_le
      (fun u _ ↦ Real.differentiableAt_exp) hderiv (left_mem_Icc.mpr hx_le)
      (right_mem_Icc.mpr hx_le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (Real.exp y), abs_sub_comm y] at hmv
    simpa [Real.norm_eq_abs] using hmv
  have hxy : ‖x - y‖ ≤ Real.log lam * (ε / Real.sin σ) := by
    rw [Real.norm_eq_abs]
    have hsub : x - y = -(Real.log lam * (1 - Real.sin t / √(ε ^ 2 + Real.sin t ^ 2))) := by
      dsimp [x, y]; ring
    obtain ⟨h0, h1⟩ := one_sub_div_sqrt_le hε hsin_pos
    rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg hlog h0)]
    have hdiv : ε / Real.sin t ≤ ε / Real.sin σ :=
      div_le_div_of_nonneg_left hε hsinσ_pos hsinσ_le
    exact mul_le_mul_of_nonneg_left (h1.trans hdiv) hlog
  have hsm : Real.exp x - Real.exp y = smoothedExpVelocity ε lam t - lam := by
    rw [smoothedExpVelocity_def, Real.exp_log hlam_pos]
  rw [← hsm, ← Real.norm_eq_abs]
  exact hexp_bound.trans (by
    calc
      lam * ‖x - y‖ ≤ lam * (Real.log lam * (ε / Real.sin σ)) :=
        mul_le_mul_of_nonneg_left hxy hlam_pos.le
      _ = lam * Real.log lam * (ε / Real.sin σ) := by ring)

end SmoothedVelocity

section FrameStability

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Frame alignment Lyapunov function `3 - ∑ i : Fin 3, ⟪X₁ t i, X₂ t i⟫`. -/
noncomputable def frameLyapunov (X₁ X₂ : ℝ → Fin 3 → ℝ³) (t : ℝ) : ℝ :=
  3 - ∑ i : Fin 3, ⟪X₁ t i, X₂ t i⟫

lemma frameLyapunov_def (X₁ X₂ : ℝ → Fin 3 → ℝ³) (t : ℝ) :
    frameLyapunov X₁ X₂ t = 3 - ∑ i : Fin 3, ⟪X₁ t i, X₂ t i⟫ := rfl

lemma frameLyapunov_eq_half_sum_sq {X₁ X₂ : ℝ → Fin 3 → ℝ³} {t : ℝ}
    (h1 : IsRightHandedFrame3 (X₁ t 0) (X₁ t 1) (X₁ t 2))
    (h2 : IsRightHandedFrame3 (X₂ t 0) (X₂ t 1) (X₂ t 2)) :
    frameLyapunov X₁ X₂ t = (1 / 2 : ℝ) * ∑ i : Fin 3, ‖X₁ t i - X₂ t i‖ ^ 2 := by
  have hn1 : ∀ i : Fin 3, ‖X₁ t i‖ ^ 2 = 1 := fun i ↦ by
    fin_cases i <;> simp [h1.norm_t, h1.norm_n, h1.norm_b]
  have hn2 : ∀ i : Fin 3, ‖X₂ t i‖ ^ 2 = 1 := fun i ↦ by
    fin_cases i <;> simp [h2.norm_t, h2.norm_n, h2.norm_b]
  have hsub : ∀ i : Fin 3, ‖X₁ t i - X₂ t i‖ ^ 2 = 2 * (1 - ⟪X₁ t i, X₂ t i⟫) := fun i ↦ by
    rw [norm_sub_sq_real, hn1 i, hn2 i]; ring
  simp_rw [frameLyapunov_def, hsub, Fin.sum_univ_three]
  ring

theorem frameLyapunov_nonneg {X₁ X₂ : ℝ → Fin 3 → ℝ³} {t : ℝ}
    (h1 : IsRightHandedFrame3 (X₁ t 0) (X₁ t 1) (X₁ t 2))
    (h2 : IsRightHandedFrame3 (X₂ t 0) (X₂ t 1) (X₂ t 2)) :
    0 ≤ frameLyapunov X₁ X₂ t := by
  rw [frameLyapunov_eq_half_sum_sq h1 h2]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem norm_frame_sub_sq_le_frameLyapunov {X₁ X₂ : ℝ → Fin 3 → ℝ³} {t : ℝ}
    (h1 : IsRightHandedFrame3 (X₁ t 0) (X₁ t 1) (X₁ t 2))
    (h2 : IsRightHandedFrame3 (X₂ t 0) (X₂ t 1) (X₂ t 2)) (i : Fin 3) :
    ‖X₁ t i - X₂ t i‖ ^ 2 ≤ 2 * frameLyapunov X₁ X₂ t := by
  rw [frameLyapunov_eq_half_sum_sq h1 h2]
  have hle : ‖X₁ t i - X₂ t i‖ ^ 2 ≤ ∑ j : Fin 3, ‖X₁ t j - X₂ t j‖ ^ 2 :=
    Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) ↦ sq_nonneg ‖X₁ t j - X₂ t j‖)
      (Finset.mem_univ i)
  linarith

theorem norm_frame_sub_le_sqrt_frameLyapunov {X₁ X₂ : ℝ → Fin 3 → ℝ³} {t : ℝ}
    (h1 : IsRightHandedFrame3 (X₁ t 0) (X₁ t 1) (X₁ t 2))
    (h2 : IsRightHandedFrame3 (X₂ t 0) (X₂ t 1) (X₂ t 2)) (i : Fin 3) :
    ‖X₁ t i - X₂ t i‖ ≤ √(2 * frameLyapunov X₁ X₂ t) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_frame_sub_sq_le_frameLyapunov h1 h2 i)

theorem frameLyapunov_self_eq_zero (κ₁ κ₂ : ℝ) (v₁ v₂ : ℝ → ℝ) (t₀ : ℝ) :
    frameLyapunov (modifiedFrenetFrame κ₁ v₁ t₀ stdFrame3)
      (modifiedFrenetFrame κ₂ v₂ t₀ stdFrame3) t₀ = 0 := by
  rw [frameLyapunov_def, Fin.sum_univ_three]
  simp only [modifiedFrenetFrame_self, real_inner_self_eq_norm_sq,
    isRightHandedFrame3_stdFrame3.norm_t, isRightHandedFrame3_stdFrame3.norm_n,
    isRightHandedFrame3_stdFrame3.norm_b]
  norm_num

private lemma hasDerivAt_frameLyapunov (κ₁ κ₂ : ℝ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : Continuous v₁) (hne₁ : ∀ t, v₁ t ≠ 0)
    (hv₂ : Continuous v₂) (hne₂ : ∀ t, v₂ t ≠ 0) (t₀ : ℝ) (X₀ : Fin 3 → ℝ³) (t : ℝ) :
    let X₁ := modifiedFrenetFrame κ₁ v₁ t₀ X₀
    let X₂ := modifiedFrenetFrame κ₂ v₂ t₀ X₀
    HasDerivAt (frameLyapunov X₁ X₂)
      (-((κ₁ * v₁ t - κ₂ * v₂ t) * (⟪X₁ t 1, X₂ t 0⟫ - ⟪X₁ t 0, X₂ t 1⟫)) -
        ((κ₁ / v₁ t - κ₂ / v₂ t) * (⟪X₁ t 2, X₂ t 1⟫ - ⟪X₁ t 1, X₂ t 2⟫))) t := by
  intro X₁ X₂
  have hfun : frameLyapunov X₁ X₂ =
      fun s ↦ 3 - (⟪X₁ s 0, X₂ s 0⟫ + ⟪X₁ s 1, X₂ s 1⟫ + ⟪X₁ s 2, X₂ s 2⟫) := by
    ext s; simp [frameLyapunov_def, Fin.sum_univ_three, add_assoc]
  rw [hfun]
  have hd0 := HasDerivAt.inner ℝ (hasDerivAt_modifiedFrenetFrame_zero κ₁ hv₁ hne₁ t₀ X₀ t)
    (hasDerivAt_modifiedFrenetFrame_zero κ₂ hv₂ hne₂ t₀ X₀ t)
  have hd1 := HasDerivAt.inner ℝ (hasDerivAt_modifiedFrenetFrame_one κ₁ hv₁ hne₁ t₀ X₀ t)
    (hasDerivAt_modifiedFrenetFrame_one κ₂ hv₂ hne₂ t₀ X₀ t)
  have hd2 := HasDerivAt.inner ℝ (hasDerivAt_modifiedFrenetFrame_two κ₁ hv₁ hne₁ t₀ X₀ t)
    (hasDerivAt_modifiedFrenetFrame_two κ₂ hv₂ hne₂ t₀ X₀ t)
  refine ((hasDerivAt_const t (3 : ℝ)).sub ((hd0.add hd1).add hd2)).congr_deriv ?_
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    zero_sub]
  ring

private lemma abs_deriv_frameLyapunov_le (κ₁ κ₂ : ℝ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : Continuous v₁) (hpos₁ : ∀ t, 0 < v₁ t)
    (hv₂ : Continuous v₂) (hpos₂ : ∀ t, 0 < v₂ t) (t₀ : ℝ) (t : ℝ) :
    let X₁ := modifiedFrenetFrame κ₁ v₁ t₀ stdFrame3
    let X₂ := modifiedFrenetFrame κ₂ v₂ t₀ stdFrame3
    ‖deriv (frameLyapunov X₁ X₂) t‖ ≤
      2 * |κ₁ * v₁ t - κ₂ * v₂ t| + 2 * |κ₁ / v₁ t - κ₂ / v₂ t| := by
  intro X₁ X₂
  have hd := hasDerivAt_frameLyapunov κ₁ κ₂ hv₁ (fun s ↦ (hpos₁ s).ne')
    hv₂ (fun s ↦ (hpos₂ s).ne') t₀ stdFrame3 t
  have hf1 := isRightHandedFrame3_modifiedFrenetFrame κ₁ hv₁ (fun s ↦ (hpos₁ s).ne') t₀
    isRightHandedFrame3_stdFrame3 t
  have hf2 := isRightHandedFrame3_modifiedFrenetFrame κ₂ hv₂ (fun s ↦ (hpos₂ s).ne') t₀
    isRightHandedFrame3_stdFrame3 t
  have h10 : |⟪X₁ t 1, X₂ t 0⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (X₁ t 1) (X₂ t 0)
    rwa [hf1.norm_n, hf2.norm_t, mul_one] at h
  have h01 : |⟪X₁ t 0, X₂ t 1⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (X₁ t 0) (X₂ t 1)
    rwa [hf1.norm_t, hf2.norm_n, mul_one] at h
  have h21 : |⟪X₁ t 2, X₂ t 1⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (X₁ t 2) (X₂ t 1)
    rwa [hf1.norm_b, hf2.norm_n, mul_one] at h
  have h12 : |⟪X₁ t 1, X₂ t 2⟫| ≤ 1 := by
    have h := abs_real_inner_le_norm (X₁ t 1) (X₂ t 2)
    rwa [hf1.norm_n, hf2.norm_b, mul_one] at h
  rw [hd.deriv, Real.norm_eq_abs]
  have hb1 : |⟪X₁ t 1, X₂ t 0⟫ - ⟪X₁ t 0, X₂ t 1⟫| ≤ 2 := by
    calc
      |⟪X₁ t 1, X₂ t 0⟫ - ⟪X₁ t 0, X₂ t 1⟫| ≤ |⟪X₁ t 1, X₂ t 0⟫| + |⟪X₁ t 0, X₂ t 1⟫| :=
        abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h10 h01
      _ = 2 := by norm_num
  have hb2 : |⟪X₁ t 2, X₂ t 1⟫ - ⟪X₁ t 1, X₂ t 2⟫| ≤ 2 := by
    calc
      |⟪X₁ t 2, X₂ t 1⟫ - ⟪X₁ t 1, X₂ t 2⟫| ≤ |⟪X₁ t 2, X₂ t 1⟫| + |⟪X₁ t 1, X₂ t 2⟫| :=
        abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h21 h12
      _ = 2 := by norm_num
  calc
    |-((κ₁ * v₁ t - κ₂ * v₂ t) * (⟪X₁ t 1, X₂ t 0⟫ - ⟪X₁ t 0, X₂ t 1⟫)) -
        ((κ₁ / v₁ t - κ₂ / v₂ t) * (⟪X₁ t 2, X₂ t 1⟫ - ⟪X₁ t 1, X₂ t 2⟫))|
      ≤ |-((κ₁ * v₁ t - κ₂ * v₂ t) * (⟪X₁ t 1, X₂ t 0⟫ - ⟪X₁ t 0, X₂ t 1⟫))| +
          |(κ₁ / v₁ t - κ₂ / v₂ t) * (⟪X₁ t 2, X₂ t 1⟫ - ⟪X₁ t 1, X₂ t 2⟫)| := abs_sub _ _
    _ = |κ₁ * v₁ t - κ₂ * v₂ t| * |⟪X₁ t 1, X₂ t 0⟫ - ⟪X₁ t 0, X₂ t 1⟫| +
          |κ₁ / v₁ t - κ₂ / v₂ t| * |⟪X₁ t 2, X₂ t 1⟫ - ⟪X₁ t 1, X₂ t 2⟫| := by
        rw [abs_neg, abs_mul, abs_mul]
    _ ≤ |κ₁ * v₁ t - κ₂ * v₂ t| * 2 + |κ₁ / v₁ t - κ₂ / v₂ t| * 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hb1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hb2 (abs_nonneg _))
    _ = 2 * |κ₁ * v₁ t - κ₂ * v₂ t| + 2 * |κ₁ / v₁ t - κ₂ / v₂ t| := by ring

theorem frameLyapunov_sub_le_on_Icc (κ₁ κ₂ : ℝ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : Continuous v₁) (hpos₁ : ∀ t, 0 < v₁ t)
    (hv₂ : Continuous v₂) (hpos₂ : ∀ t, 0 < v₂ t) (t₀ : ℝ) {a b C : ℝ}
    (ha : a ≤ b) (hb : ∀ t ∈ Icc a b, |κ₁ * v₁ t - κ₂ * v₂ t| + |κ₁ / v₁ t - κ₂ / v₂ t| ≤ C)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let X₁ := modifiedFrenetFrame κ₁ v₁ t₀ stdFrame3
    let X₂ := modifiedFrenetFrame κ₂ v₂ t₀ stdFrame3
    frameLyapunov X₁ X₂ t - frameLyapunov X₁ X₂ a ≤ 2 * C * (t - a) := by
  intro X₁ X₂
  have hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ (frameLyapunov X₁ X₂) s := fun s _ ↦
    (hasDerivAt_frameLyapunov κ₁ κ₂ hv₁ (fun r ↦ (hpos₁ r).ne')
      hv₂ (fun r ↦ (hpos₂ r).ne') t₀ stdFrame3 s).differentiableAt
  have hderiv : ∀ s ∈ Icc a b, ‖deriv (frameLyapunov X₁ X₂) s‖ ≤ 2 * C := fun s hs ↦ by
    have h1 := abs_deriv_frameLyapunov_le κ₁ κ₂ hv₁ hpos₁ hv₂ hpos₂ t₀ s
    have h2 := hb s hs
    linarith
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (left_mem_Icc.mpr ha) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmv
  exact (le_abs_self _).trans hmv

theorem frameLyapunov_le_of_bound (κ₁ κ₂ : ℝ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : Continuous v₁) (hpos₁ : ∀ t, 0 < v₁ t)
    (hv₂ : Continuous v₂) (hpos₂ : ∀ t, 0 < v₂ t) {C : ℝ}
    (hb : ∀ t ∈ Icc (Real.pi / 2) Real.pi,
      |κ₁ * v₁ t - κ₂ * v₂ t| + |κ₁ / v₁ t - κ₂ / v₂ t| ≤ C)
    {t : ℝ} (ht : t ∈ Icc (Real.pi / 2) Real.pi) :
    frameLyapunov (modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3)
      (modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3) t ≤ C * Real.pi := by
  have ha : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hmv := frameLyapunov_sub_le_on_Icc κ₁ κ₂ hv₁ hpos₁ hv₂ hpos₂ (Real.pi / 2) ha hb ht
  dsimp only at hmv
  rw [frameLyapunov_self_eq_zero, sub_zero] at hmv
  have hC : 0 ≤ C := by
    have h0 := hb (Real.pi / 2) (left_mem_Icc.mpr ha)
    linarith [abs_nonneg (κ₁ * v₁ (Real.pi / 2) - κ₂ * v₂ (Real.pi / 2)),
      abs_nonneg (κ₁ / v₁ (Real.pi / 2) - κ₂ / v₂ (Real.pi / 2))]
  calc
    frameLyapunov (modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3)
        (modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3) t ≤ 2 * C * (t - Real.pi / 2) := hmv
    _ ≤ 2 * C * (Real.pi - Real.pi / 2) := by
        gcongr
        linarith [ht.2]
    _ = C * Real.pi := by ring

theorem frameLyapunov_two_interval_bound (κ₁ κ₂ : ℝ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : Continuous v₁) (hpos₁ : ∀ t, 0 < v₁ t)
    (hv₂ : Continuous v₂) (hpos₂ : ∀ t, 0 < v₂ t) {σ C₁ C₂ : ℝ}
    (hσ0 : 0 < σ) (hσ : σ ≤ Real.pi / 4)
    (hb1 : ∀ t ∈ Icc (Real.pi / 2) (Real.pi - σ),
      |κ₁ * v₁ t - κ₂ * v₂ t| + |κ₁ / v₁ t - κ₂ / v₂ t| ≤ C₁)
    (hb2 : ∀ t ∈ Icc (Real.pi - σ) Real.pi,
      |κ₁ * v₁ t - κ₂ * v₂ t| + |κ₁ / v₁ t - κ₂ / v₂ t| ≤ C₂)
    {t : ℝ} (ht : t ∈ Icc (Real.pi / 2) Real.pi) :
    frameLyapunov (modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3)
      (modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3) t ≤
        C₁ * Real.pi + 2 * C₂ * σ := by
  have ha1 : Real.pi / 2 ≤ Real.pi - σ := by linarith [Real.pi_pos]
  have ha2 : Real.pi - σ ≤ Real.pi := by linarith
  have hC1 : 0 ≤ C₁ := by
    have h0 := hb1 (Real.pi / 2) (left_mem_Icc.mpr ha1)
    linarith [abs_nonneg (κ₁ * v₁ (Real.pi / 2) - κ₂ * v₂ (Real.pi / 2)),
      abs_nonneg (κ₁ / v₁ (Real.pi / 2) - κ₂ / v₂ (Real.pi / 2))]
  have hC2 : 0 ≤ C₂ := by
    have h0 := hb2 Real.pi (right_mem_Icc.mpr ha2)
    linarith [abs_nonneg (κ₁ * v₁ Real.pi - κ₂ * v₂ Real.pi),
      abs_nonneg (κ₁ / v₁ Real.pi - κ₂ / v₂ Real.pi)]
  by_cases hts : t ≤ Real.pi - σ
  · have hmv1 := frameLyapunov_sub_le_on_Icc κ₁ κ₂ hv₁ hpos₁ hv₂ hpos₂ (Real.pi / 2) ha1 hb1
      ⟨ht.1, hts⟩
    dsimp only at hmv1
    rw [frameLyapunov_self_eq_zero, sub_zero] at hmv1
    have h1 : 2 * C₁ * (t - Real.pi / 2) ≤ C₁ * Real.pi := by
      have hle : t - Real.pi / 2 ≤ Real.pi / 2 := by linarith [ht.2]
      calc
        2 * C₁ * (t - Real.pi / 2) ≤ 2 * C₁ * (Real.pi / 2) := by gcongr
        _ = C₁ * Real.pi := by ring
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * C₂) hσ0.le]
  · push Not at hts
    have hmv1 := frameLyapunov_sub_le_on_Icc κ₁ κ₂ hv₁ hpos₁ hv₂ hpos₂ (Real.pi / 2) ha1 hb1
      (right_mem_Icc.mpr ha1)
    dsimp only at hmv1
    rw [frameLyapunov_self_eq_zero, sub_zero] at hmv1
    have hX : ∀ s, IsRightHandedFrame3 (modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3 s 0)
        (modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3 s 1)
        (modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3 s 2) := fun s ↦
      isRightHandedFrame3_modifiedFrenetFrame κ₁ hv₁ (fun r ↦ (hpos₁ r).ne') (Real.pi / 2)
        isRightHandedFrame3_stdFrame3 s
    have hY : ∀ s, IsRightHandedFrame3 (modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3 s 0)
        (modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3 s 1)
        (modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3 s 2) := fun s ↦
      isRightHandedFrame3_modifiedFrenetFrame κ₂ hv₂ (fun r ↦ (hpos₂ r).ne') (Real.pi / 2)
        isRightHandedFrame3_stdFrame3 s
    have hdiff : ∀ s ∈ Icc (Real.pi - σ) Real.pi,
        DifferentiableAt ℝ (frameLyapunov (modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3)
          (modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3)) s := fun s _ ↦
      (hasDerivAt_frameLyapunov κ₁ κ₂ hv₁ (fun r ↦ (hpos₁ r).ne')
        hv₂ (fun r ↦ (hpos₂ r).ne') (Real.pi / 2) stdFrame3 s).differentiableAt
    have hderiv : ∀ s ∈ Icc (Real.pi - σ) Real.pi,
        ‖deriv (frameLyapunov (modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3)
          (modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3)) s‖ ≤ 2 * C₂ := fun s hs ↦ by
      have h1 := abs_deriv_frameLyapunov_le κ₁ κ₂ hv₁ hpos₁ hv₂ hpos₂ (Real.pi / 2) s
      have h2 := hb2 s hs
      linarith
    have hmv2 := (convex_Icc (Real.pi - σ) Real.pi).norm_image_sub_le_of_norm_deriv_le hdiff
      hderiv (left_mem_Icc.mpr ha2) ⟨hts.le, ht.2⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hts.le)] at hmv2
    have hmv2' := (le_abs_self _).trans hmv2
    have h1 : 2 * C₁ * ((Real.pi - σ) - Real.pi / 2) ≤ C₁ * Real.pi := by
      have hle : (Real.pi - σ) - Real.pi / 2 ≤ Real.pi / 2 := by linarith
      calc
        2 * C₁ * ((Real.pi - σ) - Real.pi / 2) ≤ 2 * C₁ * (Real.pi / 2) := by gcongr
        _ = C₁ * Real.pi := by ring
    have h2 : 2 * C₂ * (t - (Real.pi - σ)) ≤ 2 * C₂ * σ := by
      have hle : t - (Real.pi - σ) ≤ σ := by linarith [ht.2]
      gcongr
    linarith

theorem curve_sub_norm_le_on_Icc (κ₁ κ₂ : ℝ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : Continuous v₁) (hpos₁ : ∀ t, 0 < v₁ t)
    (hv₂ : Continuous v₂) (hpos₂ : ∀ t, 0 < v₂ t) {a b M : ℝ} (ha : a ≤ b)
    (hM : ∀ t ∈ Icc a b,
      ‖v₁ t • modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3 t 0 -
        v₂ t • modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3 t 0‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let c₁ := modifiedFrenetCurve κ₁ v₁ (Real.pi / 2) 0 stdFrame3
    let c₂ := modifiedFrenetCurve κ₂ v₂ (Real.pi / 2) 0 stdFrame3
    ‖(c₁ t - c₂ t) - (c₁ a - c₂ a)‖ ≤ M * (t - a) := by
  intro c₁ c₂
  have hne₁ : ∀ s, v₁ s ≠ 0 := fun s ↦ (hpos₁ s).ne'
  have hne₂ : ∀ s, v₂ s ≠ 0 := fun s ↦ (hpos₂ s).ne'
  have hdiff : ∀ s ∈ Icc a b, DifferentiableAt ℝ (fun r ↦ c₁ r - c₂ r) s := fun s _ ↦
    ((hasDerivAt_modifiedFrenetCurve κ₁ hv₁ hne₁ (Real.pi / 2) 0 stdFrame3 s).sub
      (hasDerivAt_modifiedFrenetCurve κ₂ hv₂ hne₂ (Real.pi / 2) 0 stdFrame3 s)).differentiableAt
  have hderiv : ∀ s ∈ Icc a b, ‖deriv (fun r ↦ c₁ r - c₂ r) s‖ ≤ M := fun s hs ↦ by
    have hd := ((hasDerivAt_modifiedFrenetCurve κ₁ hv₁ hne₁ (Real.pi / 2) 0 stdFrame3 s).sub
      (hasDerivAt_modifiedFrenetCurve κ₂ hv₂ hne₂ (Real.pi / 2) 0 stdFrame3 s)).deriv
    change deriv (fun r ↦ c₁ r - c₂ r) s = _ at hd
    rw [hd]
    exact hM s hs
  have hmv := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le hdiff hderiv
    (left_mem_Icc.mpr ha) ht
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using hmv

theorem curve_pi_sub_norm_le (κ₁ κ₂ : ℝ) {v₁ v₂ : ℝ → ℝ}
    (hv₁ : Continuous v₁) (hpos₁ : ∀ t, 0 < v₁ t)
    (hv₂ : Continuous v₂) (hpos₂ : ∀ t, 0 < v₂ t) {σ M₁ M₂ : ℝ}
    (hσ0 : 0 < σ) (hσ : σ ≤ Real.pi / 4)
    (hM1 : ∀ t ∈ Icc (Real.pi / 2) (Real.pi - σ),
      ‖v₁ t • modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3 t 0 -
        v₂ t • modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3 t 0‖ ≤ M₁)
    (hM2 : ∀ t ∈ Icc (Real.pi - σ) Real.pi,
      ‖v₁ t • modifiedFrenetFrame κ₁ v₁ (Real.pi / 2) stdFrame3 t 0 -
        v₂ t • modifiedFrenetFrame κ₂ v₂ (Real.pi / 2) stdFrame3 t 0‖ ≤ M₂) :
    ‖modifiedFrenetCurve κ₁ v₁ (Real.pi / 2) 0 stdFrame3 Real.pi -
      modifiedFrenetCurve κ₂ v₂ (Real.pi / 2) 0 stdFrame3 Real.pi‖ ≤
        M₁ * (Real.pi / 2) + M₂ * σ := by
  set c₁ := modifiedFrenetCurve κ₁ v₁ (Real.pi / 2) 0 stdFrame3
  set c₂ := modifiedFrenetCurve κ₂ v₂ (Real.pi / 2) 0 stdFrame3
  have ha1 : Real.pi / 2 ≤ Real.pi - σ := by linarith [Real.pi_pos]
  have ha2 : Real.pi - σ ≤ Real.pi := by linarith
  have h1 := curve_sub_norm_le_on_Icc κ₁ κ₂ hv₁ hpos₁ hv₂ hpos₂ ha1 hM1 (right_mem_Icc.mpr ha1)
  have h2 := curve_sub_norm_le_on_Icc κ₁ κ₂ hv₁ hpos₁ hv₂ hpos₂ ha2 hM2 (right_mem_Icc.mpr ha2)
  dsimp only at h1 h2
  have h0 : c₁ (Real.pi / 2) - c₂ (Real.pi / 2) = 0 := by
    simp [c₁, c₂, modifiedFrenetCurve_self]
  rw [h0, sub_zero] at h1
  have hM1_nonneg : 0 ≤ M₁ := (norm_nonneg _).trans (hM1 _ (left_mem_Icc.mpr ha1))
  calc
    ‖c₁ Real.pi - c₂ Real.pi‖
      = ‖((c₁ Real.pi - c₂ Real.pi) - (c₁ (Real.pi - σ) - c₂ (Real.pi - σ))) +
          (c₁ (Real.pi - σ) - c₂ (Real.pi - σ))‖ := by congr 1; abel
    _ ≤ ‖(c₁ Real.pi - c₂ Real.pi) - (c₁ (Real.pi - σ) - c₂ (Real.pi - σ))‖ +
          ‖c₁ (Real.pi - σ) - c₂ (Real.pi - σ)‖ := norm_add_le _ _
    _ ≤ M₂ * (Real.pi - (Real.pi - σ)) + M₁ * ((Real.pi - σ) - Real.pi / 2) := add_le_add h2 h1
    _ ≤ M₂ * σ + M₁ * (Real.pi / 2) := by
        have hle : (Real.pi - σ) - Real.pi / 2 ≤ Real.pi / 2 := by linarith
        have hmul : M₁ * ((Real.pi - σ) - Real.pi / 2) ≤ M₁ * (Real.pi / 2) :=
          mul_le_mul_of_nonneg_left hle hM1_nonneg
        linarith
    _ = M₁ * (Real.pi / 2) + M₂ * σ := by ring

end FrameStability

section ExactHelix

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Helical frame tilt angle `π / 4 + ψ` for `ψ ∈ (0, π / 4)`. -/
noncomputable def helixGamma (ψ : ℝ) : ℝ := Real.pi / 4 + ψ

lemma helixGamma_def (ψ : ℝ) : helixGamma ψ = Real.pi / 4 + ψ := rfl

/-- Constant limiting velocity `√(tan (π / 4 + ψ)) > 1` on `[π / 2, π]` corresponding to tilt
angle `ψ ∈ (0, π / 4)`. -/
noncomputable def helixLam (ψ : ℝ) : ℝ := √(Real.sin (helixGamma ψ) / Real.cos (helixGamma ψ))

lemma helixLam_def (ψ : ℝ) :
    helixLam ψ = √(Real.sin (helixGamma ψ) / Real.cos (helixGamma ψ)) := rfl

/-- Angular speed `2 θ / π` of the exact limiting helix over `[π / 2, π]`. -/
noncomputable def helixOmega (θ : ℝ) : ℝ := 2 * θ / Real.pi

lemma helixOmega_def (θ : ℝ) : helixOmega θ = 2 * θ / Real.pi := rfl

/-- Constant Frenet curvature `(2 θ / π) √(sin (π / 4 + ψ) cos (π / 4 + ψ))` of the exact
limiting helix. -/
noncomputable def helixKappa (θ ψ : ℝ) : ℝ :=
  helixOmega θ * √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ))

lemma helixKappa_def (θ ψ : ℝ) :
    helixKappa θ ψ = helixOmega θ * √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ)) := rfl

lemma helixGamma_mem_Ioo {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    helixGamma ψ ∈ Ioo (Real.pi / 4) (Real.pi / 2) :=
  ⟨by dsimp [helixGamma]; linarith, by dsimp [helixGamma]; linarith⟩

lemma cos_helixGamma_eq {ψ : ℝ} :
    Real.cos (helixGamma ψ) = (√2)⁻¹ * (Real.cos ψ - Real.sin ψ) := by
  rw [helixGamma, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt : √2 / 2 = (√2)⁻¹ := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith
  rw [hsqrt]; ring

lemma sin_helixGamma_eq {ψ : ℝ} :
    Real.sin (helixGamma ψ) = (√2)⁻¹ * (Real.cos ψ + Real.sin ψ) := by
  rw [helixGamma, Real.sin_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsqrt : √2 / 2 = (√2)⁻¹ := by
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith
  rw [hsqrt]; ring

lemma cos_helixGamma_pos {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    0 < Real.cos (helixGamma ψ) := by
  have hg := helixGamma_mem_Ioo hψ0 hψ1
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hg.1], hg.2⟩

lemma sin_helixGamma_pos {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    0 < Real.sin (helixGamma ψ) := by
  have hg := helixGamma_mem_Ioo hψ0 hψ1
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hg.1])
    (by linarith [Real.pi_pos, hg.2])

lemma cos_helixGamma_lt_sin_helixGamma {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    Real.cos (helixGamma ψ) < Real.sin (helixGamma ψ) := by
  rw [cos_helixGamma_eq, sin_helixGamma_eq]
  have hsin_pos : 0 < Real.sin ψ :=
    Real.sin_pos_of_pos_of_lt_pi hψ0 (by linarith [Real.pi_pos])
  have hsqrt : 0 < (√2)⁻¹ := by positivity
  nlinarith

lemma one_lt_helixLam {ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    1 < helixLam ψ := by
  rw [helixLam, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one
    ((one_lt_div (cos_helixGamma_pos hψ0 hψ1)).mpr (cos_helixGamma_lt_sin_helixGamma hψ0 hψ1))

lemma helixOmega_pos {θ : ℝ} (hθ : 0 < θ) : 0 < helixOmega θ := by
  dsimp [helixOmega]; positivity

lemma helixKappa_pos {θ ψ : ℝ} (hθ : 0 < θ) (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    0 < helixKappa θ ψ := by
  have h1 := helixOmega_pos hθ
  have h2 := sin_helixGamma_pos hψ0 hψ1
  have h3 := cos_helixGamma_pos hψ0 hψ1
  dsimp [helixKappa]; positivity

lemma helixKappa_mul_lam {θ ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    helixKappa θ ψ * helixLam ψ = helixOmega θ * Real.sin (helixGamma ψ) := by
  have hs := sin_helixGamma_pos hψ0 hψ1
  have hc := cos_helixGamma_pos hψ0 hψ1
  dsimp [helixKappa, helixLam]
  rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
  have heq : Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ) *
      (Real.sin (helixGamma ψ) / Real.cos (helixGamma ψ)) = Real.sin (helixGamma ψ) ^ 2 := by
    field_simp [hc.ne']
  rw [heq, Real.sqrt_sq hs.le]

lemma helixKappa_div_lam {θ ψ : ℝ} (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    helixKappa θ ψ / helixLam ψ = helixOmega θ * Real.cos (helixGamma ψ) := by
  have hs := sin_helixGamma_pos hψ0 hψ1
  have hc := cos_helixGamma_pos hψ0 hψ1
  dsimp [helixKappa, helixLam]
  rw [mul_div_assoc, ← Real.sqrt_div (by positivity)]
  have heq : Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ) /
      (Real.sin (helixGamma ψ) / Real.cos (helixGamma ψ)) = Real.cos (helixGamma ψ) ^ 2 := by
    field_simp [hs.ne', hc.ne']
  rw [heq, Real.sqrt_sq hc.le]

/-- Unit helix axis vector `cos (γ ψ) e₀ + sin (γ ψ) e₂` in the `(e₀, e₂)`-plane. -/
noncomputable def helixU1 (ψ : ℝ) : ℝ³ :=
  Real.cos (helixGamma ψ) • stdFrame3 0 + Real.sin (helixGamma ψ) • stdFrame3 2

/-- Initial radial unit vector `sin (γ ψ) e₀ - cos (γ ψ) e₂` orthogonal to `helixU1 ψ` and
`stdFrame3 1`. -/
noncomputable def helixU20 (ψ : ℝ) : ℝ³ :=
  Real.sin (helixGamma ψ) • stdFrame3 0 - Real.cos (helixGamma ψ) • stdFrame3 2

/-- Rotating radial unit vector `cos (ω s) u₂₀ + sin (ω s) e₁` of the limiting helix at
elapsed time `s = t - π / 2`. -/
noncomputable def helixU2 (θ ψ s : ℝ) : ℝ³ :=
  Real.cos (helixOmega θ * s) • helixU20 ψ + Real.sin (helixOmega θ * s) • stdFrame3 1

/-- Exact right-handed orthonormal frame `(T, N, B)` of the limiting constant-velocity helix
solution to Tjaden's modified Frenet ODE with initial frame `stdFrame3` at `t₀ = π / 2`. -/
noncomputable def helixFrame (θ ψ t : ℝ) : Fin 3 → ℝ³ :=
  let s := t - Real.pi / 2
  ![Real.cos (helixGamma ψ) • helixU1 ψ + Real.sin (helixGamma ψ) • helixU2 θ ψ s,
    -Real.sin (helixOmega θ * s) • helixU20 ψ + Real.cos (helixOmega θ * s) • stdFrame3 1,
    Real.sin (helixGamma ψ) • helixU1 ψ - Real.cos (helixGamma ψ) • helixU2 θ ψ s]

/-- Exact space curve of the limiting constant-velocity helix starting at `0` at `t₀ = π / 2`
with velocity `helixLam ψ` and curvature `helixKappa θ ψ`. -/
noncomputable def helixCurve (θ ψ t : ℝ) : ℝ³ :=
  helixLam ψ • ((Real.cos (helixGamma ψ) * (t - Real.pi / 2)) • helixU1 ψ +
    Real.sin (helixGamma ψ) •
      ((Real.sin (helixOmega θ * (t - Real.pi / 2)) / helixOmega θ) • helixU20 ψ +
        ((1 - Real.cos (helixOmega θ * (t - Real.pi / 2))) / helixOmega θ) • stdFrame3 1))

private lemma hasDerivAt_helixU2 (θ ψ s : ℝ) :
    HasDerivAt (helixU2 θ ψ)
      (helixOmega θ • (-Real.sin (helixOmega θ * s) • helixU20 ψ +
        Real.cos (helixOmega θ * s) • stdFrame3 1)) s := by
  have hlin : HasDerivAt (fun r ↦ helixOmega θ * r) (helixOmega θ) s := by
    simpa using (hasDerivAt_id s).const_mul (helixOmega θ)
  have hcos : HasDerivAt (fun r ↦ Real.cos (helixOmega θ * r))
      (-Real.sin (helixOmega θ * s) * helixOmega θ) s :=
    (Real.hasDerivAt_cos _).comp s hlin |>.congr_deriv (by ring)
  have hsin : HasDerivAt (fun r ↦ Real.sin (helixOmega θ * r))
      (Real.cos (helixOmega θ * s) * helixOmega θ) s :=
    (Real.hasDerivAt_sin _).comp s hlin |>.congr_deriv (by ring)
  refine ((hcos.smul_const (helixU20 ψ)).add (hsin.smul_const (stdFrame3 1))).congr_deriv ?_
  module

private lemma hasDerivAt_helixU2_sub (θ ψ r : ℝ) :
    HasDerivAt (fun s ↦ helixU2 θ ψ (s - Real.pi / 2))
      (helixOmega θ • (-Real.sin (helixOmega θ * (r - Real.pi / 2)) • helixU20 ψ +
        Real.cos (helixOmega θ * (r - Real.pi / 2)) • stdFrame3 1)) r := by
  have hlin : HasDerivAt (fun s ↦ s - Real.pi / 2) 1 r := (hasDerivAt_id r).sub_const _
  exact (hasDerivAt_helixU2 θ ψ (r - Real.pi / 2)).scomp r hlin |>.congr_deriv (one_smul _ _)

theorem helixFrame_eq_modifiedFrenetFrame {θ ψ : ℝ} (_hθ : 0 < θ) (hψ0 : 0 < ψ)
    (hψ1 : ψ < Real.pi / 4) (t : ℝ) :
    helixFrame θ ψ t =
      modifiedFrenetFrame (helixKappa θ ψ) (fun _ ↦ helixLam ψ) (Real.pi / 2) stdFrame3 t := by
  have hmul := helixKappa_mul_lam (θ := θ) hψ0 hψ1
  have hdiv := helixKappa_div_lam (θ := θ) hψ0 hψ1
  have hlam : helixLam ψ ≠ 0 := (lt_trans zero_lt_one (one_lt_helixLam hψ0 hψ1)).ne'
  have h0 : helixFrame θ ψ (Real.pi / 2) = stdFrame3 := by
    ext i k
    fin_cases i
    · simp only [helixFrame, helixU1, helixU2, helixU20, sub_self, mul_zero,
        Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
      have hsc := Real.cos_sq_add_sin_sq (helixGamma ψ)
      calc
        Real.cos (helixGamma ψ) * (Real.cos (helixGamma ψ) * (stdFrame3 0).ofLp k +
            Real.sin (helixGamma ψ) * (stdFrame3 2).ofLp k) +
          Real.sin (helixGamma ψ) * (Real.sin (helixGamma ψ) * (stdFrame3 0).ofLp k -
            Real.cos (helixGamma ψ) * (stdFrame3 2).ofLp k)
          = (Real.cos (helixGamma ψ) ^ 2 + Real.sin (helixGamma ψ) ^ 2) * (stdFrame3 0).ofLp k := by
              ring
        _ = (stdFrame3 0).ofLp k := by rw [hsc, one_mul]
    · simp [helixFrame, sub_self, mul_zero]
    · simp only [helixFrame, helixU1, helixU2, helixU20, sub_self, mul_zero,
        Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
      have hsc := Real.cos_sq_add_sin_sq (helixGamma ψ)
      calc
        Real.sin (helixGamma ψ) * (Real.cos (helixGamma ψ) * (stdFrame3 0).ofLp k +
            Real.sin (helixGamma ψ) * (stdFrame3 2).ofLp k) -
          Real.cos (helixGamma ψ) * (Real.sin (helixGamma ψ) * (stdFrame3 0).ofLp k -
            Real.cos (helixGamma ψ) * (stdFrame3 2).ofLp k)
          = (Real.cos (helixGamma ψ) ^ 2 + Real.sin (helixGamma ψ) ^ 2) * (stdFrame3 2).ofLp k := by
              ring
        _ = (stdFrame3 2).ofLp k := by rw [hsc, one_mul]
  have hd0 : ∀ r, HasDerivAt (fun s ↦ helixFrame θ ψ s 0)
      ((helixKappa θ ψ * helixLam ψ) • helixFrame θ ψ r 1) r := fun r ↦ by
    have hd := ((hasDerivAt_helixU2_sub θ ψ r).const_smul (Real.sin (helixGamma ψ))).const_add
      (Real.cos (helixGamma ψ) • helixU1 ψ)
    change HasDerivAt (fun s ↦ helixFrame θ ψ s 0) _ r at hd
    refine hd.congr_deriv ?_
    rw [hmul]
    dsimp [helixFrame]
    module
  have hd1 : ∀ r, HasDerivAt (fun s ↦ helixFrame θ ψ s 1)
      (-(helixKappa θ ψ * helixLam ψ) • helixFrame θ ψ r 0 +
        (helixKappa θ ψ / helixLam ψ) • helixFrame θ ψ r 2) r := fun r ↦ by
    have hlin : HasDerivAt (fun s ↦ helixOmega θ * (s - Real.pi / 2)) (helixOmega θ) r := by
      simpa using ((hasDerivAt_id r).sub_const (Real.pi / 2)).const_mul (helixOmega θ)
    have hcos : HasDerivAt (fun s ↦ Real.cos (helixOmega θ * (s - Real.pi / 2)))
        (-Real.sin (helixOmega θ * (r - Real.pi / 2)) * helixOmega θ) r :=
      (Real.hasDerivAt_cos _).comp r hlin |>.congr_deriv (by ring)
    have hsin : HasDerivAt (fun s ↦ -Real.sin (helixOmega θ * (s - Real.pi / 2)))
        (-(Real.cos (helixOmega θ * (r - Real.pi / 2)) * helixOmega θ)) r :=
      ((Real.hasDerivAt_sin _).comp r hlin).neg |>.congr_deriv (by ring)
    have hd := (hsin.smul_const (helixU20 ψ)).add (hcos.smul_const (stdFrame3 1))
    change HasDerivAt (fun s ↦ helixFrame θ ψ s 1) _ r at hd
    refine hd.congr_deriv ?_
    rw [hmul, hdiv]
    have hsc := Real.cos_sq_add_sin_sq (helixGamma ψ)
    have hfr0 : helixFrame θ ψ r 0 =
        Real.cos (helixGamma ψ) • helixU1 ψ + Real.sin (helixGamma ψ) •
          (Real.cos (helixOmega θ * (r - Real.pi / 2)) • helixU20 ψ +
            Real.sin (helixOmega θ * (r - Real.pi / 2)) • stdFrame3 1) := rfl
    have hfr2 : helixFrame θ ψ r 2 =
        Real.sin (helixGamma ψ) • helixU1 ψ - Real.cos (helixGamma ψ) •
          (Real.cos (helixOmega θ * (r - Real.pi / 2)) • helixU20 ψ +
            Real.sin (helixOmega θ * (r - Real.pi / 2)) • stdFrame3 1) := rfl
    rw [hfr0, hfr2]
    calc
      -(Real.cos (helixOmega θ * (r - Real.pi / 2)) * helixOmega θ) • helixU20 ψ +
          (-Real.sin (helixOmega θ * (r - Real.pi / 2)) * helixOmega θ) • stdFrame3 1
        = -(helixOmega θ * (Real.cos (helixGamma ψ) ^ 2 + Real.sin (helixGamma ψ) ^ 2)) •
            (Real.cos (helixOmega θ * (r - Real.pi / 2)) • helixU20 ψ +
              Real.sin (helixOmega θ * (r - Real.pi / 2)) • stdFrame3 1) := by
            rw [hsc, mul_one]; module
      _ = -(helixOmega θ * Real.sin (helixGamma ψ)) •
              (Real.cos (helixGamma ψ) • helixU1 ψ + Real.sin (helixGamma ψ) •
                (Real.cos (helixOmega θ * (r - Real.pi / 2)) • helixU20 ψ +
                  Real.sin (helixOmega θ * (r - Real.pi / 2)) • stdFrame3 1)) +
            (helixOmega θ * Real.cos (helixGamma ψ)) •
              (Real.sin (helixGamma ψ) • helixU1 ψ - Real.cos (helixGamma ψ) •
                (Real.cos (helixOmega θ * (r - Real.pi / 2)) • helixU20 ψ +
                  Real.sin (helixOmega θ * (r - Real.pi / 2)) • stdFrame3 1)) := by
            module
  have hd2 : ∀ r, HasDerivAt (fun s ↦ helixFrame θ ψ s 2)
      (-(helixKappa θ ψ / helixLam ψ) • helixFrame θ ψ r 1) r := fun r ↦ by
    have hd := (hasDerivAt_const r (Real.sin (helixGamma ψ) • helixU1 ψ)).sub
      ((hasDerivAt_helixU2_sub θ ψ r).const_smul (Real.cos (helixGamma ψ)))
    change HasDerivAt (fun s ↦ helixFrame θ ψ s 2) _ r at hd
    refine hd.congr_deriv ?_
    rw [hdiv]
    dsimp [helixFrame]
    module
  rw [eq_modifiedFrenetFrame_of_hasDerivAt (helixKappa θ ψ) continuous_const (fun _ ↦ hlam)
    hd0 hd1 hd2 (Real.pi / 2) t, h0]

theorem helixCurve_eq_modifiedFrenetCurve {θ ψ : ℝ} (hθ : 0 < θ) (hψ0 : 0 < ψ)
    (hψ1 : ψ < Real.pi / 4) (t : ℝ) :
    helixCurve θ ψ t =
      modifiedFrenetCurve (helixKappa θ ψ) (fun _ ↦ helixLam ψ) (Real.pi / 2) 0 stdFrame3 t := by
  have hω : helixOmega θ ≠ 0 := (helixOmega_pos hθ).ne'
  have hlam : helixLam ψ ≠ 0 := (lt_trans zero_lt_one (one_lt_helixLam hψ0 hψ1)).ne'
  set c := modifiedFrenetCurve (helixKappa θ ψ) (fun _ ↦ helixLam ψ) (Real.pi / 2) 0 stdFrame3
  have hd_diff : ∀ r, HasDerivAt (fun s ↦ helixCurve θ ψ s - c s) 0 r := fun r ↦ by
    have hlin : HasDerivAt (fun s ↦ s - Real.pi / 2) 1 r := (hasDerivAt_id r).sub_const _
    have hlinω : HasDerivAt (fun s ↦ helixOmega θ * (s - Real.pi / 2)) (helixOmega θ) r := by
      simpa using hlin.const_mul (helixOmega θ)
    have h1 : HasDerivAt (fun s ↦ Real.cos (helixGamma ψ) * (s - Real.pi / 2))
        (Real.cos (helixGamma ψ)) r := by
      simpa using hlin.const_mul (Real.cos (helixGamma ψ))
    have h2 : HasDerivAt (fun s ↦ Real.sin (helixOmega θ * (s - Real.pi / 2)) / helixOmega θ)
        (Real.cos (helixOmega θ * (r - Real.pi / 2))) r := by
      have hs := ((Real.hasDerivAt_sin _).comp r hlinω).div_const (helixOmega θ)
      refine hs.congr_deriv ?_; field_simp [hω]
    have h3 : HasDerivAt
        (fun s ↦ (1 - Real.cos (helixOmega θ * (s - Real.pi / 2))) / helixOmega θ)
        (Real.sin (helixOmega θ * (r - Real.pi / 2))) r := by
      have hc := (((hasDerivAt_const r (1 : ℝ)).sub
        ((Real.hasDerivAt_cos _).comp r hlinω)).div_const (helixOmega θ))
      refine hc.congr_deriv ?_; field_simp [hω]; ring
    have hhc := (((h1.smul_const (helixU1 ψ)).fun_add
      (((h2.smul_const (helixU20 ψ)).fun_add (h3.smul_const (stdFrame3 1))).fun_const_smul
        (Real.sin (helixGamma ψ)))).fun_const_smul (helixLam ψ))
    have hhc' : HasDerivAt (helixCurve θ ψ)
        (helixLam ψ • (Real.cos (helixGamma ψ) • helixU1 ψ +
          Real.sin (helixGamma ψ) • (Real.cos (helixOmega θ * (r - Real.pi / 2)) • helixU20 ψ +
            Real.sin (helixOmega θ * (r - Real.pi / 2)) • stdFrame3 1))) r := by
      refine hhc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl)
    have hc_deriv := hasDerivAt_modifiedFrenetCurve (helixKappa θ ψ) continuous_const
      (fun _ ↦ hlam) (Real.pi / 2) 0 stdFrame3 r
    rw [← helixFrame_eq_modifiedFrenetFrame hθ hψ0 hψ1 r] at hc_deriv
    refine (hhc'.sub hc_deriv).congr_deriv ?_
    dsimp [helixFrame, helixU2]
    module
  have h0 : helixCurve θ ψ (Real.pi / 2) - c (Real.pi / 2) = 0 := by
    simp [helixCurve, c, modifiedFrenetCurve_self]
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hd_diff r).differentiableAt)
    (fun r ↦ (hd_diff r).deriv) t (Real.pi / 2)
  exact sub_eq_zero.mp (hconst.trans h0)

/-- Closed-form quarter-angle inner product `cos ψ * sin θ` for the limiting constant-velocity
helix at `t = π`. -/
noncomputable def helixShootK (θ ψ : ℝ) : ℝ := Real.cos ψ * Real.sin θ

lemma helixShootK_def (θ ψ : ℝ) : helixShootK θ ψ = Real.cos ψ * Real.sin θ := rfl

/-- Closed-form coplanarity scalar triple product for the limiting constant-velocity helix at
`t = π`. -/
noncomputable def helixShootH (θ ψ : ℝ) : ℝ :=
  (Real.pi / (2 * √2)) *
    (-(Real.sin (2 * ψ) * Real.sin ψ) / (θ * √(Real.cos (2 * ψ))) * Real.sin θ -
      √(Real.cos (2 * ψ)) * Real.cos ψ * Real.cos θ)

lemma helixShootH_def (θ ψ : ℝ) :
    helixShootH θ ψ = (Real.pi / (2 * √2)) *
      (-(Real.sin (2 * ψ) * Real.sin ψ) / (θ * √(Real.cos (2 * ψ))) * Real.sin θ -
        √(Real.cos (2 * ψ)) * Real.cos ψ * Real.cos θ) := rfl

private lemma sin_helixGamma_sq_sub_cos_helixGamma_sq (ψ : ℝ) :
    Real.sin (helixGamma ψ) ^ 2 - Real.cos (helixGamma ψ) ^ 2 = Real.sin (2 * ψ) := by
  rw [sin_helixGamma_eq, cos_helixGamma_eq]
  have h2 : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [Real.sin_two_mul]
  calc
    ((√2)⁻¹ * (Real.cos ψ + Real.sin ψ)) ^ 2 - ((√2)⁻¹ * (Real.cos ψ - Real.sin ψ)) ^ 2
      = (√2)⁻¹ ^ 2 * (4 * Real.sin ψ * Real.cos ψ) := by ring
    _ = 2 * Real.sin ψ * Real.cos ψ := by rw [h2]; ring

private lemma two_mul_sin_helixGamma_mul_cos_helixGamma (ψ : ℝ) :
    2 * Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ) = Real.cos (2 * ψ) := by
  rw [sin_helixGamma_eq, cos_helixGamma_eq]
  have h2 : (√2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  rw [Real.cos_two_mul]
  have hsc := Real.cos_sq_add_sin_sq ψ
  calc
    2 * ((√2)⁻¹ * (Real.cos ψ + Real.sin ψ)) * ((√2)⁻¹ * (Real.cos ψ - Real.sin ψ))
      = 2 * (√2)⁻¹ ^ 2 * (Real.cos ψ ^ 2 - Real.sin ψ ^ 2) := by ring
    _ = 2 * Real.cos ψ ^ 2 - 1 := by rw [h2]; linarith

theorem helixShootK_eq_inner {θ ψ : ℝ} (hθ : 0 < θ) (hψ0 : 0 < ψ) (hψ1 : ψ < Real.pi / 4) :
    let X := modifiedFrenetFrame (helixKappa θ ψ) (fun _ ↦ helixLam ψ) (Real.pi / 2) stdFrame3
    ⟪stdFrame3 1, (√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)⟫ = helixShootK θ ψ := by
  intro X
  have hX : X Real.pi = helixFrame θ ψ Real.pi :=
    (helixFrame_eq_modifiedFrenetFrame hθ hψ0 hψ1 Real.pi).symm
  rw [hX]
  have harg : helixOmega θ * (Real.pi - Real.pi / 2) = θ := by
    dsimp [helixOmega]; rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    field_simp [Real.pi_ne_zero]
  have h01 : ⟪stdFrame3 1, stdFrame3 0⟫ = 0 := isRightHandedFrame3_stdFrame3.inner_n_t
  have h11 : ⟪stdFrame3 1, stdFrame3 1⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, isRightHandedFrame3_stdFrame3.norm_n, one_pow]
  have h21 : ⟪stdFrame3 1, stdFrame3 2⟫ = 0 := isRightHandedFrame3_stdFrame3.inner_n_b
  have hU1 : ⟪stdFrame3 1, helixU1 ψ⟫ = 0 := by
    simp [helixU1, inner_add_right, real_inner_smul_right, h01, h21]
  have hU20 : ⟪stdFrame3 1, helixU20 ψ⟫ = 0 := by
    simp [helixU20, inner_sub_right, real_inner_smul_right, h01, h21]
  have hU2 : ⟪stdFrame3 1, helixU2 θ ψ (Real.pi - Real.pi / 2)⟫ = Real.sin θ := by
    rw [helixU2, harg, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hU20, h11, mul_zero, zero_add, mul_one]
  rw [real_inner_smul_right, inner_sub_right]
  have hfr0 : helixFrame θ ψ Real.pi 0 =
      Real.cos (helixGamma ψ) • helixU1 ψ +
        Real.sin (helixGamma ψ) • helixU2 θ ψ (Real.pi - Real.pi / 2) := rfl
  have hfr2 : helixFrame θ ψ Real.pi 2 =
      Real.sin (helixGamma ψ) • helixU1 ψ -
        Real.cos (helixGamma ψ) • helixU2 θ ψ (Real.pi - Real.pi / 2) := rfl
  rw [hfr0, hfr2, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hU1, hU2, mul_zero,
    zero_add, sin_helixGamma_eq, cos_helixGamma_eq, helixShootK]
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    have hsq := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp; linarith
  calc
    (√2)⁻¹ * ((√2)⁻¹ * (Real.cos ψ + Real.sin ψ) * Real.sin θ -
        ((√2)⁻¹ * (Real.cos ψ + Real.sin ψ) * 0 -
          (√2)⁻¹ * (Real.cos ψ - Real.sin ψ) * Real.sin θ))
      = ((√2)⁻¹ * (√2)⁻¹) * (2 * Real.cos ψ) * Real.sin θ := by ring
    _ = Real.cos ψ * Real.sin θ := by rw [h2]; ring

theorem helixShootH_eq_tripleProduct3 {θ ψ : ℝ} (hθ : 0 < θ) (hψ0 : 0 < ψ)
    (hψ1 : ψ < Real.pi / 4) :
    let c := modifiedFrenetCurve (helixKappa θ ψ) (fun _ ↦ helixLam ψ) (Real.pi / 2) 0 stdFrame3
    let X := modifiedFrenetFrame (helixKappa θ ψ) (fun _ ↦ helixLam ψ) (Real.pi / 2) stdFrame3
    tripleProduct3 (c Real.pi + (2 * helixKappa θ ψ)⁻¹ • X Real.pi 1)
      (stdFrame3 1) ((√2)⁻¹ • (X Real.pi 0 - X Real.pi 2)) = helixShootH θ ψ := by
  intro c X
  have hc : c Real.pi = helixCurve θ ψ Real.pi :=
    (helixCurve_eq_modifiedFrenetCurve hθ hψ0 hψ1 Real.pi).symm
  have hX : X Real.pi = helixFrame θ ψ Real.pi :=
    (helixFrame_eq_modifiedFrenetFrame hθ hψ0 hψ1 Real.pi).symm
  rw [hc, hX]
  have harg : helixOmega θ * (Real.pi - Real.pi / 2) = θ := by
    dsimp [helixOmega]; rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring]
    field_simp [Real.pi_ne_zero]
  have hsub : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
  have h10 : ⟪stdFrame3 0, stdFrame3 1⟫ = 0 := isRightHandedFrame3_stdFrame3.inner_t_n
  have h12 : ⟪stdFrame3 2, stdFrame3 1⟫ = 0 := isRightHandedFrame3_stdFrame3.inner_b_n
  have h02 : ⟪stdFrame3 0, stdFrame3 2⟫ = 0 := isRightHandedFrame3_stdFrame3.inner_t_b
  have h20 : ⟪stdFrame3 2, stdFrame3 0⟫ = 0 := isRightHandedFrame3_stdFrame3.inner_b_t
  have h00 : ⟪stdFrame3 0, stdFrame3 0⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, isRightHandedFrame3_stdFrame3.norm_t, one_pow]
  have h22 : ⟪stdFrame3 2, stdFrame3 2⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, isRightHandedFrame3_stdFrame3.norm_b, one_pow]
  have hU1_U1 : ⟪helixU1 ψ, helixU1 ψ⟫ = 1 := by
    simp only [helixU1, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, h00, h02, h20, h22]
    linarith [Real.cos_sq_add_sin_sq (helixGamma ψ)]
  have hU20_U20 : ⟪helixU20 ψ, helixU20 ψ⟫ = 1 := by
    simp only [helixU20, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h00, h02, h20, h22]
    linarith [Real.cos_sq_add_sin_sq (helixGamma ψ)]
  have hU1_U20 : ⟪helixU1 ψ, helixU20 ψ⟫ = 0 := by
    simp only [helixU1, helixU20, inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, h00, h02, h20, h22]
    ring
  have hU20_U1 : ⟪helixU20 ψ, helixU1 ψ⟫ = 0 := by rw [real_inner_comm, hU1_U20]
  have hU1_1 : ⟪helixU1 ψ, stdFrame3 1⟫ = 0 := by
    simp [helixU1, inner_add_left, real_inner_smul_left, h10, h12]
  have hU20_1 : ⟪helixU20 ψ, stdFrame3 1⟫ = 0 := by
    simp [helixU20, inner_sub_left, real_inner_smul_left, h10, h12]
  have h1_U1 : ⟪stdFrame3 1, helixU1 ψ⟫ = 0 := by rw [real_inner_comm, hU1_1]
  have h1_U20 : ⟪stdFrame3 1, helixU20 ψ⟫ = 0 := by rw [real_inner_comm, hU20_1]
  have hcrU1 : cross3 (stdFrame3 1) (helixU1 ψ) = helixU20 ψ := by
    simp only [helixU1, helixU20, cross3_add_right, cross3_smul_right,
      isRightHandedFrame3_stdFrame3.cross3_n_t, isRightHandedFrame3_stdFrame3.cross3_n_b]
    module
  have hcrU20 : cross3 (stdFrame3 1) (helixU20 ψ) = -helixU1 ψ := by
    simp only [helixU1, helixU20, cross3_sub_right, cross3_smul_right,
      isRightHandedFrame3_stdFrame3.cross3_n_t, isRightHandedFrame3_stdFrame3.cross3_n_b]
    module
  have hcr11 : cross3 (stdFrame3 1) (stdFrame3 1) = 0 := cross3_self _
  have hcr_e : cross3 (stdFrame3 1)
      ((√2)⁻¹ • (helixFrame θ ψ Real.pi 0 - helixFrame θ ψ Real.pi 2)) =
      -((Real.cos ψ * Real.cos θ) • helixU1 ψ + Real.sin ψ • helixU20 ψ) := by
    have hadd_sc : Real.sin (helixGamma ψ) + Real.cos (helixGamma ψ) = √2 * Real.cos ψ := by
      rw [sin_helixGamma_eq, cos_helixGamma_eq]
      have h2 : (√2)⁻¹ * 2 = √2 := by
        have h := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        field_simp; linarith
      calc
        (√2)⁻¹ * (Real.cos ψ + Real.sin ψ) + (√2)⁻¹ * (Real.cos ψ - Real.sin ψ)
          = ((√2)⁻¹ * 2) * Real.cos ψ := by ring
        _ = √2 * Real.cos ψ := by rw [h2]
    have hsub_sc : Real.sin (helixGamma ψ) - Real.cos (helixGamma ψ) = √2 * Real.sin ψ := by
      rw [sin_helixGamma_eq, cos_helixGamma_eq]
      have h2 : (√2)⁻¹ * 2 = √2 := by
        have h := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        field_simp; linarith
      calc
        (√2)⁻¹ * (Real.cos ψ + Real.sin ψ) - (√2)⁻¹ * (Real.cos ψ - Real.sin ψ)
          = ((√2)⁻¹ * 2) * Real.sin ψ := by ring
        _ = √2 * Real.sin ψ := by rw [h2]
    have hinv_rt2 : (√2)⁻¹ * √2 = 1 := inv_mul_cancel₀ (by positivity)
    have hfr0 : helixFrame θ ψ Real.pi 0 =
        Real.cos (helixGamma ψ) • helixU1 ψ +
          Real.sin (helixGamma ψ) • (Real.cos θ • helixU20 ψ + Real.sin θ • stdFrame3 1) := by
      dsimp [helixFrame, helixU2]; rw [harg]
    have hfr2 : helixFrame θ ψ Real.pi 2 =
        Real.sin (helixGamma ψ) • helixU1 ψ -
          Real.cos (helixGamma ψ) • (Real.cos θ • helixU20 ψ + Real.sin θ • stdFrame3 1) := by
      dsimp [helixFrame, helixU2]; rw [harg]
    rw [hfr0, hfr2, cross3_smul_right, cross3_sub_right, cross3_add_right, cross3_sub_right,
      cross3_smul_right, cross3_smul_right, cross3_smul_right, cross3_smul_right,
      cross3_add_right, cross3_smul_right, cross3_smul_right, hcrU1, hcrU20, hcr11]
    calc
      (√2)⁻¹ • (Real.cos (helixGamma ψ) • helixU20 ψ +
            Real.sin (helixGamma ψ) • (Real.cos θ • -helixU1 ψ + Real.sin θ • 0) -
          (Real.sin (helixGamma ψ) • helixU20 ψ -
            Real.cos (helixGamma ψ) • (Real.cos θ • -helixU1 ψ + Real.sin θ • 0)))
        = -(((√2)⁻¹ * ((Real.sin (helixGamma ψ) + Real.cos (helixGamma ψ)) * Real.cos θ)) •
            helixU1 ψ +
            ((√2)⁻¹ * (Real.sin (helixGamma ψ) - Real.cos (helixGamma ψ))) • helixU20 ψ) := by
          module
      _ = -(((√2)⁻¹ * (√2 * Real.cos ψ * Real.cos θ)) • helixU1 ψ +
            ((√2)⁻¹ * (√2 * Real.sin ψ)) • helixU20 ψ) := by
          rw [hadd_sc, hsub_sc]
      _ = -((Real.cos ψ * Real.cos θ) • helixU1 ψ + Real.sin ψ • helixU20 ψ) := by
          rw [← mul_assoc (√2)⁻¹, ← mul_assoc (√2)⁻¹, hinv_rt2, one_mul]
          congr 2; rw [← mul_assoc, hinv_rt2, one_mul]
  have harg2 : helixOmega θ * (Real.pi / 2) = θ := by rw [← hsub, harg]
  have hm_eq : helixCurve θ ψ Real.pi + (2 * helixKappa θ ψ)⁻¹ • helixFrame θ ψ Real.pi 1 =
      (helixLam ψ * Real.cos (helixGamma ψ) * (Real.pi / 2)) • helixU1 ψ +
        (helixLam ψ * Real.sin (helixGamma ψ) * (Real.sin θ / helixOmega θ) -
          (2 * helixKappa θ ψ)⁻¹ * Real.sin θ) • helixU20 ψ +
        (helixLam ψ * Real.sin (helixGamma ψ) * ((1 - Real.cos θ) / helixOmega θ) +
          (2 * helixKappa θ ψ)⁻¹ * Real.cos θ) • stdFrame3 1 := by
    dsimp [helixCurve, helixFrame]
    rw [hsub, harg2]
    module
  rw [tripleProduct3_def, hcr_e, hm_eq, inner_neg_right]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hU1_U1, hU20_U20, hU1_U20, hU20_U1, h1_U1, h1_U20, mul_one, mul_zero, add_zero, zero_add]
  have hsγ := sin_helixGamma_pos hψ0 hψ1
  have hcγ := cos_helixGamma_pos hψ0 hψ1
  have hcos2 : 0 < Real.cos (2 * ψ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsq : Real.cos (2 * ψ) = 2 * Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ) :=
    (two_mul_sin_helixGamma_mul_cos_helixGamma ψ).symm
  have hsin2 : Real.sin (2 * ψ) = Real.sin (helixGamma ψ) ^ 2 - Real.cos (helixGamma ψ) ^ 2 :=
    (sin_helixGamma_sq_sub_cos_helixGamma_sq ψ).symm
  have hprod_sqrt :
      √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ)) = √(Real.cos (2 * ψ)) / √2 := by
    rw [← Real.sqrt_div hcos2.le]
    congr 1; rw [hsq]; ring
  have hlam_cos : helixLam ψ * Real.cos (helixGamma ψ) = √(Real.cos (2 * ψ)) / √2 := by
    dsimp [helixLam]
    calc
      √(Real.sin (helixGamma ψ) / Real.cos (helixGamma ψ)) * Real.cos (helixGamma ψ)
        = √(Real.sin (helixGamma ψ) / Real.cos (helixGamma ψ)) *
            √(Real.cos (helixGamma ψ) ^ 2) := by rw [Real.sqrt_sq hcγ.le]
      _ = √((Real.sin (helixGamma ψ) / Real.cos (helixGamma ψ)) *
            Real.cos (helixGamma ψ) ^ 2) :=
          (Real.sqrt_mul (div_nonneg hsγ.le hcγ.le) _).symm
      _ = √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ)) := by
          congr 1; field_simp [hcγ.ne']
      _ = √(Real.cos (2 * ψ)) / √2 := hprod_sqrt
  have hlam_sin :
      helixLam ψ * Real.sin (helixGamma ψ) -
        (2 * √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ)))⁻¹ =
      Real.sin (2 * ψ) / (√2 * √(Real.cos (2 * ψ))) := by
    have hlam_eq : helixLam ψ * Real.sin (helixGamma ψ) =
        Real.sin (helixGamma ψ) ^ 2 / √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ)) := by
      dsimp [helixLam]
      have hs_pos : 0 < √(Real.sin (helixGamma ψ)) := Real.sqrt_pos.mpr hsγ
      have hc_pos : 0 < √(Real.cos (helixGamma ψ)) := Real.sqrt_pos.mpr hcγ
      rw [Real.sqrt_div hsγ.le, Real.sqrt_mul hsγ.le]
      calc
        √(Real.sin (helixGamma ψ)) / √(Real.cos (helixGamma ψ)) * Real.sin (helixGamma ψ)
          = (√(Real.sin (helixGamma ψ)) ^ 2 * Real.sin (helixGamma ψ)) /
              (√(Real.sin (helixGamma ψ)) * √(Real.cos (helixGamma ψ))) := by
              field_simp [hs_pos.ne', hc_pos.ne']
        _ = (Real.sin (helixGamma ψ) * Real.sin (helixGamma ψ)) /
              (√(Real.sin (helixGamma ψ)) * √(Real.cos (helixGamma ψ))) := by
              rw [Real.sq_sqrt hsγ.le]
        _ = Real.sin (helixGamma ψ) ^ 2 /
              (√(Real.sin (helixGamma ψ)) * √(Real.cos (helixGamma ψ))) := by ring
    rw [hlam_eq, hprod_sqrt]
    have hsc1 : Real.cos (helixGamma ψ) ^ 2 + Real.sin (helixGamma ψ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    have hnum : 2 * Real.sin (helixGamma ψ) ^ 2 - 1 = Real.sin (2 * ψ) := by
      linarith [hsc1, hsin2]
    have hcos2ne : √(Real.cos (2 * ψ)) ≠ 0 := (Real.sqrt_pos.mpr hcos2).ne'
    have h2ne : (√2 : ℝ) ≠ 0 := by positivity
    have hrt2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc
      Real.sin (helixGamma ψ) ^ 2 / (√(Real.cos (2 * ψ)) / √2) -
          (2 * (√(Real.cos (2 * ψ)) / √2))⁻¹
        = (√2 ^ 2 * Real.sin (helixGamma ψ) ^ 2 - 1) / (√2 * √(Real.cos (2 * ψ))) := by
            field_simp [hcos2ne, h2ne]; linarith
      _ = (2 * Real.sin (helixGamma ψ) ^ 2 - 1) / (√2 * √(Real.cos (2 * ψ))) := by rw [hrt2]
      _ = Real.sin (2 * ψ) / (√2 * √(Real.cos (2 * ψ))) := by rw [hnum]
  have hcoeff20 :
      helixLam ψ * Real.sin (helixGamma ψ) * (Real.sin θ / helixOmega θ) -
        (2 * helixKappa θ ψ)⁻¹ * Real.sin θ =
      (Real.pi / (2 * √2)) * (Real.sin (2 * ψ) / (θ * √(Real.cos (2 * ψ))) * Real.sin θ) := by
    have hω_eq : (helixOmega θ)⁻¹ = Real.pi / (2 * θ) := by
      dsimp [helixOmega]; field_simp [hθ.ne', Real.pi_ne_zero]
    have hkap_eq : (2 * helixKappa θ ψ)⁻¹ =
        (Real.pi / (2 * θ)) * (2 * √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ)))⁻¹ := by
      dsimp [helixKappa, helixOmega]
      rw [show 2 * ((2 * θ / Real.pi) * √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ))) =
        (2 * θ / Real.pi) * (2 * √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ))) by ring]
      rw [mul_inv, show (2 * θ / Real.pi)⁻¹ = Real.pi / (2 * θ) by
        field_simp [hθ.ne', Real.pi_ne_zero]]
    calc
      helixLam ψ * Real.sin (helixGamma ψ) * (Real.sin θ / helixOmega θ) -
          (2 * helixKappa θ ψ)⁻¹ * Real.sin θ
        = (Real.pi / (2 * θ)) * Real.sin θ *
            (helixLam ψ * Real.sin (helixGamma ψ) -
              (2 * √(Real.sin (helixGamma ψ) * Real.cos (helixGamma ψ)))⁻¹) := by
            rw [div_eq_mul_inv, hω_eq, hkap_eq]; ring
      _ = (Real.pi / (2 * θ)) * Real.sin θ *
            (Real.sin (2 * ψ) / (√2 * √(Real.cos (2 * ψ)))) := by rw [hlam_sin]
      _ = (Real.pi / (2 * √2)) *
            (Real.sin (2 * ψ) / (θ * √(Real.cos (2 * ψ))) * Real.sin θ) := by
            ring
  rw [hlam_cos, hcoeff20, helixShootH]
  have h2ne : (√2 : ℝ) ≠ 0 := by positivity
  field_simp [h2ne]
  ring

end ExactHelix

end Papers.arxiv_2102_00832

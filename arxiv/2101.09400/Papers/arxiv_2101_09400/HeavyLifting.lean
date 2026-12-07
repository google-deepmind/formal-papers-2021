module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Arango, "Oscillation time and damping
   coefficients in a nonlinear pendulum", arXiv:2101.09400, https://arxiv.org/abs/2101.09400.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2101_09400.HalfPeriodAsymptotics
public import Papers.arxiv_2101_09400.Variational

/-!
# Third-Order Conservative Trajectory and Variational Profiles (`eq:X`, `lemm: heavy-lifting`)

This module defines and evaluates the explicit conservative (`α = 0`) trajectory and variational
profiles used in Lemma 3.1 (`lemm: heavy-lifting`, `main.tex` lines 257–308) of Jaime Arango,
*Oscillation time and damping coefficients in a nonlinear pendulum* (`arXiv:2101.09400v2`):

1. **Conservative variational profiles (`X₁, V₁, V₂, V₃`)**: `varLeadingX`, `varLeadingV`,
   `varSecondV` (`main.tex` lines 269, 287–294), and the omitted third-order velocity-perturbation
   profile `varThirdV` (whose `-2 * v₃(s)` contribution in `eqn:var-par2` repairs `eq:X` and the
   cubic coefficient in Lemma 3.1).
2. **Closed-form half-period evaluations**: `varSecondV_pi` (`9 * a * x₀ ^ 3 * π ^ 2 / 16`) and
   `varThirdV_pi` (`3 * a * x₀ ^ 3 * π ^ 2 / 16`).
3. **Fourth-order trajectory expansion**: `conservative_fourth_order_trajectory`, establishing
   `x(t, x₀, 0) = x₀ cos t + x₃(t) + O(|x₀| ^ 5)` and
   `v(t, x₀, 0) = -x₀ sin t + v₃(t) + O(|x₀| ^ 5)` on `[0, 2π]`.
-/

namespace Papers.arxiv_2101_09400

@[expose] public section

open Set Real MeasureTheory intervalIntegral
open scoped Topology

/-! ### 1. Explicit Conservative Variational Profiles (`X₁, V₁, V₂, V₃`) -/

/-- Leading-order conservative variational displacement `X₁(t) = x₀ (-t cos t + sin t)`
(`main.tex` line 269). -/
noncomputable def varLeadingX (x₀ t : ℝ) : ℝ :=
  x₀ * (-t * Real.cos t + Real.sin t)

theorem varLeadingX_def (x₀ t : ℝ) :
    varLeadingX x₀ t = x₀ * (-t * Real.cos t + Real.sin t) := rfl

/-- Leading-order conservative variational velocity `V₁(t) = x₀ t sin t` (`main.tex` line 287). -/
noncomputable def varLeadingV (x₀ t : ℝ) : ℝ :=
  x₀ * t * Real.sin t

theorem varLeadingV_def (x₀ t : ℝ) :
    varLeadingV x₀ t = x₀ * t * Real.sin t := rfl

/-- Second-order conservative variational velocity profile `V₂(t)` from `3 a x₀² G(x) X₁`
(`main.tex` lines 291–293). -/
noncomputable def varSecondV (a x₀ t : ℝ) : ℝ :=
  3 * a * x₀ ^ 3 *
    (-(1 / 32) * (6 * t ^ 2 + 5) * Real.cos t - (3 / 32) * t * Real.sin (3 * t) -
      (1 / 16) * t * Real.sin t - (17 / 128) * Real.cos (3 * t) + (37 / 128) * Real.cos t)

theorem varSecondV_def (a x₀ t : ℝ) :
    varSecondV a x₀ t =
      3 * a * x₀ ^ 3 *
        (-(1 / 32) * (6 * t ^ 2 + 5) * Real.cos t - (3 / 32) * t * Real.sin (3 * t) -
          (1 / 16) * t * Real.sin t - (17 / 128) * Real.cos (3 * t) + (37 / 128) * Real.cos t) :=
  rfl

/-- Third-order conservative trajectory profile `x₃(t)` solving `x₃'' + x₃ = cos³ t` with
`x₃(0) = x₃'(0) = 0`. -/
noncomputable def conservativeCubicX (t : ℝ) : ℝ :=
  (3 / 8) * t * Real.sin t + (1 / 32) * (Real.cos t - Real.cos (3 * t))

/-- Third-order conservative velocity profile `v₃(t) = x₃'(t)`. -/
noncomputable def conservativeCubicV (t : ℝ) : ℝ :=
  (11 / 32) * Real.sin t + (3 / 8) * t * Real.cos t + (3 / 32) * Real.sin (3 * t)

theorem conservativeCubicV_def (t : ℝ) :
    conservativeCubicV t =
      (11 / 32) * Real.sin t + (3 / 8) * t * Real.cos t + (3 / 32) * Real.sin (3 * t) := rfl

/-- Third-order conservative variational velocity profile
`V₃(t) = -2 a x₀³ ∫_0^t cos(t - s) v₃(s) ds` arising from the `O(x₀³)` term in `-2 v(s)`. -/
noncomputable def varThirdV (a x₀ t : ℝ) : ℝ :=
  -2 * a * x₀ ^ 3 *
    ((3 / 32) * t ^ 2 * Real.cos t + (9 / 256) * Real.cos t +
      (17 / 64) * t * Real.sin t - (9 / 256) * Real.cos (3 * t))

theorem varThirdV_def (a x₀ t : ℝ) :
    varThirdV a x₀ t =
      -2 * a * x₀ ^ 3 *
        ((3 / 32) * t ^ 2 * Real.cos t + (9 / 256) * Real.cos t +
          (17 / 64) * t * Real.sin t - (9 / 256) * Real.cos (3 * t)) := rfl

theorem varSecondV_pi (a x₀ : ℝ) :
    varSecondV a x₀ Real.pi = 9 * a * x₀ ^ 3 * Real.pi ^ 2 / 16 := by
  dsimp [varSecondV]
  have h3pi : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
  rw [h3pi, Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi, Real.sin_pi]
  ring

theorem varThirdV_pi (a x₀ : ℝ) :
    varThirdV a x₀ Real.pi = 3 * a * x₀ ^ 3 * Real.pi ^ 2 / 16 := by
  dsimp [varThirdV]
  have h3pi : 3 * Real.pi = Real.pi + 2 * Real.pi := by ring
  rw [h3pi, Real.cos_add_two_pi, Real.cos_pi, Real.sin_pi]
  ring

private lemma hasDerivAt_cos_three (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (3 * s)) (-3 * Real.sin (3 * t)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cos (3 * t)).comp t h

private lemma hasDerivAt_sin_three (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (3 * s)) (3 * Real.cos (3 * t)) t := by
  have h : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 t := by
    simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (3 * t)).comp t h

/-- Unique harmonic-oscillator comparison at `α = 0`: if `y(0) = 0`, `y'(0) = 0`, and
`y''(t) + y(t) = g(t)` on `ℝ`, then `y(t) = ∫_0^t sin(t - s) g(s) ds` and
`y'(t) = ∫_0^t cos(t - s) g(s) ds`. -/
private lemma harmonic_zero_eq_integral {y y' g : ℝ → ℝ}
    (hg : Continuous g) (hy0 : y 0 = 0) (hy'0 : y' 0 = 0)
    (hdy : ∀ t, HasDerivAt y (y' t) t)
    (hdy' : ∀ t, HasDerivAt y' (-y t + g t) t) (t : ℝ) :
    y t = ∫ s in (0 : ℝ)..t, Real.sin (t - s) * g s ∧
    y' t = ∫ s in (0 : ℝ)..t, Real.cos (t - s) * g s := by
  have h1 : ∀ s, HasDerivAt (fun τ ↦ y τ - duhamelForcedX 0 g τ)
      (y' s - duhamelForcedV 0 g s) s :=
    fun s ↦ (hdy s).sub (hasDerivAt_duhamelForcedX (by norm_num) zero_lt_one hg s)
  have h2 : ∀ s, HasDerivAt (fun τ ↦ y' τ - duhamelForcedV 0 g τ)
      (-(y s - duhamelForcedX 0 g s)) s := by
    intro s
    have hd := (hdy' s).sub (hasDerivAt_duhamelForcedV (by norm_num) zero_lt_one hg s)
    exact hd.congr_deriv (by ring)
  let E (r : ℝ) : ℝ := (y r - duhamelForcedX 0 g r) ^ 2 + (y' r - duhamelForcedV 0 g r) ^ 2
  have hE_deriv : ∀ τ, HasDerivAt E 0 τ := by
    intro τ
    convert ((h1 τ).pow 2).add ((h2 τ).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hE0 : E 0 = 0 := by
    simp [E, hy0, hy'0, duhamelForcedX_zero, duhamelForcedV_zero]
  have hEt : E t = 0 := by
    rcases eq_or_ne t 0 with rfl | hne
    · exact hE0
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ (0 : ℝ)) hlt
          (fun r _ ↦ (hE_deriv r).continuousAt.continuousWithinAt)
          (fun r _ ↦ hE_deriv r)
        have hsub : E 0 - E t = 0 :=
          (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne')
        linarith
      · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope E (fun _ ↦ (0 : ℝ)) hgt
          (fun r _ ↦ (hE_deriv r).continuousAt.continuousWithinAt)
          (fun r _ ↦ hE_deriv r)
        have hsub : E t - E 0 = 0 :=
          (div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hgt.ne')
        linarith
  dsimp [E] at hEt
  have hy_eq : y t = duhamelForcedX 0 g t :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y' t - duhamelForcedV 0 g t)]))
  have hy'_eq : y' t = duhamelForcedV 0 g t :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (y t - duhamelForcedX 0 g t)]))
  rw [duhamelForcedX_eq_integral (by norm_num) zero_lt_one hg t] at hy_eq
  rw [duhamelForcedV_eq_integral (by norm_num) zero_lt_one hg t] at hy'_eq
  have hw : underdampedFreq 0 = 1 := by simp [underdampedFreq_def]
  rw [hw] at hy_eq hy'_eq
  simpa using And.intro hy_eq hy'_eq

/-- Convolution identities for `varLeadingX` and `varLeadingV`. -/
theorem varLeading_eq_integral (x₀ t : ℝ) :
    varLeadingX x₀ t = ∫ s in (0 : ℝ)..t, Real.sin (t - s) * (-2 * (-x₀ * Real.sin s)) ∧
    varLeadingV x₀ t = ∫ s in (0 : ℝ)..t, Real.cos (t - s) * (-2 * (-x₀ * Real.sin s)) := by
  have hd1 : ∀ s, HasDerivAt (varLeadingX x₀) (varLeadingV x₀ s) s := by
    intro s
    have h1 :=
      (((hasDerivAt_id s).neg.fun_mul (Real.hasDerivAt_cos s)).fun_add
        (Real.hasDerivAt_sin s)).const_mul x₀
    exact h1.congr_deriv (by dsimp [varLeadingV, id]; ring)
  have hd2 : ∀ s, HasDerivAt (varLeadingV x₀)
      (-varLeadingX x₀ s + (-2 * (-x₀ * Real.sin s))) s := by
    intro s
    have h1 := ((hasDerivAt_id s).const_mul x₀).fun_mul (Real.hasDerivAt_sin s)
    exact h1.congr_deriv (by dsimp [varLeadingX, id]; ring)
  exact harmonic_zero_eq_integral (by fun_prop)
    (by simp [varLeadingX]) (by simp [varLeadingV]) hd1 hd2 t

/-- Convolution identity for `varSecondV`. -/
theorem varSecondV_eq_integral (a x₀ t : ℝ) :
    varSecondV a x₀ t =
      3 * a * x₀ ^ 2 * ∫ s in (0 : ℝ)..t,
        Real.cos (t - s) * Real.cos s ^ 2 * varLeadingX x₀ s := by
  let Q (s : ℝ) : ℝ :=
    -(3 / 16) * s ^ 2 * Real.sin s - (5 / 16) * s * Real.cos s +
      (1 / 32) * s * Real.cos (3 * s) - (7 / 128) * Real.sin (3 * s) + (57 / 128) * Real.sin s
  let P (s : ℝ) : ℝ :=
    -(1 / 32) * (6 * s ^ 2 + 5) * Real.cos s - (3 / 32) * s * Real.sin (3 * s) -
      (1 / 16) * s * Real.sin s - (17 / 128) * Real.cos (3 * s) + (37 / 128) * Real.cos s
  have hQ0 : Q 0 = 0 := by simp [Q]
  have hP0 : P 0 = 0 := by dsimp [P]; simp; ring
  have hdQ : ∀ s, HasDerivAt Q (P s) s := by
    intro s
    have ht1 := (((hasDerivAt_id s).pow 2).const_mul (-(3 / 16))).fun_mul (Real.hasDerivAt_sin s)
    have ht2 := ((hasDerivAt_id s).const_mul (5 / 16)).fun_mul (Real.hasDerivAt_cos s)
    have ht3 := ((hasDerivAt_id s).const_mul (1 / 32)).fun_mul (hasDerivAt_cos_three s)
    have ht4 := (hasDerivAt_sin_three s).const_mul (7 / 128)
    have ht5 := (Real.hasDerivAt_sin s).const_mul (57 / 128)
    exact ((((ht1.fun_sub ht2).fun_add ht3).fun_sub ht4).fun_add ht5).congr_deriv
      (by dsimp [P, id]; ring)
  have hdP : ∀ s, HasDerivAt P (-Q s + Real.cos s ^ 2 * (-s * Real.cos s + Real.sin s)) s := by
    intro s
    have ht1 :=
      (((hasDerivAt_id s).pow 2 |>.const_mul 6 |>.add_const 5).const_mul (-(1 / 32))).fun_mul
        (Real.hasDerivAt_cos s)
    have ht2 := ((hasDerivAt_id s).const_mul (3 / 32)).fun_mul (hasDerivAt_sin_three s)
    have ht3 := ((hasDerivAt_id s).const_mul (1 / 16)).fun_mul (Real.hasDerivAt_sin s)
    have ht4 := (hasDerivAt_cos_three s).const_mul (17 / 128)
    have ht5 := (Real.hasDerivAt_cos s).const_mul (37 / 128)
    refine ((((ht1.fun_sub ht2).fun_sub ht3).fun_sub ht4).fun_add ht5).congr_deriv ?_
    have hc3 : Real.cos (3 * s) = 4 * Real.cos s ^ 3 - 3 * Real.cos s := Real.cos_three_mul s
    have hs3 : Real.sin (3 * s) = 3 * Real.sin s - 4 * Real.sin s ^ 3 := Real.sin_three_mul s
    have hs2 : Real.sin s ^ 2 = 1 - Real.cos s ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq s]
    have hs3p : Real.sin s ^ 3 = Real.sin s * (1 - Real.cos s ^ 2) := by
      linear_combination Real.sin s * hs2
    dsimp [Q, id]
    rw [hc3, hs3, hs3p]
    ring
  have hP_int := (harmonic_zero_eq_integral (by fun_prop) hQ0 hP0 hdQ hdP t).2
  dsimp [varSecondV, varLeadingX]
  change 3 * a * x₀ ^ 3 * P t = _
  rw [hP_int, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply integral_congr; intro s _; ring

/-- Convolution identities for `conservativeCubicX`, `conservativeCubicV`, and `varThirdV`. -/
theorem cubic_and_varThirdV_eq_integral (a x₀ t : ℝ) :
    conservativeCubicX t = ∫ s in (0 : ℝ)..t, Real.sin (t - s) * Real.cos s ^ 3 ∧
    conservativeCubicV t = ∫ s in (0 : ℝ)..t, Real.cos (t - s) * Real.cos s ^ 3 ∧
    varThirdV a x₀ t =
      -2 * a * x₀ ^ 3 * ∫ s in (0 : ℝ)..t, Real.cos (t - s) * conservativeCubicV s := by
  have hd_cx : ∀ s, HasDerivAt conservativeCubicX (conservativeCubicV s) s := by
    intro s
    have ht1 := ((hasDerivAt_id s).const_mul (3 / 8)).fun_mul (Real.hasDerivAt_sin s)
    have ht2 := ((Real.hasDerivAt_cos s).fun_sub (hasDerivAt_cos_three s)).const_mul (1 / 32)
    exact (ht1.fun_add ht2).congr_deriv (by dsimp [conservativeCubicV, id]; ring)
  have hd_cv : ∀ s, HasDerivAt conservativeCubicV
      (-conservativeCubicX s + Real.cos s ^ 3) s := by
    intro s
    have ht1 := (Real.hasDerivAt_sin s).const_mul (11 / 32)
    have ht2 := ((hasDerivAt_id s).const_mul (3 / 8)).fun_mul (Real.hasDerivAt_cos s)
    have ht3 := (hasDerivAt_sin_three s).const_mul (3 / 32)
    refine ((ht1.fun_add ht2).fun_add ht3).congr_deriv ?_
    have hc3 : Real.cos (3 * s) = 4 * Real.cos s ^ 3 - 3 * Real.cos s := Real.cos_three_mul s
    dsimp [conservativeCubicX, id]
    rw [hc3]
    ring
  have hc_int := harmonic_zero_eq_integral (by fun_prop)
    (by simp [conservativeCubicX]) (by simp [conservativeCubicV]) hd_cx hd_cv t
  let W (s : ℝ) : ℝ :=
    (3 / 32) * s ^ 2 * Real.sin s - (5 / 64) * s * Real.cos s -
      (3 / 256) * Real.sin (3 * s) + (29 / 256) * Real.sin s
  let W' (s : ℝ) : ℝ :=
    (3 / 32) * s ^ 2 * Real.cos s + (9 / 256) * Real.cos s +
      (17 / 64) * s * Real.sin s - (9 / 256) * Real.cos (3 * s)
  have hdW : ∀ s, HasDerivAt W (W' s) s := by
    intro s
    have ht1 := (((hasDerivAt_id s).pow 2).const_mul (3 / 32)).fun_mul (Real.hasDerivAt_sin s)
    have ht2 := ((hasDerivAt_id s).const_mul (5 / 64)).fun_mul (Real.hasDerivAt_cos s)
    have ht3 := (hasDerivAt_sin_three s).const_mul (3 / 256)
    have ht4 := (Real.hasDerivAt_sin s).const_mul (29 / 256)
    exact (((ht1.fun_sub ht2).fun_sub ht3).fun_add ht4).congr_deriv (by dsimp [W', id]; ring)
  have hdW' : ∀ s, HasDerivAt W' (-W s + conservativeCubicV s) s := by
    intro s
    have ht1 := (((hasDerivAt_id s).pow 2).const_mul (3 / 32)).fun_mul (Real.hasDerivAt_cos s)
    have ht2 := (Real.hasDerivAt_cos s).const_mul (9 / 256)
    have ht3 := ((hasDerivAt_id s).const_mul (17 / 64)).fun_mul (Real.hasDerivAt_sin s)
    have ht4 := (hasDerivAt_cos_three s).const_mul (9 / 256)
    exact (((ht1.fun_add ht2).fun_add ht3).fun_sub ht4).congr_deriv
      (by dsimp [W, conservativeCubicV, id]; ring)
  have hW_int := (harmonic_zero_eq_integral (by unfold conservativeCubicV; fun_prop)
    (by simp [W]) (by simp [W']) hdW hdW' t).2
  refine ⟨hc_int.1, hc_int.2, ?_⟩
  dsimp [varThirdV]
  change -2 * a * x₀ ^ 3 * W' t = _
  rw [hW_int]

/-! ### 2. Fourth-Order Conservative Trajectory Refinement on `[0, 2π]` -/

/-- Fourth-order refinement of the conservative trajectory `(x(t, x₀, 0), v(t, x₀, 0))` on
`[0, 2π]`: `x(t) = x₀ cos t + a x₀³ x₃(t) + O(x₀⁴)` and
`v(t) = -x₀ sin t + a x₀³ v₃(t) + O(x₀⁴)`. -/
theorem conservative_fourth_order_trajectory {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∃ C₄ ≥ 0, ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ δ → ∀ t ∈ Icc 0 (2 * Real.pi),
      |pendulumX f x₀ 0 t - (x₀ * Real.cos t + a * x₀ ^ 3 * conservativeCubicX t)| ≤
        C₄ * x₀ ^ 4 ∧
      |pendulumV f x₀ 0 t - (-x₀ * Real.sin t + a * x₀ ^ 3 * conservativeCubicV t)| ≤
        C₄ * x₀ ^ 4 := by
  obtain ⟨ε₀, hε₀, C, hC, hε₀_le1, hloc₀⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc₀ u hu).2.1)
  obtain ⟨δ_rem, hδ_rem, C_rem, hC_rem, hrem⟩ :=
    conservative_small_amplitude_estimate hf (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  obtain ⟨δ_vp, hδ_vp, hvp_all⟩ := pendulum_variation_of_parameters hf le_rfl zero_lt_one
  have ha : 0 < a := hf.2.1
  let δ := min (min δ_stab δ_rem) δ_vp
  let C₄ := 2 * Real.pi * (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1))
  refine ⟨δ, lt_min (lt_min hδ_stab hδ_rem) hδ_vp, C₄, by positivity, fun x₀ hx₀0 hx₀ t ht ↦ ?_⟩
  have hx₀_abs : |x₀| ≤ δ := by rwa [abs_of_nonneg hx₀0]
  obtain ⟨hx0, hv0, hsol, hbound⟩ :=
    hstab x₀ (hx₀_abs.trans ((min_le_left _ _).trans (min_le_left _ _))) 0 le_rfl
  have hvp := hvp_all x₀ (hx₀_abs.trans (min_le_right _ _)) t ht.1
  have hw : underdampedFreq 0 = 1 := by simp [underdampedFreq_def]
  have hx_int : pendulumX f x₀ 0 t =
      x₀ * Real.cos t - ∫ s in (0 : ℝ)..t,
        Real.sin (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)) := by
    have h := hvp.1
    simp only [linearPendulumX_def] at h
    rw [hw] at h
    simp only [one_div, inv_one, one_mul, zero_mul, neg_zero, Real.exp_zero, add_zero] at h
    linarith [show Real.cos t * x₀ = x₀ * Real.cos t by ring]
  have hv_int : pendulumV f x₀ 0 t =
      -x₀ * Real.sin t - ∫ s in (0 : ℝ)..t,
        Real.cos (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)) := by
    have h := hvp.2
    simp only [linearPendulumV_def] at h
    rw [hw] at h
    simp only [one_div, inv_one, one_mul, zero_mul, neg_zero, Real.exp_zero, sub_zero] at h
    linarith [show -x₀ * Real.sin t = -(Real.sin t * x₀) by ring]
  obtain ⟨hcx, hcv, _⟩ := cubic_and_varThirdV_eq_integral a x₀ t
  have hx_contOn : ContinuousOn (pendulumX f x₀ 0) (Icc 0 t) :=
    fun s hs ↦ (hsol s hs.1).continuousAt.fst.continuousWithinAt
  have h_pt_bound : ∀ s ∈ Icc 0 t,
      |pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s) + a * x₀ ^ 3 * Real.cos s ^ 3| ≤
        (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4 := by
    intro s hs
    have hs2pi : s ∈ Icc 0 (2 * Real.pi) := ⟨hs.1, hs.2.trans ht.2⟩
    set xs := pendulumX f x₀ 0 s
    have hxs_le : |xs| ≤ Real.sqrt 3 * x₀ := by
      have hE := energy_eq_initial_of_nonneg hf.1.continuous hsol hs.1
      have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
        (fun u hu ↦ (hloc₀ u hu).2.1) (hbound s hs.1).1.le).1
      have hpot0 := (potential_bounds_of_abs_le_half hf.1.continuous
        (fun u hu ↦ (hloc₀ u hu).2.1) (hbound 0 le_rfl).1.le).2
      simp only [pendulumEnergy_def] at hE; rw [hx0, hv0] at hE; rw [hx0] at hpot0
      have hv_nn : 0 ≤ pendulumV f x₀ 0 s ^ 2 / 2 := by positivity
      have hsq : xs ^ 2 ≤ 3 * x₀ ^ 2 := by linarith
      have hsq2 : xs ^ 2 ≤ (Real.sqrt 3 * x₀) ^ 2 := by
        calc xs ^ 2 ≤ 3 * x₀ ^ 2 := hsq
          _ = Real.sqrt 3 ^ 2 * x₀ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = (Real.sqrt 3 * x₀) ^ 2 := by ring
      have habs := sq_le_sq.mp hsq2
      rwa [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 * x₀)] at habs
    have hR1 := (hrem x₀ (hx₀_abs.trans ((min_le_left _ _).trans (min_le_right _ _))) s hs2pi).1
    simp only [conservativeRemX_def] at hR1
    rw [abs_of_nonneg hx₀0] at hR1
    have hid : xs * f xs + a * x₀ ^ 3 * Real.cos s ^ 3 =
        xs * (f xs + a * xs ^ 2) -
          a * (xs - x₀ * Real.cos s) *
            (xs ^ 2 + xs * (x₀ * Real.cos s) + (x₀ * Real.cos s) ^ 2) := by ring
    rw [hid]
    have htri := abs_sub (xs * (f xs + a * xs ^ 2))
      (a * (xs - x₀ * Real.cos s) * (xs ^ 2 + xs * (x₀ * Real.cos s) + (x₀ * Real.cos s) ^ 2))
    have hrem_f := (hloc₀ xs (hbound s hs.1).1.le).2.2.2
    have hpow5 : |xs| ^ 5 ≤ 9 * x₀ ^ 4 := by
      have h1 : |xs| ≤ 1 := (hbound s hs.1).1.le.trans hε₀_le1
      have hxs_sq : xs ^ 2 ≤ 3 * x₀ ^ 2 := by
        calc xs ^ 2 = |xs| ^ 2 := (sq_abs xs).symm
          _ ≤ (Real.sqrt 3 * x₀) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg xs) hxs_le 2
          _ = 3 * x₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h4 : |xs| ^ 4 ≤ 9 * x₀ ^ 4 := by
        have : |xs| ^ 4 = (xs ^ 2) ^ 2 := by rw [← sq_abs xs]; ring
        rw [this]; nlinarith [sq_nonneg xs, sq_nonneg x₀]
      calc |xs| ^ 5 = |xs| * |xs| ^ 4 := by ring
        _ ≤ 1 * (9 * x₀ ^ 4) := mul_le_mul h1 h4 (by positivity) zero_le_one
        _ = 9 * x₀ ^ 4 := one_mul _
    have ht1 : |xs * (f xs + a * xs ^ 2)| ≤ 9 * C * x₀ ^ 4 := by
      rw [abs_mul]
      calc |xs| * |f xs + a * xs ^ 2| ≤ |xs| * (C * |xs| ^ 4) :=
            mul_le_mul_of_nonneg_left hrem_f (abs_nonneg xs)
        _ = C * |xs| ^ 5 := by ring
        _ ≤ C * (9 * x₀ ^ 4) := mul_le_mul_of_nonneg_left hpow5 hC
        _ = 9 * C * x₀ ^ 4 := by ring
    have hquad_le : |xs ^ 2 + xs * (x₀ * Real.cos s) + (x₀ * Real.cos s) ^ 2| ≤
        (9 + 3 * Real.sqrt 3 + 1) * x₀ ^ 2 := by
      have htri_q1 := abs_add_le (xs ^ 2 + xs * (x₀ * Real.cos s)) ((x₀ * Real.cos s) ^ 2)
      have htri_q2 := abs_add_le (xs ^ 2) (xs * (x₀ * Real.cos s))
      simp only [abs_sq, abs_mul, abs_of_nonneg hx₀0] at htri_q1 htri_q2
      have hc1 : |Real.cos s| ≤ 1 := Real.abs_cos_le_one s
      have hsq_le : |xs| ^ 2 ≤ 9 * x₀ ^ 2 := by
        calc |xs| ^ 2 ≤ (Real.sqrt 3 * x₀) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg xs) hxs_le 2
          _ = 3 * x₀ ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
          _ ≤ 9 * x₀ ^ 2 := by nlinarith [sq_nonneg x₀]
      have hmid_le : |xs| * (x₀ * |Real.cos s|) ≤ 3 * Real.sqrt 3 * x₀ ^ 2 := by
        have h1 : |xs| * (x₀ * |Real.cos s|) ≤ (Real.sqrt 3 * x₀) * (x₀ * 1) :=
          mul_le_mul hxs_le (mul_le_mul_of_nonneg_left hc1 hx₀0) (by positivity) (by positivity)
        have h2 : (Real.sqrt 3 * x₀) * (x₀ * 1) = Real.sqrt 3 * x₀ ^ 2 := by ring
        have h3 : Real.sqrt 3 * x₀ ^ 2 ≤ 3 * Real.sqrt 3 * x₀ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg 3]) (sq_nonneg x₀)
        exact h1.trans (h2.le.trans h3)
      have hcos_sq : (x₀ * |Real.cos s|) ^ 2 ≤ x₀ ^ 2 := by
        have h1 : x₀ * |Real.cos s| ≤ x₀ * 1 := mul_le_mul_of_nonneg_left hc1 hx₀0
        calc (x₀ * |Real.cos s|) ^ 2 ≤ (x₀ * 1) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h1 2
          _ = x₀ ^ 2 := by ring
      calc |xs ^ 2 + xs * (x₀ * Real.cos s) + (x₀ * Real.cos s) ^ 2|
        _ ≤ |xs ^ 2 + xs * (x₀ * Real.cos s)| + (x₀ * Real.cos s) ^ 2 := htri_q1
        _ ≤ xs ^ 2 + |xs| * (x₀ * |Real.cos s|) + (x₀ * Real.cos s) ^ 2 :=
            add_le_add htri_q2 le_rfl
        _ = |xs| ^ 2 + |xs| * (x₀ * |Real.cos s|) + (x₀ * |Real.cos s|) ^ 2 := by
            rw [sq_abs, mul_pow, mul_pow, sq_abs]
        _ ≤ 9 * x₀ ^ 2 + 3 * Real.sqrt 3 * x₀ ^ 2 + x₀ ^ 2 :=
            add_le_add (add_le_add hsq_le hmid_le) hcos_sq
        _ = (9 + 3 * Real.sqrt 3 + 1) * x₀ ^ 2 := by ring
    have hx₀_le1 : x₀ ≤ 1 := by
      have h0 := (hbound 0 le_rfl).1.le.trans hε₀_le1
      rwa [hx0, abs_of_nonneg hx₀0] at h0
    have ht2 : |a * (xs - x₀ * Real.cos s) *
        (xs ^ 2 + xs * (x₀ * Real.cos s) + (x₀ * Real.cos s) ^ 2)| ≤
        a * C_rem * (9 + 3 * Real.sqrt 3 + 1) * x₀ ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_pos ha]
      have h1 : a * |xs - x₀ * Real.cos s| *
          |xs ^ 2 + xs * (x₀ * Real.cos s) + (x₀ * Real.cos s) ^ 2| ≤
          a * (C_rem * x₀ ^ 3) * ((9 + 3 * Real.sqrt 3 + 1) * x₀ ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hR1 ha.le) hquad_le (abs_nonneg _) (by positivity)
      have h2 : a * (C_rem * x₀ ^ 3) * ((9 + 3 * Real.sqrt 3 + 1) * x₀ ^ 2) =
          (a * C_rem * (9 + 3 * Real.sqrt 3 + 1) * x₀) * x₀ ^ 4 := by ring
      have h3 : (a * C_rem * (9 + 3 * Real.sqrt 3 + 1) * x₀) * x₀ ^ 4 ≤
          (a * C_rem * (9 + 3 * Real.sqrt 3 + 1) * 1) * x₀ ^ 4 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hx₀_le1 (by positivity)) (by positivity)
      have h4 : (a * C_rem * (9 + 3 * Real.sqrt 3 + 1) * 1) * x₀ ^ 4 =
          a * C_rem * (9 + 3 * Real.sqrt 3 + 1) * x₀ ^ 4 := by ring
      exact h1.trans (h2.le.trans (h3.trans h4.le))
    calc |xs * (f xs + a * xs ^ 2) -
          a * (xs - x₀ * Real.cos s) *
            (xs ^ 2 + xs * (x₀ * Real.cos s) + (x₀ * Real.cos s) ^ 2)|
      _ ≤ |xs * (f xs + a * xs ^ 2)| +
            |a * (xs - x₀ * Real.cos s) *
              (xs ^ 2 + xs * (x₀ * Real.cos s) + (x₀ * Real.cos s) ^ 2)| := htri
      _ ≤ 9 * C * x₀ ^ 4 + a * C_rem * (9 + 3 * Real.sqrt 3 + 1) * x₀ ^ 4 :=
          add_le_add ht1 ht2
      _ = (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4 := by ring
  refine ⟨?_, ?_⟩
  · have hdiff : pendulumX f x₀ 0 t - (x₀ * Real.cos t + a * x₀ ^ 3 * conservativeCubicX t) =
        -(∫ s in (0 : ℝ)..t, Real.sin (t - s) *
          (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s) + a * x₀ ^ 3 * Real.cos s ^ 3)) := by
      have hi1 : IntervalIntegrable
          (fun s ↦ Real.sin (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)))
          MeasureTheory.volume 0 t :=
        (((by fun_prop : Continuous fun s ↦ Real.sin (t - s)).continuousOn).mul
          (hx_contOn.mul
            (hf.1.continuous.comp_continuousOn hx_contOn))).intervalIntegrable_of_Icc ht.1
      have hi2 : IntervalIntegrable
          (fun s ↦ (a * x₀ ^ 3) * (Real.sin (t - s) * Real.cos s ^ 3))
          MeasureTheory.volume 0 t :=
        (by fun_prop : Continuous fun s ↦
          (a * x₀ ^ 3) * (Real.sin (t - s) * Real.cos s ^ 3)).intervalIntegrable 0 t
      have hadd := intervalIntegral.integral_add hi1 hi2
      have halg : (x₀ * Real.cos t - ∫ s in (0 : ℝ)..t,
            Real.sin (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))) -
          (x₀ * Real.cos t + ∫ x in (0 : ℝ)..t,
            a * x₀ ^ 3 * (Real.sin (t - x) * Real.cos x ^ 3)) =
          -((∫ s in (0 : ℝ)..t,
              Real.sin (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))) +
            ∫ x in (0 : ℝ)..t, a * x₀ ^ 3 * (Real.sin (t - x) * Real.cos x ^ 3)) := by ring
      rw [hx_int, hcx, ← intervalIntegral.integral_const_mul, halg, ← hadd]
      have hcongr : (∫ s in (0 : ℝ)..t,
          (Real.sin (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)) +
            (a * x₀ ^ 3) * (Real.sin (t - s) * Real.cos s ^ 3))) =
          ∫ s in (0 : ℝ)..t, Real.sin (t - s) *
            (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s) + a * x₀ ^ 3 * Real.cos s ^ 3) := by
        apply integral_congr; intro s _; ring
      rw [hcongr]
    rw [hdiff, abs_neg]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun s ↦ Real.sin (t - s) *
        (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s) + a * x₀ ^ 3 * Real.cos s ^ 3))
      (C := (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4) fun s hs ↦ ?_
    · rw [sub_zero, abs_of_nonneg ht.1] at hb
      dsimp [C₄]
      calc |∫ s in (0 : ℝ)..t, Real.sin (t - s) *
            (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s) + a * x₀ ^ 3 * Real.cos s ^ 3)|
        _ ≤ (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4 * t := hb
        _ ≤ (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4 * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = 2 * Real.pi * (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4 := by ring
    · rw [uIoc_of_le ht.1] at hs
      rw [Real.norm_eq_abs, abs_mul]
      have hs1 : |Real.sin (t - s)| ≤ 1 := Real.abs_sin_le_one _
      have hb1 := h_pt_bound s ⟨hs.1.le, hs.2⟩
      exact (mul_le_mul hs1 hb1 (abs_nonneg _) zero_le_one).trans (by simp)
  · have hdiff : pendulumV f x₀ 0 t - (-x₀ * Real.sin t + a * x₀ ^ 3 * conservativeCubicV t) =
        -(∫ s in (0 : ℝ)..t, Real.cos (t - s) *
          (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s) + a * x₀ ^ 3 * Real.cos s ^ 3)) := by
      have hi1 : IntervalIntegrable
          (fun s ↦ Real.cos (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)))
          MeasureTheory.volume 0 t :=
        (((by fun_prop : Continuous fun s ↦ Real.cos (t - s)).continuousOn).mul
          (hx_contOn.mul
            (hf.1.continuous.comp_continuousOn hx_contOn))).intervalIntegrable_of_Icc ht.1
      have hi2 : IntervalIntegrable
          (fun s ↦ (a * x₀ ^ 3) * (Real.cos (t - s) * Real.cos s ^ 3))
          MeasureTheory.volume 0 t :=
        (by fun_prop : Continuous fun s ↦
          (a * x₀ ^ 3) * (Real.cos (t - s) * Real.cos s ^ 3)).intervalIntegrable 0 t
      have hadd := intervalIntegral.integral_add hi1 hi2
      have halg : (-x₀ * Real.sin t - ∫ s in (0 : ℝ)..t,
            Real.cos (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))) -
          (-x₀ * Real.sin t + ∫ x in (0 : ℝ)..t,
            a * x₀ ^ 3 * (Real.cos (t - x) * Real.cos x ^ 3)) =
          -((∫ s in (0 : ℝ)..t,
              Real.cos (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))) +
            ∫ x in (0 : ℝ)..t, a * x₀ ^ 3 * (Real.cos (t - x) * Real.cos x ^ 3)) := by ring
      rw [hv_int, hcv, ← intervalIntegral.integral_const_mul, halg, ← hadd]
      have hcongr : (∫ s in (0 : ℝ)..t,
          (Real.cos (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)) +
            (a * x₀ ^ 3) * (Real.cos (t - s) * Real.cos s ^ 3))) =
          ∫ s in (0 : ℝ)..t, Real.cos (t - s) *
            (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s) + a * x₀ ^ 3 * Real.cos s ^ 3) := by
        apply integral_congr; intro s _; ring
      rw [hcongr]
    rw [hdiff, abs_neg]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (f := fun s ↦ Real.cos (t - s) *
        (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s) + a * x₀ ^ 3 * Real.cos s ^ 3))
      (C := (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4) fun s hs ↦ ?_
    · rw [sub_zero, abs_of_nonneg ht.1] at hb
      dsimp [C₄]
      calc |∫ s in (0 : ℝ)..t, Real.cos (t - s) *
            (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s) + a * x₀ ^ 3 * Real.cos s ^ 3)|
        _ ≤ (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4 * t := hb
        _ ≤ (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4 * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ = 2 * Real.pi * (9 * C + a * C_rem * (9 + 3 * Real.sqrt 3 + 1)) * x₀ ^ 4 := by ring
    · rw [uIoc_of_le ht.1] at hs
      rw [Real.norm_eq_abs, abs_mul]
      have hs1 : |Real.cos (t - s)| ≤ 1 := Real.abs_cos_le_one _
      have hb1 := h_pt_bound s ⟨hs.1.le, hs.2⟩
      exact (mul_le_mul hs1 hb1 (abs_nonneg _) zero_le_one).trans (by simp)

/-! ### 3. Local Expansion of `variationalCoeff` and Positivity of `X(t, x₀, 0)` on `(0, π]` -/

/-- Near `u = 0`, `G(u) = -(u f'(u) + f(u)) = 3 a u² + O(|u|³)`. -/
theorem variationalCoeff_cubic_bound {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ ε₀ > 0, ∃ C_G ≥ 0, ∀ u : ℝ, |u| ≤ ε₀ →
      |variationalCoeff f u - 3 * a * u ^ 2| ≤ C_G * |u| ^ 3 := by
  obtain ⟨ε₀, hε₀, C_f, hC_f, _, hloc₀⟩ := exists_softening_local_radius hf
  let g : ℝ → ℝ := fun u ↦ variationalCoeff f u - 3 * a * u ^ 2
  have hg_cinf : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hf' : ContDiff ℝ (⊤ : ℕ∞) f := hf.1.of_le le_top
    have hdf_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
      (contDiff_infty_iff_deriv.mp hf').2
    simp only [g, variationalCoeff_def]; fun_prop
  have hg_d1 : Differentiable ℝ g := hg_cinf.differentiable (by simp)
  have hg'_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
    (contDiff_infty_iff_deriv.mp hg_cinf).2
  have hg_d2 : Differentiable ℝ (deriv g) := hg'_cinf.differentiable (by simp)
  have hg''_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv g)) :=
    (contDiff_infty_iff_deriv.mp hg'_cinf).2
  have hg_d3 : Differentiable ℝ (deriv (deriv g)) := hg''_cinf.differentiable (by simp)
  obtain ⟨M₃, hM₃⟩ := isCompact_Icc (a := -ε₀) (b := ε₀).exists_bound_of_continuousOn
    (continuous_abs.comp (hg''_cinf.continuous_deriv (by simp))).continuousOn
  let B₃ : ℝ := max M₃ 0
  have hB₃ : 0 ≤ B₃ := le_max_right _ _
  have hf0 : f 0 = 0 := hf.exists_local_bounds.1
  have hdf0 : deriv f 0 = 0 := hf.exists_local_bounds.2.1
  have hddf0 : deriv (deriv f) 0 = -2 * a := by
    have hdf_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
      (contDiff_infty_iff_deriv.mp (hf.1.of_le le_top)).2
    have hddf_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) :=
      (contDiff_infty_iff_deriv.mp hdf_cinf).2
    let φ (x : ℝ) : ℝ := f x - (1 / 2) * deriv (deriv f) 0 * x ^ 2
    have hφ0 : φ 0 = 0 := by simp [φ, hf0]
    have hdφ : ∀ x, HasDerivAt φ (deriv f x - deriv (deriv f) 0 * x) x := by
      intro x
      have h1 := (hf.1.differentiable (by simp)).differentiableAt.hasDerivAt.sub
        (((hasDerivAt_id x).pow 2).const_mul ((1 / 2) * deriv (deriv f) 0))
      exact h1.congr_deriv (by dsimp [id]; norm_num; ring)
    have hdφ0 : deriv φ 0 = 0 := by rw [(hdφ 0).deriv, hdf0]; ring
    have hddφ : ∀ x, HasDerivAt (deriv φ) (deriv (deriv f) x - deriv (deriv f) 0) x := by
      intro x
      have heq : deriv φ = fun y ↦ deriv f y - deriv (deriv f) 0 * y :=
        funext fun y ↦ (hdφ y).deriv
      rw [heq]
      exact ((hdf_cinf.differentiable (by simp)).differentiableAt.hasDerivAt.sub
        ((hasDerivAt_id x).const_mul (deriv (deriv f) 0))).congr_deriv (by simp)
    have hddφ0 : deriv (deriv φ) 0 = 0 := by rw [(hddφ 0).deriv]; ring
    have hddφ_cont : Continuous (deriv (deriv φ)) := by
      have heq : deriv (deriv φ) = fun y ↦ deriv (deriv f) y - deriv (deriv f) 0 :=
        funext fun y ↦ (hddφ y).deriv
      rw [heq]; exact hddf_cinf.continuous.sub continuous_const
    suffices h_eq : a + (1 / 2) * deriv (deriv f) 0 = 0 by linarith
    by_contra hne
    set η : ℝ := |a + (1 / 2) * deriv (deriv f) 0| / 4
    have hη : 0 < η := div_pos (abs_pos.mpr hne) (by norm_num)
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousAt_iff.mp hddφ_cont.continuousAt η hη
    let x : ℝ := min (ε₀ / 2) (min (δ₁ / 2) (Real.sqrt (η / (C_f + 1))))
    have hx : 0 < x :=
      lt_min (by positivity) (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity)))
    have hx_ε₀ : |x| ≤ ε₀ := by
      rw [abs_of_pos hx]; linarith [min_le_left (ε₀ / 2) (min (δ₁ / 2) (Real.sqrt (η / (C_f + 1))))]
    have hx_δ₁ : x < δ₁ := by
      have h1 : x ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    obtain ⟨c₁, hc₁, hc₁_eq⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hx
      (fun r _ ↦ (hdφ r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hdφ r).differentiableAt.hasDerivAt)
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := exists_hasDerivAt_eq_slope (deriv φ) (deriv (deriv φ)) hc₁.1
      (fun r _ ↦ (hddφ r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hddφ r).differentiableAt.hasDerivAt)
    have hc₂_lt : |deriv (deriv φ) c₂| < η := by
      have hd : dist c₂ 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc₂.1]; linarith [hc₂.2, hc₁.2]
      have hb := hδ₁_bound hd
      rwa [Real.dist_eq, hddφ0, sub_zero] at hb
    rw [hφ0, sub_zero, sub_zero] at hc₁_eq
    rw [hdφ0, sub_zero, sub_zero] at hc₂_eq
    have hφx_abs : |φ x| ≤ η * x ^ 2 := by
      have ha1 : φ x = deriv φ c₁ * x := (div_eq_iff hx.ne').mp hc₁_eq.symm
      have ha2 : deriv φ c₁ = deriv (deriv φ) c₂ * c₁ := (div_eq_iff hc₁.1.ne').mp hc₂_eq.symm
      have h1 : φ x = deriv (deriv φ) c₂ * c₁ * x := by
        calc φ x = deriv φ c₁ * x := ha1
          _ = (deriv (deriv φ) c₂ * c₁) * x := by rw [ha2]
          _ = deriv (deriv φ) c₂ * c₁ * x := by ring
      rw [h1, abs_mul, abs_mul, abs_of_pos hc₁.1, abs_of_pos hx]
      calc |deriv (deriv φ) c₂| * c₁ * x ≤ η * c₁ * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂_lt.le hc₁.1.le) hx.le
        _ ≤ η * x * x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc₁.2.le hη.le) hx.le
        _ = η * x ^ 2 := by ring
    have hCf_x2 : C_f * x ^ 2 ≤ η := by
      have h1 : x ≤ Real.sqrt (η / (C_f + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : x ^ 2 ≤ η / (C_f + 1) := by
        calc x ^ 2 ≤ (Real.sqrt (η / (C_f + 1))) ^ 2 := by gcongr
          _ = η / (C_f + 1) := Real.sq_sqrt (by positivity)
      have h3 : x ^ 2 * (C_f + 1) ≤ η := (le_div_iff₀ (by positivity)).mp h2
      nlinarith [sq_nonneg x]
    have hrem_f := (hloc₀ x hx_ε₀).2.2.2
    rw [abs_of_pos hx] at hrem_f
    have htri := abs_sub (f x + a * x ^ 2) (φ x)
    have hid_φ : (f x + a * x ^ 2) - φ x = (a + (1 / 2) * deriv (deriv f) 0) * x ^ 2 := by
      dsimp [φ]; ring
    rw [hid_φ, abs_mul, abs_sq] at htri
    have hbound_x2 : |a + (1 / 2) * deriv (deriv f) 0| * x ^ 2 ≤ (2 * η) * x ^ 2 := by
      calc |a + (1 / 2) * deriv (deriv f) 0| * x ^ 2
        _ ≤ C_f * x ^ 4 + η * x ^ 2 := by linarith
        _ = (C_f * x ^ 2 + η) * x ^ 2 := by ring
        _ ≤ (η + η) * x ^ 2 := by gcongr
        _ = (2 * η) * x ^ 2 := by ring
    have hle_2η : |a + (1 / 2) * deriv (deriv f) 0| ≤ 2 * η :=
      le_of_mul_le_mul_right hbound_x2 (sq_pos_of_pos hx)
    dsimp [η] at hle_2η
    linarith [abs_pos.mpr hne]
  have hg0 : g 0 = 0 := by simp [g, variationalCoeff_def, hf0]
  have hdg0 : deriv g 0 = 0 := by
    have hd : HasDerivAt g (-(0 * deriv (deriv f) 0 + 2 * deriv f 0) - 6 * a * 0) 0 := by
      have hdf_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
        (contDiff_infty_iff_deriv.mp (hf.1.of_le le_top)).2
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul
        (hdf_cinf.differentiable (by simp)).differentiableAt.hasDerivAt).add
        (hf.1.differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 := h1.neg.sub (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (3 * a))
      exact h2.congr_deriv (by simp only [id]; simp; ring)
    rw [hd.deriv]; simp [hdf0]
  have hddg0 : deriv (deriv g) 0 = 0 := by
    have hdf_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv f) :=
      (contDiff_infty_iff_deriv.mp (hf.1.of_le le_top)).2
    have hddf_cinf : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f)) :=
      (contDiff_infty_iff_deriv.mp hdf_cinf).2
    have hdg_eq : deriv g = fun u ↦ -(u * deriv (deriv f) u + 2 * deriv f u) - 6 * a * u := by
      ext u
      have h1 := ((hasDerivAt_id u).mul
        (hdf_cinf.differentiable (by simp)).differentiableAt.hasDerivAt).add
        (hf.1.differentiable (by simp)).differentiableAt.hasDerivAt
      have h2 := h1.neg.sub (((hasDerivAt_id u).pow 2).const_mul (3 * a))
      exact (h2.congr_deriv (by simp only [id]; ring)).deriv
    rw [hdg_eq]
    have hd2 : HasDerivAt (fun u ↦ -(u * deriv (deriv f) u + 2 * deriv f u) - 6 * a * u)
        (-(0 * deriv (deriv (deriv f)) 0 + 3 * deriv (deriv f) 0) - 6 * a) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul
        (hddf_cinf.differentiable (by simp)).differentiableAt.hasDerivAt).add
        ((hdf_cinf.differentiable (by simp)).differentiableAt.hasDerivAt.const_mul 2)
      have h2 := h1.neg.sub ((hasDerivAt_id (0 : ℝ)).const_mul (6 * a))
      exact h2.congr_deriv (by dsimp [id]; simp; ring)
    rw [hd2.deriv, hddf0]; ring
  refine ⟨ε₀, hε₀, B₃, hB₃, fun u hu ↦ ?_⟩
  have hddg_le : ∀ s ∈ Icc (-ε₀) ε₀, |deriv (deriv g) s| ≤ B₃ * |s| := by
    intro s hs
    have hftc : deriv (deriv g) s - deriv (deriv g) 0 =
        ∫ τ in (0 : ℝ)..s, deriv (deriv (deriv g)) τ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hg_d3.differentiableAt.hasDerivAt)
        ((hg''_cinf.continuous_deriv (by simp)).intervalIntegrable 0 s)).symm
    rw [hddg0, sub_zero] at hftc
    rw [hftc]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := deriv (deriv (deriv g))) (C := B₃) fun τ hτ ↦ ?_
    · rwa [sub_zero] at hb
    · rw [Real.norm_eq_abs]
      have hτ_mem : τ ∈ Icc (-ε₀) ε₀ := by
        rcases le_total 0 s with hs0 | hs0
        · rw [uIoc_of_le hs0] at hτ
          exact ⟨by linarith [hs.1, hτ.1], hτ.2.trans hs.2⟩
        · rw [uIoc_of_ge hs0] at hτ
          exact ⟨hs.1.trans hτ.1.le, by linarith [hs.2, hτ.2]⟩
      have hm := hM₃ τ hτ_mem
      dsimp only [Function.comp_apply] at hm; rw [Real.norm_eq_abs, abs_abs] at hm
      exact hm.trans (le_max_left _ _)
  have hdg_le : ∀ s ∈ Icc (-ε₀) ε₀, |deriv g s| ≤ B₃ * |s| ^ 2 := by
    intro s hs
    have hftc : deriv g s - deriv g 0 = ∫ τ in (0 : ℝ)..s, deriv (deriv g) τ :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ hg_d2.differentiableAt.hasDerivAt)
        ((hg'_cinf.continuous_deriv (by simp)).intervalIntegrable 0 s)).symm
    rw [hdg0, sub_zero] at hftc
    rw [hftc]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := deriv (deriv g)) (C := B₃ * |s|) fun τ hτ ↦ ?_
    · rw [sub_zero] at hb
      calc |∫ τ in (0 : ℝ)..s, deriv (deriv g) τ|
        _ ≤ B₃ * |s| * |s| := hb
        _ = B₃ * |s| ^ 2 := by ring
    · rw [Real.norm_eq_abs]
      have hτ_mem : τ ∈ Icc (-ε₀) ε₀ := by
        rcases le_total 0 s with hs0 | hs0
        · rw [uIoc_of_le hs0] at hτ
          exact ⟨by linarith [hs.1, hτ.1], hτ.2.trans hs.2⟩
        · rw [uIoc_of_ge hs0] at hτ
          exact ⟨hs.1.trans hτ.1.le, by linarith [hs.2, hτ.2]⟩
      have hτ_abs : |τ| ≤ |s| := by
        rcases le_total 0 s with hs0 | hs0
        · rw [uIoc_of_le hs0] at hτ
          rw [abs_of_nonneg hτ.1.le, abs_of_nonneg hs0]; exact hτ.2
        · rw [uIoc_of_ge hs0] at hτ
          rw [abs_of_nonpos hτ.2, abs_of_nonpos hs0]; linarith [hτ.1]
      exact (hddg_le τ hτ_mem).trans (mul_le_mul_of_nonneg_left hτ_abs hB₃)
  have hftc : g u - g 0 = ∫ τ in (0 : ℝ)..u, deriv g τ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hg_d1.differentiableAt.hasDerivAt)
      ((hg_cinf.continuous_deriv (by simp)).intervalIntegrable 0 u)).symm
  rw [hg0, sub_zero] at hftc
  dsimp [g] at hftc
  rw [hftc]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
    (f := deriv g) (C := B₃ * |u| ^ 2) fun τ hτ ↦ ?_
  · rw [sub_zero] at hb
    calc |∫ τ in (0 : ℝ)..u, deriv g τ|
      _ ≤ B₃ * |u| ^ 2 * |u| := hb
      _ = B₃ * |u| ^ 3 := by ring
  · rw [Real.norm_eq_abs]
    have hu_mem : u ∈ Icc (-ε₀) ε₀ := abs_le.mp hu
    have hτ_mem : τ ∈ Icc (-ε₀) ε₀ := by
      rcases le_total 0 u with hu0 | hu0
      · rw [uIoc_of_le hu0] at hτ
        exact ⟨by linarith [hu_mem.1, hτ.1], hτ.2.trans hu_mem.2⟩
      · rw [uIoc_of_ge hu0] at hτ
        exact ⟨hu_mem.1.trans hτ.1.le, by linarith [hu_mem.2, hτ.2]⟩
    have hτ_abs : |τ| ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [uIoc_of_le hu0] at hτ
        rw [abs_of_nonneg hτ.1.le, abs_of_nonneg hu0]; exact hτ.2
      · rw [uIoc_of_ge hu0] at hτ
        rw [abs_of_nonpos hτ.2, abs_of_nonpos hu0]; linarith [hτ.1]
    have hτ_sq : |τ| ^ 2 ≤ |u| ^ 2 := by gcongr
    exact (hdg_le τ hτ_mem).trans (mul_le_mul_of_nonneg_left hτ_sq hB₃)

end

end Papers.arxiv_2101_09400

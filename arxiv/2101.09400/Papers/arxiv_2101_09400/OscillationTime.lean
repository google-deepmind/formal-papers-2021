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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2101_09400.Conservative

/-!
# Polar Coordinates, Half-Oscillation Time, and Oscillation Time

This module formalizes Section 2 (`eq:r-theta` and definitions of `τ̂` and `τ`) of Jaime Arango,
*Oscillation time and damping coefficients in a nonlinear pendulum* (`arXiv:2101.09400v2`):

1. **Lifted polar coordinates (`eq:r-theta`)**: Radial-angular ODEs for `x = r sin θ`,
   `v = r cos θ` (`hasDerivAt_polar_coords` and global lifting `exists_lifted_polar_angle`).
2. **Half-oscillation and full oscillation times**: Well-definedness and uniqueness of
   `halfOscillationTime` `τ̂(x₀, α)` (first positive zero of `v`, where `θ` crosses `3π / 2`),
   the reduced amplitude `halfOscillationAmp` `x̂₀ = -x(τ̂(x₀, α), x₀, α)`, and the dynamical
   full oscillation time `oscillationTime` `τ(x₀, α)` (next local maximum / first zero of `v`
   strictly after `τ̂(x₀, α)`).
3. **Dynamical characterization & conservative doubling**: Shift-and-reflection symmetry
   `pendulum_shift_after_zero_vel`, full-oscillation characterization
   `oscillationTime_eq_add_halfOscillationTime` (`τ(x₀, α) = τ̂(x₀, α) + τ̂(x̂₀, α)`,
   `IsOscillationTime`, `v'(τ) < 0`), and `oscillationTime_conservative_eq`
   (`x̂₀(x₀, 0) = x₀`, `τ(x₀, 0) = 2 * τ̂(x₀, 0)`).
-/

namespace Papers.arxiv_2101_09400

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology NNReal

/-! ### 1. Lifted Polar Coordinates (`eq:r-theta`) -/

/-- Radial right-hand side `dr/dt = -(v / r) * (2 * α * v + x * f(x))` in polar coordinates
(`eq:r-theta`). -/
noncomputable def polarRadiusRHS (f : ℝ → ℝ) (α r v x : ℝ) : ℝ :=
  -(v / r) * (2 * α * v + x * f x)

/-- Angular right-hand side `dθ/dt = 1 + α * sin(2θ) + sin^2(θ) * f(x)` for `tan θ = x / v`
(`x = r sin θ`, `v = r cos θ`). -/
noncomputable def polarThetaRHS (f : ℝ → ℝ) (α θ x : ℝ) : ℝ :=
  1 + α * Real.sin (2 * θ) + Real.sin θ ^ 2 * f x

theorem polarThetaRHS_def (f : ℝ → ℝ) (α θ x : ℝ) :
    polarThetaRHS f α θ x = 1 + α * Real.sin (2 * θ) + Real.sin θ ^ 2 * f x := rfl

/-- Polar coordinate differential equations (`eq:r-theta`) along any solution `(x, v)` with
positive radius `r = √(x^2 + v^2) > 0` and lifted angle `θ`. -/
theorem hasDerivAt_polar_coords {f : ℝ → ℝ} {α t θ' : ℝ} {x v θ : ℝ → ℝ}
    (hdx : ∀ s, HasDerivAt x (v s) s)
    (hdv : ∀ s, HasDerivAt v (-2 * α * v s - x s * (1 + f (x s))) s)
    (hr_pos : 0 < Real.sqrt (x t ^ 2 + v t ^ 2))
    (hx_pol : ∀ s, x s = Real.sqrt (x s ^ 2 + v s ^ 2) * Real.sin (θ s))
    (hv_pol : ∀ s, v s = Real.sqrt (x s ^ 2 + v s ^ 2) * Real.cos (θ s))
    (hdθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ Real.sqrt (x s ^ 2 + v s ^ 2))
      (polarRadiusRHS f α (Real.sqrt (x t ^ 2 + v t ^ 2)) (v t) (x t)) t ∧
    θ' = polarThetaRHS f α (θ t) (x t) := by
  set r : ℝ → ℝ := fun s ↦ Real.sqrt (x s ^ 2 + v s ^ 2)
  have hr_ne : r t ≠ 0 := hr_pos.ne'
  have hsq_pos : 0 < x t ^ 2 + v t ^ 2 := by
    have : 0 < r t ^ 2 := sq_pos_of_pos hr_pos
    simpa [r, Real.sq_sqrt (by positivity : 0 ≤ x t ^ 2 + v t ^ 2)] using this
  have hsq_deriv : HasDerivAt (fun s ↦ x s ^ 2 + v s ^ 2)
      (2 * x t * v t + 2 * v t * (-2 * α * v t - x t * (1 + f (x t)))) t := by
    convert ((hdx t).pow 2).add ((hdv t).pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hr_deriv : HasDerivAt r (polarRadiusRHS f α (r t) (v t) (x t)) t := by
    convert hsq_deriv.sqrt hsq_pos.ne' using 1
    dsimp [polarRadiusRHS, r]
    field_simp [hr_ne]
    ring
  refine ⟨hr_deriv, ?_⟩
  have hsin_deriv : HasDerivAt (fun s ↦ r s * Real.sin (θ s))
      (polarRadiusRHS f α (r t) (v t) (x t) * Real.sin (θ t) +
        r t * (Real.cos (θ t) * θ')) t :=
    hr_deriv.mul ((Real.hasDerivAt_sin (θ t)).comp t hdθ)
  have hcos_deriv : HasDerivAt (fun s ↦ r s * Real.cos (θ s))
      (polarRadiusRHS f α (r t) (v t) (x t) * Real.cos (θ t) +
        r t * (-Real.sin (θ t) * θ')) t :=
    hr_deriv.mul ((Real.hasDerivAt_cos (θ t)).comp t hdθ)
  have hx_eq_fn : x = fun s ↦ r s * Real.sin (θ s) := funext hx_pol
  have hv_eq_fn : v = fun s ↦ r s * Real.cos (θ s) := funext hv_pol
  rw [← hx_eq_fn] at hsin_deriv
  rw [← hv_eq_fn] at hcos_deriv
  have hv_val : v t = polarRadiusRHS f α (r t) (v t) (x t) * Real.sin (θ t) +
      r t * (Real.cos (θ t) * θ') := (hdx t).unique hsin_deriv
  have hdv_val : -2 * α * v t - x t * (1 + f (x t)) =
      polarRadiusRHS f α (r t) (v t) (x t) * Real.cos (θ t) +
        r t * (-Real.sin (θ t) * θ') := (hdv t).unique hcos_deriv
  have hxt : x t = r t * Real.sin (θ t) := hx_pol t
  have hvt : v t = r t * Real.cos (θ t) := hv_pol t
  have htrig : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
  have hsin2 : Real.sin (2 * θ t) = 2 * Real.sin (θ t) * Real.cos (θ t) := Real.sin_two_mul (θ t)
  have hcomb : r t * θ' = r t * polarThetaRHS f α (θ t) (x t) := by
    have h1 : v t * Real.cos (θ t) -
        (-2 * α * v t - x t * (1 + f (x t))) * Real.sin (θ t) =
        r t * (Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) * θ' := by
      linear_combination hv_val * Real.cos (θ t) - hdv_val * Real.sin (θ t)
    rw [htrig, mul_one] at h1
    rw [← h1, hxt, hvt]
    dsimp [polarThetaRHS]
    rw [hsin2]
    have h1' : (r t * Real.cos (θ t)) * Real.cos (θ t) -
        (-2 * α * (r t * Real.cos (θ t)) -
          (r t * Real.sin (θ t)) * (1 + f (r t * Real.sin (θ t)))) * Real.sin (θ t) =
        r t * ((Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2) +
          2 * α * Real.sin (θ t) * Real.cos (θ t) +
          Real.sin (θ t) ^ 2 * f (r t * Real.sin (θ t))) := by ring
    rw [h1', htrig]
    ring
  exact mul_left_cancel₀ hr_ne hcomb

/-! ### 2. Lifted Polar Trajectory and Half-Oscillation Time Definitions -/

private def clampInterval (ε₀ u : ℝ) : ℝ := max (-ε₀) (min ε₀ u)

private lemma clampInterval_abs_le {ε₀ : ℝ} (hε₀ : 0 < ε₀) (u : ℝ) :
    |clampInterval ε₀ u| ≤ ε₀ := by
  dsimp [clampInterval]
  rw [abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma clampInterval_eq_self {ε₀ u : ℝ} (hu : |u| ≤ ε₀) :
    clampInterval ε₀ u = u := by
  rcases abs_le.mp hu with ⟨h1, h2⟩
  dsimp [clampInterval]
  rw [min_eq_right h2, max_eq_right h1]

private lemma clampInterval_lipschitz (ε₀ : ℝ) :
    LipschitzWith 1 (clampInterval ε₀) := by
  have h1 : LipschitzWith 1 (fun x : ℝ ↦ min ε₀ x) := LipschitzWith.id.const_min ε₀
  have h2 : LipschitzWith 1 (fun x : ℝ ↦ max (-ε₀) x) := LipschitzWith.id.const_max (-ε₀)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hb1 := h1.dist_le_mul x y
  have hb2 := h2.dist_le_mul (min ε₀ x) (min ε₀ y)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hb1 hb2
  simpa only [clampInterval, Real.dist_eq, NNReal.coe_one, one_mul] using hb2.trans hb1

private theorem exists_forward_sol_of_lipschitz_steps {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → E} {K : ℝ≥0} (hK : LipschitzWith K F)
    (z₀ : E) (n : ℕ) :
    ∃ z : ℝ → E, z 0 = z₀ ∧
      ∀ t ∈ Icc 0 ((n + 1 : ℕ) * (1 / (2 * ((K + 1 : ℝ≥0) : ℝ)))),
        HasDerivWithinAt z (F (z t))
          (Icc 0 ((n + 1 : ℕ) * (1 / (2 * ((K + 1 : ℝ≥0) : ℝ))))) t := by
  let L₀ : ℝ≥0 := K + 1
  have hL₀ : (0 : ℝ) < L₀ := by positivity
  have hL₀_ge : (1 : ℝ) ≤ L₀ := by
    dsimp [L₀]; linarith [NNReal.coe_nonneg K]
  let δ : ℝ := 1 / (2 * L₀)
  have hδ : 0 < δ := by positivity
  have hstep : ∀ (t₁ : ℝ) (w₁ : E), ∃ w : ℝ → E, w t₁ = w₁ ∧
      ∀ t ∈ Icc (t₁ - δ) (t₁ + δ), HasDerivWithinAt w (F (w t)) (Icc (t₁ - δ) (t₁ + δ)) t := by
    intro t₁ w₁
    let M : ℝ≥0 := ⟨‖F w₁‖ + 1, by positivity⟩
    let a : ℝ≥0 := ⟨L₀ * M + 1, by positivity⟩
    let L : ℝ≥0 := ⟨L₀ * a + M, by positivity⟩
    have hPL : IsPicardLindelof (fun _ ↦ F) (tmin := t₁ - δ) (tmax := t₁ + δ)
        ⟨t₁, by simp [hδ.le]⟩ w₁ a 0 L L₀ := by
      refine IsPicardLindelof.of_time_independent ?_ ?_ ?_
      · intro x hx
        rw [Metric.mem_closedBall] at hx
        have hlip := hK.dist_le_mul x w₁
        rw [dist_eq_norm] at hlip
        have hF : ‖F x‖ ≤ ‖F x - F w₁‖ + ‖F w₁‖ := norm_le_norm_sub_add _ _
        have hL₀K : (K : ℝ) ≤ (L₀ : ℝ) := by dsimp [L₀]; linarith
        have hL_val : (L : ℝ) = (L₀ : ℝ) * (a : ℝ) + (M : ℝ) := rfl
        have ha_val : (a : ℝ) = (L₀ : ℝ) * (M : ℝ) + 1 := rfl
        have hM_val : (M : ℝ) = ‖F w₁‖ + 1 := rfl
        rw [hL_val, ha_val, hM_val]
        rw [ha_val, hM_val] at hx
        nlinarith [NNReal.coe_nonneg K, dist_nonneg (x := x) (y := w₁)]
      · exact (hK.weaken (by simp [L₀])).lipschitzOnWith
      · change (L : ℝ) * max ((t₁ + δ) - t₁) (t₁ - (t₁ - δ)) ≤ (a : ℝ) - (0 : ℝ≥0)
        have hmax : max ((t₁ + δ) - t₁) (t₁ - (t₁ - δ)) = δ := by
          rw [add_sub_cancel_left, sub_sub_cancel, max_self]
        rw [hmax, NNReal.coe_zero, sub_zero]
        have hL_val : (L : ℝ) = (L₀ : ℝ) * ((L₀ : ℝ) * (M : ℝ) + 1) + (M : ℝ) := rfl
        have ha_val : (a : ℝ) = (L₀ : ℝ) * (M : ℝ) + 1 := rfl
        rw [hL_val, ha_val]
        have h1 : ((L₀ : ℝ) * ((L₀ : ℝ) * (M : ℝ) + 1) + (M : ℝ)) * δ =
            ((L₀ : ℝ) * (M : ℝ) + 1) / 2 + (M : ℝ) / (2 * (L₀ : ℝ)) := by
          dsimp [δ]; field_simp
        rw [h1]
        have h2 : (M : ℝ) / (2 * (L₀ : ℝ)) ≤ ((L₀ : ℝ) * (M : ℝ) + 1) / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hM_nn : (0 : ℝ) ≤ M := NNReal.coe_nonneg M
          have hL₀_sq : (1 : ℝ) ≤ (L₀ : ℝ) ^ 2 := by nlinarith
          nlinarith
        linarith
    exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  induction n with
  | zero =>
    obtain ⟨w, hw0, hw⟩ := hstep 0 z₀
    refine ⟨w, hw0, fun t ht ↦ ?_⟩
    have hsub : Icc (0 : ℝ) ((0 + 1 : ℕ) * δ) ⊆ Icc (0 - δ) (0 + δ) := by
      intro s hs; exact ⟨by linarith [hs.1], by simpa using hs.2⟩
    exact (hw t (hsub ht)).mono hsub
  | succ k ih =>
    obtain ⟨z₁, hz₁0, hz₁⟩ := ih
    let tk : ℝ := (k + 1 : ℕ) * δ
    obtain ⟨w, hw0, hw⟩ := hstep tk (z₁ tk)
    let z : ℝ → E := fun t ↦ if t ≤ tk then z₁ t else w t
    have htk_nonneg : 0 ≤ tk := by positivity
    have htk_mem : tk ∈ Icc (0 : ℝ) tk := ⟨htk_nonneg, le_rfl⟩
    have hw_sub : Icc tk (tk + δ) ⊆ Icc (tk - δ) (tk + δ) := by
      intro s hs; exact ⟨by linarith [hs.1], hs.2⟩
    have h_next : ((k + 1 + 1 : ℕ) * δ) = tk + δ := by
      dsimp [tk]; push_cast; ring
    refine ⟨z, by simp [z, htk_nonneg, hz₁0], ?_⟩
    have h_union : Icc (0 : ℝ) ((k + 1 + 1 : ℕ) * δ) = Icc 0 tk ∪ Icc tk (tk + δ) := by
      rw [h_next]
      ext t
      simp only [mem_Icc, mem_union]
      constructor
      · intro ht
        rcases le_total t tk with h | h
        · left; exact ⟨ht.1, h⟩
        · right; exact ⟨h, ht.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, by linarith⟩
        · exact ⟨by linarith, h2⟩
    rw [h_union]
    intro t ht
    rcases lt_trichotomy t tk with hlt | rfl | hgt
    · have hev : z =ᶠ[𝓝[Icc 0 tk] t] z₁ :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Iio tk, Iio_mem_nhds hlt, fun s hs ↦ ite_eq_left (le_of_lt hs)⟩)
      have hmem1 : t ∈ Icc 0 tk := by
        rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact ⟨h1, le_of_lt hlt⟩
        · exfalso; linarith
      have hd1 : HasDerivWithinAt z (F (z t)) (Icc 0 tk) t := by
        have hz_eq : z t = z₁ t := ite_eq_left (le_of_lt hlt)
        rw [hz_eq]
        exact (hz₁ t hmem1).congr_of_eventuallyEq_of_mem hev hmem1
      have hnhds : Icc (0 : ℝ) tk ∈ 𝓝[Icc 0 tk ∪ Icc tk (tk + δ)] t := by
        rw [mem_nhdsWithin]
        refine ⟨Iio tk, isOpen_Iio, hlt, ?_⟩
        intro s hs
        rcases hs.2 with hs1 | hs1
        · exact hs1
        · exfalso; linarith [show s < tk from hs.1, hs1.1]
      exact HasDerivWithinAt.mono_of_mem_nhdsWithin hd1 hnhds
    · have hz_tk : z tk = z₁ tk := ite_eq_left le_rfl
      have hd_left : HasDerivWithinAt z (F (z tk)) (Icc 0 tk) tk := by
        rw [hz_tk]
        refine (hz₁ tk htk_mem).congr (fun s hs ↦ ite_eq_left hs.2) (ite_eq_left le_rfl)
      have hd_right : HasDerivWithinAt z (F (z tk)) (Icc tk (tk + δ)) tk := by
        rw [hz_tk, ← hw0]
        refine (hw tk (hw_sub ⟨le_rfl, by linarith⟩)).mono hw_sub |>.congr (fun s hs ↦ ?_) ?_
        · by_cases hstk : s ≤ tk
          · have hseq : s = tk := le_antisymm hstk hs.1
            simp [z, hseq, hw0]
          · simp [z, hstk]
        · simp [z, hw0]
      exact hd_left.union hd_right
    · have hev : z =ᶠ[𝓝[Icc tk (tk + δ)] t] w :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Ioi tk, Ioi_mem_nhds hgt, fun s hs ↦ ite_eq_right (not_le.mpr hs)⟩)
      have hmem2 : t ∈ Icc tk (tk + δ) := by
        rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩
        · exfalso; linarith
        · exact ⟨le_of_lt hgt, h2⟩
      have hd2 : HasDerivWithinAt z (F (z t)) (Icc tk (tk + δ)) t := by
        have hz_eq : z t = w t := ite_eq_right (not_le.mpr hgt)
        rw [hz_eq]
        exact ((hw t (hw_sub hmem2)).mono hw_sub).congr_of_eventuallyEq_of_mem hev hmem2
      have hnhds : Icc tk (tk + δ) ∈ 𝓝[Icc 0 tk ∪ Icc tk (tk + δ)] t := by
        rw [mem_nhdsWithin]
        refine ⟨Ioi tk, isOpen_Ioi, hgt, ?_⟩
        intro s hs
        rcases hs.2 with hs1 | hs1
        · exfalso; linarith [show tk < s from hs.1, hs1.2]
        · exact hs1
      exact HasDerivWithinAt.mono_of_mem_nhdsWithin hd2 hnhds

private noncomputable def polarTruncRHS (f : ℝ → ℝ) (ε₀ α : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let rc := clampInterval ε₀ p.1
  let uc := clampInterval ε₀ (rc * Real.sin p.2)
  (-Real.cos p.2 * (2 * α * rc * Real.cos p.2 + rc * Real.sin p.2 * f uc),
   1 + α * Real.sin (2 * p.2) + Real.sin p.2 ^ 2 * f uc)

private lemma lipschitzWith_polarTruncRHS {f : ℝ → ℝ} (hf_diff : ContDiff ℝ ⊤ f)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₀_le1 : ε₀ ≤ 1)
    (hf_half : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ 1 / 2)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ K : ℝ≥0, LipschitzWith K (polarTruncRHS f ε₀ α) := by
  have hf_d : Differentiable ℝ f := hf_diff.differentiable (by simp)
  have hcont_df : ContinuousOn (fun u ↦ ‖deriv f u‖) (Icc (-ε₀) ε₀) :=
    continuous_norm.comp_continuousOn (hf_diff.continuous_deriv le_top).continuousOn
  obtain ⟨Mf', hMf'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_df
  let Lf : ℝ≥0 := ⟨max Mf' 0, le_max_right _ _⟩
  have hf_lip : LipschitzOnWith Lf f (Icc (-ε₀) ε₀) := by
    refine (convex_Icc (-ε₀) ε₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ hf_d.differentiableAt) (fun u hu ↦ ?_)
    have hb := hMf' u hu
    rw [Real.norm_eq_abs, abs_norm] at hb
    exact hb.trans (le_max_left _ _)
  let M : ℝ := 12 + 4 * (Lf : ℝ)
  have hM_nn : 0 ≤ M := by positivity
  refine ⟨⟨M, hM_nn⟩, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  have hrc1 := clampInterval_abs_le hε₀ p.1
  have hrc2 := clampInterval_abs_le hε₀ q.1
  have hrc_d : |clampInterval ε₀ p.1 - clampInterval ε₀ q.1| ≤ |p.1 - q.1| := by
    simpa [Real.dist_eq] using (clampInterval_lipschitz ε₀).dist_le_mul p.1 q.1
  have hsin_d : |Real.sin p.2 - Real.sin q.2| ≤ |p.2 - q.2| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul p.2 q.2
  have hcos_d : |Real.cos p.2 - Real.cos q.2| ≤ |p.2 - q.2| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul p.2 q.2
  have hsin2_d : |Real.sin (2 * p.2) - Real.sin (2 * q.2)| ≤ 2 * |p.2 - q.2| := by
    have h := Real.lipschitzWith_sin.dist_le_mul (2 * p.2) (2 * q.2)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    calc |Real.sin (2 * p.2) - Real.sin (2 * q.2)|
      _ ≤ |2 * p.2 - 2 * q.2| := h
      _ = 2 * |p.2 - q.2| := by
          rw [show 2 * p.2 - 2 * q.2 = 2 * (p.2 - q.2) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  set rc1 := clampInterval ε₀ p.1
  set rc2 := clampInterval ε₀ q.1
  set uc1 := clampInterval ε₀ (rc1 * Real.sin p.2)
  set uc2 := clampInterval ε₀ (rc2 * Real.sin q.2)
  have huc1_mem : uc1 ∈ Icc (-ε₀) ε₀ := abs_le.mp (clampInterval_abs_le hε₀ _)
  have huc2_mem : uc2 ∈ Icc (-ε₀) ε₀ := abs_le.mp (clampInterval_abs_le hε₀ _)
  have hf1 : |f uc1| ≤ 1 / 2 := hf_half uc1 (clampInterval_abs_le hε₀ _)
  have hf2 : |f uc2| ≤ 1 / 2 := hf_half uc2 (clampInterval_abs_le hε₀ _)
  have hd1_nn : 0 ≤ |p.1 - q.1| := abs_nonneg _
  have hd2_nn : 0 ≤ |p.2 - q.2| := abs_nonneg _
  have h_rsin : |rc1 * Real.sin p.2 - rc2 * Real.sin q.2| ≤ |p.1 - q.1| + |p.2 - q.2| := by
    calc |rc1 * Real.sin p.2 - rc2 * Real.sin q.2|
      _ = |(rc1 - rc2) * Real.sin p.2 + rc2 * (Real.sin p.2 - Real.sin q.2)| := by ring_nf
      _ ≤ |(rc1 - rc2) * Real.sin p.2| + |rc2 * (Real.sin p.2 - Real.sin q.2)| := abs_add_le _ _
      _ = |rc1 - rc2| * |Real.sin p.2| + |rc2| * |Real.sin p.2 - Real.sin q.2| := by
          rw [abs_mul, abs_mul]
      _ ≤ |p.1 - q.1| * 1 + 1 * |p.2 - q.2| := by
          gcongr
          · exact Real.abs_sin_le_one _
          · linarith
      _ = |p.1 - q.1| + |p.2 - q.2| := by ring
  have huc_d : |uc1 - uc2| ≤ |p.1 - q.1| + |p.2 - q.2| := by
    have h := (clampInterval_lipschitz ε₀).dist_le_mul (rc1 * Real.sin p.2) (rc2 * Real.sin q.2)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
    exact h.trans h_rsin
  have hf_d : |f uc1 - f uc2| ≤ (Lf : ℝ) * (|p.1 - q.1| + |p.2 - q.2|) := by
    have h := hf_lip.dist_le_mul uc1 huc1_mem uc2 huc2_mem
    simp only [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left huc_d Lf.coe_nonneg)
  have hrcos : |rc1 * Real.cos p.2 - rc2 * Real.cos q.2| ≤ |p.1 - q.1| + |p.2 - q.2| := by
    calc |rc1 * Real.cos p.2 - rc2 * Real.cos q.2|
      _ = |(rc1 - rc2) * Real.cos p.2 + rc2 * (Real.cos p.2 - Real.cos q.2)| := by ring_nf
      _ ≤ |rc1 - rc2| * |Real.cos p.2| + |rc2| * |Real.cos p.2 - Real.cos q.2| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ |p.1 - q.1| * 1 + 1 * |p.2 - q.2| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · linarith
      _ = |p.1 - q.1| + |p.2 - q.2| := by ring
  set B1 := 2 * α * rc1 * Real.cos p.2 + rc1 * Real.sin p.2 * f uc1
  set B2 := 2 * α * rc2 * Real.cos q.2 + rc2 * Real.sin q.2 * f uc2
  have hB1 : |B1| ≤ 3 := by
    have h1 : |2 * α * rc1 * Real.cos p.2| ≤ 2 := by
      calc |2 * α * rc1 * Real.cos p.2|
        _ = 2 * α * |rc1| * |Real.cos p.2| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg hα0]
        _ ≤ 2 * 1 * 1 * 1 := by
            gcongr
            · linarith
            · exact Real.abs_cos_le_one _
        _ = 2 := by ring
    have h2 : |rc1 * Real.sin p.2 * f uc1| ≤ 1 / 2 := by
      calc |rc1 * Real.sin p.2 * f uc1|
        _ = |rc1| * |Real.sin p.2| * |f uc1| := by rw [abs_mul, abs_mul]
        _ ≤ 1 * 1 * (1 / 2) := by
            gcongr
            · linarith
            · exact Real.abs_sin_le_one _
        _ = 1 / 2 := by ring
    calc |B1| ≤ |2 * α * rc1 * Real.cos p.2| + |rc1 * Real.sin p.2 * f uc1| := abs_add_le _ _
      _ ≤ 3 := by linarith
  have hB_d : |B1 - B2| ≤ (3 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := by
    have ht1 : |2 * α * (rc1 * Real.cos p.2 - rc2 * Real.cos q.2)| ≤
        2 * (|p.1 - q.1| + |p.2 - q.2|) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hα0]
      gcongr; linarith
    have ht2 : |(rc1 * Real.sin p.2) * f uc1 - (rc2 * Real.sin q.2) * f uc2| ≤
        (1 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := by
      have h_eq : (rc1 * Real.sin p.2) * f uc1 - (rc2 * Real.sin q.2) * f uc2 =
          (rc1 * Real.sin p.2 - rc2 * Real.sin q.2) * f uc1 +
            (rc2 * Real.sin q.2) * (f uc1 - f uc2) := by ring
      have hrs2 : |rc2 * Real.sin q.2| ≤ 1 := by
        rw [abs_mul]
        calc |rc2| * |Real.sin q.2| ≤ 1 * 1 := by
              gcongr
              · linarith
              · exact Real.abs_sin_le_one _
          _ = 1 := mul_one 1
      rw [h_eq]
      calc |(rc1 * Real.sin p.2 - rc2 * Real.sin q.2) * f uc1 +
            (rc2 * Real.sin q.2) * (f uc1 - f uc2)|
        _ ≤ |rc1 * Real.sin p.2 - rc2 * Real.sin q.2| * |f uc1| +
            |rc2 * Real.sin q.2| * |f uc1 - f uc2| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ (|p.1 - q.1| + |p.2 - q.2|) * (1 / 2) +
            1 * ((Lf : ℝ) * (|p.1 - q.1| + |p.2 - q.2|)) := by gcongr
        _ ≤ (1 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := by linarith
    have hB_eq : B1 - B2 = 2 * α * (rc1 * Real.cos p.2 - rc2 * Real.cos q.2) +
        ((rc1 * Real.sin p.2) * f uc1 - (rc2 * Real.sin q.2) * f uc2) := by
      dsimp [B1, B2]; ring
    rw [hB_eq]
    calc |2 * α * (rc1 * Real.cos p.2 - rc2 * Real.cos q.2) +
          ((rc1 * Real.sin p.2) * f uc1 - (rc2 * Real.sin q.2) * f uc2)|
      _ ≤ |2 * α * (rc1 * Real.cos p.2 - rc2 * Real.cos q.2)| +
          |(rc1 * Real.sin p.2) * f uc1 - (rc2 * Real.sin q.2) * f uc2| := abs_add_le _ _
      _ ≤ (3 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := by linarith
  have hcomp1 : |(polarTruncRHS f ε₀ α p).1 - (polarTruncRHS f ε₀ α q).1| ≤
      (6 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := by
    have h_eq : (polarTruncRHS f ε₀ α p).1 - (polarTruncRHS f ε₀ α q).1 =
        -(Real.cos p.2 - Real.cos q.2) * B1 - Real.cos q.2 * (B1 - B2) := by
      dsimp [polarTruncRHS, B1, B2, rc1, rc2, uc1, uc2]; ring
    rw [h_eq]
    calc |-(Real.cos p.2 - Real.cos q.2) * B1 - Real.cos q.2 * (B1 - B2)|
      _ ≤ |-(Real.cos p.2 - Real.cos q.2) * B1| + |Real.cos q.2 * (B1 - B2)| := abs_sub _ _
      _ = |Real.cos p.2 - Real.cos q.2| * |B1| + |Real.cos q.2| * |B1 - B2| := by
          rw [abs_mul, abs_neg, abs_mul]
      _ ≤ |p.2 - q.2| * 3 + 1 * ((3 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|)) := by
          gcongr; exact Real.abs_cos_le_one _
      _ ≤ (6 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := by linarith
  have hcomp2 : |(polarTruncRHS f ε₀ α p).2 - (polarTruncRHS f ε₀ α q).2| ≤
      (3 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := by
    have hsin_sq : |Real.sin p.2 ^ 2 - Real.sin q.2 ^ 2| ≤ 2 * |p.2 - q.2| := by
      have h_eq : Real.sin p.2 ^ 2 - Real.sin q.2 ^ 2 =
          (Real.sin p.2 - Real.sin q.2) * (Real.sin p.2 + Real.sin q.2) := by ring
      rw [h_eq, abs_mul]
      have hsum : |Real.sin p.2 + Real.sin q.2| ≤ 2 := by
        calc |Real.sin p.2 + Real.sin q.2| ≤ |Real.sin p.2| + |Real.sin q.2| := abs_add_le _ _
          _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
          _ = 2 := by norm_num
      calc |Real.sin p.2 - Real.sin q.2| * |Real.sin p.2 + Real.sin q.2|
        _ ≤ |Real.sin p.2 - Real.sin q.2| * 2 := by gcongr
        _ ≤ |p.2 - q.2| * 2 := by gcongr
        _ = 2 * |p.2 - q.2| := by ring
    have hsinq_sq : Real.sin q.2 ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have h_eq : (polarTruncRHS f ε₀ α p).2 - (polarTruncRHS f ε₀ α q).2 =
        α * (Real.sin (2 * p.2) - Real.sin (2 * q.2)) +
          ((Real.sin p.2 ^ 2 - Real.sin q.2 ^ 2) * f uc1 +
            Real.sin q.2 ^ 2 * (f uc1 - f uc2)) := by
      dsimp [polarTruncRHS, uc1, uc2]; ring
    rw [h_eq]
    have htri1 := abs_add_le (α * (Real.sin (2 * p.2) - Real.sin (2 * q.2)))
      ((Real.sin p.2 ^ 2 - Real.sin q.2 ^ 2) * f uc1 + Real.sin q.2 ^ 2 * (f uc1 - f uc2))
    have htri2 := abs_add_le ((Real.sin p.2 ^ 2 - Real.sin q.2 ^ 2) * f uc1)
      (Real.sin q.2 ^ 2 * (f uc1 - f uc2))
    calc |α * (Real.sin (2 * p.2) - Real.sin (2 * q.2)) +
          ((Real.sin p.2 ^ 2 - Real.sin q.2 ^ 2) * f uc1 +
            Real.sin q.2 ^ 2 * (f uc1 - f uc2))|
      _ ≤ |α * (Real.sin (2 * p.2) - Real.sin (2 * q.2))| +
          (|(Real.sin p.2 ^ 2 - Real.sin q.2 ^ 2) * f uc1| +
            |Real.sin q.2 ^ 2 * (f uc1 - f uc2)|) := by linarith
      _ = |α| * |Real.sin (2 * p.2) - Real.sin (2 * q.2)| +
          (|Real.sin p.2 ^ 2 - Real.sin q.2 ^ 2| * |f uc1| +
            Real.sin q.2 ^ 2 * |f uc1 - f uc2|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin q.2))]
      _ ≤ 1 * (2 * |p.2 - q.2|) +
          (2 * |p.2 - q.2| * (1 / 2) + 1 * ((Lf : ℝ) * (|p.1 - q.1| + |p.2 - q.2|))) := by
          gcongr; rw [abs_of_nonneg hα0]; linarith
      _ ≤ (3 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := by linarith
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change max |(polarTruncRHS f ε₀ α p).1 - (polarTruncRHS f ε₀ α q).1|
    |(polarTruncRHS f ε₀ α p).2 - (polarTruncRHS f ε₀ α q).2| ≤
    (12 + 4 * (Lf : ℝ)) * max |p.1 - q.1| |p.2 - q.2|
  have h1_le : |p.1 - q.1| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_left _ _
  have h2_le : |p.2 - q.2| ≤ max |p.1 - q.1| |p.2 - q.2| := le_max_right _ _
  have hmax_nn : 0 ≤ max |p.1 - q.1| |p.2 - q.2| := (abs_nonneg _).trans h1_le
  refine max_le ?_ ?_
  · calc |(polarTruncRHS f ε₀ α p).1 - (polarTruncRHS f ε₀ α q).1|
      _ ≤ (6 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := hcomp1
      _ ≤ (6 + (Lf : ℝ)) * (2 * max |p.1 - q.1| |p.2 - q.2|) := by gcongr; linarith
      _ ≤ (12 + 4 * (Lf : ℝ)) * max |p.1 - q.1| |p.2 - q.2| := by
          have hLf_nn : 0 ≤ (Lf : ℝ) := NNReal.coe_nonneg Lf
          nlinarith
  · calc |(polarTruncRHS f ε₀ α p).2 - (polarTruncRHS f ε₀ α q).2|
      _ ≤ (3 + (Lf : ℝ)) * (|p.1 - q.1| + |p.2 - q.2|) := hcomp2
      _ ≤ (3 + (Lf : ℝ)) * (2 * max |p.1 - q.1| |p.2 - q.2|) := by gcongr; linarith
      _ ≤ (12 + 4 * (Lf : ℝ)) * max |p.1 - q.1| |p.2 - q.2| := by
          have hLf_nn : 0 ≤ (Lf : ℝ) := NNReal.coe_nonneg Lf
          nlinarith

private lemma antitoneOn_Ici_zero_of_deriv_nonpos {g g' : ℝ → ℝ}
    (hd : ∀ s ≥ 0, HasDerivAt g (g' s) s) (hnonpos : ∀ s > 0, g' s ≤ 0) :
    AntitoneOn g (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ by
      rw [interior_Ici] at hs
      exact (hd s hs.le).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ?_)
  rw [interior_Ici] at hs
  rw [(hd s hs.le).deriv]
  exact hnonpos s hs

/-- Existence of a lifted polar representation `x(t) = r(t) sin θ(t)`, `v(t) = r(t) cos θ(t)`
with `r(0) = x₀ > 0`, `θ(0) = π / 2`, `r(t) > 0`, and `θ'(t) = polarThetaRHS f α (θ t) (x t)`
on `[0, T]` for all small `x₀ > 0` and `α ∈ [0, 1)`. -/
theorem exists_lifted_polar_angle {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ → ∀ α : ℝ, 0 ≤ α → α < 1 → ∀ T : ℝ, 0 ≤ T →
      ∃ r θ : ℝ → ℝ,
        r 0 = x₀ ∧ θ 0 = Real.pi / 2 ∧
        (∀ t ∈ Icc 0 T,
          0 < r t ∧
          pendulumX f x₀ α t = r t * Real.sin (θ t) ∧
          pendulumV f x₀ α t = r t * Real.cos (θ t) ∧
          HasDerivAt θ (polarThetaRHS f α (θ t) (pendulumX f x₀ α t)) t) := by
  obtain ⟨ε₀, hε₀, C, hC, hε₀_le1, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ₀, hδ₀, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  let δ : ℝ := min δ₀ (ε₀ / 4)
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le α hα0 hα1 T hT ↦ ?_⟩
  obtain ⟨K, hK⟩ :=
    lipschitzWith_polarTruncRHS hf.1 hε₀ hε₀_le1 (fun u hu ↦ (hloc u hu).2.1) hα0 hα1
  let step : ℝ := 1 / (2 * ((K + 1 : ℝ≥0) : ℝ))
  have hstep_pos : 0 < step := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (T / step)
  have hT_le : T ≤ (n + 1 : ℕ) * step := by
    have h1 : T < (n : ℝ) * step := (div_lt_iff₀ hstep_pos).mp hn
    have h2 : (n : ℝ) * step ≤ (n + 1 : ℕ) * step := by push_cast; nlinarith
    linarith
  obtain ⟨p, hp0, hp_sol_big⟩ := exists_forward_sol_of_lipschitz_steps hK (x₀, Real.pi / 2) n
  have hsub_T : Icc (0 : ℝ) T ⊆ Icc 0 ((n + 1 : ℕ) * step) :=
    fun s hs ↦ ⟨hs.1, hs.2.trans hT_le⟩
  have hp_sol : ∀ t ∈ Icc 0 T, HasDerivWithinAt p (polarTruncRHS f ε₀ α (p t)) (Icc 0 T) t :=
    fun t ht ↦ (hp_sol_big t (hsub_T ht)).mono hsub_T
  let r : ℝ → ℝ := fun t ↦ (p t).1
  let θ : ℝ → ℝ := fun t ↦ (p t).2
  have hx₀_abs : |x₀| ≤ δ₀ := by
    rw [abs_of_pos hx₀_pos]; exact hx₀_le.trans (min_le_left _ _)
  have hx₀_ε : x₀ ≤ ε₀ / 4 := hx₀_le.trans (min_le_right _ _)
  obtain ⟨_, _, hsol_xv, hstab_xv⟩ := hstab x₀ hx₀_abs α hα0
  have hr_deriv_all :
      ∀ t ∈ Icc 0 T, HasDerivWithinAt r ((polarTruncRHS f ε₀ α (p t)).1) (Icc 0 T) t :=
    fun t ht ↦ (hp_sol t ht).fst
  have hθ_deriv_all :
      ∀ t ∈ Icc 0 T, HasDerivWithinAt θ ((polarTruncRHS f ε₀ α (p t)).2) (Icc 0 T) t :=
    fun t ht ↦ (hp_sol t ht).snd
  have hr_cont : ContinuousOn r (Icc 0 T) := fun t ht ↦ (hr_deriv_all t ht).continuousWithinAt
  have hr_bound : ∀ t ∈ Icc 0 T, |r t| < ε₀ := by
    intro t ht
    by_contra hnot
    push Not at hnot
    have hr0_lt : |r 0| < ε₀ := by
      have : r 0 = x₀ := congrArg Prod.fst hp0
      rw [this, abs_of_pos hx₀_pos]; linarith
    have habs_cont : ContinuousOn (fun s ↦ |r s|) (Icc 0 t) :=
      continuous_abs.comp_continuousOn (hr_cont.mono (Icc_subset_Icc_right ht.2))
    let S₁ : Set ℝ := Icc 0 t ∩ (fun s ↦ |r s|) ⁻¹' Ici ε₀
    have hS₁_ne : S₁.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩
    have hS₁_bdd : BddBelow S₁ := ⟨0, fun s hs ↦ hs.1.1⟩
    have hS₁_closed : IsClosed S₁ :=
      habs_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    let t₁ : ℝ := sInf S₁
    have ht₁_mem : t₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
    have ht₁ : t₁ ∈ Icc 0 t := ht₁_mem.1
    have ht₁_ge : ε₀ ≤ |r t₁| := ht₁_mem.2
    obtain ⟨t₂, ht₂, ht₂_eq⟩ := intermediate_value_Icc ht₁.1
      (habs_cont.mono (Icc_subset_Icc_right ht₁.2)) ⟨hr0_lt.le, ht₁_ge⟩
    have ht₂_le_t₁ : t₁ ≤ t₂ := csInf_le hS₁_bdd ⟨⟨ht₂.1, ht₂.2.trans ht₁.2⟩, ht₂_eq.ge⟩
    have ht₁_eq : |r t₁| = ε₀ := by
      have : t₂ = t₁ := le_antisymm ht₂.2 ht₂_le_t₁
      rwa [this] at ht₂_eq
    have hrs_le_Icc : ∀ s ∈ Icc 0 t₁, |r s| ≤ ε₀ := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ht₁_eq.le
      · by_contra hgt; push Not at hgt
        have : t₁ ≤ s := csInf_le hS₁_bdd ⟨⟨hs.1, hs.2.trans ht₁.2⟩, hgt.le⟩
        linarith
    have ht₁_T : t₁ ∈ Icc 0 T := ⟨ht₁.1, ht₁.2.trans ht.2⟩
    let u : ℝ → ℝ := fun s ↦ r s * Real.sin (θ s)
    let w : ℝ → ℝ := fun s ↦ r s * Real.cos (θ s)
    have hsol_uw : IsPendulumPhaseSolOn f α (Icc 0 t₁) u w := by
      intro s hs
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht₁_T.2⟩
      have hrs_le : |r s| ≤ ε₀ := hrs_le_Icc s hs
      have hus_le : |u s| ≤ ε₀ := by
        dsimp [u]; rw [abs_mul]
        calc |r s| * |Real.sin (θ s)| ≤ ε₀ * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = ε₀ := mul_one ε₀
      have hr_s := hr_deriv_all s hsT
      have hθ_s := hθ_deriv_all s hsT
      have hsub_t₁ : Icc 0 t₁ ⊆ Icc 0 T := fun z hz ↦ ⟨hz.1, hz.2.trans ht₁_T.2⟩
      have hdu : HasDerivWithinAt u (w s) (Icc 0 t₁) s := by
        convert ((hr_s.mono hsub_t₁).fun_mul
          ((Real.hasDerivAt_sin (θ s)).comp_hasDerivWithinAt s
            (hθ_s.mono hsub_t₁))) using 1
        · rfl
        · unfold polarTruncRHS; dsimp only [r, θ, u, w, Function.comp_apply]
          rw [clampInterval_eq_self hrs_le, clampInterval_eq_self hus_le, Real.sin_two_mul]
          ring
      have hdw : HasDerivWithinAt w (-2 * α * w s - u s * (1 + f (u s))) (Icc 0 t₁) s := by
        convert ((hr_s.mono hsub_t₁).fun_mul
          ((Real.hasDerivAt_cos (θ s)).comp_hasDerivWithinAt s
            (hθ_s.mono hsub_t₁))) using 1
        · rfl
        · unfold polarTruncRHS; dsimp only [r, θ, u, w, Function.comp_apply]
          rw [clampInterval_eq_self hrs_le, clampInterval_eq_self hus_le, Real.sin_two_mul]
          have hcs : Real.cos (p s).2 ^ 2 + Real.sin (p s).2 ^ 2 = 1 :=
            Real.cos_sq_add_sin_sq (p s).2
          linear_combination (2 * α * (p s).1 * Real.cos (p s).2 +
            (p s).1 * Real.sin (p s).2 * f ((p s).1 * Real.sin (p s).2)) * hcs
      convert HasDerivWithinAt.prodMk hdu hdw using 1
      simp [pendulumRHS_def]
    have heq := pendulum_sol_unique_on_Icc hf.1 hε₀ hsol_uw
      (fun s hs ↦ (hsol_xv s hs.1).hasDerivWithinAt)
      (fun s hs ↦ by
        dsimp [u]; rw [abs_mul]
        calc |r s| * |Real.sin (θ s)| ≤ ε₀ * 1 := by
              gcongr
              · exact hrs_le_Icc s hs
              · exact Real.abs_sin_le_one _
          _ = ε₀ := mul_one ε₀)
      (fun s hs ↦ (hstab_xv s hs.1).1.le)
      (by
        have hr0 : r 0 = x₀ := congrArg Prod.fst hp0
        have hθ0 : θ 0 = Real.pi / 2 := congrArg Prod.snd hp0
        have hinit := hstab x₀ hx₀_abs α hα0
        simp [u, w, hr0, hθ0, hinit.1, hinit.2.1])
    have hpt₁ := heq ⟨ht₁.1, le_rfl⟩
    have hxt₁ : u t₁ = pendulumX f x₀ α t₁ := congrArg Prod.fst hpt₁
    have hvt₁ : w t₁ = pendulumV f x₀ α t₁ := congrArg Prod.snd hpt₁
    have hrt₁_sq : r t₁ ^ 2 = pendulumX f x₀ α t₁ ^ 2 + pendulumV f x₀ α t₁ ^ 2 := by
      rw [← hxt₁, ← hvt₁]; dsimp [u, w]
      have hcs : Real.sin (θ t₁) ^ 2 + Real.cos (θ t₁) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ t₁)
      linear_combination -r t₁ ^ 2 * hcs
    have hE_le : pendulumEnergy f (pendulumX f x₀ α t₁) (pendulumV f x₀ α t₁) ≤
        3 * x₀ ^ 2 / 4 := by
      have h0 : pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) ≤ 3 * x₀ ^ 2 / 4 := by
        have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
          (fun z hz ↦ (hloc z hz).2.1) (hx₀_abs.trans ‹δ₀ ≤ ε₀›)).2
        have hinit := hstab x₀ hx₀_abs α hα0
        simp only [pendulumEnergy_def]
        rw [hinit.1, hinit.2.1]; linarith
      have hdE : ∀ s ≥ 0, HasDerivAt
          (fun τ ↦ pendulumEnergy f (pendulumX f x₀ α τ) (pendulumV f x₀ α τ))
          (-2 * α * pendulumV f x₀ α s ^ 2) s :=
        fun s hs ↦ hasDerivAt_pendulumEnergy hf.1.continuous
          (hsol_xv s hs).fst (hsol_xv s hs).snd
      have hanti : AntitoneOn
          (fun τ ↦ pendulumEnergy f (pendulumX f x₀ α τ) (pendulumV f x₀ α τ)) (Ici 0) :=
        antitoneOn_Ici_zero_of_deriv_nonpos hdE
          (fun s _ ↦ by nlinarith [sq_nonneg (pendulumV f x₀ α s)])
      exact (hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht₁.1 ht₁.1).trans h0
    have hpot_t1 := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun z hz ↦ (hloc z hz).2.1) (hstab_xv t₁ ht₁.1).1.le).1
    simp only [pendulumEnergy_def] at hE_le
    have hrt1_small : r t₁ ^ 2 ≤ 3 * x₀ ^ 2 := by
      linarith [sq_nonneg (pendulumV f x₀ α t₁)]
    have : ε₀ ^ 2 ≤ 3 * x₀ ^ 2 := by
      rw [← sq_abs, ht₁_eq] at hrt1_small; exact hrt1_small
    nlinarith
  have hsol_all : IsPendulumPhaseSolOn f α (Icc 0 T)
      (fun s ↦ r s * Real.sin (θ s)) (fun s ↦ r s * Real.cos (θ s)) := by
    intro s hs
    have hrs_le : |r s| ≤ ε₀ := (hr_bound s hs).le
    have hus_le : |r s * Real.sin (θ s)| ≤ ε₀ := by
      rw [abs_mul]
      calc |r s| * |Real.sin (θ s)| ≤ ε₀ * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = ε₀ := mul_one ε₀
    have hdu :
        HasDerivWithinAt (fun t ↦ r t * Real.sin (θ t)) (r s * Real.cos (θ s)) (Icc 0 T) s := by
      convert ((hr_deriv_all s hs).fun_mul
        ((Real.hasDerivAt_sin (θ s)).comp_hasDerivWithinAt s (hθ_deriv_all s hs))) using 1
      · rfl
      · unfold polarTruncRHS; dsimp only [r, θ, Function.comp_apply]
        rw [clampInterval_eq_self hrs_le, clampInterval_eq_self hus_le, Real.sin_two_mul]
        ring
    have hdw : HasDerivWithinAt (fun t ↦ r t * Real.cos (θ t))
        (-2 * α * (r s * Real.cos (θ s)) - (r s * Real.sin (θ s)) * (1 + f (r s * Real.sin (θ s))))
        (Icc 0 T) s := by
      convert ((hr_deriv_all s hs).fun_mul
        ((Real.hasDerivAt_cos (θ s)).comp_hasDerivWithinAt s (hθ_deriv_all s hs))) using 1
      · rfl
      · unfold polarTruncRHS; dsimp only [r, θ, Function.comp_apply]
        rw [clampInterval_eq_self hrs_le, clampInterval_eq_self hus_le, Real.sin_two_mul]
        have hcs : Real.cos (p s).2 ^ 2 + Real.sin (p s).2 ^ 2 = 1 :=
          Real.cos_sq_add_sin_sq (p s).2
        linear_combination (2 * α * (p s).1 * Real.cos (p s).2 +
          (p s).1 * Real.sin (p s).2 * f ((p s).1 * Real.sin (p s).2)) * hcs
    convert HasDerivWithinAt.prodMk hdu hdw using 1
    simp [pendulumRHS_def]
  have heq_all := pendulum_sol_unique_on_Icc hf.1 hε₀ hsol_all
    (fun s hs ↦ (hsol_xv s hs.1).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [abs_mul]
      calc |r s| * |Real.sin (θ s)| ≤ ε₀ * 1 := by
            gcongr
            · exact (hr_bound s hs).le
            · exact Real.abs_sin_le_one _
        _ = ε₀ := mul_one ε₀)
    (fun s hs ↦ (hstab_xv s hs.1).1.le)
    (by
      have hr0 : r 0 = x₀ := congrArg Prod.fst hp0
      have hθ0 : θ 0 = Real.pi / 2 := congrArg Prod.snd hp0
      have hinit := hstab x₀ hx₀_abs α hα0
      simp [hr0, hθ0, hinit.1, hinit.2.1])
  have hr_pos : ∀ t ∈ Icc 0 T, 0 < r t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hr0_pos : 0 < r 0 := by dsimp [r]; rw [congrArg Prod.fst hp0]; exact hx₀_pos
    have hr_cont_t : ContinuousOn r (Icc 0 t) := hr_cont.mono (Icc_subset_Icc_right ht.2)
    let S₀ : Set ℝ := Icc 0 t ∩ r ⁻¹' Iic 0
    have hS₀_ne : S₀.Nonempty := ⟨t, ⟨ht.1, le_rfl⟩, hle⟩
    have hS₀_bdd : BddBelow S₀ := ⟨0, fun s hs ↦ hs.1.1⟩
    have hS₀_closed : IsClosed S₀ :=
      hr_cont_t.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₀ : ℝ := sInf S₀
    have ht₀_mem : t₀ ∈ S₀ := hS₀_closed.csInf_mem hS₀_ne hS₀_bdd
    have ht₀ : t₀ ∈ Icc 0 t := ht₀_mem.1
    have ht₀_le : r t₀ ≤ 0 := ht₀_mem.2
    obtain ⟨t₃, ht₃, ht₃_eq⟩ := intermediate_value_Icc ht₀.1
      (hr_cont_t.neg.mono (Icc_subset_Icc_right ht₀.2))
      ⟨show (-r) 0 ≤ 0 by dsimp; linarith, show 0 ≤ (-r) t₀ by dsimp; linarith⟩
    have ht₃_r_eq : r t₃ = 0 := by change -r t₃ = 0 at ht₃_eq; linarith
    have ht₃_ge : t₀ ≤ t₃ := csInf_le hS₀_bdd ⟨⟨ht₃.1, ht₃.2.trans ht₀.2⟩, ht₃_r_eq.le⟩
    have ht₀_eq : r t₀ = 0 := by
      have : t₃ = t₀ := le_antisymm ht₃.2 ht₃_ge
      rwa [this] at ht₃_r_eq
    have ht₀_T : t₀ ∈ Icc 0 T := ⟨ht₀.1, ht₀.2.trans ht.2⟩
    let g_exp : ℝ → ℝ := fun s ↦ Real.exp (3 * s) * r s
    have hg_mono : MonotoneOn g_exp (Icc 0 t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀)
        (fun s hs ↦ (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hr_cont.mono (Icc_subset_Icc_right ht₀_T.2)) s hs)
        (fun s hs ↦ ?_)
        (fun s hs ↦ ?_)
      · rw [interior_Icc] at hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht₀_T.2⟩
        have hd_r : HasDerivAt r ((polarTruncRHS f ε₀ α (p s)).1) s :=
          (hr_deriv_all s hsT).hasDerivAt (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht₀_T.2))
        have hd_e : HasDerivAt (fun τ : ℝ ↦ Real.exp (3 * τ)) (Real.exp (3 * s) * 3) s := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul 3).exp
        exact (hd_e.fun_mul hd_r).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hs
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht₀_T.2⟩
        have hd_r : HasDerivAt r ((polarTruncRHS f ε₀ α (p s)).1) s :=
          (hr_deriv_all s hsT).hasDerivAt (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht₀_T.2))
        have hd_e : HasDerivAt (fun τ : ℝ ↦ Real.exp (3 * τ)) (Real.exp (3 * s) * 3) s := by
          simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul 3).exp
        rw [(hd_e.fun_mul hd_r).deriv]
        have hrs_le : |r s| ≤ ε₀ := (hr_bound s hsT).le
        have hus_le : |r s * Real.sin (θ s)| ≤ ε₀ := by
          rw [abs_mul]
          calc |r s| * |Real.sin (θ s)| ≤ ε₀ * 1 := by gcongr; exact Real.abs_sin_le_one _
            _ = ε₀ := mul_one ε₀
        have hrs_nn : 0 ≤ r s := by
          by_contra hneg; push Not at hneg
          have : t₀ ≤ s := csInf_le hS₀_bdd ⟨⟨hs.1.le, hs.2.le.trans ht₀.2⟩, hneg.le⟩
          linarith [hs.2]
        have hF1 : (polarTruncRHS f ε₀ α (p s)).1 =
            r s * (-Real.cos (θ s) * (2 * α * Real.cos (θ s) +
              Real.sin (θ s) * f (r s * Real.sin (θ s)))) := by
          simp only [polarTruncRHS, r, θ, clampInterval_eq_self hrs_le,
            clampInterval_eq_self hus_le]
          ring
        rw [hF1]
        have hcoeff_le : |-Real.cos (θ s) * (2 * α * Real.cos (θ s) +
            Real.sin (θ s) * f (r s * Real.sin (θ s)))| ≤ 3 := by
          rw [abs_mul, abs_neg]
          have h1 : |Real.cos (θ s)| ≤ 1 := Real.abs_cos_le_one _
          have h2 : |2 * α * Real.cos (θ s) + Real.sin (θ s) * f (r s * Real.sin (θ s))| ≤ 3 := by
            calc |2 * α * Real.cos (θ s) + Real.sin (θ s) * f (r s * Real.sin (θ s))|
              _ ≤ |2 * α * Real.cos (θ s)| + |Real.sin (θ s) * f (r s * Real.sin (θ s))| :=
                  abs_add_le _ _
              _ = 2 * α * |Real.cos (θ s)| + |Real.sin (θ s)| * |f (r s * Real.sin (θ s))| := by
                  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                    abs_of_nonneg hα0, abs_mul]
              _ ≤ 2 * 1 * 1 + 1 * (1 / 2) := by
                  have hsin1 := Real.abs_sin_le_one (θ s)
                  have hf1 := (hloc _ hus_le).2.1
                  nlinarith [abs_nonneg (Real.cos (θ s)), abs_nonneg (Real.sin (θ s))]
              _ ≤ 3 := by norm_num
          nlinarith [abs_nonneg (Real.cos (θ s))]
        have hlo := (abs_le.mp hcoeff_le).1
        have hexp_pos : 0 < Real.exp (3 * s) := Real.exp_pos _
        have hprod : 0 ≤ Real.exp (3 * s) * r s *
            (3 + (-Real.cos (θ s) * (2 * α * Real.cos (θ s) +
              Real.sin (θ s) * f (r s * Real.sin (θ s))))) :=
          mul_nonneg (mul_nonneg hexp_pos.le hrs_nn) (by linarith)
        linarith
    have h0_le := hg_mono ⟨le_rfl, ht₀.1⟩ ⟨ht₀.1, le_rfl⟩ ht₀.1
    dsimp [g_exp] at h0_le
    rw [ht₀_eq, mul_zero, mul_zero, Real.exp_zero, one_mul] at h0_le
    linarith
  let projT (s : ℝ) : ℝ := max 0 (min T s)
  have hproj_mem : ∀ s : ℝ, projT s ∈ Icc 0 T := fun s ↦
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hproj_eq : ∀ s ∈ Icc 0 T, projT s = s := fun s hs ↦ by
    dsimp [projT]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hproj_cont : Continuous projT := continuous_const.max (continuous_const.min continuous_id)
  have hθ_cont_Icc : ContinuousOn θ (Icc 0 T) := fun s hs ↦ (hθ_deriv_all s hs).continuousWithinAt
  have hx_deriv : ∀ s ≥ 0, HasDerivAt (pendulumX f x₀ α)
      ((pendulumRHS f α (pendulumX f x₀ α s, pendulumV f x₀ α s)).1) s :=
    fun s hs ↦ (hsol_xv s hs).fst
  have hx_cont_Icc : ContinuousOn (pendulumX f x₀ α) (Icc 0 T) :=
    fun s hs ↦ (hx_deriv s hs.1).continuousAt.continuousWithinAt
  let g_θ : ℝ → ℝ := fun s ↦ polarThetaRHS f α (θ (projT s)) (pendulumX f x₀ α (projT s))
  have hg_θ_cont : Continuous g_θ := by
    have h1 : Continuous (fun s ↦ θ (projT s)) := hθ_cont_Icc.comp_continuous hproj_cont hproj_mem
    have h2 : Continuous (fun s ↦ pendulumX f x₀ α (projT s)) :=
      hx_cont_Icc.comp_continuous hproj_cont hproj_mem
    have hsin2 : Continuous (fun s ↦ α * Real.sin (2 * θ (projT s))) :=
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul h1))
    have hsinf : Continuous (fun s ↦ Real.sin (θ (projT s)) ^ 2 * f (pendulumX f x₀ α (projT s))) :=
      ((Real.continuous_sin.comp h1).pow 2).mul (hf.1.continuous.comp h2)
    have hsum : Continuous (fun s ↦ (1 : ℝ) + α * Real.sin (2 * θ (projT s)) +
        Real.sin (θ (projT s)) ^ 2 * f (pendulumX f x₀ α (projT s))) :=
      (continuous_const.add hsin2).add hsinf
    simpa only [g_θ, polarThetaRHS] using hsum
  let θ_ext : ℝ → ℝ := fun t ↦ Real.pi / 2 + ∫ s in (0 : ℝ)..t, g_θ s
  have hθ_ext_deriv : ∀ t : ℝ, HasDerivAt θ_ext (g_θ t) t := fun t ↦
    (integral_hasDerivAt_right (hg_θ_cont.intervalIntegrable 0 t)
      (hg_θ_cont.stronglyMeasurableAtFilter _ _) hg_θ_cont.continuousAt).const_add (Real.pi / 2)
  have hθ_ext_eq : ∀ t ∈ Icc 0 T, θ_ext t = θ t := by
    have hdiff_zero : ∀ t ∈ interior (Icc 0 T),
        HasDerivAt (θ_ext - θ) 0 t := by
      intro t ht
      rw [interior_Icc] at ht
      have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hd1 : HasDerivAt θ_ext (g_θ t) t := hθ_ext_deriv t
      have hd2 : HasDerivAt θ ((polarTruncRHS f ε₀ α (p t)).2) t :=
        (hθ_deriv_all t htT).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      convert hd1.sub hd2 using 1
      dsimp [g_θ, polarThetaRHS, polarTruncRHS]
      have hrs_le : |r t| ≤ ε₀ := (hr_bound t htT).le
      have hus_le : |r t * Real.sin (θ t)| ≤ ε₀ := by
        rw [abs_mul]
        calc |r t| * |Real.sin (θ t)| ≤ ε₀ * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = ε₀ := mul_one ε₀
      have hxt : pendulumX f x₀ α t = r t * Real.sin (θ t) :=
        (congrArg Prod.fst (heq_all htT)).symm
      rw [hproj_eq t htT, clampInterval_eq_self hrs_le, clampInterval_eq_self hus_le, hxt]
      ring
    have hdiff_zero' : ∀ t ∈ interior (Icc 0 T),
        HasDerivAt (θ - θ_ext) 0 t := by
      intro t ht
      rw [interior_Icc] at ht
      have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hd1 : HasDerivAt θ_ext (g_θ t) t := hθ_ext_deriv t
      have hd2 : HasDerivAt θ ((polarTruncRHS f ε₀ α (p t)).2) t :=
        (hθ_deriv_all t htT).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      convert hd2.sub hd1 using 1
      dsimp [g_θ, polarThetaRHS, polarTruncRHS]
      have hrs_le : |r t| ≤ ε₀ := (hr_bound t htT).le
      have hus_le : |r t * Real.sin (θ t)| ≤ ε₀ := by
        rw [abs_mul]
        calc |r t| * |Real.sin (θ t)| ≤ ε₀ * 1 := by gcongr; exact Real.abs_sin_le_one _
          _ = ε₀ := mul_one ε₀
      have hxt : pendulumX f x₀ α t = r t * Real.sin (θ t) :=
        (congrArg Prod.fst (heq_all htT)).symm
      rw [hproj_eq t htT, clampInterval_eq_self hrs_le, clampInterval_eq_self hus_le, hxt]
      ring
    have hanti1 : AntitoneOn (θ_ext - θ) (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t ht ↦ ((hθ_ext_deriv t).continuousAt.continuousWithinAt.sub (hθ_cont_Icc t ht)))
        (fun t ht ↦ (hdiff_zero t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [(hdiff_zero t ht).deriv]
    have hanti2 : AntitoneOn (θ - θ_ext) (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t ht ↦ ((hθ_cont_Icc t ht).sub (hθ_ext_deriv t).continuousAt.continuousWithinAt))
        (fun t ht ↦ (hdiff_zero' t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [(hdiff_zero' t ht).deriv]
    intro t ht
    have h0_eq : θ_ext 0 - θ 0 = 0 := by
      have hθ0_val : θ 0 = Real.pi / 2 := congrArg Prod.snd hp0
      simp [θ_ext, hθ0_val]
    have hle1 := hanti1 ⟨le_rfl, hT⟩ ht ht.1
    have hle2 := hanti2 ⟨le_rfl, hT⟩ ht ht.1
    change θ_ext t - θ t ≤ θ_ext 0 - θ 0 at hle1
    change θ t - θ_ext t ≤ θ 0 - θ_ext 0 at hle2
    linarith
  refine ⟨r, θ_ext, congrArg Prod.fst hp0, by simp [θ_ext], fun t ht ↦ ?_⟩
  have hpt := heq_all ht
  rw [hθ_ext_eq t ht]
  refine ⟨hr_pos t ht, (congrArg Prod.fst hpt).symm, (congrArg Prod.snd hpt).symm, ?_⟩
  convert hθ_ext_deriv t using 1
  dsimp [g_θ]
  rw [hproj_eq t ht]

/-! ### 3. Half-Oscillation Time and Full Oscillation Time -/

/-- Predicate characterizing `τ_h > 0` as the half-oscillation time (`v(τ_h) = 0` and `v(t) < 0`
on `(0, τ_h)`). -/
def IsHalfOscillationTime (f : ℝ → ℝ) (x₀ α τ_h : ℝ) : Prop :=
  0 < τ_h ∧ pendulumV f x₀ α τ_h = 0 ∧ ∀ t ∈ Ioo 0 τ_h, pendulumV f x₀ α t < 0

/-- Half-oscillation time `τ̂(x₀, α)`: the infimum of positive times where `v(t, x₀, α) = 0`. -/
noncomputable def halfOscillationTime (f : ℝ → ℝ) (x₀ α : ℝ) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ pendulumV f x₀ α t = 0}

theorem halfOscillationTime_def (f : ℝ → ℝ) (x₀ α : ℝ) :
    halfOscillationTime f x₀ α = sInf {t : ℝ | 0 < t ∧ pendulumV f x₀ α t = 0} := rfl

/-- Turning-point amplitude `x̂₀ = -x(τ̂(x₀, α), x₀, α)` after a half-oscillation (`main.tex`
line 328). -/
noncomputable def halfOscillationAmp (f : ℝ → ℝ) (x₀ α : ℝ) : ℝ :=
  -pendulumX f x₀ α (halfOscillationTime f x₀ α)

theorem halfOscillationAmp_def (f : ℝ → ℝ) (x₀ α : ℝ) :
    halfOscillationAmp f x₀ α = -pendulumX f x₀ α (halfOscillationTime f x₀ α) := rfl

/-- Predicate characterizing `τ > τ̂` as the full oscillation time (`v(τ) = 0`, `v(t) > 0` on
`(τ̂, τ)`, `x(τ) > 0`, and `x'(τ) = 0` with `v'(τ) < 0`). -/
def IsOscillationTime (f : ℝ → ℝ) (x₀ α τ : ℝ) : Prop :=
  halfOscillationTime f x₀ α < τ ∧
  pendulumV f x₀ α τ = 0 ∧
  (∀ t ∈ Ioo (halfOscillationTime f x₀ α) τ, 0 < pendulumV f x₀ α t) ∧
  0 < pendulumX f x₀ α τ

/-- Full oscillation time `τ(x₀, α)`: the time when the solution starting at `(x₀, 0)` reaches
the next local maximum (`main.tex` line 59), i.e. the first zero of `v(·, x₀, α)` strictly after
`τ̂(x₀, α)`. -/
noncomputable def oscillationTime (f : ℝ → ℝ) (x₀ α : ℝ) : ℝ :=
  sInf {t : ℝ | halfOscillationTime f x₀ α < t ∧ pendulumV f x₀ α t = 0}

theorem oscillationTime_def (f : ℝ → ℝ) (x₀ α : ℝ) :
    oscillationTime f x₀ α =
      sInf {t : ℝ | halfOscillationTime f x₀ α < t ∧ pendulumV f x₀ α t = 0} := rfl

/-- Energy monotonicity along forward solutions `t ≥ 0` when `α ≥ 0`. -/
lemma energy_le_initial_of_nonneg {f : ℝ → ℝ} (hf : Continuous f) {α : ℝ} (hα : 0 ≤ α)
    {x v : ℝ → ℝ}
    (hsol : ∀ t ≥ 0, HasDerivAt (fun s ↦ (x s, v s)) (pendulumRHS f α (x t, v t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    pendulumEnergy f (x t) (v t) ≤ pendulumEnergy f (x 0) (v 0) := by
  have hdE : ∀ s ≥ 0, HasDerivAt (fun τ ↦ pendulumEnergy f (x τ) (v τ))
      (-2 * α * (v s) ^ 2) s :=
    fun s hs ↦ hasDerivAt_pendulumEnergy hf (hsol s hs).fst (hsol s hs).snd
  have hanti : AntitoneOn (fun τ ↦ pendulumEnergy f (x τ) (v τ)) (Ici 0) :=
    antitoneOn_Ici_zero_of_deriv_nonpos hdE (fun s _ ↦ by nlinarith [sq_nonneg (v s)])
  exact hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht

/-- Energy conservation along forward solutions `t ≥ 0` in the conservative case `α = 0`. -/
lemma energy_eq_initial_of_nonneg {f : ℝ → ℝ} (hf : Continuous f)
    {x v : ℝ → ℝ}
    (hsol : ∀ t ≥ 0, HasDerivAt (fun s ↦ (x s, v s)) (pendulumRHS f 0 (x t, v t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    pendulumEnergy f (x t) (v t) = pendulumEnergy f (x 0) (v 0) := by
  have hle := energy_le_initial_of_nonneg hf le_rfl hsol ht
  have hdE : ∀ s ≥ 0, HasDerivAt (fun τ ↦ -pendulumEnergy f (x τ) (v τ))
      (-(-2 * 0 * (v s) ^ 2)) s :=
    fun s hs ↦ (hasDerivAt_pendulumEnergy hf (hsol s hs).fst (hsol s hs).snd).neg
  have hanti : AntitoneOn (fun τ ↦ -pendulumEnergy f (x τ) (v τ)) (Ici 0) :=
    antitoneOn_Ici_zero_of_deriv_nonpos hdE (fun _ _ ↦ by simp)
  have hge := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  dsimp only at hge
  linarith

private lemma even_potential_integral_neg {f : ℝ → ℝ} {ε₀ y : ℝ}
    (hy0 : 0 ≤ y) (hyε : y ≤ ε₀)
    (heven : ∀ u : ℝ, |u| ≤ ε₀ → f (-u) = f u) :
    ∫ u in (0 : ℝ)..(-y), u * (1 + f u) = ∫ u in (0 : ℝ)..y, u * (1 + f u) := by
  have hsub := intervalIntegral.integral_comp_neg (fun u ↦ u * (1 + f u)) (a := 0) (b := y)
  simp only [neg_zero] at hsub
  rw [integral_symm (-y) 0, ← hsub, ← intervalIntegral.integral_neg]
  apply integral_congr
  intro u hu
  dsimp only
  rw [uIcc_of_le hy0] at hu
  have hu_ε : |u| ≤ ε₀ := by rw [abs_of_nonneg hu.1]; exact hu.2.trans hyε
  rw [heven u hu_ε]; ring

private lemma halfOscillationAmp_le_initial {f : ℝ → ℝ} {a x₀ α τ_h ε₀ : ℝ}
    (hf : HasSofteningRestoringForce f a) (hα0 : 0 ≤ α)
    (heven : ∀ u : ℝ, |u| ≤ ε₀ → f (-u) = f u)
    (hpos_f : ∀ u : ℝ, |u| ≤ ε₀ → 0 < 1 + f u)
    (hx₀_pos : 0 < x₀) (hx₀_ε₀ : |x₀| ≤ ε₀)
    (hτ_h_pos : 0 < τ_h) (hS_eq : halfOscillationTime f x₀ α = τ_h)
    (hx0 : pendulumX f x₀ α 0 = x₀) (hv0 : pendulumV f x₀ α 0 = 0)
    (hv_τh : pendulumV f x₀ α τ_h = 0)
    (hsol_xv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
      (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t)
    (hstab_xv : ∀ t ≥ 0, |pendulumX f x₀ α t| < ε₀ ∧ |pendulumV f x₀ α t| < ε₀) :
    halfOscillationAmp f x₀ α ≤ x₀ := by
  have hE_τh : pendulumEnergy f (pendulumX f x₀ α τ_h) (pendulumV f x₀ α τ_h) ≤
      pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) :=
    energy_le_initial_of_nonneg hf.1.continuous hα0 hsol_xv hτ_h_pos.le
  by_contra hgt
  push Not at hgt
  dsimp [halfOscillationAmp] at hgt
  rw [hS_eq] at hgt
  have hx_neg : pendulumX f x₀ α τ_h < -x₀ := by linarith
  have hx₀_le_ε₀ : x₀ ≤ ε₀ := (abs_of_pos hx₀_pos).symm ▸ hx₀_ε₀
  have hamp_le_ε₀ : -pendulumX f x₀ α τ_h ≤ ε₀ := by
    have := (abs_le.mp (hstab_xv τ_h hτ_h_pos.le).1.le).1; linarith
  have heven_int : ∫ u in (0 : ℝ)..(pendulumX f x₀ α τ_h), u * (1 + f u) =
      ∫ u in (0 : ℝ)..(-pendulumX f x₀ α τ_h), u * (1 + f u) := by
    have h1 := even_potential_integral_neg (by linarith : 0 ≤ -pendulumX f x₀ α τ_h)
      hamp_le_ε₀ heven
    simpa only [neg_neg] using h1
  have hcont_g : Continuous (fun u ↦ u * (1 + f u)) :=
    continuous_id.mul (continuous_const.add hf.1.continuous)
  have hsplit : ∫ u in (0 : ℝ)..(-pendulumX f x₀ α τ_h), u * (1 + f u) =
      (∫ u in (0 : ℝ)..x₀, u * (1 + f u)) +
        ∫ u in x₀..(-pendulumX f x₀ α τ_h), u * (1 + f u) :=
    (integral_add_adjacent_intervals (hcont_g.intervalIntegrable 0 x₀)
      (hcont_g.intervalIntegrable x₀ (-pendulumX f x₀ α τ_h))).symm
  have hpot_diff : 0 < ∫ u in x₀..(-pendulumX f x₀ α τ_h), u * (1 + f u) := by
    refine integral_pos (by linarith) hcont_g.continuousOn (fun u hu ↦ ?_)
      ⟨x₀, left_mem_Icc.mpr (by linarith), by have := hpos_f x₀ hx₀_ε₀; nlinarith⟩
    have hu_ε : |u| ≤ ε₀ := by
      rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.2]
    have := hpos_f u hu_ε
    nlinarith [hu.1]
  simp only [pendulumEnergy_def] at hE_τh
  rw [hx0, hv0, hv_τh, heven_int, hsplit] at hE_τh
  linarith

private lemma halfOscillationAmp_lt_of_pos_damping {f : ℝ → ℝ} {a x₀ α τ_h ε₀ : ℝ}
    (hf : HasSofteningRestoringForce f a) (hα_pos : 0 < α)
    (heven : ∀ u : ℝ, |u| ≤ ε₀ → f (-u) = f u)
    (hx₀_pos : 0 < x₀) (hx₀_ε₀ : |x₀| ≤ ε₀)
    (hτ_h_pos : 0 < τ_h) (hS_eq : halfOscillationTime f x₀ α = τ_h)
    (hamp_le : halfOscillationAmp f x₀ α ≤ x₀)
    (hx0 : pendulumX f x₀ α 0 = x₀) (hv0 : pendulumV f x₀ α 0 = 0)
    (hv_τh : pendulumV f x₀ α τ_h = 0)
    (hv_neg_on : ∀ t ∈ Ioo 0 τ_h, pendulumV f x₀ α t < 0)
    (hsol_xv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
      (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t) :
    halfOscillationAmp f x₀ α < x₀ := by
  by_contra hge
  have hamp_eq : halfOscillationAmp f x₀ α = x₀ := le_antisymm hamp_le (not_lt.mp hge)
  dsimp [halfOscillationAmp] at hamp_eq
  rw [hS_eq] at hamp_eq
  have hx_τh_eq : pendulumX f x₀ α τ_h = -x₀ := by linarith
  have hx₀_le_ε₀ : x₀ ≤ ε₀ := (abs_of_pos hx₀_pos).symm ▸ hx₀_ε₀
  have hE_eq : pendulumEnergy f (pendulumX f x₀ α τ_h) (pendulumV f x₀ α τ_h) =
      pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) := by
    simp only [pendulumEnergy_def]
    rw [hx0, hv0, hx_τh_eq, hv_τh, even_potential_integral_neg hx₀_pos.le hx₀_le_ε₀ heven]
  have hv_deriv : ∀ s ≥ 0, HasDerivAt (pendulumV f x₀ α)
      ((pendulumRHS f α (pendulumX f x₀ α s, pendulumV f x₀ α s)).2) s :=
    fun s hs ↦ (hsol_xv s hs).snd
  have hftc : ∫ s in (0 : ℝ)..τ_h, (-2 * α * (pendulumV f x₀ α s) ^ 2) =
      pendulumEnergy f (pendulumX f x₀ α τ_h) (pendulumV f x₀ α τ_h) -
        pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) := by
    refine integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ pendulumEnergy f (pendulumX f x₀ α s) (pendulumV f x₀ α s))
      (fun s hs ↦ ?_) ?_
    · rw [uIcc_of_le hτ_h_pos.le] at hs
      exact hasDerivAt_pendulumEnergy hf.1.continuous
        (hsol_xv s hs.1).fst (hv_deriv s hs.1)
    · have hv_cont : Continuous (fun s ↦ pendulumV f x₀ α (max 0 s)) := by
        have hcont0 : ContinuousOn (pendulumV f x₀ α) (Ici 0) :=
          fun s hs ↦ (hv_deriv s hs).continuousAt.continuousWithinAt
        exact hcont0.comp_continuous (continuous_const.max continuous_id) (fun _ ↦ le_max_left _ _)
      have hcongr :
          (fun s ↦ -2 * α * (pendulumV f x₀ α s) ^ 2) =ᶠ[ae (volume.restrict (uIoc 0 τ_h))]
          (fun s ↦ -2 * α * (pendulumV f x₀ α (max 0 s)) ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [uIoc_of_le hτ_h_pos.le] at hs
        rw [max_eq_right hs.1.le]
      exact (((continuous_const.mul (hv_cont.pow 2)).intervalIntegrable 0 τ_h)).congr_ae hcongr.symm
  have hv_sq_pos : 0 < ∫ s in (0 : ℝ)..τ_h, (pendulumV f x₀ α s) ^ 2 := by
    have hv_cont : ContinuousOn (fun s ↦ (pendulumV f x₀ α s) ^ 2) (Icc 0 τ_h) :=
      fun s hs ↦ ((hv_deriv s hs.1).pow 2).continuousAt.continuousWithinAt
    refine integral_pos hτ_h_pos hv_cont (fun s _ ↦ sq_nonneg _)
      ⟨τ_h / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact sq_pos_of_neg (hv_neg_on (τ_h / 2) ⟨by linarith, by linarith⟩)
  have hint_eq : ∫ s in (0 : ℝ)..τ_h, (-2 * α * (pendulumV f x₀ α s) ^ 2) =
      (-2 * α) * ∫ s in (0 : ℝ)..τ_h, (pendulumV f x₀ α s) ^ 2 :=
    intervalIntegral.integral_const_mul (-2 * α) _
  nlinarith

/-- Existence and uniqueness of `halfOscillationTime` for `0 ≤ α < 1` and small `x₀ > 0`,
together with monotonicity of the reduced amplitude `0 < x̂₀ ≤ x₀` (`x̂₀ < x₀` for `α > 0`). -/
theorem exists_unique_halfOscillationTime {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      IsHalfOscillationTime f x₀ α (halfOscillationTime f x₀ α) ∧
      halfOscillationTime f x₀ α ≤ 2 * Real.pi / (1 - α) ∧
      pendulumX f x₀ α (halfOscillationTime f x₀ α) < 0 ∧
      0 < halfOscillationAmp f x₀ α ∧
      halfOscillationAmp f x₀ α ≤ x₀ ∧
      (0 < α → halfOscillationAmp f x₀ α < x₀) ∧
      ∀ τ_h : ℝ, IsHalfOscillationTime f x₀ α τ_h → τ_h = halfOscillationTime f x₀ α := by
  obtain ⟨ε₀, hε₀, C, hC, hε₀_le1, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ₀, hδ₀, hδ₀_le, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_pol, hδ_pol, hpol⟩ := exists_lifted_polar_angle hf
  have ha : 0 < a := hf.a_pos
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let δ : ℝ := min (min δ₀ δ_pol) (Real.sqrt ((1 - α) / (6 * (a + C + 1))))
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ_pol) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  have hx₀_δ₀ : |x₀| ≤ δ₀ := by
    rw [abs_of_pos hx₀_pos]; exact hx₀_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx₀_ε₀ : |x₀| ≤ ε₀ := hx₀_δ₀.trans hδ₀_le
  have hx₀_pol : x₀ ≤ δ_pol := hx₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx₀_sq : x₀ ^ 2 ≤ (1 - α) / (6 * (a + C + 1)) := by
    have h1 : x₀ ≤ Real.sqrt ((1 - α) / (6 * (a + C + 1))) := hx₀_le.trans (min_le_right _ _)
    calc x₀ ^ 2 ≤ (Real.sqrt ((1 - α) / (6 * (a + C + 1)))) ^ 2 := by gcongr
      _ = (1 - α) / (6 * (a + C + 1)) := Real.sq_sqrt (by positivity)
  let T : ℝ := 2 * Real.pi / (1 - α)
  have hT : 0 ≤ T := by positivity
  obtain ⟨r, θ, hr0, hθ0, hrt⟩ := hpol x₀ hx₀_pos hx₀_pol α hα0 hα1 T hT
  obtain ⟨hx0, hv0, hsol_xv, hstab_xv⟩ := hstab x₀ hx₀_δ₀ α hα0
  have hf_bound : ∀ t ≥ 0, |f (pendulumX f x₀ α t)| ≤ (1 - α) / 2 := by
    intro t ht
    have hE_le : pendulumEnergy f (pendulumX f x₀ α t) (pendulumV f x₀ α t) ≤
        3 * x₀ ^ 2 / 4 := by
      have h0 : pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) ≤ 3 * x₀ ^ 2 / 4 := by
        have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
          (fun z hz ↦ (hloc z hz).2.1) hx₀_ε₀).2
        simp only [pendulumEnergy_def]; rw [hx0, hv0]; linarith
      exact (energy_le_initial_of_nonneg hf.1.continuous hα0 hsol_xv ht).trans h0
    have hpot_t := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun z hz ↦ (hloc z hz).2.1) (hstab_xv t ht).1.le).1
    simp only [pendulumEnergy_def] at hE_le
    have hv_nn : 0 ≤ (pendulumV f x₀ α t) ^ 2 / 2 := by positivity
    have hx_sq : (pendulumX f x₀ α t) ^ 2 ≤ 3 * x₀ ^ 2 := by linarith
    have hx_abs1 : |pendulumX f x₀ α t| ≤ 1 :=
      (hstab_xv t ht).1.le.trans hε₀_le1
    have hrem := (hloc (pendulumX f x₀ α t) (hstab_xv t ht).1.le).2.2.2
    have habs_x : |pendulumX f x₀ α t| ^ 4 ≤ (pendulumX f x₀ α t) ^ 2 := by
      have h_nn : 0 ≤ |pendulumX f x₀ α t| := abs_nonneg _
      have hsq : |pendulumX f x₀ α t| ^ 2 ≤ 1 := by nlinarith
      have h4 : |pendulumX f x₀ α t| ^ 4 = (|pendulumX f x₀ α t| ^ 2) ^ 2 := by ring
      rw [h4, sq_abs] at *
      nlinarith [sq_nonneg (pendulumX f x₀ α t)]
    have htri : |f (pendulumX f x₀ α t)| ≤
        (a + C) * (pendulumX f x₀ α t) ^ 2 := by
      have h_eq : f (pendulumX f x₀ α t) =
          (f (pendulumX f x₀ α t) + a * (pendulumX f x₀ α t) ^ 2) -
            a * (pendulumX f x₀ α t) ^ 2 := by ring
      calc |f (pendulumX f x₀ α t)|
        _ = |(f (pendulumX f x₀ α t) + a * (pendulumX f x₀ α t) ^ 2) -
              a * (pendulumX f x₀ α t) ^ 2| := by rw [← h_eq]
        _ ≤ |f (pendulumX f x₀ α t) + a * (pendulumX f x₀ α t) ^ 2| +
              |a * (pendulumX f x₀ α t) ^ 2| := abs_sub _ _
        _ ≤ C * |pendulumX f x₀ α t| ^ 4 + a * (pendulumX f x₀ α t) ^ 2 := by
            rw [abs_of_nonneg (by positivity : 0 ≤ a * (pendulumX f x₀ α t) ^ 2)]
            linarith
        _ ≤ C * (pendulumX f x₀ α t) ^ 2 + a * (pendulumX f x₀ α t) ^ 2 := by
            gcongr
        _ = (a + C) * (pendulumX f x₀ α t) ^ 2 := by ring
    have haC_nn : 0 ≤ a + C := by positivity
    have hprod : (a + C) * (3 * x₀ ^ 2) ≤ (1 - α) / 2 := by
      have h2 : x₀ ^ 2 * (6 * (a + C + 1)) ≤ 1 - α := (le_div_iff₀ (by positivity)).mp hx₀_sq
      nlinarith [sq_nonneg x₀]
    calc |f (pendulumX f x₀ α t)|
      _ ≤ (a + C) * (pendulumX f x₀ α t) ^ 2 := htri
      _ ≤ (a + C) * (3 * x₀ ^ 2) := by gcongr
      _ ≤ (1 - α) / 2 := hprod
  have hθ_rate_lo : ∀ t ∈ Icc 0 T, (1 - α) / 2 ≤ polarThetaRHS f α (θ t) (pendulumX f x₀ α t) := by
    intro t ht
    dsimp [polarThetaRHS]
    have hsin2 : -1 ≤ Real.sin (2 * θ t) := Real.neg_one_le_sin _
    have hsin_sq_le : Real.sin (θ t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hf_lo : -((1 - α) / 2) ≤ f (pendulumX f x₀ α t) := (abs_le.mp (hf_bound t ht.1)).1
    have hterm : -((1 - α) / 2) ≤ Real.sin (θ t) ^ 2 * f (pendulumX f x₀ α t) := by
      nlinarith [sq_nonneg (Real.sin (θ t))]
    nlinarith
  have hθ_strictMono : StrictMonoOn θ (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T)
      (fun t ht ↦ (hrt t ht).2.2.2.continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    rw [(hrt t htT).2.2.2.deriv]
    linarith [hθ_rate_lo t htT]
  have hθ_T : 3 * Real.pi / 2 ≤ θ T := by
    have hdiff_mono : MonotoneOn (θ - fun s ↦ ((1 - α) / 2) * s) (Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun t ht ↦ ((hrt t ht).2.2.2.continuousAt.sub
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact ((hrt t ⟨ht.1.le, ht.2.le⟩).2.2.2.sub
            ((hasDerivAt_id t).const_mul ((1 - α) / 2))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      rw [interior_Icc] at ht
      have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
      have hd : HasDerivAt (θ - fun s ↦ ((1 - α) / 2) * s)
          (polarThetaRHS f α (θ t) (pendulumX f x₀ α t) - ((1 - α) / 2) * 1) t :=
        (hrt t htT).2.2.2.sub ((hasDerivAt_id t).const_mul ((1 - α) / 2))
      rw [hd.deriv]
      linarith [hθ_rate_lo t htT]
    have h0T := hdiff_mono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    change θ 0 - ((1 - α) / 2) * 0 ≤ θ T - ((1 - α) / 2) * T at h0T
    rw [hθ0] at h0T
    have hmul : ((1 - α) / 2) * T = Real.pi := by
      dsimp [T]; field_simp [h1α.ne']
    linarith
  have hmem_target : 3 * Real.pi / 2 ∈ Icc (θ 0) (θ T) := ⟨by linarith [Real.pi_pos], hθ_T⟩
  obtain ⟨τ_h, hτ_h_mem, hθ_τh⟩ := intermediate_value_Icc hT
    (fun t ht ↦ (hrt t ht).2.2.2.continuousAt.continuousWithinAt) hmem_target
  have hτ_h_pos : 0 < τ_h := by
    by_contra hle
    have h0 : τ_h = 0 := le_antisymm (not_lt.mp hle) hτ_h_mem.1
    rw [h0, hθ0] at hθ_τh
    linarith [Real.pi_pos]
  have hv_neg_on : ∀ t ∈ Ioo 0 τ_h, pendulumV f x₀ α t < 0 := by
    intro t ht
    have htT : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le.trans hτ_h_mem.2⟩
    have hθ_lo : Real.pi / 2 < θ t := by
      rw [← hθ0]; exact hθ_strictMono ⟨le_rfl, hT⟩ htT ht.1
    have hθ_hi : θ t < 3 * Real.pi / 2 := by
      rw [← hθ_τh]; exact hθ_strictMono htT hτ_h_mem ht.2
    have hcos_neg : Real.cos (θ t) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hθ_lo (by linarith)
    rw [(hrt t htT).2.2.1]
    exact mul_neg_of_pos_of_neg (hrt t htT).1 hcos_neg
  have hv_τh : pendulumV f x₀ α τ_h = 0 := by
    rw [(hrt τ_h hτ_h_mem).2.2.1, hθ_τh]
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
  have hx_τh : pendulumX f x₀ α τ_h < 0 := by
    rw [(hrt τ_h hτ_h_mem).2.1, hθ_τh]
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    linarith [(hrt τ_h hτ_h_mem).1]
  have hS_eq : halfOscillationTime f x₀ α = τ_h := by
    dsimp [halfOscillationTime]
    refine le_antisymm (csInf_le ⟨0, fun s hs ↦ hs.1.le⟩ ⟨hτ_h_pos, hv_τh⟩) ?_
    refine le_csInf ⟨τ_h, hτ_h_pos, hv_τh⟩ fun s hs ↦ ?_
    by_contra hlt
    push Not at hlt
    linarith [hv_neg_on s ⟨hs.1, hlt⟩, hs.2]
  have his : IsHalfOscillationTime f x₀ α (halfOscillationTime f x₀ α) := by
    rw [hS_eq]; exact ⟨hτ_h_pos, hv_τh, hv_neg_on⟩
  have huniq : ∀ τ' : ℝ, IsHalfOscillationTime f x₀ α τ' → τ' = halfOscillationTime f x₀ α := by
    intro τ' hτ'
    rw [hS_eq]
    rcases lt_trichotomy τ' τ_h with hlt | rfl | hgt
    · linarith [hv_neg_on τ' ⟨hτ'.1, hlt⟩, hτ'.2.1]
    · rfl
    · linarith [hτ'.2.2 τ_h ⟨hτ_h_pos, hgt⟩, hv_τh]
  have hamp_pos : 0 < halfOscillationAmp f x₀ α := by
    dsimp [halfOscillationAmp]; rw [hS_eq]; linarith
  have hamp_le : halfOscillationAmp f x₀ α ≤ x₀ :=
    halfOscillationAmp_le_initial hf hα0
      (fun u hu ↦ (hloc u hu).1) (fun u hu ↦ (hloc u hu).2.2.1)
      hx₀_pos hx₀_ε₀ hτ_h_pos hS_eq hx0 hv0 hv_τh hsol_xv hstab_xv
  refine ⟨his, by rw [hS_eq]; exact hτ_h_mem.2, by rw [hS_eq]; exact hx_τh, hamp_pos, hamp_le,
    fun hα_pos ↦ halfOscillationAmp_lt_of_pos_damping hf hα_pos (fun u hu ↦ (hloc u hu).1)
      hx₀_pos hx₀_ε₀ hτ_h_pos hS_eq hamp_le hx0 hv0 hv_τh hv_neg_on hsol_xv,
    huniq⟩

/-- Shift-and-reflection symmetry after a half-oscillation (`main.tex` line 330): when `v(τ_h) = 0`
and `x̂₀ = -x(τ_h, x₀, α)`, the shifted trajectory `(x(τ_h + s, x₀, α), v(τ_h + s, x₀, α))` equals
`(-x(s, x̂₀, α), -v(s, x̂₀, α))` for all `s ≥ 0`. -/
theorem pendulum_shift_after_zero_vel {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ α : ℝ, 0 ≤ α → ∀ τ_h : ℝ, 0 ≤ τ_h →
      pendulumV f x₀ α τ_h = 0 →
      |-pendulumX f x₀ α τ_h| ≤ δ →
      ∀ s ≥ 0,
        pendulumX f x₀ α (τ_h + s) = -pendulumX f (-pendulumX f x₀ α τ_h) α s ∧
        pendulumV f x₀ α (τ_h + s) = -pendulumV f (-pendulumX f x₀ α τ_h) α s := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_neg, hδ_neg, hneg⟩ := pendulum_neg_initial hf
  let δ : ℝ := min δ_stab δ_neg
  refine ⟨δ, lt_min hδ_stab hδ_neg, fun x₀ hx₀ α hα0 τ_h hτ_h hv_zero hamp_le s hs ↦ ?_⟩
  have hx₀_stab : |x₀| ≤ δ_stab := hx₀.trans (min_le_left _ _)
  have hx_amp_stab : |pendulumX f x₀ α τ_h| ≤ δ_stab := by
    rw [← abs_neg]; exact hamp_le.trans (min_le_left _ _)
  have hx_amp_neg : |pendulumX f x₀ α τ_h| ≤ δ_neg := by
    rw [← abs_neg]; exact hamp_le.trans (min_le_right _ _)
  obtain ⟨_, _, hsol_1, hbound_1⟩ := hstab x₀ hx₀_stab α hα0
  obtain ⟨hx0_2, hv0_2, hsol_2, hbound_2⟩ := hstab (pendulumX f x₀ α τ_h) hx_amp_stab α hα0
  have hshift_sol : IsPendulumPhaseSolOn f α (Icc 0 s)
      (fun u ↦ pendulumX f x₀ α (τ_h + u)) (fun u ↦ pendulumV f x₀ α (τ_h + u)) := by
    intro u hu
    have hx_d0 : HasDerivAt (pendulumX f x₀ α)
        (pendulumRHS f α (pendulumX f x₀ α (τ_h + u), pendulumV f x₀ α (τ_h + u))).1 (τ_h + u) :=
      (hsol_1 (τ_h + u) (by linarith [hu.1])).fst
    have hv_d0 : HasDerivAt (pendulumV f x₀ α)
        (pendulumRHS f α (pendulumX f x₀ α (τ_h + u), pendulumV f x₀ α (τ_h + u))).2 (τ_h + u) :=
      (hsol_1 (τ_h + u) (by linarith [hu.1])).snd
    have hx_d : HasDerivAt (fun r ↦ pendulumX f x₀ α (τ_h + r))
        (pendulumRHS f α (pendulumX f x₀ α (τ_h + u), pendulumV f x₀ α (τ_h + u))).1 u :=
      hx_d0.comp_const_add τ_h u
    have hv_d : HasDerivAt (fun r ↦ pendulumV f x₀ α (τ_h + r))
        (pendulumRHS f α (pendulumX f x₀ α (τ_h + u), pendulumV f x₀ α (τ_h + u))).2 u :=
      hv_d0.comp_const_add τ_h u
    exact (hx_d.prodMk hv_d).hasDerivWithinAt
  have hstart_sol : IsPendulumPhaseSolOn f α (Icc 0 s)
      (pendulumX f (pendulumX f x₀ α τ_h) α) (pendulumV f (pendulumX f x₀ α τ_h) α) :=
    fun u hu ↦ (hsol_2 u hu.1).hasDerivWithinAt
  have heq := pendulum_sol_unique_on_Icc hf.1 hε₀ hshift_sol hstart_sol
    (fun u hu ↦ (hbound_1 (τ_h + u) (by linarith [hu.1])).1.le)
    (fun u hu ↦ (hbound_2 u hu.1).1.le)
    (by simp [hx0_2, hv0_2, hv_zero])
  have hp := heq ⟨hs, le_rfl⟩
  have hn := hneg (pendulumX f x₀ α τ_h) hx_amp_neg α hα0 s hs
  exact ⟨(congrArg Prod.fst hp).trans (by linarith [hn.1]),
    (congrArg Prod.snd hp).trans (by linarith [hn.2])⟩

/-- Under a half-oscillation hypothesis on both `x₀` and `x̂₀ = -x(τ̂(x₀, α), x₀, α)`, the
shifted trajectory characterization implies that the dynamic next local maximum time
`oscillationTime f x₀ α = sInf {t | τ̂(x₀, α) < t ∧ v(t, x₀, α) = 0}` equals
`τ̂(x₀, α) + τ̂(x̂₀, α)`, satisfies `IsOscillationTime`, and has negative acceleration `v'(τ) < 0`
so `x(·, x₀, α)` attains a strict local maximum at `τ`. -/
theorem oscillationTime_eq_add_of_half_oscillation {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ α : ℝ, 0 < x₀ → x₀ ≤ δ → 0 ≤ α →
      IsHalfOscillationTime f x₀ α (halfOscillationTime f x₀ α) →
      0 < halfOscillationAmp f x₀ α →
      halfOscillationAmp f x₀ α ≤ x₀ →
      IsHalfOscillationTime f (halfOscillationAmp f x₀ α) α
        (halfOscillationTime f (halfOscillationAmp f x₀ α) α) →
      pendulumX f (halfOscillationAmp f x₀ α) α
        (halfOscillationTime f (halfOscillationAmp f x₀ α) α) < 0 →
      oscillationTime f x₀ α =
        halfOscillationTime f x₀ α + halfOscillationTime f (halfOscillationAmp f x₀ α) α ∧
      IsOscillationTime f x₀ α (oscillationTime f x₀ α) ∧
      HasDerivAt (pendulumV f x₀ α)
        (-pendulumX f x₀ α (oscillationTime f x₀ α) *
          (1 + f (pendulumX f x₀ α (oscillationTime f x₀ α))))
        (oscillationTime f x₀ α) ∧
      -pendulumX f x₀ α (oscillationTime f x₀ α) *
        (1 + f (pendulumX f x₀ α (oscillationTime f x₀ α))) < 0 ∧
      (∀ τ' : ℝ, IsOscillationTime f x₀ α τ' → τ' = oscillationTime f x₀ α) := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_shift, hδ_shift, hshift⟩ := pendulum_shift_after_zero_vel hf
  let δ : ℝ := min δ_stab δ_shift
  refine ⟨δ, lt_min hδ_stab hδ_shift,
    fun x₀ α hx₀_pos hx₀_le hα0 his₁ hamp_pos hamp_le his₂ hx₂_neg ↦ ?_⟩
  have hx₀_stab : |x₀| ≤ δ_stab := by
    rw [abs_of_pos hx₀_pos]; exact hx₀_le.trans (min_le_left _ _)
  have hx₀_shift : |x₀| ≤ δ_shift := by
    rw [abs_of_pos hx₀_pos]; exact hx₀_le.trans (min_le_right _ _)
  have hamp_shift : |-pendulumX f x₀ α (halfOscillationTime f x₀ α)| ≤ δ_shift := by
    change |halfOscillationAmp f x₀ α| ≤ δ_shift
    rw [abs_of_pos hamp_pos]; exact hamp_le.trans (hx₀_le.trans (min_le_right _ _))
  set τ₁ := halfOscillationTime f x₀ α
  set xh := halfOscillationAmp f x₀ α
  set τ₂ := halfOscillationTime f xh α
  have hsh := hshift x₀ hx₀_shift α hα0 τ₁ his₁.1.le his₁.2.1 hamp_shift
  have hxh_eq : -pendulumX f x₀ α τ₁ = xh := rfl
  simp only [hxh_eq] at hsh
  have hv_pos_on : ∀ t ∈ Ioo τ₁ (τ₁ + τ₂), 0 < pendulumV f x₀ α t := by
    intro t ht
    have hs : t - τ₁ ∈ Ioo 0 τ₂ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hteq : τ₁ + (t - τ₁) = t := by ring
    have hv_eq := (hsh (t - τ₁) hs.1.le).2
    rw [hteq] at hv_eq
    have hv_neg := his₂.2.2 (t - τ₁) hs
    linarith
  have hv_sum : pendulumV f x₀ α (τ₁ + τ₂) = 0 := by
    rw [(hsh τ₂ his₂.1.le).2, his₂.2.1, neg_zero]
  have hx_sum : 0 < pendulumX f x₀ α (τ₁ + τ₂) := by
    rw [(hsh τ₂ his₂.1.le).1]; linarith
  have hτ_eq : oscillationTime f x₀ α = τ₁ + τ₂ := by
    dsimp [oscillationTime]
    refine le_antisymm (csInf_le ⟨τ₁, fun _ hs ↦ hs.1.le⟩ ⟨by linarith [his₂.1], hv_sum⟩) ?_
    refine le_csInf ⟨τ₁ + τ₂, by linarith [his₂.1], hv_sum⟩ fun s hs ↦ ?_
    by_contra hlt; push Not at hlt
    linarith [hv_pos_on s ⟨hs.1, hlt⟩, hs.2]
  have his_full : IsOscillationTime f x₀ α (τ₁ + τ₂) :=
    ⟨by linarith [his₂.1], hv_sum, hv_pos_on, hx_sum⟩
  obtain ⟨_, _, hsol_1, hbound_1⟩ := hstab x₀ hx₀_stab α hα0
  have hdv_sum : HasDerivAt (pendulumV f x₀ α)
      (-pendulumX f x₀ α (τ₁ + τ₂) * (1 + f (pendulumX f x₀ α (τ₁ + τ₂)))) (τ₁ + τ₂) := by
    have hd : HasDerivAt (pendulumV f x₀ α)
        (pendulumRHS f α (pendulumX f x₀ α (τ₁ + τ₂), pendulumV f x₀ α (τ₁ + τ₂))).2 (τ₁ + τ₂) :=
      (hsol_1 (τ₁ + τ₂) (by linarith [his₁.1, his₂.1])).snd
    exact hd.congr_deriv (by rw [pendulumRHS_def, hv_sum]; ring)
  have hddx_neg : -pendulumX f x₀ α (τ₁ + τ₂) *
      (1 + f (pendulumX f x₀ α (τ₁ + τ₂))) < 0 := by
    have hf1 := (hloc _ (hbound_1 (τ₁ + τ₂) (by linarith [his₁.1, his₂.1])).1.le).2.2.1
    nlinarith
  refine ⟨hτ_eq, by rwa [hτ_eq], by rwa [hτ_eq], by rwa [hτ_eq], fun τ' hτ' ↦ ?_⟩
  rw [hτ_eq]
  rcases lt_trichotomy τ' (τ₁ + τ₂) with hlt | rfl | hgt
  · linarith [hv_pos_on τ' ⟨hτ'.1, hlt⟩, hτ'.2.1]
  · rfl
  · linarith [hτ'.2.2.1 (τ₁ + τ₂) ⟨by linarith [his₂.1], hgt⟩, hv_sum]

/-- Dynamical characterization of `oscillationTime` (`main.tex` lines 59, 153, 330): for fixed
`0 ≤ α < 1` and small `0 < x₀ ≤ δ`, `oscillationTime f x₀ α` is the unique next local maximum time
after `0` (with `v > 0` on `(τ̂, τ)`, `v(τ) = 0`, `x(τ) > 0`, `v'(τ) < 0`), and equals
`halfOscillationTime f x₀ α + halfOscillationTime f (halfOscillationAmp f x₀ α) α`. -/
theorem oscillationTime_eq_add_halfOscillationTime {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      oscillationTime f x₀ α =
        halfOscillationTime f x₀ α + halfOscillationTime f (halfOscillationAmp f x₀ α) α ∧
      IsOscillationTime f x₀ α (oscillationTime f x₀ α) ∧
      (∀ τ' : ℝ, IsOscillationTime f x₀ α τ' → τ' = oscillationTime f x₀ α) := by
  obtain ⟨δ₁, hδ₁, hhalf⟩ := exists_unique_halfOscillationTime hf hα0 hα1
  obtain ⟨δ₂, hδ₂, hdyn⟩ := oscillationTime_eq_add_of_half_oscillation hf
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  obtain ⟨his₁, _, _, hamp_pos, hamp_le, _, _⟩ :=
    hhalf x₀ hx₀_pos (hx₀_le.trans (min_le_left _ _))
  obtain ⟨his₂, _, hx₂_neg, _, _, _, _⟩ :=
    hhalf (halfOscillationAmp f x₀ α) hamp_pos (hamp_le.trans (hx₀_le.trans (min_le_left _ _)))
  obtain ⟨hτ_eq, his_full, _, _, huniq⟩ :=
    hdyn x₀ α hx₀_pos (hx₀_le.trans (min_le_right _ _)) hα0 his₁ hamp_pos hamp_le his₂ hx₂_neg
  exact ⟨hτ_eq, his_full, huniq⟩

/-- In the conservative case `α = 0`, the half-oscillation amplitude equals `x₀` and the full
oscillation time is twice the half-oscillation time: `τ(x₀, 0) = 2 * τ̂(x₀, 0)` (`main.tex`
line 153 & line 330). -/
theorem oscillationTime_conservative_eq {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      halfOscillationAmp f x₀ 0 = x₀ ∧
      oscillationTime f x₀ 0 = 2 * halfOscillationTime f x₀ 0 := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ₀, hδ₀, hδ₀_le, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ₁, hδ₁, hhalf⟩ := exists_unique_halfOscillationTime hf le_rfl zero_lt_one
  obtain ⟨δ₂, hδ₂, hosc_dyn⟩ := oscillationTime_eq_add_halfOscillationTime hf le_rfl zero_lt_one
  let δ : ℝ := min (min δ₀ δ₁) δ₂
  have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) hδ₂
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  have hx₀_δ₀ : |x₀| ≤ δ₀ := by
    rw [abs_of_pos hx₀_pos]; exact hx₀_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx₀_ε₀ : |x₀| ≤ ε₀ := hx₀_δ₀.trans hδ₀_le
  have hx₀_le_ε₀ : x₀ ≤ ε₀ := (abs_of_pos hx₀_pos).symm ▸ hx₀_ε₀
  obtain ⟨his, _, _, _, hamp_le, _, _⟩ :=
    hhalf x₀ hx₀_pos (hx₀_le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hx0, hv0, hsol, _⟩ := hstab x₀ hx₀_δ₀ 0 le_rfl
  set τ_h := halfOscillationTime f x₀ 0
  have hE_eq := energy_eq_initial_of_nonneg hf.1.continuous hsol his.1.le
  have hamp_eq : halfOscillationAmp f x₀ 0 = x₀ := by
    by_contra hne
    have hlt : halfOscillationAmp f x₀ 0 < x₀ := lt_of_le_of_ne hamp_le hne
    dsimp [halfOscillationAmp] at hlt
    have heven_int : ∫ u in (0 : ℝ)..(pendulumX f x₀ 0 τ_h), u * (1 + f u) =
        ∫ u in (0 : ℝ)..(-pendulumX f x₀ 0 τ_h), u * (1 + f u) := by
      simpa only [neg_neg] using even_potential_integral_neg
        (by linarith : 0 ≤ -pendulumX f x₀ 0 τ_h) (hamp_le.trans hx₀_le_ε₀)
        (fun u hu ↦ (hloc u hu).1)
    have hcont_g : Continuous (fun u ↦ u * (1 + f u)) :=
      continuous_id.mul (continuous_const.add hf.1.continuous)
    have hsplit : ∫ u in (0 : ℝ)..x₀, u * (1 + f u) =
        (∫ u in (0 : ℝ)..(-pendulumX f x₀ 0 τ_h), u * (1 + f u)) +
          ∫ u in (-pendulumX f x₀ 0 τ_h)..x₀, u * (1 + f u) :=
      (integral_add_adjacent_intervals (hcont_g.intervalIntegrable 0 (-pendulumX f x₀ 0 τ_h))
        (hcont_g.intervalIntegrable (-pendulumX f x₀ 0 τ_h) x₀)).symm
    have hpos_tail : 0 < ∫ u in (-pendulumX f x₀ 0 τ_h)..x₀, u * (1 + f u) := by
      refine integral_pos hlt hcont_g.continuousOn (fun u hu ↦ ?_)
        ⟨x₀, right_mem_Icc.mpr hlt.le, by have := (hloc x₀ hx₀_ε₀).2.2.1; nlinarith⟩
      have hu_ε : |u| ≤ ε₀ := by rw [abs_of_pos (by linarith [hu.1])]; exact hu.2.trans hx₀_le_ε₀
      have := (hloc u hu_ε).2.2.1; nlinarith [hu.1]
    simp only [pendulumEnergy_def] at hE_eq
    rw [hx0, hv0, his.2.1, heven_int, hsplit] at hE_eq
    linarith
  have hsum := (hosc_dyn x₀ hx₀_pos (hx₀_le.trans (min_le_right _ _))).1
  refine ⟨hamp_eq, ?_⟩
  rw [hsum, hamp_eq]
  ring

end

end Papers.arxiv_2101_09400


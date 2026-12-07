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
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2101_09400.UniformOscillationBound

/-!
# Regularity and Conservative Amplitude Monotonicity of Oscillation Time

This module formalizes parameter regularity and conservative amplitude monotonicity for
Jaime Arango, *Oscillation time and damping coefficients in a nonlinear pendulum*
(`arXiv:2101.09400v2`):

* `pendulum_joint_lipschitz`: joint Gronwall Lipschitz dependence of `(pendulumX, pendulumV)` on
  initial amplitude `x₀` and damping `α`.
* `continuousOn_halfOscillationTime`, `continuousOn_halfOscillationAmp`,
  `continuousOn_oscillationTime`: joint continuity of `τ̂(x₀, α)`, `x̂₀(x₀, α)`, and
  `τ(x₀, α)` on `(0, δ] × [0, 1)`.
* `hasDerivWithinAt_halfOscillationTime_zero`: implicit-function right-hand derivative
  `∂_α τ̂(x₀, 0) = V(τ̂(x₀, 0), x₀, 0) / (x(τ̂(x₀, 0), x₀, 0) * (1 + f(x(τ̂(x₀, 0), x₀, 0)))) < 0`.
* `halfOscillationTime_conservative_strictMono`: strict monotonicity of conservative half-period
  `x₀ ↦ τ̂(x₀, 0)` on `(0, δ]`.
-/

namespace Papers.arxiv_2101_09400

@[expose] public section

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology NNReal

/-! ### 1. Joint Lipschitz Continuity in Initial Amplitude and Damping -/

/-- Joint Gronwall Lipschitz dependence of `(pendulumX f y β s, pendulumV f y β s)` on `(y, β)`
for `|y| ≤ δ`, `0 ≤ β ≤ 1`, and `s ∈ [0, T]`. -/
theorem pendulum_joint_lipschitz {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ C_lip ≥ 0, ∀ y₀ y α₀ β : ℝ,
      0 ≤ α₀ → α₀ ≤ 1 → 0 ≤ β → β ≤ 1 →
      (pendulumX f y₀ α₀ 0 = y₀ ∧ pendulumV f y₀ α₀ 0 = 0 ∧
        (∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f y₀ α₀ s, pendulumV f y₀ α₀ s))
          (pendulumRHS f α₀ (pendulumX f y₀ α₀ t, pendulumV f y₀ α₀ t)) t) ∧
        (∀ t ≥ 0, |pendulumX f y₀ α₀ t| < ε₀ ∧ |pendulumV f y₀ α₀ t| < ε₀)) →
      (pendulumX f y β 0 = y ∧ pendulumV f y β 0 = 0 ∧
        (∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f y β s, pendulumV f y β s))
          (pendulumRHS f β (pendulumX f y β t, pendulumV f y β t)) t) ∧
        (∀ t ≥ 0, |pendulumX f y β t| < ε₀ ∧ |pendulumV f y β t| < ε₀)) →
      ∀ s ∈ Icc 0 T,
        |pendulumX f y β s - pendulumX f y₀ α₀ s| ≤ C_lip * (|y - y₀| + |β - α₀|) ∧
        |pendulumV f y β s - pendulumV f y₀ α₀ s| ≤ C_lip * (|y - y₀| + |β - α₀|) := by
  let g : ℝ → ℝ := fun u ↦ u * (1 + f u)
  have hg_smooth : ContDiff ℝ ⊤ g := contDiff_id.mul (contDiff_const.add hf.1)
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_abs.comp (hg_smooth.continuous_deriv le_top)).continuousOn
  let L_g : ℝ := max M_g 0
  have hL_g_nn : 0 ≤ L_g := le_max_right _ _
  have h_g_lip : LipschitzOnWith ⟨L_g, hL_g_nn⟩ g (Icc (-ε₀) ε₀) := by
    refine (convex_Icc (-ε₀) ε₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ hg_diff.differentiableAt) (fun u hu ↦ ?_)
    have hb := hM_g u hu
    dsimp only [Function.comp_apply] at hb
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans (le_max_left _ _)
  let K : ℝ := 1 + 2 + L_g
  have hK_pos : 0 < K := by positivity
  let C_lip : ℝ := Real.exp (K * T) + 2 * ε₀ * (Real.exp (K * T) - 1) / K
  have hC_lip_nn : 0 ≤ C_lip := by
    have hexp : 1 ≤ Real.exp (K * T) := Real.one_le_exp (by positivity)
    positivity
  refine ⟨C_lip, hC_lip_nn,
    fun y₀ y α₀ β hα₀0 hα₀1 hβ0 hβ1 hstab₀ hstab₁ s hs ↦ ?_⟩
  obtain ⟨hx0_0, hv0_0, hsol_0, hbound_0⟩ := hstab₀
  obtain ⟨hx0_1, hv0_1, hsol_1, hbound_1⟩ := hstab₁
  let e : ℝ → ℝ × ℝ := fun u ↦
    (pendulumX f y β u - pendulumX f y₀ α₀ u, pendulumV f y β u - pendulumV f y₀ α₀ u)
  let e' : ℝ → ℝ × ℝ := fun u ↦
    ((e u).2, -2 * α₀ * (e u).2 - 2 * (β - α₀) * pendulumV f y β u -
      (g (pendulumX f y β u) - g (pendulumX f y₀ α₀ u)))
  have hsol_0' : ∀ u ≥ 0, HasDerivAt (fun τ ↦ (pendulumX f y₀ α₀ τ, pendulumV f y₀ α₀ τ))
      (pendulumV f y₀ α₀ u, -2 * α₀ * pendulumV f y₀ α₀ u -
        pendulumX f y₀ α₀ u * (1 + f (pendulumX f y₀ α₀ u))) u := hsol_0
  have hsol_1' : ∀ u ≥ 0, HasDerivAt (fun τ ↦ (pendulumX f y β τ, pendulumV f y β τ))
      (pendulumV f y β u, -2 * β * pendulumV f y β u -
        pendulumX f y β u * (1 + f (pendulumX f y β u))) u := hsol_1
  have hderiv_e : ∀ u ≥ 0, HasDerivAt e (e' u) u := by
    intro u hu0
    have h1x : HasDerivAt (pendulumX f y β) (pendulumV f y β u) u := (hsol_1' u hu0).fst
    have h0x : HasDerivAt (pendulumX f y₀ α₀) (pendulumV f y₀ α₀ u) u := (hsol_0' u hu0).fst
    have h1v : HasDerivAt (pendulumV f y β)
        (-2 * β * pendulumV f y β u - pendulumX f y β u * (1 + f (pendulumX f y β u))) u :=
      (hsol_1' u hu0).snd
    have h0v : HasDerivAt (pendulumV f y₀ α₀)
        (-2 * α₀ * pendulumV f y₀ α₀ u - pendulumX f y₀ α₀ u * (1 + f (pendulumX f y₀ α₀ u))) u :=
      (hsol_0' u hu0).snd
    have hd1 : HasDerivAt (fun τ ↦ pendulumX f y β τ - pendulumX f y₀ α₀ τ) ((e u).2) u :=
      (h1x.sub h0x).congr_deriv (by dsimp [e])
    have hd2 : HasDerivAt (fun τ ↦ pendulumV f y β τ - pendulumV f y₀ α₀ τ) (e' u).2 u :=
      (h1v.sub h0v).congr_deriv (by dsimp [e, e', g]; ring)
    exact hd1.prodMk hd2
  have he0 : ‖e 0‖ ≤ |y - y₀| + |β - α₀| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [e]; rw [hx0_1, hx0_0, hv0_1, hv0_0, sub_self, abs_zero]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
  have hgron : ∀ u ∈ Icc 0 T,
      ‖e u‖ ≤ gronwallBound (|y - y₀| + |β - α₀|) K (2 * ε₀ * |β - α₀|) (u - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f := e) (f' := e') (K := K)
      (ε := 2 * ε₀ * |β - α₀|) (a := 0) (b := T)
      (fun u hu ↦ (((hsol_1 u hu.1).sub (hsol_0 u hu.1)).continuousAt).continuousWithinAt)
      (fun u hu ↦ (hderiv_e u hu.1).hasDerivWithinAt) he0 (fun u hu ↦ ?_)
    dsimp [e']
    simp only [Prod.norm_def, Real.norm_eq_abs]
    have hx1_mem : pendulumX f y β u ∈ Icc (-ε₀) ε₀ := abs_le.mp (hbound_1 u hu.1).1.le
    have hx0_mem : pendulumX f y₀ α₀ u ∈ Icc (-ε₀) ε₀ := abs_le.mp (hbound_0 u hu.1).1.le
    have hglip : |g (pendulumX f y β u) - g (pendulumX f y₀ α₀ u)| ≤ L_g * |(e u).1| := by
      have h := h_g_lip.dist_le_mul (pendulumX f y β u) hx1_mem (pendulumX f y₀ α₀ u) hx0_mem
      rw [Real.dist_eq, Real.dist_eq] at h
      exact h
    have hv1_le : |pendulumV f y β u| ≤ ε₀ := (hbound_1 u hu.1).2.le
    have h1_le : |(e u).1| ≤ max |(e u).1| |(e u).2| := le_max_left _ _
    have h2_le : |(e u).2| ≤ max |(e u).1| |(e u).2| := le_max_right _ _
    have hmax_nn : 0 ≤ max |(e u).1| |(e u).2| := (abs_nonneg _).trans h1_le
    refine max_le ?_ ?_
    · dsimp [K]; nlinarith [abs_nonneg (β - α₀)]
    · have htri1 := abs_sub (-2 * α₀ * (e u).2 - 2 * (β - α₀) * pendulumV f y β u)
        (g (pendulumX f y β u) - g (pendulumX f y₀ α₀ u))
      have htri2 := abs_sub (-2 * α₀ * (e u).2) (2 * (β - α₀) * pendulumV f y β u)
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_nonneg hα₀0] at htri2
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
      have hv_term : 2 * |β - α₀| * |pendulumV f y β u| ≤ 2 * |β - α₀| * ε₀ :=
        mul_le_mul_of_nonneg_left hv1_le (by positivity)
      have ha_term : 2 * α₀ * |(e u).2| ≤ 2 * max |(e u).1| |(e u).2| := by
        calc 2 * α₀ * |(e u).2| ≤ 2 * 1 * max |(e u).1| |(e u).2| :=
              mul_le_mul (by linarith) h2_le (abs_nonneg _) (by positivity)
          _ = 2 * max |(e u).1| |(e u).2| := by ring
      have hg_term : L_g * |(e u).1| ≤ L_g * max |(e u).1| |(e u).2| :=
        mul_le_mul_of_nonneg_left h1_le hL_g_nn
      dsimp [K]
      linarith
  have hs_bound := hgron s hs
  dsimp [gronwallBound] at hs_bound
  split_ifs at hs_bound with hK0
  · exact absurd hK0 hK_pos.ne'
  · rw [sub_zero] at hs_bound
    have hexp_le : Real.exp (K * s) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hK_pos.le)
    have hdiff_le : Real.exp (K * s) - 1 ≤ Real.exp (K * T) - 1 := by linarith
    have hexp_T_nn : 0 ≤ Real.exp (K * T) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hterm1 : (|y - y₀| + |β - α₀|) * Real.exp (K * s) ≤
        (|y - y₀| + |β - α₀|) * Real.exp (K * T) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hterm2 : 2 * ε₀ * |β - α₀| / K * (Real.exp (K * s) - 1) ≤
        2 * ε₀ * (Real.exp (K * T) - 1) / K * (|y - y₀| + |β - α₀|) := by
      have h1 : 2 * ε₀ * |β - α₀| / K * (Real.exp (K * s) - 1) =
          (2 * ε₀ * (Real.exp (K * s) - 1) / K) * |β - α₀| := by ring
      rw [h1]
      exact mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le
        (by positivity)) hK_pos.le) (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
        (by positivity)
    have hnorm : ‖e s‖ ≤ C_lip * (|y - y₀| + |β - α₀|) := by
      dsimp [C_lip]; linarith
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm
    exact ⟨(le_max_left _ _).trans hnorm, (le_max_right _ _).trans hnorm⟩

/-! ### 2. Continuity of `halfOscillationTime`, `halfOscillationAmp`, and `oscillationTime` -/

/-- Joint continuity of `(x₀, α) ↦ halfOscillationTime f x₀ α` on `(0, δ] × [0, 1)`. -/
theorem continuousOn_halfOscillationTime {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ContinuousOn (fun p : ℝ × ℝ ↦ halfOscillationTime f p.1 p.2) (Ioc 0 δ ×ˢ Ico 0 1) := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, hδ_stab_le, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_unif, hδ_unif, hunif⟩ := exists_uniform_halfOscillationTime_and_lower_bound hf
  let g : ℝ → ℝ := fun u ↦ u * (1 + f u)
  have hg_smooth : ContDiff ℝ ⊤ g := contDiff_id.mul (contDiff_const.add hf.1)
  have hg_diff : Differentiable ℝ g := hg_smooth.differentiable (by simp)
  obtain ⟨M_g, hM_g⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_abs.comp (hg_smooth.continuous_deriv le_top)).continuousOn
  let L_g : ℝ := max M_g 0
  have hL_g_nn : 0 ≤ L_g := le_max_right _ _
  have h_g_lip : LipschitzOnWith ⟨L_g, hL_g_nn⟩ g (Icc (-ε₀) ε₀) := by
    refine (convex_Icc (-ε₀) ε₀).lipschitzOnWith_of_nnNorm_deriv_le
      (fun u _ ↦ hg_diff.differentiableAt) (fun u hu ↦ ?_)
    have hb := hM_g u hu
    dsimp only [Function.comp_apply] at hb
    rw [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans (le_max_left _ _)
  let δ : ℝ := min δ_stab δ_unif
  have hδ : 0 < δ := lt_min hδ_stab hδ_unif
  refine ⟨δ, hδ, fun p₀ hp₀ ↦ ?_⟩
  rcases p₀ with ⟨y₀, α₀⟩
  rcases hp₀ with ⟨⟨hy₀_pos, hy₀_le⟩, ⟨hα₀0, hα₀1⟩⟩
  have hy₀_unif : y₀ ≤ δ_unif := hy₀_le.trans (min_le_right _ _)
  have hy₀_stab : |y₀| ≤ δ_stab := by
    rw [abs_of_pos hy₀_pos]; exact hy₀_le.trans (min_le_left _ _)
  have hy₀_ε₀ : |y₀| ≤ ε₀ := hy₀_stab.trans hδ_stab_le
  obtain ⟨his₀, hx_τ₀_neg, _, _, _, _, _⟩ := hunif y₀ hy₀_pos hy₀_unif α₀ hα₀0 hα₀1
  obtain ⟨hx0_0, hv0_0, hsol_0, hbound_0⟩ := hstab y₀ hy₀_stab α₀ hα₀0
  have hsol_0v : ∀ s ≥ 0, HasDerivAt (pendulumV f y₀ α₀)
      (-2 * α₀ * pendulumV f y₀ α₀ s - g (pendulumX f y₀ α₀ s)) s :=
    fun s hs ↦ (hsol_0 s hs).snd
  set τ₀ := halfOscillationTime f y₀ α₀
  have hτ₀_pos : 0 < τ₀ := his₀.1
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  -- Near `t = τ₀`, `v'(τ₀, y₀, α₀) = -x(τ₀) * (1 + f(x(τ₀))) > 0`
  have hfx_τ₀_pos : 0 < 1 + f (pendulumX f y₀ α₀ τ₀) :=
    (hloc _ (hbound_0 τ₀ hτ₀_pos.le).1.le).2.2.1
  let m_end : ℝ := -pendulumX f y₀ α₀ τ₀ * (1 + f (pendulumX f y₀ α₀ τ₀))
  have hm_end : 0 < m_end := mul_pos (neg_pos.mpr hx_τ₀_neg) hfx_τ₀_pos
  have hdv_cont : Continuous (fun s ↦
      -2 * α₀ * pendulumV f y₀ α₀ (max 0 s) - g (pendulumX f y₀ α₀ (max 0 s))) := by
    have hsol_0x : ∀ s ≥ 0, HasDerivAt (pendulumX f y₀ α₀) (pendulumV f y₀ α₀ s) s :=
      fun s hs ↦ (hsol_0 s hs).fst
    have hcont_x : ContinuousOn (pendulumX f y₀ α₀) (Ici 0) :=
      fun s hs ↦ (hsol_0x s hs).continuousAt.continuousWithinAt
    have hcont_v : ContinuousOn (pendulumV f y₀ α₀) (Ici 0) :=
      fun s hs ↦ (hsol_0v s hs).continuousAt.continuousWithinAt
    have hproj : Continuous (fun s : ℝ ↦ max 0 s) := continuous_const.max continuous_id
    exact (continuous_const.mul (hcont_v.comp_continuous hproj (fun _ ↦ le_max_left _ _))).sub
      (hg_smooth.continuous.comp (hcont_x.comp_continuous hproj (fun _ ↦ le_max_left _ _)))
  have hdv_τ₀ : -2 * α₀ * pendulumV f y₀ α₀ (max 0 τ₀) - g (pendulumX f y₀ α₀ (max 0 τ₀)) =
      m_end := by
    rw [max_eq_right hτ₀_pos.le, his₀.2.1]; dsimp [m_end, g]; ring
  have hlim_dv := Metric.tendsto_nhds_nhds.mp (hdv_cont.tendsto τ₀) (m_end / 2) (half_pos hm_end)
  obtain ⟨η₁, hη₁, hdv_near⟩ := hlim_dv
  let η : ℝ := min (min (ε / 2) (τ₀ / 2)) (η₁ / 2)
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hε) (half_pos hτ₀_pos)) (half_pos hη₁)
  have hη_lt_τ₀2 : η ≤ τ₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_lt_η₁ : η < η₁ := (min_le_right _ _).trans_lt (half_lt_self hη₁)
  have hv_τ₀_plus : (m_end / 2) * η ≤ pendulumV f y₀ α₀ (τ₀ + η) := by
    have hmono : MonotoneOn (fun s ↦ pendulumV f y₀ α₀ s - (m_end / 2) * s)
        (Icc τ₀ (τ₀ + η)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc τ₀ (τ₀ + η))
        (fun s hs ↦ ((hsol_0v s (by linarith [hs.1])).continuousAt.sub
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hsol_0v s (by linarith [hs.1.le])).sub
            ((hasDerivAt_id s).const_mul (m_end / 2))).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hd : HasDerivAt (fun u ↦ pendulumV f y₀ α₀ u - (m_end / 2) * u)
          (-2 * α₀ * pendulumV f y₀ α₀ s - g (pendulumX f y₀ α₀ s) - (m_end / 2) * 1) s :=
        (hsol_0v s hs0).sub ((hasDerivAt_id s).const_mul (m_end / 2))
      rw [hd.deriv]
      have hdist : dist s τ₀ < η₁ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
      have hclose := hdv_near hdist
      rw [Real.dist_eq, max_eq_right hs0, hdv_τ₀] at hclose
      linarith [(abs_lt.mp hclose).1]
    have hstep := hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    dsimp only at hstep
    rw [his₀.2.1] at hstep
    linarith
  -- Near `t = 0`, `v'(s, y, β) ≤ -m₀ / 2 < 0` uniformly for `(y, β)` near `(y₀, α₀)`
  have hfy₀_pos : 0 < 1 + f y₀ := (hloc y₀ hy₀_ε₀).2.2.1
  let m₀ : ℝ := y₀ * (1 + f y₀)
  have hm₀ : 0 < m₀ := mul_pos hy₀_pos hfy₀_pos
  let η₂ : ℝ := min (τ₀ / 4) (m₀ / (4 * (8 * ε₀ + L_g * ε₀ + 1)))
  have hη₂_pos : 0 < η₂ := lt_min (by positivity) (by positivity)
  have hη₂_le_sub : η₂ ≤ τ₀ - η := by
    have : η₂ ≤ τ₀ / 4 := min_le_left _ _
    linarith
  -- Mid-interval `[η₂, τ₀ - η]` upper bound `-m_mid` for `v(s, y₀, α₀)`
  have hv_cont_mid : ContinuousOn (fun s ↦ -pendulumV f y₀ α₀ s) (Icc η₂ (τ₀ - η)) :=
    fun s hs ↦ (hsol_0v s (by linarith [hs.1])).neg.continuousAt.continuousWithinAt
  obtain ⟨s_mid, hs_mid_mem, hs_mid_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨η₂, left_mem_Icc.mpr hη₂_le_sub⟩ hv_cont_mid
  let m_mid : ℝ := -pendulumV f y₀ α₀ s_mid
  have hm_mid : 0 < m_mid := by
    dsimp [m_mid]
    have hs_oo : s_mid ∈ Ioo 0 τ₀ := ⟨by linarith [hs_mid_mem.1], by linarith [hs_mid_mem.2]⟩
    exact neg_pos.mpr (his₀.2.2 s_mid hs_oo)
  have hv_mid_le : ∀ s ∈ Icc η₂ (τ₀ - η), pendulumV f y₀ α₀ s ≤ -m_mid := by
    intro s hs
    have := hs_mid_min hs
    dsimp [m_mid] at *; linarith
  -- Joint Lipschitz bound on `[0, τ₀ + η + 1]`
  let T_max : ℝ := τ₀ + η + 1
  have hT_max : 0 ≤ T_max := by dsimp [T_max]; positivity
  obtain ⟨C_lip, hC_lip_nn, hlip⟩ := pendulum_joint_lipschitz hf hε₀ hT_max
  let r_ball : ℝ := min (m₀ / (4 * (L_g + 1)))
    (min (m_mid / (4 * (C_lip + 1))) ((m_end * η) / (8 * (C_lip + 1))))
  have hr_ball : 0 < r_ball :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨r_ball, hr_ball, fun p hp_mem hp_dist ↦ ?_⟩
  rcases p with ⟨y, β⟩
  rcases hp_mem with ⟨⟨hy_pos, hy_le⟩, ⟨hβ0, hβ1⟩⟩
  dsimp only at hβ0 hβ1
  have hy_unif : y ≤ δ_unif := hy_le.trans (min_le_right _ _)
  have hy_stab : |y| ≤ δ_stab := by
    rw [abs_of_pos hy_pos]; exact hy_le.trans (min_le_left _ _)
  have hy_ε₀ : |y| ≤ ε₀ := hy_stab.trans hδ_stab_le
  have hdist_y : |y - y₀| < r_ball :=
    lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hp_dist)
  have hdist_β : |β - α₀| < r_ball :=
    lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hp_dist)
  have hdist_sum : |y - y₀| + |β - α₀| < 2 * r_ball := by linarith
  obtain ⟨his_y, _, _, _, _, _, _⟩ := hunif y hy_pos hy_unif β hβ0 hβ1
  obtain ⟨hx0_y, hv0_y, hsol_y, hbound_y⟩ := hstab y hy_stab β hβ0
  have hsol_yx : ∀ u ≥ 0, HasDerivAt (pendulumX f y β) (pendulumV f y β u) u :=
    fun u hu ↦ (hsol_y u hu).fst
  have hsol_yv : ∀ u ≥ 0, HasDerivAt (pendulumV f y β)
      (-2 * β * pendulumV f y β u - g (pendulumX f y β u)) u :=
    fun u hu ↦ (hsol_y u hu).snd
  -- Step A: `v(s, y, β) < 0` on `(0, η₂]`
  have hv_neg_init : ∀ s ∈ Ioc 0 η₂, pendulumV f y β s < 0 := by
    intro s hs
    have hanti : StrictAntiOn (pendulumV f y β) (Icc 0 s) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 s)
        (fun u hu ↦ (hsol_yv u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ ?_)
      rw [interior_Icc] at hu
      have hu0 : 0 ≤ u := hu.1.le
      rw [(hsol_yv u hu0).deriv]
      -- Bound `|x(u, y, β) - y| ≤ ε₀ * u` and `|v(u, y, β)| ≤ 4 * ε₀ * u`
      have hxu_sub : |pendulumX f y β u - y| ≤ ε₀ * u := by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Icc 0 u) (f := pendulumX f y β) (f' := pendulumV f y β)
          (fun w hw ↦ (hsol_yx w hw.1).hasDerivWithinAt)
          (fun w hw ↦ by rw [Real.norm_eq_abs]; exact (hbound_y w hw.1).2.le)
          (convex_Icc 0 u) (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0)
        rw [hx0_y, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu0] at hmv
        exact hmv
      have hvu_sub : |pendulumV f y β u| ≤ 4 * ε₀ * u := by
        have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (s := Icc 0 u) (f := pendulumV f y β)
          (f' := fun w ↦ -2 * β * pendulumV f y β w - g (pendulumX f y β w))
          (C := 4 * ε₀)
          (fun w hw ↦ (hsol_yv w hw.1).hasDerivWithinAt)
          (fun w hw ↦ by
            rw [Real.norm_eq_abs]
            have h1 := (hbound_y w hw.1).1.le
            have h2 := (hbound_y w hw.1).2.le
            have h3 := (hloc (pendulumX f y β w) h1).2.1
            have htri := abs_sub (-2 * β * pendulumV f y β w) (g (pendulumX f y β w))
            rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg hβ0] at htri
            have hg_b : |g (pendulumX f y β w)| ≤ (3 / 2) * ε₀ := by
              dsimp [g]; rw [abs_mul]
              have h1f : |1 + f (pendulumX f y β w)| ≤ 3 / 2 := by
                have := abs_add_le (1 : ℝ) (f (pendulumX f y β w))
                rw [abs_one] at this; linarith
              calc |pendulumX f y β w| * |1 + f (pendulumX f y β w)|
                _ ≤ ε₀ * (3 / 2) := mul_le_mul h1 h1f (abs_nonneg _) hε₀.le
                _ = (3 / 2) * ε₀ := by ring
            have hv_b : 2 * β * |pendulumV f y β w| ≤ 2 * ε₀ := by
              calc 2 * β * |pendulumV f y β w| ≤ 2 * 1 * ε₀ :=
                    mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)
                _ = 2 * ε₀ := by ring
            linarith)
          (convex_Icc 0 u) (left_mem_Icc.mpr hu0) (right_mem_Icc.mpr hu0)
        rw [hv0_y, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu0] at hmv
        exact hmv
      have hg_diff_xy : |g (pendulumX f y β u) - g y| ≤ L_g * (ε₀ * u) := by
        have h := h_g_lip.dist_le_mul (pendulumX f y β u) (abs_le.mp (hbound_y u hu0).1.le)
          y (abs_le.mp hy_ε₀)
        rw [Real.dist_eq, Real.dist_eq] at h
        exact h.trans (mul_le_mul_of_nonneg_left hxu_sub hL_g_nn)
      have hg_diff_yy₀ : |g y - g y₀| ≤ L_g * |y - y₀| := by
        have h := h_g_lip.dist_le_mul y (abs_le.mp hy_ε₀) y₀ (abs_le.mp hy₀_ε₀)
        rw [Real.dist_eq, Real.dist_eq] at h
        exact h
      have hLg_y : L_g * |y - y₀| ≤ m₀ / 4 := by
        have hr1 : |y - y₀| ≤ m₀ / (4 * (L_g + 1)) :=
          hdist_y.le.trans (min_le_left _ _)
        have hmul : |y - y₀| * (4 * (L_g + 1)) ≤ m₀ := (le_div_iff₀ (by positivity)).mp hr1
        calc L_g * |y - y₀|
            ≤ (L_g + 1) * |y - y₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ = (1 / 4) * (|y - y₀| * (4 * (L_g + 1))) := by ring
          _ ≤ (1 / 4) * m₀ := mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = m₀ / 4 := by ring
      have hu_le_η₂ : u ≤ η₂ := hu.2.le.trans hs.2
      have hη₂_rate : (8 * ε₀ + L_g * ε₀) * u ≤ m₀ / 4 := by
        have h1 : η₂ ≤ m₀ / (4 * (8 * ε₀ + L_g * ε₀ + 1)) := min_le_right _ _
        have hmul : η₂ * (4 * (8 * ε₀ + L_g * ε₀ + 1)) ≤ m₀ :=
          (le_div_iff₀ (by positivity)).mp h1
        calc (8 * ε₀ + L_g * ε₀) * u
            ≤ (8 * ε₀ + L_g * ε₀ + 1) * η₂ :=
              mul_le_mul (by linarith) hu_le_η₂ (by positivity) (by positivity)
          _ = (1 / 4) * (η₂ * (4 * (8 * ε₀ + L_g * ε₀ + 1))) := by ring
          _ ≤ (1 / 4) * m₀ := mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = m₀ / 4 := by ring
      have hβv : 2 * β * |pendulumV f y β u| ≤ 8 * ε₀ * u := by
        calc 2 * β * |pendulumV f y β u| ≤ 2 * 1 * (4 * ε₀ * u) :=
              mul_le_mul (by linarith) hvu_sub (abs_nonneg _) (by positivity)
          _ = 8 * ε₀ * u := by ring
      have herr_tot : |-2 * β * pendulumV f y β u - g (pendulumX f y β u) + m₀| ≤ m₀ / 2 := by
        have heq : -2 * β * pendulumV f y β u - g (pendulumX f y β u) + m₀ =
            (-2 * β * pendulumV f y β u) - (g (pendulumX f y β u) - g y) - (g y - g y₀) := by
          dsimp [m₀, g]; ring
        rw [heq]
        have ht1 := abs_sub ((-2 * β * pendulumV f y β u) - (g (pendulumX f y β u) - g y))
          (g y - g y₀)
        have ht2 := abs_sub (-2 * β * pendulumV f y β u) (g (pendulumX f y β u) - g y)
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg hβ0] at ht2
        linarith
      have hhi := (abs_le.mp herr_tot).2
      dsimp [g] at hhi; linarith
    have hlt := hanti ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1
    rwa [hv0_y] at hlt
  -- Step B: `v(s, y, β) < 0` on `[η₂, τ₀ - η]` and `v(τ₀ + η, y, β) > 0`
  have hlip_y := hlip y₀ y α₀ β hα₀0 hα₀1.le hβ0 hβ1.le
    ⟨hx0_0, hv0_0, hsol_0, hbound_0⟩ ⟨hx0_y, hv0_y, hsol_y, hbound_y⟩
  have hClip_err : C_lip * (|y - y₀| + |β - α₀|) < m_mid / 2 := by
    have hr2 : r_ball ≤ m_mid / (4 * (C_lip + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hmul : r_ball * (4 * (C_lip + 1)) ≤ m_mid := (le_div_iff₀ (by positivity)).mp hr2
    calc C_lip * (|y - y₀| + |β - α₀|)
        ≤ C_lip * (2 * r_ball) := mul_le_mul_of_nonneg_left hdist_sum.le hC_lip_nn
      _ < (C_lip + 1) * (2 * r_ball) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = (1 / 2) * (r_ball * (4 * (C_lip + 1))) := by ring
      _ ≤ (1 / 2) * m_mid := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = m_mid / 2 := by ring
  have hClip_end : C_lip * (|y - y₀| + |β - α₀|) < (m_end * η) / 4 := by
    have hr3 : r_ball ≤ (m_end * η) / (8 * (C_lip + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hmul : r_ball * (8 * (C_lip + 1)) ≤ m_end * η := (le_div_iff₀ (by positivity)).mp hr3
    calc C_lip * (|y - y₀| + |β - α₀|)
        ≤ C_lip * (2 * r_ball) := mul_le_mul_of_nonneg_left hdist_sum.le hC_lip_nn
      _ < (C_lip + 1) * (2 * r_ball) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = (1 / 4) * (r_ball * (8 * (C_lip + 1))) := by ring
      _ ≤ (1 / 4) * (m_end * η) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (m_end * η) / 4 := by ring
  have hv_neg_all : ∀ s ∈ Ioc 0 (τ₀ - η), pendulumV f y β s < 0 := by
    intro s hs
    rcases le_or_gt s η₂ with hle | hgt
    · exact hv_neg_init s ⟨hs.1, hle⟩
    · have hs_T : s ∈ Icc 0 T_max := ⟨hs.1.le, by dsimp [T_max]; linarith [hs.2]⟩
      have hdiff := (abs_le.mp (hlip_y s hs_T).2).2
      have hmid := hv_mid_le s ⟨hgt.le, hs.2⟩
      linarith
  have hv_pos_end : 0 < pendulumV f y β (τ₀ + η) := by
    have hend_T : τ₀ + η ∈ Icc 0 T_max := ⟨by positivity, by dsimp [T_max]; linarith⟩
    have hdiff := (abs_le.mp (hlip_y (τ₀ + η) hend_T).2).1
    have hpos_mη : 0 < m_end * η := mul_pos hm_end hη_pos
    have hhalf : m_end * η / 2 = (m_end / 2) * η := by ring
    linarith
  have hτ_lo : τ₀ - η < halfOscillationTime f y β := by
    by_contra hle; push Not at hle
    have := hv_neg_all (halfOscillationTime f y β) ⟨his_y.1, hle⟩
    linarith [his_y.2.1]
  have hτ_hi : halfOscillationTime f y β < τ₀ + η := by
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq] at his_y; linarith [his_y.2.1]
    · have := his_y.2.2 (τ₀ + η) ⟨by positivity, hgt⟩
      linarith
  rw [Real.dist_eq, abs_lt]
  have hη_eps : η < ε := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  constructor <;> linarith

/-- Joint continuity of `(x₀, α) ↦ halfOscillationAmp f x₀ α` on `(0, δ] × [0, 1)`. -/
theorem continuousOn_halfOscillationAmp {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ContinuousOn (fun p : ℝ × ℝ ↦ halfOscillationAmp f p.1 p.2) (Ioc 0 δ ×ˢ Ico 0 1) := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_unif, hδ_unif, hunif⟩ := exists_uniform_halfOscillationTime_and_lower_bound hf
  obtain ⟨δ_cont, hδ_cont, hcont_τ⟩ := continuousOn_halfOscillationTime hf
  let δ : ℝ := min (min δ_stab δ_unif) δ_cont
  have hδ : 0 < δ := lt_min (lt_min hδ_stab hδ_unif) hδ_cont
  refine ⟨δ, hδ, fun p₀ hp₀ ↦ ?_⟩
  rcases p₀ with ⟨y₀, α₀⟩
  rcases hp₀ with ⟨⟨hy₀_pos, hy₀_le⟩, ⟨hα₀0, hα₀1⟩⟩
  have hy₀_unif : y₀ ≤ δ_unif := hy₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hy₀_stab : |y₀| ≤ δ_stab := by
    rw [abs_of_pos hy₀_pos]; exact hy₀_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy₀_cont : y₀ ≤ δ_cont := hy₀_le.trans (min_le_right _ _)
  obtain ⟨his₀, _, _, _, _, _, _⟩ := hunif y₀ hy₀_pos hy₀_unif α₀ hα₀0 hα₀1
  obtain ⟨hx0_0, hv0_0, hsol_0, hbound_0⟩ := hstab y₀ hy₀_stab α₀ hα₀0
  set τ₀ := halfOscillationTime f y₀ α₀
  let T_max : ℝ := τ₀ + 2
  have hT_max : 0 ≤ T_max := by dsimp [T_max]; linarith [his₀.1]
  obtain ⟨C_lip, hC_lip_nn, hlip⟩ := pendulum_joint_lipschitz hf hε₀ hT_max
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hτ_c := Metric.continuousWithinAt_iff.mp
    (hcont_τ (x := (y₀, α₀)) ⟨⟨hy₀_pos, hy₀_cont⟩, ⟨hα₀0, hα₀1⟩⟩)
    (min 1 (ε / (2 * (ε₀ + 1)))) (lt_min zero_lt_one (by positivity))
  obtain ⟨r₁, hr₁, hr₁_spec⟩ := hτ_c
  let r : ℝ := min r₁ (ε / (4 * (C_lip + 1)))
  have hr : 0 < r := lt_min hr₁ (by positivity)
  refine ⟨r, hr, fun p hp_mem hp_dist ↦ ?_⟩
  rcases p with ⟨y, β⟩
  rcases hp_mem with ⟨⟨hy_pos, hy_le⟩, ⟨hβ0, hβ1⟩⟩
  have hy_stab : |y| ≤ δ_stab := by
    rw [abs_of_pos hy_pos]; exact hy_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy_cont : y ≤ δ_cont := hy_le.trans (min_le_right _ _)
  have hdist_y : |y - y₀| < r :=
    lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hp_dist)
  have hdist_β : |β - α₀| < r :=
    lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq, Real.dist_eq] using hp_dist)
  have hdist_sum : |y - y₀| + |β - α₀| < 2 * r := by linarith
  have hτ_close := hr₁_spec ⟨⟨hy_pos, hy_cont⟩, ⟨hβ0, hβ1⟩⟩
    (lt_of_lt_of_le hp_dist (min_le_left _ _))
  rw [Real.dist_eq] at hτ_close
  set τ := halfOscillationTime f y β
  obtain ⟨his_y, _, _, _, _, _, _⟩ := hunif y hy_pos
    (hy_le.trans ((min_le_left _ _).trans (min_le_right _ _))) β hβ0 hβ1
  obtain ⟨hx0_y, hv0_y, hsol_y, hbound_y⟩ := hstab y hy_stab β hβ0
  have hτ_mem : τ ∈ Icc 0 T_max := by
    have := (abs_lt.mp hτ_close).2
    have hlt1 : τ - τ₀ < 1 := this.trans_le (min_le_left _ _)
    exact ⟨his_y.1.le, by dsimp [T_max]; linarith⟩
  have h1 := (hlip y₀ y α₀ β hα₀0 hα₀1.le hβ0 hβ1.le
    ⟨hx0_0, hv0_0, hsol_0, hbound_0⟩ ⟨hx0_y, hv0_y, hsol_y, hbound_y⟩ τ hτ_mem).1
  have h2 : |pendulumX f y₀ α₀ τ - pendulumX f y₀ α₀ τ₀| ≤ ε₀ * |τ - τ₀| := by
    have hsol_0x : ∀ w ≥ 0, HasDerivAt (pendulumX f y₀ α₀) (pendulumV f y₀ α₀ w) w :=
      fun w hw ↦ (hsol_0 w hw).fst
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := pendulumX f y₀ α₀) (f' := pendulumV f y₀ α₀)
      (fun w hw ↦ (hsol_0x w hw).hasDerivWithinAt)
      (fun w hw ↦ by rw [Real.norm_eq_abs]; exact (hbound_0 w hw).2.le)
      (convex_Ici 0) his₀.1.le his_y.1.le
    simpa only [Real.norm_eq_abs] using hmv
  have hC_b : C_lip * (|y - y₀| + |β - α₀|) < ε / 2 := by
    have hr3 : r ≤ ε / (4 * (C_lip + 1)) := min_le_right _ _
    have hmul : r * (4 * (C_lip + 1)) ≤ ε := (le_div_iff₀ (by positivity)).mp hr3
    calc C_lip * (|y - y₀| + |β - α₀|)
        ≤ C_lip * (2 * r) := mul_le_mul_of_nonneg_left hdist_sum.le hC_lip_nn
      _ < (C_lip + 1) * (2 * r) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = (1 / 2) * (r * (4 * (C_lip + 1))) := by ring
      _ ≤ (1 / 2) * ε := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = ε / 2 := by ring
  have hε₀_b : ε₀ * |τ - τ₀| < ε / 2 := by
    have hlt2 : |τ - τ₀| < ε / (2 * (ε₀ + 1)) := hτ_close.trans_le (min_le_right _ _)
    calc ε₀ * |τ - τ₀|
        ≤ (ε₀ + 1) * |τ - τ₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (ε₀ + 1) * (ε / (2 * (ε₀ + 1))) := mul_lt_mul_of_pos_left hlt2 (by positivity)
      _ = ε / 2 := by field_simp
  rw [Real.dist_eq, halfOscillationAmp_def, halfOscillationAmp_def]
  have heq : -pendulumX f y β τ - -pendulumX f y₀ α₀ τ₀ =
      -(pendulumX f y β τ - pendulumX f y₀ α₀ τ) -
        (pendulumX f y₀ α₀ τ - pendulumX f y₀ α₀ τ₀) := by ring
  rw [heq]
  have htri := abs_sub (-(pendulumX f y β τ - pendulumX f y₀ α₀ τ))
    (pendulumX f y₀ α₀ τ - pendulumX f y₀ α₀ τ₀)
  rw [abs_neg] at htri
  linarith

/-- Joint continuity of `(x₀, α) ↦ oscillationTime f x₀ α` on `(0, δ] × [0, 1)`. -/
theorem continuousOn_oscillationTime {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ContinuousOn (fun p : ℝ × ℝ ↦ oscillationTime f p.1 p.2) (Ioc 0 δ ×ˢ Ico 0 1) := by
  obtain ⟨δ_unif, hδ_unif, hunif⟩ := exists_uniform_halfOscillationTime_and_lower_bound hf
  obtain ⟨δ_dyn, hδ_dyn, hdyn⟩ := oscillationTime_uniform_eq_add hf
  obtain ⟨δ₁, hδ₁, hcont_τ⟩ := continuousOn_halfOscillationTime hf
  obtain ⟨δ₂, hδ₂, hcont_amp⟩ := continuousOn_halfOscillationAmp hf
  let δ : ℝ := min (min (min δ_unif δ_dyn) δ₁) δ₂
  have hδ : 0 < δ := lt_min (lt_min (lt_min hδ_unif hδ_dyn) hδ₁) hδ₂
  refine ⟨δ, hδ, ?_⟩
  let S : Set (ℝ × ℝ) := Ioc 0 δ ×ˢ Ico 0 1
  have hδ_unif_le : δ ≤ δ_unif :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_dyn_le : δ ≤ δ_dyn :=
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₁_le : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₂_le : δ ≤ δ₂ := min_le_right _ _
  have hsub₁ : S ⊆ Ioc 0 δ₁ ×ˢ Ico 0 1 := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hδ₁_le⟩, hp.2⟩
  have hsub₂ : S ⊆ Ioc 0 δ₂ ×ˢ Ico 0 1 := fun p hp ↦
    ⟨⟨hp.1.1, hp.1.2.trans hδ₂_le⟩, hp.2⟩
  have hmap : MapsTo (fun p : ℝ × ℝ ↦ (halfOscillationAmp f p.1 p.2, p.2))
      S (Ioc 0 δ₁ ×ˢ Ico 0 1) := by
    intro p hp
    obtain ⟨_, _, hamp_pos, hamp_le, _, _, _⟩ :=
      hunif p.1 hp.1.1 (hp.1.2.trans hδ_unif_le) p.2 hp.2.1 hp.2.2
    exact ⟨⟨hamp_pos, hamp_le.trans (hp.1.2.trans hδ₁_le)⟩, hp.2⟩
  have hcomp : ContinuousOn
      (fun p : ℝ × ℝ ↦ halfOscillationTime f (halfOscillationAmp f p.1 p.2) p.2) S :=
    hcont_τ.comp ((hcont_amp.mono hsub₂).prodMk continuousOn_snd) hmap
  have hsum_cont : ContinuousOn
      (fun p : ℝ × ℝ ↦ halfOscillationTime f p.1 p.2 +
        halfOscillationTime f (halfOscillationAmp f p.1 p.2) p.2) S :=
    (hcont_τ.mono hsub₁).add hcomp
  refine hsum_cont.congr fun p hp ↦ ?_
  exact (hdyn p.1 hp.1.1 (hp.1.2.trans hδ_dyn_le) p.2 hp.2.1 hp.2.2).1

/-- Continuity of `α ↦ oscillationTime f x₀ α` on `[0, b]` for any `b < 1` and small
`0 < x₀ ≤ δ`. -/
theorem continuousOn_oscillationTime_alpha {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ → ∀ b : ℝ, b < 1 →
      ContinuousOn (fun α : ℝ ↦ oscillationTime f x₀ α) (Icc 0 b) := by
  obtain ⟨δ, hδ, hcont⟩ := continuousOn_oscillationTime hf
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le b hb ↦ ?_⟩
  have hpair : ContinuousOn (fun α : ℝ ↦ (x₀, α)) (Icc 0 b) :=
    continuousOn_const.prodMk continuousOn_id
  simpa only [Function.comp_def] using
    hcont.comp hpair (fun α hα ↦ ⟨⟨hx₀_pos, hx₀_le⟩, ⟨hα.1, hα.2.trans_lt hb⟩⟩)

/-! ### 3. Right-Hand Derivative at `α = 0` and Amplitude Monotonicity -/

/-- Right-hand derivative of `α ↦ halfOscillationTime f y α` at `α = 0` (`main.tex` line 325). -/
theorem hasDerivWithinAt_halfOscillationTime_zero {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ y : ℝ, 0 < y → y ≤ δ →
      HasDerivWithinAt (fun α ↦ halfOscillationTime f y α)
        (variationalV f y 0 (halfOscillationTime f y 0) /
          (pendulumX f y 0 (halfOscillationTime f y 0) *
            (1 + f (pendulumX f y 0 (halfOscillationTime f y 0)))))
        (Ici 0) 0 := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_tay, hδ_tay, _, htaylor_all⟩ :=
    pendulum_alpha_taylor_estimates hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_unif, hδ_unif, hunif⟩ := exists_uniform_halfOscillationTime_and_lower_bound hf
  obtain ⟨δ_cont, hδ_cont, hcont_τ⟩ := continuousOn_halfOscillationTime hf
  let g : ℝ → ℝ := fun u ↦ u * (1 + f u)
  have hg_cont : Continuous g := continuous_id.mul (continuous_const.add hf.1.continuous)
  let δ : ℝ := min (min δ_stab δ_tay) (min δ_unif δ_cont)
  have hδ : 0 < δ := lt_min (lt_min hδ_stab hδ_tay) (lt_min hδ_unif hδ_cont)
  refine ⟨δ, hδ, fun y hy_pos hy_le ↦ ?_⟩
  have hy_stab : |y| ≤ δ_stab := by
    rw [abs_of_pos hy_pos]; exact hy_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy_tay : |y| ≤ δ_tay := by
    rw [abs_of_pos hy_pos]; exact hy_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hy_unif : y ≤ δ_unif := hy_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hy_cont : y ≤ δ_cont := hy_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨his₀, hx_τ₀_neg, _, _, _, _, _⟩ := hunif y hy_pos hy_unif 0 le_rfl zero_lt_one
  obtain ⟨_, _, hsol_0, hbound_0⟩ := hstab y hy_stab 0 le_rfl
  obtain ⟨_, _, hsol_XV⟩ := exists_forward_variational_sol hf.1 y 0 hsol_0
  have hsol_0x : ∀ s ≥ 0, HasDerivAt (pendulumX f y 0) (pendulumV f y 0 s) s :=
    fun s hs ↦ (hsol_0 s hs).fst
  have hsol_0v : ∀ s ≥ 0, HasDerivAt (pendulumV f y 0) (-g (pendulumX f y 0 s)) s := by
    intro s hs
    have hd : HasDerivAt (pendulumV f y 0)
        (pendulumRHS f 0 (pendulumX f y 0 s, pendulumV f y 0 s)).2 s := (hsol_0 s hs).snd
    exact hd.congr_deriv (by rw [pendulumRHS_def]; dsimp only [g]; ring)
  have hsol_XVv : ∀ s ≥ 0, HasDerivAt (variationalV f y 0)
      ((variationalRHS f 0 (pendulumX f y 0 s) (pendulumV f y 0 s)
        (variationalX f y 0 s, variationalV f y 0 s)).2) s :=
    fun s hs ↦ (hsol_XV s hs).snd
  set τ₀ := halfOscillationTime f y 0
  let T_max : ℝ := τ₀ + 2
  have hT_max : 0 ≤ T_max := by dsimp [T_max]; linarith [his₀.1]
  obtain ⟨_, _, C₂, _, htaylor⟩ := htaylor_all y hy_tay le_rfl hT_max
  have hτ_lim : Tendsto (fun α : ℝ ↦ halfOscillationTime f y α)
      (nhdsWithin 0 (Ioi 0)) (nhds τ₀) := by
    have hc := hcont_τ (x := (y, 0)) ⟨⟨hy_pos, hy_cont⟩, ⟨le_rfl, zero_lt_one⟩⟩
    have hlim_pair : Tendsto (fun α : ℝ ↦ (y, α)) (nhdsWithin 0 (Ioi 0)) (nhds (y, 0)) := by
      rw [nhds_prod_eq]
      exact ((tendsto_const_nhds (x := y)).prodMk tendsto_id).mono_left nhdsWithin_le_nhds
    have hmap : Tendsto (fun α : ℝ ↦ (y, α)) (nhdsWithin 0 (Ioi 0))
        (nhdsWithin (y, 0) (Ioc 0 δ_cont ×ˢ Ico 0 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_pair ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
      exact ⟨⟨hy_pos, hy_cont⟩, ⟨hα.1.le, hα.2⟩⟩
    exact hc.tendsto.comp hmap
  let D₀ : ℝ := pendulumX f y 0 τ₀ * (1 + f (pendulumX f y 0 τ₀))
  have hD₀_neg : D₀ < 0 :=
    mul_neg_of_neg_of_pos hx_τ₀_neg (hloc _ (hbound_0 τ₀ his₀.1.le).1.le).2.2.1
  let dτ₀ : ℝ := variationalV f y 0 τ₀ / D₀
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hnhds_wi : ∀ᶠ α : ℝ in nhdsWithin 0 (Ioi 0), α < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev_τ : ∀ᶠ α in nhdsWithin 0 (Ioi 0),
      halfOscillationTime f y α ∈ Ioo 0 (τ₀ + 1) :=
    hτ_lim (Ioo_mem_nhds (by linarith [his₀.1] : (0 : ℝ) < τ₀) (by linarith : τ₀ < τ₀ + 1))
  -- For each `α ∈ (0, 1/2)`, MVT gives `ξ α` between `τ₀` and `τ α`
  have hex_ξ : ∀ α : ℝ, 0 < α → α < 1 / 2 → halfOscillationTime f y α < τ₀ + 1 →
      ∃ ξ ∈ Icc (min τ₀ (halfOscillationTime f y α)) (max τ₀ (halfOscillationTime f y α)),
        pendulumV f y 0 (halfOscillationTime f y α) - pendulumV f y 0 τ₀ =
          (-g (pendulumX f y 0 ξ)) * (halfOscillationTime f y α - τ₀) := by
    intro α hα0 _ hτ_hi
    obtain ⟨his_α, _, _, _, _, _, _⟩ := hunif y hy_pos hy_unif α hα0.le (by linarith)
    set τα := halfOscillationTime f y α
    dsimp [τα] at hτ_hi
    rcases lt_trichotomy τ₀ (halfOscillationTime f y α) with hlt | heq | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (pendulumV f y 0)
        (fun s ↦ -g (pendulumX f y 0 s)) hlt
        (fun s hs ↦ (hsol_0v s (his₀.1.le.trans hs.1)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hsol_0v s (his₀.1.le.trans hs.1.le))
      refine ⟨ξ, Ioo_subset_Icc_self hξ_oo, ?_⟩
      exact (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm
    · rw [heq, min_self, max_self]
      refine ⟨halfOscillationTime f y α, left_mem_Icc.mpr le_rfl, ?_⟩
      dsimp [τα]; simp
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      obtain ⟨ξ, hξ_oo, hξ_eq⟩ := exists_hasDerivAt_eq_slope (pendulumV f y 0)
        (fun s ↦ -g (pendulumX f y 0 s)) hgt
        (fun s hs ↦ (hsol_0v s (his_α.1.le.trans hs.1)).continuousAt.continuousWithinAt)
        (fun s hs ↦ hsol_0v s (his_α.1.le.trans hs.1.le))
      refine ⟨ξ, Ioo_subset_Icc_self hξ_oo, ?_⟩
      have h1 : (pendulumV f y 0 τ₀ - pendulumV f y 0 (halfOscillationTime f y α)) /
          (τ₀ - halfOscillationTime f y α) = -g (pendulumX f y 0 ξ) := hξ_eq.symm
      have h2 := (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp h1
      linarith
  let ξ_fn : ℝ → ℝ := fun α ↦
    if h : 0 < α ∧ α < 1 / 2 ∧ halfOscillationTime f y α < τ₀ + 1 then
      (hex_ξ α h.1 h.2.1 h.2.2).choose
    else τ₀
  have hξ_lim : Tendsto ξ_fn (nhdsWithin 0 (Ioi 0)) (nhds τ₀) := by
    have hmin_lim : Tendsto (fun α ↦ min τ₀ (halfOscillationTime f y α))
        (nhdsWithin 0 (Ioi 0)) (nhds τ₀) := by
      simpa using (tendsto_const_nhds (x := τ₀)).min hτ_lim
    have hmax_lim : Tendsto (fun α ↦ max τ₀ (halfOscillationTime f y α))
        (nhdsWithin 0 (Ioi 0)) (nhds τ₀) := by
      simpa using (tendsto_const_nhds (x := τ₀)).max hτ_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun α ↦ min τ₀ (halfOscillationTime f y α))
      (h := fun α ↦ max τ₀ (halfOscillationTime f y α))
      hmin_lim hmax_lim ?_ ?_
    · filter_upwards [hnhds_wi, hev_τ, self_mem_nhdsWithin] with α hα_lt hτ_m hα_oi
      have hcond : 0 < α ∧ α < 1 / 2 ∧ halfOscillationTime f y α < τ₀ + 1 :=
        ⟨hα_oi, hα_lt, hτ_m.2⟩
      dsimp [ξ_fn]; rw [dite_eq_left hcond]
      exact (hex_ξ α hcond.1 hcond.2.1 hcond.2.2).choose_spec.1.1
    · filter_upwards [hnhds_wi, hev_τ, self_mem_nhdsWithin] with α hα_lt hτ_m hα_oi
      have hcond : 0 < α ∧ α < 1 / 2 ∧ halfOscillationTime f y α < τ₀ + 1 :=
        ⟨hα_oi, hα_lt, hτ_m.2⟩
      dsimp [ξ_fn]; rw [dite_eq_left hcond]
      exact (hex_ξ α hcond.1 hcond.2.1 hcond.2.2).choose_spec.1.2
  have hx0_cont : Continuous (fun s ↦ pendulumX f y 0 (max 0 s)) := by
    have hcont0 : ContinuousOn (pendulumX f y 0) (Ici 0) :=
      fun s hs ↦ (hsol_0x s hs).continuousAt.continuousWithinAt
    exact hcont0.comp_continuous (continuous_const.max continuous_id) (fun _ ↦ le_max_left _ _)
  have hg_ξ_lim : Tendsto (fun α ↦ g (pendulumX f y 0 (max 0 (ξ_fn α))))
      (nhdsWithin 0 (Ioi 0)) (nhds D₀) := by
    have hcomp := (hg_cont.comp hx0_cont).tendsto τ₀
    dsimp only [Function.comp_apply] at hcomp
    rw [max_eq_right his₀.1.le] at hcomp
    exact hcomp.comp hξ_lim
  have hV_lim : Tendsto (fun α ↦ variationalV f y 0 (halfOscillationTime f y α))
      (nhdsWithin 0 (Ioi 0)) (nhds (variationalV f y 0 τ₀)) :=
    ((hsol_XVv τ₀ his₀.1.le).continuousAt.tendsto).comp hτ_lim
  have hrem_lim : Tendsto
      (fun α ↦ (pendulumV f y α (halfOscillationTime f y α) -
        pendulumV f y 0 (halfOscillationTime f y α) -
        α * variationalV f y 0 (halfOscillationTime f y α)) / α)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hlim0 : Tendsto (fun α : ℝ ↦ C₂ * α) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have hc : Continuous (fun α : ℝ ↦ C₂ * α) := continuous_const.mul continuous_id
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (α := ℝ) (E := ℝ) ?_ hlim0
    filter_upwards [hnhds_wi, hev_τ, self_mem_nhdsWithin] with α hα_lt hτ_m hα_oi
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hα_oi, div_le_iff₀ hα_oi]
    have h4 := (htaylor α hα_oi.le (by linarith) (halfOscillationTime f y α)
      ⟨hτ_m.1.le, by dsimp [T_max]; linarith [hτ_m.2]⟩).2.2.2
    rw [sub_zero] at h4
    calc |pendulumV f y α (halfOscillationTime f y α) -
          pendulumV f y 0 (halfOscillationTime f y α) -
          α * variationalV f y 0 (halfOscillationTime f y α)|
      _ ≤ C₂ * α ^ 2 := h4
      _ = C₂ * α * α := by ring
  have hquot_lim : Tendsto
      (fun α ↦ (variationalV f y 0 (halfOscillationTime f y α) +
        (pendulumV f y α (halfOscillationTime f y α) -
          pendulumV f y 0 (halfOscillationTime f y α) -
          α * variationalV f y 0 (halfOscillationTime f y α)) / α) /
        g (pendulumX f y 0 (max 0 (ξ_fn α))))
      (nhdsWithin 0 (Ioi 0)) (nhds ((variationalV f y 0 τ₀ + 0) / D₀)) :=
    (hV_lim.add hrem_lim).div hg_ξ_lim hD₀_neg.ne
  rw [add_zero] at hquot_lim
  have hev_g_ne : ∀ᶠ α in nhdsWithin 0 (Ioi 0), g (pendulumX f y 0 (max 0 (ξ_fn α))) ≠ 0 := by
    have h1 := hg_ξ_lim (Iio_mem_nhds hD₀_neg)
    filter_upwards [h1] with α hα
    exact ne_of_lt hα
  have hslope_congr :
      (fun α ↦ slope (fun β ↦ halfOscillationTime f y β) 0 α) =ᶠ[nhdsWithin 0 (Ioi 0)]
      (fun α ↦ (variationalV f y 0 (halfOscillationTime f y α) +
        (pendulumV f y α (halfOscillationTime f y α) -
          pendulumV f y 0 (halfOscillationTime f y α) -
          α * variationalV f y 0 (halfOscillationTime f y α)) / α) /
        g (pendulumX f y 0 (max 0 (ξ_fn α)))) := by
    filter_upwards [hnhds_wi, hev_τ, hev_g_ne, self_mem_nhdsWithin] with
      α hα_lt hτ_m hg_ne hα_oi
    have hcond : 0 < α ∧ α < 1 / 2 ∧ halfOscillationTime f y α < τ₀ + 1 :=
      ⟨hα_oi, hα_lt, hτ_m.2⟩
    have hξ_eq := (hex_ξ α hcond.1 hcond.2.1 hcond.2.2).choose_spec.2
    have hξ_nn : 0 ≤ ξ_fn α := by
      dsimp [ξ_fn]; rw [dite_eq_left hcond]
      exact (le_min his₀.1.le hτ_m.1.le).trans
        (hex_ξ α hcond.1 hcond.2.1 hcond.2.2).choose_spec.1.1
    have hξ_def : (hex_ξ α hcond.1 hcond.2.1 hcond.2.2).choose = ξ_fn α := by
      dsimp [ξ_fn]; rw [dite_eq_left hcond]
    rw [hξ_def] at hξ_eq
    obtain ⟨his_α, _, _, _, _, _, _⟩ := hunif y hy_pos hy_unif α hα_oi.le (by linarith)
    have hv_α0 : pendulumV f y α (halfOscillationTime f y α) = 0 := his_α.2.1
    have hv_00 : pendulumV f y 0 τ₀ = 0 := his₀.2.1
    have hg_ne' : g (pendulumX f y 0 (ξ_fn α)) ≠ 0 := by rwa [max_eq_right hξ_nn] at hg_ne
    rw [max_eq_right hξ_nn, slope_def_field, sub_zero]
    rw [eq_div_iff hg_ne']
    have hsum_v :
        (variationalV f y 0 (halfOscillationTime f y α) +
          (pendulumV f y α (halfOscillationTime f y α) -
            pendulumV f y 0 (halfOscillationTime f y α) -
            α * variationalV f y 0 (halfOscillationTime f y α)) / α) * α =
        -(pendulumV f y 0 (halfOscillationTime f y α) - pendulumV f y 0 τ₀) := by
      rw [hv_α0, hv_00]; field_simp [hα_oi.ne']; ring
    calc (halfOscillationTime f y α - τ₀) / α * g (pendulumX f y 0 (ξ_fn α))
      _ = (-(-g (pendulumX f y 0 (ξ_fn α)) * (halfOscillationTime f y α - τ₀))) / α := by ring
      _ = (-(pendulumV f y 0 (halfOscillationTime f y α) - pendulumV f y 0 τ₀)) / α := by
          rw [← hξ_eq]
      _ = variationalV f y 0 (halfOscillationTime f y α) +
            (pendulumV f y α (halfOscillationTime f y α) -
              pendulumV f y 0 (halfOscillationTime f y α) -
              α * variationalV f y 0 (halfOscillationTime f y α)) / α := by
          rw [← hsum_v]; field_simp [hα_oi.ne']
  -- Clean up `nhdsWithin 0 (Ici 0 \ {0})` = `nhdsWithin 0 (Ioi 0)`
  have hnhds_eq : nhdsWithin (0 : ℝ) (Ici 0 \ {0}) = nhdsWithin 0 (Ioi 0) := by
    congr 1; ext x; simp [lt_iff_le_and_ne, ne_comm]
  rw [hnhds_eq]
  exact hquot_lim.congr' hslope_congr.symm

/-- Local strict decrease of a softening restoring force `f(x)` on `[0, ε₁]`. -/
private lemma exists_softening_strictAntiOn_nonneg {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ ε₁ > 0, StrictAntiOn f (Icc 0 ε₁) ∧ ∀ u : ℝ, |u| ≤ ε₁ → f (-u) = f u ∧ 0 < 1 + f u := by
  obtain ⟨ε₀, hε₀, C, _, _, hloc⟩ := exists_softening_local_radius hf
  have ha : 0 < a := hf.a_pos
  let r : ℝ → ℝ := fun u ↦ f u + a * u ^ 2
  have hr_smooth : ContDiff ℝ ⊤ r := hf.1.add (contDiff_const.mul (contDiff_id.pow 2))
  let r₁ : ℝ → ℝ := deriv r
  let r₂ : ℝ → ℝ := deriv r₁
  let r₃ : ℝ → ℝ := deriv r₂
  let r₄ : ℝ → ℝ := deriv r₃
  have hr_cinf : ContDiff ℝ (↑(⊤ : ℕ∞)) r := hr_smooth.of_le le_top
  have hr₁_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) r₁ := (contDiff_infty_iff_deriv.mp hr_cinf).2
  have hr₂_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) r₂ := (contDiff_infty_iff_deriv.mp hr₁_smooth).2
  have hr₃_smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) r₃ := (contDiff_infty_iff_deriv.mp hr₂_smooth).2
  have hr_bound : ∀ u : ℝ, |u| ≤ ε₀ → |r u| ≤ C * |u| ^ 4 := fun u hu ↦ (hloc u hu).2.2.2
  have hr0 : r 0 = 0 := by
    simpa using hr_bound 0 (by simpa using hε₀.le)
  have hr₁0 : r₁ 0 = 0 := by
    have hd : HasDerivAt r (r₁ 0) 0 :=
      (hr_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hlim := hasDerivAt_iff_tendsto_slope.mp hd
    have hlim0 : Tendsto (fun u : ℝ ↦ C * |u| ^ 3) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have hc : Continuous (fun u : ℝ ↦ C * |u| ^ 3) :=
        continuous_const.mul (continuous_abs.pow 3)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hzero : Tendsto (slope r 0) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      refine squeeze_zero_norm' (α := ℝ) (E := ℝ) ?_ hlim0
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds 0 hε₀] with u hu hu0
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
      rw [Real.norm_eq_abs, slope_def_field, hr0, sub_zero, sub_zero, abs_div,
        div_le_iff₀ (abs_pos.mpr hu0)]
      calc |r u| ≤ C * |u| ^ 4 := hr_bound u hu.le
        _ = C * |u| ^ 3 * |u| := by ring
    exact tendsto_nhds_unique hlim hzero
  have hr₂0 : r₂ 0 = 0 := by
    by_contra hne
    have habs_pos : 0 < |r₂ 0| := abs_pos.mpr hne
    have hc2 : Continuous r₂ := hr₂_smooth.continuous
    obtain ⟨η, hη, hη_ball⟩ := Metric.tendsto_nhds_nhds.mp (hc2.tendsto 0) (|r₂ 0| / 2)
      (half_pos habs_pos)
    let u := min (min (ε₀ / 2) (η / 2)) (|r₂ 0| / (8 * (C + 1)))
    have hu_pos : 0 < u := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hu_ε₀ : |u| ≤ ε₀ := by
      rw [abs_of_pos hu_pos]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
    have hr₂_ge : ∀ s ∈ Icc 0 u, |r₂ 0| / 2 ≤ |r₂ s| := by
      intro s hs
      have hdist : dist s 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt
          (half_lt_self hη))
      have h1 := hη_ball hdist
      rw [Real.dist_eq, abs_sub_comm] at h1
      have htri := abs_sub_abs_le_abs_sub (r₂ 0) (r₂ s)
      linarith [(abs_lt.mp h1).2]
    have hr₂_same_sign : ∀ s ∈ Icc 0 u, (0 < r₂ 0 → |r₂ 0| / 2 ≤ r₂ s) ∧
        (r₂ 0 < 0 → r₂ s ≤ -(|r₂ 0| / 2)) := by
      intro s hs
      have hdist : dist s 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt
          (half_lt_self hη))
      have h1 := abs_lt.mp (hη_ball hdist)
      refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
      · rw [abs_of_pos hp] at *; linarith [h1.1]
      · rw [abs_of_neg hn] at *; linarith [h1.2]
    -- Integrate twice on `[0, u]`
    have hr_ge : (|r₂ 0| / 4) * u ^ 2 ≤ |r u| := by
      rcases lt_trichotomy (r₂ 0) 0 with hn | hz | hp
      · have hr₁_le : ∀ s ∈ Icc 0 u, r₁ s ≤ -(|r₂ 0| / 2) * s := by
          intro s hs
          have hm : AntitoneOn (fun w ↦ r₁ w + (|r₂ 0| / 2) * w) (Icc 0 s) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
              (fun w _ ↦ (hr₁_smooth.continuous.add
                (continuous_const.mul continuous_id)).continuousWithinAt)
              (fun w _ ↦ ((hr₁_smooth.differentiable (by simp)).differentiableAt.add
                ((hasDerivAt_id w).const_mul (|r₂ 0| / 2)).differentiableAt).differentiableWithinAt)
              (fun w hw ↦ ?_)
            rw [interior_Icc] at hw
            have hd : HasDerivAt (fun z ↦ r₁ z + (|r₂ 0| / 2) * z)
                (r₂ w + (|r₂ 0| / 2) * 1) w :=
              ((hr₁_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).add
                ((hasDerivAt_id w).const_mul (|r₂ 0| / 2))
            rw [hd.deriv]; linarith [(hr₂_same_sign w ⟨hw.1.le, hw.2.le.trans hs.2⟩).2 hn]
          have hstep := hm ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
          dsimp only at hstep; rw [hr₁0] at hstep; linarith
        have hm2 : AntitoneOn (fun s ↦ r s + (|r₂ 0| / 4) * s ^ 2) (Icc 0 u) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
            (fun s _ ↦ (hr_smooth.continuous.add
              (continuous_const.mul (continuous_pow 2))).continuousWithinAt)
            (fun s _ ↦ ((hr_smooth.differentiable (by simp)).differentiableAt.add
              ((hasDerivAt_pow 2 s).const_mul
                (|r₂ 0| / 4)).differentiableAt).differentiableWithinAt)
            (fun s hs ↦ ?_)
          rw [interior_Icc] at hs
          have hd : HasDerivAt (fun z ↦ r z + (|r₂ 0| / 4) * z ^ 2)
              (r₁ s + (|r₂ 0| / 4) * (2 * s)) s :=
            ((hr_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).add
              (by simpa using (hasDerivAt_pow 2 s).const_mul (|r₂ 0| / 4))
          rw [hd.deriv]; linarith [hr₁_le s ⟨hs.1.le, hs.2.le⟩]
        have hstep := hm2 ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
        dsimp only at hstep; rw [hr0] at hstep
        have hneg_u : r u ≤ -((|r₂ 0| / 4) * u ^ 2) := by linarith
        calc (|r₂ 0| / 4) * u ^ 2 ≤ -r u := by linarith
          _ ≤ |r u| := neg_le_abs _
      · exact absurd hz hne
      · have hr₁_ge : ∀ s ∈ Icc 0 u, (|r₂ 0| / 2) * s ≤ r₁ s := by
          intro s hs
          have hm : MonotoneOn (fun w ↦ r₁ w - (|r₂ 0| / 2) * w) (Icc 0 s) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
              (fun w _ ↦ (hr₁_smooth.continuous.sub
                (continuous_const.mul continuous_id)).continuousWithinAt)
              (fun w _ ↦ ((hr₁_smooth.differentiable (by simp)).differentiableAt.sub
                ((hasDerivAt_id w).const_mul (|r₂ 0| / 2)).differentiableAt).differentiableWithinAt)
              (fun w hw ↦ ?_)
            rw [interior_Icc] at hw
            have hd : HasDerivAt (fun z ↦ r₁ z - (|r₂ 0| / 2) * z)
                (r₂ w - (|r₂ 0| / 2) * 1) w :=
              ((hr₁_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).sub
                ((hasDerivAt_id w).const_mul (|r₂ 0| / 2))
            rw [hd.deriv]; linarith [(hr₂_same_sign w ⟨hw.1.le, hw.2.le.trans hs.2⟩).1 hp]
          have hstep := hm ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
          dsimp only at hstep; rw [hr₁0] at hstep; linarith
        have hm2 : MonotoneOn (fun s ↦ r s - (|r₂ 0| / 4) * s ^ 2) (Icc 0 u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
            (fun s _ ↦ (hr_smooth.continuous.sub
              (continuous_const.mul (continuous_pow 2))).continuousWithinAt)
            (fun s _ ↦ ((hr_smooth.differentiable (by simp)).differentiableAt.sub
              ((hasDerivAt_pow 2 s).const_mul
                (|r₂ 0| / 4)).differentiableAt).differentiableWithinAt)
            (fun s hs ↦ ?_)
          rw [interior_Icc] at hs
          have hd : HasDerivAt (fun z ↦ r z - (|r₂ 0| / 4) * z ^ 2)
              (r₁ s - (|r₂ 0| / 4) * (2 * s)) s :=
            ((hr_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).sub
              (by simpa using (hasDerivAt_pow 2 s).const_mul (|r₂ 0| / 4))
          rw [hd.deriv]; linarith [hr₁_ge s ⟨hs.1.le, hs.2.le⟩]
        have hstep := hm2 ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
        dsimp only at hstep; rw [hr0] at hstep
        calc (|r₂ 0| / 4) * u ^ 2 ≤ r u := by linarith
          _ ≤ |r u| := le_abs_self _
    have h4 := hr_bound u hu_ε₀
    rw [abs_of_pos hu_pos] at h4
    have hu_b : u ≤ |r₂ 0| / (8 * (C + 1)) := min_le_right _ _
    have hmul : u * (8 * (C + 1)) ≤ |r₂ 0| := (le_div_iff₀ (by positivity)).mp hu_b
    have hu_le_one : u ≤ 1 := by
      have : ε₀ ≤ 1 := by
        obtain ⟨_, _, _, h1, _⟩ := exists_softening_local_radius hf
        linarith [hu_ε₀, abs_of_pos hu_pos]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
    have hu_sq_pos : 0 < u ^ 2 := sq_pos_of_pos hu_pos
    have hC_pos : 0 ≤ C := by
      have := hr_bound u hu_ε₀; rw [abs_of_pos hu_pos] at this
      have : 0 ≤ |r u| := abs_nonneg _
      have : 0 < u ^ 4 := pow_pos hu_pos 4
      nlinarith
    have hcu : C * u ^ 2 ≤ |r₂ 0| / 8 := by nlinarith [sq_nonneg u]
    have hcu4 : C * u ^ 4 ≤ (|r₂ 0| / 8) * u ^ 2 := by
      calc C * u ^ 4 = (C * u ^ 2) * u ^ 2 := by ring
        _ ≤ (|r₂ 0| / 8) * u ^ 2 := mul_le_mul_of_nonneg_right hcu hu_sq_pos.le
    nlinarith
  have hr₃0 : r₃ 0 = 0 := by
    by_contra hne
    have habs_pos : 0 < |r₃ 0| := abs_pos.mpr hne
    obtain ⟨η, hη, hη_ball⟩ := Metric.tendsto_nhds_nhds.mp (hr₃_smooth.continuous.tendsto 0)
      (|r₃ 0| / 2) (half_pos habs_pos)
    let u := min (min (ε₀ / 2) (η / 2)) (|r₃ 0| / (16 * (C + 1)))
    have hu_pos : 0 < u := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
    have hu_ε₀ : |u| ≤ ε₀ := by
      rw [abs_of_pos hu_pos]
      exact (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
    have hr₃_same_sign : ∀ s ∈ Icc 0 u, (0 < r₃ 0 → |r₃ 0| / 2 ≤ r₃ s) ∧
        (r₃ 0 < 0 → r₃ s ≤ -(|r₃ 0| / 2)) := by
      intro s hs
      have hdist : dist s 0 < η := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        exact hs.2.trans_lt (((min_le_left _ _).trans (min_le_right _ _)).trans_lt
          (half_lt_self hη))
      have h1 := abs_lt.mp (hη_ball hdist)
      refine ⟨fun hp ↦ ?_, fun hn ↦ ?_⟩
      · rw [abs_of_pos hp] at *; linarith [h1.1]
      · rw [abs_of_neg hn] at *; linarith [h1.2]
    have hr_ge : (|r₃ 0| / 12) * u ^ 3 ≤ |r u| := by
      rcases lt_trichotomy (r₃ 0) 0 with hn | hz | hp
      · have hr₂_le : ∀ s ∈ Icc 0 u, r₂ s ≤ -(|r₃ 0| / 2) * s := by
          intro s hs
          have hm : AntitoneOn (fun w ↦ r₂ w + (|r₃ 0| / 2) * w) (Icc 0 s) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
              (fun w _ ↦ (hr₂_smooth.continuous.add
                (continuous_const.mul continuous_id)).continuousWithinAt)
              (fun w _ ↦ ((hr₂_smooth.differentiable (by simp)).differentiableAt.add
                ((hasDerivAt_id w).const_mul (|r₃ 0| / 2)).differentiableAt).differentiableWithinAt)
              (fun w hw ↦ ?_)
            rw [interior_Icc] at hw
            have hd : HasDerivAt (fun z ↦ r₂ z + (|r₃ 0| / 2) * z)
                (r₃ w + (|r₃ 0| / 2) * 1) w :=
              ((hr₂_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).add
                ((hasDerivAt_id w).const_mul (|r₃ 0| / 2))
            rw [hd.deriv]; linarith [(hr₃_same_sign w ⟨hw.1.le, hw.2.le.trans hs.2⟩).2 hn]
          have hstep := hm ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
          dsimp only at hstep; rw [hr₂0] at hstep; linarith
        have hr₁_le : ∀ s ∈ Icc 0 u, r₁ s ≤ -(|r₃ 0| / 4) * s ^ 2 := by
          intro s hs
          have hm : AntitoneOn (fun w ↦ r₁ w + (|r₃ 0| / 4) * w ^ 2) (Icc 0 s) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
              (fun w _ ↦ (hr₁_smooth.continuous.add
                (continuous_const.mul (continuous_pow 2))).continuousWithinAt)
              (fun w _ ↦ ((hr₁_smooth.differentiable (by simp)).differentiableAt.add
                ((hasDerivAt_pow 2 w).const_mul
                  (|r₃ 0| / 4)).differentiableAt).differentiableWithinAt)
              (fun w hw ↦ ?_)
            rw [interior_Icc] at hw
            have hd : HasDerivAt (fun z ↦ r₁ z + (|r₃ 0| / 4) * z ^ 2)
                (r₂ w + (|r₃ 0| / 4) * (2 * w)) w :=
              ((hr₁_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).add
                (by simpa using (hasDerivAt_pow 2 w).const_mul (|r₃ 0| / 4))
            rw [hd.deriv]; linarith [hr₂_le w ⟨hw.1.le, hw.2.le.trans hs.2⟩]
          have hstep := hm ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
          dsimp only at hstep; rw [hr₁0] at hstep; linarith
        have hm3 : AntitoneOn (fun s ↦ r s + (|r₃ 0| / 12) * s ^ 3) (Icc 0 u) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
            (fun s _ ↦ (hr_smooth.continuous.add
              (continuous_const.mul (continuous_pow 3))).continuousWithinAt)
            (fun s _ ↦ ((hr_smooth.differentiable (by simp)).differentiableAt.add
              ((hasDerivAt_pow 3 s).const_mul
                (|r₃ 0| / 12)).differentiableAt).differentiableWithinAt)
            (fun s hs ↦ ?_)
          rw [interior_Icc] at hs
          have hd : HasDerivAt (fun z ↦ r z + (|r₃ 0| / 12) * z ^ 3)
              (r₁ s + (|r₃ 0| / 12) * (3 * s ^ 2)) s :=
            ((hr_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).add
              (by simpa using (hasDerivAt_pow 3 s).const_mul (|r₃ 0| / 12))
          rw [hd.deriv]; linarith [hr₁_le s ⟨hs.1.le, hs.2.le⟩]
        have hstep := hm3 ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
        dsimp only at hstep; rw [hr0] at hstep
        calc (|r₃ 0| / 12) * u ^ 3 ≤ -r u := by linarith
          _ ≤ |r u| := neg_le_abs _
      · exact absurd hz hne
      · have hr₂_ge : ∀ s ∈ Icc 0 u, (|r₃ 0| / 2) * s ≤ r₂ s := by
          intro s hs
          have hm : MonotoneOn (fun w ↦ r₂ w - (|r₃ 0| / 2) * w) (Icc 0 s) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
              (fun w _ ↦ (hr₂_smooth.continuous.sub
                (continuous_const.mul continuous_id)).continuousWithinAt)
              (fun w _ ↦ ((hr₂_smooth.differentiable (by simp)).differentiableAt.sub
                ((hasDerivAt_id w).const_mul (|r₃ 0| / 2)).differentiableAt).differentiableWithinAt)
              (fun w hw ↦ ?_)
            rw [interior_Icc] at hw
            have hd : HasDerivAt (fun z ↦ r₂ z - (|r₃ 0| / 2) * z)
                (r₃ w - (|r₃ 0| / 2) * 1) w :=
              ((hr₂_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).sub
                ((hasDerivAt_id w).const_mul (|r₃ 0| / 2))
            rw [hd.deriv]; linarith [(hr₃_same_sign w ⟨hw.1.le, hw.2.le.trans hs.2⟩).1 hp]
          have hstep := hm ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
          dsimp only at hstep; rw [hr₂0] at hstep; linarith
        have hr₁_ge : ∀ s ∈ Icc 0 u, (|r₃ 0| / 4) * s ^ 2 ≤ r₁ s := by
          intro s hs
          have hm : MonotoneOn (fun w ↦ r₁ w - (|r₃ 0| / 4) * w ^ 2) (Icc 0 s) := by
            refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
              (fun w _ ↦ (hr₁_smooth.continuous.sub
                (continuous_const.mul (continuous_pow 2))).continuousWithinAt)
              (fun w _ ↦ ((hr₁_smooth.differentiable (by simp)).differentiableAt.sub
                ((hasDerivAt_pow 2 w).const_mul
                  (|r₃ 0| / 4)).differentiableAt).differentiableWithinAt)
              (fun w hw ↦ ?_)
            rw [interior_Icc] at hw
            have hd : HasDerivAt (fun z ↦ r₁ z - (|r₃ 0| / 4) * z ^ 2)
                (r₂ w - (|r₃ 0| / 4) * (2 * w)) w :=
              ((hr₁_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).sub
                (by simpa using (hasDerivAt_pow 2 w).const_mul (|r₃ 0| / 4))
            rw [hd.deriv]; linarith [hr₂_ge w ⟨hw.1.le, hw.2.le.trans hs.2⟩]
          have hstep := hm ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
          dsimp only at hstep; rw [hr₁0] at hstep; linarith
        have hm3 : MonotoneOn (fun s ↦ r s - (|r₃ 0| / 12) * s ^ 3) (Icc 0 u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
            (fun s _ ↦ (hr_smooth.continuous.sub
              (continuous_const.mul (continuous_pow 3))).continuousWithinAt)
            (fun s _ ↦ ((hr_smooth.differentiable (by simp)).differentiableAt.sub
              ((hasDerivAt_pow 3 s).const_mul
                (|r₃ 0| / 12)).differentiableAt).differentiableWithinAt)
            (fun s hs ↦ ?_)
          rw [interior_Icc] at hs
          have hd : HasDerivAt (fun z ↦ r z - (|r₃ 0| / 12) * z ^ 3)
              (r₁ s - (|r₃ 0| / 12) * (3 * s ^ 2)) s :=
            ((hr_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).sub
              (by simpa using (hasDerivAt_pow 3 s).const_mul (|r₃ 0| / 12))
          rw [hd.deriv]; linarith [hr₁_ge s ⟨hs.1.le, hs.2.le⟩]
        have hstep := hm3 ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
        dsimp only at hstep; rw [hr0] at hstep
        calc (|r₃ 0| / 12) * u ^ 3 ≤ r u := by linarith
          _ ≤ |r u| := le_abs_self _
    have h4 := hr_bound u hu_ε₀
    rw [abs_of_pos hu_pos] at h4
    have hu_b : u ≤ |r₃ 0| / (16 * (C + 1)) := min_le_right _ _
    have hmul : u * (16 * (C + 1)) ≤ |r₃ 0| := (le_div_iff₀ (by positivity)).mp hu_b
    have hu_cube_pos : 0 < u ^ 3 := pow_pos hu_pos 3
    have hC_pos : 0 ≤ C := by
      have := hr_bound u hu_ε₀; rw [abs_of_pos hu_pos] at this
      have : 0 ≤ |r u| := abs_nonneg _
      have : 0 < u ^ 4 := pow_pos hu_pos 4
      nlinarith
    have hcu : C * u ≤ |r₃ 0| / 16 := by nlinarith
    have hcu4 : C * u ^ 4 ≤ (|r₃ 0| / 16) * u ^ 3 := by
      calc C * u ^ 4 = (C * u) * u ^ 3 := by ring
        _ ≤ (|r₃ 0| / 16) * u ^ 3 := mul_le_mul_of_nonneg_right hcu hu_cube_pos.le
    nlinarith
  obtain ⟨M₄, hM₄⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_abs.comp (hr₃_smooth.continuous_deriv (by simp))).continuousOn
  let B₄ : ℝ := max M₄ 0
  have hB₄ : 0 ≤ B₄ := le_max_right _ _
  have hr₃_bound : ∀ u ∈ Icc 0 ε₀, |r₃ u| ≤ B₄ * u := by
    intro u hu
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := r₃) (f' := r₄)
      (fun w _ ↦
        ((hr₃_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt)
      (fun w hw ↦ by
        rw [Real.norm_eq_abs]
        have hb := hM₄ w ⟨by linarith [hw.1], hw.2.trans hu.2⟩
        dsimp only [Function.comp_apply] at hb; rw [Real.norm_eq_abs, abs_abs] at hb
        exact hb.trans (le_max_left M₄ 0))
      (convex_Icc 0 u) (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
    rw [hr₃0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hmv
    exact hmv
  have hr₂_bound : ∀ u ∈ Icc 0 ε₀, |r₂ u| ≤ B₄ * u ^ 2 := by
    intro u hu
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := r₂) (f' := r₃)
      (fun w _ ↦
        ((hr₂_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt)
      (fun w hw ↦ by
        rw [Real.norm_eq_abs]
        exact (hr₃_bound w ⟨hw.1, hw.2.trans hu.2⟩).trans
          (mul_le_mul_of_nonneg_left hw.2 hB₄))
      (convex_Icc 0 u) (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
    rw [hr₂0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hmv
    calc |r₂ u| ≤ B₄ * u * u := hmv
      _ = B₄ * u ^ 2 := by ring
  have hr₁_bound : ∀ u ∈ Icc 0 ε₀, |r₁ u| ≤ B₄ * u ^ 3 := by
    intro u hu
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := r₁) (f' := r₂)
      (fun w _ ↦
        ((hr₁_smooth.differentiable (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt)
      (fun w hw ↦ by
        rw [Real.norm_eq_abs]
        exact (hr₂_bound w ⟨hw.1, hw.2.trans hu.2⟩).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 2) hB₄))
      (convex_Icc 0 u) (left_mem_Icc.mpr hu.1) (right_mem_Icc.mpr hu.1)
    rw [hr₁0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hmv
    calc |r₁ u| ≤ B₄ * u ^ 2 * u := hmv
      _ = B₄ * u ^ 3 := by ring
  let ε₁ : ℝ := min ε₀ (Real.sqrt (a / (B₄ + 1)))
  have hε₁ : 0 < ε₁ := lt_min hε₀ (Real.sqrt_pos.mpr (by positivity))
  refine ⟨ε₁, hε₁, ?_, fun u hu ↦ ⟨(hloc u (hu.trans (min_le_left _ _))).1,
    (hloc u (hu.trans (min_le_left _ _))).2.2.1⟩⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 ε₁) hf.1.continuous.continuousOn (fun u hu ↦ ?_)
  rw [interior_Icc] at hu
  have hu0 : 0 < u := hu.1
  have hu_ε₀ : u ∈ Icc 0 ε₀ := ⟨hu0.le, hu.2.le.trans (min_le_left _ _)⟩
  have hderiv_f : deriv f u = r₁ u - 2 * a * u := by
    have hd1 : HasDerivAt r (r₁ u) u :=
      (hr_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun z : ℝ ↦ a * z ^ 2) (a * (2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_mul a
    have hd_sub : HasDerivAt (fun z : ℝ ↦ r z - a * z ^ 2) (r₁ u - a * (2 * u)) u := hd1.sub hd2
    have hfun : (fun z : ℝ ↦ r z - a * z ^ 2) = f := by ext z; dsimp [r]; ring
    rw [hfun] at hd_sub
    rw [hd_sub.deriv]; ring
  rw [hderiv_f]
  have hr₁_hi := (abs_le.mp (hr₁_bound u hu_ε₀)).2
  have hu_sq_b : u ^ 2 ≤ a / (B₄ + 1) := by
    have h1 : u ≤ Real.sqrt (a / (B₄ + 1)) := hu.2.le.trans (min_le_right _ _)
    calc u ^ 2 ≤ (Real.sqrt (a / (B₄ + 1))) ^ 2 := by gcongr
      _ = a / (B₄ + 1) := Real.sq_sqrt (by positivity)
  have hmul : u ^ 2 * (B₄ + 1) ≤ a := (le_div_iff₀ (by positivity)).mp hu_sq_b
  have hB₄_u2 : B₄ * u ^ 2 ≤ a := by nlinarith [sq_nonneg u]
  have hB₄_u3 : B₄ * u ^ 3 ≤ a * u := by
    calc B₄ * u ^ 3 = (B₄ * u ^ 2) * u := by ring
      _ ≤ a * u := mul_le_mul_of_nonneg_right hB₄_u2 hu0.le
  nlinarith [mul_pos ha hu0]

/-- Strict monotonicity of the conservative half-oscillation time `y ↦ τ̂(y, 0)` on `(0, δ]`. -/
theorem halfOscillationTime_conservative_strictMono {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, StrictMonoOn (fun y ↦ halfOscillationTime f y 0) (Ioc 0 δ) := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨ε₁, hε₁, hf_anti, _⟩ := exists_softening_strictAntiOn_nonneg hf
  obtain ⟨δ_stab, hδ_stab, hδ_stab_le, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_int, hδ_int, hint⟩ := halfOscillationTime_eq_integral hf le_rfl zero_lt_one
  let δ : ℝ := min (min δ_stab δ_int) (min (ε₀ / 2) (ε₁ / 2))
  have hδ : 0 < δ := lt_min (lt_min hδ_stab hδ_int) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, fun y₁ hy₁ y₂ hy₂ hy_lt ↦ ?_⟩
  have hy₁_int : y₁ ≤ δ_int := hy₁.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hy₂_int : y₂ ≤ δ_int := hy₂.2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hy₁_stab : |y₁| ≤ δ_stab := by
    rw [abs_of_pos hy₁.1]; exact hy₁.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy₂_stab : |y₂| ≤ δ_stab := by
    rw [abs_of_pos hy₂.1]; exact hy₂.2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hy₁_ε₀ : |y₁| ≤ ε₀ := hy₁_stab.trans hδ_stab_le
  have hy₂_ε₀ : |y₂| ≤ ε₀ := hy₂_stab.trans hδ_stab_le
  have hy₂_ε₁ : y₂ ≤ ε₁ :=
    hy₂.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
  obtain ⟨r₁, hr₁_cont, hr₁_prop, hint₁⟩ := hint y₁ hy₁.1 hy₁_int
  obtain ⟨r₂, hr₂_cont, hr₂_prop, hint₂⟩ := hint y₂ hy₂.1 hy₂_int
  obtain ⟨hx0_1, hv0_1, hsol_1, hbound_1⟩ := hstab y₁ hy₁_stab 0 le_rfl
  obtain ⟨hx0_2, hv0_2, hsol_2, hbound_2⟩ := hstab y₂ hy₂_stab 0 le_rfl
  have hcont_g : Continuous (fun u : ℝ ↦ u * (1 + f u)) :=
    continuous_id.mul (continuous_const.add hf.1.continuous)
  have hE_lt : ∫ u in (0 : ℝ)..y₁, u * (1 + f u) < ∫ u in (0 : ℝ)..y₂, u * (1 + f u) := by
    have hsplit : ∫ u in (0 : ℝ)..y₂, u * (1 + f u) =
        (∫ u in (0 : ℝ)..y₁, u * (1 + f u)) + ∫ u in y₁..y₂, u * (1 + f u) :=
      (integral_add_adjacent_intervals (hcont_g.intervalIntegrable 0 y₁)
        (hcont_g.intervalIntegrable y₁ y₂)).symm
    have htail : 0 < ∫ u in y₁..y₂, u * (1 + f u) := by
      refine integral_pos hy_lt hcont_g.continuousOn (fun u hu ↦ ?_)
        ⟨y₁, left_mem_Icc.mpr hy_lt.le,
          mul_pos hy₁.1 (hloc y₁ hy₁_ε₀).2.2.1⟩
      have hu_ε : |u| ≤ ε₀ := by
        rw [abs_of_pos (hy₁.1.trans hu.1)]
        exact hu.2.trans (hy₂.2.trans ((min_le_right _ _).trans
          ((min_le_left _ _).trans (by linarith))))
      exact (mul_pos (hy₁.1.trans hu.1) (hloc u hu_ε).2.2.1).le
    linarith
  -- Compare `r₁ θ < r₂ θ` pointwise on `[π/2, 3π/2]` via strict monotonicity of energy in `r`
  have hr_lt : ∀ θ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), r₁ θ < r₂ θ := by
    intro θ hθ
    by_contra hge; push Not at hge
    obtain ⟨_, _, _, _, t₁, ht₁_mem, hx₁_eq, hv₁_eq⟩ := hr₁_prop θ hθ
    obtain ⟨_, _, _, _, t₂, ht₂_mem, hx₂_eq, hv₂_eq⟩ := hr₂_prop θ hθ
    have hE1 := energy_eq_initial_of_nonneg hf.1.continuous hsol_1 ht₁_mem.1
    have hE2 := energy_eq_initial_of_nonneg hf.1.continuous hsol_2 ht₂_mem.1
    simp only [pendulumEnergy_def] at hE1 hE2
    rw [hx0_1, hv0_1, hx₁_eq, hv₁_eq] at hE1
    rw [hx0_2, hv0_2, hx₂_eq, hv₂_eq] at hE2
    have hsin_cos : ∀ r : ℝ, (r * Real.cos θ) ^ 2 / 2 = r ^ 2 * Real.cos θ ^ 2 / 2 :=
      fun _ ↦ by ring
    rw [hsin_cos] at hE1 hE2
    let hE_r : ℝ → ℝ := fun r ↦
      r ^ 2 * Real.cos θ ^ 2 / 2 + ∫ u in (0 : ℝ)..(r * Real.sin θ), u * (1 + f u)
    have hd_all : ∀ r : ℝ, HasDerivAt hE_r
        (r * Real.cos θ ^ 2 +
          (r * Real.sin θ) * (1 + f (r * Real.sin θ)) * (1 * Real.sin θ)) r := by
      intro r
      have hV : HasDerivAt (fun z : ℝ ↦ ∫ u in (0 : ℝ)..z, u * (1 + f u))
          ((r * Real.sin θ) * (1 + f (r * Real.sin θ))) (r * Real.sin θ) :=
        integral_hasDerivAt_right (hcont_g.intervalIntegrable 0 _)
          (hcont_g.stronglyMeasurableAtFilter _ _) hcont_g.continuousAt
      have hlin : HasDerivAt (fun z : ℝ ↦ z * Real.sin θ) (1 * Real.sin θ) r :=
        (hasDerivAt_id r).mul_const (Real.sin θ)
      have hd1 : HasDerivAt (fun z : ℝ ↦ z ^ 2 * Real.cos θ ^ 2 / 2)
          (r * Real.cos θ ^ 2) r := by
        convert ((hasDerivAt_pow 2 r).mul_const (Real.cos θ ^ 2)).div_const 2 using 1
        ring
      have hcomp : HasDerivAt
          ((fun z : ℝ ↦ ∫ u in (0 : ℝ)..z, u * (1 + f u)) ∘ (fun z : ℝ ↦ z * Real.sin θ))
          (((r * Real.sin θ) * (1 + f (r * Real.sin θ))) * (1 * Real.sin θ)) r :=
        hV.comp r hlin
      exact hd1.add hcomp
    have hhE_mono : StrictMonoOn hE_r (Icc 0 ε₀) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 ε₀)
        (fun r _ ↦ (hd_all r).continuousAt.continuousWithinAt) (fun r hr ↦ ?_)
      rw [interior_Icc] at hr
      rw [(hd_all r).deriv]
      have hr_abs : |r * Real.sin θ| ≤ ε₀ := by
        rw [abs_mul, abs_of_pos hr.1]
        calc r * |Real.sin θ| ≤ ε₀ * 1 := mul_le_mul hr.2.le (Real.abs_sin_le_one _)
              (abs_nonneg _) hε₀.le
          _ = ε₀ := mul_one ε₀
      have h1f := (hloc _ hr_abs).2.2.1
      have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      have hrew : r * Real.cos θ ^ 2 +
          (r * Real.sin θ) * (1 + f (r * Real.sin θ)) * (1 * Real.sin θ) =
          r * (Real.cos θ ^ 2 + Real.sin θ ^ 2 * (1 + f (r * Real.sin θ))) := by ring
      rw [hrew]
      refine mul_pos hr.1 ?_
      have hsin_nn : 0 ≤ Real.sin θ ^ 2 * (1 + f (r * Real.sin θ)) :=
        mul_nonneg (sq_nonneg _) h1f.le
      by_cases hs0 : Real.sin θ = 0
      · rw [hs0] at hcs ⊢; norm_num at hcs ⊢; rcases hcs with h | h <;> rw [h] <;> norm_num
      · have hpos : 0 < Real.sin θ ^ 2 * (1 + f (r * Real.sin θ)) :=
          mul_pos (sq_pos_of_ne_zero hs0) h1f
        linarith [sq_nonneg (Real.cos θ)]
    have hr₂_pos : 0 < r₂ θ := (hr₂_prop θ hθ).1
    have hr₁_le_ε₀ : r₁ θ ≤ ε₀ := by
      have h1 := (hr₁_prop θ hθ).2.1
      have hy₁_small : y₁ ≤ ε₀ / 2 :=
        hy₁.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hy₁_sq : y₁ ^ 2 ≤ (ε₀ / 2) ^ 2 := by
        have h0 : 0 ≤ y₁ := hy₁.1.le
        gcongr
      have hsq : r₁ θ ^ 2 ≤ ε₀ ^ 2 := by nlinarith [sq_nonneg y₁, sq_nonneg ε₀]
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_pos (hr₁_prop θ hθ).1, abs_of_pos hε₀] at habs
    have hE_comp : hE_r (r₂ θ) ≤ hE_r (r₁ θ) :=
      hhE_mono.monotoneOn ⟨hr₂_pos.le, hge.trans hr₁_le_ε₀⟩
        ⟨(hr₁_prop θ hθ).1.le, hr₁_le_ε₀⟩ hge
    dsimp [hE_r] at hE_comp
    linarith
  have hr₂_le_ε₀ : ∀ θ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), r₂ θ ≤ ε₀ := by
    intro θ hθI
    have hsq := (hr₂_prop θ hθI).2.1
    have hy₂_small : y₂ ≤ ε₀ / 2 :=
      hy₂.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hy₂_sq : y₂ ^ 2 ≤ (ε₀ / 2) ^ 2 := by
      have h0 : 0 ≤ y₂ := hy₂.1.le
      gcongr
    have hsq' : r₂ θ ^ 2 ≤ ε₀ ^ 2 := by nlinarith [sq_nonneg y₂, sq_nonneg ε₀]
    have habs := sq_le_sq.mp hsq'
    rwa [abs_of_pos (hr₂_prop θ hθI).1, abs_of_pos hε₀] at habs
  have hr₂_le_ε₁ : ∀ θ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), r₂ θ ≤ ε₁ := by
    intro θ hθI
    have hsq := (hr₂_prop θ hθI).2.1
    have hy₂_small : y₂ ≤ ε₁ / 2 :=
      hy₂.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hy₂_sq : y₂ ^ 2 ≤ (ε₁ / 2) ^ 2 := by
      have h0 : 0 ≤ y₂ := hy₂.1.le
      gcongr
    have hsq' : r₂ θ ^ 2 ≤ ε₁ ^ 2 := by nlinarith [sq_nonneg y₂, sq_nonneg ε₁]
    have habs := sq_le_sq.mp hsq'
    rwa [abs_of_pos (hr₂_prop θ hθI).1, abs_of_pos hε₁] at habs
  -- Pointwise comparison of `1 / polarThetaRHS` on `[π/2, 3π/2]`
  dsimp only
  rw [hint₁, hint₂]
  have hle_int : ∀ θ ∈ Ioc (Real.pi / 2) (3 * Real.pi / 2),
      1 / polarThetaRHS f 0 θ (r₁ θ * Real.sin θ) ≤
      1 / polarThetaRHS f 0 θ (r₂ θ * Real.sin θ) := by
    intro θ hθ
    have hθI : θ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := ⟨hθ.1.le, hθ.2⟩
    have hden2 := (hr₂_prop θ hθI).2.2.1
    refine one_div_le_one_div_of_le hden2 ?_
    simp only [polarThetaRHS_def]
    have hsin_sq : 0 ≤ Real.sin θ ^ 2 := sq_nonneg _
    by_cases hsin0 : Real.sin θ = 0
    · simp [hsin0]
    · have habs_lt : |r₁ θ * Real.sin θ| < |r₂ θ * Real.sin θ| := by
        rw [abs_mul, abs_mul, abs_of_pos (hr₁_prop θ hθI).1, abs_of_pos (hr₂_prop θ hθI).1]
        exact mul_lt_mul_of_pos_right (hr_lt θ hθI) (abs_pos.mpr hsin0)
      have habs₂_le : |r₂ θ * Real.sin θ| ≤ ε₁ := by
        rw [abs_mul, abs_of_pos (hr₂_prop θ hθI).1]
        calc r₂ θ * |Real.sin θ| ≤ ε₁ * 1 :=
              mul_le_mul (hr₂_le_ε₁ θ hθI) (Real.abs_sin_le_one _) (abs_nonneg _) hε₁.le
          _ = ε₁ := mul_one ε₁
      have habs₂_ε₀ : |r₂ θ * Real.sin θ| ≤ ε₀ := by
        rw [abs_mul, abs_of_pos (hr₂_prop θ hθI).1]
        calc r₂ θ * |Real.sin θ| ≤ ε₀ * 1 :=
              mul_le_mul (hr₂_le_ε₀ θ hθI) (Real.abs_sin_le_one _) (abs_nonneg _) hε₀.le
          _ = ε₀ := mul_one ε₀
      have hf_lt : f (r₂ θ * Real.sin θ) < f (r₁ θ * Real.sin θ) := by
        have heq1 : f (r₁ θ * Real.sin θ) = f |r₁ θ * Real.sin θ| := by
          rcases lt_or_ge (r₁ θ * Real.sin θ) 0 with hn | hp
          · rw [abs_of_neg hn, (hloc _ (habs_lt.le.trans habs₂_ε₀)).1]
          · rw [abs_of_nonneg hp]
        have heq2 : f (r₂ θ * Real.sin θ) = f |r₂ θ * Real.sin θ| := by
          rcases lt_or_ge (r₂ θ * Real.sin θ) 0 with hn | hp
          · rw [abs_of_neg hn, (hloc _ habs₂_ε₀).1]
          · rw [abs_of_nonneg hp]
        rw [heq1, heq2]
        exact hf_anti ⟨abs_nonneg _, habs_lt.le.trans habs₂_le⟩ ⟨abs_nonneg _, habs₂_le⟩ habs_lt
      nlinarith
  have h34_mem : 3 * Real.pi / 4 ∈ Ioc (Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h34_Icc : 3 * Real.pi / 4 ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨h34_mem.1.le, h34_mem.2⟩
  have hlt_34 :
      1 / polarThetaRHS f 0 (3 * Real.pi / 4)
        (r₁ (3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4)) <
      1 / polarThetaRHS f 0 (3 * Real.pi / 4)
        (r₂ (3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4)) := by
    have hden2 := (hr₂_prop _ h34_Icc).2.2.1
    refine one_div_lt_one_div_of_lt hden2 ?_
    simp only [polarThetaRHS_def]
    have hsin34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
    rw [hsin34]
    have hsin_pos : 0 < Real.sqrt 2 / 2 := by positivity
    have habs_lt : |r₁ (3 * Real.pi / 4) * (Real.sqrt 2 / 2)| <
        |r₂ (3 * Real.pi / 4) * (Real.sqrt 2 / 2)| := by
      rw [abs_of_pos (mul_pos (hr₁_prop _ h34_Icc).1 hsin_pos),
        abs_of_pos (mul_pos (hr₂_prop _ h34_Icc).1 hsin_pos)]
      exact mul_lt_mul_of_pos_right (hr_lt _ h34_Icc) hsin_pos
    have habs₂_le : |r₂ (3 * Real.pi / 4) * (Real.sqrt 2 / 2)| ≤ ε₁ := by
      rw [abs_of_pos (mul_pos (hr₂_prop _ h34_Icc).1 hsin_pos)]
      have hsq_half : Real.sqrt 2 / 2 ≤ 1 := by
        have h := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
        have h4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      calc r₂ (3 * Real.pi / 4) * (Real.sqrt 2 / 2) ≤ ε₁ * 1 :=
            mul_le_mul (hr₂_le_ε₁ _ h34_Icc) hsq_half hsin_pos.le hε₁.le
        _ = ε₁ := mul_one ε₁
    have hf_lt : f (r₂ (3 * Real.pi / 4) * (Real.sqrt 2 / 2)) <
        f (r₁ (3 * Real.pi / 4) * (Real.sqrt 2 / 2)) := by
      have hp1 : 0 ≤ r₁ (3 * Real.pi / 4) * (Real.sqrt 2 / 2) :=
        mul_nonneg (hr₁_prop _ h34_Icc).1.le hsin_pos.le
      have hp2 : 0 ≤ r₂ (3 * Real.pi / 4) * (Real.sqrt 2 / 2) :=
        mul_nonneg (hr₂_prop _ h34_Icc).1.le hsin_pos.le
      rw [abs_of_nonneg hp1] at habs_lt
      rw [abs_of_nonneg hp2] at habs_lt habs₂_le
      exact hf_anti ⟨hp1, habs_lt.le.trans habs₂_le⟩ ⟨hp2, habs₂_le⟩ habs_lt
    have hsq_pos : 0 < (Real.sqrt 2 / 2) ^ 2 := sq_pos_of_pos hsin_pos
    nlinarith
  have hc1 : ContinuousOn (fun θ ↦ 1 / polarThetaRHS f 0 θ (r₁ θ * Real.sin θ))
      (Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun θ hθ ↦ (hr₁_prop θ hθ).2.2.1.ne')
    have h1 := hf.1.continuous
    simp only [polarThetaRHS_def]
    exact (continuousOn_const.add (continuousOn_const.mul
      (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul continuousOn_id)))).add
      (((Real.continuous_sin.pow 2).continuousOn).mul
        (h1.comp_continuousOn (hr₁_cont.continuousOn.mul Real.continuous_sin.continuousOn)))
  have hc2 : ContinuousOn (fun θ ↦ 1 / polarThetaRHS f 0 θ (r₂ θ * Real.sin θ))
      (Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun θ hθ ↦ (hr₂_prop θ hθ).2.2.1.ne')
    have h1 := hf.1.continuous
    simp only [polarThetaRHS_def]
    exact (continuousOn_const.add (continuousOn_const.mul
      (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul continuousOn_id)))).add
      (((Real.continuous_sin.pow 2).continuousOn).mul
        (h1.comp_continuousOn (hr₂_cont.continuousOn.mul Real.continuous_sin.continuousOn)))
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith [Real.pi_pos]) hc1 hc2 hle_int ⟨3 * Real.pi / 4, h34_Icc, hlt_34⟩


end

end Papers.arxiv_2101_09400

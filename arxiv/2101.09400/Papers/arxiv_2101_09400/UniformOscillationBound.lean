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
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2101_09400.HeavyLiftingAsymptotics

/-!
# Uniform-in-Damping Half-Oscillation Well-Posedness, Lower Bound, and Divergence

This module formalizes the uniform-in-`α` half-oscillation well-posedness, lower bound
(`main.tex` line 207), and divergence as `α → 1⁻` (`thm:main`, `main.tex` line 315) for the
damped nonlinear pendulum $\ddot{x} + 2\alpha \dot{x} + x(1 + f(x)) = 0$ from
Jaime Arango, *Oscillation time and damping coefficients in a nonlinear pendulum*
(`arXiv:2101.09400v2`):

* `exists_uniform_halfOscillationTime_and_lower_bound`: for fixed `0 < x₀ ≤ δ` (with `δ`
  independent of `α ∈ [0, 1)`), `τ̂(x₀, α)` is well-defined, unique, satisfies
  `0 < x̂₀ ≤ x₀` (`x̂₀ < x₀` for `α > 0`), and `τ̂(x₀, α) > π / √(1 - α ^ 2)`.
* `oscillationTime_uniform_lower_bound`: `τ(x₀, α) > 2π / √(1 - α ^ 2)` uniformly for all
  `α ∈ [0, 1)`.
* `oscillationTime_uniform_eq_add`: uniform dynamical decomposition
  `τ(x₀, α) = τ̂(x₀, α) + τ̂(x̂₀, α)` and `IsOscillationTime f x₀ α τ` on `(0, δ] × [0, 1)`.
* `tendsto_oscillationTime_atTop`: `lim_{α → 1⁻} τ(x₀, α) = ∞`.
-/

namespace Papers.arxiv_2101_09400

@[expose] public section

open Set Real MeasureTheory intervalIntegral Filter
open scoped Topology NNReal

/-! ### 1. Uniform-in-`α` Half-Oscillation Well-Posedness and Lower Bound -/

/-- No-downcrossing lemma: if `θ` is differentiable on `[a, b]` with `c ≤ θ a` and `θ' s > 0`
whenever `θ s = c`, then `c ≤ θ t` for all `t ∈ [a, b]`. -/
private lemma no_downcrossing_of_deriv_pos {θ θ' : ℝ → ℝ} {a b c : ℝ}
    (hd : ∀ s ∈ Icc a b, HasDerivAt θ (θ' s) s)
    (ha : c ≤ θ a) (hpos : ∀ s ∈ Icc a b, θ s = c → 0 < θ' s) :
    ∀ t ∈ Icc a b, c ≤ θ t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hat : a ≤ t := ht.1
  have hθ_cont : ContinuousOn θ (Icc a t) :=
    fun s hs ↦ (hd s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
  have hmem : c ∈ Icc (θ t) (θ a) := ⟨hlt.le, ha⟩
  obtain ⟨s₀, hs₀_mem, hθ_s₀⟩ := intermediate_value_Icc' hat hθ_cont hmem
  let S : Set ℝ := Icc a t ∩ {s | θ s = c}
  have hS_ne : S.Nonempty := ⟨s₀, hs₀_mem, hθ_s₀⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let θ_ext : ℝ → ℝ := fun s ↦ θ (max a (min t s))
  have hθ_ext_cont : Continuous θ_ext :=
    hθ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun s ↦ ⟨le_max_left _ _, max_le hat (min_le_left _ _)⟩)
  have hS_eq : S = Icc a t ∩ {s | θ_ext s = c} := by
    ext s; simp only [S, mem_inter_iff, mem_ofPred_eq, θ_ext]
    refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    · rw [min_eq_right h.1.2, max_eq_right h.1.1]; exact h.2
    · rw [min_eq_right h.1.2, max_eq_right h.1.1] at h; exact h.2
  have hS_closed : IsClosed S := by
    rw [hS_eq]; exact isClosed_Icc.inter (isClosed_eq hθ_ext_cont continuous_const)
  let s₁ : ℝ := sSup S
  have hs₁_mem : s₁ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₁_lt_t : s₁ < t := by
    rcases eq_or_lt_of_le hs₁_mem.1.2 with heq | hlt'
    · have hθs₁ : θ s₁ = c := hs₁_mem.2
      rw [heq] at hθs₁; linarith
    · exact hlt'
  have hθ_lt_on : ∀ u ∈ Ioo s₁ t, θ u < c := by
    intro u hu
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have hu_S : u ∈ S := ⟨⟨hs₁_mem.1.1.trans hu.1.le, hu.2.le⟩, heq.symm⟩
      linarith [le_csSup hS_bdd hu_S, hu.1]
    · obtain ⟨u', hu'_mem, hθ_u'⟩ := intermediate_value_Icc' hu.2.le
        (hθ_cont.mono (Icc_subset_Icc_left (hs₁_mem.1.1.trans hu.1.le))) ⟨hlt.le, hgt.le⟩
      have hu'_S : u' ∈ S :=
        ⟨⟨(hs₁_mem.1.1.trans hu.1.le).trans hu'_mem.1, hu'_mem.2⟩, hθ_u'⟩
      linarith [le_csSup hS_bdd hu'_S, hu.1, hu'_mem.1]
  have hd_s₁ : HasDerivAt θ (θ' s₁) s₁ := hd s₁ ⟨hs₁_mem.1.1, hs₁_mem.1.2.trans ht.2⟩
  have hlim : Tendsto (fun u ↦ (θ u - θ s₁) / (u - s₁)) (nhdsWithin s₁ (Ioi s₁)) (nhds (θ' s₁)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd_s₁).mono_left
      (nhdsWithin_mono s₁ (fun _ h ↦ ne_of_gt h)) |>.congr fun u ↦ by simp [slope_def_field]
  have hnonpos : θ' s₁ ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT hs₁_lt_t] with u hu
    have hθs₁ : θ s₁ = c := hs₁_mem.2
    have hnum : θ u - θ s₁ ≤ 0 := by linarith [hθ_lt_on u hu]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sub_pos.mpr hu.1).le
  linarith [hpos s₁ ⟨hs₁_mem.1.1, hs₁_mem.1.2.trans ht.2⟩ hs₁_mem.2]

private lemma even_potential_even_bound {f : ℝ → ℝ} {y ε₀ : ℝ}
    (hy0 : 0 ≤ y) (hyε : y ≤ ε₀) (heven : ∀ u : ℝ, |u| ≤ ε₀ → f (-u) = f u) :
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

private lemma polar_angle_reaches_three_pi_div_two_no_early_drop
    {f : ℝ → ℝ} {a ε₀ C x₀ α T₁ T_bound : ℝ} {r θ : ℝ → ℝ}
    (hf : HasSofteningRestoringForce f a) (hC : 0 ≤ C)
    (hloc : ∀ u : ℝ, |u| ≤ ε₀ → f (-u) = f u ∧ |f u| ≤ 1 / 2 ∧
      0 < 1 + f u ∧ |f u + a * u ^ 2| ≤ C * |u| ^ 4)
    (hx₀_sq : x₀ ^ 2 ≤ min 1 a / (48 * (a + C + 1)))
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hsol_xv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
      (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t)
    (hstab_xv : ∀ t ≥ 0, |pendulumX f x₀ α t| < ε₀ ∧ |pendulumV f x₀ α t| < ε₀)
    (hE0_le : pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) ≤ 3 * x₀ ^ 2 / 4)
    (hT₁_def : T₁ = 24 + 3 * (3 * x₀ ^ 2 / 4) / (2 * α * ((1 - α) / (8 * (a + C + 1)))) + 1)
    (hT_bound_def : T_bound = T₁ + 12 + 2 * Real.pi / (1 - α))
    (hθ0 : θ 0 = Real.pi / 2)
    (hrt : ∀ t ∈ Icc 0 T_bound, 0 < r t ∧
      pendulumX f x₀ α t = r t * Real.sin (θ t) ∧
      pendulumV f x₀ α t = r t * Real.cos (θ t) ∧
      HasDerivAt θ (polarThetaRHS f α (θ t) (pendulumX f x₀ α t)) t)
    (hθ_ge_pi2 : ∀ t ∈ Icc 0 T_bound, Real.pi / 2 ≤ θ t)
    (hθ_rate_edge : ∀ s ∈ Icc 0 T_bound,
      θ s ∈ Icc (Real.pi / 2) (2 * Real.pi / 3) ∪ Icc (4 * Real.pi / 3) (3 * Real.pi / 2) →
      1 / 16 ≤ polarThetaRHS f α (θ s) (pendulumX f x₀ α s))
    (hex_E : ∀ t₁ ∈ Icc 0 T₁,
      (1 - α) / (8 * (a + C + 1)) < pendulumEnergy f (pendulumX f x₀ α t₁) (pendulumV f x₀ α t₁)) :
    3 * Real.pi / 2 ≤ θ T_bound := by
  by_contra hlt_T
  push Not at hlt_T
  have ha : 0 < a := hf.a_pos
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hx_hd : ∀ t ≥ 0, HasDerivAt (pendulumX f x₀ α) (pendulumV f x₀ α t) t :=
    fun t ht ↦ (hsol_xv t ht).fst
  have hv_hd : ∀ t ≥ 0, HasDerivAt (pendulumV f x₀ α)
      (-2 * α * pendulumV f x₀ α t - pendulumX f x₀ α t * (1 + f (pendulumX f x₀ α t))) t :=
    fun t ht ↦ (hsol_xv t ht).snd
  let E_target : ℝ := (1 - α) / (8 * (a + C + 1))
  have hE_target : 0 < E_target := by positivity
  have hT₁_gt : 24 < T₁ := by
    rw [hT₁_def]; linarith [show 0 ≤ 3 * (3 * x₀ ^ 2 / 4) / (2 * α * E_target) by positivity]
  have hT₁_sub : 3 * (3 * x₀ ^ 2 / 4) / (2 * α * E_target) + 1 ≤ T₁ - 12 := by
    rw [hT₁_def]; linarith
  have hT₁_le_Tb : T₁ ≤ T_bound := by
    rw [hT_bound_def]; linarith [show 0 < 2 * Real.pi / (1 - α) by positivity]
  have h12_T : (12 : ℝ) ≤ T_bound := by linarith
  have hθ_12 : 2 * Real.pi / 3 ≤ θ 12 := by
    by_contra hlt_12
    push Not at hlt_12
    have hle_on12 : ∀ s ∈ Icc (0 : ℝ) 12, θ s ≤ 2 * Real.pi / 3 := by
      intro s hs
      by_contra hgt_s
      push Not at hgt_s
      have hdown := no_downcrossing_of_deriv_pos
        (fun u hu ↦ (hrt u ⟨hs.1.trans hu.1, hu.2.trans h12_T⟩).2.2.2) hgt_s.le
        (fun u hu hθu ↦ by
          linarith [hθ_rate_edge u ⟨hs.1.trans hu.1, hu.2.trans h12_T⟩
            (Or.inl ⟨hθ_ge_pi2 u ⟨hs.1.trans hu.1, hu.2.trans h12_T⟩, hθu.le⟩)])
      linarith [hdown 12 ⟨hs.2, le_rfl⟩]
    have hmono12 : MonotoneOn (θ - fun s ↦ (1 / 16 : ℝ) * s) (Icc 0 12) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 12)
        (fun s hs ↦ ((hrt s ⟨hs.1, hs.2.trans h12_T⟩).2.2.2.continuousAt.sub
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hrt s ⟨hs.1.le, hs.2.le.trans h12_T⟩).2.2.2.sub
            ((hasDerivAt_id s).const_mul (1 / 16 : ℝ))).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hs12 : s ∈ Icc (0 : ℝ) 12 := ⟨hs.1.le, hs.2.le⟩
      have hd : HasDerivAt (θ - fun u ↦ (1 / 16 : ℝ) * u)
          (polarThetaRHS f α (θ s) (pendulumX f x₀ α s) - (1 / 16 : ℝ) * 1) s :=
        (hrt s ⟨hs.1.le, hs.2.le.trans h12_T⟩).2.2.2.sub
          ((hasDerivAt_id s).const_mul (1 / 16 : ℝ))
      rw [hd.deriv]
      have hr := hθ_rate_edge s ⟨hs.1.le, hs.2.le.trans h12_T⟩
        (Or.inl ⟨hθ_ge_pi2 s ⟨hs.1.le, hs.2.le.trans h12_T⟩, hle_on12 s hs12⟩)
      linarith
    have h012 := hmono12 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) ≤ 12)
    change θ 0 - (1 / 16 : ℝ) * 0 ≤ θ 12 - (1 / 16 : ℝ) * 12 at h012
    rw [hθ0] at h012
    linarith [Real.pi_lt_four]
  have hθ_mid : ∀ s ∈ Icc 12 T₁, θ s ∈ Icc (2 * Real.pi / 3) (4 * Real.pi / 3) := by
    intro s hs
    have hs_T : s ≤ T_bound := hs.2.trans hT₁_le_Tb
    refine ⟨?_, ?_⟩
    · exact no_downcrossing_of_deriv_pos
        (fun u hu ↦ (hrt u ⟨by linarith [hu.1], hu.2.trans hs_T⟩).2.2.2) hθ_12
        (fun u hu hθu ↦ by
          linarith [hθ_rate_edge u ⟨by linarith [hu.1], hu.2.trans hs_T⟩
            (Or.inl ⟨hθ_ge_pi2 u ⟨by linarith [hu.1], hu.2.trans hs_T⟩, hθu.le⟩)])
        s ⟨hs.1, le_rfl⟩
    · by_contra hgt_43
      push Not at hgt_43
      have hs_le_T : s + 12 ≤ T_bound := by
        rw [hT_bound_def]; linarith [hs.2, show 0 < 2 * Real.pi / (1 - α) by positivity]
      have hge_43 : ∀ u ∈ Icc s (s + 12), 4 * Real.pi / 3 ≤ θ u :=
        no_downcrossing_of_deriv_pos
          (fun u hu ↦ (hrt u ⟨by linarith [hs.1, hu.1], hu.2.trans hs_le_T⟩).2.2.2)
          hgt_43.le (fun u hu hθu ↦ by
            linarith [hθ_rate_edge u ⟨by linarith [hs.1, hu.1], hu.2.trans hs_le_T⟩
              (Or.inr ⟨hθu.ge, by linarith [Real.pi_pos]⟩)])
      have hle_32 : ∀ u ∈ Icc s (s + 12), θ u ≤ 3 * Real.pi / 2 := by
        intro u hu
        by_contra hgt_32
        push Not at hgt_32
        have hge_32 := no_downcrossing_of_deriv_pos
          (fun w hw ↦ (hrt w ⟨by linarith [hs.1, hu.1, hw.1], hw.2⟩).2.2.2) hgt_32.le
          (fun w hw hθw ↦ by
            linarith [hθ_rate_edge w ⟨by linarith [hs.1, hu.1, hw.1], hw.2⟩
              (Or.inr ⟨by linarith [Real.pi_pos], hθw.le⟩)])
        linarith [hge_32 T_bound ⟨hu.2.trans hs_le_T, le_rfl⟩]
      have hmono_tail : MonotoneOn (θ - fun u ↦ (1 / 16 : ℝ) * u) (Icc s (s + 12)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s (s + 12))
          (fun u hu ↦ ((hrt u ⟨by linarith [hs.1, hu.1], hu.2.trans hs_le_T⟩).2.2.2.continuousAt.sub
            (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
          (fun u hu ↦ by
            rw [interior_Icc] at hu
            exact ((hrt u ⟨by linarith [hs.1, hu.1.le], hu.2.le.trans hs_le_T⟩).2.2.2.sub
              ((hasDerivAt_id u).const_mul (1 / 16 : ℝ))).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ ?_)
        rw [interior_Icc] at hu
        have huI : u ∈ Icc s (s + 12) := ⟨hu.1.le, hu.2.le⟩
        have hd : HasDerivAt (θ - fun w ↦ (1 / 16 : ℝ) * w)
            (polarThetaRHS f α (θ u) (pendulumX f x₀ α u) - (1 / 16 : ℝ) * 1) u :=
          (hrt u ⟨by linarith [hs.1, hu.1.le], hu.2.le.trans hs_le_T⟩).2.2.2.sub
            ((hasDerivAt_id u).const_mul (1 / 16 : ℝ))
        rw [hd.deriv]
        have hr := hθ_rate_edge u ⟨by linarith [hs.1, hu.1.le], hu.2.le.trans hs_le_T⟩
          (Or.inr ⟨hge_43 u huI, hle_32 u huI⟩)
        linarith
      have hstep12 := hmono_tail ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
      change θ s - (1 / 16 : ℝ) * s ≤ θ (s + 12) - (1 / 16 : ℝ) * (s + 12) at hstep12
      have hle_T12 := hle_32 (s + 12) ⟨by linarith, le_rfl⟩
      linarith [Real.pi_lt_four]
  have hv_sq_ge : ∀ s ∈ Icc 12 T₁, (1 / 3 : ℝ) * E_target ≤ pendulumV f x₀ α s ^ 2 := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hs_T : s ≤ T_bound := hs.2.trans hT₁_le_Tb
    have hθs := hθ_mid s hs
    have hcos_le : Real.cos (θ s) ≤ -(1 / 2 : ℝ) := by
      have h_eq : Real.cos (θ s) = -Real.cos (θ s - Real.pi) := by
        have : θ s = (θ s - Real.pi) + Real.pi := by ring
        conv_lhs => rw [this, Real.cos_add_pi]
      rw [h_eq]
      have hsub_abs : |θ s - Real.pi| ≤ Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith [hθs.1, hθs.2]
      have hge_cos : 1 / 2 ≤ Real.cos (θ s - Real.pi) := by
        calc 1 / 2 = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
          _ ≤ Real.cos |θ s - Real.pi| :=
              Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
                (by linarith [Real.pi_pos]) hsub_abs
          _ = Real.cos (θ s - Real.pi) := Real.cos_abs _
      linarith
    have hv_eq := (hrt s ⟨hs0, hs_T⟩).2.2.1
    have hx_eq := (hrt s ⟨hs0, hs_T⟩).2.1
    have hr_nn : 0 ≤ r s := (hrt s ⟨hs0, hs_T⟩).1.le
    have hcos_sq : (1 / 4 : ℝ) ≤ Real.cos (θ s) ^ 2 := by
      have hpos_cos : (1 / 2 : ℝ) ≤ -Real.cos (θ s) := by linarith
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ (-Real.cos (θ s)) * (-Real.cos (θ s)) :=
            mul_self_le_mul_self (by norm_num) hpos_cos
        _ = Real.cos (θ s) ^ 2 := by ring
    have hvr : (1 / 4 : ℝ) * r s ^ 2 ≤ pendulumV f x₀ α s ^ 2 := by
      rw [hv_eq]
      calc (1 / 4 : ℝ) * r s ^ 2 ≤ Real.cos (θ s) ^ 2 * r s ^ 2 :=
            mul_le_mul_of_nonneg_right hcos_sq (sq_nonneg _)
        _ = (r s * Real.cos (θ s)) ^ 2 := by ring
    have hxv_r : pendulumX f x₀ α s ^ 2 + pendulumV f x₀ α s ^ 2 = r s ^ 2 := by
      rw [hx_eq, hv_eq]
      calc (r s * Real.sin (θ s)) ^ 2 + (r s * Real.cos (θ s)) ^ 2
        _ = r s ^ 2 * (Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2) := by ring
        _ = r s ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    have hpot_s := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun z hz ↦ (hloc z hz).2.1) (hstab_xv s hs0).1.le).2
    have hEs_le : pendulumEnergy f (pendulumX f x₀ α s) (pendulumV f x₀ α s) ≤
        (3 / 4 : ℝ) * r s ^ 2 := by
      change pendulumV f x₀ α s ^ 2 / 2 +
        ∫ u in (0 : ℝ)..(pendulumX f x₀ α s), u * (1 + f u) ≤ (3 / 4 : ℝ) * r s ^ 2
      linarith [sq_nonneg (pendulumV f x₀ α s)]
    have hEs_gt : E_target < pendulumEnergy f (pendulumX f x₀ α s) (pendulumV f x₀ α s) :=
      hex_E s ⟨hs0, hs.2⟩
    linarith
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · have hE0 := hex_E 0 ⟨le_rfl, by linarith⟩
    have hx₀_sq1 : x₀ ^ 2 ≤ 1 / (48 * (a + C + 1)) :=
      hx₀_sq.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    have h2 : x₀ ^ 2 * (48 * (a + C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hx₀_sq1
    have h1 : (1 - (0 : ℝ)) / (8 * (a + C + 1)) < 3 * x₀ ^ 2 / 4 := lt_of_lt_of_le hE0 hE0_le
    have h3 : (1 - (0 : ℝ)) < (3 * x₀ ^ 2 / 4) * (8 * (a + C + 1)) :=
      (div_lt_iff₀ (by positivity)).mp h1
    nlinarith [sq_nonneg x₀]
  · have hE_anti : AntitoneOn
        (fun s ↦ pendulumEnergy f (pendulumX f x₀ α s) (pendulumV f x₀ α s) +
          (2 * α * E_target / 3) * s) (Icc 12 T₁) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 12 T₁)
        (fun s hs ↦ ((hasDerivAt_pendulumEnergy hf.1.continuous
          (hx_hd s (by linarith [hs.1])) (hv_hd s (by linarith [hs.1]))).continuousAt.add
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hasDerivAt_pendulumEnergy hf.1.continuous
            (hx_hd s (by linarith [hs.1.le])) (hv_hd s (by linarith [hs.1.le]))).add
            ((hasDerivAt_id s).const_mul (2 * α * E_target / 3))).differentiableAt
              |>.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc 12 T₁ := ⟨hs.1.le, hs.2.le⟩
      have hd : HasDerivAt
          (fun u ↦ pendulumEnergy f (pendulumX f x₀ α u) (pendulumV f x₀ α u) +
            (2 * α * E_target / 3) * u)
          (-2 * α * pendulumV f x₀ α s ^ 2 + (2 * α * E_target / 3) * 1) s :=
        (hasDerivAt_pendulumEnergy hf.1.continuous
          (hx_hd s (by linarith [hs.1.le])) (hv_hd s (by linarith [hs.1.le]))).add
          ((hasDerivAt_id s).const_mul (2 * α * E_target / 3))
      rw [hd.deriv]
      have hv2 := mul_le_mul_of_nonneg_left (hv_sq_ge s hsI) (show 0 ≤ 2 * α by positivity)
      have hring : -2 * α * pendulumV f x₀ α s ^ 2 + (2 * α * E_target / 3) * 1 =
          2 * α * (1 / 3 * E_target) - 2 * α * pendulumV f x₀ α s ^ 2 := by ring
      linarith
    have hstep_E :=
      hE_anti ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith : (12 : ℝ) ≤ T₁)
    dsimp only at hstep_E
    have hE12_le : pendulumEnergy f (pendulumX f x₀ α 12) (pendulumV f x₀ α 12) ≤ 3 * x₀ ^ 2 / 4 :=
      (energy_le_initial_of_nonneg hf.1.continuous hα0 hsol_xv (by norm_num)).trans hE0_le
    have hET1_pos : 0 < pendulumEnergy f (pendulumX f x₀ α T₁) (pendulumV f x₀ α T₁) :=
      hE_target.trans (hex_E T₁ ⟨by linarith, le_rfl⟩)
    have hprod_E : (2 * α * E_target / 3) * (3 * (3 * x₀ ^ 2 / 4) / (2 * α * E_target)) =
        3 * x₀ ^ 2 / 4 := by
      field_simp [hα_pos.ne', hE_target.ne']
    have hstep_T : 3 * x₀ ^ 2 / 4 ≤ (2 * α * E_target / 3) * (T₁ - 12) := by
      have hmul := mul_le_mul_of_nonneg_left hT₁_sub (show 0 ≤ 2 * α * E_target / 3 by positivity)
      linarith [show 0 < 2 * α * E_target / 3 by positivity]
    have hsub_E : (2 * α * E_target / 3) * (T₁ - 12) =
        (2 * α * E_target / 3) * T₁ - (2 * α * E_target / 3) * 12 := by ring
    linarith

private lemma polar_angle_reaches_three_pi_div_two {f : ℝ → ℝ} {a ε₀ C x₀ α T₁ T_bound : ℝ}
    {r θ : ℝ → ℝ}
    (hf : HasSofteningRestoringForce f a) (hC : 0 ≤ C) (hε₀_le1 : ε₀ ≤ 1)
    (hloc : ∀ u : ℝ, |u| ≤ ε₀ → f (-u) = f u ∧ |f u| ≤ 1 / 2 ∧
      0 < 1 + f u ∧ |f u + a * u ^ 2| ≤ C * |u| ^ 4)
    (hx₀_pos : 0 < x₀) (hx₀_ε₀ : |x₀| ≤ ε₀) (hx₀_sq : x₀ ^ 2 ≤ min 1 a / (48 * (a + C + 1)))
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hx0 : pendulumX f x₀ α 0 = x₀) (hv0 : pendulumV f x₀ α 0 = 0)
    (hsol_xv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
      (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t)
    (hstab_xv : ∀ t ≥ 0, |pendulumX f x₀ α t| < ε₀ ∧ |pendulumV f x₀ α t| < ε₀)
    (hT₁_def : T₁ = 24 + 3 * (3 * x₀ ^ 2 / 4) / (2 * α * ((1 - α) / (8 * (a + C + 1)))) + 1)
    (hT_bound_def : T_bound = T₁ + 12 + 2 * Real.pi / (1 - α))
    (hθ0 : θ 0 = Real.pi / 2)
    (hrt : ∀ t ∈ Icc 0 T_bound, 0 < r t ∧
      pendulumX f x₀ α t = r t * Real.sin (θ t) ∧
      pendulumV f x₀ α t = r t * Real.cos (θ t) ∧
      HasDerivAt θ (polarThetaRHS f α (θ t) (pendulumX f x₀ α t)) t) :
    3 * Real.pi / 2 ≤ θ T_bound := by
  have ha : 0 < a := hf.a_pos
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hx₀_sq1 : x₀ ^ 2 ≤ 1 / (48 * (a + C + 1)) :=
    hx₀_sq.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
  have hE0_le : pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) ≤ 3 * x₀ ^ 2 / 4 := by
    have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun z hz ↦ (hloc z hz).2.1) hx₀_ε₀).2
    simp only [pendulumEnergy_def]; rw [hx0, hv0]; linarith
  have hf_bound_E : ∀ t ≥ 0,
      |f (pendulumX f x₀ α t)| ≤ 4 * (a + C) * pendulumEnergy f (pendulumX f x₀ α t)
        (pendulumV f x₀ α t) := by
    intro t ht
    have hx_abs1 : |pendulumX f x₀ α t| ≤ 1 := (hstab_xv t ht).1.le.trans hε₀_le1
    have hrem := (hloc (pendulumX f x₀ α t) (hstab_xv t ht).1.le).2.2.2
    have hpow4 : |pendulumX f x₀ α t| ^ 4 ≤ pendulumX f x₀ α t ^ 2 := by
      have hsq : |pendulumX f x₀ α t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (pendulumX f x₀ α t)]
      have h4 : |pendulumX f x₀ α t| ^ 4 = (|pendulumX f x₀ α t| ^ 2) ^ 2 := by ring
      rw [h4, sq_abs] at *; nlinarith [sq_nonneg (pendulumX f x₀ α t)]
    have htri : |f (pendulumX f x₀ α t)| ≤ (a + C) * pendulumX f x₀ α t ^ 2 := by
      have h_eq : f (pendulumX f x₀ α t) =
          (f (pendulumX f x₀ α t) + a * pendulumX f x₀ α t ^ 2) -
            a * pendulumX f x₀ α t ^ 2 := by ring
      calc |f (pendulumX f x₀ α t)|
        _ = |(f (pendulumX f x₀ α t) + a * pendulumX f x₀ α t ^ 2) -
              a * pendulumX f x₀ α t ^ 2| := by rw [← h_eq]
        _ ≤ |f (pendulumX f x₀ α t) + a * pendulumX f x₀ α t ^ 2| +
              |a * pendulumX f x₀ α t ^ 2| := abs_sub _ _
        _ ≤ C * |pendulumX f x₀ α t| ^ 4 + a * pendulumX f x₀ α t ^ 2 := by
            rw [abs_of_nonneg (by positivity : 0 ≤ a * pendulumX f x₀ α t ^ 2)]; linarith
        _ ≤ C * pendulumX f x₀ α t ^ 2 + a * pendulumX f x₀ α t ^ 2 := by gcongr
        _ = (a + C) * pendulumX f x₀ α t ^ 2 := by ring
    have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun z hz ↦ (hloc z hz).2.1) (hstab_xv t ht).1.le).1
    simp only [pendulumEnergy_def]
    have hv_nn : 0 ≤ pendulumV f x₀ α t ^ 2 / 2 := by positivity
    have hx_le4E : pendulumX f x₀ α t ^ 2 ≤
        4 * (pendulumV f x₀ α t ^ 2 / 2 + ∫ u in (0 : ℝ)..(pendulumX f x₀ α t), u * (1 + f u)) := by
      linarith
    calc |f (pendulumX f x₀ α t)|
      _ ≤ (a + C) * pendulumX f x₀ α t ^ 2 := htri
      _ ≤ (a + C) * (4 * (pendulumV f x₀ α t ^ 2 / 2 +
            ∫ u in (0 : ℝ)..(pendulumX f x₀ α t), u * (1 + f u))) :=
          mul_le_mul_of_nonneg_left hx_le4E (by positivity)
      _ = 4 * (a + C) * (pendulumV f x₀ α t ^ 2 / 2 +
            ∫ u in (0 : ℝ)..(pendulumX f x₀ α t), u * (1 + f u)) := by ring
  have hf_sixteenth : ∀ t ≥ 0, |f (pendulumX f x₀ α t)| ≤ 1 / 16 := by
    intro t ht
    have hE := (energy_le_initial_of_nonneg hf.1.continuous hα0 hsol_xv ht).trans hE0_le
    have h1 := hf_bound_E t ht
    have h2 : x₀ ^ 2 * (48 * (a + C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hx₀_sq1
    nlinarith [sq_nonneg x₀]
  let E_target : ℝ := (1 - α) / (8 * (a + C + 1))
  have hE_target : 0 < E_target := by positivity
  have hT₁_gt : 24 < T₁ := by
    rw [hT₁_def]; linarith [show 0 ≤ 3 * (3 * x₀ ^ 2 / 4) / (2 * α * E_target) by positivity]
  have hT₁_le_Tb : T₁ ≤ T_bound := by
    rw [hT_bound_def]; linarith [show 0 < 2 * Real.pi / (1 - α) by positivity]
  have hT_bound : 0 ≤ T_bound := by linarith
  have hθ_ge_pi2 : ∀ t ∈ Icc 0 T_bound, Real.pi / 2 ≤ θ t := by
    refine no_downcrossing_of_deriv_pos
      (fun s hs ↦ (hrt s hs).2.2.2) hθ0.ge (fun s hs hθs ↦ ?_)
    simp only [polarThetaRHS_def]
    rw [hθs]
    have hsin2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [hsin2, Real.sin_pi, Real.sin_pi_div_two]
    have hf_lo := (abs_le.mp (hf_sixteenth s hs.1)).1
    linarith
  have hθ_rate_edge : ∀ s ∈ Icc 0 T_bound,
      θ s ∈ Icc (Real.pi / 2) (2 * Real.pi / 3) ∪ Icc (4 * Real.pi / 3) (3 * Real.pi / 2) →
      1 / 16 ≤ polarThetaRHS f α (θ s) (pendulumX f x₀ α s) := by
    intro s hs hθ_reg
    have hsin2_ge : -(7 / 8 : ℝ) ≤ Real.sin (2 * θ s) := by
      have hsqrt3 : Real.sqrt 3 / 2 ≤ 7 / 8 := by
        have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ (7 / 8 : ℝ) ^ 2 := by
          calc (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 ^ 2 / 4 := by ring
            _ = 3 / 4 := by rw [Real.sq_sqrt (by norm_num)]
            _ ≤ (7 / 8 : ℝ) ^ 2 := by norm_num
        have habs := sq_le_sq.mp hsq
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num)] at habs
        exact habs
      rcases hθ_reg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h_eq : Real.sin (2 * θ s) = -Real.sin (2 * θ s - Real.pi) := by
          have : 2 * θ s = (2 * θ s - Real.pi) + Real.pi := by ring
          conv_lhs => rw [this, Real.sin_add_pi]
        rw [h_eq]
        have hle_sin : Real.sin (2 * θ s - Real.pi) ≤ Real.sqrt 3 / 2 := by
          have hsub_le : 2 * θ s - Real.pi ≤ Real.pi / 3 := by linarith
          calc Real.sin (2 * θ s - Real.pi) ≤ Real.sin (Real.pi / 3) :=
                Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
                  (by linarith [Real.pi_pos]) hsub_le
            _ = Real.sqrt 3 / 2 := Real.sin_pi_div_three
        linarith
      · have h_eq : Real.sin (2 * θ s) = Real.sin (2 * θ s - 2 * Real.pi) := by
          have : 2 * θ s = (2 * θ s - 2 * Real.pi) + 2 * Real.pi := by ring
          conv_lhs => rw [this, Real.sin_add_two_pi]
        rw [h_eq]
        have hnonneg : 0 ≤ Real.sin (2 * θ s - 2 * Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
    simp only [polarThetaRHS_def]
    have hf_lo := (abs_le.mp (hf_sixteenth s hs.1)).1
    have hsin_sq : Real.sin (θ s) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hterm_a : -(7 / 8 : ℝ) ≤ α * Real.sin (2 * θ s) := by
      rcases le_total 0 (Real.sin (2 * θ s)) with hs0 | hs0
      · have : 0 ≤ α * Real.sin (2 * θ s) := mul_nonneg hα0 hs0
        linarith
      · nlinarith
    have hterm_f : -(1 / 16 : ℝ) ≤ Real.sin (θ s) ^ 2 * f (pendulumX f x₀ α s) := by
      nlinarith [sq_nonneg (Real.sin (θ s))]
    linarith
  by_cases hex_E : ∃ t₁ ∈ Icc 0 T₁,
      pendulumEnergy f (pendulumX f x₀ α t₁) (pendulumV f x₀ α t₁) ≤ E_target
  · by_contra hlt_T
    push Not at hlt_T
    obtain ⟨t₁, ht₁_mem, hE_t₁⟩ := hex_E
    have ht₁_T : t₁ ≤ T_bound := ht₁_mem.2.trans hT₁_le_Tb
    have hrate_tail : ∀ s ∈ Icc t₁ T_bound,
        (1 - α) / 2 ≤ polarThetaRHS f α (θ s) (pendulumX f x₀ α s) := by
      intro s hs
      have hs0 : 0 ≤ s := ht₁_mem.1.trans hs.1
      have hEs : pendulumEnergy f (pendulumX f x₀ α s) (pendulumV f x₀ α s) ≤ E_target := by
        have hdE : ∀ τ ≥ 0, HasDerivAt
            (fun u ↦ pendulumEnergy f (pendulumX f x₀ α u) (pendulumV f x₀ α u))
            (-2 * α * pendulumV f x₀ α τ ^ 2) τ :=
          fun τ hτ ↦ hasDerivAt_pendulumEnergy hf.1.continuous
            (hsol_xv τ hτ).fst (hsol_xv τ hτ).snd
        have hanti : AntitoneOn
            (fun u ↦ pendulumEnergy f (pendulumX f x₀ α u) (pendulumV f x₀ α u)) (Ici 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
            (fun τ hτ ↦ (hdE τ hτ).continuousAt.continuousWithinAt)
            (fun τ hτ ↦ by
              rw [interior_Ici] at hτ
              exact (hdE τ hτ.le).differentiableAt.differentiableWithinAt)
            (fun τ hτ ↦ ?_)
          rw [interior_Ici] at hτ; rw [(hdE τ hτ.le).deriv]
          nlinarith [sq_nonneg (pendulumV f x₀ α τ)]
        exact (hanti ht₁_mem.1 hs0 hs.1).trans hE_t₁
      have hfs : |f (pendulumX f x₀ α s)| ≤ (1 - α) / 2 := by
        have h1 := hf_bound_E s hs0
        have h2 : E_target * (8 * (a + C + 1)) = 1 - α := by
          dsimp [E_target]; field_simp
        nlinarith
      simp only [polarThetaRHS_def]
      have hsin2 := Real.neg_one_le_sin (2 * θ s)
      have hsin_sq := Real.sin_sq_le_one (θ s)
      have hf_lo := (abs_le.mp hfs).1
      have hterm : -((1 - α) / 2) ≤ Real.sin (θ s) ^ 2 * f (pendulumX f x₀ α s) := by
        calc -((1 - α) / 2)
          _ = 1 * (-((1 - α) / 2)) := by ring
          _ ≤ Real.sin (θ s) ^ 2 * (-((1 - α) / 2)) :=
              mul_le_mul_of_nonpos_right hsin_sq (by linarith)
          _ ≤ Real.sin (θ s) ^ 2 * f (pendulumX f x₀ α s) :=
              mul_le_mul_of_nonneg_left hf_lo (sq_nonneg _)
      have hterm_a : -α ≤ α * Real.sin (2 * θ s) := by
        calc -α = α * (-1) := by ring
          _ ≤ α * Real.sin (2 * θ s) := mul_le_mul_of_nonneg_left hsin2 hα0
      linarith
    have hmono : MonotoneOn (θ - fun s ↦ ((1 - α) / 2) * s) (Icc t₁ T_bound) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t₁ T_bound)
        (fun s hs ↦ ((hrt s ⟨ht₁_mem.1.trans hs.1, hs.2⟩).2.2.2.continuousAt.sub
          (continuous_const.mul continuous_id).continuousAt).continuousWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact ((hrt s ⟨ht₁_mem.1.trans hs.1.le, hs.2.le⟩).2.2.2.sub
            ((hasDerivAt_id s).const_mul ((1 - α) / 2))).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hsI : s ∈ Icc t₁ T_bound := ⟨hs.1.le, hs.2.le⟩
      have hd : HasDerivAt (θ - fun u ↦ ((1 - α) / 2) * u)
          (polarThetaRHS f α (θ s) (pendulumX f x₀ α s) - ((1 - α) / 2) * 1) s :=
        (hrt s ⟨ht₁_mem.1.trans hs.1.le, hs.2.le⟩).2.2.2.sub
          ((hasDerivAt_id s).const_mul ((1 - α) / 2))
      rw [hd.deriv]; linarith [hrate_tail s hsI]
    have hstep := hmono ⟨le_rfl, ht₁_T⟩ ⟨ht₁_T, le_rfl⟩ ht₁_T
    change θ t₁ - ((1 - α) / 2) * t₁ ≤ θ T_bound - ((1 - α) / 2) * T_bound at hstep
    have hθ_t₁ : Real.pi / 2 ≤ θ t₁ := hθ_ge_pi2 t₁ ⟨ht₁_mem.1, ht₁_T⟩
    have hdiff_t : 2 * Real.pi / (1 - α) ≤ T_bound - t₁ := by
      rw [hT_bound_def]; linarith [ht₁_mem.2]
    have hmul : Real.pi ≤ ((1 - α) / 2) * (T_bound - t₁) := by
      have h1 : ((1 - α) / 2) * (2 * Real.pi / (1 - α)) = Real.pi := by field_simp [h1α.ne']
      calc Real.pi = ((1 - α) / 2) * (2 * Real.pi / (1 - α)) := h1.symm
        _ ≤ ((1 - α) / 2) * (T_bound - t₁) :=
            mul_le_mul_of_nonneg_left hdiff_t (by positivity)
    linarith
  · push Not at hex_E
    exact polar_angle_reaches_three_pi_div_two_no_early_drop hf hC hloc hx₀_sq hα0 hα1
      hsol_xv hstab_xv hE0_le hT₁_def hT_bound_def hθ0 hrt hθ_ge_pi2 hθ_rate_edge hex_E

private lemma exists_first_three_pi_div_two_crossing {f : ℝ → ℝ} {x₀ α T_bound : ℝ}
    {r θ : ℝ → ℝ}
    (hT_bound : 0 ≤ T_bound) (hθ0 : θ 0 = Real.pi / 2)
    (hθ_T_bound : 3 * Real.pi / 2 ≤ θ T_bound)
    (hf_sixteenth : ∀ t ∈ Icc 0 T_bound, |f (pendulumX f x₀ α t)| ≤ 1 / 16)
    (hrt : ∀ t ∈ Icc 0 T_bound, 0 < r t ∧
      pendulumX f x₀ α t = r t * Real.sin (θ t) ∧
      pendulumV f x₀ α t = r t * Real.cos (θ t) ∧
      HasDerivAt θ (polarThetaRHS f α (θ t) (pendulumX f x₀ α t)) t) :
    ∃ τ_h ∈ Icc 0 T_bound, 0 < τ_h ∧ θ τ_h = 3 * Real.pi / 2 ∧
      (∀ t ∈ Ioo 0 τ_h, Real.pi / 2 < θ t ∧ θ t < 3 * Real.pi / 2) := by
  have hmem_32 : 3 * Real.pi / 2 ∈ Icc (θ 0) (θ T_bound) := ⟨by linarith [Real.pi_pos], hθ_T_bound⟩
  obtain ⟨τ_raw, hτ_raw_mem, hθ_raw⟩ := intermediate_value_Icc hT_bound
    (fun s hs ↦ (hrt s hs).2.2.2.continuousAt.continuousWithinAt) hmem_32
  let S_cross : Set ℝ := Icc 0 T_bound ∩ {s | θ s = 3 * Real.pi / 2}
  have hSc_ne : S_cross.Nonempty := ⟨τ_raw, hτ_raw_mem, hθ_raw⟩
  have hSc_bdd : BddBelow S_cross := ⟨0, fun _ hs ↦ hs.1.1⟩
  let θ_ext : ℝ → ℝ := fun s ↦ θ (max 0 (min T_bound s))
  have hθ_ext_c : Continuous θ_ext := by
    have hc_on : ContinuousOn θ (Icc 0 T_bound) :=
      fun s hs ↦ (hrt s hs).2.2.2.continuousAt.continuousWithinAt
    exact hc_on.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun s ↦ ⟨le_max_left _ _, max_le hT_bound (min_le_left _ _)⟩)
  have hSc_eq : S_cross = Icc 0 T_bound ∩ {s | θ_ext s = 3 * Real.pi / 2} := by
    ext s; simp only [S_cross, mem_inter_iff, mem_ofPred_eq, θ_ext]
    refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    · rw [min_eq_right h.1.2, max_eq_right h.1.1]; exact h.2
    · rw [min_eq_right h.1.2, max_eq_right h.1.1] at h; exact h.2
  have hSc_closed : IsClosed S_cross := by
    rw [hSc_eq]; exact isClosed_Icc.inter (isClosed_eq hθ_ext_c continuous_const)
  let τ_h : ℝ := sInf S_cross
  have hτ_mem : τ_h ∈ S_cross := hSc_closed.csInf_mem hSc_ne hSc_bdd
  have hτ_pos : 0 < τ_h := by
    by_contra hle
    have h0 : τ_h = 0 := le_antisymm (not_lt.mp hle) hτ_mem.1.1
    have h0_mem : (0 : ℝ) ∈ S_cross := h0 ▸ hτ_mem
    have h0_eq : θ 0 = 3 * Real.pi / 2 := h0_mem.2
    rw [hθ0] at h0_eq
    linarith [Real.pi_pos]
  have hθ_lt_32 : ∀ t ∈ Ioo 0 τ_h, θ t < 3 * Real.pi / 2 := by
    intro t ht
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have ht_S : t ∈ S_cross := ⟨⟨ht.1.le, ht.2.le.trans hτ_mem.1.2⟩, heq.symm⟩
      linarith [csInf_le hSc_bdd ht_S, ht.2]
    · obtain ⟨t', ht'_mem, hθ_t'⟩ := intermediate_value_Icc ht.1.le
        (fun s hs ↦
          let hsT : s ∈ Icc 0 T_bound := ⟨hs.1, hs.2.trans (ht.2.le.trans hτ_mem.1.2)⟩
          (hrt s hsT).2.2.2.continuousAt.continuousWithinAt)
        ⟨by linarith [Real.pi_pos, hθ0], hgt.le⟩
      have ht'_S : t' ∈ S_cross :=
        ⟨⟨ht'_mem.1, ht'_mem.2.trans (ht.2.le.trans hτ_mem.1.2)⟩, hθ_t'⟩
      linarith [csInf_le hSc_bdd ht'_S, ht'_mem.2, ht.2]
  have hrate_pi2 : ∀ s ∈ Icc 0 T_bound, θ s = Real.pi / 2 →
      0 < polarThetaRHS f α (θ s) (pendulumX f x₀ α s) := by
    intro s hs hθs
    simp only [polarThetaRHS_def]; rw [hθs]
    have hsin2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [hsin2, Real.sin_pi, Real.sin_pi_div_two]
    linarith [(abs_le.mp (hf_sixteenth s hs)).1]
  have hd0 : HasDerivAt θ (polarThetaRHS f α (θ 0) (pendulumX f x₀ α 0)) 0 :=
    (hrt 0 ⟨le_rfl, hT_bound⟩).2.2.2
  have hr0_pos : 0 < polarThetaRHS f α (θ 0) (pendulumX f x₀ α 0) :=
    hrate_pi2 0 ⟨le_rfl, hT_bound⟩ hθ0
  have hlim := hasDerivAt_iff_tendsto_slope.mp hd0
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨δs, hδs, hsl⟩ :=
    hlim (polarThetaRHS f α (θ 0) (pendulumX f x₀ α 0) / 2) (half_pos hr0_pos)
  rw [hθ0] at hr0_pos
  have hθ_gt_pi2 : ∀ t ∈ Ioo 0 τ_h, Real.pi / 2 < θ t := by
    intro t ht
    let u := min (t / 2) (δs / 2)
    have hu_pos : 0 < u := lt_min (half_pos ht.1) (half_pos hδs)
    have hu_lt_t : u < t := (min_le_left _ _).trans_lt (half_lt_self ht.1)
    have hu_dist : dist u 0 < δs := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδs)
    have hsl_u := hsl hu_pos.ne' hu_dist
    rw [Real.dist_eq, slope_def_field, sub_zero, hθ0] at hsl_u
    have h1 := (abs_lt.mp hsl_u).1
    have h2 : 0 < (θ u - Real.pi / 2) / u := by linarith
    have hθ_u_gt : Real.pi / 2 < θ u := by
      have := (div_pos_iff_of_pos_right hu_pos).mp h2; linarith
    have hdown := no_downcrossing_of_deriv_pos
      (fun w hw ↦ (hrt w ⟨hu_pos.le.trans hw.1, hw.2.trans (ht.2.le.trans hτ_mem.1.2)⟩).2.2.2)
      hθ_u_gt.le
      (fun w hw hθw ↦ hrate_pi2 w ⟨hu_pos.le.trans hw.1, hw.2.trans (ht.2.le.trans hτ_mem.1.2)⟩ hθw)
    have hge_t : Real.pi / 2 ≤ θ t := hdown t ⟨hu_lt_t.le, le_rfl⟩
    rcases eq_or_lt_of_le hge_t with heq | hgt
    · exfalso
      have hdt := (hrt t ⟨ht.1.le, ht.2.le.trans hτ_mem.1.2⟩).2.2.2
      have hrt_pos := hrate_pi2 t ⟨ht.1.le, ht.2.le.trans hτ_mem.1.2⟩ heq.symm
      have hlim_t := hasDerivAt_iff_tendsto_slope.mp hdt
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim_t
      obtain ⟨δt, hδt, hsl_t⟩ := hlim_t
        (polarThetaRHS f α (θ t) (pendulumX f x₀ α t) / 2) (half_pos hrt_pos)
      rw [← heq] at hrt_pos
      let v := max ((u + t) / 2) (t - δt / 2)
      have hv_gt_u : u < v := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hv_lt_t : v < t := max_lt (by linarith) (by linarith)
      have hv_dist : dist v t < δt := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hv_lt_t)]
        have : t - δt / 2 ≤ v := le_max_right _ _
        linarith
      have hsl_v := hsl_t (ne_of_lt hv_lt_t) hv_dist
      rw [Real.dist_eq, slope_def_field, ← heq] at hsl_v
      have h1v := (abs_lt.mp hsl_v).1
      have h2v : 0 < (Real.pi / 2 - θ v) / (t - v) := by
        have hswap : (θ v - Real.pi / 2) / (v - t) = (Real.pi / 2 - θ v) / (t - v) := by
          have hne : v - t ≠ 0 := sub_ne_zero.mpr (ne_of_lt hv_lt_t)
          have hne2 : t - v ≠ 0 := sub_ne_zero.mpr (ne_of_gt hv_lt_t)
          field_simp [hne, hne2]
          ring
        linarith
      have hθ_v_lt : θ v < Real.pi / 2 := by
        have := (div_pos_iff_of_pos_right (sub_pos.mpr hv_lt_t)).mp h2v; linarith
      linarith [hdown v ⟨hv_gt_u.le, hv_lt_t.le⟩]
    · exact hgt
  exact ⟨τ_h, hτ_mem.1, hτ_pos, hτ_mem.2, fun t ht ↦ ⟨hθ_gt_pi2 t ht, hθ_lt_32 t ht⟩⟩

private lemma halfOscillationTime_gt_linear_of_crossing {f : ℝ → ℝ} {a ε₀ C x₀ α T_bound τ_h : ℝ}
    {r θ : ℝ → ℝ}
    (hf : HasSofteningRestoringForce f a) (hC : 0 ≤ C)
    (hloc : ∀ u : ℝ, |u| ≤ ε₀ → f (-u) = f u ∧ |f u| ≤ 1 / 2 ∧
      0 < 1 + f u ∧ |f u + a * u ^ 2| ≤ C * |u| ^ 4)
    (hx₀_sq : x₀ ^ 2 ≤ min 1 a / (48 * (a + C + 1)))
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hsol_xv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (pendulumX f x₀ α s, pendulumV f x₀ α s))
      (pendulumRHS f α (pendulumX f x₀ α t, pendulumV f x₀ α t)) t)
    (hstab_xv : ∀ t ≥ 0, |pendulumX f x₀ α t| < ε₀ ∧ |pendulumV f x₀ α t| < ε₀)
    (hE0_le : pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) ≤ 3 * x₀ ^ 2 / 4)
    (hθ0 : θ 0 = Real.pi / 2)
    (hrt : ∀ t ∈ Icc 0 T_bound, 0 < r t ∧
      pendulumX f x₀ α t = r t * Real.sin (θ t) ∧
      pendulumV f x₀ α t = r t * Real.cos (θ t) ∧
      HasDerivAt θ (polarThetaRHS f α (θ t) (pendulumX f x₀ α t)) t)
    (hτ_le : τ_h ≤ T_bound) (hτ_pos : 0 < τ_h) (hθ_τh : θ τ_h = 3 * Real.pi / 2) :
    Real.pi / Real.sqrt (1 - α ^ 2) < τ_h := by
  have ha : 0 < a := hf.a_pos
  have hx_hd : ∀ t ≥ 0, HasDerivAt (pendulumX f x₀ α) (pendulumV f x₀ α t) t :=
    fun t ht ↦ (hsol_xv t ht).fst
  have hx₀_sq_a : x₀ ^ 2 ≤ a / (48 * (a + C + 1)) :=
    hx₀_sq.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))
  have hlin_int : Real.pi / Real.sqrt (1 - α ^ 2) =
      ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), 1 / (1 + α * Real.sin (2 * φ)) :=
    (integral_one_div_one_add_mul_sin_two_mul (by linarith : -1 < α) hα1).symm
  rw [hlin_int]
  have hdenom_pos : ∀ φ : ℝ, 0 < 1 + α * Real.sin (2 * φ) := by
    intro φ
    have := Real.neg_one_le_sin (2 * φ); nlinarith
  have hc_inv : Continuous (fun φ ↦ 1 / (1 + α * Real.sin (2 * φ))) :=
    continuous_const.div (by fun_prop) (fun φ ↦ (hdenom_pos φ).ne')
  have hθ_c : ContinuousOn θ (Icc 0 τ_h) :=
    fun s hs ↦ (hrt s ⟨hs.1, hs.2.trans hτ_le⟩).2.2.2.continuousAt.continuousWithinAt
  have hx_c : ContinuousOn (pendulumX f x₀ α) (Icc 0 τ_h) :=
    fun s hs ↦ (hx_hd s hs.1).continuousAt.continuousWithinAt
  have hcont_r : ContinuousOn (fun s ↦ polarThetaRHS f α (θ s) (pendulumX f x₀ α s))
      (Icc 0 τ_h) := by
    simp only [polarThetaRHS_def]
    exact (continuousOn_const.add (continuousOn_const.mul
      (Real.continuous_sin.comp_continuousOn (continuousOn_const.mul hθ_c)))).add
      ((Real.continuous_sin.pow 2).comp_continuousOn hθ_c |>.mul
        (hf.1.continuous.comp_continuousOn hx_c))
  have hcov : ∫ s in (0 : ℝ)..τ_h,
      (1 / (1 + α * Real.sin (2 * θ s))) * polarThetaRHS f α (θ s) (pendulumX f x₀ α s) =
      ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), 1 / (1 + α * Real.sin (2 * φ)) := by
    have h1 := intervalIntegral.integral_comp_mul_deriv
      (a := 0) (b := τ_h) (f := θ)
      (f' := fun s ↦ polarThetaRHS f α (θ s) (pendulumX f x₀ α s))
      (g := fun φ ↦ 1 / (1 + α * Real.sin (2 * φ)))
      (fun s hs ↦ by
        rw [uIcc_of_le hτ_pos.le] at hs
        exact (hrt s ⟨hs.1, hs.2.trans hτ_le⟩).2.2.2)
      (by
        rw [uIcc_of_le hτ_pos.le]
        exact hcont_r)
      hc_inv
    rw [hθ0, hθ_τh] at h1
    simpa only [Function.comp_def] using h1
  rw [← hcov]
  have hconst_τ : τ_h = ∫ _s in (0 : ℝ)..τ_h, (1 : ℝ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  nth_rw 2 [hconst_τ]
  have hcont_lhs : ContinuousOn
      (fun s ↦ (1 / (1 + α * Real.sin (2 * θ s))) * polarThetaRHS f α (θ s) (pendulumX f x₀ α s))
      (Icc 0 τ_h) :=
    (hc_inv.comp_continuousOn hθ_c).mul hcont_r
  have hx_sq_le : ∀ s ≥ 0, pendulumX f x₀ α s ^ 2 ≤ 3 * x₀ ^ 2 := by
    intro s hs
    have hE := (energy_le_initial_of_nonneg hf.1.continuous hα0 hsol_xv hs).trans hE0_le
    have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun z hz ↦ (hloc z hz).2.1) (hstab_xv s hs).1.le).1
    simp only [pendulumEnergy_def] at hE; linarith [sq_nonneg (pendulumV f x₀ α s)]
  have hC_xs_lt : ∀ s ≥ 0, C * pendulumX f x₀ α s ^ 2 < a := by
    intro s hs
    have h1 : pendulumX f x₀ α s ^ 2 ≤ 3 * x₀ ^ 2 := hx_sq_le s hs
    have h2 : x₀ ^ 2 * (48 * (a + C + 1)) ≤ a := (le_div_iff₀ (by positivity)).mp hx₀_sq_a
    have h3 : pendulumX f x₀ α s ^ 2 * (48 * (a + C + 1)) ≤ 3 * a := by nlinarith [sq_nonneg x₀]
    nlinarith [sq_nonneg (pendulumX f x₀ α s), sq_nonneg C]
  have hf_nonpos : ∀ s ∈ Icc 0 τ_h, f (pendulumX f x₀ α s) ≤ 0 := by
    intro s hs
    set xs := pendulumX f x₀ α s
    by_cases hxs0 : xs = 0
    · obtain ⟨ε, hε, _, _, hloc0⟩ := hf.2.2
      have h0 := (hloc0 0 (by simpa)).2; simp at h0; simp [hxs0, h0]
    · have hxs_sq_pos : 0 < xs ^ 2 := sq_pos_of_ne_zero hxs0
      have hrem := (hloc xs (hstab_xv s hs.1).1.le).2.2.2
      have hpow4 : |xs| ^ 4 = xs ^ 2 * xs ^ 2 := by
        have : |xs| ^ 4 = (|xs| ^ 2) ^ 2 := by ring
        rw [this, sq_abs]; ring
      have hrem_hi : f xs + a * xs ^ 2 ≤ C * |xs| ^ 4 := (abs_le.mp hrem).2
      have hC4 : C * |xs| ^ 4 ≤ a * xs ^ 2 := by
        rw [hpow4]
        calc C * (xs ^ 2 * xs ^ 2) = (C * xs ^ 2) * xs ^ 2 := by ring
          _ ≤ a * xs ^ 2 := mul_le_mul_of_nonneg_right (hC_xs_lt s hs.1).le (sq_nonneg xs)
      linarith
  have hle_pt : ∀ s ∈ Ioc 0 τ_h,
      (1 / (1 + α * Real.sin (2 * θ s))) * polarThetaRHS f α (θ s) (pendulumX f x₀ α s) ≤ 1 := by
    intro s hs
    have hden := hdenom_pos (θ s)
    rw [one_div_mul_eq_div, div_le_one hden]
    simp only [polarThetaRHS_def]
    have := hf_nonpos s ⟨hs.1.le, hs.2⟩
    nlinarith [sq_nonneg (Real.sin (θ s))]
  have hmem_34 : 3 * Real.pi / 4 ∈ Icc (θ 0) (θ τ_h) := by
    rw [hθ0, hθ_τh]; constructor <;> linarith [Real.pi_pos]
  obtain ⟨s_star, hs_star_mem, hθ_s_star⟩ := intermediate_value_Icc hτ_pos.le
    (fun s hs ↦ (hrt s ⟨hs.1, hs.2.trans hτ_le⟩).2.2.2.continuousAt.continuousWithinAt)
    hmem_34
  have hlt_pt : (1 / (1 + α * Real.sin (2 * θ s_star))) *
      polarThetaRHS f α (θ s_star) (pendulumX f x₀ α s_star) < 1 := by
    have hden := hdenom_pos (θ s_star)
    rw [one_div_mul_eq_div, div_lt_one hden]
    have hsin_34 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
    have hx_ne : pendulumX f x₀ α s_star ≠ 0 := by
      rw [(hrt s_star ⟨hs_star_mem.1, hs_star_mem.2.trans hτ_le⟩).2.1, hθ_s_star, hsin_34]
      exact mul_ne_zero (hrt s_star ⟨hs_star_mem.1, hs_star_mem.2.trans hτ_le⟩).1.ne'
        (by positivity)
    have hf_neg : f (pendulumX f x₀ α s_star) < 0 := by
      have hle := hf_nonpos s_star hs_star_mem
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        set xs := pendulumX f x₀ α s_star
        have hrem := (hloc xs (hstab_xv s_star hs_star_mem.1).1.le).2.2.2
        rw [heq, zero_add, abs_of_nonneg (by positivity)] at hrem
        have hxs_sq_pos : 0 < xs ^ 2 := sq_pos_of_ne_zero hx_ne
        have hpow4 : |xs| ^ 4 = xs ^ 2 * xs ^ 2 := by
          have : |xs| ^ 4 = (|xs| ^ 2) ^ 2 := by ring
          rw [this, sq_abs]; ring
        rw [hpow4] at hrem
        have hlt_a := mul_lt_mul_of_pos_right (hC_xs_lt s_star hs_star_mem.1) hxs_sq_pos
        linarith
      · exact hlt
    simp only [polarThetaRHS_def]
    rw [hθ_s_star, hsin_34]
    have hsq_pos : 0 < (Real.sqrt 2 / 2) ^ 2 := by positivity
    nlinarith
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hτ_pos hcont_lhs continuousOn_const hle_pt ⟨s_star, hs_star_mem, hlt_pt⟩

/-- For a fixed sufficiently small amplitude `0 < x₀ ≤ δ` (with `δ` independent of `α`), the
half-oscillation time `τ̂(x₀, α)` is well-defined, unique, has reduced amplitude
`0 < x̂₀ ≤ x₀` (`x̂₀ < x₀` for `α > 0`), and satisfies `τ̂(x₀, α) > π / √(1 - α ^ 2)` for all
`α ∈ [0, 1)`. -/
theorem exists_uniform_halfOscillationTime_and_lower_bound {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ → ∀ α : ℝ, 0 ≤ α → α < 1 →
      IsHalfOscillationTime f x₀ α (halfOscillationTime f x₀ α) ∧
      pendulumX f x₀ α (halfOscillationTime f x₀ α) < 0 ∧
      0 < halfOscillationAmp f x₀ α ∧
      halfOscillationAmp f x₀ α ≤ x₀ ∧
      (0 < α → halfOscillationAmp f x₀ α < x₀) ∧
      (∀ τ_h : ℝ, IsHalfOscillationTime f x₀ α τ_h → τ_h = halfOscillationTime f x₀ α) ∧
      Real.pi / Real.sqrt (1 - α ^ 2) < halfOscillationTime f x₀ α := by
  obtain ⟨ε₀, hε₀, C, hC, hε₀_le1, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, hδ_stab_le, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  obtain ⟨δ_pol, hδ_pol, hpol⟩ := exists_lifted_polar_angle hf
  have ha : 0 < a := hf.a_pos
  let δ : ℝ := min (min δ_stab δ_pol) (Real.sqrt (min 1 a / (48 * (a + C + 1))))
  have hδ : 0 < δ := lt_min (lt_min hδ_stab hδ_pol) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le α hα0 hα1 ↦ ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hx₀_stab : |x₀| ≤ δ_stab := by
    rw [abs_of_pos hx₀_pos]; exact hx₀_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx₀_ε₀ : |x₀| ≤ ε₀ := hx₀_stab.trans hδ_stab_le
  have hx₀_pol : x₀ ≤ δ_pol := hx₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx₀_sq : x₀ ^ 2 ≤ min 1 a / (48 * (a + C + 1)) := by
    have h1 : x₀ ≤ Real.sqrt (min 1 a / (48 * (a + C + 1))) := hx₀_le.trans (min_le_right _ _)
    calc x₀ ^ 2 ≤ (Real.sqrt (min 1 a / (48 * (a + C + 1)))) ^ 2 := by gcongr
      _ = min 1 a / (48 * (a + C + 1)) := Real.sq_sqrt (by positivity)
  have hx₀_sq1 : x₀ ^ 2 ≤ 1 / (48 * (a + C + 1)) :=
    hx₀_sq.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
  obtain ⟨hx0, hv0, hsol_xv, hstab_xv⟩ := hstab x₀ hx₀_stab α hα0
  have hE0_le : pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) ≤ 3 * x₀ ^ 2 / 4 := by
    have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun z hz ↦ (hloc z hz).2.1) hx₀_ε₀).2
    simp only [pendulumEnergy_def]; rw [hx0, hv0]; linarith
  let E_target : ℝ := (1 - α) / (8 * (a + C + 1))
  let T₁ : ℝ := 24 + 3 * (3 * x₀ ^ 2 / 4) / (2 * α * E_target) + 1
  let T_bound : ℝ := T₁ + 12 + 2 * Real.pi / (1 - α)
  have hT_bound : 0 ≤ T_bound := by
    dsimp [T_bound, T₁]
    linarith [show 0 ≤ 3 * (3 * x₀ ^ 2 / 4) / (2 * α * E_target) by positivity,
      show 0 < 2 * Real.pi / (1 - α) by positivity]
  obtain ⟨r, θ, hr0, hθ0, hrt⟩ := hpol x₀ hx₀_pos hx₀_pol α hα0 hα1 T_bound hT_bound
  have hθ_T_bound : 3 * Real.pi / 2 ≤ θ T_bound :=
    polar_angle_reaches_three_pi_div_two hf hC hε₀_le1 hloc hx₀_pos hx₀_ε₀ hx₀_sq
      hα0 hα1 hx0 hv0 hsol_xv hstab_xv rfl rfl hθ0 hrt
  have hf_sixteenth : ∀ t ∈ Icc 0 T_bound, |f (pendulumX f x₀ α t)| ≤ 1 / 16 := by
    intro t ht
    have hx_abs1 : |pendulumX f x₀ α t| ≤ 1 := (hstab_xv t ht.1).1.le.trans hε₀_le1
    have hrem := (hloc (pendulumX f x₀ α t) (hstab_xv t ht.1).1.le).2.2.2
    have hpow4 : |pendulumX f x₀ α t| ^ 4 ≤ pendulumX f x₀ α t ^ 2 := by
      have hsq : |pendulumX f x₀ α t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (pendulumX f x₀ α t)]
      have h4 : |pendulumX f x₀ α t| ^ 4 = (|pendulumX f x₀ α t| ^ 2) ^ 2 := by ring
      rw [h4, sq_abs] at *; nlinarith [sq_nonneg (pendulumX f x₀ α t)]
    have htri : |f (pendulumX f x₀ α t)| ≤ (a + C) * pendulumX f x₀ α t ^ 2 := by
      have h_eq : f (pendulumX f x₀ α t) =
          (f (pendulumX f x₀ α t) + a * pendulumX f x₀ α t ^ 2) -
            a * pendulumX f x₀ α t ^ 2 := by ring
      calc |f (pendulumX f x₀ α t)|
        _ = |(f (pendulumX f x₀ α t) + a * pendulumX f x₀ α t ^ 2) -
              a * pendulumX f x₀ α t ^ 2| := by rw [← h_eq]
        _ ≤ |f (pendulumX f x₀ α t) + a * pendulumX f x₀ α t ^ 2| +
              |a * pendulumX f x₀ α t ^ 2| := abs_sub _ _
        _ ≤ C * |pendulumX f x₀ α t| ^ 4 + a * pendulumX f x₀ α t ^ 2 := by
            rw [abs_of_nonneg (by positivity : 0 ≤ a * pendulumX f x₀ α t ^ 2)]; linarith
        _ ≤ C * pendulumX f x₀ α t ^ 2 + a * pendulumX f x₀ α t ^ 2 := by gcongr
        _ = (a + C) * pendulumX f x₀ α t ^ 2 := by ring
    have hx_sq : pendulumX f x₀ α t ^ 2 ≤ 3 * x₀ ^ 2 := by
      have hE := (energy_le_initial_of_nonneg hf.1.continuous hα0 hsol_xv ht.1).trans hE0_le
      have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
        (fun z hz ↦ (hloc z hz).2.1) (hstab_xv t ht.1).1.le).1
      simp only [pendulumEnergy_def] at hE; linarith [sq_nonneg (pendulumV f x₀ α t)]
    have h2 : x₀ ^ 2 * (48 * (a + C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hx₀_sq1
    nlinarith [sq_nonneg x₀, sq_nonneg (pendulumX f x₀ α t)]
  obtain ⟨τ_h, hτ_mem, hτ_pos, hθ_τh, hθ_Ioo⟩ :=
    exists_first_three_pi_div_two_crossing hT_bound hθ0 hθ_T_bound hf_sixteenth hrt
  have hv_neg_on : ∀ t ∈ Ioo 0 τ_h, pendulumV f x₀ α t < 0 := by
    intro t ht
    have htT : t ∈ Icc 0 T_bound := ⟨ht.1.le, ht.2.le.trans hτ_mem.2⟩
    have hcos_neg : Real.cos (θ t) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (hθ_Ioo t ht).1 (by linarith [(hθ_Ioo t ht).2])
    rw [(hrt t htT).2.2.1]
    exact mul_neg_of_pos_of_neg (hrt t htT).1 hcos_neg
  have hv_τh : pendulumV f x₀ α τ_h = 0 := by
    rw [(hrt τ_h hτ_mem).2.2.1, hθ_τh]
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
  have hx_τh : pendulumX f x₀ α τ_h < 0 := by
    rw [(hrt τ_h hτ_mem).2.1, hθ_τh]
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    linarith [(hrt τ_h hτ_mem).1]
  have hS_eq : halfOscillationTime f x₀ α = τ_h := by
    simp only [halfOscillationTime_def]
    refine le_antisymm (csInf_le ⟨0, fun s hs ↦ hs.1.le⟩ ⟨hτ_pos, hv_τh⟩) ?_
    refine le_csInf ⟨τ_h, hτ_pos, hv_τh⟩ fun s hs ↦ ?_
    by_contra hlt; push Not at hlt
    linarith [hv_neg_on s ⟨hs.1, hlt⟩, hs.2]
  have his : IsHalfOscillationTime f x₀ α (halfOscillationTime f x₀ α) := by
    rw [hS_eq]; exact ⟨hτ_pos, hv_τh, hv_neg_on⟩
  have huniq : ∀ τ' : ℝ, IsHalfOscillationTime f x₀ α τ' → τ' = halfOscillationTime f x₀ α := by
    intro τ' hτ'
    rw [hS_eq]
    rcases lt_trichotomy τ' τ_h with hlt | rfl | hgt
    · linarith [hv_neg_on τ' ⟨hτ'.1, hlt⟩, hτ'.2.1]
    · rfl
    · linarith [hτ'.2.2 τ_h ⟨hτ_pos, hgt⟩, hv_τh]
  have hamp_pos : 0 < halfOscillationAmp f x₀ α := by
    simp only [halfOscillationAmp_def]; rw [hS_eq]; linarith
  have hamp_le : halfOscillationAmp f x₀ α ≤ x₀ := by
    have hE_τh := energy_le_initial_of_nonneg hf.1.continuous hα0 hsol_xv hτ_pos.le
    by_contra hgt; push Not at hgt
    simp only [halfOscillationAmp_def] at hgt; rw [hS_eq] at hgt
    have hx₀_le_ε₀ : x₀ ≤ ε₀ := (abs_of_pos hx₀_pos).symm ▸ hx₀_ε₀
    have hamp_le_ε₀ : -pendulumX f x₀ α τ_h ≤ ε₀ := by
      have := (abs_le.mp (hstab_xv τ_h hτ_pos.le).1.le).1; linarith
    have heven_int := even_potential_even_bound (by linarith : 0 ≤ -pendulumX f x₀ α τ_h)
      hamp_le_ε₀ (fun u hu ↦ (hloc u hu).1)
    simp only [neg_neg] at heven_int
    have hcont_g : Continuous (fun u ↦ u * (1 + f u)) :=
      continuous_id.mul (continuous_const.add hf.1.continuous)
    have hsplit : ∫ u in (0 : ℝ)..(-pendulumX f x₀ α τ_h), u * (1 + f u) =
        (∫ u in (0 : ℝ)..x₀, u * (1 + f u)) +
          ∫ u in x₀..(-pendulumX f x₀ α τ_h), u * (1 + f u) :=
      (integral_add_adjacent_intervals (hcont_g.intervalIntegrable 0 x₀)
        (hcont_g.intervalIntegrable x₀ (-pendulumX f x₀ α τ_h))).symm
    have hpot_diff : 0 < ∫ u in x₀..(-pendulumX f x₀ α τ_h), u * (1 + f u) := by
      refine integral_pos (by linarith) hcont_g.continuousOn (fun u hu ↦ ?_)
        ⟨x₀, left_mem_Icc.mpr (by linarith), by have := (hloc x₀ hx₀_ε₀).2.2.1; nlinarith⟩
      have hu_ε : |u| ≤ ε₀ := by rw [abs_of_pos (by linarith [hu.1])]; linarith [hu.2]
      have := (hloc u hu_ε).2.2.1; nlinarith [hu.1]
    simp only [pendulumEnergy_def] at hE_τh
    rw [hx0, hv0, hv_τh, heven_int, hsplit] at hE_τh
    linarith
  have hamp_lt : 0 < α → halfOscillationAmp f x₀ α < x₀ := by
    intro hα_pos
    by_contra hge
    have hamp_eq : halfOscillationAmp f x₀ α = x₀ := le_antisymm hamp_le (not_lt.mp hge)
    simp only [halfOscillationAmp_def] at hamp_eq; rw [hS_eq] at hamp_eq
    have hx_τh_eq : pendulumX f x₀ α τ_h = -x₀ := by linarith
    have hx₀_le_ε₀ : x₀ ≤ ε₀ := (abs_of_pos hx₀_pos).symm ▸ hx₀_ε₀
    have hE_eq : pendulumEnergy f (pendulumX f x₀ α τ_h) (pendulumV f x₀ α τ_h) =
        pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) := by
      simp only [pendulumEnergy_def]
      rw [hx0, hv0, hx_τh_eq, hv_τh,
        even_potential_even_bound hx₀_pos.le hx₀_le_ε₀ (fun u hu ↦ (hloc u hu).1)]
    have hv_hd : ∀ t ≥ 0, HasDerivAt (pendulumV f x₀ α)
        (-2 * α * pendulumV f x₀ α t - pendulumX f x₀ α t * (1 + f (pendulumX f x₀ α t))) t :=
      fun t ht ↦ (hsol_xv t ht).snd
    have hftc : ∫ s in (0 : ℝ)..τ_h, (-2 * α * (pendulumV f x₀ α s) ^ 2) =
        pendulumEnergy f (pendulumX f x₀ α τ_h) (pendulumV f x₀ α τ_h) -
          pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) := by
      refine integral_eq_sub_of_hasDerivAt
        (f := fun s ↦ pendulumEnergy f (pendulumX f x₀ α s) (pendulumV f x₀ α s))
        (fun s hs ↦ ?_) ?_
      · rw [uIcc_of_le hτ_pos.le] at hs
        exact hasDerivAt_pendulumEnergy hf.1.continuous
          (hsol_xv s hs.1).fst (hv_hd s hs.1)
      · have hv_cont : Continuous (fun s ↦ pendulumV f x₀ α (max 0 s)) := by
          have hcont0 : ContinuousOn (pendulumV f x₀ α) (Ici 0) :=
            fun s hs ↦ (hv_hd s hs).continuousAt.continuousWithinAt
          exact hcont0.comp_continuous (continuous_const.max continuous_id)
            (fun _ ↦ le_max_left _ _)
        have hcongr :
            (fun s ↦ -2 * α * (pendulumV f x₀ α s) ^ 2) =ᶠ[ae (volume.restrict (uIoc 0 τ_h))]
            (fun s ↦ -2 * α * (pendulumV f x₀ α (max 0 s)) ^ 2) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [uIoc_of_le hτ_pos.le] at hs; rw [max_eq_right hs.1.le]
        exact (((continuous_const.mul (hv_cont.pow 2)).intervalIntegrable 0 τ_h)).congr_ae
          hcongr.symm
    have hv_sq_pos : 0 < ∫ s in (0 : ℝ)..τ_h, (pendulumV f x₀ α s) ^ 2 := by
      have hv_cont : ContinuousOn (fun s ↦ (pendulumV f x₀ α s) ^ 2) (Icc 0 τ_h) :=
        fun s hs ↦ ((hv_hd s hs.1).pow 2).continuousAt.continuousWithinAt
      refine integral_pos hτ_pos hv_cont (fun s _ ↦ sq_nonneg _)
        ⟨τ_h / 2, ⟨by linarith, by linarith⟩,
          sq_pos_of_neg (hv_neg_on (τ_h / 2) ⟨by linarith, by linarith⟩)⟩
    have hint_eq : ∫ s in (0 : ℝ)..τ_h, (-2 * α * (pendulumV f x₀ α s) ^ 2) =
        (-2 * α) * ∫ s in (0 : ℝ)..τ_h, (pendulumV f x₀ α s) ^ 2 :=
      intervalIntegral.integral_const_mul (-2 * α) _
    have hzero : (-2 * α) * ∫ s in (0 : ℝ)..τ_h, (pendulumV f x₀ α s) ^ 2 = 0 := by linarith
    have hneg : (-2 * α) * ∫ s in (0 : ℝ)..τ_h, (pendulumV f x₀ α s) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hv_sq_pos
    linarith
  have hgt_lb : Real.pi / Real.sqrt (1 - α ^ 2) < halfOscillationTime f x₀ α := by
    rw [hS_eq]
    exact halfOscillationTime_gt_linear_of_crossing hf hC hloc hx₀_sq hα0 hα1
      hsol_xv hstab_xv hE0_le hθ0 hrt hτ_mem.2 hτ_pos hθ_τh
  refine ⟨his, by rw [hS_eq]; exact hx_τh, hamp_pos, hamp_le, hamp_lt, huniq, hgt_lb⟩

/-- Uniform-in-`α` full oscillation time lower bound (`main.tex` line 207):
for fixed `0 < x₀ ≤ δ`, `τ(x₀, α) > 2π / √(1 - α ^ 2)` for all `α ∈ [0, 1)`. -/
theorem oscillationTime_uniform_lower_bound {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ → ∀ α : ℝ, 0 ≤ α → α < 1 →
      2 * Real.pi / Real.sqrt (1 - α ^ 2) < oscillationTime f x₀ α := by
  obtain ⟨δ, hδ, hunif⟩ := exists_uniform_halfOscillationTime_and_lower_bound hf
  obtain ⟨δ_dyn, hδ_dyn, hdyn⟩ := oscillationTime_eq_add_of_half_oscillation hf
  refine ⟨min δ δ_dyn, lt_min hδ hδ_dyn, fun x₀ hx₀_pos hx₀_le α hα0 hα1 ↦ ?_⟩
  have hx₀_unif : x₀ ≤ δ := hx₀_le.trans (min_le_left _ _)
  have hx₀_dyn : x₀ ≤ δ_dyn := hx₀_le.trans (min_le_right _ _)
  obtain ⟨his₁, _, hamp_pos, hamp_le, _, _, hgt1⟩ := hunif x₀ hx₀_pos hx₀_unif α hα0 hα1
  obtain ⟨his₂, hx₂_neg, _, _, _, _, hgt2⟩ :=
    hunif (halfOscillationAmp f x₀ α) hamp_pos (hamp_le.trans hx₀_unif) α hα0 hα1
  have hτ_eq := (hdyn x₀ α hx₀_pos hx₀_dyn hα0 his₁ hamp_pos hamp_le his₂ hx₂_neg).1
  rw [hτ_eq]
  have hsum : 2 * Real.pi / Real.sqrt (1 - α ^ 2) =
      Real.pi / Real.sqrt (1 - α ^ 2) + Real.pi / Real.sqrt (1 - α ^ 2) := by ring
  linarith

/-- Uniform-in-`α` dynamical decomposition of `oscillationTime` on `(0, δ] × [0, 1)` (`main.tex`
lines 59, 330): `τ(x₀, α) = τ̂(x₀, α) + τ̂(x̂₀, α)`, `IsOscillationTime f x₀ α τ`, and
`v'(τ) < 0` uniformly for all `α ∈ [0, 1)`. -/
theorem oscillationTime_uniform_eq_add {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ → ∀ α : ℝ, 0 ≤ α → α < 1 →
      oscillationTime f x₀ α =
        halfOscillationTime f x₀ α + halfOscillationTime f (halfOscillationAmp f x₀ α) α ∧
      IsOscillationTime f x₀ α (oscillationTime f x₀ α) := by
  obtain ⟨δ, hδ, hunif⟩ := exists_uniform_halfOscillationTime_and_lower_bound hf
  obtain ⟨δ_dyn, hδ_dyn, hdyn⟩ := oscillationTime_eq_add_of_half_oscillation hf
  refine ⟨min δ δ_dyn, lt_min hδ hδ_dyn, fun x₀ hx₀_pos hx₀_le α hα0 hα1 ↦ ?_⟩
  have hx₀_unif : x₀ ≤ δ := hx₀_le.trans (min_le_left _ _)
  have hx₀_dyn : x₀ ≤ δ_dyn := hx₀_le.trans (min_le_right _ _)
  obtain ⟨his₁, _, hamp_pos, hamp_le, _, _, _⟩ := hunif x₀ hx₀_pos hx₀_unif α hα0 hα1
  obtain ⟨his₂, hx₂_neg, _, _, _, _, _⟩ :=
    hunif (halfOscillationAmp f x₀ α) hamp_pos (hamp_le.trans hx₀_unif) α hα0 hα1
  have hres := hdyn x₀ α hx₀_pos hx₀_dyn hα0 his₁ hamp_pos hamp_le his₂ hx₂_neg
  exact ⟨hres.1, hres.2.1⟩

/-- Divergence of the oscillation time as `α → 1⁻` (`thm:main`, `main.tex` line 315):
`lim_{α → 1⁻} τ(x₀, α) = ∞` for any fixed small amplitude `0 < x₀ ≤ δ`. -/
theorem tendsto_oscillationTime_atTop {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      Filter.Tendsto (fun α ↦ oscillationTime f x₀ α) (nhdsWithin 1 (Iio 1)) Filter.atTop := by
  obtain ⟨δ, hδ, hlb⟩ := oscillationTime_uniform_lower_bound hf
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  have hlim_denom : Tendsto (fun α : ℝ ↦ Real.sqrt (1 - α ^ 2))
      (nhdsWithin 1 (Iio 1)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun α : ℝ ↦ Real.sqrt (1 - α ^ 2)) :=
        Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with α hα
      rw [mem_Ioi]
      exact Real.sqrt_pos.mpr (by nlinarith [hα.1, hα.2])
  have hlim_inv : Tendsto (fun α : ℝ ↦ (Real.sqrt (1 - α ^ 2))⁻¹)
      (nhdsWithin 1 (Iio 1)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hlim_denom
  have hlim_lb : Tendsto (fun α : ℝ ↦ 2 * Real.pi / Real.sqrt (1 - α ^ 2))
      (nhdsWithin 1 (Iio 1)) atTop := by
    have heq : (fun α : ℝ ↦ 2 * Real.pi / Real.sqrt (1 - α ^ 2)) =
        (fun α : ℝ ↦ (2 * Real.pi) * (Real.sqrt (1 - α ^ 2))⁻¹) := by
      ext α; rw [div_eq_mul_inv]
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop (by positivity) hlim_inv
  refine tendsto_atTop_mono' (nhdsWithin 1 (Iio 1)) ?_ hlim_lb
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with α hα
  exact (hlb x₀ hx₀_pos hx₀_le α hα.1.le hα.2).le

end

end Papers.arxiv_2101_09400

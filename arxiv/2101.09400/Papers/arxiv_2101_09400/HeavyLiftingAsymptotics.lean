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

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2101_09400.HeavyLifting

/-!
# Heavy-Lifting Lemma for Conservative Variational Velocity (`lemm: heavy-lifting`)

This module proves the sign and asymptotic bounds of Lemma 3.1 (`lemm: heavy-lifting`, `main.tex`
lines 257–308) of Jaime Arango, *Oscillation time and damping coefficients in a nonlinear
pendulum* (`arXiv:2101.09400v2`):

1. **Positivity of `X(t, x₀, 0)` on `(0, π]`** (`variationalX_conservative_pos`, `main.tex`
   lines 269–277).
2. **Fourth-order small-amplitude expansions on `[0, 2π]`** (`variationalX_conservative_O_x0`,
   `variationalX_conservative_asymptotic`, `variationalV_conservative_asymptotic`).
3. **Heavy-lifting lemma (`lemm: heavy-lifting`)**:
   `V(τ̂(x₀, 0), x₀, 0) = (3 * a * π ^ 2 / 8) * x₀ ^ 3 + O(x₀ ^ 4) > 0` for `0 < x₀ ≪ 1`
   (`variationalV_halfOscillationTime_asymptotic` and `variationalV_halfOscillationTime_pos`).
-/

namespace Papers.arxiv_2101_09400

@[expose] public section

open Set MeasureTheory

private lemma pendulumX_sq_le_three_sq {f : ℝ → ℝ} {ε₀ x₀ s : ℝ}
    (hf : ContDiff ℝ ⊤ f) (hf_half : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ 1 / 2)
    (hx0 : pendulumX f x₀ 0 0 = x₀) (hv0 : pendulumV f x₀ 0 0 = 0)
    (hsol : ∀ t ≥ 0, HasDerivAt (fun τ ↦ (pendulumX f x₀ 0 τ, pendulumV f x₀ 0 τ))
      (pendulumRHS f 0 (pendulumX f x₀ 0 t, pendulumV f x₀ 0 t)) t)
    (hx0_bound : |pendulumX f x₀ 0 0| ≤ ε₀) (hxs_bound : |pendulumX f x₀ 0 s| ≤ ε₀)
    (hs : 0 ≤ s) :
    pendulumX f x₀ 0 s ^ 2 ≤ 3 * x₀ ^ 2 := by
  have hE := energy_eq_initial_of_nonneg hf.continuous hsol hs
  have hpot := (potential_bounds_of_abs_le_half hf.continuous hf_half hxs_bound).1
  have hpot0 := (potential_bounds_of_abs_le_half hf.continuous hf_half hx0_bound).2
  simp only [pendulumEnergy_def] at hE; rw [hx0, hv0] at hE; rw [hx0] at hpot0
  have hv_nn : 0 ≤ pendulumV f x₀ 0 s ^ 2 / 2 := by positivity
  linarith

private lemma continuousOn_conservative_variational_pieces {f : ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ f) {x₀ t : ℝ}
    (hsol_xv : ∀ s ≥ 0, HasDerivAt (fun τ ↦ (pendulumX f x₀ 0 τ, pendulumV f x₀ 0 τ))
      (pendulumRHS f 0 (pendulumX f x₀ 0 s, pendulumV f x₀ 0 s)) s)
    (hsol_XV : ∀ s ≥ 0, HasDerivAt (fun τ ↦ (variationalX f x₀ 0 τ, variationalV f x₀ 0 τ))
      (variationalRHS f 0 (pendulumX f x₀ 0 s) (pendulumV f x₀ 0 s)
        (variationalX f x₀ 0 s, variationalV f x₀ 0 s)) s) :
    ContinuousOn (pendulumX f x₀ 0) (Icc 0 t) ∧
    ContinuousOn (pendulumV f x₀ 0) (Icc 0 t) ∧
    ContinuousOn (variationalX f x₀ 0) (Icc 0 t) ∧
    ContinuousOn (fun s ↦ variationalCoeff f (pendulumX f x₀ 0 s)) (Icc 0 t) := by
  have hx_c : ContinuousOn (pendulumX f x₀ 0) (Icc 0 t) :=
    fun s hs ↦ (hsol_xv s hs.1).continuousAt.fst.continuousWithinAt
  have hv_c : ContinuousOn (pendulumV f x₀ 0) (Icc 0 t) :=
    fun s hs ↦ (hsol_xv s hs.1).continuousAt.snd.continuousWithinAt
  have hX_c : ContinuousOn (variationalX f x₀ 0) (Icc 0 t) :=
    fun s hs ↦ (hsol_XV s hs.1).continuousAt.fst.continuousWithinAt
  have hG_c : ContinuousOn (fun s ↦ variationalCoeff f (pendulumX f x₀ 0 s)) (Icc 0 t) := by
    have hd : Continuous (deriv f) := hf.continuous_deriv le_top
    simp only [variationalCoeff_def]
    exact ((hx_c.mul (hd.comp_continuousOn hx_c)).add (hf.continuous.comp_continuousOn hx_c)).neg
  exact ⟨hx_c, hv_c, hX_c, hG_c⟩

/-- Positivity of `X(t, x₀, 0)` on a small interval `(0, ε)` (`main.tex` lines 270–272). -/
private lemma variationalX_conservative_pos_small {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {x₀ : ℝ} (hx₀0 : 0 < x₀)
    (hx0 : pendulumX f x₀ 0 0 = x₀) (hv0 : pendulumV f x₀ 0 0 = 0)
    (h1f : 0 < 1 + f x₀) (hB_G : ∀ s ≥ 0, |variationalCoeff f (pendulumX f x₀ 0 s)| ≤ 3 * a + 1)
    (hsol_xv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ (pendulumX f x₀ 0 s, pendulumV f x₀ 0 s))
        (pendulumRHS f 0 (pendulumX f x₀ 0 t, pendulumV f x₀ 0 t)) t) :
    ∃ ε > 0, ε < Real.pi / 2 ∧ ∀ t ∈ Ioo 0 ε, 0 < variationalX f x₀ 0 t := by
  obtain ⟨hX0, hV0, hsol_XV⟩ := exists_forward_variational_sol hf.1 x₀ 0 hsol_xv
  have ha : 0 < a := hf.2.1
  have hv_d0 : HasDerivAt (pendulumV f x₀ 0) (-x₀ * (1 + f x₀)) 0 := by
    have hd : HasDerivAt (pendulumV f x₀ 0)
        (pendulumRHS f 0 (pendulumX f x₀ 0 0, pendulumV f x₀ 0 0)).2 0 :=
      (hsol_xv 0 le_rfl).snd
    refine hd.congr_deriv ?_
    rw [pendulumRHS_def, hx0, hv0]; ring
  have hV_d0 : HasDerivAt (variationalV f x₀ 0) 0 0 := by
    have hd : HasDerivAt (variationalV f x₀ 0)
        (variationalRHS f 0 (pendulumX f x₀ 0 0) (pendulumV f x₀ 0 0)
          (variationalX f x₀ 0 0, variationalV f x₀ 0 0)).2 0 :=
      (hsol_XV 0 le_rfl).snd
    refine hd.congr_deriv ?_
    rw [variationalRHS_def, hv0, hX0, hV0]; ring
  have hlim_v : Filter.Tendsto (fun s ↦ (pendulumV f x₀ 0 s - pendulumV f x₀ 0 0) / s)
      (nhdsWithin 0 {0}ᶜ) (nhds (-x₀ * (1 + f x₀))) :=
    (hasDerivAt_iff_tendsto_slope.mp hv_d0).congr fun s ↦ by simp [slope_def_field]
  have hlim_V : Filter.Tendsto (fun s ↦ (variationalV f x₀ 0 s - variationalV f x₀ 0 0) / s)
      (nhdsWithin 0 {0}ᶜ) (nhds 0) :=
    (hasDerivAt_iff_tendsto_slope.mp hV_d0).congr fun s ↦ by simp [slope_def_field]
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim_v hlim_V
  obtain ⟨δ₁, hδ₁, hslope_v⟩ := hlim_v (x₀ * (1 + f x₀) / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hslope_V⟩ := hlim_V 1 zero_lt_one
  let B_G : ℝ := 3 * a + 1
  let ε := min (min (min δ₁ δ₂) (1 / 2)) (x₀ * (1 + f x₀) / (2 * B_G + 2))
  have hε_pos : 0 < ε := by positivity
  have hε_lt_pi2 : ε < Real.pi / 2 := by
    have : ε ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith [Real.two_le_pi]
  refine ⟨ε, hε_pos, hε_lt_pi2, fun t ht ↦ ?_⟩
  rw [(variational_conservative_eq_integral hf.1 hsol_xv ht.1.le).1]
  have hcont_int : ContinuousOn (fun s ↦ Real.sin (t - s) *
      (-2 * pendulumV f x₀ 0 s + variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s))
      (Icc 0 t) := by
    obtain ⟨_, hv_c, hX_c, hG_c⟩ :=
      continuousOn_conservative_variational_pieces hf.1 hsol_xv hsol_XV
    exact ((by fun_prop : Continuous fun s ↦ Real.sin (t - s)).continuousOn).mul
      ((continuousOn_const.mul hv_c).add (hG_c.mul hX_c))
  have h_pt_nonneg : ∀ s ∈ Ioc 0 t,
      0 ≤ Real.sin (t - s) *
        (-2 * pendulumV f x₀ 0 s +
          variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s) := by
    intro s hs
    have hs_lt_e : s < ε := hs.2.trans_lt ht.2
    have hsin_nn : 0 ≤ Real.sin (t - s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2]) (by linarith [hs.1, ht.2, hε_lt_pi2])
    have hs_d1 : dist s 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact hs_lt_e.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hs_lt_d2 : s < δ₂ :=
      hs_lt_e.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hv_slope := hslope_v hs.1.ne' hs_d1
    rw [Real.dist_eq, hv0, sub_zero] at hv_slope
    have hv_lo : -2 * pendulumV f x₀ 0 s ≥ x₀ * (1 + f x₀) * s := by
      have h1 := (abs_lt.mp hv_slope).2
      have h2 : pendulumV f x₀ 0 s / s ≤ -(x₀ * (1 + f x₀) / 2) := by linarith
      have h3 : pendulumV f x₀ 0 s ≤ -(x₀ * (1 + f x₀) / 2) * s := (div_le_iff₀ hs.1).mp h2
      linarith
    have hX_abs : |variationalX f x₀ 0 s| ≤ s ^ 2 := by
      have hV_c : ContinuousOn (variationalV f x₀ 0) (Icc 0 s) :=
        fun τ hτ ↦ (hsol_XV τ hτ.1).continuousAt.snd.continuousWithinAt
      have hftc : variationalX f x₀ 0 s - variationalX f x₀ 0 0 =
          ∫ τ in (0 : ℝ)..s, variationalV f x₀ 0 τ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ by rw [uIcc_of_le hs.1.le] at hτ; exact (hsol_XV τ hτ.1).fst)
          (hV_c.intervalIntegrable_of_Icc hs.1.le)).symm
      rw [hX0, sub_zero] at hftc
      rw [hftc]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
        (f := variationalV f x₀ 0) (C := s) fun τ hτ ↦ ?_
      · rw [sub_zero, abs_of_pos hs.1] at hb
        calc |∫ τ in (0 : ℝ)..s, variationalV f x₀ 0 τ| ≤ s * s := hb
          _ = s ^ 2 := by ring
      · rw [uIoc_of_le hs.1.le] at hτ
        rw [Real.norm_eq_abs]
        have hτ_d2 : dist τ 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact hτ.2.trans_lt hs_lt_d2
        have hVτ := hslope_V hτ.1.ne' hτ_d2
        rw [Real.dist_eq, hV0, sub_zero, sub_zero] at hVτ
        have h1 : |variationalV f x₀ 0 τ| / τ ≤ 1 := by
          have hdiv : |variationalV f x₀ 0 τ| / τ = |variationalV f x₀ 0 τ / τ| := by
            rw [abs_div, abs_of_pos hτ.1]
          rw [hdiv]
          exact abs_le.mpr ⟨(abs_lt.mp hVτ).1.le, (abs_lt.mp hVτ).2.le⟩
        have h2 : |variationalV f x₀ 0 τ| ≤ τ := by simpa using (div_le_iff₀ hτ.1).mp h1
        exact h2.trans hτ.2
    have hGX : |variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s| ≤ B_G * s ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul (hB_G s hs.1.le) hX_abs (abs_nonneg _) (by positivity)
    have hBG_s : B_G * s ≤ x₀ * (1 + f x₀) / 2 := by
      have h1 : s * (2 * B_G + 2) ≤ x₀ * (1 + f x₀) :=
        (le_div_iff₀ (by positivity)).mp (hs_lt_e.le.trans (min_le_right _ _))
      nlinarith [hs.1]
    have hterm_pos : 0 < -2 * pendulumV f x₀ 0 s +
        variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s := by
      have hlo := (abs_le.mp hGX).1
      have : B_G * s ^ 2 = (B_G * s) * s := by ring
      nlinarith [hs.1]
    exact mul_nonneg hsin_nn hterm_pos.le
  have h_mid_pos : 0 < Real.sin (t - t / 2) *
      (-2 * pendulumV f x₀ 0 (t / 2) +
        variationalCoeff f (pendulumX f x₀ 0 (t / 2)) * variationalX f x₀ 0 (t / 2)) := by
    have h0 := h_pt_nonneg (t / 2) ⟨by linarith [ht.1], by linarith [ht.1]⟩
    have hsin_pos : 0 < Real.sin (t - t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.1, ht.2, hε_lt_pi2])
    have hs_lt_e : t / 2 < ε := by linarith [ht.1, ht.2]
    have hs_d1 : dist (t / 2) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [ht.1])]
      exact hs_lt_e.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have hv_slope := hslope_v (by linarith [ht.1] : t / 2 ≠ 0) hs_d1
    rw [Real.dist_eq, hv0, sub_zero] at hv_slope
    have hv_lo : -2 * pendulumV f x₀ 0 (t / 2) ≥ x₀ * (1 + f x₀) * (t / 2) := by
      have h1 := (abs_lt.mp hv_slope).2
      have h2 : pendulumV f x₀ 0 (t / 2) / (t / 2) ≤ -(x₀ * (1 + f x₀) / 2) := by linarith
      have h3 : pendulumV f x₀ 0 (t / 2) ≤ -(x₀ * (1 + f x₀) / 2) * (t / 2) :=
        (div_le_iff₀ (by linarith [ht.1])).mp h2
      linarith
    have hX_abs : |variationalX f x₀ 0 (t / 2)| ≤ (t / 2) ^ 2 := by
      have hV_c : ContinuousOn (variationalV f x₀ 0) (Icc 0 (t / 2)) :=
        fun τ hτ ↦ (hsol_XV τ hτ.1).continuousAt.snd.continuousWithinAt
      have hftc : variationalX f x₀ 0 (t / 2) - variationalX f x₀ 0 0 =
          ∫ τ in (0 : ℝ)..(t / 2), variationalV f x₀ 0 τ :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun τ hτ ↦ by rw [uIcc_of_le (by linarith [ht.1])] at hτ; exact (hsol_XV τ hτ.1).fst)
          (hV_c.intervalIntegrable_of_Icc (by linarith [ht.1]))).symm
      rw [hX0, sub_zero] at hftc
      rw [hftc]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t / 2)
        (f := variationalV f x₀ 0) (C := t / 2) fun τ hτ ↦ ?_
      · rw [sub_zero, abs_of_pos (by linarith [ht.1])] at hb
        calc |∫ τ in (0 : ℝ)..(t / 2), variationalV f x₀ 0 τ| ≤ (t / 2) * (t / 2) := hb
          _ = (t / 2) ^ 2 := by ring
      · rw [uIoc_of_le (by linarith [ht.1])] at hτ
        rw [Real.norm_eq_abs]
        have hs_d2 : t / 2 < δ₂ :=
          hs_lt_e.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        have hτ_d2 : dist τ 0 < δ₂ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; exact hτ.2.trans_lt hs_d2
        have hVτ := hslope_V hτ.1.ne' hτ_d2
        rw [Real.dist_eq, hV0, sub_zero, sub_zero] at hVτ
        have h1 : |variationalV f x₀ 0 τ| / τ ≤ 1 := by
          have hdiv : |variationalV f x₀ 0 τ| / τ = |variationalV f x₀ 0 τ / τ| := by
            rw [abs_div, abs_of_pos hτ.1]
          rw [hdiv]
          exact abs_le.mpr ⟨(abs_lt.mp hVτ).1.le, (abs_lt.mp hVτ).2.le⟩
        have h2 : |variationalV f x₀ 0 τ| ≤ τ := by simpa using (div_le_iff₀ hτ.1).mp h1
        exact h2.trans hτ.2
    have hGX : |variationalCoeff f (pendulumX f x₀ 0 (t / 2)) * variationalX f x₀ 0 (t / 2)| ≤
        B_G * (t / 2) ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul (hB_G (t / 2) (by linarith [ht.1])) hX_abs (abs_nonneg _) (by positivity)
    have hBG_s : B_G * (t / 2) ≤ x₀ * (1 + f x₀) / 2 := by
      have h1 : (t / 2) * (2 * B_G + 2) ≤ x₀ * (1 + f x₀) :=
        (le_div_iff₀ (by positivity)).mp (hs_lt_e.le.trans (min_le_right _ _))
      nlinarith [ht.1]
    have hterm_pos : 0 < -2 * pendulumV f x₀ 0 (t / 2) +
        variationalCoeff f (pendulumX f x₀ 0 (t / 2)) * variationalX f x₀ 0 (t / 2) := by
      have hlo := (abs_le.mp hGX).1
      have : B_G * (t / 2) ^ 2 = (B_G * (t / 2)) * (t / 2) := by ring
      nlinarith [ht.1]
    exact mul_pos hsin_pos hterm_pos
  refine intervalIntegral.integral_pos ht.1 hcont_int h_pt_nonneg
    ⟨t / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩, h_mid_pos⟩

/-- Positivity of `X(t, x₀, 0)` on `(0, π]` for `0 < x₀ ≪ 1` (`main.tex` lines 269–277). -/
theorem variationalX_conservative_pos {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      ∀ t ∈ Ioc 0 Real.pi, 0 < variationalX f x₀ 0 t := by
  obtain ⟨ε₀, hε₀, _, _, hε₀_le1, hloc₀⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc₀ u hu).2.1)
  obtain ⟨δ_half, hδ_half, hhalf⟩ := exists_unique_halfOscillationTime hf le_rfl zero_lt_one
  obtain ⟨δ_gt, hδ_gt, hgt⟩ := halfOscillationTime_gt hf le_rfl zero_lt_one
  obtain ⟨ε_G, hε_G, C_G, hC_G, hG_est⟩ := variationalCoeff_cubic_bound hf
  have ha : 0 < a := hf.2.1
  let δ_G : ℝ := min (min ε₀ ε_G) (min (a / (C_G + 1)) (1 / (C_G + 1)))
  have hδ_G : 0 < δ_G := lt_min (lt_min hε₀ hε_G) (lt_min (by positivity) (by positivity))
  let δ := min (min δ_stab (min δ_half δ_gt)) (δ_G / 2)
  refine ⟨δ, by positivity, fun x₀ hx₀0 hx₀ ↦ ?_⟩
  have hx₀_stab : |x₀| ≤ δ_stab := by
    rw [abs_of_nonneg hx₀0.le]
    exact hx₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hx0, hv0, hsol_xv, hbound_xv⟩ := hstab x₀ hx₀_stab 0 le_rfl
  obtain ⟨_, _, hsol_XV⟩ := exists_forward_variational_sol hf.1 x₀ 0 hsol_xv
  obtain ⟨his_half, _, _, _, _, _, _⟩ :=
    hhalf x₀ hx₀0 (hx₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hv_neg_half := his_half.2.2
  have htau_gt : Real.pi < halfOscillationTime f x₀ 0 := by
    have h := hgt x₀ hx₀0
      (hx₀.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    simpa using h
  have hv_neg_pi : ∀ s ∈ Ioc 0 Real.pi, pendulumV f x₀ 0 s < 0 :=
    fun s hs ↦ hv_neg_half s ⟨hs.1, hs.2.trans_lt htau_gt⟩
  have hxs_dG : ∀ s ≥ 0, |pendulumX f x₀ 0 s| ≤ δ_G := by
    intro s hs
    have hx_sq : pendulumX f x₀ 0 s ^ 2 ≤ 3 * x₀ ^ 2 :=
      pendulumX_sq_le_three_sq hf.1 (fun u hu ↦ (hloc₀ u hu).2.1) hx0 hv0 hsol_xv
        (hbound_xv 0 le_rfl).1.le (hbound_xv s hs).1.le hs
    have hsq : pendulumX f x₀ 0 s ^ 2 ≤ (2 * x₀) ^ 2 := by nlinarith [sq_nonneg x₀]
    have habs := sq_le_sq.mp hsq
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * x₀)] at habs
    exact habs.trans (by linarith [hx₀.trans (min_le_right _ _)])
  have hG_prop : ∀ s ≥ 0,
      0 ≤ variationalCoeff f (pendulumX f x₀ 0 s) ∧
      |variationalCoeff f (pendulumX f x₀ 0 s)| ≤ 3 * a + 1 := by
    intro s hs
    set xs := pendulumX f x₀ 0 s
    have hrem := hG_est xs ((hxs_dG s hs).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hxs_le1 : |xs| ≤ 1 :=
      ((hxs_dG s hs).trans ((min_le_left _ _).trans (min_le_left _ _))).trans hε₀_le1
    have hCG1 : C_G * |xs| ≤ a := by
      have h1 : |xs| * (C_G + 1) ≤ a := (le_div_iff₀ (by positivity)).mp
        ((hxs_dG s hs).trans ((min_le_right _ _).trans (min_le_left _ _)))
      nlinarith [abs_nonneg xs]
    have hCG2 : C_G * |xs| ≤ 1 := by
      have h1 : |xs| * (C_G + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp
        ((hxs_dG s hs).trans ((min_le_right _ _).trans (min_le_right _ _)))
      nlinarith [abs_nonneg xs]
    have hpow3 : |xs| ^ 3 = |xs| * xs ^ 2 := by rw [← sq_abs]; ring
    have hlo := (abs_le.mp hrem).1
    have hhi := (abs_le.mp hrem).2
    have hxs_sq1 : xs ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg xs]
    refine ⟨?_, ?_⟩
    · have : C_G * |xs| ^ 3 ≤ a * xs ^ 2 := by
        rw [hpow3]
        calc C_G * (|xs| * xs ^ 2) = (C_G * |xs|) * xs ^ 2 := by ring
          _ ≤ a * xs ^ 2 := by gcongr
      linarith [sq_nonneg xs]
    · have : C_G * |xs| ^ 3 ≤ 1 := by
        rw [hpow3]
        calc C_G * (|xs| * xs ^ 2) = (C_G * |xs|) * xs ^ 2 := by ring
          _ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
      have hpos_G : 0 ≤ variationalCoeff f xs := by
        have : C_G * |xs| ^ 3 ≤ a * xs ^ 2 := by
          rw [hpow3]
          calc C_G * (|xs| * xs ^ 2) = (C_G * |xs|) * xs ^ 2 := by ring
            _ ≤ a * xs ^ 2 := by gcongr
        linarith [sq_nonneg xs]
      rw [abs_of_nonneg hpos_G]
      nlinarith [sq_nonneg xs]
  have hx₀_ε₀ : |x₀| ≤ ε₀ := by
    have := hxs_dG 0 le_rfl; rw [hx0] at this
    exact this.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨ε, hε, hε_pi2, hX_small⟩ := variationalX_conservative_pos_small hf hx₀0 hx0 hv0
    (hloc₀ x₀ hx₀_ε₀).2.2.1 (fun s hs ↦ (hG_prop s hs).2) hsol_xv
  intro t ht
  rcases lt_or_ge t ε with hlt | hge
  · exact hX_small t ⟨ht.1, hlt⟩
  · by_contra hle
    push Not at hle
    let S : Set ℝ := Icc (ε / 2) Real.pi ∩ {s | variationalX f x₀ 0 s ≤ 0}
    have hS_ne : S.Nonempty := ⟨t, ⟨by linarith, ht.2⟩, hle⟩
    have hS_bdd : BddBelow S := ⟨ε / 2, fun s hs ↦ hs.1.1⟩
    have hX_cont : ContinuousOn (variationalX f x₀ 0) (Icc (ε / 2) Real.pi) :=
      fun s hs ↦ (hsol_XV s (by linarith [hs.1])).continuousAt.fst.continuousWithinAt
    have hS_closed : IsClosed S :=
      hX_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    dsimp [S] at ht₀_mem
    have ht₀_pos : 0 < t₀ := by linarith [ht₀_mem.1.1]
    have hX_pos_lt : ∀ s ∈ Ioo 0 t₀, 0 < variationalX f x₀ 0 s := by
      intro s hs
      rcases lt_or_ge s ε with hlt_e | hge_e
      · exact hX_small s ⟨hs.1, hlt_e⟩
      · by_contra hnot
        push Not at hnot
        have : t₀ ≤ s := csInf_le hS_bdd ⟨⟨by linarith, hs.2.le.trans ht₀_mem.1.2⟩, hnot⟩
        linarith [hs.2]
    have hcont_int : ContinuousOn (fun s ↦ Real.sin (t₀ - s) *
        (-2 * pendulumV f x₀ 0 s + variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s))
        (Icc 0 t₀) := by
      obtain ⟨_, hv_c, hX_c, hG_c⟩ :=
        continuousOn_conservative_variational_pieces hf.1 hsol_xv hsol_XV
      exact ((by fun_prop : Continuous fun s ↦ Real.sin (t₀ - s)).continuousOn).mul
        ((continuousOn_const.mul hv_c).add (hG_c.mul hX_c))
    have h_int_pos : 0 < ∫ s in (0 : ℝ)..t₀, Real.sin (t₀ - s) *
        (-2 * pendulumV f x₀ 0 s +
          variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s) := by
      refine intervalIntegral.integral_pos ht₀_pos hcont_int (fun s hs ↦ ?_)
        ⟨t₀ / 2, ⟨by linarith, by linarith⟩, ?_⟩
      · rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · simp
        · have hsin : 0 < Real.sin (t₀ - s) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.1, ht₀_mem.1.2])
          have hv : pendulumV f x₀ 0 s < 0 := hv_neg_pi s ⟨hs.1, hs.2.trans ht₀_mem.1.2⟩
          have hGX : 0 ≤ variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s :=
            mul_nonneg (hG_prop s hs.1.le).1 (hX_pos_lt s ⟨hs.1, hlt⟩).le
          exact (mul_pos hsin (by linarith)).le
      · have hsin : 0 < Real.sin (t₀ - t₀ / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht₀_mem.1.2])
        have hv : pendulumV f x₀ 0 (t₀ / 2) < 0 :=
          hv_neg_pi (t₀ / 2) ⟨by linarith, by linarith [ht₀_mem.1.2]⟩
        have hGX : 0 ≤ variationalCoeff f (pendulumX f x₀ 0 (t₀ / 2)) *
            variationalX f x₀ 0 (t₀ / 2) :=
          mul_nonneg (hG_prop (t₀ / 2) (by linarith)).1
            (hX_pos_lt (t₀ / 2) ⟨by linarith, by linarith⟩).le
        exact mul_pos hsin (by linarith)
    have ht₀_le : variationalX f x₀ 0 t₀ ≤ 0 := ht₀_mem.2
    rw [(variational_conservative_eq_integral hf.1 hsol_xv ht₀_pos.le).1] at ht₀_le
    linarith

/-! ### 4. Small-Amplitude Conservative Variational Asymptotics on `[0, 2π]` -/

/-- Linear `O(x₀)` Gronwall bound on `(X(t, x₀, 0), V(t, x₀, 0))` for `t ∈ [0, 2π]`. -/
theorem variationalX_conservative_O_x0 {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∃ C₁ ≥ 0, ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ δ → ∀ t ∈ Icc 0 (2 * Real.pi),
      |variationalX f x₀ 0 t| ≤ C₁ * x₀ ∧ |variationalV f x₀ 0 t| ≤ C₁ * x₀ := by
  obtain ⟨ε₀, hε₀, _, _, hε₀_le1, hloc₀⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc₀ u hu).2.1)
  obtain ⟨ε_G, hε_G, C_G, hC_G, hG_est⟩ := variationalCoeff_cubic_bound hf
  have ha : 0 < a := hf.2.1
  let δ := min δ_stab (min (min ε₀ ε_G) (1 / (C_G + 1)) / 2)
  let K : ℝ := 1 + (3 * a + 1)
  have hK_pos : 0 < K := by positivity
  let C₁ : ℝ := (2 * Real.sqrt 3) * (Real.exp (K * (2 * Real.pi)) - 1) / K
  have hC₁_nn : 0 ≤ C₁ := by
    have hexp : 1 ≤ Real.exp (K * (2 * Real.pi)) := Real.one_le_exp (by positivity)
    positivity
  refine ⟨δ, by positivity, C₁, hC₁_nn, fun x₀ hx₀0 hx₀ t ht ↦ ?_⟩
  have hx₀_abs : |x₀| ≤ δ_stab := by
    rw [abs_of_nonneg hx₀0]; exact hx₀.trans (min_le_left _ _)
  obtain ⟨hx0, hv0, hsol_xv, hbound_xv⟩ := hstab x₀ hx₀_abs 0 le_rfl
  obtain ⟨hX0, hV0, hsol_XV⟩ := exists_forward_variational_sol hf.1 x₀ 0 hsol_xv
  let z (s : ℝ) : ℝ × ℝ := (variationalX f x₀ 0 s, variationalV f x₀ 0 s)
  let z' (s : ℝ) : ℝ × ℝ :=
    variationalRHS f 0 (pendulumX f x₀ 0 s) (pendulumV f x₀ 0 s) (z s)
  have hgron : ∀ s ∈ Icc 0 (2 * Real.pi),
      ‖z s‖ ≤ gronwallBound 0 K (2 * Real.sqrt 3 * x₀) (s - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := z') (K := K)
      (ε := 2 * Real.sqrt 3 * x₀) (a := 0) (b := 2 * Real.pi)
      (fun s hs ↦ (hsol_XV s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hsol_XV s hs.1).hasDerivWithinAt)
      (by dsimp [z]; simp [hX0, hV0])
      (fun s hs ↦ ?_)
    dsimp only [z', z]; rw [variationalRHS_def]; simp only [Prod.norm_def, Real.norm_eq_abs]
    have hE := energy_eq_initial_of_nonneg hf.1.continuous hsol_xv hs.1
    have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun u hu ↦ (hloc₀ u hu).2.1) (hbound_xv s hs.1).1.le).1
    have hpot0 := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun u hu ↦ (hloc₀ u hu).2.1) (hbound_xv 0 le_rfl).1.le).2
    simp only [pendulumEnergy_def] at hE; rw [hx0, hv0] at hE; rw [hx0] at hpot0
    have hxs_nn : 0 ≤ pendulumX f x₀ 0 s ^ 2 / 4 := by positivity
    have hvs_nn : 0 ≤ pendulumV f x₀ 0 s ^ 2 / 2 := by positivity
    have hvs_sq : pendulumV f x₀ 0 s ^ 2 ≤ (Real.sqrt 3 * x₀) ^ 2 := by
      calc pendulumV f x₀ 0 s ^ 2 ≤ 3 * x₀ ^ 2 := by linarith
        _ = Real.sqrt 3 ^ 2 * x₀ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = (Real.sqrt 3 * x₀) ^ 2 := by ring
    have hvs_le : |pendulumV f x₀ 0 s| ≤ Real.sqrt 3 * x₀ := by
      have h := sq_le_sq.mp hvs_sq
      rwa [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 * x₀)] at h
    have hxs_le : |pendulumX f x₀ 0 s| ≤ min (min ε₀ ε_G) (1 / (C_G + 1)) := by
      have hsq : pendulumX f x₀ 0 s ^ 2 ≤ (2 * x₀) ^ 2 := by nlinarith [sq_nonneg x₀]
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * x₀)] at habs
      exact habs.trans (by linarith [hx₀.trans (min_le_right _ _)])
    have hG_le : |variationalCoeff f (pendulumX f x₀ 0 s)| ≤ 3 * a + 1 := by
      set xs := pendulumX f x₀ 0 s
      have hrem := hG_est xs ((hxs_le.trans (min_le_left _ _)).trans (min_le_right _ _))
      have hxs1 : |xs| ≤ 1 :=
        ((hxs_le.trans (min_le_left _ _)).trans (min_le_left _ _)).trans hε₀_le1
      have hCG : C_G * |xs| ≤ 1 := by
        have h1 : |xs| * (C_G + 1) ≤ 1 :=
          (le_div_iff₀ (by positivity)).mp (hxs_le.trans (min_le_right _ _))
        nlinarith [abs_nonneg xs]
      have hpow3 : |xs| ^ 3 = |xs| * xs ^ 2 := by rw [← sq_abs]; ring
      have hxs_sq1 : xs ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg xs]
      have h1 : C_G * |xs| ^ 3 ≤ 1 := by
        rw [hpow3]
        calc C_G * (|xs| * xs ^ 2) = (C_G * |xs|) * xs ^ 2 := by ring
          _ ≤ 1 * 1 := by gcongr
          _ = 1 := one_mul 1
      have htri : |variationalCoeff f xs| ≤
          |variationalCoeff f xs - 3 * a * xs ^ 2| + 3 * a * xs ^ 2 := by
        have h := abs_sub (variationalCoeff f xs - 3 * a * xs ^ 2) (-(3 * a * xs ^ 2))
        have heq : (variationalCoeff f xs - 3 * a * xs ^ 2) - (-(3 * a * xs ^ 2)) =
            variationalCoeff f xs := by ring
        rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg xs))] at h
        exact h
      have hrem_hi := (abs_le.mp hrem).2
      nlinarith
    have h1_le : |variationalX f x₀ 0 s| ≤ max |variationalX f x₀ 0 s| |variationalV f x₀ 0 s| :=
      le_max_left _ _
    have h2_le : |variationalV f x₀ 0 s| ≤ max |variationalX f x₀ 0 s| |variationalV f x₀ 0 s| :=
      le_max_right _ _
    have hmax_nn : 0 ≤ max |variationalX f x₀ 0 s| |variationalV f x₀ 0 s| :=
      (abs_nonneg _).trans h1_le
    have hK_expand : K * max |variationalX f x₀ 0 s| |variationalV f x₀ 0 s| =
        max |variationalX f x₀ 0 s| |variationalV f x₀ 0 s| +
          (3 * a + 1) * max |variationalX f x₀ 0 s| |variationalV f x₀ 0 s| := by
      dsimp [K]; ring
    have hterm2_nn : 0 ≤ (3 * a + 1) * max |variationalX f x₀ 0 s| |variationalV f x₀ 0 s| := by
      positivity
    have hterm3_nn : 0 ≤ 2 * Real.sqrt 3 * x₀ := by positivity
    refine max_le ?_ ?_
    · rw [hK_expand]
      linarith
    · have htri1 := abs_sub (-2 * 0 * variationalV f x₀ 0 s - variationalX f x₀ 0 s -
        2 * pendulumV f x₀ 0 s) (-(variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s))
      have htri2 := abs_sub (-2 * 0 * variationalV f x₀ 0 s - variationalX f x₀ 0 s)
        (2 * pendulumV f x₀ 0 s)
      rw [mul_zero, zero_mul, zero_sub, abs_neg, abs_mul] at htri1
      rw [mul_zero, zero_mul, zero_sub, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri2
      have hrew : -2 * 0 * variationalV f x₀ 0 s - variationalX f x₀ 0 s -
          2 * pendulumV f x₀ 0 s + variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s =
          (-2 * 0 * variationalV f x₀ 0 s - variationalX f x₀ 0 s - 2 * pendulumV f x₀ 0 s) -
          (-(variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s)) := by ring
      rw [hrew, hK_expand, mul_zero, zero_mul, zero_sub]
      have hp : |variationalCoeff f (pendulumX f x₀ 0 s)| * |variationalX f x₀ 0 s| ≤
          (3 * a + 1) * max |variationalX f x₀ 0 s| |variationalV f x₀ 0 s| :=
        mul_le_mul hG_le h1_le (abs_nonneg _) (by positivity)
      linarith
  have ht_g := hgron t ht
  dsimp [gronwallBound] at ht_g
  split_ifs at ht_g with hK0
  · exact absurd hK0 hK_pos.ne'
  · rw [zero_mul, zero_add] at ht_g
    have hexp_mono : Real.exp (K * (t - 0)) - 1 ≤ Real.exp (K * (2 * Real.pi)) - 1 := by
      have : K * (t - 0) ≤ K * (2 * Real.pi) := by nlinarith [ht.1, ht.2]
      linarith [Real.exp_le_exp.mpr this]
    have hdiv_mono : (Real.exp (K * (t - 0)) - 1) / K ≤ (Real.exp (K * (2 * Real.pi)) - 1) / K :=
      div_le_div_of_nonneg_right hexp_mono hK_pos.le
    have heps_nn : 0 ≤ 2 * Real.sqrt 3 * x₀ := by positivity
    have hnorm_le : ‖z t‖ ≤ C₁ * x₀ := by
      dsimp [C₁]
      calc ‖z t‖ ≤ 2 * Real.sqrt 3 * x₀ / K * (Real.exp (K * (t - 0)) - 1) := ht_g
        _ = 2 * Real.sqrt 3 * x₀ * ((Real.exp (K * (t - 0)) - 1) / K) := by ring
        _ ≤ 2 * Real.sqrt 3 * x₀ * ((Real.exp (K * (2 * Real.pi)) - 1) / K) := by gcongr
        _ = 2 * Real.sqrt 3 * (Real.exp (K * (2 * Real.pi)) - 1) / K * x₀ := by ring
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hnorm_le
    exact ⟨(le_max_left _ _).trans hnorm_le, (le_max_right _ _).trans hnorm_le⟩

/-- Third-order leading approximation `X(t, x₀, 0) = X₁(t) + O(x₀³)` on `[0, 2π]`
(`main.tex` line 280). -/
theorem variationalX_conservative_asymptotic {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∃ C_X3 ≥ 0, ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ δ → ∀ t ∈ Icc 0 (2 * Real.pi),
      |variationalX f x₀ 0 t - varLeadingX x₀ t| ≤ C_X3 * x₀ ^ 3 := by
  obtain ⟨ε₀, hε₀, _, _, hε₀_le1, hloc₀⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc₀ u hu).2.1)
  obtain ⟨δ_rem, hδ_rem, C_rem, hC_rem, hrem⟩ :=
    conservative_small_amplitude_estimate hf (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  obtain ⟨δ_O, hδ_O, C₁, hC₁, hO⟩ := variationalX_conservative_O_x0 hf
  obtain ⟨ε_G, hε_G, C_G, hC_G, hG_est⟩ := variationalCoeff_cubic_bound hf
  have ha : 0 < a := hf.2.1
  let δ := min (min δ_stab δ_rem) (min δ_O (min (min ε₀ ε_G) (1 / (C_G + 1)) / 2))
  let C_X3 := 2 * Real.pi * (2 * C_rem + 3 * (3 * a + 1) * C₁)
  refine ⟨δ, by positivity, C_X3, by positivity, fun x₀ hx₀0 hx₀ t ht ↦ ?_⟩
  have hx₀_abs : |x₀| ≤ δ_stab := by
    rw [abs_of_nonneg hx₀0]; exact hx₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hx0, hv0, hsol_xv, hbound_xv⟩ := hstab x₀ hx₀_abs 0 le_rfl
  obtain ⟨_, _, hsol_XV⟩ := exists_forward_variational_sol hf.1 x₀ 0 hsol_xv
  have hX_int := (variational_conservative_eq_integral hf.1 hsol_xv ht.1).1
  have hX1_int := (varLeading_eq_integral x₀ t).1
  obtain ⟨_, hv_c, hX_c, hG_c⟩ :=
    continuousOn_conservative_variational_pieces hf.1 hsol_xv hsol_XV
  have hsin_c : ContinuousOn (fun s ↦ Real.sin (t - s)) (Icc 0 t) :=
    (by fun_prop : Continuous fun s ↦ Real.sin (t - s)).continuousOn
  have hdiff : variationalX f x₀ 0 t - varLeadingX x₀ t =
      ∫ s in (0 : ℝ)..t, Real.sin (t - s) *
        (-2 * (pendulumV f x₀ 0 s - (-x₀ * Real.sin s)) +
          variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s) := by
    rw [hX_int, hX1_int, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr; intro s _; ring
    · exact (hsin_c.mul ((continuousOn_const.mul hv_c).add
        (hG_c.mul hX_c))).intervalIntegrable_of_Icc ht.1
    · exact (by fun_prop : Continuous fun s ↦
        Real.sin (t - s) * (-2 * (-x₀ * Real.sin s))).intervalIntegrable 0 t
  rw [hdiff]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun s ↦ Real.sin (t - s) *
      (-2 * (pendulumV f x₀ 0 s - (-x₀ * Real.sin s)) +
        variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s))
    (C := (2 * C_rem + 3 * (3 * a + 1) * C₁) * x₀ ^ 3) fun s hs ↦ ?_
  · rw [sub_zero, abs_of_nonneg ht.1] at hb
    dsimp [C_X3]
    calc |∫ s in (0 : ℝ)..t, Real.sin (t - s) *
          (-2 * (pendulumV f x₀ 0 s - (-x₀ * Real.sin s)) +
            variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s)|
      _ ≤ (2 * C_rem + 3 * (3 * a + 1) * C₁) * x₀ ^ 3 * t := hb
      _ ≤ (2 * C_rem + 3 * (3 * a + 1) * C₁) * x₀ ^ 3 * (2 * Real.pi) := by gcongr; exact ht.2
      _ = 2 * Real.pi * (2 * C_rem + 3 * (3 * a + 1) * C₁) * x₀ ^ 3 := by ring
  · rw [uIoc_of_le ht.1] at hs
    have hs2pi : s ∈ Icc 0 (2 * Real.pi) := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hsin1 : |Real.sin (t - s)| ≤ 1 := Real.abs_sin_le_one _
    have hx₀_rem : |x₀| ≤ δ_rem := by
      rw [abs_of_nonneg hx₀0]
      exact hx₀.trans ((min_le_left _ _).trans (min_le_right _ _))
    have hR2 := (hrem x₀ hx₀_rem s hs2pi).2
    rw [conservativeRemV_def] at hR2
    rw [abs_of_nonneg hx₀0] at hR2
    have hXs := (hO x₀ hx₀0 (hx₀.trans ((min_le_right _ _).trans (min_le_left _ _))) s hs2pi).1
    have hxs_sq : pendulumX f x₀ 0 s ^ 2 ≤ 3 * x₀ ^ 2 :=
      pendulumX_sq_le_three_sq hf.1 (fun u hu ↦ (hloc₀ u hu).2.1) hx0 hv0 hsol_xv
        (hbound_xv 0 le_rfl).1.le (hbound_xv s hs.1.le).1.le hs.1.le
    have hxs_le : |pendulumX f x₀ 0 s| ≤ min (min ε₀ ε_G) (1 / (C_G + 1)) := by
      have hsq : pendulumX f x₀ 0 s ^ 2 ≤ (2 * x₀) ^ 2 := by nlinarith [sq_nonneg x₀]
      have habs := sq_le_sq.mp hsq
      rw [abs_of_nonneg (by positivity : 0 ≤ 2 * x₀)] at habs
      exact habs.trans (by linarith [hx₀.trans ((min_le_right _ _).trans (min_le_right _ _))])
    have hG_le : |variationalCoeff f (pendulumX f x₀ 0 s)| ≤ 3 * (3 * a + 1) * x₀ ^ 2 := by
      set xs := pendulumX f x₀ 0 s
      have hrem_G := hG_est xs ((hxs_le.trans (min_le_left _ _)).trans (min_le_right _ _))
      have hCG : C_G * |xs| ≤ 1 := by
        have h1 : |xs| * (C_G + 1) ≤ 1 :=
          (le_div_iff₀ (by positivity)).mp (hxs_le.trans (min_le_right _ _))
        nlinarith [abs_nonneg xs]
      have hpow3 : |xs| ^ 3 = |xs| * xs ^ 2 := by rw [← sq_abs]; ring
      have h1 : C_G * |xs| ^ 3 ≤ xs ^ 2 := by
        rw [hpow3]
        calc C_G * (|xs| * xs ^ 2) = (C_G * |xs|) * xs ^ 2 := by ring
          _ ≤ 1 * xs ^ 2 := by gcongr
          _ = xs ^ 2 := one_mul _
      have htri : |variationalCoeff f xs| ≤
          |variationalCoeff f xs - 3 * a * xs ^ 2| + 3 * a * xs ^ 2 := by
        have h := abs_sub (variationalCoeff f xs - 3 * a * xs ^ 2) (-(3 * a * xs ^ 2))
        have heq : (variationalCoeff f xs - 3 * a * xs ^ 2) - (-(3 * a * xs ^ 2)) =
            variationalCoeff f xs := by ring
        rw [heq, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (sq_nonneg xs))] at h
        exact h
      have hrem_hi := (abs_le.mp hrem_G).2
      nlinarith
    have htri := abs_add_le (-2 * (pendulumV f x₀ 0 s - (-x₀ * Real.sin s)))
      (variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s)
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul] at htri
    have hGX : |variationalCoeff f (pendulumX f x₀ 0 s)| * |variationalX f x₀ 0 s| ≤
        3 * (3 * a + 1) * C₁ * x₀ ^ 3 := by
      calc |variationalCoeff f (pendulumX f x₀ 0 s)| * |variationalX f x₀ 0 s|
        _ ≤ (3 * (3 * a + 1) * x₀ ^ 2) * (C₁ * x₀) :=
            mul_le_mul hG_le hXs (abs_nonneg _) (by positivity)
        _ = 3 * (3 * a + 1) * C₁ * x₀ ^ 3 := by ring
    have hbr : |-2 * (pendulumV f x₀ 0 s - (-x₀ * Real.sin s)) +
        variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s| ≤
        (2 * C_rem + 3 * (3 * a + 1) * C₁) * x₀ ^ 3 := by linarith
    calc |Real.sin (t - s)| * |-2 * (pendulumV f x₀ 0 s - (-x₀ * Real.sin s)) +
          variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s|
      _ ≤ 1 * ((2 * C_rem + 3 * (3 * a + 1) * C₁) * x₀ ^ 3) :=
          mul_le_mul hsin1 hbr (abs_nonneg _) zero_le_one
      _ = (2 * C_rem + 3 * (3 * a + 1) * C₁) * x₀ ^ 3 := one_mul _

/-- Fourth-order conservative variational velocity expansion on `[0, 2π]`:
`V(t, x₀, 0) = V₁(t) + V₂(t) + V₃(t) + O(x₀⁴)`. -/
theorem variationalV_conservative_asymptotic {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∃ C_V4 ≥ 0, ∀ x₀ : ℝ, 0 ≤ x₀ → x₀ ≤ δ → ∀ t ∈ Icc 0 (2 * Real.pi),
      |variationalV f x₀ 0 t - (varLeadingV x₀ t + varSecondV a x₀ t + varThirdV a x₀ t)| ≤
        C_V4 * x₀ ^ 4 := by
  obtain ⟨ε₀, hε₀, _, _, hε₀_le1, hloc₀⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, _, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc₀ u hu).2.1)
  obtain ⟨δ_rem, hδ_rem, C_rem, hC_rem, hrem⟩ :=
    conservative_small_amplitude_estimate hf (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  obtain ⟨δ_4, hδ_4, C₄, hC₄, htraj4⟩ := conservative_fourth_order_trajectory hf
  obtain ⟨δ_O, hδ_O, C₁, hC₁, hO⟩ := variationalX_conservative_O_x0 hf
  obtain ⟨δ_X3, hδ_X3, C_X3, hC_X3, hX3⟩ := variationalX_conservative_asymptotic hf
  obtain ⟨ε_G, hε_G, C_G, hC_G, hG_est⟩ := variationalCoeff_cubic_bound hf
  have ha : 0 < a := hf.2.1
  let δ := min (min (min δ_stab δ_rem) (min δ_4 δ_O)) (min δ_X3 (min ε₀ ε_G / 2))
  let B_V4 : ℝ := 2 * C₄ + 9 * C_G * C₁ + 3 * a * C_rem * (Real.sqrt 3 + 1) * C₁ + 3 * a * C_X3
  let C_V4 : ℝ := 2 * Real.pi * B_V4
  refine ⟨δ, by positivity, C_V4, by positivity, fun x₀ hx₀0 hx₀ t ht ↦ ?_⟩
  have hx₀_abs : |x₀| ≤ δ_stab := by
    rw [abs_of_nonneg hx₀0]
    exact hx₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hx0, hv0, hsol_xv, hbound_xv⟩ := hstab x₀ hx₀_abs 0 le_rfl
  obtain ⟨_, _, hsol_XV⟩ := exists_forward_variational_sol hf.1 x₀ 0 hsol_xv
  have hV_int := (variational_conservative_eq_integral hf.1 hsol_xv ht.1).2
  have hV1_int := (varLeading_eq_integral x₀ t).2
  have hV2_int := varSecondV_eq_integral a x₀ t
  have hV3_int := (cubic_and_varThirdV_eq_integral a x₀ t).2.2
  obtain ⟨_, hv_c, hX_c, hG_c⟩ :=
    continuousOn_conservative_variational_pieces hf.1 hsol_xv hsol_XV
  let Δ (s : ℝ) : ℝ :=
    -2 * (pendulumV f x₀ 0 s - (-x₀ * Real.sin s + a * x₀ ^ 3 * conservativeCubicV s)) +
      (variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s -
        3 * a * x₀ ^ 2 * Real.cos s ^ 2 * varLeadingX x₀ s)
  have hcos_c : ContinuousOn (fun s ↦ Real.cos (t - s)) (Icc 0 t) :=
    (by fun_prop : Continuous fun s ↦ Real.cos (t - s)).continuousOn
  have hdiff : variationalV f x₀ 0 t -
      (varLeadingV x₀ t + varSecondV a x₀ t + varThirdV a x₀ t) =
      ∫ s in (0 : ℝ)..t, Real.cos (t - s) * Δ s := by
    rw [hV_int, hV1_int, hV2_int, hV3_int, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    have hi0 : IntervalIntegrable
        (fun s ↦ Real.cos (t - s) * (-2 * pendulumV f x₀ 0 s +
          variationalCoeff f (pendulumX f x₀ 0 s) * variationalX f x₀ 0 s))
        volume 0 t :=
      (hcos_c.mul ((continuousOn_const.mul hv_c).add
        (hG_c.mul hX_c))).intervalIntegrable_of_Icc ht.1
    have hi1 : IntervalIntegrable (fun s ↦ Real.cos (t - s) * (-2 * (-x₀ * Real.sin s)))
        volume 0 t :=
      (by fun_prop : Continuous fun s ↦
        Real.cos (t - s) * (-2 * (-x₀ * Real.sin s))).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable
        (fun s ↦ (3 * a * x₀ ^ 2) * (Real.cos (t - s) * Real.cos s ^ 2 * varLeadingX x₀ s))
        volume 0 t :=
      (by simp only [varLeadingX_def]; fun_prop : Continuous fun s ↦
        (3 * a * x₀ ^ 2) * (Real.cos (t - s) * Real.cos s ^ 2 *
          varLeadingX x₀ s)).intervalIntegrable 0 t
    have hi3 : IntervalIntegrable
        (fun s ↦ (-2 * a * x₀ ^ 3) * (Real.cos (t - s) * conservativeCubicV s))
        volume 0 t :=
      (by simp only [conservativeCubicV_def]; fun_prop : Continuous fun s ↦
        (-2 * a * x₀ ^ 3) * (Real.cos (t - s) * conservativeCubicV s)).intervalIntegrable 0 t
    rw [← intervalIntegral.integral_add hi1 hi2,
      ← intervalIntegral.integral_add (hi1.add hi2) hi3,
      ← intervalIntegral.integral_sub hi0 ((hi1.add hi2).add hi3)]
    apply intervalIntegral.integral_congr; intro s _; dsimp [Δ]; ring
  rw [hdiff]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
    (f := fun s ↦ Real.cos (t - s) * Δ s) (C := B_V4 * x₀ ^ 4) fun s hs ↦ ?_
  · rw [sub_zero, abs_of_nonneg ht.1] at hb
    dsimp [C_V4]
    calc |∫ s in (0 : ℝ)..t, Real.cos (t - s) * Δ s|
      _ ≤ B_V4 * x₀ ^ 4 * t := hb
      _ ≤ B_V4 * x₀ ^ 4 * (2 * Real.pi) := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      _ = 2 * Real.pi * B_V4 * x₀ ^ 4 := by ring
  · rw [uIoc_of_le ht.1] at hs
    have hs2pi : s ∈ Icc 0 (2 * Real.pi) := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hcos1 : |Real.cos (t - s)| ≤ 1 := Real.abs_cos_le_one _
    have hx₀_le1 : x₀ ≤ 1 := by
      have h0 := (hbound_xv 0 le_rfl).1.le.trans hε₀_le1
      rwa [hx0, abs_of_nonneg hx₀0] at h0
    have hv4 := (htraj4 x₀ hx₀0 (hx₀.trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))) s hs2pi).2
    have hXs := (hO x₀ hx₀0 (hx₀.trans ((min_le_left _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) s hs2pi).1
    have hX3s := hX3 x₀ hx₀0 (hx₀.trans ((min_le_right _ _).trans (min_le_left _ _))) s hs2pi
    have hx₀_rem : |x₀| ≤ δ_rem := by
      rw [abs_of_nonneg hx₀0]
      exact hx₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hR1 := (hrem x₀ hx₀_rem s hs2pi).1
    rw [conservativeRemX_def] at hR1
    rw [abs_of_nonneg hx₀0] at hR1
    set xs := pendulumX f x₀ 0 s
    have hxs_le : |xs| ≤ Real.sqrt 3 * x₀ := by
      have hxs_sq : xs ^ 2 ≤ 3 * x₀ ^ 2 :=
        pendulumX_sq_le_three_sq hf.1 (fun u hu ↦ (hloc₀ u hu).2.1) hx0 hv0 hsol_xv
          (hbound_xv 0 le_rfl).1.le (hbound_xv s hs.1.le).1.le hs.1.le
      have hsq : xs ^ 2 ≤ (Real.sqrt 3 * x₀) ^ 2 := by
        calc xs ^ 2 ≤ 3 * x₀ ^ 2 := hxs_sq
          _ = Real.sqrt 3 ^ 2 * x₀ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ = (Real.sqrt 3 * x₀) ^ 2 := by ring
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 * x₀)] at habs
    have hxs_εG : |xs| ≤ ε_G := by
      have h1 : Real.sqrt 3 ≤ 2 := by
        nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have h2 : 2 * x₀ ≤ min ε₀ ε_G := by
        linarith [hx₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
      have h3 : Real.sqrt 3 * x₀ ≤ 2 * x₀ := mul_le_mul_of_nonneg_right h1 hx₀0
      exact hxs_le.trans (h3.trans (h2.trans (min_le_right _ _)))
    have hrem_G := hG_est xs hxs_εG
    have hpow3_xs : |xs| ^ 3 ≤ 9 * x₀ ^ 3 := by
      have h3 : Real.sqrt 3 ^ 3 ≤ 9 := by
        have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs3_le : Real.sqrt 3 ≤ 3 := by
          nlinarith [Real.sqrt_nonneg 3]
        calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
          _ ≤ 3 * 3 := mul_le_mul hs3.le hs3_le (Real.sqrt_nonneg 3) zero_le_three
          _ = 9 := by norm_num
      calc |xs| ^ 3 ≤ (Real.sqrt 3 * x₀) ^ 3 := pow_le_pow_left₀ (abs_nonneg xs) hxs_le 3
        _ = Real.sqrt 3 ^ 3 * x₀ ^ 3 := by ring
        _ ≤ 9 * x₀ ^ 3 := mul_le_mul_of_nonneg_right h3 (by positivity)
    have hsplit : variationalCoeff f xs * variationalX f x₀ 0 s -
        3 * a * x₀ ^ 2 * Real.cos s ^ 2 * varLeadingX x₀ s =
        (variationalCoeff f xs - 3 * a * xs ^ 2) * variationalX f x₀ 0 s +
          3 * a * (xs - x₀ * Real.cos s) * (xs + x₀ * Real.cos s) * variationalX f x₀ 0 s +
          3 * a * x₀ ^ 2 * Real.cos s ^ 2 * (variationalX f x₀ 0 s - varLeadingX x₀ s) := by ring
    have hb1 : |(variationalCoeff f xs - 3 * a * xs ^ 2) * variationalX f x₀ 0 s| ≤
        9 * C_G * C₁ * x₀ ^ 4 := by
      rw [abs_mul]
      calc |variationalCoeff f xs - 3 * a * xs ^ 2| * |variationalX f x₀ 0 s|
        _ ≤ (C_G * (9 * x₀ ^ 3)) * (C₁ * x₀) :=
            mul_le_mul (hrem_G.trans (mul_le_mul_of_nonneg_left hpow3_xs hC_G))
              hXs (abs_nonneg _) (by positivity)
        _ = 9 * C_G * C₁ * x₀ ^ 4 := by ring
    have hb2 : |3 * a * (xs - x₀ * Real.cos s) * (xs + x₀ * Real.cos s) *
        variationalX f x₀ 0 s| ≤ 3 * a * C_rem * (Real.sqrt 3 + 1) * C₁ * x₀ ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 3 * a)]
      have hsum_le : |xs + x₀ * Real.cos s| ≤ (Real.sqrt 3 + 1) * x₀ := by
        have h1 := abs_add_le xs (x₀ * Real.cos s)
        rw [abs_mul, abs_of_nonneg hx₀0] at h1
        have hc1 : x₀ * |Real.cos s| ≤ x₀ * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) hx₀0
        linarith
      calc 3 * a * |xs - x₀ * Real.cos s| * |xs + x₀ * Real.cos s| * |variationalX f x₀ 0 s|
        _ ≤ 3 * a * (C_rem * x₀ ^ 3) * ((Real.sqrt 3 + 1) * x₀) * (C₁ * x₀) := by
            refine mul_le_mul (mul_le_mul
              (mul_le_mul_of_nonneg_left hR1 (by positivity))
              hsum_le (abs_nonneg _) (by positivity))
              hXs (abs_nonneg _) (by positivity)
        _ = (3 * a * C_rem * (Real.sqrt 3 + 1) * C₁) * x₀ ^ 4 * x₀ := by ring
        _ ≤ (3 * a * C_rem * (Real.sqrt 3 + 1) * C₁) * x₀ ^ 4 * 1 :=
            mul_le_mul_of_nonneg_left hx₀_le1 (by positivity)
        _ = 3 * a * C_rem * (Real.sqrt 3 + 1) * C₁ * x₀ ^ 4 := by ring
    have hb3 : |3 * a * x₀ ^ 2 * Real.cos s ^ 2 * (variationalX f x₀ 0 s - varLeadingX x₀ s)| ≤
        3 * a * C_X3 * x₀ ^ 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * a * x₀ ^ 2), abs_pow]
      have hc2 : |Real.cos s| ^ 2 ≤ 1 := by
        calc |Real.cos s| ^ 2 = |Real.cos s| * |Real.cos s| := sq _
          _ ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one s) (Real.abs_cos_le_one s)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc 3 * a * x₀ ^ 2 * |Real.cos s| ^ 2 * |variationalX f x₀ 0 s - varLeadingX x₀ s|
        _ ≤ 3 * a * x₀ ^ 2 * 1 * (C_X3 * x₀ ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hc2 (by positivity))
              hX3s (abs_nonneg _) (by positivity)
        _ = (3 * a * C_X3) * x₀ ^ 4 * x₀ := by ring
        _ ≤ (3 * a * C_X3) * x₀ ^ 4 * 1 :=
            mul_le_mul_of_nonneg_left hx₀_le1 (by positivity)
        _ = 3 * a * C_X3 * x₀ ^ 4 := by ring
    have hΔ_le : |Δ s| ≤ B_V4 * x₀ ^ 4 := by
      dsimp [Δ]
      have ht_a := abs_add_le
        (-2 * (pendulumV f x₀ 0 s - (-x₀ * Real.sin s + a * x₀ ^ 3 * conservativeCubicV s)))
        (variationalCoeff f xs * variationalX f x₀ 0 s -
          3 * a * x₀ ^ 2 * Real.cos s ^ 2 * varLeadingX x₀ s)
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht_a
      rw [hsplit] at ht_a
      have ht_b := abs_add_le
        ((variationalCoeff f xs - 3 * a * xs ^ 2) * variationalX f x₀ 0 s +
          3 * a * (xs - x₀ * Real.cos s) * (xs + x₀ * Real.cos s) * variationalX f x₀ 0 s)
        (3 * a * x₀ ^ 2 * Real.cos s ^ 2 * (variationalX f x₀ 0 s - varLeadingX x₀ s))
      have ht_c := abs_add_le
        ((variationalCoeff f xs - 3 * a * xs ^ 2) * variationalX f x₀ 0 s)
        (3 * a * (xs - x₀ * Real.cos s) * (xs + x₀ * Real.cos s) * variationalX f x₀ 0 s)
      dsimp [B_V4]
      change |-2 * (pendulumV f x₀ 0 s - (-x₀ * Real.sin s + a * x₀ ^ 3 * conservativeCubicV s)) +
        (variationalCoeff f xs * variationalX f x₀ 0 s -
          3 * a * x₀ ^ 2 * Real.cos s ^ 2 * varLeadingX x₀ s)| ≤
        (2 * C₄ + 9 * C_G * C₁ + 3 * a * C_rem * (Real.sqrt 3 + 1) * C₁ + 3 * a * C_X3) * x₀ ^ 4
      rw [hsplit]
      linarith
    calc |Real.cos (t - s)| * |Δ s| ≤ 1 * (B_V4 * x₀ ^ 4) :=
          mul_le_mul hcos1 hΔ_le (abs_nonneg _) zero_le_one
      _ = B_V4 * x₀ ^ 4 := one_mul _

/-! ### 5. Heavy-Lifting Lemma (`lemm: heavy-lifting`) -/

private lemma abs_sin_sub_self_le_sq (u : ℝ) : |Real.sin u - u| ≤ u ^ 2 := by
  have h1 : Real.sin u - u = ∫ s in (0 : ℝ)..u, (Real.cos s - 1) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ (Real.hasDerivAt_sin s).sub (hasDerivAt_id s))
      ((Real.continuous_cos.sub continuous_const).intervalIntegrable 0 u)
    simpa using this.symm
  rw [h1]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := u)
    (f := fun s ↦ Real.cos s - 1) (C := |u|) fun s hs ↦ ?_
  · rw [sub_zero] at hb
    calc |∫ s in (0 : ℝ)..u, (Real.cos s - 1)| ≤ |u| * |u| := hb
      _ = u ^ 2 := by rw [← sq, sq_abs]
  · rw [Real.norm_eq_abs]
    have h2 : Real.cos s - 1 = ∫ τ in (0 : ℝ)..s, (-Real.sin τ) := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun τ _ ↦ (Real.hasDerivAt_cos τ).sub_const 1)
        (Real.continuous_sin.neg.intervalIntegrable 0 s)
      simpa using this.symm
    rw [h2]
    have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := fun τ ↦ -Real.sin τ) (C := 1)
      fun τ _ ↦ by rw [Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one τ
    rw [sub_zero, one_mul] at hb2
    have hs_le : |s| ≤ |u| := by
      rcases le_total 0 u with hu0 | hu0
      · rw [uIoc_of_le hu0] at hs; rw [abs_of_nonneg hs.1.le, abs_of_nonneg hu0]; exact hs.2
      · rw [uIoc_of_ge hu0] at hs; rw [abs_of_nonpos hs.2, abs_of_nonpos hu0]; linarith [hs.1]
    exact hb2.trans hs_le

/-- Exact fourth-order asymptotic expansion of `V(τ̂(x₀, 0), x₀, 0)` (`lemm: heavy-lifting`):
`V(τ̂(x₀, 0), x₀, 0) = (3 * a * π ^ 2 / 8) * x₀ ^ 3 + O(x₀ ^ 4)` as `x₀ → 0⁺`. -/
theorem variationalV_halfOscillationTime_asymptotic {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∃ C_HL ≥ 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      |variationalV f x₀ 0 (halfOscillationTime f x₀ 0) -
        (3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3| ≤ C_HL * x₀ ^ 4 := by
  obtain ⟨δ_tau, hδ_tau, K_tau, hK_tau⟩ := halfOscillationTime_conservative_asymptotic hf
  obtain ⟨δ_gt, hδ_gt, hgt⟩ := halfOscillationTime_gt hf le_rfl zero_lt_one
  obtain ⟨δ_V, hδ_V, C_V4, hC_V4, hV4⟩ := variationalV_conservative_asymptotic hf
  have ha : 0 < a := hf.2.1
  let P (s : ℝ) : ℝ :=
    -(1 / 32) * (6 * s ^ 2 + 5) * Real.cos s - (3 / 32) * s * Real.sin (3 * s) -
      (1 / 16) * s * Real.sin s - (17 / 128) * Real.cos (3 * s) + (37 / 128) * Real.cos s
  let W' (s : ℝ) : ℝ :=
    (3 / 32) * s ^ 2 * Real.cos s + (9 / 256) * Real.cos s +
      (17 / 64) * s * Real.sin s - (9 / 256) * Real.cos (3 * s)
  have hP_cinf : ContDiff ℝ ⊤ P := by
    have h3 : ContDiff ℝ ⊤ (fun s : ℝ ↦ 3 * s) := contDiff_const.mul contDiff_id
    dsimp [P]; fun_prop
  have hW'_cinf : ContDiff ℝ ⊤ W' := by
    have h3 : ContDiff ℝ ⊤ (fun s : ℝ ↦ 3 * s) := contDiff_const.mul contDiff_id
    dsimp [W']; fun_prop
  obtain ⟨M_P, hM_P⟩ := isCompact_Icc (a := 0) (b := 2 * Real.pi).exists_bound_of_continuousOn
    (continuous_abs.comp (hP_cinf.continuous_deriv le_top)).continuousOn
  obtain ⟨M_W, hM_W⟩ := isCompact_Icc (a := 0) (b := 2 * Real.pi).exists_bound_of_continuousOn
    (continuous_abs.comp (hW'_cinf.continuous_deriv le_top)).continuousOn
  let L_P : ℝ := max M_P 0
  let L_W : ℝ := max M_W 0
  have hP_lip : LipschitzOnWith ⟨L_P, le_max_right _ _⟩ P (Icc 0 (2 * Real.pi)) := by
    refine (convex_Icc 0 (2 * Real.pi)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun s _ ↦ (hP_cinf.differentiable (by simp)).differentiableAt) (fun s hs ↦ ?_)
    have hm := hM_P s hs; dsimp only [Function.comp_apply] at hm
    rw [Real.norm_eq_abs, abs_abs] at hm; exact hm.trans (le_max_left _ _)
  have hW_lip : LipschitzOnWith ⟨L_W, le_max_right _ _⟩ W' (Icc 0 (2 * Real.pi)) := by
    refine (convex_Icc 0 (2 * Real.pi)).lipschitzOnWith_of_nnNorm_deriv_le
      (fun s _ ↦ (hW'_cinf.differentiable (by simp)).differentiableAt) (fun s hs ↦ ?_)
    have hm := hM_W s hs; dsimp only [Function.comp_apply] at hm
    rw [Real.norm_eq_abs, abs_abs] at hm; exact hm.trans (le_max_left _ _)
  let K_t : ℝ := max K_tau 0
  let B_d : ℝ := 3 * a * Real.pi / 8 + K_t
  let δ := min (min (min δ_tau δ_gt) δ_V) (min 1 (Real.pi / (B_d + 1)))
  let C_HL : ℝ := C_V4 + K_t * Real.pi + (2 * Real.pi + 1) * B_d ^ 2 +
    (3 * a * L_P + 2 * a * L_W) * B_d
  refine ⟨δ, by positivity, C_HL, by positivity, fun x₀ hx₀0 hx₀ ↦ ?_⟩
  have hx₀1 : x₀ ≤ 1 := hx₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  set τ_h := halfOscillationTime f x₀ 0
  have htau_gt : Real.pi < τ_h := by
    have h := hgt x₀ hx₀0
      (hx₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
    simpa [τ_h] using h
  have htau_est := hK_tau x₀ hx₀0
    (hx₀.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  let d := τ_h - Real.pi
  have hd_pos : 0 < d := sub_pos.mpr htau_gt
  have hd_asymp : |d - (3 * a * Real.pi / 8) * x₀ ^ 2| ≤ K_t * x₀ ^ 4 := by
    have heq : d - (3 * a * Real.pi / 8) * x₀ ^ 2 =
        τ_h - (Real.pi + 3 * a * Real.pi / 8 * x₀ ^ 2) := by dsimp [d]; ring
    rw [heq]
    exact htau_est.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hd_le : d ≤ B_d * x₀ ^ 2 := by
    have h1 := (abs_le.mp hd_asymp).2
    have hx2_le1 : x₀ ^ 2 ≤ 1 := by nlinarith
    have hx4 : x₀ ^ 4 ≤ x₀ ^ 2 := by
      calc x₀ ^ 4 = x₀ ^ 2 * x₀ ^ 2 := by ring
        _ ≤ x₀ ^ 2 * 1 := by gcongr
        _ = x₀ ^ 2 := mul_one _
    dsimp [B_d]; nlinarith [le_max_right K_tau 0]
  have hd_le_pi : d ≤ Real.pi := by
    have h1 : x₀ ^ 2 * (B_d + 1) ≤ Real.pi :=
      (le_div_iff₀ (by positivity)).mp
        (by nlinarith [hx₀.trans ((min_le_right _ _).trans (min_le_right _ _))])
    nlinarith [sq_nonneg x₀]
  have htau_mem : τ_h ∈ Icc 0 (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by dsimp [d] at hd_le_pi; linarith⟩
  have hpi_mem : Real.pi ∈ Icc 0 (2 * Real.pi) :=
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hV_t := hV4 x₀ hx₀0.le (hx₀.trans ((min_le_left _ _).trans (min_le_right _ _))) τ_h htau_mem
  have hsin_tau : Real.sin τ_h = -Real.sin d := by
    have : τ_h = d + Real.pi := by dsimp [d]; ring
    rw [this, Real.sin_add_pi]
  have hV1_id : varLeadingV x₀ τ_h + (3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3 =
      -x₀ * Real.pi * (d - (3 * a * Real.pi / 8) * x₀ ^ 2) -
        x₀ * (Real.pi + d) * (Real.sin d - d) - x₀ * d ^ 2 := by
    have htau_eq : τ_h = Real.pi + d := by dsimp [d]; ring
    rw [varLeadingV_def, hsin_tau, htau_eq]; ring
  have hV1_bound : |varLeadingV x₀ τ_h - (-(3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3)| ≤
      (K_t * Real.pi + (2 * Real.pi + 1) * B_d ^ 2) * x₀ ^ 4 := by
    have heq : varLeadingV x₀ τ_h - (-(3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3) =
        varLeadingV x₀ τ_h + (3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3 := by ring
    rw [heq, hV1_id]
    have htri1 := abs_sub (-x₀ * Real.pi * (d - (3 * a * Real.pi / 8) * x₀ ^ 2) -
      x₀ * (Real.pi + d) * (Real.sin d - d)) (x₀ * d ^ 2)
    have htri2 := abs_sub (-x₀ * Real.pi * (d - (3 * a * Real.pi / 8) * x₀ ^ 2))
      (x₀ * (Real.pi + d) * (Real.sin d - d))
    rw [abs_mul, abs_mul, neg_mul, neg_mul, abs_neg,
      abs_of_pos hx₀0, abs_of_pos Real.pi_pos] at htri2
    rw [abs_mul, abs_mul, abs_of_pos hx₀0,
      abs_of_pos (by linarith [Real.pi_pos] : 0 < Real.pi + d)] at htri2
    rw [abs_mul, abs_of_pos hx₀0, abs_sq] at htri1
    have hneg_assoc : -(x₀ * Real.pi * (d - (3 * a * Real.pi / 8) * x₀ ^ 2)) =
        -x₀ * Real.pi * (d - (3 * a * Real.pi / 8) * x₀ ^ 2) := by ring
    rw [hneg_assoc] at htri2
    have hsin_d := abs_sin_sub_self_le_sq d
    have ht_a : x₀ * Real.pi * |d - (3 * a * Real.pi / 8) * x₀ ^ 2| ≤ K_t * Real.pi * x₀ ^ 4 := by
      calc x₀ * Real.pi * |d - (3 * a * Real.pi / 8) * x₀ ^ 2|
        _ ≤ x₀ * Real.pi * (K_t * x₀ ^ 4) := by gcongr
        _ ≤ 1 * Real.pi * (K_t * x₀ ^ 4) := by gcongr
        _ = K_t * Real.pi * x₀ ^ 4 := by ring
    have ht_b : x₀ * (Real.pi + d) * |Real.sin d - d| ≤ 2 * Real.pi * B_d ^ 2 * x₀ ^ 4 := by
      calc x₀ * (Real.pi + d) * |Real.sin d - d|
        _ ≤ x₀ * (2 * Real.pi) * (B_d * x₀ ^ 2) ^ 2 := by
            gcongr
            · linarith
            · exact hsin_d.trans (by gcongr)
        _ = (2 * Real.pi * B_d ^ 2 * x₀) * x₀ ^ 4 := by ring
        _ ≤ (2 * Real.pi * B_d ^ 2 * 1) * x₀ ^ 4 := by gcongr
        _ = 2 * Real.pi * B_d ^ 2 * x₀ ^ 4 := by ring
    have ht_c : x₀ * d ^ 2 ≤ B_d ^ 2 * x₀ ^ 4 := by
      calc x₀ * d ^ 2 ≤ x₀ * (B_d * x₀ ^ 2) ^ 2 := by gcongr
        _ = (B_d ^ 2 * x₀) * x₀ ^ 4 := by ring
        _ ≤ (B_d ^ 2 * 1) * x₀ ^ 4 := by gcongr
        _ = B_d ^ 2 * x₀ ^ 4 := by ring
    linarith
  have hV2_bound : |varSecondV a x₀ τ_h - 9 * a * x₀ ^ 3 * Real.pi ^ 2 / 16| ≤
      3 * a * L_P * B_d * x₀ ^ 4 := by
    rw [← varSecondV_pi]
    have heq : varSecondV a x₀ τ_h - varSecondV a x₀ Real.pi =
        3 * a * x₀ ^ 3 * (P τ_h - P Real.pi) := by
      rw [varSecondV_def, varSecondV_def]; dsimp only [P]; ring
    rw [heq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3 * a * x₀ ^ 3)]
    have hlip := hP_lip.dist_le_mul τ_h htau_mem Real.pi hpi_mem
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos hd_pos] at hlip
    change |P τ_h - P Real.pi| ≤ L_P * d at hlip
    calc 3 * a * x₀ ^ 3 * |P τ_h - P Real.pi|
      _ ≤ 3 * a * x₀ ^ 3 * (L_P * (B_d * x₀ ^ 2)) := by
          gcongr; exact hlip.trans (mul_le_mul_of_nonneg_left hd_le (le_max_right _ _))
      _ = (3 * a * L_P * B_d * x₀) * x₀ ^ 4 := by ring
      _ ≤ (3 * a * L_P * B_d * 1) * x₀ ^ 4 := by gcongr
      _ = 3 * a * L_P * B_d * x₀ ^ 4 := by ring
  have hV3_bound : |varThirdV a x₀ τ_h - 3 * a * x₀ ^ 3 * Real.pi ^ 2 / 16| ≤
      2 * a * L_W * B_d * x₀ ^ 4 := by
    rw [← varThirdV_pi]
    have heq : varThirdV a x₀ τ_h - varThirdV a x₀ Real.pi =
        -2 * a * x₀ ^ 3 * (W' τ_h - W' Real.pi) := by
      rw [varThirdV_def, varThirdV_def]; dsimp only [W']; ring
    rw [heq, abs_mul, neg_mul, neg_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * a * x₀ ^ 3)]
    have hlip := hW_lip.dist_le_mul τ_h htau_mem Real.pi hpi_mem
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos hd_pos] at hlip
    change |W' τ_h - W' Real.pi| ≤ L_W * d at hlip
    calc 2 * a * x₀ ^ 3 * |W' τ_h - W' Real.pi|
      _ ≤ 2 * a * x₀ ^ 3 * (L_W * (B_d * x₀ ^ 2)) := by
          gcongr; exact hlip.trans (mul_le_mul_of_nonneg_left hd_le (le_max_right _ _))
      _ = (2 * a * L_W * B_d * x₀) * x₀ ^ 4 := by ring
      _ ≤ (2 * a * L_W * B_d * 1) * x₀ ^ 4 := by gcongr
      _ = 2 * a * L_W * B_d * x₀ ^ 4 := by ring
  have hdecomp : variationalV f x₀ 0 τ_h - (3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3 =
      (variationalV f x₀ 0 τ_h - (varLeadingV x₀ τ_h + varSecondV a x₀ τ_h + varThirdV a x₀ τ_h)) +
        (varLeadingV x₀ τ_h - (-(3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3)) +
        (varSecondV a x₀ τ_h - 9 * a * x₀ ^ 3 * Real.pi ^ 2 / 16) +
        (varThirdV a x₀ τ_h - 3 * a * x₀ ^ 3 * Real.pi ^ 2 / 16) := by ring
  rw [hdecomp]
  have h1 := abs_add_le
    ((variationalV f x₀ 0 τ_h - (varLeadingV x₀ τ_h + varSecondV a x₀ τ_h + varThirdV a x₀ τ_h)) +
      (varLeadingV x₀ τ_h - (-(3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3)) +
      (varSecondV a x₀ τ_h - 9 * a * x₀ ^ 3 * Real.pi ^ 2 / 16))
    (varThirdV a x₀ τ_h - 3 * a * x₀ ^ 3 * Real.pi ^ 2 / 16)
  have h2 := abs_add_le
    ((variationalV f x₀ 0 τ_h - (varLeadingV x₀ τ_h + varSecondV a x₀ τ_h + varThirdV a x₀ τ_h)) +
      (varLeadingV x₀ τ_h - (-(3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3)))
    (varSecondV a x₀ τ_h - 9 * a * x₀ ^ 3 * Real.pi ^ 2 / 16)
  have h3 := abs_add_le
    (variationalV f x₀ 0 τ_h - (varLeadingV x₀ τ_h + varSecondV a x₀ τ_h + varThirdV a x₀ τ_h))
    (varLeadingV x₀ τ_h - (-(3 * a * Real.pi ^ 2 / 8) * x₀ ^ 3))
  dsimp [C_HL]
  linarith

/-- Lemma 3.1 (`lemm: heavy-lifting`, `main.tex` lines 257–261): under `HasSofteningRestoringForce`,
for `0 < x₀ ≪ 1` we have `V(τ̂(x₀, 0), x₀, 0) > 0`. -/
theorem variationalV_halfOscillationTime_pos {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      0 < variationalV f x₀ 0 (halfOscillationTime f x₀ 0) := by
  obtain ⟨δ_HL, hδ_HL, C_HL, hC_HL, hHL⟩ := variationalV_halfOscillationTime_asymptotic hf
  have ha : 0 < a := hf.2.1
  let δ := min δ_HL ((3 * a * Real.pi ^ 2 / 8) / (2 * C_HL + 1))
  refine ⟨δ, by positivity, fun x₀ hx₀0 hx₀ ↦ ?_⟩
  have h1 := (abs_le.mp (hHL x₀ hx₀0 (hx₀.trans (min_le_left _ _)))).1
  have h2 : C_HL * x₀ ≤ (3 * a * Real.pi ^ 2 / 8) / 2 := by
    have hle : x₀ * (2 * C_HL + 1) ≤ 3 * a * Real.pi ^ 2 / 8 :=
      (le_div_iff₀ (by positivity)).mp (hx₀.trans (min_le_right _ _))
    nlinarith [hx₀0]
  have h3 : C_HL * x₀ ^ 4 ≤ ((3 * a * Real.pi ^ 2 / 8) / 2) * x₀ ^ 3 := by
    have : C_HL * x₀ ^ 4 = (C_HL * x₀) * x₀ ^ 3 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hpos : 0 < ((3 * a * Real.pi ^ 2 / 8) / 2) * x₀ ^ 3 := by positivity
  linarith

end

end Papers.arxiv_2101_09400


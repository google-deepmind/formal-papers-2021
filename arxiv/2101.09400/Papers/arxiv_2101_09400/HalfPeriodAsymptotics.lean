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

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2101_09400.OscillationTime

/-!
# Integral Formula, Lower Bounds, and Conservative Asymptotics for Oscillation Time

This module formalizes the integral representation and asymptotic inequalities of Section 2
(`eq:tau`, `lemm: half-tau`, and the full-period bound on `main.tex` line 207) of Jaime Arango,
*Oscillation time and damping coefficients in a nonlinear pendulum* (`arXiv:2101.09400v2`):

1. **Exact trigonometric integrals**:
   * `integral_sin_pow_four`: `∫ θ in (π / 2)..(3π / 2), sin^4 θ dθ = 3π / 8`.
   * `integral_one_div_one_add_mul_sin_two_mul`:
     `∫ θ in (π / 2)..(3π / 2), 1 / (1 + α * sin(2θ)) dθ = π / √(1 - α ^ 2)` for `|α| < 1`.
2. **Integral representation of the half-oscillation time (`eq:tau`)**:
   `halfOscillationTime_eq_integral` expresses `τ̂(x₀, α)` as an integral over `θ ∈ [π / 2, 3π / 2]`
   with `x_pol θ = r_pol θ * sin θ` (`0 < r_pol θ`).
3. **Strict nonlinear lower bounds (`lemm: half-tau` part 1 & line 207)**:
   `halfOscillationTime_gt` (`τ̂(x₀, α) > π / √(1 - α ^ 2)`) and `oscillationTime_gt`
   (`τ(x₀, α) > 2π / √(1 - α ^ 2)`).
4. **Conservative second-order expansion (`lemm: half-tau` part 2)**:
   `halfOscillationTime_conservative_asymptotic` proves
   `|τ̂(x₀, 0) - (π + (3 * a * π / 8) * x₀ ^ 2)| ≤ C * x₀ ^ 4` for small `x₀ > 0`.
-/

namespace Papers.arxiv_2101_09400

@[expose] public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology NNReal

/-! ### 1. Exact Trigonometric Integrals -/

/-- Exact value `∫_{π/2}^{3π/2} sin^4 θ dθ = 3π / 8`. -/
theorem integral_sin_pow_four :
    ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), Real.sin θ ^ 4 = 3 * Real.pi / 8 := by
  let G : ℝ → ℝ := fun θ ↦
    (3 / 8) * θ - (1 / 4) * Real.sin (2 * θ) + (1 / 32) * Real.sin (4 * θ)
  have hderiv : ∀ θ ∈ uIcc (Real.pi / 2) (3 * Real.pi / 2), HasDerivAt G (Real.sin θ ^ 4) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 8) * t) (3 / 8) θ := by
      simpa using (hasDerivAt_id θ).const_mul (3 / 8 : ℝ)
    have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
      simpa using (hasDerivAt_id' θ).const_mul (2 : ℝ)
    have h4t : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 θ := by
      simpa using (hasDerivAt_id' θ).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 / 4) * Real.sin (2 * t))
        ((1 / 4) * (Real.cos (2 * θ) * 2)) θ :=
      ((Real.hasDerivAt_sin (2 * θ)).comp θ h2t).const_mul (1 / 4)
    have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 32) * Real.sin (4 * t))
        ((1 / 32) * (Real.cos (4 * θ) * 4)) θ :=
      ((Real.hasDerivAt_sin (4 * θ)).comp θ h4t).const_mul (1 / 32)
    convert (h1.sub h2).add h3 using 1
    have hc2 : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      have hcs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      rw [Real.cos_two_mul']
      linarith
    have hc4 : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      have : 4 * θ = 2 * (2 * θ) := by ring
      rw [this, Real.cos_two_mul]
    rw [hc4, hc2]
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv ((Real.continuous_sin.pow 4).intervalIntegrable _ _)]
  dsimp [G]
  have hs1 : Real.sin (2 * (3 * Real.pi / 2)) = 0 := by
    have : 2 * (3 * Real.pi / 2) = Real.pi + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_pi]
  have hs2 : Real.sin (4 * (3 * Real.pi / 2)) = 0 := by
    have : 4 * (3 * Real.pi / 2) = ((0 + 2 * Real.pi) + 2 * Real.pi) + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_zero]
  have hs3 : Real.sin (2 * (Real.pi / 2)) = 0 := by
    have : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [this, Real.sin_pi]
  have hs4 : Real.sin (4 * (Real.pi / 2)) = 0 := by
    have : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
    rw [this, Real.sin_two_pi]
  rw [hs1, hs2, hs3, hs4]
  ring

/-- Exact integral `∫_{π/2}^{3π/2} 1 / (1 + α * sin(2θ)) dθ = π / √(1 - α^2)` for `-1 < α < 1`. -/
theorem integral_one_div_one_add_mul_sin_two_mul {α : ℝ} (hα0 : -1 < α) (hα1 : α < 1) :
    ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), 1 / (1 + α * Real.sin (2 * θ)) =
      Real.pi / underdampedFreq α := by
  have hω_pos : 0 < underdampedFreq α := underdampedFreq_pos hα1 hα0
  have hω_sq : α ^ 2 + (underdampedFreq α) ^ 2 = 1 :=
    alpha_sq_add_underdampedFreq_sq (by nlinarith)
  set ω := underdampedFreq α
  have hdenom_pos : ∀ θ : ℝ, 0 < 1 + α * Real.sin (2 * θ) := by
    intro θ
    have habs : |α * Real.sin (2 * θ)| < 1 := by
      rw [abs_mul]
      have hα_lt : |α| < 1 := abs_lt.mpr ⟨hα0, hα1⟩
      calc |α| * |Real.sin (2 * θ)| ≤ |α| * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = |α| := mul_one _
        _ < 1 := hα_lt
    linarith [(abs_lt.mp habs).1]
  have hdenom_neg_pos : ∀ θ : ℝ, 0 < 1 - α * Real.sin (2 * θ) := by
    intro θ
    have habs : |α * Real.sin (2 * θ)| < 1 := by
      rw [abs_mul]
      have hα_lt : |α| < 1 := abs_lt.mpr ⟨hα0, hα1⟩
      calc |α| * |Real.sin (2 * θ)| ≤ |α| * 1 := by gcongr; exact Real.abs_sin_le_one _
        _ = |α| := mul_one _
        _ < 1 := hα_lt
    linarith [(abs_lt.mp habs).2]
  have hdenom_sq_pos : ∀ θ : ℝ, 0 < 1 - α ^ 2 * Real.sin (2 * θ) ^ 2 := by
    intro θ
    have : 1 - α ^ 2 * Real.sin (2 * θ) ^ 2 =
        (1 + α * Real.sin (2 * θ)) * (1 - α * Real.sin (2 * θ)) := by ring
    rw [this]; exact mul_pos (hdenom_pos θ) (hdenom_neg_pos θ)
  have hshift : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), 1 / (1 + α * Real.sin (2 * θ)) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2), 1 / (1 + α * Real.sin (2 * θ)) := by
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun θ ↦ 1 / (1 + α * Real.sin (2 * θ))) Real.pi
      (a := Real.pi / 2) (b := 3 * Real.pi / 2)
    have ha : Real.pi / 2 - Real.pi = -Real.pi / 2 := by ring
    have hb : 3 * Real.pi / 2 - Real.pi = Real.pi / 2 := by ring
    rw [ha, hb] at hsub
    rw [← hsub]
    apply integral_congr
    intro θ _
    dsimp only
    have h2 : 2 * (θ - Real.pi) = 2 * θ - 2 * Real.pi := by ring
    rw [h2, Real.sin_sub_two_pi]
  have hc_plus : Continuous (fun θ ↦ 1 / (1 + α * Real.sin (2 * θ))) :=
    continuous_const.div (by fun_prop) (fun θ ↦ (hdenom_pos θ).ne')
  have hc_minus : Continuous (fun θ ↦ 1 / (1 - α * Real.sin (2 * θ))) :=
    continuous_const.div (by fun_prop) (fun θ ↦ (hdenom_neg_pos θ).ne')
  have hc_even : Continuous (fun θ ↦ 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2)) :=
    continuous_const.div (by fun_prop) (fun θ ↦ (hdenom_sq_pos θ).ne')
  have hfold1 : ∫ θ in (-Real.pi / 2)..(Real.pi / 2), 1 / (1 + α * Real.sin (2 * θ)) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2) := by
    rw [← integral_add_adjacent_intervals
      (hc_plus.intervalIntegrable (-Real.pi / 2) 0)
      (hc_plus.intervalIntegrable 0 (Real.pi / 2))]
    have hneg_half : ∫ θ in (-Real.pi / 2)..(0 : ℝ), 1 / (1 + α * Real.sin (2 * θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / (1 - α * Real.sin (2 * θ)) := by
      have hsub := intervalIntegral.integral_comp_neg
        (fun θ ↦ 1 / (1 + α * Real.sin (2 * θ))) (a := 0) (b := Real.pi / 2)
      simp only [neg_zero, show -(Real.pi / 2) = -Real.pi / 2 by ring] at hsub
      rw [← hsub]
      apply integral_congr
      intro θ _
      dsimp only
      have : 2 * (-θ) = -(2 * θ) := by ring
      rw [this, Real.sin_neg]
      ring
    rw [hneg_half, ← integral_add (hc_minus.intervalIntegrable 0 (Real.pi / 2))
      (hc_plus.intervalIntegrable 0 (Real.pi / 2)), ← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro θ _
    dsimp only
    have h1 : (1 - α * Real.sin (2 * θ)) ≠ 0 := (hdenom_neg_pos θ).ne'
    have h2 : (1 + α * Real.sin (2 * θ)) ≠ 0 := (hdenom_pos θ).ne'
    have h3 : (1 - α ^ 2 * Real.sin (2 * θ) ^ 2) ≠ 0 := (hdenom_sq_pos θ).ne'
    field_simp [h1, h2, h3]
    ring
  have hfold2 : ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2) =
      2 * ∫ θ in (0 : ℝ)..(Real.pi / 4), 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2) := by
    rw [← integral_add_adjacent_intervals
      (hc_even.intervalIntegrable 0 (Real.pi / 4))
      (hc_even.intervalIntegrable (Real.pi / 4) (Real.pi / 2))]
    have hsecond : ∫ θ in (Real.pi / 4)..(Real.pi / 2), 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2) =
        ∫ θ in (0 : ℝ)..(Real.pi / 4), 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2) := by
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun θ ↦ 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2)) (Real.pi / 2)
        (a := 0) (b := Real.pi / 4)
      have ha : Real.pi / 2 - 0 = Real.pi / 2 := by ring
      have hb : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
      rw [ha, hb] at hsub
      rw [← hsub]
      apply integral_congr
      intro θ _
      dsimp only
      have : 2 * (Real.pi / 2 - θ) = Real.pi - 2 * θ := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsecond]; ring
  have hanti : ∀ b ∈ Ioo (0 : ℝ) (Real.pi / 4),
      ∫ θ in (0 : ℝ)..b, 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2) =
        (1 / (2 * ω)) * Real.arctan (ω * Real.tan (2 * b)) := by
    intro b hb
    let F : ℝ → ℝ := fun θ ↦ (1 / (2 * ω)) * Real.arctan (ω * Real.tan (2 * θ))
    have hF_deriv : ∀ θ ∈ uIcc 0 b,
        HasDerivAt F (1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2)) θ := by
      intro θ hθ
      rw [uIcc_of_le hb.1.le] at hθ
      have hcos_pos : 0 < Real.cos (2 * θ) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, hb.2]⟩
      have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
        simpa using (hasDerivAt_id' θ).const_mul (2 : ℝ)
      have htan_d : HasDerivAt (fun t : ℝ ↦ Real.tan (2 * t)) (2 / Real.cos (2 * θ) ^ 2) θ :=
        ((Real.hasDerivAt_tan hcos_pos.ne').comp θ h2t).congr_deriv (by ring)
      have hF_d : HasDerivAt F ((1 / (2 * ω)) *
          ((1 / (1 + (ω * Real.tan (2 * θ)) ^ 2)) * (ω * (2 / Real.cos (2 * θ) ^ 2)))) θ :=
        ((htan_d.const_mul ω).arctan).const_mul (1 / (2 * ω))
      convert hF_d using 1
      rw [Real.tan_eq_sin_div_cos]
      have hcos_ne : Real.cos (2 * θ) ≠ 0 := hcos_pos.ne'
      have hsq_ne : 1 - α ^ 2 * Real.sin (2 * θ) ^ 2 ≠ 0 := (hdenom_sq_pos θ).ne'
      have htrig : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (2 * θ)
      field_simp [hω_pos.ne', hcos_ne, hsq_ne]
      linear_combination Real.sin (2 * θ) ^ 2 * hω_sq + htrig
    rw [integral_eq_sub_of_hasDerivAt hF_deriv (hc_even.intervalIntegrable 0 b)]
    dsimp [F]
    simp [Real.tan_zero, Real.arctan_zero]
  have hlim_lhs : Tendsto (fun b ↦ ∫ θ in (0 : ℝ)..b, 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2))
      (𝓝[<] (Real.pi / 4))
      (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 4), 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2))) := by
    have hcont_prim :
        Continuous (fun b ↦ ∫ θ in (0 : ℝ)..b, 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2)) :=
      continuous_iff_continuousAt.mpr fun b ↦
        (integral_hasDerivAt_right (hc_even.intervalIntegrable 0 b)
          (hc_even.stronglyMeasurableAtFilter _ _) hc_even.continuousAt).continuousAt
    exact (hcont_prim.tendsto (Real.pi / 4)).mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun b ↦ (1 / (2 * ω)) * Real.arctan (ω * Real.tan (2 * b)))
      (𝓝[<] (Real.pi / 4)) (𝓝 (Real.pi / (4 * ω))) := by
    have h2b : Tendsto (fun b : ℝ ↦ 2 * b) (𝓝[<] (Real.pi / 4)) (𝓝[<] (Real.pi / 2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont2 : Continuous (fun b : ℝ ↦ 2 * b) := continuous_const.mul continuous_id
        have hlim : Tendsto (fun b : ℝ ↦ 2 * b) (𝓝[<] (Real.pi / 4)) (𝓝 (2 * (Real.pi / 4))) :=
          (hcont2.tendsto (Real.pi / 4)).mono_left nhdsWithin_le_nhds
        have heq : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
        rwa [heq] at hlim
      · filter_upwards [self_mem_nhdsWithin] with b hb
        rw [mem_Iio] at hb ⊢
        linarith
    have htan : Tendsto (fun b : ℝ ↦ Real.tan (2 * b)) (𝓝[<] (Real.pi / 4)) atTop :=
      Real.tendsto_tan_pi_div_two.comp h2b
    have hω_tan : Tendsto (fun b : ℝ ↦ ω * Real.tan (2 * b)) (𝓝[<] (Real.pi / 4)) atTop :=
      Filter.Tendsto.const_mul_atTop hω_pos htan
    have harctan : Tendsto (fun b : ℝ ↦ Real.arctan (ω * Real.tan (2 * b)))
        (𝓝[<] (Real.pi / 4)) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hω_tan
    have hlim_eq : (1 / (2 * ω)) * (Real.pi / 2) = Real.pi / (4 * ω) := by ring
    have hprod := harctan.const_mul (1 / (2 * ω))
    rwa [hlim_eq] at hprod
  have hev_eq :
      (fun b ↦ ∫ θ in (0 : ℝ)..b, 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2)) =ᶠ[𝓝[<] (Real.pi / 4)]
      (fun b ↦ (1 / (2 * ω)) * Real.arctan (ω * Real.tan (2 * b))) := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 4)] with b hb
    exact hanti b hb
  have hquarter : ∫ θ in (0 : ℝ)..(Real.pi / 4), 1 / (1 - α ^ 2 * Real.sin (2 * θ) ^ 2) =
      Real.pi / (4 * ω) :=
    tendsto_nhds_unique (hlim_lhs.congr' hev_eq) hlim_rhs
  rw [hshift, hfold1, hfold2, hquarter]
  field_simp [hω_pos.ne']
  ring

/-! ### 2. Integral Formula (`eq:tau`) and Strict Lower Bounds (`lemm: half-tau` part 1) -/

/-- Auxiliary continuous inverse of a strictly increasing continuous map `θ` on `[0, τ_h]` sending
`0 ↦ π/2` and `τ_h ↦ 3π/2`. -/
private lemma exists_continuous_angle_inv {τ_h : ℝ} (hτ_h : 0 < τ_h) {θ : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ (Icc 0 τ_h))
    (hθ_mono : StrictMonoOn θ (Icc 0 τ_h))
    (hθ0 : θ 0 = Real.pi / 2)
    (hθ1 : θ τ_h = 3 * Real.pi / 2) :
    ∃ t_inv : ℝ → ℝ,
      Continuous t_inv ∧
      (∀ φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), t_inv φ ∈ Icc 0 τ_h ∧ θ (t_inv φ) = φ) ∧
      (∀ t ∈ Icc 0 τ_h, t_inv (θ t) = t) := by
  let clampφ (φ : ℝ) : ℝ := max (Real.pi / 2) (min (3 * Real.pi / 2) φ)
  have hclamp_mem : ∀ φ : ℝ, clampφ φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := fun φ ↦
    ⟨le_max_left _ _, max_le (by linarith [Real.pi_pos]) (min_le_left _ _)⟩
  have hclamp_eq : ∀ φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), clampφ φ = φ := fun φ hφ ↦ by
    dsimp [clampφ]; rw [min_eq_right hφ.2, max_eq_right hφ.1]
  have hex : ∀ φ : ℝ, ∃ t ∈ Icc 0 τ_h, θ t = clampφ φ := by
    intro φ
    have hm := hclamp_mem φ
    rw [← hθ0, ← hθ1] at hm
    exact intermediate_value_Icc hτ_h.le hθ_cont hm
  choose t_inv ht_mem ht_eq using hex
  have ht_left_inv : ∀ t ∈ Icc 0 τ_h, t_inv (θ t) = t := by
    intro t ht
    have hθt_mem : θ t ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := by
      rw [← hθ0, ← hθ1]
      exact ⟨hθ_mono.monotoneOn (left_mem_Icc.mpr hτ_h.le) ht ht.1,
        hθ_mono.monotoneOn ht (right_mem_Icc.mpr hτ_h.le) ht.2⟩
    have heq1 : θ (t_inv (θ t)) = θ t := by rw [ht_eq, hclamp_eq (θ t) hθt_mem]
    exact hθ_mono.injOn (ht_mem (θ t)) ht heq1
  have ht_mono : Monotone t_inv := by
    intro φ₁ φ₂ hφ
    have hc : clampφ φ₁ ≤ clampφ φ₂ := max_le_max_left _ (min_le_min_left _ hφ)
    by_contra hlt
    push Not at hlt
    have hθ_gt : θ (t_inv φ₂) < θ (t_inv φ₁) := hθ_mono (ht_mem φ₂) (ht_mem φ₁) hlt
    rw [ht_eq φ₁, ht_eq φ₂] at hθ_gt
    linarith
  have ht_cont : Continuous t_inv := by
    rw [continuous_iff_continuousAt]
    intro φ
    rw [Metric.continuousAt_iff]
    intro ε hε
    let t₀ := t_inv φ
    have ht₀_mem : t₀ ∈ Icc 0 τ_h := ht_mem φ
    let t_lo := max 0 (t₀ - ε / 2)
    let t_hi := min τ_h (t₀ + ε / 2)
    have ht_lo_mem : t_lo ∈ Icc 0 τ_h :=
      ⟨le_max_left _ _, max_le hτ_h.le (by linarith [ht₀_mem.2])⟩
    have ht_hi_mem : t_hi ∈ Icc 0 τ_h :=
      ⟨le_min hτ_h.le (by linarith [ht₀_mem.1]), min_le_left _ _⟩
    let δ₁ : ℝ := if t₀ = 0 then 1 else θ t₀ - θ t_lo
    let δ₂ : ℝ := if t₀ = τ_h then 1 else θ t_hi - θ t₀
    have hδ₁ : 0 < δ₁ := by
      dsimp [δ₁]; split_ifs with h0
      · exact zero_lt_one
      · have hlt : t_lo < t₀ := max_lt (lt_of_le_of_ne ht₀_mem.1 (Ne.symm h0)) (by linarith)
        exact sub_pos.mpr (hθ_mono ht_lo_mem ht₀_mem hlt)
    have hδ₂ : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with h1
      · exact zero_lt_one
      · have hlt : t₀ < t_hi := lt_min (lt_of_le_of_ne ht₀_mem.2 h1) (by linarith)
        exact sub_pos.mpr (hθ_mono ht₀_mem ht_hi_mem hlt)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun φ' hφ' ↦ ?_⟩
    rw [Real.dist_eq] at hφ' ⊢
    have hlo_bound : t_lo ≤ t_inv φ' := by
      by_cases h0 : t₀ = 0
      · have : t_lo = 0 := by dsimp [t_lo]; rw [h0]; exact max_eq_left (by linarith)
        rw [this]; exact (ht_mem φ').1
      · have hδ₁' : δ₁ = θ t₀ - θ t_lo := by dsimp [δ₁]; split_ifs; rfl
        have hlt_φ : θ t_lo < clampφ φ' := by
          have h1 : θ t_lo < clampφ φ := by
            have hθ_t₀ : θ t₀ = clampφ φ := ht_eq φ
            linarith
          have h2 : clampφ φ - clampφ φ' ≤ |φ - φ'| := by
            have hlip := (LipschitzWith.id.const_max (Real.pi / 2)).comp
              (LipschitzWith.id.const_min (3 * Real.pi / 2))
            have hdist := hlip.dist_le_mul φ φ'
            simp only [NNReal.coe_one, mul_one, one_mul, Real.dist_eq] at hdist
            exact (le_abs_self _).trans hdist
          have h3 : |φ - φ'| < δ₁ := lt_of_lt_of_le (by rwa [abs_sub_comm]) (min_le_left _ _)
          linarith [ht_eq φ, hδ₁']
        by_contra hnot
        push Not at hnot
        have : θ (t_inv φ') < θ t_lo := hθ_mono (ht_mem φ') ht_lo_mem hnot
        rw [ht_eq φ'] at this
        linarith
    have hhi_bound : t_inv φ' ≤ t_hi := by
      by_cases h1 : t₀ = τ_h
      · have : t_hi = τ_h := by dsimp [t_hi]; rw [h1]; exact min_eq_left (by linarith)
        rw [this]; exact (ht_mem φ').2
      · have hδ₂' : δ₂ = θ t_hi - θ t₀ := by dsimp [δ₂]; split_ifs; rfl
        have hgt_φ : clampφ φ' < θ t_hi := by
          have h1' : clampφ φ < θ t_hi := by
            have hθ_t₀ : θ t₀ = clampφ φ := ht_eq φ
            linarith
          have h2 : clampφ φ' - clampφ φ ≤ |φ' - φ| := by
            have hlip := (LipschitzWith.id.const_max (Real.pi / 2)).comp
              (LipschitzWith.id.const_min (3 * Real.pi / 2))
            have hdist := hlip.dist_le_mul φ' φ
            simp only [NNReal.coe_one, mul_one, one_mul, Real.dist_eq] at hdist
            exact (le_abs_self _).trans hdist
          have h3 : |φ' - φ| < δ₂ := lt_of_lt_of_le hφ' (min_le_right _ _)
          linarith [ht_eq φ, hδ₂']
        by_contra hnot
        push Not at hnot
        have : θ t_hi < θ (t_inv φ') := hθ_mono ht_hi_mem (ht_mem φ') hnot
        rw [ht_eq φ'] at this
        linarith
    have ht_lo_ge : t₀ - ε / 2 ≤ t_lo := le_max_right _ _
    have ht_hi_le : t_hi ≤ t₀ + ε / 2 := min_le_right _ _
    rw [abs_lt]
    constructor <;> linarith
  exact ⟨t_inv, ht_cont, fun φ hφ ↦ ⟨ht_mem φ, by rw [ht_eq φ, hclamp_eq φ hφ]⟩, ht_left_inv⟩

/-- Change-of-variables integral formula (`eq:tau`) for the half-oscillation time `τ̂(x₀, α)`:
there exists a continuous radial profile `r_pol : ℝ → ℝ` with `0 < r_pol θ` on `[π/2, 3π/2]`
and `r_pol θ * sin θ = x(t(θ))` such that
`τ̂(x₀, α) = ∫_{π/2}^{3π/2} 1 / (1 + α * sin(2θ) + sin^2 θ * f(r_pol θ * sin θ)) dθ`. -/
private lemma change_of_vars_half_oscillation_integral {f : ℝ → ℝ} {α τ_h : ℝ}
    {θ r_pol t_inv : ℝ → ℝ}
    (hτ_pos : 0 < τ_h)
    (hθ_deriv : ∀ t ∈ Icc 0 τ_h,
      HasDerivAt θ (polarThetaRHS f α (θ t) (r_pol (θ t) * Real.sin (θ t))) t)
    (hθ0 : θ 0 = Real.pi / 2) (hθ_τh : θ τ_h = 3 * Real.pi / 2)
    (ht_inv_cont : Continuous t_inv)
    (ht_inv_prop : ∀ φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2), t_inv φ ∈ Icc 0 τ_h ∧ θ (t_inv φ) = φ)
    (ht_inv_left : ∀ t ∈ Icc 0 τ_h, t_inv (θ t) = t)
    (hr_rate : ∀ φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      0 < polarThetaRHS f α φ (r_pol φ * Real.sin φ)) :
    τ_h = ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2),
      1 / polarThetaRHS f α φ (r_pol φ * Real.sin φ) := by
  let g' : ℝ → ℝ := fun φ ↦ 1 / polarThetaRHS f α φ (r_pol φ * Real.sin φ)
  have hmin : min (Real.pi / 2) (3 * Real.pi / 2) = Real.pi / 2 :=
    min_eq_left (by linarith [Real.pi_pos])
  have hmax : max (Real.pi / 2) (3 * Real.pi / 2) = 3 * Real.pi / 2 :=
    max_eq_right (by linarith [Real.pi_pos])
  have hcov := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := Real.pi / 2) (b := 3 * Real.pi / 2) (f := t_inv) (f' := g') (g := fun _ ↦ (1 : ℝ))
    ht_inv_cont.continuousOn
    (fun φ hφ ↦ by
      rw [hmin, hmax] at hφ
      have hφI : φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := ⟨hφ.1.le, hφ.2.le⟩
      obtain ⟨ht_m, hθ_eq⟩ := ht_inv_prop φ hφI
      have hdθ : HasDerivAt θ (polarThetaRHS f α φ (r_pol φ * Real.sin φ)) (t_inv φ) := by
        simpa only [hθ_eq] using hθ_deriv (t_inv φ) ht_m
      have hne : polarThetaRHS f α φ (r_pol φ * Real.sin φ) ≠ 0 := (hr_rate φ hφI).ne'
      have hev : ∀ᶠ ψ in 𝓝 φ, θ (t_inv ψ) = ψ :=
        Filter.eventually_of_mem (Ioo_mem_nhds hφ.1 hφ.2)
          (fun ψ hψ ↦ (ht_inv_prop ψ ⟨hψ.1.le, hψ.2.le⟩).2)
      convert hdθ.of_local_left_inverse ht_inv_cont.continuousAt hne hev using 1
      dsimp [g']; rw [one_div])
    (fun φ hφ ↦ by
      rw [hmin, hmax] at hφ
      exact div_nonneg zero_le_one (hr_rate φ ⟨hφ.1.le, hφ.2.le⟩).le)
  have ht0 : t_inv (Real.pi / 2) = 0 := by
    rw [← hθ0]; exact ht_inv_left 0 ⟨le_rfl, hτ_pos.le⟩
  have ht1 : t_inv (3 * Real.pi / 2) = τ_h := by
    rw [← hθ_τh]; exact ht_inv_left τ_h ⟨hτ_pos.le, le_rfl⟩
  rw [ht0, ht1] at hcov
  simpa only [Function.comp_def, one_mul, intervalIntegral.integral_const, smul_eq_mul,
    mul_one, sub_zero] using hcov.symm

/-- Change-of-variables integral formula (`eq:tau`) for the half-oscillation time `τ̂(x₀, α)`:
there exists a continuous radial profile `r_pol : ℝ → ℝ` with `0 < r_pol θ` on `[π/2, 3π/2]`
and `r_pol θ * sin θ = x(t(θ))` such that
`τ̂(x₀, α) = ∫_{π/2}^{3π/2} 1 / (1 + α * sin(2θ) + sin^2 θ * f(r_pol θ * sin θ)) dθ`. -/
theorem halfOscillationTime_eq_integral {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      ∃ r_pol : ℝ → ℝ,
        Continuous r_pol ∧
        (∀ θ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
          0 < r_pol θ ∧
          (r_pol θ) ^ 2 ≤ 3 * x₀ ^ 2 ∧
          0 < polarThetaRHS f α θ (r_pol θ * Real.sin θ) ∧
          (Real.sin θ ≠ 0 → f (r_pol θ * Real.sin θ) < 0) ∧
          ∃ t ∈ Icc 0 (halfOscillationTime f x₀ α),
            pendulumX f x₀ α t = r_pol θ * Real.sin θ ∧
            pendulumV f x₀ α t = r_pol θ * Real.cos θ) ∧
        halfOscillationTime f x₀ α =
          ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2),
            1 / polarThetaRHS f α θ (r_pol θ * Real.sin θ) := by
  obtain ⟨ε₀, hε₀, C, hC, hε₀_le1, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ_pol, hδ_pol, hpol⟩ := exists_lifted_polar_angle hf
  obtain ⟨δ_half, hδ_half, hhalf⟩ := exists_unique_halfOscillationTime hf hα0 hα1
  obtain ⟨δ_stab, hδ_stab, hδ_stab_le, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  have ha : 0 < a := hf.a_pos
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let B : ℝ := min ((1 - α) / (6 * (a + C + 1))) (a / (6 * (C + 1)))
  have hB : 0 < B := lt_min (by positivity) (by positivity)
  let δ : ℝ := min (min δ_pol δ_half) (min δ_stab (Real.sqrt B))
  have hδ : 0 < δ := lt_min (lt_min hδ_pol hδ_half) (lt_min hδ_stab (Real.sqrt_pos.mpr hB))
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  have hx₀_pol : x₀ ≤ δ_pol := hx₀_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx₀_half : x₀ ≤ δ_half := hx₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx₀_stab : |x₀| ≤ δ_stab := by
    rw [abs_of_pos hx₀_pos]; exact hx₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hx₀_ε₀ : |x₀| ≤ ε₀ := hx₀_stab.trans hδ_stab_le
  have hx₀_sq_B : x₀ ^ 2 ≤ B := by
    have h1 : x₀ ≤ Real.sqrt B := hx₀_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc x₀ ^ 2 ≤ (Real.sqrt B) ^ 2 := by gcongr
      _ = B := Real.sq_sqrt hB.le
  have hx₀_sq1 : x₀ ^ 2 ≤ (1 - α) / (6 * (a + C + 1)) := hx₀_sq_B.trans (min_le_left _ _)
  have hx₀_sq2 : x₀ ^ 2 ≤ a / (6 * (C + 1)) := hx₀_sq_B.trans (min_le_right _ _)
  obtain ⟨his, _, hx_neg, _, _, _, _⟩ := hhalf x₀ hx₀_pos hx₀_half
  set τ_h := halfOscillationTime f x₀ α
  obtain ⟨r, θ, hr0, hθ0, hrt⟩ := hpol x₀ hx₀_pos hx₀_pol α hα0 hα1 τ_h his.1.le
  obtain ⟨hx0, hv0, hsol_xv, hstab_xv⟩ := hstab x₀ hx₀_stab α hα0
  have hE_bound : ∀ t ≥ 0, pendulumX f x₀ α t ^ 2 + pendulumV f x₀ α t ^ 2 ≤ 3 * x₀ ^ 2 := by
    intro t ht
    have h0 : pendulumEnergy f (pendulumX f x₀ α 0) (pendulumV f x₀ α 0) ≤ 3 * x₀ ^ 2 / 4 := by
      have hpot := (potential_bounds_of_abs_le_half hf.1.continuous
        (fun z hz ↦ (hloc z hz).2.1) hx₀_ε₀).2
      simp only [pendulumEnergy_def]; rw [hx0, hv0]; linarith
    have hE_le := (energy_le_initial_of_nonneg hf.1.continuous hα0 hsol_xv ht).trans h0
    have hpot_t := (potential_bounds_of_abs_le_half hf.1.continuous
      (fun z hz ↦ (hloc z hz).2.1) (hstab_xv t ht).1.le).1
    simp only [pendulumEnergy_def] at hE_le
    linarith [sq_nonneg (pendulumV f x₀ α t)]
  have hf_bound : ∀ t ≥ 0, |f (pendulumX f x₀ α t)| ≤ (1 - α) / 2 := by
    intro t ht
    have hv_nn : 0 ≤ pendulumV f x₀ α t ^ 2 := sq_nonneg _
    have hx_sq : pendulumX f x₀ α t ^ 2 ≤ 3 * x₀ ^ 2 := by linarith [hE_bound t ht]
    have hx_abs1 : |pendulumX f x₀ α t| ≤ 1 := (hstab_xv t ht).1.le.trans hε₀_le1
    have hrem := (hloc (pendulumX f x₀ α t) (hstab_xv t ht).1.le).2.2.2
    have habs_x : |pendulumX f x₀ α t| ^ 4 ≤ pendulumX f x₀ α t ^ 2 := by
      have h_nn : 0 ≤ |pendulumX f x₀ α t| := abs_nonneg _
      have hsq : |pendulumX f x₀ α t| ^ 2 ≤ 1 := by nlinarith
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
    have haC_nn : 0 ≤ a + C := by positivity
    have hprod : (a + C) * (3 * x₀ ^ 2) ≤ (1 - α) / 2 := by
      have h2 : x₀ ^ 2 * (6 * (a + C + 1)) ≤ 1 - α := (le_div_iff₀ (by positivity)).mp hx₀_sq1
      nlinarith [sq_nonneg x₀]
    calc |f (pendulumX f x₀ α t)|
      _ ≤ (a + C) * pendulumX f x₀ α t ^ 2 := htri
      _ ≤ (a + C) * (3 * x₀ ^ 2) := by gcongr
      _ ≤ (1 - α) / 2 := hprod
  have hθ_rate_lo :
      ∀ t ∈ Icc 0 τ_h, (1 - α) / 2 ≤ polarThetaRHS f α (θ t) (pendulumX f x₀ α t) := by
    intro t ht
    simp only [polarThetaRHS_def]
    have hsin2 : -1 ≤ Real.sin (2 * θ t) := Real.neg_one_le_sin _
    have hsin_sq_le : Real.sin (θ t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hf_lo : -((1 - α) / 2) ≤ f (pendulumX f x₀ α t) := (abs_le.mp (hf_bound t ht.1)).1
    have hterm : -((1 - α) / 2) ≤ Real.sin (θ t) ^ 2 * f (pendulumX f x₀ α t) := by
      nlinarith [sq_nonneg (Real.sin (θ t))]
    nlinarith
  have hθ_strictMono : StrictMonoOn θ (Icc 0 τ_h) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 τ_h)
      (fun t ht ↦ (hrt t ht).2.2.2.continuousAt.continuousWithinAt) (fun t ht ↦ ?_)
    rw [interior_Icc] at ht
    have htI : t ∈ Icc 0 τ_h := ⟨ht.1.le, ht.2.le⟩
    rw [(hrt t htI).2.2.2.deriv]
    linarith [hθ_rate_lo t htI]
  have hθ_τh : θ τ_h = 3 * Real.pi / 2 := by
    have hcos_τh : Real.cos (θ τ_h) = 0 := by
      have hv := his.2.1
      rw [(hrt τ_h ⟨his.1.le, le_rfl⟩).2.2.1] at hv
      exact (mul_eq_zero.mp hv).resolve_left (hrt τ_h ⟨his.1.le, le_rfl⟩).1.ne'
    have hθ_gt : Real.pi / 2 < θ τ_h := by
      rw [← hθ0]; exact hθ_strictMono ⟨le_rfl, his.1.le⟩ ⟨his.1.le, le_rfl⟩ his.1
    have hθ_le : θ τ_h ≤ 3 * Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hmem : 3 * Real.pi / 2 ∈ Icc (θ 0) (θ τ_h) := ⟨by linarith [Real.pi_pos], hgt.le⟩
      obtain ⟨t₁, ht₁, ht₁_eq⟩ := intermediate_value_Icc his.1.le
        (fun t ht ↦ (hrt t ht).2.2.2.continuousAt.continuousWithinAt) hmem
      have ht₁_pos : 0 < t₁ := by
        by_contra hle0
        have h0 : t₁ = 0 := le_antisymm (not_lt.mp hle0) ht₁.1
        rw [h0, hθ0] at ht₁_eq; linarith [Real.pi_pos]
      have ht₁_lt : t₁ < τ_h := lt_of_le_of_ne ht₁.2 (by rintro rfl; linarith)
      have hv1 : pendulumV f x₀ α t₁ = 0 := by
        rw [(hrt t₁ ht₁).2.2.1, ht₁_eq]
        have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
        rw [this, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero, mul_zero]
      linarith [his.2.2 t₁ ⟨ht₁_pos, ht₁_lt⟩]
    by_contra hne
    have hlt : θ τ_h < 3 * Real.pi / 2 := lt_of_le_of_ne hθ_le hne
    linarith [Real.cos_neg_of_pi_div_two_lt_of_lt hθ_gt (by linarith)]
  obtain ⟨t_inv, ht_inv_cont, ht_inv_prop, ht_inv_left⟩ :=
    exists_continuous_angle_inv his.1
      (fun t ht ↦ (hrt t ht).2.2.2.continuousAt.continuousWithinAt) hθ_strictMono hθ0 hθ_τh
  have hr_sq_eq : ∀ s ∈ Icc 0 τ_h, r s ^ 2 = pendulumX f x₀ α s ^ 2 + pendulumV f x₀ α s ^ 2 := by
    intro s hs
    rw [(hrt s hs).2.1, (hrt s hs).2.2.1]
    have hcs : Real.sin (θ s) ^ 2 + Real.cos (θ s) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ s)
    linear_combination -r s ^ 2 * hcs
  have hr_cont_Icc : ContinuousOn r (Icc 0 τ_h) := by
    have h_eq_fn : ∀ s ∈ Icc 0 τ_h, r s =
        Real.sqrt (pendulumX f x₀ α s ^ 2 + pendulumV f x₀ α s ^ 2) :=
      fun s hs ↦ by rw [← hr_sq_eq s hs, Real.sqrt_sq (hrt s hs).1.le]
    have hcont_sqrt : ContinuousOn
        (fun s ↦ Real.sqrt (pendulumX f x₀ α s ^ 2 + pendulumV f x₀ α s ^ 2)) (Icc 0 τ_h) :=
      fun s hs ↦ (((continuous_fst.continuousAt.comp (hsol_xv s hs.1).continuousAt).pow 2).add
        ((continuous_snd.continuousAt.comp
          (hsol_xv s hs.1).continuousAt).pow 2)).sqrt.continuousWithinAt
    exact fun t ht ↦ (hcont_sqrt t ht).congr h_eq_fn (h_eq_fn t ht)
  let proj (t : ℝ) : ℝ := max 0 (min τ_h t)
  have hproj_mem : ∀ t : ℝ, proj t ∈ Icc 0 τ_h := fun t ↦
    ⟨le_max_left _ _, max_le his.1.le (min_le_left _ _)⟩
  have hproj_eq : ∀ t ∈ Icc 0 τ_h, proj t = t := fun t ht ↦ by
    dsimp [proj]; rw [min_eq_right ht.2, max_eq_right ht.1]
  have hproj_cont : Continuous proj := continuous_const.max (continuous_const.min continuous_id)
  let r_pol : ℝ → ℝ := fun φ ↦ r (proj (t_inv φ))
  have hr_pol_cont : Continuous r_pol :=
    (hr_cont_Icc.comp_continuous hproj_cont hproj_mem).comp ht_inv_cont
  have hr_pol_prop : ∀ φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      0 < r_pol φ ∧
      (r_pol φ) ^ 2 ≤ 3 * x₀ ^ 2 ∧
      0 < polarThetaRHS f α φ (r_pol φ * Real.sin φ) ∧
      (Real.sin φ ≠ 0 → f (r_pol φ * Real.sin φ) < 0) ∧
      ∃ t ∈ Icc 0 (halfOscillationTime f x₀ α),
        pendulumX f x₀ α t = r_pol φ * Real.sin φ ∧
        pendulumV f x₀ α t = r_pol φ * Real.cos φ := by
    intro φ hφ
    obtain ⟨ht_m, hθ_eq⟩ := ht_inv_prop φ hφ
    have hrp_eq : r_pol φ = r (t_inv φ) := by dsimp [r_pol]; rw [hproj_eq _ ht_m]
    have hx_eq : r_pol φ * Real.sin φ = pendulumX f x₀ α (t_inv φ) := by
      have hx1 := (hrt (t_inv φ) ht_m).2.1
      rw [hθ_eq] at hx1
      rw [hrp_eq, hx1]
    have hv_eq : r_pol φ * Real.cos φ = pendulumV f x₀ α (t_inv φ) := by
      have hv1 := (hrt (t_inv φ) ht_m).2.2.1
      rw [hθ_eq] at hv1
      rw [hrp_eq, hv1]
    have hr_sq_le : r_pol φ ^ 2 ≤ 3 * x₀ ^ 2 := by
      rw [hrp_eq, hr_sq_eq _ ht_m]; exact hE_bound (t_inv φ) ht_m.1
    refine ⟨by rw [hrp_eq]; exact (hrt (t_inv φ) ht_m).1, hr_sq_le, ?_, ?_,
      ⟨t_inv φ, ht_m, hx_eq.symm, hv_eq.symm⟩⟩
    · rw [hx_eq]
      have hrate := hθ_rate_lo (t_inv φ) ht_m
      rw [hθ_eq] at hrate
      linarith
    · intro hsin_ne
      rw [hx_eq]
      set x := pendulumX f x₀ α (t_inv φ)
      have hx_ne : x ≠ 0 := by
        dsimp [x]; rw [(hrt (t_inv φ) ht_m).2.1, hθ_eq]
        exact mul_ne_zero (hrt (t_inv φ) ht_m).1.ne' hsin_ne
      have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
      have hx_sq_le : x ^ 2 ≤ 3 * x₀ ^ 2 := by
        rw [← hx_eq]
        calc (r_pol φ * Real.sin φ) ^ 2 = r_pol φ ^ 2 * Real.sin φ ^ 2 := by ring
          _ ≤ (3 * x₀ ^ 2) * 1 := by gcongr; exact Real.sin_sq_le_one _
          _ = 3 * x₀ ^ 2 := mul_one _
      have hrem := (hloc x (hstab_xv (t_inv φ) ht_m.1).1.le).2.2.2
      have hpow4 : |x| ^ 4 ≤ (3 * x₀ ^ 2) * x ^ 2 := by
        have h4 : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        rw [h4, sq_abs, sq (x ^ 2)]
        exact mul_le_mul_of_nonneg_right hx_sq_le (sq_nonneg x)
      have hC_bound : C * (3 * x₀ ^ 2) ≤ a / 2 := by
        have hpos6 : (0 : ℝ) < 6 * (C + 1) := by linarith
        have h2 : x₀ ^ 2 * (6 * (C + 1)) ≤ a := (le_div_iff₀ hpos6).mp hx₀_sq2
        have h3 : 6 * C * x₀ ^ 2 ≤ x₀ ^ 2 * (6 * (C + 1)) := by
          have : 0 ≤ 6 * x₀ ^ 2 := mul_nonneg (by norm_num) (sq_nonneg x₀)
          linarith
        linarith
      have hrem_upper : f x + a * x ^ 2 ≤ (a / 2) * x ^ 2 := by
        have h1 : f x + a * x ^ 2 ≤ C * |x| ^ 4 := (abs_le.mp hrem).2
        have h2 : C * |x| ^ 4 ≤ C * ((3 * x₀ ^ 2) * x ^ 2) :=
          mul_le_mul_of_nonneg_left hpow4 hC
        have h3 : C * ((3 * x₀ ^ 2) * x ^ 2) = (C * (3 * x₀ ^ 2)) * x ^ 2 := by ring
        have h4 : (C * (3 * x₀ ^ 2)) * x ^ 2 ≤ (a / 2) * x ^ 2 :=
          mul_le_mul_of_nonneg_right hC_bound (sq_nonneg x)
        linarith
      have hpos_term : 0 < (a / 2) * x ^ 2 := mul_pos (half_pos ha) hx_sq_pos
      linarith [hpos_term]
  have hint_eq : τ_h = ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2),
      1 / polarThetaRHS f α φ (r_pol φ * Real.sin φ) := by
    refine change_of_vars_half_oscillation_integral his.1 (fun t ht ↦ ?_) hθ0 hθ_τh
      ht_inv_cont ht_inv_prop ht_inv_left (fun φ hφ ↦ (hr_pol_prop φ hφ).2.2.1)
    have h_eq : r_pol (θ t) * Real.sin (θ t) = pendulumX f x₀ α t := by
      dsimp [r_pol]; rw [ht_inv_left t ht, hproj_eq t ht, ← (hrt t ht).2.1]
    rw [h_eq]
    exact (hrt t ht).2.2.2
  exact ⟨r_pol, hr_pol_cont, hr_pol_prop, hint_eq⟩

/-! ### 4. Nonlinear Lower Bounds (`lemm: half-tau` Part 1 & `main.tex` Line 207) -/

/-- First assertion of Lemma 2.2 (`lemm: half-tau`): for every `α ∈ [0, 1)` and sufficiently
small `x₀ > 0`, the nonlinear half-oscillation time strictly exceeds the linearized half-period:
`τ̂(x₀, α) > π / √(1 - α ^ 2)`. -/
theorem halfOscillationTime_gt {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      Real.pi / Real.sqrt (1 - α ^ 2) < halfOscillationTime f x₀ α := by
  obtain ⟨δ, hδ, hint⟩ := halfOscillationTime_eq_integral hf hα0 hα1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine ⟨δ, hδ, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  obtain ⟨r_pol, hr_pol_cont, hr_pol_prop, htau_eq⟩ := hint x₀ hx₀_pos hx₀_le
  have hlin_int : Real.pi / Real.sqrt (1 - α ^ 2) =
      ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), 1 / (1 + α * Real.sin (2 * θ)) :=
    (integral_one_div_one_add_mul_sin_two_mul (by linarith : -1 < α) hα1).symm
  rw [hlin_int, htau_eq]
  have h_lt_ab : Real.pi / 2 < 3 * Real.pi / 2 := by linarith [Real.pi_pos]
  have hcont1 : ContinuousOn (fun θ ↦ 1 / (1 + α * Real.sin (2 * θ)))
      (Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun θ _ ↦ ?_)
    · exact (continuous_const.add (continuous_const.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
    · have := Real.neg_one_le_sin (2 * θ); nlinarith
  have hcont2 : ContinuousOn (fun θ ↦ 1 / polarThetaRHS f α θ (r_pol θ * Real.sin θ))
      (Icc (Real.pi / 2) (3 * Real.pi / 2)) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun θ hθ ↦ (hr_pol_prop θ hθ).2.2.1.ne')
    have hcont_den : Continuous (fun θ ↦ polarThetaRHS f α θ (r_pol θ * Real.sin θ)) := by
      have h1 := hf.1.continuous
      simp only [polarThetaRHS_def]; fun_prop
    exact hcont_den.continuousOn
  have hle_pt : ∀ θ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      1 / (1 + α * Real.sin (2 * θ)) ≤ 1 / polarThetaRHS f α θ (r_pol θ * Real.sin θ) := by
    intro θ hθ
    have hden_nl : 0 < polarThetaRHS f α θ (r_pol θ * Real.sin θ) := (hr_pol_prop θ hθ).2.2.1
    have hf_nonpos : f (r_pol θ * Real.sin θ) ≤ 0 := by
      by_cases hsin : Real.sin θ = 0
      · obtain ⟨ε, hε, C, _, hloc0⟩ := hf.2.2
        have h0 := (hloc0 0 (by simpa)).2
        simp at h0
        simp [hsin, h0]
      · exact ((hr_pol_prop θ hθ).2.2.2.1 hsin).le
    have hden_le : polarThetaRHS f α θ (r_pol θ * Real.sin θ) ≤ 1 + α * Real.sin (2 * θ) := by
      simp only [polarThetaRHS_def]
      nlinarith [sq_nonneg (Real.sin θ)]
    exact one_div_le_one_div_of_le hden_nl hden_le
  have hθ0_mem : 3 * Real.pi / 4 ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlt_pt : 1 / (1 + α * Real.sin (2 * (3 * Real.pi / 4))) <
      1 / polarThetaRHS f α (3 * Real.pi / 4)
        (r_pol (3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4)) := by
    have hsin_ne : Real.sin (3 * Real.pi / 4) ≠ 0 := by
      have h_eq : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [h_eq, Real.sin_pi_sub, Real.sin_pi_div_four]
      positivity
    have hf_neg : f (r_pol (3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4)) < 0 :=
      (hr_pol_prop (3 * Real.pi / 4) hθ0_mem).2.2.2.1 hsin_ne
    have hsin_sq_pos : 0 < Real.sin (3 * Real.pi / 4) ^ 2 := sq_pos_of_ne_zero hsin_ne
    have hden_nl : 0 < polarThetaRHS f α (3 * Real.pi / 4)
        (r_pol (3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4)) :=
      (hr_pol_prop (3 * Real.pi / 4) hθ0_mem).2.2.1
    have hden_lt : polarThetaRHS f α (3 * Real.pi / 4)
        (r_pol (3 * Real.pi / 4) * Real.sin (3 * Real.pi / 4)) <
        1 + α * Real.sin (2 * (3 * Real.pi / 4)) := by
      simp only [polarThetaRHS_def]; nlinarith
    exact one_div_lt_one_div_of_lt hden_nl hden_lt
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    h_lt_ab hcont1 hcont2 (fun θ hθ ↦ hle_pt θ (Ioc_subset_Icc_self hθ))
    ⟨3 * Real.pi / 4, hθ0_mem, hlt_pt⟩

/-- Full oscillation time lower bound (`main.tex` line 207):
`τ(x₀, α) > 2π / √(1 - α ^ 2)` for `α ∈ [0, 1)` and small `x₀ > 0`. -/
theorem oscillationTime_gt {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      2 * Real.pi / Real.sqrt (1 - α ^ 2) < oscillationTime f x₀ α := by
  obtain ⟨δ₁, hδ₁, hgt1⟩ := halfOscillationTime_gt hf hα0 hα1
  obtain ⟨δ₂, hδ₂, hhalf⟩ := exists_unique_halfOscillationTime hf hα0 hα1
  obtain ⟨δ₃, hδ₃, hosc⟩ := oscillationTime_eq_add_halfOscillationTime hf hα0 hα1
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  have hx₀_δ₁ : x₀ ≤ δ₁ := hx₀_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx₀_δ₂ : x₀ ≤ δ₂ := hx₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx₀_δ₃ : x₀ ≤ δ₃ := hx₀_le.trans (min_le_right _ _)
  have h1 := hgt1 x₀ hx₀_pos hx₀_δ₁
  obtain ⟨_, _, _, hamp_pos, hamp_le, _, _⟩ := hhalf x₀ hx₀_pos hx₀_δ₂
  have h2 := hgt1 (halfOscillationAmp f x₀ α) hamp_pos (hamp_le.trans hx₀_δ₁)
  have hτ_eq := (hosc x₀ hx₀_pos hx₀_δ₃).1
  rw [hτ_eq]
  have hsum : 2 * Real.pi / Real.sqrt (1 - α ^ 2) =
      Real.pi / Real.sqrt (1 - α ^ 2) + Real.pi / Real.sqrt (1 - α ^ 2) := by ring
  linarith

/-! ### 5. Conservative Second-Order Expansion (`lemm: half-tau` Part 2, Repaired) -/

private lemma conservative_integrand_bound {f : ℝ → ℝ} {a ε₀ C x₀ r_φ φ : ℝ}
    (ha : 0 < a) (hC : 0 ≤ C)
    (hloc : ∀ u : ℝ, |u| ≤ ε₀ →
      f (-u) = f u ∧ |f u| ≤ 1 / 2 ∧ 0 < 1 + f u ∧ |f u + a * u ^ 2| ≤ C * |u| ^ 4)
    (hf_quad : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ (a + C) * u ^ 2)
    (hx_φ_ε : |r_φ * Real.sin φ| ≤ ε₀)
    (hr_sq : r_φ ^ 2 ≤ 3 * x₀ ^ 2)
    (hr_diff : |r_φ ^ 2 - x₀ ^ 2| ≤ 20 * (a + C) * x₀ ^ 4) :
    |1 / polarThetaRHS f 0 φ (r_φ * Real.sin φ) - (1 + a * x₀ ^ 2 * Real.sin φ ^ 4)| ≤
      2 * (9 * C + 27 * a * (a + C)) * x₀ ^ 4 := by
  set s := Real.sin φ
  set x_φ := r_φ * s
  have hx_φ_sq : x_φ ^ 2 ≤ 3 * x₀ ^ 2 := by
    dsimp [x_φ]
    calc (r_φ * s) ^ 2 = r_φ ^ 2 * s ^ 2 := by ring
      _ ≤ (3 * x₀ ^ 2) * 1 := by
          gcongr
          · exact Real.sin_sq_le_one _
      _ = 3 * x₀ ^ 2 := mul_one _
  set D := polarThetaRHS f 0 φ x_φ
  have hD_ge : 1 / 2 ≤ D := by
    simp only [D, polarThetaRHS_def]
    have hf_lo := (abs_le.mp (hloc x_φ hx_φ_ε).2.1).1
    nlinarith [sq_nonneg s, Real.sin_sq_le_one φ]
  have hD_pos : 0 < D := by linarith
  have hD_eq : D = 1 + s ^ 2 * f x_φ := by
    simp only [D, polarThetaRHS_def]; ring
  have hnum_id : 1 - D * (1 + a * x₀ ^ 2 * s ^ 4) =
      -s ^ 2 * (f x_φ + a * x_φ ^ 2) + a * s ^ 4 * (r_φ ^ 2 - x₀ ^ 2) +
        -(a * x₀ ^ 2 * s ^ 6 * f x_φ) := by
    rw [hD_eq]; dsimp [x_φ]; ring
  have hs2 : s ^ 2 ≤ 1 := Real.sin_sq_le_one φ
  have hs4 : s ^ 4 ≤ 1 := by
    calc s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ 1 ^ 2 := by gcongr
      _ = 1 := one_pow 2
  have hs6 : s ^ 6 ≤ 1 := by
    calc s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ ≤ 1 ^ 3 := by gcongr
      _ = 1 := one_pow 3
  have hterm1 : |-s ^ 2 * (f x_φ + a * x_φ ^ 2)| ≤ 9 * C * x₀ ^ 4 := by
    rw [abs_mul, abs_neg, abs_sq]
    have hrem := (hloc x_φ hx_φ_ε).2.2.2
    have hpow4 : |x_φ| ^ 4 ≤ 9 * x₀ ^ 4 := by
      have h4 : |x_φ| ^ 4 = (|x_φ| ^ 2) ^ 2 := by ring
      rw [h4, sq_abs]
      calc (x_φ ^ 2) ^ 2 ≤ (3 * x₀ ^ 2) ^ 2 := by gcongr
        _ = 9 * x₀ ^ 4 := by ring
    calc s ^ 2 * |f x_φ + a * x_φ ^ 2| ≤ 1 * (C * |x_φ| ^ 4) := by gcongr
      _ ≤ 1 * (C * (9 * x₀ ^ 4)) := by gcongr
      _ = 9 * C * x₀ ^ 4 := by ring
  have hterm2 : |a * s ^ 4 * (r_φ ^ 2 - x₀ ^ 2)| ≤ 20 * a * (a + C) * x₀ ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg (by positivity : 0 ≤ s ^ 4)]
    calc a * s ^ 4 * |r_φ ^ 2 - x₀ ^ 2| ≤ a * 1 * (20 * (a + C) * x₀ ^ 4) := by gcongr
      _ = 20 * a * (a + C) * x₀ ^ 4 := by ring
  have hterm3 : |-(a * x₀ ^ 2 * s ^ 6 * f x_φ)| ≤ 3 * a * (a + C) * x₀ ^ 4 := by
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos ha,
      abs_of_nonneg (sq_nonneg x₀), abs_of_nonneg (by positivity : 0 ≤ s ^ 6)]
    calc a * x₀ ^ 2 * s ^ 6 * |f x_φ| ≤ a * x₀ ^ 2 * 1 * ((a + C) * x_φ ^ 2) := by
          gcongr; exact hf_quad x_φ hx_φ_ε
      _ ≤ a * x₀ ^ 2 * 1 * ((a + C) * (3 * x₀ ^ 2)) := by gcongr
      _ = 3 * a * (a + C) * x₀ ^ 4 := by ring
  have hnum_le : |1 - D * (1 + a * x₀ ^ 2 * s ^ 4)| ≤ (9 * C + 27 * a * (a + C)) * x₀ ^ 4 := by
    rw [hnum_id]
    have htri1 := abs_add_le (-s ^ 2 * (f x_φ + a * x_φ ^ 2) + a * s ^ 4 * (r_φ ^ 2 - x₀ ^ 2))
      (-(a * x₀ ^ 2 * s ^ 6 * f x_φ))
    have htri2 := abs_add_le (-s ^ 2 * (f x_φ + a * x_φ ^ 2)) (a * s ^ 4 * (r_φ ^ 2 - x₀ ^ 2))
    linarith [show 0 ≤ a * (a + C) * x₀ ^ 4 by positivity]
  have hquot : 1 / D - (1 + a * x₀ ^ 2 * s ^ 4) = (1 - D * (1 + a * x₀ ^ 2 * s ^ 4)) / D := by
    field_simp [hD_pos.ne']
  rw [hquot, abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
  nlinarith [show 0 ≤ (9 * C + 27 * a * (a + C)) * x₀ ^ 4 by positivity]

/-- Repaired second assertion of Lemma 2.2 (`lemm: half-tau`): in the conservative case `α = 0`,
`τ̂(x₀, 0) = π + (3 a π / 8) x₀ ^ 2 + O(x₀ ^ 4)` as `x₀ → 0⁺`. -/
theorem halfOscillationTime_conservative_asymptotic {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∃ K : ℝ, ∀ x₀ : ℝ, 0 < x₀ → x₀ ≤ δ →
      |halfOscillationTime f x₀ 0 - (Real.pi + 3 * a * Real.pi / 8 * x₀ ^ 2)| ≤ K * x₀ ^ 4 := by
  obtain ⟨ε₀, hε₀, C, hC, hε₀_le1, hloc⟩ := exists_softening_local_radius hf
  obtain ⟨δ_int, hδ_int, hint⟩ := halfOscillationTime_eq_integral hf le_rfl zero_lt_one
  obtain ⟨δ_stab, hδ_stab, hδ_stab_le, hstab⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc u hu).2.1)
  have ha : 0 < a := hf.a_pos
  let δ : ℝ := min (min δ_int δ_stab) (Real.sqrt (1 / (6 * (a + C + 1))))
  have hδ : 0 < δ := lt_min (lt_min hδ_int hδ_stab) (Real.sqrt_pos.mpr (by positivity))
  let K : ℝ := Real.pi * (2 * (9 * C + 27 * a * (a + C)))
  refine ⟨δ, hδ, K, fun x₀ hx₀_pos hx₀_le ↦ ?_⟩
  have hx₀_int : x₀ ≤ δ_int := hx₀_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hx₀_stab : |x₀| ≤ δ_stab := by
    rw [abs_of_pos hx₀_pos]; exact hx₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hx₀_ε₀ : |x₀| ≤ ε₀ := hx₀_stab.trans hδ_stab_le
  have hx₀_sq : x₀ ^ 2 ≤ 1 / (6 * (a + C + 1)) := by
    have h1 : x₀ ≤ Real.sqrt (1 / (6 * (a + C + 1))) := hx₀_le.trans (min_le_right _ _)
    calc x₀ ^ 2 ≤ (Real.sqrt (1 / (6 * (a + C + 1)))) ^ 2 := by gcongr
      _ = 1 / (6 * (a + C + 1)) := Real.sq_sqrt (by positivity)
  obtain ⟨r_pol, hr_pol_cont, hr_pol_prop, htau_eq⟩ := hint x₀ hx₀_pos hx₀_int
  obtain ⟨hx0, hv0, hsol_xv, hstab_xv⟩ := hstab x₀ hx₀_stab 0 le_rfl
  -- Local bound `|f u| ≤ (a + C) * u ^ 2` for `|u| ≤ ε₀`
  have hf_quad : ∀ u : ℝ, |u| ≤ ε₀ → |f u| ≤ (a + C) * u ^ 2 := by
    intro u hu
    have hrem := (hloc u hu).2.2.2
    have hu_sq_le1 : u ^ 2 ≤ 1 := by
      have h1 : |u| ≤ 1 := hu.trans hε₀_le1
      have h2 : |u| ^ 2 ≤ 1 ^ 2 := by gcongr
      simpa [sq_abs] using h2
    have hpow4 : |u| ^ 4 ≤ u ^ 2 := by
      have h4 : |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      rw [h4, sq_abs]; nlinarith [sq_nonneg u]
    have htri : |f u| ≤ |f u + a * u ^ 2| + |a * u ^ 2| := by
      have hsub := abs_sub (f u + a * u ^ 2) (a * u ^ 2)
      simpa using hsub
    rw [abs_mul, abs_of_pos ha, abs_sq] at htri
    nlinarith [sq_nonneg u]
  -- Integral bound `|∫ u in 0..z, u * f u| ≤ (a + C) * z ^ 4` for `|z| ≤ ε₀`
  have hint_uf : ∀ z : ℝ, |z| ≤ ε₀ → |∫ u in (0 : ℝ)..z, u * f u| ≤ (a + C) * z ^ 4 := by
    intro z hz
    have h_le : ‖∫ u in (0 : ℝ)..z, u * f u‖ ≤ ((a + C) * |z| ^ 3) * |z - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      have hu_abs : |u| ≤ |z| := by
        rw [Set.mem_uIoc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos h1, abs_of_pos (lt_of_lt_of_le h1 h2)]; exact h2
        · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1.le h2)]; linarith
      have hu_ε : |u| ≤ ε₀ := hu_abs.trans hz
      rw [Real.norm_eq_abs, abs_mul]
      calc |u| * |f u| ≤ |z| * ((a + C) * u ^ 2) := by
            gcongr; exact hf_quad u hu_ε
        _ ≤ |z| * ((a + C) * |z| ^ 2) := by
            have hu2 : u ^ 2 ≤ |z| ^ 2 := by rw [← sq_abs u]; gcongr
            gcongr
        _ = (a + C) * |z| ^ 3 := by ring
    rw [Real.norm_eq_abs, sub_zero] at h_le
    calc |∫ u in (0 : ℝ)..z, u * f u| ≤ ((a + C) * |z| ^ 3) * |z| := h_le
      _ = (a + C) * (|z| ^ 2) ^ 2 := by ring
      _ = (a + C) * z ^ 4 := by rw [sq_abs]; ring
  -- Radial deviation bound `|r_pol φ ^ 2 - x₀ ^ 2| ≤ 20 * (a + C) * x₀ ^ 4` via energy conservation
  have hr_diff_sq : ∀ φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2),
      |r_pol φ ^ 2 - x₀ ^ 2| ≤ 20 * (a + C) * x₀ ^ 4 := by
    intro φ hφ
    obtain ⟨t_φ, ht_φ_mem, hx_φ_eq, hv_φ_eq⟩ := (hr_pol_prop φ hφ).2.2.2.2
    have hE := energy_eq_initial_of_nonneg hf.1.continuous hsol_xv ht_φ_mem.1
    simp only [pendulumEnergy_def] at hE
    rw [hx0, hv0] at hE
    have hsplit : ∀ z : ℝ,
        ∫ u in (0 : ℝ)..z, u * (1 + f u) = z ^ 2 / 2 + ∫ u in (0 : ℝ)..z, u * f u := by
      intro z
      have hlin : (fun u : ℝ ↦ u * (1 + f u)) = (fun u : ℝ ↦ u + u * f u) := by
        ext u; ring
      rw [hlin, intervalIntegral.integral_add (f := fun u : ℝ ↦ u) (g := fun u : ℝ ↦ u * f u)
        (continuous_id.intervalIntegrable 0 z)
        ((continuous_id.mul hf.1.continuous).intervalIntegrable 0 z)]
      have hsq : ∫ u in (0 : ℝ)..z, u = z ^ 2 / 2 := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u _ ↦ by simpa using ((hasDerivAt_pow 2 u).div_const 2))
          (continuous_id.intervalIntegrable 0 z)
        simpa only [id_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          sub_zero] using h
      linarith
    rw [hsplit (pendulumX f x₀ 0 t_φ), hsplit x₀] at hE
    have hr_sq : r_pol φ ^ 2 = pendulumX f x₀ 0 t_φ ^ 2 + pendulumV f x₀ 0 t_φ ^ 2 := by
      rw [hx_φ_eq, hv_φ_eq]
      calc r_pol φ ^ 2 = r_pol φ ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by
            rw [Real.sin_sq_add_cos_sq, mul_one]
        _ = (r_pol φ * Real.sin φ) ^ 2 + (r_pol φ * Real.cos φ) ^ 2 := by ring
    have hx_φ_sq : pendulumX f x₀ 0 t_φ ^ 2 ≤ 3 * x₀ ^ 2 := by
      rw [hx_φ_eq]
      calc (r_pol φ * Real.sin φ) ^ 2 = r_pol φ ^ 2 * Real.sin φ ^ 2 := by ring
        _ ≤ (3 * x₀ ^ 2) * 1 := by
            gcongr
            · exact (hr_pol_prop φ hφ).2.1
            · exact Real.sin_sq_le_one _
        _ = 3 * x₀ ^ 2 := mul_one _
    have h1 := hint_uf (pendulumX f x₀ 0 t_φ) (hstab_xv t_φ ht_φ_mem.1).1.le
    have h2 := hint_uf x₀ hx₀_ε₀
    have hpow4_φ : pendulumX f x₀ 0 t_φ ^ 4 ≤ 9 * x₀ ^ 4 := by
      calc pendulumX f x₀ 0 t_φ ^ 4 = (pendulumX f x₀ 0 t_φ ^ 2) ^ 2 := by ring
        _ ≤ (3 * x₀ ^ 2) ^ 2 := by gcongr
        _ = 9 * x₀ ^ 4 := by ring
    have hdiff_eq : r_pol φ ^ 2 - x₀ ^ 2 =
        2 * ((∫ u in (0 : ℝ)..x₀, u * f u) - (∫ u in (0 : ℝ)..pendulumX f x₀ 0 t_φ, u * f u)) := by
      linarith
    rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_sub (∫ u in (0 : ℝ)..x₀, u * f u)
      (∫ u in (0 : ℝ)..pendulumX f x₀ 0 t_φ, u * f u)
    nlinarith [sq_nonneg x₀]
  -- Pointwise integrand comparison on `[π/2, 3π/2]`
  have hint_expand : Real.pi + 3 * a * Real.pi / 8 * x₀ ^ 2 =
      ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), (1 + a * x₀ ^ 2 * Real.sin φ ^ 4) := by
    have h1 : ∫ _φ in (Real.pi / 2)..(3 * Real.pi / 2), (1 : ℝ) = Real.pi := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    have h2 : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), a * x₀ ^ 2 * Real.sin φ ^ 4 =
        a * x₀ ^ 2 * (3 * Real.pi / 8) := by
      rw [intervalIntegral.integral_const_mul, integral_sin_pow_four]
    rw [intervalIntegral.integral_add (f := fun _ ↦ (1 : ℝ))
      (g := fun φ ↦ a * x₀ ^ 2 * Real.sin φ ^ 4)
      (continuous_const.intervalIntegrable _ _)
      ((continuous_const.mul (Real.continuous_sin.pow 4)).intervalIntegrable _ _), h1, h2]
    ring
  rw [htau_eq, hint_expand, ← intervalIntegral.integral_sub]
  · have hbound : ‖∫ φ in (Real.pi / 2)..(3 * Real.pi / 2),
        (1 / polarThetaRHS f 0 φ (r_pol φ * Real.sin φ) - (1 + a * x₀ ^ 2 * Real.sin φ ^ 4))‖ ≤
        (2 * (9 * C + 27 * a * (a + C)) * x₀ ^ 4) * |3 * Real.pi / 2 - Real.pi / 2| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun φ hφ ↦ ?_
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hφ
      have hφ_mem : φ ∈ Icc (Real.pi / 2) (3 * Real.pi / 2) := ⟨hφ.1.le, hφ.2⟩
      obtain ⟨t_φ, ht_φ_mem, hx_φ_eq, _⟩ := (hr_pol_prop φ hφ_mem).2.2.2.2
      have hx_φ_ε : |r_pol φ * Real.sin φ| ≤ ε₀ := by
        rw [← hx_φ_eq]; exact (hstab_xv t_φ ht_φ_mem.1).1.le
      rw [Real.norm_eq_abs]
      exact conservative_integrand_bound ha hC hloc hf_quad hx_φ_ε
        (hr_pol_prop φ hφ_mem).2.1 (hr_diff_sq φ hφ_mem)
    rw [Real.norm_eq_abs] at hbound
    have hlen : |3 * Real.pi / 2 - Real.pi / 2| = Real.pi := by
      have : 3 * Real.pi / 2 - Real.pi / 2 = Real.pi := by ring
      rw [this, abs_of_pos Real.pi_pos]
    rw [hlen] at hbound
    dsimp [K]
    linarith
  · refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const ?_ ?_)
    · have hcont_den : Continuous (fun θ ↦ polarThetaRHS f 0 θ (r_pol θ * Real.sin θ)) := by
        have h1 := hf.1.continuous
        simp only [polarThetaRHS_def]; fun_prop
      exact hcont_den.continuousOn
    · intro φ hφ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      exact (hr_pol_prop φ hφ).2.2.1.ne'
  · exact (continuous_const.add
      (continuous_const.mul (Real.continuous_sin.pow 4))).intervalIntegrable _ _

/-- Limit form of the repaired Lemma 2.2 conservative expansion (`lemm: half-tau`):
`(τ̂(x₀, 0) - π) / x₀ ^ 2 → 3 a π / 8` as `x₀ → 0⁺`. -/
theorem tendsto_halfOscillationTime_conservative_sub_div_sq {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    Filter.Tendsto (fun x₀ ↦ (halfOscillationTime f x₀ 0 - Real.pi) / x₀ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (3 * a * Real.pi / 8)) := by
  obtain ⟨δ, hδ, K, hK⟩ := halfOscillationTime_conservative_asymptotic hf
  have hK_nn : 0 ≤ K := by
    have h0 := hK δ hδ le_rfl
    have habs := abs_nonneg (halfOscillationTime f δ 0 - (Real.pi + 3 * a * Real.pi / 8 * δ ^ 2))
    have hpos : 0 < δ ^ 4 := by positivity
    nlinarith
  have hlim0 : Filter.Tendsto (fun x₀ : ℝ ↦ K * x₀ ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcont : Continuous (fun x₀ : ℝ ↦ K * x₀ ^ 2) := continuous_const.mul (continuous_pow 2)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (α := ℝ) (E := ℝ) ?_ hlim0
  filter_upwards [Ioo_mem_nhdsGT hδ] with x₀ hx₀
  rw [Real.norm_eq_abs]
  have hx₀_sq_pos : 0 < x₀ ^ 2 := sq_pos_of_pos hx₀.1
  have h1 := hK x₀ hx₀.1 hx₀.2.le
  have heq : (halfOscillationTime f x₀ 0 - Real.pi) / x₀ ^ 2 - 3 * a * Real.pi / 8 =
      (halfOscillationTime f x₀ 0 - (Real.pi + 3 * a * Real.pi / 8 * x₀ ^ 2)) / x₀ ^ 2 := by
    field_simp [hx₀.1.ne']; ring
  rw [heq, abs_div, abs_of_pos hx₀_sq_pos, div_le_iff₀ hx₀_sq_pos]
  calc |halfOscillationTime f x₀ 0 - (Real.pi + 3 * a * Real.pi / 8 * x₀ ^ 2)|
    _ ≤ K * x₀ ^ 4 := h1
    _ = K * x₀ ^ 2 * x₀ ^ 2 := by ring

end

end Papers.arxiv_2101_09400

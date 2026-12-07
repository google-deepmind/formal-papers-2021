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
public import Papers.arxiv_2101_09400.Defs

/-!
# Variation of Parameters and Conservative Small-Amplitude Asymptotics

This module formalizes Section 2 (`eq:pendulum-phase`, `eq:var-par1`, `lemm:estimate`) of
Jaime Arango, *Oscillation time and damping coefficients in a nonlinear pendulum*
(`arXiv:2101.09400v2`):
1. Duhamel's variation-of-parameters representation (`eq:var-par1`) for forced underdamped linear
   oscillators `u'' + 2 * α * u' + u = g(t)` and for the nonlinear pendulum (`eq:pendulum-phase`),
   proved via angle-addition factorization without differentiation under the integral sign.
2. Small-amplitude conservative (`α = 0`) expansion (`lemm:estimate`, `eq:xv_conserv`):
   `x(t) = x₀ * cos t + R₁(t, x₀)` and `v(t) = -x₀ * sin t + R₂(t, x₀)` with
   `|Rᵢ(t, x₀)| ≤ C * |x₀| ^ 3` on any fixed bounded time horizon `[0, T]`, proved via Gronwall's
   inequality.
3. Odd reflection symmetry `(x(t, -x₀, α), v(t, -x₀, α)) = (-x(t, x₀, α), -v(t, x₀, α))` for
   locally even restoring forces, and conservative time-reversal symmetry at `α = 0`.
-/

namespace Papers.arxiv_2101_09400

@[expose] public section

open Set Real MeasureTheory intervalIntegral
open scoped NNReal

/-! ### 0. Local Quantitative Radius for Softening Restoring Forces -/

/-- Extracts a closed neighborhood `[-ε₀, ε₀]` (`0 < ε₀ ≤ 1`) on which `f` is even, bounded by
`1 / 2`, keeps `1 + f u > 0`, and satisfies `|f u + a * u ^ 2| ≤ C * |u| ^ 4`. -/
lemma exists_softening_local_radius {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ε₀ ≤ 1 ∧ ∀ u : ℝ, |u| ≤ ε₀ →
      f (-u) = f u ∧ |f u| ≤ 1 / 2 ∧ 0 < 1 + f u ∧ |f u + a * u ^ 2| ≤ C * |u| ^ 4 := by
  obtain ⟨_, ha, ε, hε, C, hC, hloc⟩ := hf
  let ε₀ : ℝ := min (min (ε / 2) 1) (min (1 / (4 * (a + 1))) (1 / (4 * (C + 1))))
  have hε₀ : 0 < ε₀ :=
    lt_min (lt_min (by positivity) zero_lt_one) (lt_min (by positivity) (by positivity))
  have hε₀_le1 : ε₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨ε₀, hε₀, C, hC, hε₀_le1, fun u hu ↦ ?_⟩
  have huε : |u| < ε := lt_of_le_of_lt (hu.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (by linarith)
  have hu1 : |u| ≤ 1 := hu.trans hε₀_le1
  have hu_nn : 0 ≤ |u| := abs_nonneg u
  have hu_sq_le : |u| ^ 2 ≤ |u| := by nlinarith
  have hu_pow4_le : |u| ^ 4 ≤ |u| := by
    have : |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
    have : 0 ≤ |u| ^ 2 := sq_nonneg |u|
    nlinarith
  have hu_a : |u| ≤ 1 / (4 * (a + 1)) := hu.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu_C : |u| ≤ 1 / (4 * (C + 1)) := hu.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha_term : a * u ^ 2 ≤ 1 / 4 := by
    have h1 : a * u ^ 2 = a * |u| ^ 2 := by rw [sq_abs]
    have h2 : |u| * (4 * (a + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hu_a
    nlinarith
  have hC_term : C * |u| ^ 4 ≤ 1 / 4 := by
    have h2 : |u| * (4 * (C + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hu_C
    nlinarith
  obtain ⟨heven, hrem⟩ := hloc u huε
  have hfu_abs : |f u| ≤ 1 / 2 := by
    have htri : |f u| ≤ |f u + a * u ^ 2| + |a * u ^ 2| := by
      have : f u = (f u + a * u ^ 2) - a * u ^ 2 := by ring
      calc |f u| = |(f u + a * u ^ 2) - a * u ^ 2| := by rw [← this]
        _ ≤ |f u + a * u ^ 2| + |a * u ^ 2| := abs_sub _ _
    have habs_a : |a * u ^ 2| = a * u ^ 2 := abs_of_nonneg (by positivity)
    linarith
  have hpos : 0 < 1 + f u := by
    have := (abs_le.mp hfu_abs).1
    linarith
  exact ⟨heven, hfu_abs, hpos, hrem⟩

/-! ### 1. Duhamel Variation-of-Parameters Representation (`eq:var-par1`) -/

/-- First-component Duhamel forced integral for `u'' + 2 * α * u' + u = g(t)` with zero initial
data, written in factored form so `t` appears only in the upper limit. -/
noncomputable def duhamelForcedX (α : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  let ω := underdampedFreq α;
  (Real.exp (-α * t) / ω) *
    (Real.sin (ω * t) * (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (ω * s) * g s) -
     Real.cos (ω * t) * (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (ω * s) * g s))

theorem duhamelForcedX_def (α : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    duhamelForcedX α g t =
      (Real.exp (-α * t) / underdampedFreq α) *
        (Real.sin (underdampedFreq α * t) *
            (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (underdampedFreq α * s) * g s) -
         Real.cos (underdampedFreq α * t) *
            (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (underdampedFreq α * s) * g s)) := rfl

/-- Second-component Duhamel forced integral (`d/dt duhamelForcedX`). -/
noncomputable def duhamelForcedV (α : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  let ω := underdampedFreq α;
  (Real.exp (-α * t) / ω) *
    ((ω * Real.cos (ω * t) - α * Real.sin (ω * t)) *
        (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (ω * s) * g s) +
     (ω * Real.sin (ω * t) + α * Real.cos (ω * t)) *
        (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (ω * s) * g s))

theorem duhamelForcedV_def (α : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    duhamelForcedV α g t =
      (Real.exp (-α * t) / underdampedFreq α) *
        ((underdampedFreq α * Real.cos (underdampedFreq α * t) -
            α * Real.sin (underdampedFreq α * t)) *
            (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (underdampedFreq α * s) * g s) +
         (underdampedFreq α * Real.sin (underdampedFreq α * t) +
            α * Real.cos (underdampedFreq α * t)) *
            (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (underdampedFreq α * s) * g s)) := rfl

/-- Equivalence of `duhamelForcedX` with the standard convolution integral
`(1 / ω) * ∫_0^t e^{-α(t-s)} sin(ω(t-s)) g(s) ds` (`eq:var-par1`). -/
theorem duhamelForcedX_eq_integral {α : ℝ} (hα0 : -1 < α) (hα1 : α < 1)
    {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    duhamelForcedX α g t =
      (1 / underdampedFreq α) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (-α * (t - s)) * Real.sin (underdampedFreq α * (t - s)) * g s := by
  have _ := underdampedFreq_pos hα1 hα0
  set ω := underdampedFreq α
  have hc1 : Continuous (fun s ↦ Real.exp (α * s) * Real.cos (ω * s) * g s) := by fun_prop
  have hc2 : Continuous (fun s ↦ Real.exp (α * s) * Real.sin (ω * s) * g s) := by fun_prop
  have h1 : Real.sin (ω * t) * (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (ω * s) * g s) =
      ∫ s in (0 : ℝ)..t, Real.sin (ω * t) * (Real.exp (α * s) * Real.cos (ω * s) * g s) :=
    (intervalIntegral.integral_const_mul _ _).symm
  have h2 : Real.cos (ω * t) * (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (ω * s) * g s) =
      ∫ s in (0 : ℝ)..t, Real.cos (ω * t) * (Real.exp (α * s) * Real.sin (ω * s) * g s) :=
    (intervalIntegral.integral_const_mul _ _).symm
  dsimp only [duhamelForcedX]
  rw [h1, h2, ← integral_sub (hc1.const_mul _ |>.intervalIntegrable 0 t)
    (hc2.const_mul _ |>.intervalIntegrable 0 t),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply integral_congr
  intro s _
  dsimp only
  have hexp : Real.exp (-α * (t - s)) = Real.exp (-α * t) * Real.exp (α * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsin : Real.sin (ω * (t - s)) =
      Real.sin (ω * t) * Real.cos (ω * s) - Real.cos (ω * t) * Real.sin (ω * s) := by
    have : ω * (t - s) = ω * t - ω * s := by ring
    rw [this, Real.sin_sub]
  rw [hexp, hsin]
  ring

/-- Equivalence of `duhamelForcedV` with the standard convolution integral
`(1 / ω) * ∫_0^t e^{-α(t-s)} (ω cos(ω(t-s)) - α sin(ω(t-s))) g(s) ds` (`eq:var-par1`). -/
theorem duhamelForcedV_eq_integral {α : ℝ} (hα0 : -1 < α) (hα1 : α < 1)
    {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    duhamelForcedV α g t =
      (1 / underdampedFreq α) *
        ∫ s in (0 : ℝ)..t,
          Real.exp (-α * (t - s)) *
            (underdampedFreq α * Real.cos (underdampedFreq α * (t - s)) -
              α * Real.sin (underdampedFreq α * (t - s))) * g s := by
  have _ := underdampedFreq_pos hα1 hα0
  set ω := underdampedFreq α
  have hc1 : Continuous (fun s ↦ Real.exp (α * s) * Real.cos (ω * s) * g s) := by fun_prop
  have hc2 : Continuous (fun s ↦ Real.exp (α * s) * Real.sin (ω * s) * g s) := by fun_prop
  have h1 : (ω * Real.cos (ω * t) - α * Real.sin (ω * t)) *
      (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.cos (ω * s) * g s) =
      ∫ s in (0 : ℝ)..t, (ω * Real.cos (ω * t) - α * Real.sin (ω * t)) *
        (Real.exp (α * s) * Real.cos (ω * s) * g s) :=
    (intervalIntegral.integral_const_mul _ _).symm
  have h2 : (ω * Real.sin (ω * t) + α * Real.cos (ω * t)) *
      (∫ s in (0 : ℝ)..t, Real.exp (α * s) * Real.sin (ω * s) * g s) =
      ∫ s in (0 : ℝ)..t, (ω * Real.sin (ω * t) + α * Real.cos (ω * t)) *
        (Real.exp (α * s) * Real.sin (ω * s) * g s) :=
    (intervalIntegral.integral_const_mul _ _).symm
  dsimp only [duhamelForcedV]
  rw [h1, h2, ← integral_add (hc1.const_mul _ |>.intervalIntegrable 0 t)
    (hc2.const_mul _ |>.intervalIntegrable 0 t),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply integral_congr
  intro s _
  dsimp only
  have hexp : Real.exp (-α * (t - s)) = Real.exp (-α * t) * Real.exp (α * s) := by
    rw [← Real.exp_add]; congr 1; ring
  have hcos : Real.cos (ω * (t - s)) =
      Real.cos (ω * t) * Real.cos (ω * s) + Real.sin (ω * t) * Real.sin (ω * s) := by
    have : ω * (t - s) = ω * t - ω * s := by ring
    rw [this, Real.cos_sub]
  have hsin : Real.sin (ω * (t - s)) =
      Real.sin (ω * t) * Real.cos (ω * s) - Real.cos (ω * t) * Real.sin (ω * s) := by
    have : ω * (t - s) = ω * t - ω * s := by ring
    rw [this, Real.sin_sub]
  rw [hexp, hcos, hsin]
  ring

@[simp]
theorem duhamelForcedX_zero (α : ℝ) (g : ℝ → ℝ) : duhamelForcedX α g 0 = 0 := by
  simp [duhamelForcedX]

@[simp]
theorem duhamelForcedV_zero (α : ℝ) (g : ℝ → ℝ) : duhamelForcedV α g 0 = 0 := by
  simp [duhamelForcedV]

theorem hasDerivAt_duhamelForcedX {α : ℝ} (hα0 : -1 < α) (hα1 : α < 1)
    {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (duhamelForcedX α g) (duhamelForcedV α g t) t := by
  have _ := underdampedFreq_pos hα1 hα0
  set ω := underdampedFreq α
  have hc1 : Continuous (fun s ↦ Real.exp (α * s) * Real.cos (ω * s) * g s) := by fun_prop
  have hc2 : Continuous (fun s ↦ Real.exp (α * s) * Real.sin (ω * s) * g s) := by fun_prop
  set I₁ : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (α * s) * Real.cos (ω * s) * g s
  set I₂ : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (α * s) * Real.sin (ω * s) * g s
  have hI₁ : HasDerivAt I₁ (Real.exp (α * t) * Real.cos (ω * t) * g t) t :=
    integral_hasDerivAt_right (hc1.intervalIntegrable 0 t)
      (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt
  have hI₂ : HasDerivAt I₂ (Real.exp (α * t) * Real.sin (ω * t) * g t) t :=
    integral_hasDerivAt_right (hc2.intervalIntegrable 0 t)
      (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt
  have hlin_a : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have hlin_w : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hexp : HasDerivAt (fun s ↦ Real.exp (-α * s) / ω)
      ((-α * Real.exp (-α * t)) / ω) t := by
    convert ((Real.hasDerivAt_exp (-α * t)).comp t hlin_a).div_const ω using 1
    · rfl
    · ring
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin_w
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hlin_w
  have hprod := hexp.mul ((hsin.mul hI₁).sub (hcos.mul hI₂))
  convert hprod using 1
  · rfl
  · dsimp only [duhamelForcedV, ω, I₁, I₂]
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring

theorem hasDerivAt_duhamelForcedV {α : ℝ} (hα0 : -1 < α) (hα1 : α < 1)
    {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ) :
    HasDerivAt (duhamelForcedV α g)
      (-2 * α * duhamelForcedV α g t - duhamelForcedX α g t + g t) t := by
  have hω : underdampedFreq α ≠ 0 := (underdampedFreq_pos hα1 hα0).ne'
  have hω2 : α ^ 2 + (underdampedFreq α) ^ 2 = 1 :=
    alpha_sq_add_underdampedFreq_sq (by nlinarith)
  set ω := underdampedFreq α
  have hc1 : Continuous (fun s ↦ Real.exp (α * s) * Real.cos (ω * s) * g s) := by fun_prop
  have hc2 : Continuous (fun s ↦ Real.exp (α * s) * Real.sin (ω * s) * g s) := by fun_prop
  set I₁ : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (α * s) * Real.cos (ω * s) * g s
  set I₂ : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (α * s) * Real.sin (ω * s) * g s
  have hI₁ : HasDerivAt I₁ (Real.exp (α * t) * Real.cos (ω * t) * g t) t :=
    integral_hasDerivAt_right (hc1.intervalIntegrable 0 t)
      (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt
  have hI₂ : HasDerivAt I₂ (Real.exp (α * t) * Real.sin (ω * t) * g t) t :=
    integral_hasDerivAt_right (hc2.intervalIntegrable 0 t)
      (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt
  have hlin_a : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  have hlin_w : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  have hexp : HasDerivAt (fun s ↦ Real.exp (-α * s) / ω)
      ((-α * Real.exp (-α * t)) / ω) t := by
    convert ((Real.hasDerivAt_exp (-α * t)).comp t hlin_a).div_const ω using 1
    · rfl
    · ring
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
    (Real.hasDerivAt_sin (ω * t)).comp t hlin_w
  have hcos : HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t :=
    (Real.hasDerivAt_cos (ω * t)).comp t hlin_w
  have hc_term : HasDerivAt (fun s ↦ ω * Real.cos (ω * s) - α * Real.sin (ω * s))
      (ω * (-Real.sin (ω * t) * ω) - α * (Real.cos (ω * t) * ω)) t :=
    (hcos.const_mul ω).sub (hsin.const_mul α)
  have hs_term : HasDerivAt (fun s ↦ ω * Real.sin (ω * s) + α * Real.cos (ω * s))
      (ω * (Real.cos (ω * t) * ω) + α * (-Real.sin (ω * t) * ω)) t :=
    (hsin.const_mul ω).add (hcos.const_mul α)
  have hprod := hexp.mul ((hc_term.mul hI₁).add (hs_term.mul hI₂))
  convert hprod using 1
  · rfl
  · dsimp only [duhamelForcedX, duhamelForcedV, ω]
    simp only [Pi.mul_apply, Pi.add_apply]
    have hexp_cancel : Real.exp (-α * t) * Real.exp (α * t) = 1 := by
      rw [← Real.exp_add]; simp
    have htrig : Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (ω * t)
    have hident :
        ((-α * Real.exp (-α * t)) / ω) *
            ((ω * Real.cos (ω * t) - α * Real.sin (ω * t)) * I₁ t +
              (ω * Real.sin (ω * t) + α * Real.cos (ω * t)) * I₂ t) +
          (Real.exp (-α * t) / ω) *
            (((ω * (-Real.sin (ω * t) * ω) - α * (Real.cos (ω * t) * ω)) * I₁ t +
                (ω * Real.cos (ω * t) - α * Real.sin (ω * t)) *
                  (Real.exp (α * t) * Real.cos (ω * t) * g t)) +
              ((ω * (Real.cos (ω * t) * ω) + α * (-Real.sin (ω * t) * ω)) * I₂ t +
                (ω * Real.sin (ω * t) + α * Real.cos (ω * t)) *
                  (Real.exp (α * t) * Real.sin (ω * t) * g t))) =
        (-2 * α *
            ((Real.exp (-α * t) / ω) *
              ((ω * Real.cos (ω * t) - α * Real.sin (ω * t)) * I₁ t +
                (ω * Real.sin (ω * t) + α * Real.cos (ω * t)) * I₂ t)) -
          (Real.exp (-α * t) / ω) *
            (Real.sin (ω * t) * I₁ t - Real.cos (ω * t) * I₂ t)) +
        (Real.exp (-α * t) / ω) *
          ((1 - (α ^ 2 + ω ^ 2)) *
              (Real.sin (ω * t) * I₁ t - Real.cos (ω * t) * I₂ t) +
            ω * Real.exp (α * t) *
              (Real.cos (ω * t) ^ 2 + Real.sin (ω * t) ^ 2) * g t) := by
      simp only [div_eq_mul_inv]
      ring
    rw [hident]
    have hω2' : α ^ 2 + ω ^ 2 = 1 := hω2
    rw [hω2', htrig, sub_self, zero_mul, zero_add, mul_one]
    have hpre : (Real.exp (-α * t) / ω) * (ω * Real.exp (α * t) * g t) =
        (Real.exp (-α * t) * Real.exp (α * t)) * (ω / ω) * g t := by ring
    rw [hpre, hexp_cancel, div_self hω, one_mul, one_mul]

/-- Uniqueness for the forced linear underdamped oscillator: any forward solution `(u, w)` on
`[0, T]` of `u' = w`, `w' = -2 * α * w - u + g(t)` with `u(0) = x₀, w(0) = 0` coincides with
`linearPendulumX x₀ α + duhamelForcedX α g` and `linearPendulumV x₀ α + duhamelForcedV α g`. -/
theorem eq_linear_plus_duhamel_of_forced {α T x₀ : ℝ} (hα0 : -1 < α) (hα1 : α < 1)
    {g : ℝ → ℝ} (hg : Continuous g) {u w : ℝ → ℝ}
    (hu0 : u 0 = x₀) (hw0 : w 0 = 0)
    (hsol : ∀ t ∈ Icc 0 T,
      HasDerivAt u (w t) t ∧ HasDerivAt w (-2 * α * w t - u t + g t) t) :
    ∀ t ∈ Icc 0 T,
      u t = linearPendulumX x₀ α t + duhamelForcedX α g t ∧
      w t = linearPendulumV x₀ α t + duhamelForcedV α g t := by
  let dx : ℝ → ℝ := fun t ↦ u t - (linearPendulumX x₀ α t + duhamelForcedX α g t)
  let dv : ℝ → ℝ := fun t ↦ w t - (linearPendulumV x₀ α t + duhamelForcedV α g t)
  have hhom : IsPendulumPhaseSolOn (fun _ ↦ 0) α (Icc 0 T) dx dv := by
    intro t ht
    obtain ⟨hdu, hdw⟩ := hsol t ht
    have hdx : HasDerivAt dx (dv t) t := by
      convert hdu.sub ((hasDerivAt_linearPendulumX x₀ α t hα0 hα1).add
        (hasDerivAt_duhamelForcedX hα0 hα1 hg t)) using 1
    have hdv : HasDerivAt dv (-2 * α * dv t - dx t) t := by
      convert hdw.sub ((hasDerivAt_linearPendulumV x₀ α t hα0 hα1).add
        (hasDerivAt_duhamelForcedV hα0 hα1 hg t)) using 1
      dsimp [dx, dv]; ring
    convert (HasDerivAt.prodMk hdx hdv).hasDerivWithinAt using 1
    simp [pendulumRHS_def]
  have hzero : IsPendulumPhaseSolOn (fun _ ↦ 0) α (Icc 0 T) (fun _ ↦ 0) (fun _ ↦ 0) := by
    intro t _
    convert (HasDerivAt.prodMk (hasDerivAt_const t (0 : ℝ))
      (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt using 1
    simp [pendulumRHS_def]
  have hcont_dx : ContinuousOn (fun s ↦ |dx s|) (Icc 0 T) :=
    continuous_abs.comp_continuousOn fun s hs ↦
      ((hsol s hs).1.sub ((hasDerivAt_linearPendulumX x₀ α s hα0 hα1).add
        (hasDerivAt_duhamelForcedX hα0 hα1 hg s))).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_dx
  let ε₀ : ℝ := max M 1
  have hε₀ : 0 < ε₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have heq := pendulum_sol_unique_on_Icc contDiff_const hε₀ hhom hzero
    (fun s hs ↦ by
      have h1 := hM s hs
      rw [Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_left M 1))
    (fun _ _ ↦ by simpa using hε₀.le)
    (by simp [dx, dv, hu0, hw0, linearPendulumX_zero x₀ α hα0 hα1])
  intro t ht
  have hp := heq ht
  have hp1 : dx t = 0 := congrArg Prod.fst hp
  have hp2 : dv t = 0 := congrArg Prod.snd hp
  exact ⟨sub_eq_zero.mp hp1, sub_eq_zero.mp hp2⟩

/-- Duhamel's variation-of-parameters identity (`eq:var-par1`) on `[0, ∞)` for the nonlinear
pendulum solution `(pendulumX f x₀ α, pendulumV f x₀ α)`. -/
theorem pendulum_variation_of_parameters {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ t ≥ 0,
      pendulumX f x₀ α t =
        linearPendulumX x₀ α t -
          (1 / underdampedFreq α) *
            ∫ s in (0 : ℝ)..t,
              Real.exp (-α * (t - s)) * Real.sin (underdampedFreq α * (t - s)) *
                (pendulumX f x₀ α s * f (pendulumX f x₀ α s)) ∧
      pendulumV f x₀ α t =
        linearPendulumV x₀ α t -
          (1 / underdampedFreq α) *
            ∫ s in (0 : ℝ)..t,
              Real.exp (-α * (t - s)) *
                (underdampedFreq α * Real.cos (underdampedFreq α * (t - s)) -
                  α * Real.sin (underdampedFreq α * (t - s))) *
                (pendulumX f x₀ α s * f (pendulumX f x₀ α s)) := by
  have hα_neg : -1 < α := by linarith
  obtain ⟨ε₀, hε₀, _, _, _, hloc₀⟩ := exists_softening_local_radius hf
  obtain ⟨δ, hδ, _, hsol_all⟩ := exists_forward_pendulum_sol_and_stable hf.1 hε₀
    (fun u hu ↦ (hloc₀ u hu).2.1)
  refine ⟨δ, hδ, fun x₀ hx₀ t ht ↦ ?_⟩
  obtain ⟨hx0, hv0, hsol, _⟩ := hsol_all x₀ hx₀ α hα0
  let x_ext : ℝ → ℝ := fun s ↦ pendulumX f x₀ α (max s 0)
  have hx_ext_cont : Continuous x_ext := by
    have hmax_cont : Continuous (fun τ : ℝ ↦ max τ 0) := by fun_prop
    have hcont_on : ContinuousOn (pendulumX f x₀ α) (Ici 0) :=
      fun τ hτ ↦ (HasDerivAt.continuousAt (hsol τ hτ).fst).continuousWithinAt
    exact hcont_on.comp_continuous hmax_cont (fun τ ↦ le_max_right τ 0)
  let g : ℝ → ℝ := fun s ↦ -(x_ext s * f (x_ext s))
  have hg_cont : Continuous g := by
    have hf_cont : Continuous f := hf.1.continuous
    fun_prop
  have hforced := eq_linear_plus_duhamel_of_forced (T := t) hα_neg hα1 hg_cont hx0 hv0
    (fun s hs ↦ by
      have hd2 : HasDerivAt (pendulumV f x₀ α)
          (-2 * α * pendulumV f x₀ α s - pendulumX f x₀ α s * (1 + f (pendulumX f x₀ α s))) s :=
        (hsol s hs.1).snd
      have hval :
          -2 * α * pendulumV f x₀ α s - pendulumX f x₀ α s * (1 + f (pendulumX f x₀ α s)) =
          -2 * α * pendulumV f x₀ α s - pendulumX f x₀ α s + g s := by
        dsimp [g, x_ext]
        rw [max_eq_left hs.1]
        ring
      exact ⟨(hsol s hs.1).fst, hval ▸ hd2⟩) t ⟨ht, le_rfl⟩
  rw [duhamelForcedX_eq_integral hα_neg hα1 hg_cont t,
    duhamelForcedV_eq_integral hα_neg hα1 hg_cont t] at hforced
  have hint1 :
      (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * Real.sin (underdampedFreq α * (t - s)) * g s) =
      -∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) * Real.sin (underdampedFreq α * (t - s)) *
        (pendulumX f x₀ α s * f (pendulumX f x₀ α s)) := by
    rw [← intervalIntegral.integral_neg]
    apply integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp [g, x_ext]
    rw [max_eq_left hs.1]
    ring
  have hint2 :
      (∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
        (underdampedFreq α * Real.cos (underdampedFreq α * (t - s)) -
          α * Real.sin (underdampedFreq α * (t - s))) * g s) =
      -∫ s in (0 : ℝ)..t, Real.exp (-α * (t - s)) *
        (underdampedFreq α * Real.cos (underdampedFreq α * (t - s)) -
          α * Real.sin (underdampedFreq α * (t - s))) *
        (pendulumX f x₀ α s * f (pendulumX f x₀ α s)) := by
    rw [← intervalIntegral.integral_neg]
    apply integral_congr
    intro s hs
    rw [uIcc_of_le ht] at hs
    dsimp [g, x_ext]
    rw [max_eq_left hs.1]
    ring
  rcases hforced with ⟨hx_eq, hv_eq⟩
  rw [hint1] at hx_eq
  rw [hint2] at hv_eq
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Conservative (`α = 0`) Small-Amplitude Remainder Estimate (`lemm:estimate`) -/

/-- Position remainder `R₁(t, x₀) = x(t, x₀, 0) - x₀ * cos t` (`eq:xv_conserv`). -/
noncomputable def conservativeRemX (f : ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  pendulumX f x₀ 0 t - x₀ * Real.cos t

theorem conservativeRemX_def (f : ℝ → ℝ) (x₀ t : ℝ) :
    conservativeRemX f x₀ t = pendulumX f x₀ 0 t - x₀ * Real.cos t := rfl

/-- Velocity remainder `R₂(t, x₀) = v(t, x₀, 0) - (-x₀ * sin t)` (`eq:xv_conserv`). -/
noncomputable def conservativeRemV (f : ℝ → ℝ) (x₀ t : ℝ) : ℝ :=
  pendulumV f x₀ 0 t - (-x₀ * Real.sin t)

theorem conservativeRemV_def (f : ℝ → ℝ) (x₀ t : ℝ) :
    conservativeRemV f x₀ t = pendulumV f x₀ 0 t - (-x₀ * Real.sin t) := rfl

/-- Integral representation (`eq:help`, corrected to `sin(t - s)` per `eq:var-par1`) of the
conservative remainders `R₁` and `R₂` at `α = 0`. -/
theorem conservativeRem_eq_integral {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ t ≥ 0,
      conservativeRemX f x₀ t =
        -∫ s in (0 : ℝ)..t, Real.sin (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)) ∧
      conservativeRemV f x₀ t =
        -∫ s in (0 : ℝ)..t, Real.cos (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)) := by
  obtain ⟨δ, hδ, hvp⟩ := pendulum_variation_of_parameters hf le_rfl zero_lt_one
  have hω : underdampedFreq 0 = 1 := by simp [underdampedFreq_def]
  refine ⟨δ, hδ, fun x₀ hx₀ t ht ↦ ?_⟩
  obtain ⟨hx, hv⟩ := hvp x₀ hx₀ t ht
  have hlinx : linearPendulumX x₀ 0 t = x₀ * Real.cos t := by
    simp [linearPendulumX_def, hω]; ring
  have hlinv : linearPendulumV x₀ 0 t = -x₀ * Real.sin t := by
    simp [linearPendulumV_def, hω]; ring
  rw [hlinx] at hx
  rw [hlinv] at hv
  rw [hω] at hx hv
  simp only [one_div, inv_one, one_mul, zero_mul, neg_zero, Real.exp_zero, sub_zero] at hx hv
  exact ⟨by dsimp [conservativeRemX]; linarith, by dsimp [conservativeRemV]; linarith⟩

/-- Lemma 2.1 (`lemm:estimate`, `eq:xv_conserv`): in the conservative case `α = 0`, on any
bounded interval `[0, T]` there exist `δ > 0` and `C_rem ≥ 0` such that for all `|x₀| ≤ δ` and
`t ∈ [0, T]`, `|R₁(t, x₀)| ≤ C_rem * |x₀| ^ 3` and `|R₂(t, x₀)| ≤ C_rem * |x₀| ^ 3`. -/
theorem conservative_small_amplitude_estimate {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) {T : ℝ} (hT : 0 ≤ T) :
    ∃ δ > 0, ∃ C_rem ≥ 0, ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ t ∈ Icc 0 T,
      |conservativeRemX f x₀ t| ≤ C_rem * |x₀| ^ 3 ∧
      |conservativeRemV f x₀ t| ≤ C_rem * |x₀| ^ 3 := by
  obtain ⟨ε₀, hε₀, C, hC, hε₀_le1, hloc₀⟩ := exists_softening_local_radius hf
  obtain ⟨δ_stab, hδ_stab, hδ_le_ε₀, hstab_all⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc₀ u hu).2.1)
  obtain ⟨δ_vp, hδ_vp, hrem_int⟩ := conservativeRem_eq_integral hf
  have ha : 0 < a := hf.2.1
  let F : ℝ → ℝ := fun z ↦ -(z * f z)
  have hF_smooth : ContDiff ℝ ⊤ F := (contDiff_id.mul hf.1).neg
  have hF_diff : Differentiable ℝ F := hF_smooth.differentiable (by simp)
  have hF_cont_deriv : Continuous (deriv F) := hF_smooth.continuous_deriv (by simp)
  obtain ⟨M_lip, hM_lip⟩ := isCompact_Icc (a := -ε₀) (b := ε₀).exists_bound_of_continuousOn
    hF_cont_deriv.continuousOn
  let c₂ : ℝ≥0 := ⟨max M_lip 0 + 1, by linarith [le_max_right M_lip 0]⟩
  have hc₂_pos : (0 : ℝ) < c₂ := by
    change (0 : ℝ) < max M_lip 0 + 1
    linarith [le_max_right M_lip 0]
  have hF_lip : LipschitzOnWith c₂ F (Icc (-ε₀) ε₀) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun z _ ↦ hF_diff.differentiableAt)
      (fun z hz ↦ ?_) (convex_Icc (-ε₀) ε₀)
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    have hm := (hM_lip z hz).trans (le_max_left M_lip 0)
    rw [Real.norm_eq_abs] at hm
    change |deriv F z| ≤ max M_lip 0 + 1
    linarith
  have hF_cubic : ∀ z : ℝ, |z| ≤ ε₀ → |F z| ≤ (a + C) * |z| ^ 3 := by
    intro z hz
    obtain ⟨_, _, _, hrem⟩ := hloc₀ z hz
    have hf_bound : |f z| ≤ (a + C) * |z| ^ 2 := by
      have htri : |f z| - |-(a * z ^ 2)| ≤ |f z - -(a * z ^ 2)| := abs_sub_abs_le_abs_sub _ _
      have habs : |-(a * z ^ 2)| = a * |z| ^ 2 := by
        rw [abs_neg, abs_mul, abs_of_pos ha, abs_pow]
      have hsub : f z - -(a * z ^ 2) = f z + a * z ^ 2 := by ring
      rw [habs, hsub] at htri
      have h4 : C * |z| ^ 4 ≤ C * |z| ^ 2 := by
        have : |z| ^ 4 = |z| ^ 2 * |z| ^ 2 := by ring
        rw [this]
        have hz1 : |z| ≤ 1 := hz.trans hε₀_le1
        have hsq1 : |z| ^ 2 ≤ 1 := by nlinarith [abs_nonneg z]
        have hmul : |z| ^ 2 * |z| ^ 2 ≤ |z| ^ 2 := by
          simpa using mul_le_mul_of_nonneg_right hsq1 (sq_nonneg |z|)
        exact mul_le_mul_of_nonneg_left hmul hC
      linarith
    calc |F z|
      _ = |z| * |f z| := by dsimp [F]; rw [abs_neg, abs_mul]
      _ ≤ |z| * ((a + C) * |z| ^ 2) := by gcongr
      _ = (a + C) * |z| ^ 3 := by ring
  let δ : ℝ := min δ_stab δ_vp
  have hδ : 0 < δ := lt_min hδ_stab hδ_vp
  let K_gron : ℝ := ((a + C) * T / c₂) * (Real.exp (c₂ * T) - 1)
  have hK_gron_nn : 0 ≤ K_gron := by
    have : 1 ≤ Real.exp (c₂ * T) := Real.one_le_exp (by positivity)
    dsimp [K_gron]; positivity
  let C_rem : ℝ := (a + C) * T + c₂ * K_gron
  have hC_rem_nn : 0 ≤ C_rem := by positivity
  refine ⟨δ, hδ, C_rem, hC_rem_nn, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_stab : |x₀| ≤ δ_stab := hx₀.trans (min_le_left _ _)
  have hx₀_vp : |x₀| ≤ δ_vp := hx₀.trans (min_le_right _ _)
  have hx₀_ε₀ : |x₀| ≤ ε₀ := hx₀_stab.trans hδ_le_ε₀
  obtain ⟨_, _, hsol, hstab⟩ := hstab_all x₀ hx₀_stab 0 le_rfl
  have hx_cont_nonneg : ∀ t ≥ 0, ContinuousWithinAt (pendulumX f x₀ 0) (Ici 0) t :=
    fun t ht ↦ (HasDerivAt.continuousAt (hsol t ht).fst).continuousWithinAt
  have hR1_cont : ContinuousOn (conservativeRemX f x₀) (Icc 0 T) := by
    intro t ht
    have hx_c : ContinuousWithinAt (pendulumX f x₀ 0) (Icc 0 T) t :=
      (hx_cont_nonneg t ht.1).mono (fun s hs ↦ hs.1)
    exact hx_c.sub (by fun_prop)
  have hF_bound_s : ∀ s ∈ Icc 0 T,
      |F (pendulumX f x₀ 0 s)| ≤ (c₂ : ℝ) * |conservativeRemX f x₀ s| + (a + C) * |x₀| ^ 3 := by
    intro s hs
    have hxs_ε₀ : |pendulumX f x₀ 0 s| ≤ ε₀ := (hstab s hs.1).1.le
    have hcos_ε₀ : |x₀ * Real.cos s| ≤ ε₀ := by
      calc |x₀ * Real.cos s| = |x₀| * |Real.cos s| := abs_mul _ _
        _ ≤ |x₀| * 1 := by gcongr; exact Real.abs_cos_le_one s
        _ ≤ ε₀ := by linarith
    have hlip := hF_lip.dist_le_mul (pendulumX f x₀ 0 s) (abs_le.mp hxs_ε₀)
      (x₀ * Real.cos s) (abs_le.mp hcos_ε₀)
    simp only [Real.dist_eq] at hlip
    have hcub : |F (x₀ * Real.cos s)| ≤ (a + C) * |x₀| ^ 3 := by
      calc |F (x₀ * Real.cos s)|
        _ ≤ (a + C) * |x₀ * Real.cos s| ^ 3 := hF_cubic _ hcos_ε₀
        _ = (a + C) * (|x₀| * |Real.cos s|) ^ 3 := by rw [abs_mul]
        _ ≤ (a + C) * (|x₀| * 1) ^ 3 := by gcongr; exact Real.abs_cos_le_one s
        _ = (a + C) * |x₀| ^ 3 := by ring
    have htri : |F (pendulumX f x₀ 0 s)| ≤
        |F (pendulumX f x₀ 0 s) - F (x₀ * Real.cos s)| + |F (x₀ * Real.cos s)| := by
      simpa using abs_sub_le (F (pendulumX f x₀ 0 s)) (F (x₀ * Real.cos s)) 0
    have hrem_def : pendulumX f x₀ 0 s - x₀ * Real.cos s = conservativeRemX f x₀ s := rfl
    rw [hrem_def] at hlip
    linarith
  let r_ext : ℝ → ℝ := fun s ↦ |conservativeRemX f x₀ (min (max s 0) T)|
  have hr_cont : Continuous r_ext :=
    continuous_abs.comp (hR1_cont.comp_continuous (by fun_prop)
      (fun s ↦ ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩))
  let u : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, r_ext s
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (r_ext t) t := fun t ↦
    integral_hasDerivAt_right (hr_cont.intervalIntegrable 0 t)
      (hr_cont.stronglyMeasurableAtFilter _ _) hr_cont.continuousAt
  have hr_eq : ∀ s ∈ Icc 0 T, r_ext s = |conservativeRemX f x₀ s| := by
    intro s hs
    dsimp [r_ext]
    rw [max_eq_left hs.1, min_eq_left hs.2]
  have hx_c : Continuous (fun s ↦ pendulumX f x₀ 0 (min (max s 0) T)) := by
    have hcont_on : ContinuousOn (pendulumX f x₀ 0) (Icc 0 T) :=
      fun τ hτ ↦ (hx_cont_nonneg τ hτ.1).mono (fun z hz ↦ hz.1)
    exact hcont_on.comp_continuous (by fun_prop)
      (fun s ↦ ⟨le_min (le_max_right s 0) hT, min_le_right _ _⟩)
  have hR1_le_u : ∀ t ∈ Icc 0 T,
      |conservativeRemX f x₀ t| ≤ (a + C) * T * |x₀| ^ 3 + (c₂ : ℝ) * u t := by
    intro t ht
    rw [(hrem_int x₀ hx₀_vp t ht.1).1, abs_neg]
    have hint_g : IntervalIntegrable
        (fun s ↦ (c₂ : ℝ) * r_ext s + (a + C) * |x₀| ^ 3) volume 0 t :=
      ((hr_cont.const_mul (c₂ : ℝ)).add continuous_const).intervalIntegrable 0 t
    have hint_f : IntervalIntegrable
        (fun s ↦ Real.sin (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))) volume 0 t := by
      have hc : Continuous
          (fun s ↦ Real.sin (t - s) * (-F (pendulumX f x₀ 0 (min (max s 0) T)))) := by
        fun_prop
      refine (hc.intervalIntegrable 0 t).congr ?_
      intro s hs
      rw [uIoc_of_le ht.1] at hs
      dsimp [F]
      rw [max_eq_left hs.1.le, min_eq_left (hs.2.trans ht.2)]
      ring
    calc |∫ s in (0 : ℝ)..t, Real.sin (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))|
      _ ≤ ∫ s in (0 : ℝ)..t,
            |Real.sin (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))| :=
          abs_integral_le_integral_abs ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, ((c₂ : ℝ) * r_ext s + (a + C) * |x₀| ^ 3) := by
          refine integral_mono_on ht.1 hint_f.abs hint_g (fun s hs ↦ ?_)
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          rw [abs_mul, hr_eq s hsT]
          have hsin1 : |Real.sin (t - s)| ≤ 1 := Real.abs_sin_le_one _
          have hF_eq :
              |pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)| = |F (pendulumX f x₀ 0 s)| := by
            dsimp [F]; rw [abs_neg]
          rw [hF_eq]
          have hFb := hF_bound_s s hsT
          have hFnn : 0 ≤ |F (pendulumX f x₀ 0 s)| := abs_nonneg _
          nlinarith
      _ = (c₂ : ℝ) * u t + (a + C) * |x₀| ^ 3 * t := by
          rw [integral_add ((hr_cont.const_mul (c₂ : ℝ)).intervalIntegrable 0 t)
            (continuous_const.intervalIntegrable 0 t),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
            smul_eq_mul, sub_zero]
          dsimp [u]; ring
      _ ≤ (a + C) * T * |x₀| ^ 3 + (c₂ : ℝ) * u t := by
          have : 0 ≤ (a + C) * |x₀| ^ 3 := by positivity
          nlinarith [ht.2]
  have hu_gron : ∀ t ∈ Icc 0 T, u t ≤ K_gron * |x₀| ^ 3 := by
    intro t ht
    have hu_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ u s := fun s hs ↦
      integral_nonneg hs.1 (fun τ _ ↦ abs_nonneg _)
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := u) (f' := r_ext) (a := 0) (b := T)
      (K := (c₂ : ℝ)) (ε := (a + C) * T * |x₀| ^ 3)
      (fun s _ ↦ (hu_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hu_deriv s).hasDerivWithinAt)
      (by simp [u] : ‖u 0‖ ≤ 0)
      (fun s hs ↦ by
        have hsIcc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
        rw [Real.norm_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (hu_nonneg s hsIcc)]
        rw [max_eq_left hsIcc.1, min_eq_left hsIcc.2]
        have := hR1_le_u s hsIcc
        linarith)
      t ht
    rw [Real.norm_of_nonneg (hu_nonneg t ht)] at hgb
    dsimp only [gronwallBound] at hgb
    rw [sub_zero, ite_eq_right hc₂_pos.ne'] at hgb
    simp only [zero_mul, zero_add] at hgb
    have hexp_le : Real.exp ((c₂ : ℝ) * t) - 1 ≤ Real.exp ((c₂ : ℝ) * T) - 1 := by
      gcongr
      exact ht.2
    have hcoeff_nn : 0 ≤ (a + C) * T * |x₀| ^ 3 / (c₂ : ℝ) := by positivity
    calc u t
      _ ≤ ((a + C) * T * |x₀| ^ 3 / (c₂ : ℝ)) * (Real.exp ((c₂ : ℝ) * t) - 1) := hgb
      _ ≤ ((a + C) * T * |x₀| ^ 3 / (c₂ : ℝ)) * (Real.exp ((c₂ : ℝ) * T) - 1) :=
          mul_le_mul_of_nonneg_left hexp_le hcoeff_nn
      _ = K_gron * |x₀| ^ 3 := by dsimp [K_gron]; ring
  intro t ht
  have hR1_t : |conservativeRemX f x₀ t| ≤ C_rem * |x₀| ^ 3 := by
    have := hR1_le_u t ht
    have := hu_gron t ht
    dsimp [C_rem]
    nlinarith [hc₂_pos]
  refine ⟨hR1_t, ?_⟩
  rw [(hrem_int x₀ hx₀_vp t ht.1).2, abs_neg]
  have hint_g2 : IntervalIntegrable
      (fun s ↦ (c₂ : ℝ) * r_ext s + (a + C) * |x₀| ^ 3) volume 0 t :=
    ((hr_cont.const_mul (c₂ : ℝ)).add continuous_const).intervalIntegrable 0 t
  have hint_f2 : IntervalIntegrable
      (fun s ↦ Real.cos (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))) volume 0 t := by
    have hc : Continuous
        (fun s ↦ Real.cos (t - s) * (-F (pendulumX f x₀ 0 (min (max s 0) T)))) := by
      fun_prop
    refine (hc.intervalIntegrable 0 t).congr ?_
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    dsimp [F]
    rw [max_eq_left hs.1.le, min_eq_left (hs.2.trans ht.2)]
    ring
  calc |∫ s in (0 : ℝ)..t, Real.cos (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))|
    _ ≤ ∫ s in (0 : ℝ)..t,
          |Real.cos (t - s) * (pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s))| :=
        abs_integral_le_integral_abs ht.1
    _ ≤ ∫ s in (0 : ℝ)..t, ((c₂ : ℝ) * r_ext s + (a + C) * |x₀| ^ 3) := by
        refine integral_mono_on ht.1 hint_f2.abs hint_g2 (fun s hs ↦ ?_)
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        rw [abs_mul, hr_eq s hsT]
        have hcos1 : |Real.cos (t - s)| ≤ 1 := Real.abs_cos_le_one _
        have hF_eq :
            |pendulumX f x₀ 0 s * f (pendulumX f x₀ 0 s)| = |F (pendulumX f x₀ 0 s)| := by
          dsimp [F]; rw [abs_neg]
        rw [hF_eq]
        have hFb := hF_bound_s s hsT
        have hFnn : 0 ≤ |F (pendulumX f x₀ 0 s)| := abs_nonneg _
        nlinarith
    _ = (c₂ : ℝ) * u t + (a + C) * |x₀| ^ 3 * t := by
        rw [integral_add ((hr_cont.const_mul (c₂ : ℝ)).intervalIntegrable 0 t)
          (continuous_const.intervalIntegrable 0 t),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          smul_eq_mul, sub_zero]
        dsimp [u]; ring
    _ ≤ C_rem * |x₀| ^ 3 := by
        have := hu_gron t ht
        have : 0 ≤ (a + C) * |x₀| ^ 3 := by positivity
        dsimp [C_rem]
        nlinarith [ht.2, hc₂_pos]

/-! ### 3. Odd Initial-Data Symmetry and Conservative Time-Reversal Symmetry -/

/-- Odd reflection symmetry under `x₀ ↦ -x₀`: when `f` is even on `[-ε₀, ε₀]`, the trajectory
starting at `(-x₀, 0)` is `(-x(t, x₀, α), -v(t, x₀, α))` for all `t ≥ 0` and `α ≥ 0`. -/
theorem pendulum_neg_initial {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ α : ℝ, 0 ≤ α → ∀ t ≥ 0,
      pendulumX f (-x₀) α t = -pendulumX f x₀ α t ∧
      pendulumV f (-x₀) α t = -pendulumV f x₀ α t := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc₀⟩ := exists_softening_local_radius hf
  obtain ⟨δ, hδ, _, hstab_all⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc₀ u hu).2.1)
  refine ⟨δ, hδ, fun x₀ hx₀ α hα t ht ↦ ?_⟩
  have hnx₀ : |-x₀| ≤ δ := by rwa [abs_neg]
  obtain ⟨hx0, hv0, hsol1, hstab1⟩ := hstab_all x₀ hx₀ α hα
  obtain ⟨hnx0, hnv0, hsol2, hstab2⟩ := hstab_all (-x₀) hnx₀ α hα
  have hneg_sol : IsPendulumPhaseSolOn f α (Icc 0 t)
      (fun s ↦ -pendulumX f x₀ α s) (fun s ↦ -pendulumV f x₀ α s) := by
    intro s hs
    have hd := (hsol1 s hs.1).neg
    convert hd.hasDerivWithinAt using 1
    have heven := (hloc₀ (pendulumX f x₀ α s) (hstab1 s hs.1).1.le).1
    ext
    · simp [pendulumRHS_def]
    · simp [pendulumRHS_def, heven]; ring
  have hpos_sol : IsPendulumPhaseSolOn f α (Icc 0 t)
      (pendulumX f (-x₀) α) (pendulumV f (-x₀) α) :=
    fun s hs ↦ (hsol2 s hs.1).hasDerivWithinAt
  have heq := pendulum_sol_unique_on_Icc hf.1 hε₀ hpos_sol hneg_sol
    (fun s hs ↦ (hstab2 s hs.1).1.le)
    (fun s hs ↦ by rw [abs_neg]; exact (hstab1 s hs.1).1.le)
    (by simp [hx0, hv0, hnx0, hnv0])
  have hp := heq ⟨ht, le_rfl⟩
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

/-- Conservative time-reversal symmetry at `α = 0`: if `v(τ_h, x₀, 0) = 0` at some `τ_h ≥ 0`,
then for all `s ∈ [0, τ_h]`, `x(τ_h + s, x₀, 0) = x(τ_h - s, x₀, 0)` and
`v(τ_h + s, x₀, 0) = -v(τ_h - s, x₀, 0)` (yielding `τ(x₀, 0) = 2 * τ̂(x₀, 0)`). -/
theorem conservative_time_reflection {f : ℝ → ℝ} {a : ℝ}
    (hf : HasSofteningRestoringForce f a) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| ≤ δ → ∀ τ_h : ℝ, 0 ≤ τ_h →
      pendulumV f x₀ 0 τ_h = 0 →
      ∀ s ∈ Icc 0 τ_h,
        pendulumX f x₀ 0 (τ_h + s) = pendulumX f x₀ 0 (τ_h - s) ∧
        pendulumV f x₀ 0 (τ_h + s) = -pendulumV f x₀ 0 (τ_h - s) := by
  obtain ⟨ε₀, hε₀, _, _, _, hloc₀⟩ := exists_softening_local_radius hf
  obtain ⟨δ, hδ, _, hstab_all⟩ :=
    exists_forward_pendulum_sol_and_stable hf.1 hε₀ (fun u hu ↦ (hloc₀ u hu).2.1)
  refine ⟨δ, hδ, fun x₀ hx₀ τ_h hτ_h hv_zero ↦ ?_⟩
  obtain ⟨_, _, hsol, hstab⟩ := hstab_all x₀ hx₀ 0 le_rfl
  let x₁ : ℝ → ℝ := fun s ↦ pendulumX f x₀ 0 (τ_h + s)
  let v₁ : ℝ → ℝ := fun s ↦ pendulumV f x₀ 0 (τ_h + s)
  let x₂ : ℝ → ℝ := fun s ↦ pendulumX f x₀ 0 (τ_h - s)
  let v₂ : ℝ → ℝ := fun s ↦ -pendulumV f x₀ 0 (τ_h - s)
  have h1 : IsPendulumPhaseSolOn f 0 (Icc 0 τ_h) x₁ v₁ := by
    intro s hs
    have hshift : HasDerivAt (fun r : ℝ ↦ τ_h + r) 1 s := by
      simpa using (hasDerivAt_id s).const_add τ_h
    have hd := HasDerivAt.scomp s (hsol (τ_h + s) (by linarith [hs.1])) hshift
    convert hd.hasDerivWithinAt using 1
    · rfl
    · simp [x₁, v₁]
  have h2 : IsPendulumPhaseSolOn f 0 (Icc 0 τ_h) x₂ v₂ := by
    intro s hs
    have hshift : HasDerivAt (fun r : ℝ ↦ τ_h - r) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub τ_h
    have hsol_s := hsol (τ_h - s) (by linarith [hs.2])
    have hdx0 : HasDerivAt (pendulumX f x₀ 0) (pendulumV f x₀ 0 (τ_h - s)) (τ_h - s) := hsol_s.fst
    have hdv0 : HasDerivAt (pendulumV f x₀ 0)
        (-2 * 0 * pendulumV f x₀ 0 (τ_h - s) -
          pendulumX f x₀ 0 (τ_h - s) * (1 + f (pendulumX f x₀ 0 (τ_h - s)))) (τ_h - s) :=
      hsol_s.snd
    have hdx : HasDerivAt x₂ (v₂ s) s := by
      convert hdx0.comp s hshift using 1
      · rfl
      · simp [v₂]
    have hdv : HasDerivAt v₂ (-2 * 0 * v₂ s - x₂ s * (1 + f (x₂ s))) s := by
      convert (hdv0.comp s hshift).neg using 1
      · rfl
      · ring
    convert (HasDerivAt.prodMk hdx hdv).hasDerivWithinAt using 1
    simp [pendulumRHS_def]
  have heq := pendulum_sol_unique_on_Icc hf.1 hε₀ h1 h2
    (fun s hs ↦ (hstab (τ_h + s) (by linarith [hs.1])).1.le)
    (fun s hs ↦ (hstab (τ_h - s) (by linarith [hs.2])).1.le)
    (by simp [x₁, v₁, x₂, v₂, hv_zero])
  intro s hs
  have hp : (x₁ s, v₁ s) = (x₂ s, v₂ s) := heq hs
  dsimp only [x₁, v₁, x₂, v₂] at hp
  exact Prod.mk.inj hp

end

end Papers.arxiv_2101_09400

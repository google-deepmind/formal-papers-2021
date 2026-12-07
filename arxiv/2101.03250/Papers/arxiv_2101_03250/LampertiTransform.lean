module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giang T. Nguyen, Oscar Peralta, "Wong--Zakai approximations with convergence rate for stochastic
differential equations with regime switching", arXiv:2101.03250, https://arxiv.org/abs/2101.03250.
Original paper copyright (c) 2021 Giang T. Nguyen and Oscar Peralta, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_03250.Assumptions
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

/-!
# The Lamperti Transform, Regularity, and Drift Lipschitz Properties

Spatial Lamperti transform `h_i(t, x) = ∫_{x₀}^x (σ_i(t, y))⁻¹ dy`, spatial inverse `h_i⁻¹(t, y)`,
transformed drift `μ_i^*(t, ℓ)`, half-plane `𝒞^{1,2}([0, ∞) × ℝ)` regularity and `C^1`-reflected
global extension `lampertiHExtended`, Appendix Lemma 7.1, Lemma 3.3, Assumption 3, and
Lemma 4.2 for `arXiv:2101.03250v2` (Sections 3.1, 4.1, and Appendix 7.1).

## Main declarations

* `lampertiH`, `lampertiHInv`, `lampertiDrift`: transform `h_i`, inverse `h_i⁻¹`, and drift `μ_i^*`.
* `partial2_lampertiH`, `partial22_lampertiH`, `hasDerivWithinAt_lampertiH_fst`,
  `partial1Within_lampertiH`, `isC12HalfPlane_lampertiH`, `lampertiHExtended`,
  `isC12_lampertiHExtended`, `partial2_lampertiHInv`, `lampertiHInv_eq_add_integral`:
  derivatives and `𝒞^{1,2}` regularity.
* `isSecondEntryLipschitzWith_lampertiH`, `isSecondEntryLipschitzWith_lampertiHInv`,
  `isSecondEntryLipschitzWith_partial1Within_lampertiH`, `isLocallyLipschitzHalfPlane_lampertiH`,
  `hasLinearGrowth_lampertiH`, `isLocallyLipschitzHalfPlane_lampertiHInv`,
  `hasLinearGrowth_lampertiHInv`, `isLocallyLipschitzHalfPlane_partial1Within_lampertiH`,
  `hasLinearGrowth_partial1Within_lampertiH`, `isLocallyLipschitzHalfPlane_mu_div_sigma`,
  `hasLinearGrowth_mu_div_sigma`: Appendix Lemma 7.1.
* `isLocallyLipschitzHalfPlane_lampertiDrift`, `hasLinearGrowth_lampertiDrift`: Lemma 3.3.
* `RegimeSDEAssump3`, `regimeSDEAssump3_of_secondEntryLipschitz`, `regimeSDEAssump3_const`:
  Assumption 3, Lemma 4.2, and regime-constant witness.
-/

public section

open Filter Set Topology MeasureTheory

namespace Papers.arxiv_2101_03250

/-! ### 1. Lamperti Transform `lampertiH`, Spatial Inverse `lampertiHInv`, and `lampertiDrift` -/
section LampertiDefinitions

/-- Spatial Lamperti transform `h_i(t, x) = ∫_{x₀}^x (σ_i(t, y))⁻¹ dy` anchored at `x₀`. -/
noncomputable def lampertiH {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E) (t x : ℝ) : ℝ :=
  ∫ y in x₀..x, (σ i t y)⁻¹

theorem lampertiH_def {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E) :
    lampertiH σ x₀ i = fun t x ↦ ∫ y in x₀..x, (σ i t y)⁻¹ := by rfl
@[simp, grind =] theorem lampertiH_apply {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E)
    (t x : ℝ) : lampertiH σ x₀ i t x = ∫ y in x₀..x, (σ i t y)⁻¹ := by rfl
theorem lampertiH_self {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E) (t : ℝ) :
    lampertiH σ x₀ i t x₀ = 0 := intervalIntegral.integral_same

private lemma continuous_inv_sigma_snd {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) :
    Continuous (fun y ↦ (σ i t y)⁻¹) := hcont.inv₀ fun y ↦ hσ.sigma_ne_zero i ht y

private lemma continuous_sigma_snd_of_c11HalfPlane {E : Type*} {σ : E → ℝ → ℝ → ℝ}
    (hc11 : ∀ i : E, IsC11HalfPlane (σ i)) (i : E) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun y ↦ σ i t y) :=
  ((hc11 i).differentiable_snd ht).continuous

/-- Spatial increment `h_i(t, x₂) - h_i(t, x₁) = ∫_{x₁}^{x₂} (σ_i(t, y))⁻¹ dy`. -/
theorem lampertiH_sub_lampertiH {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ x₁ x₂ : ℝ) :
    lampertiH σ x₀ i t x₂ - lampertiH σ x₀ i t x₁ = ∫ y in x₁..x₂, (σ i t y)⁻¹ :=
  have hint := continuous_inv_sigma_snd hσ ht hcont
  intervalIntegral.integral_interval_sub_left
    (hint.intervalIntegrable _ _) (hint.intervalIntegrable _ _)

/-- Ordered spatial increment bounds `(x₂ - x₁) / V ≤ h_i(t, x₂) - h_i(t, x₁) ≤ (x₂ - x₁) / v`
for `x₁ ≤ x₂` and `0 ≤ t`. -/
theorem lampertiH_sub_bounds_of_le {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    (x₂ - x₁) / V ≤ lampertiH σ x₀ i t x₂ - lampertiH σ x₀ i t x₁ ∧
      lampertiH σ x₀ i t x₂ - lampertiH σ x₀ i t x₁ ≤ (x₂ - x₁) / v := by
  have hint : IntervalIntegrable (fun y ↦ (σ i t y)⁻¹) volume x₁ x₂ :=
    (continuous_inv_sigma_snd hσ ht hcont).intervalIntegrable x₁ x₂
  rw [lampertiH_sub_lampertiH hσ ht hcont x₀ x₁ x₂]
  refine ⟨?_, ?_⟩
  · have hlo := intervalIntegral.integral_mono_on (μ := volume) hx
      (_root_.intervalIntegrable_const (c := V⁻¹) (μ := volume)) hint
      fun y _ ↦ (hσ.inv_V_lt_inv_sigma i ht y).le
    rw [intervalIntegral.integral_const (a := x₁) (b := x₂) (c := V⁻¹), smul_eq_mul] at hlo
    rwa [div_eq_mul_inv]
  · have hhi := intervalIntegral.integral_mono_on (μ := volume) hx hint
      (_root_.intervalIntegrable_const (c := v⁻¹) (μ := volume))
      fun y _ ↦ (hσ.inv_sigma_lt_inv_v i ht y).le
    rw [intervalIntegral.integral_const (a := x₁) (b := x₂) (c := v⁻¹), smul_eq_mul] at hhi
    rwa [div_eq_mul_inv]

/-- Two-sided spatial Lipschitz and anti-Lipschitz bounds
`|x₁ - x₂| / V ≤ |h_i(t, x₁) - h_i(t, x₂)| ≤ |x₁ - x₂| / v` for `0 ≤ t`. -/
theorem abs_lampertiH_sub_bounds {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ x₁ x₂ : ℝ) :
    |x₁ - x₂| / V ≤ |lampertiH σ x₀ i t x₁ - lampertiH σ x₀ i t x₂| ∧
      |lampertiH σ x₀ i t x₁ - lampertiH σ x₀ i t x₂| ≤ |x₁ - x₂| / v := by
  wlog hx : x₁ ≤ x₂ generalizing x₁ x₂
  · simpa only [abs_sub_comm] using this x₂ x₁ (le_of_not_ge hx)
  obtain ⟨hlo, hhi⟩ := lampertiH_sub_bounds_of_le hσ ht hcont x₀ hx
  have hnn : 0 ≤ lampertiH σ x₀ i t x₂ - lampertiH σ x₀ i t x₁ :=
    (div_nonneg (sub_nonneg.mpr hx) hσ.V_pos.le).trans hlo
  rw [abs_sub_comm x₁ x₂, abs_sub_comm (lampertiH _ _ _ _ x₁),
    abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg hnn]; exact ⟨hlo, hhi⟩

/-- `x ↦ h_i(t, x)` is strictly increasing for `0 ≤ t`. -/
theorem strictMono_lampertiH {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ : ℝ) : StrictMono (lampertiH σ x₀ i t) :=
  fun x₁ x₂ hx ↦ by
    have hpos : 0 < (x₂ - x₁) / V := div_pos (sub_pos.mpr hx) hσ.V_pos
    linarith [(lampertiH_sub_bounds_of_le hσ ht hcont x₀ hx.le).1]

/-- `x ↦ h_i(t, x)` is continuous for `0 ≤ t`. -/
theorem continuous_lampertiH_snd {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ : ℝ) :
    Continuous (fun x ↦ lampertiH σ x₀ i t x) :=
  (LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    have h := (abs_lampertiH_sub_bounds hσ ht hcont x₀ x₁ x₂).2
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hσ.v_pos.le)]
    simpa only [div_eq_mul_inv, mul_comm] using h).continuous

/-- `x ↦ h_i(t, x)` is surjective onto `ℝ` for `0 ≤ t`. -/
theorem surjective_lampertiH {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ : ℝ) :
    Function.Surjective (lampertiH σ x₀ i t) := by
  have htop_lin : Tendsto (fun x : ℝ ↦ (x - x₀) / V) atTop atTop :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := -x₀))).atTop_div_const hσ.V_pos
  have hbot_lin : Tendsto (fun x : ℝ ↦ (x - x₀) / V) atBot atBot := by
    simpa only [sub_eq_add_neg, div_eq_mul_inv, id_eq] using
      (Filter.Tendsto.atBot_add tendsto_id tendsto_const_nhds).atBot_mul_const
        (inv_pos.mpr hσ.V_pos)
  refine (continuous_lampertiH_snd hσ ht hcont x₀).surjective
    (tendsto_atTop_mono' atTop ?_ htop_lin) (tendsto_atBot_mono' atBot ?_ hbot_lin)
  · filter_upwards [eventually_ge_atTop x₀] with x hx
    simpa only [lampertiH_self, sub_zero] using (lampertiH_sub_bounds_of_le hσ ht hcont x₀ hx).1
  · filter_upwards [eventually_le_atBot x₀] with x hx
    have h := (lampertiH_sub_bounds_of_le hσ ht hcont x₀ hx).1; rw [lampertiH_self, zero_sub] at h
    linarith [show (x₀ - x) / V = -((x - x₀) / V) by ring]

/-- `x ↦ h_i(t, x)` is bijective on `ℝ` for `0 ≤ t`. -/
theorem bijective_lampertiH {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ : ℝ) : Function.Bijective (lampertiH σ x₀ i t) :=
  ⟨(strictMono_lampertiH hσ ht hcont x₀).injective, surjective_lampertiH hσ ht hcont x₀⟩

/-- Spatial inverse `h_i⁻¹(t, y)` of `x ↦ h_i(t, x)`. -/
noncomputable def lampertiHInv {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E) (t y : ℝ) : ℝ :=
  Function.invFun (lampertiH σ x₀ i t) y

theorem lampertiHInv_def {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E) :
    lampertiHInv σ x₀ i = fun t y ↦ Function.invFun (lampertiH σ x₀ i t) y := by rfl
theorem lampertiHInv_apply {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E) (t y : ℝ) :
    lampertiHInv σ x₀ i t y = Function.invFun (lampertiH σ x₀ i t) y := by rfl

theorem lampertiHInv_lampertiH {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ x : ℝ) :
    lampertiHInv σ x₀ i t (lampertiH σ x₀ i t x) = x :=
  Function.leftInverse_invFun (bijective_lampertiH hσ ht hcont x₀).injective x

theorem lampertiH_lampertiHInv {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ y : ℝ) :
    lampertiH σ x₀ i t (lampertiHInv σ x₀ i t y) = y :=
  Function.rightInverse_invFun (bijective_lampertiH hσ ht hcont x₀).surjective y

theorem lampertiHInv_zero {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ : ℝ) :
    lampertiHInv σ x₀ i t 0 = x₀ := by
  rw [← lampertiH_self σ x₀ i t, lampertiHInv_lampertiH hσ ht hcont x₀ x₀]

/-- `y ↦ h_i⁻¹(t, y)` is strictly increasing for `0 ≤ t`. -/
theorem strictMono_lampertiHInv {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ : ℝ) :
    StrictMono (lampertiHInv σ x₀ i t) := fun y₁ y₂ hy ↦ by
  by_contra hle; push Not at hle
  have hmono := (strictMono_lampertiH hσ ht hcont x₀).monotone hle
  rw [lampertiH_lampertiHInv hσ ht hcont x₀ y₂, lampertiH_lampertiHInv hσ ht hcont x₀ y₁] at hmono
  linarith

/-- Spatial Lipschitz bound `|h_i⁻¹(t, y₁) - h_i⁻¹(t, y₂)| ≤ V * |y₁ - y₂|` for `0 ≤ t`. -/
theorem abs_lampertiHInv_sub_le {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ y₁ y₂ : ℝ) :
    |lampertiHInv σ x₀ i t y₁ - lampertiHInv σ x₀ i t y₂| ≤ V * |y₁ - y₂| := by
  have hlo := (abs_lampertiH_sub_bounds hσ ht hcont x₀
    (lampertiHInv σ x₀ i t y₁) (lampertiHInv σ x₀ i t y₂)).1
  rw [lampertiH_lampertiHInv hσ ht hcont x₀ y₁, lampertiH_lampertiHInv hσ ht hcont x₀ y₂,
    div_le_iff₀ hσ.V_pos] at hlo
  linarith [mul_comm |y₁ - y₂| V]

/-- `y ↦ h_i⁻¹(t, y)` is continuous for `0 ≤ t`. -/
theorem continuous_lampertiHInv_snd {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ : ℝ) :
    Continuous (fun y ↦ lampertiHInv σ x₀ i t y) :=
  (LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hσ.V_pos.le]
    exact abs_lampertiHInv_sub_le hσ ht hcont x₀ y₁ y₂).continuous

/-- Transformed drift `μ_i^*(t, ℓ) = ∂₁^+ h_i(t, h_i⁻¹(t, ℓ))`
`+ μ_i(t, h_i⁻¹(t, ℓ)) / σ_i(t, h_i⁻¹(t, ℓ)) - (1 / 2) ∂₂ σ_i(t, h_i⁻¹(t, ℓ))`
(Eq. (3.3)) on `[0, ∞) × ℝ`. -/
noncomputable def lampertiDrift {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E)
    (t ℓ : ℝ) : ℝ :=
  partial1Within (lampertiH σ x₀ i) t (lampertiHInv σ x₀ i t ℓ) +
    μ i t (lampertiHInv σ x₀ i t ℓ) / σ i t (lampertiHInv σ x₀ i t ℓ) -
    (1 / 2 : ℝ) * partial2 (σ i) t (lampertiHInv σ x₀ i t ℓ)

theorem lampertiDrift_def {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E) :
    lampertiDrift μ σ x₀ i =
      fun t ℓ ↦ partial1Within (lampertiH σ x₀ i) t (lampertiHInv σ x₀ i t ℓ) +
        μ i t (lampertiHInv σ x₀ i t ℓ) / σ i t (lampertiHInv σ x₀ i t ℓ) -
        (1 / 2 : ℝ) * partial2 (σ i) t (lampertiHInv σ x₀ i t ℓ) := by rfl

@[simp, grind =] theorem lampertiDrift_apply {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E)
    (t ℓ : ℝ) : lampertiDrift μ σ x₀ i t ℓ =
      partial1Within (lampertiH σ x₀ i) t (lampertiHInv σ x₀ i t ℓ) +
        μ i t (lampertiHInv σ x₀ i t ℓ) / σ i t (lampertiHInv σ x₀ i t ℓ) -
        (1 / 2 : ℝ) * partial2 (σ i) t (lampertiHInv σ x₀ i t ℓ) := by rfl

end LampertiDefinitions

/-! ### 2. Partial Derivatives and Integral Representation of `lampertiHInv` -/
section Derivatives

/-- Spatial derivative `HasDerivAt (fun x ↦ h_i(t, x)) ((σ_i(t, x))⁻¹) x` for `0 ≤ t`. -/
theorem hasDerivAt_lampertiH_snd {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ x : ℝ) :
    HasDerivAt (fun y ↦ lampertiH σ x₀ i t y) ((σ i t x)⁻¹) x :=
  have hint := continuous_inv_sigma_snd hσ ht hcont
  intervalIntegral.integral_hasDerivAt_right (hint.intervalIntegrable x₀ x)
    hint.aestronglyMeasurable.stronglyMeasurableAtFilter hint.continuousAt

/-- First spatial partial derivative `∂₂ h_i(t, x) = (σ_i(t, x))⁻¹` for `0 ≤ t`. -/
theorem partial2_lampertiH {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ x : ℝ) :
    partial2 (lampertiH σ x₀ i) t x = (σ i t x)⁻¹ :=
  (hasDerivAt_lampertiH_snd hσ ht hcont x₀ x).deriv

/-- Second spatial derivative `HasDerivAt (fun x ↦ ∂₂ h_i(t, x)) (-∂₂ σ_i(t, x) / σ_i(t, x)²) x`
for `0 ≤ t`. -/
theorem hasDerivAt_partial2_lampertiH_snd {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivAt (fun y ↦ partial2 (lampertiH σ x₀ i) t y)
      (-partial2 (σ i) t x / (σ i t x) ^ 2) x := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  rw [show (fun y ↦ partial2 (lampertiH σ x₀ i) t y) = fun y ↦ (σ i t y)⁻¹ from
    funext fun y ↦ partial2_lampertiH hb ht
      (continuous_sigma_snd_of_c11HalfPlane h₁.sigma_c11 i ht) x₀ y]
  exact ((h₁.sigma_c11 i).differentiable_snd ht x).hasDerivAt.inv (hb.sigma_ne_zero i ht x)

/-- Second spatial partial derivative `∂₂₂ h_i(t, x) = -∂₂ σ_i(t, x) / σ_i(t, x)²` for `0 ≤ t`. -/
theorem partial22_lampertiH {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    partial22 (lampertiH σ x₀ i) t x = -partial2 (σ i) t x / (σ i t x) ^ 2 :=
  (hasDerivAt_partial2_lampertiH_snd h₁ h₂ x₀ i ht x).deriv

private lemma isC11HalfPlane_inv_sigma {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) :
    IsC11HalfPlane (fun r y ↦ (σ i r y)⁻¹) := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  have hc11 := h₁.sigma_c11 i
  refine ⟨hc11.isC00HalfPlane.inv₀ fun p hp ↦ hb.sigma_ne_zero i hp.1 p.2, ?_, ?_, ?_, ?_⟩
  · intro y r hr
    exact (hc11.differentiableOn_fst y r hr).inv (hb.sigma_ne_zero i hr y)
  · intro r hr y
    exact (hc11.differentiable_snd hr y).inv (hb.sigma_ne_zero i hr y)
  · have hp1 : ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
        partial1Within (fun r y ↦ (σ i r y)⁻¹) p.1 p.2 =
          -partial1Within (σ i) p.1 p.2 / (σ i p.1 p.2) ^ 2 := fun p hp ↦ by
      have hd := (hc11.differentiableOn_fst p.2 p.1 hp.1).hasDerivWithinAt.inv
        (hb.sigma_ne_zero i hp.1 p.2)
      exact hd.derivWithin (uniqueDiffOn_Ici 0 p.1 hp.1)
    exact ((hc11.continuousOn_partial1Within.neg).div (hc11.isC00HalfPlane.pow 2)
      fun p hp ↦ pow_ne_zero 2 (hb.sigma_ne_zero i hp.1 p.2)).congr hp1
  · have hp2 : ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
        partial2 (fun r y ↦ (σ i r y)⁻¹) p.1 p.2 =
          -partial2 (σ i) p.1 p.2 / (σ i p.1 p.2) ^ 2 := fun p hp ↦ by
      have hd := ((hc11.differentiable_snd hp.1 p.2).hasDerivAt).inv
        (hb.sigma_ne_zero i hp.1 p.2)
      exact hd.deriv
    exact ((hc11.continuousOn_partial2.neg).div (hc11.isC00HalfPlane.pow 2)
      fun p hp ↦ pow_ne_zero 2 (hb.sigma_ne_zero i hp.1 p.2)).congr hp2

private lemma hasDerivWithinAt_setIntegral_inv_sigma {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) (a b : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r ↦ ∫ y in Ioc a b, (σ i r y)⁻¹)
      (∫ y in Ioc a b, -partial1Within (σ i) t y / (σ i t y) ^ 2) (Set.Ici (0 : ℝ)) t := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds; obtain ⟨K, hK⟩ := h₂.exists_timeDeriv_bound
  let g_inv : ℝ → ℝ → ℝ := fun r y ↦ (σ i r y)⁻¹
  let G : ℝ → ℝ → ℝ := halfPlaneReflect g_inv
  have hG_c11 : IsC11 G := (isC11HalfPlane_inv_sigma h₁ h₂ i).isC11_halfPlaneReflect
  have hp1_nonneg : ∀ r : ℝ, 0 ≤ r → ∀ y : ℝ,
      partial1 G r y = -partial1Within (σ i) r y / (σ i r y) ^ 2 := by
    intro r hr y
    have hd_inv := ((h₁.sigma_c11 i).differentiableOn_fst y r hr).hasDerivWithinAt.inv
      (hb.sigma_ne_zero i hr y)
    have h1 : partial1Within g_inv r y = -partial1Within (σ i) r y / (σ i r y) ^ 2 :=
      hd_inv.derivWithin (uniqueDiffOn_Ici 0 r hr)
    rw [partial1_halfPlaneReflect (isC11HalfPlane_inv_sigma h₁ h₂ i) r y, abs_of_nonneg hr, h1]
  have hG_deriv : ∀ r y : ℝ, HasDerivAt (fun s ↦ G s y) (partial1 G r y) r := fun r y ↦
    (hG_c11.differentiable_fst y r).hasDerivAt
  have hG_bound : ∀ r y : ℝ, |partial1 G r y| ≤ K := by
    intro r y
    have hrefl := isC11HalfPlane_inv_sigma h₁ h₂ i
    rw [partial1_halfPlaneReflect hrefl r y, ← abs_of_nonneg (abs_nonneg r),
      ← partial1_halfPlaneReflect hrefl, hp1_nonneg |r| (abs_nonneg r) y, neg_div, abs_neg]
    exact hK.abs_div_sq_le i (abs_nonneg r) y
  have hdom : HasDerivAt (fun r ↦ ∫ y in Ioc a b, G r y) (∫ y in Ioc a b, partial1 G t y) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ)
      (μ := volume.restrict (Ioc a b)) (F := fun r y ↦ G r y)
      (F' := fun r y ↦ partial1 G r y)
      (s := Set.univ) (bound := fun _ ↦ K) Filter.univ_mem
      (Filter.Eventually.of_forall fun r ↦
        (hG_c11.isC00.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (hG_c11.isC00.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
      (hG_c11.continuous_partial1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y r _ ↦ by
        simpa only [Real.norm_eq_abs] using hG_bound r y)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (Filter.Eventually.of_forall fun y r _ ↦ hG_deriv r y)).2
  have hdom_within := hdom.hasDerivWithinAt (s := Set.Ici (0 : ℝ))
  have hint_eq : (∫ y in Ioc a b, partial1 G t y) =
      ∫ y in Ioc a b, -partial1Within (σ i) t y / (σ i t y) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ hp1_nonneg t ht y)
  rw [hint_eq] at hdom_within
  refine hdom_within.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 ≤ r)
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      (halfPlaneReflect_of_nonneg g_inv hr y).symm)
  · exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      (halfPlaneReflect_of_nonneg g_inv ht y).symm)

/-- Time derivative `HasDerivWithinAt (fun r ↦ h_i(r, x))`
`(-∫_{x₀}^x ∂₁^+ σ_i(t, y) / σ_i(t, y)² dy) (Ici 0) t` for `0 ≤ t`. -/
theorem hasDerivWithinAt_lampertiH_fst {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    HasDerivWithinAt (fun r ↦ lampertiH σ x₀ i r x)
      (-∫ y in x₀..x, partial1Within (σ i) t y / (σ i t y) ^ 2) (Set.Ici (0 : ℝ)) t := by
  have hsub := (hasDerivWithinAt_setIntegral_inv_sigma h₁ h₂ i x₀ x ht).fun_sub
    (hasDerivWithinAt_setIntegral_inv_sigma h₁ h₂ i x x₀ ht)
  rw [lampertiH_def, ← intervalIntegral.integral_neg]; convert hsub using 2
  · rfl
  · congr 1; ext y; ring

/-- Time partial derivative `∂₁^+ h_i(t, x) = -∫_{x₀}^x ∂₁^+ σ_i(t, y) / σ_i(t, y)² dy`
for `0 ≤ t`. -/
theorem partial1Within_lampertiH {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    partial1Within (lampertiH σ x₀ i) t x =
      -∫ y in x₀..x, partial1Within (σ i) t y / (σ i t y) ^ 2 :=
  (hasDerivWithinAt_lampertiH_fst h₁ h₂ x₀ i ht x).derivWithin (uniqueDiffOn_Ici 0 t ht)

/-- Spatial derivative `HasDerivAt (fun y ↦ h_i⁻¹(t, y)) (σ_i(t, h_i⁻¹(t, y))) y`
for `0 ≤ t`. -/
theorem hasDerivAt_lampertiHInv_snd {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ y : ℝ) :
    HasDerivAt (fun z ↦ lampertiHInv σ x₀ i t z) (σ i t (lampertiHInv σ x₀ i t y)) y := by
  have hd := hasDerivAt_lampertiH_snd hσ ht hcont x₀ (lampertiHInv σ x₀ i t y)
  have hinv := hd.of_local_left_inverse
    (continuous_lampertiHInv_snd hσ ht hcont x₀).continuousAt
    (inv_ne_zero (hσ.sigma_ne_zero i ht _))
    (Filter.Eventually.of_forall fun z ↦ lampertiH_lampertiHInv hσ ht hcont x₀ z)
  rwa [inv_inv] at hinv

/-- Spatial partial derivative `∂₂ h_i⁻¹(t, y) = σ_i(t, h_i⁻¹(t, y))` for `0 ≤ t`. -/
theorem partial2_lampertiHInv {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ y : ℝ) :
    partial2 (lampertiHInv σ x₀ i) t y = σ i t (lampertiHInv σ x₀ i t y) :=
  (hasDerivAt_lampertiHInv_snd hσ ht hcont x₀ y).deriv

/-- Integral representation `h_i⁻¹(t, x) = x₀ + ∫_0^x σ_i(t, h_i⁻¹(t, y)) dy` (Eq. (1130))
for `0 ≤ t`. -/
theorem lampertiHInv_eq_add_integral {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) {i : E} {t : ℝ} (ht : 0 ≤ t)
    (hcont : Continuous (fun y ↦ σ i t y)) (x₀ x : ℝ) :
    lampertiHInv σ x₀ i t x = x₀ + ∫ y in (0 : ℝ)..x, σ i t (lampertiHInv σ x₀ i t y) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ hasDerivAt_lampertiHInv_snd hσ ht hcont x₀ y)
    ((hcont.comp (continuous_lampertiHInv_snd hσ ht hcont x₀)).intervalIntegrable 0 x)
  rw [lampertiHInv_zero hσ ht hcont x₀] at hftc; linarith

end Derivatives

/-! ### 3. Appendix Lemma 7.1 and `IsC12HalfPlane (lampertiH σ x₀ i)` -/
section Lemma61AndC12

/-- Appendix Lemma 7.1(i), part 1: `h_i` is second-entry Lipschitz on `t ≥ 0`
with constant `v⁻¹`. -/
theorem isSecondEntryLipschitzWith_lampertiH {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) (hc11 : ∀ i : E, IsC11HalfPlane (σ i)) (x₀ : ℝ) (i : E) :
    IsSecondEntryLipschitzWith (lampertiH σ x₀ i) v⁻¹ :=
  ⟨inv_pos.mpr hσ.v_pos, fun _ ht x₁ x₂ ↦ by
    have h := (abs_lampertiH_sub_bounds hσ ht
      (continuous_sigma_snd_of_c11HalfPlane hc11 i ht) x₀ x₁ x₂).2
    rwa [div_eq_mul_inv, mul_comm] at h⟩

theorem isSecondEntryLipschitz_lampertiH {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) (hc11 : ∀ i : E, IsC11HalfPlane (σ i)) (x₀ : ℝ) (i : E) :
    IsSecondEntryLipschitz (lampertiH σ x₀ i) :=
  (isSecondEntryLipschitzWith_lampertiH hσ hc11 x₀ i).isSecondEntryLipschitz

/-- Appendix Lemma 7.1(i), part 2: `h_i⁻¹` is second-entry Lipschitz on `t ≥ 0`
with constant `V`. -/
theorem isSecondEntryLipschitzWith_lampertiHInv {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) (hc11 : ∀ i : E, IsC11HalfPlane (σ i)) (x₀ : ℝ) (i : E) :
    IsSecondEntryLipschitzWith (lampertiHInv σ x₀ i) V :=
  ⟨hσ.V_pos, fun _ ht y₁ y₂ ↦
    abs_lampertiHInv_sub_le hσ ht (continuous_sigma_snd_of_c11HalfPlane hc11 i ht) x₀ y₁ y₂⟩

theorem isSecondEntryLipschitz_lampertiHInv {E : Type*} {σ : E → ℝ → ℝ → ℝ} {v V : ℝ}
    (hσ : HasSigmaBounds σ v V) (hc11 : ∀ i : E, IsC11HalfPlane (σ i)) (x₀ : ℝ) (i : E) :
    IsSecondEntryLipschitz (lampertiHInv σ x₀ i) :=
  (isSecondEntryLipschitzWith_lampertiHInv hσ hc11 x₀ i).isSecondEntryLipschitz

private lemma continuous_partial1Within_div_sigma_sq_snd {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun y ↦ partial1Within (σ i) t y / (σ i t y) ^ 2) :=
  (partial1_sigma_div_sq_c00 h₁ h₂ i).comp_continuous
    (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht, trivial⟩

private lemma abs_partial1Within_lampertiH_sub_snd {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) {K : ℝ}
    (hK : HasSigmaTimeDerivBound σ K) (x₀ : ℝ) (i : E) {t : ℝ} (ht : 0 ≤ t) (x₁ x₂ : ℝ) :
    |partial1Within (lampertiH σ x₀ i) t x₁ - partial1Within (lampertiH σ x₀ i) t x₂| ≤
      K * |x₁ - x₂| := by
  have hint := continuous_partial1Within_div_sigma_sq_snd h₁ h₂ i ht
  rw [partial1Within_lampertiH h₁ h₂ x₀ i ht x₁, partial1Within_lampertiH h₁ h₂ x₀ i ht x₂,
    neg_sub_neg, intervalIntegral.integral_interval_sub_left
      (hint.intervalIntegrable _ _) (hint.intervalIntegrable _ _)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y ↦ partial1Within (σ i) t y / (σ i t y) ^ 2) (a := x₁) (b := x₂) (C := K)
    fun y _ ↦ by simpa only [Real.norm_eq_abs] using hK.abs_div_sq_le i ht y
  simpa only [Real.norm_eq_abs, abs_sub_comm x₂ x₁] using hle

/-- Appendix Lemma 7.1(i), part 3: `∂₁^+ h_i` is second-entry Lipschitz on `t ≥ 0` with
constant `K`. -/
theorem isSecondEntryLipschitzWith_partial1Within_lampertiH {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) {K : ℝ}
    (hK : HasSigmaTimeDerivBound σ K) (x₀ : ℝ) (i : E) :
    IsSecondEntryLipschitzWith (partial1Within (lampertiH σ x₀ i)) K :=
  ⟨hK.pos, fun _ ht x₁ x₂ ↦ abs_partial1Within_lampertiH_sub_snd h₁ h₂ hK x₀ i ht x₁ x₂⟩

theorem isSecondEntryLipschitz_partial1Within_lampertiH {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    IsSecondEntryLipschitz (partial1Within (lampertiH σ x₀ i)) :=
  let ⟨_, hK⟩ := h₂.exists_timeDeriv_bound
  (isSecondEntryLipschitzWith_partial1Within_lampertiH h₁ h₂ hK x₀ i).isSecondEntryLipschitz

private lemma abs_partial1Within_lampertiH_le {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) {K : ℝ}
    (hK : HasSigmaTimeDerivBound σ K) (x₀ : ℝ) (i : E) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |partial1Within (lampertiH σ x₀ i) t x| ≤ K * |x - x₀| := by
  rw [partial1Within_lampertiH h₁ h₂ x₀ i ht x, abs_neg]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun y ↦ partial1Within (σ i) t y / (σ i t y) ^ 2) (a := x₀) (b := x) (C := K)
    fun y _ ↦ by simpa only [Real.norm_eq_abs] using hK.abs_div_sq_le i ht y
  simpa only [Real.norm_eq_abs] using hle

private lemma abs_lampertiH_sub_prod {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) {v V K : ℝ}
    (hb : HasSigmaBounds σ v V) (hK : HasSigmaTimeDerivBound σ K) (x₀ : ℝ) (i : E)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (x₁ x₂ : ℝ) :
    |lampertiH σ x₀ i s₁ x₁ - lampertiH σ x₀ i s₂ x₂| ≤
      v⁻¹ * |x₁ - x₂| + K * |x₂ - x₀| * |s₁ - s₂| := by
  have hsnd := (abs_lampertiH_sub_bounds hb hs₁
    (continuous_sigma_snd_of_c11HalfPlane h₁.sigma_c11 i hs₁) x₀ x₁ x₂).2
  rw [div_eq_mul_inv, mul_comm] at hsnd
  have hfst : |lampertiH σ x₀ i s₁ x₂ - lampertiH σ x₀ i s₂ x₂| ≤ K * |x₂ - x₀| * |s₁ - s₂| := by
    have hmvt := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun s ↦ -∫ y in x₀..x₂, partial1Within (σ i) s y / (σ i s y) ^ 2)
      (fun s hs ↦ hasDerivWithinAt_lampertiH_fst h₁ h₂ x₀ i hs x₂)
      (fun s hs ↦ by
        have hp := abs_partial1Within_lampertiH_le h₁ h₂ hK x₀ i hs x₂
        rwa [partial1Within_lampertiH h₁ h₂ x₀ i hs x₂, ← Real.norm_eq_abs] at hp)
      hs₂ hs₁
    simpa only [Real.norm_eq_abs] using hmvt
  exact (abs_sub_le _ _ _).trans (add_le_add hsnd hfst)

/-- Appendix Lemma 7.1(ii), part 1: `h_i` is locally Lipschitz on `[0, ∞) × ℝ`. -/
theorem isLocallyLipschitzHalfPlane_lampertiH {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    IsLocallyLipschitzHalfPlane (lampertiH σ x₀ i) := by
  obtain ⟨v, _, hb⟩ := h₂.exists_bounds; obtain ⟨K, hK⟩ := h₂.exists_timeDeriv_bound
  have hv : 0 < v := hb.v_pos; have hKp : 0 < K := hK.pos
  intro C hC hC_sub; obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn continuous_snd.continuousOn
  let R : ℝ := max B 0 + |x₀|; have hKR : 0 ≤ K * R := by dsimp only [R]; positivity
  refine ⟨v⁻¹ + K * R + 1, by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hx₂ : |p₂.2 - x₀| ≤ R := by
    have h := hB p₂ hp₂; rw [Real.norm_eq_abs] at h
    calc |p₂.2 - x₀| ≤ |p₂.2| + |x₀| := abs_sub _ _
      _ ≤ R := by dsimp only [R]; linarith [le_max_left B 0]
  have htrip : K * |p₂.2 - x₀| * |p₁.1 - p₂.1| ≤ K * R * |p₁.1 - p₂.1| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx₂ hKp.le) (abs_nonneg _)
  calc |lampertiH σ x₀ i p₁.1 p₁.2 - lampertiH σ x₀ i p₂.1 p₂.2|
      ≤ v⁻¹ * |p₁.2 - p₂.2| + K * |p₂.2 - x₀| * |p₁.1 - p₂.1| :=
        abs_lampertiH_sub_prod h₁ h₂ hb hK x₀ i (hC_sub hp₁).1 (hC_sub hp₂).1 p₁.2 p₂.2
    _ ≤ (v⁻¹ + K * R + 1) * (|p₁.1 - p₂.1| + |p₁.2 - p₂.2|) := by
        nlinarith [inv_pos.mpr hv, abs_nonneg (p₁.1 - p₂.1), abs_nonneg (p₁.2 - p₂.2)]

private lemma abs_sub_le_linear (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |x - x₀| ≤ (1 + |x₀|) * (1 + t + |x|) := by
  nlinarith [abs_sub x x₀, abs_nonneg x, abs_nonneg x₀]

/-- Appendix Lemma 7.1(ii), part 2: `h_i` has linear growth on `t ≥ 0`. -/
theorem hasLinearGrowth_lampertiH {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    HasLinearGrowth (lampertiH σ x₀ i) := by
  obtain ⟨v, _, hb⟩ := h₂.exists_bounds; have hv : 0 < v := hb.v_pos
  refine ⟨v⁻¹ * (1 + |x₀|), by positivity, fun t ht x ↦ ?_⟩
  have h := (isSecondEntryLipschitzWith_lampertiH hb h₁.sigma_c11 x₀ i).2 t ht x x₀
  rw [lampertiH_self, sub_zero] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (abs_sub_le_linear x₀ ht x)
    (inv_nonneg.mpr hv.le)).trans_eq (by ring))

private lemma gronwall_of_deriv_le_linear {φ φ' : ℝ → ℝ} {G C b Y : ℝ}
    (hG : 0 < G) (hb0 : 0 ≤ b) (hbY : b ≤ Y) (hφ : Continuous φ)
    (hφ' : ∀ z, HasDerivAt φ (φ' z) z) (h0 : φ 0 = 0)
    (hbound : ∀ z ∈ Ico 0 b, |φ' z| ≤ G * |φ z| + G * C) (hC : 0 ≤ C) :
    |φ b| ≤ Real.exp (G * Y) * C := by
  have hgb := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (K := G) (ε := G * C)
    (a := 0) (b := b) hφ.continuousOn
    (fun z _ ↦ (hφ' z).hasDerivWithinAt) (by simp only [Real.norm_eq_abs, h0, abs_zero, le_refl])
    (fun z hz ↦ by simpa only [Real.norm_eq_abs] using hbound z hz) b ⟨hb0, le_rfl⟩
  rw [Real.norm_eq_abs, sub_zero, gronwallBound_of_K_ne_0 hG.ne'] at hgb
  dsimp only at hgb; rw [zero_mul, zero_add, mul_div_cancel_left₀ _ hG.ne'] at hgb
  have hexp : Real.exp (G * b) - 1 ≤ Real.exp (G * Y) := by
    linarith [Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hbY hG.le)]
  calc |φ b| ≤ C * (Real.exp (G * b) - 1) := hgb
    _ ≤ Real.exp (G * Y) * C := by nlinarith

private lemma gronwall_lampertiHInv_fst {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {Y G : ℝ} (hG : 0 < G) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hLip : ∀ y ∈ Icc (-Y) Y,
      |σ i s₁ (lampertiHInv σ x₀ i s₁ y) - σ i s₂ (lampertiHInv σ x₀ i s₂ y)| ≤
        G * (|s₁ - s₂| + |lampertiHInv σ x₀ i s₁ y - lampertiHInv σ x₀ i s₂ y|))
    {y : ℝ} (hy : y ∈ Icc (-Y) Y) :
    |lampertiHInv σ x₀ i s₁ y - lampertiHInv σ x₀ i s₂ y| ≤ Real.exp (G * Y) * |s₁ - s₂| := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  have hc1 := continuous_sigma_snd_of_c11HalfPlane h₁.sigma_c11 i hs₁
  have hc2 := continuous_sigma_snd_of_c11HalfPlane h₁.sigma_c11 i hs₂
  let f : ℝ → ℝ := fun z ↦ lampertiHInv σ x₀ i s₁ z - lampertiHInv σ x₀ i s₂ z
  let f' : ℝ → ℝ := fun z ↦ σ i s₁ (lampertiHInv σ x₀ i s₁ z) - σ i s₂ (lampertiHInv σ x₀ i s₂ z)
  have hf_cont : Continuous f :=
    (continuous_lampertiHInv_snd hb hs₁ hc1 x₀).sub (continuous_lampertiHInv_snd hb hs₂ hc2 x₀)
  have hf_deriv : ∀ z, HasDerivAt f (f' z) z := fun z ↦
    (hasDerivAt_lampertiHInv_snd hb hs₁ hc1 x₀ z).sub
      (hasDerivAt_lampertiHInv_snd hb hs₂ hc2 x₀ z)
  have hf0 : f 0 = 0 := by
    dsimp only [f]; rw [lampertiHInv_zero hb hs₁ hc1 x₀, lampertiHInv_zero hb hs₂ hc2 x₀, sub_self]
  rcases le_total 0 y with hy0 | hy0
  · exact gronwall_of_deriv_le_linear (φ := f) (φ' := f') (b := y) (Y := Y)
      hG hy0 hy.2 hf_cont hf_deriv hf0 (fun z hz ↦ by
        have h := hLip z ⟨by linarith [hz.1, hy0, hy.2], hz.2.le.trans hy.2⟩
        rw [mul_add, add_comm] at h; exact h) (abs_nonneg _)
  · have hg0 : f (-0) = 0 := by rw [neg_zero]; exact hf0
    have hgb := gronwall_of_deriv_le_linear (φ := fun u ↦ f (-u)) (φ' := fun u ↦ -f' (-u))
      (b := -y) (Y := Y) hG (neg_nonneg.mpr hy0) (by linarith [hy.1]) (hf_cont.comp continuous_neg)
      (fun u ↦ by
        simpa [Function.comp_def, mul_neg_one] using (hf_deriv (-u)).comp u (hasDerivAt_neg u))
      hg0 (fun u hu ↦ by
        have h := hLip (-u) ⟨by linarith [hu.2, hy.1], by linarith [hu.1, hy.1, hy.2]⟩
        rw [mul_add, add_comm] at h; simpa only [abs_neg] using h) (abs_nonneg _)
    simpa only [neg_neg] using hgb

private lemma isCompact_bounds_halfPlane {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hC_sub : C ⊆ Ici (0 : ℝ) ×ˢ univ) :
    ∃ T Y : ℝ, 0 ≤ T ∧ 0 ≤ Y ∧ ∀ p ∈ C, p.1 ∈ Icc 0 T ∧ p.2 ∈ Icc (-Y) Y := by
  obtain ⟨BT, hBT⟩ := hC.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨BY, hBY⟩ := hC.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨max BT 0, max BY 0, le_max_right _ _, le_max_right _ _, fun p hp ↦ ?_⟩
  have h1 := hBT p hp; have h2 := hBY p hp; rw [Real.norm_eq_abs] at h1 h2
  exact ⟨⟨(hC_sub hp).1, (le_abs_self _).trans (h1.trans (le_max_left _ _))⟩,
    abs_le.mp (h2.trans (le_max_left _ _))⟩

/-- Appendix Lemma 7.1(iii), part 1: `h_i⁻¹` is locally Lipschitz on `[0, ∞) × ℝ`, proved via
Gronwall's inequality on `y ↦ |h_i⁻¹(s₁, y) - h_i⁻¹(s₂, y)|`. -/
theorem isLocallyLipschitzHalfPlane_lampertiHInv {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    IsLocallyLipschitzHalfPlane (lampertiHInv σ x₀ i) := by
  obtain ⟨_, V, hb⟩ := h₂.exists_bounds; have hV : 0 < V := hb.V_pos
  intro C hC hC_sub; obtain ⟨T, Y, _, _, hbox⟩ := isCompact_bounds_halfPlane hC hC_sub
  let R : ℝ := |x₀| + V * Y
  obtain ⟨G, hG, hLipB⟩ := h₁.sigma_locLip i (Icc 0 T ×ˢ Icc (-R) R)
    (isCompact_Icc.prod isCompact_Icc) fun q hq ↦ ⟨hq.1.1, trivial⟩
  refine ⟨V + Real.exp (G * Y), by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hmemB : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc (-Y) Y,
      (s, lampertiHInv σ x₀ i s y) ∈ Icc 0 T ×ˢ Icc (-R) R := by
    intro s hs y hy; refine ⟨hs, abs_le.mp ?_⟩
    have hc := continuous_sigma_snd_of_c11HalfPlane h₁.sigma_c11 i hs.1
    have h0 := abs_lampertiHInv_sub_le hb hs.1 hc x₀ y 0
    rw [sub_zero, lampertiHInv_zero hb hs.1 hc x₀] at h0
    have htri : |lampertiHInv σ x₀ i s y| ≤ |lampertiHInv σ x₀ i s y - x₀| + |x₀| := by
      simpa using abs_add_le (lampertiHInv σ x₀ i s y - x₀) x₀
    have hyabs : |y| ≤ Y := abs_le.mpr hy; dsimp only [R]; nlinarith
  have hfst := gronwall_lampertiHInv_fst h₁ h₂ x₀ i hG (hC_sub hp₁).1 (hC_sub hp₂).1
    (fun y hy ↦ hLipB _ (hmemB p₁.1 (hbox p₁ hp₁).1 y hy) _ (hmemB p₂.1 (hbox p₂ hp₂).1 y hy))
    (hbox p₂ hp₂).2
  have hsnd := abs_lampertiHInv_sub_le hb (hC_sub hp₁).1
    (continuous_sigma_snd_of_c11HalfPlane h₁.sigma_c11 i (hC_sub hp₁).1) x₀ p₁.2 p₂.2
  calc |lampertiHInv σ x₀ i p₁.1 p₁.2 - lampertiHInv σ x₀ i p₂.1 p₂.2|
      ≤ |lampertiHInv σ x₀ i p₁.1 p₁.2 - lampertiHInv σ x₀ i p₁.1 p₂.2| +
        |lampertiHInv σ x₀ i p₁.1 p₂.2 - lampertiHInv σ x₀ i p₂.1 p₂.2| := abs_sub_le _ _ _
    _ ≤ V * |p₁.2 - p₂.2| + Real.exp (G * Y) * |p₁.1 - p₂.1| := add_le_add hsnd hfst
    _ ≤ (V + Real.exp (G * Y)) * (|p₁.1 - p₂.1| + |p₁.2 - p₂.2|) := by
        nlinarith [Real.exp_pos (G * Y), abs_nonneg (p₁.1 - p₂.1), abs_nonneg (p₁.2 - p₂.2)]

/-- Appendix Lemma 7.1(iii), part 2: `h_i⁻¹` has linear growth on `t ≥ 0`. -/
theorem hasLinearGrowth_lampertiHInv {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    HasLinearGrowth (lampertiHInv σ x₀ i) := by
  obtain ⟨_, V, hb⟩ := h₂.exists_bounds; have hV : 0 < V := hb.V_pos
  refine ⟨V + |x₀| + 1, by positivity, fun t ht x ↦ ?_⟩
  have hc := continuous_sigma_snd_of_c11HalfPlane h₁.sigma_c11 i ht
  have h := abs_lampertiHInv_sub_le hb ht hc x₀ x 0
  rw [sub_zero, lampertiHInv_zero hb ht hc x₀] at h
  calc |lampertiHInv σ x₀ i t x|
      ≤ |lampertiHInv σ x₀ i t x - x₀| + |x₀| := by
        simpa using abs_add_le (lampertiHInv σ x₀ i t x - x₀) x₀
    _ ≤ (V + |x₀| + 1) * (1 + t + |x|) := by nlinarith [abs_nonneg x, abs_nonneg x₀]

private lemma mem_uIoc_Icc_min_max {x₀ x Y y : ℝ} (hx : x ∈ Icc (-Y) Y) (hy : y ∈ uIoc x₀ x) :
    y ∈ Icc (min x₀ (-Y)) (max x₀ Y) := by
  obtain ⟨hmin, hmax⟩ := uIoc_subset_uIcc hy
  refine ⟨?_, ?_⟩
  · rcases le_total x₀ x with hle | hle
    · rw [min_eq_left hle] at hmin; exact (min_le_left _ _).trans hmin
    · rw [min_eq_right hle] at hmin; exact (min_le_right _ _).trans (by linarith [hx.1])
  · rcases le_total x₀ x with hle | hle
    · rw [max_eq_right hle] at hmax; exact hmax.trans (hx.2.trans (le_max_right _ _))
    · rw [max_eq_left hle] at hmax; exact hmax.trans (le_max_left _ _)

/-- Appendix Lemma 7.1(iv), part 1: `∂₁^+ h_i` is locally Lipschitz on `[0, ∞) × ℝ`. -/
theorem isLocallyLipschitzHalfPlane_partial1Within_lampertiH {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    IsLocallyLipschitzHalfPlane (partial1Within (lampertiH σ x₀ i)) := by
  obtain ⟨K, hK⟩ := h₂.exists_timeDeriv_bound; have hKp : 0 < K := hK.pos
  intro C hC hC_sub; obtain ⟨T, Y, _, _, hbox⟩ := isCompact_bounds_halfPlane hC hC_sub
  obtain ⟨Q, hQ, hLipB⟩ := partial1_sigma_div_sq_locLip h₁ h₂ i
    (Icc 0 T ×ˢ Icc (min x₀ (-Y)) (max x₀ Y))
    (isCompact_Icc.prod isCompact_Icc) fun q hq ↦ ⟨hq.1.1, trivial⟩
  refine ⟨K + Q * (Y + |x₀|) + 1, by positivity, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have hint1 := continuous_partial1Within_div_sigma_sq_snd h₁ h₂ i (hC_sub hp₁).1
  have hint2 := continuous_partial1Within_div_sigma_sq_snd h₁ h₂ i (hC_sub hp₂).1
  have hfst :
      |partial1Within (lampertiH σ x₀ i) p₁.1 p₂.2 - partial1Within (lampertiH σ x₀ i) p₂.1 p₂.2| ≤
        Q * (Y + |x₀|) * |p₁.1 - p₂.1| := by
    rw [partial1Within_lampertiH h₁ h₂ x₀ i (hC_sub hp₁).1 p₂.2,
      partial1Within_lampertiH h₁ h₂ x₀ i (hC_sub hp₂).1 p₂.2,
      neg_sub_neg, ← intervalIntegral.integral_sub (hint2.intervalIntegrable _ _)
        (hint1.intervalIntegrable _ _)]
    have hbound : ∀ y ∈ uIoc x₀ p₂.2,
        ‖partial1Within (σ i) p₂.1 y / (σ i p₂.1 y) ^ 2 -
          partial1Within (σ i) p₁.1 y / (σ i p₁.1 y) ^ 2‖ ≤
          Q * |p₁.1 - p₂.1| := fun y hy ↦ by
      have hym := mem_uIoc_Icc_min_max (hbox p₂ hp₂).2 hy
      have h := hLipB (p₂.1, y) ⟨(hbox p₂ hp₂).1, hym⟩ (p₁.1, y) ⟨(hbox p₁ hp₁).1, hym⟩
      dsimp only at h
      simpa only [Real.norm_eq_abs, sub_self, abs_zero, add_zero, abs_sub_comm p₂.1 p₁.1] using h
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := x₀) (b := p₂.2) hbound
    rw [Real.norm_eq_abs] at hint_le
    have hx0 : |p₂.2 - x₀| ≤ Y + |x₀| :=
      (abs_sub p₂.2 x₀).trans (add_le_add (abs_le.mpr (hbox p₂ hp₂).2) le_rfl)
    calc _ ≤ Q * |p₁.1 - p₂.1| * |p₂.2 - x₀| := hint_le
      _ ≤ Q * (Y + |x₀|) * |p₁.1 - p₂.1| := by
          have := mul_le_mul_of_nonneg_left hx0 (mul_nonneg hQ.le (abs_nonneg (p₁.1 - p₂.1)))
          linarith [show Q * |p₁.1 - p₂.1| * (Y + |x₀|) = Q * (Y + |x₀|) * |p₁.1 - p₂.1| by ring]
  have hsnd := abs_partial1Within_lampertiH_sub_snd h₁ h₂ hK x₀ i (hC_sub hp₁).1 p₁.2 p₂.2
  have hQY : 0 ≤ Q * (Y + |x₀|) := by positivity
  calc |partial1Within (lampertiH σ x₀ i) p₁.1 p₁.2 - partial1Within (lampertiH σ x₀ i) p₂.1 p₂.2|
      ≤ |partial1Within (lampertiH σ x₀ i) p₁.1 p₁.2 -
          partial1Within (lampertiH σ x₀ i) p₁.1 p₂.2| +
        |partial1Within (lampertiH σ x₀ i) p₁.1 p₂.2 -
          partial1Within (lampertiH σ x₀ i) p₂.1 p₂.2| :=
        abs_sub_le _ _ _
    _ ≤ K * |p₁.2 - p₂.2| + Q * (Y + |x₀|) * |p₁.1 - p₂.1| := add_le_add hsnd hfst
    _ ≤ (K + Q * (Y + |x₀|) + 1) * (|p₁.1 - p₂.1| + |p₁.2 - p₂.2|) := by
        nlinarith [abs_nonneg (p₁.1 - p₂.1), abs_nonneg (p₁.2 - p₂.2)]

/-- Appendix Lemma 7.1(iv), part 2: `∂₁^+ h_i` has linear growth on `t ≥ 0`. -/
theorem hasLinearGrowth_partial1Within_lampertiH {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    HasLinearGrowth (partial1Within (lampertiH σ x₀ i)) := by
  obtain ⟨K, hK⟩ := h₂.exists_timeDeriv_bound; have hKp : 0 < K := hK.pos
  refine ⟨K * (1 + |x₀|), by positivity, fun t ht x ↦ ?_⟩
  exact (abs_partial1Within_lampertiH_le h₁ h₂ hK x₀ i ht x).trans
    ((mul_le_mul_of_nonneg_left (abs_sub_le_linear x₀ ht x) hKp.le).trans_eq (by ring))

/-- Appendix Lemma 7.1(v), part 1: `μ_i / σ_i` is locally Lipschitz on `[0, ∞) × ℝ`. -/
theorem isLocallyLipschitzHalfPlane_mu_div_sigma {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) :
    IsLocallyLipschitzHalfPlane (fun t x ↦ μ i t x / σ i t x) := mu_div_sigma_locLip h₁ h₂ i

/-- Appendix Lemma 7.1(v), part 2: `μ_i / σ_i` has linear growth on `t ≥ 0`. -/
theorem hasLinearGrowth_mu_div_sigma {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (i : E) :
    HasLinearGrowth (fun t x ↦ μ i t x / σ i t x) := mu_div_sigma_linearGrowth h₁ h₂ i

/-- Regularity `IsC12HalfPlane (lampertiH σ x₀ i)` on `[0, ∞) × ℝ` under `RegimeSDEAssump1`
and `RegimeSDEAssump2`. -/
theorem isC12HalfPlane_lampertiH {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    IsC12HalfPlane (lampertiH σ x₀ i) := by
  obtain ⟨_, _, hb⟩ := h₂.exists_bounds
  have hcp2 : ContinuousOn (Function.uncurry (partial2 (lampertiH σ x₀ i)))
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    refine ((h₁.sigma_c11 i).isC00HalfPlane.inv₀
      fun p hp ↦ hb.sigma_ne_zero i hp.1 p.2).congr fun p hp ↦ ?_
    dsimp only [Function.uncurry, Pi.inv_apply]
    exact partial2_lampertiH hb hp.1
      (continuous_sigma_snd_of_c11HalfPlane h₁.sigma_c11 i hp.1) x₀ p.2
  have hcp22 : ContinuousOn (Function.uncurry (partial22 (lampertiH σ x₀ i)))
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
    refine (((h₁.sigma_c11 i).continuousOn_partial2.neg).div
      ((h₁.sigma_c11 i).isC00HalfPlane.pow 2)
      fun p hp ↦ pow_ne_zero 2 (hb.sigma_ne_zero i hp.1 p.2)).congr fun p hp ↦ ?_
    dsimp only [Function.uncurry, Pi.div_apply, Pi.neg_apply, Pi.pow_apply]
    exact partial22_lampertiH h₁ h₂ x₀ i hp.1 p.2
  exact ⟨⟨(isLocallyLipschitzHalfPlane_lampertiH h₁ h₂ x₀ i).continuousOn,
    fun x t ht ↦ (hasDerivWithinAt_lampertiH_fst h₁ h₂ x₀ i ht x).differentiableWithinAt,
    fun t ht x ↦ (hasDerivAt_lampertiH_snd hb ht
      (continuous_sigma_snd_of_c11HalfPlane h₁.sigma_c11 i ht) x₀ x).differentiableAt,
    (isLocallyLipschitzHalfPlane_partial1Within_lampertiH h₁ h₂ x₀ i).continuousOn,
    hcp2⟩,
    fun t ht x ↦ (hasDerivAt_partial2_lampertiH_snd h₁ h₂ x₀ i ht x).differentiableAt, hcp22⟩

/-- Global `C^1`-reflected extension of `lampertiH σ x₀ i` across `t = 0`, agreeing with
`lampertiH σ x₀ i` and its first-order time / up-to-second-order space derivatives on
`[0, ∞) × ℝ`. -/
noncomputable def lampertiHExtended {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E) :
    ℝ → ℝ → ℝ :=
  halfPlaneReflect (lampertiH σ x₀ i)

theorem lampertiHExtended_of_nonneg {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    lampertiHExtended σ x₀ i t x = lampertiH σ x₀ i t x :=
  halfPlaneReflect_of_nonneg _ ht x

theorem isC12_lampertiHExtended {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    IsC12 (lampertiHExtended σ x₀ i) :=
  (isC12HalfPlane_lampertiH h₁ h₂ x₀ i).isC12_halfPlaneReflect

theorem partial1_lampertiHExtended_of_nonneg {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    partial1 (lampertiHExtended σ x₀ i) t x = partial1Within (lampertiH σ x₀ i) t x := by
  rw [lampertiHExtended, partial1_halfPlaneReflect (isC12HalfPlane_lampertiH h₁ h₂ x₀ i).1,
    abs_of_nonneg ht]

theorem partial2_lampertiHExtended_of_nonneg {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    partial2 (lampertiHExtended σ x₀ i) t x = partial2 (lampertiH σ x₀ i) t x := by
  rw [partial2_apply, partial2_apply]
  congr 1; ext y; exact lampertiHExtended_of_nonneg σ x₀ i ht y

theorem partial22_lampertiHExtended_of_nonneg {E : Type*} (σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) (i : E)
    {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    partial22 (lampertiHExtended σ x₀ i) t x = partial22 (lampertiH σ x₀ i) t x := by
  rw [partial22_apply, partial22_apply]
  congr 1; ext y; exact partial2_lampertiHExtended_of_nonneg σ x₀ i ht y

end Lemma61AndC12

/-! ### 4. Local Lipschitz Continuity and Linear Growth of `lampertiDrift` (Lemma 3.3) -/
section Lemma33

/-- Lemma 3.3: under `RegimeSDEAssump1` and `RegimeSDEAssump2`,
the transformed drift `μ_i^*` is locally Lipschitz on `[0, ∞) × ℝ`. -/
theorem isLocallyLipschitzHalfPlane_lampertiDrift {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    IsLocallyLipschitzHalfPlane (lampertiDrift μ σ x₀ i) :=
  have hhinv := isLocallyLipschitzHalfPlane_lampertiHInv h₁ h₂ x₀ i
  (((isLocallyLipschitzHalfPlane_partial1Within_lampertiH h₁ h₂ x₀ i).comp_snd hhinv).add
    ((isLocallyLipschitzHalfPlane_mu_div_sigma h₁ h₂ i).comp_snd hhinv)).sub
    (((h₁.partial2_sigma_locLip i).comp_snd hhinv).const_mul (1 / 2 : ℝ))

/-- Lemma 3.3: under `RegimeSDEAssump1` and `RegimeSDEAssump2`,
the transformed drift `μ_i^*` has linear growth on `t ≥ 0`. -/
theorem hasLinearGrowth_lampertiDrift {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ) (i : E) :
    HasLinearGrowth (lampertiDrift μ σ x₀ i) :=
  let ⟨_, _, hB⟩ := h₁.abs_partial2_sigma_le i
  let hhinv := hasLinearGrowth_lampertiHInv h₁ h₂ x₀ i
  (((hasLinearGrowth_partial1Within_lampertiH h₁ h₂ x₀ i).comp_snd hhinv).add
    ((hasLinearGrowth_mu_div_sigma h₁ h₂ i).comp_snd hhinv)).sub
    (((HasLinearGrowth.of_bounded hB).comp_snd hhinv).const_mul (1 / 2 : ℝ))

end Lemma33

/-! ### 5. Uniform Second-Entry Lipschitz Assumption 3 and Lemma 4.2 -/
section Assumption3AndLemma42

/-- Assumption 3: for every regime `i : E`, the transformed drift
`μ_i^*(t, ℓ)` is uniformly Lipschitz in its second entry across `t ≥ 0`. -/
@[expose] def RegimeSDEAssump3 {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ∀ i : E, IsSecondEntryLipschitz (lampertiDrift μ σ x₀ i)

theorem regimeSDEAssump3_def {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) :
    RegimeSDEAssump3 μ σ x₀ ↔ ∀ i : E, IsSecondEntryLipschitz (lampertiDrift μ σ x₀ i) := Iff.rfl
@[grind =] theorem regimeSDEAssump3_iff {E : Type*} (μ σ : E → ℝ → ℝ → ℝ) (x₀ : ℝ) :
    RegimeSDEAssump3 μ σ x₀ ↔ ∀ i : E, IsSecondEntryLipschitz (lampertiDrift μ σ x₀ i) := Iff.rfl

/-- Lemma 4.2, per regime: if `μ_i / σ_i` and `∂₂ σ_i` are uniformly
Lipschitz in their second entry, then `μ_i^*` is uniformly Lipschitz in its second entry. -/
theorem isSecondEntryLipschitz_lampertiDrift_of_secondEntryLipschitz {E : Type*}
    {μ σ : E → ℝ → ℝ → ℝ} (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ)
    (x₀ : ℝ) (i : E) (h_div : IsSecondEntryLipschitz (fun t x ↦ μ i t x / σ i t x))
    (h_p2 : IsSecondEntryLipschitz (partial2 (σ i))) :
    IsSecondEntryLipschitz (lampertiDrift μ σ x₀ i) :=
  let ⟨_, _, hb⟩ := h₂.exists_bounds
  let hhinv := isSecondEntryLipschitz_lampertiHInv hb h₁.sigma_c11 x₀ i
  (((isSecondEntryLipschitz_partial1Within_lampertiH h₁ h₂ x₀ i).comp_snd hhinv).add
    (h_div.comp_snd hhinv)).sub ((h_p2.comp_snd hhinv).const_mul (1 / 2 : ℝ))

/-- Lemma 4.2: if `μ_i / σ_i` and `∂₂ σ_i` are uniformly Lipschitz in
their second entry for every `i : E`, then `RegimeSDEAssump3 μ σ x₀` holds. -/
theorem regimeSDEAssump3_of_secondEntryLipschitz {E : Type*} {μ σ : E → ℝ → ℝ → ℝ}
    (h₁ : RegimeSDEAssump1 μ σ) (h₂ : RegimeSDEAssump2 σ) (x₀ : ℝ)
    (h_div : ∀ i : E, IsSecondEntryLipschitz (fun t x ↦ μ i t x / σ i t x))
    (h_p2 : ∀ i : E, IsSecondEntryLipschitz (partial2 (σ i))) : RegimeSDEAssump3 μ σ x₀ :=
  fun i ↦ isSecondEntryLipschitz_lampertiDrift_of_secondEntryLipschitz h₁ h₂ x₀ i (h_div i) (h_p2 i)

/-- Regime-constant drift and diffusion coefficients `(t, x) ↦ μ₀ i` and `(t, x) ↦ σ₀ i`
satisfy `RegimeSDEAssump3`. -/
theorem regimeSDEAssump3_const {E : Type*} (μ₀ : E → ℝ) {σ₀ : E → ℝ} {v V : ℝ}
    (hv : 0 < v) (hvV : v < V) (hσ : ∀ i, v < σ₀ i ∧ σ₀ i < V) (x₀ : ℝ) :
    RegimeSDEAssump3 (fun i _ _ ↦ μ₀ i) (fun i _ _ ↦ σ₀ i) x₀ :=
  regimeSDEAssump3_of_secondEntryLipschitz (regimeSDEAssump1_const μ₀ σ₀)
    (regimeSDEAssump2_const hv hvV hσ) x₀ (fun _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩)
    (fun _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ ↦ by simp⟩)

end Assumption3AndLemma42
end Papers.arxiv_2101_03250

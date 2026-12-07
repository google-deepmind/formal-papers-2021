module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emir Syahreza Fadhilla, Bobby Eka Gunara,
   Ardian Nata Atmaja, "BPS Skyrmions of Generalized Skyrme Model In Higher Dimensions",
   arXiv:2108.08694 (v3), https://arxiv.org/abs/2108.08694. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Topology.Basic
public import Papers.arxiv_2108_08694.BPSBounds
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Second BPS Submodel Solutions in Even Spatial Dimension

Radial Bogomolnyi equations, explicit `arctan` Skyrmion profiles, self-dual specialization,
exact total energy integrals via Euler's second beta integral, scale invariance, unconditional
BPS bound comparisons, topological degeneracy in `d = 4`, and the special `d = 2` saturation case
for the second BPS Skyrme submodel.
-/

public section

namespace Papers.arxiv_2108_08694

open Filter MeasureTheory MvPolynomial ProbabilityTheory Set
open scoped Topology

/-! ### 1. Radial Bogomolnyi Equation and General `arctan` Profile -/

/-- Signed (`±`) radial Bogomolnyi equation for the second BPS Skyrme submodel:
`ξ'(r) + σ * α * sin(ξ(r)) / r = 0`. -/
noncomputable def IsSecondSubmodelBogomolnyiPm (σ α : ℝ) (ξ : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv ξ r + σ * α * (Real.sin (ξ r) / r) = 0

@[simp]
theorem isSecondSubmodelBogomolnyiPm_iff (σ α : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    IsSecondSubmodelBogomolnyiPm σ α ξ r ↔ deriv ξ r + σ * α * (Real.sin (ξ r) / r) = 0 := by
  rfl

/-- Radial Bogomolnyi equation for the second BPS Skyrme submodel (`+` branch, giving positive
topological charge with `ξ(0) = π` and `ξ(∞) = 0`). -/
noncomputable def IsSecondSubmodelBogomolnyi (α : ℝ) (ξ : ℝ → ℝ) (r : ℝ) : Prop :=
  IsSecondSubmodelBogomolnyiPm 1 α ξ r

@[simp]
theorem isSecondSubmodelBogomolnyi_iff (α : ℝ) (ξ : ℝ → ℝ) (r : ℝ) :
    IsSecondSubmodelBogomolnyi α ξ r ↔ deriv ξ r + α * (Real.sin (ξ r) / r) = 0 := by
  simp only [IsSecondSubmodelBogomolnyi, isSecondSubmodelBogomolnyiPm_iff, one_mul]

/-- Explicit Skyrmion profile for the second BPS submodel,
`ξ(r) = 2 * arctan ((r₀ / r) ^ α)`. -/
noncomputable def secondSubmodelProfile (α r₀ r : ℝ) : ℝ :=
  2 * Real.arctan ((r₀ / r) ^ α)

@[simp]
theorem secondSubmodelProfile_apply (α r₀ r : ℝ) :
    secondSubmodelProfile α r₀ r = 2 * Real.arctan ((r₀ / r) ^ α) := by
  rfl

/-- On `(0, ∞)`, `secondSubmodelProfile α r₀ r` takes values in `(0, π)` whenever `0 < r₀`. -/
theorem secondSubmodelProfile_mem_Ioo {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    secondSubmodelProfile α r₀ r ∈ Set.Ioo 0 Real.pi := by
  rw [secondSubmodelProfile_apply]
  have hpos : 0 < (r₀ / r) ^ α := Real.rpow_pos_of_pos (div_pos hr₀ hr) α
  exact ⟨by linarith [Real.arctan_pos.mpr hpos],
    by linarith [Real.arctan_lt_pi_div_two ((r₀ / r) ^ α)]⟩

/-- Half-angle tangent identity `tan (ξ(r) / 2) = (r₀ / r) ^ α`. -/
theorem tan_secondSubmodelProfile_div_two (α r₀ r : ℝ) :
    Real.tan (secondSubmodelProfile α r₀ r / 2) = (r₀ / r) ^ α := by
  rw [secondSubmodelProfile_apply, mul_div_cancel_left₀ _ (by norm_num), Real.tan_arctan]

/-- Boundary limit `ξ(r) → π` as `r → 0⁺` for `0 < α` and `0 < r₀`. -/
theorem tendsto_secondSubmodelProfile_nhdsGT_zero {α r₀ : ℝ} (hα : 0 < α) (hr₀ : 0 < r₀) :
    Tendsto (secondSubmodelProfile α r₀) (𝓝[>] 0) (𝓝 Real.pi) := by
  have hinv : Tendsto (fun r : ℝ ↦ r₀ / r) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ r⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop hr₀ h1
  have hrpow : Tendsto (fun r : ℝ ↦ (r₀ / r) ^ α) (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop hα).comp hinv
  have harctan : Tendsto (fun r : ℝ ↦ Real.arctan ((r₀ / r) ^ α)) (𝓝[>] 0) (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hrpow
  have hmul : Tendsto (fun r : ℝ ↦ 2 * Real.arctan ((r₀ / r) ^ α)) (𝓝[>] 0)
      (𝓝 (2 * (Real.pi / 2))) := harctan.const_mul 2
  rw [show 2 * (Real.pi / 2) = Real.pi by ring] at hmul
  exact hmul.congr fun r ↦ (secondSubmodelProfile_apply α r₀ r).symm

/-- Boundary limit `ξ(r) → 0` as `r → ∞` for `0 < α` and `0 < r₀`. -/
theorem tendsto_secondSubmodelProfile_atTop {α : ℝ} (hα : 0 < α) (r₀ : ℝ) :
    Tendsto (secondSubmodelProfile α r₀) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun r : ℝ ↦ r₀ / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hrpow : Tendsto (fun r : ℝ ↦ (r₀ / r) ^ α) atTop (𝓝 0) := by
    have h := (Real.continuous_rpow_const hα.le).continuousAt.tendsto.comp hdiv
    simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using h
  have harctan : Tendsto (fun r : ℝ ↦ Real.arctan ((r₀ / r) ^ α)) atTop (𝓝 0) := by
    have h := Real.continuous_arctan.continuousAt.tendsto.comp hrpow
    simpa only [Function.comp_def, Real.arctan_zero] using h
  have hmul : Tendsto (fun r : ℝ ↦ 2 * Real.arctan ((r₀ / r) ^ α)) atTop (𝓝 (2 * 0)) :=
    harctan.const_mul 2
  rw [mul_zero] at hmul
  exact hmul.congr fun r ↦ (secondSubmodelProfile_apply α r₀ r).symm

/-- Half-angle sine identity `sin (2 * arctan u) = 2 * u / (1 + u ^ 2)`. -/
theorem sin_two_mul_arctan (u : ℝ) :
    Real.sin (2 * Real.arctan u) = 2 * u / (1 + u ^ 2) := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  calc
    2 * (u / Real.sqrt (1 + u ^ 2)) * (1 / Real.sqrt (1 + u ^ 2)) =
        2 * u / (Real.sqrt (1 + u ^ 2) ^ 2) := by ring
    _ = 2 * u / (1 + u ^ 2) := by rw [Real.sq_sqrt hden.le]

/-- Half-angle cosine identity `cos (2 * arctan u) = (1 - u ^ 2) / (1 + u ^ 2)`. -/
theorem cos_two_mul_arctan (u : ℝ) :
    Real.cos (2 * Real.arctan u) = (1 - u ^ 2) / (1 + u ^ 2) := by
  have hden : 0 < 1 + u ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, Real.sq_sqrt hden.le]
  field_simp [hden.ne']
  ring

/-- Trigonometric simplification `sin (ξ(r)) = 2 * r₀ ^ α * r ^ α / (r₀ ^ (2 * α) + r ^ (2 * α))`
for `0 < r₀` and `0 < r`. -/
theorem sin_secondSubmodelProfile {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    Real.sin (secondSubmodelProfile α r₀ r) =
      2 * r₀ ^ α * r ^ α / (r₀ ^ (2 * α) + r ^ (2 * α)) := by
  rw [secondSubmodelProfile_apply, sin_two_mul_arctan, Real.div_rpow hr₀.le hr.le]
  have h1 : (r₀ ^ α / r ^ α) ^ 2 = r₀ ^ (2 * α) / r ^ (2 * α) := by
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr₀.le,
      ← Real.rpow_mul hr.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]
  have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hr2α : r ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr (2 * α)).ne'
  have hsq : (r ^ α) ^ 2 = r ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]
  rw [h1]
  field_simp [hrα, hr2α]
  rw [hsq, add_comm]

/-- Derivative of `secondSubmodelProfile α r₀` on `(0, ∞)` and verification of the Bogomolnyi
equation `ξ'(r) = -α * sin (ξ(r)) / r`. -/
theorem hasDerivAt_secondSubmodelProfile {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    HasDerivAt (secondSubmodelProfile α r₀)
      (-(α * (Real.sin (secondSubmodelProfile α r₀ r) / r))) r := by
  have hdiv : HasDerivAt (fun t : ℝ ↦ r₀ / t) (-(r₀ / r ^ 2)) r := by
    have hinv := (hasDerivAt_inv hr.ne').const_mul r₀
    have hfun : (fun t : ℝ ↦ r₀ * t⁻¹) = fun t : ℝ ↦ r₀ / t := by
      funext t; rw [div_eq_mul_inv]
    rw [hfun] at hinv
    exact hinv.congr_deriv (by ring)
  have hu : HasDerivAt (fun t : ℝ ↦ (r₀ / t) ^ α)
      (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2))) r := by
    have hpow := Real.hasDerivAt_rpow_const (p := α) (Or.inl (div_pos hr₀ hr).ne')
    exact (hpow.comp r hdiv).congr_deriv (by ring)
  have harc := (hu.arctan.const_mul 2).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (secondSubmodelProfile_apply α r₀ t).symm)
  refine harc.congr_deriv ?_
  rw [secondSubmodelProfile_apply, sin_two_mul_arctan]
  set u : ℝ := (r₀ / r) ^ α
  have hu_pos : 0 < u := Real.rpow_pos_of_pos (div_pos hr₀ hr) α
  have h1u : 1 + u ^ 2 ≠ 0 := by positivity
  have hsub : (r₀ / r) ^ (α - 1) * (r₀ / r) = u := by
    calc
      (r₀ / r) ^ (α - 1) * (r₀ / r) = (r₀ / r) ^ ((α - 1) + 1) :=
        (Real.rpow_add_one (div_pos hr₀ hr).ne' _).symm
      _ = u := by rw [sub_add_cancel]
  calc
    2 * (1 / (1 + u ^ 2) * (α * (r₀ / r) ^ (α - 1) * (-(r₀ / r ^ 2)))) =
        -(α * (2 * ((r₀ / r) ^ (α - 1) * (r₀ / r)) / ((1 + u ^ 2) * r))) := by
      field_simp [hr.ne', h1u]
    _ = -(α * (2 * u / (1 + u ^ 2) / r)) := by
      rw [hsub]; field_simp [hr.ne', h1u]

/-- Every `secondSubmodelProfile α r₀` satisfies `IsSecondSubmodelBogomolnyi α` on `(0, ∞)`. -/
theorem isSecondSubmodelBogomolnyi_secondSubmodelProfile {α r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    IsSecondSubmodelBogomolnyi α (secondSubmodelProfile α r₀) r := by
  rw [isSecondSubmodelBogomolnyi_iff, (hasDerivAt_secondSubmodelProfile hr₀ hr).deriv]
  ring

/-- Integrating-factor uniqueness on `(0, ∞)`: a differentiable function `ξ` taking values in
`(0, π)` satisfies `IsSecondSubmodelBogomolnyi α ξ` on `(0, ∞)` iff `ξ = secondSubmodelProfile α r₀`
for some positive modulus `r₀ > 0` (when `α ≠ 0`; for general `α`, iff `tan (ξ r / 2) * r ^ α` is a
positive constant). -/
theorem isSecondSubmodelBogomolnyi_iff_tan_mul_rpow_const {α : ℝ} {ξ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ξ (Set.Ioi 0))
    (hmem : ∀ r ∈ Set.Ioi (0 : ℝ), ξ r ∈ Set.Ioo 0 Real.pi) :
    (∀ r ∈ Set.Ioi (0 : ℝ), IsSecondSubmodelBogomolnyi α ξ r) ↔
      ∃ c > 0, ∀ r ∈ Set.Ioi (0 : ℝ), Real.tan (ξ r / 2) * r ^ α = c := by
  let g : ℝ → ℝ := fun r ↦ Real.tan (ξ r / 2) * r ^ α
  have hg_diff : DifferentiableOn ℝ g (Set.Ioi 0) := by
    intro r (hr : 0 < r)
    have hξr : DifferentiableAt ℝ ξ r := hdiff.differentiableAt (isOpen_Ioi.mem_nhds hr)
    have hcos : Real.cos (ξ r / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hmem r hr).1, Real.pi_pos],
        by linarith [(hmem r hr).2]⟩).ne'
    have h1 : DifferentiableAt ℝ (fun t ↦ Real.tan (ξ t / 2)) r := by
      have hc := (Real.hasDerivAt_tan hcos).comp r (hξr.hasDerivAt.div_const 2)
      exact (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ t ^ α) r :=
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).differentiableAt
    exact (h1.mul h2).differentiableWithinAt
  have hg_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt g
      ((1 / (2 * Real.cos (ξ r / 2) ^ 2)) * r ^ (α - 1) *
        (deriv ξ r * r + α * Real.sin (ξ r))) r := by
    intro r (hr : 0 < r)
    have hξr : DifferentiableAt ℝ ξ r := hdiff.differentiableAt (isOpen_Ioi.mem_nhds hr)
    have hcos : Real.cos (ξ r / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hmem r hr).1, Real.pi_pos],
        by linarith [(hmem r hr).2]⟩).ne'
    have h1 : HasDerivAt (fun t ↦ Real.tan (ξ t / 2))
        (1 / Real.cos (ξ r / 2) ^ 2 * (deriv ξ r / 2)) r := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_tan hcos).comp r (hξr.hasDerivAt.div_const 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * r ^ (α - 1)) r :=
      (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).congr_deriv (by simp)
    refine (h1.mul h2).congr_deriv ?_
    have hsin : Real.sin (ξ r) = 2 * Real.sin (ξ r / 2) * Real.cos (ξ r / 2) := by
      simpa only [show 2 * (ξ r / 2) = ξ r by ring] using Real.sin_two_mul (ξ r / 2)
    have hrα : r ^ α = r ^ (α - 1) * r := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    rw [Real.tan_eq_sin_div_cos, hsin, hrα]
    field_simp [hcos]
  constructor
  · intro hbog
    have hg0 : Set.EqOn (deriv g) 0 (Set.Ioi 0) := fun r hr ↦ by
      rw [(hg_deriv r hr).deriv, Pi.zero_apply]
      have h := hbog r hr
      rw [isSecondSubmodelBogomolnyi_iff] at h
      have hrl : deriv ξ r * r + α * Real.sin (ξ r) = 0 := by
        have hr_ne : r ≠ 0 := ne_of_gt hr
        calc
          deriv ξ r * r + α * Real.sin (ξ r) =
              r * (deriv ξ r + α * (Real.sin (ξ r) / r)) := by field_simp [hr_ne]
          _ = 0 := by rw [h, mul_zero]
      rw [hrl, mul_zero]
    have hconst := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hg_diff hg0
    obtain ⟨c, hc⟩ := hconst
    refine ⟨c, ?_, hc⟩
    have hc1 : Real.tan (ξ 1 / 2) * (1 : ℝ) ^ α = c := hc 1 (by norm_num : (1 : ℝ) ∈ Set.Ioi 0)
    rw [Real.one_rpow, mul_one] at hc1
    rw [← hc1]
    have h1 := hmem 1 (by norm_num)
    exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [h1.1]) (by linarith [h1.2])
  · rintro ⟨c, hc_pos, hc⟩ r (hr : 0 < r)
    have hderiv_zero : deriv g r = 0 := by
      have hev : g =ᶠ[𝓝 r] fun _ ↦ c := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
        exact hc t ht
      rw [hev.deriv_eq, deriv_const]
    rw [(hg_deriv r hr).deriv] at hderiv_zero
    have hcos_pos : 0 < Real.cos (ξ r / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(hmem r hr).1, Real.pi_pos],
        by linarith [(hmem r hr).2]⟩
    have hpref : (1 / (2 * Real.cos (ξ r / 2) ^ 2)) * r ^ (α - 1) ≠ 0 := by positivity
    have hsum : deriv ξ r * r + α * Real.sin (ξ r) = 0 :=
      (mul_eq_zero.mp hderiv_zero).resolve_left hpref
    rw [isSecondSubmodelBogomolnyi_iff]
    field_simp [hr.ne']
    linarith [hsum]

/-- For `α ≠ 0`, solutions in `(0, π)` on `(0, ∞)` are precisely `secondSubmodelProfile α r₀`
for some scale modulus `r₀ > 0`. -/
theorem isSecondSubmodelBogomolnyi_iff_exists_profile {α : ℝ} (hα : α ≠ 0) {ξ : ℝ → ℝ}
    (hdiff : DifferentiableOn ℝ ξ (Set.Ioi 0))
    (hmem : ∀ r ∈ Set.Ioi (0 : ℝ), ξ r ∈ Set.Ioo 0 Real.pi) :
    (∀ r ∈ Set.Ioi (0 : ℝ), IsSecondSubmodelBogomolnyi α ξ r) ↔
      ∃ r₀ > 0, ∀ r ∈ Set.Ioi (0 : ℝ), ξ r = secondSubmodelProfile α r₀ r := by
  rw [isSecondSubmodelBogomolnyi_iff_tan_mul_rpow_const hdiff hmem]
  constructor
  · rintro ⟨c, hc_pos, hc⟩
    refine ⟨c ^ (1 / α), Real.rpow_pos_of_pos hc_pos _, fun r (hr : 0 < r) ↦ ?_⟩
    have htan : Real.tan (ξ r / 2) = (c ^ (1 / α) / r) ^ α := by
      have hc_eq : c = (c ^ (1 / α)) ^ α := by
        rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel hα, Real.rpow_one]
      have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr α
      rw [Real.div_rpow (Real.rpow_nonneg hc_pos.le _) hr.le, ← hc_eq, ← hc r hr]
      field_simp [hrα_pos.ne']
    have harctan : ξ r / 2 = Real.arctan ((c ^ (1 / α) / r) ^ α) := by
      rw [← htan, Real.arctan_tan (by linarith [(hmem r hr).1, Real.pi_pos])
        (by linarith [(hmem r hr).2])]
    rw [secondSubmodelProfile_apply, ← harctan]; ring
  · rintro ⟨r₀, hr₀_pos, hr₀⟩
    refine ⟨r₀ ^ α, Real.rpow_pos_of_pos hr₀_pos α, fun r (hr : 0 < r) ↦ ?_⟩
    rw [hr₀ r hr, tan_secondSubmodelProfile_div_two, Real.div_rpow hr₀_pos.le hr.le]
    have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
    field_simp [hrα]

/-! ### 2. Self-Dual Specialization (`α = 1`) -/

/-- Self-dual radial profile `2 * arctan (r₀ / r)` (`α = 1`). -/
noncomputable def secondSubmodelSelfDualProfile (r₀ r : ℝ) : ℝ :=
  secondSubmodelProfile 1 r₀ r

@[simp]
theorem secondSubmodelSelfDualProfile_apply (r₀ r : ℝ) :
    secondSubmodelSelfDualProfile r₀ r = 2 * Real.arctan (r₀ / r) := by
  rw [secondSubmodelSelfDualProfile, secondSubmodelProfile_apply, Real.rpow_one]

/-- Self-dual Bogomolnyi equation `ξ'(r) ± sin (ξ(r)) / r = 0` (`α = 1`). -/
theorem isSecondSubmodelSelfDualProfile_deriv_sq {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    deriv (secondSubmodelSelfDualProfile r₀) r ^ 2 =
      (Real.sin (secondSubmodelSelfDualProfile r₀ r) / r) ^ 2 := by
  have h := isSecondSubmodelBogomolnyi_secondSubmodelProfile (α := 1) hr₀ hr
  rw [isSecondSubmodelBogomolnyi_iff, one_mul] at h
  have hfun : secondSubmodelProfile 1 r₀ = secondSubmodelSelfDualProfile r₀ := rfl
  rw [hfun] at h
  have h' : deriv (secondSubmodelSelfDualProfile r₀) r =
      -(Real.sin (secondSubmodelSelfDualProfile r₀ r) / r) := eq_neg_of_add_eq_zero_left h
  rw [h', neg_sq]

/-- Energy density of the self-dual (`B = 1`, `α = 1`) second-submodel Skyrmion in `d` spatial
dimensions: `ε(r) = γ * C(d, d / 2) * 2 ^ d * (r₀ / (r₀ ^ 2 + r ^ 2)) ^ d`. -/
noncomputable def secondSubmodelSelfDualEnergyDensity (d : ℕ) (γ r₀ r : ℝ) : ℝ :=
  γ * (Nat.choose d (d / 2) : ℝ) * (2 : ℝ) ^ d * (r₀ / (r₀ ^ 2 + r ^ 2)) ^ d

@[simp]
theorem secondSubmodelSelfDualEnergyDensity_apply (d : ℕ) (γ r₀ r : ℝ) :
    secondSubmodelSelfDualEnergyDensity d γ r₀ r =
      γ * (Nat.choose d (d / 2) : ℝ) * (2 : ℝ) ^ d * (r₀ / (r₀ ^ 2 + r ^ 2)) ^ d := by
  rfl

/-- Origin value of the self-dual energy density: `ε(0) = 2 ^ d * C(d, d / 2) * γ / r₀ ^ d`. -/
theorem secondSubmodelSelfDualEnergyDensity_zero (d : ℕ) (γ : ℝ) {r₀ : ℝ} (hr₀ : r₀ ≠ 0) :
    secondSubmodelSelfDualEnergyDensity d γ r₀ 0 =
      (2 : ℝ) ^ d * (Nat.choose d (d / 2) : ℝ) * γ / r₀ ^ d := by
  rw [secondSubmodelSelfDualEnergyDensity_apply, sq, zero_pow two_ne_zero, add_zero,
    div_mul_cancel_left₀ hr₀, inv_eq_one_div, one_div_pow]
  ring

/-- Along `ξ = secondSubmodelSelfDualProfile r₀`, `γ * C(d, d / 2) * (sin (ξ r) / r) ^ d`
reduces to `secondSubmodelSelfDualEnergyDensity d γ r₀ r`. -/
theorem secondSubmodelSelfDualEnergyDensity_eq_sin_div_r {d : ℕ} {γ r₀ r : ℝ}
    (hr₀ : 0 < r₀) (hr : 0 < r) :
    secondSubmodelSelfDualEnergyDensity d γ r₀ r =
      γ * (Nat.choose d (d / 2) : ℝ) *
        (Real.sin (secondSubmodelSelfDualProfile r₀ r) / r) ^ d := by
  have hsin := sin_secondSubmodelProfile (α := 1) hr₀ hr
  rw [Real.rpow_one, Real.rpow_one, show (2 : ℝ) * 1 = 2 by norm_num,
    Real.rpow_two, Real.rpow_two] at hsin
  have hsin' : Real.sin (secondSubmodelSelfDualProfile r₀ r) / r =
      2 * (r₀ / (r₀ ^ 2 + r ^ 2)) := by
    rw [show secondSubmodelSelfDualProfile r₀ r = secondSubmodelProfile 1 r₀ r from rfl, hsin]
    have hden : r₀ ^ 2 + r ^ 2 ≠ 0 := by positivity
    field_simp [hr.ne', hden]
  rw [hsin', mul_pow, secondSubmodelSelfDualEnergyDensity_apply]
  ring

/-! ### 3. General Energy Density, Exact Beta-Gamma Energy Integral, and Scale Invariance -/

/-- Energy density of the general second BPS submodel along `ξ(r) = 2 * arctan ((r₀ / r) ^ α)`,
`ε(r) = 2 ^ (d + 1) * γ * K_half * (r ^ (α - 1) * r₀ ^ α / (r₀ ^ (2 * α) + r ^ (2 * α))) ^ d`. -/
noncomputable def secondSubmodelEnergyDensity (d : ℕ) (γ K_half α r₀ r : ℝ) : ℝ :=
  (2 : ℝ) ^ (d + 1) * γ * K_half *
    (r ^ (α - 1) * r₀ ^ α / (r₀ ^ (2 * α) + r ^ (2 * α))) ^ d

@[simp]
theorem secondSubmodelEnergyDensity_apply (d : ℕ) (γ K_half α r₀ r : ℝ) :
    secondSubmodelEnergyDensity d γ K_half α r₀ r =
      (2 : ℝ) ^ (d + 1) * γ * K_half *
        (r ^ (α - 1) * r₀ ^ α / (r₀ ^ (2 * α) + r ^ (2 * α))) ^ d := by
  rfl

/-- Equipartition identity for the second-submodel energy functional along
`ξ = secondSubmodelProfile α r₀` with `α = √(K_half / K_sub)` and `2 ≤ d`:
`γ * (K_sub * ξ'(r)^2 + K_half * (sin(ξ(r)) / r)^2) * (sin(ξ(r)) / r)^(d - 2) = ε(r)`. -/
theorem secondSubmodelEnergyDensity_eq_effective {d : ℕ} (hd : 2 ≤ d)
    {γ K_sub K_half r₀ r : ℝ} (hKsub : 0 < K_sub) (hKhalf : 0 ≤ K_half)
    (hr₀ : 0 < r₀) (hr : 0 < r) :
    let α := Real.sqrt (K_half / K_sub)
    let ξ := secondSubmodelProfile α r₀
    γ * (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
        (Real.sin (ξ r) / r) ^ (d - 2) =
      secondSubmodelEnergyDensity d γ K_half α r₀ r ∧
      2 * γ * K_half * (Real.sin (ξ r) / r) ^ d =
        secondSubmodelEnergyDensity d γ K_half α r₀ r := by
  intro α ξ
  have hderiv : deriv ξ r = -(α * (Real.sin (ξ r) / r)) :=
    (hasDerivAt_secondSubmodelProfile hr₀ hr).deriv
  have hαsq : α ^ 2 = K_half / K_sub := Real.sq_sqrt (div_nonneg hKhalf hKsub.le)
  have hkin : K_sub * deriv ξ r ^ 2 = K_half * (Real.sin (ξ r) / r) ^ 2 := by
    rw [hderiv, neg_sq, mul_pow, hαsq]
    field_simp [hKsub.ne']
  have hfactor : γ * (K_sub * deriv ξ r ^ 2 + K_half * (Real.sin (ξ r) / r) ^ 2) *
      (Real.sin (ξ r) / r) ^ (d - 2) =
      2 * γ * K_half * (Real.sin (ξ r) / r) ^ d := by
    rw [hkin]
    have hpow : (Real.sin (ξ r) / r) ^ 2 * (Real.sin (ξ r) / r) ^ (d - 2) =
        (Real.sin (ξ r) / r) ^ d := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    linear_combination 2 * γ * K_half * hpow
  have hsin_div : Real.sin (ξ r) / r =
      2 * (r ^ (α - 1) * r₀ ^ α / (r₀ ^ (2 * α) + r ^ (2 * α))) := by
    rw [show ξ r = secondSubmodelProfile α r₀ r from rfl, sin_secondSubmodelProfile hr₀ hr]
    have hrα : r ^ α = r ^ (α - 1) * r := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    have hden : r₀ ^ (2 * α) + r ^ (2 * α) ≠ 0 := by positivity
    rw [hrα]
    field_simp [hr.ne', hden]
  have hrhs : 2 * γ * K_half * (Real.sin (ξ r) / r) ^ d =
      secondSubmodelEnergyDensity d γ K_half α r₀ r := by
    rw [hsin_div, mul_pow, secondSubmodelEnergyDensity_apply, pow_succ]
    ring
  exact ⟨hfactor.trans hrhs, hrhs⟩

/-- Volume-element reduction of the radial integrand `r ^ (d - 1) * secondSubmodelEnergyDensity`
under the dimensionless coordinate `u = r / r₀`. -/
private lemma radial_energy_integrand_scaled {d : ℕ} (hd : 1 ≤ d) (γ K_half α : ℝ)
    {r₀ r : ℝ} (hr₀ : 0 < r₀) (hr : 0 < r) :
    r ^ (d - 1) * secondSubmodelEnergyDensity d γ K_half α r₀ r =
      ((2 : ℝ) ^ (d + 1) * γ * K_half) * r₀⁻¹ *
        ((r / r₀) ^ (d * α - 1) / (1 + (r / r₀) ^ (2 * α)) ^ d) := by
  have hr₀_2α : r₀ ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos hr₀ (2 * α)).ne'
  have hr₀_α : r₀ ^ α ≠ 0 := (Real.rpow_pos_of_pos hr₀ α).ne'
  have hu_pos : 0 < r / r₀ := div_pos hr hr₀
  have hfrac : r ^ (α - 1) * r₀ ^ α / (r₀ ^ (2 * α) + r ^ (2 * α)) =
      r₀⁻¹ * ((r / r₀) ^ (α - 1) / (1 + (r / r₀) ^ (2 * α))) := by
    have h1 : (r / r₀) ^ (α - 1) = r ^ (α - 1) / (r₀ ^ α * r₀⁻¹) := by
      rw [Real.div_rpow hr.le hr₀.le, Real.rpow_sub_one hr₀.ne']
      ring
    have h2 : (r / r₀) ^ (2 * α) = r ^ (2 * α) / r₀ ^ (2 * α) :=
      Real.div_rpow hr.le hr₀.le (2 * α)
    have h2α : (r₀ ^ α) ^ 2 = r₀ ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]
    rw [h1, h2]
    field_simp [hr₀.ne', hr₀_α, hr₀_2α]
    rw [h2α, mul_comm α 2]
  have hr_pow : r ^ (d - 1) = r₀ ^ (d - 1) * (r / r₀) ^ (d - 1) := by
    rw [div_pow]; field_simp [hr₀.ne']
  have hpow_u : (r / r₀) ^ (d - 1) * ((r / r₀) ^ (α - 1)) ^ d = (r / r₀) ^ (d * α - 1) := by
    rw [← Real.rpow_natCast (r / r₀) (d - 1), ← Real.rpow_natCast ((r / r₀) ^ (α - 1)) d,
      ← Real.rpow_mul hu_pos.le, ← Real.rpow_add hu_pos]
    congr 1
    have hdp : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_pred hd
    rw [hdp]; ring
  have hr₀_pow : r₀ ^ (d - 1) * (r₀⁻¹) ^ d = r₀⁻¹ := by
    calc
      r₀ ^ (d - 1) * (r₀⁻¹) ^ d = r₀ ^ (d - 1) * (r₀⁻¹ ^ (d - 1) * r₀⁻¹) := by
        rw [← Nat.sub_add_cancel hd, pow_succ, Nat.sub_add_cancel hd]
      _ = (r₀ * r₀⁻¹) ^ (d - 1) * r₀⁻¹ := by rw [mul_pow]; ring
      _ = r₀⁻¹ := by rw [mul_inv_cancel₀ hr₀.ne', one_pow, one_mul]
  rw [secondSubmodelEnergyDensity_apply, hfrac, mul_pow, div_pow, hr_pow]
  calc
    r₀ ^ (d - 1) * (r / r₀) ^ (d - 1) *
        ((2 : ℝ) ^ (d + 1) * γ * K_half *
          ((r₀⁻¹) ^ d * (((r / r₀) ^ (α - 1)) ^ d / (1 + (r / r₀) ^ (2 * α)) ^ d))) =
        ((2 : ℝ) ^ (d + 1) * γ * K_half) * (r₀ ^ (d - 1) * (r₀⁻¹) ^ d) *
          (((r / r₀) ^ (d - 1) * ((r / r₀) ^ (α - 1)) ^ d) /
            (1 + (r / r₀) ^ (2 * α)) ^ d) := by
      ring
    _ = _ := by rw [hr₀_pow, hpow_u]

/-- Exact substitution identity for the core improper beta-type radial integral on `(0, ∞)`:
for `0 < α` and `1 ≤ d`, `∫ u in Ioi 0, u ^ (d * α - 1) / (1 + u ^ (2 * α)) ^ d =
  beta ((d : ℝ) / 2) ((d : ℝ) / 2) / (2 * α)` and the integrand is `IntegrableOn` `Ioi 0`. -/
private lemma integral_core_secondSubmodel {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d) (Set.Ioi 0) ∧
      ∫ u in Set.Ioi (0 : ℝ), u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d =
        beta ((d : ℝ) / 2) ((d : ℝ) / 2) / (2 * α) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2d : (d : ℝ) < 2 * (d : ℝ) := by linarith
  have hbeta := TauCeti.integral_rpow_mul_one_add_sq_rpow (s := (d : ℝ)) (r := 2 * (d : ℝ))
    hd_pos h2d
  rw [show (2 * (d : ℝ) - d) / 2 = (d : ℝ) / 2 by ring,
    show -(2 * (d : ℝ)) / 2 = -((d : ℝ)) by ring] at hbeta
  have hint_g : IntegrableOn (fun y : ℝ ↦ y ^ ((d : ℝ) - 1) * (1 + y ^ 2) ^ (-(d : ℝ)))
      (Set.Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [hbeta]
    have hbp := ProbabilityTheory.beta_pos (half_pos hd_pos) (half_pos hd_pos)
    positivity
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun y : ℝ ↦ y ^ ((d : ℝ) - 1) * (1 + y ^ 2) ^ (-(d : ℝ))) hα
  have hint_sub := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
    (fun y : ℝ ↦ y ^ ((d : ℝ) - 1) * (1 + y ^ 2) ^ (-(d : ℝ))) hα.ne').mpr hint_g
  have heq : Set.EqOn
      (fun u : ℝ ↦ (α * u ^ (α - 1)) • ((u ^ α) ^ ((d : ℝ) - 1) * (1 + (u ^ α) ^ 2) ^ (-(d : ℝ))))
      (fun u : ℝ ↦ α * (u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d)) (Set.Ioi 0) := by
    intro u (hu : 0 < u)
    have hpow1 : u ^ (α - 1) * (u ^ α) ^ ((d : ℝ) - 1) = u ^ ((d : ℝ) * α - 1) := by
      rw [← Real.rpow_mul hu.le, ← Real.rpow_add hu]
      congr 1; ring
    have hpow2 : (u ^ α) ^ 2 = u ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, show α * (2 : ℕ) = 2 * α by push_cast; ring]
    have hpow3 : (1 + u ^ (2 * α)) ^ (-(d : ℝ)) = ((1 + u ^ (2 * α)) ^ d)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    dsimp only
    rw [smul_eq_mul, hpow2, hpow3]
    calc
      α * u ^ (α - 1) * ((u ^ α) ^ ((d : ℝ) - 1) * ((1 + u ^ (2 * α)) ^ d)⁻¹) =
          α * ((u ^ (α - 1) * (u ^ α) ^ ((d : ℝ) - 1)) / (1 + u ^ (2 * α)) ^ d) := by
        rw [div_eq_mul_inv]; ring
      _ = _ := by rw [hpow1]
  have hint_scaled : IntegrableOn
      (fun u : ℝ ↦ α * (u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d)) (Set.Ioi 0) := by
    rw [abs_of_pos hα] at hint_sub
    exact hint_sub.congr_fun heq measurableSet_Ioi
  have hint_core : IntegrableOn
      (fun u : ℝ ↦ u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d) (Set.Ioi 0) :=
    (integrable_const_mul_iff (f := fun u : ℝ ↦ u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d)
      (isUnit_iff_ne_zero.mpr hα.ne')).mp hint_scaled
  refine ⟨hint_core, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, hbeta] at hsub
  have hsub' : ∫ u in Set.Ioi (0 : ℝ), u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d =
      α⁻¹ * (beta ((d : ℝ) / 2) ((d : ℝ) / 2) / 2) := by
    calc
      ∫ u in Set.Ioi (0 : ℝ), u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d =
          α⁻¹ * (α * ∫ u in Set.Ioi (0 : ℝ),
            u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d) := by
        field_simp [hα.ne']
      _ = _ := by rw [hsub]
  rw [hsub']; ring

/-- Gamma/Beta sphere volume ratio: `Vol(S^{d-1}) * Β(d/2, d/2) * 2^(d-1) = Vol(S^d)` for `1 ≤ d`,
using `TauCeti.roundSphereVolume` (`|S^n| = 2 * π ^ ((n + 1) / 2) / Γ((n + 1) / 2)`). -/
theorem roundSphereVolume_pred_mul_beta_eq_roundSphereVolume {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.roundSphereVolume (d - 1) * beta ((d : ℝ) / 2) ((d : ℝ) / 2) * (2 : ℝ) ^ (d - 1) =
      TauCeti.roundSphereVolume d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma (d - 1),
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma d]
  have hd1 : ((d - 1 : ℕ) : ℝ) + 1 = d := by
    have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_pred hd
    rw [this]; ring
  rw [hd1]
  have hdup := ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self ((d : ℝ) / 2)
  have h2pow : (2 : ℝ) ^ (2 * ((d : ℝ) / 2) - 1) = (2 : ℝ) ^ (d - 1) := by
    rw [show 2 * ((d : ℝ) / 2) - 1 = ((d - 1 : ℕ) : ℝ) by
      have : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_pred hd
      rw [this]; ring,
      Real.rpow_natCast]
  rw [h2pow] at hdup
  have hbeta_sym : beta ((d : ℝ) / 2) ((d : ℝ) / 2) * (2 : ℝ) ^ (d - 1) =
      beta (1 / 2) ((d : ℝ) / 2) := by rw [hdup, mul_comm]
  rw [mul_assoc, hbeta_sym, ProbabilityTheory.beta, Real.Gamma_one_half_eq]
  have hG_half : Real.Gamma ((d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi : Real.pi ^ ((d : ℝ) / 2) * Real.sqrt Real.pi = Real.pi ^ (((d : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1; ring
  have h12 : 1 / 2 + (d : ℝ) / 2 = ((d : ℝ) + 1) / 2 := by ring
  rw [h12]
  calc
    2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) *
        (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2) / Real.Gamma (((d : ℝ) + 1) / 2)) =
        2 * (Real.pi ^ ((d : ℝ) / 2) * Real.sqrt Real.pi) *
          (Real.Gamma ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)) /
          Real.Gamma (((d : ℝ) + 1) / 2) := by
      ring
    _ = 2 * Real.pi ^ (((d : ℝ) + 1) / 2) / Real.Gamma (((d : ℝ) + 1) / 2) := by
      rw [div_self hG_half, mul_one, hpi]

/-- Integrability of the radial energy density `r ^ (d - 1) * secondSubmodelEnergyDensity` on
`(0, ∞)` for `1 ≤ d`, `0 < α`, `0 < r₀`. -/
theorem integrableOn_secondSubmodelEnergyDensity {d : ℕ} (hd : 1 ≤ d) {γ K_half α r₀ : ℝ}
    (hα : 0 < α) (hr₀ : 0 < r₀) :
    IntegrableOn (fun r : ℝ ↦ r ^ (d - 1) * secondSubmodelEnergyDensity d γ K_half α r₀ r)
      (Set.Ioi 0) := by
  have hint_core := (integral_core_secondSubmodel hd hα).1
  have hcomp := (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ ↦ u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d) 0 (inv_pos.mpr hr₀)).mpr
    (by simpa only [mul_zero] using hint_core)
  have hscaled : IntegrableOn (fun r : ℝ ↦ ((2 : ℝ) ^ (d + 1) * γ * K_half) * r₀⁻¹ *
      ((r₀⁻¹ * r) ^ ((d : ℝ) * α - 1) / (1 + (r₀⁻¹ * r) ^ (2 * α)) ^ d)) (Set.Ioi 0) :=
    hcomp.const_mul (((2 : ℝ) ^ (d + 1) * γ * K_half) * r₀⁻¹)
  refine hscaled.congr_fun (fun r (hr : 0 < r) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [radial_energy_integrand_scaled hd γ K_half α hr₀ hr, inv_mul_eq_div]

/-- Exact total energy integral of the second BPS submodel in `d` spatial dimensions:
for `1 ≤ d`, `0 < K_sub`, `0 < K_half`, `0 < r₀`, and `α = √(K_half / K_sub)`,
`Vol(S^{d-1}) * ∫ r in Ioi 0, r^(d-1) * ε(r) = 2 * γ * √(K_sub * K_half) * Vol(S^d)`,
which is strictly independent of the scale modulus `r₀`. -/
theorem integral_secondSubmodelEnergyDensity {d : ℕ} (hd : 1 ≤ d)
    {γ K_sub K_half r₀ : ℝ} (hKsub : 0 < K_sub) (hKhalf : 0 < K_half) (hr₀ : 0 < r₀) :
    let α := Real.sqrt (K_half / K_sub)
    TauCeti.roundSphereVolume (d - 1) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * secondSubmodelEnergyDensity d γ K_half α r₀ r =
      2 * γ * Real.sqrt (K_sub * K_half) * TauCeti.roundSphereVolume d := by
  intro α
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hKhalf hKsub)
  have hcore := (integral_core_secondSubmodel hd hα).2
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ u ^ ((d : ℝ) * α - 1) / (1 + u ^ (2 * α)) ^ d) 0 (inv_pos.mpr hr₀)
  rw [mul_zero, inv_inv, smul_eq_mul] at hcomp
  have hrhs_eq :
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * secondSubmodelEnergyDensity d γ K_half α r₀ r =
        ((2 : ℝ) ^ (d + 1) * γ * K_half) * r₀⁻¹ *
          ∫ r in Set.Ioi (0 : ℝ),
            ((r₀⁻¹ * r) ^ ((d : ℝ) * α - 1) / (1 + (r₀⁻¹ * r) ^ (2 * α)) ^ d) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [radial_energy_integrand_scaled hd γ K_half α hr₀ hr, inv_mul_eq_div]
  rw [hrhs_eq, hcomp, hcore]
  have hvol := roundSphereVolume_pred_mul_beta_eq_roundSphereVolume hd
  have hKdiv : K_half / α = Real.sqrt (K_sub * K_half) := by
    have hs : Real.sqrt (K_sub * K_half) = K_sub * α := by
      dsimp only [α]
      rw [Real.sqrt_div hKhalf.le]
      have hs_mul : Real.sqrt (K_sub * K_half) = Real.sqrt K_sub * Real.sqrt K_half :=
        Real.sqrt_mul hKsub.le K_half
      have hK_sq : K_sub = Real.sqrt K_sub * Real.sqrt K_sub := (Real.mul_self_sqrt hKsub.le).symm
      rw [hs_mul]
      calc
        Real.sqrt K_sub * Real.sqrt K_half =
            (Real.sqrt K_sub * Real.sqrt K_sub) * (Real.sqrt K_half / Real.sqrt K_sub) := by
          field_simp [(Real.sqrt_pos.mpr hKsub).ne']
        _ = K_sub * (Real.sqrt K_half / Real.sqrt K_sub) := by rw [← hK_sq]
    have hα_sq : K_sub * α ^ 2 = K_half := by
      dsimp only [α]
      rw [Real.sq_sqrt (div_nonneg hKhalf.le hKsub.le)]
      field_simp [hKsub.ne']
    rw [hs]; field_simp [hα.ne']; linarith [hα_sq]
  have hpow2 : (2 : ℝ) ^ (d + 1) = 4 * (2 : ℝ) ^ (d - 1) := by
    calc
      (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ ((d - 1) + 2) := by
        congr 1; omega
      _ = (2 : ℝ) ^ (d - 1) * (2 : ℝ) ^ 2 := pow_add 2 (d - 1) 2
      _ = 4 * (2 : ℝ) ^ (d - 1) := by ring
  rw [hpow2]
  calc
    TauCeti.roundSphereVolume (d - 1) *
        (4 * (2 : ℝ) ^ (d - 1) * γ * K_half * r₀⁻¹ *
          (r₀ * (beta ((d : ℝ) / 2) ((d : ℝ) / 2) / (2 * α)))) =
        2 * γ * (K_half / α) * (r₀⁻¹ * r₀) *
          (TauCeti.roundSphereVolume (d - 1) * beta ((d : ℝ) / 2) ((d : ℝ) / 2) *
            (2 : ℝ) ^ (d - 1)) := by ring
    _ = 2 * γ * Real.sqrt (K_sub * K_half) * TauCeti.roundSphereVolume d := by
      rw [hKdiv, inv_mul_cancel₀ hr₀.ne', mul_one, hvol]

/-- Scale invariance: the total energy of the second submodel solution is independent of `r₀ > 0`.
-/
theorem integral_secondSubmodelEnergyDensity_scale_invariant {d : ℕ} (hd : 1 ≤ d)
    {γ K_sub K_half r₀ r₁ : ℝ} (hKsub : 0 < K_sub) (hKhalf : 0 < K_half)
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    let α := Real.sqrt (K_half / K_sub)
    ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * secondSubmodelEnergyDensity d γ K_half α r₀ r =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (d - 1) * secondSubmodelEnergyDensity d γ K_half α r₁ r := by
  have h0 := integral_secondSubmodelEnergyDensity (γ := γ) (r₀ := r₀) hd hKsub hKhalf hr₀
  have h1 := integral_secondSubmodelEnergyDensity (γ := γ) (r₀ := r₁) hd hKsub hKhalf hr₁
  have hvol_ne : TauCeti.roundSphereVolume (d - 1) ≠ 0 :=
    (TauCeti.roundSphereVolume_pos (d - 1)).ne'
  exact mul_left_cancel₀ hvol_ne (h0.trans h1.symm)

/-! ### 4. BPS Bound Comparison, Topological Degeneracy, and the `d = 2` Self-Dual Case -/

/-- Unconditional BPS bound comparison for the second-submodel energy formula: for every even
`d ≥ 2`, `0 ≤ γ`, and winding tuple `w : Fin (d / 2) → ℤ`, the topological lower bound
`|∏ i, w_i| * γ * C(d, d / 2) * Vol(S^d)` is dominated by
`2 * γ * √({}_d K_{d/2 - 1}(w) * {}_d K_{d/2}(w)) * Vol(S^d)`. -/
theorem secondSubmodel_energy_ge_bpsBound {d : ℕ} (hd : 2 ≤ d) (hd_even : Even d)
    {γ : ℝ} (hγ : 0 ≤ γ) (w : Fin (d / 2) → ℤ) :
    |∏ i : Fin (d / 2), (w i : ℝ)| * γ * (Nat.choose d (d / 2) : ℝ) *
        TauCeti.roundSphereVolume d ≤
      2 * γ * Real.sqrt (windingK d (d / 2 - 1) w * windingK d (d / 2) w) *
        TauCeti.roundSphereVolume d := by
  have hcomb := abs_prod_mul_choose_le_two_sqrt_windingK_of_even hd hd_even w
  have hvol : 0 ≤ TauCeti.roundSphereVolume d := (TauCeti.roundSphereVolume_pos d).le
  calc
    |∏ i : Fin (d / 2), (w i : ℝ)| * γ * (Nat.choose d (d / 2) : ℝ) *
        TauCeti.roundSphereVolume d =
        γ * (|∏ i : Fin (d / 2), (w i : ℝ)| * (Nat.choose d (d / 2) : ℝ)) *
          TauCeti.roundSphereVolume d := by ring
    _ ≤ γ * (2 * Real.sqrt (windingK d (d / 2 - 1) w * windingK d (d / 2) w)) *
          TauCeti.roundSphereVolume d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcomb hγ) hvol
    _ = 2 * γ * Real.sqrt (windingK d (d / 2 - 1) w * windingK d (d / 2) w) *
          TauCeti.roundSphereVolume d := by ring

/-- Integrated radial energy bound for the second-submodel Skyrmion solution: for even `d ≥ 2`,
`0 ≤ γ`, nonzero winding tuple `w : Fin (d / 2) → ℤ`, and scale modulus `r₀ > 0`, the exact
radial integral `Vol(S^{d-1}) * ∫_0^∞ r^{d-1} ε(r) dr` dominates the BPS bound
`|∏ i, w_i| * γ * C(d, d / 2) * Vol(S^d)`, with strict excess whenever `d ≥ 4`, `γ > 0`, and
some winding number satisfies `w_i^2 ≠ 1`. -/
theorem integral_secondSubmodelEnergyDensity_ge_bpsBound {d : ℕ} (hd : 2 ≤ d)
    (hd_even : Even d) {γ : ℝ} (hγ : 0 ≤ γ) {w : Fin (d / 2) → ℤ} (hw : ∀ i, w i ≠ 0)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let α := Real.sqrt (windingK d (d / 2) w / windingK d (d / 2 - 1) w)
    |∏ i : Fin (d / 2), (w i : ℝ)| * γ * (Nat.choose d (d / 2) : ℝ) *
        TauCeti.roundSphereVolume d ≤
      TauCeti.roundSphereVolume (d - 1) *
        ∫ r in Set.Ioi (0 : ℝ),
          r ^ (d - 1) * secondSubmodelEnergyDensity d γ (windingK d (d / 2) w) α r₀ r ∧
    (4 ≤ d → 0 < γ → (∃ i : Fin (d / 2), w i ^ 2 ≠ 1) →
      |∏ i : Fin (d / 2), (w i : ℝ)| * γ * (Nat.choose d (d / 2) : ℝ) *
          TauCeti.roundSphereVolume d <
        TauCeti.roundSphereVolume (d - 1) *
          ∫ r in Set.Ioi (0 : ℝ),
            r ^ (d - 1) * secondSubmodelEnergyDensity d γ (windingK d (d / 2) w) α r₀ r) := by
  intro α
  have hKsub : 0 < windingK d (d / 2 - 1) w := windingK_pos (by omega) (by omega) hw
  have hKhalf : 0 < windingK d (d / 2) w := windingK_pos (by omega) (by omega) hw
  have hint := integral_secondSubmodelEnergyDensity (γ := γ) (r₀ := r₀) (by omega : 1 ≤ d)
    hKsub hKhalf hr₀
  refine ⟨?_, ?_⟩
  · rw [hint]
    exact secondSubmodel_energy_ge_bpsBound hd hd_even hγ w
  · intro hd4 hγ_pos hw_ne
    rw [hint]
    have hle := abs_prod_mul_choose_le_two_sqrt_windingK_of_even hd hd_even w
    have hne : |∏ i : Fin (d / 2), (w i : ℝ)| * (Nat.choose d (d / 2) : ℝ) ≠
        2 * Real.sqrt (windingK d (d / 2 - 1) w * windingK d (d / 2) w) := by
      rw [ne_eq, abs_prod_mul_choose_eq_two_sqrt_windingK_iff_of_even hd hd_even hw]
      push Not
      exact ⟨by omega, hw_ne⟩
    have hlt : |∏ i : Fin (d / 2), (w i : ℝ)| * (Nat.choose d (d / 2) : ℝ) <
        2 * Real.sqrt (windingK d (d / 2 - 1) w * windingK d (d / 2) w) := lt_of_le_of_ne hle hne
    calc
      |∏ i : Fin (d / 2), (w i : ℝ)| * γ * (Nat.choose d (d / 2) : ℝ) *
          TauCeti.roundSphereVolume d =
          (|∏ i : Fin (d / 2), (w i : ℝ)| * (Nat.choose d (d / 2) : ℝ)) *
            (γ * TauCeti.roundSphereVolume d) := by ring
      _ < (2 * Real.sqrt (windingK d (d / 2 - 1) w * windingK d (d / 2) w)) *
            (γ * TauCeti.roundSphereVolume d) :=
          mul_lt_mul_of_pos_right hlt (mul_pos hγ_pos (TauCeti.roundSphereVolume_pos d))
      _ = 2 * γ * Real.sqrt (windingK d (d / 2 - 1) w * windingK d (d / 2) w) *
            TauCeti.roundSphereVolume d := by ring

/-- In the self-dual case `K_sub = C(d - 1, d / 2 - 1)` and `K_half = C(d - 1, d / 2)` for even
`d ≥ 2` with unit winding numbers (`w_k^2 = 1`, `|B| = 1`), the total energy saturates the BPS
bound `γ * C(d, d / 2) * Vol(S^d)` strictly, since `C(d - 1, d / 2 - 1) = C(d - 1, d / 2) =
(1 / 2) * C(d, d / 2)`. -/
theorem secondSubmodel_unitCharge_selfDual_saturation {k : ℕ} (hk : 1 ≤ k) (γ : ℝ) :
    let d := 2 * k
    let w : Fin (d / 2) → ℤ := fun _ ↦ 1
    let K_sub := windingK d (d / 2 - 1) w
    let K_half := windingK d (d / 2) w
    K_sub = K_half ∧
      2 * γ * Real.sqrt (K_sub * K_half) * TauCeti.roundSphereVolume d =
        γ * (Nat.choose d (d / 2) : ℝ) * TauCeti.roundSphereVolume d := by
  intro d w K_sub K_half
  have hk_div : d / 2 = k := Nat.mul_div_right k (by norm_num)
  have hKsub : K_sub = (Nat.choose (2 * k - 1) (k - 1) : ℝ) := by
    simpa only [K_sub, d, hk_div] using
      windingK_of_sq_eq_one (d := 2 * k) (n := k - 1) (by omega) (fun _ ↦ by norm_num)
  have hKhalf : K_half = (Nat.choose (2 * k - 1) k : ℝ) := by
    simpa only [K_half, d, hk_div] using
      windingK_of_sq_eq_one (d := 2 * k) (n := k) (by omega) (fun _ ↦ by norm_num)
  have hsym : Nat.choose (2 * k - 1) (k - 1) = Nat.choose (2 * k - 1) k := by
    have h_sym := Nat.choose_symm (n := 2 * k - 1) (k := k - 1) (by omega)
    have h_eq : 2 * k - 1 - (k - 1) = k := by omega
    rw [h_eq] at h_sym
    exact h_sym.symm
  have hpascal : Nat.choose (2 * k) k = 2 * Nat.choose (2 * k - 1) k := by
    have hp := Nat.choose_succ_succ (2 * k - 1) (k - 1)
    have h1 : (2 * k - 1).succ = 2 * k := by omega
    have h2 : (k - 1).succ = k := by omega
    rw [h1, h2, hsym, ← two_mul] at hp
    exact hp
  have hK_eq : K_sub = K_half := by rw [hKsub, hKhalf, hsym]
  refine ⟨hK_eq, ?_⟩
  have hK_nonneg : 0 ≤ K_half := by rw [hKhalf]; exact Nat.cast_nonneg _
  rw [hK_eq, Real.sqrt_mul_self hK_nonneg, hKhalf, hk_div]
  have hcast : (Nat.choose (2 * k) k : ℝ) = 2 * (Nat.choose (2 * k - 1) k : ℝ) := by
    exact_mod_cast hpascal
  rw [hcast]
  ring

private lemma windingK_dimFour_one (w : Fin (4 / 2) → ℤ) :
    windingK 4 1 w = 1 + (w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2 := by
  rw [windingK_even (by decide : Even 4)]
  simp only [Nat.reduceDiv, tsub_self, show 1 + 1 = 2 by rfl, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton, tsub_zero, Nat.choose_self, Nat.choose_zero_right,
    Nat.cast_one, one_mul, esymm_zero, esymm_one, map_one, map_sum, eval_X]
  rw [Fin.sum_univ_two]
  ring

private lemma windingK_dimFour_two (w : Fin (4 / 2) → ℤ) :
    windingK 4 2 w = (w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2 + (w 0 : ℝ) ^ 2 * (w 1 : ℝ) ^ 2 := by
  rw [windingK_even (by decide : Even 4)]
  have he2 : (esymm (Fin (4 / 2)) ℝ 2).eval (fun k ↦ (w k : ℝ) ^ 2) =
      (w 0 : ℝ) ^ 2 * (w 1 : ℝ) ^ 2 := by
    rw [esymm, eval_sum]
    have hpc : (Finset.univ : Finset (Fin (4 / 2))).powersetCard 2 = {Finset.univ} := by decide
    rw [hpc, Finset.sum_singleton, eval_prod]
    simp only [eval_X]
    exact Fin.prod_univ_two fun k ↦ (w k : ℝ) ^ 2
  simp only [Nat.reduceDiv, show 2 - 1 = 1 from rfl, show 2 + 1 = 3 from rfl,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, tsub_zero, Nat.sub_self,
    show Nat.choose 1 2 = 0 from rfl, Nat.choose_self, Nat.choose_zero_right, Nat.cast_zero,
    Nat.cast_one, zero_mul, one_mul, zero_add, esymm_one, map_sum, eval_X]
  rw [he2, Fin.sum_univ_two]

/-- Topological degeneracy in `d = 4`: the distinct winding configurations `w₁ = ![1, 4]` and
`w₂ = ![2, 2]` share topological charge `B = 4`, yet produce distinct winding polynomials
`(18, 33)` vs `(9, 24)`, strictly different Bogomolnyi exponents `√(33 / 18) < √(24 / 9)`, and
strictly ordered integrated energies both exceeding the `B = 4` BPS bound. -/
theorem secondSubmodel_dimFour_topological_degeneracy {γ r₀ : ℝ}
    (hγ : 0 < γ) (hr₀ : 0 < r₀) :
    let w₁ : Fin (4 / 2) → ℤ := ![1, 4]
    let w₂ : Fin (4 / 2) → ℤ := ![2, 2]
    let α₁ := Real.sqrt (windingK 4 2 w₁ / windingK 4 1 w₁)
    let α₂ := Real.sqrt (windingK 4 2 w₂ / windingK 4 1 w₂)
    let E₁ := TauCeti.roundSphereVolume (4 - 1) * ∫ r in Set.Ioi (0 : ℝ),
      r ^ (4 - 1) * secondSubmodelEnergyDensity 4 γ (windingK 4 2 w₁) α₁ r₀ r
    let E₂ := TauCeti.roundSphereVolume (4 - 1) * ∫ r in Set.Ioi (0 : ℝ),
      r ^ (4 - 1) * secondSubmodelEnergyDensity 4 γ (windingK 4 2 w₂) α₂ r₀ r
    (∏ i : Fin (4 / 2), (w₁ i : ℝ)) = 4 ∧
    (∏ i : Fin (4 / 2), (w₂ i : ℝ)) = 4 ∧
    windingK 4 1 w₁ = 18 ∧
    windingK 4 2 w₁ = 33 ∧
    windingK 4 1 w₂ = 9 ∧
    windingK 4 2 w₂ = 24 ∧
    α₁ < α₂ ∧
    4 * γ * (Nat.choose 4 2 : ℝ) * TauCeti.roundSphereVolume 4 < E₂ ∧
    4 * γ * (Nat.choose 4 2 : ℝ) * TauCeti.roundSphereVolume 4 < E₁ ∧
    E₂ < E₁ := by
  intro w₁ w₂ α₁ α₂ E₁ E₂
  have hw1_prod : (∏ i : Fin (4 / 2), (w₁ i : ℝ)) = 4 := by
    rw [Fin.prod_univ_two]
    norm_num [w₁]
  have hw2_prod : (∏ i : Fin (4 / 2), (w₂ i : ℝ)) = 4 := by
    rw [Fin.prod_univ_two]
    norm_num [w₂]
  have hK11 : windingK 4 1 w₁ = 18 := by
    rw [windingK_dimFour_one]
    norm_num [w₁]
  have hK12 : windingK 4 2 w₁ = 33 := by
    rw [windingK_dimFour_two]
    norm_num [w₁]
  have hK21 : windingK 4 1 w₂ = 9 := by
    rw [windingK_dimFour_one]
    norm_num [w₂]
  have hK22 : windingK 4 2 w₂ = 24 := by
    rw [windingK_dimFour_two]
    norm_num [w₂]
  have hα_lt : α₁ < α₂ := by
    dsimp only [α₁, α₂]
    rw [hK11, hK12, hK21, hK22]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hE1_eq : E₁ = 2 * γ * Real.sqrt (windingK 4 1 w₁ * windingK 4 2 w₁) *
      TauCeti.roundSphereVolume 4 :=
    integral_secondSubmodelEnergyDensity (by decide : 1 ≤ 4) (by rw [hK11]; norm_num)
      (by rw [hK12]; norm_num) hr₀
  have hE2_eq : E₂ = 2 * γ * Real.sqrt (windingK 4 1 w₂ * windingK 4 2 w₂) *
      TauCeti.roundSphereVolume 4 :=
    integral_secondSubmodelEnergyDensity (by decide : 1 ≤ 4) (by rw [hK21]; norm_num)
      (by rw [hK22]; norm_num) hr₀
  have hE2_lt_E1 : E₂ < E₁ := by
    rw [hE2_eq, hE1_eq, hK21, hK22, hK11, hK12]
    have hsqrt_lt : Real.sqrt (9 * 24) < Real.sqrt (18 * 33) :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    calc
      2 * γ * Real.sqrt (9 * 24) * TauCeti.roundSphereVolume 4 =
          Real.sqrt (9 * 24) * (2 * γ * TauCeti.roundSphereVolume 4) := by ring
      _ < Real.sqrt (18 * 33) * (2 * γ * TauCeti.roundSphereVolume 4) :=
          mul_lt_mul_of_pos_right hsqrt_lt
            (mul_pos (mul_pos (by norm_num) hγ) (TauCeti.roundSphereVolume_pos 4))
      _ = 2 * γ * Real.sqrt (18 * 33) * TauCeti.roundSphereVolume 4 := by ring
  have hbps2 : 4 * γ * (Nat.choose 4 2 : ℝ) * TauCeti.roundSphereVolume 4 < E₂ := by
    have h2_raw := (integral_secondSubmodelEnergyDensity_ge_bpsBound (d := 4)
      (by decide) (by decide) hγ.le (w := w₂) (fun i ↦ by fin_cases i <;> decide) hr₀).2
      (by decide) hγ ⟨0, by decide⟩
    rw [hw2_prod, abs_of_pos (by norm_num)] at h2_raw
    exact h2_raw
  have hbps1 : 4 * γ * (Nat.choose 4 2 : ℝ) * TauCeti.roundSphereVolume 4 < E₁ :=
    hbps2.trans hE2_lt_E1
  exact ⟨hw1_prod, hw2_prod, hK11, hK12, hK21, hK22, hα_lt, hbps2, hbps1, hE2_lt_E1⟩

/-- Special `d = 2` saturation theorem (`O(3)` baby-Skyrme sigma model): in `d = 2` spatial
dimensions with arbitrary nonzero winding number `n₁ : ℤ` (`B = n₁`), `K₀ = 1`, `K₁ = n₁^2`,
`α = |n₁|`, the radial Bogomolnyi equation coincides with `|ξ'(r)| = |n₁ * sin (ξ r) / r|` and
the total energy `2 * γ * √(K₀ * K₁) * Vol(S^2)` equals the BPS bound
`|n₁| * γ * C(2, 1) * Vol(S^2)` for arbitrary topological degree `|n₁|`. -/
theorem secondSubmodel_dimTwo_saturation (n₁ : ℤ) (γ r₀ : ℝ) :
    let w : Fin (2 / 2) → ℤ := fun _ ↦ n₁
    let K₀ := windingK 2 0 w
    let K₁ := windingK 2 1 w
    K₀ = 1 ∧ K₁ = (n₁ : ℝ) ^ 2 ∧
      Real.sqrt (K₁ / K₀) = |(n₁ : ℝ)| ∧
      (∀ r > 0, (0 < r₀) →
        deriv (secondSubmodelProfile |(n₁ : ℝ)| r₀) r ^ 2 =
          ((n₁ : ℝ) * (Real.sin (secondSubmodelProfile |(n₁ : ℝ)| r₀ r) / r)) ^ 2) ∧
      2 * γ * Real.sqrt (K₀ * K₁) * TauCeti.roundSphereVolume 2 =
        |(n₁ : ℝ)| * γ * (Nat.choose 2 1 : ℝ) * TauCeti.roundSphereVolume 2 := by
  intro w K₀ K₁
  have hK0 : K₀ = 1 := by
    simp only [K₀, windingK_even even_two, Nat.reduceDiv, tsub_self]
    norm_num
  have hK1 : K₁ = (n₁ : ℝ) ^ 2 := by
    simp only [K₁, windingK_even even_two, Nat.reduceDiv, tsub_self, show 1 + 1 = 2 by rfl,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, tsub_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul, esymm_one, eval_X, Fin.sum_univ_one]
    norm_num
    ring
  have hsqrt_div : Real.sqrt (K₁ / K₀) = |(n₁ : ℝ)| := by
    rw [hK1, hK0, div_one, Real.sqrt_sq_eq_abs]
  have hderiv : ∀ r > 0, (0 < r₀) →
      deriv (secondSubmodelProfile |(n₁ : ℝ)| r₀) r ^ 2 =
        ((n₁ : ℝ) * (Real.sin (secondSubmodelProfile |(n₁ : ℝ)| r₀ r) / r)) ^ 2 := by
    intro r hr hr₀
    have h := (hasDerivAt_secondSubmodelProfile (α := |(n₁ : ℝ)|) hr₀ hr).deriv
    rw [h, neg_sq, mul_pow, mul_pow, sq_abs]
  have hsat : 2 * γ * Real.sqrt (K₀ * K₁) * TauCeti.roundSphereVolume 2 =
      |(n₁ : ℝ)| * γ * (Nat.choose 2 1 : ℝ) * TauCeti.roundSphereVolume 2 := by
    rw [hK0, hK1, one_mul, Real.sqrt_sq_eq_abs, show Nat.choose 2 1 = 2 from rfl]
    push_cast; ring
  exact ⟨hK0, hK1, hsqrt_div, hderiv, hsat⟩

end Papers.arxiv_2108_08694

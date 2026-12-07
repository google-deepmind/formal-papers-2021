module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amrita Ghosh, Barbara Niethammer, Juan J.
   L. Velazquez, "Revisiting Shikhmurzaev's approach to the contact line problem",
   arXiv:2112.12406 (v4), https://arxiv.org/abs/2112.12406. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12406.ThinFilmLimits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Meniscus Formation by a Solid Wedge Entering a Thin Liquid Film

This module formalizes the thin-film lubrication equations and meniscus contact-angle analysis for
a rigid solid wedge entering a horizontal thin liquid film under standard Lean axioms, comparing
the classical Navier-slip free-boundary formulation against Shikhmurzaev's interface-formation
formulation:

1. Constant-velocity ($\eta = 1$) and constant-acceleration ($\eta = 2$) kinematics of
   `wedgeTipHeight`, $y$-axis symmetry and half-line reduction of `wedgeBoundaryY`, the slope law
   $\partial_x h = \tan(\delta - \theta)$ and its small-angle limit $k_1 - k_2$, the far-field
   condition `IsWedgeFarField`, and nondimensional wedge rescaling identities.
2. The classical slip free-boundary problem `IsClassicalWedgeFlow` with `classicalSlipDepthFlux`.
3. Shikhmurzaev's coupled outer-inner wedge equations `IsShikhmurzaevWedgeFlow`, combining
   `IsSmallSlipThinFilmPDE`, `IsWedgeContactBC`, `IsWedgeVelocityMatch`, `IsWedgeInnerA1`,
   `IsWedgeInnerZeta`, and `IsWedgeSymmetryBC`.
4. Full 2D Poiseuille--Navier--Marangoni derivation of `wedgeChannelVel`, channel integration to
   `wedgeInnerChannelFlux`, contact velocity matching, first-integral equivalence for
   `IsWedgeInnerA1`, closed-form $A(x, t)$, and Sturm--Liouville uniqueness of $(A, \zeta_2)$.
5. Meniscus contact-angle comparison: instantaneous contact-slope jump at $t = 0$ in the classical
   model ($k_1 \neq k_2$) vs continuous creation from zero in Shikhmurzaev's model, with explicit
   smooth non-degenerate witnesses for both models.

## Main declarations

* `Papers.arxiv_2112_12406.wedgeTipHeight`, `Papers.arxiv_2112_12406.wedgeBoundaryY`,
  `Papers.arxiv_2112_12406.IsWedgeInterfaceAngles`, `Papers.arxiv_2112_12406.IsWedgeFarField`.
* `Papers.arxiv_2112_12406.classicalSlipDepthFlux`,
  `Papers.arxiv_2112_12406.IsClassicalWedgeFlow`.
* `Papers.arxiv_2112_12406.wedgeGap`, `Papers.arxiv_2112_12406.wedgeInnerR1`,
  `Papers.arxiv_2112_12406.wedgeInnerR2`, `Papers.arxiv_2112_12406.wedgeInnerForcing`,
  `Papers.arxiv_2112_12406.IsWedgeContactBC`, `Papers.arxiv_2112_12406.IsWedgeVelocityMatch`,
  `Papers.arxiv_2112_12406.IsWedgeInnerA1`, `Papers.arxiv_2112_12406.IsWedgeInnerZeta`,
  `Papers.arxiv_2112_12406.IsWedgeSymmetryBC`,
  `Papers.arxiv_2112_12406.IsShikhmurzaevWedgeFlow`.
* `Papers.arxiv_2112_12406.wedgeChannelVel`, `Papers.arxiv_2112_12406.integral_wedgeChannelVel`,
  `Papers.arxiv_2112_12406.wedgeChannelVel_zero_eq_poiseuilleMarangoniVel_zero_iff`,
  `Papers.arxiv_2112_12406.isWedgeInnerA1_iff_first_integral`,
  `Papers.arxiv_2112_12406.wedge_inner_A_eq_closed_form`,
  `Papers.arxiv_2112_12406.wedge_inner_bvp_unique`.
* `Papers.arxiv_2112_12406.not_continuousWithinAt_classical_contactSlope`,
  `Papers.arxiv_2112_12406.not_continuousWithinAt_of_isClassicalWedgeFlow`,
  `Papers.arxiv_2112_12406.continuousOn_abs_contactSlope_of_isWedgeContactBC`,
  `Papers.arxiv_2112_12406.exists_nonvacuous_classicalWedgeFlow_jump`,
  `Papers.arxiv_2112_12406.exists_nonvacuous_shikhmurzaev_meniscus`.

## Source correspondence

* Section 3.3: `wedgeTipHeight`,
  `deriv_wedgeTipHeight_one`, `iteratedDeriv_two_wedgeTipHeight_one`, `deriv2_wedgeTipHeight_two`,
  `wedgeBoundaryY`, `wedgeBoundaryY_neg`, `wedgeBoundaryY_of_nonneg`, `IsWedgeInterfaceAngles`,
  `dx1_eq_tan_sub_of_isWedgeInterfaceAngles`, `tendsto_rescaled_contactSlope_small_angle`,
  `IsWedgeFarField`, `wedgeRescaledTip`, `wedgeRescaledTimeScale`, `wedgeAngleRescaling`,
  `wedgeBoundaryY_rescaled`.
* Section 3.3.1: `classicalSlipDepthFlux`, `IsClassicalWedgeFlow`.
* Section 3.3.2: `IsWedgeContactBC`, `IsWedgeVelocityMatch`, `IsWedgeInnerA1`,
  `IsWedgeInnerZeta`, `IsWedgeSymmetryBC`, `IsShikhmurzaevWedgeFlow`, `wedgeChannelVel`,
  `integral_wedgeChannelVel`, `isWedgeInnerA1_iff_first_integral`, `wedge_inner_A_eq_closed_form`,
  `wedge_inner_bvp_unique`.
* Section 3.3.3 (Conclusion): `not_continuousWithinAt_classical_contactSlope`,
  `not_continuousWithinAt_of_isClassicalWedgeFlow`,
  `continuousOn_abs_contactSlope_of_isWedgeContactBC`,
  `continuousOn_contactAngle_of_isWedgeContactBC`, `exists_nonvacuous_classicalWedgeFlow_jump`,
  `exists_nonvacuous_shikhmurzaev_meniscus`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12406

/-! ### Internal affine and interval calculus helpers -/

private theorem hasDerivAt_affine (c0 c1 x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ c0 + c1 * x') c1 x := by
  convert (hasDerivAt_const x c0).add ((hasDerivAt_id x).const_mul c1) using 1
  · rfl
  · ring

private theorem hasDerivAt_affine_sub (c0 c1 x0 x : ℝ) :
    HasDerivAt (fun x' : ℝ ↦ c0 + c1 * (x' - x0)) c1 x := by
  have hfn : (fun x' : ℝ ↦ c0 + c1 * (x' - x0)) = fun x' ↦ (c0 - c1 * x0) + c1 * x' := by
    ext x'; ring
  rw [hfn]
  exact hasDerivAt_affine (c0 - c1 * x0) c1 x

private theorem dx1_affine_sub (c0 c1 : ℝ → ℝ) (x0 x t : ℝ) :
    dx1 (fun x' t' ↦ c0 t' + c1 t' * (x' - x0)) x t = c1 t := by
  rw [dx1_def]; exact (hasDerivAt_affine_sub (c0 t) (c1 t) x0 x).deriv

private theorem dx3_affine_sub (c0 c1 : ℝ → ℝ) (x0 x t : ℝ) :
    dx3 (fun x' t' ↦ c0 t' + c1 t' * (x' - x0)) x t = 0 := by
  rw [dx3_def]
  have hd1 : deriv (fun x' : ℝ ↦ c0 t + c1 t * (x' - x0)) = fun _ ↦ c1 t :=
    funext fun x' ↦ (hasDerivAt_affine_sub (c0 t) (c1 t) x0 x').deriv
  have hd2 : deriv (deriv (fun x' : ℝ ↦ c0 t + c1 t * (x' - x0))) = fun _ ↦ (0 : ℝ) := by
    ext x'; rw [hd1, deriv_const]
  rw [hd2, deriv_const]

private theorem eq_zero_of_continuousOn_hasDerivAt_zero {Λ : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 Λ)) (h0 : f 0 = 0)
    (hderiv : ∀ x ∈ Set.Ioo 0 Λ, HasDerivAt f 0 x) :
    ∀ x ∈ Set.Icc 0 Λ, f x = 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · exact h0
  · have hdiff' : DifferentiableOn ℝ f (Set.Ioo 0 x) := fun z hz ↦
      (hderiv z ⟨hz.1, lt_of_lt_of_le hz.2 hx.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope f hpos (hcont.mono (Set.Icc_subset_Icc_right hx.2)) hdiff'
    rw [(hderiv c ⟨hc.1, lt_of_lt_of_le hc.2 hx.2⟩).deriv, h0, sub_zero, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right (ne_of_gt hpos)

private theorem eq_zero_of_continuousOn_deriv_nonpos {Λ : ℝ} {E E' : ℝ → ℝ}
    (hcont : ContinuousOn E (Set.Icc 0 Λ)) (h0 : E 0 = 0) (hΛ_val : E Λ = 0)
    (hderiv : ∀ x ∈ Set.Ioo 0 Λ, HasDerivAt E (E' x) x)
    (hnonpos : ∀ x ∈ Set.Ioo 0 Λ, E' x ≤ 0) :
    ∀ x ∈ Set.Ioo 0 Λ, E' x = 0 := by
  have hantitone : ∀ {u v : ℝ}, 0 ≤ u → u < v → v ≤ Λ → E v ≤ E u := by
    intro u v hu huv hv
    have hdiff_uv : DifferentiableOn ℝ E (Set.Ioo u v) := fun z hz ↦
      (hderiv z ⟨lt_of_le_of_lt hu hz.1,
        lt_of_lt_of_le hz.2 hv⟩).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope E huv
      (hcont.mono (Set.Icc_subset_Icc hu hv)) hdiff_uv
    have hc_mem : c ∈ Set.Ioo 0 Λ := ⟨lt_of_le_of_lt hu hc.1, lt_of_lt_of_le hc.2 hv⟩
    rw [(hderiv c hc_mem).deriv] at hslope
    have hle0 : (E v - E u) / (v - u) ≤ 0 := by linarith [hnonpos c hc_mem]
    have hpos : 0 < v - u := sub_pos.mpr huv
    have hsub := (div_nonpos_iff.mp hle0).resolve_left
      (fun h ↦ absurd h.2 (not_le_of_gt hpos)) |>.1
    linarith
  intro x hx
  have hev : E =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
    linarith [hantitone le_rfl hz.1 (le_of_lt hz.2), hantitone (le_of_lt hz.1) hz.2 le_rfl]
  have hd0 : deriv E x = 0 := by rw [hev.deriv_eq, deriv_const]
  linarith [(hderiv x hx).deriv]

private theorem eq_zero_at_left_of_Ioo {Λ : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 Λ)) (hopen : ∀ x ∈ Set.Ioo 0 Λ, f x = 0) : f 0 = 0 := by
  by_contra hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont 0 ⟨le_rfl, le_of_lt hΛ⟩ |f 0|
    (abs_pos.mpr hne)
  let z := min (Λ / 2) (δ / 2)
  have hz_pos : 0 < z := lt_min (half_pos hΛ) (half_pos hδ_pos)
  have hz_lt : z < Λ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hΛ)
  have hz_dist : dist z 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
  have hlt := hδ z ⟨le_of_lt hz_pos, le_of_lt hz_lt⟩ hz_dist
  rw [hopen z ⟨hz_pos, hz_lt⟩, Real.dist_eq, zero_sub, abs_neg] at hlt
  exact lt_irrefl _ hlt

private theorem eq_zero_on_Icc_of_Ioo {Λ : ℝ} (hΛ : 0 < Λ) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Icc 0 Λ)) (hopen : ∀ x ∈ Set.Ioo 0 Λ, f x = 0) :
    ∀ x ∈ Set.Icc 0 Λ, f x = 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact eq_zero_at_left_of_Ioo hΛ hcont hopen
  · rcases eq_or_lt_of_le hx.2 with hx_eq | hxΛ
    · have hrev_cont : ContinuousOn (fun y ↦ f (Λ - y)) (Set.Icc 0 Λ) :=
        hcont.comp (continuousOn_const.sub continuousOn_id)
          fun y hy ↦ ⟨sub_nonneg.mpr hy.2, sub_le_self Λ hy.1⟩
      have hrev0 := eq_zero_at_left_of_Ioo hΛ hrev_cont
        fun y hy ↦ hopen (Λ - y) ⟨sub_pos.mpr hy.2, sub_lt_self Λ hy.1⟩
      rw [hx_eq]; simpa using hrev0
    · exact hopen x ⟨hx0, hxΛ⟩

/-! ### Wedge immersion kinematics, symmetric geometry, angles, far-field, and rescaling -/

/-- Power-law vertical displacement or tip distance $\tilde{h}(t) = g (t / t_0)^\eta$ of a solid
wedge with amplitude $g$, characteristic time scale $t_0$, and motion exponent $\eta$. -/
noncomputable def wedgeTipHeight (g t0 η t : ℝ) : ℝ := g * (t / t0) ^ η

theorem wedgeTipHeight_def (g t0 η t : ℝ) : wedgeTipHeight g t0 η t = g * (t / t0) ^ η := by rfl

@[simp, grind =]
theorem wedgeTipHeight_apply (g t0 η t : ℝ) : wedgeTipHeight g t0 η t = g * (t / t0) ^ η := by rfl

/-- At $t = 0$ with non-zero exponent $\eta \neq 0$ (in particular $\eta > 0$), `wedgeTipHeight`
vanishes. -/
theorem wedgeTipHeight_zero (g t0 : ℝ) {η : ℝ} (hη : η ≠ 0) : wedgeTipHeight g t0 η 0 = 0 := by
  rw [wedgeTipHeight_def, zero_div, Real.zero_rpow hη, mul_zero]

/-- At the characteristic time $t = t_0 \neq 0$, `wedgeTipHeight` attains the amplitude $g$. -/
theorem wedgeTipHeight_at_t0 (g : ℝ) {t0 : ℝ} (ht0 : t0 ≠ 0) (η : ℝ) :
    wedgeTipHeight g t0 η t0 = g := by
  rw [wedgeTipHeight_def, div_self ht0, Real.one_rpow, mul_one]

/-- Nonnegativity of `wedgeTipHeight` for $g \ge 0$, $t_0 > 0$, and $t \ge 0$. -/
theorem wedgeTipHeight_nonneg {g t0 : ℝ} (hg : 0 ≤ g) (ht0 : 0 < t0) (η : ℝ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ wedgeTipHeight g t0 η t := by
  rw [wedgeTipHeight_def]
  exact mul_nonneg hg (Real.rpow_nonneg (div_nonneg ht (le_of_lt ht0)) η)

/-- Time derivative of `wedgeTipHeight` whenever $t_0 \neq 0$ and either $t \neq 0$ or
$1 \le \eta$. -/
theorem hasDerivAt_wedgeTipHeight {g t0 η t : ℝ} (ht0 : t0 ≠ 0) (ht : t ≠ 0 ∨ 1 ≤ η) :
    HasDerivAt (wedgeTipHeight g t0 η) (g * η / t0 * (t / t0) ^ (η - 1)) t := by
  have hdiv_ne : t / t0 ≠ 0 ∨ 1 ≤ η := ht.imp (fun h ↦ div_ne_zero h ht0) id
  have h1 : HasDerivAt (fun s : ℝ ↦ s / t0) (1 / t0) t := by
    simpa using (hasDerivAt_id t).div_const t0
  have h2 : HasDerivAt ((fun u : ℝ ↦ u ^ η) ∘ fun s : ℝ ↦ s / t0)
      (η * (t / t0) ^ (η - 1) * (1 / t0)) t := (Real.hasDerivAt_rpow_const hdiv_ne).comp t h1
  convert h2.const_mul g using 1
  · rfl
  · ring

/-- Explicit formula for `deriv (wedgeTipHeight g t0 η) t` when $t_0 \neq 0$ and $t \neq 0$ or
$1 \le \eta$. -/
theorem deriv_wedgeTipHeight {g t0 η t : ℝ} (ht0 : t0 ≠ 0) (ht : t ≠ 0 ∨ 1 ≤ η) :
    deriv (wedgeTipHeight g t0 η) t = g * η / t0 * (t / t0) ^ (η - 1) :=
  (hasDerivAt_wedgeTipHeight ht0 ht).deriv

/-- For $\eta = 1$, `wedgeTipHeight` simplifies identically to $(g / t_0) t$. -/
theorem wedgeTipHeight_one (g t0 t : ℝ) : wedgeTipHeight g t0 1 t = g / t0 * t := by
  rw [wedgeTipHeight_def, Real.rpow_one]; ring

/-- Constant-velocity specialization ($\eta = 1$): the vertical speed of the wedge is $g / t_0$. -/
theorem deriv_wedgeTipHeight_one (g t0 t : ℝ) : deriv (wedgeTipHeight g t0 1) t = g / t0 := by
  have hfun : wedgeTipHeight g t0 1 = fun s : ℝ ↦ 0 + (g / t0) * s := by
    ext s; rw [wedgeTipHeight_one]; ring
  rw [hfun]; exact (hasDerivAt_affine 0 (g / t0) t).deriv

/-- Constant-velocity specialization ($\eta = 1$): the second time derivative vanishes. -/
theorem iteratedDeriv_two_wedgeTipHeight_one (g t0 t : ℝ) :
    (deriv^[2] (wedgeTipHeight g t0 1)) t = 0 := by
  change deriv (deriv (wedgeTipHeight g t0 1)) t = 0
  rw [funext (deriv_wedgeTipHeight_one g t0), deriv_const]

/-- For $\eta = 2$, `wedgeTipHeight` simplifies identically to $(g / t_0^2) t^2$. -/
theorem wedgeTipHeight_two (g t0 t : ℝ) : wedgeTipHeight g t0 2 t = g / t0 ^ 2 * t ^ 2 := by
  rw [wedgeTipHeight_def, Real.rpow_two]; ring

/-- First time derivative of `wedgeTipHeight` in the constant-acceleration case $\eta = 2$. -/
theorem deriv_wedgeTipHeight_two (g t0 t : ℝ) :
    deriv (wedgeTipHeight g t0 2) t = 2 * g / t0 ^ 2 * t := by
  rw [funext (wedgeTipHeight_two g t0)]
  exact (((hasDerivAt_pow 2 t).const_mul (g / t0 ^ 2)).congr_deriv (by ring)).deriv

/-- Constant-acceleration specialization ($\eta = 2$): the second time derivative is $2 g / t_0^2$.
-/
theorem deriv2_wedgeTipHeight_two (g t0 t : ℝ) :
    deriv (deriv (wedgeTipHeight g t0 2)) t = 2 * g / t0 ^ 2 := by
  have hd : deriv (wedgeTipHeight g t0 2) = fun s : ℝ ↦ 0 + (2 * g / t0 ^ 2) * s := by
    ext s; rw [deriv_wedgeTipHeight_two]; ring
  rw [hd]; exact (hasDerivAt_affine 0 (2 * g / t0 ^ 2) t).deriv

/-- Rigid liquid-solid wedge boundary $y = \tilde{h}(t) + \delta |x|$. -/
def wedgeBoundaryY (hTilde : ℝ → ℝ) (δ x t : ℝ) : ℝ := hTilde t + δ * |x|

theorem wedgeBoundaryY_def (hTilde : ℝ → ℝ) (δ x t : ℝ) :
    wedgeBoundaryY hTilde δ x t = hTilde t + δ * |x| := by rfl

@[simp, grind =]
theorem wedgeBoundaryY_apply (hTilde : ℝ → ℝ) (δ x t : ℝ) :
    wedgeBoundaryY hTilde δ x t = hTilde t + δ * |x| := by rfl

/-- Reflection symmetry of the rigid wedge boundary across $x = 0$. -/
theorem wedgeBoundaryY_neg (hTilde : ℝ → ℝ) (δ x t : ℝ) :
    wedgeBoundaryY hTilde δ (-x) t = wedgeBoundaryY hTilde δ x t := by
  rw [wedgeBoundaryY_def, wedgeBoundaryY_def, abs_neg]

/-- At the symmetry axis $x = 0$, the wedge boundary equals $\tilde{h}(t)$. -/
theorem wedgeBoundaryY_zero (hTilde : ℝ → ℝ) (δ t : ℝ) : wedgeBoundaryY hTilde δ 0 t = hTilde t :=
  by simp

/-- Right-half-plane reduction: for $x \ge 0$, `wedgeBoundaryY` equals $\tilde{h}(t) + \delta x$. -/
theorem wedgeBoundaryY_of_nonneg (hTilde : ℝ → ℝ) (δ : ℝ) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    wedgeBoundaryY hTilde δ x t = hTilde t + δ * x := by
  rw [wedgeBoundaryY_def, abs_of_nonneg hx]

/-- Left-half-plane reduction: for $x \le 0$, `wedgeBoundaryY` equals $\tilde{h}(t) - \delta x$. -/
theorem wedgeBoundaryY_of_nonpos (hTilde : ℝ → ℝ) (δ : ℝ) {x : ℝ} (hx : x ≤ 0) (t : ℝ) :
    wedgeBoundaryY hTilde δ x t = hTilde t - δ * x := by
  rw [wedgeBoundaryY_def, abs_of_nonpos hx]; ring

/-- For $x > 0$, the spatial slope of the rigid wedge boundary equals $\delta$. -/
theorem deriv_wedgeBoundaryY_of_pos (hTilde : ℝ → ℝ) (δ : ℝ) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    deriv (fun x' ↦ wedgeBoundaryY hTilde δ x' t) x = δ := by
  have hev : (fun x' ↦ wedgeBoundaryY hTilde δ x' t) =ᶠ[nhds x] fun x' ↦ hTilde t + δ * x' := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with x' hx'
    exact wedgeBoundaryY_of_nonneg hTilde δ (le_of_lt hx') t
  rw [hev.deriv_eq]; exact (hasDerivAt_affine (hTilde t) δ x).deriv

/-- Interior angle $\pi - \theta$ through the liquid phase between wedge and free surface. -/
noncomputable def liquidWedgeAngle (θ : ℝ) : ℝ := Real.pi - θ

theorem liquidWedgeAngle_def (θ : ℝ) : liquidWedgeAngle θ = Real.pi - θ := by rfl

@[simp, grind =]
theorem liquidWedgeAngle_apply (θ : ℝ) : liquidWedgeAngle θ = Real.pi - θ := by rfl

/-- Geometric contact-angle relations at $(x, t)$: $\theta = \tilde{\theta} + \delta$ and
$\tan \tilde{\theta} = -\partial_x h(x, t)$. -/
def IsWedgeInterfaceAngles (h : ℝ → ℝ → ℝ) (θ θTilde δ x t : ℝ) : Prop :=
  θ = θTilde + δ ∧ Real.tan θTilde = -dx1 h x t

theorem isWedgeInterfaceAngles_def (h : ℝ → ℝ → ℝ) (θ θTilde δ x t : ℝ) :
    IsWedgeInterfaceAngles h θ θTilde δ x t = (θ = θTilde + δ ∧ Real.tan θTilde = -dx1 h x t) := by
  rfl

@[simp, grind =]
theorem isWedgeInterfaceAngles_iff (h : ℝ → ℝ → ℝ) (θ θTilde δ x t : ℝ) :
    IsWedgeInterfaceAngles h θ θTilde δ x t ↔ θ = θTilde + δ ∧ Real.tan θTilde = -dx1 h x t := by
  rfl

/-- Eliminating $\tilde{\theta}$ from `IsWedgeInterfaceAngles` yields
$\partial_x h(x, t) = \tan(\delta - \theta)$. -/
theorem dx1_eq_tan_sub_of_isWedgeInterfaceAngles {h : ℝ → ℝ → ℝ} {θ θTilde δ x t : ℝ}
    (hang : IsWedgeInterfaceAngles h θ θTilde δ x t) :
    dx1 h x t = Real.tan (δ - θ) := by
  rw [isWedgeInterfaceAngles_def] at hang
  rcases hang with ⟨hθ, htan⟩
  rw [show θTilde = -(δ - θ) by linarith, Real.tan_neg] at htan; linarith

/-- Small-angle lubrication limit for $\delta = k_1 \varepsilon$ and $\theta = k_2 \varepsilon$:
as $\varepsilon \to 0$, $\tan(k_1 \varepsilon - k_2 \varepsilon) / \varepsilon \to k_1 - k_2$. -/
theorem tendsto_rescaled_contactSlope_small_angle (k1 k2 : ℝ) :
    Filter.Tendsto (fun ε : ℝ ↦ Real.tan (k1 * ε - k2 * ε) / ε)
      (nhdsWithin 0 {0}ᶜ) (nhds (k1 - k2)) := by
  have hcos : Real.cos (0 + (k1 - k2) * 0) ≠ 0 := by simp
  have hlin : HasDerivAt (fun ε : ℝ ↦ 0 + (k1 - k2) * ε) (k1 - k2) 0 :=
    hasDerivAt_affine 0 (k1 - k2) 0
  have htan : HasDerivAt (Real.tan ∘ fun ε : ℝ ↦ 0 + (k1 - k2) * ε) (k1 - k2) 0 := by
    convert (Real.hasDerivAt_tan hcos).comp 0 hlin using 1
    rw [mul_zero, add_zero, Real.cos_zero]; ring
  rw [hasDerivAt_iff_tendsto_slope] at htan
  have heq : (fun ε : ℝ ↦ Real.tan (k1 * ε - k2 * ε) / ε) =
      slope (Real.tan ∘ fun ε : ℝ ↦ 0 + (k1 - k2) * ε) 0 := by
    ext ε; rw [slope_def_field]
    simp only [Function.comp_apply, mul_zero, zero_add, Real.tan_zero, sub_zero]; ring_nf
  rwa [heq]

/-- Two-sided far-field bath condition $h(x, t) \to H$ as $|x| \to \infty$. -/
def IsWedgeFarField (h : ℝ → ℝ → ℝ) (H t : ℝ) : Prop :=
  Filter.Tendsto (fun x ↦ h x t) Filter.atTop (nhds H) ∧
    Filter.Tendsto (fun x ↦ h x t) Filter.atBot (nhds H)

theorem isWedgeFarField_def (h : ℝ → ℝ → ℝ) (H t : ℝ) :
    IsWedgeFarField h H t = (Filter.Tendsto (fun x ↦ h x t) Filter.atTop (nhds H) ∧
      Filter.Tendsto (fun x ↦ h x t) Filter.atBot (nhds H)) := by rfl

@[simp, grind =]
theorem isWedgeFarField_iff (h : ℝ → ℝ → ℝ) (H t : ℝ) :
    IsWedgeFarField h H t ↔ Filter.Tendsto (fun x ↦ h x t) Filter.atTop (nhds H) ∧
      Filter.Tendsto (fun x ↦ h x t) Filter.atBot (nhds H) := by rfl

/-- Equivalence of `IsWedgeFarField` with convergence along `Filter.comap abs Filter.atTop`. -/
theorem isWedgeFarField_iff_comap_abs (h : ℝ → ℝ → ℝ) (H t : ℝ) :
    IsWedgeFarField h H t ↔
      Filter.Tendsto (fun x ↦ h x t) (Filter.comap abs Filter.atTop) (nhds H) := by
  rw [isWedgeFarField_def, ← Filter.tendsto_sup, sup_comm, Filter.comap_abs_atTop]

/-- Under $y$-axis reflection symmetry $h(-x, t) = h(x, t)$, the right-half-line limit
$h(x, t) \to H$ as $x \to +\infty$ implies `IsWedgeFarField`. -/
theorem isWedgeFarField_of_even {h : ℝ → ℝ → ℝ} {H t : ℝ}
    (heven : ∀ x : ℝ, h (-x) t = h x t)
    (htop : Filter.Tendsto (fun x ↦ h x t) Filter.atTop (nhds H)) :
    IsWedgeFarField h H t :=
  ⟨htop, (htop.comp Filter.tendsto_neg_atBot_atTop).congr heven⟩

/-- Nondimensional wedge tip height $\overline{\tilde{h}}(t) = \tilde{h}(t) / H$. -/
noncomputable def wedgeRescaledTip (H : ℝ) (hTilde : ℝ → ℝ) (t : ℝ) : ℝ := hTilde t / H

theorem wedgeRescaledTip_def (H : ℝ) (hTilde : ℝ → ℝ) (t : ℝ) :
    wedgeRescaledTip H hTilde t = hTilde t / H := by rfl

@[simp, grind =]
theorem wedgeRescaledTip_apply (H : ℝ) (hTilde : ℝ → ℝ) (t : ℝ) :
    wedgeRescaledTip H hTilde t = hTilde t / H := by rfl

/-- Nondimensional wedge immersion time scale $\overline{t}_0 = \varepsilon^3 \sigma_{1e} t_0 /
(L \mu)$. -/
noncomputable def wedgeRescaledTimeScale (ε σ1e L μ t0 : ℝ) : ℝ :=
  ε ^ 3 * σ1e * t0 / (L * μ)

theorem wedgeRescaledTimeScale_def (ε σ1e L μ t0 : ℝ) :
    wedgeRescaledTimeScale ε σ1e L μ t0 = ε ^ 3 * σ1e * t0 / (L * μ) := by rfl

@[simp, grind =]
theorem wedgeRescaledTimeScale_apply (ε σ1e L μ t0 : ℝ) :
    wedgeRescaledTimeScale ε σ1e L μ t0 = ε ^ 3 * σ1e * t0 / (L * μ) := by rfl

/-- Thin-film wedge angle scaling $\delta = k_1 \varepsilon$. -/
def wedgeAngleRescaling (k1 ε : ℝ) : ℝ := k1 * ε

theorem wedgeAngleRescaling_def (k1 ε : ℝ) : wedgeAngleRescaling k1 ε = k1 * ε := by rfl

@[simp, grind =]
theorem wedgeAngleRescaling_apply (k1 ε : ℝ) : wedgeAngleRescaling k1 ε = k1 * ε := by rfl

/-- Scale invariance of `wedgeTipHeight` under $\overline{\tilde{h}} = \tilde{h} / H$,
$\overline{t} = \varepsilon^3 \sigma_{1e} t / (L \mu)$, and
$\overline{t}_0 = \varepsilon^3 \sigma_{1e} t_0 / (L \mu)$. -/
theorem wedgeRescaledTip_wedgeTipHeight {H g ε σ1e L μ t0 η t tBar : ℝ}
    (hε : ε ≠ 0) (hσ1e : σ1e ≠ 0) (hL : L ≠ 0) (hμ : μ ≠ 0)
    (htBar : tBar = ε ^ 3 * σ1e * t / (L * μ)) :
    wedgeRescaledTip H (wedgeTipHeight g t0 η) t =
      wedgeTipHeight (g / H) (wedgeRescaledTimeScale ε σ1e L μ t0) η tBar := by
  rw [wedgeRescaledTip_def, wedgeTipHeight_def, wedgeTipHeight_def,
    wedgeRescaledTimeScale_def, htBar]
  have hnum : ε ^ 3 * σ1e ≠ 0 := mul_ne_zero (pow_ne_zero 3 hε) hσ1e
  have hden : L * μ ≠ 0 := mul_ne_zero hL hμ
  rw [div_div_div_cancel_right₀ hden, mul_div_mul_left t t0 hnum, div_mul_eq_mul_div]

/-- Under $x = L \overline{x}$, $H = \varepsilon L$, $\overline{\tilde{h}} = \tilde{h} / H$, and
$\delta = k_1 \varepsilon$, `wedgeBoundaryY` divided by $H$ becomes
$\overline{\tilde{h}}(t) + k_1 |\overline{x}|$. -/
theorem wedgeBoundaryY_rescaled (hTilde : ℝ → ℝ) {H ε L k1 xBar t : ℝ}
    (hH : H = ε * L) (hH_ne : H ≠ 0) (hL_pos : 0 ≤ L) :
    wedgeBoundaryY hTilde (wedgeAngleRescaling k1 ε) (L * xBar) t / H =
      wedgeRescaledTip H hTilde t + k1 * |xBar| := by
  rw [wedgeBoundaryY_def, wedgeAngleRescaling_def, wedgeRescaledTip_def, abs_mul,
    abs_of_nonneg hL_pos, add_div]
  congr 1; apply mul_right_cancel₀ hH_ne
  rw [div_mul_cancel₀ _ hH_ne, hH]; ring

/-! ### Classical Navier-slip thin-film wedge equations -/

/-- Classical Navier-slip thin-film depth flux $(h / 3 + 1 / \beta) h^2 \partial_x^3 h$ in the
absence of interfacial density gradients. -/
noncomputable def classicalSlipDepthFlux (hval hxxx β : ℝ) : ℝ :=
  (hval / 3 + 1 / β) * hval ^ 2 * hxxx

theorem classicalSlipDepthFlux_def (hval hxxx β : ℝ) :
    classicalSlipDepthFlux hval hxxx β = (hval / 3 + 1 / β) * hval ^ 2 * hxxx := by rfl

@[simp, grind =]
theorem classicalSlipDepthFlux_apply (hval hxxx β : ℝ) :
    classicalSlipDepthFlux hval hxxx β = (hval / 3 + 1 / β) * hval ^ 2 * hxxx := by rfl

/-- Consistency of `classicalSlipDepthFlux` with `thinFilmDepthFlux` when $\partial_x \zeta_1 =
\partial_x \zeta_2 = 0$. -/
theorem classicalSlipDepthFlux_eq_thinFilmDepthFlux (hval hxxx a β : ℝ) :
    classicalSlipDepthFlux hval hxxx β = thinFilmDepthFlux hval hxxx 0 0 a β := by
  rw [classicalSlipDepthFlux_def, thinFilmDepthFlux_def]; ring

/-- Decomposition of `classicalSlipDepthFlux` into `noSlipDepthFlux` plus $\frac{1}{\beta}$ times
`largeSlipDepthFlux` at zero Marangoni gradients. -/
theorem classicalSlipDepthFlux_eq_noSlip_add_largeSlip (hval hxxx a β : ℝ) :
    classicalSlipDepthFlux hval hxxx β =
      noSlipDepthFlux hval hxxx 0 + (1 / β) * largeSlipDepthFlux hval hxxx 0 0 a := by
  rw [classicalSlipDepthFlux_eq_thinFilmDepthFlux hval hxxx a β,
    thinFilmDepthFlux_eq_noSlip_add_largeSlip]

/-- Classical slip thin-film free-boundary problem for a solid wedge entering a flat liquid film on
$x > \Lambda(t)$. -/
def IsClassicalWedgeFlow (h : ℝ → ℝ → ℝ) (Λ A : ℝ → ℝ) (β t0 η k1 k2 : ℝ) : Prop :=
  (∀ t > 0, ∀ x > Λ t,
    dt1 h x t + deriv (fun x' ↦ classicalSlipDepthFlux (h x' t) (dx3 h x' t) β) x = 0) ∧
    (∀ t > 0, h (Λ t) t = (1 - (t / t0) ^ η) + k1 * Λ t ∧ dx1 h (Λ t) t = k1 - k2) ∧
    (∀ x ≥ Λ 0, h x 0 = 1) ∧ (∀ t > 0, h (Λ t) t * dx3 h (Λ t) t = A t)

theorem isClassicalWedgeFlow_def (h : ℝ → ℝ → ℝ) (Λ A : ℝ → ℝ) (β t0 η k1 k2 : ℝ) :
    IsClassicalWedgeFlow h Λ A β t0 η k1 k2 =
      ((∀ t > 0, ∀ x > Λ t,
          dt1 h x t + deriv (fun x' ↦ classicalSlipDepthFlux (h x' t) (dx3 h x' t) β) x = 0) ∧
        (∀ t > 0, h (Λ t) t = (1 - (t / t0) ^ η) + k1 * Λ t ∧ dx1 h (Λ t) t = k1 - k2) ∧
        (∀ x ≥ Λ 0, h x 0 = 1) ∧ (∀ t > 0, h (Λ t) t * dx3 h (Λ t) t = A t)) := by rfl

@[simp, grind =]
theorem isClassicalWedgeFlow_iff (h : ℝ → ℝ → ℝ) (Λ A : ℝ → ℝ) (β t0 η k1 k2 : ℝ) :
    IsClassicalWedgeFlow h Λ A β t0 η k1 k2 ↔
      (∀ t > 0, ∀ x > Λ t,
        dt1 h x t + deriv (fun x' ↦ classicalSlipDepthFlux (h x' t) (dx3 h x' t) β) x = 0) ∧
        (∀ t > 0, h (Λ t) t = (1 - (t / t0) ^ η) + k1 * Λ t ∧ dx1 h (Λ t) t = k1 - k2) ∧
        (∀ x ≥ Λ 0, h x 0 = 1) ∧ (∀ t > 0, h (Λ t) t * dx3 h (Λ t) t = A t) := by rfl

/-- When $\partial_x \zeta_1$ and $\partial_x \zeta_2$ vanish in a neighborhood of $x$, the mass
conservation equation of `IsSmallSlipThinFilmPDE` reduces to the classical slip thin-film PDE. -/
theorem classical_pde_of_isSmallSlipThinFilmPDE_zero_marangoni
    {h ζ1 ζ2 : ℝ → ℝ → ℝ} {lam1 g a β d1 b1 x t : ℝ}
    (hζ1 : ∀ᶠ x' in nhds x, dx1 ζ1 x' t = 0) (hζ2 : ∀ᶠ x' in nhds x, dx1 ζ2 x' t = 0)
    (hpde : IsSmallSlipThinFilmPDE h ζ1 ζ2 lam1 g a β d1 b1 x t) :
    dt1 h x t + deriv (fun x' ↦ classicalSlipDepthFlux (h x' t) (dx3 h x' t) β) x = 0 := by
  rw [IsSmallSlipThinFilmPDE_def] at hpde
  have hev : (fun x' ↦ thinFilmDepthFlux (h x' t) (dx3 h x' t)
      (dx1 ζ1 x' t) (dx1 ζ2 x' t) a β) =ᶠ[nhds x]
      fun x' ↦ classicalSlipDepthFlux (h x' t) (dx3 h x' t) β := by
    filter_upwards [hζ1, hζ2] with x' hx1 hx2
    rw [hx1, hx2, ← classicalSlipDepthFlux_eq_thinFilmDepthFlux]
  have h1 := hpde.1; rwa [hev.deriv_eq] at h1

/-! ### Shikhmurzaev's outer-inner wedge thin-film and inner channel equations -/

/-- Nondimensional vertical channel gap $\tilde{h}(t) + k_1 x$ on $x \ge 0$. -/
def wedgeGap (hTilde : ℝ → ℝ) (k1 x t : ℝ) : ℝ := hTilde t + k1 * x

theorem wedgeGap_def (hTilde : ℝ → ℝ) (k1 x t : ℝ) :
    wedgeGap hTilde k1 x t = hTilde t + k1 * x := by rfl

@[simp, grind =]
theorem wedgeGap_apply (hTilde : ℝ → ℝ) (k1 x t : ℝ) :
    wedgeGap hTilde k1 x t = hTilde t + k1 * x := by rfl

/-- On $x \ge 0$, `wedgeGap` coincides with `wedgeBoundaryY`. -/
theorem wedgeGap_eq_wedgeBoundaryY_of_nonneg (hTilde : ℝ → ℝ) (k1 : ℝ) {x : ℝ} (hx : 0 ≤ x)
    (t : ℝ) : wedgeGap hTilde k1 x t = wedgeBoundaryY hTilde k1 x t :=
  (wedgeBoundaryY_of_nonneg hTilde k1 hx t).symm

/-- Spatial derivative of `wedgeGap`: $\partial_x (\tilde{h}(t) + k_1 x) = k_1$. -/
theorem hasDerivAt_wedgeGap (hTilde : ℝ → ℝ) (k1 x t : ℝ) :
    HasDerivAt (fun x' ↦ wedgeGap hTilde k1 x' t) k1 x :=
  hasDerivAt_affine (hTilde t) k1 x

/-- First inner-channel ODE coefficient $\tilde{r}_1(x, t)$. -/
noncomputable def wedgeInnerR1 (hTilde : ℝ → ℝ) (β k1 x t : ℝ) : ℝ :=
  wedgeGap hTilde k1 x t * (1 / β + (1 / 6) * wedgeGap hTilde k1 x t)

theorem wedgeInnerR1_def (hTilde : ℝ → ℝ) (β k1 x t : ℝ) :
    wedgeInnerR1 hTilde β k1 x t =
      wedgeGap hTilde k1 x t * (1 / β + (1 / 6) * wedgeGap hTilde k1 x t) := by rfl

@[simp, grind =]
theorem wedgeInnerR1_apply (hTilde : ℝ → ℝ) (β k1 x t : ℝ) :
    wedgeInnerR1 hTilde β k1 x t =
      (hTilde t + k1 * x) * (1 / β + (1 / 6) * (hTilde t + k1 * x)) := by rfl

/-- Strict positivity of $\tilde{r}_1(x, t)$ whenever $\beta > 0$ and `wedgeGap` is positive. -/
theorem wedgeInnerR1_pos {hTilde : ℝ → ℝ} {β k1 x t : ℝ} (hβ : 0 < β)
    (hgap : 0 < wedgeGap hTilde k1 x t) : 0 < wedgeInnerR1 hTilde β k1 x t := by
  rw [wedgeInnerR1_def]
  exact mul_pos hgap (add_pos (one_div_pos.mpr hβ) (mul_pos (by norm_num) hgap))

/-- Second inner-channel ODE coefficient $\tilde{r}_2(x, t)$. -/
noncomputable def wedgeInnerR2 (hTilde : ℝ → ℝ) (β k1 x t : ℝ) : ℝ :=
  k1 * (1 / β + (1 / 3) * wedgeGap hTilde k1 x t)

theorem wedgeInnerR2_def (hTilde : ℝ → ℝ) (β k1 x t : ℝ) :
    wedgeInnerR2 hTilde β k1 x t = k1 * (1 / β + (1 / 3) * wedgeGap hTilde k1 x t) := by rfl

@[simp, grind =]
theorem wedgeInnerR2_apply (hTilde : ℝ → ℝ) (β k1 x t : ℝ) :
    wedgeInnerR2 hTilde β k1 x t = k1 * (1 / β + (1 / 3) * (hTilde t + k1 * x)) := by rfl

/-- Exact spatial derivative relation $\partial_x \tilde{r}_1(x, t) = \tilde{r}_2(x, t)$. -/
theorem hasDerivAt_wedgeInnerR1 (hTilde : ℝ → ℝ) (β k1 x t : ℝ) :
    HasDerivAt (fun x' ↦ wedgeInnerR1 hTilde β k1 x' t)
      (wedgeInnerR2 hTilde β k1 x t) x := by
  have hg := hasDerivAt_wedgeGap hTilde k1 x t
  have hg2 : HasDerivAt (fun x' ↦ 1 / β + (1 / 6) * wedgeGap hTilde k1 x' t)
      ((1 / 6) * k1) x := by
    convert (hasDerivAt_const x (1 / β)).add (hg.const_mul (1 / 6)) using 1; ring
  convert hg.mul hg2 using 1
  · rfl
  · rw [wedgeInnerR2_def]; ring

/-- Inner-channel Marangoni forcing term $F(\partial_x^2 \zeta_2, \partial_x \zeta_2)$. -/
noncomputable def wedgeInnerForcing (hTilde : ℝ → ℝ) (a β k1 ζ2x ζ2xx x t : ℝ) : ℝ :=
  -(a / (2 * β)) * (k1 * ζ2x + wedgeGap hTilde k1 x t * ζ2xx)

theorem wedgeInnerForcing_def (hTilde : ℝ → ℝ) (a β k1 ζ2x ζ2xx x t : ℝ) :
    wedgeInnerForcing hTilde a β k1 ζ2x ζ2xx x t =
      -(a / (2 * β)) * (k1 * ζ2x + wedgeGap hTilde k1 x t * ζ2xx) := by rfl

@[simp, grind =]
theorem wedgeInnerForcing_apply (hTilde : ℝ → ℝ) (a β k1 ζ2x ζ2xx x t : ℝ) :
    wedgeInnerForcing hTilde a β k1 ζ2x ζ2xx x t =
      -(a / (2 * β)) * (k1 * ζ2x + (hTilde t + k1 * x) * ζ2xx) := by rfl

/-- Shikhmurzaev's contact-point boundary conditions at $x = \Lambda(t)$ for the solid wedge
entering a liquid film: modified triple-junction flux balance with coefficient $-\frac{1}{2}$ on
$h \partial_x^3 h$, dynamic Young equation, proportional surface-density relation, and geometric
contact height $h = (1 - (t / t_0)^\eta) + k_1 x$. -/
def IsWedgeContactBC (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 t0 η k1 x t : ℝ) : Prop :=
  -(1 / 2) * h x t * dx3 h x t + c1 * dx1 ζ1 x t + c2 * dx1 ζ2 x t = 0 ∧
    ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
    m * ζ1 x t = ζ2 x t ∧
    h x t = (1 - (t / t0) ^ η) + k1 * x

theorem isWedgeContactBC_def (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 t0 η k1 x t : ℝ) :
    IsWedgeContactBC h ζ1 ζ2 a b m c1 c2 t0 η k1 x t =
      (-(1 / 2) * h x t * dx3 h x t + c1 * dx1 ζ1 x t + c2 * dx1 ζ2 x t = 0 ∧
        ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
        m * ζ1 x t = ζ2 x t ∧
        h x t = (1 - (t / t0) ^ η) + k1 * x) := by rfl

@[simp, grind =]
theorem isWedgeContactBC_iff (h ζ1 ζ2 : ℝ → ℝ → ℝ) (a b m c1 c2 t0 η k1 x t : ℝ) :
    IsWedgeContactBC h ζ1 ζ2 a b m c1 c2 t0 η k1 x t ↔
      -(1 / 2) * h x t * dx3 h x t + c1 * dx1 ζ1 x t + c2 * dx1 ζ2 x t = 0 ∧
        ζ1 x t + a * ζ2 x t + (1 / 2) * (dx1 h x t) ^ 2 = b ∧
        m * ζ1 x t = ζ2 x t ∧
        h x t = (1 - (t / t0) ^ η) + k1 * x := by rfl

/-- Contact-point velocity-continuity matching condition $A = h \partial_x^3 h - \partial_x
\zeta_1$ at $x = \Lambda(t)$ connecting the inner channel shear variable $A$ to the outer
thin-film profile. -/
def IsWedgeVelocityMatch (h ζ1 A : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  A x t = h x t * dx3 h x t - dx1 ζ1 x t

theorem isWedgeVelocityMatch_def (h ζ1 A : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsWedgeVelocityMatch h ζ1 A x t = (A x t = h x t * dx3 h x t - dx1 ζ1 x t) := by rfl

@[simp, grind =]
theorem isWedgeVelocityMatch_iff (h ζ1 A : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsWedgeVelocityMatch h ζ1 A x t ↔ A x t = h x t * dx3 h x t - dx1 ζ1 x t := by rfl

/-- First inner-region ODE on $x \in (0, \Lambda(t))$ expressing depth-averaged mass conservation
beneath the descending solid wedge:
$\tilde{r}_1 \partial_x A + \tilde{r}_2 A + F(\partial_x^2 \zeta_2, \partial_x \zeta_2) +
\partial_t \tilde{h} = 0$. -/
def IsWedgeInnerA1 (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (a β k1 x t : ℝ) : Prop :=
  wedgeInnerR1 hTilde β k1 x t * dx1 A x t + wedgeInnerR2 hTilde β k1 x t * A x t +
    wedgeInnerForcing hTilde a β k1 (dx1 ζ2 x t) (dx2 ζ2 x t) x t + deriv hTilde t = 0

theorem isWedgeInnerA1_def (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (a β k1 x t : ℝ) :
    IsWedgeInnerA1 hTilde A ζ2 a β k1 x t =
      (wedgeInnerR1 hTilde β k1 x t * dx1 A x t + wedgeInnerR2 hTilde β k1 x t * A x t +
        wedgeInnerForcing hTilde a β k1 (dx1 ζ2 x t) (dx2 ζ2 x t) x t + deriv hTilde t = 0) := by
  rfl

@[simp, grind =]
theorem isWedgeInnerA1_iff (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (a β k1 x t : ℝ) :
    IsWedgeInnerA1 hTilde A ζ2 a β k1 x t ↔
      wedgeInnerR1 hTilde β k1 x t * dx1 A x t + wedgeInnerR2 hTilde β k1 x t * A x t +
        wedgeInnerForcing hTilde a β k1 (dx1 ζ2 x t) (dx2 ζ2 x t) x t + deriv hTilde t = 0 := by
  rfl

/-- Second inner-region ODE on $x \in (0, \Lambda(t))$ governing relaxation and interfacial
transport of the liquid-solid surface density $\zeta_2$ beneath the wedge. -/
def IsWedgeInnerZeta (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (lam2 a β d2 k1 x t : ℝ) : Prop :=
  -ζ2 x t = lam2 * deriv (fun x' ↦
    -(1 / 4) * (wedgeGap hTilde k1 x' t) ^ 2 * (2 * A x' t / wedgeGap hTilde k1 x' t) +
      (wedgeGap hTilde k1 x' t + 1 / β) * A x' t - (a / (2 * β) + d2) * dx1 ζ2 x' t) x

theorem isWedgeInnerZeta_def (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (lam2 a β d2 k1 x t : ℝ) :
    IsWedgeInnerZeta hTilde A ζ2 lam2 a β d2 k1 x t =
      (-ζ2 x t = lam2 * deriv (fun x' ↦
        -(1 / 4) * (wedgeGap hTilde k1 x' t) ^ 2 * (2 * A x' t / wedgeGap hTilde k1 x' t) +
          (wedgeGap hTilde k1 x' t + 1 / β) * A x' t -
          (a / (2 * β) + d2) * dx1 ζ2 x' t) x) := by rfl

@[simp, grind =]
theorem isWedgeInnerZeta_iff (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (lam2 a β d2 k1 x t : ℝ) :
    IsWedgeInnerZeta hTilde A ζ2 lam2 a β d2 k1 x t ↔
      -ζ2 x t = lam2 * deriv (fun x' ↦
        -(1 / 4) * (wedgeGap hTilde k1 x' t) ^ 2 * (2 * A x' t / wedgeGap hTilde k1 x' t) +
          (wedgeGap hTilde k1 x' t + 1 / β) * A x' t -
          (a / (2 * β) + d2) * dx1 ζ2 x' t) x := by rfl

/-- Simplified inner interfacial flux bracket
$\big(\frac{1}{2}(\tilde{h}(t) + k_1 x) + \frac{1}{\beta}\big) A(x, t) -
\big(\frac{a}{2 \beta} + d_2\big) \partial_x \zeta_2(x, t)$ inside `IsWedgeInnerZeta` when the
wedge gap is non-zero. -/
noncomputable def wedgeInnerZetaFlux (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ)
    (a β d2 k1 x t : ℝ) : ℝ :=
  ((1 / 2) * wedgeGap hTilde k1 x t + 1 / β) * A x t - (a / (2 * β) + d2) * dx1 ζ2 x t

theorem wedgeInnerZetaFlux_def (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (a β d2 k1 x t : ℝ) :
    wedgeInnerZetaFlux hTilde A ζ2 a β d2 k1 x t =
      ((1 / 2) * wedgeGap hTilde k1 x t + 1 / β) * A x t -
        (a / (2 * β) + d2) * dx1 ζ2 x t := by rfl

@[simp, grind =]
theorem wedgeInnerZetaFlux_apply (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (a β d2 k1 x t : ℝ) :
    wedgeInnerZetaFlux hTilde A ζ2 a β d2 k1 x t =
      ((1 / 2) * (hTilde t + k1 * x) + 1 / β) * A x t -
        (a / (2 * β) + d2) * dx1 ζ2 x t := by rfl

/-- Whenever `wedgeGap hTilde k1 x t ≠ 0`, the bracket differentiated in `IsWedgeInnerZeta`
simplifies identically to `wedgeInnerZetaFlux`. -/
theorem wedgeInnerZeta_bracket_eq_flux {hTilde : ℝ → ℝ} (A ζ2 : ℝ → ℝ → ℝ)
    (a β d2 k1 : ℝ) {x t : ℝ} (hgap : wedgeGap hTilde k1 x t ≠ 0) :
    -(1 / 4) * (wedgeGap hTilde k1 x t) ^ 2 * (2 * A x t / wedgeGap hTilde k1 x t) +
        (wedgeGap hTilde k1 x t + 1 / β) * A x t - (a / (2 * β) + d2) * dx1 ζ2 x t =
      wedgeInnerZetaFlux hTilde A ζ2 a β d2 k1 x t := by
  have hcancel : (wedgeGap hTilde k1 x t) ^ 2 * (2 * A x t / wedgeGap hTilde k1 x t) =
      2 * wedgeGap hTilde k1 x t * A x t := by
    rw [sq, mul_assoc, mul_div_cancel₀ _ hgap]
    ring
  rw [wedgeInnerZetaFlux_def, mul_assoc, hcancel]
  ring

/-- On any spatial neighborhood where `wedgeGap hTilde k1 x' t ≠ 0`, `IsWedgeInnerZeta` is
equivalent to $-\zeta_2 = \lambda_2 \partial_x (\mathrm{wedgeInnerZetaFlux})$. -/
theorem isWedgeInnerZeta_iff_flux {hTilde : ℝ → ℝ} {A ζ2 : ℝ → ℝ → ℝ}
    {lam2 a β d2 k1 x t : ℝ} (hgap : ∀ᶠ x' in nhds x, wedgeGap hTilde k1 x' t ≠ 0) :
    IsWedgeInnerZeta hTilde A ζ2 lam2 a β d2 k1 x t ↔
      -ζ2 x t = lam2 * deriv (fun x' ↦ wedgeInnerZetaFlux hTilde A ζ2 a β d2 k1 x' t) x := by
  have hev : (fun x' ↦
      -(1 / 4) * (wedgeGap hTilde k1 x' t) ^ 2 * (2 * A x' t / wedgeGap hTilde k1 x' t) +
        (wedgeGap hTilde k1 x' t + 1 / β) * A x' t - (a / (2 * β) + d2) * dx1 ζ2 x' t) =ᶠ[nhds x]
      fun x' ↦ wedgeInnerZetaFlux hTilde A ζ2 a β d2 k1 x' t := by
    filter_upwards [hgap] with x' hx'
    exact wedgeInnerZeta_bracket_eq_flux A ζ2 a β d2 k1 hx'
  rw [isWedgeInnerZeta_def, hev.deriv_eq]

/-- Symmetry boundary conditions $A(0, t) = 0$ and $\partial_x \zeta_2(0, t) = 0$ at the wedge
apex $x = 0$ induced by $u(0, y, t) = 0$ and reflection symmetry across the $y$-axis. -/
def IsWedgeSymmetryBC (A ζ2 : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  A 0 t = 0 ∧ dx1 ζ2 0 t = 0

theorem isWedgeSymmetryBC_def (A ζ2 : ℝ → ℝ → ℝ) (t : ℝ) :
    IsWedgeSymmetryBC A ζ2 t = (A 0 t = 0 ∧ dx1 ζ2 0 t = 0) := by rfl

@[simp, grind =]
theorem isWedgeSymmetryBC_iff (A ζ2 : ℝ → ℝ → ℝ) (t : ℝ) :
    IsWedgeSymmetryBC A ζ2 t ↔ A 0 t = 0 ∧ dx1 ζ2 0 t = 0 := by rfl

/-- Complete coupled Shikhmurzaev thin-film and inner-channel equations at time $t$ for a solid
wedge entering a liquid film: outer `IsSmallSlipThinFilmPDE` on $x > \Lambda(t)$, contact-point
boundary conditions `IsWedgeContactBC` and velocity matching `IsWedgeVelocityMatch` at
$x = \Lambda(t)$, inner coupled ODEs `IsWedgeInnerA1` and `IsWedgeInnerZeta` on
$(0, \Lambda(t))$, and apex symmetry `IsWedgeSymmetryBC` at $x = 0$. -/
def IsShikhmurzaevWedgeFlow (h ζ1 ζ2 A : ℝ → ℝ → ℝ) (Λ hTilde : ℝ → ℝ)
    (lam1 lam2 g a b m β d1 d2 b1 c1 c2 t0 η k1 t : ℝ) : Prop :=
  (∀ x > Λ t, IsSmallSlipThinFilmPDE h ζ1 ζ2 lam1 g a β d1 b1 x t) ∧
    IsWedgeContactBC h ζ1 ζ2 a b m c1 c2 t0 η k1 (Λ t) t ∧
    IsWedgeVelocityMatch h ζ1 A (Λ t) t ∧
    (∀ x ∈ Set.Ioo 0 (Λ t), IsWedgeInnerA1 hTilde A ζ2 a β k1 x t) ∧
    (∀ x ∈ Set.Ioo 0 (Λ t), IsWedgeInnerZeta hTilde A ζ2 lam2 a β d2 k1 x t) ∧
    IsWedgeSymmetryBC A ζ2 t

theorem isShikhmurzaevWedgeFlow_def (h ζ1 ζ2 A : ℝ → ℝ → ℝ) (Λ hTilde : ℝ → ℝ)
    (lam1 lam2 g a b m β d1 d2 b1 c1 c2 t0 η k1 t : ℝ) :
    IsShikhmurzaevWedgeFlow h ζ1 ζ2 A Λ hTilde lam1 lam2 g a b m β d1 d2 b1 c1 c2 t0 η k1 t =
      ((∀ x > Λ t, IsSmallSlipThinFilmPDE h ζ1 ζ2 lam1 g a β d1 b1 x t) ∧
        IsWedgeContactBC h ζ1 ζ2 a b m c1 c2 t0 η k1 (Λ t) t ∧
        IsWedgeVelocityMatch h ζ1 A (Λ t) t ∧
        (∀ x ∈ Set.Ioo 0 (Λ t), IsWedgeInnerA1 hTilde A ζ2 a β k1 x t) ∧
        (∀ x ∈ Set.Ioo 0 (Λ t), IsWedgeInnerZeta hTilde A ζ2 lam2 a β d2 k1 x t) ∧
        IsWedgeSymmetryBC A ζ2 t) := by rfl

@[simp, grind =]
theorem isShikhmurzaevWedgeFlow_iff (h ζ1 ζ2 A : ℝ → ℝ → ℝ) (Λ hTilde : ℝ → ℝ)
    (lam1 lam2 g a b m β d1 d2 b1 c1 c2 t0 η k1 t : ℝ) :
    IsShikhmurzaevWedgeFlow h ζ1 ζ2 A Λ hTilde lam1 lam2 g a b m β d1 d2 b1 c1 c2 t0 η k1 t ↔
      (∀ x > Λ t, IsSmallSlipThinFilmPDE h ζ1 ζ2 lam1 g a β d1 b1 x t) ∧
        IsWedgeContactBC h ζ1 ζ2 a b m c1 c2 t0 η k1 (Λ t) t ∧
        IsWedgeVelocityMatch h ζ1 A (Λ t) t ∧
        (∀ x ∈ Set.Ioo 0 (Λ t), IsWedgeInnerA1 hTilde A ζ2 a β k1 x t) ∧
        (∀ x ∈ Set.Ioo 0 (Λ t), IsWedgeInnerZeta hTilde A ζ2 lam2 a β d2 k1 x t) ∧
        IsWedgeSymmetryBC A ζ2 t := by rfl

/-! ### 2D inner-channel Poiseuille derivation, first integral, and BVP uniqueness -/

/-- Quadratic horizontal velocity $u(y) = -(A / H_w) y (y - H_w) + \frac{1}{\beta}(A -
\frac{a}{2} \zeta_{2x})$ across the inner wedge channel $y \in [0, H_w]$ of height $H_w$. -/
noncomputable def wedgeChannelVel (Hw Aval ζ2x a β y : ℝ) : ℝ :=
  -(Aval / Hw) * y * (y - Hw) + (1 / β) * (Aval - (a / 2) * ζ2x)

theorem wedgeChannelVel_def (Hw Aval ζ2x a β y : ℝ) :
    wedgeChannelVel Hw Aval ζ2x a β y =
      -(Aval / Hw) * y * (y - Hw) + (1 / β) * (Aval - (a / 2) * ζ2x) := by rfl

@[simp, grind =]
theorem wedgeChannelVel_apply (Hw Aval ζ2x a β y : ℝ) :
    wedgeChannelVel Hw Aval ζ2x a β y =
      -(Aval / Hw) * y * (y - Hw) + (1 / β) * (Aval - (a / 2) * ζ2x) := by rfl

/-- Exact vertical derivative of `wedgeChannelVel`:
$\partial_y u(y) = -(A / H_w) (2 y - H_w)$. -/
theorem hasDerivAt_wedgeChannelVel (Hw Aval ζ2x a β y : ℝ) :
    HasDerivAt (wedgeChannelVel Hw Aval ζ2x a β) (-(Aval / Hw) * (2 * y - Hw)) y := by
  have hpoly : wedgeChannelVel Hw Aval ζ2x a β =
      fun y' : ℝ ↦ -(Aval / Hw) * y' ^ 2 + (Aval / Hw) * Hw * y' +
        (1 / β) * (Aval - (a / 2) * ζ2x) := by
    ext y'; rw [wedgeChannelVel_def]; ring
  rw [hpoly]
  have h1 : HasDerivAt (fun y' : ℝ ↦ -(Aval / Hw) * y' ^ 2)
      (-(Aval / Hw) * (2 * y ^ 1)) y := (hasDerivAt_pow 2 y).const_mul (-(Aval / Hw))
  have h2 : HasDerivAt (fun y' : ℝ ↦ (Aval / Hw) * Hw * y') ((Aval / Hw) * Hw * 1) y :=
    (hasDerivAt_id y).const_mul ((Aval / Hw) * Hw)
  have h3 : HasDerivAt (fun _ : ℝ ↦ (1 / β) * (Aval - (a / 2) * ζ2x)) 0 y :=
    hasDerivAt_const y _
  convert (h1.add h2).add h3 using 1
  ring

/-- First vertical derivative formula for `wedgeChannelVel`. -/
theorem deriv_wedgeChannelVel (Hw Aval ζ2x a β y : ℝ) :
    deriv (wedgeChannelVel Hw Aval ζ2x a β) y = -(Aval / Hw) * (2 * y - Hw) :=
  (hasDerivAt_wedgeChannelVel Hw Aval ζ2x a β y).deriv

/-- Second vertical derivative $\partial_y^2 u(y) = -2 A / H_w$ of `wedgeChannelVel`, recovering
the inner-channel horizontal pressure gradient $\partial_x p = -2 A / (\tilde{h} + k_1 x)$
appearing in `IsWedgeInnerZeta`. -/
theorem deriv2_wedgeChannelVel (Hw Aval ζ2x a β y : ℝ) :
    deriv (deriv (wedgeChannelVel Hw Aval ζ2x a β)) y = -2 * Aval / Hw := by
  have hd : deriv (wedgeChannelVel Hw Aval ζ2x a β) =
      fun y' : ℝ ↦ (Aval / Hw) * Hw + (-2 * Aval / Hw) * y' := by
    ext y'; rw [deriv_wedgeChannelVel]; ring
  rw [hd]; exact (hasDerivAt_affine ((Aval / Hw) * Hw) (-2 * Aval / Hw) y).deriv

/-- Lower-substrate generalized Navier--Marangoni slip check for `wedgeChannelVel` at $y = 0$:
when $H_w \neq 0$ and $\beta \neq 0$, $\partial_y u(0) = A = \frac{a}{2} \zeta_{2x} + \beta u(0)$.
-/
theorem deriv_wedgeChannelVel_zero {Hw β : ℝ} (hHw : Hw ≠ 0) (hβ : β ≠ 0) (Aval ζ2x a : ℝ) :
    deriv (wedgeChannelVel Hw Aval ζ2x a β) 0 =
      (a / 2) * ζ2x + β * wedgeChannelVel Hw Aval ζ2x a β 0 := by
  rw [deriv_wedgeChannelVel, wedgeChannelVel_def]
  have h1 : -(Aval / Hw) * (2 * 0 - Hw) = Aval := by
    calc -(Aval / Hw) * (2 * 0 - Hw) = (Aval / Hw) * Hw := by ring
      _ = Aval := div_mul_cancel₀ Aval hHw
  have h2 : β * (-(Aval / Hw) * 0 * (0 - Hw) + 1 / β * (Aval - a / 2 * ζ2x)) =
      Aval - a / 2 * ζ2x := by
    calc β * (-(Aval / Hw) * 0 * (0 - Hw) + 1 / β * (Aval - a / 2 * ζ2x))
        = (β * (1 / β)) * (Aval - a / 2 * ζ2x) := by ring
      _ = Aval - a / 2 * ζ2x := by rw [mul_one_div_cancel hβ, one_mul]
  linarith

/-- Exact vertical integration of `wedgeChannelVel` across $[0, H_w]$ ($H_w \neq 0$), yielding
$H_w (1 / \beta + H_w / 6) A - \frac{a}{2 \beta} H_w \zeta_{2x}$. -/
theorem integral_wedgeChannelVel {Hw : ℝ} (hHw : Hw ≠ 0) (Aval ζ2x a β : ℝ) :
    (∫ y in (0 : ℝ)..Hw, wedgeChannelVel Hw Aval ζ2x a β y) =
      Hw * (1 / β + (1 / 6) * Hw) * Aval - (a / (2 * β)) * Hw * ζ2x := by
  let prim : ℝ → ℝ := fun y ↦
    -(Aval / Hw) * ((1 / 3) * y ^ 3 - (1 / 2) * Hw * y ^ 2) +
      (1 / β) * (Aval - (a / 2) * ζ2x) * y
  have hprim : ∀ y ∈ Set.uIcc (0 : ℝ) Hw,
      HasDerivAt prim (wedgeChannelVel Hw Aval ζ2x a β y) y := by
    intro y _
    have h1 : HasDerivAt (fun y' : ℝ ↦ (1 / 3) * y' ^ 3) ((1 / 3) * (3 * y ^ 2)) y :=
      (hasDerivAt_pow 3 y).const_mul (1 / 3)
    have h2 : HasDerivAt (fun y' : ℝ ↦ (1 / 2) * Hw * y' ^ 2)
        ((1 / 2) * Hw * (2 * y ^ 1)) y := (hasDerivAt_pow 2 y).const_mul ((1 / 2) * Hw)
    have h3 : HasDerivAt (fun y' : ℝ ↦ (1 / β) * (Aval - (a / 2) * ζ2x) * y')
        ((1 / β) * (Aval - (a / 2) * ζ2x) * 1) y := (hasDerivAt_id y).const_mul _
    convert ((h1.sub h2).const_mul (-(Aval / Hw))).add h3 using 1
    rw [wedgeChannelVel_def]; ring
  have hint : IntervalIntegrable (wedgeChannelVel Hw Aval ζ2x a β)
      MeasureTheory.volume 0 Hw := by
    apply Continuous.intervalIntegrable
    rw [show wedgeChannelVel Hw Aval ζ2x a β =
      fun y ↦ -(Aval / Hw) * y * (y - Hw) + (1 / β) * (Aval - (a / 2) * ζ2x) from rfl]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint]
  dsimp [prim]
  have hcancel : -(Aval / Hw) * (1 / 3 * Hw ^ 3 - 1 / 2 * Hw * Hw ^ 2) =
      (1 / 6) * Hw ^ 2 * Aval := by
    calc -(Aval / Hw) * (1 / 3 * Hw ^ 3 - 1 / 2 * Hw * Hw ^ 2)
        = ((Aval / Hw) * Hw) * ((1 / 6) * Hw ^ 2) := by ring
      _ = (1 / 6) * Hw ^ 2 * Aval := by rw [div_mul_cancel₀ Aval hHw]; ring
  rw [hcancel]; ring

/-- Velocity-continuity equivalence at $x = \Lambda(t)$, $y = 0$: for $\beta \neq 0$, the inner
channel velocity `wedgeChannelVel` at $y = 0$ equals `poiseuilleMarangoniVel` at $y = 0$ if and
only if `IsWedgeVelocityMatch` holds. -/
theorem wedgeChannelVel_zero_eq_poiseuilleMarangoniVel_zero_iff
    {β : ℝ} (hβ : β ≠ 0) (Hw : ℝ) (h ζ1 ζ2 A : ℝ → ℝ → ℝ) (Λ : ℝ → ℝ) (a t : ℝ) :
    wedgeChannelVel Hw (A (Λ t) t) (dx1 ζ2 (Λ t) t) a β 0 =
        poiseuilleMarangoniVel (h (Λ t) t) (dx3 h (Λ t) t)
          (dx1 ζ1 (Λ t) t) (dx1 ζ2 (Λ t) t) a β 0 ↔
      IsWedgeVelocityMatch h ζ1 A (Λ t) t := by
  rw [wedgeChannelVel_def, poiseuilleMarangoniVel_def, isWedgeVelocityMatch_def]
  have hdiff : -(A (Λ t) t / Hw) * 0 * (0 - Hw) +
      1 / β * (A (Λ t) t - a / 2 * dx1 ζ2 (Λ t) t) -
      (1 / 2 * dx3 h (Λ t) t * (2 * h (Λ t) t - 0) * 0 - dx1 ζ1 (Λ t) t * 0 -
        1 / β * (dx1 ζ1 (Λ t) t - h (Λ t) t * dx3 h (Λ t) t + a / 2 * dx1 ζ2 (Λ t) t)) =
      (1 / β) * (A (Λ t) t - (h (Λ t) t * dx3 h (Λ t) t - dx1 ζ1 (Λ t) t)) := by ring
  rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right (one_div_ne_zero hβ), sub_eq_zero]

/-- Depth-integrated horizontal volume flux
$\tilde{r}_1(x, t) A(x, t) - \frac{a}{2 \beta} (\tilde{h}(t) + k_1 x) \partial_x \zeta_2(x, t)$
across the inner wedge channel $[0, \tilde{h}(t) + k_1 x]$. -/
noncomputable def wedgeInnerChannelFlux (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ)
    (a β k1 x t : ℝ) : ℝ :=
  wedgeInnerR1 hTilde β k1 x t * A x t - (a / (2 * β)) * wedgeGap hTilde k1 x t * dx1 ζ2 x t

theorem wedgeInnerChannelFlux_def (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (a β k1 x t : ℝ) :
    wedgeInnerChannelFlux hTilde A ζ2 a β k1 x t =
      wedgeInnerR1 hTilde β k1 x t * A x t -
        (a / (2 * β)) * wedgeGap hTilde k1 x t * dx1 ζ2 x t := by rfl

@[simp, grind =]
theorem wedgeInnerChannelFlux_apply (hTilde : ℝ → ℝ) (A ζ2 : ℝ → ℝ → ℝ) (a β k1 x t : ℝ) :
    wedgeInnerChannelFlux hTilde A ζ2 a β k1 x t =
      (hTilde t + k1 * x) * (1 / β + (1 / 6) * (hTilde t + k1 * x)) * A x t -
        (a / (2 * β)) * (hTilde t + k1 * x) * dx1 ζ2 x t := by rfl

/-- Integrating `wedgeChannelVel` vertically from $0$ to `wedgeGap hTilde k1 x t` (when non-zero)
recovers `wedgeInnerChannelFlux`. -/
theorem integral_wedgeChannelVel_wedgeGap {hTilde : ℝ → ℝ} (A ζ2 : ℝ → ℝ → ℝ)
    (a β k1 : ℝ) {x t : ℝ} (hgap : wedgeGap hTilde k1 x t ≠ 0) :
    (∫ y in (0 : ℝ)..wedgeGap hTilde k1 x t,
        wedgeChannelVel (wedgeGap hTilde k1 x t) (A x t) (dx1 ζ2 x t) a β y) =
      wedgeInnerChannelFlux hTilde A ζ2 a β k1 x t := by
  rw [integral_wedgeChannelVel hgap, wedgeInnerChannelFlux_def, wedgeInnerR1_def]

/-- Exact total-derivative identity showing that the spatial derivative of `wedgeInnerChannelFlux`
equals $\tilde{r}_1 \partial_x A + \tilde{r}_2 A + F(\partial_x^2 \zeta_2, \partial_x \zeta_2)$. -/
theorem hasDerivAt_wedgeInnerChannelFlux (hTilde : ℝ → ℝ) {A ζ2 : ℝ → ℝ → ℝ}
    (a β k1 : ℝ) {x t : ℝ} (hA : DifferentiableAt ℝ (fun x' ↦ A x' t) x)
    (hζ2x : DifferentiableAt ℝ (fun x' ↦ dx1 ζ2 x' t) x) :
    HasDerivAt (fun x' ↦ wedgeInnerChannelFlux hTilde A ζ2 a β k1 x' t)
      (wedgeInnerR1 hTilde β k1 x t * dx1 A x t + wedgeInnerR2 hTilde β k1 x t * A x t +
        wedgeInnerForcing hTilde a β k1 (dx1 ζ2 x t) (dx2 ζ2 x t) x t) x := by
  have hr1A : HasDerivAt (fun x' ↦ wedgeInnerR1 hTilde β k1 x' t * A x' t)
      (wedgeInnerR2 hTilde β k1 x t * A x t + wedgeInnerR1 hTilde β k1 x t * dx1 A x t) x :=
    (hasDerivAt_wedgeInnerR1 hTilde β k1 x t).mul (by rw [dx1_def]; exact hA.hasDerivAt)
  have hdx2_eq : deriv (fun x' ↦ dx1 ζ2 x' t) x = dx2 ζ2 x t := by
    rw [dx2_def]; congr 1; ext x'; exact dx1_def ζ2 x' t
  have hζ2_deriv : HasDerivAt (fun x' ↦ dx1 ζ2 x' t) (dx2 ζ2 x t) x := by
    have hd := hζ2x.hasDerivAt; rwa [hdx2_eq] at hd
  have hgapζ2 : HasDerivAt
      (fun x' ↦ (a / (2 * β)) * (wedgeGap hTilde k1 x' t * dx1 ζ2 x' t))
      ((a / (2 * β)) * (k1 * dx1 ζ2 x t + wedgeGap hTilde k1 x t * dx2 ζ2 x t)) x :=
    ((hasDerivAt_wedgeGap hTilde k1 x t).mul hζ2_deriv).const_mul (a / (2 * β))
  have hfun : (fun x' ↦ wedgeInnerChannelFlux hTilde A ζ2 a β k1 x' t) =
      fun x' ↦ wedgeInnerR1 hTilde β k1 x' t * A x' t -
        (a / (2 * β)) * (wedgeGap hTilde k1 x' t * dx1 ζ2 x' t) := by
    ext x'; rw [wedgeInnerChannelFlux_def]; ring
  rw [hfun]
  convert hr1A.sub hgapζ2 using 1
  rw [wedgeInnerForcing_def]; ring

/-- `deriv` form of the total-derivative identity for `wedgeInnerChannelFlux`. -/
theorem deriv_wedgeInnerChannelFlux (hTilde : ℝ → ℝ) {A ζ2 : ℝ → ℝ → ℝ} (a β k1 : ℝ) {x t : ℝ}
    (hA : DifferentiableAt ℝ (fun x' ↦ A x' t) x)
    (hζ2x : DifferentiableAt ℝ (fun x' ↦ dx1 ζ2 x' t) x) :
    deriv (fun x' ↦ wedgeInnerChannelFlux hTilde A ζ2 a β k1 x' t) x =
      wedgeInnerR1 hTilde β k1 x t * dx1 A x t + wedgeInnerR2 hTilde β k1 x t * A x t +
        wedgeInnerForcing hTilde a β k1 (dx1 ζ2 x t) (dx2 ζ2 x t) x t :=
  (hasDerivAt_wedgeInnerChannelFlux hTilde a β k1 hA hζ2x).deriv

/-- First-integral equivalence theorem for `IsWedgeInnerA1` under `IsWedgeSymmetryBC`. -/
theorem isWedgeInnerA1_iff_first_integral {hTilde : ℝ → ℝ} {A ζ2 : ℝ → ℝ → ℝ} {a β k1 Λ t : ℝ}
    (hA_cont : ContinuousOn (fun x' ↦ A x' t) (Set.Icc 0 Λ))
    (hζ2x_cont : ContinuousOn (fun x' ↦ dx1 ζ2 x' t) (Set.Icc 0 Λ))
    (hA_diff : ∀ x ∈ Set.Ioo 0 Λ, DifferentiableAt ℝ (fun x' ↦ A x' t) x)
    (hζ2x_diff : ∀ x ∈ Set.Ioo 0 Λ, DifferentiableAt ℝ (fun x' ↦ dx1 ζ2 x' t) x)
    (hsym : IsWedgeSymmetryBC A ζ2 t) :
    (∀ x ∈ Set.Ioo 0 Λ, IsWedgeInnerA1 hTilde A ζ2 a β k1 x t) ↔
      ∀ x ∈ Set.Icc 0 Λ,
        wedgeInnerR1 hTilde β k1 x t * A x t -
          (a / (2 * β)) * wedgeGap hTilde k1 x t * dx1 ζ2 x t + x * deriv hTilde t = 0 := by
  let G : ℝ → ℝ := fun x' ↦ wedgeInnerChannelFlux hTilde A ζ2 a β k1 x' t + x' * deriv hTilde t
  have hG_cont : ContinuousOn G (Set.Icc 0 Λ) := by
    have hgap_cont : ContinuousOn (fun x' ↦ wedgeGap hTilde k1 x' t) (Set.Icc 0 Λ) :=
      continuousOn_const.add (continuousOn_const.mul continuousOn_id)
    have hr1_cont : ContinuousOn (fun x' ↦ wedgeInnerR1 hTilde β k1 x' t) (Set.Icc 0 Λ) :=
      hgap_cont.mul (continuousOn_const.add (continuousOn_const.mul hgap_cont))
    exact ((hr1_cont.mul hA_cont).sub ((continuousOn_const.mul hgap_cont).mul hζ2x_cont)).add
      (continuousOn_id.mul continuousOn_const)
  have hG0 : G 0 = 0 := by
    rw [isWedgeSymmetryBC_def] at hsym; dsimp [G]
    rw [wedgeInnerChannelFlux_def, hsym.1, hsym.2]; ring
  have hG_deriv : ∀ x ∈ Set.Ioo 0 Λ, HasDerivAt G
      (wedgeInnerR1 hTilde β k1 x t * dx1 A x t + wedgeInnerR2 hTilde β k1 x t * A x t +
        wedgeInnerForcing hTilde a β k1 (dx1 ζ2 x t) (dx2 ζ2 x t) x t + deriv hTilde t) x := by
    intro x hx
    have h2 : HasDerivAt (fun x' : ℝ ↦ x' * deriv hTilde t) (deriv hTilde t) x := by
      simpa using (hasDerivAt_id x).mul_const (deriv hTilde t)
    exact (hasDerivAt_wedgeInnerChannelFlux hTilde a β k1 (hA_diff x hx) (hζ2x_diff x hx)).add h2
  constructor
  · intro hode x hx
    have hzero := eq_zero_of_continuousOn_hasDerivAt_zero hG_cont hG0
      (fun z hz ↦ by
        have hz_ode := hode z hz; rw [isWedgeInnerA1_def] at hz_ode
        have hd := hG_deriv z hz; rwa [hz_ode] at hd) x hx
    simpa [G, wedgeInnerChannelFlux_def] using hzero
  · intro hint x hx
    have hev : G =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with x' hx'
      simpa [G, wedgeInnerChannelFlux_def] using hint x' (Set.Ioo_subset_Icc_self hx')
    have hd0 : deriv G x = 0 := by rw [hev.deriv_eq, deriv_const]
    rw [isWedgeInnerA1_def]; linarith [(hG_deriv x hx).deriv]

/-- Explicit closed-form formula for $A(x, t)$ when the integrated mass-balance relation holds. -/
theorem wedge_inner_A_eq_closed_form {hTilde : ℝ → ℝ} {A ζ2 : ℝ → ℝ → ℝ}
    {a β k1 x t : ℝ} (hβ : 0 < β) (hgap : 0 < wedgeGap hTilde k1 x t)
    (hint : wedgeInnerR1 hTilde β k1 x t * A x t -
      (a / (2 * β)) * wedgeGap hTilde k1 x t * dx1 ζ2 x t + x * deriv hTilde t = 0) :
    A x t = ((a / (2 * β)) * dx1 ζ2 x t - x * deriv hTilde t / wedgeGap hTilde k1 x t) /
      (1 / β + (1 / 6) * wedgeGap hTilde k1 x t) := by
  have hg_ne : wedgeGap hTilde k1 x t ≠ 0 := ne_of_gt hgap
  have hden_pos : 0 < 1 / β + (1 / 6) * wedgeGap hTilde k1 x t :=
    add_pos (one_div_pos.mpr hβ) (mul_pos (by norm_num) hgap)
  have hA : wedgeInnerR1 hTilde β k1 x t * A x t =
      (a / (2 * β)) * wedgeGap hTilde k1 x t * dx1 ζ2 x t - x * deriv hTilde t := by linarith
  rw [eq_div_iff (ne_of_gt hden_pos)]; apply mul_left_cancel₀ hg_ne
  have hmul : wedgeGap hTilde k1 x t * (A x t * (1 / β + (1 / 6) * wedgeGap hTilde k1 x t)) =
      wedgeInnerR1 hTilde β k1 x t * A x t := by rw [wedgeInnerR1_def]; ring
  rw [hmul, hA]
  calc a / (2 * β) * wedgeGap hTilde k1 x t * dx1 ζ2 x t - x * deriv hTilde t
      = wedgeGap hTilde k1 x t * (a / (2 * β) * dx1 ζ2 x t) -
          (x * deriv hTilde t / wedgeGap hTilde k1 x t) * wedgeGap hTilde k1 x t := by
        rw [div_mul_cancel₀ _ hg_ne]; ring
    _ = wedgeGap hTilde k1 x t *
          (a / (2 * β) * dx1 ζ2 x t - x * deriv hTilde t / wedgeGap hTilde k1 x t) := by ring

/-- Effective Sturm--Liouville diffusivity in the homogeneous inner BVP. -/
noncomputable def wedgeInnerDiffusivity (hTilde : ℝ → ℝ) (a β d2 k1 x t : ℝ) : ℝ :=
  d2 - a * wedgeGap hTilde k1 x t / (β * wedgeGap hTilde k1 x t + 6)

theorem wedgeInnerDiffusivity_def (hTilde : ℝ → ℝ) (a β d2 k1 x t : ℝ) :
    wedgeInnerDiffusivity hTilde a β d2 k1 x t =
      d2 - a * wedgeGap hTilde k1 x t / (β * wedgeGap hTilde k1 x t + 6) := by rfl

@[simp, grind =]
theorem wedgeInnerDiffusivity_apply (hTilde : ℝ → ℝ) (a β d2 k1 x t : ℝ) :
    wedgeInnerDiffusivity hTilde a β d2 k1 x t =
      d2 - a * (hTilde t + k1 * x) / (β * (hTilde t + k1 * x) + 6) := by rfl

/-- Uniform nonnegativity of `wedgeInnerDiffusivity` when $a \ge 0$, $\beta > 0$, and
$d_2 \ge a / \beta$. -/
theorem wedgeInnerDiffusivity_nonneg_of_div_le {hTilde : ℝ → ℝ} {a β d2 k1 x t : ℝ}
    (ha : 0 ≤ a) (hβ : 0 < β) (hgap : 0 < wedgeGap hTilde k1 x t) (hd2 : a / β ≤ d2) :
    0 ≤ wedgeInnerDiffusivity hTilde a β d2 k1 x t := by
  rw [wedgeInnerDiffusivity_def]
  have hden : 0 < β * wedgeGap hTilde k1 x t + 6 := add_pos (mul_pos hβ hgap) (by norm_num)
  have hle : a * wedgeGap hTilde k1 x t / (β * wedgeGap hTilde k1 x t + 6) ≤ a / β := by
    rw [div_le_div_iff₀ hden hβ]; nlinarith
  linarith

/-- Uniqueness of solutions $(A, \zeta_2)$ to the coupled inner wedge ODE boundary-value problem
(`IsWedgeInnerA1`, `IsWedgeInnerZeta`, `IsWedgeSymmetryBC`) on $[0, \Lambda]$ with prescribed
contact-point density $\zeta_2(\Lambda, t)$. -/
theorem wedge_inner_bvp_unique {hTilde : ℝ → ℝ} {A1 ζ21 A2 ζ22 : ℝ → ℝ → ℝ}
    {lam2 a β d2 k1 Λ t : ℝ} (hΛ : 0 < Λ) (hβ : 0 < β) (hlam2 : 0 < lam2)
    (hgap : ∀ x ∈ Set.Icc 0 Λ, 0 < wedgeGap hTilde k1 x t)
    (hcoercive : ∀ x ∈ Set.Ioo 0 Λ, 0 ≤ wedgeInnerDiffusivity hTilde a β d2 k1 x t)
    (hA1_cont : ContinuousOn (fun x' ↦ A1 x' t) (Set.Icc 0 Λ))
    (hA2_cont : ContinuousOn (fun x' ↦ A2 x' t) (Set.Icc 0 Λ))
    (hζ21_cont : ContinuousOn (fun x' ↦ ζ21 x' t) (Set.Icc 0 Λ))
    (hζ22_cont : ContinuousOn (fun x' ↦ ζ22 x' t) (Set.Icc 0 Λ))
    (hζ21x_cont : ContinuousOn (fun x' ↦ dx1 ζ21 x' t) (Set.Icc 0 Λ))
    (hζ22x_cont : ContinuousOn (fun x' ↦ dx1 ζ22 x' t) (Set.Icc 0 Λ))
    (hA1_diff : ∀ x ∈ Set.Ioo 0 Λ, DifferentiableAt ℝ (fun x' ↦ A1 x' t) x)
    (hA2_diff : ∀ x ∈ Set.Ioo 0 Λ, DifferentiableAt ℝ (fun x' ↦ A2 x' t) x)
    (hζ21_diff : ∀ x ∈ Set.Ioo 0 Λ, DifferentiableAt ℝ (fun x' ↦ ζ21 x' t) x)
    (hζ22_diff : ∀ x ∈ Set.Ioo 0 Λ, DifferentiableAt ℝ (fun x' ↦ ζ22 x' t) x)
    (hζ21x_diff : ∀ x ∈ Set.Ioo 0 Λ, DifferentiableAt ℝ (fun x' ↦ dx1 ζ21 x' t) x)
    (hζ22x_diff : ∀ x ∈ Set.Ioo 0 Λ, DifferentiableAt ℝ (fun x' ↦ dx1 ζ22 x' t) x)
    (hA1_ode : ∀ x ∈ Set.Ioo 0 Λ, IsWedgeInnerA1 hTilde A1 ζ21 a β k1 x t)
    (hA2_ode : ∀ x ∈ Set.Ioo 0 Λ, IsWedgeInnerA1 hTilde A2 ζ22 a β k1 x t)
    (hζ1_ode : ∀ x ∈ Set.Ioo 0 Λ, IsWedgeInnerZeta hTilde A1 ζ21 lam2 a β d2 k1 x t)
    (hζ2_ode : ∀ x ∈ Set.Ioo 0 Λ, IsWedgeInnerZeta hTilde A2 ζ22 lam2 a β d2 k1 x t)
    (hsym1 : IsWedgeSymmetryBC A1 ζ21 t) (hsym2 : IsWedgeSymmetryBC A2 ζ22 t)
    (hbd : ζ21 Λ t = ζ22 Λ t) :
    ∀ x ∈ Set.Icc 0 Λ, A1 x t = A2 x t ∧ ζ21 x t = ζ22 x t := by
  have hint1 := (isWedgeInnerA1_iff_first_integral hA1_cont hζ21x_cont
    hA1_diff hζ21x_diff hsym1).mp hA1_ode
  have hint2 := (isWedgeInnerA1_iff_first_integral hA2_cont hζ22x_cont
    hA2_diff hζ22x_diff hsym2).mp hA2_ode
  let δA : ℝ → ℝ := fun x' ↦ A1 x' t - A2 x' t
  let δζ : ℝ → ℝ := fun x' ↦ ζ21 x' t - ζ22 x' t
  let δζx : ℝ → ℝ := fun x' ↦ dx1 ζ21 x' t - dx1 ζ22 x' t
  let J1 : ℝ → ℝ := fun x' ↦ wedgeInnerZetaFlux hTilde A1 ζ21 a β d2 k1 x' t
  let J2 : ℝ → ℝ := fun x' ↦ wedgeInnerZetaFlux hTilde A2 ζ22 a β d2 k1 x' t
  let δJ : ℝ → ℝ := fun x' ↦ J1 x' - J2 x'
  have hδA_rel : ∀ x ∈ Set.Icc 0 Λ,
      δA x = (a / (2 * β)) * δζx x / (1 / β + (1 / 6) * wedgeGap hTilde k1 x t) := by
    intro x hx
    have hsub : wedgeInnerR1 hTilde β k1 x t * δA x =
        (a / (2 * β)) * wedgeGap hTilde k1 x t * δζx x := by
      dsimp [δA, δζx]; linarith [hint1 x hx, hint2 x hx]
    have hg_pos := hgap x hx
    have hden_pos : 0 < 1 / β + (1 / 6) * wedgeGap hTilde k1 x t :=
      add_pos (one_div_pos.mpr hβ) (mul_pos (by norm_num) hg_pos)
    rw [eq_div_iff (ne_of_gt hden_pos)]; apply mul_left_cancel₀ (ne_of_gt hg_pos)
    have hmul : wedgeGap hTilde k1 x t * (δA x * (1 / β + (1 / 6) * wedgeGap hTilde k1 x t)) =
        wedgeInnerR1 hTilde β k1 x t * δA x := by rw [wedgeInnerR1_def]; ring
    rw [hmul, hsub]; ring
  have hδJ_eq : ∀ x ∈ Set.Icc 0 Λ,
      δJ x = -wedgeInnerDiffusivity hTilde a β d2 k1 x t * δζx x := by
    intro x hx
    have hg_pos := hgap x hx
    have hβ_ne : β ≠ 0 := ne_of_gt hβ
    have hden1_ne : 1 / β + (1 / 6) * wedgeGap hTilde k1 x t ≠ 0 :=
      ne_of_gt (add_pos (one_div_pos.mpr hβ) (mul_pos (by norm_num) hg_pos))
    have hden2_ne : β * wedgeGap hTilde k1 x t + 6 ≠ 0 :=
      ne_of_gt (add_pos (mul_pos hβ hg_pos) (by norm_num))
    have haβ : a / (2 * β) = (a / 2) * (1 / β) := by rw [mul_comm (2 : ℝ) β, ← div_div]; ring
    dsimp [δJ, J1, J2]
    rw [wedgeInnerZetaFlux_def, wedgeInnerZetaFlux_def, wedgeInnerDiffusivity_def]
    have hdiff_J : (((1 / 2) * wedgeGap hTilde k1 x t + 1 / β) * A1 x t -
        (a / (2 * β) + d2) * dx1 ζ21 x t) -
        (((1 / 2) * wedgeGap hTilde k1 x t + 1 / β) * A2 x t -
        (a / (2 * β) + d2) * dx1 ζ22 x t) =
        ((1 / 2) * wedgeGap hTilde k1 x t + 1 / β) * δA x -
        (a / (2 * β) + d2) * δζx x := by dsimp [δA, δζx]; ring
    rw [hdiff_J, hδA_rel x hx, haβ]
    apply mul_right_cancel₀ hβ_ne; apply mul_right_cancel₀ hden1_ne
    apply mul_right_cancel₀ hden2_ne
    let Hw := wedgeGap hTilde k1 x t
    change (((1 / 2) * Hw + 1 / β) * (a / 2 * (1 / β) * δζx x / (1 / β + (1 / 6) * Hw)) -
        (a / 2 * (1 / β) + d2) * δζx x) * β * (1 / β + (1 / 6) * Hw) * (β * Hw + 6) =
      -(d2 - a * Hw / (β * Hw + 6)) * δζx x * β * (1 / β + (1 / 6) * Hw) * (β * Hw + 6)
    have hlhs : (((1 / 2) * Hw + 1 / β) * (a / 2 * (1 / β) * δζx x / (1 / β + (1 / 6) * Hw)) -
        (a / 2 * (1 / β) + d2) * δζx x) * β * (1 / β + (1 / 6) * Hw) * (β * Hw + 6) =
        -(1 / 6) * (d2 * (β * Hw + 6) - a * Hw) * δζx x * (β * Hw + 6) := by
      calc (((1 / 2) * Hw + 1 / β) * (a / 2 * (1 / β) * δζx x / (1 / β + (1 / 6) * Hw)) -
              (a / 2 * (1 / β) + d2) * δζx x) * β * (1 / β + (1 / 6) * Hw) * (β * Hw + 6)
          = (((1 / 2) * Hw + 1 / β) *
              ((a / 2 * (1 / β) * δζx x / (1 / β + (1 / 6) * Hw)) * (1 / β + (1 / 6) * Hw)) -
              (a / 2 * (1 / β) + d2) * δζx x * (1 / β + (1 / 6) * Hw)) * β * (β * Hw + 6) := by
            ring
        _ = ((1 / 6) * a * Hw * ((1 / β) * β) - d2 * ((1 / β) * β) - (1 / 6) * d2 * β * Hw) *
              δζx x * (β * Hw + 6) := by rw [div_mul_cancel₀ _ hden1_ne]; ring
        _ = -(1 / 6) * (d2 * (β * Hw + 6) - a * Hw) * δζx x * (β * Hw + 6) := by
            rw [one_div_mul_cancel hβ_ne]; ring
    have hrhs : -(d2 - a * Hw / (β * Hw + 6)) * δζx x * β * (1 / β + (1 / 6) * Hw) *
        (β * Hw + 6) = -(1 / 6) * (d2 * (β * Hw + 6) - a * Hw) * δζx x * (β * Hw + 6) := by
      calc -(d2 - a * Hw / (β * Hw + 6)) * δζx x * β * (1 / β + (1 / 6) * Hw) * (β * Hw + 6)
          = -(d2 * (β * Hw + 6) - (a * Hw / (β * Hw + 6)) * (β * Hw + 6)) * δζx x *
              ((1 / 6) * (6 * ((1 / β) * β) + β * Hw)) := by ring
        _ = -(1 / 6) * (d2 * (β * Hw + 6) - a * Hw) * δζx x * (β * Hw + 6) := by
            rw [div_mul_cancel₀ _ hden2_ne, one_div_mul_cancel hβ_ne]; ring
    rw [hlhs, hrhs]
  let E : ℝ → ℝ := fun x' ↦ δζ x' * (lam2 * δJ x')
  let E' : ℝ → ℝ := fun x' ↦
    -(δζ x') ^ 2 - lam2 * wedgeInnerDiffusivity hTilde a β d2 k1 x' t * (δζx x') ^ 2
  have hJ1_cont : ContinuousOn J1 (Set.Icc 0 Λ) :=
    ((continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul continuousOn_id))).add continuousOn_const).mul hA1_cont |>.sub
      (continuousOn_const.mul hζ21x_cont)
  have hJ2_cont : ContinuousOn J2 (Set.Icc 0 Λ) :=
    ((continuousOn_const.mul (continuousOn_const.add
      (continuousOn_const.mul continuousOn_id))).add continuousOn_const).mul hA2_cont |>.sub
      (continuousOn_const.mul hζ22x_cont)
  have hE_cont : ContinuousOn E (Set.Icc 0 Λ) :=
    (hζ21_cont.sub hζ22_cont).mul (continuousOn_const.mul (hJ1_cont.sub hJ2_cont))
  have hE0 : E 0 = 0 := by
    rw [isWedgeSymmetryBC_def] at hsym1 hsym2; dsimp [E, δJ, J1, J2]
    rw [wedgeInnerZetaFlux_def, wedgeInnerZetaFlux_def, hsym1.1, hsym1.2, hsym2.1, hsym2.2]; ring
  have hEΛ : E Λ = 0 := by dsimp [E, δζ]; rw [hbd, sub_self, zero_mul]
  have hE_deriv : ∀ x ∈ Set.Ioo 0 Λ, HasDerivAt E (E' x) x := by
    intro x hx
    have hgap_nhds : ∀ᶠ x' in nhds x, wedgeGap hTilde k1 x' t ≠ 0 := by
      filter_upwards [(hasDerivAt_wedgeGap hTilde k1 x t).continuousAt.eventually
        (isOpen_Ioi.mem_nhds (hgap x (Set.Ioo_subset_Icc_self hx)))] with x' hx'
      exact ne_of_gt hx'
    have hw_diff : DifferentiableAt ℝ (fun x' ↦ (1 / 2) * wedgeGap hTilde k1 x' t + 1 / β) x :=
      ((hasDerivAt_wedgeGap hTilde k1 x t).const_mul (1 / 2) |>.add
        (hasDerivAt_const x (1 / β))).differentiableAt
    have hJ1_diff : DifferentiableAt ℝ J1 x :=
      (hw_diff.mul (hA1_diff x hx)).sub ((hζ21x_diff x hx).const_mul _)
    have hJ2_diff : DifferentiableAt ℝ J2 x :=
      (hw_diff.mul (hA2_diff x hx)).sub ((hζ22x_diff x hx).const_mul _)
    have hode1' := (isWedgeInnerZeta_iff_flux hgap_nhds).mp (hζ1_ode x hx)
    have hode2' := (isWedgeInnerZeta_iff_flux hgap_nhds).mp (hζ2_ode x hx)
    have hlamJ : HasDerivAt (fun x' ↦ lam2 * δJ x') (-δζ x) x := by
      convert (hJ1_diff.hasDerivAt.sub hJ2_diff.hasDerivAt).const_mul lam2 using 1
      dsimp [δζ, J1, J2]; linarith
    have hδζ_deriv : HasDerivAt δζ (δζx x) x := by
      have hd1 := (hζ21_diff x hx).hasDerivAt
      have hd2 := (hζ22_diff x hx).hasDerivAt
      rw [← dx1_def] at hd1 hd2; exact hd1.sub hd2
    convert hδζ_deriv.mul hlamJ using 1
    dsimp [E']; rw [hδJ_eq x (Set.Ioo_subset_Icc_self hx)]; ring
  have hE'_nonpos : ∀ x ∈ Set.Ioo 0 Λ, E' x ≤ 0 := fun x hx ↦ by
    dsimp [E']
    linarith [sq_nonneg (δζ x),
      mul_nonneg (mul_nonneg (le_of_lt hlam2) (hcoercive x hx)) (sq_nonneg (δζx x))]
  have hE'_zero := eq_zero_of_continuousOn_deriv_nonpos hE_cont hE0 hEΛ hE_deriv hE'_nonpos
  have hδζ_open : ∀ x ∈ Set.Ioo 0 Λ, δζ x = 0 := fun x hx ↦ by
    have hz := hE'_zero x hx; dsimp [E'] at hz
    have hsq2 := mul_nonneg (mul_nonneg (le_of_lt hlam2) (hcoercive x hx)) (sq_nonneg (δζx x))
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
  have hδζ_closed := eq_zero_on_Icc_of_Ioo (f := δζ) hΛ (hζ21_cont.sub hζ22_cont) hδζ_open
  have hδζx_open : ∀ x ∈ Set.Ioo 0 Λ, δζx x = 0 := by
    intro x hx
    have hev : δζ =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz using hδζ_open z hz
    have hd1 := (hζ21_diff x hx).hasDerivAt
    have hd2 := (hζ22_diff x hx).hasDerivAt
    rw [← dx1_def] at hd1 hd2
    have hd := (hd1.sub hd2).deriv
    change deriv δζ x = δζx x at hd
    rw [hev.deriv_eq, deriv_const] at hd; exact hd.symm
  have hδζx_closed := eq_zero_on_Icc_of_Ioo (f := δζx) hΛ (hζ21x_cont.sub hζ22x_cont) hδζx_open
  intro x hx
  have hA_eq : A1 x t = A2 x t := by
    have h1 := hδA_rel x hx
    rw [hδζx_closed x hx, mul_zero, zero_div] at h1
    exact sub_eq_zero.mp h1
  exact ⟨hA_eq, sub_eq_zero.mp (hδζ_closed x hx)⟩

/-! ### Meniscus contact-angle creation comparison and non-vacuity witnesses -/

/-- Instantaneous contact-angle jump in the classical model: if $\partial_x h(\Lambda(0), 0) = 0$
while $\partial_x h(\Lambda(t), t) = k_1 - k_2$ for all $t > 0$ with $k_1 \neq k_2$, then
$t \mapsto \partial_x h(\Lambda(t), t)$ is not right-continuous at $t = 0$. -/
theorem not_continuousWithinAt_classical_contactSlope {h : ℝ → ℝ → ℝ} {Λ : ℝ → ℝ}
    {k1 k2 : ℝ} (h0 : dx1 h (Λ 0) 0 = 0)
    (hpos : ∀ t > 0, dx1 h (Λ t) t = k1 - k2) (hne : k1 ≠ k2) :
    ¬ ContinuousWithinAt (fun t ↦ dx1 h (Λ t) t) (Set.Ici 0) 0 := by
  intro hcont
  have hseq_tend : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1))
      Filter.atTop (nhdsWithin 0 (Set.Ici 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (by positivity)⟩
  have hval_tend1 : Filter.Tendsto (fun n : ℕ ↦ dx1 h (Λ (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (dx1 h (Λ 0) 0)) := hcont.tendsto.comp hseq_tend
  have hconst : (fun n : ℕ ↦ dx1 h (Λ (1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) =
      fun _ ↦ k1 - k2 := funext fun n ↦ hpos (1 / ((n : ℝ) + 1)) (by positivity)
  rw [hconst, h0] at hval_tend1
  exact hne (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hval_tend1))

/-- If $h(x, 0) = 1$ for all $x \ge \Lambda(0)$ and $x \mapsto h(x, 0)$ is differentiable at
$\Lambda(0)$, then $\partial_x h(\Lambda(0), 0) = 0$. -/
theorem dx1_initial_eq_zero_of_flat_ic {h : ℝ → ℝ → ℝ} {Λ : ℝ → ℝ}
    (hic : ∀ x ≥ Λ 0, h x 0 = 1) (hdiff : DifferentiableAt ℝ (fun x' ↦ h x' 0) (Λ 0)) :
    dx1 h (Λ 0) 0 = 0 := by
  have hd1 : HasDerivWithinAt (fun x' ↦ h x' 0) (dx1 h (Λ 0) 0) (Set.Ici (Λ 0)) (Λ 0) := by
    rw [dx1_def]; exact hdiff.hasDerivAt.hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun x' ↦ h x' 0) 0 (Set.Ici (Λ 0)) (Λ 0) :=
    (hasDerivWithinAt_const (Λ 0) (Set.Ici (Λ 0)) (1 : ℝ)).congr
      (fun x hx ↦ hic x hx) (hic (Λ 0) le_rfl)
  simpa using DFunLike.congr_fun ((uniqueDiffOn_Ici (Λ 0)).eq Set.self_mem_Ici hd1 hd2) (1 : ℝ)

/-- Any solution of `IsClassicalWedgeFlow` whose initial profile is differentiable at $\Lambda(0)$
with $k_1 \neq k_2$ exhibits an instantaneous discontinuity in the contact-point slope at
$t = 0$. -/
theorem not_continuousWithinAt_of_isClassicalWedgeFlow {h : ℝ → ℝ → ℝ} {Λ A : ℝ → ℝ}
    {β t0 η k1 k2 : ℝ} (hflow : IsClassicalWedgeFlow h Λ A β t0 η k1 k2)
    (hdiff0 : DifferentiableAt ℝ (fun x' ↦ h x' 0) (Λ 0)) (hne : k1 ≠ k2) :
    ¬ ContinuousWithinAt (fun t ↦ dx1 h (Λ t) t) (Set.Ici 0) 0 := by
  rw [isClassicalWedgeFlow_def] at hflow
  rcases hflow with ⟨-, hbc, hic, -⟩
  exact not_continuousWithinAt_classical_contactSlope
    (dx1_initial_eq_zero_of_flat_ic hic hdiff0) (fun t ht ↦ (hbc t ht).2) hne

/-- Squared contact-slope identity $(\partial_x h(\Lambda(t), t))^2 = 2 (b - (1 + a m)
\zeta_1(\Lambda(t), t))$ implied by `IsWedgeContactBC`. -/
theorem contactSlope_sq_of_isWedgeContactBC {h ζ1 ζ2 : ℝ → ℝ → ℝ}
    {a b m c1 c2 t0 η k1 x t : ℝ}
    (hbc : IsWedgeContactBC h ζ1 ζ2 a b m c1 c2 t0 η k1 x t) :
    (dx1 h x t) ^ 2 = 2 * (b - (1 + a * m) * ζ1 x t) := by
  rw [isWedgeContactBC_def] at hbc
  rcases hbc with ⟨-, hyoung, hm, -⟩; rw [← hm] at hyoung; linarith

/-- Contact-slope magnitude formula $|\partial_x h(\Lambda(t), t)| =
\sqrt{2 (b - (1 + a m) \zeta_1(\Lambda(t), t))}$ implied by `IsWedgeContactBC`. -/
theorem abs_contactSlope_of_isWedgeContactBC {h ζ1 ζ2 : ℝ → ℝ → ℝ}
    {a b m c1 c2 t0 η k1 x t : ℝ}
    (hbc : IsWedgeContactBC h ζ1 ζ2 a b m c1 c2 t0 η k1 x t) :
    |dx1 h x t| = Real.sqrt (2 * (b - (1 + a * m) * ζ1 x t)) := by
  rw [← Real.sqrt_sq_eq_abs, contactSlope_sq_of_isWedgeContactBC hbc]

/-- Continuous meniscus contact-angle creation in Shikhmurzaev's model: if `IsWedgeContactBC` holds
for $t > 0$, the initial film is flat at $\Lambda(0)$ with $(1 + a m) \zeta_1(\Lambda(0), 0) = b$,
and $t \mapsto \zeta_1(\Lambda(t), t)$ is continuous on $[0, \infty)$, then
$t \mapsto |\partial_x h(\Lambda(t), t)|$ is continuous on $[0, \infty)$, vanishes at $t = 0$, and
is positive whenever $(1 + a m) \zeta_1(\Lambda(t), t) < b$. -/
theorem continuousOn_abs_contactSlope_of_isWedgeContactBC {h ζ1 ζ2 : ℝ → ℝ → ℝ}
    {Λ : ℝ → ℝ} {a b m c1 c2 t0 η k1 : ℝ}
    (hbc : ∀ t > 0, IsWedgeContactBC h ζ1 ζ2 a b m c1 c2 t0 η k1 (Λ t) t)
    (hslope0 : dx1 h (Λ 0) 0 = 0) (hζ1_init : (1 + a * m) * ζ1 (Λ 0) 0 = b)
    (hζ1_cont : ContinuousOn (fun t ↦ ζ1 (Λ t) t) (Set.Ici 0)) :
    ContinuousOn (fun t ↦ |dx1 h (Λ t) t|) (Set.Ici 0) ∧
      |dx1 h (Λ 0) 0| = 0 ∧
      ∀ t > 0, (1 + a * m) * ζ1 (Λ t) t < b → 0 < |dx1 h (Λ t) t| := by
  have heq : ∀ t ∈ Set.Ici (0 : ℝ),
      |dx1 h (Λ t) t| = Real.sqrt (2 * (b - (1 + a * m) * ζ1 (Λ t) t)) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [hslope0, hζ1_init, abs_zero, sub_self, mul_zero, Real.sqrt_zero]
    · exact abs_contactSlope_of_isWedgeContactBC (hbc t ht_pos)
  refine ⟨?_, by rw [hslope0, abs_zero], fun t ht hlt ↦ ?_⟩
  · exact (Real.continuous_sqrt.comp_continuousOn
      (continuousOn_const.mul (continuousOn_const.sub (continuousOn_const.mul hζ1_cont)))).congr heq
  · rw [heq t (le_of_lt ht)]; exact Real.sqrt_pos.mpr (by linarith)

/-- Continuous creation of the signed contact slope $\partial_x h(\Lambda(t), t)$ and the
free-surface inclination angle $\tilde{\theta}(t) = \arctan(-\partial_x h(\Lambda(t), t))$ on
$[0, \infty)$ for a downward-sloping meniscus ($\partial_x h(\Lambda(t), t) \le 0$). -/
theorem continuousOn_contactAngle_of_isWedgeContactBC {h ζ1 ζ2 : ℝ → ℝ → ℝ}
    {Λ : ℝ → ℝ} {a b m c1 c2 t0 η k1 : ℝ}
    (hbc : ∀ t > 0, IsWedgeContactBC h ζ1 ζ2 a b m c1 c2 t0 η k1 (Λ t) t)
    (hnonpos : ∀ t ≥ 0, dx1 h (Λ t) t ≤ 0) (hslope0 : dx1 h (Λ 0) 0 = 0)
    (hζ1_init : (1 + a * m) * ζ1 (Λ 0) 0 = b)
    (hζ1_cont : ContinuousOn (fun t ↦ ζ1 (Λ t) t) (Set.Ici 0)) :
    ContinuousOn (fun t ↦ dx1 h (Λ t) t) (Set.Ici 0) ∧
      ContinuousOn (fun t ↦ Real.arctan (-dx1 h (Λ t) t)) (Set.Ici 0) ∧
      Real.arctan (-dx1 h (Λ 0) 0) = 0 ∧
      ∀ t > 0, (1 + a * m) * ζ1 (Λ t) t < b → 0 < Real.arctan (-dx1 h (Λ t) t) := by
  obtain ⟨habs_cont, -, habs_pos⟩ :=
    continuousOn_abs_contactSlope_of_isWedgeContactBC hbc hslope0 hζ1_init hζ1_cont
  have hslope_eq : ∀ t ∈ Set.Ici (0 : ℝ), dx1 h (Λ t) t = -|dx1 h (Λ t) t| := fun t ht ↦ by
    rw [abs_of_nonpos (hnonpos t ht), neg_neg]
  have hslope_cont : ContinuousOn (fun t ↦ dx1 h (Λ t) t) (Set.Ici 0) :=
    habs_cont.neg.congr hslope_eq
  refine ⟨hslope_cont, Real.continuous_arctan.comp_continuousOn hslope_cont.neg,
    by rw [hslope0, neg_zero, Real.arctan_zero], fun t ht hlt ↦ ?_⟩
  have hpos := habs_pos t ht hlt
  rw [abs_of_nonpos (hnonpos t (le_of_lt ht))] at hpos
  exact Real.arctan_pos.mpr hpos

/-- Non-vacuous classical wedge flow witness with positive parameters $\beta, t_0, \eta, k_1, k_2$
and $k_1 \neq k_2$, satisfying `IsClassicalWedgeFlow` with positive contact position and film height
and exhibiting the instantaneous contact-slope jump at $t = 0$. -/
theorem exists_nonvacuous_classicalWedgeFlow_jump :
    ∃ (h : ℝ → ℝ → ℝ) (Λ A : ℝ → ℝ) (β t0 η k1 k2 : ℝ),
      0 < β ∧ 0 < t0 ∧ 0 < η ∧ 0 < k1 ∧ 0 < k2 ∧ k1 ≠ k2 ∧
      (∀ t > 0, 0 < Λ t) ∧ (∀ t ≥ 0, ∀ x ≥ Λ t, 0 < h x t) ∧
      IsClassicalWedgeFlow h Λ A β t0 η k1 k2 ∧
      ¬ ContinuousWithinAt (fun t ↦ dx1 h (Λ t) t) (Set.Ici 0) 0 := by
  let h : ℝ → ℝ → ℝ := fun x t ↦ if 0 < t then 1 + 1 * x else 1
  have hdx1_pos : ∀ x : ℝ, ∀ t > 0, dx1 h x t = 1 := by
    intro x t ht; rw [dx1_def]
    have hfun : (fun x' : ℝ ↦ h x' t) = fun x' ↦ 1 + 1 * x' := by
      ext x'; dsimp [h]; exact ite_eq_left_iff.mpr (fun hnot ↦ absurd ht hnot)
    rw [hfun]; exact (hasDerivAt_affine 1 1 x).deriv
  have hdx3_pos : ∀ x : ℝ, ∀ t > 0, dx3 h x t = 0 := by
    intro x t ht; rw [dx3_def]
    have hd1 : deriv (fun x' : ℝ ↦ h x' t) = fun _ ↦ (1 : ℝ) :=
      funext fun x' ↦ (dx1_def h x' t).symm.trans (hdx1_pos x' t ht)
    have hd2 : deriv (deriv (fun x' : ℝ ↦ h x' t)) = fun _ ↦ (0 : ℝ) := by
      ext x'; rw [hd1, deriv_const]
    rw [hd2, deriv_const]
  refine ⟨h, fun t ↦ t, fun _ ↦ 0, 1, 1, 1, 2, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun t ht ↦ ht, fun t _ x hx ↦ by dsimp [h]; split_ifs <;> linarith, ?_, ?_⟩
  · rw [isClassicalWedgeFlow_def]
    refine ⟨?_, ?_, fun _ _ ↦ by dsimp [h]; simp, fun t ht ↦ by rw [hdx3_pos t t ht, mul_zero]⟩
    · intro t ht x _
      have hdt : dt1 h x t = 0 := by
        rw [dt1_def]
        have hev : (fun t' : ℝ ↦ h x t') =ᶠ[nhds t] fun _ ↦ 1 + 1 * x := by
          filter_upwards [isOpen_Ioi.mem_nhds ht] with t' ht'
          dsimp [h]; exact ite_eq_left_iff.mpr (fun hnot ↦ absurd ht' hnot)
        rw [hev.deriv_eq, deriv_const]
      have hflux : (fun x' : ℝ ↦ classicalSlipDepthFlux (h x' t) (dx3 h x' t) 1) =
          fun _ ↦ (0 : ℝ) := by
        ext x'; rw [classicalSlipDepthFlux_def, hdx3_pos x' t ht, mul_zero]
      rw [hdt, hflux, deriv_const, add_zero]
    · intro t ht
      refine ⟨?_, by rw [hdx1_pos t t ht]; norm_num⟩
      dsimp [h]; rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd ht hnot), div_one, Real.rpow_one]; ring
  · apply not_continuousWithinAt_classical_contactSlope (k1 := 2) (k2 := 1)
    · rw [dx1_def]
      have h0 : (fun x' : ℝ ↦ h x' 0) = fun _ ↦ (1 : ℝ) := by ext x'; dsimp [h]; simp
      rw [h0, deriv_const]
    · intro t ht; rw [hdx1_pos t t ht]; norm_num
    · norm_num

/-- Explicit smooth non-degenerate meniscus witness `(h, ζ1, ζ2, A, Λ, hTilde)` for Shikhmurzaev's
wedge equations with strictly positive physical parameters, positive contact position $\Lambda(t) >
0$, zero initial contact slope $\partial_x h(\Lambda(0), 0) = 0$, non-zero contact slope
$\partial_x h(\Lambda(t), t) \neq 0$ for all $t > 0$, global continuity of
$t \mapsto \partial_x h(\Lambda(t), t)$ on $[0, \infty)$, and exact satisfaction of
`IsWedgeContactBC`, `IsWedgeVelocityMatch`, `IsWedgeInnerA1`, `IsWedgeInnerZeta`, and
`IsWedgeSymmetryBC` for all $t \ge 0$. -/
theorem exists_nonvacuous_shikhmurzaev_meniscus :
    ∃ (h ζ1 ζ2 A : ℝ → ℝ → ℝ) (Λ hTilde : ℝ → ℝ)
      (lam2 a b m β d1 d2 q t0 η k1 : ℝ),
      0 < lam2 ∧ 0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < β ∧ 0 < d1 ∧ 0 < d2 ∧ 0 < q ∧ q < 1 ∧
      0 < t0 ∧ 0 < η ∧ (∀ t ≥ 0, 0 < Λ t) ∧
      dx1 h (Λ 0) 0 = 0 ∧ (∀ t > 0, dx1 h (Λ t) t ≠ 0) ∧
      ContinuousOn (fun t ↦ dx1 h (Λ t) t) (Set.Ici 0) ∧
      (∀ t ≥ 0,
        IsWedgeContactBC h ζ1 ζ2 a b m
          (thinFilmC1 β d1 q) (thinFilmC2 a β d2) t0 η k1 (Λ t) t ∧
        IsWedgeVelocityMatch h ζ1 A (Λ t) t ∧
        (∀ x ∈ Set.Ioo 0 (Λ t), IsWedgeInnerA1 hTilde A ζ2 a β k1 x t) ∧
        (∀ x ∈ Set.Ioo 0 (Λ t), IsWedgeInnerZeta hTilde A ζ2 lam2 a β d2 k1 x t) ∧
        IsWedgeSymmetryBC A ζ2 t) := by
  let C : ℝ → ℝ := fun t ↦ 1 / (5 * Real.cosh 1 * (1 + t ^ 2))
  let s : ℝ → ℝ := fun t ↦ -(Real.sqrt 2 * t / Real.sqrt (1 + t ^ 2))
  let h : ℝ → ℝ → ℝ := fun x t ↦ (1 - t) + s t * (x - 1)
  let ζ2 : ℝ → ℝ → ℝ := fun x t ↦ C t * Real.cosh x
  let A : ℝ → ℝ → ℝ := fun x t ↦ (12 / 7) * C t * Real.sinh x
  let ζ1 : ℝ → ℝ → ℝ :=
    fun x t ↦ (C t * Real.cosh 1) + (-(12 / 7) * C t * Real.sinh 1) * (x - 1)
  have hdx1_h : ∀ x t : ℝ, dx1 h x t = s t := dx1_affine_sub (fun t ↦ 1 - t) s 1
  have hdx3_h : ∀ x t : ℝ, dx3 h x t = 0 := dx3_affine_sub (fun t ↦ 1 - t) s 1
  have hdx1_ζ1 : ∀ x t : ℝ, dx1 ζ1 x t = -(12 / 7) * C t * Real.sinh 1 :=
    dx1_affine_sub (fun t ↦ C t * Real.cosh 1) (fun t ↦ -(12 / 7) * C t * Real.sinh 1) 1
  have hdx1_ζ2 : ∀ x t : ℝ, dx1 ζ2 x t = C t * Real.sinh x := fun x t ↦ by
    rw [dx1_def]; exact ((Real.hasDerivAt_cosh x).const_mul (C t)).deriv
  have hdx2_ζ2 : ∀ x t : ℝ, dx2 ζ2 x t = C t * Real.cosh x := by
    intro x t; rw [dx2_def]
    have hd1 : deriv (fun x' : ℝ ↦ ζ2 x' t) = fun x' ↦ C t * Real.sinh x' :=
      funext fun x' ↦ (dx1_def ζ2 x' t).symm.trans (hdx1_ζ2 x' t)
    rw [hd1]; exact ((Real.hasDerivAt_sinh x).const_mul (C t)).deriv
  have hdx1_A : ∀ x t : ℝ, dx1 A x t = (12 / 7) * C t * Real.cosh x := fun x t ↦ by
    rw [dx1_def]; exact ((Real.hasDerivAt_sinh x).const_mul ((12 / 7) * C t)).deriv
  refine ⟨h, ζ1, ζ2, A, fun _ ↦ 1, fun _ ↦ 1, 7 / 3, 4, 1, 1, 1, 1, 1, 1 / 2, 1, 1, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ _ ↦ one_pos, ?_, ?_, ?_, ?_⟩
  · rw [hdx1_h]; dsimp [s]; simp
  · intro t ht; rw [hdx1_h]; dsimp [s]
    have hpos : 0 < Real.sqrt 2 * t / Real.sqrt (1 + t ^ 2) := by positivity
    linarith
  · rw [show (fun t : ℝ ↦ dx1 h 1 t) = s from funext (hdx1_h 1)]
    dsimp [s]
    refine (Continuous.neg (Continuous.div (continuous_const.mul continuous_id)
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))) fun t ↦
        ne_of_gt (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg one_pos (sq_nonneg t))))).continuousOn
  · intro t _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [isWedgeContactBC_def, thinFilmC1_def, thinFilmC2_def, hdx3_h, hdx1_h]
      refine ⟨by ring, ?_, by dsimp [ζ1, ζ2]; ring, ?_⟩
      · dsimp [ζ1, ζ2, C, s]
        have hcosh_ne : Real.cosh (1 : ℝ) ≠ 0 := ne_of_gt (Real.cosh_pos 1)
        have hden_pos : 0 < 1 + t ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg t)
        have hden_ne : 1 + t ^ 2 ≠ 0 := ne_of_gt hden_pos
        have h5_ne : 5 * Real.cosh (1 : ℝ) * (1 + t ^ 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) hcosh_ne) hden_ne
        have hsq : (-(Real.sqrt 2 * t / Real.sqrt (1 + t ^ 2))) ^ 2 = 2 * t ^ 2 / (1 + t ^ 2) := by
          rw [neg_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num),
            Real.sq_sqrt (le_of_lt hden_pos)]
        rw [hsq]
        apply mul_right_cancel₀ h5_ne
        calc (1 / (5 * Real.cosh 1 * (1 + t ^ 2)) * Real.cosh 1 +
                -(12 / 7) * (1 / (5 * Real.cosh 1 * (1 + t ^ 2))) * Real.sinh 1 * (1 - 1) +
                4 * (1 / (5 * Real.cosh 1 * (1 + t ^ 2)) * Real.cosh 1) +
                1 / 2 * (2 * t ^ 2 / (1 + t ^ 2))) * (5 * Real.cosh 1 * (1 + t ^ 2))
            = (1 / (5 * Real.cosh 1 * (1 + t ^ 2)) * (5 * Real.cosh 1 * (1 + t ^ 2))) *
                5 * Real.cosh 1 +
                ((2 * t ^ 2 / (1 + t ^ 2)) * (1 + t ^ 2)) * ((5 / 2) * Real.cosh 1) := by ring
          _ = 1 * (5 * Real.cosh 1 * (1 + t ^ 2)) := by
            rw [one_div_mul_cancel h5_ne, div_mul_cancel₀ _ hden_ne]; ring
      · dsimp [h]; rw [div_one, Real.rpow_one]; ring
    · rw [isWedgeVelocityMatch_def, hdx3_h, hdx1_ζ1]; dsimp [A]; ring
    · intro x _
      rw [isWedgeInnerA1_def, wedgeInnerR1_def, wedgeInnerR2_def, wedgeInnerForcing_def,
        wedgeGap_def, hdx1_A, hdx1_ζ2, hdx2_ζ2, deriv_const]
      dsimp [A]; ring
    · intro x _
      rw [isWedgeInnerZeta_def]
      have hbr : (fun x' : ℝ ↦
          -(1 / 4) * (wedgeGap (fun _ ↦ 1) 0 x' t) ^ 2 *
            (2 * A x' t / wedgeGap (fun _ ↦ 1) 0 x' t) +
            (wedgeGap (fun _ ↦ 1) 0 x' t + 1 / 1) * A x' t -
            (4 / (2 * 1) + 1) * dx1 ζ2 x' t) =
          fun x' ↦ -(3 / 7) * C t * Real.sinh x' := by
        ext x'; rw [wedgeGap_def, hdx1_ζ2]; dsimp [A]; ring
      rw [hbr, ((Real.hasDerivAt_sinh x).const_mul (-(3 / 7) * C t)).deriv]
      dsimp [ζ2]; ring
    · rw [isWedgeSymmetryBC_def, hdx1_ζ2]; dsimp [A]; simp

end Papers.arxiv_2112_12406

end

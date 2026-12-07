module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Don Estep, Trevor
   Giannini, Zachary Stevens, Simon Tavener, "Error estimation for the time to a threshold value
   in evolutionary partial differential equations", arXiv:2111.09834v3,
   https://arxiv.org/abs/2111.09834, DOI: https://doi.org/10.1007/s10543-023-00947-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09834.ModelProblems
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Manufactured Solutions and Numerical Benchmarks (`\S 5`)

Formalization of the Section 5 (`\S 5.1`–`\S 5.6`) manufactured solutions, exact threshold
crossing times, adjoint initial conditions, PDE-level Sobolev error-representation witness, and
1D linearized shallow-water physical benchmarks from Chaudhry, Estep, Giannini, Stevens, and
Tavener, *"Error estimation for the time to a threshold value in evolutionary partial differential
equations"* (`PDE_NSQOI_BIT.tex`, lines 618–1136), proved under
standard Lean axioms.

## Main declarations

* **Section 5.1**: `heatManufacturedSol`,
  `linearHeatForcing`, `heatWeight`, `linearHeat_pde_pointwise`,
  `integral_sin_pi_mul_sq_zero_one`, `linearHeat_qoi_eval`, `linearHeat_thresholdTime`,
  `linearHeat_adj_inits`, and the Sobolev-space joint non-vacuity witness
  `linearHeat_sob_qoi_error_rep_witness`.
* **Section 5.2**: `nonlinearHeatReaction`,
  `nonlinearHeat_pde_pointwise`, `nonlinearHeat_reactionJacobian`.
* **Section 5.3**: `sweManufEta`, `sweManufMu`,
  `sweManufBathymetry`, `sweManufEtaBar`, `sweManufDepth`, `sweManufForcing1`,
  `sweManufForcing2`, `sweManufWeight2`, `sweManuf_pde_pointwise`,
  `contDiff_sweManufWeight2`, `sweManufWeight2_boundary`, `sweManuf_adj_inits`.
* **Sections 5.4–5.6 (`SWE_Constant`, `SWE_Shelf`, `SWE_Reef`)**: bathymetry, rest elevation,
  depth, initial elevation, weight function, threshold, domain length, final time, depth
  positivity, `C¹` smoothness, boundary vanishing, and adjoint initial conditions.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Topology

/-! ### Private Calculus Helpers for Trigonometric and Compact Quartic Bump Profiles -/

private theorem hasDerivAt_sin_pi_x (x : ℝ) :
    HasDerivAt (fun y ↦ Real.sin (Real.pi * y)) (Real.pi * Real.cos (Real.pi * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  exact ((Real.hasDerivAt_sin (Real.pi * x)).comp x h1).congr_deriv (by ring)

private theorem hasDerivAt_cos_mul_sin_pi_t (x t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos s * Real.sin (Real.pi * x))
      (-Real.sin t * Real.sin (Real.pi * x)) t := by
  simpa using (Real.hasDerivAt_cos t).mul_const (Real.sin (Real.pi * x))

private theorem hasDerivAt_cos_mul_sin_pi_x (x t : ℝ) :
    HasDerivAt (fun y ↦ Real.cos t * Real.sin (Real.pi * y))
      (Real.pi * Real.cos t * Real.cos (Real.pi * x)) x :=
  ((hasDerivAt_sin_pi_x x).const_mul (Real.cos t)).congr_deriv (by ring)

private theorem hasDerivAt_pi_cos_mul_cos_pi_x (x t : ℝ) :
    HasDerivAt (fun y ↦ Real.pi * Real.cos t * Real.cos (Real.pi * y))
      (-Real.pi ^ 2 * Real.cos t * Real.sin (Real.pi * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h2 := ((Real.hasDerivAt_cos (Real.pi * x)).comp x h1).const_mul (Real.pi * Real.cos t)
  exact h2.congr_deriv (by ring)

private def bumpQuartic (a b c x : ℝ) : ℝ :=
  if a < x ∧ x < b then c * (x - a) ^ 2 * (x - b) ^ 2 else 0

private def bumpQuarticDeriv (a b c x : ℝ) : ℝ :=
  if a < x ∧ x < b then 2 * c * (x - a) * (x - b) * (2 * x - (a + b)) else 0

private theorem hasDerivAt_bumpQuartic (a b c : ℝ) (hab : a < b) (x : ℝ) :
    HasDerivAt (bumpQuartic a b c) (bumpQuarticDeriv a b c x) x := by
  let p : ℝ → ℝ := fun y ↦ c * (y - a) ^ 2 * (y - b) ^ 2
  let p' : ℝ → ℝ := fun y ↦ 2 * c * (y - a) * (y - b) * (2 * y - (a + b))
  have hp : ∀ y : ℝ, HasDerivAt p (p' y) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ (z - a) ^ 2) (2 * (y - a)) y :=
      (((hasDerivAt_id y).sub_const a).fun_pow 2).congr_deriv (by dsimp only [id_eq]; ring)
    have h2 : HasDerivAt (fun z : ℝ ↦ (z - b) ^ 2) (2 * (y - b)) y :=
      (((hasDerivAt_id y).sub_const b).fun_pow 2).congr_deriv (by dsimp only [id_eq]; ring)
    exact ((h1.const_mul c).mul h2).congr_deriv (by dsimp [p']; ring)
  by_cases hx_in : a < x ∧ x < b
  · have hev : bumpQuartic a b c =ᶠ[𝓝 x] p :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx_in) fun y hy ↦ by
        simp [bumpQuartic, p, hy.1, hy.2]
    simpa [bumpQuarticDeriv, p', hx_in.1, hx_in.2] using (hp x).congr_of_eventuallyEq hev
  · simp only [bumpQuarticDeriv, hx_in, ↓reduceIte]
    rcases lt_or_ge x a with hlt | hge
    · have hev : bumpQuartic a b c =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun y hy ↦ by
          simp [bumpQuartic, not_lt_of_gt hy]
      simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    · rcases eq_or_lt_of_le hge with rfl | hgt_a
      · rw [hasDerivAt_iff_tendsto_slope_zero]
        have h0 : bumpQuartic a b c a = 0 := by simp [bumpQuartic]
        have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
            ‖t⁻¹ • (bumpQuartic a b c (a + t) - bumpQuartic a b c a)‖ ≤
              (|c| * ((b - a) + 1) ^ 2) * ‖t‖ := by
          refine Filter.eventually_of_mem
            (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)) fun t ht ↦ ?_
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
          rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
          by_cases htin : a < a + t ∧ a + t < b
          · have htpos : 0 < t := by linarith [htin.1]
            have hval : bumpQuartic a b c (a + t) = c * t ^ 2 * (a + t - b) ^ 2 := by
              simp [bumpQuartic, htin.1, htin.2]
            rw [hval, abs_mul, abs_mul, abs_sq, abs_sq, abs_of_pos htpos, Real.norm_eq_abs,
              abs_of_pos htpos]
            have hsq : (a + t - b) ^ 2 ≤ ((b - a) + 1) ^ 2 := by nlinarith [htin.2, hab]
            calc t⁻¹ * (|c| * t ^ 2 * (a + t - b) ^ 2)
                = (|c| * (a + t - b) ^ 2) * t := by field_simp [htpos.ne']
              _ ≤ (|c| * ((b - a) + 1) ^ 2) * t := by gcongr
          · have hval : bumpQuartic a b c (a + t) = 0 :=
              ite_eq_right_iff.mpr fun h ↦ absurd h htin
            rw [hval, abs_zero, mul_zero]
            positivity
        have hlim : Tendsto (fun t : ℝ ↦ (|c| * ((b - a) + 1) ^ 2) * |t|) (𝓝[≠] 0) (𝓝 0) := by
          simpa only [Real.norm_eq_abs, mul_zero] using
            ((tendsto_norm_zero (E := ℝ)).const_mul (|c| * ((b - a) + 1) ^ 2)).mono_left
              (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        exact squeeze_zero_norm' hbound hlim
      · have hge_b : b ≤ x := by
          by_contra hlt_b
          exact hx_in ⟨hgt_a, not_le.mp hlt_b⟩
        rcases eq_or_lt_of_le hge_b with rfl | hgt_b
        · rw [hasDerivAt_iff_tendsto_slope_zero]
          have h0 : bumpQuartic a b c b = 0 := by simp [bumpQuartic]
          have hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
              ‖t⁻¹ • (bumpQuartic a b c (b + t) - bumpQuartic a b c b)‖ ≤
                (|c| * ((b - a) + 1) ^ 2) * ‖t‖ := by
            refine Filter.eventually_of_mem
              (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 zero_lt_one)) fun t ht ↦ ?_
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
            rw [h0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
            by_cases htin : a < b + t ∧ b + t < b
            · have htneg : t < 0 := by linarith [htin.2]
              have hval : bumpQuartic a b c (b + t) = c * (b + t - a) ^ 2 * t ^ 2 := by
                simp [bumpQuartic, htin.1, htin.2]
              rw [hval, abs_mul, abs_mul, abs_sq, abs_sq, abs_of_neg htneg, Real.norm_eq_abs,
                abs_of_neg htneg]
              have hsq : (b + t - a) ^ 2 ≤ ((b - a) + 1) ^ 2 := by nlinarith [htin.1, hab]
              have htnz : (-t) ≠ 0 := by linarith
              calc (-t)⁻¹ * (|c| * (b + t - a) ^ 2 * t ^ 2)
                  = (|c| * (b + t - a) ^ 2) * (-t) := by field_simp [htnz]
                _ ≤ (|c| * ((b - a) + 1) ^ 2) * (-t) := by gcongr; linarith
            · have hval : bumpQuartic a b c (b + t) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h htin
              rw [hval, abs_zero, mul_zero]
              positivity
          have hlim : Tendsto (fun t : ℝ ↦ (|c| * ((b - a) + 1) ^ 2) * |t|) (𝓝[≠] 0) (𝓝 0) := by
            simpa only [Real.norm_eq_abs, mul_zero] using
              ((tendsto_norm_zero (E := ℝ)).const_mul (|c| * ((b - a) + 1) ^ 2)).mono_left
                (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
          exact squeeze_zero_norm' hbound hlim
        · have hev : bumpQuartic a b c =ᶠ[𝓝 x] 0 :=
            Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt_b) fun y hy ↦ by
              simp [bumpQuartic, not_lt_of_gt hy]
          simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

private theorem contDiff_bumpQuartic (a b c : ℝ) (hab : a < b) :
    ContDiff ℝ 1 (bumpQuartic a b c) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_bumpQuartic a b c hab x).differentiableAt, ?_⟩
  have hderiv_eq : deriv (bumpQuartic a b c) = bumpQuarticDeriv a b c :=
    funext fun x ↦ (hasDerivAt_bumpQuartic a b c hab x).deriv
  rw [hderiv_eq]
  refine Continuous.if ?_ (by fun_prop) continuous_const
  intro x hx
  have hfr : x ∈ ({a, b} : Set ℝ) := by
    have hsub : frontier {y : ℝ | a < y ∧ y < b} ⊆ {a, b} := by
      have hset : {y : ℝ | a < y ∧ y < b} = Set.Ioo a b := rfl
      rw [hset, frontier_Ioo hab]
    exact hsub hx
  rcases hfr with rfl | rfl <;> simp

private theorem bumpQuartic_eq_zero_of_le_left {a b c x : ℝ} (hx : x ≤ a) :
    bumpQuartic a b c x = 0 := by simp [bumpQuartic, not_lt_of_ge hx]

private theorem bumpQuartic_eq_zero_of_ge_right {a b c x : ℝ} (hx : b ≤ x) :
    bumpQuartic a b c x = 0 := by simp [bumpQuartic, not_lt_of_ge hx]

/-! ### 1. Section 5.1: 1D Linear Heat Equation -/

section LinearHeat

/-- Manufactured exact solution `u(x, t) = cos(t) sin(π x)` for `\S 5.1` and `\S 5.2`. -/
def heatManufacturedSol (x t : ℝ) : ℝ :=
  Real.cos t * Real.sin (Real.pi * x)

theorem heatManufacturedSol_def (x t : ℝ) :
    heatManufacturedSol x t = Real.cos t * Real.sin (Real.pi * x) := by rfl

/-- Right-hand-side forcing `f(x, t) = sin(π x) (π² cos(t) - sin(t))` in Section 5.1, Eq. (38).
-/
def linearHeatForcing (x t : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * (Real.pi ^ 2 * Real.cos t - Real.sin t)

theorem linearHeatForcing_def (x t : ℝ) :
    linearHeatForcing x t =
      Real.sin (Real.pi * x) * (Real.pi ^ 2 * Real.cos t - Real.sin t) := by
  rfl

/-- Spatial QoI weight `w(x) = sin(π x)` in the Section 5.1 QoI display. -/
def heatWeight (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x)

theorem heatWeight_def (x : ℝ) : heatWeight x = Real.sin (Real.pi * x) := by rfl

/-- Pointwise PDE, boundary-condition, and initial-condition satisfaction for
Section 5.1, Eq. (38). -/
theorem linearHeat_pde_pointwise (x t : ℝ) :
    deriv (fun s ↦ heatManufacturedSol x s) t -
        deriv (deriv (fun y ↦ heatManufacturedSol y t)) x = linearHeatForcing x t ∧
      heatManufacturedSol 0 t = 0 ∧ heatManufacturedSol 1 t = 0 ∧
      heatManufacturedSol x 0 = Real.sin (Real.pi * x) := by
  have hdt : deriv (fun s ↦ heatManufacturedSol x s) t = -Real.sin t * Real.sin (Real.pi * x) :=
    (hasDerivAt_cos_mul_sin_pi_t x t).deriv
  have hdx : deriv (fun y ↦ heatManufacturedSol y t) =
      fun y ↦ Real.pi * Real.cos t * Real.cos (Real.pi * y) :=
    funext fun y ↦ (hasDerivAt_cos_mul_sin_pi_x y t).deriv
  have hdxx : deriv (deriv (fun y ↦ heatManufacturedSol y t)) x =
      -Real.pi ^ 2 * Real.cos t * Real.sin (Real.pi * x) := by
    rw [hdx]
    exact (hasDerivAt_pi_cos_mul_cos_pi_x x t).deriv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdt, hdxx, linearHeatForcing_def]
    ring
  · simp [heatManufacturedSol_def]
  · simp [heatManufacturedSol_def]
  · simp [heatManufacturedSol_def]

/-- Exact `L²(0, 1)` norm squared `∫₀¹ sin²(π x) dx = 1 / 2`. -/
theorem integral_sin_pi_mul_sq_zero_one :
    ∫ x in (0 : ℝ)..1, Real.sin (Real.pi * x) ^ 2 = 1 / 2 := by
  let F : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (2 * Real.pi * x) / (4 * Real.pi)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.sin (Real.pi * x) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.pi * y) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h3 : HasDerivAt (fun y : ℝ ↦ Real.sin (2 * Real.pi * y) / (4 * Real.pi))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi) / (4 * Real.pi)) x :=
      ((Real.hasDerivAt_sin (2 * Real.pi * x)).comp x h2).div_const (4 * Real.pi)
    refine (h1.sub h3).congr_deriv ?_
    have hcos : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      have h1' : Real.cos (2 * Real.pi * x) = 2 * Real.cos (Real.pi * x) ^ 2 - 1 := by
        simpa [mul_assoc] using Real.cos_two_mul (Real.pi * x)
      linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    rw [hcos]
    field_simp [hpi]
    ring
  have hint : IntervalIntegrable (fun x ↦ Real.sin (Real.pi * x) ^ 2) volume 0 1 :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [F]

/-- Closed-form evaluation `G(u; t) = ∫₀¹ w(x) u(x, t) dx = (1 / 2) cos(t)`. -/
theorem linearHeat_qoi_eval (t : ℝ) :
    ∫ x in (0 : ℝ)..1, heatWeight x * heatManufacturedSol x t = (1 / 2) * Real.cos t := by
  have heq : (fun x ↦ heatWeight x * heatManufacturedSol x t) =
      fun x ↦ Real.cos t * Real.sin (Real.pi * x) ^ 2 := funext fun x ↦ by
    rw [heatWeight_def, heatManufacturedSol_def]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_sin_pi_mul_sq_zero_one]
  ring

private theorem cos_half_lt_94_div_100 : Real.cos (1 / 2) < 94 / 100 := by
  have hsin : (1 / 4 : ℝ) - (1 / 4) ^ 3 / 6 < Real.sin (1 / 4) :=
    Real.sin_gt_sub_cube (by norm_num)
  have hcos : Real.cos (1 / 2) = 1 - 2 * Real.sin (1 / 4) ^ 2 := by
    have h := Real.cos_two_mul (1 / 4 : ℝ)
    norm_num at h
    linarith [Real.sin_sq_add_cos_sq (1 / 4 : ℝ)]
  rw [hcos]
  nlinarith

private theorem arccos_94_div_100_mem_Ioc :
    0 < Real.arccos (94 / 100) ∧ Real.arccos (94 / 100) ≤ 1 / 2 := by
  refine ⟨Real.arccos_pos.mpr (by norm_num), ?_⟩
  by_contra hgt
  push Not at hgt
  have hpi : Real.arccos (94 / 100) ≤ Real.pi := Real.arccos_le_pi _
  have hcos_lt : Real.cos (Real.arccos (94 / 100)) < Real.cos (1 / 2) :=
    Real.strictAntiOn_cos ⟨by norm_num, by linarith⟩ ⟨by linarith, hpi⟩ hgt
  rw [Real.cos_arccos (by norm_num) (by norm_num)] at hcos_lt
  linarith [cos_half_lt_94_div_100]

/-- Exact threshold crossing time `t_t = arccos(94 / 100) ∈ (0, 1 / 2]` for `R = 47 / 100`
(`Table 1` and `Table 2`). -/
theorem linearHeat_thresholdTime :
    let G_heat : (ℝ → ℝ → ℝ) → ℝ → ℝ := fun u t ↦ ∫ x in (0 : ℝ)..1, heatWeight x * u x t
    0 < Real.arccos (94 / 100) ∧ Real.arccos (94 / 100) ≤ 1 / 2 ∧
      (1 / 2) * Real.cos (Real.arccos (94 / 100)) = 47 / 100 ∧
      thresholdTime G_heat heatManufacturedSol (47 / 100) 0 (1 / 2) = Real.arccos (94 / 100) := by
  intro G_heat
  obtain ⟨hpos, hle⟩ := arccos_94_div_100_mem_Ioc
  have hval : (1 / 2) * Real.cos (Real.arccos (94 / 100)) = 47 / 100 := by
    rw [Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num
  have hmem : Real.arccos (94 / 100) ∈
      crossingSet G_heat heatManufacturedSol (47 / 100) 0 (1 / 2) := by
    rw [mem_crossingSet_iff]
    refine ⟨hpos, hle, ?_⟩
    dsimp only [G_heat]
    rw [linearHeat_qoi_eval, hval]
  refine ⟨hpos, hle, hval, le_antisymm (thresholdTime_le_of_mem hmem) ?_⟩
  refine le_thresholdTime_of_nonempty ⟨Real.arccos (94 / 100), hmem⟩ fun t ht ↦ ?_
  rcases (mem_crossingSet_iff G_heat heatManufacturedSol (47 / 100) 0 (1 / 2) t).mp ht with
    ⟨ht0, ht12, hGt⟩
  dsimp only [G_heat] at hGt
  rw [linearHeat_qoi_eval] at hGt
  have hcos_eq : Real.cos t = Real.cos (Real.arccos (94 / 100)) := by
    rw [Real.cos_arccos (by norm_num) (by norm_num)]
    linarith
  have hpi : 1 / 2 ≤ Real.pi := by linarith [Real.two_le_pi]
  have heq : t = Real.arccos (94 / 100) :=
    Real.injOn_cos ⟨ht0.le, ht12.trans hpi⟩ ⟨hpos.le, hle.trans hpi⟩ hcos_eq
  exact heq.ge

/-- Adjoint terminal conditions `ψ⁽¹⁾(x) = sin(π x)`, `ψ⁽²⁾(x) = π² sin(π x)`, and `ψ⁽³⁾(x) = 0`
for `\S 5.1`. -/
theorem linearHeat_adj_inits (z x t : ℝ) :
    heatWeight x = Real.sin (Real.pi * x) ∧
      -deriv (deriv heatWeight) x = Real.pi ^ 2 * Real.sin (Real.pi * x) ∧
      (reactionJacobian (fun _ y s ↦ linearHeatForcing y s) z x t).adjoint (heatWeight x) = 0 := by
  have hd1 : deriv heatWeight = fun y ↦ Real.pi * Real.cos (Real.pi * y) :=
    funext fun y ↦ (hasDerivAt_sin_pi_x y).deriv
  have hd2 : deriv (deriv heatWeight) x = -Real.pi ^ 2 * Real.sin (Real.pi * x) := by
    rw [hd1]
    have h := (hasDerivAt_pi_cos_mul_cos_pi_x x 0).deriv
    simpa using h
  refine ⟨rfl, ?_, ?_⟩
  · rw [hd2]
    ring
  · simp [reactionJacobian_of_state_indep]

/-! #### Sobolev-Space Joint Non-Vacuity Witness for `\S 5.1` (`qoiError_eq_err_rep_linear`) -/

private theorem exists_sin_pi_w1p0 (Ω : Opens ℝ) (hΩ : Ω = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) :
    ∃ w : TauCeti.W1p0 volume Ω 2,
      (TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set ℝ)]
        fun x ↦ Real.sin (Real.pi * x)) ∧
      (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set ℝ)]
        fun x ↦ Real.pi * Real.cos (Real.pi * x)) := by
  subst hΩ
  have hc : ContDiff ℝ 1 (fun x : ℝ ↦ Real.sin (Real.pi * x)) := by fun_prop
  have hmem_v : MemLp (fun x : ℝ ↦ Real.sin (Real.pi * x)) 2
      (volume.restrict ((⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    hc.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  have hgrad_fn : gradient (fun x : ℝ ↦ Real.sin (Real.pi * x)) =
      fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x) := funext fun x ↦ by
    rw [gradient_eq_deriv]
    exact (hasDerivAt_sin_pi_x x).deriv
  have hcg : Continuous (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x)) := by fun_prop
  have hmem_g : MemLp (gradient (fun x : ℝ ↦ Real.sin (Real.pi * x))) 2
      (volume.restrict ((⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := by
    rw [hgrad_fn]
    exact hcg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  obtain ⟨u₁, hu₁_v, hu₁_g⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hc.contDiffOn hmem_v hmem_g
  let wCont : C(Set.Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x ↦ Real.sin (Real.pi * x.1), by fun_prop⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one u₁ = wCont := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hu₁_v, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    simpa [wCont, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hmem)] using hx
  have htr : TauCeti.W1p.intervalTraceL zero_lt_one u₁ = 0 := by
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]
    ext <;> simp [wCont]
  have hu₁_zero : u₁ ∈ TauCeti.w1p0Submodule volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one u₁).mpr htr
  refine ⟨⟨u₁, hu₁_zero⟩, hu₁_v, ?_⟩
  rw [hgrad_fn] at hu₁_g
  exact hu₁_g

private theorem grad_inner_sin_pi_w1p0 (Ω : Opens ℝ) (hΩ : Ω = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩)
    (w v : TauCeti.W1p0 volume Ω 2)
    (hw_v : TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set ℝ)]
      fun x ↦ Real.sin (Real.pi * x))
    (hw_g : TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2) =ᵐ[volume.restrict (Ω : Set ℝ)]
      fun x ↦ Real.pi * Real.cos (Real.pi * x)) :
    spatialInner volume Ω
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume Ω 2))
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2)) =
      Real.pi ^ 2 * spatialInner volume Ω (TauCeti.W1p0.valueL w) (TauCeti.W1p0.valueL v) := by
  subst hΩ
  have hc : ContDiff ℝ 1 (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x)) := by fun_prop
  have hmem_v : MemLp (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x)) 2
      (volume.restrict ((⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
    hc.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  have hgrad_fn : gradient (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x)) =
      fun x : ℝ ↦ -Real.pi ^ 2 * Real.sin (Real.pi * x) := funext fun x ↦ by
    rw [gradient_eq_deriv]
    have h := (hasDerivAt_pi_cos_mul_cos_pi_x x 0).deriv
    simpa using h
  have hcg : Continuous (fun x : ℝ ↦ -Real.pi ^ 2 * Real.sin (Real.pi * x)) := by fun_prop
  have hmem_g : MemLp (gradient (fun x : ℝ ↦ Real.pi * Real.cos (Real.pi * x))) 2
      (volume.restrict ((⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) := by
    rw [hgrad_fn]
    exact hcg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  obtain ⟨g₁, hg₁_v, hg₁_g⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hc.contDiffOn hmem_v hmem_g
  rw [hgrad_fn] at hg₁_g
  have hv_tr : TauCeti.W1p.intervalTraceL zero_lt_one
      (v : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one v.2
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub
    zero_lt_one g₁ (v : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
  rw [hv_tr] at hibp
  simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero, zero_sub] at hibp
  have hrep_g₁ := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one g₁
  have hrep_v := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
    (v : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
  have hlhs : spatialInner volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
        (TauCeti.W1p.gradient (w : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2))
        (TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)) =
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one g₁ (Set.projIcc 0 1 zero_le_one x) *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x := by
    rw [spatialInner_eq_setIntegral_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    dsimp only [Opens.coe_mk]
    refine integral_congr_ae ?_
    filter_upwards [hw_g, hg₁_v, hrep_g₁] with x h1 h2 h3
    rw [h1, ← h2, h3]
  have hrhs : -∫ x in (0 : ℝ)..1,
      TauCeti.W1p.gradient g₁ x *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one
          (v : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
          (Set.projIcc 0 1 zero_le_one x) =
      Real.pi ^ 2 *
        spatialInner volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (TauCeti.W1p0.valueL w) (TauCeti.W1p0.valueL v) := by
    rw [spatialInner_eq_setIntegral_mul]
    dsimp only [Opens.coe_mk] at hg₁_g hw_v ⊢
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_neg, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hg₁_g, hrep_v, hw_v] with x h1 h2 h3
    rw [TauCeti.W1p0.valueL_apply, TauCeti.W1p0.valueL_apply, h1, ← h2, h3]
    ring
  rw [hlhs, hibp, hrhs]

private theorem linearHeat_sob_thresholdTimes
    (Ω : Opens ℝ) (w : TauCeti.W1p0 volume Ω 2)
    (hw_sq : spatialInner volume Ω (TauCeti.W1p0.valueL w) (TauCeti.W1p0.valueL w) = 1 / 2) :
    let ι : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
      TauCeti.W1p0.valueL
    let u : ℝ → TauCeti.W1p0 volume Ω 2 := fun t ↦ (Real.cos t) • w
    let U : ℝ → TauCeti.W1p0 volume Ω 2 := fun t ↦ ((49 / 50 : ℝ) * Real.cos t) • w
    Real.arccos (94 / 100) ∈ crossingSet (wQoI volume Ω ι w) u (47 / 100) 0 (1 / 2) ∧
      thresholdTime (wQoI volume Ω ι w) u (47 / 100) 0 (1 / 2) = Real.arccos (94 / 100) ∧
      Real.arccos (47 / 49) ∈ crossingSet (wQoI volume Ω ι w) U (47 / 100) 0 (1 / 2) ∧
      thresholdTime (wQoI volume Ω ι w) U (47 / 100) 0 (1 / 2) = Real.arccos (47 / 49) := by
  intro ι u U
  have hGu : ∀ t : ℝ, wQoI volume Ω ι w u t = (1 / 2) * Real.cos t := fun t ↦ by
    rw [wQoI_eq_spatialInner]
    dsimp only [u]
    simp only [ι, map_smul, spatialInner_smul_right, hw_sq]
    ring
  have hGU : ∀ t : ℝ, wQoI volume Ω ι w U t = (49 / 100) * Real.cos t := fun t ↦ by
    rw [wQoI_eq_spatialInner]
    dsimp only [U]
    simp only [ι, map_smul, spatialInner_smul_right, hw_sq]
    ring
  obtain ⟨htt_pos, htt_le, htt_val, _⟩ := linearHeat_thresholdTime
  have hmem_t : Real.arccos (94 / 100) ∈
      crossingSet (wQoI volume Ω ι w) u (47 / 100) 0 (1 / 2) := by
    rw [mem_crossingSet_iff, hGu]
    exact ⟨htt_pos, htt_le, htt_val⟩
  have htt_eq : thresholdTime (wQoI volume Ω ι w) u (47 / 100) 0 (1 / 2) =
      Real.arccos (94 / 100) := by
    refine le_antisymm (thresholdTime_le_of_mem hmem_t) ?_
    refine le_thresholdTime_of_nonempty ⟨Real.arccos (94 / 100), hmem_t⟩ fun t ht ↦ ?_
    rcases (mem_crossingSet_iff _ _ _ _ _ t).mp ht with ⟨ht0, ht12, hGt⟩
    rw [hGu] at hGt
    have hcos_eq : Real.cos t = Real.cos (Real.arccos (94 / 100)) := by
      rw [Real.cos_arccos (by norm_num) (by norm_num)]
      linarith
    have hpi : 1 / 2 ≤ Real.pi := by linarith [Real.two_le_pi]
    exact (Real.injOn_cos ⟨ht0.le, ht12.trans hpi⟩ ⟨htt_pos.le, htt_le.trans hpi⟩ hcos_eq).ge
  have htc_pos : 0 < Real.arccos (47 / 49) := Real.arccos_pos.mpr (by norm_num)
  have htc_lt_tt : Real.arccos (47 / 49) < Real.arccos (94 / 100) :=
    Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have htc_le : Real.arccos (47 / 49) ≤ 1 / 2 := htc_lt_tt.le.trans htt_le
  have hmem_c : Real.arccos (47 / 49) ∈
      crossingSet (wQoI volume Ω ι w) U (47 / 100) 0 (1 / 2) := by
    rw [mem_crossingSet_iff, hGU, Real.cos_arccos (by norm_num) (by norm_num)]
    exact ⟨htc_pos, htc_le, by norm_num⟩
  have htc_eq : thresholdTime (wQoI volume Ω ι w) U (47 / 100) 0 (1 / 2) =
      Real.arccos (47 / 49) := by
    refine le_antisymm (thresholdTime_le_of_mem hmem_c) ?_
    refine le_thresholdTime_of_nonempty ⟨Real.arccos (47 / 49), hmem_c⟩ fun t ht ↦ ?_
    rcases (mem_crossingSet_iff _ _ _ _ _ t).mp ht with ⟨ht0, ht12, hGt⟩
    rw [hGU] at hGt
    have hcos_eq : Real.cos t = Real.cos (Real.arccos (47 / 49)) := by
      rw [Real.cos_arccos (by norm_num) (by norm_num)]
      linarith
    have hpi : 1 / 2 ≤ Real.pi := by linarith [Real.two_le_pi]
    exact (Real.injOn_cos ⟨ht0.le, ht12.trans hpi⟩ ⟨htc_pos.le, htc_le.trans hpi⟩ hcos_eq).ge
  exact ⟨hmem_t, htt_eq, hmem_c, htc_eq⟩

private theorem linearHeat_sob_weakForm
    (Ω : Opens ℝ) (L : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)))
    (w : TauCeti.W1p0 volume Ω 2)
    (hL_inner : ∀ v : TauCeti.W1p0 volume Ω 2,
      spatialInner volume Ω (L w) (L v) =
        Real.pi ^ 2 * spatialInner volume Ω (TauCeti.W1p0.valueL w) (TauCeti.W1p0.valueL v)) :
    let ι : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
      TauCeti.W1p0.valueL
    let u : ℝ → TauCeti.W1p0 volume Ω 2 := fun t ↦ (Real.cos t) • w
    let u_t : ℝ → TauCeti.W1p0 volume Ω 2 := fun t ↦ (-Real.sin t) • w
    let f₀ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
      fun t ↦ (Real.pi ^ 2 * Real.cos t - Real.sin t) • ι w
    HasWeakTimeEvoForm volume Ω ι L L (1 / 2) u u_t (fun _ t ↦ f₀ t) := by
  intro ι u u_t f₀
  rw [hasWeakTimeEvoForm_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hu_cont : Continuous u := Real.continuous_cos.smul continuous_const
    exact hu_cont.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  · intro t _
    exact ((Real.hasDerivAt_cos t).smul_const w).hasDerivWithinAt
  · intro t _ v
    dsimp only [u, u_t, f₀]
    simp only [ι, map_smul, spatialInner_smul_left, hL_inner v]
    ring

private theorem linearHeat_sob_qoi_error_rep_witness_on
    (Ω : Opens ℝ) (hΩ : Ω = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) :
    let ι : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
      TauCeti.W1p0.valueL
    ∃ (L : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)))
      (w : TauCeti.W1p0 volume Ω 2) (u u_t U : ℝ → TauCeti.W1p0 volume Ω 2),
      (∀ v : TauCeti.W1p0 volume Ω 2, L v = TauCeti.W1p.gradient v.1) ∧
      let f₀ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
        fun t ↦ (Real.pi ^ 2 * Real.cos t - Real.sin t) • ι w
      let t_t : ℝ := thresholdTime (wQoI volume Ω ι w) u (47 / 100) 0 (1 / 2)
      let t_c : ℝ := thresholdTime (wQoI volume Ω ι w) U (47 / 100) 0 (1 / 2)
      HasWeakTimeEvoForm volume Ω ι L L (1 / 2) u u_t (fun _ t ↦ f₀ t) ∧
      t_t = Real.arccos (94 / 100) ∧
      t_c = Real.arccos (47 / 49) ∧
      qoiError t_t t_c =
        (spatialInner volume Ω (ι w) (ι (u t_c - U t_c)) +
          spatialInner volume Ω (ι w) (temporalTaylorRem ι u u_t t_c t_t)) /
        (spatialInner volume Ω (L w) (L (U t_c)) -
          spatialInner volume Ω (ι w) (f₀ t_c) +
          spatialInner volume Ω (L w) (L (u t_c - U t_c))) := by
  intro ι
  let L : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
    { toLinearMap :=
        { toFun := fun v ↦ TauCeti.W1p.gradientL v.1
          map_add' := fun a b ↦ map_add TauCeti.W1p.gradientL a.1 b.1
          map_smul' := fun c a ↦ map_smul TauCeti.W1p.gradientL c a.1 }
      cont := TauCeti.W1p.gradientL.continuous.comp continuous_subtype_val }
  obtain ⟨w, hw_v, hw_g⟩ := exists_sin_pi_w1p0 Ω hΩ
  let u : ℝ → TauCeti.W1p0 volume Ω 2 := fun t ↦ (Real.cos t) • w
  let u_t : ℝ → TauCeti.W1p0 volume Ω 2 := fun t ↦ (-Real.sin t) • w
  let U : ℝ → TauCeti.W1p0 volume Ω 2 := fun t ↦ ((49 / 50 : ℝ) * Real.cos t) • w
  let f₀ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
    fun t ↦ (Real.pi ^ 2 * Real.cos t - Real.sin t) • ι w
  have hw_sq : spatialInner volume Ω (ι w) (ι w) = 1 / 2 := by
    rw [spatialInner_eq_setIntegral_mul]
    have h12 : (1 / 2 : ℝ) = ∫ x in (Ω : Set ℝ), Real.sin (Real.pi * x) ^ 2 := by
      rw [hΩ]
      dsimp only [Opens.coe_mk]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_sin_pi_mul_sq_zero_one]
    rw [h12]
    refine integral_congr_ae ?_
    filter_upwards [hw_v] with x hx
    simp only [ι, TauCeti.W1p0.valueL_apply]
    rw [hx, sq]
  have hL_inner : ∀ v : TauCeti.W1p0 volume Ω 2,
      spatialInner volume Ω (L w) (L v) =
        Real.pi ^ 2 * spatialInner volume Ω (ι w) (ι v) := fun v ↦ by
    have hLw : L w = TauCeti.W1p.gradient w.1 := TauCeti.W1p.gradientL_apply w.1
    have hLv : L v = TauCeti.W1p.gradient v.1 := TauCeti.W1p.gradientL_apply v.1
    rw [hLw, hLv]
    exact grad_inner_sin_pi_w1p0 Ω hΩ w v hw_v hw_g
  have hw_weak := linearHeat_sob_weakForm Ω L w hL_inner
  obtain ⟨hmem_t, htt_eq, hmem_c, htc_eq⟩ := linearHeat_sob_thresholdTimes Ω w hw_sq
  refine ⟨L, w, u, u_t, U, fun v ↦ TauCeti.W1p.gradientL_apply v.1, hw_weak, htt_eq, htc_eq, ?_⟩
  let t_c := thresholdTime (wQoI volume Ω ι w) U (47 / 100) 0 (1 / 2)
  have hdenom : spatialInner volume Ω (L w) (L (U t_c)) -
      spatialInner volume Ω (ι w) (f₀ t_c) +
      spatialInner volume Ω (L w) (L (u t_c - U t_c)) ≠ 0 := by
    have hU_sub : u t_c - U t_c = ((1 / 50 : ℝ) * Real.cos t_c) • w := by
      dsimp only [u, U]
      rw [← sub_smul]
      congr 1
      ring
    have hsum : spatialInner volume Ω (L w) (L (U t_c)) -
        spatialInner volume Ω (ι w) (f₀ t_c) +
        spatialInner volume Ω (L w) (L (u t_c - U t_c)) = (1 / 2) * Real.sin t_c := by
      simp only [hU_sub, U, f₀, map_smul, spatialInner_smul_right, hL_inner w, hw_sq]
      ring
    rw [hsum]
    have htc_pi : t_c < Real.pi := by
      have htc_le : Real.arccos (47 / 49) ≤ 1 / 2 :=
        (Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)).le.trans
          linearHeat_thresholdTime.2.1
      have : t_c ≤ 1 / 2 := by rw [show t_c = _ from htc_eq]; exact htc_le
      linarith [Real.two_le_pi]
    have htc_gt0 : 0 < t_c := by
      rw [show t_c = _ from htc_eq]
      exact Real.arccos_pos.mpr (by norm_num)
    exact mul_ne_zero (by norm_num) (Real.sin_pos_of_pos_of_lt_pi htc_gt0 htc_pi).ne'
  have hmem_t' : thresholdTime (wQoI volume Ω ι w) u (47 / 100) 0 (1 / 2) ∈
      crossingSet (wQoI volume Ω ι w) u (47 / 100) 0 (1 / 2) := by
    rw [htt_eq]
    exact hmem_t
  have hmem_c' : thresholdTime (wQoI volume Ω ι w) U (47 / 100) 0 (1 / 2) ∈
      crossingSet (wQoI volume Ω ι w) U (47 / 100) 0 (1 / 2) := by
    rw [htc_eq]
    exact hmem_c
  exact qoiError_eq_err_rep_linear (f₀ := f₀) volume Ω le_rfl hmem_t' hmem_c' hw_weak hdenom

/-- Concrete PDE-level joint non-vacuity witness for `\S 5.1` on
`W = TauCeti.W1p0 volume ⟨Set.Ioo 0 1, isOpen_Ioo⟩ 2` with `L₁ = L₂ = W1p.gradient`, lifting
`u(x, t) = cos(t) sin(π x)` and `U(x, t) = (49 / 50) cos(t) sin(π x)` and instantiating
`qoiError_eq_err_rep_linear`. -/
theorem linearHeat_sob_qoi_error_rep_witness :
    let Ω : Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let ι : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
      TauCeti.W1p0.valueL
    ∃ (L : TauCeti.W1p0 volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ)))
      (w : TauCeti.W1p0 volume Ω 2) (u u_t U : ℝ → TauCeti.W1p0 volume Ω 2),
      (∀ v : TauCeti.W1p0 volume Ω 2, L v = TauCeti.W1p.gradient v.1) ∧
      let f₀ : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
        fun t ↦ (Real.pi ^ 2 * Real.cos t - Real.sin t) • ι w
      let t_t : ℝ := thresholdTime (wQoI volume Ω ι w) u (47 / 100) 0 (1 / 2)
      let t_c : ℝ := thresholdTime (wQoI volume Ω ι w) U (47 / 100) 0 (1 / 2)
      HasWeakTimeEvoForm volume Ω ι L L (1 / 2) u u_t (fun _ t ↦ f₀ t) ∧
      t_t = Real.arccos (94 / 100) ∧
      t_c = Real.arccos (47 / 49) ∧
      qoiError t_t t_c =
        (spatialInner volume Ω (ι w) (ι (u t_c - U t_c)) +
          spatialInner volume Ω (ι w) (temporalTaylorRem ι u u_t t_c t_t)) /
        (spatialInner volume Ω (L w) (L (U t_c)) -
          spatialInner volume Ω (ι w) (f₀ t_c) +
          spatialInner volume Ω (L w) (L (u t_c - U t_c))) :=
  linearHeat_sob_qoi_error_rep_witness_on ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ rfl

end LinearHeat

/-! ### 2. Section 5.2: 1D Nonlinear Heat Equation -/

section NonlinearHeat

/-- Nonlinear reaction `f(u, x, t) = -u² + sin(π x) (-sin(t) + π² cos(t) + cos²(t) sin(π x))`
in Section 5.2, Eq. (39). -/
def nonlinearHeatReaction (z x t : ℝ) : ℝ :=
  -z ^ 2 +
    Real.sin (Real.pi * x) * (-Real.sin t + Real.pi ^ 2 * Real.cos t +
      Real.cos t ^ 2 * Real.sin (Real.pi * x))

theorem nonlinearHeatReaction_def (z x t : ℝ) :
    nonlinearHeatReaction z x t = -z ^ 2 + Real.sin (Real.pi * x) *
      (-Real.sin t + Real.pi ^ 2 * Real.cos t + Real.cos t ^ 2 * Real.sin (Real.pi * x)) := by
  rfl

/-- Pointwise PDE, boundary-condition, and initial-condition satisfaction for
Section 5.2, Eq. (39) with `u(x, t) = cos(t) sin(π x)`. -/
theorem nonlinearHeat_pde_pointwise (x t : ℝ) :
    deriv (fun s ↦ heatManufacturedSol x s) t -
        deriv (deriv (fun y ↦ heatManufacturedSol y t)) x =
        nonlinearHeatReaction (heatManufacturedSol x t) x t ∧
      heatManufacturedSol 0 t = 0 ∧ heatManufacturedSol 1 t = 0 ∧
      heatManufacturedSol x 0 = Real.sin (Real.pi * x) := by
  obtain ⟨hpde, hbc0, hbc1, hic⟩ := linearHeat_pde_pointwise x t
  refine ⟨?_, hbc0, hbc1, hic⟩
  rw [hpde, linearHeatForcing_def, nonlinearHeatReaction_def, heatManufacturedSol_def]
  ring

/-- Pointwise Fréchet Jacobian `D_u f(z, x, t) = (-2 z) • id` and third adjoint terminal data
`ψ⁽³⁾(x) = ∇_u fᵀ(U(x, t_c), x, t_c) w(x) = -2 sin(π x) U(x, t_c)` for `\S 5.2`. -/
theorem nonlinearHeat_reactionJacobian (z x t : ℝ) :
    reactionJacobian nonlinearHeatReaction z x t = (-2 * z) • ContinuousLinearMap.id ℝ ℝ ∧
      (reactionJacobian nonlinearHeatReaction z x t).adjoint (heatWeight x) =
        -2 * Real.sin (Real.pi * x) * z := by
  have hd : HasFDerivAt (fun y : ℝ ↦ nonlinearHeatReaction y x t)
      ((-2 * z) • ContinuousLinearMap.id ℝ ℝ) z := by
    have hsq : HasDerivAt (fun y : ℝ ↦ -y ^ 2) (-2 * z) z :=
      (((hasDerivAt_id z).fun_pow 2).neg).congr_deriv (by dsimp only [id_eq]; ring)
    have hadd : HasDerivAt (fun y : ℝ ↦ nonlinearHeatReaction y x t) (-2 * z) z := by
      simpa [nonlinearHeatReaction_def] using
        hsq.add_const (Real.sin (Real.pi * x) * (-Real.sin t + Real.pi ^ 2 * Real.cos t +
          Real.cos t ^ 2 * Real.sin (Real.pi * x)))
    refine hadd.hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [mul_comm]
  have hjac : reactionJacobian nonlinearHeatReaction z x t =
      (-2 * z) • ContinuousLinearMap.id ℝ ℝ := by
    rw [reactionJacobian_def]
    exact hd.fderiv
  refine ⟨hjac, ?_⟩
  rw [hjac, map_smul, ContinuousLinearMap.adjoint_id]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, heatWeight_def]
  ring

end NonlinearHeat

/-! ### 3. Section 5.3: 1D Linearized SWE Manufactured Solution -/

section SWEManufactured

/-- Manufactured surface elevation `η(x, t) = 2 + cos(t) sin(π x)` (`\S 5.3`). -/
def sweManufEta (x t : ℝ) : ℝ :=
  2 + Real.cos t * Real.sin (Real.pi * x)

/-- Manufactured momentum `μ(x, t) = cos(t) sin(π x)` (`\S 5.3`). -/
def sweManufMu (x t : ℝ) : ℝ :=
  Real.cos t * Real.sin (Real.pi * x)

/-- Constant bathymetry `B(x) = -10` (`\S 5.3`). -/
def sweManufBathymetry (_ : ℝ) : ℝ := -10

/-- Rest-state water surface elevation `\bar{η} = 2` (`\S 5.3`). -/
def sweManufEtaBar : ℝ := 2

/-- Rest-state water depth `\bar{h}(x) = \bar{η} - B(x)` (`\S 5.3`). -/
def sweManufDepth (x : ℝ) : ℝ :=
  sweManufEtaBar - sweManufBathymetry x

/-- First forcing component `f₁(x, t) = -sin(t) sin(π x) + π cos(t) cos(π x)`. -/
def sweManufForcing1 (x t : ℝ) : ℝ :=
  -Real.sin t * Real.sin (Real.pi * x) + Real.pi * Real.cos t * Real.cos (Real.pi * x)

/-- Second forcing component `f₂(x, t) = -sin(t) sin(π x) + π g \bar{h}(x) cos(t) cos(π x)`. -/
def sweManufForcing2 (g x t : ℝ) : ℝ :=
  -Real.sin t * Real.sin (Real.pi * x) +
    Real.pi * g * sweManufDepth x * Real.cos t * Real.cos (Real.pi * x)

/-- Nonzero second weight component `w₂(x) = 10 (x - 5)² (x - 6)²` on `(5, 6)` and `0` elsewhere
(`\S 5.3`). -/
def sweManufWeight2 (x : ℝ) : ℝ :=
  if 5 < x ∧ x < 6 then 10 * (x - 5) ^ 2 * (x - 6) ^ 2 else 0

theorem sweManufDepth_eq (x : ℝ) : sweManufDepth x = 12 := by
  simp only [sweManufDepth, sweManufEtaBar, sweManufBathymetry]
  norm_num

/-- Pointwise PDE, boundary-condition, and initial-condition satisfaction for `\S 5.3` on
`[0, 10] × [0, 1]`. -/
theorem sweManuf_pde_pointwise (g x t : ℝ) :
    deriv (fun s ↦ sweManufEta x s) t + deriv (fun y ↦ sweManufMu y t) x = sweManufForcing1 x t ∧
      deriv (fun s ↦ sweManufMu x s) t +
        g * sweManufDepth x * deriv (fun y ↦ sweManufEta y t) x = sweManufForcing2 g x t ∧
      sweManufEta 0 t = 2 ∧ sweManufMu 0 t = 0 ∧
      sweManufEta 10 t = 2 ∧ sweManufMu 10 t = 0 ∧
      sweManufEta x 0 = 2 + Real.sin (Real.pi * x) ∧ sweManufMu x 0 = Real.sin (Real.pi * x) := by
  have hd_eta_t : deriv (fun s ↦ sweManufEta x s) t = -Real.sin t * Real.sin (Real.pi * x) :=
    ((hasDerivAt_cos_mul_sin_pi_t x t).const_add (2 : ℝ)).deriv
  have hd_mu_t : deriv (fun s ↦ sweManufMu x s) t = -Real.sin t * Real.sin (Real.pi * x) :=
    (hasDerivAt_cos_mul_sin_pi_t x t).deriv
  have hd_eta_x : deriv (fun y ↦ sweManufEta y t) x =
      Real.pi * Real.cos t * Real.cos (Real.pi * x) :=
    ((hasDerivAt_cos_mul_sin_pi_x x t).const_add (2 : ℝ)).deriv
  have hd_mu_x : deriv (fun y ↦ sweManufMu y t) x =
      Real.pi * Real.cos t * Real.cos (Real.pi * x) :=
    (hasDerivAt_cos_mul_sin_pi_x x t).deriv
  have h10 : Real.pi * (10 : ℝ) = ((10 : ℕ) : ℝ) * Real.pi := by norm_num; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_eta_t, hd_mu_x, sweManufForcing1]
  · rw [hd_mu_t, hd_eta_x, sweManufForcing2]
    ring
  · simp [sweManufEta]
  · simp [sweManufMu]
  · rw [sweManufEta, h10, Real.sin_nat_mul_pi]
    ring
  · rw [sweManufMu, h10, Real.sin_nat_mul_pi]
    ring
  · simp [sweManufEta]
  · simp [sweManufMu]

/-- `C¹` smoothness of the compactly supported quartic weight `w₂` in `\S 5.3`. -/
theorem contDiff_sweManufWeight2 : ContDiff ℝ 1 sweManufWeight2 :=
  contDiff_bumpQuartic 5 6 10 (by norm_num)

/-- Boundary vanishing `w₂(0) = w₂(10) = 0` on `[0, 10]` for `\S 5.3`. -/
theorem sweManufWeight2_boundary : sweManufWeight2 0 = 0 ∧ sweManufWeight2 10 = 0 :=
  ⟨bumpQuartic_eq_zero_of_le_left (by norm_num), bumpQuartic_eq_zero_of_ge_right (by norm_num)⟩

private theorem exists_w1p_of_contDiff {D : ℝ} (hD : 0 < D) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) :
    ∃ u : TauCeti.W1p volume (heatDomain hD) 2,
      (TauCeti.W1p.value u =ᵐ[volume.restrict (heatDomain hD : Set ℝ)] f) ∧
      (TauCeti.W1p.gradient u =ᵐ[volume.restrict (heatDomain hD : Set ℝ)] deriv f) := by
  have hmem_v : MemLp f 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
    hf.continuous.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  have hgrad_fn : gradient f = deriv f := funext fun x ↦ by simp [gradient_eq_deriv]
  have hcg : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hmem_g : MemLp (gradient f) 2 (volume.restrict (heatDomain hD : Set ℝ)) := by
    rw [hgrad_fn]
    exact hcg.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  obtain ⟨u, hu_v, hu_g⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hf.contDiffOn hmem_v hmem_g
  rw [hgrad_fn] at hu_g
  exact ⟨u, hu_v, hu_g⟩

private theorem exists_w1p0_of_contDiff {D : ℝ} (hD : 0 < D) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0) (hfD : f D = 0) :
    ∃ u : HeatSpace hD,
      (TauCeti.W1p.value (u : TauCeti.W1p volume (heatDomain hD) 2) =ᵐ[
        volume.restrict (heatDomain hD : Set ℝ)] f) ∧
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume (heatDomain hD) 2) =ᵐ[
        volume.restrict (heatDomain hD : Set ℝ)] deriv f) := by
  obtain ⟨u, hu_v, hu_g⟩ := exists_w1p_of_contDiff hD f hf
  let wCont : C(Set.Icc (0 : ℝ) D, ℝ) := ⟨fun x ↦ f x.1, hf.continuous.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hD u = wCont := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hu_v, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    simpa [wCont, Set.projIcc_of_mem hD.le (Set.Ioo_subset_Icc_self hmem)] using hx
  have htr : TauCeti.W1p.intervalTraceL hD u = 0 := by
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]
    ext <;> simp [wCont, hf0, hfD]
  have hu_zero : u ∈ TauCeti.w1p0Submodule volume (heatDomain hD) 2 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) hD u).mpr htr
  exact ⟨⟨u, hu_zero⟩, hu_v, hu_g⟩

private theorem exists_w1p_of_piecewise {D : ℝ} (hD : 0 < D) (f f' : ℝ → ℝ) (S : Set ℝ)
    (hS : S.Countable) (hf_cont : ContinuousOn f (Set.Icc 0 D))
    (hf_deriv : ∀ x ∈ Set.Ioo 0 D \ S, HasDerivAt f (f' x) x) {C : ℝ}
    (hf'_bound : ∀ x ∈ Set.Ioo 0 D, ‖f' x‖ ≤ C)
    (hf'_meas : AEStronglyMeasurable f' (volume.restrict (Set.Ioo 0 D))) :
    ∃ u : TauCeti.W1p volume (heatDomain hD) 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (heatDomain hD : Set ℝ)] f := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) D)) := ⟨by simp⟩
  have hf_deriv_ae : deriv f =ᵐ[volume.restrict (Set.Ioo 0 D)] f' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hS.ae_notMem volume)] with x hx hxS
    exact (hf_deriv x ⟨hx, hxS⟩).deriv
  have h_memLp : MemLp (deriv f) 2 (volume.restrict (Set.Ioo 0 D)) := by
    refine MemLp.of_bound (hf'_meas.congr hf_deriv_ae.symm) C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (hS.ae_notMem volume)] with x hx hxS
    rw [(hf_deriv x ⟨hx, hxS⟩).deriv]
    exact hf'_bound x hx
  have hg_ac : AbsolutelyContinuousOnInterval f 0 D := by
    refine (by rw [Set.uIcc_of_le hD.le]; exact hf_cont : ContinuousOn f (Set.uIcc 0 D))
      |>.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hS
      (fun x ⟨hxI, hxS⟩ ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hD.le).mpr (h_memLp.integrable one_le_two))
    rw [min_eq_left hD.le, max_eq_right hD.le] at hxI
    exact (hf_deriv x ⟨hxI, hxS⟩).deriv ▸ hf_deriv x ⟨hxI, hxS⟩
  obtain ⟨u, hu, -⟩ := TauCeti.W1p.existsUnique_intervalRepresentativeL_eq hD hg_ac h_memLp
  refine ⟨u, ?_⟩
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hD u,
    ae_restrict_mem measurableSet_Ioo] with x hval hx
  rw [hval, Set.projIcc_of_mem hD.le (Set.Ioo_subset_Icc_self hx)]
  exact hu ⟨x, Set.Ioo_subset_Icc_self hx⟩

private theorem sweAdjointInit1_zero_snd_ae {D : ℝ} (hD : 0 < D)
    (w₁ : TauCeti.W1p volume (heatDomain hD) 2) :
    ((fun y ↦ (sweAdjointInit1 hD (w₁, (0 : HeatSpace hD)) : ℝ → SWECoord) y 0) =ᵐ[
        volume.restrict (heatDomain hD : Set ℝ)] TauCeti.W1p.value w₁) ∧
      ((fun y ↦ (sweAdjointInit1 hD (w₁, (0 : HeatSpace hD)) : ℝ → SWECoord) y 1) =ᵐ[
        volume.restrict (heatDomain hD : Set ℝ)] 0) := by
  rw [sweAdjointInit1_eq, sweEmbed_apply]
  refine ⟨?_, ?_⟩
  · filter_upwards [swePairLp_fst_ae (volume.restrict (heatDomain hD : Set ℝ))
      (TauCeti.W1p.valueL w₁, heatEmbed hD (0 : HeatSpace hD))] with y hy
    rw [hy, TauCeti.W1p.valueL_apply]
  · filter_upwards [swePairLp_snd_ae (volume.restrict (heatDomain hD : Set ℝ))
      (TauCeti.W1p.valueL w₁, heatEmbed hD (0 : HeatSpace hD)),
      Lp.coeFn_zero ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))] with y hy hz
    rw [hy, map_zero, hz, Pi.zero_apply]

private theorem sweAdjointInit2_zero_snd_ae {D : ℝ} (hD : 0 < D) (g : ℝ)
    (hBar w₁ : TauCeti.W1p volume (heatDomain hD) 2) :
    ((fun y ↦ (sweAdjointInit2 hD g hBar (w₁, (0 : HeatSpace hD)) : ℝ → SWECoord) y 0) =ᵐ[
        volume.restrict (heatDomain hD : Set ℝ)] 0) ∧
      ((fun y ↦ (sweAdjointInit2 hD g hBar (w₁, (0 : HeatSpace hD)) : ℝ → SWECoord) y 1) =ᵐ[
        volume.restrict (heatDomain hD : Set ℝ)] fun y ↦ -TauCeti.W1p.gradient w₁ y) := by
  let p : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) ×
      Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
    (-TauCeti.W1p.gradient
      (g • w1pMulInterval hD hBar ((0 : HeatSpace hD) : TauCeti.W1p volume (heatDomain hD) 2)),
     -TauCeti.W1p.gradient w₁)
  refine ⟨?_, ?_⟩
  · have hmul0 : TauCeti.W1p.gradient
        (w1pMulInterval hD hBar ((0 : HeatSpace hD) : TauCeti.W1p volume (heatDomain hD) 2)) =
        0 := by
      apply Lp.ext
      filter_upwards [gradient_w1pMulInterval_ae hD hBar
          ((0 : HeatSpace hD) : TauCeti.W1p volume (heatDomain hD) 2),
        Lp.coeFn_zero ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))] with y hy hz
      have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume (heatDomain hD) 2) = 0 := by
        rw [← TauCeti.W1p.valueL_apply, map_zero]
      have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume (heatDomain hD) 2) = 0 := by
        rw [← TauCeti.W1p.gradientL_apply, map_zero]
      simp only [Submodule.coe_zero, hv0, hg0, hz] at hy ⊢
      simpa using hy
    have hp0 : p.1 = 0 := by
      dsimp only [p]
      rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply, hmul0, smul_zero,
        neg_zero]
    filter_upwards [swePairLp_fst_ae (volume.restrict (heatDomain hD : Set ℝ)) p,
      Lp.coeFn_zero ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))] with y hy hz
    change (sweAdjointInit2 hD g hBar (w₁, (0 : HeatSpace hD)) : ℝ → SWECoord) y 0 = 0
    rw [sweAdjointInit2_eq]
    change (swePairLp (volume.restrict (heatDomain hD : Set ℝ)) p : ℝ → SWECoord) y 0 = 0
    rw [hy, hp0, hz, Pi.zero_apply]
  · filter_upwards [swePairLp_snd_ae (volume.restrict (heatDomain hD : Set ℝ)) p,
      Lp.coeFn_neg (TauCeti.W1p.gradient w₁)] with y hy hn
    change (sweAdjointInit2 hD g hBar (w₁, (0 : HeatSpace hD)) : ℝ → SWECoord) y 1 =
      -TauCeti.W1p.gradient w₁ y
    rw [sweAdjointInit2_eq]
    change (swePairLp (volume.restrict (heatDomain hD : Set ℝ)) p : ℝ → SWECoord) y 1 =
      -TauCeti.W1p.gradient w₁ y
    rw [hy]
    dsimp only [p]
    rw [hn, Pi.neg_apply]

private theorem sweBenchmark_adj_inits_helper (g D : ℝ) (hD : 0 < D) (w₁ hBarFn hBarDeriv : ℝ → ℝ)
    (hw₁ : ContDiff ℝ 1 w₁) (S : Set ℝ) (hS : S.Countable)
    (hh_cont : ContinuousOn hBarFn (Set.Icc 0 D))
    (hh_deriv : ∀ x ∈ Set.Ioo 0 D \ S, HasDerivAt hBarFn (hBarDeriv x) x) {C : ℝ}
    (hh'_bound : ∀ x ∈ Set.Ioo 0 D, ‖hBarDeriv x‖ ≤ C)
    (hh'_meas : AEStronglyMeasurable hBarDeriv (volume.restrict (Set.Ioo 0 D))) :
    let wVec : ℝ → SWECoord := fun y ↦ WithLp.toLp 2 ![w₁ y, 0]
    (∀ x : ℝ,
      -deriv (fun y ↦ sweFluxTransposeMul g hBarFn y (wVec y) 0) x = 0 ∧
        -deriv (fun y ↦ sweFluxTransposeMul g hBarFn y (wVec y) 1) x = -deriv w₁ x) ∧
      ∃ (hBar : TauCeti.W1p volume (heatDomain hD) 2) (w : SWESpace hD),
        (TauCeti.W1p.value hBar =ᵐ[volume.restrict (heatDomain hD : Set ℝ)] hBarFn) ∧
        ((fun y ↦ (sweAdjointInit1 hD w : ℝ → SWECoord) y 0) =ᵐ[
          volume.restrict (heatDomain hD : Set ℝ)] w₁) ∧
        ((fun y ↦ (sweAdjointInit1 hD w : ℝ → SWECoord) y 1) =ᵐ[
          volume.restrict (heatDomain hD : Set ℝ)] 0) ∧
        ((fun y ↦ (sweAdjointInit2 hD g hBar w : ℝ → SWECoord) y 0) =ᵐ[
          volume.restrict (heatDomain hD : Set ℝ)] 0) ∧
        ((fun y ↦ (sweAdjointInit2 hD g hBar w : ℝ → SWECoord) y 1) =ᵐ[
          volume.restrict (heatDomain hD : Set ℝ)] fun y ↦ -deriv w₁ y) := by
  intro wVec
  refine ⟨fun x ↦ ?_, ?_⟩
  · have h0 : (fun y ↦ sweFluxTransposeMul g hBarFn y (wVec y) 0) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by simp [wVec]
    have h1 : (fun y ↦ sweFluxTransposeMul g hBarFn y (wVec y) 1) = w₁ :=
      funext fun y ↦ by simp [wVec]
    rw [h0, h1, deriv_const', neg_zero]
    exact ⟨rfl, rfl⟩
  · obtain ⟨hBar, hhBar⟩ :=
      exists_w1p_of_piecewise hD hBarFn hBarDeriv S hS hh_cont hh_deriv hh'_bound hh'_meas
    obtain ⟨w₁_sob, hw₁_v, hw₁_g⟩ := exists_w1p_of_contDiff hD w₁ hw₁
    obtain ⟨hinit1_0, hinit1_1⟩ := sweAdjointInit1_zero_snd_ae hD w₁_sob
    obtain ⟨hinit2_0, hinit2_1⟩ := sweAdjointInit2_zero_snd_ae hD g hBar w₁_sob
    refine ⟨hBar, (w₁_sob, 0), hhBar, hinit1_0.trans hw₁_v, hinit1_1, hinit2_0, ?_⟩
    exact hinit2_1.trans (hw₁_g.mono fun y hy ↦ by simp [hy])

/-- Adjoint terminal conditions `ψ⁽¹⁾(x) = (0, w₂(x))` and
`ψ⁽²⁾(x) = (-g (\bar{h}(x) w₂(x))_x, 0) = (-g (12 w₂'(x)), 0)` for `\S 5.3`, verified both
pointwise via `sweFluxTransposeMul` and in `SWESpace` via `sweAdjointInit1` / `sweAdjointInit2`. -/
theorem sweManuf_adj_inits (g : ℝ) :
    let wVec : ℝ → SWECoord := fun y ↦ WithLp.toLp 2 ![0, sweManufWeight2 y]
    (∀ x : ℝ,
      -deriv (fun y ↦ sweFluxTransposeMul g sweManufDepth y (wVec y) 0) x =
          -g * (12 * deriv sweManufWeight2 x) ∧
        -deriv (fun y ↦ sweFluxTransposeMul g sweManufDepth y (wVec y) 1) x = 0) ∧
      ∃ (hBar : TauCeti.W1p volume (heatDomain (by norm_num : (0 : ℝ) < 10)) 2)
        (w : SWESpace (by norm_num : (0 : ℝ) < 10)),
        (TauCeti.W1p.value hBar =ᵐ[
          volume.restrict (heatDomain (by norm_num : (0 : ℝ) < 10) : Set ℝ)] sweManufDepth) ∧
        ((fun y ↦ (sweAdjointInit1 (by norm_num : (0 : ℝ) < 10) w : ℝ → SWECoord) y 0) =ᵐ[
          volume.restrict (heatDomain (by norm_num : (0 : ℝ) < 10) : Set ℝ)] 0) ∧
        ((fun y ↦ (sweAdjointInit1 (by norm_num : (0 : ℝ) < 10) w : ℝ → SWECoord) y 1) =ᵐ[
          volume.restrict (heatDomain (by norm_num : (0 : ℝ) < 10) : Set ℝ)]
            sweManufWeight2) ∧
        ((fun y ↦ (sweAdjointInit2 (by norm_num : (0 : ℝ) < 10) g hBar w : ℝ → SWECoord) y 0)
            =ᵐ[volume.restrict (heatDomain (by norm_num : (0 : ℝ) < 10) : Set ℝ)]
          fun y ↦ -g * (12 * deriv sweManufWeight2 y)) ∧
        ((fun y ↦ (sweAdjointInit2 (by norm_num : (0 : ℝ) < 10) g hBar w : ℝ → SWECoord) y 1)
            =ᵐ[volume.restrict (heatDomain (by norm_num : (0 : ℝ) < 10) : Set ℝ)] 0) := by
  intro wVec
  let hD : (0 : ℝ) < 10 := by norm_num
  refine ⟨fun x ↦ ?_, ?_⟩
  · have h0 : (fun y ↦ sweFluxTransposeMul g sweManufDepth y (wVec y) 0) =
        fun y ↦ (g * 12) * sweManufWeight2 y := funext fun y ↦ by
      simp [wVec, sweManufDepth_eq, mul_assoc]
    have h1 : (fun y ↦ sweFluxTransposeMul g sweManufDepth y (wVec y) 1) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ by simp [wVec]
    rw [h0, h1, deriv_const_mul _ (contDiff_sweManufWeight2.differentiable one_ne_zero x),
      deriv_const', neg_zero]
    exact ⟨by ring, rfl⟩
  · have hh_cd : ContDiff ℝ 1 sweManufDepth := by
      have heq : sweManufDepth = fun _ ↦ (12 : ℝ) := funext sweManufDepth_eq
      rw [heq]
      exact contDiff_const
    obtain ⟨hBar, hhBar_v, hhBar_g⟩ := exists_w1p_of_contDiff hD sweManufDepth hh_cd
    obtain ⟨w₂, hw₂_v, hw₂_g⟩ := exists_w1p0_of_contDiff hD sweManufWeight2
      contDiff_sweManufWeight2 sweManufWeight2_boundary.1 sweManufWeight2_boundary.2
    refine ⟨hBar, (0, w₂), hhBar_v, ?_, ?_, ?_, ?_⟩
    · change (fun y ↦ (sweAdjointInit1 hD (0, w₂) : ℝ → SWECoord) y 0) =ᵐ[
          volume.restrict (heatDomain hD : Set ℝ)] 0
      rw [sweAdjointInit1_eq, sweEmbed_apply]
      filter_upwards [swePairLp_fst_ae (volume.restrict (heatDomain hD : Set ℝ))
          (TauCeti.W1p.valueL (0 : TauCeti.W1p volume (heatDomain hD) 2), heatEmbed hD w₂),
        Lp.coeFn_zero ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))] with y hy hz
      rw [hy, map_zero, hz, Pi.zero_apply]
    · change (fun y ↦ (sweAdjointInit1 hD (0, w₂) : ℝ → SWECoord) y 1) =ᵐ[
          volume.restrict (heatDomain hD : Set ℝ)] sweManufWeight2
      rw [sweAdjointInit1_eq, sweEmbed_apply]
      filter_upwards [swePairLp_snd_ae (volume.restrict (heatDomain hD : Set ℝ))
          (TauCeti.W1p.valueL (0 : TauCeti.W1p volume (heatDomain hD) 2), heatEmbed hD w₂),
        hw₂_v] with y hy hv
      rw [hy, heatEmbed_apply, hv]
    · let gh₂ : TauCeti.W1p volume (heatDomain hD) 2 :=
        g • w1pMulInterval hD hBar (w₂ : TauCeti.W1p volume (heatDomain hD) 2)
      let p : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) ×
          Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
        (-TauCeti.W1p.gradient gh₂,
         -TauCeti.W1p.gradient (0 : TauCeti.W1p volume (heatDomain hD) 2))
      have hgrad_gh₂ : TauCeti.W1p.gradient gh₂ =ᵐ[volume.restrict (heatDomain hD : Set ℝ)]
          fun y ↦ g * (12 * deriv sweManufWeight2 y) := by
        have hsmul : TauCeti.W1p.gradient gh₂ = g • TauCeti.W1p.gradient
            (w1pMulInterval hD hBar (w₂ : TauCeti.W1p volume (heatDomain hD) 2)) := by
          dsimp only [gh₂]
          rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
        rw [hsmul]
        filter_upwards [Lp.coeFn_smul g (TauCeti.W1p.gradient
            (w1pMulInterval hD hBar (w₂ : TauCeti.W1p volume (heatDomain hD) 2))),
          gradient_w1pMulInterval_ae hD hBar (w₂ : TauCeti.W1p volume (heatDomain hD) 2),
          hhBar_v, hhBar_g, hw₂_v, hw₂_g] with y hsm hmul hhv hhg hwv hwg
        have hder0 : deriv sweManufDepth y = 0 := by
          have : sweManufDepth = fun _ ↦ (12 : ℝ) := funext sweManufDepth_eq
          rw [this, deriv_const']
        rw [hsm, Pi.smul_apply, smul_eq_mul, hmul, hhg, hder0, hhv, sweManufDepth_eq, hwg]
        ring
      change (fun y ↦ (sweAdjointInit2 hD g hBar (0, w₂) : ℝ → SWECoord) y 0) =ᵐ[
          volume.restrict (heatDomain hD : Set ℝ)]
        fun y ↦ -g * (12 * deriv sweManufWeight2 y)
      rw [sweAdjointInit2_eq]
      filter_upwards [swePairLp_fst_ae (volume.restrict (heatDomain hD : Set ℝ)) p,
        Lp.coeFn_neg (TauCeti.W1p.gradient gh₂), hgrad_gh₂] with y hy hn hg'
      change (swePairLp (volume.restrict (heatDomain hD : Set ℝ)) p : ℝ → SWECoord) y 0 =
        -g * (12 * deriv sweManufWeight2 y)
      rw [hy]
      dsimp only [p]
      rw [hn, Pi.neg_apply, hg']
      ring
    · let p : Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) ×
          Lp ℝ 2 (volume.restrict (heatDomain hD : Set ℝ)) :=
        (-TauCeti.W1p.gradient
          (g • w1pMulInterval hD hBar (w₂ : TauCeti.W1p volume (heatDomain hD) 2)),
         -TauCeti.W1p.gradient (0 : TauCeti.W1p volume (heatDomain hD) 2))
      have hp1 : p.2 = 0 := by
        dsimp only [p]
        rw [← TauCeti.W1p.gradientL_apply, map_zero, neg_zero]
      change (fun y ↦ (sweAdjointInit2 hD g hBar (0, w₂) : ℝ → SWECoord) y 1) =ᵐ[
          volume.restrict (heatDomain hD : Set ℝ)] 0
      rw [sweAdjointInit2_eq]
      filter_upwards [swePairLp_snd_ae (volume.restrict (heatDomain hD : Set ℝ)) p,
        Lp.coeFn_zero ℝ 2 (volume.restrict (heatDomain hD : Set ℝ))] with y hy hz
      change (swePairLp (volume.restrict (heatDomain hD : Set ℝ)) p : ℝ → SWECoord) y 1 = 0
      rw [hy, hp1, hz, Pi.zero_apply]

end SWEManufactured

/-! ### 4. Sections 5.4–5.6: 1D Linearized SWE Physical Benchmarks (`Constant`, `Shelf`, `Reef`) -/

section SWEBenchmarks

/-- Domain length `D = 400` for `\S 5.4` (`SWE_Constant`). -/
def sweConstantDomainLength : ℝ := 400

/-- Final time `T = 200` for `\S 5.4` (`SWE_Constant`). -/
def sweConstantFinalTime : ℝ := 200

/-- Constant bathymetry `B(x) = -0.1` for `\S 5.4` (`SWE_Constant`). -/
def sweConstantBathymetry (_ : ℝ) : ℝ := -1 / 10

/-- Rest-state height `\bar{η} = 1` for `\S 5.4` (`SWE_Constant`). -/
def sweConstantEtaBar : ℝ := 1

/-- Rest-state water depth `\bar{h}(x) = \bar{η} - B(x)` for `\S 5.4` (`SWE_Constant`). -/
def sweConstantDepth (x : ℝ) : ℝ :=
  sweConstantEtaBar - sweConstantBathymetry x

/-- Initial wave height `η₀(x)` for `\S 5.4` (`SWE_Constant`). -/
def sweConstantEta0 (x : ℝ) : ℝ :=
  if 100 < x ∧ x < 150 then (4 / 3906250) * (x - 100) ^ 2 * (x - 150) ^ 2 else 0

/-- Nonzero weight component `w₁(x)` for `\S 5.4` (`SWE_Constant`). -/
def sweConstantWeight1 (x : ℝ) : ℝ :=
  if 160 < x ∧ x < 200 then (1 / 200000) * (x - 160) ^ 2 * (x - 200) ^ 2 else 0

/-- Threshold `R = 2` for `\S 5.4` (`SWE_Constant`). -/
def sweConstantThreshold : ℝ := 2

theorem sweConstantDepth_pos (x : ℝ) (_ : x ∈ Set.Icc 0 sweConstantDomainLength) :
    0 < sweConstantDepth x := by
  simp only [sweConstantDepth, sweConstantEtaBar, sweConstantBathymetry]
  norm_num

theorem contDiff_sweConstantEta0 : ContDiff ℝ 1 sweConstantEta0 :=
  contDiff_bumpQuartic 100 150 (4 / 3906250) (by norm_num)

theorem contDiff_sweConstantWeight1 : ContDiff ℝ 1 sweConstantWeight1 :=
  contDiff_bumpQuartic 160 200 (1 / 200000) (by norm_num)

theorem sweConstant_boundary_vanishing :
    sweConstantEta0 0 = 0 ∧ sweConstantEta0 sweConstantDomainLength = 0 ∧
      sweConstantWeight1 0 = 0 ∧ sweConstantWeight1 sweConstantDomainLength = 0 :=
  ⟨bumpQuartic_eq_zero_of_le_left (by norm_num),
    bumpQuartic_eq_zero_of_ge_right (by norm_num [sweConstantDomainLength]),
    bumpQuartic_eq_zero_of_le_left (by norm_num),
    bumpQuartic_eq_zero_of_ge_right (by norm_num [sweConstantDomainLength])⟩

theorem sweConstantDomainLength_pos : 0 < sweConstantDomainLength := by
  norm_num [sweConstantDomainLength]

/-- Adjoint terminal conditions `ψ⁽¹⁾(x) = (w₁(x), 0)` and `ψ⁽²⁾(x) = (0, -w₁'(x))` for `\S 5.4`,
verified both pointwise via `sweFluxTransposeMul` and in `SWESpace` via `sweAdjointInit1` /
`sweAdjointInit2`. -/
theorem sweConstant_adj_inits (g : ℝ) :
    let wVec : ℝ → SWECoord := fun y ↦ WithLp.toLp 2 ![sweConstantWeight1 y, 0]
    (∀ x : ℝ,
      -deriv (fun y ↦ sweFluxTransposeMul g sweConstantDepth y (wVec y) 0) x = 0 ∧
        -deriv (fun y ↦ sweFluxTransposeMul g sweConstantDepth y (wVec y) 1) x =
          -deriv sweConstantWeight1 x) ∧
      ∃ (hBar : TauCeti.W1p volume (heatDomain sweConstantDomainLength_pos) 2)
        (w : SWESpace sweConstantDomainLength_pos),
        (TauCeti.W1p.value hBar =ᵐ[
          volume.restrict (heatDomain sweConstantDomainLength_pos : Set ℝ)] sweConstantDepth) ∧
        ((fun y ↦ (sweAdjointInit1 sweConstantDomainLength_pos w : ℝ → SWECoord) y 0) =ᵐ[
          volume.restrict (heatDomain sweConstantDomainLength_pos : Set ℝ)]
            sweConstantWeight1) ∧
        ((fun y ↦ (sweAdjointInit1 sweConstantDomainLength_pos w : ℝ → SWECoord) y 1) =ᵐ[
          volume.restrict (heatDomain sweConstantDomainLength_pos : Set ℝ)] 0) ∧
        ((fun y ↦ (sweAdjointInit2 sweConstantDomainLength_pos g hBar w : ℝ → SWECoord) y 0)
            =ᵐ[volume.restrict (heatDomain sweConstantDomainLength_pos : Set ℝ)] 0) ∧
        ((fun y ↦ (sweAdjointInit2 sweConstantDomainLength_pos g hBar w : ℝ → SWECoord) y 1)
            =ᵐ[volume.restrict (heatDomain sweConstantDomainLength_pos : Set ℝ)]
          fun y ↦ -deriv sweConstantWeight1 y) := by
  refine sweBenchmark_adj_inits_helper g sweConstantDomainLength sweConstantDomainLength_pos
    sweConstantWeight1 sweConstantDepth (fun _ ↦ 0) contDiff_sweConstantWeight1 ∅
    Set.countable_empty ?_ ?_ (C := 0) (fun _ _ ↦ by simp) aestronglyMeasurable_const
  · have heq : sweConstantDepth = fun _ ↦ (11 / 10 : ℝ) := funext fun _ ↦ by
      simp [sweConstantDepth, sweConstantEtaBar, sweConstantBathymetry]; norm_num
    rw [heq]
    exact continuousOn_const
  · intro x _
    have heq : sweConstantDepth = fun _ ↦ (11 / 10 : ℝ) := funext fun _ ↦ by
      simp [sweConstantDepth, sweConstantEtaBar, sweConstantBathymetry]; norm_num
    rw [heq]
    exact hasDerivAt_const x (11 / 10 : ℝ)

/-- Domain length `D = 400000` for `\S 5.5` (`SWE_Shelf`). -/
def sweShelfDomainLength : ℝ := 400000

/-- Final time `T = 4200` for `\S 5.5` (`SWE_Shelf`). -/
def sweShelfFinalTime : ℝ := 4200

/-- Continental-shelf bathymetry `B(x)` for `\S 5.5` (`SWE_Shelf`). -/
def sweShelfBathymetry (x : ℝ) : ℝ :=
  if x ≤ 25000 then -200 else if x < 50000 then -(19 / 125) * x + 3600 else -4000

/-- Rest-state height `\bar{η} = 1` for `\S 5.5` (`SWE_Shelf`). -/
def sweShelfEtaBar : ℝ := 1

/-- Rest-state water depth `\bar{h}(x) = \bar{η} - B(x)` for `\S 5.5` (`SWE_Shelf`). -/
def sweShelfDepth (x : ℝ) : ℝ :=
  sweShelfEtaBar - sweShelfBathymetry x

/-- Initial wave height `η₀(x)` for `\S 5.5` (`SWE_Shelf`). -/
def sweShelfEta0 (x : ℝ) : ℝ :=
  if 100000 < x ∧ x < 150000 then
    (4 / (10 * (25000 : ℝ) ^ 4)) * (x - 100000) ^ 2 * (x - 150000) ^ 2
  else 0

/-- Nonzero weight component `w₁(x)` for `\S 5.5` (`SWE_Shelf`). -/
def sweShelfWeight1 (x : ℝ) : ℝ :=
  if 10000 < x ∧ x < 25000 then (1 / (7500 : ℝ) ^ 4) * (x - 10000) ^ 2 * (x - 25000) ^ 2 else 0

/-- Threshold `R = 1000` for `\S 5.5` (`SWE_Shelf`). -/
def sweShelfThreshold : ℝ := 1000

theorem sweShelfDepth_pos (x : ℝ) (_ : x ∈ Set.Icc 0 sweShelfDomainLength) :
    0 < sweShelfDepth x := by
  simp only [sweShelfDepth, sweShelfEtaBar, sweShelfBathymetry]
  split_ifs with h1 h2
  · norm_num
  · have hx : 25000 < x := not_le.mp h1
    linarith
  · norm_num

theorem contDiff_sweShelfEta0 : ContDiff ℝ 1 sweShelfEta0 :=
  contDiff_bumpQuartic 100000 150000 (4 / (10 * (25000 : ℝ) ^ 4)) (by norm_num)

theorem contDiff_sweShelfWeight1 : ContDiff ℝ 1 sweShelfWeight1 :=
  contDiff_bumpQuartic 10000 25000 (1 / (7500 : ℝ) ^ 4) (by norm_num)

theorem sweShelf_boundary_vanishing :
    sweShelfEta0 0 = 0 ∧ sweShelfEta0 sweShelfDomainLength = 0 ∧
      sweShelfWeight1 0 = 0 ∧ sweShelfWeight1 sweShelfDomainLength = 0 :=
  ⟨bumpQuartic_eq_zero_of_le_left (by norm_num),
    bumpQuartic_eq_zero_of_ge_right (by norm_num [sweShelfDomainLength]),
    bumpQuartic_eq_zero_of_le_left (by norm_num),
    bumpQuartic_eq_zero_of_ge_right (by norm_num [sweShelfDomainLength])⟩

theorem sweShelfDomainLength_pos : 0 < sweShelfDomainLength := by
  norm_num [sweShelfDomainLength]

/-- Adjoint terminal conditions `ψ⁽¹⁾(x) = (w₁(x), 0)` and `ψ⁽²⁾(x) = (0, -w₁'(x))` for `\S 5.5`,
verified both pointwise via `sweFluxTransposeMul` and in `SWESpace` via `sweAdjointInit1` /
`sweAdjointInit2`. -/
theorem sweShelf_adj_inits (g : ℝ) :
    let wVec : ℝ → SWECoord := fun y ↦ WithLp.toLp 2 ![sweShelfWeight1 y, 0]
    (∀ x : ℝ,
      -deriv (fun y ↦ sweFluxTransposeMul g sweShelfDepth y (wVec y) 0) x = 0 ∧
        -deriv (fun y ↦ sweFluxTransposeMul g sweShelfDepth y (wVec y) 1) x =
          -deriv sweShelfWeight1 x) ∧
      ∃ (hBar : TauCeti.W1p volume (heatDomain sweShelfDomainLength_pos) 2)
        (w : SWESpace sweShelfDomainLength_pos),
        (TauCeti.W1p.value hBar =ᵐ[
          volume.restrict (heatDomain sweShelfDomainLength_pos : Set ℝ)] sweShelfDepth) ∧
        ((fun y ↦ (sweAdjointInit1 sweShelfDomainLength_pos w : ℝ → SWECoord) y 0) =ᵐ[
          volume.restrict (heatDomain sweShelfDomainLength_pos : Set ℝ)]
            sweShelfWeight1) ∧
        ((fun y ↦ (sweAdjointInit1 sweShelfDomainLength_pos w : ℝ → SWECoord) y 1) =ᵐ[
          volume.restrict (heatDomain sweShelfDomainLength_pos : Set ℝ)] 0) ∧
        ((fun y ↦ (sweAdjointInit2 sweShelfDomainLength_pos g hBar w : ℝ → SWECoord) y 0)
            =ᵐ[volume.restrict (heatDomain sweShelfDomainLength_pos : Set ℝ)] 0) ∧
        ((fun y ↦ (sweAdjointInit2 sweShelfDomainLength_pos g hBar w : ℝ → SWECoord) y 1)
            =ᵐ[volume.restrict (heatDomain sweShelfDomainLength_pos : Set ℝ)]
          fun y ↦ -deriv sweShelfWeight1 y) := by
  let hBarDeriv : ℝ → ℝ := fun x ↦ if x ≤ 25000 then 0 else if x < 50000 then 19 / 125 else 0
  have hh_cont : ContinuousOn sweShelfDepth (Set.Icc 0 sweShelfDomainLength) := by
    have heq : sweShelfDepth = fun x ↦ 1 - (-200 + (-19 / 125) * max 0 (min x 50000 - 25000)) :=
      funext fun x ↦ by
        simp only [sweShelfDepth, sweShelfEtaBar, sweShelfBathymetry]
        split_ifs with h1 h2
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
        · have hx : 25000 < x := not_le.mp h1
          rw [min_eq_left h2.le, max_eq_right (by linarith)]; ring
        · have hx : 50000 ≤ x := not_lt.mp h2
          rw [min_eq_right hx, max_eq_right (by norm_num)]; norm_num
    rw [heq]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      1 - (-200 + (-19 / 125) * max 0 (min x 50000 - 25000))).continuousOn
  have hh_deriv : ∀ x ∈ Set.Ioo 0 sweShelfDomainLength \ ({25000, 50000} : Set ℝ),
      HasDerivAt sweShelfDepth (hBarDeriv x) x := by
    rintro x ⟨_, hxS⟩
    have hx25 : x ≠ 25000 := fun h ↦ hxS (by simp [h])
    have hx50 : x ≠ 50000 := fun h ↦ hxS (by simp [h])
    rcases lt_or_gt_of_ne hx25 with hlt25 | hgt25
    · have hder : hBarDeriv x = 0 := by simp [hBarDeriv, hlt25.le]
      rw [hder]
      refine (hasDerivAt_const x (201 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt25] with y hy
      simp [sweShelfDepth, sweShelfEtaBar, sweShelfBathymetry, hy.le]
      norm_num
    · rcases lt_or_gt_of_ne hx50 with hlt50 | hgt50
      · have hder : hBarDeriv x = 19 / 125 := by simp [hBarDeriv, not_le.mpr hgt25, hlt50]
        rw [hder]
        have hd : HasDerivAt (fun y : ℝ ↦ 1 - (-(19 / 125) * y + 3600)) (19 / 125) x := by
          simpa using ((hasDerivAt_id x).const_mul (-(19 / 125 : ℝ)) |>.add_const
            (3600 : ℝ) |>.const_sub (1 : ℝ)).congr_deriv (by ring)
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt25, hlt50⟩] with y hy
        simp [sweShelfDepth, sweShelfEtaBar, sweShelfBathymetry, not_le.mpr hy.1, hy.2]
      · have hder : hBarDeriv x = 0 := by
          simp [hBarDeriv, not_le.mpr hgt25, not_lt.mpr hgt50.le]
        rw [hder]
        refine (hasDerivAt_const x (4001 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hgt50] with y hy
        rw [Set.mem_Ioi] at hy
        have hnot25 : ¬ y ≤ 25000 := by linarith
        have hnot50 : ¬ y < 50000 := by linarith
        simp [sweShelfDepth, sweShelfEtaBar, sweShelfBathymetry, hnot25, hnot50]
        norm_num
  have hh'_bound : ∀ x ∈ Set.Ioo 0 sweShelfDomainLength, ‖hBarDeriv x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    dsimp only [hBarDeriv]
    split_ifs <;> norm_num
  have hh'_meas : AEStronglyMeasurable hBarDeriv
      (volume.restrict (Set.Ioo 0 sweShelfDomainLength)) :=
    (Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)).aestronglyMeasurable
  exact sweBenchmark_adj_inits_helper g sweShelfDomainLength sweShelfDomainLength_pos
    sweShelfWeight1 sweShelfDepth hBarDeriv contDiff_sweShelfWeight1 {25000, 50000}
    (Set.toFinite _).countable hh_cont hh_deriv hh'_bound hh'_meas

/-- Domain length `D = 400000` for `\S 5.6` (`SWE_Reef`). -/
def sweReefDomainLength : ℝ := 400000

/-- Final time `T = 4200` for `\S 5.6` (`SWE_Reef`). -/
def sweReefFinalTime : ℝ := 4200

/-- Sea-floor reef bathymetry `B(x)` for `\S 5.6` (`SWE_Reef`, verified against Figure 8(a)). -/
def sweReefBathymetry (x : ℝ) : ℝ :=
  if 200000 < x ∧ x < 250000 then
    -4000 - (50 / (25000 : ℝ) ^ 2) * (x - 200000) * (x - 250000)
  else -4000

/-- Rest-state height `\bar{η} = 1` for `\S 5.6` (`SWE_Reef`). -/
def sweReefEtaBar : ℝ := 1

/-- Rest-state water depth `\bar{h}(x) = \bar{η} - B(x)` for `\S 5.6` (`SWE_Reef`). -/
def sweReefDepth (x : ℝ) : ℝ :=
  sweReefEtaBar - sweReefBathymetry x

/-- Initial wave height `η₀(x)` for `\S 5.6` (`SWE_Reef`). -/
def sweReefEta0 (x : ℝ) : ℝ :=
  if 100000 < x ∧ x < 150000 then
    (4 / (10 * (25000 : ℝ) ^ 4)) * (x - 100000) ^ 2 * (x - 150000) ^ 2
  else 0

/-- Nonzero weight component `w₁(x)` for `\S 5.6` (`SWE_Reef`, verified against Figure 8(c)). -/
def sweReefWeight1 (x : ℝ) : ℝ :=
  if 10000 < x ∧ x < 25000 then (1 / (7500 : ℝ) ^ 4) * (x - 10000) ^ 2 * (x - 25000) ^ 2 else 0

/-- Threshold `R = 1000` for `\S 5.6` (`SWE_Reef`). -/
def sweReefThreshold : ℝ := 1000

theorem sweReefDepth_pos (x : ℝ) (_ : x ∈ Set.Icc 0 sweReefDomainLength) :
    0 < sweReefDepth x := by
  simp only [sweReefDepth, sweReefEtaBar, sweReefBathymetry]
  split_ifs with hx
  · nlinarith [hx.1, hx.2]
  · norm_num

theorem contDiff_sweReefEta0 : ContDiff ℝ 1 sweReefEta0 :=
  contDiff_bumpQuartic 100000 150000 (4 / (10 * (25000 : ℝ) ^ 4)) (by norm_num)

theorem contDiff_sweReefWeight1 : ContDiff ℝ 1 sweReefWeight1 :=
  contDiff_bumpQuartic 10000 25000 (1 / (7500 : ℝ) ^ 4) (by norm_num)

theorem sweReef_boundary_vanishing :
    sweReefEta0 0 = 0 ∧ sweReefEta0 sweReefDomainLength = 0 ∧
      sweReefWeight1 0 = 0 ∧ sweReefWeight1 sweReefDomainLength = 0 :=
  ⟨bumpQuartic_eq_zero_of_le_left (by norm_num),
    bumpQuartic_eq_zero_of_ge_right (by norm_num [sweReefDomainLength]),
    bumpQuartic_eq_zero_of_le_left (by norm_num),
    bumpQuartic_eq_zero_of_ge_right (by norm_num [sweReefDomainLength])⟩

theorem sweReefDomainLength_pos : 0 < sweReefDomainLength := by
  norm_num [sweReefDomainLength]

/-- Adjoint terminal conditions `ψ⁽¹⁾(x) = (w₁(x), 0)` and `ψ⁽²⁾(x) = (0, -w₁'(x))` for `\S 5.6`,
verified both pointwise via `sweFluxTransposeMul` and in `SWESpace` via `sweAdjointInit1` /
`sweAdjointInit2`. -/
theorem sweReef_adj_inits (g : ℝ) :
    let wVec : ℝ → SWECoord := fun y ↦ WithLp.toLp 2 ![sweReefWeight1 y, 0]
    (∀ x : ℝ,
      -deriv (fun y ↦ sweFluxTransposeMul g sweReefDepth y (wVec y) 0) x = 0 ∧
        -deriv (fun y ↦ sweFluxTransposeMul g sweReefDepth y (wVec y) 1) x =
          -deriv sweReefWeight1 x) ∧
      ∃ (hBar : TauCeti.W1p volume (heatDomain sweReefDomainLength_pos) 2)
        (w : SWESpace sweReefDomainLength_pos),
        (TauCeti.W1p.value hBar =ᵐ[
          volume.restrict (heatDomain sweReefDomainLength_pos : Set ℝ)] sweReefDepth) ∧
        ((fun y ↦ (sweAdjointInit1 sweReefDomainLength_pos w : ℝ → SWECoord) y 0) =ᵐ[
          volume.restrict (heatDomain sweReefDomainLength_pos : Set ℝ)]
            sweReefWeight1) ∧
        ((fun y ↦ (sweAdjointInit1 sweReefDomainLength_pos w : ℝ → SWECoord) y 1) =ᵐ[
          volume.restrict (heatDomain sweReefDomainLength_pos : Set ℝ)] 0) ∧
        ((fun y ↦ (sweAdjointInit2 sweReefDomainLength_pos g hBar w : ℝ → SWECoord) y 0)
            =ᵐ[volume.restrict (heatDomain sweReefDomainLength_pos : Set ℝ)] 0) ∧
        ((fun y ↦ (sweAdjointInit2 sweReefDomainLength_pos g hBar w : ℝ → SWECoord) y 1)
            =ᵐ[volume.restrict (heatDomain sweReefDomainLength_pos : Set ℝ)]
          fun y ↦ -deriv sweReefWeight1 y) := by
  let hBarDeriv : ℝ → ℝ := fun x ↦
    if 200000 < x ∧ x < 250000 then (50 / (25000 : ℝ) ^ 2) * (2 * x - 450000) else 0
  have hh_cont : ContinuousOn sweReefDepth (Set.Icc 0 sweReefDomainLength) := by
    let u : ℝ → ℝ := fun x ↦ max (min x 250000) 200000
    have heq : sweReefDepth = fun x ↦
        4001 + (50 / (25000 : ℝ) ^ 2) * ((u x - 200000) * (u x - 250000)) :=
      funext fun x ↦ by
        simp only [sweReefDepth, sweReefEtaBar, sweReefBathymetry, u]
        split_ifs with hx
        · have hmin : min x 250000 = x := min_eq_left hx.2.le
          have hmax : max x 200000 = x := max_eq_left hx.1.le
          rw [hmin, hmax]; ring
        · rcases le_or_gt x 200000 with hle | hgt
          · have hmin : min x 250000 = x := min_eq_left (by linarith)
            have hmax : max x 200000 = 200000 := max_eq_right hle
            rw [hmin, hmax]; norm_num
          · have hge : 250000 ≤ x := by by_contra hlt; exact hx ⟨hgt, not_le.mp hlt⟩
            rw [min_eq_right hge]
            have hmax : max (250000 : ℝ) 200000 = 250000 := max_eq_left (by norm_num)
            rw [hmax]; norm_num
    rw [heq]
    exact (by fun_prop : Continuous fun x : ℝ ↦
      4001 + (50 / (25000 : ℝ) ^ 2) * ((u x - 200000) * (u x - 250000))).continuousOn
  have hh_deriv : ∀ x ∈ Set.Ioo 0 sweReefDomainLength \ ({200000, 250000} : Set ℝ),
      HasDerivAt sweReefDepth (hBarDeriv x) x := by
    rintro x ⟨_, hxS⟩
    have hx200 : x ≠ 200000 := fun h ↦ hxS (by simp [h])
    have hx250 : x ≠ 250000 := fun h ↦ hxS (by simp [h])
    rcases lt_or_gt_of_ne hx200 with hlt200 | hgt200
    · have hder : hBarDeriv x = 0 := by
        have hnot : ¬ (200000 < x ∧ x < 250000) := fun h ↦ by linarith
        simp [hBarDeriv, hnot]
      rw [hder]
      refine (hasDerivAt_const x (4001 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Iio.mem_nhds hlt200] with y hy
      rw [Set.mem_Iio] at hy
      have hnot : ¬ (200000 < y ∧ y < 250000) := fun h ↦ by linarith
      simp [sweReefDepth, sweReefEtaBar, sweReefBathymetry, hnot]
      norm_num
    · rcases lt_or_gt_of_ne hx250 with hlt250 | hgt250
      · have hder : hBarDeriv x = (50 / (25000 : ℝ) ^ 2) * (2 * x - 450000) := by
          simp [hBarDeriv, hgt200, hlt250]
        rw [hder]
        have hd1 : HasDerivAt (fun y : ℝ ↦ y - 200000) 1 x := (hasDerivAt_id x).sub_const _
        have hd2 : HasDerivAt (fun y : ℝ ↦ y - 250000) 1 x := (hasDerivAt_id x).sub_const _
        have hd : HasDerivAt
            (fun y : ℝ ↦ 4001 + (50 / (25000 : ℝ) ^ 2) * ((y - 200000) * (y - 250000)))
            ((50 / (25000 : ℝ) ^ 2) * (2 * x - 450000)) x := by
          simpa using (((hd1.mul hd2).const_mul (50 / (25000 : ℝ) ^ 2)).const_add
            (4001 : ℝ)).congr_deriv (by ring)
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt200, hlt250⟩] with y hy
        simp [sweReefDepth, sweReefEtaBar, sweReefBathymetry, hy.1, hy.2]
        ring
      · have hder : hBarDeriv x = 0 := by
          have hnot : ¬ (200000 < x ∧ x < 250000) := fun h ↦ by linarith
          simp [hBarDeriv, hnot]
        rw [hder]
        refine (hasDerivAt_const x (4001 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioi.mem_nhds hgt250] with y hy
        rw [Set.mem_Ioi] at hy
        have hnot : ¬ (200000 < y ∧ y < 250000) := fun h ↦ by linarith
        simp [sweReefDepth, sweReefEtaBar, sweReefBathymetry, hnot]
        norm_num
  have hh'_bound : ∀ x ∈ Set.Ioo 0 sweReefDomainLength, ‖hBarDeriv x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    dsimp only [hBarDeriv]
    split_ifs with hx
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hx.1, hx.2]
    · norm_num
  have hh'_meas : AEStronglyMeasurable hBarDeriv
      (volume.restrict (Set.Ioo 0 sweReefDomainLength)) :=
    (Measurable.ite (measurableSet_Ioo (a := (200000 : ℝ)) (b := 250000))
      (by fun_prop) measurable_const).aestronglyMeasurable
  exact sweBenchmark_adj_inits_helper g sweReefDomainLength sweReefDomainLength_pos
    sweReefWeight1 sweReefDepth hBarDeriv contDiff_sweReefWeight1 {200000, 250000}
    (Set.toFinite _).countable hh_cont hh_deriv hh'_bound hh'_meas

end SWEBenchmarks

end Papers.arxiv_2111_09834

end

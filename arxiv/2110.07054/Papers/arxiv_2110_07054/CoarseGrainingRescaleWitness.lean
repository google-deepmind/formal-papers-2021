module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bruna, M. Burger, A. Esposito, S. M.
   Schulz, "Phase Separation in Systems of Interacting Active Brownian Particles",
   arXiv:2110.07054 (v4), https://arxiv.org/abs/2110.07054. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07054.CoarseGrainingRescale

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2110_07054.EntropyDissipation

/-!
# Explicit Discrepancy Witnesses for Model 1 Non-Dimensional Rescaling

This module provides explicit trigonometric and compactly supported radial repulsive witnesses for
the Model 1 non-dimensional rescaling discrepancy in Section 2.5 of *Phase Separation in Systems of
Interacting Active Brownian Particles* (`arXiv:2110.07054v4`), verified under standard Lean
axioms.

## Main declarations

* Trigonometric witness (`testCosPotential`, `testCosDensity`) and exact Model 1 discrepancy
  results (`rescale_model1_sqrt_fails_of_ne`, `rescale_model1_sqrt_fails_example_four_one`,
  `rescale_model1_sqrt_agrees_of_eq`).
* Smooth compactly supported radial repulsive bump profile (`radialBump`, `radialBumpTorus`),
  periodic phase density (`testCosPhase`), and standing-hypothesis-compliant discrepancy witness
  (`exists_radial_repulsive_rescale_sqrt_failure`).

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`, Section 2.5, line 526).

## Formalization Notes

* In Section 2.5 (`\label{sec:rescale}`, `p1_arxivF.tex`, line
  526), the scaling `u_hat(x_hat) = u(x) / √(D_R D_T)` agrees with the rescaled Model 1 evolution
  when `D_T = D_R` (`rescale_model1_sqrt_agrees_of_eq`) and otherwise differs from
  `D_R⁻¹ * unrescaledModel1RHS_lift` under both Haar-normalized and Lebesgue convolutions when
  `D_T ≠ D_R` (`rescale_model1_sqrt_fails_of_ne`, `rescale_model1_sqrt_fails_example_four_one`,
  `exists_radial_repulsive_rescale_sqrt_failure`).
-/

public section
noncomputable section
namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal Pointwise RealInnerProductSpace

/-! ### Explicit refutation of the `u / √(D_R D_T)` scaling in Model 1 when `D_T ≠ D_R` -/

/-- Smooth `1`-periodic test potential `u(y) = cos(2π y₀)`. -/
def testCosPotential (y : Fin 2 → ℝ) : ℝ := Real.cos (2 * Real.pi * y 0)
@[simp, grind =] theorem testCosPotential_apply (y : Fin 2 → ℝ) :
    testCosPotential y = Real.cos (2 * Real.pi * y 0) := by rfl

/-- Smooth `1`-periodic positive test density `f(x, θ) = (1 + (1/2) cos(2π x₀)) / (2π)`. -/
def testCosDensity (q : (Fin 2 → ℝ) × ℝ) : ℝ :=
  (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * q.1 0)) / (2 * Real.pi)
@[simp, grind =] theorem testCosDensity_apply (q : (Fin 2 → ℝ) × ℝ) :
    testCosDensity q =
      (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * q.1 0)) / (2 * Real.pi) := by rfl

private lemma contDiff_testCosPotential : ContDiff ℝ 2 testCosPotential :=
  Real.contDiff_cos.comp (contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff)

private lemma contDiff_testCosDensity : ContDiff ℝ 2 testCosDensity :=
  (contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      contDiff_fst))))).div_const _

private lemma liftSpaceDensity_testCosDensity (x : Fin 2 → ℝ) :
    liftSpaceDensity testCosDensity x = 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0) := by
  simp_rw [liftSpaceDensity_apply, testCosDensity_apply, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero]; field_simp [Real.two_pi_pos.ne']

private lemma liftBoxConv_one_testCos (x : Fin 2 → ℝ) :
    liftBoxConv 1 testCosPotential (liftSpaceDensity testCosDensity) x =
      (1 / 4 : ℝ) * Real.cos (2 * Real.pi * x 0) := by
  simp_rw [liftBoxConv_apply, liftSpaceDensity_testCosDensity, testCosPotential_apply]
  have hint : (∫ y₀ in (0 : ℝ)..1, ∫ y₁ in (0 : ℝ)..1,
      Real.cos (2 * Real.pi * (x - ![y₀, y₁]) 0) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * ![y₀, y₁] 0))) =
      ∫ y₀ in (0 : ℝ)..1, Real.cos (2 * Real.pi * (x 0 - y₀)) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y₀)) :=
    intervalIntegral.integral_congr fun y₀ _ ↦ by
      simp [Pi.sub_apply, intervalIntegral.integral_const]
  have h2 : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hc0 : (∫ y₀ in (0 : ℝ)..1, Real.cos (2 * Real.pi * y₀)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos h2, integral_cos]; simp [Real.sin_two_pi]
  have hs0 : (∫ y₀ in (0 : ℝ)..1, Real.sin (2 * Real.pi * y₀)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.sin h2, integral_sin]; simp [Real.cos_two_pi]
  have hc2 : (∫ y₀ in (0 : ℝ)..1, Real.cos (2 * Real.pi * y₀) ^ 2) = 1 / 2 := by
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t ^ 2) h2, integral_cos_sq]
    simp [Real.sin_two_pi]; field_simp [h2]
  have hsc0 :
      (∫ y₀ in (0 : ℝ)..1, Real.sin (2 * Real.pi * y₀) * Real.cos (2 * Real.pi * y₀)) = 0 := by
    simp_rw [fun y₀ ↦ show Real.sin (2 * Real.pi * y₀) * Real.cos (2 * Real.pi * y₀) =
      (1 / 2 : ℝ) * Real.sin (4 * Real.pi * y₀) by
        rw [show 4 * Real.pi * y₀ = 2 * (2 * Real.pi * y₀) by ring, Real.sin_two_mul]; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left Real.sin
        (by positivity : (4 * Real.pi : ℝ) ≠ 0), integral_sin]
    simp [show (4 * Real.pi * 1 : ℝ) = 2 * Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
      Real.cos_two_pi]
  have hadd : ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      (∫ y₀ in (0 : ℝ)..1, f y₀ + g y₀) =
        (∫ y₀ in (0 : ℝ)..1, f y₀) + ∫ y₀ in (0 : ℝ)..1, g y₀ :=
    fun _ _ hf hg ↦ intervalIntegral.integral_add (hf.intervalIntegrable 0 1)
      (hg.intervalIntegrable 0 1)
  rw [hint, show (fun y₀ ↦ Real.cos (2 * Real.pi * (x 0 - y₀)) *
      (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y₀))) = fun y₀ ↦
      Real.cos (2 * Real.pi * x 0) * Real.cos (2 * Real.pi * y₀) +
      Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * y₀) +
      ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0)) * Real.cos (2 * Real.pi * y₀) ^ 2 +
      ((1 / 2 : ℝ) * Real.sin (2 * Real.pi * x 0)) *
        (Real.sin (2 * Real.pi * y₀) * Real.cos (2 * Real.pi * y₀)) from funext fun y₀ ↦ by
        rw [mul_sub, Real.cos_sub]; ring,
    hadd _ _ (by continuity) (by continuity), hadd _ _ (by continuity) (by continuity),
    hadd _ _ (by continuity) (by continuity)]
  simp_rw [intervalIntegral.integral_const_mul]; rw [hc0, hs0, hc2, hsc0]; ring

private lemma liftSpatialPartDeriv_cos0 (a b : ℝ) (x : Fin 2 → ℝ) :
    liftSpatialPartDeriv (fun y ↦ a + b * Real.cos (2 * Real.pi * y 0)) 0 x =
      -(2 * Real.pi * b) * Real.sin (2 * Real.pi * x 0) ∧
    liftSpatialPartDeriv (fun y ↦ a + b * Real.cos (2 * Real.pi * y 0)) 1 x = 0 := by
  refine ⟨?_, ?_⟩
  · rw [liftSpatialPartDeriv_apply]
    have h1 := (((Real.hasDerivAt_cos (2 * Real.pi * x 0)).comp (x 0)
      ((hasDerivAt_id (x 0)).const_mul (2 * Real.pi))).const_mul b).const_add a
    exact ((h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Function.comp_def]; rw [Function.update_self])).congr_deriv (by ring)).deriv
  · rw [liftSpatialPartDeriv_apply, show (fun s : ℝ ↦
        a + b * Real.cos (2 * Real.pi * Function.update x 1 s 0)) =
      fun _ ↦ a + b * Real.cos (2 * Real.pi * x 0) from funext fun _ ↦ by simp, deriv_const']

private lemma eval_cos0_interaction_zero (a b : ℝ) :
    liftDivX (fun η ↦ testCosDensity η • liftSpatialGrad
      (fun y ↦ a + b * Real.cos (2 * Real.pi * y 0)) η.1) (0, 0) =
      -(3 : ℝ) * Real.pi * b := by
  rw [liftDivX_apply, Fin.sum_univ_two]
  simp_rw [PiLp.smul_apply, smul_eq_mul, liftSpatialGrad_apply_coord,
    fun x ↦ (liftSpatialPartDeriv_cos0 a b x).1, fun x ↦ (liftSpatialPartDeriv_cos0 a b x).2,
    mul_zero, show liftSpatialPartDeriv (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) 1 0 = 0 from by
      simp [liftSpatialPartDeriv_apply], add_zero, liftSpatialPartDeriv_apply]
  have hf_d : HasDerivAt
      (fun s : ℝ ↦ testCosDensity (Function.update (0 : Fin 2 → ℝ) 0 s, 0)) 0 0 :=
    (((((Real.hasDerivAt_cos (2 * Real.pi * 0)).comp (0 : ℝ)
      ((hasDerivAt_id 0).const_mul (2 * Real.pi))).const_mul (1 / 2 : ℝ)).const_add
      1).div_const (2 * Real.pi)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [testCosDensity_apply]) |>.congr_deriv
      (by simp)
  have hg_d : HasDerivAt (fun s : ℝ ↦ -(2 * Real.pi * b) * Real.sin
      (2 * Real.pi * Function.update (0 : Fin 2 → ℝ) 0 s 0)) (-(4 * Real.pi ^ 2 * b)) 0 :=
    (((Real.hasDerivAt_sin (2 * Real.pi * 0)).comp (0 : ℝ)
      ((hasDerivAt_id 0).const_mul (2 * Real.pi))).const_mul
      (-(2 * Real.pi * b))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        dsimp only [Function.comp_def]; rw [Function.update_self]) |>.congr_deriv
      (by simp; ring)
  exact ((hf_d.mul hg_d).congr_deriv (by
    simp [testCosDensity_apply]; field_simp [Real.pi_ne_zero]; ring)).deriv

private lemma sqrt_div_sub_one_ne_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    √(a / b) - 1 ≠ 0 := fun h ↦ hab (by
  have h1 := congrArg (· ^ 2) (sub_eq_zero.mp h)
  rwa [one_pow, Real.sq_sqrt (div_nonneg ha hb.le), div_eq_one_iff_eq hb.ne'] at h1)

/-- Explicit refutation of the printed `u_hat(x_hat) = u(x) / √(D_R D_T)` scaling in Model 1
for all `0 < D_T`, `0 < D_R` with `D_T ≠ D_R` under both Haar-normalized and Lebesgue
convolutions, with exact discrepancy formulas. -/
theorem rescale_model1_sqrt_fails_of_ne (v₀ : ℝ) {DT DR : ℝ} (hDT : 0 < DT) (hDR : 0 < DR)
    (hne : DT ≠ DR) :
    let L : ℝ := √(DT / DR); let Pe : ℝ := v₀ / √(DR * DT)
    let f_hat : ((Fin 2 → ℝ) × ℝ) → ℝ := fun η ↦ testCosDensity (L • η.1, η.2)
    let u_paper : (Fin 2 → ℝ) → ℝ := fun x_hat ↦ testCosPotential (L • x_hat) / √(DR * DT)
    (liftModel1RHS L⁻¹ Pe u_paper f_hat (0, 0) -
        DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR testCosPotential testCosDensity (0, 0) =
      -(3 / 4 : ℝ) * (Real.pi / DR) * (√(DT / DR) - 1)) ∧
    (liftModel1RHSBox L⁻¹ Pe u_paper f_hat (0, 0) -
        DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR testCosPotential testCosDensity (0, 0) =
      -(3 / 4 : ℝ) * (Real.pi / DR) * (√(DR / DT) - 1)) ∧
    liftModel1RHS L⁻¹ Pe u_paper f_hat (0, 0) ≠
      DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR testCosPotential testCosDensity (0, 0) ∧
    liftModel1RHSBox L⁻¹ Pe u_paper f_hat (0, 0) ≠
      DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR testCosPotential testCosDensity (0, 0) := by
  intro L Pe f_hat u_paper
  have hdiff := unrescaledModel1RHS_rescale_sqrt_diff v₀ hDT hDR
    contDiff_testCosPotential contDiff_testCosDensity (0, 0)
  dsimp only at hdiff
  have hev : liftDivX (fun η ↦ testCosDensity η • liftSpatialGrad
      (liftBoxConv 1 testCosPotential (liftSpaceDensity testCosDensity)) η.1) (0, 0) =
      -(3 / 4 : ℝ) * Real.pi := by
    rw [show liftBoxConv 1 testCosPotential (liftSpaceDensity testCosDensity) =
        fun x ↦ 0 + (1 / 4 : ℝ) * Real.cos (2 * Real.pi * x 0) from
      funext fun x ↦ by rw [liftBoxConv_one_testCos, zero_add], eval_cos0_interaction_zero]; ring
  rw [smul_zero, hev] at hdiff
  have hd_norm : liftModel1RHS L⁻¹ Pe u_paper f_hat (0, 0) -
      DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR testCosPotential testCosDensity (0, 0) =
      -(3 / 4 : ℝ) * (Real.pi / DR) * (√(DT / DR) - 1) := by rw [hdiff.1]; ring
  have hd_box : liftModel1RHSBox L⁻¹ Pe u_paper f_hat (0, 0) -
      DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR testCosPotential testCosDensity (0, 0) =
      -(3 / 4 : ℝ) * (Real.pi / DR) * (√(DR / DT) - 1) := by rw [hdiff.2]; ring
  have hne0 : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
      -(3 / 4 : ℝ) * (Real.pi / DR) * (√(a / b) - 1) ≠ 0 := fun ha hb hab ↦
    mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero Real.pi_ne_zero hDR.ne'))
      (sqrt_div_sub_one_ne_zero ha.le hb hab)
  exact ⟨hd_norm, hd_box, sub_ne_zero.mp (hd_norm ▸ hne0 hDT hDR hne),
    sub_ne_zero.mp (hd_box ▸ hne0 hDR hDT hne.symm)⟩

/-- Concrete witness at `D_T = 4`, `D_R = 1`: `u / √(D_R D_T)` fails in both convolutions
(differing by `-3π/4` and `+3π/8`). -/
theorem rescale_model1_sqrt_fails_example_four_one (v₀ : ℝ) :
    let L : ℝ := √(4 / 1); let Pe : ℝ := v₀ / √(1 * 4)
    let f_hat : ((Fin 2 → ℝ) × ℝ) → ℝ := fun η ↦ testCosDensity (L • η.1, η.2)
    let u_paper : (Fin 2 → ℝ) → ℝ := fun x_hat ↦ testCosPotential (L • x_hat) / √(1 * 4)
    (liftModel1RHS L⁻¹ Pe u_paper f_hat (0, 0) -
        (1 : ℝ)⁻¹ * unrescaledModel1RHS_lift v₀ 4 1 testCosPotential testCosDensity (0, 0) =
      -(3 / 4 : ℝ) * Real.pi) ∧
    (liftModel1RHSBox L⁻¹ Pe u_paper f_hat (0, 0) -
        (1 : ℝ)⁻¹ * unrescaledModel1RHS_lift v₀ 4 1 testCosPotential testCosDensity (0, 0) =
      (3 / 8 : ℝ) * Real.pi) ∧
    liftModel1RHS L⁻¹ Pe u_paper f_hat (0, 0) ≠
      (1 : ℝ)⁻¹ * unrescaledModel1RHS_lift v₀ 4 1 testCosPotential testCosDensity (0, 0) ∧
    liftModel1RHSBox L⁻¹ Pe u_paper f_hat (0, 0) ≠
      (1 : ℝ)⁻¹ * unrescaledModel1RHS_lift v₀ 4 1 testCosPotential testCosDensity (0, 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := rescale_model1_sqrt_fails_of_ne v₀ (DT := 4) (DR := 1)
    (by norm_num) one_pos (by norm_num)
  have hrt4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  exact ⟨by rw [h1, show (4 : ℝ) / 1 = 4 by norm_num, hrt4]; ring,
    by rw [h2, Real.sqrt_div zero_le_one, Real.sqrt_one, hrt4]; ring, h3, h4⟩

/-- When `D_T = D_R`, `u_hat = u / √(D_R D_T)` coincides with both `u / D_T` and `u / D_R`, and
both rescalings agree with `D_R⁻¹ * unrescaledModel1RHS_lift`. -/
theorem rescale_model1_sqrt_agrees_of_eq (v₀ : ℝ) {D : ℝ} (hD : 0 < D)
    {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiff ℝ 2 u) {f : ((Fin 2 → ℝ) × ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (q : (Fin 2 → ℝ) × ℝ) :
    D⁻¹ * unrescaledModel1RHS_lift v₀ D D u f (√(D / D) • q.1, q.2) =
      liftModel1RHS (√(D / D))⁻¹ (v₀ / √(D * D))
        (fun x_hat ↦ u (√(D / D) • x_hat) / √(D * D))
        (fun η ↦ f (√(D / D) • η.1, η.2)) q ∧
    D⁻¹ * unrescaledModel1RHS_lift v₀ D D u f (√(D / D) • q.1, q.2) =
      liftModel1RHSBox (√(D / D))⁻¹ (v₀ / √(D * D))
        (fun x_hat ↦ u (√(D / D) • x_hat) / √(D * D))
        (fun η ↦ f (√(D / D) • η.1, η.2)) q := by
  have hsq : √(D * D) = D := Real.sqrt_mul_self hD.le
  exact ⟨by simpa [hsq] using unrescaledModel1RHS_rescale v₀ hD hD hu hf q,
    by simpa [hsq] using unrescaledModel1RHS_rescale_lebesgue v₀ hD hD hu hf q⟩

private def truncPow (a c : ℝ) (m : ℕ) (s : ℝ) : ℝ := if s < a then c * (a - s) ^ m else 0

private lemma continuous_truncPow_one (a c : ℝ) : Continuous (truncPow a c 1) := by
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := a)]
  refine ContinuousOn.union_of_isClosed (ContinuousOn.congr (f := fun s : ℝ ↦ c * (a - s))
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn fun s hs ↦ ?_)
    (ContinuousOn.congr (f := fun _ : ℝ ↦ (0 : ℝ)) continuous_const.continuousOn fun s hs ↦ by
      rw [truncPow, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hs))])
    isClosed_Iic isClosed_Ici
  rcases lt_or_eq_of_le hs with h | rfl
  · rw [truncPow, ite_eq_left_iff.mpr (fun hna ↦ absurd h hna), pow_one]
  · rw [truncPow, ite_eq_right_iff.mpr (fun ha ↦ absurd ha (lt_irrefl _))]; ring

private lemma hasDerivAt_truncPow_succ_succ (a c : ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (truncPow a c (k + 2)) (truncPow a (-c * (k + 2)) (k + 1) s) s := by
  rcases lt_trichotomy s a with hsa | rfl | has
  · have h1 : HasDerivAt (fun t : ℝ ↦ c * (a - t) ^ (k + 2))
        (truncPow a (-c * (k + 2)) (k + 1) s) s := by
      rw [truncPow, ite_eq_left_iff.mpr (fun h ↦ absurd hsa h)]
      exact (((((hasDerivAt_const s a).sub (hasDerivAt_id s)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).pow (k + 2)).const_mul c).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; push_cast; ring)
    exact h1.congr_of_eventuallyEq (Eventually.mono (isOpen_Iio.mem_nhds hsa)
      fun t (ht : t < a) ↦ by rw [truncPow, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)])
  · simp only [truncPow, lt_irrefl, ↓reduceIte, hasDerivAt_iff_isLittleO_nhds_zero, sub_zero,
      smul_zero]
    have hO : (fun h : ℝ ↦ truncPow s c (k + 2) (s + h)) =O[𝓝 0] fun h : ℝ ↦ h ^ 2 := by
      refine Asymptotics.isBigO_iff.2 ⟨|c|, Eventually.mono
        (Metric.closedBall_mem_nhds (0 : ℝ) one_pos) fun h hh ↦ ?_⟩
      rw [dist_zero_right, Real.norm_eq_abs] at hh; simp only [Real.norm_eq_abs, abs_pow]
      by_cases hlt : s + h < s
      · rw [truncPow, ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn),
          show s - (s + h) = -h by ring, abs_mul, abs_pow, abs_neg, pow_add]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (sq_nonneg |h|) (pow_le_one₀ (abs_nonneg h) hh)) (abs_nonneg c)
      · rw [truncPow, ite_eq_right_iff.mpr (fun hn ↦ absurd hn hlt), abs_zero]; positivity
    exact hO.trans_isLittleO (Asymptotics.isLittleO_pow_id one_lt_two)
  · rw [truncPow, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 has.le))]
    exact (hasDerivAt_const s 0).congr_of_eventuallyEq (Eventually.mono (isOpen_Ioi.mem_nhds has)
      fun t (ht : a < t) ↦ by
        rw [truncPow, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 ht.le))])

private lemma contDiff_truncPow (n : ℕ) (a c : ℝ) : ContDiff ℝ n (truncPow a c (n + 1)) := by
  induction n generalizing c with
  | zero => exact contDiff_zero.2 (continuous_truncPow_one a c)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv,
      show deriv (truncPow a c (n + 2)) = truncPow a (-c * (n + 2)) (n + 1) from
        funext fun s ↦ (hasDerivAt_truncPow_succ_succ a c n s).deriv]
    exact ⟨fun s ↦ (hasDerivAt_truncPow_succ_succ a c n s).differentiableAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ih (-c * (n + 2))⟩

/-- Smooth compactly supported repulsive radial bump profile
`U(r) = ((1/4)² - r²)⁴` for `|r| < 1/4` and `0` otherwise. -/
@[expose] def radialBump (r : ℝ) : ℝ :=
  if |r| < 1 / 4 then ((1 / 4 : ℝ) ^ 2 - r ^ 2) ^ 4 else 0

@[simp, grind =] theorem radialBump_apply (r : ℝ) :
    radialBump r = if |r| < 1 / 4 then ((1 / 4 : ℝ) ^ 2 - r ^ 2) ^ 4 else 0 := rfl

/-- For `r ≥ 0`, `radialBump r = if r < 1 / 4 then ((1 / 4)² - r²)⁴ else 0`. -/
theorem radialBump_eq_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    radialBump r = if r < 1 / 4 then ((1 / 4 : ℝ) ^ 2 - r ^ 2) ^ 4 else 0 := by
  rw [radialBump_apply, abs_of_nonneg hr]

private lemma radialBump_eq_truncPow (r : ℝ) :
    radialBump r = truncPow ((1 / 4 : ℝ) ^ 2) 1 4 (r ^ 2) := by
  have hiff : |r| < 1 / 4 ↔ r ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    conv_lhs => rw [← (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4))]
    exact sq_lt_sq.symm
  simp only [radialBump_apply, truncPow, one_mul, hiff]

private lemma contDiff_radialBump : ContDiff ℝ 3 radialBump := by
  rw [show radialBump = fun r ↦ truncPow ((1 / 4 : ℝ) ^ 2) 1 4 (r ^ 2) from
    funext radialBump_eq_truncPow]
  exact (contDiff_truncPow 3 _ _).comp ((contDiff_id.pow 2).of_le le_top)

private lemma hasDerivAt_radialBump {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 4) :
    HasDerivAt radialBump (-8 * r * ((1 / 4 : ℝ) ^ 2 - r ^ 2) ^ 3) r := by
  have hsub : HasDerivAt (fun t : ℝ ↦ (1 / 4 : ℝ) ^ 2 - t ^ 2) (-2 * r) r :=
    ((hasDerivAt_const r ((1 / 4 : ℝ) ^ 2)).sub (hasDerivAt_pow 2 r)).congr_deriv (by ring)
  exact ((hsub.pow 4).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds ⟨hr0, hr1⟩) fun t ⟨ht0, ht1⟩ ↦ by
      simp only [Pi.pow_apply, radialBump_eq_of_nonneg ht0.le,
        ite_eq_left_iff.mpr (fun h ↦ absurd ht1 h)])

private lemma strictAntiOn_radialBump : StrictAntiOn radialBump (Set.Icc (0 : ℝ) (1 / 4)) := by
  intro r₁ ⟨hr₁0, _⟩ r₂ ⟨hr₂0, hr₂1⟩ hlt
  rw [radialBump_eq_of_nonneg hr₁0, radialBump_eq_of_nonneg hr₂0,
    ite_eq_left_iff.mpr (fun h ↦ absurd (hlt.trans_le hr₂1) h)]
  have hpos1 : 0 < (1 / 4 : ℝ) ^ 2 - r₁ ^ 2 := by nlinarith
  split_ifs <;> [exact pow_lt_pow_left₀ (by nlinarith) (by nlinarith) (by norm_num); positivity]

/-- Periodized lift of `radialBump` onto `Fin 2 → ℝ`. -/
@[expose] def radialBumpPerLift (x : Fin 2 → ℝ) : ℝ :=
  radialBump (√((x 0 - round (x 0)) ^ 2 + (x 1 - round (x 1)) ^ 2))

@[simp, grind =] theorem radialBumpPerLift_apply (x : Fin 2 → ℝ) :
    radialBumpPerLift x =
      radialBump (√((x 0 - round (x 0)) ^ 2 + (x 1 - round (x 1)) ^ 2)) := rfl

private lemma radialBumpPerLift_eq_truncPow (x : Fin 2 → ℝ) :
    radialBumpPerLift x =
      truncPow ((1 / 4 : ℝ) ^ 2) 1 4 ((x 0 - round (x 0)) ^ 2 + (x 1 - round (x 1)) ^ 2) := by
  rw [radialBumpPerLift_apply, radialBump_eq_truncPow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

private lemma coord_sq_le_sum_sq (y : Fin 2 → ℝ) (i : Fin 2) : y i ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
  fin_cases i <;> [exact le_add_of_nonneg_right (sq_nonneg _);
    exact le_add_of_nonneg_left (sq_nonneg _)]

private lemma radialBumpPerLift_eq_on_Icc {x : Fin 2 → ℝ}
    (hx : ∀ i : Fin 2, x i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    radialBumpPerLift x = truncPow ((1 / 4 : ℝ) ^ 2) 1 4 (x 0 ^ 2 + x 1 ^ 2) := by
  rw [radialBumpPerLift_eq_truncPow]
  by_cases hlt : x 0 ^ 2 + x 1 ^ 2 < (1 / 4 : ℝ) ^ 2
  · have hr : ∀ i, round (x i) = 0 := fun i ↦ by
      have habs : |x i| < 1 / 4 := by
        rw [← (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4))]
        exact sq_lt_sq.1 (by linarith [coord_sq_le_sum_sq x i])
      exact round_eq_zero_iff.2 ⟨by linarith [(abs_lt.1 habs).1], by linarith [(abs_lt.1 habs).2]⟩
    simp [hr 0, hr 1]
  · have hsq : ∀ i, x i ^ 2 ≤ (x i - round (x i)) ^ 2 := fun i ↦ sq_le_sq.2 <| by
      by_cases hr0 : round (x i) = 0
      · rw [hr0, Int.cast_zero, sub_zero]
      · have h1 : (1 : ℝ) ≤ |(round (x i) : ℝ)| := by exact_mod_cast Int.one_le_abs hr0
        have h2 : |(round (x i) : ℝ)| - |x i| ≤ |x i - round (x i)| := by
          rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
        have h3 : |x i| ≤ 1 / 2 :=
          abs_le.2 ⟨by linarith [(Set.mem_Icc.1 (hx i)).1], (Set.mem_Icc.1 (hx i)).2⟩
        linarith
    have hnot : ¬ (x 0 - round (x 0)) ^ 2 + (x 1 - round (x 1)) ^ 2 < (1 / 4 : ℝ) ^ 2 :=
      by linarith [hsq 0, hsq 1]
    rw [truncPow, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      truncPow, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]

private lemma contDiff_radialBumpPerLift : ContDiff ℝ 3 radialBumpPerLift := by
  rw [contDiff_iff_contDiffAt]; intro x
  by_cases hlt : |x 0 - round (x 0)| < 1 / 2 ∧ |x 1 - round (x 1)| < 1 / 2
  · set m₀ : ℤ := round (x 0); set m₁ : ℤ := round (x 1)
    have hU : IsOpen {z : Fin 2 → ℝ | |z 0 - m₀| < 1 / 2 ∧ |z 1 - m₁| < 1 / 2} :=
      (isOpen_lt (continuous_abs.comp ((continuous_apply 0).sub continuous_const))
        continuous_const).inter (isOpen_lt (continuous_abs.comp
        ((continuous_apply 1).sub continuous_const)) continuous_const)
    let p := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ)
    have hcd : ContDiff ℝ 3 (fun z : Fin 2 → ℝ ↦
        truncPow ((1 / 4 : ℝ) ^ 2) 1 4 ((z 0 - m₀) ^ 2 + (z 1 - m₁) ^ 2)) :=
      (contDiff_truncPow 3 _ _).comp (((((p 0).contDiff.sub contDiff_const).pow 2).add
        (((p 1).contDiff.sub contDiff_const).pow 2)).of_le le_top)
    refine hcd.contDiffAt.congr_of_eventuallyEq (Eventually.mono (hU.mem_nhds hlt) fun z hz ↦ ?_)
    have hr : ∀ (y : ℝ) (m : ℤ), |y - m| < 1 / 2 → round y = m := fun y m hy ↦ by
      have h1 := round_add_intCast (y - m) m
      rwa [sub_add_cancel, round_eq_zero_iff.2 ⟨by linarith [(abs_lt.1 hy).1], (abs_lt.1 hy).2⟩,
        zero_add] at h1
    rw [radialBumpPerLift_eq_truncPow, hr (z 0) m₀ hz.1, hr (z 1) m₁ hz.2]
  · push Not at hlt
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, |x i₀ - round (x i₀)| = 1 / 2 := by
      by_cases h0 : |x 0 - round (x 0)| < 1 / 2
      · exact ⟨1, le_antisymm (abs_sub_round _) (hlt h0)⟩
      · exact ⟨0, le_antisymm (abs_sub_round _) (not_lt.1 h0)⟩
    have hV : IsOpen {z : Fin 2 → ℝ | |z i₀ - x i₀| < 1 / 8} :=
      isOpen_lt (continuous_abs.comp ((continuous_apply i₀).sub continuous_const)) continuous_const
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (Eventually.mono (hV.mem_nhds (by simp)) fun z hz ↦ ?_)
    have htri : (3 / 8 : ℝ) < |z i₀ - round (z i₀)| := by
      by_contra hnot
      have hlt_half : |x i₀ - round (z i₀)| < 1 / 2 := by
        have h1 := abs_add_le (x i₀ - z i₀) (z i₀ - round (z i₀))
        rw [sub_add_sub_cancel, abs_sub_comm (x i₀) (z i₀)] at h1; linarith [not_lt.1 hnot]
      have h0 : round (x i₀ - round (z i₀)) = 0 := round_eq_zero_iff.2
        ⟨by linarith [(abs_lt.1 hlt_half).1], (abs_lt.1 hlt_half).2⟩
      have h1 := round_add_intCast (x i₀ - round (z i₀)) (round (z i₀))
      rw [sub_add_cancel, h0, zero_add] at h1; rw [← h1, hi₀] at hlt_half; norm_num at hlt_half
    have hge_sq : (1 / 4 : ℝ) ^ 2 ≤ (z 0 - round (z 0)) ^ 2 + (z 1 - round (z 1)) ^ 2 :=
      le_trans (by linarith [pow_le_pow_left₀ (by norm_num) htri.le 2, sq_abs (z i₀ -
        round (z i₀))]) (coord_sq_le_sum_sq (fun i ↦ z i - round (z i)) i₀)
    rw [radialBumpPerLift_eq_truncPow, truncPow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hge_sq))]

private lemma periodic_radialBumpPerLift (m : Fin 2 → ℤ) :
    Function.Periodic radialBumpPerLift fun i ↦ (m i : ℝ) := fun x ↦ by
  simp only [radialBumpPerLift_apply, Pi.add_apply, round_add_intCast, Int.cast_add,
    add_sub_add_right_eq_sub]

private lemma exists_radialBumpTorus : ∃ u : SpatialTorus → ℝ, Continuous u ∧
    ∀ x, torusLift u x = radialBumpPerLift x := by
  simpa only [torusLift_apply] using exists_continuous_comp_coe_eq
    contDiff_radialBumpPerLift.continuous periodic_radialBumpPerLift

/-- Periodized smooth compactly supported radial repulsive potential on `SpatialTorus`. -/
def radialBumpTorus : SpatialTorus → ℝ := Classical.choose exists_radialBumpTorus

/-- The periodic lift `torusLift radialBumpTorus` coincides with `radialBumpPerLift`. -/
theorem torusLift_radialBumpTorus : torusLift radialBumpTorus = radialBumpPerLift :=
  funext (Classical.choose_spec exists_radialBumpTorus).2

/-- Smooth positive `1`-periodic test phase density on `PhaseTorus` lifting to `testCosDensity`. -/
@[expose] def testCosPhase (ξ : PhaseTorus) : ℝ :=
  (1 + (1 / 2 : ℝ) * (AddCircle.toCircle (ξ.1 0) : ℂ).re) / (2 * Real.pi)

@[simp, grind =] theorem testCosPhase_apply (ξ : PhaseTorus) :
    testCosPhase ξ =
      (1 + (1 / 2 : ℝ) * (AddCircle.toCircle (ξ.1 0) : ℂ).re) / (2 * Real.pi) := rfl

private lemma toCircle_unit_re_coe (r : ℝ) :
    (AddCircle.toCircle (r : UnitAddCircle) : ℂ).re = Real.cos (2 * Real.pi * r) := by
  have h := fourier_coe_apply (T := (1 : ℝ)) (n := (1 : ℤ)) (x := r); rw [fourier_one] at h
  rw [show (AddCircle.toCircle (r : UnitAddCircle) : ℂ) = Complex.exp
      ((2 * Real.pi * r : ℝ) * Complex.I) by rw [h]; congr 1; push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- `phaseLift testCosPhase` coincides with `testCosDensity`. -/
theorem phaseLift_testCosPhase : phaseLift testCosPhase = testCosDensity := by
  ext q; simp only [phaseLift_apply, testCosPhase_apply, testCosDensity_apply, toCircle_unit_re_coe]

private def radialBumpUnitSlice (z₀ : ℝ) : ℝ :=
  ∫ z₁ in (-1 / 2 : ℝ)..(1 / 2), truncPow ((1 / 4 : ℝ) ^ 2) 1 4 (z₀ ^ 2 + z₁ ^ 2)

private def radialBumpMoment0 : ℝ := ∫ z₀ in (-1 / 2 : ℝ)..(1 / 2), radialBumpUnitSlice z₀

private def radialBumpMoment1 : ℝ :=
  ∫ z₀ in (-1 / 2 : ℝ)..(1 / 2), radialBumpUnitSlice z₀ * Real.cos (2 * Real.pi * z₀)

private lemma intervalIntegral_unit_sub_periodic {g : ℝ → ℝ} (hg : Function.Periodic g 1)
    (x : ℝ) : (∫ y in (0 : ℝ)..1, g (x - y)) = ∫ z in (-1 / 2 : ℝ)..(1 / 2), g z := by
  have hper : Function.Periodic (fun y ↦ g (x - y)) 1 :=
    fun y ↦ (hg (x - (y + 1))).symm.trans (congrArg g (by ring))
  have h1 := (hper.intervalIntegral_add_eq 0 (x - 1 / 2)).symm
  have h2 := intervalIntegral.integral_comp_sub_left g x (a := x - 1 / 2) (b := x + 1 / 2)
  rw [zero_add, show x - 1 / 2 + 1 = x + 1 / 2 by ring] at h1
  rw [show x - (x + 1 / 2) = -1 / 2 by ring, show x - (x - 1 / 2) = 1 / 2 by ring] at h2
  rwa [← h1]

private lemma liftBoxConv_radialBump_testCos (x : Fin 2 → ℝ) :
    liftBoxConv 1 radialBumpPerLift (liftSpaceDensity testCosDensity) x =
      radialBumpMoment0 + (radialBumpMoment1 / 2) * Real.cos (2 * Real.pi * x 0) := by
  rw [liftBoxConv_apply]; simp_rw [liftSpaceDensity_testCosDensity, Matrix.cons_val_zero]
  let W : ℝ → ℝ := fun z₀ ↦ ∫ z₁ in (-1 / 2 : ℝ)..(1 / 2), radialBumpPerLift ![z₀, z₁]
  have hW_per : Function.Periodic W 1 := fun z₀ ↦ intervalIntegral.integral_congr fun z₁ _ ↦ by
    simpa only [show ![z₀ + 1, z₁] = ![z₀, z₁] + fun i : Fin 2 ↦
      ((![1, 0] : Fin 2 → ℤ) i : ℝ) by ext i; fin_cases i <;> simp] using
        periodic_radialBumpPerLift ![1, 0] ![z₀, z₁]
  have hW_eq : ∀ z₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), W z₀ = radialBumpUnitSlice z₀ :=
    fun z₀ hz₀ ↦ intervalIntegral.integral_congr fun z₁ hz₁ ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hz₁
      exact radialBumpPerLift_eq_on_Icc fun i ↦ by fin_cases i <;> [exact hz₀; exact hz₁]
  have hy₁ : ∀ y₀ : ℝ, (∫ y₁ in (0 : ℝ)..1, radialBumpPerLift (x - ![y₀, y₁]) *
        (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y₀))) =
      W (x 0 - y₀) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y₀)) := fun y₀ ↦ by
    rw [intervalIntegral.integral_mul_const]; congr 1
    have hper₁ : Function.Periodic (fun z₁ ↦ radialBumpPerLift ![x 0 - y₀, z₁]) 1 := fun z₁ ↦ by
      simpa only [show ![x 0 - y₀, z₁ + 1] = ![x 0 - y₀, z₁] + fun i : Fin 2 ↦
        ((![0, 1] : Fin 2 → ℤ) i : ℝ) by ext i; fin_cases i <;> simp] using
          periodic_radialBumpPerLift ![0, 1] ![x 0 - y₀, z₁]
    rw [show (fun y₁ : ℝ ↦ radialBumpPerLift (x - ![y₀, y₁])) =
        fun y₁ ↦ radialBumpPerLift ![x 0 - y₀, x 1 - y₁] from
      funext fun y₁ ↦ congrArg radialBumpPerLift (by ext i; fin_cases i <;> simp)]
    exact intervalIntegral_unit_sub_periodic hper₁ (x 1)
  have hper₀ : Function.Periodic
      (fun z₀ : ℝ ↦ W z₀ * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (x 0 - z₀)))) 1 :=
    fun z₀ ↦ by
      dsimp only; rw [hW_per z₀, show 2 * Real.pi * (x 0 - (z₀ + 1)) =
        2 * Real.pi * (x 0 - z₀) - 2 * Real.pi by ring, Real.cos_sub_two_pi]
  simp_rw [hy₁]
  rw [show (fun y₀ : ℝ ↦ W (x 0 - y₀) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * y₀))) =
      fun y₀ ↦ W (x 0 - y₀) * (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (x 0 - (x 0 - y₀)))) from
      funext fun y₀ ↦ by congr 1; simp only [sub_sub_cancel],
    intervalIntegral_unit_sub_periodic hper₀ (x 0)]
  let w := radialBumpUnitSlice
  let g1 : ℝ → ℝ := fun z₀ ↦ w z₀ * Real.cos (2 * Real.pi * z₀)
  let g2 : ℝ → ℝ := fun z₀ ↦ w z₀ * Real.sin (2 * Real.pi * z₀)
  have hw_cont : Continuous w :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (fun p : ℝ × ℝ ↦ truncPow ((1 / 4 : ℝ) ^ 2) 1 4 (p.1 ^ 2 + p.2 ^ 2)) from
        (contDiff_truncPow 3 ((1 / 4 : ℝ) ^ 2) 1).continuous.comp
          ((continuous_fst.pow 2).add (continuous_snd.pow 2))) (-1 / 2) (1 / 2)
  have hi0 : IntervalIntegrable w volume (-1 / 2) (1 / 2) := hw_cont.intervalIntegrable _ _
  have hi1 : IntervalIntegrable g1 volume (-1 / 2) (1 / 2) :=
    (hw_cont.mul (by continuity)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable g2 volume (-1 / 2) (1 / 2) :=
    (hw_cont.mul (by continuity)).intervalIntegrable _ _
  have hodd : (∫ z₀ in (-1 / 2 : ℝ)..(1 / 2), g2 z₀) = 0 := by
    have hs := intervalIntegral.integral_comp_sub_left g2 0 (a := -1 / 2) (b := 1 / 2)
    rw [show (fun z₀ : ℝ ↦ g2 (0 - z₀)) = fun z₀ ↦ -g2 z₀ from
      funext fun z₀ ↦ by simp [g2, w, radialBumpUnitSlice], intervalIntegral.integral_neg] at hs
    norm_num at hs; linarith
  rw [intervalIntegral.integral_congr (f := fun z₀ ↦ W z₀ *
      (1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (x 0 - z₀))))
      (g := fun z₀ ↦ w z₀ + ((1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0)) * g1 z₀ +
        ((1 / 2 : ℝ) * Real.sin (2 * Real.pi * x 0)) * g2 z₀) fun z₀ hz₀ ↦ by
      rw [Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)] at hz₀
      dsimp only [g1, g2]; rw [hW_eq z₀ hz₀, mul_sub, Real.cos_sub]; ring,
    intervalIntegral.integral_add (hi0.add (hi1.const_mul _)) (hi2.const_mul _),
    intervalIntegral.integral_add hi0 (hi1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hodd, mul_zero, add_zero]
  change radialBumpMoment0 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0) * radialBumpMoment1 = _
  ring

private lemma radialBumpMoment1_pos : 0 < radialBumpMoment1 := by
  let S : Set (ℝ × ℝ) := Set.Ioc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  let h : ℝ × ℝ → ℝ := fun p ↦
    truncPow ((1 / 4 : ℝ) ^ 2) 1 4 (p.1 ^ 2 + p.2 ^ 2) * Real.cos (2 * Real.pi * p.1)
  have hc : Continuous h := ((contDiff_truncPow 3 ((1 / 4 : ℝ) ^ 2) 1).continuous.comp
    ((continuous_fst.pow 2).add (continuous_snd.pow 2))).mul
    (Real.continuous_cos.comp (continuous_const.mul continuous_fst))
  have hfi : IntegrableOn h S (volume.prod volume) :=
    (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hpos : 0 < ∫ p in S, h p ∂(volume.prod volume) :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [h, truncPow]; split_ifs with hlt
      · have hz0 : |p.1| < 1 / 4 := by
          rw [← (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4))]
          exact sq_lt_sq.1 (by linarith [sq_nonneg p.2])
        exact mul_nonneg (by positivity) (Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [(abs_lt.1 hz0).1, Real.pi_pos],
           by nlinarith [(abs_lt.1 hz0).2, Real.pi_pos]⟩).le
      · simp) hfi).2 (lt_of_lt_of_le ((hc.isOpen_support.inter
        (isOpen_Ioo.prod isOpen_Ioo)).measure_pos (volume.prod volume)
        ⟨(0, 0), by simp [h, truncPow], ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩)
        (measure_mono (Set.inter_subset_inter_right _
          (Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self))))
  rw [MeasureTheory.setIntegral_prod h hfi] at hpos
  unfold radialBumpMoment1 radialBumpUnitSlice
  simpa only [h, ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_mul_const] using hpos

private lemma integral_testCosPhase : (∫ ξ : PhaseTorus, testCosPhase ξ) = 1 := by
  have hc_re : Continuous fun x : SpatialTorus ↦ (AddCircle.toCircle (x 0) : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp
      ((AddCircle.continuous_toCircle (T := (1 : ℝ))).comp (continuous_apply 0)))
  rw [integral_phaseTorus_eq (continuous_of_continuous_phaseLift
      (by rw [phaseLift_testCosPhase]; exact contDiff_testCosDensity.continuous)),
    show (fun x : SpatialTorus ↦ ∫ θ : AngleCircle, testCosPhase (x, θ)) =
      fun x ↦ 1 + (1 / 2 : ℝ) * (AddCircle.toCircle (x 0) : ℂ).re from funext fun x ↦ by
      simp only [testCosPhase_apply, integral_const, volume_real_angleCircle_univ, smul_eq_mul]
      field_simp [Real.two_pi_pos.ne'],
    integral_add (integrable_const 1)
      ((hc_re.const_mul (1 / 2 : ℝ)).integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  let g : SpatialTorus → ℝ := fun x ↦ (AddCircle.toCircle (x 0) : ℂ).re
  have hprod : Integrable (fun p : UnitAddCircle × UnitAddCircle ↦ g ![p.1, p.2])
      (volume.prod volume) :=
    (hc_re.comp (continuous_pi fun i ↦ by
      fin_cases i <;> continuity)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hint0 : (∫ x : SpatialTorus, g x) = 0 := by
    rw [← (volume_preserving_finTwoArrow UnitAddCircle).symm.integral_comp' (g := g),
      show (∫ p : UnitAddCircle × UnitAddCircle, g (MeasurableEquiv.finTwoArrow.symm p)) =
        ∫ p : UnitAddCircle × UnitAddCircle, g ![p.1, p.2] ∂(volume.prod volume) from
        integral_congr_ae (Filter.Eventually.of_forall fun p ↦
          congrArg g (by ext i; fin_cases i <;> rfl)),
      integral_prod _ hprod]
    simp_rw [← UnitAddCircle.intervalIntegral_preimage 0, zero_add, g, Matrix.cons_val_zero,
      toCircle_unit_re_coe, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      intervalIntegral.integral_comp_mul_left Real.cos Real.two_pi_pos.ne', integral_cos]
    simp [Real.sin_two_pi]
  rw [show (∫ x : SpatialTorus, (AddCircle.toCircle (x 0) : ℂ).re) = 0 from hint0,
    mul_zero, add_zero]

private lemma torusPartDeriv_cos0 (a b : ℝ) (z : Fin 2 → ℝ) (g : SpatialTorus → ℝ)
    (hg : torusLift g = fun y ↦ a + b * Real.cos (2 * Real.pi * y 0)) :
    torusPartDeriv g 0 (fun j ↦ (z j : UnitAddCircle)) =
      -(2 * Real.pi * b) * Real.sin (2 * Real.pi * z 0) ∧
    torusPartDeriv g 1 (fun j ↦ (z j : UnitAddCircle)) = 0 := by
  rw [← liftSpatialPartDeriv_torusLift, ← liftSpatialPartDeriv_torusLift, hg]
  exact liftSpatialPartDeriv_cos0 a b z

private lemma radialBumpTorus_interaction_pos :
    0 < ∫ ξ : PhaseTorus,
      ⟪phaseGradX testCosPhase ξ,
        spatialGrad (meanFieldPotential radialBumpTorus testCosPhase) ξ.1⟫ := by
  have hu_sm : IsSmoothSpatial 2 radialBumpTorus := by
    rw [isSmoothSpatial_iff, torusLift_radialBumpTorus]
    exact contDiff_radialBumpPerLift.of_le (by decide)
  have hf_sm : IsSmoothPhase 2 testCosPhase := by
    rw [isSmoothPhase_iff, phaseLift_testCosPhase]; exact contDiff_testCosDensity
  have hu_cont : Continuous radialBumpTorus := continuous_of_contDiff_torusLift
    ((isSmoothSpatial_iff 1 radialBumpTorus).1 (hu_sm.of_le one_le_two))
  have hsd_lift : torusLift (spaceDensity testCosPhase) =
      fun x : Fin 2 → ℝ ↦ 1 + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * x 0) := funext fun x ↦ by
    rw [torusLift_apply, ← liftSpaceDensity_phaseLift, phaseLift_testCosPhase]
    exact liftSpaceDensity_testCosDensity x
  have hpot_lift : torusLift (meanFieldPotential radialBumpTorus testCosPhase) =
      fun x : Fin 2 → ℝ ↦
        radialBumpMoment0 + (radialBumpMoment1 / 2) * Real.cos (2 * Real.pi * x 0) :=
    funext fun x ↦ by
      rw [torusLift_apply, meanFieldPotential_apply,
        ← liftBoxConv_one_torusLift hu_cont (continuous_spaceDensity hf_sm.continuous) x,
        torusLift_radialBumpTorus, show torusLift (spaceDensity testCosPhase) =
          liftSpaceDensity testCosDensity from funext fun z ↦ by
            rw [hsd_lift, liftSpaceDensity_testCosDensity]]
      exact liftBoxConv_radialBump_testCos x
  have hgrad_eq : ∀ x : SpatialTorus,
      spatialGrad (meanFieldPotential radialBumpTorus testCosPhase) x =
        radialBumpMoment1 • spatialGrad (spaceDensity testCosPhase) x := fun x ↦ by
    obtain ⟨z, rfl⟩ := surjective_coe x; ext i
    have hp := torusPartDeriv_cos0 _ _ z _ hpot_lift
    have hs := torusPartDeriv_cos0 _ _ z _ hsd_lift
    rw [spatialGrad_apply_coord, PiLp.smul_apply, smul_eq_mul, spatialGrad_apply_coord]
    fin_cases i
    · change torusPartDeriv (meanFieldPotential radialBumpTorus testCosPhase) 0
          (fun j ↦ (z j : UnitAddCircle)) =
        radialBumpMoment1 * torusPartDeriv (spaceDensity testCosPhase) 0
          (fun j ↦ (z j : UnitAddCircle))
      rw [hp.1, hs.1]; ring
    · change torusPartDeriv (meanFieldPotential radialBumpTorus testCosPhase) 1
          (fun j ↦ (z j : UnitAddCircle)) =
        radialBumpMoment1 * torusPartDeriv (spaceDensity testCosPhase) 1
          (fun j ↦ (z j : UnitAddCircle))
      rw [hp.2, hs.2, mul_zero]
  rw [integral_inner_phaseGradX_spatialGrad (hf_sm.of_le one_le_two) (by
    rw [funext hgrad_eq]; exact (continuous_const (y := radialBumpMoment1)).smul
      (continuous_spatialGrad_spaceDensity (hf_sm.of_le one_le_two)))]
  simp_rw [hgrad_eq, inner_smul_right, real_inner_self_eq_norm_sq, integral_const_mul]
  have hgrad_pos : 0 < ∫ x : SpatialTorus,
      ‖spatialGrad (spaceDensity testCosPhase) x‖ ^ 2 := by
    have hcg : Continuous fun x : SpatialTorus ↦
        ‖spatialGrad (spaceDensity testCosPhase) x‖ ^ 2 :=
      (continuous_spatialGrad_spaceDensity (hf_sm.of_le one_le_two)).norm.pow 2
    have hopen : Measure.IsOpenPosMeasure (volume : Measure SpatialTorus) := by
      change Measure.IsOpenPosMeasure (volume : Measure (UnitAddTorus (Fin 2)))
      rw [volume_pi]; infer_instance
    refine (integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
      (hcg.integrable_of_hasCompactSupport (.of_compactSpace _))).2 ?_
    let x₀ : SpatialTorus := fun _ ↦ ((1 / 4 : ℝ) : UnitAddCircle)
    have hd0 : (spatialGrad (spaceDensity testCosPhase) x₀).ofLp 0 = -Real.pi := by
      rw [spatialGrad_apply_coord, (torusPartDeriv_cos0 1 (1 / 2)
          (fun _ : Fin 2 ↦ (1 / 4 : ℝ)) (spaceDensity testCosPhase) hsd_lift).1,
        show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
    have hle : ((spatialGrad (spaceDensity testCosPhase) x₀).ofLp 0) ^ 2 ≤
        ‖spatialGrad (spaceDensity testCosPhase) x₀‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact hcg.isOpen_support.measure_pos volume ⟨x₀, ne_of_gt (by
      linarith [hd0 ▸ hle, sq_pos_of_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero)])⟩
  exact mul_pos radialBumpMoment1_pos hgrad_pos

/-- Standing-hypothesis-compliant radial repulsive bump witness refuting the printed
`u / √(D_R D_T)` scaling in Model 1 for all `0 < D_T`, `0 < D_R` with `D_T ≠ D_R`. -/
theorem exists_radial_repulsive_rescale_sqrt_failure :
    ∃ (U : ℝ → ℝ) (u : SpatialTorus → ℝ) (f : PhaseTorus → ℝ),
      ContDiff ℝ 3 U ∧
      (∀ r : ℝ, 0 ≤ r → U r = if r < 1 / 4 then ((1 / 4 : ℝ) ^ 2 - r ^ 2) ^ 4 else 0) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) (1 / 4), 0 < U r) ∧
      (∀ r : ℝ, 1 / 4 ≤ |r| → U r = 0) ∧
      StrictAntiOn U (Set.Icc (0 : ℝ) (1 / 4)) ∧
      AntitoneOn U (Set.Ici (0 : ℝ)) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (1 / 4),
        HasDerivAt U (-8 * r * ((1 / 4 : ℝ) ^ 2 - r ^ 2) ^ 3) r ∧ deriv U r < 0) ∧
      IsSmoothSpatial 3 u ∧
      (∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Ico (-1 / 2 : ℝ) (1 / 2)) →
        torusLift u x = U ‖WithLp.toLp 2 x‖) ∧
      (∃ x y : SpatialTorus, u x ≠ u y) ∧
      IsSmoothPhase 2 f ∧ (∀ ξ : PhaseTorus, 0 < f ξ) ∧
      (∫ ξ : PhaseTorus, f ξ) = 1 ∧
      (0 < ∫ ξ : PhaseTorus,
        ⟪phaseGradX f ξ, spatialGrad (meanFieldPotential u f) ξ.1⟫) ∧
      ∀ (v₀ : ℝ) {DT DR : ℝ}, 0 < DT → 0 < DR → DT ≠ DR →
        let L : ℝ := √(DT / DR); let Pe : ℝ := v₀ / √(DR * DT)
        let f_hat : ((Fin 2 → ℝ) × ℝ) → ℝ := fun η ↦ phaseLift f (L • η.1, η.2)
        let u_paper : (Fin 2 → ℝ) → ℝ := fun x_hat ↦ torusLift u (L • x_hat) / √(DR * DT)
        liftModel1RHS L⁻¹ Pe u_paper f_hat (0, 0) ≠
          DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR (torusLift u) (phaseLift f) (0, 0) ∧
        liftModel1RHSBox L⁻¹ Pe u_paper f_hat (0, 0) ≠
          DR⁻¹ * unrescaledModel1RHS_lift v₀ DT DR (torusLift u) (phaseLift f) (0, 0) := by
  refine ⟨radialBump, radialBumpTorus, testCosPhase, contDiff_radialBump,
    fun _ hr ↦ radialBump_eq_of_nonneg hr, fun r hr ↦ by
      rw [radialBump_eq_of_nonneg hr.1, ite_eq_left_iff.mpr (fun h ↦ absurd hr.2 h)]
      have : 0 < (1 / 4 : ℝ) ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
      positivity,
    fun r hr ↦ by rw [radialBump_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hr))],
    strictAntiOn_radialBump, fun r₁ hr₁ r₂ hr₂ hle ↦ ?_, fun r hr ↦ ?_,
    by rw [isSmoothSpatial_iff, torusLift_radialBumpTorus]; exact contDiff_radialBumpPerLift,
    fun x hx ↦ ?_, ⟨0, fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle), ?_⟩,
    by rw [isSmoothPhase_iff, phaseLift_testCosPhase]; exact contDiff_testCosDensity,
    fun ξ ↦ ?_, integral_testCosPhase, radialBumpTorus_interaction_pos,
    fun v₀ {DT DR} hDT hDR hne ↦ ?_⟩
  · rcases lt_or_ge r₂ (1 / 4 : ℝ) with hr₂_lt | hr₂_ge
    · exact strictAntiOn_radialBump.antitoneOn ⟨hr₁, hle.trans hr₂_lt.le⟩ ⟨hr₂, hr₂_lt.le⟩ hle
    · rw [radialBump_eq_of_nonneg hr₂, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.2 hr₂_ge)),
        radialBump_eq_of_nonneg hr₁]
      split_ifs <;> positivity
  · have hd := hasDerivAt_radialBump hr.1 hr.2
    have h1 : 0 < (1 / 4 : ℝ) ^ 2 - r ^ 2 := by nlinarith [hr.1, hr.2]
    exact ⟨hd, by rw [hd.deriv]; nlinarith [hr.1, pow_pos h1 3]⟩
  · have hnorm_sq : ‖WithLp.toLp 2 x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [torusLift_radialBumpTorus,
      radialBumpPerLift_eq_on_Icc fun i ↦ Set.Ico_subset_Icc_self (hx i),
      radialBump_eq_truncPow, hnorm_sq]
  · have h0 := congrFun torusLift_radialBumpTorus (0 : Fin 2 → ℝ)
    have h1 := congrFun torusLift_radialBumpTorus (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    rw [torusLift_apply, radialBumpPerLift_eq_on_Icc fun _ ↦ ⟨by norm_num, by norm_num⟩,
      truncPow] at h0 h1
    norm_num at h0 h1; intro heq
    rw [show (fun i : Fin 2 ↦ (0 : UnitAddCircle)) = 0 from rfl, heq] at h0; linarith
  · obtain ⟨y, hy⟩ := surjective_coe ξ.1
    rw [testCosPhase_apply, ← hy, toCircle_unit_re_coe]
    exact div_pos (by linarith [Real.neg_one_le_cos (2 * Real.pi * y 0)]) Real.two_pi_pos
  · dsimp only; rw [torusLift_radialBumpTorus, phaseLift_testCosPhase]
    have hdiff := unrescaledModel1RHS_rescale_sqrt_diff v₀ hDT hDR
      (contDiff_radialBumpPerLift.of_le (by decide)) contDiff_testCosDensity (0, 0)
    dsimp only at hdiff
    have hev : liftDivX (fun η ↦ testCosDensity η • liftSpatialGrad
        (liftBoxConv 1 radialBumpPerLift (liftSpaceDensity testCosDensity)) η.1) (0, 0) =
        -(3 / 2 : ℝ) * Real.pi * radialBumpMoment1 := by
      rw [funext liftBoxConv_radialBump_testCos, eval_cos0_interaction_zero]; ring
    rw [smul_zero, hev] at hdiff
    have hne0 : ∀ {a b : ℝ}, 0 < a → 0 < b → a ≠ b →
        DR⁻¹ * (√(a / b) - 1) * (-(3 / 2 : ℝ) * Real.pi * radialBumpMoment1) ≠ 0 :=
      fun ha hb hab ↦ mul_ne_zero (mul_ne_zero (inv_ne_zero hDR.ne')
        (sqrt_div_sub_one_ne_zero ha.le hb hab))
        (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) radialBumpMoment1_pos.ne')
    exact ⟨sub_ne_zero.mp (hdiff.1 ▸ hne0 hDT hDR hne),
      sub_ne_zero.mp (hdiff.2 ▸ hne0 hDR hDT hne.symm)⟩

end Papers.arxiv_2110_07054
end

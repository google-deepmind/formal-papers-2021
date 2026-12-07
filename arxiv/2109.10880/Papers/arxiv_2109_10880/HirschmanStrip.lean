module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "Generalized
   T-product Tensor Bernstein Bounds", arXiv:2109.10880, https://arxiv.org/abs/2109.10880.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
import PaperLib.Analysis.Complex.HalfPlaneHardy.HardySpace
import PaperLib.Analysis.Complex.HalfPlaneHardy.SzegoJensen
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Hirschman Strip Probability Kernels and Strip Interpolation

This module formalizes the complex-analytic strip interpolation machinery in `arXiv:2109.10880v2`
(`TProd_Major_Ind_v3.tex`):
1. **Hirschman strip probability kernels** (`\label{thm:Multivaraite Tensor Norm Inequalities}`
   L1414, `\label{eq:beta theta t def}` L1437): `hirschmanBeta`, `hirschmanBetaZero`, unit-mass
   evaluation, and `θ → 0⁺` convergence. In L1437, `\cos(\pi t)` is a typographical error for
   `\cosh(\pi t)` (compare L1414); `hirschmanBeta` uses `\cosh(\pi t)`.
2. **Scalar and matrix Hirschman strip interpolation**: `hirschman_strip_log_abs_le`,
   `hirschman_strip_matrix_log_opNorm_le`, `hirschman_strip_matrix_opNorm`, and
   `hirschman_strip_matrix_opNorm_of_norm_imag_le_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_10880

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

/-! ### Part 1: Hirschman Strip Probability Kernels -/

/-- The Hirschman strip probability density `sin (π θ) / (2 θ (cosh (π t) + cos (π θ)))`. -/
def hirschmanBeta (θ t : ℝ) : ℝ :=
  Real.sin (Real.pi * θ) / (2 * θ * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ)))

/-- Function-level unfolding formula for `hirschmanBeta`. -/
theorem hirschmanBeta_def (θ : ℝ) : hirschmanBeta θ = fun t ↦
    Real.sin (Real.pi * θ) / (2 * θ * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ))) := by
  ext t; rw [hirschmanBeta]

@[simp] theorem hirschmanBeta_apply (θ t : ℝ) : hirschmanBeta θ t =
    Real.sin (Real.pi * θ) / (2 * θ * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ))) := by
  rw [hirschmanBeta]

/-- The limiting Hirschman strip probability density `π / (2 (cosh (π t) + 1))` as `θ → 0⁺`. -/
def hirschmanBetaZero (t : ℝ) : ℝ := Real.pi / (2 * (Real.cosh (Real.pi * t) + 1))

/-- Function-level unfolding formula for `hirschmanBetaZero`. -/
theorem hirschmanBetaZero_def :
    hirschmanBetaZero = fun t ↦ Real.pi / (2 * (Real.cosh (Real.pi * t) + 1)) := by
  ext t; rw [hirschmanBetaZero]

@[simp] theorem hirschmanBetaZero_apply (t : ℝ) :
    hirschmanBetaZero t = Real.pi / (2 * (Real.cosh (Real.pi * t) + 1)) := by
  rw [hirschmanBetaZero]

private lemma one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]; have he : 0 < Real.exp x := Real.exp_pos x
  have hsum : Real.exp x * 2 ≤ Real.exp x * (Real.exp x + (Real.exp x)⁻¹) := by
    nlinarith [sq_nonneg (Real.exp x - 1), mul_inv_cancel₀ he.ne']
  linarith [le_of_mul_le_mul_left hsum he]

private lemma cosh_add_cos_pi_mul_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ) := by
  have hpiθ_lt : Real.pi * θ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hθ.2
  have hlt := Real.strictAntiOn_cos ⟨mul_nonneg Real.pi_nonneg hθ.1.le, hpiθ_lt.le⟩
    ⟨Real.pi_nonneg, le_rfl⟩ hpiθ_lt
  rw [Real.cos_pi] at hlt; linarith [one_le_cosh_real (Real.pi * t)]

/-- For `θ ∈ (0, 1)`, the Hirschman density `hirschmanBeta θ` is strictly positive on `ℝ`. -/
theorem hirschmanBeta_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    0 < hirschmanBeta θ t := by
  rw [hirschmanBeta_apply]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1)
    (mul_lt_of_lt_one_right Real.pi_pos hθ.2))
    (mul_pos (mul_pos zero_lt_two hθ.1) (cosh_add_cos_pi_mul_pos hθ t))

/-- For `θ ∈ (0, 1)`, `hirschmanBeta θ` is nonnegative on `ℝ`. -/
theorem hirschmanBeta_nonneg {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    0 ≤ hirschmanBeta θ t := (hirschmanBeta_pos hθ t).le

/-- The limiting Hirschman density `hirschmanBetaZero` is strictly positive on `ℝ`. -/
theorem hirschmanBetaZero_pos (t : ℝ) : 0 < hirschmanBetaZero t := by
  rw [hirschmanBetaZero_apply]
  exact div_pos Real.pi_pos (by linarith [one_le_cosh_real (Real.pi * t)])

/-- The limiting Hirschman density `hirschmanBetaZero` is nonnegative on `ℝ`. -/
theorem hirschmanBetaZero_nonneg (t : ℝ) : 0 ≤ hirschmanBetaZero t := (hirschmanBetaZero_pos t).le

/-- Continuity of `t ↦ hirschmanBeta θ t` for `θ ∈ (0, 1)`. -/
theorem continuous_hirschmanBeta {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Continuous (hirschmanBeta θ) := by
  rw [hirschmanBeta_def]; exact continuous_const.div (continuous_const.mul
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const))
    fun t ↦ (mul_pos (mul_pos zero_lt_two hθ.1) (cosh_add_cos_pi_mul_pos hθ t)).ne'

/-- Continuity of `hirschmanBetaZero`. -/
theorem continuous_hirschmanBetaZero : Continuous hirschmanBetaZero := by
  rw [hirschmanBetaZero_def]; exact continuous_const.div (continuous_const.mul
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).add continuous_const))
    fun t ↦ by linarith [one_le_cosh_real (Real.pi * t)]

private lemma integrable_and_integral_of_hasDerivAt_nonneg {g g' : ℝ → ℝ} {a b : ℝ}
    (hg'_cont : Continuous g') (hg'_nonneg : ∀ t : ℝ, 0 ≤ g' t)
    (hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t) (hbot : Tendsto g atBot (𝓝 a))
    (htop : Tendsto g atTop (𝓝 b)) : Integrable g' volume ∧ ∫ t : ℝ, g' t = b - a := by
  let l : ℕ → ℝ := fun n ↦ -(n : ℝ); let u : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hl : Tendsto l atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hnorm_int : ∀ n : ℕ, ∫ t in l n..u n, ‖g' t‖ = g (u n) - g (l n) := fun n ↦ by
    rw [intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (hg'_nonneg t)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hg'_cont.intervalIntegrable (l n) (u n))
  have hlim : Tendsto (fun n : ℕ ↦ ∫ t in l n..u n, ‖g' t‖) atTop (𝓝 (b - a)) := by
    simp_rw [hnorm_int]; exact (htop.comp tendsto_natCast_atTop_atTop).sub (hbot.comp hl)
  have hint := MeasureTheory.integrable_of_intervalIntegral_norm_tendsto (b - a)
    (fun _ ↦ hg'_cont.integrableOn_Ioc) hl tendsto_natCast_atTop_atTop hlim
  exact ⟨hint, MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop⟩

private lemma tendsto_exp_pi_mul_atBot : Tendsto (fun x : ℝ ↦ Real.exp (Real.pi * x)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
    (Tendsto.const_mul_atTop Real.pi_pos tendsto_neg_atBot_atTop)).congr fun _ ↦ by
      simp only [Function.comp_def]; ring)

private lemma hasDerivAt_hirschmanAntideriv {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (Real.pi * θ)⁻¹ *
      Real.arctan ((Real.exp (Real.pi * x) + Real.cos (Real.pi * θ)) / Real.sin (Real.pi * θ)))
      (hirschmanBeta θ t) t := by
  set φ := Real.pi * θ; set e := Real.exp (Real.pi * t)
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1)
    (mul_lt_of_lt_one_right Real.pi_pos hθ.2)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.pi * x)) (Real.pi * e) t := by
    simpa only [Function.comp_def, mul_one, mul_comm e Real.pi, e] using
      (Real.hasDerivAt_exp (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
  refine (((Real.hasDerivAt_arctan _).comp t
    ((hexp.add_const (Real.cos φ)).div_const (Real.sin φ))).const_mul (Real.pi * θ)⁻¹).congr_deriv
    ?_
  have hs0 : Real.sin φ ≠ 0 := hsin.ne'; have he0 : e ≠ 0 := (Real.exp_pos _).ne'
  have hden_cos : Real.cosh (Real.pi * t) + Real.cos φ ≠ 0 := (cosh_add_cos_pi_mul_pos hθ t).ne'
  have hcosh_mul : 2 * e * (Real.cosh (Real.pi * t) + Real.cos φ) =
      Real.sin φ ^ 2 + (e + Real.cos φ) ^ 2 := by
    rw [Real.cosh_eq (Real.pi * t), Real.exp_neg]
    linear_combination mul_inv_cancel₀ he0 - Real.sin_sq_add_cos_sq φ
  have hden_sq : Real.sin φ ^ 2 + (e + Real.cos φ) ^ 2 ≠ 0 := by positivity
  rw [show 1 / (1 + ((e + Real.cos φ) / Real.sin φ) ^ 2) * (Real.pi * e / Real.sin φ) =
      Real.pi * e * Real.sin φ / (Real.sin φ ^ 2 + (e + Real.cos φ) ^ 2) by
        field_simp [hs0, hden_sq], ← hcosh_mul, hirschmanBeta_apply]
  field_simp [Real.pi_ne_zero, hθ.1.ne', he0, hden_cos, φ]; dsimp only [φ]; ring

private lemma integrable_and_integral_hirschmanBeta {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (hirschmanBeta θ) volume ∧ ∫ t : ℝ, hirschmanBeta θ t = 1 := by
  set φ := Real.pi * θ; have hφ_pos : 0 < φ := mul_pos Real.pi_pos hθ.1
  have hφ_lt : φ < Real.pi := mul_lt_of_lt_one_right Real.pi_pos hθ.2
  have hsin : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφ_lt
  let G : ℝ → ℝ := fun x ↦ φ⁻¹ * Real.arctan ((Real.exp (Real.pi * x) + Real.cos φ) / Real.sin φ)
  have htop : Tendsto G atTop (𝓝 (φ⁻¹ * (Real.pi / 2))) := tendsto_const_nhds.mul
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((tendsto_atTop_add_const_right atTop (Real.cos φ) (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop Real.pi_pos tendsto_id))).atTop_div_const hsin))
  have hbot_raw : Tendsto G atBot (𝓝 (φ⁻¹ * Real.arctan (Real.cos φ / Real.sin φ))) := by
    have hq := (tendsto_exp_pi_mul_atBot.add (tendsto_const_nhds (x := Real.cos φ))).div_const
      (Real.sin φ)
    rw [zero_add] at hq
    exact tendsto_const_nhds.mul (Real.continuous_arctan.continuousAt.tendsto.comp hq)
  rw [show Real.arctan (Real.cos φ / Real.sin φ) = Real.pi / 2 - φ by
    rw [← Real.sin_pi_div_two_sub φ, ← Real.cos_pi_div_two_sub φ, ← Real.tan_eq_sin_div_cos]
    exact Real.arctan_tan (by linarith) (by linarith)] at hbot_raw
  obtain ⟨hint, hval⟩ := integrable_and_integral_of_hasDerivAt_nonneg (continuous_hirschmanBeta hθ)
    (hirschmanBeta_nonneg hθ) (hasDerivAt_hirschmanAntideriv hθ) hbot_raw htop
  exact ⟨hint, by rw [hval]; field_simp [hφ_pos.ne']; ring⟩

/-- For `θ ∈ (0, 1)`, `hirschmanBeta θ` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_hirschmanBeta {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (hirschmanBeta θ) volume := (integrable_and_integral_hirschmanBeta hθ).1

/-- For `θ ∈ (0, 1)`, `hirschmanBeta θ` integrates to `1` over `ℝ`. -/
theorem integral_hirschmanBeta_eq_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ t : ℝ, hirschmanBeta θ t = 1 := (integrable_and_integral_hirschmanBeta hθ).2

private lemma integrable_and_integral_hirschmanBetaZero :
    Integrable hirschmanBetaZero volume ∧ ∫ t : ℝ, hirschmanBetaZero t = 1 := by
  let G₀ : ℝ → ℝ := fun x ↦ -(Real.exp (Real.pi * x) + 1)⁻¹
  have hderiv : ∀ t : ℝ, HasDerivAt G₀ (hirschmanBetaZero t) t := fun t ↦ by
    have hexp0 : HasDerivAt (fun x : ℝ ↦ Real.exp (Real.pi * x))
        (Real.pi * Real.exp (Real.pi * t)) t := by
      simpa only [Function.comp_def, mul_one, mul_comm (Real.exp _) Real.pi] using
        (Real.hasDerivAt_exp (Real.pi * t)).comp t ((hasDerivAt_id t).const_mul Real.pi)
    have hpos : Real.exp (Real.pi * t) + 1 ≠ 0 := by positivity
    refine (((hexp0.add_const 1).inv hpos).neg).congr_deriv ?_
    rw [hirschmanBetaZero_apply, Real.cosh_eq (Real.pi * t), Real.exp_neg]
    have he0 : Real.exp (Real.pi * t) ≠ 0 := (Real.exp_pos _).ne'
    have hden : (Real.exp (Real.pi * t) + (Real.exp (Real.pi * t))⁻¹) / 2 + 1 ≠ 0 := by positivity
    field_simp [he0, hpos, hden]; ring
  have htop : Tendsto G₀ atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_zero] using (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop Real.pi_pos tendsto_id)))).neg
  have hbot : Tendsto G₀ atBot (𝓝 (-1)) := by
    have h1 := tendsto_exp_pi_mul_atBot.add (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h1; simpa only [inv_one] using (h1.inv₀ one_ne_zero).neg
  obtain ⟨hint, hval⟩ := integrable_and_integral_of_hasDerivAt_nonneg
    continuous_hirschmanBetaZero hirschmanBetaZero_nonneg hderiv hbot htop
  exact ⟨hint, by linarith⟩

/-- `hirschmanBetaZero` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_hirschmanBetaZero : Integrable hirschmanBetaZero volume :=
  integrable_and_integral_hirschmanBetaZero.1

/-- `hirschmanBetaZero` integrates to `1` over `ℝ`. -/
theorem integral_hirschmanBetaZero_eq_one : ∫ t : ℝ, hirschmanBetaZero t = 1 :=
  integrable_and_integral_hirschmanBetaZero.2

private lemma integrable_mul_nonneg_kernel {φ k : ℝ → ℝ} (hbdd : ∃ M, ∀ t : ℝ, |φ t| ≤ M)
    (hφ : Continuous φ) (hk_cont : Continuous k) (hk_nonneg : ∀ t : ℝ, 0 ≤ k t)
    (hk_int : Integrable k volume) : Integrable (fun t : ℝ ↦ φ t * k t) volume := by
  obtain ⟨M, hM⟩ := hbdd
  refine (hk_int.const_mul (max M 0)).mono' (hφ.mul hk_cont).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk_nonneg t)]
  exact mul_le_mul_of_nonneg_right ((hM t).trans (le_max_left M 0)) (hk_nonneg t)

/-- A bounded continuous function is integrable against `hirschmanBeta θ` for `θ ∈ (0, 1)`. -/
theorem integrable_mul_hirschmanBeta {φ : ℝ → ℝ} (hbdd : ∃ M, ∀ t : ℝ, |φ t| ≤ M)
    (hcont : Continuous φ) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ φ t * hirschmanBeta θ t) volume := integrable_mul_nonneg_kernel
  hbdd hcont (continuous_hirschmanBeta hθ) (hirschmanBeta_nonneg hθ) (integrable_hirschmanBeta hθ)

/-- A bounded continuous function is integrable against `hirschmanBetaZero`. -/
theorem integrable_mul_hirschmanBetaZero {φ : ℝ → ℝ} (hbdd : ∃ M, ∀ t : ℝ, |φ t| ≤ M)
    (hcont : Continuous φ) : Integrable (fun t : ℝ ↦ φ t * hirschmanBetaZero t) volume :=
  integrable_mul_nonneg_kernel
    hbdd hcont continuous_hirschmanBetaZero hirschmanBetaZero_nonneg integrable_hirschmanBetaZero

/-- Pointwise right-hand limit `hirschmanBeta θ t → hirschmanBetaZero t` as `θ → 0⁺`. -/
theorem tendsto_hirschmanBeta_zero (t : ℝ) :
    Tendsto (fun θ : ℝ ↦ hirschmanBeta θ t) (𝓝[>] 0) (𝓝 (hirschmanBetaZero t)) := by
  have hderiv_sin : HasDerivAt (fun θ : ℝ ↦ Real.sin (Real.pi * θ)) Real.pi 0 := by
    simpa only [Function.comp_def, mul_zero, Real.cos_zero, one_mul, mul_one] using
      (Real.hasDerivAt_sin (Real.pi * 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul Real.pi)
  have hsin_div : Tendsto (fun θ : ℝ ↦ Real.sin (Real.pi * θ) / θ) (𝓝[>] 0) (𝓝 Real.pi) := by
    simpa only [zero_add, mul_zero, Real.sin_zero, sub_zero, smul_eq_mul, div_eq_inv_mul] using
      (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_sin).mono_left
        (nhdsWithin_mono 0 fun _ (hx : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hx)
  have hcos : Tendsto (fun θ : ℝ ↦ Real.cos (Real.pi * θ)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [mul_zero, Real.cos_zero] using
      ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (Real.pi * θ)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  refine (hsin_div.div (tendsto_const_nhds.mul (tendsto_const_nhds.add hcos))
    (by linarith [one_le_cosh_real (Real.pi * t)] :
      2 * (Real.cosh (Real.pi * t) + 1) ≠ 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ (hθ : 0 < θ)
  dsimp only [Pi.div_apply]; rw [hirschmanBeta_apply]; field_simp [hθ.ne']

private lemma hirschmanBeta_le_half_kernel {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) (1 / 2)) (t : ℝ) :
    hirschmanBeta θ t ≤ (Real.pi / 2) * hirschmanBeta (1 / 2) t := by
  have hθ_pos : 0 < θ := hθ.1; have hcosh_pos : 0 < Real.cosh (Real.pi * t) := Real.cosh_pos _
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi * θ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos, hθ.2]⟩
  rw [hirschmanBeta_apply, hirschmanBeta_apply,
    show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
  calc Real.sin (Real.pi * θ) / (2 * θ * (Real.cosh (Real.pi * t) + Real.cos (Real.pi * θ)))
      ≤ (Real.pi * θ) / (2 * θ * Real.cosh (Real.pi * t)) :=
        div_le_div₀ (by positivity) (Real.sin_le (by positivity)) (by positivity) (by nlinarith)
    _ = Real.pi / 2 * (1 / (2 * (1 / 2) * (Real.cosh (Real.pi * t) + 0))) := by
        field_simp [hθ_pos.ne', hcosh_pos.ne']; ring

/-- Dominated convergence of `∫ t, φ t * hirschmanBeta θ t` as `θ → 0⁺`. -/
theorem tendsto_integral_mul_hirschmanBeta_zero {φ : ℝ → ℝ}
    (hbdd : ∃ M, ∀ t : ℝ, |φ t| ≤ M) (hcont : Continuous φ) :
    Tendsto (fun θ : ℝ ↦ ∫ t : ℝ, φ t * hirschmanBeta θ t) (𝓝[>] 0)
      (𝓝 (∫ t : ℝ, φ t * hirschmanBetaZero t)) := by
  obtain ⟨M, hM⟩ := hbdd; let K : ℝ := max M 0 * (Real.pi / 2)
  have hmem : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun t ↦ K * hirschmanBeta (1 / 2) t) ?_ ?_
    ((integrable_hirschmanBeta ⟨by norm_num, by norm_num⟩).const_mul K)
    (.of_forall fun t ↦ tendsto_const_nhds.mul (tendsto_hirschmanBeta_zero t))
  · filter_upwards [hmem] with θ hθ
    exact (hcont.mul (continuous_hirschmanBeta ⟨hθ.1, by linarith [hθ.2]⟩)).aestronglyMeasurable
  · filter_upwards [hmem] with θ hθ
    have hθ1 : θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hθ.1, by linarith [hθ.2]⟩
    exact .of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hirschmanBeta_nonneg hθ1 t)]
      exact (mul_le_mul ((hM t).trans (le_max_left M 0))
        (hirschmanBeta_le_half_kernel ⟨hθ.1, hθ.2.le⟩ t)
        (hirschmanBeta_nonneg hθ1 t) (le_max_right M 0)).trans_eq (by ring)

/-! ### Part 2: Scalar and Matrix Hirschman Strip Interpolation -/

private def stripOfRightHalfPlane (s : ℂ) : ℂ :=
  Complex.log s / ((Real.pi : ℂ) * Complex.I) + (1 / 2 : ℂ)

private lemma stripOfRightHalfPlane_eq (s : ℂ) : stripOfRightHalfPlane s =
    ((s.arg / Real.pi + 1 / 2 : ℝ) : ℂ) - ((Real.log ‖s‖ / Real.pi : ℝ) : ℂ) * Complex.I := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  apply mul_right_cancel₀ (mul_ne_zero hpi Complex.I_ne_zero)
  have hlog : Complex.log s = (Real.log ‖s‖ : ℂ) + (s.arg : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im (Complex.log s)]; rw [Complex.log_re, Complex.log_im]
  rw [stripOfRightHalfPlane, add_mul, div_mul_cancel₀ _ (mul_ne_zero hpi Complex.I_ne_zero), hlog]
  push_cast; field_simp [hpi]; ring_nf; rw [Complex.I_sq]; ring

private lemma analyticAt_stripOfRightHalfPlane {s : ℂ} (hs : s ∈ Complex.slitPlane) :
    AnalyticAt ℂ stripOfRightHalfPlane s := ((analyticAt_clog hs).div analyticAt_const
  (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero)).add analyticAt_const

private lemma re_stripOfRightHalfPlane_mem_Ioo {s : ℂ} (hs : 0 < s.re) :
    (stripOfRightHalfPlane s).re ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [stripOfRightHalfPlane_eq]; simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero]
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hs))
  have h1 : -(1 / 2 : ℝ) < s.arg / Real.pi :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [harg.1])
  have h2 : s.arg / Real.pi < 1 / 2 :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith [harg.2])
  exact ⟨by linarith, by linarith⟩

private lemma stripOfRightHalfPlane_mul_I_of_pos {y : ℝ} (hy : 0 < y) :
    stripOfRightHalfPlane ((y : ℂ) * Complex.I) =
      1 - ((Real.log y / Real.pi : ℝ) : ℂ) * Complex.I := by
  rw [stripOfRightHalfPlane_eq, Complex.arg_real_mul Complex.I hy, Complex.arg_I, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy.le,
    show Real.pi / 2 / Real.pi + 1 / 2 = 1 by field_simp [Real.pi_ne_zero]; ring,
    Complex.ofReal_one]

private lemma stripOfRightHalfPlane_mul_I_of_neg {y : ℝ} (hy : y < 0) :
    stripOfRightHalfPlane ((y : ℂ) * Complex.I) =
      -((Real.log (-y) / Real.pi : ℝ) : ℂ) * Complex.I := by
  have hy_pos : 0 < -y := neg_pos.mpr hy
  rw [stripOfRightHalfPlane_eq, show (y : ℂ) * Complex.I = ((-y : ℝ) : ℂ) * (-Complex.I) by
      push_cast; ring, Complex.arg_real_mul (-Complex.I) hy_pos, Complex.arg_neg_I, norm_mul,
    norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hy_pos.le,
    show -(Real.pi / 2) / Real.pi + 1 / 2 = 0 by field_simp [Real.pi_ne_zero]; ring,
    Complex.ofReal_zero, zero_sub, neg_mul]

private lemma stripOfRightHalfPlane_sin_sub_cos {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    stripOfRightHalfPlane
        ((Real.sin (Real.pi * θ) : ℂ) + ((-Real.cos (Real.pi * θ) : ℝ) : ℂ) * Complex.I) =
      (θ : ℂ) := by
  let α : ℝ := Real.pi * θ - Real.pi / 2
  have hexp : (Real.sin (Real.pi * θ) : ℂ) + ((-Real.cos (Real.pi * θ) : ℝ) : ℂ) * Complex.I =
      Complex.exp ((α : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show Real.cos α = Real.sin (Real.pi * θ) by
        dsimp only [α]; rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring,
      show Real.sin α = -Real.cos (Real.pi * θ) by
        dsimp only [α]; rw [Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring]
  have hlog : Complex.log
      ((Real.sin (Real.pi * θ) : ℂ) + ((-Real.cos (Real.pi * θ) : ℝ) : ℂ) * Complex.I) =
      (α : ℂ) * Complex.I := by
    rw [hexp]; refine Complex.log_exp ?_ ?_ <;>
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
          Complex.I_re, mul_zero, add_zero, α]; nlinarith [Real.pi_pos, hθ.1, hθ.2]
  rw [stripOfRightHalfPlane, hlog]; dsimp only [α]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]; ring

private lemma isRightHalfPlaneHardy_comp_stripOfRightHalfPlane {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h {z : ℂ | z.re ∈ Set.Icc 0 1})
    (hh_diff : DifferentiableOn ℂ h {z : ℂ | z.re ∈ Set.Ioo 0 1})
    (hh_bdd : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 0 1 → ‖h z‖ ≤ M) :
    Complex.IsRightHalfPlaneHardy (fun s ↦ h (stripOfRightHalfPlane s))
      (fun y ↦ if y = 0 then 0 else h (stripOfRightHalfPlane ((y : ℂ) * Complex.I))) 0 := by
  obtain ⟨M, hM⟩ := hh_bdd; let M₀ : ℝ := max M 0
  let F : ℂ → ℂ := fun s ↦ h (stripOfRightHalfPlane s)
  let f : ℝ → ℂ := fun y ↦ if y = 0 then 0 else h (stripOfRightHalfPlane ((y : ℂ) * Complex.I))
  have hM₀ : ∀ z : ℂ, z.re ∈ Set.Icc 0 1 → ‖h z‖ ≤ M₀ :=
    fun z hz ↦ (hM z hz).trans (le_max_left _ _)
  have han_strip := hh_diff.analyticOnNhd (isOpen_Ioo.preimage Complex.continuous_re)
  have hF_anal : AnalyticOnNhd ℂ F {s : ℂ | 0 < s.re} := fun _ hs ↦
    (han_strip _ (re_stripOfRightHalfPlane_mem_Ioo hs)).comp
      (analyticAt_stripOfRightHalfPlane (Complex.mem_slitPlane_iff.mpr (Or.inl hs)))
  have hf_re : ∀ {y : ℝ}, y ≠ 0 →
      (stripOfRightHalfPlane ((y : ℂ) * Complex.I)).re ∈ Set.Icc 0 1 := fun {y} hy ↦ by
    rcases lt_trichotomy y 0 with hneg | rfl | hpos
    · rw [stripOfRightHalfPlane_mul_I_of_neg hneg]; simp
    · exact (hy rfl).elim
    · rw [stripOfRightHalfPlane_mul_I_of_pos hpos]; simp
  have hf_norm : ∀ y : ℝ, ‖f y‖ ≤ M₀ := fun y ↦ by
    by_cases hy : y = 0; · simp [f, hy, M₀]
    · simp only [f, hy, ↓reduceIte]; exact hM₀ _ (hf_re hy)
  have hF_norm : ∀ {s : ℂ}, 0 < s.re → ‖F s‖ ≤ M₀ := fun hs ↦
    hM₀ _ (Set.Ioo_subset_Icc_self (re_stripOfRightHalfPlane_mem_Ioo hs))
  have hf_meas : AEStronglyMeasurable f volume := by
    have hc_compl : ContinuousOn (fun y : ℝ ↦ h (stripOfRightHalfPlane ((y : ℂ) * Complex.I)))
        ({0}ᶜ : Set ℝ) := hh_cont.comp (fun _ (hy : _ ≠ 0) ↦
          ((analyticAt_stripOfRightHalfPlane (Complex.mem_slitPlane_iff.mpr (Or.inr
            (by simp [hy])))).continuousAt.comp (by fun_prop : Continuous fun y : ℝ ↦
              (y : ℂ) * Complex.I).continuousAt).continuousWithinAt) fun _ hy ↦ hf_re hy
    exact ((aestronglyMeasurable_indicator_iff isOpen_compl_singleton.measurableSet).mpr
      (hc_compl.aestronglyMeasurable isOpen_compl_singleton.measurableSet)).congr
      (.of_forall fun y ↦ by by_cases hy : y = 0 <;> simp [f, hy])
  rw [Complex.isRightHalfPlaneHardy_iff]
  refine ⟨hF_anal, hf_meas, fun a b hab ↦ ?_, M₀ ^ 2, sq_nonneg M₀, fun a ↦ ?_, fun ε hε a ↦ ?_⟩
  · conv_rhs => rw [show (0 : ℝ) = ∫ _ in Set.Ioc a b, (0 : ℝ) by simp]
    simp_rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (2 * M₀) ^ 2) ?_ ?_ (integrableOn_const (by simp)) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hc : Continuous (fun y : ℝ ↦ F (((0 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) :=
        hF_anal.continuousOn.comp_continuous (by fun_prop) fun _ ↦ by
          change 0 < (((0 + ε : ℝ) : ℂ) + _ * Complex.I).re; simp [hε]
      exact ((hc.aestronglyMeasurable.sub hf_meas).norm.pow 2).restrict
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine .of_forall fun y ↦ ?_; rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        ((add_le_add (hF_norm (by simp [hε])) (hf_norm y)).trans_eq (by ring))) 2
    · filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
        with y (hy : y ≠ 0)
      have harg_lim : Tendsto (fun ε : ℝ ↦ ((0 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)
          (𝓝[>] 0) (𝓝 ((y : ℂ) * Complex.I)) := by
        simpa using ((by fun_prop : Continuous fun ε : ℝ ↦
          ((0 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I).tendsto 0).mono_left nhdsWithin_le_nhds
      have hwithin : Tendsto (fun ε : ℝ ↦ stripOfRightHalfPlane
          (((0 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (𝓝[>] 0)
          (𝓝[{z : ℂ | z.re ∈ Set.Icc 0 1}] (stripOfRightHalfPlane ((y : ℂ) * Complex.I))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((analyticAt_stripOfRightHalfPlane (Complex.mem_slitPlane_iff.mpr
            (Or.inr (by simp [hy])))).continuousAt.tendsto.comp harg_lim) ?_
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        exact Set.Ioo_subset_Icc_self (re_stripOfRightHalfPlane_mem_Ioo (by simp [hε]))
      have hh_lim : Tendsto (fun ε : ℝ ↦ F (((0 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I))
          (𝓝[>] 0) (𝓝 (f y)) := by
        dsimp only [F, f]; rw [ite_eq_right_iff.mpr fun h0 ↦ (hy h0).elim]
        exact (hh_cont.continuousWithinAt (hf_re hy)).tendsto.comp hwithin
      simpa using (hh_lim.sub_const (f y)).norm.pow 2
  · have hint : IntegrableOn (fun y : ℝ ↦ ‖f y‖ ^ 2) (Set.Icc a (a + 1)) volume := by
      refine (integrableOn_const (C := M₀ ^ 2) (by simp)).mono'
        (hf_meas.norm.pow 2).restrict (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hf_norm y) 2
    exact ⟨hint, (intervalIntegral.integral_mono_on (by linarith)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hint)
      intervalIntegrable_const fun y _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hf_norm y) 2).trans_eq
      (by simp)⟩
  · have hc : Continuous (fun y : ℝ ↦ ‖F (((0 + ε : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2) :=
      ((hF_anal.continuousOn.comp_continuous (by fun_prop) fun _ ↦ by
        change 0 < (((0 + ε : ℝ) : ℂ) + _ * Complex.I).re; simp [hε]).norm).pow 2
    exact (intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable a (a + 1))
      intervalIntegrable_const fun _ _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        (hF_norm (by simp [hε])) 2).trans_eq (by simp)

private lemma poisson_exp_pos_eq_hirschmanBeta {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    Real.poissonKernelRight (Real.sin (Real.pi * θ))
        (Real.exp (-Real.pi * t) - (-Real.cos (Real.pi * θ))) *
      (Real.pi * Real.exp (-Real.pi * t)) = θ * hirschmanBeta θ t := by
  set φ := Real.pi * θ; set e := Real.exp (-Real.pi * t); have he0 : e ≠ 0 := (Real.exp_pos _).ne'
  have hden_cos : Real.cosh (Real.pi * t) + Real.cos φ ≠ 0 := (cosh_add_cos_pi_mul_pos hθ t).ne'
  have hden_sq : Real.sin φ ^ 2 + (e - -Real.cos φ) ^ 2 =
      2 * e * (Real.cosh (Real.pi * t) + Real.cos φ) := by
    rw [Real.cosh_eq, show Real.exp (Real.pi * t) = e⁻¹ by
        dsimp only [e]; rw [← Real.exp_neg, neg_mul, neg_neg],
      show Real.exp (-(Real.pi * t)) = e by dsimp only [e]; rw [neg_mul]]
    linear_combination Real.sin_sq_add_cos_sq φ - mul_inv_cancel₀ he0
  rw [Real.poissonKernelRight_apply, hirschmanBeta_apply]
  change Real.sin φ / (Real.pi * (Real.sin φ ^ 2 + (e - -Real.cos φ) ^ 2)) * (Real.pi * e) =
    θ * (Real.sin φ / (2 * θ * (Real.cosh (Real.pi * t) + Real.cos φ)))
  rw [hden_sq]; field_simp [Real.pi_ne_zero, he0, hθ.1.ne', hden_cos]

private lemma poisson_exp_neg_eq_hirschmanBeta {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ) :
    Real.poissonKernelRight (Real.sin (Real.pi * θ))
        (-Real.exp (-Real.pi * t) - (-Real.cos (Real.pi * θ))) *
      (Real.pi * Real.exp (-Real.pi * t)) = (1 - θ) * hirschmanBeta (1 - θ) t := by
  have hpos := poisson_exp_pos_eq_hirschmanBeta (θ := 1 - θ)
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ t
  rwa [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub, Real.cos_pi_sub,
    show Real.exp (-Real.pi * t) - - -Real.cos (Real.pi * θ) =
      -(-Real.exp (-Real.pi * t) - -Real.cos (Real.pi * θ)) by ring, Real.poissonKernelRight_neg]
    at hpos

private lemma cov_exp_neg_pi_Ioi {g : ℝ → ℝ} : (IntegrableOn g (Set.Ioi 0) volume ↔
      Integrable (fun t : ℝ ↦ Real.pi * Real.exp (-Real.pi * t) * g (Real.exp (-Real.pi * t)))
        volume) ∧ ∫ y in Set.Ioi (0 : ℝ), g y =
      ∫ t : ℝ, Real.pi * Real.exp (-Real.pi * t) * g (Real.exp (-Real.pi * t)) := by
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-Real.pi * t)
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt φ (-Real.pi * φ t) Set.univ t :=
    fun t _ ↦ (((Real.hasDerivAt_exp (-Real.pi * t)).comp t
      ((hasDerivAt_id t).const_mul (-Real.pi))).congr_deriv
        (by simp only [φ]; ring)).hasDerivWithinAt
  have hinj : Set.InjOn φ Set.univ := fun _ _ _ _ hxy ↦
    mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) (Real.exp_injective hxy)
  have himg : φ '' Set.univ = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, φ]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ Real.exp_pos _, fun hy ↦ ⟨-Real.log y / Real.pi, by
      rw [show -Real.pi * (-Real.log y / Real.pi) = Real.log y by field_simp [Real.pi_ne_zero],
        Real.exp_log hy]⟩⟩
  have h1 := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul .univ hderiv hinj g
  have h2 := MeasureTheory.integral_image_eq_integral_abs_deriv_smul .univ hderiv hinj g
  rw [himg, integrableOn_univ] at h1; rw [himg, setIntegral_univ] at h2
  have habs : (fun t : ℝ ↦ |-Real.pi * φ t| • g (φ t)) =
      fun t : ℝ ↦ Real.pi * Real.exp (-Real.pi * t) * g (Real.exp (-Real.pi * t)) := by
    funext t; dsimp only [φ, smul_eq_mul]
    rw [abs_mul, abs_neg, abs_of_pos Real.pi_pos, abs_of_pos (Real.exp_pos _)]
  rw [habs] at h1 h2; exact ⟨h1, h2⟩

private lemma cov_neg_exp_neg_pi_Iio {g : ℝ → ℝ} : (IntegrableOn g (Set.Iio 0) volume ↔
      Integrable (fun t : ℝ ↦ Real.pi * Real.exp (-Real.pi * t) * g (-Real.exp (-Real.pi * t)))
        volume) ∧ ∫ y in Set.Iio (0 : ℝ), g y =
      ∫ t : ℝ, Real.pi * Real.exp (-Real.pi * t) * g (-Real.exp (-Real.pi * t)) := by
  have hemb := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpre : (Neg.neg ⁻¹' Set.Iio (0 : ℝ)) = Set.Ioi (0 : ℝ) := by ext y; simp
  have hint := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage hemb
    (f := g) (s := Set.Iio 0)
  have hval := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb hemb g
    (Set.Iio 0)
  rw [hpre] at hint hval
  exact ⟨hint.symm.trans (cov_exp_neg_pi_Ioi (g := g ∘ Neg.neg)).1,
    hval.symm.trans (cov_exp_neg_pi_Ioi (g := g ∘ Neg.neg)).2⟩

private lemma ae_ne_zero_comp_exp_neg_pi {φ : ℝ → ℂ} (hφ : ∀ᵐ y : ℝ ∂volume, 0 < y → φ y ≠ 0) :
    ∀ᵐ t : ℝ ∂volume, φ (Real.exp (-Real.pi * t)) ≠ 0 := by
  let S : Set ℝ := {y : ℝ | 0 < y ∧ φ y = 0}; let g₀ : ℝ → ℝ := S.indicator 1
  have hg₀_ae : g₀ =ᵐ[volume] 0 := hφ.mono fun _ hy ↦
    Set.indicator_of_notMem (fun hm : _ ∈ S ↦ hy hm.1 hm.2) 1
  have hint_t := cov_exp_neg_pi_Ioi.1.mp
    (((integrable_zero ℝ ℝ volume).congr hg₀_ae.symm).integrableOn)
  have hzero_t : ∫ t : ℝ, Real.pi * Real.exp (-Real.pi * t) * g₀ (Real.exp (-Real.pi * t)) = 0 :=
    cov_exp_neg_pi_Ioi.2.symm.trans (integral_eq_zero_of_ae (ae_restrict_of_ae hg₀_ae))
  have hae_t := (integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_nonneg
    (mul_pos Real.pi_pos (Real.exp_pos _)).le (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
    hint_t).mp hzero_t
  filter_upwards [hae_t] with t ht h0
  have hpos : 0 < Real.pi * Real.exp (-Real.pi * t) := mul_pos Real.pi_pos (Real.exp_pos _)
  have hval : Real.pi * Real.exp (-Real.pi * t) * g₀ (Real.exp (-Real.pi * t)) =
      Real.pi * Real.exp (-Real.pi * t) := by
    dsimp only [g₀]; rw [Set.indicator_of_mem (⟨Real.exp_pos _, h0⟩ : _ ∈ S), Pi.one_apply, mul_one]
  change Real.pi * Real.exp (-Real.pi * t) * g₀ (Real.exp (-Real.pi * t)) = 0 at ht; linarith

/-- **Scalar Hirschman strip interpolation inequality**. -/
theorem hirschman_strip_log_abs_le {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h {z : ℂ | z.re ∈ Set.Icc 0 1})
    (hh_diff : DifferentiableOn ℂ h {z : ℂ | z.re ∈ Set.Ioo 0 1})
    (hh_bdd : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 0 1 → ‖h z‖ ≤ M)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hhθ : h (θ : ℂ) ≠ 0) :
    Integrable (fun t : ℝ ↦ (1 - θ) * Real.log ‖h ((t : ℂ) * Complex.I)‖ *
        hirschmanBeta (1 - θ) t) volume ∧
      Integrable (fun t : ℝ ↦ θ * Real.log ‖h (1 + (t : ℂ) * Complex.I)‖ *
        hirschmanBeta θ t) volume ∧
      (∀ᵐ t : ℝ ∂volume, h ((t : ℂ) * Complex.I) ≠ 0 ∧ h (1 + (t : ℂ) * Complex.I) ≠ 0) ∧
      Real.log ‖h (θ : ℂ)‖ ≤
        (∫ t : ℝ, (1 - θ) * Real.log ‖h ((t : ℂ) * Complex.I)‖ * hirschmanBeta (1 - θ) t) +
          ∫ t : ℝ, θ * Real.log ‖h (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t := by
  let F : ℂ → ℂ := fun s ↦ h (stripOfRightHalfPlane s)
  let f : ℝ → ℂ := fun y ↦ if y = 0 then 0 else h (stripOfRightHalfPlane ((y : ℂ) * Complex.I))
  have hHardy := isRightHalfPlaneHardy_comp_stripOfRightHalfPlane hh_cont hh_diff hh_bdd
  let D : ℝ := Real.sin (Real.pi * θ); let y₀ : ℝ := -Real.cos (Real.pi * θ)
  have hD : 0 < D := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hθ.1)
    (mul_lt_of_lt_one_right Real.pi_pos hθ.2)
  have hsθ_eq : F (((0 + D : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I) = h (θ : ℂ) := by
    dsimp only [F, D, y₀]; rw [zero_add, stripOfRightHalfPlane_sin_sub_cos hθ]
  have hFsθ : F (((0 + D : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I) ≠ 0 := hsθ_eq.symm ▸ hhθ
  obtain ⟨hInt_R, -, -, hSJ⟩ := hHardy.szego_jensen_inequality hD y₀ hFsθ
  change Real.log ‖F (((0 + D : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I)‖ ≤ _ at hSJ; rw [hsθ_eq] at hSJ
  have hae_f : ∀ᵐ y : ℝ ∂volume, f y ≠ 0 :=
    hHardy.ae_ne_zero ⟨((0 + D : ℝ) : ℂ) + (y₀ : ℂ) * Complex.I, by simp [hD], hFsθ⟩
  have hf_exp_pos : ∀ t : ℝ, f (Real.exp (-Real.pi * t)) = h (1 + (t : ℂ) * Complex.I) := fun t ↦ by
    have hy : 0 < Real.exp (-Real.pi * t) := Real.exp_pos _; dsimp only [f]
    rw [ite_eq_right_iff.mpr fun h0 ↦ (hy.ne' h0).elim, stripOfRightHalfPlane_mul_I_of_pos hy,
      Real.log_exp]
    congr 1; rw [show -Real.pi * t / Real.pi = -t by field_simp [Real.pi_ne_zero]]; push_cast; ring
  have hf_exp_neg : ∀ t : ℝ, f (-Real.exp (-Real.pi * t)) = h ((t : ℂ) * Complex.I) := fun t ↦ by
    have hy : -Real.exp (-Real.pi * t) < 0 := neg_neg_of_pos (Real.exp_pos _); dsimp only [f]
    rw [ite_eq_right_iff.mpr fun h0 ↦ (hy.ne h0).elim, stripOfRightHalfPlane_mul_I_of_neg hy,
      neg_neg, Real.log_exp]
    congr 1; rw [show -Real.pi * t / Real.pi = -t by field_simp [Real.pi_ne_zero]]; push_cast; ring
  let g : ℝ → ℝ := fun y ↦ Real.log ‖f y‖ * Real.poissonKernelRight D (y - y₀)
  have hg_pos_pull :
      (fun t : ℝ ↦ Real.pi * Real.exp (-Real.pi * t) * g (Real.exp (-Real.pi * t))) =
        fun t : ℝ ↦ θ * Real.log ‖h (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t :=
    funext fun t ↦ by
      dsimp only [g, D, y₀]; rw [hf_exp_pos t]
      linear_combination Real.log ‖h (1 + (t : ℂ) * Complex.I)‖ *
        poisson_exp_pos_eq_hirschmanBeta hθ t
  have hg_neg_pull :
      (fun t : ℝ ↦ Real.pi * Real.exp (-Real.pi * t) * g (-Real.exp (-Real.pi * t))) =
        fun t : ℝ ↦ (1 - θ) * Real.log ‖h ((t : ℂ) * Complex.I)‖ * hirschmanBeta (1 - θ) t :=
    funext fun t ↦ by
      dsimp only [g, D, y₀]; rw [hf_exp_neg t]
      linear_combination Real.log ‖h ((t : ℂ) * Complex.I)‖ * poisson_exp_neg_eq_hirschmanBeta hθ t
  have hsplit : ∫ y : ℝ, g y = (∫ y in Set.Iio (0 : ℝ), g y) + ∫ y in Set.Ioi (0 : ℝ), g y := by
    have hu : (Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] Set.univ := by
      rw [show Set.Iio (0 : ℝ) ∪ Set.Ioi (0 : ℝ) = ({0}ᶜ : Set ℝ) by
        ext y; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ioi, Set.mem_compl_iff,
          Set.mem_singleton_iff, ne_iff_lt_or_gt]]
      exact eventuallyEqSet_univ.mpr (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))
    rw [← setIntegral_univ, ← Measure.restrict_congr_set hu, MeasureTheory.setIntegral_union
      (Set.disjoint_left.mpr fun _ hy1 hy2 ↦ lt_asymm hy1 hy2) measurableSet_Ioi
      hInt_R.integrableOn hInt_R.integrableOn]
  have hae1 : ∀ᵐ t : ℝ ∂volume, h (1 + (t : ℂ) * Complex.I) ≠ 0 := by
    simpa only [hf_exp_pos] using ae_ne_zero_comp_exp_neg_pi (hae_f.mono fun _ hy _ ↦ hy)
  have hae0 : ∀ᵐ t : ℝ ∂volume, h ((t : ℂ) * Complex.I) ≠ 0 := by
    have hae_neg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hae_f
    simpa only [hf_exp_neg] using ae_ne_zero_comp_exp_neg_pi (hae_neg.mono fun _ hy _ ↦ hy)
  refine ⟨hg_neg_pull ▸ cov_neg_exp_neg_pi_Iio.1.mp hInt_R.integrableOn,
    hg_pos_pull ▸ cov_exp_neg_pi_Ioi.1.mp hInt_R.integrableOn, hae0.and hae1, ?_⟩
  rw [hsplit, cov_neg_exp_neg_pi_Iio.2, cov_exp_neg_pi_Ioi.2, hg_neg_pull, hg_pos_pull] at hSJ
  exact hSJ

section MatrixInterpolation
open scoped InnerProductSpace Matrix.Norms.L2Operator

private lemma exists_bilinear_attaining_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A ≠ 0) :
    ∃ u v : n → ℂ, ‖∑ i : n, star (u i) * ∑ j : n, A i j * v j‖ = ‖A‖ ∧
      ∀ B : Matrix n n ℂ, ‖∑ i : n, star (u i) * ∑ j : n, B i j * v j‖ ≤ ‖B‖ := by
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
  have hT_norm : ‖T‖ = ‖A‖ := Matrix.l2_opNorm_toEuclideanCLM A
  obtain ⟨v, hv_mem, hv_max⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ n) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ (continuous_norm.comp T.continuous).continuousOn
  have hv_le : ‖v‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hv_mem
  have hTv_ge : ‖T‖ ≤ ‖T v‖ := T.opNorm_le_bound (norm_nonneg _) fun w ↦ by
    by_cases hw : w = 0; · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have hle : ‖T (((‖w‖ : ℂ)⁻¹) • w)‖ ≤ ‖T v‖ := hv_max <| by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        inv_mul_le_iff₀ hw_pos] at hle; rwa [mul_comm]
  have hTv_eq : ‖T v‖ = ‖A‖ := le_antisymm (((T.le_opNorm v).trans ((mul_le_mul_of_nonneg_left
    hv_le (norm_nonneg T)).trans_eq (mul_one _))).trans_eq hT_norm) (hT_norm.symm.trans_le hTv_ge)
  have hTv_pos : 0 < ‖T v‖ := hTv_eq.symm ▸ norm_pos_iff.mpr hA
  let u : EuclideanSpace ℂ n := ((‖T v‖ : ℂ)⁻¹) • (T v)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hTv_pos.le,
      inv_mul_cancel₀ hTv_pos.ne']
  have hsum_eq : ∀ B : Matrix n n ℂ, ∑ i : n, star (u.ofLp i) * ∑ j : n, B i j * v.ofLp j =
      ⟪u, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B v⟫_ℂ := fun B ↦ by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have happ : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B v).ofLp i =
        ∑ j : n, B i j * v.ofLp j := by rw [Matrix.ofLp_toEuclideanCLM]; rfl
    rw [RCLike.inner_apply, happ, ← Complex.star_def, mul_comm]
  refine ⟨u.ofLp, v.ofLp, ?_, fun B ↦ ?_⟩
  · rw [hsum_eq A]; change ‖⟪u, T v⟫_ℂ‖ = ‖A‖
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal, norm_mul,
      norm_inv, norm_pow, RCLike.norm_ofReal, Complex.norm_real, Real.norm_of_nonneg hTv_pos.le,
      abs_of_pos hTv_pos]; field_simp [hTv_pos.ne']; exact hTv_eq
  · rw [hsum_eq B]; let S := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) B
    exact (norm_inner_le_norm u (S v)).trans (((hu_norm.symm ▸ one_mul ‖S v‖).symm ▸
      S.le_opNorm v).trans (((mul_le_mul_of_nonneg_left hv_le (norm_nonneg S)).trans_eq
        (mul_one _)).trans_eq (Matrix.l2_opNorm_toEuclideanCLM B)))

private lemma integrable_and_mono_hirschmanBeta {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {a b : ℝ → ℝ}
    (ha : Integrable (fun t : ℝ ↦ θ * a t * hirschmanBeta θ t) volume) (hb_meas : Measurable b)
    {B : ℝ} (hab : ∀ᵐ t : ℝ ∂volume, a t ≤ b t ∧ b t ≤ B) :
    Integrable (fun t : ℝ ↦ θ * b t * hirschmanBeta θ t) volume ∧
      (∫ t : ℝ, θ * a t * hirschmanBeta θ t) ≤ ∫ t : ℝ, θ * b t * hirschmanBeta θ t := by
  let up : ℝ → ℝ := fun t ↦ θ * B * hirschmanBeta θ t
  have hup : Integrable up volume := by
    simpa only [up, mul_assoc] using (integrable_hirschmanBeta hθ).const_mul (θ * B)
  have hint : Integrable (fun t : ℝ ↦ θ * b t * hirschmanBeta θ t) volume := by
    refine (ha.norm.add hup.norm).mono' (((continuous_const.measurable.mul hb_meas).mul
      (continuous_hirschmanBeta hθ).measurable).aestronglyMeasurable) ?_
    filter_upwards [hab] with t ht
    have hw : 0 ≤ θ * hirschmanBeta θ t := mul_nonneg hθ.1.le (hirschmanBeta_nonneg hθ t)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by nlinarith [ht.1, neg_abs_le (θ * a t * hirschmanBeta θ t), abs_nonneg (up t)],
      by dsimp only [up] at *; nlinarith [ht.2, le_abs_self (θ * B * hirschmanBeta θ t),
          abs_nonneg (θ * a t * hirschmanBeta θ t)]⟩
  exact ⟨hint, integral_mono_ae ha hint (hab.mono fun t ht ↦ by
    nlinarith [ht.1, mul_nonneg hθ.1.le (hirschmanBeta_nonneg hθ t)])⟩

private lemma integrable_log_hirschmanBeta {g : ℝ → ℝ} (hg_cont : Continuous g) {m₀ M : ℝ}
    (hm₀_pos : 0 < m₀) (hlo : ∀ t : ℝ, m₀ ≤ g t) (hhi : ∀ t : ℝ, g t ≤ M) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ Real.log (g t) * hirschmanBeta θ t) volume := by
  let K : ℝ := max |Real.log m₀| |Real.log (max M m₀)|
  refine integrable_mul_hirschmanBeta ⟨K, fun t ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    (hg_cont.log fun t ↦ (hm₀_pos.trans_le (hlo t)).ne') hθ
  · linarith [Real.log_le_log hm₀_pos (hlo t), neg_abs_le (Real.log m₀),
      le_max_left |Real.log m₀| |Real.log (max M m₀)|]
  · linarith [Real.log_le_log (hm₀_pos.trans_le (hlo t)) ((hhi t).trans (le_max_left M m₀)),
      le_abs_self (Real.log (max M m₀)), le_max_right |Real.log m₀| |Real.log (max M m₀)|]

private lemma continuous_norm_strip_line {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℂ → Matrix n n ℂ}
    (hH_cont : ∀ i j : n, ContinuousOn (fun z : ℂ ↦ H z i j) {z : ℂ | z.re ∈ Set.Icc 0 1})
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun t : ℝ ↦ ‖H ((c : ℂ) + (t : ℂ) * Complex.I)‖) := by
  have hcontH : ContinuousOn H {z : ℂ | z.re ∈ Set.Icc 0 1} :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hH_cont i j
  exact (hcontH.comp_continuous (by fun_prop : Continuous fun t : ℝ ↦
    (c : ℂ) + (t : ℂ) * Complex.I) fun _ ↦ by simpa using hc).norm

private lemma integrable_log_line {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℂ → Matrix n n ℂ}
    (hH_cont : ∀ i j : n, ContinuousOn (fun z : ℂ ↦ H z i j) {z : ℂ | z.re ∈ Set.Icc 0 1})
    {M m₀ c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hm₀_pos : 0 < m₀)
    (hlo : ∀ t : ℝ, m₀ ≤ ‖H ((c : ℂ) + (t : ℂ) * Complex.I)‖)
    (hhi : ∀ t : ℝ, ‖H ((c : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ Real.log ‖H ((c : ℂ) + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t)
      volume :=
  integrable_log_hirschmanBeta (continuous_norm_strip_line hH_cont hc) hm₀_pos hlo hhi hθ

/-- **Logarithmic matrix Hirschman strip interpolation inequality**. -/
theorem hirschman_strip_matrix_log_opNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℂ → Matrix n n ℂ}
    (hH_cont : ∀ i j : n, ContinuousOn (fun z : ℂ ↦ H z i j) {z : ℂ | z.re ∈ Set.Icc 0 1})
    (hH_diff : ∀ i j : n, DifferentiableOn ℂ (fun z : ℂ ↦ H z i j) {z : ℂ | z.re ∈ Set.Ioo 0 1})
    (hH_bdd : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 0 1 → ‖H z‖ ≤ M)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hHθ : H (θ : ℂ) ≠ 0) :
    Integrable (fun t : ℝ ↦ (1 - θ) * Real.log ‖H ((t : ℂ) * Complex.I)‖ *
        hirschmanBeta (1 - θ) t) volume ∧
      Integrable (fun t : ℝ ↦ θ * Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ *
        hirschmanBeta θ t) volume ∧
      (∀ᵐ t : ℝ ∂volume, 0 < ‖H ((t : ℂ) * Complex.I)‖ ∧ 0 < ‖H (1 + (t : ℂ) * Complex.I)‖) ∧
      Real.log ‖H (θ : ℂ)‖ ≤
        (∫ t : ℝ, (1 - θ) * Real.log ‖H ((t : ℂ) * Complex.I)‖ * hirschmanBeta (1 - θ) t) +
          ∫ t : ℝ, θ * Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t := by
  obtain ⟨M, hM⟩ := hH_bdd; obtain ⟨u, v, h_att, h_le⟩ := exists_bilinear_attaining_l2_opNorm hHθ
  let h : ℂ → ℂ := fun z ↦ ∑ i : n, star (u i) * ∑ j : n, H z i j * v j
  have hh_cont : ContinuousOn h {z : ℂ | z.re ∈ Set.Icc 0 1} := by dsimp only [h]; fun_prop
  have hh_diff : DifferentiableOn ℂ h {z : ℂ | z.re ∈ Set.Ioo 0 1} :=
    DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.const_mul
      (DifferentiableOn.fun_sum fun j _ ↦ (hH_diff i j).mul_const _) _
  have hhθ : h (θ : ℂ) ≠ 0 := norm_ne_zero_iff.mp (h_att.symm ▸ (norm_pos_iff.mpr hHθ).ne')
  obtain ⟨hint0_h, hint1_h, hae_h, hineq_h⟩ :=
    hirschman_strip_log_abs_le hh_cont hh_diff ⟨M, fun z hz ↦ (h_le (H z)).trans (hM z hz)⟩ hθ hhθ
  have hc0 : Continuous (fun t : ℝ ↦ ‖H ((t : ℂ) * Complex.I)‖) := by
    simpa using continuous_norm_strip_line hH_cont (c := 0) ⟨le_rfl, zero_le_one⟩
  have hc1 : Continuous (fun t : ℝ ↦ ‖H (1 + (t : ℂ) * Complex.I)‖) := by
    simpa using continuous_norm_strip_line hH_cont (c := 1) ⟨zero_le_one, le_rfl⟩
  have h1θ : 1 - θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  obtain ⟨hInt0, hmono0⟩ := integrable_and_mono_hirschmanBeta h1θ
    (b := fun x ↦ Real.log ‖H ((x : ℂ) * Complex.I)‖) hint0_h
    (Real.measurable_log.comp hc0.measurable) (B := Real.log (max M 1))
    (hae_h.mono fun _ ht ↦ ⟨Real.log_le_log (norm_pos_iff.mpr ht.1) (h_le _), Real.log_le_log
      ((norm_pos_iff.mpr ht.1).trans_le (h_le _)) ((hM _ (by simp)).trans (le_max_left M 1))⟩)
  obtain ⟨hInt1, hmono1⟩ := integrable_and_mono_hirschmanBeta hθ
    (b := fun x ↦ Real.log ‖H (1 + (x : ℂ) * Complex.I)‖) hint1_h
    (Real.measurable_log.comp hc1.measurable) (B := Real.log (max M 1))
    (hae_h.mono fun _ ht ↦ ⟨Real.log_le_log (norm_pos_iff.mpr ht.2) (h_le _), Real.log_le_log
      ((norm_pos_iff.mpr ht.2).trans_le (h_le _)) ((hM _ (by simp)).trans (le_max_left M 1))⟩)
  refine ⟨hInt0, hInt1, hae_h.mono fun _ ht ↦
    ⟨(norm_pos_iff.mpr ht.1).trans_le (h_le _), (norm_pos_iff.mpr ht.2).trans_le (h_le _)⟩, ?_⟩
  have hnorm_eq : ‖h (θ : ℂ)‖ = ‖H (θ : ℂ)‖ := h_att; rw [← hnorm_eq]; linarith

/-- **Exponential matrix Hirschman strip interpolation inequality**. -/
theorem hirschman_strip_matrix_opNorm {n : Type*} [Fintype n] [DecidableEq n] {H : ℂ → Matrix n n ℂ}
    (hH_cont : ∀ i j : n, ContinuousOn (fun z : ℂ ↦ H z i j) {z : ℂ | z.re ∈ Set.Icc 0 1})
    (hH_diff : ∀ i j : n, DifferentiableOn ℂ (fun z : ℂ ↦ H z i j) {z : ℂ | z.re ∈ Set.Ioo 0 1})
    (hH_bdd : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 0 1 → ‖H z‖ ≤ M)
    (hH_pos : ∃ m₀ : ℝ, 0 < m₀ ∧ (∀ t : ℝ, m₀ ≤ ‖H ((t : ℂ) * Complex.I)‖) ∧
      (∀ t : ℝ, m₀ ≤ ‖H (1 + (t : ℂ) * Complex.I)‖)) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ (1 - θ) * Real.log ‖H ((t : ℂ) * Complex.I)‖ *
        hirschmanBeta (1 - θ) t) volume ∧
      Integrable (fun t : ℝ ↦ θ * Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ *
        hirschmanBeta θ t) volume ∧ ‖H (θ : ℂ)‖ ≤ Real.exp
        ((∫ t : ℝ, (1 - θ) * Real.log ‖H ((t : ℂ) * Complex.I)‖ * hirschmanBeta (1 - θ) t) +
          ∫ t : ℝ, θ * Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t) := by
  obtain ⟨M, hM⟩ := hH_bdd; obtain ⟨m₀, hm₀_pos, hm₀_0, hm₀_1⟩ := hH_pos
  have h0 := integrable_log_line hH_cont ⟨le_rfl, zero_le_one⟩ hm₀_pos
    (by simpa using hm₀_0) (by simpa using fun t ↦ hM _ (by simp))
    (θ := 1 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have h1 := integrable_log_line hH_cont ⟨zero_le_one, le_rfl⟩ hm₀_pos
    (by simpa using hm₀_1) (by simpa using fun t ↦ hM _ (by simp)) (θ := θ) hθ
  refine ⟨by simpa only [zero_add, mul_assoc, Complex.ofReal_zero] using h0.const_mul (1 - θ),
    by simpa only [Complex.ofReal_one, mul_assoc] using h1.const_mul θ, ?_⟩
  by_cases hHθ : H (θ : ℂ) = 0; · rw [hHθ, norm_zero]; exact (Real.exp_pos _).le
  · obtain ⟨-, -, -, hlog_le⟩ := hirschman_strip_matrix_log_opNorm_le hH_cont hH_diff ⟨M, hM⟩ hθ hHθ
    rw [← Real.exp_log (norm_pos_iff.mpr hHθ)]; exact Real.exp_le_exp.mpr hlog_le

/-- **Contractive-boundary matrix Hirschman strip interpolation inequality**. -/
theorem hirschman_strip_matrix_opNorm_of_norm_imag_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {H : ℂ → Matrix n n ℂ}
    (hH_cont : ∀ i j : n, ContinuousOn (fun z : ℂ ↦ H z i j) {z : ℂ | z.re ∈ Set.Icc 0 1})
    (hH_diff : ∀ i j : n, DifferentiableOn ℂ (fun z : ℂ ↦ H z i j) {z : ℂ | z.re ∈ Set.Ioo 0 1})
    (hH_bdd : ∃ M : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 0 1 → ‖H z‖ ≤ M)
    (hH_imag : ∀ t : ℝ, ‖H ((t : ℂ) * Complex.I)‖ ≤ 1)
    (hH_one : ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ t : ℝ, m₁ ≤ ‖H (1 + (t : ℂ) * Complex.I)‖)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun t : ℝ ↦ Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t) volume ∧
      ‖H (θ : ℂ)‖ ≤
        Real.exp (θ * ∫ t : ℝ, Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t) ∧
      (0 < ‖H (θ : ℂ)‖ → (1 / θ) * Real.log ‖H (θ : ℂ)‖ ≤
        ∫ t : ℝ, Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t) := by
  obtain ⟨M, hM⟩ := hH_bdd; obtain ⟨m₁, hm₁_pos, hm₁⟩ := hH_one
  have h1 := integrable_log_line hH_cont ⟨zero_le_one, le_rfl⟩ hm₁_pos
    (by simpa using hm₁) (by simpa using fun t ↦ hM _ (by simp)) hθ
  have hlog_main : H (θ : ℂ) ≠ 0 → Real.log ‖H (θ : ℂ)‖ ≤
      θ * ∫ t : ℝ, Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t := fun hHθ ↦ by
    obtain ⟨hInt0, -, hae_pos, hineq⟩ :=
      hirschman_strip_matrix_log_opNorm_le hH_cont hH_diff ⟨M, hM⟩ hθ hHθ
    have h1θ : 1 - θ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hnonpos0 : (∫ t : ℝ, (1 - θ) * Real.log ‖H ((t : ℂ) * Complex.I)‖ *
        hirschmanBeta (1 - θ) t) ≤ 0 := by
      rw [← integral_zero ℝ ℝ (μ := volume)]
      refine integral_mono_ae hInt0 (integrable_zero _ _ _) (hae_pos.mono fun t ht ↦ ?_)
      nlinarith [Real.log_nonpos ht.1.le (hH_imag t),
        mul_nonneg h1θ.1.le (hirschmanBeta_nonneg h1θ t)]
    have hpull : (∫ t : ℝ, θ * Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t) =
        θ * ∫ t : ℝ, Real.log ‖H (1 + (t : ℂ) * Complex.I)‖ * hirschmanBeta θ t := by
      simp_rw [mul_assoc]; exact integral_const_mul θ _
    linarith
  refine ⟨by simpa only [Complex.ofReal_one] using h1, ?_,
    fun hpos ↦ by rw [one_div, inv_mul_le_iff₀ hθ.1]; exact hlog_main (norm_pos_iff.mp hpos)⟩
  by_cases hHθ : H (θ : ℂ) = 0; · rw [hHθ, norm_zero]; exact (Real.exp_pos _).le
  · rw [← Real.exp_log (norm_pos_iff.mpr hHθ)]; exact Real.exp_le_exp.mpr (hlog_main hHθ)

end MatrixInterpolation

end Papers.arxiv_2109_10880

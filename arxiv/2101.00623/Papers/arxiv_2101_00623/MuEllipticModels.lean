module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer, Martin Fuchs,
   "Liouville-type results in two dimensions for stationary points of functionals with linear
   growth", arXiv:2101.00623 (v2), https://arxiv.org/abs/2101.00623. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Explicit μ-Elliptic Model Densities and Linear-Drift Counterexample

This module formalizes the explicit `C²` radial and non-coercive model densities in Lean with
standard axioms for `arXiv:2101.00623v2` (Section 1):

- **Minimal-surface integrand**: `minimalSurfaceDensity` (`√(1 + ‖Z‖²)`) with `C²` regularity,
  unit gradient bound, and sharp `3`-ellipticity Hessian bounds.
- **Linear-drift counterexample**: `linearDriftCounterexampleDensity` (`√(1 + ‖Z‖²) - 2 Z_{0,0}`)
  and `not_exists_linear_growth_lower_of_linear_drift`, showing that the Section 1 gradient and
  Hessian conditions (1.2)–(1.3) alone do not imply raw lower linear growth without subtracting
  the linear drift at the origin.
- **Prescribed-`μ` double-integral model families**: `modelDensityOne` and `modelDensityTwo`,
  verified to be `C²`, gradient-bounded, and two-sided `μ`-elliptic for every `μ > 1` and
  `N : ℕ`.

## Main declarations

* `Papers.arxiv_2101_00623.minimalSurfaceDensity`,
  `Papers.arxiv_2101_00623.contDiff_minimalSurfaceDensity`,
  `Papers.arxiv_2101_00623.norm_gradient_minimalSurfaceDensity_le`,
  `Papers.arxiv_2101_00623.hessian_bounds_minimalSurfaceDensity`
* `Papers.arxiv_2101_00623.linearDriftCounterexampleDensity`,
  `Papers.arxiv_2101_00623.not_exists_linear_growth_lower_of_linear_drift`
* `Papers.arxiv_2101_00623.modelDensityOne`,
  `Papers.arxiv_2101_00623.modelDensityOne_properties`
* `Papers.arxiv_2101_00623.modelDensityTwo`,
  `Papers.arxiv_2101_00623.modelDensityTwo_properties`

## Source correspondence

Read against `arXiv:2101.00623v2` (`Liouville_linear_extended.tex`):

* Section 1, lines 173–188: `minimalSurfaceDensity`, `modelDensityOne`, `modelDensityTwo`, and
  `linearDriftCounterexampleDensity` (documenting the normalization of linear drift noted in the
  source).

## Formalization Notes

* Section 1, lines 173–178 (`arXiv:2101.00623v2`): the introductory remark states that (1.2) and
  (1.3) imply raw lower linear growth `a |Z| - b ≤ F(Z)` with `a > 0`. Adding a linear drift
  `Z ↦ -2 Z_{0,0}` preserves `C²` regularity, (1.2), and (1.3), while violating raw lower linear
  growth (`not_exists_linear_growth_lower_of_linear_drift`). Subtracting `⟪∇ F 0, Z⟫_ℝ` restores
  the exact coercive linear growth (`exists_linear_growth_sub_grad_zero` in
  `Papers.arxiv_2101_00623.MuEllipticSystem`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_00623

/-! ### Explicit Minimal-Surface, Drift Counterexample, and Prescribed-`μ` Model Densities -/


/-- The minimal-surface energy density `F(Z) = √(1 + ‖Z‖²)` on `ℝ^{2 × N}`. -/
def minimalSurfaceDensity {N : ℕ} (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) : ℝ :=
  Real.sqrt (1 + ‖Z‖ ^ 2)

/-- Definitional expansion of `minimalSurfaceDensity`. -/
theorem minimalSurfaceDensity_def {N : ℕ} (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) :
    minimalSurfaceDensity Z = Real.sqrt (1 + ‖Z‖ ^ 2) :=
  rfl

private noncomputable def innerCLM (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] : V →L[ℝ] V →L[ℝ] ℝ :=
  { toFun := innerSL ℝ
    map_add' := map_add (innerSL ℝ)
    map_smul' := fun _ _ ↦ by simp
    cont := (innerSL ℝ).continuous }

private lemma innerCLM_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x y : V) : innerCLM V x y = ⟪x, y⟫_ℝ :=
  rfl

private lemma hasFDerivAt_norm_sq_euclid {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (Z : V) :
    HasFDerivAt (fun x : V ↦ ‖x‖ ^ 2) ((2 : ℝ) • innerSL ℝ Z) Z := by
  simpa only [Nat.cast_ofNat, ← Nat.cast_smul_eq_nsmul ℝ 2] using
    (hasStrictFDerivAt_norm_sq Z).hasFDerivAt

private lemma hasFDerivAt_minimalSurfaceDensity {N : ℕ}
    (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) :
    HasFDerivAt minimalSurfaceDensity
      ((1 + ‖Z‖ ^ 2) ^ (-(1 : ℝ) / 2) • innerCLM _ Z) Z := by
  have hpos : 0 < 1 + ‖Z‖ ^ 2 := by positivity
  have h1 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2)
    (Or.inl hpos.ne')).comp_hasFDerivAt Z ((hasFDerivAt_norm_sq_euclid Z).const_add 1)
  have hfun : ((fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ∘ fun x : EuclideanSpace ℝ (Fin 2 × Fin N) ↦
      1 + ‖x‖ ^ 2) = minimalSurfaceDensity := funext fun x ↦ by
    simp [minimalSurfaceDensity, Real.sqrt_eq_rpow]
  have hder : (((1 : ℝ) / 2 * (1 + ‖Z‖ ^ 2) ^ ((1 : ℝ) / 2 - 1)) • ((2 : ℝ) • innerSL ℝ Z)) =
      (1 + ‖Z‖ ^ 2) ^ (-(1 : ℝ) / 2) • innerCLM _ Z := by
    rw [smul_smul, show ((1 : ℝ) / 2 - 1 : ℝ) = -(1 : ℝ) / 2 by norm_num]
    congr 1
    ring
  rwa [hfun, hder] at h1

private lemma hasFDerivAt_fderiv_minimalSurfaceDensity {N : ℕ}
    (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) :
    HasFDerivAt (fderiv ℝ (minimalSurfaceDensity (N := N)))
      ((1 + ‖Z‖ ^ 2) ^ (-(1 : ℝ) / 2) • innerCLM _ +
        ((-(1 + ‖Z‖ ^ 2) ^ (-(3 : ℝ) / 2)) • innerSL ℝ Z).smulRight (innerCLM _ Z)) Z := by
  rw [show fderiv ℝ (minimalSurfaceDensity (N := N)) =
      fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2) • innerCLM _ x from
    funext fun x ↦ (hasFDerivAt_minimalSurfaceDensity x).fderiv]
  have hpos : 0 < 1 + ‖Z‖ ^ 2 := by positivity
  have hcoeff : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2 × Fin N) ↦
      (1 + ‖x‖ ^ 2) ^ (-(1 : ℝ) / 2))
      ((-(1 + ‖Z‖ ^ 2) ^ (-(3 : ℝ) / 2)) • innerSL ℝ Z) Z := by
    have h1 := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 2)
      (Or.inl hpos.ne')).comp_hasFDerivAt Z ((hasFDerivAt_norm_sq_euclid Z).const_add 1)
    have hder : ((-(1 : ℝ) / 2 * (1 + ‖Z‖ ^ 2) ^ (-(1 : ℝ) / 2 - 1)) • ((2 : ℝ) • innerSL ℝ Z)) =
        (-(1 + ‖Z‖ ^ 2) ^ (-(3 : ℝ) / 2)) • innerSL ℝ Z := by
      rw [smul_smul, show (-(1 : ℝ) / 2 - 1 : ℝ) = -(3 : ℝ) / 2 by norm_num]
      congr 1
      ring
    rwa [hder] at h1
  exact hcoeff.smul (innerCLM (EuclideanSpace ℝ (Fin 2 × Fin N))).hasFDerivAt

/-- The minimal-surface density `F(Z) = √(1 + ‖Z‖²)` is `C²` on `ℝ^{2 × N}`. -/
theorem contDiff_minimalSurfaceDensity {N : ℕ} :
    ContDiff ℝ 2 (minimalSurfaceDensity (N := N)) := by
  have heq : (minimalSurfaceDensity (N := N)) =
      fun x ↦ Real.sqrt (1 + ⟪x, x⟫_ℝ) := by
    ext x
    rw [minimalSurfaceDensity_def, real_inner_self_eq_norm_sq]
  rw [heq]
  exact (contDiff_const.add (contDiff_id.inner ℝ contDiff_id)).sqrt fun x ↦ by
    rw [real_inner_self_eq_norm_sq]; positivity

/-- Gradient formula and unit gradient bound for `minimalSurfaceDensity`:
`∇F(Z) = (1 + ‖Z‖²)^{-1/2} • Z` and `‖∇F(Z)‖ ≤ 1`. -/
theorem norm_gradient_minimalSurfaceDensity_le {N : ℕ}
    (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) :
    ‖∇ minimalSurfaceDensity Z‖ ≤ 1 := by
  have hgrad : ∇ minimalSurfaceDensity Z = (1 + ‖Z‖ ^ 2) ^ (-(1 : ℝ) / 2) • Z := by
    refine ext_inner_right ℝ fun Y ↦ ?_
    rw [inner_gradient_left, (hasFDerivAt_minimalSurfaceDensity Z).fderiv]
    simp [innerCLM_apply, inner_smul_left]
  rw [hgrad, norm_smul, Real.norm_of_nonneg (by positivity), neg_div, Real.rpow_neg (by positivity)]
  rw [← Real.sqrt_eq_rpow, ← div_eq_inv_mul, div_le_one (Real.sqrt_pos.mpr (by positivity))]
  have hsq : ‖Z‖ ≤ Real.sqrt (1 + ‖Z‖ ^ 2) := by
    have h1 : ‖Z‖ ^ 2 ≤ 1 + ‖Z‖ ^ 2 := by linarith
    calc
      ‖Z‖ = Real.sqrt (‖Z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg Z)).symm
      _ ≤ Real.sqrt (1 + ‖Z‖ ^ 2) := Real.sqrt_le_sqrt h1
  exact hsq

/-- Two-sided `3`-ellipticity bounds for `minimalSurfaceDensity`:
`(1 + ‖Z‖)⁻³ * ‖Y‖² ≤ D²F(Z)(Y, Y) ≤ √2 * (1 + ‖Z‖)⁻¹ * ‖Y‖²`. -/
theorem hessian_bounds_minimalSurfaceDensity {N : ℕ}
    (Z Y : EuclideanSpace ℝ (Fin 2 × Fin N)) :
    (1 : ℝ) * (1 + ‖Z‖) ^ (-(3 : ℝ)) * ‖Y‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ minimalSurfaceDensity) Z Y Y ∧
    fderiv ℝ (fderiv ℝ minimalSurfaceDensity) Z Y Y ≤
      Real.sqrt 2 * (1 + ‖Z‖) ^ (-(1 : ℝ)) * ‖Y‖ ^ 2 := by
  rw [(hasFDerivAt_fderiv_minimalSurfaceDensity Z).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerCLM_apply,
    innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  set s : ℝ := 1 + ‖Z‖ ^ 2
  have hs_pos : 0 < s := by positivity
  have hs12_pos : 0 < s ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hs_pos _
  have hs32_pos : 0 < s ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hs_pos _
  have hcs : ⟪Z, Y⟫_ℝ ^ 2 ≤ ‖Z‖ ^ 2 * ‖Y‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm Z Y
    nlinarith [sq_abs ⟪Z, Y⟫_ℝ, abs_nonneg ⟪Z, Y⟫_ℝ, norm_nonneg Z, norm_nonneg Y]
  have hpow1 : s ^ (-(1 : ℝ) / 2) = 1 / s ^ ((1 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hs_pos.le, ← one_div]
  have hpow3 : s ^ (-(3 : ℝ) / 2) = 1 / s ^ ((3 : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hs_pos.le, one_div]
  have hpow_rel : s ^ ((3 : ℝ) / 2) = s * s ^ ((1 : ℝ) / 2) := by
    rw [show ((3 : ℝ) / 2 : ℝ) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hs_pos, Real.rpow_one]
  have hcomb : 1 / s ^ ((1 : ℝ) / 2) * ‖Y‖ ^ 2 + -(1 / s ^ ((3 : ℝ) / 2)) * ⟪Z, Y⟫_ℝ * ⟪Z, Y⟫_ℝ =
      (s * ‖Y‖ ^ 2 - ⟪Z, Y⟫_ℝ ^ 2) / s ^ ((3 : ℝ) / 2) := by
    rw [hpow_rel]; field_simp [hs_pos.ne', hs12_pos.ne']; ring
  have hs_le : s ≤ (1 + ‖Z‖) ^ 2 := by
    dsimp [s]
    nlinarith [norm_nonneg Z]
  have hs_ge : (1 + ‖Z‖) ^ 2 ≤ 2 * s := by
    dsimp [s]
    nlinarith [sq_nonneg (1 - ‖Z‖)]
  constructor
  · rw [one_mul, hpow1, hpow3, hcomb]
    have hnum : ‖Y‖ ^ 2 ≤ s * ‖Y‖ ^ 2 - ⟪Z, Y⟫_ℝ ^ 2 := by
      dsimp [s]; linarith
    have hden : s ^ ((3 : ℝ) / 2) ≤ (1 + ‖Z‖) ^ (3 : ℝ) := by
      have h1 := Real.rpow_le_rpow hs_pos.le hs_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have h2 : ((1 + ‖Z‖) ^ 2) ^ ((3 : ℝ) / 2) = (1 + ‖Z‖) ^ (3 : ℝ) := by
        rw [← Real.rpow_natCast (1 + ‖Z‖) 2, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      rwa [h2] at h1
    have h1 : (1 + ‖Z‖) ^ (-(3 : ℝ)) * ‖Y‖ ^ 2 = ‖Y‖ ^ 2 / (1 + ‖Z‖) ^ (3 : ℝ) := by
      rw [Real.rpow_neg (by positivity), inv_mul_eq_div]
    rw [h1]
    exact (div_le_div_of_nonneg_left (sq_nonneg ‖Y‖) hs32_pos hden).trans
      (div_le_div_of_nonneg_right hnum hs32_pos.le)
  · rw [hpow1, hpow3]
    have hneg : -(1 / s ^ ((3 : ℝ) / 2)) * ⟪Z, Y⟫_ℝ * ⟪Z, Y⟫_ℝ ≤ 0 := by
      have : 0 ≤ 1 / s ^ ((3 : ℝ) / 2) := by positivity
      nlinarith [sq_nonneg ⟪Z, Y⟫_ℝ]
    have hupper1 : 1 / s ^ ((1 : ℝ) / 2) * ‖Y‖ ^ 2 +
        -(1 / s ^ ((3 : ℝ) / 2)) * ⟪Z, Y⟫_ℝ * ⟪Z, Y⟫_ℝ ≤
        ‖Y‖ ^ 2 / s ^ ((1 : ℝ) / 2) := by
      linarith [show 1 / s ^ ((1 : ℝ) / 2) * ‖Y‖ ^ 2 = ‖Y‖ ^ 2 / s ^ ((1 : ℝ) / 2) by ring]
    have hden_ge : 1 + ‖Z‖ ≤ Real.sqrt 2 * s ^ ((1 : ℝ) / 2) := by
      have h1 : Real.sqrt ((1 + ‖Z‖) ^ 2) ≤ Real.sqrt (2 * s) := Real.sqrt_le_sqrt hs_ge
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num)] at h1
      rwa [Real.sqrt_eq_rpow s] at h1
    have hfrac : 1 / s ^ ((1 : ℝ) / 2) ≤ Real.sqrt 2 * (1 + ‖Z‖) ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_one, one_div, le_mul_inv_iff₀ (by positivity)]
      rw [inv_mul_le_iff₀ hs12_pos, mul_comm]
      exact hden_ge
    calc
      1 / s ^ ((1 : ℝ) / 2) * ‖Y‖ ^ 2 + -(1 / s ^ ((3 : ℝ) / 2)) * ⟪Z, Y⟫_ℝ * ⟪Z, Y⟫_ℝ
        ≤ ‖Y‖ ^ 2 / s ^ ((1 : ℝ) / 2) := hupper1
      _ = (1 / s ^ ((1 : ℝ) / 2)) * ‖Y‖ ^ 2 := by ring
      _ ≤ (Real.sqrt 2 * (1 + ‖Z‖) ^ (-(1 : ℝ))) * ‖Y‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
      _ = Real.sqrt 2 * (1 + ‖Z‖) ^ (-(1 : ℝ)) * ‖Y‖ ^ 2 := by ring

/-- Linear-drift counterexample density `F(Z) = √(1 + ‖Z‖²) - 2 Z_{(0, 0)}` on `ℝ^{2 × 1}`. -/
def linearDriftCounterexampleDensity (Z : EuclideanSpace ℝ (Fin 2 × Fin 1)) : ℝ :=
  Real.sqrt (1 + ‖Z‖ ^ 2) - 2 * Z (0, 0)

/-- Definitional expansion of `linearDriftCounterexampleDensity`. -/
theorem linearDriftCounterexampleDensity_def (Z : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    linearDriftCounterexampleDensity Z = Real.sqrt (1 + ‖Z‖ ^ 2) - 2 * Z (0, 0) :=
  rfl

/-- `linearDriftCounterexampleDensity` is `C²`, satisfies the gradient bound `‖∇F(Z)‖ ≤ 3` and
both `3`-elliptic Hessian bounds with `lam = 1`, `Lam = √2`, yet admits no lower linear growth
bound `a * ‖Z‖ - b ≤ F(Z)` with `a > 0` and `b ≥ 0`. -/
theorem not_exists_linear_growth_lower_of_linear_drift :
    ContDiff ℝ 2 linearDriftCounterexampleDensity ∧
      (∀ Z, ‖∇ linearDriftCounterexampleDensity Z‖ ≤ 3) ∧
      (∀ Z Y, (1 : ℝ) * (1 + ‖Z‖) ^ (-(3 : ℝ)) * ‖Y‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ linearDriftCounterexampleDensity) Z Y Y ∧
        fderiv ℝ (fderiv ℝ linearDriftCounterexampleDensity) Z Y Y ≤
          Real.sqrt 2 * (1 + ‖Z‖) ^ (-(1 : ℝ)) * ‖Y‖ ^ 2) ∧
      ¬ (∃ a > 0, ∃ b ≥ 0, ∀ Z, a * ‖Z‖ - b ≤ linearDriftCounterexampleDensity Z) := by
  let L : EuclideanSpace ℝ (Fin 2 × Fin 1) →L[ℝ] ℝ :=
    (2 : ℝ) • EuclideanSpace.proj (0, 0)
  have hsplit : linearDriftCounterexampleDensity =
      fun Z ↦ minimalSurfaceDensity Z - L Z := by
    ext Z
    simp [linearDriftCounterexampleDensity, minimalSurfaceDensity, L]
  have hcd : ContDiff ℝ 2 linearDriftCounterexampleDensity := by
    rw [hsplit]
    exact contDiff_minimalSurfaceDensity.sub L.contDiff
  have hgrad_eq : ∀ Z, ∇ linearDriftCounterexampleDensity Z =
      ∇ minimalSurfaceDensity Z - (2 : ℝ) • EuclideanSpace.single ((0, 0) : Fin 2 × Fin 1) 1 := by
    intro Z
    refine ext_inner_right ℝ fun Y ↦ ?_
    rw [inner_gradient_left, inner_sub_left, inner_gradient_left, inner_smul_left,
      EuclideanSpace.inner_single_left]
    have hf : HasFDerivAt linearDriftCounterexampleDensity
        (fderiv ℝ minimalSurfaceDensity Z - L) Z := by
      rw [hsplit]
      exact (contDiff_minimalSurfaceDensity.differentiable (by norm_num) Z).hasFDerivAt.sub
        L.hasFDerivAt
    rw [hf.fderiv]
    simp [L]
  have hgrad_bdd : ∀ Z, ‖∇ linearDriftCounterexampleDensity Z‖ ≤ 3 := fun Z ↦ by
    rw [hgrad_eq Z]
    have hnorm_e : ‖EuclideanSpace.single ((0, 0) : Fin 2 × Fin 1) (1 : ℝ)‖ = 1 :=
      EuclideanSpace.orthonormal_single.norm_eq_one (0, 0)
    have hnorm_L : ‖(2 : ℝ) • EuclideanSpace.single ((0, 0) : Fin 2 × Fin 1) (1 : ℝ)‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), hnorm_e, mul_one]
    calc
      ‖∇ minimalSurfaceDensity Z - (2 : ℝ) • EuclideanSpace.single ((0, 0) : Fin 2 × Fin 1) 1‖
        ≤ ‖∇ minimalSurfaceDensity Z‖ +
            ‖(2 : ℝ) • EuclideanSpace.single ((0, 0) : Fin 2 × Fin 1) 1‖ := norm_sub_le _ _
      _ ≤ 1 + 2 := add_le_add (norm_gradient_minimalSurfaceDensity_le Z) hnorm_L.le
      _ = 3 := by norm_num
  have hhess_eq : ∀ Z, fderiv ℝ (fderiv ℝ linearDriftCounterexampleDensity) Z =
      fderiv ℝ (fderiv ℝ minimalSurfaceDensity) Z := fun Z ↦ by
    have hf_fun : fderiv ℝ linearDriftCounterexampleDensity =
        fun x ↦ fderiv ℝ minimalSurfaceDensity x - L := by
      ext x Y
      have hf : HasFDerivAt linearDriftCounterexampleDensity
          (fderiv ℝ minimalSurfaceDensity x - L) x := by
        rw [hsplit]
        exact (contDiff_minimalSurfaceDensity.differentiable (by norm_num) x).hasFDerivAt.sub
          L.hasFDerivAt
      rw [hf.fderiv]
    rw [hf_fun]
    have hms1 : DifferentiableAt ℝ (fderiv ℝ (minimalSurfaceDensity (N := 1))) Z :=
      (contDiff_minimalSurfaceDensity.fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero Z
    exact (hms1.hasFDerivAt.sub_const L).fderiv
  have hhess : ∀ Z Y,
      (1 : ℝ) * (1 + ‖Z‖) ^ (-(3 : ℝ)) * ‖Y‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ linearDriftCounterexampleDensity) Z Y Y ∧
      fderiv ℝ (fderiv ℝ linearDriftCounterexampleDensity) Z Y Y ≤
        Real.sqrt 2 * (1 + ‖Z‖) ^ (-(1 : ℝ)) * ‖Y‖ ^ 2 := fun Z Y ↦ by
    rw [hhess_eq Z]
    exact hessian_bounds_minimalSurfaceDensity Z Y
  refine ⟨hcd, hgrad_bdd, hhess, ?_⟩
  rintro ⟨a, ha, b, hb, hbound⟩
  let t : ℝ := max (b + 2) 1
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let Z : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
    t • EuclideanSpace.single ((0, 0) : Fin 2 × Fin 1) (1 : ℝ)
  have hnorm_Z : ‖Z‖ = t := by
    have h1 : ‖EuclideanSpace.single ((0, 0) : Fin 2 × Fin 1) (1 : ℝ)‖ = 1 :=
      EuclideanSpace.orthonormal_single.norm_eq_one (0, 0)
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, h1, mul_one]
  have hcoord_Z : Z (0, 0) = t := by
    simp [Z]
  have hsqrt_le : Real.sqrt (1 + t ^ 2) ≤ 1 + t := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [ht_pos]
  have hle := hbound Z
  rw [linearDriftCounterexampleDensity_def, hnorm_Z, hcoord_Z] at hle
  have hneg : Real.sqrt (1 + t ^ 2) - 2 * t ≤ 1 - t := by linarith
  have ha_nn : 0 ≤ a * t := mul_nonneg ha.le ht_pos.le
  have ht_ge : b + 2 ≤ t := le_max_left _ _
  linarith

private noncomputable def evenProfileG (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, h |r|

private noncomputable def evenProfileG1 (h : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, h |r|

private noncomputable def evenProfileQ (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, h (u * r)

private lemma continuous_evenProfileG1 {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (evenProfileG1 h) := by
  have hφ₀ : Continuous (fun r : ℝ ↦ h |r|) := hh.comp continuous_abs
  refine continuous_iff_continuousAt.mpr fun s ↦ ?_
  have hd : HasDerivAt (evenProfileG1 h) (h |s|) s :=
    intervalIntegral.integral_hasDerivAt_right (hφ₀.intervalIntegrable 0 s)
      (hφ₀.stronglyMeasurableAtFilter volume (𝓝 s)) hφ₀.continuousAt
  exact hd.continuousAt

private lemma hasDerivAt_evenProfileG {h : ℝ → ℝ} (hh : Continuous h) (t : ℝ) :
    HasDerivAt (evenProfileG h) (evenProfileG1 h t) t := by
  have hg1 := continuous_evenProfileG1 hh
  exact intervalIntegral.integral_hasDerivAt_right (hg1.intervalIntegrable 0 t)
    (hg1.stronglyMeasurableAtFilter volume (𝓝 t)) hg1.continuousAt

private lemma mul_evenProfileQ_eq {h : ℝ → ℝ} (r : ℝ) (hr : 0 ≤ r) :
    r * evenProfileQ h r = ∫ s in (0 : ℝ)..r, h s := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [evenProfileQ]
  · have hsub := intervalIntegral.integral_comp_mul_right (a := (0 : ℝ)) (b := 1) h hr_pos.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at hsub
    change r * (∫ u in (0 : ℝ)..1, h (u * r)) = _
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]

private lemma mul_evenProfileQ_eq_G1 {h : ℝ → ℝ} (r : ℝ) (hr : 0 ≤ r) :
    r * evenProfileQ h r = evenProfileG1 h r := by
  rw [mul_evenProfileQ_eq r hr]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hr] at hs
  rw [abs_of_nonneg hs.1]

private lemma hasFDerivAt_norm_euclid_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {Z : V} (hZ : Z ≠ 0) :
    HasFDerivAt (fun x : V ↦ ‖x‖) ((‖Z‖⁻¹ : ℝ) • innerSL ℝ Z) Z := by
  have hpos : 0 < ‖Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hZ)
  have h1 := (Real.hasDerivAt_rpow_const (p := (1 : ℝ) / 2)
    (Or.inl hpos.ne')).comp_hasFDerivAt Z (hasFDerivAt_norm_sq_euclid Z)
  have heq : ((fun t : ℝ ↦ t ^ ((1 : ℝ) / 2)) ∘ fun x : V ↦ ‖x‖ ^ 2) = fun x : V ↦ ‖x‖ := by
    ext x
    simp only [Function.comp_apply]
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg x)]
  rw [heq] at h1
  refine h1.congr_fderiv ?_
  ext Y
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have hsq : (‖Z‖ ^ 2) ^ ((1 : ℝ) / 2 - 1) = ‖Z‖⁻¹ := by
    rw [show ((1 : ℝ) / 2 - 1 : ℝ) = -(1 : ℝ) / 2 by norm_num, neg_div,
      Real.rpow_neg hpos.le, ← Real.rpow_natCast ‖Z‖ 2,
      ← Real.rpow_mul (norm_nonneg Z)]
    norm_num
  rw [hsq]
  ring

private lemma hasFDerivAt_evenProfile {n N : ℕ} {h : ℝ → ℝ} (hh : Continuous h)
    (Z : EuclideanSpace ℝ (Fin n × Fin N)) :
    HasFDerivAt (fun W : EuclideanSpace ℝ (Fin n × Fin N) ↦ evenProfileG h ‖W‖)
      (evenProfileQ h ‖Z‖ • innerCLM (EuclideanSpace ℝ (Fin n × Fin N)) Z) Z := by
  let V := EuclideanSpace ℝ (Fin n × Fin N)
  have hq_cont : Continuous (evenProfileQ h) := by
    have hcont2 : Continuous (fun p : ℝ × ℝ ↦ h (p.2 * p.1)) :=
      hh.comp (continuous_snd.mul continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1
  rcases eq_or_ne Z 0 with rfl | hZ
  · have hzero : evenProfileQ h ‖(0 : V)‖ • innerCLM V 0 = 0 := by
      rw [map_zero (innerCLM V), smul_zero]
    rw [hzero, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, norm_zero]
    have hg0 : evenProfileG h 0 = 0 := by simp [evenProfileG]
    rw [hg0, Asymptotics.isLittleO_iff]
    intro c hc
    have hq_nhds : ∀ᶠ r in 𝓝 (0 : ℝ), |evenProfileQ h r| ≤ |evenProfileQ h 0| + 1 := by
      have hcont0 : ContinuousAt (evenProfileQ h) 0 := hq_cont.continuousAt
      exact hcont0.tendsto.eventually (Metric.closedBall_mem_nhds (evenProfileQ h 0) zero_lt_one)
        |>.mono fun r hr ↦ by
        rw [Real.dist_eq] at hr
        linarith [abs_sub_abs_le_abs_sub (evenProfileQ h r) (evenProfileQ h 0)]
    rw [Metric.eventually_nhds_iff] at hq_nhds
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hq_nhds
    let M : ℝ := |evenProfileQ h 0| + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min δ₀ (c / M)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hc hM_pos)
    filter_upwards [Metric.ball_mem_nhds (0 : V) hδ_pos] with Y hY
    rw [Metric.mem_ball, dist_zero_right] at hY
    have hg_est : |evenProfileG h ‖Y‖| ≤ M * ‖Y‖ ^ 2 := by
      have hdiff_g : ∀ t ∈ Icc (0 : ℝ) ‖Y‖,
          HasDerivWithinAt (evenProfileG h) (evenProfileG1 h t) (Icc 0 ‖Y‖) t :=
        fun t _ ↦ (hasDerivAt_evenProfileG hh t).hasDerivWithinAt
      have hbound_g1 : ∀ t ∈ Ico (0 : ℝ) ‖Y‖, ‖evenProfileG1 h t‖ ≤ M * ‖Y‖ := fun t ht ↦ by
        have ht_lt : dist t 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
          exact ht.2.trans (hY.trans_le (min_le_left _ _))
        have hqt := hδ₀ ht_lt
        rw [← mul_evenProfileQ_eq_G1 t ht.1, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1,
          mul_comm]
        exact mul_le_mul hqt ht.2.le ht.1 (by positivity)
      have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hdiff_g hbound_g1 ‖Y‖
        (right_mem_Icc.mpr (norm_nonneg Y))
      rw [hg0, sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
      simpa [sq, mul_comm, mul_left_comm, mul_assoc] using hmvt
    have hMY : M * ‖Y‖ ≤ c := by
      have h1 : ‖Y‖ ≤ c / M := hY.le.trans (min_le_right _ _)
      rwa [← le_div_iff₀' hM_pos]
    rw [Real.norm_eq_abs]
    simp only [sub_zero, zero_apply]
    calc
      |evenProfileG h ‖Y‖| ≤ M * ‖Y‖ ^ 2 := hg_est
      _ = (M * ‖Y‖) * ‖Y‖ := by ring
      _ ≤ c * ‖Y‖ := mul_le_mul_of_nonneg_right hMY (norm_nonneg Y)
  · have hnorm_f := hasFDerivAt_norm_euclid_ne_zero hZ
    have hg_f := (hasDerivAt_evenProfileG hh ‖Z‖).comp_hasFDerivAt Z hnorm_f
    refine hg_f.congr_fderiv ?_
    ext Y
    simp only [smul_apply, innerSL_apply_apply, innerCLM_apply, smul_eq_mul]
    change evenProfileG1 h ‖Z‖ * (‖Z‖⁻¹ * ⟪Z, Y⟫_ℝ) = _
    rw [← mul_evenProfileQ_eq_G1 ‖Z‖ (norm_nonneg Z)]
    have hZ_norm : ‖Z‖ ≠ 0 := norm_ne_zero_iff.mpr hZ
    field_simp [hZ_norm]

private lemma hasFDerivAt_fderiv_evenProfile {n N : ℕ} {h : ℝ → ℝ} (hh : Continuous h)
    (Z : EuclideanSpace ℝ (Fin n × Fin N)) :
    HasFDerivAt (fderiv ℝ (fun W : EuclideanSpace ℝ (Fin n × Fin N) ↦ evenProfileG h ‖W‖))
      (if Z = 0 then h 0 • innerCLM (EuclideanSpace ℝ (Fin n × Fin N))
       else evenProfileQ h ‖Z‖ • innerCLM (EuclideanSpace ℝ (Fin n × Fin N)) +
         (((h ‖Z‖ - evenProfileQ h ‖Z‖) / ‖Z‖ ^ 2) • innerSL ℝ Z).smulRight
           (innerCLM (EuclideanSpace ℝ (Fin n × Fin N)) Z)) Z := by
  let V := EuclideanSpace ℝ (Fin n × Fin N)
  have hF_fderiv_eq :
      fderiv ℝ (fun W : V ↦ evenProfileG h ‖W‖) = fun W ↦ evenProfileQ h ‖W‖ • innerCLM V W :=
    funext fun W ↦ (hasFDerivAt_evenProfile hh W).fderiv
  have hq_cont : Continuous (evenProfileQ h) := by
    have hcont2 : Continuous (fun p : ℝ × ℝ ↦ h (p.2 * p.1)) :=
      hh.comp (continuous_snd.mul continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1
  have hq_zero : evenProfileQ h 0 = h 0 := by simp [evenProfileQ]
  have hq_deriv_ne : ∀ r : ℝ, 0 < r →
      HasDerivAt (evenProfileQ h) ((h r - evenProfileQ h r) / r) r := by
    intro r hr
    have hφ₀ : Continuous (fun s : ℝ ↦ h |s|) := hh.comp continuous_abs
    have hg1_deriv : HasDerivAt (evenProfileG1 h) (h r) r := by
      have hd : HasDerivAt (evenProfileG1 h) (h |r|) r :=
        intervalIntegral.integral_hasDerivAt_right (hφ₀.intervalIntegrable 0 r)
          (hφ₀.stronglyMeasurableAtFilter volume (𝓝 r)) hφ₀.continuousAt
      simpa [abs_of_pos hr] using hd
    have hmul_deriv : HasDerivAt (fun s : ℝ ↦ s * evenProfileQ h s) (h r) r := by
      have hev : (fun s : ℝ ↦ s * evenProfileQ h s) =ᶠ[𝓝 r] evenProfileG1 h := by
        filter_upwards [Ioi_mem_nhds hr] with s hs
        exact mul_evenProfileQ_eq_G1 s hs.le
      exact hg1_deriv.congr_of_eventuallyEq hev
    have heq_q : evenProfileQ h =ᶠ[𝓝 r] fun s : ℝ ↦ s⁻¹ * (s * evenProfileQ h s) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      field_simp [hs.ne']
    have hinv : HasDerivAt (fun s : ℝ ↦ s⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr.ne'
    refine ((hinv.mul hmul_deriv).congr_of_eventuallyEq heq_q).congr_deriv ?_
    field_simp [hr.ne']
    ring
  rw [hF_fderiv_eq]
  split_ifs with hZ
  · subst hZ
    simp only [hasFDerivAt_iff_isLittleO_nhds_zero, zero_add, norm_zero, hq_zero,
      map_zero, smul_zero, sub_zero, smul_apply]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hcont_q : ContinuousAt (evenProfileQ h) 0 := hq_cont.continuousAt
    rw [Metric.continuousAt_iff] at hcont_q
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_q c hc
    filter_upwards [Metric.ball_mem_nhds (0 : V) hδ_pos] with Y hY
    rw [Metric.mem_ball, dist_zero_right] at hY
    have hdist : dist ‖Y‖ 0 < δ := by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg Y)] using hY
    have hqc : |evenProfileQ h ‖Y‖ - h 0| < c := by
      simpa [Real.dist_eq, hq_zero] using hδ hdist
    have hsub_clm : evenProfileQ h ‖Y‖ • innerCLM V Y - h 0 • innerCLM V Y =
        (evenProfileQ h ‖Y‖ - h 0) • innerCLM V Y := by
      ext W
      simp [innerCLM_apply]
      ring
    rw [hsub_clm, norm_smul, Real.norm_eq_abs]
    have hnorm_clm : ‖innerCLM V Y‖ ≤ ‖Y‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun W ↦ ?_
      simpa [innerCLM_apply] using abs_real_inner_le_norm Y W
    calc
      |evenProfileQ h ‖Y‖ - h 0| * ‖innerCLM V Y‖ ≤ c * ‖innerCLM V Y‖ :=
          mul_le_mul_of_nonneg_right hqc.le (norm_nonneg _)
      _ ≤ c * ‖Y‖ := mul_le_mul_of_nonneg_left hnorm_clm hc.le
  · have hr_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
    have hnorm_f := hasFDerivAt_norm_euclid_ne_zero hZ
    have hq_comp : HasFDerivAt (fun x : V ↦ evenProfileQ h ‖x‖)
        (((h ‖Z‖ - evenProfileQ h ‖Z‖) / ‖Z‖) • ((‖Z‖⁻¹ : ℝ) • innerSL ℝ Z)) Z :=
      (hq_deriv_ne ‖Z‖ hr_pos).comp_hasFDerivAt Z hnorm_f
    have hsmul := hq_comp.smul (innerCLM V).hasFDerivAt
    refine hsmul.congr_fderiv ?_
    ext Y W
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, innerCLM_apply, smul_eq_mul]
    change evenProfileQ h ‖Z‖ * ⟪Y, W⟫_ℝ +
        ((h ‖Z‖ - evenProfileQ h ‖Z‖) / ‖Z‖ * (‖Z‖⁻¹ * ⟪Z, Y⟫_ℝ)) * ⟪Z, W⟫_ℝ =
      evenProfileQ h ‖Z‖ * ⟪Y, W⟫_ℝ +
        ((h ‖Z‖ - evenProfileQ h ‖Z‖) / ‖Z‖ ^ 2 * ⟪Z, Y⟫_ℝ) * ⟪Z, W⟫_ℝ
    field_simp [hr_pos.ne']

private lemma continuous_hess_evenProfile {n N : ℕ} {h : ℝ → ℝ} (hh : Continuous h) :
    Continuous (fderiv ℝ (fderiv ℝ
      (fun W : EuclideanSpace ℝ (Fin n × Fin N) ↦ evenProfileG h ‖W‖))) := by
  let V := EuclideanSpace ℝ (Fin n × Fin N)
  have hq_cont : Continuous (evenProfileQ h) := by
    have hcont2 : Continuous (fun p : ℝ × ℝ ↦ h (p.2 * p.1)) :=
      hh.comp (continuous_snd.mul continuous_fst)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont2 0 1
  have hq_zero : evenProfileQ h 0 = h 0 := by simp [evenProfileQ]
  let H : V → V →L[ℝ] V →L[ℝ] ℝ := fun Z ↦
    if Z = 0 then h 0 • innerCLM V
    else evenProfileQ h ‖Z‖ • innerCLM V +
      (((h ‖Z‖ - evenProfileQ h ‖Z‖) / ‖Z‖ ^ 2) • innerSL ℝ Z).smulRight (innerCLM V Z)
  have hH_eq : fderiv ℝ (fderiv ℝ (fun W : V ↦ evenProfileG h ‖W‖)) = H :=
    funext fun Z ↦ (hasFDerivAt_fderiv_evenProfile hh Z).fderiv
  rw [hH_eq, continuous_iff_continuousAt]
  intro Z
  rcases eq_or_ne Z 0 with rfl | hZ
  · rw [Metric.continuousAt_iff (f := H) (a := (0 : V))]
    intro ε hε
    have hq_c : ContinuousAt (evenProfileQ h) 0 := hq_cont.continuousAt
    have hh_c : ContinuousAt h 0 := hh.continuousAt
    rw [Metric.continuousAt_iff] at hq_c hh_c
    obtain ⟨δ₁, hδ₁, hq_ball⟩ := hq_c (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, hh_ball⟩ := hh_c (ε / 4) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun Y hY ↦ ?_⟩
    rw [dist_zero_right] at hY
    have hH0 : H 0 = h 0 • innerCLM V := by simp [H]
    rw [hH0]
    rcases eq_or_ne Y 0 with rfl | hY0
    · simpa [hH0] using hε
    · have hHY : H Y = evenProfileQ h ‖Y‖ • innerCLM V +
          (((h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2) • innerSL ℝ Y).smulRight
            (innerCLM V Y) := by
        simp [H, hY0]
      rw [hHY, dist_eq_norm]
      have hsplit : (evenProfileQ h ‖Y‖ • innerCLM V +
          (((h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2) • innerSL ℝ Y).smulRight (innerCLM V Y)) -
          h 0 • innerCLM V =
          (evenProfileQ h ‖Y‖ - h 0) • innerCLM V +
          (((h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2) • innerSL ℝ Y).smulRight
            (innerCLM V Y) := by
        ext W₁ W₂
        simp [innerCLM_apply]
        ring
      rw [hsplit]
      have hd1 : dist ‖Y‖ 0 < δ₁ := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg Y)] using hY.trans_le (min_le_left _ _)
      have hd2 : dist ‖Y‖ 0 < δ₂ := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg Y)] using hY.trans_le (min_le_right _ _)
      have hq_err : |evenProfileQ h ‖Y‖ - h 0| < ε / 4 := by
        simpa [Real.dist_eq, hq_zero] using hq_ball hd1
      have hh_err : |h ‖Y‖ - h 0| < ε / 4 := by
        simpa [Real.dist_eq] using hh_ball hd2
      have hinner_norm : ‖innerCLM V‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun W₁ ↦ ?_
        rw [one_mul]
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg W₁) fun W₂ ↦ ?_
        simpa [innerCLM_apply] using abs_real_inner_le_norm W₁ W₂
      have hterm1 : ‖(evenProfileQ h ‖Y‖ - h 0) • innerCLM V‖ ≤ ε / 4 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_right (abs_nonneg _) hinner_norm).trans hq_err.le
      have hterm2 :
          ‖(((h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2) • innerSL ℝ Y).smulRight
            (innerCLM V Y)‖ ≤ 2 * (ε / 4) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W₁ ↦ ?_
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun W₂ ↦ ?_
        simp only [ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
          innerCLM_apply, smul_eq_mul, Real.norm_eq_abs]
        have hcs1 : |⟪Y, W₁⟫_ℝ| ≤ ‖Y‖ * ‖W₁‖ := abs_real_inner_le_norm Y W₁
        have hcs2 : |⟪Y, W₂⟫_ℝ| ≤ ‖Y‖ * ‖W₂‖ := abs_real_inner_le_norm Y W₂
        have hhq : |h ‖Y‖ - evenProfileQ h ‖Y‖| ≤ 2 * (ε / 4) := by
          have := abs_sub_le (h ‖Y‖) (h 0) (evenProfileQ h ‖Y‖)
          rw [abs_sub_comm (h 0) (evenProfileQ h ‖Y‖)] at this
          linarith
        have hY_pos : 0 < ‖Y‖ := norm_pos_iff.mpr hY0
        calc
          |((h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2 * ⟪Y, W₁⟫_ℝ) * ⟪Y, W₂⟫_ℝ|
            = (|h ‖Y‖ - evenProfileQ h ‖Y‖| / ‖Y‖ ^ 2) * |⟪Y, W₁⟫_ℝ| * |⟪Y, W₂⟫_ℝ| := by
                rw [abs_mul, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hY_pos)]
          _ ≤ (2 * (ε / 4) / ‖Y‖ ^ 2) * (‖Y‖ * ‖W₁‖) * (‖Y‖ * ‖W₂‖) := by gcongr
          _ = 2 * (ε / 4) * ‖W₁‖ * ‖W₂‖ := by field_simp [hY_pos.ne']
      calc
        ‖(evenProfileQ h ‖Y‖ - h 0) • innerCLM V +
            (((h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2) • innerSL ℝ Y).smulRight
              (innerCLM V Y)‖
          ≤ ‖(evenProfileQ h ‖Y‖ - h 0) • innerCLM V‖ +
            ‖(((h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2) • innerSL ℝ Y).smulRight
              (innerCLM V Y)‖ := norm_add_le _ _
        _ ≤ ε / 4 + 2 * (ε / 4) := add_le_add hterm1 hterm2
        _ < ε := by linarith
  · let H_ne : V → V →L[ℝ] V →L[ℝ] ℝ := fun Y ↦
      evenProfileQ h ‖Y‖ • innerCLM V +
        (((h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2) • innerSL ℝ Y).smulRight (innerCLM V Y)
    have hcont_ne : ContinuousAt H_ne Z := by
      have hnorm_c : ContinuousAt (fun Y : V ↦ ‖Y‖) Z := continuous_norm.continuousAt
      have hqY_c : ContinuousAt (fun Y : V ↦ evenProfileQ h ‖Y‖) Z :=
        hq_cont.continuousAt.comp hnorm_c
      have hhY_c : ContinuousAt (fun Y : V ↦ h ‖Y‖) Z := hh.continuousAt.comp hnorm_c
      have hnorm_sq_ne : ‖Z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hZ)
      have hcoef_c : ContinuousAt (fun Y : V ↦ (h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2) Z :=
        (hhY_c.sub hqY_c).div (hnorm_c.pow 2) hnorm_sq_ne
      have h1 : ContinuousAt (fun Y : V ↦ evenProfileQ h ‖Y‖ • innerCLM V) Z :=
        hqY_c.smul continuousAt_const
      have hL1 : ContinuousAt (fun Y : V ↦
          ((h ‖Y‖ - evenProfileQ h ‖Y‖) / ‖Y‖ ^ 2) • innerSL ℝ Y) Z :=
        hcoef_c.smul (innerSL ℝ).continuous.continuousAt
      have hL2 : ContinuousAt (fun Y : V ↦ innerCLM V Y) Z :=
        (innerCLM V).continuous.continuousAt
      have hsmulR : Continuous (fun p : (V →L[ℝ] ℝ) × (V →L[ℝ] ℝ) ↦ p.1.smulRight p.2) := by
        let B : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
          ContinuousLinearMap.smulRightL ℝ V (V →L[ℝ] ℝ)
        exact B.continuous₂
      exact h1.add (hsmulR.continuousAt.comp (hL1.prodMk hL2))
    have hev : H =ᶠ[𝓝 Z] H_ne := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hZ] with Y (hY : Y ≠ 0)
      simp [H, H_ne, hY]
    exact hcont_ne.congr_of_eventuallyEq hev

private lemma contDiff_comp_norm_of_even_profile {n N : ℕ} {h : ℝ → ℝ}
    (hh : Continuous h) :
    let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..s, h |r|
    let F : EuclideanSpace ℝ (Fin n × Fin N) → ℝ := fun Z ↦ g ‖Z‖
    ContDiff ℝ 2 F ∧
      (∀ Z : EuclideanSpace ℝ (Fin n × Fin N), ∇ F Z =
        (if Z = 0 then (0 : EuclideanSpace ℝ (Fin n × Fin N))
         else ((∫ r in (0 : ℝ)..‖Z‖, h r) / ‖Z‖) • Z)) ∧
      (∀ Z Y : EuclideanSpace ℝ (Fin n × Fin N), Z = 0 →
        fderiv ℝ (fderiv ℝ F) Z Y Y = h 0 * ‖Y‖ ^ 2) ∧
      (∀ Z Y : EuclideanSpace ℝ (Fin n × Fin N), Z ≠ 0 →
        min (h ‖Z‖) ((∫ r in (0 : ℝ)..‖Z‖, h r) / ‖Z‖) * ‖Y‖ ^ 2 ≤
          fderiv ℝ (fderiv ℝ F) Z Y Y ∧
        fderiv ℝ (fderiv ℝ F) Z Y Y ≤
          max (h ‖Z‖) ((∫ r in (0 : ℝ)..‖Z‖, h r) / ‖Z‖) * ‖Y‖ ^ 2) := by
  let V := EuclideanSpace ℝ (Fin n × Fin N)
  change ContDiff ℝ 2 (fun Z : V ↦ evenProfileG h ‖Z‖) ∧ _
  let F : V → ℝ := fun Z ↦ evenProfileG h ‖Z‖
  have hF_cd2 : ContDiff ℝ 2 F := by
    have h1 : ContDiff ℝ (1 : ℕ) (fderiv ℝ F) :=
      contDiff_one_iff_fderiv.mpr
        ⟨fun Z ↦ (hasFDerivAt_fderiv_evenProfile hh Z).differentiableAt,
         continuous_hess_evenProfile hh⟩
    exact contDiff_succ_iff_fderiv.mpr
      ⟨fun Z ↦ (hasFDerivAt_evenProfile hh Z).differentiableAt, by simp, h1⟩
  have hgrad_out : ∀ Z : V, ∇ F Z =
      (if Z = 0 then (0 : V) else ((∫ r in (0 : ℝ)..‖Z‖, h r) / ‖Z‖) • Z) := by
    intro Z
    split_ifs with hZ
    · subst hZ
      have hf0 : HasFDerivAt F (0 : V →L[ℝ] ℝ) 0 := by
        have h0 := hasFDerivAt_evenProfile hh (n := n) (N := N) 0
        have hinner0 : innerCLM V 0 = 0 := map_zero (innerCLM V)
        have hzero : evenProfileQ h ‖(0 : V)‖ • innerCLM V 0 = 0 := by
          rw [hinner0, smul_zero]
        exact h0.congr_fderiv hzero
      refine ext_inner_right ℝ fun Y ↦ ?_
      rw [inner_gradient_left, hf0.fderiv]
      simp
    · refine ext_inner_right ℝ fun Y ↦ ?_
      rw [inner_gradient_left, (hasFDerivAt_evenProfile hh Z).fderiv, smul_apply, smul_eq_mul,
        innerCLM_apply, inner_smul_left, conj_trivial]
      have hZ_norm : ‖Z‖ ≠ 0 := norm_ne_zero_iff.mpr hZ
      rw [← mul_evenProfileQ_eq ‖Z‖ (norm_nonneg Z)]
      field_simp [hZ_norm]
  have hhess0_out : ∀ Z Y : V, Z = 0 → fderiv ℝ (fderiv ℝ F) Z Y Y = h 0 * ‖Y‖ ^ 2 := by
    intro Z Y hZ
    subst hZ
    have hf0 : HasFDerivAt (fderiv ℝ F) (h 0 • innerCLM V) 0 := by
      have h' := hasFDerivAt_fderiv_evenProfile hh (n := n) (N := N) 0
      simpa only [↓reduceIte] using h'
    rw [hf0.fderiv]
    simp only [smul_apply, smul_eq_mul, innerCLM_apply, real_inner_self_eq_norm_sq]
  refine ⟨hF_cd2, hgrad_out, hhess0_out, ?_⟩
  intro Z Y hZ
  have hZ_fd : fderiv ℝ (fderiv ℝ F) Z =
      evenProfileQ h ‖Z‖ • innerCLM V +
        (((h ‖Z‖ - evenProfileQ h ‖Z‖) / ‖Z‖ ^ 2) • innerSL ℝ Z).smulRight
          (innerCLM V Z) := by
    have hfZ := hasFDerivAt_fderiv_evenProfile hh Z
    simp only [hZ, ↓reduceIte] at hfZ
    exact hfZ.fderiv
  change min (h ‖Z‖) ((∫ r in (0 : ℝ)..‖Z‖, h r) / ‖Z‖) * ‖Y‖ ^ 2 ≤
      fderiv ℝ (fderiv ℝ F) Z Y Y ∧
    fderiv ℝ (fderiv ℝ F) Z Y Y ≤
      max (h ‖Z‖) ((∫ r in (0 : ℝ)..‖Z‖, h r) / ‖Z‖) * ‖Y‖ ^ 2
  rw [hZ_fd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul]
  rw [innerCLM_apply, innerCLM_apply, real_inner_self_eq_norm_sq]
  have hZ_norm : ‖Z‖ ≠ 0 := norm_ne_zero_iff.mpr hZ
  have hq_eq : evenProfileQ h ‖Z‖ = (∫ r in (0 : ℝ)..‖Z‖, h r) / ‖Z‖ := by
    rw [← mul_evenProfileQ_eq ‖Z‖ (norm_nonneg Z)]
    field_simp [hZ_norm]
  rw [hq_eq]
  set a : ℝ := h ‖Z‖
  set b : ℝ := (∫ r in (0 : ℝ)..‖Z‖, h r) / ‖Z‖
  have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
  have hcs : ⟪Z, Y⟫_ℝ ^ 2 ≤ ‖Z‖ ^ 2 * ‖Y‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm Z Y
    nlinarith [sq_abs ⟪Z, Y⟫_ℝ, abs_nonneg ⟪Z, Y⟫_ℝ, norm_nonneg Z, norm_nonneg Y]
  set p : ℝ := ⟪Z, Y⟫_ℝ ^ 2 / ‖Z‖ ^ 2
  have hp_nn : 0 ≤ p := by dsimp [p]; positivity
  have hp_le : p ≤ ‖Y‖ ^ 2 := by
    dsimp [p]
    rwa [div_le_iff₀ (sq_pos_of_pos hZ_pos), mul_comm]
  have hperp_nn : 0 ≤ ‖Y‖ ^ 2 - p := sub_nonneg.mpr hp_le
  have hform : b * ‖Y‖ ^ 2 + (a - b) / ‖Z‖ ^ 2 * ⟪Z, Y⟫_ℝ * ⟪Z, Y⟫_ℝ =
      b * (‖Y‖ ^ 2 - p) + a * p := by
    dsimp [p]
    ring
  rw [hform]
  constructor
  · have h1 : min a b * (‖Y‖ ^ 2 - p) ≤ b * (‖Y‖ ^ 2 - p) :=
      mul_le_mul_of_nonneg_right (min_le_right a b) hperp_nn
    have h2 : min a b * p ≤ a * p :=
      mul_le_mul_of_nonneg_right (min_le_left a b) hp_nn
    linarith
  · have h1 : b * (‖Y‖ ^ 2 - p) ≤ max a b * (‖Y‖ ^ 2 - p) :=
      mul_le_mul_of_nonneg_right (le_max_right a b) hperp_nn
    have h2 : a * p ≤ max a b * p :=
      mul_le_mul_of_nonneg_right (le_max_left a b) hp_nn
    linarith

/-- First prescribed-`μ` double-integral model density
`F(Z) = ∫ s in 0..‖Z‖, ∫ r in 0..s, (1 + r)^{-μ}` on `ℝ^{2 × N}`. -/
def modelDensityOne {N : ℕ} (μ : ℝ) (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) : ℝ :=
  ∫ s in (0 : ℝ)..‖Z‖, ∫ r in (0 : ℝ)..s, (1 + r) ^ (-μ)

/-- Definitional expansion of `modelDensityOne`. -/
theorem modelDensityOne_def {N : ℕ} (μ : ℝ) (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) :
    modelDensityOne μ Z = ∫ s in (0 : ℝ)..‖Z‖, ∫ r in (0 : ℝ)..s, (1 + r) ^ (-μ) :=
  rfl

private lemma modelDensityOne_eq_even {N : ℕ} (μ : ℝ) (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) :
    modelDensityOne μ Z = ∫ s in (0 : ℝ)..‖Z‖, ∫ r in (0 : ℝ)..s, (1 + |r|) ^ (-μ) := by
  rw [modelDensityOne_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (norm_nonneg Z)] at hs
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hs.1] at hr
  rw [abs_of_nonneg hr.1]

/-- For `1 < μ`, `modelDensityOne μ` is `C²` on `ℝ^{2 × N}` and satisfies the gradient bound
`‖∇F(Z)‖ ≤ 1 / (μ - 1)` together with the two-sided `μ`-ellipticity bounds
`(1 + ‖Z‖)^{-μ} * ‖Y‖² ≤ D²F(Z)(Y, Y) ≤ (2 * max 1 (1 / (μ - 1))) * (1 + ‖Z‖)⁻¹ * ‖Y‖²`. -/
theorem modelDensityOne_properties {N : ℕ} {μ : ℝ} (hμ : 1 < μ) :
    ContDiff ℝ 2 (modelDensityOne (N := N) μ) ∧
      (∀ Z, ‖∇ (modelDensityOne (N := N) μ) Z‖ ≤ 1 / (μ - 1)) ∧
      (∀ Z Y, (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (modelDensityOne (N := N) μ)) Z Y Y ∧
        fderiv ℝ (fderiv ℝ (modelDensityOne (N := N) μ)) Z Y Y ≤
          (2 * max 1 (1 / (μ - 1))) * (1 + ‖Z‖) ^ (-(1 : ℝ)) * ‖Y‖ ^ 2) := by
  let h : ℝ → ℝ := fun r ↦ (1 + max r 0) ^ (-μ)
  have hh_cont : Continuous h := by
    refine Continuous.rpow_const (continuous_const.add (continuous_id.max continuous_const)) ?_
    intro r
    left
    have : 0 ≤ max r 0 := le_max_right r 0
    linarith
  have hh_eq : ∀ r : ℝ, 0 ≤ r → h r = (1 + r) ^ (-μ) := fun r hr ↦ by
    simp [h, max_eq_left hr]
  have hmod_eq : modelDensityOne (N := N) μ =
      fun Z ↦ ∫ s in (0 : ℝ)..‖Z‖, ∫ r in (0 : ℝ)..s, h |r| := by
    ext Z
    rw [modelDensityOne_eq_even]
    refine intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun r _ ↦ ?_
    exact (hh_eq |r| (abs_nonneg r)).symm
  obtain ⟨hcd, hgrad, hhess0, hhess_ne⟩ :=
    contDiff_comp_norm_of_even_profile (n := 2) (N := N) hh_cont
  rw [← hmod_eq] at hcd hgrad hhess0 hhess_ne
  have hint_eval : ∀ r : ℝ, 0 ≤ r →
      ∫ t in (0 : ℝ)..r, h t = (1 - (1 + r) ^ (1 - μ)) / (μ - 1) := by
    intro r hr
    have heq : ∫ t in (0 : ℝ)..r, h t = ∫ t in (0 : ℝ)..r, (1 + t) ^ (-μ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hr] at ht
        exact hh_eq t ht.1
    rw [heq]
    let p : ℝ → ℝ := fun t ↦ -(1 + t) ^ (1 - μ) / (μ - 1)
    have hp_deriv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt p ((1 + t) ^ (-μ)) t := by
      intro t ht
      rw [uIcc_of_le hr] at ht
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - μ) (Or.inl hpos.ne')).comp t
        ((hasDerivAt_id' t).const_add 1)).neg.div_const (μ - 1)
      refine h1.congr_deriv ?_
      have hμ_ne : μ - 1 ≠ 0 := (sub_pos.mpr hμ).ne'
      rw [show (1 - μ - 1 : ℝ) = -μ by ring, mul_one]
      field_simp [hμ_ne]
      ring
    have hcont_r : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ (-μ)) (uIcc 0 r) := by
      rw [uIcc_of_le hr]
      refine ContinuousOn.rpow_const (continuousOn_const.add continuousOn_id) ?_
      intro t ht; left; linarith [ht.1]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hp_deriv hcont_r.intervalIntegrable
    rw [hftc]
    dsimp [p]
    rw [add_zero, Real.one_rpow]
    ring
  have hint_lt : ∀ r : ℝ, 0 < r → ∫ t in (0 : ℝ)..r, h t < 1 / (μ - 1) := by
    intro r hr
    rw [hint_eval r hr.le]
    have hpow_pos : 0 < (1 + r) ^ (1 - μ) := Real.rpow_pos_of_pos (by linarith) _
    exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hμ)
  have hint_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ ∫ t in (0 : ℝ)..r, h t := fun r hr ↦ by
    rw [hint_eval r hr]
    have hpow_le : (1 + r) ^ (1 - μ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
    exact div_nonneg (by linarith) (sub_pos.mpr hμ).le
  refine ⟨hcd, ?_, ?_⟩
  · intro Z
    rw [hgrad Z]
    split_ifs with hZ
    · simp only [norm_zero]
      exact div_nonneg zero_le_one (sub_pos.mpr hμ).le
    · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hint_nn ‖Z‖ hZ_pos.le) hZ_pos.le),
        div_mul_cancel₀ _ hZ_pos.ne']
      exact (hint_lt ‖Z‖ hZ_pos).le
  · intro Z Y
    rcases eq_or_ne Z 0 with rfl | hZ
    · rw [hhess0 0 Y rfl, hh_eq 0 le_rfl]
      simp only [norm_zero, add_zero, Real.one_rpow, one_mul, Real.rpow_neg_one, inv_one, mul_one]
      have hmax : (1 : ℝ) ≤ 2 * max 1 (1 / (μ - 1)) := by
        have := le_max_left (1 : ℝ) (1 / (μ - 1))
        linarith
      simpa using (⟨le_rfl, mul_le_mul_of_nonneg_right hmax (sq_nonneg ‖Y‖)⟩ :
        1 * ‖Y‖ ^ 2 ≤ 1 * ‖Y‖ ^ 2 ∧ 1 * ‖Y‖ ^ 2 ≤ (2 * max 1 (1 / (μ - 1))) * ‖Y‖ ^ 2)
    · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
      obtain ⟨hlo, hhi⟩ := hhess_ne Z Y hZ
      have hhZ : h ‖Z‖ = (1 + ‖Z‖) ^ (-μ) := hh_eq ‖Z‖ hZ_pos.le
      have hint_ge_h : h ‖Z‖ ≤ (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ := by
        rw [le_div_iff₀ hZ_pos]
        have hmono : ∀ t ∈ Icc (0 : ℝ) ‖Z‖, h ‖Z‖ ≤ h t := fun t ht ↦ by
          rw [hh_eq t ht.1, hhZ]
          exact Real.rpow_le_rpow_of_nonpos (by linarith [ht.1]) (by linarith [ht.2]) (by linarith)
        have hcont_h : IntervalIntegrable h volume 0 ‖Z‖ := hh_cont.intervalIntegrable 0 ‖Z‖
        have hm := intervalIntegral.integral_mono_on hZ_pos.le
          (intervalIntegrable_const (μ := volume)) hcont_h hmono
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
      have hmin_eq : min (h ‖Z‖) ((∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖) = h ‖Z‖ :=
        min_eq_left hint_ge_h
      have hmax_eq : max (h ‖Z‖) ((∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖) =
          (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ :=
        max_eq_right hint_ge_h
      have hup_bound : (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ ≤
          (2 * max 1 (1 / (μ - 1))) * (1 + ‖Z‖) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_one, ← div_eq_mul_inv]
        rcases le_or_gt ‖Z‖ 1 with hZ1 | hZ1
        · have hle1 : (∫ t in (0 : ℝ)..‖Z‖, h t) ≤ ‖Z‖ := by
            have h1 : ∀ t ∈ Icc (0 : ℝ) ‖Z‖, h t ≤ 1 := fun t ht ↦ by
              rw [hh_eq t ht.1]
              exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by linarith)
            have hm := intervalIntegral.integral_mono_on hZ_pos.le
              (hh_cont.intervalIntegrable 0 ‖Z‖) (intervalIntegrable_const (μ := volume)) h1
            simpa using hm
          have hdiv1 : (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ ≤ 1 := (div_le_one hZ_pos).mpr hle1
          have hden_le : 1 + ‖Z‖ ≤ 2 * max 1 (1 / (μ - 1)) := by
            have := le_max_left (1 : ℝ) (1 / (μ - 1))
            linarith
          exact hdiv1.trans ((one_le_div (by positivity : 0 < 1 + ‖Z‖)).mpr hden_le)
        · have hlt := (hint_lt ‖Z‖ hZ_pos).le
          have hdiv1 : (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ ≤ (1 / (μ - 1)) / ‖Z‖ :=
            div_le_div_of_nonneg_right hlt hZ_pos.le
          have h1Z : 1 + ‖Z‖ ≤ 2 * ‖Z‖ := by linarith
          have h2 : (1 / (μ - 1)) / ‖Z‖ ≤ (2 * (1 / (μ - 1))) / (1 + ‖Z‖) := by
            rw [div_le_div_iff₀ hZ_pos (by positivity)]
            have hinv_nn : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (sub_pos.mpr hμ).le
            nlinarith
          have h3 : (2 * (1 / (μ - 1))) / (1 + ‖Z‖) ≤
              (2 * max 1 (1 / (μ - 1))) / (1 + ‖Z‖) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two
          exact hdiv1.trans (h2.trans h3)
      rw [hmin_eq, hhZ] at hlo
      rw [hmax_eq] at hhi
      exact ⟨hlo, hhi.trans (mul_le_mul_of_nonneg_right hup_bound (sq_nonneg _))⟩

/-- Second prescribed-`μ` double-integral model density
`F(Z) = ∫ s in 0..‖Z‖, ∫ r in 0..s, (1 + r²)^{-μ / 2}` on `ℝ^{2 × N}`. -/
def modelDensityTwo {N : ℕ} (μ : ℝ) (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) : ℝ :=
  ∫ s in (0 : ℝ)..‖Z‖, ∫ r in (0 : ℝ)..s, (1 + r ^ 2) ^ (-μ / 2)

/-- Definitional expansion of `modelDensityTwo`. -/
theorem modelDensityTwo_def {N : ℕ} (μ : ℝ) (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) :
    modelDensityTwo μ Z = ∫ s in (0 : ℝ)..‖Z‖, ∫ r in (0 : ℝ)..s, (1 + r ^ 2) ^ (-μ / 2) :=
  rfl

private lemma modelDensityTwo_eq_even {N : ℕ} (μ : ℝ) (Z : EuclideanSpace ℝ (Fin 2 × Fin N)) :
    modelDensityTwo μ Z = ∫ s in (0 : ℝ)..‖Z‖, ∫ r in (0 : ℝ)..s, (1 + |r| ^ 2) ^ (-μ / 2) := by
  rw [modelDensityTwo_def]
  simp_rw [sq_abs]

/-- For `1 < μ`, `modelDensityTwo μ` is `C²` on `ℝ^{2 × N}`, has bounded gradient
`‖∇F(Z)‖ ≤ 1 + 1 / (μ - 1)` (in fact `‖∇F(Z)‖ ≤ ∫_0^∞ (1 + r²)^{-μ / 2} dr`), and satisfies the
two-sided `μ`-ellipticity bounds
`(1 + ‖Z‖)^{-μ} * ‖Y‖² ≤ D²F(Z)(Y, Y) ≤ (2 * (1 + 1 / (μ - 1))) * (1 + ‖Z‖)⁻¹ * ‖Y‖²`. -/
theorem modelDensityTwo_properties {N : ℕ} {μ : ℝ} (hμ : 1 < μ) :
    ContDiff ℝ 2 (modelDensityTwo (N := N) μ) ∧
      (∀ Z, ‖∇ (modelDensityTwo (N := N) μ) Z‖ ≤ 1 + 1 / (μ - 1)) ∧
      (∀ Z Y, (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤
        fderiv ℝ (fderiv ℝ (modelDensityTwo (N := N) μ)) Z Y Y ∧
        fderiv ℝ (fderiv ℝ (modelDensityTwo (N := N) μ)) Z Y Y ≤
          (2 * (1 + 1 / (μ - 1))) * (1 + ‖Z‖) ^ (-(1 : ℝ)) * ‖Y‖ ^ 2) := by
  let h : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-μ / 2)
  have hh_cont : Continuous h := by
    refine Continuous.rpow_const (continuous_const.add (continuous_pow 2)) ?_
    intro r; left; positivity
  have hmod_eq : modelDensityTwo (N := N) μ =
      fun Z ↦ ∫ s in (0 : ℝ)..‖Z‖, ∫ r in (0 : ℝ)..s, h |r| := by
    ext Z
    rw [modelDensityTwo_eq_even]
  obtain ⟨hcd, hgrad, hhess0, hhess_ne⟩ :=
    contDiff_comp_norm_of_even_profile (n := 2) (N := N) hh_cont
  rw [← hmod_eq] at hcd hgrad hhess0 hhess_ne
  have hh_le_one : ∀ r : ℝ, h r ≤ 1 := fun r ↦
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg r]) (by linarith)
  have hh_le_pow : ∀ r : ℝ, 1 ≤ r → h r ≤ r ^ (-μ) := fun r hr ↦ by
    have h1r : r ^ 2 ≤ 1 + r ^ 2 := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hr))
      h1r (by linarith : -μ / 2 ≤ 0)
    have hsq : (r ^ 2) ^ (-μ / 2) = r ^ (-μ) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    rwa [hsq] at hpow
  have hint_nn : ∀ r : ℝ, 0 ≤ r → 0 ≤ ∫ t in (0 : ℝ)..r, h t := fun r hr ↦
    intervalIntegral.integral_nonneg hr fun t _ ↦ Real.rpow_nonneg (by positivity) _
  have hint_bdd : ∀ r : ℝ, 0 ≤ r → ∫ t in (0 : ℝ)..r, h t ≤ 1 + 1 / (μ - 1) := by
    intro r hr
    rcases le_or_gt r 1 with hr1 | hr1
    · have hm := intervalIntegral.integral_mono_on hr
        (hh_cont.intervalIntegrable 0 r) (intervalIntegrable_const (μ := volume))
        fun t _ ↦ hh_le_one t
      have hc : ∫ _ in (0 : ℝ)..r, (1 : ℝ) = r := by simp
      rw [hc] at hm
      have hpos : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (sub_pos.mpr hμ).le
      linarith
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (a := (0 : ℝ)) (b := 1) (c := r)
        (hh_cont.intervalIntegrable (μ := volume) 0 1)
        (hh_cont.intervalIntegrable (μ := volume) 1 r)
      have hm1 := intervalIntegral.integral_mono_on zero_le_one
        (hh_cont.intervalIntegrable 0 1) (intervalIntegrable_const (μ := volume))
        fun t _ ↦ hh_le_one t
      have hc1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) = 1 := by simp
      rw [hc1] at hm1
      have hcont_pow : ContinuousOn (fun t : ℝ ↦ t ^ (-μ)) (uIcc 1 r) := by
        rw [uIcc_of_le hr1.le]
        refine ContinuousOn.rpow_const continuousOn_id ?_
        intro t ht; left; linarith [ht.1]
      have hm2 := intervalIntegral.integral_mono_on hr1.le
        (hh_cont.intervalIntegrable (μ := volume) 1 r)
        (hcont_pow.intervalIntegrable (μ := volume))
        fun t ht ↦ hh_le_pow t ht.1
      have hpow_eval : ∫ t in (1 : ℝ)..r, t ^ (-μ) = (1 - r ^ (1 - μ)) / (μ - 1) := by
        let p : ℝ → ℝ := fun t ↦ -t ^ (1 - μ) / (μ - 1)
        have hp_deriv : ∀ t ∈ uIcc (1 : ℝ) r, HasDerivAt p (t ^ (-μ)) t := by
          intro t ht
          rw [uIcc_of_le hr1.le] at ht
          have hpos : 0 < t := by linarith [ht.1]
          have h1 := ((Real.hasDerivAt_rpow_const (p := 1 - μ) (Or.inl hpos.ne')).neg).div_const
            (μ - 1)
          refine h1.congr_deriv ?_
          have hμ_ne : μ - 1 ≠ 0 := (sub_pos.mpr hμ).ne'
          rw [show (1 - μ - 1 : ℝ) = -μ by ring]
          field_simp [hμ_ne]
          ring
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hp_deriv
          hcont_pow.intervalIntegrable
        rw [hftc]
        dsimp [p]
        rw [Real.one_rpow]
        ring
      have hpow_lt : (1 - r ^ (1 - μ)) / (μ - 1) ≤ 1 / (μ - 1) := by
        have hpos : 0 < r ^ (1 - μ) := Real.rpow_pos_of_pos (by linarith) _
        exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hμ).le
      linarith
  have hh_low : ∀ r : ℝ, 0 ≤ r → (1 + r) ^ (-μ) ≤ h r := fun r hr ↦ by
    have hsq : 1 + r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith : -μ / 2 ≤ 0)
    have h2 : ((1 + r) ^ 2) ^ (-μ / 2) = (1 + r) ^ (-μ) := by
      rw [← Real.rpow_natCast (1 + r) 2, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rwa [h2] at h1
  refine ⟨hcd, ?_, ?_⟩
  · intro Z
    rw [hgrad Z]
    split_ifs with hZ
    · simp only [norm_zero]
      exact add_nonneg zero_le_one (div_nonneg zero_le_one (sub_pos.mpr hμ).le)
    · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hint_nn ‖Z‖ hZ_pos.le) hZ_pos.le),
        div_mul_cancel₀ _ hZ_pos.ne']
      exact hint_bdd ‖Z‖ hZ_pos.le
  · intro Z Y
    rcases eq_or_ne Z 0 with rfl | hZ
    · rw [hhess0 0 Y rfl]
      have h0 : h 0 = 1 := by simp [h]
      rw [h0]
      simp only [norm_zero, add_zero, Real.one_rpow, one_mul, Real.rpow_neg_one, inv_one, mul_one]
      have hc : (1 : ℝ) ≤ 2 * (1 + 1 / (μ - 1)) := by
        have : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (sub_pos.mpr hμ).le
        linarith
      simpa using (⟨le_rfl, mul_le_mul_of_nonneg_right hc (sq_nonneg ‖Y‖)⟩ :
        1 * ‖Y‖ ^ 2 ≤ 1 * ‖Y‖ ^ 2 ∧ 1 * ‖Y‖ ^ 2 ≤ (2 * (1 + 1 / (μ - 1))) * ‖Y‖ ^ 2)
    · have hZ_pos : 0 < ‖Z‖ := norm_pos_iff.mpr hZ
      obtain ⟨hlo, hhi⟩ := hhess_ne Z Y hZ
      have hint_ge_h : h ‖Z‖ ≤ (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ := by
        rw [le_div_iff₀ hZ_pos]
        have hmono : ∀ t ∈ Icc (0 : ℝ) ‖Z‖, h ‖Z‖ ≤ h t := fun t ht ↦ by
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith : -μ / 2 ≤ 0)
          nlinarith [ht.1, ht.2]
        have hm := intervalIntegral.integral_mono_on hZ_pos.le
          (intervalIntegrable_const (μ := volume)) (hh_cont.intervalIntegrable 0 ‖Z‖) hmono
        simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hm
      have hmin_eq : min (h ‖Z‖) ((∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖) = h ‖Z‖ :=
        min_eq_left hint_ge_h
      have hmax_eq : max (h ‖Z‖) ((∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖) =
          (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ :=
        max_eq_right hint_ge_h
      have hup_bound : (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ ≤
          (2 * (1 + 1 / (μ - 1))) * (1 + ‖Z‖) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_one, ← div_eq_mul_inv]
        rcases le_or_gt ‖Z‖ 1 with hZ1 | hZ1
        · have hle1 : (∫ t in (0 : ℝ)..‖Z‖, h t) ≤ ‖Z‖ := by
            have hm := intervalIntegral.integral_mono_on hZ_pos.le
              (hh_cont.intervalIntegrable 0 ‖Z‖) (intervalIntegrable_const (μ := volume))
              fun t _ ↦ hh_le_one t
            simpa using hm
          have hdiv1 : (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ ≤ 1 := (div_le_one hZ_pos).mpr hle1
          have hden_le : 1 + ‖Z‖ ≤ 2 * (1 + 1 / (μ - 1)) := by
            have : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (sub_pos.mpr hμ).le
            linarith
          exact hdiv1.trans ((one_le_div (by positivity : 0 < 1 + ‖Z‖)).mpr hden_le)
        · have hdiv1 : (∫ t in (0 : ℝ)..‖Z‖, h t) / ‖Z‖ ≤ (1 + 1 / (μ - 1)) / ‖Z‖ :=
            div_le_div_of_nonneg_right (hint_bdd ‖Z‖ hZ_pos.le) hZ_pos.le
          have h1Z : 1 + ‖Z‖ ≤ 2 * ‖Z‖ := by linarith
          have h2 : (1 + 1 / (μ - 1)) / ‖Z‖ ≤ (2 * (1 + 1 / (μ - 1))) / (1 + ‖Z‖) := by
            rw [div_le_div_iff₀ hZ_pos (by positivity)]
            have hinv_nn : 0 ≤ 1 + 1 / (μ - 1) := by
              have : 0 ≤ 1 / (μ - 1) := div_nonneg zero_le_one (sub_pos.mpr hμ).le
              linarith
            nlinarith
          exact hdiv1.trans h2
      rw [hmin_eq] at hlo
      rw [hmax_eq] at hhi
      exact ⟨(mul_le_mul_of_nonneg_right (hh_low ‖Z‖ hZ_pos.le) (sq_nonneg _)).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right hup_bound (sq_nonneg _))⟩

end Papers.arxiv_2101_00623




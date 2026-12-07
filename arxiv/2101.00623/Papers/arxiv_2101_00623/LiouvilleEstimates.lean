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

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2101_00623.MuEllipticModels
public import Papers.arxiv_2101_00623.MuEllipticSystem

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Gradient

/-!
# Quantitative Caccioppoli and Annular Flux Estimates for μ-Elliptic Systems

This module formalizes the second-variation quadratic density, smooth planar bump cutoffs, and
quantitative Caccioppoli and annular shifted-flux estimates for entire solutions `u : ℝ² → ℝ^N` of
two-dimensional degenerate `μ`-elliptic Euler–Lagrange systems `div [∇F(∇u)] = 0` of linear growth
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2101_00623.secondVariationDensity`,
  `Papers.arxiv_2101_00623.weighted_hessianMatSq_le_secondVariationDensity`,
  `Papers.arxiv_2101_00623.secondVariationDensity_nonneg`,
  `Papers.arxiv_2101_00623.continuous_secondVariationDensity`: second-variation quadratic density
  `∑_{α=1}^2 D²F(∇u(x))(∇(∂_α u)(x), ∇(∂_α u)(x))` and its pointwise bounds.
* `Papers.arxiv_2101_00623.rpow_neg_two_eq_inv_sq`,
  `Papers.arxiv_2101_00623.volume_unitBall_fin2_toReal_pos`,
  `Papers.arxiv_2101_00623.secondVariation_cutoff_key_estimate`,
  `Papers.arxiv_2101_00623.exists_caccioppoli_secondVariation_ball`,
  `Papers.arxiv_2101_00623.exists_caccioppoli_weighted_hessian_ball`,
  `Papers.arxiv_2101_00623.exists_caccioppoli_eps_annulus_bound`,
  `Papers.arxiv_2101_00623.exists_annular_inner_grad_sub_le_sup`: planar ball scaling,
  quantitative Caccioppoli, and annular shifted-flux estimates on planar balls and dyadic annuli.

## Source correspondence

Read against `arXiv:2101.00623v2` (`Liouville_linear_extended.tex`): Section 2, Eqs. (2.3)–(2.8);
Section 3, Eqs. (3.1)–(3.3).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2101_00623

/-! ### 1. Second-Variation Quadratic Density & Symmetric Bilinear Cauchy–Schwarz -/

/-- Second-variation quadratic density
`∑_{α=1}^2 D²F(∇u(x))(∇(∂_α u)(x), ∇(∂_α u)(x))` of an energy density `F : ℝ^{2 × N} → ℝ`
along a map `u : ℝ² → ℝ^N`. -/
@[expose] def secondVariationDensity {N : ℕ} (F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (gradMat u x)
    (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
    (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)

/-- Definitional expansion of `secondVariationDensity`. -/
theorem secondVariationDensity_def {N : ℕ} (F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) :
    secondVariationDensity F u x =
      ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (gradMat u x)
        (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
        (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x) :=
  rfl

/-- Under the `μ`-elliptic lower bound `lam * (1 + ‖Z‖)^{-μ} * ‖Y‖² ≤ D²F(Z)(Y, Y)`, the weighted
Frobenius Hessian `lam * (1 + ‖∇u(x)‖)^{-μ} * |∇²u(x)|²` is bounded above by
`secondVariationDensity F u x`. -/
theorem weighted_hessianMatSq_le_secondVariationDensity {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ} {lam μ : ℝ}
    (hlow : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) :
    lam * (1 + ‖gradMat u x‖) ^ (-μ) * hessianMatSq u x ≤ secondVariationDensity F u x := by
  rw [hessianMatSq_def, Finset.mul_sum, secondVariationDensity_def]
  exact Finset.sum_le_sum fun α _ ↦ hlow (gradMat u x) _

/-- Pointwise nonnegativity of `secondVariationDensity` under the `μ`-elliptic lower bound with
`0 ≤ lam`. -/
theorem secondVariationDensity_nonneg {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ} {lam μ : ℝ} (hlam : 0 ≤ lam)
    (hlow : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ secondVariationDensity F u x := by
  have hw : 0 ≤ lam * (1 + ‖gradMat u x‖) ^ (-μ) * hessianMatSq u x :=
    mul_nonneg (mul_nonneg hlam (Real.rpow_nonneg (by positivity) _)) (hessianMatSq_nonneg u x)
  exact hw.trans (weighted_hessianMatSq_le_secondVariationDensity hlow u x)

private lemma continuous_gradMat_c1 {n N : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N)} (hv : ContDiff ℝ 1 v) :
    Continuous (gradMat v) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  have hc_pi :
      Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ fun p : Fin n × Fin N ↦ gradMat v y p) :=
    continuous_pi fun p ↦ (EuclideanSpace.proj p.2).continuous.comp
      ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp hc_pi.continuousAt

/-- For `C²` data `F` and `u`, `secondVariationDensity F u` is continuous on `ℝ²`. -/
theorem continuous_secondVariationDensity {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hF : ContDiff ℝ 2 F) (hu : ContDiff ℝ 2 u) :
    Continuous (secondVariationDensity F u) := by
  have hF2_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hgu_cont : Continuous (gradMat u) := (contDiff_gradMat hu).continuous
  have hH_cont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ F) (gradMat u x)) :=
    hF2_cont.comp hgu_cont
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hdir_cont : ∀ α : Fin 2,
      Continuous (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1))) :=
    fun α ↦ continuous_gradMat_c1 (hu1.clm_apply contDiff_const)
  rw [funext (secondVariationDensity_def F u)]
  fun_prop

/-- Cauchy–Schwarz inequality for the symmetric positive-semidefinite Hessian bilinear form
`D²F(Z)` of a `C²` function `F`: `|D²F(Z)(X, Y)|² ≤ D²F(Z)(X, X) * D²F(Z)(Y, Y)`. -/
private lemma sq_hessian_bilinear_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (Z : V)
    (hpsd : ∀ W : V, 0 ≤ fderiv ℝ (fderiv ℝ F) Z W W) (X Y : V) :
    (fderiv ℝ (fderiv ℝ F) Z X Y) ^ 2 ≤
      fderiv ℝ (fderiv ℝ F) Z X X * fderiv ℝ (fderiv ℝ F) Z Y Y := by
  set B : V →L[ℝ] V →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ F) Z
  have hsymm : ∀ U W : V, B U W = B W U :=
    fun U W ↦ (hF.contDiffAt (x := Z)).isSymmSndFDerivAt (by simp) |>.eq U W
  have hquad : ∀ t : ℝ, 0 ≤ B X X + 2 * B X Y * t + B Y Y * t ^ 2 := fun t ↦ by
    have h0 := hpsd (X + t • Y)
    have hexp : B (X + t • Y) (X + t • Y) = B X X + 2 * B X Y * t + B Y Y * t ^ 2 := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      rw [hsymm Y X]
      ring
    rwa [hexp] at h0
  rcases eq_or_lt_of_le (hpsd Y) with hBY0 | hBY_pos
  · have hBY : B Y Y = 0 := hBY0.symm
    have hBXY : B X Y = 0 := by
      by_contra hne
      let t : ℝ := -(B X X + 1) / (2 * B X Y)
      have ht := hquad t
      rw [hBY, zero_mul, add_zero] at ht
      have hcalc : 2 * B X Y * t = -(B X X + 1) := by
        dsimp [t]
        field_simp [hne]
      linarith
    simp [hBY, hBXY]
  · let t : ℝ := -B X Y / B Y Y
    have ht := hquad t
    have hmul := mul_le_mul_of_nonneg_left ht hBY_pos.le
    rw [mul_zero] at hmul
    have hid : B Y Y * (B X X + 2 * B X Y * t + B Y Y * t ^ 2) =
        B X X * B Y Y - (B X Y) ^ 2 := by
      dsimp [t]
      field_simp [hBY_pos.ne']
      ring
    linarith

private lemma sq_mul_one_add_inv_le_self {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 * (1 + t) ^ (-(1 : ℝ)) ≤ t := by
  have hpos : 0 < 1 + t := by linarith
  rw [Real.rpow_neg hpos.le, Real.rpow_one, ← div_eq_mul_inv, div_le_iff₀ hpos]
  nlinarith

/-! ### 2. Rescaled Smooth Bump Cutoffs & Planar Ball Volume Scaling -/

/-- Canonical smooth radial cutoff bump function equal to `1` on `closedBall 0 1` and supported in
`ball 0 2` on `ℝ²`. -/
def unitBallCutoff : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

/-- Nonnegativity of `unitBallCutoff`. -/
theorem unitBallCutoff_nonneg (y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ unitBallCutoff y :=
  unitBallCutoff.nonneg

/-- Upper bound `unitBallCutoff y ≤ 1`. -/
theorem unitBallCutoff_le_one (y : EuclideanSpace ℝ (Fin 2)) : unitBallCutoff y ≤ 1 :=
  unitBallCutoff.le_one

private lemma gradient_unitBallCutoff_eq_zero_of_notMem_annulus
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∇ (unitBallCutoff : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 := by
  have hfd0 : fderiv ℝ (unitBallCutoff : EuclideanSpace ℝ (Fin 2) → ℝ) y = 0 := by
    by_cases hy1 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
    · have hev : (unitBallCutoff : EuclideanSpace ℝ (Fin 2) → ℝ) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy1] with z hz
        exact unitBallCutoff.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
      exact ((hasFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq hev).fderiv
    · have hy0 : unitBallCutoff y = 0 := by
        have hns : y ∉ Function.support (unitBallCutoff : EuclideanSpace ℝ (Fin 2) → ℝ) := by
          rw [unitBallCutoff.support_eq]; exact fun h2 ↦ hy ⟨h2, hy1⟩
        exact Function.notMem_support.mp hns
      have hmin : IsLocalMin (unitBallCutoff : EuclideanSpace ℝ (Fin 2) → ℝ) y :=
        Filter.Eventually.of_forall fun z ↦ hy0.symm ▸ unitBallCutoff.nonneg
      exact hmin.fderiv_eq_zero
  exact ext_inner_right ℝ fun w ↦ by rw [inner_gradient_left, hfd0]; simp

/-- Uniform gradient bound for `unitBallCutoff` on `ℝ²`. -/
theorem exists_grad_bound_unitBallCutoff :
    ∃ C_η > 0, ∀ y : EuclideanSpace ℝ (Fin 2), ‖∇ unitBallCutoff y‖ ≤ C_η := by
  have hcont : Continuous (∇ (unitBallCutoff : EuclideanSpace ℝ (Fin 2) → ℝ)) :=
    (unitBallCutoff.contDiff (n := 2)).continuous_gradient (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    |>.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
  · exact (hM y hy).trans ((le_max_left M 0).trans (by linarith))
  · rw [gradient_unitBallCutoff_eq_zero_of_notMem_annulus
      (fun h ↦ hy (Metric.ball_subset_closedBall h.1)), norm_zero]
    positivity

private lemma gradient_comp_inv_smul {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (R⁻¹ • y)) x = R⁻¹ • ∇ f (R⁻¹ • x) := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hcomp : HasFDerivAt (f ∘ L) ((fderiv ℝ f (L x)).comp L) x :=
    ((hf.differentiable one_ne_zero (L x)).hasFDerivAt).comp x L.hasFDerivAt
  refine ext_inner_right ℝ fun w ↦ ?_
  change ⟪∇ (f ∘ L) x, w⟫_ℝ = ⟪R⁻¹ • ∇ f (L x), w⟫_ℝ
  rw [inner_gradient_left, hcomp.fderiv]
  simp [L, inner_smul_left, inner_gradient_left]

/-- Rescaled smooth ball cutoff `x ↦ unitBallCutoff (R⁻¹ • x)` on `ℝ²`. -/
def rescaledBallCutoff (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  unitBallCutoff (R⁻¹ • x)

/-- Nonnegativity of `rescaledBallCutoff R`. -/
theorem rescaledBallCutoff_nonneg (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ rescaledBallCutoff R x :=
  unitBallCutoff_nonneg (R⁻¹ • x)

/-- Upper bound `rescaledBallCutoff R x ≤ 1`. -/
theorem rescaledBallCutoff_le_one (R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rescaledBallCutoff R x ≤ 1 :=
  unitBallCutoff_le_one (R⁻¹ • x)

/-- `C²` smoothness of `rescaledBallCutoff R`. -/
theorem contDiff_rescaledBallCutoff (R : ℝ) : ContDiff ℝ 2 (rescaledBallCutoff R) :=
  (unitBallCutoff.contDiff (n := 2)).comp
    (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contDiff

/-- Compact support of `rescaledBallCutoff R` for `R > 0`. -/
theorem hasCompactSupport_rescaledBallCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (rescaledBallCutoff R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
    fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have hm : R⁻¹ • x ∈ Function.support (unitBallCutoff : EuclideanSpace ℝ (Fin 2) → ℝ) := hx
  rw [unitBallCutoff.support_eq, Metric.mem_ball, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hR).le] at hm
  dsimp [unitBallCutoff] at hm
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ((inv_mul_lt_iff₀ hR).mp hm).le.trans_eq (mul_comm R 2)

/-- `rescaledBallCutoff R` equals `1` on `Metric.ball 0 R`. -/
theorem rescaledBallCutoff_eq_one_of_mem_ball {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.ball 0 R) :
    rescaledBallCutoff R x = 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  refine unitBallCutoff.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
  dsimp [unitBallCutoff]
  exact (inv_mul_lt_iff₀ hR).mpr (by linarith) |>.le

/-- The gradient of `rescaledBallCutoff R` vanishes outside the dyadic annulus
`Metric.ball 0 (2 * R) \ Metric.ball 0 R`. -/
theorem gradient_rescaledBallCutoff_eq_zero_of_notMem {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * R) \ Metric.ball 0 R) :
    ∇ (rescaledBallCutoff R) x = 0 := by
  change ∇ (fun y ↦ unitBallCutoff (R⁻¹ • y)) x = 0
  rw [gradient_comp_inv_smul unitBallCutoff.contDiff R x]
  have hnot : R⁻¹ • x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun ⟨h1, h2⟩ ↦ by
    apply hx
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hR).le] at h1 h2
    exact ⟨by rw [Metric.mem_ball, dist_zero_right]; rwa [inv_mul_lt_iff₀ hR, mul_comm] at h1,
      fun hlt ↦ h2 ((inv_mul_lt_iff₀ hR).mpr
        (by simpa [Metric.mem_ball, dist_zero_right] using hlt))⟩
  rw [gradient_unitBallCutoff_eq_zero_of_notMem_annulus hnot, smul_zero]

/-- Pointwise gradient bound `‖∇ (rescaledBallCutoff R) x‖ ≤ C_η * R⁻¹`. -/
theorem norm_gradient_rescaledBallCutoff_le {R C_η : ℝ} (hR : 0 < R)
    (hC_η : ∀ y : EuclideanSpace ℝ (Fin 2), ‖∇ unitBallCutoff y‖ ≤ C_η)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ (rescaledBallCutoff R) x‖ ≤ C_η * R⁻¹ := by
  change ‖∇ (fun y ↦ unitBallCutoff (R⁻¹ • y)) x‖ ≤ C_η * R⁻¹
  rw [gradient_comp_inv_smul unitBallCutoff.contDiff R x, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hR).le, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC_η (R⁻¹ • x)) (inv_pos.mpr hR).le

/-- Dominating the ball integral of a nonnegative continuous function by the global integral against
`(rescaledBallCutoff R) ^ 2`. -/
theorem setIntegral_ball_le_integral_rescaledBallCutoff_sq {R : ℝ} (hR : 0 < R)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ x, 0 ≤ g x) :
    ∫ x in Metric.ball 0 R, g x ≤ ∫ x, (rescaledBallCutoff R x) ^ 2 * g x := by
  have hp_int : Integrable (fun x ↦ (rescaledBallCutoff R x) ^ 2 * g x) volume :=
    (((contDiff_rescaledBallCutoff R).continuous.pow 2).mul hg_cont).integrable_of_hasCompactSupport
      ((hasCompactSupport_rescaledBallCutoff hR).mono fun x hx h0 ↦ hx (by simp [h0]))
  rw [setIntegral_congr_fun (g := fun x ↦ (rescaledBallCutoff R x) ^ 2 * g x) measurableSet_ball
    fun x hx ↦ by dsimp only; rw [rescaledBallCutoff_eq_one_of_mem_ball hR hx, one_pow, one_mul]]
  exact setIntegral_le_integral hp_int (Eventually.of_forall fun x ↦
    mul_nonneg (sq_nonneg _) (hg_nn x))

private lemma gradient_sq_eq {η : EuclideanSpace ℝ (Fin 2) → ℝ} (hη : ContDiff ℝ 1 η)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y ↦ (η y) ^ 2) x = (2 * η x) • ∇ η x := by
  have hd : HasFDerivAt (fun y ↦ (η y) ^ 2) ((2 * η x) • fderiv ℝ η x) x :=
    ((hη.differentiable one_ne_zero x).hasFDerivAt.pow 2).congr_fderiv (by ext w; simp [two_mul])
  exact ext_inner_right ℝ fun w ↦ by
    rw [inner_gradient_left, hd.fderiv]; simp [inner_smul_left, inner_gradient_left]

private lemma continuous_tensorVec_fun {N : ℕ}
    {ξ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hξ : Continuous ξ) (hv : Continuous v) :
    Continuous (fun x ↦ tensorVec (ξ x) (v x)) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (PiLp.continuous_toLp 2 _).continuousAt.comp
    (continuous_pi fun (p : Fin 2 × Fin N) ↦ ((EuclideanSpace.proj p.1).continuous.comp hξ).mul
      ((EuclideanSpace.proj p.2).continuous.comp hv)).continuousAt

private lemma tensorVec_smul_left {N : ℕ} (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin N)) :
    tensorVec (c • ξ) v = c • tensorVec ξ v :=
  PiLp.ext fun p ↦ by simp [tensorVec_apply, mul_assoc]

/-- Local integrability of a continuous function on a planar ball `Metric.ball 0 r`. -/
theorem integrableOn_ball_of_continuous {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Continuous g) (r : ℝ) : IntegrableOn g (Metric.ball 0 r) volume :=
  hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
    |>.mono_set Metric.ball_subset_closedBall

/-- Local integrability of a continuous function on a planar dyadic annulus
`Metric.ball 0 (2 * r) \ Metric.ball 0 r`. -/
theorem integrableOn_dyadicAnnulus_of_continuous {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : Continuous g) (r : ℝ) :
    IntegrableOn g (Metric.ball 0 (2 * r) \ Metric.ball 0 r) volume :=
  hg.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * r))
    |>.mono_set (fun _ hx ↦ Metric.ball_subset_closedBall hx.1)

private lemma volume_closedBall_fin2_toReal {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal =
      r ^ 2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
  rw [Measure.addHaar_closedBall volume (0 : EuclideanSpace ℝ (Fin 2)) hr,
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]

/-- Planar ball volume scaling
`(volume (Metric.ball 0 r)).toReal = r² * (volume (Metric.ball 0 1)).toReal`. -/
theorem volume_ball_fin2_toReal {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal =
      r ^ 2 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal := by
  rw [Measure.addHaar_ball volume (0 : EuclideanSpace ℝ (Fin 2)) hr,
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)]

/-- Upper bound on the planar dyadic annulus volume. -/
theorem volume_dyadicAnnulus_toReal_le {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * r) \ Metric.ball 0 r)).toReal ≤
      4 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal * r ^ 2 := by
  calc
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * r) \ Metric.ball 0 r)).toReal
      ≤ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (2 * r))).toReal :=
        ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono Set.sdiff_subset)
    _ = 4 * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal * r ^ 2 := by
        rw [volume_ball_fin2_toReal (by positivity)]; ring

/-- Identity `r ^ (-2 : ℝ) = (r ^ 2)⁻¹` for `0 ≤ r`. -/
theorem rpow_neg_two_eq_inv_sq {r : ℝ} (hr : 0 ≤ r) : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
  rw [Real.rpow_neg hr, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Positivity of the planar unit ball Lebesgue measure. -/
theorem volume_unitBall_fin2_toReal_pos :
    0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- Nonemptiness of the enlarged planar annulus
`Metric.closedBall 0 (5 * r / 2) \ Metric.ball 0 (r / 2)` for `r > 0`. -/
theorem nonempty_enlargedAnnulus {r : ℝ} (hr : 0 < r) :
    (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 * r / 2) \
      Metric.ball 0 (r / 2)).Nonempty := by
  refine ⟨r • EuclideanSpace.single 0 (1 : ℝ), ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
      EuclideanSpace.orthonormal_single.norm_eq_one 0, mul_one]; linarith
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
      EuclideanSpace.orthonormal_single.norm_eq_one 0, mul_one]; linarith

private lemma integral_sqrt_mul_sqrt_le {s : Set (EuclideanSpace ℝ (Fin 2))}
    (hs : MeasurableSet s) {p q : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp_nn : ∀ x ∈ s, 0 ≤ p x) (hq_nn : ∀ x ∈ s, 0 ≤ q x)
    (hp_int : IntegrableOn p s volume) (hq_int : IntegrableOn q s volume)
    (hpq_int : IntegrableOn (fun x ↦ Real.sqrt (p x) * Real.sqrt (q x)) s volume) :
    ∫ x in s, Real.sqrt (p x) * Real.sqrt (q x) ≤
      Real.sqrt (∫ x in s, p x) * Real.sqrt (∫ x in s, q x) := by
  set P : ℝ := ∫ x in s, p x; set Q : ℝ := ∫ x in s, q x
  set I : ℝ := ∫ x in s, Real.sqrt (p x) * Real.sqrt (q x)
  have hP_nn : 0 ≤ P := setIntegral_nonneg hs hp_nn
  have hQ_nn : 0 ≤ Q := setIntegral_nonneg hs hq_nn
  have hyoung : ∀ t : ℝ, 0 < t → 2 * I ≤ t * P + t⁻¹ * Q := fun t ht ↦ by
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hm := setIntegral_mono_on (hpq_int.const_mul 2)
      ((hp_int.const_mul t).add (hq_int.const_mul t⁻¹)) hs fun x hx ↦ by
      have hexp : (Real.sqrt t * Real.sqrt (p x) - (Real.sqrt t)⁻¹ * Real.sqrt (q x)) ^ 2 =
          t * p x + t⁻¹ * q x - 2 * (Real.sqrt (p x) * Real.sqrt (q x)) := by
        calc
          (Real.sqrt t * Real.sqrt (p x) - (Real.sqrt t)⁻¹ * Real.sqrt (q x)) ^ 2
            = Real.sqrt t ^ 2 * Real.sqrt (p x) ^ 2 + (Real.sqrt t ^ 2)⁻¹ * Real.sqrt (q x) ^ 2 -
              2 * ((Real.sqrt t * (Real.sqrt t)⁻¹) * (Real.sqrt (p x) * Real.sqrt (q x))) := by ring
          _ = t * p x + t⁻¹ * q x - 2 * (Real.sqrt (p x) * Real.sqrt (q x)) := by
              rw [Real.sq_sqrt ht.le, Real.sq_sqrt (hp_nn x hx), Real.sq_sqrt (hq_nn x hx),
                mul_inv_cancel₀ hst.ne', one_mul]
      dsimp only [Pi.add_apply]
      linarith [sq_nonneg (Real.sqrt t * Real.sqrt (p x) - (Real.sqrt t)⁻¹ * Real.sqrt (q x))]
    dsimp only [Pi.add_apply] at hm
    rwa [integral_const_mul 2, integral_add (hp_int.const_mul t) (hq_int.const_mul t⁻¹),
      integral_const_mul, integral_const_mul] at hm
  rcases eq_or_lt_of_le hP_nn with hP0 | hP_pos
  · rw [← hP0, Real.sqrt_zero, zero_mul]
    by_contra hI_pos; push Not at hI_pos
    have hy := hyoung ((Q + 1) / I) (div_pos (by linarith) hI_pos)
    rw [← hP0, mul_zero, zero_add, inv_div, div_mul_eq_mul_div] at hy
    linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < Q + 1)).mpr
      (by nlinarith : I * Q < I * (Q + 1))]
  · rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_pos
    · rw [← hQ0, Real.sqrt_zero, mul_zero]
      by_contra hI_pos; push Not at hI_pos
      have hy := hyoung (I / (P + 1)) (div_pos hI_pos (by linarith))
      rw [← hQ0, mul_zero, add_zero, div_mul_eq_mul_div] at hy
      linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < P + 1)).mpr
        (by nlinarith : I * P < I * (P + 1))]
    · have hsP : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP_pos
      have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ_pos
      have hy := hyoung (Real.sqrt Q / Real.sqrt P) (div_pos hsQ hsP)
      have hcalc : Real.sqrt Q / Real.sqrt P * P + (Real.sqrt Q / Real.sqrt P)⁻¹ * Q =
          2 * (Real.sqrt P * Real.sqrt Q) := by
        calc
          Real.sqrt Q / Real.sqrt P * P + (Real.sqrt Q / Real.sqrt P)⁻¹ * Q
            = Real.sqrt Q / Real.sqrt P * (Real.sqrt P ^ 2) +
                (Real.sqrt P / Real.sqrt Q) * (Real.sqrt Q ^ 2) := by
                rw [inv_div, Real.sq_sqrt hP_pos.le, Real.sq_sqrt hQ_pos.le]
          _ = 2 * (Real.sqrt P * Real.sqrt Q) := by
                field_simp [hsP.ne', hsQ.ne']; ring
      linarith

/-! ### 3. Caccioppoli Inequalities & Annular Shifted-Flux Estimate -/

/-- Key cutoff estimate for `secondVariationDensity` yielding both the square-root annular
bound and the quadratic Caccioppoli bound on `Metric.ball 0 R`. -/
theorem secondVariation_cutoff_key_estimate {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ} (hF : ContDiff ℝ 2 F) {lam Lam μ : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam)
    (hhess : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
      fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    {C_η : ℝ} (hC_η_pos : 0 < C_η)
    (hC_η : ∀ y : EuclideanSpace ℝ (Fin 2), ‖∇ unitBallCutoff y‖ ≤ C_η) {R : ℝ} (hR : 0 < R) :
    let A_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * R) \ Metric.ball 0 R
    ∫ x, (rescaledBallCutoff R x) ^ 2 * secondVariationDensity F u x ≤
      2 * Real.sqrt (∫ x in A_R, secondVariationDensity F u x) *
        Real.sqrt (Lam * C_η ^ 2 * R ^ (-2 : ℝ) * ∫ x in A_R, ‖gradMat u x‖) ∧
    ∫ x in Metric.ball 0 R, secondVariationDensity F u x ≤
      (4 * Lam * C_η ^ 2) * R ^ (-2 : ℝ) * ∫ x in A_R, ‖gradMat u x‖ := by
  intro A_R
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := rescaledBallCutoff R
  have hA_meas : MeasurableSet A_R := measurableSet_ball.diff measurableSet_ball
  have hη_cd : ContDiff ℝ 2 η := contDiff_rescaledBallCutoff R
  have hη_c1 : ContDiff ℝ 1 η := hη_cd.of_le (by norm_num)
  have hη_nn : ∀ x, 0 ≤ η x := fun _ ↦ unitBallCutoff.nonneg
  have hη_le1 : ∀ x, η x ≤ 1 := fun _ ↦ unitBallCutoff.le_one
  have hη_supp : HasCompactSupport η := hasCompactSupport_rescaledBallCutoff hR
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (m := 1) (by norm_num)
  have hB_cont : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ F) (gradMat u x)) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).comp
      (contDiff_gradMat hu).continuous
  have hpsd : ∀ Z W, 0 ≤ fderiv ℝ (fderiv ℝ F) Z W W := fun Z W ↦
    (mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg (by positivity) _))
      (sq_nonneg ‖W‖)).trans (hhess Z W).1
  have htv_dir_cont : ∀ α : Fin 2,
      Continuous (fun x ↦ tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1))) :=
    fun α ↦ continuous_tensorVec_fun (hη_cd.continuous_gradient (by norm_num))
      (hu1.clm_apply contDiff_const).continuous
  have hgv_dir_cont : ∀ α : Fin 2,
      Continuous (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1))) :=
    fun α ↦ continuous_gradMat_c1 (hu1.clm_apply contDiff_const)
  have hlhs_int_α : ∀ α : Fin 2, Integrable (fun x ↦
      (η x) ^ 2 * fderiv ℝ (fderiv ℝ F) (gradMat u x)
        (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
        (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)) volume := fun α ↦ by
    have hv := hgv_dir_cont α
    have hc : Continuous (fun x ↦ (η x) ^ 2 * fderiv ℝ (fderiv ℝ F) (gradMat u x)
        (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
        (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (hη_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hrhs_int_α : ∀ α : Fin 2, Integrable (fun x ↦
      fderiv ℝ (fderiv ℝ F) (gradMat u x)
        (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
        (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)))) volume := fun α ↦ by
    have hv := hgv_dir_cont α; have htv := htv_dir_cont α
    have hc : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ F) (gradMat u x)
        (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
        (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)))) := by fun_prop
    exact hc.integrable_of_hasCompactSupport (hη_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hlin_α : ∀ α : Fin 2,
      ∫ x, (η x) ^ 2 * fderiv ℝ (fderiv ℝ F) (gradMat u x)
        (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
        (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x) =
      -2 * ∫ x, fderiv ℝ (fderiv ℝ F) (gradMat u x)
        (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
        (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1))) := fun α ↦ by
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) :=
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)
    have hv_cd : ContDiff ℝ 1 v := hu1.clm_apply contDiff_const
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun y ↦ (η y) ^ 2 • v y
    have hφ_cd : ContDiff ℝ 1 φ := (hη_c1.pow 2).smul hv_cd
    have hl := hsol.linearized_weakForm hF hu α hφ_cd
      (hη_supp.mono fun x hx h0 ↦ hx (by simp [φ, h0]))
    have hsplit : (fun x ↦ fderiv ℝ (fderiv ℝ F) (gradMat u x) (gradMat v x) (gradMat φ x)) =
        fun x ↦ (η x) ^ 2 * fderiv ℝ (fderiv ℝ F) (gradMat u x) (gradMat v x) (gradMat v x) +
          2 * fderiv ℝ (fderiv ℝ F) (gradMat u x) (η x • gradMat v x)
            (tensorVec (∇ η x) (v x)) := by
      ext x
      have hgm := gradMat_smul_fun ((hη_c1.pow 2).differentiable one_ne_zero x)
        (hv_cd.differentiable one_ne_zero x)
      rw [gradient_sq_eq hη_c1 x, tensorVec_smul_left] at hgm
      change fderiv ℝ (fderiv ℝ F) (gradMat u x) (gradMat v x)
        (gradMat (fun y ↦ (η y) ^ 2 • v y) x) = _
      rw [hgm, map_add, map_smul, map_smul]; simp only [map_smul, smul_apply, smul_eq_mul]; ring
    rw [hsplit, integral_add (hlhs_int_α α) ((hrhs_int_α α).const_mul 2), integral_const_mul] at hl
    linarith
  let sv : EuclideanSpace ℝ (Fin 2) → ℝ := secondVariationDensity F u
  have hsv_cont : Continuous sv := continuous_secondVariationDensity hF hu
  have hsv_nn : ∀ x, 0 ≤ sv x := secondVariationDensity_nonneg hlam.le (fun Z Y ↦ (hhess Z Y).1) u
  let cross : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (gradMat u x)
      (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
      (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)))
  have hsum_eq : ∫ x, (η x) ^ 2 * sv x = -2 * ∫ x, cross x := by
    have hlhs : (fun x ↦ (η x) ^ 2 * sv x) = fun x ↦
        ∑ α : Fin 2, (η x) ^ 2 * fderiv ℝ (fderiv ℝ F) (gradMat u x)
          (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
          (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x) := by
      ext x; dsimp [sv]; rw [secondVariationDensity_def, Finset.mul_sum]
    rw [hlhs, integral_finsetSum _ fun α _ ↦ hlhs_int_α α]
    dsimp [cross]
    rw [integral_finsetSum _ fun α _ ↦ hrhs_int_α α, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ hlin_α α
  have hcross_set : ∫ x, cross x = ∫ x in A_R, cross x := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    dsimp [cross]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hg0 : ∇ η x = 0 := gradient_rescaledBallCutoff_eq_zero_of_notMem hR hx
    have htv0 : tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)) = 0 :=
      PiLp.ext fun p ↦ by simp [tensorVec_apply, hg0]
    rw [htv0, map_zero]
  let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (η x) ^ 2 * sv x
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ∑ α : Fin 2, fderiv ℝ (fderiv ℝ F) (gradMat u x)
      (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)))
      (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)))
  have hp_cont : Continuous p := (hη_c1.continuous.pow 2).mul hsv_cont
  have hq_cont : Continuous q := by dsimp [q]; fun_prop
  have hp_nn : ∀ x, 0 ≤ p x := fun x ↦ mul_nonneg (sq_nonneg _) (hsv_nn x)
  have hq_nn : ∀ x, 0 ≤ q x := fun x ↦ Finset.sum_nonneg fun _ _ ↦ hpsd _ _
  have hpt_cs : ∀ x, -cross x ≤ Real.sqrt (p x) * Real.sqrt (q x) := fun x ↦ by
    have h1 : ∀ α : Fin 2,
        |fderiv ℝ (fderiv ℝ F) (gradMat u x)
          (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
          (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)))| ≤
        Real.sqrt (fderiv ℝ (fderiv ℝ F) (gradMat u x)
          (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
          (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)) *
        Real.sqrt (fderiv ℝ (fderiv ℝ F) (gradMat u x)
          (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)))
          (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)))) := fun α ↦ by
      have hsq := Real.sqrt_le_sqrt (sq_hessian_bilinear_le hF (gradMat u x) (hpsd (gradMat u x))
        (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
        (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1))))
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hpsd _ _)] at hsq
    let a : Fin 2 → ℝ := fun α ↦ Real.sqrt (fderiv ℝ (fderiv ℝ F) (gradMat u x)
      (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
      (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x))
    let b : Fin 2 → ℝ := fun α ↦ Real.sqrt (fderiv ℝ (fderiv ℝ F) (gradMat u x)
      (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1)))
      (tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1))))
    have ha_sq : a 0 ^ 2 + a 1 ^ 2 = p x := by
      have hsm : ∀ α : Fin 2,
          fderiv ℝ (fderiv ℝ F) (gradMat u x)
            (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
            (η x • gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x) =
          (η x) ^ 2 * fderiv ℝ (fderiv ℝ F) (gradMat u x)
            (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x)
            (gradMat (fun y ↦ fderiv ℝ u y (EuclideanSpace.single α 1)) x) := fun _ ↦ by
        simp only [map_smul, smul_apply, smul_eq_mul]; ring
      dsimp [a, p, sv]
      rw [Real.sq_sqrt (hpsd _ _), Real.sq_sqrt (hpsd _ _), hsm 0, hsm 1,
        secondVariationDensity_def, Fin.sum_univ_two, mul_add]
    have hb_sq : b 0 ^ 2 + b 1 ^ 2 = q x := by
      dsimp [b, q]; rw [Real.sq_sqrt (hpsd _ _), Real.sq_sqrt (hpsd _ _), Fin.sum_univ_two]
    have h2cs : a 0 * b 0 + a 1 * b 1 ≤ Real.sqrt (p x) * Real.sqrt (q x) := by
      have hsq := Real.sqrt_le_sqrt
        (by rw [← ha_sq, ← hb_sq]; nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0)] :
          (a 0 * b 0 + a 1 * b 1) ^ 2 ≤ p x * q x)
      rwa [Real.sqrt_sq (by dsimp [a, b]; positivity), Real.sqrt_mul (hp_nn x)] at hsq
    have hneg_le : -cross x ≤ a 0 * b 0 + a 1 * b 1 := by
      dsimp [cross]; rw [Fin.sum_univ_two]
      linarith [(neg_le_abs _).trans (h1 0), (neg_le_abs _).trans (h1 1)]
    exact hneg_le.trans h2cs
  have hp_int_A : IntegrableOn p A_R volume := integrableOn_dyadicAnnulus_of_continuous hp_cont R
  have hq_int_A : IntegrableOn q A_R volume := integrableOn_dyadicAnnulus_of_continuous hq_cont R
  have hpq_int_A : IntegrableOn (fun x ↦ Real.sqrt (p x) * Real.sqrt (q x)) A_R volume :=
    integrableOn_dyadicAnnulus_of_continuous (hp_cont.sqrt.mul hq_cont.sqrt) R
  have hI_le : ∫ x, p x ≤ 2 * (Real.sqrt (∫ x in A_R, p x) * Real.sqrt (∫ x in A_R, q x)) := by
    have h1 : ∫ x, p x = 2 * ∫ x in A_R, -cross x := by
      rw [hsum_eq, hcross_set, integral_neg]; ring
    have hm := setIntegral_mono_on
      ((integrable_finsetSum _ fun α _ ↦ hrhs_int_α α).neg.integrableOn)
      hpq_int_A hA_meas fun x _ ↦ hpt_cs x
    dsimp only [Pi.neg_apply] at hm
    linarith [integral_sqrt_mul_sqrt_le hA_meas (fun x _ ↦ hp_nn x) (fun x _ ↦ hq_nn x)
      hp_int_A hq_int_A hpq_int_A]
  have hp_le_sv : ∫ x in A_R, p x ≤ ∫ x in A_R, sv x :=
    setIntegral_mono_on hp_int_A (integrableOn_dyadicAnnulus_of_continuous hsv_cont R) hA_meas
      fun x _ ↦ mul_le_of_le_one_left (hsv_nn x) (by nlinarith [hη_nn x, hη_le1 x])
  have hgu_int_A : IntegrableOn (fun x ↦ ‖gradMat u x‖) A_R volume :=
    integrableOn_dyadicAnnulus_of_continuous (contDiff_gradMat hu).continuous.norm R
  have hq_pt : ∀ x, q x ≤ (Lam * C_η ^ 2 * R ^ (-2 : ℝ)) * ‖gradMat u x‖ := fun x ↦ by
    have hsum_tv : q x ≤ Lam * (1 + ‖gradMat u x‖) ^ (-1 : ℝ) *
        (∑ α : Fin 2, ‖tensorVec (∇ η x) (fderiv ℝ u x (EuclideanSpace.single α 1))‖ ^ 2) := by
      dsimp [q]; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun α _ ↦ (hhess (gradMat u x) _).2
    rw [sum_norm_sq_tensorVec_dir (∇ η x) u x] at hsum_tv
    have hgrad_sq : ‖∇ η x‖ ^ 2 ≤ C_η ^ 2 * R ^ (-2 : ℝ) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_gradient_rescaledBallCutoff_le hR hC_η x) 2
      rwa [mul_pow, inv_pow, ← rpow_neg_two_eq_inv_sq hR.le] at h1
    have ht := sq_mul_one_add_inv_le_self (norm_nonneg (gradMat u x))
    calc
      q x ≤ Lam * ‖∇ η x‖ ^ 2 * (‖gradMat u x‖ ^ 2 * (1 + ‖gradMat u x‖) ^ (-1 : ℝ)) := by
          linarith [hsum_tv]
      _ ≤ Lam * (C_η ^ 2 * R ^ (-2 : ℝ)) * ‖gradMat u x‖ :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad_sq hLam.le)
            (by positivity)).trans (mul_le_mul_of_nonneg_left ht (by positivity))
      _ = (Lam * C_η ^ 2 * R ^ (-2 : ℝ)) * ‖gradMat u x‖ := by ring
  have hq_le : ∫ x in A_R, q x ≤ Lam * C_η ^ 2 * R ^ (-2 : ℝ) * ∫ x in A_R, ‖gradMat u x‖ := by
    have hm := setIntegral_mono_on hq_int_A
      (hgu_int_A.const_mul (Lam * C_η ^ 2 * R ^ (-2 : ℝ))) hA_meas fun x _ ↦ hq_pt x
    rwa [integral_const_mul] at hm
  have hprod_le : 2 * (Real.sqrt (∫ x in A_R, p x) * Real.sqrt (∫ x in A_R, q x)) ≤
      2 * Real.sqrt (∫ x in A_R, sv x) *
        Real.sqrt (Lam * C_η ^ 2 * R ^ (-2 : ℝ) * ∫ x in A_R, ‖gradMat u x‖) := by
    have hm := mul_le_mul (Real.sqrt_le_sqrt hp_le_sv) (Real.sqrt_le_sqrt hq_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    linarith
  refine ⟨hI_le.trans hprod_le, ?_⟩
  have hp_int_all : Integrable p volume :=
    hp_cont.integrable_of_hasCompactSupport (hη_supp.mono fun x hx h0 ↦ hx (by simp [p, h0]))
  have hL_le_4Q : ∫ x, p x ≤ 4 * ∫ x in A_R, q x := by
    set L_val : ℝ := ∫ x, p x; set Q_val : ℝ := ∫ x in A_R, q x
    have hL_nn : 0 ≤ L_val := integral_nonneg hp_nn
    have hQ_nn : 0 ≤ Q_val := setIntegral_nonneg hA_meas fun x _ ↦ hq_nn x
    have hstep1 : L_val ≤ 2 * (Real.sqrt L_val * Real.sqrt Q_val) := by
      have hp_A := setIntegral_le_integral (s := A_R) hp_int_all (Eventually.of_forall hp_nn)
      linarith [hI_le, mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hp_A) (Real.sqrt_nonneg Q_val)]
    have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hexp : ((1 / Real.sqrt 2) * Real.sqrt L_val - Real.sqrt 2 * Real.sqrt Q_val) ^ 2 =
        (1 / 2) * L_val + 2 * Q_val - 2 * (Real.sqrt L_val * Real.sqrt Q_val) := by
      calc
        ((1 / Real.sqrt 2) * Real.sqrt L_val - Real.sqrt 2 * Real.sqrt Q_val) ^ 2
          = (1 / Real.sqrt 2 ^ 2) * Real.sqrt L_val ^ 2 + Real.sqrt 2 ^ 2 * Real.sqrt Q_val ^ 2 -
            2 * (((1 / Real.sqrt 2) * Real.sqrt 2) * (Real.sqrt L_val * Real.sqrt Q_val)) := by ring
        _ = (1 / 2) * L_val + 2 * Q_val - 2 * (Real.sqrt L_val * Real.sqrt Q_val) := by
            rw [Real.sq_sqrt zero_le_two, Real.sq_sqrt hL_nn, Real.sq_sqrt hQ_nn,
              one_div_mul_cancel hs2_ne, one_mul]
    linarith [sq_nonneg ((1 / Real.sqrt 2) * Real.sqrt L_val - Real.sqrt 2 * Real.sqrt Q_val)]
  calc
    ∫ x in Metric.ball 0 R, sv x ≤ ∫ x, p x :=
        setIntegral_ball_le_integral_rescaledBallCutoff_sq hR hsv_cont hsv_nn
    _ ≤ 4 * (Lam * C_η ^ 2 * R ^ (-2 : ℝ) * ∫ x in A_R, ‖gradMat u x‖) :=
        hL_le_4Q.trans (mul_le_mul_of_nonneg_left hq_le (by norm_num))
    _ = (4 * Lam * C_η ^ 2) * R ^ (-2 : ℝ) * ∫ x in A_R, ‖gradMat u x‖ := by ring

/-- Quantitative Caccioppoli inequality on balls for `secondVariationDensity`. -/
theorem exists_caccioppoli_secondVariation_ball {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ} (hF : ContDiff ℝ 2 F) {lam Lam μ : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam)
    (hhess : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
      fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u) :
    ∃ C_cac > 0, ∀ R > 0,
      ∫ x in Metric.ball 0 R, secondVariationDensity F u x ≤
        C_cac * R ^ (-2 : ℝ) *
          ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, ‖gradMat u x‖ := by
  obtain ⟨C_η, hC_η_pos, hC_η⟩ := exists_grad_bound_unitBallCutoff
  exact ⟨4 * Lam * C_η ^ 2, by positivity, fun R hR ↦
    (secondVariation_cutoff_key_estimate hF hlam hLam hhess hu hsol hC_η_pos hC_η hR).2⟩

/-- Quantitative Caccioppoli inequality on balls for `(1 + ‖∇u(x)‖)^{-μ} * |∇²u(x)|²`. -/
theorem exists_caccioppoli_weighted_hessian_ball {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ} (hF : ContDiff ℝ 2 F) {lam Lam μ : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam)
    (hhess : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
      fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u) :
    ∃ C_cac > 0, ∀ R > 0,
      ∫ x in Metric.ball 0 R, (1 + ‖gradMat u x‖) ^ (-μ) * hessianMatSq u x ≤
        C_cac * R ^ (-2 : ℝ) *
          ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, ‖gradMat u x‖ := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_caccioppoli_secondVariation_ball hF hlam hLam hhess hu hsol
  refine ⟨C₀ / lam, div_pos hC₀_pos hlam, fun R hR ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (1 + ‖gradMat u x‖) ^ (-μ) * hessianMatSq u x
  have hw_cont : Continuous w := by
    dsimp [w]
    refine ((continuous_const.add (contDiff_gradMat hu).continuous.norm).rpow_const
      fun x ↦ ?_).mul (continuous_hessianMatSq hu)
    have hp : 0 < 1 + ‖gradMat u x‖ := by linarith [norm_nonneg (gradMat u x)]
    exact Or.inl hp.ne'
  have hint := setIntegral_mono_on (integrableOn_ball_of_continuous hw_cont R)
    ((integrableOn_ball_of_continuous (continuous_secondVariationDensity hF hu) R).const_mul lam⁻¹)
    measurableSet_ball fun x _ ↦ by
      have hm := mul_le_mul_of_nonneg_left
        (weighted_hessianMatSq_le_secondVariationDensity (fun Z Y ↦ (hhess Z Y).1) u x)
        (inv_pos.mpr hlam).le
      dsimp [w]; rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hm
  rw [integral_const_mul] at hint
  calc
    ∫ x in Metric.ball 0 R, w x
      ≤ lam⁻¹ * (C₀ * R ^ (-2 : ℝ) *
          ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, ‖gradMat u x‖) :=
        hint.trans (mul_le_mul_of_nonneg_left (hC₀ R hR) (inv_pos.mpr hlam).le)
    _ = (C₀ / lam) * R ^ (-2 : ℝ) *
          ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R, ‖gradMat u x‖ := by
        rw [div_eq_mul_inv]; ring

/-- Quantitative `ε`-interpolated Caccioppoli bound on balls for
`(1 + ‖∇u(x)‖)^{-μ} * |∇²u(x)|²`. -/
theorem exists_caccioppoli_eps_annulus_bound {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ} (hF : ContDiff ℝ 2 F) {lam Lam μ : ℝ}
    (hlam : 0 < lam) (hLam : 0 < Lam) (hμ : 1 < μ)
    (hhess : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y ∧
      fderiv ℝ (fderiv ℝ F) Z Y Y ≤ Lam * (1 + ‖Z‖) ^ (-1 : ℝ) * ‖Y‖ ^ 2)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u) :
    ∃ C_cac > 0, ∀ R > 0, ∀ ε > 0,
      ∫ x in Metric.ball 0 R, (1 + ‖gradMat u x‖) ^ (-μ) * hessianMatSq u x ≤
        C_cac * R ^ (-2 : ℝ) *
          ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R,
            (ε + (auxTheta lam μ ε)⁻¹ * ⟪∇ F (gradMat u x) - ∇ F 0, gradMat u x⟫_ℝ) := by
  obtain ⟨C_cac, hC_pos, hC⟩ := exists_caccioppoli_weighted_hessian_ball hF hlam hLam hhess hu hsol
  refine ⟨C_cac, hC_pos, fun R hR ε hε ↦ ?_⟩
  have hrhs_cont : Continuous (fun x ↦
      ε + (auxTheta lam μ ε)⁻¹ * ⟪∇ F (gradMat u x) - ∇ F 0, gradMat u x⟫_ℝ) :=
    continuous_const.add (continuous_const.mul
      ((((hF.continuous_gradient (by norm_num)).comp (contDiff_gradMat hu).continuous).sub
        continuous_const).inner (contDiff_gradMat hu).continuous))
  have hm := setIntegral_mono_on
    (integrableOn_dyadicAnnulus_of_continuous (contDiff_gradMat hu).continuous.norm R)
    (integrableOn_dyadicAnnulus_of_continuous hrhs_cont R)
    (measurableSet_ball.diff measurableSet_ball) fun x _ ↦
    norm_le_add_inv_auxTheta_mul_inner_grad_sub hF hlam hμ (fun Z Y ↦ (hhess Z Y).1) hε
      (gradMat u x)
  exact (hC R hR).trans (mul_le_mul_of_nonneg_left hm (by positivity))

private def outerAnnularBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨2, 5 / 2, by norm_num, by norm_num⟩

private def innerAnnularBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def unitAnnularCutoff (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  outerAnnularBump y * (1 - innerAnnularBump y)

private lemma contDiff_unitAnnularCutoff : ContDiff ℝ 2 unitAnnularCutoff :=
  (outerAnnularBump.contDiff (n := 2)).mul
    (contDiff_const.sub (innerAnnularBump.contDiff (n := 2)))

private lemma unitAnnularCutoff_mem_Icc (y : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ unitAnnularCutoff y ∧ unitAnnularCutoff y ≤ 1 := by
  dsimp [unitAnnularCutoff]
  exact ⟨mul_nonneg outerAnnularBump.nonneg (sub_nonneg.mpr innerAnnularBump.le_one),
    by nlinarith [outerAnnularBump.nonneg (x := y), outerAnnularBump.le_one (x := y),
      innerAnnularBump.nonneg (x := y), innerAnnularBump.le_one (x := y)]⟩

private lemma unitAnnularCutoff_eq_one_of_mem {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    unitAnnularCutoff y = 1 := by
  dsimp [unitAnnularCutoff]
  have hin0 : innerAnnularBump y = 0 := by
    rw [← Function.notMem_support, innerAnnularBump.support_eq]; exact hy.2
  rw [outerAnnularBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy.1),
    hin0, sub_zero, mul_one]

private lemma unitAnnularCutoff_eq_zero_of_notMem {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2) \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    unitAnnularCutoff y = 0 := by
  dsimp [unitAnnularCutoff]
  by_cases hy_in : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  · rw [innerAnnularBump.one_of_mem_closedBall (Metric.ball_subset_closedBall hy_in),
      sub_self, mul_zero]
  · have hout0 : outerAnnularBump y = 0 := by
      rw [← Function.notMem_support, outerAnnularBump.support_eq]
      exact fun hb ↦ hy ⟨Metric.ball_subset_closedBall hb, hy_in⟩
    rw [hout0, zero_mul]

private lemma gradient_unitAnnularCutoff_eq_zero_of_notMem {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2) \
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) :
    ∇ unitAnnularCutoff y = 0 := by
  have hy0 : unitAnnularCutoff y = 0 := unitAnnularCutoff_eq_zero_of_notMem hy
  have hmin : IsLocalMin unitAnnularCutoff y :=
    Eventually.of_forall fun z ↦ hy0.symm ▸ (unitAnnularCutoff_mem_Icc z).1
  exact ext_inner_right ℝ fun w ↦ by rw [inner_gradient_left, hmin.fderiv_eq_zero]; simp

private lemma exists_grad_bound_unitAnnularCutoff :
    ∃ C_ann0 > 0, ∀ y : EuclideanSpace ℝ (Fin 2), ‖∇ unitAnnularCutoff y‖ ≤ C_ann0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2))
    |>.exists_bound_of_continuousOn
      (contDiff_unitAnnularCutoff.continuous_gradient (by norm_num)).continuousOn
  refine ⟨max M 0 + 1, by positivity, fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2)
  · exact (hM y hy).trans ((le_max_left M 0).trans (by linarith))
  · rw [gradient_unitAnnularCutoff_eq_zero_of_notMem (fun h ↦ hy h.1), norm_zero]; positivity

/-- Shifted-flux integration-by-parts bound against a squared smooth compactly supported cutoff
`χ` satisfying `0 ≤ χ x ≤ 1`. -/
theorem integral_sq_mul_inner_grad_sub_le {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ} (hF : ContDiff ℝ 2 F) {M : ℝ}
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ 2 χ) (hχ_supp : HasCompactSupport χ)
    (hχ_Icc : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) :
    ∫ x, (χ x) ^ 2 * ⟪∇ F (gradMat u x) - ∇ F 0, gradMat u x⟫_ℝ ≤
      4 * M * ∫ x, ‖∇ χ x‖ * ‖u x‖ := by
  have hχ_c1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := fun x ↦ (χ x) ^ 2 • u x
  have hφ_cd : ContDiff ℝ 1 φ := (hχ_c1.pow 2).smul (hu.of_le (by norm_num))
  have hφ_supp : HasCompactSupport φ := hχ_supp.mono fun x hx h0 ↦ hx (by simp [φ, h0])
  have hweak := hsol.integral_grad_sub_grad_zero_eq_zero hF hu hφ_cd hφ_supp
  let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ⟪∇ F (gradMat u x) - ∇ F 0, gradMat u x⟫_ℝ
  have hd_cont : Continuous d :=
    (((hF.continuous_gradient (by norm_num)).comp (contDiff_gradMat hu).continuous).sub
      continuous_const).inner (contDiff_gradMat hu).continuous
  let g1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (χ x) ^ 2 * d x
  let g2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ χ x * ⟪∇ F (gradMat u x) - ∇ F 0, tensorVec (∇ χ x) (u x)⟫_ℝ
  have htv_cont : Continuous (fun x ↦ tensorVec (∇ χ x) (u x)) :=
    continuous_tensorVec_fun (hχ.continuous_gradient (by norm_num)) hu.continuous
  have hg1_int : Integrable g1 volume :=
    ((hχ_c1.continuous.pow 2).mul hd_cont).integrable_of_hasCompactSupport
      (hχ_supp.mono fun x hx h0 ↦ hx (by simp_all))
  have hg2_int : Integrable g2 volume :=
    (hχ_c1.continuous.mul
      ((((hF.continuous_gradient (by norm_num)).comp (contDiff_gradMat hu).continuous).sub
        continuous_const).inner htv_cont)).integrable_of_hasCompactSupport
      (hχ_supp.mono fun x hx h0 ↦ hx (by simp_all))
  have hsplit : (fun x ↦ ⟪∇ F (gradMat u x) - ∇ F 0, gradMat φ x⟫_ℝ) =
      fun x ↦ g1 x + 2 * g2 x := by
    ext x
    have hgm := gradMat_smul_fun ((hχ_c1.pow 2).differentiable one_ne_zero x)
      (hu.differentiable (by norm_num) x)
    rw [gradient_sq_eq hχ_c1 x, tensorVec_smul_left] at hgm
    change ⟪∇ F (gradMat u x) - ∇ F 0, gradMat (fun y ↦ (χ y) ^ 2 • u y) x⟫_ℝ = _
    rw [hgm, inner_add_right, inner_smul_right, inner_smul_right]
    dsimp [g1, g2, d]; ring
  rw [hsplit, integral_add hg1_int (hg2_int.const_mul 2), integral_const_mul] at hweak
  have hg1_eq : ∫ x, g1 x = ∫ x, (-2 * g2 x) := by rw [integral_const_mul]; linarith
  have hgrad_supp : HasCompactSupport (fun x ↦ ‖∇ χ x‖ * ‖u x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact hχ_supp.isCompact fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    by_contra hnot
    have hev : χ =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hfd0 : fderiv ℝ χ x = 0 := ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hev).fderiv
    have hgr0 : ∇ χ x = 0 := ext_inner_right ℝ fun w ↦ by rw [inner_gradient_left, hfd0]; simp
    exact hx (by simp [hgr0])
  have hrhs_int : Integrable (fun x ↦ 4 * M * (‖∇ χ x‖ * ‖u x‖)) volume :=
    (continuous_const.mul ((hχ.continuous_gradient (by norm_num)).norm.mul
      hu.continuous.norm)).integrable_of_hasCompactSupport
      (hgrad_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hm : ∫ x, (-2 * g2 x) ≤ ∫ x, 4 * M * (‖∇ χ x‖ * ‖u x‖) := by
    refine integral_mono (hg2_int.const_mul (-2)) hrhs_int fun x ↦ ?_
    have hdiff : ‖∇ F (gradMat u x) - ∇ F 0‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hgrad (gradMat u x), hgrad 0])
    have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hgrad 0)
    have hcs : |⟪∇ F (gradMat u x) - ∇ F 0, tensorVec (∇ χ x) (u x)⟫_ℝ| ≤
        2 * M * (‖∇ χ x‖ * ‖u x‖) := by
      have h1 := abs_real_inner_le_norm (∇ F (gradMat u x) - ∇ F 0) (tensorVec (∇ χ x) (u x))
      rw [norm_tensorVec] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hdiff (by positivity))
    have habs : |g2 x| ≤ 2 * M * (‖∇ χ x‖ * ‖u x‖) := by
      dsimp [g2]; rw [abs_mul, abs_of_nonneg (hχ_Icc x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ_Icc x).2).trans hcs
    linarith [(neg_le_abs (g2 x)).trans habs]
  rw [hg1_eq, ← integral_const_mul (4 * M)]
  exact hm

/-- Annular shifted-flux estimate: for a `C²` solution `u` of `div [∇F(∇u)] = 0` under bounded
gradient `‖∇F(Z)‖ ≤ M` and `μ`-ellipticity, the integral of `⟪∇F(∇u) - ∇F(0), ∇u⟫_ℝ` over the
annulus `B_{2R}(0) \ B_R(0)` is bounded by `C_ann * R` times the supremum of `‖u‖` over the
enlarged compact annulus `closedBall 0 (5 * R / 2) \ ball 0 (R / 2)`. -/
theorem exists_annular_inner_grad_sub_le_sup {N : ℕ}
    {F : EuclideanSpace ℝ (Fin 2 × Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F) {M lam μ : ℝ}
    (hM : 0 < M) (hlam : 0 < lam) (hμ : 1 < μ)
    (hgrad : ∀ Z, ‖∇ F Z‖ ≤ M)
    (hlow : ∀ Z Y, lam * (1 + ‖Z‖) ^ (-μ) * ‖Y‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) Z Y Y)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N)}
    (hu : ContDiff ℝ 2 u) (hsol : IsEulerSystemSolution F u) :
    ∃ C_ann > 0, ∀ R > 0,
      ∫ x in Metric.ball 0 (2 * R) \ Metric.ball 0 R,
        ⟪∇ F (gradMat u x) - ∇ F 0, gradMat u x⟫_ℝ ≤
          C_ann * R *
            sSup ((fun x ↦ ‖u x‖) ''
              (Metric.closedBall 0 (5 * R / 2) \ Metric.ball 0 (R / 2))) := by
  obtain ⟨C_ann0, hC_ann0_pos, hC_ann0⟩ := exists_grad_bound_unitAnnularCutoff
  let V₁ : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hV₁_pos : 0 < V₁ := volume_unitBall_fin2_toReal_pos
  refine ⟨25 * M * C_ann0 * V₁, by positivity, fun R hR ↦ ?_⟩
  let A_R : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * R) \ Metric.ball 0 R
  let K_R : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 (5 * R / 2) \ Metric.ball 0 (R / 2)
  have hK_compact : IsCompact K_R := (isCompact_closedBall 0 (5 * R / 2)).diff Metric.isOpen_ball
  have himg_bdd : BddAbove ((fun x ↦ ‖u x‖) '' K_R) :=
    (hK_compact.image hu.continuous.norm).bddAbove
  set S_R : ℝ := sSup ((fun x ↦ ‖u x‖) '' K_R)
  have hS_R_nn : 0 ≤ S_R := by
    rcases nonempty_enlargedAnnulus hR with ⟨x₀, hx₀⟩
    exact (norm_nonneg (u x₀)).trans (le_csSup himg_bdd (mem_image_of_mem _ hx₀))
  let η_ann : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ unitAnnularCutoff (R⁻¹ • x)
  have hη_cd : ContDiff ℝ 2 η_ann := contDiff_unitAnnularCutoff.comp
    (R⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).contDiff
  have hmem_iff : ∀ x, x ∉ K_R →
      R⁻¹ • x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (5 / 2) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) := fun x hx ⟨h1, h2⟩ ↦ by
    apply hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hR).le] at h1
    rw [Metric.mem_ball, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hR).le] at h2
    exact ⟨by rw [Metric.mem_closedBall, dist_zero_right]
              linarith [(inv_mul_le_iff₀ hR).mp h1],
      fun hlt ↦ h2 ((inv_mul_lt_iff₀ hR).mpr
        (by linarith [show ‖x‖ < R / 2 by simpa [Metric.mem_ball, dist_zero_right] using hlt]))⟩
  have hη_supp : HasCompactSupport η_ann :=
    HasCompactSupport.of_support_subset_isCompact hK_compact fun x hx ↦ by
      rw [Function.mem_support] at hx
      by_contra hnot
      exact hx (unitAnnularCutoff_eq_zero_of_notMem (hmem_iff x hnot))
  have hgradη_zero : ∀ x, x ∉ K_R → ∇ η_ann x = 0 := fun x hx ↦ by
    change ∇ (fun y ↦ unitAnnularCutoff (R⁻¹ • y)) x = 0
    rw [gradient_comp_inv_smul (contDiff_unitAnnularCutoff.of_le (by norm_num)) R x,
      gradient_unitAnnularCutoff_eq_zero_of_notMem (hmem_iff x hx), smul_zero]
  have hgradη_bound : ∀ x, ‖∇ η_ann x‖ ≤ C_ann0 * R⁻¹ := fun x ↦ by
    change ‖∇ (fun y ↦ unitAnnularCutoff (R⁻¹ • y)) x‖ ≤ C_ann0 * R⁻¹
    rw [gradient_comp_inv_smul (contDiff_unitAnnularCutoff.of_le (by norm_num)) R x, norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hR).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC_ann0 (R⁻¹ • x)) (inv_pos.mpr hR).le
  have hη_one_A : ∀ x ∈ A_R, η_ann x = 1 := fun x hx ↦ by
    refine unitAnnularCutoff_eq_one_of_mem ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
      exact (inv_mul_lt_iff₀ hR).mpr
        (by linarith [show ‖x‖ < 2 * R by simpa [Metric.mem_ball, dist_zero_right] using hx.1])
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR).le]
      exact fun hlt ↦ hx.2 (by rw [Metric.mem_ball, dist_zero_right]
                               linarith [(inv_mul_lt_iff₀ hR).mp hlt])
  have hibp := integral_sq_mul_inner_grad_sub_le hF hgrad hu hsol hη_cd hη_supp
    fun x ↦ unitAnnularCutoff_mem_Icc (R⁻¹ • x)
  have hrhs_set : ∫ x, ‖∇ η_ann x‖ * ‖u x‖ = ∫ x in K_R, ‖∇ η_ann x‖ * ‖u x‖ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [hgradη_zero x hx, norm_zero, zero_mul]).symm
  have hm_K : ∫ x in K_R, ‖∇ η_ann x‖ * ‖u x‖ ≤
      (volume K_R).toReal * (C_ann0 * R⁻¹ * S_R) := by
    have hm := setIntegral_mono_on
      (((hη_cd.continuous_gradient (by norm_num)).norm.mul
        hu.continuous.norm).continuousOn.integrableOn_compact (μ := volume) hK_compact)
      ((continuousOn_const (c := C_ann0 * R⁻¹ * S_R) (s := K_R)).integrableOn_compact
        (μ := volume) hK_compact)
      (measurableSet_closedBall.diff measurableSet_ball) fun x hx ↦
      mul_le_mul (hgradη_bound x) (le_csSup himg_bdd (mem_image_of_mem _ hx))
        (norm_nonneg _) (by positivity)
    rwa [setIntegral_const, Measure.real, smul_eq_mul] at hm
  have hvol_K : (volume K_R).toReal ≤ (5 * R / 2) ^ 2 * V₁ :=
    (ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne
      (measure_mono Set.sdiff_subset)).trans_eq (volume_closedBall_fin2_toReal (by positivity))
  let d : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ ⟪∇ F (gradMat u x) - ∇ F 0, gradMat u x⟫_ℝ
  have hd_nn : ∀ x, 0 ≤ d x := fun x ↦
    (mul_nonneg (auxTheta_nonneg hlam.le hμ (norm_nonneg _)) (norm_nonneg _)).trans
      (auxTheta_mul_norm_le_inner_grad_sub hF hlam hμ hlow (gradMat u x))
  have hg1_int : Integrable (fun x ↦ (η_ann x) ^ 2 * d x) volume :=
    (((hη_cd.continuous.pow 2).mul
      ((((hF.continuous_gradient (by norm_num)).comp (contDiff_gradMat hu).continuous).sub
        continuous_const).inner (contDiff_gradMat hu).continuous))).integrable_of_hasCompactSupport
      (hη_supp.mono fun x hx h0 ↦ hx (by simp [h0]))
  have hA_le : ∫ x in A_R, d x ≤ ∫ x, (η_ann x) ^ 2 * d x := by
    rw [setIntegral_congr_fun (g := fun x ↦ (η_ann x) ^ 2 * d x)
      (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ by
        dsimp only; rw [hη_one_A x hx, one_pow, one_mul]]
    exact setIntegral_le_integral hg1_int (Eventually.of_forall fun x ↦
      mul_nonneg (sq_nonneg _) (hd_nn x))
  calc
    ∫ x in A_R, d x ≤ 4 * M * ∫ x in K_R, ‖∇ η_ann x‖ * ‖u x‖ := by
        rw [hrhs_set] at hibp; exact hA_le.trans hibp
    _ ≤ 4 * M * (((5 * R / 2) ^ 2 * V₁) * (C_ann0 * R⁻¹ * S_R)) :=
        mul_le_mul_of_nonneg_left
          (hm_K.trans (mul_le_mul_of_nonneg_right hvol_K (by positivity))) (by positivity)
    _ = (25 * M * C_ann0 * V₁) * R * S_R := by field_simp [hR.ne']; ring

end Papers.arxiv_2101_00623

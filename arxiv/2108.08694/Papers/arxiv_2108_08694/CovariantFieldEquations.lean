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

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2108_08694.EvenPolysphericalChart
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import Papers.arxiv_2108_08694.HedgehogWindingAndLagrangian
public import Papers.arxiv_2108_08694.OddPolysphericalChart
public import Papers.arxiv_2108_08694.PolysphericalLaplacian
public import Papers.arxiv_2108_08694.RadialFieldEquations
public import Papers.arxiv_2108_08694.SkyrmeModel
public import Papers.arxiv_2108_08694.TensorCalculusBridge

import PaperLib.Analysis.Matrix.CauchyBinetMinors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval

/-!
# Covariant Polyspherical Euler–Lagrange Framework and Even `c = 0` Reduction

Base operator, regular-patch hedgehog realizations, Voss–Weyl bridge, and `c = 0` even
polyspherical Euler–Lagrange reduction (`covariantProjectedEL_hedgehogEven_zero`) for
Appendices B.1 and B.2 of `arXiv:2108.08694v3` (with full First and Second submodel angular
separations and odd-dimensional reductions proved in `CovariantFieldEquationsEven` and
`CovariantFieldEquationsOdd`):

- **Covariant PDE operator and regular-patch fields**: `covariantProjectedEL`,
  `hedgehogEvenParam`, `hedgehogChartEven`, `hedgehogOddParam`, `hedgehogChartOdd`, and local `C²`
  smoothness on the regular patches `evenChartDomain` and `oddChartDomain`.
- **Voss–Weyl patch bridge (`covariantProjectedEL_chart_bridge`)**: connects Cartesian covariant
  divergence and sphere projection (`sphereConstraint_projection_cofactorH_of_nhds`) via
  orthogonal cofactor equivariance (`skyrmeCofactorH_conj_orthogonal`) and Voss–Weyl divergence
  (`divergence_tangent_mul_eq_vossWeyl`) to polyspherical coordinate derivatives.
- **Coordinate Jacobian and even `c = 0` reduction**: `skyrmeJacobian_hedgehogEvenParam`,
  `esymm_pred_update_zero`, `skyrmeCofactorH_diag_swap`, and
  `covariantProjectedEL_hedgehogEven_zero`.
-/

public section

noncomputable section

open Finset Set
open scoped ContDiff Matrix Topology InnerProductSpace

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-! ### 1. Covariant Sphere-Constrained PDE and Regular-Patch Hedgehog Maps -/

/-- Full Cartesian covariant sphere-constrained Euler–Lagrange operator:
`∑_b (δ_{cb} - φ_c φ_b) * (α * ∑_j ∂_{x_j} (∑_i ∂_{x_i} φ_b H_i^j(n, d)) - γ₀ ∂_{φ_b} W)`. -/
def covariantProjectedEL (d n : ℕ) (γ₀ α : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin (d + 1)) : ℝ :=
  let dV : Fin (d + 1) → ℝ := fun b ↦
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (z 0)) (φ x)
      (EuclideanSpace.single b 1)
  ∑ b : Fin (d + 1), ((if c = b then (1 : ℝ) else 0) - φ x c * φ x b) *
    (α * ∑ j : Fin d,
      fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i *
        skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) x
        (EuclideanSpace.single j 1) - γ₀ * dV b)

theorem covariantProjectedEL_def (d n : ℕ) (γ₀ α : ℝ) (W : ℝ → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)))
    (x : EuclideanSpace ℝ (Fin d)) (c : Fin (d + 1)) :
    covariantProjectedEL d n γ₀ α W φ x c =
      let dV : Fin (d + 1) → ℝ := fun b ↦
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (z 0)) (φ x)
          (EuclideanSpace.single b 1);
      ∑ b : Fin (d + 1), ((if c = b then (1 : ℝ) else 0) - φ x c * φ x b) *
        (α * ∑ j : Fin d,
          fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y b i *
            skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) x
            (EuclideanSpace.single j 1) - γ₀ * dV b) := by
  rfl

/-- Even-dimensional hedgehog field evaluated directly on packed coordinates `(r, θ, φ)`. -/
def hedgehogEvenParam (N : ℕ) (_hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N))) : EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  hedgehogFieldEven N ξ w (u ⟨0, by omega⟩) (fun a ↦ u ⟨a.val + 1, by omega⟩)
    (fun i ↦ u ⟨i.val + N, by omega⟩)

theorem hedgehogEvenParam_def (N : ℕ) (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N))) :
    hedgehogEvenParam N hN ξ w u =
      hedgehogFieldEven N ξ w (u ⟨0, by omega⟩) (fun a ↦ u ⟨a.val + 1, by omega⟩)
        (fun i ↦ u ⟨i.val + N, by omega⟩) := by
  rfl

@[simp]
theorem hedgehogEvenParam_apply_zero (N : ℕ) (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N))) :
    hedgehogEvenParam N hN ξ w u 0 = Real.cos (ξ (u ⟨0, by omega⟩)) := by
  rw [hedgehogEvenParam_def, hedgehogFieldEven_apply_zero]

@[simp]
theorem hedgehogEvenParam_apply_succ (N : ℕ) (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N))) (b : Fin (2 * N)) :
    hedgehogEvenParam N hN ξ w u b.succ =
      Real.sin (ξ (u ⟨0, by omega⟩)) *
        hedgehogUnitVecEven N w (fun a ↦ u ⟨a.val + 1, by omega⟩)
          (fun i ↦ u ⟨i.val + N, by omega⟩) b := by
  rw [hedgehogEvenParam_def, hedgehogFieldEven_apply_succ]

/-- Cartesian regular-patch realization `hedgehogEvenParam ∘ evenChart` of the even-dimensional
generalized hedgehog ansatz. -/
def hedgehogChartEven (N : ℕ) (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  hedgehogEvenParam N hN ξ w (evenChart N φ₀ x)

theorem hedgehogChartEven_def (N : ℕ) (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    hedgehogChartEven N hN ξ w φ₀ x = hedgehogEvenParam N hN ξ w (evenChart N φ₀ x) := by
  rfl

/-- Odd-dimensional hedgehog field evaluated directly on packed coordinates `(r, θ, φ)`. -/
def hedgehogOddParam (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1))) : EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  hedgehogFieldOdd N ξ w (u 0) (fun a ↦ u ⟨a.val + 1, by omega⟩)
    (fun i ↦ u ⟨i.val + (N + 1), by omega⟩)

theorem hedgehogOddParam_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    hedgehogOddParam N ξ w u =
      hedgehogFieldOdd N ξ w (u 0) (fun a ↦ u ⟨a.val + 1, by omega⟩)
        (fun i ↦ u ⟨i.val + (N + 1), by omega⟩) := by
  rfl

@[simp]
theorem hedgehogOddParam_apply_zero (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    hedgehogOddParam N ξ w u 0 = Real.cos (ξ (u 0)) := by
  rw [hedgehogOddParam_def, hedgehogFieldOdd_apply_zero]

@[simp]
theorem hedgehogOddParam_apply_succ (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1))) (b : Fin (2 * N + 1)) :
    hedgehogOddParam N ξ w u b.succ =
      Real.sin (ξ (u 0)) *
        hedgehogUnitVecOdd N w (fun a ↦ u ⟨a.val + 1, by omega⟩)
          (fun i ↦ u ⟨i.val + (N + 1), by omega⟩) b := by
  rw [hedgehogOddParam_def, hedgehogFieldOdd_apply_succ]

/-- Cartesian regular-patch realization `hedgehogOddParam ∘ oddChart` of the odd-dimensional
generalized hedgehog ansatz. -/
def hedgehogChartOdd (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  hedgehogOddParam N ξ w (oddChart N φ₀ x)

theorem hedgehogChartOdd_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    hedgehogChartOdd N ξ w φ₀ x = hedgehogOddParam N ξ w (oddChart N φ₀ x) := by
  rfl

theorem hedgehogEvenParam_norm_sq {N : ℕ} (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N))) :
    ‖hedgehogEvenParam N hN ξ w u‖ ^ 2 = 1 := by
  have hmem := hedgehogFieldEven_mem_sphere hN ξ w (u ⟨0, by omega⟩)
    (fun a ↦ u ⟨a.val + 1, by omega⟩) (fun i ↦ u ⟨i.val + N, by omega⟩)
  rw [mem_sphere_zero_iff_norm] at hmem
  rw [hedgehogEvenParam, hmem, one_pow]

theorem hedgehogChartEven_norm_sq {N : ℕ} (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N))) :
    ‖hedgehogChartEven N hN ξ w φ₀ x‖ ^ 2 = 1 :=
  hedgehogEvenParam_norm_sq hN ξ w (evenChart N φ₀ x)

theorem hedgehogOddParam_norm_sq (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (u : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ‖hedgehogOddParam N ξ w u‖ ^ 2 = 1 := by
  have hmem := hedgehogFieldOdd_mem_sphere N ξ w (u 0)
    (fun a ↦ u ⟨a.val + 1, by omega⟩) (fun i ↦ u ⟨i.val + (N + 1), by omega⟩)
  rw [mem_sphere_zero_iff_norm] at hmem
  rw [hedgehogOddParam, hmem, one_pow]

theorem hedgehogChartOdd_norm_sq (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (φ₀ : Fin N → ℝ) (x : EuclideanSpace ℝ (Fin (2 * N + 1))) :
    ‖hedgehogChartOdd N ξ w φ₀ x‖ ^ 2 = 1 :=
  hedgehogOddParam_norm_sq N ξ w (oddChart N φ₀ x)

theorem contDiff_hedgehogUnitVecEven_param {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ) :
    ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N)) ↦
      hedgehogUnitVecEven N w (fun a ↦ u ⟨a.val + 1, by omega⟩)
        (fun i ↦ u ⟨i.val + N, by omega⟩)) := by
  refine (EuclideanSpace.equiv (Fin (2 * N)) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]; intro k
  obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  subst hN'
  let L : EuclideanSpace ℝ (Fin (2 * (N' + 1))) →L[ℝ] EuclideanSpace ℝ (Fin N') :=
    (EuclideanSpace.equiv (Fin N') ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a : Fin N' ↦ EuclideanSpace.proj ⟨a.val + 1, by omega⟩)
  have hμ : ∀ j : Fin (N' + 1), ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
      polysphericalCosineEven (N' + 1) (fun a ↦ u ⟨a.val + 1, by omega⟩) j) := fun j ↦ by
    have hcomp : (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        polysphericalCosineEven (N' + 1) (fun a ↦ u ⟨a.val + 1, by omega⟩) j) =
        (fun θ : EuclideanSpace ℝ (Fin N') ↦ hypersphericalDirection N' θ j) ∘ L := by
      ext u; simp [polysphericalCosineEven_succ, L]
    rw [hcomp]
    exact (contDiff_hypersphericalDirection N' j).comp L.contDiff
  have hk := k.isLt
  rcases Nat.even_or_odd' k.val with ⟨i, hi | hi⟩
  · have hi2 : 2 * i < 2 * (N' + 1) := by omega
    have hkeq : k = ⟨2 * i, hi2⟩ := Fin.ext hi
    rw [hkeq]
    have hi_lt : i < N' + 1 := by omega
    have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        hedgehogUnitVecEven (N' + 1) w (fun a ↦ u ⟨a.val + 1, by omega⟩)
          (fun i ↦ u ⟨i.val + (N' + 1), by omega⟩) ⟨2 * i, hi2⟩) =
        fun u ↦ polysphericalCosineEven (N' + 1) (fun a ↦ u ⟨a.val + 1, by omega⟩) ⟨i, hi_lt⟩ *
          Real.cos ((w ⟨i, hi_lt⟩ : ℝ) * u ⟨i + (N' + 1), by omega⟩) := by
      ext u
      rw [hedgehogUnitVecEven_def, polysphericalEven_apply_even (N' + 1) _ _ _ ⟨i, hi_lt⟩,
        one_mul]
    rw [hfun]
    have hφ : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        Real.cos ((w ⟨i, hi_lt⟩ : ℝ) * u ⟨i + (N' + 1), by omega⟩)) :=
      (contDiff_const.mul (EuclideanSpace.proj (⟨i + (N' + 1), by omega⟩ :
        Fin (2 * (N' + 1))) : EuclideanSpace ℝ (Fin (2 * (N' + 1))) →L[ℝ] ℝ).contDiff).cos
    exact (hμ ⟨i, hi_lt⟩).mul hφ
  · have hi2 : 2 * i + 1 < 2 * (N' + 1) := by omega
    have hkeq : k = ⟨2 * i + 1, hi2⟩ := Fin.ext hi
    rw [hkeq]
    have hi_lt : i < N' + 1 := by omega
    have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        hedgehogUnitVecEven (N' + 1) w (fun a ↦ u ⟨a.val + 1, by omega⟩)
          (fun i ↦ u ⟨i.val + (N' + 1), by omega⟩) ⟨2 * i + 1, hi2⟩) =
        fun u ↦ polysphericalCosineEven (N' + 1) (fun a ↦ u ⟨a.val + 1, by omega⟩) ⟨i, hi_lt⟩ *
          Real.sin ((w ⟨i, hi_lt⟩ : ℝ) * u ⟨i + (N' + 1), by omega⟩) := by
      ext u
      rw [hedgehogUnitVecEven_def, polysphericalEven_apply_odd (N' + 1) _ _ _ ⟨i, hi_lt⟩,
        one_mul]
    rw [hfun]
    have hφ : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * (N' + 1))) ↦
        Real.sin ((w ⟨i, hi_lt⟩ : ℝ) * u ⟨i + (N' + 1), by omega⟩)) :=
      (contDiff_const.mul (EuclideanSpace.proj (⟨i + (N' + 1), by omega⟩ :
        Fin (2 * (N' + 1))) : EuclideanSpace ℝ (Fin (2 * (N' + 1))) →L[ℝ] ℝ).contDiff).sin
    exact (hμ ⟨i, hi_lt⟩).mul hφ

theorem contDiff_hedgehogUnitVecOdd_param (N : ℕ) (w : Fin N → ℤ) :
    ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
      hedgehogUnitVecOdd N w (fun a ↦ u ⟨a.val + 1, by omega⟩)
        (fun i ↦ u ⟨i.val + (N + 1), by omega⟩)) := by
  refine (EuclideanSpace.equiv (Fin (2 * N + 1)) ℝ).symm.toContinuousLinearMap.contDiff.comp ?_
  rw [contDiff_pi]; intro k
  let L : EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun a : Fin N ↦ EuclideanSpace.proj ⟨a.val + 1, by omega⟩)
  have hμ : ∀ j : Fin (N + 1), ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
      polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩) j) := fun j ↦ by
    have hcomp : (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩) j) =
        (fun θ : EuclideanSpace ℝ (Fin N) ↦ hypersphericalDirection N θ j) ∘ L := by
      ext u; simp [polysphericalCosineOdd_def, L]
    rw [hcomp]
    exact (contDiff_hypersphericalDirection N j).comp L.contDiff
  have hk := k.isLt
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hkeq : k = 0 := Fin.ext hk0
    rw [hkeq]
    have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        hedgehogUnitVecOdd N w (fun a ↦ u ⟨a.val + 1, by omega⟩)
          (fun i ↦ u ⟨i.val + (N + 1), by omega⟩) 0) =
        fun u ↦ polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩) 0 := by
      ext u; rw [hedgehogUnitVecOdd_def, polysphericalOdd_apply_zero, one_mul]
    rw [hfun]; exact hμ 0
  · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
    rcases Nat.even_or_odd' k' with ⟨i, hi | hi⟩
    · have hi2 : 2 * i + 1 < 2 * N + 1 := by omega
      have hkeq : k = ⟨2 * i + 1, hi2⟩ := Fin.ext (by dsimp; rw [hk', hi])
      rw [hkeq]
      have hi_lt : i < N := by omega
      have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
          hedgehogUnitVecOdd N w (fun a ↦ u ⟨a.val + 1, by omega⟩)
            (fun i ↦ u ⟨i.val + (N + 1), by omega⟩) ⟨2 * i + 1, hi2⟩) =
          fun u ↦ polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩)
              (⟨i, hi_lt⟩ : Fin N).succ *
            Real.cos ((w ⟨i, hi_lt⟩ : ℝ) * u ⟨i + (N + 1), by omega⟩) := by
        ext u
        rw [hedgehogUnitVecOdd_def, polysphericalOdd_apply_even N _ _ _ ⟨i, hi_lt⟩, one_mul]
      rw [hfun]
      have hφ : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
          Real.cos ((w ⟨i, hi_lt⟩ : ℝ) * u ⟨i + (N + 1), by omega⟩)) :=
        (contDiff_const.mul (EuclideanSpace.proj (⟨i + (N + 1), by omega⟩ :
          Fin (2 * N + 1)) : EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).contDiff).cos
      exact (hμ _).mul hφ
    · have hi2 : 2 * i + 2 < 2 * N + 1 := by omega
      have hkeq : k = ⟨2 * i + 2, hi2⟩ := Fin.ext (by dsimp; rw [hk', hi])
      rw [hkeq]
      have hi_lt : i < N := by omega
      have hfun : (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
          hedgehogUnitVecOdd N w (fun a ↦ u ⟨a.val + 1, by omega⟩)
            (fun i ↦ u ⟨i.val + (N + 1), by omega⟩) ⟨2 * i + 2, hi2⟩) =
          fun u ↦ polysphericalCosineOdd N (fun a ↦ u ⟨a.val + 1, by omega⟩)
              (⟨i, hi_lt⟩ : Fin N).succ *
            Real.sin ((w ⟨i, hi_lt⟩ : ℝ) * u ⟨i + (N + 1), by omega⟩) := by
        ext u
        rw [hedgehogUnitVecOdd_def, polysphericalOdd_apply_odd N _ _ _ ⟨i, hi_lt⟩, one_mul]
      rw [hfun]
      have hφ : ContDiff ℝ ⊤ (fun u : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
          Real.sin ((w ⟨i, hi_lt⟩ : ℝ) * u ⟨i + (N + 1), by omega⟩)) :=
        (contDiff_const.mul (EuclideanSpace.proj (⟨i + (N + 1), by omega⟩ :
          Fin (2 * N + 1)) : EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).contDiff).sin
      exact (hμ _).mul hφ

theorem contDiffAt_hedgehogEvenParam {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {u : EuclideanSpace ℝ (Fin (2 * N))} (hξ : ContDiffAt ℝ 2 ξ (u ⟨0, by omega⟩)) :
    ContDiffAt ℝ 2 (hedgehogEvenParam N hN ξ w) u := by
  refine (EuclideanSpace.equiv (Fin (2 * N + 1)) ℝ).symm.toContinuousLinearMap.contDiff
      |>.contDiffAt.comp u ?_
  rw [contDiffAt_pi]
  have hp0 : ContDiffAt ℝ 2 (fun v : EuclideanSpace ℝ (Fin (2 * N)) ↦ v ⟨0, by omega⟩) u :=
    (EuclideanSpace.proj (⟨0, by omega⟩ : Fin (2 * N)) :
      EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ).contDiff.contDiffAt
  have hξu : ContDiffAt ℝ 2 (fun v : EuclideanSpace ℝ (Fin (2 * N)) ↦ ξ (v ⟨0, by omega⟩)) u :=
    hξ.comp u hp0
  have hn : ContDiffAt ℝ 2 (fun v : EuclideanSpace ℝ (Fin (2 * N)) ↦
      hedgehogUnitVecEven N w (fun a ↦ v ⟨a.val + 1, by omega⟩)
        (fun i ↦ v ⟨i.val + N, by omega⟩)) u :=
    ((contDiff_hedgehogUnitVecEven_param hN w).of_le (by simp)).contDiffAt
  refine Fin.cases ?_ (fun k ↦ ?_)
  · have hfun : (fun v : EuclideanSpace ℝ (Fin (2 * N)) ↦
        hedgehogEvenParam N hN ξ w v 0) = fun v ↦ Real.cos (ξ (v ⟨0, by omega⟩)) := by
      ext v; simp [hedgehogEvenParam]
    change ContDiffAt ℝ 2 (fun v ↦ hedgehogEvenParam N hN ξ w v 0) u
    rw [hfun]; exact hξu.cos
  · have hfun : (fun v : EuclideanSpace ℝ (Fin (2 * N)) ↦
        hedgehogEvenParam N hN ξ w v k.succ) = fun v ↦ Real.sin (ξ (v ⟨0, by omega⟩)) *
          hedgehogUnitVecEven N w (fun a ↦ v ⟨a.val + 1, by omega⟩)
            (fun i ↦ v ⟨i.val + N, by omega⟩) k := by
      ext v; simp [hedgehogEvenParam]
    change ContDiffAt ℝ 2 (fun v ↦ hedgehogEvenParam N hN ξ w v k.succ) u
    rw [hfun]
    have hnk : ContDiffAt ℝ 2 (fun v ↦ hedgehogUnitVecEven N w (fun a ↦ v ⟨a.val + 1, by omega⟩)
        (fun i ↦ v ⟨i.val + N, by omega⟩) k) u :=
      (EuclideanSpace.proj k :
        EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ).contDiff.contDiffAt.comp u hn
    exact hξu.sin.mul hnk

theorem contDiffAt_hedgehogOddParam {N : ℕ} {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {u : EuclideanSpace ℝ (Fin (2 * N + 1))} (hξ : ContDiffAt ℝ 2 ξ (u 0)) :
    ContDiffAt ℝ 2 (hedgehogOddParam N ξ w) u := by
  refine (EuclideanSpace.equiv (Fin (2 * N + 2)) ℝ).symm.toContinuousLinearMap.contDiff
      |>.contDiffAt.comp u ?_
  rw [contDiffAt_pi]
  have hp0 : ContDiffAt ℝ 2 (fun v : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ v 0) u :=
    (EuclideanSpace.proj (0 : Fin (2 * N + 1)) :
      EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).contDiff.contDiffAt
  have hξu : ContDiffAt ℝ 2 (fun v : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ ξ (v 0)) u :=
    hξ.comp u hp0
  have hn : ContDiffAt ℝ 2 (fun v : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
      hedgehogUnitVecOdd N w (fun a ↦ v ⟨a.val + 1, by omega⟩)
        (fun i ↦ v ⟨i.val + (N + 1), by omega⟩)) u :=
    ((contDiff_hedgehogUnitVecOdd_param N w).of_le (by simp)).contDiffAt
  refine Fin.cases ?_ (fun k ↦ ?_)
  · have hfun : (fun v : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        hedgehogOddParam N ξ w v 0) = fun v ↦ Real.cos (ξ (v 0)) := by
      ext v; simp [hedgehogOddParam]
    change ContDiffAt ℝ 2 (fun v ↦ hedgehogOddParam N ξ w v 0) u
    rw [hfun]; exact hξu.cos
  · have hfun : (fun v : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        hedgehogOddParam N ξ w v k.succ) = fun v ↦ Real.sin (ξ (v 0)) *
          hedgehogUnitVecOdd N w (fun a ↦ v ⟨a.val + 1, by omega⟩)
            (fun i ↦ v ⟨i.val + (N + 1), by omega⟩) k := by
      ext v; simp [hedgehogOddParam]
    change ContDiffAt ℝ 2 (fun v ↦ hedgehogOddParam N ξ w v k.succ) u
    rw [hfun]
    have hnk : ContDiffAt ℝ 2 (fun v ↦ hedgehogUnitVecOdd N w (fun a ↦ v ⟨a.val + 1, by omega⟩)
        (fun i ↦ v ⟨i.val + (N + 1), by omega⟩) k) u :=
      (EuclideanSpace.proj k :
        EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).contDiff.contDiffAt.comp u hn
    exact hξu.sin.mul hnk

theorem contDiffAt_hedgehogChartEven_nhds {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    (φ₀ : Fin N → ℝ) {x₀ : EuclideanSpace ℝ (Fin (2 * N))}
    (hx₀ : x₀ ∈ evenChartDomain N φ₀)
    (hξ : ContDiffAt ℝ 2 ξ (evenChart N φ₀ x₀ ⟨0, by omega⟩)) :
    ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 (hedgehogChartEven N hN ξ w φ₀) y := by
  have hcont_r : ContinuousAt (fun y ↦ evenChart N φ₀ y ⟨0, by omega⟩) x₀ :=
    ((EuclideanSpace.proj (⟨0, by omega⟩ : Fin (2 * N)) :
      EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ).continuous.continuousAt).comp
      (contDiffAt_evenChart hN φ₀ hx₀ 2).continuousAt
  have hξ_ev : ∀ᶠ t in 𝓝 (evenChart N φ₀ x₀ ⟨0, by omega⟩), ContDiffAt ℝ 2 ξ t :=
    hξ.eventually (by decide)
  filter_upwards [(isOpen_evenChartDomain N φ₀).mem_nhds hx₀, hcont_r.eventually hξ_ev] with y hy
    hξy
  exact (contDiffAt_hedgehogEvenParam hN w hξy).comp y (contDiffAt_evenChart hN φ₀ hy 2)

theorem contDiffAt_hedgehogChartOdd_nhds {N : ℕ} {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    (φ₀ : Fin N → ℝ) {x₀ : EuclideanSpace ℝ (Fin (2 * N + 1))}
    (hx₀ : x₀ ∈ oddChartDomain N φ₀)
    (hξ : ContDiffAt ℝ 2 ξ (oddChart N φ₀ x₀ 0)) :
    ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 (hedgehogChartOdd N ξ w φ₀) y := by
  have hcont_r : ContinuousAt (fun y ↦ oddChart N φ₀ y 0) x₀ :=
    ((EuclideanSpace.proj (0 : Fin (2 * N + 1)) :
      EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ).continuous.continuousAt).comp
      (contDiffAt_oddChart φ₀ hx₀ 2).continuousAt
  have hξ_ev : ∀ᶠ t in 𝓝 (oddChart N φ₀ x₀ 0), ContDiffAt ℝ 2 ξ t := hξ.eventually (by decide)
  filter_upwards [(isOpen_oddChartDomain N φ₀).mem_nhds hx₀, hcont_r.eventually hξ_ev] with y hy
    hξy
  exact (contDiffAt_hedgehogOddParam w hξy).comp y (contDiffAt_oddChart φ₀ hy 2)

/-! ### 2. Orthogonal Patch Voss–Weyl Bridge -/

section PatchVossWeylBridge

private lemma euclideanSpace_eq_sum_single {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ m : Fin d, v m • EuclideanSpace.single m (1 : ℝ) := by
  ext m
  have hsum : (∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ)) m =
      ∑ i : Fin d, (v i • EuclideanSpace.single i (1 : ℝ)) m := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]; simp [EuclideanSpace.single]

private lemma differentiableAt_skyrmeJacobian_entry_at {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    {v : EuclideanSpace ℝ (Fin d)} (hF : ContDiffAt ℝ 2 F v)
    (b : Fin (d + 1)) (i : Fin d) :
    DifferentiableAt ℝ (fun w ↦ skyrmeJacobian F w b i) v := by
  have hvi := ((hF.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (EuclideanSpace.single i 1))
  rw [show (fun w ↦ skyrmeJacobian F w b i) = fun w ↦ (EuclideanSpace.proj b :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ) (fderiv ℝ F w (EuclideanSpace.single i 1)) by
    ext w; rw [skyrmeJacobian_apply]; rfl]
  exact (EuclideanSpace.proj b : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).differentiableAt.comp
    v hvi

private lemma differentiableAt_coordTangentMatrix_entry {d : ℕ}
    {Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} (hΦ : ContDiffAt ℝ 2 Φ v) (j k : Fin d) :
    DifferentiableAt ℝ (fun w ↦ coordTangentMatrix Φ w j k) v := by
  have hvi := ((hΦ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (EuclideanSpace.single k 1))
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have heq : (fun w ↦ coordTangentMatrix Φ w j k) = fun w ↦ pj (fderiv ℝ Φ w
      (EuclideanSpace.single k 1)) := funext fun w ↦ by
    rw [coordTangentMatrix_apply]; rfl
  rw [heq]; exact pj.differentiableAt.comp v hvi

private lemma differentiableAt_finset_prod' {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → E → ℝ) (x : E)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma sum_mul_orthogonal_conj {d : ℕ} (Q H D : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Qᵀ * Q = 1) :
    ∑ j : Fin d, ∑ i : Fin d, (Q * H * Qᵀ) i j * (Q * D * Qᵀ) i j =
      ∑ k : Fin d, ∑ m : Fin d, H m k * D m k := by
  have htr : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      ∑ j : Fin d, ∑ i : Fin d, A i j * B i j = Matrix.trace (A * Bᵀ) := by
    intro A B
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [htr (Q * H * Qᵀ) (Q * D * Qᵀ), htr H D]
  have htr_D : (Q * D * Qᵀ)ᵀ = Q * Dᵀ * Qᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr_D]
  have hprod : (Q * H * Qᵀ) * (Q * Dᵀ * Qᵀ) = Q * (H * Dᵀ) * Qᵀ := by
    calc (Q * H * Qᵀ) * (Q * Dᵀ * Qᵀ)
        = Q * H * (Qᵀ * Q) * Dᵀ * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * (H * Dᵀ) * Qᵀ := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm (Q * (H * Dᵀ)) Qᵀ, ← Matrix.mul_assoc Qᵀ Q (H * Dᵀ),
    hQ, Matrix.one_mul]

/-- Local patch Voss–Weyl bridge: evaluates `covariantProjectedEL d n γ₀ α W (F ∘ Ψ) x₀ c`
in terms of the chart `Ψ` inverse-metric tangent frame `Q`, the weighted cofactor tensor `H_w`,
and the coordinate Voss–Weyl divergence along `u₀ = Ψ x₀`. -/
theorem covariantProjectedEL_chart_bridge {d n : ℕ} (hn : 1 ≤ n)
    {Φ Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1))}
    {g : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (W : ℝ → ℝ) (γ₀ α : ℝ) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hinv : ∀ᶠ y in 𝓝 x₀, Φ (Ψ y) = y)
    (hΦ : ContDiffAt ℝ 2 Φ (Ψ x₀))
    (hΨ_nhds : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 Ψ y)
    (hF_nhds : ∀ᶠ v in 𝓝 (Ψ x₀), ContDiffAt ℝ 2 F v)
    (hF_sphere : ∀ v, ‖F v‖ ^ 2 = 1)
    (hg_eq : ∀ᶠ v in 𝓝 (Ψ x₀),
      (coordTangentMatrix Φ v)ᵀ * (coordTangentMatrix Φ v) = Matrix.diagonal (g v))
    (hg_pos : ∀ᶠ v in 𝓝 (Ψ x₀), ∀ l, 0 < g v l)
    (c : Fin (d + 1)) :
    let φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) := F ∘ Ψ
    let u₀ := Ψ x₀
    let gInv : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun v k ↦ (g v k)⁻¹
    let D_w : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
      fun v ↦ metricStrainTensor (skyrmeJacobian F v) (gInv v)
    let H_w : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
      fun v ↦ skyrmeCofactorH n d (D_w v)
    let V : EuclideanSpace ℝ (Fin d) → Fin d → ℝ := fun v k ↦
      Real.sqrt (gInv v k) *
        ∑ m : Fin d, skyrmeJacobian F v c m * Real.sqrt (gInv v m) * H_w v m k
    let dV : Fin (d + 1) → ℝ := fun b ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ W (z 0)) (F u₀)
        (EuclideanSpace.single b 1)
    covariantProjectedEL d n γ₀ α W φ x₀ c =
      α * ((Real.sqrt (∏ l : Fin d, g u₀ l))⁻¹ *
          ∑ k : Fin d, fderiv ℝ (fun v ↦ Real.sqrt (∏ l : Fin d, g v l) * V v k) u₀
            (EuclideanSpace.single k 1) +
        F u₀ c * ∑ k : Fin d, ∑ m : Fin d, H_w u₀ m k * D_w u₀ m k) -
      γ₀ * (dV c - F u₀ c * ∑ b : Fin (d + 1), F u₀ b * dV b) := by
  intro φ u₀ gInv D_w H_w V dV
  have hΨ_cont : ContinuousAt Ψ x₀ := hΨ_nhds.self_of_nhds.continuousAt
  have hφ_sphere : ∀ y, ‖φ y‖ ^ 2 = 1 := fun y ↦ hF_sphere (Ψ y)
  have hφ_nhds : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 φ y := by
    filter_upwards [hΨ_nhds, hΨ_cont.eventually hF_nhds] with y hΨy hFy
    exact hFy.comp y hΨy
  have hproj := sphereConstraint_projection_cofactorH_of_nhds n hφ_sphere hφ_nhds dV α γ₀ c
  have hcov_eq : covariantProjectedEL d n γ₀ α W φ x₀ c =
      α * (∑ j : Fin d,
          fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y c i *
            skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) x₀
            (EuclideanSpace.single j 1) +
        φ x₀ c * ∑ j : Fin d, ∑ i : Fin d,
          skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ x₀)) i j *
            Matrix.rightCauchyGreen (skyrmeJacobian φ x₀) i j) -
      γ₀ * (dV c - φ x₀ c * ∑ b : Fin (d + 1), φ x₀ b * dV b) := by
    rw [covariantProjectedEL_def]; exact hproj
  have hΦ_nhds : ∀ᶠ v in 𝓝 u₀, ContDiffAt ℝ 2 Φ v := hΦ.eventually (by decide)
  let Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ :=
    fun v ↦ coordTangentMatrix Φ v * Matrix.diagonal (fun k ↦ Real.sqrt (gInv v k))
  have hQ_orth : ∀ v, (coordTangentMatrix Φ v)ᵀ * (coordTangentMatrix Φ v) =
      Matrix.diagonal (g v) → (∀ l, 0 < g v l) →
      (Q v)ᵀ * Q v = 1 ∧ Q v * (Q v)ᵀ = 1 := fun v hTT hpos ↦ by
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun k ↦ Real.sqrt (gInv v k))
    have hST : Sᵀ = S := Matrix.diagonal_transpose _
    have hSS : S * S = Matrix.diagonal (gInv v) := by
      rw [Matrix.diagonal_mul_diagonal]
      ext a b; by_cases hab : a = b
      · subst hab
        rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
          Real.mul_self_sqrt (inv_pos.mpr (hpos a)).le]
      · simp [hab]
    have hQTQ : (Q v)ᵀ * Q v = 1 := by
      calc (Q v)ᵀ * Q v = (Sᵀ * (coordTangentMatrix Φ v)ᵀ) * (coordTangentMatrix Φ v * S) := by
            simp only [Q, Matrix.transpose_mul]; rfl
        _ = S * ((coordTangentMatrix Φ v)ᵀ * coordTangentMatrix Φ v) * S := by
            rw [hST]; simp only [Matrix.mul_assoc]
        _ = (S * S) * Matrix.diagonal (g v) := by
            have hcomm : Matrix.diagonal (g v) * S = S * Matrix.diagonal (g v) := by
              dsimp only [S]
              rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
              ext a b; by_cases hab : a = b <;> simp [hab, mul_comm]
            rw [hTT, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
        _ = 1 := by
            rw [hSS, Matrix.diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab; simp [gInv, inv_mul_cancel₀ (hpos a).ne']
            · simp [hab]
    have hdet : (Q v).det ≠ 0 := Matrix.det_ne_zero_of_left_inverse hQTQ
    have hinv_eq : (Q v)⁻¹ = (Q v)ᵀ := Matrix.inv_eq_left_inv hQTQ
    have hQQT : Q v * (Q v)ᵀ = 1 :=
      hinv_eq ▸ Matrix.mul_nonsing_inv (Q v) (isUnit_iff_ne_zero.mpr hdet)
    exact ⟨hQTQ, hQQT⟩
  have hflux_y : ∀ᶠ y in 𝓝 x₀,
      (∀ (a : Fin (d + 1)) (j : Fin d),
        ∑ i : Fin d, skyrmeJacobian φ y a i *
            skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j =
          ∑ k : Fin d, coordTangentMatrix Φ (Ψ y) j k *
            (Real.sqrt (gInv (Ψ y) k) * ∑ m : Fin d, skyrmeJacobian F (Ψ y) a m *
              Real.sqrt (gInv (Ψ y) m) * H_w (Ψ y) m k)) ∧
        Matrix.rightCauchyGreen (skyrmeJacobian φ y) = Q (Ψ y) * D_w (Ψ y) * (Q (Ψ y))ᵀ ∧
        Matrix.of (skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y))) =
          Q (Ψ y) * Matrix.of (H_w (Ψ y)) * (Q (Ψ y))ᵀ := by
    filter_upwards [hinv.eventually_nhds, hΨ_nhds, hΨ_cont.eventually hΦ_nhds,
      hΨ_cont.eventually hF_nhds, hΨ_cont.eventually hg_eq, hΨ_cont.eventually hg_pos] with
      y hy_inv hy_Ψ hy_Φ hy_F hy_g hy_pos
    have hgInv : ∀ k, g (Ψ y) k * gInv (Ψ y) k = 1 := fun k ↦ mul_inv_cancel₀ (hy_pos k).ne'
    have hΨ_deriv := fun k m ↦ fderiv_rightInverse_eq_inv_metric_mul_transpose hy_inv
      (hy_Φ.differentiableAt (by decide)) (hy_Ψ.differentiableAt (by decide)) hy_g hgInv k m
    have hJ_φ : skyrmeJacobian φ y = weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)) *
        (Q (Ψ y))ᵀ := by
      ext b j
      have hcomp := (hy_F.differentiableAt (by decide)).hasFDerivAt.comp y
        (hy_Ψ.differentiableAt (by decide)).hasFDerivAt
      rw [skyrmeJacobian_apply]
      change fderiv ℝ (F ∘ Ψ) y (EuclideanSpace.single j 1) b = _
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
        euclideanSpace_eq_sum_single (fderiv ℝ Ψ y (EuclideanSpace.single j 1)), map_sum]
      have hsum_b : (∑ m : Fin d, (fderiv ℝ F (Ψ y))
            ((fderiv ℝ Ψ y (EuclideanSpace.single j 1) m) • EuclideanSpace.single m (1 : ℝ))) b =
          ∑ m : Fin d, ((fderiv ℝ F (Ψ y))
            ((fderiv ℝ Ψ y (EuclideanSpace.single j 1) m) •
              EuclideanSpace.single m (1 : ℝ))) b := by
        induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha _ => simp [Finset.sum_insert ha]
      rw [hsum_b, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, PiLp.smul_apply, smul_eq_mul, hΨ_deriv m j, weightedJacobian_apply,
        Matrix.transpose_apply, show Q (Ψ y) j m =
          coordTangentMatrix Φ (Ψ y) j m * Real.sqrt (gInv (Ψ y) m) by
            simp [Q, Matrix.mul_diagonal],
        ← skyrmeJacobian_apply]
      have hsqrt_sq : Real.sqrt (gInv (Ψ y) m) * Real.sqrt (gInv (Ψ y) m) = gInv (Ψ y) m :=
        Real.mul_self_sqrt (inv_pos.mpr (hy_pos m)).le
      conv_lhs => rw [← hsqrt_sq]
      ring
    obtain ⟨hQTQ, hQQT⟩ := hQ_orth (Ψ y) hy_g hy_pos
    have hD_φ : Matrix.rightCauchyGreen (skyrmeJacobian φ y) =
        Q (Ψ y) * D_w (Ψ y) * (Q (Ψ y))ᵀ := by
      rw [hJ_φ, Matrix.rightCauchyGreen_def, Matrix.transpose_mul, Matrix.transpose_transpose]
      calc Q (Ψ y) * (weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)))ᵀ *
            (weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)) * (Q (Ψ y))ᵀ)
          = Q (Ψ y) * ((weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)))ᵀ *
              weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y))) * (Q (Ψ y))ᵀ := by
            simp only [Matrix.mul_assoc]
        _ = Q (Ψ y) * D_w (Ψ y) * (Q (Ψ y))ᵀ := by
            rw [← metricStrainTensor_def]
    have hH_φ : Matrix.of (skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y))) =
        Q (Ψ y) * Matrix.of (H_w (Ψ y)) * (Q (Ψ y))ᵀ := by
      rw [hD_φ]; exact skyrmeCofactorH_conj_orthogonal hn (Q (Ψ y)) (D_w (Ψ y)) hQQT
    refine ⟨fun a j ↦ ?_, hD_φ, hH_φ⟩
    have hmat : (skyrmeJacobian φ y *
        Matrix.of (skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)))) a j =
        (weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)) *
          Matrix.of (H_w (Ψ y)) * (Q (Ψ y))ᵀ) a j := by
      rw [hH_φ, hJ_φ]
      calc ((weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)) * (Q (Ψ y))ᵀ) *
            (Q (Ψ y) * Matrix.of (H_w (Ψ y)) * (Q (Ψ y))ᵀ)) a j
          = (weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)) *
              (((Q (Ψ y))ᵀ * Q (Ψ y)) * Matrix.of (H_w (Ψ y)) * (Q (Ψ y))ᵀ)) a j := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQTQ, Matrix.one_mul, Matrix.mul_assoc]
    have hmul1 : (weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)) *
          Matrix.of (H_w (Ψ y)) * (Q (Ψ y))ᵀ) a j =
        ∑ k : Fin d, (∑ x : Fin d, weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)) a x *
          H_w (Ψ y) x k) * (Q (Ψ y))ᵀ k j := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply]; rfl
    rw [show ∑ i : Fin d, skyrmeJacobian φ y a i *
        skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j =
        (skyrmeJacobian φ y *
          Matrix.of (skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)))) a j from
      (Matrix.mul_apply).symm, hmat, hmul1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_apply,
      show Q (Ψ y) j k = coordTangentMatrix Φ (Ψ y) j k * Real.sqrt (gInv (Ψ y) k) by
        simp [Q, Matrix.mul_diagonal],
      Finset.sum_mul]
    have hsm : (∑ x : Fin d, weightedJacobian (skyrmeJacobian F (Ψ y)) (gInv (Ψ y)) a x *
        H_w (Ψ y) x k * (coordTangentMatrix Φ (Ψ y) j k * Real.sqrt (gInv (Ψ y) k))) =
        coordTangentMatrix Φ (Ψ y) j k * (Real.sqrt (gInv (Ψ y) k) *
          ∑ m : Fin d, skyrmeJacobian F (Ψ y) a m * Real.sqrt (gInv (Ψ y) m) * H_w (Ψ y) m k) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [weightedJacobian_apply]; ring
    exact hsm
  have hg_ev : ∀ l : Fin d, (fun v ↦ g v l) =ᶠ[𝓝 u₀]
      fun v ↦ ∑ j : Fin d, coordTangentMatrix Φ v j l ^ 2 := fun l ↦ by
    filter_upwards [hg_eq] with v hv
    have h := congrFun (congrFun hv l) l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at h
    rw [← h]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hg_diff : ∀ l : Fin d, DifferentiableAt ℝ (fun v ↦ g v l) u₀ := fun l ↦
    (DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_coordTangentMatrix_entry hΦ j l).pow 2).congr_of_eventuallyEq (hg_ev l)
  have hgInv_diff : ∀ l : Fin d, DifferentiableAt ℝ (fun v ↦ gInv v l) u₀ := fun l ↦
    (hg_diff l).inv (hg_pos.self_of_nhds l).ne'
  have hsqrt_gInv_diff : ∀ l : Fin d, DifferentiableAt ℝ (fun v ↦ Real.sqrt (gInv v l)) u₀ :=
    fun l ↦ (Real.hasDerivAt_sqrt
      (inv_pos.mpr (hg_pos.self_of_nhds l)).ne').differentiableAt.comp u₀ (hgInv_diff l)
  have hF_u₀ := hF_nhds.self_of_nhds
  have hJ_F_diff : ∀ (b : Fin (d + 1)) (m : Fin d),
      DifferentiableAt ℝ (fun v ↦ skyrmeJacobian F v b m) u₀ := fun b m ↦
    differentiableAt_skyrmeJacobian_entry_at hF_u₀ b m
  have hD_w_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun v ↦ D_w v i j) u₀ := fun i j ↦ by
    simp only [D_w, metricStrainTensor_apply]
    exact DifferentiableAt.fun_sum fun b _ ↦
      (((hJ_F_diff b i).mul (hJ_F_diff b j)).mul (hsqrt_gInv_diff i)).mul (hsqrt_gInv_diff j)
  have hH_w_diff : ∀ i j : Fin d, DifferentiableAt ℝ (fun v ↦ H_w v i j) u₀ := fun i j ↦ by
    simp only [H_w, skyrmeCofactorH_def]
    refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.fun_sum fun τ _ ↦ ?_
    split_ifs
    · exact (differentiableAt_const _).mul (differentiableAt_finset_prod' _ _ u₀ fun m _ ↦
        hD_w_diff (σ m) (τ m))
    · exact differentiableAt_const 0
  have hV_diff : ∀ k : Fin d, DifferentiableAt ℝ (fun v ↦ V v k) u₀ := fun k ↦
    (hsqrt_gInv_diff k).mul (DifferentiableAt.fun_sum fun m _ ↦
      ((hJ_F_diff c m).mul (hsqrt_gInv_diff m)).mul (hH_w_diff m k))
  have hdiv_rw : ∀ j : Fin d,
      fderiv ℝ (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y c i *
          skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) x₀
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ ∑ k : Fin d, coordTangentMatrix Φ (Ψ y) j k * V (Ψ y) k) x₀
        (EuclideanSpace.single j 1) := fun j ↦ by
    have hev : (fun y ↦ ∑ i : Fin d, skyrmeJacobian φ y c i *
          skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ y)) i j) =ᶠ[𝓝 x₀]
        fun y ↦ ∑ k : Fin d, coordTangentMatrix Φ (Ψ y) j k * V (Ψ y) k := by
      filter_upwards [hflux_y] with y hy
      exact hy.1 c j
    rw [hev.fderiv_eq]
  rw [hcov_eq]
  simp_rw [hdiv_rw]
  rw [divergence_tangent_mul_eq_vossWeyl hinv hΦ (hΨ_nhds.self_of_nhds.differentiableAt
    (by decide)) hV_diff hg_eq hg_pos.self_of_nhds]
  obtain ⟨_, hD_eq, hH_eq⟩ := hflux_y.self_of_nhds
  obtain ⟨hQTQ0, _⟩ := hQ_orth u₀ hg_eq.self_of_nhds hg_pos.self_of_nhds
  have hsum_HD : (∑ j : Fin d, ∑ i : Fin d,
      skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ x₀)) i j *
        Matrix.rightCauchyGreen (skyrmeJacobian φ x₀) i j) =
      ∑ k : Fin d, ∑ m : Fin d, H_w u₀ m k * D_w u₀ m k := by
    have hH' : ∀ i j, skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ x₀)) i j =
        (Q u₀ * Matrix.of (H_w u₀) * (Q u₀)ᵀ) i j := fun i j ↦
      congrFun (congrFun hH_eq i) j
    have hD' : ∀ i j, Matrix.rightCauchyGreen (skyrmeJacobian φ x₀) i j =
        (Q u₀ * D_w u₀ * (Q u₀)ᵀ) i j := fun i j ↦ congrFun (congrFun hD_eq i) j
    have hrw : (∑ j : Fin d, ∑ i : Fin d,
        skyrmeCofactorH n d (Matrix.rightCauchyGreen (skyrmeJacobian φ x₀)) i j *
          Matrix.rightCauchyGreen (skyrmeJacobian φ x₀) i j) =
        ∑ j : Fin d, ∑ i : Fin d,
          (Q u₀ * Matrix.of (H_w u₀) * (Q u₀)ᵀ) i j * (Q u₀ * D_w u₀ * (Q u₀)ᵀ) i j :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hH' i j, hD' i j]
    rw [hrw]
    exact sum_mul_orthogonal_conj (Q u₀) (Matrix.of (H_w u₀)) (D_w u₀) hQTQ0
  rw [hsum_HD]; rfl

end PatchVossWeylBridge

/-! ### 3. Unified Hedgehog Jacobian, Cofactor Helpers, and Even-Dimensional Patch Bridge -/

section HedgehogCovariantBridge

theorem fderiv_single_eq_deriv_of_diff {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : EuclideanSpace ℝ (Fin d) → E} {u : EuclideanSpace ℝ (Fin d)}
    (hG : DifferentiableAt ℝ G u) (k : Fin d) :
    fderiv ℝ G u (EuclideanSpace.single k 1) =
      deriv (fun t : ℝ ↦ G (WithLp.toLp 2 (Function.update u.ofLp k t))) (u k) := by
  have hcurve : (fun t : ℝ ↦ WithLp.toLp 2 (Function.update u.ofLp k t)) =
      fun t : ℝ ↦ u + (t - u k) • EuclideanSpace.single k 1 := by
    ext t m
    by_cases hm : m = k
    · subst hm; simp
    · simp [hm]
  have hline : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (Function.update u.ofLp k t))
      (EuclideanSpace.single k (1 : ℝ)) (u k) := by
    rw [hcurve]
    simpa using (((hasDerivAt_id (u k)).sub_const (u k)).smul_const
      (EuclideanSpace.single k (1 : ℝ))).const_add u
  have hu_eq : WithLp.toLp 2 (Function.update u.ofLp k (u k)) = u := by
    ext m; by_cases hm : m = k
    · subst hm; simp
    · simp [hm]
  have hG' : HasFDerivAt G (fderiv ℝ G u) (WithLp.toLp 2 (Function.update u.ofLp k (u k))) := by
    rw [hu_eq]; exact hG.hasFDerivAt
  exact (hG'.comp_hasDerivAt (u k) hline).deriv.symm

theorem skyrmeJacobian_hedgehogEvenParam {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ}
    (w : Fin N → ℤ) {u : EuclideanSpace ℝ (Fin (2 * N))}
    (hξ : ContDiffAt ℝ 2 ξ (u ⟨0, by omega⟩)) :
    skyrmeJacobian (hedgehogEvenParam N hN ξ w) u =
      hedgehogJacobianEven N ξ w (u ⟨0, by omega⟩)
        (fun a ↦ u ⟨a.val + 1, by omega⟩) (fun i ↦ u ⟨i.val + N, by omega⟩) := by
  have hdiff : DifferentiableAt ℝ (hedgehogEvenParam N hN ξ w) u :=
    (contDiffAt_hedgehogEvenParam hN w hξ).differentiableAt (by decide)
  ext b k
  rw [skyrmeJacobian_apply, fderiv_single_eq_deriv_of_diff hdiff k, hedgehogJacobianEven_apply,
    hedgehogFieldEvenTangent_def]
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext h0
    have harg : u k = u ⟨0, by omega⟩ := congrArg u hkeq
    simp only [h0, ↓reduceDIte]
    rw [harg]
    refine congrArg (fun z : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ z.ofLp b) ?_
    refine congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
      deriv f (u ⟨0, by omega⟩)) (funext fun t ↦ ?_)
    dsimp only [hedgehogEvenParam]
    have hu0 : Function.update u.ofLp k t ⟨0, by omega⟩ = t := by
      rw [← hkeq, Function.update_self]
    have huθ : (fun a : Fin (N - 1) ↦ Function.update u.ofLp k t ⟨a.val + 1, by omega⟩) =
        fun a ↦ u ⟨a.val + 1, by omega⟩ := by
      ext a; rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp [h0]))]
    have huφ : (fun i : Fin N ↦ Function.update u.ofLp k t ⟨i.val + N, by omega⟩) =
        fun i ↦ u ⟨i.val + N, by omega⟩ := by
      ext i; rw [Function.update_of_ne (Fin.ne_of_val_ne (by have := i.isLt; simp [h0]; omega))]
    rw [hu0, huθ, huφ]
  · by_cases hlt : k.val < N
    · simp only [h0, hlt, ↓reduceDIte]
      set a₀ : Fin (N - 1) := ⟨k.val - 1, by omega⟩
      have hka : k = ⟨a₀.val + 1, by omega⟩ := Fin.ext (by dsimp [a₀]; omega)
      have harg : u k = u ⟨a₀.val + 1, by omega⟩ := congrArg u hka
      rw [harg]
      refine congrArg (fun z : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ z.ofLp b) ?_
      refine congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        deriv f (u ⟨a₀.val + 1, by omega⟩)) (funext fun t ↦ ?_)
      dsimp only [hedgehogEvenParam]
      have hu0 : Function.update u.ofLp k t ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      have huθ : (fun a : Fin (N - 1) ↦ Function.update u.ofLp k t ⟨a.val + 1, by omega⟩) =
          Function.update (fun a ↦ u ⟨a.val + 1, by omega⟩) a₀ t := by
        ext a; by_cases ha : a = a₀
        · subst ha; rw [← hka, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by intro h; exact ha (Fin.ext (by
              have hv := congrArg Fin.val (h.trans hka); dsimp at hv; omega))),
            Function.update_of_ne ha]
      have huφ : (fun i : Fin N ↦ Function.update u.ofLp k t ⟨i.val + N, by omega⟩) =
          fun i ↦ u ⟨i.val + N, by omega⟩ := by
        ext i; rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
      rw [hu0, huθ, huφ]
    · simp only [h0, hlt, ↓reduceDIte]
      set i₀ : Fin N := ⟨k.val - N, by omega⟩
      have hki : k = ⟨i₀.val + N, by omega⟩ := Fin.ext (by dsimp [i₀]; omega)
      have harg : u k = u ⟨i₀.val + N, by omega⟩ := congrArg u hki
      rw [harg]
      refine congrArg (fun z : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ z.ofLp b) ?_
      refine congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1)) ↦
        deriv f (u ⟨i₀.val + N, by omega⟩)) (funext fun t ↦ ?_)
      dsimp only [hedgehogEvenParam]
      have hu0 : Function.update u.ofLp k t ⟨0, by omega⟩ = u ⟨0, by omega⟩ := by
        rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega))]
      have huθ : (fun a : Fin (N - 1) ↦ Function.update u.ofLp k t ⟨a.val + 1, by omega⟩) =
          fun a ↦ u ⟨a.val + 1, by omega⟩ := by
        ext a; rw [Function.update_of_ne (Fin.ne_of_val_ne (by have := a.isLt; simp; omega))]
      have huφ : (fun i : Fin N ↦ Function.update u.ofLp k t ⟨i.val + N, by omega⟩) =
          Function.update (fun i ↦ u ⟨i.val + N, by omega⟩) i₀ t := by
        ext i; by_cases hi : i = i₀
        · subst hi; rw [← hki, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (by intro h; exact hi (Fin.ext (by
              have hv := congrArg Fin.val (h.trans hki); dsimp at hv; omega))),
            Function.update_of_ne hi]
      rw [hu0, huθ, huφ]

theorem esymm_pred_update_zero {d : ℕ} (lam : Fin d → ℝ) (k : Fin d) :
    (MvPolynomial.esymm (Fin d) ℝ (d - 1)).eval (Function.update lam k 0) =
      ∏ j ∈ Finset.univ.erase k, lam j := by
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  rw [← Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Fin d)).powersetCard (d - 1)) (fun S ↦ k ∈ S)]
  have h1 : (∑ S ∈ ((Finset.univ : Finset (Fin d)).powersetCard (d - 1)).filter (fun S ↦ k ∈ S),
      ∏ j ∈ S, Function.update lam k 0 j) = 0 :=
    Finset.sum_eq_zero fun S hS ↦
      Finset.prod_eq_zero (Finset.mem_filter.mp hS).2 (Function.update_self k 0 lam)
  have hflt : ((Finset.univ : Finset (Fin d)).powersetCard (d - 1)).filter (fun S ↦ k ∉ S) =
      {Finset.univ.erase k} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hcard, hnotin⟩
      exact Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨Finset.subset_univ _, hnotin⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
          Fintype.card_fin, hcard])
    · rintro rfl
      exact ⟨by rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
        Fintype.card_fin], Finset.notMem_erase k _⟩
  rw [h1, zero_add, hflt, Finset.sum_singleton]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact Function.update_of_ne (Finset.mem_erase.mp hj).1 0 lam

theorem skyrmeCofactorH_diag_swap {n d : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d)
    (lam : Fin d → ℝ) {a b : Fin d} (hab : lam a = lam b) :
    skyrmeCofactorH n d (Matrix.diagonal lam) a a =
      skyrmeCofactorH n d (Matrix.diagonal lam) b b := by
  rw [skyrmeCofactorH_diagonal hn1 hnd lam a a, skyrmeCofactorH_diagonal hn1 hnd lam b b,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  congr 1
  have hcomp : Function.update lam a 0 ∘ ⇑(Equiv.swap a b) = Function.update lam b 0 := by
    ext m
    by_cases hma : m = a
    · subst hma; by_cases hmb : m = b
      · subst hmb; simp
      · simp [Equiv.swap_apply_left, Function.update_of_ne (Ne.symm hmb),
          Function.update_of_ne hmb, hab]
    · by_cases hmb : m = b
      · subst hmb; simp [Equiv.swap_apply_right]
      · simp [Equiv.swap_apply_of_ne_of_ne hma hmb, hma, hmb]
  conv_lhs =>
    rw [← MvPolynomial.rename_esymm _ ℝ (n - 1) (Equiv.swap a b), MvPolynomial.eval_rename, hcomp]

theorem evenCoordMetricDiag_inv_eq {N : ℕ} (hN : 1 ≤ N)
    (r : ℝ) (θ : Fin (N - 1) → ℝ) (k : Fin (2 * N)) :
    (Geometry.Polyspherical.polysphericalMetricEvenDiag N r θ k)⁻¹ =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N then
         r ^ 2 * ∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else have := k.isLt; r ^ 2 * polysphericalCosineEven N θ ⟨k.val - N, by omega⟩ ^ 2)⁻¹ := by
  have hk := k.isLt
  by_cases h0 : k.val = 0
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext h0
    rw [hkeq, Geometry.Polyspherical.polysphericalMetricEvenDiag_apply_zero hN]; simp
  · by_cases hlt : k.val < N
    · set a : Fin (N - 1) := ⟨k.val - 1, by omega⟩
      have hkeq : k = ⟨a.val + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
      rw [hkeq, Geometry.Polyspherical.polysphericalMetricEvenDiag_apply_polar]
      have ha_lt : a.val + 1 < N := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, ha_lt,
        Nat.add_sub_cancel]
    · set i : Fin N := ⟨k.val - N, by omega⟩
      have hkeq : k = ⟨i.val + N, by omega⟩ := Fin.ext (by dsimp [i]; omega)
      rw [hkeq, Geometry.Polyspherical.polysphericalMetricEvenDiag_apply_azim]
      have hne0 : i.val + N ≠ 0 := by omega
      have hnlt : ¬ i.val + N < N := by omega
      simp only [hne0, hnlt, ↓reduceDIte, Nat.add_sub_cancel]

theorem even_patch_nhds_props {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin (2 * N))} (hr₀ : 0 < u₀ ⟨0, by omega⟩)
    (hθ₀ : ∀ a : Fin (N - 1), u₀ ⟨a.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ (u₀ ⟨0, by omega⟩)) :
    ∀ᶠ v in 𝓝 u₀, 0 < v ⟨0, by omega⟩ ∧
      (∀ a : Fin (N - 1), v ⟨a.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2)) ∧
      (∀ a : Fin (N - 1), Real.sin (v ⟨a.val + 1, by omega⟩) ≠ 0 ∧
        Real.cos (v ⟨a.val + 1, by omega⟩) ≠ 0) ∧
      ContDiffAt ℝ 2 ξ (v ⟨0, by omega⟩) := by
  have hc0 : ContinuousAt (fun v : EuclideanSpace ℝ (Fin (2 * N)) ↦ v ⟨0, by omega⟩) u₀ :=
    (EuclideanSpace.proj (⟨0, by omega⟩ : Fin (2 * N)) :
      EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ).continuous.continuousAt
  have hr_ev : ∀ᶠ v in 𝓝 u₀, 0 < v ⟨0, by omega⟩ :=
    hc0.eventually (isOpen_Ioi.mem_nhds hr₀)
  have hθ_ev : ∀ᶠ v in 𝓝 u₀, ∀ a : Fin (N - 1),
      v ⟨a.val + 1, by omega⟩ ∈ Set.Ioo 0 (Real.pi / 2) := by
    rw [Filter.eventually_all]
    intro a
    exact ((EuclideanSpace.proj (⟨a.val + 1, by omega⟩ : Fin (2 * N)) :
      EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ).continuous.continuousAt).eventually
      (isOpen_Ioo.mem_nhds (hθ₀ a))
  have hξ_ev : ∀ᶠ v in 𝓝 u₀, ContDiffAt ℝ 2 ξ (v ⟨0, by omega⟩) :=
    hc0.eventually (hξ.eventually (by decide))
  filter_upwards [hr_ev, hθ_ev, hξ_ev] with v hvr hvθ hvξ
  refine ⟨hvr, hvθ, fun a ↦ ⟨?_, ?_⟩, hvξ⟩
  · exact (Real.sin_pos_of_pos_of_lt_pi (hvθ a).1 (by linarith [(hvθ a).2, Real.pi_pos])).ne'
  · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hvθ a).1, Real.pi_pos], (hvθ a).2⟩).ne'

theorem covariantProjectedEL_hedgehogEven_zero {N n : ℕ} (hN : 1 ≤ N)
    (hn1 : 1 ≤ n) (hnd : n ≤ 2 * N) (γ₀ α : ℝ) (W : ℝ → ℝ) (ξ : ℝ → ℝ)
    (w : Fin N → ℤ) {r₀ : ℝ} {θ₀ : Fin (N - 1) → ℝ} (φ₀ : Fin N → ℝ)
    (hr₀ : 0 < r₀) (hθ₀ : ∀ a, θ₀ a ∈ Set.Ioo 0 (Real.pi / 2))
    (hξ : ContDiffAt ℝ 2 ξ r₀) (hW : DifferentiableAt ℝ W (Real.cos (ξ r₀))) :
    let u₀ : EuclideanSpace ℝ (Fin (2 * N)) := WithLp.toLp 2 fun k ↦
      if h0 : k.val = 0 then r₀ else if h : k.val < N then θ₀ ⟨k.val - 1, by omega⟩
      else φ₀ ⟨k.val - N, by omega⟩
    let x₀ := evenCoordMap N hN u₀
    let H0 : ℝ → ℝ := fun r ↦ skyrmeCofactorH n (2 * N)
      (Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r)))
      ⟨0, by omega⟩ ⟨0, by omega⟩
    let lam₀ := hedgehogStrainEigenvaluesEven N w (deriv ξ r₀) (Real.sin (ξ r₀) / r₀)
    covariantProjectedEL (2 * N) n γ₀ α W (hedgehogChartEven N hN ξ w φ₀) x₀ 0 =
      α * (-(1 / r₀ ^ (2 * N - 1)) *
          deriv (fun t : ℝ ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t * H0 t) r₀ +
        Real.cos (ξ r₀) * (Nat.factorial n : ℝ) * (Nat.factorial (2 * N - n) : ℝ) *
          (MvPolynomial.esymm (Fin (2 * N)) ℝ n).eval lam₀) -
      γ₀ * (deriv W (Real.cos (ξ r₀)) * Real.sin (ξ r₀) ^ 2) := by
  intro u₀ x₀ H0 lam₀
  have hu0 : u₀ ⟨0, by omega⟩ = r₀ := by
    dsimp only [u₀, WithLp.ofLp_toLp]; split_ifs <;> first | omega | rfl
  have huθ : ∀ a : Fin (N - 1), u₀ ⟨a.val + 1, by omega⟩ = θ₀ a := fun a ↦ by
    have ha := a.isLt; dsimp only [u₀, WithLp.ofLp_toLp]
    split_ifs <;> first | contradiction | omega | rfl
  have huφ : ∀ i : Fin N, u₀ ⟨i.val + N, by omega⟩ = φ₀ i := fun i ↦ by
    have hi := i.isLt; dsimp only [u₀, WithLp.ofLp_toLp]
    split_ifs <;> first | omega | (congr 1; exact Fin.ext (by simp))
  have hθ_eq : (fun a : Fin (N - 1) ↦ u₀ ⟨a.val + 1, by omega⟩) = θ₀ := funext huθ
  obtain ⟨hx₀_mem, hx₀_inv⟩ := evenChart_evenCoordMap hN (φ₀ := φ₀) hr₀ hθ₀
  have hinv_nhds : ∀ᶠ y in 𝓝 x₀, evenCoordMap N hN (evenChart N φ₀ y) = y := by
    filter_upwards [(isOpen_evenChartDomain N φ₀).mem_nhds hx₀_mem] with y hy
    exact evenCoordMap_evenChart hN φ₀ hy
  have hΨ_nhds : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 (evenChart N φ₀) y := by
    filter_upwards [(isOpen_evenChartDomain N φ₀).mem_nhds hx₀_mem] with y hy
    exact contDiffAt_evenChart hN φ₀ hy 2
  have hF_nhds_u₀ : ∀ᶠ v in 𝓝 u₀, ContDiffAt ℝ 2 (hedgehogEvenParam N hN ξ w) v := by
    have hξ_u₀ : ContDiffAt ℝ 2 ξ (u₀ ⟨0, by omega⟩) := by rw [hu0]; exact hξ
    filter_upwards [even_patch_nhds_props hN (hu0 ▸ hr₀) (fun a ↦ (huθ a).symm ▸ hθ₀ a)
      hξ_u₀] with v ⟨_, _, _, hvξ⟩
    exact contDiffAt_hedgehogEvenParam hN w hvξ
  let g : EuclideanSpace ℝ (Fin (2 * N)) → Fin (2 * N) → ℝ := fun v k ↦
    Geometry.Polyspherical.polysphericalMetricEvenDiag N
      (v ⟨0, by omega⟩) (fun a ↦ v ⟨a.val + 1, by omega⟩) k
  have hg_pos_u₀ : ∀ᶠ v in 𝓝 u₀, ∀ l, 0 < g v l := by
    filter_upwards [even_patch_nhds_props hN (hu0 ▸ hr₀) (fun a ↦ (huθ a).symm ▸ hθ₀ a)
      (hu0 ▸ hξ)] with v ⟨hvr, _, hsc, _⟩ l
    exact Geometry.Polyspherical.polysphericalMetricEvenDiag_pos
      hvr.ne' (fun a ↦ (hsc a).1) (fun a ↦ (hsc a).2) l
  have hbr := covariantProjectedEL_chart_bridge (d := 2 * N) (n := n) hn1
    (Φ := evenCoordMap N hN) (Ψ := evenChart N φ₀)
    (F := hedgehogEvenParam N hN ξ w) (g := g) W γ₀ α (x₀ := x₀) hinv_nhds
    (((contDiff_evenCoordMap N hN).of_le (by simp)).contDiffAt) hΨ_nhds (hx₀_inv ▸ hF_nhds_u₀)
    (hedgehogEvenParam_norm_sq hN ξ w)
    (Filter.Eventually.of_forall fun v ↦ transpose_mul_coordTangentMatrix_evenCoordMap hN v)
    (hx₀_inv ▸ hg_pos_u₀) (0 : Fin (2 * N + 1))
  dsimp only at hbr
  rw [hx₀_inv] at hbr
  change covariantProjectedEL (2 * N) n γ₀ α W (hedgehogChartEven N hN ξ w φ₀) x₀ 0 = _
  rw [show hedgehogChartEven N hN ξ w φ₀ = hedgehogEvenParam N hN ξ w ∘ evenChart N φ₀ from rfl,
    hbr]
  let gInv : EuclideanSpace ℝ (Fin (2 * N)) → Fin (2 * N) → ℝ := fun v k ↦ (g v k)⁻¹
  let D_w : EuclideanSpace ℝ (Fin (2 * N)) → Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
    fun v ↦ metricStrainTensor (skyrmeJacobian (hedgehogEvenParam N hN ξ w) v) (gInv v)
  let H_w : EuclideanSpace ℝ (Fin (2 * N)) → Fin (2 * N) → Fin (2 * N) → ℝ :=
    fun v ↦ skyrmeCofactorH n (2 * N) (D_w v)
  let V : EuclideanSpace ℝ (Fin (2 * N)) → Fin (2 * N) → ℝ := fun v k ↦
    Real.sqrt (gInv v k) * ∑ m : Fin (2 * N),
      skyrmeJacobian (hedgehogEvenParam N hN ξ w) v 0 m * Real.sqrt (gInv v m) * H_w v m k
  have hnhds_u₀ := even_patch_nhds_props hN (hu0 ▸ hr₀) (fun a ↦ (huθ a).symm ▸ hθ₀ a)
    (hu0 ▸ hξ)
  have hD_nhds : ∀ᶠ v in 𝓝 u₀,
      D_w v = Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ (v ⟨0, by omega⟩))
        (Real.sin (ξ (v ⟨0, by omega⟩)) / v ⟨0, by omega⟩)) := by
    filter_upwards [hnhds_u₀] with v ⟨hvr, _, hsc, hvξ⟩
    dsimp only [D_w]
    rw [skyrmeJacobian_hedgehogEvenParam hN w hvξ]
    exact metricStrainTensor_hedgehogJacobianEven_of_inv _
      (fun k ↦ evenCoordMetricDiag_inv_eq hN _ _ k) hvr.ne' (fun a ↦ (hsc a).1)
      (fun a ↦ (hsc a).2) (hvξ.differentiableAt (by decide))
  have hV_nhds : ∀ᶠ v in 𝓝 u₀, ∀ k : Fin (2 * N),
      V v k = if k.val = 0 then -Real.sin (ξ (v ⟨0, by omega⟩)) * deriv ξ (v ⟨0, by omega⟩) *
        H0 (v ⟨0, by omega⟩) else 0 := by
    filter_upwards [hnhds_u₀, hD_nhds] with v ⟨_, _, _, hvξ⟩ hvD k
    have hH_off : ∀ m : Fin (2 * N), m ≠ k → H_w v m k = 0 := fun m hm ↦ by
      dsimp only [H_w]; rw [hvD]; exact skyrmeCofactorH_diagonal_ne n (2 * N) _ hm
    have hJ0 : ∀ m : Fin (2 * N), skyrmeJacobian (hedgehogEvenParam N hN ξ w) v 0 m =
        if m.val = 0 then -Real.sin (ξ (v ⟨0, by omega⟩)) * deriv ξ (v ⟨0, by omega⟩) else 0 :=
      fun m ↦ by
        rw [skyrmeJacobian_hedgehogEvenParam hN w hvξ, hedgehogJacobianEven_apply]
        by_cases hm0 : m.val = 0
        · rw [hedgehogFieldEvenTangent_zero w (hvξ.differentiableAt (by decide)) _ _ hm0,
            WithLp.ofLp_toLp, Fin.cons_zero]; simp [hm0]
        · rw [hedgehogFieldEvenTangent_pos ξ w _ _ _ hm0, WithLp.ofLp_toLp, Fin.cons_zero]
          simp [hm0]
    dsimp only [V]
    rw [Finset.sum_eq_single k (fun m _ hm ↦ by rw [hH_off m hm, mul_zero])
      (fun h ↦ (h (Finset.mem_univ k)).elim), hJ0 k]
    by_cases hk0 : k.val = 0
    · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
      have hg0 : gInv v k = 1 := by
        dsimp only [gInv, g]
        rw [hkeq, Geometry.Polyspherical.polysphericalMetricEvenDiag_apply_zero hN, inv_one]
      have hHk : H_w v k k = H0 (v ⟨0, by omega⟩) := by
        dsimp only [H_w, H0]; rw [hvD, hkeq]
      simp [hk0, hg0, hHk]
    · simp [hk0]
  have hsum_div : (∑ k : Fin (2 * N),
      fderiv ℝ (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), g v l) * V v k) u₀
        (EuclideanSpace.single k 1)) =
      fderiv ℝ (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), g v l) * V v ⟨0, by omega⟩) u₀
        (EuclideanSpace.single ⟨0, by omega⟩ 1) := by
    refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * N)) (fun k _ hk ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ _)).elim)
    have hV0 : (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), g v l) * V v k) =ᶠ[𝓝 u₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hV_nhds] with v hv
      have hkval : k.val ≠ 0 := fun h ↦ hk (Fin.ext h)
      rw [hv k, ite_eq_right_iff.mpr (fun h ↦ absurd h hkval), mul_zero]
    rw [hV0.fderiv_eq, fderiv_const_apply]; rfl
  have hdiff_rad : DifferentiableAt ℝ
      (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), g v l) * V v ⟨0, by omega⟩) u₀ := by
    have hev : (fun v ↦ Real.sqrt (∏ l : Fin (2 * N), g v l) * V v ⟨0, by omega⟩) =ᶠ[𝓝 u₀]
        fun v ↦ Real.sqrt (∏ l : Fin (2 * N), g v l) *
          (-Real.sin (ξ (v ⟨0, by omega⟩)) * deriv ξ (v ⟨0, by omega⟩) *
            H0 (v ⟨0, by omega⟩)) := by
      filter_upwards [hV_nhds] with v hv
      rw [hv ⟨0, by omega⟩]; rfl
    have hc_proj : DifferentiableAt ℝ
        (fun v : EuclideanSpace ℝ (Fin (2 * N)) ↦ v ⟨0, by omega⟩) u₀ :=
      (EuclideanSpace.proj (⟨0, by omega⟩ : Fin (2 * N)) :
        EuclideanSpace ℝ (Fin (2 * N)) →L[ℝ] ℝ).differentiableAt
    have hP_pos : 0 < ∏ l : Fin (2 * N), g u₀ l :=
      Finset.prod_pos fun l _ ↦ hg_pos_u₀.self_of_nhds l
    have hP_diff : DifferentiableAt ℝ (fun v ↦ ∏ l : Fin (2 * N), g v l) u₀ := by
      refine differentiableAt_finset_prod' Finset.univ (fun l v ↦ g v l) u₀ fun l _ ↦ ?_
      have hv_ev : (fun v ↦ g v l) =ᶠ[𝓝 u₀]
          fun v ↦ ∑ j : Fin (2 * N), coordTangentMatrix (evenCoordMap N hN) v j l ^ 2 := by
        refine Filter.Eventually.of_forall fun v ↦ ?_
        have h := congrFun (congrFun (transpose_mul_coordTangentMatrix_evenCoordMap hN v) l) l
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply_eq] at h
        dsimp only [g]; rw [← h]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hcoord : ∀ j, DifferentiableAt ℝ
          (fun v ↦ coordTangentMatrix (evenCoordMap N hN) v j l) u₀ := fun j ↦
        differentiableAt_coordTangentMatrix_entry
          (((contDiff_evenCoordMap N hN).of_le (by simp)).contDiffAt (x := u₀)) j l
      exact (DifferentiableAt.fun_sum fun j _ ↦ (hcoord j).pow 2).congr_of_eventuallyEq hv_ev
    have hS_diff := (Real.hasDerivAt_sqrt hP_pos.ne').differentiableAt.comp u₀ hP_diff
    have hsin_r : DifferentiableAt ℝ (fun r ↦ Real.sin (ξ r)) r₀ :=
      Real.differentiableAt_sin.comp r₀ (hξ.differentiableAt (by decide))
    have hdξ_r : DifferentiableAt ℝ (deriv ξ) r₀ := by
      rw [show deriv ξ = fun t : ℝ ↦ fderiv ℝ ξ t 1 from
        funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
      exact ((hξ.fderiv_right (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const 1)
    have hH0_r : DifferentiableAt ℝ H0 r₀ := by
      simp only [H0, skyrmeCofactorH_diagonal hn1 hnd]
      simp only [↓reduceIte, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
      refine (DifferentiableAt.fun_sum fun S _ ↦ differentiableAt_finset_prod' S _ r₀
        fun j _ ↦ ?_).const_mul _
      by_cases hj0 : j = ⟨0, by omega⟩
      · subst hj0
        simp_rw [Function.update_self]
        exact differentiableAt_const 0
      · simp_rw [Function.update_of_ne hj0]
        have hjval : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        simp only [hedgehogStrainEigenvaluesEven_apply, hjval, ↓reduceDIte]
        have hs_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Real.sin (ξ t) / t) r₀ :=
          hsin_r.div differentiableAt_id hr₀.ne'
        split_ifs
        · exact hs_diff.pow 2
        · exact (hs_diff.pow 2).const_mul _
    have hV0_diff : DifferentiableAt ℝ (fun v ↦ -Real.sin (ξ (v ⟨0, by omega⟩)) *
        deriv ξ (v ⟨0, by omega⟩) * H0 (v ⟨0, by omega⟩)) u₀ := by
      have hr : DifferentiableAt ℝ (fun t : ℝ ↦ -Real.sin (ξ t) * deriv ξ t * H0 t)
          (u₀ ⟨0, by omega⟩) := by
        rw [hu0]; exact ((hsin_r.neg.mul hdξ_r).mul hH0_r)
      exact hr.comp u₀ hc_proj
    exact (hS_diff.mul hV0_diff).congr_of_eventuallyEq hev
  rw [hsum_div, fderiv_single_eq_deriv_of_diff hdiff_rad ⟨0, by omega⟩, hu0]
  let Cθ : ℝ := ∏ b : Fin (N - 1),
    (Real.cos (θ₀ b) ^ 2 * Real.sin (θ₀ b) ^ (2 * (2 * (N - 1) - 2 * b.val - 1)))
  have hCθ_pos : 0 < Cθ := Finset.prod_pos fun b _ ↦ mul_pos
    (sq_pos_of_ne_zero (Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ₀ b).1, Real.pi_pos],
      (hθ₀ b).2⟩).ne')
    (pow_pos (Real.sin_pos_of_pos_of_lt_pi (hθ₀ b).1 (by linarith [(hθ₀ b).2, Real.pi_pos])) _)
  have hP_slice : ∀ t : ℝ, (∏ l : Fin (2 * N), g (WithLp.toLp 2 (Function.update u₀.ofLp
      ⟨0, by omega⟩ t)) l) = Cθ * (t ^ (2 * N - 1)) ^ 2 := fun t ↦ by
    have hθ_upd : (fun a : Fin (N - 1) ↦
        Function.update u₀.ofLp ⟨0, by omega⟩ t ⟨a.val + 1, by omega⟩) = θ₀ := by
      ext a; rw [Function.update_of_ne (Fin.ne_of_val_ne (by dsimp; omega)), huθ]
    have ht_upd : Function.update u₀.ofLp ⟨0, by omega⟩ t ⟨0, by omega⟩ = t :=
      Function.update_self _ _ _
    dsimp only [g]
    rw [ht_upd, hθ_upd, prod_evenCoordMetricDiag hN, ← pow_mul, show 2 * (2 * N - 1) =
      (2 * N - 1) * 2 by ring, mul_comm Cθ _]
  have hCθ_pull : (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N),
      g (WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) l)) =ᶠ[𝓝 r₀]
      fun t : ℝ ↦ Real.sqrt Cθ * t ^ (2 * N - 1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr₀] with t (ht : 0 < t)
    rw [hP_slice t, Real.sqrt_mul hCθ_pos.le, Real.sqrt_sq (pow_nonneg ht.le _)]
  have hV_slice : (fun t : ℝ ↦ V (WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t))
      ⟨0, by omega⟩) =ᶠ[𝓝 r₀]
      fun t : ℝ ↦ -Real.sin (ξ t) * deriv ξ t * H0 t := by
    have hline_cont : ContinuousAt
        (fun t : ℝ ↦ WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) r₀ := by
      have hupd : Continuous (fun t : ℝ ↦
          WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) :=
        (EuclideanSpace.equiv (Fin (2 * N)) ℝ).symm.continuous.comp (continuous_pi fun j ↦ by
          by_cases hj : j = ⟨0, by omega⟩
          · subst hj; simp only [Function.update_self]; exact continuous_id
          · simp only [Function.update_of_ne hj]; exact continuous_const)
      exact hupd.continuousAt
    have hline_u₀ : WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ r₀) = u₀ := by
      ext m; by_cases hm : m = ⟨0, by omega⟩
      · subst hm; simp [hu0]
      · simp [hm]
    filter_upwards [hline_cont.eventually (hline_u₀ ▸ hV_nhds)] with t ht
    rw [ht ⟨0, by omega⟩]; simp
  have hslice_prod : (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N),
        g (WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) l) *
        V (WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) ⟨0, by omega⟩) =ᶠ[𝓝 r₀]
      fun t : ℝ ↦ Real.sqrt Cθ * (t ^ (2 * N - 1) * (-Real.sin (ξ t) * deriv ξ t * H0 t)) := by
    filter_upwards [hCθ_pull, hV_slice] with t ht1 ht2
    rw [ht1, ht2, mul_assoc]
  have hS_u₀ : Real.sqrt (∏ l : Fin (2 * N), g u₀ l) = Real.sqrt Cθ * r₀ ^ (2 * N - 1) := by
    have h1 := hCθ_pull.self_of_nhds
    have hline_u₀ : WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ r₀) = u₀ := by
      ext m; by_cases hm : m = ⟨0, by omega⟩
      · subst hm; simp [hu0]
      · simp [hm]
    simpa [hline_u₀] using h1
  have hderiv_eq : (Real.sqrt (∏ l : Fin (2 * N), g u₀ l))⁻¹ *
      deriv (fun t : ℝ ↦ Real.sqrt (∏ l : Fin (2 * N),
        g (WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) l) *
        V (WithLp.toLp 2 (Function.update u₀.ofLp ⟨0, by omega⟩ t)) ⟨0, by omega⟩) r₀ =
      -(1 / r₀ ^ (2 * N - 1)) *
        deriv (fun t : ℝ ↦ t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t * H0 t) r₀ := by
    rw [hS_u₀, hslice_prod.deriv_eq, deriv_const_mul_field]
    have hneg : (fun t : ℝ ↦ t ^ (2 * N - 1) * (-Real.sin (ξ t) * deriv ξ t * H0 t)) =
        fun t : ℝ ↦ -(t ^ (2 * N - 1) * Real.sin (ξ t) * deriv ξ t * H0 t) := by
      ext t; ring
    rw [hneg, deriv.fun_neg]
    have hCne : Real.sqrt Cθ ≠ 0 := (Real.sqrt_pos.mpr hCθ_pos).ne'
    field_simp [hCne, pow_ne_zero (2 * N - 1) hr₀.ne']
  have hF0 : hedgehogEvenParam N hN ξ w u₀ 0 = Real.cos (ξ r₀) := by
    simp [hedgehogEvenParam, hu0]
  have hHD : (∑ k : Fin (2 * N), ∑ m : Fin (2 * N), H_w u₀ m k * D_w u₀ m k) =
      (Nat.factorial n : ℝ) * (Nat.factorial (2 * N - n) : ℝ) *
        (MvPolynomial.esymm (Fin (2 * N)) ℝ n).eval lam₀ := by
    have hu₀D : D_w u₀ = Matrix.diagonal lam₀ := by
      simpa [lam₀, hu0] using hD_nhds.self_of_nhds
    have hsum_k : (∑ k : Fin (2 * N), ∑ m : Fin (2 * N), H_w u₀ m k * D_w u₀ m k) =
        ∑ k : Fin (2 * N), lam₀ k * skyrmeCofactorH n (2 * N) (Matrix.diagonal lam₀) k k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k (fun m _ hm ↦ by simp [hu₀D, hm])
        (fun h ↦ (h (Finset.mem_univ k)).elim)]
      simp only [H_w, hu₀D, Matrix.diagonal_apply_eq]; ring
    rw [hsum_k, sum_diag_skyrmeCofactorH hn1 hnd lam₀]
  have hpot : (fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ W (z 0))
        (hedgehogEvenParam N hN ξ w u₀) (EuclideanSpace.single 0 1) -
        hedgehogEvenParam N hN ξ w u₀ 0 * ∑ b : Fin (2 * N + 1),
          hedgehogEvenParam N hN ξ w u₀ b *
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin (2 * N + 1)) ↦ W (z 0))
              (hedgehogEvenParam N hN ξ w u₀) (EuclideanSpace.single b 1)) =
      deriv W (Real.cos (ξ r₀)) * Real.sin (ξ r₀) ^ 2 := by
    have hW' : DifferentiableAt ℝ W (hedgehogEvenParam N hN ξ w u₀ 0) := hF0 ▸ hW
    rw [radialPotential_fderiv_apply W hW' 0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      radialPotential_projection_sum W hW', hF0]
    linear_combination -deriv W (Real.cos (ξ r₀)) * Real.sin_sq_add_cos_sq (ξ r₀)
  rw [hderiv_eq, hpot, hF0, hHD]
  ring

end HedgehogCovariantBridge

end Papers.arxiv_2108_08694

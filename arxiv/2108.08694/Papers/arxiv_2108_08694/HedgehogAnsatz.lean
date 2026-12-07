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

public import PaperLib.Geometry.Riemannian.PolysphericalCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2108_08694.SkyrmeModel

import PaperLib.Analysis.Matrix.CauchyBinetMinors
import PaperLib.Analysis.Matrix.ContinuumStrain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval

/-!
# Generalized Hedgehog Ansatz and Strain Tensor Eigenvalues

This module formalizes the geometric setup of Section 2.1 (eq. (159)–(165), (178), (182)) and
Appendix A of `arXiv:2108.08694v3` (Fadhilla–Gunara–Atmaja):
* the generalized hedgehog ansatz maps into unit spheres `Metric.sphere 0 1` in even (`2 * N`)
  and odd (`2 * N + 1`) spatial dimensions, built on `Geometry.Polyspherical`;
* exact coordinate tangent inner products, Gram matrix decomposition, and induced metric-inverse
  strain eigenvalues `(ξ')²`, `sin² ξ / r²`, and `w_i² sin² ξ / r²`.
-/

public section

noncomputable section

open Finset
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-! ### 1. Generalized Hedgehog Unit Vector and Skyrme Field Ansatz -/

/-- Even-dimensional hedgehog unit vector `n_even` in `EuclideanSpace ℝ (Fin (2 * N))` with
azimuthal winding integers `w : Fin N → ℤ`. -/
def hedgehogUnitVecEven (N : ℕ) (w : Fin N → ℤ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  polysphericalEven N 1 θ (fun i ↦ (w i : ℝ) * φ i)

/-- Definitional unfolding of `hedgehogUnitVecEven`. -/
theorem hedgehogUnitVecEven_def (N : ℕ) (w : Fin N → ℤ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    hedgehogUnitVecEven N w θ φ = polysphericalEven N 1 θ (fun i ↦ (w i : ℝ) * φ i) := by
  rw [hedgehogUnitVecEven]

/-- Odd-dimensional hedgehog unit vector `n_odd` in `EuclideanSpace ℝ (Fin (2 * N + 1))` with
azimuthal winding integers `w : Fin N → ℤ`. -/
def hedgehogUnitVecOdd (N : ℕ) (w : Fin N → ℤ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  polysphericalOdd N 1 θ (fun i ↦ (w i : ℝ) * φ i)

/-- Definitional unfolding of `hedgehogUnitVecOdd`. -/
theorem hedgehogUnitVecOdd_def (N : ℕ) (w : Fin N → ℤ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    hedgehogUnitVecOdd N w θ φ = polysphericalOdd N 1 θ (fun i ↦ (w i : ℝ) * φ i) := by
  rw [hedgehogUnitVecOdd]

/-- Norm squared of `hedgehogUnitVecEven` equals `1` for `1 ≤ N`. -/
theorem norm_sq_hedgehogUnitVecEven {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) : ‖hedgehogUnitVecEven N w θ φ‖ ^ 2 = 1 := by
  rw [hedgehogUnitVecEven_def, norm_sq_polysphericalEven hN, one_pow]

/-- `hedgehogUnitVecEven` lies on the unit sphere `Metric.sphere 0 1` for `1 ≤ N`. -/
theorem hedgehogUnitVecEven_mem_sphere {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    hedgehogUnitVecEven N w θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * N))) 1 := by
  rw [hedgehogUnitVecEven_def]; exact polysphericalEven_mem_sphere hN θ _

/-- Norm squared of `hedgehogUnitVecOdd` equals `1` for every `N : ℕ`. -/
theorem norm_sq_hedgehogUnitVecOdd (N : ℕ) (w : Fin N → ℤ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    ‖hedgehogUnitVecOdd N w θ φ‖ ^ 2 = 1 := by
  rw [hedgehogUnitVecOdd_def, norm_sq_polysphericalOdd, one_pow]

/-- `hedgehogUnitVecOdd` lies on the unit sphere `Metric.sphere 0 1` for every `N : ℕ`. -/
theorem hedgehogUnitVecOdd_mem_sphere (N : ℕ) (w : Fin N → ℤ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    hedgehogUnitVecOdd N w θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * N + 1))) 1 := by
  rw [hedgehogUnitVecOdd_def]; exact polysphericalOdd_mem_sphere N θ _

/-- Even-dimensional `S^(2N)` hedgehog Skyrme field `(cos (ξ r), sin (ξ r) * n)`. -/
def hedgehogFieldEven (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) : EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  WithLp.toLp 2 <| Fin.cons (α := fun _ ↦ ℝ) (Real.cos (ξ r))
    (fun k ↦ Real.sin (ξ r) * hedgehogUnitVecEven N w θ φ k)

/-- Definitional unfolding of `hedgehogFieldEven`. -/
theorem hedgehogFieldEven_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) :
    hedgehogFieldEven N ξ w r θ φ = WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (Real.cos (ξ r))
      (fun k ↦ Real.sin (ξ r) * hedgehogUnitVecEven N w θ φ k)) := by rw [hedgehogFieldEven]

/-- Zeroth coordinate of `hedgehogFieldEven`. -/
@[simp] theorem hedgehogFieldEven_apply_zero (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    hedgehogFieldEven N ξ w r θ φ 0 = Real.cos (ξ r) := by
  rw [hedgehogFieldEven_def, WithLp.ofLp_toLp, Fin.cons_zero]

/-- Successor coordinate of `hedgehogFieldEven`. -/
@[simp] theorem hedgehogFieldEven_apply_succ (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (k : Fin (2 * N)) :
    hedgehogFieldEven N ξ w r θ φ k.succ = Real.sin (ξ r) * hedgehogUnitVecEven N w θ φ k := by
  rw [hedgehogFieldEven_def, WithLp.ofLp_toLp, Fin.cons_succ]

/-- Odd-dimensional `S^(2N+1)` hedgehog Skyrme field `(cos (ξ r), sin (ξ r) * n)`. -/
def hedgehogFieldOdd (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) : EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  WithLp.toLp 2 <| Fin.cons (α := fun _ ↦ ℝ) (Real.cos (ξ r))
    (fun k ↦ Real.sin (ξ r) * hedgehogUnitVecOdd N w θ φ k)

/-- Definitional unfolding of `hedgehogFieldOdd`. -/
theorem hedgehogFieldOdd_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ) (θ : Fin N → ℝ)
    (φ : Fin N → ℝ) :
    hedgehogFieldOdd N ξ w r θ φ = WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (Real.cos (ξ r))
      (fun k ↦ Real.sin (ξ r) * hedgehogUnitVecOdd N w θ φ k)) := by rw [hedgehogFieldOdd]

/-- Zeroth coordinate of `hedgehogFieldOdd`. -/
@[simp] theorem hedgehogFieldOdd_apply_zero (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    hedgehogFieldOdd N ξ w r θ φ 0 = Real.cos (ξ r) := by
  rw [hedgehogFieldOdd_def, WithLp.ofLp_toLp, Fin.cons_zero]

/-- Successor coordinate of `hedgehogFieldOdd`. -/
@[simp] theorem hedgehogFieldOdd_apply_succ (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) (k : Fin (2 * N + 1)) :
    hedgehogFieldOdd N ξ w r θ φ k.succ = Real.sin (ξ r) * hedgehogUnitVecOdd N w θ φ k := by
  rw [hedgehogFieldOdd_def, WithLp.ofLp_toLp, Fin.cons_succ]

private lemma norm_sq_finCons_smul {d : ℕ} (a b : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (hv : ‖v‖ ^ 2 = 1) (ha : a ^ 2 + b ^ 2 = 1) :
    ‖WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) a (fun k ↦ b * v k))‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [show (∑ x : Fin d, b * v x * (b * v x)) = b ^ 2 * ‖v‖ ^ 2 by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring,
    hv, mul_one, ← sq]; exact ha

private lemma norm_eq_one_of_sq_eq_one {E : Type*} [NormedAddCommGroup E] {v : E}
    (h : ‖v‖ ^ 2 = 1) : ‖v‖ = 1 :=
  (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg v])

/-- `hedgehogFieldEven` takes values in the unit sphere `Metric.sphere 0 1` in `ℝ^(2N + 1)`
whenever `1 ≤ N`. -/
theorem hedgehogFieldEven_mem_sphere {N : ℕ} (hN : 1 ≤ N) (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    hedgehogFieldEven N ξ w r θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * N + 1))) 1 := by
  rw [mem_sphere_zero_iff_norm, hedgehogFieldEven_def]
  exact norm_eq_one_of_sq_eq_one (norm_sq_finCons_smul _ _ _
    (norm_sq_hedgehogUnitVecEven hN w θ φ) (Real.cos_sq_add_sin_sq (ξ r)))

/-- `hedgehogFieldOdd` takes values in the unit sphere `Metric.sphere 0 1` in `ℝ^(2N + 2)`
for every `N : ℕ`. -/
theorem hedgehogFieldOdd_mem_sphere (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    hedgehogFieldOdd N ξ w r θ φ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * N + 2))) 1 := by
  rw [mem_sphere_zero_iff_norm, hedgehogFieldOdd_def]
  exact norm_eq_one_of_sq_eq_one (norm_sq_finCons_smul _ _ _
    (norm_sq_hedgehogUnitVecOdd N w θ φ) (Real.cos_sq_add_sin_sq (ξ r)))

/-! ### 2. Tangent Vectors, Gram Strain Matrix, and Strain Eigenvalues -/

private lemma toLp_hasDerivAt {d : ℕ} {g : ℝ → Fin d → ℝ} {g' : Fin d → ℝ} {x : ℝ}
    (hg : ∀ k : Fin d, HasDerivAt (fun t ↦ g t k) (g' k) x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (g t)) (WithLp.toLp 2 g') x :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_pi.mpr hg)

private lemma toLp_differentiableAt {d : ℕ} {g : ℝ → Fin d → ℝ} {x : ℝ}
    (hg : ∀ k : Fin d, DifferentiableAt ℝ (fun t ↦ g t k) x) :
    DifferentiableAt ℝ (fun t ↦ WithLp.toLp 2 (g t)) x :=
  ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.differentiableAt).comp x
    (differentiableAt_pi.mpr hg)

/-- `k`-th coordinate tangent vector `∂_k n` of `hedgehogUnitVecEven` (taking `0` at `k = 0`). -/
def hedgehogUnitVecEvenTangent (N : ℕ) (w : Fin N → ℤ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (k : Fin (2 * N)) : EuclideanSpace ℝ (Fin (2 * N)) :=
  if h0 : k.val = 0 then 0
  else if h : k.val < N then
    let a : Fin (N - 1) := ⟨k.val - 1, by omega⟩
    deriv (fun t ↦ hedgehogUnitVecEven N w (Function.update θ a t) φ) (θ a)
  else have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
    deriv (fun ψ ↦ hedgehogUnitVecEven N w θ (Function.update φ i ψ)) (φ i)

/-- Definitional unfolding of `hedgehogUnitVecEvenTangent`. -/
theorem hedgehogUnitVecEvenTangent_def (N : ℕ) (w : Fin N → ℤ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (k : Fin (2 * N)) :
    hedgehogUnitVecEvenTangent N w θ φ k =
      if h0 : k.val = 0 then 0
      else if h : k.val < N then let a : Fin (N - 1) := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ hedgehogUnitVecEven N w (Function.update θ a t) φ) (θ a)
      else have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
        deriv (fun ψ ↦ hedgehogUnitVecEven N w θ (Function.update φ i ψ)) (φ i) := by rfl

/-- `k`-th coordinate tangent vector `∂_k n` of `hedgehogUnitVecOdd` (taking `0` at `k = 0`). -/
def hedgehogUnitVecOddTangent (N : ℕ) (w : Fin N → ℤ) (θ : Fin N → ℝ)
    (φ : Fin N → ℝ) (k : Fin (2 * N + 1)) : EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  if h0 : k.val = 0 then 0
  else if h : k.val < N + 1 then
    let a : Fin N := ⟨k.val - 1, by omega⟩
    deriv (fun t ↦ hedgehogUnitVecOdd N w (Function.update θ a t) φ) (θ a)
  else have := k.isLt; let i : Fin N := ⟨k.val - (N + 1), by omega⟩
    deriv (fun ψ ↦ hedgehogUnitVecOdd N w θ (Function.update φ i ψ)) (φ i)

/-- Definitional unfolding of `hedgehogUnitVecOddTangent`. -/
theorem hedgehogUnitVecOddTangent_def (N : ℕ) (w : Fin N → ℤ) (θ : Fin N → ℝ)
    (φ : Fin N → ℝ) (k : Fin (2 * N + 1)) :
    hedgehogUnitVecOddTangent N w θ φ k =
      if h0 : k.val = 0 then 0
      else if h : k.val < N + 1 then let a : Fin N := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ hedgehogUnitVecOdd N w (Function.update θ a t) φ) (θ a)
      else have := k.isLt; let i : Fin N := ⟨k.val - (N + 1), by omega⟩
        deriv (fun ψ ↦ hedgehogUnitVecOdd N w θ (Function.update φ i ψ)) (φ i) := by rfl

/-- `k`-th coordinate tangent vector `∂_k φ` of `hedgehogFieldEven`. -/
def hedgehogFieldEvenTangent (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (k : Fin (2 * N)) :
    EuclideanSpace ℝ (Fin (2 * N + 1)) :=
  if h0 : k.val = 0 then deriv (fun s ↦ hedgehogFieldEven N ξ w s θ φ) r
  else if h : k.val < N then
    let a : Fin (N - 1) := ⟨k.val - 1, by omega⟩
    deriv (fun t ↦ hedgehogFieldEven N ξ w r (Function.update θ a t) φ) (θ a)
  else have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
    deriv (fun ψ ↦ hedgehogFieldEven N ξ w r θ (Function.update φ i ψ)) (φ i)

/-- Definitional unfolding of `hedgehogFieldEvenTangent`. -/
theorem hedgehogFieldEvenTangent_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (k : Fin (2 * N)) :
    hedgehogFieldEvenTangent N ξ w r θ φ k =
      if h0 : k.val = 0 then deriv (fun s ↦ hedgehogFieldEven N ξ w s θ φ) r
      else if h : k.val < N then let a : Fin (N - 1) := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ hedgehogFieldEven N ξ w r (Function.update θ a t) φ) (θ a)
      else have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
        deriv (fun ψ ↦ hedgehogFieldEven N ξ w r θ (Function.update φ i ψ)) (φ i) := by rfl

/-- `k`-th coordinate tangent vector `∂_k φ` of `hedgehogFieldOdd`. -/
def hedgehogFieldOddTangent (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) (k : Fin (2 * N + 1)) :
    EuclideanSpace ℝ (Fin (2 * N + 2)) :=
  if h0 : k.val = 0 then deriv (fun s ↦ hedgehogFieldOdd N ξ w s θ φ) r
  else if h : k.val < N + 1 then
    let a : Fin N := ⟨k.val - 1, by omega⟩
    deriv (fun t ↦ hedgehogFieldOdd N ξ w r (Function.update θ a t) φ) (θ a)
  else have := k.isLt; let i : Fin N := ⟨k.val - (N + 1), by omega⟩
    deriv (fun ψ ↦ hedgehogFieldOdd N ξ w r θ (Function.update φ i ψ)) (φ i)

/-- Definitional unfolding of `hedgehogFieldOddTangent`. -/
theorem hedgehogFieldOddTangent_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) (k : Fin (2 * N + 1)) :
    hedgehogFieldOddTangent N ξ w r θ φ k =
      if h0 : k.val = 0 then deriv (fun s ↦ hedgehogFieldOdd N ξ w s θ φ) r
      else if h : k.val < N + 1 then let a : Fin N := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ hedgehogFieldOdd N ξ w r (Function.update θ a t) φ) (θ a)
      else have := k.isLt; let i : Fin N := ⟨k.val - (N + 1), by omega⟩
        deriv (fun ψ ↦ hedgehogFieldOdd N ξ w r θ (Function.update φ i ψ)) (φ i) := by rfl

private lemma inner_finCons_smul_right {d : ℕ} (a₁ a₂ b₁ b₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) a₁ (fun k ↦ b₁ * u k)),
        WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) a₂ (fun k ↦ b₂ * v k))⟫_ℝ =
      a₁ * a₂ + b₁ * b₂ * ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Finset.mul_sum]
  congr 1; · ring
  · exact Finset.sum_congr rfl fun x _ ↦ by ring

private lemma deriv_finCons_radial {d : ℕ} (ξ : ℝ → ℝ) (r : ℝ) (hξ : DifferentiableAt ℝ ξ r)
    (n : EuclideanSpace ℝ (Fin d)) :
    deriv (fun s ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (Real.cos (ξ s))
      (fun k ↦ Real.sin (ξ s) * n k))) r =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-Real.sin (ξ r) * deriv ξ r)
        (fun k ↦ (Real.cos (ξ r) * deriv ξ r) * n k)) := by
  refine HasDerivAt.deriv (toLp_hasDerivAt (Fin.cases ?_ ?_))
  · simpa [Fin.cons_zero] using hξ.hasDerivAt.cos
  · intro j; simpa [Fin.cons_succ, mul_comm, mul_assoc] using (hξ.hasDerivAt.sin).mul_const (n j)

private lemma deriv_finCons_angular {d : ℕ} (c s : ℝ) (v : ℝ → EuclideanSpace ℝ (Fin d))
    {v' : EuclideanSpace ℝ (Fin d)} {x : ℝ} (hv : ∀ j, HasDerivAt (fun t ↦ v t j) (v' j) x) :
    deriv (fun t ↦ WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) c (fun k ↦ s * v t k))) x =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0 (fun k ↦ s * v' k)) := by
  refine HasDerivAt.deriv (toLp_hasDerivAt (Fin.cases ?_ ?_))
  · simpa [Fin.cons_zero] using hasDerivAt_const x c
  · intro j; simpa [Fin.cons_succ] using (hv j).const_mul s

private lemma polysphericalEven_apply_eq {N : ℕ} (r : ℝ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (k : Fin (2 * N)) :
    polysphericalEven N r θ φ k =
      r * polysphericalCosineEven N θ ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩ *
        (if k.val % 2 = 0 then Real.cos (φ ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩)
         else Real.sin (φ ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩)) := by
  let i : Fin N := ⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩
  split_ifs with hpar
  · conv_lhs => rw [show k = ⟨2 * i.val, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    rw [polysphericalEven_apply_even]
  · conv_lhs =>
      rw [show k = ⟨2 * i.val + 1, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    rw [polysphericalEven_apply_odd]

private lemma polysphericalOdd_apply_eq {N : ℕ} (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    {k : Fin (2 * N + 1)} (hk0 : k.val ≠ 0) :
    polysphericalOdd N r θ φ k =
      r * polysphericalCosineOdd N θ (⟨(k.val - 1) / 2, by omega⟩ : Fin N).succ *
        (if (k.val - 1) % 2 = 0 then Real.cos (φ ⟨(k.val - 1) / 2, by omega⟩)
         else Real.sin (φ ⟨(k.val - 1) / 2, by omega⟩)) := by
  let i : Fin N := ⟨(k.val - 1) / 2, by omega⟩
  split_ifs with hpar
  · conv_lhs =>
      rw [show k = ⟨2 * i.val + 1, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    rw [polysphericalOdd_apply_even]
  · conv_lhs =>
      rw [show k = ⟨2 * i.val + 2, by dsimp [i]; omega⟩ from Fin.ext (by dsimp [i]; omega)]
    rw [polysphericalOdd_apply_odd]

private lemma differentiableAt_polysphericalEven_polar {N : ℕ} (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (a : Fin (N - 1)) :
    DifferentiableAt ℝ (fun t ↦ polysphericalEven N 1 (Function.update θ a t) φ) (θ a) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by have := a.isLt; omega : N ≠ 0)
  simpa only [WithLp.toLp_ofLp] using toLp_differentiableAt fun k ↦ by
    simp_rw [polysphericalEven_apply_eq, one_mul, polysphericalCosineEven_succ]
    exact (hasDerivAt_hypersphericalDirection n θ a _).differentiableAt.mul_const _

private lemma differentiableAt_polysphericalEven_azimuth {N : ℕ} (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (i : Fin N) :
    DifferentiableAt ℝ (fun ψ ↦ polysphericalEven N 1 θ (Function.update φ i ψ)) (φ i) := by
  simpa only [WithLp.toLp_ofLp] using toLp_differentiableAt fun k ↦ by
    simp_rw [polysphericalEven_apply_eq, one_mul]
    by_cases hj : (⟨k.val / 2, Nat.div_lt_of_lt_mul k.isLt⟩ : Fin N) = i
    · simp only [hj, Function.update_self]; apply DifferentiableAt.const_mul
      split_ifs <;> [exact Real.differentiableAt_cos; exact Real.differentiableAt_sin]
    · simp_rw [Function.update_of_ne hj]; exact differentiableAt_const _

private lemma differentiableAt_polysphericalOdd_polar {N : ℕ} (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (a : Fin N) :
    DifferentiableAt ℝ (fun t ↦ polysphericalOdd N 1 (Function.update θ a t) φ) (θ a) := by
  simpa only [WithLp.toLp_ofLp] using toLp_differentiableAt fun k ↦ by
    by_cases hk0 : k.val = 0
    · simp_rw [show k = 0 from Fin.ext hk0, polysphericalOdd_apply_zero, one_mul,
        polysphericalCosineOdd_def]
      exact (hasDerivAt_hypersphericalDirection N θ a 0).differentiableAt
    · simp_rw [polysphericalOdd_apply_eq _ _ _ hk0, one_mul, polysphericalCosineOdd_def]
      exact (hasDerivAt_hypersphericalDirection N θ a _).differentiableAt.mul_const _

private lemma differentiableAt_polysphericalOdd_azimuth {N : ℕ} (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (i : Fin N) :
    DifferentiableAt ℝ (fun ψ ↦ polysphericalOdd N 1 θ (Function.update φ i ψ)) (φ i) := by
  simpa only [WithLp.toLp_ofLp] using toLp_differentiableAt fun k ↦ by
    by_cases hk0 : k.val = 0
    · simp_rw [show k = 0 from Fin.ext hk0, polysphericalOdd_apply_zero]
      exact differentiableAt_const _
    · simp_rw [polysphericalOdd_apply_eq _ θ _ hk0, one_mul]
      by_cases hj : (⟨(k.val - 1) / 2, by omega⟩ : Fin N) = i
      · simp only [hj, Function.update_self]; apply DifferentiableAt.const_mul
        split_ifs <;> [exact Real.differentiableAt_cos; exact Real.differentiableAt_sin]
      · simp_rw [Function.update_of_ne hj]; exact differentiableAt_const _

private lemma hasDerivAt_update_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (f : (Fin N → ℝ) → E) (w : Fin N → ℤ) (φ : Fin N → ℝ) (i : Fin N)
    (hf : DifferentiableAt ℝ (fun u ↦ f (Function.update (fun j ↦ (w j : ℝ) * φ j) i u))
      ((w i : ℝ) * φ i)) :
    HasDerivAt (fun ψ ↦ f (fun j ↦ (w j : ℝ) * Function.update φ i ψ j))
      ((w i : ℝ) • deriv (fun u ↦ f (Function.update (fun j ↦ (w j : ℝ) * φ j) i u))
        ((w i : ℝ) * φ i)) (φ i) := by
  refine (hf.hasDerivAt.scomp (φ i) (by simpa using (hasDerivAt_id (φ i)).const_mul (w i : ℝ)))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply]; congr 1; ext j; by_cases hj : j = i <;> simp [hj]

/-- Polar coordinate tangent vector of `hedgehogUnitVecEven` for `0 < k < N`. -/
theorem hedgehogUnitVecEvenTangent_polar {N : ℕ} (w : Fin N → ℤ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) {k : Fin (2 * N)} (hk0 : k.val ≠ 0) (hkN : k.val < N) :
    hedgehogUnitVecEvenTangent N w θ φ k =
      deriv (fun t ↦ polysphericalEven N 1 (Function.update θ ⟨k.val - 1, by omega⟩ t)
        (fun j ↦ (w j : ℝ) * φ j)) (θ ⟨k.val - 1, by omega⟩) := by
  simp only [hedgehogUnitVecEvenTangent_def, hk0, hkN, ↓reduceDIte, hedgehogUnitVecEven]

/-- Azimuthal coordinate tangent vector of `hedgehogUnitVecEven` for `N ≤ k < 2 * N`. -/
theorem hedgehogUnitVecEvenTangent_azimuth {N : ℕ} (w : Fin N → ℤ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) {k : Fin (2 * N)} (hkN : ¬ k.val < N) :
    have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
    hedgehogUnitVecEvenTangent N w θ φ k =
      (w i : ℝ) • deriv (fun u ↦ polysphericalEven N 1 θ
        (Function.update (fun j ↦ (w j : ℝ) * φ j) i u)) ((w i : ℝ) * φ i) := by
  have hk0 : k.val ≠ 0 := by omega
  have := k.isLt; simp only [hedgehogUnitVecEvenTangent_def, hk0, hkN, ↓reduceDIte]
  exact (hasDerivAt_update_scale (polysphericalEven N 1 θ) w φ ⟨k.val - N, by omega⟩
    (differentiableAt_polysphericalEven_azimuth θ _ _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.deriv

/-- Polar coordinate tangent vector of `hedgehogUnitVecOdd` for `0 < k < N + 1`. -/
theorem hedgehogUnitVecOddTangent_polar {N : ℕ} (w : Fin N → ℤ) (θ : Fin N → ℝ)
    (φ : Fin N → ℝ) {k : Fin (2 * N + 1)} (hk0 : k.val ≠ 0) (hkN : k.val < N + 1) :
    hedgehogUnitVecOddTangent N w θ φ k =
      deriv (fun t ↦ polysphericalOdd N 1 (Function.update θ ⟨k.val - 1, by omega⟩ t)
        (fun j ↦ (w j : ℝ) * φ j)) (θ ⟨k.val - 1, by omega⟩) := by
  simp only [hedgehogUnitVecOddTangent_def, hk0, hkN, ↓reduceDIte, hedgehogUnitVecOdd]

/-- Azimuthal coordinate tangent vector of `hedgehogUnitVecOdd` for `N + 1 ≤ k < 2 * N + 1`. -/
theorem hedgehogUnitVecOddTangent_azimuth {N : ℕ} (w : Fin N → ℤ) (θ : Fin N → ℝ)
    (φ : Fin N → ℝ) {k : Fin (2 * N + 1)} (hkN : ¬ k.val < N + 1) :
    have := k.isLt; let i : Fin N := ⟨k.val - (N + 1), by omega⟩
    hedgehogUnitVecOddTangent N w θ φ k =
      (w i : ℝ) • deriv (fun u ↦ polysphericalOdd N 1 θ
        (Function.update (fun j ↦ (w j : ℝ) * φ j) i u)) ((w i : ℝ) * φ i) := by
  have hk0 : k.val ≠ 0 := by omega
  have := k.isLt; simp only [hedgehogUnitVecOddTangent_def, hk0, hkN, ↓reduceDIte]
  exact (hasDerivAt_update_scale (polysphericalOdd N 1 θ) w φ ⟨k.val - (N + 1), by omega⟩
    (differentiableAt_polysphericalOdd_azimuth θ _ _)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl) |>.deriv

/-- Coordinate tangent inner products of `hedgehogUnitVecEven`: off-diagonal entries vanish,
`k = 0` is `0`, polar directions give `∏_{c < a} sin² θ_c`, and azimuthal directions give
`w_i² μ_i²`. -/
theorem inner_hedgehogUnitVecEvenTangent (N : ℕ) (w : Fin N → ℤ) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) (k l : Fin (2 * N)) :
    ⟪hedgehogUnitVecEvenTangent N w θ φ k, hedgehogUnitVecEvenTangent N w θ φ l⟫_ℝ =
      if k = l then
        if h0 : k.val = 0 then 0
        else if h : k.val < N then
          ∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2
        else have := k.isLt
          (w ⟨k.val - N, by omega⟩ : ℝ) ^ 2 *
            polysphericalCosineEven N θ ⟨k.val - N, by omega⟩ ^ 2
      else 0 := by
  wlog hkl_le : k.val ≤ l.val generalizing k l
  · rw [real_inner_comm, this l k (Nat.le_of_not_ge hkl_le)]
    by_cases h : k = l <;> simp_all [Ne.symm]
  have := k.isLt; have := l.isLt
  by_cases hk0 : k.val = 0
  · simp only [hedgehogUnitVecEvenTangent_def, hk0, ↓reduceDIte, inner_zero_left]
    split_ifs <;> simp_all
  · have hl0 : l.val ≠ 0 := by omega
    by_cases hkN : k.val < N <;> by_cases hlN : l.val < N
    · rw [hedgehogUnitVecEvenTangent_polar w θ φ hk0 hkN,
        hedgehogUnitVecEvenTangent_polar w θ φ hl0 hlN, inner_deriv_polysphericalEven_polar]
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, hk0, ↓reduceDIte, hkN, one_pow, one_mul]
        exact Finset.prod_congr (by ext c; simp [Fin.lt_def]) fun _ _ ↦ rfl
      · simp [hkl, show (⟨k.val - 1, by omega⟩ : Fin (N - 1)) ≠ ⟨l.val - 1, by omega⟩ by
          simp [Fin.ext_iff]; omega]
    · have hne : k ≠ l := fun h ↦ hlN (h ▸ hkN)
      simp [hedgehogUnitVecEvenTangent_polar w θ φ hk0 hkN,
        hedgehogUnitVecEvenTangent_azimuth w θ φ hlN, real_inner_smul_right,
        inner_deriv_polysphericalEven_polar_azimuth, hne]
    · omega
    · rw [hedgehogUnitVecEvenTangent_azimuth w θ φ hkN,
        hedgehogUnitVecEvenTangent_azimuth w θ φ hlN, real_inner_smul_left,
        real_inner_smul_right, inner_deriv_polysphericalEven_azimuth]
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, hk0, ↓reduceDIte, hkN, one_pow, one_mul]; ring
      · simp [hkl, show (⟨k.val - N, by omega⟩ : Fin N) ≠ ⟨l.val - N, by omega⟩ by
          simp [Fin.ext_iff]; omega]

/-- Coordinate tangent inner products of `hedgehogUnitVecOdd`: off-diagonal entries vanish,
`k = 0` is `0`, polar directions give `∏_{c < a} sin² θ_c`, and azimuthal directions give
`w_i² μ_{i+1}²`. -/
theorem inner_hedgehogUnitVecOddTangent (N : ℕ) (w : Fin N → ℤ) (θ : Fin N → ℝ)
    (φ : Fin N → ℝ) (k l : Fin (2 * N + 1)) :
    ⟪hedgehogUnitVecOddTangent N w θ φ k, hedgehogUnitVecOddTangent N w θ φ l⟫_ℝ =
      if k = l then
        if h0 : k.val = 0 then 0
        else if h : k.val < N + 1 then
          ∏ c : Fin N with c.val < k.val - 1, Real.sin (θ c) ^ 2
        else have := k.isLt
          (w ⟨k.val - (N + 1), by omega⟩ : ℝ) ^ 2 *
            polysphericalCosineOdd N θ ⟨k.val - (N + 1) + 1, by omega⟩ ^ 2
      else 0 := by
  wlog hkl_le : k.val ≤ l.val generalizing k l
  · rw [real_inner_comm, this l k (Nat.le_of_not_ge hkl_le)]
    by_cases h : k = l <;> simp_all [Ne.symm]
  have := k.isLt; have := l.isLt
  by_cases hk0 : k.val = 0
  · simp only [hedgehogUnitVecOddTangent_def, hk0, ↓reduceDIte, inner_zero_left]
    split_ifs <;> simp_all
  · have hl0 : l.val ≠ 0 := by omega
    by_cases hkN : k.val < N + 1 <;> by_cases hlN : l.val < N + 1
    · rw [hedgehogUnitVecOddTangent_polar w θ φ hk0 hkN,
        hedgehogUnitVecOddTangent_polar w θ φ hl0 hlN, inner_deriv_polysphericalOdd_polar]
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, hk0, ↓reduceDIte, hkN, one_pow, one_mul]
        exact Finset.prod_congr (by ext c; simp [Fin.lt_def]) fun _ _ ↦ rfl
      · simp [hkl, show (⟨k.val - 1, by omega⟩ : Fin N) ≠ ⟨l.val - 1, by omega⟩ by
          simp [Fin.ext_iff]; omega]
    · have hne : k ≠ l := fun h ↦ hlN (h ▸ hkN)
      simp [hedgehogUnitVecOddTangent_polar w θ φ hk0 hkN,
        hedgehogUnitVecOddTangent_azimuth w θ φ hlN, real_inner_smul_right,
        inner_deriv_polysphericalOdd_polar_azimuth, hne]
    · omega
    · rw [hedgehogUnitVecOddTangent_azimuth w θ φ hkN,
        hedgehogUnitVecOddTangent_azimuth w θ φ hlN, real_inner_smul_left,
        real_inner_smul_right, inner_deriv_polysphericalOdd_azimuth]
      by_cases hkl : k = l
      · subst hkl; simp only [↓reduceIte, hk0, ↓reduceDIte, hkN, one_pow, one_mul]
        rw [show (⟨k.val - (N + 1), by omega⟩ : Fin N).succ =
          ⟨k.val - (N + 1) + 1, by omega⟩ from Fin.ext rfl]; ring
      · simp [hkl, show (⟨k.val - (N + 1), by omega⟩ : Fin N) ≠ ⟨l.val - (N + 1), by omega⟩ by
          simp [Fin.ext_iff]; omega]

private lemma inner_self_eq_zero_of_hasDerivAt_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : ℝ → E} {f' : E} {x : ℝ}
    (hf : HasDerivAt f f' x) (hnorm : ∀ t, ‖f t‖ ^ 2 = 1) : ⟪f x, f'⟫_ℝ = 0 := by
  have h1 := hf.inner ℝ hf
  rw [show (fun t ↦ ⟪f t, f t⟫_ℝ) = fun _ ↦ (1 : ℝ) by ext t; simp [hnorm]] at h1
  linarith [(hasDerivAt_const x (1 : ℝ)).unique h1, real_inner_comm (f x) f']

private lemma inner_hedgehogUnitVecEven_tangent {N : ℕ} (hN : 1 ≤ N) (w : Fin N → ℤ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (k : Fin (2 * N)) :
    ⟪hedgehogUnitVecEven N w θ φ, hedgehogUnitVecEvenTangent N w θ φ k⟫_ℝ = 0 := by
  have := k.isLt; by_cases h0 : k.val = 0; · simp [hedgehogUnitVecEvenTangent_def, h0]
  by_cases hlt : k.val < N
  · rw [hedgehogUnitVecEvenTangent_polar w θ φ h0 hlt, hedgehogUnitVecEven_def]
    simpa only [Function.update_eq_self] using inner_self_eq_zero_of_hasDerivAt_norm_sq
      (differentiableAt_polysphericalEven_polar θ _ ⟨k.val - 1, by omega⟩).hasDerivAt
      (fun t ↦ by simpa only [one_pow] using
        norm_sq_polysphericalEven hN 1 (Function.update θ _ t) _)
  · rw [hedgehogUnitVecEvenTangent_azimuth w θ φ hlt, hedgehogUnitVecEven_def]
    simpa only [Function.update_eq_self] using inner_self_eq_zero_of_hasDerivAt_norm_sq
      (hasDerivAt_update_scale (polysphericalEven N 1 θ) w φ ⟨k.val - N, by omega⟩
        (differentiableAt_polysphericalEven_azimuth θ _ _))
      (fun ψ ↦ by simpa only [one_pow] using norm_sq_polysphericalEven hN 1 θ _)

private lemma inner_hedgehogUnitVecOdd_tangent (N : ℕ) (w : Fin N → ℤ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) (k : Fin (2 * N + 1)) :
    ⟪hedgehogUnitVecOdd N w θ φ, hedgehogUnitVecOddTangent N w θ φ k⟫_ℝ = 0 := by
  have := k.isLt; by_cases h0 : k.val = 0; · simp [hedgehogUnitVecOddTangent_def, h0]
  by_cases hlt : k.val < N + 1
  · rw [hedgehogUnitVecOddTangent_polar w θ φ h0 hlt, hedgehogUnitVecOdd_def]
    simpa only [Function.update_eq_self] using inner_self_eq_zero_of_hasDerivAt_norm_sq
      (differentiableAt_polysphericalOdd_polar θ _ ⟨k.val - 1, by omega⟩).hasDerivAt
      (fun t ↦ by simpa only [one_pow] using
        norm_sq_polysphericalOdd N 1 (Function.update θ _ t) _)
  · rw [hedgehogUnitVecOddTangent_azimuth w θ φ hlt, hedgehogUnitVecOdd_def]
    simpa only [Function.update_eq_self] using inner_self_eq_zero_of_hasDerivAt_norm_sq
      (hasDerivAt_update_scale (polysphericalOdd N 1 θ) w φ ⟨k.val - (N + 1), by omega⟩
        (differentiableAt_polysphericalOdd_azimuth θ _ _))
      (fun ψ ↦ by simpa only [one_pow] using norm_sq_polysphericalOdd N 1 θ _)

private lemma hasDerivAt_coord {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    {f' : EuclideanSpace ℝ (Fin d)} {x : ℝ} (hf : HasDerivAt f f' x) (j : Fin d) :
    HasDerivAt (fun t ↦ f t j) (f' j) x := by
  simpa [Function.comp_def] using (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt x hf

/-- Radial tangent vector `k = 0` of `hedgehogFieldEven`. -/
theorem hedgehogFieldEvenTangent_zero {N : ℕ} {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {r : ℝ} (hξ : DifferentiableAt ℝ ξ r) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    {k : Fin (2 * N)} (hk : k.val = 0) :
    hedgehogFieldEvenTangent N ξ w r θ φ k =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-Real.sin (ξ r) * deriv ξ r)
        (fun j ↦ (Real.cos (ξ r) * deriv ξ r) * hedgehogUnitVecEven N w θ φ j)) := by
  simp only [hedgehogFieldEvenTangent_def, hk, ↓reduceDIte, hedgehogFieldEven_def]
  exact deriv_finCons_radial ξ r hξ (hedgehogUnitVecEven N w θ φ)

/-- Angular tangent vector `k ≠ 0` of `hedgehogFieldEven`. -/
theorem hedgehogFieldEvenTangent_pos {N : ℕ} (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (r : ℝ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) {k : Fin (2 * N)} (hk : k.val ≠ 0) :
    hedgehogFieldEvenTangent N ξ w r θ φ k =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0
        (fun j ↦ Real.sin (ξ r) * hedgehogUnitVecEvenTangent N w θ φ k j)) := by
  have := k.isLt; simp only [hedgehogFieldEvenTangent_def, hk, ↓reduceDIte]
  split_ifs with hlt
  · rw [hedgehogUnitVecEvenTangent_polar w θ φ hk hlt]; simp_rw [hedgehogFieldEven_def,
      hedgehogUnitVecEven_def]
    exact deriv_finCons_angular _ _ _ (hasDerivAt_coord
      (differentiableAt_polysphericalEven_polar θ _ ⟨k.val - 1, by omega⟩).hasDerivAt)
  · rw [hedgehogUnitVecEvenTangent_azimuth w θ φ hlt]; simp_rw [hedgehogFieldEven_def,
      hedgehogUnitVecEven_def]
    exact deriv_finCons_angular _ _ _ (hasDerivAt_coord (hasDerivAt_update_scale
      (polysphericalEven N 1 θ) w φ ⟨k.val - N, by omega⟩
      (differentiableAt_polysphericalEven_azimuth θ _ _)))

/-- Radial tangent vector `k = 0` of `hedgehogFieldOdd`. -/
theorem hedgehogFieldOddTangent_zero {N : ℕ} {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {r : ℝ} (hξ : DifferentiableAt ℝ ξ r) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    {k : Fin (2 * N + 1)} (hk : k.val = 0) :
    hedgehogFieldOddTangent N ξ w r θ φ k =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-Real.sin (ξ r) * deriv ξ r)
        (fun j ↦ (Real.cos (ξ r) * deriv ξ r) * hedgehogUnitVecOdd N w θ φ j)) := by
  simp only [hedgehogFieldOddTangent_def, hk, ↓reduceDIte, hedgehogFieldOdd_def]
  exact deriv_finCons_radial ξ r hξ (hedgehogUnitVecOdd N w θ φ)

/-- Angular tangent vector `k ≠ 0` of `hedgehogFieldOdd`. -/
theorem hedgehogFieldOddTangent_pos {N : ℕ} (ξ : ℝ → ℝ) (w : Fin N → ℤ)
    (r : ℝ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) {k : Fin (2 * N + 1)} (hk : k.val ≠ 0) :
    hedgehogFieldOddTangent N ξ w r θ φ k =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0
        (fun j ↦ Real.sin (ξ r) * hedgehogUnitVecOddTangent N w θ φ k j)) := by
  have := k.isLt; simp only [hedgehogFieldOddTangent_def, hk, ↓reduceDIte]
  split_ifs with hlt
  · rw [hedgehogUnitVecOddTangent_polar w θ φ hk hlt]; simp_rw [hedgehogFieldOdd_def,
      hedgehogUnitVecOdd_def]
    exact deriv_finCons_angular _ _ _ (hasDerivAt_coord
      (differentiableAt_polysphericalOdd_polar θ _ ⟨k.val - 1, by omega⟩).hasDerivAt)
  · rw [hedgehogUnitVecOddTangent_azimuth w θ φ hlt]; simp_rw [hedgehogFieldOdd_def,
      hedgehogUnitVecOdd_def]
    exact deriv_finCons_angular _ _ _ (hasDerivAt_coord (hasDerivAt_update_scale
      (polysphericalOdd N 1 θ) w φ ⟨k.val - (N + 1), by omega⟩
      (differentiableAt_polysphericalOdd_azimuth θ _ _)))

private lemma inner_finCons_hedgehogFieldTangent {d : ℕ} {ξ : ℝ → ℝ} {r : ℝ}
    (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ ^ 2 = 1)
    (cols : Fin d → EuclideanSpace ℝ (Fin (d + 1))) (nt : Fin d → EuclideanSpace ℝ (Fin d))
    (h0 : ∀ {k : Fin d}, k.val = 0 → cols k =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) (-Real.sin (ξ r) * deriv ξ r)
        (fun j ↦ (Real.cos (ξ r) * deriv ξ r) * n j)))
    (hpos : ∀ {k : Fin d}, k.val ≠ 0 → cols k =
      WithLp.toLp 2 (Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ Real.sin (ξ r) * nt k j)))
    (horth : ∀ k, ⟪n, nt k⟫_ℝ = 0)
    (htan : ∀ k l, k ≠ l → ⟪nt k, nt l⟫_ℝ = 0) (k l : Fin d) :
    ⟪cols k, cols l⟫_ℝ = if k = l then
        if k.val = 0 then deriv ξ r ^ 2 else Real.sin (ξ r) ^ 2 * ⟪nt k, nt k⟫_ℝ
      else 0 := by
  by_cases hk0 : k.val = 0 <;> by_cases hl0 : l.val = 0
  · obtain rfl : k = l := Fin.ext (hk0.trans hl0.symm)
    simp only [↓reduceIte, hk0]; rw [h0 hk0, inner_finCons_smul_right,
      real_inner_self_eq_norm_sq, hn, mul_one]
    linear_combination deriv ξ r ^ 2 * Real.sin_sq_add_cos_sq (ξ r)
  · have hne : k ≠ l := fun h ↦ hl0 (h ▸ hk0)
    simp [hne, h0 hk0, hpos hl0, inner_finCons_smul_right, horth l]
  · have hne : k ≠ l := fun h ↦ hk0 (h ▸ hl0)
    simp [hne, real_inner_comm, h0 hl0, hpos hk0, inner_finCons_smul_right, horth k]
  · rw [hpos hk0, hpos hl0, inner_finCons_smul_right]
    by_cases hkl : k = l
    · subst hkl; simp only [↓reduceIte, hk0]; ring
    · simp [hkl, htan k l hkl]

/-- Coordinate tangent inner products of `hedgehogFieldEven`: off-diagonal entries vanish,
`k = 0` gives `ξ'(r)^2`, and `k ≥ 1` gives `sin²(ξ r) * ⟪∂_k n, ∂_k n⟫`. -/
theorem inner_hedgehogFieldEvenTangent (N : ℕ) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {r : ℝ} (hξ : DifferentiableAt ℝ ξ r) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (k l : Fin (2 * N)) :
    ⟪hedgehogFieldEvenTangent N ξ w r θ φ k, hedgehogFieldEvenTangent N ξ w r θ φ l⟫_ℝ =
      if k = l then
        if k.val = 0 then deriv ξ r ^ 2
        else Real.sin (ξ r) ^ 2 *
          ⟪hedgehogUnitVecEvenTangent N w θ φ k, hedgehogUnitVecEvenTangent N w θ φ k⟫_ℝ
      else 0 := by
  have hN : 1 ≤ N := by have := k.isLt; omega
  exact inner_finCons_hedgehogFieldTangent (hedgehogUnitVecEven N w θ φ)
    (norm_sq_hedgehogUnitVecEven hN w θ φ) (hedgehogFieldEvenTangent N ξ w r θ φ)
    (hedgehogUnitVecEvenTangent N w θ φ) (fun hk ↦ hedgehogFieldEvenTangent_zero w hξ θ φ hk)
    (fun hk ↦ hedgehogFieldEvenTangent_pos ξ w r θ φ hk)
    (inner_hedgehogUnitVecEven_tangent hN w θ φ)
    (fun a b hab ↦ by simp [inner_hedgehogUnitVecEvenTangent, hab]) k l

/-- Coordinate tangent inner products of `hedgehogFieldOdd`: off-diagonal entries vanish,
`k = 0` gives `ξ'(r)^2`, and `k ≥ 1` gives `sin²(ξ r) * ⟪∂_k n, ∂_k n⟫`. -/
theorem inner_hedgehogFieldOddTangent (N : ℕ) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {r : ℝ} (hξ : DifferentiableAt ℝ ξ r) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (k l : Fin (2 * N + 1)) :
    ⟪hedgehogFieldOddTangent N ξ w r θ φ k, hedgehogFieldOddTangent N ξ w r θ φ l⟫_ℝ =
      if k = l then
        if k.val = 0 then deriv ξ r ^ 2
        else Real.sin (ξ r) ^ 2 *
          ⟪hedgehogUnitVecOddTangent N w θ φ k, hedgehogUnitVecOddTangent N w θ φ k⟫_ℝ
      else 0 :=
  inner_finCons_hedgehogFieldTangent (hedgehogUnitVecOdd N w θ φ)
    (norm_sq_hedgehogUnitVecOdd N w θ φ) (hedgehogFieldOddTangent N ξ w r θ φ)
    (hedgehogUnitVecOddTangent N w θ φ) (fun hk ↦ hedgehogFieldOddTangent_zero w hξ θ φ hk)
    (fun hk ↦ hedgehogFieldOddTangent_pos ξ w r θ φ hk) (inner_hedgehogUnitVecOdd_tangent N w θ φ)
    (fun a b hab ↦ by simp [inner_hedgehogUnitVecOddTangent, hab]) k l

/-- Coordinate Jacobian matrix `J a k = (∂_k φ) a` of `hedgehogFieldEven`. -/
def hedgehogJacobianEven (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N)) ℝ :=
  Matrix.of fun a k ↦ hedgehogFieldEvenTangent N ξ w r θ φ k a

/-- Definitional unfolding of `hedgehogJacobianEven`. -/
theorem hedgehogJacobianEven_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    hedgehogJacobianEven N ξ w r θ φ =
      Matrix.of fun a k ↦ hedgehogFieldEvenTangent N ξ w r θ φ k a := by rfl

/-- Entry formula for `hedgehogJacobianEven`. -/
@[simp] theorem hedgehogJacobianEven_apply (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (a : Fin (2 * N + 1)) (k : Fin (2 * N)) :
    hedgehogJacobianEven N ξ w r θ φ a k = hedgehogFieldEvenTangent N ξ w r θ φ k a := by rfl

/-- Coordinate Jacobian matrix `J a k = (∂_k φ) a` of `hedgehogFieldOdd`. -/
def hedgehogJacobianOdd (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) : Matrix (Fin (2 * N + 2)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun a k ↦ hedgehogFieldOddTangent N ξ w r θ φ k a

/-- Definitional unfolding of `hedgehogJacobianOdd`. -/
theorem hedgehogJacobianOdd_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    hedgehogJacobianOdd N ξ w r θ φ =
      Matrix.of fun a k ↦ hedgehogFieldOddTangent N ξ w r θ φ k a := by rfl

/-- Entry formula for `hedgehogJacobianOdd`. -/
@[simp] theorem hedgehogJacobianOdd_apply (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) (a : Fin (2 * N + 2)) (k : Fin (2 * N + 1)) :
    hedgehogJacobianOdd N ξ w r θ φ a k = hedgehogFieldOddTangent N ξ w r θ φ k a := by rfl

/-- Strain-tensor eigenvalues (eq. (182) of `arXiv:2108.08694v3`) in even spatial dimension `2 * N`:
`(ξ')²`, `sin² ξ / r²` (`N - 1` times), and `w_k² sin² ξ / r²` (`k : Fin N`). -/
def hedgehogStrainEigenvaluesEven (N : ℕ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) : Fin (2 * N) → ℝ :=
  fun k ↦ if h0 : k.val = 0 then xiDeriv ^ 2 else if h : k.val < N then sinDivR ^ 2
    else have := k.isLt; (w ⟨k.val - N, by omega⟩ : ℝ) ^ 2 * sinDivR ^ 2

/-- Definitional unfolding of `hedgehogStrainEigenvaluesEven`. -/
theorem hedgehogStrainEigenvaluesEven_def (N : ℕ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR = fun k ↦
      if h0 : k.val = 0 then xiDeriv ^ 2 else if h : k.val < N then sinDivR ^ 2
      else have := k.isLt; (w ⟨k.val - N, by omega⟩ : ℝ) ^ 2 * sinDivR ^ 2 := by rfl

/-- Entry formula for `hedgehogStrainEigenvaluesEven`. -/
@[simp] theorem hedgehogStrainEigenvaluesEven_apply (N : ℕ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ)
    (k : Fin (2 * N)) :
    hedgehogStrainEigenvaluesEven N w xiDeriv sinDivR k =
      if h0 : k.val = 0 then xiDeriv ^ 2 else if h : k.val < N then sinDivR ^ 2
      else have := k.isLt; (w ⟨k.val - N, by omega⟩ : ℝ) ^ 2 * sinDivR ^ 2 := by rfl

/-- Strain-tensor eigenvalues (eq. (178) of `arXiv:2108.08694v3`) in odd spatial dimension
`2 * N + 1`: `(ξ')²`, `sin² ξ / r²` (`N` times), and `w_k² sin² ξ / r²` (`k : Fin N`). -/
def hedgehogStrainEigenvaluesOdd (N : ℕ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    Fin (2 * N + 1) → ℝ :=
  fun k ↦ if h0 : k.val = 0 then xiDeriv ^ 2 else if h : k.val < N + 1 then sinDivR ^ 2
    else have := k.isLt; (w ⟨k.val - (N + 1), by omega⟩ : ℝ) ^ 2 * sinDivR ^ 2

/-- Definitional unfolding of `hedgehogStrainEigenvaluesOdd`. -/
theorem hedgehogStrainEigenvaluesOdd_def (N : ℕ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ) :
    hedgehogStrainEigenvaluesOdd N w xiDeriv sinDivR = fun k ↦
      if h0 : k.val = 0 then xiDeriv ^ 2 else if h : k.val < N + 1 then sinDivR ^ 2
      else have := k.isLt; (w ⟨k.val - (N + 1), by omega⟩ : ℝ) ^ 2 * sinDivR ^ 2 := by rfl

/-- Entry formula for `hedgehogStrainEigenvaluesOdd`. -/
@[simp] theorem hedgehogStrainEigenvaluesOdd_apply (N : ℕ) (w : Fin N → ℤ) (xiDeriv sinDivR : ℝ)
    (k : Fin (2 * N + 1)) :
    hedgehogStrainEigenvaluesOdd N w xiDeriv sinDivR k =
      if h0 : k.val = 0 then xiDeriv ^ 2 else if h : k.val < N + 1 then sinDivR ^ 2
      else have := k.isLt; (w ⟨k.val - (N + 1), by omega⟩ : ℝ) ^ 2 * sinDivR ^ 2 := by rfl

private lemma metricStrainTensor_of_orthogonal_cols {d : ℕ}
    (cols : Fin d → EuclideanSpace ℝ (Fin (d + 1))) (gInv diagNorm lam : Fin d → ℝ)
    (hg_nn : ∀ k, 0 ≤ gInv k)
    (horth : ∀ k l, ⟪cols k, cols l⟫_ℝ = if k = l then diagNorm k else 0)
    (hdiag : ∀ k, gInv k * diagNorm k = lam k) :
    metricStrainTensor (Matrix.of fun a k ↦ cols k a) gInv = Matrix.diagonal lam := by
  ext k l; by_cases hkl : k = l
  · subst hkl
    rw [metricStrainTensor_diag _ hg_nn k, Matrix.diagonal_apply_eq, Matrix.rightCauchyGreen_apply]
    simp_rw [Matrix.of_apply]
    rw [show (∑ a : Fin (d + 1), cols k a * cols k a) = ⟪cols k, cols k⟫_ℝ by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun a _ ↦ by simp [← sq],
      horth k k, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, hdiag k]
  · rw [Matrix.diagonal_apply_ne _ hkl, metricStrainTensor_apply]; simp_rw [Matrix.of_apply]
    rw [show (∑ a : Fin (d + 1), cols k a * cols l a * Real.sqrt (gInv k) * Real.sqrt (gInv l)) =
        Real.sqrt (gInv k) * Real.sqrt (gInv l) * ⟪cols k, cols l⟫_ℝ by
      rw [PiLp.inner_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [RCLike.inner_apply]; ring,
      horth k l, ite_eq_right_iff.mpr fun h ↦ (hkl h).elim, mul_zero]

/-- On the regular locus in even spatial dimension `2 * N`, for any inverse diagonal metric `gInv`
matching the polyspherical inverse metric `g^{kk}`, `metricStrainTensor` of the hedgehog Jacobian
is diagonal with eigenvalues `hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r)`
(eq. (182)). -/
theorem metricStrainTensor_hedgehogJacobianEven_of_inv {N : ℕ} {ξ : ℝ → ℝ} {w : Fin N → ℤ}
    {r : ℝ} {θ : Fin (N - 1) → ℝ} (φ : Fin N → ℝ) {gInv : Fin (2 * N) → ℝ}
    (hg : ∀ k : Fin (2 * N), gInv k =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N then
         r ^ 2 * ∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else
         have := k.isLt
         r ^ 2 * polysphericalCosineEven N θ ⟨k.val - N, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    metricStrainTensor (hedgehogJacobianEven N ξ w r θ φ) gInv =
      Matrix.diagonal (hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r)) := by
  rw [hedgehogJacobianEven_def]
  refine metricStrainTensor_of_orthogonal_cols (hedgehogFieldEvenTangent N ξ w r θ φ) gInv
    (fun k ↦ if k.val = 0 then deriv ξ r ^ 2 else Real.sin (ξ r) ^ 2 *
      ⟪hedgehogUnitVecEvenTangent N w θ φ k, hedgehogUnitVecEvenTangent N w θ φ k⟫_ℝ) _
    (fun k ↦ by rw [hg k]; split_ifs <;> positivity)
    (inner_hedgehogFieldEvenTangent N w hξ θ φ) fun k ↦ ?_
  simp only [hg k, inner_hedgehogUnitVecEvenTangent, ↓reduceIte,
    hedgehogStrainEigenvaluesEven_apply]
  have := k.isLt; split_ifs with h0 hlt
  · simp
  · have hP : (∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun c _ ↦ pow_ne_zero 2 (hsin c)
    field_simp [hr, hP]
  · have hμ := polysphericalCosineEven_ne_zero θ hsin hcos ⟨k.val - N, by omega⟩
    field_simp [hr, hμ]

/-- On the regular locus in odd spatial dimension `2 * N + 1`, for any inverse diagonal metric
`gInv` matching the polyspherical inverse metric `g^{kk}`, `metricStrainTensor` of the hedgehog
Jacobian is diagonal with eigenvalues
`hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r)` (eq. (178)). -/
theorem metricStrainTensor_hedgehogJacobianOdd_of_inv {N : ℕ} {ξ : ℝ → ℝ} {w : Fin N → ℤ}
    {r : ℝ} {θ : Fin N → ℝ} (φ : Fin N → ℝ) {gInv : Fin (2 * N + 1) → ℝ}
    (hg : ∀ k : Fin (2 * N + 1), gInv k =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N + 1 then
         r ^ 2 * ∏ c : Fin N with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else
         have := k.isLt
         r ^ 2 * polysphericalCosineOdd N θ ⟨k.val - (N + 1) + 1, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    metricStrainTensor (hedgehogJacobianOdd N ξ w r θ φ) gInv =
      Matrix.diagonal (hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r)) := by
  rw [hedgehogJacobianOdd_def]
  refine metricStrainTensor_of_orthogonal_cols (hedgehogFieldOddTangent N ξ w r θ φ) gInv
    (fun k ↦ if k.val = 0 then deriv ξ r ^ 2 else Real.sin (ξ r) ^ 2 *
      ⟪hedgehogUnitVecOddTangent N w θ φ k, hedgehogUnitVecOddTangent N w θ φ k⟫_ℝ) _
    (fun k ↦ by rw [hg k]; split_ifs <;> positivity)
    (inner_hedgehogFieldOddTangent N w hξ θ φ) fun k ↦ ?_
  simp only [hg k, inner_hedgehogUnitVecOddTangent, ↓reduceIte, hedgehogStrainEigenvaluesOdd_apply]
  have := k.isLt; split_ifs with h0 hlt
  · simp
  · have hP : (∏ c : Fin N with c.val < k.val - 1, Real.sin (θ c) ^ 2) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun c _ ↦ pow_ne_zero 2 (hsin c)
    field_simp [hr, hP]
  · have hidx : (⟨k.val - (N + 1) + 1, by omega⟩ : Fin (N + 1)) =
        (⟨k.val - (N + 1), by omega⟩ : Fin N).succ := Fin.ext rfl
    have hμ := polysphericalCosineOdd_succ_ne_zero θ hsin hcos ⟨k.val - (N + 1), by omega⟩
    rw [hidx]; field_simp [hr, hμ]

private lemma esymm_eigenvalues_rightCauchyGreen_of_eq_diagonal {d : ℕ}
    (J : Matrix (Fin (d + 1)) (Fin d) ℝ) (lam : Fin d → ℝ)
    (hdiag : Matrix.rightCauchyGreen J = Matrix.diagonal lam) {n : ℕ} (hn : n ≤ d) :
    (MvPolynomial.esymm (Fin d) ℝ n).eval
        (Matrix.isHermitian_rightCauchyGreen J).eigenvalues =
      (MvPolynomial.esymm (Fin d) ℝ n).eval lam := by
  rw [(Matrix.isHermitian_rightCauchyGreen J).esymm_eigenvalues_eq_sum_principalMinors n
    (by simpa [Fintype.card_fin] using hn), hdiag]
  simp only [MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [show (Matrix.diagonal lam).submatrix (Subtype.val : S → Fin d) (Subtype.val : S → Fin d) =
      Matrix.diagonal (fun x : S ↦ lam x.1) from by
        ext i j; by_cases hij : i = j <;> simp [hij, Subtype.val_injective.ne],
    Matrix.det_diagonal, Finset.prod_coe_sort S lam]

/-- Elementary symmetric polynomials of the eigenvalues of the metric-weighted hedgehog strain
tensor in even dimension `2 * N` equal those of `hedgehogStrainEigenvaluesEven`. -/
theorem esymm_eigenvalues_hedgehogEven_of_inv {N n : ℕ} (hn : n ≤ 2 * N) {ξ : ℝ → ℝ}
    {w : Fin N → ℤ} {r : ℝ} {θ : Fin (N - 1) → ℝ} (φ : Fin N → ℝ) {gInv : Fin (2 * N) → ℝ}
    (hg : ∀ k : Fin (2 * N), gInv k =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N then
         r ^ 2 * ∏ c : Fin (N - 1) with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else
         have := k.isLt; r ^ 2 * polysphericalCosineEven N θ ⟨k.val - N, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0) (hcos : ∀ a, Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    (MvPolynomial.esymm (Fin (2 * N)) ℝ n).eval
        (Matrix.isHermitian_rightCauchyGreen
          (weightedJacobian (hedgehogJacobianEven N ξ w r θ φ) gInv)).eigenvalues =
      (MvPolynomial.esymm (Fin (2 * N)) ℝ n).eval
        (hedgehogStrainEigenvaluesEven N w (deriv ξ r) (Real.sin (ξ r) / r)) :=
  esymm_eigenvalues_rightCauchyGreen_of_eq_diagonal _ _
    (by rw [Matrix.rightCauchyGreen_def, ← metricStrainTensor_def]
        exact metricStrainTensor_hedgehogJacobianEven_of_inv φ hg hr hsin hcos hξ) hn

/-- Elementary symmetric polynomials of the eigenvalues of the metric-weighted hedgehog strain
tensor in odd dimension `2 * N + 1` equal those of `hedgehogStrainEigenvaluesOdd`. -/
theorem esymm_eigenvalues_hedgehogOdd_of_inv {N n : ℕ} (hn : n ≤ 2 * N + 1) {ξ : ℝ → ℝ}
    {w : Fin N → ℤ} {r : ℝ} {θ : Fin N → ℝ} (φ : Fin N → ℝ) {gInv : Fin (2 * N + 1) → ℝ}
    (hg : ∀ k : Fin (2 * N + 1), gInv k =
      (if h0 : k.val = 0 then 1
       else if h : k.val < N + 1 then
         r ^ 2 * ∏ c : Fin N with c.val < k.val - 1, Real.sin (θ c) ^ 2
       else
         have := k.isLt
         r ^ 2 * polysphericalCosineOdd N θ ⟨k.val - (N + 1) + 1, by omega⟩ ^ 2)⁻¹)
    (hr : r ≠ 0) (hsin : ∀ a, Real.sin (θ a) ≠ 0)
    (hcos : ∀ a : Fin N, a.val ≠ 0 → Real.cos (θ a) ≠ 0)
    (hξ : DifferentiableAt ℝ ξ r) :
    (MvPolynomial.esymm (Fin (2 * N + 1)) ℝ n).eval
        (Matrix.isHermitian_rightCauchyGreen
          (weightedJacobian (hedgehogJacobianOdd N ξ w r θ φ) gInv)).eigenvalues =
      (MvPolynomial.esymm (Fin (2 * N + 1)) ℝ n).eval
        (hedgehogStrainEigenvaluesOdd N w (deriv ξ r) (Real.sin (ξ r) / r)) :=
  esymm_eigenvalues_rightCauchyGreen_of_eq_diagonal _ _
    (by rw [Matrix.rightCauchyGreen_def, ← metricStrainTensor_def]
        exact metricStrainTensor_hedgehogJacobianOdd_of_inv φ hg hr hsin hcos hξ) hn

end Papers.arxiv_2108_08694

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
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2108_08694.HedgehogAnsatz
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Augmented Hedgehog Jacobians and Radial Topological Charge

This module formalizes Section 2.1 (eq. (168)) and Appendix A of `arXiv:2108.08694v3`
(Fadhilla–Gunara–Atmaja) under standard Lean axioms:
* augmented target-sphere matrices `augmentedSkyrmeMatrixEven` and `augmentedSkyrmeMatrixOdd`
  and their determinant factorizations;
* unit-sphere polyspherical Jacobian determinants `det_polysphericalUnitJacobian{Even,Odd}_sq`;
* sphere volume recurrence `roundSphereVolume_pred_mul_integral_sin_pow` and the radial
  topological charge theorem `hedgehogTopologicalCharge_eq_prod` giving `B = ∏ k, w k`.
-/

public section

noncomputable section

open Finset
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2108_08694

open Geometry.Polyspherical

/-! ### 1. Augmented Frame and Polyspherical Unit Jacobian Matrices -/

/-- Augmented `(2N + 1) × (2N + 1)` target-sphere matrix `[φ, ∂_0 φ, ..., ∂_{2N-1} φ]` for the
even-dimensional hedgehog ansatz whose determinant gives the topological density `√det g · ρ`. -/
def augmentedSkyrmeMatrixEven (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) : Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun a ↦ Fin.cons (hedgehogFieldEven N ξ w r θ φ a)
    (fun k ↦ hedgehogFieldEvenTangent N ξ w r θ φ k a)

/-- Definitional unfolding of `augmentedSkyrmeMatrixEven`. -/
theorem augmentedSkyrmeMatrixEven_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    augmentedSkyrmeMatrixEven N ξ w r θ φ = Matrix.of fun a ↦ Fin.cons
      (hedgehogFieldEven N ξ w r θ φ a) (fun k ↦ hedgehogFieldEvenTangent N ξ w r θ φ k a) := by
  rfl

/-- Zeroth column of `augmentedSkyrmeMatrixEven`. -/
@[simp] theorem augmentedSkyrmeMatrixEven_apply_zero (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (a : Fin (2 * N + 1)) :
    augmentedSkyrmeMatrixEven N ξ w r θ φ a 0 = hedgehogFieldEven N ξ w r θ φ a := by rfl

/-- Successor column of `augmentedSkyrmeMatrixEven`. -/
@[simp] theorem augmentedSkyrmeMatrixEven_apply_succ (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) (a : Fin (2 * N + 1)) (k : Fin (2 * N)) :
    augmentedSkyrmeMatrixEven N ξ w r θ φ a k.succ =
      hedgehogFieldEvenTangent N ξ w r θ φ k a := by rfl

/-- Augmented `(2N + 2) × (2N + 2)` target-sphere matrix `[φ, ∂_0 φ, ..., ∂_{2N} φ]` for the
odd-dimensional hedgehog ansatz whose determinant gives the topological density `√det g · ρ`. -/
def augmentedSkyrmeMatrixOdd (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) : Matrix (Fin (2 * N + 2)) (Fin (2 * N + 2)) ℝ :=
  Matrix.of fun a ↦ Fin.cons (hedgehogFieldOdd N ξ w r θ φ a)
    (fun k ↦ hedgehogFieldOddTangent N ξ w r θ φ k a)

/-- Definitional unfolding of `augmentedSkyrmeMatrixOdd`. -/
theorem augmentedSkyrmeMatrixOdd_def (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    augmentedSkyrmeMatrixOdd N ξ w r θ φ = Matrix.of fun a ↦ Fin.cons
      (hedgehogFieldOdd N ξ w r θ φ a) (fun k ↦ hedgehogFieldOddTangent N ξ w r θ φ k a) := by
  rfl

/-- Zeroth column of `augmentedSkyrmeMatrixOdd`. -/
@[simp] theorem augmentedSkyrmeMatrixOdd_apply_zero (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) (a : Fin (2 * N + 2)) :
    augmentedSkyrmeMatrixOdd N ξ w r θ φ a 0 = hedgehogFieldOdd N ξ w r θ φ a := by rfl

/-- Successor column of `augmentedSkyrmeMatrixOdd`. -/
@[simp] theorem augmentedSkyrmeMatrixOdd_apply_succ (N : ℕ) (ξ : ℝ → ℝ) (w : Fin N → ℤ) (r : ℝ)
    (θ : Fin N → ℝ) (φ : Fin N → ℝ) (a : Fin (2 * N + 2)) (k : Fin (2 * N + 1)) :
    augmentedSkyrmeMatrixOdd N ξ w r θ φ a k.succ =
      hedgehogFieldOddTangent N ξ w r θ φ k a := by rfl

/-- Unit-sphere polyspherical Jacobian matrix `[∂_r n, ∂_{θ_b} n, ∂_{φ_i} n]` at `r = 1` in
even dimension `2 * N`. -/
def polysphericalUnitJacobianEven (N : ℕ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  Matrix.of fun a k ↦
    if h0 : k.val = 0 then deriv (fun s ↦ polysphericalEven N s θ φ) 1 a
    else if h : k.val < N then
      let b : Fin (N - 1) := ⟨k.val - 1, by omega⟩
      deriv (fun t ↦ polysphericalEven N 1 (Function.update θ b t) φ) (θ b) a
    else have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
      deriv (fun ψ ↦ polysphericalEven N 1 θ (Function.update φ i ψ)) (φ i) a

/-- Definitional unfolding of `polysphericalUnitJacobianEven`. -/
theorem polysphericalUnitJacobianEven_def (N : ℕ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    polysphericalUnitJacobianEven N θ φ = Matrix.of fun a k ↦
      if h0 : k.val = 0 then deriv (fun s ↦ polysphericalEven N s θ φ) 1 a
      else if h : k.val < N then
        let b : Fin (N - 1) := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ polysphericalEven N 1 (Function.update θ b t) φ) (θ b) a
      else have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
        deriv (fun ψ ↦ polysphericalEven N 1 θ (Function.update φ i ψ)) (φ i) a := by rfl

/-- Entry formula for `polysphericalUnitJacobianEven`. -/
@[simp] theorem polysphericalUnitJacobianEven_apply (N : ℕ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ)
    (a k : Fin (2 * N)) :
    polysphericalUnitJacobianEven N θ φ a k =
      if h0 : k.val = 0 then deriv (fun s ↦ polysphericalEven N s θ φ) 1 a
      else if h : k.val < N then
        let b : Fin (N - 1) := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ polysphericalEven N 1 (Function.update θ b t) φ) (θ b) a
      else have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
        deriv (fun ψ ↦ polysphericalEven N 1 θ (Function.update φ i ψ)) (φ i) a := by rfl

/-- Unit-sphere polyspherical Jacobian matrix `[∂_r n, ∂_{θ_b} n, ∂_{φ_i} n]` at `r = 1` in
odd dimension `2 * N + 1`. -/
def polysphericalUnitJacobianOdd (N : ℕ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    Matrix (Fin (2 * N + 1)) (Fin (2 * N + 1)) ℝ :=
  Matrix.of fun a k ↦
    if h0 : k.val = 0 then deriv (fun s ↦ polysphericalOdd N s θ φ) 1 a
    else if h : k.val < N + 1 then
      let b : Fin N := ⟨k.val - 1, by omega⟩
      deriv (fun t ↦ polysphericalOdd N 1 (Function.update θ b t) φ) (θ b) a
    else have := k.isLt; let i : Fin N := ⟨k.val - (N + 1), by omega⟩
      deriv (fun ψ ↦ polysphericalOdd N 1 θ (Function.update φ i ψ)) (φ i) a

/-- Definitional unfolding of `polysphericalUnitJacobianOdd`. -/
theorem polysphericalUnitJacobianOdd_def (N : ℕ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    polysphericalUnitJacobianOdd N θ φ = Matrix.of fun a k ↦
      if h0 : k.val = 0 then deriv (fun s ↦ polysphericalOdd N s θ φ) 1 a
      else if h : k.val < N + 1 then
        let b : Fin N := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ polysphericalOdd N 1 (Function.update θ b t) φ) (θ b) a
      else have := k.isLt; let i : Fin N := ⟨k.val - (N + 1), by omega⟩
        deriv (fun ψ ↦ polysphericalOdd N 1 θ (Function.update φ i ψ)) (φ i) a := by rfl

/-- Entry formula for `polysphericalUnitJacobianOdd`. -/
@[simp] theorem polysphericalUnitJacobianOdd_apply (N : ℕ) (θ : Fin N → ℝ) (φ : Fin N → ℝ)
    (a k : Fin (2 * N + 1)) :
    polysphericalUnitJacobianOdd N θ φ a k =
      if h0 : k.val = 0 then deriv (fun s ↦ polysphericalOdd N s θ φ) 1 a
      else if h : k.val < N + 1 then
        let b : Fin N := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ polysphericalOdd N 1 (Function.update θ b t) φ) (θ b) a
      else have := k.isLt; let i : Fin N := ⟨k.val - (N + 1), by omega⟩
        deriv (fun ψ ↦ polysphericalOdd N 1 θ (Function.update φ i ψ)) (φ i) a := by rfl

/-! ### 2. Determinant Factorizations and Angular Volume Elements -/

private lemma toLp_hasDerivAt {d : ℕ} {g : ℝ → Fin d → ℝ} {g' : Fin d → ℝ} {x : ℝ}
    (hg : ∀ k : Fin d, HasDerivAt (fun t ↦ g t k) (g' k) x) :
    HasDerivAt (fun t ↦ WithLp.toLp 2 (g t)) (WithLp.toLp 2 g') x :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_pi.mpr hg)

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

private lemma deriv_polysphericalEven_radial_one (N : ℕ) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    deriv (fun s ↦ polysphericalEven N s θ φ) 1 = polysphericalEven N 1 θ φ := by
  have hlin : ∀ (s : ℝ) (k : Fin (2 * N)),
      polysphericalEven N s θ φ k = s * polysphericalEven N 1 θ φ k := fun s k ↦ by
    rw [polysphericalEven_apply_eq, polysphericalEven_apply_eq, one_mul, mul_assoc]
  have hd : HasDerivAt (fun s ↦ WithLp.toLp 2 (fun k ↦ polysphericalEven N s θ φ k))
      (WithLp.toLp 2 (fun k ↦ polysphericalEven N 1 θ φ k)) 1 :=
    toLp_hasDerivAt fun k ↦ by
      have hk : (fun s ↦ polysphericalEven N s θ φ k) =
          fun s ↦ s * polysphericalEven N 1 θ φ k := funext fun s ↦ hlin s k
      rw [hk]; simpa using (hasDerivAt_id (1 : ℝ)).mul_const (polysphericalEven N 1 θ φ k)
  simpa only [WithLp.toLp_ofLp] using hd.deriv

private lemma deriv_polysphericalOdd_radial_one (N : ℕ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    deriv (fun s ↦ polysphericalOdd N s θ φ) 1 = polysphericalOdd N 1 θ φ := by
  have hlin : ∀ (s : ℝ) (k : Fin (2 * N + 1)),
      polysphericalOdd N s θ φ k = s * polysphericalOdd N 1 θ φ k := fun s k ↦ by
    by_cases hk0 : k.val = 0
    · simp_rw [show k = 0 from Fin.ext hk0, polysphericalOdd_apply_zero, one_mul]
    · rw [polysphericalOdd_apply_eq _ _ _ hk0, polysphericalOdd_apply_eq _ _ _ hk0, one_mul,
        mul_assoc]
  have hd : HasDerivAt (fun s ↦ WithLp.toLp 2 (fun k ↦ polysphericalOdd N s θ φ k))
      (WithLp.toLp 2 (fun k ↦ polysphericalOdd N 1 θ φ k)) 1 :=
    toLp_hasDerivAt fun k ↦ by
      have hk : (fun s ↦ polysphericalOdd N s θ φ k) =
          fun s ↦ s * polysphericalOdd N 1 θ φ k := funext fun s ↦ hlin s k
      rw [hk]; simpa using (hasDerivAt_id (1 : ℝ)).mul_const (polysphericalOdd N 1 θ φ k)
  simpa only [WithLp.toLp_ofLp] using hd.deriv

private lemma det_augmented_hedgehog {d : ℕ} (hd : 0 < d) (ξ : ℝ → ℝ) (r : ℝ)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (U : Matrix (Fin d) (Fin d) ℝ) (wcol : Fin d → ℝ)
    (hw0 : ∀ k : Fin d, k.val = 0 → wcol k = 1)
    (hcol0 : ∀ a : Fin (d + 1), A a 0 = Fin.cons (α := fun _ ↦ ℝ) (Real.cos (ξ r))
      (fun j ↦ Real.sin (ξ r) * U j ⟨0, hd⟩) a)
    (hcol1 : ∀ a : Fin (d + 1), ∀ k : Fin d, k.val = 0 → A a k.succ =
      Fin.cons (α := fun _ ↦ ℝ) (-Real.sin (ξ r) * deriv ξ r)
        (fun j ↦ (Real.cos (ξ r) * deriv ξ r) * U j ⟨0, hd⟩) a)
    (hcolpos : ∀ a : Fin (d + 1), ∀ k : Fin d, k.val ≠ 0 → A a k.succ =
      Fin.cons (α := fun _ ↦ ℝ) 0 (fun j ↦ Real.sin (ξ r) * wcol k * U j k) a) :
    A.det = (∏ k : Fin d, wcol k) * Real.sin (ξ r) ^ (d - 1) * deriv ξ r * U.det := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hB0 : A.submatrix Fin.succ (0 : Fin (m + 2)).succAbove =
      U * Matrix.diagonal (fun k ↦ if k.val = 0 then Real.cos (ξ r) * deriv ξ r
        else Real.sin (ξ r) * wcol k) := by
    ext i k; simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Fin.succAbove_zero]
    split_ifs with hk0
    · rw [hcol1 i.succ k hk0, Fin.cons_succ, show k = ⟨0, hd⟩ from Fin.ext hk0]; ring
    · rw [hcolpos i.succ k hk0, Fin.cons_succ]; ring
  have hB1 : A.submatrix Fin.succ ((0 : Fin (m + 1)).succ : Fin (m + 2)).succAbove =
      U * Matrix.diagonal (fun k ↦ Real.sin (ξ r) * wcol k) := by
    ext i k; refine Fin.cases ?_ (fun l ↦ ?_) k
    · simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Fin.succ_succAbove_zero,
        hcol0 i.succ, Fin.cons_succ, hw0 0 rfl, mul_one]
      exact mul_comm _ _
    · simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Fin.succ_succAbove_succ,
        Fin.succAbove_zero, hcolpos i.succ l.succ (by simp), Fin.cons_succ]; ring
  have htail : (∑ l : Fin m, (-1 : ℝ) ^ ((l.succ.succ : Fin (m + 2)).val) *
      A 0 l.succ.succ * (A.submatrix Fin.succ l.succ.succ.succAbove).det) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ by simp [hcolpos 0 l.succ (by simp)]
  have hprod0 : (∏ x : Fin m, if (x.succ : Fin (m + 1)).val = 0 then Real.cos (ξ r) * deriv ξ r
      else Real.sin (ξ r) * wcol x.succ) =
      Real.sin (ξ r) ^ m * ∏ k : Fin (m + 1), wcol k := by
    have hite : ∀ x : Fin m, (if (x.succ : Fin (m + 1)).val = 0 then Real.cos (ξ r) * deriv ξ r
        else Real.sin (ξ r) * wcol x.succ) = Real.sin (ξ r) * wcol x.succ := fun x ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero x.val)
    simp_rw [hite, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1; rw [Fin.prod_univ_succ, hw0 0 rfl, one_mul]
  rw [hB0, hB1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, htail]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, zero_add, pow_one, neg_mul, hcol0 0,
    hcol1 0 0 rfl, Fin.cons_zero, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, hprod0, Nat.succ_sub_one,
    show Real.sin (ξ r) ^ (m + 1) = Real.sin (ξ r) * Real.sin (ξ r) ^ m from pow_succ' _ _]
  linear_combination (∏ k : Fin (m + 1), wcol k) * Real.sin (ξ r) ^ m *
    deriv ξ r * U.det * Real.cos_sq_add_sin_sq (ξ r)

/-- Determinant of `augmentedSkyrmeMatrixEven` for `1 ≤ N` and differentiable `ξ`:
`det [φ, ∂_0 φ, ..., ∂_{2N-1} φ] = (∏ w_k) * sin^(2N - 1)(ξ r) * ξ'(r) * det(U_even)`. -/
theorem det_augmentedSkyrmeMatrixEven {N : ℕ} (hN : 1 ≤ N) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {r : ℝ} (hξ : DifferentiableAt ℝ ξ r) (θ : Fin (N - 1) → ℝ) (φ : Fin N → ℝ) :
    (augmentedSkyrmeMatrixEven N ξ w r θ φ).det =
      (∏ k : Fin N, (w k : ℝ)) * Real.sin (ξ r) ^ (2 * N - 1) * deriv ξ r *
        (polysphericalUnitJacobianEven N θ (fun i ↦ (w i : ℝ) * φ i)).det := by
  let wcol : Fin (2 * N) → ℝ := fun k ↦ if hk : k.val < N then 1
    else have := k.isLt; (w ⟨k.val - N, by omega⟩ : ℝ)
  have hdet := det_augmented_hedgehog (by omega : 0 < 2 * N) ξ r
    (augmentedSkyrmeMatrixEven N ξ w r θ φ)
    (polysphericalUnitJacobianEven N θ (fun i ↦ (w i : ℝ) * φ i)) wcol
    (fun k hk ↦ by dsimp [wcol]; split_ifs <;> [rfl; omega])
    (fun a ↦ by
      refine Fin.cases (by simp [Fin.cons_zero]) (fun j ↦ ?_) a
      simp [Fin.cons_succ, deriv_polysphericalEven_radial_one, hedgehogUnitVecEven_def])
    (fun a k hk ↦ by
      simp [augmentedSkyrmeMatrixEven_apply_succ, hedgehogFieldEvenTangent_zero w hξ θ φ hk,
        deriv_polysphericalEven_radial_one, hedgehogUnitVecEven_def])
    (fun a k hk ↦ by
      have := k.isLt; simp only [augmentedSkyrmeMatrixEven_apply_succ,
        hedgehogFieldEvenTangent_pos ξ w r θ φ hk, WithLp.ofLp_toLp]
      refine Fin.cases (by simp) (fun j ↦ ?_) a
      simp only [Fin.cons_succ, polysphericalUnitJacobianEven_apply, hk, ↓reduceDIte, wcol]
      split_ifs with hlt
      · rw [hedgehogUnitVecEvenTangent_polar w θ φ hk hlt]; ring
      · rw [hedgehogUnitVecEvenTangent_azimuth w θ φ hlt]
        simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  rw [hdet]; congr 3
  let e : Fin (N + N) ≃ Fin (2 * N) := finCongr (two_mul N).symm
  rw [← Equiv.prod_comp e wcol, Fin.prod_univ_add]
  have hl : (∏ i : Fin N, wcol (e (Fin.castAdd N i))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, wcol, i.isLt, ↓reduceDIte]
  have hr : (∏ i : Fin N, wcol (e (Fin.natAdd N i))) = ∏ i : Fin N, (w i : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, wcol]
      by_cases hlt : N + i.val < N
      · omega
      · simp only [hlt, ↓reduceDIte]
        exact congrArg (fun k ↦ (w k : ℝ)) (Fin.ext (by simp))
  rw [hl, one_mul, hr]

/-- Determinant of `augmentedSkyrmeMatrixOdd` for differentiable `ξ`:
`det [φ, ∂_0 φ, ..., ∂_{2N} φ] = (∏ w_k) * sin^(2N)(ξ r) * ξ'(r) * det(U_odd)`. -/
theorem det_augmentedSkyrmeMatrixOdd (N : ℕ) {ξ : ℝ → ℝ} (w : Fin N → ℤ)
    {r : ℝ} (hξ : DifferentiableAt ℝ ξ r) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    (augmentedSkyrmeMatrixOdd N ξ w r θ φ).det =
      (∏ k : Fin N, (w k : ℝ)) * Real.sin (ξ r) ^ (2 * N) * deriv ξ r *
        (polysphericalUnitJacobianOdd N θ (fun i ↦ (w i : ℝ) * φ i)).det := by
  let wcol : Fin (2 * N + 1) → ℝ := fun k ↦ if hk : k.val < N + 1 then 1
    else have := k.isLt; (w ⟨k.val - (N + 1), by omega⟩ : ℝ)
  have hdet := det_augmented_hedgehog (by omega : 0 < 2 * N + 1) ξ r
    (augmentedSkyrmeMatrixOdd N ξ w r θ φ)
    (polysphericalUnitJacobianOdd N θ (fun i ↦ (w i : ℝ) * φ i)) wcol
    (fun k hk ↦ by dsimp [wcol]; split_ifs <;> [rfl; omega])
    (fun a ↦ by
      refine Fin.cases (by simp [Fin.cons_zero]) (fun j ↦ ?_) a
      simp [Fin.cons_succ, deriv_polysphericalOdd_radial_one, hedgehogUnitVecOdd_def])
    (fun a k hk ↦ by
      simp [augmentedSkyrmeMatrixOdd_apply_succ, hedgehogFieldOddTangent_zero w hξ θ φ hk,
        deriv_polysphericalOdd_radial_one, hedgehogUnitVecOdd_def])
    (fun a k hk ↦ by
      have := k.isLt; simp only [augmentedSkyrmeMatrixOdd_apply_succ,
        hedgehogFieldOddTangent_pos ξ w r θ φ hk, WithLp.ofLp_toLp]
      refine Fin.cases (by simp) (fun j ↦ ?_) a
      simp only [Fin.cons_succ, polysphericalUnitJacobianOdd_apply, hk, ↓reduceDIte, wcol]
      split_ifs with hlt
      · rw [hedgehogUnitVecOddTangent_polar w θ φ hk hlt]; ring
      · rw [hedgehogUnitVecOddTangent_azimuth w θ φ hlt]
        simp only [PiLp.smul_apply, smul_eq_mul]; ring)
  rw [hdet, Nat.add_sub_cancel]; congr 3
  let e : Fin ((N + 1) + N) ≃ Fin (2 * N + 1) := finCongr (by omega)
  rw [← Equiv.prod_comp e wcol, Fin.prod_univ_add]
  have hl : (∏ i : Fin (N + 1), wcol (e (Fin.castAdd N i))) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, wcol, i.isLt, ↓reduceDIte]
  have hr : (∏ i : Fin N, wcol (e (Fin.natAdd (N + 1) i))) = ∏ i : Fin N, (w i : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by
      simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, wcol]
      by_cases hlt : N + 1 + i.val < N + 1
      · omega
      · simp only [hlt, ↓reduceDIte]
        exact congrArg (fun k ↦ (w k : ℝ)) (Fin.ext (by simp))
  rw [hl, one_mul, hr]

private lemma prod_filter_lt_sq (m : ℕ) (f : Fin m → ℝ) :
    (∏ b : Fin m, ∏ c : Fin m with c < b, f c) = ∏ c : Fin m, f c ^ (m - 1 - c.val) := by
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  let e : {b : Fin m // b ∈ Finset.univ.filter (c < ·)} ≃ Fin (m - 1 - c.val) :=
    { toFun := fun b ↦ ⟨b.1.val - c.val - 1, by
        have hb := (Finset.mem_filter.mp b.2).2; rw [Fin.lt_def] at hb; have := b.1.isLt; omega⟩
      invFun := fun k ↦ ⟨⟨c.val + 1 + k.val, by have := k.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.lt_def]; dsimp; omega⟩⟩
      left_inv := fun b ↦ Subtype.ext (Fin.ext (by
        have hb := (Finset.mem_filter.mp b.2).2; rw [Fin.lt_def] at hb; dsimp; omega))
      right_inv := fun k ↦ Fin.ext (by dsimp; omega) }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fin]

private lemma prod_hypersphericalDirection_sq (m : ℕ) (θ : Fin m → ℝ) :
    (∏ i : Fin (m + 1), hypersphericalDirection m θ i ^ 2) =
      ∏ c : Fin m, Real.cos (θ c) ^ 2 * (Real.sin (θ c) ^ 2) ^ (m - c.val) := by
  rw [Fin.prod_univ_castSucc, show Fin.last m = ⟨m, Nat.lt_succ_self m⟩ from rfl,
    hypersphericalDirection_last, ← prod_pow]
  have hcast : (∏ i : Fin m, hypersphericalDirection m θ i.castSucc ^ 2) =
      ∏ i : Fin m, (∏ c : Fin m with c < i, Real.sin (θ c) ^ 2) * Real.cos (θ i) ^ 2 :=
    Finset.prod_congr rfl fun i _ ↦ by
      rw [hypersphericalDirection_eq_prod_of_lt θ i.isLt, mul_pow, ← prod_pow]
      congr 1
  rw [hcast, Finset.prod_mul_distrib, prod_filter_lt_sq m (fun c ↦ Real.sin (θ c) ^ 2),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have := c.isLt
  rw [mul_right_comm, ← pow_succ, show m - 1 - c.val + 1 = m - c.val by omega, mul_comm]

private lemma det_sq_of_orthogonal_cols {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ)
    (cols : Fin d → EuclideanSpace ℝ (Fin d)) (hU : ∀ a k, U a k = cols k a)
    (horth : ∀ k l, k ≠ l → ⟪cols k, cols l⟫_ℝ = 0) :
    U.det ^ 2 = ∏ k : Fin d, ⟪cols k, cols k⟫_ℝ := by
  have hmul : Uᵀ * U = Matrix.diagonal (fun k ↦ ⟪cols k, cols k⟫_ℝ) := by
    ext k l; rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply, hU]
    have hin : (∑ a : Fin d, cols k a * cols l a) = ⟪cols k, cols l⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [hin]; by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl, horth k l hkl]
  calc U.det ^ 2 = Uᵀ.det * U.det := by rw [Matrix.det_transpose, sq]
    _ = (Uᵀ * U).det := (Matrix.det_mul _ _).symm
    _ = ∏ k : Fin d, ⟪cols k, cols k⟫_ℝ := by rw [hmul, Matrix.det_diagonal]

/-- Squared determinant of `polysphericalUnitJacobianEven` (`1 ≤ N`), giving the squared
polyspherical angular volume element `∏ cos² θ_c · (sin² θ_c)^{2(N-1-c)-1}`. -/
theorem det_polysphericalUnitJacobianEven_sq {N : ℕ} (hN : 1 ≤ N) (θ : Fin (N - 1) → ℝ)
    (φ : Fin N → ℝ) :
    (polysphericalUnitJacobianEven N θ φ).det ^ 2 =
      ∏ c : Fin (N - 1),
        Real.cos (θ c) ^ 2 * (Real.sin (θ c) ^ 2) ^ (2 * (N - 1 - c.val) - 1) := by
  let cols : Fin (2 * N) → EuclideanSpace ℝ (Fin (2 * N)) := fun k ↦
    WithLp.toLp 2 (fun a ↦ polysphericalUnitJacobianEven N θ φ a k)
  have hcol_eq : ∀ k, cols k = if h0 : k.val = 0 then deriv (fun s ↦ polysphericalEven N s θ φ) 1
      else if h : k.val < N then
        let b : Fin (N - 1) := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ polysphericalEven N 1 (Function.update θ b t) φ) (θ b)
      else have := k.isLt; let i : Fin N := ⟨k.val - N, by omega⟩
        deriv (fun ψ ↦ polysphericalEven N 1 θ (Function.update φ i ψ)) (φ i) := fun k ↦ by
    ext a; simp only [cols, polysphericalUnitJacobianEven_apply]; split_ifs <;> rfl
  have hsq := det_sq_of_orthogonal_cols (polysphericalUnitJacobianEven N θ φ) cols
    (fun a k ↦ rfl) fun k l hkl ↦ by
      have := k.isLt; have := l.isLt
      rw [hcol_eq k, hcol_eq l]
      split_ifs with hk0 hl0 hlN hkN hlN2 <;> try exact absurd (Fin.ext (by omega)) hkl
      · exact inner_deriv_polysphericalEven_radial_polar N 1 θ φ _
      · exact inner_deriv_polysphericalEven_radial_azimuth N 1 θ φ _
      · rw [real_inner_comm]; exact inner_deriv_polysphericalEven_radial_polar N 1 θ φ _
      · rw [inner_deriv_polysphericalEven_polar]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [Fin.ext_iff]; omega)
      · exact inner_deriv_polysphericalEven_polar_azimuth N 1 θ φ _ _
      · rw [real_inner_comm]; exact inner_deriv_polysphericalEven_radial_azimuth N 1 θ φ _
      · rw [real_inner_comm]; exact inner_deriv_polysphericalEven_polar_azimuth N 1 θ φ _ _
      · rw [inner_deriv_polysphericalEven_azimuth]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [Fin.ext_iff]; omega)
  rw [hsq]
  let e : Fin (N + N) ≃ Fin (2 * N) := finCongr (two_mul N).symm
  rw [← Equiv.prod_comp e (fun k ↦ ⟪cols k, cols k⟫_ℝ), Fin.prod_univ_add]
  have hleft : (∏ b : Fin N, ⟪cols (e (Fin.castAdd N b)), cols (e (Fin.castAdd N b))⟫_ℝ) =
      ∏ c : Fin (N - 1), (Real.sin (θ c) ^ 2) ^ (N - 1 - 1 - c.val) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [Fin.prod_univ_succ]
    have h0 : ⟪cols (e (Fin.castAdd (m + 1) 0)), cols (e (Fin.castAdd (m + 1) 0))⟫_ℝ = 1 := by
      rw [hcol_eq, dite_eq_left_iff.mpr (fun h ↦ absurd (by simp [e]) h),
        real_inner_self_eq_norm_sq, norm_sq_deriv_polysphericalEven_radial hN]
    have hpol : (∏ b : Fin m, ⟪cols (e (Fin.castAdd (m + 1) b.succ)),
          cols (e (Fin.castAdd (m + 1) b.succ))⟫_ℝ) =
        ∏ b : Fin m, ∏ c : Fin m with c < b, Real.sin (θ c) ^ 2 := by
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [hcol_eq]; split_ifs with h0 hlt
      · exfalso; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_succ] at h0
        omega
      · rw [inner_deriv_polysphericalEven_polar]
        simp only [↓reduceIte, one_pow, one_mul]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, e,
          finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_succ]; omega
      · exfalso
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_succ] at hlt
        have := b.isLt; omega
    rw [h0, one_mul, hpol, prod_filter_lt_sq]; rfl
  have hright : (∏ i : Fin N, ⟪cols (e (Fin.natAdd N i)), cols (e (Fin.natAdd N i))⟫_ℝ) =
      ∏ c : Fin (N - 1), Real.cos (θ c) ^ 2 * (Real.sin (θ c) ^ 2) ^ (N - 1 - c.val) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hco : (∏ i : Fin (m + 1), ⟪cols (e (Fin.natAdd (m + 1) i)),
          cols (e (Fin.natAdd (m + 1) i))⟫_ℝ) =
        ∏ i : Fin (m + 1), hypersphericalDirection m θ i ^ 2 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hcol_eq]; split_ifs with h0 hlt
      · exfalso; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd] at h0; omega
      · exfalso; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd] at hlt; omega
      · rw [inner_deriv_polysphericalEven_azimuth]
        simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, ↓reduceIte, one_pow, one_mul,
          polysphericalCosineEven_succ]
        congr 2; ext; dsimp; omega
    rw [hco, prod_hypersphericalDirection_sq]; rfl
  rw [hleft, hright, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have := c.isLt; rw [mul_left_comm, ← pow_add]; congr 2; omega

/-- Squared determinant of `polysphericalUnitJacobianOdd`, giving the squared polyspherical
angular volume element `∏ (if c = 0 then 1 else cos² θ_c) · (sin² θ_c)^{2(N-c)-1}`. -/
theorem det_polysphericalUnitJacobianOdd_sq (N : ℕ) (θ : Fin N → ℝ) (φ : Fin N → ℝ) :
    (polysphericalUnitJacobianOdd N θ φ).det ^ 2 =
      ∏ c : Fin N, (if c.val = 0 then 1 else Real.cos (θ c) ^ 2) *
        (Real.sin (θ c) ^ 2) ^ (2 * (N - c.val) - 1) := by
  let cols : Fin (2 * N + 1) → EuclideanSpace ℝ (Fin (2 * N + 1)) := fun k ↦
    WithLp.toLp 2 (fun a ↦ polysphericalUnitJacobianOdd N θ φ a k)
  have hcol_eq : ∀ k, cols k = if h0 : k.val = 0 then deriv (fun s ↦ polysphericalOdd N s θ φ) 1
      else if h : k.val < N + 1 then
        let b : Fin N := ⟨k.val - 1, by omega⟩
        deriv (fun t ↦ polysphericalOdd N 1 (Function.update θ b t) φ) (θ b)
      else have := k.isLt; let i : Fin N := ⟨k.val - (N + 1), by omega⟩
        deriv (fun ψ ↦ polysphericalOdd N 1 θ (Function.update φ i ψ)) (φ i) := fun k ↦ by
    ext a; simp only [cols, polysphericalUnitJacobianOdd_apply]; split_ifs <;> rfl
  have hsq := det_sq_of_orthogonal_cols (polysphericalUnitJacobianOdd N θ φ) cols
    (fun a k ↦ rfl) fun k l hkl ↦ by
      have := k.isLt; have := l.isLt
      rw [hcol_eq k, hcol_eq l]
      split_ifs with hk0 hl0 hlN hkN hlN2 <;> try exact absurd (Fin.ext (by omega)) hkl
      · exact inner_deriv_polysphericalOdd_radial_polar N 1 θ φ _
      · exact inner_deriv_polysphericalOdd_radial_azimuth N 1 θ φ _
      · rw [real_inner_comm]; exact inner_deriv_polysphericalOdd_radial_polar N 1 θ φ _
      · rw [inner_deriv_polysphericalOdd_polar]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [Fin.ext_iff]; omega)
      · exact inner_deriv_polysphericalOdd_polar_azimuth N 1 θ φ _ _
      · rw [real_inner_comm]; exact inner_deriv_polysphericalOdd_radial_azimuth N 1 θ φ _
      · rw [real_inner_comm]; exact inner_deriv_polysphericalOdd_polar_azimuth N 1 θ φ _ _
      · rw [inner_deriv_polysphericalOdd_azimuth]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simp [Fin.ext_iff]; omega)
  rw [hsq]
  let e : Fin ((N + 1) + N) ≃ Fin (2 * N + 1) := finCongr (by omega)
  rw [← Equiv.prod_comp e (fun k ↦ ⟪cols k, cols k⟫_ℝ), Fin.prod_univ_add, Fin.prod_univ_succ]
  have h0 : ⟪cols (e (Fin.castAdd N 0)), cols (e (Fin.castAdd N 0))⟫_ℝ = 1 := by
    rw [hcol_eq, dite_eq_left_iff.mpr (fun h ↦ absurd (by simp [e]) h),
      real_inner_self_eq_norm_sq, norm_sq_deriv_polysphericalOdd_radial]
  have hleft : (∏ b : Fin N, ⟪cols (e (Fin.castAdd N b.succ)),
        cols (e (Fin.castAdd N b.succ))⟫_ℝ) =
      ∏ c : Fin N, (Real.sin (θ c) ^ 2) ^ (N - 1 - c.val) := by
    rw [← prod_filter_lt_sq]; refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [hcol_eq]; split_ifs with h0 hlt
    · exfalso; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_succ] at h0
      omega
    · rw [inner_deriv_polysphericalOdd_polar]
      simp only [↓reduceIte, one_pow, one_mul]
      refine Finset.prod_congr ?_ fun _ _ ↦ rfl
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, e,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_succ]; omega
    · exfalso; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_castAdd, Fin.val_succ] at hlt
      have := b.isLt; omega
  have hright : (∏ i : Fin N, ⟪cols (e (Fin.natAdd (N + 1) i)),
        cols (e (Fin.natAdd (N + 1) i))⟫_ℝ) =
      ∏ c : Fin N, (if c.val = 0 then 1 else Real.cos (θ c) ^ 2) *
        (Real.sin (θ c) ^ 2) ^ (N - c.val) := by
    rcases N with _ | n
    · simp
    · have hco : (∏ i : Fin (n + 1), ⟪cols (e (Fin.natAdd (n + 1 + 1) i)),
            cols (e (Fin.natAdd (n + 1 + 1) i))⟫_ℝ) =
          ∏ i : Fin (n + 1), (Real.sin (θ 0) ^ 2 *
            hypersphericalDirection n (fun k ↦ θ k.succ) i ^ 2) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hcol_eq]; split_ifs with h0 hlt
        · exfalso; dsimp [e] at h0; simp at h0
        · exfalso; dsimp [e] at hlt; simp at hlt; omega
        · rw [inner_deriv_polysphericalOdd_azimuth]
          simp only [e, finCongr_apply, Fin.val_cast, Fin.val_natAdd, ↓reduceIte, one_pow, one_mul,
            polysphericalCosineOdd_def]
          rw [show (⟨n + 1 + 1 + i.val - (n + 1 + 1), by omega⟩ : Fin (n + 1)).succ = i.succ from
            Fin.ext (by simp), hypersphericalDirection_succ_succ, mul_pow]
      rw [hco, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        prod_hypersphericalDirection_sq, Fin.prod_univ_succ]
      simp
  rw [h0, one_mul, hleft, hright, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have := c.isLt; rw [mul_left_comm, ← pow_add]; congr 2; omega

/-! ### 3. Sphere Volume Recurrence and Radial Topological Charge `B = ∏ w_k` (eq. (168)) -/

private lemma roundSphereVolume_add_two (m : ℕ) :
    TauCeti.roundSphereVolume (m + 2) =
      2 * Real.pi / (m + 1 : ℝ) * TauCeti.roundSphereVolume m := by
  rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  push_cast
  have hm : ((m : ℝ) + 1) / 2 ≠ 0 := by positivity
  rw [show ((m : ℝ) + 2 + 1) / 2 = ((m : ℝ) + 1) / 2 + 1 by ring,
    Real.rpow_add Real.pi_pos, Real.rpow_one, Real.Gamma_add_one hm]
  field_simp

private lemma roundSphereVolume_mul_integral_sin_pow (m : ℕ) :
    TauCeti.roundSphereVolume m * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ m =
      TauCeti.roundSphereVolume (m + 1) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    rcases m with _ | _ | k
    · rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 0,
        TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 1]
      simp only [pow_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
        CharP.cast_eq_zero, zero_add, Nat.cast_one]
      rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one, Real.Gamma_one, div_one,
        Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]
    · rw [TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 1, roundSphereVolume_add_two 0,
        TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma 0]
      simp only [pow_one, integral_sin, Real.cos_pi, Real.cos_zero, sub_neg_eq_add,
        CharP.cast_eq_zero, zero_add, Nat.cast_one]
      rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one, Real.Gamma_one, div_one,
        Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]; norm_num
    · rw [roundSphereVolume_add_two k, integral_sin_pow k, roundSphereVolume_add_two (k + 1)]
      simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero k), zero_mul, sub_zero,
        zero_div, zero_add]
      have hk := ih k (by omega)
      calc (2 * Real.pi / ((k : ℝ) + 1) * TauCeti.roundSphereVolume k) *
            (((k : ℝ) + 1) / ((k : ℝ) + 2) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k)
          = 2 * Real.pi / ((k : ℝ) + 2) *
              (TauCeti.roundSphereVolume k * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k) := by
            field_simp
        _ = 2 * Real.pi / (((k + 1 : ℕ) : ℝ) + 1) * TauCeti.roundSphereVolume (k + 1) := by
            rw [hk]; push_cast; ring

/-- Sphere volume recurrence via the polar `sin^(d - 1)` integral:
`Vol(S^{d-1}) * ∫_0^π sin^(d - 1) θ dθ = Vol(S^d)` for `1 ≤ d`. -/
theorem roundSphereVolume_pred_mul_integral_sin_pow {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.roundSphereVolume (d - 1) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) =
      TauCeti.roundSphereVolume d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact roundSphereVolume_mul_integral_sin_pow m

private lemma hasDerivAt_neg_integral_sin_pow (m : ℕ) {ξ : ℝ → ℝ} {r : ℝ}
    (hξ : DifferentiableAt ℝ ξ r) :
    HasDerivAt (fun t ↦ -(∫ θ in (0 : ℝ)..ξ t, Real.sin θ ^ m))
      (Real.sin (ξ r) ^ m * (-deriv ξ r)) r := by
  have hc : Continuous (fun θ : ℝ ↦ Real.sin θ ^ m) := Real.continuous_sin.pow m
  have hF : HasDerivAt (fun u ↦ ∫ θ in (0 : ℝ)..u, Real.sin θ ^ m) (Real.sin (ξ r) ^ m) (ξ r) :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 (ξ r))
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  exact ((hF.comp r hξ.hasDerivAt).neg).congr_deriv (by ring)

/-- Radial hedgehog topological-charge integral on `[a, b]` (eq. (168)):
`∫ r in a..b, (∏ w_k) sin^(d - 1)(ξ r) (-ξ'(r)) = (∏ w_k) ∫ θ in ξ b..ξ a, sin^(d - 1) θ`. -/
theorem intervalIntegral_hedgehogTopologicalCharge_radial (d : ℕ) (w : Fin (d / 2) → ℤ)
    {ξ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hξ_cont : ContinuousOn ξ (Set.Icc a b))
    (hξ_diff : ∀ r ∈ Set.Ioo a b, DifferentiableAt ℝ ξ r)
    (hint : IntervalIntegrable (fun r ↦ Real.sin (ξ r) ^ (d - 1) * (-deriv ξ r))
      MeasureTheory.volume a b) :
    (∫ r in a..b, (∏ k : Fin (d / 2), (w k : ℝ)) * Real.sin (ξ r) ^ (d - 1) * (-deriv ξ r)) =
      (∏ k : Fin (d / 2), (w k : ℝ)) * ∫ θ in ξ b..ξ a, Real.sin θ ^ (d - 1) := by
  simp_rw [mul_assoc (∏ k : Fin (d / 2), (w k : ℝ))]
  rw [intervalIntegral.integral_const_mul]; congr 1
  have hc : Continuous (fun θ : ℝ ↦ Real.sin θ ^ (d - 1)) := Real.continuous_sin.pow (d - 1)
  have hprim : Continuous (fun u ↦ -(∫ θ in (0 : ℝ)..u, Real.sin θ ^ (d - 1))) :=
    (intervalIntegral.continuous_primitive (fun x y ↦ hc.intervalIntegrable x y) 0).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hprim.continuousOn.comp hξ_cont
    (fun _ _ ↦ Set.mem_univ _)) (fun r hr ↦ hasDerivAt_neg_integral_sin_pow (d - 1)
      (hξ_diff r hr)) hint]
  have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (hc.intervalIntegrable 0 (ξ b)) (hc.intervalIntegrable (ξ b) (ξ a))
  dsimp only [Function.comp_apply] at *; linarith

/-- Improper radial hedgehog topological-charge integral on `(0, ∞)` (eq. (168)) for an integrable
profile `ξ` with `ξ(0) = π` and `ξ(r) → 0` as `r → ∞`. -/
theorem integral_hedgehogTopologicalCharge_radial (d : ℕ) (w : Fin (d / 2) → ℤ) {ξ : ℝ → ℝ}
    (hξ_cont : ContinuousWithinAt ξ (Set.Ici 0) 0) (hξ0 : ξ 0 = Real.pi)
    (hξ_top : Filter.Tendsto ξ Filter.atTop (𝓝 0))
    (hξ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ξ r)
    (hint : MeasureTheory.IntegrableOn
      (fun r ↦ Real.sin (ξ r) ^ (d - 1) * (-deriv ξ r)) (Set.Ioi 0)) :
    (∫ r in Set.Ioi (0 : ℝ),
        (∏ k : Fin (d / 2), (w k : ℝ)) * Real.sin (ξ r) ^ (d - 1) * (-deriv ξ r)) =
      (∏ k : Fin (d / 2), (w k : ℝ)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  simp_rw [mul_assoc (∏ k : Fin (d / 2), (w k : ℝ))]
  rw [MeasureTheory.integral_const_mul]; congr 1
  have hc : Continuous (fun θ : ℝ ↦ Real.sin θ ^ (d - 1)) := Real.continuous_sin.pow (d - 1)
  have hprim : Continuous (fun u ↦ -(∫ θ in (0 : ℝ)..u, Real.sin θ ^ (d - 1))) :=
    (intervalIntegral.continuous_primitive (fun x y ↦ hc.intervalIntegrable x y) 0).neg
  have htend : Filter.Tendsto (fun r ↦ -(∫ θ in (0 : ℝ)..ξ r, Real.sin θ ^ (d - 1)))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, intervalIntegral.integral_same, neg_zero] using
      hprim.continuousAt.tendsto.comp hξ_top
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto
    (f := fun t ↦ -(∫ θ in (0 : ℝ)..ξ t, Real.sin θ ^ (d - 1)))
    ((hprim.continuousAt.continuousWithinAt).comp hξ_cont (fun _ _ ↦ Set.mem_univ _))
    (fun r hr ↦ hasDerivAt_neg_integral_sin_pow (d - 1) (hξ_diff r hr)) hint htend, hξ0]
  ring

/-- Nonnegative improper radial topological-charge integral on `(0, ∞)` (without needing an a
priori integrability assumption when `sin^(d - 1)(ξ r) * (-ξ'(r)) ≥ 0`). -/
theorem integral_hedgehogTopologicalCharge_radial_of_nonneg (d : ℕ) (w : Fin (d / 2) → ℤ)
    {ξ : ℝ → ℝ} (hξ_cont : ContinuousWithinAt ξ (Set.Ici 0) 0) (hξ0 : ξ 0 = Real.pi)
    (hξ_top : Filter.Tendsto ξ Filter.atTop (𝓝 0))
    (hξ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ξ r)
    (hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.sin (ξ r) ^ (d - 1) * (-deriv ξ r)) :
    (∫ r in Set.Ioi (0 : ℝ),
        (∏ k : Fin (d / 2), (w k : ℝ)) * Real.sin (ξ r) ^ (d - 1) * (-deriv ξ r)) =
      (∏ k : Fin (d / 2), (w k : ℝ)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1) := by
  simp_rw [mul_assoc (∏ k : Fin (d / 2), (w k : ℝ))]
  rw [MeasureTheory.integral_const_mul]; congr 1
  have hc : Continuous (fun θ : ℝ ↦ Real.sin θ ^ (d - 1)) := Real.continuous_sin.pow (d - 1)
  have hprim : Continuous (fun u ↦ -(∫ θ in (0 : ℝ)..u, Real.sin θ ^ (d - 1))) :=
    (intervalIntegral.continuous_primitive (fun x y ↦ hc.intervalIntegrable x y) 0).neg
  have htend : Filter.Tendsto (fun r ↦ -(∫ θ in (0 : ℝ)..ξ r, Real.sin θ ^ (d - 1)))
      Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, intervalIntegral.integral_same, neg_zero] using
      hprim.continuousAt.tendsto.comp hξ_top
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (g := fun t ↦ -(∫ θ in (0 : ℝ)..ξ t, Real.sin θ ^ (d - 1)))
    ((hprim.continuousAt.continuousWithinAt).comp hξ_cont (fun _ _ ↦ Set.mem_univ _))
    (fun r hr ↦ hasDerivAt_neg_integral_sin_pow (d - 1) (hξ_diff r hr)) hnn htend, hξ0]
  ring

/-- Normalized hedgehog topological charge `B = (Vol(S^{d-1}) / Vol(S^d)) ∫_0^∞ (∏ w_k)
sin^(d - 1)(ξ r) (-ξ'(r)) dr = ∏_{k=1}^{⌊d/2⌋} w_k` (eq. (168) of `arXiv:2108.08694v3`). -/
theorem hedgehogTopologicalCharge_eq_prod {d : ℕ} (hd : 1 ≤ d) (w : Fin (d / 2) → ℤ) {ξ : ℝ → ℝ}
    (hξ_cont : ContinuousWithinAt ξ (Set.Ici 0) 0) (hξ0 : ξ 0 = Real.pi)
    (hξ_top : Filter.Tendsto ξ Filter.atTop (𝓝 0))
    (hξ_diff : ∀ r ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ ξ r)
    (hint : MeasureTheory.IntegrableOn
      (fun r ↦ Real.sin (ξ r) ^ (d - 1) * (-deriv ξ r)) (Set.Ioi 0)) :
    (TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d) *
        ∫ r in Set.Ioi (0 : ℝ),
          (∏ k : Fin (d / 2), (w k : ℝ)) * Real.sin (ξ r) ^ (d - 1) * (-deriv ξ r) =
      ∏ k : Fin (d / 2), (w k : ℝ) := by
  rw [integral_hedgehogTopologicalCharge_radial d w hξ_cont hξ0 hξ_top hξ_diff hint]
  have hvol : TauCeti.roundSphereVolume d ≠ 0 := (TauCeti.roundSphereVolume_pos d).ne'
  rw [show TauCeti.roundSphereVolume (d - 1) / TauCeti.roundSphereVolume d *
      ((∏ k : Fin (d / 2), (w k : ℝ)) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1)) =
    (∏ k : Fin (d / 2), (w k : ℝ)) *
      (TauCeti.roundSphereVolume (d - 1) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 1)) /
        TauCeti.roundSphereVolume d by ring,
    roundSphereVolume_pred_mul_integral_sin_pow hd, mul_div_cancel_right₀ _ hvol]

end Papers.arxiv_2108_08694

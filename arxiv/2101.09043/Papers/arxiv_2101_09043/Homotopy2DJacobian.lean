module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2101_09043.Discretization
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_09043.HypersurfaceCodimension

/-!
# 2D Block-Tridiagonal Homotopy, Parameter Jacobian, and Discriminant Lemmas

This module formalizes Section 3.2.1 and Lemmas 3.3, 3.4, and 3.5 of Xuping Zhang and Haimei Huo,
*Homotopy Methods for Eigenvector-Dependent Nonlinear Eigenvalue Problems* (`arXiv:2101.09043v1`).

## Main declarations

* `Papers.«arxiv-2101.09043».TridiagParam2D`, `Papers.«arxiv-2101.09043».tridiagBlock1D`,
  `Papers.«arxiv-2101.09043».randomBlockTridiag2D`: the parameter space `ℝ^(2mn - m)` and the
  random block-diagonal matrix `A(K)` with symmetric tridiagonal blocks `A_1, ..., A_m`.
* `Papers.«arxiv-2101.09043».homotopy2D`, `Papers.«arxiv-2101.09043».extHomotopy2D`: the 2D homotopy
  maps `H(φ, λ, t)` (Eq. (45)) and `H̃(φ, λ, t, K)` (Eq. (46)).
* `Papers.«arxiv-2101.09043».paramJacBlock1D`, `Papers.«arxiv-2101.09043».paramJac2D`: the
  parameter Jacobian `B = ∂(A(K)φ)/∂K` (Eq. (48)) with block-bidiagonal blocks `B_i` and linearity
  identity `paramJac2D φ *ᵥ K = randomBlockTridiag2D K *ᵥ φ`.
* `Papers.«arxiv-2101.09043».gridEquiv`: the row-major ordering bijection `Γ : Fin m × Fin n ≃
  Fin (m * n)` (`Γ(i, j) = j + i * n`).
* `Papers.«arxiv-2101.09043».linearIndependent_nonzeroRows_paramJac2D`: Lemma 3.3, showing the
  nonzero rows of `B` are linearly independent.
* `Papers.«arxiv-2101.09043».HasSimpleEigenvalues`,
  `Papers.«arxiv-2101.09043».charpolyDiscriminantPoly2D`,
  `Papers.«arxiv-2101.09043».volume_multipleEigenvalueSet2D_eq_zero`,
  `Papers.«arxiv-2101.09043».dimH_multipleEigenvalueSet2D_le`,
  `Papers.«arxiv-2101.09043».ringKrullDim_quotient_charpolyDiscriminantPoly2D_add_one_eq`:
  Lemma 3.4, showing `A(K) + D` has simple eigenvalues outside a closed, nowhere-dense,
  measure-zero real hypersurface of Hausdorff dimension at most `m * (2 * n - 1) - 1` and algebraic
  Krull codimension `1`.
* `Papers.«arxiv-2101.09043».linearIndependent_rows_of_disjoint_colSupport`: Lemma 3.5, row full
  rank of a block-row matrix whose blocks have pairwise disjoint column supports.

## Source correspondence

* `nonlinear_eigenvalue_problem.tex`:
  * Section 3.2.1, Eq. (45)–(48): `TridiagParam2D`, `tridiagBlock1D`, `randomBlockTridiag2D`,
    `homotopy2D`, `extHomotopy2D`, `paramJacBlock1D`, `paramJac2D`, `gridEquiv`
  * Lemma 3.3 (`nonlinear_eigenvalue_problem.tex:614-617`): `zeroRowSet`, `nonzeroRowSet`,
    `linearIndependent_nonzeroRows_paramJac2D`
  * Lemma 3.4 (`nonlinear_eigenvalue_problem.tex:653-656`): `HasSimpleEigenvalues`,
    `charpolyDiscriminantPoly2D`, `multipleEigenvalueSet2D`, `isClosed_multipleEigenvalueSet2D`,
    `volume_multipleEigenvalueSet2D_eq_zero`, `dimH_multipleEigenvalueSet2D_le`,
    `interior_multipleEigenvalueSet2D`, `isNowhereDense_multipleEigenvalueSet2D`,
    `dense_compl_multipleEigenvalueSet2D`, `not_isUnit_charpolyDiscriminantPoly2D`,
    `ringKrullDim_quotient_charpolyDiscriminantPoly2D_add_one_le`,
    `ringKrullDim_quotient_charpolyDiscriminantPoly2D_add_one_eq`
  * Lemma 3.5 (`nonlinear_eigenvalue_problem.tex:667-674`):
    `linearIndependent_rows_of_disjoint_colSupport`

## Formalization notes

None.
-/

public section

open Matrix Polynomial MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2101_09043

/-! ### 1. 2D Block-Tridiagonal Random Perturbation and Homotopy -/

/-- Parameter space `ℝ^(m × (2n - 1))` for random symmetric tridiagonal blocks `A_1, ..., A_m`. -/
abbrev TridiagParam2D (m n : ℕ) :=
  Fin m × Fin (2 * n - 1) → ℝ

/-- Symmetric tridiagonal `n × n` block `A_i` constructed from `2n - 1` parameters
`(a_{11}, a_{12}, a_{22}, a_{23}, ..., a_{n-1,n}, a_{nn})`. -/
@[expose] def tridiagBlock1D {n : ℕ} (k : Fin (2 * n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h0 : i.1 = j.1 then k ⟨2 * i.1, by omega⟩
    else if h1 : i.1 + 1 = j.1 then k ⟨2 * i.1 + 1, by omega⟩
    else if h2 : j.1 + 1 = i.1 then k ⟨2 * j.1 + 1, by omega⟩
    else 0

theorem tridiagBlock1D_def {n : ℕ} (k : Fin (2 * n - 1) → ℝ) :
    tridiagBlock1D k = Matrix.of fun i j ↦
      if h0 : i.1 = j.1 then k ⟨2 * i.1, by omega⟩
      else if h1 : i.1 + 1 = j.1 then k ⟨2 * i.1 + 1, by omega⟩
      else if h2 : j.1 + 1 = i.1 then k ⟨2 * j.1 + 1, by omega⟩
      else 0 :=
  rfl

@[simp, grind =]
theorem tridiagBlock1D_apply {n : ℕ} (k : Fin (2 * n - 1) → ℝ) (i j : Fin n) :
    tridiagBlock1D k i j =
      if h0 : i.1 = j.1 then k ⟨2 * i.1, by omega⟩
      else if h1 : i.1 + 1 = j.1 then k ⟨2 * i.1 + 1, by omega⟩
      else if h2 : j.1 + 1 = i.1 then k ⟨2 * j.1 + 1, by omega⟩
      else 0 :=
  rfl

/-- Diagonal entries of `tridiagBlock1D k`. -/
theorem tridiagBlock1D_diag {n : ℕ} (k : Fin (2 * n - 1) → ℝ) (j : Fin n) :
    tridiagBlock1D k j j = k ⟨2 * j.1, by omega⟩ := by
  simp [tridiagBlock1D_apply]

/-- Superdiagonal entries of `tridiagBlock1D k`. -/
theorem tridiagBlock1D_superdiag {n : ℕ} (k : Fin (2 * n - 1) → ℝ) (i j : Fin n)
    (h : i.1 + 1 = j.1) :
    tridiagBlock1D k i j = k ⟨2 * i.1 + 1, by omega⟩ := by
  rw [tridiagBlock1D_apply, dite_eq_right (by omega), dite_eq_left h]

/-- Subdiagonal entries of `tridiagBlock1D k`. -/
theorem tridiagBlock1D_subdiag {n : ℕ} (k : Fin (2 * n - 1) → ℝ) (i j : Fin n)
    (h : j.1 + 1 = i.1) :
    tridiagBlock1D k i j = k ⟨2 * j.1 + 1, by omega⟩ := by
  rw [tridiagBlock1D_apply, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h]

/-- Entries of `tridiagBlock1D k` outside the main and adjacent diagonals vanish. -/
theorem tridiagBlock1D_of_ne {n : ℕ} (k : Fin (2 * n - 1) → ℝ) (i j : Fin n)
    (h0 : i.1 ≠ j.1) (h1 : i.1 + 1 ≠ j.1) (h2 : j.1 + 1 ≠ i.1) :
    tridiagBlock1D k i j = 0 := by
  rw [tridiagBlock1D_apply, dite_eq_right h0, dite_eq_right h1, dite_eq_right h2]

/-- Every 1D tridiagonal block `tridiagBlock1D k` is symmetric. -/
theorem isSymm_tridiagBlock1D {n : ℕ} (k : Fin (2 * n - 1) → ℝ) :
    (tridiagBlock1D k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tridiagBlock1D_apply]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  all_goals first | rfl | (congr 1; ext; dsimp; omega)

/-- Random block-diagonal matrix `A(K) = diag(A_1, ..., A_m)` with symmetric tridiagonal
diagonal blocks `A_i = tridiagBlock1D (fun c ↦ K (i, c))`. -/
@[expose] def randomBlockTridiag2D {m n : ℕ} (K : TridiagParam2D m n) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then tridiagBlock1D (fun c ↦ K (p.1, c)) p.2 q.2 else 0

theorem randomBlockTridiag2D_def {m n : ℕ} (K : TridiagParam2D m n) :
    randomBlockTridiag2D K =
      Matrix.of fun p q ↦ if p.1 = q.1 then tridiagBlock1D (fun c ↦ K (p.1, c)) p.2 q.2 else 0 :=
  rfl

@[simp, grind =]
theorem randomBlockTridiag2D_apply {m n : ℕ} (K : TridiagParam2D m n)
    (p q : Fin m × Fin n) :
    randomBlockTridiag2D K p q =
      if p.1 = q.1 then tridiagBlock1D (fun c ↦ K (p.1, c)) p.2 q.2 else 0 :=
  rfl

/-- `randomBlockTridiag2D K` is symmetric for every parameter vector `K`. -/
theorem isSymm_randomBlockTridiag2D {m n : ℕ} (K : TridiagParam2D m n) :
    (randomBlockTridiag2D K).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, randomBlockTridiag2D_apply]
  by_cases hp1 : p.1 = q.1
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hp1.symm).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h hp1).elim), hp1]
    exact congrFun (congrFun (isSymm_tridiagBlock1D (fun c ↦ K (q.1, c))) p.2) q.2
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hp1 h.symm).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim)]

/-- Two-dimensional homotopy map `H(φ, λ, t)` connecting the perturbed linear eigenvalue problem
`(A(K) + D)φ = λφ` at `t = 0` to the nonlinear eigenvalue problem `Dφ + βφ³ = λφ` at `t = 1`. -/
@[expose] noncomputable def homotopy2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (K : TridiagParam2D m n) (φ : Fin m × Fin n → ℝ) (lam t : ℝ) :
    (Fin m × Fin n → ℝ) × ℝ :=
  ((1 - t) • (randomBlockTridiag2D K *ᵥ φ) + D *ᵥ φ + (t * β) • vecCube φ - lam • φ,
    (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct φ φ))

theorem homotopy2D_def {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (K : TridiagParam2D m n) (φ : Fin m × Fin n → ℝ) (lam t : ℝ) :
    homotopy2D D β h₁ h₂ K φ lam t =
      ((1 - t) • (randomBlockTridiag2D K *ᵥ φ) + D *ᵥ φ + (t * β) • vecCube φ - lam • φ,
        (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct φ φ)) :=
  rfl

/-- At `t = 0`, `homotopy2D` reduces to the linear eigenvalue system `(A(K) + D)φ - λφ = 0`
with `L²`-normalization. -/
theorem homotopy2D_zero {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (K : TridiagParam2D m n) (φ : Fin m × Fin n → ℝ) (lam : ℝ) :
    homotopy2D D β h₁ h₂ K φ lam 0 =
      ((randomBlockTridiag2D K + D) *ᵥ φ - lam • φ,
        (1 / 2 : ℝ) * (1 / (h₁ * h₂) - dotProduct φ φ)) := by
  simp [homotopy2D_def, Matrix.add_mulVec]

/-- At `t = 1`, `homotopy2D D β h₁ h₂ K φ lam 1 = 0` is equivalent to `IsNonlinearEigenpair2D`. -/
theorem homotopy2D_one_eq_zero_iff {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (K : TridiagParam2D m n) (φ : Fin m × Fin n → ℝ) (lam : ℝ) :
    homotopy2D D β h₁ h₂ K φ lam 1 = 0 ↔ IsNonlinearEigenpair2D D β h₁ h₂ φ lam := by
  simp [homotopy2D_def, isNonlinearEigenpair2D_iff, Prod.ext_iff]

/-- Extended homotopy map `H̃(φ, λ, t, K) = H(φ, λ, t)` treating `K` as an argument for the
parametric Sard transversality argument. -/
@[expose] noncomputable def extHomotopy2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (φ : Fin m × Fin n → ℝ) (lam t : ℝ) (K : TridiagParam2D m n) :
    (Fin m × Fin n → ℝ) × ℝ :=
  homotopy2D D β h₁ h₂ K φ lam t

theorem extHomotopy2D_def {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (φ : Fin m × Fin n → ℝ) (lam t : ℝ) (K : TridiagParam2D m n) :
    extHomotopy2D D β h₁ h₂ φ lam t K = homotopy2D D β h₁ h₂ K φ lam t :=
  rfl

@[simp, grind =]
theorem extHomotopy2D_apply {m n : ℕ} (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)
    (β h₁ h₂ : ℝ) (φ : Fin m × Fin n → ℝ) (lam t : ℝ) (K : TridiagParam2D m n) :
    extHomotopy2D D β h₁ h₂ φ lam t K = homotopy2D D β h₁ h₂ K φ lam t :=
  rfl

/-- Parameter Jacobian block `B_i = ∂(A_i φ_i)/∂K_i ∈ ℝ^{n × (2n - 1)}` for a single row slice
`φ_i : Fin n → ℝ`. -/
@[expose] def paramJacBlock1D {n : ℕ} (φᵢ : Fin n → ℝ) : Matrix (Fin n) (Fin (2 * n - 1)) ℝ :=
  Matrix.of fun j c ↦
    if c.1 = 2 * j.1 then φᵢ j
    else if h1 : c.1 = 2 * j.1 + 1 then φᵢ ⟨j.1 + 1, by omega⟩
    else if h2 : c.1 + 1 = 2 * j.1 then φᵢ ⟨j.1 - 1, by omega⟩
    else 0

theorem paramJacBlock1D_def {n : ℕ} (φᵢ : Fin n → ℝ) :
    paramJacBlock1D φᵢ = Matrix.of fun j c ↦
      if c.1 = 2 * j.1 then φᵢ j
      else if h1 : c.1 = 2 * j.1 + 1 then φᵢ ⟨j.1 + 1, by omega⟩
      else if h2 : c.1 + 1 = 2 * j.1 then φᵢ ⟨j.1 - 1, by omega⟩
      else 0 :=
  rfl

@[simp, grind =]
theorem paramJacBlock1D_apply {n : ℕ} (φᵢ : Fin n → ℝ) (j : Fin n) (c : Fin (2 * n - 1)) :
    paramJacBlock1D φᵢ j c =
      if c.1 = 2 * j.1 then φᵢ j
      else if h1 : c.1 = 2 * j.1 + 1 then φᵢ ⟨j.1 + 1, by omega⟩
      else if h2 : c.1 + 1 = 2 * j.1 then φᵢ ⟨j.1 - 1, by omega⟩
      else 0 :=
  rfl

/-- Linearity of `A_i φ_i` in `K_i`: `B_i *ᵥ k = tridiagBlock1D k *ᵥ φ_i`. -/
theorem paramJacBlock1D_mulVec {n : ℕ} (φᵢ : Fin n → ℝ) (k : Fin (2 * n - 1) → ℝ) :
    paramJacBlock1D φᵢ *ᵥ k = tridiagBlock1D k *ᵥ φᵢ := by
  ext j
  simp only [mulVec, dotProduct, paramJacBlock1D_apply, tridiagBlock1D_apply]
  have h1 : (∑ c : Fin (2 * n - 1),
      (if c.1 = 2 * j.1 then φᵢ j
       else if h1 : c.1 = 2 * j.1 + 1 then φᵢ ⟨j.1 + 1, by omega⟩
       else if h2 : c.1 + 1 = 2 * j.1 then φᵢ ⟨j.1 - 1, by omega⟩
       else 0) * k c) =
      φᵢ j * k ⟨2 * j.1, by omega⟩ +
      (if hj1 : j.1 + 1 < n then φᵢ ⟨j.1 + 1, hj1⟩ * k ⟨2 * j.1 + 1, by omega⟩ else 0) +
      (if hj0 : 0 < j.1 then φᵢ ⟨j.1 - 1, by omega⟩ * k ⟨2 * (j.1 - 1) + 1, by omega⟩ else 0) := by
    have hsplit : ∀ c : Fin (2 * n - 1),
        (if c.1 = 2 * j.1 then φᵢ j
         else if h1 : c.1 = 2 * j.1 + 1 then φᵢ ⟨j.1 + 1, by omega⟩
         else if h2 : c.1 + 1 = 2 * j.1 then φᵢ ⟨j.1 - 1, by omega⟩
         else 0) * k c =
        (if c = ⟨2 * j.1, by omega⟩ then φᵢ j * k c else 0) +
        (if hj1 : j.1 + 1 < n then
          if c = ⟨2 * j.1 + 1, by omega⟩ then φᵢ ⟨j.1 + 1, hj1⟩ * k c else 0
         else 0) +
        (if hj0 : 0 < j.1 then
          if c = ⟨2 * (j.1 - 1) + 1, by omega⟩ then φᵢ ⟨j.1 - 1, by omega⟩ * k c else 0
         else 0) := by
      intro c
      simp only [Fin.ext_iff]
      split_ifs <;> try omega
      all_goals ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_ite_eq' Finset.univ (⟨2 * j.1, by omega⟩ : Fin (2 * n - 1))]
        simp
      · split_ifs with hj1
        · rw [Finset.sum_ite_eq' Finset.univ (⟨2 * j.1 + 1, by omega⟩ : Fin (2 * n - 1))]
          simp
        · simp
    · split_ifs with hj0
      · rw [Finset.sum_ite_eq' Finset.univ (⟨2 * (j.1 - 1) + 1, by omega⟩ : Fin (2 * n - 1))]
        simp
      · simp
  have h2 : (∑ l : Fin n,
      (if h0 : j.1 = l.1 then k ⟨2 * j.1, by omega⟩
       else if h1 : j.1 + 1 = l.1 then k ⟨2 * j.1 + 1, by omega⟩
       else if h2 : l.1 + 1 = j.1 then k ⟨2 * l.1 + 1, by omega⟩
       else 0) * φᵢ l) =
      k ⟨2 * j.1, by omega⟩ * φᵢ j +
      (if hj1 : j.1 + 1 < n then k ⟨2 * j.1 + 1, by omega⟩ * φᵢ ⟨j.1 + 1, hj1⟩ else 0) +
      (if hj0 : 0 < j.1 then k ⟨2 * (j.1 - 1) + 1, by omega⟩ * φᵢ ⟨j.1 - 1, by omega⟩ else 0) := by
    have hsplit : ∀ l : Fin n,
        (if h0 : j.1 = l.1 then k ⟨2 * j.1, by omega⟩
         else if h1 : j.1 + 1 = l.1 then k ⟨2 * j.1 + 1, by omega⟩
         else if h2 : l.1 + 1 = j.1 then k ⟨2 * l.1 + 1, by omega⟩
         else 0) * φᵢ l =
        (if l = j then k ⟨2 * j.1, by omega⟩ * φᵢ l else 0) +
        (if hj1 : j.1 + 1 < n then
          if l = ⟨j.1 + 1, hj1⟩ then k ⟨2 * j.1 + 1, by omega⟩ * φᵢ l else 0
         else 0) +
        (if hj0 : 0 < j.1 then
          if l = ⟨j.1 - 1, by omega⟩ then k ⟨2 * (j.1 - 1) + 1, by omega⟩ * φᵢ l else 0
         else 0) := by
      intro l
      simp only [Fin.ext_iff]
      split_ifs <;> try omega
      all_goals
        try
          have hk : (⟨2 * l.1 + 1, by omega⟩ : Fin (2 * n - 1)) =
              ⟨2 * (j.1 - 1) + 1, by omega⟩ := by
            ext; simp; omega
          rw [hk]
        ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_ite_eq' Finset.univ j]; simp
      · split_ifs with hj1
        · rw [Finset.sum_ite_eq' Finset.univ (⟨j.1 + 1, hj1⟩ : Fin n)]; simp
        · simp
    · split_ifs with hj0
      · rw [Finset.sum_ite_eq' Finset.univ (⟨j.1 - 1, by omega⟩ : Fin n)]; simp
      · simp
  rw [h1, h2]
  simp only [mul_comm (φᵢ _)]

/-- Block-diagonal parameter Jacobian `B = ∂(A(K)φ)/∂K = diag(B_1, ..., B_m)`. -/
@[expose] def paramJac2D {m n : ℕ} (φ : Fin m × Fin n → ℝ) :
    Matrix (Fin m × Fin n) (Fin m × Fin (2 * n - 1)) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then paramJacBlock1D (fun j ↦ φ (p.1, j)) p.2 q.2 else 0

theorem paramJac2D_def {m n : ℕ} (φ : Fin m × Fin n → ℝ) :
    paramJac2D φ =
      Matrix.of fun p q ↦ if p.1 = q.1 then paramJacBlock1D (fun j ↦ φ (p.1, j)) p.2 q.2 else 0 :=
  rfl

@[simp, grind =]
theorem paramJac2D_apply {m n : ℕ} (φ : Fin m × Fin n → ℝ)
    (p : Fin m × Fin n) (q : Fin m × Fin (2 * n - 1)) :
    paramJac2D φ p q = if p.1 = q.1 then paramJacBlock1D (fun j ↦ φ (p.1, j)) p.2 q.2 else 0 :=
  rfl

/-- Linearity of `A(K)φ` in `K`: `paramJac2D φ *ᵥ K = randomBlockTridiag2D K *ᵥ φ`. -/
theorem paramJac2D_mulVec {m n : ℕ} (φ : Fin m × Fin n → ℝ) (K : TridiagParam2D m n) :
    paramJac2D φ *ᵥ K = randomBlockTridiag2D K *ᵥ φ := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, paramJac2D_apply, randomBlockTridiag2D_apply,
    Fintype.sum_prod_type]
  have hL : (∑ i' : Fin m, ∑ c : Fin (2 * n - 1),
      (if i = i' then paramJacBlock1D (fun l ↦ φ (i, l)) j c else 0) * K (i', c)) =
      (paramJacBlock1D (fun l ↦ φ (i, l)) *ᵥ fun c ↦ K (i, c)) j := by
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, mulVec, dotProduct]
    · intro i' _ hi'
      simp [Ne.symm hi']
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hR : (∑ i' : Fin m, ∑ l : Fin n,
      (if i = i' then tridiagBlock1D (fun c ↦ K (i, c)) j l else 0) * φ (i', l)) =
      (tridiagBlock1D (fun c ↦ K (i, c)) *ᵥ fun l ↦ φ (i, l)) j := by
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, mulVec, dotProduct]
    · intro i' _ hi'
      simp [Ne.symm hi']
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  rw [hL, hR, paramJacBlock1D_mulVec]

/-- Row-major ordering equivalence `Γ : Fin m × Fin n ≃ Fin (m * n)` given by
`Γ(i, j) = j + i * n` (the 0-indexed version of `j + (i - 1) * n`). -/
@[expose] def gridEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.2.1 + p.1.1 * n, by
    have hp1 : p.1.1 + 1 ≤ m := p.1.2
    have hm1 : (p.1.1 + 1) * n ≤ m * n := Nat.mul_le_mul_right n hp1
    have hp2 : p.2.1 < n := p.2.2
    calc p.2.1 + p.1.1 * n < n + p.1.1 * n := Nat.add_lt_add_right hp2 _
      _ = (p.1.1 + 1) * n := by ring
      _ ≤ m * n := hm1⟩
  invFun k :=
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have hk := k.2
        simp at hk
      · exact hn
    (⟨k.1 / n, (Nat.div_lt_iff_lt_mul hn).mpr (by simp [k.2])⟩,
      ⟨k.1 % n, Nat.mod_lt k.1 hn⟩)
  left_inv p := by
    have hn : 0 < n := Nat.zero_lt_of_lt p.2.2
    ext
    · simp only
      rw [Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.2, zero_add]
    · simp only
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv k := by
    ext
    simp only
    rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]

@[simp, grind =]
theorem gridEquiv_apply (m n : ℕ) (p : Fin m × Fin n) :
    (gridEquiv m n p).1 = p.2.1 + p.1.1 * n :=
  rfl

/-! ### 2. Row Full Rank of Nonzero Rows of `B` (Lemma 3.3) -/

/-- Set `R⁰` of row indices on which a matrix `M` vanishes identically. -/
def zeroRowSet {α β : Type*} (M : Matrix α β ℝ) : Set α :=
  {r | ∀ c, M r c = 0}

theorem mem_zeroRowSet_iff {α β : Type*} (M : Matrix α β ℝ) (r : α) :
    r ∈ zeroRowSet M ↔ ∀ c, M r c = 0 :=
  Iff.rfl

/-- Set `R*` of row indices on which a matrix `M` has at least one nonzero entry. -/
def nonzeroRowSet {α β : Type*} (M : Matrix α β ℝ) : Set α :=
  {r | ∃ c, M r c ≠ 0}

theorem mem_nonzeroRowSet_iff {α β : Type*} (M : Matrix α β ℝ) (r : α) :
    r ∈ nonzeroRowSet M ↔ ∃ c, M r c ≠ 0 :=
  Iff.rfl

/-- `R*` is the complement of `R⁰`. -/
theorem compl_zeroRowSet_eq_nonzeroRowSet {α β : Type*} (M : Matrix α β ℝ) :
    (zeroRowSet M)ᶜ = nonzeroRowSet M := by
  ext r
  simp [zeroRowSet, nonzeroRowSet]

/-- Characterization of the nonzero rows of `paramJac2D φ`. -/
theorem mem_nonzeroRowSet_paramJac2D_iff {m n : ℕ} (φ : Fin m × Fin n → ℝ) (p : Fin m × Fin n) :
    p ∈ nonzeroRowSet (paramJac2D φ) ↔
      φ p ≠ 0 ∨ (∃ hj : p.2.1 + 1 < n, φ (p.1, ⟨p.2.1 + 1, hj⟩) ≠ 0) ∨
        (∃ hj : 0 < p.2.1, φ (p.1, ⟨p.2.1 - 1, by omega⟩) ≠ 0) := by
  rcases p with ⟨i, j⟩
  rw [mem_nonzeroRowSet_iff]
  constructor
  · rintro ⟨⟨i', c⟩, hne⟩
    simp only [paramJac2D_apply] at hne
    by_cases hi : i = i'
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hi).elim)] at hne
      simp only [paramJacBlock1D_apply] at hne
      dsimp only
      have hc := c.2
      have hj := j.2
      split_ifs at hne with hc0 hc1 hc2
      · exact Or.inl hne
      · exact Or.inr (Or.inl ⟨by omega, hne⟩)
      · exact Or.inr (Or.inr ⟨by omega, hne⟩)
      · exact (hne rfl).elim
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hi h).elim)] at hne
      exact (hne rfl).elim
  · rintro (h0 | ⟨hj1, h1⟩ | ⟨hj0, h2⟩)
    · refine ⟨(i, ⟨2 * j.1, by omega⟩), ?_⟩
      simp [paramJac2D_apply, paramJacBlock1D_apply, h0]
    · have hj1' : j.1 + 1 < n := hj1
      refine ⟨(i, ⟨2 * j.1 + 1, by omega⟩), ?_⟩
      simp [paramJac2D_apply, paramJacBlock1D_apply, h1]
    · have hj0' : 0 < j.1 := hj0
      refine ⟨(i, ⟨2 * j.1 - 1, by omega⟩), ?_⟩
      have hne0 : 2 * j.1 - 1 ≠ 2 * j.1 := by omega
      have hne1 : 2 * j.1 - 1 ≠ 2 * j.1 + 1 := by omega
      have heq2 : 2 * j.1 - 1 + 1 = 2 * j.1 := by omega
      simp [paramJac2D_apply, paramJacBlock1D_apply, hne0, hne1, heq2, h2]

private lemma sum_paramJac2D_col_even {m n : ℕ} (φ : Fin m × Fin n → ℝ)
    [Fintype (nonzeroRowSet (paramJac2D φ))]
    (c : nonzeroRowSet (paramJac2D φ) → ℝ)
    (hsum : ∑ r : nonzeroRowSet (paramJac2D φ), c r • paramJac2D φ r.1 = 0)
    (i : Fin m) (j : Fin n) (hφ : φ (i, j) ≠ 0) :
    ∀ hr : (i, j) ∈ nonzeroRowSet (paramJac2D φ), c ⟨(i, j), hr⟩ = 0 := by
  intro hr
  let col : Fin (2 * n - 1) := ⟨2 * j.1, by omega⟩
  have hcol := congrFun hsum (i, col)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
  have hsingle : ∀ r : nonzeroRowSet (paramJac2D φ),
      c r * paramJac2D φ r.1 (i, col) =
        if r = ⟨(i, j), hr⟩ then c ⟨(i, j), hr⟩ * φ (i, j) else 0 := by
    intro r
    rcases r with ⟨⟨i', j'⟩, hr'⟩
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, paramJac2D_apply,
      paramJacBlock1D_apply, col]
    split_ifs <;> try omega
    · obtain ⟨rfl, rfl⟩ : i' = i ∧ j' = j := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      rfl
    all_goals ring
  simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcol
  exact (mul_eq_zero.mp hcol).resolve_right hφ

private lemma sum_paramJac2D_col_odd {m n : ℕ} (φ : Fin m × Fin n → ℝ)
    [Fintype (nonzeroRowSet (paramJac2D φ))]
    (c : nonzeroRowSet (paramJac2D φ) → ℝ)
    (hsum : ∑ r : nonzeroRowSet (paramJac2D φ), c r • paramJac2D φ r.1 = 0)
    (i : Fin m) (j : Fin n) (hj : j.1 + 1 < n) :
    ∀ (hr0 : (i, j) ∈ nonzeroRowSet (paramJac2D φ))
      (hr1 : (i, ⟨j.1 + 1, hj⟩) ∈ nonzeroRowSet (paramJac2D φ)),
      c ⟨(i, j), hr0⟩ * φ (i, ⟨j.1 + 1, hj⟩) + c ⟨(i, ⟨j.1 + 1, hj⟩), hr1⟩ * φ (i, j) = 0 := by
  intro hr0 hr1
  let j₁ : Fin n := ⟨j.1 + 1, hj⟩
  let col : Fin (2 * n - 1) := ⟨2 * j.1 + 1, by omega⟩
  have hcol := congrFun hsum (i, col)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
  have hterms : ∀ r : nonzeroRowSet (paramJac2D φ),
      c r * paramJac2D φ r.1 (i, col) =
        (if r = ⟨(i, j), hr0⟩ then c ⟨(i, j), hr0⟩ * φ (i, j₁) else 0) +
        (if r = ⟨(i, j₁), hr1⟩ then c ⟨(i, j₁), hr1⟩ * φ (i, j) else 0) := by
    intro r
    rcases r with ⟨⟨i', j'⟩, hr'⟩
    simp only [Subtype.mk.injEq, Prod.mk.injEq, Fin.ext_iff, paramJac2D_apply,
      paramJacBlock1D_apply, col, j₁]
    split_ifs <;> try omega
    · obtain ⟨rfl, rfl⟩ : i' = i ∧ j' = j := ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      ring
    · have hi' : i' = i := Fin.ext (by omega)
      have hj' : j' = ⟨j.1 + 1, hj⟩ := Fin.ext (by dsimp only; omega)
      subst hi' hj'
      rw [show (⟨j.1 + 1 - 1, _⟩ : Fin n) = j from Fin.ext (by dsimp only; omega), zero_add]
    all_goals ring
  simp_rw [hterms, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hcol
  exact hcol

/-- **Lemma 3.3**: For any `φ : Fin m × Fin n → ℝ`, the nonzero rows `B(R*, :)` of
`B = paramJac2D φ` are linearly independent. -/
theorem linearIndependent_nonzeroRows_paramJac2D {m n : ℕ} (φ : Fin m × Fin n → ℝ) :
    LinearIndependent ℝ (fun r : nonzeroRowSet (paramJac2D φ) ↦ paramJac2D φ r.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum ⟨⟨i, j⟩, hr⟩
  rcases (mem_nonzeroRowSet_paramJac2D_iff φ (i, j)).mp hr with h0 | ⟨hj1, h1⟩ | ⟨hj0, h2⟩
  · exact sum_paramJac2D_col_even φ c hsum i j h0 hr
  · have hr1 : (i, ⟨j.1 + 1, hj1⟩) ∈ nonzeroRowSet (paramJac2D φ) :=
      (mem_nonzeroRowSet_paramJac2D_iff φ (i, ⟨j.1 + 1, hj1⟩)).mpr (Or.inl h1)
    have hc1 : c ⟨(i, ⟨j.1 + 1, hj1⟩), hr1⟩ = 0 :=
      sum_paramJac2D_col_even φ c hsum i ⟨j.1 + 1, hj1⟩ h1 hr1
    have hrel := sum_paramJac2D_col_odd φ c hsum i j hj1 hr hr1
    rw [hc1, zero_mul, add_zero] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right h1
  · have hj0' : 0 < j.1 := hj0
    let j₀ : Fin n := ⟨j.1 - 1, by omega⟩
    have hj0_succ : j₀.1 + 1 < n := by dsimp [j₀]; omega
    have hj_eq : (⟨j₀.1 + 1, hj0_succ⟩ : Fin n) = j := by ext; dsimp [j₀]; omega
    have hr0 : (i, j₀) ∈ nonzeroRowSet (paramJac2D φ) :=
      (mem_nonzeroRowSet_paramJac2D_iff φ (i, j₀)).mpr (Or.inl h2)
    have hc0 : c ⟨(i, j₀), hr0⟩ = 0 :=
      sum_paramJac2D_col_even φ c hsum i j₀ h2 hr0
    have hr0_succ : (i, ⟨j₀.1 + 1, hj0_succ⟩) ∈ nonzeroRowSet (paramJac2D φ) := by
      simpa [hj_eq] using hr
    have hrel := sum_paramJac2D_col_odd φ c hsum i j₀ hj0_succ hr0 hr0_succ
    have hrel' : c ⟨(i, j₀), hr0⟩ * φ (i, j) + c ⟨(i, j), hr⟩ * φ (i, j₀) = 0 := by
      simpa [hj_eq] using hrel
    rw [hc0, zero_mul, zero_add] at hrel'
    exact (mul_eq_zero.mp hrel').resolve_right h2

/-! ### 3. Simple Eigenvalues of `A(K) + D` Almost Everywhere (Lemma 3.4) -/

/-- A square real matrix has simple eigenvalues if its characteristic polynomial is separable
(i.e. has no repeated roots over an algebraic closure). -/
def HasSimpleEigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) : Prop :=
  M.charpoly.Separable

theorem hasSimpleEigenvalues_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    HasSimpleEigenvalues M ↔ M.charpoly.Separable :=
  Iff.rfl

/-- Over a field, a monic polynomial is separable if and only if its discriminant is nonzero. -/
theorem separable_iff_discr_ne_zero_of_monic {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) :
    f.Separable ↔ f.discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos f.natDegree with hdeg0 | hdegpos
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg0
    subst hf1
    rw [← Polynomial.C_1, Polynomial.discr_C]
    simp [Polynomial.separable_one]
  · have hdeg_pos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdegpos
    have hdeg_le : (Polynomial.derivative f).natDegree ≤ f.natDegree - 1 :=
      Polynomial.natDegree_derivative_le f
    let k := f.natDegree - 1 - (Polynomial.derivative f).natDegree
    have hk : (Polynomial.derivative f).natDegree + k = f.natDegree - 1 :=
      Nat.add_sub_of_le hdeg_le
    have hres_pad :
        Polynomial.resultant f (Polynomial.derivative f) f.natDegree (f.natDegree - 1) =
          Polynomial.resultant f (Polynomial.derivative f) := by
      rw [← hk, Polynomial.resultant_add_right_deg (f := f) (g := Polynomial.derivative f)
        (m := f.natDegree) (n := (Polynomial.derivative f).natDegree) k le_rfl,
        Polynomial.coeff_natDegree, hf.leadingCoeff, one_pow, one_mul]
    have hres := Polynomial.resultant_deriv hdeg_pos
    rw [hf.leadingCoeff, mul_one, hres_pad] at hres
    have hsign_ne : ((-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2)) ≠ 0 :=
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hres_zero_iff : Polynomial.resultant f (Polynomial.derivative f) = 0 ↔ ¬ f.Separable := by
      rw [Polynomial.resultant_eq_zero_iff, Polynomial.separable_def]
      simp [hf.ne_zero]
    constructor
    · intro hsep hdiscr
      exact (hres_zero_iff.mp (by rw [hres, hdiscr, mul_zero])) hsep
    · intro hdiscr
      by_contra hnsep
      have h0 : (-1 : K) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.discr = 0 := by
        rw [← hres]
        exact hres_zero_iff.mpr hnsep
      exact hdiscr ((mul_eq_zero.mp h0).resolve_left hsign_ne)

/-- A real square matrix has simple eigenvalues if and only if the discriminant of its
characteristic polynomial is nonzero. -/
theorem hasSimpleEigenvalues_iff_discr_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    HasSimpleEigenvalues M ↔ M.charpoly.discr ≠ 0 :=
  separable_iff_discr_ne_zero_of_monic M.charpoly_monic

/-- Universal block-tridiagonal matrix `A(X)` over the multivariate polynomial ring
`MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ`. -/
@[expose] noncomputable def universalBlockTridiag2D (m n : ℕ) :
    Matrix (Fin m × Fin n) (Fin m × Fin n) (MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ) :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      if h0 : p.2.1 = q.2.1 then MvPolynomial.X (p.1, ⟨2 * p.2.1, by omega⟩)
      else if h1 : p.2.1 + 1 = q.2.1 then MvPolynomial.X (p.1, ⟨2 * p.2.1 + 1, by omega⟩)
      else if h2 : q.2.1 + 1 = p.2.1 then MvPolynomial.X (p.1, ⟨2 * q.2.1 + 1, by omega⟩)
      else 0
    else 0

theorem universalBlockTridiag2D_def (m n : ℕ) :
    universalBlockTridiag2D m n =
      Matrix.of fun p q ↦
        if p.1 = q.1 then
          if h0 : p.2.1 = q.2.1 then MvPolynomial.X (p.1, ⟨2 * p.2.1, by omega⟩)
          else if h1 : p.2.1 + 1 = q.2.1 then MvPolynomial.X (p.1, ⟨2 * p.2.1 + 1, by omega⟩)
          else if h2 : q.2.1 + 1 = p.2.1 then MvPolynomial.X (p.1, ⟨2 * q.2.1 + 1, by omega⟩)
          else 0
        else 0 :=
  rfl

@[simp, grind =]
theorem universalBlockTridiag2D_apply (m n : ℕ) (p q : Fin m × Fin n) :
    universalBlockTridiag2D m n p q =
      if p.1 = q.1 then
        if h0 : p.2.1 = q.2.1 then MvPolynomial.X (p.1, ⟨2 * p.2.1, by omega⟩)
        else if h1 : p.2.1 + 1 = q.2.1 then MvPolynomial.X (p.1, ⟨2 * p.2.1 + 1, by omega⟩)
        else if h2 : q.2.1 + 1 = p.2.1 then MvPolynomial.X (p.1, ⟨2 * q.2.1 + 1, by omega⟩)
        else 0
      else 0 :=
  rfl

/-- Discriminant polynomial `R(K) = discr(det(x I - (A(K) + D)))` in `MvPolynomial`. -/
@[expose] noncomputable def charpolyDiscriminantPoly2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ :=
  (universalBlockTridiag2D m n + D.map MvPolynomial.C).charpoly.discr

/-- Evaluating `charpolyDiscriminantPoly2D D` at `K` yields
`(randomBlockTridiag2D K + D).charpoly.discr`. -/
theorem eval_charpolyDiscriminantPoly2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) (K : TridiagParam2D m n) :
    MvPolynomial.eval K (charpolyDiscriminantPoly2D D) =
      (randomBlockTridiag2D K + D).charpoly.discr := by
  have hmat : (universalBlockTridiag2D m n + D.map MvPolynomial.C).map (MvPolynomial.eval K) =
      randomBlockTridiag2D K + D := by
    ext p q
    simp only [Matrix.map_apply, Matrix.add_apply, universalBlockTridiag2D,
      randomBlockTridiag2D_apply, tridiagBlock1D_apply, Matrix.of_apply]
    rw [map_add, MvPolynomial.eval_C]
    congr 1
    split_ifs <;> simp
  have hchar :
      ((universalBlockTridiag2D m n + D.map MvPolynomial.C).map (MvPolynomial.eval K)).charpoly =
      (universalBlockTridiag2D m n + D.map MvPolynomial.C).charpoly.map (MvPolynomial.eval K) := by
    simp only [Matrix.charpoly, Matrix.charmatrix_map]
    exact (RingHom.map_det (Polynomial.mapRingHom (MvPolynomial.eval K)) _).symm
  rw [charpolyDiscriminantPoly2D,
    ringHom_map_discr_of_monic (MvPolynomial.eval K)
      (universalBlockTridiag2D m n + D.map MvPolynomial.C).charpoly_monic,
    ← hchar, hmat]

private def diagPerturbParam (m n : ℕ) (t : ℝ) : TridiagParam2D m n :=
  fun ic ↦
    if h : ic.2.1 % 2 = 0 then
      t * (((gridEquiv m n (ic.1, ⟨ic.2.1 / 2, by omega⟩)).1 : ℝ) + 1)
    else 0

private lemma randomBlockTridiag2D_diagPerturbParam {m n : ℕ} (t : ℝ) :
    randomBlockTridiag2D (diagPerturbParam m n t) =
      Matrix.diagonal (fun p : Fin m × Fin n ↦ t * (((gridEquiv m n p).1 : ℝ) + 1)) := by
  ext p q
  simp only [randomBlockTridiag2D_apply, tridiagBlock1D_apply, Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq
    simp only [ite_true, dite_true, diagPerturbParam]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hpq h).elim)]
    by_cases hp1 : p.1 = q.1
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hp1).elim)]
      have hp2 : p.2.1 ≠ q.2.1 := fun h ↦ hpq (Prod.ext hp1 (Fin.ext h))
      rw [dite_eq_right_iff.mpr (fun h ↦ (hp2 h).elim)]
      have := p.2.2
      have := q.2.2
      split_ifs <;> simp [diagPerturbParam]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hp1 h).elim)]

private lemma separable_charpoly_of_distinct_real_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (r : Fin (Fintype.card ι) → ℝ) (hinj : Function.Injective r)
    (hroot : ∀ k, M.charpoly.IsRoot (r k)) :
    M.charpoly.Separable := by
  let p := M.charpoly
  have hp_ne : p ≠ 0 := M.charpoly_monic.ne_zero
  have hdeg : p.natDegree = Fintype.card ι := M.charpoly_natDegree_eq_dim
  have hsub : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]
    exact hroot k
  have hcard1 : Fintype.card ι ≤ p.roots.toFinset.card := by
    calc Fintype.card ι = (Finset.univ.image r).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hcard2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have hcard3 : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have hroots_eq : p.roots.card = p.natDegree := by omega
  have hfinset_eq : p.roots.toFinset.card = p.roots.card := by omega
  have hsplits : p.Splits := Polynomial.splits_iff_card_roots.mpr hroots_eq
  have hnodup : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp hfinset_eq
  exact (Polynomial.nodup_roots_iff_of_splits hp_ne hsplits).mp hnodup

private lemma continuous_det_shift_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (D : Matrix ι ι ℝ) (x : ℝ) :
    Continuous (fun s : ℝ ↦ (Matrix.scalar ι x - (Matrix.diagonal d + s • D)).det) := by
  simp_rw [Matrix.det_apply]
  fun_prop

private lemma det_shift_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (D : Matrix ι ι ℝ) (x : ℝ) :
    (Matrix.scalar ι x - (Matrix.diagonal d + (0 : ℝ) • D)).det = ∏ i : ι, (x - d i) := by
  have hmat : Matrix.scalar ι x - (Matrix.diagonal d + (0 : ℝ) • D) =
      Matrix.diagonal (fun i ↦ x - d i) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.scalar_apply, zero_smul, add_zero, Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hmat, Matrix.det_diagonal]

private lemma prod_half_int_sign {N : ℕ} (e : Fin N ≃ Fin N) (k : Fin N) :
    (∏ i : Fin N, ((k.1 : ℝ) + 1 / 2 - ((e i).1 : ℝ) - 1)) *
      (-1 : ℝ) ^ (N - k.1) > 0 ∧
    (∏ i : Fin N, ((k.1 : ℝ) + 3 / 2 - ((e i).1 : ℝ) - 1)) *
      (-1 : ℝ) ^ (N - (k.1 + 1)) > 0 := by
  have hreindex : ∀ f : Fin N → ℝ, (∏ i : Fin N, f (e i)) = ∏ j : Fin N, f j :=
    fun f ↦ Equiv.prod_comp e f
  rw [hreindex (fun j ↦ (k.1 : ℝ) + 1 / 2 - (j.1 : ℝ) - 1),
    hreindex (fun j ↦ (k.1 : ℝ) + 3 / 2 - (j.1 : ℝ) - 1)]
  constructor
  · have hterm : ∀ j : Fin N,
        0 < ((k.1 : ℝ) + 1 / 2 - (j.1 : ℝ) - 1) * (if j.1 < k.1 then 1 else -1) := by
      intro j
      split_ifs with hjk
      · have : (j.1 : ℝ) + 1 ≤ (k.1 : ℝ) := by exact_mod_cast hjk
        linarith
      · have : (k.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast not_lt.mp hjk
        linarith
    have hprod : 0 < ∏ j : Fin N,
        (((k.1 : ℝ) + 1 / 2 - (j.1 : ℝ) - 1) * (if j.1 < k.1 then 1 else -1)) :=
      Finset.prod_pos fun j _ ↦ hterm j
    rw [Finset.prod_mul_distrib] at hprod
    have hsign : (∏ j : Fin N, (if j.1 < k.1 then (1 : ℝ) else -1)) = (-1 : ℝ) ^ (N - k.1) := by
      have hcard : (Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 < k.1)).card = N - k.1 := by
        have hsub : (Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 < k.1)) =
            Finset.univ \ (Finset.univ.filter (fun j : Fin N ↦ j.1 < k.1)) := by
          ext j; simp
        have hlt_card : (Finset.univ.filter (fun j : Fin N ↦ j.1 < k.1)).card = k.1 := by
          rw [← Fin.card_Iio]
          congr 1
          ext j
          simp
        rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hlt_card]
      simp only [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
    rwa [hsign] at hprod
  · have hterm : ∀ j : Fin N,
        0 < ((k.1 : ℝ) + 3 / 2 - (j.1 : ℝ) - 1) * (if j.1 ≤ k.1 then 1 else -1) := by
      intro j
      split_ifs with hjk
      · have : (j.1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hjk
        linarith
      · have : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast not_le.mp hjk
        linarith
    have hprod : 0 < ∏ j : Fin N,
        (((k.1 : ℝ) + 3 / 2 - (j.1 : ℝ) - 1) * (if j.1 ≤ k.1 then 1 else -1)) :=
      Finset.prod_pos fun j _ ↦ hterm j
    rw [Finset.prod_mul_distrib] at hprod
    have hsign : (∏ j : Fin N, (if j.1 ≤ k.1 then (1 : ℝ) else -1)) =
        (-1 : ℝ) ^ (N - (k.1 + 1)) := by
      have hcard : (Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 ≤ k.1)).card = N - (k.1 + 1) := by
        have hsub : (Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 ≤ k.1)) =
            Finset.univ \ (Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ k.1)) := by
          ext j; simp
        have hle_card : (Finset.univ.filter (fun j : Fin N ↦ j.1 ≤ k.1)).card = k.1 + 1 := by
          rw [← Fin.card_Iic]
          congr 1
          ext j
          simp
        rw [hsub, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hle_card]
      simp only [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard]
    rwa [hsign] at hprod

/-- The discriminant polynomial `charpolyDiscriminantPoly2D D` is not identically zero. -/
theorem charpolyDiscriminantPoly2D_ne_zero {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    charpolyDiscriminantPoly2D D ≠ 0 := by
  intro hzero
  have heval : ∀ K : TridiagParam2D m n, (randomBlockTridiag2D K + D).charpoly.discr = 0 := by
    intro K
    rw [← eval_charpolyDiscriminantPoly2D D K, hzero, map_zero]
  rcases Nat.eq_zero_or_pos (m * n) with hN0 | hNpos
  · have hdeg0 : (randomBlockTridiag2D (0 : TridiagParam2D m n) + D).charpoly.natDegree = 0 := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        hN0]
    have hsep := (separable_iff_discr_ne_zero_of_monic
      (randomBlockTridiag2D (0 : TridiagParam2D m n) + D).charpoly_monic).mp
      (by
        rw [Polynomial.eq_one_of_monic_natDegree_zero
          (randomBlockTridiag2D (0 : TridiagParam2D m n) + D).charpoly_monic hdeg0]
        exact Polynomial.separable_one)
    exact hsep (heval 0)
  · let d : Fin m × Fin n → ℝ := fun p ↦ ((gridEquiv m n p).1 : ℝ) + 1
    let g : Fin (m * n) → ℝ → ℝ := fun k s ↦
      (Matrix.scalar (Fin m × Fin n) ((k.1 : ℝ) + 1 / 2) - (Matrix.diagonal d + s • D)).det *
        (-1 : ℝ) ^ (m * n - k.1)
    let h : Fin (m * n) → ℝ → ℝ := fun k s ↦
      (Matrix.scalar (Fin m × Fin n) ((k.1 : ℝ) + 3 / 2) - (Matrix.diagonal d + s • D)).det *
        (-1 : ℝ) ^ (m * n - (k.1 + 1))
    have hg0 : ∀ k : Fin (m * n), 0 < g k 0 := by
      intro k
      dsimp only [g]
      rw [det_shift_zero]
      have hre : (∏ p : Fin m × Fin n, ((k.1 : ℝ) + 1 / 2 - d p)) =
          ∏ i : Fin (m * n), ((k.1 : ℝ) + 1 / 2 - (((Equiv.refl (Fin (m * n))) i).1 : ℝ) - 1) := by
        rw [← Equiv.prod_comp (gridEquiv m n).symm]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [d]
        simp only [Equiv.apply_symm_apply, Equiv.refl_apply]
        ring
      rw [hre]
      exact (prod_half_int_sign (Equiv.refl (Fin (m * n))) k).1
    have hh0 : ∀ k : Fin (m * n), 0 < h k 0 := by
      intro k
      dsimp only [h]
      rw [det_shift_zero]
      have hre : (∏ p : Fin m × Fin n, ((k.1 : ℝ) + 3 / 2 - d p)) =
          ∏ i : Fin (m * n), ((k.1 : ℝ) + 3 / 2 - (((Equiv.refl (Fin (m * n))) i).1 : ℝ) - 1) := by
        rw [← Equiv.prod_comp (gridEquiv m n).symm]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [d]
        simp only [Equiv.apply_symm_apply, Equiv.refl_apply]
        ring
      rw [hre]
      exact (prod_half_int_sign (Equiv.refl (Fin (m * n))) k).2
    have hcont_g : ∀ k : Fin (m * n), Continuous (g k) :=
      fun k ↦ (continuous_det_shift_smul d D _).mul continuous_const
    have hcont_h : ∀ k : Fin (m * n), Continuous (h k) :=
      fun k ↦ (continuous_det_shift_smul d D _).mul continuous_const
    have hev : ∀ᶠ s in nhds (0 : ℝ), ∀ k : Fin (m * n), 0 < g k s ∧ 0 < h k s := by
      rw [Filter.eventually_all]
      intro k
      exact ((hcont_g k).continuousAt.eventually (eventually_gt_nhds (hg0 k))).and
        ((hcont_h k).continuousAt.eventually (eventually_gt_nhds (hh0 k)))
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
    let s : ℝ := δ / 2
    have hspos : 0 < s := half_pos hδpos
    have hsdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hspos]
      exact half_lt_self hδpos
    have hsigns := hδ hsdist
    let B : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := Matrix.diagonal d + s • D
    have hroots : ∀ k : Fin (m * n), ∃ μ ∈ Set.Ioo ((k.1 : ℝ) + 1 / 2) ((k.1 : ℝ) + 3 / 2),
        B.charpoly.IsRoot μ := by
      intro k
      let f : ℝ → ℝ := fun x ↦ B.charpoly.eval x * (-1 : ℝ) ^ (m * n - k.1)
      have hf_cont : Continuous f := B.charpoly.continuous.mul continuous_const
      have hfa : 0 < f ((k.1 : ℝ) + 1 / 2) := by
        simpa [f, g, B, Matrix.eval_charpoly] using (hsigns k).1
      have hfb : f ((k.1 : ℝ) + 3 / 2) < 0 := by
        have hpos := (hsigns k).2
        have hexp : m * n - k.1 = (m * n - (k.1 + 1)) + 1 := by omega
        have hrel : f ((k.1 : ℝ) + 3 / 2) = -h k s := by
          simp only [f, h, B, Matrix.eval_charpoly, hexp, pow_succ]
          ring
        linarith
      have hle : (k.1 : ℝ) + 1 / 2 ≤ (k.1 : ℝ) + 3 / 2 := by linarith
      have h0mem : (0 : ℝ) ∈ Set.Ioo (f ((k.1 : ℝ) + 3 / 2)) (f ((k.1 : ℝ) + 1 / 2)) :=
        ⟨hfb, hfa⟩
      obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Ioo' hle hf_cont.continuousOn h0mem
      refine ⟨μ, hμ_mem, ?_⟩
      have hsign_ne : ((-1 : ℝ) ^ (m * n - k.1)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      exact (mul_eq_zero.mp hμ_eq).resolve_right hsign_ne
    choose r hr_mem hr_root using hroots
    have hr_inj : Function.Injective r := by
      intro k₁ k₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have h1 : r k₁ < (k₁.1 : ℝ) + 3 / 2 := (hr_mem k₁).2
        have h2 : (k₂.1 : ℝ) + 1 / 2 < r k₂ := (hr_mem k₂).1
        have h3 : (k₁.1 : ℝ) + 1 ≤ (k₂.1 : ℝ) := by exact_mod_cast hlt
        linarith
      · have h1 : r k₂ < (k₂.1 : ℝ) + 3 / 2 := (hr_mem k₂).2
        have h2 : (k₁.1 : ℝ) + 1 / 2 < r k₁ := (hr_mem k₁).1
        have h3 : (k₂.1 : ℝ) + 1 ≤ (k₁.1 : ℝ) := by exact_mod_cast hgt
        linarith
    have hcard_eq : Fintype.card (Fin m × Fin n) = m * n := by
      simp
    let r' : Fin (Fintype.card (Fin m × Fin n)) → ℝ := fun k ↦ r (finCongr hcard_eq k)
    have hr'_inj : Function.Injective r' := hr_inj.comp (finCongr hcard_eq).injective
    have hr'_root : ∀ k, B.charpoly.IsRoot (r' k) := fun k ↦ hr_root (finCongr hcard_eq k)
    have hB_sep : HasSimpleEigenvalues B :=
      separable_charpoly_of_distinct_real_roots B r' hr'_inj hr'_root
    let t : ℝ := s⁻¹
    have htpos : 0 < t := inv_pos.mpr hspos
    have hM_eq : randomBlockTridiag2D (diagPerturbParam m n t) + D = t • B := by
      rw [randomBlockTridiag2D_diagPerturbParam]
      ext p q
      simp only [B, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, d, t]
      split_ifs <;> simp [mul_add, inv_mul_cancel_left₀ hspos.ne']
    have hM_roots : ∀ k, (randomBlockTridiag2D (diagPerturbParam m n t) + D).charpoly.IsRoot
        (t * r' k) := by
      intro k
      rw [hM_eq, Polynomial.IsRoot, Matrix.eval_charpoly]
      have hmat : Matrix.scalar (Fin m × Fin n) (t * r' k) - t • B =
          t • (Matrix.scalar (Fin m × Fin n) (r' k) - B) := by
        ext p q
        simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply,
          smul_eq_mul]
        split_ifs <;> ring
      rw [hmat, Matrix.det_smul, ← Matrix.eval_charpoly,
        show B.charpoly.eval (r' k) = 0 from hr'_root k, mul_zero]
    have hM_sep : HasSimpleEigenvalues (randomBlockTridiag2D (diagPerturbParam m n t) + D) :=
      separable_charpoly_of_distinct_real_roots _ (fun k ↦ t * r' k)
        ((mul_right_injective₀ htpos.ne').comp hr'_inj) hM_roots
    exact ((hasSimpleEigenvalues_iff_discr_ne_zero _).mp hM_sep) (heval (diagPerturbParam m n t))

/-- If `Q * A₁ * P = Matrix.diagonal d` with `Q * P = 1`, `Function.Injective d`, and
`2 ≤ Fintype.card ι`, then for every matrix `B` there exists `S > 1` such that `S • A₁ + B` has
simple eigenvalues. -/
theorem exists_gt_one_hasSimpleEigenvalues_smul_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (A₁ B P Q : Matrix ι ι ℝ) (d : ι → ℝ) (hQP : Q * P = 1)
    (hconj : Q * A₁ * P = Matrix.diagonal d) (hd_inj : Function.Injective d) :
    ∃ S : ℝ, 1 < S ∧ HasSimpleEigenvalues (S • A₁ + B) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Δ : Finset ℝ := Finset.univ.offDiag.image fun pq : ι × ι ↦ |d pq.1 - d pq.2|
  have hΔ_ne : Δ.Nonempty := by
    have h01 : e.symm ⟨0, by omega⟩ ≠ e.symm ⟨1, by omega⟩ :=
      fun h ↦ by simpa using congrArg e h
    exact ⟨_, Finset.mem_image.mpr ⟨(e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩),
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, h01⟩, rfl⟩⟩
  have hΔ_pos : 0 < Δ.min' hΔ_ne := by
    obtain ⟨pq, hpq, hmin⟩ := Finset.mem_image.mp (Δ.min'_mem hΔ_ne)
    rw [← hmin]
    exact abs_sub_pos.mpr (hd_inj.ne (Finset.mem_offDiag.mp hpq).2.2)
  let δ : ℝ := Δ.min' hΔ_ne / 3
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hsep : ∀ {i j : ι}, i ≠ j → 3 * δ ≤ |d i - d j| := fun {i j} hij ↦ by
    have hle := Δ.min'_le _ (Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩, rfl⟩)
    dsimp [δ]; linarith
  let B' : Matrix ι ι ℝ := Q * B * P
  let Tneg (i : ι) : Finset ι := Finset.univ.filter fun j : ι ↦ d i < d j
  let Sneg (i : ι) : Finset ι := insert i (Tneg i)
  let g (i : ι) (s : ℝ) : ℝ :=
    (Matrix.scalar ι (d i - δ) - (Matrix.diagonal d + s • B')).det *
      (-1 : ℝ) ^ ((Tneg i).card + 1)
  let h (i : ι) (s : ℝ) : ℝ :=
    (Matrix.scalar ι (d i + δ) - (Matrix.diagonal d + s • B')).det * (-1 : ℝ) ^ (Tneg i).card
  have hg0 : ∀ i : ι, 0 < g i 0 := fun i ↦ by
    dsimp only [g]
    rw [det_shift_zero]
    have hprod : 0 < ∏ j : ι, ((d i - δ - d j) * (if j ∈ Sneg i then (-1 : ℝ) else 1)) :=
      Finset.prod_pos fun j _ ↦ by
        split_ifs with hj
        · rcases Finset.mem_insert.mp hj with rfl | hlt
          · linarith
          · have hlt' : d i < d j := (Finset.mem_filter.mp hlt).2
            linarith
        · have hij : i ≠ j := fun heq ↦ hj (heq ▸ Finset.mem_insert_self i _)
          have hle : d j ≤ d i := not_lt.mp fun hlt ↦
            hj (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
          have h3 := hsep hij
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h3
          linarith
    rw [Finset.prod_mul_distrib] at hprod
    have hsign : (∏ j : ι, (if j ∈ Sneg i then (-1 : ℝ) else 1)) =
        (-1 : ℝ) ^ ((Tneg i).card + 1) := by
      have hf : Finset.univ.filter (· ∈ Sneg i) = Sneg i := by ext j; simp
      have hni : i ∉ Tneg i := fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2
      simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hf, Sneg,
        Finset.card_insert_of_notMem hni]
    rwa [hsign] at hprod
  have hh0 : ∀ i : ι, 0 < h i 0 := fun i ↦ by
    dsimp only [h]
    rw [det_shift_zero]
    have hprod : 0 < ∏ j : ι, ((d i + δ - d j) * (if j ∈ Tneg i then (-1 : ℝ) else 1)) :=
      Finset.prod_pos fun j _ ↦ by
        split_ifs with hj
        · have hlt : d i < d j := (Finset.mem_filter.mp hj).2
          have hij : i ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
          have h3 := hsep hij
          rw [abs_of_neg (sub_neg.mpr hlt)] at h3
          linarith
        · have hle : d j ≤ d i := not_lt.mp fun hlt ↦
            hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          linarith
    rw [Finset.prod_mul_distrib] at hprod
    have hsign : (∏ j : ι, (if j ∈ Tneg i then (-1 : ℝ) else 1)) = (-1 : ℝ) ^ (Tneg i).card := by
      have hf : Finset.univ.filter (· ∈ Tneg i) = Tneg i := by ext j; simp
      simp only [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hf]
    rwa [hsign] at hprod
  have hev : ∀ᶠ s in nhds (0 : ℝ), ∀ i : ι, 0 < g i s ∧ 0 < h i s := by
    rw [Filter.eventually_all]
    intro i
    exact (((continuous_det_shift_smul d B' _).mul continuous_const).continuousAt.eventually
      (eventually_gt_nhds (hg0 i))).and
      (((continuous_det_shift_smul d B' _).mul continuous_const).continuousAt.eventually
        (eventually_gt_nhds (hh0 i)))
  obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp hev
  let s : ℝ := min (η / 2) (1 / 2)
  have hs_pos : 0 < s := lt_min (half_pos hη_pos) (by norm_num)
  have hs_lt1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsigns : ∀ i : ι, 0 < g i s ∧ 0 < h i s := hη <| by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
  let C : Matrix ι ι ℝ := Matrix.diagonal d + s • B'
  have hroots : ∀ i : ι, ∃ μ ∈ Set.Ioo (d i - δ) (d i + δ), C.charpoly.IsRoot μ := fun i ↦ by
    let f : ℝ → ℝ := fun x ↦ C.charpoly.eval x * (-1 : ℝ) ^ ((Tneg i).card + 1)
    have hfa : 0 < f (d i - δ) := by simpa [f, g, C, Matrix.eval_charpoly] using (hsigns i).1
    have hfb : f (d i + δ) < 0 := by
      have hpos := (hsigns i).2
      have hrel : f (d i + δ) = -h i s := by
        simp only [f, h, C, Matrix.eval_charpoly, pow_succ]; ring
      linarith
    obtain ⟨μ, hμ_mem, hμ_eq⟩ := intermediate_value_Ioo' (by linarith : d i - δ ≤ d i + δ)
      (C.charpoly.continuous.mul continuous_const).continuousOn ⟨hfb, hfa⟩
    exact ⟨μ, hμ_mem, (mul_eq_zero.mp hμ_eq).resolve_right
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))⟩
  choose μ hμ_mem hμ_root using hroots
  have hμ_inj : Function.Injective μ := fun i j hij ↦ by
    by_contra hne
    have h3 := hsep hne
    have hi1 := (hμ_mem i).1; have hi2 := (hμ_mem i).2
    have hj1 := (hμ_mem j).1; have hj2 := (hμ_mem j).2
    rcases lt_or_gt_of_ne (hd_inj.ne hne) with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr hlt)] at h3; linarith
    · rw [abs_of_pos (sub_pos.mpr hgt)] at h3; linarith
  let S : ℝ := s⁻¹
  have hS_pos : 0 < S := inv_pos.mpr hs_pos
  have hS_gt1 : 1 < S := by rw [lt_inv_comm₀ zero_lt_one hs_pos, inv_one]; exact hs_lt1
  have hSs : S * s = 1 := inv_mul_cancel₀ hs_pos.ne'
  have hQP_det : Q.det * P.det = 1 := by rw [← Matrix.det_mul, hQP, Matrix.det_one]
  have hQ_ne : Q.det ≠ 0 := fun h0 ↦ by simp [h0] at hQP_det
  have hP_ne : P.det ≠ 0 := fun h0 ↦ by simp [h0] at hQP_det
  have hS_roots : ∀ k : Fin (Fintype.card ι),
      (S • A₁ + B).charpoly.IsRoot (S * μ (e.symm k)) := fun k ↦ by
    let i := e.symm k
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    have hmat : Q * (Matrix.scalar ι (S * μ i) - (S • A₁ + B)) * P =
        S • (Matrix.scalar ι (μ i) - C) := by
      have hsc1 : Matrix.scalar ι (S * μ i) = (S * μ i) • (1 : Matrix ι ι ℝ) := by
        ext a b; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      have hsc2 : Matrix.scalar ι (μ i) = μ i • (1 : Matrix ι ι ℝ) := by
        ext a b; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      have hQB : Q * (S • A₁ + B) * P = S • Matrix.diagonal d + B' := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hconj]
      dsimp only [C]
      rw [Matrix.mul_sub, Matrix.sub_mul, hsc1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hQP, hQB, hsc2, smul_sub, smul_add, smul_smul, smul_smul, hSs, one_smul]
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_smul, ← Matrix.eval_charpoly,
      ← Matrix.eval_charpoly, show C.charpoly.eval (μ i) = 0 from hμ_root i, mul_zero] at hdet
    rw [← Matrix.eval_charpoly]
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hdet).resolve_right hP_ne)).resolve_left hQ_ne)
  exact ⟨S, hS_gt1, separable_charpoly_of_distinct_real_roots (S • A₁ + B)
    (fun k ↦ S * μ (e.symm k))
    ((mul_right_injective₀ hS_pos.ne').comp (hμ_inj.comp e.symm.injective)) hS_roots⟩

/-- Exceptional parameter set `U₁ = {K | ¬ HasSimpleEigenvalues (A(K) + D)}` where `A(K) + D`
has at least one repeated eigenvalue. -/
@[expose] def multipleEigenvalueSet2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    Set (TridiagParam2D m n) :=
  {K | ¬ HasSimpleEigenvalues (randomBlockTridiag2D K + D)}

/-- `multipleEigenvalueSet2D D` coincides with the zero locus of `charpolyDiscriminantPoly2D D`. -/
theorem multipleEigenvalueSet2D_eq_zeroLocus {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    multipleEigenvalueSet2D D =
      {K : TridiagParam2D m n | MvPolynomial.eval K (charpolyDiscriminantPoly2D D) = 0} := by
  ext K
  simp only [multipleEigenvalueSet2D, Set.mem_ofPred_eq, hasSimpleEigenvalues_iff_discr_ne_zero,
    not_not, eval_charpolyDiscriminantPoly2D]

/-- For `2 ≤ m * n`, the discriminant polynomial `charpolyDiscriminantPoly2D D` is non-unit. -/
theorem not_isUnit_charpolyDiscriminantPoly2D {m n : ℕ} (hmn : 2 ≤ m * n)
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    ¬ IsUnit (charpolyDiscriminantPoly2D D) := by
  intro hunit
  obtain ⟨c, _, hC⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hunit
  have heval : ∀ K : TridiagParam2D m n, (randomBlockTridiag2D K + D).charpoly.discr = c := by
    intro K
    rw [← eval_charpolyDiscriminantPoly2D D K, hC, MvPolynomial.eval_C]
  let d : Fin m × Fin n → ℝ := fun p ↦ ((gridEquiv m n p).1 : ℝ) + 1
  have hd_inj : Function.Injective d := fun p q h ↦
    (gridEquiv m n).injective (Fin.ext (by
      have : ((gridEquiv m n p).1 : ℝ) = ((gridEquiv m n q).1 : ℝ) := by linarith
      exact_mod_cast this))
  have hc0 : (Matrix.diagonal d).charpoly.discr ≠ 0 := by
    rw [← hasSimpleEigenvalues_iff_discr_ne_zero]
    let e := Fintype.equivFin (Fin m × Fin n)
    refine separable_charpoly_of_distinct_real_roots (Matrix.diagonal d)
      (fun k ↦ d (e.symm k)) (hd_inj.comp e.symm.injective) ?_
    intro k
    rw [Polynomial.IsRoot, Matrix.eval_charpoly]
    have hmat : Matrix.scalar (Fin m × Fin n) (d (e.symm k)) -
        Matrix.diagonal d =
        Matrix.diagonal fun p ↦ d (e.symm k) - d p := by
      ext p q; simp [Matrix.scalar_apply, Matrix.diagonal_apply]; split_ifs <;> ring
    rw [hmat, Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ (e.symm k)) (sub_self _)
  let M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ[X] :=
    Matrix.diagonal (fun p ↦ Polynomial.C (d p)) +
      D.map (fun a ↦ Polynomial.X * Polynomial.C a)
  let q : ℝ[X] := M.charpoly.discr
  have hq_eval : ∀ s : ℝ, q.eval s = (Matrix.diagonal d + s • D).charpoly.discr := by
    intro s
    have hmat : M.map (Polynomial.evalRingHom s) = Matrix.diagonal d + s • D := by
      ext p q'; simp [M, Matrix.diagonal_apply]; split_ifs <;> simp [mul_comm]
    have hchar : (M.map (Polynomial.evalRingHom s)).charpoly =
        M.charpoly.map (Polynomial.evalRingHom s) := by
      simp only [Matrix.charpoly, Matrix.charmatrix_map]
      exact (RingHom.map_det (Polynomial.mapRingHom (Polynomial.evalRingHom s)) _).symm
    change (Polynomial.evalRingHom s) q = _
    rw [ringHom_map_discr_of_monic (Polynomial.evalRingHom s) M.charpoly_monic, ← hchar, hmat]
  have hcont : Continuous fun s : ℝ ↦ (Matrix.diagonal d + s • D).charpoly.discr := by
    simpa [hq_eval] using q.continuous
  let c₀ : ℝ := (Matrix.diagonal d).charpoly.discr
  have hc0_pos : 0 < |c₀| := abs_pos.mpr hc0
  have hev_nhds : ∀ᶠ s in nhds (0 : ℝ),
      |c₀| / 2 < |(Matrix.diagonal d + s • D).charpoly.discr| :=
    hcont.abs.continuousAt.eventually
      (eventually_gt_nhds (by simpa [c₀] using half_lt_self hc0_pos))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp hev_nhds
  let t : ℝ := max (2 / δ) (max 2 (2 * (|c| + 1) / |c₀|))
  have ht2 : 2 ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have htpos : 0 < t := by linarith
  have htinvs : dist (t⁻¹) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr htpos), inv_lt_comm₀ htpos hδpos]
    calc δ⁻¹ < 2 / δ := by rw [div_eq_mul_inv]; linarith [inv_pos.mpr hδpos]
      _ ≤ t := le_max_left _ _
  have hdisc_tinv : |c₀| / 2 < |(Matrix.diagonal d + t⁻¹ • D).charpoly.discr| := hδ htinvs
  have hM_eq : randomBlockTridiag2D (diagPerturbParam m n t) + D =
      t • (Matrix.diagonal d + t⁻¹ • D) := by
    rw [randomBlockTridiag2D_diagPerturbParam]
    ext p q'; simp only [d, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_inv_cancel_left₀ htpos.ne']
  have hcard : 2 ≤ Fintype.card (Fin m × Fin n) := by simpa
  have hexp : 1 ≤ Fintype.card (Fin m × Fin n) * (Fintype.card (Fin m × Fin n) - 1) := by
    have : 2 ≤ Fintype.card (Fin m × Fin n) * (Fintype.card (Fin m × Fin n) - 1) :=
      Nat.mul_le_mul hcard (Nat.le_sub_one_of_lt hcard)
    omega
  have htpow : t ≤ t ^ (Fintype.card (Fin m × Fin n) * (Fintype.card (Fin m × Fin n) - 1)) := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ t) hexp
  have hc_abs : |c| = t ^ (Fintype.card (Fin m × Fin n) * (Fintype.card (Fin m × Fin n) - 1)) *
      |(Matrix.diagonal d + t⁻¹ • D).charpoly.discr| := by
    rw [← heval (diagPerturbParam m n t), hM_eq,
      discr_charpoly_smul (by omega) (Matrix.diagonal d + t⁻¹ • D) htpos.ne', abs_mul,
      abs_of_nonneg (pow_nonneg htpos.le _)]
  have hbound : |c| + 1 ≤ t * (|c₀| / 2) := by
    have hdiv : 2 * (|c| + 1) / |c₀| ≤ t := le_trans (le_max_right _ _) (le_max_right _ _)
    calc |c| + 1 = (2 * (|c| + 1) / |c₀|) * (|c₀| / 2) := by field_simp [hc0_pos.ne']
      _ ≤ t * (|c₀| / 2) := mul_le_mul_of_nonneg_right hdiv (by positivity)
  nlinarith [mul_lt_mul_of_pos_left hdisc_tinv htpos,
    mul_le_mul_of_nonneg_right htpow (abs_nonneg (Matrix.diagonal d + t⁻¹ • D).charpoly.discr)]

/-- The exceptional set `multipleEigenvalueSet2D D` is closed in `TridiagParam2D m n`. -/
theorem isClosed_multipleEigenvalueSet2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    IsClosed (multipleEigenvalueSet2D D) := by
  rw [multipleEigenvalueSet2D_eq_zeroLocus]
  exact isClosed_mvPolynomial_zeroLocus (charpolyDiscriminantPoly2D D)

/-- **Lemma 3.4**: The exceptional set `U₁` of parameters `K` for which `A(K) + D` fails to have
simple eigenvalues has Lebesgue measure zero. -/
theorem volume_multipleEigenvalueSet2D_eq_zero {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    volume (multipleEigenvalueSet2D D) = 0 := by
  rw [multipleEigenvalueSet2D_eq_zeroLocus]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero
    (charpolyDiscriminantPoly2D D) (charpolyDiscriminantPoly2D_ne_zero D)

/-- **Lemma 3.4 (Hausdorff codimension)**: `multipleEigenvalueSet2D D` has Hausdorff dimension at
most `m * (2 * n - 1) - 1`. -/
theorem dimH_multipleEigenvalueSet2D_le {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    dimH (multipleEigenvalueSet2D D) ≤ ((m * (2 * n - 1) - 1 : ℕ) : ℝ≥0∞) := by
  rw [multipleEigenvalueSet2D_eq_zeroLocus]
  simpa using dimH_mvPolynomial_zeroLocus_le (charpolyDiscriminantPoly2D D)
    (charpolyDiscriminantPoly2D_ne_zero D)

/-- **Lemma 3.4 (dense complement)**: parameters with simple eigenvalues are dense in
`TridiagParam2D m n`. -/
theorem dense_compl_multipleEigenvalueSet2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    Dense (multipleEigenvalueSet2D D)ᶜ := by
  rw [multipleEigenvalueSet2D_eq_zeroLocus]
  exact dense_compl_mvPolynomial_zeroLocus (charpolyDiscriminantPoly2D D)
    (charpolyDiscriminantPoly2D_ne_zero D)

/-- **Lemma 3.4 (empty interior)**: `multipleEigenvalueSet2D D` has empty interior. -/
theorem interior_multipleEigenvalueSet2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    interior (multipleEigenvalueSet2D D) = ∅ := by
  rw [multipleEigenvalueSet2D_eq_zeroLocus]
  exact interior_mvPolynomial_zeroLocus (charpolyDiscriminantPoly2D D)
    (charpolyDiscriminantPoly2D_ne_zero D)

/-- **Lemma 3.4 (nowhere dense)**: `multipleEigenvalueSet2D D` is nowhere dense. -/
theorem isNowhereDense_multipleEigenvalueSet2D {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    IsNowhereDense (multipleEigenvalueSet2D D) := by
  rw [multipleEigenvalueSet2D_eq_zeroLocus]
  exact isNowhereDense_mvPolynomial_zeroLocus (charpolyDiscriminantPoly2D D)
    (charpolyDiscriminantPoly2D_ne_zero D)

/-- **Lemma 3.4 (algebraic codimension bound)**: the discriminant hypersurface quotient ring has
Krull codimension at least `1`. -/
theorem ringKrullDim_quotient_charpolyDiscriminantPoly2D_add_one_le {m n : ℕ}
    (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    ringKrullDim (MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ ⧸
        Ideal.span {charpolyDiscriminantPoly2D D}) + 1 ≤
      ringKrullDim (MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ) :=
  ringKrullDim_quotient_mvPolynomial_add_one_le (charpolyDiscriminantPoly2D D)
    (charpolyDiscriminantPoly2D_ne_zero D)

/-- **Lemma 3.4 (exact algebraic codimension 1)**: for `2 ≤ m * n`, the discriminant hypersurface
quotient `MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ ⧸ Ideal.span {charpolyDiscriminantPoly2D D}`
has Krull codimension `1`. -/
theorem ringKrullDim_quotient_charpolyDiscriminantPoly2D_add_one_eq {m n : ℕ}
    (hmn : 2 ≤ m * n) (D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ) :
    ringKrullDim (MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ ⧸
        Ideal.span {charpolyDiscriminantPoly2D D}) + 1 =
      ringKrullDim (MvPolynomial (Fin m × Fin (2 * n - 1)) ℝ) :=
  ringKrullDim_quotient_mvPolynomial_add_one_eq (charpolyDiscriminantPoly2D D)
    (charpolyDiscriminantPoly2D_ne_zero D) (not_isUnit_charpolyDiscriminantPoly2D hmn D)

/-! ### 4. Union Row Full Rank for Disjoint Column Supports (Lemma 3.5) -/

/-- **Lemma 3.5**: Let `F` be a real matrix whose rows are partitioned into pairwise disjoint
blocks `I_1, ..., I_s`. If each row block `F(I_i, :)` is linearly independent and the active
column supports `E_i = {k | ∃ r ∈ I_i, F r k ≠ 0}` are pairwise disjoint, then all rows of `F`
are linearly independent. -/
theorem linearIndependent_rows_of_disjoint_colSupport {α β : Type*} [Finite α]
    {s : ℕ} (F : Matrix α β ℝ) (I : Fin s → Set α)
    (hdisjI : ∀ i j, i ≠ j → Disjoint (I i) (I j))
    (hcov : (⋃ i, I i) = Set.univ)
    (hli : ∀ i, LinearIndependent ℝ (fun r : I i ↦ F r.1))
    (hdisjE : ∀ i j, i ≠ j →
      Disjoint {k : β | ∃ r ∈ I i, F r k ≠ 0} {k : β | ∃ r ∈ I j, F r k ≠ 0}) :
    LinearIndependent ℝ (fun r : α ↦ F r) := by
  classical
  have _ := hdisjI
  have := Fintype.ofFinite α
  rw [Fintype.linearIndependent_iff]
  intro c hsum r₀
  have hr₀_univ : r₀ ∈ (⋃ i, I i) := by rw [hcov]; trivial
  rcases Set.mem_iUnion.mp hr₀_univ with ⟨i₀, hr₀⟩
  have hsum_i₀ : ∑ r : I i₀, c r.1 • F r.1 = 0 := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hk : k ∈ {k' : β | ∃ r ∈ I i₀, F r k' ≠ 0}
    · have hcol_eq : (∑ r : I i₀, c r.1 * F r.1 k) = ∑ r : α, c r * F r k := by
        rw [← Finset.sum_subtype (Finset.univ.filter (fun r : α ↦ r ∈ I i₀))
          (fun r ↦ by simp) (fun r ↦ c r * F r k)]
        refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr_not ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr_not
        have hr_univ : r ∈ (⋃ i, I i) := by rw [hcov]; trivial
        rcases Set.mem_iUnion.mp hr_univ with ⟨j, hrj⟩
        have hji : j ≠ i₀ := fun h ↦ hr_not (h ▸ hrj)
        have hFrk : F r k = 0 := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisjE i₀ j hji.symm) hk ⟨r, hrj, hne⟩
        rw [hFrk, mul_zero]
      have hcol_zero := congrFun hsum k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol_zero
      rw [hcol_eq, hcol_zero]
    · simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hk
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [hk r.1 r.2, mul_zero]
  exact Fintype.linearIndependent_iff.mp (hli i₀) (fun r : I i₀ ↦ c r.1) hsum_i₀ ⟨r₀, hr₀⟩

end Papers.arxiv_2101_09043

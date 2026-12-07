module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, R. B. Bapat, Shivani Goel,
   "Generalized Euclidean distance matrices", arXiv:2103.03603,
   https://arxiv.org/abs/2103.03603. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.PseudoinverseOrder
public import PaperLib.LinearAlgebra.Matrix.BlockBorder
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.MMatrix
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Multiset.Sort

import PaperLib.Analysis.Matrix.KyFan
import PaperLib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.UnitaryGroup.SchurHorn

/-!
# Generalized Euclidean Distance Matrices: Preliminaries, EDMs, and Core Definitions

This module formalizes Section 1 (Introduction, Section 1.1, Section 1.2, and Section 1.3
Preliminaries) of R. Balaji, R. B. Bapat, and Shivani Goel, *Generalized Euclidean distance
matrices* (`arXiv:2103.03603v2`), under standard Lean axioms.

## Main declarations

* **Preliminary vectors, projections, and bordered matrices**:
  `onesVec`, `allOnesMatrix`, `onesOrthogonal`, `centeringProj`, `borderedMatrix`.
* **Real spectra, eigenvalue counts, sorted eigenvalues, inertia, majorization, and Ferland**:
  `HasRealSpectrum`, `posEigenvalueCount`, `negEigenvalueCount`,
  `le_posEigenvalueCount_of_pos_on_submodule`, `posEigenvalueCount_le_one_of_nonpos_on_hyperplane`,
  `posEigenvalueCount_eq_one_of_nonpos_on_hyperplane`, `sortedEigenvalues`,
  `schur_diag_majorizedBy_sortedEigenvalues`, `kyFan_sortedEigenvalues_add_majorizedBy`,
  `matrixInertia`, `matrixInertia_borderedMatrix_eq_add`,
  `ferland_nonpos_on_orthogonal_of_bordered`.
* **Euclidean distance matrices, generalized Laplacians, and generalized EDMs**:
  `IsEDM`, `isEDM_iff_exists_innerProductSpace`, `IsGenLaplacian`, `edmCenteredGram`,
  `isEDM_iff_exists_posSemidef`, `isEDM_iff_isSymm_and_exists_genLaplacian`,
  `menger_schoenberg_edm_tfae`, `gedm`, `IsGEDM`, `exampleLaplacian`, `exampleGEDM`,
  `exists_gedm_iff_exists_euclidean`, `exists_gedm_iff_exists_innerProductSpace`,
  `isGEDM_iff_exists_euclidean`, `isGEDM_iff_exists_innerProductSpace`,
  `k3Laplacian`, `k3SymmetricGEDM`, `isGEDM_and_isSymm_and_not_isEDM_k3SymmetricGEDM`.

## Source correspondence

* Section 1 (`\label{defn}`, Theorem 1.1 `\label{fie}`):
  `IsEDM`, `isEDM_iff_exists_innerProductSpace`, `menger_schoenberg_edm_tfae`.
* Section 1.2 (`\label{df11}`, `\label{df}`, `\label{df1}`, Definition 1.2 `\label{lap}`,
  Definition 1.3 `\label{p}`, Example 1.4 `\label{gedmexample}`, Proposition 1.5 `\label{prop}`):
  `edmCenteredGram`, `IsGenLaplacian`, `isEDM_iff_exists_posSemidef`,
  `isEDM_iff_isSymm_and_exists_genLaplacian`, `gedm`, `IsGEDM`, `exampleLaplacian`, `exampleGEDM`,
  `isGenLaplacian_exampleLaplacian`, `exampleGEDM_eq_gedm`, `isGEDM_exampleGEDM`,
  `rank_exampleLaplacian_eq_two`, `exists_gedm_iff_exists_euclidean`,
  `exists_gedm_iff_exists_innerProductSpace`, `isGEDM_iff_exists_euclidean`,
  `isGEDM_iff_exists_innerProductSpace`.
* Section 1.3 Preliminaries `(N1)–(N8)` and Section 2 standing setup `\label{D}`:
  `onesVec`, `allOnesMatrix`, `onesOrthogonal`, `centeringProj`, `borderedMatrix`,
  `HasRealSpectrum`, `posEigenvalueCount`, `negEigenvalueCount`, `sortedEigenvalues`,
  `schur_diag_majorizedBy_sortedEigenvalues`, `kyFan_sortedEigenvalues_add_majorizedBy`,
  `matrixInertia`, `matrixInertia_borderedMatrix_eq_add`,
  `ferland_nonpos_on_orthogonal_of_bordered`, `two_le_and_trace_pos_of_gedm_ne_zero`.

## Formalization notes

* **Symmetry remark after Definition 1.3 (Abstract, Section 1.1, and Section 1.2,
  `arXiv:2103.03603v2`)**:
  After Definition 1.3 (`d_{ij} = a^2 l_{ii} + b^2 l_{jj} - 2ab l_{ij}` for `a, b > 0` and a
  generalized Laplacian `L`), the text writes that `D` is symmetric if and only if `a = b`, and
  earlier states that a generalized Euclidean distance matrix is not symmetric unless it is a
  Euclidean distance matrix. Entrywise symmetry `d_{ij} = d_{ji}` is equivalent to
  `(a^2 - b^2)(l_{ii} - l_{jj}) = 0` for all `i, j`, which holds when `a = b` *or* when `L` has
  constant diagonal (`l_{11} = \dots = l_{nn}`, such as the Laplacian of any regular graph). For
  the complete-graph Laplacian `k3Laplacian = 3I - J` on `\mathbb{R}^3` with `a = 1` and `b = 2`,
  `k3SymmetricGEDM = gedm 1 2 k3Laplacian` is a nonzero symmetric generalized Euclidean distance
  matrix with diagonal `(2, 2, 2)`, hence not a Euclidean distance matrix
  (`isGEDM_and_isSymm_and_not_isEDM_k3SymmetricGEDM`). The sharp characterizations
  `isSymm_gedm_iff`, `gedm_diag_eq_zero_iff`, `isEDM_gedm_iff`, and `IsGEDM.isEDM_iff_diag_eq_zero`
  are proved below; note that Theorem 2.1 in the source case-splits on whether `D` has zero
  diagonal, which remains equivalent to `a = b` (for `L \neq 0`) and to `IsEDM D`.
  (In preliminary `(N8)`, Ferland's bordered-matrix lemma `ferland_nonpos_on_orthogonal_of_bordered`
  makes the routine nondegeneracy hypothesis `p ≠ 0` explicit, satisfied at `p = onesVec n` for
  `n ≥ 1`.)
-/

public section

open Polynomial
open scoped Finset InnerProductSpace Matrix

namespace Papers.arxiv_2103_03603

/-! ### 1. Preliminary vectors, centering projection, and bordered matrices -/

section Preliminaries

/-- The all-ones vector `(1, …, 1)` in `Fin n → ℝ`. -/
def onesVec (n : ℕ) : Fin n → ℝ := fun _ ↦ 1
/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = fun _ ↦ 1 := by rfl
/-- Every coordinate of `onesVec n` equals `1`. -/
@[simp, grind =] theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := by rfl
/-- Sum of the entries of `onesVec n`. -/
theorem sum_onesVec (n : ℕ) : ∑ i : Fin n, onesVec n i = n := by simp
/-- Left dot product with `onesVec n` sums the coordinates of `x`. -/
theorem onesVec_dotProduct (n : ℕ) (x : Fin n → ℝ) : onesVec n ⬝ᵥ x = ∑ i, x i := by
  simp [dotProduct]
/-- Right dot product with `onesVec n` sums the coordinates of `x`. -/
theorem dotProduct_onesVec (n : ℕ) (x : Fin n → ℝ) : x ⬝ᵥ onesVec n = ∑ i, x i := by
  simp [dotProduct]
/-- Euclidean inner product of `onesVec n` with itself equals `n`. -/
@[simp] theorem onesVec_dotProduct_onesVec (n : ℕ) : onesVec n ⬝ᵥ onesVec n = n := by
  simp [dotProduct]
/-- For `n ≠ 0`, the all-ones vector `onesVec n` is nonzero. -/
theorem onesVec_ne_zero (n : ℕ) [NeZero n] : onesVec n ≠ 0 := by
  intro h; have h0 : onesVec n 0 = 0 := congrFun h 0; norm_num at h0

/-- The `n × n` all-ones matrix `J = 1 1ᵀ`. -/
def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
/-- Definitional unfolding of `allOnesMatrix`. -/
theorem allOnesMatrix_def (n : ℕ) : allOnesMatrix n = Matrix.of fun _ _ ↦ 1 := by rfl
/-- Every entry of `allOnesMatrix n` equals `1`. -/
@[simp, grind =] theorem allOnesMatrix_apply (n : ℕ) (i j : Fin n) :
    allOnesMatrix n i j = 1 := by rfl
/-- `allOnesMatrix n` equals its transpose. -/
@[simp] theorem transpose_allOnesMatrix (n : ℕ) : (allOnesMatrix n)ᵀ = allOnesMatrix n := by
  ext i j; simp
/-- `allOnesMatrix n` is symmetric. -/
theorem isSymm_allOnesMatrix (n : ℕ) : (allOnesMatrix n).IsSymm := transpose_allOnesMatrix n
/-- Rank-one outer-product factorization `J = 1 1ᵀ`. -/
theorem allOnesMatrix_eq_vecMulVec_onesVec (n : ℕ) :
    allOnesMatrix n = Matrix.vecMulVec (onesVec n) (onesVec n) := by
  ext i j; simp [Matrix.vecMulVec_apply]
/-- Action of `allOnesMatrix n` on a column vector `x`. -/
@[simp] theorem allOnesMatrix_mulVec (n : ℕ) (x : Fin n → ℝ) :
    allOnesMatrix n *ᵥ x = (onesVec n ⬝ᵥ x) • onesVec n := by
  ext i; simp [Matrix.mulVec, dotProduct]
/-- Action of `allOnesMatrix n` on a row vector `x`. -/
@[simp] theorem vecMul_allOnesMatrix (n : ℕ) (x : Fin n → ℝ) :
    x ᵥ* allOnesMatrix n = (onesVec n ⬝ᵥ x) • onesVec n := by
  ext j; simp [Matrix.vecMul, dotProduct]
/-- Square of the all-ones matrix: `J * J = n • J`. -/
@[simp] theorem allOnesMatrix_mul_self (n : ℕ) :
    allOnesMatrix n * allOnesMatrix n = (n : ℝ) • allOnesMatrix n := by
  ext i j; simp [Matrix.mul_apply]
/-- Entrywise formula for `diagonal d * allOnesMatrix n`. -/
theorem diagonal_mul_allOnesMatrix_apply {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) :
    (Matrix.diagonal d * allOnesMatrix n) i j = d i := by simp [Matrix.diagonal_mul]
/-- Entrywise formula for `allOnesMatrix n * diagonal d`. -/
theorem allOnesMatrix_mul_diagonal_apply {n : ℕ} (d : Fin n → ℝ) (i j : Fin n) :
    (allOnesMatrix n * Matrix.diagonal d) i j = d j := by simp [Matrix.mul_diagonal]

/-- The zero-sum hyperplane `1^⊥ = {x ∈ ℝ^n | 1 ⬝ᵥ x = 0}`. -/
def onesOrthogonal (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | onesVec n ⬝ᵥ x = 0}
  add_mem' {x y} hx hy := by change onesVec n ⬝ᵥ (x + y) = 0; rw [dotProduct_add, hx, hy, add_zero]
  zero_mem' := by change onesVec n ⬝ᵥ 0 = 0; simp
  smul_mem' c {x} hx := by change onesVec n ⬝ᵥ (c • x) = 0; rw [dotProduct_smul, hx, smul_zero]
/-- Underlying set of `onesOrthogonal n`. -/
theorem onesOrthogonal_def (n : ℕ) :
    (onesOrthogonal n : Set (Fin n → ℝ)) = {x | onesVec n ⬝ᵥ x = 0} := by rfl
/-- Membership in `onesOrthogonal n` via dot product with `onesVec n`. -/
@[simp, grind =] theorem mem_onesOrthogonal_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ onesOrthogonal n ↔ onesVec n ⬝ᵥ x = 0 := by rfl
/-- Membership in `onesOrthogonal n` via vanishing coordinate sum. -/
theorem mem_onesOrthogonal_iff_sum_eq_zero {n : ℕ} {x : Fin n → ℝ} :
    x ∈ onesOrthogonal n ↔ ∑ i, x i = 0 := by rw [mem_onesOrthogonal_iff, onesVec_dotProduct]

/-- The orthogonal centering projection `P = I - n⁻¹ J` onto `onesOrthogonal n`. -/
noncomputable def centeringProj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.consensusProjMatrix (Fin n)
/-- Expresses `centeringProj n` as `I - n⁻¹ • allOnesMatrix n`. -/
theorem centeringProj_def (n : ℕ) : centeringProj n = 1 - (n : ℝ)⁻¹ • allOnesMatrix n := by
  rw [centeringProj, Matrix.consensusProjMatrix_def, Fintype.card_fin, allOnesMatrix_def]
/-- Entrywise formula for `centeringProj n`. -/
@[simp, grind =] theorem centeringProj_apply (n : ℕ) (i j : Fin n) :
    centeringProj n i j = (if i = j then 1 else 0) - (n : ℝ)⁻¹ := by simp [centeringProj]
/-- `centeringProj n` equals its transpose. -/
@[simp] theorem transpose_centeringProj (n : ℕ) : (centeringProj n)ᵀ = centeringProj n :=
  Matrix.transpose_consensusProjMatrix
/-- `centeringProj n` is symmetric. -/
theorem isSymm_centeringProj (n : ℕ) : (centeringProj n).IsSymm :=
  Matrix.isSymm_consensusProjMatrix
/-- `centeringProj n` is positive semidefinite. -/
theorem posSemidef_centeringProj (n : ℕ) : (centeringProj n).PosSemidef :=
  Matrix.posSemidef_consensusProjMatrix
/-- `centeringProj n` is idempotent: `P * P = P`. -/
@[simp] theorem centeringProj_mul_self (n : ℕ) :
    centeringProj n * centeringProj n = centeringProj n := Matrix.consensusProjMatrix_mul_self
/-- `centeringProj n` annihilates `onesVec n` on the right. -/
@[simp] theorem centeringProj_mulVec_onesVec (n : ℕ) : centeringProj n *ᵥ onesVec n = 0 :=
  Matrix.consensusProjMatrix_mulVec_const 1
/-- `centeringProj n` annihilates `onesVec n` on the left. -/
@[simp] theorem vecMul_onesVec_centeringProj (n : ℕ) : onesVec n ᵥ* centeringProj n = 0 := by
  rw [← Matrix.mulVec_transpose, transpose_centeringProj, centeringProj_mulVec_onesVec]
/-- Right annihilation of `allOnesMatrix n` by `centeringProj n`. -/
@[simp] theorem centeringProj_mul_allOnesMatrix (n : ℕ) :
    centeringProj n * allOnesMatrix n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · ext i; exact i.elim0
  · rw [centeringProj_def, sub_mul, Matrix.one_mul, smul_mul_assoc, allOnesMatrix_mul_self,
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul, sub_self]
/-- Left annihilation of `allOnesMatrix n` by `centeringProj n`. -/
@[simp] theorem allOnesMatrix_mul_centeringProj (n : ℕ) :
    allOnesMatrix n * centeringProj n = 0 := by
  have h := congrArg Matrix.transpose (centeringProj_mul_allOnesMatrix n)
  rwa [Matrix.transpose_mul, transpose_allOnesMatrix, transpose_centeringProj,
    Matrix.transpose_zero] at h
/-- Image of any vector under `centeringProj n` lies in `onesOrthogonal n`. -/
theorem centeringProj_mulVec_mem_onesOrthogonal (n : ℕ) (x : Fin n → ℝ) :
    centeringProj n *ᵥ x ∈ onesOrthogonal n := by
  rw [mem_onesOrthogonal_iff, Matrix.dotProduct_mulVec, vecMul_onesVec_centeringProj,
    zero_dotProduct]
/-- `centeringProj n` fixes every vector in `onesOrthogonal n`. -/
theorem centeringProj_mulVec_eq_self_of_mem_onesOrthogonal {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ onesOrthogonal n) : centeringProj n *ᵥ x = x := by
  rw [centeringProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    allOnesMatrix_mulVec, mem_onesOrthogonal_iff.mp hx, zero_smul, smul_zero, sub_zero]

/-- The `(n + 1) × (n + 1)` bordered matrix `[[A, p], [pᵀ, 0]]` indexed by `Fin n ⊕ Unit`. -/
def borderedMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := Matrix.blockBorder A p 0
/-- Definitional unfolding of `borderedMatrix` via `Matrix.blockBorder`. -/
theorem borderedMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    borderedMatrix A p = Matrix.blockBorder A p 0 := by rfl
/-- Upper-left `(Fin n, Fin n)` entry of `borderedMatrix A p`. -/
@[simp, grind =] theorem borderedMatrix_apply_inl_inl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (i j : Fin n) : borderedMatrix A p (Sum.inl i) (Sum.inl j) = A i j := by rfl
/-- Upper-right `(Fin n, Unit)` entry of `borderedMatrix A p`. -/
@[simp, grind =] theorem borderedMatrix_apply_inl_inr {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (i : Fin n) (j : Unit) :
    borderedMatrix A p (Sum.inl i) (Sum.inr j) = p i := by rfl
/-- Lower-left `(Unit, Fin n)` entry of `borderedMatrix A p`. -/
@[simp, grind =] theorem borderedMatrix_apply_inr_inl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (i : Unit) (j : Fin n) :
    borderedMatrix A p (Sum.inr i) (Sum.inl j) = p j := by rfl
/-- Lower-right `(Unit, Unit)` entry of `borderedMatrix A p`, which is `0`. -/
@[simp, grind =] theorem borderedMatrix_apply_inr_inr {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (i j : Unit) : borderedMatrix A p (Sum.inr i) (Sum.inr j) = 0 := by rfl
/-- Transposing `borderedMatrix A p` transposes the `(1, 1)` block `A`. -/
@[simp] theorem transpose_borderedMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    (borderedMatrix A p)ᵀ = borderedMatrix Aᵀ p := Matrix.transpose_blockBorder A p 0
/-- `borderedMatrix A p` is symmetric if and only if `A` is symmetric. -/
@[simp] theorem isSymm_borderedMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) :
    (borderedMatrix A p).IsSymm ↔ A.IsSymm := Matrix.isSymm_blockBorder_iff A p 0
/-- Action of `borderedMatrix A p` on `Sum.elim x (fun _ ↦ c)`. -/
@[simp] theorem borderedMatrix_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p x : Fin n → ℝ)
    (c : ℝ) : borderedMatrix A p *ᵥ Sum.elim x (fun _ ↦ c) =
      Sum.elim (A *ᵥ x + c • p) (fun _ ↦ p ⬝ᵥ x) := by simp [borderedMatrix_def]
/-- Quadratic form of `borderedMatrix A p` on `Sum.elim x (fun _ ↦ c)`. -/
theorem dotProduct_borderedMatrix_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (p x : Fin n → ℝ)
    (c : ℝ) : Sum.elim x (fun _ ↦ c) ⬝ᵥ (borderedMatrix A p *ᵥ Sum.elim x (fun _ ↦ c)) =
      x ⬝ᵥ (A *ᵥ x) + 2 * c * (p ⬝ᵥ x) := by
  simpa [borderedMatrix_def] using Matrix.dotProduct_blockBorder_mulVec A p 0 x c

end Preliminaries

/-! ### 2. Real spectra, eigenvalue counts, sorted eigenvalues, inertia, majorization, Ferland -/

section SpectralAndMajorization

/-- A real square matrix `A` has real spectrum if its characteristic polynomial splits over `ℝ`. -/
def HasRealSpectrum {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) : Prop :=
  A.charpoly.Splits
/-- Definitional unfolding of `HasRealSpectrum`. -/
theorem hasRealSpectrum_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    HasRealSpectrum A ↔ A.charpoly.Splits := by rfl
/-- Characterization of `HasRealSpectrum A` as `A.charpoly.Splits`. -/
@[simp, grind =] theorem hasRealSpectrum_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} : HasRealSpectrum A ↔ A.charpoly.Splits := by rfl

private lemma charpoly_conj_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (P : (Matrix ι ι ℝ)ˣ) :
    ((P : Matrix ι ι ℝ)⁻¹ * A * (P : Matrix ι ι ℝ)).charpoly = A.charpoly := by
  have hmul : (P : Matrix ι ι ℝ) * (P : Matrix ι ι ℝ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit)
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hmul, Matrix.one_mul]
/-- Every real symmetric matrix has a real spectrum. -/
theorem IsSymm.hasRealSpectrum {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) : HasRealSpectrum A := by
  have hH : A.IsHermitian := A.isHermitian_iff_isSymm.mpr hA
  rw [hasRealSpectrum_def, hH.charpoly_eq]
  change (Finset.univ.val.map fun i : ι ↦ X - C (hH.eigenvalues i)).prod.Splits
  rw [← Multiset.prod_toList]; refine Polynomial.Splits.listProd fun f hf ↦ ?_
  rcases Multiset.mem_map.mp (Multiset.mem_toList.mp hf) with ⟨i, _, rfl⟩
  exact Polynomial.Splits.X_sub_C _
/-- Similarity by a unit matrix preserves `HasRealSpectrum`. -/
theorem hasRealSpectrum_conj_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (P : (Matrix ι ι ℝ)ˣ) :
    HasRealSpectrum ((P : Matrix ι ι ℝ)⁻¹ * A * (P : Matrix ι ι ℝ)) ↔ HasRealSpectrum A := by
  rw [hasRealSpectrum_def, hasRealSpectrum_def, charpoly_conj_units]
/-- Number of strictly positive real roots of `A.charpoly`, counted with multiplicity. -/
noncomputable def posEigenvalueCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℕ := (A.charpoly.roots.filter (0 < ·)).card
/-- Number of strictly negative real roots of `A.charpoly`, counted with multiplicity. -/
noncomputable def negEigenvalueCount {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℕ := (A.charpoly.roots.filter (· < 0)).card
/-- Definitional unfolding of `posEigenvalueCount`. -/
theorem posEigenvalueCount_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    posEigenvalueCount A = (A.charpoly.roots.filter (0 < ·)).card := by rfl
/-- Definitional unfolding of `negEigenvalueCount`. -/
theorem negEigenvalueCount_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    negEigenvalueCount A = (A.charpoly.roots.filter (· < 0)).card := by rfl
/-- Similarity invariance of `posEigenvalueCount` under conjugation by a matrix unit. -/
@[simp] theorem posEigenvalueCount_conj_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (P : (Matrix ι ι ℝ)ˣ) :
    posEigenvalueCount ((P : Matrix ι ι ℝ)⁻¹ * A * (P : Matrix ι ι ℝ)) = posEigenvalueCount A := by
  rw [posEigenvalueCount_def, posEigenvalueCount_def, charpoly_conj_units]
/-- Similarity invariance of `negEigenvalueCount` under conjugation by a matrix unit. -/
@[simp] theorem negEigenvalueCount_conj_units {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (P : (Matrix ι ι ℝ)ˣ) :
    negEigenvalueCount ((P : Matrix ι ι ℝ)⁻¹ * A * (P : Matrix ι ι ℝ)) = negEigenvalueCount A := by
  rw [negEigenvalueCount_def, negEigenvalueCount_def, charpoly_conj_units]
/-- Reindexing invariance of `posEigenvalueCount`. -/
theorem posEigenvalueCount_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    posEigenvalueCount (Matrix.reindex e e A) = posEigenvalueCount A := by
  rw [posEigenvalueCount_def, posEigenvalueCount_def, Matrix.charpoly_reindex]
/-- Reindexing invariance of `negEigenvalueCount`. -/
theorem negEigenvalueCount_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    negEigenvalueCount (Matrix.reindex e e A) = negEigenvalueCount A := by
  rw [negEigenvalueCount_def, negEigenvalueCount_def, Matrix.charpoly_reindex]
/-- On real symmetric matrices, `posEigenvalueCount` agrees with `Matrix.IsHermitian.posInertia`. -/
theorem IsSymm.posEigenvalueCount_eq_posInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    posEigenvalueCount A = (A.isHermitian_iff_isSymm.mpr hA).posInertia := by
  set hH : A.IsHermitian := A.isHermitian_iff_isSymm.mpr hA
  have hroots : A.charpoly.roots = Multiset.map hH.eigenvalues Finset.univ.val := by
    simpa [Function.comp_def] using hH.roots_charpoly_eq_eigenvalues
  rw [posEigenvalueCount_def, hH.posInertia_def, hroots, Multiset.filter_map, Multiset.card_map]
  rfl
/-- On real symmetric matrices, `negEigenvalueCount` agrees with `Matrix.IsHermitian.negInertia`. -/
theorem IsSymm.negEigenvalueCount_eq_negInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    negEigenvalueCount A = (A.isHermitian_iff_isSymm.mpr hA).negInertia := by
  set hH : A.IsHermitian := A.isHermitian_iff_isSymm.mpr hA
  have hroots : A.charpoly.roots = Multiset.map hH.eigenvalues Finset.univ.val := by
    simpa [Function.comp_def] using hH.roots_charpoly_eq_eigenvalues
  rw [negEigenvalueCount_def, hH.negInertia_def, hroots, Multiset.filter_map, Multiset.card_map]
  rfl
private lemma dotProduct_mulVec_eq_sum_eigenvalues_mul_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (x : ι → ℝ) :
    let hH : M.IsHermitian := M.isHermitian_iff_isSymm.mpr hM
    x ⬝ᵥ (M *ᵥ x) = ∑ i : ι, hH.eigenvalues i * (⇑(hH.eigenvectorBasis i) ⬝ᵥ x) ^ 2 := by
  intro hH; let v := hH.eigenvectorBasis; let xL : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hMx : M *ᵥ x = ∑ i : ι, ⟪v i, xL⟫_ℝ • (hH.eigenvalues i • ⇑(v i)) := by
    have hx : x = ∑ i : ι, ⟪v i, xL⟫_ℝ • ⇑(v i) := by
      simpa [xL] using congrArg WithLp.ofLp (v.sum_repr' xL).symm
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis]
  have hinner_eq : ∀ i : ι, ⟪v i, xL⟫_ℝ = ⇑(v i) ⬝ᵥ x := fun i ↦ by
    simp [xL, PiLp.inner_apply, dotProduct, mul_comm]
  rw [hMx, dotProduct_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hinner_eq i,
    dotProduct_comm x ⇑(v i)]; ring
/-- **Variational positive-subspace lower bound**: if a real symmetric matrix `M` is strictly
positive definite on a submodule `W`, then `Module.finrank ℝ W ≤ posEigenvalueCount M`. -/
theorem le_posEigenvalueCount_of_pos_on_submodule {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (W : Submodule ℝ (ι → ℝ))
    (hpos : ∀ w ∈ W, w ≠ 0 → 0 < w ⬝ᵥ (M *ᵥ w)) : Module.finrank ℝ W ≤ posEigenvalueCount M := by
  set hH : M.IsHermitian := M.isHermitian_iff_isSymm.mpr hM
  let S := {i : ι // 0 < hH.eigenvalues i}
  let π : W →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun w i ↦ ⇑(hH.eigenvectorBasis i.1) ⬝ᵥ w.1
      map_add' := fun u v ↦ by ext i; exact dotProduct_add _ u.1 v.1
      map_smul' := fun c u ↦ by ext i; exact dotProduct_smul c _ u.1 }
  have hinj : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro w hw; by_contra hw0
    have hwpos : 0 < w.1 ⬝ᵥ (M *ᵥ w.1) := hpos w.1 w.2 (Subtype.coe_ne_coe.mpr hw0)
    have hwle : w.1 ⬝ᵥ (M *ᵥ w.1) ≤ 0 := by
      rw [dotProduct_mulVec_eq_sum_eigenvalues_mul_sq hM w.1]; refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : 0 < hH.eigenvalues i
      · rw [show ⇑(hH.eigenvectorBasis i) ⬝ᵥ w.1 = 0 from congrFun hw ⟨i, hi⟩]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hi) (sq_nonneg _)
    linarith
  have hfin := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_pi, Fintype.card_subtype, ← hH.posInertia_def,
    ← IsSymm.posEigenvalueCount_eq_posInertia hM] at hfin
/-- **Codimension-one nonpositivity bound**: if a real symmetric matrix `M : Matrix ι ι ℝ` satisfies
`x ⬝ᵥ (M *ᵥ x) ≤ 0` on a submodule `H` with `Fintype.card ι ≤ Module.finrank ℝ H + 1`, then
`posEigenvalueCount M ≤ 1`. -/
theorem posEigenvalueCount_le_one_of_nonpos_on_hyperplane {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (H : Submodule ℝ (ι → ℝ))
    (hcodim : Fintype.card ι ≤ Module.finrank ℝ H + 1)
    (hH_nonpos : ∀ x ∈ H, x ⬝ᵥ (M *ᵥ x) ≤ 0) : posEigenvalueCount M ≤ 1 := by
  set hH : M.IsHermitian := M.isHermitian_iff_isSymm.mpr hM
  rw [IsSymm.posEigenvalueCount_eq_posInertia hM, hH.posInertia_def]; by_contra hgt
  obtain ⟨i, j, hi, hj, hij⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < #{i : ι | 0 < hH.eigenvalues i})
  rw [Finset.mem_filter] at hi hj
  set v := hH.eigenvectorBasis
  have horth : ∀ a b : ι, (⇑(v a) : ι → ℝ) ⬝ᵥ ⇑(v b) = if a = b then 1 else 0 := fun a b ↦ by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using (orthonormal_iff_ite.mp v.orthonormal) a b
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun c ↦ c 0 • ⇑(v i) + c 1 • ⇑(v j)
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [mul_smul, smul_add] }
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc; change c 0 • ⇑(v i) + c 1 • ⇑(v j) = 0 at hc
    have h0 : c 0 = 0 := by
      simpa [f, dotProduct_add, dotProduct_smul, horth, hij] using congrArg (⇑(v i) ⬝ᵥ ·) hc
    have h1 : c 1 = 0 := by
      simpa [f, dotProduct_add, dotProduct_smul, horth, hij.symm] using congrArg (⇑(v j) ⬝ᵥ ·) hc
    ext k; fin_cases k <;> assumption
  let W : Submodule ℝ (ι → ℝ) := LinearMap.range f
  have hdimW : Module.finrank ℝ W = 2 := by
    rw [LinearMap.finrank_range_of_inj hfinj, Module.finrank_fin_fun]
  have hsup : Module.finrank ℝ ↥(W ⊔ H) ≤ Fintype.card ι := by
    simpa [Module.finrank_pi] using Submodule.finrank_le (W ⊔ H)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W H
  have hinf_pos : 0 < Module.finrank ℝ ↥(W ⊓ H) := by omega
  have hne_bot : (W ⊓ H : Submodule ℝ (ι → ℝ)) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨x, hxWH, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  obtain ⟨c, rfl⟩ := hxWH.1
  have hc01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
    by_contra hnot; push Not at hnot; apply hx0
    change c 0 • ⇑(v i) + c 1 • ⇑(v j) = 0; simp [hnot.1, hnot.2]
  have hMv : ∀ k : ι, M *ᵥ ⇑(v k) = hH.eigenvalues k • ⇑(v k) := hH.mulVec_eigenvectorBasis
  have hquad : f c ⬝ᵥ (M *ᵥ f c) = hH.eigenvalues i * c 0 ^ 2 + hH.eigenvalues j * c 1 ^ 2 := by
    change (c 0 • ⇑(v i) + c 1 • ⇑(v j)) ⬝ᵥ (M *ᵥ (c 0 • ⇑(v i) + c 1 • ⇑(v j))) = _
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hMv, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, horth, ↓reduceIte, hij, hij.symm, smul_eq_mul]
    ring
  have hpos_fc : 0 < f c ⬝ᵥ (M *ᵥ f c) := by
    rw [hquad]; rcases hc01 with hc0 | hc1
    · exact add_pos_of_pos_of_nonneg (mul_pos hi.2 (sq_pos_of_ne_zero hc0))
        (mul_nonneg hj.2.le (sq_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hi.2.le (sq_nonneg _))
        (mul_pos hj.2 (sq_pos_of_ne_zero hc1))
  linarith [hH_nonpos (f c) hxWH.2]
/-- **Exact-one positive eigenvalue criterion**: if a real symmetric matrix `M` is nonpositive on a
codimension-at-most-one submodule `H` and strictly positive at some vector `u`, then
`posEigenvalueCount M = 1`. -/
theorem posEigenvalueCount_eq_one_of_nonpos_on_hyperplane {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (H : Submodule ℝ (ι → ℝ))
    (hcodim : Fintype.card ι ≤ Module.finrank ℝ H + 1)
    (hH_nonpos : ∀ x ∈ H, x ⬝ᵥ (M *ᵥ x) ≤ 0) (hu : ∃ u : ι → ℝ, 0 < u ⬝ᵥ (M *ᵥ u)) :
    posEigenvalueCount M = 1 := by
  have hle := posEigenvalueCount_le_one_of_nonpos_on_hyperplane hM H hcodim hH_nonpos
  obtain ⟨u, hu_pos⟩ := hu
  have hpos : 1 ≤ posEigenvalueCount M := by
    set hH : M.IsHermitian := M.isHermitian_iff_isSymm.mpr hM
    rw [IsSymm.posEigenvalueCount_eq_posInertia hM, hH.posInertia_def]; by_contra h0
    have hall : ∀ i : ι, hH.eigenvalues i ≤ 0 := fun i ↦ by
      by_contra hi
      have hmem : i ∈ Finset.univ.filter (fun k : ι ↦ 0 < hH.eigenvalues k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_not_ge hi⟩
      have hcard := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have hnonpos : u ⬝ᵥ (M *ᵥ u) ≤ 0 := by
      rw [dotProduct_mulVec_eq_sum_eigenvalues_mul_sq hM u]
      exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hall i) (sq_nonneg _)
    linarith
  omega
/-- Nonincreasingly sorted real roots of `A.charpoly`, padded with `0` if `A.charpoly` does not
split over `ℝ`. -/
noncomputable def sortedEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  fun i ↦ (A.charpoly.roots.sort (· ≥ ·)).getD i.val 0
/-- Definitional unfolding of `sortedEigenvalues`. -/
theorem sortedEigenvalues_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    sortedEigenvalues A i = (A.charpoly.roots.sort (· ≥ ·)).getD i.val 0 := by rfl
/-- Similarity invariance of `sortedEigenvalues` under conjugation by a matrix unit. -/
@[simp] theorem sortedEigenvalues_conj_units {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    sortedEigenvalues ((P : Matrix (Fin n) (Fin n) ℝ)⁻¹ * A * (P : Matrix (Fin n) (Fin n) ℝ)) =
      sortedEigenvalues A := by
  ext i; rw [sortedEigenvalues_def, sortedEigenvalues_def, charpoly_conj_units]
/-- For a real symmetric matrix `A`, `sortedEigenvalues A` agrees with Mathlib's
`Matrix.IsHermitian.eigenvalues₀`. -/
theorem IsSymm.sortedEigenvalues_eq_eigenvalues₀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) :
    sortedEigenvalues A = fun i ↦
      (A.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i) := by
  set hH : A.IsHermitian := A.isHermitian_iff_isSymm.mpr hA
  have hsort : A.charpoly.roots.sort (· ≥ ·) = List.ofFn hH.eigenvalues₀ := by
    simpa using hH.sort_roots_charpoly_eq_eigenvalues₀
  ext i; have hi : i.val < (List.ofFn hH.eigenvalues₀).length := by simp [i.isLt]
  rw [sortedEigenvalues_def, hsort, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, List.getElem_ofFn]; rfl
private lemma ofFn_sortedEigenvalues_eq_sort {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasRealSpectrum A) :
    List.ofFn (sortedEigenvalues A) = A.charpoly.roots.sort (· ≥ ·) := by
  have hlen : (A.charpoly.roots.sort (· ≥ ·)).length = n := by
    rw [Multiset.length_sort, ← hA.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 ↦ ?_
  rw [List.getElem_ofFn, sortedEigenvalues_def, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hk2, Option.getD_some]
/-- Under `HasRealSpectrum A`, `sortedEigenvalues A` is antitone (nonincreasing). -/
theorem sortedEigenvalues_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasRealSpectrum A) : Antitone (sortedEigenvalues A) := by
  intro i j hij
  have hsorted : List.Pairwise (· ≥ ·) (List.ofFn (sortedEigenvalues A)) := by
    rw [ofFn_sortedEigenvalues_eq_sort hA]; exact Multiset.pairwise_sort A.charpoly.roots (· ≥ ·)
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hi : i.val < (List.ofFn (sortedEigenvalues A)).length := by simp
    have hj : j.val < (List.ofFn (sortedEigenvalues A)).length := by simp
    simpa [List.getElem_ofFn] using List.pairwise_iff_getElem.mp hsorted i.val j.val hi hj hlt
/-- Under `HasRealSpectrum A`, the multiset of `sortedEigenvalues A` equals `A.charpoly.roots`. -/
theorem multiset_map_sortedEigenvalues_eq_roots {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasRealSpectrum A) :
    Multiset.map (sortedEigenvalues A) Finset.univ.val = A.charpoly.roots := by
  have hval : Multiset.map (sortedEigenvalues A) Finset.univ.val =
      (List.ofFn (sortedEigenvalues A) : Multiset ℝ) := by rw [Fin.univ_val_map, List.ofFn_eq_map]
  rw [hval, ofFn_sortedEigenvalues_eq_sort hA, Multiset.sort_eq]
/-- Under `HasRealSpectrum A`, the sum of `sortedEigenvalues A` equals `A.trace`. -/
theorem sum_sortedEigenvalues_eq_trace {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasRealSpectrum A) : ∑ i : Fin n, sortedEigenvalues A i = A.trace := by
  rw [Finset.sum_eq_multiset_sum, multiset_map_sortedEigenvalues_eq_roots hA,
    Matrix.trace_eq_sum_roots_charpoly_of_splits hA]
/-- Under `HasRealSpectrum A`, `posEigenvalueCount A` counts the positive entries of
`sortedEigenvalues A`. -/
theorem posEigenvalueCount_eq_card_sortedEigenvalues_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasRealSpectrum A) :
    posEigenvalueCount A = #{i : Fin n | 0 < sortedEigenvalues A i} := by
  rw [posEigenvalueCount_def, ← multiset_map_sortedEigenvalues_eq_roots hA, Multiset.filter_map,
    Multiset.card_map]; rfl
private lemma charpoly_smul_of_splits {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasRealSpectrum A) (c : ℝ) :
    (c • A).charpoly = ((A.charpoly.roots.map (c * ·)).map (X - C ·)).prod := by
  set R : Multiset ℝ := A.charpoly.roots
  have hcard : R.card = n := by
    rw [← hA.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hprod : A.charpoly = (R.map (X - C ·)).prod := hA.eq_prod_roots_of_monic A.charpoly_monic
  rcases eq_or_ne c 0 with rfl | hc
  · simp [Matrix.charpoly_zero, Multiset.map_const', hcard, Multiset.map_replicate]
  · let φ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom C (C c⁻¹ * X)
    have hφX : φ X = C c⁻¹ * X := by simp [φ]
    have hφC : ∀ r : ℝ, φ (C r) = C r := fun r ↦ by simp [φ]
    have hcm : Matrix.charmatrix (c • A) = C c • φ.mapMatrix (Matrix.charmatrix A) :=
      Matrix.ext fun i j ↦ by
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul,
            RingHom.mapMatrix_apply, Matrix.map_apply, map_sub, hφX, hφC, mul_sub]
          rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul, C_mul]
        · simp [Matrix.charmatrix_apply_ne _ _ _ hij, hφC, C_mul]
    have hdet : (c • A).charpoly = C c ^ n * φ A.charpoly := by
      rw [Matrix.charpoly, hcm, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det]; rfl
    have hmul_prod : ∀ m : Multiset ℝ,
        C c ^ m.card * (m.map (fun r ↦ φ (X - C r))).prod =
          (m.map (fun r ↦ X - C (c * r))).prod := fun m ↦
      Multiset.induction_on m (by simp) fun r s ih ↦ by
        rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons,
          Multiset.map_cons, Multiset.prod_cons]
        calc C c * C c ^ s.card * (φ (X - C r) * (s.map fun x ↦ φ (X - C x)).prod)
            = (C c * φ (X - C r)) * (C c ^ s.card * (s.map fun x ↦ φ (X - C x)).prod) := by ring
          _ = (X - C (c * r)) * (s.map fun x ↦ X - C (c * x)).prod := by
                rw [ih, map_sub, hφX, hφC, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1,
                  one_mul, C_mul]
    rw [hdet, hprod, map_multiset_prod, Multiset.map_map, Function.comp_def, ← hcard,
      hmul_prod R, Multiset.map_map, Function.comp_def]
/-- Scaling by any real scalar preserves `HasRealSpectrum`. -/
theorem HasRealSpectrum.smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasRealSpectrum A) (c : ℝ) : HasRealSpectrum (c • A) := by
  rw [hasRealSpectrum_def, charpoly_smul_of_splits hA c, ← Multiset.prod_toList]
  refine Polynomial.Splits.listProd fun f hf ↦ ?_
  rcases Multiset.mem_map.mp (Multiset.mem_toList.mp hf) with ⟨r, _, rfl⟩
  exact Polynomial.Splits.X_sub_C r
/-- Under `HasRealSpectrum A`, nonnegative scaling scales `sortedEigenvalues` homogeneously. -/
theorem sortedEigenvalues_smul_of_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hA : HasRealSpectrum A) :
    sortedEigenvalues (c • A) = c • sortedEigenvalues A := by
  have hroots : (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
    rw [charpoly_smul_of_splits hA c, Polynomial.roots_multiset_prod_X_sub_C]
  have hanti : Antitone (c • sortedEigenvalues A) := fun i j hij ↦
    mul_le_mul_of_nonneg_left (sortedEigenvalues_antitone hA hij) hc
  have hmset : (List.ofFn (c • sortedEigenvalues A) : Multiset ℝ) = (c • A).charpoly.roots := by
    have hfn : ((c * ·) ∘ sortedEigenvalues A) = c • sortedEigenvalues A := rfl
    rw [hroots, ← multiset_map_sortedEigenvalues_eq_roots hA, Multiset.map_map,
      Fin.univ_val_map, hfn, List.ofFn_eq_map]
  have hsort : (c • A).charpoly.roots.sort (· ≥ ·) = List.ofFn (c • sortedEigenvalues A) := by
    rw [← hmset, Multiset.coe_sort]; apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn
  have hofFn := ofFn_sortedEigenvalues_eq_sort (hA.smul c)
  rw [hsort] at hofFn; exact List.ofFn_injective hofFn
/-- **Schur majorization**: for a real symmetric `n × n` matrix `H`, `H.diag` is majorized by
`sortedEigenvalues H`. -/
theorem schur_diag_majorizedBy_sortedEigenvalues {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) : TauCeti.MajorizedBy H.diag (sortedEigenvalues H) := by
  set hHerm : H.IsHermitian := H.isHermitian_iff_isSymm.mpr hH
  have hmem :
      H.diag ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin n) ↦ hHerm.eigenvalues ∘ σ) := by
    rw [← hHerm.range_re_diag_unitary_mul_mul_star]; exact ⟨1, by ext k; simp [Matrix.diag_apply]⟩
  have hmaj : TauCeti.MajorizedBy H.diag hHerm.eigenvalues :=
    TauCeti.majorizedBy_iff_mem_convexHull_perm.mpr hmem
  let e1 : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let σ : Equiv.Perm (Fin n) := (finCongr (Fintype.card_fin n).symm).trans e1
  have hperm : sortedEigenvalues H = hHerm.eigenvalues ∘ σ := by
    ext i; rw [IsSymm.sortedEigenvalues_eq_eigenvalues₀ hH]
    simp [σ, e1, Matrix.IsHermitian.eigenvalues]
  rw [hperm, TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq] at hmaj
  exact ⟨hmaj.1.comp_perm_right σ, hmaj.2.trans (Equiv.sum_comp σ hHerm.eigenvalues).symm⟩
private lemma prefixSum_sortedEigenvalues_eq_sum_eigenvalues₀ {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) {m : ℕ} (hm : m ≤ Fintype.card (Fin n)) :
    TauCeti.prefixSum m (sortedEigenvalues M) =
      ∑ i : Fin m, (M.isHermitian_iff_isSymm.mpr hM).eigenvalues₀ (Fin.castLE hm i) := by
  have hmn : m ≤ n := by simpa using hm
  rw [TauCeti.prefixSum_def, IsSymm.sortedEigenvalues_eq_eigenvalues₀ hM]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨Fin.castLE hmn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
    fun _ _ ↦ rfl
/-- **Ky Fan eigenvalue majorization**: for real symmetric `n × n` matrices `A` and `B`,
`sortedEigenvalues (A + B)` is majorized by `sortedEigenvalues A + sortedEigenvalues B`. -/
theorem kyFan_sortedEigenvalues_add_majorizedBy {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    TauCeti.MajorizedBy (sortedEigenvalues (A + B))
      (sortedEigenvalues A + sortedEigenvalues B) := by
  have hAB : (A + B).IsSymm := hA.add hB
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, ?_⟩
  · have hantiAB : Antitone (sortedEigenvalues (A + B)) :=
      sortedEigenvalues_antitone (IsSymm.hasRealSpectrum hAB)
    have hantiSum : Antitone (sortedEigenvalues A + sortedEigenvalues B) :=
      (sortedEigenvalues_antitone (IsSymm.hasRealSpectrum hA)).add
        (sortedEigenvalues_antitone (IsSymm.hasRealSpectrum hB))
    rw [TauCeti.decSort_eq_self_of_antitone hantiAB,
      TauCeti.decSort_eq_self_of_antitone hantiSum,
      ← TauCeti.prefixSum_min k (sortedEigenvalues (A + B)),
      ← TauCeti.prefixSum_min k (sortedEigenvalues A + sortedEigenvalues B),
      TauCeti.prefixSum_add]
    set m := min k n; have hm : m ≤ Fintype.card (Fin n) := by simp [m]
    set hHA : A.IsHermitian := A.isHermitian_iff_isSymm.mpr hA
    set hHB : B.IsHermitian := B.isHermitian_iff_isSymm.mpr hB
    set hHAB : (A + B).IsHermitian := (A + B).isHermitian_iff_isSymm.mpr hAB
    rw [prefixSum_sortedEigenvalues_eq_sum_eigenvalues₀ hAB hm,
      prefixSum_sortedEigenvalues_eq_sum_eigenvalues₀ hA hm,
      prefixSum_sortedEigenvalues_eq_sum_eigenvalues₀ hB hm]
    obtain ⟨U, hU, htr⟩ := hHAB.exists_mem_stiefelMatrixSet_trace_eq_sum_eigenvalues₀ hm
    have hsplit : (Uᵀ * (A + B) * U).trace = (Uᵀ * A * U).trace + (Uᵀ * B * U).trace := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
    linarith [hHA.trace_transpose_mul_le_sum_eigenvalues₀ hm hU,
      hHB.trace_transpose_mul_le_sum_eigenvalues₀ hm hU]
  · simp only [Pi.add_apply, Finset.sum_add_distrib,
      sum_sortedEigenvalues_eq_trace (IsSymm.hasRealSpectrum hAB),
      sum_sortedEigenvalues_eq_trace (IsSymm.hasRealSpectrum hA),
      sum_sortedEigenvalues_eq_trace (IsSymm.hasRealSpectrum hB), Matrix.trace_add]
/-- Inertia triple `(ν, δ, μ)` of a real square matrix `A`, consisting of
`(negEigenvalueCount A, A.nullity, posEigenvalueCount A)`. -/
noncomputable def matrixInertia {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : ℕ × ℕ × ℕ := (negEigenvalueCount A, A.nullity, posEigenvalueCount A)
/-- Definitional unfolding of `matrixInertia`. -/
theorem matrixInertia_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    matrixInertia A = (negEigenvalueCount A, A.nullity, posEigenvalueCount A) := by rfl
/-- First (negative eigenvalue) component of `matrixInertia`. -/
@[simp] theorem matrixInertia_fst {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (matrixInertia A).1 = negEigenvalueCount A := by rfl
/-- Second (nullity) component of `matrixInertia`. -/
@[simp] theorem matrixInertia_snd_fst {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (matrixInertia A).2.1 = A.nullity := by rfl
/-- Third (positive eigenvalue) component of `matrixInertia`. -/
@[simp] theorem matrixInertia_snd_snd {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (matrixInertia A).2.2 = posEigenvalueCount A := by rfl
/-- Inertia of a `1 × 1` scalar matrix `Matrix.of (fun _ _ : Fin 1 ↦ s)`. -/
theorem matrixInertia_fin_one (s : ℝ) :
    matrixInertia (Matrix.of fun _ _ : Fin 1 ↦ s) =
      if s < 0 then (1, 0, 0) else if s = 0 then (0, 1, 0) else (0, 0, 1) := by
  classical
  have hdiag : (Matrix.of fun _ _ : Fin 1 ↦ s) = Matrix.diagonal (fun _ : Fin 1 ↦ s) := by
    ext i j; fin_cases i; fin_cases j; rfl
  have hsymm : (Matrix.diagonal (fun _ : Fin 1 ↦ s)).IsSymm := Matrix.isSymm_diagonal _
  rw [hdiag, matrixInertia_def, IsSymm.posEigenvalueCount_eq_posInertia hsymm,
    IsSymm.negEigenvalueCount_eq_negInertia hsymm, Matrix.nullity_diagonal]
  have hpos : ((Matrix.diagonal fun _ : Fin 1 ↦ s).isHermitian_iff_isSymm.mpr hsymm).posInertia =
      #{i : Fin 1 | 0 < s} := by simp
  have hneg : ((Matrix.diagonal fun _ : Fin 1 ↦ s).isHermitian_iff_isSymm.mpr hsymm).negInertia =
      #{i : Fin 1 | s < 0} := by simp
  rw [hpos, hneg]; rcases lt_trichotomy s 0 with hs | rfl | hs
  · simp [hs, not_lt.mpr hs.le, hs.ne]
  · simp
  · simp [hs, not_lt.mpr hs.le, hs.ne']
/-- **Haynsworth inertia additivity for bordered symmetric matrices**: if `A` is symmetric and
`p ∈ LinearMap.range A.mulVecLin`, then the inertia of `borderedMatrix A p` equals the inertia of
its generalized Schur complement `-(p ⬝ᵥ (A.pinv *ᵥ p))` plus `matrixInertia A`. -/
theorem matrixInertia_borderedMatrix_eq_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {p : Fin n → ℝ} (hp : p ∈ LinearMap.range A.mulVecLin) :
    matrixInertia (borderedMatrix A p) =
      matrixInertia (Matrix.of fun _ _ : Fin 1 ↦ -(p ⬝ᵥ (A.pinv *ᵥ p))) + matrixInertia A := by
  obtain ⟨v, hv⟩ := hp
  let B : Matrix (Fin n) Unit ℝ := Matrix.replicateCol Unit p
  have hBv : B = A * Matrix.replicateCol Unit v := by
    ext i ⟨⟩; simpa [B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using (congrFun hv i).symm
  have hApinvSymm : A.pinv.IsSymm :=
    A.pinv.isHermitian_iff_isSymm.mp (A.isHermitian_iff_isSymm.mpr hA).pinv
  have hB : A * A.pinv * B = B := by rw [hBv, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  have hC : Bᵀ * A.pinv * A = Bᵀ := by
    simpa [Matrix.transpose_mul, hA.eq, hApinvSymm.eq, Matrix.mul_assoc] using
      congrArg Matrix.transpose hB
  let P : Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ := Matrix.blockLowerShear (-(Bᵀ * A.pinv))
  have hP : IsUnit P.det := by rw [Matrix.det_blockLowerShear]; exact isUnit_one
  have hPT_det : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact hP
  have hPT : Pᵀ = Matrix.blockUpperShear (-(A.pinv * B)) := by
    simp [P, Matrix.transpose_mul, hApinvSymm.eq]
  have hAGB : A * (A.pinv * B) = B := by rwa [← Matrix.mul_assoc]
  let S : Matrix Unit Unit ℝ := (0 : Matrix Unit Unit ℝ) - Bᵀ * A.pinv * B
  have hS_eq : S = Matrix.of fun _ _ : Unit ↦ -(p ⬝ᵥ (A.pinv *ᵥ p)) := by
    ext ⟨⟩ ⟨⟩
    change 0 - (∑ i : Fin n, (∑ j : Fin n, p j * A.pinv j i) * p i) =
      -(∑ j : Fin n, p j * ∑ i : Fin n, A.pinv j i * p i)
    rw [zero_sub, neg_inj]
    calc ∑ i : Fin n, (∑ j : Fin n, p j * A.pinv j i) * p i
        = ∑ i : Fin n, ∑ j : Fin n, p j * (A.pinv j i * p i) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      _ = ∑ j : Fin n, ∑ i : Fin n, p j * (A.pinv j i * p i) := Finset.sum_comm
      _ = ∑ j : Fin n, p j * ∑ i : Fin n, A.pinv j i * p i :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hcongr : P * borderedMatrix A p * Pᵀ = Matrix.fromBlocks A 0 0 S := by
    have hbord : borderedMatrix A p = Matrix.fromBlocks A B Bᵀ 0 := by ext (i | ⟨⟩) (j | ⟨⟩) <;> rfl
    rw [hbord, Matrix.blockLowerShear_mul_fromBlocks_of_mul_eq B 0 hC, hPT]
    simp [Matrix.blockUpperShear_def, Matrix.fromBlocks_multiply, hAGB,
      Matrix.genSchurComplement₁₁_def, S]
  set hHA : A.IsHermitian := A.isHermitian_iff_isSymm.mpr hA
  have hSSymm : S.IsSymm := by rw [hS_eq]; ext ⟨⟩ ⟨⟩; rfl
  set hHS : S.IsHermitian := S.isHermitian_iff_isSymm.mpr hSSymm
  set hHBord : (borderedMatrix A p).IsHermitian :=
    (borderedMatrix A p).isHermitian_iff_isSymm.mpr ((isSymm_borderedMatrix_iff A p).mpr hA)
  have hFB_herm : (Matrix.fromBlocks A 0 0 S).IsHermitian :=
    hHA.fromBlocks Matrix.conjTranspose_zero hHS
  have heqH : P * borderedMatrix A p * Pᴴ = Matrix.fromBlocks A 0 0 S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hcongr
  have hpos_eq : posEigenvalueCount (borderedMatrix A p) =
      posEigenvalueCount S + posEigenvalueCount A := by
    rw [IsSymm.posEigenvalueCount_eq_posInertia ((isSymm_borderedMatrix_iff A p).mpr hA),
      IsSymm.posEigenvalueCount_eq_posInertia hSSymm, IsSymm.posEigenvalueCount_eq_posInertia hA,
      ← hHBord.posInertia_congr hP]
    have hp1 : (Matrix.isHermitian_mul_mul_conjTranspose P hHBord).posInertia =
        hFB_herm.posInertia := by congr! 1
    rw [hp1, hHA.posInertia_fromBlocks_zero hHS, add_comm]
  have hneg_eq : negEigenvalueCount (borderedMatrix A p) =
      negEigenvalueCount S + negEigenvalueCount A := by
    rw [IsSymm.negEigenvalueCount_eq_negInertia ((isSymm_borderedMatrix_iff A p).mpr hA),
      IsSymm.negEigenvalueCount_eq_negInertia hSSymm, IsSymm.negEigenvalueCount_eq_negInertia hA,
      ← hHBord.negInertia_congr hP]
    have hn1 : (Matrix.isHermitian_mul_mul_conjTranspose P hHBord).negInertia =
        hFB_herm.negInertia := by congr! 1
    rw [hn1, hHA.negInertia_fromBlocks_zero hHS, add_comm]
  have hnul_eq : (borderedMatrix A p).nullity = S.nullity + A.nullity := by
    rw [← Matrix.nullity_congr hP hPT_det (borderedMatrix A p), hcongr,
      Matrix.nullity_fromBlocks_zero, add_comm]
  let e : Unit ≃ Fin 1 := Equiv.ofUnique Unit (Fin 1)
  have hre : Matrix.reindex e e S = Matrix.of fun _ _ : Fin 1 ↦ -(p ⬝ᵥ (A.pinv *ᵥ p)) := by
    ext i j; rw [hS_eq]; rfl
  have h1 : negEigenvalueCount S =
      negEigenvalueCount (Matrix.of fun _ _ : Fin 1 ↦ -(p ⬝ᵥ (A.pinv *ᵥ p))) := by
    rw [← hre, negEigenvalueCount_reindex]
  have h2 : S.nullity = (Matrix.of fun _ _ : Fin 1 ↦ -(p ⬝ᵥ (A.pinv *ᵥ p))).nullity := by
    rw [← hre]; exact (Matrix.nullity_submatrix_equiv S e.symm e.symm).symm
  have h3 : posEigenvalueCount S =
      posEigenvalueCount (Matrix.of fun _ _ : Fin 1 ↦ -(p ⬝ᵥ (A.pinv *ᵥ p))) := by
    rw [← hre, posEigenvalueCount_reindex]
  exact Prod.ext (by simp [matrixInertia_def, hneg_eq, h1])
    (Prod.ext (by simp [matrixInertia_def, hnul_eq, h2])
      (by simp [matrixInertia_def, hpos_eq, h3]))
private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))

/-- **Ferland's bordered matrix lemma**: if `A` is symmetric, `p ≠ 0`, and `borderedMatrix A p` has
at most one positive eigenvalue, then `y ⬝ᵥ (A *ᵥ y) ≤ 0` for all `y` orthogonal to `p`. -/
theorem ferland_nonpos_on_orthogonal_of_bordered {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {p : Fin n → ℝ} (hp : p ≠ 0)
    (hpos : posEigenvalueCount (borderedMatrix A p) ≤ 1) (y : Fin n → ℝ) (hy : p ⬝ᵥ y = 0) :
    y ⬝ᵥ (A *ᵥ y) ≤ 0 := by
  by_contra hnot
  have hy_pos : 0 < y ⬝ᵥ (A *ᵥ y) := lt_of_not_ge hnot
  have hpp : 0 < p ⬝ᵥ p := dotProduct_self_pos_of_ne_zero hp
  have hyy : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero (by rintro rfl; simp at hy_pos)
  set α : ℝ := y ⬝ᵥ (A *ᵥ y); set β : ℝ := y ⬝ᵥ (A *ᵥ p); set γ : ℝ := p ⬝ᵥ (A *ᵥ p)
  set t : ℝ := (β ^ 2 / α - γ + 1) / (2 * (p ⬝ᵥ p))
  have ht_eq : γ + 2 * t * (p ⬝ᵥ p) = β ^ 2 / α + 1 := by
    have : 2 * (p ⬝ᵥ p) ≠ 0 := by positivity
    dsimp [t]; field_simp; ring
  let u : Fin n ⊕ Unit → ℝ := Sum.elim y 0
  let v : Fin n ⊕ Unit → ℝ := Sum.elim p (fun _ ↦ t)
  let f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin n ⊕ Unit → ℝ) :=
    { toFun := fun c ↦ c 0 • u + c 1 • v
      map_add' := fun _ _ ↦ by simp [add_smul]; abel
      map_smul' := fun _ _ ↦ by simp [mul_smul, smul_add] }
  have hfinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    have hinl : c 0 • y + c 1 • p = 0 := by ext i; simpa [f, u, v] using congrFun hc (Sum.inl i)
    have hc0 : c 0 = 0 := by
      have hd := congrArg (y ⬝ᵥ ·) hinl
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_comm y p, hy,
        smul_eq_mul, smul_eq_mul, mul_zero, add_zero, dotProduct_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right hyy.ne'
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add] at hinl
      have hd := congrArg (p ⬝ᵥ ·) hinl
      rw [dotProduct_smul, smul_eq_mul, dotProduct_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_right hpp.ne'
    ext k; fin_cases k <;> assumption
  let W : Submodule ℝ (Fin n ⊕ Unit → ℝ) := LinearMap.range f
  have hdimW : Module.finrank ℝ W = 2 := by
    rw [LinearMap.finrank_range_of_inj hfinj, Module.finrank_fin_fun]
  have hWpos : ∀ w ∈ W, w ≠ 0 → 0 < w ⬝ᵥ (borderedMatrix A p *ᵥ w) := by
    rintro _ ⟨c, rfl⟩ hfc0
    have hc01 : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra hzero; push Not at hzero; apply hfc0
      change c 0 • u + c 1 • v = 0; simp [hzero.1, hzero.2]
    have hfval : f c = Sum.elim (c 0 • y + c 1 • p) (fun _ ↦ c 1 * t) := by
      ext (i | ⟨⟩) <;> simp [f, u, v]
    have hsymm_py : p ⬝ᵥ (A *ᵥ y) = β := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]
    have hquad : f c ⬝ᵥ (borderedMatrix A p *ᵥ f c) =
        α * (c 0 + c 1 * (β / α)) ^ 2 + c 1 ^ 2 := by
      rw [hfval, dotProduct_borderedMatrix_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, dotProduct_smul, hy,
        hsymm_py]
      simp only [smul_eq_mul, mul_zero, zero_add]
      have hα0 : α ≠ 0 := hy_pos.ne'
      have hstep : c 0 * (c 0 * (y ⬝ᵥ (A *ᵥ y))) + c 0 * (c 1 * (y ⬝ᵥ (A *ᵥ p))) +
            (c 0 * (c 1 * β) + c 1 * (c 1 * (p ⬝ᵥ (A *ᵥ p)))) + 2 * (c 1 * t) * (c 1 * (p ⬝ᵥ p)) =
          c 0 ^ 2 * α + 2 * c 0 * c 1 * β + c 1 ^ 2 * (γ + 2 * t * (p ⬝ᵥ p)) := by
        dsimp only [α, β, γ]; ring
      rw [hstep, ht_eq]; field_simp; ring
    rw [hquad]
    rcases eq_or_ne (c 1) 0 with hc1 | hc1
    · have hc0 : c 0 ≠ 0 := hc01.resolve_right (not_not.mpr hc1)
      rw [hc1]; simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact mul_pos hy_pos (sq_pos_of_ne_zero hc0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hy_pos.le (sq_nonneg _)) (sq_pos_of_ne_zero hc1)
  have h2le := le_posEigenvalueCount_of_pos_on_submodule
    ((isSymm_borderedMatrix_iff A p).mpr hA) W hWpos
  omega

/-- Equality-case corollary of `ferland_nonpos_on_orthogonal_of_bordered` when `borderedMatrix A p`
has exactly one positive eigenvalue. -/
theorem ferland_nonpos_on_orthogonal_of_bordered_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {p : Fin n → ℝ} (hp : p ≠ 0)
    (hpos : posEigenvalueCount (borderedMatrix A p) = 1) (y : Fin n → ℝ) (hy : p ⬝ᵥ y = 0) :
    y ⬝ᵥ (A *ᵥ y) ≤ 0 :=
  ferland_nonpos_on_orthogonal_of_bordered hA hp hpos.le y hy

end SpectralAndMajorization

/-! ### 3. Euclidean distance matrices, generalized Laplacians, and Menger–Schoenberg -/

section EDMAndLaplacian

/-- An `n × n` real matrix `D` is a **Euclidean distance matrix (EDM)** if its entries are squared
Euclidean distances `‖x i - x j‖ ^ 2` for some points `x 1, …, x n` in `ℝ^m`. -/
def IsEDM {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m)), ∀ i j, D i j = ‖x i - x j‖ ^ 2
/-- Definitional unfolding of `IsEDM`. -/
theorem isEDM_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsEDM D ↔ ∃ (m : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin m)), ∀ i j, D i j = ‖x i - x j‖ ^ 2 :=
  by rfl
/-- Every Euclidean distance matrix is symmetric. -/
theorem IsEDM.isSymm {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsEDM D) : D.IsSymm := by
  obtain ⟨_, x, hx⟩ := hD; ext i j; rw [Matrix.transpose_apply, hx j i, hx i j, norm_sub_rev]
/-- Every diagonal entry of a Euclidean distance matrix is `0`. -/
theorem IsEDM.diag_eq_zero {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsEDM D) : D.diag = 0 := by
  obtain ⟨_, x, hx⟩ := hD; ext i; simp [Matrix.diag_apply, hx i i]
/-- Every Euclidean distance matrix is entrywise nonnegative. -/
theorem IsEDM.isEntrywiseNonneg {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsEDM D) :
    D.IsEntrywiseNonneg := by
  obtain ⟨_, x, hx⟩ := hD; rw [Matrix.isEntrywiseNonneg_iff]; intro i j; rw [hx i j]; positivity

private lemma inner_sub_smul_self.{u} {V : Type u} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a b : ℝ) (u v : V) :
    ⟪a • u - b • v, a • u - b • v⟫_ℝ =
      a ^ 2 * ⟪u, u⟫_ℝ + b ^ 2 * ⟪v, v⟫_ℝ - 2 * a * b * ⟪u, v⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm u v]; ring

private lemma inner_sub_self.{u} {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    (u v : V) : ⟪u - v, u - v⟫_ℝ = ⟪u, u⟫_ℝ + ⟪v, v⟫_ℝ - 2 * ⟪u, v⟫_ℝ := by
  simpa using inner_sub_smul_self 1 1 u v

private lemma gram_of_innerProductSpace.{u} {n : ℕ} (V : Type u) [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] (x : Fin n → V) :
    (Matrix.of fun i j ↦ @inner ℝ V _ (x i) (x j)).PosSemidef := by
  let F : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (F.isHermitian_iff_isSymm.mpr (by ext i j; simp [F, real_inner_comm])) fun c ↦ ?_
  have hquad : star c ⬝ᵥ (F *ᵥ c) = ⟪∑ i, c i • x i, ∑ j, c j • x j⟫_ℝ := by
    rw [sum_inner]; simp only [F, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Finset.mul_sum, inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hquad]; exact real_inner_self_nonneg

private lemma posSemidef_iff_exists_gram {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} :
    F.PosSemidef ↔ ∃ x : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j, F i j = ⟪x i, x j⟫_ℝ := by
  constructor
  · intro hF
    let hH := hF.isHermitian
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    refine ⟨fun i ↦ WithLp.toLp 2 (fun k ↦ Real.sqrt (hH.eigenvalues k) * U i k), fun i j ↦ ?_⟩
    have hs : F = (U * Matrix.diagonal hH.eigenvalues) * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
        using hH.spectral_theorem
    rw [congrFun₂ hs i j, Matrix.mul_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Matrix.mul_diagonal, Matrix.transpose_apply]
    calc U i k * hH.eigenvalues k * U j k
        = U j k * U i k * (Real.sqrt (hH.eigenvalues k) * Real.sqrt (hH.eigenvalues k)) := by
            rw [Real.mul_self_sqrt (hF.eigenvalues_nonneg k)]; ring
      _ = (Real.sqrt (hH.eigenvalues k) * U j k) * (Real.sqrt (hH.eigenvalues k) * U i k) := by ring
  · rintro ⟨x, hx⟩
    rw [show F = Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ by ext i j; exact hx i j]
    exact gram_of_innerProductSpace _ x

/-- **Gram-matrix characterization of Euclidean distance matrices**: `D` is an EDM if and only if
`D i j = F i i + F j j - 2 * F i j` for some positive semidefinite `n × n` matrix `F`. -/
theorem isEDM_iff_exists_posSemidef {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} :
    IsEDM D ↔ ∃ F : Matrix (Fin n) (Fin n) ℝ, F.PosSemidef ∧
      ∀ i j, D i j = F i i + F j j - 2 * F i j := by
  refine ⟨fun ⟨_, x, hx⟩ ↦ ⟨Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ, gram_of_innerProductSpace _ x,
    fun i j ↦ ?_⟩, fun ⟨F, hF, hDF⟩ ↦ ?_⟩
  · rw [hx i j, ← real_inner_self_eq_norm_sq, inner_sub_self]; rfl
  · obtain ⟨x, hx⟩ := posSemidef_iff_exists_gram.mp hF
    exact ⟨n, x, fun i j ↦ by
      rw [hDF i j, hx i i, hx j j, hx i j, ← real_inner_self_eq_norm_sq, inner_sub_self]⟩

/-- Universe-polymorphic inner-product-space characterization of Euclidean distance matrices. -/
theorem isEDM_iff_exists_innerProductSpace.{u} {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} :
    IsEDM D ↔ ∃ (V : Type u) (_ : SeminormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
      (x : Fin n → V), ∀ i j, D i j = @inner ℝ V _ (x i - x j) (x i - x j) := by
  rw [isEDM_iff_exists_posSemidef]
  constructor
  · rintro ⟨F, hF, hDF⟩
    obtain ⟨x, hx⟩ := posSemidef_iff_exists_gram.mp hF
    let y : Fin n → EuclideanSpace ℝ (ULift.{u} (Fin n)) := fun i ↦
      WithLp.toLp 2 (fun k : ULift.{u} (Fin n) ↦ (x i).ofLp k.down)
    have hy : ∀ i j, ⟪y i, y j⟫_ℝ = F i j := fun i j ↦ by
      rw [hx i j, PiLp.inner_apply, PiLp.inner_apply]
      exact Equiv.ulift.sum_comp fun k ↦ @inner ℝ ℝ _ ((x i).ofLp k) ((x j).ofLp k)
    refine ⟨EuclideanSpace ℝ (ULift.{u} (Fin n)), inferInstance, inferInstance, y, fun i j ↦ ?_⟩
    rw [hDF i j, inner_sub_self, hy i i, hy j j, hy i j]
  · rintro ⟨V, hN, hI, x, hx⟩; let _ := hN; let _ := hI
    refine ⟨Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ, gram_of_innerProductSpace V x, fun i j ↦ ?_⟩
    rw [hx i j, inner_sub_self]; rfl

/-- An `n × n` real matrix `L` is a **generalized Laplacian matrix** if it is symmetric, positive
semidefinite, and annihilates `onesVec n`. -/
def IsGenLaplacian {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  L.IsSymm ∧ L.PosSemidef ∧ L *ᵥ onesVec n = 0
/-- Definitional unfolding of `IsGenLaplacian`. -/
theorem isGenLaplacian_def {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) :
    IsGenLaplacian L ↔ L.IsSymm ∧ L.PosSemidef ∧ L *ᵥ onesVec n = 0 := by rfl
/-- Characterization of `IsGenLaplacian L`. -/
@[simp, grind =] theorem isGenLaplacian_iff {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} :
    IsGenLaplacian L ↔ L.IsSymm ∧ L.PosSemidef ∧ L *ᵥ onesVec n = 0 := by rfl
/-- Every generalized Laplacian is symmetric. -/
theorem IsGenLaplacian.isSymm {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    L.IsSymm := hL.1
/-- Every generalized Laplacian is positive semidefinite. -/
theorem IsGenLaplacian.posSemidef {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) :
    L.PosSemidef := hL.2.1
/-- Every generalized Laplacian annihilates `onesVec n` on the right. -/
theorem IsGenLaplacian.mulVec_onesVec {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L *ᵥ onesVec n = 0 := hL.2.2
/-- Every generalized Laplacian annihilates `onesVec n` on the left. -/
theorem IsGenLaplacian.vecMul_onesVec {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : onesVec n ᵥ* L = 0 := by
  rw [← Matrix.mulVec_transpose, hL.isSymm.eq, hL.mulVec_onesVec]
/-- Every diagonal entry of a generalized Laplacian is nonnegative. -/
theorem IsGenLaplacian.diag_nonneg {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) (i : Fin n) : 0 ≤ L i i := hL.posSemidef.diag_nonneg
/-- Every generalized Laplacian has nonnegative trace. -/
theorem IsGenLaplacian.trace_nonneg {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : 0 ≤ L.trace := hL.posSemidef.trace_nonneg
/-- For a generalized Laplacian `L`, `L *ᵥ x = 0` if and only if `x ⬝ᵥ (L *ᵥ x) = 0`. -/
theorem IsGenLaplacian.mulVec_eq_zero_iff_dotProduct_mulVec_eq_zero {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) (x : Fin n → ℝ) :
    L *ᵥ x = 0 ↔ x ⬝ᵥ (L *ᵥ x) = 0 := by
  simpa [star_trivial] using (hL.posSemidef.dotProduct_mulVec_zero_iff (x := x)).symm
/-- A generalized Laplacian has strictly positive trace if and only if it is nonzero. -/
theorem IsGenLaplacian.trace_pos_iff_ne_zero {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : 0 < L.trace ↔ L ≠ 0 := by
  refine ⟨fun h h0 ↦ by simp [h0] at h, fun hne ↦ lt_of_le_of_ne hL.trace_nonneg fun htr ↦ hne ?_⟩
  have hdiag0 : ∀ i : Fin n, L i i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hL.diag_nonneg j).mp htr.symm i (Finset.mem_univ i)
  ext i j; have hzero_col : L *ᵥ Pi.single j 1 = 0 := by
    rw [hL.mulVec_eq_zero_iff_dotProduct_mulVec_eq_zero]
    simpa [Matrix.mulVec_single_one] using hdiag0 j
  simpa [Matrix.mulVec_single_one] using congrFun hzero_col i
/-- Right multiplication of a generalized Laplacian by `allOnesMatrix n` vanishes. -/
theorem IsGenLaplacian.mul_allOnesMatrix {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : L * allOnesMatrix n = 0 := by
  ext i j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hL.mulVec_onesVec i
/-- Left multiplication of a generalized Laplacian by `allOnesMatrix n` vanishes. -/
theorem IsGenLaplacian.allOnesMatrix_mul {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : allOnesMatrix n * L = 0 := by
  have h := congrArg Matrix.transpose hL.mul_allOnesMatrix
  simpa [Matrix.transpose_mul, hL.isSymm.eq] using h
/-- Centering projection fixes a generalized Laplacian under two-sided multiplication. -/
theorem IsGenLaplacian.centeringProj_mul_mul_centeringProj {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) : centeringProj n * L * centeringProj n = L := by
  rw [centeringProj_def, sub_mul, Matrix.one_mul, smul_mul_assoc, hL.allOnesMatrix_mul, smul_zero,
    sub_zero, mul_sub, Matrix.mul_one, mul_smul_comm, hL.mul_allOnesMatrix, smul_zero, sub_zero]
/-- `L` is a generalized Laplacian iff `L = centeringProj n * F * centeringProj n` for some
symmetric positive semidefinite matrix `F`. -/
theorem isGenLaplacian_iff_exists_posSemidef_centeringProj {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ} :
    IsGenLaplacian L ↔ ∃ F : Matrix (Fin n) (Fin n) ℝ,
      F.IsSymm ∧ F.PosSemidef ∧ L = centeringProj n * F * centeringProj n := by
  refine ⟨fun hL ↦ ⟨L, hL.isSymm, hL.posSemidef, hL.centeringProj_mul_mul_centeringProj.symm⟩, ?_⟩
  rintro ⟨F, hFSymm, hFPSD, rfl⟩
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_centeringProj,
      hFSymm.eq, Matrix.mul_assoc], ?_, ?_⟩
  · have hP : (centeringProj n)ᴴ = centeringProj n := by simp
    simpa [hP, Matrix.mul_assoc] using hFPSD.conjTranspose_mul_mul_same (centeringProj n)
  · rw [← Matrix.mulVec_mulVec, centeringProj_mulVec_onesVec, Matrix.mulVec_zero]
/-- Centered Schoenberg–Young–Householder matrix `Y = -(1 / 2) • (P * D * P)` associated to `D`. -/
noncomputable def edmCenteredGram {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := -(2 : ℝ)⁻¹ • (centeringProj n * D * centeringProj n)
/-- Definitional unfolding of `edmCenteredGram`. -/
theorem edmCenteredGram_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    edmCenteredGram D = -(2 : ℝ)⁻¹ • (centeringProj n * D * centeringProj n) := by rfl
private lemma edmCenteredGram_reconstruct {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : D.IsSymm) (hDiag : D.diag = 0) (i j : Fin n) :
    edmCenteredGram D i i + edmCenteredGram D j j - 2 * edmCenteredGram D i j = D i j := by
  have hM_entry : ∀ a b : Fin n, (centeringProj n * D * centeringProj n) a b =
      D a b - (n : ℝ)⁻¹ * (D *ᵥ onesVec n) a - (n : ℝ)⁻¹ * (D *ᵥ onesVec n) b +
        (n : ℝ)⁻¹ ^ 2 * (onesVec n ⬝ᵥ (D *ᵥ onesVec n)) := fun a b ↦ by
    rw [centeringProj_def, sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, sub_mul]
    simp only [Matrix.sub_apply, smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, smul_eq_mul]
    have hJD : (allOnesMatrix n * D) a b = (D *ᵥ onesVec n) b := by
      simp only [Matrix.mul_apply, allOnesMatrix_apply, one_mul, Matrix.mulVec, dotProduct,
        onesVec_apply, mul_one]
      exact Finset.sum_congr rfl fun k _ ↦ (hSymm.apply k b).symm
    have hDJ : (D * allOnesMatrix n) a b = (D *ᵥ onesVec n) a := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hJDJ : (allOnesMatrix n * D * allOnesMatrix n) a b = onesVec n ⬝ᵥ (D *ᵥ onesVec n) := by
      simp only [Matrix.mul_apply, allOnesMatrix_apply, one_mul, mul_one, dotProduct,
        Matrix.mulVec, onesVec_apply]
      exact Finset.sum_comm
    rw [hJD, hDJ, hJDJ]; ring
  simp only [edmCenteredGram_def, Matrix.smul_apply, smul_eq_mul, hM_entry,
    show D i i = 0 from congrFun hDiag i, show D j j = 0 from congrFun hDiag j]; ring
/-- **Generalized-Laplacian characterization of Euclidean distance matrices**: `D` is an EDM iff
`D` is symmetric and `D i j = G i i + G j j - 2 * G i j` for some generalized Laplacian `G`
(explicitly realized by `edmCenteredGram D`). -/
theorem isEDM_iff_isSymm_and_exists_genLaplacian {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} :
    IsEDM D ↔ D.IsSymm ∧ ∃ G : Matrix (Fin n) (Fin n) ℝ, IsGenLaplacian G ∧
      ∀ i j, D i j = G i i + G j j - 2 * G i j := by
  refine ⟨fun hD ↦ ?_,
    fun ⟨_, G, hG, hDG⟩ ↦ isEDM_iff_exists_posSemidef.mpr ⟨G, hG.posSemidef, hDG⟩⟩
  obtain ⟨F, hFPSD, hDF⟩ := isEDM_iff_exists_posSemidef.mp hD
  have hY_eq : edmCenteredGram D = centeringProj n * F * centeringProj n := by
    have hD_mat : D = Matrix.diagonal F.diag * allOnesMatrix n +
        allOnesMatrix n * Matrix.diagonal F.diag - (2 : ℝ) • F := by
      ext i j; simp [hDF i j, Matrix.diag_apply]
    rw [edmCenteredGram_def, hD_mat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
    have h1 :
        centeringProj n * (Matrix.diagonal F.diag * allOnesMatrix n) * centeringProj n = 0 := by
      rw [← Matrix.mul_assoc (centeringProj n) (Matrix.diagonal F.diag),
        Matrix.mul_assoc _ (allOnesMatrix n), allOnesMatrix_mul_centeringProj, Matrix.mul_zero]
    have h2 :
        centeringProj n * (allOnesMatrix n * Matrix.diagonal F.diag) * centeringProj n = 0 := by
      rw [← Matrix.mul_assoc (centeringProj n) (allOnesMatrix n),
        centeringProj_mul_allOnesMatrix, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, h2, add_zero, zero_sub, mul_smul_comm, smul_mul_assoc, smul_neg, smul_smul]; norm_num
  exact ⟨hD.isSymm, edmCenteredGram D,
    isGenLaplacian_iff_exists_posSemidef_centeringProj.mpr
      ⟨F, F.isHermitian_iff_isSymm.mp hFPSD.isHermitian, hFPSD, hY_eq⟩,
    fun i j ↦ (edmCenteredGram_reconstruct hD.isSymm hD.diag_eq_zero i j).symm⟩
/-- **Menger–Schoenberg theorem**: for `n ≠ 0` and a symmetric zero-diagonal `n × n` matrix `D`,
the following are equivalent:
1. `D` is a Euclidean distance matrix (`IsEDM D`).
2. `D` is conditionally negative semidefinite (`∑ i, x i = 0 → ∑ i, ∑ j, D i j * x i * x j ≤ 0`).
3. The bordered matrix `borderedMatrix D (onesVec n)` has exactly one positive eigenvalue. -/
theorem menger_schoenberg_edm_tfae {n : ℕ} [NeZero n] {D : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : D.IsSymm) (hDiag : D.diag = 0) :
    List.TFAE [IsEDM D, ∀ x : Fin n → ℝ, ∑ i, x i = 0 → ∑ i, ∑ j, D i j * x i * x j ≤ 0,
      posEigenvalueCount (borderedMatrix D (onesVec n)) = 1] := by
  have hquad_eq : ∀ x : Fin n → ℝ, (∑ i, ∑ j, D i j * x i * x j) = x ⬝ᵥ (D *ᵥ x) := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  tfae_have 1 → 2 := by
    intro hEDM x hx
    obtain ⟨F, hFPSD, hDF⟩ := isEDM_iff_exists_posSemidef.mp hEDM
    have hFquad : 0 ≤ x ⬝ᵥ (F *ᵥ x) := by
      simpa [star_trivial] using hFPSD.dotProduct_mulVec_nonneg x
    have h1 : (∑ i, ∑ j, F i i * x i * x j) = (∑ i, F i i * x i) * (∑ j, x j) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 : (∑ i, ∑ j, F j j * x i * x j) = (∑ i, x i) * (∑ j, F j j * x j) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ i, ∑ j, 2 * F i j * x i * x j) = 2 * (x ⬝ᵥ (F *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum : ∑ i, ∑ j, D i j * x i * x j =
        (∑ i, F i i * x i) * (∑ j, x j) + (∑ i, x i) * (∑ j, F j j * x j) -
          2 * (x ⬝ᵥ (F *ᵥ x)) := by
      simp only [hDF, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]
    rw [hsum, hx, mul_zero, zero_mul, add_zero, zero_sub]; linarith
  tfae_have 2 → 3 := by
    intro hCND
    let φ : (Fin n ⊕ Unit → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ onesVec n ⬝ᵥ (w ∘ Sum.inl)
        map_add' := fun u v ↦ dotProduct_add _ (u ∘ Sum.inl) (v ∘ Sum.inl)
        map_smul' := fun c u ↦ dotProduct_smul c _ (u ∘ Sum.inl) }
    have hsurj : Function.Surjective φ := fun r ↦
      ⟨Sum.elim (Pi.single (0 : Fin n) r) (0 : Unit → ℝ),
        by change onesVec n ⬝ᵥ Pi.single (0 : Fin n) r = r; simp⟩
    have hcodim : Fintype.card (Fin n ⊕ Unit) ≤ Module.finrank ℝ (LinearMap.ker φ) + 1 := by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hrange : Module.finrank ℝ (LinearMap.range φ) = 1 := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
      rw [Module.finrank_pi, hrange, add_comm] at hrk; omega
    have hnonpos : ∀ w ∈ LinearMap.ker φ, w ⬝ᵥ (borderedMatrix D (onesVec n) *ᵥ w) ≤ 0 := by
      intro w hw
      have hw_elim : w = Sum.elim (w ∘ Sum.inl) (fun _ ↦ w (Sum.inr ())) := by
        ext (i | ⟨⟩) <;> rfl
      have hsum0 : ∑ i, (w ∘ Sum.inl) i = 0 := by simpa [φ, onesVec_dotProduct] using hw
      rw [hw_elim, dotProduct_borderedMatrix_mulVec]
      have hd0 : onesVec n ⬝ᵥ (w ∘ Sum.inl) = 0 := hw
      rw [hd0, mul_zero, add_zero, ← hquad_eq]; exact hCND (w ∘ Sum.inl) hsum0
    have hu : ∃ u : Fin n ⊕ Unit → ℝ, 0 < u ⬝ᵥ (borderedMatrix D (onesVec n) *ᵥ u) := by
      refine ⟨Sum.elim (Pi.single (0 : Fin n) (1 : ℝ)) (fun _ ↦ (1 : ℝ)), ?_⟩
      rw [dotProduct_borderedMatrix_mulVec]
      have hD00 : (Pi.single (0 : Fin n) (1 : ℝ)) ⬝ᵥ (D *ᵥ Pi.single 0 1) = D 0 0 := by simp
      rw [hD00, show D 0 0 = 0 from congrFun hDiag 0,
        show onesVec n ⬝ᵥ Pi.single (0 : Fin n) (1 : ℝ) = 1 by simp]; norm_num
    exact posEigenvalueCount_eq_one_of_nonpos_on_hyperplane
      ((isSymm_borderedMatrix_iff D (onesVec n)).mpr hSymm) (LinearMap.ker φ) hcodim hnonpos hu
  tfae_have 3 → 2 := fun hpos x hx ↦ by
    rw [hquad_eq]
    exact ferland_nonpos_on_orthogonal_of_bordered_eq_one hSymm (onesVec_ne_zero n) hpos x
      (by rwa [onesVec_dotProduct])
  tfae_have 2 → 1 := by
    intro hCND
    rw [isEDM_iff_isSymm_and_exists_genLaplacian]
    refine ⟨hSymm, edmCenteredGram D, ?_,
      fun i j ↦ (edmCenteredGram_reconstruct hSymm hDiag i j).symm⟩
    have hYSymm : (edmCenteredGram D).IsSymm := by
      rw [edmCenteredGram_def, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_mul, transpose_centeringProj, hSymm.eq, Matrix.mul_assoc]
    have hYPSD : (edmCenteredGram D).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        ((edmCenteredGram D).isHermitian_iff_isSymm.mpr hYSymm) fun z ↦ ?_
      set y := centeringProj n *ᵥ z
      have hy0 : ∑ i, y i = 0 :=
        mem_onesOrthogonal_iff_sum_eq_zero.mp (centeringProj_mulVec_mem_onesOrthogonal n z)
      have hm : (centeringProj n * D * centeringProj n) *ᵥ z = centeringProj n *ᵥ (D *ᵥ y) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hcalc : star z ⬝ᵥ (edmCenteredGram D *ᵥ z) = -(2 : ℝ)⁻¹ * (y ⬝ᵥ (D *ᵥ y)) := by
        rw [star_trivial, edmCenteredGram_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          hm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_centeringProj]
      rw [hcalc]
      linarith [show y ⬝ᵥ (D *ᵥ y) ≤ 0 by rw [← hquad_eq]; exact hCND y hy0]
    have hY1 : edmCenteredGram D *ᵥ onesVec n = 0 := by
      rw [edmCenteredGram_def, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        centeringProj_mulVec_onesVec, Matrix.mulVec_zero, smul_zero]
    exact ⟨hYSymm, hYPSD, hY1⟩
  tfae_finish
end EDMAndLaplacian

/-! ### 4. Generalized Euclidean distance matrices, concrete examples, and realizations -/

section GEDM
/-- The matrix `gedm a b L = a^2 diag(L) J + b^2 J diag(L) - 2ab L` built from scalars `a, b : ℝ`
and an `n × n` matrix `L`. -/
def gedm {n : ℕ} (a b : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  a ^ 2 • (Matrix.diagonal L.diag * allOnesMatrix n) +
    b ^ 2 • (allOnesMatrix n * Matrix.diagonal L.diag) - (2 * a * b) • L
/-- Definitional unfolding of `gedm`. -/
theorem gedm_def {n : ℕ} (a b : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    gedm a b L = a ^ 2 • (Matrix.diagonal L.diag * allOnesMatrix n) +
      b ^ 2 • (allOnesMatrix n * Matrix.diagonal L.diag) - (2 * a * b) • L := by rfl
/-- Entrywise formula `gedm a b L i j = a^2 L i i + b^2 L j j - 2ab L i j`. -/
@[simp, grind =] theorem gedm_apply {n : ℕ} (a b : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    gedm a b L i j = a ^ 2 * L i i + b ^ 2 * L j j - 2 * a * b * L i j := by
  simp [gedm_def, Matrix.diag_apply]
/-- Diagonal of `gedm a b L` equals `(a - b)^2 • L.diag`. -/
@[simp] theorem gedm_diag {n : ℕ} (a b : ℝ) (L : Matrix (Fin n) (Fin n) ℝ) :
    (gedm a b L).diag = (a - b) ^ 2 • L.diag := by
  ext i; simp only [Matrix.diag_apply, gedm_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- For symmetric `L`, transposing `gedm a b L` swaps the parameters `a` and `b`. -/
theorem gedm_transpose {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsSymm) (a b : ℝ) :
    (gedm a b L)ᵀ = gedm b a L := by
  ext i j; simp only [Matrix.transpose_apply, gedm_apply, hL.apply j i]; ring
/-- Two-sided centering of `gedm a b L` recovers `-(2 * a * b) • L` for a generalized Laplacian. -/
theorem centeringProj_mul_gedm_mul_centeringProj {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) (a b : ℝ) :
    centeringProj n * gedm a b L * centeringProj n = -(2 * a * b) • L := by
  rw [gedm_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul]
  have h1 : centeringProj n * (a ^ 2 • (Matrix.diagonal L.diag * allOnesMatrix n)) *
      centeringProj n = 0 := by
    rw [mul_smul_comm, smul_mul_assoc,
      ← Matrix.mul_assoc (centeringProj n) (Matrix.diagonal L.diag),
      Matrix.mul_assoc _ (allOnesMatrix n), allOnesMatrix_mul_centeringProj, Matrix.mul_zero,
      smul_zero]
  have h2 : centeringProj n * (b ^ 2 • (allOnesMatrix n * Matrix.diagonal L.diag)) *
      centeringProj n = 0 := by
    rw [mul_smul_comm, smul_mul_assoc, ← Matrix.mul_assoc (centeringProj n) (allOnesMatrix n),
      centeringProj_mul_allOnesMatrix, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  rw [h1, h2, add_zero, zero_sub, mul_smul_comm, smul_mul_assoc,
    hL.centeringProj_mul_mul_centeringProj, neg_smul]
/-- Action of `gedm a b L` on a zero-sum vector `y ∈ onesOrthogonal n`. -/
theorem gedm_mulVec_of_mem_onesOrthogonal {n : ℕ} (a b : ℝ) (L : Matrix (Fin n) (Fin n) ℝ)
    {y : Fin n → ℝ} (hy : y ∈ onesOrthogonal n) :
    gedm a b L *ᵥ y = b ^ 2 • ((L.diag ⬝ᵥ y) • onesVec n) - (2 * a * b) • (L *ᵥ y) := by
  ext i; have hsum0 : ∑ j, y j = 0 := mem_onesOrthogonal_iff_sum_eq_zero.mp hy
  simp only [Matrix.mulVec, dotProduct, gedm_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, mul_zero, zero_add, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one, Matrix.diag_apply]
  congr 1 <;> rw [Finset.mul_sum] <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Bilinear pairing `x ⬝ᵥ (gedm a b L *ᵥ y)` on `onesOrthogonal n` reduces to
`-(2 * a * b) * (x ⬝ᵥ (L *ᵥ y))`. -/
theorem dotProduct_gedm_mulVec_of_mem_onesOrthogonal {n : ℕ} (a b : ℝ)
    (L : Matrix (Fin n) (Fin n) ℝ) {x y : Fin n → ℝ}
    (hx : x ∈ onesOrthogonal n) (hy : y ∈ onesOrthogonal n) :
    x ⬝ᵥ (gedm a b L *ᵥ y) = -(2 * a * b) * (x ⬝ᵥ (L *ᵥ y)) := by
  rw [gedm_mulVec_of_mem_onesOrthogonal a b L hy, dotProduct_sub, dotProduct_smul, dotProduct_smul,
    dotProduct_comm x (onesVec n), mem_onesOrthogonal_iff.mp hx, smul_zero, smul_zero, zero_sub,
    dotProduct_smul, smul_eq_mul, neg_mul]
/-- Entrywise nonnegativity of `gedm a b L` for any generalized Laplacian `L`. -/
theorem IsGenLaplacian.isEntrywiseNonneg_gedm {n : ℕ} {L : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsGenLaplacian L) (a b : ℝ) : (gedm a b L).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]; intro i j
  let z : Fin n → ℝ := a • Pi.single i 1 - b • Pi.single j 1
  have hz : 0 ≤ z ⬝ᵥ (L *ᵥ z) := by
    simpa [star_trivial] using hL.posSemidef.dotProduct_mulVec_nonneg z
  have hsd : ∀ u v : Fin n, Pi.single u (1 : ℝ) ⬝ᵥ L.col v = L u v := fun _ _ ↦ by simp
  have hcalc : z ⬝ᵥ (L *ᵥ z) = gedm a b L i j := by
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_single_one, sub_dotProduct,
      dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsd, gedm_apply,
      hL.isSymm.apply j i]; ring
  rwa [← hcalc]
/-- An `n × n` real matrix `D` is a **generalized Euclidean distance matrix (GEDM)** if
`D = gedm a b L` for some positive numbers `a, b > 0` and generalized Laplacian `L`. -/
def IsGEDM {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ a > 0, ∃ b > 0, ∃ L, IsGenLaplacian L ∧ D = gedm a b L
/-- Definitional unfolding of `IsGEDM`. -/
theorem isGEDM_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) :
    IsGEDM D ↔ ∃ a > 0, ∃ b > 0, ∃ L, IsGenLaplacian L ∧ D = gedm a b L := by rfl
/-- Transpose of a generalized Euclidean distance matrix is a GEDM. -/
theorem IsGEDM.transpose {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) : IsGEDM Dᵀ := by
  obtain ⟨a, ha, b, hb, L, hL, rfl⟩ := hD; exact ⟨b, hb, a, ha, L, hL, gedm_transpose hL.isSymm a b⟩
/-- Every generalized Euclidean distance matrix is entrywise nonnegative. -/
theorem IsGEDM.isEntrywiseNonneg {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) :
    D.IsEntrywiseNonneg := by
  obtain ⟨a, _, b, _, L, hL, rfl⟩ := hD; exact hL.isEntrywiseNonneg_gedm a b
/-- Every Euclidean distance matrix is a generalized Euclidean distance matrix (`a = b = 1`). -/
theorem IsEDM.isGEDM {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsEDM D) : IsGEDM D := by
  obtain ⟨_, G, hG, hDG⟩ := isEDM_iff_isSymm_and_exists_genLaplacian.mp hD
  exact ⟨1, zero_lt_one, 1, zero_lt_one, G, hG, by ext i j; simpa [gedm_apply] using hDG i j⟩
/-- For `a > 0`, `b > 0`, and generalized Laplacian `L`, `gedm a b L = 0` iff `L = 0`. -/
theorem gedm_eq_zero_iff {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) : gedm a b L = 0 ↔ L = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by ext i j; simp [h0]⟩
  have hc := centeringProj_mul_gedm_mul_centeringProj hL a b
  rw [h0, Matrix.mul_zero, Matrix.zero_mul, eq_comm, smul_eq_zero] at hc
  exact hc.resolve_left (neg_ne_zero.mpr (by positivity))
/-- If `D = gedm a b L` is nonzero with `a > 0`, `b > 0`, and `IsGenLaplacian L`, then `2 ≤ n`,
`L ≠ 0`, and `0 < L.trace`. -/
theorem two_le_and_trace_pos_of_gedm_ne_zero {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) (hD : gedm a b L ≠ 0) :
    2 ≤ n ∧ L ≠ 0 ∧ 0 < L.trace := by
  have hL0 : L ≠ 0 := fun h0 ↦ hD ((gedm_eq_zero_iff ha hb hL).mpr h0)
  refine ⟨?_, hL0, hL.trace_pos_iff_ne_zero.mpr hL0⟩
  by_contra hlt; rcases n with _ | _ | _
  · exact hL0 (Matrix.ext fun i ↦ i.elim0)
  · apply hL0; ext i j; fin_cases i; fin_cases j
    simpa [Matrix.mulVec, dotProduct] using congrFun hL.mulVec_onesVec 0
  · omega
/-- Sharp symmetry criterion for `gedm a b L` when `a, b > 0` and `L` is symmetric: `gedm a b L`
is symmetric iff `a = b` or `L` has constant diagonal. -/
theorem isSymm_gedm_iff {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : L.IsSymm) :
    (gedm a b L).IsSymm ↔ a = b ∨ ∀ i j, L i i = L j j := by
  constructor
  · intro hS
    by_cases hab : a = b
    · exact Or.inl hab
    · refine Or.inr fun i j ↦ ?_
      have hij : gedm a b L j i = gedm a b L i j := hS.apply i j
      simp only [gedm_apply, hL.apply j i] at hij
      have hprod : (a - b) * (a + b) * (L i i - L j j) = 0 := by linarith
      have hne : (a - b) * (a + b) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hab) (by positivity)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hne)
  · rintro (rfl | hconst)
    · rw [Matrix.IsSymm, gedm_transpose hL a a]
    · ext i j
      rw [Matrix.transpose_apply, gedm_apply, gedm_apply, hL.apply j i, hconst j i, add_comm]
/-- For a nonzero generalized Laplacian `L` and `a, b > 0`, `gedm a b L` has zero diagonal iff
`a = b`. -/
theorem gedm_diag_eq_zero_iff {n : ℕ} {a b : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) (hL0 : L ≠ 0) :
    (gedm a b L).diag = 0 ↔ a = b := by
  rw [gedm_diag, smul_eq_zero]
  have hdiag_ne : L.diag ≠ 0 := fun hd ↦ (hL.trace_pos_iff_ne_zero.mpr hL0).ne'
    (by rw [Matrix.trace, hd]; simp)
  simp [hdiag_ne, sub_eq_zero]
/-- For a nonzero generalized Laplacian `L` and `a, b > 0`, `gedm a b L` is an EDM iff `a = b`. -/
theorem isEDM_gedm_iff {n : ℕ} {a b : ℝ}
    {L : Matrix (Fin n) (Fin n) ℝ} (hL : IsGenLaplacian L) (hL0 : L ≠ 0) :
    IsEDM (gedm a b L) ↔ a = b := by
  refine ⟨fun hEDM ↦ (gedm_diag_eq_zero_iff hL hL0).mp hEDM.diag_eq_zero, fun hab ↦ ?_⟩
  subst hab
  refine isEDM_iff_exists_posSemidef.mpr ⟨a ^ 2 • L, hL.posSemidef.smul (sq_nonneg a), fun i j ↦ ?_⟩
  simp only [gedm_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- A generalized Euclidean distance matrix `D` is a Euclidean distance matrix iff `D.diag = 0`. -/
theorem IsGEDM.isEDM_iff_diag_eq_zero {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} (hD : IsGEDM D) :
    IsEDM D ↔ D.diag = 0 := by
  refine ⟨IsEDM.diag_eq_zero, fun hdiag ↦ ?_⟩
  obtain ⟨a, _, b, _, L, hL, rfl⟩ := hD
  by_cases hL0 : L = 0
  · subst hL0; exact isEDM_iff_exists_posSemidef.mpr ⟨0, Matrix.PosSemidef.zero, fun _ _ ↦ by simp⟩
  · exact (isEDM_gedm_iff hL hL0).mpr ((gedm_diag_eq_zero_iff hL hL0).mp hdiag)
/-- The `3 × 3` generalized Laplacian `[[3, -1, -2], [-1, 3, -2], [-2, -2, 4]]`. -/
def exampleLaplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![3, -1, -2], ![-1, 3, -2], ![-2, -2, 4]]
/-- The `3 × 3` generalized Euclidean distance matrix `[[12, 36, 51], [36, 12, 51], [43, 43, 16]]`
associated to `exampleLaplacian` with `a = 1` and `b = 3`. -/
def exampleGEDM : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![12, 36, 51], ![36, 12, 51], ![43, 43, 16]]
private lemma dotProduct_exampleLaplacian_mulVec (x : Fin 3 → ℝ) :
    x ⬝ᵥ (exampleLaplacian *ᵥ x) =
      (x 0 - x 1) ^ 2 + 2 * (x 0 - x 2) ^ 2 + 2 * (x 1 - x 2) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, exampleLaplacian, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
/-- `exampleLaplacian` is a generalized Laplacian matrix. -/
theorem isGenLaplacian_exampleLaplacian : IsGenLaplacian exampleLaplacian := by
  have hsymm : exampleLaplacian.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleLaplacian]
  refine ⟨hsymm, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (exampleLaplacian.isHermitian_iff_isSymm.mpr hsymm) fun x ↦ ?_, ?_⟩
  · rw [star_trivial, dotProduct_exampleLaplacian_mulVec]; positivity
  · ext i
    fin_cases i <;> norm_num [exampleLaplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
/-- `exampleGEDM` equals `gedm 1 3 exampleLaplacian`. -/
theorem exampleGEDM_eq_gedm : exampleGEDM = gedm 1 3 exampleLaplacian := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleGEDM, gedm_apply, exampleLaplacian]
/-- `exampleGEDM` is a generalized Euclidean distance matrix. -/
theorem isGEDM_exampleGEDM : IsGEDM exampleGEDM :=
  ⟨1, zero_lt_one, 3, by norm_num, exampleLaplacian, isGenLaplacian_exampleLaplacian,
    exampleGEDM_eq_gedm⟩
/-- `exampleGEDM` is nonzero. -/
theorem exampleGEDM_ne_zero : exampleGEDM ≠ 0 := by
  intro h; have h00 : exampleGEDM 0 0 = 0 := congrFun₂ h 0 0; norm_num [exampleGEDM] at h00
/-- `exampleLaplacian` has rank `2`. -/
theorem rank_exampleLaplacian_eq_two : exampleLaplacian.rank = 2 := by
  have hker : LinearMap.ker exampleLaplacian.mulVecLin = Submodule.span ℝ {onesVec 3} := by
    ext x; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      isGenLaplacian_exampleLaplacian.mulVec_eq_zero_iff_dotProduct_mulVec_eq_zero,
      dotProduct_exampleLaplacian_mulVec, Submodule.mem_span_singleton]
    refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; simp⟩
    have hs1 := sq_nonneg (x 0 - x 1); have hs2 := sq_nonneg (x 0 - x 2)
    have hs3 := sq_nonneg (x 1 - x 2)
    have h01 : x 0 = x 1 := by nlinarith
    have h12 : x 1 = x 2 := by nlinarith
    exact ⟨x 2, by ext i; fin_cases i <;> simp [h01, h12]⟩
  have hnul : exampleLaplacian.nullity = 1 := by
    rw [Matrix.nullity_def, hker, finrank_span_singleton (onesVec_ne_zero 3)]
  have hrn := exampleLaplacian.rank_add_nullity; rw [Fintype.card_fin, hnul] at hrn; omega

/-- Complete-graph Laplacian `3I - J` on `Fin 3`, having constant diagonal `(2, 2, 2)`. -/
def k3Laplacian : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![2, -1, -1], ![-1, 2, -1], ![-1, -1, 2]]
/-- Symmetric non-EDM generalized Euclidean distance matrix `gedm 1 2 k3Laplacian`. -/
def k3SymmetricGEDM : Matrix (Fin 3) (Fin 3) ℝ := gedm 1 2 k3Laplacian
/-- `k3SymmetricGEDM` is a nonzero symmetric generalized Euclidean distance matrix on `Fin 3` that
is not a Euclidean distance matrix. -/
theorem isGEDM_and_isSymm_and_not_isEDM_k3SymmetricGEDM :
    IsGEDM k3SymmetricGEDM ∧ k3SymmetricGEDM.IsSymm ∧ k3SymmetricGEDM ≠ 0 ∧
      ¬ IsEDM k3SymmetricGEDM := by
  have hsymmL : k3Laplacian.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [k3Laplacian]
  have hLap : IsGenLaplacian k3Laplacian := by
    refine ⟨hsymmL, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (k3Laplacian.isHermitian_iff_isSymm.mpr hsymmL) fun x ↦ ?_, ?_⟩
    · have hq : star x ⬝ᵥ (k3Laplacian *ᵥ x) =
          (x 0 - x 1) ^ 2 + (x 0 - x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, k3Laplacian,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hq]; positivity
    · ext i; fin_cases i <;> norm_num [k3Laplacian, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hgedm : IsGEDM k3SymmetricGEDM := ⟨1, zero_lt_one, 2, by norm_num, k3Laplacian, hLap, rfl⟩
  have hsymmD : k3SymmetricGEDM.IsSymm :=
    (isSymm_gedm_iff zero_lt_one (by norm_num) hsymmL).mpr
      (Or.inr fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [k3Laplacian])
  have h00 : k3SymmetricGEDM 0 0 = 2 := by norm_num [k3SymmetricGEDM, gedm_apply, k3Laplacian]
  refine ⟨hgedm, hsymmD, fun h0 ↦ by rw [h0] at h00; norm_num at h00, fun hEDM ↦ ?_⟩
  linarith [show k3SymmetricGEDM 0 0 = 0 from congrFun hEDM.diag_eq_zero 0]

/-- **Fixed-parameter centered Euclidean realization**: for any scalars `a, b : ℝ`, `D = gedm a b L`
for some generalized Laplacian `L` iff `D i j = ⟪a • x i - b • x j, a • x i - b • x j⟫_ℝ` for some
centered configuration `x : Fin n → EuclideanSpace ℝ (Fin n)` with `∑ j, x j = 0`. -/
theorem exists_gedm_iff_exists_euclidean {n : ℕ} {a b : ℝ} {D : Matrix (Fin n) (Fin n) ℝ} :
    (∃ L, IsGenLaplacian L ∧ D = gedm a b L) ↔
      ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
        (∑ j, x j = 0) ∧ ∀ i j, D i j = ⟪a • x i - b • x j, a • x i - b • x j⟫_ℝ := by
  constructor
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨x, hx⟩ := posSemidef_iff_exists_gram.mp hL.posSemidef
    have hnorm0 : ‖∑ j : Fin n, x j‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum, ← hx]
      rw [show (∑ i : Fin n, ∑ j : Fin n, L i j) = onesVec n ⬝ᵥ (L *ᵥ onesVec n) by
        simp [dotProduct, Matrix.mulVec], hL.mulVec_onesVec, dotProduct_zero]
    exact ⟨x, norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0), fun i j ↦ by
      rw [gedm_apply, hx i i, hx j j, hx i j, inner_sub_smul_self]⟩
  · rintro ⟨x, hsum0, hx⟩
    let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ
    have hPSD : L.PosSemidef := gram_of_innerProductSpace _ x
    refine ⟨L, ⟨L.isHermitian_iff_isSymm.mp hPSD.isHermitian, hPSD,
      by ext i; simp [L, Matrix.mulVec, dotProduct, ← inner_sum, hsum0]⟩, ?_⟩
    ext i j; rw [hx i j, gedm_apply, inner_sub_smul_self]; rfl

/-- **Fixed-parameter universe-polymorphic centered inner-product realization** of `gedm a b L`. -/
theorem exists_gedm_iff_exists_innerProductSpace.{u} {n : ℕ} {a b : ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} :
    (∃ L, IsGenLaplacian L ∧ D = gedm a b L) ↔
      ∃ (V : Type u) (_ : SeminormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (x : Fin n → V),
        (∑ j, x j = 0) ∧ ∀ i j, D i j = @inner ℝ V _ (a • x i - b • x j) (a • x i - b • x j) := by
  constructor
  · intro h
    obtain ⟨x, hsum0, hx⟩ := exists_gedm_iff_exists_euclidean.mp h
    let y : Fin n → EuclideanSpace ℝ (ULift.{u} (Fin n)) := fun i ↦
      WithLp.toLp 2 (fun k : ULift.{u} (Fin n) ↦ (x i).ofLp k.down)
    have hysum : ∑ j : Fin n, y j = 0 := by
      ext k; simpa [y] using congrFun (congrArg WithLp.ofLp hsum0) k.down
    have hyinner : ∀ i j, ⟪a • y i - b • y j, a • y i - b • y j⟫_ℝ =
        ⟪a • x i - b • x j, a • x i - b • x j⟫_ℝ := fun i j ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      exact Equiv.ulift.sum_comp fun k ↦
        @inner ℝ ℝ _ ((a • x i - b • x j).ofLp k) ((a • x i - b • x j).ofLp k)
    exact ⟨EuclideanSpace ℝ (ULift.{u} (Fin n)), inferInstance, inferInstance, y, hysum,
      fun i j ↦ (hx i j).trans (hyinner i j).symm⟩
  · rintro ⟨V, hN, hI, x, hsum0, hx⟩
    let _ := hN; let _ := hI
    let L : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪x i, x j⟫_ℝ
    have hPSD : L.PosSemidef := gram_of_innerProductSpace V x
    refine ⟨L, ⟨L.isHermitian_iff_isSymm.mp hPSD.isHermitian, hPSD,
      by ext i; simp [L, Matrix.mulVec, dotProduct, ← inner_sum, hsum0]⟩, ?_⟩
    ext i j; rw [hx i j, gedm_apply, inner_sub_smul_self]; rfl

/-- **Centered Euclidean realization of generalized Euclidean distance matrices**: `D` is a GEDM iff
there exist `a, b > 0` and `x : Fin n → EuclideanSpace ℝ (Fin n)` with `∑ j, x j = 0` and
`D i j = ⟪a • x i - b • x j, a • x i - b • x j⟫_ℝ`. -/
theorem isGEDM_iff_exists_euclidean {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} :
    IsGEDM D ↔ ∃ a : ℝ, a > 0 ∧ ∃ b : ℝ, b > 0 ∧ ∃ x : Fin n → EuclideanSpace ℝ (Fin n),
      (∑ j, x j = 0) ∧ ∀ i j, D i j = ⟪a • x i - b • x j, a • x i - b • x j⟫_ℝ :=
  ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, exists_gedm_iff_exists_euclidean.mp h⟩,
   fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, exists_gedm_iff_exists_euclidean.mpr h⟩⟩

/-- **Universe-polymorphic centered inner-product realization of generalized Euclidean distance
matrices**. -/
theorem isGEDM_iff_exists_innerProductSpace.{u} {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ} :
    IsGEDM D ↔ ∃ a : ℝ, a > 0 ∧ ∃ b : ℝ, b > 0 ∧ ∃ (V : Type u) (_ : SeminormedAddCommGroup V)
      (_ : InnerProductSpace ℝ V) (x : Fin n → V),
        (∑ j, x j = 0) ∧ ∀ i j, D i j = @inner ℝ V _ (a • x i - b • x j) (a • x i - b • x j) :=
  ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, exists_gedm_iff_exists_innerProductSpace.{u}.mp h⟩,
   fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, b, hb, exists_gedm_iff_exists_innerProductSpace.{u}.mpr h⟩⟩

end GEDM

end Papers.arxiv_2103_03603

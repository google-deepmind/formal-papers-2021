/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Yuan, Hui Zhang, Hongxia Wang,
   "Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence", arXiv:2101.04807 (v2),
   https://arxiv.org/abs/2101.04807, DOI: https://doi.org/10.1002/mma.7990. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2101_04807.Algorithm

/-!
# Column-Submatrix Singular Value Constant and Nonzero Signal Floor

Defines and establishes the basic theory of the two matrix/vector constants appearing in the
Schöpfer–Lorenz global Bregman error bound (Section 4.1 of Ziyang Yuan, Hui Zhang, and Hongxia
Wang, *Sparse Sampling Kaczmarz-Motzkin Method with Linear Convergence*, `arXiv:2101.04807v2`,
`docsiamart.tex`):

1. `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue`
   ($\tilde{\sigma}_{\min}(\mathbf{A})$): the minimum of `smallestNonzeroSingularValue` over all
   nonzero column submatrices of `A`.
2. `Papers.arxiv_2101_04807.absMinNonzero` ($|\mathbf{x}|_{\min}$): the smallest nonzero
   coordinate magnitude of `x : EuclideanSpace ℝ (Fin n)`.

## Main declarations

- `Papers.arxiv_2101_04807.colSubmatrixOp`,
  `Papers.arxiv_2101_04807.colSubmatrixOp_def`,
  `Papers.arxiv_2101_04807.colSubmatrixOp_apply`,
  `Papers.arxiv_2101_04807.colSubmatrixOp_apply_eq_sum_colVec`,
  `Papers.arxiv_2101_04807.colSubmatrixOp_single`,
  `Papers.arxiv_2101_04807.colSubmatrixOp_ne_zero_of_exists_colVec_ne_zero`,
  `Papers.arxiv_2101_04807.colSubmatrixOp_ker_eq_bot_of_linearIndependent`,
  `Papers.arxiv_2101_04807.colSubmatrixOp_exists_ne_zero_iff`.
- `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue`,
  `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue_def`,
  `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue_nonneg`,
  `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue_zero`,
  `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue_le`,
  `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue_pos_iff`,
  `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue_eq_zero_iff`,
  `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue_le_singVal`,
  `Papers.arxiv_2101_04807.singVal_le_submatrixSmallestNonzeroSingularValue_of_injective`,
  `Papers.arxiv_2101_04807.submatrixSmallestNonzeroSingularValue_eq_of_injective`.
- `Papers.arxiv_2101_04807.absMinNonzero`,
  `Papers.arxiv_2101_04807.absMinNonzero_def`,
  `Papers.arxiv_2101_04807.absMinNonzero_nonneg`,
  `Papers.arxiv_2101_04807.absMinNonzero_zero`,
  `Papers.arxiv_2101_04807.absMinNonzero_le_abs`,
  `Papers.arxiv_2101_04807.absMinNonzero_pos_iff`,
  `Papers.arxiv_2101_04807.absMinNonzero_eq_zero_iff`.

## Source correspondence

Anchored to `docsiamart.tex` (`arXiv:2101.04807v2`, Table 1 line
216 and Lemma `` lines 442–447).

## Formalization notes

Table 1 (`line 216`) describes $\tilde{\sigma}_{\min}(\mathbf{A})$ ambiguously as "the non-zero
smallest singular value", and Lemma `` (`lines 442–447`) omits its definition.
On underdetermined / rank-deficient matrices, the full-matrix smallest nonzero singular value is
strictly larger than the Schöpfer–Lorenz column-submatrix minimum
`submatrixSmallestNonzeroSingularValue` (`submatrixSmallestNonzeroSingularValue_le_singVal`, with
equality on full-column-rank matrices by `submatrixSmallestNonzeroSingularValue_eq_of_injective`).
-/

public section

namespace Papers.arxiv_2101_04807

open Finset Matrix Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### Column submatrices and submatrix smallest nonzero singular value -/

section SubmatrixSingularValue

/-- Column submatrix linear operator restricting `Matrix.toEuclideanLin A` to the column subset
`J : Finset (Fin n)`. -/
@[expose]
noncomputable def colSubmatrixOp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin n)) :
    EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin (A.submatrix id (Subtype.val : J → Fin n))).toContinuousLinearMap

/-- Unfolding formula for `colSubmatrixOp`. -/
lemma colSubmatrixOp_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin n)) :
    colSubmatrixOp A J =
      (Matrix.toEuclideanLin
        (A.submatrix id (Subtype.val : J → Fin n))).toContinuousLinearMap :=
  rfl

/-- Coordinate evaluation of `colSubmatrixOp`. -/
lemma colSubmatrixOp_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (J : Finset (Fin n))
    (u : EuclideanSpace ℝ J) (i : Fin m) :
    colSubmatrixOp A J u i = ∑ j : J, A i j.1 * u j := by
  simp [colSubmatrixOp_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Expansion of `colSubmatrixOp A J u` as a linear combination of matrix columns `colVec A j`. -/
theorem colSubmatrixOp_apply_eq_sum_colVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (J : Finset (Fin n)) (u : EuclideanSpace ℝ J) :
    colSubmatrixOp A J u = ∑ j : J, u j • colVec A j.1 := by
  ext i
  rw [colSubmatrixOp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, colVec_apply, mul_comm]

/-- Applying `colSubmatrixOp A J` to a standard basis vector `EuclideanSpace.single ⟨j, hj⟩ 1`
returns column `colVec A j`. -/
lemma colSubmatrixOp_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {J : Finset (Fin n)}
    {j : Fin n} (hj : j ∈ J) :
    colSubmatrixOp A J (EuclideanSpace.single (⟨j, hj⟩ : J) (1 : ℝ)) = colVec A j := by
  classical
  rw [colSubmatrixOp_apply_eq_sum_colVec]
  refine (Finset.sum_eq_single (⟨j, hj⟩ : J) (fun k _ hkj ↦ by
    simp [EuclideanSpace.single, hkj]) (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans ?_
  simp [EuclideanSpace.single]

/-- If `colVec A j ≠ 0` for some `j ∈ J`, then `colSubmatrixOp A J ≠ 0`. -/
lemma colSubmatrixOp_ne_zero_of_exists_colVec_ne_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {J : Finset (Fin n)} (hcol : ∃ j ∈ J, colVec A j ≠ 0) :
    colSubmatrixOp A J ≠ 0 := by
  obtain ⟨j, hj, hj_ne⟩ := hcol
  intro hzero
  apply hj_ne
  rw [← colSubmatrixOp_single A hj, hzero, zero_apply]

/-- Linear independence of the columns `{colVec A j | j ∈ J}` implies trivial kernel for
`colSubmatrixOp A J`. -/
theorem colSubmatrixOp_ker_eq_bot_of_linearIndependent {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {J : Finset (Fin n)}
    (hJ : LinearIndependent ℝ (fun j : J ↦ colVec A j.1)) :
    LinearMap.ker (colSubmatrixOp A J).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro u hu
  change colSubmatrixOp A J u = 0 at hu
  rw [colSubmatrixOp_apply_eq_sum_colVec] at hu
  ext j
  exact (Fintype.linearIndependent_iff.mp hJ) (fun k : J ↦ u k) hu j

/-- Existence of a nonzero column submatrix is equivalent to `A ≠ 0`. -/
@[simp]
theorem colSubmatrixOp_exists_ne_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ J : Finset (Fin n), colSubmatrixOp A J ≠ 0) ↔ A ≠ 0 := by
  constructor
  · rintro ⟨J, hJ⟩ rfl
    exact hJ (by ext u i; simp [colSubmatrixOp_apply])
  · intro hA
    have hex : ∃ (i : Fin m) (j : Fin n), A i j ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hA (Matrix.ext fun i j ↦ hnone i j)
    obtain ⟨i, j, hij⟩ := hex
    refine ⟨{j}, colSubmatrixOp_ne_zero_of_exists_colVec_ne_zero A
      ⟨j, Finset.mem_singleton_self j, fun h0 ↦ ?_⟩⟩
    have hi := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u i) h0
    simp only [colVec_apply, PiLp.zero_apply] at hi
    exact hij hi

/-- Minimum over all nonzero column submatrices of the smallest nonzero singular value
`\tilde{\sigma}_{\min}(\mathbf{A})` (`Schöpfer–Lorenz [2016Linear]`), and `0` when `A = 0`. -/
@[expose]
noncomputable def submatrixSmallestNonzeroSingularValue {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  @dite ℝ (∃ J : Finset (Fin n), colSubmatrixOp A J ≠ 0) (Classical.propDecidable _)
    (fun _ ↦ sInf ((fun J ↦ (colSubmatrixOp A J).smallestNonzeroSingularValue) ''
      {J : Finset (Fin n) | colSubmatrixOp A J ≠ 0}))
    (fun _ ↦ 0)

/-- Unfolding formula for `submatrixSmallestNonzeroSingularValue`. -/
lemma submatrixSmallestNonzeroSingularValue_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    submatrixSmallestNonzeroSingularValue A =
      @dite ℝ (∃ J : Finset (Fin n), colSubmatrixOp A J ≠ 0) (Classical.propDecidable _)
        (fun _ ↦ sInf ((fun J ↦ (colSubmatrixOp A J).smallestNonzeroSingularValue) ''
          {J : Finset (Fin n) | colSubmatrixOp A J ≠ 0}))
        (fun _ ↦ 0) :=
  rfl

/-- Nonnegativity of `submatrixSmallestNonzeroSingularValue`. -/
theorem submatrixSmallestNonzeroSingularValue_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ submatrixSmallestNonzeroSingularValue A := by
  rw [submatrixSmallestNonzeroSingularValue_def]
  split_ifs with h
  · obtain ⟨J₀, hJ₀⟩ := h
    refine le_csInf ⟨_, J₀, hJ₀, rfl⟩ ?_
    rintro _ ⟨J, _, rfl⟩
    exact ContinuousLinearMap.smallestNonzeroSingularValue_nonneg _
  · exact le_rfl

/-- `submatrixSmallestNonzeroSingularValue` of the zero matrix vanishes. -/
@[simp]
theorem submatrixSmallestNonzeroSingularValue_zero (m n : ℕ) :
    submatrixSmallestNonzeroSingularValue (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  rw [submatrixSmallestNonzeroSingularValue_def]
  refine dite_eq_right ?_
  rw [colSubmatrixOp_exists_ne_zero_iff]
  exact not_not.mpr rfl

/-- Any nonzero column submatrix upper-bounds `submatrixSmallestNonzeroSingularValue A`. -/
theorem submatrixSmallestNonzeroSingularValue_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {J : Finset (Fin n)} (hJ : colSubmatrixOp A J ≠ 0) :
    submatrixSmallestNonzeroSingularValue A ≤
      (colSubmatrixOp A J).smallestNonzeroSingularValue := by
  have hex : ∃ K : Finset (Fin n), colSubmatrixOp A K ≠ 0 := ⟨J, hJ⟩
  rw [submatrixSmallestNonzeroSingularValue_def, dite_eq_left hex]
  refine csInf_le ?_ ⟨J, hJ, rfl⟩
  exact ⟨0, by
    rintro _ ⟨K, _, rfl⟩
    exact ContinuousLinearMap.smallestNonzeroSingularValue_nonneg _⟩

/-- Positivity criterion: `0 < submatrixSmallestNonzeroSingularValue A ↔ A ≠ 0`. -/
theorem submatrixSmallestNonzeroSingularValue_pos_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 < submatrixSmallestNonzeroSingularValue A ↔ A ≠ 0 := by
  constructor
  · intro hpos
    by_contra hA
    subst hA
    simp only [submatrixSmallestNonzeroSingularValue_zero, lt_self_iff_false] at hpos
  · intro hA
    have hex : ∃ J : Finset (Fin n), colSubmatrixOp A J ≠ 0 :=
      (colSubmatrixOp_exists_ne_zero_iff A).mpr hA
    obtain ⟨J₀, hJ₀⟩ := (colSubmatrixOp_exists_ne_zero_iff A).mpr hA
    let S : Set ℝ := (fun J ↦ (colSubmatrixOp A J).smallestNonzeroSingularValue) ''
      {J : Finset (Fin n) | colSubmatrixOp A J ≠ 0}
    have hS_ne : S.Nonempty := ⟨_, J₀, hJ₀, rfl⟩
    have hS_fin : S.Finite := (Set.toFinite {J : Finset (Fin n) | colSubmatrixOp A J ≠ 0}).image _
    obtain ⟨J, hJ, hJeq⟩ := hS_ne.csInf_mem hS_fin
    rw [submatrixSmallestNonzeroSingularValue_def, dite_eq_left hex, ← hJeq]
    exact (ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff _).mpr hJ

/-- Vanishing criterion: `submatrixSmallestNonzeroSingularValue A = 0 ↔ A = 0`. -/
@[simp]
theorem submatrixSmallestNonzeroSingularValue_eq_zero_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    submatrixSmallestNonzeroSingularValue A = 0 ↔ A = 0 := by
  constructor
  · intro hzero
    by_contra hA
    exact (lt_irrefl 0) (hzero ▸ (submatrixSmallestNonzeroSingularValue_pos_iff A).mpr hA)
  · rintro rfl
    exact submatrixSmallestNonzeroSingularValue_zero m n

private def finsetUnivEquiv (n : ℕ) :
    (Finset.univ : Finset (Fin n)) ≃ Fin n where
  toFun j := j.1
  invFun j := ⟨j, Finset.mem_univ j⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma colSubmatrixOp_univ_comp_piLpCongrLeft {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    let V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset.univ : Finset (Fin n)) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finsetUnivEquiv n).symm
    (colSubmatrixOp A Finset.univ).comp (V : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Finset.univ : Finset (Fin n))) =
      (Matrix.toEuclideanLin A).toContinuousLinearMap := by
  intro V
  ext x i
  change colSubmatrixOp A Finset.univ (V x) i = (Matrix.toEuclideanLin A x) i
  rw [colSubmatrixOp_apply]
  have hrhs : (Matrix.toEuclideanLin A x) i = ∑ j : Fin n, A i j * x j := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hcoord : ∀ j : (Finset.univ : Finset (Fin n)), V x j = x j.1 := fun j ↦ by
    simp [V, finsetUnivEquiv, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  rw [hrhs, Finset.sum_congr rfl fun j _ ↦ by rw [hcoord j]]
  exact Finset.sum_coe_sort Finset.univ (fun j : Fin n ↦ A i j * x j)

/-- For every matrix `A`, `submatrixSmallestNonzeroSingularValue A` is bounded above by
`(Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue`. -/
theorem submatrixSmallestNonzeroSingularValue_le_singVal {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    submatrixSmallestNonzeroSingularValue A ≤
      (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue := by
  by_cases hA : A = 0
  · subst hA
    simp
  · let V : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset.univ : Finset (Fin n)) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finsetUnivEquiv n).symm
    have hcomp := colSubmatrixOp_univ_comp_piLpCongrLeft A
    have hlin_ne : (Matrix.toEuclideanLin A).toContinuousLinearMap ≠ 0 := by
      intro h0
      apply hA
      ext i j
      have hvec : (Matrix.toEuclideanLin A).toContinuousLinearMap
          (EuclideanSpace.single j 1) = 0 := by
        rw [h0, zero_apply]
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u i) hvec
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single,
        PiLp.single_apply] using hi
    have huniv_ne : colSubmatrixOp A Finset.univ ≠ 0 := by
      intro h0
      apply hlin_ne
      rw [← hcomp, h0, ContinuousLinearMap.zero_comp]
    have hle := submatrixSmallestNonzeroSingularValue_le A huniv_ne
    have hsing : ((colSubmatrixOp A Finset.univ).comp
        (V : EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Finset.univ : Finset (Fin n)))).smallestNonzeroSingularValue =
        (colSubmatrixOp A Finset.univ).smallestNonzeroSingularValue :=
      ContinuousLinearMap.smallestNonzeroSingularValue_comp_linearIsometryEquiv _ V
    rw [← hsing, hcomp] at hle
    exact hle

private lemma singVal_le_colSubmatrixOp_of_injective {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : Function.Injective (Matrix.toEuclideanLin A))
    {J : Finset (Fin n)} (hJ : colSubmatrixOp A J ≠ 0) :
    (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ≤
      (colSubmatrixOp A J).smallestNonzeroSingularValue := by
  classical
  obtain ⟨u, _, hu_norm, hu_eq⟩ :=
    ContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hJ
  let x : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j : Fin n ↦ if hj : j ∈ J then u ⟨j, hj⟩ else 0)
  have hx_norm_sq : ‖x‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hsplit : (∑ j : Fin n, x j ^ 2) = ∑ j ∈ J, x j ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
      simp [x, hj]
    change ∑ j : Fin n, x j ^ 2 = ∑ j : J, u j ^ 2
    rw [hsplit, ← Finset.sum_coe_sort J (fun j : Fin n ↦ x j ^ 2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [x, j.2]
  have hx_norm : ‖x‖ = 1 := by
    have hsq1 : ‖x‖ ^ 2 = 1 := by rw [hx_norm_sq, hu_norm, one_pow]
    simpa [Real.sqrt_sq (norm_nonneg x)] using congrArg Real.sqrt hsq1
  have hx_apply : (Matrix.toEuclideanLin A).toContinuousLinearMap x = colSubmatrixOp A J u := by
    ext i
    change (Matrix.toEuclideanLin A x) i = colSubmatrixOp A J u i
    have hlhs : (Matrix.toEuclideanLin A x) i = ∑ j : Fin n, A i j * x j := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hlhs, colSubmatrixOp_apply]
    have hsplit : (∑ j : Fin n, A i j * x j) = ∑ j ∈ J, A i j * x j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ ?_
      simp [x, hj]
    rw [hsplit, ← Finset.sum_coe_sort J (fun j : Fin n ↦ A i j * x j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [x, j.2]
  have hker : LinearMap.ker (Matrix.toEuclideanLin A).toContinuousLinearMap.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact hA
  have hx_mem : x ∈ (LinearMap.ker
      (Matrix.toEuclideanLin A).toContinuousLinearMap.toLinearMap)ᗮ := by
    rw [hker, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  have hcoerc :=
    ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal hx_mem
  rw [hx_norm, mul_one, hx_apply, hu_eq] at hcoerc
  exact hcoerc

/-- When `A` has full column rank (`Function.Injective (Matrix.toEuclideanLin A)`),
`(Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ≤
submatrixSmallestNonzeroSingularValue A`. -/
theorem singVal_le_submatrixSmallestNonzeroSingularValue_of_injective
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) :
    (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue ≤
      submatrixSmallestNonzeroSingularValue A := by
  by_cases hAz : A = 0
  · subst hAz
    simp
  · have hex : ∃ J : Finset (Fin n), colSubmatrixOp A J ≠ 0 :=
      (colSubmatrixOp_exists_ne_zero_iff A).mpr hAz
    rw [submatrixSmallestNonzeroSingularValue_def, dite_eq_left hex]
    obtain ⟨J₀, hJ₀⟩ := (colSubmatrixOp_exists_ne_zero_iff A).mpr hAz
    refine le_csInf ⟨_, J₀, hJ₀, rfl⟩ ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact singVal_le_colSubmatrixOp_of_injective hA hJ

/-- For every full-column-rank matrix `A`, `submatrixSmallestNonzeroSingularValue A` equals
`(Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue`. -/
theorem submatrixSmallestNonzeroSingularValue_eq_of_injective
    {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : Function.Injective (Matrix.toEuclideanLin A)) :
    submatrixSmallestNonzeroSingularValue A =
      (Matrix.toEuclideanLin A).toContinuousLinearMap.smallestNonzeroSingularValue :=
  le_antisymm (submatrixSmallestNonzeroSingularValue_le_singVal A)
    (singVal_le_submatrixSmallestNonzeroSingularValue_of_injective hA)

end SubmatrixSingularValue

/-! ### Smallest nonzero coordinate magnitude `|\hat{\mathbf{x}}|_{\min}` -/

section AbsMinNonzero

/-- Smallest nonzero absolute coordinate `|x|_min` of `x : EuclideanSpace ℝ (Fin n)`, returning `0`
when `x = 0`. -/
@[expose]
noncomputable def absMinNonzero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  @dite ℝ (x ≠ 0) (Classical.propDecidable _)
    (fun _ ↦ sInf ((fun j ↦ |x j|) '' {j : Fin n | x j ≠ 0}))
    (fun _ ↦ 0)

/-- Unfolding formula for `absMinNonzero`. -/
lemma absMinNonzero_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    absMinNonzero x =
      @dite ℝ (x ≠ 0) (Classical.propDecidable _)
        (fun _ ↦ sInf ((fun j ↦ |x j|) '' {j : Fin n | x j ≠ 0}))
        (fun _ ↦ 0) :=
  rfl

/-- Nonnegativity of `absMinNonzero`. -/
theorem absMinNonzero_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ absMinNonzero x := by
  rw [absMinNonzero_def]
  split_ifs with hx
  · have hex : ∃ j : Fin n, x j ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hx (PiLp.ext fun j ↦ hnone j)
    obtain ⟨j₀, hj₀⟩ := hex
    refine le_csInf ⟨_, j₀, hj₀, rfl⟩ ?_
    rintro _ ⟨j, _, rfl⟩
    exact abs_nonneg _
  · exact le_rfl

/-- `absMinNonzero` vanishes at `0`. -/
@[simp]
theorem absMinNonzero_zero (n : ℕ) : absMinNonzero (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  rw [absMinNonzero_def]
  exact dite_eq_right (not_not.mpr rfl)

/-- Every nonzero coordinate `x j ≠ 0` satisfies `absMinNonzero x ≤ |x j|`. -/
theorem absMinNonzero_le_abs {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {j : Fin n} (hj : x j ≠ 0) :
    absMinNonzero x ≤ |x j| := by
  have hx : x ≠ 0 := fun h0 ↦ hj (by simp [h0])
  rw [absMinNonzero_def, dite_eq_left hx]
  refine csInf_le ?_ ⟨j, hj, rfl⟩
  exact ⟨0, by rintro _ ⟨k, _, rfl⟩; exact abs_nonneg _⟩

/-- Positivity criterion: `0 < absMinNonzero x ↔ x ≠ 0`. -/
theorem absMinNonzero_pos_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 < absMinNonzero x ↔ x ≠ 0 := by
  constructor
  · intro hpos hx0
    subst hx0
    simp only [absMinNonzero_zero, lt_self_iff_false] at hpos
  · intro hx
    have hex : ∃ j : Fin n, x j ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hx (PiLp.ext fun j ↦ hnone j)
    obtain ⟨j₀, hj₀⟩ := hex
    let S : Set ℝ := (fun j ↦ |x j|) '' {j : Fin n | x j ≠ 0}
    have hS_ne : S.Nonempty := ⟨_, j₀, hj₀, rfl⟩
    have hS_fin : S.Finite := (Set.toFinite {j : Fin n | x j ≠ 0}).image _
    obtain ⟨j, hj, hjeq⟩ := hS_ne.csInf_mem hS_fin
    rw [absMinNonzero_def, dite_eq_left hx, ← hjeq]
    exact abs_pos.mpr hj

/-- Vanishing criterion: `absMinNonzero x = 0 ↔ x = 0`. -/
@[simp]
theorem absMinNonzero_eq_zero_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    absMinNonzero x = 0 ↔ x = 0 := by
  constructor
  · intro hzero
    by_contra hx
    exact (lt_irrefl 0) (hzero ▸ (absMinNonzero_pos_iff x).mpr hx)
  · rintro rfl
    exact absMinNonzero_zero n

end AbsMinNonzero

end Papers.arxiv_2101_04807

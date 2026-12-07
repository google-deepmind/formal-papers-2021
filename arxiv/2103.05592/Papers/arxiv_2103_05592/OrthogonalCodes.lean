module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Virgilio P. Sison, Charles R. Repizo,
   "One-Sided $k$-Orthogonal Matrices Over Finite Semi-Local Rings And Their Codes",
   arXiv:2103.05592 (v2), https://arxiv.org/abs/2103.05592. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2103_05592.CodingDefs

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Papers.arxiv_2103_05592.Transport

/-!
# Orthogonal, Antiorthogonal, Self-Orthogonal, and LCD Linear Codes over Commutative Rings

This module formalizes the coding-theoretic results of Sison and Repizo (`arXiv:2103.05592v2`)
under standard Lean axioms: the equivalence of left and right antiorthogonality over arbitrary
commutative rings, characterizations of self-dual and weakly self-dual leading-systematic codes,
characterization of weakly self-dual row-generated codes via row right self-orthogonal generator
matrices, the octacode $\mathcal{O}_8$ and its rate-$3/7$ row-deleted code over $\mathbb{Z}_4$
(with minimum Lee distance $6$ and minimum Hamming distance $4$), the $\mathbb{Z}_6$ examples,
the LCD criterion for leading-systematic codes, and the nonexistence of odd-order antiorthogonal
matrices over $\mathbb{Z}_3$ and $\mathbb{Z}_6$.

## Main declarations

* `Papers.arxiv_2103_05592.isLeftAntiorthogonal_iff_isRightAntiorthogonal`,
  `Papers.arxiv_2103_05592.isAntiorthogonal_iff_isLeftAntiorthogonal`,
  `Papers.arxiv_2103_05592.isAntiorthogonal_iff_isRightAntiorthogonal`,
  `Papers.arxiv_2103_05592.isAntiorthogonal_iff_isKOrthogonal_one_of_charTwo`: equivalence of
  one-sided and two-sided antiorthogonality over commutative rings and coincidence with
  orthogonality in characteristic $2$.
* `Papers.arxiv_2103_05592.isSelfOrthogonal_rowCode_iff`: a row-generated code `rowCode G` is
  weakly self-dual iff `G` is row right self-orthogonal (`G * Gᵀ = 0`).
* `Papers.arxiv_2103_05592.isSelfOrthogonal_leadingSystematicCode_iff`,
  `Papers.arxiv_2103_05592.isSelfDual_leadingSystematicCode_iff`,
  `Papers.arxiv_2103_05592.eq_of_isSelfDual_leadingSystematicCode`: criteria for
  `leadingSystematicCode A` to be weakly self-dual or self-dual, and equality of row and column
  dimensions `k = m` over nontrivial commutative rings when self-dual.
* `Papers.arxiv_2103_05592.IsRightRowAntiorthogonal.submatrix_row`,
  `Papers.arxiv_2103_05592.exists_isRightRowAntiorthogonal_not_submatrix_of_antiorthogonal`:
  preservation of right row-antiorthogonality under row deletion and non-extendability of general
  right row-antiorthogonal matrices to square antiorthogonal matrices.
* `Papers.arxiv_2103_05592.example_zmod6_selfDual_code`,
  `Papers.arxiv_2103_05592.isKOrthogonal_three_octacodeMatrix`,
  `Papers.arxiv_2103_05592.isSelfDual_octacode`,
  `Papers.arxiv_2103_05592.leeMinDist_octacode`,
  `Papers.arxiv_2103_05592.hammingMinDist_octacode`,
  `Papers.arxiv_2103_05592.deletedOctacodeMatrix`,
  `Papers.arxiv_2103_05592.deletedOctacode`,
  `Papers.arxiv_2103_05592.leeMinDist_deletedOctacode`,
  `Papers.arxiv_2103_05592.hammingMinDist_deletedOctacode`,
  `Papers.arxiv_2103_05592.example_zmod6_rightSelfOrthogonal`: concrete code constructions and
  exact minimum distances over $\mathbb{Z}_6$ and $\mathbb{Z}_4$.
* `Papers.arxiv_2103_05592.isLCD_leadingSystematicCode_of_isRightRowSelfOrthogonal`,
  `Papers.arxiv_2103_05592.not_exists_isAntiorthogonal_zmod_three_of_odd`,
  `Papers.arxiv_2103_05592.not_exists_isAntiorthogonal_zmod_six_of_odd`: LCD criterion and
  nonexistence of odd-order antiorthogonal matrices over $\mathbb{Z}_3$ and $\mathbb{Z}_6$.

## Source correspondence

* `main.tex` (`arXiv:2103.05592v2`), §2.3 (`main.tex:66-72`),
  §3.3 (`main.tex:329-376`, Propositions 3.27, 3.28, 3.31, 3.34, Examples 3.29–3.33), and §4
  (`main.tex:379-386`).

## Formalization Notes

None in the coding-theoretic sections formalized here; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05592

open Matrix

/-! ### 1. Equivalence of one-sided and two-sided antiorthogonality -/

section Antiorthogonal

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R}

/-- Over any commutative ring, a square matrix is left antiorthogonal (`Aᵀ * A = -1`) if and only
if it is right antiorthogonal (`A * Aᵀ = -1`), since `-Aᵀ` is a one-sided (hence two-sided)
inverse of `A`. -/
theorem isLeftAntiorthogonal_iff_isRightAntiorthogonal :
    IsLeftAntiorthogonal A ↔ IsRightAntiorthogonal A := by
  rw [isLeftAntiorthogonal_iff, isRightAntiorthogonal_iff]
  constructor
  · intro h
    have h1 : (-Aᵀ) * A = 1 := by rw [Matrix.neg_mul, h, neg_neg]
    have h2 : A * (-Aᵀ) = 1 := mul_eq_one_comm.mp h1
    rw [Matrix.mul_neg] at h2
    exact neg_eq_iff_eq_neg.mp h2
  · intro h
    have h1 : A * (-Aᵀ) = 1 := by rw [Matrix.mul_neg, h, neg_neg]
    have h2 : (-Aᵀ) * A = 1 := mul_eq_one_comm.mp h1
    rw [Matrix.neg_mul] at h2
    exact neg_eq_iff_eq_neg.mp h2

/-- A square matrix over a commutative ring is antiorthogonal if and only if it is left
antiorthogonal. -/
theorem isAntiorthogonal_iff_isLeftAntiorthogonal :
    IsAntiorthogonal A ↔ IsLeftAntiorthogonal A := by
  rw [isAntiorthogonal_iff, and_iff_left_of_imp isLeftAntiorthogonal_iff_isRightAntiorthogonal.mp]

/-- A square matrix over a commutative ring is antiorthogonal if and only if it is right
antiorthogonal. -/
theorem isAntiorthogonal_iff_isRightAntiorthogonal :
    IsAntiorthogonal A ↔ IsRightAntiorthogonal A := by
  rw [isAntiorthogonal_iff,
    and_iff_right_of_imp isLeftAntiorthogonal_iff_isRightAntiorthogonal.mpr]

/-- `IsAntiorthogonal A` is equivalent to `IsKOrthogonal (-1) A`. -/
theorem isAntiorthogonal_iff_isKOrthogonal_neg_one :
    IsAntiorthogonal A ↔ IsKOrthogonal (-1 : R) A := by
  rw [isAntiorthogonal_iff, isLeftAntiorthogonal_iff, isRightAntiorthogonal_iff,
    isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff, neg_one_smul]

/-- Over a commutative ring of characteristic `2`, a matrix is antiorthogonal if and only if it is
two-sided `1`-orthogonal. -/
theorem isAntiorthogonal_iff_isKOrthogonal_one_of_charTwo [CharP R 2] :
    IsAntiorthogonal A ↔ IsKOrthogonal (1 : R) A := by
  have hneg : (-1 : R) = 1 := by
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    linear_combination -h2
  rw [isAntiorthogonal_iff_isKOrthogonal_neg_one, hneg]

/-- Conversely, over a nonempty index type, if a matrix `A` is both antiorthogonal and
`1`-orthogonal, then `2 = 0` in `R`. -/
theorem two_eq_zero_of_isAntiorthogonal_and_isKOrthogonal_one [Nonempty ι]
    (hanti : IsAntiorthogonal A) (horth : IsKOrthogonal (1 : R) A) :
    (2 : R) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hL1 : Aᵀ * A = -1 := isLeftAntiorthogonal_iff.mp (isAntiorthogonal_iff.mp hanti).1
  have hL2 : Aᵀ * A = 1 := by
    simpa [isLeftKOrthogonal_iff] using (isKOrthogonal_iff.mp horth).1
  have heq : (-1 : Matrix ι ι R) = 1 := hL1.symm.trans hL2
  have hi : (-1 : R) = 1 := by simpa using congrFun (congrFun heq i) i
  linear_combination -hi

/-- The `2 × 2` matrix `!![2, 5; 1, 2]` over `ZMod 6` is antiorthogonal (`5 = -1` in `ZMod 6`). -/
theorem isAntiorthogonal_two_five_one_two :
    IsAntiorthogonal (!![2, 5; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
  rw [isAntiorthogonal_iff_isRightAntiorthogonal, isRightAntiorthogonal_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end Antiorthogonal

/-! ### 2. Row-generated codes and leading-systematic self-duality criteria -/

section CodeCriteria

variable {R : Type*} [CommRing R]

/-- A linear code generated by the rows of `G` over a commutative ring is weakly self-dual
(`IsSelfOrthogonal`) if and only if `G` is row right self-orthogonal (`G * Gᵀ = 0`). -/
theorem isSelfOrthogonal_rowCode_iff {ρ ι : Type*} [Fintype ρ] [Fintype ι]
    {G : Matrix ρ ι R} :
    (rowCode G).IsSelfOrthogonal ↔ IsRightRowSelfOrthogonal G := by
  rw [Submodule.isSelfOrthogonal_iff, isRightRowSelfOrthogonal_iff]
  constructor
  · intro h
    ext i j
    have hij := h (G.row i) (row_mem_rowCode G i) (G.row j) (row_mem_rowCode G j)
    simpa [Matrix.mul_apply, dotProduct] using hij
  · intro h x hx y hy
    obtain ⟨u, rfl⟩ := mem_rowCode_iff.mp hx
    obtain ⟨v, rfl⟩ := mem_rowCode_iff.mp hy
    calc (u ᵥ* G) ⬝ᵥ (v ᵥ* G)
        = u ⬝ᵥ (G *ᵥ (v ᵥ* G)) := (Matrix.dotProduct_mulVec u G (v ᵥ* G)).symm
      _ = u ⬝ᵥ (G *ᵥ (Gᵀ *ᵥ v)) := by rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ ((G * Gᵀ) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by simp [h]

/-- Deleting or reindexing rows of a row right self-orthogonal matrix preserves
`IsRightRowSelfOrthogonal`. -/
theorem IsRightRowSelfOrthogonal.submatrix_row {ρ ρ' ι : Type*} [Fintype ι]
    {G : Matrix ρ ι R} (hG : IsRightRowSelfOrthogonal G) (f : ρ' → ρ) :
    IsRightRowSelfOrthogonal (G.submatrix f id) := by
  rw [isRightRowSelfOrthogonal_iff] at hG ⊢
  calc G.submatrix f id * (G.submatrix f id)ᵀ
      = G.submatrix f id * Gᵀ.submatrix id f := by rw [Matrix.transpose_submatrix]
    _ = (G * Gᵀ).submatrix f f := Matrix.submatrix_mul G Gᵀ f id f Function.bijective_id
    _ = (0 : Matrix ρ ρ R).submatrix f f := by rw [hG]
    _ = 0 := rfl

/-- Gram matrix identity for a leading-systematic generator matrix `[I_k : A]`:
`[I_k : A] * [I_k : A]ᵀ = I_k + A * Aᵀ`. -/
theorem leadingSystematicMatrix_mul_transpose {k m : ℕ} (A : Matrix (Fin k) (Fin m) R) :
    leadingSystematicMatrix A * (leadingSystematicMatrix A)ᵀ = 1 + A * Aᵀ := by
  rw [leadingSystematicMatrix_def, Matrix.transpose_fromCols, Matrix.transpose_one,
    Matrix.fromCols_mul_fromRows, Matrix.one_mul]

/-- A leading-systematic linear code over a commutative ring is weakly self-dual
(`IsSelfOrthogonal`) if and only if `A` is right row-antiorthogonal (`A * Aᵀ = -1`). -/
theorem isSelfOrthogonal_leadingSystematicCode_iff {k m : ℕ}
    {A : Matrix (Fin k) (Fin m) R} :
    (leadingSystematicCode A).IsSelfOrthogonal ↔ IsRightRowAntiorthogonal A := by
  rw [leadingSystematicCode_def, isSelfOrthogonal_rowCode_iff, isRightRowSelfOrthogonal_iff,
    leadingSystematicMatrix_mul_transpose, isRightRowAntiorthogonal_iff, add_eq_zero_iff_eq_neg']

/-- Explicit characterization of the Euclidean dual of `leadingSystematicCode A`: a word `y` lies
in `(leadingSystematicCode A).euclideanDual` if and only if
`y ∘ Sum.inl = -(A *ᵥ (y ∘ Sum.inr))`. -/
theorem mem_euclideanDual_leadingSystematicCode_iff {k m : ℕ}
    {A : Matrix (Fin k) (Fin m) R} {y : Fin k ⊕ Fin m → R} :
    y ∈ (leadingSystematicCode A).euclideanDual ↔
      y ∘ Sum.inl = -(A *ᵥ (y ∘ Sum.inr)) := by
  rw [Submodule.mem_euclideanDual]
  have hdot : ∀ u : Fin k → R,
      Sum.elim u (u ᵥ* A) ⬝ᵥ y = u ⬝ᵥ (y ∘ Sum.inl + A *ᵥ (y ∘ Sum.inr)) := by
    intro u
    calc Sum.elim u (u ᵥ* A) ⬝ᵥ y
        = (∑ i : Fin k, u i * y (Sum.inl i)) + ∑ j : Fin m, (u ᵥ* A) j * y (Sum.inr j) := by
          simp [dotProduct, Fintype.sum_sum_type]
      _ = u ⬝ᵥ (y ∘ Sum.inl) + (u ᵥ* A) ⬝ᵥ (y ∘ Sum.inr) := rfl
      _ = u ⬝ᵥ (y ∘ Sum.inl) + u ⬝ᵥ (A *ᵥ (y ∘ Sum.inr)) := by
          rw [← Matrix.dotProduct_mulVec]
      _ = u ⬝ᵥ (y ∘ Sum.inl + A *ᵥ (y ∘ Sum.inr)) := (dotProduct_add _ _ _).symm
  constructor
  · intro hy
    ext i
    have hi := hy (Sum.elim (Pi.single i 1) ((Pi.single i 1) ᵥ* A))
      (mem_leadingSystematicCode_iff.mpr ⟨Pi.single i 1, rfl⟩)
    rw [hdot, single_dotProduct, one_mul, Pi.add_apply] at hi
    exact eq_neg_of_add_eq_zero_left hi
  · intro hy x hx
    obtain ⟨u, rfl⟩ := mem_leadingSystematicCode_iff.mp hx
    rw [hdot, hy, neg_add_cancel, dotProduct_zero]

/-- For a square matrix `A : Matrix (Fin k) (Fin k) R` over a commutative ring, the
leading-systematic linear code generated by `[I_k : A]` is self-dual if and only if `A` is
antiorthogonal. -/
theorem isSelfDual_leadingSystematicCode_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) R} :
    (leadingSystematicCode A).IsSelfDual ↔ IsAntiorthogonal A := by
  constructor
  · intro h
    exact isAntiorthogonal_iff_isRightAntiorthogonal.mpr
      (isRightRowAntiorthogonal_square_iff.mp
        (isSelfOrthogonal_leadingSystematicCode_iff.mp h.isSelfOrthogonal))
  · intro hA
    rw [Submodule.isSelfDual_iff]
    refine le_antisymm ?_ ?_
    · exact (isSelfOrthogonal_leadingSystematicCode_iff.mpr
        (isRightRowAntiorthogonal_square_iff.mpr
          (isAntiorthogonal_iff_isRightAntiorthogonal.mp hA))).le_euclideanDual
    · intro y hy
      rw [mem_euclideanDual_leadingSystematicCode_iff] at hy
      rw [mem_leadingSystematicCode_iff]
      refine ⟨y ∘ Sum.inl, ?_⟩
      have hL : Aᵀ * A = -1 :=
        isLeftAntiorthogonal_iff.mp (isAntiorthogonal_iff_isLeftAntiorthogonal.mp hA)
      have hinr : (y ∘ Sum.inl) ᵥ* A = y ∘ Sum.inr := by
        calc (y ∘ Sum.inl) ᵥ* A
            = Aᵀ *ᵥ (-(A *ᵥ (y ∘ Sum.inr))) := by rw [hy, ← Matrix.mulVec_transpose]
          _ = -((Aᵀ * A) *ᵥ (y ∘ Sum.inr)) := by rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
          _ = y ∘ Sum.inr := by rw [hL, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
      rw [hinr]
      exact Sum.elim_comp_inl_inr y

/-- Over a nontrivial commutative ring `R`, if `leadingSystematicCode A` is self-dual for
`A : Matrix (Fin k) (Fin m) R`, then `k = m` (so the ambient code length is `2 * k`). -/
theorem eq_of_isSelfDual_leadingSystematicCode [Nontrivial R] {k m : ℕ}
    {A : Matrix (Fin k) (Fin m) R} (h : (leadingSystematicCode A).IsSelfDual) :
    k = m := by
  have hR : A * Aᵀ = -1 :=
    isRightRowAntiorthogonal_iff.mp
      (isSelfOrthogonal_leadingSystematicCode_iff.mp h.isSelfOrthogonal)
  have hlin : Nonempty ((Fin k → R) ≃ₗ[R] (Fin m → R)) := by
    refine ⟨{
      toFun := A.vecMulLinear
      map_add' := map_add A.vecMulLinear
      map_smul' := map_smul A.vecMulLinear
      invFun := fun v ↦ -(A *ᵥ v)
      left_inv := fun u ↦ by
        change -(A *ᵥ (u ᵥ* A)) = u
        rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hR, Matrix.neg_mulVec,
          Matrix.one_mulVec, neg_neg]
      right_inv := fun v ↦ by
        have hmem : Sum.elim (-(A *ᵥ v)) v ∈ (leadingSystematicCode A).euclideanDual := by
          rw [mem_euclideanDual_leadingSystematicCode_iff]
          simp
        rw [h.euclideanDual_eq, mem_leadingSystematicCode_iff] at hmem
        obtain ⟨u, hu⟩ := hmem
        have hu1 : u = -(A *ᵥ v) := by
          ext i
          simpa using congrFun hu (Sum.inl i)
        have hu2 : u ᵥ* A = v := by
          ext j
          simpa using congrFun hu (Sum.inr j)
        change (-(A *ᵥ v)) ᵥ* A = v
        rw [← hu1]
        exact hu2 }⟩
  exact eq_of_fin_equiv R hlin.some

end CodeCriteria

/-! ### 3. Row deletion and non-extendability of right row-antiorthogonal matrices -/

section RowDeletion

/-- Deleting rows of a right row-antiorthogonal matrix along an injective row-selection map
`f : ρ' → ρ` produces a right row-antiorthogonal matrix. -/
theorem IsRightRowAntiorthogonal.submatrix_row {R ρ ρ' ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ρ] [DecidableEq ρ'] {A : Matrix ρ ι R}
    (hA : IsRightRowAntiorthogonal A) {f : ρ' → ρ} (hf : Function.Injective f) :
    IsRightRowAntiorthogonal (A.submatrix f id) := by
  rw [isRightRowAntiorthogonal_iff] at hA ⊢
  calc A.submatrix f id * (A.submatrix f id)ᵀ
      = A.submatrix f id * Aᵀ.submatrix id f := by rw [Matrix.transpose_submatrix]
    _ = (A * Aᵀ).submatrix f f := Matrix.submatrix_mul A Aᵀ f id f Function.bijective_id
    _ = (-1 : Matrix ρ ρ R).submatrix f f := by rw [hA]
    _ = -1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
        · have hfij : f i ≠ f j := fun h ↦ hij (hf h)
          simp [hij, hfij]

/-- Not every right row-antiorthogonal matrix arises by deleting rows of a square antiorthogonal
matrix: over `ZMod 3`, `!![1, 1, 0]` is right row-antiorthogonal, yet cannot appear as a row of
any `3 × 3` antiorthogonal matrix over `ZMod 3`. -/
theorem exists_isRightRowAntiorthogonal_not_submatrix_of_antiorthogonal :
    ∃ A : Matrix (Fin 1) (Fin 3) (ZMod 3),
      IsRightRowAntiorthogonal A ∧
      ¬ ∃ (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (f : Fin 1 → Fin 3),
          IsAntiorthogonal M ∧ M.submatrix f id = A := by
  refine ⟨!![1, 1, 0], ?_, ?_⟩
  · rw [isRightRowAntiorthogonal_iff]
    ext i j
    fin_cases i; fin_cases j; decide
  · rintro ⟨M, _, hM, -⟩
    have hL : IsLeftKOrthogonal (-1 : ZMod 3) M := by
      rw [isLeftKOrthogonal_iff, neg_one_smul]
      exact isLeftAntiorthogonal_iff.mp (isAntiorthogonal_iff.mp hM).1
    have hdet := det_sq_eq_pow_of_isLeftKOrthogonal hL
    rw [Fintype.card_fin] at hdet
    revert hdet
    generalize M.det = d
    fin_cases d <;> decide

/-- Even when ambient square antiorthogonal matrices exist (`1 : Matrix (Fin 3) (Fin 3) (ZMod 2)`),
a right row-antiorthogonal matrix (`!![1, 1, 1]` over `ZMod 2`) need not extend to a square
antiorthogonal matrix. -/
theorem exists_isRightRowAntiorthogonal_not_submatrix_of_antiorthogonal_zmod_two :
    (∃ M : Matrix (Fin 3) (Fin 3) (ZMod 2), IsAntiorthogonal M) ∧
    ∃ A : Matrix (Fin 1) (Fin 3) (ZMod 2),
      IsRightRowAntiorthogonal A ∧
      ¬ ∃ (M : Matrix (Fin 3) (Fin 3) (ZMod 2)) (f : Fin 1 → Fin 3),
          IsAntiorthogonal M ∧ M.submatrix f id = A := by
  refine ⟨⟨1, ?_⟩, !![1, 1, 1], ?_, ?_⟩
  · rw [isAntiorthogonal_iff_isRightAntiorthogonal, isRightAntiorthogonal_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rw [isRightRowAntiorthogonal_iff]
    ext i j
    fin_cases i; fin_cases j; decide
  · rintro ⟨M, f, hM, hsub⟩
    have hR : M * Mᵀ = -1 := isRightAntiorthogonal_iff.mp (isAntiorthogonal_iff.mp hM).2
    have hrow : ∀ j : Fin 3, M (f 0) j = 1 := fun j ↦ by
      have hj := congrFun (congrFun hsub 0) j
      fin_cases j <;> simpa using hj
    obtain ⟨r, hr⟩ : ∃ r : Fin 3, r ≠ f 0 := by
      generalize f 0 = i0
      fin_cases i0
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    have horth : M r 0 + M r 1 + M r 2 = 0 := by
      have h0 := congrFun (congrFun hR r) (f 0)
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hrow, hr, add_assoc] using h0
    have hnorm : M r 0 * M r 0 + M r 1 * M r 1 + M r 2 * M r 2 = 1 := by
      have h1 := congrFun (congrFun hR r) r
      simpa [Matrix.mul_apply, Fin.sum_univ_three, add_assoc] using h1
    revert horth hnorm
    generalize M r 0 = a
    generalize M r 1 = b
    generalize M r 2 = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

end RowDeletion

/-! ### 4. Concrete codes over `ZMod 6` and `ZMod 4` (octacode and rate-`3/7` code) -/

section ConcreteExamples

/-- The `2 × 2` matrix `!![4, 5; 1, 4]` over `ZMod 6` is two-sided `5`-orthogonal (antiorthogonal)
and generates a self-dual leading-systematic code of length `4`. -/
theorem example_zmod6_selfDual_code :
    IsKOrthogonal (5 : ZMod 6) (!![4, 5; 1, 4] : Matrix (Fin 2) (Fin 2) (ZMod 6)) ∧
    IsAntiorthogonal (!![4, 5; 1, 4] : Matrix (Fin 2) (Fin 2) (ZMod 6)) ∧
    (leadingSystematicCode (!![4, 5; 1, 4] : Matrix (Fin 2) (Fin 2) (ZMod 6))).IsSelfDual := by
  have h5 : IsKOrthogonal (5 : ZMod 6) (!![4, 5; 1, 4] : Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
    rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff]
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)
  have hanti : IsAntiorthogonal (!![4, 5; 1, 4] : Matrix (Fin 2) (Fin 2) (ZMod 6)) := by
    rw [isAntiorthogonal_iff_isKOrthogonal_neg_one]
    exact h5
  exact ⟨h5, hanti, isSelfDual_leadingSystematicCode_iff.mpr hanti⟩

/-- The `4 × 4` matrix `octacodeMatrix` over `ZMod 4` is two-sided `3`-orthogonal. -/
theorem isKOrthogonal_three_octacodeMatrix :
    IsKOrthogonal (3 : ZMod 4) octacodeMatrix := by
  rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff]
  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- `octacodeMatrix` is antiorthogonal over `ZMod 4`. -/
theorem isAntiorthogonal_octacodeMatrix :
    IsAntiorthogonal octacodeMatrix := by
  rw [isAntiorthogonal_iff_isKOrthogonal_neg_one]
  exact isKOrthogonal_three_octacodeMatrix

/-- The rate-`4/8` octacode over `ZMod 4` is self-dual. -/
theorem isSelfDual_octacode : octacode.IsSelfDual := by
  rw [octacode_def, isSelfDual_leadingSystematicCode_iff]
  exact isAntiorthogonal_octacodeMatrix

private lemma leeMinDist_coe_submodule {ι : Type*} [Fintype ι]
    (C : Submodule (ZMod 4) (ι → ZMod 4)) :
    leeMinDist (C : Set (ι → ZMod 4)) = sInf {d | ∃ z ∈ C, z ≠ 0 ∧ leeNorm z = d} := by
  rw [leeMinDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    refine ⟨x - y, C.sub_mem hx hy, sub_ne_zero.mpr hxy, ?_⟩
    rw [← leeDist_def]
  · rintro ⟨z, hz, hz0, rfl⟩
    refine ⟨z, hz, 0, C.zero_mem, hz0, ?_⟩
    rw [leeDist_def, sub_zero]

private lemma vecMul_octacodeMatrix_coords (u : Fin 4 → ZMod 4) :
    (u ᵥ* octacodeMatrix) 0 = 3 * u 0 + u 1 + 3 * u 2 + 2 * u 3 ∧
    (u ᵥ* octacodeMatrix) 1 = u 0 + 2 * u 1 + 3 * u 2 + 3 * u 3 ∧
    (u ᵥ* octacodeMatrix) 2 = 2 * u 0 + 3 * u 1 + 3 * u 2 + u 3 ∧
    (u ᵥ* octacodeMatrix) 3 = u 0 + u 1 + 2 * u 2 + u 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [vecMul, dotProduct, Fin.sum_univ_four, Fin.isValue]
    have h0 : octacodeMatrix 0 0 = 3 := by decide
    have h1 : octacodeMatrix 1 0 = 1 := by decide
    have h2 : octacodeMatrix 2 0 = 3 := by decide
    have h3 : octacodeMatrix 3 0 = 2 := by decide
    rw [h0, h1, h2, h3]
    ring
  · simp only [vecMul, dotProduct, Fin.sum_univ_four, Fin.isValue]
    have h0 : octacodeMatrix 0 1 = 1 := by decide
    have h1 : octacodeMatrix 1 1 = 2 := by decide
    have h2 : octacodeMatrix 2 1 = 3 := by decide
    have h3 : octacodeMatrix 3 1 = 3 := by decide
    rw [h0, h1, h2, h3]
    ring
  · simp only [vecMul, dotProduct, Fin.sum_univ_four, Fin.isValue]
    have h0 : octacodeMatrix 0 2 = 2 := by decide
    have h1 : octacodeMatrix 1 2 = 3 := by decide
    have h2 : octacodeMatrix 2 2 = 3 := by decide
    have h3 : octacodeMatrix 3 2 = 1 := by decide
    rw [h0, h1, h2, h3]
    ring
  · simp only [vecMul, dotProduct, Fin.sum_univ_four, Fin.isValue]
    have h0 : octacodeMatrix 0 3 = 1 := by decide
    have h1 : octacodeMatrix 1 3 = 1 := by decide
    have h2 : octacodeMatrix 2 3 = 2 := by decide
    have h3 : octacodeMatrix 3 3 = 1 := by decide
    rw [h0, h1, h2, h3]
    ring

private def octacodeLeeFormula (a b c d : ZMod 4) : ℕ :=
  leeWeightZMod4 a + leeWeightZMod4 b + leeWeightZMod4 c + leeWeightZMod4 d +
    (leeWeightZMod4 (3 * a + b + 3 * c + 2 * d) +
      leeWeightZMod4 (a + 2 * b + 3 * c + 3 * d) +
      leeWeightZMod4 (2 * a + 3 * b + 3 * c + d) +
      leeWeightZMod4 (a + b + 2 * c + d))

private lemma leeNorm_octacode_codeword (u : Fin 4 → ZMod 4) :
    leeNorm (Sum.elim u (u ᵥ* octacodeMatrix)) =
      octacodeLeeFormula (u 0) (u 1) (u 2) (u 3) := by
  obtain ⟨hv0, hv1, hv2, hv3⟩ := vecMul_octacodeMatrix_coords u
  rw [leeNorm_def, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Sum.elim_inl, Sum.elim_inr, hv0, hv1, hv2, hv3, octacodeLeeFormula, add_assoc]

private lemma six_le_octacodeLeeFormula :
    ∀ a b c d : ZMod 4, (a, b, c, d) ≠ (0, 0, 0, 0) → 6 ≤ octacodeLeeFormula a b c d := by
  decide

private def zmod4Bit (x : ZMod 4) : ℕ :=
  if x = 0 then 0 else 1

private def octacodeHammingFormula (a b c d : ZMod 4) : ℕ :=
  zmod4Bit a + zmod4Bit b + zmod4Bit c + zmod4Bit d +
    (zmod4Bit (3 * a + b + 3 * c + 2 * d) +
      zmod4Bit (a + 2 * b + 3 * c + 3 * d) +
      zmod4Bit (2 * a + 3 * b + 3 * c + d) +
      zmod4Bit (a + b + 2 * c + d))

private lemma hammingNorm_eq_sum_zmod4Bit {ι : Type*} [Fintype ι] (x : ι → ZMod 4) :
    hammingNorm x = ∑ i : ι, zmod4Bit (x i) := by
  rw [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : x i = 0 <;> simp [zmod4Bit, hi]

private lemma hammingNorm_octacode_codeword (u : Fin 4 → ZMod 4) :
    hammingNorm (Sum.elim u (u ᵥ* octacodeMatrix)) =
      octacodeHammingFormula (u 0) (u 1) (u 2) (u 3) := by
  obtain ⟨hv0, hv1, hv2, hv3⟩ := vecMul_octacodeMatrix_coords u
  rw [hammingNorm_eq_sum_zmod4Bit, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [Sum.elim_inl, Sum.elim_inr, hv0, hv1, hv2, hv3, octacodeHammingFormula, add_assoc]

private lemma four_le_octacodeHammingFormula :
    ∀ a b c d : ZMod 4, (a, b, c, d) ≠ (0, 0, 0, 0) → 4 ≤ octacodeHammingFormula a b c d := by
  decide

/-- The minimum Lee distance of the octacode over `ZMod 4` is `6`. -/
theorem leeMinDist_octacode :
    leeMinDist (octacode : Set (Fin 4 ⊕ Fin 4 → ZMod 4)) = 6 := by
  rw [leeMinDist_coe_submodule]
  have hwit : 6 ∈ {d | ∃ z ∈ octacode, z ≠ 0 ∧ leeNorm z = d} := by
    let u₀ : Fin 4 → ZMod 4 := ![1, 0, 0, 0]
    refine ⟨Sum.elim u₀ (u₀ ᵥ* octacodeMatrix), ?_, ?_, ?_⟩
    · rw [octacode_def, mem_leadingSystematicCode_iff]
      exact ⟨u₀, rfl⟩
    · intro h0
      have : (1 : ZMod 4) = 0 := by simpa [u₀] using congrFun h0 (Sum.inl 0)
      revert this
      decide
    · rw [leeNorm_octacode_codeword]
      decide
  refine le_antisymm (Nat.sInf_le hwit) (le_csInf ⟨6, hwit⟩ ?_)
  rintro d ⟨z, hz, hz0, rfl⟩
  rw [octacode_def, mem_leadingSystematicCode_iff] at hz
  obtain ⟨u, rfl⟩ := hz
  rw [leeNorm_octacode_codeword]
  refine six_le_octacodeLeeFormula (u 0) (u 1) (u 2) (u 3) ?_
  intro htuple
  apply hz0
  have hu : u = 0 := by
    ext i
    fin_cases i <;> simp_all
  simp [hu]

/-- The minimum Hamming distance of the octacode over `ZMod 4` is `4`. -/
theorem hammingMinDist_octacode :
    (octacode : Set (Fin 4 ⊕ Fin 4 → ZMod 4)).hammingMinDist = 4 := by
  change (octacode.toAddSubgroup : Set (Fin 4 ⊕ Fin 4 → ZMod 4)).hammingMinDist = 4
  rw [Set.hammingMinDist_eq_sInf_hammingNorm]
  have hwit : 4 ∈ {d | ∃ z ∈ octacode.toAddSubgroup, z ≠ 0 ∧ hammingNorm z = d} := by
    let u₁ : Fin 4 → ZMod 4 := ![2, 0, 0, 0]
    refine ⟨Sum.elim u₁ (u₁ ᵥ* octacodeMatrix), ?_, ?_, ?_⟩
    · change Sum.elim u₁ (u₁ ᵥ* octacodeMatrix) ∈ octacode
      rw [octacode_def, mem_leadingSystematicCode_iff]
      exact ⟨u₁, rfl⟩
    · intro h0
      have : (2 : ZMod 4) = 0 := by simpa [u₁] using congrFun h0 (Sum.inl 0)
      revert this
      decide
    · rw [hammingNorm_octacode_codeword]
      decide
  refine le_antisymm (Nat.sInf_le hwit) (le_csInf ⟨4, hwit⟩ ?_)
  rintro d ⟨z, hz, hz0, rfl⟩
  change z ∈ octacode at hz
  rw [octacode_def, mem_leadingSystematicCode_iff] at hz
  obtain ⟨u, rfl⟩ := hz
  rw [hammingNorm_octacode_codeword]
  refine four_le_octacodeHammingFormula (u 0) (u 1) (u 2) (u 3) ?_
  intro htuple
  apply hz0
  have hu : u = 0 := by
    ext i
    fin_cases i <;> simp_all
  simp [hu]

/-- The `3 × 4` matrix obtained by deleting the fourth row of `octacodeMatrix`. -/
def deletedOctacodeMatrix : Matrix (Fin 3) (Fin 4) (ZMod 4) :=
  octacodeMatrix.submatrix Fin.castSucc id

theorem deletedOctacodeMatrix_def :
    deletedOctacodeMatrix = octacodeMatrix.submatrix Fin.castSucc id := by
  simp [deletedOctacodeMatrix]

@[simp]
theorem deletedOctacodeMatrix_apply (i : Fin 3) (j : Fin 4) :
    deletedOctacodeMatrix i j = octacodeMatrix i.castSucc j := by
  simp [deletedOctacodeMatrix]

/-- Explicit `3 × 4` matrix presentation of `deletedOctacodeMatrix`. -/
theorem deletedOctacodeMatrix_eq :
    deletedOctacodeMatrix = !![3, 1, 2, 1; 1, 2, 3, 1; 3, 3, 3, 2] := by
  ext i j
  rw [deletedOctacodeMatrix_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- The rate-`3/7` leading-systematic code over `ZMod 4` generated by `[I₃ : B]` where `B` is
`deletedOctacodeMatrix`. -/
def deletedOctacode : TauCeti.LinearCode (ZMod 4) (Fin 3 ⊕ Fin 4) :=
  leadingSystematicCode deletedOctacodeMatrix

theorem deletedOctacode_def :
    deletedOctacode = leadingSystematicCode deletedOctacodeMatrix := by
  simp [deletedOctacode]

/-- `deletedOctacodeMatrix` is right row-antiorthogonal over `ZMod 4`. -/
theorem isRightRowAntiorthogonal_deletedOctacodeMatrix :
    IsRightRowAntiorthogonal deletedOctacodeMatrix := by
  rw [deletedOctacodeMatrix_def]
  have hsq : IsRightRowAntiorthogonal octacodeMatrix :=
    isRightRowAntiorthogonal_square_iff.mpr
      (isAntiorthogonal_iff_isRightAntiorthogonal.mp isAntiorthogonal_octacodeMatrix)
  exact hsq.submatrix_row (Fin.castSucc_injective 3)

/-- The rate-`3/7` code `deletedOctacode` over `ZMod 4` is weakly self-dual (`IsSelfOrthogonal`). -/
theorem isSelfOrthogonal_deletedOctacode : deletedOctacode.IsSelfOrthogonal := by
  rw [deletedOctacode_def, isSelfOrthogonal_leadingSystematicCode_iff]
  exact isRightRowAntiorthogonal_deletedOctacodeMatrix

private lemma vecMul_deletedOctacodeMatrix_eq_pad (u : Fin 3 → ZMod 4) :
    u ᵥ* deletedOctacodeMatrix = ![u 0, u 1, u 2, 0] ᵥ* octacodeMatrix := by
  ext j
  simp [vecMul, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]

private lemma leeNorm_deletedOctacode_codeword (u : Fin 3 → ZMod 4) :
    leeNorm (Sum.elim u (u ᵥ* deletedOctacodeMatrix)) =
      octacodeLeeFormula (u 0) (u 1) (u 2) 0 := by
  have heq : leeNorm (Sum.elim u (u ᵥ* deletedOctacodeMatrix)) =
      leeNorm (Sum.elim ![u 0, u 1, u 2, 0] (![u 0, u 1, u 2, 0] ᵥ* octacodeMatrix)) := by
    rw [vecMul_deletedOctacodeMatrix_eq_pad, leeNorm_def, leeNorm_def,
      Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg (· + _) ?_
    simp [Fin.sum_univ_three, Fin.sum_univ_four]
  rw [heq, leeNorm_octacode_codeword]
  rfl

private lemma hammingNorm_deletedOctacode_codeword (u : Fin 3 → ZMod 4) :
    hammingNorm (Sum.elim u (u ᵥ* deletedOctacodeMatrix)) =
      octacodeHammingFormula (u 0) (u 1) (u 2) 0 := by
  have heq : hammingNorm (Sum.elim u (u ᵥ* deletedOctacodeMatrix)) =
      hammingNorm (Sum.elim ![u 0, u 1, u 2, 0] (![u 0, u 1, u 2, 0] ᵥ* octacodeMatrix)) := by
    rw [vecMul_deletedOctacodeMatrix_eq_pad, hammingNorm_eq_sum_zmod4Bit,
      hammingNorm_eq_sum_zmod4Bit, Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg (· + _) ?_
    have hbit0 : zmod4Bit 0 = 0 := rfl
    simp [Fin.sum_univ_three, Fin.sum_univ_four, hbit0]
  rw [heq, hammingNorm_octacode_codeword]
  rfl

/-- The minimum Lee distance of `deletedOctacode` over `ZMod 4` is `6`. -/
theorem leeMinDist_deletedOctacode :
    leeMinDist (deletedOctacode : Set (Fin 3 ⊕ Fin 4 → ZMod 4)) = 6 := by
  rw [leeMinDist_coe_submodule]
  have hwit : 6 ∈ {d | ∃ z ∈ deletedOctacode, z ≠ 0 ∧ leeNorm z = d} := by
    let u₀ : Fin 3 → ZMod 4 := ![1, 0, 0]
    refine ⟨Sum.elim u₀ (u₀ ᵥ* deletedOctacodeMatrix), ?_, ?_, ?_⟩
    · rw [deletedOctacode_def, mem_leadingSystematicCode_iff]
      exact ⟨u₀, rfl⟩
    · intro h0
      have : (1 : ZMod 4) = 0 := by simpa [u₀] using congrFun h0 (Sum.inl 0)
      revert this
      decide
    · rw [leeNorm_deletedOctacode_codeword]
      decide
  refine le_antisymm (Nat.sInf_le hwit) (le_csInf ⟨6, hwit⟩ ?_)
  rintro d ⟨z, hz, hz0, rfl⟩
  rw [deletedOctacode_def, mem_leadingSystematicCode_iff] at hz
  obtain ⟨u, rfl⟩ := hz
  rw [leeNorm_deletedOctacode_codeword]
  refine six_le_octacodeLeeFormula (u 0) (u 1) (u 2) 0 ?_
  intro htuple
  apply hz0
  have hu : u = 0 := by
    ext i
    fin_cases i <;> simp_all
  simp [hu]

/-- The minimum Hamming distance of `deletedOctacode` over `ZMod 4` is `4`. -/
theorem hammingMinDist_deletedOctacode :
    (deletedOctacode : Set (Fin 3 ⊕ Fin 4 → ZMod 4)).hammingMinDist = 4 := by
  change (deletedOctacode.toAddSubgroup : Set (Fin 3 ⊕ Fin 4 → ZMod 4)).hammingMinDist = 4
  rw [Set.hammingMinDist_eq_sInf_hammingNorm]
  have hwit : 4 ∈ {d | ∃ z ∈ deletedOctacode.toAddSubgroup, z ≠ 0 ∧ hammingNorm z = d} := by
    let u₁ : Fin 3 → ZMod 4 := ![2, 0, 0]
    refine ⟨Sum.elim u₁ (u₁ ᵥ* deletedOctacodeMatrix), ?_, ?_, ?_⟩
    · change Sum.elim u₁ (u₁ ᵥ* deletedOctacodeMatrix) ∈ deletedOctacode
      rw [deletedOctacode_def, mem_leadingSystematicCode_iff]
      exact ⟨u₁, rfl⟩
    · intro h0
      have : (2 : ZMod 4) = 0 := by simpa [u₁] using congrFun h0 (Sum.inl 0)
      revert this
      decide
    · rw [hammingNorm_deletedOctacode_codeword]
      decide
  refine le_antisymm (Nat.sInf_le hwit) (le_csInf ⟨4, hwit⟩ ?_)
  rintro d ⟨z, hz, hz0, rfl⟩
  change z ∈ deletedOctacode at hz
  rw [deletedOctacode_def, mem_leadingSystematicCode_iff] at hz
  obtain ⟨u, rfl⟩ := hz
  rw [hammingNorm_deletedOctacode_codeword]
  refine four_le_octacodeHammingFormula (u 0) (u 1) (u 2) 0 ?_
  intro htuple
  apply hz0
  have hu : u = 0 := by
    ext i
    fin_cases i <;> simp_all
  simp [hu]

/-- Over `ZMod 6`, `A = !![0, 3, 3; 4, 2, 4; 2, 1, 5]` is right self-orthogonal (`A * Aᵀ = 0`)
but not left self-orthogonal (`Aᵀ * A ≠ 0`), and deleting its third row yields
`G = !![0, 3, 3; 4, 2, 4]` which is row right self-orthogonal and generates a weakly self-dual
code over `ZMod 6`. -/
theorem example_zmod6_rightSelfOrthogonal :
    let A : Matrix (Fin 3) (Fin 3) (ZMod 6) := !![0, 3, 3; 4, 2, 4; 2, 1, 5]
    let G : Matrix (Fin 2) (Fin 3) (ZMod 6) := !![0, 3, 3; 4, 2, 4]
    IsRightSelfOrthogonal A ∧
      ¬ IsLeftSelfOrthogonal A ∧
      A.submatrix Fin.castSucc id = G ∧
      IsRightRowSelfOrthogonal G ∧
      (rowCode G).IsSelfOrthogonal := by
  dsimp only
  have hR : IsRightSelfOrthogonal
      (!![0, 3, 3; 4, 2, 4; 2, 1, 5] : Matrix (Fin 3) (Fin 3) (ZMod 6)) := by
    rw [isRightSelfOrthogonal_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hnotL : ¬ IsLeftSelfOrthogonal
      (!![0, 3, 3; 4, 2, 4; 2, 1, 5] : Matrix (Fin 3) (Fin 3) (ZMod 6)) := by
    rw [isLeftSelfOrthogonal_iff]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    revert h00
    decide
  have hsub : (!![0, 3, 3; 4, 2, 4; 2, 1, 5] : Matrix (Fin 3) (Fin 3) (ZMod 6)).submatrix
      Fin.castSucc id = !![0, 3, 3; 4, 2, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hG : IsRightRowSelfOrthogonal
      (!![0, 3, 3; 4, 2, 4] : Matrix (Fin 2) (Fin 3) (ZMod 6)) := by
    rw [← hsub]
    exact (isRightRowSelfOrthogonal_square_iff.mpr hR).submatrix_row Fin.castSucc
  exact ⟨hR, hnotL, hsub, hG, isSelfOrthogonal_rowCode_iff.mpr hG⟩

end ConcreteExamples

/-! ### 5. LCD criterion and odd-order antiorthogonal nonexistence -/

section LCDAndOddNonexistence

/-- Over any commutative ring `R`, if `G * Gᵀ` is a unit in `Matrix ρ ρ R`, then `rowCode G` is a
linear complementary dual (`IsLCD`) code. -/
theorem isLCD_rowCode_of_isUnit_mul_transpose {R ρ ι : Type*} [CommRing R]
    [Fintype ρ] [DecidableEq ρ] [Fintype ι] {G : Matrix ρ ι R}
    (hG : IsUnit (G * Gᵀ)) :
    (rowCode G).IsLCD := by
  rw [Submodule.isLCD_iff_forall]
  intro x hx hdual
  obtain ⟨u, rfl⟩ := mem_rowCode_iff.mp hx
  obtain ⟨u_unit, hu_unit⟩ := hG
  have hzero : u ᵥ* (G * Gᵀ) = 0 := by
    ext i
    have hi := hdual (G.row i) (row_mem_rowCode G i)
    rw [dotProduct_comm] at hi
    calc (u ᵥ* (G * Gᵀ)) i
        = ((u ᵥ* G) ᵥ* Gᵀ) i := by rw [Matrix.vecMul_vecMul]
      _ = (u ᵥ* G) ⬝ᵥ G.row i := by
          simp [vecMul, dotProduct]
      _ = 0 := hi
  have hu : u = 0 := by
    calc u = u ᵥ* (1 : Matrix ρ ρ R) := (Matrix.vecMul_one u).symm
      _ = u ᵥ* ((G * Gᵀ) * ↑u_unit⁻¹) := by rw [← hu_unit, Units.mul_inv]
      _ = (u ᵥ* (G * Gᵀ)) ᵥ* ↑u_unit⁻¹ := (Matrix.vecMul_vecMul u (G * Gᵀ) _).symm
      _ = 0 := by rw [hzero, Matrix.zero_vecMul]
  rw [hu, Matrix.zero_vecMul]

/-- For a leading-systematic generator matrix `G = [I_k : A]`, `G * Gᵀ = 1` holds if and only if
`A` is row right self-orthogonal (`A * Aᵀ = 0`). -/
theorem leadingSystematicMatrix_mul_transpose_eq_one_iff {R : Type*} [CommRing R] {k m : ℕ}
    {A : Matrix (Fin k) (Fin m) R} :
    leadingSystematicMatrix A * (leadingSystematicMatrix A)ᵀ = 1 ↔
      IsRightRowSelfOrthogonal A := by
  rw [leadingSystematicMatrix_mul_transpose, isRightRowSelfOrthogonal_iff, add_eq_left]

/-- Over any commutative ring `R`, if `A : Matrix (Fin k) (Fin m) R` is row right self-orthogonal
(`A * Aᵀ = 0`), then `leadingSystematicCode A` is an LCD code. -/
theorem isLCD_leadingSystematicCode_of_isRightRowSelfOrthogonal {R : Type*} [CommRing R]
    {k m : ℕ} {A : Matrix (Fin k) (Fin m) R} (hA : IsRightRowSelfOrthogonal A) :
    (leadingSystematicCode A).IsLCD := by
  rw [leadingSystematicCode_def]
  apply isLCD_rowCode_of_isUnit_mul_transpose
  rw [leadingSystematicMatrix_mul_transpose_eq_one_iff.mpr hA]
  exact isUnit_one

/-- Over any commutative ring `R`, the existence of an `n × n` antiorthogonal matrix for odd `n`
implies that `-1` is a square in `R`. -/
theorem isSquare_neg_one_of_isAntiorthogonal_of_odd {R : Type*} [CommRing R] {n : ℕ}
    (hn : Odd n) {A : Matrix (Fin n) (Fin n) R} (hA : IsAntiorthogonal A) :
    IsSquare (-1 : R) := by
  have hL : IsLeftKOrthogonal (-1 : R) A :=
    (isKOrthogonal_iff.mp (isAntiorthogonal_iff_isKOrthogonal_neg_one.mp hA)).1
  have hdet := det_sq_eq_pow_of_isLeftKOrthogonal hL
  rw [Fintype.card_fin, hn.neg_one_pow, sq] at hdet
  exact ⟨A.det, hdet.symm⟩

/-- For odd `n`, no `n × n` antiorthogonal matrix exists over `ZMod 3`. -/
theorem not_exists_isAntiorthogonal_zmod_three_of_odd {n : ℕ} (hn : Odd n) :
    ¬ ∃ A : Matrix (Fin n) (Fin n) (ZMod 3), IsAntiorthogonal A := by
  rintro ⟨A, hA⟩
  obtain ⟨r, hr⟩ := isSquare_neg_one_of_isAntiorthogonal_of_odd hn hA
  revert hr
  fin_cases r <;> decide

/-- `-1` is not a square in `ZMod 6`, witnessed via the Chinese Remainder isomorphism
`ZMod 6 ≃+* ZMod 2 × ZMod 3`. -/
theorem not_isSquare_neg_one_zmod_six : ¬ IsSquare (-1 : ZMod 6) := by
  rintro ⟨r, hr⟩
  let φ : ZMod 6 →+* ZMod 3 :=
    (RingHom.snd (ZMod 2) (ZMod 3)).comp
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toRingHom
  have hr3 : -1 = φ r * φ r := by
    simpa [map_neg, map_one, map_mul] using congrArg φ hr
  revert hr3
  generalize φ r = s
  fin_cases s <;> decide

/-- For odd `n`, no `n × n` antiorthogonal matrix exists over `ZMod 6`. -/
theorem not_exists_isAntiorthogonal_zmod_six_of_odd {n : ℕ} (hn : Odd n) :
    ¬ ∃ A : Matrix (Fin n) (Fin n) (ZMod 6), IsAntiorthogonal A := by
  rintro ⟨A, hA⟩
  let φ : ZMod 6 →+* ZMod 3 :=
    (RingHom.snd (ZMod 2) (ZMod 3)).comp
      (ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)).toRingHom
  have hmap : IsAntiorthogonal (A.map φ) := by
    rw [isAntiorthogonal_iff_isKOrthogonal_neg_one] at hA ⊢
    simpa [map_neg, map_one] using hA.map φ
  exact not_exists_isAntiorthogonal_zmod_three_of_odd hn ⟨A.map φ, hmap⟩

end LCDAndOddNonexistence

end Papers.arxiv_2103_05592

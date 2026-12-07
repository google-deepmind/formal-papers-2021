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

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.Congruence.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Core Definitions for One-Sided $k$-Orthogonal Matrices

This module defines the fundamental matrix predicates, subsemigroups, ideal congruences, and
Chinese Remainder maps for formalizing Sison and Repizo's paper on one-sided $k$-orthogonal
matrices over finite semi-local commutative rings (`arXiv:2103.05592v2`).

## Main declarations

* `Papers.arxiv_2103_05592.IsLeftKOrthogonal`,
  `Papers.arxiv_2103_05592.IsRightKOrthogonal`,
  `Papers.arxiv_2103_05592.IsKOrthogonal`: left (`Aᵀ * A = k • 1`), right (`A * Aᵀ = k • 1`),
  and two-sided $k$-orthogonality of square matrices over a commutative ring (`main.tex:81-82`).
* `Papers.arxiv_2103_05592.IsLeftAntiorthogonal`,
  `Papers.arxiv_2103_05592.IsRightAntiorthogonal`,
  `Papers.arxiv_2103_05592.IsAntiorthogonal`,
  `Papers.arxiv_2103_05592.IsLeftSelfOrthogonal`,
  `Papers.arxiv_2103_05592.IsRightSelfOrthogonal`,
  `Papers.arxiv_2103_05592.IsSelfOrthogonalMatrix`,
  `Papers.arxiv_2103_05592.IsRightRowAntiorthogonal`,
  `Papers.arxiv_2103_05592.IsRightRowSelfOrthogonal`: $(-1)$-orthogonal (antiorthogonal) and
  $0$-orthogonal (self-orthogonal) square and rectangular matrix predicates
  (`main.tex:70, 333, 357, 368, 371`).
* `Papers.arxiv_2103_05592.leftKOrthogonalSet`,
  `Papers.arxiv_2103_05592.rightKOrthogonalSet`,
  `Papers.arxiv_2103_05592.twoSidedKOrthogonalSet`, and their `Subsemigroup` variants for
  idempotent $k$: $LO_n(k, R)$, $RO_n(k, R)$, and $O_n(k, R)$ (`main.tex:110-116`).
* `Papers.arxiv_2103_05592.matrixRingCon`: entrywise congruence modulo an ideal $I$ as a
  `RingCon` on $M_\iota(R)$ (`main.tex:49`).
* `Papers.arxiv_2103_05592.hanMatrixQuotientHom`,
  `Papers.arxiv_2103_05592.hanMatrixQuotientEquiv`,
  `Papers.arxiv_2103_05592.hanGLQuotientEquiv`: Han's (2006) Chinese Remainder Theorem for
  matrix rings and general linear groups (`main.tex:53-55`).

## Source correspondence

* `main.tex` (`arXiv:2103.05592v2`), §§2.1, 3.1, 3.3
  (Theorem 2.1, Definition 3.1, Eq. (1), Eq. (2), Eq. (3)).

## Formalization Notes

None in this foundational definitions module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05592

open Matrix

/-! ### 1. One-sided and two-sided $k$-orthogonal matrices -/

section KOrthogonal

variable {R ι : Type*}

/-- A square matrix `A` is *left `k`-orthogonal* if `Aᵀ * A = k • 1`. -/
def IsLeftKOrthogonal [CommRing R] [Fintype ι] [DecidableEq ι]
    (k : R) (A : Matrix ι ι R) : Prop :=
  Aᵀ * A = k • (1 : Matrix ι ι R)

/-- A square matrix `A` is *right `k`-orthogonal* if `A * Aᵀ = k • 1`. -/
def IsRightKOrthogonal [CommRing R] [Fintype ι] [DecidableEq ι]
    (k : R) (A : Matrix ι ι R) : Prop :=
  A * Aᵀ = k • (1 : Matrix ι ι R)

/-- A square matrix `A` is *(two-sided) `k`-orthogonal* if it is both left and right
`k`-orthogonal. -/
def IsKOrthogonal [CommRing R] [Fintype ι] [DecidableEq ι]
    (k : R) (A : Matrix ι ι R) : Prop :=
  IsLeftKOrthogonal k A ∧ IsRightKOrthogonal k A

theorem isLeftKOrthogonal_iff [CommRing R] [Fintype ι] [DecidableEq ι]
    {k : R} {A : Matrix ι ι R} :
    IsLeftKOrthogonal k A ↔ Aᵀ * A = k • (1 : Matrix ι ι R) :=
  Iff.rfl

theorem isRightKOrthogonal_iff [CommRing R] [Fintype ι] [DecidableEq ι]
    {k : R} {A : Matrix ι ι R} :
    IsRightKOrthogonal k A ↔ A * Aᵀ = k • (1 : Matrix ι ι R) :=
  Iff.rfl

theorem isKOrthogonal_iff [CommRing R] [Fintype ι] [DecidableEq ι]
    {k : R} {A : Matrix ι ι R} :
    IsKOrthogonal k A ↔ IsLeftKOrthogonal k A ∧ IsRightKOrthogonal k A :=
  Iff.rfl

/-- Decidability of `IsLeftKOrthogonal` when the scalar ring and index type are decidable. -/
instance instDecidablePredIsLeftKOrthogonal [CommRing R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (k : R) :
    DecidablePred (IsLeftKOrthogonal k : Matrix ι ι R → Prop) :=
  fun A ↦ inferInstanceAs (Decidable (Aᵀ * A = k • (1 : Matrix ι ι R)))

/-- Decidability of `IsRightKOrthogonal` when the scalar ring and index type are decidable. -/
instance instDecidablePredIsRightKOrthogonal [CommRing R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (k : R) :
    DecidablePred (IsRightKOrthogonal k : Matrix ι ι R → Prop) :=
  fun A ↦ inferInstanceAs (Decidable (A * Aᵀ = k • (1 : Matrix ι ι R)))

/-- Decidability of `IsKOrthogonal` when the scalar ring and index type are decidable. -/
instance instDecidablePredIsKOrthogonal [CommRing R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (k : R) :
    DecidablePred (IsKOrthogonal k : Matrix ι ι R → Prop) :=
  fun A ↦ inferInstanceAs (Decidable (IsLeftKOrthogonal k A ∧ IsRightKOrthogonal k A))

section TransAndDet

variable [CommRing R] [Fintype ι] [DecidableEq ι] {k : R} {A : Matrix ι ι R}

/-- The transpose of a matrix is left `k`-orthogonal iff the matrix is right `k`-orthogonal. -/
@[simp]
theorem isLeftKOrthogonal_transpose_iff :
    IsLeftKOrthogonal k Aᵀ ↔ IsRightKOrthogonal k A := by
  simp [isLeftKOrthogonal_iff, isRightKOrthogonal_iff, transpose_transpose]

/-- The transpose of a matrix is right `k`-orthogonal iff the matrix is left `k`-orthogonal. -/
@[simp]
theorem isRightKOrthogonal_transpose_iff :
    IsRightKOrthogonal k Aᵀ ↔ IsLeftKOrthogonal k A := by
  simp [isLeftKOrthogonal_iff, isRightKOrthogonal_iff, transpose_transpose]

/-- The transpose of a matrix is two-sided `k`-orthogonal iff the matrix itself is. -/
@[simp]
theorem isKOrthogonal_transpose_iff :
    IsKOrthogonal k Aᵀ ↔ IsKOrthogonal k A := by
  simp [isKOrthogonal_iff, and_comm]

/-- A matrix is left `1`-orthogonal iff it lies in `Matrix.orthogonalGroup`. -/
@[simp]
theorem isLeftKOrthogonal_one_iff :
    IsLeftKOrthogonal (1 : R) A ↔ A ∈ Matrix.orthogonalGroup ι R := by
  rw [isLeftKOrthogonal_iff, one_smul, Matrix.mem_orthogonalGroup_iff']

/-- A matrix is right `1`-orthogonal iff it lies in `Matrix.orthogonalGroup`. -/
@[simp]
theorem isRightKOrthogonal_one_iff :
    IsRightKOrthogonal (1 : R) A ↔ A ∈ Matrix.orthogonalGroup ι R := by
  rw [isRightKOrthogonal_iff, one_smul, Matrix.mem_orthogonalGroup_iff]

/-- A matrix is two-sided `1`-orthogonal iff it lies in `Matrix.orthogonalGroup`. -/
@[simp]
theorem isKOrthogonal_one_iff :
    IsKOrthogonal (1 : R) A ↔ A ∈ Matrix.orthogonalGroup ι R := by
  rw [isKOrthogonal_iff, isLeftKOrthogonal_one_iff, isRightKOrthogonal_one_iff, and_self]

/-- If `A` is left `k`-orthogonal, then `(det A) ^ 2 = k ^ Fintype.card ι`. -/
theorem det_sq_eq_pow_of_isLeftKOrthogonal (hA : IsLeftKOrthogonal k A) :
    A.det ^ 2 = k ^ Fintype.card ι := by
  have hdet := congrArg Matrix.det (isLeftKOrthogonal_iff.mp hA)
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul, Matrix.det_one,
    mul_one] at hdet
  exact hdet

/-- If `A` is right `k`-orthogonal, then `(det A) ^ 2 = k ^ Fintype.card ι`. -/
theorem det_sq_eq_pow_of_isRightKOrthogonal (hA : IsRightKOrthogonal k A) :
    A.det ^ 2 = k ^ Fintype.card ι := by
  have hdet := congrArg Matrix.det (isRightKOrthogonal_iff.mp hA)
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Matrix.det_smul, Matrix.det_one,
    mul_one] at hdet
  exact hdet

/-- Over a Boolean ring and a nonempty index type, any left `k`-orthogonal matrix satisfies
`det A = k`. -/
theorem det_eq_of_isLeftKOrthogonal_of_booleanRing {B : Type*} [BooleanRing B]
    [Nonempty ι] {k : B} {A : Matrix ι ι B} (hA : IsLeftKOrthogonal k A) :
    A.det = k := by
  have hdet := det_sq_eq_pow_of_isLeftKOrthogonal hA
  have h1 : A.det ^ 2 = A.det := by
    rw [sq]
    exact BooleanRing.mul_self A.det
  have h2 : k ^ Fintype.card ι = k := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
    rw [hn]
    clear hn
    induction n with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, BooleanRing.mul_self]
  rw [h1, h2] at hdet
  exact hdet

/-- Over a Boolean ring and a nonempty index type, any right `k`-orthogonal matrix satisfies
`det A = k`. -/
theorem det_eq_of_isRightKOrthogonal_of_booleanRing {B : Type*} [BooleanRing B]
    [Nonempty ι] {k : B} {A : Matrix ι ι B} (hA : IsRightKOrthogonal k A) :
    A.det = k :=
  (Matrix.det_transpose A).symm.trans
    (det_eq_of_isLeftKOrthogonal_of_booleanRing (isLeftKOrthogonal_transpose_iff.mpr hA))

/-- For an idempotent scalar `k`, the scalar matrix `k • 1` is two-sided `k`-orthogonal. -/
theorem isKOrthogonal_smul_one (hk : IsIdempotentElem k) :
    IsKOrthogonal k (k • (1 : Matrix ι ι R)) := by
  refine ⟨?_, ?_⟩
  · rw [isLeftKOrthogonal_iff, transpose_smul, transpose_one, smul_mul_smul, one_mul, hk.eq]
  · rw [isRightKOrthogonal_iff, transpose_smul, transpose_one, smul_mul_smul, one_mul, hk.eq]

end TransAndDet

end KOrthogonal

/-! ### 2. Antiorthogonal and self-orthogonal matrix predicates -/

section SpecialPredicates

variable {R ι ρ : Type*} [CommRing R]

/-- A square matrix `A` is *left antiorthogonal* if `Aᵀ * A = -1`. -/
def IsLeftAntiorthogonal [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) : Prop :=
  IsLeftKOrthogonal (-1) A

/-- A square matrix `A` is *right antiorthogonal* if `A * Aᵀ = -1`. -/
def IsRightAntiorthogonal [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) : Prop :=
  IsRightKOrthogonal (-1) A

/-- A square matrix `A` is *(two-sided) antiorthogonal* if `Aᵀ * A = -1` and `A * Aᵀ = -1`. -/
def IsAntiorthogonal [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) : Prop :=
  IsKOrthogonal (-1) A

/-- A square matrix `A` is *left self-orthogonal* if `Aᵀ * A = 0`. -/
def IsLeftSelfOrthogonal [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) : Prop :=
  IsLeftKOrthogonal 0 A

/-- A square matrix `A` is *right self-orthogonal* if `A * Aᵀ = 0`. -/
def IsRightSelfOrthogonal [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) : Prop :=
  IsRightKOrthogonal 0 A

/-- A square matrix `A` is *(two-sided) self-orthogonal* if `Aᵀ * A = 0` and `A * Aᵀ = 0`. -/
def IsSelfOrthogonalMatrix [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) : Prop :=
  IsKOrthogonal 0 A

/-- A rectangular matrix `A : Matrix ρ ι R` is *right row-antiorthogonal* if `A * Aᵀ = -1`. -/
def IsRightRowAntiorthogonal [Fintype ι] [DecidableEq ρ] (A : Matrix ρ ι R) : Prop :=
  A * Aᵀ = (-1 : Matrix ρ ρ R)

/-- A rectangular matrix `G : Matrix ρ ι R` is *row right self-orthogonal* if `G * Gᵀ = 0`. -/
def IsRightRowSelfOrthogonal [Fintype ι] (G : Matrix ρ ι R) : Prop :=
  G * Gᵀ = (0 : Matrix ρ ρ R)

theorem isLeftAntiorthogonal_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} :
    IsLeftAntiorthogonal A ↔ Aᵀ * A = -1 := by
  simp [IsLeftAntiorthogonal, isLeftKOrthogonal_iff]

theorem isRightAntiorthogonal_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} :
    IsRightAntiorthogonal A ↔ A * Aᵀ = -1 := by
  simp [IsRightAntiorthogonal, isRightKOrthogonal_iff]

theorem isAntiorthogonal_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} :
    IsAntiorthogonal A ↔ IsLeftAntiorthogonal A ∧ IsRightAntiorthogonal A :=
  Iff.rfl

theorem isLeftSelfOrthogonal_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} :
    IsLeftSelfOrthogonal A ↔ Aᵀ * A = 0 := by
  simp [IsLeftSelfOrthogonal, isLeftKOrthogonal_iff]

theorem isRightSelfOrthogonal_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} :
    IsRightSelfOrthogonal A ↔ A * Aᵀ = 0 := by
  simp [IsRightSelfOrthogonal, isRightKOrthogonal_iff]

theorem isSelfOrthogonalMatrix_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} :
    IsSelfOrthogonalMatrix A ↔ IsLeftSelfOrthogonal A ∧ IsRightSelfOrthogonal A :=
  Iff.rfl

theorem isRightRowAntiorthogonal_iff [Fintype ι] [DecidableEq ρ] {A : Matrix ρ ι R} :
    IsRightRowAntiorthogonal A ↔ A * Aᵀ = -1 :=
  Iff.rfl

theorem isRightRowSelfOrthogonal_iff [Fintype ι] {G : Matrix ρ ι R} :
    IsRightRowSelfOrthogonal G ↔ G * Gᵀ = 0 :=
  Iff.rfl

@[simp]
theorem isRightRowAntiorthogonal_square_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} :
    IsRightRowAntiorthogonal A ↔ IsRightAntiorthogonal A := by
  simp [isRightRowAntiorthogonal_iff, isRightAntiorthogonal_iff]

@[simp]
theorem isRightRowSelfOrthogonal_square_iff [Fintype ι] [DecidableEq ι] {A : Matrix ι ι R} :
    IsRightRowSelfOrthogonal A ↔ IsRightSelfOrthogonal A := by
  simp [isRightRowSelfOrthogonal_iff, isRightSelfOrthogonal_iff]

end SpecialPredicates

/-! ### 3. Sets and multiplicative subsemigroups `LO`, `RO`, `O` -/

section SetsAndSubsemigroups

variable {R : Type*} [CommRing R]

/-- The set `LO_ι(k, R)` of left `k`-orthogonal matrices over `R`. -/
def leftKOrthogonalSet (k : R) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (Matrix ι ι R) :=
  {A | IsLeftKOrthogonal k A}

/-- The set `RO_ι(k, R)` of right `k`-orthogonal matrices over `R`. -/
def rightKOrthogonalSet (k : R) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (Matrix ι ι R) :=
  {A | IsRightKOrthogonal k A}

/-- The set `O_ι(k, R)` of two-sided `k`-orthogonal matrices over `R`. -/
def twoSidedKOrthogonalSet (k : R) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (Matrix ι ι R) :=
  {A | IsKOrthogonal k A}

@[simp]
theorem mem_leftKOrthogonalSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : R} {A : Matrix ι ι R} :
    A ∈ leftKOrthogonalSet k ι ↔ IsLeftKOrthogonal k A := by
  rw [leftKOrthogonalSet]
  rfl

@[simp]
theorem mem_rightKOrthogonalSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : R} {A : Matrix ι ι R} :
    A ∈ rightKOrthogonalSet k ι ↔ IsRightKOrthogonal k A := by
  rw [rightKOrthogonalSet]
  rfl

@[simp]
theorem mem_twoSidedKOrthogonalSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : R} {A : Matrix ι ι R} :
    A ∈ twoSidedKOrthogonalSet k ι ↔ IsKOrthogonal k A := by
  rw [twoSidedKOrthogonalSet]
  rfl

/-- `O_ι(k, R)` equals `LO_ι(k, R) ∩ RO_ι(k, R)`. -/
theorem twoSidedKOrthogonalSet_eq_inter (k : R) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    twoSidedKOrthogonalSet k ι = leftKOrthogonalSet k ι ∩ rightKOrthogonalSet k ι := by
  ext A
  simp [isKOrthogonal_iff]

/-- `O_ι(1, R)` equals the underlying set of `Matrix.orthogonalGroup ι R`. -/
@[simp]
theorem twoSidedKOrthogonalSet_one_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    twoSidedKOrthogonalSet (1 : R) ι = (Matrix.orthogonalGroup ι R : Set (Matrix ι ι R)) := by
  ext A
  rw [SetLike.mem_coe, mem_twoSidedKOrthogonalSet, isKOrthogonal_one_iff]

private lemma isLeftKOrthogonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : R} (hk : IsIdempotentElem k) {A B : Matrix ι ι R}
    (hA : IsLeftKOrthogonal k A) (hB : IsLeftKOrthogonal k B) :
    IsLeftKOrthogonal k (A * B) := by
  rw [isLeftKOrthogonal_iff] at hA hB ⊢
  calc (A * B)ᵀ * (A * B) = Bᵀ * (Aᵀ * A) * B := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ A B, ← Matrix.mul_assoc]
    _ = Bᵀ * (k • (1 : Matrix ι ι R)) * B := by rw [hA]
    _ = k • (Bᵀ * B) := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = k • (k • (1 : Matrix ι ι R)) := by rw [hB]
    _ = k • (1 : Matrix ι ι R) := by rw [smul_smul, hk.eq]

private lemma isRightKOrthogonal_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : R} (hk : IsIdempotentElem k) {A B : Matrix ι ι R}
    (hA : IsRightKOrthogonal k A) (hB : IsRightKOrthogonal k B) :
    IsRightKOrthogonal k (A * B) := by
  rw [isRightKOrthogonal_iff] at hA hB ⊢
  calc (A * B) * (A * B)ᵀ = A * (B * Bᵀ) * Aᵀ := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B Bᵀ Aᵀ, ← Matrix.mul_assoc]
    _ = A * (k • (1 : Matrix ι ι R)) * Aᵀ := by rw [hB]
    _ = k • (A * Aᵀ) := by
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    _ = k • (k • (1 : Matrix ι ι R)) := by rw [hA]
    _ = k • (1 : Matrix ι ι R) := by rw [smul_smul, hk.eq]

/-- For an idempotent scalar `k`, `LO_ι(k, R)` as a multiplicative `Subsemigroup` of
`Matrix ι ι R`. -/
def leftKOrthogonalSubsemigroup (k : R) (hk : IsIdempotentElem k)
    (ι : Type*) [Fintype ι] [DecidableEq ι] : Subsemigroup (Matrix ι ι R) where
  carrier := leftKOrthogonalSet k ι
  mul_mem' hA hB := isLeftKOrthogonal_mul hk (mem_leftKOrthogonalSet.mp hA)
    (mem_leftKOrthogonalSet.mp hB)

/-- For an idempotent scalar `k`, `RO_ι(k, R)` as a multiplicative `Subsemigroup` of
`Matrix ι ι R`. -/
def rightKOrthogonalSubsemigroup (k : R) (hk : IsIdempotentElem k)
    (ι : Type*) [Fintype ι] [DecidableEq ι] : Subsemigroup (Matrix ι ι R) where
  carrier := rightKOrthogonalSet k ι
  mul_mem' hA hB := isRightKOrthogonal_mul hk (mem_rightKOrthogonalSet.mp hA)
    (mem_rightKOrthogonalSet.mp hB)

/-- For an idempotent scalar `k`, `O_ι(k, R)` as a multiplicative `Subsemigroup` of
`Matrix ι ι R`. -/
def twoSidedKOrthogonalSubsemigroup (k : R) (hk : IsIdempotentElem k)
    (ι : Type*) [Fintype ι] [DecidableEq ι] : Subsemigroup (Matrix ι ι R) where
  carrier := twoSidedKOrthogonalSet k ι
  mul_mem' hA hB := by
    rw [mem_twoSidedKOrthogonalSet] at hA hB ⊢
    exact ⟨isLeftKOrthogonal_mul hk hA.1 hB.1, isRightKOrthogonal_mul hk hA.2 hB.2⟩

@[simp]
theorem mem_leftKOrthogonalSubsemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : R} {hk : IsIdempotentElem k} {A : Matrix ι ι R} :
    A ∈ leftKOrthogonalSubsemigroup k hk ι ↔ IsLeftKOrthogonal k A := by
  change A ∈ leftKOrthogonalSet k ι ↔ _
  simp

@[simp]
theorem mem_rightKOrthogonalSubsemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : R} {hk : IsIdempotentElem k} {A : Matrix ι ι R} :
    A ∈ rightKOrthogonalSubsemigroup k hk ι ↔ IsRightKOrthogonal k A := by
  change A ∈ rightKOrthogonalSet k ι ↔ _
  simp

@[simp]
theorem mem_twoSidedKOrthogonalSubsemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : R} {hk : IsIdempotentElem k} {A : Matrix ι ι R} :
    A ∈ twoSidedKOrthogonalSubsemigroup k hk ι ↔ IsKOrthogonal k A := by
  change A ∈ twoSidedKOrthogonalSet k ι ↔ _
  simp

@[simp]
theorem coe_leftKOrthogonalSubsemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : R) (hk : IsIdempotentElem k) :
    (leftKOrthogonalSubsemigroup k hk ι : Set (Matrix ι ι R)) = leftKOrthogonalSet k ι := by
  ext A
  simp

@[simp]
theorem coe_rightKOrthogonalSubsemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : R) (hk : IsIdempotentElem k) :
    (rightKOrthogonalSubsemigroup k hk ι : Set (Matrix ι ι R)) = rightKOrthogonalSet k ι := by
  ext A
  simp

@[simp]
theorem coe_twoSidedKOrthogonalSubsemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : R) (hk : IsIdempotentElem k) :
    (twoSidedKOrthogonalSubsemigroup k hk ι : Set (Matrix ι ι R)) =
      twoSidedKOrthogonalSet k ι := by
  ext A
  simp

/-- Decidability of membership in `leftKOrthogonalSubsemigroup`. -/
instance instDecidablePredLeftSubsemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq R] (k : R) (hk : IsIdempotentElem k) :
    DecidablePred (· ∈ leftKOrthogonalSubsemigroup k hk ι) :=
  fun A ↦ decidable_of_iff (IsLeftKOrthogonal k A) mem_leftKOrthogonalSubsemigroup.symm

/-- Decidability of membership in `rightKOrthogonalSubsemigroup`. -/
instance instDecidablePredRightSubsemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq R] (k : R) (hk : IsIdempotentElem k) :
    DecidablePred (· ∈ rightKOrthogonalSubsemigroup k hk ι) :=
  fun A ↦ decidable_of_iff (IsRightKOrthogonal k A) mem_rightKOrthogonalSubsemigroup.symm

/-- Decidability of membership in `twoSidedKOrthogonalSubsemigroup`. -/
instance instDecidablePredTwoSidedSubsemigroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq R] (k : R) (hk : IsIdempotentElem k) :
    DecidablePred (· ∈ twoSidedKOrthogonalSubsemigroup k hk ι) :=
  fun A ↦ decidable_of_iff (IsKOrthogonal k A) mem_twoSidedKOrthogonalSubsemigroup.symm

end SetsAndSubsemigroups

/-! ### 4. Matrix congruence modulo an ideal and Han (2006) CRT -/

section CongruenceAndHan

variable {R : Type*} [CommRing R]

/-- Entrywise congruence modulo an ideal `I` of `R` is a ring congruence on `Matrix ι ι R`. -/
def matrixRingCon (I : Ideal R) (ι : Type*) [Fintype ι] :
    RingCon (Matrix ι ι R) where
  r A B := ∀ i j, A i j - B i j ∈ I
  iseqv :=
    { refl := fun A i j ↦ by simp
      symm := fun h i j ↦ by simpa only [neg_sub] using I.neg_mem (h i j)
      trans := fun h₁ h₂ i j ↦ by
        simpa only [sub_add_sub_cancel] using I.add_mem (h₁ i j) (h₂ i j) }
  add' {A₁ A₂ B₁ B₂} h₁ h₂ i j := by
    have hsplit : (A₁ + B₁) i j - (A₂ + B₂) i j = (A₁ i j - A₂ i j) + (B₁ i j - B₂ i j) := by
      simp only [Matrix.add_apply]
      ring
    rw [hsplit]
    exact I.add_mem (h₁ i j) (h₂ i j)
  mul' {A₁ A₂ B₁ B₂} h₁ h₂ i j := by
    simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine I.sum_mem fun l _ ↦ ?_
    have hsplit : A₁ i l * B₁ l j - A₂ i l * B₂ l j =
        (A₁ i l - A₂ i l) * B₁ l j + A₂ i l * (B₁ l j - B₂ l j) := by
      ring
    rw [hsplit]
    exact I.add_mem (I.mul_mem_right _ (h₁ i l)) (I.mul_mem_left _ (h₂ l j))

@[simp]
theorem matrixRingCon_apply {I : Ideal R} {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι R} :
    matrixRingCon I ι A B ↔ ∀ i j, A i j - B i j ∈ I :=
  Iff.rfl

/-- **Han (2006), monomorphism part**: for any family of ideals `I` of `R`, there is an injective
ring homomorphism `M_ι(R ⧸ ⨅ i, I i) →+* Π i, M_ι(R ⧸ I i)`. -/
def hanMatrixQuotientHom {κ : Type*} (I : κ → Ideal R) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι (R ⧸ ⨅ i, I i) →+* ∀ i, Matrix ι ι (R ⧸ I i) :=
  (Matrix.piRingEquiv (n := ι) (β := fun i ↦ R ⧸ I i)).toRingHom.comp
    (Ideal.quotientInfToPiQuotient I).mapMatrix

/-- `hanMatrixQuotientHom` is always injective. -/
theorem hanMatrixQuotientHom_injective {κ : Type*} (I : κ → Ideal R)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Function.Injective (hanMatrixQuotientHom I ι) := by
  rw [hanMatrixQuotientHom]
  refine (Matrix.piRingEquiv (n := ι) (β := fun i ↦ R ⧸ I i)).injective.comp ?_
  exact Matrix.map_injective (Ideal.quotientInfToPiQuotient_inj I)

/-- **Han (2006), isomorphism part**: if `I` is a finite family of pairwise coprime ideals of `R`,
then `M_ι(R ⧸ ⨅ i, I i) ≃+* Π i, M_ι(R ⧸ I i)`. -/
noncomputable def hanMatrixQuotientEquiv {κ : Type*} [Finite κ] (I : κ → Ideal R)
    (hI : Pairwise (Function.onFun IsCoprime I))
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι (R ⧸ ⨅ i, I i) ≃+* ∀ i, Matrix ι ι (R ⧸ I i) :=
  ((Ideal.quotientInfRingEquivPiQuotient I hI).mapMatrix).trans
    (Matrix.piRingEquiv (n := ι) (β := fun i ↦ R ⧸ I i))

/-- Extension of Han (2006) to general linear groups: for a finite family of pairwise coprime
ideals `I`, `GL_ι(R ⧸ ⨅ i, I i) ≃* Π i, GL_ι(R ⧸ I i)`. -/
noncomputable def hanGLQuotientEquiv {κ : Type*} [Finite κ] (I : κ → Ideal R)
    (hI : Pairwise (Function.onFun IsCoprime I))
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix.GeneralLinearGroup ι (R ⧸ ⨅ i, I i) ≃*
      ∀ i, Matrix.GeneralLinearGroup ι (R ⧸ I i) :=
  (Matrix.GeneralLinearGroup.mapEquiv ι (Ideal.quotientInfRingEquivPiQuotient I hI)).trans
    ((Units.mapEquiv (Matrix.piRingEquiv (n := ι) (β := fun i ↦ R ⧸ I i)).toMulEquiv).trans
      MulEquiv.piUnits)

end CongruenceAndHan

end Papers.arxiv_2103_05592

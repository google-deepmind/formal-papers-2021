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

public import PaperLib.Combinatorics.PlanarDistance.Orthogonal
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.KleinFour
public import Papers.arxiv_2103_05592.Transport
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic

import PaperLib.AlgebraicGeometry.ModularCurve.CongruenceIndex
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# One-Sided $k$-Orthogonal Semigroups, Structure Theorems, and Concrete Examples

This module formalizes the propositions, theorems, corollaries, remarks, and concrete examples of
§2.1 (`main.tex:47-48`) and §3.1 (`main.tex:79-205`) of Sison and Repizo (`arXiv:2103.05592v2`),
verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_05592.det_sq_eq_one_of_mem_orthogonalGroup`,
  `Papers.arxiv_2103_05592.exists_det_eq_one_not_mem_orthogonalGroup_zmod6`,
  `Papers.arxiv_2103_05592.exists_det_involution_not_mem_orthogonalGroup_zmod6` (`main.tex:47`).
* `Papers.arxiv_2103_05592.isKOrthogonal_firstEx_zmod6`,
  `Papers.arxiv_2103_05592.exists_isRightKOrthogonal_not_isLeftKOrthogonal`,
  `Papers.arxiv_2103_05592.exists_isLeftKOrthogonal_not_isRightKOrthogonal`,
  `Papers.arxiv_2103_05592.isKOrthogonal_r2_zero_selfOrthEx` (`main.tex:84-97`).
* `Papers.arxiv_2103_05592.IsLeftKOrthogonal.smul_of_isIdempotentElem`,
  `Papers.arxiv_2103_05592.IsRightKOrthogonal.smul_of_isIdempotentElem`,
  `Papers.arxiv_2103_05592.exists_smul_isRightKOrthogonal_not_isRightKOrthogonal`,
  `Papers.arxiv_2103_05592.one_notMem_leftKOrthogonalSet` (`main.tex:99-116`).
* `Papers.arxiv_2103_05592.card_orthogonalGroup_fin_two_zmod6`,
  `Papers.arxiv_2103_05592.isUnit_zmod6_iff`,
  `Papers.arxiv_2103_05592.det_eq_one_or_five_of_mem_orthogonalGroup_zmod6`,
  `Papers.arxiv_2103_05592.natCard_generalLinearGroup_fin_two_zmod6`,
  `Papers.arxiv_2103_05592.not_normal_glOrthogonal_fin_two_zmod6` (`main.tex:118-120`).
* `Papers.arxiv_2103_05592.disjoint_leftKOrthogonalSet`,
  `Papers.arxiv_2103_05592.transposeLeftRightEquiv`,
  `Papers.arxiv_2103_05592.card_leftKOrthogonalSet_eq_card_rightKOrthogonalSet`,
  `Papers.arxiv_2103_05592.leftKOrthogonalSet_r2_v_eq`,
  `Papers.arxiv_2103_05592.rightKOrthogonalSet_r2_v_eq` (`main.tex:122-170`, Table 1).
* `Papers.arxiv_2103_05592.isKOrthogonal_r2_fin_two_iff`,
  `Papers.arxiv_2103_05592.card_twoSidedKOrthogonalSet_r2_fin_two`,
  `Papers.arxiv_2103_05592.twoSidedKOrthogonalSet_r2_eq_image_add_reversal`,
  `Papers.arxiv_2103_05592.isKleinFour_orthogonalGroup_r2_fin_two`,
  `Papers.arxiv_2103_05592.zmod2_zero_semigroups_fin_two` (`main.tex:172-190`).
* `Papers.arxiv_2103_05592.leftKOrthogonalSet_one_eq`,
  `Papers.arxiv_2103_05592.rightKOrthogonalSet_one_eq`,
  `Papers.arxiv_2103_05592.leftKOrthogonalOneMulEquiv`,
  `Papers.arxiv_2103_05592.eq_one_of_one_mem_twoSidedKOrthogonalSet`,
  `Papers.arxiv_2103_05592.eq_one_of_exists_isUnit_mem_twoSidedKOrthogonalSet`,
  `Papers.arxiv_2103_05592.eq_one_of_twoSidedKOrthogonalSet_eq_subgroup_gl`
  (`main.tex:191-205`).

## Formalization Notes

* In $O_2(1+v, \mathcal{R}_2)$ (`main.tex:181`), the printed fourth matrix `!![1+v, 1; 1, 1+v]`
  belongs to $O_2(v, \mathcal{R}_2)$; by Proposition 3.13, the fourth matrix is
  `!![v, 1; 1, v]`.
* In `main.tex:202-205`, "If $O_n(k, R)$ is a group, then $k = 1$" requires $O_n(k, R)$ to be a
  subgroup of $GL_n(R)$ (e.g., $I_n \in O_n(k, R)$ or an invertible element for idempotent $k$).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05592

open Matrix

/-! ### 1. Decidability on $k$-orthogonal sets and §2.1 determinant remark -/

/-- Decidability of membership in `leftKOrthogonalSet k ι`. -/
instance instDecidableMemLeftKOrthogonalSet {R ι : Type*} [CommRing R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (k : R) : DecidablePred (· ∈ leftKOrthogonalSet k ι) :=
  fun _ ↦ decidable_of_iff _ mem_leftKOrthogonalSet.symm

/-- Decidability of membership in `rightKOrthogonalSet k ι`. -/
instance instDecidableMemRightKOrthogonalSet {R ι : Type*} [CommRing R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (k : R) : DecidablePred (· ∈ rightKOrthogonalSet k ι) :=
  fun _ ↦ decidable_of_iff _ mem_rightKOrthogonalSet.symm

/-- Decidability of membership in `twoSidedKOrthogonalSet k ι`. -/
instance instDecidableMemTwoSidedKOrthogonalSet {R ι : Type*} [CommRing R] [DecidableEq R]
    [Fintype ι] [DecidableEq ι] (k : R) : DecidablePred (· ∈ twoSidedKOrthogonalSet k ι) :=
  fun _ ↦ decidable_of_iff _ mem_twoSidedKOrthogonalSet.symm

/-- Every orthogonal matrix has determinant satisfying `(det A) ^ 2 = 1`. -/
theorem det_sq_eq_one_of_mem_orthogonalGroup {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι R} (hA : A ∈ Matrix.orthogonalGroup ι R) : A.det ^ 2 = 1 := by
  simpa using det_sq_eq_pow_of_isLeftKOrthogonal (isLeftKOrthogonal_one_iff.mpr hA)

/-- Non-converse witness: a matrix over `ZMod 6` with determinant `1` need not be orthogonal. -/
theorem exists_det_eq_one_not_mem_orthogonalGroup_zmod6 :
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 6),
      A.det = 1 ∧ A ∉ Matrix.orthogonalGroup (Fin 2) (ZMod 6) :=
  ⟨!![1, 1; 0, 1], by decide, by decide⟩

/-- Non-converse witness: a matrix over `ZMod 6` whose determinant is a nontrivial involution
(`5 ≠ 1`, `5 ^ 2 = 1`) need not be orthogonal. -/
theorem exists_det_involution_not_mem_orthogonalGroup_zmod6 :
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 6),
      A.det ≠ 1 ∧ A.det ^ 2 = 1 ∧ A ∉ Matrix.orthogonalGroup (Fin 2) (ZMod 6) :=
  ⟨!![1, 1; 0, 5], by decide, by decide, by decide⟩

/-! ### 2. Concrete examples and left/right asymmetry (`main.tex:84-97`) -/

/-- The matrix `!![2, 5; 1, 2]` over `ZMod 6` is two-sided `5`-orthogonal. -/
theorem isKOrthogonal_firstEx_zmod6 :
    IsKOrthogonal (5 : ZMod 6) !![(2 : ZMod 6), 5; 1, 2] := by decide

private lemma r2_v_ne_one : R2.v ≠ 1 := by rw [R2.v_eq_omega]; decide

private lemma r2_one_add_v_ne_v : (1 : R2) + R2.v ≠ R2.v := by rw [R2.v_eq_omega]; decide

/-- `!![v, 0; 1 + v, 1]` over `R2` is right `v`-orthogonal. -/
theorem isRightKOrthogonal_r2_v_asymEx :
    IsRightKOrthogonal R2.v !![R2.v, 0; 1 + R2.v, 1] := by
  rw [isRightKOrthogonal_iff, R2.v_eq_omega]; decide

/-- `!![v, 0; 1 + v, 1]` over `R2` has determinant `v`. -/
theorem det_r2_v_asymEx :
    (!![R2.v, 0; 1 + R2.v, 1] : Matrix (Fin 2) (Fin 2) R2).det = R2.v :=
  det_eq_of_isRightKOrthogonal_of_booleanRing isRightKOrthogonal_r2_v_asymEx

/-- The generator `v` of `R2` is not a unit. -/
theorem not_isUnit_r2_v : ¬ IsUnit R2.v := by
  rintro ⟨u, hu⟩
  have h1 : R2.v * (1 + R2.v) = 0 := BooleanRing.mul_one_add_self R2.v
  have h2 : (1 : R2) + R2.v = 0 := by
    calc (1 : R2) + R2.v = ↑u⁻¹ * (↑u * (1 + R2.v)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * (R2.v * (1 + R2.v)) := by rw [hu]
      _ = 0 := by rw [h1, mul_zero]
  rw [BooleanRing.add_eq_zero'] at h2; exact r2_v_ne_one h2.symm

/-- `!![v, 0; 1 + v, 1]` is not a unit in `Matrix (Fin 2) (Fin 2) R2`. -/
theorem not_isUnit_r2_v_asymEx :
    ¬ IsUnit (!![R2.v, 0; 1 + R2.v, 1] : Matrix (Fin 2) (Fin 2) R2) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_r2_v_asymEx]; exact not_isUnit_r2_v

/-- `Aᵀ * A = !![1, 1 + v; 1 + v, 1]` for `A = !![v, 0; 1 + v, 1]` over `R2`. -/
theorem transpose_mul_self_r2_v_asymEx :
    (!![R2.v, 0; 1 + R2.v, 1] : Matrix (Fin 2) (Fin 2) R2)ᵀ * !![R2.v, 0; 1 + R2.v, 1] =
      !![1, 1 + R2.v; 1 + R2.v, 1] := by rw [R2.v_eq_omega]; decide

/-- `!![v, 0; 1 + v, 1]` over `R2` is not left `v`-orthogonal. -/
theorem not_isLeftKOrthogonal_r2_v_asymEx :
    ¬ IsLeftKOrthogonal R2.v !![R2.v, 0; 1 + R2.v, 1] := by
  rw [isLeftKOrthogonal_iff, R2.v_eq_omega]; decide

/-- A right `k`-orthogonal matrix need not be left `k`-orthogonal. -/
theorem exists_isRightKOrthogonal_not_isLeftKOrthogonal :
    ∃ A : Matrix (Fin 2) (Fin 2) R2,
      IsRightKOrthogonal R2.v A ∧ ¬ IsLeftKOrthogonal R2.v A :=
  ⟨!![R2.v, 0; 1 + R2.v, 1], isRightKOrthogonal_r2_v_asymEx, not_isLeftKOrthogonal_r2_v_asymEx⟩

/-- Dual witness: a left `k`-orthogonal matrix need not be right `k`-orthogonal. -/
theorem exists_isLeftKOrthogonal_not_isRightKOrthogonal :
    ∃ A : Matrix (Fin 2) (Fin 2) R2,
      IsLeftKOrthogonal R2.v A ∧ ¬ IsRightKOrthogonal R2.v A :=
  ⟨(!![R2.v, 0; 1 + R2.v, 1])ᵀ,
    isLeftKOrthogonal_transpose_iff.mpr isRightKOrthogonal_r2_v_asymEx,
    fun h ↦ not_isLeftKOrthogonal_r2_v_asymEx (isRightKOrthogonal_transpose_iff.mp h)⟩

/-- `!![1 + v, 1; 1, 1 + v]` over `R2` is two-sided `v`-orthogonal. -/
theorem isKOrthogonal_r2_v_symEx :
    IsKOrthogonal R2.v !![1 + R2.v, 1; 1, 1 + R2.v] := by
  rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff, R2.v_eq_omega]; decide

/-- `!![1 + v, 0, 1 + v; 1, v, 1 + v; v, v, 0]` over `R2` is two-sided `0`-orthogonal. -/
theorem isKOrthogonal_r2_zero_selfOrthEx :
    IsKOrthogonal (0 : R2) !![1 + R2.v, 0, 1 + R2.v; 1, R2.v, 1 + R2.v; R2.v, R2.v, 0] := by
  rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff, R2.v_eq_omega]; decide

/-! ### 3. Scalar multiples, Proposition 3.6, and non-monoid property -/

/-- Over a nonempty index type, `k • 1` is left `k`-orthogonal iff `k` is idempotent. -/
@[simp]
theorem isLeftKOrthogonal_smul_one_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : R} : IsLeftKOrthogonal k (k • (1 : Matrix ι ι R)) ↔ IsIdempotentElem k := by
  refine ⟨fun h ↦ ?_, fun hk ↦ (isKOrthogonal_iff.mp (isKOrthogonal_smul_one hk)).1⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [isLeftKOrthogonal_iff, Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul,
    one_mul] at h
  simpa [IsIdempotentElem] using congrFun (congrFun h i) i

/-- Over a nonempty index type, `k • 1` is right `k`-orthogonal iff `k` is idempotent. -/
@[simp]
theorem isRightKOrthogonal_smul_one_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : R} :
    IsRightKOrthogonal k (k • (1 : Matrix ι ι R)) ↔ IsIdempotentElem k := by
  rw [← isLeftKOrthogonal_transpose_iff, Matrix.transpose_smul, Matrix.transpose_one,
    isLeftKOrthogonal_smul_one_iff]

/-- Over `ZMod 6` and any nonempty index type, `2 • 1` is neither left nor right `2`-orthogonal. -/
theorem not_isLeftOrRightKOrthogonal_two_smul_one_zmod6 {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] :
    ¬ IsLeftKOrthogonal (2 : ZMod 6) ((2 : ZMod 6) • (1 : Matrix ι ι (ZMod 6))) ∧
      ¬ IsRightKOrthogonal (2 : ZMod 6) ((2 : ZMod 6) • (1 : Matrix ι ι (ZMod 6))) := by
  rw [isLeftKOrthogonal_smul_one_iff, isRightKOrthogonal_smul_one_iff]
  refine ⟨?_, ?_⟩ <;> (rw [IsIdempotentElem]; decide)

/-- If `k` is idempotent and `A` is left `k`-orthogonal, then `k • A` is left `k`-orthogonal. -/
theorem IsLeftKOrthogonal.smul_of_isIdempotentElem {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {k : R} (hk : IsIdempotentElem k) {A : Matrix ι ι R}
    (hA : IsLeftKOrthogonal k A) : IsLeftKOrthogonal k (k • A) := by
  rw [isLeftKOrthogonal_iff] at hA ⊢
  rw [Matrix.transpose_smul, smul_mul_smul, hA, smul_smul, hk.eq, hk.eq]

/-- If `k` is idempotent and `A` is right `k`-orthogonal, then `k • A` is right `k`-orthogonal. -/
theorem IsRightKOrthogonal.smul_of_isIdempotentElem {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {k : R} (hk : IsIdempotentElem k) {A : Matrix ι ι R}
    (hA : IsRightKOrthogonal k A) : IsRightKOrthogonal k (k • A) := by
  rw [isRightKOrthogonal_iff] at hA ⊢
  rw [Matrix.transpose_smul, smul_mul_smul, hA, smul_smul, hk.eq, hk.eq]

/-- If `k` is idempotent and `A` is two-sided `k`-orthogonal, then `k • A` is two-sided
`k`-orthogonal. -/
theorem IsKOrthogonal.smul_of_isIdempotentElem {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] {k : R} (hk : IsIdempotentElem k) {A : Matrix ι ι R}
    (hA : IsKOrthogonal k A) : IsKOrthogonal k (k • A) :=
  isKOrthogonal_iff.mpr ⟨(isKOrthogonal_iff.mp hA).1.smul_of_isIdempotentElem hk,
    (isKOrthogonal_iff.mp hA).2.smul_of_isIdempotentElem hk⟩

/-- Scalar-multiple example over `R2` with `k = 1 + v` comparing `!![0, 1 + v; 1, v]` and the
reversal matrix `!![0, 1; 1, 0]`. -/
theorem r2_one_add_v_scalar_example :
    IsRightKOrthogonal (1 + R2.v) !![0, 1 + R2.v; 1, R2.v] ∧
      (1 + R2.v) • (!![0, 1 + R2.v; 1, R2.v] : Matrix (Fin 2) (Fin 2) R2) =
        !![0, 1 + R2.v; 1 + R2.v, 0] ∧
      IsKOrthogonal (1 + R2.v) !![0, 1 + R2.v; 1 + R2.v, 0] ∧
      (1 + R2.v) • (!![(0 : R2), 1; 1, 0] : Matrix (Fin 2) (Fin 2) R2) =
        !![0, 1 + R2.v; 1 + R2.v, 0] ∧
      ¬ IsLeftKOrthogonal (1 + R2.v) !![(0 : R2), 1; 1, 0] ∧
      ¬ IsRightKOrthogonal (1 + R2.v) !![(0 : R2), 1; 1, 0] := by
  rw [isRightKOrthogonal_iff, isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff,
    isLeftKOrthogonal_iff, isRightKOrthogonal_iff, R2.v_eq_omega]; decide

/-- `k • A` can be left `k`-orthogonal for idempotent `k` even when `A` is not left
`k`-orthogonal. -/
theorem exists_smul_isLeftKOrthogonal_not_isLeftKOrthogonal :
    ∃ (k : R2) (A : Matrix (Fin 2) (Fin 2) R2),
      IsIdempotentElem k ∧ IsLeftKOrthogonal k (k • A) ∧ ¬ IsLeftKOrthogonal k A := by
  obtain ⟨_, _, hK, hsmul, hnotL, _⟩ := r2_one_add_v_scalar_example
  exact ⟨1 + R2.v, !![0, 1; 1, 0], BooleanRing.isIdempotentElem _,
    hsmul.symm ▸ (isKOrthogonal_iff.mp hK).1, hnotL⟩

/-- `k • A` can be right `k`-orthogonal for idempotent `k` even when `A` is not right
`k`-orthogonal. -/
theorem exists_smul_isRightKOrthogonal_not_isRightKOrthogonal :
    ∃ (k : R2) (A : Matrix (Fin 2) (Fin 2) R2),
      IsIdempotentElem k ∧ IsRightKOrthogonal k (k • A) ∧ ¬ IsRightKOrthogonal k A := by
  obtain ⟨_, _, hK, hsmul, _, hnotR⟩ := r2_one_add_v_scalar_example
  exact ⟨1 + R2.v, !![0, 1; 1, 0], BooleanRing.isIdempotentElem _,
    hsmul.symm ▸ (isKOrthogonal_iff.mp hK).2, hnotR⟩

/-- Over a nonempty index type, `1 ∈ LO_ι(k, R)` iff `k = 1`. -/
theorem one_mem_leftKOrthogonalSet_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : R} : (1 : Matrix ι ι R) ∈ leftKOrthogonalSet k ι ↔ k = 1 := by
  rw [mem_leftKOrthogonalSet, isLeftKOrthogonal_iff, Matrix.transpose_one, one_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (one_smul R _).symm⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (by simpa using congrFun (congrFun h i) i : (1 : R) = k).symm

/-- Over a nonempty index type, `1 ∈ RO_ι(k, R)` iff `k = 1`. -/
theorem one_mem_rightKOrthogonalSet_iff {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : R} : (1 : Matrix ι ι R) ∈ rightKOrthogonalSet k ι ↔ k = 1 := by
  rw [mem_rightKOrthogonalSet, ← isLeftKOrthogonal_transpose_iff, Matrix.transpose_one,
    ← mem_leftKOrthogonalSet, one_mem_leftKOrthogonalSet_iff]

/-- For `k ≠ 1` and `[Nonempty ι]`, the identity matrix is not in `LO_ι(k, R)`. -/
theorem one_notMem_leftKOrthogonalSet {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : R} (hk : k ≠ 1) : (1 : Matrix ι ι R) ∉ leftKOrthogonalSet k ι :=
  mt one_mem_leftKOrthogonalSet_iff.mp hk

/-- For `k ≠ 1` and `[Nonempty ι]`, the identity matrix is not in `RO_ι(k, R)`. -/
theorem one_notMem_rightKOrthogonalSet {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : R} (hk : k ≠ 1) : (1 : Matrix ι ι R) ∉ rightKOrthogonalSet k ι :=
  mt one_mem_rightKOrthogonalSet_iff.mp hk

/-! ### 4. Example 3.9: $O_2(1, \mathbb{Z}_6) \le GL_2(\mathbb{Z}_6)$ -/

/-- The orthogonal group `O_2(1, ZMod 6)` has cardinality `16`. -/
theorem card_orthogonalGroup_fin_two_zmod6 :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 6)) = 16 := by
  let eRing : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
    ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)
  let eGrp := (orthogonalGroupMulEquiv eRing (Fin 2)).trans (orthogonalGroupProdMulEquiv (Fin 2))
  rw [Fintype.card_congr eGrp.toEquiv, Fintype.card_prod]
  have h2 : Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 2)) = 2 := by decide
  rw [h2, PlanarDistance.card_orthogonalGroup_fin_two_zmod_three]

/-- The units of `ZMod 6` are precisely `1` and `5`. -/
theorem isUnit_zmod6_iff (u : ZMod 6) : IsUnit u ↔ u = 1 ∨ u = 5 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, ?_⟩
  · subst hx; fin_cases x <;> decide
  · rintro (rfl | rfl); exacts [isUnit_one, ⟨⟨5, 5, by decide, by decide⟩, rfl⟩]

/-- Every matrix in `O_2(1, ZMod 6)` has determinant `1` or `5`. -/
theorem det_eq_one_or_five_of_mem_orthogonalGroup_zmod6
    {A : Matrix (Fin 2) (Fin 2) (ZMod 6)} (hA : A ∈ Matrix.orthogonalGroup (Fin 2) (ZMod 6)) :
    A.det = 1 ∨ A.det = 5 :=
  (by decide : ∀ d : ZMod 6, d ^ 2 = 1 → d = 1 ∨ d = 5) A.det
    (det_sq_eq_one_of_mem_orthogonalGroup hA)

/-- The general linear group `GL_2(ZMod 6)` has `288` elements. -/
theorem natCard_generalLinearGroup_fin_two_zmod6 :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 6)) = 288 :=
  CongruenceSubgroup.natCard_generalLinearGroup_fin_two_zmod_six

/-- The orthogonal subgroup `GLOrthogonal (Fin 2) (ZMod 6)` is not normal in
`GL (Fin 2) (ZMod 6)`. -/
theorem not_normal_glOrthogonal_fin_two_zmod6 :
    ¬ (TauCeti.GLOrthogonal (Fin 2) (ZMod 6)).Normal := by
  intro hN
  let u : Matrix.GeneralLinearGroup (Fin 2) (ZMod 6) :=
    ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩
  let g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 6) :=
    ⟨!![1, 1; 0, 1], !![1, 5; 0, 1], by decide, by decide⟩
  have hu : u ∈ TauCeti.GLOrthogonal (Fin 2) (ZMod 6) := by
    rw [TauCeti.GLOrthogonal.mem_iff]; decide
  have hconj := (TauCeti.GLOrthogonal.mem_iff).mp (hN.conj_mem u hu g)
  have hmat : ((g * u * g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) (ZMod 6)) :
      Matrix (Fin 2) (Fin 2) (ZMod 6)) = !![1, 0; 1, 5] := by decide
  rw [hmat] at hconj; revert hconj; decide

/-! ### 5. Disjointness dichotomy, transpose bijection (Eq. (4), Theorem 3.12), and Table 1 -/

/-- Over a nonempty index type, a matrix is left `k`-orthogonal for at most one scalar `k`. -/
theorem eq_of_isLeftKOrthogonal_of_isLeftKOrthogonal {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {k k' : R} {A : Matrix ι ι R}
    (hk : IsLeftKOrthogonal k A) (hk' : IsLeftKOrthogonal k' A) : k = k' := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := (isLeftKOrthogonal_iff.mp hk).symm.trans (isLeftKOrthogonal_iff.mp hk')
  simpa using congrFun (congrFun h i) i

/-- Over a nonempty index type, a matrix is right `k`-orthogonal for at most one scalar `k`. -/
theorem eq_of_isRightKOrthogonal_of_isRightKOrthogonal {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {k k' : R} {A : Matrix ι ι R}
    (hk : IsRightKOrthogonal k A) (hk' : IsRightKOrthogonal k' A) : k = k' :=
  eq_of_isLeftKOrthogonal_of_isLeftKOrthogonal
    (isLeftKOrthogonal_transpose_iff.mpr hk) (isLeftKOrthogonal_transpose_iff.mpr hk')

/-- Over a nonempty index type, `LO_ι(k, R)` and `LO_ι(k', R)` are disjoint whenever `k ≠ k'`. -/
theorem disjoint_leftKOrthogonalSet {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k k' : R} (hkk' : k ≠ k') :
    Disjoint (leftKOrthogonalSet k ι) (leftKOrthogonalSet k' ι) :=
  Set.disjoint_left.mpr fun _ hA hA' ↦ hkk' (eq_of_isLeftKOrthogonal_of_isLeftKOrthogonal
    (mem_leftKOrthogonalSet.mp hA) (mem_leftKOrthogonalSet.mp hA'))

/-- Over a nonempty index type, `RO_ι(k, R)` and `RO_ι(k', R)` are disjoint whenever `k ≠ k'`. -/
theorem disjoint_rightKOrthogonalSet {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k k' : R} (hkk' : k ≠ k') :
    Disjoint (rightKOrthogonalSet k ι) (rightKOrthogonalSet k' ι) :=
  Set.disjoint_left.mpr fun _ hA hA' ↦ hkk' (eq_of_isRightKOrthogonal_of_isRightKOrthogonal
    (mem_rightKOrthogonalSet.mp hA) (mem_rightKOrthogonalSet.mp hA'))

/-- Over a nonempty index type, `LO_ι(k, R)` and `LO_ι(k', R)` are either disjoint or equal. -/
theorem leftKOrthogonalSet_inter_eq_empty_or_eq {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (k k' : R) :
    leftKOrthogonalSet k ι ∩ leftKOrthogonalSet k' ι = ∅ ∨
      leftKOrthogonalSet k ι = leftKOrthogonalSet k' ι :=
  (Classical.em (k = k')).elim (fun h ↦ Or.inr (h ▸ rfl))
    (fun h ↦ Or.inl (Set.disjoint_iff_inter_eq_empty.mp (disjoint_leftKOrthogonalSet h)))

/-- Over a nonempty index type, `RO_ι(k, R)` and `RO_ι(k', R)` are either disjoint or equal. -/
theorem rightKOrthogonalSet_inter_eq_empty_or_eq {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] [Nonempty ι] (k k' : R) :
    rightKOrthogonalSet k ι ∩ rightKOrthogonalSet k' ι = ∅ ∨
      rightKOrthogonalSet k ι = rightKOrthogonalSet k' ι :=
  (Classical.em (k = k')).elim (fun h ↦ Or.inr (h ▸ rfl))
    (fun h ↦ Or.inl (Set.disjoint_iff_inter_eq_empty.mp (disjoint_rightKOrthogonalSet h)))

/-- Matrix transpose defines a bijection `LO_ι(k, R) ≃ RO_ι(k, R)`. -/
def transposeLeftRightEquiv {R : Type*} [CommRing R] (k : R) (ι : Type*) [Fintype ι]
    [DecidableEq ι] : leftKOrthogonalSet k ι ≃ rightKOrthogonalSet k ι where
  toFun A := ⟨A.1ᵀ, mem_rightKOrthogonalSet.mpr
    (isRightKOrthogonal_transpose_iff.mpr (mem_leftKOrthogonalSet.mp A.2))⟩
  invFun B := ⟨B.1ᵀ, mem_leftKOrthogonalSet.mpr
    (isLeftKOrthogonal_transpose_iff.mpr (mem_rightKOrthogonalSet.mp B.2))⟩
  left_inv A := Subtype.ext (Matrix.transpose_transpose A.1)
  right_inv B := Subtype.ext (Matrix.transpose_transpose B.1)

@[simp]
theorem coe_transposeLeftRightEquiv_apply {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (k : R) (A : leftKOrthogonalSet k ι) :
    (transposeLeftRightEquiv k ι A : Matrix ι ι R) = A.1ᵀ := by simp [transposeLeftRightEquiv]

@[simp]
theorem coe_transposeLeftRightEquiv_symm_apply {R ι : Type*} [CommRing R] [Fintype ι]
    [DecidableEq ι] (k : R) (B : rightKOrthogonalSet k ι) :
    ((transposeLeftRightEquiv k ι).symm B : Matrix ι ι R) = B.1ᵀ := by
  simp [transposeLeftRightEquiv]

/-- `LO_ι(k, R)` and `RO_ι(k, R)` have equal finite cardinality. -/
theorem card_leftKOrthogonalSet_eq_card_rightKOrthogonalSet {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (k : R)
    [Fintype (leftKOrthogonalSet k ι)] [Fintype (rightKOrthogonalSet k ι)] :
    Fintype.card (leftKOrthogonalSet k ι) = Fintype.card (rightKOrthogonalSet k ι) :=
  Fintype.card_congr (transposeLeftRightEquiv k ι)

private lemma eq_set8_of_card_eq {P : Set (Matrix (Fin 2) (Fin 2) R2)} [Fintype P]
    (a0 a1 a2 a3 a4 a5 a6 a7 : Matrix (Fin 2) (Fin 2) R2)
    (hmem : ∀ i : Fin 8, ![a0, a1, a2, a3, a4, a5, a6, a7] i ∈ P)
    (hinj : Function.Injective fun i : Fin 8 ↦
      ((![a0, a1, a2, a3, a4, a5, a6, a7] i 0 0, ![a0, a1, a2, a3, a4, a5, a6, a7] i 0 1),
       (![a0, a1, a2, a3, a4, a5, a6, a7] i 1 0, ![a0, a1, a2, a3, a4, a5, a6, a7] i 1 1)))
    (hcard : Fintype.card P = 8) : P = {a0, a1, a2, a3, a4, a5, a6, a7} := by
  let f : Fin 8 → P := fun i ↦ ⟨![a0, a1, a2, a3, a4, a5, a6, a7] i, hmem i⟩
  have hfinj : Function.Injective f := fun i j hij ↦
    hinj (congrArg (fun M ↦ ((M 0 0, M 0 1), (M 1 0, M 1 1))) (congrArg Subtype.val hij))
  have hfbi := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hcard]⟩
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hfbi.2 ⟨x, hx⟩
    have hxi : ![a0, a1, a2, a3, a4, a5, a6, a7] i = x := congrArg Subtype.val hi
    fin_cases i <;> simp_all
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hmem 0, hmem 1, hmem 2, hmem 3, hmem 4, hmem 5, hmem 6, hmem 7]

/-- Cardinality of `LO_2(1 + v, R2)` is `8`. -/
theorem card_leftKOrthogonalSet_r2_one_add_v :
    Fintype.card (leftKOrthogonalSet (1 + R2.v) (Fin 2)) = 8 := by rw [R2.v_eq_omega]; decide

/-- Explicit enumeration of the 8 matrices in `LO_2(1 + v, R2)`. -/
theorem leftKOrthogonalSet_r2_one_add_v_eq :
    leftKOrthogonalSet (1 + R2.v) (Fin 2) =
      {!![1 + R2.v, 0; 0, 1 + R2.v], !![1, R2.v; R2.v, 1],
       !![0, 1 + R2.v; 1 + R2.v, 0], !![R2.v, 1; 1, R2.v],
       !![1, 0; R2.v, 1 + R2.v], !![R2.v, 1 + R2.v; 1, 0],
       !![0, 1; 1 + R2.v, R2.v], !![1 + R2.v, R2.v; 0, 1]} := by
  refine eq_set8_of_card_eq _ _ _ _ _ _ _ _ ?_ ?_ card_leftKOrthogonalSet_r2_one_add_v
  · intro i; fin_cases i <;>
      (rw [mem_leftKOrthogonalSet, isLeftKOrthogonal_iff, R2.v_eq_omega]; decide)
  · rw [R2.v_eq_omega]; decide

/-- `LO_2(1 + v, R2)` and `LO_2(v, R2)` are disjoint. -/
theorem leftKOrthogonalSet_r2_one_add_v_inter_v_eq_empty :
    leftKOrthogonalSet (1 + R2.v) (Fin 2) ∩ leftKOrthogonalSet R2.v (Fin 2) = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp (disjoint_leftKOrthogonalSet r2_one_add_v_ne_v)

/-- Cardinalities `|LO_2(v, R2)| = 8`, `|RO_2(v, R2)| = 8`, and `|O_2(v, R2)| = 4`. -/
theorem card_table1_r2_v :
    Fintype.card (leftKOrthogonalSet R2.v (Fin 2)) = 8 ∧
      Fintype.card (rightKOrthogonalSet R2.v (Fin 2)) = 8 ∧
      Fintype.card (twoSidedKOrthogonalSet R2.v (Fin 2)) = 4 := by
  rw [R2.v_eq_omega]; exact ⟨by decide, by decide, by decide⟩

/-- Every matrix in `LO_2(v, R2)` or `RO_2(v, R2)` has determinant `v`. -/
theorem det_eq_v_of_mem_leftOrRight_r2_v {A : Matrix (Fin 2) (Fin 2) R2}
    (h : A ∈ leftKOrthogonalSet R2.v (Fin 2) ∨ A ∈ rightKOrthogonalSet R2.v (Fin 2)) :
    A.det = R2.v :=
  h.elim (fun hL ↦ det_eq_of_isLeftKOrthogonal_of_booleanRing (mem_leftKOrthogonalSet.mp hL))
    (fun hR ↦ det_eq_of_isRightKOrthogonal_of_booleanRing (mem_rightKOrthogonalSet.mp hR))

/-- Explicit enumeration of `LO_2(v, R2)`. -/
theorem leftKOrthogonalSet_r2_v_eq :
    leftKOrthogonalSet R2.v (Fin 2) =
      {!![R2.v, 0; 0, R2.v], !![1, 1 + R2.v; 1 + R2.v, 1],
       !![0, R2.v; R2.v, 0], !![1 + R2.v, 1; 1, 1 + R2.v],
       !![1, 0; 1 + R2.v, R2.v], !![R2.v, 1 + R2.v; 0, 1],
       !![0, 1; R2.v, 1 + R2.v], !![1 + R2.v, R2.v; 1, 0]} := by
  refine eq_set8_of_card_eq _ _ _ _ _ _ _ _ ?_ ?_ card_table1_r2_v.1
  · intro i; fin_cases i <;>
      (rw [mem_leftKOrthogonalSet, isLeftKOrthogonal_iff, R2.v_eq_omega]; decide)
  · rw [R2.v_eq_omega]; decide

/-- Explicit enumeration of `RO_2(v, R2)`. -/
theorem rightKOrthogonalSet_r2_v_eq :
    rightKOrthogonalSet R2.v (Fin 2) =
      {!![R2.v, 0; 0, R2.v], !![1, 1 + R2.v; 1 + R2.v, 1],
       !![0, R2.v; R2.v, 0], !![1 + R2.v, 1; 1, 1 + R2.v],
       !![1, 1 + R2.v; 0, R2.v], !![R2.v, 0; 1 + R2.v, 1],
       !![0, R2.v; 1, 1 + R2.v], !![1 + R2.v, 1; R2.v, 0]} := by
  refine eq_set8_of_card_eq _ _ _ _ _ _ _ _ ?_ ?_ card_table1_r2_v.2.1
  · intro i; fin_cases i <;>
      (rw [mem_rightKOrthogonalSet, isRightKOrthogonal_iff, R2.v_eq_omega]; decide)
  · rw [R2.v_eq_omega]; decide

/-- `LO_2(v, R2) ≠ RO_2(v, R2)`. -/
theorem leftKOrthogonalSet_r2_v_ne_rightKOrthogonalSet_r2_v :
    leftKOrthogonalSet R2.v (Fin 2) ≠ rightKOrthogonalSet R2.v (Fin 2) := by
  intro h
  have hmem : (!![R2.v, 0; 1 + R2.v, 1] : Matrix (Fin 2) (Fin 2) R2) ∈
      rightKOrthogonalSet R2.v (Fin 2) :=
    mem_rightKOrthogonalSet.mpr isRightKOrthogonal_r2_v_asymEx
  rw [← h, mem_leftKOrthogonalSet] at hmem
  exact not_isLeftKOrthogonal_r2_v_asymEx hmem

/-! ### 6. Proposition 3.13, $O_2(k, \mathcal{R}_2)$, `IsKleinFour`, and $\mathbb{F}_2$ -/

/-- Over any Boolean ring `B`, a `2 × 2` matrix is two-sided `k`-orthogonal iff it is circulant
symmetric `!![a, b; b, a]` with `a + b = k`. -/
theorem isKOrthogonal_booleanRing_fin_two_iff {B : Type*} [BooleanRing B] (k : B)
    (A : Matrix (Fin 2) (Fin 2) B) :
    IsKOrthogonal k A ↔ ∃ a b : B, a + b = k ∧ A = !![a, b; b, a] := by
  rw [isKOrthogonal_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨hL, hR⟩
    rw [isLeftKOrthogonal_iff] at hL; rw [isRightKOrthogonal_iff] at hR
    have hac : A 0 0 + A 1 0 = k := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, BooleanRing.mul_self] using
        congrFun (congrFun hL 0) 0
    have hbd : A 0 1 + A 1 1 = k := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, BooleanRing.mul_self] using
        congrFun (congrFun hL 1) 1
    have hab : A 0 0 + A 0 1 = k := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, BooleanRing.mul_self] using
        congrFun (congrFun hR 0) 0
    have hcb : A 1 0 = A 0 1 := by
      calc A 1 0 = (A 0 0 + A 0 0) + A 1 0 := by rw [BooleanRing.add_self, zero_add]
        _ = A 0 0 + (A 0 0 + A 0 1) := by rw [add_assoc, hac, hab]
        _ = A 0 1 := by rw [← add_assoc, BooleanRing.add_self, zero_add]
    have hda : A 1 1 = A 0 0 := by
      calc A 1 1 = (A 0 1 + A 0 1) + A 1 1 := by rw [BooleanRing.add_self, zero_add]
        _ = A 0 1 + (A 0 1 + A 0 0) := by rw [add_assoc, hbd, ← hab, add_comm (A 0 0)]
        _ = A 0 0 := by rw [← add_assoc, BooleanRing.add_self, zero_add]
    exact ⟨A 0 0, A 0 1, hab, Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [hcb, hda]⟩
  · rintro ⟨a, b, rfl, rfl⟩
    rw [isLeftKOrthogonal_iff, isRightKOrthogonal_iff]
    have hmul : (!![a, b; b, a] : Matrix (Fin 2) (Fin 2) B) * !![a, b; b, a] =
        (a + b) • (1 : Matrix (Fin 2) (Fin 2) B) := Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, BooleanRing.mul_self, BooleanRing.mul_add_mul,
          add_comm]
    have htr : (!![a, b; b, a] : Matrix (Fin 2) (Fin 2) B)ᵀ = !![a, b; b, a] :=
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
    rw [htr, hmul]; exact ⟨rfl, rfl⟩

/-- Over `R2`, `A` is two-sided `k`-orthogonal iff `A = !![a, b; b, a]` with `a + b = k`. -/
theorem isKOrthogonal_r2_fin_two_iff (k : R2) (A : Matrix (Fin 2) (Fin 2) R2) :
    IsKOrthogonal k A ↔ ∃ a b : R2, a + b = k ∧ A = !![a, b; b, a] :=
  isKOrthogonal_booleanRing_fin_two_iff k A

/-- `|O_2(k, R2)| = 4` for every `k : R2`. -/
theorem card_twoSidedKOrthogonalSet_r2_fin_two (k : R2) :
    Fintype.card (twoSidedKOrthogonalSet k (Fin 2)) = 4 := by
  have heq : R2 ≃ twoSidedKOrthogonalSet k (Fin 2) :=
    { toFun := fun a ↦ ⟨!![a, a + k; a + k, a], mem_twoSidedKOrthogonalSet.mpr
        ((isKOrthogonal_r2_fin_two_iff k _).mpr ⟨a, a + k, by
          rw [← add_assoc, BooleanRing.add_self, zero_add], rfl⟩)⟩
      invFun := fun A ↦ A.1 0 0
      left_inv := fun _ ↦ rfl
      right_inv := fun A ↦ Subtype.ext (by
        obtain ⟨a, b, hab, hA⟩ :=
          (isKOrthogonal_r2_fin_two_iff k A.1).mp (mem_twoSidedKOrthogonalSet.mp A.2)
        have ha : A.1 0 0 = a := by rw [hA]; rfl
        have hb : a + k = b := by rw [← hab, ← add_assoc, BooleanRing.add_self, zero_add]
        dsimp; rw [ha, hb, hA]) }
  rw [← Fintype.card_congr heq, card_R2]

private lemma r2_cases (x : R2) : x = 0 ∨ x = 1 ∨ x = R2.v ∨ x = 1 + R2.v := by
  rw [R2.v_eq_omega]; rcases x with ⟨a, b⟩; fin_cases a <;> fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (by ext <;> decide)))

private lemma twoSidedKOrthogonalSet_r2_eq_four (k : R2) :
    twoSidedKOrthogonalSet k (Fin 2) =
      {!![0, k; k, 0], !![1, 1 + k; 1 + k, 1],
       !![R2.v, R2.v + k; R2.v + k, R2.v],
       !![1 + R2.v, 1 + R2.v + k; 1 + R2.v + k, 1 + R2.v]} := by
  ext A; rw [mem_twoSidedKOrthogonalSet, isKOrthogonal_r2_fin_two_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, rfl⟩
    have hb : b = a + k := by rw [← hab, ← add_assoc, BooleanRing.add_self, zero_add]
    subst hb; rcases r2_cases a with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, k, zero_add k, rfl⟩
    · exact ⟨1, 1 + k, by rw [← add_assoc, BooleanRing.add_self, zero_add], rfl⟩
    · exact ⟨R2.v, R2.v + k, by rw [← add_assoc, BooleanRing.add_self, zero_add], rfl⟩
    · exact ⟨1 + R2.v, 1 + R2.v + k, by rw [← add_assoc, BooleanRing.add_self, zero_add], rfl⟩

/-- Explicit set `O_2(0, R2)`. -/
theorem twoSidedKOrthogonalSet_r2_zero_eq :
    twoSidedKOrthogonalSet (0 : R2) (Fin 2) =
      {!![0, 0; 0, 0], !![1, 1; 1, 1], !![R2.v, R2.v; R2.v, R2.v],
       !![1 + R2.v, 1 + R2.v; 1 + R2.v, 1 + R2.v]} := by
  simpa using twoSidedKOrthogonalSet_r2_eq_four 0

/-- Explicit set `O_2(1, R2)`. -/
theorem twoSidedKOrthogonalSet_r2_one_eq :
    twoSidedKOrthogonalSet (1 : R2) (Fin 2) =
      {!![1, 0; 0, 1], !![0, 1; 1, 0], !![R2.v, 1 + R2.v; 1 + R2.v, R2.v],
       !![1 + R2.v, R2.v; R2.v, 1 + R2.v]} := by
  rw [twoSidedKOrthogonalSet_r2_eq_four 1]
  have h1 : (1 : R2) + 1 = 0 := BooleanRing.add_self 1
  have h2 : R2.v + 1 = 1 + R2.v := add_comm _ _
  have h3 : 1 + R2.v + 1 = R2.v := by rw [add_right_comm, BooleanRing.add_self, zero_add]
  rw [h1, h2, h3]; ext A; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Explicit set `O_2(v, R2)`. -/
theorem twoSidedKOrthogonalSet_r2_v_eq :
    twoSidedKOrthogonalSet R2.v (Fin 2) =
      {!![R2.v, 0; 0, R2.v], !![1, 1 + R2.v; 1 + R2.v, 1],
       !![0, R2.v; R2.v, 0], !![1 + R2.v, 1; 1, 1 + R2.v]} := by
  rw [twoSidedKOrthogonalSet_r2_eq_four R2.v]
  have h1 : R2.v + R2.v = 0 := BooleanRing.add_self R2.v
  have h2 : 1 + R2.v + R2.v = 1 := by rw [add_assoc, BooleanRing.add_self, add_zero]
  rw [h1, h2]; ext A; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Explicit set `O_2(1 + v, R2)` (whose fourth element with `a + b = 1 + v` is
`!![v, 1; 1, v]`). -/
theorem twoSidedKOrthogonalSet_r2_one_add_v_eq :
    twoSidedKOrthogonalSet (1 + R2.v) (Fin 2) =
      {!![1 + R2.v, 0; 0, 1 + R2.v], !![1, R2.v; R2.v, 1],
       !![0, 1 + R2.v; 1 + R2.v, 0], !![R2.v, 1; 1, R2.v]} := by
  rw [twoSidedKOrthogonalSet_r2_eq_four (1 + R2.v)]
  have h1 : (1 : R2) + (1 + R2.v) = R2.v := by rw [← add_assoc, BooleanRing.add_self, zero_add]
  have h2 : R2.v + (1 + R2.v) = 1 := by
    rw [add_comm R2.v (1 + R2.v), add_assoc, BooleanRing.add_self, add_zero]
  have h3 : (1 + R2.v) + (1 + R2.v) = 0 := BooleanRing.add_self (1 + R2.v)
  rw [h1, h2, h3]; ext A; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- `O_2(k, R2)` is obtained by translating `O_2(0, R2)` by `k • !![0, 1; 1, 0]`. -/
theorem twoSidedKOrthogonalSet_r2_eq_image_add_reversal (k : R2) :
    twoSidedKOrthogonalSet k (Fin 2) =
      (fun X ↦ X + k • !![(0 : R2), 1; 1, 0]) '' twoSidedKOrthogonalSet (0 : R2) (Fin 2) := by
  ext A; simp only [Set.mem_image, mem_twoSidedKOrthogonalSet, isKOrthogonal_r2_fin_two_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, hab, rfl⟩
    have hb : b = a + k := by rw [← hab, ← add_assoc, BooleanRing.add_self, zero_add]
    subst hb
    exact ⟨!![a, a; a, a], ⟨a, a, BooleanRing.add_self a, rfl⟩,
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩
  · rintro ⟨X, ⟨a, b, hab, rfl⟩, rfl⟩
    rw [BooleanRing.add_eq_zero'] at hab; subst hab
    exact ⟨a, a + k, by rw [← add_assoc, BooleanRing.add_self, zero_add],
      Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

/-- `O_2(1, R2)` (`Matrix.orthogonalGroup (Fin 2) R2`) is a Klein-4 group. -/
theorem isKleinFour_orthogonalGroup_r2_fin_two :
    IsKleinFour (Matrix.orthogonalGroup (Fin 2) R2) where
  card_four := by
    rw [Nat.card_eq_fintype_card]
    have heq : twoSidedKOrthogonalSet (1 : R2) (Fin 2) ≃ Matrix.orthogonalGroup (Fin 2) R2 :=
      Equiv.subtypeEquivRight fun _ ↦ by rw [mem_twoSidedKOrthogonalSet, isKOrthogonal_one_iff]
    rw [← Fintype.card_congr heq, card_twoSidedKOrthogonalSet_r2_fin_two]
  exponent_two := by
    have hdvd : Monoid.exponent (Matrix.orthogonalGroup (Fin 2) R2) ∣ 2 := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; intro g
      obtain ⟨a, b, _, hA⟩ :=
        (isKOrthogonal_r2_fin_two_iff 1 g.1).mp (isKOrthogonal_one_iff.mpr g.2)
      have hsym : g.1ᵀ = g.1 := by
        rw [hA]; exact Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
      apply Subtype.ext
      calc (g ^ 2).1 = g.1 * g.1 := by rw [sq]; rfl
        _ = g.1 * g.1ᵀ := by rw [hsym]
        _ = 1 := (isRightKOrthogonal_iff.mp (isRightKOrthogonal_one_iff.mpr g.2)).trans
            (one_smul _ _)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exfalso
      have hall := Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (by rw [h1] :
        Monoid.exponent (Matrix.orthogonalGroup (Fin 2) R2) ∣ 1)
      let g₀ : Matrix.orthogonalGroup (Fin 2) R2 :=
        ⟨!![0, 1; 1, 0], by rw [Matrix.mem_orthogonalGroup_iff]; decide⟩
      have hg₀ : g₀ = 1 := by simpa using hall g₀
      exact zero_ne_one (by rw [hg₀]; rfl : (g₀.1 : Matrix (Fin 2) (Fin 2) R2) 0 0 = 1)
    · exact h2

/-- Explicit enumeration, cardinalities, and inequality of `LO_2(0, ZMod 2)`, `RO_2(0, ZMod 2)`,
and `O_2(0, ZMod 2)`. -/
theorem zmod2_zero_semigroups_fin_two :
    leftKOrthogonalSet (0 : ZMod 2) (Fin 2) =
        {!![0, 0; 0, 0], !![1, 1; 1, 1], !![0, 1; 0, 1], !![1, 0; 1, 0]} ∧
      rightKOrthogonalSet (0 : ZMod 2) (Fin 2) =
        {!![0, 0; 0, 0], !![1, 1; 1, 1], !![0, 0; 1, 1], !![1, 1; 0, 0]} ∧
      twoSidedKOrthogonalSet (0 : ZMod 2) (Fin 2) = {!![0, 0; 0, 0], !![1, 1; 1, 1]} ∧
      Fintype.card (leftKOrthogonalSet (0 : ZMod 2) (Fin 2)) = 4 ∧
      Fintype.card (rightKOrthogonalSet (0 : ZMod 2) (Fin 2)) = 4 ∧
      Fintype.card (twoSidedKOrthogonalSet (0 : ZMod 2) (Fin 2)) = 2 ∧
      leftKOrthogonalSet (0 : ZMod 2) (Fin 2) ≠ rightKOrthogonalSet (0 : ZMod 2) (Fin 2) := by
  refine ⟨?_, ?_, ?_, by decide, by decide, by decide, ?_⟩
  · ext A; simp only [mem_leftKOrthogonalSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert A; decide
  · ext A; simp only [mem_rightKOrthogonalSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert A; decide
  · ext A; simp only [mem_twoSidedKOrthogonalSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    revert A; decide
  · intro h
    have hmem : (!![0, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
        leftKOrthogonalSet (0 : ZMod 2) (Fin 2) := by rw [mem_leftKOrthogonalSet]; decide
    rw [h, mem_rightKOrthogonalSet] at hmem; revert hmem; decide

/-! ### 7. Theorem 3.16, Corollary 3.17, and repaired group converse (`main.tex:191-205`) -/

section GroupCharacterization

variable {R : Type*} [CommRing R]

/-- `LO_ι(1, R)` coincides with the underlying set of `Matrix.orthogonalGroup ι R`. -/
@[simp]
theorem leftKOrthogonalSet_one_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSet (1 : R) ι = (Matrix.orthogonalGroup ι R : Set (Matrix ι ι R)) := by
  ext A; rw [SetLike.mem_coe, mem_leftKOrthogonalSet, isLeftKOrthogonal_one_iff]

/-- `RO_ι(1, R)` coincides with the underlying set of `Matrix.orthogonalGroup ι R`. -/
@[simp]
theorem rightKOrthogonalSet_one_eq (ι : Type*) [Fintype ι] [DecidableEq ι] :
    rightKOrthogonalSet (1 : R) ι = (Matrix.orthogonalGroup ι R : Set (Matrix ι ι R)) := by
  ext A; rw [SetLike.mem_coe, mem_rightKOrthogonalSet, isRightKOrthogonal_one_iff]

/-- `LO_ι(1, R) = RO_ι(1, R)`. -/
theorem leftKOrthogonalSet_one_eq_rightKOrthogonalSet_one (ι : Type*) [Fintype ι]
    [DecidableEq ι] : leftKOrthogonalSet (1 : R) ι = rightKOrthogonalSet (1 : R) ι := by
  rw [leftKOrthogonalSet_one_eq, rightKOrthogonalSet_one_eq]

/-- Multiplicative isomorphism identifying `LO_ι(1, R)` with `Matrix.orthogonalGroup ι R`. -/
def leftKOrthogonalOneMulEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    leftKOrthogonalSubsemigroup (1 : R) IsIdempotentElem.one ι ≃* Matrix.orthogonalGroup ι R where
  toFun A := ⟨A.1, isLeftKOrthogonal_one_iff.mp (mem_leftKOrthogonalSubsemigroup.mp A.2)⟩
  invFun B := ⟨B.1, mem_leftKOrthogonalSubsemigroup.mpr (isLeftKOrthogonal_one_iff.mpr B.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Multiplicative isomorphism identifying `RO_ι(1, R)` with `Matrix.orthogonalGroup ι R`. -/
def rightKOrthogonalOneMulEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    rightKOrthogonalSubsemigroup (1 : R) IsIdempotentElem.one ι ≃* Matrix.orthogonalGroup ι R where
  toFun A := ⟨A.1, isRightKOrthogonal_one_iff.mp (mem_rightKOrthogonalSubsemigroup.mp A.2)⟩
  invFun B := ⟨B.1, mem_rightKOrthogonalSubsemigroup.mpr (isRightKOrthogonal_one_iff.mpr B.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Over `[Nonempty ι]`, if the identity matrix `1` belongs to `O_ι(k, R)`, then `k = 1`. -/
theorem eq_one_of_one_mem_twoSidedKOrthogonalSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : R} (h1 : (1 : Matrix ι ι R) ∈ twoSidedKOrthogonalSet k ι) : k = 1 :=
  one_mem_leftKOrthogonalSet_iff.mp
    (mem_leftKOrthogonalSet.mpr (isKOrthogonal_iff.mp (mem_twoSidedKOrthogonalSet.mp h1)).1)

/-- Over `[Nonempty ι]`, if `k` is idempotent and `O_ι(k, R)` contains at least one invertible
matrix (`IsUnit A`), then `k = 1`. -/
theorem eq_one_of_exists_isUnit_mem_twoSidedKOrthogonalSet {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {k : R} (hk : IsIdempotentElem k)
    (h : ∃ A ∈ twoSidedKOrthogonalSet k ι, IsUnit A) : k = 1 := by
  obtain ⟨A, hA, hUnit⟩ := h
  have hdet : A.det ^ 2 = k := by
    rw [det_sq_eq_pow_of_isLeftKOrthogonal
      (isKOrthogonal_iff.mp (mem_twoSidedKOrthogonalSet.mp hA)).1]
    exact hk.pow_eq (Fintype.card_ne_zero (α := ι))
  obtain ⟨u, rfl⟩ : IsUnit k := hdet ▸ ((Matrix.isUnit_iff_isUnit_det A).mp hUnit).pow 2
  exact congrArg Units.val (mul_left_cancel (Units.ext (by simpa using hk.eq) : u * u = u * 1))

/-- Over `[Nonempty ι]`, if `O_ι(k, R)` equals the underlying matrix set of a subgroup
`H ≤ GL_ι(R)`, then `k = 1`. -/
theorem eq_one_of_twoSidedKOrthogonalSet_eq_subgroup_gl {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {k : R} (H : Subgroup (Matrix.GeneralLinearGroup ι R))
    (hH : twoSidedKOrthogonalSet k ι =
      (fun g : Matrix.GeneralLinearGroup ι R ↦ (g : Matrix ι ι R)) '' H) :
    k = 1 :=
  eq_one_of_one_mem_twoSidedKOrthogonalSet (ι := ι) (hH ▸ ⟨1, H.one_mem, rfl⟩)

end GroupCharacterization

end Papers.arxiv_2103_05592

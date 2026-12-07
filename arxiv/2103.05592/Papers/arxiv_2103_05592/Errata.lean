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
public import PaperLib.RingTheory.LocalRing.Semilocal.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2103_05592.Transport

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-!
# Source Discrepancy Witnesses and Counterexamples for `arXiv:2103.05592v2`

This module formalizes compiling witnesses on canonical carriers under standard Lean axioms for
four discrepancies identified in the compiled text of `arXiv:2103.05592v2`:

1. **Non-unit group identities in $O_n(k, R)$**: for $k = 0 \ne 1$ over $\mathbb{Z}_3$ ($n = 2$),
   $O_2(0, \mathbb{Z}_3)$ has cardinality $1$ and forms a trivial group; moreover, for
   $k = 3 \ne 1$ over the finite semi-local ring $\mathbb{Z}_6$ ($n = 2$), $O_2(3, \mathbb{Z}_6)$
   has cardinality $2$ and is isomorphic as a multiplicative semigroup to
   `Multiplicative (ZMod 2)` with group identity $3 I_2 \ne I_2$.
2. **Non-reduced finite semi-local rings in $|GL_n(R)|$ and $O_n(R)$ residue-field decompositions**:
   for $R = \mathbb{Z}_4 \times \mathbb{Z}_2$ (a finite semi-local ring with $2$ maximal ideals,
   both having residue field $\mathbb{F}_2$, and $J(R) \ne 0$), $|GL_2(R)| = 576 \ne 36$ and
   $|O_2(R)| = 32 \ne 4$.
3. **Non-reduced finite semi-local rings in $LO_n(k, R)$ residue-field decompositions**:
   for $R = \mathbb{Z}_4 \times \mathbb{Z}_2$ and idempotent $k = (0, 0) \ne 1$,
   $|LO_2((0, 0), R)| = 64 \ne 16$.
4. **Fourth matrix listed for $O_2(1 + v, \mathcal{R}_2)$**: over
   $\mathcal{R}_2 = \mathbb{F}_2 + v\mathbb{F}_2$ ($v^2 = v$),
   $\begin{bmatrix} 1 + v & 1 \\ 1 & 1 + v \end{bmatrix}$ lies in $O_2(v, \mathcal{R}_2)$ rather
   than $O_2(1 + v, \mathcal{R}_2)$, whereas the fourth element of $O_2(1 + v, \mathcal{R}_2)$ is
   $\begin{bmatrix} v & 1 \\ 1 & v \end{bmatrix}$.

## Main declarations

* `Papers.arxiv_2103_05592.erratum1_zero_zmod3`,
  `Papers.arxiv_2103_05592.erratum1ZMod6MulEquiv`,
  `Papers.arxiv_2103_05592.erratum1_three_zmod6`: trivial ($|O_2(0, \mathbb{Z}_3)| = 1$) and
  nontrivial ($|O_2(3, \mathbb{Z}_6)| = 2$) multiplicative group structures on $O_2(k, R)$ with
  $k \ne 1$.
* `Papers.arxiv_2103_05592.isSemilocalRing_zmod4_prod_zmod2`,
  `Papers.arxiv_2103_05592.natCard_maximalSpectrum_zmod4_prod_zmod2`,
  `Papers.arxiv_2103_05592.jacobson_zmod4_prod_zmod2_ne_bot`,
  `Papers.arxiv_2103_05592.residueField_zmod4_prod_zmod2_equiv`,
  `Papers.arxiv_2103_05592.erratum2_zmod4_prod_zmod2`,
  `Papers.arxiv_2103_05592.erratum2_prod_residueField_ne`: witness on
  $R = \mathbb{Z}_4 \times \mathbb{Z}_2$ showing $|GL_2(R)| = 576 \ne 36$ and
  $|O_2(R)| = 32 \ne 4$.
* `Papers.arxiv_2103_05592.erratum3_leftKOrthogonal_zmod4_prod_zmod2`,
  `Papers.arxiv_2103_05592.erratum3_prod_residueField_ne`: witness on
  $R = \mathbb{Z}_4 \times \mathbb{Z}_2$ showing $|LO_2((0, 0), R)| = 64 \ne 16$.
* `Papers.arxiv_2103_05592.erratum4_r2_one_add_v`,
  `Papers.arxiv_2103_05592.erratum4_twoSidedKOrthogonalSet_r2_one_add_v_eq`: corrected fourth
  element and full enumeration of $O_2(1 + v, \mathcal{R}_2)$.

## Source correspondence

* `main.tex` (`arXiv:2103.05592v2`), `main.tex:55-58`,
  `main.tex:181`, `main.tex:202-205`, `main.tex:211-218`, and `main.tex:226-233`.
  See `README.md#formalization-notes` for detailed commentary.
-/

public section

namespace Papers.arxiv_2103_05592

open Matrix
open PaperLib (IsSemilocalRing)

/-! ### 1. Tuple bridges for fast `2 × 2` matrix enumeration -/

section Mat2Bridges

private def mat2EquivTuple (R : Type*) :
    Matrix (Fin 2) (Fin 2) R ≃ (R × R) × (R × R) where
  toFun A := ((A 0 0, A 0 1), (A 1 0, A 1 1))
  invFun t := !![t.1.1, t.1.2; t.2.1, t.2.2]
  left_inv A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  right_inv t := by
    rcases t with ⟨⟨a, b⟩, ⟨c, d⟩⟩
    rfl

private def isLeftKOrth2Tuple {R : Type*} [CommRing R] (k : R)
    (t : (R × R) × (R × R)) : Prop :=
  t.1.1 * t.1.1 + t.2.1 * t.2.1 = k ∧
  t.1.1 * t.1.2 + t.2.1 * t.2.2 = 0 ∧
  t.1.2 * t.1.2 + t.2.2 * t.2.2 = k

private instance instDecidableIsLeftKOrth2Tuple {R : Type*} [CommRing R] [DecidableEq R] (k : R) :
    DecidablePred (isLeftKOrth2Tuple k) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def isTwoSidedKOrth2Tuple {R : Type*} [CommRing R] (k : R)
    (t : (R × R) × (R × R)) : Prop :=
  isLeftKOrth2Tuple k t ∧
  t.1.1 * t.1.1 + t.1.2 * t.1.2 = k ∧
  t.1.1 * t.2.1 + t.1.2 * t.2.2 = 0 ∧
  t.2.1 * t.2.1 + t.2.2 * t.2.2 = k

private instance instDecidableIsTwoSidedKOrth2Tuple {R : Type*} [CommRing R] [DecidableEq R]
    (k : R) : DecidablePred (isTwoSidedKOrth2Tuple k) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private lemma isLeftKOrthogonal_fin2_iff_tuple {R : Type*} [CommRing R] (k : R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    IsLeftKOrthogonal k A ↔ isLeftKOrth2Tuple k (mat2EquivTuple R A) := by
  rw [isLeftKOrthogonal_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2EquivTuple] using congrFun (congrFun h 0) 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2EquivTuple] using congrFun (congrFun h 0) 1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2EquivTuple] using congrFun (congrFun h 1) 1
  · rintro ⟨h00, h01, h11⟩
    simp only [mat2EquivTuple, Equiv.coe_fn_mk] at h00 h01 h11
    have h10 : A 0 1 * A 0 0 + A 1 1 * A 1 0 = 0 := by
      rw [mul_comm (A 0 1) (A 0 0), mul_comm (A 1 1) (A 1 0)]
      exact h01
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11

private lemma isKOrthogonal_fin2_iff_tuple {R : Type*} [CommRing R] (k : R)
    (A : Matrix (Fin 2) (Fin 2) R) :
    IsKOrthogonal k A ↔ isTwoSidedKOrth2Tuple k (mat2EquivTuple R A) := by
  rw [isKOrthogonal_iff, isLeftKOrthogonal_fin2_iff_tuple, isRightKOrthogonal_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2EquivTuple] using congrFun (congrFun h 0) 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2EquivTuple] using congrFun (congrFun h 0) 1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two, mat2EquivTuple] using congrFun (congrFun h 1) 1
  · rintro ⟨h00, h01, h11⟩
    simp only [mat2EquivTuple, Equiv.coe_fn_mk] at h00 h01 h11
    have h10 : A 1 0 * A 0 0 + A 1 1 * A 0 1 = 0 := by
      rw [mul_comm (A 1 0) (A 0 0), mul_comm (A 1 1) (A 0 1)]
      exact h01
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h01
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h10
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h11

/-- Finite enumeration instance for `LO_ι(k, R)` over a finite decidable commutative ring. -/
instance instFintypeLeftKOrthogonalSubsemigroup {R ι : Type*} [CommRing R] [DecidableEq R]
    [Fintype R] [Fintype ι] [DecidableEq ι] (k : R) (hk : IsIdempotentElem k) :
    Fintype (leftKOrthogonalSubsemigroup k hk ι) :=
  Fintype.ofEquiv {A : Matrix ι ι R // IsLeftKOrthogonal k A}
    ⟨fun x ↦ ⟨x.1, mem_leftKOrthogonalSubsemigroup.mpr x.2⟩,
     fun x ↦ ⟨x.1, mem_leftKOrthogonalSubsemigroup.mp x.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite enumeration instance for `O_ι(k, R)` over a finite decidable commutative ring. -/
instance instFintypeTwoSidedKOrthogonalSubsemigroup {R ι : Type*} [CommRing R] [DecidableEq R]
    [Fintype R] [Fintype ι] [DecidableEq ι] (k : R) (hk : IsIdempotentElem k) :
    Fintype (twoSidedKOrthogonalSubsemigroup k hk ι) :=
  Fintype.ofEquiv {A : Matrix ι ι R // IsKOrthogonal k A}
    ⟨fun x ↦ ⟨x.1, mem_twoSidedKOrthogonalSubsemigroup.mpr x.2⟩,
     fun x ↦ ⟨x.1, mem_twoSidedKOrthogonalSubsemigroup.mp x.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma card_leftSubsemigroup_fin2_eq {R : Type*} [CommRing R] [DecidableEq R] [Fintype R]
    (k : R) (hk : IsIdempotentElem k) :
    Fintype.card (leftKOrthogonalSubsemigroup k hk (Fin 2)) =
      Fintype.card {t : (R × R) × (R × R) // isLeftKOrth2Tuple k t} :=
  Fintype.card_congr ((Equiv.subtypeEquiv (mat2EquivTuple R) fun A ↦
    mem_leftKOrthogonalSubsemigroup.trans (isLeftKOrthogonal_fin2_iff_tuple k A)))

private lemma card_twoSidedSubsemigroup_fin2_eq {R : Type*} [CommRing R] [DecidableEq R]
    [Fintype R] (k : R) (hk : IsIdempotentElem k) :
    Fintype.card (twoSidedKOrthogonalSubsemigroup k hk (Fin 2)) =
      Fintype.card {t : (R × R) × (R × R) // isTwoSidedKOrth2Tuple k t} :=
  Fintype.card_congr ((Equiv.subtypeEquiv (mat2EquivTuple R) fun A ↦
    mem_twoSidedKOrthogonalSubsemigroup.trans (isKOrthogonal_fin2_iff_tuple k A)))

private lemma card_orthogonalGroup_fin2_eq {R : Type*} [CommRing R] [DecidableEq R] [Fintype R] :
    Fintype.card (Matrix.orthogonalGroup (Fin 2) R) =
      Fintype.card {t : (R × R) × (R × R) // isLeftKOrth2Tuple (1 : R) t} :=
  Fintype.card_congr ((Equiv.subtypeEquiv (mat2EquivTuple R) fun A ↦
    (isLeftKOrthogonal_one_iff (A := A)).symm.trans (isLeftKOrthogonal_fin2_iff_tuple 1 A)))

end Mat2Bridges

/-! ### 2. Erratum 1: Group structures on `O₂(k, R)` with `k ≠ 1` -/

section Erratum1

/-- Over `ZMod 3`, `O₂(0, ZMod 3)` has cardinality `1` and forms a group under matrix
multiplication with scalar `k = 0 ≠ 1`. -/
theorem erratum1_zero_zmod3 :
    (0 : ZMod 3) ≠ 1 ∧
    Fintype.card (twoSidedKOrthogonalSubsemigroup (0 : ZMod 3) IsIdempotentElem.zero (Fin 2)) =
      1 ∧
    ∃ inst : Group (twoSidedKOrthogonalSubsemigroup (0 : ZMod 3) IsIdempotentElem.zero (Fin 2)),
      inst.toSemigroup = MulMemClass.toSemigroup _ := by
  have hcard :
      Fintype.card (twoSidedKOrthogonalSubsemigroup (0 : ZMod 3) IsIdempotentElem.zero (Fin 2)) =
        1 := by
    rw [card_twoSidedSubsemigroup_fin2_eq]
    decide
  have hsub :
      Subsingleton (twoSidedKOrthogonalSubsemigroup (0 : ZMod 3) IsIdempotentElem.zero (Fin 2)) :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard)
  let z0 : twoSidedKOrthogonalSubsemigroup (0 : ZMod 3) IsIdempotentElem.zero (Fin 2) :=
    ⟨0, by
      rw [mem_twoSidedKOrthogonalSubsemigroup]
      simpa using isKOrthogonal_smul_one (ι := Fin 2)
        (IsIdempotentElem.zero : IsIdempotentElem (0 : ZMod 3))⟩
  let e : twoSidedKOrthogonalSubsemigroup (0 : ZMod 3) IsIdempotentElem.zero (Fin 2) ≃*
      Multiplicative (ZMod 1) :=
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ z0
      left_inv := fun _ ↦ hsub.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ rfl }
  exact ⟨by decide, hcard, ⟨e.group, Semigroup.ext (funext fun x ↦ funext fun y ↦ by
    change e.symm (e x * e y) = x * y
    rw [← map_mul, e.symm_apply_apply])⟩⟩

/-- `(3 : ZMod 6)` is idempotent in `ZMod 6`. -/
theorem isIdempotentElem_three_zmod6 : IsIdempotentElem (3 : ZMod 6) := by
  rw [IsIdempotentElem]
  decide

private lemma isTwoSidedKOrth2Tuple_one_zmod2_cases :
    ∀ t : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2),
      isTwoSidedKOrth2Tuple (1 : ZMod 2) t ↔
        t = ((1, 0), (0, 1)) ∨ t = ((0, 1), (1, 0)) := by
  decide

private lemma isTwoSidedKOrth2Tuple_zero_zmod3_cases :
    ∀ t : (ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3),
      isTwoSidedKOrth2Tuple (0 : ZMod 3) t ↔
        t = ((0, 0), (0, 0)) := by
  decide

private lemma isKOrthogonal_three_zmod6_cases (A : Matrix (Fin 2) (Fin 2) (ZMod 6)) :
    IsKOrthogonal (3 : ZMod 6) A ↔ A = !![3, 0; 0, 3] ∨ A = !![0, 3; 3, 0] := by
  let crt : ZMod 6 ≃+* ZMod 2 × ZMod 3 := ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)
  constructor
  · intro hA
    have hcrt0 : crt 0 = (0, 0) := by ext <;> decide
    have hcrt3 : crt 3 = (1, 0) := by ext <;> decide
    have hmap : IsKOrthogonal (1, 0) (A.map crt) := by
      rw [← hcrt3]
      exact (isKOrthogonal_map_ringEquiv_iff crt).mpr hA
    obtain ⟨h2, h3⟩ := isKOrthogonal_prod_iff.mp hmap
    have h2' := (isTwoSidedKOrth2Tuple_one_zmod2_cases _).mp
      ((isKOrthogonal_fin2_iff_tuple 1 _).mp h2)
    have h3' := (isTwoSidedKOrth2Tuple_zero_zmod3_cases _).mp
      ((isKOrthogonal_fin2_iff_tuple 0 _).mp h3)
    have hm3 : (A.map crt).map Prod.snd = !![0, 0; 0, 0] :=
      (mat2EquivTuple (ZMod 3)).injective h3'
    rcases h2' with h2a | h2b
    · left
      have hm2 : (A.map crt).map Prod.fst = !![1, 0; 0, 1] :=
        (mat2EquivTuple (ZMod 2)).injective h2a
      ext i j
      apply crt.injective
      ext
      · have hval := congrFun (congrFun hm2 i) j
        fin_cases i <;> fin_cases j <;> simpa [hcrt0, hcrt3] using hval
      · have hval := congrFun (congrFun hm3 i) j
        fin_cases i <;> fin_cases j <;> simpa [hcrt0, hcrt3] using hval
    · right
      have hm2 : (A.map crt).map Prod.fst = !![0, 1; 1, 0] :=
        (mat2EquivTuple (ZMod 2)).injective h2b
      ext i j
      apply crt.injective
      ext
      · have hval := congrFun (congrFun hm2 i) j
        fin_cases i <;> fin_cases j <;> simpa [hcrt0, hcrt3] using hval
      · have hval := congrFun (congrFun hm3 i) j
        fin_cases i <;> fin_cases j <;> simpa [hcrt0, hcrt3] using hval
  · rintro (rfl | rfl)
    · rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff]
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)
    · rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff]
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> decide)

/-- Explicit multiplicative isomorphism between `O₂(3, ZMod 6)` and the cyclic group of order `2`.
Its two elements are `3 • 1 = !![3, 0; 0, 3]` (group identity) and `!![0, 3; 3, 0]`. -/
def erratum1ZMod6MulEquiv :
    twoSidedKOrthogonalSubsemigroup (3 : ZMod 6) isIdempotentElem_three_zmod6 (Fin 2) ≃*
      Multiplicative (ZMod 2) where
  toFun A := if A.1 0 0 = 3 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
  invFun x :=
    if Multiplicative.toAdd x = 0 then
      ⟨!![3, 0; 0, 3],
        mem_twoSidedKOrthogonalSubsemigroup.mpr
          ((isKOrthogonal_three_zmod6_cases _).mpr (Or.inl rfl))⟩
    else
      ⟨!![0, 3; 3, 0],
        mem_twoSidedKOrthogonalSubsemigroup.mpr
          ((isKOrthogonal_three_zmod6_cases _).mpr (Or.inr rfl))⟩
  left_inv A := by
    rcases (isKOrthogonal_three_zmod6_cases A.1).mp
      (mem_twoSidedKOrthogonalSubsemigroup.mp A.2) with h1 | h2
    · apply Subtype.ext
      simp [h1]
    · have h03 : (0 : ZMod 6) ≠ 3 := by decide
      apply Subtype.ext
      simp [h2, h03]
  right_inv x := by
    obtain ⟨r, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases r <;> dsimp only <;> decide
  map_mul' A B := by
    rcases (isKOrthogonal_three_zmod6_cases A.1).mp
      (mem_twoSidedKOrthogonalSubsemigroup.mp A.2) with eA | eA <;>
    rcases (isKOrthogonal_three_zmod6_cases B.1).mp
      (mem_twoSidedKOrthogonalSubsemigroup.mp B.2) with eB | eB
    · change (if (A.1 * B.1) 0 0 = 3 then _ else _) = _
      rw [eA, eB]; decide
    · change (if (A.1 * B.1) 0 0 = 3 then _ else _) = _
      rw [eA, eB]; decide
    · change (if (A.1 * B.1) 0 0 = 3 then _ else _) = _
      rw [eA, eB]; decide
    · change (if (A.1 * B.1) 0 0 = 3 then _ else _) = _
      rw [eA, eB]; decide

@[simp]
theorem erratum1ZMod6MulEquiv_apply
    (A : twoSidedKOrthogonalSubsemigroup (3 : ZMod 6) isIdempotentElem_three_zmod6 (Fin 2)) :
    erratum1ZMod6MulEquiv A =
      if A.1 0 0 = 3 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1 := by
  simp [erratum1ZMod6MulEquiv]

@[simp]
theorem coe_erratum1ZMod6MulEquiv_symm_apply (x : Multiplicative (ZMod 2)) :
    ((erratum1ZMod6MulEquiv.symm x).1 : Matrix (Fin 2) (Fin 2) (ZMod 6)) =
      if x = 1 then !![3, 0; 0, 3] else !![0, 3; 3, 0] := by
  by_cases h : x = 1 <;> simp [erratum1ZMod6MulEquiv, h]

/-- Over the finite semi-local ring `ZMod 6`, `O₂(3, ZMod 6)` has cardinality `2` and forms a
nontrivial group under matrix multiplication with identity `3 • 1` and scalar `k = 3 ≠ 1`. -/
theorem erratum1_three_zmod6 :
    (3 : ZMod 6) ≠ 1 ∧
    Fintype.card
      (twoSidedKOrthogonalSubsemigroup (3 : ZMod 6) isIdempotentElem_three_zmod6 (Fin 2)) = 2 ∧
    ∃ inst : Group
        (twoSidedKOrthogonalSubsemigroup (3 : ZMod 6) isIdempotentElem_three_zmod6 (Fin 2)),
      inst.toSemigroup = MulMemClass.toSemigroup _ ∧
      ((@One.one _ inst.toOne).1 : Matrix (Fin 2) (Fin 2) (ZMod 6)) = (3 : ZMod 6) • 1 := by
  refine ⟨by decide, ?_, ⟨erratum1ZMod6MulEquiv.group, ?_, ?_⟩⟩
  · rw [Fintype.card_congr erratum1ZMod6MulEquiv.toEquiv]
    decide
  · exact Semigroup.ext (funext fun x ↦ funext fun y ↦ by
      change erratum1ZMod6MulEquiv.symm (erratum1ZMod6MulEquiv x * erratum1ZMod6MulEquiv y) = x * y
      rw [← map_mul, erratum1ZMod6MulEquiv.symm_apply_apply])
  · change (erratum1ZMod6MulEquiv.symm 1).1 = (3 : ZMod 6) • 1
    ext i j
    fin_cases i <;> fin_cases j <;> decide

end Erratum1

/-! ### 3. Errata 2 & 3: Non-reduced finite semi-local ring `ZMod 4 × ZMod 2` -/

section Errata2And3

private def mod2OfZMod4 : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private def maxIdealZMod4ProdZMod2Fst : Ideal (ZMod 4 × ZMod 2) :=
  RingHom.ker (mod2OfZMod4.comp (RingHom.fst (ZMod 4) (ZMod 2)))

private def maxIdealZMod4ProdZMod2Snd : Ideal (ZMod 4 × ZMod 2) :=
  RingHom.ker (RingHom.snd (ZMod 4) (ZMod 2))

private lemma isMaximal_maxIdealFst : maxIdealZMod4ProdZMod2Fst.IsMaximal := by
  let _hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine RingHom.ker_isMaximal_of_surjective _ fun y ↦ ?_
  match y with
  | 0 => exact ⟨0, map_zero _⟩
  | 1 => exact ⟨1, map_one _⟩

private lemma isMaximal_maxIdealSnd : maxIdealZMod4ProdZMod2Snd.IsMaximal := by
  let _hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact RingHom.ker_isMaximal_of_surjective _ fun y ↦ ⟨(0, y), rfl⟩

private lemma mod2OfZMod4_eq_zero_iff (a : ZMod 4) :
    mod2OfZMod4 a = 0 ↔ a = 0 ∨ a = 2 := by
  match a with
  | 0 =>
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ map_zero _⟩
  | 1 =>
    have h1 : mod2OfZMod4 1 = 1 := map_one _
    rw [h1]
    decide
  | 2 =>
    have h2 : mod2OfZMod4 2 = 0 := by
      change (ZMod.castHom _ (ZMod 2)) ((2 : ℕ) : ZMod 4) = 0
      rw [map_natCast]
      decide
    rw [h2]
    decide
  | 3 =>
    have h3 : mod2OfZMod4 3 = 1 := by
      change (ZMod.castHom _ (ZMod 2)) ((3 : ℕ) : ZMod 4) = 1
      rw [map_natCast]
      decide
    rw [h3]
    decide

private lemma maxSpectrum_zmod4_prod_zmod2_eq (M : MaximalSpectrum (ZMod 4 × ZMod 2)) :
    M.asIdeal = maxIdealZMod4ProdZMod2Fst ∨ M.asIdeal = maxIdealZMod4ProdZMod2Snd := by
  have hprime : M.asIdeal.IsPrime := M.isMaximal.isPrime
  have hprod : ((1, 0) : ZMod 4 × ZMod 2) * (0, 1) ∈ M.asIdeal := by
    have hz : ((1, 0) : ZMod 4 × ZMod 2) * (0, 1) = 0 := by decide
    rw [hz]
    exact M.asIdeal.zero_mem
  rcases hprime.mem_or_mem hprod with h10 | h01
  · right
    refine (isMaximal_maxIdealSnd.eq_of_le M.isMaximal.ne_top ?_).symm
    rintro ⟨a, b⟩ hab
    have hb : b = 0 := hab
    subst hb
    have hmul : ((a, 0) : ZMod 4 × ZMod 2) = (a, 0) * (1, 0) := by simp
    rw [hmul]
    exact M.asIdeal.mul_mem_left (a, 0) h10
  · left
    have h20_sq : ((2, 0) : ZMod 4 × ZMod 2) * (2, 0) ∈ M.asIdeal := by
      have hz : ((2, 0) : ZMod 4 × ZMod 2) * (2, 0) = 0 := by decide
      rw [hz]
      exact M.asIdeal.zero_mem
    have h20 : ((2, 0) : ZMod 4 × ZMod 2) ∈ M.asIdeal :=
      (hprime.mem_or_mem h20_sq).elim id id
    refine (isMaximal_maxIdealFst.eq_of_le M.isMaximal.ne_top ?_).symm
    rintro ⟨a, b⟩ hab
    change mod2OfZMod4 a = 0 at hab
    rcases (mod2OfZMod4_eq_zero_iff a).mp hab with rfl | rfl
    · have hmul : ((0, b) : ZMod 4 × ZMod 2) = (0, b) * (0, 1) := by simp
      rw [hmul]
      exact M.asIdeal.mul_mem_left (0, b) h01
    · have hsum : ((2, b) : ZMod 4 × ZMod 2) = (2, 0) + (0, b) * (0, 1) := by simp
      rw [hsum]
      exact M.asIdeal.add_mem h20 (M.asIdeal.mul_mem_left (0, b) h01)

private lemma maxIdealSnd_ne_maxIdealFst :
    maxIdealZMod4ProdZMod2Snd ≠ maxIdealZMod4ProdZMod2Fst := by
  intro heq
  have hmem : ((0, 1) : ZMod 4 × ZMod 2) ∈ maxIdealZMod4ProdZMod2Fst := by
    change mod2OfZMod4 0 = 0
    exact map_zero _
  rw [← heq] at hmem
  have hnot : ((0, 1) : ZMod 4 × ZMod 2) ∉ maxIdealZMod4ProdZMod2Snd := by
    change (1 : ZMod 2) ≠ 0
    decide
  exact hnot hmem

private noncomputable def maximalSpectrumZMod4ProdZMod2EquivBool :
    MaximalSpectrum (ZMod 4 × ZMod 2) ≃ Bool := by
  classical
  exact
    { toFun := fun M ↦ if M.asIdeal = maxIdealZMod4ProdZMod2Fst then false else true
      invFun := fun b ↦
        if b then ⟨maxIdealZMod4ProdZMod2Snd, isMaximal_maxIdealSnd⟩
        else ⟨maxIdealZMod4ProdZMod2Fst, isMaximal_maxIdealFst⟩
      left_inv := fun M ↦ by
        rcases maxSpectrum_zmod4_prod_zmod2_eq M with h1 | h2
        · simp only [h1, ↓reduceIte, Bool.false_eq_true]
          exact MaximalSpectrum.ext h1.symm
        · have hne : M.asIdeal ≠ maxIdealZMod4ProdZMod2Fst := by
            rw [h2]
            exact maxIdealSnd_ne_maxIdealFst
          simp only [hne, ↓reduceIte]
          exact MaximalSpectrum.ext h2.symm
      right_inv := fun b ↦ by
        cases b
        · simp
        · simp [maxIdealSnd_ne_maxIdealFst] }

/-- `ZMod 4 × ZMod 2` is a semi-local commutative ring. -/
theorem isSemilocalRing_zmod4_prod_zmod2 : IsSemilocalRing (ZMod 4 × ZMod 2) := by
  have _hfin : Finite (MaximalSpectrum (ZMod 4 × ZMod 2)) :=
    Finite.of_equiv Bool maximalSpectrumZMod4ProdZMod2EquivBool.symm
  exact PaperLib.CommRing.isSemilocalRing_of_finite_maximalSpectrum

/-- `ZMod 4 × ZMod 2` has exactly `2` maximal ideals. -/
theorem natCard_maximalSpectrum_zmod4_prod_zmod2 :
    Nat.card (MaximalSpectrum (ZMod 4 × ZMod 2)) = 2 := by
  rw [Nat.card_congr maximalSpectrumZMod4ProdZMod2EquivBool, Nat.card_eq_fintype_card]
  decide

/-- The Jacobson radical of `ZMod 4 × ZMod 2` is nonzero (`(2, 0) ∈ Ring.jacobson`). -/
theorem jacobson_zmod4_prod_zmod2_ne_bot : Ring.jacobson (ZMod 4 × ZMod 2) ≠ ⊥ := by
  intro hbot
  have hmem : ((2, 0) : ZMod 4 × ZMod 2) ∈ Ring.jacobson (ZMod 4 × ZMod 2) := by
    rw [Ring.mem_jacobson_iff]
    rintro ⟨a, b⟩
    refine isUnit_iff_exists_inv.mpr ⟨(1 - 2 * a, 1), ?_⟩
    ext
    · change (2 * a + 1) * (1 - 2 * a) = 1
      fin_cases a <;> dsimp only <;> decide
    · simp
  rw [hbot, Ideal.mem_bot] at hmem
  revert hmem
  decide

private def isGL2ZMod4Tuple (t : (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4)) : Prop :=
  t.1.1 * t.2.2 - t.1.2 * t.2.1 = 1 ∨ t.1.1 * t.2.2 - t.1.2 * t.2.1 = 3

private instance instDecidableIsGL2ZMod4Tuple : DecidablePred isGL2ZMod4Tuple :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private def isGL2ZMod2Tuple (t : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) : Prop :=
  t.1.1 * t.2.2 - t.1.2 * t.2.1 = 1

private instance instDecidableIsGL2ZMod2Tuple : DecidablePred isGL2ZMod2Tuple :=
  fun _ ↦ inferInstanceAs (Decidable (_ = _))

private noncomputable def glFin2EquivDetSubtype (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R ≃ {A : Matrix (Fin 2) (Fin 2) R // IsUnit A.det} where
  toFun g := ⟨g.val, (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit⟩
  invFun A := Matrix.nonsingInvUnit A.1 A.2
  left_inv _ := Units.ext rfl
  right_inv _ := Subtype.ext rfl

private lemma isUnit_zmod4_iff (d : ZMod 4) : IsUnit d ↔ d = 1 ∨ d = 3 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hd : ∀ v w : ZMod 4, v * w = 1 → v = 1 ∨ v = 3 := by decide
    exact hd u.val u.inv u.val_inv
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_iff_exists_inv.mpr ⟨3, by decide⟩

private lemma isUnit_zmod2_iff (d : ZMod 2) : IsUnit d ↔ d = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hd : ∀ v w : ZMod 2, v * w = 1 → v = 1 := by decide
    exact hd u.val u.inv u.val_inv
  · rintro rfl
    exact isUnit_one

private lemma card_gl_fin2_zmod4 :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 4)) = 96 := by
  have heq : Matrix.GeneralLinearGroup (Fin 2) (ZMod 4) ≃ {t // isGL2ZMod4Tuple t} :=
    (glFin2EquivDetSubtype (ZMod 4)).trans
      (Equiv.subtypeEquiv (mat2EquivTuple (ZMod 4)) fun A ↦ by
        rw [Matrix.det_fin_two, isUnit_zmod4_iff]
        rfl)
  rw [Fintype.card_congr heq]
  decide

private lemma card_gl_fin2_zmod2 :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 6 := by
  have heq : Matrix.GeneralLinearGroup (Fin 2) (ZMod 2) ≃ {t // isGL2ZMod2Tuple t} :=
    (glFin2EquivDetSubtype (ZMod 2)).trans
      (Equiv.subtypeEquiv (mat2EquivTuple (ZMod 2)) fun A ↦ by
        rw [Matrix.det_fin_two, isUnit_zmod2_iff]
        rfl)
  rw [Fintype.card_congr heq]
  decide

/-- Counterexample for unreduced finite semi-local rings in the `GL₂` and `O₂` residue-field
product formulas: for `R = ZMod 4 × ZMod 2` (two maximal ideals, both with residue field `ZMod 2`,
and `Ring.jacobson R ≠ ⊥`), `|GL₂(R)| = 576 ≠ 36` and `|O₂(R)| = 32 ≠ 4`. -/
theorem erratum2_zmod4_prod_zmod2 :
    IsSemilocalRing (ZMod 4 × ZMod 2) ∧
    Nat.card (MaximalSpectrum (ZMod 4 × ZMod 2)) = 2 ∧
    Ring.jacobson (ZMod 4 × ZMod 2) ≠ ⊥ ∧
    Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 4 × ZMod 2)) = 576 ∧
    Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) *
      Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)) = 36 ∧
    Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 4 × ZMod 2)) = 32 ∧
    Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 2)) *
      Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 2)) = 4 := by
  have ho2 : Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 2)) = 2 := by
    rw [card_orthogonalGroup_fin2_eq]
    decide
  have ho4 : Fintype.card (Matrix.orthogonalGroup (Fin 2) (ZMod 4)) = 16 := by
    rw [card_orthogonalGroup_fin2_eq]
    decide
  refine ⟨isSemilocalRing_zmod4_prod_zmod2, natCard_maximalSpectrum_zmod4_prod_zmod2,
    jacobson_zmod4_prod_zmod2_ne_bot, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_congr (glProdMulEquiv (R₁ := ZMod 4) (R₂' := ZMod 2) (Fin 2)).toEquiv,
      Fintype.card_prod, card_gl_fin2_zmod4, card_gl_fin2_zmod2]
  · rw [card_gl_fin2_zmod2]
  · rw [Fintype.card_congr
      (orthogonalGroupProdMulEquiv (R₁ := ZMod 4) (R₂' := ZMod 2) (Fin 2)).toEquiv,
      Fintype.card_prod, ho4, ho2]
  · rw [ho2]

/-- Counterexample for unreduced finite semi-local rings in the `LO₂(k, R)` residue-field product
formula: for `R = ZMod 4 × ZMod 2` and idempotent `k = (0, 0) ≠ 1`,
`|LO₂((0, 0), R)| = 64 ≠ 16`, whereas `|LO₂(0, ZMod 2)| * |LO₂(0, ZMod 2)| = 16`. -/
theorem erratum3_leftKOrthogonal_zmod4_prod_zmod2 :
    ((0, 0) : ZMod 4 × ZMod 2) ≠ 1 ∧
    Fintype.card
      (leftKOrthogonalSubsemigroup ((0, 0) : ZMod 4 × ZMod 2) IsIdempotentElem.zero (Fin 2)) =
        64 ∧
    Fintype.card (leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero (Fin 2)) *
      Fintype.card (leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero (Fin 2)) =
        16 := by
  have hl2 :
      Fintype.card (leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero (Fin 2)) =
        4 := by
    rw [card_leftSubsemigroup_fin2_eq]
    decide
  have hl4 :
      Fintype.card (leftKOrthogonalSubsemigroup (0 : ZMod 4) IsIdempotentElem.zero (Fin 2)) =
        16 := by
    rw [card_leftSubsemigroup_fin2_eq]
    decide
  refine ⟨by decide, ?_, ?_⟩
  · let hk00 : IsIdempotentElem ((0, 0) : ZMod 4 × ZMod 2) :=
      Prod.ext IsIdempotentElem.zero.eq IsIdempotentElem.zero.eq
    have heq := (leftKOrthogonalProdMulEquiv (0 : ZMod 4) (0 : ZMod 2)
      IsIdempotentElem.zero IsIdempotentElem.zero (Fin 2)).toEquiv
    have hcongr := @Fintype.card_congr _ _
      (instFintypeLeftKOrthogonalSubsemigroup ((0, 0) : ZMod 4 × ZMod 2) hk00)
      inferInstance heq
    exact hcongr.trans (by rw [Fintype.card_prod, hl4, hl2])
  · rw [hl2]

/-- Every residue field of `ZMod 4 × ZMod 2` is ring-isomorphic to `ZMod 2`. -/
theorem residueField_zmod4_prod_zmod2_equiv (m : MaximalSpectrum (ZMod 4 × ZMod 2)) :
    Nonempty (((ZMod 4 × ZMod 2) ⧸ m.asIdeal) ≃+* ZMod 2) := by
  rcases maxSpectrum_zmod4_prod_zmod2_eq m with h1 | h2
  · have hsurj : Function.Surjective (mod2OfZMod4.comp (RingHom.fst (ZMod 4) (ZMod 2))) := by
      intro y
      match y with
      | 0 => exact ⟨0, map_zero _⟩
      | 1 => exact ⟨1, map_one _⟩
    exact ⟨(Ideal.quotEquivOfEq h1).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)⟩
  · have hsurj : Function.Surjective (RingHom.snd (ZMod 4) (ZMod 2)) :=
      fun y ↦ ⟨(0, y), rfl⟩
    exact ⟨(Ideal.quotEquivOfEq h2).trans
      (RingHom.quotientKerEquivOfSurjective hsurj)⟩

/-- Direct refutation of the unqualified `MaximalSpectrum` product cardinality formulas for `GL₂`
and `O₂` over the finite semi-local ring `R = ZMod 4 × ZMod 2`. -/
theorem erratum2_prod_residueField_ne :
    Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 4 × ZMod 2)) ≠
        ∏ᶠ m : MaximalSpectrum (ZMod 4 × ZMod 2),
          Nat.card (Matrix.GeneralLinearGroup (Fin 2) ((ZMod 4 × ZMod 2) ⧸ m.asIdeal)) ∧
      Nat.card (Matrix.orthogonalGroup (Fin 2) (ZMod 4 × ZMod 2)) ≠
        ∏ᶠ m : MaximalSpectrum (ZMod 4 × ZMod 2),
          Nat.card (Matrix.orthogonalGroup (Fin 2) ((ZMod 4 × ZMod 2) ⧸ m.asIdeal)) := by
  let _ : Finite (MaximalSpectrum (ZMod 4 × ZMod 2)) :=
    Finite.of_equiv Bool maximalSpectrumZMod4ProdZMod2EquivBool.symm
  let _ : Fintype (MaximalSpectrum (ZMod 4 × ZMod 2)) := Fintype.ofFinite _
  have hcardM : Fintype.card (MaximalSpectrum (ZMod 4 × ZMod 2)) = 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_maximalSpectrum_zmod4_prod_zmod2]
  have hgl_fac : ∀ m : MaximalSpectrum (ZMod 4 × ZMod 2),
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) ((ZMod 4 × ZMod 2) ⧸ m.asIdeal)) = 6 := by
    intro m
    obtain ⟨e⟩ := residueField_zmod4_prod_zmod2_equiv m
    rw [Nat.card_congr (Matrix.GeneralLinearGroup.mapEquiv (Fin 2) e).toEquiv,
      Nat.card_eq_fintype_card, card_gl_fin2_zmod2]
  have ho_fac : ∀ m : MaximalSpectrum (ZMod 4 × ZMod 2),
      Nat.card (Matrix.orthogonalGroup (Fin 2) ((ZMod 4 × ZMod 2) ⧸ m.asIdeal)) = 2 := by
    intro m
    obtain ⟨e⟩ := residueField_zmod4_prod_zmod2_equiv m
    rw [Nat.card_congr (orthogonalGroupMulEquiv e (Fin 2)).toEquiv,
      Nat.card_eq_fintype_card, card_orthogonalGroup_fin2_eq]
    decide
  obtain ⟨_, _, _, hgl, _, ho, _⟩ := erratum2_zmod4_prod_zmod2
  refine ⟨?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, hgl, finprod_eq_prod_of_fintype,
      Finset.prod_congr rfl (fun m _ ↦ hgl_fac m), Finset.prod_const, Finset.card_univ, hcardM]
    decide
  · rw [Nat.card_eq_fintype_card, ho, finprod_eq_prod_of_fintype,
      Finset.prod_congr rfl (fun m _ ↦ ho_fac m), Finset.prod_const, Finset.card_univ, hcardM]
    decide

/-- Direct refutation of the unqualified `MaximalSpectrum` product cardinality formula for
`LO₂((0, 0), R)` over the finite semi-local ring `R = ZMod 4 × ZMod 2`. -/
theorem erratum3_prod_residueField_ne :
    Nat.card (leftKOrthogonalSubsemigroup ((0, 0) : ZMod 4 × ZMod 2)
        IsIdempotentElem.zero (Fin 2)) ≠
      ∏ᶠ m : MaximalSpectrum (ZMod 4 × ZMod 2),
        Nat.card (leftKOrthogonalSubsemigroup
          (Ideal.Quotient.mk m.asIdeal ((0, 0) : ZMod 4 × ZMod 2))
          (IsIdempotentElem.zero.map (Ideal.Quotient.mk m.asIdeal)) (Fin 2)) := by
  let _ : Finite (MaximalSpectrum (ZMod 4 × ZMod 2)) :=
    Finite.of_equiv Bool maximalSpectrumZMod4ProdZMod2EquivBool.symm
  let _ : Fintype (MaximalSpectrum (ZMod 4 × ZMod 2)) := Fintype.ofFinite _
  have hcardM : Fintype.card (MaximalSpectrum (ZMod 4 × ZMod 2)) = 2 := by
    rw [← Nat.card_eq_fintype_card, natCard_maximalSpectrum_zmod4_prod_zmod2]
  have hlo_fac : ∀ m : MaximalSpectrum (ZMod 4 × ZMod 2),
      Nat.card (leftKOrthogonalSubsemigroup
        (Ideal.Quotient.mk m.asIdeal ((0, 0) : ZMod 4 × ZMod 2))
        (IsIdempotentElem.zero.map (Ideal.Quotient.mk m.asIdeal)) (Fin 2)) = 4 := by
    intro m
    obtain ⟨e⟩ := residueField_zmod4_prod_zmod2_equiv m
    let he : leftKOrthogonalSubsemigroup
          (Ideal.Quotient.mk m.asIdeal ((0, 0) : ZMod 4 × ZMod 2))
          (IsIdempotentElem.zero.map (Ideal.Quotient.mk m.asIdeal)) (Fin 2) ≃*
        leftKOrthogonalSubsemigroup (0 : ZMod 2) IsIdempotentElem.zero (Fin 2) := by
      have h0 : e (Ideal.Quotient.mk m.asIdeal ((0, 0) : ZMod 4 × ZMod 2)) = (0 : ZMod 2) := by
        change e (Ideal.Quotient.mk m.asIdeal (0 : ZMod 4 × ZMod 2)) = 0
        rw [map_zero, map_zero]
      refine (leftKOrthogonalMulEquiv e _ _ (Fin 2)).trans ?_
      exact
        { toFun := fun A ↦ ⟨A.1, mem_leftKOrthogonalSubsemigroup.mpr
            (isLeftKOrthogonal_iff.mpr
              ((isLeftKOrthogonal_iff.mp (mem_leftKOrthogonalSubsemigroup.mp A.2)).trans
                (by rw [h0])))⟩
          invFun := fun A ↦ ⟨A.1, mem_leftKOrthogonalSubsemigroup.mpr
            (isLeftKOrthogonal_iff.mpr
              ((isLeftKOrthogonal_iff.mp (mem_leftKOrthogonalSubsemigroup.mp A.2)).trans
                (by rw [h0])))⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          map_mul' := fun _ _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr he.toEquiv, Nat.card_eq_fintype_card, card_leftSubsemigroup_fin2_eq]
    decide
  obtain ⟨_, hlo, _⟩ := erratum3_leftKOrthogonal_zmod4_prod_zmod2
  rw [Nat.card_eq_fintype_card, hlo, finprod_eq_prod_of_fintype,
    Finset.prod_congr rfl (fun m _ ↦ hlo_fac m), Finset.prod_const, Finset.card_univ, hcardM]
  decide

end Errata2And3

/-! ### 4. Erratum 4: Fourth element of `O₂(1 + v, R₂)` -/

section Erratum4

/-- In `R₂ = F₂ + v F₂` (`v² = v`), `!![1 + v, 1; 1, 1 + v]` is two-sided `v`-orthogonal and
not `(1 + v)`-orthogonal, whereas `!![v, 1; 1, v]` is two-sided `(1 + v)`-orthogonal. -/
theorem erratum4_r2_one_add_v :
    IsKOrthogonal R2.v (!![1 + R2.v, 1; 1, 1 + R2.v] : Matrix (Fin 2) (Fin 2) R2) ∧
    ¬ IsKOrthogonal (1 + R2.v) (!![1 + R2.v, 1; 1, 1 + R2.v] : Matrix (Fin 2) (Fin 2) R2) ∧
    IsKOrthogonal (1 + R2.v) (!![R2.v, 1; 1, R2.v] : Matrix (Fin 2) (Fin 2) R2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff, R2.v_eq_omega]
    constructor <;> (ext i j <;> fin_cases i <;> fin_cases j <;> decide)
  · rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, R2.v_eq_omega]
    rintro ⟨hL, -⟩
    have h00 := congrArg QuadraticAlgebra.re (congrFun (congrFun hL 0) 0)
    revert h00
    decide
  · rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff, R2.v_eq_omega]
    constructor <;> (ext i j <;> fin_cases i <;> fin_cases j <;> decide)

private lemma isTwoSidedKOrth2Tuple_r2_one_add_v_cases :
    ∀ a1 a2 b1 b2 c1 c2 d1 d2 : ZMod 2,
      isTwoSidedKOrth2Tuple (1 + QuadraticAlgebra.omega : R2)
        (((⟨a1, a2⟩, ⟨b1, b2⟩), (⟨c1, c2⟩, ⟨d1, d2⟩)) : (R2 × R2) × (R2 × R2)) →
        (((⟨a1, a2⟩, ⟨b1, b2⟩), (⟨c1, c2⟩, ⟨d1, d2⟩)) : (R2 × R2) × (R2 × R2)) =
          ((1 + QuadraticAlgebra.omega, 0), (0, 1 + QuadraticAlgebra.omega)) ∨
        (((⟨a1, a2⟩, ⟨b1, b2⟩), (⟨c1, c2⟩, ⟨d1, d2⟩)) : (R2 × R2) × (R2 × R2)) =
          ((1, QuadraticAlgebra.omega), (QuadraticAlgebra.omega, 1)) ∨
        (((⟨a1, a2⟩, ⟨b1, b2⟩), (⟨c1, c2⟩, ⟨d1, d2⟩)) : (R2 × R2) × (R2 × R2)) =
          ((0, 1 + QuadraticAlgebra.omega), (1 + QuadraticAlgebra.omega, 0)) ∨
        (((⟨a1, a2⟩, ⟨b1, b2⟩), (⟨c1, c2⟩, ⟨d1, d2⟩)) : (R2 × R2) × (R2 × R2)) =
          ((QuadraticAlgebra.omega, 1), (1, QuadraticAlgebra.omega)) := by
  decide

/-- Complete corrected four-element enumeration of `O₂(1 + v, R₂)`. -/
theorem erratum4_twoSidedKOrthogonalSet_r2_one_add_v_eq :
    twoSidedKOrthogonalSet (1 + R2.v) (Fin 2) =
      {!![1 + R2.v, 0; 0, 1 + R2.v], !![1, R2.v; R2.v, 1],
       !![0, 1 + R2.v; 1 + R2.v, 0], !![R2.v, 1; 1, R2.v]} := by
  ext A
  rw [mem_twoSidedKOrthogonalSet, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · intro hA
    rw [isKOrthogonal_fin2_iff_tuple, R2.v_eq_omega] at hA
    rw [R2.v_eq_omega]
    have hsp := isTwoSidedKOrth2Tuple_r2_one_add_v_cases
      (A 0 0).re (A 0 0).im (A 0 1).re (A 0 1).im
      (A 1 0).re (A 1 0).im (A 1 1).re (A 1 1).im hA
    rcases hsp with h1 | h2 | h3 | h4
    · left; exact (mat2EquivTuple R2).injective h1
    · right; left; exact (mat2EquivTuple R2).injective h2
    · right; right; left; exact (mat2EquivTuple R2).injective h3
    · right; right; right; exact (mat2EquivTuple R2).injective h4
  · rintro (rfl | rfl | rfl | rfl)
    · rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff, R2.v_eq_omega]
      constructor <;> (ext i j <;> fin_cases i <;> fin_cases j <;> decide)
    · rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff, R2.v_eq_omega]
      constructor <;> (ext i j <;> fin_cases i <;> fin_cases j <;> decide)
    · rw [isKOrthogonal_iff, isLeftKOrthogonal_iff, isRightKOrthogonal_iff, R2.v_eq_omega]
      constructor <;> (ext i j <;> fin_cases i <;> fin_cases j <;> decide)
    · exact erratum4_r2_one_add_v.2.2

end Erratum4

end Papers.arxiv_2103_05592

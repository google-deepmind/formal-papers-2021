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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2103_05592.Transport

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Semigroup Cardinality Tables for $k$-Orthogonal Matrices over $\mathcal{R}_2$ and $\mathbb{Z}_6$

This module establishes the exact cardinalities of the left, right, and two-sided $k$-orthogonal
matrix semigroups $LO_n(k, R)$, $RO_n(k, R)$, and $O_n(k, R)$ for $n \in \{2, 3\}$ and every
idempotent $k$ over $\mathcal{R}_2 = \mathbb{F}_2 + v\mathbb{F}_2$ ($k \in \{0, 1, v, 1+v\}$) and
$\mathbb{Z}_6$ ($k \in \{0, 1, 3, 4\}$), matching Tables 2, 3, 4, and 5 of Sison and Repizo
(`main.tex:261-327`).

## Main declarations

* `Papers.arxiv_2103_05592.table2_r2_fin_two`: exact counts for $2 \times 2$ matrices over
  $\mathcal{R}_2$ (`main.tex:261-276`, Table 2).
* `Papers.arxiv_2103_05592.table3_r2_fin_three`: exact counts for $3 \times 3$ matrices over
  $\mathcal{R}_2$ (`main.tex:278-293`, Table 3).
* `Papers.arxiv_2103_05592.table4_zmod6_fin_two`: exact counts for $2 \times 2$ matrices over
  $\mathbb{Z}_6$ (`main.tex:295-310`, Table 4).
* `Papers.arxiv_2103_05592.table5_zmod6_fin_three`: exact counts for $3 \times 3$ matrices over
  $\mathbb{Z}_6$ (`main.tex:312-327`, Table 5).

## Source correspondence

* `main.tex` (`arXiv:2103.05592v2`), §3.2, Tables 2–5
  (`main.tex:261-327`).

## Formalization Notes

None; every entry in Tables 2–5 is verified exact. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_05592

open Matrix

/-! ### 1. Cardinality bridges for $k$-orthogonal matrix sets -/

section SetCardBridges

private lemma natCard_left_eq_fintypeCard {R ι : Type*} [CommRing R] [DecidableEq R]
    [Fintype R] [Fintype ι] [DecidableEq ι] (k : R) :
    Nat.card (leftKOrthogonalSet k ι) =
      Fintype.card {A : Matrix ι ι R // IsLeftKOrthogonal k A} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun A ↦ ⟨A.1, mem_leftKOrthogonalSet.mp A.2⟩
      invFun := fun A ↦ ⟨A.1, mem_leftKOrthogonalSet.mpr A.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_twoSided_eq_fintypeCard {R ι : Type*} [CommRing R] [DecidableEq R]
    [Fintype R] [Fintype ι] [DecidableEq ι] (k : R) :
    Nat.card (twoSidedKOrthogonalSet k ι) =
      Fintype.card {A : Matrix ι ι R // IsKOrthogonal k A} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun A ↦ ⟨A.1, mem_twoSidedKOrthogonalSet.mp A.2⟩
      invFun := fun A ↦ ⟨A.1, mem_twoSidedKOrthogonalSet.mpr A.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_left_eq_natCard_right {R : Type*} [CommRing R] (k : R) (n : ℕ) :
    Nat.card (leftKOrthogonalSet k (Fin n)) =
      Nat.card (rightKOrthogonalSet k (Fin n)) :=
  Nat.card_congr
    { toFun := fun A ↦ ⟨A.1ᵀ, mem_rightKOrthogonalSet.mpr
        (isRightKOrthogonal_transpose_iff.mpr (mem_leftKOrthogonalSet.mp A.2))⟩
      invFun := fun A ↦ ⟨A.1ᵀ, mem_leftKOrthogonalSet.mpr
        (isLeftKOrthogonal_transpose_iff.mpr (mem_rightKOrthogonalSet.mp A.2))⟩
      left_inv := fun A ↦ Subtype.ext (Matrix.transpose_transpose A.1)
      right_inv := fun A ↦ Subtype.ext (Matrix.transpose_transpose A.1) }

end SetCardBridges

/-! ### 2. Base-field counts over `ZMod 2` and `ZMod 3` -/

section BaseFieldCounts

private theorem card_left_zmod2_two_zero :
    Nat.card (leftKOrthogonalSet (0 : ZMod 2) (Fin 2)) = 4 := by
  rw [natCard_left_eq_fintypeCard]; decide

private theorem card_twoSided_zmod2_two_zero :
    Nat.card (twoSidedKOrthogonalSet (0 : ZMod 2) (Fin 2)) = 2 := by
  rw [natCard_twoSided_eq_fintypeCard]; decide

private theorem card_left_zmod2_two_one :
    Nat.card (leftKOrthogonalSet (1 : ZMod 2) (Fin 2)) = 2 := by
  rw [natCard_left_eq_fintypeCard]; decide

private theorem card_twoSided_zmod2_two_one :
    Nat.card (twoSidedKOrthogonalSet (1 : ZMod 2) (Fin 2)) = 2 := by
  rw [natCard_twoSided_eq_fintypeCard]; decide

private theorem card_left_zmod2_three_zero :
    Nat.card (leftKOrthogonalSet (0 : ZMod 2) (Fin 3)) = 22 := by
  rw [natCard_left_eq_fintypeCard]; decide

private theorem card_twoSided_zmod2_three_zero :
    Nat.card (twoSidedKOrthogonalSet (0 : ZMod 2) (Fin 3)) = 10 := by
  rw [natCard_twoSided_eq_fintypeCard]; decide

private theorem card_left_zmod2_three_one :
    Nat.card (leftKOrthogonalSet (1 : ZMod 2) (Fin 3)) = 6 := by
  rw [natCard_left_eq_fintypeCard]; decide

private theorem card_twoSided_zmod2_three_one :
    Nat.card (twoSidedKOrthogonalSet (1 : ZMod 2) (Fin 3)) = 6 := by
  rw [natCard_twoSided_eq_fintypeCard]; decide

private theorem card_left_zmod3_two_zero :
    Nat.card (leftKOrthogonalSet (0 : ZMod 3) (Fin 2)) = 1 := by
  rw [natCard_left_eq_fintypeCard]; decide

private theorem card_twoSided_zmod3_two_zero :
    Nat.card (twoSidedKOrthogonalSet (0 : ZMod 3) (Fin 2)) = 1 := by
  rw [natCard_twoSided_eq_fintypeCard]; decide

private theorem card_left_zmod3_two_one :
    Nat.card (leftKOrthogonalSet (1 : ZMod 3) (Fin 2)) = 8 := by
  rw [natCard_left_eq_fintypeCard]; decide

private theorem card_twoSided_zmod3_two_one :
    Nat.card (twoSidedKOrthogonalSet (1 : ZMod 3) (Fin 2)) = 8 := by
  rw [natCard_twoSided_eq_fintypeCard]; decide

/-- Fast row-by-row counter for `3 × 3` matrices over `ZMod 3` via `Nat` triples in `{0, 1, 2}`. -/
private def nat3Elems : List ℕ := [0, 1, 2]

private lemma mem_nat3Elems (x : ZMod 3) : x.val ∈ nat3Elems := by
  fin_cases x <;> decide

private def dot3Nat (r s : ℕ × ℕ × ℕ) : ℕ :=
  (r.1 * s.1 + r.2.1 * s.2.1 + r.2.2 * s.2.2) % 3

private lemma dotProduct_fin3_val (u v : Fin 3 → ZMod 3) :
    (u ⬝ᵥ v).val = dot3Nat (u 0 |>.val, u 1 |>.val, u 2 |>.val)
      (v 0 |>.val, v 1 |>.val, v 2 |>.val) := by
  simp only [dotProduct, Fin.sum_univ_three, dot3Nat, ZMod.val_add, ZMod.val_mul]
  norm_num [Nat.add_mod, Nat.mul_mod]

private def isRightKOrth3Nat (k : ℕ) (r0 r1 r2 : ℕ × ℕ × ℕ) : Bool :=
  (dot3Nat r0 r0 == k) && (dot3Nat r0 r1 == 0) && (dot3Nat r0 r2 == 0) &&
  (dot3Nat r1 r1 == k) && (dot3Nat r1 r2 == 0) && (dot3Nat r2 r2 == k)

private def isTwoSidedKOrth3Nat (k : ℕ) (r0 r1 r2 : ℕ × ℕ × ℕ) : Bool :=
  isRightKOrth3Nat k r0 r1 r2 &&
    ((r0.1 * r0.1 + r1.1 * r1.1 + r2.1 * r2.1) % 3 == k) &&
    ((r0.2.1 * r0.2.1 + r1.2.1 * r1.2.1 + r2.2.1 * r2.2.1) % 3 == k) &&
    ((r0.2.2 * r0.2.2 + r1.2.2 * r1.2.2 + r2.2.2 * r2.2.2) % 3 == k) &&
    ((r0.1 * r0.2.1 + r1.1 * r1.2.1 + r2.1 * r2.2.1) % 3 == 0) &&
    ((r0.1 * r0.2.2 + r1.1 * r1.2.2 + r2.1 * r2.2.2) % 3 == 0) &&
    ((r0.2.1 * r0.2.2 + r1.2.1 * r1.2.2 + r2.2.1 * r2.2.2) % 3 == 0)

private def nat3Triples : List (ℕ × ℕ × ℕ) :=
  nat3Elems.flatMap fun a ↦
    nat3Elems.flatMap fun b ↦
      nat3Elems.map fun c ↦ (a, b, c)

private def sum3 (f : ℕ → ℕ) : ℕ := f 0 + f 1 + f 2

private def sum27 (g : ℕ × ℕ × ℕ → ℕ) : ℕ :=
  sum3 fun a ↦ sum3 fun b ↦ sum3 fun c ↦ g (a, b, c)

private def count3Nat (p : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Bool) : ℕ :=
  sum27 fun r0 ↦ sum27 fun r1 ↦ sum27 fun r2 ↦ if p r0 r1 r2 then 1 else 0

private lemma sum_nat3Elems (f : ℕ → ℕ) :
    (nat3Elems.map f).sum = sum3 f := by
  simp [nat3Elems, sum3, Nat.add_assoc]

private lemma sum_flatMap_nat {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma sum_nat3Triples (g : ℕ × ℕ × ℕ → ℕ) :
    (nat3Triples.map g).sum = sum27 g := by
  simp only [nat3Triples, sum_flatMap_nat, List.map_map, sum_nat3Elems, sum27, Function.comp_def]

private def vecToNat3 (v : Fin 3 → ZMod 3) : ℕ × ℕ × ℕ :=
  ((v 0).val, (v 1).val, (v 2).val)

private lemma vecToNat3_injective : Function.Injective vecToNat3 := by
  intro u v h
  simp only [vecToNat3, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact ZMod.val_injective 3 h.1
  · exact ZMod.val_injective 3 h.2.1
  · exact ZMod.val_injective 3 h.2.2

private lemma mem_nat3Triples_vecToNat3 (v : Fin 3 → ZMod 3) :
    vecToNat3 v ∈ nat3Triples := by
  unfold nat3Triples vecToNat3
  rw [List.mem_flatMap]
  refine ⟨(v 0).val, mem_nat3Elems _, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨(v 1).val, mem_nat3Elems _, ?_⟩
  rw [List.mem_map]
  exact ⟨(v 2).val, mem_nat3Elems _, rfl⟩

private lemma nodup_nat3Triples : nat3Triples.Nodup := by
  decide

private lemma length_nat3Triples : nat3Triples.length = 27 := by
  decide

private lemma length_list_product {α β : Type*} (l1 : List α) (l2 : List β) :
    (l1.product l2).length = l1.length * l2.length := by
  simp [List.product]

private lemma count3Nat_eq_card
    (p : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → Bool) :
    count3Nat p =
      Fintype.card {t : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) //
        p (vecToNat3 t.1) (vecToNat3 t.2.1) (vecToNat3 t.2.2) = true} := by
  let g : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) →
      (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
    fun t ↦ (vecToNat3 t.1, vecToNat3 t.2.1, vecToNat3 t.2.2)
  have hg_inj : Function.Injective g := by
    intro a b h
    simp only [g, Prod.mk.injEq] at h
    exact Prod.ext (vecToNat3_injective h.1)
      (Prod.ext (vecToNat3_injective h.2.1) (vecToNat3_injective h.2.2))
  let L := nat3Triples.product (nat3Triples.product nat3Triples)
  have hnodup : L.Nodup :=
    nodup_nat3Triples.product (nodup_nat3Triples.product nodup_nat3Triples)
  let sL : Finset ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
    ⟨Multiset.ofList L, Multiset.coe_nodup.mpr hnodup⟩
  have himg_eq : Finset.univ.image g = sL := by
    refine Finset.eq_of_subset_of_card_le (fun q hq ↦ ?_) ?_
    · obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hq
      simp [sL, L, g, mem_nat3Triples_vecToNat3]
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
      have hcardL : sL.card = 19683 := by
        simp [sL, L, length_list_product, length_nat3Triples]
      rw [hcardL]
      simp [Fintype.card_prod, ZMod.card]
  have hfilter_eq :
      Finset.map ⟨g, hg_inj⟩
        (Finset.univ.filter fun x ↦ p (vecToNat3 x.1) (vecToNat3 x.2.1) (vecToNat3 x.2.2) = true) =
      sL.filter fun q ↦ p q.1 q.2.1 q.2.2 = true := by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, ← himg_eq, Finset.mem_image, g, Prod.exists]
    constructor
    · rintro ⟨a, b, c, hp, rfl⟩
      exact ⟨⟨a, b, c, rfl⟩, hp⟩
    · rintro ⟨⟨a, b, c, rfl⟩, hp⟩
      exact ⟨a, b, c, hp, rfl⟩
  rw [Fintype.card_subtype, ← Finset.card_map ⟨g, hg_inj⟩, hfilter_eq, Finset.card_filter,
    Finset.sum_mk, Multiset.map_coe, Multiset.sum_coe]
  simp only [count3Nat, L, List.product, sum_flatMap_nat, List.map_map, sum_nat3Triples,
    Function.comp_def]

private lemma isRightKOrthogonal_fin3_iff_nat (k : ZMod 3)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) :
    IsRightKOrthogonal k A ↔
      isRightKOrth3Nat k.val (vecToNat3 (A 0)) (vecToNat3 (A 1)) (vecToNat3 (A 2)) = true := by
  rw [isRightKOrthogonal_iff]
  simp only [isRightKOrth3Nat, Bool.and_eq_true, beq_iff_eq, ← dotProduct_fin3_val,
    vecToNat3, (ZMod.val_injective 3).eq_iff]
  constructor
  · intro h
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using congrFun (congrFun h 0) 0
    · simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using congrFun (congrFun h 0) 1
    · simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using congrFun (congrFun h 0) 2
    · simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using congrFun (congrFun h 1) 1
    · simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using congrFun (congrFun h 1) 2
    · simpa [Matrix.mul_apply, dotProduct, Fin.sum_univ_three] using congrFun (congrFun h 2) 2
  · rintro ⟨⟨⟨⟨⟨h00, h01⟩, h02⟩, h11⟩, h12⟩, h22⟩
    have h01' : A 0 ⬝ᵥ A 1 = 0 := (ZMod.val_injective 3) (h01.trans ZMod.val_zero.symm)
    have h02' : A 0 ⬝ᵥ A 2 = 0 := (ZMod.val_injective 3) (h02.trans ZMod.val_zero.symm)
    have h12' : A 1 ⬝ᵥ A 2 = 0 := (ZMod.val_injective 3) (h12.trans ZMod.val_zero.symm)
    have h10 : A 1 ⬝ᵥ A 0 = 0 := by rw [dotProduct_comm]; exact h01'
    have h20 : A 2 ⬝ᵥ A 0 = 0 := by rw [dotProduct_comm]; exact h02'
    have h21 : A 2 ⬝ᵥ A 1 = 0 := by rw [dotProduct_comm]; exact h12'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_three, Fin.isValue, ↓reduceIte, mul_one] <;>
      simp only [dotProduct, Fin.sum_univ_three, Fin.isValue] at * <;> assumption

private lemma val_mul_sum_mod_three (a0 a1 b0 b1 c0 c1 : ZMod 3) :
    (a0.val * a1.val + b0.val * b1.val + c0.val * c1.val) % 3 =
      (a0 * a1 + b0 * b1 + c0 * c1).val := by
  simp only [ZMod.val_add, ZMod.val_mul]
  norm_num [Nat.add_mod, Nat.mul_mod]

private lemma isKOrthogonal_fin3_iff_nat (k : ZMod 3)
    (A : Matrix (Fin 3) (Fin 3) (ZMod 3)) :
    IsKOrthogonal k A ↔
      isTwoSidedKOrth3Nat k.val (vecToNat3 (A 0)) (vecToNat3 (A 1)) (vecToNat3 (A 2)) = true := by
  rw [isKOrthogonal_iff, and_comm, isRightKOrthogonal_fin3_iff_nat, isLeftKOrthogonal_iff]
  simp only [isTwoSidedKOrth3Nat, Bool.and_eq_true, beq_iff_eq, vecToNat3, and_assoc]
  refine and_congr_right fun _ ↦ ?_
  simp only [val_mul_sum_mod_three, (ZMod.val_injective 3).eq_iff]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 0) 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 1) 1
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 2) 2
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 0) 1
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 0) 2
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun h 1) 2
  · rintro ⟨d0, d1, d2, c01, c02, c12⟩
    have c01' : A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 = 0 :=
      (ZMod.val_injective 3) (c01.trans ZMod.val_zero.symm)
    have c02' : A 0 0 * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2 = 0 :=
      (ZMod.val_injective 3) (c02.trans ZMod.val_zero.symm)
    have c12' : A 0 1 * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2 = 0 :=
      (ZMod.val_injective 3) (c12.trans ZMod.val_zero.symm)
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using d0
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using c01'
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using c02'
    · have h10 : A 0 1 * A 0 0 + A 1 1 * A 1 0 + A 2 1 * A 2 0 = 0 := by
        calc A 0 1 * A 0 0 + A 1 1 * A 1 0 + A 2 1 * A 2 0
            = A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 := by ring
          _ = 0 := c01'
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using h10
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using d1
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using c12'
    · have h20 : A 0 2 * A 0 0 + A 1 2 * A 1 0 + A 2 2 * A 2 0 = 0 := by
        calc A 0 2 * A 0 0 + A 1 2 * A 1 0 + A 2 2 * A 2 0
            = A 0 0 * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2 := by ring
          _ = 0 := c02'
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using h20
    · have h21 : A 0 2 * A 0 1 + A 1 2 * A 1 1 + A 2 2 * A 2 1 = 0 := by
        calc A 0 2 * A 0 1 + A 1 2 * A 1 1 + A 2 2 * A 2 1
            = A 0 1 * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2 := by ring
          _ = 0 := c12'
      simpa [Matrix.mul_apply, Fin.sum_univ_three] using h21
    · simpa [Matrix.mul_apply, Fin.sum_univ_three] using d2

private def mat3EquivRows :
    Matrix (Fin 3) (Fin 3) (ZMod 3) ≃
      (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) where
  toFun A := (A 0, A 1, A 2)
  invFun t := Matrix.of fun i j ↦ match i with
    | 0 => t.1 j
    | 1 => t.2.1 j
    | 2 => t.2.2 j
  left_inv A := by ext i j; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨_, _, _⟩; rfl

private theorem card_left_zmod3_three_zero :
    Nat.card (leftKOrthogonalSet (0 : ZMod 3) (Fin 3)) = 105 := by
  rw [natCard_left_eq_natCard_right]
  have heq : rightKOrthogonalSet (0 : ZMod 3) (Fin 3) ≃
      {t : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) //
        isRightKOrth3Nat (0 : ZMod 3).val (vecToNat3 t.1) (vecToNat3 t.2.1)
          (vecToNat3 t.2.2) = true} :=
    Equiv.subtypeEquiv mat3EquivRows fun A ↦
      mem_rightKOrthogonalSet.trans (isRightKOrthogonal_fin3_iff_nat 0 A)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ← count3Nat_eq_card]
  decide

private theorem card_O_zmod3_three_zero :
    Nat.card (twoSidedKOrthogonalSet (0 : ZMod 3) (Fin 3)) = 33 := by
  have heq : twoSidedKOrthogonalSet (0 : ZMod 3) (Fin 3) ≃
      {t : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) //
        isTwoSidedKOrth3Nat (0 : ZMod 3).val (vecToNat3 t.1) (vecToNat3 t.2.1)
          (vecToNat3 t.2.2) = true} :=
    Equiv.subtypeEquiv mat3EquivRows fun A ↦
      mem_twoSidedKOrthogonalSet.trans (isKOrthogonal_fin3_iff_nat 0 A)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ← count3Nat_eq_card]
  decide

private theorem card_left_zmod3_three_one :
    Nat.card (leftKOrthogonalSet (1 : ZMod 3) (Fin 3)) = 48 := by
  rw [natCard_left_eq_natCard_right]
  have heq : rightKOrthogonalSet (1 : ZMod 3) (Fin 3) ≃
      {t : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) //
        isRightKOrth3Nat (1 : ZMod 3).val (vecToNat3 t.1) (vecToNat3 t.2.1)
          (vecToNat3 t.2.2) = true} :=
    Equiv.subtypeEquiv mat3EquivRows fun A ↦
      mem_rightKOrthogonalSet.trans (isRightKOrthogonal_fin3_iff_nat 1 A)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ← count3Nat_eq_card]
  decide

private theorem card_O_zmod3_three_one :
    Nat.card (twoSidedKOrthogonalSet (1 : ZMod 3) (Fin 3)) = 48 := by
  have heq : twoSidedKOrthogonalSet (1 : ZMod 3) (Fin 3) ≃
      {t : (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) × (Fin 3 → ZMod 3) //
        isTwoSidedKOrth3Nat (1 : ZMod 3).val (vecToNat3 t.1) (vecToNat3 t.2.1)
          (vecToNat3 t.2.2) = true} :=
    Equiv.subtypeEquiv mat3EquivRows fun A ↦
      mem_twoSidedKOrthogonalSet.trans (isKOrthogonal_fin3_iff_nat 1 A)
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, ← count3Nat_eq_card]
  decide

end BaseFieldCounts

/-! ### 3. Transporting cardinalities across `R ≃+* R₁ × R₂'` -/

section ProductCardinality

private lemma natCard_left_of_ringEquivProd {R R₁ R₂' : Type*} [CommRing R]
    [CommRing R₁] [CommRing R₂'] (e : R ≃+* R₁ × R₂') (k : R) (n : ℕ) :
    Nat.card (leftKOrthogonalSet k (Fin n)) =
      Nat.card (leftKOrthogonalSet (e k).1 (Fin n)) *
        Nat.card (leftKOrthogonalSet (e k).2 (Fin n)) := by
  have heq : leftKOrthogonalSet k (Fin n) ≃
      leftKOrthogonalSet (e k).1 (Fin n) × leftKOrthogonalSet (e k).2 (Fin n) :=
    { toFun := fun A ↦
        (⟨(A.1.map e).map Prod.fst, mem_leftKOrthogonalSet.mpr
            (isLeftKOrthogonal_prod_iff.mp
              ((isLeftKOrthogonal_map_ringEquiv_iff e).mpr
                (mem_leftKOrthogonalSet.mp A.2))).1⟩,
         ⟨(A.1.map e).map Prod.snd, mem_leftKOrthogonalSet.mpr
            (isLeftKOrthogonal_prod_iff.mp
              ((isLeftKOrthogonal_map_ringEquiv_iff e).mpr
                (mem_leftKOrthogonalSet.mp A.2))).2⟩)
      invFun := fun p ↦
        ⟨(Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j)).map e.symm, by
          rw [mem_leftKOrthogonalSet, ← isLeftKOrthogonal_map_ringEquiv_iff e]
          have hmap : ((Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j)).map e.symm).map e =
              Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j) := by
            ext i j <;> simp
          rw [hmap, isLeftKOrthogonal_prod_iff]
          exact ⟨mem_leftKOrthogonalSet.mp p.1.2, mem_leftKOrthogonalSet.mp p.2.2⟩⟩
      left_inv := fun A ↦ Subtype.ext (by ext i j; simp)
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (by ext i j; simp))
        (Subtype.ext (by ext i j; simp)) }
  rw [Nat.card_congr heq, Nat.card_prod]

private lemma natCard_twoSided_of_ringEquivProd {R R₁ R₂' : Type*} [CommRing R]
    [CommRing R₁] [CommRing R₂'] (e : R ≃+* R₁ × R₂') (k : R) (n : ℕ) :
    Nat.card (twoSidedKOrthogonalSet k (Fin n)) =
      Nat.card (twoSidedKOrthogonalSet (e k).1 (Fin n)) *
        Nat.card (twoSidedKOrthogonalSet (e k).2 (Fin n)) := by
  have heq : twoSidedKOrthogonalSet k (Fin n) ≃
      twoSidedKOrthogonalSet (e k).1 (Fin n) × twoSidedKOrthogonalSet (e k).2 (Fin n) :=
    { toFun := fun A ↦
        (⟨(A.1.map e).map Prod.fst, mem_twoSidedKOrthogonalSet.mpr
            (isKOrthogonal_prod_iff.mp
              ((isKOrthogonal_map_ringEquiv_iff e).mpr
                (mem_twoSidedKOrthogonalSet.mp A.2))).1⟩,
         ⟨(A.1.map e).map Prod.snd, mem_twoSidedKOrthogonalSet.mpr
            (isKOrthogonal_prod_iff.mp
              ((isKOrthogonal_map_ringEquiv_iff e).mpr
                (mem_twoSidedKOrthogonalSet.mp A.2))).2⟩)
      invFun := fun p ↦
        ⟨(Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j)).map e.symm, by
          rw [mem_twoSidedKOrthogonalSet, ← isKOrthogonal_map_ringEquiv_iff e]
          have hmap : ((Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j)).map e.symm).map e =
              Matrix.of fun i j ↦ (p.1.1 i j, p.2.1 i j) := by
            ext i j <;> simp
          rw [hmap, isKOrthogonal_prod_iff]
          exact ⟨mem_twoSidedKOrthogonalSet.mp p.1.2, mem_twoSidedKOrthogonalSet.mp p.2.2⟩⟩
      left_inv := fun A ↦ Subtype.ext (by ext i j; simp)
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (by ext i j; simp))
        (Subtype.ext (by ext i j; simp)) }
  rw [Nat.card_congr heq, Nat.card_prod]

private def zmod6EquivProd : ZMod 6 ≃+* ZMod 2 × ZMod 3 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)

private lemma zmod6EquivProd_zero : zmod6EquivProd 0 = (0, 0) := by
  ext <;> decide

private lemma zmod6EquivProd_one : zmod6EquivProd 1 = (1, 1) := by
  ext <;> decide

private lemma zmod6EquivProd_three : zmod6EquivProd 3 = (1, 0) := by
  ext <;> decide

private lemma zmod6EquivProd_four : zmod6EquivProd 4 = (0, 1) := by
  ext <;> decide

private lemma r2EquivZMod2Prod_v : r2EquivZMod2Prod R2.v = (1, 0) := by
  rw [R2.v_eq_omega]
  ext <;> simp

private lemma r2EquivZMod2Prod_one_add_v : r2EquivZMod2Prod (1 + R2.v) = (0, 1) := by
  rw [r2EquivZMod2Prod.map_add, map_one, r2EquivZMod2Prod_v]
  decide

end ProductCardinality

/-! ### 4. Tables 2, 3, 4, and 5 (`main.tex:261-327`) -/

section Tables

/-- **Table 2 (`main.tex:261-276`)**: cardinalities of $LO_2(k, \mathcal{R}_2) =
RO_2(k, \mathcal{R}_2)$ and $O_2(k, \mathcal{R}_2)$ for $k \in \{0, 1, v, 1+v\}$. -/
theorem table2_r2_fin_two :
    (Nat.card (leftKOrthogonalSet (0 : R2) (Fin 2)) = 16 ∧
      Nat.card (rightKOrthogonalSet (0 : R2) (Fin 2)) = 16 ∧
      Nat.card (twoSidedKOrthogonalSet (0 : R2) (Fin 2)) = 4) ∧
    (Nat.card (leftKOrthogonalSet (1 : R2) (Fin 2)) = 4 ∧
      Nat.card (rightKOrthogonalSet (1 : R2) (Fin 2)) = 4 ∧
      Nat.card (twoSidedKOrthogonalSet (1 : R2) (Fin 2)) = 4) ∧
    (Nat.card (leftKOrthogonalSet R2.v (Fin 2)) = 8 ∧
      Nat.card (rightKOrthogonalSet R2.v (Fin 2)) = 8 ∧
      Nat.card (twoSidedKOrthogonalSet R2.v (Fin 2)) = 4) ∧
    (Nat.card (leftKOrthogonalSet (1 + R2.v) (Fin 2)) = 8 ∧
      Nat.card (rightKOrthogonalSet (1 + R2.v) (Fin 2)) = 8 ∧
      Nat.card (twoSidedKOrthogonalSet (1 + R2.v) (Fin 2)) = 4) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [natCard_left_of_ringEquivProd r2EquivZMod2Prod 0 2, map_zero, Prod.fst_zero,
      Prod.snd_zero, card_left_zmod2_two_zero]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd r2EquivZMod2Prod 0 2,
      map_zero, Prod.fst_zero, Prod.snd_zero, card_left_zmod2_two_zero]
  · rw [natCard_twoSided_of_ringEquivProd r2EquivZMod2Prod 0 2, map_zero, Prod.fst_zero,
      Prod.snd_zero, card_twoSided_zmod2_two_zero]
  · rw [natCard_left_of_ringEquivProd r2EquivZMod2Prod 1 2, map_one, Prod.fst_one,
      Prod.snd_one, card_left_zmod2_two_one]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd r2EquivZMod2Prod 1 2,
      map_one, Prod.fst_one, Prod.snd_one, card_left_zmod2_two_one]
  · rw [natCard_twoSided_of_ringEquivProd r2EquivZMod2Prod 1 2, map_one, Prod.fst_one,
      Prod.snd_one, card_twoSided_zmod2_two_one]
  · rw [natCard_left_of_ringEquivProd r2EquivZMod2Prod R2.v 2, r2EquivZMod2Prod_v,
      card_left_zmod2_two_one, card_left_zmod2_two_zero]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd r2EquivZMod2Prod R2.v 2,
      r2EquivZMod2Prod_v, card_left_zmod2_two_one, card_left_zmod2_two_zero]
  · rw [natCard_twoSided_of_ringEquivProd r2EquivZMod2Prod R2.v 2, r2EquivZMod2Prod_v,
      card_twoSided_zmod2_two_one, card_twoSided_zmod2_two_zero]
  · rw [natCard_left_of_ringEquivProd r2EquivZMod2Prod (1 + R2.v) 2, r2EquivZMod2Prod_one_add_v,
      card_left_zmod2_two_zero, card_left_zmod2_two_one]
  · rw [← natCard_left_eq_natCard_right,
      natCard_left_of_ringEquivProd r2EquivZMod2Prod (1 + R2.v) 2, r2EquivZMod2Prod_one_add_v,
      card_left_zmod2_two_zero, card_left_zmod2_two_one]
  · rw [natCard_twoSided_of_ringEquivProd r2EquivZMod2Prod (1 + R2.v) 2,
      r2EquivZMod2Prod_one_add_v, card_twoSided_zmod2_two_zero, card_twoSided_zmod2_two_one]

/-- **Table 3 (`main.tex:278-293`)**: cardinalities of $LO_3(k, \mathcal{R}_2) =
RO_3(k, \mathcal{R}_2)$ and $O_3(k, \mathcal{R}_2)$ for $k \in \{0, 1, v, 1+v\}$. -/
theorem table3_r2_fin_three :
    (Nat.card (leftKOrthogonalSet (0 : R2) (Fin 3)) = 484 ∧
      Nat.card (rightKOrthogonalSet (0 : R2) (Fin 3)) = 484 ∧
      Nat.card (twoSidedKOrthogonalSet (0 : R2) (Fin 3)) = 100) ∧
    (Nat.card (leftKOrthogonalSet (1 : R2) (Fin 3)) = 36 ∧
      Nat.card (rightKOrthogonalSet (1 : R2) (Fin 3)) = 36 ∧
      Nat.card (twoSidedKOrthogonalSet (1 : R2) (Fin 3)) = 36) ∧
    (Nat.card (leftKOrthogonalSet R2.v (Fin 3)) = 132 ∧
      Nat.card (rightKOrthogonalSet R2.v (Fin 3)) = 132 ∧
      Nat.card (twoSidedKOrthogonalSet R2.v (Fin 3)) = 60) ∧
    (Nat.card (leftKOrthogonalSet (1 + R2.v) (Fin 3)) = 132 ∧
      Nat.card (rightKOrthogonalSet (1 + R2.v) (Fin 3)) = 132 ∧
      Nat.card (twoSidedKOrthogonalSet (1 + R2.v) (Fin 3)) = 60) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [natCard_left_of_ringEquivProd r2EquivZMod2Prod 0 3, map_zero, Prod.fst_zero,
      Prod.snd_zero, card_left_zmod2_three_zero]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd r2EquivZMod2Prod 0 3,
      map_zero, Prod.fst_zero, Prod.snd_zero, card_left_zmod2_three_zero]
  · rw [natCard_twoSided_of_ringEquivProd r2EquivZMod2Prod 0 3, map_zero, Prod.fst_zero,
      Prod.snd_zero, card_twoSided_zmod2_three_zero]
  · rw [natCard_left_of_ringEquivProd r2EquivZMod2Prod 1 3, map_one, Prod.fst_one,
      Prod.snd_one, card_left_zmod2_three_one]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd r2EquivZMod2Prod 1 3,
      map_one, Prod.fst_one, Prod.snd_one, card_left_zmod2_three_one]
  · rw [natCard_twoSided_of_ringEquivProd r2EquivZMod2Prod 1 3, map_one, Prod.fst_one,
      Prod.snd_one, card_twoSided_zmod2_three_one]
  · rw [natCard_left_of_ringEquivProd r2EquivZMod2Prod R2.v 3, r2EquivZMod2Prod_v,
      card_left_zmod2_three_one, card_left_zmod2_three_zero]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd r2EquivZMod2Prod R2.v 3,
      r2EquivZMod2Prod_v, card_left_zmod2_three_one, card_left_zmod2_three_zero]
  · rw [natCard_twoSided_of_ringEquivProd r2EquivZMod2Prod R2.v 3, r2EquivZMod2Prod_v,
      card_twoSided_zmod2_three_one, card_twoSided_zmod2_three_zero]
  · rw [natCard_left_of_ringEquivProd r2EquivZMod2Prod (1 + R2.v) 3, r2EquivZMod2Prod_one_add_v,
      card_left_zmod2_three_zero, card_left_zmod2_three_one]
  · rw [← natCard_left_eq_natCard_right,
      natCard_left_of_ringEquivProd r2EquivZMod2Prod (1 + R2.v) 3, r2EquivZMod2Prod_one_add_v,
      card_left_zmod2_three_zero, card_left_zmod2_three_one]
  · rw [natCard_twoSided_of_ringEquivProd r2EquivZMod2Prod (1 + R2.v) 3,
      r2EquivZMod2Prod_one_add_v, card_twoSided_zmod2_three_zero, card_twoSided_zmod2_three_one]

/-- **Table 4 (`main.tex:295-310`)**: cardinalities of $LO_2(k, \mathbb{Z}_6) =
RO_2(k, \mathbb{Z}_6)$ and $O_2(k, \mathbb{Z}_6)$ for $k \in \{0, 1, 3, 4\}$. -/
theorem table4_zmod6_fin_two :
    (Nat.card (leftKOrthogonalSet (0 : ZMod 6) (Fin 2)) = 4 ∧
      Nat.card (rightKOrthogonalSet (0 : ZMod 6) (Fin 2)) = 4 ∧
      Nat.card (twoSidedKOrthogonalSet (0 : ZMod 6) (Fin 2)) = 2) ∧
    (Nat.card (leftKOrthogonalSet (1 : ZMod 6) (Fin 2)) = 16 ∧
      Nat.card (rightKOrthogonalSet (1 : ZMod 6) (Fin 2)) = 16 ∧
      Nat.card (twoSidedKOrthogonalSet (1 : ZMod 6) (Fin 2)) = 16) ∧
    (Nat.card (leftKOrthogonalSet (3 : ZMod 6) (Fin 2)) = 2 ∧
      Nat.card (rightKOrthogonalSet (3 : ZMod 6) (Fin 2)) = 2 ∧
      Nat.card (twoSidedKOrthogonalSet (3 : ZMod 6) (Fin 2)) = 2) ∧
    (Nat.card (leftKOrthogonalSet (4 : ZMod 6) (Fin 2)) = 32 ∧
      Nat.card (rightKOrthogonalSet (4 : ZMod 6) (Fin 2)) = 32 ∧
      Nat.card (twoSidedKOrthogonalSet (4 : ZMod 6) (Fin 2)) = 16) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [natCard_left_of_ringEquivProd zmod6EquivProd 0 2, zmod6EquivProd_zero,
      card_left_zmod2_two_zero, card_left_zmod3_two_zero]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd zmod6EquivProd 0 2,
      zmod6EquivProd_zero, card_left_zmod2_two_zero, card_left_zmod3_two_zero]
  · rw [natCard_twoSided_of_ringEquivProd zmod6EquivProd 0 2, zmod6EquivProd_zero,
      card_twoSided_zmod2_two_zero, card_twoSided_zmod3_two_zero]
  · rw [natCard_left_of_ringEquivProd zmod6EquivProd 1 2, zmod6EquivProd_one,
      card_left_zmod2_two_one, card_left_zmod3_two_one]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd zmod6EquivProd 1 2,
      zmod6EquivProd_one, card_left_zmod2_two_one, card_left_zmod3_two_one]
  · rw [natCard_twoSided_of_ringEquivProd zmod6EquivProd 1 2, zmod6EquivProd_one,
      card_twoSided_zmod2_two_one, card_twoSided_zmod3_two_one]
  · rw [natCard_left_of_ringEquivProd zmod6EquivProd 3 2, zmod6EquivProd_three,
      card_left_zmod2_two_one, card_left_zmod3_two_zero]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd zmod6EquivProd 3 2,
      zmod6EquivProd_three, card_left_zmod2_two_one, card_left_zmod3_two_zero]
  · rw [natCard_twoSided_of_ringEquivProd zmod6EquivProd 3 2, zmod6EquivProd_three,
      card_twoSided_zmod2_two_one, card_twoSided_zmod3_two_zero]
  · rw [natCard_left_of_ringEquivProd zmod6EquivProd 4 2, zmod6EquivProd_four,
      card_left_zmod2_two_zero, card_left_zmod3_two_one]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd zmod6EquivProd 4 2,
      zmod6EquivProd_four, card_left_zmod2_two_zero, card_left_zmod3_two_one]
  · rw [natCard_twoSided_of_ringEquivProd zmod6EquivProd 4 2, zmod6EquivProd_four,
      card_twoSided_zmod2_two_zero, card_twoSided_zmod3_two_one]

/-- **Table 5 (`main.tex:312-327`)**: cardinalities of $LO_3(k, \mathbb{Z}_6) =
RO_3(k, \mathbb{Z}_6)$ and $O_3(k, \mathbb{Z}_6)$ for $k \in \{0, 1, 3, 4\}$. -/
theorem table5_zmod6_fin_three :
    (Nat.card (leftKOrthogonalSet (0 : ZMod 6) (Fin 3)) = 2310 ∧
      Nat.card (rightKOrthogonalSet (0 : ZMod 6) (Fin 3)) = 2310 ∧
      Nat.card (twoSidedKOrthogonalSet (0 : ZMod 6) (Fin 3)) = 330) ∧
    (Nat.card (leftKOrthogonalSet (1 : ZMod 6) (Fin 3)) = 288 ∧
      Nat.card (rightKOrthogonalSet (1 : ZMod 6) (Fin 3)) = 288 ∧
      Nat.card (twoSidedKOrthogonalSet (1 : ZMod 6) (Fin 3)) = 288) ∧
    (Nat.card (leftKOrthogonalSet (3 : ZMod 6) (Fin 3)) = 630 ∧
      Nat.card (rightKOrthogonalSet (3 : ZMod 6) (Fin 3)) = 630 ∧
      Nat.card (twoSidedKOrthogonalSet (3 : ZMod 6) (Fin 3)) = 198) ∧
    (Nat.card (leftKOrthogonalSet (4 : ZMod 6) (Fin 3)) = 1056 ∧
      Nat.card (rightKOrthogonalSet (4 : ZMod 6) (Fin 3)) = 1056 ∧
      Nat.card (twoSidedKOrthogonalSet (4 : ZMod 6) (Fin 3)) = 480) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [natCard_left_of_ringEquivProd zmod6EquivProd 0 3, zmod6EquivProd_zero,
      card_left_zmod2_three_zero, card_left_zmod3_three_zero]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd zmod6EquivProd 0 3,
      zmod6EquivProd_zero, card_left_zmod2_three_zero, card_left_zmod3_three_zero]
  · rw [natCard_twoSided_of_ringEquivProd zmod6EquivProd 0 3, zmod6EquivProd_zero,
      card_twoSided_zmod2_three_zero, card_O_zmod3_three_zero]
  · rw [natCard_left_of_ringEquivProd zmod6EquivProd 1 3, zmod6EquivProd_one,
      card_left_zmod2_three_one, card_left_zmod3_three_one]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd zmod6EquivProd 1 3,
      zmod6EquivProd_one, card_left_zmod2_three_one, card_left_zmod3_three_one]
  · rw [natCard_twoSided_of_ringEquivProd zmod6EquivProd 1 3, zmod6EquivProd_one,
      card_twoSided_zmod2_three_one, card_O_zmod3_three_one]
  · rw [natCard_left_of_ringEquivProd zmod6EquivProd 3 3, zmod6EquivProd_three,
      card_left_zmod2_three_one, card_left_zmod3_three_zero]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd zmod6EquivProd 3 3,
      zmod6EquivProd_three, card_left_zmod2_three_one, card_left_zmod3_three_zero]
  · rw [natCard_twoSided_of_ringEquivProd zmod6EquivProd 3 3, zmod6EquivProd_three,
      card_twoSided_zmod2_three_one, card_O_zmod3_three_zero]
  · rw [natCard_left_of_ringEquivProd zmod6EquivProd 4 3, zmod6EquivProd_four,
      card_left_zmod2_three_zero, card_left_zmod3_three_one]
  · rw [← natCard_left_eq_natCard_right, natCard_left_of_ringEquivProd zmod6EquivProd 4 3,
      zmod6EquivProd_four, card_left_zmod2_three_zero, card_left_zmod3_three_one]
  · rw [natCard_twoSided_of_ringEquivProd zmod6EquivProd 4 3, zmod6EquivProd_four,
      card_twoSided_zmod2_three_zero, card_O_zmod3_three_one]

end Tables

end Papers.arxiv_2103_05592

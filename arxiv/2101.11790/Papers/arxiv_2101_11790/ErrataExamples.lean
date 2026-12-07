module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Labib Haddad, "A propos des nombres de
   Conway: Lettre \`a un ami", arXiv:2101.11790 (v2), https://arxiv.org/abs/2101.11790. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11790.Multiplication

import Mathlib.SetTheory.Ordinal.Family

/-!
# Counterexamples for Compiled-Source Discrepancies in `Conway.tex`

This module formalizes concrete counterexamples on `SurrealNumber.{u}` for the six false
claims and typographical slips in Labib Haddad's *A propos des nombres de Conway : Lettre à un
ami* (`arXiv:2101.11790v2`), and links each one to the sharp repair proved in `CutNumbers.lean`,
`Addition.lean`, `RingStructure.lean`, and `Multiplication.lean`.

## Main declarations

- `Errata.intimateName_negTwo`, `Errata.intimateName_negHalf`,
  `Errata.gen2_cut_display_counterexample`: verifies `(∅ | {-1, 0, 1})` names `negTwo = -2` and
  `({-1} | {0, 1})` names `negHalf = -1/2`, refuting the cut-label shift in the displayed chain
  `-2 < -1 < ( | -1, 0, 1) < 0 < (-1 | 0, 1) < 1 < 2` (`Conway.tex` line 379); sharp repair in
  `SurrealNumber.gen_le_two_chain`.
- `Errata.naiveSumName`, `Errata.naiveSumName_one_zero_not_isNameOf`,
  `Errata.naiveSumName_one_half_not_isNameOf`: refutes the naive intimate-name sum formula
  `{A + B | X + Y}` (`Conway.tex` line 579) at `(1, 0)` and `(1, half)`; sharp repair in
  `SurrealNumber.addName_isNameOf`.
- `Errata.typo_pos_mul_counterexample`: exhibits `¬ (0 < 0)` and the witness `x = -1, y = 1`
  against `∀ x y, 0 < y → 0 < x * y` for the typographical slip `0 > 0 et y > 0`
  (`Conway.tex` line 634); sharp repair in `SurrealNumber.mul_pos`.
- `Errata.dextronome_naive_empty_at_one`, `Errata.dextronome_naive_not_cofinal_at_one`,
  `Errata.naiveDextronome`, `Errata.dextronome_naive_not_isNameOf_one`: refutes cofinality and
  naming for `A ∩ ]0, a[` at `a = 1` (`Conway.tex` lines 639–640); sharp repair in
  `SurrealNumber.exists_dextronome_of_pos`.
- `Errata.twoDextronome`, `Errata.halfDextronome`, `Errata.naiveDextronomeMulName`,
  `Errata.naiveDextronomeMul_two_two_not_isNameOf`,
  `Errata.naiveDextronomeMul_half_half_not_isNameOf`: refutes `{X · Y | U · V}` as a product
  name for dextronomes (`Conway.tex` lines 657–658), both at `(two, two)` and at `(half, half)`
  with nonempty left and right sets; sharp repair in `SurrealNumber.mulName_isNameOf`.
- `Errata.naiveInvLeft`, `Errata.naiveInvRight`, `Errata.naiveInv_half_not_setLtSet`,
  `Errata.naiveInv_two_not_setLtSet`, `Errata.naiveInv_not_small`: refutes the naive inverse
  name `{z > 0 : z · A < 1 | z > 0 : z · B > 1}` (`Conway.tex` line 663) both for failing
  `SetLtSet` (at `half` and `two`) and for failing `Small.{u}` (at `two`); sharp repair in
  `SurrealNumber.conwayInvName_isNameOf`.

## Source correspondence

- `Conway.tex` lines 379, 579, 634, 639–640, 657–658, and 663.

## Formalization Notes

All results in this module document compiled-source discrepancies and link to their repairs.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

namespace Errata

open SurrealNumber

/-! ### Explicit Intimate Names of `1` and `2` -/

private theorem eq_one_of_gen_eq_one_pos {w : SurrealNumber.{u}} (hg : gen w = 1)
    (hpos : 0 < w) : w = 1 := by
  refine ext_of_gen_eq (hg.trans gen_one.symm) fun u hu ↦ ?_
  rw [hg, Order.lt_one_iff] at hu
  rw [eq_zero_of_gen_eq_zero hu]
  exact iff_of_true (le_of_lt hpos) (le_of_lt SurrealNumber.zero_lt_one)

private theorem eq_negOne_zero_one_of_gen_lt_two {w : SurrealNumber.{u}} (hg : gen w < 2) :
    w = -1 ∨ w = 0 ∨ w = 1 := by
  rw [Order.lt_two_iff] at hg
  rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ gen w) with hz | hpos
  · exact Or.inr (Or.inl (eq_zero_of_gen_eq_zero hz.symm))
  · have hg1 : gen w = 1 := le_antisymm hg (Order.one_le_iff_pos.mpr hpos)
    rcases lt_trichotomy w 0 with hw0 | rfl | h0w
    · exact Or.inl (neg_eq_iff_eq_neg.mp
        (eq_one_of_gen_eq_one_pos ((gen_neg w).trans hg1) (neg_pos.mpr hw0)))
    · simp at hg1
    · exact Or.inr (Or.inr (eq_one_of_gen_eq_one_pos hg1 h0w))

/-- The left set of the intimate name of `1` is `{0}`. -/
theorem intimateName_one_left : (intimateName (1 : SurrealNumber.{u})).left = {0} := by
  ext z
  simp only [intimateName_left, Set.mem_image, mem_leftSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨t, _, ht⟩ ↦ ?_, fun ht ↦ ?_⟩
  · subst ht
    exact eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp (lt_of_lt_of_eq t.gen_lt gen_one))
  · rw [ht]
    exact ⟨⟨0, by simp⟩, le_of_lt SurrealNumber.zero_lt_one, rfl⟩

/-- The right set of the intimate name of `1` is empty. -/
theorem intimateName_one_right : (intimateName (1 : SurrealNumber.{u})).right = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, intimateName_right]
  rintro z ⟨t, ht, rfl⟩
  have ht0 : t.val = 0 :=
    eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp (lt_of_lt_of_eq t.gen_lt gen_one))
  exact lt_asymm SurrealNumber.zero_lt_one (ht0 ▸ mem_rightSet_iff.mp ht)

/-- The left set of the intimate name of `two` is `{-1, 0, 1}`. -/
theorem intimateName_two_left :
    (intimateName (two : SurrealNumber.{u})).left = {-1, 0, 1} := by
  ext z
  simp only [intimateName_left, Set.mem_image, mem_leftSet_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨t, _, ht⟩ ↦ ?_, ?_⟩
  · subst ht
    exact eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_two)
  · have h02 : (0 : SurrealNumber.{u}) < two :=
      SurrealNumber.zero_lt_one.trans SurrealNumber.one_lt_two
    rintro (rfl | rfl | rfl)
    · refine ⟨⟨-1, ?_⟩, le_of_lt ((neg_lt_zero.mpr SurrealNumber.zero_lt_one).trans h02), rfl⟩
      rw [gen_two, gen_neg, gen_one]
      exact_mod_cast (by decide : (1 : ℕ) < 2)
    · refine ⟨⟨0, ?_⟩, le_of_lt h02, rfl⟩
      rw [gen_two, gen_zero]
      exact_mod_cast (by decide : (0 : ℕ) < 2)
    · refine ⟨⟨1, ?_⟩, le_of_lt SurrealNumber.one_lt_two, rfl⟩
      rw [gen_two, gen_one]
      exact_mod_cast (by decide : (1 : ℕ) < 2)

/-- The right set of the intimate name of `two` is empty. -/
theorem intimateName_two_right : (intimateName (two : SurrealNumber.{u})).right = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, intimateName_right]
  rintro z ⟨t, ht, rfl⟩
  have hgt : two < t.val := mem_rightSet_iff.mp ht
  have h02 : (0 : SurrealNumber.{u}) < two :=
    SurrealNumber.zero_lt_one.trans SurrealNumber.one_lt_two
  rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_two) with h | h | h
  · rw [h] at hgt
    exact lt_asymm ((neg_lt_zero.mpr SurrealNumber.zero_lt_one).trans h02) hgt
  · rw [h] at hgt
    exact lt_asymm h02 hgt
  · rw [h] at hgt
    exact lt_asymm SurrealNumber.one_lt_two hgt

/-! ### 1. Cut-Label Shift in the Generation-2 Displayed Chain (`Conway.tex` line 379) -/

/-- The intimate name of `negTwo` is `(∅ | {-1, 0, 1})`. -/
theorem intimateName_negTwo :
    (intimateName (negTwo : SurrealNumber.{u})).left = ∅ ∧
      (intimateName (negTwo : SurrealNumber.{u})).right = {-1, 0, 1} := by
  have hchain := gen_le_two_chain.{u, u, u, u}
  have hn2_lt : (negTwo : SurrealNumber.{u}) < -1 := by
    simpa only [negOne_eq_neg_one] using hchain.1
  have hn2_0 : (negTwo : SurrealNumber.{u}) < 0 :=
    hn2_lt.trans (neg_lt_zero.mpr SurrealNumber.zero_lt_one)
  have hn2_1 : (negTwo : SurrealNumber.{u}) < 1 := hn2_0.trans SurrealNumber.zero_lt_one
  refine ⟨?_, ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem, intimateName_left]
    rintro z ⟨t, hle, rfl⟩
    have hlt := mem_leftSet_iff.mp hle
    rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_negTwo) with h | h | h
    · exact not_lt_of_ge (h ▸ hlt) hn2_lt
    · exact not_lt_of_ge (h ▸ hlt) hn2_0
    · exact not_lt_of_ge (h ▸ hlt) hn2_1
  · ext z
    simp only [intimateName_right, Set.mem_image, mem_rightSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨t, _, ht⟩ ↦ ?_, ?_⟩
    · subst ht
      exact eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_negTwo)
    · rintro (rfl | rfl | rfl)
      · refine ⟨⟨-1, ?_⟩, hn2_lt, rfl⟩
        rw [gen_negTwo, gen_neg, gen_one]
        exact_mod_cast (by decide : (1 : ℕ) < 2)
      · refine ⟨⟨0, ?_⟩, hn2_0, rfl⟩
        rw [gen_negTwo, gen_zero]
        exact_mod_cast (by decide : (0 : ℕ) < 2)
      · refine ⟨⟨1, ?_⟩, hn2_1, rfl⟩
        rw [gen_negTwo, gen_one]
        exact_mod_cast (by decide : (1 : ℕ) < 2)

/-- The intimate name of `negHalf` is `({-1} | {0, 1})`. -/
theorem intimateName_negHalf :
    (intimateName (negHalf : SurrealNumber.{u})).left = {-1} ∧
      (intimateName (negHalf : SurrealNumber.{u})).right = {0, 1} := by
  have hchain := gen_le_two_chain.{u, u, u, u}
  have hn1_nh : (-1 : SurrealNumber.{u}) < negHalf := by
    simpa only [negOne_eq_neg_one] using hchain.2.1
  have hnh_0 : (negHalf : SurrealNumber.{u}) < 0 := hchain.2.2.1
  have hnh_1 : (negHalf : SurrealNumber.{u}) < 1 := hnh_0.trans SurrealNumber.zero_lt_one
  refine ⟨?_, ?_⟩
  · ext z
    simp only [intimateName_left, Set.mem_image, mem_leftSet_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨t, hle, ht⟩ ↦ ?_, ?_⟩
    · subst ht
      rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_negHalf) with
          h | h | h
      · exact h
      · exact absurd (h ▸ hle) (not_le_of_gt hnh_0)
      · exact absurd (h ▸ hle) (not_le_of_gt hnh_1)
    · rintro rfl
      refine ⟨⟨-1, ?_⟩, le_of_lt hn1_nh, rfl⟩
      rw [gen_negHalf, gen_neg, gen_one]
      exact_mod_cast (by decide : (1 : ℕ) < 2)
  · ext z
    simp only [intimateName_right, Set.mem_image, mem_rightSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨t, hgt, ht⟩ ↦ ?_, ?_⟩
    · subst ht
      rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_negHalf) with
          h | h | h
      · exact absurd (h ▸ hgt) (lt_asymm hn1_nh)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · refine ⟨⟨0, ?_⟩, hnh_0, rfl⟩
        rw [gen_negHalf, gen_zero]
        exact_mod_cast (by decide : (0 : ℕ) < 2)
      · refine ⟨⟨1, ?_⟩, hnh_1, rfl⟩
        rw [gen_negHalf, gen_one]
        exact_mod_cast (by decide : (1 : ℕ) < 2)

/-- Counterexample refuting the cut-label shift `-2 < -1 < (∅ | -1, 0, 1) < 0 < (-1 | 0, 1) < 1 < 2`
displayed at `Conway.tex` line 379, where `(∅ | -1, 0, 1) = negTwo` and `(-1 | 0, 1) = negHalf`.
The sharp repair is `SurrealNumber.gen_le_two_chain`. -/
theorem gen2_cut_display_counterexample :
    ¬ ((negOne : SurrealNumber.{u}) < negTwo) ∧
      ¬ ((0 : SurrealNumber.{u}) < negHalf) :=
  ⟨not_lt_of_gt gen_le_two_chain.{u, u, u, u}.1,
    not_lt_of_gt gen_le_two_chain.{u, u, u, u}.2.2.1⟩

/-! ### 2. Naive Intimate-Name Addition (`{A + B | X + Y}`) -/

/-- The naive intimate-name sum `{A + B | X + Y}` formed from the intimate names `{A | X}` of `a`
and `{B | Y}` of `b`. -/
noncomputable def naiveSumName (a b : SurrealNumber.{u}) : Name.{u} where
  left := setAddSet (intimateName a).left (intimateName b).left
  right := setAddSet (intimateName a).right (intimateName b).right
  small_left := by
    have := (intimateName a).small_left
    have := (intimateName b).small_left
    infer_instance
  small_right := by
    have := (intimateName a).small_right
    have := (intimateName b).small_right
    infer_instance
  lt := by
    have ha := mem_setOpenInterval_iff.mp
      ((isNameOf_iff_witness (intimateName a) a).mp (intimateName_isNameOf a)).1
    have hb := mem_setOpenInterval_iff.mp
      ((isNameOf_iff_witness (intimateName b) b).mp (intimateName_isNameOf b)).1
    rw [setLtEl_def, elLtSet_def] at ha hb
    refine SetLtEl.trans_elLtSet (z := a + b) ?_ ?_
    · rw [setLtEl_def]
      intro z hz
      rw [mem_setAddSet_iff] at hz
      obtain ⟨x, hx, y, hy, rfl⟩ := hz
      exact _root_.add_lt_add (ha.1 x hx) (hb.1 y hy)
    · rw [elLtSet_def]
      intro w hw
      rw [mem_setAddSet_iff] at hw
      obtain ⟨u, hu, v, hv, rfl⟩ := hw
      exact _root_.add_lt_add (ha.2 u hu) (hb.2 v hv)

/-- Definitional unfolding of `naiveSumName`. -/
theorem naiveSumName_def (a b : SurrealNumber.{u}) :
    (naiveSumName a b).left = setAddSet (intimateName a).left (intimateName b).left ∧
      (naiveSumName a b).right = setAddSet (intimateName a).right (intimateName b).right :=
  ⟨rfl, rfl⟩

/-- Left set of `naiveSumName a b`. -/
@[simp]
theorem naiveSumName_left (a b : SurrealNumber.{u}) :
    (naiveSumName a b).left = setAddSet (intimateName a).left (intimateName b).left := by
  rfl

/-- Right set of `naiveSumName a b`. -/
@[simp]
theorem naiveSumName_right (a b : SurrealNumber.{u}) :
    (naiveSumName a b).right = setAddSet (intimateName a).right (intimateName b).right := by
  rfl

/-- At `a = 1` and `b = 0`, `naiveSumName 1 0` evaluates to `0`. -/
theorem naiveSumName_one_zero_val : (naiveSumName (1 : SurrealNumber.{u}) 0).val = 0 := by
  refine (Name.isNameOf_iff _ 0).mp ?_
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right, naiveSumName_left, naiveSumName_right]
  refine ⟨⟨?_, ?_⟩, fun t _ ↦ False.elim (not_lt_zero (lt_of_lt_of_eq t.gen_lt gen_zero)),
    fun t _ ↦ False.elim (not_lt_zero (lt_of_lt_of_eq t.gen_lt gen_zero))⟩
  · intro z hz
    rw [mem_setAddSet_iff, intimateName_zero_left] at hz
    obtain ⟨_, _, _, hy, _⟩ := hz
    exact False.elim hy
  · intro w hw
    rw [mem_setAddSet_iff, intimateName_zero_right] at hw
    obtain ⟨_, _, _, hv, _⟩ := hw
    exact False.elim hv

/-- Counterexample showing `naiveSumName 1 0` fails to name `1 + 0`. -/
theorem naiveSumName_one_zero_not_isNameOf :
    ¬ (naiveSumName (1 : SurrealNumber.{u}) 0).IsNameOf (1 + 0) := by
  rw [Name.isNameOf_iff, naiveSumName_one_zero_val, _root_.add_zero]
  exact ne_of_lt SurrealNumber.zero_lt_one

/-- At `a = 1` and `b = half`, `naiveSumName 1 half` evaluates to `1`. -/
theorem naiveSumName_one_half_val :
    (naiveSumName (1 : SurrealNumber.{u}) half).val = 1 := by
  refine (Name.isNameOf_iff _ 1).mp ?_
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right, naiveSumName_left, naiveSumName_right, intimateName_one_left,
    intimateName_one_right, intimateName_half_left]
  refine ⟨⟨?_, ?_⟩, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · intro z hz
    rw [mem_setAddSet_iff] at hz
    rcases hz with ⟨x, rfl, y, rfl | rfl, rfl⟩
    · rw [_root_.zero_add]
      exact (neg_lt_zero.mpr SurrealNumber.zero_lt_one).trans SurrealNumber.zero_lt_one
    · rw [_root_.zero_add]
      exact SurrealNumber.zero_lt_one
  · intro w hw
    rw [mem_setAddSet_iff] at hw
    obtain ⟨_, hx, _, _, _⟩ := hw
    exact False.elim hx
  · have ht0 : t.val = 0 :=
      eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp (lt_of_lt_of_eq t.gen_lt gen_one))
    refine ⟨0, ?_, le_of_eq ht0⟩
    rw [mem_setAddSet_iff]
    exact ⟨0, rfl, 0, Or.inr rfl, _root_.zero_add 0⟩
  · have ht0 : t.val = 0 :=
      eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp (lt_of_lt_of_eq t.gen_lt gen_one))
    exact False.elim (lt_asymm SurrealNumber.zero_lt_one (ht0 ▸ mem_rightSet_iff.mp ht))

/-- Counterexample showing `naiveSumName 1 half` fails to name `1 + half` because
`(intimateName 1).right = ∅` forces its value to stay at `1 < 1 + half`. -/
theorem naiveSumName_one_half_not_isNameOf :
    ¬ (naiveSumName (1 : SurrealNumber.{u}) half).IsNameOf (1 + half) := by
  rw [Name.isNameOf_iff, naiveSumName_one_half_val]
  exact ne_of_lt (lt_add_of_pos_right 1 zero_lt_half)

/-- Sharp repair at `(1, 0)` and `(1, half)` via `SurrealNumber.addName_isNameOf`. -/
theorem addName_repair_examples :
    (addName (intimateName (1 : SurrealNumber.{u})) (intimateName 0) 1 0
      (intimateName_isNameOf 1) (intimateName_isNameOf 0)).IsNameOf (1 + 0) ∧
    (addName (intimateName (1 : SurrealNumber.{u})) (intimateName half) 1 half
      (intimateName_isNameOf 1) (intimateName_isNameOf half)).IsNameOf (1 + half) :=
  ⟨addName_isNameOf _ _ 1 0 _ _, addName_isNameOf _ _ 1 half _ _⟩

/-! ### 3. Positivity Typo in Multiplication (`0 > 0 et y > 0 ==> x.y > 0`) -/

/-- The inequality `0 < 0` is false, and dropping the `0 < x` premise leaves the false statement
`∀ x y, 0 < y → 0 < x * y`, witnessed by `x = -1, y = 1`. The sharp repair is
`SurrealNumber.mul_pos`. -/
theorem typo_pos_mul_counterexample :
    ¬ ((0 : SurrealNumber.{u}) < 0) ∧
      ¬ (∀ x y : SurrealNumber.{u}, 0 < y → 0 < x * y) := by
  refine ⟨lt_irrefl 0, fun h ↦ ?_⟩
  have hlt := h (-1) 1 SurrealNumber.zero_lt_one
  rw [mul_one, neg_pos] at hlt
  exact lt_asymm SurrealNumber.zero_lt_one hlt

/-! ### 4. Naive Dextronome Construction (`A ∩ ]0, a[`) -/

/-- The naive dextronome candidate `{A ∩ ]0, a[ | B}` constructed from the intimate name
`{A | B}` of `a`. -/
noncomputable def naiveDextronome (a : SurrealNumber.{u}) : Name.{u} where
  left := (intimateName a).left ∩ openInterval 0 a
  right := (intimateName a).right
  small_left := by
    have := (intimateName a).small_left
    exact small_subset Set.inter_subset_left
  small_right := (intimateName a).small_right
  lt := by
    have hlt := (intimateName a).lt
    rw [setLtSet_def] at hlt ⊢
    exact fun x hx y hy ↦ hlt x hx.1 y hy

/-- Definitional unfolding of `naiveDextronome`. -/
theorem naiveDextronome_def (a : SurrealNumber.{u}) :
    (naiveDextronome a).left = (intimateName a).left ∩ openInterval 0 a ∧
      (naiveDextronome a).right = (intimateName a).right :=
  ⟨rfl, rfl⟩

/-- Left set of `naiveDextronome a`. -/
@[simp]
theorem naiveDextronome_left (a : SurrealNumber.{u}) :
    (naiveDextronome a).left = (intimateName a).left ∩ openInterval 0 a := by
  rfl

/-- Right set of `naiveDextronome a`. -/
@[simp]
theorem naiveDextronome_right (a : SurrealNumber.{u}) :
    (naiveDextronome a).right = (intimateName a).right := by
  rfl

/-- At `a = 1 > 0`, the intersection `(intimateName 1).left ∩ ]0, 1[` is empty. -/
theorem dextronome_naive_empty_at_one :
    (intimateName (1 : SurrealNumber.{u})).left ∩ openInterval 0 1 = ∅ := by
  rw [intimateName_one_left, Set.eq_empty_iff_forall_notMem]
  rintro z ⟨hz0, hzint⟩
  rw [Set.mem_singleton_iff] at hz0
  subst hz0
  exact lt_irrefl (0 : SurrealNumber.{u}) (mem_openInterval_iff.mp hzint).1

/-- Consequently, `(intimateName 1).left ∩ ]0, 1[` is not cofinal to `(intimateName 1).left`. -/
theorem dextronome_naive_not_cofinal_at_one :
    ¬ IsCofinalTo ((intimateName (1 : SurrealNumber.{u})).left ∩ openInterval 0 1)
      (intimateName 1).left := by
  rw [dextronome_naive_empty_at_one, intimateName_one_left, isCofinalTo_iff]
  intro h
  obtain ⟨y, hy, _⟩ := h 0 rfl
  exact hy

/-- At `a = 1`, `naiveDextronome 1` evaluates to `0`. -/
theorem dextronome_naive_val_at_one :
    (naiveDextronome (1 : SurrealNumber.{u})).val = 0 := by
  refine (Name.isNameOf_iff _ 0).mp ?_
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right, naiveDextronome_left, naiveDextronome_right, dextronome_naive_empty_at_one,
    intimateName_one_right]
  refine ⟨⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩,
    fun t _ ↦ False.elim (not_lt_zero (lt_of_lt_of_eq t.gen_lt gen_zero)),
    fun t _ ↦ False.elim (not_lt_zero (lt_of_lt_of_eq t.gen_lt gen_zero))⟩

/-- Counterexample showing `naiveDextronome 1` does not name `1`. -/
theorem dextronome_naive_not_isNameOf_one :
    ¬ (naiveDextronome (1 : SurrealNumber.{u})).IsNameOf 1 := by
  rw [Name.isNameOf_iff, dextronome_naive_val_at_one]
  exact ne_of_lt SurrealNumber.zero_lt_one

/-- The explicit dextronome `{half | ∅}` of `1`, illustrating the empty-intersection branch
`(half * 1 | B)` of `SurrealNumber.exists_dextronome_of_pos`. -/
noncomputable def oneDextronome : Name.{u} where
  left := {half}
  right := ∅
  small_left := small_single half
  small_right := inferInstance
  lt := by
    rw [setLtSet_def]
    intro _ _ _ h
    exact False.elim h

/-- Left set of `oneDextronome`. -/
@[simp]
theorem oneDextronome_left : (oneDextronome : Name.{u}).left = {half} := by
  rfl

/-- Right set of `oneDextronome`. -/
@[simp]
theorem oneDextronome_right : (oneDextronome : Name.{u}).right = ∅ := by
  rfl

/-- `{half | ∅}` is a valid dextronome of `1`. -/
theorem oneDextronome_isDextronome : IsDextronome (oneDextronome : Name.{u}) 1 := by
  rw [isDextronome_iff, isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def,
    cutOf_left, cutOf_right, oneDextronome_left, oneDextronome_right]
  refine ⟨SurrealNumber.zero_lt_one,
    ⟨⟨by rintro _ rfl; exact half_lt_one, fun _ h ↦ False.elim h⟩,
      fun t _ ↦ ?_, fun t ht ↦ ?_⟩, ?_, ⟨half, rfl⟩⟩
  · have ht0 : t.val = 0 :=
      eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp (lt_of_lt_of_eq t.gen_lt gen_one))
    exact ⟨half, rfl, ht0 ▸ le_of_lt zero_lt_half⟩
  · have ht0 : t.val = 0 :=
      eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp (lt_of_lt_of_eq t.gen_lt gen_one))
    exact False.elim (lt_asymm SurrealNumber.zero_lt_one (ht0 ▸ mem_rightSet_iff.mp ht))
  · rw [elLtSet_def]
    rintro _ rfl
    exact zero_lt_half

/-! ### 5. Naive Product of Dextronomes (`{X · Y | U · V}`) -/

/-- The dextronome `{1 | ∅}` of `two`. -/
noncomputable def twoDextronome : Name.{u} where
  left := {1}
  right := ∅
  small_left := small_single 1
  small_right := inferInstance
  lt := by
    rw [setLtSet_def]
    intro _ _ _ h
    exact False.elim h

/-- Left set of `twoDextronome`. -/
@[simp]
theorem twoDextronome_left : (twoDextronome : Name.{u}).left = {1} := by
  rfl

/-- Right set of `twoDextronome`. -/
@[simp]
theorem twoDextronome_right : (twoDextronome : Name.{u}).right = ∅ := by
  rfl

/-- `{1 | ∅}` is a dextronome of `two`. -/
theorem twoDextronome_isDextronome : IsDextronome (twoDextronome : Name.{u}) two := by
  rw [isDextronome_iff, isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def,
    cutOf_left, cutOf_right, twoDextronome_left, twoDextronome_right]
  refine ⟨SurrealNumber.zero_lt_one.trans SurrealNumber.one_lt_two,
    ⟨⟨by rintro _ rfl; exact SurrealNumber.one_lt_two, fun _ h ↦ False.elim h⟩,
      fun t _ ↦ ?_, fun t ht ↦ ?_⟩, ?_, ⟨1, rfl⟩⟩
  · refine ⟨1, rfl, ?_⟩
    rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_two) with h | h | h
    · rw [h]
      exact le_of_lt ((neg_lt_zero.mpr SurrealNumber.zero_lt_one).trans SurrealNumber.zero_lt_one)
    · rw [h]
      exact le_of_lt SurrealNumber.zero_lt_one
    · rw [h]
  · have hgt : two < t.val := mem_rightSet_iff.mp ht
    have h02 : (0 : SurrealNumber.{u}) < two :=
      SurrealNumber.zero_lt_one.trans SurrealNumber.one_lt_two
    rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_two) with h | h | h
    · rw [h] at hgt
      exact False.elim (lt_asymm ((neg_lt_zero.mpr SurrealNumber.zero_lt_one).trans h02) hgt)
    · rw [h] at hgt
      exact False.elim (lt_asymm h02 hgt)
    · rw [h] at hgt
      exact False.elim (lt_asymm SurrealNumber.one_lt_two hgt)
  · rw [elLtSet_def]
    rintro _ rfl
    exact SurrealNumber.zero_lt_one

/-- The dextronome `{half * half | 1}` of `half`, having both left and right sets nonempty. -/
noncomputable def halfDextronome : Name.{u} where
  left := {half * half}
  right := {1}
  small_left := small_single (half * half)
  small_right := small_single 1
  lt := by
    rw [setLtSet_def]
    rintro _ rfl _ rfl
    have h1 : (half : SurrealNumber.{u}) * half < half := by
      simpa only [_root_.one_mul] using mul_lt_mul_of_pos_right half_lt_one zero_lt_half
    exact lt_trans h1 half_lt_one

/-- Left set of `halfDextronome`. -/
@[simp]
theorem halfDextronome_left : (halfDextronome : Name.{u}).left = {half * half} := by
  rfl

/-- Right set of `halfDextronome`. -/
@[simp]
theorem halfDextronome_right : (halfDextronome : Name.{u}).right = {1} := by
  rfl

/-- `{half * half | 1}` is a dextronome of `half` with nonempty left and right parts. -/
theorem halfDextronome_isDextronome :
    IsDextronome (halfDextronome : Name.{u}) half ∧
      (halfDextronome : Name.{u}).left.Nonempty ∧
      (halfDextronome : Name.{u}).right.Nonempty := by
  have hpos : (0 : SurrealNumber.{u}) < half * half :=
    SurrealNumber.mul_pos zero_lt_half zero_lt_half
  have hlt : (half : SurrealNumber.{u}) * half < half := by
    simpa only [_root_.one_mul] using mul_lt_mul_of_pos_right half_lt_one zero_lt_half
  refine ⟨?_, ⟨half * half, rfl⟩, ⟨1, rfl⟩⟩
  rw [isDextronome_iff, isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def,
    cutOf_left, cutOf_right, halfDextronome_left, halfDextronome_right]
  refine ⟨zero_lt_half,
    ⟨⟨by rintro _ rfl; exact hlt, by rintro _ rfl; exact half_lt_one⟩,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩, ?_, ⟨half * half, rfl⟩⟩
  · refine ⟨half * half, rfl, ?_⟩
    rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_half) with h | h | h
    · rw [h]
      exact le_of_lt ((neg_lt_zero.mpr SurrealNumber.zero_lt_one).trans hpos)
    · rw [h]
      exact le_of_lt hpos
    · exact False.elim (not_le_of_gt half_lt_one (h ▸ mem_leftSet_iff.mp ht))
  · refine ⟨1, rfl, ?_⟩
    rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_half) with h | h | h
    · exact False.elim (lt_asymm ((neg_lt_zero.mpr SurrealNumber.zero_lt_one).trans zero_lt_half)
        (h ▸ mem_rightSet_iff.mp ht))
    · exact False.elim (lt_asymm zero_lt_half (h ▸ mem_rightSet_iff.mp ht))
    · rw [h]
  · rw [elLtSet_def]
    rintro _ rfl
    exact hpos

/-- The naive product `{X · Y | U · V}` of two positive-left names `{X | U}` and `{Y | V}`. -/
noncomputable def naiveDextronomeMulName (n₁ n₂ : Name.{u})
    (h₁ : ElLtSet 0 n₁.left) (h₂ : ElLtSet 0 n₂.left) : Name.{u} where
  left := setMulSet n₁.left n₂.left
  right := setMulSet n₁.right n₂.right
  small_left := by
    have := n₁.small_left
    have := n₂.small_left
    infer_instance
  small_right := by
    have := n₁.small_right
    have := n₂.small_right
    infer_instance
  lt := by
    rw [setLtSet_def]
    intro a ha b hb
    rw [mem_setMulSet_iff] at ha hb
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    obtain ⟨u, hu, v, hv, rfl⟩ := hb
    have hx0 := elLtSet_def.mp h₁ x hx
    have hy0 := elLtSet_def.mp h₂ y hy
    have hxu := setLtSet_def.mp n₁.lt x hx u hu
    have hyv := setLtSet_def.mp n₂.lt y hy v hv
    have hv0 : 0 < v := lt_trans hy0 hyv
    exact lt_trans (mul_lt_mul_of_pos_left hyv hx0) (mul_lt_mul_of_pos_right hxu hv0)

/-- Left set of `naiveDextronomeMulName n₁ n₂ h₁ h₂`. -/
@[simp]
theorem naiveDextronomeMulName_left (n₁ n₂ : Name.{u})
    (h₁ : ElLtSet 0 n₁.left) (h₂ : ElLtSet 0 n₂.left) :
    (naiveDextronomeMulName n₁ n₂ h₁ h₂).left = setMulSet n₁.left n₂.left := by
  rfl

/-- Right set of `naiveDextronomeMulName n₁ n₂ h₁ h₂`. -/
@[simp]
theorem naiveDextronomeMulName_right (n₁ n₂ : Name.{u})
    (h₁ : ElLtSet 0 n₁.left) (h₂ : ElLtSet 0 n₂.left) :
    (naiveDextronomeMulName n₁ n₂ h₁ h₂).right = setMulSet n₁.right n₂.right := by
  rfl

/-- The left set `{1}` of `twoDextronome` is strictly positive. -/
theorem twoDextronome_left_pos : ElLtSet 0 (twoDextronome.{u}).left :=
  twoDextronome_isDextronome.elLtSet_left

/-- The left set `{half * half}` of `halfDextronome` is strictly positive. -/
theorem halfDextronome_left_pos : ElLtSet 0 (halfDextronome.{u}).left :=
  halfDextronome_isDextronome.1.elLtSet_left

/-- For `twoDextronome = {1 | ∅}`, `naiveDextronomeMulName twoDextronome twoDextronome` evaluates
to `two`. -/
theorem naiveDextronomeMul_two_two_val :
    (naiveDextronomeMulName twoDextronome.{u} twoDextronome.{u}
      twoDextronome_left_pos twoDextronome_left_pos).val = two := by
  have heq : naiveDextronomeMulName twoDextronome.{u} twoDextronome.{u}
      twoDextronome_left_pos twoDextronome_left_pos = twoDextronome.{u} := by
    ext z
    · simp [mul_one, eq_comm]
    · simp
  rw [heq]
  exact (Name.isNameOf_iff twoDextronome.{u} two).mp
    (twoDextronome_isDextronome.{u}).isNameOf

/-- Counterexample showing `naiveDextronomeMulName twoDextronome twoDextronome` fails to name
`two * two` since `two < two * two`. -/
theorem naiveDextronomeMul_two_two_not_isNameOf :
    ¬ (naiveDextronomeMulName twoDextronome.{u} twoDextronome.{u}
      twoDextronome_left_pos twoDextronome_left_pos).IsNameOf (two * two) := by
  rw [Name.isNameOf_iff, naiveDextronomeMul_two_two_val]
  have hlt : (two : SurrealNumber.{u}) < two * two := by
    simpa only [_root_.one_mul] using
      mul_lt_mul_of_pos_right SurrealNumber.one_lt_two
        (SurrealNumber.zero_lt_one.trans SurrealNumber.one_lt_two)
  exact ne_of_lt hlt

/-- For `halfDextronome = {half * half | 1}`, the naive dextronome product
`naiveDextronomeMulName halfDextronome halfDextronome` evaluates to `half`. -/
theorem naiveDextronomeMul_half_half_val :
    (naiveDextronomeMulName halfDextronome.{u} halfDextronome.{u}
      halfDextronome_left_pos halfDextronome_left_pos).val = half := by
  refine (Name.isNameOf_iff _ half).mp ?_
  have hsq_pos : (0 : SurrealNumber.{u}) < half * half :=
    SurrealNumber.mul_pos zero_lt_half zero_lt_half
  have hsq_lt : (half : SurrealNumber.{u}) * half < half := by
    simpa only [_root_.one_mul] using mul_lt_mul_of_pos_right half_lt_one zero_lt_half
  have hq_pos : (0 : SurrealNumber.{u}) < (half * half) * (half * half) :=
    SurrealNumber.mul_pos hsq_pos hsq_pos
  have hq_lt : ((half : SurrealNumber.{u}) * half) * (half * half) < half := by
    have h1 := mul_lt_mul_of_pos_right (lt_trans hsq_lt half_lt_one) hsq_pos
    rw [_root_.one_mul] at h1
    exact lt_trans h1 hsq_lt
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right, naiveDextronomeMulName_left, naiveDextronomeMulName_right,
    halfDextronome_left, halfDextronome_right]
  refine ⟨⟨?_, ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · intro z hz
    rw [mem_setMulSet_iff] at hz
    rcases hz with ⟨x, rfl, y, rfl, rfl⟩
    exact hq_lt
  · intro w hw
    rw [mem_setMulSet_iff] at hw
    rcases hw with ⟨u, rfl, v, rfl, rfl⟩
    rw [_root_.mul_one]
    exact half_lt_one
  · refine ⟨(half * half) * (half * half), ?_, ?_⟩
    · rw [mem_setMulSet_iff]
      exact ⟨half * half, rfl, half * half, rfl, rfl⟩
    · rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_half) with h | h | h
      · rw [h]
        exact le_of_lt ((neg_lt_zero.mpr SurrealNumber.zero_lt_one).trans hq_pos)
      · rw [h]
        exact le_of_lt hq_pos
      · exact False.elim (not_le_of_gt half_lt_one (h ▸ mem_leftSet_iff.mp ht))
  · refine ⟨1, ?_, ?_⟩
    · rw [mem_setMulSet_iff]
      exact ⟨1, rfl, 1, rfl, _root_.mul_one 1⟩
    · rcases eq_negOne_zero_one_of_gen_lt_two (lt_of_lt_of_eq t.gen_lt gen_half) with h | h | h
      · exact False.elim (lt_asymm ((neg_lt_zero.mpr SurrealNumber.zero_lt_one).trans zero_lt_half)
          (h ▸ mem_rightSet_iff.mp ht))
      · exact False.elim (lt_asymm zero_lt_half (h ▸ mem_rightSet_iff.mp ht))
      · rw [h]

/-- Counterexample with nonempty left and right sets showing `naiveDextronomeMulName` at
`halfDextronome` fails to name `half * half`. -/
theorem naiveDextronomeMul_half_half_not_isNameOf :
    ¬ (naiveDextronomeMulName halfDextronome.{u} halfDextronome.{u}
      halfDextronome_left_pos halfDextronome_left_pos).IsNameOf (half * half) := by
  rw [Name.isNameOf_iff, naiveDextronomeMul_half_half_val]
  have hlt : (half : SurrealNumber.{u}) * half < half := by
    simpa only [_root_.one_mul] using mul_lt_mul_of_pos_right half_lt_one zero_lt_half
  exact ne_of_gt hlt

/-- Sharp repair for `twoDextronome` and `halfDextronome` via `SurrealNumber.mulName_isNameOf`. -/
theorem mulName_repair_examples :
    (mulName twoDextronome.{u} twoDextronome.{u} two two
      twoDextronome_isDextronome.isNameOf
      twoDextronome_isDextronome.isNameOf).IsNameOf (two * two) ∧
    (mulName halfDextronome.{u} halfDextronome.{u} half half
      halfDextronome_isDextronome.1.isNameOf
      halfDextronome_isDextronome.1.isNameOf).IsNameOf (half * half) :=
  ⟨mulName_isNameOf _ _ two two _ _, mulName_isNameOf _ _ half half _ _⟩

/-! ### 6. Naive Inverse Name (`{z > 0 : z · A < 1 | z > 0 : z · B > 1}`) -/

/-- Left candidate `{z > 0 | z · A < 1}` of the naive inverse name for `a`. -/
noncomputable def naiveInvLeft (a : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {z | 0 < z ∧ SetLtEl (elMulSet z (intimateName a).left) 1}

/-- Right candidate `{z > 0 | z · B > 1}` of the naive inverse name for `a`. -/
noncomputable def naiveInvRight (a : SurrealNumber.{u}) : Set SurrealNumber.{u} :=
  {z | 0 < z ∧ ElLtSet 1 (elMulSet z (intimateName a).right)}

/-- Definitional unfolding of `naiveInvLeft`. -/
theorem naiveInvLeft_def (a : SurrealNumber.{u}) :
    naiveInvLeft a = {z | 0 < z ∧ SetLtEl (elMulSet z (intimateName a).left) 1} := by
  rfl

/-- Definitional unfolding of `naiveInvRight`. -/
theorem naiveInvRight_def (a : SurrealNumber.{u}) :
    naiveInvRight a = {z | 0 < z ∧ ElLtSet 1 (elMulSet z (intimateName a).right)} := by
  rfl

/-- Membership characterization for `naiveInvLeft`. -/
@[simp]
theorem mem_naiveInvLeft_iff {a z : SurrealNumber.{u}} :
    z ∈ naiveInvLeft a ↔ 0 < z ∧ SetLtEl (elMulSet z (intimateName a).left) 1 :=
  Iff.rfl

/-- Membership characterization for `naiveInvRight`. -/
@[simp]
theorem mem_naiveInvRight_iff {a z : SurrealNumber.{u}} :
    z ∈ naiveInvRight a ↔ 0 < z ∧ ElLtSet 1 (elMulSet z (intimateName a).right) :=
  Iff.rfl

/-- At `a = half`, `two` belongs to both `naiveInvLeft half` and `naiveInvRight half`. -/
theorem naiveInv_half_mem_inter :
    (two : SurrealNumber.{u}) ∈ naiveInvLeft half ∧
      (two : SurrealNumber.{u}) ∈ naiveInvRight half := by
  have h02 : (0 : SurrealNumber.{u}) < two :=
    SurrealNumber.zero_lt_one.trans SurrealNumber.one_lt_two
  refine ⟨⟨h02, ?_⟩, ⟨h02, ?_⟩⟩
  · rw [setLtEl_def, intimateName_half_left]
    intro z hz
    rw [mem_elMulSet_iff] at hz
    rcases hz with ⟨x, rfl | rfl, rfl⟩
    · rw [_root_.mul_neg, _root_.mul_one]
      exact (neg_lt_zero.mpr h02).trans SurrealNumber.zero_lt_one
    · rw [SurrealNumber.mul_zero]
      exact SurrealNumber.zero_lt_one
  · rw [elLtSet_def, intimateName_half_right]
    intro z hz
    rw [mem_elMulSet_iff] at hz
    rcases hz with ⟨x, rfl, rfl⟩
    rw [_root_.mul_one]
    exact SurrealNumber.one_lt_two

/-- Consequently, `naiveInvLeft half < naiveInvRight half` fails even though `0 < half` and
`(intimateName half).right` is nonempty. -/
theorem naiveInv_half_not_setLtSet :
    ¬ SetLtSet (naiveInvLeft (half : SurrealNumber.{u})) (naiveInvRight half) := by
  intro hlt
  rw [setLtSet_def] at hlt
  exact lt_irrefl (two : SurrealNumber.{u})
    (hlt two naiveInv_half_mem_inter.1 two naiveInv_half_mem_inter.2)

/-- At `a = two`, `half` belongs to both `naiveInvLeft two` and `naiveInvRight two`. -/
theorem naiveInv_two_mem_inter :
    (half : SurrealNumber.{u}) ∈ naiveInvLeft two ∧
      (half : SurrealNumber.{u}) ∈ naiveInvRight two := by
  refine ⟨⟨zero_lt_half, ?_⟩, ⟨zero_lt_half, ?_⟩⟩
  · rw [setLtEl_def, intimateName_two_left]
    intro z hz
    rw [mem_elMulSet_iff] at hz
    rcases hz with ⟨x, rfl | rfl | rfl, rfl⟩
    · rw [_root_.mul_neg, _root_.mul_one]
      exact (neg_lt_zero.mpr zero_lt_half).trans SurrealNumber.zero_lt_one
    · rw [SurrealNumber.mul_zero]
      exact SurrealNumber.zero_lt_one
    · rw [_root_.mul_one]
      exact half_lt_one
  · rw [elLtSet_def, intimateName_two_right]
    intro z hz
    rw [mem_elMulSet_iff] at hz
    obtain ⟨_, h, _⟩ := hz
    exact False.elim h

/-- Consequently, `naiveInvLeft two < naiveInvRight two` also fails. -/
theorem naiveInv_two_not_setLtSet :
    ¬ SetLtSet (naiveInvLeft (two : SurrealNumber.{u})) (naiveInvRight two) := by
  intro hlt
  rw [setLtSet_def] at hlt
  exact lt_irrefl (half : SurrealNumber.{u})
    (hlt half naiveInv_two_mem_inter.1 half naiveInv_two_mem_inter.2)

/-- Moreover, `naiveInvLeft two` is a proper class (not `Small.{u}`), because it contains
`(ordinalToSurreal α + two)⁻¹` for every `α : Ordinal.{u}`. -/
theorem naiveInv_not_small :
    ¬ Small.{u} (naiveInvLeft (two : SurrealNumber.{u})) := by
  intro hsmall
  let f : Ordinal.{u} → SurrealNumber.{u} := fun α ↦ (ordinalToSurreal α + two)⁻¹
  have hf_mem : ∀ α : Ordinal.{u}, f α ∈ naiveInvLeft (two : SurrealNumber.{u}) := by
    intro α
    have h0_ord : (0 : SurrealNumber.{u}) ≤ ordinalToSurreal α := by
      simpa only [ordinalToSurreal_zero] using
        ordinalToSurreal.monotone (zero_le : (0 : Ordinal.{u}) ≤ α)
    have htwo_le : (two : SurrealNumber.{u}) ≤ ordinalToSurreal α + two :=
      le_add_of_nonneg_left h0_ord
    have hgt1 : (1 : SurrealNumber.{u}) < ordinalToSurreal α + two :=
      lt_of_lt_of_le SurrealNumber.one_lt_two htwo_le
    have hpos : (0 : SurrealNumber.{u}) < ordinalToSurreal α + two :=
      lt_trans SurrealNumber.zero_lt_one hgt1
    have hinv := inv_of_pos hpos
    have hinv_lt1 : f α < 1 := by
      have h1 := mul_lt_mul_of_pos_right hgt1 hinv.1
      rw [_root_.one_mul, hinv.2] at h1
      exact h1
    refine ⟨hinv.1, ?_⟩
    rw [setLtEl_def, intimateName_two_left]
    intro z hz
    rw [mem_elMulSet_iff] at hz
    rcases hz with ⟨x, rfl | rfl | rfl, rfl⟩
    · rw [_root_.mul_neg, _root_.mul_one]
      exact (neg_lt_zero.mpr hinv.1).trans SurrealNumber.zero_lt_one
    · rw [SurrealNumber.mul_zero]
      exact SurrealNumber.zero_lt_one
    · rw [_root_.mul_one]
      exact hinv_lt1
  have hf_inj : Function.Injective f := by
    intro α β h
    have h' : ordinalToSurreal α + two = ordinalToSurreal β + two := inv_inj.mp h
    exact ordinalToSurreal.injective (add_right_cancel h')
  let g : Ordinal.{u} → @Shrink.{u} (naiveInvLeft (two : SurrealNumber.{u})) hsmall :=
    fun α ↦ @equivShrink _ hsmall ⟨f α, hf_mem α⟩
  have hg_inj : Function.Injective g := fun α β h ↦
    hf_inj (congrArg Subtype.val ((@equivShrink _ hsmall).injective h))
  let invG : @Shrink.{u} (naiveInvLeft (two : SurrealNumber.{u})) hsmall → Ordinal.{u} :=
    fun t ↦ by
      classical
      exact if ht : ∃ α, g α = t then ht.choose else 0
  let μ : Ordinal.{u} := Order.succ (⨆ t, invG t)
  have hinvG_eq : invG (g μ) = μ := by
    classical
    have hex : ∃ α, g α = g μ := ⟨μ, rfl⟩
    change (if ht : ∃ α, g α = g μ then ht.choose else 0) = μ
    rw [dite_eq_left hex]
    exact hg_inj hex.choose_spec
  have hle : invG (g μ) ≤ ⨆ t, invG t := Ordinal.le_iSup invG (g μ)
  rw [hinvG_eq] at hle
  exact not_lt_of_ge hle (Order.lt_succ (⨆ t, invG t))

/-- Sharp repair for `half` and `two` via `SurrealNumber.conwayInvName_isNameOf`. -/
theorem conwayInvName_repair_examples :
    (conwayInvName (half : SurrealNumber.{u}) zero_lt_half).IsNameOf half⁻¹ ∧
      (conwayInvName (two : SurrealNumber.{u})
        (SurrealNumber.zero_lt_one.trans SurrealNumber.one_lt_two)).IsNameOf two⁻¹ :=
  ⟨conwayInvName_isNameOf half zero_lt_half,
    conwayInvName_isNameOf two (SurrealNumber.zero_lt_one.trans SurrealNumber.one_lt_two)⟩

end Errata

end Papers.arxiv_2101_11790

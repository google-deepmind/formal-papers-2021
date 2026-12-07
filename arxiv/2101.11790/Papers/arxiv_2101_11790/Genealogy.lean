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
import PaperLib.SetTheory.Game.Infinitesimal

/-!
# Genealogical Tree, Ascendants, Children, Lineages, and Class Cuts

This module formalizes Section 7 (*Généalogie*) and the genealogical tree examples from
Figure `f2.pdf` of Labib Haddad's *A propos des nombres de Conway : Lettre à un ami*
(`arXiv:2101.11790v2`).

## Main declarations

- `ascendant`, `ascendance`, `ascendant_zero_eq_zero`, `ascendant_ascendant`: the trace
  `x_α = (T_α ∩ A | T_α ∩ B)` in generation `α < gen x` and the transitivity of ascendants.
- `IsParentOf`, `leftChild`, `rightChild`, `isParentOf_iff_eq_child`: the parent-child relation
  and the dichotomy showing every Conway number `x` has exactly two children `x_- < x < x_+`.
- `leftChild_zero`, `rightChild_zero`, `leftChild_one`, `rightChild_one`, `leftChild_negOne`,
  `rightChild_negOne`, `leftChild_two`, `three_eq_rightChild_two`,
  `leftChild_three_eq_two_add_half`, `leftChild_three`, `rightChild_three`,
  `rightChild_three_eq_four`: explicit parent-child evaluations from `Conway.tex` line 691 and
  Figure `f2.pdf` (`0 ↦ -1, 1`, `1 ↦ 1/2, 2`, `-1 ↦ -2, -1/2`, `2 ↦ 1 + 1/2, 3`, `3 ↦ 5/2, 4`).
- `IsLineage`, `isLineage_ordinalToSurreal`: transfinite branches `(x_α)_{α ≥ 0}` of the
  genealogical tree and the right-hand ordinal lineage.
- `ClassCut`, `ClassCut.seq`, `isLineage_classCut_seq`, `ordinalClassCut`,
  `ordinalClassCut_seq_eq`: Dedekind cuts `(𝒜 | ℬ)` of the proper class `SurrealNumber.{u}`
  delimiting transfinite lineages, including the class cut `(S | ∅)` of the ordinals.

## Source correspondence

- `Conway.tex` line 691 and Figure `f2.pdf`: left and right successors (`0 ↦ -1, +1`,
  `2 ↦ 1 1/2, 3`, and `3 ↦ 2 1/2 = 5/2, 4`).
- `Conway.tex` lines 705–719: ascendant `x_α = (A_α | B_α)` for `α < γ`, `x_0 = 0`, ascendance
  sequence `s_γ(x)`, and coherence `(x_α)_β = x_β` for `β < α < γ`.
- `Conway.tex` lines 724–733: parent-child relation and existence/uniqueness of the two children
  `x_- < x < x_+`.
- `Conway.tex` lines 745–757: lineages, the ordinal lineage, class cuts `(𝒜 | ℬ)`, and the
  exercise identifying the class cut delimiting the ordinals.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

namespace SurrealNumber

private theorem isLowerSet_pred {α : Ordinal.{u}} (P : SurrealNumber.{u} → Prop)
    (hP : ∀ {a b : SurrealNumber.{u}}, b ≤ a → P a → P b) :
    IsLowerSet {w : Total α | P w.val} :=
  fun _ _ hba ha ↦ hP hba ha

private noncomputable def cutOfPred {α : Ordinal.{u}} (P : SurrealNumber.{u} → Prop)
    (hP : ∀ {a b : SurrealNumber.{u}}, b ≤ a → P a → P b) : Cut (Total α) :=
  Cut.ofIsLowerSet {w : Total α | P w.val} (isLowerSet_pred P hP)

private theorem mem_leftSet_cutOfPred_iff {α : Ordinal.{u}} (P : SurrealNumber.{u} → Prop)
    (hP : ∀ {a b : SurrealNumber.{u}}, b ≤ a → P a → P b) (w : Total α) :
    w.val ≤ (ofCut α (cutOfPred P hP)).val ↔ P w.val := by
  rw [cutOfPred, mem_leftSet_ofCut_iff, Cut.left_ofIsLowerSet]
  rfl

/-! ### Ascendants and Ascendance (`Conway.tex` lines 705–719) -/

private theorem isLowerSet_ascendant (x : SurrealNumber.{u}) (α : Ordinal.{u}) (hα : α < gen x) :
    IsLowerSet {w : Total α | (⟨w.val, lt_trans w.gen_lt hα⟩ : Total (gen x)) ∈ leftSet x} :=
  fun _ _ hba ha ↦ mem_leftSet_iff.mpr (le_trans hba (mem_leftSet_iff.mp ha))

/-- The ascendant `x_α = (T_α ∩ A | T_α ∩ B)` of `x` in generation `α < gen x`
(`Conway.tex` line 705). -/
noncomputable def ascendant (x : SurrealNumber.{u}) (α : Ordinal.{u}) (hα : α < gen x) :
    Gen α :=
  ofCut α (Cut.ofIsLowerSet
    {w : Total α | (⟨w.val, lt_trans w.gen_lt hα⟩ : Total (gen x)) ∈ leftSet x}
    (isLowerSet_ascendant x α hα))

@[simp]
theorem gen_ascendant (x : SurrealNumber.{u}) (α : Ordinal.{u}) (hα : α < gen x) :
    gen (ascendant x α hα).val = α :=
  (ascendant x α hα).gen_eq

@[simp]
theorem mem_leftSet_ascendant_iff {x : SurrealNumber.{u}} {α : Ordinal.{u}} (hα : α < gen x)
    (w : Total α) : w.val ≤ (ascendant x α hα).val ↔ w.val ≤ x := by
  rw [ascendant, mem_leftSet_ofCut_iff, Cut.left_ofIsLowerSet]
  exact mem_leftSet_iff

/-- For `0 < gen x`, the generation-`0` ascendant of `x` is `0` (`Conway.tex` line 705). -/
@[simp]
theorem ascendant_zero_eq_zero (x : SurrealNumber.{u}) (h0 : (0 : Ordinal.{u}) < gen x) :
    (ascendant x 0 h0).val = 0 :=
  eq_zero_of_gen_eq_zero (gen_ascendant x 0 h0)

/-- The ascendance `s_γ(x) = (x_α)_{α < γ}` of `x` (`Conway.tex` lines 711, 719). -/
@[expose]
noncomputable def ascendance (x : SurrealNumber.{u}) : Set.Iio (gen x) → SurrealNumber.{u} :=
  fun α ↦ (ascendant x α.1 α.2).val

@[simp]
theorem ascendance_apply (x : SurrealNumber.{u}) (α : Set.Iio (gen x)) :
    ascendance x α = (ascendant x α.1 α.2).val :=
  rfl

/-- Taking ascendants is transitive: for `β < α < gen x`, the `β`-ascendant of `x_α` equals `x_β`
(`Conway.tex` line 719). -/
theorem ascendant_ascendant (x : SurrealNumber.{u}) {α β : Ordinal.{u}}
    (hα : α < gen x) (hβ : β < α) :
    (ascendant (ascendant x α hα).val β
      (lt_of_lt_of_eq hβ (gen_ascendant x α hα).symm)).val =
      (ascendant x β (lt_trans hβ hα)).val := by
  refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
  rw [gen_ascendant] at hw
  let wβ : Total β := ⟨w, hw⟩
  let wα : Total α := ⟨w, lt_trans hw hβ⟩
  change wβ.val ≤ (ascendant (ascendant x α hα).val β _).val ↔
    wβ.val ≤ (ascendant x β (lt_trans hβ hα)).val
  rw [mem_leftSet_ascendant_iff, mem_leftSet_ascendant_iff]
  exact mem_leftSet_ascendant_iff hα wα

/-! ### Parent-Child Relation and the Two Children (`Conway.tex` lines 724–733) -/

/-- `x` is the parent of `y` (`y` is a direct child of `x`) when `gen y = gen x + 1` and `x` is
the generation-`gen x` ascendant of `y` (`Conway.tex` lines 724–729). -/
@[expose]
def IsParentOf (x y : SurrealNumber.{u}) : Prop :=
  ∃ h : gen x < gen y, gen y = gen x + 1 ∧ (ascendant y (gen x) h).val = x

theorem IsParentOf.gen_lt {x y : SurrealNumber.{u}} (h : IsParentOf x y) : gen x < gen y :=
  h.1

theorem IsParentOf.gen_eq {x y : SurrealNumber.{u}} (h : IsParentOf x y) :
    gen y = gen x + 1 :=
  h.2.1

theorem IsParentOf.ascendant_eq {x y : SurrealNumber.{u}} (h : IsParentOf x y) :
    (ascendant y (gen x) h.1).val = x :=
  h.2.2

/-- The left child `x_-` of `x` in generation `gen x + 1`, with left set `{w ∈ T_{α+1} | w < x}`
(`Conway.tex` lines 729–733). -/
noncomputable def leftChild (x : SurrealNumber.{u}) : Gen (gen x + 1) :=
  ofCut (gen x + 1) (cutOfPred (fun z ↦ z < x) (fun hba ha ↦ lt_of_le_of_lt hba ha))

/-- The right child `x_+` of `x` in generation `gen x + 1`, with left set `{w ∈ T_{α+1} | w ≤ x}`
(`Conway.tex` lines 729–733). -/
noncomputable def rightChild (x : SurrealNumber.{u}) : Gen (gen x + 1) :=
  ofCut (gen x + 1) (cutOfPred (fun z ↦ z ≤ x) (fun hba ha ↦ le_trans hba ha))

@[simp]
theorem gen_leftChild (x : SurrealNumber.{u}) : gen (leftChild x).val = gen x + 1 :=
  (leftChild x).gen_eq

@[simp]
theorem gen_rightChild (x : SurrealNumber.{u}) : gen (rightChild x).val = gen x + 1 :=
  (rightChild x).gen_eq

@[simp]
theorem mem_leftSet_leftChild_iff {x : SurrealNumber.{u}} (w : Total (gen x + 1)) :
    w.val ≤ (leftChild x).val ↔ w.val < x :=
  mem_leftSet_cutOfPred_iff (fun z ↦ z < x) (fun hba ha ↦ lt_of_le_of_lt hba ha) w

@[simp]
theorem mem_leftSet_rightChild_iff {x : SurrealNumber.{u}} (w : Total (gen x + 1)) :
    w.val ≤ (rightChild x).val ↔ w.val ≤ x :=
  mem_leftSet_cutOfPred_iff (fun z ↦ z ≤ x) (fun hba ha ↦ le_trans hba ha) w

/-- Strict inequality `x_- < x` (`Conway.tex` line 733). -/
theorem leftChild_lt (x : SurrealNumber.{u}) : (leftChild x).val < x := by
  refine lt_of_not_ge (fun hle ↦ ?_)
  let wx : Total (gen x + 1) := ⟨x, Order.lt_add_one_iff.mpr le_rfl⟩
  have hlt : x < x := (mem_leftSet_leftChild_iff wx).mp hle
  exact lt_irrefl x hlt

/-- Strict inequality `x < x_+` (`Conway.tex` line 733). -/
theorem lt_rightChild (x : SurrealNumber.{u}) : x < (rightChild x).val := by
  refine lt_of_le_of_gen_lt (by simp) ?_
  let wx : Total (gen x + 1) := ⟨x, Order.lt_add_one_iff.mpr le_rfl⟩
  exact (mem_leftSet_rightChild_iff wx).mpr le_rfl

/-- `x_- ≠ x_+` as elements of `SurrealNumber.{u}`. -/
theorem leftChild_val_ne_rightChild_val (x : SurrealNumber.{u}) :
    (leftChild x).val ≠ (rightChild x).val :=
  ne_of_lt (lt_trans (leftChild_lt x) (lt_rightChild x))

/-- `x_- ≠ x_+` in `Gen (gen x + 1)`. -/
theorem leftChild_ne_rightChild (x : SurrealNumber.{u}) : leftChild x ≠ rightChild x :=
  fun h ↦ leftChild_val_ne_rightChild_val x (congrArg Gen.val h)

/-- `x` is the parent of its left child `x_-`. -/
theorem isParentOf_leftChild (x : SurrealNumber.{u}) : IsParentOf x (leftChild x).val := by
  have hlt : gen x < gen (leftChild x).val := by simp
  refine ⟨hlt, gen_leftChild x, ?_⟩
  refine ext_of_gen_eq (gen_ascendant _ (gen x) hlt) (fun w hw ↦ ?_)
  rw [gen_ascendant] at hw
  let wα : Total (gen x) := ⟨w, hw⟩
  let wα1 : Total (gen x + 1) := ⟨w, Order.lt_add_one_iff.mpr (le_of_lt hw)⟩
  change wα.val ≤ (ascendant (leftChild x).val (gen x) hlt).val ↔ w ≤ x
  rw [mem_leftSet_ascendant_iff]
  change wα1.val ≤ (leftChild x).val ↔ w ≤ x
  rw [mem_leftSet_leftChild_iff]
  dsimp only [wα1]
  exact ⟨fun h ↦ le_of_lt h, fun h ↦ lt_of_le_of_gen_lt hw h⟩

/-- `x` is the parent of its right child `x_+`. -/
theorem isParentOf_rightChild (x : SurrealNumber.{u}) : IsParentOf x (rightChild x).val := by
  have hlt : gen x < gen (rightChild x).val := by simp
  refine ⟨hlt, gen_rightChild x, ?_⟩
  refine ext_of_gen_eq (gen_ascendant _ (gen x) hlt) (fun w hw ↦ ?_)
  rw [gen_ascendant] at hw
  let wα : Total (gen x) := ⟨w, hw⟩
  let wα1 : Total (gen x + 1) := ⟨w, Order.lt_add_one_iff.mpr (le_of_lt hw)⟩
  change wα.val ≤ (ascendant (rightChild x).val (gen x) hlt).val ↔ w ≤ x
  rw [mem_leftSet_ascendant_iff]
  change wα1.val ≤ (rightChild x).val ↔ w ≤ x
  exact mem_leftSet_rightChild_iff wα1

/-- Every Conway number `x` has exactly two children: `y` is a child of `x` iff `y = x_-` or
`y = x_+` (`Conway.tex` lines 729–733). -/
theorem isParentOf_iff_eq_child {x y : SurrealNumber.{u}} :
    IsParentOf x y ↔ y = (leftChild x).val ∨ y = (rightChild x).val := by
  constructor
  · rintro ⟨hlt, hgen, hasc⟩
    rcases le_or_gt y x with hyx | hxy
    · left
      have hyx_lt : y < x :=
        lt_of_le_of_ne hyx (fun h ↦ ne_of_gt hlt (congrArg gen h))
      refine ext_of_gen_eq (hgen.trans (gen_leftChild x).symm) (fun w hw ↦ ?_)
      rw [hgen, Order.lt_add_one_iff] at hw
      let wα1 : Total (gen x + 1) := ⟨w, Order.lt_add_one_iff.mpr hw⟩
      change w ≤ y ↔ wα1.val ≤ (leftChild x).val
      rw [mem_leftSet_leftChild_iff]
      dsimp only [wα1]
      rcases lt_or_eq_of_le hw with hw_lt | hw_eq
      · let wα : Total (gen x) := ⟨w, hw_lt⟩
        have h1 := mem_leftSet_ascendant_iff hlt wα
        dsimp only [wα] at h1
        rw [hasc] at h1
        exact h1.symm.trans ⟨fun h ↦ lt_of_le_of_gen_lt hw_lt h, fun h ↦ le_of_lt h⟩
      · refine ⟨fun hwy ↦ lt_of_le_of_lt hwy hyx_lt, fun hwx ↦ ?_⟩
        by_contra hnot
        have hyw : y < w := lt_of_not_ge hnot
        have hxeq : w = x := by
          refine ext_of_gen_eq hw_eq (fun z hz ↦ ?_)
          rw [hw_eq] at hz
          refine ⟨fun hzw ↦ le_trans hzw (le_of_lt hwx), fun hzx ↦ ?_⟩
          let zα : Total (gen x) := ⟨z, hz⟩
          have h1 := mem_leftSet_ascendant_iff hlt zα
          dsimp only [zα] at h1
          rw [hasc] at h1
          exact le_trans (h1.mp hzx) (le_of_lt hyw)
        exact ne_of_lt hwx hxeq
    · right
      refine ext_of_gen_eq (hgen.trans (gen_rightChild x).symm) (fun w hw ↦ ?_)
      rw [hgen, Order.lt_add_one_iff] at hw
      let wα1 : Total (gen x + 1) := ⟨w, Order.lt_add_one_iff.mpr hw⟩
      change w ≤ y ↔ wα1.val ≤ (rightChild x).val
      rw [mem_leftSet_rightChild_iff]
      dsimp only [wα1]
      rcases lt_or_eq_of_le hw with hw_lt | hw_eq
      · let wα : Total (gen x) := ⟨w, hw_lt⟩
        have h1 := mem_leftSet_ascendant_iff hlt wα
        dsimp only [wα] at h1
        rw [hasc] at h1
        exact h1.symm
      · refine ⟨fun hwy ↦ ?_, fun hwx ↦ le_trans hwx (le_of_lt hxy)⟩
        by_contra hnot
        have hxw : x < w := lt_of_not_ge hnot
        have hxeq : x = w := by
          refine ext_of_gen_eq hw_eq.symm (fun z hz ↦ ?_)
          refine ⟨fun hzx ↦ le_trans hzx (le_of_lt hxw), fun hzw ↦ ?_⟩
          let zα : Total (gen x) := ⟨z, hz⟩
          have h1 := mem_leftSet_ascendant_iff hlt zα
          dsimp only [zα] at h1
          rw [hasc] at h1
          exact h1.mpr (le_trans hzw hwy)
        exact ne_of_lt hxw hxeq
  · rintro (rfl | rfl)
    · exact isParentOf_leftChild x
    · exact isParentOf_rightChild x

/-! ### Explicit Genealogical Tree Examples (`Conway.tex` line 691 and Figure `f2.pdf`) -/

private theorem eq_one_or_eq_negOne_of_gen_eq_one {w : SurrealNumber.{u}} (hw : gen w = 1) :
    w = 1 ∨ w = negOne := by
  rcases le_or_gt (0 : SurrealNumber.{u}) w with h0w | hw0
  · left
    refine ext_of_gen_eq (hw.trans gen_one.symm) (fun z hz ↦ ?_)
    rw [hw, Order.lt_one_iff] at hz
    have hz0 : z = 0 := eq_zero_of_gen_eq_zero hz
    subst hz0
    exact iff_of_true h0w (le_of_lt zero_lt_one)
  · right
    refine ext_of_gen_eq (hw.trans gen_negOne.symm) (fun z hz ↦ ?_)
    rw [hw, Order.lt_one_iff] at hz
    have hz0 : z = 0 := eq_zero_of_gen_eq_zero hz
    subst hz0
    exact iff_of_false (not_le_of_gt hw0) (not_le_of_gt negOne_lt_zero)

private theorem ord_one_add_one : (1 : Ordinal.{u}) + 1 = 2 := by
  exact_mod_cast (rfl : (1 : ℕ) + 1 = 2)

/-- The left child of `0` is `-1` (`Conway.tex` lines 691, 733; Figure `f2.pdf`). -/
theorem leftChild_zero : (leftChild (0 : SurrealNumber.{u})).val = negOne := by
  refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
  rw [gen_leftChild, gen_zero, zero_add, Order.lt_one_iff] at hw
  have hw0 : w = 0 := eq_zero_of_gen_eq_zero hw
  subst hw0
  let w1 : Total (gen (0 : SurrealNumber.{u}) + 1) := ⟨0, by simp⟩
  change w1.val ≤ (leftChild (0 : SurrealNumber.{u})).val ↔ (0 : SurrealNumber.{u}) ≤ negOne
  rw [mem_leftSet_leftChild_iff]
  exact iff_of_false (lt_irrefl 0) (not_le_of_gt negOne_lt_zero)

/-- The right child of `0` is `1` (`Conway.tex` lines 691, 733; Figure `f2.pdf`). -/
theorem rightChild_zero : (rightChild (0 : SurrealNumber.{u})).val = 1 := by
  refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
  rw [gen_rightChild, gen_zero, zero_add, Order.lt_one_iff] at hw
  have hw0 : w = 0 := eq_zero_of_gen_eq_zero hw
  subst hw0
  let w1 : Total (gen (0 : SurrealNumber.{u}) + 1) := ⟨0, by simp⟩
  change w1.val ≤ (rightChild (0 : SurrealNumber.{u})).val ↔ (0 : SurrealNumber.{u}) ≤ 1
  rw [mem_leftSet_rightChild_iff]
  exact iff_of_true le_rfl (le_of_lt zero_lt_one)

/-- The left child of `1` is `1/2` (Figure `f2.pdf`). -/
theorem leftChild_one : (leftChild (1 : SurrealNumber.{u})).val = half := by
  refine ext_of_gen_eq (by rw [gen_leftChild, gen_one, gen_half, ord_one_add_one]) (fun w hw ↦ ?_)
  rw [gen_leftChild, gen_one, Order.lt_add_one_iff] at hw
  rcases lt_or_eq_of_le hw with hw0 | hw1
  · have hw0' : w = 0 := eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp hw0)
    subst hw0'
    let w2 : Total (gen (1 : SurrealNumber.{u}) + 1) := ⟨0, by simp⟩
    change w2.val ≤ (leftChild (1 : SurrealNumber.{u})).val ↔ (0 : SurrealNumber.{u}) ≤ half
    rw [mem_leftSet_leftChild_iff]
    exact iff_of_true zero_lt_one (le_of_lt gen_le_two_chain.{u, u, u, u}.2.2.2.1)
  · rcases eq_one_or_eq_negOne_of_gen_eq_one hw1 with rfl | rfl
    · let w2 : Total (gen (1 : SurrealNumber.{u}) + 1) :=
        ⟨1, Order.lt_add_one_iff.mpr le_rfl⟩
      change w2.val ≤ (leftChild (1 : SurrealNumber.{u})).val ↔ (1 : SurrealNumber.{u}) ≤ half
      rw [mem_leftSet_leftChild_iff]
      exact iff_of_false (lt_irrefl 1) (not_le_of_gt gen_le_two_chain.{u, u, u, u}.2.2.2.2.1)
    · let w2 : Total (gen (1 : SurrealNumber.{u}) + 1) :=
        ⟨negOne, by rw [gen_negOne, gen_one]; exact Order.lt_add_one_iff.mpr le_rfl⟩
      change w2.val ≤ (leftChild (1 : SurrealNumber.{u})).val ↔
        (negOne : SurrealNumber.{u}) ≤ half
      rw [mem_leftSet_leftChild_iff]
      exact iff_of_true (lt_trans negOne_lt_zero zero_lt_one)
        (le_of_lt (lt_trans negOne_lt_zero gen_le_two_chain.{u, u, u, u}.2.2.2.1))

/-- The right child of `1` is `2` (Figure `f2.pdf`). -/
theorem rightChild_one : (rightChild (1 : SurrealNumber.{u})).val = two := by
  refine ext_of_gen_eq (by rw [gen_rightChild, gen_one, gen_two, ord_one_add_one]) (fun w hw ↦ ?_)
  rw [gen_rightChild, gen_one, Order.lt_add_one_iff] at hw
  rcases lt_or_eq_of_le hw with hw0 | hw1
  · have hw0' : w = 0 := eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp hw0)
    subst hw0'
    let w2 : Total (gen (1 : SurrealNumber.{u}) + 1) := ⟨0, by simp⟩
    change w2.val ≤ (rightChild (1 : SurrealNumber.{u})).val ↔ (0 : SurrealNumber.{u}) ≤ two
    rw [mem_leftSet_rightChild_iff]
    exact iff_of_true (le_of_lt zero_lt_one)
      (le_of_lt (lt_trans zero_lt_one gen_le_two_chain.{u, u, u, u}.2.2.2.2.2))
  · rcases eq_one_or_eq_negOne_of_gen_eq_one hw1 with rfl | rfl
    · let w2 : Total (gen (1 : SurrealNumber.{u}) + 1) :=
        ⟨1, Order.lt_add_one_iff.mpr le_rfl⟩
      change w2.val ≤ (rightChild (1 : SurrealNumber.{u})).val ↔ (1 : SurrealNumber.{u}) ≤ two
      rw [mem_leftSet_rightChild_iff]
      exact iff_of_true le_rfl (le_of_lt gen_le_two_chain.{u, u, u, u}.2.2.2.2.2)
    · let w2 : Total (gen (1 : SurrealNumber.{u}) + 1) :=
        ⟨negOne, by rw [gen_negOne, gen_one]; exact Order.lt_add_one_iff.mpr le_rfl⟩
      change w2.val ≤ (rightChild (1 : SurrealNumber.{u})).val ↔
        (negOne : SurrealNumber.{u}) ≤ two
      rw [mem_leftSet_rightChild_iff]
      exact iff_of_true (le_of_lt (lt_trans negOne_lt_zero zero_lt_one))
        (le_of_lt (lt_trans (lt_trans negOne_lt_zero zero_lt_one)
          gen_le_two_chain.{u, u, u, u}.2.2.2.2.2))

/-- The left child of `-1` is `-2` (Figure `f2.pdf`). -/
theorem leftChild_negOne : (leftChild (negOne : SurrealNumber.{u})).val = negTwo := by
  refine ext_of_gen_eq
    (by rw [gen_leftChild, gen_negOne, gen_negTwo, ord_one_add_one]) (fun w hw ↦ ?_)
  rw [gen_leftChild, gen_negOne, Order.lt_add_one_iff] at hw
  rcases lt_or_eq_of_le hw with hw0 | hw1
  · have hw0' : w = 0 := eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp hw0)
    subst hw0'
    let w2 : Total (gen (negOne : SurrealNumber.{u}) + 1) := ⟨0, by simp⟩
    change w2.val ≤ (leftChild (negOne : SurrealNumber.{u})).val ↔
      (0 : SurrealNumber.{u}) ≤ negTwo
    rw [mem_leftSet_leftChild_iff]
    exact iff_of_false (not_lt_of_gt negOne_lt_zero)
      (not_le_of_gt (lt_trans gen_le_two_chain.{u, u, u, u}.1 negOne_lt_zero))
  · rcases eq_one_or_eq_negOne_of_gen_eq_one hw1 with rfl | rfl
    · let w2 : Total (gen (negOne : SurrealNumber.{u}) + 1) :=
        ⟨1, by rw [gen_one, gen_negOne]; exact Order.lt_add_one_iff.mpr le_rfl⟩
      change w2.val ≤ (leftChild (negOne : SurrealNumber.{u})).val ↔
        (1 : SurrealNumber.{u}) ≤ negTwo
      rw [mem_leftSet_leftChild_iff]
      exact iff_of_false (not_lt_of_gt (lt_trans negOne_lt_zero zero_lt_one))
        (not_le_of_gt (lt_trans (lt_trans gen_le_two_chain.{u, u, u, u}.1 negOne_lt_zero)
          zero_lt_one))
    · let w2 : Total (gen (negOne : SurrealNumber.{u}) + 1) :=
        ⟨negOne, Order.lt_add_one_iff.mpr le_rfl⟩
      change w2.val ≤ (leftChild (negOne : SurrealNumber.{u})).val ↔
        (negOne : SurrealNumber.{u}) ≤ negTwo
      rw [mem_leftSet_leftChild_iff]
      exact iff_of_false (lt_irrefl negOne) (not_le_of_gt gen_le_two_chain.{u, u, u, u}.1)

/-- The right child of `-1` is `-1/2` (Figure `f2.pdf`). -/
theorem rightChild_negOne : (rightChild (negOne : SurrealNumber.{u})).val = negHalf := by
  refine ext_of_gen_eq
    (by rw [gen_rightChild, gen_negOne, gen_negHalf, ord_one_add_one]) (fun w hw ↦ ?_)
  rw [gen_rightChild, gen_negOne, Order.lt_add_one_iff] at hw
  rcases lt_or_eq_of_le hw with hw0 | hw1
  · have hw0' : w = 0 := eq_zero_of_gen_eq_zero (Order.lt_one_iff.mp hw0)
    subst hw0'
    let w2 : Total (gen (negOne : SurrealNumber.{u}) + 1) := ⟨0, by simp⟩
    change w2.val ≤ (rightChild (negOne : SurrealNumber.{u})).val ↔
      (0 : SurrealNumber.{u}) ≤ negHalf
    rw [mem_leftSet_rightChild_iff]
    exact iff_of_false (not_le_of_gt negOne_lt_zero)
      (not_le_of_gt gen_le_two_chain.{u, u, u, u}.2.2.1)
  · rcases eq_one_or_eq_negOne_of_gen_eq_one hw1 with rfl | rfl
    · let w2 : Total (gen (negOne : SurrealNumber.{u}) + 1) :=
        ⟨1, by rw [gen_one, gen_negOne]; exact Order.lt_add_one_iff.mpr le_rfl⟩
      change w2.val ≤ (rightChild (negOne : SurrealNumber.{u})).val ↔
        (1 : SurrealNumber.{u}) ≤ negHalf
      rw [mem_leftSet_rightChild_iff]
      exact iff_of_false (not_le_of_gt (lt_trans negOne_lt_zero zero_lt_one))
        (not_le_of_gt (lt_trans gen_le_two_chain.{u, u, u, u}.2.2.1 zero_lt_one))
    · let w2 : Total (gen (negOne : SurrealNumber.{u}) + 1) :=
        ⟨negOne, Order.lt_add_one_iff.mpr le_rfl⟩
      change w2.val ≤ (rightChild (negOne : SurrealNumber.{u})).val ↔
        (negOne : SurrealNumber.{u}) ≤ negHalf
      rw [mem_leftSet_rightChild_iff]
      exact iff_of_true le_rfl (le_of_lt gen_le_two_chain.{u, u, u, u}.2.1)

/-- For every ordinal `α`, the right child of `ordinalToSurreal α` is `ordinalToSurreal (α + 1)`. -/
theorem rightChild_ordinalToSurreal (α : Ordinal.{u}) :
    (rightChild (ordinalToSurreal α)).val = ordinalToSurreal (α + 1) := by
  refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
  rw [gen_rightChild, gen_ordinalToSurreal, Order.lt_add_one_iff] at hw
  let wα1 : Total (gen (ordinalToSurreal α) + 1) :=
    ⟨w, by rw [gen_ordinalToSurreal]; exact Order.lt_add_one_iff.mpr hw⟩
  change wα1.val ≤ (rightChild (ordinalToSurreal α)).val ↔ w ≤ ordinalToSurreal (α + 1)
  rw [mem_leftSet_rightChild_iff]
  exact iff_of_true (le_ordinalToSurreal_of_gen_le hw)
    (le_ordinalToSurreal_of_gen_le (le_trans hw (Order.le_succ α)))

private theorem ordinalToSurreal_two : ordinalToSurreal (2 : Ordinal.{u}) = two := by
  rw [← ord_one_add_one, ← rightChild_ordinalToSurreal 1, ordinalToSurreal_one, rightChild_one]

/-- `3` is the right child of `2` (`Conway.tex` line 691; Figure `f2.pdf`). -/
theorem three_eq_rightChild_two : ordinalToSurreal (3 : Ordinal.{u}) = (rightChild two).val := by
  have h23 : (3 : Ordinal.{u}) = 2 + 1 := by exact_mod_cast (rfl : (3 : ℕ) = 2 + 1)
  rw [h23, ← rightChild_ordinalToSurreal 2, ordinalToSurreal_two]

/-- The right child of `3` is `4` (`Conway.tex` line 691; Figure `f2.pdf`). -/
theorem rightChild_three :
    (rightChild (ordinalToSurreal (3 : Ordinal.{u}))).val =
      ordinalToSurreal (4 : Ordinal.{u}) := by
  have h34 : (4 : Ordinal.{u}) = 3 + 1 := by exact_mod_cast (rfl : (4 : ℕ) = 3 + 1)
  rw [h34, rightChild_ordinalToSurreal 3]

private theorem ordinalToSurreal_natCast_local (n : ℕ) :
    ordinalToSurreal (n : Ordinal.{u}) = (n : SurrealNumber.{u}) := by
  refine toConwaySurreal.injective ?_
  rw [toConwaySurreal_ordinalToSurreal, Ordinal.toSurreal_natCast]
  symm
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, Nat.cast_succ, toConwaySurreal_add, ih, toConwaySurreal_one]

/-- `ordinalToSurreal 3 = 3`. -/
theorem ordinalToSurreal_three :
    ordinalToSurreal (3 : Ordinal.{u}) = (3 : SurrealNumber.{u}) := by
  simpa only [Nat.cast_ofNat] using ordinalToSurreal_natCast_local 3

/-- `ordinalToSurreal 4 = 4`. -/
theorem ordinalToSurreal_four :
    ordinalToSurreal (4 : Ordinal.{u}) = (4 : SurrealNumber.{u}) := by
  simpa only [Nat.cast_ofNat] using ordinalToSurreal_natCast_local 4

/-- The right child of `(3 : SurrealNumber.{u})` is `4` (`Conway.tex` line 691; Figure `f2.pdf`). -/
theorem rightChild_three_eq_four :
    (rightChild (3 : SurrealNumber.{u})).val = (4 : SurrealNumber.{u}) := by
  rw [← ordinalToSurreal_three, rightChild_three, ordinalToSurreal_four]

/-- `two + 1/2 = 5/2` (`Conway.tex` line 691). -/
theorem two_add_half_eq_five_div_two :
    (two : SurrealNumber.{u}) + half = (5 : SurrealNumber.{u}) / 2 := by
  have h2 : (two : SurrealNumber.{u}) = 2 := by rw [← one_add_one, one_add_one_eq_two]
  have h2_ne : (2 : SurrealNumber.{u}) ≠ 0 :=
    ne_of_gt (h2 ▸ zero_lt_one.trans one_lt_two)
  refine eq_div_of_mul_eq h2_ne ?_
  have h5 : (2 : SurrealNumber.{u}) * 2 + 1 = 5 := by
    have h : ((2 * 2 + 1 : ℕ) : SurrealNumber.{u}) = ((5 : ℕ) : SurrealNumber.{u}) := rfl
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using h
  calc
    (two + half) * 2 = two * 2 + half * 2 := _root_.add_mul _ _ _
    _ = 2 * 2 + 1 := by rw [← h2, half_mul_two]
    _ = 5 := h5

private theorem le_ordinalToSurreal_of_lt_succ_of_gen_le {α : Ordinal.{u}}
    {w : SurrealNumber.{u}} (hg : gen w ≤ α + 1)
    (hlt : w < ordinalToSurreal (α + 1)) :
    w ≤ ordinalToSurreal α := by
  rcases lt_or_eq_of_le hg with hlt_g | heq_g
  · exact le_ordinalToSurreal_of_gen_le (Order.lt_add_one_iff.mp hlt_g)
  · obtain ⟨z, hzg, hwz, _⟩ :=
      exists_older_between (heq_g.trans (gen_ordinalToSurreal (α + 1)).symm) hlt
    rw [heq_g] at hzg
    exact le_of_lt
      (lt_of_lt_of_le hwz (le_ordinalToSurreal_of_gen_le (Order.lt_add_one_iff.mp hzg)))

private noncomputable def succHalfName (α : Ordinal.{u}) : Name.{u} where
  left := {ordinalToSurreal α}
  right := {ordinalToSurreal (α + 1)}
  small_left := small_single _
  small_right := small_single _
  lt := by
    rw [setLtSet_def]
    rintro _ rfl _ rfl
    exact ordinalToSurreal.lt_iff_lt.mpr (Order.lt_add_one_iff.mpr le_rfl)

private theorem succHalfName_isNameOf_leftChild (α : Ordinal.{u}) :
    (succHalfName α).IsNameOf (leftChild (ordinalToSurreal (α + 1))).val := by
  have hα_lt : ordinalToSurreal α < (leftChild (ordinalToSurreal (α + 1))).val := by
    have hgen : gen (ordinalToSurreal α) <
        gen (leftChild (ordinalToSurreal (α + 1))).val := by
      rw [gen_ordinalToSurreal, gen_leftChild, gen_ordinalToSurreal]
      exact lt_trans (Order.lt_add_one_iff.mpr le_rfl) (Order.lt_add_one_iff.mpr le_rfl)
    refine lt_of_le_of_gen_lt hgen ?_
    let w : Total (gen (ordinalToSurreal (α + 1)) + 1) :=
      ⟨ordinalToSurreal α, by
        rw [gen_ordinalToSurreal, gen_ordinalToSurreal]
        exact lt_trans (Order.lt_add_one_iff.mpr le_rfl) (Order.lt_add_one_iff.mpr le_rfl)⟩
    change w.val ≤ (leftChild (ordinalToSurreal (α + 1))).val
    rw [mem_leftSet_leftChild_iff]
    exact ordinalToSurreal.lt_iff_lt.mpr (Order.lt_add_one_iff.mpr le_rfl)
  rw [isNameOf_iff_witness, mem_setOpenInterval_iff, setLtEl_def, elLtSet_def, cutOf_left,
    cutOf_right]
  refine ⟨⟨?_, ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rintro _ rfl
    exact hα_lt
  · rintro _ rfl
    exact leftChild_lt (ordinalToSurreal (α + 1))
  · refine ⟨ordinalToSurreal α, rfl, ?_⟩
    have hgen : gen t.val ≤ α + 1 :=
      Order.lt_add_one_iff.mp (lt_of_lt_of_eq t.gen_lt (by simp))
    have hlt : t.val < ordinalToSurreal (α + 1) :=
      lt_of_le_of_lt (mem_leftSet_iff.mp ht) (leftChild_lt _)
    exact le_ordinalToSurreal_of_lt_succ_of_gen_le hgen hlt
  · refine ⟨ordinalToSurreal (α + 1), rfl, ?_⟩
    by_contra hnot
    push Not at hnot
    have ht_gen : gen t.val < gen (ordinalToSurreal (α + 1)) + 1 :=
      lt_of_lt_of_eq t.gen_lt (gen_leftChild _)
    let t' : Total (gen (ordinalToSurreal (α + 1)) + 1) := ⟨t.val, ht_gen⟩
    have hle : t'.val ≤ (leftChild (ordinalToSurreal (α + 1))).val :=
      (mem_leftSet_leftChild_iff t').mpr hnot
    exact not_le_of_gt (mem_rightSet_iff.mp ht) hle

private theorem succHalfName_zero_isNameOf_half :
    (succHalfName (0 : Ordinal.{u})).IsNameOf half := by
  have h : (leftChild (ordinalToSurreal ((0 : Ordinal.{u}) + 1))).val = half := by
    rw [zero_add, ordinalToSurreal_one, leftChild_one]
  exact h ▸ succHalfName_isNameOf_leftChild 0

private theorem intimateName_ordinal_right_empty (α : Ordinal.{u}) :
    (intimateName (ordinalToSurreal α)).right = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem, intimateName_right]
  rintro _ ⟨t, ht, rfl⟩
  have ht_gen : gen t.val ≤ α :=
    le_of_lt (lt_of_lt_of_eq t.gen_lt (gen_ordinalToSurreal α))
  exact not_lt_of_ge (le_ordinalToSurreal_of_gen_le ht_gen) (mem_rightSet_iff.mp ht)

private theorem succHalfName_synonymous_addName {α : Ordinal.{u}}
    (hleft : ∀ t ∈ (intimateName (ordinalToSurreal α)).left,
      t + half ≤ ordinalToSurreal α)
    (hsucc : ordinalToSurreal α + 1 = ordinalToSurreal (α + 1)) :
    (succHalfName α).IsNameOf (ordinalToSurreal α + half) := by
  let a := ordinalToSurreal α
  let s := addName (intimateName a) (succHalfName 0) a half
    (intimateName_isNameOf a) succHalfName_zero_isNameOf_half
  have hs : s.IsNameOf (a + half) := addName_isNameOf _ _ a half _ _
  have h0_left : (succHalfName (0 : Ordinal.{u})).left = {(0 : SurrealNumber.{u})} := by
    change ({ordinalToSurreal (0 : Ordinal.{u})} : Set SurrealNumber.{u}) = {0}
    rw [ordinalToSurreal_zero]
  have h0_right : (succHalfName (0 : Ordinal.{u})).right = {(1 : SurrealNumber.{u})} := by
    change ({ordinalToSurreal ((0 : Ordinal.{u}) + 1)} : Set SurrealNumber.{u}) = {1}
    rw [zero_add, ordinalToSurreal_one]
  have hp_left : (succHalfName α).left = {a} := rfl
  have hp_right : (succHalfName α).right = {ordinalToSurreal (α + 1)} := rfl
  have ha_mem : a ∈ s.left := by
    rw [addName_left, Set.mem_union]
    refine Or.inr ?_
    rw [h0_left, mem_elAddSet_iff]
    exact ⟨0, rfl, _root_.add_zero a⟩
  have hs_right : s.right = {ordinalToSurreal (α + 1)} := by
    rw [addName_right, intimateName_ordinal_right_empty α, setAddEl_empty, Set.empty_union,
      h0_right]
    ext z
    simp only [mem_elAddSet_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨y, rfl, rfl⟩; exact hsucc,
      by rintro rfl; exact ⟨1, rfl, hsucc⟩⟩
  have hsyn : (succHalfName α).Synonymous s := by
    refine synonymous_of_mutuallyCofinal_mutuallyCoinitial ?_ ?_
    · rw [mutuallyCofinal_iff, isCofinalTo_iff, isCofinalTo_iff]
      refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
      · rw [hp_left, Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨a, ha_mem, le_rfl⟩
      · rw [hp_left]
        refine ⟨a, rfl, ?_⟩
        rw [addName_left, Set.mem_union, mem_setAddEl_iff, mem_elAddSet_iff] at hz
        rcases hz with ⟨t, ht, rfl⟩ | ⟨y, hy, rfl⟩
        · exact hleft t ht
        · rw [h0_left, Set.mem_singleton_iff] at hy
          subst hy
          rw [_root_.add_zero]
    · rw [hs_right, ← hp_right, mutuallyCoinitial_iff]
      exact ⟨IsCoinitialTo.refl _, IsCoinitialTo.refl _⟩
  rw [Name.isNameOf_iff]
  rw [Name.synonymous_iff] at hsyn
  exact hsyn.trans ((Name.isNameOf_iff s (a + half)).mp hs)

/-- The left child of `two` is `1 + 1/2` (Figure `f2.pdf`: `2 ↦ 1 1/2, 3`). -/
theorem leftChild_two : (leftChild (two : SurrealNumber.{u})).val = 1 + half := by
  have h12 :
      (succHalfName (1 : Ordinal.{u})).IsNameOf (leftChild (two : SurrealNumber.{u})).val := by
    rw [← ordinalToSurreal_two, ← ord_one_add_one]
    exact succHalfName_isNameOf_leftChild 1
  have hadd : (succHalfName (1 : Ordinal.{u})).IsNameOf (1 + half) := by
    have h := succHalfName_synonymous_addName (α := (1 : Ordinal.{u})) ?_ ?_
    · rwa [ordinalToSurreal_one] at h
    · intro t ht
      rw [intimateName_left] at ht
      rcases ht with ⟨w, _, rfl⟩
      have hw0 : w.val = 0 :=
        eq_zero_of_gen_eq_zero
          (Order.lt_one_iff.mp (lt_of_lt_of_eq w.gen_lt (gen_ordinalToSurreal 1)))
      rw [hw0, _root_.zero_add, ordinalToSurreal_one]
      exact le_of_lt half_lt_one
    · rw [ordinalToSurreal_one, one_add_one, ord_one_add_one, ordinalToSurreal_two]
  rw [← (Name.isNameOf_iff _ _).mp h12, (Name.isNameOf_iff _ _).mp hadd]

/-- The left child of `ordinalToSurreal 3` is `two + 1/2`
(`Conway.tex` line 691; Figure `f2.pdf`: `3 ↦ 2 1/2, 4`). -/
theorem leftChild_three_eq_two_add_half :
    (leftChild (ordinalToSurreal (3 : Ordinal.{u}))).val = two + half := by
  have h23 : (2 : Ordinal.{u}) + 1 = 3 := by exact_mod_cast (rfl : (2 : ℕ) + 1 = 3)
  have h3L :
      (succHalfName (2 : Ordinal.{u})).IsNameOf
        (leftChild (ordinalToSurreal (3 : Ordinal.{u}))).val := by
    rw [← h23]
    exact succHalfName_isNameOf_leftChild 2
  have hadd : (succHalfName (2 : Ordinal.{u})).IsNameOf (two + half) := by
    have h := succHalfName_synonymous_addName (α := (2 : Ordinal.{u})) ?_ ?_
    · rwa [ordinalToSurreal_two] at h
    · intro t ht
      rw [intimateName_left] at ht
      rcases ht with ⟨w, _, rfl⟩
      have hw_le : gen w.val ≤ 1 := by
        have hw_lt : gen w.val < 2 := lt_of_lt_of_eq w.gen_lt (gen_ordinalToSurreal 2)
        exact Order.lt_two_iff.mp hw_lt
      have hw1 : w.val ≤ 1 := by
        simpa only [ordinalToSurreal_one] using le_ordinalToSurreal_of_gen_le hw_le
      have hlt : w.val + half < 1 + 1 := add_lt_add_of_le_of_lt hw1 half_lt_one
      rw [one_add_one, ← ordinalToSurreal_two] at hlt
      exact le_of_lt hlt
    · have h2 : (two : SurrealNumber.{u}) = 2 := by rw [← one_add_one, one_add_one_eq_two]
      have h3 : (2 : SurrealNumber.{u}) + 1 = 3 := by
        have h : ((2 + 1 : ℕ) : SurrealNumber.{u}) = ((3 : ℕ) : SurrealNumber.{u}) := rfl
        simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
      rw [ordinalToSurreal_two, h23, ordinalToSurreal_three, h2, h3]
  rw [← (Name.isNameOf_iff _ _).mp h3L, (Name.isNameOf_iff _ _).mp hadd]

/-- The left child of `(3 : SurrealNumber.{u})` is `5/2`
(`Conway.tex` line 691; Figure `f2.pdf`: `3 ↦ 2 1/2, 4`). -/
theorem leftChild_three :
    (leftChild (3 : SurrealNumber.{u})).val = (5 : SurrealNumber.{u}) / 2 := by
  rw [← ordinalToSurreal_three, leftChild_three_eq_two_add_half, two_add_half_eq_five_div_two]

/-- The left child of `3` lies strictly between `2` and `3`
(`Conway.tex` line 691; Figure `f2.pdf`). -/
theorem leftChild_three_between :
    two < (leftChild (ordinalToSurreal (3 : Ordinal.{u}))).val ∧
      (leftChild (ordinalToSurreal (3 : Ordinal.{u}))).val <
        ordinalToSurreal (3 : Ordinal.{u}) := by
  rw [leftChild_three_eq_two_add_half]
  refine ⟨lt_add_of_pos_right two zero_lt_half, ?_⟩
  rw [← leftChild_three_eq_two_add_half]
  exact leftChild_lt (ordinalToSurreal 3)

/-! ### Lineages and Dedekind Cuts of `SurrealNumber.{u}` (`Conway.tex` lines 745–757) -/

/-- A lineage `(x_α)_{α ∈ Ordinal.{u}}` in the genealogical tree: `gen (f α) = α`, each
`f (α + 1)` is one of the two children of `f α`, and at every limit ordinal `α`, `f α` is the
limit of its ascendants `(f β)_{β < α}` (`Conway.tex` line 745). -/
@[expose]
def IsLineage (f : Ordinal.{u} → SurrealNumber.{u}) : Prop :=
  ∃ (hgen : ∀ α : Ordinal.{u}, gen (f α) = α),
    (∀ α : Ordinal.{u}, IsParentOf (f α) (f (α + 1))) ∧
    (∀ α : Ordinal.{u}, Order.IsSuccLimit α →
      ∀ (β : Ordinal.{u}) (hβ : β < α),
        (ascendant (f α) β (lt_of_lt_of_eq hβ (hgen α).symm)).val = f β)

theorem IsLineage.gen_eq {f : Ordinal.{u} → SurrealNumber.{u}} (hf : IsLineage f)
    (α : Ordinal.{u}) : gen (f α) = α :=
  hf.1 α

theorem IsLineage.parent_succ {f : Ordinal.{u} → SurrealNumber.{u}} (hf : IsLineage f)
    (α : Ordinal.{u}) : IsParentOf (f α) (f (α + 1)) :=
  hf.2.1 α

theorem IsLineage.ascendant_limit {f : Ordinal.{u} → SurrealNumber.{u}} (hf : IsLineage f)
    {α β : Ordinal.{u}} (hlim : Order.IsSuccLimit α) (hβ : β < α) :
    (ascendant (f α) β (lt_of_lt_of_eq hβ (hf.gen_eq α).symm)).val = f β :=
  hf.2.2 α hlim β hβ

/-- In any lineage `f`, `f β` is the `β`-ascendant of `f α` for every `β < α`. -/
theorem IsLineage.ascendant_eq {f : Ordinal.{u} → SurrealNumber.{u}} (hf : IsLineage f)
    {α β : Ordinal.{u}} (hβ : β < α) :
    (ascendant (f α) β (lt_of_lt_of_eq hβ (hf.gen_eq α).symm)).val = f β := by
  induction α using Ordinal.limitRecOn with
  | zero => exact False.elim (not_lt_zero hβ)
  | add_one α ih =>
    have hα_lt : α < α + 1 := Order.lt_add_one_iff.mpr le_rfl
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hβ) with hβα | rfl
    · have htr := ascendant_ascendant (f (α + 1))
        (lt_of_lt_of_eq hα_lt (hf.gen_eq (α + 1)).symm) hβα
      have hp : (ascendant (f (α + 1)) α
          (lt_of_lt_of_eq hα_lt (hf.gen_eq (α + 1)).symm)).val = f α := by
        have hp0 := (hf.parent_succ α).ascendant_eq
        refine ext_of_gen_eq (by simp [hf.gen_eq]) (fun w hw ↦ ?_)
        rw [gen_ascendant] at hw
        let wα : Total α := ⟨w, hw⟩
        let wα' : Total (gen (f α)) := ⟨w, lt_of_lt_of_eq hw (hf.gen_eq α).symm⟩
        change wα.val ≤ (ascendant (f (α + 1)) α _).val ↔ w ≤ f α
        rw [mem_leftSet_ascendant_iff]
        have h1 := mem_leftSet_ascendant_iff (hf.parent_succ α).gen_lt wα'
        dsimp only [wα'] at h1
        rw [hp0] at h1
        exact h1.symm
      calc
        (ascendant (f (α + 1)) β _).val =
            (ascendant (ascendant (f (α + 1)) α _).val β _).val := htr.symm
        _ = (ascendant (f α) β _).val := by
          refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
          rw [gen_ascendant] at hw
          let wβ : Total β := ⟨w, hw⟩
          change wβ.val ≤ (ascendant (ascendant (f (α + 1)) α _).val β _).val ↔
            wβ.val ≤ (ascendant (f α) β _).val
          rw [mem_leftSet_ascendant_iff, mem_leftSet_ascendant_iff, hp]
        _ = f β := ih hβα
    · have hp0 := (hf.parent_succ β).ascendant_eq
      refine ext_of_gen_eq (by simp [hf.gen_eq]) (fun w hw ↦ ?_)
      rw [gen_ascendant] at hw
      let wβ : Total β := ⟨w, hw⟩
      let wβ' : Total (gen (f β)) := ⟨w, lt_of_lt_of_eq hw (hf.gen_eq β).symm⟩
      change wβ.val ≤ (ascendant (f (β + 1)) β _).val ↔ w ≤ f β
      rw [mem_leftSet_ascendant_iff]
      have h1 := mem_leftSet_ascendant_iff (hf.parent_succ β).gen_lt wβ'
      dsimp only [wβ'] at h1
      rw [hp0] at h1
      exact h1.symm
  | limit α hlim _ =>
    exact hf.ascendant_limit hlim hβ

/-- The ordinal embedding `ordinalToSurreal : Ordinal.{u} → SurrealNumber.{u}` forms the
right-hand lineage of the genealogical tree (`Conway.tex` line 749). -/
theorem isLineage_ordinalToSurreal :
    IsLineage (ordinalToSurreal : Ordinal.{u} → SurrealNumber.{u}) := by
  refine ⟨gen_ordinalToSurreal, fun α ↦ ?_, fun α _ β hβ ↦ ?_⟩
  · rw [isParentOf_iff_eq_child, rightChild_ordinalToSurreal]
    exact Or.inr rfl
  · refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
    rw [gen_ascendant] at hw
    let wβ : Total β := ⟨w, hw⟩
    change wβ.val ≤ (ascendant (ordinalToSurreal α) β _).val ↔ w ≤ ordinalToSurreal β
    rw [mem_leftSet_ascendant_iff]
    exact iff_of_true (le_ordinalToSurreal_of_gen_le (le_trans (le_of_lt hw) (le_of_lt hβ)))
      (le_ordinalToSurreal_of_gen_le (le_of_lt hw))

/-- A Dedekind partition cut `(𝒜 | ℬ)` of the proper class `SurrealNumber.{u}`
(`Conway.tex` line 753). -/
@[ext]
structure ClassCut : Type (u + 1) where
  /-- The left subclass `𝒜 ⊆ S`. -/
  left : Set SurrealNumber.{u}
  /-- The right subclass `ℬ ⊆ S`. -/
  right : Set SurrealNumber.{u}
  /-- Every element of `𝒜` is strictly less than every element of `ℬ` (`𝒜 < ℬ`). -/
  lt : SetLtSet left right
  /-- The two subclasses partition `SurrealNumber.{u}` (`S = 𝒜 ∪ ℬ`). -/
  union_eq : left ∪ right = Set.univ

theorem ClassCut.mem_right_iff_notMem_left (C : ClassCut.{u}) {x : SurrealNumber.{u}} :
    x ∈ C.right ↔ x ∉ C.left := by
  constructor
  · intro hx hxl
    exact lt_irrefl x (setLtSet_def.mp C.lt x hxl x hx)
  · intro hxl
    have hmem : x ∈ C.left ∪ C.right := by
      rw [C.union_eq]
      exact Set.mem_univ x
    exact hmem.resolve_left hxl

theorem ClassCut.mem_left_of_le (C : ClassCut.{u}) {x y : SurrealNumber.{u}}
    (hy : y ∈ C.left) (hxy : x ≤ y) : x ∈ C.left := by
  by_contra hx
  have hxr : x ∈ C.right := C.mem_right_iff_notMem_left.mpr hx
  exact not_lt_of_ge hxy (setLtSet_def.mp C.lt y hy x hxr)

theorem ClassCut.isLowerSet_left (C : ClassCut.{u}) : IsLowerSet C.left :=
  fun _ _ hba ha ↦ C.mem_left_of_le ha hba

/-- The transfinite sequence `x_α = (T_α ∩ 𝒜 | T_α ∩ ℬ)` delimited by a class cut `C = (𝒜 | ℬ)`
(`Conway.tex` line 753). -/
noncomputable def ClassCut.seq (C : ClassCut.{u}) (α : Ordinal.{u}) : Gen α :=
  ofCut α (cutOfPred (fun z ↦ z ∈ C.left) (fun hba ha ↦ C.mem_left_of_le ha hba))

@[simp]
theorem gen_classCut_seq (C : ClassCut.{u}) (α : Ordinal.{u}) : gen (C.seq α).val = α :=
  (C.seq α).gen_eq

@[simp]
theorem mem_leftSet_classCut_seq_iff (C : ClassCut.{u}) (α : Ordinal.{u}) (w : Total α) :
    w.val ≤ (C.seq α).val ↔ w.val ∈ C.left :=
  mem_leftSet_cutOfPred_iff (fun z ↦ z ∈ C.left) (fun hba ha ↦ C.mem_left_of_le ha hba) w

theorem ascendant_classCut_seq (C : ClassCut.{u}) {α β : Ordinal.{u}} (hβ : β < α) :
    (ascendant (C.seq α).val β (lt_of_lt_of_eq hβ (gen_classCut_seq C α).symm)).val =
      (C.seq β).val := by
  refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
  rw [gen_ascendant] at hw
  let wβ : Total β := ⟨w, hw⟩
  let wα : Total α := ⟨w, lt_trans hw hβ⟩
  change wβ.val ≤ (ascendant (C.seq α).val β _).val ↔ wβ.val ≤ (C.seq β).val
  rw [mem_leftSet_ascendant_iff, mem_leftSet_classCut_seq_iff C α wα,
    mem_leftSet_classCut_seq_iff C β wβ]

/-- Every class cut `C = (𝒜 | ℬ)` delimits a lineage `(x_α)_{α ∈ Ordinal.{u}}`
(`Conway.tex` line 753). -/
theorem isLineage_classCut_seq (C : ClassCut.{u}) :
    IsLineage (fun α ↦ (C.seq α).val) := by
  refine ⟨gen_classCut_seq C, fun α ↦ ?_, fun α _ β hβ ↦ ascendant_classCut_seq C hβ⟩
  have hlt : gen (C.seq α).val < gen (C.seq (α + 1)).val := by simp
  refine ⟨hlt, by simp, ?_⟩
  have hα_lt : α < gen (C.seq (α + 1)).val :=
    lt_of_lt_of_eq (Order.lt_add_one_iff.mpr (le_refl α)) (gen_classCut_seq C (α + 1)).symm
  have hasc := ascendant_classCut_seq C (Order.lt_add_one_iff.mpr (le_refl α))
  refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
  rw [gen_ascendant] at hw
  let w1 : Total (gen (C.seq α).val) := ⟨w, hw⟩
  let w2 : Total α := ⟨w, lt_of_lt_of_eq hw (gen_classCut_seq C α)⟩
  change w1.val ≤ (ascendant (C.seq (α + 1)).val (gen (C.seq α).val) hlt).val ↔
    w ≤ (C.seq α).val
  rw [mem_leftSet_ascendant_iff]
  dsimp only [w1]
  have h2 := mem_leftSet_ascendant_iff hα_lt w2
  dsimp only [w2] at h2
  rw [hasc] at h2
  exact h2.symm

/-- The class cut `(S | ∅)` of `SurrealNumber.{u}` delimiting the lineage of the ordinals
(`Conway.tex` line 757). -/
def ordinalClassCut : ClassCut.{u} where
  left := {x : SurrealNumber.{u} | ∃ α : Ordinal.{u}, x ≤ ordinalToSurreal α}
  right := ∅
  lt := setLtSet_def.mpr (fun _ _ _ hy ↦ False.elim (Set.notMem_empty _ hy))
  union_eq := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_empty_iff_false, or_false,
      Set.mem_univ, iff_true]
    exact ⟨gen x, le_ordinalToSurreal_of_gen_le le_rfl⟩

/-- The lineage delimited by `ordinalClassCut` coincides with `ordinalToSurreal` at every ordinal
`α` (`Conway.tex` line 757). -/
theorem ordinalClassCut_seq_eq (α : Ordinal.{u}) :
    (ordinalClassCut.seq α).val = ordinalToSurreal α := by
  refine ext_of_gen_eq (by simp) (fun w hw ↦ ?_)
  rw [gen_classCut_seq] at hw
  let wα : Total α := ⟨w, hw⟩
  change wα.val ≤ (ordinalClassCut.seq α).val ↔ w ≤ ordinalToSurreal α
  rw [mem_leftSet_classCut_seq_iff]
  change (∃ β : Ordinal.{u}, w ≤ ordinalToSurreal β) ↔ w ≤ ordinalToSurreal α
  exact iff_of_true ⟨gen w, le_ordinalToSurreal_of_gen_le le_rfl⟩
    (le_ordinalToSurreal_of_gen_le (le_of_lt hw))

end SurrealNumber

end Papers.arxiv_2101_11790

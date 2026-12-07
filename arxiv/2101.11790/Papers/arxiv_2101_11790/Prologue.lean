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

public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.Basic
public import Mathlib.Order.RelClasses

/-!
# Dedekind Partition Cuts, Order Amalgamation, Intervals, and Cofinality

This module formalizes Section 1 (*Un prologue*) and the preliminary order-theoretic notions
(*Notations, conventions, extensions*) of Labib Haddad's *A propos des nombres de Conway : Lettre
à un ami* (`arXiv:2101.11790v2`).

## Main declarations

- `Cut`: Dedekind partition cuts `(A | B)` of a linearly ordered type `E`, ordered by inclusion of
  left sets (`LinearOrder (Cut E)`).
- `Amalgam`: the linearly ordered disjoint union `E ⊔ Cut E` extending the orders on `E` and
  `Cut E` via `ofEl x ≤ ofCut (A | B) ↔ x ∈ A` and `ofCut (A | B) ≤ ofEl x ↔ x ∈ B`.
- `SetLtEl`, `ElLtSet`, `SetLtSet`, `SetLeSet`: set-level order abbreviations `X < z`, `z < Y`,
  `X < Y`, and `X ≤ Y`.
- `openInterval`, `closedInterval`, `setOpenInterval`, `setClosedInterval`: open and closed
  intervals for elements and subsets.
- `IsCofinalTo`, `MutuallyCofinal`, `IsCoinitialTo`, `MutuallyCoinitial`: cofinality and
  coinitiality predicates on subsets/subclasses.

## Source correspondence

- `Conway.tex` lines 234–235: definition of a cut `(A | B)` in a totally ordered set `E`.
- `Conway.tex` line 237: total order on `C(E)` via `(A | B) ≤ (C | D) ↔ A ⊆ C`.
- `Conway.tex` lines 241–246: total order on the amalgamation `A = E ∪ C(E)` and strict order
  characterization on `C(E)`.
- `Conway.tex` lines 256–260: set-order abbreviations and sandwiching `X < (X | Y) < Y` in `A`.
- `Conway.tex` lines 278–283: open and closed intervals `]x, y[`, `[x, y]`, `]X, Y[`, `[X, Y]`.
- `Conway.tex` line 328: cofinality and coinitiality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_11790

universe u

/-! ### Dedekind Partition Cuts -/

/-- A Dedekind partition cut `(A | B)` of a linearly ordered type `E`: a partition of `E` into a
lower set `left` and an upper set `right` with every element of `left` bounded above by every
element of `right`. -/
@[ext]
structure Cut (E : Type u) [LinearOrder E] where
  /-- The left (lower) part of the cut. -/
  left : Set E
  /-- The right (upper) part of the cut. -/
  right : Set E
  /-- Every element of `left` is less than or equal to every element of `right`. -/
  le_of_mem : ∀ a ∈ left, ∀ b ∈ right, a ≤ b
  /-- The two parts are disjoint. -/
  disjoint : Disjoint left right
  /-- The two parts cover all of `E`. -/
  union_eq : left ∪ right = Set.univ

namespace Cut

variable {E : Type u} [LinearOrder E]

/-- Membership in `c.right` is equivalent to non-membership in `c.left`. -/
@[simp]
theorem mem_right_iff_notMem_left (c : Cut E) {x : E} : x ∈ c.right ↔ x ∉ c.left := by
  constructor
  · intro hx hxl
    exact Set.disjoint_left.mp c.disjoint hxl hx
  · intro hxl
    have hmem : x ∈ c.left ∪ c.right := by
      rw [c.union_eq]
      exact Set.mem_univ x
    exact hmem.resolve_left hxl

/-- Membership in `c.left` is equivalent to non-membership in `c.right`. -/
theorem mem_left_iff_notMem_right (c : Cut E) {x : E} : x ∈ c.left ↔ x ∉ c.right := by
  rw [c.mem_right_iff_notMem_left, not_not]

/-- The right part of a cut equals the complement of the left part. -/
theorem right_eq_compl_left (c : Cut E) : c.right = c.leftᶜ := by
  ext x
  exact c.mem_right_iff_notMem_left

/-- Strict inequality holds between any element of `c.left` and any element of `c.right`. -/
theorem lt_of_mem (c : Cut E) {a b : E} (ha : a ∈ c.left) (hb : b ∈ c.right) : a < b := by
  refine lt_of_le_of_ne (c.le_of_mem a ha b hb) ?_
  rintro rfl
  exact Set.disjoint_left.mp c.disjoint ha hb

/-- `c.left` is downward closed. -/
theorem mem_left_of_le (c : Cut E) {a b : E} (hb : b ∈ c.left) (hab : a ≤ b) : a ∈ c.left := by
  by_contra ha
  have har : a ∈ c.right := c.mem_right_iff_notMem_left.mpr ha
  exact not_lt_of_ge hab (c.lt_of_mem hb har)

/-- `c.right` is upward closed. -/
theorem mem_right_of_le (c : Cut E) {a b : E} (ha : a ∈ c.right) (hab : a ≤ b) : b ∈ c.right := by
  by_contra hb
  have hbl : b ∈ c.left := c.mem_left_iff_notMem_right.mpr hb
  exact not_lt_of_ge hab (c.lt_of_mem hbl ha)

/-- Two cuts with equal left parts are equal. -/
theorem ext_left {c₁ c₂ : Cut E} (h : c₁.left = c₂.left) : c₁ = c₂ := by
  ext x
  · rw [h]
  · simp only [mem_right_iff_notMem_left, h]

/-- Constructs a cut from any downward-closed subset `A : Set E`. -/
def ofIsLowerSet (A : Set E) (hA : IsLowerSet A) : Cut E where
  left := A
  right := Aᶜ
  le_of_mem a ha b hb := by
    by_contra hba
    exact hb (hA (le_of_not_ge hba) ha)
  disjoint := disjoint_compl_right
  union_eq := Set.union_compl_self A

@[simp]
theorem left_ofIsLowerSet (A : Set E) (hA : IsLowerSet A) : (ofIsLowerSet A hA).left = A := by
  rfl

@[simp]
theorem right_ofIsLowerSet (A : Set E) (hA : IsLowerSet A) : (ofIsLowerSet A hA).right = Aᶜ := by
  rfl

/-- The natural order on `Cut E`: `(A | B) ≤ (C | D) ↔ A ⊆ C`. -/
instance instLE : LE (Cut E) where
  le c₁ c₂ := c₁.left ⊆ c₂.left

/-- Definitional characterization of `≤` on `Cut E`. -/
theorem le_def {c₁ c₂ : Cut E} : (c₁ ≤ c₂) = (c₁.left ⊆ c₂.left) := by
  rfl

/-- Logical equivalence for `≤` on `Cut E`. -/
@[simp]
theorem le_iff {c₁ c₂ : Cut E} : c₁ ≤ c₂ ↔ c₁.left ⊆ c₂.left := by
  rfl

/-- Contravariant characterization of `≤` on `Cut E` via right sets. -/
theorem le_iff_right_subset {c₁ c₂ : Cut E} : c₁ ≤ c₂ ↔ c₂.right ⊆ c₁.right := by
  simp only [le_iff, right_eq_compl_left, Set.compl_subset_compl]

noncomputable instance instLinearOrder : LinearOrder (Cut E) where
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ h₁₂ h₂₃ := Set.Subset.trans h₁₂ h₂₃
  le_antisymm _ _ h₁₂ h₂₁ := ext_left (Set.Subset.antisymm h₁₂ h₂₁)
  le_total c₁ c₂ := by
    by_cases h : c₁.left ⊆ c₂.left
    · exact Or.inl h
    · right
      rw [Set.not_subset] at h
      obtain ⟨a, ha₁, ha₂⟩ := h
      have ha₂r : a ∈ c₂.right := c₂.mem_right_iff_notMem_left.mpr ha₂
      intro x hx₂
      exact c₁.mem_left_of_le ha₁ (c₂.le_of_mem x hx₂ a ha₂r)
  toDecidableLE := Classical.decRel _

/-- Strict inequality on `Cut E` holds iff `c₁.left ⊆ c₂.left` and `c₂.left \ c₁.left` is
nonempty. -/
theorem lt_iff_subset_and_diff_nonempty {c₁ c₂ : Cut E} :
    c₁ < c₂ ↔ c₁.left ⊆ c₂.left ∧ (c₂.left \ c₁.left).Nonempty := by
  rw [lt_iff_le_and_ne, le_iff]
  constructor
  · rintro ⟨hsub, hne⟩
    refine ⟨hsub, ?_⟩
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hne (ext_left (Set.Subset.antisymm hsub hemp))
  · rintro ⟨hsub, ⟨x, hx₂, hx₁⟩⟩
    refine ⟨hsub, ?_⟩
    rintro rfl
    exact hx₁ hx₂

end Cut

/-! ### Amalgamation of `E` and `Cut E` -/

/-- The amalgamation `E ⊔ Cut E` of a linearly ordered type `E` and its cut type `Cut E`. -/
inductive Amalgam (E : Type u) [LinearOrder E] : Type u
  | ofEl (x : E) : Amalgam E
  | ofCut (c : Cut E) : Amalgam E

namespace Amalgam

variable {E : Type u} [LinearOrder E]

/-- Order relation on `Amalgam E`: extends `≤` on `E` and `Cut E`, with `ofEl x ≤ ofCut (A | B)`
iff `x ∈ A` and `ofCut (A | B) ≤ ofEl x` iff `x ∈ B`. -/
def le : Amalgam E → Amalgam E → Prop
  | .ofEl x, .ofEl y => x ≤ y
  | .ofEl x, .ofCut c => x ∈ c.left
  | .ofCut c, .ofEl x => x ∈ c.right
  | .ofCut c₁, .ofCut c₂ => c₁ ≤ c₂

noncomputable instance instLinearOrder : LinearOrder (Amalgam E) where
  le := le
  le_refl
    | .ofEl _ => by simp [le]
    | .ofCut _ => by simp [le]
  le_trans
    | .ofEl _, .ofEl _, .ofEl _, h₁₂, h₂₃ => by simp only [le] at *; exact le_trans h₁₂ h₂₃
    | .ofEl _, .ofEl _, .ofCut c, h₁₂, h₂₃ => by simp only [le] at *; exact c.mem_left_of_le h₂₃ h₁₂
    | .ofEl _, .ofCut c, .ofEl _, h₁₂, h₂₃ => by
        simp only [le] at *; exact c.le_of_mem _ h₁₂ _ h₂₃
    | .ofEl _, .ofCut _, .ofCut _, h₁₂, h₂₃ => by simp only [le] at *; exact h₂₃ h₁₂
    | .ofCut c, .ofEl _, .ofEl _, h₁₂, h₂₃ => by
        simp only [le] at *; exact c.mem_right_of_le h₁₂ h₂₃
    | .ofCut c₁, .ofEl x, .ofCut c₂, h₁₂, h₂₃ => by
        simp only [le] at *
        intro a ha₁
        exact c₂.mem_left_of_le h₂₃ (c₁.le_of_mem a ha₁ x h₁₂)
    | .ofCut _, .ofCut _, .ofEl _, h₁₂, h₂₃ => by
        simp only [le] at *; exact (Cut.le_iff_right_subset.mp h₁₂) h₂₃
    | .ofCut _, .ofCut _, .ofCut _, h₁₂, h₂₃ => by
        simp only [le] at *; exact Set.Subset.trans h₁₂ h₂₃
  le_antisymm
    | .ofEl _, .ofEl _, h₁₂, h₂₁ => by
        simp only [le] at *; exact congrArg ofEl (le_antisymm h₁₂ h₂₁)
    | .ofEl _, .ofCut c, h₁₂, h₂₁ => by
        simp only [le] at *; exact False.elim (Set.disjoint_left.mp c.disjoint h₁₂ h₂₁)
    | .ofCut c, .ofEl _, h₁₂, h₂₁ => by
        simp only [le] at *; exact False.elim (Set.disjoint_left.mp c.disjoint h₂₁ h₁₂)
    | .ofCut _, .ofCut _, h₁₂, h₂₁ => by
        simp only [le] at *; exact congrArg ofCut (Cut.ext_left (Set.Subset.antisymm h₁₂ h₂₁))
  le_total
    | .ofEl x, .ofEl y => by simp only [le]; exact le_total x y
    | .ofEl x, .ofCut c => by
      simp only [le]
      by_cases hx : x ∈ c.left
      · exact Or.inl hx
      · exact Or.inr (c.mem_right_iff_notMem_left.mpr hx)
    | .ofCut c, .ofEl x => by
      simp only [le]
      by_cases hx : x ∈ c.right
      · exact Or.inl hx
      · exact Or.inr (c.mem_left_iff_notMem_right.mpr hx)
    | .ofCut c₁, .ofCut c₂ => by simp only [le]; exact le_total c₁ c₂
  toDecidableLE := Classical.decRel _

@[simp]
theorem ofEl_le_ofEl_iff {x y : E} : ofEl x ≤ ofEl y ↔ x ≤ y := by
  simp only [LE.le, le]

@[simp]
theorem ofEl_le_ofCut_iff {x : E} {c : Cut E} : ofEl x ≤ ofCut c ↔ x ∈ c.left := by
  simp only [LE.le, le]

@[simp]
theorem ofCut_le_ofEl_iff {c : Cut E} {x : E} : ofCut c ≤ ofEl x ↔ x ∈ c.right := by
  simp only [LE.le, le]

@[simp]
theorem ofCut_le_ofCut_iff {c₁ c₂ : Cut E} : ofCut c₁ ≤ ofCut c₂ ↔ c₁ ≤ c₂ := by
  simp only [LE.le, le]

/-- Strict inequality `ofEl x < ofCut c` holds iff `x ∈ c.left`. -/
@[simp]
theorem ofEl_lt_ofCut_iff {x : E} {c : Cut E} : ofEl x < ofCut c ↔ x ∈ c.left := by
  rw [lt_iff_le_not_ge, ofEl_le_ofCut_iff, ofCut_le_ofEl_iff, c.mem_right_iff_notMem_left]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, not_not.mpr h⟩⟩

/-- Strict inequality `ofCut c < ofEl x` holds iff `x ∈ c.right`. -/
@[simp]
theorem ofCut_lt_ofEl_iff {c : Cut E} {x : E} : ofCut c < ofEl x ↔ x ∈ c.right := by
  rw [lt_iff_le_not_ge, ofCut_le_ofEl_iff, ofEl_le_ofCut_iff, c.mem_right_iff_notMem_left]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h⟩⟩

/-- The canonical order embedding of `E` into `Amalgam E`. -/
def elEmbedding : E ↪o Amalgam E where
  toFun := ofEl
  inj' _ _ h := Amalgam.ofEl.inj h
  map_rel_iff' := Iff.rfl

@[simp]
theorem elEmbedding_apply (x : E) : elEmbedding x = ofEl x := by
  rfl

/-- The canonical order embedding of `Cut E` into `Amalgam E`. -/
def cutEmbedding : Cut E ↪o Amalgam E where
  toFun := ofCut
  inj' _ _ h := Amalgam.ofCut.inj h
  map_rel_iff' := Iff.rfl

@[simp]
theorem cutEmbedding_apply (c : Cut E) : cutEmbedding c = ofCut c := by
  rfl

end Amalgam

/-! ### Set-Order Abbreviations, Intervals, and Cofinality -/

section SetOrder

variable {α : Type*} [Preorder α]

/-- `SetLtEl X z` (`X < z`) means every element of `X` is strictly less than `z`. -/
def SetLtEl (X : Set α) (z : α) : Prop := ∀ x ∈ X, x < z

/-- `ElLtSet z Y` (`z < Y`) means `z` is strictly less than every element of `Y`. -/
def ElLtSet (z : α) (Y : Set α) : Prop := ∀ y ∈ Y, z < y

/-- `SetLtSet X Y` (`X < Y`) means every element of `X` is strictly less than every element of
`Y`. -/
def SetLtSet (X Y : Set α) : Prop := ∀ x ∈ X, ∀ y ∈ Y, x < y

/-- `SetLeSet X Y` (`X ≤ Y`) means every element of `X` is less than or equal to every element of
`Y`. -/
def SetLeSet (X Y : Set α) : Prop := ∀ x ∈ X, ∀ y ∈ Y, x ≤ y

theorem setLtEl_def {X : Set α} {z : α} : SetLtEl X z = (∀ x ∈ X, x < z) := by
  rfl

theorem elLtSet_def {z : α} {Y : Set α} : ElLtSet z Y = (∀ y ∈ Y, z < y) := by
  rfl

theorem setLtSet_def {X Y : Set α} : SetLtSet X Y = (∀ x ∈ X, ∀ y ∈ Y, x < y) := by
  rfl

theorem setLeSet_def {X Y : Set α} : SetLeSet X Y = (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) := by
  rfl

/-- If `X < z` and `z < Y`, then `X < Y`. -/
theorem SetLtEl.trans_elLtSet {X Y : Set α} {z : α} (hX : SetLtEl X z) (hY : ElLtSet z Y) :
    SetLtSet X Y :=
  fun x hx y hy ↦ lt_trans (hX x hx) (hY y hy)

/-- In `Amalgam E`, every cut `c` satisfies `c.left < ofCut c < c.right`. -/
theorem Cut.sandwich_amalgam {E : Type u} [LinearOrder E] (c : Cut E) :
    SetLtEl (Amalgam.ofEl '' c.left) (Amalgam.ofCut c) ∧
      ElLtSet (Amalgam.ofCut c) (Amalgam.ofEl '' c.right) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact Amalgam.ofEl_lt_ofCut_iff.mpr ha
  · rintro _ ⟨b, hb, rfl⟩
    exact Amalgam.ofCut_lt_ofEl_iff.mpr hb

/-- Open interval `]x, y[` of elements strictly between `x` and `y`. -/
def openInterval (x y : α) : Set α := {z | x < z ∧ z < y}

/-- Closed interval `[x, y]` of elements between `x` and `y`. -/
def closedInterval (x y : α) : Set α := {z | x ≤ z ∧ z ≤ y}

@[simp]
theorem mem_openInterval_iff {x y z : α} : z ∈ openInterval x y ↔ x < z ∧ z < y := by
  rfl

@[simp]
theorem mem_closedInterval_iff {x y z : α} : z ∈ closedInterval x y ↔ x ≤ z ∧ z ≤ y := by
  rfl

/-- Open interval `]X, Y[` of elements strictly between `X` and `Y`. -/
def setOpenInterval (X Y : Set α) : Set α := {z | SetLtEl X z ∧ ElLtSet z Y}

@[simp]
theorem mem_setOpenInterval_iff {X Y : Set α} {z : α} :
    z ∈ setOpenInterval X Y ↔ SetLtEl X z ∧ ElLtSet z Y := by
  rfl

/-- Closed interval `[X, Y]` of elements between `X` and `Y`. -/
def setClosedInterval (X Y : Set α) : Set α :=
  {z | (∀ x ∈ X, x ≤ z) ∧ (∀ y ∈ Y, z ≤ y)}

@[simp]
theorem mem_setClosedInterval_iff {X Y : Set α} {z : α} :
    z ∈ setClosedInterval X Y ↔ (∀ x ∈ X, x ≤ z) ∧ (∀ y ∈ Y, z ≤ y) := by
  rfl

theorem openInterval_subset_closedInterval (x y : α) :
    openInterval x y ⊆ closedInterval x y :=
  fun _ hz ↦ ⟨le_of_lt hz.1, le_of_lt hz.2⟩

/-- In a linear order, the closed interval `[x, y]` is empty iff `y < x`. -/
theorem closedInterval_eq_empty_iff {β : Type*} [LinearOrder β] (x y : β) :
    closedInterval x y = ∅ ↔ y < x := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    by_contra hxy
    exact h x ⟨le_rfl, le_of_not_gt hxy⟩
  · rintro hyx z ⟨hxz, hzy⟩
    exact not_lt_of_ge (le_trans hxz hzy) hyx

/-- `Y` is cofinal to `X` if every element of `X` is bounded above by some element of `Y`. -/
def IsCofinalTo (Y X : Set α) : Prop := ∀ x ∈ X, ∃ y ∈ Y, x ≤ y

@[simp]
theorem isCofinalTo_iff {Y X : Set α} : IsCofinalTo Y X ↔ ∀ x ∈ X, ∃ y ∈ Y, x ≤ y := by
  rfl

/-- `X` and `Y` are mutually cofinal if each is cofinal to the other. -/
def MutuallyCofinal (X Y : Set α) : Prop := IsCofinalTo Y X ∧ IsCofinalTo X Y

@[simp]
theorem mutuallyCofinal_iff {X Y : Set α} :
    MutuallyCofinal X Y ↔ IsCofinalTo Y X ∧ IsCofinalTo X Y := by
  rfl

/-- `Y` is coinitial to `X` if every element of `X` is bounded below by some element of `Y`. -/
def IsCoinitialTo (Y X : Set α) : Prop := ∀ x ∈ X, ∃ y ∈ Y, y ≤ x

@[simp]
theorem isCoinitialTo_iff {Y X : Set α} : IsCoinitialTo Y X ↔ ∀ x ∈ X, ∃ y ∈ Y, y ≤ x := by
  rfl

/-- `X` and `Y` are mutually coinitial if each is coinitial to the other. -/
def MutuallyCoinitial (X Y : Set α) : Prop := IsCoinitialTo Y X ∧ IsCoinitialTo X Y

@[simp]
theorem mutuallyCoinitial_iff {X Y : Set α} :
    MutuallyCoinitial X Y ↔ IsCoinitialTo Y X ∧ IsCoinitialTo X Y := by
  rfl

theorem IsCofinalTo.refl (X : Set α) : IsCofinalTo X X :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

theorem IsCofinalTo.trans {X Y Z : Set α} (hXY : IsCofinalTo Y X) (hYZ : IsCofinalTo Z Y) :
    IsCofinalTo Z X := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hXY x hx
  obtain ⟨z, hz, hyz⟩ := hYZ y hy
  exact ⟨z, hz, le_trans hxy hyz⟩

theorem IsCoinitialTo.refl (X : Set α) : IsCoinitialTo X X :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

theorem IsCoinitialTo.trans {X Y Z : Set α} (hXY : IsCoinitialTo Y X) (hYZ : IsCoinitialTo Z Y) :
    IsCoinitialTo Z X := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hXY x hx
  obtain ⟨z, hz, hzy⟩ := hYZ y hy
  exact ⟨z, hz, le_trans hzy hyx⟩

end SetOrder

end Papers.arxiv_2101_11790

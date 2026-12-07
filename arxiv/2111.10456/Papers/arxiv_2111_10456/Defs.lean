module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Egor Lappo, Noah A. Rosenberg, "A lattice
   structure for ancestral configurations arising from the relationship between gene trees and
   species trees", arXiv:2111.10456 (v3), https://arxiv.org/abs/2111.10456, DOI:
   https://doi.org/10.1016/j.dam.2023.09.033. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic

/-!
# Leaf-Labeled Binary Trees, Subtrees, and Coalescence Ideals

This module formalizes the foundational tree, subtree, and coalescence-ideal definitions from
Sections 2 and 3 of Egor Lappo (Alimpiev) and Noah A. Rosenberg, *A lattice structure for ancestral
configurations arising from the relationship between gene trees and species trees*
(`arXiv:2111.10456v3`), under standard Lean axioms:

1. **Leaf-labeled binary rooted trees**: uniquely leaf-labeled trees
   (`IsLeafLabeledTree`), bijectively matching leaf label sets (`HasMatchingLabels`), branch trees
   with at least two leaves (`IsBranch`), leaf finite sets (`leafFinset`), and subtree hierarchies
   (`subtrees`, `leafSubtrees`, `internalSubtrees`, `nonRootInternalSubtrees`).
2. **Coalescence ideals and lineage configurations**:
   downward-closed subsets of non-root coalescences (`IsCoalescenceIdeal`, `coalescenceIdeals`),
   lineage configurations resulting from completed coalescences (`configOfCoalescences`), and
   recovery of the underlying coalescence ideal (`coalescencesOfConfig`).

## Main declarations

- `Papers.arxiv_2111_10456.IsLeafLabeledTree`, `Papers.arxiv_2111_10456.HasMatchingLabels`,
  `Papers.arxiv_2111_10456.IsBranch`, `Papers.arxiv_2111_10456.leafFinset`
- `Papers.arxiv_2111_10456.subtrees`, `Papers.arxiv_2111_10456.leafSubtrees`,
  `Papers.arxiv_2111_10456.internalSubtrees`, `Papers.arxiv_2111_10456.nonRootInternalSubtrees`
- `Papers.arxiv_2111_10456.IsCoalescenceIdeal`, `Papers.arxiv_2111_10456.coalescenceIdeals`,
  `Papers.arxiv_2111_10456.configOfCoalescences`, `Papers.arxiv_2111_10456.coalescencesOfConfig`

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{sec:def}`, lines 91–122): `IsLeafLabeledTree`, `HasMatchingLabels`,
    `IsBranch`, `leafFinset`, `subtrees`, `leafSubtrees`, `internalSubtrees`,
    `nonRootInternalSubtrees`.
  - Section 3 (`\label{sec:construction}`, lines 124–154): `IsCoalescenceIdeal`,
    `coalescenceIdeals`, `configOfCoalescences`, `coalescencesOfConfig`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

/-! ### 1. Leaf Sets, Subtrees, and Tree Invariants -/

section NoDecidableEq

variable {α : Type*}

/-- A binary tree shape is a uniquely leaf-labeled tree if its leaves carry pairwise distinct
labels. -/
def IsLeafLabeledTree (t : BinaryTreeShape α) : Prop := t.leafLabels.Nodup

lemma isLeafLabeledTree_def (t : BinaryTreeShape α) :
    IsLeafLabeledTree t = t.leafLabels.Nodup := rfl

@[simp] theorem isLeafLabeledTree_leaf (a : α) : IsLeafLabeledTree (.leaf a) :=
  List.nodup_singleton a

/-- Two binary trees `G` and `S` have bijectively matching leaf labels if both are uniquely
leaf-labeled and their leaf label lists are permutations of one another. -/
def HasMatchingLabels (G S : BinaryTreeShape α) : Prop :=
  IsLeafLabeledTree G ∧ IsLeafLabeledTree S ∧ G.leafLabels.Perm S.leafLabels

lemma hasMatchingLabels_def (G S : BinaryTreeShape α) :
    HasMatchingLabels G S =
      (IsLeafLabeledTree G ∧ IsLeafLabeledTree S ∧ G.leafLabels.Perm S.leafLabels) := rfl

theorem HasMatchingLabels.refl {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t) :
    HasMatchingLabels t t := ⟨ht, ht, List.Perm.refl _⟩

theorem HasMatchingLabels.symm {G S : BinaryTreeShape α} (h : HasMatchingLabels G S) :
    HasMatchingLabels S G := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem HasMatchingLabels.trans {T₁ T₂ T₃ : BinaryTreeShape α}
    (h₁ : HasMatchingLabels T₁ T₂) (h₂ : HasMatchingLabels T₂ T₃) :
    HasMatchingLabels T₁ T₃ := ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- A binary tree shape is a branch (has at least two leaves, i.e. at least one internal branch
node) if `1 ≤ t.numBranches`. -/
def IsBranch (t : BinaryTreeShape α) : Prop := 1 ≤ t.numBranches

lemma isBranch_def (t : BinaryTreeShape α) : IsBranch t = (1 ≤ t.numBranches) := rfl

/-- Decidability of `IsBranch`. -/
instance instDecidablePredIsBranch : DecidablePred (IsBranch (α := α)) :=
  fun t ↦ inferInstanceAs (Decidable (1 ≤ t.numBranches))

@[simp] theorem not_isBranch_leaf (a : α) : ¬ IsBranch (.leaf a) := by simp [IsBranch]
@[simp] theorem isBranch_branch (l r : BinaryTreeShape α) : IsBranch (.branch l r) := by
  simp [IsBranch]

theorem isBranch_iff_exists_branch {t : BinaryTreeShape α} :
    IsBranch t ↔ ∃ l r, t = .branch l r := by
  cases t with
  | leaf a => simp
  | branch l r => exact ⟨fun _ ↦ ⟨l, r, rfl⟩, fun _ ↦ isBranch_branch l r⟩

end NoDecidableEq

variable {α : Type*} [DecidableEq α]

/-- Decidability of `IsLeafLabeledTree`. -/
instance instDecidablePredIsLeafLabeledTree : DecidablePred (IsLeafLabeledTree (α := α)) :=
  fun t ↦ inferInstanceAs (Decidable t.leafLabels.Nodup)

/-- The finite set of leaf labels of a rooted binary tree shape `t`. -/
def leafFinset (t : BinaryTreeShape α) : Finset α := t.leafLabels.toFinset

lemma leafFinset_def (t : BinaryTreeShape α) : leafFinset t = t.leafLabels.toFinset := rfl

@[simp, grind =] theorem leafFinset_leaf (a : α) : leafFinset (.leaf a) = {a} := rfl
@[simp, grind =] theorem leafFinset_branch (l r : BinaryTreeShape α) :
    leafFinset (.branch l r) = leafFinset l ∪ leafFinset r := by
  simp [leafFinset, BinaryTreeShape.leafLabels_branch]

@[simp, grind =] theorem mem_leafFinset_iff {t : BinaryTreeShape α} {a : α} :
    a ∈ leafFinset t ↔ a ∈ t.leafLabels := List.mem_toFinset

theorem leafFinset_nonempty (t : BinaryTreeShape α) : (leafFinset t).Nonempty := by
  induction t with
  | leaf a => exact ⟨a, by simp⟩
  | branch l _ ihl _ => rw [leafFinset_branch]; exact ihl.mono subset_union_left

@[simp, grind =] theorem isLeafLabeledTree_branch {l r : BinaryTreeShape α} :
    IsLeafLabeledTree (.branch l r) ↔
      IsLeafLabeledTree l ∧ IsLeafLabeledTree r ∧ Disjoint (leafFinset l) (leafFinset r) := by
  simp only [IsLeafLabeledTree, BinaryTreeShape.leafLabels_branch, List.nodup_append,
    Finset.disjoint_left, mem_leafFinset_iff]; grind

theorem card_leafFinset_of_isLeafLabeledTree {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t) :
    (leafFinset t).card = t.leafLabels.length := List.toFinset_card_of_nodup ht

theorem card_leafFinset_eq_numBranches_add_one {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t) :
    (leafFinset t).card = t.numBranches + 1 := by
  rw [card_leafFinset_of_isLeafLabeledTree ht,
    BinaryTreeShape.length_leafLabels_eq_numBranches_add_one]

theorem hasMatchingLabels_iff_leafFinset_eq {G S : BinaryTreeShape α} :
    HasMatchingLabels G S ↔
      IsLeafLabeledTree G ∧ IsLeafLabeledTree S ∧ leafFinset G = leafFinset S := by
  refine ⟨fun ⟨hG, hS, hp⟩ ↦ ⟨hG, hS, ?_⟩, fun ⟨hG, hS, heq⟩ ↦ ⟨hG, hS, ?_⟩⟩
  · ext a; simp [mem_leafFinset_iff, hp.mem_iff]
  · rw [List.perm_ext_iff_of_nodup hG hS]; intro a; simp only [← mem_leafFinset_iff, heq]

/-- The finite set of all subtrees (nodes) of a binary tree shape `t`. -/
def subtrees : BinaryTreeShape α → Finset (BinaryTreeShape α)
  | .leaf a => {.leaf a}
  | .branch l r => insert (.branch l r) (subtrees l ∪ subtrees r)

@[simp, grind =] theorem subtrees_leaf (a : α) : subtrees (.leaf a) = {.leaf a} := rfl
@[simp, grind =] theorem subtrees_branch (l r : BinaryTreeShape α) :
    subtrees (.branch l r) = insert (.branch l r) (subtrees l ∪ subtrees r) := rfl

/-- The finite set of all single-leaf subtrees of `t`. -/
def leafSubtrees : BinaryTreeShape α → Finset (BinaryTreeShape α)
  | .leaf a => {.leaf a}
  | .branch l r => leafSubtrees l ∪ leafSubtrees r

@[simp, grind =] theorem leafSubtrees_leaf (a : α) : leafSubtrees (.leaf a) = {.leaf a} := rfl
@[simp, grind =] theorem leafSubtrees_branch (l r : BinaryTreeShape α) :
    leafSubtrees (.branch l r) = leafSubtrees l ∪ leafSubtrees r := rfl

/-- The finite set of all internal (branch) subtrees of `t`, corresponding to the coalescences of
`t`. -/
def internalSubtrees : BinaryTreeShape α → Finset (BinaryTreeShape α)
  | .leaf _ => ∅
  | .branch l r => insert (.branch l r) (internalSubtrees l ∪ internalSubtrees r)

@[simp, grind =] theorem internalSubtrees_leaf (a : α) : internalSubtrees (.leaf a) = ∅ := rfl
@[simp, grind =] theorem internalSubtrees_branch (l r : BinaryTreeShape α) :
    internalSubtrees (.branch l r) =
      insert (.branch l r) (internalSubtrees l ∪ internalSubtrees r) := rfl

/-- The finite set of all non-root internal subtrees of `t`, corresponding to coalescences strictly
below the root of `t`. -/
def nonRootInternalSubtrees : BinaryTreeShape α → Finset (BinaryTreeShape α)
  | .leaf _ => ∅
  | .branch l r => internalSubtrees l ∪ internalSubtrees r

@[simp, grind =] theorem nonRootInternalSubtrees_leaf (a : α) :
    nonRootInternalSubtrees (.leaf a) = ∅ := rfl
@[simp, grind =] theorem nonRootInternalSubtrees_branch (l r : BinaryTreeShape α) :
    nonRootInternalSubtrees (.branch l r) = internalSubtrees l ∪ internalSubtrees r := rfl

@[simp] theorem self_mem_subtrees (t : BinaryTreeShape α) : t ∈ subtrees t := by cases t <;> simp

theorem subtrees_subset_of_mem_subtrees {u t : BinaryTreeShape α} (hu : u ∈ subtrees t) :
    subtrees u ⊆ subtrees t := by
  induction t with
  | leaf a => simp only [subtrees_leaf, mem_singleton] at hu; rw [hu]
  | branch l r ihl ihr =>
    simp only [subtrees_branch, mem_insert, mem_union] at hu
    rcases hu with rfl | hl | hr
    · exact Subset.rfl
    · exact (ihl hl).trans (subset_union_left.trans (subset_insert _ _))
    · exact (ihr hr).trans (subset_union_right.trans (subset_insert _ _))

theorem mem_subtrees_trans {u v w : BinaryTreeShape α}
    (huv : u ∈ subtrees v) (hvw : v ∈ subtrees w) : u ∈ subtrees w :=
  subtrees_subset_of_mem_subtrees hvw huv

theorem leafFinset_subset_of_mem_subtrees {u t : BinaryTreeShape α} (hu : u ∈ subtrees t) :
    leafFinset u ⊆ leafFinset t := by
  induction t with
  | leaf a => simp only [subtrees_leaf, mem_singleton] at hu; rw [hu]
  | branch l r ihl ihr =>
    simp only [subtrees_branch, mem_insert, mem_union] at hu
    rcases hu with rfl | hl | hr
    · exact Subset.rfl
    · rw [leafFinset_branch]; exact (ihl hl).trans subset_union_left
    · rw [leafFinset_branch]; exact (ihr hr).trans subset_union_right

theorem numBranches_le_of_mem_subtrees {u t : BinaryTreeShape α} (hu : u ∈ subtrees t) :
    u.numBranches ≤ t.numBranches := by
  induction t with
  | leaf a => simp only [subtrees_leaf, mem_singleton] at hu; rw [hu]
  | branch l r ihl ihr =>
    simp only [subtrees_branch, mem_insert, mem_union] at hu
    rcases hu with rfl | hl | hr
    · exact le_rfl
    · have := ihl hl; simp [BinaryTreeShape.numBranches_branch]; omega
    · have := ihr hr; simp [BinaryTreeShape.numBranches_branch]; omega

theorem eq_of_mem_subtrees_of_numBranches_ge {u t : BinaryTreeShape α}
    (hu : u ∈ subtrees t) (hge : t.numBranches ≤ u.numBranches) : u = t := by
  induction t with
  | leaf a => simp only [subtrees_leaf, mem_singleton] at hu; exact hu
  | branch l r _ _ =>
    simp only [subtrees_branch, mem_insert, mem_union] at hu
    rcases hu with rfl | hl | hr
    · rfl
    · have := numBranches_le_of_mem_subtrees hl
      simp only [BinaryTreeShape.numBranches_branch] at hge; omega
    · have := numBranches_le_of_mem_subtrees hr
      simp only [BinaryTreeShape.numBranches_branch] at hge; omega

theorem mem_subtrees_antisymm {u v : BinaryTreeShape α}
    (huv : u ∈ subtrees v) (hvu : v ∈ subtrees u) : u = v :=
  eq_of_mem_subtrees_of_numBranches_ge huv (numBranches_le_of_mem_subtrees hvu)

theorem not_branch_mem_subtrees_left (l r : BinaryTreeShape α) : .branch l r ∉ subtrees l := by
  intro h; have := numBranches_le_of_mem_subtrees h
  simp only [BinaryTreeShape.numBranches_branch] at this; omega

theorem not_branch_mem_subtrees_right (l r : BinaryTreeShape α) : .branch l r ∉ subtrees r := by
  intro h; have := numBranches_le_of_mem_subtrees h
  simp only [BinaryTreeShape.numBranches_branch] at this; omega

theorem internalSubtrees_subset_subtrees (t : BinaryTreeShape α) :
    internalSubtrees t ⊆ subtrees t := by
  induction t with
  | leaf _ => exact empty_subset _
  | branch l r ihl ihr =>
    simp only [internalSubtrees_branch, subtrees_branch]
    exact insert_subset_insert _ (union_subset_union ihl ihr)

theorem leafSubtrees_subset_subtrees (t : BinaryTreeShape α) :
    leafSubtrees t ⊆ subtrees t := by
  induction t with
  | leaf _ => exact Subset.rfl
  | branch l r ihl ihr =>
    simp only [leafSubtrees_branch, subtrees_branch]
    exact (union_subset_union ihl ihr).trans (subset_insert _ _)

theorem mem_leafSubtrees_iff {u t : BinaryTreeShape α} :
    u ∈ leafSubtrees t ↔ ∃ a ∈ leafFinset t, u = .leaf a := by
  induction t with
  | leaf a => simp only [leafSubtrees_leaf, mem_singleton, leafFinset_leaf, exists_eq_left]
  | branch l r ihl ihr =>
    simp only [leafSubtrees_branch, mem_union, ihl, ihr, leafFinset_branch]; aesop

theorem leafSubtrees_eq_image_leaf (t : BinaryTreeShape α) :
    leafSubtrees t = (leafFinset t).image BinaryTreeShape.leaf := by
  ext u; simp only [mem_leafSubtrees_iff, mem_image]; tauto

@[simp] theorem card_leafSubtrees (t : BinaryTreeShape α) :
    (leafSubtrees t).card = (leafFinset t).card := by
  rw [leafSubtrees_eq_image_leaf, card_image_of_injective]; intro x y h; cases h; rfl

theorem mem_internalSubtrees_iff {u t : BinaryTreeShape α} :
    u ∈ internalSubtrees t ↔ u ∈ subtrees t ∧ IsBranch u := by
  induction t with
  | leaf a =>
    simp only [internalSubtrees_leaf, notMem_empty, subtrees_leaf, mem_singleton, false_iff,
      not_and]; rintro rfl; exact not_isBranch_leaf a
  | branch l r ihl ihr =>
    simp only [internalSubtrees_branch, mem_insert, mem_union, ihl, ihr, subtrees_branch]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨hl, hb⟩ | ⟨hr, hb⟩)
      · exact ⟨Or.inl rfl, isBranch_branch l r⟩
      · exact ⟨Or.inr (Or.inl hl), hb⟩
      · exact ⟨Or.inr (Or.inr hr), hb⟩
    · rintro ⟨rfl | hl | hr, hb⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨hl, hb⟩)
      · exact Or.inr (Or.inr ⟨hr, hb⟩)

theorem subtrees_eq_leafSubtrees_union_internalSubtrees (t : BinaryTreeShape α) :
    subtrees t = leafSubtrees t ∪ internalSubtrees t := by
  ext u; simp only [mem_union, mem_internalSubtrees_iff, mem_leafSubtrees_iff]
  refine ⟨fun hu ↦ ?_, ?_⟩
  · cases u with
    | leaf a =>
      have := leafFinset_subset_of_mem_subtrees hu; exact Or.inl ⟨a, by simpa using this, rfl⟩
    | branch l r => exact Or.inr ⟨hu, isBranch_branch l r⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨hu, _⟩)
    · exact leafSubtrees_subset_subtrees t (mem_leafSubtrees_iff.mpr ⟨a, ha, rfl⟩)
    · exact hu

theorem disjoint_leafSubtrees_internalSubtrees (t : BinaryTreeShape α) :
    Disjoint (leafSubtrees t) (internalSubtrees t) := by
  rw [Finset.disjoint_left]; intro u hu1 hu2
  rcases mem_leafSubtrees_iff.mp hu1 with ⟨a, _, rfl⟩
  exact not_isBranch_leaf a (mem_internalSubtrees_iff.mp hu2).2

theorem nonRootInternalSubtrees_eq_erase (t : BinaryTreeShape α) :
    nonRootInternalSubtrees t = (internalSubtrees t).erase t := by
  cases t with
  | leaf a => simp
  | branch l r =>
    simp only [nonRootInternalSubtrees_branch, internalSubtrees_branch]
    rw [erase_insert]; simp only [mem_union, not_or]
    exact ⟨fun h ↦ not_branch_mem_subtrees_left l r (internalSubtrees_subset_subtrees l h),
      fun h ↦ not_branch_mem_subtrees_right l r (internalSubtrees_subset_subtrees r h)⟩

theorem nonRootInternalSubtrees_subset_internalSubtrees (t : BinaryTreeShape α) :
    nonRootInternalSubtrees t ⊆ internalSubtrees t := by
  rw [nonRootInternalSubtrees_eq_erase]; exact erase_subset _ _

theorem nonRootInternalSubtrees_subset_subtrees (t : BinaryTreeShape α) :
    nonRootInternalSubtrees t ⊆ subtrees t :=
  (nonRootInternalSubtrees_subset_internalSubtrees t).trans (internalSubtrees_subset_subtrees t)

theorem internalSubtrees_subset_of_mem_internalSubtrees {u t : BinaryTreeShape α}
    (hu : u ∈ internalSubtrees t) : internalSubtrees u ⊆ internalSubtrees t := by
  intro w hw; rw [mem_internalSubtrees_iff] at hu hw ⊢; exact ⟨mem_subtrees_trans hw.1 hu.1, hw.2⟩

theorem internalSubtrees_subset_nonRootInternalSubtrees_of_mem {u t : BinaryTreeShape α}
    (hu : u ∈ nonRootInternalSubtrees t) : internalSubtrees u ⊆ nonRootInternalSubtrees t := by
  cases t with
  | leaf a => simp at hu
  | branch l r =>
    simp only [nonRootInternalSubtrees_branch, mem_union] at hu ⊢
    rcases hu with hl | hr
    · exact (internalSubtrees_subset_of_mem_internalSubtrees hl).trans subset_union_left
    · exact (internalSubtrees_subset_of_mem_internalSubtrees hr).trans subset_union_right

theorem isLeafLabeledTree_of_mem_subtrees {u t : BinaryTreeShape α}
    (ht : IsLeafLabeledTree t) (hu : u ∈ subtrees t) : IsLeafLabeledTree u := by
  induction t with
  | leaf a => simp only [subtrees_leaf, mem_singleton] at hu; rwa [hu]
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, _⟩
    simp only [subtrees_branch, mem_insert, mem_union] at hu
    rcases hu with rfl | h1 | h2
    · exact ht
    · exact ihl hl h1
    · exact ihr hr h2

theorem not_mem_subtrees_of_disjoint_leafFinset {u v : BinaryTreeShape α}
    (hd : Disjoint (leafFinset u) (leafFinset v)) : u ∉ subtrees v := by
  intro h; obtain ⟨a, ha⟩ := leafFinset_nonempty u
  exact Finset.disjoint_left.mp hd ha (leafFinset_subset_of_mem_subtrees h ha)

theorem disjoint_subtrees_of_disjoint_leafFinset {l r : BinaryTreeShape α}
    (hd : Disjoint (leafFinset l) (leafFinset r)) : Disjoint (subtrees l) (subtrees r) := by
  rw [Finset.disjoint_left]; intro u hul hur; obtain ⟨a, ha⟩ := leafFinset_nonempty u
  exact Finset.disjoint_left.mp hd
    (leafFinset_subset_of_mem_subtrees hul ha) (leafFinset_subset_of_mem_subtrees hur ha)

theorem disjoint_internalSubtrees_of_disjoint_leafFinset {l r : BinaryTreeShape α}
    (hd : Disjoint (leafFinset l) (leafFinset r)) :
    Disjoint (internalSubtrees l) (internalSubtrees r) :=
  (disjoint_subtrees_of_disjoint_leafFinset hd).mono
    (internalSubtrees_subset_subtrees l) (internalSubtrees_subset_subtrees r)

/-- In a uniquely leaf-labeled tree `t`, subtree inclusion among nodes `u, v ∈ subtrees t` is
equivalent to inclusion of their descendant leaf sets (`leafFinset u ⊆ leafFinset v`). -/
theorem mem_subtrees_iff_leafFinset_subset {t u v : BinaryTreeShape α}
    (ht : IsLeafLabeledTree t) (hu : u ∈ subtrees t) (hv : v ∈ subtrees t) :
    u ∈ subtrees v ↔ leafFinset u ⊆ leafFinset v := by
  refine ⟨leafFinset_subset_of_mem_subtrees, ?_⟩
  induction t with
  | leaf a =>
    simp only [subtrees_leaf, mem_singleton] at hu hv
    rw [hu, hv]; exact fun _ ↦ self_mem_subtrees _
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp ht with ⟨htl, htr, hdisj⟩
    intro hsub; simp only [subtrees_branch, mem_insert, mem_union] at hu hv
    rcases hv with rfl | hvl | hvr
    · simp only [subtrees_branch, mem_insert, mem_union]; exact hu
    · have husub : leafFinset u ⊆ leafFinset l :=
        hsub.trans (leafFinset_subset_of_mem_subtrees hvl)
      rcases hu with rfl | hul | hur
      · obtain ⟨b, hb⟩ := leafFinset_nonempty r
        exact (Finset.disjoint_left.mp hdisj (husub (by simp [hb])) hb).elim
      · exact ihl htl hul hvl hsub
      · obtain ⟨a, ha⟩ := leafFinset_nonempty u
        exact (Finset.disjoint_left.mp hdisj (husub ha)
          (leafFinset_subset_of_mem_subtrees hur ha)).elim
    · have husub : leafFinset u ⊆ leafFinset r :=
        hsub.trans (leafFinset_subset_of_mem_subtrees hvr)
      rcases hu with rfl | hul | hur
      · obtain ⟨a, ha⟩ := leafFinset_nonempty l
        exact (Finset.disjoint_left.mp hdisj ha (husub (by simp [ha]))).elim
      · obtain ⟨a, ha⟩ := leafFinset_nonempty u
        exact (Finset.disjoint_left.mp hdisj
          (leafFinset_subset_of_mem_subtrees hul ha) (husub ha)).elim
      · exact ihr htr hur hvr hsub

theorem eq_of_mem_subtrees_of_leafFinset_eq {t u v : BinaryTreeShape α}
    (ht : IsLeafLabeledTree t) (hu : u ∈ subtrees t) (hv : v ∈ subtrees t)
    (heq : leafFinset u = leafFinset v) : u = v :=
  mem_subtrees_antisymm ((mem_subtrees_iff_leafFinset_subset ht hu hv).mpr heq.le)
    ((mem_subtrees_iff_leafFinset_subset ht hv hu).mpr heq.ge)

theorem card_internalSubtrees {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t) :
    (internalSubtrees t).card = t.numBranches := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp ht with ⟨htl, htr, hdisj⟩
    simp only [internalSubtrees_branch, BinaryTreeShape.numBranches_branch]
    have hnot : .branch l r ∉ internalSubtrees l ∪ internalSubtrees r := by
      simp only [mem_union, not_or]
      exact ⟨fun h ↦ not_branch_mem_subtrees_left l r (internalSubtrees_subset_subtrees l h),
        fun h ↦ not_branch_mem_subtrees_right l r (internalSubtrees_subset_subtrees r h)⟩
    rw [card_insert_of_notMem hnot,
      card_union_of_disjoint (disjoint_internalSubtrees_of_disjoint_leafFinset hdisj),
      ihl htl, ihr htr]

theorem card_nonRootInternalSubtrees {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t) :
    (nonRootInternalSubtrees t).card = t.numBranches - 1 := by
  cases t with
  | leaf a => rfl
  | branch l r =>
    rw [nonRootInternalSubtrees_eq_erase, card_erase_of_mem (by simp), card_internalSubtrees ht]

/-! ### 2. Coalescence Ideals and Lineage Configurations -/

/-- A subset `I` of non-root internal nodes of `G` is a coalescence ideal if it is downward closed
under descendant coalescences (`u ∈ I → internalSubtrees u ⊆ I`). -/
def IsCoalescenceIdeal (G : BinaryTreeShape α) (I : Finset (BinaryTreeShape α)) : Prop :=
  I ⊆ nonRootInternalSubtrees G ∧ ∀ u ∈ I, internalSubtrees u ⊆ I

lemma isCoalescenceIdeal_def (G : BinaryTreeShape α) (I : Finset (BinaryTreeShape α)) :
    IsCoalescenceIdeal G I =
      (I ⊆ nonRootInternalSubtrees G ∧ ∀ u ∈ I, internalSubtrees u ⊆ I) := rfl

theorem isCoalescenceIdeal_iff {G : BinaryTreeShape α} {I : Finset (BinaryTreeShape α)} :
    IsCoalescenceIdeal G I ↔
      I ⊆ nonRootInternalSubtrees G ∧ ∀ u ∈ I, internalSubtrees u ⊆ I := .rfl

/-- Decidability of `IsCoalescenceIdeal`. -/
instance instDecidablePredIsCoalescenceIdeal (G : BinaryTreeShape α) :
    DecidablePred (IsCoalescenceIdeal G) :=
  fun I ↦ inferInstanceAs
    (Decidable (I ⊆ nonRootInternalSubtrees G ∧ ∀ u ∈ I, internalSubtrees u ⊆ I))

/-- The finite set of all coalescence ideals of `G`. -/
def coalescenceIdeals (G : BinaryTreeShape α) : Finset (Finset (BinaryTreeShape α)) :=
  (nonRootInternalSubtrees G).powerset.filter (IsCoalescenceIdeal G)

lemma coalescenceIdeals_def (G : BinaryTreeShape α) :
    coalescenceIdeals G = (nonRootInternalSubtrees G).powerset.filter (IsCoalescenceIdeal G) := rfl

@[simp, grind =] theorem mem_coalescenceIdeals_iff {G : BinaryTreeShape α}
    {I : Finset (BinaryTreeShape α)} : I ∈ coalescenceIdeals G ↔ IsCoalescenceIdeal G I := by
  simp only [coalescenceIdeals, mem_filter, mem_powerset, and_iff_right_iff_imp]; exact fun h ↦ h.1

@[simp] theorem isCoalescenceIdeal_empty (G : BinaryTreeShape α) : IsCoalescenceIdeal G ∅ :=
  ⟨empty_subset _, fun _ h ↦ (notMem_empty _ h).elim⟩

@[simp] theorem isCoalescenceIdeal_nonRootInternalSubtrees (G : BinaryTreeShape α) :
    IsCoalescenceIdeal G (nonRootInternalSubtrees G) :=
  ⟨Subset.rfl, fun _ hu ↦ internalSubtrees_subset_nonRootInternalSubtrees_of_mem hu⟩

theorem IsCoalescenceIdeal.union {G : BinaryTreeShape α} {I₁ I₂ : Finset (BinaryTreeShape α)}
    (h₁ : IsCoalescenceIdeal G I₁) (h₂ : IsCoalescenceIdeal G I₂) :
    IsCoalescenceIdeal G (I₁ ∪ I₂) := by
  refine ⟨union_subset h₁.1 h₂.1, fun u hu ↦ ?_⟩
  rcases mem_union.mp hu with hu1 | hu2
  · exact (h₁.2 u hu1).trans subset_union_left
  · exact (h₂.2 u hu2).trans subset_union_right

theorem IsCoalescenceIdeal.inter {G : BinaryTreeShape α} {I₁ I₂ : Finset (BinaryTreeShape α)}
    (h₁ : IsCoalescenceIdeal G I₁) (h₂ : IsCoalescenceIdeal G I₂) :
    IsCoalescenceIdeal G (I₁ ∩ I₂) :=
  ⟨inter_subset_left.trans h₁.1, fun u hu ↦
    subset_inter (h₁.2 u (mem_inter.mp hu).1) (h₂.2 u (mem_inter.mp hu).2)⟩

/-- The lineage configuration of `t` resulting from a set `I` of completed coalescences: walking
downward from the root of `t`, each branch node in `I` is stopped at as a single coalesced lineage,
while uncoalesced branch nodes split into the configurations of their two children. -/
def configOfCoalescences :
    BinaryTreeShape α → Finset (BinaryTreeShape α) → Finset (BinaryTreeShape α)
  | .leaf a, _ => {.leaf a}
  | .branch l r, I =>
    if .branch l r ∈ I then {.branch l r}
    else configOfCoalescences l I ∪ configOfCoalescences r I

@[simp, grind =] theorem configOfCoalescences_leaf (a : α) (I : Finset (BinaryTreeShape α)) :
    configOfCoalescences (.leaf a) I = {.leaf a} := rfl

@[simp, grind =] theorem configOfCoalescences_branch (l r : BinaryTreeShape α)
    (I : Finset (BinaryTreeShape α)) :
    configOfCoalescences (.branch l r) I =
      if .branch l r ∈ I then {.branch l r}
      else configOfCoalescences l I ∪ configOfCoalescences r I := rfl

/-- The set of internal coalescences that have taken place to form the lineages in configuration
`c`, given by the union of `internalSubtrees w` over all lineages `w ∈ c`. -/
def coalescencesOfConfig (c : Finset (BinaryTreeShape α)) : Finset (BinaryTreeShape α) :=
  c.biUnion internalSubtrees

lemma coalescencesOfConfig_def (c : Finset (BinaryTreeShape α)) :
    coalescencesOfConfig c = c.biUnion internalSubtrees := rfl

@[simp, grind =] theorem coalescencesOfConfig_empty :
    coalescencesOfConfig (∅ : Finset (BinaryTreeShape α)) = ∅ := rfl
@[simp, grind =] theorem coalescencesOfConfig_singleton (u : BinaryTreeShape α) :
    coalescencesOfConfig {u} = internalSubtrees u := by simp [coalescencesOfConfig]
@[simp, grind =] theorem coalescencesOfConfig_union (c₁ c₂ : Finset (BinaryTreeShape α)) :
    coalescencesOfConfig (c₁ ∪ c₂) = coalescencesOfConfig c₁ ∪ coalescencesOfConfig c₂ :=
  Finset.union_biUnion

theorem configOfCoalescences_subset_subtrees (t : BinaryTreeShape α)
    (I : Finset (BinaryTreeShape α)) : configOfCoalescences t I ⊆ subtrees t := by
  induction t with
  | leaf a => exact Subset.rfl
  | branch l r ihl ihr =>
    simp only [configOfCoalescences_branch, subtrees_branch]; split_ifs
    · exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · exact (union_subset_union ihl ihr).trans (subset_insert _ _)

theorem biUnion_leafFinset_configOfCoalescences (t : BinaryTreeShape α)
    (I : Finset (BinaryTreeShape α)) :
    (configOfCoalescences t I).biUnion leafFinset = leafFinset t := by
  induction t with
  | leaf a => simp
  | branch l r ihl ihr =>
    simp only [configOfCoalescences_branch]; split_ifs
    · simp
    · rw [Finset.union_biUnion, ihl, ihr, leafFinset_branch]

@[simp] theorem configOfCoalescences_empty (t : BinaryTreeShape α) :
    configOfCoalescences t ∅ = leafSubtrees t := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr => simp [ihl, ihr]

theorem configOfCoalescences_eq_singleton_of_internalSubtrees_subset
    {u : BinaryTreeShape α} {I : Finset (BinaryTreeShape α)} (h : internalSubtrees u ⊆ I) :
    configOfCoalescences u I = {u} := by
  cases u with
  | leaf a => rfl
  | branch l r => have hmem : .branch l r ∈ I := h (by simp); simp [hmem]

theorem configOfCoalescences_nonRootInternalSubtrees (l r : BinaryTreeShape α) :
    configOfCoalescences (.branch l r) (nonRootInternalSubtrees (.branch l r)) = {l, r} := by
  have hnot : .branch l r ∉ internalSubtrees l ∪ internalSubtrees r := by
    simp only [mem_union, not_or]
    exact ⟨fun h ↦ not_branch_mem_subtrees_left l r (internalSubtrees_subset_subtrees l h),
      fun h ↦ not_branch_mem_subtrees_right l r (internalSubtrees_subset_subtrees r h)⟩
  simp only [configOfCoalescences_branch, nonRootInternalSubtrees_branch, hnot, ↓reduceIte]
  rw [configOfCoalescences_eq_singleton_of_internalSubtrees_subset subset_union_left,
    configOfCoalescences_eq_singleton_of_internalSubtrees_subset subset_union_right]
  ext x; simp

theorem configOfCoalescences_congr_inter_internalSubtrees (t : BinaryTreeShape α)
    {I₁ I₂ : Finset (BinaryTreeShape α)}
    (h : I₁ ∩ internalSubtrees t = I₂ ∩ internalSubtrees t) :
    configOfCoalescences t I₁ = configOfCoalescences t I₂ := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr =>
    have hroot : .branch l r ∈ I₁ ↔ .branch l r ∈ I₂ := by
      have h1 : .branch l r ∈ I₁ ∩ internalSubtrees (.branch l r) ↔
          .branch l r ∈ I₂ ∩ internalSubtrees (.branch l r) := by rw [h]
      simpa using h1
    have hl : I₁ ∩ internalSubtrees l = I₂ ∩ internalSubtrees l := by
      ext u; have hu : u ∈ I₁ ∩ internalSubtrees (.branch l r) ↔
          u ∈ I₂ ∩ internalSubtrees (.branch l r) := by rw [h]
      simp only [mem_inter, internalSubtrees_branch, mem_insert, mem_union] at hu ⊢
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hu.mp ⟨h1, Or.inr (Or.inl h2)⟩).1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(hu.mpr ⟨h1, Or.inr (Or.inl h2)⟩).1, h2⟩⟩
    have hr : I₁ ∩ internalSubtrees r = I₂ ∩ internalSubtrees r := by
      ext u; have hu : u ∈ I₁ ∩ internalSubtrees (.branch l r) ↔
          u ∈ I₂ ∩ internalSubtrees (.branch l r) := by rw [h]
      simp only [mem_inter, internalSubtrees_branch, mem_insert, mem_union] at hu ⊢
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hu.mp ⟨h1, Or.inr (Or.inr h2)⟩).1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨(hu.mpr ⟨h1, Or.inr (Or.inr h2)⟩).1, h2⟩⟩
    simp only [configOfCoalescences_branch, hroot, ihl hl, ihr hr]

theorem coalescencesOfConfig_configOfCoalescences_of_downwardClosed
    (t : BinaryTreeShape α) {I : Finset (BinaryTreeShape α)}
    (hdown : ∀ u ∈ I ∩ internalSubtrees t, internalSubtrees u ⊆ I) :
    coalescencesOfConfig (configOfCoalescences t I) = I ∩ internalSubtrees t := by
  induction t with
  | leaf a => simp
  | branch l r ihl ihr =>
    simp only [configOfCoalescences_branch]; split_ifs with hmem
    · rw [coalescencesOfConfig_singleton]
      exact (inter_eq_right.mpr (hdown (.branch l r) (mem_inter.mpr ⟨hmem, by simp⟩))).symm
    · rw [coalescencesOfConfig_union]
      have hdown_l : ∀ u ∈ I ∩ internalSubtrees l, internalSubtrees u ⊆ I :=
        fun u hu ↦ hdown u (mem_inter.mpr ⟨(mem_inter.mp hu).1, by simp [(mem_inter.mp hu).2]⟩)
      have hdown_r : ∀ u ∈ I ∩ internalSubtrees r, internalSubtrees u ⊆ I :=
        fun u hu ↦ hdown u (mem_inter.mpr ⟨(mem_inter.mp hu).1, by simp [(mem_inter.mp hu).2]⟩)
      rw [ihl hdown_l, ihr hdown_r, ← inter_union_distrib_left]; ext u
      simp only [mem_inter, mem_union, internalSubtrees_branch, mem_insert]
      refine ⟨fun ⟨huI, hlr⟩ ↦ ⟨huI, Or.inr hlr⟩, fun ⟨huI, h⟩ ↦ ⟨huI, ?_⟩⟩
      rcases h with rfl | hlr
      · exact (hmem huI).elim
      · exact hlr

/-- Recovering the coalescence ideal from a lineage configuration: for any coalescence ideal `I` of
`G`, `coalescencesOfConfig (configOfCoalescences G I) = I`. -/
@[simp, grind =] theorem coalescencesOfConfig_configOfCoalescences {G : BinaryTreeShape α}
    {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal G I) :
    coalescencesOfConfig (configOfCoalescences G I) = I := by
  rw [coalescencesOfConfig_configOfCoalescences_of_downwardClosed G
    (fun u hu ↦ hI.2 u (mem_inter.mp hu).1)]
  exact inter_eq_left.mpr (hI.1.trans (nonRootInternalSubtrees_subset_internalSubtrees G))

theorem configOfCoalescences_injOn (G : BinaryTreeShape α) :
    Set.InjOn (configOfCoalescences G) {I | IsCoalescenceIdeal G I} := by
  intro I₁ hI₁ I₂ hI₂ heq
  rw [← coalescencesOfConfig_configOfCoalescences hI₁, heq,
    coalescencesOfConfig_configOfCoalescences hI₂]

theorem disjoint_leafFinset_of_mem_configOfCoalescences {t : BinaryTreeShape α}
    (ht : IsLeafLabeledTree t) {I : Finset (BinaryTreeShape α)} {u v : BinaryTreeShape α}
    (hu : u ∈ configOfCoalescences t I) (hv : v ∈ configOfCoalescences t I) (hne : u ≠ v) :
    Disjoint (leafFinset u) (leafFinset v) := by
  revert hu hv
  induction t with
  | leaf a =>
    intro hu hv; simp only [configOfCoalescences_leaf, mem_singleton] at hu hv
    exact (hne (hu.trans hv.symm)).elim
  | branch l r ihl ihr =>
    intro hu hv; rcases isLeafLabeledTree_branch.mp ht with ⟨htl, htr, hdisj⟩
    simp only [configOfCoalescences_branch] at hu hv; split_ifs at hu hv with hmem
    · simp only [mem_singleton] at hu hv; exact (hne (hu.trans hv.symm)).elim
    · rcases mem_union.mp hu with hul | hur <;> rcases mem_union.mp hv with hvl | hvr
      · exact ihl htl hul hvl
      · exact hdisj.mono
          (leafFinset_subset_of_mem_subtrees (configOfCoalescences_subset_subtrees l I hul))
          (leafFinset_subset_of_mem_subtrees (configOfCoalescences_subset_subtrees r I hvr))
      · exact hdisj.symm.mono
          (leafFinset_subset_of_mem_subtrees (configOfCoalescences_subset_subtrees r I hur))
          (leafFinset_subset_of_mem_subtrees (configOfCoalescences_subset_subtrees l I hvl))
      · exact ihr htr hur hvr

theorem not_mem_subtrees_of_mem_configOfCoalescences {t : BinaryTreeShape α}
    (ht : IsLeafLabeledTree t) {I : Finset (BinaryTreeShape α)} {u v : BinaryTreeShape α}
    (hu : u ∈ configOfCoalescences t I) (hv : v ∈ configOfCoalescences t I) (hne : u ≠ v) :
    u ∉ subtrees v :=
  not_mem_subtrees_of_disjoint_leafFinset
    (disjoint_leafFinset_of_mem_configOfCoalescences ht hu hv hne)

theorem card_configOfCoalescences_add_card_coalescences {t : BinaryTreeShape α}
    (ht : IsLeafLabeledTree t) {I : Finset (BinaryTreeShape α)}
    (hdown : ∀ u ∈ I ∩ internalSubtrees t, internalSubtrees u ⊆ I) :
    (configOfCoalescences t I).card + (I ∩ internalSubtrees t).card = t.numBranches + 1 := by
  induction t with
  | leaf a => simp
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp ht with ⟨htl, htr, hdisj⟩
    simp only [configOfCoalescences_branch]; split_ifs with hmem
    · have hsub : internalSubtrees (.branch l r) ⊆ I :=
        hdown (.branch l r) (mem_inter.mpr ⟨hmem, by simp⟩)
      rw [card_singleton, inter_eq_right.mpr hsub, card_internalSubtrees ht]; omega
    · have hdisj_cfg : Disjoint (configOfCoalescences l I) (configOfCoalescences r I) :=
        (disjoint_subtrees_of_disjoint_leafFinset hdisj).mono
          (configOfCoalescences_subset_subtrees l I) (configOfCoalescences_subset_subtrees r I)
      have hdown_l : ∀ u ∈ I ∩ internalSubtrees l, internalSubtrees u ⊆ I :=
        fun u hu ↦ hdown u (mem_inter.mpr ⟨(mem_inter.mp hu).1, by simp [(mem_inter.mp hu).2]⟩)
      have hdown_r : ∀ u ∈ I ∩ internalSubtrees r, internalSubtrees u ⊆ I :=
        fun u hu ↦ hdown u (mem_inter.mpr ⟨(mem_inter.mp hu).1, by simp [(mem_inter.mp hu).2]⟩)
      have hinter : I ∩ internalSubtrees (.branch l r) =
          (I ∩ internalSubtrees l) ∪ (I ∩ internalSubtrees r) := by
        ext u; simp only [mem_inter, internalSubtrees_branch, mem_insert, mem_union]; grind
      have hdisj_int : Disjoint (I ∩ internalSubtrees l) (I ∩ internalSubtrees r) :=
        (disjoint_internalSubtrees_of_disjoint_leafFinset hdisj).mono
          inter_subset_right inter_subset_right
      rw [card_union_of_disjoint hdisj_cfg, hinter, card_union_of_disjoint hdisj_int]
      have hl := ihl htl hdown_l; have hr := ihr htr hdown_r
      simp only [BinaryTreeShape.numBranches_branch]; omega

theorem card_configOfCoalescences_of_isCoalescenceIdeal {G : BinaryTreeShape α}
    (hG : IsLeafLabeledTree G) {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal G I) :
    (configOfCoalescences G I).card + I.card = G.numBranches + 1 := by
  have heq : I ∩ internalSubtrees G = I :=
    inter_eq_left.mpr (hI.1.trans (nonRootInternalSubtrees_subset_internalSubtrees G))
  have h := card_configOfCoalescences_add_card_coalescences hG
    (fun u hu ↦ hI.2 u (mem_inter.mp hu).1)
  rwa [heq] at h

end Papers.arxiv_2111_10456

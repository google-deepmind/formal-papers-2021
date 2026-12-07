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

public import Papers.arxiv_2111_10456.LabeledHistories
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Branching Recurrence for Labeled Histories and Steel's Formula

This module formalizes the branching recurrence for labeled histories $h(S)$, Steel's formula,
and caterpillar / caterpillar-like labeled-history counts from Section 5 of Egor Lappo
(Alimpiev) and Noah A. Rosenberg, *A lattice structure for
ancestral configurations arising from the relationship between gene trees and species trees*
(`arXiv:2111.10456v3`), under standard Lean axioms, building on and re-exporting `LabeledHistories`:

1. **Full labeled histories and branching recurrence**: `IsFullLabeledHistory`,
   `fullLabeledHistories`, `card_fullLabeledHistories`, and `numLabeledHistories_branch`.
2. **Steel's formula**: `numInternalNodesOfLeafCard`,
   `steel_formula_internal_mul`, `steel_formula_nonRoot_mul`, `steel_formula_nonRoot_div`,
   `steel_formula_leafCard_mul`, `steel_formula_leafCard_div`, `steel_formula_card_leafFinset_div`,
   and `steel_formula_nonRoot_leafCard_mul`.
3. **Caterpillar and caterpillar-like labeled-history counts**:
   `numLabeledHistories_caterpillarTree` ($h(\mathcal{C}_n) = 1$) and
   `numLabeledHistories_caterpillarLikeFamily` ($h(S_k) = h(S)$).

## Main declarations

- `Papers.arxiv_2111_10456.IsFullLabeledHistory`,
  `Papers.arxiv_2111_10456.fullLabeledHistories`,
  `Papers.arxiv_2111_10456.numLabeledHistories_branch`
- `Papers.arxiv_2111_10456.numInternalNodesOfLeafCard`,
  `Papers.arxiv_2111_10456.steel_formula_internal_mul`,
  `Papers.arxiv_2111_10456.steel_formula_nonRoot_mul`,
  `Papers.arxiv_2111_10456.steel_formula_nonRoot_div`,
  `Papers.arxiv_2111_10456.steel_formula_leafCard_mul`,
  `Papers.arxiv_2111_10456.steel_formula_leafCard_div`,
  `Papers.arxiv_2111_10456.steel_formula_card_leafFinset_div`
- `Papers.arxiv_2111_10456.numLabeledHistories_caterpillarTree`,
  `Papers.arxiv_2111_10456.numLabeledHistories_caterpillarLikeFamily`

## Source correspondence

- `main.tex`:
  - Section 5 (`\label{sec:chains}`, lines 245–257) & Eq. (1):
    `numLabeledHistories_branch`, `numInternalNodesOfLeafCard`, `steel_formula_internal_mul`,
    `steel_formula_nonRoot_mul`, `steel_formula_nonRoot_div`, `steel_formula_leafCard_mul`,
    `steel_formula_leafCard_div`, `steel_formula_card_leafFinset_div`,
    `numLabeledHistories_caterpillarTree`, `numLabeledHistories_caterpillarLikeFamily`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

variable {α : Type*} [DecidableEq α]

/-! ### 1. Full Labeled Histories and the Branching Recurrence for $h(S)$ -/

/-- A full labeled history of `t` is a linear extension of all internal subtrees
`internalSubtrees t` (including the root of `t` when `t` is a branch). -/
def IsFullLabeledHistory (t : BinaryTreeShape α) (L : List (BinaryTreeShape α)) : Prop :=
  L.Nodup ∧ L.toFinset = internalSubtrees t ∧
    L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)

lemma isFullLabeledHistory_def (t : BinaryTreeShape α) (L : List (BinaryTreeShape α)) :
    IsFullLabeledHistory t L =
      (L.Nodup ∧ L.toFinset = internalSubtrees t ∧
        L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)) := rfl

theorem isFullLabeledHistory_iff {t : BinaryTreeShape α} {L : List (BinaryTreeShape α)} :
    IsFullLabeledHistory t L ↔
      L.Nodup ∧ L.toFinset = internalSubtrees t ∧
        L.Pairwise (fun u v ↦ v ∉ internalSubtrees u) := .rfl

/-- Decidability of `IsFullLabeledHistory`. -/
instance instDecidablePredIsFullLabeledHistory (t : BinaryTreeShape α) :
    DecidablePred (IsFullLabeledHistory t) :=
  fun L ↦ inferInstanceAs
    (Decidable (L.Nodup ∧ L.toFinset = internalSubtrees t ∧
      L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)))

/-- The finite set of all full labeled histories of `t`. -/
def fullLabeledHistories (t : BinaryTreeShape α) : Finset (List (BinaryTreeShape α)) :=
  (nodupListsOfCard (internalSubtrees t) (internalSubtrees t).card).filter (IsFullLabeledHistory t)

lemma fullLabeledHistories_def (t : BinaryTreeShape α) :
    fullLabeledHistories t =
      (nodupListsOfCard (internalSubtrees t)
        (internalSubtrees t).card).filter (IsFullLabeledHistory t) := rfl

@[simp] theorem mem_fullLabeledHistories_iff {t : BinaryTreeShape α}
    {L : List (BinaryTreeShape α)} :
    L ∈ fullLabeledHistories t ↔ IsFullLabeledHistory t L := by
  simp only [fullLabeledHistories, mem_filter, mem_nodupListsOfCard_self_iff,
    and_iff_right_iff_imp]
  exact fun h ↦ ⟨h.1, h.2.1⟩

theorem length_of_mem_fullLabeledHistories {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t)
    {L : List (BinaryTreeShape α)} (hL : L ∈ fullLabeledHistories t) :
    L.length = t.numBranches := by
  rcases mem_fullLabeledHistories_iff.mp hL with ⟨hnd, hfin, _⟩
  rw [← List.toFinset_card_of_nodup hnd, hfin, card_internalSubtrees ht]

theorem card_fullLabeledHistories (t : BinaryTreeShape α) :
    (fullLabeledHistories t).card = numLabeledHistories t := by
  cases t with
  | leaf a =>
    rw [numLabeledHistories_leaf]
    have heq : fullLabeledHistories (.leaf a) = {[]} := by
      ext L
      simp only [mem_fullLabeledHistories_iff, isFullLabeledHistory_iff, internalSubtrees_leaf,
        List.toFinset_eq_empty_iff, mem_singleton]
      exact ⟨fun h ↦ h.2.1, fun h ↦ by subst h; simp⟩
    simp [heq]
  | branch l r =>
    rw [numLabeledHistories_def]; symm
    refine card_bij (fun L _ ↦ L ++ [.branch l r]) ?_
      (fun _ _ _ _ h ↦ List.append_left_inj _ |>.mp h) ?_
    · intro L hL
      rcases mem_labeledHistories_iff.mp hL with ⟨hnd, hfin, hpw⟩
      rw [mem_fullLabeledHistories_iff]
      have hnot : .branch l r ∉ L := by
        rw [← List.mem_toFinset, hfin, nonRootInternalSubtrees_eq_erase]; exact notMem_erase _ _
      refine ⟨hnd.append (List.nodup_singleton _) (List.disjoint_singleton.mpr hnot), ?_, ?_⟩
      · rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, hfin,
          nonRootInternalSubtrees_branch, internalSubtrees_branch, union_comm, insert_eq]
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, fun u hu v hv ↦ ?_⟩
        simp only [List.mem_singleton] at hv; subst hv; intro hbr
        have hu_sub : u ∈ nonRootInternalSubtrees (.branch l r) := hfin ▸ List.mem_toFinset.mpr hu
        rw [nonRootInternalSubtrees_eq_erase, mem_erase] at hu_sub
        exact hu_sub.1 (mem_subtrees_antisymm
          (internalSubtrees_subset_subtrees _ hu_sub.2) (internalSubtrees_subset_subtrees _ hbr))
    · intro M hM
      rcases mem_fullLabeledHistories_iff.mp hM with ⟨hnd, hfin, hpw⟩
      have hne : M ≠ [] := fun h ↦ by subst h; exact Finset.insert_ne_empty _ _ hfin.symm
      have hsplit := List.dropLast_append_getLast hne
      have hlast_eq : M.getLast hne = .branch l r := by
        by_contra hne_root
        have hbr_mem : .branch l r ∈ M := by rw [← List.mem_toFinset, hfin]; simp
        rw [← hsplit, List.mem_append, List.mem_singleton] at hbr_mem
        rcases hbr_mem with hbr_drop | hbr_last
        · rw [← hsplit, List.pairwise_append] at hpw
          have hlast_int : M.getLast hne ∈ internalSubtrees (.branch l r) := by
            rw [← hfin, List.mem_toFinset]; exact List.getLast_mem hne
          exact hpw.2.2 (.branch l r) hbr_drop (M.getLast hne) (List.mem_singleton_self _)
            hlast_int
        · exact hne_root hbr_last.symm
      have hsplit' : M.dropLast ++ [.branch l r] = M := hlast_eq ▸ hsplit
      refine ⟨M.dropLast, mem_labeledHistories_iff.mpr ?_, hsplit'⟩
      have hfin' : (M.dropLast ++ [BinaryTreeShape.branch l r]).toFinset =
          internalSubtrees (.branch l r) := by rw [hsplit', hfin]
      rw [← hsplit', List.nodup_append] at hnd; rw [← hsplit', List.pairwise_append] at hpw
      refine ⟨hnd.1, ?_, hpw.1⟩
      have hnot : .branch l r ∉ M.dropLast :=
        fun hm ↦ hnd.2.2 (.branch l r) hm (.branch l r) (List.mem_singleton_self _) rfl
      rw [nonRootInternalSubtrees_eq_erase, ← hfin', List.toFinset_append,
        List.toFinset_cons, List.toFinset_nil, insert_empty_eq, union_comm, ← insert_eq,
        erase_insert (List.mem_toFinset.not.mpr hnot)]

/-- Branching recurrence for the number of labeled histories $h(S)$: for any uniquely leaf-labeled
tree `.branch l r`,
$h(\mathrm{branch}\ l\ r) =
\binom{l.\mathrm{numBranches} + r.\mathrm{numBranches}}{l.\mathrm{numBranches}} h(l) h(r)$. -/
theorem numLabeledHistories_branch {l r : BinaryTreeShape α}
    (ht : IsLeafLabeledTree (.branch l r)) :
    numLabeledHistories (.branch l r) =
      (l.numBranches + r.numBranches).choose l.numBranches *
        numLabeledHistories l * numLabeledHistories r := by
  rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, hdisj⟩
  have hdisj_int : Disjoint (internalSubtrees l) (internalSubtrees r) :=
    disjoint_internalSubtrees_of_disjoint_leafFinset hdisj
  let p : BinaryTreeShape α → Bool := fun u ↦ decide (u ∈ internalSubtrees l)
  have hbiU : labeledHistories (.branch l r) =
      (fullLabeledHistories l ×ˢ fullLabeledHistories r).biUnion
        (fun P ↦ (shuffles P.1 P.2).toFinset) := by
    ext L
    simp only [mem_labeledHistories_iff, mem_biUnion, mem_product, List.mem_toFinset, Prod.exists]
    constructor
    · rintro ⟨hnd, hfin, hpw⟩
      let L₁ := L.filter p; let L₂ := L.filter (fun z ↦ !p z)
      have hL₁ : L₁ ∈ fullLabeledHistories l := by
        rw [mem_fullLabeledHistories_iff]; refine ⟨hnd.filter _, ?_, hpw.filter _⟩
        ext u; simp only [L₁, p, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        refine ⟨fun h ↦ h.2, fun hu ↦ ⟨?_, hu⟩⟩
        rw [← List.mem_toFinset, hfin, nonRootInternalSubtrees_branch]; exact mem_union_left _ hu
      have hL₂ : L₂ ∈ fullLabeledHistories r := by
        rw [mem_fullLabeledHistories_iff]; refine ⟨hnd.filter _, ?_, hpw.filter _⟩
        ext u
        simp only [L₂, p, List.mem_toFinset, List.mem_filter, Bool.not_eq_true',
          decide_eq_false_iff_not]
        refine ⟨fun ⟨huL, hunot⟩ ↦ ?_, fun hu ↦ ⟨?_, Finset.disjoint_right.mp hdisj_int hu⟩⟩
        · have hu_un : u ∈ internalSubtrees l ∪ internalSubtrees r := by
            rw [← nonRootInternalSubtrees_branch, ← hfin, List.mem_toFinset]; exact huL
          exact (mem_union.mp hu_un).resolve_left hunot
        · rw [← List.mem_toFinset, hfin, nonRootInternalSubtrees_branch]; exact mem_union_right _ hu
      have hp₁ : ∀ x ∈ L₁, p x = true := fun x hx ↦ (List.mem_filter.mp hx).2
      have hp₂ : ∀ y ∈ L₂, p y = false := fun y hy ↦ by simpa using (List.mem_filter.mp hy).2
      exact ⟨L₁, L₂, ⟨hL₁, hL₂⟩, (mem_shuffles_iff_filter p hp₁ hp₂ L).mpr ⟨rfl, rfl⟩⟩
    · rintro ⟨L₁, L₂, ⟨hL₁, hL₂⟩, hshuf⟩
      rcases mem_fullLabeledHistories_iff.mp hL₁ with ⟨hnd₁, hfin₁, hpw₁⟩
      rcases mem_fullLabeledHistories_iff.mp hL₂ with ⟨hnd₂, hfin₂, hpw₂⟩
      have hperm := perm_append_of_mem_shuffles hshuf
      have hdisj_list : List.Disjoint L₁ L₂ := fun u hu₁ hu₂ ↦
        Finset.disjoint_left.mp hdisj_int
          (hfin₁ ▸ List.mem_toFinset.mpr hu₁) (hfin₂ ▸ List.mem_toFinset.mpr hu₂)
      refine ⟨hperm.nodup_iff.mpr (hnd₁.append hnd₂ hdisj_list), ?_, ?_⟩
      · ext u
        rw [List.mem_toFinset, hperm.mem_iff, List.mem_append, ← List.mem_toFinset,
          ← List.mem_toFinset, hfin₁, hfin₂, nonRootInternalSubtrees_branch, mem_union]
      · refine pairwise_of_mem_shuffles hpw₁ hpw₂ (fun x hx y hy ↦ ⟨?_, ?_⟩) hshuf
        · intro hyx
          exact Finset.disjoint_left.mp hdisj_int
            (internalSubtrees_subset_of_mem_internalSubtrees
              (hfin₁ ▸ List.mem_toFinset.mpr hx) hyx) (hfin₂ ▸ List.mem_toFinset.mpr hy)
        · intro hxy
          exact Finset.disjoint_left.mp hdisj_int (hfin₁ ▸ List.mem_toFinset.mpr hx)
            (internalSubtrees_subset_of_mem_internalSubtrees
              (hfin₂ ▸ List.mem_toFinset.mpr hy) hxy)
  have hp₁ : ∀ {A : List (BinaryTreeShape α)}, A ∈ fullLabeledHistories l →
      ∀ x ∈ A, p x = true := fun hA x hx ↦ by
    simp [p, ← (mem_fullLabeledHistories_iff.mp hA).2.1, hx]
  have hp₂ : ∀ {B : List (BinaryTreeShape α)}, B ∈ fullLabeledHistories r →
      ∀ y ∈ B, p y = false := fun hB y hy ↦ by
    simp only [p, decide_eq_false_iff_not]
    exact Finset.disjoint_right.mp hdisj_int
      ((mem_fullLabeledHistories_iff.mp hB).2.1 ▸ List.mem_toFinset.mpr hy)
  rw [numLabeledHistories_def, hbiU, card_biUnion]
  · have hconst : ∀ P ∈ fullLabeledHistories l ×ˢ fullLabeledHistories r,
        (shuffles P.1 P.2).toFinset.card =
          (l.numBranches + r.numBranches).choose l.numBranches := by
      rintro ⟨L₁, L₂⟩ hP; rcases mem_product.mp hP with ⟨hL₁, hL₂⟩
      rw [List.toFinset_card_of_nodup (nodup_shuffles p (hp₁ hL₁) (hp₂ hL₂)), length_shuffles,
        length_of_mem_fullLabeledHistories hl hL₁, length_of_mem_fullLabeledHistories hr hL₂]
    rw [sum_congr rfl hconst, sum_const, card_product, card_fullLabeledHistories l,
      card_fullLabeledHistories r, smul_eq_mul]; ring
  · rintro ⟨L₁, L₂⟩ hP ⟨M₁, M₂⟩ hQ hne
    rcases mem_product.mp hP with ⟨hL₁, hL₂⟩; rcases mem_product.mp hQ with ⟨hM₁, hM₂⟩
    change Disjoint (shuffles L₁ L₂).toFinset (shuffles M₁ M₂).toFinset
    rw [Finset.disjoint_left]; intro L h₁ h₂
    rw [List.mem_toFinset, mem_shuffles_iff_filter p (hp₁ hL₁) (hp₂ hL₂)] at h₁
    rw [List.mem_toFinset, mem_shuffles_iff_filter p (hp₁ hM₁) (hp₂ hM₂)] at h₂
    exact hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))

/-! ### 2. Steel's Formula and Caterpillar Labeled Histories -/

/-- Steel's formula over all internal subtrees: for any uniquely leaf-labeled tree `S`,
$h(S) \cdot \prod_{u \in \mathrm{internalSubtrees}(S)} u.\mathrm{numBranches} =
(S.\mathrm{numBranches})!$. -/
theorem steel_formula_internal_mul {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    numLabeledHistories S * ∏ u ∈ internalSubtrees S, u.numBranches =
      S.numBranches.factorial := by
  induction S with
  | leaf a => simp
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp hS with ⟨hl, hr, hdisj⟩
    have hnot : .branch l r ∉ internalSubtrees l ∪ internalSubtrees r := by
      simp only [mem_union, not_or]
      exact ⟨fun h ↦ not_branch_mem_subtrees_left l r (internalSubtrees_subset_subtrees l h),
        fun h ↦ not_branch_mem_subtrees_right l r (internalSubtrees_subset_subtrees r h)⟩
    have hchoose :=
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l.numBranches r.numBranches)
    rw [Nat.add_sub_cancel_left] at hchoose
    rw [internalSubtrees_branch, prod_insert hnot,
      prod_union (disjoint_internalSubtrees_of_disjoint_leafFinset hdisj),
      numLabeledHistories_branch hS]
    calc ((l.numBranches + r.numBranches).choose l.numBranches *
            numLabeledHistories l * numLabeledHistories r) *
          ((BinaryTreeShape.branch l r).numBranches *
            ((∏ u ∈ internalSubtrees l, u.numBranches) *
              ∏ u ∈ internalSubtrees r, u.numBranches))
        = (BinaryTreeShape.branch l r).numBranches *
            ((l.numBranches + r.numBranches).choose l.numBranches *
              (numLabeledHistories l * ∏ u ∈ internalSubtrees l, u.numBranches) *
              (numLabeledHistories r * ∏ u ∈ internalSubtrees r, u.numBranches)) := by ring
      _ = (BinaryTreeShape.branch l r).numBranches *
            ((l.numBranches + r.numBranches).choose l.numBranches *
              l.numBranches.factorial * r.numBranches.factorial) := by rw [ihl hl, ihr hr]
      _ = (BinaryTreeShape.branch l r).numBranches *
            (l.numBranches + r.numBranches).factorial := by rw [hchoose]
      _ = (BinaryTreeShape.branch l r).numBranches.factorial := by
          rw [BinaryTreeShape.numBranches_branch, Nat.factorial_succ]

/-- Steel's formula over non-root internal subtrees: for any uniquely leaf-labeled tree `S`,
$h(S) \cdot \prod_{u \in \mathrm{nonRootInternalSubtrees}(S)} u.\mathrm{numBranches} =
(S.\mathrm{numBranches} - 1)!$. -/
theorem steel_formula_nonRoot_mul {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    numLabeledHistories S * ∏ u ∈ nonRootInternalSubtrees S, u.numBranches =
      (S.numBranches - 1).factorial := by
  cases S with
  | leaf a => simp
  | branch l r =>
    rcases isLeafLabeledTree_branch.mp hS with ⟨hl, hr, hdisj⟩
    have hchoose :=
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l.numBranches r.numBranches)
    rw [Nat.add_sub_cancel_left] at hchoose
    rw [nonRootInternalSubtrees_branch,
      prod_union (disjoint_internalSubtrees_of_disjoint_leafFinset hdisj),
      numLabeledHistories_branch hS]
    calc ((l.numBranches + r.numBranches).choose l.numBranches *
            numLabeledHistories l * numLabeledHistories r) *
          ((∏ u ∈ internalSubtrees l, u.numBranches) *
            ∏ u ∈ internalSubtrees r, u.numBranches)
        = (l.numBranches + r.numBranches).choose l.numBranches *
            (numLabeledHistories l * ∏ u ∈ internalSubtrees l, u.numBranches) *
            (numLabeledHistories r * ∏ u ∈ internalSubtrees r, u.numBranches) := by ring
      _ = (l.numBranches + r.numBranches).choose l.numBranches *
            l.numBranches.factorial * r.numBranches.factorial := by
          rw [steel_formula_internal_mul hl, steel_formula_internal_mul hr]
      _ = ((BinaryTreeShape.branch l r).numBranches - 1).factorial := by
          rw [BinaryTreeShape.numBranches_branch, Nat.add_sub_cancel, hchoose]

/-- Exact division form of Steel's formula over non-root internal subtrees. -/
theorem steel_formula_nonRoot_div {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    numLabeledHistories S =
      (S.numBranches - 1).factorial / ∏ u ∈ nonRootInternalSubtrees S, u.numBranches := by
  rw [← steel_formula_nonRoot_mul hS, Nat.mul_div_cancel]
  exact Finset.prod_pos fun u hu ↦
    (mem_internalSubtrees_iff.mp (nonRootInternalSubtrees_subset_internalSubtrees S hu)).2

/-- The number $d_r(S)$ of internal nodes of `S` from which exactly `r` leaves (taxa)
descend. -/
def numInternalNodesOfLeafCard (S : BinaryTreeShape α) (r : ℕ) : ℕ :=
  ((internalSubtrees S).filter (fun u ↦ (leafFinset u).card = r)).card

lemma numInternalNodesOfLeafCard_def (S : BinaryTreeShape α) (r : ℕ) :
    numInternalNodesOfLeafCard S r =
      ((internalSubtrees S).filter (fun u ↦ (leafFinset u).card = r)).card := rfl

/-- The number of non-root internal nodes of `S` from which exactly `r` leaves descend. -/
def numNonRootInternalNodesOfLeafCard (S : BinaryTreeShape α) (r : ℕ) : ℕ :=
  ((nonRootInternalSubtrees S).filter (fun u ↦ (leafFinset u).card = r)).card

lemma numNonRootInternalNodesOfLeafCard_def (S : BinaryTreeShape α) (r : ℕ) :
    numNonRootInternalNodesOfLeafCard S r =
      ((nonRootInternalSubtrees S).filter (fun u ↦ (leafFinset u).card = r)).card := rfl

private theorem prod_numBranches_eq_prod_leafCard {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) {A : Finset (BinaryTreeShape α)} (hA : A ⊆ internalSubtrees S)
    {m : ℕ} (hm : ∀ u ∈ A, u.numBranches < m) :
    ∏ u ∈ A, u.numBranches =
      ∏ r ∈ Icc 2 m, (r - 1) ^ (A.filter (fun u ↦ (leafFinset u).card = r)).card := by
  have hmaps : ∀ u ∈ A, (leafFinset u).card ∈ Icc 2 m := fun u hu ↦ by
    have hu_tree :=
      isLeafLabeledTree_of_mem_subtrees hS (internalSubtrees_subset_subtrees S (hA hu))
    have hu_branch : 1 ≤ u.numBranches := (mem_internalSubtrees_iff.mp (hA hu)).2
    have hu_lt := hm u hu
    rw [mem_Icc, card_leafFinset_eq_numBranches_add_one hu_tree]; omega
  rw [← prod_fiberwise_of_maps_to hmaps]
  refine prod_congr rfl fun r _ ↦ ?_
  have hcongr : ∏ u ∈ A.filter (fun u ↦ (leafFinset u).card = r), u.numBranches =
      ∏ _u ∈ A.filter (fun u ↦ (leafFinset u).card = r), (r - 1) := by
    refine prod_congr rfl fun u hu ↦ ?_
    rcases mem_filter.mp hu with ⟨huA, hcard⟩
    have hu_tree :=
      isLeafLabeledTree_of_mem_subtrees hS (internalSubtrees_subset_subtrees S (hA huA))
    rw [← hcard, card_leafFinset_eq_numBranches_add_one hu_tree, Nat.add_sub_cancel]
  rw [hcongr, prod_const]

theorem prod_numBranches_internalSubtrees_eq_prod_leafCard {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) :
    ∏ u ∈ internalSubtrees S, u.numBranches =
      ∏ r ∈ Icc 2 (S.numBranches + 1), (r - 1) ^ numInternalNodesOfLeafCard S r :=
  prod_numBranches_eq_prod_leafCard hS Subset.rfl fun _ hu ↦
    Nat.lt_succ_of_le (numBranches_le_of_mem_subtrees (internalSubtrees_subset_subtrees S hu))

theorem prod_numBranches_internalSubtrees_eq_prod_leafCard_three {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) :
    ∏ u ∈ internalSubtrees S, u.numBranches =
      ∏ r ∈ Icc 3 (S.numBranches + 1), (r - 1) ^ numInternalNodesOfLeafCard S r := by
  rw [prod_numBranches_internalSubtrees_eq_prod_leafCard hS]
  by_cases hle : 2 ≤ S.numBranches + 1
  · have hIcc : Icc 2 (S.numBranches + 1) = insert 2 (Icc 3 (S.numBranches + 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, prod_insert (by simp)]; simp
  · rw [Icc_eq_empty hle, Icc_eq_empty (by omega)]

theorem prod_numBranches_nonRootInternalSubtrees_eq_prod_leafCard {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) :
    ∏ u ∈ nonRootInternalSubtrees S, u.numBranches =
      ∏ r ∈ Icc 2 S.numBranches, (r - 1) ^ numNonRootInternalNodesOfLeafCard S r :=
  prod_numBranches_eq_prod_leafCard hS (nonRootInternalSubtrees_subset_internalSubtrees S)
    fun u hu ↦ by
      have hu_int := nonRootInternalSubtrees_subset_internalSubtrees S hu
      have hle := numBranches_le_of_mem_subtrees (internalSubtrees_subset_subtrees S hu_int)
      by_contra hge
      have heq := eq_of_mem_subtrees_of_numBranches_ge
        (internalSubtrees_subset_subtrees S hu_int) (by omega)
      rw [nonRootInternalSubtrees_eq_erase] at hu; exact (mem_erase.mp hu).1 heq

/-- Steel's formula in cleared-denominator form with $d_r(S)$ (`numInternalNodesOfLeafCard S r`):
for an $n$-leaf tree `S` ($n = S.\mathrm{numBranches} + 1$),
$h(S) \cdot \prod_{r=3}^n (r - 1)^{d_r(S)} = (n - 1)!$. -/
theorem steel_formula_leafCard_mul {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    numLabeledHistories S *
        ∏ r ∈ Icc 3 (S.numBranches + 1), (r - 1) ^ numInternalNodesOfLeafCard S r =
      S.numBranches.factorial := by
  rw [← prod_numBranches_internalSubtrees_eq_prod_leafCard_three hS,
    steel_formula_internal_mul hS]

/-- Steel's formula in exact division form:
$h(S) = (n - 1)! / \prod_{r=3}^n (r - 1)^{d_r(S)}$. -/
theorem steel_formula_leafCard_div {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    numLabeledHistories S =
      S.numBranches.factorial /
        ∏ r ∈ Icc 3 (S.numBranches + 1), (r - 1) ^ numInternalNodesOfLeafCard S r := by
  rw [← steel_formula_leafCard_mul hS, Nat.mul_div_cancel]
  rw [← prod_numBranches_internalSubtrees_eq_prod_leafCard_three hS]
  exact Finset.prod_pos fun u hu ↦ (mem_internalSubtrees_iff.mp hu).2

/-- Steel's formula written directly in terms of the leaf count $n = |\mathrm{leafFinset}(S)|$:
$h(S) = (n - 1)! / \prod_{r=3}^n (r - 1)^{d_r(S)}$, with nonzero denominator dividing $(n - 1)!$. -/
theorem steel_formula_card_leafFinset_div {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    numLabeledHistories S =
      ((leafFinset S).card - 1).factorial /
        ∏ r ∈ Icc 3 (leafFinset S).card, (r - 1) ^ numInternalNodesOfLeafCard S r := by
  rw [card_leafFinset_eq_numBranches_add_one hS, Nat.add_sub_cancel,
    steel_formula_leafCard_div hS]

/-- Non-root variant of Steel's formula in terms of `numNonRootInternalNodesOfLeafCard`:
$h(S) \cdot \prod_{r=2}^{n-1} (r - 1)^{d'_r(S)} = (n - 2)!$. -/
theorem steel_formula_nonRoot_leafCard_mul {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    numLabeledHistories S *
        ∏ r ∈ Icc 2 S.numBranches, (r - 1) ^ numNonRootInternalNodesOfLeafCard S r =
      (S.numBranches - 1).factorial := by
  rw [← prod_numBranches_nonRootInternalSubtrees_eq_prod_leafCard hS,
    steel_formula_nonRoot_mul hS]

/-- The caterpillar tree $\mathcal{C}_n$ has a unique labeled history: $h(\mathcal{C}_n) = 1$. -/
@[simp] theorem numLabeledHistories_caterpillarTree (n : ℕ) :
    numLabeledHistories (caterpillarTree n) = 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have ht := isLeafLabeledTree_caterpillarTree (m + 2)
      rw [caterpillarTree_add_two] at ht ⊢
      rw [numLabeledHistories_branch ht, ih, numLabeledHistories_leaf,
        BinaryTreeShape.numBranches_leaf, add_zero, Nat.choose_self]

/-- Adjoining $k$ caterpillar branches to a seed tree `S` preserves the number of labeled
histories: $h(S_k) = h(S)$ for all $k \ge 0$. -/
theorem numLabeledHistories_caterpillarLikeFamily {S : BinaryTreeShape ℕ} {baseLabel : ℕ}
    (hS : IsLeafLabeledTree S) (hb : ∀ a ∈ leafFinset S, a < baseLabel) (k : ℕ) :
    numLabeledHistories (caterpillarLikeFamily S baseLabel k) = numLabeledHistories S := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ht := isLeafLabeledTree_caterpillarLikeFamily hS hb (k + 1)
    rw [caterpillarLikeFamily_succ] at ht ⊢
    rw [numLabeledHistories_branch ht, ih, numLabeledHistories_leaf,
      BinaryTreeShape.numBranches_leaf, add_zero, Nat.choose_self]; simp

end Papers.arxiv_2111_10456

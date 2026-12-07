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

public import Papers.arxiv_2111_10456.HasseDiagrams
public import Mathlib.Data.Nat.Choose.Basic

/-!
# List Shuffles, Branching Count Recurrence, and Caterpillar Families

This module formalizes the branching recurrence for root ancestral configuration counts $c(S)$,
caterpillar trees $\mathcal{C}_n$, caterpillar-like families $S_k$, and list shuffle and
duplicate-free enumeration combinatorics for Egor Lappo (Alimpiev) and Noah A. Rosenberg,
*A lattice structure for ancestral configurations arising from the relationship between gene trees
and species trees* (`arXiv:2111.10456v3`), under standard Lean axioms:

1. **List shuffles (`shuffles`)**: interleavings of coalescence sequences across disjoint subtrees.
2. **Branching recurrence for $c(S)$**: `fullCoalescenceIdeals` and
   `numMatchingAncestralConfigs_branch`.
3. **Caterpillar trees $\mathcal{C}_n$ and caterpillar-like families $S_k$**:
   `caterpillarTree`, `numMatchingAncestralConfigs_caterpillarTree`, `caterpillarLikeFamily`,
   `numMatchingAncestralConfigs_caterpillarLikeFamily`, and `nodupListsOfCard`.

## Main declarations

- `Papers.arxiv_2111_10456.shuffles`, `Papers.arxiv_2111_10456.length_shuffles`
- `Papers.arxiv_2111_10456.fullCoalescenceIdeals`,
  `Papers.arxiv_2111_10456.numMatchingAncestralConfigs_branch`
- `Papers.arxiv_2111_10456.caterpillarTree`,
  `Papers.arxiv_2111_10456.numMatchingAncestralConfigs_caterpillarTree`,
  `Papers.arxiv_2111_10456.caterpillarLikeFamily`,
  `Papers.arxiv_2111_10456.numMatchingAncestralConfigs_caterpillarLikeFamily`,
  `Papers.arxiv_2111_10456.nodupListsOfCard`

## Source correspondence

- `main.tex`:
  - Section 5 (`\label{sec:chains}`, lines 254–256) & Section 7 Eq. (3) (`\label{eq:recur_count}`,
    lines 385–388): `fullCoalescenceIdeals`, `numMatchingAncestralConfigs_branch`,
    `caterpillarTree`, `numMatchingAncestralConfigs_caterpillarTree`, `caterpillarLikeFamily`,
    `numMatchingAncestralConfigs_caterpillarLikeFamily`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

/-! ### 1. List Shuffles (Interleavings) -/

section NoDecidableEq

variable {α : Type*}

/-- All interleavings (shuffles) of two lists `L₁` and `L₂`. -/
def shuffles : List (BinaryTreeShape α) → List (BinaryTreeShape α) →
    List (List (BinaryTreeShape α))
  | [], L₂ => [L₂]
  | x :: L₁, [] => [x :: L₁]
  | x :: L₁, y :: L₂ =>
    (shuffles L₁ (y :: L₂)).map (x :: ·) ++ (shuffles (x :: L₁) L₂).map (y :: ·)

@[simp] theorem shuffles_nil_left (L₂ : List (BinaryTreeShape α)) :
    shuffles [] L₂ = [L₂] := by simp [shuffles]

@[simp] theorem shuffles_cons_nil (x : BinaryTreeShape α) (L₁ : List (BinaryTreeShape α)) :
    shuffles (x :: L₁) [] = [x :: L₁] := by simp [shuffles]

@[simp] theorem shuffles_cons_cons (x y : BinaryTreeShape α)
    (L₁ L₂ : List (BinaryTreeShape α)) :
    shuffles (x :: L₁) (y :: L₂) =
      (shuffles L₁ (y :: L₂)).map (x :: ·) ++ (shuffles (x :: L₁) L₂).map (y :: ·) := by
  simp [shuffles]

theorem length_shuffles (L₁ L₂ : List (BinaryTreeShape α)) :
    (shuffles L₁ L₂).length = (L₁.length + L₂.length).choose L₁.length := by
  induction L₁ generalizing L₂ with
  | nil => simp
  | cons x xs ih₁ =>
    induction L₂ with
    | nil => simp
    | cons y ys ih₂ =>
      simp only [shuffles_cons_cons, List.length_append, List.length_map, ih₁ (y :: ys), ih₂,
        List.length_cons]
      rw [show xs.length + (ys.length + 1) = xs.length + ys.length + 1 by omega,
        show xs.length + 1 + ys.length = xs.length + ys.length + 1 by omega,
        show xs.length + 1 + (ys.length + 1) = xs.length + ys.length + 1 + 1 by omega,
        ← Nat.choose_succ_succ]

theorem mem_shuffles_iff_filter (p : BinaryTreeShape α → Bool)
    {L₁ L₂ : List (BinaryTreeShape α)}
    (h₁ : ∀ x ∈ L₁, p x = true) (h₂ : ∀ y ∈ L₂, p y = false) (L : List (BinaryTreeShape α)) :
    L ∈ shuffles L₁ L₂ ↔ L.filter p = L₁ ∧ L.filter (fun z ↦ !p z) = L₂ := by
  induction L₁ generalizing L₂ L with
  | nil =>
    simp only [shuffles_nil_left, List.mem_singleton]
    refine ⟨fun h ↦ by
      subst h
      exact ⟨List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [h₂ y hy],
        List.filter_eq_self.mpr fun y hy ↦ by simp [h₂ y hy]⟩, fun ⟨hf₁, hf₂⟩ ↦ ?_⟩
    rw [← hf₂]; symm; rw [List.filter_eq_self]
    intro z hz; by_contra hnot
    have hpz : p z = true := by cases p z <;> simp_all
    exact List.not_mem_nil (hf₁ ▸ List.mem_filter.mpr ⟨hz, hpz⟩)
  | cons x xs ih₁ =>
    induction L₂ generalizing L with
    | nil =>
      simp only [shuffles_cons_nil, List.mem_singleton]
      refine ⟨fun h ↦ by
        subst h
        exact ⟨List.filter_eq_self.mpr fun z hz ↦ h₁ z hz,
          List.filter_eq_nil_iff.mpr fun z hz ↦ by simp [h₁ z hz]⟩, fun ⟨hf₁, hf₂⟩ ↦ ?_⟩
      rw [← hf₁]; symm; rw [List.filter_eq_self]
      intro z hz; by_contra hnot
      have hpz : p z = false := by cases p z <;> simp_all
      exact List.not_mem_nil (hf₂ ▸ List.mem_filter.mpr ⟨hz, by simp [hpz]⟩)
    | cons y ys ih₂ =>
      have hpx : p x = true := h₁ x List.mem_cons_self
      have hxs : ∀ z ∈ xs, p z = true := fun z hz ↦ h₁ z (List.mem_cons_of_mem x hz)
      have hpy : p y = false := h₂ y List.mem_cons_self
      have hys : ∀ z ∈ ys, p y = false → p z = false := fun z hz _ ↦
        h₂ z (List.mem_cons_of_mem y hz)
      have hys' : ∀ z ∈ ys, p z = false := fun z hz ↦ hys z hz hpy
      simp only [shuffles_cons_cons, List.mem_append, List.mem_map]
      cases L with
      | nil => simp
      | cons z zs =>
        simp only [List.cons.injEq, exists_eq_right_right]
        cases hpz : p z
        · have hzx : z ≠ x := fun heq ↦ by rw [heq, hpx] at hpz; cases hpz
          simp only [List.filter_cons, hpz, Bool.not_false, ↓reduceIte, List.cons.injEq,
            ih₂ hys' zs]; tauto
        · have hzy : z ≠ y := fun heq ↦ by rw [heq, hpy] at hpz; cases hpz
          simp only [List.filter_cons, hpz, Bool.not_true, ↓reduceIte, List.cons.injEq,
            ih₁ hxs h₂ zs]; tauto

theorem nodup_shuffles (p : BinaryTreeShape α → Bool)
    {L₁ L₂ : List (BinaryTreeShape α)}
    (h₁ : ∀ x ∈ L₁, p x = true) (h₂ : ∀ y ∈ L₂, p y = false) : (shuffles L₁ L₂).Nodup := by
  induction L₁ generalizing L₂ with
  | nil => simp
  | cons x xs ih₁ =>
    induction L₂ with
    | nil => simp
    | cons y ys ih₂ =>
      have hpx : p x = true := h₁ x List.mem_cons_self
      have hxs : ∀ z ∈ xs, p z = true := fun z hz ↦ h₁ z (List.mem_cons_of_mem x hz)
      have hpy : p y = false := h₂ y List.mem_cons_self
      have hys : ∀ z ∈ ys, p z = false := fun z hz ↦ h₂ z (List.mem_cons_of_mem y hz)
      simp only [shuffles_cons_cons]
      refine List.Nodup.append ((ih₁ hxs h₂).map (fun _ _ h ↦ List.cons.inj h |>.2))
        ((ih₂ hys).map (fun _ _ h ↦ List.cons.inj h |>.2)) ?_
      intro L hL₁ hL₂
      rcases List.mem_map.mp hL₁ with ⟨_, _, rfl⟩; rcases List.mem_map.mp hL₂ with ⟨_, _, heq⟩
      injection heq with hxy; rw [← hxy, hpy] at hpx; cases hpx

theorem perm_append_of_mem_shuffles {L₁ L₂ L : List (BinaryTreeShape α)}
    (h : L ∈ shuffles L₁ L₂) : L.Perm (L₁ ++ L₂) := by
  induction L₁ generalizing L₂ L with
  | nil => simp only [shuffles_nil_left, List.mem_singleton] at h; subst h; exact List.Perm.refl _
  | cons x xs ih₁ =>
    induction L₂ generalizing L with
    | nil => simp only [shuffles_cons_nil, List.mem_singleton] at h; subst h; simp
    | cons y ys ih₂ =>
      simp only [shuffles_cons_cons, List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | ⟨zs, hzs, rfl⟩
      · exact (ih₁ hzs).cons x
      · exact ((ih₂ hzs).cons y).trans
          (List.Perm.swap x y _ |>.trans (List.perm_middle.symm.cons x))

theorem pairwise_of_mem_shuffles {R : BinaryTreeShape α → BinaryTreeShape α → Prop}
    {L₁ L₂ L : List (BinaryTreeShape α)}
    (hpw₁ : L₁.Pairwise R) (hpw₂ : L₂.Pairwise R)
    (hcross : ∀ x ∈ L₁, ∀ y ∈ L₂, R x y ∧ R y x) (h : L ∈ shuffles L₁ L₂) : L.Pairwise R := by
  induction L₁ generalizing L₂ L with
  | nil => simp only [shuffles_nil_left, List.mem_singleton] at h; rwa [h]
  | cons x xs ih₁ =>
    induction L₂ generalizing L with
    | nil => simp only [shuffles_cons_nil, List.mem_singleton] at h; rwa [h]
    | cons y ys ih₂ =>
      rcases List.pairwise_cons.mp hpw₁ with ⟨hx_xs, hpw_xs⟩
      rcases List.pairwise_cons.mp hpw₂ with ⟨hy_ys, hpw_ys⟩
      simp only [shuffles_cons_cons, List.mem_append, List.mem_map] at h
      rcases h with ⟨zs, hzs, rfl⟩ | ⟨zs, hzs, rfl⟩
      · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih₁ hpw_xs hpw₂
          (fun a ha b hb ↦ hcross a (List.mem_cons_of_mem x ha) b hb) hzs⟩
        rcases List.mem_append.mp ((perm_append_of_mem_shuffles hzs).mem_iff.mp hz) with h1 | h2
        exacts [hx_xs z h1, (hcross x List.mem_cons_self z h2).1]
      · refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih₂ hpw_ys
          (fun a ha b hb ↦ hcross a ha b (List.mem_cons_of_mem y hb)) hzs⟩
        rcases List.mem_append.mp ((perm_append_of_mem_shuffles hzs).mem_iff.mp hz) with h1 | h2
        exacts [(hcross z h1 y List.mem_cons_self).2, hy_ys z h2]

end NoDecidableEq

variable {α : Type*} [DecidableEq α]

/-! ### 2. Branching Recurrence for $c(S)$, Caterpillars $\mathcal{C}_n$, and Families $S_k$ -/

/-- Downward-closed subsets of `internalSubtrees t` (allowing the root `t` to be included). -/
def fullCoalescenceIdeals (t : BinaryTreeShape α) : Finset (Finset (BinaryTreeShape α)) :=
  (internalSubtrees t).powerset.filter (fun I ↦ ∀ u ∈ I, internalSubtrees u ⊆ I)

lemma fullCoalescenceIdeals_def (t : BinaryTreeShape α) :
    fullCoalescenceIdeals t =
      (internalSubtrees t).powerset.filter (fun I ↦ ∀ u ∈ I, internalSubtrees u ⊆ I) := rfl

@[simp] theorem mem_fullCoalescenceIdeals_iff {t : BinaryTreeShape α}
    {I : Finset (BinaryTreeShape α)} :
    I ∈ fullCoalescenceIdeals t ↔
      I ⊆ internalSubtrees t ∧ ∀ u ∈ I, internalSubtrees u ⊆ I := by
  simp [fullCoalescenceIdeals]

theorem card_fullCoalescenceIdeals {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t) :
    (fullCoalescenceIdeals t).card = numMatchingAncestralConfigs t + 1 := by
  cases t with
  | leaf a =>
    rw [numMatchingAncestralConfigs_leaf]
    have heq : fullCoalescenceIdeals (.leaf a) = {∅} := by
      ext I
      simp only [mem_fullCoalescenceIdeals_iff, internalSubtrees_leaf, subset_empty, mem_singleton]
      exact ⟨fun h ↦ h.1, fun h ↦ by subst h; simp⟩
    simp [heq]
  | branch l r =>
    rw [numMatchingAncestralConfigs_eq_card_coalescenceIdeals ht (isBranch_branch l r)]
    have hnot_mem : internalSubtrees (.branch l r) ∉ coalescenceIdeals (.branch l r) := by
      rw [mem_coalescenceIdeals_iff, isCoalescenceIdeal_iff]; rintro ⟨hsub, _⟩
      have := hsub (by simp : .branch l r ∈ internalSubtrees (.branch l r))
      rw [nonRootInternalSubtrees_eq_erase] at this; exact (mem_erase.mp this).1 rfl
    have heq : fullCoalescenceIdeals (.branch l r) =
        insert (internalSubtrees (.branch l r)) (coalescenceIdeals (.branch l r)) := by
      ext I
      simp only [mem_fullCoalescenceIdeals_iff, mem_insert, mem_coalescenceIdeals_iff,
        isCoalescenceIdeal_iff]
      refine ⟨fun ⟨hsub, hdown⟩ ↦ ?_, ?_⟩
      · by_cases hroot : .branch l r ∈ I
        · exact Or.inl (Subset.antisymm hsub (hdown _ hroot))
        · refine Or.inr ⟨fun u hu ↦ ?_, hdown⟩
          rw [nonRootInternalSubtrees_eq_erase, mem_erase]
          exact ⟨fun heq ↦ hroot (heq ▸ hu), hsub hu⟩
      · rintro (rfl | ⟨hsub, hdown⟩)
        · exact ⟨Subset.rfl, fun _ hu ↦ internalSubtrees_subset_of_mem_internalSubtrees hu⟩
        · exact ⟨hsub.trans (nonRootInternalSubtrees_subset_internalSubtrees _), hdown⟩
    rw [heq, card_insert_of_notMem hnot_mem]

/-- Branching recurrence for the number of root ancestral configurations $c(S)$: for any
uniquely leaf-labeled tree `.branch l r`, $c(\mathrm{branch}\ l\ r) = (c(l) + 1)(c(r) + 1)$. -/
theorem numMatchingAncestralConfigs_branch {l r : BinaryTreeShape α}
    (ht : IsLeafLabeledTree (.branch l r)) :
    numMatchingAncestralConfigs (.branch l r) =
      (numMatchingAncestralConfigs l + 1) * (numMatchingAncestralConfigs r + 1) := by
  rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, hdisj⟩
  have hdisj_int : Disjoint (internalSubtrees l) (internalSubtrees r) :=
    disjoint_internalSubtrees_of_disjoint_leafFinset hdisj
  rw [numMatchingAncestralConfigs_eq_card_coalescenceIdeals ht (isBranch_branch l r),
    ← card_fullCoalescenceIdeals hl, ← card_fullCoalescenceIdeals hr, ← card_product]
  symm
  refine card_bij (fun P _ ↦ P.1 ∪ P.2) ?_ ?_ ?_
  · rintro ⟨I₁, I₂⟩ hP
    rcases mem_product.mp hP with ⟨hI₁, hI₂⟩
    rcases mem_fullCoalescenceIdeals_iff.mp hI₁ with ⟨hsub₁, hdown₁⟩
    rcases mem_fullCoalescenceIdeals_iff.mp hI₂ with ⟨hsub₂, hdown₂⟩
    rw [mem_coalescenceIdeals_iff, isCoalescenceIdeal_iff, nonRootInternalSubtrees_branch]
    refine ⟨union_subset_union hsub₁ hsub₂, fun u hu ↦ ?_⟩
    rcases mem_union.mp hu with hu₁ | hu₂
    · exact (hdown₁ u hu₁).trans subset_union_left
    · exact (hdown₂ u hu₂).trans subset_union_right
  · rintro ⟨I₁, I₂⟩ hP ⟨J₁, J₂⟩ hQ heq
    rcases mem_product.mp hP with ⟨hI₁, hI₂⟩; rcases mem_product.mp hQ with ⟨hJ₁, hJ₂⟩
    have hsubI₁ := (mem_fullCoalescenceIdeals_iff.mp hI₁).1
    have hsubI₂ := (mem_fullCoalescenceIdeals_iff.mp hI₂).1
    have hsubJ₁ := (mem_fullCoalescenceIdeals_iff.mp hJ₁).1
    have hsubJ₂ := (mem_fullCoalescenceIdeals_iff.mp hJ₂).1
    have h1 : (I₁ ∪ I₂) ∩ internalSubtrees l = (J₁ ∪ J₂) ∩ internalSubtrees l := by rw [heq]
    have h2 : (I₁ ∪ I₂) ∩ internalSubtrees r = (J₁ ∪ J₂) ∩ internalSubtrees r := by rw [heq]
    have hdI₂ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj_int.symm.mono hsubI₂ Subset.rfl)
    have hdJ₂ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj_int.symm.mono hsubJ₂ Subset.rfl)
    have hdI₁ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj_int.mono hsubI₁ Subset.rfl)
    have hdJ₁ := Finset.disjoint_iff_inter_eq_empty.mp (hdisj_int.mono hsubJ₁ Subset.rfl)
    rw [union_inter_distrib_right, inter_eq_left.mpr hsubI₁, hdI₂, union_empty,
      union_inter_distrib_right, inter_eq_left.mpr hsubJ₁, hdJ₂, union_empty] at h1
    rw [union_inter_distrib_right, inter_eq_left.mpr hsubI₂, hdI₁, empty_union,
      union_inter_distrib_right, inter_eq_left.mpr hsubJ₂, hdJ₁, empty_union] at h2
    exact Prod.ext h1 h2
  · intro I hI
    rcases mem_coalescenceIdeals_iff.mp hI with ⟨hsub, hdown⟩
    rw [nonRootInternalSubtrees_branch] at hsub
    refine ⟨(I ∩ internalSubtrees l, I ∩ internalSubtrees r), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_fullCoalescenceIdeals_iff]
      exact ⟨inter_subset_right, fun u hu ↦ subset_inter (hdown u (mem_inter.mp hu).1)
        (internalSubtrees_subset_of_mem_internalSubtrees (mem_inter.mp hu).2)⟩
    · rw [mem_fullCoalescenceIdeals_iff]
      exact ⟨inter_subset_right, fun u hu ↦ subset_inter (hdown u (mem_inter.mp hu).1)
        (internalSubtrees_subset_of_mem_internalSubtrees (mem_inter.mp hu).2)⟩
    · dsimp only; rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]

/-- The caterpillar tree $\mathcal{C}_n$ on $n$ leaves labeled $0, \dots, n - 1$ (with
$\mathcal{C}_0 = \mathcal{C}_1 = \mathrm{leaf}\ 0$ and
$\mathcal{C}_{n+1} = \mathrm{branch}\ \mathcal{C}_n\ (\mathrm{leaf}\ n)$ for $n \ge 1$). -/
def caterpillarTree : ℕ → BinaryTreeShape ℕ
  | 0 => .leaf 0
  | 1 => .leaf 0
  | n + 2 => .branch (caterpillarTree (n + 1)) (.leaf (n + 1))

@[simp] theorem caterpillarTree_zero : caterpillarTree 0 = .leaf 0 := rfl
@[simp] theorem caterpillarTree_one : caterpillarTree 1 = .leaf 0 := rfl
@[simp] theorem caterpillarTree_add_two (n : ℕ) :
    caterpillarTree (n + 2) = .branch (caterpillarTree (n + 1)) (.leaf (n + 1)) := rfl

theorem leafFinset_caterpillarTree {n : ℕ} (hn : 1 ≤ n) :
    leafFinset (caterpillarTree n) = range n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m =>
      rw [caterpillarTree_add_two, leafFinset_branch, ih (by omega), leafFinset_leaf,
        Finset.range_add_one (n := m + 1), insert_eq, union_comm]

theorem isLeafLabeledTree_caterpillarTree (n : ℕ) :
    IsLeafLabeledTree (caterpillarTree n) := by
  induction n with
  | zero => exact isLeafLabeledTree_leaf 0
  | succ k ih =>
    cases k with
    | zero => exact isLeafLabeledTree_leaf 0
    | succ m =>
      rw [caterpillarTree_add_two, isLeafLabeledTree_branch]
      refine ⟨ih, isLeafLabeledTree_leaf _, ?_⟩
      rw [leafFinset_caterpillarTree (by omega), leafFinset_leaf, disjoint_singleton_right,
        mem_range]; omega

@[simp] theorem numBranches_caterpillarTree (n : ℕ) :
    (caterpillarTree n).numBranches = n - 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ m => rw [caterpillarTree_add_two, BinaryTreeShape.numBranches_branch, ih]; simp

/-- The caterpillar tree $\mathcal{C}_n$ has $c(\mathcal{C}_n) = n - 1$ root ancestral
configurations. -/
@[simp] theorem numMatchingAncestralConfigs_caterpillarTree (n : ℕ) :
    numMatchingAncestralConfigs (caterpillarTree n) = n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have ht := isLeafLabeledTree_caterpillarTree (m + 2)
      rw [caterpillarTree_add_two] at ht ⊢
      rw [numMatchingAncestralConfigs_branch ht, ih, numMatchingAncestralConfigs_leaf]; omega

/-- The caterpillar-like family $S_k$ formed from a seed tree `S` by successively adjoining $k$
single-leaf caterpillar branches with labels `baseLabel, baseLabel + 1, ...` above the root of
`S`. -/
def caterpillarLikeFamily (S : BinaryTreeShape ℕ) (baseLabel : ℕ) : ℕ → BinaryTreeShape ℕ
  | 0 => S
  | k + 1 => .branch (caterpillarLikeFamily S baseLabel k) (.leaf (baseLabel + k))

@[simp] theorem caterpillarLikeFamily_zero (S : BinaryTreeShape ℕ) (baseLabel : ℕ) :
    caterpillarLikeFamily S baseLabel 0 = S := rfl

@[simp] theorem caterpillarLikeFamily_succ (S : BinaryTreeShape ℕ) (baseLabel k : ℕ) :
    caterpillarLikeFamily S baseLabel (k + 1) =
      .branch (caterpillarLikeFamily S baseLabel k) (.leaf (baseLabel + k)) := rfl

theorem leafFinset_caterpillarLikeFamily_lt {S : BinaryTreeShape ℕ} {baseLabel : ℕ}
    (hb : ∀ a ∈ leafFinset S, a < baseLabel) (k : ℕ) :
    ∀ a ∈ leafFinset (caterpillarLikeFamily S baseLabel k), a < baseLabel + k := by
  induction k with
  | zero => simpa using hb
  | succ k ih =>
    intro a ha
    simp only [caterpillarLikeFamily_succ, leafFinset_branch, leafFinset_leaf, mem_union,
      mem_singleton] at ha
    rcases ha with hk | rfl
    · have := ih a hk; omega
    · omega

theorem isLeafLabeledTree_caterpillarLikeFamily {S : BinaryTreeShape ℕ} {baseLabel : ℕ}
    (hS : IsLeafLabeledTree S) (hb : ∀ a ∈ leafFinset S, a < baseLabel) (k : ℕ) :
    IsLeafLabeledTree (caterpillarLikeFamily S baseLabel k) := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rw [caterpillarLikeFamily_succ, isLeafLabeledTree_branch]
    refine ⟨ih, isLeafLabeledTree_leaf _, disjoint_singleton_right.mpr ?_⟩
    intro hmem; have := leafFinset_caterpillarLikeFamily_lt hb k (baseLabel + k) hmem; omega

/-- Adjoining $k$ caterpillar branches to a seed tree `S` increases the number of root ancestral
configurations by $k$: $c(S_k) = c(S) + k$. -/
theorem numMatchingAncestralConfigs_caterpillarLikeFamily {S : BinaryTreeShape ℕ} {baseLabel : ℕ}
    (hS : IsLeafLabeledTree S) (hb : ∀ a ∈ leafFinset S, a < baseLabel) (k : ℕ) :
    numMatchingAncestralConfigs (caterpillarLikeFamily S baseLabel k) =
      numMatchingAncestralConfigs S + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := isLeafLabeledTree_caterpillarLikeFamily hS hb (k + 1)
    rw [caterpillarLikeFamily_succ] at ht ⊢
    rw [numMatchingAncestralConfigs_branch ht, ih, numMatchingAncestralConfigs_leaf]; omega

/-- All duplicate-free lists of length `k` drawn from a finite set `A`. -/
def nodupListsOfCard (A : Finset (BinaryTreeShape α)) :
    ℕ → Finset (List (BinaryTreeShape α))
  | 0 => {[]}
  | k + 1 => A.biUnion fun u ↦ (nodupListsOfCard (A.erase u) k).image (u :: ·)

@[simp] theorem nodupListsOfCard_zero (A : Finset (BinaryTreeShape α)) :
    nodupListsOfCard A 0 = {[]} := rfl

@[simp] theorem nodupListsOfCard_succ (A : Finset (BinaryTreeShape α)) (k : ℕ) :
    nodupListsOfCard A (k + 1) =
      A.biUnion fun u ↦ (nodupListsOfCard (A.erase u) k).image (u :: ·) := rfl

theorem mem_nodupListsOfCard_iff {A : Finset (BinaryTreeShape α)} {k : ℕ}
    {L : List (BinaryTreeShape α)} :
    L ∈ nodupListsOfCard A k ↔ L.Nodup ∧ L.length = k ∧ L.toFinset ⊆ A := by
  induction k generalizing A L with
  | zero =>
    simp only [nodupListsOfCard_zero, mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ by subst h; simp, fun h ↦ h.2.1⟩
  | succ k ih =>
    simp only [nodupListsOfCard_succ, mem_biUnion, mem_image]
    cases L with
    | nil => simp
    | cons u us =>
      simp only [List.cons.injEq, exists_eq_right_right, ih, List.nodup_cons, List.length_cons,
        Nat.add_right_cancel_iff, List.toFinset_cons, insert_subset_iff]
      refine ⟨fun ⟨huA, hnd, hlen, hsub⟩ ↦
        ⟨⟨fun hm ↦ notMem_erase u A (hsub (List.mem_toFinset.mpr hm)), hnd⟩,
          hlen, huA, hsub.trans (erase_subset u A)⟩,
        fun ⟨⟨hu_not, hnd⟩, hlen, huA, hsub⟩ ↦
          ⟨huA, hnd, hlen, fun x hx ↦ mem_erase.mpr
            ⟨fun h ↦ hu_not (h ▸ List.mem_toFinset.mp hx), hsub hx⟩⟩⟩

theorem mem_nodupListsOfCard_self_iff {A : Finset (BinaryTreeShape α)}
    {L : List (BinaryTreeShape α)} :
    L ∈ nodupListsOfCard A A.card ↔ L.Nodup ∧ L.toFinset = A := by
  rw [mem_nodupListsOfCard_iff]
  refine ⟨fun ⟨hnd, hlen, hsub⟩ ↦ ⟨hnd, eq_of_subset_of_card_le hsub ?_⟩,
    fun ⟨hnd, hfin⟩ ↦ ⟨hnd, ?_, hfin.le⟩⟩
  · rw [List.toFinset_card_of_nodup hnd, hlen]
  · rw [← hfin, List.toFinset_card_of_nodup hnd]

end Papers.arxiv_2111_10456

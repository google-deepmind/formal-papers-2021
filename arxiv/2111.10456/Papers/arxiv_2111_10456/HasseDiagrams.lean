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

public import Papers.arxiv_2111_10456.Basic
public import Mathlib.Order.Cover
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Hasse Diagrams, Covering Relations, Grading, and Subtree Embeddings

This module formalizes Section 4 and Proposition 2 from Section 5 of Egor Lappo (Alimpiev) and
Noah A. Rosenberg, *A lattice structure for ancestral configurations arising from the relationship
between gene trees and species trees* (`arXiv:2111.10456v3`), under standard Lean axioms:

1. **Hasse diagrams and covering relations**: `hasseDigraph`,
   `treeDigraph`, `covBy_iff_coalescesStep`, and `covBy_iff_coalescencesOfConfig_insert`.
2. **Lineage-count grading and natural subtree inclusion**:
   `configsOfCard`, `numConfigsOfCard`, `sum_numConfigsOfCard`, `subtreeConfigEmbed`,
   `subtreeRootConfigOrderEmbedding`, `subtreeRootConfigOrderEmbedding_covBy_iff`, and
   `subtreeDigraphEmbedding`.
3. **Maximal chains and directed Hasse paths**: `MaximalChain`,
   `MaximalDigraphPath`, `maximalChainEquivDigraphPath`, and
   `natCard_maximalChain_eq_natCard_maximalDigraphPath`.

## Main declarations

- `Papers.arxiv_2111_10456.hasseDigraph`, `Papers.arxiv_2111_10456.treeDigraph`,
  `Papers.arxiv_2111_10456.covBy_iff_coalescesStep`,
  `Papers.arxiv_2111_10456.covBy_iff_coalescencesOfConfig_insert`
- `Papers.arxiv_2111_10456.configsOfCard`, `Papers.arxiv_2111_10456.numConfigsOfCard`,
  `Papers.arxiv_2111_10456.sum_numConfigsOfCard`,
  `Papers.arxiv_2111_10456.subtreeConfigEmbed`,
  `Papers.arxiv_2111_10456.subtreeRootConfigOrderEmbedding`,
  `Papers.arxiv_2111_10456.subtreeRootConfigOrderEmbedding_covBy_iff`,
  `Papers.arxiv_2111_10456.subtreeDigraphEmbedding`
- `Papers.arxiv_2111_10456.MaximalChain`, `Papers.arxiv_2111_10456.MaximalDigraphPath`,
  `Papers.arxiv_2111_10456.maximalChainEquivDigraphPath`,
  `Papers.arxiv_2111_10456.natCard_maximalChain_eq_natCard_maximalDigraphPath`

## Source correspondence

- `main.tex`:
  - Section 4 (`\label{sec:diagrams}`, lines 172–185): `hasseDigraph`, `treeDigraph`,
    `covBy_iff_coalescesStep`, `covBy_iff_coalescencesOfConfig_insert`, `configsOfCard`,
    `numConfigsOfCard`, `sum_numConfigsOfCard`, `subtreeConfigEmbed`,
    `subtreeRootConfigOrderEmbedding`, `subtreeRootConfigOrderEmbedding_covBy_iff`,
    `subtreeDigraphEmbedding`.
  - Section 5, Proposition 2 (`\label{prop:equivalence}`, lines 224–231): `MaximalChain`,
    `MaximalDigraphPath`, `maximalChainEquivDigraphPath`,
    `natCard_maximalChain_eq_natCard_maximalDigraphPath`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

/-! ### 1. Hasse Digraphs and Covering Relations -/

section NoDecidableEq

/-- The Hasse digraph $D(L)$ of a preorder `L`, with an arc from `x` to `y` if and only if `y`
covers `x` (`x ⋖ y`). -/
def hasseDigraph (L : Type*) [Preorder L] : Digraph L where Adj x y := x ⋖ y

lemma hasseDigraph_def (L : Type*) [Preorder L] : hasseDigraph L = ⟨(· ⋖ ·)⟩ := rfl

@[simp, grind =] theorem hasseDigraph_adj {L : Type*} [Preorder L] (x y : L) :
    (hasseDigraph L).Adj x y ↔ x ⋖ y := .rfl

theorem isLoopless_hasseDigraph (L : Type*) [Preorder L] : (hasseDigraph L).IsLoopless :=
  fun _ h ↦ h.ne rfl

theorem isOriented_hasseDigraph (L : Type*) [Preorder L] : (hasseDigraph L).IsOriented :=
  fun _ _ h₁ h₂ ↦ not_lt_of_gt h₁.lt h₂.lt

end NoDecidableEq

variable {α : Type*} [DecidableEq α]

/-- The Hasse digraph $D(S) = D(C(S))$ associated with the poset of root ancestral configurations
`RootConfig S` of a species tree `S`. -/
def treeDigraph (S : BinaryTreeShape α) : Digraph (RootConfig S) := hasseDigraph (RootConfig S)

lemma treeDigraph_def (S : BinaryTreeShape α) :
    treeDigraph S = hasseDigraph (RootConfig S) := rfl

@[simp, grind =] theorem treeDigraph_adj {S : BinaryTreeShape α} (x y : RootConfig S) :
    (treeDigraph S).Adj x y ↔ x ⋖ y := .rfl

theorem card_rootConfig_add_card_coalescencesOfConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (x : RootConfig S) :
    x.val.card + (coalescencesOfConfig x.val).card = S.numBranches + 1 := by
  have h := card_configOfCoalescences_of_isCoalescenceIdeal hS
    (isCoalescenceIdeal_coalescencesOfConfig hS x)
  rwa [configOfCoalescences_coalescencesOfConfig hS x] at h

theorem coalescencesOfConfig_injective {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    {x y : RootConfig S} (h : coalescencesOfConfig x.val = coalescencesOfConfig y.val) : x = y := by
  ext1
  rw [← configOfCoalescences_coalescencesOfConfig hS x,
    ← configOfCoalescences_coalescencesOfConfig hS y, h]

theorem rootConfig_lt_iff_coalescencesOfConfig_ssubset {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (x y : RootConfig S) :
    x < y ↔ coalescencesOfConfig x.val ⊂ coalescencesOfConfig y.val := by
  rw [lt_iff_le_and_ne, ssubset_iff_subset_ne, rootConfig_le_iff_coalescencesOfConfig_subset hS]
  refine and_congr_right fun _ ↦ not_congr ⟨fun hxy ↦ hxy ▸ rfl, coalescencesOfConfig_injective hS⟩

theorem coalescesStep_rootConfig_iff_coalescencesOfConfig_insert {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (x y : RootConfig S) :
    CoalescesStep S x.val y.val ↔
      ∃ u ∈ nonRootInternalSubtrees S,
        u ∉ coalescencesOfConfig x.val ∧
        coalescencesOfConfig y.val = insert u (coalescencesOfConfig x.val) := by
  have hx := isCoalescenceIdeal_coalescencesOfConfig hS x
  have hy := isCoalescenceIdeal_coalescencesOfConfig hS y
  constructor
  · intro hstep
    rw [← configOfCoalescences_coalescencesOfConfig hS x] at hstep
    rcases (coalescesStep_configOfCoalescences_iff hS hx).mp hstep with
      ⟨l, r, hmem, hnot, hl, hr, hy_eq⟩
    have hI' := (coalescesStep_configOfCoalescences_insert hS hx hmem hnot hl hr).1
    exact ⟨.branch l r, hmem, hnot, by rw [hy_eq, coalescencesOfConfig_configOfCoalescences hI']⟩
  · rintro ⟨u, hu_mem, hu_not, hy_eq⟩
    rcases isBranch_iff_exists_branch.mp
      ((mem_internalSubtrees_iff.mp (nonRootInternalSubtrees_subset_internalSubtrees S hu_mem)).2)
      with ⟨l, r, rfl⟩
    have hbr_sub : internalSubtrees (.branch l r) ⊆
        insert (.branch l r) (coalescencesOfConfig x.val) := by
      rw [← hy_eq]; exact hy.2 (.branch l r) (by rw [hy_eq]; exact mem_insert_self _ _)
    have hl : internalSubtrees l ⊆ coalescencesOfConfig x.val := fun w hw ↦
      (mem_insert.mp (hbr_sub (mem_insert_of_mem (mem_union_left _ hw)))).resolve_left
        (fun h ↦ not_branch_mem_subtrees_left l r (h ▸ internalSubtrees_subset_subtrees l hw))
    have hr : internalSubtrees r ⊆ coalescencesOfConfig x.val := fun w hw ↦
      (mem_insert.mp (hbr_sub (mem_insert_of_mem (mem_union_right _ hw)))).resolve_left
        (fun h ↦ not_branch_mem_subtrees_right l r (h ▸ internalSubtrees_subset_subtrees r hw))
    have hstep := (coalescesStep_configOfCoalescences_insert hS hx hu_mem hu_not hl hr).2
    rwa [configOfCoalescences_coalescencesOfConfig hS x, ← hy_eq,
      configOfCoalescences_coalescencesOfConfig hS y] at hstep

/-- In `RootConfig S` for a uniquely leaf-labeled tree `S`, `y` covers `x` (`x ⋖ y`) if and only if
`y` is obtained from `x` by a single coalescence step `CoalescesStep S x.val y.val`. -/
theorem covBy_iff_coalescesStep {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (x y : RootConfig S) : x ⋖ y ↔ CoalescesStep S x.val y.val := by
  constructor
  · intro hcov
    have hB : IsBranch S := ((mem_matchingAncestralConfigs_iff hS).mp x.property).1
    rcases Relation.ReflTransGen.cases_head hcov.le with heq | ⟨w, hstep, hwy⟩
    · exact (hcov.ne (RootConfig.ext heq)).elim
    · have hw_mem : w ∈ matchingAncestralConfigs S := by
        have hx := isCoalescenceIdeal_coalescencesOfConfig hS x
        have hstep' := hstep
        rw [← configOfCoalescences_coalescencesOfConfig hS x] at hstep'
        rcases (coalescesStep_configOfCoalescences_iff hS hx).mp hstep' with
          ⟨l, r, hmem, hnot, hl, hr, rfl⟩
        exact (mem_matchingAncestralConfigs_iff hS).mpr
          ⟨hB, _, (coalescesStep_configOfCoalescences_insert hS hx hmem hnot hl hr).1, rfl⟩
      let z : RootConfig S := ⟨w, hw_mem⟩
      have hxz : x < z := lt_of_le_of_ne (Relation.ReflTransGen.single hstep) (fun h ↦ by
        have hcard := hstep.card_add_one
        rw [← congrArg (fun c : RootConfig S ↦ c.val.card) h] at hcard; omega)
      have hzy : z = y := (le_iff_lt_or_eq.mp hwy).resolve_left (hcov.2 hxz)
      exact congrArg RootConfig.val hzy ▸ hstep
  · intro hstep
    have hcard := hstep.card_add_one
    have hlt : x < y := lt_of_le_of_ne (Relation.ReflTransGen.single hstep)
      (fun heq ↦ by rw [heq] at hcard; omega)
    refine ⟨hlt, fun z hxz hzy ↦ ?_⟩
    rcases (coalescesStep_rootConfig_iff_coalescencesOfConfig_insert hS x y).mp hstep with
      ⟨u, _, hu_not, hy_eq⟩
    have h1 := card_lt_card ((rootConfig_lt_iff_coalescencesOfConfig_ssubset hS x z).mp hxz)
    have h2 := card_lt_card ((rootConfig_lt_iff_coalescencesOfConfig_ssubset hS z y).mp hzy)
    rw [hy_eq, card_insert_of_notMem hu_not] at h2; omega

/-- In `RootConfig S` for a uniquely leaf-labeled tree `S`, `y` covers `x` (`x ⋖ y`) if and only if
the coalescence ideal of `y` is obtained by inserting a single new coalescence node
`u ∈ nonRootInternalSubtrees S` into the coalescence ideal of `x`. -/
theorem covBy_iff_coalescencesOfConfig_insert {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (x y : RootConfig S) :
    x ⋖ y ↔
      ∃ u ∈ nonRootInternalSubtrees S,
        u ∉ coalescencesOfConfig x.val ∧
        coalescencesOfConfig y.val = insert u (coalescencesOfConfig x.val) :=
  (covBy_iff_coalescesStep hS x y).trans
    (coalescesStep_rootConfig_iff_coalescencesOfConfig_insert hS x y)

theorem card_coalescencesOfConfig_of_covBy {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    {x y : RootConfig S} (h : x ⋖ y) :
    (coalescencesOfConfig y.val).card = (coalescencesOfConfig x.val).card + 1 := by
  rcases (covBy_iff_coalescencesOfConfig_insert hS x y).mp h with ⟨u, _, hnot, heq⟩
  rw [heq, card_insert_of_notMem hnot]

theorem card_val_of_covBy {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    {x y : RootConfig S} (h : x ⋖ y) : x.val.card = y.val.card + 1 :=
  ((covBy_iff_coalescesStep hS x y).mp h).card_add_one.symm

theorem covBy_iff_lt_and_card_coalescencesOfConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (x y : RootConfig S) :
    x ⋖ y ↔ x < y ∧ (coalescencesOfConfig y.val).card = (coalescencesOfConfig x.val).card + 1 := by
  refine ⟨fun h ↦ ⟨h.lt, card_coalescencesOfConfig_of_covBy hS h⟩, fun ⟨hlt, hcard⟩ ↦ ⟨hlt, ?_⟩⟩
  intro z hxz hzy
  have h1 := card_lt_card ((rootConfig_lt_iff_coalescencesOfConfig_ssubset hS x z).mp hxz)
  have h2 := card_lt_card ((rootConfig_lt_iff_coalescencesOfConfig_ssubset hS z y).mp hzy)
  omega

/-! ### 2. Lineage-Count Grading $C_k(S)$ and $c_k(S)$ -/

/-- The subset $C_k(S)$ of root ancestral configurations of `S` containing exactly `k` lineages. -/
noncomputable def configsOfCard (S : BinaryTreeShape α) (k : ℕ) :
    Finset (Finset (BinaryTreeShape α)) :=
  (matchingAncestralConfigs S).filter (fun c ↦ c.card = k)

lemma configsOfCard_def (S : BinaryTreeShape α) (k : ℕ) :
    configsOfCard S k = (matchingAncestralConfigs S).filter (fun c ↦ c.card = k) := rfl

@[simp, grind =] theorem mem_configsOfCard_iff {S : BinaryTreeShape α} {k : ℕ}
    {c : Finset (BinaryTreeShape α)} :
    c ∈ configsOfCard S k ↔ c ∈ matchingAncestralConfigs S ∧ c.card = k := mem_filter

/-- The number $c_k(S) = |C_k(S)|$ of root ancestral configurations of `S` with `k` lineages. -/
noncomputable def numConfigsOfCard (S : BinaryTreeShape α) (k : ℕ) : ℕ := (configsOfCard S k).card

lemma numConfigsOfCard_def (S : BinaryTreeShape α) (k : ℕ) :
    numConfigsOfCard S k = (configsOfCard S k).card := rfl

theorem numConfigsOfCard_eq_card_filter_coalescenceIdeals {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (k : ℕ) :
    numConfigsOfCard S k =
      (((coalescenceIdeals S).image (configOfCoalescences S)).filter
        (fun c ↦ c.card = k)).card := by
  rw [numConfigsOfCard_def, configsOfCard_def,
    matchingAncestralConfigs_eq_image_coalescenceIdeals hS hB]

theorem card_mem_matchingAncestralConfigs_bounds {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) {c : Finset (BinaryTreeShape α)}
    (hc : c ∈ matchingAncestralConfigs S) :
    2 ≤ c.card ∧ c.card ≤ S.numBranches + 1 := by
  rcases (mem_matchingAncestralConfigs_iff hS).mp hc with ⟨hB, I, hI, rfl⟩
  have hsum := card_configOfCoalescences_of_isCoalescenceIdeal hS hI
  have hI_le : I.card ≤ S.numBranches - 1 := by
    rw [← card_nonRootInternalSubtrees hS]; exact card_le_card hI.1
  have hB' : 1 ≤ S.numBranches := hB
  omega

/-- The lineage-count grading partitions $C(S)$: summing $c_k(S)$ over $2 \le k \le n$ recovers the
total number of root ancestral configurations $c(S)$. -/
theorem sum_numConfigsOfCard {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) :
    ∑ k ∈ Icc 2 (S.numBranches + 1), numConfigsOfCard S k = numMatchingAncestralConfigs S := by
  simp only [numConfigsOfCard_def, configsOfCard_def, numMatchingAncestralConfigs_def]
  rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
  intro c hc; rw [mem_Icc]; exact card_mem_matchingAncestralConfigs_bounds hS hc

/-! ### 3. Natural Subtree Inclusion $C(S|_e) \hookrightarrow C(S)$ -/

/-- For an internal subtree `e` of `S`, the natural embedding $C(S|_e) \hookrightarrow C(S)$ maps a
configuration `c` of `e` to `c ∪ (leafSubtrees S \ leafSubtrees e)`, adjoining the single-leaf
subtrees of `S` outside `e`. -/
def subtreeConfigEmbed (S e : BinaryTreeShape α) (c : Finset (BinaryTreeShape α)) :
    Finset (BinaryTreeShape α) := c ∪ (leafSubtrees S \ leafSubtrees e)

lemma subtreeConfigEmbed_def (S e : BinaryTreeShape α) (c : Finset (BinaryTreeShape α)) :
    subtreeConfigEmbed S e c = c ∪ (leafSubtrees S \ leafSubtrees e) := rfl

@[simp] theorem coalescencesOfConfig_subtreeConfigEmbed (S e : BinaryTreeShape α)
    (c : Finset (BinaryTreeShape α)) :
    coalescencesOfConfig (subtreeConfigEmbed S e c) = coalescencesOfConfig c := by
  rw [subtreeConfigEmbed, coalescencesOfConfig_union]
  suffices h : coalescencesOfConfig (leafSubtrees S \ leafSubtrees e) = ∅ by rw [h, union_empty]
  ext x
  simp only [coalescencesOfConfig_def, mem_biUnion, notMem_empty, iff_false, not_exists, not_and]
  intro u hu; rcases mem_leafSubtrees_iff.mp (mem_sdiff.mp hu).1 with ⟨a, _, rfl⟩; simp

theorem nonRootInternalSubtrees_subset_of_mem_internalSubtrees {e S : BinaryTreeShape α}
    (he : e ∈ internalSubtrees S) :
    nonRootInternalSubtrees e ⊆ nonRootInternalSubtrees S := by
  intro u hu
  rw [nonRootInternalSubtrees_eq_erase, mem_erase] at hu ⊢
  refine ⟨fun huS ↦ hu.1 ?_, internalSubtrees_subset_of_mem_internalSubtrees he hu.2⟩
  subst huS
  exact mem_subtrees_antisymm (internalSubtrees_subset_subtrees e hu.2)
    (internalSubtrees_subset_subtrees u he)

theorem IsCoalescenceIdeal.of_mem_internalSubtrees {e S : BinaryTreeShape α}
    (he : e ∈ internalSubtrees S) {I : Finset (BinaryTreeShape α)}
    (hI : IsCoalescenceIdeal e I) : IsCoalescenceIdeal S I :=
  ⟨hI.1.trans (nonRootInternalSubtrees_subset_of_mem_internalSubtrees he), hI.2⟩

theorem leafSubtrees_subset_of_mem_subtrees {u t : BinaryTreeShape α} (hu : u ∈ subtrees t) :
    leafSubtrees u ⊆ leafSubtrees t := by
  intro w hw; rcases mem_leafSubtrees_iff.mp hw with ⟨a, ha, rfl⟩
  exact mem_leafSubtrees_iff.mpr ⟨a, leafFinset_subset_of_mem_subtrees hu ha, rfl⟩

theorem configOfCoalescences_eq_leafSubtrees_of_disjoint_internalSubtrees
    (t : BinaryTreeShape α) {I : Finset (BinaryTreeShape α)}
    (hd : Disjoint I (internalSubtrees t)) :
    configOfCoalescences t I = leafSubtrees t := by
  rw [← configOfCoalescences_empty t]
  apply configOfCoalescences_congr_inter_internalSubtrees
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, empty_inter]

theorem configOfCoalescences_eq_subtreeConfigEmbed {S e : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (he : e ∈ internalSubtrees S)
    {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal e I) :
    configOfCoalescences S I = subtreeConfigEmbed S e (configOfCoalescences e I) := by
  induction S with
  | leaf a => simp at he
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp hS with ⟨hl, hr, hdisj⟩
    simp only [internalSubtrees_branch, mem_insert, mem_union] at he
    rcases he with rfl | hel | her
    · simp [subtreeConfigEmbed]
    · have hroot_not : .branch l r ∉ I := fun hmem ↦
        not_branch_mem_subtrees_left l r (nonRootInternalSubtrees_subset_subtrees l
          (nonRootInternalSubtrees_subset_of_mem_internalSubtrees hel (hI.1 hmem)))
      have hdisj_r : Disjoint I (internalSubtrees r) :=
        (disjoint_internalSubtrees_of_disjoint_leafFinset hdisj).mono_left
          (hI.1.trans ((nonRootInternalSubtrees_subset_internalSubtrees e).trans
            (internalSubtrees_subset_of_mem_internalSubtrees hel)))
      have hleaf_sub : leafSubtrees e ⊆ leafSubtrees l :=
        leafSubtrees_subset_of_mem_subtrees (internalSubtrees_subset_subtrees l hel)
      have hdisj_leaf : Disjoint (leafSubtrees e) (leafSubtrees r) :=
        (disjoint_subtrees_of_disjoint_leafFinset hdisj).mono
          (hleaf_sub.trans (leafSubtrees_subset_subtrees l)) (leafSubtrees_subset_subtrees r)
      simp only [configOfCoalescences_branch, hroot_not, ↓reduceIte, ihl hl hel,
        configOfCoalescences_eq_leafSubtrees_of_disjoint_internalSubtrees r hdisj_r,
        subtreeConfigEmbed, leafSubtrees_branch]
      ext u; simp only [mem_union, mem_sdiff]
      have : u ∈ leafSubtrees e → u ∉ leafSubtrees r := fun h ↦
        Finset.disjoint_left.mp hdisj_leaf h
      tauto
    · have hroot_not : .branch l r ∉ I := fun hmem ↦
        not_branch_mem_subtrees_right l r (nonRootInternalSubtrees_subset_subtrees r
          (nonRootInternalSubtrees_subset_of_mem_internalSubtrees her (hI.1 hmem)))
      have hdisj_l : Disjoint I (internalSubtrees l) :=
        (disjoint_internalSubtrees_of_disjoint_leafFinset hdisj).symm.mono_left
          (hI.1.trans ((nonRootInternalSubtrees_subset_internalSubtrees e).trans
            (internalSubtrees_subset_of_mem_internalSubtrees her)))
      have hleaf_sub : leafSubtrees e ⊆ leafSubtrees r :=
        leafSubtrees_subset_of_mem_subtrees (internalSubtrees_subset_subtrees r her)
      have hdisj_leaf : Disjoint (leafSubtrees e) (leafSubtrees l) :=
        (disjoint_subtrees_of_disjoint_leafFinset hdisj).symm.mono
          (hleaf_sub.trans (leafSubtrees_subset_subtrees r)) (leafSubtrees_subset_subtrees l)
      simp only [configOfCoalescences_branch, hroot_not, ↓reduceIte, ihr hr her,
        configOfCoalescences_eq_leafSubtrees_of_disjoint_internalSubtrees l hdisj_l,
        subtreeConfigEmbed, leafSubtrees_branch]
      ext u; simp only [mem_union, mem_sdiff]
      have : u ∈ leafSubtrees e → u ∉ leafSubtrees l := fun h ↦
        Finset.disjoint_left.mp hdisj_leaf h
      tauto

theorem isBranch_of_internalSubtrees_nonempty {S e : BinaryTreeShape α}
    (he : e ∈ internalSubtrees S) : IsBranch S := by
  cases S with
  | leaf a => simp at he
  | branch l r => exact isBranch_branch l r

theorem subtreeConfigEmbed_mem_matchingAncestralConfigs {S e : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (he : e ∈ internalSubtrees S)
    {c : Finset (BinaryTreeShape α)} (hc : c ∈ matchingAncestralConfigs e) :
    subtreeConfigEmbed S e c ∈ matchingAncestralConfigs S := by
  have he_tree := isLeafLabeledTree_of_mem_subtrees hS (internalSubtrees_subset_subtrees S he)
  rcases (mem_matchingAncestralConfigs_iff he_tree).mp hc with ⟨_, I, hI, rfl⟩
  rw [← configOfCoalescences_eq_subtreeConfigEmbed hS he hI, mem_matchingAncestralConfigs_iff hS]
  exact ⟨isBranch_of_internalSubtrees_nonempty he, I, hI.of_mem_internalSubtrees he, rfl⟩

/-- The natural order embedding $C(S|_e) \hookrightarrow C(S)$ from root ancestral configurations of
an internal subtree `e` of `S` into root ancestral configurations of `S`. -/
def subtreeRootConfigOrderEmbedding {S e : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (he : e ∈ internalSubtrees S) :
    RootConfig e ↪o RootConfig S where
  toFun x := ⟨subtreeConfigEmbed S e x.val,
    subtreeConfigEmbed_mem_matchingAncestralConfigs hS he x.property⟩
  inj' := fun x y hxy ↦ by
    have he_tree := isLeafLabeledTree_of_mem_subtrees hS (internalSubtrees_subset_subtrees S he)
    apply coalescencesOfConfig_injective he_tree
    simpa using congrArg (fun c : RootConfig S ↦ coalescencesOfConfig c.val) hxy
  map_rel_iff' {x y} := by
    have he_tree := isLeafLabeledTree_of_mem_subtrees hS (internalSubtrees_subset_subtrees S he)
    change (⟨subtreeConfigEmbed S e x.val, _⟩ : RootConfig S) ≤
        ⟨subtreeConfigEmbed S e y.val, _⟩ ↔ x ≤ y
    rw [rootConfig_le_iff_coalescencesOfConfig_subset hS,
      rootConfig_le_iff_coalescencesOfConfig_subset he_tree,
      coalescencesOfConfig_subtreeConfigEmbed, coalescencesOfConfig_subtreeConfigEmbed]

@[simp] theorem subtreeRootConfigOrderEmbedding_val {S e : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (he : e ∈ internalSubtrees S) (x : RootConfig e) :
    (subtreeRootConfigOrderEmbedding hS he x).val = subtreeConfigEmbed S e x.val := rfl

/-- The natural subtree order embedding $C(S|_e) \hookrightarrow C(S)$ preserves and reflects the
covering relation (`x ⋖ y`). -/
theorem subtreeRootConfigOrderEmbedding_covBy_iff {S e : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (he : e ∈ internalSubtrees S) (x y : RootConfig e) :
    subtreeRootConfigOrderEmbedding hS he x ⋖ subtreeRootConfigOrderEmbedding hS he y ↔ x ⋖ y := by
  have he_tree := isLeafLabeledTree_of_mem_subtrees hS (internalSubtrees_subset_subtrees S he)
  rw [covBy_iff_lt_and_card_coalescencesOfConfig hS,
    covBy_iff_lt_and_card_coalescencesOfConfig he_tree,
    (subtreeRootConfigOrderEmbedding hS he).lt_iff_lt,
    subtreeRootConfigOrderEmbedding_val, subtreeRootConfigOrderEmbedding_val,
    coalescencesOfConfig_subtreeConfigEmbed, coalescencesOfConfig_subtreeConfigEmbed]

/-- Digraph embedding of the subtree Hasse diagram $D(S|_e)$ into $D(S)$ for any internal subtree
`e` of a uniquely leaf-labeled tree `S`. -/
def subtreeDigraphEmbedding {S e : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (he : e ∈ internalSubtrees S) :
    (treeDigraph e).Embedding (treeDigraph S) where
  toEmbedding := (subtreeRootConfigOrderEmbedding hS he).toEmbedding
  map_rel_iff' {x y} := subtreeRootConfigOrderEmbedding_covBy_iff hS he x y

/-! ### 4. Maximal Chains and Directed Hasse Paths -/

/-- A maximal chain in the lattice $C(S)$ of root ancestral configurations of `S`: a sequence
$x_1, \dots, x_k$ of root configurations starting at $c_{\min}$ (`minConfig S`), ending at
$c_{\max}$ (`maxConfig S`), and satisfying the covering relation $x_i \lessdot x_{i+1}$ at each
step. -/
@[ext]
structure MaximalChain (S : BinaryTreeShape α) where
  /-- The sequence of root ancestral configurations in the maximal chain. -/
  configs : List (RootConfig S)
  /-- The chain begins at the minimal configuration $c_{\min}$. -/
  head_val : configs.head?.map RootConfig.val = some (minConfig S)
  /-- The chain ends at the maximal configuration $c_{\max}$. -/
  getLast_val : configs.getLast?.map RootConfig.val = some (maxConfig S)
  /-- Each consecutive pair in the chain satisfies the covering relation `x ⋖ y`. -/
  isChain : configs.IsChain (· ⋖ ·)

/-- A directed path in the Hasse digraph $D(S)$ (`treeDigraph S`) from the minimal configuration
$c_{\min}$ to the maximal configuration $c_{\max}$. -/
@[ext]
structure MaximalDigraphPath (S : BinaryTreeShape α) where
  /-- The sequence of vertices visited by the path in `treeDigraph S`. -/
  vertices : List (RootConfig S)
  /-- The path starts at the minimal configuration $c_{\min}$. -/
  head_val : vertices.head?.map RootConfig.val = some (minConfig S)
  /-- The path ends at the maximal configuration $c_{\max}$. -/
  getLast_val : vertices.getLast?.map RootConfig.val = some (maxConfig S)
  /-- Consecutive vertices are joined by directed edges in `treeDigraph S`. -/
  isChain : vertices.IsChain (treeDigraph S).Adj

/-- Maximal chains in the lattice $C(S)$ are in canonical bijection with directed paths in the
Hasse digraph $D(S)$ from the minimal configuration to the maximal configuration. -/
def maximalChainEquivDigraphPath (S : BinaryTreeShape α) :
    MaximalChain S ≃ MaximalDigraphPath S where
  toFun c := ⟨c.configs, c.head_val, c.getLast_val, c.isChain⟩
  invFun p := ⟨p.vertices, p.head_val, p.getLast_val, p.isChain⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem maximalChainEquivDigraphPath_vertices (S : BinaryTreeShape α)
    (c : MaximalChain S) :
    (maximalChainEquivDigraphPath S c).vertices = c.configs := rfl

@[simp] theorem maximalChainEquivDigraphPath_symm_configs (S : BinaryTreeShape α)
    (p : MaximalDigraphPath S) :
    ((maximalChainEquivDigraphPath S).symm p).configs = p.vertices := rfl

/-- The number of maximal chains in $C(S)$ equals the number of directed paths in $D(S)$ from the
minimal configuration to the maximal configuration. -/
theorem natCard_maximalChain_eq_natCard_maximalDigraphPath (S : BinaryTreeShape α) :
    Nat.card (MaximalChain S) = Nat.card (MaximalDigraphPath S) :=
  Nat.card_congr (maximalChainEquivDigraphPath S)

end Papers.arxiv_2111_10456

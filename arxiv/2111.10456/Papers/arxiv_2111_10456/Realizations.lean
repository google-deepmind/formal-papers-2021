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

public import Papers.arxiv_2111_10456.Defs

/-!
# Evolutionary Realizations and Ancestral Configurations

This module formalizes evolutionary realizations $\mathcal{R}(G, S)$ and node/root ancestral
configurations $C(v, G, S, R)$, $C(v, G, S)$, $C(G, S)$, and $C(S)$ from Section 2 of Egor Lappo
(Alimpiev) and Noah A. Rosenberg, *A lattice structure for
ancestral configurations arising from the relationship between gene trees and species trees*
(`arXiv:2111.10456v3`), under standard Lean axioms:

1. **Realizations (`Realization`)**: host-node assignments of gene-tree coalescences to species-tree
   nodes compatible with descendant leaf sets and tree hierarchy.
2. **Node and root ancestral configurations**: `coalescencesBelowNode`, `nodeConfig`,
   `nodeAncestralConfigs`, `rootAncestralConfigs`, `matchingAncestralConfigs`,
   `numRootAncestralConfigs`, `numMatchingAncestralConfigs`, `realizationOfCoalescenceIdeal`, and
   the characterization `mem_matchingAncestralConfigs_iff`.

## Main declarations

- `Papers.arxiv_2111_10456.Realization`, `Papers.arxiv_2111_10456.coalescencesBelowNode`
- `Papers.arxiv_2111_10456.nodeConfig`, `Papers.arxiv_2111_10456.nodeAncestralConfigs`
- `Papers.arxiv_2111_10456.rootAncestralConfigs`,
  `Papers.arxiv_2111_10456.matchingAncestralConfigs`,
  `Papers.arxiv_2111_10456.numRootAncestralConfigs`,
  `Papers.arxiv_2111_10456.numMatchingAncestralConfigs`
- `Papers.arxiv_2111_10456.realizationOfCoalescenceIdeal`,
  `Papers.arxiv_2111_10456.mem_matchingAncestralConfigs_iff`

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{sec:def}`, lines 95–122): `Realization`, `nodeConfig`,
    `nodeAncestralConfigs`, `rootAncestralConfigs`, `matchingAncestralConfigs`,
    `numRootAncestralConfigs`, `numMatchingAncestralConfigs`, `mem_matchingAncestralConfigs_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

variable {α : Type*} [DecidableEq α]

/-- A realization of a gene tree `G` in a species tree `S` ($\mathcal{R}(G, S)$): an assignment to
each internal coalescence node `u` of `G` of the species tree node `host u` of `S` immediately
above which (looking backward in time) the coalescence takes place, compatibly with descendant leaf
labels and the tree partial order. -/
structure Realization (G S : BinaryTreeShape α) where
  /-- The host node in `S` at or above which each internal node of `G` coalesces. -/
  host : BinaryTreeShape α → BinaryTreeShape α
  /-- Every internal node of `G` is assigned to a subtree (node) of `S`. -/
  host_mem : ∀ u ∈ internalSubtrees G, host u ∈ subtrees S
  /-- A coalescence of `G` at `u` can only take place at a species tree node ancestral to all
  leaves of `u`. -/
  leafFinset_subset : ∀ u ∈ internalSubtrees G, leafFinset u ⊆ leafFinset (host u)
  /-- Coalescences respect tree hierarchy: if `u₁` is a descendant coalescence of `u₂` in `G`, then
  `host u₁` is a descendant subtree of `host u₂` in `S`. -/
  host_mono : ∀ u₁ ∈ internalSubtrees G, ∀ u₂ ∈ internalSubtrees G,
    u₁ ∈ internalSubtrees u₂ → host u₁ ∈ subtrees (host u₂)

/-- The set of coalescences of `G` taking place strictly below node `v` of `S` in realization
`R`. -/
def coalescencesBelowNode (v G : BinaryTreeShape α) {S : BinaryTreeShape α} (R : Realization G S) :
    Finset (BinaryTreeShape α) :=
  (internalSubtrees G).filter (fun u ↦ R.host u ∈ (subtrees v).erase v)

lemma coalescencesBelowNode_def (v G : BinaryTreeShape α) {S : BinaryTreeShape α}
    (R : Realization G S) : coalescencesBelowNode v G R =
      (internalSubtrees G).filter (fun u ↦ R.host u ∈ (subtrees v).erase v) := rfl

@[simp, grind =] theorem mem_coalescencesBelowNode_iff {v G S : BinaryTreeShape α}
    {R : Realization G S} {u : BinaryTreeShape α} :
    u ∈ coalescencesBelowNode v G R ↔
      u ∈ internalSubtrees G ∧ R.host u ∈ (subtrees v).erase v := mem_filter

/-- The ancestral configuration $C(v, G, S, R)$ of gene tree `G` at node `v` of species tree `S` in
realization `R`: the lineages of `G` resulting from coalescences strictly below `v` whose leaves
descend from `v`. -/
def nodeConfig (v G : BinaryTreeShape α) {S : BinaryTreeShape α} (R : Realization G S) :
    Finset (BinaryTreeShape α) :=
  (configOfCoalescences G (coalescencesBelowNode v G R)).filter
    (fun w ↦ leafFinset w ⊆ leafFinset v)

lemma nodeConfig_def (v G : BinaryTreeShape α) {S : BinaryTreeShape α} (R : Realization G S) :
    nodeConfig v G R = (configOfCoalescences G (coalescencesBelowNode v G R)).filter
      (fun w ↦ leafFinset w ⊆ leafFinset v) := rfl

/-- The set $C(v, G, S)$ of all ancestral configurations of `G` at node `v` of `S` across all
realizations $R \in \mathcal{R}(G, S)$. -/
def nodeAncestralConfigs (v G S : BinaryTreeShape α) : Set (Finset (BinaryTreeShape α)) :=
  {c | ∃ R : Realization G S, nodeConfig v G R = c}

lemma nodeAncestralConfigs_def (v G S : BinaryTreeShape α) :
    nodeAncestralConfigs v G S = {c | ∃ R : Realization G S, nodeConfig v G R = c} := rfl

@[simp, grind =] theorem mem_nodeAncestralConfigs_iff {v G S : BinaryTreeShape α}
    {c : Finset (BinaryTreeShape α)} :
    c ∈ nodeAncestralConfigs v G S ↔ ∃ R : Realization G S, nodeConfig v G R = c := .rfl

/-- The finite set $C(G, S)$ of root ancestral configurations of gene tree `G` at the root of
species tree `S`. When `S` consists of a single leaf (`¬ IsBranch S`), the set of root ancestral
configurations is empty. -/
noncomputable def rootAncestralConfigs (G S : BinaryTreeShape α) :
    Finset (Finset (BinaryTreeShape α)) := by
  classical
  exact if IsBranch S then
    (subtrees G).powerset.filter (fun c ↦ ∃ R : Realization G S, nodeConfig S G R = c)
  else ∅

/-- The finite set $C(S) = C(S, S)$ of root ancestral configurations for a matching gene tree and
species tree topology `S`. -/
noncomputable def matchingAncestralConfigs (S : BinaryTreeShape α) :
    Finset (Finset (BinaryTreeShape α)) := rootAncestralConfigs S S

lemma matchingAncestralConfigs_def (S : BinaryTreeShape α) :
    matchingAncestralConfigs S = rootAncestralConfigs S S := rfl

/-- The number $c(G, S) = |C(G, S)|$ of root ancestral configurations for the tree pair `(G, S)`. -/
noncomputable def numRootAncestralConfigs (G S : BinaryTreeShape α) : ℕ :=
  (rootAncestralConfigs G S).card

lemma numRootAncestralConfigs_def (G S : BinaryTreeShape α) :
    numRootAncestralConfigs G S = (rootAncestralConfigs G S).card := rfl

/-- The number $c(S) = |C(S)|$ of root ancestral configurations for a matching tree `S`. -/
noncomputable def numMatchingAncestralConfigs (S : BinaryTreeShape α) : ℕ :=
  (matchingAncestralConfigs S).card

lemma numMatchingAncestralConfigs_def (S : BinaryTreeShape α) :
    numMatchingAncestralConfigs S = (matchingAncestralConfigs S).card := rfl

@[simp] theorem rootAncestralConfigs_of_not_isBranch (G : BinaryTreeShape α)
    {S : BinaryTreeShape α} (hS : ¬ IsBranch S) : rootAncestralConfigs G S = ∅ := by
  classical simp [rootAncestralConfigs, hS]

theorem rootAncestralConfigs_leaf (G : BinaryTreeShape α) (a : α) :
    rootAncestralConfigs G (.leaf a) = ∅ :=
  rootAncestralConfigs_of_not_isBranch G (not_isBranch_leaf a)

@[simp] theorem matchingAncestralConfigs_leaf (a : α) : matchingAncestralConfigs (.leaf a) = ∅ :=
  rootAncestralConfigs_leaf (.leaf a) a

@[simp] theorem numMatchingAncestralConfigs_leaf (a : α) :
    numMatchingAncestralConfigs (.leaf a) = 0 := by simp [numMatchingAncestralConfigs]

theorem nodeConfig_subset_subtrees (v G : BinaryTreeShape α) {S : BinaryTreeShape α}
    (R : Realization G S) : nodeConfig v G R ⊆ subtrees G :=
  (filter_subset _ _).trans (configOfCoalescences_subset_subtrees G _)

theorem mem_rootAncestralConfigs_iff {G S : BinaryTreeShape α} {c : Finset (BinaryTreeShape α)} :
    c ∈ rootAncestralConfigs G S ↔ IsBranch S ∧ ∃ R : Realization G S, nodeConfig S G R = c := by
  classical
  unfold rootAncestralConfigs; split_ifs with hB
  · simp only [mem_filter, mem_powerset, hB, true_and]
    exact ⟨fun h ↦ h.2, fun ⟨R, hR⟩ ↦ ⟨hR ▸ nodeConfig_subset_subtrees S G R, R, hR⟩⟩
  · simp [hB]

theorem nodeConfig_root_eq_configOfCoalescences {G S : BinaryTreeShape α}
    (hsub : leafFinset G ⊆ leafFinset S) (R : Realization G S) :
    nodeConfig S G R = configOfCoalescences G (coalescencesBelowNode S G R) := by
  rw [nodeConfig, filter_eq_self]; intro w hw
  exact (leafFinset_subset_of_mem_subtrees
    (configOfCoalescences_subset_subtrees G _ hw)).trans hsub

theorem isCoalescenceIdeal_coalescencesBelowNode_root {G S : BinaryTreeShape α}
    (hmatch : HasMatchingLabels G S) (R : Realization G S) :
    IsCoalescenceIdeal G (coalescencesBelowNode S G R) := by
  rcases hasMatchingLabels_iff_leafFinset_eq.mp hmatch with ⟨_, hS, hleaf⟩
  refine ⟨?_, ?_⟩
  · intro u hu
    simp only [coalescencesBelowNode, mem_filter, mem_erase] at hu
    rw [nonRootInternalSubtrees_eq_erase, mem_erase]
    refine ⟨fun huG ↦ ?_, hu.1⟩
    subst huG
    have hsub : leafFinset S ⊆ leafFinset (R.host u) := hleaf ▸ R.leafFinset_subset u hu.1
    have hhost_sub : leafFinset (R.host u) ⊆ leafFinset S :=
      leafFinset_subset_of_mem_subtrees (R.host_mem u hu.1)
    exact hu.2.1 (eq_of_mem_subtrees_of_leafFinset_eq hS (R.host_mem u hu.1)
      (self_mem_subtrees S) (Subset.antisymm hhost_sub hsub))
  · intro u₂ hu₂ u₁ hu₁
    simp only [coalescencesBelowNode, mem_filter] at hu₂ ⊢
    have hu₁G : u₁ ∈ internalSubtrees G :=
      internalSubtrees_subset_of_mem_internalSubtrees hu₂.1 hu₁
    refine ⟨hu₁G, ?_⟩
    have hmono : R.host u₁ ∈ subtrees (R.host u₂) := R.host_mono u₁ hu₁G u₂ hu₂.1 hu₁
    rcases mem_erase.mp hu₂.2 with ⟨hne, hmem⟩
    rw [mem_erase]
    refine ⟨fun heq ↦ hne ?_, mem_subtrees_trans hmono hmem⟩
    rw [heq] at hmono; exact mem_subtrees_antisymm hmem hmono

/-- Canonical realization of `S` in `S` associated with a coalescence ideal `I`: each coalescence
in `I` occurs immediately above its corresponding node in `S`, while coalescences outside `I` occur
at the root of `S`. -/
def realizationOfCoalescenceIdeal (S : BinaryTreeShape α) (I : Finset (BinaryTreeShape α))
    (hI : IsCoalescenceIdeal S I) : Realization S S where
  host u := if u ∈ I then u else S
  host_mem u hu := by
    split_ifs <;> [exact internalSubtrees_subset_subtrees S hu; exact self_mem_subtrees S]
  leafFinset_subset u hu := by
    split_ifs <;> [exact Subset.rfl;
      exact leafFinset_subset_of_mem_subtrees (internalSubtrees_subset_subtrees S hu)]
  host_mono u₁ hu₁ u₂ _ hu₁₂ := by
    by_cases h2 : u₂ ∈ I
    · have h1 : u₁ ∈ I := hI.2 u₂ h2 hu₁₂
      simp only [h1, h2, ↓reduceIte]; exact internalSubtrees_subset_subtrees u₂ hu₁₂
    · simp only [h2, ↓reduceIte]
      split_ifs <;> [exact internalSubtrees_subset_subtrees S hu₁; exact self_mem_subtrees S]

@[simp] theorem realizationOfCoalescenceIdeal_host (S : BinaryTreeShape α)
    (I : Finset (BinaryTreeShape α)) (hI : IsCoalescenceIdeal S I) (u : BinaryTreeShape α) :
    (realizationOfCoalescenceIdeal S I hI).host u = if u ∈ I then u else S := rfl

@[simp]
theorem coalescencesBelowNode_realizationOfCoalescenceIdeal (S : BinaryTreeShape α)
    {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal S I) :
    coalescencesBelowNode S S (realizationOfCoalescenceIdeal S I hI) = I := by
  ext u; simp only [coalescencesBelowNode, realizationOfCoalescenceIdeal, mem_filter, mem_erase]
  refine ⟨fun ⟨_, hne, _⟩ ↦ by by_contra hnot; simp [hnot] at hne, fun hu ↦ ?_⟩
  have hu_nonroot : u ∈ nonRootInternalSubtrees S := hI.1 hu
  rw [nonRootInternalSubtrees_eq_erase, mem_erase] at hu_nonroot
  simp only [hu, ↓reduceIte]
  exact ⟨hu_nonroot.2, hu_nonroot.1, internalSubtrees_subset_subtrees S hu_nonroot.2⟩

@[simp]
theorem nodeConfig_root_realizationOfCoalescenceIdeal (S : BinaryTreeShape α)
    {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal S I) :
    nodeConfig S S (realizationOfCoalescenceIdeal S I hI) = configOfCoalescences S I := by
  rw [nodeConfig_root_eq_configOfCoalescences Subset.rfl,
    coalescencesBelowNode_realizationOfCoalescenceIdeal]

/-- For any uniquely leaf-labeled branch tree `S`, the root ancestral configurations `C(S)` are
precisely the configurations `configOfCoalescences S I` for coalescence ideals `I` of `S`. -/
theorem mem_matchingAncestralConfigs_iff {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    {c : Finset (BinaryTreeShape α)} :
    c ∈ matchingAncestralConfigs S ↔
      IsBranch S ∧ ∃ I, IsCoalescenceIdeal S I ∧ c = configOfCoalescences S I := by
  rw [matchingAncestralConfigs, mem_rootAncestralConfigs_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨R, rfl⟩
    exact ⟨coalescencesBelowNode S S R,
      isCoalescenceIdeal_coalescencesBelowNode_root (HasMatchingLabels.refl hS) R,
      nodeConfig_root_eq_configOfCoalescences Subset.rfl R⟩
  · rintro ⟨I, hI, rfl⟩
    exact ⟨realizationOfCoalescenceIdeal S I hI, nodeConfig_root_realizationOfCoalescenceIdeal S hI⟩

theorem matchingAncestralConfigs_eq_image_coalescenceIdeals {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    matchingAncestralConfigs S = (coalescenceIdeals S).image (configOfCoalescences S) := by
  ext c; simp only [mem_matchingAncestralConfigs_iff hS, hB, true_and, mem_image,
    mem_coalescenceIdeals_iff]; tauto

theorem numMatchingAncestralConfigs_eq_card_coalescenceIdeals {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    numMatchingAncestralConfigs S = (coalescenceIdeals S).card := by
  rw [numMatchingAncestralConfigs, matchingAncestralConfigs_eq_image_coalescenceIdeals hS hB,
    card_image_of_injOn]
  intro I₁ hI₁ I₂ hI₂ heq
  exact configOfCoalescences_injOn S (mem_coalescenceIdeals_iff.mp hI₁)
    (mem_coalescenceIdeals_iff.mp hI₂) heq

end Papers.arxiv_2111_10456

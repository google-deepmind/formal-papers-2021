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

/-!
# Nonmatching Tree Pairs and Sublattices of Root Ancestral Configurations

This module formalizes Sections 9.1–9.5 (`\label{sec:nonmatching}`, lines 748–823) of Egor Lappo
(Alimpiev) and Noah A. Rosenberg, *A lattice structure for ancestral configurations arising from
the relationship between gene trees and species trees* (`arXiv:2111.10456v3`), under standard Lean
axioms: antipodal leaves and lineages, containment $C(G, S) \subseteq C(G, G)$, the bounded
distributive sublattice $C(G, S)$ and Hasse digraph embedding $D(G, S) \hookrightarrow D(G, G)$
cut out by directed paths from $c_{\min}$ to $\mathbf{c}$, the 8-leaf nonmatching bicaterpillar
pair, and the root-split characterization of species trees maximizing $c(G, S)$.

## Main declarations

- `Papers.arxiv_2111_10456.AreAntipodalLeaves`, `Papers.arxiv_2111_10456.AreAntipodalLineages`
- `Papers.arxiv_2111_10456.HasAntipodalDescendants`,
  `Papers.arxiv_2111_10456.hasAntipodalDescendants_branch_iff`,
  `Papers.arxiv_2111_10456.nonAntipodalInternalSubtrees`
- `Papers.arxiv_2111_10456.rootAncestralConfigs_subset_matchingAncestralConfigs`,
  `Papers.arxiv_2111_10456.numRootAncestralConfigs_le_numMatchingAncestralConfigs`
- `Papers.arxiv_2111_10456.maxNonmatchingConfig`,
  `Papers.arxiv_2111_10456.existsUnique_maxNonmatchingConfig`,
  `Papers.arxiv_2111_10456.NonmatchingRootConfig`,
  `Papers.arxiv_2111_10456.NonmatchingRootConfig.toRootConfig`
- `Papers.arxiv_2111_10456.nonmatchingDigraph`,
  `Papers.arxiv_2111_10456.nonmatchingDigraphEmbedding`,
  `Papers.arxiv_2111_10456.mem_rootAncestralConfigs_iff_exists_isChain`,
  `Papers.arxiv_2111_10456.mem_rootAncestralConfigs_and_treeDigraph_adj_iff_exists_isChain`
- `Papers.arxiv_2111_10456.fig15GeneTree`, `Papers.arxiv_2111_10456.fig15SpeciesTree`,
  `Papers.arxiv_2111_10456.fig15_nonmatching_summary`
- `Papers.arxiv_2111_10456.forall_numRootAncestralConfigs_le_iff_antipodalLeaves`,
  `Papers.arxiv_2111_10456.antipodalLeaves_iff_same_root_split`,
  `Papers.arxiv_2111_10456.rootAncestralConfigs_eq_matchingAncestralConfigs_iff_antipodalLeaves`

## Source correspondence (`main.tex`)

- Definition 9 (lines 767–769): `AreAntipodalLeaves`, `AreAntipodalLineages`,
  `HasAntipodalDescendants`, `hasAntipodalDescendants_branch_iff`, `nonAntipodalInternalSubtrees`
- Proposition 10 (`\label{prop:nonmatching_are_subsets}`, lines 772–782):
  `rootAncestralConfigs_subset_matchingAncestralConfigs`,
  `numRootAncestralConfigs_le_numMatchingAncestralConfigs`
- Theorem 11 (`\label{thm:nonmatching}`, lines 785–800): `maxNonmatchingConfig`,
  `existsUnique_maxNonmatchingConfig`, `NonmatchingRootConfig`, `nonmatchingDigraph`,
  `nonmatchingDigraphEmbedding`, `mem_rootAncestralConfigs_iff_exists_isChain`,
  `mem_rootAncestralConfigs_and_treeDigraph_adj_iff_exists_isChain`
- Figure 15 (`\label{fig:nonmatching_example}`, lines 803–808): `fig15GeneTree`,
  `fig15SpeciesTree`, `fig15_nonmatching_summary`
- Corollary 12 (`\label{coro:12}`, lines 812–822): `antipodalLeaves_iff_same_root_split`,
  `rootAncestralConfigs_eq_matchingAncestralConfigs_iff_antipodalLeaves`,
  `forall_numRootAncestralConfigs_le_iff_antipodalLeaves`

## Formalization Notes

None.
-/

public section
open Finset Function Relation
namespace Papers.arxiv_2111_10456

/-! ### 1. Antipodal Leaves, Antipodal Lineages, and Non-Antipodal Ideals -/
theorem HasMatchingLabels.numBranches_eq {α : Type*} {G S : BinaryTreeShape α}
    (h : HasMatchingLabels G S) : G.numBranches = S.numBranches := by
  have hlen := h.2.2.length_eq
  simp only [BinaryTreeShape.length_leafLabels_eq_numBranches_add_one] at hlen; omega
theorem HasMatchingLabels.isBranch_iff {α : Type*} {G S : BinaryTreeShape α}
    (h : HasMatchingLabels G S) : IsBranch G ↔ IsBranch S := by
  simp only [isBranch_def, h.numBranches_eq]
variable {α : Type*} [DecidableEq α]
/-- Classical decidability of `ConfigLe G` for forming filtered intervals in `Finset`. -/
noncomputable instance instDecidableRelConfigLe (G : BinaryTreeShape α) :
    DecidableRel (ConfigLe G) := fun _ _ ↦ Classical.propDecidable _
/-- Two leaf labels `x, y` are antipodal in `S` if `S = .branch S_l S_r` separates `x` and `y`. -/
@[expose] def AreAntipodalLeaves (S : BinaryTreeShape α) (x y : α) : Prop :=
  ∃ S_l S_r, S = .branch S_l S_r ∧
    ((x ∈ leafFinset S_l ∧ y ∈ leafFinset S_r) ∨ (x ∈ leafFinset S_r ∧ y ∈ leafFinset S_l))
lemma areAntipodalLeaves_def (S : BinaryTreeShape α) (x y : α) : AreAntipodalLeaves S x y =
    (∃ S_l S_r, S = .branch S_l S_r ∧ ((x ∈ leafFinset S_l ∧ y ∈ leafFinset S_r) ∨
      (x ∈ leafFinset S_r ∧ y ∈ leafFinset S_l))) := rfl
@[simp] theorem areAntipodalLeaves_leaf (a x y : α) : ¬ AreAntipodalLeaves (.leaf a) x y :=
  fun ⟨_, _, h, _⟩ ↦ by cases h
@[simp, grind =] theorem areAntipodalLeaves_branch (S_l S_r : BinaryTreeShape α) (x y : α) :
    AreAntipodalLeaves (.branch S_l S_r) x y ↔
      (x ∈ leafFinset S_l ∧ y ∈ leafFinset S_r) ∨ (x ∈ leafFinset S_r ∧ y ∈ leafFinset S_l) :=
  ⟨fun ⟨_, _, heq, h⟩ ↦ by cases heq; exact h, fun h ↦ ⟨S_l, S_r, rfl, h⟩⟩
/-- Decidability of `AreAntipodalLeaves S`. -/
instance instDecidableRelAreAntipodalLeaves (S : BinaryTreeShape α) :
    DecidableRel (AreAntipodalLeaves S) := fun x y ↦ match S with
  | .leaf a => isFalse (areAntipodalLeaves_leaf a x y)
  | .branch S_l S_r => decidable_of_iff _ (areAntipodalLeaves_branch S_l S_r x y).symm
theorem AreAntipodalLeaves.symm {S : BinaryTreeShape α} {x y : α} :
    AreAntipodalLeaves S x y → AreAntipodalLeaves S y x :=
  fun ⟨S_l, S_r, hs, h⟩ ↦ ⟨S_l, S_r, hs, h.symm.imp And.symm And.symm⟩
theorem areAntipodalLeaves_comm {S : BinaryTreeShape α} {x y : α} :
    AreAntipodalLeaves S x y ↔ AreAntipodalLeaves S y x := ⟨.symm, .symm⟩
theorem AreAntipodalLeaves.left_mem_leafFinset {S : BinaryTreeShape α} {x y : α}
    (h : AreAntipodalLeaves S x y) : x ∈ leafFinset S := by
  rcases h with ⟨_, _, rfl, ⟨hx, _⟩ | ⟨hx, _⟩⟩ <;> simp [hx]
theorem AreAntipodalLeaves.right_mem_leafFinset {S : BinaryTreeShape α} {x y : α}
    (h : AreAntipodalLeaves S x y) : y ∈ leafFinset S := h.symm.left_mem_leafFinset
/-- Lineages `e₁, e₂` are antipodal in `S` if they have antipodal descendant leaves in `S`. -/
@[expose] def AreAntipodalLineages (S e₁ e₂ : BinaryTreeShape α) : Prop :=
  ∃ v₁ ∈ leafFinset e₁, ∃ v₂ ∈ leafFinset e₂, AreAntipodalLeaves S v₁ v₂
lemma areAntipodalLineages_def (S e₁ e₂ : BinaryTreeShape α) : AreAntipodalLineages S e₁ e₂ =
    (∃ v₁ ∈ leafFinset e₁, ∃ v₂ ∈ leafFinset e₂, AreAntipodalLeaves S v₁ v₂) := rfl
/-- Decidability of `AreAntipodalLineages S`. -/
instance instDecidableRelAreAntipodalLineages (S : BinaryTreeShape α) :
    DecidableRel (AreAntipodalLineages S) := fun e₁ e₂ ↦ inferInstanceAs
  (Decidable (∃ v₁ ∈ leafFinset e₁, ∃ v₂ ∈ leafFinset e₂, AreAntipodalLeaves S v₁ v₂))
theorem AreAntipodalLineages.symm {S e₁ e₂ : BinaryTreeShape α} :
    AreAntipodalLineages S e₁ e₂ → AreAntipodalLineages S e₂ e₁ :=
  fun ⟨v₁, hv₁, v₂, hv₂, h⟩ ↦ ⟨v₂, hv₂, v₁, hv₁, h.symm⟩
theorem areAntipodalLineages_comm {S e₁ e₂ : BinaryTreeShape α} :
    AreAntipodalLineages S e₁ e₂ ↔ AreAntipodalLineages S e₂ e₁ := ⟨.symm, .symm⟩
@[simp, grind =] theorem areAntipodalLineages_leaf_leaf (S : BinaryTreeShape α) (x y : α) :
    AreAntipodalLineages S (.leaf x) (.leaf y) ↔ AreAntipodalLeaves S x y := by
  simp [AreAntipodalLineages]
/-- A subtree `u` has antipodal descendant leaves in `S` if some leaves of `u` are antipodal. -/
@[expose] def HasAntipodalDescendants (S u : BinaryTreeShape α) : Prop :=
  ∃ v₁ ∈ leafFinset u, ∃ v₂ ∈ leafFinset u, AreAntipodalLeaves S v₁ v₂
lemma hasAntipodalDescendants_def (S u : BinaryTreeShape α) : HasAntipodalDescendants S u =
    (∃ v₁ ∈ leafFinset u, ∃ v₂ ∈ leafFinset u, AreAntipodalLeaves S v₁ v₂) := rfl
/-- Decidability of `HasAntipodalDescendants S`. -/
instance instDecidablePredHasAntipodalDescendants (S : BinaryTreeShape α) :
    DecidablePred (HasAntipodalDescendants S) := fun u ↦ inferInstanceAs
  (Decidable (∃ v₁ ∈ leafFinset u, ∃ v₂ ∈ leafFinset u, AreAntipodalLeaves S v₁ v₂))
theorem hasAntipodalDescendants_iff_areAntipodalLineages_self (S u : BinaryTreeShape α) :
    HasAntipodalDescendants S u ↔ AreAntipodalLineages S u u := .rfl
@[simp] theorem not_hasAntipodalDescendants_leaf_left (a : α) (u : BinaryTreeShape α) :
    ¬ HasAntipodalDescendants (.leaf a) u := by simp [HasAntipodalDescendants]
theorem HasAntipodalDescendants.mono {S u w : BinaryTreeShape α}
    (h : leafFinset u ⊆ leafFinset w) :
    HasAntipodalDescendants S u → HasAntipodalDescendants S w :=
  fun ⟨v₁, hv₁, v₂, hv₂, ha⟩ ↦ ⟨v₁, h hv₁, v₂, h hv₂, ha⟩
/-- A branch `.branch l r` has antipodal descendant leaves in `S` iff `l` or `r` has antipodal
descendants or the child lineages `l` and `r` are antipodal in `S`. -/
theorem hasAntipodalDescendants_branch_iff (S l r : BinaryTreeShape α) :
    HasAntipodalDescendants S (.branch l r) ↔
      HasAntipodalDescendants S l ∨ HasAntipodalDescendants S r ∨ AreAntipodalLineages S l r := by
  refine ⟨fun ⟨v₁, hv₁, v₂, hv₂, hant⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases mem_union.mp (leafFinset_branch l r ▸ hv₁) with h₁l | h₁r <;>
      rcases mem_union.mp (leafFinset_branch l r ▸ hv₂) with h₂l | h₂r
    exacts [.inl ⟨v₁, h₁l, v₂, h₂l, hant⟩, .inr (.inr ⟨v₁, h₁l, v₂, h₂r, hant⟩),
      .inr (.inr ⟨v₂, h₂l, v₁, h₁r, hant.symm⟩), .inr (.inl ⟨v₁, h₁r, v₂, h₂r, hant⟩)]
  · rcases h with hl | hr | ⟨v₁, hv₁, v₂, hv₂, hant⟩
    exacts [hl.mono (by simp), hr.mono (by simp), ⟨v₁, by simp [hv₁], v₂, by simp [hv₂], hant⟩]
theorem not_hasAntipodalDescendants_branch_iff {S_l S_r u : BinaryTreeShape α}
    (hS : IsLeafLabeledTree (.branch S_l S_r))
    (hsub : leafFinset u ⊆ leafFinset (.branch S_l S_r)) :
    ¬ HasAntipodalDescendants (.branch S_l S_r) u ↔
      leafFinset u ⊆ leafFinset S_l ∨ leafFinset u ⊆ leafFinset S_r := by
  rcases isLeafLabeledTree_branch.mp hS with ⟨_, _, hdisj⟩; rw [leafFinset_branch] at hsub
  refine ⟨fun hnot ↦ ?_, fun hor ⟨v₁, hv₁, v₂, hv₂, hant⟩ ↦ ?_⟩
  · by_contra! h
    rcases not_subset.mp h.1 with ⟨v₁, hv₁u, hv₁l⟩; rcases not_subset.mp h.2 with ⟨v₂, hv₂u, hv₂r⟩
    exact hnot ⟨v₁, hv₁u, v₂, hv₂u, (areAntipodalLeaves_branch S_l S_r v₁ v₂).mpr (.inr
      ⟨(mem_union.mp (hsub hv₁u)).resolve_left hv₁l,
        (mem_union.mp (hsub hv₂u)).resolve_right hv₂r⟩)⟩
  · rcases hor with hl | hr <;>
      rcases (areAntipodalLeaves_branch S_l S_r v₁ v₂).mp hant with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    exacts [Finset.disjoint_left.mp hdisj (hl hv₂) h₂, Finset.disjoint_left.mp hdisj (hl hv₁) h₁,
      Finset.disjoint_left.mp hdisj h₁ (hr hv₁), Finset.disjoint_left.mp hdisj h₂ (hr hv₂)]
theorem not_hasAntipodalDescendants_iff_exists_strictSubtree_superset {S u : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) (hsub : leafFinset u ⊆ leafFinset S) :
    ¬ HasAntipodalDescendants S u ↔ ∃ v ∈ (subtrees S).erase S, leafFinset u ⊆ leafFinset v := by
  rcases isBranch_iff_exists_branch.mp hB with ⟨S_l, S_r, rfl⟩
  rw [not_hasAntipodalDescendants_branch_iff hS hsub]; refine ⟨?_, fun ⟨v, hv, huv⟩ ↦ ?_⟩
  · rintro (hl | hr)
    exacts [⟨S_l, mem_erase.mpr ⟨fun h ↦ not_branch_mem_subtrees_left S_l S_r
      (h ▸ self_mem_subtrees S_l), by simp⟩, hl⟩, ⟨S_r, mem_erase.mpr ⟨fun h ↦
      not_branch_mem_subtrees_right S_l S_r (h ▸ self_mem_subtrees S_r), by simp⟩, hr⟩]
  · rcases mem_erase.mp hv with ⟨hne, hmem⟩
    simp only [subtrees_branch, mem_insert, hne, false_or, mem_union] at hmem
    exact hmem.elim (fun hvl ↦ .inl (huv.trans (leafFinset_subset_of_mem_subtrees hvl)))
      fun hvr ↦ .inr (huv.trans (leafFinset_subset_of_mem_subtrees hvr))
/-- Finite set of non-root internal subtrees of `G` without antipodal descendant leaves in `S`. -/
@[expose] def nonAntipodalInternalSubtrees (G S : BinaryTreeShape α) :
    Finset (BinaryTreeShape α) :=
  (nonRootInternalSubtrees G).filter (fun u ↦ ¬ HasAntipodalDescendants S u)
lemma nonAntipodalInternalSubtrees_def (G S : BinaryTreeShape α) :
    nonAntipodalInternalSubtrees G S =
      (nonRootInternalSubtrees G).filter (fun u ↦ ¬ HasAntipodalDescendants S u) := rfl
@[simp, grind =] theorem mem_nonAntipodalInternalSubtrees_iff {G S u : BinaryTreeShape α} :
    u ∈ nonAntipodalInternalSubtrees G S ↔
      u ∈ nonRootInternalSubtrees G ∧ ¬ HasAntipodalDescendants S u := mem_filter
theorem nonAntipodalInternalSubtrees_subset_nonRootInternalSubtrees (G S : BinaryTreeShape α) :
    nonAntipodalInternalSubtrees G S ⊆ nonRootInternalSubtrees G := filter_subset _ _
@[simp] theorem isCoalescenceIdeal_nonAntipodalInternalSubtrees (G S : BinaryTreeShape α) :
    IsCoalescenceIdeal G (nonAntipodalInternalSubtrees G S) :=
  ⟨nonAntipodalInternalSubtrees_subset_nonRootInternalSubtrees G S, fun u hu _ hw ↦ by
    rcases mem_nonAntipodalInternalSubtrees_iff.mp hu with ⟨hu_nr, hnot⟩
    have hsub := leafFinset_subset_of_mem_subtrees (internalSubtrees_subset_subtrees u hw)
    exact mem_nonAntipodalInternalSubtrees_iff.mpr
      ⟨internalSubtrees_subset_nonRootInternalSubtrees_of_mem hu_nr hw,
        fun h ↦ hnot (h.mono hsub)⟩⟩
@[simp] theorem nonAntipodalInternalSubtrees_self {G : BinaryTreeShape α}
    (hG : IsLeafLabeledTree G) :
    nonAntipodalInternalSubtrees G G = nonRootInternalSubtrees G := by
  rw [nonAntipodalInternalSubtrees_def, filter_eq_self]; intro u hu; cases G with
  | leaf _ => simp at hu
  | branch G_l G_r =>
    rw [not_hasAntipodalDescendants_branch_iff hG
      (leafFinset_subset_of_mem_subtrees (nonRootInternalSubtrees_subset_subtrees _ hu))]
    rcases mem_union.mp (nonRootInternalSubtrees_branch G_l G_r ▸ hu) with hl | hr
    exacts [.inl (leafFinset_subset_of_mem_subtrees (internalSubtrees_subset_subtrees G_l hl)),
      .inr (leafFinset_subset_of_mem_subtrees (internalSubtrees_subset_subtrees G_r hr))]

/-! ### 2. Containment $C(G, S) \subseteq C(G, G)$ -/
theorem coalescencesBelowNode_root_subset_nonAntipodalInternalSubtrees {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) (R : Realization G S) :
    coalescencesBelowNode S G R ⊆ nonAntipodalInternalSubtrees G S := by
  have hI := isCoalescenceIdeal_coalescencesBelowNode_root hm R
  rcases hasMatchingLabels_iff_leafFinset_eq.mp hm with ⟨_, hS, hleaf⟩
  intro u hu; refine mem_nonAntipodalInternalSubtrees_iff.mpr ⟨hI.1 hu, ?_⟩
  rw [mem_coalescencesBelowNode_iff] at hu; cases S with
  | leaf _ => simp at hu
  | branch _ _ =>
    exact (not_hasAntipodalDescendants_iff_exists_strictSubtree_superset hS (isBranch_branch ..)
      (hleaf ▸ leafFinset_subset_of_mem_subtrees (internalSubtrees_subset_subtrees G hu.1))).mpr
      ⟨R.host u, hu.2, R.leafFinset_subset u hu.1⟩
/-- For `(G, S)` with bijectively matching leaf labels, $C(G, S) \subseteq C(G, G)$. -/
theorem rootAncestralConfigs_subset_matchingAncestralConfigs {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) : rootAncestralConfigs G S ⊆ matchingAncestralConfigs G := by
  rcases hasMatchingLabels_iff_leafFinset_eq.mp hm with ⟨hG, _, hleaf⟩
  intro c hc; rcases mem_rootAncestralConfigs_iff.mp hc with ⟨hBS, R, rfl⟩
  exact (mem_matchingAncestralConfigs_iff hG).mpr ⟨hm.isBranch_iff.mpr hBS,
    coalescencesBelowNode S G R, isCoalescenceIdeal_coalescencesBelowNode_root hm R,
    nodeConfig_root_eq_configOfCoalescences hleaf.le R⟩
/-- For `(G, S)` with bijectively matching leaf labels, $c(G, S) \le c(G, G)$. -/
theorem numRootAncestralConfigs_le_numMatchingAncestralConfigs {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) : numRootAncestralConfigs G S ≤ numMatchingAncestralConfigs G :=
  card_le_card (rootAncestralConfigs_subset_matchingAncestralConfigs hm)

/-! ### 3. Sublattice Structure of $C(G, S)$ and Hasse Digraph Characterization -/
/-- Unique maximal root configuration $\mathbf{c} \in C(G, G)$ in which all non-antipodal internal
nodes of `G` with respect to `S`, and only those nodes, have coalesced. -/
@[expose] def maxNonmatchingConfig (G S : BinaryTreeShape α) : Finset (BinaryTreeShape α) :=
  configOfCoalescences G (nonAntipodalInternalSubtrees G S)
lemma maxNonmatchingConfig_def (G S : BinaryTreeShape α) :
    maxNonmatchingConfig G S = configOfCoalescences G (nonAntipodalInternalSubtrees G S) := rfl
@[simp] theorem coalescencesOfConfig_maxNonmatchingConfig (G S : BinaryTreeShape α) :
    coalescencesOfConfig (maxNonmatchingConfig G S) = nonAntipodalInternalSubtrees G S :=
  coalescencesOfConfig_configOfCoalescences (isCoalescenceIdeal_nonAntipodalInternalSubtrees G S)
@[simp] theorem maxNonmatchingConfig_self {G : BinaryTreeShape α} (hG : IsLeafLabeledTree G) :
    maxNonmatchingConfig G G = maxConfig G := by
  rw [maxNonmatchingConfig_def, maxConfig_def, nonAntipodalInternalSubtrees_self hG]
theorem maxNonmatchingConfig_mem_matchingAncestralConfigs_of_isBranch_left
    {G : BinaryTreeShape α} (S : BinaryTreeShape α) (hG : IsLeafLabeledTree G)
    (hBG : IsBranch G) : maxNonmatchingConfig G S ∈ matchingAncestralConfigs G :=
  (mem_matchingAncestralConfigs_iff hG).mpr ⟨hBG, nonAntipodalInternalSubtrees G S,
    isCoalescenceIdeal_nonAntipodalInternalSubtrees G S, rfl⟩
theorem maxNonmatchingConfig_mem_matchingAncestralConfigs {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) :
    maxNonmatchingConfig G S ∈ matchingAncestralConfigs G :=
  maxNonmatchingConfig_mem_matchingAncestralConfigs_of_isBranch_left S hm.1
    (hm.isBranch_iff.mpr hBS)
/-- Uniqueness of $\mathbf{c}$ in $C(G, G)$ specified by `nonAntipodalInternalSubtrees G S`. -/
theorem existsUnique_maxNonmatchingConfig {G : BinaryTreeShape α} (S : BinaryTreeShape α)
    (hG : IsLeafLabeledTree G) (hBG : IsBranch G) : ∃! c, c ∈ matchingAncestralConfigs G ∧
      coalescencesOfConfig c = nonAntipodalInternalSubtrees G S := by
  refine ⟨maxNonmatchingConfig G S,
    ⟨maxNonmatchingConfig_mem_matchingAncestralConfigs_of_isBranch_left S hG hBG,
      coalescencesOfConfig_maxNonmatchingConfig G S⟩, fun c ⟨hc_mem, hc_coal⟩ ↦ ?_⟩
  have hcfg := configOfCoalescences_coalescencesOfConfig hG ⟨c, hc_mem⟩
  rw [hc_coal] at hcfg; exact hcfg.symm
section RealizationBranch
variable {G S_l S_r : BinaryTreeShape α}
private theorem leafFinset_subset_or_of_mem_nonAntipodal
    (hm : HasMatchingLabels G (.branch S_l S_r)) {u : BinaryTreeShape α}
    (hu : u ∈ nonAntipodalInternalSubtrees G (.branch S_l S_r)) :
    leafFinset u ⊆ leafFinset S_l ∨ leafFinset u ⊆ leafFinset S_r := by
  rcases hasMatchingLabels_iff_leafFinset_eq.mp hm with ⟨_, hS, hleaf⟩
  rcases mem_nonAntipodalInternalSubtrees_iff.mp hu with ⟨huG, hnot⟩
  have hsub := leafFinset_subset_of_mem_subtrees (nonRootInternalSubtrees_subset_subtrees G huG)
  exact (not_hasAntipodalDescendants_branch_iff hS (hleaf ▸ hsub)).mp hnot
/-- Canonical realization of `G` in `.branch S_l S_r` for `I ⊆ nonAntipodalInternalSubtrees`. -/
def realizationOfNonAntipodalIdeal (hm : HasMatchingLabels G (.branch S_l S_r))
    {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal G I)
    (hsub : I ⊆ nonAntipodalInternalSubtrees G (.branch S_l S_r)) :
    Realization G (.branch S_l S_r) where
  host u := if u ∈ I then if leafFinset u ⊆ leafFinset S_l then S_l else S_r else .branch S_l S_r
  host_mem u _ := by split_ifs <;> simp
  leafFinset_subset u hu := by
    by_cases huI : u ∈ I
    · have hor := leafFinset_subset_or_of_mem_nonAntipodal hm (hsub huI)
      simp only [huI, ↓reduceIte]; split_ifs with hl; exacts [hl, hor.resolve_left hl]
    · simp only [huI, ↓reduceIte]; exact (hasMatchingLabels_iff_leafFinset_eq.mp hm).2.2 ▸
        leafFinset_subset_of_mem_subtrees (internalSubtrees_subset_subtrees G hu)
  host_mono u₁ _ u₂ _ hu₁₂ := by
    rcases isLeafLabeledTree_branch.mp hm.2.1 with ⟨_, _, hdisj⟩
    by_cases h2 : u₂ ∈ I
    · have h1 : u₁ ∈ I := hI.2 u₂ h2 hu₁₂
      have hsub₁₂ := leafFinset_subset_of_mem_subtrees (internalSubtrees_subset_subtrees u₂ hu₁₂)
      simp only [h1, h2, ↓reduceIte]; by_cases hl₂ : leafFinset u₂ ⊆ leafFinset S_l
      · simp [hsub₁₂.trans hl₂, hl₂]
      · have hr₂ := (leafFinset_subset_or_of_mem_nonAntipodal hm (hsub h2)).resolve_left hl₂
        have hl₁ : ¬ leafFinset u₁ ⊆ leafFinset S_l := fun hsub_l ↦
          let ⟨a, ha⟩ := leafFinset_nonempty u₁
          Finset.disjoint_left.mp hdisj (hsub_l ha) (hsub₁₂.trans hr₂ ha)
        simp [hl₁, hl₂]
    · simp only [h2, ↓reduceIte]; split_ifs <;> simp
@[simp] theorem coalescencesBelowNode_realizationOfNonAntipodalIdeal
    (hm : HasMatchingLabels G (.branch S_l S_r)) {I : Finset (BinaryTreeShape α)}
    (hI : IsCoalescenceIdeal G I) (hsub : I ⊆ nonAntipodalInternalSubtrees G (.branch S_l S_r)) :
    coalescencesBelowNode (.branch S_l S_r) G
      (realizationOfNonAntipodalIdeal hm hI hsub) = I := by
  have hne_l : S_l ≠ .branch S_l S_r :=
    fun h ↦ not_branch_mem_subtrees_left S_l S_r (h ▸ self_mem_subtrees S_l)
  have hne_r : S_r ≠ .branch S_l S_r :=
    fun h ↦ not_branch_mem_subtrees_right S_l S_r (h ▸ self_mem_subtrees S_r)
  ext u; simp only [mem_coalescencesBelowNode_iff, realizationOfNonAntipodalIdeal, mem_erase]
  refine ⟨fun ⟨_, hne, _⟩ ↦ by by_contra hnot; simp [hnot] at hne, fun huI ↦
    ⟨nonRootInternalSubtrees_subset_internalSubtrees G (hI.1 huI), ?_⟩⟩
  simp only [huI, ↓reduceIte]; split_ifs <;> simp [hne_l, hne_r]
@[simp] theorem nodeConfig_root_realizationOfNonAntipodalIdeal
    (hm : HasMatchingLabels G (.branch S_l S_r)) {I : Finset (BinaryTreeShape α)}
    (hI : IsCoalescenceIdeal G I) (hsub : I ⊆ nonAntipodalInternalSubtrees G (.branch S_l S_r)) :
    nodeConfig (.branch S_l S_r) G (realizationOfNonAntipodalIdeal hm hI hsub) =
      configOfCoalescences G I := by
  rw [nodeConfig_root_eq_configOfCoalescences (hasMatchingLabels_iff_leafFinset_eq.mp hm).2.2.le,
    coalescencesBelowNode_realizationOfNonAntipodalIdeal]
end RealizationBranch
section Sublattice
variable {G S : BinaryTreeShape α}
theorem mem_rootAncestralConfigs_iff_isCoalescenceIdeal_subset (hm : HasMatchingLabels G S)
    {c : Finset (BinaryTreeShape α)} : c ∈ rootAncestralConfigs G S ↔ IsBranch S ∧
      ∃ I, IsCoalescenceIdeal G I ∧ I ⊆ nonAntipodalInternalSubtrees G S ∧
        c = configOfCoalescences G I := by
  have hleaf := (hasMatchingLabels_iff_leafFinset_eq.mp hm).2.2
  rw [mem_rootAncestralConfigs_iff]; refine and_congr_right fun hBS ↦ ⟨fun ⟨R, hR⟩ ↦ ?_, ?_⟩
  · exact ⟨coalescencesBelowNode S G R, isCoalescenceIdeal_coalescencesBelowNode_root hm R,
      coalescencesBelowNode_root_subset_nonAntipodalInternalSubtrees hm R,
      hR ▸ nodeConfig_root_eq_configOfCoalescences hleaf.le R⟩
  · rintro ⟨I, hI, hsub, rfl⟩; rcases isBranch_iff_exists_branch.mp hBS with ⟨S_l, S_r, rfl⟩
    exact ⟨realizationOfNonAntipodalIdeal hm hI hsub,
      nodeConfig_root_realizationOfNonAntipodalIdeal hm hI hsub⟩
@[simp] theorem maxNonmatchingConfig_mem_rootAncestralConfigs (hm : HasMatchingLabels G S)
    (hBS : IsBranch S) : maxNonmatchingConfig G S ∈ rootAncestralConfigs G S :=
  (mem_rootAncestralConfigs_iff_isCoalescenceIdeal_subset hm).mpr
    ⟨hBS, _, isCoalescenceIdeal_nonAntipodalInternalSubtrees G S, Subset.rfl, rfl⟩
@[simp] theorem minConfig_mem_rootAncestralConfigs (hm : HasMatchingLabels G S)
    (hBS : IsBranch S) : minConfig G ∈ rootAncestralConfigs G S :=
  (mem_rootAncestralConfigs_iff_isCoalescenceIdeal_subset hm).mpr
    ⟨hBS, ∅, isCoalescenceIdeal_empty G, empty_subset _, (configOfCoalescences_empty G).symm⟩
theorem mem_rootAncestralConfigs_iff_mem_matching_and_configLe_maxNonmatchingConfig
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) {c : Finset (BinaryTreeShape α)} :
    c ∈ rootAncestralConfigs G S ↔
      c ∈ matchingAncestralConfigs G ∧ ConfigLe G c (maxNonmatchingConfig G S) := by
  have hG := hm.1; have hBG := hm.isBranch_iff.mpr hBS
  rw [mem_rootAncestralConfigs_iff_isCoalescenceIdeal_subset hm,
    mem_matchingAncestralConfigs_iff hG]; simp only [hBS, hBG, true_and]; refine ⟨?_, ?_⟩
  · rintro ⟨I, hI, hsub, rfl⟩; exact ⟨⟨I, hI, rfl⟩, (configLe_configOfCoalescences_iff hG hI
      (isCoalescenceIdeal_nonAntipodalInternalSubtrees G S)).mpr hsub⟩
  · rintro ⟨⟨I, hI, rfl⟩, hle⟩; exact ⟨I, hI, (configLe_configOfCoalescences_iff hG hI
      (isCoalescenceIdeal_nonAntipodalInternalSubtrees G S)).mp hle, rfl⟩
theorem mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig (hm : HasMatchingLabels G S)
    (hBS : IsBranch S) {c : Finset (BinaryTreeShape α)} : c ∈ rootAncestralConfigs G S ↔
      ConfigLe G (minConfig G) c ∧ ConfigLe G c (maxNonmatchingConfig G S) := by
  have hG := hm.1; have hBG := hm.isBranch_iff.mpr hBS
  rw [mem_rootAncestralConfigs_iff_mem_matching_and_configLe_maxNonmatchingConfig hm hBS]
  refine and_congr_left fun _ ↦ ⟨fun hc ↦ (instBoundedOrderRootConfig hG hBG).bot_le ⟨c, hc⟩, ?_⟩
  intro hle; rw [minConfig_def, ← configOfCoalescences_empty G] at hle
  rcases isCoalescenceIdeal_and_subset_of_configLe hG (isCoalescenceIdeal_empty G) hle with
    ⟨I, hI, _, rfl⟩
  exact (mem_matchingAncestralConfigs_iff hG).mpr ⟨hBG, I, hI, rfl⟩
theorem rootAncestralConfigs_eq_interval (hm : HasMatchingLabels G S) (hBS : IsBranch S) :
    rootAncestralConfigs G S = (matchingAncestralConfigs G).filter
      (fun c ↦ ConfigLe G (minConfig G) c ∧ ConfigLe G c (maxNonmatchingConfig G S)) := by
  ext c; rw [mem_filter, mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS]
  exact ⟨fun h ↦ ⟨rootAncestralConfigs_subset_matchingAncestralConfigs hm
    ((mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS).mpr h), h⟩, And.right⟩
theorem mem_rootAncestralConfigs_and_coalescesStep_iff (hm : HasMatchingLabels G S)
    (hBS : IsBranch S) {a b : Finset (BinaryTreeShape α)} :
    (a ∈ rootAncestralConfigs G S ∧ b ∈ rootAncestralConfigs G S ∧ CoalescesStep G a b) ↔
      (ConfigLe G (minConfig G) a ∧ CoalescesStep G a b ∧
        ConfigLe G b (maxNonmatchingConfig G S)) := by
  simp only [mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS]
  exact ⟨fun ⟨⟨h₁, _⟩, ⟨_, h₂⟩, hs⟩ ↦ ⟨h₁, hs, h₂⟩, fun ⟨h₁, hs, h₂⟩ ↦
    ⟨⟨h₁, (ReflTransGen.single hs).trans h₂⟩, ⟨h₁.trans (ReflTransGen.single hs), h₂⟩, hs⟩⟩
private theorem rootConfig_mem_rootAncestralConfigs_iff (hm : HasMatchingLabels G S)
    (hBS : IsBranch S) (x : RootConfig G) : x.val ∈ rootAncestralConfigs G S ↔
      coalescencesOfConfig x.val ⊆ nonAntipodalInternalSubtrees G S := by
  rw [mem_rootAncestralConfigs_iff_mem_matching_and_configLe_maxNonmatchingConfig hm hBS,
    and_iff_right x.property, ← rootConfig_le_iff x
      ⟨maxNonmatchingConfig G S, maxNonmatchingConfig_mem_matchingAncestralConfigs hm hBS⟩,
    rootConfig_le_iff_coalescencesOfConfig_subset hm.1, coalescencesOfConfig_maxNonmatchingConfig]
theorem rootConfig_sup_mem_rootAncestralConfigs (hm : HasMatchingLabels G S) (hBS : IsBranch S)
    (x y : RootConfig G) (hx : x.val ∈ rootAncestralConfigs G S)
    (hy : y.val ∈ rootAncestralConfigs G S) :
    (RootConfig.sup hm.1 (hm.isBranch_iff.mpr hBS) x y).val ∈ rootAncestralConfigs G S := by
  rw [rootConfig_mem_rootAncestralConfigs_iff hm hBS] at hx hy ⊢
  rw [coalescencesOfConfig_rootConfig_sup]; exact union_subset hx hy
theorem rootConfig_inf_mem_rootAncestralConfigs (hm : HasMatchingLabels G S) (hBS : IsBranch S)
    (x y : RootConfig G) (hx : x.val ∈ rootAncestralConfigs G S) :
    (RootConfig.inf hm.1 (hm.isBranch_iff.mpr hBS) x y).val ∈ rootAncestralConfigs G S := by
  rw [rootConfig_mem_rootAncestralConfigs_iff hm hBS] at hx ⊢
  rw [coalescencesOfConfig_rootConfig_inf]; exact inter_subset_left.trans hx
theorem rootAncestralConfigs_eq_image_filter_coalescenceIdeals (hm : HasMatchingLabels G S)
    (hBS : IsBranch S) : rootAncestralConfigs G S = ((coalescenceIdeals G).filter
      (fun I ↦ I ⊆ nonAntipodalInternalSubtrees G S)).image (configOfCoalescences G) := by
  ext c; simp only [mem_rootAncestralConfigs_iff_isCoalescenceIdeal_subset hm, hBS, true_and,
    mem_image, mem_filter, mem_coalescenceIdeals_iff]; tauto
theorem numRootAncestralConfigs_eq_card_filter_coalescenceIdeals (hm : HasMatchingLabels G S)
    (hBS : IsBranch S) : numRootAncestralConfigs G S =
      ((coalescenceIdeals G).filter (fun I ↦ I ⊆ nonAntipodalInternalSubtrees G S)).card := by
  rw [numRootAncestralConfigs_def,
    rootAncestralConfigs_eq_image_filter_coalescenceIdeals hm hBS, card_image_of_injOn]
  exact fun _ h₁ _ h₂ ↦ configOfCoalescences_injOn G
    (mem_coalescenceIdeals_iff.mp (mem_filter.mp h₁).1)
    (mem_coalescenceIdeals_iff.mp (mem_filter.mp h₂).1)
end Sublattice
/-- Carrier type of root ancestral configurations $C(G, S)$ equipped with `ConfigLe G`. -/
@[expose] def NonmatchingRootConfig (G S : BinaryTreeShape α) : Type _ :=
  {c : Finset (BinaryTreeShape α) // c ∈ rootAncestralConfigs G S}
/-- Decidable equality on `NonmatchingRootConfig G S`. -/
instance instDecidableEqNonmatchingRootConfig (G S : BinaryTreeShape α) :
    DecidableEq (NonmatchingRootConfig G S) :=
  inferInstanceAs (DecidableEq {c // c ∈ rootAncestralConfigs G S})
/-- Finite type instance on `NonmatchingRootConfig G S`. -/
noncomputable instance instFintypeNonmatchingRootConfig (G S : BinaryTreeShape α) :
    Fintype (NonmatchingRootConfig G S) :=
  inferInstanceAs (Fintype {c // c ∈ rootAncestralConfigs G S})
/-- Coalescence partial order on `NonmatchingRootConfig G S` induced by `ConfigLe G`. -/
instance instPartialOrderNonmatchingRootConfig (G S : BinaryTreeShape α) :
    PartialOrder (NonmatchingRootConfig G S) where
  le x y := ConfigLe G x.val y.val
  le_refl x := ConfigLe.refl G x.val; le_trans _ _ _ := ConfigLe.trans
  le_antisymm _ _ h1 h2 := Subtype.ext (ConfigLe.antisymm h1 h2)
theorem nonmatchingRootConfig_le_iff {G S : BinaryTreeShape α}
    (x y : NonmatchingRootConfig G S) : x ≤ y ↔ ConfigLe G x.val y.val := .rfl
namespace NonmatchingRootConfig
variable {G S : BinaryTreeShape α}
/-- Underlying finite set of lineages of a nonmatching root configuration. -/
@[expose] def val (x : NonmatchingRootConfig G S) : Finset (BinaryTreeShape α) := Subtype.val x
theorem property (x : NonmatchingRootConfig G S) : x.val ∈ rootAncestralConfigs G S := x.2
@[ext] theorem ext {x y : NonmatchingRootConfig G S} (h : x.val = y.val) : x = y := Subtype.ext h
/-- Canonical order embedding $C(G, S) \hookrightarrow C(G, G)$ into `RootConfig G`. -/
def toRootConfig (hm : HasMatchingLabels G S) : NonmatchingRootConfig G S ↪o RootConfig G where
  toFun x := ⟨x.val, rootAncestralConfigs_subset_matchingAncestralConfigs hm x.property⟩
  inj' _ _ h := ext (congrArg RootConfig.val h); map_rel_iff' := .rfl
@[simp] theorem toRootConfig_val (hm : HasMatchingLabels G S) (x : NonmatchingRootConfig G S) :
    (toRootConfig hm x).val = x.val := by rfl
/-- Binary join on `NonmatchingRootConfig G S` inherited from `RootConfig G`. -/
noncomputable def sup (hm : HasMatchingLabels G S) (hBS : IsBranch S)
    (x y : NonmatchingRootConfig G S) : NonmatchingRootConfig G S :=
  ⟨(RootConfig.sup hm.1 (hm.isBranch_iff.mpr hBS) (toRootConfig hm x) (toRootConfig hm y)).val,
    rootConfig_sup_mem_rootAncestralConfigs hm hBS _ _ x.property y.property⟩
/-- Binary meet on `NonmatchingRootConfig G S` inherited from `RootConfig G`. -/
noncomputable def inf (hm : HasMatchingLabels G S) (hBS : IsBranch S)
    (x y : NonmatchingRootConfig G S) : NonmatchingRootConfig G S :=
  ⟨(RootConfig.inf hm.1 (hm.isBranch_iff.mpr hBS) (toRootConfig hm x) (toRootConfig hm y)).val,
    rootConfig_inf_mem_rootAncestralConfigs hm hBS _ _ x.property⟩
@[simp] theorem toRootConfig_sup (hm : HasMatchingLabels G S) (hBS : IsBranch S)
    (x y : NonmatchingRootConfig G S) : toRootConfig hm (sup hm hBS x y) = RootConfig.sup hm.1
      (hm.isBranch_iff.mpr hBS) (toRootConfig hm x) (toRootConfig hm y) := by rfl
@[simp] theorem toRootConfig_inf (hm : HasMatchingLabels G S) (hBS : IsBranch S)
    (x y : NonmatchingRootConfig G S) : toRootConfig hm (inf hm hBS x y) = RootConfig.inf hm.1
      (hm.isBranch_iff.mpr hBS) (toRootConfig hm x) (toRootConfig hm y) := by rfl
theorem toRootConfig_covBy_iff (hm : HasMatchingLabels G S) (x y : NonmatchingRootConfig G S) :
    toRootConfig hm x ⋖ toRootConfig hm y ↔ x ⋖ y := by
  let e := toRootConfig hm
  refine ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.lt, fun _ h₁ h₂ ↦ h.2 (e.lt_iff_lt.mpr h₁)
    (e.lt_iff_lt.mpr h₂)⟩, fun h ↦ ⟨e.lt_iff_lt.mpr h.lt, fun w hxw hwy ↦ ?_⟩⟩
  have hBS := (mem_rootAncestralConfigs_iff.mp y.property).1
  have hy := ((mem_rootAncestralConfigs_iff_mem_matching_and_configLe_maxNonmatchingConfig hm
    hBS).mp y.property).2
  exact @h.2 ⟨w.val, (mem_rootAncestralConfigs_iff_mem_matching_and_configLe_maxNonmatchingConfig
    hm hBS).mpr ⟨w.property, ConfigLe.trans hwy.le hy⟩⟩ hxw hwy
end NonmatchingRootConfig
section LatticeDigraphAndPaths
variable {G S : BinaryTreeShape α}
/-- Bounded order on `NonmatchingRootConfig G S` with least `minConfig` and top $\mathbf{c}$. -/
@[instance_reducible] noncomputable def instBoundedOrderNonmatchingRootConfig
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) :
    BoundedOrder (NonmatchingRootConfig G S) where
  bot := ⟨minConfig G, minConfig_mem_rootAncestralConfigs hm hBS⟩
  bot_le x :=
    ((mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS).mp x.property).1
  top := ⟨maxNonmatchingConfig G S, maxNonmatchingConfig_mem_rootAncestralConfigs hm hBS⟩
  le_top x :=
    ((mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS).mp x.property).2
/-- Distributive lattice structure on `NonmatchingRootConfig G S` from `RootConfig G`. -/
@[instance_reducible] noncomputable def instDistribLatticeNonmatchingRootConfig
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) :
    DistribLattice (NonmatchingRootConfig G S) :=
  let L := instDistribLatticeRootConfig hm.1 (hm.isBranch_iff.mpr hBS)
  let e := NonmatchingRootConfig.toRootConfig hm
  { sup := NonmatchingRootConfig.sup hm hBS
    le_sup_left x y := e.le_iff_le.mp (L.le_sup_left (e x) (e y))
    le_sup_right x y := e.le_iff_le.mp (L.le_sup_right (e x) (e y))
    sup_le _ _ _ a b := e.le_iff_le.mp (L.sup_le _ _ _ (e.le_iff_le.mpr a) (e.le_iff_le.mpr b))
    inf := NonmatchingRootConfig.inf hm hBS
    inf_le_left x y := e.le_iff_le.mp (L.inf_le_left (e x) (e y))
    inf_le_right x y := e.le_iff_le.mp (L.inf_le_right (e x) (e y))
    le_inf _ _ _ a b := e.le_iff_le.mp (L.le_inf _ _ _ (e.le_iff_le.mpr a) (e.le_iff_le.mpr b))
    le_sup_inf x y z := e.le_iff_le.mp (L.le_sup_inf (e x) (e y) (e z)) }
/-- Lattice structure on `NonmatchingRootConfig G S` restricted from `RootConfig G`. -/
@[instance_reducible] noncomputable def instLatticeNonmatchingRootConfig
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) : Lattice (NonmatchingRootConfig G S) :=
  (instDistribLatticeNonmatchingRootConfig hm hBS).toLattice
/-- The Hasse digraph $D(G, S)$ associated with `NonmatchingRootConfig G S`. -/
@[expose] def nonmatchingDigraph (G S : BinaryTreeShape α) :
    Digraph (NonmatchingRootConfig G S) := hasseDigraph (NonmatchingRootConfig G S)
lemma nonmatchingDigraph_def (G S : BinaryTreeShape α) :
    nonmatchingDigraph G S = hasseDigraph (NonmatchingRootConfig G S) := rfl
@[simp, grind =] theorem nonmatchingDigraph_adj (x y : NonmatchingRootConfig G S) :
    (nonmatchingDigraph G S).Adj x y ↔ x ⋖ y := .rfl
/-- Canonical Hasse digraph embedding $D(G, S) \hookrightarrow D(G, G)$. -/
def nonmatchingDigraphEmbedding (hmatch : HasMatchingLabels G S) :
    (nonmatchingDigraph G S).Embedding (treeDigraph G) where
  toEmbedding := (NonmatchingRootConfig.toRootConfig hmatch).toEmbedding
  map_rel_iff' {x y} := NonmatchingRootConfig.toRootConfig_covBy_iff hmatch x y
@[simp] theorem nonmatchingDigraphEmbedding_apply (hm : HasMatchingLabels G S)
    (x : NonmatchingRootConfig G S) :
    nonmatchingDigraphEmbedding hm x = NonmatchingRootConfig.toRootConfig hm x := by rfl
private theorem isChain_bounds_of_treeDigraph : ∀ {vs : List (RootConfig G)} {x y : RootConfig G},
    vs.IsChain (treeDigraph G).Adj → vs.head? = some x → vs.getLast? = some y →
      x ≤ y ∧ ∀ z ∈ vs, x ≤ z ∧ z ≤ y
  | [], _, _, _, hh, _ => by simp at hh
  | [_], _, _, _, hh, hl => by
    obtain rfl := Option.some.inj hh; obtain rfl := Option.some.inj hl
    exact ⟨le_rfl, fun _ hz ↦ by obtain rfl := List.mem_singleton.mp hz; exact ⟨le_rfl, le_rfl⟩⟩
  | _ :: _ :: _, _, _, hc, hh, hl => by
    obtain rfl := Option.some.inj hh; rcases List.isChain_cons_cons.mp hc with ⟨huv, hr⟩
    rcases isChain_bounds_of_treeDigraph hr rfl hl with ⟨hvy, hm⟩
    exact ⟨huv.le.trans hvy, fun z hz ↦ (List.mem_cons.mp hz).elim
      (fun h ↦ h.symm ▸ ⟨le_rfl, huv.le.trans hvy⟩)
      fun hz' ↦ ⟨huv.le.trans (hm z hz').1, (hm z hz').2⟩⟩
private theorem isChain_split_iff {V : Type*} {R : V → V → Prop} : ∀ {l₁ l₂ : List V} {x : V},
    (l₁ ++ x :: l₂).IsChain R ↔ (l₁ ++ [x]).IsChain R ∧ (x :: l₂).IsChain R
  | [], _, _ => by simp
  | [_], _, _ => by simp [List.isChain_cons_cons]
  | a :: b :: t, l₂, x => by
    have ih := isChain_split_iff (R := R) (l₁ := b :: t) (l₂ := l₂) (x := x)
    simpa only [List.cons_append, List.isChain_cons_cons, and_assoc] using
      and_congr_right fun _ ↦ ih
private theorem exists_append_singleton_of_getLast? {V : Type*} : ∀ {vs : List V} {x : V},
    vs.getLast? = some x → ∃ l, vs = l ++ [x]
  | [], _, h => by simp at h
  | [_], _, h => ⟨[], by simpa using h⟩
  | a :: b :: t, _, h =>
    let ⟨l, hl⟩ := exists_append_singleton_of_getLast? (vs := b :: t) h; ⟨a :: l, by simp [hl]⟩
private theorem exists_cons_chain_of_le (hG : IsLeafLabeledTree G) (x y : RootConfig G)
    (hle : x ≤ y) : ∃ r, (x :: r).IsChain (treeDigraph G).Adj ∧ (x :: r).getLast? = some y := by
  change Relation.ReflTransGen (CoalescesStep G) x.val y.val at hle
  generalize ha : x.val = a at hle
  induction hle using Relation.ReflTransGen.head_induction_on generalizing x with
  | refl => obtain rfl := RootConfig.ext ha; exact ⟨[], .singleton x, rfl⟩
  | @head a w hstep _ ih =>
    subst ha; have hBG := ((mem_matchingAncestralConfigs_iff hG).mp x.property).1
    have hle_w : ConfigLe G (configOfCoalescences G (coalescencesOfConfig x.val)) w :=
      (configOfCoalescences_coalescencesOfConfig hG x).symm ▸ .single hstep
    rcases isCoalescenceIdeal_and_subset_of_configLe hG
      (isCoalescenceIdeal_coalescencesOfConfig hG x) hle_w with ⟨I₂, hI₂, _, rfl⟩
    let z : RootConfig G := ⟨_, (mem_matchingAncestralConfigs_iff hG).mpr ⟨hBG, I₂, hI₂, rfl⟩⟩
    rcases ih z rfl with ⟨r, hc, hl⟩
    exact ⟨z :: r,
      List.isChain_cons_cons.mpr ⟨(covBy_iff_coalescesStep hG x z).mpr hstep, hc⟩, hl⟩
/-- Under `IsLeafLabeledTree G`, `x ≤ y` iff `treeDigraph G` has a path from `x` to `y`. -/
theorem rootConfig_le_iff_exists_isChain (hG : IsLeafLabeledTree G) (x y : RootConfig G) :
    x ≤ y ↔ ∃ vs : List (RootConfig G),
      vs.IsChain (treeDigraph G).Adj ∧ vs.head? = some x ∧ vs.getLast? = some y :=
  ⟨fun h ↦ let ⟨r, hc, hl⟩ := exists_cons_chain_of_le hG x y h; ⟨x :: r, hc, rfl, hl⟩,
    fun ⟨_, hc, hh, hl⟩ ↦ (isChain_bounds_of_treeDigraph hc hh hl).1⟩
/-- Directed-path vertex characterization of $D(G, S)$ inside $D(G, G)$. -/
theorem mem_rootAncestralConfigs_iff_exists_isChain (hm : HasMatchingLabels G S)
    (hBS : IsBranch S) (x : RootConfig G) : x.val ∈ rootAncestralConfigs G S ↔
      ∃ vs : List (RootConfig G), vs.IsChain (treeDigraph G).Adj ∧ vs.head? = some ⟨minConfig G,
        minConfig_mem_matchingAncestralConfigs hm.1 (hm.isBranch_iff.mpr hBS)⟩ ∧
      vs.getLast? = some ⟨maxNonmatchingConfig G S,
        maxNonmatchingConfig_mem_matchingAncestralConfigs hm hBS⟩ ∧ x ∈ vs := by
  let z₀ : RootConfig G :=
    ⟨minConfig G, minConfig_mem_matchingAncestralConfigs hm.1 (hm.isBranch_iff.mpr hBS)⟩
  let z₁ : RootConfig G := ⟨_, maxNonmatchingConfig_mem_matchingAncestralConfigs hm hBS⟩
  rw [mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS]
  refine ⟨fun ⟨h₀, h₁⟩ ↦ ?_,
    fun ⟨_, hc, hh, hl, hx⟩ ↦ (isChain_bounds_of_treeDigraph hc hh hl).2 x hx⟩
  rcases (rootConfig_le_iff_exists_isChain hm.1 z₀ x).mp h₀ with ⟨vs₁, hc₁, hh₁, hl₁⟩
  rcases exists_append_singleton_of_getLast? hl₁ with ⟨l₁, rfl⟩
  rcases exists_cons_chain_of_le hm.1 x z₁ h₁ with ⟨r₂, hc₂, hl₂⟩
  exact ⟨l₁ ++ x :: r₂, isChain_split_iff.mpr ⟨hc₁, hc₂⟩, by cases l₁ <;> exact hh₁,
    by rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)], by simp⟩
/-- Directed-path edge characterization of $D(G, S)$ inside $D(G, G)$. -/
theorem mem_rootAncestralConfigs_and_treeDigraph_adj_iff_exists_isChain
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) (x y : RootConfig G) :
    (x.val ∈ rootAncestralConfigs G S ∧ y.val ∈ rootAncestralConfigs G S ∧
        (treeDigraph G).Adj x y) ↔ ∃ vs : List (RootConfig G), vs.IsChain (treeDigraph G).Adj ∧
        vs.head? = some ⟨minConfig G,
          minConfig_mem_matchingAncestralConfigs hm.1 (hm.isBranch_iff.mpr hBS)⟩ ∧
        vs.getLast? = some ⟨maxNonmatchingConfig G S,
          maxNonmatchingConfig_mem_matchingAncestralConfigs hm hBS⟩ ∧
        ∃ l₁ l₂, vs = l₁ ++ x :: y :: l₂ := by
  let z₀ : RootConfig G :=
    ⟨minConfig G, minConfig_mem_matchingAncestralConfigs hm.1 (hm.isBranch_iff.mpr hBS)⟩
  let z₁ : RootConfig G := ⟨_, maxNonmatchingConfig_mem_matchingAncestralConfigs hm hBS⟩
  refine ⟨fun ⟨hx, hy, hadj⟩ ↦ ?_, fun ⟨vs, hc, hh, hl, l₁, l₂, hvs⟩ ↦ ?_⟩
  · rcases (rootConfig_le_iff_exists_isChain hm.1 z₀ x).mp
      ((mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS).mp hx).1 with
      ⟨vs₁, hc₁, hh₁, hl₁⟩
    rcases exists_append_singleton_of_getLast? hl₁ with ⟨l₁, rfl⟩
    rcases exists_cons_chain_of_le hm.1 y z₁
      ((mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS).mp hy).2 with
      ⟨l₂, hc₂, hl₂⟩
    exact ⟨l₁ ++ x :: y :: l₂, isChain_split_iff.mpr ⟨hc₁, List.isChain_cons_cons.mpr ⟨hadj,
      hc₂⟩⟩, by cases l₁ <;> exact hh₁,
      by rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)], l₁, l₂, rfl⟩
  · have hb := (isChain_bounds_of_treeDigraph hc hh hl).2
    have hmem {c} := mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS (c := c)
    exact ⟨hmem.mpr (hb x (by simp [hvs])), hmem.mpr (hb y (by simp [hvs])),
      (List.isChain_cons_cons.mp (isChain_split_iff.mp (hvs ▸ hc)).2).1⟩
end LatticeDigraphAndPaths

/-! ### 4. Concrete 8-Leaf Nonmatching Bicaterpillar Pair -/

/-- Left 4-leaf caterpillar subtree $(((0, 1), 2), 3)$ of $G = \mathcal{C}_{4,4}$. -/
@[expose] def fig15LeftSubtree : BinaryTreeShape ℕ :=
  .branch (.branch (.branch (.leaf 0) (.leaf 1)) (.leaf 2)) (.leaf 3)
/-- Cherry $(6, 7)$ in the right subtree of $G = \mathcal{C}_{4,4}$. -/
@[expose] def fig15Cherry67 : BinaryTreeShape ℕ := .branch (.leaf 6) (.leaf 7)
/-- Three-leaf subtree $(5, (6, 7))$ in the right subtree of $G = \mathcal{C}_{4,4}$. -/
@[expose] def fig15Subtree567 : BinaryTreeShape ℕ := .branch (.leaf 5) fig15Cherry67
/-- Right 4-leaf caterpillar subtree $(4, (5, (6, 7)))$ of $G = \mathcal{C}_{4,4}$. -/
@[expose] def fig15RightSubtree : BinaryTreeShape ℕ := .branch (.leaf 4) fig15Subtree567
/-- The 8-leaf symmetric bicaterpillar gene tree $G = \mathcal{C}_{4,4}$ on leaves $0..7$. -/
@[expose] def fig15GeneTree : BinaryTreeShape ℕ := .branch fig15LeftSubtree fig15RightSubtree
/-- The 8-leaf nonmatching species tree $S = (((((0,1),2),3),(4,5)),(6,7))$ shown in Figure 15B,
splitting $0..5$ on the left and cherry $(6, 7)$ on the right. -/
@[expose] def fig15SpeciesTree : BinaryTreeShape ℕ :=
  .branch (.branch fig15LeftSubtree (.branch (.leaf 4) (.leaf 5))) fig15Cherry67
theorem isLeafLabeledTree_fig15GeneTree : IsLeafLabeledTree fig15GeneTree := by decide
theorem isBranch_fig15GeneTree : IsBranch fig15GeneTree := by decide
theorem isBranch_fig15SpeciesTree : IsBranch fig15SpeciesTree := by decide
theorem hasMatchingLabels_fig15 : HasMatchingLabels fig15GeneTree fig15SpeciesTree := by
  rw [hasMatchingLabels_iff_leafFinset_eq]; decide
/-- Summary of `(fig15GeneTree, fig15SpeciesTree)` with $c(G, G) = 16$ and $c(G, S) = 8$. -/
theorem fig15_nonmatching_summary : ¬ HasAntipodalDescendants fig15SpeciesTree fig15Cherry67 ∧
    AreAntipodalLeaves fig15SpeciesTree 5 6 ∧
    HasAntipodalDescendants fig15SpeciesTree fig15Subtree567 ∧
    maxNonmatchingConfig fig15GeneTree fig15SpeciesTree =
      {fig15LeftSubtree, .leaf 4, .leaf 5, fig15Cherry67} ∧
    numMatchingAncestralConfigs fig15GeneTree = 16 ∧
    numRootAncestralConfigs fig15GeneTree fig15SpeciesTree = 8 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · rw [numMatchingAncestralConfigs_eq_card_coalescenceIdeals
      isLeafLabeledTree_fig15GeneTree isBranch_fig15GeneTree]; decide
  · rw [numRootAncestralConfigs_eq_card_filter_coalescenceIdeals
      hasMatchingLabels_fig15 isBranch_fig15SpeciesTree]; decide

/-! ### 5. Species Trees Maximizing $c(G, S)$ -/

private theorem bipartition_eq_of_subset_or {A₁ A₂ B₁ B₂ : Finset α}
    (hunion : A₁ ∪ A₂ = B₁ ∪ B₂) (hdisjB : Disjoint B₁ B₂) (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    (h₁ : A₁ ⊆ B₁ ∨ A₁ ⊆ B₂) (h₂ : A₂ ⊆ B₁ ∨ A₂ ⊆ B₂) :
    (B₁ = A₁ ∧ B₂ = A₂) ∨ (B₁ = A₂ ∧ B₂ = A₁) := by
  have hdisj := Finset.disjoint_left.mp hdisjB
  have hpair {X Y : Finset α} (hu : X ∪ Y = B₁ ∪ B₂) (hX : X ⊆ B₁) (hY : Y ⊆ B₂) :
      B₁ = X ∧ B₂ = Y := ⟨Subset.antisymm (fun x hx ↦ (mem_union.mp
    (hu.symm ▸ mem_union_left B₂ hx)).resolve_right fun hy ↦ hdisj hx (hY hy)) hX,
    Subset.antisymm (fun x hx ↦ (mem_union.mp (hu.symm ▸ mem_union_right B₁ hx)).resolve_left
      fun hx' ↦ hdisj (hX hx') hx) hY⟩
  rcases h₁ with h₁₁ | h₁₂ <;> rcases h₂ with h₂₁ | h₂₂
  exacts [let ⟨x, hx⟩ := hB₂; (hdisj (subset_union_right.trans (hunion.symm.le.trans
    (union_subset h₁₁ h₂₁)) hx) hx).elim, .inl (hpair hunion h₁₁ h₂₂), .inr (hpair
    (union_comm A₂ A₁ ▸ hunion) h₂₁ h₁₂), let ⟨x, hx⟩ := hB₁; (hdisj hx (subset_union_left.trans
    (hunion.symm.le.trans (union_subset h₁₂ h₂₂)) hx)).elim]

section RootSplit
variable {G_l G_r S_l S_r : BinaryTreeShape α}
private theorem same_root_split_of_nonAntipodal_eq
    (hm : HasMatchingLabels (.branch G_l G_r) (.branch S_l S_r))
    (heq : nonAntipodalInternalSubtrees (.branch G_l G_r) (.branch S_l S_r) =
      nonRootInternalSubtrees (.branch G_l G_r)) :
    (leafFinset S_l = leafFinset G_l ∧ leafFinset S_r = leafFinset G_r) ∨
      (leafFinset S_l = leafFinset G_r ∧ leafFinset S_r = leafFinset G_l) := by
  rcases hasMatchingLabels_iff_leafFinset_eq.mp hm with ⟨_, hS, hleaf⟩
  rcases isLeafLabeledTree_branch.mp hS with ⟨_, _, hdisjS⟩
  have hsub : ∀ t : BinaryTreeShape α, leafFinset t ⊆ leafFinset (.branch S_l S_r) →
      (IsBranch t → t ∈ nonRootInternalSubtrees (.branch G_l G_r)) →
      leafFinset t ⊆ leafFinset S_l ∨ leafFinset t ⊆ leafFinset S_r := fun t ht hbt ↦ match t with
    | .leaf a => mem_union.mp (leafFinset_branch S_l S_r ▸ ht (mem_singleton_self a)) |>.imp
        singleton_subset_iff.mpr singleton_subset_iff.mpr
    | .branch l₁ l₂ => (not_hasAntipodalDescendants_branch_iff hS ht).mp
        (mem_nonAntipodalInternalSubtrees_iff.mp (heq ▸ hbt (isBranch_branch l₁ l₂))).2
  have hmem {t} (h : t = G_l ∨ t = G_r) (hb : IsBranch t) :
      t ∈ nonRootInternalSubtrees (.branch G_l G_r) := by
    rcases h with rfl | rfl <;>
      simp [nonRootInternalSubtrees_branch, mem_internalSubtrees_iff, hb]
  exact bipartition_eq_of_subset_or (by simpa only [leafFinset_branch] using hleaf) hdisjS
    (leafFinset_nonempty S_l) (leafFinset_nonempty S_r)
    (hsub G_l (hleaf ▸ by simp) (hmem (.inl rfl))) (hsub G_r (hleaf ▸ by simp) (hmem (.inr rfl)))
/-- Branch trees with matching leaf labels have the same antipodal leaf pairs iff they share the
same unordered root leaf decomposition. -/
theorem antipodalLeaves_iff_same_root_split
    (hm : HasMatchingLabels (.branch G_l G_r) (.branch S_l S_r)) :
    (∀ x y, AreAntipodalLeaves (.branch S_l S_r) x y ↔ AreAntipodalLeaves (.branch G_l G_r) x y) ↔
      ((leafFinset S_l = leafFinset G_l ∧ leafFinset S_r = leafFinset G_r) ∨
        (leafFinset S_l = leafFinset G_r ∧ leafFinset S_r = leafFinset G_l)) := by
  refine ⟨fun hant ↦ same_root_split_of_nonAntipodal_eq hm ?_, fun hsplit x y ↦ ?_⟩
  · rw [← nonAntipodalInternalSubtrees_self hm.1]
    ext u; simp only [mem_nonAntipodalInternalSubtrees_iff, hasAntipodalDescendants_def, hant]
  · simp only [areAntipodalLeaves_branch]
    rcases hsplit with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr]; exact or_comm
theorem nonAntipodalInternalSubtrees_eq_nonRootInternalSubtrees_iff_same_root_split
    (hm : HasMatchingLabels (.branch G_l G_r) (.branch S_l S_r)) :
    nonAntipodalInternalSubtrees (.branch G_l G_r) (.branch S_l S_r) =
      nonRootInternalSubtrees (.branch G_l G_r) ↔
      ((leafFinset S_l = leafFinset G_l ∧ leafFinset S_r = leafFinset G_r) ∨
        (leafFinset S_l = leafFinset G_r ∧ leafFinset S_r = leafFinset G_l)) := by
  refine ⟨same_root_split_of_nonAntipodal_eq hm, fun hsplit ↦ ?_⟩
  have hant := (antipodalLeaves_iff_same_root_split hm).mpr hsplit
  rw [← nonAntipodalInternalSubtrees_self hm.1]
  ext u; simp only [mem_nonAntipodalInternalSubtrees_iff, hasAntipodalDescendants_def, hant]
end RootSplit
section Maximizer
variable {G S : BinaryTreeShape α}
/-- Under `HasMatchingLabels G S` and `IsBranch S`, $C(G, S) = C(G, G)$ iff antipodal pairs
coincide. -/
theorem rootAncestralConfigs_eq_matchingAncestralConfigs_iff_antipodalLeaves
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) :
    rootAncestralConfigs G S = matchingAncestralConfigs G ↔
      (∀ x y, AreAntipodalLeaves S x y ↔ AreAntipodalLeaves G x y) := by
  have hG := hm.1; have hBG := hm.isBranch_iff.mpr hBS
  rcases isBranch_iff_exists_branch.mp hBG with ⟨G_l, G_r, rfl⟩
  rcases isBranch_iff_exists_branch.mp hBS with ⟨S_l, S_r, rfl⟩
  rw [antipodalLeaves_iff_same_root_split hm,
    ← nonAntipodalInternalSubtrees_eq_nonRootInternalSubtrees_iff_same_root_split hm]
  refine ⟨fun heq ↦ Subset.antisymm
    (nonAntipodalInternalSubtrees_subset_nonRootInternalSubtrees ..)
    ((configLe_configOfCoalescences_iff hG (isCoalescenceIdeal_nonRootInternalSubtrees _)
      (isCoalescenceIdeal_nonAntipodalInternalSubtrees ..)).mp
      ((mem_rootAncestralConfigs_iff_configLe_maxNonmatchingConfig hm hBS).mp
        (heq ▸ maxConfig_mem_matchingAncestralConfigs hG hBG)).2),
    fun hnonant ↦ Subset.antisymm (rootAncestralConfigs_subset_matchingAncestralConfigs hm)
      fun c hc ↦ ?_⟩
  rcases (mem_matchingAncestralConfigs_iff hG).mp hc with ⟨_, I, hI, rfl⟩
  exact (mem_rootAncestralConfigs_iff_isCoalescenceIdeal_subset hm).mpr
    ⟨hBS, I, hI, hnonant ▸ hI.1, rfl⟩
/-- Under `HasMatchingLabels G S` and `IsBranch S`, $c(G, S) = c(G, G)$ iff antipodal pairs
coincide. -/
theorem numRootAncestralConfigs_eq_numMatchingAncestralConfigs_iff_antipodalLeaves
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) :
    numRootAncestralConfigs G S = numMatchingAncestralConfigs G ↔
      (∀ x y, AreAntipodalLeaves S x y ↔ AreAntipodalLeaves G x y) := by
  rw [← rootAncestralConfigs_eq_matchingAncestralConfigs_iff_antipodalLeaves hm hBS]
  exact ⟨fun hcard ↦ eq_of_subset_of_card_le
    (rootAncestralConfigs_subset_matchingAncestralConfigs hm) hcard.ge, congrArg Finset.card⟩
/-- Universal maximizer across species trees: a branch species tree `S` with matching leaf labels
maximizes $c(G, S')$ over matching-label `S'` iff `(G, S)` and `(G, G)` share antipodal leaves. -/
theorem forall_numRootAncestralConfigs_le_iff_antipodalLeaves
    (hmatch : HasMatchingLabels G S) (hBS : IsBranch S) :
    (∀ S' : BinaryTreeShape α, HasMatchingLabels G S' →
        numRootAncestralConfigs G S' ≤ numRootAncestralConfigs G S) ↔
      (∀ x y, AreAntipodalLeaves S x y ↔ AreAntipodalLeaves G x y) := by
  rw [← numRootAncestralConfigs_eq_numMatchingAncestralConfigs_iff_antipodalLeaves hmatch hBS]
  refine ⟨fun hmax ↦ le_antisymm (numRootAncestralConfigs_le_numMatchingAncestralConfigs hmatch)
    (hmax G (HasMatchingLabels.refl hmatch.1)), fun heq S' hmatch' ↦ ?_⟩
  rw [heq]; exact numRootAncestralConfigs_le_numMatchingAncestralConfigs hmatch'
end Maximizer
theorem numRootAncestralConfigs_eq_numMatchingAncestralConfigs_iff_same_root_split
    {G_l G_r S_l S_r : BinaryTreeShape α}
    (hm : HasMatchingLabels (.branch G_l G_r) (.branch S_l S_r)) :
    numRootAncestralConfigs (.branch G_l G_r) (.branch S_l S_r) =
      numMatchingAncestralConfigs (.branch G_l G_r) ↔
      ((leafFinset S_l = leafFinset G_l ∧ leafFinset S_r = leafFinset G_r) ∨
        (leafFinset S_l = leafFinset G_r ∧ leafFinset S_r = leafFinset G_l)) := by
  rw [numRootAncestralConfigs_eq_numMatchingAncestralConfigs_iff_antipodalLeaves
    hm (isBranch_branch S_l S_r), antipodalLeaves_iff_same_root_split hm]
end Papers.arxiv_2111_10456

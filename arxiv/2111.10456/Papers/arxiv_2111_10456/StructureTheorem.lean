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

public import Papers.arxiv_2111_10456.DigraphProducts
public import Papers.arxiv_2111_10456.SteelFormula

/-!
# Structure Theorem for Hasse Diagrams, Algebraic Generation, and Caterpillar Digraphs

This module formalizes the recursive structure theorem for Hasse diagrams $D(S)$ of root ancestral
configurations, the algebraic generation of all tree Hasse diagrams from $\emptyset$ and $I$ via
$\widehat{\square}$, the path-graph decomposition of caterpillar trees $\mathcal{C}_n$, and the
structural caterpillar predicate from Section 5 and Section 7 of Egor Lappo (Alimpiev) and Noah
A. Rosenberg, *A lattice
structure for ancestral configurations arising from the relationship between gene trees and
species trees* (`arXiv:2111.10456v3`), under standard Lean axioms:

1. **Maximal/minimal configurations and caterpillar-like maximal nodes**: `topRootConfig`,
   `botRootConfig`, `isMaximalNode_treeDigraph_top`, `isMinimalNode_treeDigraph_bot`, and
   `hasCaterpillarLikeMaxNode_treeDigraph_iff`.
2. **Structure theorem and caterpillar-like step $\widehat{D(S)}
   \simeq D(S_1)$**: `treeDigraphWithMax`, `treeDigraphWithMax_leaf_iso_emptyGraph`,
   `treeDigraphWithMax_cherry_iso_unitGraph`, `treeDigraphWithMax_branch_iso`,
   `treeDigraph_branch_iso`, and `treeDigraphWithMax_caterpillarLikeFamily_one_iso`.
3. **Algebraic generation by $\widehat{\square}$ and caterpillar paths**: `HatBoxTerm`,
`treeDigraphWithMax_iso_ofTree`,
   `exists_hatBoxTerm_iso_treeDigraph`, `pathDigraph`, `pathDigraphWM`, `pathDigraphWM_hat_iso`,
   `treeDigraphWithMax_caterpillarTree_iso`, `ofTree_caterpillarTree`, `IsCaterpillarTree`,
   `isCaterpillarTree_caterpillarTree`, and `IsCaterpillarTree.numLabeledHistories_eq_one`.

## Main declarations

- `Papers.arxiv_2111_10456.topRootConfig`, `Papers.arxiv_2111_10456.botRootConfig`,
  `Papers.arxiv_2111_10456.isMaximalNode_treeDigraph_top`,
  `Papers.arxiv_2111_10456.isMinimalNode_treeDigraph_bot`,
  `Papers.arxiv_2111_10456.hasCaterpillarLikeMaxNode_treeDigraph_iff`
- `Papers.arxiv_2111_10456.treeDigraphWithMax`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_branch_iso`,
  `Papers.arxiv_2111_10456.treeDigraph_branch_iso`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_caterpillarLikeFamily_one_iso`
- `Papers.arxiv_2111_10456.HatBoxTerm`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_iso_ofTree`,
  `Papers.arxiv_2111_10456.exists_hatBoxTerm_iso_treeDigraph`
- `Papers.arxiv_2111_10456.pathDigraph`, `Papers.arxiv_2111_10456.pathDigraphWM`,
  `Papers.arxiv_2111_10456.pathDigraphWM_hat_iso`,
  `Papers.arxiv_2111_10456.treeDigraphWithMax_caterpillarTree_iso`,
  `Papers.arxiv_2111_10456.ofTree_caterpillarTree`
- `Papers.arxiv_2111_10456.IsCaterpillarTree`,
  `Papers.arxiv_2111_10456.isCaterpillarTree_caterpillarTree`,
  `Papers.arxiv_2111_10456.IsCaterpillarTree.numLabeledHistories_eq_one`

## Source correspondence

- `main.tex`:
  - Section 5 (`\label{sec:chains}`, lines 254–256): `IsCaterpillarTree`,
    `isCaterpillarTree_caterpillarTree`, `IsCaterpillarTree.numLabeledHistories_eq_one`.
  - Section 7 (`\label{sec:structure_description}`, lines 401–410): `topRootConfig`,
    `botRootConfig`, `isMaximalNode_treeDigraph_top`, `isMinimalNode_treeDigraph_bot`,
    `hasCaterpillarLikeMaxNode_treeDigraph_iff`, `treeDigraphWithMax`,
    `treeDigraphWithMax_caterpillarLikeFamily_one_iso`.
  - Section 7, Theorem 6 (`\label{thm:graph_decomp}`, lines 412–428):
    `treeDigraphWithMax_branch_iso`, `treeDigraph_branch_iso`.
  - Section 7, Proposition 7 (`\label{prop:D_desc}`, lines 433–440) & Eq. (4)
    (`\label{eq:decomp_cat}`, lines 441–446): `treeDigraphWithMax_leaf_iso_emptyGraph`,
    `treeDigraphWithMax_cherry_iso_unitGraph`, `HatBoxTerm`, `treeDigraphWithMax_iso_ofTree`,
    `exists_hatBoxTerm_iso_treeDigraph`, `pathDigraph`, `pathDigraphWM`, `pathDigraphWM_hat_iso`,
    `treeDigraphWithMax_caterpillarTree_iso`, `ofTree_caterpillarTree`.

## Formalization Notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2111_10456

/-! ### 1. Maximal and Minimal Root Configurations and Caterpillar-Like Maximal Nodes -/

section StructureTheorem

variable {α : Type*} [DecidableEq α]

theorem isEmpty_rootConfig_leaf (a : α) : IsEmpty (RootConfig (.leaf a)) :=
  ⟨fun x ↦ notMem_empty _ (matchingAncestralConfigs_leaf a ▸ x.property)⟩

/-- Maximal configuration `maxConfig S` bundled as a `RootConfig S`. -/
@[expose] def topRootConfig {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (hB : IsBranch S) : RootConfig S :=
  ⟨maxConfig S, maxConfig_mem_matchingAncestralConfigs hS hB⟩

/-- Minimal configuration `minConfig S` bundled as a `RootConfig S`. -/
@[expose] def botRootConfig {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (hB : IsBranch S) : RootConfig S :=
  ⟨minConfig S, minConfig_mem_matchingAncestralConfigs hS hB⟩

@[simp] theorem topRootConfig_val {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (hB : IsBranch S) : (topRootConfig hS hB).val = maxConfig S := rfl

@[simp] theorem botRootConfig_val {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (hB : IsBranch S) : (botRootConfig hS hB).val = minConfig S := rfl

private theorem coalescencesOfConfig_topRootConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    coalescencesOfConfig (topRootConfig hS hB).val = nonRootInternalSubtrees S := by
  rw [topRootConfig_val, maxConfig_def,
    coalescencesOfConfig_configOfCoalescences (isCoalescenceIdeal_nonRootInternalSubtrees S)]

private theorem coalescencesOfConfig_botRootConfig {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    coalescencesOfConfig (botRootConfig hS hB).val = ∅ := by
  rw [botRootConfig_val, minConfig_def, ← configOfCoalescences_empty S,
    coalescencesOfConfig_configOfCoalescences (isCoalescenceIdeal_empty S)]

theorem le_topRootConfig {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) (hB : IsBranch S)
    (x : RootConfig S) : x ≤ topRootConfig hS hB := by
  rw [rootConfig_le_iff_coalescencesOfConfig_subset hS, coalescencesOfConfig_topRootConfig hS hB]
  exact (isCoalescenceIdeal_coalescencesOfConfig hS x).1

theorem botRootConfig_le {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S) (hB : IsBranch S)
    (x : RootConfig S) : botRootConfig hS hB ≤ x := by
  rw [rootConfig_le_iff_coalescencesOfConfig_subset hS, coalescencesOfConfig_botRootConfig hS hB]
  exact empty_subset _

private theorem orderIso_covBy_iff {P Q : Type*} [Preorder P] [Preorder Q]
    (e : P ≃o Q) {a b : P} : e a ⋖ e b ↔ a ⋖ b :=
  ⟨fun ⟨hlt, hbet⟩ ↦ ⟨e.lt_iff_lt.mp hlt, fun _ haz hzb ↦
      hbet (e.lt_iff_lt.mpr haz) (e.lt_iff_lt.mpr hzb)⟩,
   fun ⟨hlt, hbet⟩ ↦ ⟨e.lt_iff_lt.mpr hlt, fun z haz hzb ↦ by
      obtain ⟨_, rfl⟩ := e.surjective z
      exact hbet (e.lt_iff_lt.mp haz) (e.lt_iff_lt.mp hzb)⟩⟩

theorem isMaximalNode_treeDigraph_top {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (hB : IsBranch S) : IsMaximalNode (treeDigraph S) (topRootConfig hS hB) := by
  refine ⟨fun w hadj ↦ not_lt_of_ge (le_topRootConfig hS hB w)
      ((treeDigraph_adj _ _).mp hadj).lt, fun v hv ↦ by_contra fun hne ↦ ?_⟩
  let F := (coalescenceIdeals S).filter fun I ↦ coalescencesOfConfig v.val ⊂ I
  have hmemF : nonRootInternalSubtrees S ∈ F := mem_filter.mpr
    ⟨mem_coalescenceIdeals_iff.mpr (isCoalescenceIdeal_nonRootInternalSubtrees S), by
      rw [← coalescencesOfConfig_topRootConfig hS hB]
      exact (rootConfig_lt_iff_coalescencesOfConfig_ssubset hS v _).mp
        (lt_of_le_of_ne (le_topRootConfig hS hB v) hne)⟩
  obtain ⟨J, hJF, hJmin⟩ := F.exists_min_image Finset.card ⟨nonRootInternalSubtrees S, hmemF⟩
  rcases mem_filter.mp hJF with ⟨hJci, hIvJ⟩
  refine hv ((rootConfigOrderIsoIdeals hS hB).symm ⟨J, hJci⟩)
    ((treeDigraph_adj _ _).mpr ((orderIso_covBy_iff (rootConfigOrderIsoIdeals hS hB)).mp (by
      rw [(rootConfigOrderIsoIdeals hS hB).apply_symm_apply]
      exact ⟨hIvJ, fun K h1 h2 ↦ absurd (hJmin K.1 (mem_filter.mpr ⟨K.2, h1⟩))
        (not_le_of_gt (Finset.card_lt_card h2))⟩)))

theorem isMinimalNode_treeDigraph_bot {S : BinaryTreeShape α} (hS : IsLeafLabeledTree S)
    (hB : IsBranch S) : IsMinimalNode (treeDigraph S) (botRootConfig hS hB) := by
  refine ⟨fun w hadj ↦ not_lt_of_ge (botRootConfig_le hS hB w)
      ((treeDigraph_adj _ _).mp hadj).lt, fun v hv ↦ by_contra fun hne ↦ ?_⟩
  let F := (coalescenceIdeals S).filter fun I ↦ I ⊂ coalescencesOfConfig v.val
  have hmemF : ∅ ∈ F := mem_filter.mpr
    ⟨mem_coalescenceIdeals_iff.mpr (isCoalescenceIdeal_empty S), by
      rw [← coalescencesOfConfig_botRootConfig hS hB]
      exact (rootConfig_lt_iff_coalescencesOfConfig_ssubset hS _ v).mp
        (lt_of_le_of_ne (botRootConfig_le hS hB v) (Ne.symm hne))⟩
  obtain ⟨J, hJF, hJmax⟩ := F.exists_max_image Finset.card ⟨∅, hmemF⟩
  rcases mem_filter.mp hJF with ⟨hJci, hJIv⟩
  refine hv ((rootConfigOrderIsoIdeals hS hB).symm ⟨J, hJci⟩)
    ((treeDigraph_adj _ _).mpr ((orderIso_covBy_iff (rootConfigOrderIsoIdeals hS hB)).mp (by
      rw [(rootConfigOrderIsoIdeals hS hB).apply_symm_apply]
      exact ⟨hJIv, fun K h1 h2 ↦ absurd (hJmax K.1 (mem_filter.mpr ⟨K.2, h2⟩))
        (not_le_of_gt (Finset.card_lt_card h1))⟩)))

private lemma isCoalescenceIdeal_sdiff_child {l r c : BinaryTreeShape α}
    (hdisj : Disjoint (internalSubtrees l) (internalSubtrees r))
    (hc_side : c = l ∧ IsBranch l ∨ c = r ∧ IsBranch r) :
    IsCoalescenceIdeal (.branch l r) (nonRootInternalSubtrees (.branch l r) \ {c}) := by
  refine ⟨sdiff_subset, fun u hu w hw ↦ mem_sdiff.mpr
    ⟨internalSubtrees_subset_nonRootInternalSubtrees_of_mem (mem_sdiff.mp hu).1 hw,
      fun hwc ↦ ?_⟩⟩
  rw [mem_singleton] at hwc; rcases mem_sdiff.mp hu with ⟨hu_nr, hu_ne⟩
  rw [nonRootInternalSubtrees_branch, mem_union] at hu_nr
  rcases hc_side with ⟨rfl, hBl⟩ | ⟨rfl, hBr⟩
  · rcases hu_nr with hu_l | hu_r
    · exact hu_ne (mem_singleton.mpr (mem_subtrees_antisymm
        (internalSubtrees_subset_subtrees c hu_l) (hwc ▸ internalSubtrees_subset_subtrees u hw)))
    · exact Finset.disjoint_left.mp hdisj
        (mem_internalSubtrees_iff.mpr ⟨self_mem_subtrees c, hBl⟩)
        (hwc ▸ internalSubtrees_subset_of_mem_internalSubtrees hu_r hw)
  · rcases hu_nr with hu_l | hu_r
    · exact Finset.disjoint_left.mp hdisj
        (hwc ▸ internalSubtrees_subset_of_mem_internalSubtrees hu_l hw)
        (mem_internalSubtrees_iff.mpr ⟨self_mem_subtrees c, hBr⟩)
    · exact hu_ne (mem_singleton.mpr (mem_subtrees_antisymm
        (internalSubtrees_subset_subtrees c hu_r) (hwc ▸ internalSubtrees_subset_subtrees u hw)))

theorem hasCaterpillarLikeMaxNode_treeDigraph_iff {l r : BinaryTreeShape α}
    (ht : IsLeafLabeledTree (.branch l r)) :
    HasCaterpillarLikeMaxNode (treeDigraph (.branch l r))
        (topRootConfig ht (isBranch_branch l r)) ↔
      (IsBranch l ∧ ¬ IsBranch r) ∨ (¬ IsBranch l ∧ IsBranch r) := by
  have hB : IsBranch (.branch l r) := isBranch_branch l r
  rcases isLeafLabeledTree_branch.mp ht with ⟨_, _, hdisj⟩
  have hdisj_int := disjoint_internalSubtrees_of_disjoint_leafFinset hdisj
  have hmem : ∀ {c}, c ∈ nonRootInternalSubtrees (.branch l r) ↔
      c ∈ internalSubtrees l ∨ c ∈ internalSubtrees r := fun {c} ↦ by
    rw [nonRootInternalSubtrees_branch, mem_union]
  have hins_sdiff : ∀ {c}, c ∈ nonRootInternalSubtrees (.branch l r) →
      insert c (nonRootInternalSubtrees (.branch l r) \ {c}) =
        nonRootInternalSubtrees (.branch l r) := fun {c} h ↦ by
    ext w; simp only [mem_insert, mem_sdiff, mem_singleton]
    exact ⟨by rintro (rfl | ⟨h1, _⟩); exacts [h, h1],
      fun hw ↦ if hwc : w = c then .inl hwc else .inr ⟨hw, hwc⟩⟩
  have hpred : ∀ x : RootConfig (.branch l r),
      (treeDigraph (.branch l r)).Adj x (topRootConfig ht hB) ↔
        (IsBranch l ∧
          coalescencesOfConfig x.val = nonRootInternalSubtrees (.branch l r) \ {l}) ∨
        (IsBranch r ∧
          coalescencesOfConfig x.val = nonRootInternalSubtrees (.branch l r) \ {r}) := by
    intro x; rw [treeDigraph_adj, covBy_iff_coalescencesOfConfig_insert ht,
      coalescencesOfConfig_topRootConfig ht hB]
    have hx := isCoalescenceIdeal_coalescencesOfConfig ht x
    have hside : ∀ {c}, c ∈ nonRootInternalSubtrees (.branch l r) →
        ∀ u ∈ internalSubtrees c, u ∉ coalescencesOfConfig x.val →
        insert u (coalescencesOfConfig x.val) = nonRootInternalSubtrees (.branch l r) →
        u = c ∧ coalescencesOfConfig x.val =
          nonRootInternalSubtrees (.branch l r) \ {c} := by
      intro c hc_nr u hu_c hu_not heq
      have hx_eq : coalescencesOfConfig x.val = nonRootInternalSubtrees (.branch l r) \ {u} := by
        rw [← heq]; ext w; simp only [mem_sdiff, mem_insert, mem_singleton]
        exact ⟨fun h ↦ ⟨.inr h, fun h' ↦ hu_not (h' ▸ h)⟩, fun ⟨hw, hne⟩ ↦ hw.resolve_left hne⟩
      have huc : u = c := by_contra fun hne ↦
        hu_not (hx.2 c
          (by rw [hx_eq, mem_sdiff, mem_singleton]; exact ⟨hc_nr, Ne.symm hne⟩) hu_c)
      subst huc; exact ⟨rfl, hx_eq⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu_nr, hu_not, heq⟩
      rcases hmem.mp hu_nr with hu_l | hu_r
      · have hBl := isBranch_of_internalSubtrees_nonempty hu_l
        exact .inl ⟨hBl, (hside (hmem.mpr (.inl (mem_internalSubtrees_iff.mpr
          ⟨self_mem_subtrees l, hBl⟩))) u hu_l hu_not heq.symm).2⟩
      · have hBr := isBranch_of_internalSubtrees_nonempty hu_r
        exact .inr ⟨hBr, (hside (hmem.mpr (.inr (mem_internalSubtrees_iff.mpr
          ⟨self_mem_subtrees r, hBr⟩))) u hu_r hu_not heq.symm).2⟩
    · rintro (⟨hBl, hx_eq⟩ | ⟨hBr, hx_eq⟩)
      · have hl_nr := hmem.mpr (.inl (mem_internalSubtrees_iff.mpr ⟨self_mem_subtrees l, hBl⟩))
        exact ⟨l, hl_nr, by rw [hx_eq]; simp, by rw [hx_eq, hins_sdiff hl_nr]⟩
      · have hr_nr := hmem.mpr (.inr (mem_internalSubtrees_iff.mpr ⟨self_mem_subtrees r, hBr⟩))
        exact ⟨r, hr_nr, by rw [hx_eq]; simp, by rw [hx_eq, hins_sdiff hr_nr]⟩
  have mk_c : ∀ {c}, (c = l ∧ IsBranch l ∨ c = r ∧ IsBranch r) → ∃ y : RootConfig (.branch l r),
      coalescencesOfConfig y.val = nonRootInternalSubtrees (.branch l r) \ {c} := by
    intro c hc; have hI := isCoalescenceIdeal_sdiff_child hdisj_int hc
    exact ⟨⟨configOfCoalescences (.branch l r) (nonRootInternalSubtrees (.branch l r) \ {c}),
      (mem_matchingAncestralConfigs_iff ht).mpr ⟨hB, _, hI, rfl⟩⟩,
      coalescencesOfConfig_configOfCoalescences hI⟩
  have hneq : IsBranch l → IsBranch r →
      nonRootInternalSubtrees (.branch l r) \ {l} ≠
        nonRootInternalSubtrees (.branch l r) \ {r} := fun hBl hBr heq ↦ by
    have hl_mem : l ∈ nonRootInternalSubtrees (.branch l r) \ {r} := by
      rw [mem_sdiff, mem_singleton]
      exact ⟨hmem.mpr (.inl (mem_internalSubtrees_iff.mpr ⟨self_mem_subtrees l, hBl⟩)),
        fun hlr ↦ Finset.disjoint_left.mp hdisj_int
          (mem_internalSubtrees_iff.mpr ⟨self_mem_subtrees l, hBl⟩)
          (hlr ▸ (mem_internalSubtrees_iff.mpr ⟨self_mem_subtrees r, hBr⟩ :
            r ∈ internalSubtrees r))⟩
    rw [← heq, mem_sdiff, mem_singleton] at hl_mem; exact hl_mem.2 rfl
  rw [hasCaterpillarLikeMaxNode_def]
  refine ⟨fun ⟨_, u, hu, huniq⟩ ↦ ?_, fun hcases ↦ ⟨isMaximalNode_treeDigraph_top ht hB, ?_⟩⟩
  · rcases (hpred u).mp hu with ⟨hBl, hu_eq⟩ | ⟨hBr, hu_eq⟩
    · refine .inl ⟨hBl, fun hBr ↦ hneq hBl hBr ?_⟩
      obtain ⟨v, hv⟩ := mk_c (.inr ⟨rfl, hBr⟩)
      exact hu_eq.symm.trans ((congrArg (fun z : RootConfig (.branch l r) ↦
        coalescencesOfConfig z.val) (huniq v ((hpred v).mpr (.inr ⟨hBr, hv⟩)))).symm.trans hv)
    · refine .inr ⟨fun hBl ↦ hneq hBl hBr ?_, hBr⟩
      obtain ⟨v, hv⟩ := mk_c (.inl ⟨rfl, hBl⟩)
      exact hv.symm.trans ((congrArg (fun z : RootConfig (.branch l r) ↦
        coalescencesOfConfig z.val) (huniq v ((hpred v).mpr (.inl ⟨hBl, hv⟩)))).trans hu_eq)
  · rcases hcases with ⟨hBl, hnBr⟩ | ⟨hnBl, hBr⟩
    · obtain ⟨v, hv⟩ := mk_c (.inl ⟨rfl, hBl⟩)
      refine ⟨v, (hpred v).mpr (.inl ⟨hBl, hv⟩), fun y hy ↦ ?_⟩
      rcases (hpred y).mp hy with ⟨_, hy_eq⟩ | ⟨hBr, _⟩
      exacts [coalescencesOfConfig_injective ht (hy_eq.trans hv.symm), (hnBr hBr).elim]
    · obtain ⟨v, hv⟩ := mk_c (.inr ⟨rfl, hBr⟩)
      refine ⟨v, (hpred v).mpr (.inr ⟨hBr, hv⟩), fun y hy ↦ ?_⟩
      rcases (hpred y).mp hy with ⟨hBl, _⟩ | ⟨_, hy_eq⟩
      exacts [(hnBl hBl).elim, coalescencesOfConfig_injective ht (hy_eq.trans hv.symm)]

/-! ### 2. Structure Theorem and $\widehat{\square}$ Generation -/

/-- `treeDigraph S` equipped with `topRootConfig` when `S` is a uniquely leaf-labeled branch. -/
@[expose] noncomputable def treeDigraphWithMax (S : BinaryTreeShape α) :
    DigraphWithMax (RootConfig S) where
  digraph := treeDigraph S
  max? := by
    classical
    exact if h : IsLeafLabeledTree S ∧ IsBranch S then some (topRootConfig h.1 h.2) else none

@[simp] theorem treeDigraphWithMax_digraph (S : BinaryTreeShape α) :
    (treeDigraphWithMax S).digraph = treeDigraph S := rfl

theorem treeDigraphWithMax_max?_of_branch {S : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (hB : IsBranch S) :
    (treeDigraphWithMax S).max? = some (topRootConfig hS hB) := by
  classical simp [treeDigraphWithMax, hS, hB]

theorem treeDigraphWithMax_max?_of_not_isBranch {S : BinaryTreeShape α} (hB : ¬ IsBranch S) :
    (treeDigraphWithMax S).max? = none := by
  classical simp [treeDigraphWithMax, hB]

/-- For a single leaf, `treeDigraphWithMax (.leaf a) ≃ emptyGraph`. -/
noncomputable def treeDigraphWithMax_leaf_iso_emptyGraph (a : α) :
    (treeDigraphWithMax (.leaf a)).Iso emptyGraph where
  toIso :=
    { toEquiv := ⟨fun x ↦ ((isEmpty_rootConfig_leaf a).false x).elim, Empty.elim,
        fun x ↦ ((isEmpty_rootConfig_leaf a).false x).elim, fun x ↦ Empty.elim x⟩
      map_rel_iff' := fun {x} ↦ ((isEmpty_rootConfig_leaf a).false x).elim }
  map_max? := by rw [treeDigraphWithMax_max?_of_not_isBranch (not_isBranch_leaf a)]; rfl

/-- For a cherry, `treeDigraphWithMax (.branch (.leaf a) (.leaf b)) ≃ unitGraph`. -/
noncomputable def treeDigraphWithMax_cherry_iso_unitGraph {a b : α} (hne : a ≠ b) :
    (treeDigraphWithMax (.branch (.leaf a) (.leaf b))).Iso unitGraph := by
  have ht : IsLeafLabeledTree (.branch (.leaf a) (.leaf b)) := by simp [hne]
  have hB : IsBranch (.branch (.leaf a) (.leaf b)) := isBranch_branch _ _
  have huniq : ∀ x : RootConfig (.branch (.leaf a) (.leaf b)), x = topRootConfig ht hB := fun x ↦
    coalescencesOfConfig_injective ht (by
      have hx := (isCoalescenceIdeal_coalescencesOfConfig ht x).1
      simp only [nonRootInternalSubtrees_branch, internalSubtrees_leaf, empty_union,
        subset_empty] at hx
      rw [hx, coalescencesOfConfig_topRootConfig ht hB]
      simp only [nonRootInternalSubtrees_branch, internalSubtrees_leaf, empty_union])
  exact
    { toIso :=
        { toEquiv := ⟨fun _ ↦ (), fun _ ↦ topRootConfig ht hB,
            fun x ↦ (huniq x).symm, fun _ ↦ rfl⟩
          map_rel_iff' := fun {x y} ↦ by
            rw [huniq x, huniq y]
            simp [treeDigraphWithMax_digraph, treeDigraph_adj, unitGraph_digraph] }
      map_max? := by rw [treeDigraphWithMax_max?_of_branch ht hB]; rfl }

private lemma mem_coalescenceIdeals_of_full {l r : BinaryTreeShape α}
    {I : Finset (BinaryTreeShape α)} (hI : I ∈ fullCoalescenceIdeals (.branch l r))
    (hnot : .branch l r ∉ I) : I ∈ coalescenceIdeals (.branch l r) := by
  rw [mem_fullCoalescenceIdeals_iff] at hI; rw [mem_coalescenceIdeals_iff, isCoalescenceIdeal_iff]
  refine ⟨fun u hu ↦ ?_, hI.2⟩
  rw [nonRootInternalSubtrees_eq_erase, mem_erase]; exact ⟨fun h ↦ hnot (h ▸ hu), hI.1 hu⟩

private lemma eq_internalSubtrees_of_root_mem {t : BinaryTreeShape α}
    {I : Finset (BinaryTreeShape α)} (hI : I ∈ fullCoalescenceIdeals t) (hm : t ∈ I) :
    I = internalSubtrees t :=
  Subset.antisymm (mem_fullCoalescenceIdeals_iff.mp hI).1
    ((mem_fullCoalescenceIdeals_iff.mp hI).2 _ hm)

private noncomputable def fullIdealEquivHat {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t) :
    {I : Finset (BinaryTreeShape α) // I ∈ fullCoalescenceIdeals t} ≃ Option (RootConfig t) :=
  match t with
  | .leaf a =>
    ⟨fun _ ↦ none,
     fun | none => ⟨∅, mem_fullCoalescenceIdeals_iff.mpr (by simp)⟩
         | some u => ((isEmpty_rootConfig_leaf a).false u).elim,
     fun ⟨I, hI⟩ ↦ by
       rw [mem_fullCoalescenceIdeals_iff, internalSubtrees_leaf] at hI
       exact Subtype.ext (subset_empty.mp hI.1).symm,
     fun | none => rfl | some u => ((isEmpty_rootConfig_leaf a).false u).elim⟩
  | .branch l r =>
    have hB : IsBranch (.branch l r) := isBranch_branch l r
    ⟨fun I ↦ if h : .branch l r ∈ I.1 then none
       else some ((rootConfigOrderIsoIdeals ht hB).symm
         ⟨I.1, mem_coalescenceIdeals_of_full I.2 h⟩),
     fun | none => ⟨internalSubtrees (.branch l r), mem_fullCoalescenceIdeals_iff.mpr
             ⟨Subset.rfl, fun _ hu ↦ internalSubtrees_subset_of_mem_internalSubtrees hu⟩⟩
         | some c =>
             let J := rootConfigOrderIsoIdeals ht hB c
             ⟨J.1, mem_fullCoalescenceIdeals_iff.mpr
               ⟨(mem_coalescenceIdeals_iff.mp J.2).1.trans
                 (nonRootInternalSubtrees_subset_internalSubtrees _),
                 (mem_coalescenceIdeals_iff.mp J.2).2⟩⟩,
     fun ⟨I, hI⟩ ↦ by
       dsimp only; split_ifs with h
       · exact Subtype.ext (eq_internalSubtrees_of_root_mem hI h).symm
       · simp,
     fun | none => by simp
         | some c => by
             have hnot : .branch l r ∉ (rootConfigOrderIsoIdeals ht hB c).1 := fun hm ↦ by
               have := (mem_coalescenceIdeals_iff.mp (rootConfigOrderIsoIdeals ht hB c).2).1 hm
               rw [nonRootInternalSubtrees_eq_erase] at this; exact (mem_erase.mp this).1 rfl
             dsimp only; rw [dite_eq_right fun h ↦ (hnot h).elim]; simp⟩

private theorem fullIdealEquivHat_none {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t) :
    (fullIdealEquivHat ht).symm none =
      ⟨internalSubtrees t, mem_fullCoalescenceIdeals_iff.mpr
        ⟨Subset.rfl, fun _ hu ↦ internalSubtrees_subset_of_mem_internalSubtrees hu⟩⟩ := by
  cases t <;> rfl

private theorem fullIdealEquivHat_adj_iff {t : BinaryTreeShape α} (ht : IsLeafLabeledTree t)
    (I J : {I : Finset (BinaryTreeShape α) // I ∈ fullCoalescenceIdeals t}) :
    (treeDigraphWithMax t).hat.digraph.Adj (fullIdealEquivHat ht I) (fullIdealEquivHat ht J) ↔
      ∃ u ∈ internalSubtrees t, u ∉ I.1 ∧ J.1 = insert u I.1 := by
  cases t with
  | leaf a =>
    change (digraphHat (treeDigraph (.leaf a))
      (treeDigraphWithMax (.leaf a)).max?).Adj none none ↔ _
    simp [internalSubtrees_leaf]
  | branch l r =>
    have hB : IsBranch (.branch l r) := isBranch_branch l r
    rcases I with ⟨I, hI⟩; rcases J with ⟨J, hJ⟩
    have hval : ∀ {K} (hK : K ∈ fullCoalescenceIdeals (.branch l r)) (hnot : .branch l r ∉ K),
        coalescencesOfConfig
          ((rootConfigOrderIsoIdeals ht hB).symm ⟨K, mem_coalescenceIdeals_of_full hK hnot⟩).val =
          K := fun hK hnot ↦
      congrArg Subtype.val ((rootConfigOrderIsoIdeals ht hB).apply_symm_apply
        ⟨_, mem_coalescenceIdeals_of_full hK hnot⟩)
    by_cases hIt : .branch l r ∈ I <;> by_cases hJt : .branch l r ∈ J
    · simp only [fullIdealEquivHat, Equiv.coe_fn_mk, hIt, hJt, ↓reduceDIte,
        DigraphWithMax.hat_digraph, digraphHat_adj_none, false_iff, not_exists, not_and]
      intro u hu huI _; exact huI (eq_internalSubtrees_of_root_mem hI hIt ▸ hu)
    · simp only [fullIdealEquivHat, Equiv.coe_fn_mk, hIt, hJt, ↓reduceDIte,
        DigraphWithMax.hat_digraph, digraphHat_adj_none, false_iff, not_exists, not_and]
      intro u _ _ hJeq; exact hJt (hJeq ▸ mem_insert_of_mem hIt)
    · simp only [fullIdealEquivHat, Equiv.coe_fn_mk, hIt, hJt, ↓reduceDIte,
        DigraphWithMax.hat_digraph, digraphHat_adj_some_none,
        treeDigraphWithMax_max?_of_branch ht hB, Option.some.injEq]
      have hJeq := eq_internalSubtrees_of_root_mem hJ hJt
      refine ⟨fun htop ↦ ⟨.branch l r, by simp, hIt, ?_⟩, fun ⟨u, _, huI, hJu⟩ ↦ ?_⟩
      · have hc := congrArg (fun c : RootConfig (.branch l r) ↦ coalescencesOfConfig c.val) htop
        rw [coalescencesOfConfig_topRootConfig ht hB, hval hI hIt] at hc
        rw [hJeq, ← hc, nonRootInternalSubtrees_eq_erase, insert_erase (by simp)]
      · have hut : u = .branch l r := by_contra fun hne ↦
          hIt ((mem_insert.mp (hJu ▸ hJeq ▸
            (by simp : .branch l r ∈ internalSubtrees (.branch l r)))).resolve_left (Ne.symm hne))
        subst hut; symm; apply coalescencesOfConfig_injective ht
        rw [coalescencesOfConfig_topRootConfig ht hB, hval hI hIt,
          nonRootInternalSubtrees_eq_erase]
        apply Finset.ext; intro w
        simp only [Finset.mem_erase, Finset.mem_insert, hJeq.symm.trans hJu]
        exact ⟨fun hwI ↦ ⟨fun heqw ↦ hIt (by rwa [heqw] at hwI), .inr hwI⟩,
          fun ⟨hne, h'⟩ ↦ h'.resolve_left hne⟩
    · simp only [fullIdealEquivHat, Equiv.coe_fn_mk, hIt, hJt, ↓reduceDIte,
        DigraphWithMax.hat_digraph, digraphHat_adj_some_some, treeDigraphWithMax_digraph,
        treeDigraph_adj, covBy_iff_coalescencesOfConfig_insert ht, hval hI hIt, hval hJ hJt]
      refine ⟨fun ⟨u, hu_nr, huI, hJu⟩ ↦
          ⟨u, nonRootInternalSubtrees_subset_internalSubtrees _ hu_nr, huI, hJu⟩,
        fun ⟨u, hu, huI, hJu⟩ ↦ ⟨u, ?_, huI, hJu⟩⟩
      rw [nonRootInternalSubtrees_eq_erase, mem_erase]
      exact ⟨fun heq ↦ hJt (hJu ▸ heq ▸ mem_insert_self _ _), hu⟩

/-- Decomposition isomorphism $D(\mathrm{branch}\ l\ r) \simeq D(l) \widehat{\square} D(r)$
identifying the Hasse digraph (with distinguished maximal configuration) of a binary tree with the
hat-product of the Hasse digraphs of its two root subtrees. -/
noncomputable def treeDigraphWithMax_branch_iso {l r : BinaryTreeShape α}
    (ht : IsLeafLabeledTree (.branch l r)) :
    (treeDigraphWithMax (.branch l r)).Iso
      ((treeDigraphWithMax l).hatBox (treeDigraphWithMax r)) := by
  rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, hdisj⟩
  have hdisj_int := disjoint_internalSubtrees_of_disjoint_leafFinset hdisj
  have hB : IsBranch (.branch l r) := isBranch_branch l r
  have split_mem : ∀ {s : BinaryTreeShape α} (x : RootConfig (.branch l r)),
      coalescencesOfConfig x.val ∩ internalSubtrees s ∈ fullCoalescenceIdeals s := fun x ↦
    mem_fullCoalescenceIdeals_iff.mpr ⟨inter_subset_right, fun u hu ↦ subset_inter
      ((isCoalescenceIdeal_coalescencesOfConfig ht x).2 u (mem_inter.mp hu).1)
      (internalSubtrees_subset_of_mem_internalSubtrees (mem_inter.mp hu).2)⟩
  have hjoin_ci : ∀ (I₁ : {I // I ∈ fullCoalescenceIdeals l})
      (I₂ : {I // I ∈ fullCoalescenceIdeals r}),
      IsCoalescenceIdeal (.branch l r) (I₁.1 ∪ I₂.1) :=
    fun I₁ I₂ ↦ by
      rw [isCoalescenceIdeal_iff, nonRootInternalSubtrees_branch]
      exact ⟨union_subset_union (mem_fullCoalescenceIdeals_iff.mp I₁.2).1
        (mem_fullCoalescenceIdeals_iff.mp I₂.2).1, fun u hu ↦ (mem_union.mp hu).elim
          (fun h ↦ ((mem_fullCoalescenceIdeals_iff.mp I₁.2).2 u h).trans subset_union_left)
          (fun h ↦ ((mem_fullCoalescenceIdeals_iff.mp I₂.2).2 u h).trans subset_union_right)⟩
  let join : {I₁ // I₁ ∈ fullCoalescenceIdeals l} × {I₂ // I₂ ∈ fullCoalescenceIdeals r} →
      RootConfig (.branch l r) := fun P ↦
    ⟨configOfCoalescences (.branch l r) (P.1.1 ∪ P.2.1),
      (mem_matchingAncestralConfigs_iff ht).mpr ⟨hB, _, hjoin_ci P.1 P.2, rfl⟩⟩
  have hjoin_ideal : ∀ P, coalescencesOfConfig (join P).val = P.1.1 ∪ P.2.1 := fun P ↦
    coalescencesOfConfig_configOfCoalescences (hjoin_ci P.1 P.2)
  let eIdeal : RootConfig (.branch l r) ≃
      {I₁ // I₁ ∈ fullCoalescenceIdeals l} × {I₂ // I₂ ∈ fullCoalescenceIdeals r} :=
    ⟨fun x ↦ (⟨coalescencesOfConfig x.val ∩ internalSubtrees l, split_mem x⟩,
       ⟨coalescencesOfConfig x.val ∩ internalSubtrees r, split_mem x⟩), join,
     fun x ↦ coalescencesOfConfig_injective ht (by
       rw [hjoin_ideal]; change (coalescencesOfConfig x.val ∩ internalSubtrees l) ∪
         (coalescencesOfConfig x.val ∩ internalSubtrees r) = _
       rw [← inter_union_distrib_left, inter_eq_left.mpr (by
         simpa [nonRootInternalSubtrees_branch] using
           (isCoalescenceIdeal_coalescencesOfConfig ht x).1)]),
     fun P ↦ by
       have hl' := (mem_fullCoalescenceIdeals_iff.mp P.1.2).1
       have hr' := (mem_fullCoalescenceIdeals_iff.mp P.2.2).1
       apply Prod.ext <;> apply Subtype.ext <;> dsimp only <;> rw [hjoin_ideal]
       · rw [union_inter_distrib_right, inter_eq_left.mpr hl',
           disjoint_iff_inter_eq_empty.mp (hdisj_int.symm.mono_left hr'), union_empty]
       · rw [union_inter_distrib_right,
           disjoint_iff_inter_eq_empty.mp (hdisj_int.mono_left hl'), inter_eq_left.mpr hr',
           empty_union]⟩
  let e := eIdeal.trans ((fullIdealEquivHat hl).prodCongr (fullIdealEquivHat hr))
  have hpatch : ∀ {A B S₁ S₂ : Finset (BinaryTreeShape α)} {u : BinaryTreeShape α},
      A ⊆ S₁ ∪ S₂ → B ⊆ S₁ ∪ S₂ → A ∩ S₁ = B ∩ S₁ → A ∩ S₂ = insert u (B ∩ S₂) →
      A = insert u B := fun {A B S₁ S₂ u} hA hB h1 h2 ↦ by
    ext w; have hw1 := congrArg (w ∈ ·) h1; have hw2 := congrArg (w ∈ ·) h2
    simp only [mem_inter, mem_insert] at hw1 hw2 ⊢
    exact ⟨fun hw ↦ (mem_union.mp (hA hw)).elim (fun h ↦ .inr (hw1.mp ⟨hw, h⟩).1)
        (fun h ↦ (hw2.mp ⟨hw, h⟩).elim .inl fun hwB ↦ .inr hwB.1),
      fun hw ↦ hw.elim (fun h ↦ (hw2.mpr (.inl h)).1) fun hwB ↦ (mem_union.mp (hB hwB)).elim
        (fun h ↦ (hw1.mpr ⟨hwB, h⟩).1) (fun h ↦ (hw2.mpr (.inr ⟨hwB, h⟩)).1)⟩
  have hinter_ins : ∀ {B S₁ S₂ : Finset (BinaryTreeShape α)} {u : BinaryTreeShape α},
      Disjoint S₁ S₂ → u ∈ S₁ →
        (insert u B) ∩ S₂ = B ∩ S₂ ∧ (insert u B) ∩ S₁ = insert u (B ∩ S₁) :=
    fun {B S₁ S₂ u} hd hu ↦
      ⟨by ext w; simp only [mem_inter, mem_insert]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left
            fun hwu ↦ Finset.disjoint_left.mp hd (hwu ▸ hu) h2, h2⟩,
            fun ⟨h1, h2⟩ ↦ ⟨.inr h1, h2⟩⟩,
       by ext w; simp only [mem_inter, mem_insert]; exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim .inl
            (fun h ↦ .inr ⟨h, h2⟩), fun h ↦ h.elim (fun hwu ↦ ⟨.inl hwu, hwu ▸ hu⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨.inr h1, h2⟩)⟩⟩
  refine { toIso := { toEquiv := e, map_rel_iff' {x y} := ?_ }, map_max? := ?_ }
  · rw [DigraphWithMax.hatBox_def, DigraphWithMax.boxProd_digraph]
    simp only [e, eIdeal, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map,
      digraphBoxProd_adj, fullIdealEquivHat_adj_iff, (fullIdealEquivHat hl).apply_eq_iff_eq,
      (fullIdealEquivHat hr).apply_eq_iff_eq, Subtype.ext_iff, treeDigraphWithMax_digraph,
      treeDigraph_adj, covBy_iff_coalescencesOfConfig_insert ht, nonRootInternalSubtrees_branch]
    have hx := (isCoalescenceIdeal_coalescencesOfConfig ht x).1
    have hy := (isCoalescenceIdeal_coalescencesOfConfig ht y).1
    rw [nonRootInternalSubtrees_branch] at hx hy
    refine ⟨?_, ?_⟩
    · rintro (⟨hL, u, hu, huR, hJu⟩ | ⟨hR, u, hu, huL, hJu⟩)
      · exact ⟨u, mem_union_right _ hu, fun hum ↦ huR (mem_inter.mpr ⟨hum, hu⟩),
          hpatch hy hx hL.symm hJu⟩
      · refine ⟨u, mem_union_left _ hu, fun hum ↦ huL (mem_inter.mpr ⟨hum, hu⟩), ?_⟩
        rw [union_comm (internalSubtrees l)] at hx hy; exact hpatch hy hx hR.symm hJu
    · rintro ⟨u, hu, hu_not, hIy⟩
      rcases mem_union.mp hu with hul | hur
      · have hs := hinter_ins (B := coalescencesOfConfig x.val) hdisj_int hul
        exact .inr ⟨hIy ▸ hs.1.symm, u, hul, fun h ↦ hu_not (mem_inter.mp h).1, hIy ▸ hs.2⟩
      · have hs := hinter_ins (B := coalescencesOfConfig x.val) hdisj_int.symm hur
        exact .inl ⟨hIy ▸ hs.1.symm, u, hur, fun h ↦ hu_not (mem_inter.mp h).1, hIy ▸ hs.2⟩
  · rw [treeDigraphWithMax_max?_of_branch ht hB, DigraphWithMax.hatBox_max?]
    dsimp only [e, eIdeal, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map]
    simp only [Option.map_some, Option.some.injEq]
    apply Prod.ext <;> apply (Equiv.eq_symm_apply _).mp <;> rw [fullIdealEquivHat_none] <;>
      apply Subtype.ext <;> dsimp only <;>
      rw [coalescencesOfConfig_topRootConfig ht hB, nonRootInternalSubtrees_branch,
        union_inter_distrib_right, inter_self] <;>
      ext u <;> simp only [mem_union, mem_inter] <;> tauto

/-- Underlying digraph isomorphism $D(\mathrm{branch}\ l\ r) \simeq
\widehat{D(l)} \square \widehat{D(r)}$ between the Hasse digraph of `.branch l r` and the
Cartesian product of the hat-extended Hasse digraphs of `l` and `r`. -/
noncomputable def treeDigraph_branch_iso {l r : BinaryTreeShape α}
    (ht : IsLeafLabeledTree (.branch l r)) :
    (treeDigraph (.branch l r)).Iso
      (digraphBoxProd (treeDigraphWithMax l).hat.digraph (treeDigraphWithMax r).hat.digraph) :=
  (treeDigraphWithMax_branch_iso ht).toIso

/-- Isomorphism $D(S_1) \simeq \widehat{D(S)}$ identifying the Hasse digraph of the first
caterpillar-like extension $S_1$ of a seed tree $S$ with $\widehat{D(S)}$. -/
noncomputable def treeDigraphWithMax_caterpillarLikeFamily_one_iso
    {S : BinaryTreeShape ℕ} {baseLabel : ℕ}
    (hS : IsLeafLabeledTree S) (hb : ∀ a ∈ leafFinset S, a < baseLabel) :
    (treeDigraphWithMax (caterpillarLikeFamily S baseLabel 1)).Iso
      (treeDigraphWithMax S).hat := by
  have ht := isLeafLabeledTree_caterpillarLikeFamily hS hb 1
  rw [caterpillarLikeFamily_succ, caterpillarLikeFamily_zero] at ht ⊢
  exact (treeDigraphWithMax_branch_iso ht).trans
    (((DigraphWithMax.Iso.refl _).hatBox (treeDigraphWithMax_leaf_iso_emptyGraph baseLabel)).trans
      (hatBox_emptyGraph_iso_hat (treeDigraphWithMax S)))

/-- Syntax tree of expressions generated from $\emptyset$ and $I$ via the binary operator
$\widehat{\square}$. -/
inductive HatBoxTerm : Type
  /-- Generator denoting the empty digraph $\emptyset$. -/
  | empty : HatBoxTerm
  /-- Generator denoting the single-vertex edgeless digraph $I$. -/
  | unit : HatBoxTerm
  /-- Binary $\widehat{\square}$ product of two sub-expressions. -/
  | hatBox : HatBoxTerm → HatBoxTerm → HatBoxTerm
  deriving DecidableEq, Repr

/-- Vertex type associated with a `HatBoxTerm`. -/
@[expose] def HatBoxTerm.Vertex : HatBoxTerm → Type
  | .empty => Empty
  | .unit => Unit
  | .hatBox l r => Option l.Vertex × Option r.Vertex

/-- Evaluate a `HatBoxTerm` into a `DigraphWithMax`. -/
@[expose] def HatBoxTerm.eval : (t : HatBoxTerm) → DigraphWithMax t.Vertex
  | .empty => emptyGraph
  | .unit => unitGraph
  | .hatBox l r => l.eval.hatBox r.eval

/-- `HatBoxTerm` read directly off a `BinaryTreeShape` by mapping single leaves to `.empty`,
cherries to `.unit`, and deeper branches to `.hatBox`. -/
@[expose] def HatBoxTerm.ofTree {β : Type*} : BinaryTreeShape β → HatBoxTerm
  | .leaf _ => .empty
  | .branch (.leaf _) (.leaf _) => .unit
  | .branch l r => .hatBox (ofTree l) (ofTree r)

@[simp] theorem HatBoxTerm.ofTree_leaf {β : Type*} (a : β) :
    HatBoxTerm.ofTree (.leaf a) = .empty := rfl

@[simp] theorem HatBoxTerm.ofTree_cherry {β : Type*} (a b : β) :
    HatBoxTerm.ofTree (.branch (.leaf a) (.leaf b)) = .unit := rfl

@[simp] theorem HatBoxTerm.ofTree_branch_branch_left {β : Type*}
    (l₁ l₂ r : BinaryTreeShape β) :
    HatBoxTerm.ofTree (.branch (.branch l₁ l₂) r) =
      .hatBox (ofTree (.branch l₁ l₂)) (ofTree r) := rfl

@[simp] theorem HatBoxTerm.ofTree_branch_branch_right {β : Type*}
    (a : β) (r₁ r₂ : BinaryTreeShape β) :
    HatBoxTerm.ofTree (.branch (.leaf a) (.branch r₁ r₂)) =
      .hatBox .empty (ofTree (.branch r₁ r₂)) := rfl

theorem HatBoxTerm.ofTree_branch_of_not_cherry {β : Type*} {l r : BinaryTreeShape β}
    (h : ¬ ∃ a b, l = .leaf a ∧ r = .leaf b) :
    HatBoxTerm.ofTree (.branch l r) = .hatBox (ofTree l) (ofTree r) := by
  cases l with
  | leaf a => cases r with | leaf b => exact (h ⟨a, b, rfl, rfl⟩).elim | branch _ _ => rfl
  | branch _ _ => rfl

/-- Canonical isomorphism between `treeDigraphWithMax S` and `(HatBoxTerm.ofTree S).eval`. -/
noncomputable def treeDigraphWithMax_iso_ofTree :
    ∀ {S : BinaryTreeShape α}, IsLeafLabeledTree S →
      (treeDigraphWithMax S).Iso (HatBoxTerm.ofTree S).eval
  | .leaf a, _ => treeDigraphWithMax_leaf_iso_emptyGraph a
  | .branch (.leaf a) (.leaf b), ht =>
    have hne : a ≠ b := by have := isLeafLabeledTree_branch.mp ht; simpa using this.2.2
    treeDigraphWithMax_cherry_iso_unitGraph hne
  | .branch (.leaf _) (.branch _ _), ht => by
    rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, _⟩
    exact (treeDigraphWithMax_branch_iso ht).trans
      ((treeDigraphWithMax_iso_ofTree hl).hatBox (treeDigraphWithMax_iso_ofTree hr))
  | .branch (.branch _ _) _, ht => by
    rcases isLeafLabeledTree_branch.mp ht with ⟨hl, hr, _⟩
    exact (treeDigraphWithMax_branch_iso ht).trans
      ((treeDigraphWithMax_iso_ofTree hl).hatBox (treeDigraphWithMax_iso_ofTree hr))

/-- Every Hasse digraph `treeDigraph S` of a uniquely leaf-labeled binary tree `S` is isomorphic
to the evaluation of an expression generated from $\emptyset$ and $I$ via $\widehat{\square}$. -/
theorem exists_hatBoxTerm_iso_treeDigraph {S : BinaryTreeShape α} (ht : IsLeafLabeledTree S) :
    ∃ T : HatBoxTerm, Nonempty ((treeDigraph S).Iso T.eval.digraph) :=
  ⟨HatBoxTerm.ofTree S, ⟨(treeDigraphWithMax_iso_ofTree ht).toIso⟩⟩

/-! ### 3. Directed Path Digraphs and Caterpillar Structure -/

/-- Directed path digraph $P_n$ on `Fin n` with arcs $i \to i + 1$. -/
@[expose] def pathDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := i.val + 1 = j.val

@[simp, grind =] theorem pathDigraph_adj {n : ℕ} (i j : Fin n) :
    (pathDigraph n).Adj i j ↔ i.val + 1 = j.val := .rfl

theorem isMinimalNode_pathDigraph (k : ℕ) : IsMinimalNode (pathDigraph (k + 1)) 0 :=
  ⟨fun _ hw ↦ by simp only [pathDigraph_adj, Fin.val_zero] at hw; omega,
   fun v hv ↦ by_contra fun hne ↦
     have hpos : 0 < v.val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
     hv ⟨v.val - 1, by omega⟩ (by simp only [pathDigraph_adj]; omega)⟩

/-- `pathDigraph n` equipped with distinguished maximal vertex `Fin.last k` when `n = k + 1`. -/
@[expose] def pathDigraphWM (n : ℕ) : DigraphWithMax (Fin n) where
  digraph := pathDigraph n
  max? := match n with | 0 => none | k + 1 => some (Fin.last k)

@[simp] theorem pathDigraphWM_digraph (n : ℕ) :
    (pathDigraphWM n).digraph = pathDigraph n := rfl

@[simp] theorem pathDigraphWM_zero_max : (pathDigraphWM 0).max? = none := rfl

@[simp] theorem pathDigraphWM_succ_max (k : ℕ) :
    (pathDigraphWM (k + 1)).max? = some (Fin.last k) := rfl

/-- Cast isomorphism between `pathDigraphWM m` and `pathDigraphWM n` along `m = n`. -/
def pathDigraphWM_cast {m n : ℕ} (h : m = n) :
    (pathDigraphWM m).Iso (pathDigraphWM n) :=
  h ▸ DigraphWithMax.Iso.refl _

/-- Canonical isomorphism between `emptyGraph` and the 0-vertex path digraph `pathDigraphWM 0`. -/
def emptyGraph_iso_pathDigraphWM_zero : emptyGraph.Iso (pathDigraphWM 0) where
  toIso :=
    { toEquiv := Equiv.equivOfIsEmpty Empty (Fin 0)
      map_rel_iff' := fun {x} ↦ Empty.elim x }
  map_max? := rfl

/-- Appending a hat node to `pathDigraphWM n` yields `pathDigraphWM (n + 1)`. -/
def pathDigraphWM_hat_iso (n : ℕ) : (pathDigraphWM n).hat.Iso (pathDigraphWM (n + 1)) := by
  let e : Option (Fin n) ≃ Fin (n + 1) :=
    ⟨fun | some i => i.castSucc | none => Fin.last n,
     fun j ↦ if h : j.val < n then some ⟨j.val, h⟩ else none,
     fun x ↦ by cases x <;> simp,
     fun j ↦ by
       by_cases h : j.val < n
       · simp [h]
       · have hj : j.val = n := by omega
         simp [Fin.ext_iff, hj]⟩
  refine { toIso := { toEquiv := e, map_rel_iff' {x y} := ?_ }, map_max? := rfl }
  cases n with
  | zero =>
    rcases x with _ | i
    · rcases y with _ | j
      · simp [e]
      · exact Fin.elim0 j
    · exact Fin.elim0 i
  | succ k =>
    rcases x with _ | i
    · rcases y with _ | j
      · simp [e]
      · simp only [e, Equiv.coe_fn_mk, DigraphWithMax.hat_digraph, digraphHat_adj_none,
          pathDigraphWM_digraph, pathDigraph_adj, Fin.val_last, Fin.val_castSucc]
        exact ⟨fun h ↦ by have := j.isLt; omega, False.elim⟩
    · rcases y with _ | j
      · simp only [e, Equiv.coe_fn_mk, DigraphWithMax.hat_digraph, digraphHat_adj_some_none,
          pathDigraphWM_succ_max, Option.some.injEq, pathDigraphWM_digraph, pathDigraph_adj,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · simp [e]

/-- Hasse digraph of the caterpillar tree $\mathcal{C}_n$ ($n \ge 1$) is isomorphic to the
directed path digraph on $n - 1$ vertices. -/
noncomputable def treeDigraphWithMax_caterpillarTree_iso :
    ∀ n : ℕ, 1 ≤ n → (treeDigraphWithMax (caterpillarTree n)).Iso (pathDigraphWM (n - 1))
  | 0, hn => (Nat.not_succ_le_zero 0 hn).elim
  | 1, _ => (treeDigraphWithMax_leaf_iso_emptyGraph 0).trans emptyGraph_iso_pathDigraphWM_zero
  | n + 2, _ => by
    have ht := isLeafLabeledTree_caterpillarTree (n + 2)
    rw [caterpillarTree_add_two] at ht ⊢
    exact (treeDigraphWithMax_branch_iso ht).trans
      ((((DigraphWithMax.Iso.refl _).hatBox
          (treeDigraphWithMax_leaf_iso_emptyGraph (n + 1))).trans
        (hatBox_emptyGraph_iso_hat _)).trans
        ((treeDigraphWithMax_caterpillarTree_iso (n + 1) (by omega)).hat.trans
          (pathDigraphWM_hat_iso n)))

theorem ofTree_caterpillarTree (n : ℕ) :
    HatBoxTerm.ofTree (caterpillarTree (n + 2)) =
      Nat.iterate (fun t : HatBoxTerm ↦ t.hatBox .empty) n .unit := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, caterpillarTree_add_two]
    cases k with
    | zero => rfl
    | succ _ =>
      rw [HatBoxTerm.ofTree_branch_of_not_cherry]
      · simp [HatBoxTerm.ofTree_leaf]
      · rintro ⟨a, b, h, _⟩; cases h

/-- Structural predicate characterizing caterpillar binary trees: every internal branch node has
at least one leaf child. -/
def IsCaterpillarTree {β : Type*} : BinaryTreeShape β → Prop
  | .leaf _ => True
  | .branch l r => ((∃ a, l = .leaf a) ∧ IsCaterpillarTree r) ∨
      ((∃ b, r = .leaf b) ∧ IsCaterpillarTree l)

@[simp] theorem isCaterpillarTree_leaf {β : Type*} (a : β) :
    IsCaterpillarTree (.leaf a) := trivial

@[simp] theorem isCaterpillarTree_branch_iff {β : Type*} {l r : BinaryTreeShape β} :
    IsCaterpillarTree (.branch l r) ↔
      ((∃ a, l = .leaf a) ∧ IsCaterpillarTree r) ∨
        ((∃ b, r = .leaf b) ∧ IsCaterpillarTree l) := .rfl

theorem isCaterpillarTree_caterpillarTree (n : ℕ) : IsCaterpillarTree (caterpillarTree n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m => exact isCaterpillarTree_branch_iff.mpr (.inr ⟨⟨m + 1, rfl⟩, ih⟩)

theorem IsCaterpillarTree.numLabeledHistories_eq_one {C : BinaryTreeShape α}
    (hL : IsLeafLabeledTree C) (hC : IsCaterpillarTree C) :
    numLabeledHistories C = 1 := by
  induction C with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rcases isLeafLabeledTree_branch.mp hL with ⟨hl, hr, _⟩
    rw [numLabeledHistories_branch hL]
    rcases isCaterpillarTree_branch_iff.mp hC with ⟨⟨_, rfl⟩, hCr⟩ | ⟨⟨_, rfl⟩, hCl⟩
    · simp [ihr hr hCr]
    · simp [ihl hl hCl]

end StructureTheorem

end Papers.arxiv_2111_10456

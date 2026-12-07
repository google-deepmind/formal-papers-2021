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

public import Papers.arxiv_2111_10456.Nonmatching
public import Papers.arxiv_2111_10456.TreeFamilies

/-!
# Node-Configuration Identities, Nonmatching Histories, and Example 13 Analysis

This module completes Section 9 (`\label{sec:nonmatching}`, lines 756 and 824–835) and connects
node-level configurations from Sections 2 and 4 (`\label{sec:def}`, lines
99, 119, 184) of Egor Lappo (Alimpiev) and Noah A. Rosenberg, *A lattice structure for ancestral
configurations arising from the relationship between gene trees and species trees*
(`arXiv:2111.10456v3`), under standard Lean axioms: node-level ancestral configuration
identities, nonmatching labeled histories $H(G, S)$ and $h(G, S)$ with the Hasse-path bijection,
the Example 13 counterexample and sharp repairs, and the Disanto–Rosenberg
(2017) non-symmetry counterexample.

## Main declarations

- `Papers.arxiv_2111_10456.coe_rootAncestralConfigs_eq_nodeAncestralConfigs`,
  `Papers.arxiv_2111_10456.nodeAncestralConfigs_internalSubtree_eq`
- `Papers.arxiv_2111_10456.IsNonmatchingLabeledHistory`,
  `Papers.arxiv_2111_10456.nonmatchingLabeledHistories`,
  `Papers.arxiv_2111_10456.NonmatchingLabeledHistory`,
  `Papers.arxiv_2111_10456.numNonmatchingLabeledHistories`,
  `Papers.arxiv_2111_10456.nonmatchingDigraphPathEquivLabeledHistory`
- `Papers.arxiv_2111_10456.example13_caterpillar_counterexample_all_labelings`,
  `Papers.arxiv_2111_10456.numRootAncestralConfigs_pseudocaterpillarTree_caterpillarTree`,
  `Papers.arxiv_2111_10456.example13_counterexample`,
  `Papers.arxiv_2111_10456.example13_pPseudocaterpillar_caterpillar`,
  `Papers.arxiv_2111_10456.repairedPseudocaterpillarSpeciesTree`,
  `Papers.arxiv_2111_10456.example13_repaired_pseudocaterpillar`
- `Papers.arxiv_2111_10456.disantoCaterpillar`,
  `Papers.arxiv_2111_10456.numRootAncestralConfigs_pseudocaterpillarTree_disantoCaterpillar`,
  `Papers.arxiv_2111_10456.disanto_rosenberg_pseudocaterpillar_caterpillar_gt`

## Source correspondence (`main.tex`)

- Sections 2 & 4 (lines 99, 119, 184): `coe_rootAncestralConfigs_eq_nodeAncestralConfigs`,
  `nodeAncestralConfigs_internalSubtree_eq`.
- Section 9 (line 756): `IsNonmatchingLabeledHistory` ..
  `nonmatchingDigraphPathEquivLabeledHistory`.
- Section 9, Example 13 (`\label{examp:13}`, lines 824–827):
  `example13_caterpillar_counterexample_all_labelings` .. `example13_repaired_pseudocaterpillar`.
- Section 9 (line 834): `disantoCaterpillar` ..
  `numRootAncestralConfigs_pseudocaterpillarTree_disantoCaterpillar_five`.

## Formalization Notes

- **Section 9, Example 13 (`\label{examp:13}`, `main.tex` lines 824–827)**: `arXiv:2111.10456v3`
  claims that $(\mathcal{P}_n, \mathcal{C}_n)$ ($n \ge 5$) satisfies Corollary 12 and thus
  $c(\mathcal{P}_n, \mathcal{C}_n) = c(\mathcal{P}_n, \mathcal{P}_n)$. In fact, $\mathcal{P}_n$
  splits its leaves at the root into $\{0, \dots, n - 3\}$ and $\{n - 2, n - 1\}$, whereas every
  caterpillar $S$ splits its leaves into sizes $n - 1$ and $1$. Thus
  `example13_caterpillar_counterexample_all_labelings` proves failure of antipodal-leaf
  equivalence and strict inequality for every caterpillar labeling $S$ ($n \ge 4$), and
  `example13_counterexample` gives $c(\mathcal{P}_n, \mathcal{C}_n) = n - 2 < 2(n - 2)$. Sharp
  repairs are `example13_pPseudocaterpillar_caterpillar` ($G = \mathrm{pPseudocaterpillar}\ n\ p$,
  $4 \le p \le n - 1$, $S = \mathcal{C}_n$) and `example13_repaired_pseudocaterpillar`
  ($G = \mathcal{P}_n$, $S_n = (\mathcal{P}_{n-2}, (n - 2, n - 1))$).
-/

public section
open Finset Function Relation
namespace Papers.arxiv_2111_10456

/-! ### 1. Node-Level Ancestral Configuration Identities -/

section NodeAncestralConfigs
variable {α : Type*} [DecidableEq α]
/-- The finite set `rootAncestralConfigs G S` coincides with `nodeAncestralConfigs S G S`
whenever `S` is a branch. -/
theorem coe_rootAncestralConfigs_eq_nodeAncestralConfigs (G : BinaryTreeShape α)
    {S : BinaryTreeShape α} (hBS : IsBranch S) :
    (rootAncestralConfigs G S : Set (Finset (BinaryTreeShape α))) =
      nodeAncestralConfigs S G S := by
  ext c; simp only [mem_coe, mem_rootAncestralConfigs_iff, hBS, true_and,
    mem_nodeAncestralConfigs_iff]
private theorem filter_configOfCoalescences_eq {S e : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (he : e ∈ internalSubtrees S)
    {I : Finset (BinaryTreeShape α)} (hI : IsCoalescenceIdeal e I) :
    (configOfCoalescences S I).filter (fun w ↦ leafFinset w ⊆ leafFinset e) =
      configOfCoalescences e I := by
  rw [configOfCoalescences_eq_subtreeConfigEmbed hS he hI, subtreeConfigEmbed_def]
  ext w; simp only [mem_filter, mem_union, mem_sdiff]
  refine ⟨fun ⟨hw, hsub⟩ ↦ hw.elim id fun hls ↦ ?_, fun hw ↦ ⟨.inl hw, ?_⟩⟩
  · rcases mem_leafSubtrees_iff.mp hls.1 with ⟨a, _, rfl⟩
    exact (hls.2 (mem_leafSubtrees_iff.mpr ⟨a, by simpa using hsub, rfl⟩)).elim
  · exact leafFinset_subset_of_mem_subtrees (configOfCoalescences_subset_subtrees e I hw)
/-- At any internal node `e` of a uniquely leaf-labeled species tree `S`, the node ancestral
configurations $C(e, S, S)$ equal the matching root ancestral configurations $C(S|_e)$. -/
theorem nodeAncestralConfigs_internalSubtree_eq {S e : BinaryTreeShape α}
    (hS : IsLeafLabeledTree S) (he : e ∈ internalSubtrees S) :
    nodeAncestralConfigs e S S =
      (matchingAncestralConfigs e : Set (Finset (BinaryTreeShape α))) := by
  have he_tree := isLeafLabeledTree_of_mem_subtrees hS (internalSubtrees_subset_subtrees S he)
  have hBe : IsBranch e := (mem_internalSubtrees_iff.mp he).2
  ext c; simp only [mem_nodeAncestralConfigs_iff, mem_coe,
    mem_matchingAncestralConfigs_iff he_tree, hBe, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨R, rfl⟩
    let I := coalescencesBelowNode e S R
    have hI : IsCoalescenceIdeal e I := by
      refine ⟨fun u hu ↦ ?_, fun u hu w hw ↦ ?_⟩
      · rcases mem_coalescencesBelowNode_iff.mp hu with ⟨huS, hhost⟩
        rcases mem_erase.mp hhost with ⟨hne, hmem⟩
        have hue := (mem_subtrees_iff_leafFinset_subset hS
          (internalSubtrees_subset_subtrees S huS) (internalSubtrees_subset_subtrees S he)).mpr
          ((R.leafFinset_subset u huS).trans (leafFinset_subset_of_mem_subtrees hmem))
        rw [nonRootInternalSubtrees_eq_erase, mem_erase]
        refine ⟨fun heq ↦ hne ?_,
          mem_internalSubtrees_iff.mpr ⟨hue, (mem_internalSubtrees_iff.mp huS).2⟩⟩
        subst heq; exact eq_of_mem_subtrees_of_leafFinset_eq he_tree hmem (self_mem_subtrees u)
          (Subset.antisymm (leafFinset_subset_of_mem_subtrees hmem) (R.leafFinset_subset u huS))
      · rcases mem_coalescencesBelowNode_iff.mp hu with ⟨huS, hhost⟩
        rcases mem_erase.mp hhost with ⟨hne, hmem⟩
        have hwS := internalSubtrees_subset_of_mem_internalSubtrees huS hw
        have hmono := R.host_mono w hwS u huS hw
        refine mem_coalescencesBelowNode_iff.mpr ⟨hwS, mem_erase.mpr ⟨fun heq ↦ hne ?_,
          mem_subtrees_trans hmono hmem⟩⟩
        rw [heq] at hmono; exact mem_subtrees_antisymm hmem hmono
    exact ⟨I, hI, by rw [nodeConfig_def, filter_configOfCoalescences_eq hS he hI]⟩
  · rintro ⟨I, hI, rfl⟩
    have hIS := hI.of_mem_internalSubtrees he; let R := realizationOfCoalescenceIdeal S I hIS
    have hcoal : coalescencesBelowNode e S R = I := by
      have hSne : S ∉ (subtrees e).erase e := fun hm ↦ (mem_erase.mp hm).1
        (mem_subtrees_antisymm (mem_erase.mp hm).2 (internalSubtrees_subset_subtrees S he))
      ext u; simp only [mem_coalescencesBelowNode_iff, R, realizationOfCoalescenceIdeal_host]
      refine ⟨fun ⟨_, hhost⟩ ↦ by
        by_contra hnot; simp only [hnot, ↓reduceIte] at hhost; exact hSne hhost, fun huI ↦ ?_⟩
      have hu_nr := hI.1 huI; rw [nonRootInternalSubtrees_eq_erase, mem_erase] at hu_nr
      refine ⟨nonRootInternalSubtrees_subset_internalSubtrees S (hIS.1 huI), ?_⟩
      simp only [huI, ↓reduceIte, mem_erase]
      exact ⟨hu_nr.1, internalSubtrees_subset_subtrees e hu_nr.2⟩
    exact ⟨R, by rw [nodeConfig_def, hcoal, filter_configOfCoalescences_eq hS he hI]⟩
end NodeAncestralConfigs

/-! ### 2. Nonmatching Labeled Histories $H(G, S)$ and $h(G, S)$ -/

section NonmatchingHistories
variable {α : Type*} [DecidableEq α]
/-- A list `L` of internal subtrees is a nonmatching labeled history of `(G, S)` if it
enumerates `nonAntipodalInternalSubtrees G S` without duplicates and respects the tree order. -/
@[expose] def IsNonmatchingLabeledHistory (G S : BinaryTreeShape α)
    (L : List (BinaryTreeShape α)) : Prop :=
  L.Nodup ∧ L.toFinset = nonAntipodalInternalSubtrees G S ∧
    L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)
lemma isNonmatchingLabeledHistory_def (G S : BinaryTreeShape α) (L : List (BinaryTreeShape α)) :
    IsNonmatchingLabeledHistory G S L = (L.Nodup ∧ L.toFinset = nonAntipodalInternalSubtrees G S ∧
      L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)) := rfl
theorem isNonmatchingLabeledHistory_iff {G S : BinaryTreeShape α} {L : List (BinaryTreeShape α)} :
    IsNonmatchingLabeledHistory G S L ↔ (L.Nodup ∧ L.toFinset = nonAntipodalInternalSubtrees G S ∧
      L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)) := .rfl
/-- Decidability of `IsNonmatchingLabeledHistory G S`. -/
instance instDecidablePredIsNonmatchingLabeledHistory (G S : BinaryTreeShape α) :
    DecidablePred (IsNonmatchingLabeledHistory G S) := fun L ↦ inferInstanceAs (Decidable
  (L.Nodup ∧ L.toFinset = nonAntipodalInternalSubtrees G S ∧
    L.Pairwise (fun u v ↦ v ∉ internalSubtrees u)))
/-- The finite set $H(G, S)$ of all nonmatching labeled histories for `(G, S)`. -/
@[expose] def nonmatchingLabeledHistories (G S : BinaryTreeShape α) :
    Finset (List (BinaryTreeShape α)) :=
  (nodupListsOfCard (nonAntipodalInternalSubtrees G S)
    (nonAntipodalInternalSubtrees G S).card).filter (IsNonmatchingLabeledHistory G S)
lemma nonmatchingLabeledHistories_def (G S : BinaryTreeShape α) :
    nonmatchingLabeledHistories G S =
      (nodupListsOfCard (nonAntipodalInternalSubtrees G S)
        (nonAntipodalInternalSubtrees G S).card).filter (IsNonmatchingLabeledHistory G S) := rfl
@[simp, grind =] theorem mem_nonmatchingLabeledHistories_iff {G S : BinaryTreeShape α}
    {L : List (BinaryTreeShape α)} :
    L ∈ nonmatchingLabeledHistories G S ↔ IsNonmatchingLabeledHistory G S L := by
  simp only [nonmatchingLabeledHistories_def, mem_filter, mem_nodupListsOfCard_self_iff,
    and_iff_right_iff_imp]; exact fun h ↦ ⟨h.1, h.2.1⟩
/-- The carrier type of nonmatching labeled histories $H(G, S)$ for `(G, S)`. -/
@[ext] structure NonmatchingLabeledHistory (G S : BinaryTreeShape α) where
  /-- The ordered sequence of non-antipodal non-root coalescences. -/
  val : List (BinaryTreeShape α)
  /-- Proof that `val` is a valid nonmatching labeled history of `(G, S)`. -/
  property : IsNonmatchingLabeledHistory G S val
/-- Decidable equality on `NonmatchingLabeledHistory G S`. -/
instance instDecidableEqNonmatchingLabeledHistory (G S : BinaryTreeShape α) :
    DecidableEq (NonmatchingLabeledHistory G S) :=
  fun x y ↦ decidable_of_iff (x.val = y.val) NonmatchingLabeledHistory.ext_iff.symm
/-- Canonical equivalence between `NonmatchingLabeledHistory G S` and the subtype of
`nonmatchingLabeledHistories G S`. -/
@[expose] def NonmatchingLabeledHistory.equivSubtype (G S : BinaryTreeShape α) :
    NonmatchingLabeledHistory G S ≃
      {L : List (BinaryTreeShape α) // L ∈ nonmatchingLabeledHistories G S} where
  toFun x := ⟨x.val, mem_nonmatchingLabeledHistories_iff.mpr x.property⟩
  invFun x := ⟨x.1, mem_nonmatchingLabeledHistories_iff.mp x.2⟩
  left_inv _ := rfl; right_inv _ := rfl
@[simp] theorem NonmatchingLabeledHistory.equivSubtype_apply_val (G S : BinaryTreeShape α)
    (x : NonmatchingLabeledHistory G S) :
    (NonmatchingLabeledHistory.equivSubtype G S x).1 = x.val := rfl
@[simp] theorem NonmatchingLabeledHistory.equivSubtype_symm_val (G S : BinaryTreeShape α)
    (x : {L : List (BinaryTreeShape α) // L ∈ nonmatchingLabeledHistories G S}) :
    ((NonmatchingLabeledHistory.equivSubtype G S).symm x).val = x.1 := rfl
/-- Finite type instance on `NonmatchingLabeledHistory G S`. -/
instance instFintypeNonmatchingLabeledHistory (G S : BinaryTreeShape α) :
    Fintype (NonmatchingLabeledHistory G S) := Fintype.ofEquiv
  {L // L ∈ nonmatchingLabeledHistories G S} (NonmatchingLabeledHistory.equivSubtype G S).symm
/-- The number $h(G, S) = |H(G, S)|$ of nonmatching labeled histories for `(G, S)`. -/
@[expose] def numNonmatchingLabeledHistories (G S : BinaryTreeShape α) : ℕ :=
  (nonmatchingLabeledHistories G S).card
lemma numNonmatchingLabeledHistories_def (G S : BinaryTreeShape α) :
    numNonmatchingLabeledHistories G S = (nonmatchingLabeledHistories G S).card := rfl
@[simp] theorem nonmatchingLabeledHistories_self {G : BinaryTreeShape α}
    (hG : IsLeafLabeledTree G) : nonmatchingLabeledHistories G G = labeledHistories G := by
  ext L; simp only [mem_nonmatchingLabeledHistories_iff, isNonmatchingLabeledHistory_iff,
    nonAntipodalInternalSubtrees_self hG, mem_labeledHistories_iff, isLabeledHistory_iff]
@[simp] theorem numNonmatchingLabeledHistories_self {G : BinaryTreeShape α}
    (hG : IsLeafLabeledTree G) : numNonmatchingLabeledHistories G G = numLabeledHistories G := by
  rw [numNonmatchingLabeledHistories_def, numLabeledHistories_def,
    nonmatchingLabeledHistories_self hG]
private theorem isChain_map_nm {U V : Type*} {R : U → U → Prop} {S : V → V → Prop}
    (f : U → V) (h : ∀ a b, R a b → S (f a) (f b)) :
    ∀ {l : List U}, l.IsChain R → (l.map f).IsChain S
  | [], _ => List.IsChain.nil | [_], _ => List.IsChain.singleton _
  | _ :: _ :: _, hc => by
    rcases List.isChain_cons_cons.mp hc with ⟨hab, hr⟩
    exact List.isChain_cons_cons.mpr ⟨h _ _ hab, isChain_map_nm f h hr⟩
private theorem ideal_of_prefix_nm {G S : BinaryTreeShape α}
    {L : List (BinaryTreeShape α)} (hL : IsNonmatchingLabeledHistory G S L)
    {I : Finset (BinaryTreeShape α)} (hI : I ∈ prefixIdeals L) :
    IsCoalescenceIdeal G I ∧ I ⊆ nonAntipodalInternalSubtrees G S := by
  rcases hL with ⟨_, hfin, hpw⟩
  have hI_nonant := (subset_toFinset_of_mem_prefixIdeals hI).trans hfin.le
  refine ⟨⟨hI_nonant.trans (nonAntipodalInternalSubtrees_subset_nonRootInternalSubtrees G S),
    fun u hu w hw ↦ ?_⟩, hI_nonant⟩
  rcases mem_prefixIdeals_iff_exists_take.mp hI with ⟨k, _, rfl⟩
  rcases List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hu) with ⟨i, _, rfl⟩
  have hw_nonant := (isCoalescenceIdeal_nonAntipodalInternalSubtrees G S).2 L[i] (hI_nonant hu) hw
  rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp (hfin.symm ▸ hw_nonant)) with ⟨j, hj, rfl⟩
  have hjk : j < k := by
    by_contra hge; exact List.pairwise_iff_getElem.mp hpw i j (by omega) hj (by omega) hw
  exact List.mem_toFinset.mpr (List.mem_take_iff_getElem.mpr ⟨j, by omega, rfl⟩)
private noncomputable def nmConfigOfIdeal {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) (I : Finset (BinaryTreeShape α)) :
    NonmatchingRootConfig G S := by
  classical
  exact if hI : IsCoalescenceIdeal G I ∧ I ⊆ nonAntipodalInternalSubtrees G S then
    ⟨configOfCoalescences G I,
      (mem_rootAncestralConfigs_iff_isCoalescenceIdeal_subset hm).mpr ⟨hBS, I, hI.1, hI.2, rfl⟩⟩
  else ⟨minConfig G, minConfig_mem_rootAncestralConfigs hm hBS⟩
private theorem nmConfigOfIdeal_val {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) {I : Finset (BinaryTreeShape α)}
    (hI : IsCoalescenceIdeal G I ∧ I ⊆ nonAntipodalInternalSubtrees G S) :
    (nmConfigOfIdeal hm hBS I).val = configOfCoalescences G I := by
  classical simp [nmConfigOfIdeal, hI]; rfl
private theorem coals_nmConfigOfIdeal {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) {I : Finset (BinaryTreeShape α)}
    (hI : IsCoalescenceIdeal G I ∧ I ⊆ nonAntipodalInternalSubtrees G S) :
    coalescencesOfConfig (nmConfigOfIdeal hm hBS I).val = I := by
  rw [nmConfigOfIdeal_val hm hBS hI, coalescencesOfConfig_configOfCoalescences hI.1]
private noncomputable def nmHistoryToPath {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) (H : NonmatchingLabeledHistory G S) :
    DigraphPath (nonmatchingDigraph G S)
      ⟨minConfig G, minConfig_mem_rootAncestralConfigs hm hBS⟩
      ⟨maxNonmatchingConfig G S, maxNonmatchingConfig_mem_rootAncestralConfigs hm hBS⟩ where
  vertices := (prefixIdeals H.val).map (nmConfigOfIdeal hm hBS)
  head_eq := by
    rw [List.head?_map, head?_prefixIdeals]
    refine congrArg (@Option.some (NonmatchingRootConfig G S)) (NonmatchingRootConfig.ext ?_)
    change (nmConfigOfIdeal hm hBS ∅).val = minConfig G
    rw [nmConfigOfIdeal_val hm hBS ⟨isCoalescenceIdeal_empty G, empty_subset _⟩,
      configOfCoalescences_empty, minConfig_def]
  getLast_eq := by
    rw [List.getLast?_map, getLast?_prefixIdeals, H.property.2.1]
    refine congrArg (@Option.some (NonmatchingRootConfig G S)) (NonmatchingRootConfig.ext ?_)
    change (nmConfigOfIdeal hm hBS (nonAntipodalInternalSubtrees G S)).val =
      maxNonmatchingConfig G S
    rw [nmConfigOfIdeal_val hm hBS
      ⟨isCoalescenceIdeal_nonAntipodalInternalSubtrees G S, Subset.rfl⟩, maxNonmatchingConfig_def]
  isChain := by
    have hchain : (prefixIdeals H.val).IsChain
        (fun I J ↦ (IsCoalescenceIdeal G I ∧ I ⊆ nonAntipodalInternalSubtrees G S) ∧
          (IsCoalescenceIdeal G J ∧ J ⊆ nonAntipodalInternalSubtrees G S) ∧
          ∃ u ∈ H.val, u ∉ I ∧ J = insert u I) := by
      rw [List.isChain_iff_getElem]; intro i hi
      exact ⟨ideal_of_prefix_nm H.property (List.getElem_mem _),
        ideal_of_prefix_nm H.property (List.getElem_mem _),
        List.isChain_iff_getElem.mp (isChain_prefixIdeals H.property.1) i hi⟩
    refine isChain_map_nm (nmConfigOfIdeal hm hBS) ?_ hchain
    rintro I J ⟨hI, hJ, u, hu_L, hu_not, hJ_eq⟩
    rw [nonmatchingDigraph_adj, ← NonmatchingRootConfig.toRootConfig_covBy_iff hm,
      covBy_iff_coalescencesOfConfig_insert hm.1, NonmatchingRootConfig.toRootConfig_val,
      NonmatchingRootConfig.toRootConfig_val, coals_nmConfigOfIdeal hm hBS hI,
      coals_nmConfigOfIdeal hm hBS hJ]
    exact ⟨u, nonAntipodalInternalSubtrees_subset_nonRootInternalSubtrees G S
      (H.property.2.1 ▸ List.mem_toFinset.mpr hu_L), hu_not, hJ_eq⟩
private theorem map_coals_nmHistoryToPath {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) (H : NonmatchingLabeledHistory G S) :
    (nmHistoryToPath hm hBS H).vertices.map (fun x ↦ coalescencesOfConfig x.val) =
      prefixIdeals H.val := by
  simp only [nmHistoryToPath, List.map_map]; conv_rhs => rw [← List.map_id (prefixIdeals H.val)]
  exact List.map_congr_left fun _ hI ↦
    coals_nmConfigOfIdeal hm hBS (ideal_of_prefix_nm H.property hI)
/-- Directed paths in `nonmatchingDigraph G S` from `minConfig G` to `maxNonmatchingConfig G S`
are in canonical bijection with `NonmatchingLabeledHistory G S`. -/
noncomputable def nonmatchingDigraphPathEquivLabeledHistory {G S : BinaryTreeShape α}
    (hm : HasMatchingLabels G S) (hBS : IsBranch S) :
    DigraphPath (nonmatchingDigraph G S)
        ⟨minConfig G, minConfig_mem_rootAncestralConfigs hm hBS⟩
        ⟨maxNonmatchingConfig G S, maxNonmatchingConfig_mem_rootAncestralConfigs hm hBS⟩ ≃
      NonmatchingLabeledHistory G S :=
  (Equiv.ofBijective (nmHistoryToPath hm hBS) ⟨by
    intro H₁ H₂ heq
    have hcfg : (nmHistoryToPath hm hBS H₁).vertices.map (fun x ↦ coalescencesOfConfig x.val) =
        (nmHistoryToPath hm hBS H₂).vertices.map (fun x ↦ coalescencesOfConfig x.val) := by
      rw [heq]
    rw [map_coals_nmHistoryToPath hm hBS H₁, map_coals_nmHistoryToPath hm hBS H₂] at hcfg
    exact NonmatchingLabeledHistory.ext (prefixIdeals_injective H₁.property.1 H₂.property.1 hcfg),
    by
    intro p
    let Is := p.vertices.map (fun x ↦ coalescencesOfConfig x.val)
    have hne : Is ≠ [] := fun hnil ↦ by
      have hhd := p.head_eq; rw [List.map_eq_nil_iff.mp hnil] at hhd; cases hhd
    have hhead : Is.head? = some ∅ := by
      have h := congrArg (Option.map (fun x : NonmatchingRootConfig G S ↦
        coalescencesOfConfig x.val)) p.head_eq
      rw [← List.head?_map] at h; rw [h]; change some (coalescencesOfConfig (minConfig G)) = _
      rw [minConfig_def, ← configOfCoalescences_empty G,
        coalescencesOfConfig_configOfCoalescences (isCoalescenceIdeal_empty G)]
    have hlast : Is.getLast? = some (nonAntipodalInternalSubtrees G S) := by
      have h := congrArg (Option.map (fun x : NonmatchingRootConfig G S ↦
        coalescencesOfConfig x.val)) p.getLast_eq
      rw [← List.getLast?_map] at h; rw [h]
      change some (coalescencesOfConfig (maxNonmatchingConfig G S)) = _
      rw [coalescencesOfConfig_maxNonmatchingConfig]
    have hchain : Is.IsChain (fun I J ↦ ∃ u ∉ I, J = insert u I) :=
      isChain_map_nm (fun x : NonmatchingRootConfig G S ↦ coalescencesOfConfig x.val)
        (fun x y hxy ↦ by
          rw [nonmatchingDigraph_adj, ← NonmatchingRootConfig.toRootConfig_covBy_iff hm,
            covBy_iff_coalescencesOfConfig_insert hm.1, NonmatchingRootConfig.toRootConfig_val,
            NonmatchingRootConfig.toRootConfig_val] at hxy
          rcases hxy with ⟨u, _, hu_not, heq⟩; exact ⟨u, hu_not, heq⟩) p.isChain
    rcases exists_prefixIdeals_of_isChain Is hne hchain ∅ hhead with ⟨L, hnd, _, hIs_eq⟩
    have hIs_eq' : Is = prefixIdeals L := by simpa using hIs_eq
    have hfin : L.toFinset = nonAntipodalInternalSubtrees G S := by
      have h := getLast?_prefixIdeals L; rw [← hIs_eq', hlast] at h
      exact (Option.some.inj h).symm
    have hdown : ∀ I ∈ prefixIdeals L, ∀ u ∈ I, internalSubtrees u ⊆ I := by
      intro I hI; rw [← hIs_eq', List.mem_map] at hI; rcases hI with ⟨x, _, rfl⟩
      have hci := (isCoalescenceIdeal_coalescencesOfConfig hm.1
        (NonmatchingRootConfig.toRootConfig hm x)).2
      rwa [NonmatchingRootConfig.toRootConfig_val] at hci
    let H : NonmatchingLabeledHistory G S :=
      ⟨L, hnd, hfin, pairwise_of_mem_prefixIdeals_downwardClosed hnd hdown⟩
    refine ⟨H, DigraphPath.ext ?_⟩
    have hmap_eq : (nmHistoryToPath hm hBS H).vertices.map (fun x ↦ coalescencesOfConfig x.val) =
        p.vertices.map (fun x ↦ coalescencesOfConfig x.val) := by
      rw [map_coals_nmHistoryToPath hm hBS H, ← hIs_eq']
    refine List.map_injective_iff.mpr (fun x y hxy ↦ ?_) hmap_eq
    exact (NonmatchingRootConfig.toRootConfig hm).injective
      (coalescencesOfConfig_injective hm.1 (by simpa using hxy))⟩).symm
end NonmatchingHistories

/-! ### 3. Universal Counterexample and Sharp Repairs -/

section Example13
/-- For every `n ≥ 4` and every caterpillar species tree `S` with matching labels to
`pseudocaterpillarTree n`, `(pseudocaterpillarTree n, S)` fails the antipodal-leaf equivalence and
has strictly fewer root configurations than `pseudocaterpillarTree n`. -/
theorem example13_caterpillar_counterexample_all_labelings {n : ℕ} (hn : 4 ≤ n)
    {S : BinaryTreeShape ℕ} (hcat : IsCaterpillarTree S)
    (hm : HasMatchingLabels (pseudocaterpillarTree n) S) :
    ¬ (∀ x y, AreAntipodalLeaves S x y ↔ AreAntipodalLeaves (pseudocaterpillarTree n) x y) ∧
      numRootAncestralConfigs (pseudocaterpillarTree n) S <
        numMatchingAncestralConfigs (pseudocaterpillarTree n) := by
  have hBS := hm.isBranch_iff.mp (by rw [pseudocaterpillarTree_def]; exact isBranch_branch _ _)
  rcases isBranch_iff_exists_branch.mp hBS with ⟨S_l, S_r, rfl⟩
  have hnot : ¬ (∀ x y, AreAntipodalLeaves (.branch S_l S_r) x y ↔
      AreAntipodalLeaves (pseudocaterpillarTree n) x y) := by
    intro hant; rw [pseudocaterpillarTree_def] at hm hant
    have hsplit := (antipodalLeaves_iff_same_root_split hm).mp hant
    have hcl : (leafFinset (caterpillarTree (n - 2))).card = n - 2 := by
      rw [leafFinset_caterpillarTree (by omega), card_range]
    have hcr : (leafFinset (.branch (.leaf (n - 2)) (.leaf (n - 1)))).card = 2 := by
      rw [leafFinset_branch, leafFinset_leaf, leafFinset_leaf, ← insert_eq, card_pair (by omega)]
    rcases isCaterpillarTree_branch_iff.mp hcat with ⟨⟨_, rfl⟩, _⟩ | ⟨⟨_, rfl⟩, _⟩ <;>
      [rcases hsplit with ⟨hl, _⟩ | ⟨hl, _⟩; rcases hsplit with ⟨_, hr⟩ | ⟨_, hr⟩] <;>
      first
      | (have hc := congrArg Finset.card hl
         simp only [leafFinset_leaf, card_singleton] at hc; omega)
      | (have hc := congrArg Finset.card hr
         simp only [leafFinset_leaf, card_singleton] at hc; omega)
  have hne := mt (numRootAncestralConfigs_eq_numMatchingAncestralConfigs_iff_antipodalLeaves
    hm (isBranch_branch S_l S_r)).mp hnot
  exact ⟨hnot, lt_of_le_of_ne (numRootAncestralConfigs_le_numMatchingAncestralConfigs hm) hne⟩

/-- `pseudocaterpillarTree n` and `caterpillarTree n` have matching leaf labels for `n ≥ 3`. -/
theorem hasMatchingLabels_pseudocaterpillarTree_caterpillarTree {n : ℕ} (hn : 3 ≤ n) :
    HasMatchingLabels (pseudocaterpillarTree n) (caterpillarTree n) :=
  hasMatchingLabels_iff_leafFinset_eq.mpr
    ⟨isLeafLabeledTree_pseudocaterpillarTree hn, isLeafLabeledTree_caterpillarTree n, by
      rw [leafFinset_pseudocaterpillarTree hn, leafFinset_caterpillarTree (by omega)]⟩

/-- Exact count $c(\mathcal{P}_n, \mathcal{C}_n) = n - 2$ for every `n ≥ 4`. -/
theorem numRootAncestralConfigs_pseudocaterpillarTree_caterpillarTree {n : ℕ} (hn : 4 ≤ n) :
    numRootAncestralConfigs (pseudocaterpillarTree n) (caterpillarTree n) = n - 2 := by
  have hm := hasMatchingLabels_pseudocaterpillarTree_caterpillarTree (by omega : 3 ≤ n)
  have hBS : IsBranch (caterpillarTree n) := by
    rw [isBranch_def, numBranches_caterpillarTree]; omega
  rw [numRootAncestralConfigs_eq_card_filter_coalescenceIdeals hm hBS]
  have hS_eq : caterpillarTree n = .branch (caterpillarTree (n - 1)) (.leaf (n - 1)) := by
    rw [show n = (n - 2) + 2 by omega, caterpillarTree_add_two]; rfl
  have hS_tree := isLeafLabeledTree_caterpillarTree n; rw [hS_eq] at hS_tree
  have hnonant : nonAntipodalInternalSubtrees (pseudocaterpillarTree n) (caterpillarTree n) =
      internalSubtrees (caterpillarTree (n - 2)) := by
    ext u; simp only [mem_nonAntipodalInternalSubtrees_iff, pseudocaterpillarTree_def,
      nonRootInternalSubtrees_branch, mem_union, internalSubtrees_branch, internalSubtrees_leaf,
      union_empty, mem_insert, notMem_empty, or_false]
    refine ⟨?_, fun hu ↦ ⟨.inl hu, ?_⟩⟩
    · rintro ⟨hu_u, hnot⟩; rcases hu_u with hu_u | rfl
      · exact hu_u
      · refine (hnot ⟨n - 2, by simp, n - 1, by simp, ?_⟩).elim
        rw [hS_eq, areAntipodalLeaves_branch]
        exact .inl ⟨by rw [leafFinset_caterpillarTree (by omega), mem_range]; omega, by simp⟩
    · have hsub : leafFinset u ⊆ leafFinset (caterpillarTree (n - 1)) :=
        (leafFinset_subset_of_mem_subtrees (internalSubtrees_subset_subtrees _ hu)).trans (by
          rw [leafFinset_caterpillarTree (by omega), leafFinset_caterpillarTree (by omega)]
          exact range_mono (by omega))
      rw [hS_eq, not_hasAntipodalDescendants_branch_iff hS_tree
        (hsub.trans (by rw [leafFinset_branch]; exact subset_union_left))]
      exact .inl hsub
  have hflt : (coalescenceIdeals (pseudocaterpillarTree n)).filter (fun I ↦
        I ⊆ nonAntipodalInternalSubtrees (pseudocaterpillarTree n) (caterpillarTree n)) =
      fullCoalescenceIdeals (caterpillarTree (n - 2)) := by
    ext I; simp only [mem_filter, mem_coalescenceIdeals_iff, isCoalescenceIdeal_iff,
      mem_fullCoalescenceIdeals_iff, hnonant]
    refine ⟨fun ⟨⟨_, hdown⟩, hsub⟩ ↦ ⟨hsub, hdown⟩, fun ⟨hsub, hdown⟩ ↦ ⟨⟨hsub.trans ?_, hdown⟩,
      hsub⟩⟩
    rw [pseudocaterpillarTree_def, nonRootInternalSubtrees_branch]; exact subset_union_left
  rw [hflt, card_fullCoalescenceIdeals (isLeafLabeledTree_caterpillarTree (n - 2)),
    numMatchingAncestralConfigs_caterpillarTree]
  omega

/-- Canonical counterexample on $(\mathcal{P}_n, \mathcal{C}_n)$ for `n ≥ 5`. -/
theorem example13_counterexample {n : ℕ} (hn : 5 ≤ n) :
    HasMatchingLabels (pseudocaterpillarTree n) (caterpillarTree n) ∧
      ¬ (∀ x y, AreAntipodalLeaves (caterpillarTree n) x y ↔
        AreAntipodalLeaves (pseudocaterpillarTree n) x y) ∧
      numRootAncestralConfigs (pseudocaterpillarTree n) (caterpillarTree n) = n - 2 ∧
      numRootAncestralConfigs (pseudocaterpillarTree n) (caterpillarTree n) <
        numMatchingAncestralConfigs (pseudocaterpillarTree n) := by
  have hm := hasMatchingLabels_pseudocaterpillarTree_caterpillarTree (by omega : 3 ≤ n)
  have hcnt := example13_caterpillar_counterexample_all_labelings (by omega : 4 ≤ n)
    (isCaterpillarTree_caterpillarTree n) hm
  exact ⟨hm, hcnt.1, numRootAncestralConfigs_pseudocaterpillarTree_caterpillarTree (by omega),
    hcnt.2⟩

private theorem isCaterpillarTree_of_caterpillarLikeFamily {S : BinaryTreeShape ℕ}
    {baseLabel : ℕ} :
    ∀ k : ℕ, IsCaterpillarTree (caterpillarLikeFamily S baseLabel k) → IsCaterpillarTree S
  | 0, h => h
  | k + 1, h => by
    simp only [caterpillarLikeFamily_succ, isCaterpillarTree_branch_iff] at h
    rcases h with ⟨⟨a, ha⟩, _⟩ | ⟨_, hl⟩
    · exact isCaterpillarTree_of_caterpillarLikeFamily k (ha ▸ isCaterpillarTree_leaf a)
    · exact isCaterpillarTree_of_caterpillarLikeFamily k hl

private theorem leafFinset_caterpillarLikeFamily_pcat {p : ℕ} (hp : 3 ≤ p) :
    ∀ k : ℕ, leafFinset (caterpillarLikeFamily (pseudocaterpillarTree p) p k) = range (p + k)
  | 0 => by simp [leafFinset_pseudocaterpillarTree hp]
  | k + 1 => by
    rw [caterpillarLikeFamily_succ, leafFinset_branch,
      leafFinset_caterpillarLikeFamily_pcat hp k, leafFinset_leaf,
      show p + (k + 1) = (p + k) + 1 by omega, Finset.range_add_one, insert_eq, union_comm]

/-- Sharp repair via $(n, p)$-pseudocaterpillars `pPseudocaterpillar n p` with `4 ≤ p` and
`p + 1 ≤ n` paired with `caterpillarTree n`. -/
theorem example13_pPseudocaterpillar_caterpillar {n p : ℕ} (hp : 4 ≤ p) (hpn : p + 1 ≤ n) :
    pPseudocaterpillar n p ≠ caterpillarTree n ∧
      ¬ IsCaterpillarTree (pPseudocaterpillar n p) ∧
      HasMatchingLabels (pPseudocaterpillar n p) (caterpillarTree n) ∧
      (∀ x y, AreAntipodalLeaves (caterpillarTree n) x y ↔
        AreAntipodalLeaves (pPseudocaterpillar n p) x y) ∧
      rootAncestralConfigs (pPseudocaterpillar n p) (caterpillarTree n) =
        matchingAncestralConfigs (pPseudocaterpillar n p) ∧
      numRootAncestralConfigs (pPseudocaterpillar n p) (caterpillarTree n) =
        numMatchingAncestralConfigs (pPseudocaterpillar n p) ∧
      numRootAncestralConfigs (pPseudocaterpillar n p) (caterpillarTree n) = n + p - 4 := by
  have hnot_pcat : ¬ IsCaterpillarTree (pseudocaterpillarTree p) := by
    rw [pseudocaterpillarTree_def, isCaterpillarTree_branch_iff]
    rintro (⟨⟨_, ha⟩, _⟩ | ⟨⟨_, hb⟩, _⟩)
    · rw [show p - 2 = (p - 4) + 2 by omega, caterpillarTree_add_two] at ha; cases ha
    · cases hb
  have hnot_cat : ¬ IsCaterpillarTree (pPseudocaterpillar n p) := fun h ↦
    hnot_pcat (isCaterpillarTree_of_caterpillarLikeFamily (n - p) h)
  have hne : pPseudocaterpillar n p ≠ caterpillarTree n := fun heq ↦
    hnot_cat (heq ▸ isCaterpillarTree_caterpillarTree n)
  have hG_eq : pPseudocaterpillar n p = .branch
      (caterpillarLikeFamily (pseudocaterpillarTree p) p (n - p - 1)) (.leaf (n - 1)) := by
    conv_lhs =>
      rw [pPseudocaterpillar_def, show n - p = (n - p - 1) + 1 by omega, caterpillarLikeFamily_succ,
        show p + (n - p - 1) = n - 1 by omega]
  have hS_eq : caterpillarTree n = .branch (caterpillarTree (n - 1)) (.leaf (n - 1)) := by
    rw [show n = (n - 2) + 2 by omega, caterpillarTree_add_two]; rfl
  have hm : HasMatchingLabels (pPseudocaterpillar n p) (caterpillarTree n) := by
    refine hasMatchingLabels_iff_leafFinset_eq.mpr
      ⟨isLeafLabeledTree_pPseudocaterpillar (by omega), isLeafLabeledTree_caterpillarTree n, ?_⟩
    rw [hG_eq, hS_eq, leafFinset_branch, leafFinset_branch,
      leafFinset_caterpillarLikeFamily_pcat (by omega), leafFinset_caterpillarTree (by omega),
      show p + (n - p - 1) = n - 1 by omega]
  have hant : ∀ x y, AreAntipodalLeaves (caterpillarTree n) x y ↔
      AreAntipodalLeaves (pPseudocaterpillar n p) x y := by
    have hm' := hm; rw [hG_eq, hS_eq] at hm' ⊢; rw [antipodalLeaves_iff_same_root_split hm']
    refine .inl ⟨?_, rfl⟩
    rw [leafFinset_caterpillarTree (by omega), leafFinset_caterpillarLikeFamily_pcat (by omega),
      show p + (n - p - 1) = n - 1 by omega]
  have hBS : IsBranch (caterpillarTree n) := by rw [hS_eq]; exact isBranch_branch _ _
  have hcfg :=
    (rootAncestralConfigs_eq_matchingAncestralConfigs_iff_antipodalLeaves hm hBS).mpr hant
  have hcard : numRootAncestralConfigs (pPseudocaterpillar n p) (caterpillarTree n) =
      numMatchingAncestralConfigs (pPseudocaterpillar n p) := by
    rw [numRootAncestralConfigs_def, numMatchingAncestralConfigs_def, hcfg]
  exact ⟨hne, hnot_cat, hm, hant, hcfg, hcard, by
    rw [hcard, numMatchingAncestralConfigs_pPseudocaterpillar (by omega) (by omega)]⟩

/-- Nonmatching species tree $S_n = (\mathcal{P}_{n-2}, (n - 2, n - 1))$ sharing the root leaf
split of `pseudocaterpillarTree n` for `n ≥ 5`. -/
@[expose] def repairedPseudocaterpillarSpeciesTree (n : ℕ) : BinaryTreeShape ℕ :=
  .branch (pseudocaterpillarTree (n - 2)) (.branch (.leaf (n - 2)) (.leaf (n - 1)))

lemma repairedPseudocaterpillarSpeciesTree_def (n : ℕ) :
    repairedPseudocaterpillarSpeciesTree n =
      .branch (pseudocaterpillarTree (n - 2)) (.branch (.leaf (n - 2)) (.leaf (n - 1))) := rfl

/-- Sharp repair for fixed gene tree `pseudocaterpillarTree n` (`n ≥ 5`) using the nonmatching
species tree `repairedPseudocaterpillarSpeciesTree n`. -/
theorem example13_repaired_pseudocaterpillar {n : ℕ} (hn : 5 ≤ n) :
    repairedPseudocaterpillarSpeciesTree n ≠ pseudocaterpillarTree n ∧
      HasMatchingLabels (pseudocaterpillarTree n) (repairedPseudocaterpillarSpeciesTree n) ∧
      (∀ x y, AreAntipodalLeaves (repairedPseudocaterpillarSpeciesTree n) x y ↔
        AreAntipodalLeaves (pseudocaterpillarTree n) x y) ∧
      rootAncestralConfigs (pseudocaterpillarTree n) (repairedPseudocaterpillarSpeciesTree n) =
        matchingAncestralConfigs (pseudocaterpillarTree n) ∧
      numRootAncestralConfigs (pseudocaterpillarTree n) (repairedPseudocaterpillarSpeciesTree n) =
        numMatchingAncestralConfigs (pseudocaterpillarTree n) ∧
      numRootAncestralConfigs (pseudocaterpillarTree n) (repairedPseudocaterpillarSpeciesTree n) =
        2 * (n - 2) := by
  have hne : repairedPseudocaterpillarSpeciesTree n ≠ pseudocaterpillarTree n := by
    intro heq; rw [repairedPseudocaterpillarSpeciesTree_def] at heq
    conv at heq => rhs; rw [pseudocaterpillarTree_def]
    injection heq with hl _
    rw [pseudocaterpillarTree_def, show n - 2 = (n - 4) + 2 by omega, caterpillarTree_add_two] at hl
    injection hl with _ h2; cases h2
  have hS_tree : IsLeafLabeledTree (repairedPseudocaterpillarSpeciesTree n) := by
    rw [repairedPseudocaterpillarSpeciesTree_def, isLeafLabeledTree_branch]
    refine ⟨isLeafLabeledTree_pseudocaterpillarTree (by omega), by simp; omega, ?_⟩
    rw [leafFinset_pseudocaterpillarTree (by omega), leafFinset_branch, leafFinset_leaf,
      leafFinset_leaf]
    simp only [disjoint_union_right, disjoint_singleton_right, mem_range]; omega
  have hm :
      HasMatchingLabels (pseudocaterpillarTree n) (repairedPseudocaterpillarSpeciesTree n) := by
    refine hasMatchingLabels_iff_leafFinset_eq.mpr
      ⟨isLeafLabeledTree_pseudocaterpillarTree (by omega), hS_tree, ?_⟩
    rw [leafFinset_pseudocaterpillarTree (by omega), repairedPseudocaterpillarSpeciesTree_def,
      leafFinset_branch, leafFinset_pseudocaterpillarTree (by omega), leafFinset_branch,
      leafFinset_leaf, leafFinset_leaf]
    ext x; simp only [mem_range, mem_union, mem_singleton]; omega
  have hant : ∀ x y, AreAntipodalLeaves (repairedPseudocaterpillarSpeciesTree n) x y ↔
      AreAntipodalLeaves (pseudocaterpillarTree n) x y := by
    have hm' := hm
    rw [pseudocaterpillarTree_def, repairedPseudocaterpillarSpeciesTree_def] at hm' ⊢
    rw [antipodalLeaves_iff_same_root_split hm']
    exact .inl ⟨by rw [leafFinset_pseudocaterpillarTree (by omega),
      leafFinset_caterpillarTree (by omega)], rfl⟩
  have hBS : IsBranch (repairedPseudocaterpillarSpeciesTree n) := by
    rw [repairedPseudocaterpillarSpeciesTree_def]; exact isBranch_branch _ _
  have hcfg :=
    (rootAncestralConfigs_eq_matchingAncestralConfigs_iff_antipodalLeaves hm hBS).mpr hant
  have hcard : numRootAncestralConfigs (pseudocaterpillarTree n)
        (repairedPseudocaterpillarSpeciesTree n) =
      numMatchingAncestralConfigs (pseudocaterpillarTree n) := by
    rw [numRootAncestralConfigs_def, numMatchingAncestralConfigs_def, hcfg]
  exact ⟨hne, hm, hant, hcfg, hcard, by
    rw [hcard, numMatchingAncestralConfigs_pseudocaterpillarTree (by omega)]⟩
end Example13

/-! ### 4. Disanto–Rosenberg (2017) Non-Symmetry Counterexample -/

section DisantoRosenberg
/-- Relabeled caterpillar species tree obtained from `caterpillarTree n` by swapping leaf labels
`n - 3` and `n - 1`. -/
@[expose] def disantoCaterpillar (n : ℕ) : BinaryTreeShape ℕ :=
  mapTreeLabels (Equiv.swap (n - 3) (n - 1)) (caterpillarTree n)
lemma disantoCaterpillar_def (n : ℕ) :
    disantoCaterpillar n = mapTreeLabels (Equiv.swap (n - 3) (n - 1)) (caterpillarTree n) := rfl
theorem isCaterpillarTree_disantoCaterpillar (n : ℕ) : IsCaterpillarTree (disantoCaterpillar n) :=
  (isCaterpillarTree_caterpillarTree n).mapTreeLabels _
theorem isLeafLabeledTree_disantoCaterpillar (n : ℕ) : IsLeafLabeledTree (disantoCaterpillar n) :=
  isLeafLabeledTree_mapTreeLabels (Equiv.swap (n - 3) (n - 1)).injective
    (isLeafLabeledTree_caterpillarTree n)
theorem numMatchingAncestralConfigs_disantoCaterpillar (n : ℕ) :
    numMatchingAncestralConfigs (disantoCaterpillar n) = n - 1 := by
  rw [disantoCaterpillar_def,
    numMatchingAncestralConfigs_mapTreeLabels (Equiv.swap (n - 3) (n - 1)).injective
      (isLeafLabeledTree_caterpillarTree n),
    numMatchingAncestralConfigs_caterpillarTree]
private theorem leafFinset_disantoCaterpillar {n : ℕ} (hn : 1 ≤ n) :
    leafFinset (disantoCaterpillar n) = range n := by
  rw [disantoCaterpillar_def, leafFinset_mapTreeLabels, leafFinset_caterpillarTree hn]
  have hlt : ∀ y < n, Equiv.swap (n - 3) (n - 1) y < n := fun y hy ↦ by
    simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  ext x; simp only [mem_image, mem_range]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hlt y hy,
    fun hx ↦ ⟨(Equiv.swap (n - 3) (n - 1)) x, hlt x hx, by simp⟩⟩
theorem hasMatchingLabels_pseudocaterpillarTree_disantoCaterpillar {n : ℕ} (hn : 3 ≤ n) :
    HasMatchingLabels (pseudocaterpillarTree n) (disantoCaterpillar n) :=
  hasMatchingLabels_iff_leafFinset_eq.mpr
    ⟨isLeafLabeledTree_pseudocaterpillarTree hn, isLeafLabeledTree_disantoCaterpillar n, by
      rw [leafFinset_pseudocaterpillarTree hn, leafFinset_disantoCaterpillar (by omega)]⟩
private theorem card_filter_coalescenceIdeals_union {α : Type*} [DecidableEq α]
    {G A B : BinaryTreeShape α} (hdisj : Disjoint (internalSubtrees A) (internalSubtrees B))
    (hsub_nr : internalSubtrees A ∪ internalSubtrees B ⊆ nonRootInternalSubtrees G) :
    ((coalescenceIdeals G).filter (fun I ↦ I ⊆ internalSubtrees A ∪ internalSubtrees B)).card =
      (fullCoalescenceIdeals A).card * (fullCoalescenceIdeals B).card := by
  rw [← card_product]; symm; refine card_bij (fun P _ ↦ P.1 ∪ P.2) ?_ ?_ ?_
  · rintro ⟨I₁, I₂⟩ hP; rcases mem_product.mp hP with ⟨hI₁, hI₂⟩
    rcases mem_fullCoalescenceIdeals_iff.mp hI₁ with ⟨h1, hd1⟩
    rcases mem_fullCoalescenceIdeals_iff.mp hI₂ with ⟨h2, hd2⟩
    rw [mem_filter, mem_coalescenceIdeals_iff, isCoalescenceIdeal_iff]
    exact ⟨⟨(union_subset_union h1 h2).trans hsub_nr, fun u hu ↦ (mem_union.mp hu).elim
      (fun h ↦ (hd1 u h).trans subset_union_left)
      (fun h ↦ (hd2 u h).trans subset_union_right)⟩, union_subset_union h1 h2⟩
  · rintro ⟨I₁, I₂⟩ hP ⟨J₁, J₂⟩ hQ heq; rcases mem_product.mp hP with ⟨hI₁, hI₂⟩
    rcases mem_product.mp hQ with ⟨hJ₁, hJ₂⟩
    have s1 := (mem_fullCoalescenceIdeals_iff.mp hI₁).1
    have s2 := (mem_fullCoalescenceIdeals_iff.mp hI₂).1
    have t1 := (mem_fullCoalescenceIdeals_iff.mp hJ₁).1
    have t2 := (mem_fullCoalescenceIdeals_iff.mp hJ₂).1
    have h1 : (I₁ ∪ I₂) ∩ internalSubtrees A = (J₁ ∪ J₂) ∩ internalSubtrees A := by rw [heq]
    have h2 : (I₁ ∪ I₂) ∩ internalSubtrees B = (J₁ ∪ J₂) ∩ internalSubtrees B := by rw [heq]
    rw [union_inter_distrib_right, inter_eq_left.mpr s1,
      disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left s2), union_empty,
      union_inter_distrib_right, inter_eq_left.mpr t1,
      disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left t2), union_empty] at h1
    rw [union_inter_distrib_right, inter_eq_left.mpr s2,
      disjoint_iff_inter_eq_empty.mp (hdisj.mono_left s1), empty_union,
      union_inter_distrib_right, inter_eq_left.mpr t2,
      disjoint_iff_inter_eq_empty.mp (hdisj.mono_left t1), empty_union] at h2
    exact Prod.ext h1 h2
  · intro I hI; rcases mem_filter.mp hI with ⟨hIci, hsub⟩
    rcases mem_coalescenceIdeals_iff.mp hIci with ⟨_, hdown⟩
    refine ⟨(I ∩ internalSubtrees A, I ∩ internalSubtrees B), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_fullCoalescenceIdeals_iff.mpr ⟨inter_subset_right, fun u hu ↦ subset_inter
        (hdown u (mem_inter.mp hu).1)
        (internalSubtrees_subset_of_mem_internalSubtrees (mem_inter.mp hu).2)⟩
    · exact mem_fullCoalescenceIdeals_iff.mpr ⟨inter_subset_right, fun u hu ↦ subset_inter
        (hdown u (mem_inter.mp hu).1)
        (internalSubtrees_subset_of_mem_internalSubtrees (mem_inter.mp hu).2)⟩
    · dsimp only; rw [← inter_union_distrib_left, inter_eq_left.mpr hsub]
/-- Exact count $c(\mathcal{P}_n, \mathrm{disantoCaterpillar}\ n) = 2(n - 3)$ for `n ≥ 4`. -/
theorem numRootAncestralConfigs_pseudocaterpillarTree_disantoCaterpillar {n : ℕ} (hn : 4 ≤ n) :
    numRootAncestralConfigs (pseudocaterpillarTree n) (disantoCaterpillar n) = 2 * (n - 3) := by
  have hm := hasMatchingLabels_pseudocaterpillarTree_disantoCaterpillar (by omega : 3 ≤ n)
  have hBS : IsBranch (disantoCaterpillar n) := by
    rw [isBranch_def, disantoCaterpillar_def, numBranches_mapTreeLabels,
      numBranches_caterpillarTree]; omega
  rw [numRootAncestralConfigs_eq_card_filter_coalescenceIdeals hm hBS]
  let Sl := mapTreeLabels (Equiv.swap (n - 3) (n - 1)) (caterpillarTree (n - 1))
  have hcat_n : caterpillarTree n = .branch (caterpillarTree (n - 1)) (.leaf (n - 1)) := by
    rw [show n = (n - 2) + 2 by omega, caterpillarTree_add_two]; rfl
  have hS_eq : disantoCaterpillar n = .branch Sl (.leaf (n - 3)) := by
    rw [disantoCaterpillar_def, hcat_n, mapTreeLabels_branch, mapTreeLabels_leaf,
      Equiv.swap_apply_right]
  have hS_tree := isLeafLabeledTree_disantoCaterpillar n; rw [hS_eq] at hS_tree
  have hSl_leaf : leafFinset Sl = (range n).erase (n - 3) := by
    have hdisj := (isLeafLabeledTree_branch.mp hS_tree).2.2
    have hunion := leafFinset_disantoCaterpillar (by omega : 1 ≤ n)
    rw [hS_eq, leafFinset_branch, leafFinset_leaf] at hunion
    rw [leafFinset_leaf, disjoint_singleton_right] at hdisj
    ext x; have hx := congrArg (x ∈ ·) hunion
    simp only [mem_union, mem_singleton, mem_erase] at hx ⊢
    exact ⟨fun hx' ↦ ⟨fun heq ↦ hdisj (heq ▸ hx'), hx.mp (.inl hx')⟩,
      fun ⟨hne, hx'⟩ ↦ (hx.mpr hx').resolve_right hne⟩
  let A := caterpillarTree (n - 3)
  let B := BinaryTreeShape.branch (.leaf (n - 2)) (.leaf (n - 1))
  have hcat_eq : caterpillarTree (n - 2) = .branch A (.leaf (n - 3)) := by
    rw [show n - 2 = (n - 4) + 2 by omega, caterpillarTree_add_two]
    simp only [show n - 4 + 1 = n - 3 by omega, A]
  have hnonant : nonAntipodalInternalSubtrees (pseudocaterpillarTree n) (disantoCaterpillar n) =
      internalSubtrees A ∪ internalSubtrees B := by
    ext u; rw [mem_nonAntipodalInternalSubtrees_iff, pseudocaterpillarTree_def,
      nonRootInternalSubtrees_branch, hcat_eq, internalSubtrees_branch, internalSubtrees_leaf,
      union_empty, mem_union, mem_insert, mem_union]
    have hsub_Sl : ∀ t : BinaryTreeShape ℕ, leafFinset t ⊆ leafFinset Sl →
        ¬ HasAntipodalDescendants (disantoCaterpillar n) t := fun t ht ↦ by
      rw [hS_eq, not_hasAntipodalDescendants_branch_iff hS_tree
        (ht.trans (by rw [leafFinset_branch]; exact subset_union_left))]
      exact .inl ht
    refine ⟨fun ⟨hu, hnot⟩ ↦ ?_, fun hu ↦ ?_⟩
    · rcases hu with (rfl | huA) | huB
      · have h0 : 0 ∈ leafFinset (A.branch (.leaf (n - 3))) := by
          rw [leafFinset_branch, mem_union, leafFinset_caterpillarTree (by omega), mem_range]
          omega
        exact (hnot ⟨0, h0, n - 3, by simp, by
          rw [hS_eq, areAntipodalLeaves_branch]
          exact .inl ⟨by rw [hSl_leaf, mem_erase, mem_range]; omega, by simp⟩⟩).elim
      · exact .inl huA
      · exact .inr huB
    · rcases hu with huA | huB
      · refine ⟨.inl (.inr huA), hsub_Sl u ?_⟩
        refine (leafFinset_subset_of_mem_subtrees
          (internalSubtrees_subset_subtrees _ huA)).trans ?_
        rw [leafFinset_caterpillarTree (by omega), hSl_leaf]
        intro x hx; rw [mem_range] at hx; rw [mem_erase, mem_range]; omega
      · refine ⟨.inr huB, hsub_Sl u ?_⟩
        refine (leafFinset_subset_of_mem_subtrees
          (internalSubtrees_subset_subtrees _ huB)).trans ?_
        rw [hSl_leaf, leafFinset_branch, leafFinset_leaf, leafFinset_leaf]
        intro x hx; simp only [mem_union, mem_singleton] at hx; rw [mem_erase, mem_range]; omega
  have hdisj_int : Disjoint (internalSubtrees A) (internalSubtrees B) := by
    refine disjoint_internalSubtrees_of_disjoint_leafFinset ?_
    rw [leafFinset_caterpillarTree (by omega), leafFinset_branch, leafFinset_leaf,
      leafFinset_leaf]
    simp only [disjoint_union_right, disjoint_singleton_right, mem_range]; omega
  have hsub_nr : internalSubtrees A ∪ internalSubtrees B ⊆
      nonRootInternalSubtrees (pseudocaterpillarTree n) := by
    rw [pseudocaterpillarTree_def, nonRootInternalSubtrees_branch, hcat_eq, internalSubtrees_branch]
    exact union_subset_union (subset_union_left.trans (subset_insert _ _)) Subset.rfl
  have hB_tree : IsLeafLabeledTree B := by simp [B]; omega
  rw [hnonant, card_filter_coalescenceIdeals_union hdisj_int hsub_nr,
    card_fullCoalescenceIdeals (isLeafLabeledTree_caterpillarTree (n - 3)),
    card_fullCoalescenceIdeals hB_tree, numMatchingAncestralConfigs_caterpillarTree,
    numMatchingAncestralConfigs_branch hB_tree, numMatchingAncestralConfigs_leaf,
    numMatchingAncestralConfigs_leaf]
  omega
/-- For `n ≥ 6`, `disantoCaterpillar n` is a caterpillar with matching labels to
`pseudocaterpillarTree n` satisfying
$c(\mathcal{P}_n, \mathrm{disantoCaterpillar}\ n) > c(\mathrm{disantoCaterpillar}\ n)$. -/
theorem disanto_rosenberg_pseudocaterpillar_caterpillar_gt {n : ℕ} (hn : 6 ≤ n) :
    IsCaterpillarTree (disantoCaterpillar n) ∧
      HasMatchingLabels (pseudocaterpillarTree n) (disantoCaterpillar n) ∧
      numMatchingAncestralConfigs (disantoCaterpillar n) <
        numRootAncestralConfigs (pseudocaterpillarTree n) (disantoCaterpillar n) := by
  refine ⟨isCaterpillarTree_disantoCaterpillar n,
    hasMatchingLabels_pseudocaterpillarTree_disantoCaterpillar (by omega), ?_⟩
  rw [numMatchingAncestralConfigs_disantoCaterpillar,
    numRootAncestralConfigs_pseudocaterpillarTree_disantoCaterpillar (by omega)]
  omega
/-- Equality of $c(\mathcal{P}_5, \mathrm{disantoCaterpillar}\ 5)$ and
$c(\mathrm{disantoCaterpillar}\ 5)$ at `n = 5` (threshold of the Disanto–Rosenberg family). -/
theorem numRootAncestralConfigs_pseudocaterpillarTree_disantoCaterpillar_five :
    numRootAncestralConfigs (pseudocaterpillarTree 5) (disantoCaterpillar 5) =
      numMatchingAncestralConfigs (disantoCaterpillar 5) := by
  rw [numRootAncestralConfigs_pseudocaterpillarTree_disantoCaterpillar (by decide),
    numMatchingAncestralConfigs_disantoCaterpillar]
end DisantoRosenberg

end Papers.arxiv_2111_10456

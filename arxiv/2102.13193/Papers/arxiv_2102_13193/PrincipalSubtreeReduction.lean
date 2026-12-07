module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Dubinsky, César Massri, Gabriel
   Taubin, "Minimum Spanning Tree Cycle Intersection Problem", arXiv:2102.13193 (v2),
   https://arxiv.org/abs/2102.13193, DOI: https://doi.org/10.1016/j.dam.2021.01.031. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13193.InterbranchReduction

/-!
# Minimum Spanning Tree Cycle Intersection: Principal Subtree Reduction

Formalization of Section 4.5 (Definition of principal subtrees, Lemma `\label{lemma:partition}`,
and Corollary `\label{corollary:reduction2}`, `main.tex`, lines 1272–1341) of Manuel Dubinsky,
César Massri, and Gabriel Taubin, *Minimum Spanning Tree Cycle Intersection Problem*
(`arXiv:2102.13193v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.13193».principalSubtreeVerts`,
  `Papers.«arxiv-2102.13193».principalSubtree`, `Papers.«arxiv-2102.13193».principalSubgraph`,
  `Papers.«arxiv-2102.13193».principalStarTree`,
  `Papers.«arxiv-2102.13193».isTree_principalSubtree`,
  `Papers.«arxiv-2102.13193».card_neighborSet_principalSubtree_root_eq_one`,
  `Papers.«arxiv-2102.13193».degree_principalSubtree_root_eq_one`
* `Papers.«arxiv-2102.13193».treeIntersectionNumber_eq_sum_principalSubgraph`
* `Papers.«arxiv-2102.13193».treeIntersectionNumber_starGraph_eq_sum_principalSubgraph`,
  `Papers.«arxiv-2102.13193».exists_principalSubgraph_lt`,
  `Papers.«arxiv-2102.13193».exists_principalSubgraph_lt_of_isStar`

## Source correspondence

* Section 4.5 (`main.tex`, lines 1272–1276): principal subtrees `T_w` and induced subgraphs
  `G_w`.
* Section 4.5 (`\label{lemma:partition}`, `main.tex`, lines 1282–1301): partition of
  `treeIntersectionNumber G T` across principal subgraphs when `interbranchCycleEdges = ∅`.
* Section 4.5 (`\label{corollary:reduction2}`, `main.tex`, lines 1307–1341): principal-subtree
  inheritance of strict counterexamples
  (`treeIntersectionNumber_starGraph_eq_sum_principalSubgraph`, `exists_principalSubgraph_lt`,
  `exists_principalSubgraph_lt_of_isStar`).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_13193

open SimpleGraph

/-! ### 1. Chord-Pair Helpers and Rooted-Tree Child Decomposition -/

section Helpers

variable {V : Type*}

private lemma mem_coTree_edgeSet_iff'' {G T : SimpleGraph V} {e : Sym2 V} :
    e ∈ (G.coTree T).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ T.edgeSet := by
  rw [edgeSet_coTree]; rfl

private noncomputable def chordPairInd' (T : SimpleGraph V) (hT : T.IsTree)
    (e₁ e₂ : Sym2 V) : ℕ := by
  classical
  exact if e₁ ≠ e₂ ∧ ∃ f, f ∈ (hT.uniquePath e₁.out.1 e₁.out.2).edges ∧
      f ∈ (hT.uniquePath e₂.out.1 e₂.out.2).edges then 1 else 0

private lemma chordPairInd'_eq_cycleIntersectsIndicator {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (G.coTree T).edgeSet) (he₂ : e₂ ∈ (G.coTree T).edgeSet) :
    chordPairInd' T hT e₁ e₂ =
      cycleIntersectsIndicator G T (treeCycleOfEdge hTG hT he₁)
        (treeCycleOfEdge hTG hT he₂) := by
  classical
  have hiff : cycleIntersectsIndicator G T (treeCycleOfEdge hTG hT he₁)
        (treeCycleOfEdge hTG hT he₂) = 1 ↔
      e₁ ≠ e₂ ∧ ∃ f, f ∈ (hT.uniquePath e₁.out.1 e₁.out.2).edges ∧
        f ∈ (hT.uniquePath e₂.out.1 e₂.out.2).edges := by
    rw [cycleIntersectsIndicator_eq_one_iff, Ne, treeCycleOfEdge_inj, and_comm]
    have hr {e f} (he : e ∈ (G.coTree T).edgeSet) (h : f ∈ (treeCycleOfEdge hTG hT he).edges)
        (hfT : f ∈ T.edgeSet) := ((mem_edges_treeCycleOfEdge_iff hTG hT he).mp h).resolve_left
      fun h' ↦ (mem_coTree_edgeSet_iff''.mp he).2 (h' ▸ hfT)
    exact and_congr_right fun _ ↦ ⟨fun ⟨f, h1, h2, hfT⟩ ↦ ⟨f, hr he₁ h1 hfT, hr he₂ h2 hfT⟩,
      fun ⟨f, h1, h2⟩ ↦ ⟨f, (mem_edges_treeCycleOfEdge_iff hTG hT he₁).mpr (.inr h1),
        (mem_edges_treeCycleOfEdge_iff hTG hT he₂).mpr (.inr h2),
        (hT.uniquePath _ _).edges_subset_edgeSet h1⟩⟩
  dsimp only [chordPairInd']
  split_ifs with h
  · exact (hiff.mpr h).symm
  · rcases cycleIntersectsIndicator_eq_zero_or_one G T (treeCycleOfEdge hTG hT he₁)
        (treeCycleOfEdge hTG hT he₂) with h0 | h1
    · exact h0.symm
    · exact (h (hiff.mp h1)).elim

private lemma two_mul_treeIntersectionNumber_eq_sum_coTree' [Fintype V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree) [Fintype (G.coTree T).edgeSet] :
    2 * treeIntersectionNumber G T =
      ∑ x ∈ (G.coTree T).edgeFinset, ∑ y ∈ (G.coTree T).edgeFinset, chordPairInd' T hT x y := by
  classical
  rw [two_mul_treeIntersectionNumber, ← Finset.sum_coe_sort (treeCycles G T),
    ← (treeCycleEquivCoTreeEdge hTG hT).sum_comp,
    Finset.sum_subtype _ (fun _ ↦ mem_edgeFinset)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coe_treeCycleEquivCoTreeEdge_apply, cycleIntersectionNumber_def,
    ← Finset.sum_coe_sort (treeCycles G T), ← (treeCycleEquivCoTreeEdge hTG hT).sum_comp,
    Finset.sum_subtype _ (fun _ ↦ mem_edgeFinset)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [coe_treeCycleEquivCoTreeEdge_apply,
    ← chordPairInd'_eq_cycleIntersectsIndicator hTG hT x.2 y.2]

private lemma existsUnique_child_sector_of_ne {T : SimpleGraph V} (hT : T.IsTree)
    (v : V) {x : V} (hx : x ≠ v) :
    ∃! w : V, T.Adj v w ∧ x ∈ hT.sector v w := by
  have h0 : x ∈ hT.sector v v ∧ x ≠ v := ⟨by simp, hx⟩
  obtain ⟨w, ⟨hw1, hw2⟩, huniq⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp h0
  exact ⟨w, ⟨hw1.adj, hw2⟩, fun w' ⟨hadj, hsec⟩ ↦
    huniq w' ⟨⟨hadj, hT.isAncestor_root v w'⟩, hsec⟩⟩

private lemma notMem_sector_of_adj {T : SimpleGraph V} (hT : T.IsTree) {v w : V}
    (hvw : T.Adj v w) : v ∉ hT.sector v w := fun hv ↦
  hvw.ne (hT.isAncestor_root_iff.mp hv).symm

private lemma sym2_map_val_injective {p : V → Prop} :
    Function.Injective (Sym2.map (Subtype.val : {x // p x} → V)) := by
  intro e₁ e₂ h
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Sym2.eq_iff.mpr (.inl ⟨Subtype.ext h1, Subtype.ext h2⟩)
  · exact Sym2.eq_iff.mpr (.inr ⟨Subtype.ext h1, Subtype.ext h2⟩)

end Helpers

/-! ### 2. Principal Subtrees and Induced Subgraphs (`main.tex:1272-1276`) -/

section PrincipalSubtreeDefs

variable {V : Type*} [Fintype V]

/-- Finite vertex set of the principal subtree of `(T, v)` with respect to `w`:
`{v} ∪ {u | w ∈ vTu}` (`main.tex:1272-1276`). -/
noncomputable def principalSubtreeVerts {T : SimpleGraph V} (hT : T.IsTree)
    (v w : V) : Finset V := by
  classical
  exact insert v (Finset.univ.filter fun u ↦ u ∈ hT.sector v w)

@[simp, grind =]
theorem mem_principalSubtreeVerts_iff {T : SimpleGraph V} (hT : T.IsTree) {v w u : V} :
    u ∈ principalSubtreeVerts hT v w ↔ u = v ∨ hT.IsAncestor v w u := by
  classical
  change u ∈ insert v (Finset.univ.filter fun u ↦ u ∈ hT.sector v w) ↔ _
  simp [IsTree.mem_sector_iff]

/-- Set coercion of `principalSubtreeVerts`. -/
theorem coe_principalSubtreeVerts {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    (principalSubtreeVerts hT v w : Set V) = insert v (hT.sector v w) := by
  ext u; simp

theorem mem_principalSubtreeVerts_self {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    v ∈ principalSubtreeVerts hT v w := (mem_principalSubtreeVerts_iff hT).mpr (.inl rfl)

theorem mem_principalSubtreeVerts_child {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    w ∈ principalSubtreeVerts hT v w :=
  (mem_principalSubtreeVerts_iff hT).mpr (.inr (hT.self_mem_sector v w))

/-- The principal subtree `T_w` of `(T, v)` with respect to `w`. -/
noncomputable abbrev principalSubtree {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    SimpleGraph (principalSubtreeVerts hT v w : Set V) :=
  T.induce (principalSubtreeVerts hT v w : Set V)

/-- The subgraph `G_w` of `G` spanned by the vertices of `principalSubtree hT v w`. -/
noncomputable abbrev principalSubgraph (G : SimpleGraph V) {T : SimpleGraph V} (hT : T.IsTree)
    (v w : V) :
    SimpleGraph (principalSubtreeVerts hT v w : Set V) :=
  G.induce (principalSubtreeVerts hT v w : Set V)

/-- The restriction `G_w ∧ T_s` of `starGraph v` to `principalSubtreeVerts hT v w`. -/
noncomputable abbrev principalStarTree {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    SimpleGraph (principalSubtreeVerts hT v w : Set V) :=
  (starGraph v).induce (principalSubtreeVerts hT v w : Set V)

/-- Definitional unfolding of `principalSubtree`. -/
theorem principalSubtree_def {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    principalSubtree hT v w = T.induce (principalSubtreeVerts hT v w : Set V) := rfl

/-- Definitional unfolding of `principalSubgraph`. -/
theorem principalSubgraph_def (G : SimpleGraph V) {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    principalSubgraph G hT v w = G.induce (principalSubtreeVerts hT v w : Set V) := rfl

/-- Definitional unfolding of `principalStarTree`. -/
theorem principalStarTree_def {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    principalStarTree hT v w = (starGraph v).induce (principalSubtreeVerts hT v w : Set V) := rfl

/-- `principalSubtree` is a spanning subgraph of `principalSubgraph` when `T ≤ G`. -/
theorem principalSubtree_le_principalSubgraph {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) (v w : V) : principalSubtree hT v w ≤ principalSubgraph G hT v w :=
  fun _ _ h ↦ hTG h

/-- Restricting `starGraph v` to `principalSubtreeVerts hT v w` equals `starGraph` centered at
`⟨v, _⟩`. -/
theorem principalStarTree_eq_starGraph {T : SimpleGraph V} (hT : T.IsTree) (v w : V) :
    principalStarTree hT v w =
      starGraph ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩ := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [induce_adj, starGraph_adj, ne_eq, Subtype.mk.injEq]

/-- When `starGraph v ≤ G`, `G_w ⊓ (T_s|_w)` equals `starGraph` centered at `⟨v, _⟩`. -/
theorem principalSubgraph_inf_principalStarTree_eq_starGraph {G T : SimpleGraph V} {v : V}
    (hStarG : starGraph v ≤ G) (hT : T.IsTree) (w : V) :
    principalSubgraph G hT v w ⊓ principalStarTree hT v w =
      starGraph ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩ := by
  rw [principalStarTree_eq_starGraph]
  exact inf_of_le_right fun _ _ h ↦ hStarG ((starGraph_adj.mp h).elim fun hne hor ↦
    starGraph_adj.mpr ⟨fun heq ↦ hne (Subtype.ext heq),
      hor.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩)

/-- `starGraph ⟨v, _⟩` is a spanning subgraph of `principalSubgraph G hT v w` when
`starGraph v ≤ G`. -/
theorem starGraph_le_principalSubgraph {G T : SimpleGraph V} {v : V} (hStarG : starGraph v ≤ G)
    (hT : T.IsTree) (w : V) :
    starGraph ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩ ≤
      principalSubgraph G hT v w := by
  rw [← principalStarTree_eq_starGraph]
  exact fun _ _ h ↦ hStarG h

private lemma mem_principalSubtreeVerts_of_mem_uniquePath_support {T : SimpleGraph V}
    (hT : T.IsTree) {v w u : V} (hvw : T.Adj v w)
    (hu : u ∈ (principalSubtreeVerts hT v w : Set V)) :
    ∀ z ∈ (hT.uniquePath v u).support, z ∈ (principalSubtreeVerts hT v w : Set V) := by
  intro z hz
  rcases (mem_principalSubtreeVerts_iff hT).mp (Finset.mem_coe.mp hu) with huv | hu_sec
  · rw [huv, IsTree.uniquePath_self, Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
    exact Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)
  · have hconcat : hT.uniquePath v u = (Walk.cons hvw .nil).append (hT.uniquePath w u) := by
      have hp : (Walk.cons hvw (.nil : T.Walk w w)).IsPath := by simp [Walk.isPath_def, hvw.ne]
      rw [hT.uniquePath_eq_of_isPath hp]
      exact (hT.uniquePath_append_of_mem_support hu_sec).symm
    rw [hconcat, Walk.mem_support_append_iff] at hz
    rcases hz with hz_vw | hz_wu
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hz_vw
      rcases hz_vw with hzv | hzw
      · rw [hzv]; exact Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)
      · rw [hzw]; exact Finset.mem_coe.mpr (mem_principalSubtreeVerts_child hT v w)
    · have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hz_wu
      have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hu_sec
      have htri1 : T.dist v z ≤ T.dist v w + T.dist w z := hT.connected.dist_triangle
      have htri2 : T.dist v u ≤ T.dist v z + T.dist z u := hT.connected.dist_triangle
      exact Finset.mem_coe.mpr ((mem_principalSubtreeVerts_iff hT).mpr
        (Or.inr (hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega))))

/-- Every principal subtree `principalSubtree hT v w` for `T.Adj v w` is a tree. -/
theorem isTree_principalSubtree {T : SimpleGraph V} (hT : T.IsTree) {v w : V} (hvw : T.Adj v w) :
    (principalSubtree hT v w).IsTree := by
  let v₀ : (principalSubtreeVerts hT v w : Set V) :=
    ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩
  have hreach : ∀ a : (principalSubtreeVerts hT v w : Set V),
      (principalSubtree hT v w).Reachable v₀ a :=
    fun a ↦
      ⟨(hT.uniquePath v a.1).induce (principalSubtreeVerts hT v w : Set V)
        (mem_principalSubtreeVerts_of_mem_uniquePath_support hT hvw a.2)⟩
  exact ⟨{ preconnected := fun a b ↦ (hreach a).symm.trans (hreach b), nonempty := ⟨v₀⟩ },
    hT.isAcyclic.induce _⟩

/-- Lifting the unique path in `principalSubtree hT v w` along subtype inclusion recovers the
unique path in `T`. -/
theorem map_induce_uniquePath_principalSubtree {T : SimpleGraph V} (hT : T.IsTree) {v w : V}
    (hvw : T.Adj v w) (a b : (principalSubtreeVerts hT v w : Set V)) :
    ((isTree_principalSubtree hT hvw).uniquePath a b).map
        (Embedding.induce (principalSubtreeVerts hT v w : Set V)).toHom =
      hT.uniquePath a.1 b.1 := by
  have hp : (((isTree_principalSubtree hT hvw).uniquePath a b).map
      (Embedding.induce (principalSubtreeVerts hT v w : Set V)).toHom).IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact ((isTree_principalSubtree hT hvw).uniquePath_isPath a b).support_nodup.map
      Subtype.val_injective
  exact hT.uniquePath_eq_of_isPath hp

/-- The root `⟨v, _⟩` has neighbor set cardinality `1` in `principalSubtree hT v w` when
`T.Adj v w`. -/
theorem card_neighborSet_principalSubtree_root_eq_one {T : SimpleGraph V} (hT : T.IsTree)
    {v w : V} (hvw : T.Adj v w) :
    Nat.card ((principalSubtree hT v w).neighborSet
      ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩) = 1 := by
  classical
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree, degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨w, Finset.mem_coe.mpr (mem_principalSubtreeVerts_child hT v w)⟩, hvw, fun x hx ↦ ?_⟩
  have hx' : T.Adj v x.1 := hx
  rcases (mem_principalSubtreeVerts_iff hT).mp (Finset.mem_coe.mp x.2) with hxv | hx_sec
  · exact (hx'.ne hxv.symm).elim
  · by_contra hne
    have hxw : x.1 ≠ w := fun h ↦ hne (Subtype.ext h)
    have hdj := hT.disjoint_sector_of_isChild_ne (o := v) (u := v)
      ⟨hx', hT.isAncestor_root v x.1⟩ ⟨hvw, hT.isAncestor_root v w⟩ hxw
    exact Set.disjoint_left.mp hdj (hT.self_mem_sector v x.1) hx_sec

/-- The root `⟨v, _⟩` has degree `1` in `principalSubtree hT v w` when `T.Adj v w`. -/
theorem degree_principalSubtree_root_eq_one {T : SimpleGraph V} (hT : T.IsTree)
    {v w : V} (hvw : T.Adj v w) [DecidableRel T.Adj] :
    (principalSubtree hT v w).degree
      ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩ = 1 := by
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact card_neighborSet_principalSubtree_root_eq_one hT hvw

end PrincipalSubtreeDefs

/-! ### 3. Partition Lemma and Principal-Subtree Reduction -/

section PartitionAndReduction

variable {V : Type*} [Fintype V]

private lemma edge_endpoints_mem_principalSubtreeVerts {G T : SimpleGraph V} (hTG : T ≤ G)
    (hT : T.IsTree) {v : V}
    (hno_ib : ∀ e ∈ (G.coTree T).edgeSet, ¬ IsInterbranchCycleEdge hTG hT v e)
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃! w : V, T.Adj v w ∧ ∀ x ∈ e, x ∈ principalSubtreeVerts hT v w := by
  have hanc : hT.IsAncestor v e.out.1 e.out.2 ∨ hT.IsAncestor v e.out.2 e.out.1 := by
    by_cases heT : e ∈ T.edgeSet
    · have hadj : T.Adj e.out.1 e.out.2 :=
        T.mem_edgeSet.mp (e.mk_fst_out_snd_out.symm ▸ heT)
      rcases (hT.adj_iff_isChild_or_isChild (o := v)).mp hadj with hc | hc
      · exact .inl hc.isAncestor
      · exact .inr hc.isAncestor
    · have hco : e ∈ (G.coTree T).edgeSet := mem_coTree_edgeSet_iff''.mpr ⟨he, heT⟩
      have hnib := hno_ib e hco
      rw [isInterbranchCycleEdge_iff_not_isAncestor, not_and, not_and] at hnib
      by_cases h1 : hT.IsAncestor v e.out.1 e.out.2
      · exact .inl h1
      · exact .inr (by_contra fun h2 ↦ hnib hco h1 h2)
  have hne : e.out.1 ≠ e.out.2 := by
    intro hEq
    exact G.not_isDiag_of_mem_edgeSet he
      (by rw [← e.mk_fst_out_snd_out, hEq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hall {a b : V} (hab : a ≠ b) (hanc_ab : hT.IsAncestor v a b)
      (he_eq : e = s(a, b)) :
      ∃! w : V, T.Adj v w ∧ ∀ x ∈ e, x ∈ principalSubtreeVerts hT v w := by
    have hb_ne : b ≠ v := fun hbv ↦ by
      subst hbv; exact hab (hT.isAncestor_root_iff.mp hanc_ab)
    by_cases hav : a = v
    · subst hav
      obtain ⟨w, hw, huniq⟩ := existsUnique_child_sector_of_ne hT a hb_ne
      refine ⟨w, ⟨hw.1, fun x hx ↦ ?_⟩, fun w' ⟨hadj', hall'⟩ ↦ huniq w' ⟨hadj', ?_⟩⟩
      · rw [he_eq] at hx
        rcases Sym2.mem_iff.mp hx with hxa | hxb
        · rw [hxa]; exact mem_principalSubtreeVerts_self hT a w
        · rw [hxb]; exact (mem_principalSubtreeVerts_iff hT).mpr (.inr hw.2)
      · rcases (mem_principalSubtreeVerts_iff hT).mp
            (hall' b (he_eq ▸ Sym2.mem_mk_right a b)) with hEq | hsec
        · exact (hb_ne hEq).elim
        · exact hsec
    · obtain ⟨w, hw, huniq⟩ := existsUnique_child_sector_of_ne hT v hav
      refine ⟨w, ⟨hw.1, fun x hx ↦ ?_⟩, fun w' ⟨hadj', hall'⟩ ↦ huniq w' ⟨hadj', ?_⟩⟩
      · rw [he_eq] at hx
        rcases Sym2.mem_iff.mp hx with hxa | hxb
        · rw [hxa]; exact (mem_principalSubtreeVerts_iff hT).mpr (.inr hw.2)
        · rw [hxb]
          exact (mem_principalSubtreeVerts_iff hT).mpr (.inr (hT.isAncestor_trans hw.2 hanc_ab))
      · rcases (mem_principalSubtreeVerts_iff hT).mp
            (hall' a (he_eq ▸ Sym2.mem_mk_left a b)) with hEq | hsec
        · exact (hav hEq).elim
        · exact hsec
  rcases hanc with h12 | h21
  · exact hall hne h12 e.mk_fst_out_snd_out.symm
  · exact hall hne.symm h21 (Sym2.eq_swap.trans e.mk_fst_out_snd_out).symm

private lemma chordPairInd'_sym2_map_emb {T : SimpleGraph V} (hT : T.IsTree)
    {v w : V} (hvw : T.Adj v w) (e₁ e₂ : Sym2 (principalSubtreeVerts hT v w : Set V)) :
    chordPairInd' (principalSubtree hT v w) (isTree_principalSubtree hT hvw) e₁ e₂ =
      chordPairInd' T hT (e₁.map Subtype.val) (e₂.map Subtype.val) := by
  classical
  let hTw := isTree_principalSubtree hT hvw
  have hemb_inj : Function.Injective
      (Sym2.map (Subtype.val : ↥(principalSubtreeVerts hT v w : Set V) → V)) :=
    sym2_map_val_injective
  have hmem_edges {e' : Sym2 (principalSubtreeVerts hT v w : Set V)} {g : Sym2 V} :
      g ∈ (hT.uniquePath (e'.map Subtype.val).out.1 (e'.map Subtype.val).out.2).edges ↔
        ∃ f ∈ (hTw.uniquePath e'.out.1 e'.out.2).edges, f.map Subtype.val = g := by
    have hsw1 : s((e'.map Subtype.val).out.1, (e'.map Subtype.val).out.2) =
        s(e'.out.1.1, e'.out.2.1) := by
      rw [Sym2.mk_fst_out_snd_out]
      nth_rw 1 [← e'.mk_fst_out_snd_out]
      rfl
    have hpath_eq : (hT.uniquePath (e'.map Subtype.val).out.1
          (e'.map Subtype.val).out.2).edges =
        ((hTw.uniquePath e'.out.1 e'.out.2).edges).map (Sym2.map Subtype.val) ∨
        (hT.uniquePath (e'.map Subtype.val).out.1 (e'.map Subtype.val).out.2).edges =
          (((hTw.uniquePath e'.out.1 e'.out.2).edges).map (Sym2.map Subtype.val)).reverse := by
      have hmap := map_induce_uniquePath_principalSubtree hT hvw e'.out.1 e'.out.2
      have hedges := congrArg Walk.edges hmap
      rw [Walk.edges_map] at hedges
      have hedges' : List.map
          (Sym2.map (Subtype.val : ↥(principalSubtreeVerts hT v w : Set V) → V))
          (hTw.uniquePath e'.out.1 e'.out.2).edges =
          (hT.uniquePath e'.out.1.1 e'.out.2.1).edges := hedges
      rcases Sym2.eq_iff.mp hsw1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; rw [ha, hb, ← hedges']
      · right; rw [ha, hb, ← hT.uniquePath_reverse e'.out.1.1 e'.out.2.1, Walk.edges_reverse,
          ← hedges']
    rcases hpath_eq with h | h <;> simp [h]
  have hiff : (e₁ ≠ e₂ ∧ ∃ f, f ∈ (hTw.uniquePath e₁.out.1 e₁.out.2).edges ∧
        f ∈ (hTw.uniquePath e₂.out.1 e₂.out.2).edges) ↔
      ((e₁.map Subtype.val) ≠ (e₂.map Subtype.val) ∧
        ∃ g, g ∈ (hT.uniquePath (e₁.map Subtype.val).out.1
            (e₁.map Subtype.val).out.2).edges ∧
          g ∈ (hT.uniquePath (e₂.map Subtype.val).out.1
            (e₂.map Subtype.val).out.2).edges) := by
    refine and_congr (hemb_inj.ne_iff.symm) ⟨fun ⟨f, hf1, hf2⟩ ↦
      ⟨f.map Subtype.val, hmem_edges.mpr ⟨f, hf1, rfl⟩, hmem_edges.mpr ⟨f, hf2, rfl⟩⟩,
      fun ⟨g, hg1, hg2⟩ ↦ ?_⟩
    obtain ⟨f₁, hf₁, rfl⟩ := hmem_edges.mp hg1
    obtain ⟨f₂, hf₂, hEq⟩ := hmem_edges.mp hg2
    obtain rfl : f₁ = f₂ := hemb_inj hEq.symm
    exact ⟨f₁, hf₁, hf₂⟩
  dsimp only [chordPairInd']
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 (hiff.mp h1)).elim
  · exact (h1 (hiff.mpr h2)).elim
  · rfl

private lemma chordPairInd'_eq_zero_of_ne_branch {T : SimpleGraph V} (hT : T.IsTree)
    {v w₁ w₂ : V} (hw₁ : T.Adj v w₁) (hw₂ : T.Adj v w₂) (hne : w₁ ≠ w₂)
    {e₁ e₂ : Sym2 V} (he₁ : ∀ x ∈ e₁, x ∈ principalSubtreeVerts hT v w₁)
    (he₂ : ∀ x ∈ e₂, x ∈ principalSubtreeVerts hT v w₂) :
    chordPairInd' T hT e₁ e₂ = 0 := by
  classical
  dsimp only [chordPairInd']
  refine ite_eq_right_iff.mpr fun ⟨_, f, hf1, hf2⟩ ↦ ?_
  have h1 : ∀ z ∈ f, z ∈ principalSubtreeVerts hT v w₁ := by
    have hmap := map_induce_uniquePath_principalSubtree hT hw₁
      ⟨e₁.out.1, Finset.mem_coe.mpr (he₁ _ e₁.out_fst_mem)⟩
      ⟨e₁.out.2, Finset.mem_coe.mpr (he₁ _ e₁.out_snd_mem)⟩
    have hedges := congrArg Walk.edges hmap
    rw [Walk.edges_map] at hedges
    have hedges' : List.map
        (Sym2.map (Subtype.val : ↥(principalSubtreeVerts hT v w₁ : Set V) → V))
        ((isTree_principalSubtree hT hw₁).uniquePath
          ⟨e₁.out.1, Finset.mem_coe.mpr (he₁ _ e₁.out_fst_mem)⟩
          ⟨e₁.out.2, Finset.mem_coe.mpr (he₁ _ e₁.out_snd_mem)⟩).edges =
        (hT.uniquePath e₁.out.1 e₁.out.2).edges := hedges
    rw [← hedges', List.mem_map] at hf1
    obtain ⟨f', _, rfl⟩ := hf1
    intro z hz
    obtain ⟨z', _, rfl⟩ := Sym2.mem_map.mp hz
    exact Finset.mem_coe.mp z'.2
  have h2 : ∀ z ∈ f, z ∈ principalSubtreeVerts hT v w₂ := by
    have hmap := map_induce_uniquePath_principalSubtree hT hw₂
      ⟨e₂.out.1, Finset.mem_coe.mpr (he₂ _ e₂.out_fst_mem)⟩
      ⟨e₂.out.2, Finset.mem_coe.mpr (he₂ _ e₂.out_snd_mem)⟩
    have hedges := congrArg Walk.edges hmap
    rw [Walk.edges_map] at hedges
    have hedges' : List.map
        (Sym2.map (Subtype.val : ↥(principalSubtreeVerts hT v w₂ : Set V) → V))
        ((isTree_principalSubtree hT hw₂).uniquePath
          ⟨e₂.out.1, Finset.mem_coe.mpr (he₂ _ e₂.out_fst_mem)⟩
          ⟨e₂.out.2, Finset.mem_coe.mpr (he₂ _ e₂.out_snd_mem)⟩).edges =
        (hT.uniquePath e₂.out.1 e₂.out.2).edges := hedges
    rw [← hedges', List.mem_map] at hf2
    obtain ⟨f', _, rfl⟩ := hf2
    intro z hz
    obtain ⟨z', _, rfl⟩ := Sym2.mem_map.mp hz
    exact Finset.mem_coe.mp z'.2
  have hfT : f ∈ T.edgeSet := (hT.uniquePath e₁.out.1 e₁.out.2).edges_subset_edgeSet hf1
  have hnd : ¬ f.IsDiag := T.not_isDiag_of_mem_edgeSet hfT
  have hf_ne : f.out.1 ≠ f.out.2 := by
    intro hEq
    exact hnd (by rw [← f.mk_fst_out_snd_out, hEq]; exact Sym2.mk_isDiag_iff.mpr rfl)
  have hdj := hT.disjoint_sector_of_isChild_ne (o := v) (u := v)
    ⟨hw₁, hT.isAncestor_root v w₁⟩ ⟨hw₂, hT.isAncestor_root v w₂⟩ hne
  by_cases hfv1 : f.out.1 = v
  · have hfv2 : f.out.2 ≠ v := fun h ↦ hf_ne (hfv1.trans h.symm)
    have hz1 := ((mem_principalSubtreeVerts_iff hT).mp (h1 f.out.2 f.out_snd_mem)).resolve_left hfv2
    have hz2 := ((mem_principalSubtreeVerts_iff hT).mp (h2 f.out.2 f.out_snd_mem)).resolve_left hfv2
    exact False.elim (Set.disjoint_left.mp hdj hz1 hz2)
  · have hz1 := ((mem_principalSubtreeVerts_iff hT).mp (h1 f.out.1 f.out_fst_mem)).resolve_left hfv1
    have hz2 := ((mem_principalSubtreeVerts_iff hT).mp (h2 f.out.1 f.out_fst_mem)).resolve_left hfv1
    exact False.elim (Set.disjoint_left.mp hdj hz1 hz2)

/-- **Partition Lemma (`\label{lemma:partition}`, `main.tex:1282-1301`)**: if
`interbranchCycleEdges G T hTG hT v = ∅`, then `treeIntersectionNumber G T` equals the sum of
`treeIntersectionNumber (principalSubgraph G hT v w) (principalSubtree hT v w)` over all
tree neighbors `w ∈ T.neighborFinset v`. -/
theorem treeIntersectionNumber_eq_sum_principalSubgraph {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) (v : V) [DecidableRel T.Adj]
    (hempty : interbranchCycleEdges G T hTG hT v = ∅) :
    treeIntersectionNumber G T =
      ∑ w ∈ T.neighborFinset v,
        treeIntersectionNumber (principalSubgraph G hT v w) (principalSubtree hT v w) := by
  classical
  have hno_ib : ∀ e ∈ (G.coTree T).edgeSet, ¬ IsInterbranchCycleEdge hTG hT v e := by
    intro e he hib
    have hmem : e ∈ interbranchCycleEdges G T hTG hT v := mem_interbranchCycleEdges_iff.mpr hib
    rw [hempty] at hmem
    exact Finset.notMem_empty e hmem
  let E (w : V) : Finset (Sym2 V) :=
    (G.coTree T).edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ principalSubtreeVerts hT v w
  have hpw : (T.neighborFinset v : Set V).PairwiseDisjoint E := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (E w₁) (E w₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have heG : e ∈ G.edgeSet :=
      (mem_coTree_edgeSet_iff''.mp (mem_edgeFinset.mp (Finset.mem_filter.mp he₁).1)).1
    have huniq := edge_endpoints_mem_principalSubtreeVerts hTG hT hno_ib heG
    exact hne (huniq.unique
      ⟨(mem_neighborFinset T v w₁).mp hw₁, (Finset.mem_filter.mp he₁).2⟩
      ⟨(mem_neighborFinset T v w₂).mp hw₂, (Finset.mem_filter.mp he₂).2⟩)
  have hbi : (T.neighborFinset v).biUnion E = (G.coTree T).edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, E, Finset.mem_filter, mem_edgeFinset, mem_neighborFinset]
    refine ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ?_⟩
    obtain ⟨w, ⟨hadj, hall⟩, _⟩ := edge_endpoints_mem_principalSubtreeVerts hTG hT hno_ib
      (mem_coTree_edgeSet_iff''.mp he).1
    exact ⟨w, hadj, he, hall⟩
  have hsum_w : ∀ w ∈ T.neighborFinset v,
      ∑ x ∈ E w, ∑ y ∈ E w, chordPairInd' T hT x y =
        2 * treeIntersectionNumber (principalSubgraph G hT v w) (principalSubtree hT v w) := by
    intro w hw
    have hvw : T.Adj v w := (mem_neighborFinset T v w).mp hw
    have hTw := isTree_principalSubtree hT hvw
    have hTGw := principalSubtree_le_principalSubgraph hTG hT v w
    rw [two_mul_treeIntersectionNumber_eq_sum_coTree' hTGw hTw]
    have hEw_eq : E w =
        ((principalSubgraph G hT v w).coTree (principalSubtree hT v w)).edgeFinset.image
          (Sym2.map Subtype.val) := by
      ext e
      simp only [E, Finset.mem_filter, mem_edgeFinset, Finset.mem_image,
        mem_coTree_edgeSet_iff'']
      constructor
      · rintro ⟨⟨heG, heT⟩, hall⟩
        refine ⟨s(⟨e.out.1, Finset.mem_coe.mpr (hall _ e.out_fst_mem)⟩,
          ⟨e.out.2, Finset.mem_coe.mpr (hall _ e.out_snd_mem)⟩), ⟨?_, ?_⟩, ?_⟩
        · exact (principalSubgraph G hT v w).mem_edgeSet.mpr
            (G.mem_edgeSet.mp (e.mk_fst_out_snd_out.symm ▸ heG))
        · intro hm
          exact heT (e.mk_fst_out_snd_out ▸
            T.mem_edgeSet.mpr ((principalSubtree hT v w).mem_edgeSet.mp hm))
        · exact e.mk_fst_out_snd_out
      · rintro ⟨e', ⟨he'G, he'T⟩, rfl⟩
        induction e' using Sym2.ind with | _ a b =>
          refine ⟨⟨G.mem_edgeSet.mpr ((principalSubgraph G hT v w).mem_edgeSet.mp he'G),
            fun hm ↦ he'T ((principalSubtree hT v w).mem_edgeSet.mpr (T.mem_edgeSet.mp hm))⟩,
            fun x hx ↦ ?_⟩
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · exact Finset.mem_coe.mp a.2
          · exact Finset.mem_coe.mp b.2
    rw [hEw_eq, Finset.sum_image (fun x _ y _ hEq ↦ sym2_map_val_injective hEq)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_image (fun x _ y _ hEq ↦ sym2_map_val_injective hEq)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact (chordPairInd'_sym2_map_emb hT hvw x y).symm
  have h2 := two_mul_treeIntersectionNumber_eq_sum_coTree' hTG hT
  rw [← hbi, Finset.sum_biUnion hpw] at h2
  have hcross : ∀ w₁ ∈ T.neighborFinset v,
      ∑ x ∈ E w₁, ∑ y ∈ (T.neighborFinset v).biUnion E, chordPairInd' T hT x y =
        ∑ x ∈ E w₁, ∑ y ∈ E w₁, chordPairInd' T hT x y := by
    intro w₁ hw₁
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_biUnion hpw]
    refine Finset.sum_eq_single w₁ (fun w₂ hw₂ hne ↦ Finset.sum_eq_zero fun y hy ↦ ?_)
      (fun hn ↦ absurd hw₁ hn)
    exact chordPairInd'_eq_zero_of_ne_branch hT ((mem_neighborFinset T v w₁).mp hw₁)
      ((mem_neighborFinset T v w₂).mp hw₂) hne.symm
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hpart : 2 * treeIntersectionNumber G T =
      ∑ w ∈ T.neighborFinset v,
        2 * treeIntersectionNumber (principalSubgraph G hT v w) (principalSubtree hT v w) := by
    rw [h2]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [hcross w hw, hsum_w w hw]
  rw [← Finset.mul_sum] at hpart
  omega

/-- Partition of `treeIntersectionNumber G (starGraph v)` across principal subgraphs when
`interbranchCycleEdges G T hTG hT v = ∅` (`main.tex:1329-1330`). -/
theorem treeIntersectionNumber_starGraph_eq_sum_principalSubgraph
    {G T : SimpleGraph V} {v : V} (hStarG : starGraph v ≤ G) (hTG : T ≤ G) (hT : T.IsTree)
    [DecidableRel T.Adj] (hempty : interbranchCycleEdges G T hTG hT v = ∅) :
    treeIntersectionNumber G (starGraph v) =
      ∑ w ∈ T.neighborFinset v,
        treeIntersectionNumber (principalSubgraph G hT v w)
          (starGraph ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩) := by
  classical
  have hno_ib : ∀ e ∈ (G.coTree T).edgeSet, ¬ IsInterbranchCycleEdge hTG hT v e := by
    intro e he hib
    have hmem : e ∈ interbranchCycleEdges G T hTG hT v := mem_interbranchCycleEdges_iff.mpr hib
    rw [hempty] at hmem
    exact Finset.notMem_empty e hmem
  let S (w : V) : Finset V := Finset.univ.filter fun u ↦ u ∈ hT.sector v w
  have hpw : (T.neighborFinset v : Set V).PairwiseDisjoint S := by
    intro w₁ hw₁ w₂ hw₂ hne
    change Disjoint (S w₁) (S w₂)
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne (o := v) (u := v)
      ⟨(mem_neighborFinset T v w₁).mp hw₁, hT.isAncestor_root v w₁⟩
      ⟨(mem_neighborFinset T v w₂).mp hw₂, hT.isAncestor_root v w₂⟩ hne)
      (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
  have hbi : (T.neighborFinset v).biUnion S = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_biUnion, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true, mem_neighborFinset]
    constructor
    · rintro ⟨w, hvw, hu_sec⟩ huv
      subst huv; exact notMem_sector_of_adj hT hvw hu_sec
    · intro huv
      obtain ⟨w, hw, _⟩ := existsUnique_child_sector_of_ne hT v huv
      exact ⟨w, hw⟩
  have hdeg_eq : ∀ w ∈ T.neighborFinset v, ∀ (u : V) (hu : u ∈ S w),
      (principalSubgraph G hT v w).degree ⟨u, Finset.mem_coe.mpr
        ((mem_principalSubtreeVerts_iff hT).mpr (.inr (Finset.mem_filter.mp hu).2))⟩ =
        G.degree u := by
    intro w hw u hu
    have hu_sec : u ∈ hT.sector v w := (Finset.mem_filter.mp hu).2
    have huv : u ≠ v := fun h ↦
      notMem_sector_of_adj hT ((mem_neighborFinset T v w).mp hw) (h ▸ hu_sec)
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun x _ ↦ x.1)
      (fun x hx ↦ (mem_neighborFinset G u x.1).mpr
        ((mem_neighborFinset (principalSubgraph G hT v w) _ _).mp hx))
      (fun _ _ _ _ h ↦ Subtype.ext h) fun y hy ↦ ?_
    have hGuy : G.Adj u y := (mem_neighborFinset G u y).mp hy
    obtain ⟨w', ⟨hw', hall⟩, _⟩ := edge_endpoints_mem_principalSubtreeVerts hTG hT hno_ib
      (G.mem_edgeSet.mpr hGuy)
    have hw_eq : w' = w := (existsUnique_child_sector_of_ne hT v huv).unique
      ⟨hw', ((mem_principalSubtreeVerts_iff hT).mp
        (hall u (Sym2.mem_mk_left u y))).resolve_left huv⟩
      ⟨(mem_neighborFinset T v w).mp hw, hu_sec⟩
    have hy_mem : y ∈ principalSubtreeVerts hT v w :=
      hw_eq ▸ hall y (Sym2.mem_mk_right u y)
    exact ⟨⟨y, Finset.mem_coe.mpr hy_mem⟩, (mem_neighborFinset _ _ _).mpr hGuy, rfl⟩
  have hsum_w : ∀ w ∈ T.neighborFinset v,
      ∑ u ∈ S w, (G.degree u - 1) * (G.degree u - 2) =
        2 * treeIntersectionNumber (principalSubgraph G hT v w)
          (starGraph ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩) := by
    intro w hw
    rw [two_mul_treeIntersectionNumber_starGraph (starGraph_le_principalSubgraph hStarG hT w)]
    refine Finset.sum_bij
      (fun u hu ↦ ⟨u, Finset.mem_coe.mpr
        ((mem_principalSubtreeVerts_iff hT).mpr (.inr (Finset.mem_filter.mp hu).2))⟩)
      (fun u hu ↦ Finset.mem_erase.mpr ⟨fun h ↦ by
        have hEq : u = v := congrArg Subtype.val h
        exact notMem_sector_of_adj hT ((mem_neighborFinset T v w).mp hw)
          (hEq ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨x, hx⟩ hx' ↦ by
        have hxv : x ≠ v := fun h ↦ (Finset.mem_erase.mp hx').1 (Subtype.ext h)
        exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((mem_principalSubtreeVerts_iff hT).mp (Finset.mem_coe.mp hx)).resolve_left hxv⟩, rfl⟩)
      (fun u hu ↦ by rw [hdeg_eq w hw u hu])
  have h2 := two_mul_treeIntersectionNumber_starGraph hStarG
  rw [← hbi, Finset.sum_biUnion hpw] at h2
  have hpart : 2 * treeIntersectionNumber G (starGraph v) =
      ∑ w ∈ T.neighborFinset v,
        2 * treeIntersectionNumber (principalSubgraph G hT v w)
          (starGraph ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩) := by
    rw [h2]; exact Finset.sum_congr rfl hsum_w
  rw [← Finset.mul_sum] at hpart
  omega

/-- **Principal-Subtree Counterexample Reduction (`\label{corollary:reduction2}`,
`main.tex:1307-1341`)**: if `interbranchCycleEdges G T hTG hT v = ∅` and
`treeIntersectionNumber G T < treeIntersectionNumber G (starGraph v)`, then some principal
subtree `principalSubtree hT v w` (`T.Adj v w`) inherits strict counterexample inequality. -/
theorem exists_principalSubgraph_lt {G T : SimpleGraph V} {v : V}
    (hStarG : starGraph v ≤ G) (hTG : T ≤ G) (hT : T.IsTree)
    (hempty : interbranchCycleEdges G T hTG hT v = ∅)
    (hlt : treeIntersectionNumber G T < treeIntersectionNumber G (starGraph v)) :
    ∃ w : V, T.Adj v w ∧
      treeIntersectionNumber (principalSubgraph G hT v w) (principalSubtree hT v w) <
        treeIntersectionNumber (principalSubgraph G hT v w)
          (starGraph ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩) := by
  classical
  rw [treeIntersectionNumber_eq_sum_principalSubgraph hTG hT v hempty,
    treeIntersectionNumber_starGraph_eq_sum_principalSubgraph hStarG hTG hT hempty] at hlt
  by_contra! hle
  exact absurd hlt (not_lt.mpr (Finset.sum_le_sum fun w hw ↦
    hle w ((mem_neighborFinset T v w).mp hw)))

/-- `G_w ∧ T_s` formulation of `exists_principalSubgraph_lt` matching `main.tex:1316-1322`. -/
theorem exists_principalSubgraph_lt_of_isStar {G T_s T : SimpleGraph V} {v : V}
    (hTsG : T_s ≤ G) (hstar : T_s = starGraph v) (hTG : T ≤ G) (hT : T.IsTree)
    (hempty : interbranchCycleEdges G T hTG hT v = ∅)
    (hlt : treeIntersectionNumber G T < treeIntersectionNumber G T_s) :
    ∃ w : V, T.Adj v w ∧
      treeIntersectionNumber (principalSubgraph G hT v w) (principalSubtree hT v w) <
        treeIntersectionNumber (principalSubgraph G hT v w)
          (principalSubgraph G hT v w ⊓ T_s.induce (principalSubtreeVerts hT v w : Set V)) := by
  subst hstar
  obtain ⟨w, hadj, hltw⟩ := exists_principalSubgraph_lt hTsG hTG hT hempty hlt
  refine ⟨w, hadj, ?_⟩
  rwa [principalSubgraph_inf_principalStarTree_eq_starGraph hTsG hT w]

end PartitionAndReduction

end Papers.arxiv_2102_13193

end

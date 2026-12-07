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

public import Papers.arxiv_2102_13193.PrincipalSubtreeReduction

/-!
# Minimum Spanning Tree Cycle Intersection: Algorithm 1 Reduction and Search Space

Formalization of Sections 5.2–5.3 (`main.tex`, lines 1371–1454) of Manuel Dubinsky, César Massri,
and Gabriel Taubin, *Minimum Spanning Tree Cycle Intersection Problem* (`arXiv:2102.13193v2`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.13193».interbranchCycleEdges_principalSubgraph_eq_empty`,
  `Papers.«arxiv-2102.13193».exists_reduced_counterexample_of_not_conjecture`
* `Papers.«arxiv-2102.13193».possibleNonInterbranchEdges`,
  `Papers.«arxiv-2102.13193».isTree_spanningCoe_sup_edge`,
  `Papers.«arxiv-2102.13193».degree_spanningCoe_sup_edge`,
  `Papers.«arxiv-2102.13193».interbranchCycleEdges_alg1Graph_eq_empty`,
  `Papers.«arxiv-2102.13193».reduced_counterexample_mem_alg1_space`
* `Papers.«arxiv-2102.13193».twoBranchBaseTree`, `Papers.«arxiv-2102.13193».twoBranchTestGraph`,
  `Papers.«arxiv-2102.13193».twoBranch_reduction_witness`

## Source correspondence

* Section 5.2 (`main.tex`, lines 1371–1388): reduced counterexample (`d_T(v) = 1`, `Δ_T = ∅`).
* Section 5.3 (`main.tex`, lines 1408–1454): Algorithm 1 search-space soundness and completeness
  (`GenerateAllTrees`, `GenerateGraph`, `\bar{\Delta}`, `φ ⊆ \bar{\Delta}`).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_13193

open SimpleGraph

/-! ### 1. Reduced Counterexample Existence (`main.tex:1373-1388`) -/

section ReducedCounterexample

universe u

/-- Deleting `interbranchCycleEdges` and passing to a winning principal subtree preserves
emptiness of `interbranchCycleEdges`. -/
theorem interbranchCycleEdges_principalSubgraph_eq_empty {V : Type*} [Fintype V]
    {G T : SimpleGraph V} {v w : V} (hTG : T ≤ G) (hT : T.IsTree) (hvw : T.Adj v w)
    (hempty : interbranchCycleEdges G T hTG hT v = ∅) :
    interbranchCycleEdges (principalSubgraph G hT v w) (principalSubtree hT v w)
      (principalSubtree_le_principalSubgraph hTG hT v w) (isTree_principalSubtree hT hvw)
      ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩ = ∅ := by
  classical
  refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  let hTw := isTree_principalSubtree hT hvw
  let hTGw := principalSubtree_le_principalSubgraph hTG hT v w
  have hib_w := mem_interbranchCycleEdges_iff.mp he
  induction e using Sym2.ind with | _ a b =>
    obtain ⟨he_co, hn1, hn2⟩ := (isInterbranchCycleEdge_mk_iff hTGw hTw _ a b).mp hib_w
    have he_co' : s(a.1, b.1) ∈ (G.coTree T).edgeSet :=
      (G.coTree T).mem_edgeSet.mpr ((G.coTree T).mem_edgeSet.mp he_co)
    have hmap_anc {x y : (principalSubtreeVerts hT v w : Set V)} :
        hTw.IsAncestor ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩ x y ↔
          hT.IsAncestor v x.1 y.1 := by
      have hmap := map_induce_uniquePath_principalSubtree hT hvw
        ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩ y
      have hsup := congrArg Walk.support hmap
      rw [Walk.support_map] at hsup
      have hsup' : List.map Subtype.val (hTw.uniquePath
          ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩ y).support =
          (hT.uniquePath v y.1).support := hsup
      simp only [IsTree.isAncestor_def, ← hsup', List.mem_map]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', hEq⟩ ↦ (Subtype.ext hEq) ▸ hx'⟩
    have hib : IsInterbranchCycleEdge hTG hT v s(a.1, b.1) :=
      (isInterbranchCycleEdge_mk_iff hTG hT v a.1 b.1).mpr
        ⟨he_co', mt hmap_anc.mpr hn1, mt hmap_anc.mpr hn2⟩
    have hmem := mem_interbranchCycleEdges_iff.mpr hib
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem

/-- **Reduced Counterexample Theorem (`main.tex:1373-1388`)**: if `StarTreeIntersectionConjecture`
fails in universe `u`, then there exists a finite graph `G`, spanning tree `T ≤ G`, and center
`v` such that `starGraph v ≤ G`, `T.degree v = 1`, `interbranchCycleEdges G T hTG hT v = ∅`,
`¬ T.IsStar`, and `treeIntersectionNumber G T < treeIntersectionNumber G (starGraph v)`. -/
theorem exists_reduced_counterexample_of_not_conjecture :
    ¬ StarTreeIntersectionConjecture.{u} →
      ∃ (V : Type u) (_ : Fintype V) (G T : SimpleGraph V) (v : V)
        (hTG : T ≤ G) (hT : T.IsTree),
        starGraph v ≤ G ∧
        Nat.card (T.neighborSet v) = 1 ∧
        (∀ [DecidableRel T.Adj], T.degree v = 1) ∧
        interbranchCycleEdges G T hTG hT v = ∅ ∧
        ¬ T.IsStar ∧
        treeIntersectionNumber G T < treeIntersectionNumber G (starGraph v) := by
  classical
  intro hnot
  rw [starTreeIntersectionConjecture_iff] at hnot
  push Not at hnot
  obtain ⟨V, instV, G, T_s, T, hTsG, hTs_star, hTG, hT, hlt⟩ := hnot
  obtain ⟨v, rfl⟩ := isStar_iff.mp hTs_star
  let G₁ := G.deleteEdges (interbranchCycleEdges G T hTG hT v)
  have hStarG₁ : starGraph v ≤ G₁ := le_deleteEdges_starGraph hTsG
    (fun e he ↦ not_mem_of_isInterbranchCycleEdge (mem_interbranchCycleEdges_iff.mp he))
  have hTG₁ : T ≤ G₁ := le_deleteEdges_of_disjoint hTG
    (disjoint_interbranchCycleEdges_tree G T hTG hT v)
  have hlt₁ := treeIntersectionNumber_deleteEdges_interbranch_lt hTsG hTG hT hlt
  have hempty₁ := interbranchCycleEdges_deleteEdges_interbranch_eq_empty hTG hT v hTG₁
  obtain ⟨w, hvw, hlt_w⟩ := exists_principalSubgraph_lt hStarG₁ hTG₁ hT hempty₁ hlt₁
  let V' := (principalSubtreeVerts hT v w : Set V)
  let G' := principalSubgraph G₁ hT v w
  let T' := principalSubtree hT v w
  let v' : V' := ⟨v, Finset.mem_coe.mpr (mem_principalSubtreeVerts_self hT v w)⟩
  have hStarG' : starGraph v' ≤ G' := starGraph_le_principalSubgraph hStarG₁ hT w
  have hTG' : T' ≤ G' := principalSubtree_le_principalSubgraph hTG₁ hT v w
  have hT' : T'.IsTree := isTree_principalSubtree hT hvw
  have hcard1 := card_neighborSet_principalSubtree_root_eq_one hT hvw
  refine ⟨V', inferInstance, G', T', v', hTG', hT', hStarG', hcard1, @fun _ ↦ ?_,
    interbranchCycleEdges_principalSubgraph_eq_empty hTG₁ hT hvw hempty₁,
    not_isStar_of_treeIntersectionNumber_lt_star hStarG' hTG' hlt_w, hlt_w⟩
  rw [← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card]
  exact hcard1

end ReducedCounterexample

/-! ### 2. Algorithm 1 Search Space (`main.tex:1408-1454`) -/

section AlgorithmOneSpace

variable {V : Type*}

/-- The candidate set $\bar{\Delta}$ of non-interbranch cycle-edges for a tree `T` rooted at `v`,
consisting of non-loop edges outside `T` and `starGraph v` whose endpoints are ancestor-related
in `(T, v)` (`main.tex:1419-1420`). -/
def possibleNonInterbranchEdges (T : SimpleGraph V) (hT : T.IsTree) (v : V) : Set (Sym2 V) :=
  {e : Sym2 V | ¬ e.IsDiag ∧ e ∉ T.edgeSet ∧ e ∉ (starGraph v).edgeSet ∧
    (hT.IsAncestor v e.out.1 e.out.2 ∨ hT.IsAncestor v e.out.2 e.out.1)}

/-- Definitional unfolding of `possibleNonInterbranchEdges`. -/
theorem possibleNonInterbranchEdges_def (T : SimpleGraph V) (hT : T.IsTree) (v : V) :
    possibleNonInterbranchEdges T hT v =
      {e : Sym2 V | ¬ e.IsDiag ∧ e ∉ T.edgeSet ∧ e ∉ (starGraph v).edgeSet ∧
        (hT.IsAncestor v e.out.1 e.out.2 ∨ hT.IsAncestor v e.out.2 e.out.1)} := rfl

/-- Membership characterization for `possibleNonInterbranchEdges`. -/
@[simp]
theorem mem_possibleNonInterbranchEdges_iff {T : SimpleGraph V} (hT : T.IsTree) {v : V}
    {e : Sym2 V} :
    e ∈ possibleNonInterbranchEdges T hT v ↔
      ¬ e.IsDiag ∧ e ∉ T.edgeSet ∧ e ∉ (starGraph v).edgeSet ∧
        (hT.IsAncestor v e.out.1 e.out.2 ∨ hT.IsAncestor v e.out.2 e.out.1) := Iff.rfl

/-- Endpoint-pair characterization of `possibleNonInterbranchEdges`. -/
theorem mem_possibleNonInterbranchEdges_mk_iff {T : SimpleGraph V} (hT : T.IsTree) {v a b : V} :
    s(a, b) ∈ possibleNonInterbranchEdges T hT v ↔
      a ≠ b ∧ s(a, b) ∉ T.edgeSet ∧ s(a, b) ∉ (starGraph v).edgeSet ∧
        (hT.IsAncestor v a b ∨ hT.IsAncestor v b a) := by
  rw [mem_possibleNonInterbranchEdges_iff, Sym2.mk_isDiag_iff]
  have hanc_iff : (hT.IsAncestor v (s(a, b)).out.1 (s(a, b)).out.2 ∨
        hT.IsAncestor v (s(a, b)).out.2 (s(a, b)).out.1) ↔
      (hT.IsAncestor v a b ∨ hT.IsAncestor v b a) := by
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(a, b)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · conv_lhs => rw [h1, h2]
    · conv_lhs => rw [h1, h2]
      exact or_comm
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ hanc_iff

/-- Attaching a new root vertex `v` to a tree `T'` on `{v}ᶜ` along one edge `s(v, w.1)` yields
a spanning tree on `V` (`GenerateGraph`, `main.tex:1413-1416`). -/
theorem isTree_spanningCoe_sup_edge {v : V}
    {T' : SimpleGraph ({v}ᶜ : Set V)} (hT' : T'.IsTree) (w : ({v}ᶜ : Set V)) :
    (T'.spanningCoe ⊔ SimpleGraph.edge v w.1).IsTree := by
  classical
  let T := T'.spanningCoe ⊔ SimpleGraph.edge v w.1
  have hwv : w.1 ≠ v := Set.mem_compl_singleton_iff.mp w.2
  have hT_conn : T.Connected := by
    have hv_w : T.Adj v w.1 := Or.inr ((adj_edge v w.1).mpr ⟨rfl, hwv.symm⟩)
    let f : T' →g T :=
      ⟨Subtype.val, fun {a b} hab ↦
        Or.inl ((SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, hab, rfl, rfl⟩)⟩
    have hreach_w : ∀ x : V, T.Reachable w.1 x := fun x ↦ by
      by_cases hx : x = v
      · subst hx; exact hv_w.symm.reachable
      · exact (hT'.connected w ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩).map f
    exact { preconnected := fun x y ↦ (hreach_w x).symm.trans (hreach_w y), nonempty := ⟨v⟩ }
  have hv_adj : ∀ y : V, T.Adj v y → y = w.1 := by
    intro y hy
    rw [sup_adj, SimpleGraph.map_adj, adj_edge] at hy
    rcases hy with ⟨⟨a, ha⟩, _, _, hEq, _⟩ | ⟨hEq, _⟩
    · exact ((Set.mem_compl_singleton_iff.mp ha) (by simpa using hEq)).elim
    · rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, hy⟩
      · rfl
      · exact (hwv hy).elim
  have hT_acyclic : T.IsAcyclic := by
    intro x c hc
    by_cases hv_mem : v ∈ c.support
    · let c' := c.rotate v hv_mem
      have hc' : c'.IsCycle := hc.rotate hv_mem
      cases hc'_eq : c' with
      | nil => exact hc'.ne_nil hc'_eq
      | @cons _ y _ h₁ q =>
        have hyw : y = w.1 := hv_adj y h₁
        have hlen := hc'.three_le_length
        rw [hc'_eq, Walk.length_cons] at hlen
        have hq_nil : ¬ q.Nil := fun hq ↦ by cases hq; simp at hlen
        have hqr_nil : ¬ q.reverse.Nil := by simpa using hq_nil
        cases hqr : q.reverse with
        | nil => exfalso; simp [hqr] at hqr_nil
        | @cons _ z _ h₂ q₂ =>
          have hzw : z = w.1 := hv_adj z h₂
          have hmem_qr : s(v, w.1) ∈ q.reverse.edges := by
            rw [hqr, Walk.edges_cons]
            exact List.mem_cons.mpr (.inl (congrArg (s(v, ·)) hzw.symm))
          have hmem_q : s(v, w.1) ∈ q.edges := by
            simpa [Walk.edges_reverse] using hmem_qr
          have hnodup := hc'.isTrail.edges_nodup
          rw [hc'_eq, Walk.edges_cons, List.nodup_cons] at hnodup
          rw [← congrArg (s(v, ·)) hyw] at hmem_q
          exact hnodup.1 hmem_q
    · let g : T.induce ({v}ᶜ : Set V) →g T' :=
        { toFun := id
          map_rel' := by
            rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
            rw [induce_adj, sup_adj, SimpleGraph.map_adj, adj_edge] at hab
            have hav : a ≠ v := Set.mem_compl_singleton_iff.mp ha
            have hbv : b ≠ v := Set.mem_compl_singleton_iff.mp hb
            rcases hab with ⟨a', b', hab', ha', hb'⟩ | ⟨hEq, _⟩
            · have ha_eq : ⟨a, ha⟩ = a' := Subtype.ext (by simpa using ha'.symm)
              have hb_eq : ⟨b, hb⟩ = b' := Subtype.ext (by simpa using hb'.symm)
              exact ha_eq ▸ hb_eq ▸ hab'
            · rcases Sym2.eq_iff.mp hEq with ⟨hva, _⟩ | ⟨hvb, _⟩
              · exact (hav hva.symm).elim
              · exact (hbv hvb.symm).elim }
      let c_ind : (T.induce ({v}ᶜ : Set V)).Walk ⟨x, Set.mem_compl_singleton_iff.mpr
          fun h ↦ hv_mem (h ▸ c.start_mem_support)⟩
          ⟨x, Set.mem_compl_singleton_iff.mpr fun h ↦ hv_mem (h ▸ c.start_mem_support)⟩ :=
        c.induce ({v}ᶜ : Set V) fun u hu ↦ Set.mem_compl_singleton_iff.mpr fun h ↦ hv_mem (h ▸ hu)
      have hc_ind : c_ind.IsCycle :=
        Walk.IsCycle.of_map (f := (Embedding.induce (G := T) ({v}ᶜ : Set V)).toHom)
          (by simpa [c_ind, Walk.map_induce] using hc)
      exact hT'.isAcyclic (c_ind.map g) (hc_ind.map Function.injective_id)
  exact ⟨hT_conn, hT_acyclic⟩

/-- Root `v` has degree `1` in `T'.spanningCoe ⊔ SimpleGraph.edge v w.1`. -/
theorem degree_spanningCoe_sup_edge [Fintype V] {v : V}
    (T' : SimpleGraph ({v}ᶜ : Set V)) (w : ({v}ᶜ : Set V))
    [DecidableRel (T'.spanningCoe ⊔ SimpleGraph.edge v w.1).Adj] :
    (T'.spanningCoe ⊔ SimpleGraph.edge v w.1).degree v = 1 := by
  have hwv : w.1 ≠ v := Set.mem_compl_singleton_iff.mp w.2
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨w.1, .inr ((adj_edge v w.1).mpr ⟨rfl, hwv.symm⟩), fun y hy ↦ ?_⟩
  dsimp only at hy
  rw [sup_adj, SimpleGraph.map_adj, adj_edge] at hy
  rcases hy with ⟨⟨a, ha⟩, _, _, hEq, _⟩ | ⟨hEq, _⟩
  · exact ((Set.mem_compl_singleton_iff.mp ha) (by simpa using hEq)).elim
  · rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨_, hy⟩
    · rfl
    · exact (hwv hy).elim

/-- **Algorithm 1 Forward Reduction Property (`main.tex:1431-1434`)**: every graph constructed from
`(T, v)` and any subset `φ ⊆ possibleNonInterbranchEdges T hT v` has no interbranch cycle-edges. -/
theorem interbranchCycleEdges_alg1Graph_eq_empty [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {v : V} {φ : Set (Sym2 V)} (hφ : φ ⊆ possibleNonInterbranchEdges T hT v) :
    let G := (T ⊔ starGraph v) ⊔ fromEdgeSet φ
    have hTG : T ≤ G := le_sup_left.trans le_sup_left
    interbranchCycleEdges G T hTG hT v = ∅ := by
  classical
  dsimp only
  refine Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_
  induction e using Sym2.ind with | _ a b =>
    obtain ⟨he_co, hn1, hn2⟩ := (isInterbranchCycleEdge_mk_iff _ hT v a b).mp
      (mem_interbranchCycleEdges_iff.mp he)
    rw [edgeSet_coTree] at he_co
    rcases he_co.1 with (hT_ab | hS_ab) | ⟨hφ_ab, _⟩
    · exact he_co.2 (T.mem_edgeSet.mpr hT_ab)
    · rcases (starGraph_adj.mp hS_ab).2 with rfl | rfl
      · exact not_mem_of_isInterbranchCycleEdge (mem_interbranchCycleEdges_iff.mp he)
          (Sym2.mem_mk_left _ _)
      · exact not_mem_of_isInterbranchCycleEdge (mem_interbranchCycleEdges_iff.mp he)
          (Sym2.mem_mk_right _ _)
    · have hmem : s(a, b) ∈ possibleNonInterbranchEdges T hT v := hφ hφ_ab
      rw [mem_possibleNonInterbranchEdges_mk_iff] at hmem
      rcases hmem.2.2.2 with ha | hb
      · exact hn1 ha
      · exact hn2 hb

/-- **Algorithm 1 Search Space Completeness (`main.tex:1408-1438`)**: every reduced instance
`(G, T, v)` with `T.degree v = 1`, `starGraph v ≤ G`, and `interbranchCycleEdges = ∅` decomposes
into an `(n - 1)`-vertex tree `T' = T.induce {v}ᶜ`, a unique attachment neighbor `w` of `v`, and a
subset `φ ⊆ possibleNonInterbranchEdges T hT v` generating `G = (T ⊔ starGraph v) ⊔ fromEdgeSet φ`.
-/
theorem reduced_counterexample_mem_alg1_space {V : Type*} [Fintype V] {G T : SimpleGraph V}
    [DecidableRel T.Adj] {v : V} (hStarG : starGraph v ≤ G) (hTG : T ≤ G) (hT : T.IsTree)
    (hdeg1 : T.degree v = 1) (hempty : interbranchCycleEdges G T hTG hT v = ∅) :
    (T.induce {v}ᶜ).IsTree ∧
      ∃! w : V, T.Adj v w ∧
        T = (T.induce {v}ᶜ).spanningCoe ⊔ SimpleGraph.edge v w ∧
        ∃ φ : Set (Sym2 V),
          φ ⊆ possibleNonInterbranchEdges T hT v ∧
          G = (T ⊔ starGraph v) ⊔ fromEdgeSet φ ∧
          φ = {e ∈ (G.coTree T).edgeSet |
            e ∉ (starGraph v).edgeSet ∧ ¬ IsInterbranchCycleEdge hTG hT v e} := by
  classical
  have hT_compl : (T.induce {v}ᶜ).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg1, hT.isAcyclic.induce _⟩
  obtain ⟨w, hvw, hw_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
  have hT_decomp : T = (T.induce {v}ᶜ).spanningCoe ⊔ SimpleGraph.edge v w := by
    ext x y
    rw [sup_adj, SimpleGraph.map_adj, adj_edge]
    constructor
    · intro hxy
      by_cases hx : x = v
      · subst hx; right; refine ⟨?_, hxy.ne⟩; rw [hw_uniq y hxy]
      · by_cases hy : y = v
        · subst hy; right; refine ⟨?_, hxy.ne⟩; rw [hw_uniq x hxy.symm, Sym2.eq_swap]
        · left; exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, rfl, rfl⟩
    · rintro (⟨⟨a, _⟩, ⟨b, _⟩, hab, rfl, rfl⟩ | ⟨hEq, _⟩)
      · exact hab
      · rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hvw
        · exact hvw.symm
  let φ : Set (Sym2 V) := {e ∈ (G.coTree T).edgeSet |
    e ∉ (starGraph v).edgeSet ∧ ¬ IsInterbranchCycleEdge hTG hT v e}
  have hφ_sub : φ ⊆ possibleNonInterbranchEdges T hT v := by
    intro e ⟨he_co, heS, hnib⟩
    have he_diff : e ∈ G.edgeSet \ T.edgeSet := (edgeSet_coTree G T) ▸ he_co
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet he_diff.1
    rw [isInterbranchCycleEdge_iff_not_isAncestor] at hnib
    have hanc : hT.IsAncestor v e.out.1 e.out.2 ∨ hT.IsAncestor v e.out.2 e.out.1 := by
      by_contra hnot
      rw [not_or] at hnot
      exact hnib ⟨he_co, hnot.1, hnot.2⟩
    exact ⟨hnd, he_diff.2, heS, hanc⟩
  have hG_decomp : G = (T ⊔ starGraph v) ⊔ fromEdgeSet φ := by
    ext x y
    simp only [φ, sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, edgeSet_coTree, Set.mem_sdiff,
      mem_edgeSet]
    constructor
    · intro hxy
      by_cases hTxy : T.Adj x y
      · exact .inl (.inl hTxy)
      · by_cases hSxy : (starGraph v).Adj x y
        · exact .inl (.inr hSxy)
        · refine .inr ⟨⟨⟨hxy, hTxy⟩, hSxy, fun hib ↦ ?_⟩, hxy.ne⟩
          have hmem := mem_interbranchCycleEdges_iff.mpr hib
          rw [hempty] at hmem
          exact Finset.notMem_empty _ hmem
    · rintro ((hTxy | hSxy) | ⟨⟨⟨hGxy, _⟩, _⟩, _⟩)
      · exact hTG hTxy
      · exact hStarG hSxy
      · exact hGxy
  exact ⟨hT_compl, ⟨w, ⟨hvw, hT_decomp, φ, hφ_sub, hG_decomp, rfl⟩,
    fun w' ⟨hvw', _⟩ ↦ hw_uniq w' hvw'⟩⟩

end AlgorithmOneSpace

/-! ### 3. Concrete Two-Branch Reduction Witness on `Fin 5` -/

section Witness

/-- A two-branch spanning tree on `Fin 5` rooted at `0` with paths `0-1-2` and `0-3-4`. -/
def twoBranchBaseTree : SimpleGraph (Fin 5) :=
  fromEdgeSet ({s(0, 1), s(1, 2), s(0, 3), s(3, 4)} : Set (Sym2 (Fin 5)))

/-- Definitional unfolding of `twoBranchBaseTree`. -/
theorem twoBranchBaseTree_def :
    twoBranchBaseTree =
      fromEdgeSet ({s(0, 1), s(1, 2), s(0, 3), s(3, 4)} : Set (Sym2 (Fin 5))) := rfl

/-- Adjacency characterization for `twoBranchBaseTree`. -/
@[simp, grind =]
theorem twoBranchBaseTree_adj (x y : Fin 5) :
    twoBranchBaseTree.Adj x y ↔
      x ≠ y ∧ (s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨
        s(x, y) = s(0, 3) ∨ s(x, y) = s(3, 4)) := by
  rw [twoBranchBaseTree_def, fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, and_comm]

private local instance instDecidableRelTwoBranchBaseTreeAdj :
    DecidableRel twoBranchBaseTree.Adj :=
  fun x y ↦ decidable_of_iff _ (twoBranchBaseTree_adj x y).symm

/-- `twoBranchBaseTree` is a tree. -/
theorem isTree_twoBranchBaseTree : twoBranchBaseTree.IsTree := by
  refine isTree_iff_connected_and_card.mpr ⟨?_, ?_⟩
  · have h0 : ∀ x : Fin 5, twoBranchBaseTree.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact Reachable.refl 0
      · exact (twoBranchBaseTree_adj 0 1 |>.mpr (by decide)).reachable
      · exact (twoBranchBaseTree_adj 0 1 |>.mpr (by decide)).reachable.trans
          (twoBranchBaseTree_adj 1 2 |>.mpr (by decide)).reachable
      · exact (twoBranchBaseTree_adj 0 3 |>.mpr (by decide)).reachable
      · exact (twoBranchBaseTree_adj 0 3 |>.mpr (by decide)).reachable.trans
          (twoBranchBaseTree_adj 3 4 |>.mpr (by decide)).reachable
    exact ⟨fun x y ↦ (h0 x).symm.trans (h0 y)⟩
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card]
    decide

/-- A concrete two-branch test graph on `Fin 5` containing `twoBranchBaseTree`, `starGraph 0`,
and the interbranch cycle-edge `s(1, 3)`. -/
def twoBranchTestGraph : SimpleGraph (Fin 5) :=
  twoBranchBaseTree ⊔ starGraph 0 ⊔ SimpleGraph.edge 1 3

/-- Definitional unfolding of `twoBranchTestGraph`. -/
theorem twoBranchTestGraph_def :
    twoBranchTestGraph = twoBranchBaseTree ⊔ starGraph 0 ⊔ SimpleGraph.edge 1 3 := rfl

/-- Adjacency characterization for `twoBranchTestGraph`. -/
@[simp, grind =]
theorem twoBranchTestGraph_adj (x y : Fin 5) :
    twoBranchTestGraph.Adj x y ↔
      twoBranchBaseTree.Adj x y ∨ (starGraph 0).Adj x y ∨ (s(1, 3) = s(x, y) ∧ x ≠ y) := by
  simp only [twoBranchTestGraph_def, sup_adj, adj_edge, or_assoc]

private local instance instDecidableRelTwoBranchTestGraphAdj :
    DecidableRel twoBranchTestGraph.Adj :=
  fun x y ↦ decidable_of_iff _ (twoBranchTestGraph_adj x y).symm

/-- Non-degenerate intended-domain witness on `Fin 5`: `twoBranchBaseTree` has two branches at
`0` (`Nat.card (neighborSet 0) = 2`, hence not a star), `twoBranchTestGraph` is non-complete and
has unique interbranch cycle-edge `s(1, 3)`, and removing `interbranchCycleEdges` leaves an empty
interbranch set whose `treeIntersectionNumber` satisfies `Lemma \label{lemma:partition}` across the
two branches `{1, 3}`. -/
theorem twoBranch_reduction_witness :
    let hT := isTree_twoBranchBaseTree
    have hTG : twoBranchBaseTree ≤ twoBranchTestGraph := le_sup_left.trans le_sup_left
    starGraph (0 : Fin 5) ≤ twoBranchTestGraph ∧
      twoBranchTestGraph ≠ ⊤ ∧
      Nat.card (twoBranchBaseTree.neighborSet 0) = 2 ∧
      ¬ twoBranchBaseTree.IsStar ∧
      interbranchCycleEdges twoBranchTestGraph twoBranchBaseTree hTG hT 0 = {s(1, 3)} ∧
      let G' := twoBranchTestGraph.deleteEdges
        (interbranchCycleEdges twoBranchTestGraph twoBranchBaseTree hTG hT 0)
      have hTG' : twoBranchBaseTree ≤ G' := le_deleteEdges_of_disjoint hTG
        (disjoint_interbranchCycleEdges_tree twoBranchTestGraph twoBranchBaseTree hTG hT 0)
      interbranchCycleEdges G' twoBranchBaseTree hTG' hT 0 = ∅ ∧
      twoBranchBaseTree.neighborSet 0 = {1, 3} ∧
      treeIntersectionNumber G' twoBranchBaseTree =
        ∑ w ∈ ({1, 3} : Finset (Fin 5)),
          treeIntersectionNumber (principalSubgraph G' hT 0 w) (principalSubtree hT 0 w) ∧
      treeIntersectionNumber G' twoBranchBaseTree = 0 ∧
      treeIntersectionNumber G' (starGraph 0) = 0 := by
  classical
  dsimp only
  have hT := isTree_twoBranchBaseTree
  have hTG : twoBranchBaseTree ≤ twoBranchTestGraph := le_sup_left.trans le_sup_left
  have hStarG : starGraph (0 : Fin 5) ≤ twoBranchTestGraph := le_sup_right.trans le_sup_left
  have hne_top : twoBranchTestGraph ≠ ⊤ := fun hEq ↦
    (by decide : ¬ twoBranchTestGraph.Adj 2 4) (hEq ▸ by decide)
  have hdeg0 : Nat.card (twoBranchBaseTree.neighborSet 0) = 2 := by
    rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]; decide
  have hnstar : ¬ twoBranchBaseTree.IsStar := fun ⟨r, hr⟩ ↦ by
    have hall : ∀ x : Fin 5, x ≠ r → twoBranchBaseTree.Adj r x := fun x hx ↦ by
      rw [hr]; exact starGraph_adj.mpr ⟨hx.symm, .inl rfl⟩
    fin_cases r
    · exact (by decide : ¬ twoBranchBaseTree.Adj 0 2) (hall 2 (by decide))
    · exact (by decide : ¬ twoBranchBaseTree.Adj 1 3) (hall 3 (by decide))
    · exact (by decide : ¬ twoBranchBaseTree.Adj 2 0) (hall 0 (by decide))
    · exact (by decide : ¬ twoBranchBaseTree.Adj 3 1) (hall 1 (by decide))
    · exact (by decide : ¬ twoBranchBaseTree.Adj 4 0) (hall 0 (by decide))
  have hp01 : hT.uniquePath (0 : Fin 5) 1 =
      Walk.cons (twoBranchBaseTree_adj 0 1 |>.mpr (by decide)) .nil :=
    (hT.uniquePath_eq_of_isPath (by simp [Walk.isPath_def])).symm
  have hp02 : hT.uniquePath (0 : Fin 5) 2 =
      Walk.cons (twoBranchBaseTree_adj 0 1 |>.mpr (by decide))
        (Walk.cons (twoBranchBaseTree_adj 1 2 |>.mpr (by decide)) .nil) :=
    (hT.uniquePath_eq_of_isPath (by simp [Walk.isPath_def])).symm
  have hp03 : hT.uniquePath (0 : Fin 5) 3 =
      Walk.cons (twoBranchBaseTree_adj 0 3 |>.mpr (by decide)) .nil :=
    (hT.uniquePath_eq_of_isPath (by simp [Walk.isPath_def])).symm
  have hp04 : hT.uniquePath (0 : Fin 5) 4 =
      Walk.cons (twoBranchBaseTree_adj 0 3 |>.mpr (by decide))
        (Walk.cons (twoBranchBaseTree_adj 3 4 |>.mpr (by decide)) .nil) :=
    (hT.uniquePath_eq_of_isPath (by simp [Walk.isPath_def])).symm
  have hco_fin : (twoBranchTestGraph.coTree twoBranchBaseTree).edgeFinset =
      {s(0, 2), s(0, 4), s(1, 3)} := by decide
  have hib13 : IsInterbranchCycleEdge hTG hT 0 s(1, 3) := by
    rw [isInterbranchCycleEdge_mk_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mem_edgeFinset, hco_fin]; decide
    · simp [IsTree.isAncestor_def, hp03]
    · simp [IsTree.isAncestor_def, hp01]
  have hib_eq :
      interbranchCycleEdges twoBranchTestGraph twoBranchBaseTree hTG hT 0 = {s(1, 3)} := by
    ext e
    rw [mem_interbranchCycleEdges_iff]
    constructor
    · intro hib
      have hm := mem_edgeFinset.mpr (mem_coTree_of_isInterbranch hib)
      rw [hco_fin, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact absurd (not_mem_of_isInterbranchCycleEdge hib) (by decide)
      · exact absurd (not_mem_of_isInterbranchCycleEdge hib) (by decide)
      · exact Finset.mem_singleton.mpr rfl
    · intro he
      rw [Finset.mem_singleton.mp he]
      exact hib13
  let G' := twoBranchTestGraph.deleteEdges
    (interbranchCycleEdges twoBranchTestGraph twoBranchBaseTree hTG hT 0)
  have hTG' : twoBranchBaseTree ≤ G' := le_deleteEdges_of_disjoint hTG
    (disjoint_interbranchCycleEdges_tree twoBranchTestGraph twoBranchBaseTree hTG hT 0)
  have hStarG' : starGraph (0 : Fin 5) ≤ G' := le_deleteEdges_starGraph hStarG
    (fun e he ↦ not_mem_of_isInterbranchCycleEdge (mem_interbranchCycleEdges_iff.mp he))
  have hempty' := interbranchCycleEdges_deleteEdges_interbranch_eq_empty hTG hT 0 hTG'
  have hnbr_set : twoBranchBaseTree.neighborSet 0 = {1, 3} := by
    ext x; rw [mem_neighborSet, twoBranchBaseTree_adj]; fin_cases x <;> decide
  have hpart : treeIntersectionNumber G' twoBranchBaseTree =
      ∑ w ∈ ({1, 3} : Finset (Fin 5)),
        treeIntersectionNumber (principalSubgraph G' hT 0 w) (principalSubtree hT 0 w) := by
    have hsum := treeIntersectionNumber_eq_sum_principalSubgraph hTG' hT 0 hempty'
    have hnbr : twoBranchBaseTree.neighborFinset 0 = {1, 3} := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      exact Set.ext_iff.mp hnbr_set w
    rwa [hnbr] at hsum
  have hco' : (G'.coTree twoBranchBaseTree).edgeFinset = {s(0, 2), s(0, 4)} := by
    ext e
    rw [mem_edgeFinset, edgeSet_coTree_deleteEdges, Set.mem_sdiff, ← mem_edgeFinset, hco_fin,
      hib_eq, Finset.coe_singleton, Set.mem_singleton_iff]
    fin_cases e <;> decide
  have hp02_edges : ∀ {x y : Sym2 (Fin 5)}, s(x.out.1, x.out.2) = s(0, 2) →
      s(y.out.1, y.out.2) = s(0, 4) →
      ¬ ∃ f, f ∈ (hT.uniquePath x.out.1 x.out.2).edges ∧
        f ∈ (hT.uniquePath y.out.1 y.out.2).edges := by
    intro x y hx hy ⟨f, hf1, hf2⟩
    have hfx : f ∈ [s((0 : Fin 5), 1), s(1, 2)] := by
      rcases Sym2.eq_iff.mp hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hp02] at hf1; exact hf1
      · rw [h1, h2, ← hT.uniquePath_reverse 0 2, Walk.edges_reverse, List.mem_reverse, hp02]
          at hf1
        exact hf1
    have hfy : f ∈ [s((0 : Fin 5), 3), s(3, 4)] := by
      rcases Sym2.eq_iff.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2, hp04] at hf2; exact hf2
      · rw [h1, h2, ← hT.uniquePath_reverse 0 4, Walk.edges_reverse, List.mem_reverse, hp04]
          at hf2
        exact hf2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfx hfy
    rcases hfx with hfx | hfx <;> rcases hfy with hfy | hfy <;>
      rw [hfx] at hfy <;> revert hfy <;> decide
  have hG'T : treeIntersectionNumber G' twoBranchBaseTree = 0 := by
    have h2 := two_mul_treeIntersectionNumber_eq_card_chord_pairs hTG' hT
    have hempty_pairs : {p : (G'.coTree twoBranchBaseTree).edgeSet ×
          (G'.coTree twoBranchBaseTree).edgeSet |
        p.1 ≠ p.2 ∧ ∃ f, f ∈ (hT.uniquePath p.1.1.out.1 p.1.1.out.2).edges ∧
          f ∈ (hT.uniquePath p.2.1.out.1 p.2.1.out.2).edges} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.mpr fun ⟨⟨e₁, he₁⟩, ⟨e₂, he₂⟩⟩ ⟨hne, f, hf1, hf2⟩ ↦ ?_
      have hm1 : e₁ ∈ ({s(0, 2), s(0, 4)} : Finset (Sym2 (Fin 5))) :=
        hco' ▸ mem_edgeFinset.mpr he₁
      have hm2 : e₂ ∈ ({s(0, 2), s(0, 4)} : Finset (Sym2 (Fin 5))) :=
        hco' ▸ mem_edgeFinset.mpr he₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
      · exact hne rfl
      · exact hp02_edges (Sym2.mk_fst_out_snd_out _) (Sym2.mk_fst_out_snd_out _) ⟨f, hf1, hf2⟩
      · exact hp02_edges (Sym2.mk_fst_out_snd_out _) (Sym2.mk_fst_out_snd_out _) ⟨f, hf2, hf1⟩
      · exact hne rfl
    rw [hempty_pairs] at h2
    simp only [Nat.card_of_isEmpty, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h2
    exact h2
  have hG'S : treeIntersectionNumber G' (starGraph 0) = 0 := by
    have h2 := two_mul_treeIntersectionNumber_starGraph hStarG'
    have hG's : ∀ u ∈ Finset.univ.erase (0 : Fin 5),
        (G'.degree u - 1) * (G'.degree u - 2) = 0 := fun u hu ↦ by
      have hG'_adj : ∀ a b : Fin 5, G'.Adj a b ↔
          (twoBranchBaseTree.Adj a b ∨ (starGraph 0).Adj a b) := fun a b ↦ by
        simp only [G', hib_eq, Finset.coe_singleton, deleteEdges_adj, Set.mem_singleton_iff,
          twoBranchTestGraph_adj]
        constructor
        · rintro ⟨(h1 | h2 | ⟨h3, _⟩), hne⟩
          · exact .inl h1
          · exact .inr h2
          · exact (hne h3.symm).elim
        · rintro (h1 | h2)
          · refine ⟨.inl h1, fun hEq ↦ ?_⟩
            rw [twoBranchBaseTree_adj] at h1
            rcases h1.2 with h | h | h | h <;> rw [hEq] at h <;> revert h <;> decide
          · refine ⟨.inr (.inl h2), fun hEq ↦ ?_⟩
            rcases (starGraph_adj.mp h2).2 with h | h <;>
              [have hs : (0 : Fin 5) ∈ s(1, 3) := hEq ▸ h ▸ Sym2.mem_mk_left _ _;
               have hs : (0 : Fin 5) ∈ s(1, 3) := hEq ▸ h ▸ Sym2.mem_mk_right _ _] <;>
              revert hs <;> decide
      have hdeg_le : G'.degree u ≤ 2 := by
        have hsub : G'.neighborFinset u ⊆ ({0, 1, 2, 3, 4} : Finset (Fin 5)).filter fun x ↦
            twoBranchBaseTree.Adj u x ∨ (starGraph 0).Adj u x := fun x hx ↦
          Finset.mem_filter.mpr ⟨by fin_cases x <;> simp, (hG'_adj u x).mp
            ((mem_neighborFinset G' u x).mp hx)⟩
        rw [← card_neighborFinset_eq_degree]
        have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
        refine (Finset.card_le_card hsub).trans ?_
        fin_cases u
        · exact (hu0 rfl).elim
        · decide
        · decide
        · decide
        · decide
      have hcases : G'.degree u = 0 ∨ G'.degree u = 1 ∨ G'.degree u = 2 := by omega
      rcases hcases with h | h | h <;> simp [h]
    rw [Finset.sum_eq_zero hG's] at h2
    omega
  exact ⟨hStarG, hne_top, hdeg0, hnstar, hib_eq, hempty', hnbr_set, hpart, hG'T, hG'S⟩

end Witness

end Papers.arxiv_2102_13193

end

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

public import Papers.arxiv_2102_13193.TreeCycles
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.FlowLattice
public import PaperLib.Optimization.Combinatorial.SpanningTree
public import PaperLib.Probability.Combinatorics.RandomIntersectionGraph.Basic

/-!
# Minimum Spanning Tree Cycle Intersection: Section 1 Formulations

Alternative formulations of the Minimum Spanning Tree Cycle Intersection (MSTCI) problem via
intersection graphs, bond matroids and dendroids, and cellular/binary homology bases from Manuel
Dubinsky, César Massri, and Gabriel Taubin, *Minimum Spanning Tree Cycle Intersection Problem*
(`arXiv:2102.13193v2`, Sections 1.1–1.3).

## Main declarations

* Section 1.1: `cycleIntersectionGraph`,
  `treeIntersectionNumber_eq_card_induce_cycleIntersectionGraph`,
  `isMSTCISolution_iff_induce_cycleIntersectionGraph`.
* Section 1.2: `minimal_inter_isCircuit_dual_graphicMatroid_iff`,
  `isSpanningTree_iff_inter_isCircuit_dual_and_sdiff_singleton`, `IsGraphBond`,
  `isCircuit_dual_graphicMatroid_iff_isGraphBond`, `fundamentalBond`,
  `isCircuit_graphicMatroid_treeCycleOfEdge`, `fundamentalBond_eq_fundCocircuit`,
  `isCircuit_dual_fundamentalBond`, `isGraphBond_fundamentalBond`, `dendroidBasisPairs`,
  `treeIntersectionNumber_eq_ncard_dendroidBasisPairs`,
  `isMSTCISolution_iff_ncard_dendroidBasisPairs`.
* Section 1.3: `fundamentalFlowChain`, `fundamentalFlowBasis`,
  `span_toFlow_treeCycleOfEdge_eq_flowSpace`, `finrank_flowSpace_add_card_verts`,
  `finrank_flowSpace_of_connected`, `fundamentalCycleSpaceBasis`,
  `span_toCycleSpace_treeCycleOfEdge_eq_top`.

## Source correspondence

* Section 1.1 (`main.tex`, lines 119–146): intersection-graph formulation.
* Section 1.2 (`main.tex`, lines 147–207): bond matroid, dendroids, fundamental bonds, pair count.
* Section 1.3 (`main.tex`, lines 208–282): `ℤ`-flow lattice rank (`c` components) and bases.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_13193

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Intersection-Graph Formulation (Section 1.1) -/

section IntersectionGraphFormulation
variable {V : Type*} {G T : SimpleGraph V}

/-- The *cycle intersection graph* $\Omega(\mathscr{F})$ on `SimpleCycle G`. -/
def cycleIntersectionGraph (G : SimpleGraph V) : SimpleGraph (SimpleCycle G) :=
  intersectionGraph fun c : SimpleCycle G ↦ (c.edges : Set (Sym2 V))

/-- Definitional unfolding of `cycleIntersectionGraph`. -/
theorem cycleIntersectionGraph_def (G : SimpleGraph V) :
    cycleIntersectionGraph G =
      intersectionGraph fun c : SimpleCycle G ↦ (c.edges : Set (Sym2 V)) := rfl

@[simp, grind =]
theorem cycleIntersectionGraph_adj (G : SimpleGraph V) (c₁ c₂ : SimpleCycle G) :
    (cycleIntersectionGraph G).Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ((c₁.edges : Set (Sym2 V)) ∩ c₂.edges).Nonempty := Iff.rfl

/-- `treeIntersectionNumber G T` equals the edge count of the subgraph induced on
`treeCycles G T` inside `cycleIntersectionGraph G`. -/
theorem treeIntersectionNumber_eq_card_induce_cycleIntersectionGraph [Fintype V]
    (hTG : T ≤ G) (hT : T.IsTree) :
    treeIntersectionNumber G T =
      Nat.card
        ((cycleIntersectionGraph G).induce (treeCycles G T : Set (SimpleCycle G))).edgeSet := by
  classical
  let H := (cycleIntersectionGraph G).induce (treeCycles G T : Set (SimpleCycle G))
  have hdeg : ∀ x : (treeCycles G T : Set (SimpleCycle G)),
      H.degree x = cycleIntersectionNumber G T x.1 := fun x ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_cycleIntersectingSet]
    refine Finset.card_bij (fun y _ ↦ y.1) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
      fun c' hc' ↦ ?_
    · rw [mem_neighborFinset] at hy
      change (cycleIntersectionGraph G).Adj x.1 y.1 at hy
      rw [cycleIntersectionGraph_adj] at hy; rw [mem_cycleIntersectingSet_iff]
      exact ⟨y.2, cycleIntersectsIndicator_eq_one_iff.mpr ⟨
        (exists_mem_edges_and_mem_tree_iff_set_inter_nonempty hTG hT (mem_treeCycles_iff.mp x.2)
          (mem_treeCycles_iff.mp y.2) hy.1).mpr hy.2, hy.1⟩⟩
    · obtain ⟨hc'T, hind⟩ := mem_cycleIntersectingSet_iff.mp hc'
      obtain ⟨hex, hne⟩ := cycleIntersectsIndicator_eq_one_iff.mp hind
      refine ⟨⟨c', hc'T⟩, ?_, rfl⟩; rw [mem_neighborFinset]
      exact ⟨hne, (exists_mem_edges_and_mem_tree_iff_set_inter_nonempty hTG hT
        (mem_treeCycles_iff.mp x.2) (mem_treeCycles_iff.mp hc'T) hne).mp hex⟩
  have hsum := H.sum_degrees_eq_twice_card_edges; simp_rw [hdeg] at hsum
  have hcoe : (∑ x : (treeCycles G T : Set (SimpleCycle G)), cycleIntersectionNumber G T x.1) =
      ∑ c ∈ treeCycles G T, cycleIntersectionNumber G T c :=
    Finset.sum_coe_sort (treeCycles G T) (cycleIntersectionNumber G T)
  rw [hcoe, ← two_mul_treeIntersectionNumber G T] at hsum
  change treeIntersectionNumber G T = Nat.card H.edgeSet
  rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset]; omega

/-- Intersection-graph characterization of MSTCI-optimal spanning trees. -/
theorem isMSTCISolution_iff_induce_cycleIntersectionGraph [Fintype V] :
    IsMSTCISolution G T ↔
      T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree →
        Nat.card
          ((cycleIntersectionGraph G).induce (treeCycles G T : Set (SimpleCycle G))).edgeSet ≤
        Nat.card
          ((cycleIntersectionGraph G).induce
            (treeCycles G T' : Set (SimpleCycle G))).edgeSet := by
  rw [isMSTCISolution_iff]
  exact and_congr_right fun hTG ↦ and_congr_right fun hT ↦ forall_congr' fun T' ↦
    imp_congr_right fun hT'G ↦ imp_congr_right fun hT' ↦ by
      rw [treeIntersectionNumber_eq_card_induce_cycleIntersectionGraph hTG hT,
        treeIntersectionNumber_eq_card_induce_cycleIntersectionGraph hT'G hT']

end IntersectionGraphFormulation

/-! ### 2. Bond Matroid, Dendroids, and Fundamental Bonds (Section 1.2) -/

section BondMatroidFormulation
variable {V : Type*} {G T : SimpleGraph V}

private lemma mem_coTree_edgeSet_iff {e : Sym2 V} :
    e ∈ (G.coTree T).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ T.edgeSet := by
  rw [edgeSet_coTree, Set.mem_sdiff]

private lemma graphicMatroid_spanning_iff_forall_isCircuit_dual {X : Set (Sym2 V)} :
    G.graphicMatroid.Spanning X ↔
      X ⊆ G.edgeSet ∧ ∀ A, (G.graphicMatroid)✶.IsCircuit A → (A ∩ X).Nonempty := by
  refine ⟨fun hX ↦ ⟨hX.subset_ground, fun A hA ↦ ?_⟩, fun ⟨hXE, hall⟩ ↦ ?_⟩
  · by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty] at hemp
    exact (Matroid.indep_iff_forall_subset_not_isCircuit Set.sdiff_subset).mp
      ((G.graphicMatroid.spanning_iff_compl_coindep hX.subset_ground).mp hX) A
      (Set.subset_sdiff.mpr ⟨hA.subset_ground, hemp⟩) hA
  · rw [G.graphicMatroid.spanning_iff_compl_coindep hXE]
    refine (Matroid.indep_iff_forall_subset_not_isCircuit Set.sdiff_subset).mpr fun A hsub hA ↦ ?_
    obtain ⟨e, heA, heX⟩ := hall A hA; exact (hsub heA).2 heX

/-- Bond-matroid dendroid characterization (`Minimal` form): spanning trees of a connected graph
are precisely minimal edge sets meeting every circuit of the dual graphic matroid. -/
theorem minimal_inter_isCircuit_dual_graphicMatroid_iff (hG : G.Connected) {D : Set (Sym2 V)} :
    Minimal (fun X ↦ X ⊆ G.edgeSet ∧ ∀ A, (G.graphicMatroid)✶.IsCircuit A → (A ∩ X).Nonempty)
      D ↔ G.IsSpanningTree D := by
  have heq : (fun X ↦ X ⊆ G.edgeSet ∧ ∀ A, (G.graphicMatroid)✶.IsCircuit A → (A ∩ X).Nonempty) =
      G.graphicMatroid.Spanning :=
    funext fun _ ↦ propext graphicMatroid_spanning_iff_forall_isCircuit_dual.symm
  rw [heq, ← Matroid.isBase_iff_minimal_spanning, hG.graphicMatroid_isBase_iff_isSpanningTree]

/-- Bond-matroid dendroid characterization (single-edge deletion form). -/
theorem isSpanningTree_iff_inter_isCircuit_dual_and_sdiff_singleton (hG : G.Connected)
    {D : Set (Sym2 V)} :
    (D ⊆ G.edgeSet ∧ (∀ A, (G.graphicMatroid)✶.IsCircuit A → (A ∩ D).Nonempty) ∧
      ∀ e ∈ D, ∃ A, (G.graphicMatroid)✶.IsCircuit A ∧ Disjoint A (D \ {e})) ↔
      G.IsSpanningTree D := by
  rw [← minimal_inter_isCircuit_dual_graphicMatroid_iff hG, ← and_assoc,
    Set.minimal_iff_forall_ssubset]
  refine ⟨fun ⟨hsp, hdel⟩ ↦ ⟨hsp, fun Y hYD ⟨_, hY⟩ ↦ ?_⟩,
    fun ⟨hsp, hmin⟩ ↦ ⟨hsp, fun e heD ↦ ?_⟩⟩
  · obtain ⟨e, heD, heY⟩ := Set.exists_of_ssubset hYD
    obtain ⟨A, hA, hdj⟩ := hdel e heD; obtain ⟨x, hxA, hxY⟩ := hY A hA
    exact Set.disjoint_left.mp hdj hxA ⟨hYD.subset hxY, fun hxe ↦ heY (hxe ▸ hxY)⟩
  · have hnot := hmin (Set.sdiff_singleton_ssubset.mpr heD); push Not at hnot
    obtain ⟨A, hA, hne⟩ := hnot (Set.sdiff_subset.trans hsp.1)
    exact ⟨A, hA, Set.disjoint_iff_inter_eq_empty.mpr hne⟩

/-- An *atom* (bond) of the bond matroid of `G`: an edge subset `A ⊆ G.edgeSet` whose deletion
determines two connected components, with every edge of `A` having endpoints in distinct
components of `G.deleteEdges A`. -/
def IsGraphBond (G : SimpleGraph V) (A : Set (Sym2 V)) : Prop :=
  A ⊆ G.edgeSet ∧ Nat.card (G.deleteEdges A).ConnectedComponent = 2 ∧
    ∀ e ∈ A, ∃ u v : V, e = s(u, v) ∧
      (G.deleteEdges A).connectedComponentMk u ≠ (G.deleteEdges A).connectedComponentMk v

/-- Definitional unfolding of `IsGraphBond`. -/
theorem isGraphBond_def (G : SimpleGraph V) (A : Set (Sym2 V)) :
    IsGraphBond G A =
      (A ⊆ G.edgeSet ∧ Nat.card (G.deleteEdges A).ConnectedComponent = 2 ∧
        ∀ e ∈ A, ∃ u v : V, e = s(u, v) ∧
          (G.deleteEdges A).connectedComponentMk u ≠
            (G.deleteEdges A).connectedComponentMk v) := rfl

/-- Characterization of `IsGraphBond G A`. -/
theorem isGraphBond_iff (G : SimpleGraph V) (A : Set (Sym2 V)) :
    IsGraphBond G A ↔
      A ⊆ G.edgeSet ∧ Nat.card (G.deleteEdges A).ConnectedComponent = 2 ∧
        ∀ e ∈ A, ∃ u v : V, e = s(u, v) ∧
          (G.deleteEdges A).connectedComponentMk u ≠
            (G.deleteEdges A).connectedComponentMk v := Iff.rfl

private lemma fromEdgeSet_edgeSet_sdiff (G : SimpleGraph V) (X : Set (Sym2 V)) :
    fromEdgeSet (G.edgeSet \ X) = G.deleteEdges X := by
  ext u v; simp only [fromEdgeSet_adj, Set.mem_sdiff, mem_edgeSet, deleteEdges_adj]
  exact ⟨fun ⟨⟨hadj, hX⟩, _⟩ ↦ ⟨hadj, hX⟩, fun ⟨hadj, hX⟩ ↦ ⟨⟨hadj, hX⟩, hadj.ne⟩⟩

private lemma deleteEdges_sdiff_singleton_deleteEdges (G : SimpleGraph V)
    {A : Set (Sym2 V)} {e : Sym2 V} (he : e ∈ A) :
    (G.deleteEdges (A \ {e})).deleteEdges {e} = G.deleteEdges A := by
  ext u v; simp only [deleteEdges_adj, Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not]
  exact ⟨fun ⟨⟨hadj, h⟩, hne⟩ ↦ ⟨hadj, fun ha ↦ hne (h ha)⟩,
    fun ⟨hadj, hA⟩ ↦ ⟨⟨hadj, fun ha ↦ (hA ha).elim⟩, fun heq ↦ hA (heq ▸ he)⟩⟩

private lemma graphicMatroid_spanning_sdiff_iff_connected (hG : G.Connected) (X : Set (Sym2 V)) :
    G.graphicMatroid.Spanning (G.edgeSet \ X) ↔ (G.deleteEdges X).Connected := by
  refine ⟨fun hsp ↦ ?_, fun hconn ↦ ?_⟩
  · obtain ⟨B, hB, hBX⟩ := (Matroid.spanning_iff_exists_isBase_subset
      (M := G.graphicMatroid) Set.sdiff_subset).mp hsp
    have hle : fromEdgeSet B ≤ G.deleteEdges X := by
      rw [← fromEdgeSet_edgeSet_sdiff]; exact fromEdgeSet_mono hBX
    exact (hG.graphicMatroid_isBase_iff.mp hB).2.connected.mono hle
  · obtain ⟨T, hTX, hT⟩ := hconn.exists_spanning_tree
    have hB : G.graphicMatroid.IsBase T.edgeSet :=
      hG.graphicMatroid_isBase_iff_isSpanningTree.mpr
        (isSpanningTree_edgeSet_iff.mpr ⟨hTX.trans (G.deleteEdges_le X), hT⟩)
    have hBX : T.edgeSet ⊆ G.edgeSet \ X := by rw [← edgeSet_deleteEdges]; exact edgeSet_mono hTX
    exact (Matroid.spanning_iff_exists_isBase_subset Set.sdiff_subset).mpr ⟨T.edgeSet, hB, hBX⟩

private lemma reachable_or_of_walk_deleteEdges {A : Set (Sym2 V)} {u₀ v₀ w z : V}
    (q : (G.deleteEdges (A \ {s(u₀, v₀)})).Walk w z)
    (hz : (G.deleteEdges A).Reachable u₀ z ∨ (G.deleteEdges A).Reachable v₀ z) :
    (G.deleteEdges A).Reachable u₀ w ∨ (G.deleteEdges A).Reachable v₀ w := by
  induction q with
  | nil => exact hz
  | @cons a b _ hab _ ih =>
    have hb := ih hz
    by_cases heq : s(a, b) = s(u₀, v₀)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [.inl .rfl, .inr .rfl]
    · obtain ⟨hadjG, hnot⟩ := deleteEdges_adj.mp hab
      have hadj : (G.deleteEdges A).Adj a b :=
        deleteEdges_adj.mpr ⟨hadjG, fun ha ↦ heq (by_contra fun hne ↦ hnot ⟨ha, hne⟩)⟩
      exact hb.imp (fun h ↦ h.trans hadj.reachable.symm) (fun h ↦ h.trans hadj.reachable.symm)

private lemma nat_card_eq_two_of_two_elems {α : Type*} {c₁ c₂ : α} (hne : c₁ ≠ c₂)
    (hall : ∀ c : α, c = c₁ ∨ c = c₂) : Nat.card α = 2 := by
  classical
  have heq : α ≃ Bool :=
    { toFun := fun c ↦ if c = c₁ then true else false
      invFun := fun b ↦ if b then c₁ else c₂
      left_inv := fun c ↦ by rcases hall c with rfl | rfl <;> simp [hne.symm]
      right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma eq_or_eq_of_nat_card_eq_two {α : Type*} (hcard : Nat.card α = 2)
    {c₁ c₂ : α} (hne : c₁ ≠ c₂) (c : α) : c = c₁ ∨ c = c₂ := by
  classical
  have _ : Finite α := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype α := Fintype.ofFinite α
  have hfc : Fintype.card α = 2 := by rwa [← Nat.card_eq_fintype_card]
  have huniv : ({c₁, c₂} : Finset α) = Finset.univ :=
    Finset.eq_univ_of_card ({c₁, c₂} : Finset α) (by rw [Finset.card_pair hne, hfc])
  have hc : c ∈ ({c₁, c₂} : Finset α) := huniv ▸ Finset.mem_univ c
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hc

/-- For a connected graph `G`, the circuits of `(G.graphicMatroid)✶` (the bond matroid) are
precisely the graph bonds `IsGraphBond G A`. -/
theorem isCircuit_dual_graphicMatroid_iff_isGraphBond (hG : G.Connected) {A : Set (Sym2 V)} :
    (G.graphicMatroid)✶.IsCircuit A ↔ IsGraphBond G A := by
  have _ : Nonempty V := hG.nonempty
  rw [← Matroid.isCocircuit_def, Matroid.isCocircuit_iff_minimal_compl_nonspanning']
  have hpred : (fun X ↦ ¬ G.graphicMatroid.Spanning (G.graphicMatroid.E \ X) ∧
      X ⊆ G.graphicMatroid.E) =
      (fun X ↦ ¬ (G.deleteEdges X).Connected ∧ X ⊆ G.edgeSet) := by
    ext X; rw [graphicMatroid_ground, graphicMatroid_spanning_sdiff_iff_connected hG]
  rw [hpred]
  refine ⟨fun hmin ↦ ?_, fun ⟨hAG, hcard2, hends⟩ ↦ ?_⟩
  · have hnot_conn : ¬ (G.deleteEdges A).Connected := hmin.prop.1
    have hAG : A ⊆ G.edgeSet := hmin.prop.2
    have hends : ∀ e ∈ A, ∃ u v : V, e = s(u, v) ∧
        (G.deleteEdges A).connectedComponentMk u ≠ (G.deleteEdges A).connectedComponentMk v := by
      intro e heA; have heG : e ∈ G.edgeSet := hAG heA
      induction e using Sym2.ind with | _ u v =>
        refine ⟨u, v, rfl, fun hmk ↦ ?_⟩
        have hnot_prop := hmin.not_prop_of_ssubset (Set.sdiff_singleton_ssubset.mpr heA)
        have hconn' : (G.deleteEdges (A \ {s(u, v)})).Connected :=
          by_contra fun hnc ↦ hnot_prop ⟨hnc, Set.sdiff_subset.trans hAG⟩
        have hnb : ¬ (G.deleteEdges (A \ {s(u, v)})).IsBridge s(u, v) := by
          rw [isBridge_iff, deleteEdges_sdiff_singleton_deleteEdges G heA]
          exact not_not.mpr (ConnectedComponent.exact hmk)
        apply hnot_conn; rw [← deleteEdges_sdiff_singleton_deleteEdges G heA]
        exact Connected.mk fun a b ↦
          (hconn'.preconnected a b).reachable_deleteEdges_of_not_isBridge hnb
    have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr fun hA ↦
      hnot_conn (by simpa [hA] using hG)
    obtain ⟨e₀, he₀⟩ := hAne; obtain ⟨u₀, v₀, rfl, hne₀⟩ := hends e₀ he₀
    have hnot_prop := hmin.not_prop_of_ssubset (Set.sdiff_singleton_ssubset.mpr he₀)
    have hconn' : (G.deleteEdges (A \ {s(u₀, v₀)})).Connected :=
      by_contra fun hnc ↦ hnot_prop ⟨hnc, Set.sdiff_subset.trans hAG⟩
    have hall : ∀ c : (G.deleteEdges A).ConnectedComponent,
        c = (G.deleteEdges A).connectedComponentMk u₀ ∨
        c = (G.deleteEdges A).connectedComponentMk v₀ :=
      ConnectedComponent.ind fun w ↦ by
        obtain ⟨q⟩ := hconn'.preconnected w u₀
        exact (reachable_or_of_walk_deleteEdges q (.inl .rfl)).imp
          (fun h ↦ ConnectedComponent.sound h.symm) (fun h ↦ ConnectedComponent.sound h.symm)
    exact ⟨hAG, nat_card_eq_two_of_two_elems hne₀ hall, hends⟩
  · refine ⟨⟨fun hconn ↦ ?_, hAG⟩, fun X ⟨hXnc, _⟩ hXA e heA ↦ by_contra fun heX ↦ ?_⟩
    · have h1 : Nat.card (G.deleteEdges A).ConnectedComponent = 1 :=
        card_connectedComponent_eq_one_iff.mpr hconn
      omega
    · obtain ⟨u, v, rfl, hne⟩ := hends e heA
      have hall : ∀ w : V, (G.deleteEdges A).Reachable u w ∨ (G.deleteEdges A).Reachable v w :=
        fun w ↦ (eq_or_eq_of_nat_card_eq_two hcard2 hne
          ((G.deleteEdges A).connectedComponentMk w)).imp
          (fun h ↦ ConnectedComponent.exact h.symm) (fun h ↦ ConnectedComponent.exact h.symm)
      have hadjX : (G.deleteEdges X).Adj u v :=
        deleteEdges_adj.mpr ⟨G.mem_edgeSet.mp (hAG heA), heX⟩
      have hle : G.deleteEdges A ≤ G.deleteEdges X := fun _ _ h ↦
        deleteEdges_adj.mpr ⟨(deleteEdges_adj.mp h).1, fun hX ↦ (deleteEdges_adj.mp h).2 (hXA hX)⟩
      exact hXnc <| Connected.mk fun a b ↦
        have hru : ∀ w : V, (G.deleteEdges X).Reachable u w := fun w ↦
          (hall w).elim (fun h ↦ h.mono hle) (fun h ↦ hadjX.reachable.trans (h.mono hle))
        (hru a).symm.trans (hru b)

/-- The *fundamental bond* $\phi_T(e)$ of an edge `e` relative to `T` in `G`. -/
noncomputable def fundamentalBond (G T : SimpleGraph V) [Fintype V] (e : Sym2 V) : Set (Sym2 V) :=
  {f ∈ G.edgeSet | f.Crosses (T.edgeSide e.out.1 e.out.2)}

/-- Definitional unfolding of `fundamentalBond`. -/
theorem fundamentalBond_def (G T : SimpleGraph V) [Fintype V] (e : Sym2 V) :
    fundamentalBond G T e = {f ∈ G.edgeSet | f.Crosses (T.edgeSide e.out.1 e.out.2)} := rfl

@[simp, grind =]
theorem mem_fundamentalBond_iff [Fintype V] {e f : Sym2 V} :
    f ∈ fundamentalBond G T e ↔ f ∈ G.edgeSet ∧ f.Crosses (T.edgeSide e.out.1 e.out.2) :=
  Iff.rfl

/-- The edge set of any fundamental tree-cycle is a circuit of `G.graphicMatroid`. -/
theorem isCircuit_graphicMatroid_treeCycleOfEdge [Finite V] (hTG : T ≤ G) (hT : T.IsTree)
    {e' : Sym2 V} (he' : e' ∈ (G.coTree T).edgeSet) :
    G.graphicMatroid.IsCircuit ((treeCycleOfEdge hTG hT he').edges : Set (Sym2 V)) := by
  let C : Set (Sym2 V) := ((treeCycleOfEdge hTG hT he').edges : Set (Sym2 V))
  change G.graphicMatroid.IsCircuit C
  have hCG : C ⊆ G.edgeSet := fun _ hf ↦ (treeCycleOfEdge hTG hT he').edges_subset_edgeSet hf
  have hadj_co : (G.coTree T).Adj e'.out.1 e'.out.2 :=
    (G.coTree T).mem_edgeSet.mp (e'.mk_fst_out_snd_out.symm ▸ he')
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨(Matroid.not_indep_iff hCG).mp fun hind ↦ ?_, fun g hgC ↦ ?_⟩
  · let cyc := fundamentalCycle hTG hT hadj_co
    have hcyc : cyc.IsCycle := fundamentalCycle_isCycle hTG hT hadj_co
    have hinC : ∀ f ∈ cyc.edges, f ∈ (fromEdgeSet C).edgeSet := fun f hf ↦ by
      rw [edgeSet_fromEdgeSet]
      exact ⟨Finset.mem_coe.mpr ((SimpleCycle.mem_edges_ofWalk_iff cyc hcyc f).mpr hf),
        G.not_isDiag_of_mem_edgeSet (cyc.edges_subset_edgeSet hf)⟩
    exact (G.graphicMatroid_indep_iff.mp hind).2 (cyc.transfer _ hinC) (hcyc.transfer hinC)
  · rw [G.graphicMatroid_indep_iff]; refine ⟨Set.sdiff_subset.trans hCG, ?_⟩
    rcases (mem_edges_treeCycleOfEdge_iff hTG hT he').mp hgC with rfl | hg_path
    · refine hT.isAcyclic.anti ?_; rw [← fromEdgeSet_edgeSet (G := T)]
      exact fromEdgeSet_mono fun f ⟨hfC, hfg⟩ ↦ (hT.uniquePath _ _).edges_subset_edgeSet <|
        ((mem_edges_treeCycleOfEdge_iff hTG hT he').mp hfC).resolve_left hfg
    · have hp_in : ∀ f ∈ (hT.uniquePath e'.out.1 e'.out.2).edges,
          f ∈ (fromEdgeSet T.edgeSet).edgeSet := fun f hf ↦ by
        rw [fromEdgeSet_edgeSet]; exact (hT.uniquePath _ _).edges_subset_edgeSet hf
      have htree : (fromEdgeSet (insert s(e'.out.1, e'.out.2) (T.edgeSet \ {g}))).IsTree :=
        IsTree.fromEdgeSet_insert_sdiff_singleton
          (Set.disjoint_left.mpr fun _ h ↦ T.not_isDiag_of_mem_edgeSet h)
          (by rwa [fromEdgeSet_edgeSet]) hadj_co.1.ne
          (by rw [Sym2.mk_fst_out_snd_out]; exact (mem_coTree_edgeSet_iff.mp he').2)
          ((hT.uniquePath_isPath _ _).transfer hp_in) (by rwa [Walk.edges_transfer _ hp_in])
      refine htree.isAcyclic.anti (fromEdgeSet_mono fun f ⟨hfC, hfg⟩ ↦ ?_)
      rcases (mem_edges_treeCycleOfEdge_iff hTG hT he').mp hfC with rfl | hf_path
      exacts [.inl (Sym2.mk_fst_out_snd_out f).symm,
        .inr ⟨(hT.uniquePath _ _).edges_subset_edgeSet hf_path, hfg⟩]

section FundamentalBondAPI
variable [Fintype V]

/-- Every tree edge `e ∈ T.edgeSet` belongs to `fundamentalBond G T e`. -/
theorem self_mem_fundamentalBond (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : e ∈ fundamentalBond G T e :=
  ⟨edgeSet_mono hTG he, (hT.mem_and_crosses_edgeSide_iff_eq
    (T.mem_edgeSet.mp (by rwa [Sym2.mk_fst_out_snd_out])) he).mpr
    (Sym2.mk_fst_out_snd_out e).symm⟩

/-- A fundamental bond `fundamentalBond G T e` (`e ∈ T.edgeSet`) meets `T.edgeSet` in `{e}`. -/
theorem fundamentalBond_inter_edgeSet (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : fundamentalBond G T e ∩ T.edgeSet = {e} := by
  have hadj : T.Adj e.out.1 e.out.2 := T.mem_edgeSet.mp (by rwa [Sym2.mk_fst_out_snd_out])
  ext f; simp only [Set.mem_inter_iff, mem_fundamentalBond_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨⟨_, hcr⟩, hfT⟩ ↦
    ((hT.mem_and_crosses_edgeSide_iff_eq hadj hfT).mp hcr).trans (Sym2.mk_fst_out_snd_out e),
    by rintro rfl; exact ⟨self_mem_fundamentalBond hTG hT he, he⟩⟩

/-- The fundamental bond map `fundamentalBond G T` is injective on `T.edgeSet`. -/
theorem injOn_fundamentalBond (hTG : T ≤ G) (hT : T.IsTree) :
    Set.InjOn (fundamentalBond G T) T.edgeSet :=
  fun _ he₁ _ he₂ hEq ↦ Set.singleton_eq_singleton_iff.mp <| by
    simpa only [fundamentalBond_inter_edgeSet hTG hT he₁,
      fundamentalBond_inter_edgeSet hTG hT he₂] using congrArg (· ∩ T.edgeSet) hEq

/-- The dendroid basis `fundamentalBond G T '' T.edgeSet` has cardinality `|V| - 1`. -/
theorem ncard_image_fundamentalBond (hTG : T ≤ G) (hT : T.IsTree) :
    (fundamentalBond G T '' T.edgeSet).ncard = Fintype.card V - 1 := by
  rw [(injOn_fundamentalBond hTG hT).ncard_image]
  have h := hT.ncard_edgeSet_add_one; rw [Nat.card_eq_fintype_card] at h; omega

/-- Cut–cycle duality for fundamental bonds and fundamental tree-cycles. -/
theorem mem_fundamentalBond_sdiff_singleton_iff (hTG : T ≤ G) (hT : T.IsTree) {e e' : Sym2 V}
    (he : e ∈ T.edgeSet) (he' : e' ∈ (G.coTree T).edgeSet) :
    e' ∈ fundamentalBond G T e \ {e} ↔ e ∈ (treeCycleOfEdge hTG hT he').edges := by
  have he'G := mem_coTree_edgeSet_iff.mp he'; have hne : e' ≠ e := fun hEq ↦ he'G.2 (hEq ▸ he)
  have hadj : T.Adj e.out.1 e.out.2 := T.mem_edgeSet.mp (by rwa [Sym2.mk_fst_out_snd_out])
  rw [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left hne, mem_fundamentalBond_iff,
    and_iff_right he'G.1, mem_edges_treeCycleOfEdge_iff, or_iff_right hne.symm]
  have hcr := hT.mem_edges_iff_crosses_edgeSide hadj (hT.uniquePath_isPath e'.out.1 e'.out.2)
  rw [Sym2.mk_fst_out_snd_out e, Sym2.mk_fst_out_snd_out e'] at hcr; exact hcr.symm

/-- Distinct fundamental tree-cycles intersect iff both chords lie in a common fundamental
bond. -/
theorem nonempty_inter_edges_treeCycleOfEdge_iff_exists_fundamentalBond (hTG : T ≤ G)
    (hT : T.IsTree) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (G.coTree T).edgeSet) (he₂ : e₂ ∈ (G.coTree T).edgeSet) (hne : e₁ ≠ e₂) :
    (((treeCycleOfEdge hTG hT he₁).edges : Set (Sym2 V)) ∩
        (treeCycleOfEdge hTG hT he₂).edges).Nonempty ↔
      ∃ e ∈ T.edgeSet,
        e₁ ∈ fundamentalBond G T e \ {e} ∧ e₂ ∈ fundamentalBond G T e \ {e} := by
  rw [← exists_mem_edges_and_mem_tree_iff_set_inter_nonempty hTG hT
    (by rw [sdiff_edgeSet_treeCycleOfEdge, Set.ncard_singleton])
    (by rw [sdiff_edgeSet_treeCycleOfEdge, Set.ncard_singleton])
    (mt (treeCycleOfEdge_inj hTG hT he₁ he₂).mp hne)]
  exact ⟨fun ⟨e, h1, h2, heT⟩ ↦ ⟨e, heT,
      (mem_fundamentalBond_sdiff_singleton_iff hTG hT heT he₁).mpr h1,
      (mem_fundamentalBond_sdiff_singleton_iff hTG hT heT he₂).mpr h2⟩,
    fun ⟨e, heT, h1, h2⟩ ↦ ⟨e,
      (mem_fundamentalBond_sdiff_singleton_iff hTG hT heT he₁).mp h1,
      (mem_fundamentalBond_sdiff_singleton_iff hTG hT heT he₂).mp h2, heT⟩⟩

/-- `fundamentalBond G T e` agrees with `G.graphicMatroid.fundCocircuit e T.edgeSet`. -/
theorem fundamentalBond_eq_fundCocircuit (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) :
    fundamentalBond G T e = G.graphicMatroid.fundCocircuit e T.edgeSet := by
  have hB : G.graphicMatroid.IsBase T.edgeSet := (hT.connected.mono hTG)
    |>.graphicMatroid_isBase_iff_isSpanningTree.mpr (isSpanningTree_edgeSet_iff.mpr ⟨hTG, hT⟩)
  have hK := Matroid.fundCocircuit_isCocircuit he hB; ext f; by_cases hfG : f ∈ G.edgeSet
  · by_cases hfT : f ∈ T.edgeSet
    · have h1 : f ∈ fundamentalBond G T e ↔ f = e := by
        simpa [hfT] using Set.ext_iff.mp (fundamentalBond_inter_edgeSet hTG hT he) f
      have h2 : f ∈ G.graphicMatroid.fundCocircuit e T.edgeSet ↔ f = e := by
        simpa [hfT] using Set.ext_iff.mp (G.graphicMatroid.fundCocircuit_inter_eq he) f
      exact h1.trans h2.symm
    · have hf_co : f ∈ (G.coTree T).edgeSet := mem_coTree_edgeSet_iff.mpr ⟨hfG, hfT⟩
      have hne : f ≠ e := fun hEq ↦ hfT (hEq ▸ he)
      have hfc_eq : ((treeCycleOfEdge hTG hT hf_co).edges : Set (Sym2 V)) =
          G.graphicMatroid.fundCircuit f T.edgeSet :=
        (isCircuit_graphicMatroid_treeCycleOfEdge hTG hT hf_co).eq_fundCircuit_of_subset
          hB.indep fun g hg ↦ ((mem_edges_treeCycleOfEdge_iff hTG hT hf_co).mp hg).imp id
            fun h ↦ (hT.uniquePath _ _).edges_subset_edgeSet h
      rw [show (f ∈ fundamentalBond G T e) ↔ f ∈ fundamentalBond G T e \ {e} from
        ⟨fun h ↦ ⟨h, hne⟩, And.left⟩, mem_fundamentalBond_sdiff_singleton_iff hTG hT he hf_co,
        ← Finset.mem_coe, hfc_eq, ← hB.mem_fundCocircuit_iff_mem_fundCircuit]
  · exact iff_of_false (fun h ↦ hfG h.1) (fun h ↦ hfG (hK.subset_ground h))

/-- Every fundamental bond `fundamentalBond G T e` (`e ∈ T.edgeSet`) is a circuit of
`(G.graphicMatroid)✶`. -/
theorem isCircuit_dual_fundamentalBond (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : (G.graphicMatroid)✶.IsCircuit (fundamentalBond G T e) := by
  rw [fundamentalBond_eq_fundCocircuit hTG hT he]
  exact Matroid.fundCocircuit_isCocircuit he <| (hT.connected.mono hTG)
    |>.graphicMatroid_isBase_iff_isSpanningTree.mpr (isSpanningTree_edgeSet_iff.mpr ⟨hTG, hT⟩)

/-- Every fundamental bond `fundamentalBond G T e` (`e ∈ T.edgeSet`) is a graph bond of `G`. -/
theorem isGraphBond_fundamentalBond (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : IsGraphBond G (fundamentalBond G T e) :=
  (isCircuit_dual_graphicMatroid_iff_isGraphBond (hT.connected.mono hTG)).mp
    (isCircuit_dual_fundamentalBond hTG hT he)

/-- Unordered distinct chord pairs `{e₁, e₂}` co-occurring in `fundamentalBond G T e \ {e}`
for some `e ∈ T.edgeSet`. -/
def dendroidBasisPairs (G T : SimpleGraph V) : Set (Sym2 (Sym2 V)) :=
  {p | ∃ e ∈ T.edgeSet, ∃ e₁ ∈ fundamentalBond G T e \ {e},
    ∃ e₂ ∈ fundamentalBond G T e \ {e}, e₁ ≠ e₂ ∧ p = s(e₁, e₂)}
theorem dendroidBasisPairs_def (G T : SimpleGraph V) :
    dendroidBasisPairs G T =
      {p | ∃ e ∈ T.edgeSet, ∃ e₁ ∈ fundamentalBond G T e \ {e},
        ∃ e₂ ∈ fundamentalBond G T e \ {e}, e₁ ≠ e₂ ∧ p = s(e₁, e₂)} := rfl
theorem mem_dendroidBasisPairs_iff {p : Sym2 (Sym2 V)} :
    p ∈ dendroidBasisPairs G T ↔
      ∃ e ∈ T.edgeSet, ∃ e₁ ∈ fundamentalBond G T e \ {e},
        ∃ e₂ ∈ fundamentalBond G T e \ {e}, e₁ ≠ e₂ ∧ p = s(e₁, e₂) := Iff.rfl

/-- Dendroid-basis pair counting formulation of `treeIntersectionNumber`. -/
theorem treeIntersectionNumber_eq_ncard_dendroidBasisPairs (hTG : T ≤ G) (hT : T.IsTree) :
    treeIntersectionNumber G T = (dendroidBasisPairs G T).ncard := by
  classical
  let H := (cycleIntersectionGraph G).induce (treeCycles G T : Set (SimpleCycle G))
  let ev := (treeCycleEquivCoTreeEdge hTG hT).symm
  let f : treeCycles G T → Sym2 V := fun c ↦ (ev c).1
  have hf_inj : Function.Injective f := fun c₁ c₂ h ↦ ev.injective (Subtype.ext h)
  have hmap_inj : Function.Injective (Sym2.map f) := Sym2.map.injective hf_inj
  have himg : Sym2.map f '' H.edgeSet = dendroidBasisPairs G T := by
    ext p; refine ⟨?_, ?_⟩
    · rintro ⟨q, hq, rfl⟩
      induction q using Sym2.ind with | _ c₁ c₂ =>
        rw [mem_edgeSet, induce_adj, cycleIntersectionGraph_adj] at hq
        have hne : f c₁ ≠ f c₂ := fun hEq ↦ hq.1 (congrArg Subtype.val (hf_inj hEq))
        have hce : ∀ c : treeCycles G T, c.1 = treeCycleOfEdge hTG hT (ev c).2 := fun c ↦
          (congrArg Subtype.val ((treeCycleEquivCoTreeEdge hTG hT).apply_symm_apply c)).symm
        have hinter : (((treeCycleOfEdge hTG hT (ev c₁).2).edges : Set (Sym2 V)) ∩
            (treeCycleOfEdge hTG hT (ev c₂).2).edges).Nonempty := by
          simpa only [← hce c₁, ← hce c₂] using hq.2
        obtain ⟨e, heT, he₁, he₂⟩ :=
          (nonempty_inter_edges_treeCycleOfEdge_iff_exists_fundamentalBond hTG hT
            (ev c₁).2 (ev c₂).2 hne).mp hinter
        exact ⟨e, heT, f c₁, he₁, f c₂, he₂, hne, rfl⟩
    · rintro ⟨e, heT, e₁, he₁, e₂, he₂, hne, rfl⟩
      have hco : ∀ {g}, g ∈ fundamentalBond G T e \ {e} → g ∈ (G.coTree T).edgeSet := fun hg ↦
        mem_coTree_edgeSet_iff.mpr ⟨hg.1.1, fun hTg ↦ hg.2 <| Set.mem_singleton_iff.mp <|
          (fundamentalBond_inter_edgeSet hTG hT heT) ▸ ⟨hg.1, hTg⟩⟩
      let c₁ : treeCycles G T := treeCycleEquivCoTreeEdge hTG hT ⟨e₁, hco he₁⟩
      let c₂ : treeCycles G T := treeCycleEquivCoTreeEdge hTG hT ⟨e₂, hco he₂⟩
      refine ⟨s(c₁, c₂), ?_, ?_⟩
      · rw [mem_edgeSet, induce_adj, cycleIntersectionGraph_adj]
        exact ⟨mt (treeCycleOfEdge_inj hTG hT (hco he₁) (hco he₂)).mp hne,
          (nonempty_inter_edges_treeCycleOfEdge_iff_exists_fundamentalBond hTG hT
            (hco he₁) (hco he₂) hne).mpr ⟨e, heT, he₁, he₂⟩⟩
      · have hfc : ∀ {g} (hg : g ∈ (G.coTree T).edgeSet),
            f (treeCycleEquivCoTreeEdge hTG hT ⟨g, hg⟩) = g := fun {g} hg ↦
          congrArg Subtype.val ((treeCycleEquivCoTreeEdge hTG hT).symm_apply_apply ⟨g, hg⟩)
        rw [Sym2.map_mk, hfc (hco he₁), hfc (hco he₂)]
  rw [treeIntersectionNumber_eq_card_induce_cycleIntersectionGraph hTG hT, ← himg,
    hmap_inj.injOn.ncard_image, Nat.card_coe_set_eq]

/-- Dendroid-basis characterization of MSTCI-optimal spanning trees. -/
theorem isMSTCISolution_iff_ncard_dendroidBasisPairs :
    IsMSTCISolution G T ↔
      T ≤ G ∧ T.IsTree ∧ ∀ T' : SimpleGraph V, T' ≤ G → T'.IsTree →
        (dendroidBasisPairs G T).ncard ≤ (dendroidBasisPairs G T').ncard := by
  rw [isMSTCISolution_iff]
  exact and_congr_right fun hTG ↦ and_congr_right fun hT ↦ forall_congr' fun T' ↦
    imp_congr_right fun hT'G ↦ imp_congr_right fun hT' ↦ by
      rw [treeIntersectionNumber_eq_ncard_dendroidBasisPairs hTG hT,
        treeIntersectionNumber_eq_ncard_dendroidBasisPairs hT'G hT']

end FundamentalBondAPI
end BondMatroidFormulation

/-! ### 3. Homology and Binary Cycle Space Bases (Section 1.3) -/

section HomologyBasis

private def coTreeToEdgeFinset {V : Type*} [Fintype V] {G T : SimpleGraph V}
    [DecidableRel G.Adj] (e : (G.coTree T).edgeSet) : G.edgeFinset :=
  ⟨e.1, G.mem_edgeFinset.mpr (mem_coTree_edgeSet_iff.mp e.2).1⟩

private lemma sum_edgeFinset_eq_of_coTree_zero {V M : Type*} [Fintype V]
    [AddCommMonoid M] {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (w : Sym2 V → M → M) (hw0 : ∀ e, w e 0 = 0) {h : G.edgeFinset → M}
    (hco : ∀ f : (G.coTree T).edgeSet, h (coTreeToEdgeFinset f) = 0) :
    (∑ e : T.edgeFinset, w e.1 (h ⟨e.1, edgeFinset_subset_edgeFinset.mpr hTG e.2⟩)) =
      ∑ e : G.edgeFinset, w e.1 (h e) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun e : G.edgeFinset ↦ e.1 ∈ T.edgeFinset)]
  have hz : (∑ e ∈ Finset.univ.filter (fun e : G.edgeFinset ↦ e.1 ∉ T.edgeFinset),
      w e.1 (h e)) = 0 := Finset.sum_eq_zero fun e he ↦ by
    have he_co : e.1 ∈ (G.coTree T).edgeSet := mem_coTree_edgeSet_iff.mpr
      ⟨G.mem_edgeFinset.mp e.2, mt T.mem_edgeFinset.mpr (Finset.mem_filter.mp he).2⟩
    have h0 : h e = 0 := hco ⟨e.1, he_co⟩
    rw [h0, hw0]
  rw [hz, add_zero]
  exact Finset.sum_bij
    (fun (e : T.edgeFinset) _ ↦ ⟨e.1, edgeFinset_subset_edgeFinset.mpr hTG e.2⟩)
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
    (fun _ _ _ _ hEq ↦ Subtype.ext (congrArg (Subtype.val : G.edgeFinset → Sym2 V) hEq))
    (fun e he ↦ ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

section FlowBasis
variable {V : Type*} [Fintype V] [LinearOrder V] {G T : SimpleGraph V} [DecidableRel G.Adj]

private lemma eq_zero_of_mem_flowSpace_of_forall_coTree_zero {F : SimpleGraph V} (hFG : F ≤ G)
    (hFA : F.IsAcyclic) {h : G.edgeFinset → ℤ} (hh : h ∈ G.flowSpace)
    (hco : ∀ f : (G.coTree F).edgeSet, h (coTreeToEdgeFinset f) = 0) : h = 0 := by
  classical
  let hF_vec : F.edgeFinset → ℤ := fun e ↦ h ⟨e.1, edgeFinset_subset_edgeFinset.mpr hFG e.2⟩
  have hhF_flow : hF_vec ∈ F.flowSpace :=
    (F.mem_flowSpace_iff_forall_sum_eq_zero hF_vec).mpr fun v ↦ by
      dsimp only [hF_vec]
      rw [sum_edgeFinset_eq_of_coTree_zero hFG (fun e x ↦ vertexIncidenceSign v e * x)
        (fun _ ↦ mul_zero _) hco]
      exact (G.mem_flowSpace_iff_forall_sum_eq_zero h).mp hh v
  rw [flowSpace_eq_bot_of_isAcyclic hFA, Submodule.mem_bot] at hhF_flow
  ext ⟨e, heG⟩; by_cases heF : e ∈ F.edgeFinset
  · exact congrFun hhF_flow ⟨e, heF⟩
  · exact hco ⟨e, mem_coTree_edgeSet_iff.mpr
      ⟨G.mem_edgeFinset.mp heG, mt F.mem_edgeFinset.mpr heF⟩⟩

private lemma toFlow_family_coTree_of_ne {F : SimpleGraph V}
    (γ : (G.coTree F).edgeSet → SimpleCycle G)
    (htree : ∀ e f, f ∈ (γ e).edges → f ≠ e.1 → f ∈ F.edgeSet)
    {e f : (G.coTree F).edgeSet} (hne : e ≠ f) :
    (γ e).toFlow (coTreeToEdgeFinset f) = 0 := by
  rw [SimpleCycle.toFlow_eq_zero_iff, coTreeToEdgeFinset]
  intro hm
  exact (mem_coTree_edgeSet_iff.mp f.2).2 (htree e f.1 hm fun hEq ↦ hne (Subtype.ext hEq.symm))

private lemma toFlow_family_coTree_mul_self {F : SimpleGraph V}
    (γ : (G.coTree F).edgeSet → SimpleCycle G) (hself : ∀ e, e.1 ∈ (γ e).edges)
    (e : (G.coTree F).edgeSet) :
    (γ e).toFlow (coTreeToEdgeFinset e) * (γ e).toFlow (coTreeToEdgeFinset e) = 1 := by
  rw [SimpleCycle.toFlow_mul_self, coTreeToEdgeFinset, ite_eq_left_iff]
  exact fun hn ↦ (hn (hself e)).elim

private lemma linearIndependent_flowCycleFamily {F : SimpleGraph V}
    (γ : (G.coTree F).edgeSet → SimpleCycle G) (hself : ∀ e, e.1 ∈ (γ e).edges)
    (htree : ∀ e f, f ∈ (γ e).edges → f ≠ e.1 → f ∈ F.edgeSet) :
    LinearIndependent ℤ (fun e : (G.coTree F).edgeSet ↦
      (⟨(γ e).toFlow, (γ e).toFlow_mem_flowSpace⟩ : G.flowSpace)) := by
  rw [linearIndependent_iff']; intro s g hsum f hf
  have heval := congrFun (congrArg G.flowSpace.subtype hsum) (coTreeToEdgeFinset f)
  simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at heval
  rw [Finset.sum_eq_single f
    (fun e _ hne ↦ by rw [toFlow_family_coTree_of_ne γ htree hne, mul_zero])
    (fun hnot ↦ (hnot hf).elim)] at heval
  have hmul : g f * (γ f).toFlow (coTreeToEdgeFinset f) *
      (γ f).toFlow (coTreeToEdgeFinset f) = 0 * (γ f).toFlow (coTreeToEdgeFinset f) :=
    congrArg (· * (γ f).toFlow (coTreeToEdgeFinset f)) heval
  rwa [mul_assoc, toFlow_family_coTree_mul_self γ hself f, mul_one, zero_mul] at hmul

private lemma top_le_span_flowCycleFamily {F : SimpleGraph V} (hFG : F ≤ G) (hFA : F.IsAcyclic)
    (γ : (G.coTree F).edgeSet → SimpleCycle G) (hself : ∀ e, e.1 ∈ (γ e).edges)
    (htree : ∀ e f, f ∈ (γ e).edges → f ≠ e.1 → f ∈ F.edgeSet) :
    ⊤ ≤ Submodule.span ℤ (Set.range fun e : (G.coTree F).edgeSet ↦
      (⟨(γ e).toFlow, (γ e).toFlow_mem_flowSpace⟩ : G.flowSpace)) := by
  classical
  let φ : (G.coTree F).edgeSet → G.flowSpace := fun e ↦ ⟨(γ e).toFlow, (γ e).toFlow_mem_flowSpace⟩
  let _ : Fintype (G.coTree F).edgeSet := Fintype.ofFinite (G.coTree F).edgeSet; rintro x -
  let y : G.flowSpace := ∑ e : (G.coTree F).edgeSet,
    (x.1 (coTreeToEdgeFinset e) * (γ e).toFlow (coTreeToEdgeFinset e)) • φ e
  have hy_mem : y ∈ Submodule.span ℤ (Set.range φ) :=
    Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  have hdiff : (x - y).1 = 0 :=
    eq_zero_of_mem_flowSpace_of_forall_coTree_zero hFG hFA (x - y).2 fun f ↦ by
      change (G.flowSpace.subtype (x - y)) (coTreeToEdgeFinset f) = 0
      simp only [y, map_sub, map_sum, map_smul, Submodule.coe_subtype, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, φ]
      rw [Finset.sum_eq_single f
        (fun e _ hne ↦ by rw [toFlow_family_coTree_of_ne γ htree hne, mul_zero])
        (fun hnot ↦ (hnot (Finset.mem_univ f)).elim),
        mul_assoc, toFlow_family_coTree_mul_self γ hself f, mul_one, sub_self]
  exact Subtype.ext (sub_eq_zero.mp hdiff) ▸ hy_mem

variable (hTG : T ≤ G) (hT : T.IsTree)

/-- The integral flow 1-chain in `G.flowSpace` associated to a co-tree chord `e`. -/
noncomputable def fundamentalFlowChain (e : (G.coTree T).edgeSet) : G.flowSpace :=
  ⟨(treeCycleOfEdge hTG hT e.2).toFlow, (treeCycleOfEdge hTG hT e.2).toFlow_mem_flowSpace⟩

/-- Definitional unfolding of `fundamentalFlowChain`. -/
theorem fundamentalFlowChain_def (e : (G.coTree T).edgeSet) :
    fundamentalFlowChain hTG hT e = ⟨(treeCycleOfEdge hTG hT e.2).toFlow,
      (treeCycleOfEdge hTG hT e.2).toFlow_mem_flowSpace⟩ := rfl

@[simp, grind =]
theorem coe_fundamentalFlowChain (e : (G.coTree T).edgeSet) :
    (fundamentalFlowChain hTG hT e : G.edgeFinset → ℤ) =
      (treeCycleOfEdge hTG hT e.2).toFlow := rfl

/-- The fundamental flow chains of a spanning tree `T ≤ G` are `ℤ`-linearly independent. -/
theorem linearIndependent_fundamentalFlowChain :
    LinearIndependent ℤ (fundamentalFlowChain hTG hT) :=
  linearIndependent_flowCycleFamily (fun e ↦ treeCycleOfEdge hTG hT e.2)
    (fun e ↦ (mem_edges_treeCycleOfEdge_iff hTG hT e.2).mpr (.inl rfl))
    fun e _ hm hne ↦ (hT.uniquePath _ _).edges_subset_edgeSet
      (((mem_edges_treeCycleOfEdge_iff hTG hT e.2).mp hm).resolve_left hne)

/-- The `ℤ`-span of the fundamental flow chains covers `G.flowSpace`. -/
theorem top_le_span_fundamentalFlowChain :
    ⊤ ≤ Submodule.span ℤ (Set.range (fundamentalFlowChain hTG hT)) :=
  top_le_span_flowCycleFamily hTG hT.isAcyclic (fun e ↦ treeCycleOfEdge hTG hT e.2)
    (fun e ↦ (mem_edges_treeCycleOfEdge_iff hTG hT e.2).mpr (.inl rfl))
    fun e _ hm hne ↦ (hT.uniquePath _ _).edges_subset_edgeSet
      (((mem_edges_treeCycleOfEdge_iff hTG hT e.2).mp hm).resolve_left hne)

/-- The `ℤ`-basis of `G.flowSpace` indexed by the co-tree chords of `T ≤ G`. -/
noncomputable def fundamentalFlowBasis : Module.Basis (G.coTree T).edgeSet ℤ G.flowSpace :=
  Module.Basis.mk (linearIndependent_fundamentalFlowChain hTG hT)
    (top_le_span_fundamentalFlowChain hTG hT)

@[simp, grind =] theorem fundamentalFlowBasis_apply (e : (G.coTree T).edgeSet) :
    fundamentalFlowBasis hTG hT e = fundamentalFlowChain hTG hT e :=
  Module.Basis.mk_apply (linearIndependent_fundamentalFlowChain hTG hT)
    (top_le_span_fundamentalFlowChain hTG hT) e

@[simp] theorem span_fundamentalFlowChain_eq_top :
    Submodule.span ℤ (Set.range (fundamentalFlowChain hTG hT)) = ⊤ :=
  top_unique (top_le_span_fundamentalFlowChain hTG hT)

/-- In `G.edgeFinset → ℤ`, the `ℤ`-span of the fundamental cycle flows equals `G.flowSpace`. -/
theorem span_toFlow_treeCycleOfEdge_eq_flowSpace :
    Submodule.span ℤ (Set.range fun e : (G.coTree T).edgeSet ↦
      (treeCycleOfEdge hTG hT e.2).toFlow) = G.flowSpace := by
  have himg : (Set.range fun e : (G.coTree T).edgeSet ↦ (treeCycleOfEdge hTG hT e.2).toFlow) =
      G.flowSpace.subtype '' Set.range (fundamentalFlowChain hTG hT) := by
    ext f; exact ⟨by rintro ⟨e, rfl⟩; exact ⟨fundamentalFlowChain hTG hT e, ⟨e, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨e, rfl⟩, rfl⟩; exact ⟨e, rfl⟩⟩
  rw [himg, ← Submodule.map_span, span_fundamentalFlowChain_eq_top, Submodule.map_top,
    Submodule.range_subtype]

end FlowBasis

section GeneralFlowRank
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- For a finite simple graph `G` with `c = Nat.card G.ConnectedComponent` connected components,
the `ℤ`-rank of the integral flow space `G.flowSpace = LinearMap.ker G.signedBoundary` satisfies
`rank(G.flowSpace) + |V| = |E(G)| + c`. -/
theorem finrank_flowSpace_add_card_verts (G : SimpleGraph V) [DecidableRel G.Adj] :
    Module.finrank ℤ G.flowSpace + Fintype.card V =
      G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  classical
  obtain ⟨B, hB⟩ := G.graphicMatroid.exists_isBase
  let F : SimpleGraph V := fromEdgeSet B
  obtain ⟨hBG, hFA, hreach⟩ := G.graphicMatroid_isBase_iff.mp hB
  have hFG : F ≤ G := G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hBG)
  have hFedge : F.edgeSet = B := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr
      (Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hBG he))]
  have hBfin : B.Finite := Set.toFinite B
  let B_fin : Finset (Sym2 V) := hBfin.toFinset
  have hB_coe : (B_fin : Set (Sym2 V)) = B := hBfin.coe_toFinset
  have hF_card : F.edgeFinset.card = B_fin.card := by
    have heq : F.edgeFinset = B_fin := by
      ext e; rw [mem_edgeFinset, hFedge, ← hB_coe, Finset.mem_coe]
    exact congrArg Finset.card heq
  have hcomp := card_add_card_connectedComponent_of_graphicMatroid_isBase
    (hB_coe.symm ▸ hB : G.graphicMatroid.IsBase (B_fin : Set (Sym2 V)))
  rw [Nat.card_eq_fintype_card (α := V), ← hF_card] at hcomp
  let pathOfChord (e : (G.coTree F).edgeSet) :
      {p : F.Walk e.1.out.1 e.1.out.2 // p.IsPath} :=
    let he : (G.coTree F).Adj e.1.out.1 e.1.out.2 :=
      (G.coTree F).mem_edgeSet.mp (e.1.mk_fst_out_snd_out.symm ▸ e.2)
    let p := (hreach ▸ he.1.reachable : F.Reachable e.1.out.1 e.1.out.2).some.toPath
    ⟨p.1, p.2⟩
  let γ (e : (G.coTree F).edgeSet) : SimpleCycle G :=
    let he : (G.coTree F).Adj e.1.out.1 e.1.out.2 :=
      (G.coTree F).mem_edgeSet.mp (e.1.mk_fst_out_snd_out.symm ▸ e.2)
    let p := pathOfChord e
    let c : G.Walk e.1.out.2 e.1.out.2 := Walk.cons he.1.symm (p.1.mapLe hFG)
    have hc : c.IsCycle := (Walk.cons_isCycle_iff _ he.1.symm).mpr ⟨p.2.mapLe hFG, fun hm ↦ by
      rw [Walk.edges_mapLe_eq_edges] at hm
      exact he.2 (F.mem_edgeSet.mp (p.1.edges_subset_edgeSet hm)).symm⟩
    SimpleCycle.ofWalk c hc
  have hself : ∀ e, e.1 ∈ (γ e).edges := fun e ↦ by
    change e.1 ∈ (Walk.cons _ _).edges
    rw [Walk.edges_cons, List.mem_cons]
    exact .inl (e.1.mk_fst_out_snd_out.symm.trans Sym2.eq_swap)
  have htree : ∀ e f, f ∈ (γ e).edges → f ≠ e.1 → f ∈ F.edgeSet := fun e f hm hne ↦ by
    change f ∈ (Walk.cons _ _).edges at hm
    rw [Walk.edges_cons, List.mem_cons] at hm
    rcases hm with rfl | hm'
    · exact absurd (Sym2.eq_swap.trans e.1.mk_fst_out_snd_out) hne
    · rw [Walk.edges_mapLe_eq_edges] at hm'
      exact (pathOfChord e).1.edges_subset_edgeSet hm'
  let b : Module.Basis (G.coTree F).edgeSet ℤ G.flowSpace :=
    Module.Basis.mk (linearIndependent_flowCycleFamily γ hself htree)
      (top_le_span_flowCycleFamily hFG hFA γ hself htree)
  let _ : Fintype (G.coTree F).edgeSet := Fintype.ofFinite (G.coTree F).edgeSet
  have hrank : Module.finrank ℤ G.flowSpace = Fintype.card (G.coTree F).edgeSet :=
    Module.finrank_eq_card_basis b
  have hco : Fintype.card (G.coTree F).edgeSet = (G.coTree F).edgeFinset.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset]
  have hsum := card_edgeFinset_add_card_edgeFinset_coTree hFG
  omega

/-- For a finite connected simple graph `G`, the `ℤ`-rank of the integral flow space
`G.flowSpace = LinearMap.ker G.signedBoundary` satisfies
`rank(G.flowSpace) + |V| = |E(G)| + 1`. -/
theorem finrank_flowSpace_of_connected {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) :
    Module.finrank ℤ G.flowSpace + Fintype.card V = G.edgeFinset.card + 1 := by
  have hc : Nat.card G.ConnectedComponent = 1 := by
    let _ : Unique G.ConnectedComponent := ⟨⟨G.connectedComponentMk hG.nonempty.some⟩, fun c ↦ by
      obtain ⟨v, rfl⟩ := c.exists_rep; exact ConnectedComponent.eq.mpr (hG _ _)⟩
    exact Nat.card_unique
  have h := finrank_flowSpace_add_card_verts G
  rw [hc] at h
  exact h

end GeneralFlowRank

section CycleSpaceBasis
variable {V : Type*} [Fintype V] [DecidableEq V] {G T : SimpleGraph V} [DecidableRel G.Adj]

private lemma eq_zero_of_mem_cycleSpace_of_forall_coTree_zero (hTG : T ≤ G) (hT : T.IsTree)
    {h : G.edgeFinset → ZMod 2} (hh : h ∈ G.cycleSpace)
    (hco : ∀ f : (G.coTree T).edgeSet, h (coTreeToEdgeFinset f) = 0) : h = 0 := by
  classical
  let hT_vec : T.edgeFinset → ZMod 2 := fun e ↦ h ⟨e.1, edgeFinset_subset_edgeFinset.mpr hTG e.2⟩
  have hhT_cyc : hT_vec ∈ T.cycleSpace := by
    rw [mem_cycleSpace_iff_modTwoBoundary]; ext v; rw [Pi.zero_apply, modTwoBoundary_apply]
    dsimp only [hT_vec]
    rw [sum_edgeFinset_eq_of_coTree_zero hTG (fun e (x : ZMod 2) ↦ if v ∈ e then x else 0)
      (fun _ ↦ ite_self _) hco, ← modTwoBoundary_apply]
    exact congrFun ((mem_cycleSpace_iff_modTwoBoundary h).mp hh) v
  have hsub : Subsingleton T.cycleSpace := Fintype.card_le_one_iff_subsingleton.mp
    (by rw [card_cycleSpace, hT.cyclomaticNumber_eq_zero, pow_zero])
  have hhT_zero : (⟨hT_vec, hhT_cyc⟩ : T.cycleSpace) = 0 := hsub.elim _ _
  ext ⟨e, heG⟩; by_cases heT : e ∈ T.edgeFinset
  · exact congrFun (congrArg Subtype.val hhT_zero) ⟨e, heT⟩
  · exact hco ⟨e, mem_coTree_edgeSet_iff.mpr
      ⟨G.mem_edgeFinset.mp heG, mt T.mem_edgeFinset.mpr heT⟩⟩

variable (hTG : T ≤ G) (hT : T.IsTree)

private lemma toCycleSpace_coTreeToEdgeFinset (e f : (G.coTree T).edgeSet) :
    ((treeCycleOfEdge hTG hT e.2).toCycleSpace : G.edgeFinset → ZMod 2) (coTreeToEdgeFinset f) =
      if e = f then 1 else 0 := by
  by_cases hef : e = f
  · subst hef; rw [SimpleCycle.toCycleSpace_apply]
    have hm : (coTreeToEdgeFinset e : Sym2 V) ∈ (treeCycleOfEdge hTG hT e.2).edges :=
      (mem_edges_treeCycleOfEdge_iff hTG hT e.2).mpr (.inl rfl)
    simp [hm]
  · rw [SimpleCycle.toCycleSpace_apply]
    have hnm : (coTreeToEdgeFinset f : Sym2 V) ∉ (treeCycleOfEdge hTG hT e.2).edges := by
      rw [coTreeToEdgeFinset, mem_edges_treeCycleOfEdge_iff, not_or]
      exact ⟨fun hEq ↦ hef (Subtype.ext hEq.symm), fun hp ↦
        (mem_coTree_edgeSet_iff.mp f.2).2 ((hT.uniquePath _ _).edges_subset_edgeSet hp)⟩
    simp [hef, hnm]

/-- Fundamental cycle indicators of `T ≤ G` are `ZMod 2`-linearly independent. -/
theorem linearIndependent_toCycleSpace_treeCycleOfEdge :
    LinearIndependent (ZMod 2)
      (fun e : (G.coTree T).edgeSet ↦ (treeCycleOfEdge hTG hT e.2).toCycleSpace) := by
  rw [linearIndependent_iff']; intro s g hsum f hf
  have heval := congrFun (congrArg G.cycleSpace.subtype hsum) (coTreeToEdgeFinset f)
  simp only [map_sum, map_smul, map_zero, Submodule.coe_subtype, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, toCycleSpace_coTreeToEdgeFinset hTG hT] at heval
  rw [Finset.sum_eq_single f (fun e _ hne ↦ by simp [hne]) (fun hnot ↦ (hnot hf).elim)] at heval
  simpa using heval

/-- The `ZMod 2`-span of the fundamental cycle indicators covers `G.cycleSpace`. -/
theorem top_le_span_toCycleSpace_treeCycleOfEdge :
    ⊤ ≤ Submodule.span (ZMod 2)
      (Set.range fun e : (G.coTree T).edgeSet ↦ (treeCycleOfEdge hTG hT e.2).toCycleSpace) := by
  classical
  let _ : Fintype (G.coTree T).edgeSet := Fintype.ofFinite (G.coTree T).edgeSet; rintro x -
  let y : G.cycleSpace := ∑ e : (G.coTree T).edgeSet,
    x.1 (coTreeToEdgeFinset e) • (treeCycleOfEdge hTG hT e.2).toCycleSpace
  have hy_mem : y ∈ Submodule.span (ZMod 2)
      (Set.range fun e : (G.coTree T).edgeSet ↦ (treeCycleOfEdge hTG hT e.2).toCycleSpace) :=
    Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  have hdiff : (x - y).1 = 0 :=
    eq_zero_of_mem_cycleSpace_of_forall_coTree_zero hTG hT (x - y).2 fun f ↦ by
      change (G.cycleSpace.subtype (x - y)) (coTreeToEdgeFinset f) = 0
      simp only [y, map_sub, map_sum, map_smul, Submodule.coe_subtype, Pi.sub_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toCycleSpace_coTreeToEdgeFinset hTG hT]
      rw [Finset.sum_eq_single f (fun e _ hne ↦ by simp [hne])
        (fun hnot ↦ (hnot (Finset.mem_univ f)).elim)]; simp
  exact Subtype.ext (sub_eq_zero.mp hdiff) ▸ hy_mem

/-- The `ZMod 2`-basis of `G.cycleSpace` indexed by the co-tree chords of `T ≤ G`. -/
noncomputable def fundamentalCycleSpaceBasis :
    Module.Basis (G.coTree T).edgeSet (ZMod 2) G.cycleSpace :=
  Module.Basis.mk (linearIndependent_toCycleSpace_treeCycleOfEdge hTG hT)
    (top_le_span_toCycleSpace_treeCycleOfEdge hTG hT)
@[simp, grind =] theorem fundamentalCycleSpaceBasis_apply (e : (G.coTree T).edgeSet) :
    fundamentalCycleSpaceBasis hTG hT e = (treeCycleOfEdge hTG hT e.2).toCycleSpace :=
  Module.Basis.mk_apply (linearIndependent_toCycleSpace_treeCycleOfEdge hTG hT)
    (top_le_span_toCycleSpace_treeCycleOfEdge hTG hT) e
/-- The fundamental cycle indicators of a spanning tree `T ≤ G` span `G.cycleSpace` over
`ZMod 2`. -/
@[simp] theorem span_toCycleSpace_treeCycleOfEdge_eq_top :
    Submodule.span (ZMod 2)
      (Set.range fun e : (G.coTree T).edgeSet ↦ (treeCycleOfEdge hTG hT e.2).toCycleSpace) = ⊤ :=
  top_unique (top_le_span_toCycleSpace_treeCycleOfEdge hTG hT)

end CycleSpaceBasis
end HomologyBasis

end Papers.arxiv_2102_13193

end

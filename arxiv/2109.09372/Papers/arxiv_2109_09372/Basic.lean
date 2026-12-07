module

public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import PaperLib.Combinatorics.SimpleGraph.ShortestPathCover

/-!
# Basic Geodesic Transversal Bounds and Shortest Path Union Covers

Formalization of Section 1 (*Introduction*) and the general bounds and sharpness/gap evaluations of
Section 2 (*Basic bounds*) of:

* Paul Manuel, Boštjan Brešar, and Sandi Klavžar,
  *The geodesic transversal problem on some networks*,
  `arXiv:2109.09372v2` (`https://arxiv.org/abs/2109.09372`),
  dedicated to the public domain under `CC0 1.0 Universal`
  (`https://creativecommons.org/publicdomain/zero/1.0/`).

Specifically, this module covers lines 88–114 and 135–143 of
`geodesic_transversal_problem_on_networks.tex` (the triangular
carbon nanosheet evaluation in Proposition 2.1 is formalized in its companion module):

1. **Shortest path union covers vs. geodesic transversals (Section 1)**:
   every geodesic transversal of a finite graph is a shortest path union cover, bounding the
   shortest path union cover number above by $\mathrm{gt}(G)$; every singleton vertex of a tree is a
   shortest path union cover so any nontrivial finite tree has shortest path union cover number `1`;
   and the converse implication fails on the star graph $K_{1,3}$.
2. **End-vertex upper bounds and sharpness (Section 2, Observation 1)**:
   on every finite graph with at least one edge (`G ≠ ⊥`), $\mathrm{gt}(G) \le |X| - 1$ where $X$
   is the set of maximal-geodesic end-vertices (with $|X| \ge 2$); more generally, for any
   $X' \subseteq X$ containing both endpoints of no maximal geodesic, $X \setminus X'$ is a
   geodesic transversal and $\mathrm{gt}(G) \le |X| - |X'|$. Sharpness is established on path graphs
   $P_n$ ($n \ge 2$) and complete graphs $K_n$ ($n \ge 2$), arbitrary gap on star graphs $K_{1,n}$
   ($n \ge 2$, strict for $n \ge 3$), non-vacuity with isolated vertices on $K_2 \sqcup K_1$, and
   necessity of `G ≠ ⊥` on `⊥ : SimpleGraph (Fin 2)`.
3. **Geodesic packing lower bound and sharpness (Section 2, Observation 2)**:
   for every finite graph $G$, $\mathrm{gpack}(G) \le \mathrm{gt}(G)$, with equality
   $\mathrm{gt}(P_n) = \mathrm{gpack}(P_n) = 1$ on path graphs ($n \ge 1$) and gap
   $\mathrm{gpack}(K_n) = \lfloor n / 2 \rfloor$ versus $\mathrm{gt}(K_n) = n - 1$ on complete
   graphs ($n \ge 2$, strict for $n \ge 3$).

## Main declarations

* `Papers.arxiv_2109_09372.geodesicTransversal_isShortestPathUnionCover`,
  `Papers.arxiv_2109_09372.geodesicTransversal_shortestPathUnionCoverNum_le`,
  `Papers.arxiv_2109_09372.tree_singleton_isShortestPathUnionCover`,
  `Papers.arxiv_2109_09372.tree_shortestPathUnionCoverNum_eq_one`,
  `Papers.arxiv_2109_09372.converse_shortestPathUnionCover_not_geodesicTransversal`.
* `Papers.arxiv_2109_09372.two_le_card_maxGeodesicEndpointsFinset`,
  `Papers.arxiv_2109_09372.ob_endvertices_left`,
  `Papers.arxiv_2109_09372.ob_endvertices_sdiff_isGeodesicTransversal`,
  `Papers.arxiv_2109_09372.ob_endvertices_right`,
  `Papers.arxiv_2109_09372.hasNoIsolatedVertices_pathGraph`,
  `Papers.arxiv_2109_09372.hasNoIsolatedVertices_top`,
  `Papers.arxiv_2109_09372.hasNoIsolatedVertices_starGraph`,
  `Papers.arxiv_2109_09372.ob_endvertices_sharp_pathGraph`,
  `Papers.arxiv_2109_09372.ob_endvertices_sharp_completeGraph`,
  `Papers.arxiv_2109_09372.ob_endvertices_starGraph_gap`,
  `Papers.arxiv_2109_09372.ob_endvertices_starGraph_lt`,
  `Papers.arxiv_2109_09372.edgePlusIsolatedFin3`,
  `Papers.arxiv_2109_09372.ob_endvertices_left_edge_with_isolated_witness`,
  `Papers.arxiv_2109_09372.ob_endvertices_left_counterexample_bot`.
* `Papers.arxiv_2109_09372.ob_lowBound`,
  `Papers.arxiv_2109_09372.ob_lowBound_sharp_pathGraph`,
  `Papers.arxiv_2109_09372.ob_lowBound_completeGraph_gap`,
  `Papers.arxiv_2109_09372.ob_lowBound_completeGraph_lt`.

## Source correspondence

Corresponds to `geodesic_transversal_problem_on_networks.tex`
(Sections 1–2, lines 88–114 and 135–143):

* Section 1 shortest path union cover remarks (lines 90–94):
  `Papers.arxiv_2109_09372.geodesicTransversal_isShortestPathUnionCover`,
  `Papers.arxiv_2109_09372.geodesicTransversal_shortestPathUnionCoverNum_le`,
  `Papers.arxiv_2109_09372.tree_singleton_isShortestPathUnionCover`,
  `Papers.arxiv_2109_09372.tree_shortestPathUnionCoverNum_eq_one`,
  `Papers.arxiv_2109_09372.converse_shortestPathUnionCover_not_geodesicTransversal`.
* Observation 1 (lines 105–112):
  `Papers.arxiv_2109_09372.two_le_card_maxGeodesicEndpointsFinset`,
  `Papers.arxiv_2109_09372.ob_endvertices_left`,
  `Papers.arxiv_2109_09372.ob_endvertices_sdiff_isGeodesicTransversal`,
  `Papers.arxiv_2109_09372.ob_endvertices_right`,
  `Papers.arxiv_2109_09372.edgePlusIsolatedFin3`,
  `Papers.arxiv_2109_09372.ob_endvertices_left_edge_with_isolated_witness`,
  `Papers.arxiv_2109_09372.ob_endvertices_left_counterexample_bot`.
* Observation 1 sharpness and star-graph gap remarks (line 113):
  `Papers.arxiv_2109_09372.hasNoIsolatedVertices_pathGraph`,
  `Papers.arxiv_2109_09372.hasNoIsolatedVertices_top`,
  `Papers.arxiv_2109_09372.hasNoIsolatedVertices_starGraph`,
  `Papers.arxiv_2109_09372.ob_endvertices_sharp_pathGraph`,
  `Papers.arxiv_2109_09372.ob_endvertices_sharp_completeGraph`,
  `Papers.arxiv_2109_09372.ob_endvertices_starGraph_gap`,
  `Papers.arxiv_2109_09372.ob_endvertices_starGraph_lt`.
* Observation 2 (lines 135–140):
  `Papers.arxiv_2109_09372.ob_lowBound`.
* Observation 2 path sharpness and complete-graph gap remarks (line 142):
  `Papers.arxiv_2109_09372.ob_lowBound_sharp_pathGraph`,
  `Papers.arxiv_2109_09372.ob_lowBound_completeGraph_gap`,
  `Papers.arxiv_2109_09372.ob_lowBound_completeGraph_lt`.

## Formalization notes

* Observation 1 (Section 2, line 109 of `arXiv:2109.09372v2`): the bound
  $\mathrm{gt}(G) \le |X| - 1$ is stated for arbitrary graphs without requiring at least one edge.
  On a nontrivial edgeless graph such as `⊥ : SimpleGraph (Fin 2)`, every vertex has a trivial
  length-`0` maximal geodesic, so `|X| - 1 = 1 < 2 = gt(⊥₂)`
  (`ob_endvertices_left_counterexample_bot`). Conversely, whenever `G ≠ ⊥` (even if `G` also
  contains isolated vertices, as on $K_2 \sqcup K_1$ in
  `ob_endvertices_left_edge_with_isolated_witness`), extending any edge to a maximal geodesic
  produces two distinct non-isolated endpoints in `X`, so `ob_endvertices_left` holds sharply under
  `G ≠ ⊥`, while `ob_endvertices_right` holds for arbitrary finite graphs.
-/

@[expose] public section

namespace Papers.arxiv_2109_09372

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. Shortest Path Union Covers and Geodesic Transversals (Section 1) -/

section Introduction

/-- Every geodesic transversal of a finite simple graph is a shortest path union cover: the
geodesics starting at vertices of `S` cover all edges of `G`. -/
theorem geodesicTransversal_isShortestPathUnionCover {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set V} (hS : G.IsGeodesicTransversal S) :
    IsShortestPathUnionCover G S := by
  classical
  intro u v huv
  have hp₀ : (Walk.cons huv .nil : G.Walk u v).IsGeodesic := Walk.isGeodesic_cons_nil huv
  obtain ⟨a, b, q, hq, hsub⟩ := hp₀.exists_isMaximalGeodesic_isSubwalk
  obtain ⟨s, hsq, hsS⟩ := hS q hq
  have hedges : s(u, v) ∈ q.edges :=
    Walk.IsSubwalk.edges_subset hsub (by simp)
  have hsplit : q.edges = (q.takeUntil s hsq).edges ++ (q.dropUntil s hsq).edges := by
    conv_lhs => rw [← Walk.take_spec q hsq, Walk.edges_append]
  rw [hsplit, List.mem_append] at hedges
  rcases hedges with hleft | hright
  · refine ⟨s, hsS, a, (q.takeUntil s hsq).reverse, ?_, ?_⟩
    · exact (hq.isGeodesic.subwalk (Walk.isSubwalk_takeUntil q hsq)).reverse
    · simpa [Walk.edges_reverse] using hleft
  · exact ⟨s, hsS, b, q.dropUntil s hsq,
      hq.isGeodesic.subwalk (Walk.isSubwalk_dropUntil q hsq), hright⟩

/-- On every finite simple graph `G`, the shortest path union cover number is at most the geodesic
transversal number $\mathrm{gt}(G)$. -/
theorem geodesicTransversal_shortestPathUnionCoverNum_le {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    shortestPathUnionCoverNum G ≤ G.geodesicTransversalNum := by
  obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_geodesicTransversalNum
  rw [← hScard]
  exact shortestPathUnionCoverNum_le_of_isShortestPathUnionCover
    (geodesicTransversal_isShortestPathUnionCover hS)

/-- In any tree `G`, every singleton `{v}` (in particular, any leaf) is a shortest path union cover
covering all edges of `G`. -/
theorem tree_singleton_isShortestPathUnionCover {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (v : V) :
    IsShortestPathUnionCover G {v} := by
  intro x y hxy
  rcases IsTree.dist_eq_dist_add_one_of_adj hT v hxy with hdx | hdy
  · obtain ⟨p₀, hp₀⟩ := hT.connected.exists_walk_length_eq_dist v y
    refine ⟨v, Set.mem_singleton v, x, p₀.concat hxy.symm, ?_, ?_⟩
    · rw [Walk.isGeodesic_iff, Walk.length_concat, hp₀, hdx]
    · rw [Walk.edges_concat]
      simp [Sym2.eq_swap]
  · obtain ⟨p₀, hp₀⟩ := hT.connected.exists_walk_length_eq_dist v x
    refine ⟨v, Set.mem_singleton v, y, p₀.concat hxy, ?_, ?_⟩
    · rw [Walk.isGeodesic_iff, Walk.length_concat, hp₀, hdy]
    · rw [Walk.edges_concat]
      simp

/-- Every nontrivial finite tree has shortest path union cover number equal to `1`. -/
theorem tree_shortestPathUnionCoverNum_eq_one {V : Type*} [Finite V] [Nontrivial V]
    {G : SimpleGraph V} (hT : G.IsTree) :
    shortestPathUnionCoverNum G = 1 := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hne : G ≠ ⊥ := by
    intro hbot
    have hreach : G.Reachable u v := hT.connected u v
    rw [hbot, reachable_bot] at hreach
    exact huv hreach
  refine le_antisymm ?_ (one_le_shortestPathUnionCoverNum hne)
  simpa using shortestPathUnionCoverNum_le_of_isShortestPathUnionCover (S := {u})
    (by simpa using tree_singleton_isShortestPathUnionCover hT u)

/-- Converse refutation on the star tree $K_{1,3}$ (`starGraph (0 : Fin 4)`): the leaf singleton
`{1}` is a shortest path union cover witnessing `shortestPathUnionCoverNum = 1`, yet `{1}` is not a
geodesic transversal. -/
theorem converse_shortestPathUnionCover_not_geodesicTransversal :
    IsShortestPathUnionCover (starGraph (0 : Fin 4)) {(1 : Fin 4)} ∧
      shortestPathUnionCoverNum (starGraph (0 : Fin 4)) = 1 ∧
      ¬ (starGraph (0 : Fin 4)).IsGeodesicTransversal {(1 : Fin 4)} := by
  refine ⟨tree_singleton_isShortestPathUnionCover (isTree_starGraph (0 : Fin 4)) 1,
    tree_shortestPathUnionCoverNum_eq_one (isTree_starGraph (0 : Fin 4)), fun hS ↦ ?_⟩
  let p : (starGraph (0 : Fin 4)).Walk 2 3 :=
    Walk.cons (starGraph_center_adj' (by decide : (0 : Fin 4) ≠ 2))
      (Walk.cons (starGraph_center_adj (by decide : (0 : Fin 4) ≠ 3)) .nil)
  have hnadj : ¬ (starGraph (0 : Fin 4)).Adj 2 3 := by decide
  have h1lt : 1 < (starGraph (0 : Fin 4)).dist 2 3 :=
    Connected.one_lt_dist_of_ne_of_not_adj (connected_starGraph (0 : Fin 4)) (by decide) hnadj
  have hle2 : (starGraph (0 : Fin 4)).dist 2 3 ≤ 2 := by simpa [p] using dist_le p
  have hdist : (starGraph (0 : Fin 4)).dist 2 3 = 2 := by omega
  have hp : p.IsMaximalGeodesic := by
    refine (Walk.isMaximalGeodesic_iff_forall_adj p).mpr
      ⟨by rw [Walk.isGeodesic_iff, hdist]; rfl, fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
    · have hxr : x' = 0 := ((starGraph_adj.mp hx').2).resolve_right (by decide)
      rw [hxr, dist_eq_one_iff_adj.mpr (starGraph_center_adj (by decide : (0 : Fin 4) ≠ 3))]
      omega
    · have hyr : y' = 0 := ((starGraph_adj.mp hy').2).resolve_left (by decide)
      rw [hyr, dist_eq_one_iff_adj.mpr (starGraph_center_adj' (by decide : (0 : Fin 4) ≠ 2))]
      omega
  obtain ⟨w, hwp, hw⟩ := hS p hp
  simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_singleton_iff] at hwp hw
  rcases hwp with rfl | rfl | rfl <;> simp at hw

end Introduction

/-! ### 2. End-Vertex Upper Bounds and Sharpness (Section 2) -/

section EndvertexBounds

private lemma nontrivial_fin_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (Fin n) :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩

/-- If no maximal geodesic of `G` has both end-vertices in `X'`, then every maximal geodesic has an
end-vertex in `maxGeodesicEndpointsFinset G \ X'`, so `maxGeodesicEndpointsFinset G \ X'` is a
geodesic transversal of `G`. -/
theorem ob_endvertices_sdiff_isGeodesicTransversal {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V} {X' : Finset V}
    (hno : ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → ¬ (u ∈ X' ∧ v ∈ X')) :
    G.IsGeodesicTransversal ((maxGeodesicEndpointsFinset G \ X' : Finset V) : Set V) := by
  rw [isGeodesicTransversal_def]
  intro u v p hp
  have hu : u ∈ maxGeodesicEndpointsFinset G :=
    mem_maxGeodesicEndpointsFinset.mpr (mem_maxGeodesicEndpoints_iff.mpr ⟨_, _, hp⟩)
  have hv : v ∈ maxGeodesicEndpointsFinset G :=
    mem_maxGeodesicEndpointsFinset.mpr (mem_maxGeodesicEndpoints_iff.mpr ⟨_, _, hp.reverse⟩)
  rcases not_and_or.mp (hno p hp) with hu' | hv'
  · exact ⟨u, p.start_mem_support, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hu, hu'⟩)⟩
  · exact ⟨v, p.end_mem_support, Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨hv, hv'⟩)⟩

/-- If `X'` is a subset of `maxGeodesicEndpointsFinset G` such that no maximal geodesic of `G` lies
between two vertices of `X'`, then
`G.geodesicTransversalNum ≤ (maxGeodesicEndpointsFinset G).card - X'.card`. -/
theorem ob_endvertices_right {V : Type*} [Finite V] {G : SimpleGraph V} {X' : Finset V}
    (hsub : X' ⊆ maxGeodesicEndpointsFinset G)
    (hno : ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → ¬ (u ∈ X' ∧ v ∈ X')) :
    G.geodesicTransversalNum ≤ (maxGeodesicEndpointsFinset G).card - X'.card := by
  classical
  have hle := geodesicTransversalNum_le_of_isGeodesicTransversal
    (ob_endvertices_sdiff_isGeodesicTransversal hno)
  rwa [Finset.card_sdiff_of_subset hsub] at hle

/-- On every finite simple graph with at least one edge (`G ≠ ⊥`), extending an edge to a maximal
geodesic produces two distinct non-isolated end-vertices, so `maxGeodesicEndpointsFinset G` has
cardinality at least `2` (making `(maxGeodesicEndpointsFinset G).card - 1` non-truncated). -/
theorem two_le_card_maxGeodesicEndpointsFinset {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G ≠ ⊥) :
    2 ≤ (maxGeodesicEndpointsFinset G).card := by
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! hall
    exact hG (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ⟨hall u v, False.elim⟩))
  obtain ⟨u, v, huv⟩ := hex
  obtain ⟨a, b, q, hq, hsub⟩ :=
    (Walk.isGeodesic_cons_nil huv).exists_isMaximalGeodesic_isSubwalk
  have hlen : 1 ≤ q.length := by
    simpa using Walk.length_le_of_isSubwalk hsub
  have hab : a ≠ b := by
    rintro rfl
    have hgeo := Walk.isGeodesic_iff.mp hq.isGeodesic
    rw [SimpleGraph.dist_self] at hgeo
    omega
  exact Finset.one_lt_card_iff.mpr
    ⟨a, b, mem_maxGeodesicEndpointsFinset.mpr (mem_maxGeodesicEndpoints_iff.mpr ⟨_, _, hq⟩),
      mem_maxGeodesicEndpointsFinset.mpr (mem_maxGeodesicEndpoints_iff.mpr ⟨_, _, hq.reverse⟩),
      hab⟩

/-- If `G` is a finite simple graph with at least one edge (`G ≠ ⊥`) and `X` is the finite set of
end-vertices of all maximal geodesics of `G`, then $\mathrm{gt}(G) \le |X| - 1$. -/
theorem ob_endvertices_left {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G ≠ ⊥) :
    G.geodesicTransversalNum ≤ (maxGeodesicEndpointsFinset G).card - 1 := by
  classical
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! hall
    exact hG (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ⟨hall u v, False.elim⟩))
  obtain ⟨u, v, huv⟩ := hex
  obtain ⟨a, b, q, hq, hsub⟩ :=
    (Walk.isGeodesic_cons_nil huv).exists_isMaximalGeodesic_isSubwalk
  have hlen : 1 ≤ q.length := by
    simpa using Walk.length_le_of_isSubwalk hsub
  have ha_adj : ∃ w : V, G.Adj a w := by
    cases q with
    | nil => simp at hlen
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨w, haw⟩ := ha_adj
  refine (ob_endvertices_right (X' := {a})
    (Finset.singleton_subset_iff.mpr (mem_maxGeodesicEndpointsFinset.mpr
      (mem_maxGeodesicEndpoints_iff.mpr ⟨_, _, hq⟩))) ?_).trans_eq (by simp)
  intro x y r hr ⟨hx, hy⟩
  rw [Finset.mem_singleton] at hx hy
  subst hx hy
  have hle := ((Walk.isMaximalGeodesic_iff_forall_adj r).mp hr).2.2 w haw
  rw [dist_eq_one_iff_adj.mpr haw, SimpleGraph.dist_self] at hle
  omega

/-- Every path graph `pathGraph n` on `2 ≤ n` vertices has no isolated vertices. -/
theorem hasNoIsolatedVertices_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).HasNoIsolatedVertices := by
  rw [hasNoIsolatedVertices_iff]
  intro v
  by_cases hv : v.val = 0
  · exact ⟨⟨1, by omega⟩, pathGraph_adj.mpr (.inl (by dsimp; omega))⟩
  · exact ⟨⟨v.val - 1, by omega⟩, pathGraph_adj.mpr (.inr (by dsimp; omega))⟩

/-- Every complete graph `⊤ : SimpleGraph V` on a nontrivial vertex type has no isolated
vertices. -/
theorem hasNoIsolatedVertices_top {V : Type*} [Nontrivial V] :
    (⊤ : SimpleGraph V).HasNoIsolatedVertices := by
  rw [hasNoIsolatedVertices_iff]
  intro v
  obtain ⟨w, hwv⟩ := exists_ne v
  exact ⟨w, (top_adj v w).mpr hwv.symm⟩

/-- Every star graph `starGraph r` on a nontrivial vertex type has no isolated vertices. -/
theorem hasNoIsolatedVertices_starGraph {V : Type*} [Nontrivial V] (r : V) :
    (starGraph r).HasNoIsolatedVertices := by
  rw [hasNoIsolatedVertices_iff]
  intro v
  by_cases hvr : v = r
  · subst hvr
    obtain ⟨w, hwr⟩ := exists_ne v
    exact ⟨w, starGraph_center_adj hwr.symm⟩
  · exact ⟨r, starGraph_center_adj' (Ne.symm hvr)⟩

/-- Sharpness of the end-vertex upper bound on path graphs $P_n$ (`2 ≤ n`):
$\mathrm{gt}(P_n) = 1 = |X| - 1$. -/
theorem ob_endvertices_sharp_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).geodesicTransversalNum = 1 ∧
      (pathGraph n).geodesicTransversalNum =
        (maxGeodesicEndpointsFinset (pathGraph n)).card - 1 := by
  have hgt : (pathGraph n).geodesicTransversalNum = 1 :=
    geodesicTransversalNum_pathGraph (by omega)
  have hcard : (maxGeodesicEndpointsFinset (pathGraph n)).card = 2 :=
    card_maxGeodesicEndpointsFinset_pathGraph hn
  exact ⟨hgt, by omega⟩

/-- Sharpness of the end-vertex upper bound on complete graphs $K_n$ (`2 ≤ n`):
$\mathrm{gt}(K_n) = n - 1 = |X| - 1$. -/
theorem ob_endvertices_sharp_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).geodesicTransversalNum = n - 1 ∧
      (⊤ : SimpleGraph (Fin n)).geodesicTransversalNum =
        (maxGeodesicEndpointsFinset (⊤ : SimpleGraph (Fin n))).card - 1 := by
  have hnt : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  have hgt : (⊤ : SimpleGraph (Fin n)).geodesicTransversalNum = n - 1 := by
    rw [@geodesicTransversalNum_top (Fin n) inferInstance hnt, Fintype.card_fin]
  have hends : maxGeodesicEndpointsFinset (⊤ : SimpleGraph (Fin n)) = Finset.univ :=
    @maxGeodesicEndpointsFinset_top (Fin n) inferInstance hnt
  have hcard : (maxGeodesicEndpointsFinset (⊤ : SimpleGraph (Fin n))).card = n := by
    rw [hends, Finset.card_univ, Fintype.card_fin]
  exact ⟨hgt, by omega⟩

/-- Evaluation on star graphs $K_{1,n}$ (`starGraph (0 : Fin (n + 1))`, `2 ≤ n`):
$\mathrm{gt}(K_{1,n}) = 1$, whereas $|X| - 1 = n - 1$. -/
theorem ob_endvertices_starGraph_gap {n : ℕ} (hn : 2 ≤ n) :
    (starGraph (0 : Fin (n + 1))).geodesicTransversalNum = 1 ∧
      (maxGeodesicEndpointsFinset (starGraph (0 : Fin (n + 1)))).card - 1 = n - 1 := by
  have hgt : (starGraph (0 : Fin (n + 1))).geodesicTransversalNum = 1 :=
    geodesicTransversalNum_starGraph (0 : Fin (n + 1))
  have hcard : (maxGeodesicEndpointsFinset (starGraph (0 : Fin (n + 1)))).card = n :=
    card_maxGeodesicEndpointsFinset_starGraph_fin hn
  exact ⟨hgt, by omega⟩

/-- Strict gap of the end-vertex upper bound on star graphs $K_{1,n}$ for `3 ≤ n`:
$\mathrm{gt}(K_{1,n}) = 1 < n - 1 = |X| - 1$. -/
theorem ob_endvertices_starGraph_lt {n : ℕ} (hn : 3 ≤ n) :
    (starGraph (0 : Fin (n + 1))).geodesicTransversalNum <
      (maxGeodesicEndpointsFinset (starGraph (0 : Fin (n + 1)))).card - 1 := by
  obtain ⟨hgt, hsub⟩ := ob_endvertices_starGraph_gap (by omega : 2 ≤ n)
  omega

/-- Concrete graph $K_2 \sqcup K_1$ on `Fin 3` having single edge `{0, 1}` and isolated vertex
`2`. -/
def edgePlusIsolatedFin3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> simp at h2⟩

/-- Adjacency characterization for `edgePlusIsolatedFin3`. -/
@[simp, grind =]
theorem edgePlusIsolatedFin3_adj {u v : Fin 3} :
    edgePlusIsolatedFin3.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) :=
  Iff.rfl

/-- Computable decidability of adjacency on `edgePlusIsolatedFin3`. -/
instance instDecidableRelEdgePlusIsolatedFin3 : DecidableRel edgePlusIsolatedFin3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

/-- Non-vacuity witness for `G ≠ ⊥` with isolated vertices: $K_2 \sqcup K_1$
(`edgePlusIsolatedFin3`) has an isolated vertex (`¬ HasNoIsolatedVertices`) yet satisfies
`edgePlusIsolatedFin3 ≠ ⊥`, `|X| = 3`, and `gt(K_2 ⊔ K_1) = 2 = |X| - 1`. -/
theorem ob_endvertices_left_edge_with_isolated_witness :
    edgePlusIsolatedFin3 ≠ ⊥ ∧
      ¬ edgePlusIsolatedFin3.HasNoIsolatedVertices ∧
      (maxGeodesicEndpointsFinset edgePlusIsolatedFin3).card = 3 ∧
      edgePlusIsolatedFin3.geodesicTransversalNum = 2 ∧
      edgePlusIsolatedFin3.geodesicTransversalNum =
        (maxGeodesicEndpointsFinset edgePlusIsolatedFin3).card - 1 := by
  have hne : edgePlusIsolatedFin3 ≠ ⊥ := fun h ↦ by
    have hadj : edgePlusIsolatedFin3.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    rw [h] at hadj; exact hadj
  have hniso : ¬ edgePlusIsolatedFin3.HasNoIsolatedVertices := fun h ↦ by
    obtain ⟨w, hw⟩ := (hasNoIsolatedVertices_iff.mp h) 2
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  have hadj01 : edgePlusIsolatedFin3.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hp01 : (Walk.cons hadj01 .nil).IsMaximalGeodesic := by
    refine (Walk.isMaximalGeodesic_iff_forall_adj _).mpr
      ⟨Walk.isGeodesic_cons_nil _, fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
    · rcases hu' with ⟨rfl, h2⟩ | ⟨rfl, _⟩
      · simp at h2
      · simp
    · rcases hv' with ⟨h1, _⟩ | ⟨_, rfl⟩
      · simp at h1
      · simp
  have hp2 : (Walk.nil : edgePlusIsolatedFin3.Walk 2 2).IsMaximalGeodesic := by
    refine (Walk.isMaximalGeodesic_iff_forall_adj _).mpr
      ⟨Walk.isGeodesic_nil, fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
    · rcases hu' with ⟨_, h2⟩ | ⟨_, h2⟩ <;> simp at h2
    · rcases hv' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
  have hends : maxGeodesicEndpointsFinset edgePlusIsolatedFin3 = Finset.univ := by
    ext x
    simp only [mem_maxGeodesicEndpointsFinset, mem_maxGeodesicEndpoints_iff, Finset.mem_univ,
      iff_true]
    fin_cases x
    · exact ⟨1, _, hp01⟩
    · exact ⟨0, _, hp01.reverse⟩
    · exact ⟨2, _, hp2⟩
  have hcard : (maxGeodesicEndpointsFinset edgePlusIsolatedFin3).card = 3 := by
    rw [hends, Finset.card_univ, Fintype.card_fin]
  have hgt_le : edgePlusIsolatedFin3.geodesicTransversalNum ≤ 2 := by
    have hle := ob_endvertices_left hne
    omega
  have hgt_ge : 2 ≤ edgePlusIsolatedFin3.geodesicTransversalNum := by
    let ℱ : Finset (Σ u v : Fin 3, edgePlusIsolatedFin3.Walk u v) :=
      {⟨0, 1, Walk.cons hadj01 .nil⟩, ⟨2, 2, Walk.nil⟩}
    have hpack : edgePlusIsolatedFin3.IsGeodesicPacking (ℱ : Set _) := by
      rw [isGeodesicPacking_def]
      refine ⟨fun p hp ↦ ?_, fun p hp q hq hpq z hzp hzq ↦ ?_⟩
      · simp only [ℱ, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hp01
        · exact hp2
      · simp only [ℱ, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact hpq rfl
        · simp at hzp hzq; omega
        · simp at hzp hzq; omega
        · exact hpq rfl
    have h2 : 2 ≤ edgePlusIsolatedFin3.geodesicPackingNum := by
      have hcardℱ : ℱ.card = 2 := Finset.card_pair fun h ↦ by
        have hfst : (0 : Fin 3) = 2 := congrArg Sigma.fst h
        omega
      exact hcardℱ ▸ card_le_geodesicPackingNum hpack
    exact h2.trans edgePlusIsolatedFin3.geodesicPackingNum_le_geodesicTransversalNum
  exact ⟨hne, hniso, hcard, by omega, by omega⟩

/-- Hypothesis-sharpness counterexample for `G ≠ ⊥` in
`Papers.arxiv_2109_09372.ob_endvertices_left`: on the edgeless 2-vertex graph
`⊥ : SimpleGraph (Fin 2)`, isolated vertices yield trivial maximal geodesics with single
end-vertices and $|X| - 1 = 1 < 2 = \mathrm{gt}(\bot_2)$. -/
theorem ob_endvertices_left_counterexample_bot :
    (maxGeodesicEndpointsFinset (⊥ : SimpleGraph (Fin 2))).card = 2 ∧
      (⊥ : SimpleGraph (Fin 2)).geodesicTransversalNum = 2 ∧
      (maxGeodesicEndpointsFinset (⊥ : SimpleGraph (Fin 2))).card - 1 <
        (⊥ : SimpleGraph (Fin 2)).geodesicTransversalNum := by
  rw [geodesicTransversalNum_bot, maxGeodesicEndpointsFinset_bot, Finset.card_univ,
    Fintype.card_fin]
  exact ⟨rfl, rfl, by decide⟩

end EndvertexBounds

/-! ### 3. Geodesic Packing Lower Bound and Sharpness (Section 2) -/

section PackingLowerBound

/-- For every finite simple graph `G`, the geodesic packing number is at most the geodesic
transversal number: $\mathrm{gpack}(G) \le \mathrm{gt}(G)$. -/
theorem ob_lowBound {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.geodesicPackingNum ≤ G.geodesicTransversalNum :=
  G.geodesicPackingNum_le_geodesicTransversalNum

/-- Sharpness of the geodesic packing lower bound on path graphs $P_n$ (`1 ≤ n`):
$\mathrm{gt}(P_n) = 1$ and $\mathrm{gpack}(P_n) = 1$. -/
theorem ob_lowBound_sharp_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).geodesicTransversalNum = 1 ∧
      (pathGraph n).geodesicPackingNum = 1 :=
  ⟨geodesicTransversalNum_pathGraph hn, geodesicPackingNum_pathGraph hn⟩

/-- Evaluation on complete graphs $K_n$ (`2 ≤ n`): $\mathrm{gpack}(K_n) = \lfloor n / 2 \rfloor$
while $\mathrm{gt}(K_n) = n - 1$. -/
theorem ob_lowBound_completeGraph_gap {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).geodesicPackingNum = n / 2 ∧
      (⊤ : SimpleGraph (Fin n)).geodesicTransversalNum = n - 1 := by
  have hnt : Nontrivial (Fin n) := nontrivial_fin_of_two_le hn
  have hpack : (⊤ : SimpleGraph (Fin n)).geodesicPackingNum = n / 2 := by
    rw [@geodesicPackingNum_top (Fin n) inferInstance hnt, Fintype.card_fin]
  have hgt : (⊤ : SimpleGraph (Fin n)).geodesicTransversalNum = n - 1 :=
    (ob_endvertices_sharp_completeGraph hn).1
  exact ⟨hpack, hgt⟩

/-- Strict gap of the geodesic packing lower bound on complete graphs $K_n$ for `3 ≤ n`:
$\mathrm{gpack}(K_n) = \lfloor n / 2 \rfloor < n - 1 = \mathrm{gt}(K_n)$. -/
theorem ob_lowBound_completeGraph_lt {n : ℕ} (hn : 3 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).geodesicPackingNum <
      (⊤ : SimpleGraph (Fin n)).geodesicTransversalNum := by
  obtain ⟨hpack, hgt⟩ := ob_lowBound_completeGraph_gap (by omega : 2 ≤ n)
  omega

end PackingLowerBound

end Papers.arxiv_2109_09372

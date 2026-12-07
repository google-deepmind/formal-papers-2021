module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo, "Metric dimension on
sparse graphs and its applications to zero forcing sets", arXiv:2111.07845,
https://arxiv.org/abs/2111.07845. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Papers.arxiv_2111_07845.CycleEdgeDeletion
public import Papers.arxiv_2111_07845.TreeBasis

import PaperLib.Combinatorics.SimpleGraph.GallaiTree
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Unicyclic Metric Dimension Bound, Minimum-Degree Feedback Sets, and Junction Set Construction

Formalizes the unicyclic metric-dimension upper bound `dim(G) ≤ L(G) + 3`, the existence of
minimum feedback vertex sets whose vertices all have degree at least `3` on connected degree-`≠ 1`
non-cycle graphs, and the 2-core (`twoCoreSet`), feedback set `X` (`fvsSetX`), geodesic hull `T`
(`hullSetT`), and junction feedback vertex set `M` (`junctionSetM`) from Section 3.1 of Bousquet,
Deschamps, Parreau, and Pelayo (`arXiv:2111.07845v2`, `main.tex`),
under standard Lean axioms.

## Source correspondence

* `main.tex`: `` (lines 390–395), minimum
  degree-`≥ 3` feedback vertex set lemma (lines 403–413), and construction of the 2-core, `X`,
  `T_i`, and `M` (lines 415–420).
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Unicyclic Metric Dimension Upper Bound -/

section UnicyclicBound

variable {V : Type*} [Fintype V]

/-- Every finite unicyclic graph `G` has metric dimension at most `lowerBoundL G + 3`. -/
theorem isUnicyclic_metricDim_le_lowerBoundL_add_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : G.metricDim ≤ lowerBoundL G + 3 := by
  classical
  have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨γ, -⟩ := hG.existsUnique_simpleCycle
  obtain ⟨e, he⟩ : γ.edges.Nonempty := Finset.card_pos.mp
    (by have := γ.three_le_length; rw [← SimpleCycle.length_def]; omega)
  have hTree : (G.deleteEdges {e}).IsTree := hG.deleteEdge_isTree_of_mem he
  have hnb : ¬ G.IsBridge e := by
    obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
    exact fun hbr ↦ hbr.notMem_edges_of_isCycle hc ((SimpleCycle.mem_edges_ofWalk_iff c hc e).mp he)
  have hdim_le : G.metricDim ≤ (G.deleteEdges {e}).metricDim + 1 :=
    metricDim_le_metricDim_deleteEdges_add_one hG.1 γ
      (isUnicyclic_deleteEdges_cycle_not_reachable hG γ) he
  have hdim_T : (G.deleteEdges {e}).metricDim = lowerBoundL (G.deleteEdges {e}) :=
    isTree_metricDim_eq_lowerBoundL hTree
  have hL_le : lowerBoundL (G.deleteEdges {e}) ≤ lowerBoundL G + 2 :=
    lowerBoundL_deleteEdge_le_add_two hG (γ.edges_subset_edgeSet he) hnb
  omega

end UnicyclicBound

/-! ### 2. Minimum Feedback Vertex Sets with Vertices of Degree at Least Three -/

section MinFeedbackDegreeThree

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private lemma exists_two_adj_mem_support_of_isCycle {G : SimpleGraph V} {u₀ v : V}
    {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hv : v ∈ c.support) :
    ∃ a b : V, a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧ a ∈ c.support ∧ b ∈ c.support := by
  classical
  let c' := c.rotate v hv; have hc' : c'.IsCycle := hc.rotate hv
  have hlen3 : 3 ≤ c'.length := hc'.three_le_length
  let a := c'.getVert 1; let b := c'.getVert (c'.length - 1)
  have hva : G.Adj v a := by simpa [a] using c'.adj_getVert_succ (by omega : 0 < c'.length)
  have hvb : G.Adj v b := by
    have h := c'.adj_getVert_succ (by omega : c'.length - 1 < c'.length)
    rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at h; exact h.symm
  have hab : a ≠ b := fun heq ↦ by
    have hlt1 : 0 < c'.support.tail.length := by rw [List.length_tail, Walk.length_support]; omega
    have hlt2 : c'.length - 2 < c'.support.tail.length := by
      rw [List.length_tail, Walk.length_support]; omega
    have hg1 : c'.support.tail[0]'hlt1 = a := by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    have hg2 : c'.support.tail[c'.length - 2]'hlt2 = b := by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]; congr 1; omega
    have := (List.Nodup.getElem_inj_iff hc'.support_nodup).mp (hg1.trans (heq.trans hg2.symm))
    omega
  exact ⟨a, b, hab, hva, hvb,
    (Walk.mem_support_rotate_iff c v hv).mp (c'.getVert_mem_support 1),
    (Walk.mem_support_rotate_iff c v hv).mp (c'.getVert_mem_support _)⟩

private lemma mem_support_of_adj_of_isCycle_of_degree_eq_two {G : SimpleGraph V}
    [DecidableRel G.Adj] {u₀ v u : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    (hv : v ∈ c.support) (hdeg : G.degree v = 2) (hadj : G.Adj v u) : u ∈ c.support := by
  classical
  obtain ⟨a, b, hab, hva, hvb, hac, hbc⟩ := exists_two_adj_mem_support_of_isCycle hc hv
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := fun w hw ↦
    (Finset.mem_insert.mp hw).elim (fun h ↦ h ▸ (mem_neighborFinset G v a).mpr hva)
      (fun h ↦ Finset.mem_singleton.mp h ▸ (mem_neighborFinset G v b).mpr hvb)
  have heq_nb : ({a, b} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hdeg, Finset.card_pair hab])
  rcases Finset.mem_insert.mp (heq_nb.symm ▸ (mem_neighborFinset G v u).mpr hadj) with rfl | hb'
  · exact hac
  · exact Finset.mem_singleton.mp hb' ▸ hbc

omit [Fintype V] in
/-- Any walk from `a ∈ S` to `b ∉ S` crosses some edge `G.Adj y z` with `y ∈ S` and `z ∉ S`. -/
theorem exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ y ∈ S, ∃ z ∉ S, G.Adj y z := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj q ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

omit [Fintype V] in
private lemma isCycle_map_induce {G : SimpleGraph V} {S : Set V} {u : S}
    {c : (G.induce S).Walk u u} (hc : c.IsCycle) :
    (c.map (Embedding.induce S).toHom).IsCycle := by
  let f : G.induce S →g G := (Embedding.induce S).toHom
  refine ⟨⟨⟨?_⟩, fun hnil ↦
    hc.not_nil ((Walk.nil_map_iff f).mp (Walk.eq_nil_iff_nil.mp hnil))⟩, ?_⟩
  · rw [Walk.edges_map]; exact hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
  · rw [Walk.support_map, ← List.map_tail]; exact hc.support_nodup.map Subtype.val_injective

omit [Fintype V] in
private lemma isCycle_induce {G : SimpleGraph V} {S : Set V} {u : V} {c : G.Walk u u}
    (hc : c.IsCycle) (hmem : ∀ v ∈ c.support, v ∈ S) : (c.induce S hmem).IsCycle := by
  let f : G.induce S →g G := (Embedding.induce S).toHom
  have hmap : (c.induce S hmem).map f = c := c.map_induce hmem
  refine ⟨⟨⟨?_⟩, fun hnil ↦ hc.ne_nil (by rw [← hmap, hnil]; rfl)⟩, ?_⟩
  · have hedges : (c.induce S hmem).edges.map (Sym2.map f) = c.edges := by
      rw [← Walk.edges_map, hmap]; rfl
    exact List.Nodup.of_map _ (hedges ▸ hc.edges_nodup)
  · have hsupp : (c.induce S hmem).support.tail.map f = c.support.tail := by
      rw [List.map_tail, ← Walk.support_map, hmap]; rfl
    exact List.Nodup.of_map _ (hsupp ▸ hc.support_nodup)

/-- Every finite connected graph with no vertex of degree `1` that is not isomorphic to a cycle
admits a minimum feedback vertex set `X` of size `G.feedbackVertexNum` whose vertices all have
degree at least `3`. -/
theorem exists_min_feedbackVertexSet_degree_ge_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hdeg1 : ∀ v, G.degree v ≠ 1)
    (hncyc : ¬ ∃ n, 3 ≤ n ∧ Nonempty (G ≃g cycleGraph n)) :
    ∃ X : Finset V, G.IsFeedbackVertexSet (X : Set V) ∧
      (X.card : ℕ∞) = G.feedbackVertexNum ∧ ∀ x ∈ X, 3 ≤ G.degree x := by
  classical
  let Good : Finset (Finset V) := Finset.univ.filter fun X : Finset V ↦
    G.IsFeedbackVertexSet (X : Set V) ∧ (X.card : ℕ∞) = G.feedbackVertexNum
  have hGood_ne : Good.Nonempty := by
    obtain ⟨S, hScard, hSfvs⟩ := G.feedbackVertexNum_exists
    exact ⟨S.toFinset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hSfvs,
      by rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hScard]⟩⟩
  let badCount : Finset V → ℕ := fun X ↦ (X.filter fun v ↦ G.degree v < 3).card
  obtain ⟨X, hXGood, hXmin⟩ := Good.exists_min_image badCount hGood_ne
  obtain ⟨hXfvs, hXcard⟩ := (Finset.mem_filter.mp hXGood).2
  refine ⟨X, hXfvs, hXcard, fun x hxX ↦ ?_⟩
  by_contra hlt3; push Not at hlt3
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    rw [feedbackVertexNum_eq_zero.mpr hacyc, Nat.cast_eq_zero, Finset.card_eq_zero] at hXcard
    exact Finset.notMem_empty x (hXcard ▸ hxX)
  have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hnot_acyc
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg2 : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by
    obtain ⟨u, huv⟩ := exists_ne v; obtain ⟨p⟩ := hG v u
    obtain ⟨w, hvw⟩ : ∃ w, G.Adj v w := by
      cases p with | nil => exact (huv.symm rfl).elim | cons hadj _ => exact ⟨_, hadj⟩
    have hpos : 0 < G.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w, (mem_neighborFinset G v w).mpr hvw⟩
    have := hdeg1 v; omega
  have hx2 : G.degree x = 2 := by have := hdeg2 x; omega
  have hex_ge3 : ∃ w : V, 3 ≤ G.degree w := by
    by_contra hall; push Not at hall
    have hreg : G.IsRegularOfDegree 2 := fun v ↦ by have := hdeg2 v; have := hall v; omega
    obtain ⟨hc3, hiso⟩ := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hG hreg
    exact hncyc ⟨Fintype.card V, hc3, hiso⟩
  obtain ⟨w₀, hw₀⟩ := hex_ge3
  let D2 : Set V := {v : V | G.degree v = 2}
  let C : Set V := {v : V | ∃ hv : v ∈ D2, (G.induce D2).Reachable ⟨x, hx2⟩ ⟨v, hv⟩}
  obtain ⟨p₀⟩ := hG x w₀
  obtain ⟨y, ⟨hy2, hxy_reach⟩, z, hzC, hyz⟩ := exists_adj_mem_notMem_of_walk (S := C) p₀
    ⟨hx2, Reachable.refl _⟩ (fun ⟨hw2, _⟩ ↦ by change G.degree w₀ = 2 at hw2; omega)
  have hz3 : 3 ≤ G.degree z := by
    by_contra hzlt
    have hz2 : z ∈ D2 := by change G.degree z = 2; have := hdeg2 z; omega
    exact hzC ⟨hz2, hxy_reach.trans (Adj.reachable (G := G.induce D2) hyz)⟩
  let X' : Finset V := insert z (X.erase x)
  have hX'_fvs : G.IsFeedbackVertexSet (X' : Set V) := by
    rw [isFeedbackVertexSet_iff]; intro u₀ c hc
    let cG := c.map (Embedding.induce ((X' : Set V)ᶜ)).toHom
    have hcG : cG.IsCycle := isCycle_map_induce hc
    have hnot_X' : ∀ v ∈ cG.support, v ∉ X' := fun v hv ↦ by
      have hvm : v ∈ (c.map (Embedding.induce ((X' : Set V)ᶜ)).toHom).support := hv
      rw [Walk.support_map, List.mem_map] at hvm; obtain ⟨⟨w, hw⟩, _, rfl⟩ := hvm; exact hw
    have hx_mem : x ∈ cG.support := by
      by_contra hx_not
      refine hXfvs _ (isCycle_induce hcG fun v hv hvX ↦ ?_)
      exact hnot_X' v hv (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨fun h ↦ hx_not (h ▸ hv), hvX⟩))
    have hy_mem : y ∈ cG.support := by
      obtain ⟨q⟩ := hxy_reach
      have hwalk : ∀ {a b : D2} (r : (G.induce D2).Walk a b),
          a.1 ∈ cG.support → b.1 ∈ cG.support := fun r ha ↦ by
        induction r with
        | nil => exact ha
        | @cons u₁ _ _ hadj r' ih =>
          exact ih (mem_support_of_adj_of_isCycle_of_degree_eq_two hcG ha u₁.2 hadj)
      exact hwalk q hx_mem
    exact hnot_X' z (mem_support_of_adj_of_isCycle_of_degree_eq_two hcG hy_mem hy2 hyz)
      (Finset.mem_insert_self z _)
  have hX'_le : (X'.card : ℕ∞) ≤ G.feedbackVertexNum :=
    (Nat.cast_le.mpr ((Finset.card_insert_le z (X.erase x)).trans_eq
      (Finset.card_erase_add_one hxX))).trans_eq hXcard
  have hX'_Good : X' ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hX'_fvs,
    le_antisymm hX'_le (by simpa [Set.encard_coe_eq_coe_finsetCard] using
      hX'_fvs.feedbackVertexNum_le)⟩
  have hsub : X'.filter (fun v ↦ G.degree v < 3) ⊆
      (X.filter (fun v ↦ G.degree v < 3)).erase x := fun v hv ↦ by
    obtain ⟨hvX', hvdeg⟩ := Finset.mem_filter.mp hv
    rcases Finset.mem_insert.mp hvX' with rfl | hv_er
    · omega
    · obtain ⟨hvx, hvX⟩ := Finset.mem_erase.mp hv_er
      exact Finset.mem_erase.mpr ⟨hvx, Finset.mem_filter.mpr ⟨hvX, hvdeg⟩⟩
  exact (hXmin X' hX'_Good).not_gt (lt_of_le_of_lt (Finset.card_le_card hsub)
    (Finset.card_erase_lt_of_mem (Finset.mem_filter.mpr ⟨hxX, hlt3⟩)))

end MinFeedbackDegreeThree

/-! ### 3. Two-Core, Feedback Set `X`, Geodesic Hull `T`, and Junction Set `M` -/

section TwoCoreBasic

variable {V : Type*}

/-- The *2-core* vertex set of a simple graph `G`: the union of all subsets `U ⊆ V` in which every
vertex `u ∈ U` has at least `2` neighbors inside `U`. -/
def twoCoreSet (G : SimpleGraph V) : Set V :=
  {v : V | ∃ U : Set V, v ∈ U ∧ ∀ u ∈ U, 2 ≤ (G.neighborSet u ∩ U).ncard}

/-- Definitional expansion of `twoCoreSet`. -/
theorem twoCoreSet_def (G : SimpleGraph V) :
    twoCoreSet G = {v : V | ∃ U : Set V, v ∈ U ∧ ∀ u ∈ U, 2 ≤ (G.neighborSet u ∩ U).ncard} := by
  rfl

@[simp] theorem mem_twoCoreSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ twoCoreSet G ↔ ∃ U : Set V, v ∈ U ∧ ∀ u ∈ U, 2 ≤ (G.neighborSet u ∩ U).ncard := by rfl

private lemma degree_induce_eq_ncard_inter (G : SimpleGraph V) (U : Set V) (u : U)
    [Fintype ((G.induce U).neighborSet u)] :
    (G.induce U).degree u = (G.neighborSet u.1 ∩ U).ncard := by
  rw [← ncard_neighborSet]
  have himg : Subtype.val '' ((G.induce U).neighborSet u) = G.neighborSet u.1 ∩ U := by
    ext w; simp only [Set.mem_image, mem_neighborSet, Subtype.exists, induce_adj, Set.mem_inter_iff]
    exact ⟨fun ⟨z, hzU, hzw, heq⟩ ↦ ⟨heq ▸ hzw, heq ▸ hzU⟩, fun ⟨huw, hwU⟩ ↦ ⟨w, hwU, huw, rfl⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]

variable [Finite V]

/-- Every vertex of `twoCoreSet G` has at least `2` neighbors in `twoCoreSet G`. -/
theorem two_le_ncard_neighborSet_inter_twoCoreSet {G : SimpleGraph V} {u : V}
    (hu : u ∈ twoCoreSet G) : 2 ≤ (G.neighborSet u ∩ twoCoreSet G).ncard := by
  obtain ⟨U, huU, hU⟩ := mem_twoCoreSet_iff.mp hu
  exact (hU u huU).trans (Set.ncard_le_ncard
    (fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, mem_twoCoreSet_iff.mpr ⟨U, hw2, hU⟩⟩) (Set.toFinite _))

/-- Every vertex of `twoCoreSet G` has degree at least `2` in `G.induce (twoCoreSet G)`. -/
theorem two_le_degree_induce_twoCoreSet {G : SimpleGraph V} (u : twoCoreSet G)
    [Fintype ((G.induce (twoCoreSet G)).neighborSet u)] :
    2 ≤ (G.induce (twoCoreSet G)).degree u := by
  rw [degree_induce_eq_ncard_inter]
  exact two_le_ncard_neighborSet_inter_twoCoreSet u.2

private lemma two_le_ncard_of_adj_ne {G : SimpleGraph V} {U : Set V} {u a b : V}
    (hua : G.Adj u a) (hub : G.Adj u b) (haU : a ∈ U) (hbU : b ∈ U) (hab : a ≠ b) :
    2 ≤ (G.neighborSet u ∩ U).ncard :=
  (Set.ncard_pair hab).symm.trans_le (Set.ncard_le_ncard (fun _ hx ↦
    (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ ⟨hua, haU⟩)
      (fun h ↦ Set.mem_singleton_iff.mp h ▸ ⟨hub, hbU⟩)) (Set.toFinite _))

/-- Every simple cycle `γ` of `G` has all its vertices inside `twoCoreSet G`. -/
theorem cycleVerts_subset_twoCoreSet {G : SimpleGraph V} (γ : G.SimpleCycle) :
    cycleVerts γ ⊆ twoCoreSet G := by
  obtain ⟨u₀, c, hc, rfl⟩ := γ.exists_ofWalk_eq; intro v hv
  refine mem_twoCoreSet_iff.mpr ⟨cycleVerts (SimpleCycle.ofWalk c hc), hv, fun u hu ↦ ?_⟩
  obtain ⟨a, b, hab, hua, hub, hac, hbc⟩ :=
    exists_two_adj_mem_support_of_isCycle hc ((mem_cycleVerts_ofWalk_iff c hc u).mp hu)
  exact two_le_ncard_of_adj_ne hua hub ((mem_cycleVerts_ofWalk_iff c hc a).mpr hac)
    ((mem_cycleVerts_ofWalk_iff c hc b).mpr hbc) hab

/-- Deleting `twoCoreSet G` leaves an acyclic induced subgraph. -/
theorem isFeedbackVertexSet_twoCoreSet (G : SimpleGraph V) :
    G.IsFeedbackVertexSet (twoCoreSet G) := by
  rw [isFeedbackVertexSet_iff]; intro u₀ c hc
  let cG := c.map (Embedding.induce ((twoCoreSet G)ᶜ)).toHom
  exact u₀.2 (cycleVerts_subset_twoCoreSet _
    ((mem_cycleVerts_ofWalk_iff cG (isCycle_map_induce hc) u₀.1).mpr cG.start_mem_support))

private lemma support_subset_twoCoreSet_of_isPath {G : SimpleGraph V} {a b : V}
    (ha : a ∈ twoCoreSet G) (hb : b ∈ twoCoreSet G) {p : G.Walk a b} (hp : p.IsPath) :
    ∀ w ∈ p.support, w ∈ twoCoreSet G := fun w hw ↦ by
  let U : Set V := twoCoreSet G ∪ {x : V | x ∈ p.support}
  have hK : ∀ u ∈ twoCoreSet G, 2 ≤ (G.neighborSet u ∩ U).ncard := fun u huK ↦
    (two_le_ncard_neighborSet_inter_twoCoreSet huK).trans
      (Set.ncard_le_ncard (fun _ ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩) (Set.toFinite _))
  refine mem_twoCoreSet_iff.mpr ⟨U, Or.inr hw, fun u hu ↦ ?_⟩
  rcases hu with huK | hup
  · exact hK u huK
  · by_cases hua : u = a
    · exact hua ▸ hK a ha
    · by_cases hub : u = b
      · exact hub ▸ hK b hb
      · obtain ⟨i, rfl, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hup
        have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 ↦ hua (h0 ▸ p.getVert_zero)
        have hilt : i < p.length := lt_of_le_of_ne hile fun hlen ↦ hub (hlen ▸ p.getVert_length)
        have hadj₁ : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
          have h := p.adj_getVert_succ (by omega : i - 1 < p.length)
          rw [Nat.sub_add_cancel hi0] at h; exact h.symm
        have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
          have := hp.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
        exact two_le_ncard_of_adj_ne hadj₁ (p.adj_getVert_succ hilt)
          (Or.inr (p.getVert_mem_support _)) (Or.inr (p.getVert_mem_support _)) hne

end TwoCoreBasic

section TwoCoreAndJunctions

variable {V : Type*} [Fintype V]

/-- If `1 ≤ G.cyclomaticNumber`, `twoCoreSet G` is nonempty. -/
theorem twoCoreSet_nonempty {G : SimpleGraph V} [Fintype G.edgeSet]
    (hc : 1 ≤ G.cyclomaticNumber) : (twoCoreSet G).Nonempty := by
  have hnot_acyc : ¬ G.IsAcyclic := fun h ↦ by
    have := cyclomaticNumber_eq_zero_iff_isAcyclic.mpr h; omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  obtain ⟨u, c, hc_cyc⟩ := hnot_acyc
  obtain ⟨x, hx⟩ := cycleVerts_nonempty (SimpleCycle.ofWalk c hc_cyc)
  exact ⟨x, cycleVerts_subset_twoCoreSet _ hx⟩

/-- If `G` is connected and `1 ≤ G.cyclomaticNumber`, then `G.induce (twoCoreSet G)` is
connected. -/
theorem connected_induce_twoCoreSet {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 1 ≤ G.cyclomaticNumber) :
    (G.induce (twoCoreSet G)).Connected := by
  have : Nonempty (twoCoreSet G) := (twoCoreSet_nonempty hc).to_subtype
  refine Connected.mk fun a b ↦ ?_
  obtain ⟨p, hp⟩ := (hG a.1 b.1).exists_isPath
  exact ⟨p.induce (twoCoreSet G) (support_subset_twoCoreSet_of_isPath a.2 b.2 hp)⟩

/-- Each connected component `C` of `G.induce (twoCoreSet G)ᶜ` has a unique edge in `G` to
`twoCoreSet G` when `G` is connected and `1 ≤ G.cyclomaticNumber`. -/
theorem existsUnique_cross_edge_twoCoreSet_compl {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 1 ≤ G.cyclomaticNumber)
    (C : (G.induce (twoCoreSet G)ᶜ).ConnectedComponent) :
    ∃! p : V × V, p.1 ∈ Subtype.val '' C.supp ∧ p.2 ∈ twoCoreSet G ∧ G.Adj p.1 p.2 := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp; obtain ⟨k₀, hk₀⟩ := twoCoreSet_nonempty hc
  obtain ⟨w₀⟩ := hG u₀.1 k₀
  have hk₀_not : k₀ ∉ (Subtype.val '' C.supp : Set V) := by rintro ⟨⟨z, hz⟩, _, rfl⟩; exact hz hk₀
  obtain ⟨y, hyC, z, hzC, hyz⟩ :=
    exists_adj_mem_notMem_of_walk (S := Subtype.val '' C.supp) w₀ ⟨u₀, hu₀, rfl⟩ hk₀_not
  have hzK : z ∈ twoCoreSet G := by
    by_contra hz_not; obtain ⟨y', hy'C, rfl⟩ := hyC
    exact hzC ⟨⟨z, hz_not⟩, C.mem_supp_of_adj_mem_supp hy'C hyz, rfl⟩
  refine ⟨(y, z), ⟨hyC, hzK, hyz⟩, ?_⟩
  rintro ⟨y', z'⟩ ⟨hy'C, hz'K, hy'z'⟩; by_contra hne
  obtain ⟨u₁, hu₁C, rfl⟩ := hy'C; obtain ⟨u₂, hu₂C, rfl⟩ := hyC
  obtain ⟨q, hq⟩ := (ConnectedComponent.exact (hu₁C.trans hu₂C.symm)).exists_isPath
  let U : Set V := twoCoreSet G ∪ {x : V | ∃ hx : x ∉ twoCoreSet G, ⟨x, hx⟩ ∈ q.support}
  refine u₁.2 (mem_twoCoreSet_iff.mpr ⟨U, Or.inr ⟨u₁.2, q.start_mem_support⟩, fun w hw ↦ ?_⟩)
  rcases hw with hwK | ⟨hwK, hwq⟩
  · exact (two_le_ncard_neighborSet_inter_twoCoreSet hwK).trans
      (Set.ncard_le_ncard (fun _ ⟨h1, h2⟩ ↦ ⟨h1, Or.inl h2⟩) (Set.toFinite _))
  · by_cases h12 : u₁ = u₂
    · subst h12
      have hqnil : q = .nil := by
        cases q with
        | nil => rfl
        | cons hadj r => exact (((Walk.cons_isPath_iff hadj r).mp hq).2 r.end_mem_support).elim
      rw [hqnil, Walk.support_nil, List.mem_singleton] at hwq
      have hw_eq : w = u₁.1 := congrArg Subtype.val hwq; subst hw_eq
      exact two_le_ncard_of_adj_ne hy'z' hyz (Or.inl hz'K) (Or.inl hzK)
        (fun h ↦ hne (Prod.ext rfl h))
    · have hpos : 0 < q.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne h12)
      obtain ⟨i, hi_eq, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hwq
      have hw_eq : w = (q.getVert i).1 := (congrArg Subtype.val hi_eq).symm; subst hw_eq
      by_cases hi0 : i = 0
      · subst hi0; rw [show (q.getVert 0).1 = u₁.1 from congrArg Subtype.val q.getVert_zero]
        have hadjb : G.Adj u₁.1 (q.getVert 1).1 := by
          simpa [q.getVert_zero] using q.adj_getVert_succ hpos
        exact two_le_ncard_of_adj_ne hy'z' hadjb (Or.inl hz'K)
          (Or.inr ⟨(q.getVert 1).2, q.getVert_mem_support 1⟩) (fun h ↦ (q.getVert 1).2 (h ▸ hz'K))
      · by_cases hilen : i = q.length
        · subst hilen
          rw [show (q.getVert q.length).1 = u₂.1 from congrArg Subtype.val q.getVert_length]
          have hadjb : G.Adj u₂.1 (q.getVert (q.length - 1)).1 := by
            have h := q.adj_getVert_succ (by omega : q.length - 1 < q.length)
            rw [Nat.sub_add_cancel hpos, q.getVert_length] at h; exact h.symm
          exact two_le_ncard_of_adj_ne hyz hadjb (Or.inl hzK)
            (Or.inr ⟨(q.getVert (q.length - 1)).2, q.getVert_mem_support _⟩)
            (fun h ↦ (q.getVert (q.length - 1)).2 (h ▸ hzK))
        · have hi_pos : 0 < i := Nat.pos_of_ne_zero hi0
          have hi_lt : i < q.length := lt_of_le_of_ne hile hilen
          have hadj₁ : G.Adj (q.getVert i).1 (q.getVert (i - 1)).1 := by
            have h := q.adj_getVert_succ (by omega : i - 1 < q.length)
            rw [Nat.sub_add_cancel hi_pos] at h; exact h.symm
          have hneb : (q.getVert (i - 1)).1 ≠ (q.getVert (i + 1)).1 := fun heq ↦ by
            have := hq.getVert_injOn (by simp; omega) (by simp; omega) (Subtype.ext heq); omega
          exact two_le_ncard_of_adj_ne hadj₁ (q.adj_getVert_succ hi_lt)
            (Or.inr ⟨(q.getVert (i - 1)).2, q.getVert_mem_support _⟩)
            (Or.inr ⟨(q.getVert (i + 1)).2, q.getVert_mem_support _⟩) hneb

/-- Number of edges of `G` with both endpoints in `S` equals `(G.induce S).edgeFinset.card`. -/
theorem card_edgeFinset_induce_eq_filter [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (S : Set V) [DecidablePred (· ∈ S)] [Fintype (G.induce S).edgeSet] :
    (G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card = (G.induce S).edgeFinset.card := by
  refine (Finset.card_bij (fun e _ ↦ e.map Subtype.val) (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)).symm
  · induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a.1 b.1 := mem_edgeFinset.mp he
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hab,
        fun v hv ↦ (Sym2.mem_iff.mp hv).elim (fun h ↦ h ▸ a.2) (fun h ↦ h ▸ b.2)⟩
  · obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ a b =>
      have hab : (G.induce S).Adj ⟨a, hall a (Sym2.mem_mk_left a b)⟩
          ⟨b, hall b (Sym2.mem_mk_right a b)⟩ := mem_edgeFinset.mp heG
      exact ⟨s(⟨a, _⟩, ⟨b, _⟩), mem_edgeFinset.mpr hab, rfl⟩

/-- Inducing on `twoCoreSet G` preserves the cyclomatic number when `G` is connected and
`1 ≤ G.cyclomaticNumber`. -/
private lemma cyclomaticNumber_induce_twoCoreSet {G : SimpleGraph V} [Fintype G.edgeSet]
    [Fintype (twoCoreSet G)] [Fintype (G.induce (twoCoreSet G)).edgeSet]
    (hG : G.Connected) (hc : 1 ≤ G.cyclomaticNumber) :
    (G.induce (twoCoreSet G)).cyclomaticNumber = G.cyclomaticNumber := by
  classical
  have hK_conn : (G.induce (twoCoreSet G)).Connected := connected_induce_twoCoreSet hG hc
  have hKc_euler : (G.induce (twoCoreSet G)ᶜ).edgeFinset.card +
      Nat.card (G.induce (twoCoreSet G)ᶜ).ConnectedComponent =
      Fintype.card ((twoCoreSet G)ᶜ : Set V) := by
    have h0 := cyclomaticNumber_eq_zero_iff_isAcyclic.mpr (isFeedbackVertexSet_twoCoreSet G)
    have hadd := (G.induce (twoCoreSet G)ᶜ).cyclomaticNumber_add_card_verts; omega
  let E_K := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ twoCoreSet G
  let E_Kc := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ (twoCoreSet G)ᶜ
  let E_cross := G.edgeFinset.filter fun e ↦ ∃ u ∈ (twoCoreSet G)ᶜ, ∃ k ∈ twoCoreSet G, e = s(u, k)
  have hpart : G.edgeFinset = E_K ∪ (E_Kc ∪ E_cross) := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter, E_K, E_Kc, E_cross]
    refine ⟨fun he ↦ ?_, fun h ↦ by rcases h with ⟨he, _⟩ | (⟨he, _⟩ | ⟨he, _⟩) <;> exact he⟩
    induction e using Sym2.ind with | _ a b =>
      by_cases ha : a ∈ twoCoreSet G <;> by_cases hb : b ∈ twoCoreSet G
      · exact Or.inl ⟨he, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)⟩
      · exact Or.inr (Or.inr ⟨he, b, hb, a, ha, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨he, a, ha, b, hb, rfl⟩)
      · exact Or.inr (Or.inl ⟨he, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)⟩)
  have hd1 : Disjoint E_Kc E_cross := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    obtain ⟨_, u, _, k, hk, rfl⟩ := Finset.mem_filter.mp he2
    exact (Finset.mem_filter.mp he1).2 k (Sym2.mem_mk_right u k) hk
  have hd2 : Disjoint E_K (E_Kc ∪ E_cross) := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    rcases Finset.mem_union.mp he2 with he_kc | he_cr
    · induction e using Sym2.ind with | _ a b =>
        exact (Finset.mem_filter.mp he_kc).2 a (Sym2.mem_mk_left a b)
          ((Finset.mem_filter.mp he1).2 a (Sym2.mem_mk_left a b))
    · obtain ⟨_, u, hu, k, _, rfl⟩ := Finset.mem_filter.mp he_cr
      exact hu ((Finset.mem_filter.mp he1).2 u (Sym2.mem_mk_left u k))
  have hcard_cross : E_cross.card = Nat.card (G.induce (twoCoreSet G)ᶜ).ConnectedComponent := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine (Finset.card_bij
      (fun (C : (G.induce (twoCoreSet G)ᶜ).ConnectedComponent) _ ↦
        let p := (existsUnique_cross_edge_twoCoreSet_compl hG hc C).choose; s(p.1, p.2))
      (fun C _ ↦ ?_) (fun C₁ _ C₂ _ heq ↦ ?_) (fun e he ↦ ?_)).symm
    · obtain ⟨⟨⟨u, _, hu_eq⟩, hkK, hadj⟩, -⟩ :=
        (existsUnique_cross_edge_twoCoreSet_compl hG hc C).choose_spec
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj, _, hu_eq ▸ u.2, _, hkK, rfl⟩
    · obtain ⟨⟨⟨u₁, hu₁C, hu₁eq⟩, hk₁K, _⟩, -⟩ :=
        (existsUnique_cross_edge_twoCoreSet_compl hG hc C₁).choose_spec
      obtain ⟨⟨⟨u₂, hu₂C, hu₂eq⟩, hk₂K, _⟩, -⟩ :=
        (existsUnique_cross_edge_twoCoreSet_compl hG hc C₂).choose_spec
      rcases Sym2.eq_iff.mp heq with ⟨hp1, _⟩ | ⟨hp12, _⟩
      · exact hu₁C.symm.trans ((Subtype.ext (hu₁eq.trans (hp1.trans hu₂eq.symm))) ▸ hu₂C)
      · exact (u₁.2 (hu₁eq ▸ hp12 ▸ hk₂K)).elim
    · obtain ⟨heG, u, huKc, k, hkK, rfl⟩ := Finset.mem_filter.mp he
      let C := (G.induce (twoCoreSet G)ᶜ).connectedComponentMk ⟨u, huKc⟩
      have huniq := (existsUnique_cross_edge_twoCoreSet_compl hG hc C).choose_spec.2
        (u, k) ⟨⟨⟨u, huKc⟩, rfl, rfl⟩, hkK, mem_edgeFinset.mp heG⟩
      exact ⟨C, Finset.mem_univ _, by dsimp only; rw [← huniq]⟩
  have hEK : E_K.card = (G.induce (twoCoreSet G)).edgeFinset.card := by
    convert card_edgeFinset_induce_eq_filter G (twoCoreSet G)
  have hEKc : E_Kc.card = (G.induce (twoCoreSet G)ᶜ).edgeFinset.card := by
    convert card_edgeFinset_induce_eq_filter G (twoCoreSet G)ᶜ
  have hedge_sum : G.edgeFinset.card =
      (G.induce (twoCoreSet G)).edgeFinset.card + Fintype.card ((twoCoreSet G)ᶜ : Set V) := by
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      hEK, hEKc, hcard_cross, hKc_euler]
  have hvert_sum : Fintype.card V =
      Fintype.card (twoCoreSet G) + Fintype.card ((twoCoreSet G)ᶜ : Set V) := by
    rw [Fintype.card_of_subtype (twoCoreSet G).toFinset (by simp),
      Fintype.card_of_subtype ((twoCoreSet G)ᶜ).toFinset (by simp), Set.toFinset_compl,
      Finset.card_add_card_compl]
  have := hG.cyclomaticNumber_add_card_verts
  have := hK_conn.cyclomaticNumber_add_card_verts; omega

/-- When `G` is connected and `2 ≤ G.cyclomaticNumber`, `G.induce (twoCoreSet G)` is not
isomorphic to any cycle graph `cycleGraph n` (`3 ≤ n`). -/
theorem not_iso_cycleGraph_induce_twoCoreSet {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    ¬ ∃ n, 3 ≤ n ∧ Nonempty (G.induce (twoCoreSet G) ≃g cycleGraph n) := fun hex ↦ by
  classical
  obtain ⟨hconn, hreg⟩ := connected_and_isRegularOfDegree_two_iff_nonempty_iso_cycleGraph.mpr hex
  have hsum := (G.induce (twoCoreSet G)).sum_degrees_eq_twice_card_edges
  have hdeg_sum : ∑ v : twoCoreSet G, (G.induce (twoCoreSet G)).degree v =
      2 * Fintype.card (twoCoreSet G) :=
    (Finset.sum_congr rfl fun v _ ↦ hreg v).trans (by simp [mul_comm])
  have := cyclomaticNumber_induce_twoCoreSet hG (by omega)
  have := hconn.cyclomaticNumber_add_card_verts; omega

private lemma exists_fvsSetX {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    ∃ X : Finset V, (X : Set V) ⊆ twoCoreSet G ∧
      G.IsFeedbackVertexSet (X : Set V) ∧ X.Nonempty ∧
      ∀ x ∈ X, 3 ≤ (G.neighborSet x ∩ twoCoreSet G).ncard := by
  classical
  obtain ⟨X₀, hX₀_fvs, _, hX₀_deg⟩ :=
    exists_min_feedbackVertexSet_degree_ge_three (connected_induce_twoCoreSet hG (by omega))
      (fun u ↦ by have := two_le_degree_induce_twoCoreSet u; omega)
      (not_iso_cycleGraph_induce_twoCoreSet hG hc)
  let X : Finset V := X₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hX_sub : (X : Set V) ⊆ twoCoreSet G := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx; exact u.2
  have hX_fvs : G.IsFeedbackVertexSet (X : Set V) := by
    rw [isFeedbackVertexSet_iff]; intro u₀ c hc_ind
    let fX : G.induce ((X : Set V)ᶜ) →g G := (Embedding.induce ((X : Set V)ᶜ)).toHom
    let cG := c.map fX; have hcG : cG.IsCycle := isCycle_map_induce hc_ind
    have hK_mem : ∀ w ∈ cG.support, w ∈ twoCoreSet G := fun w hw ↦
      cycleVerts_subset_twoCoreSet (SimpleCycle.ofWalk cG hcG)
        ((mem_cycleVerts_ofWalk_iff cG hcG w).mpr hw)
    let cK := cG.induce (twoCoreSet G) hK_mem
    refine hX₀_fvs _ (isCycle_induce (isCycle_induce hcG hK_mem) fun u hu huX₀ ↦ ?_)
    have hsup : (cK.map (Embedding.induce (twoCoreSet G)).toHom).support = cG.support :=
      congrArg Walk.support (cG.map_induce hK_mem)
    have hu_cG : u.1 ∈ (c.map fX).support := by
      change u.1 ∈ cG.support; rw [← hsup, Walk.support_map]; exact List.mem_map_of_mem hu
    rw [Walk.support_map, List.mem_map] at hu_cG
    obtain ⟨⟨w, hw⟩, _, heq⟩ := hu_cG; change w = u.1 at heq
    exact hw (heq ▸ Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨u, huX₀, rfl⟩))
  have hX_ne : X.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := cyclomaticNumber_eq_zero_iff_isAcyclic.mpr
      (isFeedbackVertexSet_empty.mp (by simpa [hemp] using hX_fvs)); omega
  refine ⟨X, hX_sub, hX_fvs, hX_ne, fun x hx ↦ ?_⟩
  obtain ⟨u, huX₀, rfl⟩ := Finset.mem_map.mp hx
  have h3 := hX₀_deg u huX₀; rwa [degree_induce_eq_ncard_inter] at h3

/-- Chosen feedback vertex set `X` of `G` inside `twoCoreSet G` whose vertices all have degree at
least `3` in `G.induce (twoCoreSet G)`. -/
noncomputable def fvsSetX {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) : Finset V :=
  (exists_fvsSetX hG hc).choose

theorem fvsSetX_subset_twoCoreSet {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (fvsSetX hG hc : Set V) ⊆ twoCoreSet G := (exists_fvsSetX hG hc).choose_spec.1

theorem isFeedbackVertexSet_fvsSetX {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    G.IsFeedbackVertexSet (fvsSetX hG hc : Set V) := (exists_fvsSetX hG hc).choose_spec.2.1

theorem fvsSetX_nonempty {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (fvsSetX hG hc).Nonempty := (exists_fvsSetX hG hc).choose_spec.2.2.1

theorem three_le_ncard_neighborSet_inter_twoCoreSet_of_mem_fvsSetX {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber)
    {x : V} (hx : x ∈ fvsSetX hG hc) :
    3 ≤ (G.neighborSet x ∩ twoCoreSet G).ncard :=
  (exists_fvsSetX hG hc).choose_spec.2.2.2 x hx

theorem three_le_degree_twoCoreSet_of_mem_fvsSetX {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) {x : V} (hx : x ∈ fvsSetX hG hc)
    (hxK : x ∈ twoCoreSet G) [Fintype ((G.induce (twoCoreSet G)).neighborSet ⟨x, hxK⟩)] :
    3 ≤ (G.induce (twoCoreSet G)).degree ⟨x, hxK⟩ := by
  rw [degree_induce_eq_ncard_inter]
  exact three_le_ncard_neighborSet_inter_twoCoreSet_of_mem_fvsSetX hG hc hx

/-- The union `T = ⋃_i V(T_i)` of the minimal subtrees in `G \ X` spanning the neighbors of `X` in
each connected component of `G \ X`. -/
noncomputable def hullSetT {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) : Set V :=
  let X := fvsSetX hG hc; let Xc : Set V := (X : Set V)ᶜ
  {w : V | ∃ (hw : w ∈ Xc) (a b : Xc), (∃ x ∈ X, G.Adj a.1 x) ∧ (∃ y ∈ X, G.Adj b.1 y) ∧
    ∃ p : (G.induce Xc).Walk a b, p.IsPath ∧ ⟨w, hw⟩ ∈ p.support}

theorem mem_hullSetT_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) {w : V} :
    w ∈ hullSetT hG hc ↔ ∃ (hw : w ∈ ((fvsSetX hG hc : Set V)ᶜ : Set V))
      (a b : ((fvsSetX hG hc : Set V)ᶜ : Set V)),
      (∃ x ∈ fvsSetX hG hc, G.Adj a.1 x) ∧ (∃ y ∈ fvsSetX hG hc, G.Adj b.1 y) ∧
      ∃ p : (G.induce (fvsSetX hG hc : Set V)ᶜ).Walk a b, p.IsPath ∧ ⟨w, hw⟩ ∈ p.support := by
  rfl

theorem hullSetT_subset_compl_fvsSetX {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    hullSetT hG hc ⊆ (fvsSetX hG hc : Set V)ᶜ := fun _ ⟨hw, _⟩ ↦ hw

/-- Every vertex outside `fvsSetX hG hc` adjacent to a vertex of `fvsSetX hG hc` belongs to
`hullSetT hG hc`. -/
theorem mem_hullSetT_of_adj_fvsSetX {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) {u x : V}
    (hu : u ∉ fvsSetX hG hc) (hx : x ∈ fvsSetX hG hc) (hadj : G.Adj u x) :
    u ∈ hullSetT hG hc :=
  ⟨hu, ⟨u, hu⟩, ⟨u, hu⟩, ⟨x, hx, hadj⟩, ⟨x, hx, hadj⟩, .nil, Walk.IsPath.nil,
    Walk.start_mem_support _⟩

private lemma isPath_append_of_isAcyclic {W : Type*} {F : SimpleGraph W} (hF : F.IsAcyclic)
    {a b c : W} {p : F.Walk a b} {q : F.Walk b c}
    (hp : p.IsPath) (hq : q.IsPath) (hn : ¬ q.Nil) (hsnd : q.snd ∉ p.support) :
    (p.append q).IsPath := by
  classical
  rw [Walk.isPath_def, Walk.support_append]
  refine List.nodup_append.mpr ⟨hp.support_nodup, hq.support_nodup.tail, ?_⟩
  rintro w hwp _ hwq rfl
  have hwb : w ≠ b := fun h ↦ hq.start_notMem_tail_support (h ▸ hwq)
  have hwq_s : w ∈ q.support := List.mem_of_mem_tail hwq
  let p' : F.Walk b w := (p.dropUntil w hwp).reverse
  let q' : F.Walk b w := q.takeUntil w hwq_s
  have hsnd_not : q.snd ∉ p'.support := fun hm ↦ by
    dsimp only [p'] at hm; rw [Walk.support_reverse, List.mem_reverse] at hm
    exact hsnd (Walk.support_dropUntil_subset_support p hwp hm)
  have hsnd_mem : q.snd ∈ q'.support := by
    have hspec : q'.append (q.dropUntil w hwq_s) = q := Walk.take_spec q hwq_s
    rcases hq'_eq : q' with _ | ⟨_, r'⟩
    · exact (hwb rfl).elim
    · rw [← hspec, hq'_eq, Walk.cons_append, Walk.snd_cons]
      exact List.mem_cons_of_mem _ (Walk.start_mem_support r')
  have heq : p' = q' := congrArg Subtype.val
    ((hF.subsingleton_path b w).elim ⟨p', (hp.dropUntil hwp).reverse⟩ ⟨q', hq.takeUntil hwq_s⟩)
  exact hsnd_not (heq ▸ hsnd_mem)

private lemma exists_branch_avoiding_of_mem_path {W : Type*} {F : SimpleGraph W}
    {P : W → Prop} {a b u m : W} (ha : P a) (hb : P b)
    {p : F.Walk a b} (hp : p.IsPath) (hu : u ∈ p.support) (hm : m ≠ u) :
    ∃ c : W, P c ∧ ∃ r : F.Walk c u, r.IsPath ∧ m ∉ r.support := by
  classical
  let s := p.takeUntil u hu; let t := p.dropUntil u hu
  by_cases hms : m ∈ s.support
  · refine ⟨b, hb, t.reverse, (hp.dropUntil hu).reverse, fun hmt ↦ ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hmt
    have hnd : (s.append t).support.Nodup := by rw [Walk.take_spec]; exact hp.support_nodup
    rw [Walk.support_append] at hnd
    have hmt_tail : m ∈ t.support.tail := by
      revert hmt; generalize t = t'; intro hmt
      cases t' with
      | nil => exact (hm (List.mem_singleton.mp hmt)).elim
      | cons _ _ => exact (List.mem_cons.mp hmt).resolve_left hm
    exact (List.nodup_append.mp hnd).2.2 m hms m hmt_tail rfl
  · exact ⟨a, ha, s, hp.takeUntil hu, hms⟩

/-- `hullSetT hG hc` is geodesically convex inside `G \ X`: every simple path in `G \ X` between two
vertices of `hullSetT hG hc` lies entirely in `hullSetT hG hc`. -/
theorem mem_hullSetT_of_isPath {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber)
    {u₁ u₂ : ((fvsSetX hG hc : Set V)ᶜ : Set V)}
    (hu₁ : u₁.1 ∈ hullSetT hG hc) (hu₂ : u₂.1 ∈ hullSetT hG hc)
    {q : (G.induce (fvsSetX hG hc : Set V)ᶜ).Walk u₁ u₂} (hq : q.IsPath)
    {z : ((fvsSetX hG hc : Set V)ᶜ : Set V)} (hz : z ∈ q.support) :
    z.1 ∈ hullSetT hG hc := by
  by_cases h12 : u₁ = u₂
  · subst h12
    have hqnil : q = .nil := by
      cases q with
      | nil => rfl
      | cons hadj r => exact (((Walk.cons_isPath_iff hadj r).mp hq).2 r.end_mem_support).elim
    rw [hqnil, Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hu₁
  · have hF : (G.induce (fvsSetX hG hc : Set V)ᶜ).IsAcyclic := isFeedbackVertexSet_fvsSetX hG hc
    have hnq : ¬ q.Nil := Walk.not_nil_of_ne h12
    obtain ⟨_, a₁, b₁, ha₁, hb₁, p₁, hp₁, hu₁p⟩ := (mem_hullSetT_iff hG hc).mp hu₁
    obtain ⟨c₁, hc₁, r₁, hr₁, hsnd1_not⟩ :=
      exists_branch_avoiding_of_mem_path (P := fun v ↦ ∃ x ∈ fvsSetX hG hc, G.Adj v.1 x)
        ha₁ hb₁ hp₁ hu₁p (q.adj_snd hnq).ne.symm
    let P₁ := r₁.append q
    have hP₁ : P₁.IsPath := isPath_append_of_isAcyclic hF hr₁ hq hnq hsnd1_not
    have hnP₁_rev : ¬ P₁.reverse.Nil := by
      rw [Walk.not_nil_iff_lt_length, Walk.length_reverse]
      have := Walk.not_nil_iff_lt_length.mp hnq; dsimp only [P₁]; rw [Walk.length_append]; omega
    obtain ⟨_, a₂, b₂, ha₂, hb₂, p₂, hp₂, hu₂p⟩ := (mem_hullSetT_iff hG hc).mp hu₂
    obtain ⟨c₂, hc₂, r₂, hr₂, hsnd2_not⟩ :=
      exists_branch_avoiding_of_mem_path (P := fun v ↦ ∃ x ∈ fvsSetX hG hc, G.Adj v.1 x)
        ha₂ hb₂ hp₂ hu₂p (P₁.reverse.adj_snd hnP₁_rev).ne.symm
    let P₂ := r₂.append P₁.reverse
    have hP₂ : P₂.IsPath := isPath_append_of_isAcyclic hF hr₂ hP₁.reverse hnP₁_rev hsnd2_not
    have hzP₂ : z ∈ P₂.support := Walk.support_subset_support_append_right r₂ P₁.reverse
      (by rw [Walk.support_reverse, List.mem_reverse]
          exact Walk.support_subset_support_append_right r₁ q hz)
    exact (mem_hullSetT_iff hG hc).mpr ⟨z.2, c₂, c₁, hc₂, hc₁, P₂, hP₂, hzP₂⟩

/-- From any vertex `z ∈ hullSetT hG hc` and any vertex `m ∉ fvsSetX hG hc` with `m ≠ z`, there is a
walk in `G` from `z` to some `x ∈ fvsSetX hG hc` avoiding `m`. -/
theorem exists_walk_to_fvsSetX_avoiding {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber)
    {z m : V} (hz : z ∈ hullSetT hG hc) (hmX : m ∉ fvsSetX hG hc) (hmz : m ≠ z) :
    ∃ x ∈ fvsSetX hG hc, ∃ w : G.Walk z x, m ∉ w.support := by
  obtain ⟨hzX, a, b, ha, hb, p, hp, hzp⟩ := (mem_hullSetT_iff hG hc).mp hz
  obtain ⟨c, ⟨x, hxX, hcx⟩, r, _, hmr⟩ :=
    exists_branch_avoiding_of_mem_path (P := fun v ↦ ∃ x ∈ fvsSetX hG hc, G.Adj v.1 x)
      ha hb hp hzp (fun h : (⟨m, hmX⟩ : ((fvsSetX hG hc : Set V)ᶜ : Set V)) = ⟨z, hzX⟩ ↦
        hmz (congrArg Subtype.val h))
  let f : G.induce ((fvsSetX hG hc : Set V)ᶜ) →g G :=
    (Embedding.induce ((fvsSetX hG hc : Set V)ᶜ)).toHom
  have hcx' : G.Adj (f c) x := hcx
  let w : G.Walk (f ⟨z, hzX⟩) x := (r.reverse.map f).concat hcx'
  have hmw_not : m ∉ w.support := fun hmw ↦ by
    dsimp only [w] at hmw
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmw
    rcases hmw with hmw1 | rfl
    · rw [Walk.support_map, List.mem_map] at hmw1; obtain ⟨u, hur, hu_eq⟩ := hmw1
      rw [Walk.support_reverse, List.mem_reverse] at hur
      exact hmr ((Subtype.ext (by exact hu_eq) : u = ⟨m, hmX⟩) ▸ hur)
    · exact hmX hxX
  exact ⟨x, hxX, w, hmw_not⟩

/-- The junction feedback vertex set `M = X ∪ ⋃_i M_i`, consisting of `fvsSetX hG hc` together with
all vertices of `hullSetT hG hc` having at least `3` neighbors in `hullSetT hG hc ∪ fvsSetX hG hc`.
-/
noncomputable def junctionSetM {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) : Finset V := by
  classical
  exact fvsSetX hG hc ∪ (Set.toFinite {w : V | w ∈ hullSetT hG hc ∧
    3 ≤ (G.neighborSet w ∩ (hullSetT hG hc ∪ (fvsSetX hG hc : Set V))).ncard}).toFinset

@[simp] theorem mem_junctionSetM_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) {w : V} :
    w ∈ junctionSetM hG hc ↔ w ∈ fvsSetX hG hc ∨ (w ∈ hullSetT hG hc ∧
      3 ≤ (G.neighborSet w ∩ (hullSetT hG hc ∪ (fvsSetX hG hc : Set V))).ncard) := by
  classical
  simp [junctionSetM]

theorem fvsSetX_subset_junctionSetM {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    fvsSetX hG hc ⊆ junctionSetM hG hc := fun _ hx ↦ (mem_junctionSetM_iff hG hc).mpr (Or.inl hx)

theorem isFeedbackVertexSet_junctionSetM {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    G.IsFeedbackVertexSet (junctionSetM hG hc : Set V) :=
  (isFeedbackVertexSet_fvsSetX hG hc).subset
    (Finset.coe_subset.mpr (fvsSetX_subset_junctionSetM hG hc))

theorem junctionSetM_nonempty {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) : (junctionSetM hG hc).Nonempty :=
  (fvsSetX_nonempty hG hc).mono (fvsSetX_subset_junctionSetM hG hc)

/-- Every vertex of `junctionSetM hG hc` has degree at least `3` in `G`. -/
theorem three_le_degree_of_mem_junctionSetM {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) {m : V} [Fintype (G.neighborSet m)]
    (hm : m ∈ junctionSetM hG hc) :
    3 ≤ G.degree m := by
  rw [← ncard_neighborSet]
  rcases (mem_junctionSetM_iff hG hc).mp hm with hmX | ⟨_, hcard3⟩
  · exact (three_le_ncard_neighborSet_inter_twoCoreSet_of_mem_fvsSetX hG hc hmX).trans
      (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))
  · exact hcard3.trans (Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _))

end TwoCoreAndJunctions

end Papers.arxiv_2111_07845

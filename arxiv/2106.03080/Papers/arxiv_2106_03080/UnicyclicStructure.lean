module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Jannesari, "On minimal doubly
   resolving sets in graphs", arXiv:2106.03080 (arXiv:2106.03080v2),
   https://arxiv.org/abs/2106.03080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2106_03080.BoundsAndTwins

import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Leaf Bounds, Tree Doubly Bases, and Unicyclic Cycle--Branch Structure

This module formalizes the leaf lower bound on the doubly resolving number, the characterization of
doubly bases of trees, and the cycle--branch decomposition of unicyclic graphs from Mohsen
Jannesari, *On doubly resolving sets in graphs* (`arXiv:2106.03080v2`), on top of the canonical
`PaperLib` carriers `SimpleGraph.leaves`, `SimpleGraph.DoublyResolves`,
`SimpleGraph.IsDoublyResolvingSet`, `SimpleGraph.doublyMetricDim`, and
`SimpleGraph.IsDoublyResolvingBasis`:

1. **Leaves and doubly bases of trees** (``, ``): forced
   membership of degree-`1` vertices in doubly resolving sets and doubly bases, the lower bound
   $l(G) \le \psi(G)$ (`card_leaves_le_doublyMetricDim`), geodesic leaf extensions
   (`exists_leaf_dist_eq_add_of_isTree`), and uniqueness of `(G.leaves : Set V)` as the doubly
   basis of any finite tree (`isDoublyResolvingBasis_iff_eq_leaves_of_isTree`).
2. **Unicyclic cycle--branch decomposition** (Section 4 preliminaries): equality of `cycleVerts G`
   with the unique cycle support (`cycleVerts_eq_of_isCycle`), chordlessness and isomorphism
   `uniqueCycleSubgraph G ≃g cycleGraph (cycleOrder G)`
   (`nonempty_uniqueCycleSubgraph_iso_cycleGraph`), isometricity (`dist_uniqueCycleSubgraph`),
   unique cycle-root assignment (`existsUnique_mem_cycleVerts_and_mem_cycleBranchVerts`), bridge
   distance decomposition (`dist_eq_add_of_mem_cycleBranch_of_notMem`), tree structure and
   isometricity of rooted branches (`isTree_cycleBranchTree`, `dist_cycleBranchTree`), and leaf
   existence in nontrivial branches (`exists_mem_cycleBranchVerts_mem_leaves_dist_eq_add`,
   `exists_mem_cycleBranchVerts_mem_leaves`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03080

open SimpleGraph

/-! ### 1. Leaves and Doubly Bases of Trees -/

section LeavesAndTrees

variable {V : Type*}

private lemma dist_eq_dist_add_one_of_degree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {v u : V} (hv : G.degree v = 1) (hvu : G.Adj v u)
    {w : V} (hwv : w ≠ v) : G.dist v w = G.dist u w + 1 := by
  obtain ⟨_, _, huniq⟩ := (isPendant_iff.mpr hv).existsUnique_adj
  obtain ⟨p, _, hp_len⟩ := hconn.exists_path_of_dist v w
  cases p with
  | nil => exact (hwv rfl).elim
  | @cons _ z _ hvz q =>
    have hzu : z = u := (huniq z hvz).trans (huniq u hvu).symm
    subst hzu
    have hle : G.dist z w ≤ q.length := G.dist_le q
    have htri : G.dist v w ≤ G.dist v z + G.dist z w := hconn.dist_triangle
    have hvz1 : G.dist v z = 1 := dist_eq_one_iff_adj.mpr hvz
    rw [Walk.length_cons] at hp_len; omega

/-- Every vertex of degree `1` in a finite connected graph belongs to every doubly resolving set
of `G`. -/
theorem mem_of_isDoublyResolvingSet_of_degree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {v : V} (hv : G.degree v = 1) {W : Set V}
    (hW : G.IsDoublyResolvingSet W) : v ∈ W := by
  by_contra hvW
  obtain ⟨u, hvu, _⟩ := (isPendant_iff.mpr hv).existsUnique_adj
  refine not_isDoublyResolvingSet_of_forall_sub_eq hconn (u := u) (v := v) (c := 1)
    hvu.symm.ne ?_ hW
  intro w hw
  have hd := dist_eq_dist_add_one_of_degree_eq_one hconn hv hvu (fun h ↦ hvW (h ▸ hw))
  omega

/-- The set `(G.leaves : Set V)` of all leaves of a finite connected graph is contained in every
doubly resolving set of `G`. -/
theorem leaves_subset_of_isDoublyResolvingSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {W : Set V} (hW : G.IsDoublyResolvingSet W) :
    (G.leaves : Set V) ⊆ W :=
  fun _ hv ↦ mem_of_isDoublyResolvingSet_of_degree_eq_one hconn
    (mem_leaves_iff.mp (Finset.mem_coe.mp hv)) hW

/-- Every vertex of degree `1` in a finite connected graph belongs to every doubly basis of `G`. -/
theorem mem_of_isDoublyResolvingBasis_of_degree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {v : V} (hv : G.degree v = 1) {B : Set V}
    (hB : G.IsDoublyResolvingBasis B) : v ∈ B :=
  mem_of_isDoublyResolvingSet_of_degree_eq_one hconn hv ((G.isDoublyResolvingBasis_iff B).mp hB).2.1

/-- In any finite connected graph `G`, the number of leaves is a lower bound on the doubly
resolving number: $l(G) \le \psi(G)$. -/
theorem card_leaves_le_doublyMetricDim [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) : G.leaves.card ≤ G.doublyMetricDim := by
  rw [le_doublyMetricDim_iff]
  exact fun W hW ↦ by simpa [Set.ncard_coe_finset] using
    Set.ncard_le_ncard (leaves_subset_of_isDoublyResolvingSet hconn hW) (Set.toFinite W)

/-- In a finite tree `G`, for any two distinct vertices `x ≠ y`, there exists a leaf
`b ∈ G.leaves` such that `y` lies on a shortest path between `x` and `b`, i.e.,
`d_G(x, b) = d_G(x, y) + d_G(y, b)`. -/
theorem exists_leaf_dist_eq_add_of_isTree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) {x y : V} (hxy : x ≠ y) :
    ∃ b ∈ G.leaves, G.dist x b = G.dist x y + G.dist y b := by
  classical
  let S : Finset V := Finset.univ.filter fun z : V ↦ G.dist x z = G.dist x y + G.dist y z
  obtain ⟨b, hbS, hb_max⟩ := S.exists_max_image (fun z ↦ G.dist x z) ⟨y, by simp [S]⟩
  have hb_eq : G.dist x b = G.dist x y + G.dist y b := (Finset.mem_filter.mp hbS).2
  have hd_xy : 0 < G.dist x y := hT.connected.pos_dist_of_ne hxy
  have hbx : b ≠ x := by rintro rfl; rw [G.dist_self] at hb_eq; omega
  obtain ⟨p, hp_path, _⟩ := hT.connected.exists_path_of_dist b x
  cases p with
  | nil => exact (hbx rfl).elim
  | @cons _ u _ hbu q =>
    refine ⟨b, ?_, hb_eq⟩
    rw [mem_leaves_iff, degree_eq_one_iff_existsUnique_adj]
    refine ⟨u, hbu, fun w hbw ↦ ?_⟩
    rcases hT.dist_eq_dist_add_one_of_adj x hbw with hcloser | hfarther
    · obtain ⟨qw, _, hqw_len⟩ := hT.connected.exists_path_of_dist w x
      have hlen_w : (Walk.cons hbw qw).length = G.dist b x := by
        rw [Walk.length_cons, hqw_len, G.dist_comm (u := w), G.dist_comm (u := b), hcloser]
      have heq_walk : Walk.cons hbw qw = Walk.cons hbu q :=
        (hT.existsUnique_path b x).unique (Walk.isPath_of_length_eq_dist _ hlen_w) hp_path
      simpa using congrArg Walk.snd heq_walk
    · have htri1 : G.dist y w ≤ G.dist y b + G.dist b w := hT.connected.dist_triangle
      have htri2 : G.dist x w ≤ G.dist x y + G.dist y w := hT.connected.dist_triangle
      have hbw1 : G.dist b w = 1 := dist_eq_one_iff_adj.mpr hbw
      have hle := hb_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩)
      omega

/-- The leaf set `(G.leaves : Set V)` of any finite tree `G` is a doubly resolving set of `G`. -/
theorem isDoublyResolvingSet_leaves_of_isTree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) : G.IsDoublyResolvingSet (G.leaves : Set V) :=
  hT.isDoublyResolvingSet_leaves

/-- The leaf set `(G.leaves : Set V)` of any finite tree `G` is a doubly basis of `G`. -/
theorem isDoublyResolvingBasis_leaves_of_isTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) : G.IsDoublyResolvingBasis (G.leaves : Set V) := by
  rw [G.isDoublyResolvingBasis_iff]
  exact ⟨G.leaves.finite_toSet, hT.isDoublyResolvingSet_leaves,
    by rw [Set.ncard_coe_finset, hT.doublyMetricDim_eq]⟩

/-- A subset `B` of vertices of a finite tree `G` is a doubly basis if and only if
`B = (G.leaves : Set V)`: the set of leaves is the unique doubly basis of `G`. -/
theorem isDoublyResolvingBasis_iff_eq_leaves_of_isTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {B : Set V} :
    G.IsDoublyResolvingBasis B ↔ B = (G.leaves : Set V) := by
  refine ⟨fun hB ↦ ?_, fun h ↦ h ▸ isDoublyResolvingBasis_leaves_of_isTree hT⟩
  obtain ⟨hfin, hB_set, hcard⟩ := (G.isDoublyResolvingBasis_iff B).mp hB
  refine (Set.eq_of_subset_of_ncard_le (hT.leaves_subset_of_isDoublyResolving hB_set) ?_ hfin).symm
  rw [hcard, hT.doublyMetricDim_eq, Set.ncard_coe_finset]

/-- For every finite tree `G`, the doubly resolving number equals the number of leaves:
$\psi(G) = l(G)$. -/
theorem doublyMetricDim_eq_card_leaves_of_isTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) : G.doublyMetricDim = G.leaves.card :=
  hT.doublyMetricDim_eq

end LeavesAndTrees

/-! ### 2. Unicyclic Cycle--Branch Structure -/

section UnicyclicStructure

variable {V : Type*}

private lemma degree_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).degree i = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

/-- In a unicyclic graph `G`, for any representative cycle walk `c`, `cycleVerts G` coincides with
the vertex support `{v : V | v ∈ c.support}` of `c`. -/
theorem cycleVerts_eq_of_isCycle [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    cycleVerts G = {v : V | v ∈ c.support} := by
  classical
  obtain ⟨γ, -, hγ_uniq⟩ := hG.existsUnique_simpleCycle
  ext v; rw [mem_cycleVerts_iff]
  refine ⟨fun ⟨c', hc'⟩ ↦ ?_, fun hv ↦ ⟨c.rotate v hv, hc.rotate hv⟩⟩
  have heq : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c' hc' :=
    (hγ_uniq (SimpleCycle.ofWalk c hc) trivial).trans
      (hγ_uniq (SimpleCycle.ofWalk c' hc') trivial).symm
  exact ((SimpleCycle.ofWalk_eq_ofWalk_iff c hc c' hc').mp heq).1

private lemma mem_support_of_mem_cycleVerts [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u₀ x : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hx : x ∈ cycleVerts G) :
    x ∈ c.support :=
  Set.ext_iff.mp (cycleVerts_eq_of_isCycle hG hc) x |>.mp hx

/-- In a unicyclic graph `G`, the induced subgraph on `cycleVerts G` is chordless: every edge of `G`
between two vertices of `cycleVerts G` belongs to `c.edges` for any cycle `c` of `G`. -/
theorem mem_edges_of_adj_of_mem_cycleVerts [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle)
    {x y : V} (hx : x ∈ cycleVerts G) (hy : y ∈ cycleVerts G) (hadj : G.Adj x y) :
    s(x, y) ∈ c.edges := by
  classical
  have hx_supp : x ∈ c.support := mem_support_of_mem_cycleVerts hG hc hx
  have hy_supp : y ∈ c.support := mem_support_of_mem_cycleVerts hG hc hy
  let c' := c.rotate x hx_supp
  have hc' : c'.IsCycle := hc.rotate hx_supp
  suffices s(x, y) ∈ c'.edges from (c.rotate_edges x hx_supp).mem_iff.mp this
  by_contra hnot
  cases hc'_eq : c' with
  | nil => exact hc'.ne_nil hc'_eq
  | @cons _ w _ h₁ q =>
    have hc'_cons : (Walk.cons h₁ q).IsCycle := hc'_eq ▸ hc'
    obtain ⟨hq, hnot_q⟩ := (Walk.cons_isCycle_iff q h₁).mp hc'_cons
    have hT : (G.deleteEdges {s(x, w)}).IsTree :=
      hG.deleteEdge_isTree_of_mem (γ := SimpleCycle.ofWalk (Walk.cons h₁ q) hc'_cons) (by simp)
    have hq_del : ∀ e ∈ q.edges, e ∉ ({s(x, w)} : Set (Sym2 V)) := by
      rintro e he (rfl : e = s(x, w)); exact hnot_q he
    let qT : (G.deleteEdges {s(x, w)}).Walk w x := q.toDeleteEdges {s(x, w)} hq_del
    have hqT : qT.IsPath := Walk.IsPath.toDeleteEdges G {s(x, w)} hq hq_del
    have hy_q : y ∈ q.support := by
      have hy_c' : y ∈ (Walk.cons h₁ q).support :=
        hc'_eq ▸ (c.mem_support_rotate_iff x hx_supp).mpr hy_supp
      exact (List.mem_cons.mp hy_c').resolve_left hadj.ne'
    have hadj_T : (G.deleteEdges {s(x, w)}).Adj x y :=
      deleteEdges_adj.mpr ⟨hadj, fun heq ↦ hnot (by rw [hc'_eq, heq]; simp)⟩
    have hy_pen : y = qT.penultimate :=
      hT.isAcyclic.eq_penultimate_of_adj_end hqT hadj_T (by simpa [qT] using hy_q)
    have hmem_q : s(x, y) ∈ q.edges := by
      have hnn : ¬ qT.Nil := by simpa [qT] using Walk.not_nil_of_isCycle_cons hc'_cons
      simpa [qT] using hqT.mk_end_mem_edges_iff.mpr ⟨hy_pen, hnn⟩
    exact hnot (hc'_eq ▸ List.mem_cons_of_mem _ hmem_q)

private lemma mem_edges_exists_getVert {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) {e : Sym2 V},
      e ∈ p.edges → ∃ k < p.length, e = s(p.getVert k, p.getVert (k + 1))
  | _, _, .nil, _, he => by simp at he
  | _, _, .cons _ q, _, he => by
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | heq
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨k, hk, rfl⟩ := mem_edges_exists_getVert q heq
      exact ⟨k + 1, Nat.add_lt_add_right hk 1, rfl⟩

private noncomputable def cycleVertsEquivOfIsCycle [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    Fin c.length ≃ cycleVerts G := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  refine Equiv.ofBijective
    (fun i : Fin c.length ↦ ⟨c.getVert i.1, by
      rw [cycleVerts_eq_of_isCycle hG hc]; exact c.getVert_mem_support i.1⟩) ⟨?_, ?_⟩
  · intro i j hij
    exact Fin.ext (hc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) (congrArg Subtype.val hij))
  · rintro ⟨v, hv⟩
    obtain ⟨k, hkv, hk_le⟩ :=
      Walk.mem_support_iff_exists_getVert.mp (mem_support_of_mem_cycleVerts hG hc hv)
    by_cases hk_lt : k < c.length
    · exact ⟨⟨k, hk_lt⟩, Subtype.ext hkv⟩
    · refine ⟨⟨0, by omega⟩, Subtype.ext ?_⟩
      change c.getVert 0 = v
      rw [Walk.getVert_zero, ← c.getVert_length, ← show k = c.length by omega, hkv]

/-- For every unicyclic graph `G` and representative cycle `c`, `cycleOrder G` equals `c.length`. -/
theorem cycleOrder_eq_length_of_isCycle [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u₀ : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) :
    cycleOrder G = c.length := by
  classical
  rw [cycleOrder_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (cycleVertsEquivOfIsCycle hG hc), Fintype.card_fin]

/-- The unique cycle of a unicyclic graph `G` has order `cycleOrder G ≥ 3`. -/
theorem three_le_cycleOrder_of_isUnicyclic [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : 3 ≤ cycleOrder G := by
  obtain ⟨γ, -, _⟩ := hG.existsUnique_simpleCycle
  obtain ⟨_, c, hc, _⟩ := γ.exists_ofWalk_eq
  rw [cycleOrder_eq_length_of_isCycle hG hc]
  exact hc.three_le_length

/-- In any unicyclic graph `G`, `uniqueCycleSubgraph G` is isomorphic to
`cycleGraph (cycleOrder G)`. -/
theorem nonempty_uniqueCycleSubgraph_iso_cycleGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) :
    Nonempty (uniqueCycleSubgraph G ≃g cycleGraph (cycleOrder G)) := by
  obtain ⟨γ, -, _⟩ := hG.existsUnique_simpleCycle
  obtain ⟨u₀, c, hc, _⟩ := γ.exists_ofWalk_eq
  have hm_eq : cycleOrder G = c.length := cycleOrder_eq_length_of_isCycle hG hc
  have h3 : 3 ≤ c.length := hc.three_le_length
  let _ : NeZero c.length := ⟨by omega⟩
  let eV := cycleVertsEquivOfIsCycle hG hc
  have key_fwd : ∀ {i j : Fin c.length}, (j - i).1 = 1 → G.Adj (eV i).1 (eV j).1 := by
    intro i j h
    change G.Adj (c.getVert i.1) (c.getVert j.1)
    rcases Nat.lt_or_ge j.1 i.1 with hij | hij
    · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
      rw [show i.1 = c.length - 1 by omega, show j.1 = 0 by omega, Walk.getVert_zero]
      exact c.adj_penultimate hc.not_nil
    · have hj : j.1 = i.1 + 1 := by
        rw [Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr hij)] at h; omega
      rw [hj]; exact c.adj_getVert_succ i.isLt
  have iso_len : cycleGraph c.length ≃g uniqueCycleSubgraph G :=
    { toEquiv := eV
      map_rel_iff' := by
        intro i j; rw [uniqueCycleSubgraph_adj]
        refine ⟨fun hadj ↦ ?_, fun hij ↦ ?_⟩
        · obtain ⟨k, hk, hsym⟩ := mem_edges_exists_getVert c
            (mem_edges_of_adj_of_mem_cycleVerts hG hc (eV i).2 (eV j).2 hadj)
          let ik : Fin c.length := ⟨k, hk⟩
          let ik1 : Fin c.length := ⟨(k + 1) % c.length, Nat.mod_lt _ (by omega)⟩
          have hik : (eV ik).1 = c.getVert k := rfl
          have hik1 : (eV ik1).1 = c.getVert (k + 1) := by
            change c.getVert ((k + 1) % c.length) = c.getVert (k + 1)
            by_cases hlt : k + 1 < c.length
            · rw [Nat.mod_eq_of_lt hlt]
            · rw [show k + 1 = c.length by omega, Nat.mod_self, Walk.getVert_zero,
                Walk.getVert_length]
          rw [← hik, ← hik1] at hsym
          have h1val : (1 : Fin c.length).1 = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          have hik_succ : ik1 = ik + 1 := by
            ext; change (k + 1) % c.length = (ik + 1).1; rw [Fin.val_add, h1val]
          have hadj_c : (cycleGraph c.length).Adj ik ik1 :=
            hik_succ ▸ TauCeti.cycleGraph_adj_add_one h3 ik
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [eV.injective (Subtype.ext h1), eV.injective (Subtype.ext h2)]
          · rw [eV.injective (Subtype.ext h1), eV.injective (Subtype.ext h2)]; exact hadj_c.symm
        · rcases cycleGraph_adj'.mp hij with h | h
          · exact (key_fwd h).symm
          · exact key_fwd h }
  exact ⟨hm_eq ▸ iso_len.symm⟩

/-- In a unicyclic graph `G`, `uniqueCycleSubgraph G` is connected. -/
theorem connected_uniqueCycleSubgraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) : (uniqueCycleSubgraph G).Connected := by
  obtain ⟨e⟩ := nonempty_uniqueCycleSubgraph_iso_cycleGraph hG
  have h3 := three_le_cycleOrder_of_isUnicyclic hG
  obtain ⟨k, hk⟩ : ∃ k, cycleOrder G = k + 1 := ⟨cycleOrder G - 1, by omega⟩
  exact e.symm.connected_iff.mp (hk ▸ connected_cycleGraph_add_one (n := k))

/-- Every path in a unicyclic graph `G` between two vertices of `cycleVerts G` has all its vertices
inside `cycleVerts G`. -/
theorem mem_cycleVerts_of_mem_isPath_of_mem_cycleVerts [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {a b : V} (ha : a ∈ cycleVerts G)
    (hb : b ∈ cycleVerts G) {p : G.Walk a b} (hp : p.IsPath) {z : V} (hz : z ∈ p.support) :
    z ∈ cycleVerts G := by
  classical
  obtain ⟨γ, -, _⟩ := hG.existsUnique_simpleCycle
  obtain ⟨u₀, c, hc, _⟩ := γ.exists_ofWalk_eq
  have ha_supp : a ∈ c.support := mem_support_of_mem_cycleVerts hG hc ha
  have hb_supp : b ∈ c.support := mem_support_of_mem_cycleVerts hG hc hb
  let c₁ := c.rotate a ha_supp
  have hc₁ : c₁.IsCycle := hc.rotate ha_supp
  have hex_avoid : ∃ c'' : G.Walk a a, c''.IsCycle ∧
      (∀ v, v ∈ c''.support ↔ v ∈ c.support) ∧
      ∃ (w : V) (h₀ : G.Adj a w) (q₀ : G.Walk w a),
        c'' = Walk.cons h₀ q₀ ∧ s(a, w) ∉ p.edges := by
    have hnot_both : ¬ (s(a, c₁.snd) ∈ p.edges ∧ s(a, c₁.penultimate) ∈ p.edges) := by
      rintro ⟨hm₁, hm₂⟩
      exact hc₁.snd_ne_penultimate
        ((hp.eq_snd_of_mem_edges hm₁).trans (hp.eq_snd_of_mem_edges hm₂).symm)
    have hex_cons : ∀ (d : G.Walk a a), d.IsCycle →
        ∃ (w : V) (h₀ : G.Adj a w) (q₀ : G.Walk w a), d = Walk.cons h₀ q₀ ∧ w = d.snd := by
      intro d hd; cases d with
      | nil => exact (hd.ne_nil rfl).elim
      | cons h₀ q₀ => exact ⟨_, h₀, q₀, rfl, by simp⟩
    by_cases hm₁ : s(a, c₁.snd) ∈ p.edges
    · have hm₂ : s(a, c₁.penultimate) ∉ p.edges := fun h ↦ hnot_both ⟨hm₁, h⟩
      obtain ⟨w, h₀, q₀, hd_eq, hw_eq⟩ := hex_cons c₁.reverse hc₁.reverse
      refine ⟨c₁.reverse, hc₁.reverse, fun v ↦ ?_, w, h₀, q₀, hd_eq, ?_⟩
      · rw [Walk.support_reverse, List.mem_reverse]; exact c.mem_support_rotate_iff a ha_supp
      · rw [Walk.snd_reverse] at hw_eq; rwa [hw_eq]
    · obtain ⟨w, h₀, q₀, hd_eq, hw_eq⟩ := hex_cons c₁ hc₁
      refine ⟨c₁, hc₁, fun v ↦ c.mem_support_rotate_iff a ha_supp, w, h₀, q₀, hd_eq, ?_⟩
      rwa [hw_eq]
  obtain ⟨c'', hc'', hsupp_iff, w, h₀, q₀, rfl, he₀_not_p⟩ := hex_avoid
  obtain ⟨hq₀, he₀_not_q₀⟩ := (Walk.cons_isCycle_iff q₀ h₀).mp hc''
  have hT : (G.deleteEdges {s(a, w)}).IsTree :=
    hG.deleteEdge_isTree_of_mem (γ := SimpleCycle.ofWalk (Walk.cons h₀ q₀) hc'') (by simp)
  have hp_del : ∀ e ∈ p.edges, e ∉ ({s(a, w)} : Set (Sym2 V)) := by
    rintro e he (rfl : e = s(a, w)); exact he₀_not_p he
  have hq₀_del : ∀ e ∈ q₀.edges, e ∉ ({s(a, w)} : Set (Sym2 V)) := by
    rintro e he (rfl : e = s(a, w)); exact he₀_not_q₀ he
  let pT : (G.deleteEdges {s(a, w)}).Walk a b := p.toDeleteEdges {s(a, w)} hp_del
  let q₀T : (G.deleteEdges {s(a, w)}).Walk w a := q₀.toDeleteEdges {s(a, w)} hq₀_del
  have hb_q₀T : b ∈ q₀T.support := by
    have hb_q₀ : b ∈ q₀.support :=
      (List.mem_cons.mp ((hsupp_iff b).mpr hb_supp)).elim (fun h ↦ h ▸ q₀.end_mem_support) id
    simpa [q₀T] using hb_q₀
  let rT : (G.deleteEdges {s(a, w)}).Walk a b := (q₀T.dropUntil b hb_q₀T).reverse
  have hpT_eq : pT = rT := (hT.existsUnique_path a b).unique
    (Walk.IsPath.toDeleteEdges G {s(a, w)} hp hp_del)
    ((Walk.IsPath.toDeleteEdges G {s(a, w)} hq₀ hq₀_del).dropUntil hb_q₀T).reverse
  have hz_pT : z ∈ pT.support := by simpa [pT] using hz
  rw [hpT_eq] at hz_pT
  have hz_q₀T : z ∈ q₀T.support := by
    dsimp only [rT] at hz_pT; rw [Walk.support_reverse, List.mem_reverse] at hz_pT
    exact (Walk.support_dropUntil_subset_support q₀T hb_q₀T) hz_pT
  rw [cycleVerts_eq_of_isCycle hG hc]
  exact (hsupp_iff z).mp (List.mem_cons_of_mem _ (by simpa [q₀T] using hz_q₀T))

private def liftWalkToSubtype {G : SimpleGraph V} {s : Set V} {H : SimpleGraph s}
    (hH : ∀ {a b : s}, H.Adj a b ↔ G.Adj a.1 b.1) :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ s),
      H.Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    Walk.cons (hH.mpr hadj) (liftWalkToSubtype hH q fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private lemma length_liftWalkToSubtype {G : SimpleGraph V} {s : Set V} {H : SimpleGraph s}
    (hH : ∀ {a b : s}, H.Adj a b ↔ G.Adj a.1 b.1) :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ s),
      (liftWalkToSubtype hH p hp).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, hp => by simp [liftWalkToSubtype, length_liftWalkToSubtype hH q]

/-- In a unicyclic graph `G`, `uniqueCycleSubgraph G` is an isometric subgraph of `G`. -/
theorem dist_uniqueCycleSubgraph [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (u v : cycleVerts G) :
    (uniqueCycleSubgraph G).dist u v = G.dist u.1 v.1 := by
  apply le_antisymm
  · obtain ⟨p, hp_path, hp_len⟩ := hG.1.exists_path_of_dist u.1 v.1
    have hsupp : ∀ z ∈ p.support, z ∈ cycleVerts G :=
      fun z hz ↦ mem_cycleVerts_of_mem_isPath_of_mem_cycleVerts hG u.2 v.2 hp_path hz
    let pC := liftWalkToSubtype (H := uniqueCycleSubgraph G) uniqueCycleSubgraph_adj p hsupp
    calc
      (uniqueCycleSubgraph G).dist u v ≤ pC.length := (uniqueCycleSubgraph G).dist_le pC
      _ = p.length := length_liftWalkToSubtype _ p hsupp
      _ = G.dist u.1 v.1 := hp_len
  · let hhom : uniqueCycleSubgraph G →g G := ⟨Subtype.val, fun h ↦ uniqueCycleSubgraph_adj.mp h⟩
    exact hhom.dist_le (connected_uniqueCycleSubgraph hG u v)

private lemma notMem_cycle_edges_of_notMem_cycleVerts [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {γ : SimpleCycle G} {a b : V}
    (ha : a ∉ cycleVerts G) : s(a, b) ∉ γ.edges := by
  intro he
  obtain ⟨_, c, hc, rfl⟩ := γ.exists_ofWalk_eq
  rw [SimpleCycle.mem_edges_ofWalk_iff] at he
  exact ha (cycleVerts_eq_of_isCycle hG hc ▸ c.fst_mem_support_of_mem_edges he)

private lemma eq_of_isPath_inter_cycleVerts [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {v x₁ x₂ : V} (hx₁ : x₁ ∈ cycleVerts G) (hx₂ : x₂ ∈ cycleVerts G)
    {p₁ : G.Walk v x₁} {p₂ : G.Walk v x₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (h₁ : ∀ z ∈ p₁.support, z ∈ cycleVerts G → z = x₁)
    (h₂ : ∀ z ∈ p₂.support, z ∈ cycleVerts G → z = x₂) : x₁ = x₂ := by
  by_cases hv : v ∈ cycleVerts G
  · exact (h₁ v p₁.start_mem_support hv).symm.trans (h₂ v p₂.start_mem_support hv)
  · obtain ⟨γ, -, _⟩ := hG.existsUnique_simpleCycle
    have hne : γ.edges.Nonempty := Finset.card_pos.mp (by
      have h3 := γ.three_le_length; rw [SimpleCycle.length_def] at h3; omega)
    obtain ⟨e₀, he₀⟩ := hne
    have hT : (G.deleteEdges {e₀}).IsTree := hG.deleteEdge_isTree_of_mem he₀
    have hp_avoid : ∀ {x : V} (p : G.Walk v x), p.IsPath →
        (∀ z ∈ p.support, z ∈ cycleVerts G → z = x) →
        ∀ e ∈ p.edges, e ∉ ({e₀} : Set (Sym2 V)) := by
      rintro x p hp hx e he (rfl : e = e₀)
      obtain ⟨k, hk, he_eq⟩ := mem_edges_exists_getVert p he
      have hk_ne : p.getVert k ≠ x := fun hkx ↦ by
        have hlen := (hp.getVert_eq_end_iff (by omega)).mp hkx; omega
      have hk_not : p.getVert k ∉ cycleVerts G :=
        fun hmemC ↦ hk_ne (hx (p.getVert k) (p.getVert_mem_support k) hmemC)
      exact notMem_cycle_edges_of_notMem_cycleVerts hG hk_not (he_eq ▸ he₀)
    let p₁T := p₁.toDeleteEdges {e₀} (hp_avoid p₁ hp₁ h₁)
    let p₂T := p₂.toDeleteEdges {e₀} (hp_avoid p₂ hp₂ h₂)
    obtain ⟨rT, hrT, _⟩ := hT.existsUnique_path x₁ x₂
    have happ_path : (p₁T.append rT).IsPath := by
      rw [Walk.isPath_append]
      refine ⟨Walk.IsPath.toDeleteEdges G {e₀} hp₁ (hp_avoid p₁ hp₁ h₁), hrT.tail, ?_⟩
      rw [List.disjoint_left]
      intro z hzp hzr
      have hz_cyc : z ∈ cycleVerts G := mem_cycleVerts_of_mem_isPath_of_mem_cycleVerts hG hx₁ hx₂
        (hrT.mapLe (deleteEdges_le {e₀})) (by simpa using List.mem_of_mem_tail hzr)
      exact hrT.start_notMem_tail_support (h₁ z (by simpa [p₁T] using hzp) hz_cyc ▸ hzr)
    have heq_walk : p₁T.append rT = p₂T := (hT.existsUnique_path v x₂).unique happ_path
      (Walk.IsPath.toDeleteEdges G {e₀} hp₂ (hp_avoid p₂ hp₂ h₂))
    have hx₁_mem : x₁ ∈ p₂T.support := by
      rw [← heq_walk, Walk.mem_support_append_iff]; exact Or.inl p₁T.end_mem_support
    exact h₂ x₁ (by simpa [p₂T] using hx₁_mem) hx₁

private lemma exists_stem_isPath [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) (v : V) :
    ∃ x ∈ cycleVerts G, ∃ p : G.Walk v x, p.IsPath ∧
      ∀ z ∈ p.support, z ∈ cycleVerts G → z = x := by
  classical
  obtain ⟨γ, -, _⟩ := hG.existsUnique_simpleCycle
  obtain ⟨u₀, c, hc, _⟩ := γ.exists_ofWalk_eq
  let F : Finset V := (cycleVerts G).toFinset
  have hu₀F : u₀ ∈ F := Set.mem_toFinset.mpr (mem_cycleVerts_iff.mpr ⟨c, hc⟩)
  obtain ⟨q, hq⟩ := hG.1.exists_isPath v u₀
  obtain ⟨x, B, _, hq_eq, hxF, hBF, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support F q ⟨u₀, q.end_mem_support, hu₀F⟩
  refine ⟨x, Set.mem_toFinset.mp hxF, B, (hq_eq ▸ hq).of_append_left, fun z hz hzC ↦ ?_⟩
  by_contra hzx
  exact hBF z hz hzx (Set.mem_toFinset.mpr hzC)

private lemma mem_support_of_walk_to_cycleVerts [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v x y : V} (hx : x ∈ cycleVerts G)
    (hy : y ∈ cycleVerts G) {p₀ : G.Walk v x} (hp₀ : p₀.IsPath)
    (h₀ : ∀ z ∈ p₀.support, z ∈ cycleVerts G → z = x) (w : G.Walk v y) : x ∈ w.support := by
  classical
  let q := w.bypass
  have hq : q.IsPath := w.bypass_isPath
  obtain ⟨x', B, _, hq_eq, hx'F, hBF, _⟩ :=
    Walk.exists_eq_append_of_exists_mem_support (cycleVerts G).toFinset q
      ⟨y, q.end_mem_support, Set.mem_toFinset.mpr hy⟩
  have hx' : x' ∈ cycleVerts G := Set.mem_toFinset.mp hx'F
  have hB_only : ∀ z ∈ B.support, z ∈ cycleVerts G → z = x' :=
    fun z hz hzC ↦ by_contra fun hzx' ↦ hBF z hz hzx' (Set.mem_toFinset.mpr hzC)
  have hxx' : x = x' :=
    eq_of_isPath_inter_cycleVerts hG hx hx' hp₀ (hq_eq ▸ hq).of_append_left h₀ hB_only
  subst hxx'
  have hx_q : x ∈ q.support := by
    rw [hq_eq, Walk.mem_support_append_iff]; exact Or.inl B.end_mem_support
  exact w.support_bypass_subset_support hx_q

private lemma mem_cycleBranchVerts_of_stem [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {v x : V} (hv : v ∉ cycleVerts G) (hx : x ∈ cycleVerts G)
    {p₀ : G.Walk v x} (hp₀ : p₀.IsPath) (h₀ : ∀ z ∈ p₀.support, z ∈ cycleVerts G → z = x) :
    v ∈ cycleBranchVerts G x := by
  rw [mem_cycleBranchVerts_iff]
  refine ⟨hv, fun y hy hyx ↦ ?_⟩
  obtain ⟨w, hw_len⟩ := hG.1.exists_walk_length_eq_dist v y
  obtain ⟨w₁, w₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp
    (mem_support_of_walk_to_cycleVerts hG hx hy hp₀ h₀ w)
  have h1 : G.dist v x ≤ w₁.length := G.dist_le w₁
  have h2 : G.dist x y ≤ w₂.length := G.dist_le w₂
  have hpos : 0 < G.dist x y := hG.1.pos_dist_of_ne (Ne.symm hyx)
  rw [Walk.length_append] at hw_len; omega

/-- Every non-cycle vertex `v ∉ cycleVerts G` in a unicyclic graph `G` belongs to
`cycleBranchVerts G x` for a unique cycle vertex `x ∈ cycleVerts G`. -/
theorem existsUnique_mem_cycleVerts_and_mem_cycleBranchVerts [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {v : V} (hv : v ∉ cycleVerts G) :
    ∃! x : V, x ∈ cycleVerts G ∧ v ∈ cycleBranchVerts G x := by
  obtain ⟨x, hx, p₀, hp₀, h₀⟩ := exists_stem_isPath hG v
  have hv_mem : v ∈ cycleBranchVerts G x := mem_cycleBranchVerts_of_stem hG hv hx hp₀ h₀
  refine ⟨x, ⟨hx, hv_mem⟩, fun x' ⟨hx', hv_x'⟩ ↦ ?_⟩
  by_contra hne
  have hlt1 := (mem_cycleBranchVerts_iff.mp hv_mem).2 x' hx' hne
  have hlt2 := (mem_cycleBranchVerts_iff.mp hv_x').2 x hx (Ne.symm hne)
  omega

/-- Distinct cycle vertices have disjoint branch vertex sets `cycleBranchVerts`. -/
theorem disjoint_cycleBranchVerts_of_ne {G : SimpleGraph V} {x y : V} (hx : x ∈ cycleVerts G)
    (hy : y ∈ cycleVerts G) (hxy : x ≠ y) :
    Disjoint (cycleBranchVerts G x) (cycleBranchVerts G y) := by
  rw [Set.disjoint_left]; intro v hvx hvy
  have h1 := (mem_cycleBranchVerts_iff.mp hvx).2 y hy hxy.symm
  have h2 := (mem_cycleBranchVerts_iff.mp hvy).2 x hx hxy
  omega

/-- In a unicyclic graph `G`, every walk from a vertex `u ∈ {x} ∪ cycleBranchVerts G x`
(`x ∈ cycleVerts G`) to a vertex `z ∉ cycleBranchVerts G x` passes through `x`. -/
theorem mem_support_of_walk_of_notMem_cycleBranchVerts [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x u z : V} (hx : x ∈ cycleVerts G)
    (hu : u ∈ ({x} ∪ cycleBranchVerts G x : Set V)) (hz : z ∉ cycleBranchVerts G x)
    (w : G.Walk u z) : x ∈ w.support := by
  classical
  rcases hu with rfl | hu_br
  · exact w.start_mem_support
  · by_cases hzx : z = x
    · subst hzx; exact w.end_mem_support
    · obtain ⟨x_u, hx_u, p_u, hp_u, h_u⟩ := exists_stem_isPath hG u
      have hu_not_cyc : u ∉ cycleVerts G := (mem_cycleBranchVerts_iff.mp hu_br).1
      obtain ⟨_, _, huniq⟩ := existsUnique_mem_cycleVerts_and_mem_cycleBranchVerts hG hu_not_cyc
      have hx_eq : x_u = x :=
        (huniq x_u ⟨hx_u, mem_cycleBranchVerts_of_stem hG hu_not_cyc hx_u hp_u h_u⟩).trans
          (huniq x ⟨hx, hu_br⟩).symm
      subst hx_eq
      by_contra hx_not_w
      have hw_avoid_cyc : ∀ a ∈ w.support, a ∉ cycleVerts G := by
        intro a ha ha_cyc
        obtain ⟨w₁, _, rfl⟩ := Walk.mem_support_iff_exists_append.mp ha
        exact hx_not_w ((Walk.mem_support_append_iff _ _).mpr
          (Or.inl (mem_support_of_walk_to_cycleVerts hG hx_u ha_cyc hp_u h_u w₁)))
      obtain ⟨x_z, hx_z, p_z, hp_z, h_z⟩ := exists_stem_isPath hG z
      have hzimmer := mem_cycleBranchVerts_of_stem hG (hw_avoid_cyc z w.end_mem_support)
        hx_z hp_z h_z
      have hq_only : ∀ a ∈ (w.append p_z).bypass.support, a ∈ cycleVerts G → a = x_z := by
        intro a ha ha_cyc
        rcases (Walk.mem_support_append_iff w p_z).mp
          ((w.append p_z).support_bypass_subset_support ha) with haw | hap
        · exact (hw_avoid_cyc a haw ha_cyc).elim
        · exact h_z a hap ha_cyc
      exact hz (eq_of_isPath_inter_cycleVerts hG hx_u hx_z hp_u
        (w.append p_z).bypass_isPath h_u hq_only ▸ hzimmer)

/-- **Bridge Distance Decomposition**: in a unicyclic graph `G`, for any `x ∈ cycleVerts G`, any
`u ∈ {x} ∪ cycleBranchVerts G x`, and any `z ∉ cycleBranchVerts G x`,
`d_G(u, z) = d_G(u, x) + d_G(x, z)`. -/
theorem dist_eq_add_of_mem_cycleBranch_of_notMem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x u z : V} (hx : x ∈ cycleVerts G)
    (hu : u ∈ ({x} ∪ cycleBranchVerts G x : Set V)) (hz : z ∉ cycleBranchVerts G x) :
    G.dist u z = G.dist u x + G.dist x z := by
  apply le_antisymm hG.1.dist_triangle
  obtain ⟨w, hw_len⟩ := hG.1.exists_walk_length_eq_dist u z
  obtain ⟨w₁, w₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp
    (mem_support_of_walk_of_notMem_cycleBranchVerts hG hx hu hz w)
  have h1 : G.dist u x ≤ w₁.length := G.dist_le w₁
  have h2 : G.dist x z ≤ w₂.length := G.dist_le w₂
  rw [Walk.length_append] at hw_len; omega

private lemma mem_cycleBranch_of_mem_isPath [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {x a b : V} (hx : x ∈ cycleVerts G)
    (ha : a ∈ ({x} ∪ cycleBranchVerts G x : Set V))
    (hb : b ∈ ({x} ∪ cycleBranchVerts G x : Set V))
    {p : G.Walk a b} (hp : p.IsPath) {z : V} (hz : z ∈ p.support) :
    z ∈ ({x} ∪ cycleBranchVerts G x : Set V) := by
  by_contra hz_not
  obtain ⟨p₁, p₂, _, _, rfl⟩ := hp.mem_support_iff_exists_append.mp hz
  have hx₁ := mem_support_of_walk_of_notMem_cycleBranchVerts hG hx ha (fun h ↦ hz_not (Or.inr h)) p₁
  have hx₂ : x ∈ p₂.support := by
    have := mem_support_of_walk_of_notMem_cycleBranchVerts hG hx hb
      (fun h ↦ hz_not (Or.inr h)) p₂.reverse
    rwa [Walk.support_reverse, List.mem_reverse] at this
  exact hp.ne_of_mem_support_of_append (fun h ↦ hz_not (Or.inl h.symm)) hx₁ hx₂ rfl

/-- For every cycle vertex `x ∈ cycleVerts G` of a unicyclic graph `G`, the rooted branch subgraph
`cycleBranchTree G x` ($T(x) = G[\{x\} \cup V(x)]$) is a tree. -/
theorem isTree_cycleBranchTree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {x : V} (hx : x ∈ cycleVerts G) : (cycleBranchTree G x).IsTree := by
  have _ : Nonempty ({x} ∪ cycleBranchVerts G x : Set V) := ⟨⟨x, Or.inl rfl⟩⟩
  refine ⟨⟨fun a b ↦ ?_⟩, fun u c hc ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hG.1.exists_isPath a.1 b.1
    exact ⟨liftWalkToSubtype (H := cycleBranchTree G x) cycleBranchTree_adj p
      (fun z hz ↦ mem_cycleBranch_of_mem_isPath hG hx a.2 b.2 hp hz)⟩
  · let hhom : cycleBranchTree G x →g G := ⟨Subtype.val, fun h ↦ cycleBranchTree_adj.mp h⟩
    have hcG : (c.map hhom).IsCycle := hc.map (f := hhom) Subtype.val_injective
    have hu_cyc : u.1 ∈ cycleVerts G := mem_cycleVerts_iff.mpr ⟨c.map hhom, hcG⟩
    have hw_supp : c.snd.1 ∈ (c.map hhom).support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem (f := hhom)
        (List.mem_of_mem_tail (c.snd_mem_tail_support hc.not_nil))
    have hw_cyc : c.snd.1 ∈ cycleVerts G := by
      classical
      exact mem_cycleVerts_iff.mpr ⟨(c.map hhom).rotate c.snd.1 hw_supp, hcG.rotate hw_supp⟩
    have hux : u.1 = x := u.2.elim id fun h ↦ ((mem_cycleBranchVerts_iff.mp h).1 hu_cyc).elim
    have hwx : c.snd.1 = x :=
      c.snd.2.elim id fun h ↦ ((mem_cycleBranchVerts_iff.mp h).1 hw_cyc).elim
    exact (c.adj_snd hc.not_nil).ne (Subtype.ext (hux.trans hwx.symm))

/-- Every rooted branch tree `cycleBranchTree G x` (`x ∈ cycleVerts G`) of a unicyclic graph `G`
is an isometric subgraph of `G`. -/
theorem dist_cycleBranchTree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {x : V} (hx : x ∈ cycleVerts G)
    (a b : ({x} ∪ cycleBranchVerts G x : Set V)) :
    (cycleBranchTree G x).dist a b = G.dist a.1 b.1 := by
  apply le_antisymm
  · obtain ⟨p, hp_path, hp_len⟩ := hG.1.exists_path_of_dist a.1 b.1
    have hsupp : ∀ z ∈ p.support, z ∈ ({x} ∪ cycleBranchVerts G x : Set V) :=
      fun z hz ↦ mem_cycleBranch_of_mem_isPath hG hx a.2 b.2 hp_path hz
    let pT := liftWalkToSubtype (H := cycleBranchTree G x) cycleBranchTree_adj p hsupp
    calc (cycleBranchTree G x).dist a b ≤ pT.length := (cycleBranchTree G x).dist_le pT
      _ = p.length := length_liftWalkToSubtype _ p hsupp
      _ = G.dist a.1 b.1 := hp_len
  · let hhom : cycleBranchTree G x →g G := ⟨Subtype.val, fun h ↦ cycleBranchTree_adj.mp h⟩
    exact hhom.dist_le ((isTree_cycleBranchTree hG hx).connected a b)

/-- A leaf of a rooted branch tree `cycleBranchTree G x` distinct from the cycle root `x` is also
a leaf of `G`. -/
theorem mem_leaves_of_mem_leaves_cycleBranchTree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x : V} (hx : x ∈ cycleVerts G)
    {z : ({x} ∪ cycleBranchVerts G x : Set V)} [Fintype ({x} ∪ cycleBranchVerts G x : Set V)]
    [DecidableRel (cycleBranchTree G x).Adj]
    (hz_leaf : z ∈ (cycleBranchTree G x).leaves) (hzx : z.1 ≠ x) : z.1 ∈ G.leaves := by
  have hz_br : z.1 ∈ cycleBranchVerts G x := z.2.resolve_left hzx
  rw [mem_leaves_iff, degree_eq_one_iff_existsUnique_adj] at hz_leaf ⊢
  obtain ⟨u, hzu, huniq⟩ := hz_leaf
  refine ⟨u.1, cycleBranchTree_adj.mp hzu, fun w hzw ↦ ?_⟩
  have hw_mem : w ∈ ({x} ∪ cycleBranchVerts G x : Set V) := by
    by_contra hw_not
    have hx_supp := mem_support_of_walk_of_notMem_cycleBranchVerts hG hx (Or.inr hz_br)
      (fun h ↦ hw_not (Or.inr h)) hzw.toWalk
    rcases (by simpa using hx_supp : x = z.1 ∨ x = w) with h1 | h2
    · exact hzx h1.symm
    · exact hw_not (Or.inl h2.symm)
  exact congrArg Subtype.val (huniq ⟨w, hw_mem⟩ (cycleBranchTree_adj.mpr hzw))

/-- A cycle vertex `x ∈ cycleVerts G` of a unicyclic graph `G` has degree at least `3` in `G` if
and only if its branch vertex set `cycleBranchVerts G x` is nonempty. -/
theorem three_le_degree_iff_nonempty_cycleBranchVerts [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x : V} (hx : x ∈ cycleVerts G) :
    3 ≤ G.degree x ↔ (cycleBranchVerts G x).Nonempty := by
  classical
  obtain ⟨e⟩ := nonempty_uniqueCycleSubgraph_iso_cycleGraph hG
  have hdegC : (uniqueCycleSubgraph G).degree ⟨x, hx⟩ = 2 :=
    (e.degree_eq ⟨x, hx⟩).symm.trans
      (degree_cycleGraph_of_three_le (three_le_cycleOrder_of_isUnicyclic hG) (e ⟨x, hx⟩))
  have hcard_cyc : ((G.neighborFinset x).filter (· ∈ cycleVerts G)).card = 2 := by
    rw [← hdegC, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩)
      (fun y hy ↦ (mem_neighborFinset _ _ _).mpr
        (uniqueCycleSubgraph_adj.mpr ((mem_neighborFinset G x y).mp (Finset.mem_filter.mp hy).1)))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w hw ↦ ⟨w.1, Finset.mem_filter.mpr ⟨(mem_neighborFinset G x w.1).mpr
        (uniqueCycleSubgraph_adj.mp ((mem_neighborFinset _ _ _).mp hw)), w.2⟩, rfl⟩)
  have hsplit := Finset.card_filter_add_card_filter_not (s := G.neighborFinset x)
    (p := (· ∈ cycleVerts G))
  rw [card_neighborFinset_eq_degree, hcard_cyc] at hsplit
  refine ⟨fun hdeg3 ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < ((G.neighborFinset x).filter
      (· ∉ cycleVerts G)).card by omega)
    obtain ⟨hy_nbr, hy_not_cyc⟩ := Finset.mem_filter.mp hy
    have hxy : G.Adj x y := (mem_neighborFinset G x y).mp hy_nbr
    obtain ⟨x', ⟨hx', hy_br⟩, _⟩ :=
      existsUnique_mem_cycleVerts_and_mem_cycleBranchVerts hG hy_not_cyc
    have hxx' : x = x' := by
      by_contra hne
      have hx'_supp := mem_support_of_walk_of_notMem_cycleBranchVerts hG hx' (Or.inr hy_br)
        (fun h ↦ (mem_cycleBranchVerts_iff.mp h).1 hx) hxy.symm.toWalk
      rcases (by simpa using hx'_supp : x' = y ∨ x' = x) with h1 | h2
      · exact hy_not_cyc (h1 ▸ hx')
      · exact hne h2.symm
    exact ⟨y, hxx' ▸ hy_br⟩
  · have hT := isTree_cycleBranchTree hG hx
    have hxv : (⟨x, Or.inl rfl⟩ : ({x} ∪ cycleBranchVerts G x : Set V)) ≠ ⟨v, Or.inr hv⟩ :=
      fun h ↦ (mem_cycleBranchVerts_iff.mp hv).1 ((show x = v from congrArg Subtype.val h) ▸ hx)
    obtain ⟨p, _, _⟩ := hT.existsUnique_path ⟨x, Or.inl rfl⟩ ⟨v, Or.inr hv⟩
    cases p with
    | nil => exact (hxv rfl).elim
    | @cons _ w _ hxw _ =>
      have hw_br : w.1 ∈ cycleBranchVerts G x :=
        w.2.resolve_left (fun h ↦ hxw.ne (Subtype.ext h.symm))
      have hw_filt : w.1 ∈ (G.neighborFinset x).filter (· ∉ cycleVerts G) :=
        Finset.mem_filter.mpr ⟨(mem_neighborFinset G x w.1).mpr (cycleBranchTree_adj.mp hxw),
          (mem_cycleBranchVerts_iff.mp hw_br).1⟩
      have hpos := Finset.card_pos.mpr ⟨w.1, hw_filt⟩
      omega

/-- Every cycle vertex `x ∈ cycleVerts G` whose branch `cycleBranchVerts G x` contains a vertex `v`
has degree at least `3` in `G`. -/
theorem three_le_degree_of_mem_cycleBranchVerts [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x v : V} (hx : x ∈ cycleVerts G)
    (hv : v ∈ cycleBranchVerts G x) : 3 ≤ G.degree x :=
  (three_le_degree_iff_nonempty_cycleBranchVerts hG hx).mpr ⟨v, hv⟩

/-- For any cycle vertex `x ∈ cycleVerts G` of a unicyclic graph `G` and any vertex
`s ∈ cycleBranchVerts G x`, there exists a leaf `x₁ ∈ cycleBranchVerts G x ∩ G.leaves` such that
`s` lies on a shortest path between `x` and `x₁`, i.e., `d_G(x, x₁) = d_G(x, s) + d_G(s, x₁)`. -/
theorem exists_mem_cycleBranchVerts_mem_leaves_dist_eq_add [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x s : V} (hx : x ∈ cycleVerts G)
    (hs : s ∈ cycleBranchVerts G x) :
    ∃ x₁ ∈ cycleBranchVerts G x, x₁ ∈ G.leaves ∧ G.dist x x₁ = G.dist x s + G.dist s x₁ := by
  classical
  have hT := isTree_cycleBranchTree hG hx
  let a : ({x} ∪ cycleBranchVerts G x : Set V) := ⟨x, Or.inl rfl⟩
  let b : ({x} ∪ cycleBranchVerts G x : Set V) := ⟨s, Or.inr hs⟩
  have hab : a ≠ b := fun h ↦ (mem_cycleBranchVerts_iff.mp hs).1
    ((show x = s from congrArg Subtype.val h) ▸ hx)
  obtain ⟨x₁, hx₁_leafT, hdT⟩ := exists_leaf_dist_eq_add_of_isTree hT hab
  rw [dist_cycleBranchTree hG hx a x₁, dist_cycleBranchTree hG hx a b,
    dist_cycleBranchTree hG hx b x₁] at hdT
  change G.dist x x₁.1 = G.dist x s + G.dist s x₁.1 at hdT
  have hd_xs : 0 < G.dist x s := hG.1.pos_dist_of_ne (fun h ↦ hab (Subtype.ext h))
  have hx₁_ne_x : x₁.1 ≠ x := by intro h; rw [h, G.dist_self] at hdT; omega
  exact ⟨x₁.1, x₁.2.resolve_left hx₁_ne_x,
    mem_leaves_of_mem_leaves_cycleBranchTree hG hx hx₁_leafT hx₁_ne_x, hdT⟩

/-- Every cycle vertex `x ∈ cycleVerts G` of degree at least `3` in a unicyclic graph `G` has at
least one leaf of `G` in `cycleBranchVerts G x`. -/
theorem exists_mem_cycleBranchVerts_mem_leaves [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x : V} (hx : x ∈ cycleVerts G)
    (hdeg : 3 ≤ G.degree x) : ∃ x₁ ∈ cycleBranchVerts G x, x₁ ∈ G.leaves := by
  obtain ⟨s, hs⟩ := (three_le_degree_iff_nonempty_cycleBranchVerts hG hx).mp hdeg
  obtain ⟨x₁, h1, h2, _⟩ := exists_mem_cycleBranchVerts_mem_leaves_dist_eq_add hG hx hs
  exact ⟨x₁, h1, h2⟩

end UnicyclicStructure

end Papers.arxiv_2106_03080

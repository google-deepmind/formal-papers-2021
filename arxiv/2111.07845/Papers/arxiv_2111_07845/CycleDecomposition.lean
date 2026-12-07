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
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Papers.arxiv_2111_07845.Elementary

/-!
# Cycle-Component Decomposition and Odd Unicyclic Cycle Resolution

Formalizes the connected-component and shortest-path decomposition of `G \ γ.edges` along a
simple cycle `γ` whose `G \ γ.edges` components meet `cycleVerts γ` in singletons, together with
the isometric cycle indexing and the odd-unicyclic cycle-resolution lemma from Section 2.3 and
Appendix A of Bousquet, Deschamps, Parreau, and Pelayo, *Metric dimension on sparse graphs and
its applications to zero forcing sets* (`arXiv:2111.07845v2`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2111_07845.cycleVerts`, `Papers.arxiv_2111_07845.mem_cycleVerts_iff`,
  `Papers.arxiv_2111_07845.mem_cycleVerts_ofWalk_iff`,
  `Papers.arxiv_2111_07845.cycleVerts_nonempty`: vertex set of an unoriented simple cycle.
* `Papers.arxiv_2111_07845.exists_reachable_deleteEdges_cycle`,
  `Papers.arxiv_2111_07845.existsUnique_reachable_deleteEdges_cycle`,
  `Papers.arxiv_2111_07845.cycleRoot`,
  `Papers.arxiv_2111_07845.cycleRoot_mem_cycleVerts`,
  `Papers.arxiv_2111_07845.reachable_deleteEdges_cycleRoot`,
  `Papers.arxiv_2111_07845.cycleRoot_eq_of_reachable`,
  `Papers.arxiv_2111_07845.cycleRoot_of_mem_cycleVerts`: unique root vertex on `γ` for each
  component of `G \ γ.edges`.
* `Papers.arxiv_2111_07845.dist_deleteEdges_cycle_eq_of_reachable`,
  `Papers.arxiv_2111_07845.dist_deleteEdges_singleton_eq_of_reachable`,
  `Papers.arxiv_2111_07845.dist_eq_add_of_le_of_not_reachable`,
  `Papers.arxiv_2111_07845.dist_eq_add_of_not_reachable_deleteEdges_cycle`: intra-component
  isometry and inter-component additive distance decomposition.
* `Papers.arxiv_2111_07845.exists_isometric_cycle_indexing_of_disjoint`,
  `Papers.arxiv_2111_07845.deleteEdges_singleton_cycle_dist_eq`,
  `Papers.arxiv_2111_07845.isUnicyclic_deleteEdges_cycle_not_reachable`: cyclic isometric
  indexing of `γ` and component disjointness in unicyclic graphs.
* `Papers.arxiv_2111_07845.isUnicyclic_resolves_cycleVerts_of_odd_length`: every pair of
  distinct vertices on the cycle of an odd unicyclic graph resolves the cycle.

## Source correspondence

* `main.tex`: ``
  (`isUnicyclic_deleteEdges_cycle_not_reachable`,
  `isUnicyclic_resolves_cycleVerts_of_odd_length`), and cycle-component distance decomposition for
  `` (`cycleVerts`, `cycleRoot`, `dist_deleteEdges_cycle_eq_of_reachable`,
  `dist_deleteEdges_singleton_eq_of_reachable`, `dist_eq_add_of_not_reachable_deleteEdges_cycle`,
  `exists_isometric_cycle_indexing_of_disjoint`, `deleteEdges_singleton_cycle_dist_eq`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Cycle-Component Decomposition and Isometric Cycle Indexing -/

section CycleComponentDecomposition

variable {V : Type*} {G : SimpleGraph V}

/-- The vertex set of an unoriented simple cycle `γ`. -/
def cycleVerts (γ : G.SimpleCycle) : Set V := {u : V | ∃ e ∈ γ.edges, u ∈ e}

/-- Definitional expansion of `cycleVerts`. -/
theorem cycleVerts_def (γ : G.SimpleCycle) :
    cycleVerts γ = {u : V | ∃ e ∈ γ.edges, u ∈ e} := by
  rfl

@[simp] theorem mem_cycleVerts_iff (γ : G.SimpleCycle) (u : V) :
    u ∈ cycleVerts γ ↔ ∃ e ∈ γ.edges, u ∈ e := by
  rfl

/-- Either endpoint of an edge of `γ` belongs to `cycleVerts γ`. -/
theorem mem_cycleVerts_of_mem_edges (γ : G.SimpleCycle) {u v : V}
    (h : s(u, v) ∈ γ.edges) : u ∈ cycleVerts γ := by
  rw [mem_cycleVerts_iff]; exact ⟨s(u, v), h, Sym2.mem_mk_left u v⟩

/-- For a closed cycle walk `c` representing `γ`, `cycleVerts γ` equals the vertex support of
`c`. -/
theorem mem_cycleVerts_ofWalk_iff {u₀ : V} (c : G.Walk u₀ u₀) (hc : c.IsCycle) (u : V) :
    u ∈ cycleVerts (SimpleCycle.ofWalk c hc) ↔ u ∈ c.support := by
  simp only [mem_cycleVerts_iff, SimpleCycle.mem_edges_ofWalk_iff]
  exact (c.mem_support_iff_exists_mem_edges_of_not_nil hc.not_nil).symm

/-- Every simple cycle has at least one vertex. -/
theorem cycleVerts_nonempty (γ : G.SimpleCycle) : (cycleVerts γ).Nonempty := by
  obtain ⟨e, he⟩ : γ.edges.Nonempty := Finset.card_pos.mp
    (by have := γ.three_le_length; rw [← SimpleCycle.length_def]; omega)
  induction e using Sym2.ind with | _ a b => exact ⟨a, mem_cycleVerts_of_mem_edges γ he⟩

/-- Every unoriented simple cycle has nonzero length (`3 ≤ γ.length`). -/
scoped instance instNeZeroSimpleCycleLength (γ : G.SimpleCycle) : NeZero γ.length :=
  ⟨by have := γ.three_le_length; omega⟩

/-- Every walk ending on `cycleVerts γ` decomposes at its first hit of `cycleVerts γ` into an
initial segment avoiding `γ.edges` followed by a suffix walk in `G`. -/
theorem exists_walk_to_cycleVerts_avoiding_edges (γ : G.SimpleCycle) :
    ∀ {x u₀ : V} (p : G.Walk x u₀), u₀ ∈ cycleVerts γ → ∃ w ∈ cycleVerts γ,
      ∃ (q : (G.deleteEdges (γ.edges : Set (Sym2 V))).Walk x w) (r : G.Walk w u₀),
        (q.mapLe (deleteEdges_le _)).append r = p := by
  classical
  intro x u₀ p; induction p with
  | nil => intro hu₀; exact ⟨_, hu₀, .nil, .nil, rfl⟩
  | @cons a b c hadj p' ih =>
    intro hu₀; by_cases ha : a ∈ cycleVerts γ
    · exact ⟨a, ha, .nil, .cons hadj p', rfl⟩
    · obtain ⟨w, hw, q, r, hqr⟩ := ih hu₀
      have hnot : s(a, b) ∉ (γ.edges : Set (Sym2 V)) := fun hm ↦
        ha (mem_cycleVerts_of_mem_edges γ (Finset.mem_coe.mp hm))
      refine ⟨w, hw, .cons (deleteEdges_adj.mpr ⟨hadj, hnot⟩) q, r, ?_⟩
      simpa using congrArg (Walk.cons hadj) hqr

/-- In a connected graph `G`, every vertex is reachable in `G \ γ.edges` from some vertex of
`γ`. -/
theorem exists_reachable_deleteEdges_cycle (hG : G.Connected) (γ : G.SimpleCycle) (x : V) :
    ∃ u ∈ cycleVerts γ, (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x u := by
  obtain ⟨u₀, hu₀⟩ := cycleVerts_nonempty γ; obtain ⟨p⟩ := hG x u₀
  obtain ⟨w, hw, q, _, _⟩ := exists_walk_to_cycleVerts_avoiding_edges γ p hu₀
  exact ⟨w, hw, q.reachable⟩

section CycleRootAPI

variable (hG : G.Connected) (γ : G.SimpleCycle)
  (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
    ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
include hG γ hdisj

/-- When distinct vertices of `γ` lie in distinct connected components of `G \ γ.edges`, every
vertex of `G` is reachable in `G \ γ.edges` from a unique vertex of `γ`. -/
theorem existsUnique_reachable_deleteEdges_cycle (x : V) :
    ∃! u ∈ cycleVerts γ, (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x u := by
  obtain ⟨u, hu, hxu⟩ := exists_reachable_deleteEdges_cycle hG γ x
  exact ⟨u, ⟨hu, hxu⟩, fun v ⟨hv, hxv⟩ ↦
    by_contra fun hne ↦ hdisj v hv u hu hne (hxv.symm.trans hxu)⟩

/-- Unique vertex on `γ` reachable from `x` in `G \ γ.edges`. -/
noncomputable def cycleRoot (x : V) : V :=
  (existsUnique_reachable_deleteEdges_cycle hG γ hdisj x).choose

/-- `cycleRoot` lies on `cycleVerts γ`. -/
theorem cycleRoot_mem_cycleVerts (x : V) : cycleRoot hG γ hdisj x ∈ cycleVerts γ := by
  exact (existsUnique_reachable_deleteEdges_cycle hG γ hdisj x).choose_spec.1.1

/-- `x` is reachable from `cycleRoot` in `G \ γ.edges`. -/
theorem reachable_deleteEdges_cycleRoot (x : V) :
    (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x (cycleRoot hG γ hdisj x) := by
  exact (existsUnique_reachable_deleteEdges_cycle hG γ hdisj x).choose_spec.1.2

/-- Uniqueness characterization of `cycleRoot`. -/
theorem cycleRoot_eq_of_reachable {x u : V} (hu : u ∈ cycleVerts γ)
    (hxu : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x u) :
    cycleRoot hG γ hdisj x = u := by
  exact ((existsUnique_reachable_deleteEdges_cycle hG γ hdisj x).choose_spec.2 u ⟨hu, hxu⟩).symm

/-- Any vertex on `cycleVerts γ` is its own `cycleRoot`. -/
theorem cycleRoot_of_mem_cycleVerts {u : V} (hu : u ∈ cycleVerts γ) :
    cycleRoot hG γ hdisj u = u := by
  exact cycleRoot_eq_of_reachable hG γ hdisj hu .rfl

end CycleRootAPI

/-- Within a single connected component of `G \ γ.edges`, distances in `G \ γ.edges` agree with
distances in `G`. -/
theorem dist_deleteEdges_cycle_eq_of_reachable {γ : G.SimpleCycle}
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {x y u : V} (hu : u ∈ cycleVerts γ)
    (hx : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x u)
    (hy : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable y u) :
    (G.deleteEdges (γ.edges : Set (Sym2 V))).dist x y = G.dist x y := by
  classical
  have hxy := hx.trans hy.symm; apply le_antisymm _ (hxy.dist_anti (deleteEdges_le _))
  obtain ⟨p, hp_path, hp⟩ := (hxy.mono (deleteEdges_le _)).exists_path_of_dist
  have havoid : ∀ e ∈ p.edges, e ∉ (γ.edges : Set (Sym2 V)) := fun e he hm ↦ by
    have he' : e ∈ γ.edges := Finset.mem_coe.mp hm
    obtain ⟨z, hzp, hzv, hzu⟩ : ∃ z ∈ p.support, z ∈ cycleVerts γ ∧ z ≠ u := by
      induction e using Sym2.ind with | _ a b =>
        by_cases hau : a = u
        · exact ⟨b, p.snd_mem_support_of_mem_edges he,
            mem_cycleVerts_of_mem_edges γ (Sym2.eq_swap ▸ he'),
            hau ▸ (p.adj_of_mem_edges he).ne.symm⟩
        · exact ⟨a, p.fst_mem_support_of_mem_edges he, mem_cycleVerts_of_mem_edges γ he', hau⟩
    obtain ⟨w₁, hw₁, q₁, _, hqr₁⟩ :=
      exists_walk_to_cycleVerts_avoiding_edges γ (p.takeUntil z hzp) hzv
    have hw₁_eq : w₁ = u := by_contra fun hne ↦ hdisj w₁ hw₁ u hu hne (q₁.reachable.symm.trans hx)
    obtain ⟨w₂, hw₂, q₂, _, hqr₂⟩ :=
      exists_walk_to_cycleVerts_avoiding_edges γ (p.dropUntil z hzp).reverse hzv
    have hw₂_eq : w₂ = u := by_contra fun hne ↦ hdisj w₂ hw₂ u hu hne (q₂.reachable.symm.trans hy)
    have hu₁ : u ∈ (p.takeUntil z hzp).support := by
      rw [← hqr₁, ← hw₁_eq]
      exact Walk.support_subset_support_append_left _ _ (Walk.end_mem_support _)
    have hu₂ : u ∈ (p.dropUntil z hzp).support := by
      have hu₂' : u ∈ (p.dropUntil z hzp).reverse.support := by
        rw [← hqr₂, ← hw₂_eq]
        exact Walk.support_subset_support_append_left _ _ (Walk.end_mem_support _)
      simpa using hu₂'
    have hsplit : ((p.takeUntil z hzp).append (p.dropUntil z hzp)).IsPath := by rwa [Walk.take_spec]
    exact hsplit.ne_of_mem_support_of_append hzu.symm hu₁ hu₂ rfl
  rw [← hp]; exact (dist_le (p.toDeleteEdges _ havoid)).trans_eq (Walk.length_transfer _ _)

/-- Deleting a single cycle edge `e ∈ γ.edges` preserves distances within each `G \ γ.edges`
component. -/
theorem dist_deleteEdges_singleton_eq_of_reachable {γ : G.SimpleCycle}
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {e : Sym2 V} (he : e ∈ γ.edges) {x y u : V} (hu : u ∈ cycleVerts γ)
    (hx : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x u)
    (hy : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable y u) :
    (G.deleteEdges {e}).dist x y = G.dist x y := by
  have hxy := hx.trans hy.symm
  have hle1 : G.deleteEdges (γ.edges : Set (Sym2 V)) ≤ G.deleteEdges {e} :=
    deleteEdges_anti (Set.singleton_subset_iff.mpr (Finset.mem_coe.mpr he))
  exact le_antisymm
    ((hxy.dist_anti hle1).trans_eq (dist_deleteEdges_cycle_eq_of_reachable hdisj hu hx hy))
    ((hxy.mono hle1).dist_anti (deleteEdges_le _))

/-- Additive shortest-path decomposition in any intermediate subgraph `G \ γ.edges ≤ H ≤ G`
between vertices lying in distinct `G \ γ.edges` components. -/
theorem dist_eq_add_of_le_of_not_reachable {γ : G.SimpleCycle}
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {H : SimpleGraph V} (hGH : G.deleteEdges (γ.edges : Set (Sym2 V)) ≤ H) (hHG : H ≤ G)
    {x y ux uy : V} (hux : ux ∈ cycleVerts γ) (huy : uy ∈ cycleVerts γ) (hne : ux ≠ uy)
    (hx : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x ux)
    (hy : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable y uy) (hmid : H.Reachable ux uy) :
    H.dist x y = G.dist x ux + H.dist ux uy + G.dist uy y := by
  classical
  have hxH := hx.mono hGH; have hyH := hy.mono hGH
  have hdx : H.dist x ux = G.dist x ux := le_antisymm
    ((hx.dist_anti hGH).trans_eq (dist_deleteEdges_cycle_eq_of_reachable hdisj hux hx .rfl))
    (hxH.dist_anti hHG)
  have hdy : H.dist uy y = G.dist uy y := le_antisymm
    ((hy.symm.dist_anti hGH).trans_eq (dist_deleteEdges_cycle_eq_of_reachable hdisj huy .rfl hy))
    (hyH.symm.dist_anti hHG)
  apply le_antisymm
  · have h1 := hyH.symm.dist_triangle_right x; have h2 := hxH.dist_triangle_left uy; omega
  · obtain ⟨p, -, hp⟩ := (hxH.trans (hmid.trans hyH.symm)).exists_path_of_dist
    let pG := p.mapLe hHG
    obtain ⟨z, hzp, hz⟩ : ∃ z ∈ pG.support, z ∈ cycleVerts γ := by
      by_contra hnot; push Not at hnot
      have havoid : ∀ e ∈ pG.edges, e ∉ (γ.edges : Set (Sym2 V)) := fun e he hm ↦ by
        induction e using Sym2.ind with | _ a b =>
          exact hnot a (pG.fst_mem_support_of_mem_edges he) (mem_cycleVerts_of_mem_edges γ hm)
      exact hdisj ux hux uy huy hne (hx.symm.trans ((pG.toDeleteEdges _ havoid).reachable.trans hy))
    obtain ⟨w₁, hw₁, q₁, r₁, hqr₁⟩ :=
      exists_walk_to_cycleVerts_avoiding_edges γ (pG.takeUntil z hzp) hz
    obtain rfl : w₁ = ux :=
      by_contra fun hne1 ↦ hdisj w₁ hw₁ ux hux hne1 (q₁.reachable.symm.trans hx)
    have hp₁ : ((q₁.mapLe (deleteEdges_le _)).append r₁).append (pG.dropUntil z hzp) = pG := by
      rw [hqr₁, Walk.take_spec]
    obtain ⟨w₂, hw₂, q₂, r₂, hqr₂⟩ :=
      exists_walk_to_cycleVerts_avoiding_edges γ (r₁.append (pG.dropUntil z hzp)).reverse hw₁
    obtain rfl : w₂ = uy :=
      by_contra fun hne2 ↦ hdisj w₂ hw₂ uy huy hne2 (q₂.reachable.symm.trans hy)
    have hr₂_sub : ∀ e ∈ r₂.edges, e ∈ H.edgeSet := fun e he ↦ by
      have he1 : e ∈ (r₁.append (pG.dropUntil z hzp)).reverse.edges :=
        hqr₂ ▸ Walk.edges_append _ r₂ ▸ List.mem_append.mpr (Or.inr he)
      rw [Walk.edges_reverse, List.mem_reverse, Walk.edges_append, List.mem_append] at he1
      have he2 : e ∈ pG.edges := by
        rw [← hp₁, Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append]
        exact he1.elim (fun h ↦ Or.inl (Or.inr h)) Or.inr
      exact p.edges_subset_edgeSet (Walk.edges_mapLe_eq_edges hHG p ▸ he2)
    have hr₁_len : (r₁.append (pG.dropUntil z hzp)).length = r₂.length + q₂.length := by
      rw [← Walk.length_reverse (r₁.append (pG.dropUntil z hzp)), ← hqr₂,
        Walk.length_append, Walk.length_mapLe, add_comm]
    have hp_len : p.length = q₁.length + r₂.length + q₂.length := by
      have := congrArg Walk.length hp₁
      simp only [Walk.length_append, Walk.length_mapLe, pG] at this hr₁_len; omega
    have h1 : G.dist x w₁ ≤ q₁.length :=
      (dist_le (q₁.mapLe (deleteEdges_le _))).trans_eq (Walk.length_mapLe (deleteEdges_le _) q₁)
    have h2 : H.dist w₁ w₂ ≤ r₂.length := dist_comm (u := w₁) (v := w₂) ▸
      (dist_le (r₂.transfer H hr₂_sub)).trans_eq (Walk.length_transfer _ _)
    have h3 : G.dist w₂ y ≤ q₂.length := dist_comm (u := w₂) (v := y) ▸
      (dist_le (q₂.mapLe (deleteEdges_le _))).trans_eq (Walk.length_mapLe (deleteEdges_le _) q₂)
    omega

/-- Shortest-path decomposition between vertices in distinct `G \ γ.edges` components:
`G.dist x y = G.dist x u_x + G.dist u_x u_y + G.dist u_y y`. -/
theorem dist_eq_add_of_not_reachable_deleteEdges_cycle {γ : G.SimpleCycle}
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {x y ux uy : V} (hux : ux ∈ cycleVerts γ) (huy : uy ∈ cycleVerts γ) (hne : ux ≠ uy)
    (hx : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable x ux)
    (hy : (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable y uy) :
    G.dist x y = G.dist x ux + G.dist ux uy + G.dist uy y := by
  obtain ⟨u₀, c, hc, hγ⟩ := γ.exists_ofWalk_eq
  have hmid : G.Reachable ux uy := Walk.reachable_of_mem_support
    ((mem_cycleVerts_ofWalk_iff c hc ux).mp (hγ ▸ hux))
    ((mem_cycleVerts_ofWalk_iff c hc uy).mp (hγ ▸ huy))
  exact dist_eq_add_of_le_of_not_reachable hdisj (deleteEdges_le _) le_rfl hux huy hne hx hy hmid

/-- Under component disjointness along `γ`, every simple path in `G` between two vertices of `γ`
uses only edges of `γ`. -/
theorem edges_subset_cycle_of_isPath {γ : G.SimpleCycle}
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v) :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → a ∈ cycleVerts γ → b ∈ cycleVerts γ →
      ∀ e ∈ p.edges, e ∈ γ.edges := by
  intro a b p; induction p with
  | nil => intro _ _ _ e he; simp at he
  | @cons a x b hadj p' ih =>
    intro hp ha hb e he
    have ha_not : a ∉ p'.support := ((Walk.cons_isPath_iff hadj p').mp hp).2
    by_cases hx : x ∈ cycleVerts γ
    · have hax : s(a, x) ∈ γ.edges := by_contra fun hnot ↦ hdisj a ha x hx hadj.ne
        (Adj.reachable (deleteEdges_adj.mpr ⟨hadj, Finset.mem_coe.not.mpr hnot⟩))
      rcases List.mem_cons.mp (Walk.edges_cons hadj p' ▸ he) with rfl | he'
      · exact hax
      · exact ih hp.of_cons hx hb e he'
    · exfalso; obtain ⟨w, hw, q, _, hqr⟩ := exists_walk_to_cycleVerts_avoiding_edges γ p' hb
      have hw_mem : w ∈ p'.support :=
        hqr ▸ Walk.support_subset_support_append_left _ _ (Walk.end_mem_support _)
      have hax_not : s(a, x) ∉ (γ.edges : Set (Sym2 V)) := fun hm ↦
        hx (mem_cycleVerts_of_mem_edges γ (Sym2.eq_swap ▸ Finset.mem_coe.mp hm))
      exact hdisj a ha w hw (fun heq ↦ ha_not (heq ▸ hw_mem))
        (Walk.cons (deleteEdges_adj.mpr ⟨hadj, hax_not⟩) q).reachable

private lemma fin_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) : (1 : Fin m).1 = 1 := by
  cases m with | zero => omega | succ m' => cases m' with | zero => omega | succ _ => rfl

private lemma fin_add_one_val {m : ℕ} [NeZero m] (hm : 2 ≤ m) (i : Fin m) :
    (i + 1).1 = if i.1 + 1 < m then i.1 + 1 else 0 := by
  rw [Fin.val_add, fin_one_val hm]; split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i.1 + 1 = m by omega, Nat.mod_self]

/-- Any cycle edge incident to `v a` steps to `v (a + 1)` or `v (a - 1)` under a cyclic indexing
of `γ`. -/
theorem simpleCycle_step_of_mem_edges {m : ℕ} [NeZero m] {v : Fin m → V}
    (hv_inj : Function.Injective v) {γ : G.SimpleCycle} (hv_range : Set.range v = cycleVerts γ)
    (hedge_mem : ∀ e ∈ γ.edges, ∃ t : Fin m, e = s(v t, v (t + 1)))
    {a : Fin m} {y : V} (hmem : s(v a, y) ∈ γ.edges) :
    ∃ t c' : Fin m, y = v c' ∧ s(v a, y) = s(v t, v (t + 1)) ∧
      ((a = t ∧ c' = t + 1) ∨ (a = t + 1 ∧ c' = t)) := by
  obtain ⟨t, ht⟩ := hedge_mem _ hmem
  have hy_verts : y ∈ cycleVerts γ := mem_cycleVerts_of_mem_edges γ (Sym2.eq_swap ▸ hmem)
  rw [← hv_range] at hy_verts; obtain ⟨c', rfl⟩ := hy_verts
  refine ⟨t, c', rfl, ht, ?_⟩
  rcases Sym2.eq_iff.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hv_inj h1, hv_inj h2⟩
  · exact Or.inr ⟨hv_inj h1, hv_inj h2⟩

private lemma isometric_cycle_indexing_of_walk {γ : G.SimpleCycle}
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {u₀ : V} (c : G.Walk u₀ u₀) (hc : c.IsCycle) (hγ : SimpleCycle.ofWalk c hc = γ) :
    let v : Fin γ.length → V := fun i ↦ c.getVert i.1
    Function.Injective v ∧ Set.range v = cycleVerts γ ∧
      (∀ i : Fin γ.length, s(v i, v (i + 1)) ∈ γ.edges) ∧
      (∀ e ∈ γ.edges, ∃ i : Fin γ.length, e = s(v i, v (i + 1))) ∧
      (∀ i j : Fin γ.length, i ≤ j →
        G.dist (v i) (v j) = min (j.1 - i.1) (γ.length - j.1 + i.1)) := by
  subst hγ
  have hm3 : 3 ≤ (SimpleCycle.ofWalk c hc).length := (SimpleCycle.ofWalk c hc).three_le_length
  have hclen : c.length = (SimpleCycle.ofWalk c hc).length := (SimpleCycle.length_ofWalk c hc).symm
  let v : Fin (SimpleCycle.ofWalk c hc).length → V := fun i ↦ c.getVert i.1
  have hv_inj : Function.Injective v := fun i j hij ↦ Fin.ext (hc.getVert_injOn'
    (by simp only [Set.mem_ofPred_eq]; omega) (by simp only [Set.mem_ofPred_eq]; omega) hij)
  have hv_range : Set.range v = cycleVerts (SimpleCycle.ofWalk c hc) := by
    ext u; rw [mem_cycleVerts_ofWalk_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ c.getVert_mem_support i.1, fun hu ↦ ?_⟩
    obtain ⟨n, hn1, hn2⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    by_cases hnl : n < (SimpleCycle.ofWalk c hc).length
    · exact ⟨⟨n, hnl⟩, hn1⟩
    · exact ⟨⟨0, by omega⟩, by simpa [v, show n = c.length by omega] using hn1⟩
  have hv_next : ∀ (i : ℕ) (hi : i < (SimpleCycle.ofWalk c hc).length),
      v (⟨i, hi⟩ + 1) = c.getVert (i + 1) := fun i hi ↦ by
    dsimp only [v]; rw [fin_add_one_val (by omega)]; split_ifs with hi1
    · rfl
    · dsimp at hi1; simp [show i + 1 = c.length by omega]
  have hedge_next : ∀ i : Fin (SimpleCycle.ofWalk c hc).length,
      s(v i, v (i + 1)) ∈ (SimpleCycle.ofWalk c hc).edges := fun i ↦ by
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.mk_mem_edges_iff_exists]
    exact ⟨i.1, by omega, by rw [hv_next i.1 i.2]⟩
  have hedge_mem : ∀ e ∈ (SimpleCycle.ofWalk c hc).edges,
      ∃ i : Fin (SimpleCycle.ofWalk c hc).length, e = s(v i, v (i + 1)) := fun e he ↦ by
    rw [SimpleCycle.mem_edges_ofWalk_iff] at he
    induction e using Sym2.ind with | _ a b =>
      rw [Walk.mk_mem_edges_iff_exists] at he; obtain ⟨i, hi, heq⟩ := he
      exact ⟨⟨i, by omega⟩, heq.symm.trans (by rw [hv_next i (by omega)])⟩
  have hdist : ∀ i j : Fin (SimpleCycle.ofWalk c hc).length, i ≤ j →
      G.dist (v i) (v j) = min (j.1 - i.1) ((SimpleCycle.ofWalk c hc).length - j.1 + i.1) := by
    intro i j hij; apply le_antisymm
    · let w₁ : G.Walk (v i) (v j) := ((c.drop i.1).take (j.1 - i.1)).copy (by simp [v])
        (by simp [v, Nat.add_sub_of_le (Fin.le_def.mp hij)])
      let w₂ : G.Walk (v j) (v i) :=
        ((c.drop j.1).append (c.take i.1)).copy (by simp [v]) (by simp [v])
      have hle1 : G.dist (v i) (v j) ≤ j.1 - i.1 := (dist_le w₁).trans_eq
        (by simp only [w₁, Walk.length_copy, Walk.take_length, Walk.drop_length]; omega)
      have hle2 : G.dist (v i) (v j) ≤ (SimpleCycle.ofWalk c hc).length - j.1 + i.1 := by
        rw [dist_comm (u := v i) (v := v j)]
        exact (dist_le w₂).trans_eq (by
          simp only [w₂, Walk.length_copy, Walk.length_append, Walk.drop_length, Walk.take_length]
          omega)
      exact le_min hle1 hle2
    · obtain ⟨p, hp_path, hp_len⟩ := (Walk.reachable_of_mem_support
        (c.getVert_mem_support i.1) (c.getVert_mem_support j.1)).exists_path_of_dist
      have hp_edges := edges_subset_cycle_of_isPath hdisj p hp_path
        (hv_range ▸ Set.mem_range_self i) (hv_range ▸ Set.mem_range_self j)
      have hcyc_le : ∀ {x y : V} (q : G.Walk x y)
          (a b : Fin (SimpleCycle.ofWalk c hc).length), x = v a → y = v b →
          (∀ e ∈ q.edges, e ∈ (SimpleCycle.ofWalk c hc).edges) →
          cycDist (SimpleCycle.ofWalk c hc).length a b ≤ q.length := by
        intro x y q; induction q with
        | nil => rintro a b rfl hy _; rw [hv_inj hy, cycDist_self]; exact Nat.zero_le _
        | @cons x₁ y₁ z hxy q' ih =>
          rintro a b rfl rfl hq
          obtain ⟨t, c', rfl, _, hstep⟩ :=
            simpleCycle_step_of_mem_edges hv_inj hv_range hedge_mem (hq s(v a, y₁) (by simp))
          have h1v := fin_one_val (m := (SimpleCycle.ofWalk c hc).length) (by omega)
          have hstep_le : cycDist (SimpleCycle.ofWalk c hc).length a c' ≤ 1 := by
            have hdiff : (t + 1) - t = (1 : Fin (SimpleCycle.ofWalk c hc).length) := by abel
            rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [cycDist_comm, cycDist_def, hdiff, h1v]; exact min_le_right _ _
            · rw [cycDist_def, hdiff, h1v]; exact min_le_right _ _
          have hih := ih c' b rfl rfl (fun e he ↦ hq e (by simp [he]))
          have htri := cycDist_triangle a c' b; simp only [Walk.length_cons]; omega
      rw [← hp_len, ← cycDist_eq_of_le hij]; exact hcyc_le p i j rfl rfl hp_edges
  exact ⟨hv_inj, hv_range, hedge_next, hedge_mem, hdist⟩

/-- Under the disjoint-component condition on `γ`, the vertices of `γ` admit a cyclic isometric
indexing `v : Fin γ.length → V`. -/
theorem exists_isometric_cycle_indexing_of_disjoint (γ : G.SimpleCycle)
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v) :
    ∃ v : Fin γ.length → V, Function.Injective v ∧ Set.range v = cycleVerts γ ∧
      (∀ i : Fin γ.length, s(v i, v (i + 1)) ∈ γ.edges) ∧
      (∀ i j : Fin γ.length, i ≤ j →
        G.dist (v i) (v j) = min (j.1 - i.1) (γ.length - j.1 + i.1)) := by
  obtain ⟨u₀, c, hc, hγ⟩ := γ.exists_ofWalk_eq
  obtain ⟨h1, h2, h3, -, h5⟩ := isometric_cycle_indexing_of_walk hdisj c hc hγ
  exact ⟨_, h1, h2, h3, h5⟩

private lemma exists_cycle_walk_last_edge_eq (γ : G.SimpleCycle) {e : Sym2 V} (he : e ∈ γ.edges) :
    ∃ (u₀ : V) (c : G.Walk u₀ u₀) (hc : c.IsCycle), SimpleCycle.ofWalk c hc = γ ∧
      s(c.penultimate, u₀) = e := by
  classical
  obtain ⟨u, c, hc, hγ⟩ := γ.exists_ofWalk_eq
  have hec : e ∈ c.edges := by rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff] at he; exact he
  induction e using Sym2.ind with | _ a b =>
    have ha : a ∈ c.support := c.fst_mem_support_of_mem_edges hec
    let c₁ := c.rotate a ha; have hc₁ : c₁.IsCycle := hc.rotate ha
    have hγ₁ : SimpleCycle.ofWalk c₁ hc₁ = γ := hγ ▸ SimpleCycle.ofWalk_rotate c hc ha
    have hec₁ : s(a, b) ∈ c₁.edges := by
      rw [← hγ₁, SimpleCycle.mem_edges_ofWalk_iff] at he; exact he
    match c₁, hc₁, hγ₁, hec₁ with
    | .nil, hc₁, _, _ => exact (Walk.not_isCycle_nil hc₁).elim
    | .cons (v := w) hadj q, hc₁, hγ₁, hec₁ =>
      rcases List.mem_cons.mp (Walk.edges_cons hadj q ▸ hec₁) with heq | hq
      · have hbw : b = w :=
          (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2) (fun h ↦ (hadj.ne h.1).elim)
        refine ⟨a, (Walk.cons hadj q).reverse, hc₁.reverse, ?_, ?_⟩
        · rw [← hγ₁]; exact SimpleCycle.ofWalk_reverse (Walk.cons hadj q) hc₁
        · rw [Walk.penultimate_reverse, Walk.snd_cons, ← hbw, Sym2.eq_swap]
      · have hbp : b = (Walk.cons hadj q).penultimate := by
          have hqp : q.IsPath := ((Walk.cons_isCycle_iff q hadj).mp hc₁).1
          rw [Walk.penultimate_cons_of_not_nil hadj q (Walk.not_nil_of_isCycle_cons hc₁)]
          exact hqp.eq_penultimate_of_mem_edges hq
        exact ⟨a, Walk.cons hadj q, hc₁, hγ₁, by rw [← hbp, Sym2.eq_swap]⟩

/-- Given a specified cycle edge `e ∈ γ.edges`, the vertices of `γ` admit an isometric indexing
`v : Fin γ.length → V` in `G` whose restriction to `G \ {e}` is isometric to the path
`0, 1, ..., γ.length - 1` with deleted closing edge `e = s(v (γ.length - 1), v 0)`. -/
theorem deleteEdges_singleton_cycle_dist_eq {γ : G.SimpleCycle}
    (hdisj : ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v)
    {e : Sym2 V} (he : e ∈ γ.edges) :
    ∃ v : Fin γ.length → V, Function.Injective v ∧ Set.range v = cycleVerts γ ∧
      (∀ e' ∈ γ.edges, ∃ i : Fin γ.length, e' = s(v i, v (i + 1))) ∧
      (∀ i j : Fin γ.length, i ≤ j →
        G.dist (v i) (v j) = min (j.1 - i.1) (γ.length - j.1 + i.1)) ∧
      (∀ i j : Fin γ.length, i ≤ j →
        (G.deleteEdges {e}).dist (v i) (v j) = j.1 - i.1) ∧
      e = s(v ⟨γ.length - 1, by have := γ.three_le_length; omega⟩,
        v ⟨0, by have := γ.three_le_length; omega⟩) := by
  classical
  obtain ⟨u₀, c, hc, hγ, hlast⟩ := exists_cycle_walk_last_edge_eq γ he
  obtain ⟨hv_inj, hv_range, _, hedge_mem, hdist⟩ := isometric_cycle_indexing_of_walk hdisj c hc hγ
  have hm3 : 3 ≤ γ.length := γ.three_le_length
  have hclen : c.length = γ.length := by rw [← hγ, SimpleCycle.length_ofWalk]
  let v : Fin γ.length → V := fun i ↦ c.getVert i.1
  have he_eq : e = s(v ⟨γ.length - 1, by omega⟩, v ⟨0, by omega⟩) := by
    dsimp [v]; rw [← hclen, Walk.getVert_zero, ← hlast]
  refine ⟨v, hv_inj, hv_range, hedge_mem, hdist, ?_, he_eq⟩
  intro i j hij
  let w₁ : G.Walk (v i) (v j) := ((c.drop i.1).take (j.1 - i.1)).copy (by simp [v])
    (by simp [v, Nat.add_sub_of_le (Fin.le_def.mp hij)])
  have hw₁_avoid : e ∉ w₁.edges := fun hmem ↦ by
    have hlast_idx : c.edges[c.length - 1]'(by rw [Walk.length_edges]; omega) = e := by
      rw [Walk.getElem_edges, show c.length - 1 + 1 = c.length by omega, Walk.getVert_length]
      exact hlast
    have hw₁_edges : w₁.edges = (c.edges.drop i.1).take (j.1 - i.1) := by
      simp [w₁, Walk.edges_copy, Walk.edges_take, Walk.edges_drop]
    rw [hw₁_edges] at hmem; obtain ⟨k, hk, hke⟩ := List.mem_iff_getElem.mp hmem
    have hlt_len : k < j.1 - i.1 := lt_of_lt_of_le hk (List.length_take_le _ _)
    have hget : c.edges[i.1 + k]'(by rw [Walk.length_edges]; omega) = e := by
      rw [List.getElem_take, List.getElem_drop] at hke; exact hke
    have hidx_eq : i.1 + k = c.length - 1 := (hc.isTrail.edges_nodup.getElem_inj_iff
      (i := i.1 + k) (j := c.length - 1)).mp (hget.trans hlast_idx.symm)
    omega
  apply le_antisymm
  · exact (dist_le (w₁.toDeleteEdge e hw₁_avoid)).trans_eq (by
      simp only [Walk.length_transfer, w₁, Walk.length_copy, Walk.take_length, Walk.drop_length]
      omega)
  · obtain ⟨p, hp_path, hp_len⟩ := (w₁.toDeleteEdge e hw₁_avoid).reachable.exists_path_of_dist
    let pG := p.mapLe (deleteEdges_le {e})
    have hp_edges : ∀ e' ∈ pG.edges, e' ∈ γ.edges ∧ e' ≠ e := fun e' he' ↦ by
      refine ⟨edges_subset_cycle_of_isPath hdisj pG (hp_path.mapLe _)
        (hv_range ▸ Set.mem_range_self i) (hv_range ▸ Set.mem_range_self j) e' he', ?_⟩
      rw [Walk.edges_mapLe_eq_edges] at he'
      have hs := p.edges_subset_edgeSet he'; rw [edgeSet_deleteEdges] at hs
      exact fun heq ↦ hs.2 (heq ▸ rfl)
    have hdiff_le : ∀ {x y : V} (q : G.Walk x y) (a b : Fin γ.length),
        x = v a → y = v b → (∀ e' ∈ q.edges, e' ∈ γ.edges ∧ e' ≠ e) →
        (b.1 : ℤ) - a.1 ≤ q.length := by
      intro x y q; induction q with
      | nil => rintro a b rfl hy _; rw [hv_inj hy]; simp
      | @cons x₁ y₁ z hxy q' ih =>
        rintro a b rfl rfl hq
        obtain ⟨hmem, hne_e⟩ := hq s(v a, y₁) (by simp)
        obtain ⟨t, c', rfl, ht, hstep⟩ :=
          simpleCycle_step_of_mem_edges hv_inj hv_range hedge_mem hmem
        have ht_ne : t.1 ≠ γ.length - 1 := fun hlast_t ↦ hne_e <| by
          have ht_val : t.1 = γ.length - 1 := hlast_t
          have ht1_val : (t + 1).1 = 0 := by
            rw [fin_add_one_val (by omega)]; split_ifs <;> omega
          rw [ht, he_eq]; dsimp only [v]; rw [ht_val, ht1_val]
        have ht1_val : (t + 1).1 = t.1 + 1 := by
          rw [fin_add_one_val (by omega)]; split_ifs <;> omega
        have hih := ih c' b rfl rfl (fun e' he' ↦ hq e' (by simp [he']))
        simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
        rcases hstep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hle_z := hdiff_le pG i j rfl rfl hp_edges
    rw [Walk.length_mapLe, hp_len] at hle_z; omega

/-- In any unicyclic graph `G`, distinct vertices of a simple cycle `γ` lie in distinct connected
components of `G \ γ.edges`. -/
theorem isUnicyclic_deleteEdges_cycle_not_reachable [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) (γ : G.SimpleCycle) :
    ∀ u ∈ cycleVerts γ, ∀ v ∈ cycleVerts γ, u ≠ v →
      ¬ (G.deleteEdges (γ.edges : Set (Sym2 V))).Reachable u v := by
  classical
  intro u hu v hv huv ⟨q⟩; let q_path := q.toPath.1
  obtain ⟨e₁, he₁⟩ := List.exists_mem_of_ne_nil q_path.edges
    (Walk.edges_eq_nil.not.mpr (Walk.not_nil_of_ne huv))
  have he₁_not : e₁ ∉ γ.edges := fun hm ↦ by
    have hs := q_path.edges_subset_edgeSet he₁; rw [edgeSet_deleteEdges] at hs
    exact hs.2 (Finset.mem_coe.mpr hm)
  obtain ⟨e₂, he₂⟩ : γ.edges.Nonempty := Finset.card_pos.mp
    (by have := γ.three_le_length; rw [← SimpleCycle.length_def]; omega)
  have hTree : (G.deleteEdges {e₂}).IsTree := hG.deleteEdge_isTree_of_mem he₂
  have hq_avoid : e₂ ∉ q_path.edges := fun hm ↦ by
    have hs := q_path.edges_subset_edgeSet hm; rw [edgeSet_deleteEdges] at hs
    exact hs.2 (Finset.mem_coe.mpr he₂)
  let p₁ : (G.deleteEdges {e₂}).Path u v :=
    ⟨(q_path.mapLe (deleteEdges_le _)).toDeleteEdge e₂ (by simpa using hq_avoid),
      (q.toPath.2.mapLe _).transfer _⟩
  obtain ⟨u₀, c, hc, hγ⟩ := γ.exists_ofWalk_eq
  have hu_c : u ∈ c.support := (mem_cycleVerts_ofWalk_iff c hc u).mp (hγ ▸ hu)
  have hv_c : v ∈ c.support := (mem_cycleVerts_ofWalk_iff c hc v).mp (hγ ▸ hv)
  let c' := c.rotate u hu_c; have hc' : c'.IsCycle := hc.rotate hu_c
  have hv_c' : v ∈ c'.support := (Walk.mem_support_rotate_iff c u hu_c).mpr hv_c
  have hc'_edges : ∀ e ∈ c'.edges, e ∈ γ.edges := fun e he ↦ by
    have hγ' : SimpleCycle.ofWalk c' hc' = γ := hγ ▸ SimpleCycle.ofWalk_rotate c hc hu_c
    rwa [← hγ', SimpleCycle.mem_edges_ofWalk_iff]
  have hnot_or : e₂ ∉ (c'.takeUntil v hv_c').edges ∨
      e₂ ∉ (c'.dropUntil v hv_c').reverse.edges := by
    by_cases h1 : e₂ ∈ (c'.takeUntil v hv_c').edges
    · exact Or.inr fun h2 ↦ hc'.isTrail.disjoint_edges_takeUntil_dropUntil hv_c' h1
        (by rwa [Walk.edges_reverse, List.mem_reverse] at h2)
    · exact Or.inl h1
  have hex_path : ∃ p₂ : (G.deleteEdges {e₂}).Path u v,
      ∀ e ∈ (p₂ : (G.deleteEdges {e₂}).Walk u v).edges, e ∈ γ.edges := by
    rcases hnot_or with h1 | h2
    · exact ⟨⟨(c'.takeUntil v hv_c').toDeleteEdge e₂ h1,
          (hc'.isPath_takeUntil hv_c').transfer _⟩, fun e he ↦
        hc'_edges e (Walk.edges_takeUntil_subset_edges _ _ (Walk.edges_transfer _ _ ▸ he))⟩
    · have hpath2 : (c'.dropUntil v hv_c').reverse.IsPath := by
        rw [Walk.isPath_reverse_iff]; rw [← Walk.take_spec c' hv_c'] at hc'
        exact hc'.isPath_of_append_right (Walk.not_nil_of_ne huv)
      exact ⟨⟨(c'.dropUntil v hv_c').reverse.toDeleteEdge e₂ h2, hpath2.transfer _⟩, fun e he ↦
        hc'_edges e (Walk.edges_dropUntil_subset_edges _ _ (by
          simpa [Walk.edges_transfer, Walk.edges_reverse] using he))⟩
  obtain ⟨p₂, hp₂⟩ := hex_path
  have hpeq : p₁ = p₂ := (hTree.isAcyclic.subsingleton_path u v).elim p₁ p₂
  exact he₁_not (hp₂ e₁ (by rw [← hpeq]; simpa [p₁] using he₁))

end CycleComponentDecomposition

/-! ### 2. Resolving Pairs on Odd Unicyclic Cycles -/

section OddUnicyclicCycle

variable {V : Type*}

/-- Every pair of distinct vertices on the cycle of an odd unicyclic graph resolves the cycle. -/
theorem isUnicyclic_resolves_cycleVerts_of_odd_length [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {γ : G.SimpleCycle} (hodd : Odd γ.length)
    {s t u w : V} (hs : s ∈ cycleVerts γ) (ht : t ∈ cycleVerts γ) (hst : s ≠ t)
    (hu : u ∈ cycleVerts γ) (hw : w ∈ cycleVerts γ) (huw : u ≠ w) :
    G.dist s u ≠ G.dist s w ∨ G.dist t u ≠ G.dist t w := by
  obtain ⟨v, -, hv_range, -, hdist⟩ :=
    exists_isometric_cycle_indexing_of_disjoint γ (isUnicyclic_deleteEdges_cycle_not_reachable hG γ)
  rw [← hv_range] at hs ht hu hw
  exact resolves_range_of_odd_cycle_dist γ.three_le_length hodd hdist hs ht hst hu hw huw

end OddUnicyclicCycle

end Papers.arxiv_2111_07845

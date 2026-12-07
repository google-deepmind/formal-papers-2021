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

public import Papers.arxiv_2106_03080.Defs
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-!
# Doubly Resolving Bases, Twin Invariance, and Order--Diameter Bounds

This module formalizes the general properties of doubly resolving sets and doubly bases, twin
transposition invariance, and the order--diameter upper bound with path-graph sharpness from
Mohsen Jannesari, *On doubly resolving sets in graphs* (`arXiv:2106.03080v2`), building directly
on the canonical `PaperLib` carriers `SimpleGraph.DoublyResolves`,
`SimpleGraph.IsDoublyResolvingSet`, `SimpleGraph.doublyMetricDim`,
`SimpleGraph.IsDoublyResolvingBasis`, and `SimpleGraph.AreTwins`:

1. **Doubly resolving set and basis API bridges**: vertex-difference characterizations
   (`doublyResolves_iff_sub_ne_verts`, `not_doublyResolves_iff_sub_eq_verts`,
   `not_isDoublyResolvingSet_of_forall_sub_eq`), `Set.ncard` lower/upper bounds, existence of a
   doubly basis (`exists_isDoublyResolvingBasis`), graph-isomorphism invariance
   (`isDoublyResolvingBasis_image_iso_iff`), and minimal-cardinality characterization
   (`isDoublyResolvingBasis_iff_min_ncard`).
2. **Section 1 recalls from `PaperLib`**: lower bound `2 ≤ G.doublyMetricDim`
   (`two_le_doublyMetricDim`), upper bound `G.doublyMetricDim ≤ |V| - 1`
   (`doublyMetricDim_le_card_sub_one`), and exact values on complete graphs, paths, and cycles
   (`doublyMetricDim_completeGraph`, `doublyMetricDim_completeGraph_fin`,
   `doublyMetricDim_pathGraph_eq_two`, `doublyMetricDim_cycleGraph_eq`).
3. **Reduction and shortest-path obstruction criteria**: self-resolution of members of `W`
   (`doublyResolves_self`, `exists_doublyResolves_of_mem`, `isDoublyResolvingSet_iff_notMem`)
   and the shortest-path condition when an element of `W` is not doubly resolved from a vertex
   (`exists_shortest_isPath_mem_of_not_doublyResolves`).
4. **Twin-pair structure**: the twin transposition automorphism `swapIsoOfAreTwins`, distance
   invariance (`edist_eq_of_areTwins`, `dist_eq_of_areTwins`), forced membership of at least one
   twin (`mem_or_mem_of_areTwins_of_isDoublyResolvingSet`), twin replacement
   (`isDoublyResolvingSet_diff_singleton_union_of_areTwins`), and the pairwise-twin intersection
   bound (`ncard_sub_one_le_ncard_inter_of_pairwise_areTwins`).
5. **Order--diameter upper bound and path sharpness**: `G.doublyMetricDim ≤ |V| - G.diam + 1`
   (`doublyMetricDim_le_card_sub_diam_add_one`), exact path distances and diameter
   (`dist_pathGraph`, `diam_pathGraph`), and sharpness on `pathGraph n`
   (`doublyMetricDim_pathGraph_eq_sub_diam_add_one`).

## Source correspondence

* Section 1 (`main.tex`, lines 105--124): API bridges and
  `two_le_doublyMetricDim`.
* `` (lines 125--127): `doublyMetricDim_le_card_sub_one`.
* `` (lines 130--132): `doublyMetricDim_completeGraph`,
  `doublyMetricDim_completeGraph_fin`.
* `` (lines 133--135, 246--247): `doublyMetricDim_pathGraph_eq_two`,
  `dist_pathGraph`, `diam_pathGraph`, `doublyMetricDim_pathGraph_eq_sub_diam_add_one`.
* `` (lines 136--143): `doublyMetricDim_cycleGraph_eq`.
* `` (lines 159--172): `doublyResolves_self`,
  `exists_doublyResolves_of_mem`, `isDoublyResolvingSet_iff_notMem`,
  `exists_shortest_isPath_mem_of_not_doublyResolves`.
* `` (lines 175--192): `swapIsoOfAreTwins`, `edist_eq_of_areTwins`,
  `dist_eq_of_areTwins`, `mem_or_mem_of_areTwins_of_isDoublyResolvingSet`,
  `isDoublyResolvingSet_diff_singleton_union_of_areTwins`,
  `ncard_sub_one_le_ncard_inter_of_pairwise_areTwins`.
* `` (lines 230--245): `doublyMetricDim_le_card_sub_diam_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03080

open SimpleGraph

/-! ### 1. Doubly Resolving Set and Basis API Bridges -/

section ApiBridges

variable {V V' : Type*}

/-- In a connected graph `G`, vertices `x` and `y` doubly resolve `u` and `v` if and only if
$d_G(v, x) - d_G(u, x) \neq d_G(v, y) - d_G(u, y)$ in $\mathbb{Z}$. -/
theorem doublyResolves_iff_sub_ne_verts {G : SimpleGraph V} (hconn : G.Connected) {x y u v : V} :
    G.DoublyResolves x y u v ↔
      (G.dist v x : ℤ) - (G.dist u x : ℤ) ≠ (G.dist v y : ℤ) - (G.dist u y : ℤ) := by
  rw [hconn.doublyResolves_iff_sub_ne]
  omega

/-- Negated vertex-difference characterization of `SimpleGraph.DoublyResolves` on a connected
graph `G`. -/
theorem not_doublyResolves_iff_sub_eq_verts {G : SimpleGraph V} (hconn : G.Connected)
    {x y u v : V} :
    ¬ G.DoublyResolves x y u v ↔
      (G.dist v x : ℤ) - (G.dist u x : ℤ) = (G.dist v y : ℤ) - (G.dist u y : ℤ) := by
  rw [doublyResolves_iff_sub_ne_verts hconn, not_ne_iff]

/-- If two distinct vertices `u ≠ v` in a connected graph `G` have constant signed distance
difference `c` to every `w ∈ W`, then `W` is not a doubly resolving set for `G`. -/
theorem not_isDoublyResolvingSet_of_forall_sub_eq {G : SimpleGraph V} (hconn : G.Connected)
    {W : Set V} {u v : V} (huv : u ≠ v) {c : ℤ}
    (hc : ∀ w ∈ W, (G.dist v w : ℤ) - (G.dist u w : ℤ) = c) :
    ¬ G.IsDoublyResolvingSet W := by
  intro hW
  obtain ⟨x, hx, y, hy, hxy⟩ := hW huv
  rw [doublyResolves_iff_sub_ne_verts hconn] at hxy
  exact hxy ((hc x hx).trans (hc y hy).symm)

/-- On a finite vertex type, any doubly resolving set `W : Set V` satisfies
`G.doublyMetricDim ≤ W.ncard`. -/
theorem doublyMetricDim_le_ncard [Finite V] {G : SimpleGraph V} {W : Set V}
    (hW : G.IsDoublyResolvingSet W) : G.doublyMetricDim ≤ W.ncard := by
  have hfin : W.Finite := Set.toFinite W
  rw [Set.ncard_eq_toFinset_card W hfin]
  exact doublyMetricDim_le_of_isDoublyResolvingSet (by simpa using hW)

/-- On a finite vertex type, `k ≤ G.doublyMetricDim` holds if and only if every doubly resolving
set has `Set.ncard` at least `k`. -/
theorem le_doublyMetricDim_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.doublyMetricDim ↔ ∀ W : Set V, G.IsDoublyResolvingSet W → k ≤ W.ncard := by
  refine ⟨fun hk W hW ↦ hk.trans (doublyMetricDim_le_ncard hW), fun h ↦ ?_⟩
  obtain ⟨W, hcard, hW⟩ := G.exists_finset_card_eq_doublyMetricDim
  simpa [Set.ncard_coe_finset, hcard] using h (W : Set V) hW

/-- Every doubly resolving set on a nontrivial finite vertex type contains at least `2` vertices. -/
theorem two_le_ncard_of_isDoublyResolvingSet [Finite V] [Nontrivial V] {G : SimpleGraph V}
    {W : Set V} (hW : G.IsDoublyResolvingSet W) : 2 ≤ W.ncard := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨x, hx, y, hy, hres⟩ := hW huv
  have hxy : x ≠ y := by
    rintro rfl
    exact G.not_doublyResolves_self_left x u v hres
  have hsub : ({x, y} : Set V) ⊆ W := by
    intro z hz
    rcases hz with rfl | rfl <;> assumption
  calc
    2 = ({x, y} : Set V).ncard := (Set.ncard_pair hxy).symm
    _ ≤ W.ncard := Set.ncard_le_ncard hsub (Set.toFinite W)

/-- Every graph on a finite vertex type possesses at least one doubly resolving basis. -/
theorem exists_isDoublyResolvingBasis [Finite V] (G : SimpleGraph V) :
    ∃ B : Set V, G.IsDoublyResolvingBasis B := by
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_doublyMetricDim
  exact ⟨(S : Set V), (G.isDoublyResolvingBasis_iff (S : Set V)).mpr
    ⟨S.finite_toSet, hS, by simp [Set.ncard_coe_finset, hcard]⟩⟩

/-- Graph isomorphisms preserve and reflect doubly resolving bases. -/
theorem isDoublyResolvingBasis_image_iso_iff {G : SimpleGraph V} {H : SimpleGraph V'}
    (e : G ≃g H) {B : Set V} :
    H.IsDoublyResolvingBasis (e '' B) ↔ G.IsDoublyResolvingBasis B := by
  rw [H.isDoublyResolvingBasis_iff, G.isDoublyResolvingBasis_iff, e.isDoublyResolvingSet_iff,
    ← e.doublyMetricDim_eq, Set.ncard_image_of_injective _ e.injective,
    Set.finite_image_iff e.injective.injOn]

/-- On a finite vertex type, `B` is a doubly resolving basis of `G` if and only if `B` is a doubly
resolving set of minimum `Set.ncard` among all doubly resolving sets of `G`. -/
theorem isDoublyResolvingBasis_iff_min_ncard [Finite V] {G : SimpleGraph V} {B : Set V} :
    G.IsDoublyResolvingBasis B ↔
      G.IsDoublyResolvingSet B ∧ ∀ W : Set V, G.IsDoublyResolvingSet W → B.ncard ≤ W.ncard := by
  rw [G.isDoublyResolvingBasis_iff]
  refine ⟨fun ⟨_, hB, hcard⟩ ↦ ⟨hB, fun W hW ↦ hcard ▸ doublyMetricDim_le_ncard hW⟩,
    fun ⟨hB, hmin⟩ ↦ ⟨Set.toFinite B, hB, ?_⟩⟩
  apply le_antisymm _ (doublyMetricDim_le_ncard hB)
  obtain ⟨W, hcard, hW⟩ := G.exists_finset_card_eq_doublyMetricDim
  simpa [Set.ncard_coe_finset, hcard] using hmin (W : Set V) hW

end ApiBridges

/-! ### 2. Section 1 Recalls from `PaperLib` -/

section SectionOneRecalls

variable {V : Type*}

/-- Every graph on a nontrivial finite vertex type has doubly resolving number at least `2`. -/
theorem two_le_doublyMetricDim [Finite V] [Nontrivial V] (G : SimpleGraph V) :
    2 ≤ G.doublyMetricDim :=
  G.two_le_doublyMetricDim_of_nontrivial

/-- For every connected graph `G` on `n ≥ 3` vertices, $\psi(G) \le n - 1$. -/
theorem doublyMetricDim_le_card_sub_one [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hn : 3 ≤ Fintype.card V) : G.doublyMetricDim ≤ Fintype.card V - 1 := by
  simpa [Nat.card_eq_fintype_card] using
    hconn.doublyMetricDim_le_card_sub_one (by simpa [Nat.card_eq_fintype_card] using hn)

/-- For every finite vertex type `V` with `|V| ≥ 2`, the doubly resolving number of the complete
graph `completeGraph V` equals `max (|V| - 1) 2`. -/
theorem doublyMetricDim_completeGraph [Fintype V] (hn : 2 ≤ Fintype.card V) :
    (completeGraph V).doublyMetricDim = max (Fintype.card V - 1) 2 :=
  (doublyMetricDim_top hn).trans (Nat.max_comm _ _)

/-- Exact doubly resolving number of `completeGraph (Fin n)` for `n ≥ 2`:
$\psi(K_n) = \max(n - 1, 2)$. -/
theorem doublyMetricDim_completeGraph_fin {n : ℕ} (hn : 2 ≤ n) :
    (completeGraph (Fin n)).doublyMetricDim = max (n - 1) 2 :=
  (doublyMetricDim_top_fin hn).trans (Nat.max_comm _ _)

/-- For every `n ≥ 2`, the doubly resolving number of the path graph `pathGraph n` is `2`. -/
theorem doublyMetricDim_pathGraph_eq_two {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).doublyMetricDim = 2 :=
  doublyMetricDim_pathGraph hn

/-- For every `n ≥ 3`, the doubly resolving number of the cycle graph `cycleGraph n` is `2` if
`n` is odd and `3` if `n` is even. -/
theorem doublyMetricDim_cycleGraph_eq {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).doublyMetricDim = if Odd n then 2 else 3 := by
  rw [doublyMetricDim_cycleGraph hn]
  by_cases h : Even n <;> simp [h, ← Nat.not_even_iff_odd]

end SectionOneRecalls

/-! ### 3. Reduction and Shortest-Path Obstruction Criteria -/

section CheckDoublyResolving

variable {V : Type*}

/-- Any two distinct vertices `x ≠ y` in a simple graph `G` doubly resolve themselves. -/
theorem doublyResolves_self {G : SimpleGraph V} {x y : V} (hxy : x ≠ y) :
    G.DoublyResolves x y x y := by
  rw [G.doublyResolves_iff, G.edist_self, G.edist_self, zero_add]
  intro h
  have h0 : G.edist x y = 0 := (add_eq_zero.mp h.symm).2
  exact hxy (G.edist_eq_zero_iff.mp h0)

/-- Any two distinct vertices `x, y ∈ W` are doubly resolved by `W` (specifically by `x` and `y`
themselves). -/
theorem exists_doublyResolves_of_mem {G : SimpleGraph V} {W : Set V} {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) (hxy : x ≠ y) :
    ∃ u ∈ W, ∃ v ∈ W, G.DoublyResolves u v x y :=
  ⟨x, hx, y, hy, doublyResolves_self hxy⟩

/-- Checking whether `W` is a doubly resolving set reduces to pairs of distinct vertices `u ≠ v`
not both belonging to `W`. -/
theorem isDoublyResolvingSet_iff_notMem {G : SimpleGraph V} (W : Set V) :
    G.IsDoublyResolvingSet W ↔
      ∀ ⦃u v : V⦄, u ≠ v → (u ∉ W ∨ v ∉ W) → ∃ x ∈ W, ∃ y ∈ W, G.DoublyResolves x y u v := by
  rw [G.isDoublyResolvingSet_iff]
  refine ⟨fun hW u v huv _ ↦ hW huv, fun h u v huv ↦ ?_⟩
  by_cases hu : u ∈ W
  · by_cases hv : v ∈ W
    · exact exists_doublyResolves_of_mem hu hv huv
    · exact h huv (Or.inr hv)
  · exact h huv (Or.inl hu)

/-- If `a ∈ W` and `b` are not doubly resolved by any pair of vertices in `W` inside a connected
graph `G`, then for every `w ∈ W` there exists a shortest path between `b` and `w` whose support
contains `a`. -/
theorem exists_shortest_isPath_mem_of_not_doublyResolves {G : SimpleGraph V} (hconn : G.Connected)
    {W : Set V} {a b : V} (ha : a ∈ W)
    (hnot : ¬ ∃ x ∈ W, ∃ y ∈ W, G.DoublyResolves x y a b) {w : V} (hw : w ∈ W) :
    ∃ p : G.Walk b w, p.IsPath ∧ p.length = G.dist b w ∧ a ∈ p.support := by
  have haw : ¬ G.DoublyResolves a w a b := fun hd ↦ hnot ⟨a, ha, w, hw, hd⟩
  rw [not_doublyResolves_iff_sub_eq_verts hconn, G.dist_self] at haw
  have hsum : G.dist b w = G.dist b a + G.dist a w := by omega
  obtain ⟨p₁, hp₁⟩ := hconn.exists_walk_length_eq_dist b a
  obtain ⟨p₂, hp₂⟩ := hconn.exists_walk_length_eq_dist a w
  refine ⟨p₁.append p₂, ?_, ?_, ?_⟩
  · apply Walk.isPath_of_length_eq_dist
    rw [Walk.length_append, hp₁, hp₂, hsum]
  · rw [Walk.length_append, hp₁, hp₂, hsum]
  · exact (p₁.mem_support_append_iff p₂).mpr (Or.inr p₂.start_mem_support)

end CheckDoublyResolving

/-! ### 4. Twins and Doubly Resolving Sets -/

section Twins

variable {V : Type*}

/-- The involutive graph automorphism of `G` transposing a pair of twin vertices `u` and `v` while
fixing every vertex outside `{u, v}`. -/
noncomputable def swapIsoOfAreTwins {G : SimpleGraph V} {u v : V} (htw : G.AreTwins u v) :
    G ≃g G := by
  classical
  refine ⟨Equiv.swap u v, ?_⟩
  have adj_swap : ∀ {a b : V}, G.Adj a b → G.Adj (Equiv.swap u v a) (Equiv.swap u v b) := by
    intro a b hadj
    by_cases hau : a = u
    · subst hau
      rw [Equiv.swap_apply_left]
      by_cases hbu : b = a
      · exact (G.irrefl (hbu ▸ hadj)).elim
      · by_cases hbv : b = v
        · subst hbv
          rw [Equiv.swap_apply_right]
          exact hadj.symm
        · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
          exact (htw.adj_iff hbu hbv).mp hadj
    · by_cases hav : a = v
      · subst hav
        rw [Equiv.swap_apply_right]
        by_cases hbu : b = u
        · subst hbu
          rw [Equiv.swap_apply_left]
          exact hadj.symm
        · by_cases hbv : b = a
          · exact (G.irrefl (hbv ▸ hadj)).elim
          · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
            exact (htw.adj_iff hbu hbv).mpr hadj
      · rw [Equiv.swap_apply_of_ne_of_ne hau hav]
        by_cases hbu : b = u
        · subst hbu
          rw [Equiv.swap_apply_left]
          exact ((htw.adj_iff hau hav).mp hadj.symm).symm
        · by_cases hbv : b = v
          · subst hbv
            rw [Equiv.swap_apply_right]
            exact ((htw.adj_iff hau hav).mpr hadj.symm).symm
          · rw [Equiv.swap_apply_of_ne_of_ne hbu hbv]
            exact hadj
  intro a b
  refine ⟨fun h ↦ ?_, adj_swap⟩
  simpa only [Equiv.swap_apply_self] using adj_swap h

@[simp]
theorem swapIsoOfAreTwins_apply_left {G : SimpleGraph V} {u v : V} (htw : G.AreTwins u v) :
    swapIsoOfAreTwins htw u = v := by
  classical
  change Equiv.swap u v u = v
  exact Equiv.swap_apply_left u v

@[simp]
theorem swapIsoOfAreTwins_apply_right {G : SimpleGraph V} {u v : V} (htw : G.AreTwins u v) :
    swapIsoOfAreTwins htw v = u := by
  classical
  change Equiv.swap u v v = u
  exact Equiv.swap_apply_right u v

@[simp]
theorem swapIsoOfAreTwins_apply_of_ne {G : SimpleGraph V} {u v x : V} (htw : G.AreTwins u v)
    (hxu : x ≠ u) (hxv : x ≠ v) : swapIsoOfAreTwins htw x = x := by
  classical
  change Equiv.swap u v x = x
  exact Equiv.swap_apply_of_ne_of_ne hxu hxv

@[simp]
theorem swapIsoOfAreTwins_apply_self {G : SimpleGraph V} {u v : V} (htw : G.AreTwins u v)
    (x : V) : swapIsoOfAreTwins htw (swapIsoOfAreTwins htw x) = x := by
  classical
  change Equiv.swap u v (Equiv.swap u v x) = x
  exact Equiv.swap_apply_self u v x

/-- Twin vertices `u` and `v` have equal extended distances to every third vertex `x ∉ {u, v}`. -/
theorem edist_eq_of_areTwins {G : SimpleGraph V} {u v : V} (htw : G.AreTwins u v) {x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) : G.edist u x = G.edist v x := by
  have heq := (swapIsoOfAreTwins htw).edist_eq u x
  rw [swapIsoOfAreTwins_apply_left, swapIsoOfAreTwins_apply_of_ne htw hxu hxv] at heq
  exact heq.symm

/-- Twin vertices `u` and `v` have equal distances to every third vertex `x ∉ {u, v}`. -/
theorem dist_eq_of_areTwins {G : SimpleGraph V} {u v : V} (htw : G.AreTwins u v) {x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) : G.dist u x = G.dist v x := by
  have heq := (swapIsoOfAreTwins htw).dist_eq u x
  rw [swapIsoOfAreTwins_apply_left, swapIsoOfAreTwins_apply_of_ne htw hxu hxv] at heq
  exact heq.symm

/-- Every doubly resolving set of `G` contains at least one vertex from every twin pair `u, v`. -/
theorem mem_or_mem_of_areTwins_of_isDoublyResolvingSet {G : SimpleGraph V} {u v : V} {W : Set V}
    (htw : G.AreTwins u v) (hW : G.IsDoublyResolvingSet W) : u ∈ W ∨ v ∈ W := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hu, hv⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hW htw.ne
  have hau : a ≠ u := fun h ↦ hu (h ▸ ha)
  have hav : a ≠ v := fun h ↦ hv (h ▸ ha)
  have hbu : b ≠ u := fun h ↦ hu (h ▸ hb)
  have hbv : b ≠ v := fun h ↦ hv (h ▸ hb)
  have hda : G.edist u a = G.edist v a := edist_eq_of_areTwins htw hau hav
  have hdb : G.edist u b = G.edist v b := edist_eq_of_areTwins htw hbu hbv
  simp [hda, hdb] at hab

/-- If `u` and `v` are twins in `G` and `W` is a doubly resolving set with `u ∈ W` and `v ∉ W`,
then replacing `u` by `v` produces another doubly resolving set `(W \ {u}) ∪ {v}`. -/
theorem isDoublyResolvingSet_diff_singleton_union_of_areTwins {G : SimpleGraph V} {u v : V}
    {W : Set V} (htw : G.AreTwins u v) (hW : G.IsDoublyResolvingSet W) (hu : u ∈ W) (hv : v ∉ W) :
    G.IsDoublyResolvingSet ((W \ {u}) ∪ {v}) := by
  have himg : swapIsoOfAreTwins htw '' W = (W \ {u}) ∪ {v} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      by_cases hwu : w = u
      · subst hwu
        rw [swapIsoOfAreTwins_apply_left]
        exact Or.inr rfl
      · have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
        rw [swapIsoOfAreTwins_apply_of_ne htw hwu hwv]
        exact Or.inl ⟨hw, hwu⟩
    · rintro (⟨hzW, hzu⟩ | rfl)
      · have hzv : z ≠ v := fun h ↦ hv (h ▸ hzW)
        exact ⟨z, hzW, swapIsoOfAreTwins_apply_of_ne htw hzu hzv⟩
      · exact ⟨u, hu, swapIsoOfAreTwins_apply_left htw⟩
  rw [← himg]
  exact (swapIsoOfAreTwins htw).isDoublyResolvingSet_iff.mpr hW

/-- If `S : Set V` is a set of pairwise twin vertices in a finite graph `G`, then any doubly
resolving set `W` misses at most one vertex of `S`, so `S.ncard - 1 ≤ (W ∩ S).ncard`. -/
theorem ncard_sub_one_le_ncard_inter_of_pairwise_areTwins [Finite V] {G : SimpleGraph V}
    {S W : Set V} (hS : S.Pairwise G.AreTwins) (hW : G.IsDoublyResolvingSet W) :
    S.ncard - 1 ≤ (W ∩ S).ncard := by
  have hsub_one : (S \ W).Subsingleton := by
    intro u hu v hv
    by_contra huv
    have htw : G.AreTwins u v := hS hu.1 hv.1 huv
    rcases mem_or_mem_of_areTwins_of_isDoublyResolvingSet htw hW with huW | hvW
    · exact hu.2 huW
    · exact hv.2 hvW
  have hle_one : (S \ W).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hsub_one
  have hcov : S ⊆ (W ∩ S) ∪ (S \ W) := fun x hx ↦ by
    by_cases hxW : x ∈ W
    · exact Or.inl ⟨hxW, hx⟩
    · exact Or.inr ⟨hx, hxW⟩
  have hcard : S.ncard ≤ (W ∩ S).ncard + (S \ W).ncard :=
    (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le (W ∩ S) (S \ W))
  omega

end Twins

/-! ### 5. Order--Diameter Upper Bound and Path Sharpness -/

section OrderDiameterAndPaths

variable {V : Type*}

private lemma dist_getVert_of_length_eq_dist {G : SimpleGraph V} (hconn : G.Connected)
    {u v : V} {p : G.Walk u v} (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i ∧ G.dist (p.getVert i) v = p.length - i := by
  have hle1 : G.dist u (p.getVert i) ≤ i := by
    simpa [Nat.min_eq_left hi] using G.dist_le (p.take i)
  have hle2 : G.dist (p.getVert i) v ≤ p.length - i := by
    simpa using G.dist_le (p.drop i)
  have htri : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v :=
    hconn.dist_triangle
  omega

/-- For every finite connected simple graph `G`, the doubly resolving number satisfies
$\psi(G) \le |V(G)| - \mathrm{diam}(G) + 1$. -/
theorem doublyMetricDim_le_card_sub_diam_add_one [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.doublyMetricDim ≤ Fintype.card V - G.diam + 1 := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hempty : G.IsDoublyResolvingSet ((∅ : Finset V) : Set V) :=
      fun u v huv ↦ (huv (@Subsingleton.elim V hsub u v)).elim
    exact (doublyMetricDim_le_of_isDoublyResolvingSet hempty).trans (by simp)
  · classical
    have : Nontrivial V := hnontriv
    have hd_ne : G.diam ≠ 0 := connected_iff_diam_ne_zero.mp hconn
    have hd_pos : 1 ≤ G.diam := Nat.one_le_iff_ne_zero.mpr hd_ne
    obtain ⟨u, v, huv_dist⟩ := G.exists_dist_eq_diam
    obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist u v
    have hp_diam : p.length = G.diam := hp_len.trans huv_dist
    let I : Finset ℕ := Finset.Ioo 0 G.diam
    let S : Finset V := I.image p.getVert
    have hinj : Set.InjOn p.getVert (I : Set ℕ) := by
      refine hp_path.getVert_injOn.mono fun i hi ↦ ?_
      simp only [I, Finset.coe_Ioo, Set.mem_Ioo, Set.mem_ofPred_eq] at hi ⊢
      omega
    have hS_card : S.card = G.diam - 1 := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ioo, Nat.sub_zero]
    have hu_not_S : u ∉ S := by
      intro huS
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp huS
      simp only [I, Finset.mem_Ioo] at hi
      have h0 : i = 0 := hp_path.getVert_injOn
        (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega)
        (hi_eq.trans p.getVert_zero.symm)
      omega
    have hv_not_S : v ∉ S := by
      intro hvS
      obtain ⟨i, hi, hi_eq⟩ := Finset.mem_image.mp hvS
      simp only [I, Finset.mem_Ioo] at hi
      have hd : i = p.length := hp_path.getVert_injOn
        (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq])
        (hi_eq.trans p.getVert_length.symm)
      omega
    have hS_lt_card : S.card < Fintype.card V :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hS_univ ↦
        hu_not_S (hS_univ ▸ Finset.mem_univ u))
    let W : Finset V := Sᶜ
    have huW : u ∈ (W : Set V) := by simp [W, hu_not_S]
    have hvW : v ∈ (W : Set V) := by simp [W, hv_not_S]
    have hone_side : ∀ {a b : V}, a ∈ (W : Set V) → b ∉ (W : Set V) →
        ∃ w₁ ∈ (W : Set V), ∃ w₂ ∈ (W : Set V), G.DoublyResolves w₁ w₂ a b := by
      intro a b haW hbW
      have hbS : b ∈ S := by simpa [W] using hbW
      obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hbS
      simp only [I, Finset.mem_Ioo] at hiI
      obtain ⟨hdu, hdv⟩ := dist_getVert_of_length_eq_dist hconn hp_len (by omega : i ≤ p.length)
      by_contra hnot
      have hau : ¬ G.DoublyResolves a u a (p.getVert i) :=
        fun hd ↦ hnot ⟨a, haW, u, huW, hd⟩
      have hav : ¬ G.DoublyResolves a v a (p.getVert i) :=
        fun hd ↦ hnot ⟨a, haW, v, hvW, hd⟩
      rw [not_doublyResolves_iff_sub_eq_verts hconn, G.dist_self,
        G.dist_comm (u := p.getVert i) (v := u), hdu] at hau
      rw [not_doublyResolves_iff_sub_eq_verts hconn, G.dist_self, hdv, hp_diam] at hav
      have htri : G.dist u v ≤ G.dist u a + G.dist a v := hconn.dist_triangle
      rw [huv_dist, G.dist_comm (u := u) (v := a)] at htri
      have hd0 : G.dist (p.getVert i) a = 0 := by omega
      exact hbW ((hconn.dist_eq_zero_iff.mp hd0).symm ▸ haW)
    have hW_res : G.IsDoublyResolvingSet (W : Set V) := by
      rw [isDoublyResolvingSet_iff_notMem]
      intro x y hxy hnotMem
      by_cases hxW : x ∈ (W : Set V)
      · exact hone_side hxW (hnotMem.resolve_left (not_not.mpr hxW))
      · by_cases hyW : y ∈ (W : Set V)
        · obtain ⟨w₁, hw₁, w₂, hw₂, hres⟩ := hone_side hyW hxW
          exact ⟨w₁, hw₁, w₂, hw₂, (G.doublyResolves_comm_right _ _ _ _).mpr hres⟩
        · have hxS : x ∈ S := by simpa [W] using hxW
          have hyS : y ∈ S := by simpa [W] using hyW
          obtain ⟨i, hiI, rfl⟩ := Finset.mem_image.mp hxS
          obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hyS
          simp only [I, Finset.mem_Ioo] at hiI hjI
          have hij : i ≠ j := fun h ↦ hxy (congrArg p.getVert h)
          obtain ⟨hdi_u, hdi_v⟩ :=
            dist_getVert_of_length_eq_dist hconn hp_len (by omega : i ≤ p.length)
          obtain ⟨hdj_u, hdj_v⟩ :=
            dist_getVert_of_length_eq_dist hconn hp_len (by omega : j ≤ p.length)
          refine ⟨u, huW, v, hvW, ?_⟩
          rw [doublyResolves_iff_sub_ne_verts hconn, G.dist_comm (u := p.getVert j) (v := u),
            G.dist_comm (u := p.getVert i) (v := u), hdi_u, hdj_u, hdi_v, hdj_v, hp_diam]
          omega
    have hcardW : W.card = Fintype.card V - G.diam + 1 := by
      rw [Finset.card_compl, hS_card]
      omega
    exact (doublyMetricDim_le_of_isDoublyResolvingSet hW_res).trans_eq hcardW

private lemma walk_length_pathGraph_ge {n : ℕ} {i j : Fin n} (p : (pathGraph n).Walk i j) :
    max i.1 j.1 - min i.1 j.1 ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    rw [pathGraph_adj] at hadj
    rw [Walk.length_cons]
    omega

private lemma dist_pathGraph_le_of_add {n : ℕ} :
    ∀ (k : ℕ) (i j : Fin n), i.1 + k = j.1 → (pathGraph n).dist i j ≤ k
  | 0, i, j, hij => by
    have heq : i = j := Fin.ext (by omega)
    subst heq
    simp
  | k + 1, i, j, hij => by
    have hn : n ≠ 0 := by omega
    have hconn : (pathGraph n).Connected := connected_pathGraph.mpr hn
    let m : Fin n := ⟨i.1 + 1, by omega⟩
    have hadj : (pathGraph n).Adj i m := pathGraph_adj.mpr (Or.inl rfl)
    have h1 : (pathGraph n).dist i m ≤ 1 := (pathGraph n).dist_le hadj.toWalk
    have hk : (pathGraph n).dist m j ≤ k := dist_pathGraph_le_of_add k m j (by simp [m]; omega)
    have htri : (pathGraph n).dist i j ≤ (pathGraph n).dist i m + (pathGraph n).dist m j :=
      hconn.dist_triangle
    omega

/-- Exact shortest-path distance in `pathGraph n`: for any `i, j : Fin n`,
`d(i, j) = max i.1 j.1 - min i.1 j.1`. -/
theorem dist_pathGraph {n : ℕ} (i j : Fin n) :
    (pathGraph n).dist i j = max i.1 j.1 - min i.1 j.1 := by
  have hn : n ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr hn
  apply le_antisymm
  · rcases le_total i.1 j.1 with hij | hji
    · have hle := dist_pathGraph_le_of_add (j.1 - i.1) i j (by omega)
      omega
    · rw [(pathGraph n).dist_comm]
      have hle := dist_pathGraph_le_of_add (i.1 - j.1) j i (by omega)
      omega
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist i j
    rw [← hp]
    exact walk_length_pathGraph_ge p

/-- Exact diameter of `pathGraph n`: `(pathGraph n).diam = n - 1` for every `n : ℕ`. -/
theorem diam_pathGraph {n : ℕ} : (pathGraph n).diam = n - 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · have hsub : Subsingleton (Fin n) := ⟨fun a b ↦ Fin.ext (by omega)⟩
    rw [diam_eq_zero.mpr (Or.inr hsub)]
    omega
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    apply le_antisymm
    · obtain ⟨u, v, huv⟩ := (pathGraph n).exists_dist_eq_diam
      rw [← huv, dist_pathGraph]
      omega
    · have hediam : (pathGraph n).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
      let u : Fin n := ⟨0, by omega⟩
      let v : Fin n := ⟨n - 1, by omega⟩
      have hle : (pathGraph n).dist u v ≤ (pathGraph n).diam := dist_le_diam hediam
      rw [dist_pathGraph] at hle
      simpa [u, v] using hle

/-- Path graphs `pathGraph n` (`n ≥ 2`) attain equality in the order--diameter upper bound
$\psi(P_n) = n - \mathrm{diam}(P_n) + 1 = 2$. -/
theorem doublyMetricDim_pathGraph_eq_sub_diam_add_one {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).doublyMetricDim = n - (pathGraph n).diam + 1 := by
  rw [doublyMetricDim_pathGraph hn, diam_pathGraph]
  omega

end OrderDiameterAndPaths

end Papers.arxiv_2106_03080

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

public import Papers.arxiv_2106_03080.Families
public import Papers.arxiv_2106_03080.UnicyclicStructure

import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Doubly Resolving Sets and Doubly Resolving Number of Unicyclic Graphs

This module formalizes the doubly resolving set constructions, sharp odd/even cycle-order upper
bounds, exact equality $\psi(G) = l(G)$, and concrete non-vacuity and sharpness witnesses for
unicyclic graphs from Section 4 of Mohsen Jannesari, *On doubly resolving sets in graphs*
(`arXiv:2106.03080v2`), on top of the canonical `PaperLib` carriers `SimpleGraph.leaves`,
`SimpleGraph.DoublyResolves`, `SimpleGraph.IsDoublyResolvingSet`, `SimpleGraph.doublyMetricDim`,
and `SimpleGraph.IsDoublyResolvingBasis`:

1. **Cycle-plus-leaves doubly resolving sets** (``): for any unicyclic
   graph `G` and doubly resolving set `W` of `uniqueCycleSubgraph G`, the union
   `(G.leaves : Set V) ∪ {v ∈ Subtype.val '' W | G.degree v = 2}` doubly resolves `G`
   (`isDoublyResolvingSet_leaves_union_degTwo`).
2. **Leaves as a doubly resolving set and doubly basis**
   (``): when every vertex in `W` has degree at least `3`
   in `G`, `(G.leaves : Set V)` is a doubly resolving set
   (`isDoublyResolvingSet_leaves_of_isUnicyclic`) and a doubly basis
   (`isDoublyResolvingBasis_leaves_of_isUnicyclic`).
3. **Bounds on the doubly resolving number of unicyclic graphs** (``):
   equivalence between non-isomorphism to a cycle and existence of a cycle vertex of degree at
   least `3` (`not_nonempty_iso_cycleGraph_iff`), together with the sharp parity bounds
   $l(G) \le \psi(G) \le l(G) + 1$ for odd cycle order and $l(G) \le \psi(G) \le l(G) + 2$ for
   even cycle order (`card_leaves_le_and_doublyMetricDim_le_of_isUnicyclic`,
   `doublyMetricDim_le_card_leaves_add_one_of_isUnicyclic_odd`,
   `doublyMetricDim_le_card_leaves_add_two_of_isUnicyclic_even`).
4. **Equality $\psi(G) = l(G)$** (``): if `uniqueCycleSubgraph G` admits a
   doubly basis `B` of vertices of degree at least `3` in `G`, then `G` is not a cycle and
   `G.doublyMetricDim = G.leaves.card` (`not_iso_cycleGraph_of_isDoublyResolvingBasis_deg_ge_three`,
   `doublyMetricDim_eq_card_leaves_of_isDoublyResolvingBasis`).
5. **Concrete non-vacuity and sharpness witnesses**: pendant-attached graphs on `cycleGraph 3` and
   `cycleGraph 4` (`unicyclicOddOnePendant`, `unicyclicOddTwoPendants`, `unicyclicEvenOnePendant`).

## Main declarations

* `Papers.arxiv_2106_03080.isDoublyResolvingSet_leaves_union_degTwo`
* `Papers.arxiv_2106_03080.isDoublyResolvingSet_leaves_of_isUnicyclic`,
  `Papers.arxiv_2106_03080.isDoublyResolvingBasis_leaves_of_isUnicyclic`
* `Papers.arxiv_2106_03080.not_nonempty_iso_cycleGraph_iff`,
  `Papers.arxiv_2106_03080.card_leaves_le_and_doublyMetricDim_le_of_isUnicyclic`,
  `Papers.arxiv_2106_03080.doublyMetricDim_le_card_leaves_add_one_of_isUnicyclic_odd`,
  `Papers.arxiv_2106_03080.doublyMetricDim_le_card_leaves_add_two_of_isUnicyclic_even`
* `Papers.arxiv_2106_03080.not_iso_cycleGraph_of_isDoublyResolvingBasis_deg_ge_three`,
  `Papers.arxiv_2106_03080.doublyMetricDim_eq_card_leaves_of_isDoublyResolvingBasis`
* `Papers.arxiv_2106_03080.unicyclicOddOnePendant`,
  `Papers.arxiv_2106_03080.unicyclicOddOnePendant_witness`,
  `Papers.arxiv_2106_03080.unicyclicOddTwoPendants`,
  `Papers.arxiv_2106_03080.unicyclicOddTwoPendants_witness`,
  `Papers.arxiv_2106_03080.unicyclicEvenOnePendant`,
  `Papers.arxiv_2106_03080.unicyclicEvenOnePendant_witness`

## Source correspondence

* `` (`main.tex`,
  lines 386--434): `isDoublyResolvingSet_leaves_of_isUnicyclic`,
  `isDoublyResolvingBasis_leaves_of_isUnicyclic`.
* `` (lines 435--446): `isDoublyResolvingSet_leaves_union_degTwo`.
* `` (lines 449--464): `not_nonempty_iso_cycleGraph_iff`,
  `card_leaves_le_and_doublyMetricDim_le_of_isUnicyclic`,
  `doublyMetricDim_le_card_leaves_add_one_of_isUnicyclic_odd`,
  `doublyMetricDim_le_card_leaves_add_two_of_isUnicyclic_even`.
* `` (lines 465--468):
  `not_iso_cycleGraph_of_isDoublyResolvingBasis_deg_ge_three`,
  `doublyMetricDim_eq_card_leaves_of_isDoublyResolvingBasis`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_03080

open SimpleGraph

/-! ### 1. Doubly Resolving Sets and Doubly Resolving Number of Unicyclic Graphs -/

section UnicyclicDoublyResolving

variable {V : Type*}

private lemma degree_cycleGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    (cycleGraph n).degree i = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  exact cycleGraph_degree_three_le

private lemma mem_support_of_mem_cycleVerts [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {u₀ x : V} {c : G.Walk u₀ u₀} (hc : c.IsCycle) (hx : x ∈ cycleVerts G) :
    x ∈ c.support :=
  (Set.ext_iff.mp (cycleVerts_eq_of_isCycle hG hc) x).mp hx

private lemma nontrivial_cycleVerts_of_isUnicyclic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) : Nontrivial (cycleVerts G) := by
  classical
  have hm3 : 3 ≤ cycleOrder G := three_le_cycleOrder_of_isUnicyclic hG
  rw [cycleOrder_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hm3
  exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)

private lemma dist_eq_add_of_notMem_of_mem_cycleBranch [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {x u z : V} (hx : x ∈ cycleVerts G)
    (hu : u ∈ ({x} ∪ cycleBranchVerts G x : Set V)) (hz : z ∉ cycleBranchVerts G x) :
    G.dist z u = G.dist z x + G.dist x u := by
  rw [G.dist_comm, dist_eq_add_of_mem_cycleBranch_of_notMem hG hx hu hz,
    G.dist_comm (u := u) (v := x), G.dist_comm (u := x) (v := z), add_comm]

private lemma exists_rep_in_leaves_union_degTwo [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {W : Set (cycleVerts G)} {w : cycleVerts G}
    (hw : w ∈ W) :
    ∃ w₁ ∈ ((G.leaves : Set V) ∪ {v ∈ Subtype.val '' W | G.degree v = 2}),
      w₁ ∈ ({w.1} ∪ cycleBranchVerts G w.1 : Set V) := by
  obtain ⟨γ, -, _⟩ := hG.existsUnique_simpleCycle
  obtain ⟨_, c, hc, _⟩ := γ.exists_ofWalk_eq
  have hw_supp : w.1 ∈ c.support := mem_support_of_mem_cycleVerts hG hc w.2
  have hdeg2 : 2 ≤ G.degree w.1 := two_le_degree_of_mem_cycle_support hc hw_supp
  by_cases h2 : G.degree w.1 = 2
  · exact ⟨w.1, Or.inr ⟨⟨w, hw, rfl⟩, h2⟩, Or.inl rfl⟩
  · obtain ⟨w₁, hw₁_br, hw₁_leaf⟩ := exists_mem_cycleBranchVerts_mem_leaves hG w.2 (by omega)
    exact ⟨w₁, Or.inl (Finset.mem_coe.mpr hw₁_leaf), Or.inr hw₁_br⟩

private lemma exists_mem_ne_val_of_isDoublyResolvingSet [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {W : Set (cycleVerts G)}
    (hW : (uniqueCycleSubgraph G).IsDoublyResolvingSet W) (x₀ : V) :
    ∃ y ∈ W, y.1 ≠ x₀ := by
  have _ : Nontrivial (cycleVerts G) := nontrivial_cycleVerts_of_isUnicyclic hG
  have hge2 : 2 ≤ W.ncard := two_le_ncard_of_isDoublyResolvingSet hW
  by_contra hall
  push Not at hall
  have hsub : W.Subsingleton := fun a ha b hb ↦ Subtype.ext ((hall a ha).trans (hall b hb).symm)
  have hle1 : W.ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hsub
  omega

private lemma notMem_cycleBranchVerts_of_mem_branch_or_self {G : SimpleGraph V}
    {w : cycleVerts G} {w₁ z : V} (hw₁ : w₁ ∈ ({w.1} ∪ cycleBranchVerts G w.1 : Set V))
    (hz : z ∈ cycleVerts G) (hwz : w.1 ≠ z) : w₁ ∉ cycleBranchVerts G z := by
  rcases hw₁ with rfl | hw₁_br
  · exact fun h ↦ (mem_cycleBranchVerts_iff.mp h).1 w.2
  · exact Set.disjoint_left.mp (disjoint_cycleBranchVerts_of_ne w.2 hz hwz) hw₁_br

private lemma exists_doublyResolves_of_mem_cycleVerts_notMem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {W : Set (cycleVerts G)}
    (hW : (uniqueCycleSubgraph G).IsDoublyResolvingSet W) {r s : V}
    (hr : r ∈ cycleVerts G) (hs : s ∉ cycleVerts G) :
    ∃ a ∈ ((G.leaves : Set V) ∪ {v ∈ Subtype.val '' W | G.degree v = 2}),
      ∃ b ∈ ((G.leaves : Set V) ∪ {v ∈ Subtype.val '' W | G.degree v = 2}),
        G.DoublyResolves a b r s := by
  let S : Set V := (G.leaves : Set V) ∪ {v ∈ Subtype.val '' W | G.degree v = 2}
  obtain ⟨t, ⟨ht, hs_br⟩, _⟩ := existsUnique_mem_cycleVerts_and_mem_cycleBranchVerts hG hs
  have hr_not_br : ∀ z : V, r ∉ cycleBranchVerts G z :=
    fun _ h ↦ (mem_cycleBranchVerts_iff.mp h).1 hr
  by_cases hrt : r = t
  · subst hrt
    obtain ⟨x₁, _, hx₁_leaf, hd_rx₁⟩ :=
      exists_mem_cycleBranchVerts_mem_leaves_dist_eq_add hG hr hs_br
    obtain ⟨y, hyW, hy_ne_r⟩ := exists_mem_ne_val_of_isDoublyResolvingSet hG hW r
    obtain ⟨y₁, hy₁S, hy₁_mem⟩ := exists_rep_in_leaves_union_degTwo hG hyW
    have hd_sy₁ := dist_eq_add_of_mem_cycleBranch_of_notMem hG hr (Or.inr hs_br)
      (notMem_cycleBranchVerts_of_mem_branch_or_self hy₁_mem hr hy_ne_r)
    have hd_rs_pos : 0 < G.dist r s := hG.1.pos_dist_of_ne (fun h ↦ hs (h ▸ hr))
    refine ⟨x₁, Or.inl (Finset.mem_coe.mpr hx₁_leaf), y₁, hy₁S, ?_⟩
    rw [doublyResolves_iff_sub_ne_verts hG.1, G.dist_comm (u := s) (v := r)] at *
    omega
  · have hne_sub : (⟨r, hr⟩ : cycleVerts G) ≠ ⟨t, ht⟩ := fun h ↦ hrt (congrArg Subtype.val h)
    obtain ⟨x, hxW, y, hyW, hres_rt⟩ := hW hne_sub
    have hxy_ne : x.1 ≠ y.1 := fun h ↦
      (uniqueCycleSubgraph G).not_doublyResolves_self_left x ⟨r, hr⟩ ⟨t, ht⟩
        (Subtype.ext h ▸ hres_rt)
    rw [doublyResolves_iff_sub_ne_verts (connected_uniqueCycleSubgraph hG),
      dist_uniqueCycleSubgraph hG, dist_uniqueCycleSubgraph hG,
      dist_uniqueCycleSubgraph hG, dist_uniqueCycleSubgraph hG] at hres_rt
    dsimp only at hres_rt
    have hbranch_eq : ∀ {w : cycleVerts G}, w ∈ W → w.1 ≠ t →
        ∃ w₁ ∈ S, (G.dist s w₁ : ℤ) - (G.dist r w₁ : ℤ) =
          (G.dist s t : ℤ) + (G.dist t w.1 : ℤ) - (G.dist r w.1 : ℤ) := by
      intro w hwW hwt
      obtain ⟨w₁, hw₁S, hw₁_mem⟩ := exists_rep_in_leaves_union_degTwo hG hwW
      have hd_sw₁ := dist_eq_add_of_mem_cycleBranch_of_notMem hG ht (Or.inr hs_br)
        (notMem_cycleBranchVerts_of_mem_branch_or_self hw₁_mem ht hwt)
      have hd_tw₁ := dist_eq_add_of_notMem_of_mem_cycleBranch hG w.2 hw₁_mem
        (fun h ↦ (mem_cycleBranchVerts_iff.mp h).1 ht)
      have hd_rw₁ := dist_eq_add_of_notMem_of_mem_cycleBranch hG w.2 hw₁_mem (hr_not_br w.1)
      exact ⟨w₁, hw₁S, by omega⟩
    have hit_case : ∀ {a b : cycleVerts G}, a.1 = t → b ∈ W → b.1 ≠ t →
        ∃ a₁ ∈ S, ∃ b₁ ∈ S, G.DoublyResolves a₁ b₁ r s := by
      intro a b hat hbW hbt
      obtain ⟨a₁, ha₁_br, ha₁_leaf, hd_aa₁⟩ :=
        exists_mem_cycleBranchVerts_mem_leaves_dist_eq_add hG a.2 (hat.symm ▸ hs_br)
      have hd_ra₁ := dist_eq_add_of_notMem_of_mem_cycleBranch hG a.2 (Or.inr ha₁_br)
        (hr_not_br a.1)
      obtain ⟨b₁, hb₁S, hdiff_b₁⟩ := hbranch_eq hbW hbt
      have htri : G.dist r b.1 ≤ G.dist r a.1 + G.dist a.1 b.1 := hG.1.dist_triangle
      have hd_as_pos : 0 < G.dist a.1 s := hG.1.pos_dist_of_ne (fun h ↦ hs (h ▸ a.2))
      refine ⟨a₁, Or.inl (Finset.mem_coe.mpr ha₁_leaf), b₁, hb₁S, ?_⟩
      rw [doublyResolves_iff_sub_ne_verts hG.1]
      subst hat
      rw [G.dist_comm (u := s) (v := a.1)] at hdiff_b₁
      omega
    by_cases hxt : x.1 = t
    · exact hit_case hxt hyW (hxt ▸ hxy_ne.symm)
    · by_cases hyt : y.1 = t
      · exact hit_case hyt hxW (hyt ▸ hxy_ne)
      · obtain ⟨x₁, hx₁S, hdx₁⟩ := hbranch_eq hxW hxt
        obtain ⟨y₁, hy₁S, hdy₁⟩ := hbranch_eq hyW hyt
        exact ⟨x₁, hx₁S, y₁, hy₁S, (doublyResolves_iff_sub_ne_verts hG.1).mpr (by omega)⟩

private lemma exists_doublyResolves_of_notMem_cycleVerts [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {W : Set (cycleVerts G)}
    (hW : (uniqueCycleSubgraph G).IsDoublyResolvingSet W) {r s : V}
    (hr : r ∉ cycleVerts G) (hs : s ∉ cycleVerts G) (hrs : r ≠ s) :
    ∃ a ∈ ((G.leaves : Set V) ∪ {v ∈ Subtype.val '' W | G.degree v = 2}),
      ∃ b ∈ ((G.leaves : Set V) ∪ {v ∈ Subtype.val '' W | G.degree v = 2}),
        G.DoublyResolves a b r s := by
  classical
  let S : Set V := (G.leaves : Set V) ∪ {v ∈ Subtype.val '' W | G.degree v = 2}
  obtain ⟨y, ⟨hy, hr_br⟩, _⟩ := existsUnique_mem_cycleVerts_and_mem_cycleBranchVerts hG hr
  obtain ⟨x, ⟨hx, hs_br⟩, _⟩ := existsUnique_mem_cycleVerts_and_mem_cycleBranchVerts hG hs
  by_cases hxy : x = y
  · subst hxy
    have hresT := isDoublyResolvingSet_leaves_of_isTree (isTree_cycleBranchTree hG hx)
    obtain ⟨u, hu_leaf, t, ht_leaf, hres_ut⟩ :=
      hresT
        (fun h : (⟨r, Or.inr hr_br⟩ : ({x} ∪ cycleBranchVerts G x : Set V)) = ⟨s, Or.inr hs_br⟩ ↦
          hrs (congrArg Subtype.val h))
    have hut_ne : u.1 ≠ t.1 := fun h ↦
      (cycleBranchTree G x).not_doublyResolves_self_left u ⟨r, Or.inr hr_br⟩ ⟨s, Or.inr hs_br⟩
        (Subtype.ext h ▸ hres_ut)
    rw [doublyResolves_iff_sub_ne_verts (isTree_cycleBranchTree hG hx).connected,
      dist_cycleBranchTree hG hx, dist_cycleBranchTree hG hx,
      dist_cycleBranchTree hG hx, dist_cycleBranchTree hG hx] at hres_ut
    change (G.dist s u.1 : ℤ) - (G.dist r u.1 : ℤ) ≠
      (G.dist s t.1 : ℤ) - (G.dist r t.1 : ℤ) at hres_ut
    have hleaf_to_S : ∀ {z : ({x} ∪ cycleBranchVerts G x : Set V)},
        z ∈ (cycleBranchTree G x).leaves → z.1 ≠ x → z.1 ∈ S := fun hz hzx ↦
      Or.inl (Finset.mem_coe.mpr (mem_leaves_of_mem_leaves_cycleBranchTree hG hx hz hzx))
    have hroot_replace : ∀ {a : ({x} ∪ cycleBranchVerts G x : Set V)},
        a ∈ (cycleBranchTree G x).leaves → a.1 ≠ x →
        ((G.dist s a.1 : ℤ) - (G.dist r a.1 : ℤ) ≠ (G.dist s x : ℤ) - (G.dist r x : ℤ)) →
        ∃ a₁ ∈ S, ∃ b₁ ∈ S, G.DoublyResolves a₁ b₁ r s := by
      intro a ha_leaf hax hneq
      obtain ⟨y₀, hy₀W, hy₀_ne_x⟩ := exists_mem_ne_val_of_isDoublyResolvingSet hG hW x
      obtain ⟨y₁, hy₁S, hy₁_mem⟩ := exists_rep_in_leaves_union_degTwo hG hy₀W
      have hy₁_not := notMem_cycleBranchVerts_of_mem_branch_or_self hy₁_mem hx hy₀_ne_x
      have hd_ry₁ := dist_eq_add_of_mem_cycleBranch_of_notMem hG hx (Or.inr hr_br) hy₁_not
      have hd_sy₁ := dist_eq_add_of_mem_cycleBranch_of_notMem hG hx (Or.inr hs_br) hy₁_not
      exact ⟨a.1, hleaf_to_S ha_leaf hax, y₁, hy₁S,
        (doublyResolves_iff_sub_ne_verts hG.1).mpr (by omega)⟩
    by_cases hux : u.1 = x
    · exact hroot_replace ht_leaf (fun h ↦ hut_ne (hux.trans h.symm))
        (by rw [hux] at hres_ut; exact hres_ut.symm)
    · by_cases htx : t.1 = x
      · exact hroot_replace hu_leaf hux (by rwa [htx] at hres_ut)
      · exact ⟨u.1, hleaf_to_S hu_leaf hux, t.1, hleaf_to_S ht_leaf htx,
          (doublyResolves_iff_sub_ne_verts hG.1).mpr hres_ut⟩
  · obtain ⟨x₁, hx₁_br, hx₁_leaf, hd_xx₁⟩ :=
      exists_mem_cycleBranchVerts_mem_leaves_dist_eq_add hG hx hs_br
    obtain ⟨y₁, hy₁_br, hy₁_leaf, hd_yy₁⟩ :=
      exists_mem_cycleBranchVerts_mem_leaves_dist_eq_add hG hy hr_br
    have hx₁_not_y := Set.disjoint_left.mp (disjoint_cycleBranchVerts_of_ne hx hy hxy) hx₁_br
    have hy₁_not_x :=
      Set.disjoint_left.mp (disjoint_cycleBranchVerts_of_ne hy hx (Ne.symm hxy)) hy₁_br
    have hd_rx₁ := dist_eq_add_of_mem_cycleBranch_of_notMem hG hy (Or.inr hr_br) hx₁_not_y
    have hd_yx₁ := dist_eq_add_of_notMem_of_mem_cycleBranch hG hx (Or.inr hx₁_br)
      (fun h ↦ (mem_cycleBranchVerts_iff.mp h).1 hy)
    have hd_sy₁ := dist_eq_add_of_mem_cycleBranch_of_notMem hG hx (Or.inr hs_br) hy₁_not_x
    have hd_xy₁ := dist_eq_add_of_notMem_of_mem_cycleBranch hG hy (Or.inr hy₁_br)
      (fun h ↦ (mem_cycleBranchVerts_iff.mp h).1 hx)
    rw [G.dist_comm (u := y) (v := x)] at hd_yx₁
    have hd_xs_pos : 0 < G.dist x s := hG.1.pos_dist_of_ne (fun h ↦ hs (h ▸ hx))
    have hd_yr_pos : 0 < G.dist y r := hG.1.pos_dist_of_ne (fun h ↦ hr (h ▸ hy))
    exact ⟨x₁, Or.inl (Finset.mem_coe.mpr hx₁_leaf), y₁, Or.inl (Finset.mem_coe.mpr hy₁_leaf),
      (doublyResolves_iff_sub_ne_verts hG.1).mpr (by omega)⟩

/-- Let `G` be a unicyclic graph and `W` be a doubly resolving set of `uniqueCycleSubgraph G`.
If `U = {v ∈ Subtype.val '' W | G.degree v = 2}` is the set of degree-`2` vertices in `W`, then
`(G.leaves : Set V) ∪ U` is a doubly resolving set for `G`. -/
theorem isDoublyResolvingSet_leaves_union_degTwo [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {W : Set (cycleVerts G)}
    (hW : (uniqueCycleSubgraph G).IsDoublyResolvingSet W) :
    G.IsDoublyResolvingSet ((G.leaves : Set V) ∪ {v ∈ Subtype.val '' W | G.degree v = 2}) := by
  rw [G.isDoublyResolvingSet_iff]
  intro r s hrs
  by_cases hr : r ∈ cycleVerts G <;> by_cases hs : s ∈ cycleVerts G
  · obtain ⟨x, hxW, y, hyW, hres⟩ :=
      hW (fun h : (⟨r, hr⟩ : cycleVerts G) = ⟨s, hs⟩ ↦ hrs (congrArg Subtype.val h))
    rw [doublyResolves_iff_sub_ne_verts (connected_uniqueCycleSubgraph hG),
      dist_uniqueCycleSubgraph hG, dist_uniqueCycleSubgraph hG,
      dist_uniqueCycleSubgraph hG, dist_uniqueCycleSubgraph hG] at hres
    dsimp only at hres
    obtain ⟨x₁, hx₁S, hx₁_mem⟩ := exists_rep_in_leaves_union_degTwo hG hxW
    obtain ⟨y₁, hy₁S, hy₁_mem⟩ := exists_rep_in_leaves_union_degTwo hG hyW
    have hrx₁ := dist_eq_add_of_notMem_of_mem_cycleBranch hG x.2 hx₁_mem
      (fun h ↦ (mem_cycleBranchVerts_iff.mp h).1 hr)
    have hsx₁ := dist_eq_add_of_notMem_of_mem_cycleBranch hG x.2 hx₁_mem
      (fun h ↦ (mem_cycleBranchVerts_iff.mp h).1 hs)
    have hry₁ := dist_eq_add_of_notMem_of_mem_cycleBranch hG y.2 hy₁_mem
      (fun h ↦ (mem_cycleBranchVerts_iff.mp h).1 hr)
    have hsy₁ := dist_eq_add_of_notMem_of_mem_cycleBranch hG y.2 hy₁_mem
      (fun h ↦ (mem_cycleBranchVerts_iff.mp h).1 hs)
    exact ⟨x₁, hx₁S, y₁, hy₁S, (doublyResolves_iff_sub_ne_verts hG.1).mpr (by omega)⟩
  · exact exists_doublyResolves_of_mem_cycleVerts_notMem hG hW hr hs
  · obtain ⟨a, haS, b, hbS, hres⟩ := exists_doublyResolves_of_mem_cycleVerts_notMem hG hW hs hr
    exact ⟨a, haS, b, hbS, (G.doublyResolves_comm_right a b s r).mp hres⟩
  · exact exists_doublyResolves_of_notMem_cycleVerts hG hW hr hs hrs

/-- If `G` is a unicyclic graph and `W` is a doubly resolving set of `uniqueCycleSubgraph G` such
that every vertex of `W` has degree at least `3` in `G`, then `(G.leaves : Set V)` is a doubly
resolving set of `G`. -/
theorem isDoublyResolvingSet_leaves_of_isUnicyclic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {W : Set (cycleVerts G)}
    (hW : (uniqueCycleSubgraph G).IsDoublyResolvingSet W) (hdeg : ∀ w ∈ W, 3 ≤ G.degree w.1) :
    G.IsDoublyResolvingSet (G.leaves : Set V) := by
  have hempty : {v ∈ Subtype.val '' W | G.degree v = 2} = ∅ := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨w, hwW, rfl⟩ h2
    have h3 := hdeg w hwW
    omega
  have hres := isDoublyResolvingSet_leaves_union_degTwo hG hW
  rwa [hempty, Set.union_empty] at hres

/-- If `G` is a unicyclic graph and `W` is a doubly resolving set of `uniqueCycleSubgraph G` such
that every vertex of `W` has degree at least `3` in `G`, then `(G.leaves : Set V)` is a doubly
basis of `G`. -/
theorem isDoublyResolvingBasis_leaves_of_isUnicyclic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic) {W : Set (cycleVerts G)}
    (hW : (uniqueCycleSubgraph G).IsDoublyResolvingSet W) (hdeg : ∀ w ∈ W, 3 ≤ G.degree w.1) :
    G.IsDoublyResolvingBasis (G.leaves : Set V) := by
  have hset := isDoublyResolvingSet_leaves_of_isUnicyclic hG hW hdeg
  rw [G.isDoublyResolvingBasis_iff]
  refine ⟨G.leaves.finite_toSet, hset, ?_⟩
  rw [Set.ncard_coe_finset]
  exact le_antisymm (card_leaves_le_doublyMetricDim hG.1)
    (G.doublyMetricDim_le_of_isDoublyResolvingSet hset)

/-- A unicyclic graph `G` is not isomorphic to `cycleGraph (Fintype.card V)` if and only if at
least one cycle vertex `x ∈ cycleVerts G` has degree at least `3` in `G`. -/
theorem not_nonempty_iso_cycleGraph_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) :
    ¬ Nonempty (G ≃g cycleGraph (Fintype.card V)) ↔ ∃ x ∈ cycleVerts G, 3 ≤ G.degree x := by
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_contra hall
    push Not at hall
    have hall_cyc : ∀ v : V, v ∈ cycleVerts G := by
      intro v
      by_contra hv
      obtain ⟨x, ⟨hx, hv_br⟩, _⟩ := existsUnique_mem_cycleVerts_and_mem_cycleBranchVerts hG hv
      have h3 := three_le_degree_of_mem_cycleBranchVerts hG hx hv_br
      have hlt := hall x hx
      omega
    have hm : cycleOrder G = Fintype.card V := by
      rw [cycleOrder_def, Set.eq_univ_of_forall hall_cyc, Set.ncard_univ, Nat.card_eq_fintype_card]
    obtain ⟨eC⟩ := nonempty_uniqueCycleSubgraph_iso_cycleGraph hG
    let eUniv : G ≃g uniqueCycleSubgraph G :=
      { toEquiv :=
          { toFun := fun v ↦ ⟨v, hall_cyc v⟩
            invFun := Subtype.val
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        map_rel_iff' := uniqueCycleSubgraph_adj }
    exact hnot ⟨hm ▸ eUniv.trans eC⟩
  · rintro ⟨x, _, hx_deg⟩ ⟨e⟩
    have hn3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hG.not_isAcyclic
    have hdeg_e : G.degree x = 2 :=
      (e.degree_eq x).symm.trans (degree_cycleGraph_of_three_le hn3 (e x))
    omega

/-- **Bounds on the Doubly Resolving Number of Unicyclic Graphs**: for every unicyclic graph `G`
that is not a cycle, $l(G) \le \psi(G) \le l(G) + 1$ when `cycleOrder G` is odd, and
$l(G) \le \psi(G) \le l(G) + 2$ when `cycleOrder G` is even. -/
theorem card_leaves_le_and_doublyMetricDim_le_of_isUnicyclic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hnotCycle : ¬ Nonempty (G ≃g cycleGraph (Fintype.card V))) :
    G.leaves.card ≤ G.doublyMetricDim ∧
      G.doublyMetricDim ≤ G.leaves.card + if Odd (cycleOrder G) then 1 else 2 := by
  refine ⟨card_leaves_le_doublyMetricDim hG.1, ?_⟩
  obtain ⟨x₀, hx₀, hx₀_deg⟩ := (not_nonempty_iso_cycleGraph_iff hG).mp hnotCycle
  have hm3 : 3 ≤ cycleOrder G := three_le_cycleOrder_of_isUnicyclic hG
  obtain ⟨e⟩ := nonempty_uniqueCycleSubgraph_iso_cycleGraph hG
  obtain ⟨Bf, hBf_basis, hx₀_mem_Bf, hBf_card⟩ :=
    exists_isDoublyResolvingBasis_mem_cycleGraph hm3 (e ⟨x₀, hx₀⟩)
  let B : Set (cycleVerts G) := e.symm '' Bf
  have hB_basis : (uniqueCycleSubgraph G).IsDoublyResolvingBasis B :=
    (isDoublyResolvingBasis_image_iso_iff e.symm).mpr hBf_basis
  have hB_set : (uniqueCycleSubgraph G).IsDoublyResolvingSet B :=
    ((uniqueCycleSubgraph G).isDoublyResolvingBasis_iff B).mp hB_basis |>.2.1
  have hx₀_mem_B : (⟨x₀, hx₀⟩ : cycleVerts G) ∈ B :=
    ⟨e ⟨x₀, hx₀⟩, hx₀_mem_Bf, e.symm_apply_apply _⟩
  let U : Set V := {v ∈ Subtype.val '' B | G.degree v = 2}
  have hres : G.IsDoublyResolvingSet ((G.leaves : Set V) ∪ U) :=
    isDoublyResolvingSet_leaves_union_degTwo hG hB_set
  have hU_sub : U ⊆ (Subtype.val '' B) \ {x₀} := by
    rintro v ⟨hvB, hv2⟩
    refine ⟨hvB, ?_⟩
    rintro rfl
    omega
  have hx₀_img : x₀ ∈ Subtype.val '' B := ⟨⟨x₀, hx₀⟩, hx₀_mem_B, rfl⟩
  have himg_card : (Subtype.val '' B).ncard = if Odd (cycleOrder G) then 2 else 3 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective,
      Set.ncard_image_of_injective _ e.symm.injective, hBf_card]
  have hdiff_card : ((Subtype.val '' B) \ {x₀}).ncard = if Odd (cycleOrder G) then 1 else 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem hx₀_img, himg_card]
    split_ifs <;> rfl
  have hU_le : U.ncard ≤ if Odd (cycleOrder G) then 1 else 2 :=
    (Set.ncard_le_ncard hU_sub (Set.toFinite _)).trans_eq hdiff_card
  calc
    G.doublyMetricDim ≤ ((G.leaves : Set V) ∪ U).ncard := doublyMetricDim_le_ncard hres
    _ ≤ (G.leaves : Set V).ncard + U.ncard := Set.ncard_union_le (G.leaves : Set V) U
    _ = G.leaves.card + U.ncard := by rw [Set.ncard_coe_finset]
    _ ≤ G.leaves.card + if Odd (cycleOrder G) then 1 else 2 := Nat.add_le_add_left hU_le _

/-- Upper bound $\psi(G) \le l(G) + 1$ for any non-cycle unicyclic graph `G` whose unique cycle has
odd order. -/
theorem doublyMetricDim_le_card_leaves_add_one_of_isUnicyclic_odd [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hnotCycle : ¬ Nonempty (G ≃g cycleGraph (Fintype.card V)))
    (hodd : Odd (cycleOrder G)) :
    G.doublyMetricDim ≤ G.leaves.card + 1 := by
  have h := (card_leaves_le_and_doublyMetricDim_le_of_isUnicyclic hG hnotCycle).2
  rwa [ite_eq_left_iff.mpr fun hnot ↦ (hnot hodd).elim] at h

/-- Upper bound $\psi(G) \le l(G) + 2$ for any non-cycle unicyclic graph `G` whose unique cycle has
even order. -/
theorem doublyMetricDim_le_card_leaves_add_two_of_isUnicyclic_even [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    (hnotCycle : ¬ Nonempty (G ≃g cycleGraph (Fintype.card V)))
    (heven : Even (cycleOrder G)) :
    G.doublyMetricDim ≤ G.leaves.card + 2 := by
  have h := (card_leaves_le_and_doublyMetricDim_le_of_isUnicyclic hG hnotCycle).2
  rwa [ite_eq_right_iff.mpr fun hodd ↦ (Nat.not_odd_iff_even.mpr heven hodd).elim] at h

/-- If `uniqueCycleSubgraph G` of a unicyclic graph `G` admits a doubly basis `B` all of whose
vertices have degree at least `3` in `G`, then `G` is not isomorphic to a cycle graph. -/
theorem not_iso_cycleGraph_of_isDoublyResolvingBasis_deg_ge_three [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {B : Set (cycleVerts G)} (hB : (uniqueCycleSubgraph G).IsDoublyResolvingBasis B)
    (hdeg : ∀ b ∈ B, 3 ≤ G.degree b.1) :
    ¬ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  have _ : Nontrivial (cycleVerts G) := nontrivial_cycleVerts_of_isUnicyclic hG
  have hB_set := ((uniqueCycleSubgraph G).isDoublyResolvingBasis_iff B).mp hB |>.2.1
  have hge2 : 2 ≤ B.ncard := two_le_ncard_of_isDoublyResolvingSet hB_set
  have hne0 : B.ncard ≠ 0 := by omega
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hne0
  exact (not_nonempty_iso_cycleGraph_iff hG).mpr ⟨b.1, b.2, hdeg b hb⟩

/-- If `uniqueCycleSubgraph G` of a unicyclic graph `G` admits a doubly basis `B` all of whose
vertices have degree at least `3` in `G`, then $\psi(G) = l(G)$. -/
theorem doublyMetricDim_eq_card_leaves_of_isDoublyResolvingBasis [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsUnicyclic)
    {B : Set (cycleVerts G)} (hB : (uniqueCycleSubgraph G).IsDoublyResolvingBasis B)
    (hdeg : ∀ b ∈ B, 3 ≤ G.degree b.1) :
    G.doublyMetricDim = G.leaves.card := by
  have hB_set := ((uniqueCycleSubgraph G).isDoublyResolvingBasis_iff B).mp hB |>.2.1
  have hbasis := isDoublyResolvingBasis_leaves_of_isUnicyclic hG hB_set hdeg
  have hcard := ((G.isDoublyResolvingBasis_iff (G.leaves : Set V)).mp hbasis).2.2
  rw [← hcard, Set.ncard_coe_finset]

end UnicyclicDoublyResolving

/-! ### 2. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma cycleVerts_attachPendants_cycleGraph {n : ℕ} (hn : 3 ≤ n) (count : Fin n → ℕ) :
    cycleVerts ((cycleGraph n).attachPendants count) = Set.range Sum.inl := by
  ext z
  rw [mem_cycleVerts_iff]
  rcases z with i | p
  · refine ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    let c₀ := cycleGraph.cycle k
    have hc₀ : c₀.IsCycle := cycleGraph.isCycle_cycle
    have hi : i ∈ c₀.support := cycleGraph.mem_support_cycle i
    let c₁ := c₀.rotate i hi
    have hc₁ : c₁.IsCycle := hc₀.rotate hi
    let hhom : cycleGraph (k + 3) →g (cycleGraph (k + 3)).attachPendants count :=
      ⟨Sum.inl, fun hadj ↦ hadj⟩
    exact ⟨c₁.map hhom, hc₁.map (f := hhom) Sum.inl_injective⟩
  · simp only [Set.mem_range, reduceCtorEq, exists_false, iff_false]
    rintro ⟨c, hc⟩
    have hdeg2 : 2 ≤ ((cycleGraph n).attachPendants count).degree (Sum.inr p) :=
      two_le_degree_of_mem_cycle_support hc c.start_mem_support
    rw [degree_attachPendants_inr] at hdeg2
    omega

private lemma cycleOrder_attachPendants_cycleGraph {n : ℕ} (hn : 3 ≤ n) (count : Fin n → ℕ) :
    cycleOrder ((cycleGraph n).attachPendants count) = n := by
  rw [cycleOrder_def, cycleVerts_attachPendants_cycleGraph hn,
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma card_leaves_attachPendants_cycleGraph {n : ℕ} (hn : 3 ≤ n) (count : Fin n → ℕ) :
    ((cycleGraph n).attachPendants count).leaves.card = ∑ i : Fin n, count i := by
  have hset : (((cycleGraph n).attachPendants count).leaves :
      Set (Fin n ⊕ Σ w : Fin n, Fin (count w))) = Set.range Sum.inr := by
    ext z
    rw [Finset.mem_coe, mem_leaves_iff]
    rcases z with i | p
    · simp only [Set.mem_range, reduceCtorEq, exists_false, iff_false]
      rw [degree_attachPendants_inl, degree_cycleGraph_of_three_le hn]
      omega
    · simp [degree_attachPendants_inr]
  rw [← Set.ncard_coe_finset (s := ((cycleGraph n).attachPendants count).leaves), hset,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

private noncomputable def uniqueCycleSubgraphIsoCycleGraphAttachPendants {n : ℕ} (hn : 3 ≤ n)
    (count : Fin n → ℕ) :
    cycleGraph n ≃g uniqueCycleSubgraph ((cycleGraph n).attachPendants count) where
  toEquiv :=
    Equiv.ofBijective
      (fun i : Fin n ↦
        ⟨Sum.inl i, (cycleVerts_attachPendants_cycleGraph hn count) ▸ ⟨i, rfl⟩⟩)
      ⟨fun _ _ h ↦ Sum.inl_injective (congrArg Subtype.val h), fun ⟨v, hv⟩ ↦ by
        rw [cycleVerts_attachPendants_cycleGraph hn count] at hv
        obtain ⟨i, rfl⟩ := hv
        exact ⟨i, rfl⟩⟩
  map_rel_iff' := uniqueCycleSubgraph_adj

private lemma uniqueCycleSubgraphIsoCycleGraphAttachPendants_apply_val {n : ℕ} (hn : 3 ≤ n)
    (count : Fin n → ℕ) (i : Fin n) :
    (uniqueCycleSubgraphIsoCycleGraphAttachPendants hn count i).1 = Sum.inl i :=
  rfl

private lemma cycleGraph_four_isUnicyclic : (cycleGraph 4).IsUnicyclic :=
  ⟨connected_cycleGraph (by omega), by decide⟩

private lemma isDoublyResolvingSet_cycleGraph_three_pair :
    (cycleGraph 3).IsDoublyResolvingSet ({0, 1} : Set (Fin 3)) := by
  rw [(cycleGraph 3).isDoublyResolvingSet_iff]
  intro u v huv
  refine ⟨0, Or.inl rfl, 1, Or.inr rfl, ?_⟩
  rw [doublyResolves_iff_sub_ne_verts (connected_cycleGraph (by omega)),
    dist_cycleGraph (by omega), dist_cycleGraph (by omega),
    dist_cycleGraph (by omega), dist_cycleGraph (by omega)]
  fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim | decide

private lemma not_iso_cycleGraph_attachPendants_zero {n : ℕ} (hn : 3 ≤ n) (count : Fin n → ℕ)
    (huni : ((cycleGraph n).attachPendants count).IsUnicyclic)
    (hc0 : 1 ≤ count ⟨0, by omega⟩) :
    ¬ Nonempty ((cycleGraph n).attachPendants count ≃g
        cycleGraph (Fintype.card (Fin n ⊕ Σ w : Fin n, Fin (count w)))) := by
  refine (not_nonempty_iso_cycleGraph_iff huni).mpr ⟨Sum.inl ⟨0, by omega⟩, ?_, ?_⟩
  · rw [cycleVerts_attachPendants_cycleGraph hn]; exact ⟨⟨0, by omega⟩, rfl⟩
  · rw [degree_attachPendants_inl, degree_cycleGraph_of_three_le hn]; omega

/-- The 4-vertex paw graph obtained by attaching `1` pendant leaf to vertex `0` of `cycleGraph 3`.
Witnesses a non-cycle unicyclic graph with odd cycle order `3`, `leaves.card = 1`, sharp odd
upper bound `doublyMetricDim = 2 = leaves.card + 1`, and nonempty degree-`2` cycle-basis subset
`U = {Sum.inl 1}` in `isDoublyResolvingSet_leaves_union_degTwo`. -/
abbrev unicyclicOddOnePendant :
    SimpleGraph (Fin 3 ⊕ Σ w : Fin 3, Fin (if w = 0 then 1 else 0)) :=
  (cycleGraph 3).attachPendants (fun w ↦ if w = 0 then 1 else 0)

/-- Non-vacuity and sharpness witness for the odd-cycle branch of unicyclic doubly resolving
bounds and the nonempty-`U` case of `isDoublyResolvingSet_leaves_union_degTwo`. -/
theorem unicyclicOddOnePendant_witness :
    unicyclicOddOnePendant.IsUnicyclic ∧
      ¬ Nonempty (unicyclicOddOnePendant ≃g
          cycleGraph (Fintype.card (Fin 3 ⊕ Σ w : Fin 3, Fin (if w = 0 then 1 else 0)))) ∧
      cycleOrder unicyclicOddOnePendant = 3 ∧
      unicyclicOddOnePendant.leaves.card = 1 ∧
      unicyclicOddOnePendant.doublyMetricDim = 2 ∧
      ∃ W : Set (cycleVerts unicyclicOddOnePendant),
        (uniqueCycleSubgraph unicyclicOddOnePendant).IsDoublyResolvingSet W ∧
          {v ∈ Subtype.val '' W | unicyclicOddOnePendant.degree v = 2}.Nonempty := by
  have huni : unicyclicOddOnePendant.IsUnicyclic :=
    (isUnicyclic_attachPendants_iff _ _).mpr cycleGraph_three_isUnicyclic
  have hcyc_ord : cycleOrder unicyclicOddOnePendant = 3 :=
    cycleOrder_attachPendants_cycleGraph (by omega) _
  have hleaf : unicyclicOddOnePendant.leaves.card = 1 := by
    rw [card_leaves_attachPendants_cycleGraph (by omega)]; decide
  have hnot_cyc := not_iso_cycleGraph_attachPendants_zero (by omega) _ huni (by decide)
  have hle2 : unicyclicOddOnePendant.doublyMetricDim ≤ 2 := by
    have h := doublyMetricDim_le_card_leaves_add_one_of_isUnicyclic_odd huni hnot_cyc
      (by rw [hcyc_ord]; exact ⟨1, rfl⟩)
    omega
  have _ : Nontrivial (Fin 3 ⊕ Σ w : Fin 3, Fin (if w = 0 then 1 else 0)) :=
    ⟨Sum.inl 0, Sum.inl 1, by simp⟩
  let eC := uniqueCycleSubgraphIsoCycleGraphAttachPendants (by omega : 3 ≤ 3)
    (fun w : Fin 3 ↦ if w = 0 then 1 else 0)
  refine ⟨huni, hnot_cyc, hcyc_ord, hleaf,
    le_antisymm hle2 (two_le_doublyMetricDim unicyclicOddOnePendant),
    eC '' ({0, 1} : Set (Fin 3)),
    eC.isDoublyResolvingSet_iff.mpr isDoublyResolvingSet_cycleGraph_three_pair, Sum.inl 1, ?_⟩
  refine ⟨⟨eC 1, ⟨1, Or.inr rfl, rfl⟩,
    uniqueCycleSubgraphIsoCycleGraphAttachPendants_apply_val _ _ 1⟩, ?_⟩
  rw [degree_attachPendants_inl]; decide

/-- The 5-vertex bull graph obtained by attaching `1` pendant leaf to each of vertices `0` and `1`
of `cycleGraph 3`. Witnesses a non-cycle unicyclic graph whose unique cycle admits a doubly basis
with all vertices of degree `3`, achieving `doublyMetricDim = leaves.card = 2`. -/
abbrev unicyclicOddTwoPendants :
    SimpleGraph (Fin 3 ⊕ Σ w : Fin 3, Fin (if w = 0 ∨ w = 1 then 1 else 0)) :=
  (cycleGraph 3).attachPendants (fun w ↦ if w = 0 ∨ w = 1 then 1 else 0)

/-- Non-vacuity and sharpness witness for `isDoublyResolvingBasis_leaves_of_isUnicyclic` and
`doublyMetricDim_eq_card_leaves_of_isDoublyResolvingBasis`. -/
theorem unicyclicOddTwoPendants_witness :
    unicyclicOddTwoPendants.IsUnicyclic ∧
      (∃ B : Set (cycleVerts unicyclicOddTwoPendants),
        (uniqueCycleSubgraph unicyclicOddTwoPendants).IsDoublyResolvingBasis B ∧
          ∀ b ∈ B, 3 ≤ unicyclicOddTwoPendants.degree b.1) ∧
      unicyclicOddTwoPendants.IsDoublyResolvingBasis (unicyclicOddTwoPendants.leaves : Set _) ∧
      unicyclicOddTwoPendants.leaves.card = 2 ∧
      unicyclicOddTwoPendants.doublyMetricDim = 2 := by
  have huni : unicyclicOddTwoPendants.IsUnicyclic :=
    (isUnicyclic_attachPendants_iff _ _).mpr cycleGraph_three_isUnicyclic
  have hleaf : unicyclicOddTwoPendants.leaves.card = 2 := by
    rw [card_leaves_attachPendants_cycleGraph (by omega)]; decide
  let eC := uniqueCycleSubgraphIsoCycleGraphAttachPendants (by omega : 3 ≤ 3)
    (fun w : Fin 3 ↦ if w = 0 ∨ w = 1 then 1 else 0)
  have hB₀_basis : (cycleGraph 3).IsDoublyResolvingBasis ({0, 1} : Set (Fin 3)) := by
    rw [(cycleGraph 3).isDoublyResolvingBasis_iff]
    refine ⟨Set.toFinite _, isDoublyResolvingSet_cycleGraph_three_pair, ?_⟩
    rw [doublyMetricDim_cycleGraph_of_odd (by omega) (by decide)]
    exact Set.ncard_pair (by decide)
  let B : Set (cycleVerts unicyclicOddTwoPendants) := eC '' ({0, 1} : Set (Fin 3))
  have hB_basis : (uniqueCycleSubgraph unicyclicOddTwoPendants).IsDoublyResolvingBasis B :=
    (isDoublyResolvingBasis_image_iso_iff eC).mpr hB₀_basis
  have hB_deg : ∀ b ∈ B, 3 ≤ unicyclicOddTwoPendants.degree b.1 := by
    rintro _ ⟨i, hi, rfl⟩
    rw [uniqueCycleSubgraphIsoCycleGraphAttachPendants_apply_val, degree_attachPendants_inl]
    rcases hi with rfl | rfl <;> decide
  have hleaf_basis :
      unicyclicOddTwoPendants.IsDoublyResolvingBasis (unicyclicOddTwoPendants.leaves : Set _) :=
    isDoublyResolvingBasis_leaves_of_isUnicyclic huni
      (((uniqueCycleSubgraph unicyclicOddTwoPendants).isDoublyResolvingBasis_iff B).mp
        hB_basis).2.1 hB_deg
  have hpsi : unicyclicOddTwoPendants.doublyMetricDim = 2 := by
    rw [doublyMetricDim_eq_card_leaves_of_isDoublyResolvingBasis huni hB_basis hB_deg, hleaf]
  exact ⟨huni, ⟨B, hB_basis, hB_deg⟩, hleaf_basis, hleaf, hpsi⟩

/-- The 5-vertex banner (pan) graph obtained by attaching `1` pendant leaf to vertex `0` of
`cycleGraph 4`. Witnesses the even-cycle branch of the unicyclic doubly resolving bounds. -/
abbrev unicyclicEvenOnePendant :
    SimpleGraph (Fin 4 ⊕ Σ w : Fin 4, Fin (if w = 0 then 1 else 0)) :=
  (cycleGraph 4).attachPendants (fun w ↦ if w = 0 then 1 else 0)

/-- Non-vacuity witness for the even-cycle branch of unicyclic doubly resolving bounds:
`unicyclicEvenOnePendant` is unicyclic, not isomorphic to a cycle, has even `cycleOrder = 4` and
`leaves.card = 1`, and satisfies `unicyclicEvenOnePendant.doublyMetricDim ≤ 3`. -/
theorem unicyclicEvenOnePendant_witness :
    unicyclicEvenOnePendant.IsUnicyclic ∧
      ¬ Nonempty (unicyclicEvenOnePendant ≃g
          cycleGraph (Fintype.card (Fin 4 ⊕ Σ w : Fin 4, Fin (if w = 0 then 1 else 0)))) ∧
      cycleOrder unicyclicEvenOnePendant = 4 ∧
      unicyclicEvenOnePendant.leaves.card = 1 ∧
      unicyclicEvenOnePendant.doublyMetricDim ≤ 3 := by
  have huni : unicyclicEvenOnePendant.IsUnicyclic :=
    (isUnicyclic_attachPendants_iff _ _).mpr cycleGraph_four_isUnicyclic
  have hcyc_ord : cycleOrder unicyclicEvenOnePendant = 4 :=
    cycleOrder_attachPendants_cycleGraph (by omega) _
  have hleaf : unicyclicEvenOnePendant.leaves.card = 1 := by
    rw [card_leaves_attachPendants_cycleGraph (by omega)]; decide
  have hnot_cyc := not_iso_cycleGraph_attachPendants_zero (by omega) _ huni (by decide)
  have hle3 : unicyclicEvenOnePendant.doublyMetricDim ≤ 3 := by
    have h := doublyMetricDim_le_card_leaves_add_two_of_isUnicyclic_even huni hnot_cyc
      (by rw [hcyc_ord]; exact ⟨2, rfl⟩)
    omega
  exact ⟨huni, hnot_cyc, hcyc_ord, hleaf, hle3⟩

end Witnesses

end Papers.arxiv_2106_03080

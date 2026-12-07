module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Quentin Deschamps, Aline
   Parreau, Ignacio M. Pelayo, "Metric dimension on sparse graphs and its applications to zero
   forcing sets", arXiv:2111.07845, https://arxiv.org/abs/2111.07845. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07845.LowerBoundEdge

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Metric Dimension and Terminal Metric Bases of Finite Trees

This module proves the exact metric-dimension formula `T.metricDim = lowerBoundL T` for every
nontrivial finite tree `T`, characterizes terminal resolving sets on finite non-path trees, and
constructs minimum-cardinality terminal metric bases extending any valid prescribed set of
terminal vertices.

## Main declarations

* `Papers.arxiv_2111_07845.exists_major_two_le_terminalDegree`
* `Papers.arxiv_2111_07845.isTree_isMetricGenerator_of_terminal_subset`
* `Papers.arxiv_2111_07845.isTree_exists_finset_card_eq_lowerBoundL_terminal_of_prescribed`
* `Papers.arxiv_2111_07845.isTree_exists_finset_card_eq_lowerBoundL_terminal`
* `Papers.arxiv_2111_07845.isTree_metricDim_eq_lowerBoundL`

## Source correspondence

* Lemma `` (`main.tex` lines 285–287 of `arXiv:2111.07845v2`):
  `isTree_metricDim_eq_lowerBoundL` (`dim(T) = L(T)` on nontrivial finite trees),
  `isTree_isMetricGenerator_of_terminal_subset` (resolving property of sets missing at most one
  terminal vertex per major vertex on non-path trees), and
  `isTree_exists_finset_card_eq_lowerBoundL_terminal` /
  `isTree_exists_finset_card_eq_lowerBoundL_terminal_of_prescribed`.

## Formalization Notes

As documented in `Papers.arxiv_2111_07845.LowerBoundEdge`
(`pathGraph_one_counterexample_lowerbound`), the 1-vertex tree `P_1` satisfies `L(P_1) = 1` and
`dim(P_1) = 0`, so `isTree_metricDim_eq_lowerBoundL` requires `[Nontrivial V]`.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

section TreeHelpers

variable {V : Type*}

private lemma isBridge_of_adj {T : SimpleGraph V} (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) :
    T.IsBridge s(x, y) :=
  (isBridge_iff_forall_cycle_notMem hxy).mpr fun _ c hc ↦ (hT.isAcyclic c hc).elim

private lemma start_notMem_tail_support {G : SimpleGraph V} {u v : V} {q : G.Walk u v}
    (hq : q.IsPath) (hqn : ¬ q.Nil) : u ∉ q.tail.support := by
  cases q with
  | nil => exact (hqn Walk.Nil.nil).elim
  | cons _ r => simpa using ((Walk.cons_isPath_iff _ _).mp hq).2

/-- If `s₀` has equal distances to `x ≠ y` in a tree `T`, then the vertex `z` on
`hT.uniquePath x y` closest to `s₀` is strictly interior to the path and splits `T` via two
distinct neighbors `a ≠ b` separating `x` and `y` at equal distance from `z`. -/
private lemma exists_midpoint_split_of_dist_eq {T : SimpleGraph V}
    (hT : T.IsTree) {x y s₀ : V} (hxy : x ≠ y) (heq₀ : T.dist s₀ x = T.dist s₀ y) :
    ∃ z a b : V, T.Adj z a ∧ T.Adj z b ∧ a ≠ b ∧
      x ∈ T.bridgeReachSet a z ∧ y ∈ T.bridgeReachSet z a ∧
      y ∈ T.bridgeReachSet b z ∧ x ∈ T.bridgeReachSet z b ∧
      T.dist z x = T.dist z y := by
  classical
  have hend_not : ∀ {u v : V} (huv : u ≠ v), T.dist s₀ u = T.dist s₀ v →
      s₀ ∉ T.bridgeReachSet u (hT.uniquePath u v).snd := by
    intro u v huv hduv hs_in
    let q := hT.uniquePath u v
    have hq : q.IsPath := hT.uniquePath_isPath u v
    have hqn : ¬ q.Nil := Walk.not_nil_of_ne huv
    have hbr : T.IsBridge s(u, q.snd) := isBridge_of_adj hT (q.adj_snd hqn)
    have hv_side : v ∈ T.bridgeReachSet q.snd u := by
      have hu_not_tail : u ∉ q.tail.support := start_notMem_tail_support hq hqn
      have he_not_tail : s(q.snd, u) ∉ q.tail.edges := fun hed ↦
        hu_not_tail (q.tail.mem_support_of_mem_edges hed (Sym2.mem_mk_right q.snd u))
      exact mem_bridgeReachSet.mpr
        (reachable_deleteEdges_iff_exists_walk.mpr ⟨q.tail, he_not_tail⟩)
    have hd := hT.connected.dist_eq_add_one_add_of_isBridge hbr hs_in hv_side
    omega
  let p := hT.uniquePath x y
  have hp : p.IsPath := hT.uniquePath_isPath x y
  have hn : ¬ p.Nil := Walk.not_nil_of_ne hxy
  let Pset : Finset V := p.support.toFinset
  obtain ⟨z, hzP, hzmin⟩ := Pset.exists_min_image (T.dist s₀)
    ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩
  have hzp : z ∈ p.support := List.mem_toFinset.mp hzP
  have hzx : z ≠ x := fun h ↦ hend_not hxy heq₀ (by
    by_contra hs_not
    have hbr_x : T.IsBridge s(x, p.snd) := isBridge_of_adj hT (p.adj_snd hn)
    have hs_in : s₀ ∈ T.bridgeReachSet p.snd x :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_x s₀).mpr hs_not
    have hd := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_x) hs_in
      (T.self_mem_bridgeReachSet x p.snd)
    simp only [SimpleGraph.dist_self, add_zero] at hd
    have hle := hzmin p.snd (List.mem_toFinset.mpr (p.getVert_mem_support 1))
    subst h; omega)
  have hzy : z ≠ y := fun h ↦ hend_not hxy.symm heq₀.symm (by
    by_contra hs_not
    let q := hT.uniquePath y x
    have hqn : ¬ q.Nil := Walk.not_nil_of_ne hxy.symm
    have hbr_y : T.IsBridge s(y, q.snd) := isBridge_of_adj hT (q.adj_snd hqn)
    have hs_in : s₀ ∈ T.bridgeReachSet q.snd y :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_y s₀).mpr hs_not
    have hd := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_y) hs_in
      (T.self_mem_bridgeReachSet y q.snd)
    simp only [SimpleGraph.dist_self, add_zero] at hd
    have hq_supp : q.snd ∈ Pset := List.mem_toFinset.mpr (by
      have hmem : q.snd ∈ (hT.uniquePath y x).support := q.getVert_mem_support 1
      rwa [← hT.uniquePath_reverse x y, Walk.support_reverse, List.mem_reverse] at hmem)
    have hle := hzmin q.snd hq_supp
    subst h; omega)
  obtain ⟨p₁, p₂, hp₁, hp₂, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hzp
  have hn₁ : ¬ p₁.Nil := Walk.not_nil_of_ne hzx.symm
  have hn₂ : ¬ p₂.Nil := Walk.not_nil_of_ne hzy
  let a := p₁.penultimate
  let b := p₂.snd
  have hza : T.Adj z a := (p₁.adj_penultimate hn₁).symm
  have hzb : T.Adj z b := p₂.adj_snd hn₂
  have hab : a ≠ b := fun heq ↦
    (hp_eq ▸ hp).ne_of_mem_support_of_append hza.ne.symm
      (p₁.getVert_mem_support _) (heq ▸ p₂.getVert_mem_support 1) rfl
  have hbr_a : T.IsBridge s(a, z) := isBridge_of_adj hT hza.symm
  have hbr_b : T.IsBridge s(b, z) := isBridge_of_adj hT hzb.symm
  have hx_in_a : x ∈ T.bridgeReachSet a z := by
    have hm_a : a ∈ p₁.support := p₁.getVert_mem_support _
    have hz_not : z ∉ (p₁.takeUntil a hm_a).support :=
      Walk.endpoint_notMem_support_takeUntil hp₁ hm_a hza.ne
    have he_not : s(a, z) ∉ (p₁.takeUntil a hm_a).edges := fun hed ↦
      hz_not ((p₁.takeUntil a hm_a).mem_support_of_mem_edges hed (Sym2.mem_mk_right a z))
    exact mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨(p₁.takeUntil a hm_a).reverse, by simpa [Walk.edges_reverse] using he_not⟩)
  have hy_in_b : y ∈ T.bridgeReachSet b z := by
    have hz_not : z ∉ p₂.tail.support := start_notMem_tail_support hp₂ hn₂
    have he_not : s(b, z) ∉ p₂.tail.edges := fun hed ↦
      hz_not (p₂.tail.mem_support_of_mem_edges hed (Sym2.mem_mk_right b z))
    exact mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨p₂.tail, he_not⟩)
  have hy_in_za : y ∈ T.bridgeReachSet z a := by
    have he_not : s(z, a) ∉ p₂.edges := fun hed ↦
      (hp_eq ▸ hp).ne_of_mem_support_of_append hza.ne.symm
        (p₁.getVert_mem_support _) (p₂.mem_support_of_mem_edges hed (Sym2.mem_mk_right z a)) rfl
    exact mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨p₂, he_not⟩)
  have hx_in_zb : x ∈ T.bridgeReachSet z b := by
    have he_not : s(z, b) ∉ p₁.edges := fun hed ↦
      (hp_eq ▸ hp).ne_of_mem_support_of_append hzb.ne.symm
        (p₁.mem_support_of_mem_edges hed (Sym2.mem_mk_right z b)) (p₂.getVert_mem_support 1) rfl
    exact mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨p₁.reverse, by simpa [Walk.edges_reverse] using he_not⟩)
  have hs₀_za : s₀ ∈ T.bridgeReachSet z a := by
    by_contra hs_not
    have hs_az : s₀ ∈ T.bridgeReachSet a z :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (Sym2.eq_swap ▸ hbr_a) s₀).mpr hs_not
    have hd := hT.connected.dist_eq_add_one_add_of_isBridge hbr_a hs_az
      (T.self_mem_bridgeReachSet z a)
    simp only [SimpleGraph.dist_self, add_zero] at hd
    have haP : a ∈ Pset := List.mem_toFinset.mpr (by
      rw [hp_eq, Walk.mem_support_append_iff]; exact Or.inl (p₁.getVert_mem_support _))
    have hle := hzmin a haP; omega
  have hs₀_zb : s₀ ∈ T.bridgeReachSet z b := by
    by_contra hs_not
    have hs_bz : s₀ ∈ T.bridgeReachSet b z :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (Sym2.eq_swap ▸ hbr_b) s₀).mpr hs_not
    have hd := hT.connected.dist_eq_add_one_add_of_isBridge hbr_b hs_bz
      (T.self_mem_bridgeReachSet z b)
    simp only [SimpleGraph.dist_self, add_zero] at hd
    have hbP : b ∈ Pset := List.mem_toFinset.mpr (by
      rw [hp_eq, Walk.mem_support_append_iff]; exact Or.inr (p₂.getVert_mem_support 1))
    have hle := hzmin b hbP; omega
  have hzx_eq_zy : T.dist z x = T.dist z y := by
    have hd_sx := hT.connected.dist_eq_add_one_add_of_isBridge
      (Sym2.eq_swap ▸ hbr_b) hs₀_zb hy_in_b
    have hd_sy := hT.connected.dist_eq_add_one_add_of_isBridge
      (Sym2.eq_swap ▸ hbr_a) hs₀_za hx_in_a
    have hd_zx : T.dist z x = 1 + T.dist a x := by
      simpa using hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_a)
        (T.self_mem_bridgeReachSet z a) hx_in_a
    have hd_zy : T.dist z y = 1 + T.dist b y := by
      simpa using hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_b)
        (T.self_mem_bridgeReachSet z b) hy_in_b
    omega
  exact ⟨z, a, b, hza, hzb, hab, hx_in_a, hy_in_za, hy_in_b, hx_in_zb, hzx_eq_zy⟩

end TreeHelpers

section TreeMetricDim

variable {V : Type*} [Fintype V]

/-- In a finite tree `T` and an edge `T.Adj z a`, any vertex `u ∈ T.bridgeReachSet a z` maximizing
`T.dist z u` over `T.bridgeReachSet a z` has degree `1` in `T`. -/
private lemma exists_deg_one_in_bridgeReachSet {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {z a : V} (hza : T.Adj z a) :
    ∃ u ∈ T.bridgeReachSet a z, T.degree u = 1 ∧
      ∀ y ∈ (hT.uniquePath u z).support, y ≠ u → y ≠ z →
        (∀ w ∈ T.bridgeReachSet a z, T.degree w ≤ 2) → T.degree y = 2 := by
  classical
  have hbr : T.IsBridge s(a, z) := isBridge_of_adj hT hza.symm
  let B : Finset V := Finset.univ.filter (· ∈ T.bridgeReachSet a z)
  have hBne : B.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, T.self_mem_bridgeReachSet a z⟩⟩
  obtain ⟨u, huB, humax⟩ := B.exists_max_image (T.dist z) hBne
  have hu_mem : u ∈ T.bridgeReachSet a z := (Finset.mem_filter.mp huB).2
  have huz : u ≠ z := fun h ↦ hbr.notMem_bridgeReachSet (h ▸ hu_mem)
  let p := hT.uniquePath z u
  have hp : p.IsPath := hT.uniquePath_isPath z u
  have hn : ¬ p.Nil := Walk.not_nil_of_ne huz.symm
  let parent := p.penultimate
  have hadj_up : T.Adj u parent := (p.adj_penultimate hn).symm
  have hdist_up : T.dist z parent + 1 = T.dist z u := by
    have hmem : parent ∈ p.support := p.getVert_mem_support _
    have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hmem
    rwa [dist_eq_one_iff_adj.mpr hadj_up.symm] at hsum
  have hdeg1 : T.degree u = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨parent, hadj_up, fun w hwu ↦ ?_⟩
    by_contra hne_p
    have hw_not_supp : w ∉ p.support := fun hws ↦ by
      have hr_path : (Walk.cons hwu.symm Walk.nil).IsPath :=
        (Walk.cons_isPath_iff hwu.symm Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hwu.ne.symm]⟩
      have hdrop_eq : p.dropUntil w hws = Walk.cons hwu.symm Walk.nil :=
        (hT.uniquePath_eq_of_isPath (hp.dropUntil hws)).trans
          (hT.uniquePath_eq_of_isPath hr_path).symm
      let t := p.takeUntil w hws
      have hspec : t.append (Walk.cons hwu.symm Walk.nil) = p := by
        dsimp [t]; simpa [hdrop_eq] using Walk.take_spec p hws
      have hlen : p.length - 1 = t.length := by
        have := congrArg Walk.length hspec
        rw [Walk.length_append] at this; simp at this; omega
      have hpen : parent = w := by
        dsimp [parent, Walk.penultimate]
        rw [hlen, ← hspec, Walk.getVert_append]
        simp [t]
      exact hne_p hpen.symm
    let pw : T.Walk z w := p.append (Walk.cons hwu Walk.nil)
    have hpw : pw.IsPath := by
      rw [← Walk.isPath_reverse_iff]; dsimp [pw]; rw [Walk.reverse_append]
      simpa using (Walk.cons_isPath_iff hwu.symm p.reverse).mpr
        ⟨hp.reverse, by simpa using hw_not_supp⟩
    have hdist_zw : T.dist z w = T.dist z u + 1 := by
      rw [← hT.uniquePath_length_eq_dist z w, ← hT.uniquePath_eq_of_isPath hpw,
        Walk.length_append, hT.uniquePath_length_eq_dist z u]; simp
    have hw_ne_z : w ≠ z := by rintro rfl; simp at hdist_zw
    have hex_ne : s(u, w) ≠ s(a, z) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hw_ne_z rfl
      · exact huz rfl
    have hw_B : w ∈ B := Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, (hwu.mem_bridgeReachSet_iff hex_ne).mp hu_mem⟩
    have hle := humax w hw_B
    omega
  refine ⟨u, hu_mem, hdeg1, fun y hy hyu hyz hle2 ↦ ?_⟩
  rw [← hT.uniquePath_reverse z u, Walk.support_reverse, List.mem_reverse] at hy
  have hy_mem : y ∈ T.bridgeReachSet a z := by
    have hz_in : z ∈ T.bridgeReachSet z a := T.self_mem_bridgeReachSet z a
    by_contra hy_not
    have hy_za : y ∈ T.bridgeReachSet z a :=
      (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr y).mpr hy_not
    have hd1 := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr) hy_za hu_mem
    have hd0 := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr) hz_in hu_mem
    have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hy
    simp only [SimpleGraph.dist_self, zero_add] at hd0
    have hyz_pos : 0 < T.dist z y := hT.connected.pos_dist_of_ne hyz.symm
    omega
  obtain ⟨q₁, q₂, _, _, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hy
  have hn1 : ¬ q₁.Nil := Walk.not_nil_of_ne hyz.symm
  have hn2 : ¬ q₂.Nil := Walk.not_nil_of_ne hyu
  have ha1 : T.Adj y q₁.penultimate := (q₁.adj_penultimate hn1).symm
  have ha2 : T.Adj y q₂.snd := q₂.adj_snd hn2
  have hne12 : q₁.penultimate ≠ q₂.snd := fun heq ↦
    (hp_eq ▸ hp).ne_of_mem_support_of_append (T.ne_of_adj ha1).symm
      (q₁.getVert_mem_support _) (heq ▸ q₂.getVert_mem_support 1) rfl
  have hge2 : 2 ≤ T.degree y := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : ({q₁.penultimate, q₂.snd} : Finset V) ⊆ T.neighborFinset y := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [mem_neighborFinset]
      rcases hx with rfl | rfl <;> assumption
    exact (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card hsub)
  have := hle2 y hy_mem; omega

/-- In a finite tree `T`, if `T.Adj z a` and `T.bridgeReachSet a z` contains no major vertex of
`T`, then `T.bridgeReachSet a z` contains a degree-1 vertex `u` joined to `z` by a path whose
internal vertices have degree `2`. -/
private lemma exists_degTwo_path_in_majorFree_branch {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {z a : V} (hza : T.Adj z a)
    (hno_maj : ∀ w ∈ T.bridgeReachSet a z, ¬ IsMajorVertex T w) :
    ∃ u ∈ T.bridgeReachSet a z, T.degree u = 1 ∧
      ∀ y ∈ (hT.uniquePath u z).support, y ≠ u → y ≠ z → T.degree y = 2 := by
  have hle2 : ∀ w ∈ T.bridgeReachSet a z, T.degree w ≤ 2 := fun w hw ↦ by
    have := hno_maj w hw; rw [isMajorVertex_iff] at this; omega
  obtain ⟨u, hu, hdeg1, hint⟩ := exists_deg_one_in_bridgeReachSet hT hza
  exact ⟨u, hu, hdeg1, fun y hy hyu hyz ↦ hint y hy hyu hyz hle2⟩

/-- In a finite tree `T`, if `T.Adj z a` and `T.bridgeReachSet a z` contains a major vertex of
`T`, then `T.bridgeReachSet a z` contains a major vertex `w` with two distinct terminal vertices
`u₁ ≠ u₂` of `w` both lying in `T.bridgeReachSet a z`. -/
private lemma exists_two_terminals_in_branch_of_exists_major {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {z a : V} (hza : T.Adj z a)
    (hex : ∃ w ∈ T.bridgeReachSet a z, IsMajorVertex T w) :
    ∃ w ∈ T.bridgeReachSet a z, ∃ u₁ ∈ T.bridgeReachSet a z, ∃ u₂ ∈ T.bridgeReachSet a z,
      u₁ ≠ u₂ ∧ IsTerminalOf T u₁ w ∧ IsTerminalOf T u₂ w := by
  classical
  have hbr_az : T.IsBridge s(a, z) := isBridge_of_adj hT hza.symm
  let M : Finset V := Finset.univ.filter fun w ↦ w ∈ T.bridgeReachSet a z ∧ IsMajorVertex T w
  obtain ⟨w₀, hw₀B, hw₀M⟩ := hex
  obtain ⟨w, hwM, hwmax⟩ := M.exists_max_image (T.dist z)
    ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀B, hw₀M⟩⟩
  obtain ⟨hw_in, hwmaj⟩ := (Finset.mem_filter.mp hwM).2
  have hwz : w ≠ z := fun h ↦ hbr_az.notMem_bridgeReachSet (h ▸ hw_in)
  let p := hT.uniquePath z w
  have hp : p.IsPath := hT.uniquePath_isPath z w
  have hn : ¬ p.Nil := Walk.not_nil_of_ne hwz.symm
  let par := p.penultimate
  have hadj_wp : T.Adj w par := (p.adj_penultimate hn).symm
  have hcard_rem : 2 ≤ (T.neighborFinset w \ {par}).card := by
    have hmem_p : par ∈ T.neighborFinset w := (mem_neighborFinset T w par).mpr hadj_wp
    have hs := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hmem_p)
    rw [Finset.card_singleton, card_neighborFinset_eq_degree] at hs
    have : 3 ≤ T.degree w := hwmaj.three_le_degree; omega
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₁₂⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < (T.neighborFinset w \ {par}).card)
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hc₁ hc₂
  have hbranch_sub_and_free : ∀ c : V, T.Adj w c → c ≠ par →
      T.bridgeReachSet c w ⊆ T.bridgeReachSet a z ∧
        ∀ x ∈ T.bridgeReachSet c w, ¬ IsMajorVertex T x := by
    intro c hwc hcpar
    have hbr_cw : T.IsBridge s(c, w) := isBridge_of_adj hT hwc.symm
    have hz_side : z ∈ T.bridgeReachSet w c := by
      have hm_par : par ∈ p.support := p.getVert_mem_support _
      have hw_not_take : w ∉ (p.takeUntil par hm_par).support :=
        Walk.endpoint_notMem_support_takeUntil hp hm_par hadj_wp.ne
      have he_not_take : s(w, c) ∉ (p.takeUntil par hm_par).edges := fun hed ↦
        hw_not_take
          ((p.takeUntil par hm_par).mem_support_of_mem_edges hed (Sym2.mem_mk_left w c))
      have he_ne : s(w, par) ≠ s(w, c) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
        · exact hcpar h.symm
        · exact hwc.ne h
      exact mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr
        ⟨Walk.cons hadj_wp (p.takeUntil par hm_par).reverse, by
          simp only [Walk.edges_cons, List.mem_cons, not_or, Walk.edges_reverse, List.mem_reverse]
          exact ⟨he_ne.symm, he_not_take⟩⟩)
    have hsub : T.bridgeReachSet c w ⊆ T.bridgeReachSet a z := fun x hx ↦ by
      by_contra hx_not
      have hx_za : x ∈ T.bridgeReachSet z a :=
        (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_az x).mpr hx_not
      have hdist_wx := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_az)
        hw_in hx_za
      have hdist_zx := hT.connected.dist_eq_add_one_add_of_isBridge
        (Sym2.eq_swap ▸ hbr_cw) hz_side hx
      have hdist_wz := hT.connected.dist_eq_add_one_add_of_isBridge hbr_az hw_in
        (T.self_mem_bridgeReachSet z a)
      simp only [SimpleGraph.dist_self, add_zero] at hdist_wz
      rw [@SimpleGraph.dist_comm _ T z w, hdist_wz] at hdist_zx
      rw [@SimpleGraph.dist_comm _ T w x] at hdist_wx
      have htri2 : T.dist x w ≤ 1 + T.dist c x := by
        calc T.dist x w ≤ T.dist x c + T.dist c w := hT.connected.dist_triangle
          _ = 1 + T.dist c x := by
            rw [@SimpleGraph.dist_comm _ T x c, dist_eq_one_iff_adj.mpr hwc.symm, add_comm]
      omega
    refine ⟨hsub, fun x hx hxmaj ↦ ?_⟩
    have hxM : x ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub hx, hxmaj⟩
    have hle := hwmax x hxM
    have hdist_zx := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_cw)
      hz_side hx
    omega
  obtain ⟨hsub₁, hfree₁⟩ := hbranch_sub_and_free c₁ hc₁.1 hc₁.2
  obtain ⟨hsub₂, hfree₂⟩ := hbranch_sub_and_free c₂ hc₂.1 hc₂.2
  obtain ⟨u₁, hu₁_c, hu₁_d, hdeg₁⟩ := exists_degTwo_path_in_majorFree_branch hT hc₁.1 hfree₁
  obtain ⟨u₂, hu₂_c, hu₂_d, hdeg₂⟩ := exists_degTwo_path_in_majorFree_branch hT hc₂.1 hfree₂
  have hu₁_w : IsTerminalOf T u₁ w := (isTerminalOf_iff_exists_degTwo_path hT.connected).mpr
    ⟨hu₁_d, hwmaj.three_le_degree, hT.uniquePath u₁ w, hT.uniquePath_isPath u₁ w, hdeg₁⟩
  have hu₂_w : IsTerminalOf T u₂ w := (isTerminalOf_iff_exists_degTwo_path hT.connected).mpr
    ⟨hu₂_d, hwmaj.three_le_degree, hT.uniquePath u₂ w, hT.uniquePath_isPath u₂ w, hdeg₂⟩
  have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ by
    subst heq
    have hbr₁ : T.IsBridge s(c₁, w) := isBridge_of_adj hT hc₁.1.symm
    have hc₂_side : c₂ ∈ T.bridgeReachSet w c₁ := by
      have hs_ne : s(w, c₂) ≠ s(w, c₁) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hc₁₂ h'.symm
        · exact hc₁.1.ne h'
      exact (hc₂.1.mem_bridgeReachSet_iff hs_ne).mp (T.self_mem_bridgeReachSet w c₁)
    have hc₂_in_c₂ : c₂ ∈ T.bridgeReachSet c₂ w := T.self_mem_bridgeReachSet c₂ w
    have hbr₂ : T.IsBridge s(c₂, w) := isBridge_of_adj hT hc₂.1.symm
    obtain ⟨q⟩ := mem_bridgeReachSet.mp hu₂_c
    let qT := (q.mapLe (deleteEdges_le _)).toPath
    have hw_not_qT : w ∉ qT.1.support := fun hw_s ↦
      hbr₂.notMem_bridgeReachSet
        (hbr₂.mem_bridgeReachSet_of_mem_support_of_isPath qT.2 hc₂_in_c₂ hu₂_c hw_s)
    have he₁_not_qT : s(w, c₁) ∉ qT.1.edges := fun hed ↦
      hw_not_qT (qT.1.mem_support_of_mem_edges hed (Sym2.mem_mk_left w c₁))
    have hu₁_wc₁ : u₁ ∈ T.bridgeReachSet w c₁ :=
      mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hc₂_side).trans
        (reachable_deleteEdges_iff_exists_walk.mpr ⟨qT.1, he₁_not_qT⟩))
    exact Set.disjoint_left.mp hbr₁.disjoint_bridgeReachSet hu₁_c hu₁_wc₁
  exact ⟨w, hw_in, u₁, hsub₁ hu₁_c, u₂, hsub₂ hu₂_c, hu₁₂, hu₁_w, hu₂_w⟩

/-- Every finite tree that is not a path graph has at least one major vertex of terminal degree at
least `2`. -/
theorem exists_major_two_le_terminalDegree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hnp : ¬ IsPathGraph T) :
    ∃ w : V, IsMajorVertex T w ∧ 2 ≤ terminalDegree T w := by
  have hex_maj : ∃ v : V, IsMajorVertex T v := by
    by_contra hno; push Not at hno
    exact hnp ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hT.isAcyclic).mpr
      ⟨hT.connected, fun v ↦ by have := hno v; rw [isMajorVertex_iff] at this; omega⟩)
  obtain ⟨v₀, hv₀⟩ := hex_maj
  have hdeg_pos : 0 < T.degree v₀ := by have := hv₀.three_le_degree; omega
  rw [← card_neighborFinset_eq_degree, Finset.card_pos] at hdeg_pos
  obtain ⟨c, hvc_mem⟩ := hdeg_pos
  have hvc : T.Adj v₀ c := (mem_neighborFinset T v₀ c).mp hvc_mem
  have hv₀_in : v₀ ∈ T.bridgeReachSet v₀ c := T.self_mem_bridgeReachSet v₀ c
  obtain ⟨w, _, u₁, _, u₂, _, hu₁₂, hu₁, hu₂⟩ :=
    exists_two_terminals_in_branch_of_exists_major hT hvc.symm ⟨v₀, hv₀_in, hv₀⟩
  refine ⟨w, hu₁.isMajorVertex, ?_⟩
  rw [terminalDegree_def]
  exact Nat.succ_le_of_lt ((Set.one_lt_ncard (Set.toFinite _)).mpr ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩)

/-- In a finite tree `T` that is not a path graph, any vertex set `S : Set V` missing at most one
terminal vertex of each major vertex is a metric generator of `T`. -/
theorem isTree_isMetricGenerator_of_terminal_subset {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hnp : ¬ IsPathGraph T) {S : Set V}
    (hS : ∀ v u₁ u₂, IsTerminalOf T u₁ v → IsTerminalOf T u₂ v → u₁ ∉ S → u₂ ∉ S → u₁ = u₂) :
    T.IsMetricGenerator S := by
  have hS_nonempty : S.Nonempty := by
    obtain ⟨w, _, hter2⟩ := exists_major_two_le_terminalDegree hT hnp
    rw [terminalDegree_def] at hter2
    obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp
      (by omega : 1 < ({u : V | IsTerminalOf T u w}).ncard)
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hu₁₂ (hS w u₁ u₂ hu₁ hu₂ (by simp [hemp]) (by simp [hemp]))
  have hno_maj_of_disj : ∀ {z a : V}, T.Adj z a → Disjoint (T.bridgeReachSet a z) S →
      ∀ w ∈ T.bridgeReachSet a z, ¬ IsMajorVertex T w := fun {z a} hza hdisj w hw hwmaj ↦ by
    obtain ⟨w', _, u₁, hu₁B, u₂, hu₂B, hu₁₂, hu₁, hu₂⟩ :=
      exists_two_terminals_in_branch_of_exists_major hT hza ⟨w, hw, hwmaj⟩
    exact hu₁₂ (hS w' u₁ u₂ hu₁ hu₂ (Set.disjoint_left.mp hdisj hu₁B)
      (Set.disjoint_left.mp hdisj hu₂B))
  rw [hT.connected.isMetricGenerator_iff_dist]
  intro x y hxy
  by_contra hnot; push Not at hnot
  obtain ⟨s₀, hs₀⟩ := hS_nonempty
  obtain ⟨z, a, b, hza, hzb, hab, hx_in_a, hy_in_za, hy_in_b, hx_in_zb, hzx_eq_zy⟩ :=
    exists_midpoint_split_of_dist_eq hT hxy (hnot s₀ hs₀)
  have hbr_a : T.IsBridge s(a, z) := isBridge_of_adj hT hza.symm
  have hbr_b : T.IsBridge s(b, z) := isBridge_of_adj hT hzb.symm
  have hdisj_az : Disjoint (T.bridgeReachSet a z) S := Set.disjoint_left.mpr fun s hsa hsS ↦ by
    have hd_sy := hT.connected.dist_eq_add_one_add_of_isBridge hbr_a hsa hy_in_za
    have htri : T.dist s x ≤ T.dist s a + T.dist a x := hT.connected.dist_triangle
    have hd_zx : T.dist z x = 1 + T.dist a x := by
      simpa using hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_a)
        (T.self_mem_bridgeReachSet z a) hx_in_a
    have heq := hnot s hsS; omega
  have hdisj_bz : Disjoint (T.bridgeReachSet b z) S := Set.disjoint_left.mpr fun s hsb hsS ↦ by
    have hd_sx := hT.connected.dist_eq_add_one_add_of_isBridge hbr_b hsb hx_in_zb
    have htri : T.dist s y ≤ T.dist s b + T.dist b y := hT.connected.dist_triangle
    have hd_zy : T.dist z y = 1 + T.dist b y := by
      simpa using hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_b)
        (T.self_mem_bridgeReachSet z b) hy_in_b
    have heq := hnot s hsS; omega
  have hfree_a : ∀ w ∈ T.bridgeReachSet a z, ¬ IsMajorVertex T w := hno_maj_of_disj hza hdisj_az
  have hfree_b : ∀ w ∈ T.bridgeReachSet b z, ¬ IsMajorVertex T w := hno_maj_of_disj hzb hdisj_bz
  have hzmaj : IsMajorVertex T z := by
    by_contra hnot_z; classical
    have hdeg2_z : T.degree z = 2 := by
      have hge2 : 2 ≤ T.degree z := by
        rw [← card_neighborFinset_eq_degree]
        have hsub : ({a, b} : Finset V) ⊆ T.neighborFinset z := fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rw [mem_neighborFinset]
          rcases hw with rfl | rfl <;> assumption
        exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card hsub)
      rw [isMajorVertex_iff] at hnot_z; omega
    have hno_maj_T : ∀ w : V, ¬ IsMajorVertex T w := fun w hwm ↦ by
      have hwz : w ≠ z := fun h ↦ hnot_z (h ▸ hwm)
      let q := hT.uniquePath z w
      have hqn : ¬ q.Nil := Walk.not_nil_of_ne hwz.symm
      let c := q.snd
      have hzc : T.Adj z c := q.adj_snd hqn
      have hc_ab : c = a ∨ c = b := by
        by_contra hc_not; push Not at hc_not
        have hsub3 : ({c, a, b} : Finset V) ⊆ T.neighborFinset z := fun t ht ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rw [mem_neighborFinset]
          rcases ht with rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub3
        rw [Finset.card_insert_of_notMem (by simp [hc_not.1, hc_not.2]),
          Finset.card_pair hab, card_neighborFinset_eq_degree, hdeg2_z] at hle; omega
      have hz_not_qtail : z ∉ q.tail.support :=
        start_notMem_tail_support (hT.uniquePath_isPath z w) hqn
      have he_not_qtail : s(c, z) ∉ q.tail.edges := fun hed ↦
        hz_not_qtail (q.tail.mem_support_of_mem_edges hed (Sym2.mem_mk_right c z))
      have hw_cz : w ∈ T.bridgeReachSet c z :=
        mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨q.tail, he_not_qtail⟩)
      rcases hc_ab with rfl | rfl
      · exact hfree_a w hw_cz hwm
      · exact hfree_b w hw_cz hwm
    exact hnp ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hT.isAcyclic).mpr
      ⟨hT.connected, fun w ↦ by have := hno_maj_T w; rw [isMajorVertex_iff] at this; omega⟩)
  obtain ⟨u₁, hu₁_a, hu₁_d, hdeg₁⟩ := exists_degTwo_path_in_majorFree_branch hT hza hfree_a
  obtain ⟨u₂, hu₂_b, hu₂_d, hdeg₂⟩ := exists_degTwo_path_in_majorFree_branch hT hzb hfree_b
  have hu₁_z : IsTerminalOf T u₁ z := (isTerminalOf_iff_exists_degTwo_path hT.connected).mpr
    ⟨hu₁_d, hzmaj.three_le_degree, hT.uniquePath u₁ z, hT.uniquePath_isPath u₁ z, hdeg₁⟩
  have hu₂_z : IsTerminalOf T u₂ z := (isTerminalOf_iff_exists_degTwo_path hT.connected).mpr
    ⟨hu₂_d, hzmaj.three_le_degree, hT.uniquePath u₂ z, hT.uniquePath_isPath u₂ z, hdeg₂⟩
  have hu₁₂ : u₁ ≠ u₂ := fun heq ↦ by
    subst heq; classical
    obtain ⟨q⟩ := mem_bridgeReachSet.mp hu₂_b
    let qT := (q.mapLe (deleteEdges_le _)).toPath
    have hz_not_qT : z ∉ qT.1.support := fun hzs ↦
      hbr_b.notMem_bridgeReachSet
        (hbr_b.mem_bridgeReachSet_of_mem_support_of_isPath qT.2
          (T.self_mem_bridgeReachSet b z) hu₂_b hzs)
    have he_not_qT : s(z, a) ∉ qT.1.edges := fun hed ↦
      hz_not_qT (qT.1.mem_support_of_mem_edges hed (Sym2.mem_mk_left z a))
    have hb_za : b ∈ T.bridgeReachSet z a := by
      have hs_ne : s(z, b) ≠ s(z, a) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨h', _⟩
        · exact hab h'.symm
        · exact hza.ne h'
      exact (hzb.mem_bridgeReachSet_iff hs_ne).mp (T.self_mem_bridgeReachSet z a)
    exact Set.disjoint_left.mp hbr_a.disjoint_bridgeReachSet hu₁_a
      (mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hb_za).trans
        (reachable_deleteEdges_iff_exists_walk.mpr ⟨qT.1, he_not_qT⟩)))
  exact hu₁₂ (hS z u₁ u₂ hu₁_z hu₂_z (Set.disjoint_left.mp hdisj_az hu₁_a)
    (Set.disjoint_left.mp hdisj_bz hu₂_b))

/-- For any finite non-path tree `T` and any prescribed set `P : Finset V` of terminal vertices of
major vertices using at most `terminalDegree T v - 1` terminal vertices of each major vertex `v`,
there exists a metric generator `S : Finset V` of `T` with `P ⊆ S`, `S.card = lowerBoundL T`,
consisting solely of terminal vertices of major vertices, and containing `terminalDegree T v - 1`
terminal vertices of each exterior major vertex `v`. -/
theorem isTree_exists_finset_card_eq_lowerBoundL_terminal_of_prescribed {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hnp : ¬ IsPathGraph T)
    {P : Finset V} (hP_term : ∀ u ∈ P, ∃ v, IsTerminalOf T u v)
    (hP_card : ∀ v,
      (@Finset.filter V (IsTerminalOf T · v) (Classical.decPred _) P).card ≤
        terminalDegree T v - 1) :
    ∃ S : Finset V, P ⊆ S ∧ S.card = lowerBoundL T ∧ T.IsMetricGenerator (S : Set V) ∧
      (∀ u ∈ S, ∃ v, IsTerminalOf T u v) ∧
      ∀ v, IsExteriorMajorVertex T v →
        (@Finset.filter V (IsTerminalOf T · v) (Classical.decPred _) S).card =
          terminalDegree T v - 1 := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (IsExteriorMajorVertex T) := Classical.decPred _
  let _ : ∀ v, DecidablePred (IsTerminalOf T · v) := fun _ ↦ Classical.decPred _
  let E := Finset.univ.filter (IsExteriorMajorVertex T)
  let termOf : V → Finset V := fun v ↦ Finset.univ.filter (IsTerminalOf T · v)
  have hterm_card : ∀ v, (termOf v).card = terminalDegree T v := fun v ↦ by
    rw [terminalDegree_def, show ({u : V | IsTerminalOf T u v} : Set V) =
      ((termOf v : Finset V) : Set V) by ext; simp [termOf], Set.ncard_coe_finset]
  have hex_slice : ∀ v ∈ E, ∃ Sv : Finset V, P.filter (IsTerminalOf T · v) ⊆ Sv ∧
      Sv ⊆ termOf v ∧ Sv.card = terminalDegree T v - 1 := fun v hv ↦ by
    have hsub : P.filter (IsTerminalOf T · v) ⊆ termOf v := fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩
    have hle1 : (P.filter (IsTerminalOf T · v)).card ≤ terminalDegree T v - 1 := hP_card v
    have hsd_card := Finset.card_sdiff_add_card_eq_card hsub
    rw [hterm_card] at hsd_card
    obtain ⟨R, hRsub, hRcard⟩ :=
      Finset.exists_subset_card_eq (s := termOf v \ P.filter (IsTerminalOf T · v))
        (n := terminalDegree T v - 1 - (P.filter (IsTerminalOf T · v)).card) (by omega)
    refine ⟨P.filter (IsTerminalOf T · v) ∪ R, Finset.subset_union_left,
      Finset.union_subset hsub (hRsub.trans Finset.sdiff_subset), ?_⟩
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ hxP hxR ↦
      (Finset.mem_sdiff.mp (hRsub hxR)).2 hxP), hRcard]
    omega
  let slice : V → Finset V := fun v ↦
    if hv : v ∈ E then Classical.choose (hex_slice v hv) else ∅
  have hslice_spec : ∀ v ∈ E, P.filter (IsTerminalOf T · v) ⊆ slice v ∧
      slice v ⊆ termOf v ∧ (slice v).card = terminalDegree T v - 1 := fun v hv ↦ by
    simpa [slice, hv] using Classical.choose_spec (hex_slice v hv)
  let S : Finset V := E.biUnion slice
  have hdisj : (E : Set V).PairwiseDisjoint slice := fun v₁ hv₁ v₂ hv₂ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (IsTerminalOf.unique
      (Finset.mem_filter.mp ((hslice_spec v₁ hv₁).2.1 hu₁)).2
      (Finset.mem_filter.mp ((hslice_spec v₂ hv₂).2.1 hu₂)).2)
  have hPS : P ⊆ S := fun u hu ↦ by
    obtain ⟨v, huv⟩ := hP_term u hu
    have hvpos : 0 < terminalDegree T v := by
      rw [← hterm_card]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩⟩
    have hvE : v ∈ E := Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, isExteriorMajorVertex_iff.mpr ⟨huv.isMajorVertex, hvpos⟩⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvE,
      (hslice_spec v hvE).1 (Finset.mem_filter.mpr ⟨hu, huv⟩)⟩
  have hScard : S.card = lowerBoundL T := by
    rw [Finset.card_biUnion hdisj, lowerBoundL_eq_sum_sub_one hnp]
    exact Finset.sum_congr rfl fun v hv ↦ (hslice_spec v hv).2.2
  have hS_filt : ∀ v ∈ E, S.filter (IsTerminalOf T · v) = slice v := fun v hv ↦ by
    ext u; rw [Finset.mem_filter, Finset.mem_biUnion]
    refine ⟨fun ⟨⟨w, hwE, huw⟩, huv⟩ ↦ ?_, fun hus ↦
      ⟨⟨v, hv, hus⟩, (Finset.mem_filter.mp ((hslice_spec v hv).2.1 hus)).2⟩⟩
    have hwv : w = v := IsTerminalOf.unique
      (Finset.mem_filter.mp ((hslice_spec w hwE).2.1 huw)).2 huv
    exact hwv ▸ huw
  have hSgen : T.IsMetricGenerator (S : Set V) :=
    isTree_isMetricGenerator_of_terminal_subset hT hnp fun v u₁ u₂ h₁ h₂ hn₁ hn₂ ↦ by
      have hvpos : 0 < terminalDegree T v := by
        rw [← hterm_card]; exact Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨by simp, h₁⟩⟩
      have hvE : v ∈ E := Finset.mem_filter.mpr
        ⟨Finset.mem_univ v, isExteriorMajorVertex_iff.mpr ⟨h₁.isMajorVertex, hvpos⟩⟩
      have hn₁' : u₁ ∉ slice v := fun hm ↦ hn₁ (Finset.mem_biUnion.mpr ⟨v, hvE, hm⟩)
      have hn₂' : u₂ ∉ slice v := fun hm ↦ hn₂ (Finset.mem_biUnion.mpr ⟨v, hvE, hm⟩)
      have hcard_sd := Finset.card_sdiff_add_card_eq_card (hslice_spec v hvE).2.1
      rw [hterm_card, (hslice_spec v hvE).2.2] at hcard_sd
      have hle1 : (termOf v \ slice v).card ≤ 1 := by omega
      exact Finset.card_le_one.mp hle1 u₁
        (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, h₁⟩, hn₁'⟩) u₂
        (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, h₂⟩, hn₂'⟩)
  refine ⟨S, hPS, hScard, hSgen, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨v, hvE, hus⟩ := Finset.mem_biUnion.mp hu
    exact ⟨v, (Finset.mem_filter.mp ((hslice_spec v hvE).2.1 hus)).2⟩
  · have hvE : v ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
    rw [hS_filt v hvE, (hslice_spec v hvE).2.2]

/-- Every finite tree `T` that is not a path graph admits a metric basis `S : Finset V` of
cardinality `lowerBoundL T` consisting entirely of terminal vertices of major vertices, with
`terminalDegree T v - 1` vertices per exterior major vertex `v`. -/
theorem isTree_exists_finset_card_eq_lowerBoundL_terminal {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hnp : ¬ IsPathGraph T) :
    ∃ S : Finset V, S.card = lowerBoundL T ∧ T.IsMetricGenerator (S : Set V) ∧
      (∀ u ∈ S, ∃ v, IsTerminalOf T u v) ∧
      ∀ v, IsExteriorMajorVertex T v →
        (@Finset.filter V (IsTerminalOf T · v) (Classical.decPred _) S).card =
          terminalDegree T v - 1 := by
  obtain ⟨S, -, hcard, hgen, hterm, hcnt⟩ :=
    isTree_exists_finset_card_eq_lowerBoundL_terminal_of_prescribed hT hnp (P := ∅)
      (by simp) (by simp)
  exact ⟨S, hcard, hgen, hterm, hcnt⟩

private lemma dist_zero_pathGraph {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (pathGraph n).dist ⟨0, hn⟩ i = i.1 := by
  obtain ⟨k, hlt⟩ := i
  induction k with
  | zero => simp
  | succ k ih =>
    have hklt : k < n := by omega
    have hadj : (pathGraph n).Adj ⟨k, hklt⟩ ⟨k + 1, hlt⟩ := pathGraph_adj.mpr (Or.inl rfl)
    have hle : (pathGraph n).dist ⟨0, hn⟩ ⟨k + 1, hlt⟩ ≤ k + 1 := by
      calc (pathGraph n).dist ⟨0, hn⟩ ⟨k + 1, hlt⟩
          ≤ (pathGraph n).dist ⟨0, hn⟩ ⟨k, hklt⟩ + (pathGraph n).dist ⟨k, hklt⟩ ⟨k + 1, hlt⟩ :=
            (connected_pathGraph.mpr (by omega)).dist_triangle
        _ = k + 1 := by rw [ih hklt, dist_eq_one_iff_adj.mpr hadj]
    have hge : ∀ {a b : Fin n} (w : (pathGraph n).Walk a b), b.1 ≤ a.1 + w.length := by
      intro a b w; induction w with
      | nil => simp
      | @cons x y z hxy q ihq =>
        rw [Walk.length_cons]
        rcases pathGraph_adj.mp hxy with h1 | h2 <;> { have := ihq; omega }
    obtain ⟨p, _, hplen⟩ := (connected_pathGraph.mpr (by omega)).exists_path_of_dist
      ⟨0, hn⟩ ⟨k + 1, hlt⟩
    have hge_p : k + 1 ≤ 0 + p.length := hge p
    rw [hplen] at hge_p
    exact le_antisymm hle (by simpa using hge_p)

/-- For every nontrivial finite tree `T`, `T.metricDim = lowerBoundL T`. -/
theorem isTree_metricDim_eq_lowerBoundL [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) : T.metricDim = lowerBoundL T := by
  refine le_antisymm ?_ (lowerBoundL_le_metricDim hT.connected)
  by_cases hP : IsPathGraph T
  · rw [lowerBoundL_of_isPathGraph hP]
    obtain ⟨n, hn, ⟨e⟩⟩ := isPathGraph_iff.mp hP
    rw [e.metricDim_eq]
    classical
    have hgen : (pathGraph n).IsMetricGenerator (({⟨0, hn⟩} : Finset (Fin n)) : Set (Fin n)) := by
      rw [(connected_pathGraph.mpr (by omega)).isMetricGenerator_iff_dist]
      intro x y hxy
      refine ⟨⟨0, hn⟩, by simp, ?_⟩
      rw [dist_zero_pathGraph hn x, dist_zero_pathGraph hn y]
      exact Fin.val_ne_of_ne hxy
    exact (metricDim_le_of_isMetricGenerator hgen).trans_eq (Finset.card_singleton ⟨0, hn⟩)
  · obtain ⟨S, hcard, hgen, -⟩ := isTree_exists_finset_card_eq_lowerBoundL_terminal hT hP
    exact (metricDim_le_of_isMetricGenerator hgen).trans_eq hcard

end TreeMetricDim

end Papers.arxiv_2111_07845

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

public import PaperLib.Combinatorics.GrundyDomination.ZeroForcing
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric
public import Papers.arxiv_2111_07845.LowerBoundDefs

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Edge-Deletion Bounds for `lowerBoundL` and General Lower Bounds on `metricDim` and `Z(G)`

This module establishes the behavior of `lowerBoundL` under non-bridge edge deletion, constructs
pendant terminal paths and pairwise disjoint pendant branches as `bridgeReachSet` components, and
proves the general lower bounds `lowerBoundL G ≤ G.metricDim` (on nontrivial connected graphs) and
`lowerBoundL G ≤ G.zeroForcingNumber` (on connected graphs), together with the singleton-path
witness `pathGraph 1` demonstrating the necessity of `[Nontrivial V]` for the metric-dimension
bound.

## Main declarations

* `Papers.arxiv_2111_07845.lowerBoundL_le_deleteEdge`,
  `Papers.arxiv_2111_07845.lowerBoundL_deleteEdge_le_add_two`
* `Papers.arxiv_2111_07845.terminalPath`, `Papers.arxiv_2111_07845.terminalPath_spec`,
  `Papers.arxiv_2111_07845.terminalPath_ne`,
  `Papers.arxiv_2111_07845.terminalBranch_eq_bridgeReachSet`,
  `Papers.arxiv_2111_07845.disjoint_terminalBranch`
* `Papers.arxiv_2111_07845.lowerBoundL_le_ncard_of_at_most_one_empty_branch`
* `Papers.arxiv_2111_07845.lowerBoundL_le_metricDim`,
  `Papers.arxiv_2111_07845.lowerBoundL_le_zeroForcingNumber`
* `Papers.arxiv_2111_07845.pathGraph_one_counterexample_lowerbound`

## Source correspondence

* Lemma `` (`main.tex` lines 281–283 of `arXiv:2111.07845v2`):
  `lowerBoundL_le_metricDim` and `lowerBoundL_le_zeroForcingNumber`.
* Spanning-tree monotonicity step (`main.tex` lines 379–381 of `arXiv:2111.07845v2`):
  `lowerBoundL_le_deleteEdge`.
* Unicyclic cycle-edge deletion bound in Lemma `` (`main.tex` lines 393–395 of
  `arXiv:2111.07845v2`): `lowerBoundL_deleteEdge_le_add_two`.

## Formalization Notes

In `main.tex` lines 278 and 369 of `arXiv:2111.07845v2`, `L(P_n) = 1` is prescribed for all
`n ≥ 1`, whereas on the 1-vertex path `P_1` (`pathGraph 1`) the empty set resolves all pairs of
distinct vertices so `dim(P_1) = 0 < 1 = L(P_1)`. Accordingly, `lowerBoundL_le_metricDim` carries
the hypothesis `[Nontrivial V]`, and `pathGraph_one_counterexample_lowerbound` records the `P_1`
discrepancy explicitly (`Z(P_1) = 1 ≥ L(P_1)` needs no extra hypothesis).
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Non-Bridge Edge Deletion and Terminal Branches -/

section EdgeDeletion

variable {V : Type*}

private lemma exists_adj_eq_mk_of_mem_edgeSet {G : SimpleGraph V} {e : Sym2 V} {v : V}
    (he : e ∈ G.edgeSet) (hve : v ∈ e) : ∃ z, G.Adj v z ∧ e = s(v, z) := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := he
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, Sym2.eq_swap⟩

variable [Fintype V]

private lemma not_mem_nonbridge_of_degTwo_path {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (hu : G.degree u = 1)
    (hdeg : ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2)
    {e : Sym2 V} (he : e ∈ G.edgeSet) (hnb : ¬ G.IsBridge e)
    {y : V} (hy : y ∈ p.support) (hyv : y ≠ v) : y ∉ e := by
  intro hye
  have he_not_p : e ∉ p.edges := fun hep ↦
    hnb (isBridge_of_mem_edges_degTwo_path hp hu hdeg hep)
  obtain ⟨w, hyw, rfl⟩ := exists_adj_eq_mk_of_mem_edgeSet he hye
  obtain ⟨k, rfl, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  have hklt : k < p.length := lt_of_le_of_ne hkle fun heq ↦ hyv (heq ▸ p.getVert_length)
  by_cases hk0 : k = 0
  · subst hk0
    have hw1 := step_eq_succ_of_degTwo_path hp hu hdeg hklt hyw (by omega)
    exact he_not_p ((Walk.mk_mem_edges_iff_exists p).mpr ⟨0, hklt, by rw [hw1]⟩)
  · by_cases hw_prev : w = p.getVert (k - 1)
    · subst hw_prev
      exact he_not_p ((Walk.mk_mem_edges_iff_exists p).mpr
        ⟨k - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Sym2.eq_swap]⟩)
    · have hw_succ := step_eq_succ_of_degTwo_path hp hu hdeg hklt hyw fun _ ↦ hw_prev
      exact he_not_p ((Walk.mk_mem_edges_iff_exists p).mpr ⟨k, hklt, by rw [hw_succ]⟩)

private lemma degree_deleteEdge_eq_of_notMem {G : SimpleGraph V} [DecidableRel G.Adj]
    {e : Sym2 V} [DecidableRel (G.deleteEdges {e}).Adj] {y : V} (hy : y ∉ e) :
    (G.deleteEdges {e}).degree y = G.degree y := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  congr 1; ext z
  simp only [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun heq ↦ hy (heq ▸ Sym2.mem_mk_left y z)⟩⟩

private lemma degree_deleteEdge_le {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V}
    [DecidableRel (G.deleteEdges {e}).Adj] (y : V) :
    (G.deleteEdges {e}).degree y ≤ G.degree y := by
  rw [← ncard_neighborSet, ← ncard_neighborSet]
  exact Set.ncard_le_ncard (fun z hz ↦ (deleteEdges_adj.mp hz).1) (Set.toFinite _)

/-- Deleting a non-bridge edge `e ∈ G.edgeSet` from a connected non-acyclic graph `G` never
decreases `lowerBoundL`. -/
theorem lowerBoundL_le_deleteEdge {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcyc : ¬ G.IsAcyclic) {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hnb : ¬ G.IsBridge e) [DecidableRel (G.deleteEdges {e}).Adj] :
    lowerBoundL G ≤ lowerBoundL (G.deleteEdges {e}) := by
  have hnot_path_G : ¬ IsPathGraph G := fun hp ↦ hcyc hp.isTree.isAcyclic
  have hconn_H : (G.deleteEdges {e}).Connected :=
    hconn.preconnected.connected_deleteEdges_of_not_isBridge hnb
  have hterm_pres : ∀ {u v : V}, IsTerminalOf G u v →
      3 ≤ (G.deleteEdges {e}).degree v → IsTerminalOf (G.deleteEdges {e}) u v := by
    intro u v huv hvH3
    obtain ⟨hu1, _, p, hp, hdeg⟩ := (isTerminalOf_iff_exists_degTwo_path hconn).mp huv
    have he_not_p : e ∉ p.edges := fun hep ↦
      hnb (isBridge_of_mem_edges_degTwo_path hp hu1 hdeg hep)
    have hdeg_eq : ∀ y ∈ p.support, y ≠ v → (G.deleteEdges {e}).degree y = G.degree y :=
      fun y hy hyv ↦ degree_deleteEdge_eq_of_notMem
        (not_mem_nonbridge_of_degTwo_path hp hu1 hdeg he hnb hy hyv)
    have hu1_H : (G.deleteEdges {e}).degree u = 1 := by
      rw [hdeg_eq u p.start_mem_support (by rintro rfl; omega), hu1]
    refine (isTerminalOf_iff_exists_degTwo_path hconn_H).mpr
      ⟨hu1_H, hvH3, p.toDeleteEdge e he_not_p, hp.transfer _, fun y hy hyu hyv ↦ ?_⟩
    have hyp : y ∈ p.support := by simpa using hy
    rw [hdeg_eq y hyp hyv]; exact hdeg y hyp hyu hyv
  have hdeg_v_H : ∀ v : V, 2 ≤ terminalDegree G v → 3 ≤ (G.deleteEdges {e}).degree v := by
    intro v hter2
    have hvmaj : 3 ≤ G.degree v := (isMajorVertex_of_terminalDegree_pos (by omega)).three_le_degree
    by_cases hve : v ∈ e
    · obtain ⟨z₀, hvz₀, he_eq⟩ := exists_adj_eq_mk_of_mem_edgeSet he hve
      have hnb' : ¬ G.IsBridge s(v, z₀) := he_eq ▸ hnb
      obtain ⟨r, hr⟩ := (not_not.mp (isBridge_iff.not.mp hnb')).exists_isPath
      let rG : G.Walk v z₀ := r.mapLe (deleteEdges_le _)
      have he_not_rG : s(v, z₀) ∉ rG.edges := fun hm ↦ by
        rw [Walk.edges_mapLe_eq_edges] at hm
        have hs := r.edges_subset_edgeSet hm
        rw [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff] at hs
        exact hs.2 rfl
      let c : G.Walk v v := Walk.cons hvz₀ rG.reverse
      have hc : c.IsCycle := (Walk.cons_isCycle_iff rG.reverse hvz₀).mpr
        ⟨(hr.mapLe _).reverse, by simpa [Walk.edges_reverse] using he_not_rG⟩
      have hc_nontriv : ¬ c.Nil := hc.not_nil
      let c₁ : V := c.snd; let c₂ : V := c.penultimate
      have hc₁₂_ne : c₁ ≠ c₂ := hc.snd_ne_penultimate
      have hadj_c₁ : G.Adj v c₁ := c.adj_snd hc_nontriv
      have hadj_c₂ : G.Adj v c₂ := (c.adj_penultimate hc_nontriv).symm
      have hnb_c₁ : ¬ G.IsBridge s(v, c₁) := fun hbr ↦
        hbr.notMem_edges_of_isCycle hc (c.mk_start_snd_mem_edges hc_nontriv)
      have hnb_c₂ : ¬ G.IsBridge s(v, c₂) := fun hbr ↦
        hbr.notMem_edges_of_isCycle hc
          (by simpa [Sym2.eq_swap] using c.mk_penultimate_end_mem_edges hc_nontriv)
      obtain ⟨u₁, hu₁, u₂, hu₂, hu₁₂⟩ := (Set.one_lt_ncard (Set.toFinite _)).mp
        (by rw [terminalDegree_def] at hter2; omega : 1 < ({u : V | IsTerminalOf G u v}).ncard)
      obtain ⟨hu₁_d, _, p₁, hp₁, hdeg₁⟩ := (isTerminalOf_iff_exists_degTwo_path hconn).mp hu₁
      obtain ⟨hu₂_d, _, p₂, hp₂, hdeg₂⟩ := (isTerminalOf_iff_exists_degTwo_path hconn).mp hu₂
      have hu₁v : u₁ ≠ v := by rintro rfl; omega
      have hu₂v : u₂ ≠ v := by rintro rfl; omega
      let b₁ : V := p₁.penultimate; let b₂ : V := p₂.penultimate
      have hn₁ : ¬ p₁.Nil := Walk.not_nil_of_ne hu₁v
      have hn₂ : ¬ p₂.Nil := Walk.not_nil_of_ne hu₂v
      have hadj_b₁ : G.Adj v b₁ := (p₁.adj_penultimate hn₁).symm
      have hadj_b₂ : G.Adj v b₂ := (p₂.adj_penultimate hn₂).symm
      have hbr_b₁ : G.IsBridge s(v, b₁) := Sym2.eq_swap ▸
        isBridge_of_mem_edges_degTwo_path hp₁ hu₁_d hdeg₁ (p₁.mk_penultimate_end_mem_edges hn₁)
      have hbr_b₂ : G.IsBridge s(v, b₂) := Sym2.eq_swap ▸
        isBridge_of_mem_edges_degTwo_path hp₂ hu₂_d hdeg₂ (p₂.mk_penultimate_end_mem_edges hn₂)
      have hb₁₂_ne : b₁ ≠ b₂ := fun hbeq ↦
        hu₁₂ (eq_terminal_of_penultimate_eq hp₁ hp₂ hu₁_d hu₂_d hu₁v hu₂v hdeg₁ hbeq)
      have hc₁_b₁ : c₁ ≠ b₁ := fun h ↦ hnb_c₁ (h ▸ hbr_b₁)
      have hc₁_b₂ : c₁ ≠ b₂ := fun h ↦ hnb_c₁ (h ▸ hbr_b₂)
      have hc₂_b₁ : c₂ ≠ b₁ := fun h ↦ hnb_c₂ (h ▸ hbr_b₁)
      have hc₂_b₂ : c₂ ≠ b₂ := fun h ↦ hnb_c₂ (h ▸ hbr_b₂)
      have hdeg4 : 4 ≤ G.degree v := by
        classical
        have hsub4 : ({c₁, c₂, b₁, b₂} : Finset V) ⊆ G.neighborFinset v := fun w hw ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rw [mem_neighborFinset]
          rcases hw with rfl | rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub4
        rw [Finset.card_insert_of_notMem (by simp [hc₁₂_ne, hc₁_b₁, hc₁_b₂]),
          Finset.card_insert_of_notMem (by simp [hc₂_b₁, hc₂_b₂]), Finset.card_pair hb₁₂_ne,
          card_neighborFinset_eq_degree] at hle
        exact hle
      have hsub_set : G.neighborSet v \ {z₀} ⊆ (G.deleteEdges {e}).neighborSet v := fun w hw ↦ by
        rw [Set.mem_sdiff, Set.mem_singleton_iff, mem_neighborSet] at hw
        rw [mem_neighborSet, deleteEdges_adj, Set.mem_singleton_iff, he_eq]
        refine ⟨hw.1, fun heq ↦ hw.2 ?_⟩
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (hvz₀.ne rfl).elim
      have hncard_le := Set.ncard_le_ncard hsub_set (Set.toFinite _)
      have hncard_sdiff := Set.ncard_sdiff_singleton_add_one
        (show z₀ ∈ G.neighborSet v from hvz₀) (Set.toFinite _)
      rw [ncard_neighborSet] at hncard_le hncard_sdiff; omega
    · rw [degree_deleteEdge_eq_of_notMem hve]; exact hvmaj
  by_cases hpath_H : IsPathGraph (G.deleteEdges {e})
  · rw [lowerBoundL_of_isPathGraph hpath_H, lowerBoundL_eq_sum_sub_one hnot_path_G]
    let _ : DecidablePred (IsExteriorMajorVertex G) := Classical.decPred _
    have hzero :
        ∑ v ∈ Finset.univ.filter (IsExteriorMajorVertex G), (terminalDegree G v - 1) = 0 := by
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      by_contra hne0
      have hdeg3 : 3 ≤ (G.deleteEdges {e}).degree v := hdeg_v_H v (by omega)
      have hdeg2 := ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic
        hpath_H.isTree.isAcyclic).mp hpath_H).2 v
      omega
    rw [hzero]; exact Nat.zero_le 1
  · rw [lowerBoundL_eq_sum_sub_one hnot_path_G, lowerBoundL_eq_sum_sub_one hpath_H]
    let _ : DecidablePred (IsExteriorMajorVertex G) := Classical.decPred _
    let _ : DecidablePred (IsExteriorMajorVertex (G.deleteEdges {e})) := Classical.decPred _
    let _ : DecidablePred (fun v : V ↦ 2 ≤ terminalDegree G v) := Classical.decPred _
    let S₂ := Finset.univ.filter fun v : V ↦ 2 ≤ terminalDegree G v
    have hsum_G :
        ∑ v ∈ Finset.univ.filter (IsExteriorMajorVertex G), (terminalDegree G v - 1) =
          ∑ v ∈ S₂, (terminalDegree G v - 1) := by
      refine (Finset.sum_subset (fun v hv ↦ ?_) (fun v hv hnot ↦ ?_)).symm
      · have h2 := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v,
          isExteriorMajorVertex_iff.mpr ⟨isMajorVertex_of_terminalDegree_pos (by omega), by omega⟩⟩
      · have hex := (Finset.mem_filter.mp hv).2
        have : ¬ 2 ≤ terminalDegree G v := fun h2 ↦ hnot (Finset.mem_filter.mpr ⟨by simp, h2⟩)
        have := (isExteriorMajorVertex_iff.mp hex).2; omega
    rw [hsum_G]
    have hsub_SH : S₂ ⊆ Finset.univ.filter (IsExteriorMajorVertex (G.deleteEdges {e})) :=
      fun v hv ↦ by
        have h2 := (Finset.mem_filter.mp hv).2
        have hvH3 := hdeg_v_H v h2
        have hle_ter : terminalDegree G v ≤ terminalDegree (G.deleteEdges {e}) v := by
          rw [terminalDegree_def, terminalDegree_def]
          exact Set.ncard_le_ncard (fun u hu ↦ hterm_pres hu hvH3) (Set.toFinite _)
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, isExteriorMajorVertex_iff.mpr ⟨isMajorVertex_iff.mpr hvH3, by omega⟩⟩
    refine (Finset.sum_le_sum fun v hv ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_SH fun _ _ _ ↦ Nat.zero_le _)
    have h2 := (Finset.mem_filter.mp hv).2
    have hvH3 := hdeg_v_H v h2
    have hle_ter : terminalDegree G v ≤ terminalDegree (G.deleteEdges {e}) v := by
      rw [terminalDegree_def, terminalDegree_def]
      exact Set.ncard_le_ncard (fun u hu ↦ hterm_pres hu hvH3) (Set.toFinite _)
    omega

/-- Chosen simple path from a terminal vertex `u` to its major vertex `v` in a connected graph `G`,
whose internal vertices all have degree `2`. -/
noncomputable def terminalPath {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : V} (h : IsTerminalOf G u v) : G.Walk u v :=
  Classical.choose ((isTerminalOf_iff_exists_degTwo_path hconn).mp h).2.2

/-- `terminalPath hconn h` is a simple path whose internal vertices all have degree `2`. -/
theorem terminalPath_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : V} (h : IsTerminalOf G u v) :
    (terminalPath hconn h).IsPath ∧
      ∀ y ∈ (terminalPath hconn h).support, y ≠ u → y ≠ v → G.degree y = 2 :=
  Classical.choose_spec ((isTerminalOf_iff_exists_degTwo_path hconn).mp h).2.2

/-- A terminal vertex `u` of `v` is distinct from `v`. -/
theorem terminalPath_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (h : IsTerminalOf G u v) : u ≠ v := by
  rintro rfl
  have hu1 : G.degree u = 1 := h.degree_eq_one
  have hv3 : 3 ≤ G.degree u := h.isMajorVertex.three_le_degree
  omega

/-- The pendant branch `{y ∈ (terminalPath hconn h).support | y ≠ v}` of a terminal vertex `u` of
`v` coincides with `G.bridgeReachSet (terminalPath hconn h).penultimate v`. -/
theorem terminalBranch_eq_bridgeReachSet {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : V} (h : IsTerminalOf G u v) :
    {y : V | y ∈ (terminalPath hconn h).support ∧ y ≠ v} =
      G.bridgeReachSet (terminalPath hconn h).penultimate v := by
  classical
  obtain ⟨hp, hdeg⟩ := terminalPath_spec hconn h
  set p := terminalPath hconn h
  have hu1 : G.degree u = 1 := h.degree_eq_one
  have hne : u ≠ v := terminalPath_ne h
  have hn : ¬ p.Nil := Walk.not_nil_of_ne hne
  have hbr : G.IsBridge s(p.penultimate, v) :=
    isBridge_of_mem_edges_degTwo_path hp hu1 hdeg (p.mk_penultimate_end_mem_edges hn)
  have hm : p.penultimate ∈ p.support := p.getVert_mem_support _
  have hv_not : v ∉ (p.takeUntil p.penultimate hm).support :=
    Walk.endpoint_notMem_support_takeUntil hp hm (p.adj_penultimate hn).ne.symm
  have he_not : s(p.penultimate, v) ∉ (p.takeUntil p.penultimate hm).edges := fun hed ↦
    hv_not ((p.takeUntil p.penultimate hm).mem_support_of_mem_edges hed (Sym2.mem_mk_right _ _))
  have hu_reach : u ∈ G.bridgeReachSet p.penultimate v :=
    mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr
      ⟨(p.takeUntil p.penultimate hm).reverse, by simpa [Walk.edges_reverse] using he_not⟩)
  ext y
  constructor
  · rintro ⟨hys, hyv⟩
    obtain ⟨k, rfl, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hys
    have hklt : k < p.length := lt_of_le_of_ne hkle fun heq ↦ hyv (heq ▸ p.getVert_length)
    have hnot_take : s(p.penultimate, v) ∉ (p.take k).edges := fun hed ↦ by
      rw [Walk.mk_mem_edges_iff_exists] at hed; obtain ⟨j, hj, hjeq⟩ := hed
      rw [show (p.take k).length = k by simp [Nat.min_eq_left hklt.le]] at hj
      rw [show (p.take k).getVert j = p.getVert j by
          simp [Nat.min_eq_right (by omega : j ≤ k)],
        show (p.take k).getVert (j + 1) = p.getVert (j + 1) by
          simp [Nat.min_eq_right (by omega : j + 1 ≤ k)]] at hjeq
      rcases Sym2.eq_iff.mp hjeq with ⟨_, hv_eq⟩ | ⟨hv_eq, _⟩ <;>
        { have := hp.getVert_injOn (by simp; omega) (by simp) (hv_eq.trans p.getVert_length.symm)
          omega }
    exact mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hu_reach).trans
      (reachable_deleteEdges_iff_exists_walk.mpr ⟨p.take k, hnot_take⟩))
  · intro hyr
    obtain ⟨q_del⟩ := reachable_deleteEdges_of_mem_bridgeReachSet hu_reach hyr
    let q := (q_del.mapLe (deleteEdges_le _)).toPath
    have hq_edges : s(p.penultimate, v) ∉ q.1.edges :=
      hbr.notMem_edges_of_isPath_of_mem_bridgeReachSet q.2 hu_reach hyr
    rcases path_prefix_or_passes_end_of_degTwo_path hp hu1 hdeg q.2 with
      ⟨_, hzeq⟩ | ⟨hlt, _, _⟩
    · refine ⟨hzeq ▸ p.getVert_mem_support _, fun hyv ↦ ?_⟩
      subst hyv; exact hbr.notMem_bridgeReachSet hyr
    · exfalso
      have hq1 : q.1.getVert (p.length - 1) = p.penultimate :=
        getVert_eq_of_degTwo_path hp hu1 hdeg q.2 (by omega) (by omega)
      have hq2 : q.1.getVert p.length = v := by
        simpa using getVert_eq_of_degTwo_path hp hu1 hdeg q.2 le_rfl hlt.le
      have hn_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hn
      exact hq_edges ((Walk.mk_mem_edges_iff_exists q.1).mpr
        ⟨p.length - 1, by omega, by rw [Nat.sub_add_cancel hn_pos, hq1, hq2]⟩)

/-- Distinct terminal-pair branches `{y ∈ (terminalPath hconn h).support | y ≠ v}` are pairwise
disjoint. -/
theorem disjoint_terminalBranch {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) {u₁ v₁ u₂ v₂ : V}
    (h₁ : IsTerminalOf G u₁ v₁) (h₂ : IsTerminalOf G u₂ v₂) (hne : (u₁, v₁) ≠ (u₂, v₂)) :
    Disjoint {y : V | y ∈ (terminalPath hconn h₁).support ∧ y ≠ v₁}
      {y : V | y ∈ (terminalPath hconn h₂).support ∧ y ≠ v₂} := by
  refine Set.disjoint_left.mpr fun z ⟨hz₁, hzv₁⟩ ⟨hz₂, hzv₂⟩ ↦ hne ?_
  let p₁ := terminalPath hconn h₁
  let p₂ := terminalPath hconn h₂
  obtain ⟨hp₁, hdeg₁⟩ := terminalPath_spec hconn h₁
  obtain ⟨hp₂, hdeg₂⟩ := terminalPath_spec hconn h₂
  have hu₁ : G.degree u₁ = 1 := h₁.degree_eq_one
  have hu₂ : G.degree u₂ = 1 := h₂.degree_eq_one
  classical
  have hv₁_not1 : v₁ ∉ (p₁.takeUntil z hz₁).support :=
    Walk.endpoint_notMem_support_takeUntil hp₁ hz₁ hzv₁.symm
  have hv₂_not2 : v₂ ∉ (p₂.takeUntil z hz₂).support :=
    Walk.endpoint_notMem_support_takeUntil hp₂ hz₂ hzv₂.symm
  let w : G.Walk u₁ u₂ := (p₁.takeUntil z hz₁).append (p₂.takeUntil z hz₂).reverse
  let q := w.toPath
  have hdeg_le2 : ∀ y ∈ w.support, G.degree y ≤ 2 := fun y hy ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hy
    rcases hy with hy1 | hy2
    · rcases eq_or_ne y u₁ with rfl | hyu
      · omega
      · have hyv : y ≠ v₁ := fun h ↦ hv₁_not1 (h ▸ hy1)
        have := hdeg₁ y (Walk.support_takeUntil_subset_support p₁ hz₁ hy1) hyu hyv; omega
    · rcases eq_or_ne y u₂ with rfl | hyu
      · omega
      · have hyv : y ≠ v₂ := fun h ↦ hv₂_not2 (h ▸ hy2)
        have := hdeg₂ y (Walk.support_takeUntil_subset_support p₂ hz₂ hy2) hyu hyv; omega
  rcases path_prefix_or_passes_end_of_degTwo_path hp₁ hu₁ hdeg₁ q.2 with
    ⟨_, hzeq⟩ | ⟨_, hvin, _⟩
  · have hu₂_mem : u₂ ∈ p₁.support := hzeq ▸ p₁.getVert_mem_support _
    have hu₂_eq : u₁ = u₂ := by
      by_contra h12
      by_cases hu₂_v₁ : u₂ = v₁
      · subst hu₂_v₁; have : 3 ≤ G.degree u₂ := h₁.isMajorVertex.three_le_degree; omega
      · have := hdeg₁ u₂ hu₂_mem (Ne.symm h12) hu₂_v₁; omega
    subst hu₂_eq
    exact Prod.ext rfl (h₁.unique h₂)
  · have hv₁_w : v₁ ∈ w.support := w.support_toPath_subset_support hvin
    have hle2 := hdeg_le2 v₁ hv₁_w
    have hv₁_3 : 3 ≤ G.degree v₁ := h₁.isMajorVertex.three_le_degree
    omega

/-- Deleting a cycle edge `e` from a unicyclic graph `G` increases `lowerBoundL` by at most
`2`. -/
theorem lowerBoundL_deleteEdge_le_add_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsUnicyclic) {e : Sym2 V} (he : e ∈ G.edgeSet) (hnb : ¬ G.IsBridge e)
    [DecidableRel (G.deleteEdges {e}).Adj] :
    lowerBoundL (G.deleteEdges {e}) ≤ lowerBoundL G + 2 := by
  have hnot_path_G : ¬ IsPathGraph G := fun hp ↦ hG.not_isAcyclic hp.isTree.isAcyclic
  let T := G.deleteEdges {e}
  have hconn_T : T.Connected := hG.1.preconnected.connected_deleteEdges_of_not_isBridge hnb
  by_cases hpath_T : IsPathGraph T
  · rw [lowerBoundL_of_isPathGraph hpath_T]; omega
  · rw [lowerBoundL_eq_sum_sub_one hpath_T, lowerBoundL_eq_sum_sub_one hnot_path_G]
    let _ : DecidableEq V := Classical.decEq V
    let _ : DecidablePred (IsExteriorMajorVertex T) := Classical.decPred _
    let _ : DecidablePred (IsExteriorMajorVertex G) := Classical.decPred _
    let _ : ∀ v, DecidablePred (IsTerminalOf T · v) := fun _ ↦ Classical.decPred _
    let _ : ∀ v, DecidablePred (IsTerminalOf G · v) := fun _ ↦ Classical.decPred _
    let E_T := Finset.univ.filter (IsExteriorMajorVertex T)
    let E_G := Finset.univ.filter (IsExteriorMajorVertex G)
    let NewPairs : Finset (V × V) :=
      Finset.univ.filter fun p : V × V ↦ IsTerminalOf T p.1 p.2 ∧ ¬ IsTerminalOf G p.1 p.2
    obtain ⟨a, b, -, he_ab⟩ : ∃ a b : V, G.Adj a b ∧ e = s(a, b) :=
      Sym2.ind (fun x y hxy ↦ ⟨x, y, hxy, rfl⟩) e he
    have hpres_or_mem : ∀ p ∈ NewPairs, ∃ huv : IsTerminalOf T p.1 p.2,
        ∃ y ∈ (terminalPath hconn_T huv).support, y ≠ p.2 ∧ (y = a ∨ y = b) := by
      intro p hp
      obtain ⟨huv, hnotG⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨huv, ?_⟩
      by_contra hno; push Not at hno
      let pT := terminalPath hconn_T huv
      obtain ⟨hpT, hdegT⟩ := terminalPath_spec hconn_T huv
      have hu1T : T.degree p.1 = 1 := huv.degree_eq_one
      have hv3G : 3 ≤ G.degree p.2 :=
        huv.isMajorVertex.three_le_degree.trans (degree_deleteEdge_le p.2)
      have hdeg_eq : ∀ y ∈ pT.support, y ≠ p.2 → G.degree y = T.degree y := fun y hy hyv ↦
        (degree_deleteEdge_eq_of_notMem fun hye ↦ by
          rw [he_ab, Sym2.mem_iff] at hye
          exact hye.elim (hno y hy hyv).1 (hno y hy hyv).2).symm
      have hu1G : G.degree p.1 = 1 := by
        rw [hdeg_eq p.1 pT.start_mem_support (terminalPath_ne huv), hu1T]
      exact hnotG ((isTerminalOf_iff_exists_degTwo_path hG.1).mpr
        ⟨hu1G, hv3G, pT.mapLe (deleteEdges_le _), hpT.mapLe _, fun y hy hyu hyv ↦ by
          have hyp : y ∈ pT.support := by simpa using hy
          rw [hdeg_eq y hyp hyv]; exact hdegT y hyp hyu hyv⟩)
    have hcard_new : NewPairs.card ≤ 2 := by
      let f : {p // p ∈ NewPairs} → ({a, b} : Finset V) := fun ⟨p, hp⟩ ↦ by
        refine ⟨Classical.choose (Classical.choose_spec (hpres_or_mem p hp)), ?_⟩
        rcases (Classical.choose_spec (Classical.choose_spec (hpres_or_mem p hp))).2.2 with h1 | h2
        · simp [h1]
        · simp [h2]
      have hinj : Function.Injective f := by
        rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hfeq
        let huv₁ := Classical.choose (hpres_or_mem p₁ hp₁)
        let huv₂ := Classical.choose (hpres_or_mem p₂ hp₂)
        have hs₁ := Classical.choose_spec (Classical.choose_spec (hpres_or_mem p₁ hp₁))
        have hs₂ := Classical.choose_spec (Classical.choose_spec (hpres_or_mem p₂ hp₂))
        have hz : Classical.choose (Classical.choose_spec (hpres_or_mem p₁ hp₁)) =
            Classical.choose (Classical.choose_spec (hpres_or_mem p₂ hp₂)) :=
          congrArg Subtype.val hfeq
        apply Subtype.ext; by_contra hne
        exact Set.disjoint_left.mp (disjoint_terminalBranch hconn_T huv₁ huv₂ hne)
          ⟨hs₁.1, hs₁.2.1⟩ ⟨hz ▸ hs₂.1, hz ▸ hs₂.2.1⟩
      calc NewPairs.card = Fintype.card {p // p ∈ NewPairs} := (Fintype.card_coe _).symm
        _ ≤ Fintype.card ({a, b} : Finset V) := Fintype.card_le_of_injective f hinj
        _ = ({a, b} : Finset V).card := Fintype.card_coe _
        _ ≤ 2 := Finset.card_le_two
    let newAt : V → ℕ := fun v ↦
      (Finset.univ.filter fun u : V ↦ IsTerminalOf T u v ∧ ¬ IsTerminalOf G u v).card
    have hpt : ∀ v ∈ E_T, terminalDegree T v - 1 ≤ (terminalDegree G v - 1) + newAt v := by
      intro v _
      have hTcard : terminalDegree T v = (Finset.univ.filter (IsTerminalOf T · v)).card := by
        rw [terminalDegree_def, show ({u : V | IsTerminalOf T u v} : Set V) =
          ((Finset.univ.filter (IsTerminalOf T · v) : Finset V) : Set V) by ext; simp,
          Set.ncard_coe_finset]
      have hGcard : terminalDegree G v = (Finset.univ.filter (IsTerminalOf G · v)).card := by
        rw [terminalDegree_def, show ({u : V | IsTerminalOf G u v} : Set V) =
          ((Finset.univ.filter (IsTerminalOf G · v) : Finset V) : Set V) by ext; simp,
          Set.ncard_coe_finset]
      have hsub : Finset.univ.filter (IsTerminalOf T · v) ⊆
          Finset.univ.filter (IsTerminalOf G · v) ∪
            Finset.univ.filter (fun u ↦ IsTerminalOf T u v ∧ ¬ IsTerminalOf G u v) :=
        fun u hu ↦ by
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
          have huT := (Finset.mem_filter.mp hu).2
          by_cases huG : IsTerminalOf G u v
          · exact Or.inl ⟨Finset.mem_univ u, huG⟩
          · exact Or.inr ⟨Finset.mem_univ u, huT, huG⟩
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [← hTcard, ← hGcard] at hle
      dsimp only [newAt]; omega
    have hsum_G_le : ∑ v ∈ E_T, (terminalDegree G v - 1) ≤
        ∑ v ∈ E_G, (terminalDegree G v - 1) := by
      have h1 := Finset.sum_add_sum_compl E_T fun v ↦ terminalDegree G v - 1
      have h2 : ∑ v ∈ E_G, (terminalDegree G v - 1) =
          ∑ v ∈ Finset.univ, (terminalDegree G v - 1) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnot ↦ ?_
        have hpos : ¬ 0 < terminalDegree G v := fun hp ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v,
            isExteriorMajorVertex_iff.mpr ⟨isMajorVertex_of_terminalDegree_pos hp, hp⟩⟩)
        omega
      omega
    have hsum_new : ∑ v ∈ E_T, newAt v ≤ NewPairs.card := by
      have hsub_tot : E_T.biUnion (fun v ↦
          (Finset.univ.filter fun u ↦ IsTerminalOf T u v ∧ ¬ IsTerminalOf G u v).map
            ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩) ⊆ NewPairs := fun p hp ↦ by
        rw [Finset.mem_biUnion] at hp; obtain ⟨v, _, hpm⟩ := hp
        rw [Finset.mem_map] at hpm; obtain ⟨u, hu, rfl⟩ := hpm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      have hdisj : (E_T : Set V).PairwiseDisjoint fun v ↦
          (Finset.univ.filter fun u ↦ IsTerminalOf T u v ∧ ¬ IsTerminalOf G u v).map
            ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := fun v₁ _ v₂ _ hne ↦ by
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
        rw [Finset.mem_map] at hp₁ hp₂; obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, heq⟩ := hp₂
        exact (Prod.mk.inj heq).2.symm
      calc ∑ v ∈ E_T, newAt v
          = ∑ v ∈ E_T,
              ((Finset.univ.filter fun u ↦ IsTerminalOf T u v ∧ ¬ IsTerminalOf G u v).map
                ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card := by simp [newAt]
        _ = _ := (Finset.card_biUnion hdisj).symm
        _ ≤ NewPairs.card := Finset.card_le_card hsub_tot
    have hsum_pt : ∑ v ∈ E_T, (terminalDegree T v - 1) ≤
        ∑ v ∈ E_T, (terminalDegree G v - 1) + ∑ v ∈ E_T, newAt v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpt
    change ∑ v ∈ E_T, (terminalDegree T v - 1) ≤ ∑ v ∈ E_G, (terminalDegree G v - 1) + 2
    omega

end EdgeDeletion

/-! ### 2. General Lower Bounds on Metric Dimension and Zero Forcing -/

section LowerBounds

variable {V : Type*} [Fintype V]

/-- If every exterior major vertex `v` of a connected non-path graph `G` has at most one terminal
branch disjoint from `S : Set V`, then `lowerBoundL G ≤ S.ncard`. -/
theorem lowerBoundL_le_ncard_of_at_most_one_empty_branch {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hnp : ¬ IsPathGraph G) {S : Set V}
    (hbranch : ∀ v (u₁ u₂ : V), (h₁ : IsTerminalOf G u₁ v) → (h₂ : IsTerminalOf G u₂ v) →
      Disjoint {y : V | y ∈ (terminalPath hconn h₁).support ∧ y ≠ v} S →
      Disjoint {y : V | y ∈ (terminalPath hconn h₂).support ∧ y ≠ v} S → u₁ = u₂) :
    lowerBoundL G ≤ S.ncard := by
  classical
  rw [lowerBoundL_eq_sum_sub_one hnp]
  let E_G := Finset.univ.filter (IsExteriorMajorVertex G)
  let hitAt : V → Finset V := fun v ↦
    Finset.univ.filter fun u : V ↦ ∃ huv : IsTerminalOf G u v,
      ∃ z ∈ S, z ∈ (terminalPath hconn huv).support ∧ z ≠ v
  have hcard_hit : ∀ v ∈ E_G, terminalDegree G v - 1 ≤ (hitAt v).card := by
    intro v _
    have hGcard : terminalDegree G v = (Finset.univ.filter (IsTerminalOf G · v)).card := by
      rw [terminalDegree_def, show ({u : V | IsTerminalOf G u v} : Set V) =
        ((Finset.univ.filter (IsTerminalOf G · v) : Finset V) : Set V) by ext; simp,
        Set.ncard_coe_finset]
    let miss : Finset V := (Finset.univ.filter (IsTerminalOf G · v)) \ hitAt v
    have hmiss_le : miss.card ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter] at hu₁ hu₂
      have h₁ := hu₁.1.2; have h₂ := hu₂.1.2
      refine hbranch v u₁ u₂ h₁ h₂ (Set.disjoint_left.mpr fun z hz hzS ↦ hu₁.2 ?_)
        (Set.disjoint_left.mpr fun z hz hzS ↦ hu₂.2 ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, h₁, z, hzS, hz.1, hz.2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, h₂, z, hzS, hz.1, hz.2⟩
    have hsub : Finset.univ.filter (IsTerminalOf G · v) ⊆ hitAt v ∪ miss := fun u hu ↦ by
      by_cases huh : u ∈ hitAt v
      · exact Finset.mem_union_left _ huh
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu, huh⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [← hGcard] at hle; omega
  let Pairs := E_G.biUnion fun v ↦
    (hitAt v).map ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hdisj_P : (E_G : Set V).PairwiseDisjoint fun v ↦
      (hitAt v).map ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := fun v₁ _ v₂ _ hne ↦ by
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    rw [Finset.mem_map] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁; obtain ⟨_, _, heq⟩ := hp₂
    exact (Prod.mk.inj heq).2.symm
  have hsum_le : ∑ v ∈ E_G, (terminalDegree G v - 1) ≤ Pairs.card := by
    calc ∑ v ∈ E_G, (terminalDegree G v - 1)
        ≤ ∑ v ∈ E_G, (hitAt v).card := Finset.sum_le_sum hcard_hit
      _ = ∑ v ∈ E_G, ((hitAt v).map ⟨fun u ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩).card := by
          simp
      _ = Pairs.card := (Finset.card_biUnion hdisj_P).symm
  let Sfin : Finset V := (Set.toFinite S).toFinset
  have hSncard : S.ncard = Sfin.card := by
    rw [← Set.ncard_coe_finset Sfin, Set.Finite.coe_toFinset]
  have hex_of_mem : ∀ p ∈ Pairs, ∃ huv : IsTerminalOf G p.1 p.2,
      ∃ z ∈ S, z ∈ (terminalPath hconn huv).support ∧ z ≠ p.2 := fun p hp ↦ by
    rw [Finset.mem_biUnion] at hp; obtain ⟨v, _, hpv⟩ := hp; rw [Finset.mem_map] at hpv
    obtain ⟨u, hu, rfl⟩ := hpv; exact (Finset.mem_filter.mp hu).2
  let φ : {p // p ∈ Pairs} → {z // z ∈ Sfin} := fun ⟨p, hp⟩ ↦
    ⟨Classical.choose (Classical.choose_spec (hex_of_mem p hp)),
      (Set.Finite.mem_toFinset _).mpr
        (Classical.choose_spec (Classical.choose_spec (hex_of_mem p hp))).1⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hfeq
    let huv₁ := Classical.choose (hex_of_mem p₁ hp₁)
    let huv₂ := Classical.choose (hex_of_mem p₂ hp₂)
    have hz₁ := Classical.choose_spec (Classical.choose_spec (hex_of_mem p₁ hp₁))
    have hz₂ := Classical.choose_spec (Classical.choose_spec (hex_of_mem p₂ hp₂))
    have hzeq : Classical.choose (Classical.choose_spec (hex_of_mem p₁ hp₁)) =
        Classical.choose (Classical.choose_spec (hex_of_mem p₂ hp₂)) := congrArg Subtype.val hfeq
    apply Subtype.ext; by_contra hne
    exact Set.disjoint_left.mp (disjoint_terminalBranch hconn huv₁ huv₂ hne)
      ⟨hz₁.2.1, hz₁.2.2⟩ ⟨hzeq ▸ hz₂.2.1, hzeq ▸ hz₂.2.2⟩
  change ∑ v ∈ E_G, (terminalDegree G v - 1) ≤ S.ncard
  rw [hSncard]
  exact hsum_le.trans ((Fintype.card_coe Pairs).symm.trans_le
    ((Fintype.card_le_of_injective φ hφ_inj).trans_eq (Fintype.card_coe Sfin)))

/-- For every nontrivial finite connected graph `G`, `lowerBoundL G ≤ G.metricDim`. -/
theorem lowerBoundL_le_metricDim [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) : lowerBoundL G ≤ G.metricDim := by
  by_cases hP : IsPathGraph G
  · rw [lowerBoundL_of_isPathGraph hP]
    exact G.one_le_metricDim_of_nontrivial
  · obtain ⟨S, hScard, hSgen⟩ := G.exists_finset_card_eq_metricDim
    rw [← hScard, ← Set.ncard_coe_finset S]
    refine lowerBoundL_le_ncard_of_at_most_one_empty_branch hconn hP
      fun v u₁ u₂ h₁ h₂ hdisj₁ hdisj₂ ↦ ?_
    by_contra hu₁₂
    let p₁ := terminalPath hconn h₁; let p₂ := terminalPath hconn h₂
    obtain ⟨hp₁, hdeg₁⟩ := terminalPath_spec hconn h₁
    obtain ⟨hp₂, hdeg₂⟩ := terminalPath_spec hconn h₂
    have hu₁_d : G.degree u₁ = 1 := h₁.degree_eq_one
    have hu₂_d : G.degree u₂ = 1 := h₂.degree_eq_one
    have hn₁ : ¬ p₁.Nil := Walk.not_nil_of_ne (terminalPath_ne h₁)
    have hn₂ : ¬ p₂.Nil := Walk.not_nil_of_ne (terminalPath_ne h₂)
    let x₁ := p₁.penultimate; let x₂ := p₂.penultimate
    have hx₁₂ : x₁ ≠ x₂ := fun heq ↦
      hu₁₂ (eq_terminal_of_penultimate_eq hp₁ hp₂ hu₁_d hu₂_d
        (terminalPath_ne h₁) (terminalPath_ne h₂) hdeg₁ heq)
    have hbr₁ : G.IsBridge s(x₁, v) :=
      isBridge_of_mem_edges_degTwo_path hp₁ hu₁_d hdeg₁ (p₁.mk_penultimate_end_mem_edges hn₁)
    have hbr₂ : G.IsBridge s(x₂, v) :=
      isBridge_of_mem_edges_degTwo_path hp₂ hu₂_d hdeg₂ (p₂.mk_penultimate_end_mem_edges hn₂)
    obtain ⟨s, hsS, hne_dist⟩ := (hconn.isMetricGenerator_iff_dist (S : Set V)).mp hSgen hx₁₂
    apply hne_dist
    have hs₁ : s ∈ G.bridgeReachSet v x₁ := by
      rw [hconn.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr₁,
        ← terminalBranch_eq_bridgeReachSet hconn h₁]
      exact fun hsB ↦ Set.disjoint_left.mp hdisj₁ hsB hsS
    have hs₂ : s ∈ G.bridgeReachSet v x₂ := by
      rw [hconn.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr₂,
        ← terminalBranch_eq_bridgeReachSet hconn h₂]
      exact fun hsB ↦ Set.disjoint_left.mp hdisj₂ hsB hsS
    have hd₁ := hconn.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr₁) hs₁
      (G.self_mem_bridgeReachSet x₁ v)
    have hd₂ := hconn.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr₂) hs₂
      (G.self_mem_bridgeReachSet x₂ v)
    simp only [SimpleGraph.dist_self, add_zero] at hd₁ hd₂
    rw [hd₁, hd₂]

/-- For every finite connected graph `G`, `lowerBoundL G ≤ G.zeroForcingNumber`. -/
theorem lowerBoundL_le_zeroForcingNumber {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) : lowerBoundL G ≤ G.zeroForcingNumber := by
  have : Nonempty V := hconn.nonempty
  by_cases hP : IsPathGraph G
  · rw [lowerBoundL_of_isPathGraph hP]
    exact G.one_le_zeroForcingNumber
  · obtain ⟨Z, hZ, hZcard⟩ := G.exists_isZeroForcingSet_ncard_eq
    rw [← hZcard]
    obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hZ
    refine lowerBoundL_le_ncard_of_at_most_one_empty_branch hconn hP
      fun v u₁ u₂ h₁ h₂ hdisj₁ hdisj₂ ↦ ?_
    by_contra hu₁₂
    let p₁ := terminalPath hconn h₁; let p₂ := terminalPath hconn h₂
    obtain ⟨hp₁, hdeg₁⟩ := terminalPath_spec hconn h₁
    obtain ⟨hp₂, _⟩ := terminalPath_spec hconn h₂
    have hu₁_d : G.degree u₁ = 1 := h₁.degree_eq_one
    have hu₂_d : G.degree u₂ = 1 := h₂.degree_eq_one
    have hn₁ : ¬ p₁.Nil := Walk.not_nil_of_ne (terminalPath_ne h₁)
    have hn₂ : ¬ p₂.Nil := Walk.not_nil_of_ne (terminalPath_ne h₂)
    let x₁ := p₁.penultimate; let x₂ := p₂.penultimate
    have hx₁₂ : x₁ ≠ x₂ := fun heq ↦
      hu₁₂ (eq_terminal_of_penultimate_eq hp₁ hp₂ hu₁_d hu₂_d
        (terminalPath_ne h₁) (terminalPath_ne h₂) hdeg₁ heq)
    have hadj₁ : G.Adj v x₁ := (p₁.adj_penultimate hn₁).symm
    have hadj₂ : G.Adj v x₂ := (p₂.adj_penultimate hn₂).symm
    let B₁ := G.bridgeReachSet x₁ v
    let B₂ := G.bridgeReachSet x₂ v
    have hB₁_eq := terminalBranch_eq_bridgeReachSet hconn h₁
    have hB₂_eq := terminalBranch_eq_bridgeReachSet hconn h₂
    have hx₁_B : x₁ ∈ B₁ ∪ B₂ := Or.inl (G.self_mem_bridgeReachSet x₁ v)
    have hx₁_notZ : x₁ ∉ Z := fun hz ↦
      Set.disjoint_left.mp hdisj₁ (hB₁_eq.symm ▸ G.self_mem_bridgeReachSet x₁ v) hz
    have hex_i : ∃ i : ℕ, ∃ hi : i < L.length, L[i].2 ∈ B₁ ∪ B₂ := by
      have hx₁_mem : x₁ ∈ Z ∪ {w | w ∈ L.map Prod.snd} := huniv.symm ▸ Set.mem_univ x₁
      rcases hx₁_mem with hz | hmap
      · exact (hx₁_notZ hz).elim
      · obtain ⟨pair, hpair, h2⟩ := List.mem_map.mp hmap
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpair
        exact ⟨i, hi, h2 ▸ hx₁_B⟩
    classical
    let i₀ := Nat.find hex_i
    obtain ⟨hi₀, htarget⟩ := Nat.find_spec hex_i
    have hbefore : ∀ z ∈ B₁ ∪ B₂, z ∉ forcingPrefix Z L i₀ := by
      rintro z hzB (hzZ | htake)
      · rcases hzB with hz₁ | hz₂
        · exact Set.disjoint_left.mp hdisj₁ (hB₁_eq.symm ▸ hz₁) hzZ
        · exact Set.disjoint_left.mp hdisj₂ (hB₂_eq.symm ▸ hz₂) hzZ
      · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp htake
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hpair
        exact Nat.find_min hex_i (by omega : j < i₀) ⟨by omega, hzB⟩
    have hzf := hL ⟨i₀, hi₀⟩
    have hsrc_not : L[i₀].1 ∉ B₁ ∪ B₂ := fun hs ↦ hbefore L[i₀].1 hs hzf.1
    have hv_eq_src : L[i₀].1 = v := by
      rcases htarget with ht₁ | ht₂
      · exact (eq_of_mem_bridgeReachSet_of_notMem_of_adj ht₁
          (fun h ↦ hsrc_not (Or.inl h)) hzf.2.2.1.symm).2
      · exact (eq_of_mem_bridgeReachSet_of_notMem_of_adj ht₂
          (fun h ↦ hsrc_not (Or.inr h)) hzf.2.2.1.symm).2
    have hx₁_white : x₁ ∉ forcingPrefix Z L i₀ :=
      hbefore x₁ (Or.inl (G.self_mem_bridgeReachSet x₁ v))
    have hx₂_white : x₂ ∉ forcingPrefix Z L i₀ :=
      hbefore x₂ (Or.inr (G.self_mem_bridgeReachSet x₂ v))
    have h1 := hzf.2.2.2 x₁ (hv_eq_src ▸ hadj₁) hx₁_white
    have h2 := hzf.2.2.2 x₂ (hv_eq_src ▸ hadj₂) hx₂_white
    exact hx₁₂ (h1.trans h2.symm)

/-- On the 1-vertex path `pathGraph 1`, `(pathGraph 1).IsTree` holds and `lowerBoundL (pathGraph 1)
= 1`, whereas `(pathGraph 1).metricDim = 0`, witnessing why `[Nontrivial V]` is required for
`lowerBoundL G ≤ G.metricDim` and `T.metricDim = lowerBoundL T`. -/
theorem pathGraph_one_counterexample_lowerbound :
    (pathGraph 1).IsTree ∧ lowerBoundL (pathGraph 1) = 1 ∧ (pathGraph 1).metricDim = 0 := by
  refine ⟨isTree_pathGraph.mpr (by decide),
    lowerBoundL_of_isPathGraph (isPathGraph_iff.mpr ⟨1, le_rfl, ⟨Iso.refl⟩⟩), ?_⟩
  have hgen : (pathGraph 1).IsMetricGenerator ((∅ : Finset (Fin 1)) : Set (Fin 1)) :=
    fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim
  exact Nat.eq_zero_of_le_zero
    ((metricDim_le_of_isMetricGenerator hgen).trans_eq Finset.card_empty)

end LowerBounds

end Papers.arxiv_2111_07845

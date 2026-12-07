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

public import Papers.arxiv_2111_07845.TreeBasis

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Metric Dimension versus Zero Forcing Number on Finite Trees

This module compares the metric dimension and zero forcing number on finite trees: it proves
`T.metricDim ≤ T.zeroForcingNumber` for every finite tree `T`, establishes forward and reverse
degree-2 pendant-path propagation into `zeroForcingClosure`, characterizes equality
`T.metricDim = T.zeroForcingNumber` both on non-path trees and on arbitrary nontrivial finite
trees, and exhibits the 3-vertex path `pathGraph 3` showing why path graphs must be accounted for
explicitly in the equality characterization.

## Main declarations

* `Papers.arxiv_2111_07845.subset_zeroForcingClosure_of_degTwo_path`,
  `Papers.arxiv_2111_07845.reverse_subset_zeroForcingClosure_of_degTwo_path`
* `Papers.arxiv_2111_07845.isTree_metricDim_le_zeroForcingNumber`
* `Papers.arxiv_2111_07845.isTree_metricDim_eq_zeroForcingNumber_iff_of_not_isPathGraph`
* `Papers.arxiv_2111_07845.isTree_metricDim_eq_zeroForcingNumber_iff`
* `Papers.arxiv_2111_07845.pathGraph_three_counterexample_treecomp`

## Source correspondence

* Lemma `` (`main.tex` lines 295–297 of `arXiv:2111.07845v2`):
  `isTree_metricDim_le_zeroForcingNumber` (`dim(T) ≤ Z(T)` for all finite trees),
  `isTree_metricDim_eq_zeroForcingNumber_iff_of_not_isPathGraph` (equality characterization on
  finite non-path trees), and `isTree_metricDim_eq_zeroForcingNumber_iff` (repaired equality
  characterization across all nontrivial finite trees).

## Formalization Notes

Lemma `` (`main.tex` lines 295–297 of `arXiv:2111.07845v2`) states without
excluding paths that `dim(T) = Z(T)` holds if and only if `T` has no interior degree-2 vertices
and every major vertex has terminal degree at least `2`. By the compiled definition (`main.tex`
lines 269–270), a path graph `P_n` with `n ≥ 3` has no major vertices and therefore its internal
degree-2 vertices are interior degree-2 vertices, even though `dim(P_n) = Z(P_n) = 1` (witnessed
on `P_3` by `pathGraph_three_counterexample_treecomp`; on `P_1`, `dim(P_1) = 0 < 1 = Z(P_1)`).
Restricting to `¬ IsPathGraph T` yields
`isTree_metricDim_eq_zeroForcingNumber_iff_of_not_isPathGraph`, and including `IsPathGraph T` on
`[Nontrivial V]` yields `isTree_metricDim_eq_zeroForcingNumber_iff`.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

section TreeComparison

variable {V : Type*}

/-- For every finite tree `T`, `T.metricDim ≤ T.zeroForcingNumber`. -/
theorem isTree_metricDim_le_zeroForcingNumber [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) : T.metricDim ≤ T.zeroForcingNumber := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hnt : Nontrivial V
  · rw [isTree_metricDim_eq_lowerBoundL hT]
    exact lowerBoundL_le_zeroForcingNumber hT.connected
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hgen : T.IsMetricGenerator ((∅ : Finset V) : Set V) := fun x y hxy ↦
      (hxy (Subsingleton.elim x y)).elim
    exact ((metricDim_le_of_isMetricGenerator hgen).trans_eq Finset.card_empty).trans
      (Nat.zero_le _)

variable [Fintype V]

/-- Sequential zero forcing along a degree-2 internal path `p : G.Walk u v` starting from a
degree-1 vertex `u ∈ B`: `B` zero-forces every vertex of `p.support` (including `v`). -/
theorem subset_zeroForcingClosure_of_degTwo_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (hu : G.degree u = 1)
    (hdeg : ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2)
    {B : Set V} (huB : u ∈ B) : {y : V | y ∈ p.support} ⊆ G.zeroForcingClosure B := by
  suffices hstep : ∀ k ≤ p.length, p.getVert k ∈ G.zeroForcingClosure B by
    intro y hy; obtain ⟨k, rfl, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    exact hstep k hkle
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simpa using G.subset_zeroForcingClosure B huB
    | succ k =>
      have hk_cl : p.getVert k ∈ G.zeroForcingClosure B := ih k (Nat.lt_succ_self k) (by omega)
      by_cases hmem : p.getVert (k + 1) ∈ G.zeroForcingClosure B
      · exact hmem
      · rw [← G.zeroForcingStep_zeroForcingClosure B]
        refine Or.inr ⟨p.getVert k, hk_cl, hmem, p.adj_getVert_succ hk, fun w hadj hw_not ↦ ?_⟩
        refine step_eq_succ_of_degTwo_path hp hu hdeg hk hadj fun _ heq ↦ hw_not ?_
        exact heq ▸ ih (k - 1) (by omega) (by omega)

/-- Reverse sequential zero forcing along a degree-2 internal path `p : G.Walk u v` from
`v ∈ G.zeroForcingClosure C` down to `u`, once all neighbors of `v` other than `p.penultimate`
already belong to `G.zeroForcingClosure C`. -/
theorem reverse_subset_zeroForcingClosure_of_degTwo_path {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    (hdeg : ∀ y ∈ p.support, y ≠ u → y ≠ v → G.degree y = 2)
    {C : Set V} (hvC : v ∈ G.zeroForcingClosure C)
    (hv_nbrs : ∀ w, G.Adj v w → w ≠ p.penultimate → w ∈ G.zeroForcingClosure C) :
    {y : V | y ∈ p.support} ⊆ G.zeroForcingClosure C := by
  classical
  suffices hdown : ∀ d ≤ p.length, p.getVert (p.length - d) ∈ G.zeroForcingClosure C by
    intro y hy; obtain ⟨k, rfl, hkle⟩ := Walk.mem_support_iff_exists_getVert.mp hy
    simpa [Nat.sub_sub_self hkle] using hdown (p.length - k) (by omega)
  intro d hd
  induction d using Nat.strongRecOn with
  | ind d ih =>
    cases d with
    | zero => simpa using hvC
    | succ d =>
      have hcur_cl : p.getVert (p.length - d) ∈ G.zeroForcingClosure C :=
        ih d (Nat.lt_succ_self d) (by omega)
      let nxt := p.getVert (p.length - (d + 1))
      by_cases hmem : nxt ∈ G.zeroForcingClosure C
      · exact hmem
      · rw [← G.zeroForcingStep_zeroForcingClosure C]
        have heq_idx : p.length - (d + 1) + 1 = p.length - d := by omega
        have hadj_step : G.Adj (p.getVert (p.length - d)) nxt := by
          dsimp [nxt]; rw [← heq_idx]
          exact (p.adj_getVert_succ (by omega)).symm
        refine Or.inr
          ⟨p.getVert (p.length - d), hcur_cl, hmem, hadj_step, fun w hadj hw_not ↦ ?_⟩
        cases d with
        | zero =>
          have hv_eq : p.getVert (p.length - 0) = v := by simp
          rw [hv_eq] at hadj
          by_contra hne_pen
          exact hw_not (hv_nbrs w hadj hne_pen)
        | succ d' =>
          have hd'2 : d' + 1 + 1 ≤ p.length := hd
          let m := p.length - (d' + 1)
          have hm_ne_u : p.getVert m ≠ u := fun heq ↦ by
            have := hp.getVert_injOn (by dsimp [m]; omega) (by simp)
              (heq.trans p.getVert_zero.symm)
            dsimp [m] at this; omega
          have hm_ne_v : p.getVert m ≠ v := fun heq ↦ by
            have := hp.getVert_injOn (by dsimp [m]; omega) (by simp)
              (heq.trans p.getVert_length.symm)
            dsimp [m] at this; omega
          have hd2 : G.degree (p.getVert m) = 2 :=
            hdeg _ (p.getVert_mem_support m) hm_ne_u hm_ne_v
          let up := p.getVert (p.length - d')
          have hm_up : m + 1 = p.length - d' := by dsimp [m]; omega
          have ha_up : G.Adj (p.getVert m) up := by
            dsimp [up]; rw [← hm_up]; exact p.adj_getVert_succ (by dsimp [m]; omega)
          have ha_dn : G.Adj (p.getVert m) nxt := hadj_step
          have hup_cl : up ∈ G.zeroForcingClosure C := ih d' (by omega) (by omega)
          have hw_ne_up : w ≠ up := fun h ↦ hw_not (h ▸ hup_cl)
          have hup_ne_nxt : up ≠ nxt := fun heq ↦ by
            have := hp.getVert_injOn (by dsimp [up]; omega) (by dsimp [nxt]; omega) heq
            omega
          by_contra hw_ne_nxt
          have hw_ne_nxt' : w ≠ nxt := hw_ne_nxt
          have hsub3 : ({w, up, nxt} : Finset V) ⊆ G.neighborFinset (p.getVert m) := fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rw [mem_neighborFinset]
            rcases hx with rfl | rfl | rfl <;> assumption
          have hle := Finset.card_le_card hsub3
          rw [Finset.card_insert_of_notMem (by simp [hw_ne_up, hw_ne_nxt']),
            Finset.card_pair hup_ne_nxt, card_neighborFinset_eq_degree, hd2] at hle
          omega

/-- Vertices covered by major vertices of terminal degree at least `2` together with all of their
pendant terminal branches. -/
private def majorTwoCover {T : SimpleGraph V} [DecidableRel T.Adj] (hconn : T.Connected) :
    Set V :=
  ⋃ (v : V) (_ : IsMajorVertex T v ∧ 2 ≤ terminalDegree T v),
    insert v (⋃ (u : V) (huv : IsTerminalOf T u v),
      {y : V | y ∈ (terminalPath hconn huv).support ∧ y ≠ v})

private lemma majorTwoCover_eq_univ_iff [Nontrivial V] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hnp : ¬ IsPathGraph T) :
    majorTwoCover hT.connected = Set.univ ↔
      (∀ x, ¬ IsInteriorDegTwoVertex T x) ∧
        (∀ v, IsMajorVertex T v → 2 ≤ terminalDegree T v) := by
  constructor
  · intro hcov
    refine ⟨fun x hxint ↦ ?_, fun v hvmaj ↦ ?_⟩
    · obtain ⟨hx2, hnot_ext⟩ := isInteriorDegTwoVertex_iff.mp hxint
      apply hnot_ext
      have hxC : x ∈ majorTwoCover hT.connected := hcov.symm ▸ Set.mem_univ x
      simp only [majorTwoCover, Set.mem_iUnion, Set.mem_insert_iff] at hxC
      obtain ⟨v, ⟨hvm, _⟩, rfl | ⟨u, huv, hxs, _⟩⟩ := hxC
      · have := hvm.three_le_degree; omega
      · obtain ⟨hp, hdeg⟩ := terminalPath_spec hT.connected huv
        exact isExteriorDegTwoVertex_iff.mpr
          ⟨hx2, u, v, huv, terminalPath hT.connected huv, hp, hxs, hdeg⟩
    · have hvC : v ∈ majorTwoCover hT.connected := hcov.symm ▸ Set.mem_univ v
      simp only [majorTwoCover, Set.mem_iUnion, Set.mem_insert_iff] at hvC
      obtain ⟨w, ⟨_, hw2⟩, rfl | ⟨u, huw, hvs, hvw⟩⟩ := hvC
      · exact hw2
      · obtain ⟨_, hdeg⟩ := terminalPath_spec hT.connected huw
        by_cases hvu : v = u
        · subst hvu; have := huw.degree_eq_one; have := hvmaj.three_le_degree; omega
        · have := hdeg v hvs hvu hvw; have := hvmaj.three_le_degree; omega
  · rintro ⟨hno_int2, hmaj2⟩
    ext x; simp only [Set.mem_univ, iff_true]
    have hdeg_pos : 0 < T.degree x := by
      obtain ⟨y, hxy⟩ := exists_ne x
      have hn : ¬ (hT.uniquePath x y).Nil := Walk.not_nil_of_ne hxy.symm
      rw [← card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨_, (mem_neighborFinset T x _).mpr ((hT.uniquePath x y).adj_snd hn)⟩
    rcases lt_trichotomy (T.degree x) 2 with hd1 | hd2 | hd3
    · have hdeg1 : T.degree x = 1 := by omega
      obtain ⟨w₀, hw₀m, _⟩ := exists_major_two_le_terminalDegree hT hnp
      classical
      let Mfin : Finset V := Finset.univ.filter (IsMajorVertex T)
      obtain ⟨v, hvM, hvmin⟩ := Mfin.exists_min_image (T.dist x)
        ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀m⟩⟩
      have hvm : IsMajorVertex T v := (Finset.mem_filter.mp hvM).2
      have hxv : IsTerminalOf T x v := by
        refine (isTerminalOf_iff_exists_degTwo_path hT.connected).mpr
          ⟨hdeg1, hvm.three_le_degree, hT.uniquePath x v, hT.uniquePath_isPath x v,
            fun y hy hyx hyv ↦ ?_⟩
        obtain ⟨q₁, q₂, _, _, hp_eq⟩ :=
          (hT.uniquePath_isPath x v).mem_support_iff_exists_append.mp hy
        have hn1 : ¬ q₁.Nil := Walk.not_nil_of_ne hyx.symm
        have hn2 : ¬ q₂.Nil := Walk.not_nil_of_ne hyv
        have ha1 : T.Adj y q₁.penultimate := (q₁.adj_penultimate hn1).symm
        have ha2 : T.Adj y q₂.snd := q₂.adj_snd hn2
        have hne12 : q₁.penultimate ≠ q₂.snd := fun heq ↦
          (hp_eq ▸ hT.uniquePath_isPath x v).ne_of_mem_support_of_append ha1.ne.symm
            (q₁.getVert_mem_support _) (heq ▸ q₂.getVert_mem_support 1) rfl
        have hge2 : 2 ≤ T.degree y := by
          rw [← card_neighborFinset_eq_degree]
          have hsub : ({q₁.penultimate, q₂.snd} : Finset V) ⊆ T.neighborFinset y := fun t ht ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rw [mem_neighborFinset]
            rcases ht with rfl | rfl <;> assumption
          exact (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card hsub)
        by_contra hne2
        have hym : IsMajorVertex T y := isMajorVertex_iff.mpr (by omega)
        have hle := hvmin y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hym⟩)
        have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hy
        have hpos := hT.connected.pos_dist_of_ne hyv
        omega
      simp only [majorTwoCover, Set.mem_iUnion, Set.mem_insert_iff]
      exact ⟨v, ⟨hvm, hmaj2 v hvm⟩, Or.inr ⟨x, hxv,
        (terminalPath hT.connected hxv).start_mem_support, terminalPath_ne hxv⟩⟩
    · have hext : IsExteriorDegTwoVertex T x := by
        by_contra hne; exact hno_int2 x (isInteriorDegTwoVertex_iff.mpr ⟨hd2, hne⟩)
      obtain ⟨_, u, v, huv, p, hp, hxs, _⟩ := isExteriorDegTwoVertex_iff.mp hext
      have hp_eq : p = terminalPath hT.connected huv :=
        (hT.uniquePath_eq_of_isPath hp).trans
          (hT.uniquePath_eq_of_isPath (terminalPath_spec hT.connected huv).1).symm
      have hxv : x ≠ v := by rintro rfl; have := huv.isMajorVertex.three_le_degree; omega
      simp only [majorTwoCover, Set.mem_iUnion, Set.mem_insert_iff]
      exact ⟨v, ⟨huv.isMajorVertex, hmaj2 v huv.isMajorVertex⟩,
        Or.inr ⟨u, huv, hp_eq ▸ hxs, hxv⟩⟩
    · have hxm : IsMajorVertex T x := isMajorVertex_iff.mpr (by omega)
      simp only [majorTwoCover, Set.mem_iUnion, Set.mem_insert_iff]
      exact ⟨x, ⟨hxm, hmaj2 x hxm⟩, Or.inl rfl⟩

/-- Any zero forcing set `Z` of cardinality `lowerBoundL T` on a finite non-path tree `T` is
contained in the union of terminal branches of major vertices `v` with `2 ≤ terminalDegree T v`,
and leaves at least one terminal branch disjoint from `Z` at every such major vertex. -/
private lemma subset_branches_and_exists_disjoint_of_ncard_eq {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hnp : ¬ IsPathGraph T)
    {Z : Set V} (hZ : T.IsZeroForcingSet Z) (hZ_eq : Z.ncard = lowerBoundL T) :
    (Z ⊆ ⋃ (v : V) (_ : IsMajorVertex T v ∧ 2 ≤ terminalDegree T v)
        (u : V) (huv : IsTerminalOf T u v),
        {y : V | y ∈ (terminalPath hT.connected huv).support ∧ y ≠ v}) ∧
      ∀ v, IsMajorVertex T v ∧ 2 ≤ terminalDegree T v →
        ∃ (u : V) (huv : IsTerminalOf T u v),
          Disjoint {y : V | y ∈ (terminalPath hT.connected huv).support ∧ y ≠ v} Z := by
  classical
  obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hZ
  let M₂ : Set V := {v : V | IsMajorVertex T v ∧ 2 ≤ terminalDegree T v}
  let AllB : Set V := ⋃ (v : V) (_ : v ∈ M₂) (u : V) (huv : IsTerminalOf T u v),
    {y : V | y ∈ (terminalPath hT.connected huv).support ∧ y ≠ v}
  have hat_most_one : ∀ v (u₁ u₂ : V), (h₁ : IsTerminalOf T u₁ v) → (h₂ : IsTerminalOf T u₂ v) →
      Disjoint {y : V | y ∈ (terminalPath hT.connected h₁).support ∧ y ≠ v} Z →
      Disjoint {y : V | y ∈ (terminalPath hT.connected h₂).support ∧ y ≠ v} Z → u₁ = u₂ := by
    intro v u₁ u₂ h₁ h₂ hdisj₁ hdisj₂
    by_contra hu₁₂
    let p₁ := terminalPath hT.connected h₁; let p₂ := terminalPath hT.connected h₂
    obtain ⟨hp₁, hdeg₁⟩ := terminalPath_spec hT.connected h₁
    obtain ⟨hp₂, _⟩ := terminalPath_spec hT.connected h₂
    have hn₁ : ¬ p₁.Nil := Walk.not_nil_of_ne (terminalPath_ne h₁)
    have hn₂ : ¬ p₂.Nil := Walk.not_nil_of_ne (terminalPath_ne h₂)
    let x₁ := p₁.penultimate; let x₂ := p₂.penultimate
    have hx₁₂ : x₁ ≠ x₂ := fun heq' ↦ hu₁₂ (eq_terminal_of_penultimate_eq hp₁ hp₂
      h₁.degree_eq_one h₂.degree_eq_one (terminalPath_ne h₁) (terminalPath_ne h₂) hdeg₁ heq')
    have hadj₁ : T.Adj v x₁ := (p₁.adj_penultimate hn₁).symm
    have hadj₂ : T.Adj v x₂ := (p₂.adj_penultimate hn₂).symm
    let B₁ := T.bridgeReachSet x₁ v; let B₂ := T.bridgeReachSet x₂ v
    have hB₁_eq := terminalBranch_eq_bridgeReachSet hT.connected h₁
    have hB₂_eq := terminalBranch_eq_bridgeReachSet hT.connected h₂
    have hex_i : ∃ i : ℕ, ∃ hi : i < L.length, L[i].2 ∈ B₁ ∪ B₂ := by
      have hx₁_mem : x₁ ∈ Z ∪ {w | w ∈ L.map Prod.snd} := huniv.symm ▸ Set.mem_univ x₁
      rcases hx₁_mem with hz | hmap
      · exact (Set.disjoint_left.mp hdisj₁
          (hB₁_eq.symm ▸ T.self_mem_bridgeReachSet x₁ v) hz).elim
      · obtain ⟨pair, hpair, h2⟩ := List.mem_map.mp hmap
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpair
        exact ⟨i, hi, h2 ▸ Or.inl (T.self_mem_bridgeReachSet x₁ v)⟩
    let i₀ := Nat.find hex_i
    obtain ⟨hi₀, htarget⟩ := Nat.find_spec hex_i
    have hbefore : ∀ z ∈ B₁ ∪ B₂, z ∉ forcingPrefix Z L i₀ := by
      rintro z hzB (hzZ | htake)
      · exact hzB.elim (fun hz₁ ↦ Set.disjoint_left.mp hdisj₁ (hB₁_eq.symm ▸ hz₁) hzZ)
          (fun hz₂ ↦ Set.disjoint_left.mp hdisj₂ (hB₂_eq.symm ▸ hz₂) hzZ)
      · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp htake
        obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hpair
        exact Nat.find_min hex_i (by omega : j < i₀) ⟨by omega, hzB⟩
    have hzf := hL ⟨i₀, hi₀⟩
    have hsrc_not : L[i₀].1 ∉ B₁ ∪ B₂ := fun hs ↦ hbefore L[i₀].1 hs hzf.1
    have hv_eq_src : L[i₀].1 = v := htarget.elim
      (fun ht₁ ↦ (eq_of_mem_bridgeReachSet_of_notMem_of_adj ht₁
        (fun h ↦ hsrc_not (Or.inl h)) hzf.2.2.1.symm).2)
      (fun ht₂ ↦ (eq_of_mem_bridgeReachSet_of_notMem_of_adj ht₂
        (fun h ↦ hsrc_not (Or.inr h)) hzf.2.2.1.symm).2)
    exact hx₁₂ ((hzf.2.2.2 x₁ (hv_eq_src ▸ hadj₁)
      (hbefore x₁ (Or.inl (T.self_mem_bridgeReachSet x₁ v)))).trans
      (hzf.2.2.2 x₂ (hv_eq_src ▸ hadj₂)
        (hbefore x₂ (Or.inr (T.self_mem_bridgeReachSet x₂ v)))).symm)
  have hZ_inter_ge : lowerBoundL T ≤ (Z ∩ AllB).ncard := by
    refine lowerBoundL_le_ncard_of_at_most_one_empty_branch hT.connected hnp
      fun v u₁ u₂ h₁ h₂ hd₁ hd₂ ↦ ?_
    by_cases hter2 : 2 ≤ terminalDegree T v
    · have hvM₂ : v ∈ M₂ := ⟨h₁.isMajorVertex, hter2⟩
      exact hat_most_one v u₁ u₂ h₁ h₂
        (Set.disjoint_left.mpr fun z hz hzZ ↦ Set.disjoint_left.mp hd₁ hz
          ⟨hzZ, Set.mem_iUnion₂.mpr ⟨v, hvM₂, Set.mem_iUnion₂.mpr ⟨u₁, h₁, hz⟩⟩⟩)
        (Set.disjoint_left.mpr fun z hz hzZ ↦ Set.disjoint_left.mp hd₂ hz
          ⟨hzZ, Set.mem_iUnion₂.mpr ⟨v, hvM₂, Set.mem_iUnion₂.mpr ⟨u₂, h₂, hz⟩⟩⟩)
    · by_contra hu₁₂
      have hgt : 1 < ({u : V | IsTerminalOf T u v}).ncard :=
        (Set.one_lt_ncard (Set.toFinite _)).mpr ⟨u₁, h₁, u₂, h₂, hu₁₂⟩
      rw [← terminalDegree_def] at hgt; omega
  have hZ_sub_AllB : Z ⊆ AllB := by
    have heq_set := Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (hZ_eq.trans_le hZ_inter_ge) (Set.toFinite Z)
    exact heq_set ▸ Set.inter_subset_right
  refine ⟨hZ_sub_AllB, fun v₀ hv₀ ↦ ?_⟩
  by_contra hno_emp; push Not at hno_emp
  have hpos₀ : 0 < ({u : V | IsTerminalOf T u v₀}).ncard := by
    rw [← terminalDegree_def]; have := hv₀.2; omega
  obtain ⟨u₀, hu₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos₀
  obtain ⟨z₀, hz₀B, hz₀Z⟩ := Set.not_disjoint_iff.mp (hno_emp u₀ hu₀)
  have hle_rem : lowerBoundL T ≤ (Z \ {z₀}).ncard := by
    refine lowerBoundL_le_ncard_of_at_most_one_empty_branch hT.connected hnp
      fun v u₁ u₂ h₁ h₂ hd₁ hd₂ ↦ ?_
    by_cases hvv₀ : v = v₀
    · subst hvv₀
      obtain ⟨z₁, hz₁B, hz₁Z⟩ := Set.not_disjoint_iff.mp (hno_emp u₁ h₁)
      obtain ⟨z₂, hz₂B, hz₂Z⟩ := Set.not_disjoint_iff.mp (hno_emp u₂ h₂)
      have hz₁_eq : z₁ = z₀ := by
        by_contra hne; exact Set.disjoint_left.mp hd₁ hz₁B ⟨hz₁Z, hne⟩
      have hz₂_eq : z₂ = z₀ := by
        by_contra hne; exact Set.disjoint_left.mp hd₂ hz₂B ⟨hz₂Z, hne⟩
      by_contra hu₁₂
      exact Set.disjoint_left.mp (disjoint_terminalBranch hT.connected h₁ h₂
        (fun h ↦ hu₁₂ (Prod.mk.inj h).1)) (hz₁_eq ▸ hz₁B) (hz₂_eq ▸ hz₂B)
    · refine hat_most_one v u₁ u₂ h₁ h₂
        (Set.disjoint_left.mpr fun z hz hzZ ↦ Set.disjoint_left.mp hd₁ hz ⟨hzZ, fun hzeq ↦
          Set.disjoint_left.mp (disjoint_terminalBranch hT.connected h₁ hu₀
            (fun hp ↦ hvv₀ (Prod.mk.inj hp).2)) hz (hzeq ▸ hz₀B)⟩)
        (Set.disjoint_left.mpr fun z hz hzZ ↦ Set.disjoint_left.mp hd₂ hz ⟨hzZ, fun hzeq ↦
          Set.disjoint_left.mp (disjoint_terminalBranch hT.connected h₂ hu₀
            (fun hp ↦ hvv₀ (Prod.mk.inj hp).2)) hz (hzeq ▸ hz₀B)⟩)
  have hcard_sd := Set.ncard_sdiff_singleton_add_one hz₀Z (Set.toFinite Z)
  omega

private lemma majorTwoCover_eq_univ_of_lowerBoundL_eq {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hnp : ¬ IsPathGraph T)
    (heq : lowerBoundL T = T.zeroForcingNumber) :
    majorTwoCover hT.connected = Set.univ := by
  classical
  obtain ⟨Z, hZ, hZcard⟩ := T.exists_isZeroForcingSet_ncard_eq
  have hZ_eq : Z.ncard = lowerBoundL T := hZcard.trans heq.symm
  obtain ⟨hZ_sub_AllB, hex_empty_branch⟩ :=
    subset_branches_and_exists_disjoint_of_ncard_eq hT hnp hZ hZ_eq
  obtain ⟨L, hL, _, _, huniv, _⟩ := exists_isForcingSeq_of_isZeroForcingSet hZ
  let M₂ : Set V := {v : V | IsMajorVertex T v ∧ 2 ≤ terminalDegree T v}
  let Cov := majorTwoCover hT.connected
  by_contra hnot_univ
  obtain ⟨w₀, hw₀W⟩ : (Covᶜ : Set V).Nonempty := Set.nonempty_compl.mpr hnot_univ
  have hAllB_sub_Cov :
      (⋃ (v : V) (_ : v ∈ M₂) (u : V) (huv : IsTerminalOf T u v),
        {y : V | y ∈ (terminalPath hT.connected huv).support ∧ y ≠ v}) ⊆ Cov := fun z hz ↦ by
    simp only [Set.mem_iUnion] at hz
    obtain ⟨v, hvM, u, huv, hzs⟩ := hz
    exact Set.mem_iUnion₂.mpr ⟨v, hvM, Set.mem_insert_of_mem v
      (Set.mem_iUnion₂.mpr ⟨u, huv, hzs⟩)⟩
  have hW_disj_Z : Disjoint (Covᶜ : Set V) Z :=
    Set.disjoint_left.mpr fun z hzW hzZ ↦ hzW (hAllB_sub_Cov (hZ_sub_AllB hzZ))
  have hex_w : ∃ i : ℕ, ∃ hi : i < L.length, L[i].2 ∈ (Covᶜ : Set V) := by
    have hw₀_mem : w₀ ∈ Z ∪ {w | w ∈ L.map Prod.snd} := huniv.symm ▸ Set.mem_univ w₀
    rcases hw₀_mem with hz | hmap
    · exact (Set.disjoint_left.mp hW_disj_Z hw₀W hz).elim
    · obtain ⟨pair, hpair, h2⟩ := List.mem_map.mp hmap
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpair
      exact ⟨i, hi, h2 ▸ hw₀W⟩
  let i := Nat.find hex_w
  obtain ⟨hi, hyW⟩ := Nat.find_spec hex_w
  let y := L[i].2
  have hW_before : ∀ z ∈ (Covᶜ : Set V), z ∉ forcingPrefix Z L i := by
    rintro z hzW (hzZ | htake)
    · exact Set.disjoint_left.mp hW_disj_Z hzW hzZ
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp htake
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hpair
      exact Nat.find_min hex_w (by omega : j < i) ⟨by omega, hzW⟩
  have hzf_i := hL ⟨i, hi⟩
  have hsrc_Cov : L[i].1 ∈ Cov := by
    by_contra hnotC; exact hW_before L[i].1 hnotC hzf_i.1
  have hsrc_M₂ : L[i].1 ∈ M₂ := by
    simp only [Cov, majorTwoCover, Set.mem_iUnion, Set.mem_insert_iff] at hsrc_Cov
    obtain ⟨v, hvM₂, heq_v | ⟨u, huv, hs_br⟩⟩ := hsrc_Cov
    · exact heq_v ▸ hvM₂
    · exfalso
      have hB_eq := terminalBranch_eq_bridgeReachSet hT.connected huv
      have hs_in : L[i].1 ∈ T.bridgeReachSet (terminalPath hT.connected huv).penultimate v :=
        hB_eq ▸ hs_br
      have hy_not_in : y ∉ T.bridgeReachSet (terminalPath hT.connected huv).penultimate v :=
        fun hy_in ↦ hyW (hAllB_sub_Cov (Set.mem_iUnion₂.mpr
          ⟨v, hvM₂, Set.mem_iUnion₂.mpr ⟨u, huv, hB_eq.symm ▸ hy_in⟩⟩))
      have hy_eq_v : y = v :=
        (eq_of_mem_bridgeReachSet_of_notMem_of_adj hs_in hy_not_in hzf_i.2.2.1).2
      have hvC : v ∈ Cov := Set.mem_iUnion₂.mpr ⟨v, hvM₂, Set.mem_insert v _⟩
      rw [← hy_eq_v] at hvC
      exact hyW hvC
  let v := L[i].1
  obtain ⟨u_v, huv, hPv_disj⟩ := hex_empty_branch v hsrc_M₂
  let p_v := terminalPath hT.connected huv
  have hn_pv : ¬ p_v.Nil := Walk.not_nil_of_ne (terminalPath_ne huv)
  let pv := p_v.penultimate
  have hadj_vpv : T.Adj v pv := (p_v.adj_penultimate hn_pv).symm
  have hPv_eq := terminalBranch_eq_bridgeReachSet hT.connected huv
  have hpv_Cov : pv ∈ Cov := hAllB_sub_Cov (Set.mem_iUnion₂.mpr
    ⟨v, hsrc_M₂, Set.mem_iUnion₂.mpr ⟨u_v, huv, hPv_eq.symm ▸ T.self_mem_bridgeReachSet pv v⟩⟩)
  have hpv_ne_y : pv ≠ y := fun h ↦ by rw [h] at hpv_Cov; exact hyW hpv_Cov
  have hpv_black : pv ∈ forcingPrefix Z L i := by
    by_contra hpv_white
    exact hpv_ne_y (hzf_i.2.2.2 pv hadj_vpv hpv_white)
  have hex_j : ∃ j : ℕ, ∃ hj : j < L.length, j < i ∧ L[j].2 ∈ T.bridgeReachSet pv v := by
    rcases hpv_black with hpvZ | htake
    · exact (Set.disjoint_left.mp hPv_disj
        (hPv_eq.symm ▸ T.self_mem_bridgeReachSet pv v) hpvZ).elim
    · obtain ⟨pair, hpair, h2⟩ := List.mem_map.mp htake
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hpair
      have hin : L[j].2 ∈ T.bridgeReachSet pv v := by
        rw [h2]; exact T.self_mem_bridgeReachSet pv v
      exact ⟨j, by omega, by omega, hin⟩
  let j₀ := Nat.find hex_j
  obtain ⟨hj₀, hj₀_lt_i, hj₀_in⟩ := Nat.find_spec hex_j
  have hPv_before_j₀ : ∀ z ∈ T.bridgeReachSet pv v, z ∉ forcingPrefix Z L j₀ := by
    rintro z hzB (hzZ | htake)
    · exact Set.disjoint_left.mp hPv_disj (hPv_eq.symm ▸ hzB) hzZ
    · obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp htake
      obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.mp hpair
      exact Nat.find_min hex_j (by omega : k < j₀) ⟨by omega, by omega, hzB⟩
  have hzf_j₀ := hL ⟨j₀, hj₀⟩
  have hsrc_j₀_not : L[j₀].1 ∉ T.bridgeReachSet pv v :=
    fun hs ↦ hPv_before_j₀ L[j₀].1 hs hzf_j₀.1
  obtain ⟨htgt_eq_pv, hsrc_eq_v⟩ :=
    eq_of_mem_bridgeReachSet_of_notMem_of_adj hj₀_in hsrc_j₀_not hzf_j₀.2.2.1.symm
  have hy_white_j₀ : y ∉ forcingPrefix Z L j₀ := fun hy_j₀ ↦
    hzf_i.2.1 (forcingPrefix_mono Z L hj₀_lt_i.le hy_j₀)
  have hy_eq_pv : y = L[j₀].2 := hzf_j₀.2.2.2 y (hsrc_eq_v.symm ▸ hzf_i.2.2.1) hy_white_j₀
  exact hpv_ne_y (htgt_eq_pv.symm.trans hy_eq_pv.symm)

private lemma zeroForcingNumber_le_lowerBoundL_of_cover {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) (hnp : ¬ IsPathGraph T)
    (hcov : majorTwoCover hT.connected = Set.univ) :
    T.zeroForcingNumber ≤ lowerBoundL T := by
  obtain ⟨S, hScard, _, _, hScnt⟩ := isTree_exists_finset_card_eq_lowerBoundL_terminal hT hnp
  rw [← hScard, ← Set.ncard_coe_finset S]
  refine T.zeroForcingNumber_le_of_isZeroForcingSet ?_
  rw [isZeroForcingSet_iff]
  let M₂ : Set V := {v : V | IsMajorVertex T v ∧ 2 ≤ terminalDegree T v}
  have hcolored_branch : ∀ {u v : V} (huv : IsTerminalOf T u v), u ∈ (S : Set V) →
      {y : V | y ∈ (terminalPath hT.connected huv).support} ⊆ T.zeroForcingClosure (S : Set V) :=
    fun {u v} huv huS ↦
      subset_zeroForcingClosure_of_degTwo_path (terminalPath_spec hT.connected huv).1
        huv.degree_eq_one (terminalPath_spec hT.connected huv).2 huS
  have hM₂_in_cl : ∀ v ∈ M₂, v ∈ T.zeroForcingClosure (S : Set V) := fun v ⟨hvm, h2⟩ ↦ by
    have hvext : IsExteriorMajorVertex T v := isExteriorMajorVertex_iff.mpr ⟨hvm, by omega⟩
    have hpos : 0 < (@Finset.filter V (IsTerminalOf T · v) (Classical.decPred _) S).card := by
      rw [hScnt v hvext]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    let _ : DecidablePred (IsTerminalOf T · v) := Classical.decPred _
    obtain ⟨huS, huv⟩ := Finset.mem_filter.mp hu
    exact hcolored_branch huv huS (terminalPath hT.connected huv).end_mem_support
  have hall_other_in_S : ∀ {v u₀ u : V}, v ∈ M₂ → IsTerminalOf T u₀ v → IsTerminalOf T u v →
      u₀ ∉ (S : Set V) → u ≠ u₀ → u ∈ (S : Set V) := by
    intro v u₀ u ⟨hvm, h2⟩ hu₀ huv hu₀_not hne
    let _ : DecidableEq V := Classical.decEq V
    let _ : DecidablePred (IsTerminalOf T · v) := Classical.decPred _
    by_contra hu_not
    let T_v := Finset.univ.filter (IsTerminalOf T · v)
    have hT_v_card : T_v.card = terminalDegree T v := by
      rw [terminalDegree_def, show ({w : V | IsTerminalOf T w v} : Set V) =
        ((T_v : Finset V) : Set V) by ext; simp [T_v], Set.ncard_coe_finset]
    let filt_S := S.filter (IsTerminalOf T · v)
    have hsub_S : filt_S ⊆ T_v := fun w hw ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
    have hcard_sd := Finset.card_sdiff_add_card_eq_card hsub_S
    rw [hT_v_card, hScnt v (isExteriorMajorVertex_iff.mpr ⟨hvm, by omega⟩)] at hcard_sd
    have hle1 : (T_v \ filt_S).card ≤ 1 := by omega
    exact hne (Finset.card_le_one.mp hle1 u
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩,
        fun h ↦ hu_not (Finset.mem_filter.mp h).1⟩) u₀
      (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀⟩,
        fun h ↦ hu₀_not (Finset.mem_filter.mp h).1⟩))
  ext x; simp only [Set.mem_univ, iff_true]
  have hxC : x ∈ majorTwoCover hT.connected := hcov ▸ Set.mem_univ x
  simp only [majorTwoCover, Set.mem_iUnion, Set.mem_insert_iff] at hxC
  obtain ⟨v, hvM₂, rfl | ⟨u₀, hu₀, hxs, _⟩⟩ := hxC
  · exact hM₂_in_cl x hvM₂
  · by_cases hu₀S : u₀ ∈ (S : Set V)
    · exact hcolored_branch hu₀ hu₀S hxs
    · refine reverse_subset_zeroForcingClosure_of_degTwo_path
        (terminalPath_spec hT.connected hu₀).1 (terminalPath_spec hT.connected hu₀).2
        (hM₂_in_cl v hvM₂) (fun w hvw hw_ne_pen ↦ ?_) hxs
      have hwC : w ∈ majorTwoCover hT.connected := hcov ▸ Set.mem_univ w
      simp only [majorTwoCover, Set.mem_iUnion, Set.mem_insert_iff] at hwC
      obtain ⟨v', hv'M₂, rfl | ⟨u', hu', hws, hwv'⟩⟩ := hwC
      · exact hM₂_in_cl w hv'M₂
      · have hB'_eq := terminalBranch_eq_bridgeReachSet hT.connected hu'
        have hw_in : w ∈ T.bridgeReachSet (terminalPath hT.connected hu').penultimate v' :=
          hB'_eq ▸ ⟨hws, hwv'⟩
        have hv_not_in : v ∉ T.bridgeReachSet (terminalPath hT.connected hu').penultimate v' := by
          rw [← hB'_eq]; rintro ⟨hvs, hvv'⟩
          obtain ⟨_, hdeg'⟩ := terminalPath_spec hT.connected hu'
          by_cases hvu' : v = u'
          · subst hvu'; have := hu'.degree_eq_one; have := hvM₂.1.three_le_degree; omega
          · have := hdeg' v hvs hvu' hvv'; have := hvM₂.1.three_le_degree; omega
        obtain ⟨hw_eq_pen', hv_eq_v'⟩ :=
          eq_of_mem_bridgeReachSet_of_notMem_of_adj hw_in hv_not_in hvw.symm
        subst hv_eq_v'
        have hu'_ne_u₀ : u' ≠ u₀ := fun h ↦ by subst h; exact hw_ne_pen hw_eq_pen'
        have hu'S : u' ∈ (S : Set V) := hall_other_in_S hvM₂ hu₀ hu' hu₀S hu'_ne_u₀
        exact hcolored_branch hu' hu'S hws

/-- For every finite tree `T` that is not a path graph (`¬ IsPathGraph T`),
`T.metricDim = T.zeroForcingNumber` holds if and only if `T` has no interior degree-2 vertex and
every major vertex has terminal degree at least `2`. -/
theorem isTree_metricDim_eq_zeroForcingNumber_iff_of_not_isPathGraph {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) (hnp : ¬ IsPathGraph T) :
    T.metricDim = T.zeroForcingNumber ↔
      (∀ x, ¬ IsInteriorDegTwoVertex T x) ∧
        (∀ v, IsMajorVertex T v → 2 ≤ terminalDegree T v) := by
  have : Nontrivial V := by
    by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
    exact hnp ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hT.isAcyclic).mpr
      ⟨hT.connected, fun v ↦ by
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_le_univ _).trans (by
          have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hnot; omega)⟩)
  rw [isTree_metricDim_eq_lowerBoundL hT, ← majorTwoCover_eq_univ_iff hT hnp]
  exact ⟨majorTwoCover_eq_univ_of_lowerBoundL_eq hT hnp, fun hcov ↦
    le_antisymm (lowerBoundL_le_zeroForcingNumber hT.connected)
      (zeroForcingNumber_le_lowerBoundL_of_cover hT hnp hcov)⟩

/-- Full characterization of `T.metricDim = T.zeroForcingNumber` across all nontrivial finite
trees `T`: equality holds if and only if `T` is a path graph or `T` has no interior degree-2
vertex and every major vertex has terminal degree at least `2`. -/
theorem isTree_metricDim_eq_zeroForcingNumber_iff [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    T.metricDim = T.zeroForcingNumber ↔
      IsPathGraph T ∨
        ((∀ x, ¬ IsInteriorDegTwoVertex T x) ∧
          (∀ v, IsMajorVertex T v → 2 ≤ terminalDegree T v)) := by
  by_cases hP : IsPathGraph T
  · simp only [hP, true_or, iff_true]
    rw [isTree_metricDim_eq_lowerBoundL hT, lowerBoundL_of_isPathGraph hP]
    obtain ⟨n, hn, ⟨e⟩⟩ := isPathGraph_iff.mp hP
    rw [e.zeroForcingNumber_eq, zeroForcingNumber_pathGraph hn]
  · simp only [hP, false_or]
    exact isTree_metricDim_eq_zeroForcingNumber_iff_of_not_isPathGraph hT hP

/-- On the 3-vertex path `pathGraph 3`, `(pathGraph 3).IsTree` holds and
`(pathGraph 3).metricDim = (pathGraph 3).zeroForcingNumber` (`= 1`), yet vertex `(1 : Fin 3)` is
an interior degree-2 vertex of `pathGraph 3`. -/
theorem pathGraph_three_counterexample_treecomp :
    (pathGraph 3).IsTree ∧
      (pathGraph 3).metricDim = (pathGraph 3).zeroForcingNumber ∧
      IsInteriorDegTwoVertex (pathGraph 3) (1 : Fin 3) := by
  have htree : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  have hpath : IsPathGraph (pathGraph 3) := isPathGraph_iff.mpr ⟨3, by decide, ⟨Iso.refl⟩⟩
  have hdim : (pathGraph 3).metricDim = 1 := by
    rw [isTree_metricDim_eq_lowerBoundL htree, lowerBoundL_of_isPathGraph hpath]
  have hzf : (pathGraph 3).zeroForcingNumber = 1 := zeroForcingNumber_pathGraph (by decide)
  have hdeg1 : (pathGraph 3).degree (1 : Fin 3) = 2 := by
    rw [← card_neighborFinset_eq_degree]
    have heq : (pathGraph 3).neighborFinset (1 : Fin 3) = {(0 : Fin 3), (2 : Fin 3)} := by
      ext w; rw [mem_neighborFinset, pathGraph_adj]
      fin_cases w <;> simp
    rw [heq]; decide
  refine ⟨htree, hdim.trans hzf.symm, isInteriorDegTwoVertex_iff.mpr ⟨hdeg1, ?_⟩⟩
  intro hext
  obtain ⟨_, u, v, huv, -⟩ := isExteriorDegTwoVertex_iff.mp hext
  have hle2 : (pathGraph 3).degree v ≤ 2 := degree_pathGraph_le_two 3 v
  have hv3 : 3 ≤ (pathGraph 3).degree v := huv.isMajorVertex.three_le_degree
  omega

end TreeComparison

end Papers.arxiv_2111_07845

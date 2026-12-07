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

public import Papers.arxiv_2102_13193.ClosestPoint

import Mathlib.Tactic.Ring

/-!
# Minimum Spanning Tree Cycle Intersection: Complete-Graph Counts and Transitless Trees

Exact internal, external, and transit tree-cycle intersection counts, the closed-form cycle
intersection number formula on complete graphs `(⊤ : SimpleGraph V)`, transitless tree-cycles,
and the explicit minimal-intersection spanning tree construction from Manuel Dubinsky, César
Massri, and Gabriel Taubin, *Minimum Spanning Tree Cycle Intersection Problem*
(`arXiv:2102.13193v2`, Sections 3.2 and 3.3).

## Main declarations

* `Papers.«arxiv-2102.13193».two_mul_card_internalTreeCycles_top`,
  `Papers.«arxiv-2102.13193».card_internalTreeCycles_top`,
  `Papers.«arxiv-2102.13193».card_externalTreeCycles_top`,
  `Papers.«arxiv-2102.13193».two_mul_card_transitTreeCycles_top_eq_sum_ne`,
  `Papers.«arxiv-2102.13193».two_mul_card_transitTreeCycles_top`,
  `Papers.«arxiv-2102.13193».card_transitTreeCycles_top`,
  `Papers.«arxiv-2102.13193».two_mul_cycleIntersectionNumber_top`,
  `Papers.«arxiv-2102.13193».cycleIntersectionNumber_top`
* `Papers.«arxiv-2102.13193».IsTransitless`, `Papers.«arxiv-2102.13193».isTransitless_def`,
  `Papers.«arxiv-2102.13193».isTransitless_iff_eq_empty`,
  `Papers.«arxiv-2102.13193».cycleIntersectionNumber_top_le_of_isTransitless`
* `Papers.«arxiv-2102.13193».transitlessSpanningTree`,
  `Papers.«arxiv-2102.13193».transitlessSpanningTree_def`,
  `Papers.«arxiv-2102.13193».transitlessSpanningTree_adj`,
  `Papers.«arxiv-2102.13193».isTree_transitlessSpanningTree`,
  `Papers.«arxiv-2102.13193».mem_treeCycles_transitlessSpanningTree`,
  `Papers.«arxiv-2102.13193».card_cycleClosestPointSet_transitlessSpanningTree_of_ne`,
  `Papers.«arxiv-2102.13193».card_cycleClosestPointSet_transitlessSpanningTree_self`,
  `Papers.«arxiv-2102.13193».isTransitless_transitlessSpanningTree`,
  `Papers.«arxiv-2102.13193».cycleIntersectionNumber_transitlessSpanningTree_le`,
  `Papers.«arxiv-2102.13193».exists_isTree_mem_treeCycles_isTransitless_top`

## Source correspondence

* Section 3.2 (`main.tex`, lines 438–530): `two_mul_card_internalTreeCycles_top`,
  `card_internalTreeCycles_top`, `card_externalTreeCycles_top`,
  `two_mul_card_transitTreeCycles_top_eq_sum_ne`, `two_mul_card_transitTreeCycles_top`,
  `card_transitTreeCycles_top`, `two_mul_cycleIntersectionNumber_top`,
  `cycleIntersectionNumber_top`.
* Section 3.3, Definition and Remark (`main.tex`, lines 545–558): `IsTransitless`,
  `isTransitless_def`, `isTransitless_iff_eq_empty`,
  `cycleIntersectionNumber_top_le_of_isTransitless`.
* Section 3.3, `\label{lemmatransitless}` (`main.tex`, lines 560–588): `transitlessSpanningTree`,
  `transitlessSpanningTree_def`, `transitlessSpanningTree_adj`, `isTree_transitlessSpanningTree`,
  `mem_treeCycles_transitlessSpanningTree`,
  `card_cycleClosestPointSet_transitlessSpanningTree_of_ne`,
  `card_cycleClosestPointSet_transitlessSpanningTree_self`,
  `isTransitless_transitlessSpanningTree`, `cycleIntersectionNumber_transitlessSpanningTree_le`,
  `exists_isTree_mem_treeCycles_isTransitless_top`.

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2102_13193

open SimpleGraph

/-! ### 1. Exact Tree-Cycle Intersection Counts on Complete Graphs -/

section ExactCountsTop
variable {V : Type*}

private lemma card_filter_mk_mem_eq_two_mul [Fintype V] [DecidableEq V] {E : Finset (Sym2 V)}
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ E).card = 2 * E.card := by
  have hsum : (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ E).card =
      ∑ e ∈ E, (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = e).card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : s(p.1, p.2) ∈ E
    · rw [Finset.sum_eq_single s(p.1, p.2) (fun e _ hne ↦ by simp [hne.symm])
        (fun hnot ↦ (hnot hp).elim)]; simp [hp]
    · rw [Finset.sum_eq_zero fun e he ↦ by
        have hne : s(p.1, p.2) ≠ e := fun hEq ↦ hp (hEq ▸ he); simp [hne]]; simp [hp]
  have htwo : ∀ e ∈ E, (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = e).card = 2 := by
    intro e he; have hdiag := hnd e he
    induction e using Sym2.ind with | _ a b =>
      have hab : a ≠ b := by simpa using hdiag
      have hflt : (Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) = s(a, b)) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
          Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rw [hflt, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]
  rw [hsum, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma two_mul_card_eq_card_ordered_coTree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {S : Finset (SimpleCycle (⊤ : SimpleGraph V))} (hS : S ⊆ treeCycles (⊤ : SimpleGraph V) T)
    [DecidablePred fun p : V × V ↦
      ∃ hadj : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2, treeCycleOfAdj le_top hT hadj ∈ S] :
    2 * S.card = (Finset.univ.filter fun p : V × V ↦
      ∃ hadj : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2,
        treeCycleOfAdj le_top hT hadj ∈ S).card := by
  classical
  have hsum : (Finset.univ.filter fun p : V × V ↦
      ∃ hadj : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2,
        treeCycleOfAdj le_top hT hadj ∈ S).card =
      ∑ c' ∈ S, (Finset.univ.filter fun p : V × V ↦
        ∃ hadj : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2,
          treeCycleOfAdj le_top hT hadj = c').card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : ∃ hadj : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2,
        treeCycleOfAdj le_top hT hadj ∈ S
    · obtain ⟨hadj, hmem⟩ := hp
      rw [Finset.sum_eq_single (treeCycleOfAdj le_top hT hadj)
        (fun c' _ hne ↦ by split_ifs with h; exacts [(hne h.choose_spec.symm).elim, rfl])
        (fun hnot ↦ (hnot hmem).elim)]
      split_ifs with h1 h2
      exacts [rfl, (h2 ⟨hadj, rfl⟩).elim, (h1 ⟨hadj, hmem⟩).elim, (h1 ⟨hadj, hmem⟩).elim]
    · rw [Finset.sum_eq_zero fun c' hc' ↦ by
        split_ifs with h
        exacts [(hp ⟨h.choose, h.choose_spec.symm ▸ hc'⟩).elim, rfl]]
      split_ifs; rfl
  have htwo : ∀ c' ∈ S, (Finset.univ.filter fun p : V × V ↦
      ∃ hadj : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2,
        treeCycleOfAdj le_top hT hadj = c').card = 2 := by
    intro c' hc'
    obtain ⟨e, he, rfl⟩ := (mem_treeCycles_iff_exists_treeCycleOfEdge le_top hT).mp (hS hc')
    induction e using Sym2.ind with | _ a b =>
      have hadj : ((⊤ : SimpleGraph V).coTree T).Adj a b :=
        ((⊤ : SimpleGraph V).coTree T).mem_edgeSet.mp he
      have hab : a ≠ b := hadj.ne
      have hflt : (Finset.univ.filter fun p : V × V ↦
          ∃ hadj' : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2,
            treeCycleOfAdj le_top hT hadj' = treeCycleOfEdge le_top hT he) =
          {(a, b), (b, a)} := by
        ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨hadj', hEq⟩ ↦ ?_, ?_⟩
        · have hxy : s(x, y) ∈ ((⊤ : SimpleGraph V).coTree T).edgeSet :=
            ((⊤ : SimpleGraph V).coTree T).mem_edgeSet.mpr hadj'
          rw [← treeCycleOfEdge_mk le_top hT hxy, treeCycleOfEdge_inj] at hEq
          exact Sym2.eq_iff.mp hEq
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          exacts [⟨hadj, (treeCycleOfEdge_mk le_top hT he).symm⟩,
            ⟨hadj.symm, (treeCycleOfAdj_symm le_top hT hadj).trans
              (treeCycleOfEdge_mk le_top hT he).symm⟩]
      rw [hflt, Finset.card_pair (by intro h; exact hab (Prod.mk.inj h).1)]
  rw [hsum, Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma mem_edges_uniquePath_of_mem_support_of_adj {T : SimpleGraph V} (hT : T.IsTree)
    {a b v w : V} (hv : v ∈ (hT.uniquePath a b).support)
    (hw : w ∈ (hT.uniquePath a b).support) (hadj : T.Adj v w) :
    s(v, w) ∈ (hT.uniquePath a b).edges := by
  have happ := hT.uniquePath_append_of_mem_support hv
  rw [← happ, Walk.mem_support_append_iff] at hw
  rcases hw with hw₁ | hw₂
  · have hp : Walk.cons hadj.symm Walk.nil = hT.uniquePath w v :=
      hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hadj.symm)
    rw [← happ, Walk.edges_append, List.mem_append, ← hT.uniquePath_append_of_mem_support hw₁,
      Walk.edges_append, List.mem_append, ← hp, Walk.edges_cons, List.mem_cons]
    exact .inl (.inr (.inl Sym2.eq_swap))
  · have hp : Walk.cons hadj Walk.nil = hT.uniquePath v w :=
      hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hadj)
    rw [← happ, Walk.edges_append, List.mem_append, ← hT.uniquePath_append_of_mem_support hw₂,
      Walk.edges_append, List.mem_append, ← hp, Walk.edges_cons, List.mem_cons]
    exact .inr (.inl (.inl rfl))

private lemma mem_edges_of_mem_cycleVerts_of_adj [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    {c : SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T)
    {v w : V} (hv : v ∈ cycleVerts c) (hw : w ∈ cycleVerts c) (hadj : T.Adj v w) :
    s(v, w) ∈ c.edges := by
  obtain ⟨e₀, he₀, rfl⟩ := (mem_treeCycles_iff_exists_treeCycleOfEdge le_top hT).mp hc
  rw [mem_cycleVerts_treeCycleOfEdge_iff] at hv hw
  exact (mem_edges_treeCycleOfEdge_iff le_top hT he₀).mpr
    (.inr (mem_edges_uniquePath_of_mem_support_of_adj hT hv hw hadj))

private lemma eq_mk_of_mem_edges_treeCycleOfAdj_notMem {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {v w : V} (hadj : (G.coTree T).Adj v w)
    {e : Sym2 V} (he : e ∈ (treeCycleOfAdj hTG hT hadj).edges) (heT : e ∉ T.edgeSet) :
    e = s(v, w) :=
  ((mem_edges_treeCycleOfAdj_iff hTG hT hadj).mp he).resolve_right
    fun hp ↦ heT ((hT.uniquePath v w).edges_subset_edgeSet hp)

section CountsAPI
variable [Fintype V]

/-- Exact doubling formula for the number of internal intersecting tree-cycles on
`(⊤ : SimpleGraph V)`: `2 * |\cap^i_{T, c}| = (|c| - 3) * |c|`. -/
theorem two_mul_card_internalTreeCycles_top {T : SimpleGraph V} (hT : T.IsTree)
    {c : SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T) :
    2 * (internalTreeCycles (⊤ : SimpleGraph V) T c).card = (c.length - 3) * c.length := by
  classical
  have hc_ncard := mem_treeCycles_iff.mp hc
  have hsub : internalTreeCycles (⊤ : SimpleGraph V) T c ⊆ treeCycles (⊤ : SimpleGraph V) T :=
    fun _ hx ↦ (mem_cycleIntersectingSet_iff.mp (mem_internalTreeCycles_iff.mp hx).1).1
  rw [two_mul_card_eq_card_ordered_coTree hT hsub]
  let E_ord : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ s(p.1, p.2) ∈ c.edges
  have hflt : (Finset.univ.filter fun p : V × V ↦
      ∃ hadj : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2,
        treeCycleOfAdj le_top hT hadj ∈ internalTreeCycles (⊤ : SimpleGraph V) T c) =
      (cycleVerts c).offDiag \ E_ord := by
    ext ⟨v, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_offDiag, E_ord]
    refine ⟨fun ⟨hadj, hint⟩ ↦ ?_, fun ⟨⟨hv, hw, hvw⟩, hnmem⟩ ↦ ?_⟩
    · obtain ⟨hinter, e, he_c, he_nT, hall⟩ := mem_internalTreeCycles_iff.mp hint
      have he_eq := eq_mk_of_mem_edges_treeCycleOfAdj_notMem le_top hT hadj he_c he_nT
      subst he_eq
      have hne_c : treeCycleOfAdj le_top hT hadj ≠ c :=
        (cycleIntersectsIndicator_eq_one_iff.mp (mem_cycleIntersectingSet_iff.mp hinter).2).2.symm
      exact ⟨⟨hall v (Sym2.mem_mk_left v w), hall w (Sym2.mem_mk_right v w), hadj.ne⟩,
        mt (treeCycleOfAdj_eq_iff_mem_edges le_top hT hc_ncard hadj).mpr hne_c⟩
    · have hnT : ¬ T.Adj v w :=
        fun hadjT ↦ hnmem (mem_edges_of_mem_cycleVerts_of_adj hT hc hv hw hadjT)
      have hadj : ((⊤ : SimpleGraph V).coTree T).Adj v w := (coTree_adj _ _ _ _).mpr ⟨hvw, hnT⟩
      have hne_c : treeCycleOfAdj le_top hT hadj ≠ c :=
        mt (treeCycleOfAdj_eq_iff_mem_edges le_top hT hc_ncard hadj).mp hnmem
      have hind := cycleIntersectsIndicator_treeCycleOfAdj_of_internal
        le_top hT hc_ncard hadj hv hw hne_c
      refine ⟨hadj, mem_internalTreeCycles_iff.mpr ⟨mem_cycleIntersectingSet_iff.mpr
        ⟨treeCycleOfAdj_mem_treeCycles le_top hT hadj, hind⟩, s(v, w),
        (mem_edges_treeCycleOfAdj_iff le_top hT hadj).mpr (.inl rfl),
        mt T.mem_edgeSet.mp hnT, fun x hx ↦ ?_⟩⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  have hE_sub : E_ord ⊆ (cycleVerts c).offDiag := fun ⟨v, w⟩ hp ↦ by
    have hm : s(v, w) ∈ c.edges := (Finset.mem_filter.mp hp).2
    have hnd := c.not_isDiag_of_mem_edges hm
    exact Finset.mem_offDiag.mpr ⟨mem_cycleVerts_iff.mpr ⟨_, hm, Sym2.mem_mk_left v w⟩,
      mem_cycleVerts_iff.mpr ⟨_, hm, Sym2.mem_mk_right v w⟩, by simpa using hnd⟩
  have hE_card : E_ord.card = 2 * c.length := by
    rw [SimpleCycle.length_def]
    exact card_filter_mk_mem_eq_two_mul fun e he ↦ c.not_isDiag_of_mem_edges he
  have hk3 : 3 ≤ c.length := c.three_le_length
  rw [hflt, Finset.card_sdiff_of_subset hE_sub, Finset.offDiag_card,
    card_cycleVerts_eq_length, hE_card]
  obtain ⟨m, hm⟩ : ∃ m, c.length = m + 3 := ⟨c.length - 3, by omega⟩
  have h1 : (m + 3) * (m + 3) = m * (m + 3) + 3 * (m + 3) := by ring
  rw [hm, Nat.add_sub_cancel, h1]; omega

/-- Exact count of internal intersecting tree-cycles on `(⊤ : SimpleGraph V)`:
`|\cap^i_{T, c}| = (|c| - 3) * |c| / 2`. -/
theorem card_internalTreeCycles_top {T : SimpleGraph V} (hT : T.IsTree)
    {c : SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T) :
    (internalTreeCycles (⊤ : SimpleGraph V) T c).card = (c.length - 3) * c.length / 2 := by
  have h := two_mul_card_internalTreeCycles_top hT hc; omega

/-- Exact count of external intersecting tree-cycles on `(⊤ : SimpleGraph V)`:
`|\cap^e_{T, c}| = (|V| - |c|) * (|c| - 1)`. -/
theorem card_externalTreeCycles_top {T : SimpleGraph V} (hT : T.IsTree)
    {c : SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T) :
    (externalTreeCycles (⊤ : SimpleGraph V) T c).card =
      (Fintype.card V - c.length) * (c.length - 1) := by
  classical
  have hc_ncard := mem_treeCycles_iff.mp hc
  have hsub : externalTreeCycles (⊤ : SimpleGraph V) T c ⊆ treeCycles (⊤ : SimpleGraph V) T :=
    fun _ hx ↦ (mem_cycleIntersectingSet_iff.mp (mem_externalTreeCycles_iff.mp hx).1).1
  have h2 := two_mul_card_eq_card_ordered_coTree hT hsub
  let A : Finset (V × V) := ((Finset.univ \ cycleVerts c) ×ˢ cycleVerts c).filter
    fun p ↦ p.2 ≠ cycleClosestPoint le_top hT hc_ncard p.1
  let B : Finset (V × V) := (cycleVerts c ×ˢ (Finset.univ \ cycleVerts c)).filter
    fun p ↦ p.1 ≠ cycleClosestPoint le_top hT hc_ncard p.2
  have hnT_ext : ∀ {v w : V}, v ∉ cycleVerts c → w ∈ cycleVerts c →
      w ≠ cycleClosestPoint le_top hT hc_ncard v → ¬ T.Adj v w := by
    intro v w hv hw hne hadjT
    have hd := dist_eq_add_dist_cycleClosestPoint le_top hT hc_ncard v hw
    have hd1 : T.dist v w = 1 := dist_eq_one_iff_adj.mpr hadjT
    have hp1 : 0 < T.dist v (cycleClosestPoint le_top hT hc_ncard v) :=
      hT.connected.pos_dist_of_ne fun hEq ↦
        hv (hEq ▸ cycleClosestPoint_mem_cycleVerts le_top hT hc_ncard v)
    have hp2 : 0 < T.dist (cycleClosestPoint le_top hT hc_ncard v) w :=
      hT.connected.pos_dist_of_ne hne.symm
    omega
  have hflt : (Finset.univ.filter fun p : V × V ↦
      ∃ hadj : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2,
        treeCycleOfAdj le_top hT hadj ∈ externalTreeCycles (⊤ : SimpleGraph V) T c) =
      A ∪ B := by
    ext ⟨v, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_product, Finset.mem_sdiff, A, B]
    refine ⟨fun ⟨hadj, hext⟩ ↦ ?_, fun hAB ↦ ?_⟩
    · obtain ⟨hinter, e, he_c, he_nT, ⟨x, hx_e, hx_nc⟩, ⟨y, hy_e, hy_c⟩⟩ :=
        mem_externalTreeCycles_iff.mp hext
      have he_eq := eq_mk_of_mem_edges_treeCycleOfAdj_notMem le_top hT hadj he_c he_nT
      subst he_eq; have hind := (mem_cycleIntersectingSet_iff.mp hinter).2
      rcases Sym2.mem_iff.mp hx_e with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hy_e with rfl | rfl
      · exact (hx_nc hy_c).elim
      · exact .inl ⟨⟨hx_nc, hy_c⟩, (cycleIntersectsIndicator_treeCycleOfAdj_of_external
          le_top hT hc_ncard hadj hx_nc hy_c).mp hind⟩
      · rw [← treeCycleOfAdj_symm le_top hT hadj] at hind
        exact .inr ⟨⟨hy_c, hx_nc⟩, (cycleIntersectsIndicator_treeCycleOfAdj_of_external
          le_top hT hc_ncard hadj.symm hx_nc hy_c).mp hind⟩
      · exact (hx_nc hy_c).elim
    · rcases hAB with ⟨⟨hv, hw⟩, hne⟩ | ⟨⟨hv, hw⟩, hne⟩
      · have hnT := hnT_ext hv hw hne
        have hadj : ((⊤ : SimpleGraph V).coTree T).Adj v w :=
          (coTree_adj _ _ _ _).mpr ⟨fun hEq ↦ hv (hEq ▸ hw), hnT⟩
        have hind := (cycleIntersectsIndicator_treeCycleOfAdj_of_external
          le_top hT hc_ncard hadj hv hw).mpr hne
        exact ⟨hadj, mem_externalTreeCycles_iff.mpr ⟨mem_cycleIntersectingSet_iff.mpr
          ⟨treeCycleOfAdj_mem_treeCycles le_top hT hadj, hind⟩, s(v, w),
          (mem_edges_treeCycleOfAdj_iff le_top hT hadj).mpr (.inl rfl),
          mt T.mem_edgeSet.mp hnT, ⟨v, Sym2.mem_mk_left v w, hv⟩,
          ⟨w, Sym2.mem_mk_right v w, hw⟩⟩⟩
      · have hnT := hnT_ext hw hv hne
        have hadj_wv : ((⊤ : SimpleGraph V).coTree T).Adj w v :=
          (coTree_adj _ _ _ _).mpr ⟨fun hEq ↦ hw (hEq ▸ hv), hnT⟩
        have hind := (cycleIntersectsIndicator_treeCycleOfAdj_of_external
          le_top hT hc_ncard hadj_wv hw hv).mpr hne
        rw [← treeCycleOfAdj_symm le_top hT hadj_wv] at hind
        exact ⟨hadj_wv.symm, mem_externalTreeCycles_iff.mpr ⟨mem_cycleIntersectingSet_iff.mpr
          ⟨treeCycleOfAdj_mem_treeCycles le_top hT hadj_wv.symm, hind⟩, s(v, w),
          (mem_edges_treeCycleOfAdj_iff le_top hT hadj_wv.symm).mpr (.inl rfl),
          mt T.mem_edgeSet.mp hadj_wv.symm.2, ⟨w, Sym2.mem_mk_right v w, hw⟩,
          ⟨v, Sym2.mem_mk_left v w, hv⟩⟩⟩
  have hdj : Disjoint A B := Finset.disjoint_left.mpr fun ⟨v, _⟩ hA hB ↦
    (Finset.mem_sdiff.mp (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).1).2
      (Finset.mem_product.mp (Finset.mem_filter.mp hB).1).1
  have hBA : B.card = A.card := Finset.card_bij (fun p _ ↦ p.swap)
    (fun ⟨_, _⟩ hp ↦ by
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_injective h)
    (fun ⟨v, w⟩ hp ↦ by
      simp only [A, B, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨(w, v), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
  have hA_card : A.card = (Fintype.card V - c.length) * (c.length - 1) := by
    have hbi : A = (Finset.univ \ cycleVerts c).biUnion fun v ↦
        ((cycleVerts c).erase (cycleClosestPoint le_top hT hc_ncard v)).map
          ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨v, w⟩; simp only [A, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_map, Finset.mem_erase]
      exact ⟨fun ⟨⟨hv, hw⟩, hne⟩ ↦ ⟨v, hv, w, ⟨hne, hw⟩, rfl⟩,
        fun ⟨v', hv', w', ⟨hne, hw'⟩, heq⟩ ↦ by cases heq; exact ⟨⟨hv', hw'⟩, hne⟩⟩
    have hpw : ((Finset.univ \ cycleVerts c : Finset V) : Set V).PairwiseDisjoint fun v ↦
        ((cycleVerts c).erase (cycleClosestPoint le_top hT hc_ncard v)).map
          ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := fun v₁ _ v₂ _ hne ↦
      Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne <| by
        rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩; exact (Prod.mk.inj heq).1.symm
    rw [hbi, Finset.card_biUnion hpw]
    have hterm : ∀ v ∈ Finset.univ \ cycleVerts c,
        (((cycleVerts c).erase (cycleClosestPoint le_top hT hc_ncard v)).map
          ⟨fun w ↦ (v, w), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card = c.length - 1 := fun v _ ↦ by
      rw [Finset.card_map,
        Finset.card_erase_of_mem (cycleClosestPoint_mem_cycleVerts le_top hT hc_ncard v),
        card_cycleVerts_eq_length]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ (cycleVerts c)), Finset.card_univ,
      card_cycleVerts_eq_length]
  rw [hflt, Finset.card_union_of_disjoint hdj, hBA, hA_card] at h2; omega

/-- Exact doubling formula for the number of transit intersecting tree-cycles on
`(⊤ : SimpleGraph V)` summed over ordered pairs of distinct cycle vertices. -/
theorem two_mul_card_transitTreeCycles_top_eq_sum_ne [DecidableEq V] {T : SimpleGraph V}
    (hT : T.IsTree) {c : SimpleCycle (⊤ : SimpleGraph V)}
    (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T) :
    2 * (transitTreeCycles (⊤ : SimpleGraph V) T c).card =
      ∑ u ∈ cycleVerts c, ∑ w ∈ (cycleVerts c).erase u,
        (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card *
          (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) w).card := by
  classical
  let hc_ncard := mem_treeCycles_iff.mp hc
  have hsub : transitTreeCycles (⊤ : SimpleGraph V) T c ⊆ treeCycles (⊤ : SimpleGraph V) T :=
    fun _ hx ↦ (mem_cycleIntersectingSet_iff.mp (mem_transitTreeCycles_iff.mp hx).1).1
  rw [two_mul_card_eq_card_ordered_coTree hT hsub]
  let T_ord : Finset (V × V) :=
    ((Finset.univ \ cycleVerts c) ×ˢ (Finset.univ \ cycleVerts c)).filter
      fun p ↦ cycleClosestPoint le_top hT hc_ncard p.1 ≠
        cycleClosestPoint le_top hT hc_ncard p.2
  have hflt : (Finset.univ.filter fun p : V × V ↦
      ∃ hadj : ((⊤ : SimpleGraph V).coTree T).Adj p.1 p.2,
        treeCycleOfAdj le_top hT hadj ∈ transitTreeCycles (⊤ : SimpleGraph V) T c) = T_ord := by
    ext ⟨v, w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_sdiff, T_ord]
    refine ⟨fun ⟨hadj, htr⟩ ↦ ?_, fun ⟨⟨hv, hw⟩, hne_cp⟩ ↦ ?_⟩
    · obtain ⟨hinter, e, he_c, he_nT, hall⟩ := mem_transitTreeCycles_iff.mp htr
      have he_eq := eq_mk_of_mem_edges_treeCycleOfAdj_notMem le_top hT hadj he_c he_nT
      subst he_eq; have hind := (mem_cycleIntersectingSet_iff.mp hinter).2
      refine ⟨⟨hall v (Sym2.mem_mk_left v w), hall w (Sym2.mem_mk_right v w)⟩, fun heq ↦ ?_⟩
      rw [cycleIntersectsIndicator_treeCycleOfAdj_of_intraset le_top hT hc_ncard hadj heq] at hind
      exact absurd hind (by decide)
    · have hvw : v ≠ w := fun hEq ↦ hne_cp (hEq ▸ rfl)
      have hnT : ¬ T.Adj v w :=
        fun hadjT ↦ hne_cp (cycleClosestPoint_eq_of_adj le_top hT hc_ncard hv hw hadjT)
      have hadj : ((⊤ : SimpleGraph V).coTree T).Adj v w := (coTree_adj _ _ _ _).mpr ⟨hvw, hnT⟩
      have hind := cycleIntersectsIndicator_treeCycleOfAdj_of_interset
        le_top hT hc_ncard hadj hv hne_cp
      refine ⟨hadj, mem_transitTreeCycles_iff.mpr ⟨mem_cycleIntersectingSet_iff.mpr
        ⟨treeCycleOfAdj_mem_treeCycles le_top hT hadj, hind⟩, s(v, w),
        (mem_edges_treeCycleOfAdj_iff le_top hT hadj).mpr (.inl rfl),
        mt T.mem_edgeSet.mp hnT, fun x hx ↦ ?_⟩⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  have hpart : T_ord = (cycleVerts c).biUnion fun u ↦
      ((cycleVerts c).erase u).biUnion fun w ↦
        (cycleClosestPointSet le_top hT hc_ncard u) ×ˢ
          (cycleClosestPointSet le_top hT hc_ncard w) := by
    ext ⟨v, x⟩
    simp only [T_ord, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_biUnion, Finset.mem_erase, mem_cycleClosestPointSet_iff]
    refine ⟨fun ⟨⟨hv, hx⟩, hne⟩ ↦ ⟨cycleClosestPoint le_top hT hc_ncard v,
        cycleClosestPoint_mem_cycleVerts le_top hT hc_ncard v,
        cycleClosestPoint le_top hT hc_ncard x,
        ⟨hne.symm, cycleClosestPoint_mem_cycleVerts le_top hT hc_ncard x⟩,
        ⟨hv, rfl⟩, ⟨hx, rfl⟩⟩,
      fun ⟨u, _, w, ⟨hwu, _⟩, ⟨hv, hv_eq⟩, ⟨hx, hx_eq⟩⟩ ↦
        ⟨⟨hv, hx⟩, fun heq ↦ hwu (hx_eq.symm.trans (heq.symm.trans hv_eq))⟩⟩
  have hpw_outer : (cycleVerts c : Set V).PairwiseDisjoint fun u ↦
      ((cycleVerts c).erase u).biUnion fun w ↦
        (cycleClosestPointSet le_top hT hc_ncard u) ×ˢ
          (cycleClosestPointSet le_top hT hc_ncard w) := fun u₁ _ u₂ _ hne ↦
    Finset.disjoint_left.mpr fun ⟨v, _⟩ h1 h2 ↦ by
      obtain ⟨_, _, hv1⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨_, _, hv2⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (disjoint_cycleClosestPointSet_of_ne le_top hT hc_ncard hne)
        (Finset.mem_product.mp hv1).1 (Finset.mem_product.mp hv2).1
  have hpw_inner : ∀ u : V, ((cycleVerts c).erase u : Set V).PairwiseDisjoint fun w ↦
      (cycleClosestPointSet le_top hT hc_ncard u) ×ˢ
        (cycleClosestPointSet le_top hT hc_ncard w) := fun u w₁ _ w₂ _ hne ↦
    Finset.disjoint_left.mpr fun ⟨_, x⟩ h1 h2 ↦
      Finset.disjoint_left.mp (disjoint_cycleClosestPointSet_of_ne le_top hT hc_ncard hne)
        (Finset.mem_product.mp h1).2 (Finset.mem_product.mp h2).2
  rw [hflt, hpart, Finset.card_biUnion hpw_outer]
  refine Finset.sum_congr rfl fun u _ ↦ (Finset.card_biUnion (hpw_inner u)).trans <|
    Finset.sum_congr rfl fun w _ ↦ Finset.card_product _ _

/-- Exact doubling formula for the number of transit intersecting tree-cycles on
`(⊤ : SimpleGraph V)` in terms of closest-point-set cardinalities. -/
theorem two_mul_card_transitTreeCycles_top {T : SimpleGraph V} (hT : T.IsTree)
    {c : SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T) :
    2 * (transitTreeCycles (⊤ : SimpleGraph V) T c).card =
      ∑ u ∈ cycleVerts c,
        (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card *
          (Fintype.card V - c.length -
            (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card) := by
  classical
  rw [two_mul_card_transitTreeCycles_top_eq_sum_ne hT hc]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [← Finset.mul_sum]
  have hsum := sum_card_cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc)
  have her := Finset.add_sum_erase (cycleVerts c)
    (fun w ↦ (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) w).card) hu
  congr 1; omega

/-- Exact count of transit intersecting tree-cycles on `(⊤ : SimpleGraph V)`. -/
theorem card_transitTreeCycles_top {T : SimpleGraph V} (hT : T.IsTree)
    {c : SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T) :
    (transitTreeCycles (⊤ : SimpleGraph V) T c).card =
      (∑ u ∈ cycleVerts c,
        (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card *
          (Fintype.card V - c.length -
            (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card)) / 2 := by
  have h := two_mul_card_transitTreeCycles_top hT hc; omega

/-- Division-free doubling formula for the cycle intersection number on `(⊤ : SimpleGraph V)`. -/
theorem two_mul_cycleIntersectionNumber_top {T : SimpleGraph V} (hT : T.IsTree)
    {c : SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T) :
    2 * cycleIntersectionNumber (⊤ : SimpleGraph V) T c =
      (c.length - 3) * c.length + 2 * ((Fintype.card V - c.length) * (c.length - 1)) +
        ∑ u ∈ cycleVerts c,
          (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card *
            (Fintype.card V - c.length -
              (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card) := by
  rw [cycleIntersectionNumber_eq_card_add_card_add_card, mul_add, mul_add,
    two_mul_card_internalTreeCycles_top hT hc, card_externalTreeCycles_top hT hc,
    two_mul_card_transitTreeCycles_top hT hc]

/-- Closed-form cycle intersection number formula on `(⊤ : SimpleGraph V)` decomposing into
internal, external, and transit contributions. -/
theorem cycleIntersectionNumber_top {T : SimpleGraph V} (hT : T.IsTree)
    {c : SimpleCycle (⊤ : SimpleGraph V)} (hc : c ∈ treeCycles (⊤ : SimpleGraph V) T) :
    cycleIntersectionNumber (⊤ : SimpleGraph V) T c =
      (c.length - 3) * c.length / 2 + (Fintype.card V - c.length) * (c.length - 1) +
        (∑ u ∈ cycleVerts c,
          (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card *
            (Fintype.card V - c.length -
              (cycleClosestPointSet le_top hT (mem_treeCycles_iff.mp hc) u).card)) / 2 := by
  rw [cycleIntersectionNumber_eq_card_add_card_add_card, card_internalTreeCycles_top hT hc,
    card_externalTreeCycles_top hT hc, card_transitTreeCycles_top hT hc]

end CountsAPI
end ExactCountsTop

/-! ### 2. Transitless Tree-Cycles and Minimal Spanning Tree Construction -/

section Transitless
variable {V : Type*}

/-- Predicate asserting that a simple cycle `c` has zero transit tree-cycles relative to `T` in
`G`, i.e. `|\cap^t_{T, c}| = 0`. -/
def IsTransitless (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G) : Prop :=
  (transitTreeCycles G T c).card = 0

/-- Definitional unfolding of `IsTransitless`. -/
theorem isTransitless_def (G T : SimpleGraph V) [Fintype V] (c : SimpleCycle G) :
    IsTransitless G T c = ((transitTreeCycles G T c).card = 0) := rfl

@[simp, grind =]
theorem isTransitless_iff_eq_empty {G T : SimpleGraph V} [Fintype V] {c : SimpleCycle G} :
    IsTransitless G T c ↔ transitTreeCycles G T c = ∅ := by
  rw [isTransitless_def, Finset.card_eq_zero]

/-- On `(⊤ : SimpleGraph V)`, any spanning tree `T₁` for which `c` is a transitless tree-cycle
minimizes `cycleIntersectionNumber · c` among all spanning trees `T₂` admitting `c` as a
tree-cycle. -/
theorem cycleIntersectionNumber_top_le_of_isTransitless [Fintype V]
    {T₁ T₂ : SimpleGraph V} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    {c : SimpleCycle (⊤ : SimpleGraph V)} (hc₁ : c ∈ treeCycles (⊤ : SimpleGraph V) T₁)
    (hc₂ : c ∈ treeCycles (⊤ : SimpleGraph V) T₂)
    (ht : IsTransitless (⊤ : SimpleGraph V) T₁ c) :
    cycleIntersectionNumber (⊤ : SimpleGraph V) T₁ c ≤
      cycleIntersectionNumber (⊤ : SimpleGraph V) T₂ c := by
  rw [isTransitless_def] at ht
  rw [cycleIntersectionNumber_eq_card_add_card_add_card,
    cycleIntersectionNumber_eq_card_add_card_add_card,
    card_internalTreeCycles_top hT₁ hc₁, card_internalTreeCycles_top hT₂ hc₂,
    card_externalTreeCycles_top hT₁ hc₁, card_externalTreeCycles_top hT₂ hc₂, ht]; omega

/-- Spanning tree on `(⊤ : SimpleGraph V)` associated to a cycle `c`, an edge `e ∈ c.edges`, and
a vertex `v ∈ cycleVerts c`, formed by deleting `e` from `c.edges` and attaching every vertex
outside `cycleVerts c` directly to `v`. -/
noncomputable def transitlessSpanningTree [Fintype V]
    (c : SimpleCycle (⊤ : SimpleGraph V)) (e : Sym2 V) (v : V) : SimpleGraph V := by
  classical
  exact fromEdgeSet
    (((c.edges.erase e) ∪ (Finset.univ \ cycleVerts c).image (fun u ↦ s(v, u)) :
      Finset (Sym2 V)) : Set (Sym2 V))

/-- Definitional unfolding of `transitlessSpanningTree`. -/
theorem transitlessSpanningTree_def [Fintype V] [DecidableEq V]
    (c : SimpleCycle (⊤ : SimpleGraph V)) (e : Sym2 V) (v : V) :
    transitlessSpanningTree c e v =
      fromEdgeSet
        (((c.edges.erase e) ∪ (Finset.univ \ cycleVerts c).image (fun u ↦ s(v, u)) :
          Finset (Sym2 V)) : Set (Sym2 V)) := by
  dsimp only [transitlessSpanningTree]; convert rfl

/-- Adjacency characterization of `transitlessSpanningTree c e v`. -/
@[simp, grind =]
theorem transitlessSpanningTree_adj [Fintype V]
    (c : SimpleCycle (⊤ : SimpleGraph V)) (e : Sym2 V) (v x y : V) :
    (transitlessSpanningTree c e v).Adj x y ↔
      x ≠ y ∧ ((s(x, y) ∈ c.edges ∧ s(x, y) ≠ e) ∨
        (x = v ∧ y ∉ cycleVerts c) ∨ (y = v ∧ x ∉ cycleVerts c)) := by
  classical
  rw [transitlessSpanningTree_def, fromEdgeSet_adj, Finset.coe_union, Set.mem_union,
    Finset.mem_coe, Finset.mem_erase, Finset.mem_coe, Finset.mem_image]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨hne_e, hmem_c⟩ | ⟨u, hu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hxy⟩
    · exact ⟨hxy, .inl ⟨hmem_c, hne_e⟩⟩
    · exact ⟨hxy, .inr (.inl ⟨rfl, hu⟩)⟩
    · exact ⟨hxy, .inr (.inr ⟨rfl, hu⟩)⟩
  · rintro ⟨hxy, ⟨hmem_c, hne_e⟩ | ⟨rfl, hy⟩ | ⟨rfl, hx⟩⟩
    · exact ⟨.inl ⟨hne_e, hmem_c⟩, hxy⟩
    · exact ⟨.inr ⟨y, hy, .inl ⟨rfl, rfl⟩⟩, hxy⟩
    · exact ⟨.inr ⟨x, hx, .inr ⟨rfl, rfl⟩⟩, hxy⟩

section TransitlessSpanningTreeProps
variable [Fintype V] {c : SimpleCycle (⊤ : SimpleGraph V)} {e : Sym2 V} {v : V}

/-- For `e ∈ c.edges` and `v ∈ cycleVerts c`, `transitlessSpanningTree c e v` is a spanning
tree. -/
theorem isTree_transitlessSpanningTree (he : e ∈ c.edges) (hv : v ∈ cycleVerts c) :
    (transitlessSpanningTree c e v).IsTree := by
  classical
  let E₁ : Finset (Sym2 V) := c.edges.erase e
  let E₂ : Finset (Sym2 V) := (Finset.univ \ cycleVerts c).image fun u ↦ s(v, u)
  have hdj_diag : Disjoint ((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V)) Sym2.diagSet := by
    refine Set.disjoint_left.mpr fun f hf hdiag ↦ ?_
    rcases Finset.mem_union.mp hf with hf₁ | hf₂
    · exact c.not_isDiag_of_mem_edges (Finset.mem_of_mem_erase hf₁) hdiag
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hf₂
      exact (Finset.mem_sdiff.mp hu).2 ((Sym2.mk_isDiag_iff.mp hdiag) ▸ hv)
  have hedgeSet : (transitlessSpanningTree c e v).edgeSet =
      ((E₁ ∪ E₂ : Finset (Sym2 V)) : Set (Sym2 V)) := by
    rw [transitlessSpanningTree_def, edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj_diag]
  have hdj12 : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hf₂
    exact (Finset.mem_sdiff.mp hu).2
      (mem_cycleVerts_iff.mpr ⟨s(v, u), Finset.mem_of_mem_erase hf₁, Sym2.mem_mk_right v u⟩)
  have hE₂_card : E₂.card = Fintype.card V - c.length := by
    have hinj : Function.Injective fun u : V ↦ s(v, u) := fun u₁ u₂ hEq ↦ by
      rcases Sym2.eq_iff.mp hEq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_sdiff_of_subset (Finset.subset_univ (cycleVerts c)), Finset.card_univ,
      card_cycleVerts_eq_length]
  have hcard : Nat.card (transitlessSpanningTree c e v).edgeSet + 1 = Nat.card V := by
    rw [hedgeSet, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdj12,
      Finset.card_erase_of_mem he, ← SimpleCycle.length_def, hE₂_card, Nat.card_eq_fintype_card]
    have hk3 := c.three_le_length; have hkn := c.length_le_card; omega
  refine isTree_iff_connected_and_card.mpr ⟨?_, hcard⟩
  have hreach_v : ∀ x : V, (transitlessSpanningTree c e v).Reachable v x := fun x ↦ by
    by_cases hx : x ∈ cycleVerts c
    · obtain ⟨u₀, w, hw, hcw⟩ := c.exists_ofWalk_eq
      let H : SimpleGraph V := fromEdgeSet (c.edges : Set (Sym2 V))
      have hinH : ∀ f ∈ w.edges, f ∈ H.edgeSet := fun f hf ↦ by
        have hfc : f ∈ c.edges := by rw [← hcw, SimpleCycle.mem_edges_ofWalk_iff]; exact hf
        rw [edgeSet_fromEdgeSet]; exact ⟨hfc, c.not_isDiag_of_mem_edges hfc⟩
      let wH : H.Walk u₀ u₀ := w.transfer H hinH
      have hwH : wH.IsCycle := hw.transfer hinH
      have he_w : e ∈ wH.edges := by
        rw [Walk.edges_transfer, ← SimpleCycle.mem_edges_ofWalk_iff w hw, hcw]; exact he
      have hnb : ¬ H.IsBridge e := fun hb ↦ hb.notMem_edges_of_isCycle hwH he_w
      have hv_supp : v ∈ wH.support := by
        rw [Walk.support_transfer, ← mem_cycleVerts_ofWalk_iff w hw, hcw]; exact hv
      have hx_supp : x ∈ wH.support := by
        rw [Walk.support_transfer, ← mem_cycleVerts_ofWalk_iff w hw, hcw]; exact hx
      have hreachH : H.Reachable v x :=
        ((wH.takeUntil v hv_supp).reverse.append (wH.takeUntil x hx_supp)).reachable
      have hle : H.deleteEdges {e} ≤ transitlessSpanningTree c e v := fun a b hab ↦ by
        rw [deleteEdges_adj, fromEdgeSet_adj, Set.mem_singleton_iff] at hab
        exact (transitlessSpanningTree_adj c e v a b).mpr ⟨hab.1.2, .inl ⟨hab.1.1, hab.2⟩⟩
      exact (hreachH.reachable_deleteEdges_of_not_isBridge hnb).mono hle
    · exact Adj.reachable ((transitlessSpanningTree_adj c e v v x).mpr
        ⟨fun hEq ↦ hx (hEq ▸ hv), .inr (.inl ⟨rfl, hx⟩)⟩)
  exact { preconnected := fun x y ↦ (hreach_v x).symm.trans (hreach_v y), nonempty := ⟨v⟩ }

/-- For `e ∈ c.edges` and any `v : V`, `c` is a fundamental tree-cycle of
`transitlessSpanningTree c e v` in `(⊤ : SimpleGraph V)`. -/
theorem mem_treeCycles_transitlessSpanningTree (he : e ∈ c.edges) (v : V) :
    c ∈ treeCycles (⊤ : SimpleGraph V) (transitlessSpanningTree c e v) := by
  rw [mem_treeCycles_iff]
  have hsdiff : (c.edges : Set (Sym2 V)) \ (transitlessSpanningTree c e v).edgeSet = {e} := by
    ext f; simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨hfc, hfnT⟩ ↦ ?_, ?_⟩
    · by_contra hfe; apply hfnT
      have hnd := c.not_isDiag_of_mem_edges hfc
      induction f using Sym2.ind with | _ a b =>
        exact (transitlessSpanningTree c e v).mem_edgeSet.mpr
          ((transitlessSpanningTree_adj c e v a b).mpr ⟨by simpa using hnd, .inl ⟨hfc, hfe⟩⟩)
    · rintro rfl; refine ⟨he, fun heT ↦ ?_⟩
      induction f using Sym2.ind with | _ a b =>
        have hadj := (transitlessSpanningTree c s(a, b) v).mem_edgeSet.mp heT
        rcases ((transitlessSpanningTree_adj c s(a, b) v a b).mp hadj).2 with
          ⟨_, hne⟩ | ⟨_, hb⟩ | ⟨_, ha⟩
        · exact hne rfl
        · exact hb (mem_cycleVerts_iff.mpr ⟨s(a, b), he, Sym2.mem_mk_right a b⟩)
        · exact ha (mem_cycleVerts_iff.mpr ⟨s(a, b), he, Sym2.mem_mk_left a b⟩)
  rw [hsdiff, Set.ncard_singleton]

private lemma cycleClosestPoint_transitlessSpanningTree_of_notMem
    (he : e ∈ c.edges) (hv : v ∈ cycleVerts c) {u : V} (hu : u ∉ cycleVerts c) :
    cycleClosestPoint le_top (isTree_transitlessSpanningTree he hv)
      (mem_treeCycles_iff.mp (mem_treeCycles_transitlessSpanningTree he v)) u = v := by
  let hT₀ := isTree_transitlessSpanningTree he hv
  let hc₀ := mem_treeCycles_iff.mp (mem_treeCycles_transitlessSpanningTree he v)
  refine (cycleClosestPoint_eq_iff le_top hT₀ hc₀).mpr ⟨hv, fun w hw ↦ ?_⟩
  rw [hT₀.uniquePath_length_eq_dist, hT₀.uniquePath_length_eq_dist]
  have hadj : (transitlessSpanningTree c e v).Adj u v :=
    (transitlessSpanningTree_adj c e v u v).mpr ⟨fun hEq ↦ hu (hEq ▸ hv), .inr (.inr ⟨rfl, hu⟩)⟩
  rw [dist_eq_one_iff_adj.mpr hadj]
  exact hT₀.connected.pos_dist_of_ne fun hEq ↦ hu (hEq ▸ hw)

/-- In `transitlessSpanningTree c e v`, every cycle vertex `u ∈ cycleVerts c` with `u ≠ v` has
an empty closest-point-set. -/
theorem card_cycleClosestPointSet_transitlessSpanningTree_of_ne
    (he : e ∈ c.edges) (hv : v ∈ cycleVerts c) {u : V} (hu_ne : u ≠ v) :
    (cycleClosestPointSet le_top (isTree_transitlessSpanningTree he hv)
      (mem_treeCycles_iff.mp (mem_treeCycles_transitlessSpanningTree he v)) u).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hx_nc, hx_eq⟩ := (mem_cycleClosestPointSet_iff le_top
    (isTree_transitlessSpanningTree he hv)
    (mem_treeCycles_iff.mp (mem_treeCycles_transitlessSpanningTree he v))).mp hx
  exact hu_ne (hx_eq.symm.trans (cycleClosestPoint_transitlessSpanningTree_of_notMem he hv hx_nc))

/-- In `transitlessSpanningTree c e v`, the hub `v ∈ cycleVerts c` has closest-point-set of
cardinality `|V| - |c|`. -/
theorem card_cycleClosestPointSet_transitlessSpanningTree_self
    (he : e ∈ c.edges) (hv : v ∈ cycleVerts c) :
    (cycleClosestPointSet le_top (isTree_transitlessSpanningTree he hv)
      (mem_treeCycles_iff.mp (mem_treeCycles_transitlessSpanningTree he v)) v).card =
      Fintype.card V - c.length := by
  let hT₀ := isTree_transitlessSpanningTree he hv
  let hc₀ := mem_treeCycles_iff.mp (mem_treeCycles_transitlessSpanningTree he v)
  have hsum := sum_card_cycleClosestPointSet le_top hT₀ hc₀
  rw [Finset.sum_eq_single v
    (fun u _ hne ↦ card_cycleClosestPointSet_transitlessSpanningTree_of_ne he hv hne)
    (fun hnot ↦ (hnot hv).elim)] at hsum
  exact hsum

/-- For `e ∈ c.edges` and `v ∈ cycleVerts c`, `c` is a transitless tree-cycle of
`transitlessSpanningTree c e v` in `(⊤ : SimpleGraph V)`. -/
theorem isTransitless_transitlessSpanningTree (he : e ∈ c.edges) (hv : v ∈ cycleVerts c) :
    IsTransitless (⊤ : SimpleGraph V) (transitlessSpanningTree c e v) c := by
  have h2 := two_mul_card_transitTreeCycles_top (isTree_transitlessSpanningTree he hv)
    (mem_treeCycles_transitlessSpanningTree he v)
  rw [Finset.sum_eq_zero fun u _ ↦ by
    by_cases huv : u = v
    · subst huv
      rw [card_cycleClosestPointSet_transitlessSpanningTree_self he hv,
        Nat.sub_self, mul_zero]
    · rw [card_cycleClosestPointSet_transitlessSpanningTree_of_ne he hv huv, zero_mul]] at h2
  rw [isTransitless_def]; omega

/-- `transitlessSpanningTree c e v` minimizes `cycleIntersectionNumber · c` on
`(⊤ : SimpleGraph V)` among all spanning trees `T'` admitting `c` as a fundamental tree-cycle. -/
theorem cycleIntersectionNumber_transitlessSpanningTree_le
    (he : e ∈ c.edges) (hv : v ∈ cycleVerts c) {T' : SimpleGraph V} (hT' : T'.IsTree)
    (hc' : c ∈ treeCycles (⊤ : SimpleGraph V) T') :
    cycleIntersectionNumber (⊤ : SimpleGraph V) (transitlessSpanningTree c e v) c ≤
      cycleIntersectionNumber (⊤ : SimpleGraph V) T' c :=
  cycleIntersectionNumber_top_le_of_isTransitless (isTree_transitlessSpanningTree he hv) hT'
    (mem_treeCycles_transitlessSpanningTree he v) hc'
    (isTransitless_transitlessSpanningTree he hv)

end TransitlessSpanningTreeProps

/-- Every simple cycle `c` of `(⊤ : SimpleGraph V)` is a transitless tree-cycle of some spanning
tree `T`, which minimizes `cycleIntersectionNumber · c` across all spanning trees containing `c`
in their fundamental tree-cycle sets. -/
theorem exists_isTree_mem_treeCycles_isTransitless_top [Fintype V]
    (c : SimpleCycle (⊤ : SimpleGraph V)) :
    ∃ T : SimpleGraph V, T.IsTree ∧ c ∈ treeCycles (⊤ : SimpleGraph V) T ∧
      IsTransitless (⊤ : SimpleGraph V) T c ∧
      ∀ T' : SimpleGraph V, T'.IsTree → c ∈ treeCycles (⊤ : SimpleGraph V) T' →
        cycleIntersectionNumber (⊤ : SimpleGraph V) T c ≤
          cycleIntersectionNumber (⊤ : SimpleGraph V) T' c := by
  obtain ⟨e, he⟩ : c.edges.Nonempty := Finset.card_pos.mp
    (by have := c.three_le_length; rw [SimpleCycle.length_def] at this; omega)
  obtain ⟨v, hv⟩ := cycleVerts_nonempty c
  exact ⟨transitlessSpanningTree c e v, isTree_transitlessSpanningTree he hv,
    mem_treeCycles_transitlessSpanningTree he v,
    isTransitless_transitlessSpanningTree he hv,
    fun _ hT' hc' ↦ cycleIntersectionNumber_transitlessSpanningTree_le he hv hT' hc'⟩

end Transitless

end Papers.arxiv_2102_13193

end

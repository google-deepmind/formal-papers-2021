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
public import PaperLib.Combinatorics.MatrixTree.ConeGraph
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Minimum Spanning Tree Cycle Intersection: General Star Formulas and Local Minimality

Formalization of Sections 4.2 and 4.3 of Dubinsky, Massri, and Taubin, *Minimum Spanning Tree
Cycle Intersection Problem* (`arXiv:2102.13193v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.13193».cycleIntersectionNumber_starGraph_treeCycleOfAdj`,
  `Papers.«arxiv-2102.13193».cycleIntersectionNumber_isStar_treeCycleOfAdj`,
  `Papers.«arxiv-2102.13193».two_mul_treeIntersectionNumber_starGraph`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_starGraph`,
  `Papers.«arxiv-2102.13193».two_mul_treeIntersectionNumber_starGraph_degreeVec_int`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_starGraph_degreeVec_real`,
  `Papers.«arxiv-2102.13193».treeIntersectionNumber_isStar_degreeVec_real`
* `Papers.«arxiv-2102.13193».edgeReplace`, `Papers.«arxiv-2102.13193».IsEdgeReplacement`,
  `Papers.«arxiv-2102.13193».spanningTreeGraph`,
  `Papers.«arxiv-2102.13193».adj_spanningTreeGraph_starGraph_iff`
* `Papers.«arxiv-2102.13193».isLocalMin_starGraph_spanningTreeGraph`,
  `Papers.«arxiv-2102.13193».isLocalMin_isStar_spanningTreeGraph`,
  `Papers.«arxiv-2102.13193».wheelFourGraph`,
  `Papers.«arxiv-2102.13193».wheelFourGraph_star_localMin_witness`

## Source correspondence

* Section 4.2 (`main.tex`, lines 758–790): cycle and tree intersection formulas for star
  spanning trees (`d(u) + d(w) - 4`, `‖d‖₂² - 6m - (n - 1)(n - 6)`).
* Section 4.3 (`main.tex`, lines 803–828): single-edge replacement and spanning-tree graph
  `SP_G`.
* Section 4.3 (`\label{teo:local}`, `main.tex`, lines 858–997): local minimality of star
  spanning trees in `SP_G` (`isLocalMin_starGraph_spanningTreeGraph`).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators
namespace Papers.arxiv_2102_13193
open SimpleGraph

/-! ### 1. General Star Spanning Tree Formulas -/

section StarGeneralFormulas
variable {V : Type*} {G : SimpleGraph V}

private lemma mem_iff_out {x : V} {e : Sym2 V} : x ∈ e ↔ x = e.out.1 ∨ x = e.out.2 := by
  (conv_lhs => rw [← e.mk_fst_out_snd_out]); exact Sym2.mem_iff
private lemma mem_coTree_edgeSet_iff {T : SimpleGraph V} {e : Sym2 V} :
    e ∈ (G.coTree T).edgeSet ↔ e ∈ G.edgeSet ∧ e ∉ T.edgeSet := by rw [edgeSet_coTree]; rfl
private lemma coTree_out_adj {T : SimpleGraph V} {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet) :
    (G.coTree T).Adj e.out.1 e.out.2 :=
  (G.coTree T).mem_edgeSet.mp (e.mk_fst_out_snd_out.symm ▸ he)
private lemma ne_center_star_coTree {v u w : V} (hadj : (G.coTree (starGraph v)).Adj u w) :
    u ≠ v ∧ w ≠ v ∧ u ≠ w ∧ G.Adj u w := by
  rw [coTree_adj] at hadj; exact ⟨fun h ↦ hadj.2 (starGraph_adj.mpr ⟨hadj.1.ne, .inl h⟩),
    fun h ↦ hadj.2 (starGraph_adj.mpr ⟨hadj.1.ne, .inr h⟩), hadj.1.ne, hadj.1⟩
private lemma ne_center_of_mem_coTree {v x : V} {e : Sym2 V}
    (he : e ∈ (G.coTree (starGraph v)).edgeSet) (hx : x ∈ e) : x ≠ v := by
  obtain ⟨_, rfl⟩ := Sym2.mem_iff_exists.mp hx
  exact (ne_center_star_coTree ((G.coTree _).mem_edgeSet.mp he)).1
private lemma mem_coTree_starGraph_of_adj {v a x : V} (hav : a ≠ v) (hxv : x ≠ v)
    (hG : G.Adj a x) : s(a, x) ∈ (G.coTree (starGraph v)).edgeSet :=
  (G.coTree _).mem_edgeSet.mpr <| (coTree_adj _ _ _ _).mpr
    ⟨hG, fun h ↦ (starGraph_adj.mp h).2.elim hav hxv⟩
private lemma uniquePath_starGraph_of_coTree_adj {v u w : V}
    (hadj : (G.coTree (starGraph v)).Adj u w) : (isTree_starGraph v).uniquePath u w =
      Walk.cons (starGraph_adj.mpr ⟨(ne_center_star_coTree hadj).1, .inr rfl⟩)
        (Walk.cons (starGraph_adj.mpr ⟨(ne_center_star_coTree hadj).2.1.symm, .inl rfl⟩) .nil) :=
  let ⟨h1, h2, h3, _⟩ := ne_center_star_coTree hadj
  ((isTree_starGraph v).uniquePath_eq_of_isPath (by simp [Walk.isPath_def, h1, h3, h2.symm])).symm
private lemma mem_edges_uniquePath_out_iff {T : SimpleGraph V} (hT : T.IsTree) {x y : V}
    {f : Sym2 V} : f ∈ (hT.uniquePath (s(x, y)).out.1 (s(x, y)).out.2).edges ↔
      f ∈ (hT.uniquePath x y).edges := by
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(x, y)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [by rw [h1, h2], by rw [h1, h2, ← hT.uniquePath_reverse x y]; simp]
private lemma cycleIntersectsIndicator_treeCycleOfEdge_eq_one_iff {T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (G.coTree T).edgeSet) (he₂ : e₂ ∈ (G.coTree T).edgeSet) :
    cycleIntersectsIndicator G T (treeCycleOfEdge hTG hT he₁) (treeCycleOfEdge hTG hT he₂) = 1 ↔
      e₁ ≠ e₂ ∧ ∃ f, f ∈ (hT.uniquePath e₁.out.1 e₁.out.2).edges ∧
        f ∈ (hT.uniquePath e₂.out.1 e₂.out.2).edges := by
  rw [cycleIntersectsIndicator_eq_one_iff, Ne, treeCycleOfEdge_inj, and_comm]
  have hr {e f} (he : e ∈ (G.coTree T).edgeSet) (h : f ∈ (treeCycleOfEdge hTG hT he).edges)
      (hfT : f ∈ T.edgeSet) := ((mem_edges_treeCycleOfEdge_iff hTG hT he).mp h).resolve_left
    fun h' ↦ (mem_coTree_edgeSet_iff.mp he).2 (h' ▸ hfT)
  exact and_congr_right fun _ ↦ ⟨fun ⟨f, h1, h2, hfT⟩ ↦ ⟨f, hr he₁ h1 hfT, hr he₂ h2 hfT⟩,
    fun ⟨f, h1, h2⟩ ↦ ⟨f, (mem_edges_treeCycleOfEdge_iff hTG hT he₁).mpr (.inr h1),
      (mem_edges_treeCycleOfEdge_iff hTG hT he₂).mpr (.inr h2),
      (hT.uniquePath _ _).edges_subset_edgeSet h1⟩⟩
private lemma cycleIntersects_starGraph_iff {v : V} (hTG : starGraph v ≤ G) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ (G.coTree (starGraph v)).edgeSet)
    (he₂ : e₂ ∈ (G.coTree (starGraph v)).edgeSet) :
    cycleIntersectsIndicator G (starGraph v) (treeCycleOfEdge hTG (isTree_starGraph v) he₁)
        (treeCycleOfEdge hTG (isTree_starGraph v) he₂) = 1 ↔
      e₁ ≠ e₂ ∧ ∃ x : V, x ∈ e₁ ∧ x ∈ e₂ := by
  have hup {e} (he : e ∈ (G.coTree (starGraph v)).edgeSet) {f} :
      f ∈ ((isTree_starGraph v).uniquePath e.out.1 e.out.2).edges ↔ ∃ x ∈ e, f = s(x, v) := by
    rw [uniquePath_starGraph_of_coTree_adj (coTree_out_adj he)]
    simp [mem_iff_out, or_and_right, exists_or, Sym2.eq_swap]
  rw [cycleIntersectsIndicator_treeCycleOfEdge_eq_one_iff hTG (isTree_starGraph v) he₁ he₂]
  refine and_congr_right fun _ ↦ ⟨fun ⟨f, hf₁, hf₂⟩ ↦ ?_, fun ⟨x, hx₁, hx₂⟩ ↦
    ⟨s(x, v), (hup he₁).mpr ⟨x, hx₁, rfl⟩, (hup he₂).mpr ⟨x, hx₂, rfl⟩⟩⟩
  obtain ⟨x, hx₁, rfl⟩ := (hup he₁).mp hf₁; obtain ⟨_, hy₂, hfy⟩ := (hup he₂).mp hf₂
  rcases Sym2.eq_iff.mp hfy with ⟨rfl, _⟩ | ⟨h1, _⟩
  exacts [⟨x, hx₁, hy₂⟩, (ne_center_of_mem_coTree he₁ hx₁ h1).elim]
private lemma mk_left_ne_left {a x y : V} (hxy : x ≠ y) : s(a, x) ≠ s(a, y) := fun h ↦ hxy <| by
  rcases Sym2.eq_iff.mp h with ⟨_, h'⟩ | ⟨rfl, h'⟩; exacts [h', h']
private lemma mk_left_ne {a x : V} {e : Sym2 V} (ha : a ∉ e) : s(a, x) ≠ e :=
  fun h ↦ ha (h ▸ Sym2.mem_mk_left a x)
private lemma card_image_mk_of_notMem [DecidableEq V] (a : V) {S : Finset V} (ha : a ∉ S) :
    (S.image (s(a, ·))).card = S.card := Finset.card_image_of_injOn fun _ hx₁ _ _ hEq ↦ by
  rcases Sym2.eq_iff.mp hEq with ⟨_, h⟩ | ⟨_, h2⟩; exacts [h, (ha (h2 ▸ hx₁)).elim]
private lemma card_erase2_neighbor [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x a b : V} (hab : a ≠ b) (ha : G.Adj x a) (hb : G.Adj x b) :
    (((G.neighborFinset x).erase a).erase b).card = G.degree x - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr
      ⟨hab.symm, (mem_neighborFinset G x b).mpr hb⟩),
    Finset.card_erase_of_mem ((mem_neighborFinset G x a).mpr ha), card_neighborFinset_eq_degree]
  omega
private lemma card_filter_coTree_starGraph_mem [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v a : V} (hTG : starGraph v ≤ G) (hav : a ≠ v) :
    ((G.coTree (starGraph v)).edgeFinset.filter (a ∈ ·)).card = G.degree a - 1 := by
  rw [show (G.coTree (starGraph v)).edgeFinset.filter (a ∈ ·) =
      ((G.neighborFinset a).erase v).image (s(a, ·)) from Finset.ext fun _ ↦ by
    simp only [Finset.mem_filter, mem_edgeFinset, Finset.mem_image, Finset.mem_erase,
      mem_neighborFinset]
    refine ⟨fun ⟨he, ha⟩ ↦ ?_, fun ⟨_, ⟨hbv, hGab⟩, h⟩ ↦ h ▸
      ⟨mem_coTree_starGraph_of_adj hav hbv hGab, Sym2.mem_mk_left _ _⟩⟩
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
    obtain ⟨_, hbv, _, hGab⟩ := ne_center_star_coTree ((G.coTree _).mem_edgeSet.mp he)
    exact ⟨b, ⟨hbv, hGab⟩, rfl⟩, card_image_mk_of_notMem a (by simp),
    Finset.card_erase_of_mem ((mem_neighborFinset G a v).mpr
      (hTG (starGraph_adj.mpr ⟨hav, .inr rfl⟩))), card_neighborFinset_eq_degree]

/-- Every fundamental tree-cycle of `starGraph v` in `G` is a triangle (`length = 3`). -/
theorem length_treeCycleOfAdj_starGraph {v u w : V} (hTG : starGraph v ≤ G)
    (hadj : (G.coTree (starGraph v)).Adj u w) :
    (treeCycleOfAdj hTG (isTree_starGraph v) hadj).length = 3 := by
  rw [length_treeCycleOfAdj, uniquePath_starGraph_of_coTree_adj hadj]; rfl

/-- The vertices of `treeCycleOfAdj hTG (isTree_starGraph v) hadj` are `{u, v, w}`. -/
theorem mem_cycleVerts_treeCycleOfAdj_starGraph_iff {v u w x : V} (hTG : starGraph v ≤ G)
    (hadj : (G.coTree (starGraph v)).Adj u w) :
    x ∈ cycleVerts (treeCycleOfAdj hTG (isTree_starGraph v) hadj) ↔ x = u ∨ x = v ∨ x = w := by
  rw [mem_cycleVerts_treeCycleOfAdj_iff, uniquePath_starGraph_of_coTree_adj hadj]; simp

private lemma star_coTree_chord_of_mem_intersecting [Fintype V] {v u w : V}
    (hTG : starGraph v ≤ G) (hadj : (G.coTree (starGraph v)).Adj u w) {c' : SimpleCycle G}
    (hc' : c' ∈ cycleIntersectingSet G (starGraph v)
      (treeCycleOfAdj hTG (isTree_starGraph v) hadj))
    {e' : Sym2 V} (he'c : e' ∈ c'.edges) (he'T : e' ∉ (starGraph v).edgeSet) :
    ∃ (_ : e' ∈ (G.coTree (starGraph v)).edgeSet), s(u, w) ≠ e' ∧ ∃ x, x ∈ s(u, w) ∧ x ∈ e' := by
  obtain ⟨hc'T, hind⟩ := mem_cycleIntersectingSet_iff.mp hc'
  obtain ⟨e₀, he₀, rfl⟩ :=
    (mem_treeCycles_iff_exists_treeCycleOfEdge hTG (isTree_starGraph v)).mp hc'T
  obtain rfl : e' = e₀ := Set.mem_singleton_iff.mp
    (sdiff_edgeSet_treeCycleOfEdge hTG (isTree_starGraph v) he₀ ▸ ⟨he'c, he'T⟩)
  rw [← treeCycleOfEdge_mk hTG (isTree_starGraph v) ((G.coTree _).mem_edgeSet.mpr hadj),
    cycleIntersects_starGraph_iff hTG _ he₀] at hind; exact ⟨he₀, hind⟩

/-- A fundamental tree-cycle of `starGraph v` in `G` has no internal intersecting tree-cycles. -/
theorem internalTreeCycles_starGraph_eq_empty [Fintype V] {v u w : V} (hTG : starGraph v ≤ G)
    (hadj : (G.coTree (starGraph v)).Adj u w) :
    internalTreeCycles G (starGraph v) (treeCycleOfAdj hTG (isTree_starGraph v) hadj) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hc' ↦ by
    obtain ⟨hinter, e', he'c, he'T, hall⟩ := mem_internalTreeCycles_iff.mp hc'
    obtain ⟨he', hne, _⟩ := star_coTree_chord_of_mem_intersecting hTG hadj hinter he'c he'T
    have hv {z : V} (hzm : z ∈ e') : z = u ∨ z = w :=
      ((mem_cycleVerts_treeCycleOfAdj_starGraph_iff hTG hadj).mp (hall z hzm)).imp_right
        (·.resolve_left (ne_center_of_mem_coTree he' hzm))
    have h12 := (ne_center_star_coTree (coTree_out_adj he')).2.2.1
    rcases hv e'.out_fst_mem with h1 | h1 <;> rcases hv e'.out_snd_mem with h2 | h2
    exacts [(h12 (h1.trans h2.symm)).elim, hne (by rw [← e'.mk_fst_out_snd_out, h1, h2]),
      hne (by rw [← e'.mk_fst_out_snd_out, h1, h2, Sym2.eq_swap]), (h12 (h1.trans h2.symm)).elim]

/-- A fundamental tree-cycle of `starGraph v` in `G` has no transit intersecting tree-cycles. -/
theorem transitTreeCycles_starGraph_eq_empty [Fintype V] {v u w : V} (hTG : starGraph v ≤ G)
    (hadj : (G.coTree (starGraph v)).Adj u w) :
    transitTreeCycles G (starGraph v) (treeCycleOfAdj hTG (isTree_starGraph v) hadj) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hc' ↦ by
    obtain ⟨hinter, e', he'c, he'T, hall⟩ := mem_transitTreeCycles_iff.mp hc'
    obtain ⟨_, _, x, hxu, hx₀⟩ := star_coTree_chord_of_mem_intersecting hTG hadj hinter he'c he'T
    exact hall x hx₀ ((mem_cycleVerts_treeCycleOfAdj_starGraph_iff hTG hadj).mpr <|
      (Sym2.mem_iff.mp hxu).elim .inl (.inr ∘ .inr))

/-- If `starGraph v ≤ G` and `(G.coTree (starGraph v)).Adj u w`, then `2 ≤ G.degree u` and
`2 ≤ G.degree w`. -/
theorem two_le_degree_of_starGraph_le_of_coTree_adj [Fintype V] [DecidableRel G.Adj]
    {v u w : V} (hTG : starGraph v ≤ G) (hadj : (G.coTree (starGraph v)).Adj u w) :
    2 ≤ G.degree u ∧ 2 ≤ G.degree w := by
  obtain ⟨huv, hwv, _, hGuw⟩ := ne_center_star_coTree hadj
  have h2 (a b : V) (ha : a ≠ v) (hb : b ≠ v) (hG : G.Adj a b) : 2 ≤ G.degree a :=
    (card_neighborFinset_eq_degree G a) ▸ Finset.one_lt_card.mpr
      ⟨v, (mem_neighborFinset G a v).mpr (hTG (starGraph_adj.mpr ⟨ha, .inr rfl⟩)), b,
        (mem_neighborFinset G a b).mpr hG, hb.symm⟩
  exact ⟨h2 u w huv hwv hGuw, h2 w u hwv huv hGuw.symm⟩

/-- Cycle intersection number of a fundamental tree-cycle of `starGraph v` in `G`. -/
theorem cycleIntersectionNumber_starGraph_treeCycleOfAdj [Fintype V] [DecidableRel G.Adj]
    {v u w : V} (hTG : starGraph v ≤ G) (hadj : (G.coTree (starGraph v)).Adj u w) :
    cycleIntersectionNumber G (starGraph v) (treeCycleOfAdj hTG (isTree_starGraph v) hadj) =
      (G.degree u - 2) + (G.degree w - 2) := by
  classical
  obtain ⟨huv, hwv, huw, _⟩ := ne_center_star_coTree hadj
  have he_co := (G.coTree (starGraph v)).mem_edgeSet.mpr hadj
  let E (a : V) := ((G.coTree (starGraph v)).edgeFinset.filter (a ∈ ·)).erase s(u, w)
  have hm {e'} : e' ∈ E u ∪ E w ↔
      e' ∈ (G.coTree (starGraph v)).edgeSet ∧ e' ≠ s(u, w) ∧ (u ∈ e' ∨ w ∈ e') := by
    simp only [E, Finset.mem_union, Finset.mem_erase, Finset.mem_filter, mem_edgeFinset]; tauto
  have hdj : Disjoint (E u) (E w) := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    obtain ⟨_, rfl⟩ := Sym2.mem_iff_exists.mp (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2
    exact (Sym2.mem_iff.mp (Finset.mem_filter.mp (Finset.mem_erase.mp h2).2).2).elim
      (huw ·.symm) fun h ↦ (Finset.mem_erase.mp h1).1 (by rw [h])
  have hc {a} (hav : a ≠ v) (ha : a ∈ s(u, w)) : (E a).card = G.degree a - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he_co, ha⟩),
      card_filter_coTree_starGraph_mem hTG hav]; omega
  rw [← treeCycleOfEdge_mk hTG (isTree_starGraph v) he_co, ← card_cycleIntersectingSet, eq_comm,
    ← hc huv (Sym2.mem_mk_left u w), ← hc hwv (Sym2.mem_mk_right u w),
    ← Finset.card_union_of_disjoint hdj]
  refine Finset.card_bij (fun e' he' ↦ treeCycleOfEdge hTG (isTree_starGraph v) (hm.mp he').1)
    (fun _ he' ↦ let ⟨hc, hn, h⟩ := hm.mp he'; mem_cycleIntersectingSet_iff.mpr
      ⟨treeCycleOfEdge_mem_treeCycles hTG _ hc, (cycleIntersects_starGraph_iff hTG he_co hc).mpr
        ⟨hn.symm, h.elim (⟨u, Sym2.mem_mk_left u w, ·⟩) (⟨w, Sym2.mem_mk_right u w, ·⟩)⟩⟩)
    (fun _ _ _ _ h ↦ (treeCycleOfEdge_inj hTG (isTree_starGraph v) _ _).mp h) fun _ hc' ↦ by
      obtain ⟨hc'T, hind⟩ := mem_cycleIntersectingSet_iff.mp hc'
      obtain ⟨e', he', rfl⟩ :=
        (mem_treeCycles_iff_exists_treeCycleOfEdge hTG (isTree_starGraph v)).mp hc'T
      obtain ⟨hn, _, hxu, hx'⟩ := (cycleIntersects_starGraph_iff hTG he_co he').mp hind
      exact ⟨e', hm.mpr ⟨he', hn.symm, (Sym2.mem_iff.mp hxu).elim
        (fun h ↦ .inl (h ▸ hx')) (fun h ↦ .inr (h ▸ hx'))⟩, rfl⟩

/-- `treeCycleOfEdge` version of `cycleIntersectionNumber_starGraph_treeCycleOfAdj`. -/
theorem cycleIntersectionNumber_starGraph_treeCycleOfEdge [Fintype V] [DecidableRel G.Adj]
    {v : V} (hTG : starGraph v ≤ G) {e : Sym2 V} (he : e ∈ (G.coTree (starGraph v)).edgeSet) :
    cycleIntersectionNumber G (starGraph v) (treeCycleOfEdge hTG (isTree_starGraph v) he) =
      (G.degree e.out.1 - 2) + (G.degree e.out.2 - 2) :=
  cycleIntersectionNumber_starGraph_treeCycleOfAdj hTG (coTree_out_adj he)

/-- `IsStar` `treeCycleOfAdj` version of `cycleIntersectionNumber_starGraph_treeCycleOfAdj`. -/
theorem cycleIntersectionNumber_isStar_treeCycleOfAdj [Fintype V] [DecidableRel G.Adj]
    {T_s : SimpleGraph V} (hTG : T_s ≤ G) (hstar : T_s.IsStar) {u w : V}
    (hadj : (G.coTree T_s).Adj u w) :
    cycleIntersectionNumber G T_s (treeCycleOfAdj hTG (isTree_of_isStar hstar) hadj) =
      (G.degree u - 2) + (G.degree w - 2) := by
  obtain ⟨v, rfl⟩ := isStar_iff.mp hstar
  exact cycleIntersectionNumber_starGraph_treeCycleOfAdj hTG hadj

/-- `IsStar` `treeCycleOfEdge` version of `cycleIntersectionNumber_starGraph_treeCycleOfEdge`. -/
theorem cycleIntersectionNumber_isStar_treeCycleOfEdge [Fintype V] [DecidableRel G.Adj]
    {T_s : SimpleGraph V} (hTG : T_s ≤ G) (hstar : T_s.IsStar) {e : Sym2 V}
    (he : e ∈ (G.coTree T_s).edgeSet) :
    cycleIntersectionNumber G T_s (treeCycleOfEdge hTG (isTree_of_isStar hstar) he) =
      (G.degree e.out.1 - 2) + (G.degree e.out.2 - 2) := by
  obtain ⟨v, rfl⟩ := isStar_iff.mp hstar
  exact cycleIntersectionNumber_starGraph_treeCycleOfEdge hTG he

/-- Division-free doubling formula for `treeIntersectionNumber` of `starGraph v ≤ G`. -/
theorem two_mul_treeIntersectionNumber_starGraph [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v : V} (hTG : starGraph v ≤ G) :
    2 * treeIntersectionNumber G (starGraph v) =
      ∑ u ∈ Finset.univ.erase v, (G.degree u - 1) * (G.degree u - 2) := by
  classical
  have hsum : ∑ c ∈ treeCycles G (starGraph v), cycleIntersectionNumber G (starGraph v) c =
      ∑ e ∈ (G.coTree (starGraph v)).edgeFinset,
        ∑ u ∈ Finset.univ.erase v, (if u ∈ e then G.degree u - 2 else 0) := by
    rw [← Finset.sum_coe_sort (treeCycles G (starGraph v)),
      ← (treeCycleEquivCoTreeEdge hTG (isTree_starGraph v)).sum_comp,
      Finset.sum_subtype _ (fun _ ↦ mem_edgeFinset)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    obtain ⟨h1v, h2v, h12, _⟩ := ne_center_star_coTree (coTree_out_adj e.2)
    rw [coe_treeCycleEquivCoTreeEdge_apply,
      cycleIntersectionNumber_starGraph_treeCycleOfEdge hTG e.2, ← Finset.sum_filter,
      show (Finset.univ.erase v).filter (· ∈ e.1) = {e.1.out.1, e.1.out.2} from Finset.ext
        fun u ↦ by simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_insert, Finset.mem_singleton, mem_iff_out]; exact ⟨And.right,
            fun h ↦ ⟨h.elim (· ▸ h1v) (· ▸ h2v), h⟩⟩, Finset.sum_pair h12]
  rw [two_mul_treeIntersectionNumber, hsum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u hu ↦ by rw [← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, card_filter_coTree_starGraph_mem hTG (Finset.mem_erase.mp hu).1]

/-- Closed-form tree intersection number formula for `starGraph v ≤ G`. -/
theorem treeIntersectionNumber_starGraph [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v : V} (hTG : starGraph v ≤ G) :
    treeIntersectionNumber G (starGraph v) =
      (∑ u ∈ Finset.univ.erase v, (G.degree u - 1) * (G.degree u - 2)) / 2 := by
  have := two_mul_treeIntersectionNumber_starGraph hTG; omega

/-- Integer polynomial formula for `2 * treeIntersectionNumber G (starGraph v)`. -/
theorem two_mul_treeIntersectionNumber_starGraph_int [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v : V} (hTG : starGraph v ≤ G) :
    (2 * (treeIntersectionNumber G (starGraph v) : ℤ)) =
      ∑ u ∈ Finset.univ.erase v, ((G.degree u : ℤ) ^ 2 - 3 * (G.degree u : ℤ) + 2) := by
  rw [show (2 * (treeIntersectionNumber G (starGraph v) : ℤ)) = ∑ u ∈ Finset.univ.erase v,
      (((G.degree u - 1) * (G.degree u - 2) : ℕ) : ℤ) by
    exact_mod_cast two_mul_treeIntersectionNumber_starGraph hTG]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hd1 : 1 ≤ G.degree u := (card_neighborFinset_eq_degree G u) ▸ Finset.card_pos.mpr
    ⟨v, (mem_neighborFinset G u v).mpr
      (hTG (starGraph_adj.mpr ⟨(Finset.mem_erase.mp hu).1, .inr rfl⟩))⟩
  rcases eq_or_lt_of_le hd1 with h1 | _
  exacts [by rw [← h1]; norm_num, by zify [hd1, show 2 ≤ G.degree u by omega]; ring]

/-- Degree-vector quadratic integer formula for `2 * treeIntersectionNumber G (starGraph v)`. -/
theorem two_mul_treeIntersectionNumber_starGraph_degreeVec_int [Fintype V]
    [DecidableRel G.Adj] {v : V} (hTG : starGraph v ≤ G) :
    (2 * (treeIntersectionNumber G (starGraph v) : ℤ)) =
      (∑ u : V, (G.degree u : ℤ) ^ 2) - 6 * (G.edgeFinset.card : ℤ) -
        ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 6) := by
  classical
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hdv : (G.degree v : ℤ) = (Fintype.card V : ℤ) - 1 := by
    rw [degree_eq_card_sub_one_iff_isUniversal.mpr (starGraph_le_iff.mp hTG)]; zify [hn1]
  have h2m : (∑ u : V, (G.degree u : ℤ)) = 2 * (G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase _ (fun u ↦ (G.degree u : ℤ)) (Finset.mem_univ v), hdv] at h2m
  have hsq := Finset.add_sum_erase Finset.univ (fun u ↦ (G.degree u : ℤ) ^ 2) (Finset.mem_univ v)
  rw [two_mul_treeIntersectionNumber_starGraph_int hTG, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, eq_sub_of_add_eq' hsq, hdv, eq_sub_of_add_eq' h2m,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
    nsmul_eq_mul]; zify [hn1]; ring

/-- Euclidean degree-vector formula on `PiLp 2 (fun _ : V ↦ ℝ)`. -/
theorem treeIntersectionNumber_starGraph_degreeVec_real [Fintype V] [DecidableRel G.Adj]
    {v : V} (hTG : starGraph v ≤ G) :
    let d : PiLp 2 (fun _ : V ↦ ℝ) := WithLp.toLp 2 (fun u : V ↦ (G.degree u : ℝ))
    (treeIntersectionNumber G (starGraph v) : ℝ) =
      (‖d‖ ^ 2 - 6 * (G.edgeFinset.card : ℝ) -
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 6)) / 2 := by
  classical
  have h := congrArg ((↑) : ℤ → ℝ) (two_mul_treeIntersectionNumber_starGraph_degreeVec_int hTG)
  push_cast at h; dsimp only; rw [PiLp.norm_sq_eq_of_L2]; simp only [Real.norm_eq_abs, sq_abs]
  linarith

/-- `IsStar` degree-vector integer formula for `2 * treeIntersectionNumber G T_s`. -/
theorem two_mul_treeIntersectionNumber_isStar_degreeVec_int [Fintype V] [DecidableRel G.Adj]
    {T_s : SimpleGraph V} (hTG : T_s ≤ G) (hstar : T_s.IsStar) :
    (2 * (treeIntersectionNumber G T_s : ℤ)) =
      (∑ u : V, (G.degree u : ℤ) ^ 2) - 6 * (G.edgeFinset.card : ℤ) -
        ((Fintype.card V : ℤ) - 1) * ((Fintype.card V : ℤ) - 6) := by
  obtain ⟨v, rfl⟩ := isStar_iff.mp hstar
  exact two_mul_treeIntersectionNumber_starGraph_degreeVec_int hTG

/-- `IsStar` Euclidean degree-vector formula for `treeIntersectionNumber G T_s`. -/
theorem treeIntersectionNumber_isStar_degreeVec_real [Fintype V] [DecidableRel G.Adj]
    {T_s : SimpleGraph V} (hTG : T_s ≤ G) (hstar : T_s.IsStar) :
    let d : PiLp 2 (fun _ : V ↦ ℝ) := WithLp.toLp 2 (fun u : V ↦ (G.degree u : ℝ))
    (treeIntersectionNumber G T_s : ℝ) =
      (‖d‖ ^ 2 - 6 * (G.edgeFinset.card : ℝ) -
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 6)) / 2 := by
  obtain ⟨v, rfl⟩ := isStar_iff.mp hstar
  exact treeIntersectionNumber_starGraph_degreeVec_real hTG

end StarGeneralFormulas

/-! ### 2. Edge Replacement and the Spanning Tree Graph `SP_G` -/

section SpanningTreeGraph
variable {V : Type*}

/-- Single-edge replacement `e ↔ e'` on a simple graph `S`: deletes `e` and inserts `e'`. -/
def edgeReplace (S : SimpleGraph V) (e e' : Sym2 V) : SimpleGraph V :=
  fromEdgeSet ((S.edgeSet \ {e}) ∪ {e'})

/-- Definitional unfolding of `edgeReplace`. -/
theorem edgeReplace_def (S : SimpleGraph V) (e e' : Sym2 V) :
    edgeReplace S e e' = fromEdgeSet ((S.edgeSet \ {e}) ∪ {e'}) := rfl

/-- Adjacency characterization for `edgeReplace`. -/
@[simp, grind =]
theorem edgeReplace_adj (S : SimpleGraph V) (e e' : Sym2 V) (x y : V) :
    (edgeReplace S e e').Adj x y ↔ x ≠ y ∧ ((S.Adj x y ∧ s(x, y) ≠ e) ∨ s(x, y) = e') := by
  rw [edgeReplace_def, fromEdgeSet_adj, and_comm]; rfl

/-- Edge set of `edgeReplace S e e'` when `e'` is non-diagonal. -/
theorem edgeReplace_edgeSet_of_not_isDiag (S : SimpleGraph V) (e : Sym2 V) {e' : Sym2 V}
    (hnd : ¬ e'.IsDiag) : (edgeReplace S e e').edgeSet = (S.edgeSet \ {e}) ∪ {e'} := by
  rw [edgeReplace_def, edgeSet_fromEdgeSet, sdiff_eq_left.mpr]
  exact Set.disjoint_left.mpr fun _ hf hdiag ↦
    hf.elim (fun ⟨hfS, _⟩ ↦ S.not_isDiag_of_mem_edgeSet hfS hdiag) (fun h ↦ hnd (h ▸ hdiag))

/-- Predicate asserting that `S₂` arises from `S₁` by a single edge replacement in `G`. -/
def IsEdgeReplacement (G S₁ S₂ : SimpleGraph V) : Prop :=
  S₁ ≤ G ∧ S₂ ≤ G ∧ S₁ ≠ S₂ ∧ ∃ e ∈ S₁.edgeSet, ∃ e' ∈ G.edgeSet \ S₁.edgeSet,
    S₂ = edgeReplace S₁ e e'

/-- Definitional unfolding of `IsEdgeReplacement`. -/
theorem isEdgeReplacement_def (G S₁ S₂ : SimpleGraph V) :
    IsEdgeReplacement G S₁ S₂ = (S₁ ≤ G ∧ S₂ ≤ G ∧ S₁ ≠ S₂ ∧ ∃ e ∈ S₁.edgeSet,
      ∃ e' ∈ G.edgeSet \ S₁.edgeSet, S₂ = edgeReplace S₁ e e') := rfl

/-- Characterization of `IsEdgeReplacement`. -/
theorem isEdgeReplacement_iff (G S₁ S₂ : SimpleGraph V) :
    IsEdgeReplacement G S₁ S₂ ↔ S₁ ≤ G ∧ S₂ ≤ G ∧ S₁ ≠ S₂ ∧ ∃ e ∈ S₁.edgeSet,
      ∃ e' ∈ G.edgeSet \ S₁.edgeSet, S₂ = edgeReplace S₁ e e' := Iff.rfl

/-- Symmetry of single-edge replacement. -/
theorem IsEdgeReplacement.symm {G S₁ S₂ : SimpleGraph V} (h : IsEdgeReplacement G S₁ S₂) :
    IsEdgeReplacement G S₂ S₁ := by
  rcases h with ⟨h1G, h2G, hne, e, he1, e', he'G, rfl⟩
  have hed := edgeReplace_edgeSet_of_not_isDiag S₁ e (G.not_isDiag_of_mem_edgeSet he'G.1)
  refine ⟨h2G, h1G, hne.symm, e', hed ▸ .inr rfl, e, ⟨edgeSet_mono h1G he1, fun hm ↦
    (hed ▸ hm).elim (·.2 rfl) fun h ↦ he'G.2 (h ▸ he1)⟩, edgeSet_injective ?_⟩
  rw [edgeReplace_edgeSet_of_not_isDiag _ e' (S₁.not_isDiag_of_mem_edgeSet he1), hed]
  ext f; have : (f = e → f ∈ S₁.edgeSet) ∧ (f = e' → f ∉ S₁.edgeSet) := ⟨(· ▸ he1), (· ▸ he'G.2)⟩
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]; tauto

/-- Single-edge replacement is irreflexive. -/
theorem IsEdgeReplacement.irrefl {G S : SimpleGraph V} : ¬ IsEdgeReplacement G S S :=
  fun ⟨_, _, hne, _⟩ ↦ hne rfl

/-- The spanning tree graph $SP_G$: vertices are spanning trees of `G`, and two spanning
trees are adjacent iff they differ by a single edge replacement in `G`. -/
def spanningTreeGraph (G : SimpleGraph V) : SimpleGraph G.SpanningTree where
  Adj T₁ T₂ := IsEdgeReplacement G T₁.toSimpleGraph T₂.toSimpleGraph
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ h.irrefl⟩

/-- Definitional unfolding of `spanningTreeGraph`. -/
theorem spanningTreeGraph_def (G : SimpleGraph V) : spanningTreeGraph G =
    { Adj := fun T₁ T₂ ↦ IsEdgeReplacement G T₁.toSimpleGraph T₂.toSimpleGraph
      symm := ⟨fun _ _ h ↦ h.symm⟩, loopless := ⟨fun _ h ↦ h.irrefl⟩ } := rfl

/-- Adjacency characterization for `spanningTreeGraph`. -/
@[simp, grind =]
theorem spanningTreeGraph_adj (G : SimpleGraph V) (T₁ T₂ : G.SpanningTree) :
    (spanningTreeGraph G).Adj T₁ T₂ ↔
      IsEdgeReplacement G T₁.toSimpleGraph T₂.toSimpleGraph := Iff.rfl

private lemma starReplace_adj_center (v u w : V) {x : V} (hxv : x ≠ v) (hxw : x ≠ w) :
    (edgeReplace (starGraph v) s(v, w) s(u, w)).Adj v x :=
  (edgeReplace_adj _ _ _ _ _).mpr
    ⟨hxv.symm, .inl ⟨starGraph_adj.mpr ⟨hxv.symm, .inl rfl⟩, mk_left_ne_left hxw⟩⟩
private lemma starReplace_adj_uw (v u w : V) (huw : u ≠ w) :
    (edgeReplace (starGraph v) s(v, w) s(u, w)).Adj u w :=
  (edgeReplace_adj _ _ _ _ _).mpr ⟨huw, .inr rfl⟩

/-- Replacing `s(v, w)` in `starGraph v` by `s(u, w)` (`u ≠ v, w ≠ v, u ≠ w`) yields a tree. -/
theorem isTree_edgeReplace_starGraph {v u w : V} (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w) :
    (edgeReplace (starGraph v) s(v, w) s(u, w)).IsTree := by
  classical
  have hT_eq : edgeReplace (starGraph v) s(v, w) s(u, w) =
      ((starGraph v).deleteEdges {s(v, w)}) ⊔ SimpleGraph.edge u w := by
    ext x y; simp only [edgeReplace_adj, sup_adj, deleteEdges_adj, Set.mem_singleton_iff,
      adj_edge, starGraph_adj, eq_comm (a := s(u, w))]; tauto
  have hnreach : ¬ ((starGraph v).deleteEdges {s(v, w)}).Reachable u w := fun ⟨p⟩ ↦ by
    cases p.reverse with | nil => exact huw rfl | @cons _ _ _ h _ =>
      rw [deleteEdges_adj, starGraph_adj, Set.mem_singleton_iff] at h
      exact h.1.2.elim hwv (h.2 <| · ▸ Sym2.eq_swap)
  have hto (z : V) : (edgeReplace (starGraph v) s(v, w) s(u, w)).Reachable v z := by
    by_cases hzv : z = v; · subst hzv; rfl
    by_cases hzw : z = w
    exacts [hzw ▸ (starReplace_adj_center v u w huv huw).reachable.trans
      (starReplace_adj_uw v u w huw).reachable, (starReplace_adj_center v u w hzv hzw).reachable]
  exact ⟨{ preconnected := fun x y ↦ (hto x).symm.trans (hto y), nonempty := ⟨v⟩ }, hT_eq ▸
    ((isAcyclic_starGraph v).anti (deleteEdges_le _)).sup_edge_of_not_reachable hnreach⟩

/-- Characterization of neighbors of a star spanning tree in `spanningTreeGraph G`. -/
theorem adj_spanningTreeGraph_starGraph_iff {G : SimpleGraph V} {v : V} (hTG : starGraph v ≤ G)
    (T : G.SpanningTree) :
    (spanningTreeGraph G).Adj ⟨starGraph v, hTG, isTree_starGraph v⟩ T ↔
      ∃ u w : V, u ≠ v ∧ w ≠ v ∧ u ≠ w ∧ G.Adj u w ∧
        T.toSimpleGraph = edgeReplace (starGraph v) s(v, w) s(u, w) := by
  refine ⟨fun ⟨_, _, _, e, he, e', he'G, hTeq⟩ ↦ ?_, fun ⟨u, w, huv, hwv, huw, hGuw, hTeq⟩ ↦ ?_⟩
  · obtain ⟨w, hwv, rfl⟩ : ∃ w, w ≠ v ∧ e = s(v, w) := by
      induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeSet, starGraph_adj] at he; rcases he.2 with rfl | rfl
        exacts [⟨b, he.1.symm, rfl⟩, ⟨a, he.1, Sym2.eq_swap⟩]
    have hw_mem : w ∈ e' := by
      by_contra hnw; obtain ⟨p⟩ := T.isTree.connected v w
      cases p.reverse with | nil => exact hwv rfl | @cons _ y _ hadj _ =>
        have hwy : T.toSimpleGraph.Adj w y := hadj; rw [hTeq, edgeReplace_adj] at hwy
        exact hwy.2.elim (fun ⟨hs, hn⟩ ↦ (starGraph_adj.mp hs).2.elim hwv
          (hn <| · ▸ Sym2.eq_swap)) fun hEq ↦ hnw (hEq ▸ Sym2.mem_mk_left w y)
    obtain ⟨u, huv, huw, hGuw, rfl⟩ : ∃ u, u ≠ v ∧ u ≠ w ∧ G.Adj u w ∧ e' = s(u, w) := by
      induction e' using Sym2.ind with | _ a b =>
        have hG := G.mem_edgeSet.mp he'G.1
        have hns (h) := he'G.2 ((starGraph v).mem_edgeSet.mpr (starGraph_adj.mpr ⟨hG.ne, h⟩))
        rcases Sym2.mem_iff.mp hw_mem with rfl | rfl
        exacts [⟨b, fun h ↦ hns (.inr h), hG.ne.symm, hG.symm, Sym2.eq_swap⟩,
          ⟨a, fun h ↦ hns (.inl h), hG.ne, hG, rfl⟩]
    exact ⟨u, w, huv, hwv, huw, hGuw, hTeq⟩
  · refine ⟨hTG, T.le, fun hEq ↦ by
        have hTuw := hTeq ▸ starReplace_adj_uw v u w huw
        rw [← hEq, starGraph_adj] at hTuw; exact hTuw.2.elim huv hwv, s(v, w),
      (starGraph v).mem_edgeSet.mpr (starGraph_adj.mpr ⟨hwv.symm, .inl rfl⟩), s(u, w),
      ⟨G.mem_edgeSet.mpr hGuw, fun h ↦ (starGraph_adj.mp h).2.elim huv hwv⟩, hTeq⟩

end SpanningTreeGraph

/-! ### 3. Local Minimality of Star Spanning Trees in `SP_G` -/

section LocalMinimum
variable {V : Type*} {G : SimpleGraph V}

private def HitsEdgeSet (G T : SimpleGraph V) (hT : T.IsTree) (e : Sym2 V)
    (E' : Finset (Sym2 V)) : Prop :=
  ∀ e' ∈ E', ∃ (_ : e' ∈ (G.coTree T).edgeSet), e' ≠ e ∧ ∃ f,
    f ∈ (hT.uniquePath e.out.1 e.out.2).edges ∧ f ∈ (hT.uniquePath e'.out.1 e'.out.2).edges
private lemma mem_edges_uniquePath_of_unique_adj {T : SimpleGraph V} (hT : T.IsTree)
    {x z y : V} (hxy : x ≠ y) (huniq : ∀ t, T.Adj x t → t = z) :
    s(x, z) ∈ (hT.uniquePath x y).edges := by
  have he : ∀ {a b} (p : T.Walk a b), a ≠ b → ∀ w, (∀ t, T.Adj a t → t = w) → s(a, w) ∈ p.edges
    | _, _, .nil, hne, _, _ => (hne rfl).elim | _, _, .cons h _, _, w, hw => by simp [hw _ h]
  exact he (hT.uniquePath x y) hxy z huniq
private lemma starReplace_adj_w_iff (v u w : V) (hwv : w ≠ v) (huw : u ≠ w) (y : V) :
    (edgeReplace (starGraph v) s(v, w) s(u, w)).Adj w y ↔ y = u := by
  rw [edgeReplace_adj]; refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun ⟨hs, hn⟩ ↦ (starGraph_adj.mp hs).2.elim
    (False.elim ∘ hwv) (False.elim ∘ hn ∘ (· ▸ Sym2.eq_swap))) fun hE ↦ (Sym2.eq_iff.mp hE).elim
      (fun ⟨h, _⟩ ↦ (huw h.symm).elim) (·.2), by rintro rfl; exact ⟨huw.symm, .inr Sym2.eq_swap⟩⟩
private lemma starReplace_coTree_mem_of_ne_v {v u w x y : V} (hGxy : G.Adj x y)
    (hxv : x ≠ v) (hyv : y ≠ v) (hne : s(x, y) ≠ s(u, w)) :
    s(x, y) ∈ (G.coTree (edgeReplace (starGraph v) s(v, w) s(u, w))).edgeSet :=
  (G.coTree _).mem_edgeSet.mpr <| (coTree_adj _ _ _ _).mpr ⟨hGxy, fun h ↦ by
    rw [edgeReplace_adj] at h
    exact h.2.elim (fun ⟨hs, _⟩ ↦ (starGraph_adj.mp hs).2.elim hxv hyv) hne⟩
private lemma starReplace_coTree_mem_w {v u w y : V} (hwv : w ≠ v) (huw : u ≠ w)
    (hGwy : G.Adj w y) (hyu : y ≠ u) :
    s(w, y) ∈ (G.coTree (edgeReplace (starGraph v) s(v, w) s(u, w))).edgeSet :=
  (G.coTree _).mem_edgeSet.mpr <| (coTree_adj _ _ _ _).mpr
    ⟨hGwy, fun h ↦ hyu ((starReplace_adj_w_iff v u w hwv huw y).mp h)⟩
private lemma starReplace_mem_edges_vw {v u w : V} (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w)
    (hT : (edgeReplace (starGraph v) s(v, w) s(u, w)).IsTree) :
    s(u, v) ∈ (hT.uniquePath v w).edges ∧ s(w, u) ∈ (hT.uniquePath v w).edges ∧
      s(u, v) ∈ (hT.uniquePath w v).edges := by
  have h : hT.uniquePath v w = .cons (starReplace_adj_center v u w huv huw)
      (.cons (starReplace_adj_uw v u w huw) .nil) :=
    (hT.uniquePath_eq_of_isPath (by simp [Walk.isPath_def, huv.symm, hwv.symm, huw])).symm
  exact ⟨by simp [h, Sym2.eq_swap], by simp [h, Sym2.eq_swap],
    by rw [← hT.uniquePath_reverse v w]; simp [h, Sym2.eq_swap]⟩
private lemma starReplace_mem_edges_other {v u w a b : V}
    (hT : (edgeReplace (starGraph v) s(v, w) s(u, w)).IsTree)
    (hav : a ≠ v) (haw : a ≠ w) (hbv : b ≠ v) (hbw : b ≠ w) (hab : a ≠ b) :
    s(a, v) ∈ (hT.uniquePath a b).edges ∧ s(b, v) ∈ (hT.uniquePath a b).edges := by
  rw [← hT.uniquePath_eq_of_isPath (p := .cons (starReplace_adj_center v u w hav haw).symm
    (.cons (starReplace_adj_center v u w hbv hbw) .nil))
    (by simp [Walk.isPath_def, hav, hab, hbv.symm])]; simp [Sym2.eq_swap]
private lemma hitsEdgeSet_image [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {e₀ f : Sym2 V} (hf : f ∈ (hT.uniquePath e₀.out.1 e₀.out.2).edges) {a : V} {S : Finset V}
    (h : ∀ x ∈ S, s(a, x) ∈ (G.coTree T).edgeSet ∧ s(a, x) ≠ e₀ ∧
      f ∈ (hT.uniquePath a x).edges) : HitsEdgeSet G T hT e₀ (S.image (s(a, ·))) := fun _ m ↦ by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp m
  let ⟨hc, hn, hp⟩ := h x hx; exact ⟨hc, hn, f, hf, (mem_edges_uniquePath_out_iff hT).mpr hp⟩
private lemma starReplace_fan_u [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {v u w : V}
    (huv : u ≠ v) (huw : u ≠ w) (hT : (edgeReplace (starGraph v) s(v, w) s(u, w)).IsTree)
    {e₀ : Sym2 V} (hs : s(u, v) ∈ (hT.uniquePath e₀.out.1 e₀.out.2).edges) {S : Finset V}
    (hS : S ⊆ ((G.neighborFinset u).erase v).erase w) (hne : ∀ x ∈ S, s(u, x) ≠ e₀) :
    HitsEdgeSet G (edgeReplace (starGraph v) s(v, w) s(u, w)) hT e₀ (S.image (s(u, ·))) :=
  hitsEdgeSet_image hT hs fun x hx ↦ let h1 := Finset.mem_erase.mp (hS hx)
    let h2 := Finset.mem_erase.mp h1.2; let hGux := (mem_neighborFinset G u x).mp h2.2
    ⟨starReplace_coTree_mem_of_ne_v hGux huv h2.1 (mk_left_ne_left h1.1), hne x hx,
      (starReplace_mem_edges_other hT huv huw h2.1 h1.1 hGux.ne).1⟩
private lemma starReplace_fan_other [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {v u w a b : V} (hT : (edgeReplace (starGraph v) s(v, w) s(u, w)).IsTree) {e₀ : Sym2 V}
    (hav : a ≠ v) (hau : a ≠ u) (haw : a ≠ w) (he₀ : s(a, b) = e₀)
    (hs : s(a, v) ∈ (hT.uniquePath e₀.out.1 e₀.out.2).edges) : HitsEdgeSet G
      (edgeReplace (starGraph v) s(v, w) s(u, w)) hT e₀
      ((((G.neighborFinset a).erase v).erase b).image (s(a, ·))) :=
  hitsEdgeSet_image hT hs fun _ hx ↦ let h1 := Finset.mem_erase.mp (Finset.mem_erase.mp hx).2
    let hGax := (mem_neighborFinset G a _).mp h1.2
    ⟨starReplace_coTree_mem_of_ne_v hGax hav h1.1 (mk_left_ne (by simp [hau, haw])),
      fun hE ↦ mk_left_ne_left (Finset.mem_erase.mp hx).1 (hE.trans he₀.symm),
      mem_edges_uniquePath_of_unique_adj hT hGax.ne fun _ ht ↦ by
        rw [edgeReplace_adj] at ht; rcases ht.2 with ⟨hs', _⟩ | hEq
        exacts [(starGraph_adj.mp hs').2.elim (False.elim ∘ hav) id,
          (Sym2.eq_iff.mp hEq).elim (fun ⟨h, _⟩ ↦ (hau h).elim) fun ⟨h, _⟩ ↦ (haw h).elim]⟩
private lemma starReplace_fan_w [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {v u w : V}
    (hwv : w ≠ v) (huw : u ≠ w) (hT : (edgeReplace (starGraph v) s(v, w) s(u, w)).IsTree)
    {e₀ : Sym2 V} (hs : s(w, u) ∈ (hT.uniquePath e₀.out.1 e₀.out.2).edges) {S : Finset V}
    (hS : S ⊆ (G.neighborFinset w).erase u) (hne : ∀ x ∈ S, s(w, x) ≠ e₀) :
    HitsEdgeSet G (edgeReplace (starGraph v) s(v, w) s(u, w)) hT e₀ (S.image (s(w, ·))) :=
  hitsEdgeSet_image hT hs fun _ hx ↦ let h1 := Finset.mem_erase.mp (hS hx)
    let hGwx := (mem_neighborFinset G w _).mp h1.2
    ⟨starReplace_coTree_mem_w hwv huw hGwx h1.1, hne _ hx,
      mem_edges_uniquePath_of_unique_adj hT hGwx.ne fun _ ht ↦
        (starReplace_adj_w_iff v u w hwv huw _).mp ht⟩
private lemma card_fan2_add_le [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet)
    {a b : V} (hab : a ≠ b) {Sa Sb : Finset V} {E' : Finset (Sym2 V)}
    (hdj : b ∉ Sa ∨ a ∉ Sb) (hdjE : Disjoint (Sa.image (s(a, ·)) ∪ Sb.image (s(b, ·))) E')
    (hSa : HitsEdgeSet G T hT e (Sa.image (s(a, ·))))
    (hSb : HitsEdgeSet G T hT e (Sb.image (s(b, ·)))) (hE' : HitsEdgeSet G T hT e E') :
    Sa.card + Sb.card + E'.card ≤ cycleIntersectionNumber G T (treeCycleOfEdge hTG hT he) := by
  classical
  let E := (Sa.image (s(a, ·)) ∪ Sb.image (s(b, ·))) ∪ E'
  have hE : HitsEdgeSet G T hT e E := fun _ m ↦ (Finset.mem_union.mp m).elim
    (fun m' ↦ (Finset.mem_union.mp m').elim (hSa _) (hSb _)) (hE' _)
  have hnm {c} {Sc : Finset V} (hSc : HitsEdgeSet G T hT e (Sc.image (s(c, ·)))) : c ∉ Sc :=
    fun hc ↦ G.loopless.irrefl c ((coTree_adj _ _ _ _).mp ((G.coTree T).mem_edgeSet.mp
      (hSc s(c, c) (Finset.mem_image_of_mem _ hc)).1)).1
  have hdj_im : Disjoint (Sa.image (s(a, ·))) (Sb.image (s(b, ·))) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp h2
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      exacts [hab h1.symm, hdj.elim (· (h1 ▸ hx)) (· (h2 ▸ hy))]
  rw [← card_image_mk_of_notMem a (hnm hSa), ← card_image_mk_of_notMem b (hnm hSb),
    ← Finset.card_union_of_disjoint hdj_im, ← Finset.card_union_of_disjoint hdjE,
    ← card_cycleIntersectingSet, ← Fintype.card_coe E, ← Fintype.card_coe _]
  exact Fintype.card_le_of_injective (fun x ↦ ⟨treeCycleOfEdge hTG hT (hE x.1 x.2).1,
    let ⟨hc, hn, hf⟩ := hE x.1 x.2; mem_cycleIntersectingSet_iff.mpr
      ⟨treeCycleOfEdge_mem_treeCycles hTG hT hc,
        (cycleIntersectsIndicator_treeCycleOfEdge_eq_one_iff hTG hT he hc).mpr ⟨hn.symm, hf⟩⟩⟩)
    fun x y h ↦ Subtype.ext <| (treeCycleOfEdge_inj hTG hT (hE x.1 x.2).1
      (hE y.1 y.2).1).mp (Subtype.ext_iff.mp h)
private lemma card_fan2_le [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) {e : Sym2 V} (he : e ∈ (G.coTree T).edgeSet)
    {a b : V} (hab : a ≠ b) {Sa Sb : Finset V} (hdj : b ∉ Sa ∨ a ∉ Sb)
    (hSa : HitsEdgeSet G T hT e (Sa.image (s(a, ·))))
    (hSb : HitsEdgeSet G T hT e (Sb.image (s(b, ·)))) :
    Sa.card + Sb.card ≤ cycleIntersectionNumber G T (treeCycleOfEdge hTG hT he) := by
  simpa using card_fan2_add_le hTG hT he hab hdj (Finset.disjoint_empty_right _) hSa hSb
    fun _ hm ↦ (Finset.notMem_empty _ hm).elim
private noncomputable def starReplaceCoTreeEquiv {v u w : V}
    (hTG : starGraph v ≤ G) (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w) (hGuw : G.Adj u w) :
    (G.coTree (starGraph v)).edgeSet ≃
      (G.coTree (edgeReplace (starGraph v) s(v, w) s(u, w))).edgeSet := by
  classical
  let T' := edgeReplace (starGraph v) s(v, w) s(u, w)
  have hed := edgeReplace_edgeSet_of_not_isDiag (starGraph v) s(v, w)
    (G.not_isDiag_of_mem_edgeSet (G.mem_edgeSet.mpr hGuw))
  have he_uw := mem_coTree_starGraph_of_adj huv hwv hGuw
  have he_vw : s(v, w) ∈ (G.coTree T').edgeSet := Sym2.eq_swap ▸
    starReplace_coTree_mem_w hwv huw (hTG (starGraph_adj.mpr ⟨hwv, .inr rfl⟩)) huv.symm
  exact {
    toFun := fun e ↦ if h : e.1 = s(u, w) then ⟨s(v, w), he_vw⟩ else ⟨e.1,
      let ⟨hg, ht⟩ := mem_coTree_edgeSet_iff.mp e.2
      mem_coTree_edgeSet_iff.mpr ⟨hg, fun hm ↦ (hed ▸ hm).elim (ht ·.1) h⟩⟩
    invFun := fun f ↦ if h : f.1 = s(v, w) then ⟨s(u, w), he_uw⟩ else ⟨f.1,
      let ⟨hg, ht⟩ := mem_coTree_edgeSet_iff.mp f.2
      mem_coTree_edgeSet_iff.mpr ⟨hg, fun hm ↦ ht (hed ▸ .inl ⟨hm, h⟩)⟩⟩
    left_inv := fun e ↦ Subtype.ext <| if h : e.1 = s(u, w) then by simp [h] else by
      simp [h, show e.1 ≠ s(v, w) from fun hE ↦ (mem_coTree_edgeSet_iff.mp e.2).2 <|
        hE ▸ (starGraph v).mem_edgeSet.mpr (starGraph_adj.mpr ⟨hwv.symm, .inl rfl⟩)]
    right_inv := fun f ↦ Subtype.ext <| if h : f.1 = s(v, w) then by simp [h] else by
      simp [h, show f.1 ≠ s(u, w) from fun hE ↦ (mem_coTree_edgeSet_iff.mp f.2).2 <| by
        rw [hE]; exact T'.mem_edgeSet.mpr (starReplace_adj_uw v u w huw)] }
private lemma cycleIntersectionNumber_starGraph_mk [Fintype V] [DecidableRel G.Adj]
    {v a b : V} (hTG : starGraph v ≤ G) (he : s(a, b) ∈ (G.coTree (starGraph v)).edgeSet) :
    cycleIntersectionNumber G (starGraph v) (treeCycleOfEdge hTG (isTree_starGraph v) he) =
      (G.degree a - 2) + (G.degree b - 2) := by
  rw [treeCycleOfEdge_mk hTG _ he,
    cycleIntersectionNumber_starGraph_treeCycleOfAdj hTG ((G.coTree _).mem_edgeSet.mp he)]
private lemma starReplace_chord_le [Fintype V] {v u w : V} (hTG : starGraph v ≤ G)
    (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w) (hGuw : G.Adj u w)
    (hT_le : edgeReplace (starGraph v) s(v, w) s(u, w) ≤ G)
    (hT : (edgeReplace (starGraph v) s(v, w) s(u, w)).IsTree)
    (e : (G.coTree (starGraph v)).edgeSet) :
    cycleIntersectionNumber G (starGraph v) (treeCycleOfEdge hTG (isTree_starGraph v) e.2) ≤
      cycleIntersectionNumber G (edgeReplace (starGraph v) s(v, w) s(u, w))
        (treeCycleOfEdge hT_le hT (starReplaceCoTreeEquiv hTG huv hwv huw hGuw e).2) := by
  classical
  have hGv {x : V} (hx : x ≠ v) : G.Adj x v := hTG (starGraph_adj.mpr ⟨hx, .inr rfl⟩)
  have out {x y : V} {f : Sym2 V} (hf : f ∈ (hT.uniquePath x y).edges) :=
    (mem_edges_uniquePath_out_iff hT).mpr hf
  have nm {a b c : V} {S : Finset V} (hb : a ≠ b) (hc : a ≠ c) : s(b, c) ∉ S.image (s(a, ·)) :=
    fun m ↦ let ⟨_, _, h⟩ := Finset.mem_image.mp m; mk_left_ne (by simp [hb, hc]) h
  let φ := starReplaceCoTreeEquiv hTG huv hwv huw hGuw
  let Nu := ((G.neighborFinset u).erase v).erase w
  have hNu_card : Nu.card = G.degree u - 2 := card_erase2_neighbor hwv.symm (hGv huv) hGuw
  rcases e with ⟨e, he⟩
  by_cases he_eq : e = s(u, w)
  · subst he_eq; have hφ : (φ ⟨s(u, w), he⟩).1 = s(v, w) := by simp [φ, starReplaceCoTreeEquiv]
    have he_vw := (φ ⟨s(u, w), he⟩).2; rw [hφ] at he_vw
    have hp := starReplace_mem_edges_vw huv hwv huw hT
    have hle := card_fan2_le hT_le hT he_vw huw (.inl (Finset.notMem_erase _ _))
      (starReplace_fan_u huv huw hT (out hp.1) Finset.Subset.rfl
        fun _ _ ↦ mk_left_ne (by simp [huv, huw]))
      (starReplace_fan_w hwv huw hT (out hp.2.1) (Finset.erase_subset _ _)
        fun _ hx hE ↦ mk_left_ne_left (Finset.mem_erase.mp hx).1 (hE.trans Sym2.eq_swap))
    rw [(treeCycleOfEdge_inj hT_le hT _ he_vw).mpr hφ, cycleIntersectionNumber_starGraph_mk]
    rwa [hNu_card, card_erase2_neighbor huv hGuw.symm (hGv hwv)] at hle
  · have hφ : (φ ⟨e, he⟩).1 = e := by simp [φ, starReplaceCoTreeEquiv, he_eq]
    have he' := (φ ⟨e, he⟩).2; rw [hφ] at he'
    rw [(treeCycleOfEdge_inj hT_le hT _ he').mpr hφ]
    by_cases hu_in : u ∈ e
    · obtain ⟨k, rfl⟩ := Sym2.mem_iff_exists.mp hu_in
      obtain ⟨_, hkv, hku, hGuk⟩ := ne_center_star_coTree ((G.coTree _).mem_edgeSet.mp he)
      have hkw : k ≠ w := fun h ↦ he_eq (by rw [h])
      have hp := starReplace_mem_edges_other hT huv huw hkv hkw hku
      have hle := card_fan2_add_le hT_le hT he' hku (.inl (Finset.notMem_erase _ _))
        (Finset.disjoint_singleton_right.mpr <| Finset.notMem_union.mpr ⟨nm huw huv, nm hkw hkv⟩)
        (starReplace_fan_u huv huw hT (out hp.1) (Finset.erase_subset _ _)
          fun _ hx ↦ mk_left_ne_left (Finset.mem_erase.mp hx).1)
        (starReplace_fan_other hT hkv hku.symm hkw Sym2.eq_swap (out hp.2))
        (fun _ hm ↦ Finset.mem_singleton.mp hm ▸
          ⟨starReplace_coTree_mem_w hwv huw (hGv hwv) huv.symm, mk_left_ne
            (by simp [huw.symm, hkw.symm]), s(u, v), out hp.1,
            out (starReplace_mem_edges_vw huv hwv huw hT).2.2⟩)
      have hk : k ∈ Nu := by simp [Nu, hkw, hkv, hGuk]
      have : 1 ≤ G.degree u - 2 := hNu_card ▸ Finset.card_pos.mpr ⟨k, hk⟩
      rw [cycleIntersectionNumber_starGraph_mk]; rw [Finset.card_erase_of_mem hk, hNu_card,
        card_erase2_neighbor huv.symm (hGv hkv) hGuk.symm, Finset.card_singleton] at hle; omega
    · by_cases hw_in : w ∈ e
      · obtain ⟨h, rfl⟩ := Sym2.mem_iff_exists.mp hw_in
        obtain ⟨_, hhv, hhw, hGwh⟩ := ne_center_star_coTree ((G.coTree _).mem_edgeSet.mp he)
        have hhu : h ≠ u := fun h' ↦ hu_in (h' ▸ Sym2.mem_mk_right w h)
        have hp : s(w, u) ∈ (hT.uniquePath w h).edges ∧ s(h, v) ∈ (hT.uniquePath w h).edges := by
          rw [← hT.uniquePath_eq_of_isPath (p := .cons (starReplace_adj_uw v u w huw).symm
            (.cons (starReplace_adj_center v u w huv huw).symm
              (.cons (starReplace_adj_center v u w hhv hhw.symm) .nil)))
            (by simp [Walk.isPath_def, huw.symm, hhw, hwv, huv, hhu.symm, hhv.symm])]
          simp [Sym2.eq_swap]
        have hle := card_fan2_le hT_le hT he' hhw (.inl (Finset.notMem_erase _ _))
          (starReplace_fan_w hwv huw hT (out hp.1) (Finset.erase_subset _ _)
            fun _ hx ↦ mk_left_ne_left (Finset.mem_erase.mp hx).1)
          (starReplace_fan_other hT hhv hhu hhw.symm Sym2.eq_swap (out hp.2))
        rw [cycleIntersectionNumber_starGraph_mk]
        rwa [card_erase2_neighbor hhu.symm hGuw.symm hGwh,
          card_erase2_neighbor hwv.symm (hGv hhv) hGwh.symm] at hle
      · rw [cycleIntersectionNumber_starGraph_treeCycleOfEdge hTG he]
        obtain ⟨hhv, hkv, hhk, hGhk⟩ := ne_center_star_coTree (coTree_out_adj he)
        have nu {x} (hx : x ∈ e) : x ≠ u := fun h ↦ hu_in (h ▸ hx)
        have nw {x} (hx : x ∈ e) : x ≠ w := fun h ↦ hw_in (h ▸ hx)
        have hp := starReplace_mem_edges_other hT
          hhv (nw e.out_fst_mem) hkv (nw e.out_snd_mem) hhk
        have hle := card_fan2_le hT_le hT he' hhk (.inl (Finset.notMem_erase _ _))
          (starReplace_fan_other hT hhv (nu e.out_fst_mem) (nw e.out_fst_mem)
            e.mk_fst_out_snd_out hp.1)
          (starReplace_fan_other hT hkv (nu e.out_snd_mem) (nw e.out_snd_mem)
            (Sym2.eq_swap.trans e.mk_fst_out_snd_out) hp.2)
        rwa [card_erase2_neighbor hkv.symm (hGv hhv) hGhk,
          card_erase2_neighbor hhv.symm (hGv hkv) hGhk.symm] at hle

/-- Local minimum theorem: a star spanning tree is a local minimum of `treeIntersectionNumber`
in `spanningTreeGraph G`. -/
theorem isLocalMin_starGraph_spanningTreeGraph [Fintype V] {G : SimpleGraph V} {v : V}
    (hTG : starGraph v ≤ G) (T : G.SpanningTree)
    (hadj : (spanningTreeGraph G).Adj ⟨starGraph v, hTG, isTree_starGraph v⟩ T) :
    treeIntersectionNumber G (starGraph v) ≤ treeIntersectionNumber G T.toSimpleGraph := by
  classical
  obtain ⟨u, w, huv, hwv, huw, hGuw, hTeq⟩ := (adj_spanningTreeGraph_starGraph_iff hTG T).mp hadj
  rcases T with ⟨_, hT_le, hT⟩; dsimp only at hTeq ⊢; subst hTeq
  have hsum : 2 * treeIntersectionNumber G (starGraph v) ≤
      2 * treeIntersectionNumber G (edgeReplace (starGraph v) s(v, w) s(u, w)) := by
    rw [two_mul_treeIntersectionNumber, two_mul_treeIntersectionNumber,
      ← Finset.sum_coe_sort (treeCycles G _), ← Finset.sum_coe_sort (treeCycles G _),
      ← (treeCycleEquivCoTreeEdge hTG (isTree_starGraph v)).sum_comp,
      ← (treeCycleEquivCoTreeEdge hT_le hT).sum_comp,
      ← (starReplaceCoTreeEquiv hTG huv hwv huw hGuw).sum_comp]
    exact Finset.sum_le_sum fun e _ ↦ starReplace_chord_le hTG huv hwv huw hGuw hT_le hT e
  omega

/-- `IsStar` formulation of `isLocalMin_starGraph_spanningTreeGraph`. -/
theorem isLocalMin_isStar_spanningTreeGraph [Fintype V] {G : SimpleGraph V}
    (T_s T : G.SpanningTree) (hstar : T_s.toSimpleGraph.IsStar)
    (hadj : (spanningTreeGraph G).Adj T_s T) :
    treeIntersectionNumber G T_s.toSimpleGraph ≤ treeIntersectionNumber G T.toSimpleGraph := by
  obtain ⟨v, hv⟩ := isStar_iff.mp hstar; rcases T_s with ⟨_, hTs_le, _⟩
  dsimp only at hv ⊢; subst hv; exact isLocalMin_starGraph_spanningTreeGraph hTs_le T hadj

end LocalMinimum

/-! ### 4. Concrete Non-Complete Intended-Domain Witness on `Fin 5` -/

section Witness

/-- The 5-vertex wheel graph `W_4` on `Fin 5`: hub `0` joined to `{1, 2, 3, 4}` plus rim
4-cycle `1-2-3-4-1`. It is non-complete and admits `starGraph 0`. -/
def wheelFourGraph : SimpleGraph (Fin 5) :=
  starGraph 0 ⊔ fromEdgeSet ({s(1, 2), s(2, 3), s(3, 4), s(1, 4)} : Set (Sym2 (Fin 5)))

/-- Definitional unfolding of `wheelFourGraph`. -/
theorem wheelFourGraph_def : wheelFourGraph =
    starGraph 0 ⊔ fromEdgeSet ({s(1, 2), s(2, 3), s(3, 4), s(1, 4)} : Set (Sym2 (Fin 5))) := rfl

/-- Adjacency characterization for `wheelFourGraph`. -/
@[simp, grind =]
theorem wheelFourGraph_adj (x y : Fin 5) : wheelFourGraph.Adj x y ↔
    (x ≠ y ∧ (x = 0 ∨ y = 0)) ∨ (x ≠ y ∧ (s(x, y) = s(1, 2) ∨ s(x, y) = s(2, 3) ∨
      s(x, y) = s(3, 4) ∨ s(x, y) = s(1, 4))) := by
  rw [wheelFourGraph_def, sup_adj, starGraph_adj, fromEdgeSet_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private local instance instDecidableRelWheelFourGraphAdj : DecidableRel wheelFourGraph.Adj :=
  fun x y ↦ decidable_of_iff _ (wheelFourGraph_adj x y).symm

/-- Non-complete intended-domain witness on `Fin 5`: `starGraph 0 ≤ wheelFourGraph`,
`wheelFourGraph ≠ ⊤`, `T_nb` is a neighbor in `spanningTreeGraph wheelFourGraph`, and
`treeIntersectionNumber wheelFourGraph (starGraph 0) = 4 ≤ treeIntersectionNumber ... T_nb`. -/
theorem wheelFourGraph_star_localMin_witness :
    ∃ (h0 : starGraph (0 : Fin 5) ≤ wheelFourGraph) (T_nb : wheelFourGraph.SpanningTree),
      wheelFourGraph ≠ ⊤ ∧
      (spanningTreeGraph wheelFourGraph).Adj ⟨starGraph 0, h0, isTree_starGraph 0⟩ T_nb ∧
      treeIntersectionNumber wheelFourGraph (starGraph 0) = 4 ∧
      treeIntersectionNumber wheelFourGraph (starGraph 0) ≤
        treeIntersectionNumber wheelFourGraph T_nb.toSimpleGraph := by
  have h0 : starGraph (0 : Fin 5) ≤ wheelFourGraph := le_sup_left
  let T_nb : wheelFourGraph.SpanningTree := ⟨edgeReplace (starGraph 0) s(0, 2) s(1, 2),
    fun x y h ↦ let ⟨h1, h2⟩ := (edgeReplace_adj _ _ _ _ _).mp h
      h2.elim (fun ⟨hs, _⟩ ↦ h0 hs) fun hE ↦ (wheelFourGraph_adj x y).mpr (.inr ⟨h1, .inl hE⟩),
    isTree_edgeReplace_starGraph (by decide) (by decide) (by decide)⟩
  have hadj := (adj_spanningTreeGraph_starGraph_iff h0 T_nb).mpr
    ⟨1, 2, by decide, by decide, by decide, by decide, rfl⟩
  have h8 : 2 * treeIntersectionNumber wheelFourGraph (starGraph 0) = 8 := by
    rw [two_mul_treeIntersectionNumber_starGraph h0]; decide
  exact ⟨h0, T_nb, fun h ↦ (by decide : ¬ wheelFourGraph.Adj 1 3) (h ▸ by decide),
    hadj, by omega, isLocalMin_starGraph_spanningTreeGraph h0 T_nb hadj⟩

end Witness
end Papers.arxiv_2102_13193
end

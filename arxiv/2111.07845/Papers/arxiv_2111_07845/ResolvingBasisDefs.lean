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

public import Papers.arxiv_2111_07845.FeedbackProjections

import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Component Basis Sets `S_H` and Global Candidate Resolving Set `S`

Defines the attachment vertex sets, clean terminal vertices, clean terminal bases, Type `B_1*` and
Type `C` endpoint-path refinements, component basis sets `compBasisSH`, their union
`compBasisUnion`, and the global candidate resolving set `resolvingSetS` (`M ∪ P ∪ ⋃_H S_H`) from
Section 3.1 of Bousquet, Deschamps, Parreau, and Pelayo (`arXiv:2111.07845v2`,
`main.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_07845.compAttachSet`, `Papers.arxiv_2111_07845.IsCleanTerminal`,
  `Papers.arxiv_2111_07845.cleanTerminalBasis`
* `Papers.arxiv_2111_07845.IsTypeB1Star`, `Papers.arxiv_2111_07845.IsTypeCEndpointPath`,
  `Papers.arxiv_2111_07845.farEndpoint`, `Papers.arxiv_2111_07845.typeCEndpointRep`
* `Papers.arxiv_2111_07845.compBasisSH`, `Papers.arxiv_2111_07845.compBasisUnion`,
  `Papers.arxiv_2111_07845.resolvingSetS`

## Source correspondence

* `main.tex`: construction of `S_H'`, Types `B_1` / `B_2`, `S_H`,
  and `S = M ∪ P ∪ ⋃_H S_H` (lines 480–508), and component cardinality ingredients (lines
  686–707).
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Attachment Sets, Ambient Degree Bridge, and Clean Terminal Bases -/

section CleanTerminals

variable {V : Type*} [Fintype V]

/-- Decidable adjacency on `compGraph H` inherited from `G`. -/
scoped instance instDecidableRelCompGraphAdj {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    DecidableRel (compGraph H).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (G.Adj a.1 b.1))

/-- Finiteness of `compVerts H` inherited from `[Fintype V]`. -/
noncomputable scoped instance instFintypeCompVerts {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    Fintype (compVerts H) :=
  Set.Finite.fintype (Set.toFinite (compVerts H))

/-- Classical decidability of `IsExteriorMajorVertex G` inside the paper namespace. -/
noncomputable scoped instance instDecidablePredIsExteriorMajorVertex
    (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsExteriorMajorVertex G) :=
  Classical.decPred _

/-- Finiteness of connected components of `G \ M` inherited from `[Fintype V]`. -/
noncomputable scoped instance instFintypeCompCC {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber} :
    Fintype ((G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) := by
  classical exact inferInstance

/-- Vertices of `compVerts H` adjacent in `G` to at least one vertex of `junctionSetM hG hc`. -/
def compAttachSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Set (compVerts H) :=
  {u : compVerts H | ∃ m ∈ junctionSetM hG hc, G.Adj u.1 m}

/-- Definitional expansion of `compAttachSet`. -/
theorem compAttachSet_def {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    compAttachSet H = {u : compVerts H | ∃ m ∈ junctionSetM hG hc, G.Adj u.1 m} := by rfl

/-- Membership characterization for `compAttachSet H`. -/
@[simp] theorem mem_compAttachSet_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {u : compVerts H} :
    u ∈ compAttachSet H ↔ ∃ m ∈ junctionSetM hG hc, G.Adj u.1 m := by rfl

/-- Every Type C component has a unique vertex in `compAttachSet H`. -/
theorem existsUnique_mem_compAttachSet_of_isTypeCComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hC : IsTypeCComp H) :
    ∃! x : compVerts H, x ∈ compAttachSet H := by
  obtain ⟨x₀, hx₀H, hx₀_uniq⟩ := hC
  obtain ⟨e, he⟩ := Finset.card_pos.mp (one_le_card_compBoundaryEdges H)
  obtain ⟨u₀, hu₀H, m₀, hm₀M, hu₀m₀, -⟩ := mem_compBoundaryEdges_iff.mp he
  have hu₀_eq : u₀ = x₀ := hx₀_uniq u₀ hu₀H m₀ hm₀M hu₀m₀
  exact ⟨⟨x₀, hx₀H⟩, ⟨m₀, hm₀M, hu₀_eq ▸ hu₀m₀⟩,
    fun u ⟨m, hmM, hum⟩ ↦ Subtype.ext (hx₀_uniq u.1 u.2 m hmM hum)⟩

/-- The unique attachment vertex in `compVerts H` of a Type C component `H`. -/
noncomputable def typeCAttach {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC : IsTypeCComp H) : compVerts H :=
  (existsUnique_mem_compAttachSet_of_isTypeCComp hC).choose

/-- `typeCAttach hC` belongs to `compAttachSet H`. -/
theorem typeCAttach_mem_compAttachSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hC : IsTypeCComp H) :
    typeCAttach hC ∈ compAttachSet H :=
  (existsUnique_mem_compAttachSet_of_isTypeCComp hC).choose_spec.1

/-- Any attachment vertex of a Type C component equals `typeCAttach hC`. -/
theorem eq_typeCAttach_of_mem_compAttachSet {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hC : IsTypeCComp H)
    {u : compVerts H} (hu : u ∈ compAttachSet H) : u = typeCAttach hC :=
  (existsUnique_mem_compAttachSet_of_isTypeCComp hC).choose_spec.2 u hu

/-- A vertex `u : compVerts H` is a *clean terminal vertex* of `v : compVerts H` if
`IsTerminalOf (compGraph H) u v` holds and no vertex `w ≠ v` on `terminalPath _ huv` belongs to
`compAttachSet H`. -/
def IsCleanTerminal {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent)
    (u v : compVerts H) : Prop :=
  ∃ huv : IsTerminalOf (compGraph H) u v,
    ∀ w ∈ (terminalPath (isTree_compGraph H).connected huv).support, w ≠ v → w ∉ compAttachSet H

/-- Definitional expansion of `IsCleanTerminal`. -/
theorem isCleanTerminal_def {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) (u v : compVerts H) :
    IsCleanTerminal H u v ↔ ∃ huv : IsTerminalOf (compGraph H) u v,
      ∀ w ∈ (terminalPath (isTree_compGraph H).connected huv).support,
        w ≠ v → w ∉ compAttachSet H := by rfl

/-- Characterization of `IsCleanTerminal`. -/
@[simp] theorem isCleanTerminal_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {u v : compVerts H} :
    IsCleanTerminal H u v ↔ ∃ huv : IsTerminalOf (compGraph H) u v,
      ∀ w ∈ (terminalPath (isTree_compGraph H).connected huv).support,
        w ≠ v → w ∉ compAttachSet H := by rfl

/-- Every clean terminal vertex of `v` in `H` is a terminal vertex of `v` in `compGraph H`. -/
theorem IsCleanTerminal.isTerminalOf {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {u v : compVerts H}
    (h : IsCleanTerminal H u v) : IsTerminalOf (compGraph H) u v := h.1

private noncomputable def cleanTerms {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent)
    (v : compVerts H) : Finset (compVerts H) := by
  classical exact Finset.univ.filter (fun u ↦ IsCleanTerminal H u v)

private noncomputable def cleanSlice {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent)
    (v : compVerts H) : Finset (compVerts H) := by
  classical
  exact if h : 2 ≤ (cleanTerms H v).card then
    (cleanTerms H v).erase (Finset.card_pos.mp (by omega : 0 < (cleanTerms H v).card)).choose
  else ∅

private lemma cleanSlice_subset_cleanTerms {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) (v : compVerts H) :
    cleanSlice H v ⊆ cleanTerms H v := by
  classical
  dsimp [cleanSlice]; split_ifs
  · exact Finset.erase_subset _ (cleanTerms H v)
  · exact Finset.empty_subset _

/-- Clean terminal basis of `compGraph H`: for each major vertex `v` of `compGraph H` with at
least two clean terminal vertices, omits one chosen clean terminal vertex and includes all other
clean terminal vertices of `v`, mapped into `Finset V`. -/
noncomputable def cleanTerminalBasis {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Finset V := by
  classical
  exact ((Finset.univ.filter (IsMajorVertex (compGraph H))).biUnion (cleanSlice H)).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Every vertex of `cleanTerminalBasis H` belongs to `compVerts H`. -/
theorem cleanTerminalBasis_subset_compVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    (cleanTerminalBasis H : Set V) ⊆ compVerts H := by
  classical
  intro x hx; obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx); exact u.2

/-- Every vertex in `cleanTerminalBasis H` is a clean terminal vertex in `H`. -/
theorem exists_isCleanTerminal_of_mem_cleanTerminalBasis {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {x : V}
    (hx : x ∈ cleanTerminalBasis H) :
    ∃ u v : compVerts H, u.1 = x ∧ IsCleanTerminal H u v := by
  classical
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨v, -, hus⟩ := Finset.mem_biUnion.mp hu
  have hmem := cleanSlice_subset_cleanTerms H v hus
  dsimp [cleanTerms] at hmem
  exact ⟨u, v, rfl, (Finset.mem_filter.mp hmem).2⟩

/-- At most one clean terminal vertex of any `v : compVerts H` is omitted from
`cleanTerminalBasis H`. -/
theorem eq_of_isCleanTerminal_of_notMem_cleanTerminalBasis {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {u₁ u₂ v : compVerts H}
    (h₁ : IsCleanTerminal H u₁ v) (h₂ : IsCleanTerminal H u₂ v)
    (hn₁ : u₁.1 ∉ cleanTerminalBasis H) (hn₂ : u₂.1 ∉ cleanTerminalBasis H) : u₁ = u₂ := by
  classical
  have hvM : v ∈ Finset.univ.filter (IsMajorVertex (compGraph H)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, h₁.isTerminalOf.isMajorVertex⟩
  have hm₁ : u₁ ∈ cleanTerms H v := by
    dsimp [cleanTerms]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₁, h₁⟩
  have hm₂ : u₂ ∈ cleanTerms H v := by
    dsimp [cleanTerms]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ u₂, h₂⟩
  have hnot_sl : ∀ {u : compVerts H}, u.1 ∉ cleanTerminalBasis H → u ∉ cleanSlice H v :=
    fun {u} hnu hs ↦ hnu (by
      dsimp [cleanTerminalBasis]
      exact Finset.mem_map.mpr ⟨u, Finset.mem_biUnion.mpr ⟨v, hvM, hs⟩, rfl⟩)
  have hs₁ := hnot_sl hn₁; have hs₂ := hnot_sl hn₂
  dsimp [cleanSlice] at hs₁ hs₂; split_ifs at hs₁ hs₂ with hcard2
  · have heq : ∀ {u}, u ∈ cleanTerms H v →
        u ∉ (cleanTerms H v).erase
          (Finset.card_pos.mp (by omega : 0 < (cleanTerms H v).card)).choose →
        u = (Finset.card_pos.mp (by omega : 0 < (cleanTerms H v).card)).choose :=
      fun {u} hm hs ↦ by by_contra hne; exact hs (Finset.mem_erase.mpr ⟨hne, hm⟩)
    exact (heq hm₁ hs₁).trans (heq hm₂ hs₂).symm
  · exact Finset.card_le_one.mp (by omega : (cleanTerms H v).card ≤ 1) u₁ hm₁ u₂ hm₂

/-- Exact cardinality formula for `cleanTerminalBasis H`. -/
theorem card_cleanTerminalBasis_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    (cleanTerminalBasis H).card =
      ∑ v ∈ Finset.univ.filter (IsMajorVertex (compGraph H)),
        (({u : compVerts H | IsCleanTerminal H u v}).ncard - 1) := by
  classical
  have hct : ∀ u v, u ∈ cleanTerms H v ↔ IsCleanTerminal H u v := fun u v ↦ by
    dsimp [cleanTerms]; simp
  have hdisj : ((Finset.univ.filter (IsMajorVertex (compGraph H)) : Finset (compVerts H)) :
      Set (compVerts H)).PairwiseDisjoint (cleanSlice H) := fun v₁ _ v₂ _ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (IsTerminalOf.unique
      ((hct u v₁).mp (cleanSlice_subset_cleanTerms H v₁ hu₁)).isTerminalOf
      ((hct u v₂).mp (cleanSlice_subset_cleanTerms H v₂ hu₂)).isTerminalOf)
  dsimp [cleanTerminalBasis]; rw [Finset.card_map, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hnc : (cleanTerms H v).card = ({u : compVerts H | IsCleanTerminal H u v}).ncard := by
    rw [show ({u : compVerts H | IsCleanTerminal H u v} : Set (compVerts H)) =
      ((cleanTerms H v : Finset (compVerts H)) : Set (compVerts H)) by ext u; simp [hct],
      Set.ncard_coe_finset]
  rw [← hnc]; dsimp [cleanSlice]; split_ifs with h
  · exact Finset.card_erase_of_mem
      (Finset.card_pos.mp (by omega : 0 < (cleanTerms H v).card)).choose_spec
  · simp only [Finset.card_empty]; omega

/-- Any branch `T.bridgeReachSet c v` off an edge `T.Adj v c` in a finite tree `T` contains a
degree-1 vertex `u` whose unique path to `v` stays inside `T.bridgeReachSet c v ∪ {v}` with
degree-2 internal vertices when `T.bridgeReachSet c v` contains no major vertex. -/
theorem exists_deg_one_path_in_branch {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) {v c : W} (hvc : T.Adj v c) :
    ∃ u ∈ T.bridgeReachSet c v, T.degree u = 1 ∧
      ∀ y ∈ (hT.uniquePath u v).support, y ≠ v → y ∈ T.bridgeReachSet c v ∧
        (y ≠ u → (∀ w ∈ T.bridgeReachSet c v, ¬ IsMajorVertex T w) → T.degree y = 2) := by
  classical
  have hbr : T.IsBridge s(c, v) :=
    (isBridge_iff_forall_cycle_notMem hvc.symm).mpr fun _ cy hcy ↦ (hT.isAcyclic cy hcy).elim
  obtain ⟨u, huB, humax⟩ := (Finset.univ.filter (· ∈ T.bridgeReachSet c v)).exists_max_image
    (T.dist v) ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, T.self_mem_bridgeReachSet c v⟩⟩
  have hu_mem : u ∈ T.bridgeReachSet c v := (Finset.mem_filter.mp huB).2
  have huv : u ≠ v := fun h ↦ hbr.notMem_bridgeReachSet (h ▸ hu_mem)
  let p := hT.uniquePath v u; have hp : p.IsPath := hT.uniquePath_isPath v u
  have hadj_up : T.Adj u p.penultimate := (p.adj_penultimate (Walk.not_nil_of_ne huv.symm)).symm
  have hdeg1 : T.degree u = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨p.penultimate, hadj_up, fun w hwu ↦ ?_⟩
    by_contra hne_p
    have hw_not_supp : w ∉ p.support := fun hws ↦ hne_p (Eq.symm (by
      have hr_path : (Walk.cons hwu.symm Walk.nil).IsPath :=
        (Walk.cons_isPath_iff hwu.symm Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [hwu.ne.symm]⟩
      have hdrop_eq : p.dropUntil w hws = Walk.cons hwu.symm Walk.nil :=
        (hT.uniquePath_eq_of_isPath (hp.dropUntil hws)).trans
          (hT.uniquePath_eq_of_isPath hr_path).symm
      let t := p.takeUntil w hws
      have hspec : t.append (Walk.cons hwu.symm Walk.nil) = p := by
        dsimp [t]; simpa [hdrop_eq] using Walk.take_spec p hws
      have hlen : p.length - 1 = t.length := by
        have := congrArg Walk.length hspec; rw [Walk.length_append] at this; simp at this; omega
      dsimp [Walk.penultimate]; rw [hlen, ← hspec, Walk.getVert_append]; simp [t]))
    let pw : T.Walk v w := p.append (Walk.cons hwu Walk.nil)
    have hpw : pw.IsPath := by
      rw [← Walk.isPath_reverse_iff]; dsimp [pw]; rw [Walk.reverse_append]
      simpa using (Walk.cons_isPath_iff hwu.symm p.reverse).mpr
        ⟨hp.reverse, by simpa using hw_not_supp⟩
    have hdist_vw : T.dist v w = T.dist v u + 1 := by
      rw [← hT.uniquePath_length_eq_dist v w, ← hT.uniquePath_eq_of_isPath hpw,
        Walk.length_append, hT.uniquePath_length_eq_dist v u]; simp
    have hex_ne : s(u, w) ≠ s(c, v) := fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · simp at hdist_vw
      · exact huv rfl
    have := humax w (Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, (hwu.mem_bridgeReachSet_iff hex_ne).mp hu_mem⟩); omega
  refine ⟨u, hu_mem, hdeg1, fun y hy hyv ↦ ?_⟩
  rw [← hT.uniquePath_reverse v u, Walk.support_reverse, List.mem_reverse] at hy
  have hy_mem : y ∈ T.bridgeReachSet c v := by
    by_contra hy_not
    have hy_vc := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr y).mpr hy_not
    have hd1 := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr) hy_vc hu_mem
    have hd0 := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr)
      (T.self_mem_bridgeReachSet v c) hu_mem
    have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hy
    simp only [SimpleGraph.dist_self, zero_add] at hd0
    have := hT.connected.pos_dist_of_ne hyv.symm; omega
  refine ⟨hy_mem, fun hyu hno_maj ↦ ?_⟩
  obtain ⟨q₁, q₂, _, _, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hy
  have ha1 : T.Adj y q₁.penultimate := (q₁.adj_penultimate (Walk.not_nil_of_ne hyv.symm)).symm
  have ha2 : T.Adj y q₂.snd := q₂.adj_snd (Walk.not_nil_of_ne hyu)
  have hne12 : q₁.penultimate ≠ q₂.snd := fun heq ↦
    (hp_eq ▸ hp).ne_of_mem_support_of_append (T.ne_of_adj ha1).symm
      (q₁.getVert_mem_support _) (heq ▸ q₂.getVert_mem_support 1) rfl
  have hge2 : 2 ≤ T.degree y := by
    rw [← card_neighborFinset_eq_degree]
    refine (Finset.card_pair hne12).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset]
    rcases hz with rfl | rfl <;> assumption
  have hlt3 := hno_maj y hy_mem; rw [isMajorVertex_iff] at hlt3; omega

end CleanTerminals

/-! ### 2. Type `B_1*`, Type `C` Endpoint Paths, `compBasisSH`, and `resolvingSetS` -/

section ComponentBasesAndResolvingSetS

variable {V : Type*} [Fintype V]

/-- Refinement predicate `IsTypeB1Star H` for non-path Type B components whose two attachment
branches in `compGraph H` sit on distinct terminal paths whose major vertices have enough
terminal degree to prescribe both terminal vertices into a metric basis of cardinality
`lowerBoundL (compGraph H)`. -/
def IsTypeB1Star {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Prop :=
  IsTypeBComp H ∧ ¬ IsPathGraph (compGraph H) ∧
    ∃ x ∈ compAttachSet H, ∃ y ∈ compAttachSet H, x ≠ y ∧
      ∃ (tx vx ty vy : compVerts H) (htx : IsTerminalOf (compGraph H) tx vx)
        (hty : IsTerminalOf (compGraph H) ty vy), tx ≠ ty ∧
        x ∈ (terminalPath (isTree_compGraph H).connected htx).support ∧ x ≠ vx ∧
        y ∈ (terminalPath (isTree_compGraph H).connected hty).support ∧ y ≠ vy ∧
        (vx = vy → 3 ≤ terminalDegree (compGraph H) vx) ∧
        (vx ≠ vy → 2 ≤ terminalDegree (compGraph H) vx ∧ 2 ≤ terminalDegree (compGraph H) vy)

/-- Definitional expansion of `IsTypeB1Star`. -/
theorem isTypeB1Star_def {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    IsTypeB1Star H ↔ IsTypeBComp H ∧ ¬ IsPathGraph (compGraph H) ∧
      ∃ x ∈ compAttachSet H, ∃ y ∈ compAttachSet H, x ≠ y ∧
        ∃ (tx vx ty vy : compVerts H) (htx : IsTerminalOf (compGraph H) tx vx)
          (hty : IsTerminalOf (compGraph H) ty vy), tx ≠ ty ∧
          x ∈ (terminalPath (isTree_compGraph H).connected htx).support ∧ x ≠ vx ∧
          y ∈ (terminalPath (isTree_compGraph H).connected hty).support ∧ y ≠ vy ∧
          (vx = vy → 3 ≤ terminalDegree (compGraph H) vx) ∧
          (vx ≠ vy →
            2 ≤ terminalDegree (compGraph H) vx ∧ 2 ≤ terminalDegree (compGraph H) vy) := by rfl

/-- Underlying `IsTypeBComp H` witness of `IsTypeB1Star H`. -/
theorem IsTypeB1Star.isTypeBComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (h : IsTypeB1Star H) : IsTypeBComp H := h.1

/-- Underlying `¬ IsPathGraph (compGraph H)` witness of `IsTypeB1Star H`. -/
theorem IsTypeB1Star.not_isPathGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (h : IsTypeB1Star H) : ¬ IsPathGraph (compGraph H) := h.2.1

/-- Predicate `IsTypeCEndpointPath H` for Type C components `H` where `compGraph H` is a path
graph and the unique attachment vertex `typeCAttach hC` is an endpoint (`degree ≤ 1`). -/
def IsTypeCEndpointPath {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Prop :=
  ∃ hC : IsTypeCComp H, IsPathGraph (compGraph H) ∧ (compGraph H).degree (typeCAttach hC) ≤ 1

/-- Definitional expansion of `IsTypeCEndpointPath`. -/
theorem isTypeCEndpointPath_def {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    IsTypeCEndpointPath H ↔ ∃ hC : IsTypeCComp H,
      IsPathGraph (compGraph H) ∧ (compGraph H).degree (typeCAttach hC) ≤ 1 := by rfl

/-- Underlying `IsTypeCComp H` witness of `IsTypeCEndpointPath H`. -/
theorem IsTypeCEndpointPath.isTypeCComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (h : IsTypeCEndpointPath H) : IsTypeCComp H := h.choose

/-- Underlying `IsPathGraph (compGraph H)` witness of `IsTypeCEndpointPath H`. -/
theorem IsTypeCEndpointPath.isPathGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (h : IsTypeCEndpointPath H) : IsPathGraph (compGraph H) := h.choose_spec.1

/-- On any finite path graph `T` and degree-1 vertex `x`, there is a unique vertex `e ≠ x` of
degree `1` in `T`. -/
theorem existsUnique_other_deg_one_of_isPathGraph {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] (hP : IsPathGraph T) {x : W} (hx : T.degree x = 1) :
    ∃! e : W, e ≠ x ∧ T.degree e = 1 := by
  have hT : T.IsTree := hP.isTree
  have hdeg_le2 := ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hT.isAcyclic).mp hP).2
  obtain ⟨c, hxc, hc_uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  obtain ⟨e, he_in, he_deg1, hpath_prop⟩ := exists_deg_one_path_in_branch hT hxc
  have hbr : T.IsBridge s(c, x) :=
    (isBridge_iff_forall_cycle_notMem hxc.symm).mpr fun _ cy hcy ↦ (hT.isAcyclic cy hcy).elim
  have hex_ne : e ≠ x := fun h ↦ hbr.notMem_bridgeReachSet (h ▸ he_in)
  refine ⟨e, ⟨hex_ne, he_deg1⟩, fun z ⟨hzx, hz1⟩ ↦ ?_⟩
  have hno_maj : ∀ w ∈ T.bridgeReachSet c x, ¬ IsMajorVertex T w := fun w _ hwm ↦ by
    have := hdeg_le2 w; have := hwm.three_le_degree; omega
  let p := hT.uniquePath e x; have hp : p.IsPath := hT.uniquePath_isPath e x
  have hdeg2_int : ∀ y ∈ p.support, y ≠ e → y ≠ x → T.degree y = 2 :=
    fun y hy hye hyx ↦ (hpath_prop y hy hyx).2 hye hno_maj
  let q := hT.uniquePath e z; have hq : q.IsPath := hT.uniquePath_isPath e z
  rcases path_prefix_or_passes_end_of_degTwo_path hp he_deg1 hdeg2_int hq with
    ⟨_, hzeq⟩ | ⟨hlt, _, _⟩
  · by_contra hze; have := hdeg2_int z (hzeq ▸ p.getVert_mem_support _) hze hzx; omega
  · exfalso
    have hqx : q.getVert p.length = x :=
      (getVert_eq_of_degTwo_path hp he_deg1 hdeg2_int hq le_rfl hlt.le).trans p.getVert_length
    have hp_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hex_ne)
    have hq_prev : q.getVert (p.length - 1) = p.penultimate :=
      getVert_eq_of_degTwo_path hp he_deg1 hdeg2_int hq (by omega) (by omega)
    have hadj1 : T.Adj x p.penultimate := (p.adj_penultimate (Walk.not_nil_of_ne hex_ne)).symm
    have hadj2 : T.Adj x (q.getVert (p.length + 1)) := by
      have h := q.adj_getVert_succ hlt; rwa [hqx] at h
    have heq_nb : p.penultimate = q.getVert (p.length + 1) :=
      (hc_uniq _ hadj1).trans (hc_uniq _ hadj2).symm
    have := hq.getVert_injOn (by simp; omega) (by simp; omega) (hq_prev.trans heq_nb); omega

/-- The endpoint of the path `compGraph H` opposite `typeCAttach hEnd.isTypeCComp`: equals
`typeCAttach hEnd.isTypeCComp` if `compGraph H` is a singleton, and the unique degree-1 vertex
`e ≠ typeCAttach hEnd.isTypeCComp` otherwise. -/
noncomputable def farEndpoint {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hEnd : IsTypeCEndpointPath H) : compVerts H :=
  if h : (compGraph H).degree (typeCAttach hEnd.isTypeCComp) = 1 then
    (existsUnique_other_deg_one_of_isPathGraph hEnd.isPathGraph h).choose
  else typeCAttach hEnd.isTypeCComp

/-- Specification of `farEndpoint hEnd` in the singleton (`degree = 0`) and non-singleton
(`degree = 1`) cases. -/
theorem farEndpoint_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hEnd : IsTypeCEndpointPath H) :
    ((compGraph H).degree (typeCAttach hEnd.isTypeCComp) = 0 ∧
        farEndpoint hEnd = typeCAttach hEnd.isTypeCComp) ∨
      ((compGraph H).degree (typeCAttach hEnd.isTypeCComp) = 1 ∧
        farEndpoint hEnd ≠ typeCAttach hEnd.isTypeCComp ∧
        (compGraph H).degree (farEndpoint hEnd) = 1) := by
  have hle1 : (compGraph H).degree (typeCAttach hEnd.isTypeCComp) ≤ 1 := hEnd.choose_spec.2
  by_cases h1 : (compGraph H).degree (typeCAttach hEnd.isTypeCComp) = 1
  · have hfe : farEndpoint hEnd =
        (existsUnique_other_deg_one_of_isPathGraph hEnd.isPathGraph h1).choose := by
      dsimp only [farEndpoint]; split_ifs; rfl
    obtain ⟨⟨hne, hdeg1⟩, -⟩ :=
      (existsUnique_other_deg_one_of_isPathGraph hEnd.isPathGraph h1).choose_spec
    exact Or.inr ⟨h1, hfe ▸ hne, hfe ▸ hdeg1⟩
  · have hfe : farEndpoint hEnd = typeCAttach hEnd.isTypeCComp := by
      dsimp only [farEndpoint]; split_ifs; rfl
    exact Or.inl ⟨by omega, hfe⟩

/-- Distinguished representative `H_0(B)` for each nonempty equivalence class
`{H' | IsTypeCEndpointPath H' ∧ compBorderM H' = B}`. -/
noncomputable def typeCEndpointRep {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber} (B : Finset V)
    (hne : ∃ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
      IsTypeCEndpointPath H' ∧ compBorderM H' = B) :
    (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent :=
  hne.choose

/-- Specification of `typeCEndpointRep B hne`. -/
theorem typeCEndpointRep_spec {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber} (B : Finset V)
    (hne : ∃ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
      IsTypeCEndpointPath H' ∧ compBorderM H' = B) :
    IsTypeCEndpointPath (typeCEndpointRep B hne) ∧
      compBorderM (typeCEndpointRep B hne) = B :=
  hne.choose_spec

private lemma exists_deg_one_of_degree_eq_two {W : Type*} [Fintype W]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hP : IsPathGraph T) {x : W} (hx : T.degree x = 2) :
    ∃ e : W, T.degree e = 1 := by
  have hpos : 0 < (T.neighborFinset x).card := by rw [card_neighborFinset_eq_degree, hx]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  obtain ⟨e, -, he1, -⟩ :=
    exists_deg_one_path_in_branch hP.isTree ((mem_neighborFinset _ x c).mp hc)
  exact ⟨e, he1⟩

private def typeBPathSpec {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (t : compVerts H) : Prop :=
  (compGraph H).degree t = 1 ∧ compProj (Or.inr hB) t ∈ compAttachSet H ∧
    compProj (Or.inr hB) t ≠ compMidpoint (Or.inr hB)

private def typeB1StarSpec {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (S' : Finset (compVerts H)) (t_keep t_drop : compVerts H) : Prop :=
  t_keep ∈ S' ∧ t_drop ∈ S' ∧ t_keep ≠ t_drop ∧ S'.card = lowerBoundL (compGraph H) ∧
    (compGraph H).IsMetricGenerator (S' : Set (compVerts H)) ∧
    compProj (Or.inr hB) t_keep ∈ compAttachSet H ∧
    compProj (Or.inr hB) t_keep ≠ compMidpoint (Or.inr hB) ∧
    compProj (Or.inr hB) t_drop ∈ compAttachSet H

/-- Component resolving basis modification `compBasisSH H` (`S_H : Finset V`) for each connected
component `H` of `G \ M`. -/
noncomputable def compBasisSH {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Finset V := by
  classical
  exact if _ : IsTypeAComp H then
    if IsPathGraph (compGraph H) then ∅ else cleanTerminalBasis H
  else if hB : IsTypeBComp H then
    if hP : IsPathGraph (compGraph H) then
      if hex : ∃ t : compVerts H, typeBPathSpec hB t then {hex.choose.1} else ∅
    else if _ : IsTypeB1Star H then
      if hex : ∃ (S' : Finset (compVerts H)) (t_keep t_drop : compVerts H),
          typeB1StarSpec hB S' t_keep t_drop then
        (hex.choose.erase hex.choose_spec.choose_spec.choose).map
          ⟨Subtype.val, Subtype.val_injective⟩
      else ∅
    else
      (isTree_exists_finset_card_eq_lowerBoundL_terminal (isTree_compGraph H) hP).choose.map
        ⟨Subtype.val, Subtype.val_injective⟩
  else
    let hC : IsTypeCComp H :=
      (trichotomy_compType H).resolve_left ‹¬ IsTypeAComp H› |>.resolve_left hB
    if hP : IsPathGraph (compGraph H) then
      if hEnd : IsTypeCEndpointPath H then
        if H = typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩ then ∅
        else {(farEndpoint hEnd).1}
      else
        have hdeg2 : (compGraph H).degree (typeCAttach hC) = 2 := by
          have hle2 := ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic
            (isTree_compGraph H).isAcyclic).mp hP).2 (typeCAttach hC)
          have hgt1 : ¬ (compGraph H).degree (typeCAttach hC) ≤ 1 := fun h1 ↦ hEnd ⟨hC, hP, h1⟩
          omega
        {(exists_deg_one_of_degree_eq_two hP hdeg2).choose.1}
    else
      cleanTerminalBasis H

/-- On a path Type A component `H`, `compBasisSH H = ∅`. -/
theorem compBasisSH_of_isTypeAComp_of_isPathGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hA : IsTypeAComp H) (hP : IsPathGraph (compGraph H)) : compBasisSH H = ∅ := by
  classical dsimp only [compBasisSH]; split_ifs; rfl

/-- On a non-path Type A component `H`, `compBasisSH H = cleanTerminalBasis H`. -/
theorem compBasisSH_of_isTypeAComp_of_not_isPathGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hA : IsTypeAComp H) (hnp : ¬ IsPathGraph (compGraph H)) :
    compBasisSH H = cleanTerminalBasis H := by
  classical dsimp only [compBasisSH]; split_ifs; rfl

/-- Auxiliary branch reduction of `compBasisSH H` on a path Type B component `H`. -/
theorem compBasisSH_of_isTypeBComp_of_isPathGraph_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hP : IsPathGraph (compGraph H))
    (hex : ∃ t : compVerts H, (compGraph H).degree t = 1 ∧
      compProj (Or.inr hB) t ∈ compAttachSet H ∧
      compProj (Or.inr hB) t ≠ compMidpoint (Or.inr hB)) :
    ∃ t : compVerts H, (compGraph H).degree t = 1 ∧
      compProj (Or.inr hB) t ∈ compAttachSet H ∧
      compProj (Or.inr hB) t ≠ compMidpoint (Or.inr hB) ∧ compBasisSH H = {t.1} := by
  classical
  have hnA : ¬ IsTypeAComp H := fun hA ↦ not_isTypeAComp_and_isTypeBComp H ⟨hA, hB⟩
  have hex' : ∃ t : compVerts H, typeBPathSpec hB t := hex
  obtain ⟨h1, h2, h3⟩ := hex'.choose_spec
  refine ⟨hex'.choose, h1, h2, h3, ?_⟩
  dsimp only [compBasisSH]; split_ifs; rfl

/-- Auxiliary branch reduction of `compBasisSH H` when `IsTypeB1Star H` holds. -/
theorem compBasisSH_of_isTypeB1Star_aux {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hB1 : IsTypeB1Star H)
    (hex : ∃ (S' : Finset (compVerts H)) (t_keep t_drop : compVerts H),
      t_keep ∈ S' ∧ t_drop ∈ S' ∧ t_keep ≠ t_drop ∧ S'.card = lowerBoundL (compGraph H) ∧
      (compGraph H).IsMetricGenerator (S' : Set (compVerts H)) ∧
      compProj (Or.inr hB1.isTypeBComp) t_keep ∈ compAttachSet H ∧
      compProj (Or.inr hB1.isTypeBComp) t_keep ≠ compMidpoint (Or.inr hB1.isTypeBComp) ∧
      compProj (Or.inr hB1.isTypeBComp) t_drop ∈ compAttachSet H) :
    ∃ (S' : Finset (compVerts H)) (t_keep t_drop : compVerts H),
      t_keep ∈ S' ∧ t_drop ∈ S' ∧ t_keep ≠ t_drop ∧ S'.card = lowerBoundL (compGraph H) ∧
      (compGraph H).IsMetricGenerator (S' : Set (compVerts H)) ∧
      compProj (Or.inr hB1.isTypeBComp) t_keep ∈ compAttachSet H ∧
      compProj (Or.inr hB1.isTypeBComp) t_keep ≠ compMidpoint (Or.inr hB1.isTypeBComp) ∧
      compProj (Or.inr hB1.isTypeBComp) t_drop ∈ compAttachSet H ∧
      ∀ [DecidableEq V], compBasisSH H = (S'.erase t_drop).image Subtype.val := by
  classical
  have hB := hB1.isTypeBComp; have hnp := hB1.not_isPathGraph
  have hnA : ¬ IsTypeAComp H := fun hA ↦ not_isTypeAComp_and_isTypeBComp H ⟨hA, hB⟩
  have hex' : ∃ (S' : Finset (compVerts H)) (t_keep t_drop : compVerts H),
      typeB1StarSpec hB S' t_keep t_drop := hex
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hex'.choose_spec.choose_spec.choose_spec
  refine ⟨hex'.choose, hex'.choose_spec.choose, hex'.choose_spec.choose_spec.choose,
    h1, h2, h3, h4, h5, h6, h7, h8, fun [_] ↦ ?_⟩
  dsimp only [compBasisSH]; split_ifs; ext v; simp

/-- Branch reduction of `compBasisSH H` on a non-path Type B component with `¬ IsTypeB1Star H`. -/
theorem compBasisSH_of_isTypeBComp_of_not_isTypeB1Star {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) (hnp : ¬ IsPathGraph (compGraph H)) (hnB1 : ¬ IsTypeB1Star H) :
    ∃ S' : Finset (compVerts H), S'.card = lowerBoundL (compGraph H) ∧
      (compGraph H).IsMetricGenerator (S' : Set (compVerts H)) ∧
      compBasisSH H = S'.map ⟨Subtype.val, Subtype.val_injective⟩ ∧
      ∀ [DecidableEq V], compBasisSH H = S'.image Subtype.val := by
  classical
  have hnA : ¬ IsTypeAComp H := fun hA ↦ not_isTypeAComp_and_isTypeBComp H ⟨hA, hB⟩
  let d := isTree_exists_finset_card_eq_lowerBoundL_terminal (isTree_compGraph H) hnp
  have heq : compBasisSH H = d.choose.map ⟨Subtype.val, Subtype.val_injective⟩ := by
    dsimp only [compBasisSH]; split_ifs; rfl
  exact ⟨d.choose, d.choose_spec.1, d.choose_spec.2.1, heq,
    fun [_] ↦ heq.trans (Finset.map_eq_image _ _)⟩

/-- On a non-path Type C component `H`, `compBasisSH H = cleanTerminalBasis H`. -/
theorem compBasisSH_of_isTypeCComp_of_not_isPathGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC : IsTypeCComp H) (hnp : ¬ IsPathGraph (compGraph H)) :
    compBasisSH H = cleanTerminalBasis H := by
  classical
  have hnA : ¬ IsTypeAComp H := fun hA ↦ not_isTypeAComp_and_isTypeCComp H ⟨hA, hC⟩
  have hnB : ¬ IsTypeBComp H := fun hB ↦ not_isTypeBComp_and_isTypeCComp H ⟨hB, hC⟩
  dsimp only [compBasisSH]; split_ifs; rfl

/-- On a path Type C component `H` with interior attachment (`¬ IsTypeCEndpointPath H`),
`compBasisSH H` is `{e.1}` for a degree-1 endpoint `e` of `compGraph H`. -/
theorem compBasisSH_of_isTypeCComp_interior {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC : IsTypeCComp H) (hP : IsPathGraph (compGraph H)) (hnEnd : ¬ IsTypeCEndpointPath H) :
    ∃ e : compVerts H, (compGraph H).degree e = 1 ∧ compBasisSH H = {e.1} := by
  classical
  have hnA : ¬ IsTypeAComp H := fun hA ↦ not_isTypeAComp_and_isTypeCComp H ⟨hA, hC⟩
  have hnB : ¬ IsTypeBComp H := fun hB ↦ not_isTypeBComp_and_isTypeCComp H ⟨hB, hC⟩
  have hdeg2 : (compGraph H).degree (typeCAttach hC) = 2 := by
    have hle2 := ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic
      (isTree_compGraph H).isAcyclic).mp hP).2 (typeCAttach hC)
    have hgt1 : ¬ (compGraph H).degree (typeCAttach hC) ≤ 1 := fun h1 ↦ hnEnd ⟨hC, hP, h1⟩
    omega
  refine ⟨(exists_deg_one_of_degree_eq_two hP hdeg2).choose,
    (exists_deg_one_of_degree_eq_two hP hdeg2).choose_spec, ?_⟩
  dsimp only [compBasisSH]; split_ifs; rfl

/-- On the distinguished representative `typeCEndpointRep` of a Type C endpoint-path border class,
`compBasisSH H = ∅`. -/
theorem compBasisSH_of_isTypeCEndpointPath_eq_rep {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hEnd : IsTypeCEndpointPath H)
    (heq : H = typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩) : compBasisSH H = ∅ := by
  classical
  have hC := hEnd.isTypeCComp; have hP := hEnd.isPathGraph
  have hnA : ¬ IsTypeAComp H := fun hA ↦ not_isTypeAComp_and_isTypeCComp H ⟨hA, hC⟩
  have hnB : ¬ IsTypeBComp H := fun hB ↦ not_isTypeBComp_and_isTypeCComp H ⟨hB, hC⟩
  dsimp only [compBasisSH]; split_ifs; rfl

/-- On any non-representative Type C endpoint-path component `H`,
`compBasisSH H = {(farEndpoint hEnd).1}`. -/
theorem compBasisSH_of_isTypeCEndpointPath_ne_rep {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hEnd : IsTypeCEndpointPath H)
    (hne : H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩) :
    compBasisSH H = {(farEndpoint hEnd).1} := by
  classical
  have hC := hEnd.isTypeCComp; have hP := hEnd.isPathGraph
  have hnA : ¬ IsTypeAComp H := fun hA ↦ not_isTypeAComp_and_isTypeCComp H ⟨hA, hC⟩
  have hnB : ¬ IsTypeBComp H := fun hB ↦ not_isTypeBComp_and_isTypeCComp H ⟨hB, hC⟩
  dsimp only [compBasisSH]; split_ifs; rfl

/-- Union `⋃_H S_H` of `compBasisSH H` across all connected components `H` of `G \ M`. -/
noncomputable def compBasisUnion {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) : Finset V :=
  (Set.toFinite {v : V | ∃ H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
    v ∈ compBasisSH H}).toFinset

/-- Membership characterization for `compBasisUnion hG hc`. -/
@[simp] theorem mem_compBasisUnion_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber} {v : V} :
    v ∈ compBasisUnion hG hc ↔
      ∃ H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent, v ∈ compBasisSH H := by
  simp [compBasisUnion]

/-- Expansion of `compBasisUnion` as `Finset.univ.biUnion compBasisSH`. -/
theorem compBasisUnion_def [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    compBasisUnion hG hc = Finset.univ.biUnion (compBasisSH (hG := hG) (hc := hc)) := by
  ext v; simp

/-- Global candidate resolving set `S = M ∪ P ∪ ⋃_H S_H`. -/
noncomputable def resolvingSetS {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) : Finset V :=
  (Set.toFinite {v : V | v ∈ junctionSetM hG hc ∨ v ∈ midpointSetP hG hc ∨
    v ∈ compBasisUnion hG hc}).toFinset

/-- Membership characterization for `resolvingSetS hG hc`. -/
@[simp] theorem mem_resolvingSetS_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber} {v : V} :
    v ∈ resolvingSetS hG hc ↔
      v ∈ junctionSetM hG hc ∨ v ∈ midpointSetP hG hc ∨ v ∈ compBasisUnion hG hc := by
  simp [resolvingSetS]

/-- Expansion of `resolvingSetS` as `junctionSetM ∪ midpointSetP ∪ compBasisUnion`. -/
theorem resolvingSetS_def [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    resolvingSetS hG hc = junctionSetM hG hc ∪ midpointSetP hG hc ∪ compBasisUnion hG hc := by
  ext v; simp [or_assoc]

/-- Every vertex of `compBasisSH H` belongs to `compVerts H`. -/
theorem compBasisSH_subset_compVerts {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    (compBasisSH H : Set V) ⊆ compVerts H := by
  classical
  dsimp only [compBasisSH]; split_ifs
  · simp
  · exact cleanTerminalBasis_subset_compVerts H
  · intro z hz; exact Finset.mem_singleton.mp (Finset.mem_coe.mp hz) ▸ Subtype.prop _
  · simp
  · intro x hx; obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx); exact u.2
  · simp
  · intro x hx; obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx); exact u.2
  · simp
  · intro z hz; exact Finset.mem_singleton.mp (Finset.mem_coe.mp hz) ▸ Subtype.prop _
  · intro z hz; exact Finset.mem_singleton.mp (Finset.mem_coe.mp hz) ▸ Subtype.prop _
  · exact cleanTerminalBasis_subset_compVerts H

/-- `junctionSetM hG hc` is contained in `resolvingSetS hG hc`. -/
theorem junctionSetM_subset_resolvingSetS {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    junctionSetM hG hc ⊆ resolvingSetS hG hc :=
  fun _ hm ↦ mem_resolvingSetS_iff.mpr (Or.inl hm)

/-- `midpointSetP hG hc` is contained in `resolvingSetS hG hc`. -/
theorem midpointSetP_subset_resolvingSetS {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    midpointSetP hG hc ⊆ resolvingSetS hG hc :=
  fun _ hp ↦ mem_resolvingSetS_iff.mpr (Or.inr (Or.inl hp))

/-- `compBasisUnion hG hc` is contained in `resolvingSetS hG hc`. -/
theorem compBasisUnion_subset_resolvingSetS {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    compBasisUnion hG hc ⊆ resolvingSetS hG hc :=
  fun _ hu ↦ mem_resolvingSetS_iff.mpr (Or.inr (Or.inr hu))

/-- Each component basis `compBasisSH H` is contained in `compBasisUnion hG hc`. -/
theorem compBasisSH_subset_compBasisUnion {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    compBasisSH H ⊆ compBasisUnion hG hc :=
  fun _ hv ↦ mem_compBasisUnion_iff.mpr ⟨H, hv⟩

/-- Each component basis `compBasisSH H` is contained in `resolvingSetS hG hc`. -/
theorem compBasisSH_subset_resolvingSetS {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    compBasisSH H ⊆ resolvingSetS hG hc :=
  (compBasisSH_subset_compBasisUnion H).trans (compBasisUnion_subset_resolvingSetS hG hc)

end ComponentBasesAndResolvingSetS

end Papers.arxiv_2111_07845

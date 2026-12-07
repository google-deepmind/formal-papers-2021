module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo, "Metric dimension on
sparse graphs and its applications to zero forcing sets", arXiv:2111.07845,
https://arxiv.org/abs/2111.07845. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2111_07845.FeedbackDecomposition

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Components of `G \ M`, Types A/B/C, and Midpoint Set `P`

Formalizes the connected components `H` of `G \ M`, their boundary edge bound `1 ≤ |∂H| ≤ 2`,
the partition into Types A, B, and C, and the balanced midpoints `ρ_H` (`midpointSetP`) from
Section 3.1 of Bousquet, Deschamps, Parreau, and Pelayo (`arXiv:2111.07845v2`,
`main.tex`), under standard Lean axioms.

## Source correspondence

* `main.tex`: `` and corollary (lines 428–440),
  Types A/B/C and midpoint set `P` (lines 443–447).
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Induced Component Trees and Boundary Edge Bounds -/

section ComponentBoundaryAndTypes

variable {V : Type*} [Fintype V]

/-- Vertex set in `V` of a connected component `H` of `G \ M`. -/
@[expose] noncomputable def compVerts {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Set V :=
  Subtype.val '' H.supp

/-- Defining equation for `compVerts`. -/
theorem compVerts_def {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    compVerts H = Subtype.val '' H.supp := by rfl

/-- Membership characterization for `compVerts H`. -/
@[simp] theorem mem_compVerts_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {v : V} :
    v ∈ compVerts H ↔
      ∃ hv : v ∉ junctionSetM hG hc,
        (⟨v, hv⟩ : ((junctionSetM hG hc : Set V)ᶜ : Set V)) ∈ H.supp := by
  simp [compVerts]

/-- Every component `H` of `G \ M` has a nonempty vertex set `compVerts H`. -/
theorem compVerts_nonempty {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    (compVerts H).Nonempty := by
  obtain ⟨u, hu⟩ := H.nonempty_supp; exact ⟨u.1, u, hu, rfl⟩

/-- Every vertex of `compVerts H` lies outside `junctionSetM hG hc`. -/
theorem compVerts_subset_compl_junctionSetM {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    compVerts H ⊆ (junctionSetM hG hc : Set V)ᶜ := by
  rintro _ ⟨u, _, rfl⟩; exact u.2

/-- Every vertex of `compVerts H` lies outside `fvsSetX hG hc`. -/
theorem compVerts_subset_compl_fvsSetX {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    compVerts H ⊆ (fvsSetX hG hc : Set V)ᶜ :=
  fun _ hv hxX ↦ compVerts_subset_compl_junctionSetM H hv (fvsSetX_subset_junctionSetM hG hc hxX)

/-- Two components of `G \ M` sharing a vertex are equal. -/
theorem eq_of_mem_compVerts {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H₁ H₂ : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {v : V}
    (h₁ : v ∈ compVerts H₁) (h₂ : v ∈ compVerts H₂) : H₁ = H₂ := by
  obtain ⟨u₁, hu₁, rfl⟩ := h₁; obtain ⟨u₂, hu₂, heq⟩ := h₂
  exact hu₁.symm.trans ((Subtype.ext heq : u₂ = u₁) ▸ hu₂)

/-- Distinct components of `G \ M` have disjoint vertex sets. -/
theorem disjoint_compVerts {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H₁ H₂ : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hne : H₁ ≠ H₂) :
    Disjoint (compVerts H₁) (compVerts H₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (eq_of_mem_compVerts h₁ h₂)

/-- Any neighbor outside `compVerts H` of a vertex in `compVerts H` belongs to `junctionSetM`. -/
theorem mem_junctionSetM_of_adj_compVerts {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {u z : V}
    (hu : u ∈ compVerts H) (hz : z ∉ compVerts H) (hadj : G.Adj u z) :
    z ∈ junctionSetM hG hc := by
  by_contra hzM; obtain ⟨u', hu'H, rfl⟩ := hu
  exact hz ⟨⟨z, hzM⟩, H.mem_supp_of_adj_mem_supp hu'H hadj, rfl⟩

/-- Induced subgraph of `G` on `compVerts H`. -/
@[expose] noncomputable def compGraph {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    SimpleGraph (compVerts H) :=
  G.induce (compVerts H)

/-- Defining equation for `compGraph`. -/
theorem compGraph_def {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    compGraph H = G.induce (compVerts H) := by rfl

/-- Adjacency in `compGraph H` coincides with adjacency in `G`. -/
@[simp] theorem compGraph_adj {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    {a b : compVerts H} : (compGraph H).Adj a b ↔ G.Adj a.1 b.1 := Iff.rfl

/-- Acyclicity is inherited by smaller induced subgraphs. -/
theorem isAcyclic_induce_of_subset {W : Type*} {F : SimpleGraph W} {S U : Set W}
    (hS : (F.induce S).IsAcyclic) (hU : U ⊆ S) : (F.induce U).IsAcyclic := by
  let g : F.induce U ↪g F.induce S :=
    { toFun := fun u ↦ ⟨u.1, hU u.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (by simpa using h)
      map_rel_iff' := Iff.rfl }
  intro u c hc
  refine hS (c.map g.toHom) ⟨⟨⟨?_⟩, fun hnil ↦
    hc.not_nil ((Walk.nil_map_iff g.toHom).mp (Walk.eq_nil_iff_nil.mp hnil))⟩, ?_⟩
  · rw [Walk.edges_map]; exact hc.edges_nodup.map (Sym2.map.injective g.injective)
  · rw [Walk.support_map, ← List.map_tail]; exact hc.support_nodup.map g.injective

/-- Every connected component `H` of `G \ M` induces a tree `compGraph H`. -/
theorem isTree_compGraph {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    (compGraph H).IsTree := by
  refine ⟨?_, isAcyclic_induce_of_subset (isFeedbackVertexSet_junctionSetM hG hc)
    (compVerts_subset_compl_junctionSetM H)⟩
  have : Nonempty (compVerts H) := (compVerts_nonempty H).to_subtype
  refine Connected.mk fun a b ↦ ?_
  obtain ⟨_, haH⟩ := mem_compVerts_iff.mp a.2; obtain ⟨_, hbH⟩ := mem_compVerts_iff.mp b.2
  obtain ⟨p⟩ := ConnectedComponent.exact (haH.trans hbH.symm)
  have hwalk : ∀ {x y : ((junctionSetM hG hc : Set V)ᶜ : Set V)}
      (r : (G.induce (junctionSetM hG hc : Set V)ᶜ).Walk x y) (hx : x ∈ H.supp) (hy : y ∈ H.supp),
      (compGraph H).Reachable ⟨x.1, ⟨x, hx, rfl⟩⟩ ⟨y.1, ⟨y, hy, rfl⟩⟩ := fun r hx hy ↦ by
    induction r with
    | nil => exact Reachable.refl _
    | @cons _ w _ hadj _ ih =>
      have hw : w ∈ H.supp := H.mem_supp_of_adj_mem_supp hx hadj
      have hadj' : (compGraph H).Adj ⟨_, ⟨_, hx, rfl⟩⟩ ⟨_, ⟨_, hw, rfl⟩⟩ :=
        compGraph_adj.mpr hadj
      exact hadj'.reachable.trans (ih hw hy)
  exact hwalk p haH hbH

/-- Directed boundary pairs `(u, z)` of `H` with `u ∈ compVerts H`, `z ∉ compVerts H`, and
`G.Adj u z` (equivalently `z ∈ junctionSetM hG hc`). -/
noncomputable def compBoundaryPairs {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Finset (V × V) :=
  (Set.toFinite {p : V × V | p.1 ∈ compVerts H ∧ p.2 ∉ compVerts H ∧ G.Adj p.1 p.2}).toFinset

/-- Membership characterization for `compBoundaryPairs H`. -/
@[simp] theorem mem_compBoundaryPairs_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {p : V × V} :
    p ∈ compBoundaryPairs H ↔ p.1 ∈ compVerts H ∧ p.2 ∈ junctionSetM hG hc ∧ G.Adj p.1 p.2 := by
  simp only [compBoundaryPairs, Set.Finite.mem_toFinset, Set.mem_ofPred]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, mem_junctionSetM_of_adj_compVerts h1 h2 h3, h3⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun hcH ↦ compVerts_subset_compl_junctionSetM H hcH h2, h3⟩⟩

/-- Edges of `G` with one endpoint in `compVerts H` and one endpoint outside `compVerts H`. -/
noncomputable def compBoundaryEdges {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Finset (Sym2 V) :=
  (Set.toFinite
    {e : Sym2 V | ∃ u ∈ compVerts H, ∃ z ∉ compVerts H, G.Adj u z ∧ e = s(u, z)}).toFinset

/-- Membership characterization for `compBoundaryEdges H`. -/
@[simp] theorem mem_compBoundaryEdges_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {e : Sym2 V} :
    e ∈ compBoundaryEdges H ↔
      ∃ u ∈ compVerts H, ∃ m ∈ junctionSetM hG hc, G.Adj u m ∧ e = s(u, m) := by
  simp only [compBoundaryEdges, Set.Finite.mem_toFinset, Set.mem_ofPred]
  constructor
  · rintro ⟨u, hu, z, hz, hadj, rfl⟩
    exact ⟨u, hu, z, mem_junctionSetM_of_adj_compVerts hu hz hadj, hadj, rfl⟩
  · rintro ⟨u, hu, m, hm, hadj, rfl⟩
    exact ⟨u, hu, m, fun hmH ↦ compVerts_subset_compl_junctionSetM H hmH hm, hadj, rfl⟩

/-- Boundary edges of `H` are in bijection with directed boundary pairs `(u, m)`. -/
theorem card_compBoundaryEdges_eq_pairs {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    (compBoundaryEdges H).card = (compBoundaryPairs H).card := by
  refine (Finset.card_bij (fun p _ ↦ s(p.1, p.2)) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun e he ↦ ?_)).symm
  · obtain ⟨h1, h2, h3⟩ := mem_compBoundaryPairs_iff.mp hp
    exact mem_compBoundaryEdges_iff.mpr ⟨p.1, h1, p.2, h2, h3, rfl⟩
  · obtain ⟨h1H, _, _⟩ := mem_compBoundaryPairs_iff.mp hp₁
    obtain ⟨_, h2M, _⟩ := mem_compBoundaryPairs_iff.mp hp₂
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, _⟩
    · exact Prod.ext ha hb
    · exact (compVerts_subset_compl_junctionSetM H h1H (ha ▸ h2M)).elim
  · obtain ⟨u, hu, m, hm, hadj, rfl⟩ := mem_compBoundaryEdges_iff.mp he
    exact ⟨(u, m), mem_compBoundaryPairs_iff.mpr ⟨hu, hm, hadj⟩, rfl⟩

private def compToComplXEmb {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    compGraph H ↪g G.induce (fvsSetX hG hc : Set V)ᶜ where
  toFun u := ⟨u.1, compVerts_subset_compl_fvsSetX H u.2⟩
  inj' _ _ h := Subtype.ext (by simpa using h)
  map_rel_iff' := Iff.rfl

private lemma isPath_map_compToComplXEmb {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {a b : compVerts H}
    {q : (compGraph H).Walk a b} (hq : q.IsPath) :
    (q.map (compToComplXEmb H).toHom).IsPath := by
  rw [Walk.isPath_def, Walk.support_map]
  exact hq.support_nodup.map (compToComplXEmb H).injective

private lemma notMem_support_map_compToComplXEmb_of_mem_M {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {a b : compVerts H}
    (q : (compGraph H).Walk a b) {m : ((fvsSetX hG hc : Set V)ᶜ : Set V)}
    (hm : m.1 ∈ junctionSetM hG hc) :
    m ∉ (q.map (compToComplXEmb H).toHom).support := by
  rw [Walk.support_map, List.mem_map]
  rintro ⟨u, _, hu_eq⟩
  exact compVerts_subset_compl_junctionSetM H u.2 (congrArg Subtype.val hu_eq ▸ hm)

/-- Every connected component `H` of `G \ M` is incident to at least `1` and at most `2` edges of
`G` leaving `H`. -/
theorem one_le_card_compBoundaryEdges_and_le_two {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    1 ≤ (compBoundaryEdges H).card ∧ (compBoundaryEdges H).card ≤ 2 := by
  classical
  have h1 : 1 ≤ (compBoundaryEdges H).card := by
    obtain ⟨u₀, hu₀⟩ := compVerts_nonempty H; obtain ⟨m₀, hm₀⟩ := junctionSetM_nonempty hG hc
    obtain ⟨w⟩ := hG u₀ m₀
    obtain ⟨y, hyH, z, hzH, hyz⟩ := exists_adj_mem_notMem_of_walk w hu₀
      (fun hmH ↦ compVerts_subset_compl_junctionSetM H hmH hm₀)
    exact Finset.card_pos.mpr ⟨s(y, z), mem_compBoundaryEdges_iff.mpr
      ⟨y, hyH, z, mem_junctionSetM_of_adj_compVerts hyH hzH hyz, hyz, rfl⟩⟩
  refine ⟨h1, ?_⟩
  rw [card_compBoundaryEdges_eq_pairs]
  let A : Set V := compVerts H ∩ hullSetT hG hc
  by_cases hAne : A.Nonempty
  · obtain ⟨v₀, hv₀H, hv₀T⟩ := hAne
    have hA_tree : (G.induce A).IsTree := by
      refine ⟨?_, isAcyclic_induce_of_subset (isTree_compGraph H).isAcyclic Set.inter_subset_left⟩
      have : Nonempty A := ⟨⟨v₀, hv₀H, hv₀T⟩⟩
      refine Connected.mk fun a b ↦ ?_
      obtain ⟨haH, haT⟩ := a.2; obtain ⟨hbH, hbT⟩ := b.2
      let q := (isTree_compGraph H).uniquePath ⟨a.1, haH⟩ ⟨b.1, hbH⟩
      have hqX : (q.map (compToComplXEmb H).toHom).IsPath :=
        isPath_map_compToComplXEmb ((isTree_compGraph H).uniquePath_isPath _ _)
      let fH : compGraph H →g G := (Embedding.induce (compVerts H)).toHom
      let qG : G.Walk (fH ⟨a.1, haH⟩) (fH ⟨b.1, hbH⟩) := q.map fH
      have hmemA : ∀ w ∈ qG.support, w ∈ A := fun w hw ↦ by
        dsimp only [qG] at hw
        rw [Walk.support_map, List.mem_map] at hw; obtain ⟨u, huq, rfl⟩ := hw
        have huX : (compToComplXEmb H).toHom u ∈ (q.map (compToComplXEmb H).toHom).support := by
          rw [Walk.support_map]; exact List.mem_map_of_mem huq
        exact ⟨u.2, mem_hullSetT_of_isPath hG hc haT hbT hqX huX⟩
      exact ⟨qG.induce A hmemA⟩
    have hA_euler : (G.induce A).edgeFinset.card + 1 = Fintype.card A := by
      have h0 := hA_tree.cyclomaticNumber_eq_zero
      have hadd := hA_tree.connected.cyclomaticNumber_add_card_verts; omega
    have hA_degsum := (G.induce A).sum_degrees_eq_twice_card_edges
    have hp_in_A : ∀ p ∈ compBoundaryPairs H, p.1 ∈ A := fun p hp ↦ by
      obtain ⟨hpH, hpM, hadj⟩ := mem_compBoundaryPairs_iff.mp hp
      refine ⟨hpH, ?_⟩
      by_cases hpX : p.2 ∈ fvsSetX hG hc
      · exact mem_hullSetT_of_adj_fvsSetX hG hc (compVerts_subset_compl_fvsSetX H hpH) hpX hadj
      · have hpT : p.2 ∈ hullSetT hG hc :=
          ((mem_junctionSetM_iff hG hc).mp hpM).resolve_left hpX |>.1
        let q := (isTree_compGraph H).uniquePath ⟨v₀, hv₀H⟩ ⟨p.1, hpH⟩
        let qX := q.map (compToComplXEmb H).toHom
        have hqX : qX.IsPath :=
          isPath_map_compToComplXEmb ((isTree_compGraph H).uniquePath_isPath _ _)
        let mX : ((fvsSetX hG hc : Set V)ᶜ : Set V) := ⟨p.2, hpX⟩
        have hm_not : mX ∉ qX.support := notMem_support_map_compToComplXEmb_of_mem_M q hpM
        have hadjX : (G.induce (fvsSetX hG hc : Set V)ᶜ).Adj
            ((compToComplXEmb H).toHom ⟨p.1, hpH⟩) mX := hadj
        have hcat : (qX.concat hadjX).IsPath := by
          rw [Walk.isPath_def, Walk.support_concat]
          refine List.nodup_append.mpr ⟨hqX.support_nodup, List.nodup_singleton _, ?_⟩
          rintro x hx _ hy rfl
          exact hm_not (List.mem_singleton.mp hy ▸ hx)
        have hp1_mem : (compToComplXEmb H).toHom ⟨p.1, hpH⟩ ∈ (qX.concat hadjX).support := by
          rw [Walk.support_concat]; exact List.mem_append_left _ qX.end_mem_support
        exact mem_hullSetT_of_isPath hG hc hv₀T hpT hcat hp1_mem
    have hpair_sum : (compBoundaryPairs H).card =
        ∑ a : A, ((junctionSetM hG hc).filter (G.Adj a.1)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p hp ↦ ⟨⟨p.1, hp_in_A p hp⟩, p.2⟩) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ ?_) (fun s hs ↦ ?_)
      · obtain ⟨_, hpM, hadj⟩ := mem_compBoundaryPairs_iff.mp hp
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hpM, hadj⟩⟩
      · injection h with h1 h2; exact Prod.ext (congrArg Subtype.val h1) h2
      · obtain ⟨_, hm_filt⟩ := Finset.mem_sigma.mp hs
        obtain ⟨hmM, hadj⟩ := Finset.mem_filter.mp hm_filt
        exact ⟨(s.1.1, s.2), mem_compBoundaryPairs_iff.mpr ⟨s.1.2.1, hmM, hadj⟩, rfl⟩
    have hdeg_bound : ∀ a : A,
        (G.induce A).degree a + ((junctionSetM hG hc).filter (G.Adj a.1)).card ≤ 2 := fun a ↦ by
      let NA : Finset V := ((G.induce A).neighborFinset a).map ⟨Subtype.val, Subtype.val_injective⟩
      let NM : Finset V := (junctionSetM hG hc).filter (G.Adj a.1)
      have hd : Disjoint NA NM := Finset.disjoint_left.mpr fun z hzA hzM ↦ by
        obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hzA
        exact compVerts_subset_compl_junctionSetM H b.2.1 (Finset.mem_filter.mp hzM).1
      have hsub : ((NA ∪ NM : Finset V) : Set V) ⊆
          G.neighborSet a.1 ∩ (hullSetT hG hc ∪ (fvsSetX hG hc : Set V)) := fun z hz ↦ by
        rcases Finset.mem_union.mp hz with hzA | hzM
        · obtain ⟨b, hb_nb, rfl⟩ := Finset.mem_map.mp hzA
          exact ⟨(mem_neighborFinset (G.induce A) a b).mp hb_nb, Or.inl b.2.2⟩
        · obtain ⟨hz_in_M, hadj⟩ := Finset.mem_filter.mp hzM
          refine ⟨hadj, ?_⟩
          rcases (mem_junctionSetM_iff hG hc).mp hz_in_M with hzX | ⟨hzT, _⟩
          · exact Or.inr hzX
          · exact Or.inl hzT
      have ha_not_M : a.1 ∉ junctionSetM hG hc := compVerts_subset_compl_junctionSetM H a.2.1
      have hlt3 : (G.neighborSet a.1 ∩ (hullSetT hG hc ∪ (fvsSetX hG hc : Set V))).ncard < 3 := by
        by_contra hge3
        exact ha_not_M ((mem_junctionSetM_iff hG hc).mpr (Or.inr ⟨a.2.2, by omega⟩))
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hd] at hle
      have hNA : NA.card = (G.induce A).degree a := by simp [NA, card_neighborFinset_eq_degree]
      dsimp only [NM] at hle; omega
    have hsum_le : ∑ a : A,
        ((G.induce A).degree a + ((junctionSetM hG hc).filter (G.Adj a.1)).card) ≤
        2 * Fintype.card A :=
      (Finset.sum_le_sum fun a _ ↦ hdeg_bound a).trans_eq (by simp [mul_comm])
    rw [Finset.sum_add_distrib, hA_degsum, ← hpair_sum] at hsum_le
    have hA_pos : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨⟨v₀, hv₀H, hv₀T⟩⟩
    omega
  · have hle1 : (compBoundaryPairs H).card ≤ 1 := Finset.card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ by
      by_contra hne
      obtain ⟨hp₁H, hp₁M, hadj₁⟩ := mem_compBoundaryPairs_iff.mp hp₁
      obtain ⟨hp₂H, hp₂M, hadj₂⟩ := mem_compBoundaryPairs_iff.mp hp₂
      have hp₁X : p₁.2 ∉ fvsSetX hG hc := fun hX ↦ hAne ⟨p₁.1, hp₁H,
        mem_hullSetT_of_adj_fvsSetX hG hc (compVerts_subset_compl_fvsSetX H hp₁H) hX hadj₁⟩
      have hp₂X : p₂.2 ∉ fvsSetX hG hc := fun hX ↦ hAne ⟨p₂.1, hp₂H,
        mem_hullSetT_of_adj_fvsSetX hG hc (compVerts_subset_compl_fvsSetX H hp₂H) hX hadj₂⟩
      have hp₁T : p₁.2 ∈ hullSetT hG hc :=
        ((mem_junctionSetM_iff hG hc).mp hp₁M).resolve_left hp₁X |>.1
      have hp₂T : p₂.2 ∈ hullSetT hG hc :=
        ((mem_junctionSetM_iff hG hc).mp hp₂M).resolve_left hp₂X |>.1
      let q := (isTree_compGraph H).uniquePath ⟨p₁.1, hp₁H⟩ ⟨p₂.1, hp₂H⟩
      let qX := q.map (compToComplXEmb H).toHom
      have hqX : qX.IsPath :=
        isPath_map_compToComplXEmb ((isTree_compGraph H).uniquePath_isPath _ _)
      let m₁ : ((fvsSetX hG hc : Set V)ᶜ : Set V) := ⟨p₁.2, hp₁X⟩
      let m₂ : ((fvsSetX hG hc : Set V)ᶜ : Set V) := ⟨p₂.2, hp₂X⟩
      have hm₁_not : m₁ ∉ qX.support := notMem_support_map_compToComplXEmb_of_mem_M q hp₁M
      have hm₂_not : m₂ ∉ qX.support := notMem_support_map_compToComplXEmb_of_mem_M q hp₂M
      by_cases hm12 : p₁.2 = p₂.2
      · have hu12 : p₁.1 ≠ p₂.1 := fun hu ↦ hne (Prod.ext hu hm12)
        have h1m : (compToComplXEmb H).toHom ⟨p₁.1, hp₁H⟩ ≠ m₁ := fun h ↦ by
          have hv : p₁.1 = p₁.2 := congrArg Subtype.val h
          exact compVerts_subset_compl_junctionSetM H hp₁H (hv ▸ hp₁M)
        have hm2 : m₁ ≠ (compToComplXEmb H).toHom ⟨p₂.1, hp₂H⟩ := fun h ↦ by
          have hv : p₂.1 = p₁.2 := congrArg Subtype.val h.symm
          exact compVerts_subset_compl_junctionSetM H hp₂H (hv ▸ hp₁M)
        have hadj₁' : (G.induce (fvsSetX hG hc : Set V)ᶜ).Adj
            ((compToComplXEmb H).toHom ⟨p₁.1, hp₁H⟩) m₁ := hadj₁
        have hadj₂' : (G.induce (fvsSetX hG hc : Set V)ᶜ).Adj
            m₁ ((compToComplXEmb H).toHom ⟨p₂.1, hp₂H⟩) := by
          change G.Adj p₁.2 p₂.1; exact hm12 ▸ hadj₂.symm
        let rX : (G.induce (fvsSetX hG hc : Set V)ᶜ).Walk
            ((compToComplXEmb H).toHom ⟨p₁.1, hp₁H⟩)
            ((compToComplXEmb H).toHom ⟨p₂.1, hp₂H⟩) := .cons hadj₁' (.cons hadj₂' .nil)
        have hrX : rX.IsPath := by
          rw [Walk.isPath_def]
          simp only [rX, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
          exact ⟨⟨h1m, fun h ↦ hu12 (congrArg Subtype.val h)⟩, hm2, id⟩
        have heq_path : qX = rX := congrArg Subtype.val
          (((isFeedbackVertexSet_fvsSetX hG hc).subsingleton_path _ _).elim ⟨qX, hqX⟩ ⟨rX, hrX⟩)
        exact hm₁_not (heq_path ▸ by simp [rX])
      · have hadj₁' : (G.induce (fvsSetX hG hc : Set V)ᶜ).Adj
            m₁ ((compToComplXEmb H).toHom ⟨p₁.1, hp₁H⟩) := hadj₁.symm
        have hadj₂' : (G.induce (fvsSetX hG hc : Set V)ᶜ).Adj
            ((compToComplXEmb H).toHom ⟨p₂.1, hp₂H⟩) m₂ := hadj₂
        let wX := Walk.cons hadj₁' (qX.concat hadj₂')
        have hwX : wX.IsPath := by
          rw [Walk.isPath_def]
          simp only [wX, Walk.support_cons, Walk.support_concat, List.nodup_cons, List.mem_append,
            List.mem_singleton, not_or]
          refine ⟨⟨hm₁_not, fun h ↦ hm12 (congrArg Subtype.val h)⟩, ?_⟩
          refine List.nodup_append.mpr ⟨hqX.support_nodup, List.nodup_singleton _, ?_⟩
          rintro x hx _ hy rfl
          exact hm₂_not (List.mem_singleton.mp hy ▸ hx)
        have hp1_wX : (compToComplXEmb H).toHom ⟨p₁.1, hp₁H⟩ ∈ wX.support := by
          simp only [wX, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append]
          exact Or.inr (Or.inl qX.start_mem_support)
        exact hAne ⟨p₁.1, hp₁H, mem_hullSetT_of_isPath hG hc hp₁T hp₂T hwX hp1_wX⟩
    omega

/-- Every component `H` of `G \ M` has at least one boundary edge. -/
theorem one_le_card_compBoundaryEdges {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    1 ≤ (compBoundaryEdges H).card :=
  (one_le_card_compBoundaryEdges_and_le_two H).1

/-- Every component `H` of `G \ M` has at most two boundary edges. -/
theorem card_compBoundaryEdges_le_two {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    (compBoundaryEdges H).card ≤ 2 :=
  (one_le_card_compBoundaryEdges_and_le_two H).2

/-- Border of `H` in `junctionSetM hG hc`: vertices of `M` adjacent to at least one vertex of `H`.
-/
noncomputable def compBorderM {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Finset V :=
  (Set.toFinite {m : V | m ∈ junctionSetM hG hc ∧ ∃ u ∈ compVerts H, G.Adj u m}).toFinset

/-- Membership characterization for `compBorderM H`. -/
@[simp] theorem mem_compBorderM_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {m : V} :
    m ∈ compBorderM H ↔ m ∈ junctionSetM hG hc ∧ ∃ u ∈ compVerts H, G.Adj u m := by
  simp [compBorderM]

/-- Every connected component `H` of `G \ M` is adjacent to at most `2` vertices of `M`. -/
theorem card_compBorderM_le_two {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    (compBorderM H).card ≤ 2 := by
  classical
  have hsub : compBorderM H ⊆ (compBoundaryPairs H).image Prod.snd := fun m hm ↦ by
    obtain ⟨hmM, u, huH, hadj⟩ := mem_compBorderM_iff.mp hm
    exact Finset.mem_image.mpr ⟨(u, m), mem_compBoundaryPairs_iff.mpr ⟨huH, hmM, hadj⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans
    (card_compBoundaryEdges_eq_pairs H ▸ card_compBoundaryEdges_le_two H))

/-- Every connected component `H` of `G \ M` is adjacent to at least `1` vertex of `M`. -/
theorem one_le_card_compBorderM {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    1 ≤ (compBorderM H).card := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (one_le_card_compBoundaryEdges H)
  obtain ⟨u, huH, m, hmM, hadj, -⟩ := mem_compBoundaryEdges_iff.mp he
  exact Finset.card_pos.mpr ⟨m, mem_compBorderM_iff.mpr ⟨hmM, u, huH, hadj⟩⟩

/-! ### 2. Component Types A, B, and C -/

/-- Component `H` has *Type A* if `(compBoundaryEdges H).card = 2` with two distinct endpoints in
`compVerts H` and two distinct endpoints in `junctionSetM hG hc`. -/
@[expose] def IsTypeAComp {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Prop :=
  (compBoundaryEdges H).card = 2 ∧
    ∃ x ∈ compVerts H, ∃ y ∈ compVerts H, ∃ α ∈ junctionSetM hG hc, ∃ β ∈ junctionSetM hG hc,
      x ≠ y ∧ α ≠ β ∧ G.Adj x α ∧ G.Adj y β

/-- Component `H` has *Type B* if `(compBoundaryEdges H).card = 2` with two distinct endpoints in
`compVerts H` and the same endpoint in `junctionSetM hG hc`. -/
@[expose] def IsTypeBComp {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Prop :=
  (compBoundaryEdges H).card = 2 ∧
    ∃ x ∈ compVerts H, ∃ y ∈ compVerts H, ∃ α ∈ junctionSetM hG hc,
      x ≠ y ∧ G.Adj x α ∧ G.Adj y α

/-- Component `H` has *Type C* if all boundary edges between `H` and `M` share a single endpoint in
`compVerts H`. -/
@[expose] def IsTypeCComp {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) : Prop :=
  ∃ x ∈ compVerts H, ∀ u ∈ compVerts H, ∀ m ∈ junctionSetM hG hc, G.Adj u m → u = x

/-- When `compBoundaryEdges H` has size `2`, any two distinct boundary pairs exhaust it. -/
theorem eq_pair_compBoundaryPairs [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hcard : (compBoundaryEdges H).card = 2) {p₁ p₂ : V × V}
    (hp₁ : p₁ ∈ compBoundaryPairs H) (hp₂ : p₂ ∈ compBoundaryPairs H) (hne : p₁ ≠ p₂) :
    compBoundaryPairs H = {p₁, p₂} := by
  refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
  · rcases Finset.mem_insert.mp hz with rfl | hz2
    · exact hp₁
    · exact Finset.mem_singleton.mp hz2 ▸ hp₂
  · rw [← card_compBoundaryEdges_eq_pairs H, hcard, Finset.card_pair hne]

/-- Types A and B are mutually exclusive. -/
theorem not_isTypeAComp_and_isTypeBComp {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    ¬ (IsTypeAComp H ∧ IsTypeBComp H) := by
  classical
  rintro ⟨⟨_, xA, hxA, yA, hyA, αA, hαA, βA, hβA, _, hαβ, hxaA, hybA⟩,
    ⟨hcard, xB, hxB, yB, hyB, αB, hαB, hxyB, hxaB, hybB⟩⟩
  have heq := eq_pair_compBoundaryPairs hcard (p₁ := (xB, αB)) (p₂ := (yB, αB))
    (mem_compBoundaryPairs_iff.mpr ⟨hxB, hαB, hxaB⟩)
    (mem_compBoundaryPairs_iff.mpr ⟨hyB, hαB, hybB⟩) (fun h ↦ hxyB (congrArg Prod.fst h))
  have h1 : (xA, αA) ∈ ({(xB, αB), (yB, αB)} : Finset (V × V)) :=
    heq ▸ mem_compBoundaryPairs_iff.mpr ⟨hxA, hαA, hxaA⟩
  have h2 : (yA, βA) ∈ ({(xB, αB), (yB, αB)} : Finset (V × V)) :=
    heq ▸ mem_compBoundaryPairs_iff.mpr ⟨hyA, hβA, hybA⟩
  have hα_eq : αA = αB := (Finset.mem_insert.mp h1).elim (congrArg Prod.snd)
    (fun h ↦ congrArg Prod.snd (Finset.mem_singleton.mp h))
  have hβ_eq : βA = αB := (Finset.mem_insert.mp h2).elim (congrArg Prod.snd)
    (fun h ↦ congrArg Prod.snd (Finset.mem_singleton.mp h))
  exact hαβ (hα_eq.trans hβ_eq.symm)

/-- Types A and C are mutually exclusive. -/
theorem not_isTypeAComp_and_isTypeCComp {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    ¬ (IsTypeAComp H ∧ IsTypeCComp H) := by
  rintro ⟨⟨_, x, hx, y, hy, α, hα, β, hβ, hxy, _, hxa, hyb⟩, ⟨c, _, hc_uniq⟩⟩
  exact hxy ((hc_uniq x hx α hα hxa).trans (hc_uniq y hy β hβ hyb).symm)

/-- Types B and C are mutually exclusive. -/
theorem not_isTypeBComp_and_isTypeCComp {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    ¬ (IsTypeBComp H ∧ IsTypeCComp H) := by
  rintro ⟨⟨_, x, hx, y, hy, α, hα, hxy, hxa, hyb⟩, ⟨c, _, hc_uniq⟩⟩
  exact hxy ((hc_uniq x hx α hα hxa).trans (hc_uniq y hy α hα hyb).symm)

/-- Every connected component `H` of `G \ M` has Type A, Type B, or Type C. -/
theorem trichotomy_compType {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :
    IsTypeAComp H ∨ IsTypeBComp H ∨ IsTypeCComp H := by
  classical
  by_cases hC : IsTypeCComp H
  · exact Or.inr (Or.inr hC)
  · obtain ⟨p₁, hp₁⟩ : (compBoundaryPairs H).Nonempty := Finset.card_pos.mp
      (card_compBoundaryEdges_eq_pairs H ▸ one_le_card_compBoundaryEdges H)
    obtain ⟨hp₁H, hp₁M, hadj₁⟩ := mem_compBoundaryPairs_iff.mp hp₁
    have hex : ∃ u ∈ compVerts H, ∃ m ∈ junctionSetM hG hc, G.Adj u m ∧ u ≠ p₁.1 := by
      by_contra hall; push Not at hall
      exact hC ⟨p₁.1, hp₁H, hall⟩
    obtain ⟨y, hyH, β, hβM, hadj₂, hyx⟩ := hex
    have hp₂ : (y, β) ∈ compBoundaryPairs H := mem_compBoundaryPairs_iff.mpr ⟨hyH, hβM, hadj₂⟩
    have hne : p₁ ≠ (y, β) := fun h ↦ hyx (congrArg Prod.fst h).symm
    have h2le : 2 ≤ (compBoundaryPairs H).card := by
      have hsub : ({p₁, (y, β)} : Finset (V × V)) ⊆ compBoundaryPairs H := fun z hz ↦
        (Finset.mem_insert.mp hz).elim (· ▸ hp₁) (fun h ↦ Finset.mem_singleton.mp h ▸ hp₂)
      exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have hcard2 : (compBoundaryEdges H).card = 2 := le_antisymm (card_compBoundaryEdges_le_two H)
      (by rwa [card_compBoundaryEdges_eq_pairs H])
    by_cases hαβ : p₁.2 = β
    · exact Or.inr (Or.inl ⟨hcard2, p₁.1, hp₁H, y, hyH, β, hβM, hyx.symm, hαβ ▸ hadj₁, hadj₂⟩)
    · exact Or.inl ⟨hcard2, p₁.1, hp₁H, y, hyH, p₁.2, hp₁M, β, hβM, hyx.symm, hαβ, hadj₁, hadj₂⟩

end ComponentBoundaryAndTypes

/-! ### 3. Midpoints, Shortest-Path Confinement, and Spine Projections -/

section MidpointsAndProjections

variable {V : Type*} [Fintype V]

/-- Canonical attachment data `(x, y, α, β)` for a Type A or Type B component `H`, with `x ≠ y` in
`compVerts H`, `α, β ∈ junctionSetM hG hc`, `G.Adj x α`, `G.Adj y β`, and `α ≠ β` iff Type A. -/
theorem exists_attach_of_typeAB {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) :
    ∃ x : compVerts H, ∃ y : compVerts H, ∃ α β : V,
      x ≠ y ∧ α ∈ junctionSetM hG hc ∧ β ∈ junctionSetM hG hc ∧
      G.Adj x.1 α ∧ G.Adj y.1 β ∧
      ∀ p ∈ compBoundaryPairs H, p = (x.1, α) ∨ p = (y.1, β) := by
  classical
  rcases hAB with ⟨hcard, x, hx, y, hy, α, hα, β, hβ, hxy, _, hxa, hyb⟩ |
    ⟨hcard, x, hx, y, hy, α, hα, hxy, hxa, hyb⟩
  · refine ⟨⟨x, hx⟩, ⟨y, hy⟩, α, β, fun h ↦ hxy (congrArg Subtype.val h), hα, hβ, hxa, hyb, ?_⟩
    have heq := eq_pair_compBoundaryPairs hcard (p₁ := (x, α)) (p₂ := (y, β))
      (mem_compBoundaryPairs_iff.mpr ⟨hx, hα, hxa⟩)
      (mem_compBoundaryPairs_iff.mpr ⟨hy, hβ, hyb⟩) (fun h ↦ hxy (congrArg Prod.fst h))
    intro p hp; rw [heq] at hp; simpa using hp
  · refine ⟨⟨x, hx⟩, ⟨y, hy⟩, α, α, fun h ↦ hxy (congrArg Subtype.val h), hα, hα, hxa, hyb, ?_⟩
    have heq := eq_pair_compBoundaryPairs hcard (p₁ := (x, α)) (p₂ := (y, α))
      (mem_compBoundaryPairs_iff.mpr ⟨hx, hα, hxa⟩)
      (mem_compBoundaryPairs_iff.mpr ⟨hy, hα, hyb⟩) (fun h ↦ hxy (congrArg Prod.fst h))
    intro p hp; rw [heq] at hp; simpa using hp

private lemma exists_balanced_midpoint {W : Type*} {T : SimpleGraph W} (hT : T.IsTree) (x y : W) :
    ∃ ρ : W, ρ ∈ (hT.uniquePath x y).support ∧
      T.dist x ρ ≤ T.dist y ρ + 1 ∧ T.dist y ρ ≤ T.dist x ρ + 1 := by
  classical
  let p := hT.uniquePath x y
  let k := p.length / 2
  have hk : k ≤ p.length := Nat.div_le_self _ _
  let ρ := p.getVert k
  have hρ : ρ ∈ p.support := p.getVert_mem_support k
  have hp_len : p.length = T.dist x y := hT.uniquePath_length_eq_dist x y
  have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hρ
  have hdx : T.dist x ρ = k := by
    have htake : (p.takeUntil ρ hρ).length = k := by
      have hp_path : p.IsPath := hT.uniquePath_isPath x y
      have hidx : p.support.idxOf ρ = k := by
        have hlen_s : k < p.support.length := by rw [Walk.length_support]; omega
        have hget : p.support[k]'hlen_s = ρ := Walk.support_getElem_eq_getVert p hlen_s
        rw [← hget, List.Nodup.idxOf_getElem hp_path.support_nodup]
      have hlen_take : (p.takeUntil ρ hρ).length = p.support.idxOf ρ := by
        have hget_t : p.getVert (p.takeUntil ρ hρ).length = ρ := by
          have hsp : (p.takeUntil ρ hρ).append (p.dropUntil ρ hρ) = p := Walk.take_spec p hρ
          calc p.getVert (p.takeUntil ρ hρ).length
              = ((p.takeUntil ρ hρ).append (p.dropUntil ρ hρ)).getVert
                  (p.takeUntil ρ hρ).length := by rw [hsp]
            _ = ρ := by rw [Walk.getVert_append]; simp
        have hlen_le : (p.takeUntil ρ hρ).length ≤ p.length := by
          have hsp := congrArg Walk.length (Walk.take_spec p hρ)
          rw [Walk.length_append] at hsp; omega
        have hlen_lt : (p.takeUntil ρ hρ).length < p.support.length := by
          rw [Walk.length_support]; omega
        have hget2 : p.support[(p.takeUntil ρ hρ).length]'hlen_lt = ρ := by
          rw [Walk.support_getElem_eq_getVert]; exact hget_t
        have hidx2 :=
          List.Nodup.idxOf_getElem hp_path.support_nodup (i := (p.takeUntil ρ hρ).length) hlen_lt
        rw [hget2] at hidx2; exact hidx2.symm
      exact hlen_take.trans hidx
    rw [← hT.uniquePath_length_eq_dist x ρ,
      ← hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath x y).takeUntil hρ)]
    exact htake
  have hdy : T.dist y ρ = p.length - k := by rw [SimpleGraph.dist_comm]; omega
  refine ⟨ρ, hρ, ?_, ?_⟩ <;> omega

private lemma exists_compMidpoint {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) :
    ∃ ρ : compVerts H, ∀ x y : compVerts H, ∀ α β : V,
      x ≠ y → α ∈ junctionSetM hG hc → β ∈ junctionSetM hG hc →
      G.Adj x.1 α → G.Adj y.1 β →
      ρ ∈ ((isTree_compGraph H).uniquePath x y).support ∧
        (compGraph H).dist x ρ ≤ (compGraph H).dist y ρ + 1 ∧
        (compGraph H).dist y ρ ≤ (compGraph H).dist x ρ + 1 := by
  obtain ⟨x₀, y₀, α₀, β₀, hxy₀, hα₀, hβ₀, hxa₀, hyb₀, huniq⟩ := exists_attach_of_typeAB hAB
  obtain ⟨ρ, hρp, hd1, hd2⟩ := exists_balanced_midpoint (isTree_compGraph H) x₀ y₀
  refine ⟨ρ, fun x y α β hxy hα hβ hxa hyb ↦ ?_⟩
  have h1 := huniq (x.1, α) (mem_compBoundaryPairs_iff.mpr ⟨x.2, hα, hxa⟩)
  have h2 := huniq (y.1, β) (mem_compBoundaryPairs_iff.mpr ⟨y.2, hβ, hyb⟩)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hxy (Subtype.ext ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))).elim
  · have hx : x = x₀ := Subtype.ext (congrArg Prod.fst h1)
    have hy : y = y₀ := Subtype.ext (congrArg Prod.fst h2)
    rw [hx, hy]; exact ⟨hρp, hd1, hd2⟩
  · have hx : x = y₀ := Subtype.ext (congrArg Prod.fst h1)
    have hy : y = x₀ := Subtype.ext (congrArg Prod.fst h2)
    rw [hx, hy, ← (isTree_compGraph H).uniquePath_reverse x₀ y₀, Walk.support_reverse,
      List.mem_reverse]
    exact ⟨hρp, hd2, hd1⟩
  · exact (hxy (Subtype.ext ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))).elim

/-- The chosen balanced midpoint `ρ_H ∈ compVerts H` on the spine between the two distinct
`H`-attachment vertices of a Type A or Type B component `H`. -/
noncomputable def compMidpoint {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) : compVerts H :=
  (exists_compMidpoint hAB).choose

/-- Specification of `compMidpoint`: lies on `P_{xy}` with `|dist_H x ρ - dist_H y ρ| ≤ 1`. -/
theorem compMidpoint_spec {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H)
    {x y : compVerts H} {α β : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hβ : β ∈ junctionSetM hG hc)
    (hxa : G.Adj x.1 α) (hyb : G.Adj y.1 β) :
    compMidpoint hAB ∈ ((isTree_compGraph H).uniquePath x y).support ∧
      (compGraph H).dist x (compMidpoint hAB) ≤ (compGraph H).dist y (compMidpoint hAB) + 1 ∧
      (compGraph H).dist y (compMidpoint hAB) ≤ (compGraph H).dist x (compMidpoint hAB) + 1 :=
  (exists_compMidpoint hAB).choose_spec x y α β hxy hα hβ hxa hyb

/-- The set `P` of balanced midpoints `ρ_H` across all Type A and Type B components `H` of `G \ M`.
-/
noncomputable def midpointSetP {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) : Finset V :=
  (Set.toFinite {v : V | ∃ (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent)
    (hAB : IsTypeAComp H ∨ IsTypeBComp H), v = (compMidpoint hAB).1}).toFinset

/-- Membership characterization for `midpointSetP`. -/
@[simp] theorem mem_midpointSetP_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) {v : V} :
    v ∈ midpointSetP hG hc ↔
      ∃ (H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent)
        (hAB : IsTypeAComp H ∨ IsTypeBComp H), v = (compMidpoint hAB).1 := by
  simp [midpointSetP]

/-- `midpointSetP` has cardinality equal to the number of Type A and Type B components. -/
theorem card_midpointSetP_eq_card_typeAB {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (midpointSetP hG hc).card =
      (Set.toFinite {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent |
        IsTypeAComp H ∨ IsTypeBComp H}).toFinset.card := by
  refine (Finset.card_bij (fun H hH ↦ (compMidpoint ((Set.Finite.mem_toFinset _).mp hH)).1)
    (fun H hH ↦ (mem_midpointSetP_iff hG hc).mpr ⟨H, (Set.Finite.mem_toFinset _).mp hH, rfl⟩)
    (fun H₁ h₁ H₂ h₂ heq ↦ ?_) (fun v hv ↦ ?_)).symm
  · have hmem₁ : (compMidpoint ((Set.Finite.mem_toFinset _).mp h₁)).1 ∈ compVerts H₁ :=
      (compMidpoint _).2
    have hmem₂ : (compMidpoint ((Set.Finite.mem_toFinset _).mp h₂)).1 ∈ compVerts H₂ :=
      (compMidpoint _).2
    exact eq_of_mem_compVerts hmem₁ (heq ▸ hmem₂)
  · obtain ⟨H, hAB, rfl⟩ := (mem_midpointSetP_iff hG hc).mp hv
    exact ⟨H, (Set.Finite.mem_toFinset _).mpr hAB, rfl⟩

omit [Fintype V] in
/-- First-exit decomposition of a walk leaving a subset `S`. -/
theorem walk_first_exit_in_S {G : SimpleGraph V} {S : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) (hout : ∃ z ∈ p.support, z ∉ S) :
    ∃ x : S, ∃ α ∉ S, G.Adj x.1 α ∧
      ∃ p₁ : (G.induce S).Walk ⟨u, hu⟩ x, ∃ p₂ : G.Walk α v,
        p₁.length + 1 + p₂.length = p.length := by
  classical
  induction p with
  | nil => obtain ⟨z, hz, hzS⟩ := hout; exact (hzS (List.mem_singleton.mp hz ▸ hu)).elim
  | @cons u₁ u₂ _ hadj q ih =>
    by_cases hu₂ : u₂ ∈ S
    · obtain ⟨z, hz, hzS⟩ := hout
      have hz' : z ∈ q.support := (List.mem_cons.mp hz).resolve_left (fun h ↦ hzS (h ▸ hu))
      obtain ⟨x, α, hα, hxa, p₁, p₂, hlen⟩ := ih hu₂ ⟨z, hz', hzS⟩
      have hadjS : (G.induce S).Adj ⟨u₁, hu⟩ ⟨u₂, hu₂⟩ := hadj
      exact ⟨x, α, hα, hxa, .cons hadjS p₁, p₂, by simp only [Walk.length_cons]; omega⟩
    · exact ⟨⟨u₁, hu⟩, u₂, hu₂, hadj, .nil, q,
        by simp only [Walk.length_nil, Walk.length_cons]; omega⟩

omit [Fintype V] in
/-- Exit-and-reentry length lower bound for a walk between vertices of `S` leaving `S`. -/
theorem walk_exit_entry_in_S {G : SimpleGraph V} {S : Set V} {a b : S}
    (w : G.Walk a.1 b.1) (hout : ∃ z ∈ w.support, z ∉ S) :
    ∃ x y : S, ∃ α ∉ S, ∃ β ∉ S, G.Adj x.1 α ∧ G.Adj y.1 β ∧
      (G.induce S).dist a x + 1 + G.dist α β + 1 + (G.induce S).dist y b ≤ w.length := by
  obtain ⟨x, α, hαS, hxa, p₁, p₂, hlen1⟩ := walk_first_exit_in_S w a.2 hout
  have hα_out : ∃ z ∈ p₂.reverse.support, z ∉ S := ⟨α, p₂.reverse.end_mem_support, hαS⟩
  obtain ⟨y, β, hβS, hyb, r₁, r₂, hlen2⟩ := walk_first_exit_in_S p₂.reverse b.2 hα_out
  have hd1 : (G.induce S).dist a x ≤ p₁.length := (G.induce S).dist_le p₁
  have hd2 : G.dist α β ≤ r₂.reverse.length := G.dist_le r₂.reverse
  have hd3 : (G.induce S).dist y b ≤ r₁.reverse.length := (G.induce S).dist_le r₁.reverse
  rw [Walk.length_reverse] at hd2 hd3; rw [Walk.length_reverse] at hlen2
  exact ⟨x, y, α, hαS, β, hβS, hxa, hyb, by omega⟩

omit [Fintype V] in
/-- Ambient distance in `G` is at most induced-subgraph distance when reachable. -/
theorem dist_le_induce_dist {G : SimpleGraph V} {S : Set V} {a b : S}
    (hr : (G.induce S).Reachable a b) : G.dist a.1 b.1 ≤ (G.induce S).dist a b := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hle := G.dist_le (p.map (Embedding.induce S).toHom)
  rwa [Walk.length_map, hp] at hle


end MidpointsAndProjections

end Papers.arxiv_2111_07845

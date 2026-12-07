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

public import Papers.arxiv_2111_07845.ResolvingBasisProps

/-!
# Component Basis Union Bound and Global Cardinality Bound on `S`

Formalizes the cycle-rank bound on Type B components and non-representative two-border Type C
endpoint-path components, the exterior-major-vertex terminal-degree bound on non-representative
single-border Type C endpoint-path components, the union bound
`|⋃_H S_H| ≤ lowerBoundL G + G.cyclomaticNumber`, and the global resolving-set size bound
`|S| ≤ lowerBoundL G + 6 * G.cyclomaticNumber` from Section 3.3 of Bousquet, Deschamps, Parreau,
and Pelayo (`arXiv:2111.07845v2`, `main.tex`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2111_07845.disjoint_compBoundaryEdges`,
  `Papers.arxiv_2111_07845.typeBCompFinset`,
  `Papers.arxiv_2111_07845.extraTwoBorderTypeCFinset`,
  `Papers.arxiv_2111_07845.card_typeBCompFinset_add_card_extraTwoBorderTypeCFinset_le`,
  `Papers.arxiv_2111_07845.card_typeBCompFinset_le`
* `Papers.arxiv_2111_07845.extraSingleBorderTypeCAt`,
  `Papers.arxiv_2111_07845.card_extraSingleBorderTypeCAt_add_one_le_of_nonempty`,
  `Papers.arxiv_2111_07845.card_extraSingleBorderTypeCAt_le`,
  `Papers.arxiv_2111_07845.extraSingleBorderTypeCFinset`,
  `Papers.arxiv_2111_07845.card_extraSingleBorderTypeCFinset_le`
* `Papers.arxiv_2111_07845.not_isPathGraph_of_cyclomaticNumber_pos`,
  `Papers.arxiv_2111_07845.lowerBoundL_eq_sum_junctionSetM_add_sum_comp`,
  `Papers.arxiv_2111_07845.card_compBasisUnion_le`,
  `Papers.arxiv_2111_07845.card_midpointSetP_add_three_le`,
  `Papers.arxiv_2111_07845.card_midpointSetP_le_three_mul`,
  `Papers.arxiv_2111_07845.card_resolvingSetS_le_sub_five`,
  `Papers.arxiv_2111_07845.card_resolvingSetS_le`

## Source correspondence

* `main.tex`: Lemma `` (lines 686–707) and size
  aggregation in the proof of Theorem `` (lines 654, 711–713).

## Formalization Notes

In the proof of Lemma `` (`main.tex` line 699), a path component `H` of `G \ M`
attached by an endpoint `x_H` of `H` can also have two border vertices `{m₁, m₂}` in `M` (`|∂H| =
2`). Grouping endpoint-attached Type C paths by their full border `compBorderM H` (via
`typeCEndpointRep`) handles both single-border classes (absorbed into `terminalDegree G m - 1` for
`m ∈ M`) and two-border classes (jointly bounded with Type B components by `G.cyclomaticNumber`
via connected boundary-edge deletion), preserving the exact inequality
`(compBasisUnion hG hc).card ≤ lowerBoundL G + G.cyclomaticNumber`.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Cycle-Rank Bound on Type B and Extra Two-Border Type-C Endpoint Paths -/

section CycleRankBound

variable {V : Type*} [Fintype V]

/-- Distinct connected components of `G \ M` have disjoint sets of boundary edges. -/
theorem disjoint_compBoundaryEdges {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H₁ H₂ : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hne : H₁ ≠ H₂) :
    Disjoint (compBoundaryEdges H₁) (compBoundaryEdges H₂) :=
  Finset.disjoint_left.mpr fun _ he₁ he₂ ↦ by
    obtain ⟨u₁, hu₁, m₁, hm₁, _, rfl⟩ := mem_compBoundaryEdges_iff.mp he₁
    obtain ⟨u₂, hu₂, m₂, hm₂, _, heq⟩ := mem_compBoundaryEdges_iff.mp he₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hne (eq_of_mem_compVerts hu₁ hu₂)
    · exact compVerts_subset_compl_junctionSetM H₁ hu₁ hm₂

/-- Every boundary edge of a component `H` of `G \ M` is an edge of `G`. -/
theorem mem_edgeSet_of_mem_compBoundaryEdges {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {e : Sym2 V}
    (he : e ∈ compBoundaryEdges H) : e ∈ G.edgeSet := by
  obtain ⟨u, _, m, _, hadj, rfl⟩ := mem_compBoundaryEdges_iff.mp he
  exact G.mem_edgeSet.mpr hadj

/-- Finset of all connected components `H` of `G \ M` having Type B. -/
noncomputable def typeBCompFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    Finset ((G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :=
  (Set.toFinite {H | IsTypeBComp H}).toFinset

/-- Definitional expansion of `typeBCompFinset`. -/
theorem typeBCompFinset_def {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    typeBCompFinset hG hc = (Set.toFinite {H | IsTypeBComp H}).toFinset := by rfl

/-- Membership characterization for `typeBCompFinset`. -/
@[simp] theorem mem_typeBCompFinset_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} :
    H ∈ typeBCompFinset hG hc ↔ IsTypeBComp H := by
  simp [typeBCompFinset]

/-- Finset of non-representative Type C endpoint-path components `H` of `G \ M` with
`(compBorderM H).card = 2`. -/
noncomputable def extraTwoBorderTypeCFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    Finset ((G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :=
  (Set.toFinite {H | ∃ hEnd : IsTypeCEndpointPath H,
    (compBorderM H).card = 2 ∧
      H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩}).toFinset

/-- Definitional expansion of `extraTwoBorderTypeCFinset`. -/
theorem extraTwoBorderTypeCFinset_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    extraTwoBorderTypeCFinset hG hc =
      (Set.toFinite {H | ∃ hEnd : IsTypeCEndpointPath H,
        (compBorderM H).card = 2 ∧
          H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩}).toFinset := by rfl

/-- Membership characterization for `extraTwoBorderTypeCFinset`. -/
@[simp] theorem mem_extraTwoBorderTypeCFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} :
    H ∈ extraTwoBorderTypeCFinset hG hc ↔
      ∃ hEnd : IsTypeCEndpointPath H,
        (compBorderM H).card = 2 ∧ H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩ := by
  simp [extraTwoBorderTypeCFinset]

private lemma typeCEndpointRep_congr {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber} {B₁ B₂ : Finset V} (hB : B₁ = B₂)
    (h₁ : ∃ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
      IsTypeCEndpointPath H' ∧ compBorderM H' = B₁)
    (h₂ : ∃ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
      IsTypeCEndpointPath H' ∧ compBorderM H' = B₂) :
    typeCEndpointRep B₁ h₁ = typeCEndpointRep B₂ h₂ := by
  subst hB; rfl

private lemma adj_typeCAttach_of_mem_compBorderM {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC : IsTypeCComp H) {m : V} (hm : m ∈ compBorderM H) :
    m ∈ junctionSetM hG hc ∧ G.Adj (typeCAttach hC).1 m ∧
      s((typeCAttach hC).1, m) ∈ compBoundaryEdges H := by
  obtain ⟨hmM, u, huH, hum⟩ := mem_compBorderM_iff.mp hm
  have hux : (⟨u, huH⟩ : compVerts H) = typeCAttach hC :=
    eq_typeCAttach_of_mem_compAttachSet hC (mem_compAttachSet_iff.mpr ⟨m, hmM, hum⟩)
  have hadj : G.Adj (typeCAttach hC).1 m := congrArg Subtype.val hux ▸ hum
  exact ⟨hmM, hadj, mem_compBoundaryEdges_iff.mpr ⟨_, (typeCAttach hC).2, m, hmM, hadj, rfl⟩⟩

private lemma sym2_ne_of_left_ne_of_mem_compVerts {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    {x y α : V} (hx : x ∈ compVerts H) (hα : α ∈ junctionSetM hG hc) (hxy : x ≠ y) :
    s(x, α) ≠ s(y, α) := fun heq ↦ by
  rcases Sym2.eq_iff.mp heq with ⟨h, _⟩ | ⟨h, _⟩
  · exact hxy h
  · exact compVerts_subset_compl_junctionSetM H hx (h ▸ hα)

private lemma sym2_ne_of_right_ne_of_mem_compVerts {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    {x m₁ m₂ : V} (hx : x ∈ compVerts H) (hm₁ : m₁ ∈ junctionSetM hG hc) (hm₁₂ : m₁ ≠ m₂) :
    s(x, m₁) ≠ s(x, m₂) := fun heq ↦ by
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h⟩
  · exact hm₁₂ h
  · exact compVerts_subset_compl_junctionSetM H hx (h ▸ hm₁)

private lemma reachable_deleteEdges_of_mem_compVerts {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {D : Set (Sym2 V)}
    (hD : ∀ e ∈ D, ∃ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
      e ∈ compBoundaryEdges H')
    {x y : V} (hx : x ∈ compVerts H) (hy : y ∈ compVerts H) :
    (G.deleteEdges D).Reachable x y := by
  have hwalk : ∀ {a b : compVerts H} (_ : (compGraph H).Walk a b),
      (G.deleteEdges D).Reachable a.1 b.1 := fun p ↦ by
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b _ hadj _ ih =>
      have hnotD : s(a.1, b.1) ∉ D := fun heD ↦ by
        obtain ⟨H', heB⟩ := hD _ heD
        obtain ⟨u, _, m, hmM, _, heq⟩ := mem_compBoundaryEdges_iff.mp heB
        rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact compVerts_subset_compl_junctionSetM H b.2 hmM
        · exact compVerts_subset_compl_junctionSetM H a.2 hmM
      exact (deleteEdges_adj.mpr ⟨compGraph_adj.mp hadj, hnotD⟩).reachable.trans ih
  obtain ⟨p⟩ := (isTree_compGraph H).connected ⟨x, hx⟩ ⟨y, hy⟩
  exact hwalk p

private lemma exists_deletable_boundary_edge {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hH : H ∈ typeBCompFinset hG hc ∨ H ∈ extraTwoBorderTypeCFinset hG hc) :
    ∃ u m : V, s(u, m) ∈ compBoundaryEdges H ∧
      ∀ D : Set (Sym2 V),
        (∀ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
          ∀ e ∈ compBoundaryEdges H', e ∈ D →
            (H' ∈ typeBCompFinset hG hc ∨ H' ∈ extraTwoBorderTypeCFinset hG hc) ∧
            (H' = H → e = s(u, m))) →
        (∀ e ∈ D, ∃ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
          e ∈ compBoundaryEdges H') →
        (G.deleteEdges D).Reachable u m := by
  rcases hH with hB | hC2
  · obtain ⟨_, x, hx, y, hy, α, hα, hxy, hxa, hya⟩ := mem_typeBCompFinset_iff.mp hB
    have he_x : s(x, α) ∈ compBoundaryEdges H :=
      mem_compBoundaryEdges_iff.mpr ⟨x, hx, α, hα, hxa, rfl⟩
    have he_y : s(y, α) ∈ compBoundaryEdges H :=
      mem_compBoundaryEdges_iff.mpr ⟨y, hy, α, hα, hya, rfl⟩
    have hne_xy : s(y, α) ≠ s(x, α) :=
      (sym2_ne_of_left_ne_of_mem_compVerts hx hα hxy).symm
    refine ⟨x, α, he_x, fun D hD_uniq hD_mem ↦ ?_⟩
    have hyα_notD : s(y, α) ∉ D := fun hyD ↦ hne_xy ((hD_uniq H _ he_y hyD).2 rfl)
    exact (reachable_deleteEdges_of_mem_compVerts hD_mem hx hy).trans
      (deleteEdges_adj.mpr ⟨hya, hyα_notD⟩).reachable
  · obtain ⟨hEnd, hcard2, _⟩ := mem_extraTwoBorderTypeCFinset_iff.mp hC2
    obtain ⟨m₁, m₂, hm₁B, hm₂B, hm₁₂⟩ :=
      Finset.one_lt_card_iff.mp (by omega : 1 < (compBorderM H).card)
    let x := (typeCAttach hEnd.isTypeCComp).1
    obtain ⟨hm₁M, hxm₁, he₁⟩ := adj_typeCAttach_of_mem_compBorderM hEnd.isTypeCComp hm₁B
    obtain ⟨_, _, he₂⟩ := adj_typeCAttach_of_mem_compBorderM hEnd.isTypeCComp hm₂B
    have hne_12 : s(x, m₁) ≠ s(x, m₂) :=
      sym2_ne_of_right_ne_of_mem_compVerts (typeCAttach hEnd.isTypeCComp).2 hm₁M hm₁₂
    refine ⟨x, m₂, he₂, fun D hD_uniq _ ↦ ?_⟩
    have he₁_notD : s(x, m₁) ∉ D := fun h1D ↦ hne_12 ((hD_uniq H _ he₁ h1D).2 rfl)
    let H₀ := typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩
    obtain ⟨hEnd₀, hBM₀⟩ := typeCEndpointRep_spec (compBorderM H) ⟨H, hEnd, rfl⟩
    have hH₀_not : ¬ (H₀ ∈ typeBCompFinset hG hc ∨ H₀ ∈ extraTwoBorderTypeCFinset hG hc) := by
      rintro (hB₀ | hC2₀)
      · exact not_isTypeBComp_and_isTypeCComp H₀
          ⟨mem_typeBCompFinset_iff.mp hB₀, hEnd₀.isTypeCComp⟩
      · obtain ⟨hEnd₀', _, hne₀⟩ := mem_extraTwoBorderTypeCFinset_iff.mp hC2₀
        exact hne₀ (typeCEndpointRep_congr hBM₀.symm ⟨H, hEnd, rfl⟩ ⟨H₀, hEnd₀', rfl⟩)
    obtain ⟨_, hx₀m₁, he₀₁⟩ :=
      adj_typeCAttach_of_mem_compBorderM hEnd₀.isTypeCComp (hBM₀.symm ▸ hm₁B)
    obtain ⟨_, hx₀m₂, he₀₂⟩ :=
      adj_typeCAttach_of_mem_compBorderM hEnd₀.isTypeCComp (hBM₀.symm ▸ hm₂B)
    have he₀₁_notD : s(m₁, (typeCAttach hEnd₀.isTypeCComp).1) ∉ D := fun hD₀ ↦
      hH₀_not (hD_uniq H₀ _ he₀₁ (Sym2.eq_swap ▸ hD₀)).1
    have he₀₂_notD : s((typeCAttach hEnd₀.isTypeCComp).1, m₂) ∉ D := fun hD₀ ↦
      hH₀_not (hD_uniq H₀ _ he₀₂ hD₀).1
    exact (deleteEdges_adj.mpr ⟨hxm₁, he₁_notD⟩).reachable.trans
      ((deleteEdges_adj.mpr ⟨hx₀m₁.symm, he₀₁_notD⟩).reachable.trans
        (deleteEdges_adj.mpr ⟨hx₀m₂, he₀₂_notD⟩).reachable)

/-- The total number of Type B components and non-representative two-border Type C endpoint-path
components of `G \ M` is at most `G.cyclomaticNumber`. -/
theorem card_typeBCompFinset_add_card_extraTwoBorderTypeCFinset_le
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (typeBCompFinset hG hc).card + (extraTwoBorderTypeCFinset hG hc).card ≤
      G.cyclomaticNumber := by
  classical
  let S_del := typeBCompFinset hG hc ∪ extraTwoBorderTypeCFinset hG hc
  have hdisj_BC : Disjoint (typeBCompFinset hG hc) (extraTwoBorderTypeCFinset hG hc) :=
    Finset.disjoint_left.mpr fun H hB hC2 ↦
      not_isTypeBComp_and_isTypeCComp H ⟨mem_typeBCompFinset_iff.mp hB,
        (mem_extraTwoBorderTypeCFinset_iff.mp hC2).choose.isTypeCComp⟩
  let uCh : {H // H ∈ S_del} → V :=
    fun H ↦ (exists_deletable_boundary_edge (Finset.mem_union.mp H.2)).choose
  let mCh : {H // H ∈ S_del} → V :=
    fun H ↦ (exists_deletable_boundary_edge (Finset.mem_union.mp H.2)).choose_spec.choose
  let eCh : {H // H ∈ S_del} → Sym2 V := fun H ↦ s(uCh H, mCh H)
  have heCh_mem : ∀ H : {H // H ∈ S_del}, eCh H ∈ compBoundaryEdges H.1 :=
    fun H ↦ (exists_deletable_boundary_edge (Finset.mem_union.mp H.2)).choose_spec.choose_spec.1
  have hinj : Set.InjOn eCh (S_del.attach : Set {H // H ∈ S_del}) :=
    fun H₁ _ H₂ _ heq ↦ Subtype.ext (by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_compBoundaryEdges hne) (heCh_mem H₁)
        (heq ▸ heCh_mem H₂))
  let D : Finset (Sym2 V) := S_del.attach.image eCh
  have hD_card : D.card =
      (typeBCompFinset hG hc).card + (extraTwoBorderTypeCFinset hG hc).card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach,
      Finset.card_union_of_disjoint hdisj_BC]
  have hD_sub : D ⊆ G.edgeFinset := fun e he ↦ by
    obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_edgeFinset.mpr (mem_edgeSet_of_mem_compBoundaryEdges (heCh_mem H))
  have hD_mem : ∀ e ∈ (D : Set (Sym2 V)),
      ∃ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
        e ∈ compBoundaryEdges H' := fun e he ↦ by
    obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    exact ⟨H.1, heCh_mem H⟩
  have hD_uniq : ∀ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
      ∀ e ∈ compBoundaryEdges H', e ∈ (D : Set (Sym2 V)) →
        (H' ∈ typeBCompFinset hG hc ∨ H' ∈ extraTwoBorderTypeCFinset hG hc) ∧
        ∀ hH' : H' ∈ S_del, e = eCh ⟨H', hH'⟩ := fun H' e heB heD ↦ by
    obtain ⟨H, _, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp heD)
    have hHH' : H.1 = H' := by
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_compBoundaryEdges hne) (heCh_mem H) (heq ▸ heB)
    refine ⟨Finset.mem_union.mp (hHH' ▸ H.2), fun hH' ↦ ?_⟩
    have hsub_eq : H = ⟨H', hH'⟩ := Subtype.ext hHH'
    exact heq.symm.trans (congrArg eCh hsub_eq)
  have hadj_reach : ∀ a b : V, G.Adj a b →
      (G.deleteEdges (D : Set (Sym2 V))).Reachable a b := fun a b hab ↦ by
    by_cases habD : s(a, b) ∈ (D : Set (Sym2 V))
    · obtain ⟨H, _, heq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp habD)
      have hreach_H : (G.deleteEdges (D : Set (Sym2 V))).Reachable (uCh H) (mCh H) :=
        (exists_deletable_boundary_edge (Finset.mem_union.mp H.2)).choose_spec.choose_spec.2
          (D : Set (Sym2 V))
          (fun H' e heB heD ↦ ⟨(hD_uniq H' e heB heD).1,
            fun hH'H ↦ by subst hH'H; exact (hD_uniq H.1 e heB heD).2 H.2⟩)
          hD_mem
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hreach_H
      · exact hreach_H.symm
    · exact (deleteEdges_adj.mpr ⟨hab, habD⟩).reachable
  have hG' : (G.deleteEdges (D : Set (Sym2 V))).Connected := by
    have : Nonempty V := hG.nonempty
    refine Connected.mk fun u v ↦ ?_
    obtain ⟨p⟩ := hG u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b _ hab _ ih => exact (hadj_reach a b hab).trans ih
  have hedge_eq : (G.deleteEdges (D : Set (Sym2 V))).edgeFinset = G.edgeFinset \ D := by
    ext e; simp
  have hcard_ed : (G.deleteEdges (D : Set (Sym2 V))).edgeFinset.card + D.card =
      G.edgeFinset.card := by
    rw [hedge_eq, ← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      Finset.sdiff_union_of_subset hD_sub]
  have h1 := hG.cyclomaticNumber_add_card_verts
  have h2 := hG'.cyclomaticNumber_add_card_verts
  omega

/-- The number of Type B components of `G \ M` is at most `G.cyclomaticNumber`. -/
theorem card_typeBCompFinset_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (typeBCompFinset hG hc).card ≤ G.cyclomaticNumber :=
  (Nat.le_add_right _ _).trans (card_typeBCompFinset_add_card_extraTwoBorderTypeCFinset_le hG hc)

end CycleRankBound

/-! ### 2. Single-Border Type-C Endpoint Paths Bound via `M`-Major Vertices -/

section SingleBorderTypeCBound

variable {V : Type*} [Fintype V]

/-- Finset of non-representative Type C endpoint-path components `H` of `G \ M` whose border
`compBorderM H` equals `{m}`. -/
noncomputable def extraSingleBorderTypeCAt {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) (m : V) :
    Finset ((G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :=
  (Set.toFinite {H | ∃ hEnd : IsTypeCEndpointPath H,
    compBorderM H = {m} ∧ H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩}).toFinset

/-- Definitional expansion of `extraSingleBorderTypeCAt`. -/
theorem extraSingleBorderTypeCAt_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) (m : V) :
    extraSingleBorderTypeCAt hG hc m =
      (Set.toFinite {H | ∃ hEnd : IsTypeCEndpointPath H,
        compBorderM H = {m} ∧ H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩}).toFinset := by
  rfl

/-- Membership characterization for `extraSingleBorderTypeCAt`. -/
@[simp] theorem mem_extraSingleBorderTypeCAt_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber} {m : V}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} :
    H ∈ extraSingleBorderTypeCAt hG hc m ↔
      ∃ hEnd : IsTypeCEndpointPath H,
        compBorderM H = {m} ∧ H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩ := by
  simp [extraSingleBorderTypeCAt]

/-- Whenever `extraSingleBorderTypeCAt hG hc m` is nonempty, `m` is an exterior major vertex of
`G` and `(extraSingleBorderTypeCAt hG hc m).card + 1 ≤ terminalDegree G m`. -/
theorem card_extraSingleBorderTypeCAt_add_one_le_of_nonempty {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber} {m : V}
    (hne : (extraSingleBorderTypeCAt hG hc m).Nonempty) :
    (extraSingleBorderTypeCAt hG hc m).card + 1 ≤ terminalDegree G m ∧
      IsExteriorMajorVertex G m := by
  classical
  obtain ⟨H₁, hH₁⟩ := hne
  obtain ⟨hEnd₁, hbm₁, _⟩ := mem_extraSingleBorderTypeCAt_iff.mp hH₁
  let hex : ∃ H' : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
      IsTypeCEndpointPath H' ∧ compBorderM H' = {m} := ⟨H₁, hEnd₁, hbm₁⟩
  let H₀ := typeCEndpointRep {m} hex
  obtain ⟨hEnd₀, hbm₀⟩ := typeCEndpointRep_spec {m} hex
  let C1_all : Finset ((G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :=
    (Set.toFinite {H | IsTypeCEndpointPath H ∧ compBorderM H = {m}}).toFinset
  have hH₀_mem : H₀ ∈ C1_all := (Set.Finite.mem_toFinset _).mpr ⟨hEnd₀, hbm₀⟩
  have herase_eq : extraSingleBorderTypeCAt hG hc m = C1_all.erase H₀ := by
    ext H
    simp only [mem_extraSingleBorderTypeCAt_iff, Finset.mem_erase, C1_all,
      Set.Finite.mem_toFinset, Set.mem_ofPred]
    refine ⟨fun ⟨hEnd, hbm, hne'⟩ ↦ ⟨fun heq ↦ hne' ?_, hEnd, hbm⟩,
      fun ⟨hne', hEnd, hbm⟩ ↦ ⟨hEnd, hbm, fun heq ↦ hne' ?_⟩⟩
    · exact heq.trans (typeCEndpointRep_congr hbm.symm hex ⟨H, hEnd, rfl⟩)
    · exact heq.trans (typeCEndpointRep_congr hbm ⟨H, hEnd, rfl⟩ hex)
  have hcard_add : (extraSingleBorderTypeCAt hG hc m).card + 1 = C1_all.card := by
    rw [herase_eq, Finset.card_erase_add_one hH₀_mem]
  let Tset : Finset V := (Set.toFinite {u : V | IsTerminalOf G u m}).toFinset
  have hTset_card : Tset.card = terminalDegree G m := by
    rw [terminalDegree_def, ← Set.ncard_coe_finset Tset]
    congr 1; ext u; simp [Tset]
  let fEnd : {H // H ∈ C1_all} → V :=
    fun H ↦ (farEndpoint ((Set.Finite.mem_toFinset _).mp H.2).1).1
  have hf_inj : Set.InjOn fEnd (C1_all.attach : Set {H // H ∈ C1_all}) :=
    fun Ha _ Hb _ heq ↦ Subtype.ext (by
      have hHa : fEnd Ha ∈ compVerts Ha.1 :=
        (farEndpoint ((Set.Finite.mem_toFinset _).mp Ha.2).1).2
      have hHb : fEnd Hb ∈ compVerts Hb.1 :=
        (farEndpoint ((Set.Finite.mem_toFinset _).mp Hb.2).1).2
      rw [heq] at hHa
      exact eq_of_mem_compVerts hHa hHb)
  have hf_sub : C1_all.attach.image fEnd ⊆ Tset := fun u hu ↦ by
    obtain ⟨H, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hEnd, hbm⟩ := (Set.Finite.mem_toFinset _).mp H.2
    exact (Set.Finite.mem_toFinset _).mpr
      (isTerminalOf_farEndpoint_of_compBorderM_eq_singleton hEnd hbm)
  have hle_ter : C1_all.card ≤ terminalDegree G m := by
    calc C1_all.card = C1_all.attach.card := Finset.card_attach.symm
      _ = (C1_all.attach.image fEnd).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ Tset.card := Finset.card_le_card hf_sub
      _ = terminalDegree G m := hTset_card
  have hbound : (extraSingleBorderTypeCAt hG hc m).card + 1 ≤ terminalDegree G m :=
    hcard_add ▸ hle_ter
  have hpos : 0 < terminalDegree G m := by omega
  exact ⟨hbound, isExteriorMajorVertex_iff.mpr ⟨isMajorVertex_of_terminalDegree_pos hpos, hpos⟩⟩

/-- For every vertex `m : V`,
`(extraSingleBorderTypeCAt hG hc m).card ≤ terminalDegree G m - 1`. -/
theorem card_extraSingleBorderTypeCAt_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) (m : V) :
    (extraSingleBorderTypeCAt hG hc m).card ≤ terminalDegree G m - 1 := by
  by_cases hne : (extraSingleBorderTypeCAt hG hc m).Nonempty
  · have := (card_extraSingleBorderTypeCAt_add_one_le_of_nonempty hne).1; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Finset of all non-representative Type C endpoint-path components `H` of `G \ M` with
`(compBorderM H).card = 1`. -/
noncomputable def extraSingleBorderTypeCFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    Finset ((G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent) :=
  (Set.toFinite {H | ∃ hEnd : IsTypeCEndpointPath H,
    (compBorderM H).card = 1 ∧
      H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩}).toFinset

/-- Definitional expansion of `extraSingleBorderTypeCFinset`. -/
theorem extraSingleBorderTypeCFinset_def {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    extraSingleBorderTypeCFinset hG hc =
      (Set.toFinite {H | ∃ hEnd : IsTypeCEndpointPath H,
        (compBorderM H).card = 1 ∧
          H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩}).toFinset := by rfl

/-- Membership characterization for `extraSingleBorderTypeCFinset`. -/
@[simp] theorem mem_extraSingleBorderTypeCFinset_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} :
    H ∈ extraSingleBorderTypeCFinset hG hc ↔
      ∃ hEnd : IsTypeCEndpointPath H,
        (compBorderM H).card = 1 ∧ H ≠ typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩ := by
  simp [extraSingleBorderTypeCFinset]

/-- The total number of non-representative single-border Type C endpoint-path components is at
most the sum of `terminalDegree G m - 1` over exterior major vertices `m ∈ junctionSetM hG hc`. -/
theorem card_extraSingleBorderTypeCFinset_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (extraSingleBorderTypeCFinset hG hc).card ≤
      ∑ m ∈ (junctionSetM hG hc).filter (IsExteriorMajorVertex G),
        (terminalDegree G m - 1) := by
  classical
  have hbi : extraSingleBorderTypeCFinset hG hc =
      (junctionSetM hG hc).biUnion (extraSingleBorderTypeCAt hG hc) := by
    ext H
    simp only [mem_extraSingleBorderTypeCFinset_iff, Finset.mem_biUnion,
      mem_extraSingleBorderTypeCAt_iff]
    refine ⟨fun ⟨hEnd, hcard1, hne⟩ ↦ ?_, fun ⟨m, _, hEnd, hbm, hne⟩ ↦
      ⟨hEnd, by rw [hbm, Finset.card_singleton], hne⟩⟩
    obtain ⟨m, hbm⟩ := Finset.card_eq_one.mp hcard1
    have hmM : m ∈ junctionSetM hG hc :=
      (mem_compBorderM_iff.mp (hbm ▸ Finset.mem_singleton_self m)).1
    exact ⟨m, hmM, hEnd, hbm, hne⟩
  have hdisj : ((junctionSetM hG hc : Finset V) : Set V).PairwiseDisjoint
      (extraSingleBorderTypeCAt hG hc) := fun m₁ _ m₂ _ hne ↦
    Finset.disjoint_left.mpr fun H h₁ h₂ ↦ hne (Finset.singleton_injective
      (((mem_extraSingleBorderTypeCAt_iff.mp h₁).choose_spec.1).symm.trans
        (mem_extraSingleBorderTypeCAt_iff.mp h₂).choose_spec.1))
  rw [hbi, Finset.card_biUnion hdisj]
  have hle_filt : ∑ m ∈ junctionSetM hG hc, (extraSingleBorderTypeCAt hG hc m).card ≤
      ∑ m ∈ (junctionSetM hG hc).filter (IsExteriorMajorVertex G),
        (extraSingleBorderTypeCAt hG hc m).card :=
    Finset.sum_le_sum_of_ne_zero fun m hmM hnez ↦
      Finset.mem_filter.mpr ⟨hmM, (card_extraSingleBorderTypeCAt_add_one_le_of_nonempty
        (Finset.card_pos.mp (Nat.pos_of_ne_zero hnez))).2⟩
  exact hle_filt.trans
    (Finset.sum_le_sum fun m _ ↦ card_extraSingleBorderTypeCAt_le hG hc m)

end SingleBorderTypeCBound

/-! ### 3. Exterior-Major Partition, Component Union Bound, and Global Bound on `S` -/

section GlobalSizeBound

variable {V : Type*} [Fintype V]

/-- Any finite graph with positive cyclomatic number is not a path graph. -/
theorem not_isPathGraph_of_cyclomaticNumber_pos {G : SimpleGraph V} [Fintype G.edgeSet]
    (hc : 0 < G.cyclomaticNumber) : ¬ IsPathGraph G :=
  fun hP ↦ hc.ne' hP.isTree.cyclomaticNumber_eq_zero

/-- Partition of `lowerBoundL G` into contributions from exterior major vertices in
`junctionSetM hG hc` and in each connected component `H` of `G \ M`. -/
theorem lowerBoundL_eq_sum_junctionSetM_add_sum_comp {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    lowerBoundL G =
      (∑ m ∈ (junctionSetM hG hc).filter (IsExteriorMajorVertex G),
        (terminalDegree G m - 1)) +
      ∑ H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
        ∑ w ∈ (compVerts H).toFinset.filter (IsExteriorMajorVertex G),
          (terminalDegree G w - 1) := by
  classical
  have hnp : ¬ IsPathGraph G := not_isPathGraph_of_cyclomaticNumber_pos (by omega)
  rw [lowerBoundL_eq_sum_sub_one hnp]
  let EM := (junctionSetM hG hc).filter (IsExteriorMajorVertex G)
  let EH : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent → Finset V :=
    fun H ↦ (compVerts H).toFinset.filter (IsExteriorMajorVertex G)
  have hEH_disj : ((Finset.univ :
      Finset ((G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent)) :
      Set ((G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent)).PairwiseDisjoint EH :=
    fun H₁ _ H₂ _ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne (eq_of_mem_compVerts (Set.mem_toFinset.mp (Finset.mem_filter.mp hw₁).1)
        (Set.mem_toFinset.mp (Finset.mem_filter.mp hw₂).1))
  have hdisj_MH : Disjoint EM (Finset.univ.biUnion EH) :=
    Finset.disjoint_left.mpr fun w hwM hwU ↦ by
      obtain ⟨H, _, hwH⟩ := Finset.mem_biUnion.mp hwU
      exact compVerts_subset_compl_junctionSetM H
        (Set.mem_toFinset.mp (Finset.mem_filter.mp hwH).1) (Finset.mem_filter.mp hwM).1
  have hunion : @Finset.filter V (IsExteriorMajorVertex G) (Classical.decPred _) Finset.univ =
      EM ∪ Finset.univ.biUnion EH := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, Set.mem_toFinset, EM, EH]
    refine ⟨fun hwE ↦ ?_, fun h ↦ h.elim (·.2) fun ⟨_, _, hwE⟩ ↦ hwE⟩
    by_cases hwM : w ∈ junctionSetM hG hc
    · exact Or.inl ⟨hwM, hwE⟩
    · exact Or.inr ⟨(G.induce (junctionSetM hG hc : Set V)ᶜ).connectedComponentMk ⟨w, hwM⟩,
        ⟨⟨w, hwM⟩, rfl, rfl⟩, hwE⟩
  rw [hunion, Finset.sum_union hdisj_MH, Finset.sum_biUnion hEH_disj]

/-- Upper bound on the union of component resolving sets:
`(compBasisUnion hG hc).card ≤ lowerBoundL G + G.cyclomaticNumber`. -/
theorem card_compBasisUnion_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (compBasisUnion hG hc).card ≤ lowerBoundL G + G.cyclomaticNumber := by
  classical
  rw [card_compBasisUnion_eq_sum hG hc, lowerBoundL_eq_sum_junctionSetM_add_sum_comp hG hc]
  let ell : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent → ℕ :=
    fun H ↦ ∑ w ∈ (compVerts H).toFinset.filter (IsExteriorMajorVertex G),
      (terminalDegree G w - 1)
  have hpt : ∀ H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
      (compBasisSH H).card ≤
        ell H + (if H ∈ typeBCompFinset hG hc then 1 else 0) +
          (if H ∈ extraTwoBorderTypeCFinset hG hc then 1 else 0) +
          (if H ∈ extraSingleBorderTypeCFinset hG hc then 1 else 0) := fun H ↦ by
    rcases trichotomy_compType H with hA | hB | hC
    · have := card_compBasisSH_of_isTypeAComp_le hA; dsimp [ell]; omega
    · have hle := card_compBasisSH_of_isTypeBComp_le hB
      have hmem : H ∈ typeBCompFinset hG hc := mem_typeBCompFinset_iff.mpr hB
      simp only [hmem, ↓reduceIte]; dsimp [ell]; omega
    · by_cases hEnd : IsTypeCEndpointPath H
      · by_cases heq : H = typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩
        · rw [compBasisSH_of_isTypeCEndpointPath_eq_rep hEnd heq, Finset.card_empty]
          exact Nat.zero_le _
        · rw [compBasisSH_of_isTypeCEndpointPath_ne_rep hEnd heq, Finset.card_singleton]
          have h1 := one_le_card_compBorderM H; have h2 := card_compBorderM_le_two H
          by_cases hc1 : (compBorderM H).card = 1
          · have hmem : H ∈ extraSingleBorderTypeCFinset hG hc :=
              mem_extraSingleBorderTypeCFinset_iff.mpr ⟨hEnd, hc1, heq⟩
            simp only [hmem, ↓reduceIte]; omega
          · have hc2 : (compBorderM H).card = 2 := by omega
            have hmem : H ∈ extraTwoBorderTypeCFinset hG hc :=
              mem_extraTwoBorderTypeCFinset_iff.mpr ⟨hEnd, hc2, heq⟩
            simp only [hmem, ↓reduceIte]; omega
      · have := card_compBasisSH_of_isTypeCComp_of_not_isTypeCEndpointPath_le hC hEnd
        dsimp [ell]; omega
  have hsum_le := Finset.sum_le_sum fun H (_ : H ∈ Finset.univ) ↦ hpt H
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, mul_one] at hsum_le
  have hBC2 := card_typeBCompFinset_add_card_extraTwoBorderTypeCFinset_le hG hc
  have hC1 := card_extraSingleBorderTypeCFinset_le hG hc
  dsimp [ell] at hsum_le
  omega

/-- Combined bound `(midpointSetP hG hc).card + 3 ≤ 3 * G.cyclomaticNumber`. -/
theorem card_midpointSetP_add_three_le {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (midpointSetP hG hc).card + 3 ≤ 3 * G.cyclomaticNumber := by
  have hM := card_junctionSetM_le hG hc
  have hP := card_midpointSetP_le hG hc
  have hMpos : 1 ≤ (junctionSetM hG hc).card := Finset.card_pos.mpr (junctionSetM_nonempty hG hc)
  omega

/-- Weakened midpoint bound `(midpointSetP hG hc).card ≤ 3 * G.cyclomaticNumber`. -/
theorem card_midpointSetP_le_three_mul {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (midpointSetP hG hc).card ≤ 3 * G.cyclomaticNumber :=
  (Nat.le_add_right _ 3).trans (card_midpointSetP_add_three_le hG hc)

/-- Strengthened cardinality bound on the global candidate resolving set `S`:
`(resolvingSetS hG hc).card + 5 ≤ lowerBoundL G + 6 * G.cyclomaticNumber`. -/
theorem card_resolvingSetS_le_sub_five {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (resolvingSetS hG hc).card + 5 ≤ lowerBoundL G + 6 * G.cyclomaticNumber := by
  classical
  have hunion : (resolvingSetS hG hc).card ≤
      (junctionSetM hG hc).card + (midpointSetP hG hc).card + (compBasisUnion hG hc).card := by
    rw [resolvingSetS_def]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hM := card_junctionSetM_le hG hc
  have hP := card_midpointSetP_add_three_le hG hc
  have hU := card_compBasisUnion_le hG hc
  omega

/-- Cardinality bound on the global candidate resolving set `S`:
`(resolvingSetS hG hc).card ≤ lowerBoundL G + 6 * G.cyclomaticNumber`. -/
theorem card_resolvingSetS_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (resolvingSetS hG hc).card ≤ lowerBoundL G + 6 * G.cyclomaticNumber :=
  (Nat.le_add_right _ 5).trans (card_resolvingSetS_le_sub_five hG hc)

end GlobalSizeBound

end Papers.arxiv_2111_07845

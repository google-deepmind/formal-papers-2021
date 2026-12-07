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

import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2111_07845.Elementary

/-!
# Same-Component Localization and Type A Component Resolution

Proves that distinct vertices of `G` with identical distances to `resolvingSetS` belong to the same
connected component `H` of `G \ M`, establishes Type C cut-vertex and Type A/B fiber distance
formulas, and proves that `resolvingSetS` resolves every Type A component `H`, from Section 3.2 of
Bousquet, Deschamps, Parreau, and Pelayo (`arXiv:2111.07845v2`,
`main.tex`), under standard Lean axioms.

## Source correspondence & errata

* `main.tex`: `` (lines 517–533), ``
  (lines 537–550), and `` (lines 552–559).
* In `` (`main.tex` line 518), "two vertices `u` and `v` of `G`" means `u ≠ v`
  (for `u = v ∈ M`, `u, v ∉ G \ M`, while for `u ≠ v`, `M ⊆ S` forces `u, v ∉ M`).
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Type C Cut-Vertex Distances and Same-Component Localization -/

section SameComponent

variable {V : Type*} [Fintype V]

private lemma exists_mem_compBorderM_of_walk {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} {a b : V}
    (p : G.Walk a b) (ha : a ∈ compVerts H) (hb : b ∉ compVerts H) :
    ∃ m ∈ compBorderM H, m ∈ p.support := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons a₁ a₂ _ hadj q ih =>
    by_cases ha₂ : a₂ ∈ compVerts H
    · obtain ⟨m, hmB, hmq⟩ := ih ha₂ hb; exact ⟨m, hmB, List.mem_cons_of_mem _ hmq⟩
    · exact ⟨a₂, mem_compBorderM_iff.mpr
        ⟨mem_junctionSetM_of_adj_compVerts ha ha₂ hadj, a₁, ha, hadj⟩,
        List.mem_cons_of_mem _ q.start_mem_support⟩

/-- In a Type C component `H`, the unique attachment vertex `typeCAttach hC` separates every
`u ∈ compVerts H` from every ambient vertex `w ∉ compVerts H`, splitting `G.dist u.1 w`
additively. -/
theorem dist_eq_compGraph_dist_add_dist_of_isTypeCComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hC : IsTypeCComp H)
    (u : compVerts H) {w : V} (hw : w ∉ compVerts H) :
    G.dist u.1 w = (compGraph H).dist u (typeCAttach hC) + G.dist (typeCAttach hC).1 w := by
  have hle : G.dist u.1 w ≤
      (compGraph H).dist u (typeCAttach hC) + G.dist (typeCAttach hC).1 w :=
    (hG.dist_triangle (v := (typeCAttach hC).1)).trans (Nat.add_le_add_right
      (dist_le_induce_dist ((isTree_compGraph H).connected u (typeCAttach hC))) _)
  refine le_antisymm hle ?_
  obtain ⟨p, hp⟩ := (hG u.1 w).exists_walk_length_eq_dist
  obtain ⟨x, α, hαH, hxa, p₁, p₂, hlen⟩ :=
    walk_first_exit_in_S p u.2 ⟨w, p.end_mem_support, hw⟩
  have hx_eq : x = typeCAttach hC := eq_typeCAttach_of_mem_compAttachSet hC
    (mem_compAttachSet_iff.mpr ⟨α, mem_junctionSetM_of_adj_compVerts x.2 hαH hxa, hxa⟩)
  have hd1 : (compGraph H).dist u (typeCAttach hC) ≤ p₁.length := hx_eq ▸ (compGraph H).dist_le p₁
  have hd2 : G.dist (typeCAttach hC).1 w ≤ 1 + p₂.length := by
    have hxa' : G.Adj (typeCAttach hC).1 α := congrArg Subtype.val hx_eq ▸ hxa
    simpa [Walk.length_cons, Nat.add_comm] using G.dist_le (Walk.cons hxa' p₂)
  omega

/-- Every Type C component `H` is an isometric subgraph of `G`: ambient distances between vertices
of `compVerts H` coincide with tree distances in `compGraph H`. -/
theorem dist_eq_compGraph_dist_of_isTypeCComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hC : IsTypeCComp H)
    (a b : compVerts H) : G.dist a.1 b.1 = (compGraph H).dist a b := by
  refine le_antisymm (dist_le_induce_dist ((isTree_compGraph H).connected a b)) ?_
  obtain ⟨w, hw⟩ := (hG a.1 b.1).exists_walk_length_eq_dist
  by_cases hout : ∃ z ∈ w.support, z ∉ compVerts H
  · obtain ⟨x, y, α, hαH, β, hβH, hxa, hyb, hbound⟩ :=
      walk_exit_entry_in_S (S := compVerts H) w hout
    have hx_eq : x = typeCAttach hC := eq_typeCAttach_of_mem_compAttachSet hC
      (mem_compAttachSet_iff.mpr ⟨α, mem_junctionSetM_of_adj_compVerts x.2 hαH hxa, hxa⟩)
    have hy_eq : y = typeCAttach hC := eq_typeCAttach_of_mem_compAttachSet hC
      (mem_compAttachSet_iff.mpr ⟨β, mem_junctionSetM_of_adj_compVerts y.2 hβH hyb, hyb⟩)
    change (compGraph H).dist a x + 1 + G.dist α β + 1 + (compGraph H).dist y b ≤ w.length at hbound
    rw [hx_eq, hy_eq] at hbound
    have := (isTree_compGraph H).connected.dist_triangle (u := a) (v := typeCAttach hC) (w := b)
    omega
  · push Not at hout
    let q : (compGraph H).Walk a b := (w.induce (compVerts H) hout).copy rfl rfl
    have hle : (compGraph H).dist a b ≤ q.length := (compGraph H).dist_le q
    have hq : q.length = (w.induce (compVerts H) hout).length := Walk.length_copy _ _ _
    have hmap := congrArg Walk.length (w.map_induce hout)
    rw [Walk.length_map] at hmap
    exact (hle.trans_eq (hq.trans hmap)).trans_eq hw

private lemma false_of_typeAB_ne_comp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H₁ H₂ : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hne : H₁ ≠ H₂) (hAB : IsTypeAComp H₁ ∨ IsTypeBComp H₁)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ compVerts H₁) (hw₂ : w₂ ∈ compVerts H₂)
    (hdist : ∀ s ∈ resolvingSetS hG hc, G.dist w₁ s = G.dist w₂ s) : False := by
  let ρ := compMidpoint hAB
  have hρS : ρ.1 ∈ resolvingSetS hG hc :=
    midpointSetP_subset_resolvingSetS hG hc ((mem_midpointSetP_iff hG hc).mpr ⟨H₁, hAB, rfl⟩)
  have hw₂_not : w₂ ∉ compVerts H₁ := Set.disjoint_right.mp (disjoint_compVerts hne) hw₂
  obtain ⟨p, hp⟩ := (hG ρ.1 w₂).exists_walk_length_eq_dist
  obtain ⟨x, α, hα_not, hxa, p₁, p₂, hlen⟩ :=
    walk_first_exit_in_S p ρ.2 ⟨w₂, p.end_mem_support, hw₂_not⟩
  have hαS : α ∈ resolvingSetS hG hc :=
    junctionSetM_subset_resolvingSetS hG hc (mem_junctionSetM_of_adj_compVerts x.2 hα_not hxa)
  have hd1 : G.dist ρ.1 α ≤ p₁.length + 1 :=
    (hG.dist_triangle (v := x.1)).trans
      (Nat.add_le_add ((dist_le_induce_dist ((isTree_compGraph H₁).connected ρ x)).trans
        (SimpleGraph.dist_le p₁)) (G.dist_eq_one_iff_adj.mpr hxa).le)
  have hd2 : G.dist α w₂ ≤ p₂.length := G.dist_le p₂
  have htri : G.dist ρ.1 w₂ ≤ G.dist ρ.1 α + G.dist α w₂ := hG.dist_triangle
  have heq_w₁ : G.dist w₁ ρ.1 = G.dist w₁ α + G.dist α ρ.1 := by
    rw [hdist ρ.1 hρS, hdist α hαS, SimpleGraph.dist_comm (u := w₂) (v := ρ.1),
      SimpleGraph.dist_comm (u := w₂) (v := α), SimpleGraph.dist_comm (u := α) (v := ρ.1)]
    omega
  obtain ⟨q₁, hq₁⟩ := (hG w₁ α).exists_walk_length_eq_dist
  obtain ⟨q₂, hq₂⟩ := (hG α ρ.1).exists_walk_length_eq_dist
  have hsub := shortest_walk_to_compMidpoint_subset_compVerts hAB (v := ⟨w₁, hw₁⟩)
    (q₁.append q₂) (by rw [Walk.length_append, hq₁, hq₂, heq_w₁])
  exact hα_not (hsub α ((Walk.mem_support_append_iff _ _).mpr (Or.inl q₁.end_mem_support)))

private lemma dist_typeC_to_junctionSetM {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent} (hC : IsTypeCComp H)
    (u : compVerts H) {m : V} (hm : m ∈ junctionSetM hG hc) :
    (m ∈ compBorderM H → G.dist u.1 m = (compGraph H).dist u (typeCAttach hC) + 1) ∧
      (m ∉ compBorderM H → (compGraph H).dist u (typeCAttach hC) + 2 ≤ G.dist u.1 m) := by
  have hm_not : m ∉ compVerts H := fun h ↦ compVerts_subset_compl_junctionSetM H h hm
  have hdecomp := dist_eq_compGraph_dist_add_dist_of_isTypeCComp hC u hm_not
  refine ⟨fun hmB ↦ ?_, fun hmB ↦ ?_⟩
  · obtain ⟨_, w, hwH, hwm⟩ := mem_compBorderM_iff.mp hmB
    have hwx := eq_typeCAttach_of_mem_compAttachSet hC (u := ⟨w, hwH⟩)
      (mem_compAttachSet_iff.mpr ⟨m, hm, hwm⟩)
    have hxm : G.Adj (typeCAttach hC).1 m := congrArg Subtype.val hwx ▸ hwm
    rw [hdecomp, G.dist_eq_one_iff_adj.mpr hxm]
  · have hgt1 := (hG (typeCAttach hC).1 m).one_lt_dist_of_ne_of_not_adj
      (fun h ↦ hm_not (h ▸ (typeCAttach hC).2))
      (fun hadj ↦ hmB (mem_compBorderM_iff.mpr ⟨hm, (typeCAttach hC).1, (typeCAttach hC).2, hadj⟩))
    omega

private lemma false_of_typeC_compBasisSH_nonempty_ne_comp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H₁ H₂ : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hne : H₁ ≠ H₂) (hC₁ : IsTypeCComp H₁) (hC₂ : IsTypeCComp H₂)
    {w₁ : compVerts H₁} {w₂ : compVerts H₂}
    (hd_eq : (compGraph H₁).dist w₁ (typeCAttach hC₁) = (compGraph H₂).dist w₂ (typeCAttach hC₂))
    (hne_SH : (compBasisSH H₁).Nonempty)
    (hdist : ∀ s ∈ resolvingSetS hG hc, G.dist w₁.1 s = G.dist w₂.1 s) : False := by
  obtain ⟨γ, hγSH⟩ := hne_SH
  have hγH₁ : γ ∈ compVerts H₁ := compBasisSH_subset_compVerts H₁ hγSH
  have hγ_notH₂ : γ ∉ compVerts H₂ := Set.disjoint_left.mp (disjoint_compVerts hne) hγH₁
  have hx₂_notH₁ : (typeCAttach hC₂).1 ∉ compVerts H₁ :=
    Set.disjoint_right.mp (disjoint_compVerts hne) (typeCAttach hC₂).2
  have hd_w₁ : G.dist w₁.1 γ ≤
      (compGraph H₁).dist w₁ (typeCAttach hC₁) +
        (compGraph H₁).dist (typeCAttach hC₁) ⟨γ, hγH₁⟩ := by
    rw [dist_eq_compGraph_dist_of_isTypeCComp hC₁ w₁ ⟨γ, hγH₁⟩]
    exact (isTree_compGraph H₁).connected.dist_triangle
  have hd_w₂ := dist_eq_compGraph_dist_add_dist_of_isTypeCComp hC₂ w₂ hγ_notH₂
  have hd_x₂ : G.dist (typeCAttach hC₂).1 γ =
      (compGraph H₁).dist ⟨γ, hγH₁⟩ (typeCAttach hC₁) +
        G.dist (typeCAttach hC₁).1 (typeCAttach hC₂).1 := by
    rw [SimpleGraph.dist_comm (u := (typeCAttach hC₂).1) (v := γ)]
    exact dist_eq_compGraph_dist_add_dist_of_isTypeCComp hC₁ ⟨γ, hγH₁⟩ hx₂_notH₁
  have hx12_ge2 := (hG (typeCAttach hC₁).1 (typeCAttach hC₂).1).one_lt_dist_of_ne_of_not_adj
    (fun h ↦ hx₂_notH₁ (h ▸ (typeCAttach hC₁).2))
    (fun hadj ↦ compVerts_subset_compl_junctionSetM H₂ (typeCAttach hC₂).2
      (mem_junctionSetM_of_adj_compVerts (typeCAttach hC₁).2 hx₂_notH₁ hadj))
  have hcomm : (compGraph H₁).dist ⟨γ, hγH₁⟩ (typeCAttach hC₁) =
      (compGraph H₁).dist (typeCAttach hC₁) ⟨γ, hγH₁⟩ := SimpleGraph.dist_comm
  have heq := hdist γ (compBasisSH_subset_resolvingSetS H₁ hγSH)
  omega

/-- Any two distinct vertices `u ≠ v` of `G` having equal distances to all vertices of
`resolvingSetS hG hc` belong to the same connected component `H` of `G \ M`. -/
theorem exists_same_comp_of_forall_mem_resolvingSetS_dist_eq {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) {u v : V}
    (huv : u ≠ v) (hdist : ∀ s ∈ resolvingSetS hG hc, G.dist u s = G.dist v s) :
    ∃ H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent,
      u ∈ compVerts H ∧ v ∈ compVerts H := by
  classical
  have hu : u ∉ junctionSetM hG hc := fun huM ↦ huv <| by
    have h0 := (hdist u (junctionSetM_subset_resolvingSetS hG hc huM)).symm
    rw [SimpleGraph.dist_self] at h0; exact ((hG v u).dist_eq_zero_iff.mp h0).symm
  have hv : v ∉ junctionSetM hG hc := fun hvM ↦ huv <| by
    have h0 := hdist v (junctionSetM_subset_resolvingSetS hG hc hvM)
    rw [SimpleGraph.dist_self] at h0; exact (hG u v).dist_eq_zero_iff.mp h0
  let Hu := (G.induce (junctionSetM hG hc : Set V)ᶜ).connectedComponentMk ⟨u, hu⟩
  let Hv := (G.induce (junctionSetM hG hc : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩
  have hu_in : u ∈ compVerts Hu := ⟨⟨u, hu⟩, rfl, rfl⟩
  have hv_in : v ∈ compVerts Hv := ⟨⟨v, hv⟩, rfl, rfl⟩
  by_cases hH : Hu = Hv
  · exact ⟨Hu, hu_in, hH ▸ hv_in⟩
  · exfalso
    have hCu : IsTypeCComp Hu := (trichotomy_compType Hu).resolve_left
      (fun h ↦ false_of_typeAB_ne_comp hH (Or.inl h) hu_in hv_in hdist) |>.resolve_left
      (fun h ↦ false_of_typeAB_ne_comp hH (Or.inr h) hu_in hv_in hdist)
    have hCv : IsTypeCComp Hv := (trichotomy_compType Hv).resolve_left
      (fun h ↦ false_of_typeAB_ne_comp (Ne.symm hH) (Or.inl h) hv_in hu_in
        fun s hs ↦ (hdist s hs).symm) |>.resolve_left
      (fun h ↦ false_of_typeAB_ne_comp (Ne.symm hH) (Or.inr h) hv_in hu_in
        fun s hs ↦ (hdist s hs).symm)
    let uH : compVerts Hu := ⟨u, hu_in⟩; let vH : compVerts Hv := ⟨v, hv_in⟩
    by_cases hBeq : compBorderM Hu = compBorderM Hv
    · obtain ⟨m₁, hm₁u⟩ := Finset.card_pos.mp (one_le_card_compBorderM Hu)
      have hm₁M : m₁ ∈ junctionSetM hG hc := (mem_compBorderM_iff.mp hm₁u).1
      have hdu := (dist_typeC_to_junctionSetM hCu uH hm₁M).1 hm₁u
      have hdv := (dist_typeC_to_junctionSetM hCv vH hm₁M).1 (hBeq ▸ hm₁u)
      have hms : G.dist uH.1 m₁ = G.dist vH.1 m₁ :=
        hdist m₁ (junctionSetM_subset_resolvingSetS hG hc hm₁M)
      have hd_eq : (compGraph Hu).dist uH (typeCAttach hCu) =
          (compGraph Hv).dist vH (typeCAttach hCv) := by omega
      by_cases hemp_u : compBasisSH Hu = ∅
      · have hemp_v : compBasisSH Hv ≠ ∅ := fun hv0 ↦
          hH (eq_of_isTypeCComp_compBasisSH_eq_empty hCu hCv hBeq hemp_u hv0)
        exact false_of_typeC_compBasisSH_nonempty_ne_comp (Ne.symm hH) hCv hCu hd_eq.symm
          (Finset.nonempty_iff_ne_empty.mpr hemp_v) fun s hs ↦ (hdist s hs).symm
      · exact false_of_typeC_compBasisSH_nonempty_ne_comp hH hCu hCv hd_eq
          (Finset.nonempty_iff_ne_empty.mpr hemp_u) hdist
    · by_cases hdisj : Disjoint (compBorderM Hu) (compBorderM Hv)
      · obtain ⟨p, hp⟩ := (hG u v).exists_walk_length_eq_dist
        obtain ⟨α, hαB, hαp⟩ := exists_mem_compBorderM_of_walk p hu_in
          (Set.disjoint_right.mp (disjoint_compVerts hH) hv_in)
        obtain ⟨β, hβB, hβpr⟩ := exists_mem_compBorderM_of_walk p.reverse hv_in
          (Set.disjoint_left.mp (disjoint_compVerts hH) hu_in)
        rw [Walk.support_reverse, List.mem_reverse] at hβpr
        have hαβ : α ≠ β := fun h ↦ Finset.disjoint_left.mp hdisj hαB (h ▸ hβB)
        rcases ne_dist_or_ne_dist_of_length_eq_dist hp hαp hβpr hαβ with hne1 | hne2
        · exact hne1 (hdist α (junctionSetM_subset_resolvingSetS hG hc
            (mem_compBorderM_iff.mp hαB).1))
        · exact hne2 (hdist β (junctionSetM_subset_resolvingSetS hG hc
            (mem_compBorderM_iff.mp hβB).1))
      · obtain ⟨m₁, hm₁u, hm₁v⟩ := Finset.not_disjoint_iff.mp hdisj
        have hm₁M : m₁ ∈ junctionSetM hG hc := (mem_compBorderM_iff.mp hm₁u).1
        have hdu₁ := (dist_typeC_to_junctionSetM hCu uH hm₁M).1 hm₁u
        have hdv₁ := (dist_typeC_to_junctionSetM hCv vH hm₁M).1 hm₁v
        have hms₁ : G.dist uH.1 m₁ = G.dist vH.1 m₁ :=
          hdist m₁ (junctionSetM_subset_resolvingSetS hG hc hm₁M)
        have hd_eq : (compGraph Hu).dist uH (typeCAttach hCu) =
            (compGraph Hv).dist vH (typeCAttach hCv) := by omega
        obtain ⟨m₂, hm₂⟩ : ∃ m₂, ¬ (m₂ ∈ compBorderM Hu ↔ m₂ ∈ compBorderM Hv) := by
          by_contra h; push Not at h; exact hBeq (Finset.ext h)
        by_cases hm₂u : m₂ ∈ compBorderM Hu
        · have hm₂v : m₂ ∉ compBorderM Hv := fun hv' ↦ hm₂ ⟨fun _ ↦ hv', fun _ ↦ hm₂u⟩
          have hm₂M : m₂ ∈ junctionSetM hG hc := (mem_compBorderM_iff.mp hm₂u).1
          have := (dist_typeC_to_junctionSetM hCu uH hm₂M).1 hm₂u
          have := (dist_typeC_to_junctionSetM hCv vH hm₂M).2 hm₂v
          have : G.dist uH.1 m₂ = G.dist vH.1 m₂ :=
            hdist m₂ (junctionSetM_subset_resolvingSetS hG hc hm₂M); omega
        · have hm₂v : m₂ ∈ compBorderM Hv :=
            by_contra fun hv' ↦ hm₂ ⟨(absurd · hm₂u), (absurd · hv')⟩
          have hm₂M : m₂ ∈ junctionSetM hG hc := (mem_compBorderM_iff.mp hm₂v).1
          have := (dist_typeC_to_junctionSetM hCv vH hm₂M).1 hm₂v
          have := (dist_typeC_to_junctionSetM hCu uH hm₂M).2 hm₂u
          have : G.dist uH.1 m₂ = G.dist vH.1 m₂ :=
            hdist m₂ (junctionSetM_subset_resolvingSetS hG hc hm₂M); omega

end SameComponent

/-! ### 2. Fiber Distance Formula and Type A Spine-Projection Equality -/

section TypeAProjection

variable {V : Type*} [Fintype V]

/-- Two vertices `u, w` in a Type A or Type B component `H` with the same spine projection
`compProj hAB u = compProj hAB w` have ambient distance in `G` equal to their tree distance in
`compGraph H`. -/
theorem dist_eq_compGraph_dist_of_compProj_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) {u w : compVerts H}
    (hproj : compProj hAB u = compProj hAB w) :
    G.dist u.1 w.1 = (compGraph H).dist u w := by
  refine le_antisymm (dist_le_induce_dist ((isTree_compGraph H).connected u w)) ?_
  obtain ⟨p, hp⟩ := (hG u.1 w.1).exists_walk_length_eq_dist
  by_cases hout : ∃ z ∈ p.support, z ∉ compVerts H
  · obtain ⟨x, y, α, β, hxy, hα, hβ, hxa, hyb, huniq⟩ := exists_attach_of_typeAB hAB
    obtain ⟨x₁, y₁, α₁, hα₁H, β₁, hβ₁H, hx₁a, hy₁b, hbound⟩ :=
      walk_exit_entry_in_S (S := compVerts H) p hout
    have hsp_mem : ∀ q : compVerts H, ∀ m ∉ compVerts H, G.Adj q.1 m →
        q ∈ ((isTree_compGraph H).uniquePath x y).support := fun q m hmH hqm ↦ by
      have hmM := mem_junctionSetM_of_adj_compVerts q.2 hmH hqm
      rcases huniq (q.1, m) (mem_compBoundaryPairs_iff.mpr ⟨q.2, hmM, hqm⟩) with h1 | h2
      · rw [show q = x from Subtype.ext (congrArg Prod.fst h1)]; exact Walk.start_mem_support _
      · rw [show q = y from Subtype.ext (congrArg Prod.fst h2)]; exact Walk.end_mem_support _
    have hu_x₁ := (compProj_spec hAB u hxy hα hβ hxa hyb).2 x₁ (hsp_mem x₁ α₁ hα₁H hx₁a)
    have hw_y₁ := (compProj_spec hAB w hxy hα hβ hxa hyb).2 y₁ (hsp_mem y₁ β₁ hβ₁H hy₁b)
    rw [← hproj] at hw_y₁
    have htri : (compGraph H).dist u w ≤
        (compGraph H).dist u (compProj hAB u) + (compGraph H).dist (compProj hAB u) w :=
      (isTree_compGraph H).connected.dist_triangle
    have hc1 : (compGraph H).dist y₁ w = (compGraph H).dist w y₁ := SimpleGraph.dist_comm
    have hc2 : (compGraph H).dist w (compProj hAB u) =
        (compGraph H).dist (compProj hAB u) w := SimpleGraph.dist_comm
    change (compGraph H).dist u x₁ + 1 + G.dist α₁ β₁ + 1 + (compGraph H).dist y₁ w ≤ p.length
      at hbound
    omega
  · push Not at hout
    let q : (compGraph H).Walk u w := (p.induce (compVerts H) hout).copy rfl rfl
    have hle : (compGraph H).dist u w ≤ q.length := (compGraph H).dist_le q
    have hq : q.length = (p.induce (compVerts H) hout).length := Walk.length_copy _ _ _
    have hmap := congrArg Walk.length (p.map_induce hout)
    rw [Walk.length_map] at hmap
    exact (hle.trans_eq (hq.trans hmap)).trans_eq hp

private lemma eq_of_mem_uniquePath_support_of_dist_eq {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {x y u v : W} (hu : u ∈ (hT.uniquePath x y).support)
    (hv : v ∈ (hT.uniquePath x y).support) (hd : T.dist x u = T.dist x v) : u = v := by
  have hsplit : v ∈ (hT.uniquePath x u).support ∨ v ∈ (hT.uniquePath u y).support := by
    rwa [← hT.uniquePath_append_of_mem_support hu, Walk.mem_support_append_iff] at hv
  rcases hsplit with hv1 | hv2
  · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hv1
    exact ((hT.connected v u).dist_eq_zero_iff.mp (by omega)).symm
  · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hu
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hv
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hv2
    exact (hT.connected u v).dist_eq_zero_iff.mp (by omega)

/-- On any Type A component `H`, two vertices `u, v : compVerts H` with identical distances in `G`
to all vertices of `resolvingSetS hG hc` have the same spine projection
`compProj (Or.inl hA) u = compProj (Or.inl hA) v`. -/
theorem compProj_eq_of_isTypeAComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hA : IsTypeAComp H) {u v : compVerts H}
    (hdist : ∀ s ∈ resolvingSetS hG hc, G.dist u.1 s = G.dist v.1 s) :
    compProj (Or.inl hA) u = compProj (Or.inl hA) v := by
  classical
  let hAB : IsTypeAComp H ∨ IsTypeBComp H := Or.inl hA
  have hT := isTree_compGraph H
  rcases id hA with ⟨hcard, x₀, hx₀, y₀, hy₀, α, hα, β, hβ, hxy₀, hαβ, hxa₀, hyb₀⟩
  let x : compVerts H := ⟨x₀, hx₀⟩; let y : compVerts H := ⟨y₀, hy₀⟩
  have hxy : x ≠ y := fun h ↦ hxy₀ (congrArg Subtype.val h)
  have hpair_eq := eq_pair_compBoundaryPairs hcard (p₁ := (x.1, α)) (p₂ := (y.1, β))
    (mem_compBoundaryPairs_iff.mpr ⟨x.2, hα, hxa₀⟩)
    (mem_compBoundaryPairs_iff.mpr ⟨y.2, hβ, hyb₀⟩) (fun h ↦ hαβ (congrArg Prod.snd h))
  set zu := compProj hAB u; set zv := compProj hAB v; set ρ := compMidpoint hAB
  have hzu_sp : zu ∈ (hT.uniquePath x y).support := (compProj_spec hAB u hxy hα hβ hxa₀ hyb₀).1
  have hzv_sp : zv ∈ (hT.uniquePath x y).support := (compProj_spec hAB v hxy hα hβ hxa₀ hyb₀).1
  have hρ_sp : ρ ∈ (hT.uniquePath x y).support := (compMidpoint_spec hAB hxy hα hβ hxa₀ hyb₀).1
  have hα_notH : α ∉ compVerts H := fun h ↦ compVerts_subset_compl_junctionSetM H h hα
  have hβ_notH : β ∉ compVerts H := fun h ↦ compVerts_subset_compl_junctionSetM H h hβ
  have huα := dist_eq_compGraph_dist_compProj_add_dist hAB u (w := α) fun h ↦ (hα_notH h).elim
  have hvα := dist_eq_compGraph_dist_compProj_add_dist hAB v (w := α) fun h ↦ (hα_notH h).elim
  have huβ := dist_eq_compGraph_dist_compProj_add_dist hAB u (w := β) fun h ↦ (hβ_notH h).elim
  have hvβ := dist_eq_compGraph_dist_compProj_add_dist hAB v (w := β) fun h ↦ (hβ_notH h).elim
  change G.dist u.1 α = (compGraph H).dist u zu + G.dist zu.1 α at huα
  change G.dist v.1 α = (compGraph H).dist v zv + G.dist zv.1 α at hvα
  change G.dist u.1 β = (compGraph H).dist u zu + G.dist zu.1 β at huβ
  change G.dist v.1 β = (compGraph H).dist v zv + G.dist zv.1 β at hvβ
  have huρ : G.dist u.1 ρ.1 = (compGraph H).dist u zu + (compGraph H).dist zu ρ := by
    rw [dist_to_compMidpoint_eq_compGraph_dist hAB u]
    exact (compProj_spec hAB u hxy hα hβ hxa₀ hyb₀).2 ρ hρ_sp
  have hvρ : G.dist v.1 ρ.1 = (compGraph H).dist v zv + (compGraph H).dist zv ρ := by
    rw [dist_to_compMidpoint_eq_compGraph_dist hAB v]
    exact (compProj_spec hAB v hxy hα hβ hxa₀ hyb₀).2 ρ hρ_sp
  have heqα := hdist α (junctionSetM_subset_resolvingSetS hG hc hα)
  have heqβ := hdist β (junctionSetM_subset_resolvingSetS hG hc hβ)
  have heqρ := hdist ρ.1 (midpointSetP_subset_resolvingSetS hG hc
    ((mem_midpointSetP_iff hG hc).mpr ⟨H, hAB, rfl⟩))
  have htri_α : ∀ z : compVerts H,
      1 + (compGraph H).dist x ρ ≤ G.dist z.1 α + (compGraph H).dist z ρ := fun z ↦ by
    rw [← dist_compBorderM_compMidpoint_of_typeA hA hα hxa₀,
      ← dist_to_compMidpoint_eq_compGraph_dist hAB z, SimpleGraph.dist_comm (u := z.1) (v := α)]
    exact hG.dist_triangle
  have htri_β : ∀ z : compVerts H,
      1 + (compGraph H).dist y ρ ≤ G.dist z.1 β + (compGraph H).dist z ρ := fun z ↦ by
    rw [← dist_compBorderM_compMidpoint_of_typeA hA hβ hyb₀,
      ← dist_to_compMidpoint_eq_compGraph_dist hAB z, SimpleGraph.dist_comm (u := z.1) (v := β)]
    exact hG.dist_triangle
  have hub_x : ∀ z : compVerts H, G.dist z.1 α ≤ (compGraph H).dist x z + 1 := fun z ↦ by
    have h1 : G.dist z.1 x.1 ≤ (compGraph H).dist z x := dist_le_induce_dist (hT.connected z x)
    have h2 : G.dist z.1 α ≤ G.dist z.1 x.1 + 1 :=
      (hG.dist_triangle (v := x.1)).trans_eq (by rw [dist_eq_one_iff_adj.mpr hxa₀])
    have hc : (compGraph H).dist z x = (compGraph H).dist x z := SimpleGraph.dist_comm; omega
  have hub_y : ∀ z : compVerts H, G.dist z.1 β ≤ (compGraph H).dist z y + 1 := fun z ↦ by
    have h1 : G.dist z.1 y.1 ≤ (compGraph H).dist z y := dist_le_induce_dist (hT.connected z y)
    have h2 : G.dist z.1 β ≤ G.dist z.1 y.1 + 1 :=
      (hG.dist_triangle (v := y.1)).trans_eq (by rw [dist_eq_one_iff_adj.mpr hyb₀])
    omega
  have hlb_exit : ∀ z : compVerts H, ∀ m : V, m ∉ compVerts H →
      ((compGraph H).dist x z + 1 + G.dist α m ≤ G.dist z.1 m) ∨
        ((compGraph H).dist z y + 1 + G.dist β m ≤ G.dist z.1 m) := fun z m hmH ↦ by
    obtain ⟨w, hw⟩ := (hG z.1 m).exists_walk_length_eq_dist
    obtain ⟨q, γ, hγH, hqγ, p₁, p₂, hlen⟩ :=
      walk_first_exit_in_S w z.2 ⟨m, w.end_mem_support, hmH⟩
    have hmem : (q.1, γ) ∈ ({(x.1, α), (y.1, β)} : Finset (V × V)) := hpair_eq ▸
      mem_compBoundaryPairs_iff.mpr ⟨q.2, mem_junctionSetM_of_adj_compVerts q.2 hγH hqγ, hqγ⟩
    have hd1 : (compGraph H).dist z q ≤ p₁.length := (compGraph H).dist_le p₁
    have hd2 : G.dist γ m ≤ p₂.length := G.dist_le p₂
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · have hqx : q = x := Subtype.ext (congrArg Prod.fst h1)
      have hγα : γ = α := congrArg Prod.snd h1; subst hqx hγα
      have hc : (compGraph H).dist z x = (compGraph H).dist x z := SimpleGraph.dist_comm
      exact Or.inl (by omega)
    · rw [Finset.mem_singleton] at h2
      have hqy : q = y := Subtype.ext (congrArg Prod.fst h2)
      have hγβ : γ = β := congrArg Prod.snd h2; subst hqy hγβ
      exact Or.inr (by omega)
  have hd_αβ : 1 ≤ G.dist α β := (hG α β).pos_dist_of_ne hαβ
  have hd_βα : 1 ≤ G.dist β α := (hG β α).pos_dist_of_ne hαβ.symm
  have hxy_add := hT.dist_add_dist_eq_of_mem_uniquePath_support hρ_sp
  have hc_yρ : (compGraph H).dist ρ y = (compGraph H).dist y ρ := SimpleGraph.dist_comm
  have hcross : ∀ {a b : compVerts H}, a ∈ (hT.uniquePath x ρ).support →
      b ∈ (hT.uniquePath ρ y).support →
      G.dist a.1 α + (compGraph H).dist b ρ = G.dist b.1 α + (compGraph H).dist a ρ →
      G.dist a.1 β + (compGraph H).dist b ρ = G.dist b.1 β + (compGraph H).dist a ρ →
      a = b := fun {a b} ha_x hb_y hbal_α hbal_β ↦ by
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_x
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hb_y
    have ha_xy : a ∈ (hT.uniquePath x y).support := by
      rw [← hT.uniquePath_append_of_mem_support hρ_sp]
      exact Walk.support_subset_support_append_left _ _ ha_x
    have hb_xy : b ∈ (hT.uniquePath x y).support := by
      rw [← hT.uniquePath_append_of_mem_support hρ_sp]
      exact Walk.support_subset_support_append_right _ _ hb_y
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_xy
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hb_xy
    have hc_a : (compGraph H).dist ρ a = (compGraph H).dist a ρ := SimpleGraph.dist_comm
    have hc_b : (compGraph H).dist ρ b = (compGraph H).dist b ρ := SimpleGraph.dist_comm
    have := htri_α a; have := htri_α b; have := htri_β a; have := htri_β b
    have := hub_x a; have := hub_y b
    have hlb1 := hlb_exit b α hα_notH; have hlb2 := hlb_exit a β hβ_notH
    simp only [SimpleGraph.dist_self, add_zero] at hlb1 hlb2
    have hd0 : (compGraph H).dist a ρ = 0 ∧ (compGraph H).dist b ρ = 0 := by
      rcases hlb1 with hlb1 | hlb1 <;> rcases hlb2 with hlb2 | hlb2 <;> omega
    exact ((hT.connected a ρ).dist_eq_zero_iff.mp hd0.1).trans
      ((hT.connected b ρ).dist_eq_zero_iff.mp hd0.2).symm
  have hsp_split : ∀ z ∈ (hT.uniquePath x y).support,
      z ∈ (hT.uniquePath x ρ).support ∨ z ∈ (hT.uniquePath ρ y).support := fun z hz ↦ by
    rwa [← hT.uniquePath_append_of_mem_support hρ_sp, Walk.mem_support_append_iff] at hz
  rcases hsp_split zu hzu_sp with hzu_x | hzu_y <;>
    rcases hsp_split zv hzv_sp with hzv_x | hzv_y
  · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hzu_x
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hzv_x
    have := htri_α zu; have := htri_α zv; have := hub_x zu; have := hub_x zv
    exact eq_of_mem_uniquePath_support_of_dist_eq hT hzu_x hzv_x (by omega)
  · exact hcross hzu_x hzv_y (by omega) (by omega)
  · exact (hcross hzv_x hzu_y (by omega) (by omega)).symm
  · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hzu_y
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support hzv_y
    have hc_zu : (compGraph H).dist ρ zu = (compGraph H).dist zu ρ := SimpleGraph.dist_comm
    have hc_zv : (compGraph H).dist ρ zv = (compGraph H).dist zv ρ := SimpleGraph.dist_comm
    have := htri_β zu; have := htri_β zv; have := hub_y zu; have := hub_y zv
    exact eq_of_mem_uniquePath_support_of_dist_eq hT hzu_y hzv_y (by omega)

end TypeAProjection

/-! ### 3. Clean-Terminal Branch Resolution and Type A Vertex Resolution -/

section TypeAResolution

variable {V : Type*} [Fintype V]

private lemma isBridge_of_tree_adj {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {a b : W} (hab : T.Adj a b) : T.IsBridge s(a, b) :=
  (isBridge_iff_forall_cycle_notMem hab).mpr fun _ cy hcy ↦ (hT.isAcyclic cy hcy).elim

private lemma end_mem_bridgeReachSet_snd {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {w₀ u : W} (hne : w₀ ≠ u) :
    u ∈ T.bridgeReachSet (hT.uniquePath w₀ u).snd w₀ := by
  have hp := hT.uniquePath_isPath w₀ u
  cases hq : hT.uniquePath w₀ u with
  | nil => exact (Walk.not_nil_of_ne hne (hq ▸ Walk.Nil.nil)).elim
  | @cons _ c _ _ q =>
    rw [hq] at hp; simp only [Walk.snd_cons]
    have hw₀_not : w₀ ∉ q.support := ((Walk.cons_isPath_iff _ q).mp hp).2
    exact mem_bridgeReachSet.mpr (reachable_deleteEdges_iff_exists_walk.mpr ⟨q, fun hed ↦
      hw₀_not (q.mem_support_of_mem_edges hed (Sym2.mem_mk_right c w₀))⟩)

/-- Rooted-tree midpoint split: if `u ≠ v` have equal distance to `r` in a tree `T`, then their
deepest common ancestor `w₀` relative to `r` has distinct child neighbors `a ≠ b` separating `u`,
`v`, and `r` into opposite bridge sides with `T.dist w₀ u = T.dist w₀ v`. -/
theorem exists_midpoint_split_of_tree_dist_eq {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {r u v : W} (huv : u ≠ v) (hru : T.dist r u = T.dist r v) :
    ∃ w₀ a b : W, T.Adj w₀ a ∧ T.Adj w₀ b ∧ a ≠ b ∧
      u ∈ T.bridgeReachSet a w₀ ∧ v ∈ T.bridgeReachSet w₀ a ∧
      v ∈ T.bridgeReachSet b w₀ ∧ u ∈ T.bridgeReachSet w₀ b ∧
      r ∈ T.bridgeReachSet w₀ a ∧ r ∈ T.bridgeReachSet w₀ b ∧
      T.dist w₀ u = T.dist w₀ v := by
  classical
  let P : Finset W := (hT.uniquePath r u).support.toFinset ∩ (hT.uniquePath r v).support.toFinset
  obtain ⟨w₀, hw₀P, hw₀max⟩ := P.exists_max_image (T.dist r) ⟨r, Finset.mem_inter.mpr
    ⟨List.mem_toFinset.mpr (Walk.start_mem_support _),
      List.mem_toFinset.mpr (Walk.start_mem_support _)⟩⟩
  obtain ⟨hw₀u, hw₀v⟩ := Finset.mem_inter.mp hw₀P
  rw [List.mem_toFinset] at hw₀u hw₀v
  have hd_u := hT.dist_add_dist_eq_of_mem_uniquePath_support hw₀u
  have hd_v := hT.dist_add_dist_eq_of_mem_uniquePath_support hw₀v
  have hwu_eq_wv : T.dist w₀ u = T.dist w₀ v := by omega
  have hwu_ne : w₀ ≠ u := fun h ↦ huv <| by
    subst h; rw [SimpleGraph.dist_self] at hwu_eq_wv
    exact (hT.connected w₀ v).dist_eq_zero_iff.mp hwu_eq_wv.symm
  have hwv_ne : w₀ ≠ v := fun h ↦ huv <| by
    subst h; rw [SimpleGraph.dist_self] at hwu_eq_wv
    exact ((hT.connected w₀ u).dist_eq_zero_iff.mp hwu_eq_wv).symm
  set a := (hT.uniquePath w₀ u).snd; set b := (hT.uniquePath w₀ v).snd
  have hwa : T.Adj w₀ a := (hT.uniquePath w₀ u).adj_snd (Walk.not_nil_of_ne hwu_ne)
  have hwb : T.Adj w₀ b := (hT.uniquePath w₀ v).adj_snd (Walk.not_nil_of_ne hwv_ne)
  have hsnd_mem : ∀ {z : W}, w₀ ∈ (hT.uniquePath r z).support → w₀ ≠ z →
      (hT.uniquePath w₀ z).snd ∈ (hT.uniquePath r z).support ∧
        T.dist r (hT.uniquePath w₀ z).snd = T.dist r w₀ + 1 := fun {z} hwz hne ↦ by
    have hm : (hT.uniquePath w₀ z).snd ∈ (hT.uniquePath r z).support := by
      rw [← hT.uniquePath_append_of_mem_support hwz]
      exact (Walk.mem_support_append_iff _ _).mpr
        (Or.inr ((hT.uniquePath w₀ z).getVert_mem_support 1))
    have h0 := hT.dist_add_dist_eq_of_mem_uniquePath_support hwz
    have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hm
    have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
      ((hT.uniquePath w₀ z).getVert_mem_support 1)
    change T.dist w₀ (hT.uniquePath w₀ z).snd +
      T.dist (hT.uniquePath w₀ z).snd z = T.dist w₀ z at h2
    rw [dist_eq_one_iff_adj.mpr ((hT.uniquePath w₀ z).adj_snd (Walk.not_nil_of_ne hne))] at h2
    exact ⟨hm, by omega⟩
  obtain ⟨ha_ru, hd_ra⟩ := hsnd_mem hw₀u hwu_ne; obtain ⟨hb_rv, hd_rb⟩ := hsnd_mem hw₀v hwv_ne
  change T.dist r a = T.dist r w₀ + 1 at hd_ra
  have hab : a ≠ b := fun heq ↦ by
    have := hw₀max a (Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr ha_ru, List.mem_toFinset.mpr (heq ▸ hb_rv)⟩); omega
  have hpen_ne : ∀ {c : W}, T.Adj w₀ c → T.dist r c = T.dist r w₀ + 1 →
      c ≠ (hT.uniquePath r w₀).penultimate := fun {c} hwc hdrc hcpen ↦ by
    by_cases hwr : r = w₀
    · subst hwr; simp only [IsTree.uniquePath_self, Walk.penultimate] at hcpen
      exact hwc.ne hcpen.symm
    · have hp_mem := (hT.uniquePath r w₀).getVert_mem_support ((hT.uniquePath r w₀).length - 1)
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hp_mem
      have hadj_p := (hT.uniquePath r w₀).adj_penultimate (Walk.not_nil_of_ne hwr)
      change T.dist r (hT.uniquePath r w₀).penultimate +
        T.dist (hT.uniquePath r w₀).penultimate w₀ = T.dist r w₀ at h1
      rw [dist_eq_one_iff_adj.mpr hadj_p, ← hcpen] at h1; omega
  have hr_a := start_mem_bridgeReachSet_of_ne_penultimate hT hwa (hpen_ne hwa hd_ra)
  have hr_b := start_mem_bridgeReachSet_of_ne_penultimate hT hwb (hpen_ne hwb hd_rb)
  have hu_a : u ∈ T.bridgeReachSet a w₀ := end_mem_bridgeReachSet_snd hT hwu_ne
  have hv_b : v ∈ T.bridgeReachSet b w₀ := end_mem_bridgeReachSet_snd hT hwv_ne
  have hdisj := disjoint_bridgeReachSet_of_ne_neighbors hT hwa hwb hab
  have hv_wa := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (isBridge_of_tree_adj hT hwa.symm) v).mpr (Set.disjoint_right.mp hdisj hv_b)
  have hu_wb := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (isBridge_of_tree_adj hT hwb.symm) u).mpr (Set.disjoint_left.mp hdisj hu_a)
  exact ⟨w₀, a, b, hwa, hwb, hab, hu_a, hv_wa, hv_b, hu_wb, hr_a, hr_b, hwu_eq_wv⟩

private lemma exists_cleanTerminal_in_majorFree_branch {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    {v c : compVerts H} (hvmaj : IsMajorVertex (compGraph H) v)
    (hvc : (compGraph H).Adj v c)
    (hno_att : Disjoint ((compGraph H).bridgeReachSet c v) (compAttachSet H))
    (hno_maj : ∀ w ∈ (compGraph H).bridgeReachSet c v, ¬ IsMajorVertex (compGraph H) w) :
    ∃ t ∈ (compGraph H).bridgeReachSet c v, IsCleanTerminal H t v := by
  have hT := isTree_compGraph H
  obtain ⟨t, ht_in, ht_deg1, hpath⟩ := exists_deg_one_path_in_branch hT hvc
  have htv : IsTerminalOf (compGraph H) t v :=
    (isTerminalOf_iff_exists_degTwo_path hT.connected).mpr
      ⟨ht_deg1, hvmaj.three_le_degree, hT.uniquePath t v, hT.uniquePath_isPath t v,
        fun y hy hyt hyv ↦ (hpath y hy hyv).2 hyt hno_maj⟩
  refine ⟨t, ht_in, isCleanTerminal_iff.mpr ⟨htv, fun w hw hwv hw_att ↦ ?_⟩⟩
  have htp_eq : terminalPath hT.connected htv = hT.uniquePath t v :=
    hT.uniquePath_eq_of_isPath (terminalPath_spec hT.connected htv).1
  exact Set.disjoint_left.mp hno_att ((hpath w (htp_eq ▸ hw) hwv).1) hw_att

private lemma no_major_in_branch_of_disjoint_cleanTerminalBasis {G : SimpleGraph V}
    [DecidableRel G.Adj] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    {w₀ a : compVerts H} (hwa : (compGraph H).Adj w₀ a)
    (hno_att : Disjoint ((compGraph H).bridgeReachSet a w₀) (compAttachSet H))
    (hno_basis : Disjoint ((compGraph H).bridgeReachSet a w₀)
      (Subtype.val ⁻¹' (cleanTerminalBasis H : Set V))) :
    ∀ w ∈ (compGraph H).bridgeReachSet a w₀, ¬ IsMajorVertex (compGraph H) w := by
  classical
  have hT := isTree_compGraph H
  have hbr_aw : (compGraph H).IsBridge s(a, w₀) := isBridge_of_tree_adj hT hwa.symm
  intro w₀_cand hw₀_in hw₀_maj
  let M : Finset (compVerts H) := Finset.univ.filter fun w ↦
    w ∈ (compGraph H).bridgeReachSet a w₀ ∧ IsMajorVertex (compGraph H) w
  obtain ⟨v, hvM, hvmax⟩ := M.exists_max_image ((compGraph H).dist w₀)
    ⟨w₀_cand, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀_in, hw₀_maj⟩⟩
  obtain ⟨hv_in, hvmaj⟩ := (Finset.mem_filter.mp hvM).2
  let bad := (hT.uniquePath w₀ v).penultimate
  have hrem : 2 ≤ ((compGraph H).neighborFinset v \ {bad}).card := by
    have hle := Finset.le_card_sdiff {bad} ((compGraph H).neighborFinset v)
    rw [Finset.card_singleton, card_neighborFinset_eq_degree] at hle
    have := hvmaj.three_le_degree; omega
  obtain ⟨c₁, c₂, hc₁, hc₂, hc₁₂⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < ((compGraph H).neighborFinset v \ {bad}).card)
  rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton] at hc₁ hc₂
  have hsub_free : ∀ c : compVerts H, (compGraph H).Adj v c → c ≠ bad →
      (compGraph H).bridgeReachSet c v ⊆ (compGraph H).bridgeReachSet a w₀ ∧
        ∀ x ∈ (compGraph H).bridgeReachSet c v, ¬ IsMajorVertex (compGraph H) x :=
    fun c hvc hcbad ↦ by
      have hbr_cv : (compGraph H).IsBridge s(c, v) := isBridge_of_tree_adj hT hvc.symm
      have hw₀_side := start_mem_bridgeReachSet_of_ne_penultimate hT hvc hcbad
      have hsub : (compGraph H).bridgeReachSet c v ⊆ (compGraph H).bridgeReachSet a w₀ :=
        fun x hx ↦ by
          by_contra hx_not
          have hx_wa := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
            hbr_aw x).mpr hx_not
          have hd_wx := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_cv)
            hw₀_side hx
          have hd_vx := hT.connected.dist_eq_add_one_add_of_isBridge hbr_aw hv_in hx_wa
          have hd_vw := hT.connected.dist_eq_add_one_add_of_isBridge hbr_aw hv_in
            ((compGraph H).self_mem_bridgeReachSet w₀ a)
          simp only [SimpleGraph.dist_self, add_zero] at hd_vw
          have htri : (compGraph H).dist v x ≤ 1 + (compGraph H).dist c x :=
            (hT.connected.dist_triangle (v := c)).trans_eq (by rw [dist_eq_one_iff_adj.mpr hvc])
          have hc_vw : (compGraph H).dist w₀ v = (compGraph H).dist v w₀ := SimpleGraph.dist_comm
          omega
      refine ⟨hsub, fun x hx hxmaj ↦ ?_⟩
      have hle := hvmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hsub hx, hxmaj⟩)
      have hd := hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_cv) hw₀_side hx
      omega
  obtain ⟨hsub₁, hfree₁⟩ := hsub_free c₁ hc₁.1 hc₁.2
  obtain ⟨hsub₂, hfree₂⟩ := hsub_free c₂ hc₂.1 hc₂.2
  obtain ⟨t₁, ht₁_in, ht₁_cl⟩ :=
    exists_cleanTerminal_in_majorFree_branch hvmaj hc₁.1 (hno_att.mono_left hsub₁) hfree₁
  obtain ⟨t₂, ht₂_in, ht₂_cl⟩ :=
    exists_cleanTerminal_in_majorFree_branch hvmaj hc₂.1 (hno_att.mono_left hsub₂) hfree₂
  have ht₁₂ : t₁ ≠ t₂ := fun heq ↦ Set.disjoint_left.mp
    (disjoint_bridgeReachSet_of_ne_neighbors hT hc₁.1 hc₂.1 hc₁₂) ht₁_in (heq ▸ ht₂_in)
  exact ht₁₂ (eq_of_isCleanTerminal_of_notMem_cleanTerminalBasis ht₁_cl ht₂_cl
    (Set.disjoint_left.mp hno_basis (hsub₁ ht₁_in))
    (Set.disjoint_left.mp hno_basis (hsub₂ ht₂_in)))

/-- On any component `H` of `G \ M` that either is not a path graph or has at least two attachment
vertices, if `u, v, r : compVerts H` satisfy `(compGraph H).dist r u = (compGraph H).dist r v`, `r`
separates both `u` and `v` from `compAttachSet H`, and every `γ ∈ cleanTerminalBasis H` inheriting
`r`'s additive distance split is equidistant in `compGraph H` from `u` and `v`, then `u = v`. -/
theorem eq_of_cleanTerminalBasis_and_root_dist_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hor : ¬ IsPathGraph (compGraph H) ∨
      ∃ q₁ ∈ compAttachSet H, ∃ q₂ ∈ compAttachSet H, q₁ ≠ q₂)
    {u v r : compVerts H}
    (hru : (compGraph H).dist r u = (compGraph H).dist r v)
    (hatt_u : ∀ q ∈ compAttachSet H,
      (compGraph H).dist u q = (compGraph H).dist u r + (compGraph H).dist r q)
    (hatt_v : ∀ q ∈ compAttachSet H,
      (compGraph H).dist v q = (compGraph H).dist v r + (compGraph H).dist r q)
    (hclean_eq : ∀ γ : compVerts H, γ.1 ∈ cleanTerminalBasis H →
      (∀ w : compVerts H,
        (compGraph H).dist u w = (compGraph H).dist u r + (compGraph H).dist r w →
        (compGraph H).dist v w = (compGraph H).dist v r + (compGraph H).dist r w →
        (compGraph H).dist γ w = (compGraph H).dist γ r + (compGraph H).dist r w) →
      (compGraph H).dist u γ = (compGraph H).dist v γ) :
    u = v := by
  classical
  by_contra huv
  have hT := isTree_compGraph H
  obtain ⟨w₀, a, b, hwa, hwb, hab, hu_a, hv_wa, hv_b, hu_wb, hr_wa, hr_wb, hwu_eq_wv⟩ :=
    exists_midpoint_split_of_tree_dist_eq hT huv hru
  have hbr_a := isBridge_of_tree_adj hT hwa.symm
  have hnot_br : ∀ {c z : compVerts H}, (compGraph H).Adj w₀ c →
      z ∈ (compGraph H).bridgeReachSet c w₀ → r ∈ (compGraph H).bridgeReachSet w₀ c →
      ∀ w : compVerts H,
        (compGraph H).dist z w = (compGraph H).dist z r + (compGraph H).dist r w →
        w ∉ (compGraph H).bridgeReachSet c w₀ :=
    fun {c z} hwc hz_c hr_wc w hzw hw_c ↦ by
      have hbr_c := isBridge_of_tree_adj hT hwc.symm
      have h1 := hT.connected.dist_eq_add_one_add_of_isBridge hbr_c hz_c hr_wc
      have h2 := hT.connected.dist_eq_add_one_add_of_isBridge hbr_c hw_c hr_wc
      have htri : (compGraph H).dist z w ≤ (compGraph H).dist z c + (compGraph H).dist c w :=
        hT.connected.dist_triangle
      have hc1 : (compGraph H).dist w r = (compGraph H).dist r w := SimpleGraph.dist_comm
      have hc2 : (compGraph H).dist w c = (compGraph H).dist c w := SimpleGraph.dist_comm
      omega
  have hdisj_att_a : Disjoint ((compGraph H).bridgeReachSet a w₀) (compAttachSet H) :=
    Set.disjoint_left.mpr fun q hqa hq_att ↦ hnot_br hwa hu_a hr_wa q (hatt_u q hq_att) hqa
  have hdisj_att_b : Disjoint ((compGraph H).bridgeReachSet b w₀) (compAttachSet H) :=
    Set.disjoint_left.mpr fun q hqb hq_att ↦ hnot_br hwb hv_b hr_wb q (hatt_v q hq_att) hqb
  have hsplit_c : ∀ {c : compVerts H}, (compGraph H).Adj w₀ c →
      r ∈ (compGraph H).bridgeReachSet w₀ c → ∀ γ ∈ (compGraph H).bridgeReachSet c w₀,
      ∀ w : compVerts H,
        (compGraph H).dist u w = (compGraph H).dist u r + (compGraph H).dist r w →
        w ∉ (compGraph H).bridgeReachSet c w₀ →
        (compGraph H).dist γ w = (compGraph H).dist γ r + (compGraph H).dist r w :=
    fun {c} hwc hr_wc γ hγ_c w huw hw_not_c ↦ by
      have hbr_c := isBridge_of_tree_adj hT hwc.symm
      have hw_wc := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        hbr_c w).mpr hw_not_c
      have hd_γw := hT.connected.dist_eq_add_one_add_of_isBridge hbr_c hγ_c hw_wc
      have hd_γr := hT.connected.dist_eq_add_one_add_of_isBridge hbr_c hγ_c hr_wc
      have hw_wa := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem hbr_a w).mpr
        (hnot_br hwa hu_a hr_wa w huw)
      have h1 := hT.connected.dist_eq_add_one_add_of_isBridge hbr_a hu_a hw_wa
      have h2 := hT.connected.dist_eq_add_one_add_of_isBridge hbr_a hu_a hr_wa
      omega
  have hdisj_basis_a : Disjoint ((compGraph H).bridgeReachSet a w₀)
      (Subtype.val ⁻¹' (cleanTerminalBasis H : Set V)) :=
    Set.disjoint_left.mpr fun γ hγa hγB ↦ by
      have hd_γv := hT.connected.dist_eq_add_one_add_of_isBridge hbr_a hγa hv_wa
      have htri : (compGraph H).dist γ u ≤ (compGraph H).dist γ a + (compGraph H).dist a u :=
        hT.connected.dist_triangle
      have hd_wu : (compGraph H).dist w₀ u = 1 + (compGraph H).dist a u := by
        simpa using hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_a)
          ((compGraph H).self_mem_bridgeReachSet w₀ a) hu_a
      have heq := hclean_eq γ hγB fun w huw _ ↦
        hsplit_c hwa hr_wa γ hγa w huw (hnot_br hwa hu_a hr_wa w huw)
      have hc1 : (compGraph H).dist γ u = (compGraph H).dist u γ := SimpleGraph.dist_comm
      have hc2 : (compGraph H).dist γ v = (compGraph H).dist v γ := SimpleGraph.dist_comm
      omega
  have hdisj_basis_b : Disjoint ((compGraph H).bridgeReachSet b w₀)
      (Subtype.val ⁻¹' (cleanTerminalBasis H : Set V)) :=
    Set.disjoint_left.mpr fun γ hγb hγB ↦ by
      have hbr_b := isBridge_of_tree_adj hT hwb.symm
      have hd_γu := hT.connected.dist_eq_add_one_add_of_isBridge hbr_b hγb hu_wb
      have htri : (compGraph H).dist γ v ≤ (compGraph H).dist γ b + (compGraph H).dist b v :=
        hT.connected.dist_triangle
      have hd_wv : (compGraph H).dist w₀ v = 1 + (compGraph H).dist b v := by
        simpa using hT.connected.dist_eq_add_one_add_of_isBridge (Sym2.eq_swap ▸ hbr_b)
          ((compGraph H).self_mem_bridgeReachSet w₀ b) hv_b
      have heq := hclean_eq γ hγB fun w huw hvw ↦
        hsplit_c hwb hr_wb γ hγb w huw (hnot_br hwb hv_b hr_wb w hvw)
      have hc1 : (compGraph H).dist γ u = (compGraph H).dist u γ := SimpleGraph.dist_comm
      have hc2 : (compGraph H).dist γ v = (compGraph H).dist v γ := SimpleGraph.dist_comm
      omega
  have hfree_a := no_major_in_branch_of_disjoint_cleanTerminalBasis hwa hdisj_att_a hdisj_basis_a
  have hfree_b := no_major_in_branch_of_disjoint_cleanTerminalBasis hwb hdisj_att_b hdisj_basis_b
  have hwmaj : IsMajorVertex (compGraph H) w₀ := by
    by_contra hnot_w
    have hdeg2 : (compGraph H).degree w₀ = 2 := by
      have hge2 : 2 ≤ (compGraph H).degree w₀ := by
        rw [← card_neighborFinset_eq_degree]
        refine (Finset.card_pair hab).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rw [mem_neighborFinset]
        rcases hz with rfl | rfl <;> assumption
      rw [isMajorVertex_iff] at hnot_w; omega
    have hmem_ab : ∀ w : compVerts H, w ≠ w₀ →
        w ∈ (compGraph H).bridgeReachSet a w₀ ∨ w ∈ (compGraph H).bridgeReachSet b w₀ :=
      fun w hww₀ ↦ by
        let c := (hT.uniquePath w₀ w).snd
        have hwc := (hT.uniquePath w₀ w).adj_snd (Walk.not_nil_of_ne hww₀.symm)
        have hw_c := end_mem_bridgeReachSet_snd hT hww₀.symm
        by_contra hc_not; push Not at hc_not
        have hca : c ≠ a := fun h ↦ hc_not.1 (h ▸ hw_c)
        have hcb : c ≠ b := fun h ↦ hc_not.2 (h ▸ hw_c)
        have hsub3 : ({c, a, b} : Finset (compVerts H)) ⊆ (compGraph H).neighborFinset w₀ :=
          fun t ht ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rw [mem_neighborFinset]
            rcases ht with rfl | rfl | rfl <;> assumption
        have hle := Finset.card_le_card hsub3
        rw [Finset.card_insert_of_notMem (by simp [hca, hcb]),
          Finset.card_pair hab, card_neighborFinset_eq_degree, hdeg2] at hle; omega
    rcases hor with hnp | ⟨q₁, hq₁, q₂, hq₂, hq₁₂⟩
    · have hno_maj_T : ∀ w : compVerts H, ¬ IsMajorVertex (compGraph H) w := fun w hwm ↦
        (hmem_ab w fun h ↦ hnot_w (h ▸ hwm)).elim (fun hw ↦ hfree_a w hw hwm)
          (fun hw ↦ hfree_b w hw hwm)
      exact hnp ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hT.isAcyclic).mpr
        ⟨hT.connected, fun w ↦ by have := hno_maj_T w; rw [isMajorVertex_iff] at this; omega⟩)
    · obtain ⟨q, hq_att, hqw₀⟩ : ∃ q ∈ compAttachSet H, q ≠ w₀ :=
        if h1 : q₁ = w₀ then ⟨q₂, hq₂, fun h2 ↦ hq₁₂ (h1.trans h2.symm)⟩ else ⟨q₁, hq₁, h1⟩
      exact (hmem_ab q hqw₀).elim (fun hqa ↦ Set.disjoint_left.mp hdisj_att_a hqa hq_att)
        (fun hqb ↦ Set.disjoint_left.mp hdisj_att_b hqb hq_att)
  obtain ⟨t₁, ht₁_a, ht₁_cl⟩ :=
    exists_cleanTerminal_in_majorFree_branch hwmaj hwa hdisj_att_a hfree_a
  obtain ⟨t₂, ht₂_b, ht₂_cl⟩ :=
    exists_cleanTerminal_in_majorFree_branch hwmaj hwb hdisj_att_b hfree_b
  have ht₁₂ : t₁ ≠ t₂ := fun heq ↦ Set.disjoint_left.mp
    (disjoint_bridgeReachSet_of_ne_neighbors hT hwa hwb hab) ht₁_a (heq ▸ ht₂_b)
  exact ht₁₂ (eq_of_isCleanTerminal_of_notMem_cleanTerminalBasis ht₁_cl ht₂_cl
    (Set.disjoint_left.mp hdisj_basis_a ht₁_a) (Set.disjoint_left.mp hdisj_basis_b ht₂_b))

/-- `resolvingSetS hG hc` resolves every pair of vertices inside a Type A component `H`. -/
theorem eq_of_isTypeAComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hA : IsTypeAComp H) {u v : compVerts H}
    (hdist : ∀ s ∈ resolvingSetS hG hc, G.dist u.1 s = G.dist v.1 s) :
    u = v := by
  let hAB : IsTypeAComp H ∨ IsTypeBComp H := Or.inl hA
  have hT := isTree_compGraph H
  obtain ⟨x, y, α, β, hxy, hα, hβ, hxa, hyb, -⟩ := exists_attach_of_typeAB hAB
  have hatt_eq : compAttachSet H = {x, y} := compAttachSet_eq_pair hAB hxy hα hβ hxa hyb
  have hproj_eq : compProj hAB u = compProj hAB v := compProj_eq_of_isTypeAComp hA hdist
  set z := compProj hAB u
  have hα_notH : α ∉ compVerts H := fun h ↦ compVerts_subset_compl_junctionSetM H h hα
  have huα : G.dist u.1 α = (compGraph H).dist u z + G.dist z.1 α :=
    dist_eq_compGraph_dist_compProj_add_dist hAB u (w := α) fun h ↦ (hα_notH h).elim
  have hvα : G.dist v.1 α = (compGraph H).dist v z + G.dist z.1 α := by
    simpa [← hproj_eq] using
      dist_eq_compGraph_dist_compProj_add_dist hAB v (w := α) fun h ↦ (hα_notH h).elim
  have heqα := hdist α (junctionSetM_subset_resolvingSetS hG hc hα)
  have hd_zu : (compGraph H).dist z u = (compGraph H).dist z v := by
    have hc1 : (compGraph H).dist u z = (compGraph H).dist z u := SimpleGraph.dist_comm
    have hc2 : (compGraph H).dist v z = (compGraph H).dist z v := SimpleGraph.dist_comm
    omega
  have hu_sp := (compProj_spec hAB u hxy hα hβ hxa hyb).2
  have hv_sp : ∀ w ∈ (hT.uniquePath x y).support,
      (compGraph H).dist v w = (compGraph H).dist v z + (compGraph H).dist z w := by
    intro w hw; simpa [← hproj_eq] using (compProj_spec hAB v hxy hα hβ hxa hyb).2 w hw
  have hatt_sp : ∀ q ∈ compAttachSet H, q ∈ (hT.uniquePath x y).support := fun q hq ↦ by
    rcases Set.mem_insert_iff.mp (hatt_eq ▸ hq) with hqx | hqy
    · rw [hqx]; exact Walk.start_mem_support _
    · rw [Set.mem_singleton_iff.mp hqy]; exact Walk.end_mem_support _
  refine eq_of_cleanTerminalBasis_and_root_dist_eq
    (Or.inr ⟨x, hatt_eq ▸ Set.mem_insert x {y}, y,
      hatt_eq ▸ Set.mem_insert_of_mem x (Set.mem_singleton y), hxy⟩)
    hd_zu (fun q hq ↦ hu_sp q (hatt_sp q hq)) (fun q hq ↦ hv_sp q (hatt_sp q hq))
    fun γ hγB hγ_split ↦ ?_
  obtain ⟨_, v', -, hcl⟩ := exists_isCleanTerminal_of_mem_cleanTerminalBasis hγB
  have hnp : ¬ IsPathGraph (compGraph H) := fun hP ↦ by
    have hle2 := ((isPathGraph_iff_connected_deg_le_two_of_isAcyclic hT.isAcyclic).mp hP).2 v'
    have hge3 := hcl.isTerminalOf.isMajorVertex.three_le_degree; omega
  have hSH := compBasisSH_of_isTypeAComp_of_not_isPathGraph hA hnp
  have hproj_γ : compProj hAB γ = z :=
    compProj_eq_of_dist_add hAB hxy hα hβ hxa hyb (compProj_spec hAB u hxy hα hβ hxa hyb).1
      fun w hw ↦ hγ_split w (hu_sp w hw) (hv_sp w hw)
  rw [← dist_eq_compGraph_dist_of_compProj_eq hAB hproj_γ.symm,
    ← dist_eq_compGraph_dist_of_compProj_eq hAB (hproj_eq.symm.trans hproj_γ.symm)]
  exact hdist γ.1 (compBasisSH_subset_resolvingSetS H (hSH ▸ hγB))

end TypeAResolution

end Papers.arxiv_2111_07845

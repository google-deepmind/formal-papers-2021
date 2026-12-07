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

public import Papers.arxiv_2111_07845.ResolvingSameAndTypeA

import PaperLib.Combinatorics.VertexSpan.BridgeMetric
import Papers.arxiv_2111_07845.Elementary

/-!
# Type B and Type C Component Resolution and Global Resolving Set Theorem

Proves that `resolvingSetS` resolves every connected component of Type B and Type C in `G \ M`,
and concludes that `resolvingSetS` is a metric generator (resolving set) of `G`, from Section 3.2
of Bousquet, Deschamps, Parreau, and Pelayo (`arXiv:2111.07845v2`,
`main.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_07845.compProj_eq_of_isTypeBComp`: spine projection equality on Type B
  components (``).
* `Papers.arxiv_2111_07845.eq_of_isTypeBComp`: resolution of Type B components (``).
* `Papers.arxiv_2111_07845.eq_of_isTypeCComp`: resolution of Type C components (``).
* `Papers.arxiv_2111_07845.isMetricGenerator_resolvingSetS`: `resolvingSetS hG hc` is a metric
  generator of `G` (``).

## Source correspondence

* `main.tex`: `` (lines 561–599), ``
  (lines 601–625), `` (lines 628–641), and `` (lines 643–649).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

/-! ### 1. Tree-Path Splitting and Type B Spine Distance Helpers -/

section SpineHelpers

variable {V : Type*} [Fintype V]

private lemma dist_compBorderM_to_spine_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) {x y : compVerts H} {α : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hxa : G.Adj x.1 α) (hya : G.Adj y.1 α)
    {z : compVerts H} (_hz : z ∈ ((isTree_compGraph H).uniquePath x y).support) :
    G.dist z.1 α = 1 + min ((compGraph H).dist z x) ((compGraph H).dist z y) := by
  classical
  have hT := isTree_compGraph H
  have hle_x : G.dist z.1 α ≤ 1 + (compGraph H).dist z x := by
    have h1 : G.dist z.1 x.1 ≤ (compGraph H).dist z x := dist_le_induce_dist (hT.connected z x)
    have h2 : G.dist z.1 α ≤ G.dist z.1 x.1 + 1 :=
      (hG.dist_triangle (v := x.1)).trans_eq (by rw [dist_eq_one_iff_adj.mpr hxa])
    omega
  have hle_y : G.dist z.1 α ≤ 1 + (compGraph H).dist z y := by
    have h1 : G.dist z.1 y.1 ≤ (compGraph H).dist z y := dist_le_induce_dist (hT.connected z y)
    have h2 : G.dist z.1 α ≤ G.dist z.1 y.1 + 1 :=
      (hG.dist_triangle (v := y.1)).trans_eq (by rw [dist_eq_one_iff_adj.mpr hya])
    omega
  refine le_antisymm (by omega) ?_
  obtain ⟨w, hw⟩ := (hG z.1 α).exists_walk_length_eq_dist
  have hα_notH : α ∉ compVerts H := fun h ↦ compVerts_subset_compl_junctionSetM H h hα
  obtain ⟨q, γ, hγH, hqγ, p₁, p₂, hlen⟩ :=
    walk_first_exit_in_S w z.2 ⟨α, w.end_mem_support, hα_notH⟩
  have hpair_eq := eq_pair_compBoundaryPairs hB.1 (p₁ := (x.1, α)) (p₂ := (y.1, α))
    (mem_compBoundaryPairs_iff.mpr ⟨x.2, hα, hxa⟩)
    (mem_compBoundaryPairs_iff.mpr ⟨y.2, hα, hya⟩) (fun h ↦ hxy (Subtype.ext (congrArg Prod.fst h)))
  have hmem : (q.1, γ) ∈ ({(x.1, α), (y.1, α)} : Finset (V × V)) := hpair_eq ▸
    mem_compBoundaryPairs_iff.mpr ⟨q.2, mem_junctionSetM_of_adj_compVerts q.2 hγH hqγ, hqγ⟩
  have hd1 : (compGraph H).dist z q ≤ p₁.length := (compGraph H).dist_le p₁
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · have hqx : q = x := Subtype.ext (congrArg Prod.fst h1); subst hqx; omega
  · have hqy : q = y := Subtype.ext (congrArg Prod.fst (Finset.mem_singleton.mp h2))
    subst hqy; omega

private lemma typeB_dist_eq_of_compProj_eq_midpoint {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) {x y : compVerts H} {α : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hxa : G.Adj x.1 α) (hya : G.Adj y.1 α)
    {u γ : compVerts H} (hγ_proj : compProj (Or.inr hB) γ = compMidpoint (Or.inr hB)) :
    G.dist u.1 γ.1 = (compGraph H).dist u γ := by
  classical
  let hAB : IsTypeAComp H ∨ IsTypeBComp H := Or.inr hB
  set ρ := compMidpoint hAB; set zu := compProj hAB u
  by_cases heq_z : zu = ρ
  · exact dist_eq_compGraph_dist_of_compProj_eq hAB (heq_z.trans hγ_proj.symm)
  · have hT := isTree_compGraph H
    have hρ_sp := (compMidpoint_spec hAB hxy hα hα hxa hya).1
    have hzu_sp := (compProj_spec hAB u hxy hα hα hxa hya).1
    have huρ_add : (compGraph H).dist u ρ =
        (compGraph H).dist u zu + (compGraph H).dist zu ρ :=
      (compProj_spec hAB u hxy hα hα hxa hya).2 ρ hρ_sp
    have hle : G.dist u.1 γ.1 ≤ (compGraph H).dist u γ :=
      dist_le_induce_dist (hT.connected u γ)
    refine le_antisymm hle ?_
    obtain ⟨w, hw⟩ := (hG u.1 γ.1).exists_walk_length_eq_dist
    by_cases hout : ∃ z ∈ w.support, z ∉ compVerts H
    · obtain ⟨q₁, q₂, α₁, hα₁H, β₁, hβ₁H, hq₁, hq₂, hbound⟩ :=
        walk_exit_entry_in_S (S := compVerts H) w hout
      have hα₁M := mem_junctionSetM_of_adj_compVerts q₁.2 hα₁H hq₁
      have hβ₁M := mem_junctionSetM_of_adj_compVerts q₂.2 hβ₁H hq₂
      have hpair_eq := eq_pair_compBoundaryPairs hB.1 (p₁ := (x.1, α)) (p₂ := (y.1, α))
        (mem_compBoundaryPairs_iff.mpr ⟨x.2, hα, hxa⟩)
        (mem_compBoundaryPairs_iff.mpr ⟨y.2, hα, hya⟩)
        (fun h ↦ hxy (Subtype.ext (congrArg Prod.fst h)))
      have hsp_mem : ∀ q : compVerts H, ∀ m, m ∈ junctionSetM hG hc → G.Adj q.1 m →
          q = x ∨ q = y := fun q m hm hqm ↦ by
        have hmem : (q.1, m) ∈ ({(x.1, α), (y.1, α)} : Finset (V × V)) :=
          hpair_eq ▸ mem_compBoundaryPairs_iff.mpr ⟨q.2, hm, hqm⟩
        rcases Finset.mem_insert.mp hmem with h1 | h2
        · exact Or.inl (Subtype.ext (congrArg Prod.fst h1))
        · exact Or.inr (Subtype.ext (congrArg Prod.fst (Finset.mem_singleton.mp h2)))
      have hq₁_or := hsp_mem q₁ α₁ hα₁M hq₁
      have hq₂_or := hsp_mem q₂ β₁ hβ₁M hq₂
      have hq₁_sp : q₁ ∈ (hT.uniquePath x y).support := by
        rcases hq₁_or with rfl | rfl <;> simp
      have hq₂_sp : q₂ ∈ (hT.uniquePath x y).support := by
        rcases hq₂_or with rfl | rfl <;> simp
      have huq₁ : (compGraph H).dist u q₁ =
          (compGraph H).dist u zu + (compGraph H).dist zu q₁ :=
        (compProj_spec hAB u hxy hα hα hxa hya).2 q₁ hq₁_sp
      have hγq₂ : (compGraph H).dist γ q₂ =
          (compGraph H).dist γ ρ + (compGraph H).dist ρ q₂ := by
        simpa [hγ_proj] using (compProj_spec hAB γ hxy hα hα hxa hya).2 q₂ hq₂_sp
      have htri_uγ : (compGraph H).dist u γ ≤
          (compGraph H).dist u ρ + (compGraph H).dist ρ γ := hT.connected.dist_triangle
      have hbal : (compGraph H).dist x ρ ≤ (compGraph H).dist y ρ + 1 ∧
          (compGraph H).dist y ρ ≤ (compGraph H).dist x ρ + 1 :=
        (compMidpoint_spec hAB hxy hα hα hxa hya).2
      have hadd_xy := hT.dist_add_dist_eq_of_mem_uniquePath_support hzu_sp
      have hadd_ρ := hT.dist_add_dist_eq_of_mem_uniquePath_support hρ_sp
      have hcomm_xρ : (compGraph H).dist ρ x = (compGraph H).dist x ρ := SimpleGraph.dist_comm
      have hcomm_yρ : (compGraph H).dist ρ y = (compGraph H).dist y ρ := SimpleGraph.dist_comm
      have hcomm_γq2 : (compGraph H).dist q₂ γ = (compGraph H).dist γ q₂ := SimpleGraph.dist_comm
      have hcomm_ργ : (compGraph H).dist ρ γ = (compGraph H).dist γ ρ := SimpleGraph.dist_comm
      have hcomm_ρq2 : (compGraph H).dist q₂ ρ = (compGraph H).dist ρ q₂ := SimpleGraph.dist_comm
      have hcomm_zx : (compGraph H).dist x zu = (compGraph H).dist zu x := SimpleGraph.dist_comm
      have hcomm_zy : (compGraph H).dist y zu = (compGraph H).dist zu y := SimpleGraph.dist_comm
      have hcomm_zρ : (compGraph H).dist ρ zu = (compGraph H).dist zu ρ := SimpleGraph.dist_comm
      have hzq₁_plus : (compGraph H).dist zu ρ ≤
          (compGraph H).dist zu q₁ + (compGraph H).dist ρ q₂ + 2 := by
        rcases hq₁_or with hq1 | hq1 <;> rcases hq₂_or with hq2 | hq2
        · rw [hq1, hq2]
          have := hT.connected.dist_triangle (u := zu) (v := x) (w := ρ)
          omega
        · rw [hq1, hq2]
          have hzu_split : zu ∈ (hT.uniquePath x ρ).support ∨ zu ∈ (hT.uniquePath ρ y).support := by
            rwa [← hT.uniquePath_append_of_mem_support hρ_sp, Walk.mem_support_append_iff] at hzu_sp
          rcases hzu_split with h1 | h2
          · have := hT.dist_add_dist_eq_of_mem_uniquePath_support h1; omega
          · have := hT.dist_add_dist_eq_of_mem_uniquePath_support h2; omega
        · rw [hq1, hq2]
          have hzu_split : zu ∈ (hT.uniquePath x ρ).support ∨ zu ∈ (hT.uniquePath ρ y).support := by
            rwa [← hT.uniquePath_append_of_mem_support hρ_sp, Walk.mem_support_append_iff] at hzu_sp
          rcases hzu_split with h1 | h2
          · have := hT.dist_add_dist_eq_of_mem_uniquePath_support h1; omega
          · have := hT.dist_add_dist_eq_of_mem_uniquePath_support h2; omega
        · rw [hq1, hq2]
          have := hT.connected.dist_triangle (u := zu) (v := y) (w := ρ)
          omega
      change (compGraph H).dist u q₁ + 1 + G.dist α₁ β₁ + 1 + (compGraph H).dist q₂ γ ≤ w.length
        at hbound
      omega
    · push Not at hout
      let q : (compGraph H).Walk u γ := (w.induce (compVerts H) hout).copy rfl rfl
      have hle_q := (compGraph H).dist_le q
      have hq : q.length = (w.induce (compVerts H) hout).length := Walk.length_copy _ _ _
      have hmap := congrArg Walk.length (w.map_induce hout)
      rw [Walk.length_map] at hmap
      exact (hle_q.trans_eq (hq.trans hmap)).trans_eq hw

end SpineHelpers

/-! ### 2. Type B Spine-Projection Equality (``) and Resolution (``) -/

section TypeBResolution

variable {V : Type*} [Fintype V]

private lemma compGraph_dist_split_of_compProj_ne {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) {x y : compVerts H} {α β : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hβ : β ∈ junctionSetM hG hc)
    (hxa : G.Adj x.1 α) (hyb : G.Adj y.1 β) {u γ : compVerts H}
    (hne : compProj hAB u ≠ compProj hAB γ) :
    (compGraph H).dist u γ =
      (compGraph H).dist u (compProj hAB u) +
        (compGraph H).dist (compProj hAB u) (compProj hAB γ) +
        (compGraph H).dist (compProj hAB γ) γ := by
  have hT := isTree_compGraph H
  set zu := compProj hAB u; set zγ := compProj hAB γ
  have hzu_sp : zu ∈ (hT.uniquePath x y).support :=
    (compProj_spec hAB u hxy hα hβ hxa hyb).1
  have hzγ_sp : zγ ∈ (hT.uniquePath x y).support :=
    (compProj_spec hAB γ hxy hα hβ hxa hyb).1
  have hzu_add : ∀ w ∈ (hT.uniquePath x y).support,
      (compGraph H).dist u w = (compGraph H).dist u zu + (compGraph H).dist zu w :=
    (compProj_spec hAB u hxy hα hβ hxa hyb).2
  have hzγ_add : ∀ w ∈ (hT.uniquePath x y).support,
      (compGraph H).dist γ w = (compGraph H).dist γ zγ + (compGraph H).dist zγ w :=
    (compProj_spec hAB γ hxy hα hβ hxa hyb).2
  have hpos : ∀ p q : compVerts H, p ≠ q → 0 < (compGraph H).dist p q := fun p q hpq ↦
    Nat.pos_of_ne_zero fun h0 ↦ hpq ((hT.connected p q).dist_eq_zero_iff.mp h0)
  have h_sub_sp : ∀ q ∈ (hT.uniquePath zu zγ).support, q ∈ (hT.uniquePath x y).support := by
    intro r hr
    have hzu_split := hT.uniquePath_append_of_mem_support hzu_sp
    by_cases hrx : zγ ∈ (hT.uniquePath x zu).support
    · have h1 := hT.uniquePath_append_of_mem_support hrx
      rw [← hzu_split]; refine Walk.support_subset_support_append_left _ _ ?_
      rw [← h1]; refine Walk.support_subset_support_append_right _ _ ?_
      rwa [← hT.uniquePath_reverse zu zγ, Walk.support_reverse, List.mem_reverse]
    · have hzγ_zy : zγ ∈ (hT.uniquePath zu y).support := by
        rw [← hzu_split, Walk.support_append, List.mem_append] at hzγ_sp
        exact hzγ_sp.elim (fun h ↦ (hrx h).elim) List.mem_of_mem_tail
      have h1 := hT.uniquePath_append_of_mem_support hzγ_zy
      rw [← hzu_split]; refine Walk.support_subset_support_append_right _ _ ?_
      rw [← h1]; exact Walk.support_subset_support_append_left _ _ hr
  have hp1_path : ((hT.uniquePath u zu).append (hT.uniquePath zu zγ)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath u zu).support_nodup,
      (hT.uniquePath_isPath zu zγ).support_nodup.tail, fun q hq1 _ hq2 hqe ↦ ?_⟩
    subst hqe
    have hqz : q ≠ zu := fun h ↦ (hT.uniquePath_isPath zu zγ).start_notMem_tail_support (h ▸ hq2)
    have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hq1
    have h2 := hzu_add q (h_sub_sp q (List.mem_of_mem_tail hq2))
    have := hpos q zu hqz
    have hcomm : (compGraph H).dist zu q = (compGraph H).dist q zu := SimpleGraph.dist_comm
    have hcomm2 : (compGraph H).dist u zu = (compGraph H).dist zu u := SimpleGraph.dist_comm
    omega
  have hp1_eq := hT.uniquePath_eq_of_isPath hp1_path
  have hp2_path : ((hT.uniquePath u zγ).append (hT.uniquePath zγ γ)).IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath u zγ).support_nodup,
      (hT.uniquePath_isPath zγ γ).support_nodup.tail, fun q hq1 _ hq2 hqe ↦ ?_⟩
    subst hqe
    have hqz : q ≠ zγ := fun h ↦ (hT.uniquePath_isPath zγ γ).start_notMem_tail_support (h ▸ hq2)
    have hq_mem : q ∈ (hT.uniquePath γ zγ).support := by
      rw [← hT.uniquePath_reverse zγ γ, Walk.support_reverse, List.mem_reverse]
      exact List.mem_of_mem_tail hq2
    have h_not_sp : q ∈ (hT.uniquePath x y).support → False := fun hq_sp ↦ by
      have h1 := hzγ_add q hq_sp
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hq_mem
      have := hpos q zγ hqz
      have hcomm : (compGraph H).dist zγ q = (compGraph H).dist q zγ := SimpleGraph.dist_comm
      have hcomm2 : (compGraph H).dist γ zγ = (compGraph H).dist zγ γ := SimpleGraph.dist_comm
      omega
    rw [← hp1_eq, Walk.support_append, List.mem_append] at hq1
    rcases hq1 with hqu | hqz'
    · have h1_u_zu : q ∈ (hT.uniquePath u zγ).support := by
        rw [← hp1_eq, Walk.support_append, List.mem_append]; exact Or.inl hqu
      have hduz : (compGraph H).dist u zγ = (compGraph H).dist u zu + (compGraph H).dist zu zγ := by
        have := congrArg Walk.length hp1_eq
        rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
          hT.uniquePath_length_eq_dist] at this
        exact this.symm
      have h_q_uzγ := hT.dist_add_dist_eq_of_mem_uniquePath_support h1_u_zu
      have h_q_uzu := hT.dist_add_dist_eq_of_mem_uniquePath_support hqu
      have h_q_zγ :
          (compGraph H).dist q zγ = (compGraph H).dist q zu + (compGraph H).dist zu zγ := by
        omega
      have h2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hq_mem
      have h4 := hzγ_add zu hzu_sp
      have h5 := hzu_add zγ hzγ_sp
      have h_pos_zz : 0 < (compGraph H).dist zu zγ := hpos zu zγ hne
      have h_pos_qz : 0 < (compGraph H).dist q zγ := hpos q zγ hqz
      have hcomm1 : (compGraph H).dist zγ q = (compGraph H).dist q zγ := SimpleGraph.dist_comm
      have hcomm2 : (compGraph H).dist zγ zu = (compGraph H).dist zu zγ := SimpleGraph.dist_comm
      have hcomm3 : (compGraph H).dist γ zγ = (compGraph H).dist zγ γ := SimpleGraph.dist_comm
      have hcomm4 : (compGraph H).dist γ zu = (compGraph H).dist zu γ := SimpleGraph.dist_comm
      have h_tri : (compGraph H).dist zu γ ≤
          (compGraph H).dist zu q + (compGraph H).dist q γ := hT.connected.dist_triangle
      have hcomm5 : (compGraph H).dist zu q = (compGraph H).dist q zu := SimpleGraph.dist_comm
      have h_tri2 : (compGraph H).dist γ q ≤
          (compGraph H).dist γ zu + (compGraph H).dist zu q := hT.connected.dist_triangle
      have hcomm6 : (compGraph H).dist γ q = (compGraph H).dist q γ := SimpleGraph.dist_comm
      omega
    · exact h_not_sp (h_sub_sp q (List.mem_of_mem_tail hqz'))
  have hlen1 := congrArg Walk.length hp1_eq
  have hlen2 := congrArg Walk.length (hT.uniquePath_eq_of_isPath hp2_path)
  rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
    hT.uniquePath_length_eq_dist] at hlen1 hlen2
  omega

private lemma mem_uniquePath_terminal_of_compProj_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) {x y t v : compVerts H} {α β : V}
    (hxy : x ≠ y) (hα : α ∈ junctionSetM hG hc) (hβ : β ∈ junctionSetM hG hc)
    (hxa : G.Adj x.1 α) (hyb : G.Adj y.1 β)
    (htv : IsTerminalOf (compGraph H) t v)
    (hx_br : x ∈ (terminalPath (isTree_compGraph H).connected htv).support ∧ x ≠ v)
    (hy_not : ¬ (y ∈ (terminalPath (isTree_compGraph H).connected htv).support ∧ y ≠ v))
    {w : compVerts H} (hw_proj : compProj hAB w = x) :
    w ∈ ((isTree_compGraph H).uniquePath t x).support := by
  classical
  have hT := isTree_compGraph H
  let p := terminalPath hT.connected htv
  obtain ⟨hp, hdeg2⟩ := terminalPath_spec hT.connected htv
  let p₁ := p.takeUntil x hx_br.1
  have hp₁ : p₁.IsPath := hp.takeUntil hx_br.1
  have hv_not₁ : v ∉ p₁.support := Walk.endpoint_notMem_support_takeUntil hp hx_br.1 hx_br.2.symm
  have hdeg₁ : ∀ z ∈ p₁.support, z ≠ t → z ≠ x → (compGraph H).degree z = 2 :=
    fun z hz hzt _ ↦ hdeg2 z (Walk.support_takeUntil_subset_support p hx_br.1 hz) hzt
      (fun hzv ↦ hv_not₁ (hzv ▸ hz))
  have hp₁_eq : p₁ = hT.uniquePath t x := hT.uniquePath_eq_of_isPath hp₁
  rw [← hp₁_eq]
  rcases path_prefix_or_passes_end_of_degTwo_path hp₁ htv.degree_eq_one hdeg₁
      (hT.uniquePath_isPath t w) with ⟨_, hweq⟩ | ⟨hlt_w, _, _⟩
  · exact hweq ▸ p₁.getVert_mem_support _
  · exfalso
    have hxt : x ≠ t := fun h ↦ by
      have hdeg1 : (compGraph H).degree x = 1 := h ▸ htv.degree_eq_one
      have hlen0 : p₁.length = 0 := by rw [hp₁_eq, h, IsTree.uniquePath_self, Walk.length_nil]
      have hwx : w ≠ x := fun hw0 ↦ by
        have : p₁.length < (hT.uniquePath t w).length := hlt_w
        rw [hw0, ← hp₁_eq] at this; omega
      let b := (hT.uniquePath x w).snd
      have hxb : (compGraph H).Adj x b := (hT.uniquePath x w).adj_snd (Walk.not_nil_of_ne hwx.symm)
      let sy := (hT.uniquePath x y).snd
      have hxsy : (compGraph H).Adj x sy := (hT.uniquePath x y).adj_snd (Walk.not_nil_of_ne hxy)
      obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
      have hbeq : b = sy := (huniq b hxb).trans (huniq sy hxsy).symm
      have hsy_xw : sy ∈ (hT.uniquePath x w).support := by
        rw [← hbeq]; exact (hT.uniquePath x w).getVert_mem_support 1
      have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hsy_xw
      have h2 := (compProj_spec hAB w hxy hα hβ hxa hyb).2 sy
        ((hT.uniquePath x y).getVert_mem_support 1)
      rw [hw_proj] at h2
      have hpos_sy : 0 < (compGraph H).dist x sy := by
        rw [dist_eq_one_iff_adj.mpr hxsy]; omega
      have hcomm1 : (compGraph H).dist x w = (compGraph H).dist w x := SimpleGraph.dist_comm
      have hcomm2 : (compGraph H).dist sy w = (compGraph H).dist w sy := SimpleGraph.dist_comm
      omega
    have hp₁_pos : 0 < p₁.length := Walk.not_nil_iff_lt_length.mp (by
      intro hnil; apply hxt; exact (Walk.Nil.eq (hp₁_eq ▸ hnil)).symm)
    have hdegx2 : (compGraph H).degree x = 2 := hdeg2 x hx_br.1 hxt hx_br.2
    have h_next_eq : ∀ {r : compVerts H}, p₁.length < (hT.uniquePath t r).length →
        ∃ s : compVerts H, (compGraph H).Adj x s ∧ s ≠ p₁.penultimate ∧
          s ∈ (hT.uniquePath t r).support ∧
          (compGraph H).dist r x = (compGraph H).dist r s + 1 := fun {r} hlt ↦ by
      have hqx : (hT.uniquePath t r).getVert p₁.length = x :=
        (getVert_eq_of_degTwo_path hp₁ htv.degree_eq_one hdeg₁ (hT.uniquePath_isPath t r)
          le_rfl hlt.le).trans p₁.getVert_length
      have hqprev : (hT.uniquePath t r).getVert (p₁.length - 1) = p₁.penultimate :=
        getVert_eq_of_degTwo_path hp₁ htv.degree_eq_one hdeg₁ (hT.uniquePath_isPath t r)
          (by omega) (by omega)
      let s := (hT.uniquePath t r).getVert (p₁.length + 1)
      have hadj : (compGraph H).Adj x s := by
        have h := (hT.uniquePath t r).adj_getVert_succ hlt; rwa [hqx] at h
      have hs_ne : s ≠ p₁.penultimate := fun heq ↦ by
        have := (hT.uniquePath_isPath t r).getVert_injOn
          (by simp; omega) (by simp; omega) (hqprev.trans heq.symm)
        omega
      have hs_mem : s ∈ (hT.uniquePath t r).support := (hT.uniquePath t r).getVert_mem_support _
      have hx_mem : x ∈ (hT.uniquePath t r).support :=
        hqx ▸ (hT.uniquePath t r).getVert_mem_support _
      have hlen_s : (hT.uniquePath t s).length = p₁.length + 1 := by
        have hdrop := (hT.uniquePath_isPath t r).takeUntil hs_mem
        have hts : (hT.uniquePath t r).takeUntil s hs_mem = hT.uniquePath t s :=
          hT.uniquePath_eq_of_isPath hdrop
        have hlen_t : ((hT.uniquePath t r).takeUntil s hs_mem).length = p₁.length + 1 := by
          have hget : (hT.uniquePath t r).support[p₁.length + 1]'(by
              rw [Walk.length_support]; omega) = s :=
            Walk.support_getElem_eq_getVert _ _
          have hidx := List.Nodup.idxOf_getElem (hT.uniquePath_isPath t r).support_nodup
            (i := p₁.length + 1) (by rw [Walk.length_support]; omega)
          rw [hget] at hidx
          have ht_get : (hT.uniquePath t r).getVert
              ((hT.uniquePath t r).takeUntil s hs_mem).length = s := by
            calc (hT.uniquePath t r).getVert ((hT.uniquePath t r).takeUntil s hs_mem).length
                = (((hT.uniquePath t r).takeUntil s hs_mem).append
                    ((hT.uniquePath t r).dropUntil s hs_mem)).getVert
                    ((hT.uniquePath t r).takeUntil s hs_mem).length := by
                  rw [Walk.take_spec]
              _ = s := by rw [Walk.getVert_append]; simp
          have ht_le : ((hT.uniquePath t r).takeUntil s hs_mem).length ≤
              (hT.uniquePath t r).length := by
            have := congrArg Walk.length (Walk.take_spec (hT.uniquePath t r) hs_mem)
            rw [Walk.length_append] at this; omega
          have ht_lt : ((hT.uniquePath t r).takeUntil s hs_mem).length <
              (hT.uniquePath t r).support.length := by rw [Walk.length_support]; omega
          have ht_get2 : (hT.uniquePath t r).support.get
              ⟨((hT.uniquePath t r).takeUntil s hs_mem).length, ht_lt⟩ = s := by
            simpa [Walk.support_getElem_eq_getVert] using ht_get
          have hidx2 := List.Nodup.idxOf_getElem (hT.uniquePath_isPath t r).support_nodup
            (i := ((hT.uniquePath t r).takeUntil s hs_mem).length) ht_lt
          change (hT.uniquePath t r).support.idxOf ((hT.uniquePath t r).support.get
            ⟨((hT.uniquePath t r).takeUntil s hs_mem).length, ht_lt⟩) = _ at hidx2
          rw [ht_get2] at hidx2; omega
        rwa [hts] at hlen_t
      have h_tr := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_mem
      have h_trs := hT.dist_add_dist_eq_of_mem_uniquePath_support hs_mem
      have hds_tr : (compGraph H).dist t x = p₁.length := by
        rw [← hT.uniquePath_length_eq_dist, ← hp₁_eq]
      have hds_ts : (compGraph H).dist t s = p₁.length + 1 := by
        rw [← hT.uniquePath_length_eq_dist, hlen_s]
      have hcomm1 : (compGraph H).dist r x = (compGraph H).dist x r := SimpleGraph.dist_comm
      have hcomm2 : (compGraph H).dist r s = (compGraph H).dist s r := SimpleGraph.dist_comm
      refine ⟨s, hadj, hs_ne, hs_mem, by omega⟩
    obtain ⟨sw, hxw, hsw_ne, _, hdw_s⟩ := h_next_eq hlt_w
    rcases path_prefix_or_passes_end_of_degTwo_path hp₁ htv.degree_eq_one hdeg₁
        (hT.uniquePath_isPath t y) with ⟨_, hyeq⟩ | ⟨hlt_y, _, _⟩
    · exact hy_not ⟨Walk.support_takeUntil_subset_support p hx_br.1
        (hyeq ▸ p₁.getVert_mem_support _), fun hv ↦ hv_not₁ (hv ▸ hyeq ▸ p₁.getVert_mem_support _)⟩
    · obtain ⟨sy, hxy_adj, hsy_ne, _, hdy_s⟩ := h_next_eq hlt_y
      have hadj_p : (compGraph H).Adj x p₁.penultimate := by
        have hp_not_nil : ¬ p₁.Nil := by
          intro hnil; rw [Walk.length_eq_zero_iff.mpr hnil] at hp₁_pos; omega
        exact (p₁.adj_penultimate hp_not_nil).symm
      have h_eq_s : sw = sy := by
        have hsub : ({p₁.penultimate, sw, sy} : Finset (compVerts H)) ⊆
            (compGraph H).neighborFinset x := fun q hq ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rw [mem_neighborFinset]
          rcases hq with rfl | rfl | rfl <;> assumption
        by_contra hne_s
        have h3 : 3 ≤ (compGraph H).degree x := by
          rw [← card_neighborFinset_eq_degree]
          refine le_trans ?_ (Finset.card_le_card hsub)
          rw [Finset.card_insert_of_notMem (by simp [hsw_ne.symm, hsy_ne.symm]),
            Finset.card_pair hne_s]
        omega
      have hx_not_sy : x ∉ (hT.uniquePath sy y).support := fun hx_mem ↦ by
        have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_mem
        have hdx : (compGraph H).dist sy x = 1 := dist_eq_one_iff_adj.mpr hxy_adj.symm
        have hcomm : (compGraph H).dist sy y = (compGraph H).dist y sy := SimpleGraph.dist_comm
        have hcomm2 : (compGraph H).dist x y = (compGraph H).dist y x := SimpleGraph.dist_comm
        omega
      have hxy_path := hT.uniquePath_eq_of_isPath
        ((Walk.cons_isPath_iff hxy_adj (hT.uniquePath sy y)).mpr
          ⟨hT.uniquePath_isPath sy y, hx_not_sy⟩)
      have hsy_on_xy : sy ∈ (hT.uniquePath x y).support := by
        rw [← hxy_path]; exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
      have h_add := (compProj_spec hAB w hxy hα hβ hxa hyb).2 sy hsy_on_xy
      rw [hw_proj, ← h_eq_s] at h_add
      have hds : (compGraph H).dist x sw = 1 := dist_eq_one_iff_adj.mpr hxw
      have hcomm1 : (compGraph H).dist w sw = (compGraph H).dist sw w := SimpleGraph.dist_comm
      have hcomm2 : (compGraph H).dist w x = (compGraph H).dist x w := SimpleGraph.dist_comm
      omega

private lemma typeB_spine_diff_of_dist_eq_ne_midpoint {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) {x y : compVerts H} {α : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hxa : G.Adj x.1 α) (hya : G.Adj y.1 α)
    {u v γ : compVerts H}
    (hγ_ne : compProj (Or.inr hB) γ ≠ compMidpoint (Or.inr hB))
    (hdist_α : G.dist u.1 α = G.dist v.1 α)
    (hdist_ρ : G.dist u.1 (compMidpoint (Or.inr hB)).1 =
      G.dist v.1 (compMidpoint (Or.inr hB)).1)
    (hdist_γ : G.dist u.1 γ.1 = G.dist v.1 γ.1) :
    compProj (Or.inr hB) u = compProj (Or.inr hB) v := by
  let hAB : IsTypeAComp H ∨ IsTypeBComp H := Or.inr hB
  have hT := isTree_compGraph H
  set ρ := compMidpoint hAB; set zu := compProj hAB u; set zv := compProj hAB v
  set zγ := compProj hAB γ
  have hρ_sp := (compMidpoint_spec hAB hxy hα hα hxa hya).1
  have hzu_sp := (compProj_spec hAB u hxy hα hα hxa hya).1
  have hzv_sp := (compProj_spec hAB v hxy hα hα hxa hya).1
  have hzγ_sp := (compProj_spec hAB γ hxy hα hα hxa hya).1
  have hα_notH : α ∉ compVerts H := fun h ↦ compVerts_subset_compl_junctionSetM H h hα
  have huα : G.dist u.1 α = (compGraph H).dist u zu + G.dist zu.1 α :=
    dist_eq_compGraph_dist_compProj_add_dist hAB u (w := α) fun h ↦ (hα_notH h).elim
  have hvα : G.dist v.1 α = (compGraph H).dist v zv + G.dist zv.1 α :=
    dist_eq_compGraph_dist_compProj_add_dist hAB v (w := α) fun h ↦ (hα_notH h).elim
  have huρ : G.dist u.1 ρ.1 = (compGraph H).dist u zu + (compGraph H).dist zu ρ := by
    rw [dist_to_compMidpoint_eq_compGraph_dist hAB u]
    exact (compProj_spec hAB u hxy hα hα hxa hya).2 ρ hρ_sp
  have hvρ : G.dist v.1 ρ.1 = (compGraph H).dist v zv + (compGraph H).dist zv ρ := by
    rw [dist_to_compMidpoint_eq_compGraph_dist hAB v]
    exact (compProj_spec hAB v hxy hα hα hxa hya).2 ρ hρ_sp
  have hbal : (compGraph H).dist x ρ ≤ (compGraph H).dist y ρ + 1 ∧
      (compGraph H).dist y ρ ≤ (compGraph H).dist x ρ + 1 :=
    (compMidpoint_spec hAB hxy hα hα hxa hya).2
  have hρ_add := hT.dist_add_dist_eq_of_mem_uniquePath_support hρ_sp
  have h_neq_d : (compGraph H).dist u zu ≠ (compGraph H).dist v zv → False := fun hd_ne ↦ by
    have hsplit : ∀ z ∈ (hT.uniquePath x y).support,
        z ∈ (hT.uniquePath x ρ).support ∨ z ∈ (hT.uniquePath ρ y).support := fun z hz ↦ by
      rwa [← hT.uniquePath_append_of_mem_support hρ_sp, Walk.mem_support_append_iff] at hz
    have hle_diff : ∀ {a b : compVerts H}, (compGraph H).dist a (compProj hAB a) <
        (compGraph H).dist b (compProj hAB b) →
        G.dist a.1 α = G.dist b.1 α → G.dist a.1 ρ.1 = G.dist b.1 ρ.1 →
        (compGraph H).dist (compProj hAB b) ρ < (compGraph H).dist (compProj hAB a) ρ ∧
        G.dist (compProj hAB b).1 α < G.dist (compProj hAB a).1 α := fun {a b} hlt haα haρ ↦ by
      have ha_α := dist_eq_compGraph_dist_compProj_add_dist hAB a (w := α) fun h ↦ (hα_notH h).elim
      have hb_α := dist_eq_compGraph_dist_compProj_add_dist hAB b (w := α) fun h ↦ (hα_notH h).elim
      have ha_ρ : G.dist a.1 ρ.1 =
          (compGraph H).dist a (compProj hAB a) + (compGraph H).dist (compProj hAB a) ρ := by
        rw [dist_to_compMidpoint_eq_compGraph_dist hAB a]
        exact (compProj_spec hAB a hxy hα hα hxa hya).2 ρ hρ_sp
      have hb_ρ : G.dist b.1 ρ.1 =
          (compGraph H).dist b (compProj hAB b) + (compGraph H).dist (compProj hAB b) ρ := by
        rw [dist_to_compMidpoint_eq_compGraph_dist hAB b]
        exact (compProj_spec hAB b hxy hα hα hxa hya).2 ρ hρ_sp
      omega
    have hcontra_lt : ∀ {za zb : compVerts H},
        za ∈ (hT.uniquePath x y).support → zb ∈ (hT.uniquePath x y).support →
        (compGraph H).dist zb ρ < (compGraph H).dist za ρ →
        G.dist zb.1 α < G.dist za.1 α → False := fun {za zb} hza hzb h1 h2 ↦ by
      have hz_a := dist_compBorderM_to_spine_eq hB hxy hα hxa hya hza
      have hz_b := dist_compBorderM_to_spine_eq hB hxy hα hxa hya hzb
      have hsa := hT.dist_add_dist_eq_of_mem_uniquePath_support hza
      have hsb := hT.dist_add_dist_eq_of_mem_uniquePath_support hzb
      have hside : ∀ {z : compVerts H}, z ∈ (hT.uniquePath x y).support →
          (z ∈ (hT.uniquePath x ρ).support →
            (compGraph H).dist x z + (compGraph H).dist z ρ = (compGraph H).dist x ρ ∧
            (compGraph H).dist y z = (compGraph H).dist y ρ + (compGraph H).dist z ρ) ∧
          (z ∈ (hT.uniquePath ρ y).support →
            (compGraph H).dist z y + (compGraph H).dist z ρ = (compGraph H).dist y ρ ∧
            (compGraph H).dist x z = (compGraph H).dist x ρ + (compGraph H).dist z ρ) := by
        intro z hz
        have hsp_xy : (compGraph H).dist x z + (compGraph H).dist z y =
            (compGraph H).dist x y := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
        have hxy_ρ : (compGraph H).dist x ρ + (compGraph H).dist ρ y =
            (compGraph H).dist x y := hρ_add
        have hc1 : (compGraph H).dist ρ z = (compGraph H).dist z ρ := SimpleGraph.dist_comm
        have hc2 : (compGraph H).dist z y = (compGraph H).dist y z := SimpleGraph.dist_comm
        have hc3 : (compGraph H).dist ρ y = (compGraph H).dist y ρ := SimpleGraph.dist_comm
        have hc4 : (compGraph H).dist z x = (compGraph H).dist x z := SimpleGraph.dist_comm
        have hc5 : (compGraph H).dist ρ x = (compGraph H).dist x ρ := SimpleGraph.dist_comm
        refine ⟨fun hz1 ↦ ?_, fun hz2 ↦ ?_⟩
        · have h_xzρ := hT.dist_add_dist_eq_of_mem_uniquePath_support hz1
          change (compGraph H).dist x z + (compGraph H).dist z ρ = (compGraph H).dist x ρ at h_xzρ
          exact ⟨h_xzρ, by omega⟩
        · have h_ρzy := hT.dist_add_dist_eq_of_mem_uniquePath_support hz2
          change (compGraph H).dist ρ z + (compGraph H).dist z y = (compGraph H).dist ρ y at h_ρzy
          exact ⟨by omega, by omega⟩
      have hza_x : (compGraph H).dist za x = (compGraph H).dist x za := SimpleGraph.dist_comm
      have hza_y : (compGraph H).dist za y = (compGraph H).dist y za := SimpleGraph.dist_comm
      have hzb_x : (compGraph H).dist zb x = (compGraph H).dist x zb := SimpleGraph.dist_comm
      have hzb_y : (compGraph H).dist zb y = (compGraph H).dist y zb := SimpleGraph.dist_comm
      have hbal' : (compGraph H).dist x ρ ≤ (compGraph H).dist y ρ + 1 ∧
          (compGraph H).dist y ρ ≤ (compGraph H).dist x ρ + 1 := hbal
      rcases hsplit za hza with ha1 | ha2 <;> rcases hsplit zb hzb with hb1 | hb2
      · obtain ⟨ha_x, ha_y⟩ := (hside hza).1 ha1
        obtain ⟨hb_x, hb_y⟩ := (hside hzb).1 hb1
        omega
      · obtain ⟨ha_x, ha_y⟩ := (hside hza).1 ha1
        obtain ⟨hb_y, hb_x⟩ := (hside hzb).2 hb2
        omega
      · obtain ⟨ha_y, ha_x⟩ := (hside hza).2 ha2
        obtain ⟨hb_x, hb_y⟩ := (hside hzb).1 hb1
        omega
      · obtain ⟨ha_y, ha_x⟩ := (hside hza).2 ha2
        obtain ⟨hb_y, hb_x⟩ := (hside hzb).2 hb2
        omega
    rcases lt_or_gt_of_ne hd_ne with hlt | hlt
    · have ⟨h1, h2⟩ := hle_diff hlt hdist_α hdist_ρ
      exact hcontra_lt hzu_sp hzv_sp h1 h2
    · have ⟨h1, h2⟩ := hle_diff hlt hdist_α.symm hdist_ρ.symm
      exact hcontra_lt hzv_sp hzu_sp h1 h2
  by_contra hne_z
  have hd_uv : (compGraph H).dist u zu = (compGraph H).dist v zv := by
    by_contra h; exact h_neq_d h
  have hd_zρ : (compGraph H).dist zu ρ = (compGraph H).dist zv ρ := by omega
  have hzu_ne_ρ : zu ≠ ρ := fun heq ↦ hne_z <| by
    have : (compGraph H).dist zv ρ = 0 := by rw [← hd_zρ, heq, SimpleGraph.dist_self]
    exact heq.trans ((hT.connected zv ρ).dist_eq_zero_iff.mp this).symm
  have hzv_ne_ρ : zv ≠ ρ := fun heq ↦ hzu_ne_ρ <| by
    have : (compGraph H).dist zu ρ = 0 := by rw [hd_zρ, heq, SimpleGraph.dist_self]
    exact (hT.connected zu ρ).dist_eq_zero_iff.mp this
  have hzγ_proj : compProj hAB zγ = zγ :=
    compProj_eq_self_of_mem_spine hAB hxy hα hα hxa hya hzγ_sp
  have hd_G_eq : ∀ {w : compVerts H}, compProj hAB w ≠ zγ →
      G.dist w.1 γ.1 = (compGraph H).dist w (compProj hAB w) +
        G.dist (compProj hAB w).1 zγ.1 + (compGraph H).dist zγ γ := fun {w} hw_ne ↦ by
    have h1 : G.dist γ.1 w.1 = (compGraph H).dist γ zγ + G.dist zγ.1 w.1 :=
      dist_eq_compGraph_dist_compProj_add_dist hAB γ (w := w.1) fun _ heq ↦ by
        exact (hw_ne (show compProj hAB w = zγ from heq)).elim
    have h2 : G.dist zγ.1 w.1 =
        (compGraph H).dist w (compProj hAB w) + G.dist (compProj hAB w).1 zγ.1 := by
      rw [SimpleGraph.dist_comm,
        dist_eq_compGraph_dist_compProj_add_dist hAB w (w := zγ.1) fun _ heq ↦
          (hw_ne (heq.symm.trans hzγ_proj)).elim]
    have hcomm_wγ : G.dist w.1 γ.1 = G.dist γ.1 w.1 := SimpleGraph.dist_comm
    have hcomm_zγ : (compGraph H).dist γ zγ = (compGraph H).dist zγ γ := SimpleGraph.dist_comm
    omega
  by_cases hzu_γ : zu = zγ
  · have hzv_ne_γ : zv ≠ zγ := fun h ↦ hne_z (hzu_γ.trans h.symm)
    have hdv_γ := hd_G_eq hzv_ne_γ
    have hdu_γ : G.dist u.1 γ.1 ≤ (compGraph H).dist u zu + (compGraph H).dist zγ γ := by
      have htri : G.dist u.1 γ.1 ≤ (compGraph H).dist u γ := dist_le_induce_dist (hT.connected u γ)
      have htri2 : (compGraph H).dist u γ ≤
          (compGraph H).dist u zu + (compGraph H).dist zu γ := hT.connected.dist_triangle
      rw [show (compGraph H).dist zu γ = (compGraph H).dist zγ γ from
        congrArg (fun q ↦ (compGraph H).dist q γ) hzu_γ] at htri2
      exact htri.trans htri2
    have h0 : G.dist zv.1 zγ.1 = 0 := by
      change G.dist v.1 γ.1 = (compGraph H).dist v zv + G.dist zv.1 zγ.1 +
        (compGraph H).dist zγ γ at hdv_γ
      omega
    exact hzv_ne_γ (Subtype.ext ((hG zv.1 zγ.1).dist_eq_zero_iff.mp h0))
  · by_cases hzv_γ : zv = zγ
    · have hdu_γ := hd_G_eq hzu_γ
      have hdv_γ : G.dist v.1 γ.1 ≤ (compGraph H).dist v zv + (compGraph H).dist zγ γ := by
        have htri : G.dist v.1 γ.1 ≤ (compGraph H).dist v γ :=
          dist_le_induce_dist (hT.connected v γ)
        have htri2 : (compGraph H).dist v γ ≤
            (compGraph H).dist v zv + (compGraph H).dist zv γ := hT.connected.dist_triangle
        rw [show (compGraph H).dist zv γ = (compGraph H).dist zγ γ from
          congrArg (fun q ↦ (compGraph H).dist q γ) hzv_γ] at htri2
        exact htri.trans htri2
      have h0 : G.dist zu.1 zγ.1 = 0 := by
        change G.dist u.1 γ.1 = (compGraph H).dist u zu + G.dist zu.1 zγ.1 +
          (compGraph H).dist zγ γ at hdu_γ
        omega
      exact hzu_γ (Subtype.ext ((hG zu.1 zγ.1).dist_eq_zero_iff.mp h0))
    · have hdu_γ := hd_G_eq hzu_γ; have hdv_γ := hd_G_eq hzv_γ
      have hd_Gzγ : G.dist zγ.1 zu.1 = G.dist zγ.1 zv.1 := by
        change G.dist u.1 γ.1 = (compGraph H).dist u zu + G.dist zu.1 zγ.1 +
          (compGraph H).dist zγ γ at hdu_γ
        change G.dist v.1 γ.1 = (compGraph H).dist v zv + G.dist zv.1 zγ.1 +
          (compGraph H).dist zγ γ at hdv_γ
        have hc1 : G.dist zγ.1 zu.1 = G.dist zu.1 zγ.1 := SimpleGraph.dist_comm
        have hc2 : G.dist zγ.1 zv.1 = G.dist zv.1 zγ.1 := SimpleGraph.dist_comm
        omega
      have hd_Gα : G.dist α zu.1 = G.dist α zv.1 := by
        have hc1 : G.dist α zu.1 = G.dist zu.1 α := SimpleGraph.dist_comm
        have hc2 : G.dist α zv.1 = G.dist zv.1 α := SimpleGraph.dist_comm
        omega
      have hd_Gρ : G.dist ρ.1 zu.1 = G.dist ρ.1 zv.1 := by
        rw [SimpleGraph.dist_comm, dist_to_compMidpoint_eq_compGraph_dist hAB zu,
          SimpleGraph.dist_comm (u := ρ.1) (v := zv.1),
          dist_to_compMidpoint_eq_compGraph_dist hAB zv]
        exact hd_zρ
      let _ : DecidableEq V := Classical.decEq V
      let p := hT.uniquePath x y
      have hp_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hxy)
      let m := p.length + 2
      have hm3 : 3 ≤ m := by omega
      let cycV : Fin m → V := fun i ↦ if i.1 ≤ p.length then (p.getVert i.1).1 else α
      have hp_getVert_dist : ∀ (k : ℕ), k ≤ p.length →
          (compGraph H).dist x (p.getVert k) = k ∧
            (compGraph H).dist (p.getVert k) y = p.length - k := fun k hk ↦ by
        have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support k)
        change (compGraph H).dist x (p.getVert k) + (compGraph H).dist (p.getVert k) y =
          (compGraph H).dist x y at hadd
        have hlen_p : (compGraph H).dist x y = p.length := (hT.uniquePath_length_eq_dist x y).symm
        let q₁ : (compGraph H).Walk x (p.getVert k) :=
          (p.take k).copy (by simp) (by simp)
        let q₂ : (compGraph H).Walk (p.getVert k) y :=
          (p.drop k).copy (by simp) (by simp)
        have h1 : (compGraph H).dist x (p.getVert k) ≤ k :=
          ((compGraph H).dist_le q₁).trans_eq (by simp [q₁, Nat.min_eq_left hk])
        have h2 : (compGraph H).dist (p.getVert k) y ≤ p.length - k :=
          ((compGraph H).dist_le q₂).trans_eq (by simp [q₂])
        omega
      have hpair_eq := eq_pair_compBoundaryPairs hB.1 (p₁ := (x.1, α)) (p₂ := (y.1, α))
        (mem_compBoundaryPairs_iff.mpr ⟨x.2, hα, hxa⟩)
        (mem_compBoundaryPairs_iff.mpr ⟨y.2, hα, hya⟩)
        (fun h ↦ hxy (Subtype.ext (congrArg Prod.fst h)))
      have hcyc_dist : ∀ i j : Fin m, i ≤ j →
          G.dist (cycV i) (cycV j) = min (j.1 - i.1) (m - j.1 + i.1) := by
        intro i j hij
        by_cases hj : j.1 ≤ p.length
        · have hi : i.1 ≤ p.length := le_trans (Fin.le_def.mp hij) hj
          have hvi : cycV i = (p.getVert i.1).1 := by simp [cycV, hi]
          have hvj : cycV j = (p.getVert j.1).1 := by simp [cycV, hj]
          rw [hvi, hvj]
          obtain ⟨hix, hiy⟩ := hp_getVert_dist i.1 hi
          obtain ⟨hjx, hjy⟩ := hp_getVert_dist j.1 hj
          have h_ij_dist : (compGraph H).dist (p.getVert i.1) (p.getVert j.1) = j.1 - i.1 := by
            have htri :=
              hT.connected.dist_triangle (u := x) (v := p.getVert i.1) (w := p.getVert j.1)
            let q : (compGraph H).Walk (p.getVert i.1) (p.getVert j.1) :=
              ((p.drop i.1).take (j.1 - i.1)).copy (by simp) (by
                simp [Nat.add_sub_of_le (Fin.le_def.mp hij)])
            have hle_q : (compGraph H).dist (p.getVert i.1) (p.getVert j.1) ≤ j.1 - i.1 :=
              ((compGraph H).dist_le q).trans_eq (by
                simp [q, Walk.take_length, Walk.drop_length]; omega)
            omega
          have hub1 : G.dist (p.getVert i.1).1 (p.getVert j.1).1 ≤ j.1 - i.1 :=
            (dist_le_induce_dist (hT.connected _ _)).trans_eq h_ij_dist
          have hub2 : G.dist (p.getVert i.1).1 (p.getVert j.1).1 ≤ m - j.1 + i.1 := by
            have hdi := dist_compBorderM_to_spine_eq hB hxy hα hxa hya (p.getVert_mem_support i.1)
            have hdj := dist_compBorderM_to_spine_eq hB hxy hα hxa hya (p.getVert_mem_support j.1)
            have htri := hG.dist_triangle (u := (p.getVert i.1).1) (v := α) (w := (p.getVert j.1).1)
            have hc1 : (compGraph H).dist (p.getVert i.1) x =
                (compGraph H).dist x (p.getVert i.1) := SimpleGraph.dist_comm
            have hc2 : (compGraph H).dist (p.getVert j.1) x =
                (compGraph H).dist x (p.getVert j.1) := SimpleGraph.dist_comm
            have hca : G.dist α (p.getVert j.1).1 = G.dist (p.getVert j.1).1 α :=
              SimpleGraph.dist_comm
            omega
          refine le_antisymm (le_min hub1 hub2) ?_
          obtain ⟨w, hw⟩ := (hG (p.getVert i.1).1 (p.getVert j.1).1).exists_walk_length_eq_dist
          by_cases hout : ∃ q ∈ w.support, q ∉ compVerts H
          · obtain ⟨q₁, q₂, α₁, hα₁H, β₁, hβ₁H, hq₁, hq₂, hbound⟩ :=
              walk_exit_entry_in_S (S := compVerts H) w hout
            have hsp_mem : ∀ q : compVerts H, ∀ α' ∉ compVerts H, G.Adj q.1 α' →
                q = x ∨ q = y := fun q α' hα' hqα ↦ by
              have hmem : (q.1, α') ∈ ({(x.1, α), (y.1, α)} : Finset (V × V)) := hpair_eq ▸
                mem_compBoundaryPairs_iff.mpr
                  ⟨q.2, mem_junctionSetM_of_adj_compVerts q.2 hα' hqα, hqα⟩
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact Or.inl (Subtype.ext (congrArg Prod.fst h1))
              · exact Or.inr (Subtype.ext (congrArg Prod.fst (Finset.mem_singleton.mp h2)))
            have hq₁_or := hsp_mem q₁ α₁ hα₁H hq₁
            have hq₂_or := hsp_mem q₂ β₁ hβ₁H hq₂
            have hci : (compGraph H).dist (p.getVert i.1) x = i.1 :=
              SimpleGraph.dist_comm.trans hix
            have hciy : (compGraph H).dist (p.getVert i.1) y = p.length - i.1 := hiy
            have hcjx : (compGraph H).dist x (p.getVert j.1) = j.1 := hjx
            have hcjy : (compGraph H).dist y (p.getVert j.1) = p.length - j.1 :=
              SimpleGraph.dist_comm.trans hjy
            change (compGraph H).dist (p.getVert i.1) q₁ + 1 + G.dist α₁ β₁ + 1 +
              (compGraph H).dist q₂ (p.getVert j.1) ≤ w.length at hbound
            have hij_le : i.1 ≤ j.1 := Fin.le_def.mp hij
            rcases hq₁_or with rfl | rfl <;> rcases hq₂_or with rfl | rfl <;> omega
          · push Not at hout
            let q : (compGraph H).Walk (p.getVert i.1) (p.getVert j.1) :=
              (w.induce (compVerts H) hout).copy rfl rfl
            have hle_q : j.1 - i.1 ≤ w.length := by
              have hq : q.length = (w.induce (compVerts H) hout).length := Walk.length_copy _ _ _
              have hmap := congrArg Walk.length (w.map_induce hout)
              rw [Walk.length_map] at hmap
              calc
                j.1 - i.1 = (compGraph H).dist (p.getVert i.1) (p.getVert j.1) := h_ij_dist.symm
                _ ≤ q.length := (compGraph H).dist_le q
                _ = w.length := hq.trans hmap
            rw [hw] at hle_q
            exact le_trans (min_le_left _ _) hle_q
        · have hj_eq : j.1 = p.length + 1 := by have := j.isLt; omega
          have hvj : cycV j = α := by simp [cycV, hj]
          rw [hvj]
          by_cases hi : i.1 ≤ p.length
          · have hvi : cycV i = (p.getVert i.1).1 := by simp [cycV, hi]
            rw [hvi]
            have hdi := dist_compBorderM_to_spine_eq hB hxy hα hxa hya (p.getVert_mem_support i.1)
            obtain ⟨hix, hiy⟩ := hp_getVert_dist i.1 hi
            have hc1 : (compGraph H).dist (p.getVert i.1) x =
                (compGraph H).dist x (p.getVert i.1) := SimpleGraph.dist_comm
            omega
          · have hi_eq : i.1 = p.length + 1 := by have := i.isLt; omega
            have hvi : cycV i = α := by simp [cycV, hi]
            rw [hvi, SimpleGraph.dist_self]
            omega
      have hmem_sp : ∀ z : compVerts H, z ∈ p.support → z.1 ∈ Set.range cycV := fun z hz ↦ by
        obtain ⟨k, hk1, hk2⟩ := Walk.mem_support_iff_exists_getVert.mp hz
        refine ⟨⟨k, by omega⟩, ?_⟩
        simp [cycV, hk2, hk1]
      have hα_range : α ∈ Set.range cycV :=
        ⟨⟨p.length + 1, by omega⟩, by simp [cycV]⟩
      let S_cyc : Finset V := {α, ρ.1, zγ.1}
      have hS_sub : (S_cyc : Set V) ⊆ Set.range cycV := fun w hw ↦ by
        simp only [S_cyc, Finset.coe_insert, Finset.coe_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl | rfl
        · exact hα_range
        · exact hmem_sp ρ hρ_sp
        · exact hmem_sp zγ hzγ_sp
      have hS_card : 3 ≤ S_cyc.card := by
        have h12 : α ≠ ρ.1 := fun h ↦ hα_notH (h ▸ ρ.2)
        have h13 : α ≠ zγ.1 := fun h ↦ hα_notH (h ▸ zγ.2)
        have h23 : ρ.1 ≠ zγ.1 := fun h ↦ hγ_ne (Subtype.ext h.symm)
        simp only [S_cyc]
        rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
      obtain ⟨s, hsS, hs_ne⟩ := resolves_range_of_cycle_dist_finset hm3 hcyc_dist hS_sub hS_card
        zu.1 (hmem_sp zu hzu_sp) zv.1 (hmem_sp zv hzv_sp) (fun h ↦ hne_z (Subtype.ext h))
      simp only [S_cyc, Finset.mem_insert, Finset.mem_singleton] at hsS
      rcases hsS with rfl | rfl | rfl
      · exact hs_ne hd_Gα
      · exact hs_ne hd_Gρ
      · exact hs_ne hd_Gzγ

/-- On any Type B component `H`, two vertices `u, v : compVerts H` with identical distances in `G`
to all vertices of `resolvingSetS hG hc` have the same spine projection
`compProj (Or.inr hB) u = compProj (Or.inr hB) v`. -/
theorem compProj_eq_of_isTypeBComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) {u v : compVerts H}
    (hdist : ∀ s ∈ resolvingSetS hG hc, G.dist u.1 s = G.dist v.1 s) :
    compProj (Or.inr hB) u = compProj (Or.inr hB) v := by
  classical
  let hAB : IsTypeAComp H ∨ IsTypeBComp H := Or.inr hB
  have hT := isTree_compGraph H
  rcases id hB with ⟨_, x₀, hx₀, y₀, hy₀, α, hα, hxy₀, hxa₀, hya₀⟩
  let x : compVerts H := ⟨x₀, hx₀⟩; let y : compVerts H := ⟨y₀, hy₀⟩
  have hxy : x ≠ y := fun h ↦ hxy₀ (congrArg Subtype.val h)
  have hdist_α := hdist α (junctionSetM_subset_resolvingSetS hG hc hα)
  have hdist_ρ := hdist (compMidpoint hAB).1 (midpointSetP_subset_resolvingSetS hG hc
    ((mem_midpointSetP_iff hG hc).mpr ⟨H, hAB, rfl⟩))
  by_cases hP : IsPathGraph (compGraph H)
  · obtain ⟨t, htS, htH, ht_ne, -, -⟩ :=
      exists_mem_compBasisSH_compProj_ne_midpoint_of_isPathGraph hB hP hxy hα hxa₀ hya₀
    exact typeB_spine_diff_of_dist_eq_ne_midpoint hB hxy hα hxa₀ hya₀ ht_ne hdist_α hdist_ρ
      (hdist t (compBasisSH_subset_resolvingSetS H htS))
  · by_cases hB1 : IsTypeB1Star H
    · obtain ⟨t, htS, htH, ht_ne, -, -⟩ :=
        exists_mem_compBasisSH_compProj_ne_midpoint_of_isTypeB1Star hB1 hxy hα hxa₀ hya₀
      exact typeB_spine_diff_of_dist_eq_ne_midpoint hB hxy hα hxa₀ hya₀ ht_ne hdist_α hdist_ρ
        (hdist t (compBasisSH_subset_resolvingSetS H htS))
    · have hgen := isMetricGenerator_compBasisSH_of_isTypeBComp_of_not_isTypeB1Star hB hP hB1
      by_contra hne_z
      have hduv : u ≠ v := fun h ↦ hne_z (congrArg (compProj hAB) h)
      obtain ⟨γ, hγ_in, hγ_ne_H⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hgen hduv
      have hγ_S : γ.1 ∈ compBasisSH H := hγ_in
      have hγ_G := hdist γ.1 (compBasisSH_subset_resolvingSetS H hγ_S)
      by_cases hγρ : compProj hAB γ = compMidpoint hAB
      · have h1 := typeB_dist_eq_of_compProj_eq_midpoint hB hxy hα hxa₀ hya₀ hγρ (u := u)
        have h2 := typeB_dist_eq_of_compProj_eq_midpoint hB hxy hα hxa₀ hya₀ hγρ (u := v)
        rw [SimpleGraph.dist_comm (u := u) (v := γ)] at h1
        rw [SimpleGraph.dist_comm (u := v) (v := γ)] at h2
        exact hγ_ne_H (by rw [← h1, ← h2, hγ_G])
      · exact hne_z (typeB_spine_diff_of_dist_eq_ne_midpoint hB hxy hα hxa₀ hya₀
          hγρ hdist_α hdist_ρ hγ_G)

/-- `resolvingSetS hG hc` resolves every pair of vertices inside a Type B component `H`. -/
theorem eq_of_isTypeBComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) {u v : compVerts H}
    (hdist : ∀ s ∈ resolvingSetS hG hc, G.dist u.1 s = G.dist v.1 s) :
    u = v := by
  classical
  let hAB : IsTypeAComp H ∨ IsTypeBComp H := Or.inr hB
  have hT := isTree_compGraph H
  have hproj_eq : compProj hAB u = compProj hAB v := compProj_eq_of_isTypeBComp hB hdist
  set z := compProj hAB u
  rcases id hB with ⟨_, x₀, hx₀, y₀, hy₀, α, hα, hxy₀, hxa₀, hya₀⟩
  let x : compVerts H := ⟨x₀, hx₀⟩; let y : compVerts H := ⟨y₀, hy₀⟩
  have hxy : x ≠ y := fun h ↦ hxy₀ (congrArg Subtype.val h)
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
  have h_dist_H_of_mem : ∀ γ : compVerts H, γ.1 ∈ compBasisSH H →
      (compGraph H).dist u γ = (compGraph H).dist v γ := fun γ hγS ↦ by
    have hγ_G := hdist γ.1 (compBasisSH_subset_resolvingSetS H hγS)
    by_cases hγz : compProj hAB γ = z
    · rwa [← dist_eq_compGraph_dist_of_compProj_eq hAB hγz.symm,
        ← dist_eq_compGraph_dist_of_compProj_eq hAB (hproj_eq.symm.trans hγz.symm)]
    · have h1 := compGraph_dist_split_of_compProj_ne hAB hxy hα hα hxa₀ hya₀
        (u := u) (γ := γ) (fun h ↦ hγz h.symm)
      have h2 := compGraph_dist_split_of_compProj_ne hAB hxy hα hα hxa₀ hya₀
        (u := v) (γ := γ) (fun h ↦ hγz (hproj_eq.trans h).symm)
      have hc1 : (compGraph H).dist u z = (compGraph H).dist z u := SimpleGraph.dist_comm
      have hc2 : (compGraph H).dist v z = (compGraph H).dist z v := SimpleGraph.dist_comm
      change (compGraph H).dist u γ =
        (compGraph H).dist u z + (compGraph H).dist z (compProj hAB γ) +
          (compGraph H).dist (compProj hAB γ) γ at h1
      change (compGraph H).dist v γ =
        (compGraph H).dist v (compProj hAB v) +
          (compGraph H).dist (compProj hAB v) (compProj hAB γ) +
          (compGraph H).dist (compProj hAB γ) γ at h2
      rw [← hproj_eq] at h2
      omega
  by_cases hP : IsPathGraph (compGraph H)
  · have hgen := isMetricGenerator_compBasisSH_of_isTypeBComp_of_isPathGraph hB hP
    by_contra huv
    obtain ⟨γ, hγ_mem, hγ_ne⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hgen huv
    rw [SimpleGraph.dist_comm (u := γ), SimpleGraph.dist_comm (u := γ)] at hγ_ne
    exact hγ_ne (h_dist_H_of_mem γ hγ_mem)
  · by_cases hB1 : IsTypeB1Star H
    · obtain ⟨_, _, x₁, hx₁_att, y₁, hy₁_att, hx₁y₁, tx, vx, ty, vy, htx, hty, htxy,
        hx_sp, hx_ne, hy_sp, hy_ne, -, -⟩ := (isTypeB1Star_def H).mp hB1
      have hdisj :=
        disjoint_terminalBranch hT.connected htx hty (fun h ↦ htxy (congrArg Prod.fst h))
      obtain ⟨α₁, hα₁, hx₁a⟩ := mem_compAttachSet_iff.mp hx₁_att
      obtain ⟨β₁, hβ₁, hy₁b⟩ := mem_compAttachSet_iff.mp hy₁_att
      have hatt_pair : compAttachSet H = {x₁, y₁} :=
        compAttachSet_eq_pair hAB hx₁y₁ hα₁ hβ₁ hx₁a hy₁b
      by_cases hz_att : z ∈ compAttachSet H
      · have hz_eq : z = x₁ ∨ z = y₁ := by simpa [hatt_pair] using hz_att
        rcases hz_eq with hzx | hzy
        · have hu_mem := mem_uniquePath_terminal_of_compProj_eq hAB hx₁y₁ hα₁ hβ₁ hx₁a hy₁b
            htx ⟨hx_sp, hx_ne⟩ (Set.disjoint_right.mp hdisj ⟨hy_sp, hy_ne⟩) hzx
          have hv_mem := mem_uniquePath_terminal_of_compProj_eq hAB hx₁y₁ hα₁ hβ₁ hx₁a hy₁b
            htx ⟨hx_sp, hx_ne⟩ (Set.disjoint_right.mp hdisj ⟨hy_sp, hy_ne⟩)
            (hproj_eq.symm.trans hzx)
          rw [← hT.uniquePath_reverse x₁ tx, Walk.support_reverse, List.mem_reverse]
            at hu_mem hv_mem
          have hSplit : ∀ {a b : compVerts H}, a ∈ (hT.uniquePath x₁ tx).support →
              b ∈ (hT.uniquePath x₁ tx).support →
              (compGraph H).dist x₁ a = (compGraph H).dist x₁ b → a = b := fun {a b} ha hb hd ↦ by
            have hs : b ∈ (hT.uniquePath x₁ a).support ∨ b ∈ (hT.uniquePath a tx).support := by
              rwa [← hT.uniquePath_append_of_mem_support ha, Walk.mem_support_append_iff] at hb
            rcases hs with hs1 | hs2
            · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hs1
              exact ((hT.connected b a).dist_eq_zero_iff.mp (by omega)).symm
            · have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha
              have := hT.dist_add_dist_eq_of_mem_uniquePath_support hb
              have := hT.dist_add_dist_eq_of_mem_uniquePath_support hs2
              exact (hT.connected a b).dist_eq_zero_iff.mp (by omega)
          exact hSplit hu_mem hv_mem (hzx ▸ hd_zu)
        · have hu_mem := mem_uniquePath_terminal_of_compProj_eq hAB hx₁y₁.symm hβ₁ hα₁ hy₁b hx₁a
            hty ⟨hy_sp, hy_ne⟩ (Set.disjoint_left.mp hdisj ⟨hx_sp, hx_ne⟩) hzy
          have hv_mem := mem_uniquePath_terminal_of_compProj_eq hAB hx₁y₁.symm hβ₁ hα₁ hy₁b hx₁a
            hty ⟨hy_sp, hy_ne⟩ (Set.disjoint_left.mp hdisj ⟨hx_sp, hx_ne⟩)
            (hproj_eq.symm.trans hzy)
          rw [← hT.uniquePath_reverse y₁ ty, Walk.support_reverse, List.mem_reverse]
            at hu_mem hv_mem
          have hSplit : ∀ {a b : compVerts H}, a ∈ (hT.uniquePath y₁ ty).support →
              b ∈ (hT.uniquePath y₁ ty).support →
              (compGraph H).dist y₁ a = (compGraph H).dist y₁ b → a = b := fun {a b} ha hb hd ↦ by
            have hs : b ∈ (hT.uniquePath y₁ a).support ∨ b ∈ (hT.uniquePath a ty).support := by
              rwa [← hT.uniquePath_append_of_mem_support ha, Walk.mem_support_append_iff] at hb
            rcases hs with hs1 | hs2
            · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hs1
              exact ((hT.connected b a).dist_eq_zero_iff.mp (by omega)).symm
            · have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha
              have := hT.dist_add_dist_eq_of_mem_uniquePath_support hb
              have := hT.dist_add_dist_eq_of_mem_uniquePath_support hs2
              exact (hT.connected a b).dist_eq_zero_iff.mp (by omega)
          exact hSplit hu_mem hv_mem (hzy ▸ hd_zu)
      · obtain ⟨t_drop, htd_att, hgen⟩ := exists_dropped_terminal_of_isTypeB1Star hB1
        by_contra huv
        obtain ⟨γ, hγ_mem, hγ_ne⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hgen huv
        rcases Set.mem_insert_iff.mp hγ_mem with rfl | hγ_SH
        · have hγz : compProj hAB γ ≠ z := fun h ↦ hz_att (h ▸ htd_att)
          have h1 := compGraph_dist_split_of_compProj_ne hAB hxy hα hα hxa₀ hya₀
            (u := u) (γ := γ) (fun h ↦ hγz h.symm)
          have h2 := compGraph_dist_split_of_compProj_ne hAB hxy hα hα hxa₀ hya₀
            (u := v) (γ := γ) (fun h ↦ hγz (hproj_eq.trans h).symm)
          change (compGraph H).dist u γ =
            (compGraph H).dist u z + (compGraph H).dist z (compProj hAB γ) +
              (compGraph H).dist (compProj hAB γ) γ at h1
          change (compGraph H).dist v γ =
            (compGraph H).dist v (compProj hAB v) +
              (compGraph H).dist (compProj hAB v) (compProj hAB γ) +
              (compGraph H).dist (compProj hAB γ) γ at h2
          rw [← hproj_eq] at h2
          have hc0 : (compGraph H).dist γ u = (compGraph H).dist u γ := SimpleGraph.dist_comm
          have hc0' : (compGraph H).dist γ v = (compGraph H).dist v γ := SimpleGraph.dist_comm
          have hc1 : (compGraph H).dist u z = (compGraph H).dist z u := SimpleGraph.dist_comm
          have hc2 : (compGraph H).dist v z = (compGraph H).dist z v := SimpleGraph.dist_comm
          omega
        · rw [SimpleGraph.dist_comm (u := γ), SimpleGraph.dist_comm (u := γ)] at hγ_ne
          exact hγ_ne (h_dist_H_of_mem γ hγ_SH)
    · have hgen := isMetricGenerator_compBasisSH_of_isTypeBComp_of_not_isTypeB1Star hB hP hB1
      by_contra huv
      obtain ⟨γ, hγ_mem, hγ_ne⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hgen huv
      rw [SimpleGraph.dist_comm (u := γ), SimpleGraph.dist_comm (u := γ)] at hγ_ne
      exact hγ_ne (h_dist_H_of_mem γ hγ_mem)

end TypeBResolution

/-! ### 3. Type C Resolution (``) and Global Resolving Set (``) -/

section TypeCAndGlobal

variable {V : Type*} [Fintype V]

/-- `resolvingSetS hG hc` resolves every pair of vertices inside a Type C component `H`. -/
theorem eq_of_isTypeCComp {G : SimpleGraph V} [DecidableRel G.Adj]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hC : IsTypeCComp H) {u v : compVerts H}
    (hdist : ∀ s ∈ resolvingSetS hG hc, G.dist u.1 s = G.dist v.1 s) :
    u = v := by
  classical
  have hT := isTree_compGraph H
  obtain ⟨m, hmB⟩ := Finset.card_pos.mp (one_le_card_compBorderM H)
  obtain ⟨hmM, x₀, hx₀H, hx₀m⟩ := mem_compBorderM_iff.mp hmB
  have hx₀_eq : (⟨x₀, hx₀H⟩ : compVerts H) = typeCAttach hC :=
    eq_typeCAttach_of_mem_compAttachSet hC (mem_compAttachSet_iff.mpr ⟨m, hmM, hx₀m⟩)
  have hxm : G.Adj (typeCAttach hC).1 m := congrArg Subtype.val hx₀_eq ▸ hx₀m
  have hm_notH : m ∉ compVerts H := fun h ↦ compVerts_subset_compl_junctionSetM H h hmM
  have hdm : ∀ w : compVerts H,
      G.dist w.1 m = (compGraph H).dist w (typeCAttach hC) + 1 := fun w ↦ by
    rw [dist_eq_compGraph_dist_add_dist_of_isTypeCComp hC w hm_notH,
      dist_eq_one_iff_adj.mpr hxm]
  have hdm_uv := hdist m (junctionSetM_subset_resolvingSetS hG hc hmM)
  rw [hdm u, hdm v] at hdm_uv
  have hduv_x : (compGraph H).dist (typeCAttach hC) u = (compGraph H).dist (typeCAttach hC) v := by
    have hc1 : (compGraph H).dist u (typeCAttach hC) = (compGraph H).dist (typeCAttach hC) u :=
      SimpleGraph.dist_comm
    have hc2 : (compGraph H).dist v (typeCAttach hC) = (compGraph H).dist (typeCAttach hC) v :=
      SimpleGraph.dist_comm
    omega
  by_cases hP : IsPathGraph (compGraph H)
  · by_cases hEnd : IsTypeCEndpointPath H
    · by_cases hrep : H = typeCEndpointRep (compBorderM H) ⟨H, hEnd, rfl⟩
      · have h_on_path : ∀ a : compVerts H,
            a ∈ (hT.uniquePath (typeCAttach hC) (farEndpoint hEnd)).support := fun a ↦ by
          rcases farEndpoint_spec hEnd with ⟨hx0, hfe⟩ | ⟨hx1, hne, hfe1⟩
          · rw [hfe, IsTree.uniquePath_self, Walk.support_nil, List.mem_singleton]
            by_contra ha
            let p := hT.uniquePath (typeCAttach hC) a
            have hpos : 0 < ((compGraph H).neighborFinset (typeCAttach hC)).card :=
              Finset.card_pos.mpr ⟨p.snd, (mem_neighborFinset _ _ _).mpr
                (p.adj_snd (Walk.not_nil_of_ne (Ne.symm ha)))⟩
            rw [card_neighborFinset_eq_degree, hx0] at hpos; omega
          · rw [← hT.uniquePath_reverse (farEndpoint hEnd) (typeCAttach hC),
              Walk.support_reverse, List.mem_reverse]
            let p := hT.uniquePath (farEndpoint hEnd) (typeCAttach hC)
            have hp : p.IsPath := hT.uniquePath_isPath _ _
            have hdeg2 : ∀ z ∈ p.support, z ≠ farEndpoint hEnd → z ≠ typeCAttach hC →
                (compGraph H).degree z = 2 :=
              fun z hz hzf hzx ↦ degree_two_of_internal_on_pathGraph hP hp hz hzf hzx
            rcases path_prefix_or_passes_end_of_degTwo_path hp hfe1 hdeg2
                (hT.uniquePath_isPath (farEndpoint hEnd) a) with ⟨_, haeq⟩ | ⟨hlt, _, _⟩
            · exact haeq ▸ p.getVert_mem_support _
            · exfalso
              have hpx : (hT.uniquePath (farEndpoint hEnd) a).getVert p.length =
                  typeCAttach hC :=
                (getVert_eq_of_degTwo_path hp hfe1 hdeg2
                  (hT.uniquePath_isPath (farEndpoint hEnd) a) le_rfl hlt.le).trans p.getVert_length
              have hprev : (hT.uniquePath (farEndpoint hEnd) a).getVert (p.length - 1) =
                  p.penultimate :=
                getVert_eq_of_degTwo_path hp hfe1 hdeg2
                  (hT.uniquePath_isPath (farEndpoint hEnd) a) (by omega) (by omega)
              have hadj1 : (compGraph H).Adj (typeCAttach hC) p.penultimate :=
                (p.adj_penultimate (Walk.not_nil_of_ne hne)).symm
              have hadj2 : (compGraph H).Adj (typeCAttach hC)
                  ((hT.uniquePath (farEndpoint hEnd) a).getVert (p.length + 1)) := by
                have h := (hT.uniquePath (farEndpoint hEnd) a).adj_getVert_succ hlt
                rwa [hpx] at h
              obtain ⟨_, _, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hx1
              have heq_nb := (huniq _ hadj1).trans (huniq _ hadj2).symm
              have hp_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
              have := (hT.uniquePath_isPath (farEndpoint hEnd) a).getVert_injOn
                (by simp; omega) (by simp; omega) (hprev.trans heq_nb)
              omega
        have hu_mem := h_on_path u; have hv_mem := h_on_path v
        have hs : v ∈ (hT.uniquePath (typeCAttach hC) u).support ∨
            v ∈ (hT.uniquePath u (farEndpoint hEnd)).support := by
          rwa [← hT.uniquePath_append_of_mem_support hu_mem, Walk.mem_support_append_iff] at hv_mem
        rcases hs with hs1 | hs2
        · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hs1
          exact ((hT.connected v u).dist_eq_zero_iff.mp (by omega)).symm
        · have := hT.dist_add_dist_eq_of_mem_uniquePath_support hu_mem
          have := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_mem
          have := hT.dist_add_dist_eq_of_mem_uniquePath_support hs2
          exact (hT.connected u v).dist_eq_zero_iff.mp (by omega)
      · have hgen := isMetricGenerator_compBasisSH_of_isTypeCEndpointPath_ne_rep hEnd hrep
        by_contra huv
        obtain ⟨γ, hγ_mem, hγ_ne⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hgen huv
        have hγ_S : γ.1 ∈ compBasisSH H := hγ_mem
        have hγ_G := hdist γ.1 (compBasisSH_subset_resolvingSetS H hγ_S)
        rw [dist_eq_compGraph_dist_of_isTypeCComp hC,
          dist_eq_compGraph_dist_of_isTypeCComp hC,
          SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := v)] at hγ_G
        exact hγ_ne hγ_G
    · obtain ⟨-, hgen, -, -⟩ := interior_path_props_of_isTypeCComp hC hP hEnd
      by_contra huv
      obtain ⟨γ, hγ_mem, hγ_ne⟩ := (hT.connected.isMetricGenerator_iff_dist _).mp hgen huv
      have hγ_S : γ.1 ∈ compBasisSH H := hγ_mem
      have hγ_G := hdist γ.1 (compBasisSH_subset_resolvingSetS H hγ_S)
      rw [dist_eq_compGraph_dist_of_isTypeCComp hC,
        dist_eq_compGraph_dist_of_isTypeCComp hC,
        SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := v)] at hγ_G
      exact hγ_ne hγ_G
  · have hatt_eq : compAttachSet H = {typeCAttach hC} :=
      compAttachSet_eq_singleton_of_isTypeCComp hC
    have hatt_split : ∀ w : compVerts H, ∀ q ∈ compAttachSet H,
        (compGraph H).dist w q =
          (compGraph H).dist w (typeCAttach hC) + (compGraph H).dist (typeCAttach hC) q := by
      intro w q hq; rw [hatt_eq] at hq
      rw [Set.mem_singleton_iff.mp hq, SimpleGraph.dist_self, add_zero]
    refine eq_of_cleanTerminalBasis_and_root_dist_eq (Or.inl hP) hduv_x
      (hatt_split u) (hatt_split v) fun γ hγB _ ↦ ?_
    have hSH := compBasisSH_of_isTypeCComp_of_not_isPathGraph hC hP
    have hγ_G := hdist γ.1 (compBasisSH_subset_resolvingSetS H (hSH ▸ hγB))
    rwa [dist_eq_compGraph_dist_of_isTypeCComp hC,
      dist_eq_compGraph_dist_of_isTypeCComp hC] at hγ_G

/-- The constructed set `resolvingSetS hG hc` is a metric generator (resolving set) of `G`. -/
theorem isMetricGenerator_resolvingSetS {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    G.IsMetricGenerator (resolvingSetS hG hc : Set V) := by
  rw [hG.isMetricGenerator_iff_dist]
  intro u v huv
  by_contra hnot; push Not at hnot
  have hnot' : ∀ s ∈ resolvingSetS hG hc, G.dist u s = G.dist v s := fun s hs ↦ by
    rw [SimpleGraph.dist_comm (u := u), SimpleGraph.dist_comm (u := v)]
    exact hnot s hs
  obtain ⟨H, huH, hvH⟩ := exists_same_comp_of_forall_mem_resolvingSetS_dist_eq hG hc huv hnot'
  have hsub_eq : (⟨u, huH⟩ : compVerts H) = ⟨v, hvH⟩ := by
    rcases trichotomy_compType H with hA | hB | hC
    · exact eq_of_isTypeAComp hA hnot'
    · exact eq_of_isTypeBComp hB hnot'
    · exact eq_of_isTypeCComp hC hnot'
  exact huv (congrArg Subtype.val hsub_eq)

end TypeCAndGlobal

end Papers.arxiv_2111_07845

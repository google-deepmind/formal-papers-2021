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
public import Papers.arxiv_2111_07845.FeedbackComponents

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Midpoint Geodesic Confinement, Spine Projections, and Cardinality Bounds on `P` and `M`

Formalizes shortest-path confinement to `H` for midpoints `ρ_H`, the spine projection `z_u`
(`compProj`), and the cardinality bounds `|P| ≤ c(G) + |M| - 1` and `|M| ≤ 2c(G) - 2` from
Sections 3.1 and 3.3 of Bousquet, Deschamps, Parreau, and Pelayo (`arXiv:2111.07845v2`,
`main.tex`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_07845.shortest_walk_to_compMidpoint_subset_compVerts`,
  `Papers.arxiv_2111_07845.dist_to_compMidpoint_eq_compGraph_dist`,
  `Papers.arxiv_2111_07845.exists_shortest_walk_from_compBorderM_to_compMidpoint`
* `Papers.arxiv_2111_07845.compProj`, `Papers.arxiv_2111_07845.compProj_spec`,
  `Papers.arxiv_2111_07845.dist_eq_compGraph_dist_compProj_add_dist`
* `Papers.arxiv_2111_07845.cyclomaticNumber_add_card_M_sub_one_eq`,
  `Papers.arxiv_2111_07845.card_midpointSetP_le`,
  `Papers.arxiv_2111_07845.card_junctionSetM_le`

## Source correspondence

* `main.tex`: `` (lines 456–471),
  `` (lines 474–476), `` (lines 663–674), and ``
  (lines 677–683).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_07845

open SimpleGraph

section MidpointsAndProjections

variable {V : Type*} [Fintype V]
/-- Every shortest walk in `G` between `v ∈ compVerts H` and `compMidpoint hAB` stays entirely
inside `compVerts H`. -/
theorem shortest_walk_to_compMidpoint_subset_compVerts {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) {v : compVerts H}
    (w : G.Walk v.1 (compMidpoint hAB).1) (hw : w.length = G.dist v.1 (compMidpoint hAB).1) :
    ∀ z ∈ w.support, z ∈ compVerts H := by
  by_contra hnot; push Not at hnot
  obtain ⟨x, y, α, hαH, β, hβH, hxa, hyb, hbound⟩ :=
    walk_exit_entry_in_S (S := compVerts H) (a := v) (b := compMidpoint hAB) w hnot
  have hαM : α ∈ junctionSetM hG hc := mem_junctionSetM_of_adj_compVerts x.2 hαH hxa
  have hβM : β ∈ junctionSetM hG hc := mem_junctionSetM_of_adj_compVerts y.2 hβH hyb
  have hdist_H : G.dist v.1 (compMidpoint hAB).1 ≤ (compGraph H).dist v (compMidpoint hAB) :=
    dist_le_induce_dist ((isTree_compGraph H).connected v (compMidpoint hAB))
  have htri : (compGraph H).dist v (compMidpoint hAB) ≤
      (compGraph H).dist v x + (compGraph H).dist x (compMidpoint hAB) :=
    (isTree_compGraph H).connected.dist_triangle
  change (compGraph H).dist v x + 1 + G.dist α β + 1 + (compGraph H).dist y (compMidpoint hAB) ≤
    w.length at hbound
  by_cases hxy : x = y
  · subst hxy; omega
  · have hbal := (compMidpoint_spec hAB hxy hαM hβM hxa hyb).2.1; omega

/-- Distance in `G` from any `v ∈ compVerts H` to `compMidpoint hAB` equals the tree distance in
`compGraph H`. -/
theorem dist_to_compMidpoint_eq_compGraph_dist {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) (v : compVerts H) :
    G.dist v.1 (compMidpoint hAB).1 = (compGraph H).dist v (compMidpoint hAB) := by
  refine le_antisymm (dist_le_induce_dist ((isTree_compGraph H).connected v (compMidpoint hAB))) ?_
  obtain ⟨w, hw⟩ := (hG v.1 (compMidpoint hAB).1).exists_walk_length_eq_dist
  have hsub := shortest_walk_to_compMidpoint_subset_compVerts hAB w hw
  have hle : (compGraph H).dist v (compMidpoint hAB) ≤ (w.induce (compVerts H) hsub).length :=
    (compGraph H).dist_le (w.induce (compVerts H) hsub)
  have hlen : (w.induce (compVerts H) hsub).length = w.length := by
    have hmap := congrArg Walk.length (w.map_induce hsub)
    rwa [Walk.length_map] at hmap
  omega

/-- For every border vertex `z ∈ compBorderM H` of a Type A or Type B component `H`, there exists a
shortest walk in `G` between `z` and `compMidpoint hAB` whose vertices all lie in
`compVerts H ∪ {z}`. -/
theorem exists_shortest_walk_from_compBorderM_to_compMidpoint {G : SimpleGraph V}
    [Fintype G.edgeSet] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) {z : V} (hz : z ∈ compBorderM H) :
    ∃ w : G.Walk z (compMidpoint hAB).1,
      w.length = G.dist z (compMidpoint hAB).1 ∧
      ∀ u ∈ w.support, u ∈ compVerts H ∨ u = z := by
  obtain ⟨hzM, x₀, hx₀H, hxz₀⟩ := mem_compBorderM_iff.mp hz
  have hnotz : z ∉ compVerts H := fun hzH ↦ compVerts_subset_compl_junctionSetM H hzH hzM
  have hcand : ∀ x : compVerts H, G.Adj z x.1 →
      ∃ w : G.Walk z (compMidpoint hAB).1,
        w.length = 1 + (compGraph H).dist x (compMidpoint hAB) ∧
        ∀ u ∈ w.support, u ∈ compVerts H ∨ u = z := fun x hzx ↦ by
    let p := (isTree_compGraph H).uniquePath x (compMidpoint hAB)
    let fH : compGraph H →g G := (Embedding.induce (compVerts H)).toHom
    have hzx' : G.Adj z (fH x) := hzx
    let q : G.Walk z (fH (compMidpoint hAB)) := .cons hzx' (p.map fH)
    have hq_len : q.length = 1 + (compGraph H).dist x (compMidpoint hAB) := by
      dsimp only [q]
      rw [Walk.length_cons, Walk.length_map, (isTree_compGraph H).uniquePath_length_eq_dist]; omega
    have hq_supp : ∀ u ∈ q.support, u ∈ compVerts H ∨ u = z := fun u hu ↦ by
      dsimp only [q] at hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Or.inr rfl
      · rw [Walk.support_map, List.mem_map] at hu'; obtain ⟨v, _, rfl⟩ := hu'; exact Or.inl v.2
    exact ⟨q, hq_len, hq_supp⟩
  obtain ⟨w, hw⟩ := (hG z (compMidpoint hAB).1).exists_walk_length_eq_dist
  have hnot_w : ∃ u ∈ w.reverse.support, u ∉ compVerts H := ⟨z, w.reverse.end_mem_support, hnotz⟩
  obtain ⟨y, β, hβH, hyb, r₁, r₂, hlen⟩ :=
    walk_first_exit_in_S w.reverse (compMidpoint hAB).2 hnot_w
  have hβM : β ∈ junctionSetM hG hc := mem_junctionSetM_of_adj_compVerts y.2 hβH hyb
  have hd_yr : (compGraph H).dist y (compMidpoint hAB) ≤ r₁.length := by
    rw [SimpleGraph.dist_comm]; exact (compGraph H).dist_le r₁
  have hd_zb : G.dist z β ≤ r₂.length := by rw [SimpleGraph.dist_comm]; exact G.dist_le r₂
  rw [Walk.length_reverse, hw] at hlen
  by_cases hzβ : z = β
  · obtain ⟨w', hw'_len, hw'_supp⟩ := hcand y (hzβ ▸ hyb.symm)
    have hle : G.dist z (compMidpoint hAB).1 ≤ w'.length := G.dist_le w'
    exact ⟨w', by omega, hw'_supp⟩
  · have hdzβ : 1 ≤ G.dist z β := Nat.pos_of_ne_zero fun h0 ↦
      hzβ ((hG z β).dist_eq_zero_iff.mp h0)
    have hxy : (⟨x₀, hx₀H⟩ : compVerts H) ≠ y := fun h ↦ by
      obtain ⟨x₁, y₁, α₁, β₁, hxy₁, _, _, _, _, huniq⟩ := exists_attach_of_typeAB hAB
      have h1 := huniq (x₀, z) (mem_compBoundaryPairs_iff.mpr ⟨hx₀H, hzM, hxz₀⟩)
      have h2 := huniq (y.1, β) (mem_compBoundaryPairs_iff.mpr ⟨y.2, hβM, hyb⟩)
      have hx_eq : x₀ = y.1 := congrArg Subtype.val h
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hzβ ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
      · exact hxy₁ (Subtype.ext
          ((congrArg Prod.fst h1).symm.trans (hx_eq.trans (congrArg Prod.fst h2))))
      · exact hxy₁ (Subtype.ext
          ((congrArg Prod.fst h2).symm.trans (hx_eq.symm.trans (congrArg Prod.fst h1))))
      · exact hzβ ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)
    have hbal := (compMidpoint_spec hAB hxy hzM hβM hxz₀ hyb).2.1
    obtain ⟨w', hw'_len, hw'_supp⟩ := hcand ⟨x₀, hx₀H⟩ hxz₀.symm
    have hle : G.dist z (compMidpoint hAB).1 ≤ w'.length := G.dist_le w'
    exact ⟨w', by omega, hw'_supp⟩

/-- For a Type A component `H` with boundary edge between `x ∈ compVerts H` and `α ∈ M`,
`G.dist α (compMidpoint (.inl hA)) = 1 + (compGraph H).dist x (compMidpoint (.inl hA))`. -/
theorem dist_compBorderM_compMidpoint_of_typeA {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hA : IsTypeAComp H) {x : compVerts H} {α : V}
    (hα : α ∈ junctionSetM hG hc) (hxa : G.Adj x.1 α) :
    G.dist α (compMidpoint (Or.inl hA)).1 =
      1 + (compGraph H).dist x (compMidpoint (Or.inl hA)) := by
  classical
  have hle : G.dist α (compMidpoint (Or.inl hA)).1 ≤
      1 + (compGraph H).dist x (compMidpoint (Or.inl hA)) := by
    obtain ⟨w, hw⟩ := (hG x.1 (compMidpoint (Or.inl hA)).1).exists_walk_length_eq_dist
    have hle1 : G.dist α (compMidpoint (Or.inl hA)).1 ≤ (Walk.cons hxa.symm w).length :=
      G.dist_le _
    rw [Walk.length_cons, hw, dist_to_compMidpoint_eq_compGraph_dist (Or.inl hA) x] at hle1; omega
  refine le_antisymm hle ?_
  have hαB : α ∈ compBorderM H := mem_compBorderM_iff.mpr ⟨hα, x.1, x.2, hxa⟩
  obtain ⟨w, hw_len, hw_supp⟩ :=
    exists_shortest_walk_from_compBorderM_to_compMidpoint (Or.inl hA) hαB
  cases w with
  | nil => exact (compVerts_subset_compl_junctionSetM H (compMidpoint (Or.inl hA)).2 hα).elim
  | @cons _ q _ hadj w' =>
    have hqH : q ∈ compVerts H :=
      (hw_supp q (List.mem_cons_of_mem _ w'.start_mem_support)).resolve_right hadj.ne.symm
    rcases hA with ⟨hcard, x₁, hx₁, y₁, hy₁, α₁, hα₁, β₁, hβ₁, hxy₁, hαβ, hxa₁, hyb₁⟩
    have hA' : IsTypeAComp H :=
      ⟨hcard, x₁, hx₁, y₁, hy₁, α₁, hα₁, β₁, hβ₁, hxy₁, hαβ, hxa₁, hyb₁⟩
    have hpair_eq := eq_pair_compBoundaryPairs hcard (p₁ := (x₁, α₁)) (p₂ := (y₁, β₁))
      (mem_compBoundaryPairs_iff.mpr ⟨hx₁, hα₁, hxa₁⟩)
      (mem_compBoundaryPairs_iff.mpr ⟨hy₁, hβ₁, hyb₁⟩) (fun h ↦ hαβ (congrArg Prod.snd h))
    have h1 : (x.1, α) ∈ ({(x₁, α₁), (y₁, β₁)} : Finset (V × V)) :=
      hpair_eq ▸ mem_compBoundaryPairs_iff.mpr ⟨x.2, hα, hxa⟩
    have h2 : (q, α) ∈ ({(x₁, α₁), (y₁, β₁)} : Finset (V × V)) :=
      hpair_eq ▸ mem_compBoundaryPairs_iff.mpr ⟨hqH, hα, hadj.symm⟩
    have hqx : q = x.1 := by
      rcases Finset.mem_insert.mp h1 with h1 | h1 <;>
        rcases Finset.mem_insert.mp h2 with h2 | h2
      · exact (congrArg Prod.fst h2).trans (congrArg Prod.fst h1).symm
      · rw [Finset.mem_singleton] at h2
        exact (hαβ ((congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2))).elim
      · rw [Finset.mem_singleton] at h1
        exact (hαβ ((congrArg Prod.snd h2).symm.trans (congrArg Prod.snd h1))).elim
      · rw [Finset.mem_singleton] at h1 h2
        exact (congrArg Prod.fst h2).trans (congrArg Prod.fst h1).symm
    have hdist_q : (compGraph H).dist x (compMidpoint (Or.inl hA')) ≤ w'.length := by
      rw [← dist_to_compMidpoint_eq_compGraph_dist (Or.inl hA') x, ← hqx]
      exact G.dist_le w'
    rw [Walk.length_cons] at hw_len; omega

/-- For a Type B component `H` with distinct `H`-attachment vertices `x ≠ y` both adjacent to
`α ∈ M`, `G.dist α (compMidpoint (.inr hB)) = 1 + min (dist_H x ρ) (dist_H y ρ)`. -/
theorem dist_compBorderM_compMidpoint_of_typeB {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hB : IsTypeBComp H) {x y : compVerts H} {α : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hxa : G.Adj x.1 α) (hya : G.Adj y.1 α) :
    G.dist α (compMidpoint (Or.inr hB)).1 =
      1 + min ((compGraph H).dist x (compMidpoint (Or.inr hB)))
        ((compGraph H).dist y (compMidpoint (Or.inr hB))) := by
  classical
  have hle_x : G.dist α (compMidpoint (Or.inr hB)).1 ≤
      1 + (compGraph H).dist x (compMidpoint (Or.inr hB)) := by
    obtain ⟨w, hw⟩ := (hG x.1 (compMidpoint (Or.inr hB)).1).exists_walk_length_eq_dist
    have hle1 : G.dist α (compMidpoint (Or.inr hB)).1 ≤ (Walk.cons hxa.symm w).length :=
      G.dist_le _
    rw [Walk.length_cons, hw, dist_to_compMidpoint_eq_compGraph_dist (Or.inr hB) x] at hle1; omega
  have hle_y : G.dist α (compMidpoint (Or.inr hB)).1 ≤
      1 + (compGraph H).dist y (compMidpoint (Or.inr hB)) := by
    obtain ⟨w, hw⟩ := (hG y.1 (compMidpoint (Or.inr hB)).1).exists_walk_length_eq_dist
    have hle1 : G.dist α (compMidpoint (Or.inr hB)).1 ≤ (Walk.cons hya.symm w).length :=
      G.dist_le _
    rw [Walk.length_cons, hw, dist_to_compMidpoint_eq_compGraph_dist (Or.inr hB) y] at hle1; omega
  refine le_antisymm (by omega) ?_
  have hαB : α ∈ compBorderM H := mem_compBorderM_iff.mpr ⟨hα, x.1, x.2, hxa⟩
  obtain ⟨w, hw_len, hw_supp⟩ :=
    exists_shortest_walk_from_compBorderM_to_compMidpoint (Or.inr hB) hαB
  cases w with
  | nil => exact (compVerts_subset_compl_junctionSetM H (compMidpoint (Or.inr hB)).2 hα).elim
  | @cons _ q _ hadj w' =>
    have hqH : q ∈ compVerts H :=
      (hw_supp q (List.mem_cons_of_mem _ w'.start_mem_support)).resolve_right hadj.ne.symm
    have hpair_eq := eq_pair_compBoundaryPairs hB.1 (p₁ := (x.1, α)) (p₂ := (y.1, α))
      (mem_compBoundaryPairs_iff.mpr ⟨x.2, hα, hxa⟩)
      (mem_compBoundaryPairs_iff.mpr ⟨y.2, hα, hya⟩)
      (fun h ↦ hxy (Subtype.ext (congrArg Prod.fst h)))
    have hq_mem : (q, α) ∈ ({(x.1, α), (y.1, α)} : Finset (V × V)) :=
      hpair_eq ▸ mem_compBoundaryPairs_iff.mpr ⟨hqH, hα, hadj.symm⟩
    rw [Walk.length_cons] at hw_len
    rcases Finset.mem_insert.mp hq_mem with hq | hq
    · have hqx : q = x.1 := congrArg Prod.fst hq
      have hdist_q : (compGraph H).dist x (compMidpoint (Or.inr hB)) ≤ w'.length := by
        rw [← dist_to_compMidpoint_eq_compGraph_dist (Or.inr hB) x, ← hqx]; exact G.dist_le w'
      omega
    · have hqy : q = y.1 := congrArg Prod.fst (Finset.mem_singleton.mp hq)
      have hdist_q : (compGraph H).dist y (compMidpoint (Or.inr hB)) ≤ w'.length := by
        rw [← dist_to_compMidpoint_eq_compGraph_dist (Or.inr hB) y, ← hqy]; exact G.dist_le w'
      omega

private lemma mem_uniquePath_support_of_sub {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    {x y z w q : W} (hz : z ∈ (hT.uniquePath x y).support) (hw : w ∈ (hT.uniquePath x y).support)
    (hq : q ∈ (hT.uniquePath z w).support) : q ∈ (hT.uniquePath x y).support := by
  have hz_take := hT.uniquePath_append_of_mem_support hz
  by_cases hwxz : w ∈ (hT.uniquePath x z).support
  · have h1 := hT.uniquePath_append_of_mem_support hwxz
    rw [← hz_take]; refine Walk.support_subset_support_append_left _ _ ?_
    rw [← h1]; refine Walk.support_subset_support_append_right _ _ ?_
    rwa [← hT.uniquePath_reverse w z, Walk.support_reverse, List.mem_reverse] at hq
  · have hwzy : w ∈ (hT.uniquePath z y).support := by
      rw [← hz_take, Walk.support_append, List.mem_append] at hw
      exact hw.elim (fun h ↦ (hwxz h).elim) List.mem_of_mem_tail
    have h1 := hT.uniquePath_append_of_mem_support hwzy
    rw [← hz_take]; refine Walk.support_subset_support_append_right _ _ ?_
    rw [← h1]; exact Walk.support_subset_support_append_left _ _ hq

/-- Every tree `T` has a unique vertex `z` on `hT.uniquePath x y` minimizing `T.dist u z`, and `z`
satisfies `T.dist u w = T.dist u z + T.dist z w` for all `w` on `hT.uniquePath x y`. -/
private lemma existsUnique_tree_proj {W : Type*} {T : SimpleGraph W} (hT : T.IsTree)
    (x y u : W) :
    ∃! z : W, z ∈ (hT.uniquePath x y).support ∧
      ∀ w ∈ (hT.uniquePath x y).support, T.dist u w = T.dist u z + T.dist z w := by
  classical
  let Pset : Finset W := (hT.uniquePath x y).support.toFinset
  have hPne : Pset.Nonempty := ⟨x, List.mem_toFinset.mpr (hT.uniquePath x y).start_mem_support⟩
  obtain ⟨z, hzP, hzmin⟩ := Pset.exists_min_image (T.dist u) hPne
  have hz_supp : z ∈ (hT.uniquePath x y).support := List.mem_toFinset.mp hzP
  have hadd : ∀ w ∈ (hT.uniquePath x y).support, T.dist u w = T.dist u z + T.dist z w := by
    intro w hw
    have hpath_eq : (hT.uniquePath u z).append (hT.uniquePath z w) = hT.uniquePath u w := by
      refine hT.uniquePath_eq_of_isPath ?_
      rw [Walk.isPath_def, Walk.support_append]
      refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath u z).support_nodup,
        (hT.uniquePath_isPath z w).support_nodup.tail, ?_⟩
      rintro q hq1 _ hq2 rfl
      have hqz : q ≠ z := fun h ↦ (hT.uniquePath_isPath z w).start_notMem_tail_support (h ▸ hq2)
      have hq_xy := mem_uniquePath_support_of_sub hT hz_supp hw (List.mem_of_mem_tail hq2)
      have hduz := hT.dist_add_dist_eq_of_mem_uniquePath_support hq1
      have hpos : 0 < T.dist q z := Nat.pos_of_ne_zero fun h0 ↦
        hqz ((hT.connected q z).dist_eq_zero_iff.mp h0)
      have hle := hzmin q (List.mem_toFinset.mpr hq_xy)
      omega
    have hlen := congrArg Walk.length hpath_eq
    rw [Walk.length_append, hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
      hT.uniquePath_length_eq_dist] at hlen
    exact hlen.symm
  refine ⟨z, ⟨hz_supp, hadd⟩, fun z' ⟨hz'_supp, hz'_add⟩ ↦ ?_⟩
  have h1 := hadd z' hz'_supp; have h2 := hz'_add z hz_supp
  have hcomm : T.dist z' z = T.dist z z' := SimpleGraph.dist_comm
  have h0 : T.dist z z' = 0 := by omega
  exact ((hT.connected z z').dist_eq_zero_iff.mp h0).symm

/-- The *projection* `z_u` of `u ∈ compVerts H` onto the spine `P_{xy}` between the two
`H`-attachment vertices of a Type A or Type B component `H`. -/
noncomputable def compProj {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) (u : compVerts H) : compVerts H :=
  let h := exists_attach_of_typeAB hAB
  (existsUnique_tree_proj (isTree_compGraph H) h.choose h.choose_spec.choose u).choose

/-- Specification of `compProj`: `compProj hAB u` lies on the spine `P_{xy}` and splits every tree
distance from `u` to a spine vertex `w` additively. -/
theorem compProj_spec {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) (u : compVerts H)
    {x y : compVerts H} {α β : V} (hxy : x ≠ y)
    (hα : α ∈ junctionSetM hG hc) (hβ : β ∈ junctionSetM hG hc)
    (hxa : G.Adj x.1 α) (hyb : G.Adj y.1 β) :
    compProj hAB u ∈ ((isTree_compGraph H).uniquePath x y).support ∧
      ∀ w ∈ ((isTree_compGraph H).uniquePath x y).support,
        (compGraph H).dist u w =
          (compGraph H).dist u (compProj hAB u) + (compGraph H).dist (compProj hAB u) w := by
  have h := exists_attach_of_typeAB hAB
  set x₀ := h.choose; set y₀ := h.choose_spec.choose
  obtain ⟨α₀, β₀, _, _, _, _, _, huniq⟩ := h.choose_spec.choose_spec
  have hspec := (existsUnique_tree_proj (isTree_compGraph H) x₀ y₀ u).choose_spec.1
  change compProj hAB u ∈ ((isTree_compGraph H).uniquePath x₀ y₀).support ∧ _ at hspec
  have h1 := huniq (x.1, α) (mem_compBoundaryPairs_iff.mpr ⟨x.2, hα, hxa⟩)
  have h2 := huniq (y.1, β) (mem_compBoundaryPairs_iff.mpr ⟨y.2, hβ, hyb⟩)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (hxy (Subtype.ext ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))).elim
  · have hx : x = x₀ := Subtype.ext (congrArg Prod.fst h1)
    have hy : y = y₀ := Subtype.ext (congrArg Prod.fst h2)
    rw [hx, hy]; exact hspec
  · have hx : x = y₀ := Subtype.ext (congrArg Prod.fst h1)
    have hy : y = x₀ := Subtype.ext (congrArg Prod.fst h2)
    rw [hx, hy]
    have hrev : ∀ w, w ∈ ((isTree_compGraph H).uniquePath y₀ x₀).support ↔
        w ∈ ((isTree_compGraph H).uniquePath x₀ y₀).support := fun w ↦ by
      rw [← (isTree_compGraph H).uniquePath_reverse x₀ y₀, Walk.support_reverse, List.mem_reverse]
    exact ⟨(hrev _).mpr hspec.1, fun w hw ↦ hspec.2 w ((hrev w).mp hw)⟩
  · exact (hxy (Subtype.ext ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm))).elim

/-- For any `u ∈ compVerts H` in a Type A or B component `H` with projection `z = compProj hAB u`,
the open branch `B = {q ∈ compVerts H | compProj hAB q = z} \ {z}` is separated from `V \ B` by `z`,
so `G.dist u w = dist_H u z + G.dist z w` for every `w ∉ B`. -/
theorem dist_eq_compGraph_dist_compProj_add_dist {G : SimpleGraph V} [Fintype G.edgeSet]
    {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    (hAB : IsTypeAComp H ∨ IsTypeBComp H) (u : compVerts H) {w : V}
    (hw : ∀ hwH : w ∈ compVerts H,
      compProj hAB ⟨w, hwH⟩ = compProj hAB u → w = (compProj hAB u).1) :
    G.dist u.1 w = (compGraph H).dist u (compProj hAB u) + G.dist (compProj hAB u).1 w := by
  set z := compProj hAB u
  obtain ⟨x, y, α, β, hxy, hα, hβ, hxa, hyb, huniq⟩ := exists_attach_of_typeAB hAB
  obtain ⟨hz_sp, hz_add⟩ := compProj_spec hAB u hxy hα hβ hxa hyb
  have hle : G.dist u.1 w ≤ (compGraph H).dist u z + G.dist z.1 w :=
    (hG.dist_triangle (v := z.1)).trans (Nat.add_le_add_right
      (dist_le_induce_dist ((isTree_compGraph H).connected u z)) _)
  refine le_antisymm hle ?_
  by_cases huz : u = z
  · rw [huz, SimpleGraph.dist_self, zero_add]
  · let B : Set V := {q : V | ∃ hqH : q ∈ compVerts H, compProj hAB ⟨q, hqH⟩ = z ∧ q ≠ z.1}
    have huB : u.1 ∈ B := ⟨u.2, rfl, fun h ↦ huz (Subtype.ext h)⟩
    have hwB : w ∉ B := fun ⟨hwH, hproj, hne⟩ ↦ hne (hw hwH hproj)
    have hB_adj : ∀ a ∈ B, ∀ b ∉ B, G.Adj a b → b = z.1 := by
      rintro a ⟨haH, haproj, hane⟩ b hbB hab
      have hT := isTree_compGraph H
      have hpos_d : ∀ p q : compVerts H, p ≠ q → 0 < (compGraph H).dist p q := fun p q hne ↦
        Nat.pos_of_ne_zero fun h0 ↦ hne ((hT.connected p q).dist_eq_zero_iff.mp h0)
      have hbH : b ∈ compVerts H := by
        by_contra hb_not
        have hbM := mem_junctionSetM_of_adj_compVerts haH hb_not hab
        have ha_sp : (⟨a, haH⟩ : compVerts H) ∈ (hT.uniquePath x y).support := by
          rcases huniq (a, b) (mem_compBoundaryPairs_iff.mpr ⟨haH, hbM, hab⟩) with h1 | h2
          · rw [show (⟨a, haH⟩ : compVerts H) = x from Subtype.ext (congrArg Prod.fst h1)]
            exact (hT.uniquePath x y).start_mem_support
          · rw [show (⟨a, haH⟩ : compVerts H) = y from Subtype.ext (congrArg Prod.fst h2)]
            exact (hT.uniquePath x y).end_mem_support
        have ha_add := (compProj_spec hAB ⟨a, haH⟩ hxy hα hβ hxa hyb).2 ⟨a, haH⟩ ha_sp
        rw [haproj, SimpleGraph.dist_self] at ha_add
        have := hpos_d ⟨a, haH⟩ z (fun h ↦ hane (congrArg Subtype.val h)); omega
      by_contra hbz
      have hbproj_ne : compProj hAB ⟨b, hbH⟩ ≠ z := fun h ↦ hbB ⟨hbH, h, hbz⟩
      have hba_adj : (compGraph H).Adj ⟨b, hbH⟩ ⟨a, haH⟩ := hab.symm
      have h_a_on : ⟨a, haH⟩ ∈ (hT.uniquePath ⟨b, hbH⟩ z).support ∨
          ⟨b, hbH⟩ ∈ (hT.uniquePath ⟨a, haH⟩ z).support := by
        by_contra hneither; push Not at hneither
        have hp_ab : (Walk.cons hba_adj (hT.uniquePath ⟨a, haH⟩ z)).IsPath :=
          (Walk.cons_isPath_iff hba_adj _).mpr ⟨hT.uniquePath_isPath _ _, hneither.2⟩
        exact hneither.1 (hT.uniquePath_eq_of_isPath hp_ab ▸
          List.mem_cons_of_mem _ (Walk.start_mem_support _))
      have hb_eq_z : compProj hAB ⟨b, hbH⟩ = z := by
        refine (existsUnique_tree_proj hT x y ⟨b, hbH⟩).unique
          (compProj_spec hAB ⟨b, hbH⟩ hxy hα hβ hxa hyb) ⟨hz_sp, fun v hv ↦ ?_⟩
        have htri1 : (compGraph H).dist ⟨b, hbH⟩ v ≤
            (compGraph H).dist ⟨b, hbH⟩ z + (compGraph H).dist z v := hT.connected.dist_triangle
        have htri2 : (compGraph H).dist ⟨a, haH⟩ v ≤
            (compGraph H).dist ⟨a, haH⟩ ⟨b, hbH⟩ + (compGraph H).dist ⟨b, hbH⟩ v :=
          hT.connected.dist_triangle
        have h2 := (compProj_spec hAB ⟨a, haH⟩ hxy hα hβ hxa hyb).2 v hv
        rw [haproj] at h2
        rcases h_a_on with ha_on | hb_on
        · have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_on
          have hba_ne : (⟨b, hbH⟩ : compVerts H) ≠ ⟨a, haH⟩ := fun h ↦
            hab.ne (congrArg Subtype.val h).symm
          have hd_ba : (compGraph H).dist ⟨b, hbH⟩ ⟨a, haH⟩ = 1 :=
            le_antisymm ((compGraph H).dist_le (.cons hba_adj .nil)) (hpos_d _ _ hba_ne)
          have hb_not_av : (⟨b, hbH⟩ : compVerts H) ∉ (hT.uniquePath ⟨a, haH⟩ v).support := by
            intro hb_mem
            have hpa : (hT.uniquePath ⟨a, haH⟩ z).append (hT.uniquePath z v) =
                hT.uniquePath ⟨a, haH⟩ v := by
              refine hT.uniquePath_eq_of_isPath ?_
              rw [Walk.isPath_def, Walk.support_append]
              refine List.nodup_append.mpr ⟨(hT.uniquePath_isPath _ _).support_nodup,
                (hT.uniquePath_isPath _ _).support_nodup.tail, ?_⟩
              rintro q hq1 _ hq2 rfl
              have hqz : q ≠ z := fun h ↦
                (hT.uniquePath_isPath z v).start_notMem_tail_support (h ▸ hq2)
              have h2q := (compProj_spec hAB ⟨a, haH⟩ hxy hα hβ hxa hyb).2 q
                (mem_uniquePath_support_of_sub hT hz_sp hv (List.mem_of_mem_tail hq2))
              rw [haproj] at h2q
              have h1q := hT.dist_add_dist_eq_of_mem_uniquePath_support hq1
              have := hpos_d q z hqz; omega
            rw [← hpa, Walk.support_append, List.mem_append] at hb_mem
            rcases hb_mem with hb_az | hb_zv
            · have h1' := hT.dist_add_dist_eq_of_mem_uniquePath_support hb_az
              have hcomm : (compGraph H).dist ⟨a, haH⟩ ⟨b, hbH⟩ =
                  (compGraph H).dist ⟨b, hbH⟩ ⟨a, haH⟩ := SimpleGraph.dist_comm
              omega
            · have h2b := (compProj_spec hAB ⟨a, haH⟩ hxy hα hβ hxa hyb).2 ⟨b, hbH⟩
                (mem_uniquePath_support_of_sub hT hz_sp hv (List.mem_of_mem_tail hb_zv))
              rw [haproj] at h2b
              have hcomm : (compGraph H).dist ⟨a, haH⟩ ⟨b, hbH⟩ =
                  (compGraph H).dist ⟨b, hbH⟩ ⟨a, haH⟩ := SimpleGraph.dist_comm
              have := hpos_d ⟨a, haH⟩ z (fun h ↦ hane (congrArg Subtype.val h))
              have := hpos_d z ⟨b, hbH⟩ (fun h ↦ hbz (congrArg Subtype.val h).symm); omega
          have hp_bav : (Walk.cons hba_adj (hT.uniquePath ⟨a, haH⟩ v)).IsPath :=
            (Walk.cons_isPath_iff hba_adj _).mpr ⟨hT.uniquePath_isPath _ _, hb_not_av⟩
          have hlen_bv := congrArg Walk.length (hT.uniquePath_eq_of_isPath hp_bav)
          rw [Walk.length_cons, hT.uniquePath_length_eq_dist,
            hT.uniquePath_length_eq_dist] at hlen_bv
          omega
        · have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hb_on; omega
      exact hbproj_ne hb_eq_z
    obtain ⟨p, hp⟩ := (hG u.1 w).exists_walk_length_eq_dist
    obtain ⟨a, b, hbB, hab, p₁, p₂, hlen⟩ := walk_first_exit_in_S p huB ⟨w, p.end_mem_support, hwB⟩
    have hbz : b = z.1 := hB_adj a.1 a.2 b hbB hab
    have hd1 : (compGraph H).dist u z ≤ p₁.length + 1 := by
      let g : G.induce B →g compGraph H := { toFun := fun q ↦ ⟨q.1, q.2.1⟩, map_rel' := id }
      have haz' : (compGraph H).Adj (g a) z := by change G.Adj a.1 z.1; exact hbz ▸ hab
      have hle_u := (compGraph H).dist_le ((p₁.map g).concat haz')
      rw [Walk.length_concat, Walk.length_map] at hle_u; exact hle_u
    have hd2 : G.dist z.1 w ≤ p₂.length := hbz ▸ G.dist_le p₂
    omega

end MidpointsAndProjections

/-! ### 4. Cardinality Bounds on `P` and `M` -/

section CardinalityBounds

variable {V : Type*} [Fintype V]

/-- Exact Euler edge-partition identity relating `G.cyclomaticNumber`, `(junctionSetM hG hc).card`,
edges inside `M`, and components of `G \ M` with two boundary edges. -/
theorem cyclomaticNumber_add_card_M_sub_one_eq {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber)
    [instEM : Fintype (G.induce (junctionSetM hG hc : Set V)).edgeSet] :
    G.cyclomaticNumber + (junctionSetM hG hc).card - 1 =
      (G.induce (junctionSetM hG hc : Set V)).edgeFinset.card +
      (Set.toFinite {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent |
        (compBoundaryEdges H).card = 2}).toFinset.card := by
  classical
  let M := junctionSetM hG hc; let Mc : Set V := (M : Set V)ᶜ
  let E_M := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ (M : Set V)
  let E_Mc := G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ Mc
  let E_cross := G.edgeFinset.filter fun e ↦ ∃ u ∈ Mc, ∃ m ∈ M, e = s(u, m)
  have hpart : G.edgeFinset = E_M ∪ (E_Mc ∪ E_cross) := by
    ext e; simp only [Finset.mem_union, Finset.mem_filter, E_M, E_Mc, E_cross]
    refine ⟨fun he ↦ ?_, fun h ↦ by rcases h with ⟨he, _⟩ | (⟨he, _⟩ | ⟨he, _⟩) <;> exact he⟩
    induction e using Sym2.ind with | _ a b =>
      by_cases ha : a ∈ M <;> by_cases hb : b ∈ M
      · exact Or.inl ⟨he, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)⟩
      · exact Or.inr (Or.inr ⟨he, b, hb, a, ha, Sym2.eq_swap⟩)
      · exact Or.inr (Or.inr ⟨he, a, ha, b, hb, rfl⟩)
      · exact Or.inr (Or.inl ⟨he, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ ha) (· ▸ hb)⟩)
  have hd1 : Disjoint E_Mc E_cross := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    obtain ⟨_, u, _, m, hm, rfl⟩ := Finset.mem_filter.mp he2
    exact (Finset.mem_filter.mp he1).2 m (Sym2.mem_mk_right u m) hm
  have hd2 : Disjoint E_M (E_Mc ∪ E_cross) := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
    rcases Finset.mem_union.mp he2 with he_mc | he_cr
    · induction e using Sym2.ind with | _ a b =>
        exact (Finset.mem_filter.mp he_mc).2 a (Sym2.mem_mk_left a b)
          ((Finset.mem_filter.mp he1).2 a (Sym2.mem_mk_left a b))
    · obtain ⟨_, u, hu, m, _, rfl⟩ := Finset.mem_filter.mp he_cr
      exact hu ((Finset.mem_filter.mp he1).2 u (Sym2.mem_mk_left u m))
  have hEM : E_M.card =
      @Finset.card _
        (@SimpleGraph.edgeFinset _ (G.induce (junctionSetM hG hc : Set V)) instEM) := by
    convert card_edgeFinset_induce_eq_filter G (junctionSetM hG hc : Set V)
  have hEMc : E_Mc.card = (G.induce Mc).edgeFinset.card := by
    convert card_edgeFinset_induce_eq_filter G Mc
  have hMc_euler : (G.induce Mc).edgeFinset.card + Nat.card (G.induce Mc).ConnectedComponent =
      Fintype.card Mc := by
    have h0 : (G.induce Mc).cyclomaticNumber = 0 :=
      cyclomaticNumber_eq_zero_iff_isAcyclic.mpr (isFeedbackVertexSet_junctionSetM hG hc)
    have hadd := (G.induce Mc).cyclomaticNumber_add_card_verts; omega
  have hcross_eq : E_cross = Finset.univ.biUnion
      (fun H : (G.induce Mc).ConnectedComponent ↦ compBoundaryEdges H) := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_compBoundaryEdges_iff,
      Finset.mem_filter, E_cross]
    exact ⟨fun ⟨heG, u, huMc, m, hmM, he⟩ ↦ ⟨(G.induce Mc).connectedComponentMk ⟨u, huMc⟩, u,
      ⟨⟨u, huMc⟩, rfl, rfl⟩, m, hmM, mem_edgeFinset.mp (he ▸ heG), he⟩,
      fun ⟨H, u, huH, m, hmM, hadj, he⟩ ↦
        ⟨he ▸ mem_edgeFinset.mpr hadj, u, compVerts_subset_compl_junctionSetM H huH, m, hmM, he⟩⟩
  have hcross_disj : Set.PairwiseDisjoint (Finset.univ :
      Finset (G.induce Mc).ConnectedComponent)
      (fun H : (G.induce Mc).ConnectedComponent ↦ compBoundaryEdges H) := fun H₁ _ H₂ _ hne ↦
    Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
      obtain ⟨u₁, hu₁, m₁, hm₁, _, rfl⟩ := mem_compBoundaryEdges_iff.mp he₁
      obtain ⟨u₂, hu₂, m₂, hm₂, _, heq⟩ := mem_compBoundaryEdges_iff.mp he₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hne (eq_of_mem_compVerts hu₁ hu₂)
      · exact compVerts_subset_compl_junctionSetM H₁ hu₁ hm₂
  have hcard_cross : E_cross.card =
      ∑ H : (G.induce Mc).ConnectedComponent, (compBoundaryEdges H).card := by
    rw [hcross_eq, Finset.card_biUnion hcross_disj]
  have hsum_split : ∑ H : (G.induce Mc).ConnectedComponent, (compBoundaryEdges H).card =
      Nat.card (G.induce Mc).ConnectedComponent +
      (Set.toFinite {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent |
        (compBoundaryEdges H).card = 2}).toFinset.card := by
    let C2 := (Set.toFinite {H : (G.induce Mc).ConnectedComponent |
      (compBoundaryEdges H).card = 2}).toFinset
    have hpt : ∀ H : (G.induce Mc).ConnectedComponent,
        (compBoundaryEdges H).card = 1 + if H ∈ C2 then 1 else 0 := fun H ↦ by
      have h1 := one_le_card_compBoundaryEdges H; have h2 := card_compBoundaryEdges_le_two H
      split_ifs with hH
      · have := (Set.Finite.mem_toFinset _).mp hH; omega
      · have : (compBoundaryEdges H).card ≠ 2 := fun h ↦ hH ((Set.Finite.mem_toFinset _).mpr h)
        omega
    rw [Finset.sum_congr rfl fun H _ ↦ hpt H, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  have hvert_sum : Fintype.card V = (junctionSetM hG hc).card + Fintype.card Mc := by
    rw [Fintype.card_of_subtype Mᶜ (by simp [Mc]), Finset.card_add_card_compl]
  have hedge_sum : G.edgeFinset.card = E_M.card + E_Mc.card + E_cross.card := by
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]; omega
  have hGeuler := hG.cyclomaticNumber_add_card_verts
  have hMpos : 1 ≤ (junctionSetM hG hc).card := Finset.card_pos.mpr (junctionSetM_nonempty hG hc)
  omega

/-- Cardinality bound on the midpoint set `P`: `(midpointSetP hG hc).card ≤ c(G) + |M| - 1`. -/
theorem card_midpointSetP_le {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (midpointSetP hG hc).card ≤ G.cyclomaticNumber + (junctionSetM hG hc).card - 1 := by
  classical
  rw [card_midpointSetP_eq_card_typeAB hG hc, cyclomaticNumber_add_card_M_sub_one_eq hG hc]
  have hsub : (Set.toFinite {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent |
      IsTypeAComp H ∨ IsTypeBComp H}).toFinset ⊆
      (Set.toFinite {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent |
      (compBoundaryEdges H).card = 2}).toFinset := fun H hH ↦
    (Set.Finite.mem_toFinset _).mpr
      (((Set.Finite.mem_toFinset _).mp hH).elim (fun h ↦ h.1) (fun h ↦ h.1))
  exact (Finset.card_le_card hsub).trans (Nat.le_add_left _ _)

private lemma card_compBoundaryEdges_eq_two_of_mem_twoCoreSet {G : SimpleGraph V}
    [Fintype G.edgeSet] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    {m z : V} (hm : m ∈ junctionSetM hG hc) (hzH : z ∈ compVerts H)
    (hzK : z ∈ twoCoreSet G) (hmz : G.Adj m z) : (compBoundaryEdges H).card = 2 := by
  classical
  refine le_antisymm (card_compBoundaryEdges_le_two H) ?_
  by_contra hlt2
  have hcard1 : (compBoundaryPairs H).card = 1 := by
    have h1 := one_le_card_compBoundaryEdges H; rw [card_compBoundaryEdges_eq_pairs H] at h1 hlt2
    omega
  have hpair_uniq : ∀ p ∈ compBoundaryPairs H, p = (z, m) := fun p hp ↦
    Finset.card_le_one.mp (le_of_eq hcard1) p hp (z, m)
      (mem_compBoundaryPairs_iff.mpr ⟨hzH, hm, hmz.symm⟩)
  obtain ⟨U, hzU, hU⟩ := mem_twoCoreSet_iff.mp hzK
  let K : Set V := U ∩ compVerts H
  have hK_euler : (G.induce K).edgeFinset.card + 1 ≤ Fintype.card K := by
    have h0 : (G.induce K).cyclomaticNumber = 0 := cyclomaticNumber_eq_zero_iff_isAcyclic.mpr
      (isAcyclic_induce_of_subset (isTree_compGraph H).isAcyclic Set.inter_subset_right)
    have hadd := (G.induce K).cyclomaticNumber_add_card_verts
    have hnc : 1 ≤ Nat.card (G.induce K).ConnectedComponent := by
      have : Nonempty K := ⟨⟨z, hzU, hzH⟩⟩
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
    omega
  have hdeg_le : ∀ v : K, (G.induce K).degree v + (if v.1 = z then 1 else 0) ≥ 2 := fun v ↦ by
    have h2 := hU v.1 v.2.1; let NK : Set V := G.neighborSet v.1 ∩ K
    have hdegK : (G.induce K).degree v = NK.ncard := by
      rw [← ncard_neighborSet]
      have himg : Subtype.val '' ((G.induce K).neighborSet v) = NK := by
        ext w; simp only [Set.mem_image, mem_neighborSet, Subtype.exists, induce_adj, NK,
          Set.mem_inter_iff]
        exact ⟨fun ⟨q, hqK, hvq, heq⟩ ↦ ⟨heq ▸ hvq, heq ▸ hqK⟩, fun ⟨hvw, hwK⟩ ↦ ⟨w, hwK, hvw, rfl⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    split_ifs with hvz
    · have hsub : G.neighborSet v.1 ∩ U ⊆ NK ∪ {m} := fun w ⟨hvw, hwU⟩ ↦ by
        by_cases hwH : w ∈ compVerts H
        · exact Or.inl ⟨hvw, hwU, hwH⟩
        · exact Or.inr (congrArg Prod.snd (hpair_uniq (v.1, w) (mem_compBoundaryPairs_iff.mpr
            ⟨v.2.2, mem_junctionSetM_of_adj_compVerts v.2.2 hwH hvw, hvw⟩)))
      have hle := (h2.trans (Set.ncard_le_ncard hsub (Set.toFinite _))).trans
        (Set.ncard_union_le NK {m})
      rw [Set.ncard_singleton, ← hdegK] at hle; omega
    · have hsub : G.neighborSet v.1 ∩ U ⊆ NK := fun w ⟨hvw, hwU⟩ ↦ ⟨hvw, hwU, by
        by_contra hwH
        exact hvz (congrArg Prod.fst (hpair_uniq (v.1, w) (mem_compBoundaryPairs_iff.mpr
          ⟨v.2.2, mem_junctionSetM_of_adj_compVerts v.2.2 hwH hvw, hvw⟩)))⟩
      have hle := h2.trans (Set.ncard_le_ncard hsub (Set.toFinite _)); rw [← hdegK] at hle; omega
  have hsum_ge : 2 * Fintype.card K ≤
      (∑ v : K, (G.induce K).degree v) + (∑ v : K, if v.1 = z then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact (by simp [mul_comm] : 2 * Fintype.card K = ∑ _v : K, 2).trans_le
      (Finset.sum_le_sum fun v _ ↦ hdeg_le v)
  have hsum_z : (∑ v : K, if v.1 = z then 1 else 0) = 1 := by
    rw [Finset.sum_boole, show Finset.univ.filter (fun v : K ↦ v.1 = z) = {⟨z, hzU, hzH⟩} by
      ext v; simp [Subtype.ext_iff], Finset.card_singleton]; rfl
  have hdegsum := (G.induce K).sum_degrees_eq_twice_card_edges; omega

private lemma card_compBoundaryEdges_eq_two_of_mem_hullSetT {G : SimpleGraph V}
    [Fintype G.edgeSet] {hG : G.Connected} {hc : 2 ≤ G.cyclomaticNumber}
    {H : (G.induce (junctionSetM hG hc : Set V)ᶜ).ConnectedComponent}
    {m z : V} (hm : m ∈ junctionSetM hG hc) (hmX : m ∉ fvsSetX hG hc)
    (hzH : z ∈ compVerts H) (hzT : z ∈ hullSetT hG hc) (hmz : G.Adj m z) :
    (compBoundaryEdges H).card = 2 := by
  refine le_antisymm (card_compBoundaryEdges_le_two H) ?_
  by_contra hlt2
  have hcard1 : (compBoundaryPairs H).card = 1 := by
    have h1 := one_le_card_compBoundaryEdges H; rw [card_compBoundaryEdges_eq_pairs H] at h1 hlt2
    omega
  have hpair_uniq : ∀ p ∈ compBoundaryPairs H, p = (z, m) := fun p hp ↦
    Finset.card_le_one.mp (le_of_eq hcard1) p hp (z, m)
      (mem_compBoundaryPairs_iff.mpr ⟨hzH, hm, hmz.symm⟩)
  obtain ⟨x, hxX, w, hmw⟩ := exists_walk_to_fvsSetX_avoiding hG hc hzT hmX hmz.ne
  have hq_mem : ∀ {a b : V} (r : G.Walk a b), a ∈ compVerts H → b ∉ compVerts H →
      ∃ u ∈ compVerts H, ∃ q ∉ compVerts H, G.Adj u q ∧ q ∈ r.support := fun r ↦ by
    induction r with
    | nil => intro ha hb; exact (hb ha).elim
    | @cons a₁ b₁ _ hadj r' ih =>
      intro ha₁ hb
      by_cases hb₁ : b₁ ∈ compVerts H
      · obtain ⟨u, hu, q, hq, huq, hqr⟩ := ih hb₁ hb
        exact ⟨u, hu, q, hq, huq, List.mem_cons_of_mem _ hqr⟩
      · exact ⟨a₁, ha₁, b₁, hb₁, hadj, List.mem_cons_of_mem _ r'.start_mem_support⟩
  obtain ⟨u₂, hu₂H, q₂, hq₂H, huq₂, hq₂w⟩ := hq_mem w hzH
    (fun hx_in ↦ compVerts_subset_compl_fvsSetX H hx_in hxX)
  have hq₂m : q₂ = m := congrArg Prod.snd (hpair_uniq (u₂, q₂) (mem_compBoundaryPairs_iff.mpr
    ⟨hu₂H, mem_junctionSetM_of_adj_compVerts hu₂H hq₂H huq₂, huq₂⟩))
  exact hmw (hq₂m ▸ hq₂w)

/-- Cardinality bound on the junction set `M`: `(junctionSetM hG hc).card ≤ 2 * c(G) - 2`. -/
theorem card_junctionSetM_le {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (hc : 2 ≤ G.cyclomaticNumber) :
    (junctionSetM hG hc).card ≤ 2 * G.cyclomaticNumber - 2 := by
  classical
  set M := junctionSetM hG hc; let Mc : Set V := (M : Set V)ᶜ
  set C2 := (Set.toFinite {H : (G.induce Mc).ConnectedComponent |
    (compBoundaryEdges H).card = 2}).toFinset
  have heuler := cyclomaticNumber_add_card_M_sub_one_eq hG hc
  let goodDeg : V → ℕ := fun m ↦
    ((G.neighborFinset m).filter fun z ↦ z ∈ M ∨ ∃ H ∈ C2, z ∈ compVerts H).card
  have hgood_ge3 : ∀ m ∈ M, 3 ≤ goodDeg m := fun m hmM ↦ by
    by_cases hmX : m ∈ fvsSetX hG hc
    · have hsub : G.neighborSet m ∩ twoCoreSet G ⊆
          ((G.neighborFinset m).filter fun z ↦ z ∈ M ∨ ∃ H ∈ C2, z ∈ compVerts H : Set V) := by
        intro z ⟨hmz, hzK⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(mem_neighborFinset G m z).mpr hmz, ?_⟩)
        by_cases hzM : z ∈ M
        · exact Or.inl hzM
        · let H := (G.induce Mc).connectedComponentMk ⟨z, hzM⟩
          have hzH : z ∈ compVerts H := ⟨⟨z, hzM⟩, rfl, rfl⟩
          exact Or.inr ⟨H, (Set.Finite.mem_toFinset _).mpr
            (card_compBoundaryEdges_eq_two_of_mem_twoCoreSet hmM hzH hzK hmz), hzH⟩
      have hle := (three_le_ncard_neighborSet_inter_twoCoreSet_of_mem_fvsSetX hG hc hmX).trans
        (Set.ncard_le_ncard hsub (Set.toFinite _))
      rwa [Set.ncard_coe_finset] at hle
    · have ⟨_, hm3⟩ := ((mem_junctionSetM_iff hG hc).mp hmM).resolve_left hmX
      have hsub : G.neighborSet m ∩ (hullSetT hG hc ∪ (fvsSetX hG hc : Set V)) ⊆
          ((G.neighborFinset m).filter fun z ↦ z ∈ M ∨ ∃ H ∈ C2, z ∈ compVerts H : Set V) := by
        intro z ⟨hmz, hzTU⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(mem_neighborFinset G m z).mpr hmz, ?_⟩)
        by_cases hzM : z ∈ M
        · exact Or.inl hzM
        · have hzT : z ∈ hullSetT hG hc := hzTU.resolve_right
            (fun hzX ↦ hzM (fvsSetX_subset_junctionSetM hG hc hzX))
          let H := (G.induce Mc).connectedComponentMk ⟨z, hzM⟩
          have hzH : z ∈ compVerts H := ⟨⟨z, hzM⟩, rfl, rfl⟩
          exact Or.inr ⟨H, (Set.Finite.mem_toFinset _).mpr
            (card_compBoundaryEdges_eq_two_of_mem_hullSetT hmM hmX hzH hzT hmz), hzH⟩
      have hle := hm3.trans (Set.ncard_le_ncard hsub (Set.toFinite _))
      rwa [Set.ncard_coe_finset] at hle
  have hsum_good : ∑ m ∈ M, goodDeg m =
      2 * (G.induce (M : Set V)).edgeFinset.card + 2 * C2.card := by
    have hsplit : ∀ m ∈ M, goodDeg m =
        ((G.neighborFinset m).filter (· ∈ M)).card +
        ((G.neighborFinset m).filter fun z ↦ ∃ H ∈ C2, z ∈ compVerts H).card := fun m _ ↦ by
      have hd : Disjoint ((G.neighborFinset m).filter (· ∈ M))
          ((G.neighborFinset m).filter fun z ↦ ∃ H ∈ C2, z ∈ compVerts H) :=
        Finset.disjoint_left.mpr fun z h1 h2 ↦ by
          obtain ⟨_, H, _, hzH⟩ := Finset.mem_filter.mp h2
          exact compVerts_subset_compl_junctionSetM H hzH (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hd]
      dsimp only [goodDeg]; congr 1; ext z; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have h1 : ∑ m ∈ M, ((G.neighborFinset m).filter (· ∈ M)).card =
        2 * (G.induce (M : Set V)).edgeFinset.card := by
      rw [← (G.induce (M : Set V)).sum_degrees_eq_twice_card_edges, ← Finset.sum_attach (s := M)]
      refine Finset.sum_bij (fun m _ ↦ ⟨m.1, m.2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg Subtype.val h))
        (fun m _ ↦ ⟨⟨m.1, m.2⟩, Finset.mem_attach _ _, rfl⟩) (fun m _ ↦ ?_)
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun z hz ↦ ⟨z, (Finset.mem_filter.mp hz).2⟩) (fun z hz ↦ ?_)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun z hz ↦ ?_)
      · exact (mem_neighborFinset (G.induce (M : Set V)) _ _).mpr
          ((mem_neighborFinset G m.1 z).mp (Finset.mem_filter.mp hz).1)
      · exact ⟨z.1, Finset.mem_filter.mpr ⟨(mem_neighborFinset G m.1 z.1).mpr
          ((mem_neighborFinset (G.induce (M : Set V)) _ _).mp hz), z.2⟩, rfl⟩
    have h2 : ∑ m ∈ M, ((G.neighborFinset m).filter fun z ↦ ∃ H ∈ C2, z ∈ compVerts H).card =
        2 * C2.card := by
      have hbi : ∑ m ∈ M, ((G.neighborFinset m).filter fun z ↦ ∃ H ∈ C2, z ∈ compVerts H).card =
          ∑ H ∈ C2, (compBoundaryPairs H).card := by
        rw [← Finset.card_sigma, ← Finset.card_sigma]
        refine Finset.card_bij
          (fun p hp ↦ ⟨((Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2).choose, (p.2, p.1)⟩)
          (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun q hq ↦ ?_)
        · obtain ⟨hmM, hz_filt⟩ := Finset.mem_sigma.mp hp
          obtain ⟨hz_nb, hex⟩ := Finset.mem_filter.mp hz_filt
          exact Finset.mem_sigma.mpr ⟨hex.choose_spec.1, mem_compBoundaryPairs_iff.mpr
            ⟨hex.choose_spec.2, hmM, ((mem_neighborFinset G p.1 p.2).mp hz_nb).symm⟩⟩
        · injection heq with _ h2
          exact Sigma.ext (congrArg Prod.snd h2) (heq_of_eq (congrArg Prod.fst h2))
        · obtain ⟨hHC2, hpB⟩ := Finset.mem_sigma.mp hq
          obtain ⟨huH, hmM, hadj⟩ := mem_compBoundaryPairs_iff.mp hpB
          refine ⟨⟨q.2.2, q.2.1⟩, Finset.mem_sigma.mpr ⟨hmM, Finset.mem_filter.mpr
            ⟨(mem_neighborFinset G q.2.2 q.2.1).mpr hadj.symm, ⟨q.1, hHC2, huH⟩⟩⟩,
            Sigma.ext (eq_of_mem_compVerts (⟨q.1, hHC2, huH⟩ :
              ∃ H ∈ C2, q.2.1 ∈ compVerts H).choose_spec.2 huH) (heq_of_eq rfl)⟩
      rw [hbi]
      have hcongr : ∑ H ∈ C2, (compBoundaryPairs H).card = ∑ _H ∈ C2, 2 :=
        Finset.sum_congr rfl fun H hH ↦ by
          rw [← card_compBoundaryEdges_eq_pairs H]; exact (Set.Finite.mem_toFinset _).mp hH
      rw [hcongr]; simp [mul_comm]
    rw [h1, h2]
  have h3M : 3 * M.card ≤ ∑ m ∈ M, goodDeg m :=
    (by simp [mul_comm] : 3 * M.card = ∑ _m ∈ M, 3).trans_le (Finset.sum_le_sum hgood_ge3)
  have hMpos : 1 ≤ M.card := Finset.card_pos.mpr (junctionSetM_nonempty hG hc)
  have heuler' : G.cyclomaticNumber + M.card - 1 =
      (G.induce (M : Set V)).edgeFinset.card + C2.card := heuler
  omega

end CardinalityBounds

end Papers.arxiv_2111_07845

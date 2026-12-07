module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debarun Ghosh, Ervin Győri, Addisu Paulos,
   Chuanqi Xiao, "Planar Tur\'an Number of Double Stars", arXiv:2110.10515,
   https://arxiv.org/abs/2110.10515. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10515.Defs

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 6 Structural Claims and Minor Lemmas (`arXiv:2110.10515`, Section 6)

Formalizes Claim `\ref{clm1}`, the unified `7`-vertex neighborhood cut bound for `(6, ≥4)` edges,
and the outerplanar / $K_5$ / $K_{3,3}$ minor helpers used in the proof of Lemma `\ref{cm5}` and
Theorem 1(v) of Ghosh–Győri–Paulos–Xiao (`arXiv:2110.10515v3`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.10515».claim_clm1`: Claim `\ref{clm1}`, proving no vertex of degree at
  least `7` is adjacent to a vertex of degree at least `4` in a `(doubleStar 3 3)`-free graph.
* `Papers.«arxiv-2110.10515».six_ge4_cut_bound_s33`: sharp `7`-vertex closed-neighborhood cut
  bound `e(G[H]) + ∑_{v ∈ H} outerEdgeCount G H v ≤ 16` for any `(6, ≥4)` edge.
* `Papers.«arxiv-2110.10515».deg_five_neighbors_deg_five_absurd`,
  `Papers.«arxiv-2110.10515».outerplanar_five_four_ge3_absurd`,
  `Papers.«arxiv-2110.10515».deg_five_neighbor_deg_five_le_three`,
  `Papers.«arxiv-2110.10515».k33_minor_pairs`: outerplanar neighborhood and Kuratowski minor
  contradictions for vertices of degree `5` in `(doubleStar 3 3)`-free planar graphs.

## Source correspondence

Corresponds to `main.tex` lines 1068–1542 (`Claim \ref{clm1}`,
`Claim \ref{clm6-6}`, `Claim \ref{clm5-6}`, `Claim \ref{clm4-6}`, and `Lemma \ref{cm5}`).
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section OuterAndNeighborhoodHelpers

private lemma card_coe_set_finset_s33 {V : Type*} (S : Finset V) :
    Fintype.card ↥(S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma degree_induce_eq_card_inter_s33 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : ↥(A : Set V)) :
    (G.induce (A : Set V)).degree v = (G.neighborFinset v.1 ∩ A).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
  · rintro ⟨w, hw⟩ hmem
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hmem
    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hmem, hw⟩
  · rintro ⟨w₁, _⟩ _ ⟨w₂, _⟩ _ h
    exact Subtype.ext h
  · intro w hw
    rcases Finset.mem_inter.mp hw with ⟨hvw, hwA⟩
    exact ⟨⟨w, hwA⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((G.mem_neighborFinset _ _).mp hvw), rfl⟩

private lemma card_edgeFinset_induce_insert_s33 {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {y : V} {K : Finset V} (hyK : y ∉ K)
    (hyAdj : ∀ w ∈ K, G.Adj y w) :
    (G.induce ((insert y K : Finset V) : Set V)).edgeFinset.card =
      K.card + (G.induce (K : Set V)).edgeFinset.card := by
  classical
  let H := G.induce ((insert y K : Finset V) : Set V)
  let HK := G.induce (K : Set V)
  have hsumH := H.sum_degrees_eq_twice_card_edges
  have hsumK := HK.sum_degrees_eq_twice_card_edges
  have hy_deg : H.degree ⟨y, Finset.mem_insert_self y K⟩ = K.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
    · rintro ⟨w, hw⟩ hmem
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj] at hmem
      exact (Finset.mem_insert.mp hw).resolve_left (fun h ↦ hmem.ne h.symm)
    · rintro ⟨w₁, _⟩ _ ⟨w₂, _⟩ _ h; exact Subtype.ext h
    · intro w hw
      exact ⟨⟨w, Finset.mem_insert_of_mem hw⟩,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hyAdj w hw), rfl⟩
  have hw_deg : ∀ w : ↥(K : Set V),
      H.degree ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = 1 + HK.degree w := by
    intro ⟨w, hwK⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hmap : H.neighborFinset ⟨w, Finset.mem_insert_of_mem hwK⟩ =
        insert ⟨y, Finset.mem_insert_self y K⟩
          ((HK.neighborFinset ⟨w, hwK⟩).image
            fun z ↦ ⟨z.1, Finset.mem_insert_of_mem z.2⟩) := by
      ext ⟨z, hz⟩
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_image, Subtype.mk.injEq]
      constructor
      · intro hwz
        rcases Finset.mem_insert.mp hz with rfl | hzK
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨z, hzK⟩, hwz, rfl⟩
      · rintro (rfl | ⟨⟨z', hz'⟩, hwz, rfl⟩)
        · exact (hyAdj w hwK).symm
        · exact hwz
    have hy_not_img :
        (⟨y, Finset.mem_insert_self y K⟩ : ↥((insert y K : Finset V) : Set V)) ∉
          (HK.neighborFinset ⟨w, hwK⟩).image fun z ↦ ⟨z.1, Finset.mem_insert_of_mem z.2⟩ := by
      rw [Finset.mem_image]
      rintro ⟨⟨z, hzK⟩, _, hz_eq⟩
      have hzy : z = y := Subtype.mk.inj hz_eq
      exact hyK (hzy ▸ hzK)
    rw [hmap, Finset.card_insert_of_notMem hy_not_img, Finset.card_image_of_injective _
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)), add_comm]
  let e : Option ↥(K : Set V) ≃ ↥((insert y K : Finset V) : Set V) :=
    { toFun := fun o ↦ match o with
        | none => ⟨y, Finset.mem_insert_self y K⟩
        | some w => ⟨w.1, Finset.mem_insert_of_mem w.2⟩
      invFun := fun v ↦ if hv : v.1 ∈ K then some ⟨v.1, hv⟩ else none
      left_inv := fun o ↦ by
        rcases o with _ | ⟨w, hw⟩
        · simp [hyK]
        · have hw' : w ∈ K := hw
          simp [hw']
      right_inv := fun ⟨v, hv⟩ ↦ by
        by_cases h : v ∈ K
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact Subtype.ext ((Finset.mem_insert.mp hv).resolve_right h).symm }
  have hsum_split : (∑ v : ↥((insert y K : Finset V) : Set V), H.degree v) =
      K.card + ∑ w : ↥(K : Set V), (1 + HK.degree w) := by
    rw [← e.sum_comp, Fintype.sum_option]
    change H.degree ⟨y, Finset.mem_insert_self y K⟩ +
        ∑ w : ↥(K : Set V), H.degree ⟨w.1, Finset.mem_insert_of_mem w.2⟩ = _
    rw [hy_deg, Fintype.sum_congr _ _ hw_deg]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card_coe_set_finset_s33 K,
    smul_eq_mul, mul_one] at hsum_split
  dsimp only [H, HK] at hsumH hsumK hsum_split
  omega

/-- Edge bound for any subset `A` of a vertex neighborhood `G.neighborFinset y` in a
topologically planar graph `G` (since `G[N(y)]` is outerplanar). -/
theorem outerplanar_subset_edge_bound_s33 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (y : V)
    {A : Finset V} (hA : A ⊆ G.neighborFinset y) :
    (G.induce (A : Set V)).edgeFinset.card ≤
      if A.card ≤ 1 then 0 else if A.card = 2 then 1 else 2 * A.card - 3 := by
  classical
  have houter : (G.induce (A : Set V)).IsOuterplanar := by
    have hNy : (G.induce (G.neighborSet y)).IsOuterplanar := hpl.isOuterplanar_induce_neighborSet y
    let f : G.induce (A : Set V) ↪g G.induce (G.neighborSet y) :=
      { toFun := fun v ↦ ⟨v.1, (G.mem_neighborFinset y v.1).mp (hA v.2)⟩
        inj' := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)
        map_rel_iff' := fun {_ _} ↦ Iff.rfl }
    exact f.toCopy.isOuterplanar hNy
  split_ifs with h1 h2
  · have hle := card_edgeFinset_le_of_card_le_two (G.induce (A : Set V))
      (by rw [card_coe_set_finset_s33]; omega)
    rw [card_coe_set_finset_s33] at hle
    omega
  · have hle := card_edgeFinset_le_of_card_le_two (G.induce (A : Set V))
      (by rw [card_coe_set_finset_s33]; omega)
    rw [card_coe_set_finset_s33] at hle
    omega
  · have hle := houter.card_edgeFinset_add_three_le (by rw [card_coe_set_finset_s33]; omega)
    rw [card_coe_set_finset_s33] at hle
    omega

/-- Edge-count equality between the induced subgraph on `G.neighborFinset v` and on
`G.neighborSet v`. -/
theorem card_edgeFinset_induce_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ((G.neighborFinset v : Finset V) : Set V)).edgeFinset.card =
      (G.induce (G.neighborSet v)).edgeFinset.card := by
  classical
  let e : G.induce ((G.neighborFinset v : Finset V) : Set V) ≃g G.induce (G.neighborSet v) :=
    { toFun := fun x ↦ ⟨x.1, (G.mem_neighborFinset v x.1).mp x.2⟩
      invFun := fun x ↦ ⟨x.1, (G.mem_neighborFinset v x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1 := (G.induce ((G.neighborFinset v : Finset V) : Set V)).sum_degrees_eq_twice_card_edges
  have h2 := (G.induce (G.neighborSet v)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ x, (G.induce ((G.neighborFinset v : Finset V) : Set V)).degree x =
      (G.induce (G.neighborSet v)).degree (e x) := fun x ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ ↦ e z) ?_ ?_ ?_
    · intro z hz
      rw [SimpleGraph.mem_neighborFinset] at hz ⊢
      exact (e.map_rel_iff).mpr hz
    · intro z₁ _ z₂ _ h; exact e.injective h
    · intro w hw
      refine ⟨e.symm w, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, e.apply_symm_apply w⟩
      rw [← e.map_rel_iff, e.apply_symm_apply]
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp hw
  have heq : (∑ x : ↥((G.neighborFinset v : Finset V) : Set V),
        (G.induce ((G.neighborFinset v : Finset V) : Set V)).degree x) =
      ∑ y : ↥(G.neighborSet v), (G.induce (G.neighborSet v)).degree y := by
    rw [← Fintype.sum_equiv e.toEquiv _ _ hdeg]
  omega

/-- Handshaking identity on the neighborhood subgraph `G[N(y)]`: the sum of common-neighbor counts
`|N(w) ∩ N(y)|` over `w ∈ N(y)` equals `2 * e(G[N(y)])`. -/
theorem two_mul_card_edgeFinset_neighborSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (y : V) :
    ∑ w ∈ G.neighborFinset y, (G.neighborFinset w ∩ G.neighborFinset y).card =
      2 * (G.induce (G.neighborSet y)).edgeFinset.card := by
  classical
  have hsum := (G.induce (G.neighborSet y)).sum_degrees_eq_twice_card_edges
  have heq : (∑ w : ↥(G.neighborSet y), (G.induce (G.neighborSet y)).degree w) =
      ∑ w ∈ G.neighborFinset y, (G.neighborFinset w ∩ G.neighborFinset y).card := by
    have hsub : (∑ w : ↥(G.neighborSet y), (G.induce (G.neighborSet y)).degree w) =
        ∑ w : ↥(G.neighborFinset y : Set V),
          (G.neighborFinset w.1 ∩ G.neighborFinset y).card := by
      refine Finset.sum_bij (fun w _ ↦ ⟨w.1, (G.mem_neighborFinset y w.1).mpr w.2⟩)
        ?_ ?_ ?_ ?_
      · intro _ _; simp
      · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; exact Subtype.ext (Subtype.mk.inj h)
      · rintro ⟨w, hw⟩ _; exact ⟨⟨w, (G.mem_neighborFinset y w).mp hw⟩, by simp, rfl⟩
      · intro w _
        have h1 := degree_induce_eq_card_inter_s33 G (G.neighborFinset y)
          ⟨w.1, (G.mem_neighborFinset y w.1).mpr w.2⟩
        rw [← h1, ← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun z _ ↦ ⟨z.1, (G.mem_neighborFinset y z.1).mpr z.2⟩) ?_ ?_ ?_
        · intro z hz; simp_all
        · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h; exact Subtype.ext (Subtype.mk.inj h)
        · rintro ⟨z, hz⟩ hzm
          exact ⟨⟨z, (G.mem_neighborFinset y z).mp hz⟩, by simpa using hzm, rfl⟩
    rw [hsub]
    exact Finset.sum_coe_sort (G.neighborFinset y) fun w ↦
      (G.neighborFinset w ∩ G.neighborFinset y).card
  omega

/-- Section 6, Claim `\ref{clm1}` (`arXiv:2110.10515`): in any `(doubleStar 3 3)`-free finite
simple graph `G`, no vertex of degree at least `7` is adjacent to a vertex of degree at least `4`.
-/
theorem claim_clm1 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (doubleStar 3 3).Free G) {x y : V} (hxy : G.Adj x y)
    (hx : 7 ≤ G.degree x) (hy : 4 ≤ G.degree y) : False := by
  classical
  have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hxy (by omega) hy
  have hsub : G.neighborFinset x ∩ G.neighborFinset y ⊆ (G.neighborFinset y).erase x := fun w hw ↦
    Finset.mem_erase.mpr
      ⟨fun h ↦ G.notMem_neighborFinset_self x (h ▸ (Finset.mem_inter.mp hw).1),
        (Finset.mem_inter.mp hw).2⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset y x).mpr hxy.symm),
    G.card_neighborFinset_eq_degree] at hle
  omega

/-- Closed-neighborhood cut bound for `(6, ≥4)` edges in `(doubleStar 3 3)`-free planar graphs:
for `H = insert y (G.neighborFinset y)` with `G.Adj x y`, `4 ≤ G.degree x`, and `G.degree y = 6`,
we have `H.card = 7` and `e(G[H]) + ∑ v ∈ H, outerEdgeCount G H v ≤ 16`. -/
theorem six_ge4_cut_bound_s33 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : 4 ≤ G.degree x) (hdy : G.degree y = 6) :
    let H : Finset V := insert y (G.neighborFinset y)
    H.card = 7 ∧
      (G.induce (H : Set V)).edgeFinset.card + ∑ v ∈ H, outerEdgeCount G H v ≤ 16 := by
  classical
  let H : Finset V := insert y (G.neighborFinset y)
  have hyN : y ∉ G.neighborFinset y := G.notMem_neighborFinset_self y
  have hHcard : H.card = 7 := by
    rw [Finset.card_insert_of_notMem hyN, G.card_neighborFinset_eq_degree, hdy]
  have hNx_sub : G.neighborFinset x ⊆ H := by
    have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hxy hdx (by omega)
    have hsub : G.neighborFinset x ∩ G.neighborFinset y ⊆ (G.neighborFinset x).erase y := by
      intro w hw
      rcases Finset.mem_inter.mp hw with ⟨hwx, hwy⟩
      exact Finset.mem_erase.mpr ⟨fun h ↦ G.notMem_neighborFinset_self y (h ▸ hwy), hwx⟩
    have hcard_le := Finset.card_le_card hsub
    have hce : ((G.neighborFinset x).erase y).card = G.degree x - 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset x y).mpr hxy),
        G.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset x ∩ G.neighborFinset y = (G.neighborFinset x).erase y :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hce]; omega)
    intro w hwx
    by_cases hwy : w = y
    · rw [hwy]; exact Finset.mem_insert_self y _
    · have hmem : w ∈ G.neighborFinset x ∩ G.neighborFinset y :=
        heq ▸ Finset.mem_erase.mpr ⟨hwy, hwx⟩
      exact Finset.mem_insert_of_mem (Finset.mem_inter.mp hmem).2
  have hout_y : outerEdgeCount G H y = 0 := by
    rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact Finset.subset_insert _ _
  have hout_x : outerEdgeCount G H x = 0 := by
    rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    exact hNx_sub
  let K : Finset V := G.neighborFinset y
  let U : Finset V := K.filter fun w ↦ 0 < outerEdgeCount G H w
  let K₀ : Finset V := K \ U
  have hxK : x ∈ K := (G.mem_neighborFinset y x).mpr hxy.symm
  have hKcard : K.card = 6 := by rw [G.card_neighborFinset_eq_degree, hdy]
  have hU_ne_x : x ∉ U := fun hxU ↦ by have := (Finset.mem_filter.mp hxU).2; omega
  have hU_sub_K : U ⊆ K := Finset.filter_subset _ _
  have hK₀_sub_K : K₀ ⊆ K := Finset.sdiff_subset
  have hK_split : K = K₀ ∪ U := (Finset.sdiff_union_of_subset hU_sub_K).symm
  have hdisj : Disjoint K₀ U := disjoint_sdiff_self_left
  have hcard_split : K₀.card + U.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hK_split, hKcard]
  have hU_deg3 : ∀ w ∈ U, G.degree w ≤ 3 := by
    intro w hwU
    have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp (hU_sub_K hwU)
    have hpos : 0 < outerEdgeCount G H w := (Finset.mem_filter.mp hwU).2
    by_contra h4
    push Not at h4
    have hsub : H ⊆ G.neighborFinset y ∪ G.neighborFinset w := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hy | hzN
      · rw [hy]; exact Finset.mem_union_right _ ((G.mem_neighborFinset w y).mpr hyw.symm)
      · exact Finset.mem_union_left _ hzN
    have hle := card_subset_add_outerEdgeCount_le hfree hyw (by omega) (by omega)
      (Finset.Subset.refl H) hsub
    omega
  have hU_bound : ∀ w ∈ U, (G.neighborFinset w ∩ K).card + outerEdgeCount G H w ≤ 2 := by
    intro w hwU
    have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp (hU_sub_K hwU)
    have hdw := hU_deg3 w hwU
    have hdisj1 : Disjoint (G.neighborFinset w ∩ K) (G.neighborFinset w \ H) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦
        (Finset.mem_sdiff.mp hz2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hz1).2)
    have hsub : insert y ((G.neighborFinset w ∩ K) ∪ (G.neighborFinset w \ H)) ⊆
        G.neighborFinset w := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hy | hz'
      · rw [hy]; exact (G.mem_neighborFinset w y).mpr hyw.symm
      · rcases Finset.mem_union.mp hz' with hz1 | hz2
        · exact (Finset.mem_inter.mp hz1).1
        · exact (Finset.mem_sdiff.mp hz2).1
    have hy_not : y ∉ (G.neighborFinset w ∩ K) ∪ (G.neighborFinset w \ H) := by
      intro hy
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hyN (Finset.mem_inter.mp hy1).2
      · exact (Finset.mem_sdiff.mp hy2).2 (Finset.mem_insert_self y _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hy_not, Finset.card_union_of_disjoint hdisj1,
      G.card_neighborFinset_eq_degree, ← outerEdgeCount_def] at hle
    omega
  have hH_edges := card_edgeFinset_induce_insert_s33 G hyN fun w hw ↦
    (G.mem_neighborFinset y w).mp hw
  have hK_edges := card_edgeFinset_induce_union G hdisj
  rw [← hK_split] at hK_edges
  have hU_edges : cutEdgeCount G K₀ U + (G.induce (U : Set V)).edgeFinset.card +
      ∑ w ∈ U, outerEdgeCount G H w ≤ 2 * U.card := by
    have hsumU := (G.induce (U : Set V)).sum_degrees_eq_twice_card_edges
    have hsum_eq : (∑ w : ↥(U : Set V), (G.induce (U : Set V)).degree w) =
        ∑ w ∈ U, (G.neighborFinset w ∩ U).card := by
      rw [Finset.sum_congr rfl fun w _ ↦ degree_induce_eq_card_inter_s33 G U w]
      exact Finset.sum_coe_sort U fun w ↦ (G.neighborFinset w ∩ U).card
    rw [hsum_eq] at hsumU
    have hcomm : cutEdgeCount G K₀ U = cutEdgeCount G U K₀ := cutEdgeCount_comm G K₀ U
    have hinter_eq : ∀ w : V,
        (G.neighborFinset w ∩ K).card =
          (G.neighborFinset w ∩ K₀).card + (G.neighborFinset w ∩ U).card := fun w ↦ by
      rw [show G.neighborFinset w ∩ K =
          (G.neighborFinset w ∩ K₀) ∪ (G.neighborFinset w ∩ U) by
        rw [hK_split]; simp [Finset.inter_union_distrib_left]]
      exact Finset.card_union_of_disjoint
        (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj)
    have hsum_all : cutEdgeCount G U K₀ + 2 * (G.induce (U : Set V)).edgeFinset.card +
        ∑ w ∈ U, outerEdgeCount G H w ≤ 2 * U.card := by
      calc
        cutEdgeCount G U K₀ + 2 * (G.induce (U : Set V)).edgeFinset.card +
            ∑ w ∈ U, outerEdgeCount G H w
          = ∑ w ∈ U, ((G.neighborFinset w ∩ K₀).card + (G.neighborFinset w ∩ U).card +
              outerEdgeCount G H w) := by
            rw [cutEdgeCount_def, ← hsumU, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = ∑ w ∈ U, ((G.neighborFinset w ∩ K).card + outerEdgeCount G H w) :=
            Finset.sum_congr rfl fun w _ ↦ by rw [hinter_eq w]
        _ ≤ ∑ _w ∈ U, 2 := Finset.sum_le_sum fun w hw ↦ hU_bound w hw
        _ = 2 * U.card := by simp [mul_comm]
    omega
  have hsum_out : ∑ v ∈ H, outerEdgeCount G H v = ∑ w ∈ U, outerEdgeCount G H w := by
    rw [Finset.sum_insert hyN, hout_y, zero_add]
    change ∑ w ∈ K, outerEdgeCount G H w = _
    rw [hK_split, Finset.sum_union hdisj]
    have h0 : ∑ w ∈ K₀, outerEdgeCount G H w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hwK := hK₀_sub_K hw
      have hnot := (Finset.mem_sdiff.mp hw).2
      simp only [U, Finset.mem_filter, hwK, true_and, not_lt, Nat.le_zero] at hnot
      exact hnot
    rw [h0, zero_add]
  have hK₀_outer := outerplanar_subset_edge_bound_s33 hpl y hK₀_sub_K
  have hK₀_pos : 1 ≤ K₀.card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxK, hU_ne_x⟩⟩
  refine ⟨hHcard, ?_⟩
  have hgoal : (G.induce (H : Set V)).edgeFinset.card + ∑ v ∈ H, outerEdgeCount G H v ≤ 16 := by
    rw [hH_edges, hK_edges, hKcard, hsum_out]
    split_ifs at hK₀_outer with hm1 hm2 <;> omega
  exact hgoal

end OuterAndNeighborhoodHelpers

section MinorAndNeighborhoodContradictions

/-- In any `(doubleStar 3 3)`-free topologically planar graph `G`, a vertex `v` of degree `5`
cannot have all five neighbors of degree `5`. -/
theorem deg_five_neighbors_deg_five_absurd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    {v : V} (hdv : G.degree v = 5) (hall : ∀ w ∈ G.neighborFinset v, G.degree w = 5) :
    False := by
  classical
  let N := G.neighborFinset v
  have hNcard : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdv]
  have hdeg_in : ∀ w ∈ N, 3 ≤ (G.neighborFinset w ∩ N).card := fun w hw ↦ by
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    have hdw := hall w hw
    have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvw (by omega) (by omega)
    rw [Finset.inter_comm] at hcomm
    change 3 ≤ (G.neighborFinset w ∩ G.neighborFinset v).card
    omega
  have hsum_eq := two_mul_card_edgeFinset_neighborSet G v
  have h15 : 15 ≤ 2 * (G.induce (G.neighborSet v)).edgeFinset.card := by
    have hsum_ge := Finset.sum_le_sum (fun w hw ↦ hdeg_in w hw)
    simp only [Finset.sum_const, smul_eq_mul, hNcard] at hsum_ge
    dsimp only [N] at hsum_ge
    omega
  have houter := outerplanar_subset_edge_bound_s33 hpl v (Finset.Subset.refl N)
  have hsub_iso := card_edgeFinset_induce_neighborFinset G v
  dsimp only [N] at houter hsub_iso hNcard
  rw [hNcard] at houter
  norm_num at houter
  omega

/-- No degree-`5` vertex `v` in a topologically planar graph can have four neighbors `S` of
neighborhood degree `≥ 3` and the fifth neighbor `y` of neighborhood degree `≥ 2` (it forces a
`K_5` minor). -/
theorem outerplanar_five_four_ge3_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    {v : V} (hdv : G.degree v = 5)
    {S : Finset V} (hSsub : S ⊆ G.neighborFinset v) (hScard : S.card = 4)
    (hSdeg : ∀ w ∈ S, 3 ≤ (G.neighborFinset w ∩ G.neighborFinset v).card)
    {y : V} (hyN : y ∈ G.neighborFinset v) (hyS : y ∉ S)
    (hydeg : 2 ≤ (G.neighborFinset y ∩ G.neighborFinset v).card) :
    False := by
  classical
  let N := G.neighborFinset v
  change ∀ w ∈ S, 3 ≤ (G.neighborFinset w ∩ N).card at hSdeg
  have hNcard : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdv]
  have hNeq : N = insert y S := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hyN, hSsub⟩) ?_
    rw [Finset.card_insert_of_notMem hyS, hScard, hNcard]
  have hsplit_sum : ∑ w ∈ N, (G.neighborFinset w ∩ N).card =
      (G.neighborFinset y ∩ N).card + ∑ w ∈ S, (G.neighborFinset w ∩ N).card := by
    calc ∑ w ∈ N, (G.neighborFinset w ∩ N).card
        = ∑ w ∈ insert y S, (G.neighborFinset w ∩ N).card := by rw [← hNeq]
      _ = (G.neighborFinset y ∩ N).card + ∑ w ∈ S, (G.neighborFinset w ∩ N).card :=
          Finset.sum_insert hyS
  have hy_in_sum : 14 ≤ ∑ w ∈ N, (G.neighborFinset w ∩ N).card := by
    have hSsum : 12 ≤ ∑ w ∈ S, (G.neighborFinset w ∩ N).card := by
      calc 12 = ∑ _w ∈ S, 3 := by simp [hScard]
      _ ≤ ∑ w ∈ S, (G.neighborFinset w ∩ N).card := Finset.sum_le_sum hSdeg
    change 2 ≤ (G.neighborFinset y ∩ N).card at hydeg
    omega
  have hsum_eq := two_mul_card_edgeFinset_neighborSet G v
  have houter := outerplanar_subset_edge_bound_s33 hpl v (Finset.Subset.refl N)
  have hedge_eq := card_edgeFinset_induce_neighborFinset G v
  change ∑ w ∈ N, (G.neighborFinset w ∩ N).card =
    2 * (G.induce (G.neighborSet v)).edgeFinset.card at hsum_eq
  change (G.induce (N : Set V)).edgeFinset.card =
    (G.induce (G.neighborSet v)).edgeFinset.card at hedge_eq
  rw [hNcard] at houter
  norm_num at houter
  have hsum_eq_14 : ∑ w ∈ N, (G.neighborFinset w ∩ N).card = 14 := by omega
  have hy_deg2 : (G.neighborFinset y ∩ N).card = 2 := by
    have hSsum : 12 ≤ ∑ w ∈ S, (G.neighborFinset w ∩ N).card := by
      calc 12 = ∑ _w ∈ S, 3 := by simp [hScard]
      _ ≤ ∑ w ∈ S, (G.neighborFinset w ∩ N).card := Finset.sum_le_sum hSdeg
    change 2 ≤ (G.neighborFinset y ∩ N).card at hydeg
    omega
  have hS_deg3 : ∀ w ∈ S, (G.neighborFinset w ∩ N).card = 3 := fun w hw ↦ by
    have hle := hSdeg w hw
    by_contra hne
    have hSsum : 13 ≤ ∑ u ∈ S, (G.neighborFinset u ∩ N).card := by
      rw [← Finset.add_sum_erase S _ hw]
      have hrest : 9 ≤ ∑ u ∈ S.erase w, (G.neighborFinset u ∩ N).card := by
        calc 9 = ∑ _u ∈ S.erase w, 3 := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hw, hScard]
          _ ≤ ∑ u ∈ S.erase w, (G.neighborFinset u ∩ N).card :=
              Finset.sum_le_sum fun u hu ↦ hSdeg u (Finset.erase_subset _ _ hu)
      omega
    omega
  let Ny := G.neighborFinset y ∩ S
  have hNy_eq : Ny = G.neighborFinset y ∩ N := by
    ext w
    simp only [Ny, Finset.mem_inter, hNeq, Finset.mem_insert]
    constructor
    · rintro ⟨hwy, hwS⟩; exact ⟨hwy, Or.inr hwS⟩
    · rintro ⟨hwy, hy_eq | hwS⟩
      · exact (G.notMem_neighborFinset_self y (hy_eq ▸ hwy)).elim
      · exact ⟨hwy, hwS⟩
  have hNy_card : Ny.card = 2 := by rw [hNy_eq, hy_deg2]
  have hS_diff_card : (S \ Ny).card = 2 := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hScard, hNy_card]
  obtain ⟨s₀, s₁, hs01, hSdiff⟩ := Finset.card_eq_two.mp hS_diff_card
  obtain ⟨s₂, s₃, hs23, hNy_two⟩ := Finset.card_eq_two.mp hNy_card
  have hs0_S : s₀ ∈ S := (Finset.sdiff_subset (s := S) (t := Ny)) (by simp [hSdiff])
  have hs1_S : s₁ ∈ S := (Finset.sdiff_subset (s := S) (t := Ny)) (by simp [hSdiff])
  have hs2_S : s₂ ∈ S :=
    (Finset.mem_inter.mp (by change s₂ ∈ Ny; rw [hNy_two]; simp)).2
  have hs3_S : s₃ ∈ S :=
    (Finset.mem_inter.mp (by change s₃ ∈ Ny; rw [hNy_two]; simp)).2
  have hnot_adj_y : ∀ w ∈ S \ Ny, ¬ G.Adj y w := fun w hw hadj ↦
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset y w).mpr hadj, (Finset.sdiff_subset (s := S) (t := Ny)) hw⟩)
  have hs_all : ∀ w ∈ S \ Ny, G.neighborFinset w ∩ N = S.erase w := fun w hw ↦ by
    have hwS := (Finset.sdiff_subset (s := S) (t := Ny)) hw
    have hsub : G.neighborFinset w ∩ N ⊆ S.erase w := fun u hu ↦ by
      rcases Finset.mem_inter.mp hu with ⟨hwu, huN⟩
      rw [hNeq, Finset.mem_insert] at huN
      rcases huN with rfl | huS
      · exact (hnot_adj_y w hw ((G.mem_neighborFinset w u).mp hwu).symm).elim
      · exact Finset.mem_erase.mpr ⟨fun heq ↦ G.notMem_neighborFinset_self w (heq ▸ hwu), huS⟩
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hS_deg3 w hwS, Finset.card_erase_of_mem hwS, hScard]
  have hs_adj_of_diff : ∀ w ∈ S \ Ny, ∀ u ∈ S, u ≠ w → G.Adj w u := fun w hw u hu hne ↦ by
    have hmem : u ∈ G.neighborFinset w ∩ N := by
      rw [hs_all w hw]; exact Finset.mem_erase.mpr ⟨hne, hu⟩
    exact (G.mem_neighborFinset w u).mp (Finset.mem_inter.mp hmem).1
  have hy_adj_s2 : G.Adj y s₂ :=
    (G.mem_neighborFinset y s₂).mp (Finset.mem_inter.mp (by rw [hNy_two]; simp : s₂ ∈ Ny)).1
  have hy_adj_s3 : G.Adj y s₃ :=
    (G.mem_neighborFinset y s₃).mp (Finset.mem_inter.mp (by rw [hNy_two]; simp : s₃ ∈ Ny)).1
  have hs02 : s₀ ≠ s₂ := fun h ↦
    (Finset.mem_sdiff.mp (h ▸ by simp [hSdiff] : s₂ ∈ S \ Ny)).2 (by rw [hNy_two]; simp)
  have hs03 : s₀ ≠ s₃ := fun h ↦
    (Finset.mem_sdiff.mp (h ▸ by simp [hSdiff] : s₃ ∈ S \ Ny)).2 (by rw [hNy_two]; simp)
  have hs12 : s₁ ≠ s₂ := fun h ↦
    (Finset.mem_sdiff.mp (h ▸ by simp [hSdiff] : s₂ ∈ S \ Ny)).2 (by rw [hNy_two]; simp)
  have hs13 : s₁ ≠ s₃ := fun h ↦
    (Finset.mem_sdiff.mp (h ▸ by simp [hSdiff] : s₃ ∈ S \ Ny)).2 (by rw [hNy_two]; simp)
  have hvs : ∀ w ∈ N, v ≠ w := fun w hw hvw ↦ G.ne_of_adj ((G.mem_neighborFinset v w).mp hw) hvw
  have hy_ne_S : ∀ w ∈ S, y ≠ w := fun w hw h ↦ hyS (h ▸ hw)
  let B : Fin 5 → Set V
    | 0 => {v} | 1 => {s₀} | 2 => {s₁} | 3 => {s₃} | 4 => {y, s₂}
  have hsing : ∀ z : V, (G.induce ({z} : Set V)).Connected := fun z ↦
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨z, Set.mem_singleton z⟩⟩ }
  have hB4_conn : (G.induce (B 4)).Connected :=
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        have h1 : (G.induce ({y, s₂} : Set V)).Adj ⟨y, by simp⟩ ⟨s₂, by simp⟩ := hy_adj_s2
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact h1.reachable
        · exact h1.symm.reachable
        · exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨y, by simp [B]⟩⟩ }
  have hminor : IsMinor (completeGraph (Fin 5)) G := by
    rw [isMinor_iff]
    refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · intro i; fin_cases i <;> simp [B]
    · intro i; fin_cases i
      · exact hsing v
      · exact hsing s₀
      · exact hsing s₁
      · exact hsing s₃
      · exact hB4_conn
    · have hdisjB : ∀ {i j : Fin 5}, i < j → Disjoint (B i) (B j) := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
        · simp [B, hvs s₀ (hSsub hs0_S)]
        · simp [B, hvs s₁ (hSsub hs1_S)]
        · simp [B, hvs s₃ (hSsub hs3_S)]
        · simp [B, hvs y hyN, hvs s₂ (hSsub hs2_S)]
        · simp [B, hs01]
        · simp [B, hs03]
        · simp [B, (hy_ne_S s₀ hs0_S).symm, hs02]
        · simp [B, hs13]
        · simp [B, (hy_ne_S s₁ hs1_S).symm, hs12]
        · simp [B, (hy_ne_S s₃ hs3_S).symm, hs23.symm]
      intro i j hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hdisjB hlt
      · exact (hij rfl).elim
      · exact (hdisjB hgt).symm
    · intro i j hij
      fin_cases i <;> fin_cases j
      all_goals first
        | exact (hij rfl).elim
        | exact ⟨v, rfl, _, rfl, (G.mem_neighborFinset v _).mp (hSsub hs0_S)⟩
        | exact ⟨v, rfl, _, rfl, (G.mem_neighborFinset v _).mp (hSsub hs1_S)⟩
        | exact ⟨v, rfl, _, rfl, (G.mem_neighborFinset v _).mp (hSsub hs3_S)⟩
        | exact ⟨v, rfl, y, by simp [B], (G.mem_neighborFinset v y).mp hyN⟩
        | exact ⟨s₀, rfl, v, rfl, ((G.mem_neighborFinset v s₀).mp (hSsub hs0_S)).symm⟩
        | exact ⟨s₀, rfl, s₁, rfl, hs_adj_of_diff s₀ (by simp [hSdiff]) s₁ hs1_S hs01.symm⟩
        | exact ⟨s₀, rfl, s₃, rfl, hs_adj_of_diff s₀ (by simp [hSdiff]) s₃ hs3_S hs03.symm⟩
        | exact ⟨s₀, rfl, s₂, by simp [B], hs_adj_of_diff s₀ (by simp [hSdiff]) s₂ hs2_S hs02.symm⟩
        | exact ⟨s₁, rfl, v, rfl, ((G.mem_neighborFinset v s₁).mp (hSsub hs1_S)).symm⟩
        | exact ⟨s₁, rfl, s₀, rfl, hs_adj_of_diff s₁ (by simp [hSdiff]) s₀ hs0_S hs01⟩
        | exact ⟨s₁, rfl, s₃, rfl, hs_adj_of_diff s₁ (by simp [hSdiff]) s₃ hs3_S hs13.symm⟩
        | exact ⟨s₁, rfl, s₂, by simp [B], hs_adj_of_diff s₁ (by simp [hSdiff]) s₂ hs2_S hs12.symm⟩
        | exact ⟨s₃, rfl, v, rfl, ((G.mem_neighborFinset v s₃).mp (hSsub hs3_S)).symm⟩
        | exact ⟨s₃, rfl, s₀, rfl, (hs_adj_of_diff s₀ (by simp [hSdiff]) s₃ hs3_S hs03.symm).symm⟩
        | exact ⟨s₃, rfl, s₁, rfl, (hs_adj_of_diff s₁ (by simp [hSdiff]) s₃ hs3_S hs13.symm).symm⟩
        | exact ⟨s₃, rfl, y, by simp [B], hy_adj_s3.symm⟩
        | exact ⟨y, by simp [B], v, rfl, ((G.mem_neighborFinset v y).mp hyN).symm⟩
        | exact ⟨s₂, by simp [B], s₀, rfl,
            (hs_adj_of_diff s₀ (by simp [hSdiff]) s₂ hs2_S hs02.symm).symm⟩
        | exact ⟨s₂, by simp [B], s₁, rfl,
            (hs_adj_of_diff s₁ (by simp [hSdiff]) s₂ hs2_S hs12.symm).symm⟩
        | exact ⟨y, by simp [B], s₃, rfl, hy_adj_s3⟩
  exact hpl.not_isMinor_completeGraph_fin5 hminor

/-- In any `(doubleStar 3 3)`-free topologically planar graph whose minimum degree is at least `4`
and maximum degree is at most `5`, every degree-`5` vertex has at most `3` degree-`5` neighbors. -/
theorem deg_five_neighbor_deg_five_le_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    (hmin4 : ∀ w : V, 4 ≤ G.degree w) (hmax5 : ∀ w : V, G.degree w ≤ 5)
    {v : V} (hdv : G.degree v = 5) :
    (G.neighborFinset v ∩ Finset.univ.filter (fun w ↦ G.degree w = 5)).card ≤ 3 := by
  classical
  let B₅ := Finset.univ.filter (fun w : V ↦ G.degree w = 5)
  let N := G.neighborFinset v
  let S := N ∩ B₅
  have hNcard : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdv]
  by_contra hlt
  change ¬ S.card ≤ 3 at hlt
  have hS4 : 4 ≤ S.card := by omega
  have hSsub : S ⊆ N := Finset.inter_subset_left
  have hScard_le : S.card ≤ 5 := hNcard ▸ Finset.card_le_card hSsub
  have hcases : S.card = 5 ∨ S.card = 4 := by omega
  rcases hcases with h5 | h4
  · have hEq : S = N := Finset.eq_of_subset_of_card_le hSsub (by omega)
    refine deg_five_neighbors_deg_five_absurd hpl hfree hdv fun w hw ↦ ?_
    have hwS : w ∈ S := hEq.symm ▸ (hw : w ∈ N)
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hwS).2).2
  · have hdiff : (N \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset hSsub, hNcard, h4]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hdiff
    have hy_mem : y ∈ N \ S := hy ▸ Finset.mem_singleton_self y
    have hyN : y ∈ N := (Finset.mem_sdiff.mp hy_mem).1
    have hyS : y ∉ S := (Finset.mem_sdiff.mp hy_mem).2
    have hSdeg : ∀ w ∈ S, 3 ≤ (G.neighborFinset w ∩ N).card := fun w hw ↦ by
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp (hSsub hw)
      have hdw : G.degree w = 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
      have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvw (by omega) (by omega)
      rw [Finset.inter_comm] at hcomm
      change 3 ≤ (G.neighborFinset w ∩ G.neighborFinset v).card
      omega
    have hydeg : 2 ≤ (G.neighborFinset y ∩ N).card := by
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hyN
      have hdy4 := hmin4 y
      have hdy5 := hmax5 y
      have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvy (by omega) (by omega)
      rw [Finset.inter_comm] at hcomm
      change 2 ≤ (G.neighborFinset y ∩ G.neighborFinset v).card
      omega
    exact outerplanar_five_four_ge3_absurd hpl hdv hSsub h4 hSdeg hyN hyS hydeg

/-- `K_{3,3}` minor contradiction for two disjoint 4-element vertex sets `{x, u₁, u₂, u₃}` and
`{p₁, p₂, w₃, w₄}` with contracted pairs `(p₁, w₃)` and `(p₂, w₄)`. -/
theorem k33_minor_pairs {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {x u₁ u₂ u₃ p₁ p₂ w₃ w₄ : V}
    (hdisj : Disjoint ({x, u₁, u₂, u₃} : Finset V) ({p₁, p₂, w₃, w₄} : Finset V))
    (hx_ne : x ≠ u₁ ∧ x ≠ u₂ ∧ x ≠ u₃)
    (hu : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃)
    (hpw : p₁ ≠ p₂ ∧ p₁ ≠ w₃ ∧ p₁ ≠ w₄ ∧ p₂ ≠ w₃ ∧ p₂ ≠ w₄ ∧ w₃ ≠ w₄)
    (hx_u : G.Adj x u₁ ∧ G.Adj x u₂ ∧ G.Adj x u₃)
    (hp1_w3 : G.Adj p₁ w₃) (hp2_w4 : G.Adj p₂ w₄)
    (hB1 : (G.Adj p₁ u₁ ∨ G.Adj w₃ u₁) ∧ (G.Adj p₁ u₂ ∨ G.Adj w₃ u₂) ∧
      (G.Adj p₁ u₃ ∨ G.Adj w₃ u₃))
    (hB2 : (G.Adj p₂ u₁ ∨ G.Adj w₄ u₁) ∧ (G.Adj p₂ u₂ ∨ G.Adj w₄ u₂) ∧
      (G.Adj p₂ u₃ ∨ G.Adj w₄ u₃)) :
    False := by
  let B : Fin 3 ⊕ Fin 3 → Set V
    | .inl 0 => {x} | .inl 1 => {p₁, w₃} | .inl 2 => {p₂, w₄}
    | .inr 0 => {u₁} | .inr 1 => {u₂} | .inr 2 => {u₃}
  have hsing : ∀ z : V, (G.induce ({z} : Set V)).Connected := fun z ↦
    { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
        rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨z, Set.mem_singleton z⟩⟩ }
  have hpair_conn : ∀ a b : V, G.Adj a b → (G.induce ({a, b} : Set V)).Connected :=
    fun a b hab ↦
    { preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ by
        have h1 : (G.induce ({a, b} : Set V)).Adj ⟨a, by simp⟩ ⟨b, by simp⟩ := hab
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact SimpleGraph.Reachable.refl _
        · exact h1.reachable
        · exact h1.symm.reachable
        · exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨a, by simp⟩⟩ }
  have hin_disj : ∀ a ∈ ({x, u₁, u₂, u₃} : Finset V), a ∉ ({p₁, p₂, w₃, w₄} : Finset V) :=
    fun a ha ↦ Finset.disjoint_left.mp hdisj ha
  have hinl_inr_disj : ∀ (i j : Fin 3), Disjoint (B (.inl i)) (B (.inr j)) := by
    intro i j
    rw [Set.disjoint_left]
    intro z hzl hzr
    have hzu : z ∈ ({u₁, u₂, u₃} : Finset V) := by
      fin_cases j <;> simp only [B, Set.mem_singleton_iff] at hzr <;> simp [hzr]
    have hzxu : z ∈ ({x, u₁, u₂, u₃} : Finset V) := Finset.mem_insert_of_mem hzu
    fin_cases i
    · have hzx : z = x := hzl
      subst hzx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzu
      rcases hzu with rfl | rfl | rfl
      · exact hx_ne.1 rfl
      · exact hx_ne.2.1 rfl
      · exact hx_ne.2.2 rfl
    · simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hzl
      exact hin_disj z hzxu (by rcases hzl with rfl | rfl <;> simp)
    · simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hzl
      exact hin_disj z hzxu (by rcases hzl with rfl | rfl <;> simp)
  have hminor : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
    rw [isMinor_iff]
    refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (i | j)
      · fin_cases i <;> simp [B]
      · fin_cases j <;> simp [B]
    · rintro (i | j)
      · fin_cases i
        · exact hsing x
        · exact hpair_conn p₁ w₃ hp1_w3
        · exact hpair_conn p₂ w₄ hp2_w4
      · fin_cases j
        · exact hsing u₁
        · exact hsing u₂
        · exact hsing u₃
    · intro p q hpq
      rcases p with i | j <;> rcases q with i' | j'
      · rw [Set.disjoint_left]
        intro z hzp hzq
        fin_cases i <;> fin_cases i'
        · exact hpq rfl
        · have hzx : z = x := hzp
          rcases hzq with rfl | rfl <;> exact hin_disj z (by simp [hzx]) (by simp)
        · have hzx : z = x := hzp
          rcases hzq with rfl | rfl <;> exact hin_disj z (by simp [hzx]) (by simp)
        · have hzx : z = x := hzq
          rcases hzp with rfl | rfl <;> exact hin_disj z (by simp [hzx]) (by simp)
        · exact hpq rfl
        · simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hzp hzq
          rcases hzp with rfl | rfl <;> rcases hzq with hzq | hzq
          · exact hpw.1 hzq
          · exact hpw.2.2.1 hzq
          · exact hpw.2.2.2.1 hzq.symm
          · exact hpw.2.2.2.2.2 hzq
        · have hzx : z = x := hzq
          rcases hzp with rfl | rfl <;> exact hin_disj z (by simp [hzx]) (by simp)
        · simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hzp hzq
          rcases hzp with rfl | rfl <;> rcases hzq with hzq | hzq
          · exact hpw.1 hzq.symm
          · exact hpw.2.2.2.1 hzq
          · exact hpw.2.2.1 hzq.symm
          · exact hpw.2.2.2.2.2 hzq.symm
        · exact hpq rfl
      · exact hinl_inr_disj i j'
      · exact (hinl_inr_disj i' j).symm
      · rw [Set.disjoint_left]
        intro z hzp hzq
        fin_cases j <;> fin_cases j' <;> simp only [B, Set.mem_singleton_iff] at hzp hzq
        · exact hpq rfl
        · exact hu.1 (hzp.symm.trans hzq)
        · exact hu.2.1 (hzp.symm.trans hzq)
        · exact hu.1.symm (hzp.symm.trans hzq)
        · exact hpq rfl
        · exact hu.2.2 (hzp.symm.trans hzq)
        · exact hu.2.1.symm (hzp.symm.trans hzq)
        · exact hu.2.2.symm (hzp.symm.trans hzq)
        · exact hpq rfl
    · intro p q hpq
      have hpair : ∀ i j : Fin 3, ∃ a ∈ B (.inl i), ∃ b ∈ B (.inr j), G.Adj a b := by
        intro i j
        fin_cases i
        · fin_cases j
          · exact ⟨x, rfl, u₁, rfl, hx_u.1⟩
          · exact ⟨x, rfl, u₂, rfl, hx_u.2.1⟩
          · exact ⟨x, rfl, u₃, rfl, hx_u.2.2⟩
        · fin_cases j
          · rcases hB1.1 with h | h
            · exact ⟨p₁, by simp [B], u₁, rfl, h⟩
            · exact ⟨w₃, by simp [B], u₁, rfl, h⟩
          · rcases hB1.2.1 with h | h
            · exact ⟨p₁, by simp [B], u₂, rfl, h⟩
            · exact ⟨w₃, by simp [B], u₂, rfl, h⟩
          · rcases hB1.2.2 with h | h
            · exact ⟨p₁, by simp [B], u₃, rfl, h⟩
            · exact ⟨w₃, by simp [B], u₃, rfl, h⟩
        · fin_cases j
          · rcases hB2.1 with h | h
            · exact ⟨p₂, by simp [B], u₁, rfl, h⟩
            · exact ⟨w₄, by simp [B], u₁, rfl, h⟩
          · rcases hB2.2.1 with h | h
            · exact ⟨p₂, by simp [B], u₂, rfl, h⟩
            · exact ⟨w₄, by simp [B], u₂, rfl, h⟩
          · rcases hB2.2.2 with h | h
            · exact ⟨p₂, by simp [B], u₃, rfl, h⟩
            · exact ⟨w₄, by simp [B], u₃, rfl, h⟩
      rcases p with i | j <;> rcases q with i' | j'
      · simp at hpq
      · exact hpair i j'
      · obtain ⟨a, ha, b, hb, hab⟩ := hpair i' j
        exact ⟨b, hb, a, ha, hab.symm⟩
      · simp at hpq
  exact hpl.not_isMinor_completeBipartiteGraph_fin3 hminor

end MinorAndNeighborhoodContradictions

end Papers.arxiv_2110_10515

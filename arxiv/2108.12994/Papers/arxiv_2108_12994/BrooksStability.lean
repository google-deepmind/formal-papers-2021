module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Arash Beikmohammadi, Sandi
   Klavžar, Nazanin Movarraei, "On the chromatic vertex stability number of graphs",
   arXiv:2108.12994 (arXiv:2108.12994v2), https://arxiv.org/abs/2108.12994, DOI:
   https://doi.org/10.1016/j.ejc.2021.103504. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12994.Defs
public import TauCeti.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SimpleGraph.Brooks
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Brooks-Equality and Low-Degree Chromatic Vertex Stability

Formalization of the Brooks-equality branch ($\chi(G) = \Delta(G) + 1$) and the low-degree branch
($\chi(G) = \Delta(G)$ with $\Delta(G) \le 2$) of the main equality
$\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$ from Saieed Akbari, Arash Beikmohammadi, Sandi
Klavžar, and Nazanin Movarraei, *On the chromatic vertex stability number of graphs*
(`arXiv:2108.12994v2`), together with concrete multi-vertex witnesses:

1. **Brooks-equality regime ($\chi(G) = \Delta(G) + 1$)**: for every finite simple graph `G` with
   `G.chromaticNumber = G.maxDegree + 1`, `chromaticVertexStability G` equals the number of
   connected components `C` of `G` whose induced subgraph achieves chromatic number
   `G.maxDegree + 1`, and selecting one vertex from each such component yields an independent
   stabilizing set establishing `chromaticVertexStability G = indepChromaticVertexStability G`.
2. **Low-degree regime ($\chi(G) = \Delta(G) \le 2$)**: every finite `2`-colorable graph of
   maximum degree at most `2` whose vertex set outside `S` is independent admits a `2`-coloring
   with a color class of cardinality at most `S.card`, yielding
   `chromaticVertexStability G = indepChromaticVertexStability G` whenever
   `G.chromaticNumber = G.maxDegree` and `G.maxDegree ≤ 2`.
3. **Concrete non-degenerate witnesses**: `cycleGraph 5 ⊕g cycleGraph 5` (`Δ = 2`, `χ = 3`,
   `vs_χ = ivs_χ = 2`) and `cycleGraph 6` (`Δ = 2`, `χ = 2`, `vs_χ = ivs_χ = 3`).

## Main declarations

- **Brooks-equality branch**:
  `chromaticVertexStability_eq_ncard_connectedComponent_of_eq_maxDegree_add_one`,
  `chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree_add_one`.
- **Low-degree branch (`Δ(G) ≤ 2`)**:
  `chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two`.
- **Concrete witnesses (`vs_χ = ivs_χ ≥ 2`)**:
  `brooks_stability_witness_sum_cycleGraph_five`,
  `low_degree_stability_witness_cycleGraph_six`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`):
- Section 1 (`\label{thm:main}`, lines 103–106) and Section 2 (`\label{sec:proof}`, line 145),
  Brooks-equality regime $\chi(G) = \Delta(G) + 1$:
  `chromaticVertexStability_eq_ncard_connectedComponent_of_eq_maxDegree_add_one`,
  `chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree_add_one`,
  `brooks_stability_witness_sum_cycleGraph_five`.
- Section 1 (`\label{thm:main}`, lines 103–106) and Section 2 (`\label{sec:proof}`, line 147),
  low-degree regime $\chi(G) = \Delta(G)$ with $\Delta(G) \le 2$:
  `chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two`,
  `low_degree_stability_witness_cycleGraph_six`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph


section PrivateHelpers

variable {V : Type*}

private lemma nonempty_of_chromaticNumber_ne_zero {G : SimpleGraph V}
    (h : G.chromaticNumber ≠ 0) : Nonempty V := by
  by_contra hemp; rw [not_nonempty_iff] at hemp
  exact h chromaticNumber_eq_zero_of_isEmpty

private lemma colorable_of_chromaticNumber_add_one_eq {H : SimpleGraph V} {k : ℕ}
    (h : H.chromaticNumber + 1 = k) : H.Colorable (k - 1) := by
  cases hc : H.chromaticNumber with
  | top => rw [hc] at h; exact absurd h (ENat.top_ne_natCast k)
  | coe m =>
    rw [hc] at h; have hm : m + 1 = k := by exact_mod_cast h
    exact ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega)

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u w _ hadj _ ih =>
    by_cases hw : w ∈ S
    · exact ih hw hb
    · exact ⟨u, ha, w, hw, hadj⟩

private lemma degree_induce_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Set V} [Fintype S] (v : S) : (G.induce S).degree v ≤ G.degree v.1 := by
  classical
  exact Finset.card_le_card_of_injOn Subtype.val
    (fun w hw ↦ Finset.mem_coe.mpr
      ((mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h)

private lemma card_subtype_lt_of_notMem [Fintype V] {S : Set V} [Fintype S] {w : V} (hw : w ∉ S) :
    Fintype.card S < Fintype.card V := by
  classical
  rw [← Set.toFinset_card, ← Finset.card_univ]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, fun h ↦ hw (Set.mem_toFinset.mp (h ▸ Finset.mem_univ w))⟩)

private lemma isIndepSet_map_subtype_val {G : SimpleGraph V} {U : Set V} {I' : Finset U}
    (hI' : (G.induce U).IsIndepSet (I' : Set U)) :
    G.IsIndepSet ((I'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) := by
  intro a ha b hb hab hadj
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  exact hI' hx hy (fun hxy ↦ hab (congrArg Subtype.val hxy)) hadj

private lemma isIndepSet_compl_filter_induce {G : SimpleGraph V} {S : Finset V}
    (hS : G.IsIndepSet ((S : Set V)ᶜ)) (U : Set V) [Fintype U] [DecidablePred (· ∈ S)] :
    (G.induce U).IsIndepSet (((Finset.univ.filter fun x : U ↦ x.1 ∈ S) : Finset U) : Set U)ᶜ := by
  intro x hx y hy hxy hadj
  have hxS : x.1 ∉ (S : Set V) := fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
  have hyS : y.1 ∉ (S : Set V) := fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
  exact hS hxS hyS (Subtype.coe_ne_coe.mpr hxy) hadj

private lemma map_filter_subtype_subset (S : Finset V) (U : Set V) [Fintype U]
    [DecidablePred (· ∈ S)] :
    (Finset.univ.filter fun x : U ↦ x.1 ∈ S).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ S :=
  fun _ hx ↦ let ⟨_, hy, hyEq⟩ := Finset.mem_map.mp hx; hyEq ▸ (Finset.mem_filter.mp hy).2

end PrivateHelpers

/-! ### 2. Brooks-Equality Branch (`χ(G) = Δ(G) + 1`) -/

section BrooksEquality

variable {V : Type*}

private lemma colorable_induce_supp_diff_singleton [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.ConnectedComponent) {v : V} (hv : v ∈ C.supp) :
    (G.induce (C.supp \ {v})).Colorable G.maxDegree := by
  classical
  let H := G.induce (C.supp \ {v})
  rw [colorable_iff_forall_connectedComponent]
  intro K
  change (H.induce K.supp).Colorable G.maxDegree
  have hconnK : (H.induce K.supp).Connected := K.connected_toSimpleGraph
  obtain ⟨u₀, hu₀K⟩ := K.nonempty_supp
  obtain ⟨p⟩ := ConnectedComponent.eq.mp (u₀.2.1.trans hv.symm)
  let U : Set V := {w : V | ∃ z : ↥(C.supp \ {v}), z.1 = w ∧ z ∈ K.supp}
  obtain ⟨_, ⟨x₀, rfl, hx₀K⟩, y, hyU, hxy⟩ :=
    exists_adj_mem_notMem_of_walk (S := U) p ⟨u₀, rfl, hu₀K⟩ (fun ⟨z, hzv, _⟩ ↦ z.2.2 hzv)
  have hdegK : ∀ z : K.supp, (H.induce K.supp).degree z ≤ G.maxDegree := fun z ↦
    ((degree_induce_le z).trans (degree_induce_le z.1)).trans (G.degree_le_maxDegree z.1.1)
  have hltK : (H.induce K.supp).degree ⟨x₀, hx₀K⟩ < G.maxDegree := by
    have hinj : Finset.card ((H.induce K.supp).neighborFinset ⟨x₀, hx₀K⟩) ≤
        Finset.card ((G.neighborFinset x₀.1).erase y) :=
      Finset.card_le_card_of_injOn (fun z ↦ z.1.1)
        (fun z hz ↦ Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun hzy ↦ hyU ⟨z.1, hzy, z.2⟩,
            (mem_neighborFinset G x₀.1 z.1.1).mpr
              ((mem_neighborFinset (H.induce K.supp) ⟨x₀, hx₀K⟩ z).mp hz)⟩))
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
    have hy_nbr : y ∈ G.neighborFinset x₀.1 := (mem_neighborFinset G x₀.1 y).mpr hxy
    rw [← card_neighborFinset_eq_degree]
    have hdeg_x := G.degree_le_maxDegree x₀.1
    rw [← card_neighborFinset_eq_degree] at hdeg_x
    have herase := Finset.card_erase_lt_of_mem hy_nbr
    omega
  exact colorable_of_connected_of_exists_degree_lt hconnK hdegK ⟨⟨x₀, hx₀K⟩, hltK⟩

private lemma not_colorable_induce_supp_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree + 1) (C : G.ConnectedComponent) :
    ¬ (G.induce C.supp).Colorable G.maxDegree ↔
      (G.induce C.supp).chromaticNumber = G.maxDegree + 1 := by
  refine ⟨fun hnc ↦ ?_, fun heq hcol ↦ ?_⟩
  · have hle : (G.induce C.supp).chromaticNumber ≤ G.maxDegree + 1 :=
      hchi ▸ chromaticNumber_mono_of_hom (Embedding.induce C.supp).toHom
    cases hc : (G.induce C.supp).chromaticNumber with
    | top =>
      rw [hc] at hle
      exact absurd (top_unique hle) (by exact_mod_cast ENat.natCast_ne_top (G.maxDegree + 1))
    | coe m =>
      rw [hc] at hle; have hm_le : m ≤ G.maxDegree + 1 := by exact_mod_cast hle
      have hm_gt : ¬ (m ≤ G.maxDegree) := fun hm ↦
        hnc (((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono hm)
      exact_mod_cast (by omega : m = G.maxDegree + 1)
  · have hnat : G.maxDegree + 1 ≤ G.maxDegree := by
      exact_mod_cast (heq ▸ hcol.chromaticNumber_le : (G.maxDegree : ℕ∞) + 1 ≤ G.maxDegree)
    omega

private lemma brooks_branch_bounds [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree + 1) :
    {C : G.ConnectedComponent |
        (G.induce C.supp).chromaticNumber = G.maxDegree + 1}.ncard ≤
      chromaticVertexStability G ∧
    indepChromaticVertexStability G ≤
      {C : G.ConnectedComponent |
        (G.induce C.supp).chromaticNumber = G.maxDegree + 1}.ncard := by
  classical
  have hchi_nat : G.chromaticNumber = ((G.maxDegree + 1 : ℕ) : ℕ∞) := by exact_mod_cast hchi
  have : Nonempty V := nonempty_of_chromaticNumber_ne_zero fun h0 ↦ by
    have hnat : 0 = G.maxDegree + 1 := by exact_mod_cast h0.symm.trans hchi_nat
    omega
  set B : Set G.ConnectedComponent :=
    {C : G.ConnectedComponent | (G.induce C.supp).chromaticNumber = G.maxDegree + 1}
  refine ⟨le_chromaticVertexStability_iff.mpr fun S hS ↦ ?_, ?_⟩
  · have hcolS : (G.induce ((S : Set V)ᶜ)).Colorable G.maxDegree :=
      colorable_of_chromaticNumber_add_one_eq
        ((isChromaticVertexStabilizing_iff.mp hS).trans hchi_nat)
    have hsub : B ⊆ G.connectedComponentMk '' (S : Set V) := fun C hCB ↦ by
      have hnc := (not_colorable_induce_supp_iff hchi C).mpr hCB
      by_contra hno
      let φ : G.induce C.supp →g G.induce ((S : Set V)ᶜ) :=
        { toFun := fun x ↦ ⟨x.1, fun hxS ↦ hno ⟨x.1, hxS, x.2⟩⟩, map_rel' := id }
      exact hnc (hcolS.of_hom φ)
    calc B.ncard
        ≤ (G.connectedComponentMk '' (S : Set V)).ncard :=
          Set.ncard_le_ncard hsub (S.finite_toSet.image _)
      _ ≤ (S : Set V).ncard := Set.ncard_image_le S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
  · let BF : Finset G.ConnectedComponent := B.toFinset
    let f : G.ConnectedComponent → V := fun C ↦ C.nonempty_supp.some
    have hf_mem (C : G.ConnectedComponent) : f C ∈ C.supp := C.nonempty_supp.some_mem
    have hf_inj : Function.Injective f := fun C₁ C₂ hEq ↦
      (hf_mem C₁).symm.trans ((congrArg G.connectedComponentMk hEq).trans (hf_mem C₂))
    let I : Finset V := BF.image f
    have hI_card : I.card = B.ncard := by
      rw [Finset.card_image_of_injective BF hf_inj, ← Set.ncard_coe_finset BF, Set.coe_toFinset]
    have hI_indep : G.IsIndepSet (I : Set V) := fun u hu v hv huv hadj ↦ by
      obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hv
      exact huv (congrArg f
        ((hf_mem C₁).symm.trans ((ConnectedComponent.eq.mpr hadj.reachable).trans (hf_mem C₂))))
    have hcomp_col (C : G.ConnectedComponent) :
        (G.induce (C.supp \ (I : Set V))).Colorable G.maxDegree := by
      by_cases hCB : C ∈ B
      · have hfI : f C ∈ (I : Set V) := Finset.mem_image_of_mem f (Set.mem_toFinset.mpr hCB)
        exact (colorable_induce_supp_diff_singleton C (hf_mem C)).of_hom
          { toFun := fun x ↦ ⟨x.1, x.2.1, fun hEq ↦ x.2.2 (hEq ▸ hfI)⟩, map_rel' := id }
      · have hcolC : (G.induce C.supp).Colorable G.maxDegree := by
          by_contra hnc; exact hCB ((not_colorable_induce_supp_iff hchi C).mp hnc)
        exact hcolC.of_hom { toFun := fun x ↦ ⟨x.1, x.2.1⟩, map_rel' := id }
    let col (C : G.ConnectedComponent) :
        (G.induce (C.supp \ (I : Set V))).Coloring (Fin G.maxDegree) := (hcomp_col C).some
    have hcongr {C₁ C₂ : G.ConnectedComponent} (h : C₁ = C₂) (u : V)
        (h1 : u ∈ C₁.supp) (h2 : u ∈ C₂.supp) (huI : u ∉ (I : Set V)) :
        col C₁ ⟨u, h1, huI⟩ = col C₂ ⟨u, h2, huI⟩ := by subst h; rfl
    have hcolI : (G.induce ((I : Set V)ᶜ)).Colorable (G.maxDegree + 1 - 1) := by
      rw [Nat.add_sub_cancel]
      refine ⟨Coloring.mk (fun x ↦ col (G.connectedComponentMk x.1) ⟨x.1, rfl, x.2⟩)
        fun {x y} hab ↦ ?_⟩
      have habG : G.Adj x.1 y.1 := hab
      have hyC : y.1 ∈ (G.connectedComponentMk x.1).supp :=
        ConnectedComponent.eq.mpr habG.symm.reachable
      rw [hcongr hyC y.1 rfl hyC y.2]
      exact (col (G.connectedComponentMk x.1)).valid hab
    exact hI_card ▸
      indepChromaticVertexStability_le_card_of_colorable hchi_nat (Nat.succ_pos _) hI_indep hcolI

/-- When `G` achieves the Brooks upper bound `G.chromaticNumber = G.maxDegree + 1`, its chromatic
vertex stability number equals the number of connected components of `G` whose induced subgraph has
chromatic number `G.maxDegree + 1`. -/
theorem chromaticVertexStability_eq_ncard_connectedComponent_of_eq_maxDegree_add_one
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree + 1) :
    chromaticVertexStability G =
      {C : G.ConnectedComponent |
        (G.induce C.supp).chromaticNumber = G.maxDegree + 1}.ncard := by
  obtain ⟨hle, hge⟩ := brooks_branch_bounds hchi
  exact le_antisymm ((chromaticVertexStability_le_indepChromaticVertexStability G).trans hge) hle

/-- When `G` achieves the Brooks upper bound `G.chromaticNumber = G.maxDegree + 1`, its chromatic
vertex stability number and independent chromatic vertex stability number coincide. -/
theorem chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree_add_one
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree + 1) :
    chromaticVertexStability G = indepChromaticVertexStability G := by
  obtain ⟨hle, hge⟩ := brooks_branch_bounds hchi
  exact le_antisymm (chromaticVertexStability_le_indepChromaticVertexStability G) (hge.trans hle)

end BrooksEquality

/-! ### 3. Low-Degree Branch (`χ(G) = Δ(G)` and `Δ(G) ≤ 2`) -/

section LowDegree

variable {V : Type*}

private lemma two_regular_bipartition_le_card [Fintype V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hcol : H.Colorable 2) (hreg : ∀ v, H.degree v = 2)
    {S : Finset V} (hS : H.IsIndepSet ((S : Set V)ᶜ)) :
    ∃ I : Finset V, H.IsIndepSet (I : Set V) ∧ H.IsIndepSet ((I : Set V)ᶜ) ∧ I.card ≤ S.card := by
  classical
  let T : Finset V := Finset.univ \ S
  have hTS_card : T.card + S.card = Fintype.card V := by
    simpa [T] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have hsum_T : ∑ u ∈ T, ∑ v ∈ S, (if H.Adj u v then (1 : ℕ) else 0) = 2 * T.card := by
    have hrow : ∀ u ∈ T, ∑ v ∈ S, (if H.Adj u v then (1 : ℕ) else 0) = 2 := fun u huT ↦ by
      have huS : u ∉ (S : Set V) := (Finset.mem_sdiff.mp huT).2
      have hsub : H.neighborFinset u ⊆ S := fun w hw ↦ by
        have huw : H.Adj u w := (mem_neighborFinset H u w).mp hw
        by_contra hwS; exact hS huS hwS huw.ne huw
      have hfilt : S.filter (H.Adj u) = H.neighborFinset u := Finset.ext fun w ↦
        ⟨fun h ↦ (mem_neighborFinset H u w).mpr (Finset.mem_filter.mp h).2,
          fun h ↦ Finset.mem_filter.mpr ⟨hsub h, (mem_neighborFinset H u w).mp h⟩⟩
      rw [Finset.sum_boole, Nat.cast_id, hfilt, card_neighborFinset_eq_degree, hreg u]
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hsum_S : ∑ u ∈ T, ∑ v ∈ S, (if H.Adj u v then (1 : ℕ) else 0) ≤ 2 * S.card := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ ↦ 2) fun v _ ↦ ?_).trans (by simp [Nat.mul_comm])
    rw [Finset.sum_boole, Nat.cast_id]
    exact (Finset.card_le_card (t := H.neighborFinset v) fun u hu ↦
      (mem_neighborFinset H v u).mpr (Finset.mem_filter.mp hu).2.symm).trans
        (by rw [card_neighborFinset_eq_degree, hreg v])
  obtain ⟨c⟩ := hcol
  let C (i : Fin 2) : Finset V := Finset.univ.filter fun w ↦ c w = i
  have hfin2 (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hC_indep (i : Fin 2) : H.IsIndepSet (C i : Set V) := fun a ha b hb _ hab ↦
    c.valid hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have hC₁_sdiff : C 1 = Finset.univ \ C 0 := Finset.ext fun w ↦ by
    simp only [C, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h1 h0 ↦ h01 (h0.symm.trans h1), fun h0 ↦ (hfin2 (c w)).resolve_left h0⟩
  have hC₀_compl : ((C 0 : Set V)ᶜ) = (C 1 : Set V) := by
    rw [hC₁_sdiff, Finset.coe_sdiff, Finset.coe_univ, Set.compl_eq_univ_sdiff]
  have hC₁_compl : ((C 1 : Set V)ᶜ) = (C 0 : Set V) := by rw [← hC₀_compl, compl_compl]
  have hpart_sum : (C 1).card + (C 0).card = Fintype.card V := by
    simpa [hC₁_sdiff] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (C 0))
  by_cases hle0 : (C 0).card ≤ S.card
  · exact ⟨C 0, hC_indep 0, hC₀_compl ▸ hC_indep 1, hle0⟩
  · exact ⟨C 1, hC_indep 1, hC₁_compl ▸ hC_indep 0, by omega⟩

private lemma degree_one_bipartition_step [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : ∀ v, H.degree v ≤ 2) {u v : V} (hnbr_u : H.neighborFinset u = {v})
    {J : Finset V} (huJ : u ∉ J) (hvJ : v ∉ J) (hJ : H.IsIndepSet (J : Set V))
    (hJc : ∀ a b : V, a ≠ u → a ≠ v → b ≠ u → b ≠ v → a ∉ J → b ∉ J → a ≠ b → ¬ H.Adj a b) :
    ∃ I : Finset V, H.IsIndepSet (I : Set V) ∧ H.IsIndepSet ((I : Set V)ᶜ) ∧
      I.card ≤ J.card + 1 := by
  classical
  have hu_adj_iff (z : V) : H.Adj u z ↔ z = v := by
    rw [← mem_neighborFinset, hnbr_u, Finset.mem_singleton]
  have huv : H.Adj u v := (hu_adj_iff v).mpr rfl
  by_cases hex : ∃ w ∈ J, H.Adj v w
  · obtain ⟨w, hwJ, hvw⟩ := hex
    have huw : u ≠ w := fun hEq ↦ huJ (hEq ▸ hwJ)
    have hsub_v : ({u, w} : Finset V) ⊆ H.neighborFinset v := fun z hz ↦
      (Finset.mem_insert.mp hz).elim (fun hzu ↦ hzu ▸ (mem_neighborFinset H v u).mpr huv.symm)
        (fun hz' ↦ Finset.mem_singleton.mp hz' ▸ (mem_neighborFinset H v w).mpr hvw)
    have hnbr_v : H.neighborFinset v = {u, w} :=
      (Finset.eq_of_subset_of_card_le hsub_v
        (by rw [card_neighborFinset_eq_degree, Finset.card_pair huw]; exact hdeg v)).symm
    have hv_adj (z : V) (hz : H.Adj v z) : z = u ∨ z = w :=
      (Finset.mem_insert.mp (hnbr_v ▸ (mem_neighborFinset H v z).mpr hz)).imp id
        Finset.mem_singleton.mp
    refine ⟨insert u J, ?_, ?_, Finset.card_insert_le u J⟩
    · intro a ha b hb hab hadj
      rcases Finset.mem_insert.mp ha with hau | haJ <;>
        rcases Finset.mem_insert.mp hb with hbu | hbJ
      · exact hab (hau.trans hbu.symm)
      · exact hvJ ((hu_adj_iff b).mp (hau ▸ hadj) ▸ hbJ)
      · exact hvJ ((hu_adj_iff a).mp (hbu ▸ hadj.symm) ▸ haJ)
      · exact hJ haJ hbJ hab hadj
    · intro a ha b hb hab hadj
      obtain ⟨hau, haJ⟩ := not_or.mp (Finset.mem_insert.not.mp ha)
      obtain ⟨hbu, hbJ⟩ := not_or.mp (Finset.mem_insert.not.mp hb)
      exact hJc a b hau
        (fun hEq ↦ (hv_adj b (hEq ▸ hadj)).elim hbu (fun hbw ↦ hbJ (hbw ▸ hwJ))) hbu
        (fun hEq ↦ (hv_adj a (hEq ▸ hadj.symm)).elim hau (fun haw ↦ haJ (haw ▸ hwJ)))
        haJ hbJ hab hadj
  · push Not at hex
    refine ⟨insert v J, ?_, ?_, Finset.card_insert_le v J⟩
    · intro a ha b hb hab hadj
      rcases Finset.mem_insert.mp ha with hav | haJ <;>
        rcases Finset.mem_insert.mp hb with hbv | hbJ
      · exact hab (hav.trans hbv.symm)
      · exact hex b hbJ (hav ▸ hadj)
      · exact hex a haJ (hbv ▸ hadj.symm)
      · exact hJ haJ hbJ hab hadj
    · intro a ha b hb hab hadj
      obtain ⟨hav, haJ⟩ := not_or.mp (Finset.mem_insert.not.mp ha)
      obtain ⟨hbv, hbJ⟩ := not_or.mp (Finset.mem_insert.not.mp hb)
      exact hJc a b (fun hEq ↦ hbv ((hu_adj_iff b).mp (hEq ▸ hadj))) hav
        (fun hEq ↦ hav ((hu_adj_iff a).mp (hEq ▸ hadj.symm))) hbv haJ hbJ hab hadj

private lemma exists_indep_bipartition_le_card :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.Colorable 2 → (∀ v, H.degree v ≤ 2) →
      ∀ {S : Finset W}, H.IsIndepSet ((S : Set W)ᶜ) →
      ∃ I : Finset W, H.IsIndepSet (I : Set W) ∧ H.IsIndepSet ((I : Set W)ᶜ) ∧
        I.card ≤ S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ H _ hn hcol hdeg S hS
    classical
    by_cases hex0 : ∃ u : W, H.degree u = 0
    · obtain ⟨u, hu0⟩ := hex0
      let U : Set W := ({u}ᶜ : Set W)
      let S' : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ S
      have hS'_le : S'.card ≤ S.card := by
        rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
        exact Finset.card_le_card (map_filter_subtype_subset S U)
      obtain ⟨I', hI', hI'c, hI'_card⟩ := ih (Fintype.card U)
        (hn ▸ card_subtype_lt_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton u)))
        (H.induce U) rfl (hcol.of_hom (Embedding.induce U).toHom)
        (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (isIndepSet_compl_filter_induce hS U)
      let I : Finset W := I'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hu_iso (z : W) (hz : H.Adj u z) : False := by
        have hpos := Finset.card_pos.mpr ⟨z, (mem_neighborFinset H u z).mpr hz⟩
        rw [card_neighborFinset_eq_degree, hu0] at hpos; omega
      refine ⟨I, isIndepSet_map_subtype_val hI', fun a ha b hb hab hadj ↦ ?_,
        (Finset.card_map _).trans_le (hI'_card.trans hS'_le)⟩
      exact hI'c (x := ⟨a, fun hEq ↦ hu_iso b (hEq ▸ hadj)⟩)
        (fun h ↦ ha (Finset.mem_map_of_mem _ h))
        (y := ⟨b, fun hEq ↦ hu_iso a (hEq ▸ hadj.symm)⟩)
        (fun h ↦ hb (Finset.mem_map_of_mem _ h))
        (fun hEq ↦ hab (congrArg Subtype.val hEq)) hadj
    · by_cases hex1 : ∃ u : W, H.degree u = 1
      · obtain ⟨u, hu1⟩ := hex1
        obtain ⟨v, hnbr_u⟩ := Finset.card_eq_one.mp
          (by rw [card_neighborFinset_eq_degree, hu1] : (H.neighborFinset u).card = 1)
        have huv : H.Adj u v :=
          (mem_neighborFinset H u v).mp (hnbr_u ▸ Finset.mem_singleton_self v)
        have huvS : u ∈ S ∨ v ∈ S := by
          by_contra hnot; push Not at hnot; exact hS hnot.1 hnot.2 huv.ne huv
        let U : Set W := ({u, v}ᶜ : Set W)
        let S' : Finset U := Finset.univ.filter fun x : U ↦ x.1 ∈ S
        let w₀ : W := if u ∈ S then u else v
        have hw₀S : w₀ ∈ S := by dsimp [w₀]; split_ifs with h; exacts [h, huvS.resolve_left h]
        have hw₀_notU : w₀ ∉ U := by dsimp [w₀, U]; split_ifs <;> simp
        have hS'_card : S'.card + 1 ≤ S.card := by
          let M : Finset W := S'.map ⟨Subtype.val, Subtype.val_injective⟩
          have hw₀M : w₀ ∉ M := fun hm ↦
            let ⟨x, _, hxEq⟩ := Finset.mem_map.mp hm; hw₀_notU (hxEq ▸ x.2)
          rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩ (s := S'),
            ← Finset.card_insert_of_notMem hw₀M]
          exact Finset.card_le_card
            (Finset.insert_subset_iff.mpr ⟨hw₀S, map_filter_subtype_subset S U⟩)
        obtain ⟨I', hI', hI'c, hI'_card⟩ := ih (Fintype.card U)
          (hn ▸ card_subtype_lt_of_notMem hw₀_notU)
          (H.induce U) rfl (hcol.of_hom (Embedding.induce U).toHom)
          (fun x ↦ (degree_induce_le x).trans (hdeg x.1)) (isIndepSet_compl_filter_induce hS U)
        let J : Finset W := I'.map ⟨Subtype.val, Subtype.val_injective⟩
        have huJ : u ∉ J := fun hm ↦
          let ⟨x, _, hxEq⟩ := Finset.mem_map.mp hm; x.2 (Set.mem_insert_iff.mpr (Or.inl hxEq))
        have hvJ : v ∉ J := fun hm ↦
          let ⟨x, _, hxEq⟩ := Finset.mem_map.mp hm
          x.2 (Set.mem_insert_of_mem u (Set.mem_singleton_iff.mpr hxEq))
        obtain ⟨I, hI, hIc, hI_le⟩ := degree_one_bipartition_step hdeg hnbr_u huJ hvJ
          (isIndepSet_map_subtype_val hI') fun a b hau hav hbu hbv haJ hbJ hab hadj ↦
            hI'c (x := ⟨a, fun h ↦ h.elim hau hav⟩) (fun h ↦ haJ (Finset.mem_map_of_mem _ h))
              (y := ⟨b, fun h ↦ h.elim hbu hbv⟩) (fun h ↦ hbJ (Finset.mem_map_of_mem _ h))
              (fun hEq ↦ hab (congrArg Subtype.val hEq)) hadj
        exact ⟨I, hI, hIc, hI_le.trans ((Nat.add_le_add_right
          ((Finset.card_map _).trans_le hI'_card) 1).trans hS'_card)⟩
      · push Not at hex0 hex1
        exact two_regular_bipartition_le_card hcol
          (fun v ↦ by have := hdeg v; have := hex0 v; have := hex1 v; omega) hS

/-- In the low-degree regime `G.chromaticNumber = G.maxDegree` with `G.maxDegree ≤ 2`, the
chromatic vertex stability number and independent chromatic vertex stability number coincide. -/
theorem chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hchi : G.chromaticNumber = G.maxDegree) (hdeg : G.maxDegree ≤ 2) :
    chromaticVertexStability G = indepChromaticVertexStability G := by
  classical
  obtain h0 | h1 | h2 : G.maxDegree = 0 ∨ G.maxDegree = 1 ∨ G.maxDegree = 2 := by omega
  · have hchi0 : G.chromaticNumber = 0 := by simp [hchi, h0]
    have hnot_stab (S : Finset V) (hS : IsChromaticVertexStabilizing G (S : Set V)) : False := by
      rw [isChromaticVertexStabilizing_iff, hchi0] at hS
      cases hc : (G.induce ((S : Set V)ᶜ)).chromaticNumber <;> rw [hc] at hS <;> simp at hS
    have hemp_vs : {k : ℕ | ∃ S : Finset V, S.card = k ∧
        IsChromaticVertexStabilizing G (S : Set V)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨S, _, hS⟩ ↦ hnot_stab S hS
    have hemp_ivs : {k : ℕ | ∃ S : Finset V, S.card = k ∧
        IsIndepChromaticVertexStabilizing G (S : Set V)} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨S, _, hS⟩ ↦
        hnot_stab S hS.isChromaticVertexStabilizing
    rw [chromaticVertexStability_eq_sInf_finset, indepChromaticVertexStability_eq_sInf_finset,
      hemp_vs, hemp_ivs]
  · have hchi1 : G.chromaticNumber = (1 : ℕ) := by simp [hchi, h1]
    have : Nonempty V := nonempty_of_chromaticNumber_ne_zero (by rw [hchi1]; decide)
    obtain ⟨c⟩ : G.Colorable 1 := (chromaticNumber_le_iff_colorable (n := 1)).mp hchi1.le
    obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    have hpos : 0 < (G.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree, hu.symm.trans h1]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact False.elim (c.valid ((mem_neighborFinset G u v).mp hv) (Subsingleton.elim (c u) (c v)))
  · have hchi2 : G.chromaticNumber = (2 : ℕ) := by simp [hchi, h2]
    have : Nonempty V := nonempty_of_chromaticNumber_ne_zero (by rw [hchi2]; decide)
    have hcol2 : G.Colorable 2 := (chromaticNumber_le_iff_colorable (n := 2)).mp hchi2.le
    have hdeg_le : ∀ v : V, G.degree v ≤ 2 := fun v ↦ h2 ▸ G.degree_le_maxDegree v
    obtain ⟨S, hScard, hS⟩ := exists_finset_isChromaticVertexStabilizing_card_eq G
    obtain ⟨c₁⟩ : (G.induce ((S : Set V)ᶜ)).Colorable 1 :=
      colorable_of_chromaticNumber_add_one_eq ((isChromaticVertexStabilizing_iff.mp hS).trans hchi2)
    have hSc_indep : G.IsIndepSet ((S : Set V)ᶜ) := fun a ha b hb _ hab ↦
      c₁.valid (show (G.induce ((S : Set V)ᶜ)).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab)
        (Subsingleton.elim (c₁ ⟨a, ha⟩) (c₁ ⟨b, hb⟩))
    obtain ⟨I, hI, hIc, hI_le⟩ :=
      exists_indep_bipartition_le_card (Fintype.card V) G rfl hcol2 hdeg_le hSc_indep
    have hcolI : (G.induce ((I : Set V)ᶜ)).Colorable (2 - 1) :=
      ⟨Coloring.mk (fun _ ↦ 0) fun {x y} hab ↦
        False.elim (hIc x.2 y.2 (Subtype.coe_ne_coe.mpr hab.ne) hab)⟩
    exact le_antisymm (chromaticVertexStability_le_indepChromaticVertexStability G)
      ((indepChromaticVertexStability_le_card_of_colorable hchi2 (by omega) hI hcolI).trans
        (hI_le.trans hScard.le))

end LowDegree

/-! ### 4. Concrete Multi-Vertex Stability Witnesses (`vs_χ = ivs_χ ≥ 2`) -/

section Witnesses

/-- Concrete non-degenerate witness (`vs_χ = ivs_χ = 2`) in the Brooks-equality regime
`χ(G) = Δ(G) + 1`: the disjoint sum `cycleGraph 5 ⊕g cycleGraph 5` of two `5`-cycles has
`maxDegree = 2`, `chromaticNumber = 3`, `chromaticVertexStability = 2`, and
`indepChromaticVertexStability = 2`. -/
theorem brooks_stability_witness_sum_cycleGraph_five :
    (cycleGraph 5 ⊕g cycleGraph 5).maxDegree = 2 ∧
      (cycleGraph 5 ⊕g cycleGraph 5).chromaticNumber = 3 ∧
      chromaticVertexStability (cycleGraph 5 ⊕g cycleGraph 5) = 2 ∧
      indepChromaticVertexStability (cycleGraph 5 ⊕g cycleGraph 5) = 2 := by
  set G : SimpleGraph (Fin 5 ⊕ Fin 5) := cycleGraph 5 ⊕g cycleGraph 5
  have hmax : G.maxDegree = 2 := by decide
  have hC5_chi : (cycleGraph 5).chromaticNumber = 3 :=
    chromaticNumber_cycleGraph_of_odd 5 (by omega) (by decide)
  have hchi : G.chromaticNumber = 3 := by rw [chromaticNumber_sum, hC5_chi, max_self]
  have hbrooks : G.chromaticNumber = G.maxDegree + 1 := by rw [hchi, hmax]; rfl
  let C₁ : G.ConnectedComponent := G.connectedComponentMk (.inl 0)
  let C₂ : G.ConnectedComponent := G.connectedComponentMk (.inr 0)
  have hC₁₂ : C₁ ≠ C₂ := fun hEq ↦
    not_reachable_sum_inl_inr 0 0 (ConnectedComponent.eq.mp hEq)
  have hmem₁ (u : Fin 5) : (.inl u : Fin 5 ⊕ Fin 5) ∈ C₁.supp :=
    ConnectedComponent.eq.mpr ((connected_cycleGraph_add_one u 0).map
      (Embedding.sumInl (G := cycleGraph 5) (H := cycleGraph 5)).toHom)
  have hmem₂ (w : Fin 5) : (.inr w : Fin 5 ⊕ Fin 5) ∈ C₂.supp :=
    ConnectedComponent.eq.mpr ((connected_cycleGraph_add_one w 0).map
      (Embedding.sumInr (G := cycleGraph 5) (H := cycleGraph 5)).toHom)
  have hset_eq : {C : G.ConnectedComponent |
      (G.induce C.supp).chromaticNumber = G.maxDegree + 1} = {C₁, C₂} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun _ ↦ ?_, fun hC ↦ ?_⟩
    · obtain ⟨z, hz⟩ := C.nonempty_supp
      cases z with
      | inl u => exact Or.inl (hz.symm.trans (hmem₁ u))
      | inr w => exact Or.inr (hz.symm.trans (hmem₂ w))
    · rcases hC with rfl | rfl
      · refine le_antisymm
          (hbrooks ▸ chromaticNumber_mono_of_hom (Embedding.induce C₁.supp).toHom) ?_
        rw [← hbrooks, hchi, ← hC5_chi]
        exact chromaticNumber_mono_of_hom
          { toFun := fun u ↦ ⟨.inl u, hmem₁ u⟩, map_rel' := id }
      · refine le_antisymm
          (hbrooks ▸ chromaticNumber_mono_of_hom (Embedding.induce C₂.supp).toHom) ?_
        rw [← hbrooks, hchi, ← hC5_chi]
        exact chromaticNumber_mono_of_hom
          { toFun := fun w ↦ ⟨.inr w, hmem₂ w⟩, map_rel' := id }
  have hvs : chromaticVertexStability G = 2 := by
    rw [chromaticVertexStability_eq_ncard_connectedComponent_of_eq_maxDegree_add_one hbrooks,
      hset_eq, Set.ncard_pair hC₁₂]
  exact ⟨hmax, hchi, hvs,
    (chromaticVertexStability_eq_indepChromaticVertexStability_of_eq_maxDegree_add_one
      hbrooks).symm.trans hvs⟩

/-- Concrete non-degenerate witness (`vs_χ = ivs_χ = 3`) in the low-degree regime
`χ(G) = Δ(G) ≤ 2`: the `6`-cycle `cycleGraph 6` has `maxDegree = 2`, `chromaticNumber = 2`,
`chromaticVertexStability = 3`, and `indepChromaticVertexStability = 3`. -/
theorem low_degree_stability_witness_cycleGraph_six :
    (cycleGraph 6).maxDegree = 2 ∧
      (cycleGraph 6).chromaticNumber = 2 ∧
      chromaticVertexStability (cycleGraph 6) = 3 ∧
      indepChromaticVertexStability (cycleGraph 6) = 3 := by
  have hmax : (cycleGraph 6).maxDegree = 2 := by decide
  have hchi : (cycleGraph 6).chromaticNumber = 2 :=
    chromaticNumber_cycleGraph_of_even 6 (by omega) (by decide)
  have hchi_nat : (cycleGraph 6).chromaticNumber = (2 : ℕ) := hchi
  let S₀ : Finset (Fin 6) := {0, 2, 4}
  have hcol1 : ((cycleGraph 6).induce ((S₀ : Set (Fin 6))ᶜ)).Colorable (2 - 1) :=
    ⟨Coloring.mk (fun _ ↦ 0) fun {a b} hab ↦ by
      have hab' : (cycleGraph 6).Adj a.1 b.1 := hab
      have haS : a.1 ∉ S₀ := a.2; have hbS : b.1 ∉ S₀ := b.2
      rcases a with ⟨x, _⟩; rcases b with ⟨y, _⟩
      dsimp only at hab' haS hbS; revert haS hbS hab'; fin_cases x <;> fin_cases y <;> decide⟩
  have hvs_le : chromaticVertexStability (cycleGraph 6) ≤ 3 :=
    (by decide : S₀.card = 3) ▸
      chromaticVertexStability_le_card_of_colorable hchi_nat (by omega) hcol1
  have hvs_ge : 3 ≤ chromaticVertexStability (cycleGraph 6) := by
    rw [le_chromaticVertexStability_iff]
    intro S hS
    obtain ⟨c⟩ : ((cycleGraph 6).induce ((S : Set (Fin 6))ᶜ)).Colorable 1 :=
      colorable_of_chromaticNumber_add_one_eq
        ((isChromaticVertexStabilizing_iff.mp hS).trans hchi_nat)
    have hhit {a b : Fin 6} (hab : (cycleGraph 6).Adj a b) : a ∈ S ∨ b ∈ S := by
      by_contra hnot; push Not at hnot
      exact c.valid
        (show ((cycleGraph 6).induce ((S : Set (Fin 6))ᶜ)).Adj ⟨a, hnot.1⟩ ⟨b, hnot.2⟩ from hab)
        (Subsingleton.elim _ _)
    let x₀ : Fin 6 := if (0 : Fin 6) ∈ S then 0 else 1
    let x₁ : Fin 6 := if (2 : Fin 6) ∈ S then 2 else 3
    let x₂ : Fin 6 := if (4 : Fin 6) ∈ S then 4 else 5
    have hx₀ : x₀ ∈ S := by
      dsimp [x₀]; split_ifs with h; exacts [h, (hhit (by decide)).resolve_left h]
    have hx₁ : x₁ ∈ S := by
      dsimp [x₁]; split_ifs with h; exacts [h, (hhit (by decide)).resolve_left h]
    have hx₂ : x₂ ∈ S := by
      dsimp [x₂]; split_ifs with h; exacts [h, (hhit (by decide)).resolve_left h]
    have hsub : ({x₀, x₁, x₂} : Finset (Fin 6)) ⊆ S := Finset.insert_subset_iff.mpr
      ⟨hx₀, Finset.insert_subset_iff.mpr ⟨hx₁, Finset.singleton_subset_iff.mpr hx₂⟩⟩
    exact (by dsimp [x₀, x₁, x₂]; split_ifs <;> decide :
      ({x₀, x₁, x₂} : Finset (Fin 6)).card = 3) ▸ Finset.card_le_card hsub
  have hvs : chromaticVertexStability (cycleGraph 6) = 3 := le_antisymm hvs_le hvs_ge
  exact ⟨hmax, hchi, hvs,
    (chromaticVertexStability_eq_indepChromaticVertexStability_of_maxDegree_le_two
      (by rw [hchi, hmax]; rfl) hmax.le).symm.trans hvs⟩

end Witnesses

end Papers.arxiv_2108_12994

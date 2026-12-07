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

public import PaperLib.Combinatorics.SimpleGraph.Schrijver.Chromatic
public import Papers.arxiv_2108_12994.Defs

import PaperLib.Combinatorics.SimpleGraph.Brooks
import PaperLib.Combinatorics.SimpleGraph.EdgeCritical
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Petersen Graph Stability, Brooks Equality, and Maximum-Degree Stabilizing Vertices

Evaluations of $\Delta(P)$, $\mathrm{vs}_\chi(P)$, and $\mathrm{ivs}_\chi(P)$ on the Petersen
graph $P = \mathrm{KG}(5, 2)$, together with the connected Brooks-equality classification
(`\label{lemma:brooks}`) and the maximum-degree single-vertex-stabilizing lemma
(`\label{lemma:delta}`) and $P_3$ uniqueness remark from Sections 1 and 2 of Saieed Akbari, Arash
Beikmohammadi, Sandi Klavžar, and Nazanin Movarraei, *On the chromatic vertex stability number of
graphs* (`arXiv:2108.12994v2`).

## Main declarations

- **Petersen graph benchmark (`KG(5, 2)`)**:
  `maxDegree_kneserGraph_fin_five_two`,
  `chromaticVertexStability_kneserGraph_fin_five_two`,
  `indepChromaticVertexStability_kneserGraph_fin_five_two`.
- **Brooks equality classification (`\label{lemma:brooks}`)**:
  `nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two`,
  `connected_iso_completeGraph_of_chromaticNumber_eq_maxDegree_add_one`,
  `connected_iso_cycleGraph_of_chromaticNumber_eq_maxDegree_add_one`,
  `connected_chromaticNumber_eq_maxDegree_add_one`.
- **Maximum-degree stabilizing vertices and $P_3$ uniqueness (`\label{lemma:delta}`)**:
  `degree_eq_maxDegree_of_adj_not_isChromaticVertexStabilizing`,
  `exists_degree_eq_maxDegree_and_chromaticNumber_induce_compl_eq`,
  `chromaticVertexStability_pathGraph_three`,
  `iso_pathGraph_three_of_chromaticNumber_eq_two_of_maxDegree_eq_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.12994v2`):
- Section 1 (`main.tex` line 99), Petersen graph $\mathrm{vs}_\chi(P) = 3$:
  `maxDegree_kneserGraph_fin_five_two`,
  `chromaticVertexStability_kneserGraph_fin_five_two`,
  `indepChromaticVertexStability_kneserGraph_fin_five_two`.
- Section 2 (`\label{lemma:brooks}`, `main.tex` lines 120–122):
  `connected_iso_completeGraph_of_chromaticNumber_eq_maxDegree_add_one`,
  `connected_iso_cycleGraph_of_chromaticNumber_eq_maxDegree_add_one`,
  `connected_chromaticNumber_eq_maxDegree_add_one`.
- Section 2 (`\label{lemma:delta}` and inline notes, `main.tex` lines 126–142):
  `degree_eq_maxDegree_of_adj_not_isChromaticVertexStabilizing`,
  `exists_degree_eq_maxDegree_and_chromaticNumber_induce_compl_eq`,
  `chromaticVertexStability_pathGraph_three`,
  `iso_pathGraph_three_of_chromaticNumber_eq_two_of_maxDegree_eq_two`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2108_12994

open SimpleGraph

section PetersenBenchmark

private lemma colorable_one_iff_eq_bot {V : Type*} {G : SimpleGraph V} :
    G.Colorable 1 ↔ G = ⊥ := by
  refine ⟨fun ⟨C⟩ ↦ ?_, fun h ↦ h ▸ ⟨Coloring.mk (fun _ ↦ 0) fun h' ↦ False.elim h'⟩⟩
  ext u v
  simp only [bot_adj, iff_false]
  exact fun huv ↦ C.valid huv (Subsingleton.elim (C u) (C v))

private lemma colorable_of_chromaticNumber_add_one_eq {U : Type*} {H : SimpleGraph U} {k : ℕ}
    (h : H.chromaticNumber + 1 = k) : H.Colorable (k - 1) := by
  cases hc : H.chromaticNumber with
  | top => rw [hc] at h; exact absurd h (ENat.top_ne_natCast k)
  | coe m =>
    rw [hc] at h
    have hm : m + 1 = k := by exact_mod_cast h
    exact ((chromaticNumber_le_iff_colorable (n := m)).mp hc.le).mono (by omega)

private lemma one_le_chromaticNumber_of_nonempty {U : Type*} [Nonempty U] (H : SimpleGraph U) :
    (1 : ℕ∞) ≤ H.chromaticNumber := by
  obtain ⟨v₀⟩ := ‹Nonempty U›
  cases hc : H.chromaticNumber with
  | top => exact le_top
  | coe m =>
    rcases m with _ | m
    · exact False.elim ((colorable_zero_iff.mp
        ((chromaticNumber_le_iff_colorable (n := 0)).mp hc.le)).false v₀)
    · exact_mod_cast Nat.succ_pos m

/-- The Petersen graph `kneserGraph (Fin 5) 2` has maximum degree `3`. -/
theorem maxDegree_kneserGraph_fin_five_two : (kneserGraph (Fin 5) 2).maxDegree = 3 := by
  have hne : Nonempty {s : Finset (Fin 5) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩
  have hreg : (kneserGraph (Fin 5) 2).IsRegularOfDegree 3 := fun v ↦ by
    have hbij : Finset.card ((kneserGraph (Fin 5) 2).neighborFinset v) =
        Finset.card (v.1ᶜ.powersetCard 2) := by
      refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun s hs ↦ ?_)
      · rw [Finset.mem_powersetCard, Finset.subset_compl_iff_disjoint_right]
        exact ⟨((mem_neighborFinset _ v u).mp hu).2.symm, u.2⟩
      · obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
        have hdisj : Disjoint v.1 s := Finset.subset_compl_iff_disjoint_left.mp hsub
        exact ⟨⟨s, hcard⟩, (mem_neighborFinset _ v ⟨s, hcard⟩).mpr
          ((kneserGraph_adj_iff_disjoint (by omega) v ⟨s, hcard⟩).mpr hdisj), rfl⟩
    rw [← card_neighborFinset_eq_degree, hbij, Finset.card_powersetCard, Finset.card_compl,
      Fintype.card_fin, v.2]
    decide
  exact hreg.maxDegree_eq

private lemma pair_eq_of_mem_of_mem {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.card = 2)
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : s = {x, y} :=
  (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩)
    (by rw [hs, Finset.card_pair hxy])).symm

private lemma other_elem_of_mem_not_disjoint {s t : Finset (Fin 5)} {x a : Fin 5}
    (hs_eq : s = {x, a}) (hnd : ¬ Disjoint t s) (hxt : x ∉ t) : a ∈ t := by
  obtain ⟨z, hzt, hzs⟩ := Finset.not_disjoint_iff.mp hnd
  rw [hs_eq] at hzs
  exact (Finset.mem_insert.mp hzs).elim (fun hzx ↦ absurd (hzx ▸ hzt) hxt)
    (fun hza ↦ Finset.mem_singleton.mp hza ▸ hzt)

private lemma exists_center_of_isIndepSet_card_four_kneserGraph_fin_five_two
    {I : Finset {s : Finset (Fin 5) // s.card = 2}}
    (hI : (kneserGraph (Fin 5) 2).IsIndepSet (I : Set {s : Finset (Fin 5) // s.card = 2}))
    (hcard : I.card = 4) : ∃ x : Fin 5, ∀ v ∈ I, x ∈ v.1 := by
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hndisj : ¬ Disjoint u.1 v.1 := fun hd ↦
    hI hu hv huv ((kneserGraph_adj_iff_disjoint (by omega) u v).mpr hd)
  obtain ⟨x, hxu, hxv⟩ := Finset.not_disjoint_iff.mp hndisj
  by_contra hno; push Not at hno
  obtain ⟨w, hw, hxw⟩ := hno x
  have hex_other : ∀ z : {s : Finset (Fin 5) // s.card = 2}, x ∈ z.1 →
      ∃ q : Fin 5, q ≠ x ∧ z.1 = {x, q} := fun z hxz ↦ by
    obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp z.2
    rw [heq] at hxz
    exact (Finset.mem_insert.mp hxz).elim (fun h ↦ ⟨q, h ▸ hpq.symm, h ▸ heq⟩) fun h ↦
      ⟨p, Finset.mem_singleton.mp h ▸ hpq, by rw [heq, Finset.mem_singleton.mp h, Finset.pair_comm]⟩
  obtain ⟨a, hax, hau_eq⟩ := hex_other u hxu
  obtain ⟨b, hbx, hbv_eq⟩ := hex_other v hxv
  have hab : a ≠ b := fun hEq ↦ huv (Subtype.ext (by rw [hau_eq, hbv_eq, hEq]))
  have haw : a ∈ w.1 := other_elem_of_mem_not_disjoint hau_eq
    (fun hd ↦ hI hw hu (fun hEq ↦ hxw (hEq ▸ hxu))
      ((kneserGraph_adj_iff_disjoint (by omega) w u).mpr hd)) hxw
  have hbw : b ∈ w.1 := other_elem_of_mem_not_disjoint hbv_eq
    (fun hd ↦ hI hw hv (fun hEq ↦ hxw (hEq ▸ hxv))
      ((kneserGraph_adj_iff_disjoint (by omega) w v).mpr hd)) hxw
  have hw_eq : w.1 = {a, b} := pair_eq_of_mem_of_mem w.2 haw hbw hab
  have hsub : I ⊆ ({u, v, w} : Finset {s : Finset (Fin 5) // s.card = 2}) := by
    intro t ht
    by_cases htu : t = u; · simp [htu]
    by_cases htv : t = v; · simp [htv]
    by_cases htw : t = w; · simp [htw]
    by_cases hxt : x ∈ t.1
    · have htw_nd : ¬ Disjoint t.1 w.1 := fun hd ↦
        hI ht hw htw ((kneserGraph_adj_iff_disjoint (by omega) t w).mpr hd)
      obtain ⟨c, hct, hcw⟩ := Finset.not_disjoint_iff.mp htw_nd
      rw [hw_eq] at hcw
      rcases Finset.mem_insert.mp hcw with rfl | hcb
      · exact absurd (Subtype.ext ((pair_eq_of_mem_of_mem t.2 hxt hct hax.symm).trans
          hau_eq.symm)) htu
      · rw [Finset.mem_singleton.mp hcb] at hct
        exact absurd (Subtype.ext ((pair_eq_of_mem_of_mem t.2 hxt hct hbx.symm).trans
          hbv_eq.symm)) htv
    · have hat : a ∈ t.1 := other_elem_of_mem_not_disjoint hau_eq
        (fun hd ↦ hI ht hu htu ((kneserGraph_adj_iff_disjoint (by omega) t u).mpr hd)) hxt
      have hbt : b ∈ t.1 := other_elem_of_mem_not_disjoint hbv_eq
        (fun hd ↦ hI ht hv htv ((kneserGraph_adj_iff_disjoint (by omega) t v).mpr hd)) hxt
      exact absurd (Subtype.ext ((pair_eq_of_mem_of_mem t.2 hat hbt hab).trans hw_eq.symm)) htw
  have hle3 : I.card ≤ 3 := (Finset.card_le_card hsub).trans Finset.card_le_three
  omega

private lemma indepChromaticVertexStability_kneserGraph_fin_five_two_le :
    indepChromaticVertexStability (kneserGraph (Fin 5) 2) ≤ 3 := by
  let S : Finset {s : Finset (Fin 5) // s.card = 2} :=
    Finset.univ.filter fun v ↦ v.1 ⊆ ({2, 3, 4} : Finset (Fin 5))
  have hScard : S.card = 3 := by
    have hbij : S.card = (({2, 3, 4} : Finset (Fin 5)).powersetCard 2).card :=
      Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hv).2, v.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun s hs ↦ ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hs).1⟩, rfl⟩)
    rw [hbij, Finset.card_powersetCard]; decide
  have hSindep : (kneserGraph (Fin 5) 2).IsIndepSet
      (S : Set {s : Finset (Fin 5) // s.card = 2}) := by
    intro u hu v hv _ hadj
    have hunion : (u.1 ∪ v.1).card = 4 := by rw [Finset.card_union_of_disjoint hadj.2, u.2, v.2]
    have hle := Finset.card_le_card
      (Finset.union_subset (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
    have hc3 : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
    omega
  let T : Set {s : Finset (Fin 5) // s.card = 2} := (S : Set {s : Finset (Fin 5) // s.card = 2})ᶜ
  have hcol : ((kneserGraph (Fin 5) 2).induce T).Colorable 2 := by
    refine ⟨Coloring.mk (fun u ↦ if (0 : Fin 5) ∈ u.1.1 then 0 else 1) ?_⟩
    intro u v huv hEq
    have hdisj : Disjoint u.1.1 v.1.1 := huv.2
    by_cases h0u : (0 : Fin 5) ∈ u.1.1 <;> by_cases h0v : (0 : Fin 5) ∈ v.1.1
    · exact Finset.disjoint_left.mp hdisj h0u h0v
    · simp [h0u, h0v] at hEq
    · simp [h0u, h0v] at hEq
    · have h1_mem : ∀ w : T, (0 : Fin 5) ∉ w.1.1 → (1 : Fin 5) ∈ w.1.1 := fun w h0w ↦ by
        have hw_notS : ¬ w.1.1 ⊆ ({2, 3, 4} : Finset (Fin 5)) := fun hsub ↦
          w.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
        obtain ⟨x, hxw, hx_not⟩ := Finset.not_subset.mp hw_notS
        have hx1 : x = 1 := by
          fin_cases x
          · exact absurd hxw h0w
          · rfl
          · exact absurd (by decide) hx_not
          · exact absurd (by decide) hx_not
          · exact absurd (by decide) hx_not
        exact hx1 ▸ hxw
      exact Finset.disjoint_left.mp hdisj (h1_mem u h0u) (h1_mem v h0v)
  have hchi3 : (kneserGraph (Fin 5) 2).chromaticNumber = (3 : ℕ) :=
    chromaticNumber_kneserGraph_fin_five_two
  exact hScard ▸ indepChromaticVertexStability_le_card_of_colorable hchi3 (by omega) hSindep hcol

/-- The Petersen graph `kneserGraph (Fin 5) 2` has chromatic vertex stability `3`. -/
theorem chromaticVertexStability_kneserGraph_fin_five_two :
    chromaticVertexStability (kneserGraph (Fin 5) 2) = 3 := by
  refine le_antisymm
    ((chromaticVertexStability_le_indepChromaticVertexStability _).trans
      indepChromaticVertexStability_kneserGraph_fin_five_two_le) ?_
  by_contra hlt; push Not at hlt
  have hne : Nonempty {s : Finset (Fin 5) // s.card = 2} := ⟨⟨{0, 1}, by decide⟩⟩
  obtain ⟨S, hScard, hS⟩ := exists_finset_isChromaticVertexStabilizing_card_eq
    (kneserGraph (Fin 5) 2)
  have hS_le : S.card ≤ 2 := by omega
  have hchi3 : (kneserGraph (Fin 5) 2).chromaticNumber = (3 : ℕ) :=
    chromaticNumber_kneserGraph_fin_five_two
  let T : Set {s : Finset (Fin 5) // s.card = 2} := (S : Set {s : Finset (Fin 5) // s.card = 2})ᶜ
  obtain ⟨C⟩ : ((kneserGraph (Fin 5) 2).induce T).Colorable 2 :=
    colorable_of_chromaticNumber_add_one_eq
      ((isChromaticVertexStabilizing_iff.mp hS).trans hchi3)
  let A : Finset {s : Finset (Fin 5) // s.card = 2} :=
    (Finset.univ.filter fun u : T ↦ C u = 0).map ⟨Subtype.val, Subtype.val_injective⟩
  let B : Finset {s : Finset (Fin 5) // s.card = 2} :=
    (Finset.univ.filter fun u : T ↦ C u = 1).map ⟨Subtype.val, Subtype.val_injective⟩
  have h01_ne : (0 : Fin 2) ≠ 1 := by decide
  have hdisjAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun w hwA hwB ↦ ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hwA
    obtain ⟨v, hv, huv⟩ := Finset.mem_map.mp hwB
    cases Subtype.ext huv.symm
    exact h01_ne ((Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2)
  have hcardV : Fintype.card {s : Finset (Fin 5) // s.card = 2} = 10 := by
    rw [card_finset_card_eq, Fintype.card_fin]; decide
  have hcardCompl : Fintype.card T = 10 - S.card := by
    rw [← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl, Finset.toFinset_coe, hcardV]
  have hsumAB : A.card + B.card = Fintype.card T := by
    simp only [A, B, Finset.card_map]
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ h01_ne (h0.symm.trans h1))]
    have huniv : (Finset.univ.filter fun u : T ↦ C u = 0) ∪
        (Finset.univ.filter fun u : T ↦ C u = 1) = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      match C u with
      | ⟨0, _⟩ => exact Or.inl rfl
      | ⟨1, _⟩ => exact Or.inr rfl
    rw [huniv, Finset.card_univ]
  have hIndep_of_color (c : Fin 2) : (kneserGraph (Fin 5) 2).IsIndepSet
      (((Finset.univ.filter fun u : T ↦ C u = c).map ⟨Subtype.val, Subtype.val_injective⟩ :
        Finset _) : Set _) := by
    intro x hx y hy _ hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact C.valid hadj ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
  have hAle4 : A.card ≤ 4 :=
    indepNum_kneserGraph_fin_five_two ▸ (hIndep_of_color 0).card_le_indepNum
  have hBle4 : B.card ≤ 4 :=
    indepNum_kneserGraph_fin_five_two ▸ (hIndep_of_color 1).card_le_indepNum
  have hAcard : A.card = 4 := by omega
  have hBcard : B.card = 4 := by omega
  obtain ⟨x, hxA⟩ := exists_center_of_isIndepSet_card_four_kneserGraph_fin_five_two
    (hIndep_of_color 0) hAcard
  obtain ⟨y, hyB⟩ := exists_center_of_isIndepSet_card_four_kneserGraph_fin_five_two
    (hIndep_of_color 1) hBcard
  let star (z : Fin 5) : Finset {s : Finset (Fin 5) // s.card = 2} :=
    Finset.univ.filter fun v ↦ z ∈ v.1
  have hstar_le (z : Fin 5) : (star z).card ≤ 4 := by
    have hinj : Set.InjOn (fun v : {s : Finset (Fin 5) // s.card = 2} ↦ v.1.erase z)
        (star z : Set {s : Finset (Fin 5) // s.card = 2}) := fun v₁ hv₁ v₂ hv₂ hEq ↦ by
      dsimp only at hEq
      have h1 := Finset.insert_erase (Finset.mem_filter.mp hv₁).2
      have h2 := Finset.insert_erase (Finset.mem_filter.mp hv₂).2
      exact Subtype.ext (by rw [← h1, ← h2, hEq])
    have himg : ∀ v ∈ star z, v.1.erase z ∈ (Finset.univ.erase z).powersetCard 1 := fun v hv ↦
      Finset.mem_powersetCard.mpr
        ⟨fun w hw ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, Finset.mem_univ w⟩,
          by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hv).2, v.2]⟩
    calc (star z).card
        ≤ ((Finset.univ.erase z).powersetCard 1).card := Finset.card_le_card_of_injOn _ himg hinj
      _ = 4 := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ z),
          Finset.card_univ, Fintype.card_fin]; decide
  have hAeq : A = star x := Finset.eq_of_subset_of_card_le
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA v hv⟩)
    ((hstar_le x).trans hAcard.symm.le)
  have hBeq : B = star y := Finset.eq_of_subset_of_card_le
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB v hv⟩)
    ((hstar_le y).trans hBcard.symm.le)
  by_cases hxy : x = y
  · subst hxy
    have hAA : Disjoint A A := by rwa [hBeq, ← hAeq] at hdisjAB
    have hemp : A = ∅ := Disjoint.eq_bot_of_self hAA
    rw [hemp] at hAcard; exact absurd hAcard (by decide)
  · let p : {s : Finset (Fin 5) // s.card = 2} := ⟨{x, y}, Finset.card_pair hxy⟩
    have hpA : p ∈ A := by
      rw [hAeq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self x {y}⟩
    have hpB : p ∈ B := by
      rw [hBeq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self y)⟩
    exact Finset.disjoint_left.mp hdisjAB hpA hpB

/-- The Petersen graph `kneserGraph (Fin 5) 2` has independent chromatic vertex stability `3`. -/
theorem indepChromaticVertexStability_kneserGraph_fin_five_two :
    indepChromaticVertexStability (kneserGraph (Fin 5) 2) = 3 :=
  le_antisymm indepChromaticVertexStability_kneserGraph_fin_five_two_le
    (chromaticVertexStability_kneserGraph_fin_five_two ▸
      chromaticVertexStability_le_indepChromaticVertexStability _)

end PetersenBenchmark

/-! ### 4. Section 2 Brooks Equality and Maximum-Degree Stabilizing Vertices -/

section Section2Lemmas

variable {V : Type*}

private lemma exists_adj_mem_notMem_of_walk {G : SimpleGraph V} {S : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) : ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ hadj _ ih =>
    by_cases hv : v ∈ S
    · exact ih hv hb
    · exact ⟨u, ha, v, hv, hadj⟩

private lemma iso_completeGraph_of_isNClique_maxDegree_add_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) {S : Finset V}
    (hS : G.IsNClique (G.maxDegree + 1) S) :
    Nonempty (G ≃g completeGraph (Fin (G.maxDegree + 1))) := by
  classical
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hS.2]; omega)
  have hnbr : ∀ u ∈ S, G.neighborFinset u = S.erase u := fun u hu ↦
    (Finset.eq_of_subset_of_card_le
      (fun w hw ↦ (mem_neighborFinset G u w).mpr
        (hS.1 hu (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1.symm))
      (by
        rw [card_neighborFinset_eq_degree, Finset.card_erase_of_mem hu, hS.2]
        simpa using G.degree_le_maxDegree u)).symm
  have hSuniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun z ↦ by
    by_contra hz
    obtain ⟨u₀, hu₀⟩ := hSne
    obtain ⟨p⟩ := hconn u₀ z
    obtain ⟨x, hxS, y, hyS, hxy⟩ := exists_adj_mem_notMem_of_walk (S := (S : Set V)) p hu₀ hz
    exact hyS (Finset.mem_of_mem_erase (hnbr x hxS ▸ (mem_neighborFinset G x y).mpr hxy))
  have hcard : Fintype.card V = G.maxDegree + 1 := by
    rw [← Finset.card_univ, ← hSuniv, hS.2]
  let e : V ≃ Fin (G.maxDegree + 1) := Fintype.equivFinOfCardEq hcard
  refine ⟨{ toEquiv := e, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change e a ≠ e b ↔ G.Adj a b
  exact ⟨fun hne ↦ hS.1 (hSuniv ▸ Finset.mem_univ a) (hSuniv ▸ Finset.mem_univ b)
    (fun hab ↦ hne (congrArg e hab)), fun hab ↦ e.injective.ne hab.ne⟩

/-- Brooks equality (`Δ ≠ 2`): a finite connected simple graph with
`G.chromaticNumber = G.maxDegree + 1` and `G.maxDegree ≠ 2` is isomorphic to
`completeGraph (Fin (G.maxDegree + 1))`. -/
theorem connected_iso_completeGraph_of_chromaticNumber_eq_maxDegree_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hchi : G.chromaticNumber = G.maxDegree + 1) (hdeg : G.maxDegree ≠ 2) :
    Nonempty (G ≃g completeGraph (Fin (G.maxDegree + 1))) := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain hk0 | hk1 | hk3 : G.maxDegree = 0 ∨ G.maxDegree = 1 ∨ 3 ≤ G.maxDegree := by omega
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    refine iso_completeGraph_of_isNClique_maxDegree_add_one (S := {v₀}) hconn ?_
    rw [hk0]; exact ⟨by simp [IsClique], Finset.card_singleton v₀⟩
  · obtain ⟨u, hu⟩ := G.exists_maximal_degree_vertex
    have hpos : 0 < (G.neighborFinset u).card := by
      rw [card_neighborFinset_eq_degree, hu.symm.trans hk1]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have huv : G.Adj u v := (mem_neighborFinset G u v).mp hv
    refine iso_completeGraph_of_isNClique_maxDegree_add_one (S := {u, v}) hconn ?_
    rw [hk1]
    refine ⟨fun a ha b hb hab ↦ ?_, Finset.card_pair huv.ne⟩
    rcases Finset.mem_insert.mp ha with rfl | ha' <;>
      rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact absurd rfl hab
    · exact Finset.mem_singleton.mp hb' ▸ huv
    · exact Finset.mem_singleton.mp ha' ▸ huv.symm
    · exact absurd ((Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm) hab
  · have hnot_cf : ¬ G.CliqueFree (G.maxDegree + 1) := fun hcf ↦ by
      have hcol := colorable_of_maxDegree_le_of_cliqueFree hk3 le_rfl hcf
      have hle : (G.maxDegree : ℕ∞) + 1 ≤ G.maxDegree := hchi ▸ hcol.chromaticNumber_le
      have hnat : G.maxDegree + 1 ≤ G.maxDegree := by exact_mod_cast hle
      omega
    unfold CliqueFree at hnot_cf; push Not at hnot_cf
    obtain ⟨S, hS⟩ := hnot_cf
    exact iso_completeGraph_of_isNClique_maxDegree_add_one hconn hS

/-- Every finite connected `2`-regular simple graph `G` has at least `3` vertices and is
isomorphic to `cycleGraph (Fintype.card V)`. -/
theorem nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree 2) :
    3 ≤ Fintype.card V ∧ Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  classical
  have hnot_acyc : ¬ G.IsAcyclic := fun hacyc ↦ by
    obtain ⟨v, _, hcard⟩ :=
      hacyc.isSubgraphDegenerate_one Set.univ Set.finite_univ ⟨hconn.nonempty.some, trivial⟩
    have hle : G.degree v ≤ 1 := by rw [← ncard_neighborSet]; simpa [neighborSet] using hcard
    have := hreg v; omega
  rw [isAcyclic_iff_forall_not_isCycle] at hnot_acyc; push Not at hnot_acyc
  obtain ⟨_, c, hc⟩ := hnot_acyc
  set m := c.length
  have hm3 : 3 ≤ m := hc.three_le_length
  have : NeZero m := ⟨by omega⟩
  let f : Fin m → V := fun i ↦ c.getVert (i.val + 1)
  have hf_inj : Function.Injective f := fun i j heq ↦ by
    have hlt : ∀ k : Fin m, k.val < c.support.tail.length := fun k ↦ by
      rw [List.length_tail, Walk.length_support]; omega
    have hget : ∀ k : Fin m, c.support.tail[k.val]'(hlt k) = f k := fun k ↦ by
      rw [List.getElem_tail, Walk.support_getElem_eq_getVert]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hc.support_nodup).mp
      ((hget i).trans (heq.trans (hget j).symm)))
  have hval_add : ∀ i : Fin m, (i + 1).val = if i.val + 1 = m then 0 else i.val + 1 := fun i ↦ by
    rw [Fin.val_add, Fin.val_one' m, Nat.mod_eq_of_lt (by omega : 1 < m)]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have hf_adj : ∀ i : Fin m, G.Adj (f i) (f (i + 1)) := fun i ↦ by
    by_cases hlast : i.val + 1 = m
    · have h0 : f i = c.getVert 0 := by
        simp only [f, hlast, m, Walk.getVert_length, Walk.getVert_zero]
      have h1 : f (i + 1) = c.getVert 1 := by simp only [f, hval_add i, hlast, ↓reduceIte, zero_add]
      rw [h0, h1]; exact c.adj_getVert_succ (by omega)
    · have h1 : (i + 1).val = i.val + 1 := by simp [hval_add i, hlast]
      simpa only [f, h1] using c.adj_getVert_succ (show i.val + 1 < c.length by omega)
  have hf_adj_prev : ∀ i : Fin m, G.Adj (f i) (f (i - 1)) := fun i ↦ by
    simpa only [sub_add_cancel] using (hf_adj (i - 1)).symm
  have hnbr : ∀ (i : Fin m) (w : V), G.Adj (f i) w → w = f (i + 1) ∨ w = f (i - 1) := by
    intro i w hadj
    have hab : f (i + 1) ≠ f (i - 1) := fun h ↦ by
      have hv := congrArg Fin.val (show i + 1 + 1 = i by rw [hf_inj h, sub_add_cancel])
      rw [hval_add (i + 1), hval_add i] at hv; split_ifs at hv <;> omega
    have hsub : ({f (i + 1), f (i - 1)} : Finset V) ⊆ G.neighborFinset (f i) := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (fun h ↦ h ▸ (mem_neighborFinset G _ _).mpr (hf_adj i))
        fun h ↦ Finset.mem_singleton.mp h ▸ (mem_neighborFinset G _ _).mpr (hf_adj_prev i)
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [card_neighborFinset_eq_degree, hreg (f i), Finset.card_pair hab])
    exact (Finset.mem_insert.mp (heq.symm ▸ (mem_neighborFinset G _ _).mpr hadj)).imp id
      Finset.mem_singleton.mp
  have hf_surj : Function.Surjective f := fun u ↦ by
    by_contra hu
    obtain ⟨p⟩ := hconn (f 0) u
    obtain ⟨_, ⟨i, rfl⟩, y, hy, hxy⟩ :=
      exists_adj_mem_notMem_of_walk (S := Set.range f) p ⟨0, rfl⟩ hu
    exact (hnbr i y hxy).elim (fun h ↦ hy ⟨i + 1, h.symm⟩) (fun h ↦ hy ⟨i - 1, h.symm⟩)
  let e : Fin m ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have hm_card : m = Fintype.card V := by simpa [Fintype.card_fin] using Fintype.card_congr e
  have hiso : Nonempty (cycleGraph m ≃g G) := by
    refine ⟨{ toEquiv := e, map_rel_iff' := fun {i j} ↦ ?_ }⟩
    change G.Adj (f i) (f j) ↔ (cycleGraph m).Adj i j
    refine ⟨fun hadj ↦ ?_, fun hcyc ↦ ?_⟩
    · rcases hnbr i (f j) hadj with hj1 | hj2
      · rw [hf_inj hj1]; exact TauCeti.cycleGraph_adj_add_one hm3 i
      · have hij : i = j + 1 := by rw [hf_inj hj2, sub_add_cancel]
        rw [hij]; exact (TauCeti.cycleGraph_adj_add_one hm3 j).symm
    · exact (TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc).elim
        (fun h ↦ h ▸ hf_adj i) (fun h ↦ h ▸ (hf_adj j).symm)
  obtain ⟨φ⟩ := hiso
  exact ⟨hm_card ▸ hm3, ⟨hm_card ▸ φ.symm⟩⟩

/-- Brooks equality (`Δ = 2`): a finite connected simple graph with
`G.chromaticNumber = G.maxDegree + 1` and `G.maxDegree = 2` is isomorphic to an odd cycle
`cycleGraph n` (`n ≥ 3`). -/
theorem connected_iso_cycleGraph_of_chromaticNumber_eq_maxDegree_add_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hchi : G.chromaticNumber = G.maxDegree + 1) (hdeg : G.maxDegree = 2) :
    ∃ n : ℕ, Odd n ∧ 3 ≤ n ∧ Nonempty (G ≃g cycleGraph n) := by
  classical
  have hnc2 : ¬ G.Colorable 2 := fun hcol ↦ by
    have hchi3 : G.chromaticNumber = 3 := by rw [hchi, hdeg]; rfl
    exact absurd (hchi3 ▸ hcol.chromaticNumber_le : (3 : ℕ∞) ≤ 2) (by decide)
  have hdeg_le : ∀ v, G.degree v ≤ 2 := fun v ↦ hdeg ▸ G.degree_le_maxDegree v
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ le_antisymm (hdeg_le v) <| by
    by_contra hlt; push Not at hlt
    exact hnc2 (colorable_of_connected_of_exists_degree_lt hconn hdeg_le ⟨v, hlt⟩)
  have hodd : Odd (Fintype.card V) := Nat.not_even_iff_odd.mp fun heven ↦
    hnc2 <| colorable_two_of_forall_degree_le_two_of_even_twoRegular hdeg_le fun C _ ↦ by
      have huniv : C.supp = Set.univ := Set.ext fun v ↦ ⟨fun _ ↦ trivial, fun _ ↦ by
        obtain ⟨w, hw⟩ := C.nonempty_supp
        exact (ConnectedComponent.eq.mpr (hconn v w)).trans hw⟩
      simpa [huniv] using heven
  obtain ⟨hn3, hiso⟩ := nonempty_iso_cycleGraph_of_connected_of_isRegularOfDegree_two hconn hreg
  exact ⟨Fintype.card V, hodd, hn3, hiso⟩

/-- Combined Brooks equality classification: if `G` is a finite connected simple graph with
`G.chromaticNumber = G.maxDegree + 1`, then `G ≃g completeGraph (Fin (G.maxDegree + 1))` when
`G.maxDegree ≠ 2`, and `G ≃g cycleGraph n` for some odd `n ≥ 3` when `G.maxDegree = 2`. -/
theorem connected_chromaticNumber_eq_maxDegree_add_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hchi : G.chromaticNumber = G.maxDegree + 1) :
    (G.maxDegree ≠ 2 → Nonempty (G ≃g completeGraph (Fin (G.maxDegree + 1)))) ∧
      (G.maxDegree = 2 → ∃ n : ℕ, Odd n ∧ 3 ≤ n ∧ Nonempty (G ≃g cycleGraph n)) :=
  ⟨connected_iso_completeGraph_of_chromaticNumber_eq_maxDegree_add_one hconn hchi,
    connected_iso_cycleGraph_of_chromaticNumber_eq_maxDegree_add_one hconn hchi⟩

/-- Boundary-vertex degree property: in a finite graph `G` with `G.chromaticNumber = G.maxDegree`,
every single-vertex-stabilizing vertex `x` adjacent to a non-stabilizing vertex `y` has maximum
degree `G.degree x = G.maxDegree`. -/
theorem degree_eq_maxDegree_of_adj_not_isChromaticVertexStabilizing [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V}
    (hchi : G.chromaticNumber = G.maxDegree) (hx : IsChromaticVertexStabilizing G {x})
    (hxy : G.Adj x y) (hy : ¬ IsChromaticVertexStabilizing G {y}) :
    G.degree x = G.maxDegree := by
  classical
  set Δ := G.maxDegree
  have hΔ2 : 2 ≤ Δ := by
    exact_mod_cast (hchi ▸ two_le_chromaticNumber_of_adj hxy : (2 : ℕ∞) ≤ (Δ : ℕ))
  obtain ⟨c⟩ : (G.induce ({x}ᶜ : Set V)).Colorable (Δ - 1) :=
    colorable_of_chromaticNumber_add_one_eq
      ((isChromaticVertexStabilizing_iff.mp hx).trans hchi)
  let φ : {u : V // u ∈ G.neighborFinset x} → Fin (Δ - 1) :=
    fun u ↦ c ⟨u.1, ((mem_neighborFinset G x u.1).mp u.2).ne'⟩
  have hφ_surj : Function.Surjective φ := fun col ↦ by
    by_contra hmiss; push Not at hmiss
    have hGcol : G.Colorable (Δ - 1) :=
      ⟨Coloring.mk (fun w ↦ if hw : w = x then col else c ⟨w, hw⟩) fun {a b} hab ↦ by
        by_cases ha : a = x <;> by_cases hb : b = x
        · exact absurd (ha.trans hb.symm) hab.ne
        · simp only [ha, hb, ↓reduceDIte]
          exact (hmiss ⟨b, (mem_neighborFinset G x b).mpr (ha ▸ hab)⟩).symm
        · simp only [ha, hb, ↓reduceDIte]
          exact hmiss ⟨a, (mem_neighborFinset G x a).mpr (hb ▸ hab.symm)⟩
        · simp only [ha, hb, ↓reduceDIte]; exact c.valid hab⟩
    have hnat : Δ ≤ Δ - 1 := by exact_mod_cast (hchi ▸ hGcol.chromaticNumber_le : (Δ : ℕ∞) ≤ _)
    omega
  have hcard_nbr : Fintype.card {u : V // u ∈ G.neighborFinset x} = G.degree x := by
    rw [Fintype.card_coe, card_neighborFinset_eq_degree]
  have hdeg_ge : Δ - 1 ≤ G.degree x := by
    have hc := Fintype.card_le_of_surjective φ hφ_surj
    rwa [Fintype.card_fin, hcard_nbr] at hc
  have hdeg_le : G.degree x ≤ Δ := G.degree_le_maxDegree x
  by_contra hne_max
  have hdeg_eq : G.degree x = Δ - 1 := by omega
  have hφ_inj : Function.Injective φ :=
    ((Fintype.bijective_iff_surjective_and_card φ).mpr
      ⟨hφ_surj, by rw [hcard_nbr, hdeg_eq, Fintype.card_fin]⟩).1
  have hy_nbr : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
  have hycol : (G.induce ({y}ᶜ : Set V)).Colorable (Δ - 1) :=
    ⟨Coloring.mk (fun w ↦ if hw : w.1 = x then φ ⟨y, hy_nbr⟩ else c ⟨w.1, hw⟩) fun {a b} hab ↦ by
      have hab' : G.Adj a.1 b.1 := hab
      by_cases ha : a.1 = x <;> by_cases hb : b.1 = x
      · exact absurd (ha.trans hb.symm) hab'.ne
      · simp only [ha, hb, ↓reduceDIte]
        exact fun hEq ↦ b.2 (congrArg Subtype.val
          (hφ_inj (a₁ := ⟨y, hy_nbr⟩) (a₂ := ⟨b.1, (mem_neighborFinset G x b.1).mpr (ha ▸ hab')⟩)
            hEq).symm)
      · simp only [ha, hb, ↓reduceDIte]
        exact fun hEq ↦ a.2 (congrArg Subtype.val
          (hφ_inj (a₁ := ⟨a.1, (mem_neighborFinset G x a.1).mpr (hb ▸ hab'.symm)⟩)
            (a₂ := ⟨y, hy_nbr⟩) hEq))
      · simp only [ha, hb, ↓reduceDIte]; exact c.valid hab'⟩
  exact hy ((isIndepChromaticVertexStabilizing_iff_colorable hchi (by omega)
    (by simp [isIndepSet_iff])).mpr hycol).isChromaticVertexStabilizing

/-- Maximum-degree stabilizing vertex existence: every finite connected simple graph `G` with
`G.chromaticNumber = G.maxDegree` and `chromaticVertexStability G = 1` contains a vertex `v` of
maximum degree `G.degree v = G.maxDegree` such that
`(G.induce ({v}ᶜ : Set V)).chromaticNumber = (G.maxDegree - 1 : ℕ)`. -/
theorem exists_degree_eq_maxDegree_and_chromaticNumber_induce_compl_eq [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hchi : G.chromaticNumber = G.maxDegree) (hvs : chromaticVertexStability G = 1) :
    ∃ v : V, G.degree v = G.maxDegree ∧
      (G.induce ({v}ᶜ : Set V)).chromaticNumber = (G.maxDegree - 1 : ℕ) := by
  have : Nonempty V := hconn.nonempty
  have hΔ1 : 1 ≤ G.maxDegree := by
    exact_mod_cast (hchi ▸ one_le_chromaticNumber_of_nonempty G : (1 : ℕ∞) ≤ (G.maxDegree : ℕ))
  have hstab_imp (v : V) (hv : IsChromaticVertexStabilizing G {v}) :
      (G.induce ({v}ᶜ : Set V)).chromaticNumber = (G.maxDegree - 1 : ℕ) := by
    rw [isChromaticVertexStabilizing_iff, hchi] at hv
    cases hc : (G.induce ({v}ᶜ : Set V)).chromaticNumber with
    | top => rw [hc] at hv; exact absurd hv (ENat.top_ne_natCast _)
    | coe m =>
      rw [hc] at hv; have hm : m + 1 = G.maxDegree := by exact_mod_cast hv
      exact_mod_cast (by omega : m = G.maxDegree - 1)
  obtain ⟨S₀, hS₀card, hS₀⟩ := exists_finset_isChromaticVertexStabilizing_card_eq G
  obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp (hS₀card.trans hvs)
  rw [Finset.coe_singleton] at hS₀
  by_cases hall : ∀ v : V, IsChromaticVertexStabilizing G {v}
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    exact ⟨v, hv.symm, hstab_imp v (hall v)⟩
  · push Not at hall; obtain ⟨w, hw⟩ := hall; obtain ⟨p⟩ := hconn u₀ w
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_adj_mem_notMem_of_walk
      (S := {v : V | IsChromaticVertexStabilizing G {v}}) p hS₀ hw
    exact ⟨x, degree_eq_maxDegree_of_adj_not_isChromaticVertexStabilizing hchi hx hxy hy,
      hstab_imp x hx⟩

/-- The `3`-vertex path graph `pathGraph 3` has chromatic vertex stability `1`. -/
theorem chromaticVertexStability_pathGraph_three : chromaticVertexStability (pathGraph 3) = 1 := by
  refine le_antisymm ?_ (chromaticVertexStability_pos (pathGraph 3))
  have hchi : (pathGraph 3).chromaticNumber = (2 : ℕ) := chromaticNumber_pathGraph 3 (by omega)
  have hcol : ((pathGraph 3).induce (({(1 : Fin 3)} : Finset (Fin 3)) : Set (Fin 3))ᶜ).Colorable
      (2 - 1) := ⟨Coloring.mk (fun _ ↦ 0) fun {x y} hab ↦ by
    have hab' : (pathGraph 3).Adj x.1 y.1 := hab
    have hx1 : x.1 ≠ 1 := fun h ↦ x.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))
    have hy1 : y.1 ≠ 1 := fun h ↦ y.2 (Finset.mem_coe.mpr (Finset.mem_singleton.mpr h))
    rcases x with ⟨a, _⟩; rcases y with ⟨b, _⟩
    fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj]⟩
  simpa using chromaticVertexStability_le_card_of_colorable hchi (by omega) hcol

/-- Uniqueness of `P₃` at `χ = Δ = 2` and `vs_χ = 1`: every finite connected simple graph `G` with
`G.chromaticNumber = 2`, `G.maxDegree = 2`, and `chromaticVertexStability G = 1` is isomorphic to
`pathGraph 3`. -/
theorem iso_pathGraph_three_of_chromaticNumber_eq_two_of_maxDegree_eq_two [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hchi : G.chromaticNumber = 2) (hdeg : G.maxDegree = 2)
    (hvs : chromaticVertexStability G = 1) :
    Nonempty (G ≃g pathGraph 3) := by
  classical
  obtain ⟨v, hv_deg, hv_chi⟩ := exists_degree_eq_maxDegree_and_chromaticNumber_induce_compl_eq
    hconn (by rw [hchi, hdeg]; rfl) hvs
  rw [hdeg] at hv_deg hv_chi
  have hv_bot : G.induce ({v}ᶜ : Set V) = ⊥ :=
    colorable_one_iff_eq_bot.mp ((chromaticNumber_le_iff_colorable (n := 1)).mp hv_chi.le)
  have hno_adj_compl (x y : V) (hx : x ≠ v) (hy : y ≠ v) (hxy : G.Adj x y) : False := by
    have hadj_ind : (G.induce ({v}ᶜ : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    rw [hv_bot] at hadj_ind; exact hadj_ind
  obtain ⟨a, b, hab, hnbr_eq⟩ := Finset.card_eq_two.mp
    (by rw [card_neighborFinset_eq_degree, hv_deg] : (G.neighborFinset v).card = 2)
  have hva : G.Adj v a := (mem_neighborFinset G v a).mp (hnbr_eq ▸ Finset.mem_insert_self a {b})
  have hvb : G.Adj v b := (mem_neighborFinset G v b).mp
    (hnbr_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hab_nadj : ¬ G.Adj a b := hno_adj_compl a b hva.ne' hvb.ne'
  have hall_mem (z : V) : z ∈ ({a, v, b} : Set V) := by
    by_contra hz; obtain ⟨p⟩ := hconn v z
    obtain ⟨x, _, y, hy, hxy⟩ := exists_adj_mem_notMem_of_walk (S := ({a, v, b} : Set V)) p
      (Set.mem_insert_of_mem a (Set.mem_insert v {b})) hz
    by_cases hxv : x = v
    · have hy_nbr : y ∈ G.neighborFinset v := (mem_neighborFinset G v y).mpr (hxv ▸ hxy)
      rw [hnbr_eq] at hy_nbr
      rcases Finset.mem_insert.mp hy_nbr with hya | hyb
      · rw [hya] at hy; exact hy (Set.mem_insert a _)
      · rw [Finset.mem_singleton.mp hyb] at hy
        exact hy (Set.mem_insert_of_mem a (Set.mem_insert_of_mem v (Set.mem_singleton b)))
    · have hyv : y ≠ v := fun hEq ↦ by
        rw [hEq] at hy; exact hy (Set.mem_insert_of_mem a (Set.mem_insert v {b}))
      exact hno_adj_compl x y hxv hyv hxy
  let f : Fin 3 → V | 0 => a | 1 => v | 2 => b
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢
    · exact absurd hij hva.ne'
    · exact absurd hij hab
    · exact absurd hij hva.ne
    · exact absurd hij hvb.ne
    · exact absurd hij hab.symm
    · exact absurd hij hvb.ne'
  have hf_surj : Function.Surjective f := fun z ↦ by
    rcases hall_mem z with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact ⟨({ toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
            map_rel_iff' := fun {i j} ↦ by
              change G.Adj (f i) (f j) ↔ (pathGraph 3).Adj i j
              have hav_adj := hva.symm; have hbv_adj := hvb.symm
              have hba_nadj : ¬ G.Adj b a := fun h ↦ hab_nadj h.symm
              fin_cases i <;> fin_cases j <;>
                simp [f, pathGraph_adj, hva, hvb, hav_adj, hbv_adj, hab_nadj, hba_nadj] } :
          pathGraph 3 ≃g G).symm⟩

end Section2Lemmas

end Papers.arxiv_2108_12994

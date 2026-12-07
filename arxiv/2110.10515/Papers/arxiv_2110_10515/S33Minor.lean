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

public import Papers.arxiv_2110_10515.S33EdgeClaims

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Section 6 Case `n = 9, a = 1, k = 1` Minor Contradiction (`arXiv:2110.10515`, Section 6)

Formalizes the `9`-vertex `(a = 1, k = 1)` degree-partition elimination (`cm5_n9_a1_k1_absurd`)
used in Lemma `\ref{cm5}` of Ghosh–Győri–Paulos–Xiao (`arXiv:2110.10515v3`) under standard Lean
axioms via outerplanar neighborhood bounds and explicit $K_{3,3}$ minors.

## Main declarations

* `Papers.«arxiv-2110.10515».cm5_n9_a1_k1_absurd`: rules out a `9`-vertex `(doubleStar 3 3)`-free
  topologically planar graph with one degree-`3` vertex, one degree-`4` vertex, and seven
  degree-`5` vertices.

## Source correspondence

Corresponds to the `a = 1, k ≤ 1` case in `Lemma \ref{cm5}`
(`main.tex` lines 1529–1531).
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section CaseA1K1

/-- Rules out a `9`-vertex `(doubleStar 3 3)`-free topologically planar graph having one
degree-`3` vertex `x`, one degree-`4` vertex `y`, and seven degree-`5` vertices. -/
theorem cm5_n9_a1_k1_absurd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    (hcard : Fintype.card V = 9)
    {x y : V} (hxy_ne : x ≠ y) (hdx : G.degree x = 3) (hdy : G.degree y = 4)
    (hB5 : ∀ v : V, v ≠ x → v ≠ y → G.degree v = 5) :
    False := by
  classical
  by_cases hhit : ∃ v : V, G.degree v = 5 ∧ ∀ w ∈ G.neighborFinset v, G.degree w = 5
  · obtain ⟨v, hdv, hall⟩ := hhit
    exact deg_five_neighbors_deg_five_absurd hpl hfree hdv hall
  · push Not at hhit
    have hcover_all : ∀ v : V, v ≠ x → v ≠ y →
        v ∈ G.neighborFinset x ∪ G.neighborFinset y := fun v hvx hvy ↦ by
      obtain ⟨t, ht1, ht2⟩ := hhit v (hB5 v hvx hvy)
      have ht_xy : t = x ∨ t = y := by
        by_contra h
        push Not at h
        exact ht2 (hB5 t h.1 h.2)
      have htv : G.Adj t v := ((G.mem_neighborFinset v t).mp ht1).symm
      rcases ht_xy with rfl | rfl
      · exact Finset.mem_union_left _ ((G.mem_neighborFinset t v).mpr htv)
      · exact Finset.mem_union_right _ ((G.mem_neighborFinset t v).mpr htv)
    have h7 : (Finset.univ \ ({x, y} : Finset V) : Finset V).card = 7 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_pair hxy_ne]
    have hunion7 : 7 ≤ (G.neighborFinset x ∪ G.neighborFinset y).card := by
      calc 7 = (Finset.univ \ ({x, y} : Finset V)).card := h7.symm
      _ ≤ (G.neighborFinset x ∪ G.neighborFinset y).card := Finset.card_le_card fun v hv ↦ by
          have := Finset.mem_sdiff.mp hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
          exact hcover_all v this.2.1 this.2.2
    have hcard_inter := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hdx, hdy] at hcard_inter
    have hdisj_xy : Disjoint (G.neighborFinset x) (G.neighborFinset y) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have hnx_not_y : ¬ G.Adj x y := fun h ↦ by
      have hsub : Finset.univ ⊆ G.neighborFinset x ∪ G.neighborFinset y := fun v _ ↦ by
        by_cases hvx : v = x
        · rw [hvx]; exact Finset.mem_union_right _ ((G.mem_neighborFinset y x).mpr h.symm)
        · by_cases hvy : v = y
          · rw [hvy]; exact Finset.mem_union_left _ ((G.mem_neighborFinset x y).mpr h)
          · exact hcover_all v hvx hvy
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_univ, hcard, G.card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree, hdx, hdy] at hle
      omega
    have hNx_card : (G.neighborFinset x).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdx]
    have hNy_card : (G.neighborFinset y).card = 4 := by rw [G.card_neighborFinset_eq_degree, hdy]
    have hNy_deg2 : ∀ w ∈ G.neighborFinset y,
        2 ≤ (G.neighborFinset w ∩ G.neighborFinset y).card := fun w hw ↦ by
      have hwy : G.Adj y w := (G.mem_neighborFinset y w).mp hw
      have hdw := hB5 w (fun h ↦ hnx_not_y (h ▸ hwy.symm))
        (fun h ↦ G.notMem_neighborFinset_self y (h ▸ hw))
      have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hwy (by omega) (by omega)
      rw [Finset.inter_comm]; omega
    have hsum_Ny := two_mul_card_edgeFinset_neighborSet G y
    have he_Ny_ge4 : 4 ≤ (G.induce (G.neighborSet y)).edgeFinset.card := by
      have : 8 ≤ ∑ w ∈ G.neighborFinset y, (G.neighborFinset w ∩ G.neighborFinset y).card := by
        calc 8 = ∑ _w ∈ G.neighborFinset y, 2 := by simp [hNy_card]
        _ ≤ _ := Finset.sum_le_sum hNy_deg2
      omega
    have houter_Ny := (hpl.isOuterplanar_induce_neighborSet y).card_edgeFinset_add_three_le
      (by rw [card_neighborSet_eq_degree, hdy]; omega)
    rw [card_neighborSet_eq_degree, hdy] at houter_Ny
    have hNy_cases : (G.induce (G.neighborSet y)).edgeFinset.card = 4 ∨
        (G.induce (G.neighborSet y)).edgeFinset.card = 5 := by omega
    have hsplit_all : ∀ w ∈ G.neighborFinset y,
        (G.neighborFinset w ∩ G.neighborFinset y).card +
          (G.neighborFinset w ∩ G.neighborFinset x).card = 4 := fun w hw ↦ by
      have hw_ne_x : w ≠ x := fun h ↦ hnx_not_y (h ▸ ((G.mem_neighborFinset y w).mp hw).symm)
      have hw_ne_y : w ≠ y := fun h ↦ G.notMem_neighborFinset_self y (h ▸ hw)
      have hdw := hB5 w hw_ne_x hw_ne_y
      have hsub : G.neighborFinset w ⊆
          insert y (G.neighborFinset y ∪ G.neighborFinset x) := fun z hz ↦ by
        by_cases hzy : z = y
        · rw [hzy]; exact Finset.mem_insert_self y _
        · by_cases hzx : z = x
          · exact absurd (hzx ▸ ((G.mem_neighborFinset w z).mp hz).symm) fun hxw ↦
              Finset.disjoint_left.mp hdisj_xy ((G.mem_neighborFinset x w).mpr hxw) hw
          · rw [Finset.union_comm]
            exact Finset.mem_insert_of_mem (hcover_all z hzx hzy)
      have hdisj_all : G.neighborFinset w =
          insert y ((G.neighborFinset w ∩ G.neighborFinset y) ∪
            (G.neighborFinset w ∩ G.neighborFinset x)) := by
        ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hz
          rcases Finset.mem_insert.mp (hsub hz) with hzy | hmem
          · exact Or.inl hzy
          · rcases Finset.mem_union.mp hmem with hzy | hzx
            · exact Or.inr (Or.inl ⟨hz, hzy⟩)
            · exact Or.inr (Or.inr ⟨hz, hzx⟩)
        · rintro (hzy | ⟨hz, _⟩ | ⟨hz, _⟩)
          · rw [hzy]
            exact (G.mem_neighborFinset w y).mpr ((G.mem_neighborFinset y w).mp hw).symm
          · exact hz
          · exact hz
      have hdisj_yx : Disjoint (G.neighborFinset w ∩ G.neighborFinset y)
          (G.neighborFinset w ∩ G.neighborFinset x) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_xy.symm
      have hy_not_in : y ∉ (G.neighborFinset w ∩ G.neighborFinset y) ∪
          (G.neighborFinset w ∩ G.neighborFinset x) := fun hy ↦ by
        rcases Finset.mem_union.mp hy with hy1 | hy2
        · exact G.notMem_neighborFinset_self y (Finset.mem_inter.mp hy1).2
        · exact hnx_not_y ((G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy2).2)
      have hcard_w := congrArg Finset.card hdisj_all
      rw [G.card_neighborFinset_eq_degree, hdw, Finset.card_insert_of_notMem hy_not_in,
        Finset.card_union_of_disjoint hdisj_yx] at hcard_w
      omega
    have hsplit_x : ∀ u ∈ G.neighborFinset x,
        (G.neighborFinset u ∩ G.neighborFinset x).card +
          (G.neighborFinset u ∩ G.neighborFinset y).card = 4 := fun u hu ↦ by
      have hu_ne_x : u ≠ x := fun h ↦ G.notMem_neighborFinset_self x (h ▸ hu)
      have hu_ne_y : u ≠ y := fun h ↦ hnx_not_y (h ▸ (G.mem_neighborFinset x u).mp hu)
      have hdu := hB5 u hu_ne_x hu_ne_y
      have hsub : G.neighborFinset u ⊆
          insert x (G.neighborFinset x ∪ G.neighborFinset y) := fun z hz ↦ by
        by_cases hzx : z = x
        · rw [hzx]; exact Finset.mem_insert_self x _
        · by_cases hzy : z = y
          · exact absurd (hzy ▸ ((G.mem_neighborFinset u z).mp hz).symm) fun hyu ↦
              Finset.disjoint_left.mp hdisj_xy hu ((G.mem_neighborFinset y u).mpr hyu)
          · exact Finset.mem_insert_of_mem (hcover_all z hzx hzy)
      have hdisj_all : G.neighborFinset u =
          insert x ((G.neighborFinset u ∩ G.neighborFinset x) ∪
            (G.neighborFinset u ∩ G.neighborFinset y)) := by
        ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hz
          rcases Finset.mem_insert.mp (hsub hz) with hzx | hmem
          · exact Or.inl hzx
          · rcases Finset.mem_union.mp hmem with hzx | hzy
            · exact Or.inr (Or.inl ⟨hz, hzx⟩)
            · exact Or.inr (Or.inr ⟨hz, hzy⟩)
        · rintro (hzx | ⟨hz, _⟩ | ⟨hz, _⟩)
          · rw [hzx]
            exact (G.mem_neighborFinset u x).mpr ((G.mem_neighborFinset x u).mp hu).symm
          · exact hz
          · exact hz
      have hdisj_xy' : Disjoint (G.neighborFinset u ∩ G.neighborFinset x)
          (G.neighborFinset u ∩ G.neighborFinset y) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_xy
      have hx_not_in : x ∉ (G.neighborFinset u ∩ G.neighborFinset x) ∪
          (G.neighborFinset u ∩ G.neighborFinset y) := fun hx' ↦ by
        rcases Finset.mem_union.mp hx' with hx1 | hx2
        · exact G.notMem_neighborFinset_self x (Finset.mem_inter.mp hx1).2
        · exact hnx_not_y ((G.mem_neighborFinset y x).mp (Finset.mem_inter.mp hx2).2).symm
      have hcard_u := congrArg Finset.card hdisj_all
      rw [G.card_neighborFinset_eq_degree, hdu, Finset.card_insert_of_notMem hx_not_in,
        Finset.card_union_of_disjoint hdisj_xy'] at hcard_u
      omega
    have hsum_Nx := two_mul_card_edgeFinset_neighborSet G x
    have hcut_eq :
        (∑ u ∈ G.neighborFinset x, (G.neighborFinset u ∩ G.neighborFinset y).card) =
          ∑ w ∈ G.neighborFinset y, (G.neighborFinset w ∩ G.neighborFinset x).card :=
      cutEdgeCount_comm G (G.neighborFinset x) (G.neighborFinset y)
    rcases hNy_cases with h4 | h5
    · have hcut8 :
          ∑ w ∈ G.neighborFinset y, (G.neighborFinset w ∩ G.neighborFinset x).card = 8 := by
        have hsum_all := Finset.sum_congr rfl fun w hw ↦ hsplit_all w hw
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hNy_card] at hsum_all
        omega
      have he_Nx2 : (G.induce (G.neighborSet x)).edgeFinset.card = 2 := by
        have hsum_all := Finset.sum_congr rfl fun u hu ↦ hsplit_x u hu
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hNx_card] at hsum_all
        omega
      have hu_exists2 : ∃ u ∈ G.neighborFinset x,
          (G.neighborFinset u ∩ G.neighborFinset x).card = 2 := by
        by_contra hnone; push Not at hnone
        have hle1 : ∀ u ∈ G.neighborFinset x,
            (G.neighborFinset u ∩ G.neighborFinset x).card ≤ 1 := fun u hu ↦ by
          have hsub : G.neighborFinset u ∩ G.neighborFinset x ⊆
              (G.neighborFinset x).erase u := fun z hz ↦ by
            rcases Finset.mem_inter.mp hz with ⟨hzu, hzx⟩
            exact Finset.mem_erase.mpr ⟨fun h ↦ G.notMem_neighborFinset_self u (h ▸ hzu), hzx⟩
          have hcard2 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hu, hNx_card] at hcard2
          have hne2 := hnone u hu
          omega
        have hsum_Nx_le :
            ∑ u ∈ G.neighborFinset x, (G.neighborFinset u ∩ G.neighborFinset x).card ≤ 3 := by
          calc _ ≤ ∑ _u ∈ G.neighborFinset x, 1 := Finset.sum_le_sum hle1
          _ = 3 := by simp [hNx_card]
        omega
      obtain ⟨u, huNx, hudeg2⟩ := hu_exists2
      have hNx_erase_eq :
          G.neighborFinset u ∩ G.neighborFinset x = (G.neighborFinset x).erase u := by
        refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
        · rcases Finset.mem_inter.mp hz with ⟨hzu, hzx⟩
          exact Finset.mem_erase.mpr ⟨fun h ↦ G.notMem_neighborFinset_self u (h ▸ hzu), hzx⟩
        · rw [Finset.card_erase_of_mem huNx, hNx_card, hudeg2]
      have hNuy_card : (G.neighborFinset u ∩ G.neighborFinset y).card = 2 := by
        have := hsplit_x u huNx; omega
      have hsub_u_y : ∀ v ∈ (G.neighborFinset x).erase u,
          G.neighborFinset u ∩ G.neighborFinset y ⊆ G.neighborFinset v ∩ G.neighborFinset y := by
        intro v hv
        have hvNx := Finset.erase_subset _ _ hv
        have huv : G.Adj u v := (G.mem_neighborFinset u v).mp
          (Finset.mem_inter.mp (hNx_erase_eq ▸ hv)).1
        have hu_ne_x : u ≠ x := fun h ↦ G.notMem_neighborFinset_self x (h ▸ huNx)
        have hu_ne_y : u ≠ y := fun h ↦ hnx_not_y (h ▸ (G.mem_neighborFinset x u).mp huNx)
        have hv_ne_x : v ≠ x := fun h ↦ G.notMem_neighborFinset_self x (h ▸ hvNx)
        have hv_ne_y : v ≠ y := fun h ↦ hnx_not_y (h ▸ (G.mem_neighborFinset x v).mp hvNx)
        have hdu := hB5 u hu_ne_x hu_ne_y
        have hdv := hB5 v hv_ne_x hv_ne_y
        have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree huv (by omega) (by omega)
        have hv_deg1 : (G.neighborFinset v ∩ G.neighborFinset x).card = 1 := by
          have hsum_v :
              ∑ z ∈ G.neighborFinset x, (G.neighborFinset z ∩ G.neighborFinset x).card = 4 := by
            omega
          have hv_ge1 : 1 ≤ (G.neighborFinset v ∩ G.neighborFinset x).card :=
            Finset.card_pos.mpr
              ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huNx⟩⟩
          have hother : ∃ w ∈ (G.neighborFinset x).erase u, w ≠ v := by
            have hc : ((G.neighborFinset x).erase u).card = 2 := by
              rw [Finset.card_erase_of_mem huNx, hNx_card]
            obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hc
            have hv_mem : v ∈ ({a, b} : Finset V) := hset ▸ hv
            rcases Finset.mem_insert.mp hv_mem with rfl | hvb
            · exact ⟨b, hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hab.symm⟩
            · rw [Finset.mem_singleton] at hvb; subst hvb
              exact ⟨a, hset ▸ Finset.mem_insert_self a _, hab⟩
          obtain ⟨w, hw, hwv⟩ := hother
          have hwu : G.Adj u w := (G.mem_neighborFinset u w).mp
            (Finset.mem_inter.mp (hNx_erase_eq ▸ hw)).1
          have hw_ge1 : 1 ≤ (G.neighborFinset w ∩ G.neighborFinset x).card :=
            Finset.card_pos.mpr
              ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w u).mpr hwu.symm, huNx⟩⟩
          have hsplit3 : (G.neighborFinset x).erase u = {v, w} := by
            symm
            refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨hv,
              Finset.singleton_subset_iff.mpr hw⟩) ?_
            rw [Finset.card_pair hwv.symm, Finset.card_erase_of_mem huNx, hNx_card]
          rw [← Finset.add_sum_erase _ _ huNx, hsplit3, Finset.sum_pair hwv.symm] at hsum_v
          omega
        have hcommon_sub : G.neighborFinset u ∩ G.neighborFinset v ⊆
            insert x (G.neighborFinset u ∩ G.neighborFinset y) := fun z hz ↦ by
          rcases Finset.mem_inter.mp hz with ⟨hzu, hzv⟩
          by_cases hzx : z = x
          · rw [hzx]; exact Finset.mem_insert_self x _
          · by_cases hzy : z = y
            · exact absurd (hzy ▸ (G.mem_neighborFinset u z).mp hzu) fun h ↦
                Finset.disjoint_left.mp hdisj_xy huNx ((G.mem_neighborFinset y u).mpr h.symm)
            · rcases Finset.mem_union.mp (hcover_all z hzx hzy) with hzNx | hzNy
              · have hzx_in : z ∈ G.neighborFinset v ∩ G.neighborFinset x :=
                  Finset.mem_inter.mpr ⟨hzv, hzNx⟩
                have hu_in : u ∈ G.neighborFinset v ∩ G.neighborFinset x :=
                  Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huNx⟩
                have hsing : G.neighborFinset v ∩ G.neighborFinset x = {u} :=
                  Finset.eq_of_subset_of_card_le (by intro a ha; exact Finset.mem_singleton.mpr (by
                    by_contra hau
                    have h2 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ha,
                      Finset.singleton_subset_iff.mpr hu_in⟩)
                    rw [Finset.card_pair hau] at h2; omega)) (by simp [hv_deg1])
                have hzu' : z = u := Finset.mem_singleton.mp (hsing ▸ hzx_in)
                exact absurd hzu' (fun h ↦ G.notMem_neighborFinset_self u (h ▸ hzu))
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hzu, hzNy⟩)
        have hcard_inter_sub := Finset.card_le_card hcommon_sub
        have hx_not_uy : x ∉ G.neighborFinset u ∩ G.neighborFinset y := fun hx ↦
          hnx_not_y ((G.mem_neighborFinset y x).mp (Finset.mem_inter.mp hx).2).symm
        have hcard_ins : (insert x (G.neighborFinset u ∩ G.neighborFinset y)).card = 3 := by
          rw [Finset.card_insert_of_notMem hx_not_uy, hNuy_card]
        rw [hcard_ins] at hcard_inter_sub
        have heq_sub : G.neighborFinset u ∩ G.neighborFinset v =
            insert x (G.neighborFinset u ∩ G.neighborFinset y) :=
          Finset.eq_of_subset_of_card_le hcommon_sub (by omega)
        intro w hw
        have hwuv : w ∈ G.neighborFinset u ∩ G.neighborFinset v :=
          heq_sub ▸ Finset.mem_insert_of_mem hw
        exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwuv).2, (Finset.mem_inter.mp hw).2⟩
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by omega : 0 < (G.neighborFinset u ∩ G.neighborFinset y).card)
      have hwNy := (Finset.mem_inter.mp hw).2
      have hNx_in_w : G.neighborFinset x ⊆ G.neighborFinset w := fun v hvNx ↦ by
        by_cases hvu : v = u
        · subst hvu
          exact (G.mem_neighborFinset w v).mpr
            ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hw).1).symm
        · have hv_mem := hsub_u_y v (Finset.mem_erase.mpr ⟨hvu, hvNx⟩) hw
          exact (G.mem_neighborFinset w v).mpr
            ((G.mem_neighborFinset v w).mp (Finset.mem_inter.mp hv_mem).1).symm
      have hw_ne_x : w ≠ x := fun h ↦ hnx_not_y (h ▸ (G.mem_neighborFinset y w).mp hwNy).symm
      have hw_ne_y : w ≠ y := fun h ↦ G.notMem_neighborFinset_self y (h ▸ hwNy)
      have hdw : G.degree w = 5 := hB5 w hw_ne_x hw_ne_y
      have hdisj_w : Disjoint (G.neighborFinset w ∩ G.neighborFinset y) (G.neighborFinset x) :=
        Disjoint.mono Finset.inter_subset_right (Finset.Subset.refl _) hdisj_xy.symm
      have hy_not_w : y ∉ (G.neighborFinset w ∩ G.neighborFinset y) ∪ G.neighborFinset x := by
        intro hy'
        rcases Finset.mem_union.mp hy' with hy1 | hy2
        · exact G.notMem_neighborFinset_self y (Finset.mem_inter.mp hy1).2
        · exact hnx_not_y ((G.mem_neighborFinset x y).mp hy2)
      have hsub_w : insert y ((G.neighborFinset w ∩ G.neighborFinset y) ∪ G.neighborFinset x) ⊆
          G.neighborFinset w := Finset.insert_subset_iff.mpr
        ⟨(G.mem_neighborFinset w y).mpr ((G.mem_neighborFinset y w).mp hwNy).symm,
          Finset.union_subset Finset.inter_subset_left hNx_in_w⟩
      have hle_w := Finset.card_le_card hsub_w
      rw [Finset.card_insert_of_notMem hy_not_w, Finset.card_union_of_disjoint hdisj_w,
        hNx_card, G.card_neighborFinset_eq_degree, hdw] at hle_w
      have hwy2 := hNy_deg2 w hwNy
      omega
    · have hcut6 :
          ∑ w ∈ G.neighborFinset y, (G.neighborFinset w ∩ G.neighborFinset x).card = 6 := by
        have hsum_all := Finset.sum_congr rfl fun w hw ↦ hsplit_all w hw
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hNy_card] at hsum_all
        omega
      have he_Nx3 : (G.induce (G.neighborSet x)).edgeFinset.card = 3 := by
        have hsum_all := Finset.sum_congr rfl fun u hu ↦ hsplit_x u hu
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hNx_card] at hsum_all
        omega
      have hu_deg2 : ∀ u ∈ G.neighborFinset x,
          (G.neighborFinset u ∩ G.neighborFinset x).card = 2 := fun u hu ↦ by
        have hsub : G.neighborFinset u ∩ G.neighborFinset x ⊆ (G.neighborFinset x).erase u :=
          fun z hz ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ G.notMem_neighborFinset_self u (h ▸ (Finset.mem_inter.mp hz).1),
              (Finset.mem_inter.mp hz).2⟩
        have hle2 := (Finset.card_le_card hsub).trans
          (by rw [Finset.card_erase_of_mem hu, hNx_card])
        by_contra hlt2
        have hsum_lt :
            ∑ z ∈ G.neighborFinset x, (G.neighborFinset z ∩ G.neighborFinset x).card ≤ 5 := by
          rw [← Finset.add_sum_erase _ _ hu]
          have hrest : ∑ z ∈ (G.neighborFinset x).erase u,
              (G.neighborFinset z ∩ G.neighborFinset x).card ≤ 4 := by
            calc _ ≤ ∑ _z ∈ (G.neighborFinset x).erase u, 2 := Finset.sum_le_sum fun z hz ↦ by
                  have hzsub : G.neighborFinset z ∩ G.neighborFinset x ⊆
                      (G.neighborFinset x).erase z := fun a ha ↦ Finset.mem_erase.mpr
                    ⟨fun h ↦ G.notMem_neighborFinset_self z (h ▸ (Finset.mem_inter.mp ha).1),
                      (Finset.mem_inter.mp ha).2⟩
                  exact (Finset.card_le_card hzsub).trans
                    (by rw [Finset.card_erase_of_mem (Finset.erase_subset _ _ hz), hNx_card])
            _ = 4 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu, hNx_card]
          omega
        omega
      have hu_ny2 : ∀ u ∈ G.neighborFinset x,
          (G.neighborFinset u ∩ G.neighborFinset y).card = 2 := fun u hu ↦ by
        have := hsplit_x u hu; have := hu_deg2 u hu; omega
      let Ny3 := (G.neighborFinset y).filter fun w ↦
        (G.neighborFinset w ∩ G.neighborFinset y).card = 3
      let Ny2 := (G.neighborFinset y).filter fun w ↦
        (G.neighborFinset w ∩ G.neighborFinset y).card = 2
      have hNy_part : Ny3 ∪ Ny2 = G.neighborFinset y := by
        ext w; simp only [Ny3, Ny2, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hw
          have h2 := hNy_deg2 w hw
          have hsub : G.neighborFinset w ∩ G.neighborFinset y ⊆ (G.neighborFinset y).erase w :=
            fun z hz ↦ Finset.mem_erase.mpr
              ⟨fun h ↦ G.notMem_neighborFinset_self w (h ▸ (Finset.mem_inter.mp hz).1),
                (Finset.mem_inter.mp hz).2⟩
          have h3 := (Finset.card_le_card hsub).trans
            (by rw [Finset.card_erase_of_mem hw, hNy_card])
          rcases (by omega : (G.neighborFinset w ∩ G.neighborFinset y).card = 3 ∨
              (G.neighborFinset w ∩ G.neighborFinset y).card = 2) with h | h
          · exact Or.inl ⟨hw, h⟩
          · exact Or.inr ⟨hw, h⟩
      have hNy_disj : Disjoint Ny3 Ny2 := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hNy3_card : Ny3.card = 2 := by
        have hc : Ny3.card + Ny2.card = 4 := by
          rw [← Finset.card_union_of_disjoint hNy_disj, hNy_part, hNy_card]
        have hs : ∑ w ∈ G.neighborFinset y, (G.neighborFinset w ∩ G.neighborFinset y).card =
            3 * Ny3.card + 2 * Ny2.card := by
          have hs3 : ∑ w ∈ Ny3, (G.neighborFinset w ∩ G.neighborFinset y).card = 3 * Ny3.card := by
            calc _ = ∑ _w ∈ Ny3, 3 := Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2
            _ = 3 * Ny3.card := by simp [mul_comm]
          have hs2 : ∑ w ∈ Ny2, (G.neighborFinset w ∩ G.neighborFinset y).card = 2 * Ny2.card := by
            calc _ = ∑ _w ∈ Ny2, 2 := Finset.sum_congr rfl fun w hw ↦ (Finset.mem_filter.mp hw).2
            _ = 2 * Ny2.card := by simp [mul_comm]
          have hsum_ny : ∑ w ∈ Ny3 ∪ Ny2, (G.neighborFinset w ∩ G.neighborFinset y).card =
              3 * Ny3.card + 2 * Ny2.card := by
            rw [Finset.sum_union hNy_disj, hs3, hs2]
          rwa [hNy_part] at hsum_ny
        omega
      have hNy2_card : Ny2.card = 2 := by
        have hc : Ny3.card + Ny2.card = 4 := by
          rw [← Finset.card_union_of_disjoint hNy_disj, hNy_part, hNy_card]
        omega
      obtain ⟨w₁, w₂, hw12, hNy3_eq⟩ := Finset.card_eq_two.mp hNy3_card
      obtain ⟨w₃, w₄, hw34, hNy2_eq⟩ := Finset.card_eq_two.mp hNy2_card
      have hw1Ny3 : w₁ ∈ Ny3 := by rw [hNy3_eq]; simp
      have hw2Ny3 : w₂ ∈ Ny3 := by rw [hNy3_eq]; simp
      have hw3Ny2 : w₃ ∈ Ny2 := by rw [hNy2_eq]; simp
      have hw4Ny2 : w₄ ∈ Ny2 := by rw [hNy2_eq]; simp
      have hw1Ny : w₁ ∈ G.neighborFinset y := Finset.filter_subset _ _ hw1Ny3
      have hw2Ny : w₂ ∈ G.neighborFinset y := Finset.filter_subset _ _ hw2Ny3
      have hw3Ny : w₃ ∈ G.neighborFinset y := Finset.filter_subset _ _ hw3Ny2
      have hw4Ny : w₄ ∈ G.neighborFinset y := Finset.filter_subset _ _ hw4Ny2
      have hne_Ny3_Ny2 : ∀ p ∈ Ny3, ∀ q ∈ Ny2, p ≠ q := fun p hp q hq heq ↦
        Finset.disjoint_left.mp hNy_disj hp (heq ▸ hq)
      have hw13 : w₁ ≠ w₃ := hne_Ny3_Ny2 w₁ hw1Ny3 w₃ hw3Ny2
      have hw14 : w₁ ≠ w₄ := hne_Ny3_Ny2 w₁ hw1Ny3 w₄ hw4Ny2
      have hw23 : w₂ ≠ w₃ := hne_Ny3_Ny2 w₂ hw2Ny3 w₃ hw3Ny2
      have hw24 : w₂ ≠ w₄ := hne_Ny3_Ny2 w₂ hw2Ny3 w₄ hw4Ny2
      have hNy3_adj : ∀ p ∈ Ny3, ∀ q ∈ G.neighborFinset y, p ≠ q → G.Adj p q :=
          fun p hp q hq hpq ↦ by
        have hpNy : p ∈ G.neighborFinset y := Finset.filter_subset _ _ hp
        have hsub : G.neighborFinset p ∩ G.neighborFinset y ⊆ (G.neighborFinset y).erase p :=
          fun z hz ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ G.notMem_neighborFinset_self p (h ▸ (Finset.mem_inter.mp hz).1),
              (Finset.mem_inter.mp hz).2⟩
        have heq : G.neighborFinset p ∩ G.neighborFinset y = (G.neighborFinset y).erase p :=
          Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_erase_of_mem hpNy, hNy_card, (Finset.mem_filter.mp hp).2])
        have hmem : q ∈ G.neighborFinset p ∩ G.neighborFinset y :=
          heq ▸ Finset.mem_erase.mpr ⟨hpq.symm, hq⟩
        exact (G.mem_neighborFinset p q).mp (Finset.mem_inter.mp hmem).1
      have hw1_w3 : G.Adj w₁ w₃ := hNy3_adj w₁ hw1Ny3 w₃ hw3Ny hw13
      have hw1_w4 : G.Adj w₁ w₄ := hNy3_adj w₁ hw1Ny3 w₄ hw4Ny hw14
      have hw2_w3 : G.Adj w₂ w₃ := hNy3_adj w₂ hw2Ny3 w₃ hw3Ny hw23
      have hw2_w4 : G.Adj w₂ w₄ := hNy3_adj w₂ hw2Ny3 w₄ hw4Ny hw24
      have hw3_degx : (G.neighborFinset w₃ ∩ G.neighborFinset x).card = 2 := by
        have := hsplit_all w₃ hw3Ny
        have := (Finset.mem_filter.mp hw3Ny2).2; omega
      have hw4_degx : (G.neighborFinset w₄ ∩ G.neighborFinset x).card = 2 := by
        have := hsplit_all w₄ hw4Ny
        have := (Finset.mem_filter.mp hw4Ny2).2; omega
      have hdiff_w3 :
          (G.neighborFinset x \ (G.neighborFinset w₃ ∩ G.neighborFinset x)).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hNx_card, hw3_degx]
      obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hdiff_w3
      have hu₀_mem : u₀ ∈ G.neighborFinset x \ (G.neighborFinset w₃ ∩ G.neighborFinset x) :=
        hu₀ ▸ Finset.mem_singleton_self u₀
      have hu₀_Nx : u₀ ∈ G.neighborFinset x := (Finset.mem_sdiff.mp hu₀_mem).1
      have hw3_hit_other : ∀ u ∈ (G.neighborFinset x).erase u₀, G.Adj w₃ u := fun u hu ↦ by
        have huNx := Finset.erase_subset _ _ hu
        have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
        have hnot_diff : u ∉ G.neighborFinset x \ (G.neighborFinset w₃ ∩ G.neighborFinset x) := by
          rw [hu₀, Finset.mem_singleton]; exact hne
        have hin : u ∈ G.neighborFinset w₃ ∩ G.neighborFinset x := by
          by_contra hnot
          exact hnot_diff (Finset.mem_sdiff.mpr ⟨huNx, hnot⟩)
        exact (G.mem_neighborFinset w₃ u).mp (Finset.mem_inter.mp hin).1
      have hw12_uniq_u : ∀ p ∈ Ny3, ∀ a b : V,
          a ∈ G.neighborFinset p ∩ G.neighborFinset x →
          b ∈ G.neighborFinset p ∩ G.neighborFinset x → a = b := fun p hp a b ha hb ↦ by
        have hpNy : p ∈ G.neighborFinset y := Finset.filter_subset _ _ hp
        have h1 : (G.neighborFinset p ∩ G.neighborFinset x).card = 1 := by
          have := hsplit_all p hpNy; have := (Finset.mem_filter.mp hp).2; omega
        by_contra hab
        have h2 := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨ha,
          Finset.singleton_subset_iff.mpr hb⟩)
        rw [Finset.card_pair hab] at h2; omega
      have hw3_not_u0 : ¬ G.Adj w₃ u₀ := fun h ↦ by
        have := (Finset.mem_sdiff.mp hu₀_mem).2
        exact this (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w₃ u₀).mpr h, hu₀_Nx⟩)
      by_cases hw4_u0 : G.Adj w₄ u₀
      · have hw4_other : ∃ v ∈ (G.neighborFinset x).erase u₀, G.Adj w₄ v := by
          by_contra hnone; push Not at hnone
          have hle1 : G.neighborFinset w₄ ∩ G.neighborFinset x ⊆ {u₀} := fun z hz ↦ by
            rw [Finset.mem_singleton]
            by_contra hzu
            exact hnone z (Finset.mem_erase.mpr ⟨hzu, (Finset.mem_inter.mp hz).2⟩)
              ((G.mem_neighborFinset w₄ z).mp (Finset.mem_inter.mp hz).1)
          have hc := (Finset.card_le_card hle1).trans_eq (Finset.card_singleton u₀)
          omega
        obtain ⟨v₁, hv₁_mem, hw4_v1⟩ := hw4_other
        have hv₁_ne_u0 : v₁ ≠ u₀ := (Finset.mem_erase.mp hv₁_mem).1
        have hv₁_Nx : v₁ ∈ G.neighborFinset x := Finset.erase_subset _ _ hv₁_mem
        have hv₂_card : (((G.neighborFinset x).erase u₀).erase v₁).card = 1 := by
          rw [Finset.card_erase_of_mem hv₁_mem, Finset.card_erase_of_mem hu₀_Nx, hNx_card]
        obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp hv₂_card
        have hv₂_mem : v₂ ∈ ((G.neighborFinset x).erase u₀).erase v₁ :=
          hv₂_eq ▸ Finset.mem_singleton_self v₂
        have hv₂_ne_v1 : v₂ ≠ v₁ := (Finset.mem_erase.mp hv₂_mem).1
        have hv₂_erase : v₂ ∈ (G.neighborFinset x).erase u₀ := Finset.erase_subset _ _ hv₂_mem
        have hv₂_ne_u0 : v₂ ≠ u₀ := (Finset.mem_erase.mp hv₂_erase).1
        have hv₂_Nx : v₂ ∈ G.neighborFinset x := Finset.erase_subset _ _ hv₂_erase
        have hw3_v1 := hw3_hit_other v₁ hv₁_mem
        have hw3_v2 := hw3_hit_other v₂ hv₂_erase
        have hw4_not_v2 : ¬ G.Adj w₄ v₂ := fun h ↦ by
          have h3 : 3 ≤ (G.neighborFinset w₄ ∩ G.neighborFinset x).card := by
            have hsub : ({u₀, v₁, v₂} : Finset V) ⊆ G.neighborFinset w₄ ∩ G.neighborFinset x := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w₄ _).mpr hw4_u0, hu₀_Nx⟩
              · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w₄ _).mpr hw4_v1, hv₁_Nx⟩
              · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset w₄ _).mpr h, hv₂_Nx⟩
            have h3' := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hv₁_ne_u0.symm, hv₂_ne_u0.symm]),
              Finset.card_pair hv₂_ne_v1.symm] at h3'
            exact h3'
          omega
        have hu0_hit : ∃ p ∈ Ny3, G.Adj p u₀ := by
          have hsub : G.neighborFinset u₀ ∩ G.neighborFinset y ⊆ {w₁, w₂, w₄} := fun z hz ↦ by
            have hzNy := (Finset.mem_inter.mp hz).2
            rw [← hNy_part, Finset.mem_union] at hzNy
            rcases hzNy with hz3 | hz2
            · rw [hNy3_eq] at hz3
              rcases Finset.mem_insert.mp hz3 with rfl | hz3'
              · simp
              · rw [Finset.mem_singleton.mp hz3']; simp
            · rw [hNy2_eq] at hz2
              rcases Finset.mem_insert.mp hz2 with rfl | hz2'
              · exact absurd ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hz).1).symm
                  hw3_not_u0
              · rw [Finset.mem_singleton.mp hz2']; simp
          have hc2 := hu_ny2 u₀ hu₀_Nx
          by_contra hnone; push Not at hnone
          have hsub1 : G.neighborFinset u₀ ∩ G.neighborFinset y ⊆ {w₄} := fun z hz ↦ by
            have hmem := hsub hz
            rcases Finset.mem_insert.mp hmem with hzw1 | hmem'
            · exact absurd ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hz).1).symm
                (fun h ↦ hnone w₁ hw1Ny3 (hzw1 ▸ h))
            · rcases Finset.mem_insert.mp hmem' with hzw2 | hmem''
              · exact absurd ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hz).1).symm
                  (fun h ↦ hnone w₂ hw2Ny3 (hzw2 ▸ h))
              · exact hmem''
          have hc1 := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton w₄)
          omega
        have hv2_hit : ∃ p ∈ Ny3, G.Adj p v₂ := by
          have hsub : G.neighborFinset v₂ ∩ G.neighborFinset y ⊆ {w₁, w₂, w₃} := fun z hz ↦ by
            have hzNy := (Finset.mem_inter.mp hz).2
            rw [← hNy_part, Finset.mem_union] at hzNy
            rcases hzNy with hz3 | hz2
            · rw [hNy3_eq] at hz3
              rcases Finset.mem_insert.mp hz3 with rfl | hz3'
              · simp
              · rw [Finset.mem_singleton.mp hz3']; simp
            · rw [hNy2_eq] at hz2
              rcases Finset.mem_insert.mp hz2 with rfl | hz2'
              · simp
              · exact absurd ((G.mem_neighborFinset v₂ z).mp (Finset.mem_inter.mp hz).1).symm
                  (hw4_not_v2 ∘ fun h ↦ by rwa [← Finset.mem_singleton.mp hz2'])
          have hc2 := hu_ny2 v₂ hv₂_Nx
          by_contra hnone; push Not at hnone
          have hsub1 : G.neighborFinset v₂ ∩ G.neighborFinset y ⊆ {w₃} := fun z hz ↦ by
            have hmem := hsub hz
            rcases Finset.mem_insert.mp hmem with hzw1 | hmem'
            · exact absurd ((G.mem_neighborFinset v₂ z).mp (Finset.mem_inter.mp hz).1).symm
                (fun h ↦ hnone w₁ hw1Ny3 (hzw1 ▸ h))
            · rcases Finset.mem_insert.mp hmem' with hzw2 | hmem''
              · exact absurd ((G.mem_neighborFinset v₂ z).mp (Finset.mem_inter.mp hz).1).symm
                  (fun h ↦ hnone w₂ hw2Ny3 (hzw2 ▸ h))
              · exact hmem''
          have hc1 := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton w₃)
          omega
        obtain ⟨p₂, hp₂_mem, hp₂_u0⟩ := hu0_hit
        obtain ⟨p₁, hp₁_mem, hp₁_v2⟩ := hv2_hit
        have hp12_ne : p₁ ≠ p₂ := fun heq ↦ by
          have h_eq := hw12_uniq_u p₁ hp₁_mem v₂ u₀
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p₁ v₂).mpr hp₁_v2, hv₂_Nx⟩)
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p₁ u₀).mpr (heq ▸ hp₂_u0), hu₀_Nx⟩)
          exact hv₂_ne_u0 h_eq
        have hdisj_perm : Disjoint ({x, u₀, v₁, v₂} : Finset V) ({p₂, p₁, w₃, w₄} : Finset V) := by
          rw [Finset.disjoint_left]
          intro z hzl hzr
          have hzNx : z = x ∨ z ∈ G.neighborFinset x := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzl
            rcases hzl with rfl | rfl | rfl | rfl
            · left; rfl
            · right; exact hu₀_Nx
            · right; exact hv₁_Nx
            · right; exact hv₂_Nx
          have hzNy : z ∈ G.neighborFinset y := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzr
            rcases hzr with rfl | rfl | rfl | rfl
            · exact Finset.filter_subset _ _ hp₂_mem
            · exact Finset.filter_subset _ _ hp₁_mem
            · exact hw3Ny
            · exact hw4Ny
          rcases hzNx with rfl | hzNx
          · exact hnx_not_y ((G.mem_neighborFinset y z).mp hzNy).symm
          · exact Finset.disjoint_left.mp hdisj_xy hzNx hzNy
        have hp2_w3 : G.Adj p₂ w₃ := hNy3_adj p₂ hp₂_mem w₃ hw3Ny
          (hne_Ny3_Ny2 p₂ hp₂_mem w₃ hw3Ny2)
        have hp1_w4 : G.Adj p₁ w₄ := hNy3_adj p₁ hp₁_mem w₄ hw4Ny
          (hne_Ny3_Ny2 p₁ hp₁_mem w₄ hw4Ny2)
        have hp1_3 := hne_Ny3_Ny2 p₁ hp₁_mem w₃ hw3Ny2
        have hp1_4 := hne_Ny3_Ny2 p₁ hp₁_mem w₄ hw4Ny2
        have hp2_3 := hne_Ny3_Ny2 p₂ hp₂_mem w₃ hw3Ny2
        have hp2_4 := hne_Ny3_Ny2 p₂ hp₂_mem w₄ hw4Ny2
        exact k33_minor_pairs hpl hdisj_perm
          ⟨(G.mem_neighborFinset x u₀).mp hu₀_Nx |>.ne,
            (G.mem_neighborFinset x v₁).mp hv₁_Nx |>.ne,
            (G.mem_neighborFinset x v₂).mp hv₂_Nx |>.ne⟩
          ⟨hv₁_ne_u0.symm, hv₂_ne_u0.symm, hv₂_ne_v1.symm⟩
          ⟨hp12_ne.symm, hp2_3, hp2_4, hp1_3, hp1_4, hw34⟩
          ⟨(G.mem_neighborFinset x u₀).mp hu₀_Nx,
            (G.mem_neighborFinset x v₁).mp hv₁_Nx,
            (G.mem_neighborFinset x v₂).mp hv₂_Nx⟩
          hp2_w3 hp1_w4
          ⟨Or.inl hp₂_u0, Or.inr hw3_v1, Or.inr hw3_v2⟩
          ⟨Or.inr hw4_u0, Or.inr hw4_v1, Or.inl hp₁_v2⟩
      · have herase_card : ((G.neighborFinset x).erase u₀).card = 2 := by
          rw [Finset.card_erase_of_mem hu₀_Nx, hNx_card]
        obtain ⟨v₁, v₂, hv12, herase_eq⟩ := Finset.card_eq_two.mp herase_card
        have hv₁_mem : v₁ ∈ (G.neighborFinset x).erase u₀ := by simp [herase_eq]
        have hv₂_mem : v₂ ∈ (G.neighborFinset x).erase u₀ := by simp [herase_eq]
        have hv₁_ne_u0 : v₁ ≠ u₀ := (Finset.mem_erase.mp hv₁_mem).1
        have hv₂_ne_u0 : v₂ ≠ u₀ := (Finset.mem_erase.mp hv₂_mem).1
        have hv₁_Nx : v₁ ∈ G.neighborFinset x := Finset.erase_subset _ _ hv₁_mem
        have hv₂_Nx : v₂ ∈ G.neighborFinset x := Finset.erase_subset _ _ hv₂_mem
        have hw3_v1 := hw3_hit_other v₁ hv₁_mem
        have hw3_v2 := hw3_hit_other v₂ hv₂_mem
        have hw4_eq : G.neighborFinset w₄ ∩ G.neighborFinset x = (G.neighborFinset x).erase u₀ := by
          refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [hw4_degx, herase_card])
          refine Finset.mem_erase.mpr ⟨fun hzu ↦ ?_, (Finset.mem_inter.mp hz).2⟩
          exact hw4_u0 (hzu ▸ (G.mem_neighborFinset w₄ z).mp (Finset.mem_inter.mp hz).1)
        have hw4_v1 : G.Adj w₄ v₁ :=
          (G.mem_neighborFinset w₄ v₁).mp (Finset.mem_inter.mp (hw4_eq ▸ hv₁_mem)).1
        have hw4_v2 : G.Adj w₄ v₂ :=
          (G.mem_neighborFinset w₄ v₂).mp (Finset.mem_inter.mp (hw4_eq ▸ hv₂_mem)).1
        have hu0_eq : G.neighborFinset u₀ ∩ G.neighborFinset y = {w₁, w₂} := by
          refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
          · have hzNy := (Finset.mem_inter.mp hz).2
            rw [← hNy_part, Finset.mem_union] at hzNy
            rcases hzNy with hz3 | hz2
            · rwa [hNy3_eq] at hz3
            · rw [hNy2_eq] at hz2
              rcases Finset.mem_insert.mp hz2 with rfl | hz2'
              · exact absurd ((G.mem_neighborFinset u₀ z).mp (Finset.mem_inter.mp hz).1).symm
                  hw3_not_u0
              · rw [Finset.mem_singleton.mp hz2'] at hz
                exact absurd ((G.mem_neighborFinset u₀ _).mp (Finset.mem_inter.mp hz).1).symm
                  hw4_u0
          · rw [Finset.card_pair hw12, hu_ny2 u₀ hu₀_Nx]
        have hw1_u0 : G.Adj w₁ u₀ :=
          ((G.mem_neighborFinset u₀ w₁).mp
            (Finset.mem_inter.mp (hu0_eq.symm ▸ (by simp : w₁ ∈ ({w₁, w₂} : Finset V)))).1).symm
        have hw2_u0 : G.Adj w₂ u₀ :=
          ((G.mem_neighborFinset u₀ w₂).mp
            (Finset.mem_inter.mp (hu0_eq.symm ▸ (by simp : w₂ ∈ ({w₁, w₂} : Finset V)))).1).symm
        have hdisj_perm : Disjoint ({x, u₀, v₁, v₂} : Finset V) ({w₁, w₂, w₃, w₄} : Finset V) := by
          rw [Finset.disjoint_left]
          intro z hzl hzr
          have hzNx : z = x ∨ z ∈ G.neighborFinset x := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzl
            rcases hzl with rfl | rfl | rfl | rfl
            · left; rfl
            · right; exact hu₀_Nx
            · right; exact hv₁_Nx
            · right; exact hv₂_Nx
          have hzNy : z ∈ G.neighborFinset y := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzr
            rcases hzr with rfl | rfl | rfl | rfl <;> assumption
          rcases hzNx with rfl | hzNx
          · exact hnx_not_y ((G.mem_neighborFinset y z).mp hzNy).symm
          · exact Finset.disjoint_left.mp hdisj_xy hzNx hzNy
        exact k33_minor_pairs hpl hdisj_perm
          ⟨(G.mem_neighborFinset x u₀).mp hu₀_Nx |>.ne,
            (G.mem_neighborFinset x v₁).mp hv₁_Nx |>.ne,
            (G.mem_neighborFinset x v₂).mp hv₂_Nx |>.ne⟩
          ⟨hv₁_ne_u0.symm, hv₂_ne_u0.symm, hv12⟩
          ⟨hw12, hw13, hw14, hw23, hw24, hw34⟩
          ⟨(G.mem_neighborFinset x u₀).mp hu₀_Nx,
            (G.mem_neighborFinset x v₁).mp hv₁_Nx,
            (G.mem_neighborFinset x v₂).mp hv₂_Nx⟩
          hw1_w3 hw2_w4
          ⟨Or.inl hw1_u0, Or.inr hw3_v1, Or.inr hw3_v2⟩
          ⟨Or.inl hw2_u0, Or.inr hw4_v1, Or.inr hw4_v2⟩

end CaseA1K1

end Papers.arxiv_2110_10515

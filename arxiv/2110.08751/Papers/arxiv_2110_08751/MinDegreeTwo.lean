module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, Dong Zhang,
   "Petals and Books: The largest Laplacian spectral gap from 1", arXiv:2110.08751,
   https://arxiv.org/abs/2110.08751, DOI: https://doi.org/10.1002/jgt.22999. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jürgen Jost, Raffaella Mulas, and Dong Zhang,
"Petals and books: The largest Laplacian spectral gap from 1", arXiv:2110.08751 (v5),
https://arxiv.org/abs/2110.08751 (Journal of Graph Theory, https://doi.org/10.1002/jgt.22999).
Original paper copyright (c) 2023 Jürgen Jost, Raffaella Mulas, and Dong Zhang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
or copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2110_08751.PetalBookGraphs
public import Papers.arxiv_2110_08751.SpectralGap

import Papers.arxiv_2110_08751.MinDegreeThree
import Papers.arxiv_2110_08751.MinDegreeTwoDecomp
import Papers.arxiv_2110_08751.NeighborhoodLaplacian
import Papers.arxiv_2110_08751.UpperBound

/-!
# Minimum-Degree `d = 2` Extremal Characterization (`Section 3.2.2`, Theorem 22)

This module completes the proof of Theorem 22 (``, lines 633–638 and 968–978) in
Jürgen Jost, Raffaella Mulas, and Dong Zhang, *Petals and books: The largest Laplacian spectral gap
from 1* (`arXiv:2110.08751v5`):

1. **Pure petal reconstruction (`A = ∅`, `k = 0`)**: from a collapsed pivot configuration
   `piv : MinDegreeTwoPivot G` with `piv.A = ∅`, pairing `piv.B` along its fixed-point-free
   involution `piv.invB` partitions `V` into `{u}` and `l = #piv.B / 2` triangles `{u, v_i, w_i}`,
   identifying `G` as a petal graph (`IsPetalGraph G`).
2. **Pure book reconstruction (`B = ∅`, `l = 0`)**: from `piv : MinDegreeTwoPivot G` with
   `piv.B = ∅`, testing the second local vector `g` (`2` at a chosen hub `x_1' ∈ piv.x(A)`, `-1`
   on the `k_1` blade vertices `v_i` adjacent to `u`, `(-1)^i` on their partners `w_i`, and `0`
   elsewhere) in `\eqref{eq:important-equa}` forces `k_1 = k` (`G.degree u = k_1`), partitioning
   `V` into `{u, x_1'}` and `k` page edges `{v_i, w_i}`, identifying `G` as a bipartite book
   graph (`IsBipartiteBookGraph G`).
3. **Theorem 22 (``)**: for every finite connected simple graph `G` on `|V| ≥ 3`
   vertices with `G.minDegree = 2`, `normLapGapFromOne G ≤ 1 / 2`, and equality
   `normLapGapFromOne G = 1 / 2` holds if and only if `IsPetalGraph G ∨ IsBipartiteBookGraph G`.

## Main declarations

- `Papers.arxiv_2110_08751.Connected.isPetalGraph_or_isBipartiteBookGraph_of_minDegree_eq_two`:
  forward equality characterization for connected graphs with `3 ≤ Fintype.card V`,
  `G.minDegree = 2`, and `normLapGapFromOne G = 1 / 2`.
- `Papers.arxiv_2110_08751.Connected.normLapGapFromOne_le_and_eq_half_iff_of_minDegree_eq_two`:
  full statement of Theorem 22 (``) combining the upper bound `≤ 1 / 2` and the
  if-and-only-if characterization
  `normLapGapFromOne G = 1 / 2 ↔ IsPetalGraph G ∨ IsBipartiteBookGraph G`.

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`), Section 3.2.2
(``, Theorem 22 ``, lines 633–638 and 968–978):
`Connected.isPetalGraph_or_isBipartiteBookGraph_of_minDegree_eq_two`,
`Connected.normLapGapFromOne_le_and_eq_half_iff_of_minDegree_eq_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_08751

open Finset SimpleGraph

/-! ### 1. Pure Petal Reconstruction (`piv.A = ∅`) -/

section Reconstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma neighborFinset_eq_pair_of_deg2 {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b c : V} (ha : G.degree a = 2) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) :
    G.neighborFinset a = {b, c} := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    rcases Finset.mem_insert.mp hz with hzb | hzc
    · rw [hzb]; exact (G.mem_neighborFinset a b).mpr hab
    · rw [Finset.mem_singleton.mp hzc]
      exact (G.mem_neighborFinset a c).mpr hac
  · rw [Finset.card_pair hbc, G.card_neighborFinset_eq_degree, ha]

private lemma isPetalGraph_of_pivot_A_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (piv : MinDegreeTwoPivot G) (hA : piv.A = ∅) :
    IsPetalGraph G := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hNu : G.neighborFinset piv.u = piv.B := by
    rw [piv.neighborFinset_u_eq, hA, Finset.empty_union]
  have hB_card4 : 4 ≤ #piv.B := by
    rw [← hNu, G.card_neighborFinset_eq_degree]
    exact piv.four_le_degree_u
  let Bpos : Finset V := piv.B.filter fun v ↦ v < piv.invB v
  let Bneg : Finset V := piv.B.filter fun v ↦ piv.invB v < v
  have hB_union : piv.B = Bpos ∪ Bneg := by
    ext v
    simp only [Bpos, Bneg, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      rcases lt_trichotomy v (piv.invB v) with hlt | heq | hgt
      · exact Or.inl ⟨hv, hlt⟩
      · exact (piv.invB_ne v hv heq.symm).elim
      · exact Or.inr ⟨hv, hgt⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hB_disj : Disjoint Bpos Bneg := by
    refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ ?_
    exact lt_asymm (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
  have himg_Bpos : Bpos.image piv.invB = Bneg := by
    ext z
    simp only [Bpos, Bneg, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨hv, hlt⟩, rfl⟩
      refine ⟨piv.invB_mem v hv, ?_⟩
      rw [piv.invB_invol v hv]
      exact hlt
    · rintro ⟨hz, hgt⟩
      refine ⟨piv.invB z, ⟨piv.invB_mem z hz, ?_⟩, piv.invB_invol z hz⟩
      rw [piv.invB_invol z hz]
      exact hgt
  have hinj_Bpos : Set.InjOn piv.invB Bpos := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁B := (Finset.mem_filter.mp hv₁).1
    have hv₂B := (Finset.mem_filter.mp hv₂).1
    calc v₁ = piv.invB (piv.invB v₁) := (piv.invB_invol v₁ hv₁B).symm
      _ = piv.invB (piv.invB v₂) := by rw [heq]
      _ = v₂ := piv.invB_invol v₂ hv₂B
  have hBneg_card : #Bneg = #Bpos := by
    rw [← himg_Bpos, Finset.card_image_of_injOn hinj_Bpos]
  have hB_eq_two : #piv.B = 2 * #Bpos := by
    rw [hB_union, Finset.card_union_of_disjoint hB_disj, hBneg_card]
    omega
  set l : ℕ := #Bpos
  have hl1 : 1 ≤ l := by omega
  let isoB : Fin l ≃o Bpos := Bpos.orderIsoOfFin rfl
  let vFun : Fin l → V := fun i ↦ (isoB i).1
  let wFun : Fin l → V := fun i ↦ piv.invB (vFun i)
  have hv_mem_Bpos : ∀ i : Fin l, vFun i ∈ Bpos := fun i ↦ (isoB i).2
  have hv_mem_B : ∀ i : Fin l, vFun i ∈ piv.B := fun i ↦ (Finset.mem_filter.mp (hv_mem_Bpos i)).1
  have hw_mem_Bneg : ∀ i : Fin l, wFun i ∈ Bneg := fun i ↦
    himg_Bpos ▸ Finset.mem_image_of_mem piv.invB (hv_mem_Bpos i)
  have hw_mem_B : ∀ i : Fin l, wFun i ∈ piv.B := fun i ↦ (Finset.mem_filter.mp (hw_mem_Bneg i)).1
  have hv_inj : Function.Injective vFun := fun i j hij ↦ isoB.injective (Subtype.ext hij)
  have hw_inj : Function.Injective wFun := fun i j hij ↦
    hv_inj (hinj_Bpos (hv_mem_Bpos i) (hv_mem_Bpos j) hij)
  have hu_not_B : ∀ z ∈ piv.B, z ≠ piv.u := fun z hz hzu ↦ by
    have hadj : G.Adj piv.u z := (G.mem_neighborFinset piv.u z).mp (hNu ▸ hz)
    rw [hzu] at hadj
    exact G.loopless.irrefl piv.u hadj
  have huv_not_range : piv.u ∉ Set.range vFun := by
    rintro ⟨i, hi⟩
    exact hu_not_B (vFun i) (hv_mem_B i) hi
  have huw_not_range : piv.u ∉ Set.range wFun := by
    rintro ⟨i, hi⟩
    exact hu_not_B (wFun i) (hw_mem_B i) hi
  have hvw_disj : Disjoint (Set.range vFun) (Set.range wFun) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    have hv_in : vFun i ∈ Bpos := hv_mem_Bpos i
    have hw_in : wFun j ∈ Bneg := hw_mem_Bneg j
    rw [hj] at hw_in
    exact Finset.disjoint_left.mp hB_disj hv_in hw_in
  have hS_closed : ∀ a ∈ insert piv.u piv.B, ∀ b : V, G.Adj a b → b ∈ insert piv.u piv.B := by
    intro a ha b hab
    rcases Finset.mem_insert.mp ha with rfl | haB
    · exact Finset.mem_insert_of_mem (hNu ▸ (G.mem_neighborFinset piv.u b).mpr hab)
    · have hau : G.Adj a piv.u := ((G.mem_neighborFinset piv.u a).mp (hNu ▸ haB)).symm
      have hainv : G.Adj a (piv.invB a) := piv.adj_invB a haB
      have huinv : piv.u ≠ piv.invB a := (hu_not_B (piv.invB a) (piv.invB_mem a haB)).symm
      have hNa := neighborFinset_eq_pair_of_deg2 (piv.degree_B_eq_two a haB) hau hainv huinv
      have hb_mem : b ∈ ({piv.u, piv.invB a} : Finset V) :=
        hNa ▸ (G.mem_neighborFinset a b).mpr hab
      rcases Finset.mem_insert.mp hb_mem with rfl | hb2
      · exact Finset.mem_insert_self piv.u piv.B
      · rw [Finset.mem_singleton.mp hb2]
        exact Finset.mem_insert_of_mem (piv.invB_mem a haB)
  have hcov_fin : insert piv.u piv.B = Finset.univ := by
    ext z
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨p⟩ := hG.preconnected piv.u z
    suffices hwalk : ∀ {a b : V}, G.Walk a b → a ∈ insert piv.u piv.B → b ∈ insert piv.u piv.B from
      hwalk p (Finset.mem_insert_self piv.u piv.B)
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _ hxy _ ih => intro hx; exact ih (hS_closed x hx y hxy)
  have hcov : ({piv.u} ∪ Set.range vFun ∪ Set.range wFun : Set V) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    have hz : z ∈ insert piv.u piv.B := hcov_fin.symm ▸ Finset.mem_univ z
    rcases Finset.mem_insert.mp hz with rfl | hzB
    · exact Or.inl (Or.inl rfl)
    · rw [hB_union, Finset.mem_union] at hzB
      rcases hzB with hzPos | hzNeg
      · exact Or.inl (Or.inr ⟨isoB.symm ⟨z, hzPos⟩, by simp [vFun]⟩)
      · rw [← himg_Bpos, Finset.mem_image] at hzNeg
        obtain ⟨v, hvPos, rfl⟩ := hzNeg
        exact Or.inr ⟨isoB.symm ⟨v, hvPos⟩, by simp [wFun, vFun]⟩
  refine (isPetalGraph_iff_exists_verts).mpr
    ⟨l, hl1, piv.u, vFun, wFun, hv_inj, hw_inj, huv_not_range, huw_not_range, hvw_disj, hcov, ?_⟩
  intro a b
  constructor
  · intro hab
    have ha : a ∈ insert piv.u piv.B := hcov_fin.symm ▸ Finset.mem_univ a
    have hb : b ∈ insert piv.u piv.B := hcov_fin.symm ▸ Finset.mem_univ b
    rcases Finset.mem_insert.mp ha with rfl | haB
    · have hbB : b ∈ piv.B := hNu ▸ (G.mem_neighborFinset piv.u b).mpr hab
      rw [hB_union, Finset.mem_union] at hbB
      rcases hbB with hbPos | hbNeg
      · let i := isoB.symm ⟨b, hbPos⟩
        exact ⟨i, Or.inl (by simp [vFun, i])⟩
      · rw [← himg_Bpos, Finset.mem_image] at hbNeg
        obtain ⟨v, hvPos, rfl⟩ := hbNeg
        let i := isoB.symm ⟨v, hvPos⟩
        exact ⟨i, Or.inr (Or.inl (by simp [wFun, vFun, i]))⟩
    · rcases Finset.mem_insert.mp hb with rfl | hbB
      · rw [hB_union, Finset.mem_union] at haB
        rcases haB with haPos | haNeg
        · let i := isoB.symm ⟨a, haPos⟩
          exact ⟨i, Or.inl (by simp [vFun, i, Sym2.eq_swap])⟩
        · rw [← himg_Bpos, Finset.mem_image] at haNeg
          obtain ⟨v, hvPos, rfl⟩ := haNeg
          let i := isoB.symm ⟨v, hvPos⟩
          exact ⟨i, Or.inr (Or.inl (by simp [wFun, vFun, i, Sym2.eq_swap]))⟩
      · have hau : G.Adj a piv.u := ((G.mem_neighborFinset piv.u a).mp (hNu ▸ haB)).symm
        have hainv : G.Adj a (piv.invB a) := piv.adj_invB a haB
        have huinv : piv.u ≠ piv.invB a := (hu_not_B (piv.invB a) (piv.invB_mem a haB)).symm
        have hNa := neighborFinset_eq_pair_of_deg2 (piv.degree_B_eq_two a haB) hau hainv huinv
        have hb_mem : b ∈ ({piv.u, piv.invB a} : Finset V) :=
          hNa ▸ (G.mem_neighborFinset a b).mpr hab
        have hb_eq : b = piv.invB a := by
          rcases Finset.mem_insert.mp hb_mem with hbu | hb2
          · exact (hu_not_B b hbB hbu).elim
          · exact Finset.mem_singleton.mp hb2
        rw [hB_union, Finset.mem_union] at haB
        rcases haB with haPos | haNeg
        · let i := isoB.symm ⟨a, haPos⟩
          refine ⟨i, Or.inr (Or.inr ?_)⟩
          have hv_eq : vFun i = a := by simp [vFun, i]
          have hw_eq : wFun i = piv.invB a := by simp [wFun, vFun, i]
          rw [hv_eq, hw_eq, hb_eq]
        · rw [← himg_Bpos, Finset.mem_image] at haNeg
          obtain ⟨v, hvPos, rfl⟩ := haNeg
          let i := isoB.symm ⟨v, hvPos⟩
          refine ⟨i, Or.inr (Or.inr ?_)⟩
          have hv_eq : vFun i = v := by simp [vFun, i]
          have hw_eq : wFun i = piv.invB v := by simp [wFun, vFun, i]
          rw [hv_eq, hw_eq, hb_eq, piv.invB_invol v (Finset.mem_filter.mp hvPos).1, Sym2.eq_swap]
  · rintro ⟨i, hsym⟩
    have huv_i : G.Adj piv.u (vFun i) := (G.mem_neighborFinset piv.u (vFun i)).mp
      (hNu ▸ hv_mem_B i)
    have huw_i : G.Adj piv.u (wFun i) := (G.mem_neighborFinset piv.u (wFun i)).mp
      (hNu ▸ hw_mem_B i)
    have hvw_i : G.Adj (vFun i) (wFun i) := piv.adj_invB (vFun i) (hv_mem_B i)
    rcases hsym with h1 | h2 | h3
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv_i
      · exact huv_i.symm
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huw_i
      · exact huw_i.symm
    · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvw_i
      · exact hvw_i.symm

/-! ### 2. Pure Book Reconstruction (`piv.B = ∅`) -/

private lemma alt_sign_sum_sq_le_one (m : ℕ) :
    (∑ i : Fin m, (if Odd (i.1 + 1) then (-1 : ℝ) else 1)) ^ 2 ≤ 1 := by
  suffices h : ∑ i : Fin m, (if Odd (i.1 + 1) then (-1 : ℝ) else 1) =
      if Odd m then (-1 : ℝ) else 0 by
    rw [h]
    split_ifs <;> norm_num
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    by_cases hn : Odd n
    · have hnot : ¬ Odd (n + 1) := by
        obtain ⟨t, rfl⟩ := hn
        rintro ⟨s, hs⟩
        omega
      simp only [hn, hnot, ↓reduceIte]
      norm_num
    · have hodd : Odd (n + 1) := by
        rcases Nat.even_or_odd n with hev | hodd'
        · obtain ⟨t, rfl⟩ := hev
          exact ⟨t, by omega⟩
        · exact (hn hodd').elim
      simp only [hn, hodd, ↓reduceIte]
      norm_num

private lemma second_test_eq_fib_card {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : normLapGapFromOne G = 1 / 2)
    (piv : MinDegreeTwoPivot G) (hB : piv.B = ∅) (x₁ : V) (hx₁ : x₁ ∈ piv.A.image piv.x) :
    #(piv.A.filter fun v ↦ piv.x v = x₁) = #piv.A := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hNu : G.neighborFinset piv.u = piv.A := by
    rw [piv.neighborFinset_u_eq, hB, Finset.union_empty]
  have hdu_eq : G.degree piv.u = #piv.A := by
    rw [← G.card_neighborFinset_eq_degree, hNu]
  let F₁ : Finset V := piv.A.filter fun v ↦ piv.x v = x₁
  set k₁ : ℕ := #F₁
  set k : ℕ := #piv.A
  have hF₁_sub_A : F₁ ⊆ piv.A := Finset.filter_subset _ _
  have hk₁_le_k : k₁ ≤ k := Finset.card_le_card hF₁_sub_A
  have hdx₁_eq : G.degree x₁ = k₁ := piv.degree_x_eq_fiber_card hB x₁ hx₁
  have hdx₁_ge4 : 4 ≤ k₁ := hdx₁_eq ▸ piv.four_le_degree_x x₁ hx₁
  have hk_ge4 : 4 ≤ k := le_trans hdx₁_ge4 hk₁_le_k
  let W₁ : Finset V := F₁.image piv.w
  have hinj_w_F₁ : Set.InjOn piv.w F₁ := piv.injOn_w.mono hF₁_sub_A
  have hW₁_card : #W₁ = k₁ := Finset.card_image_of_injOn hinj_w_F₁
  have hW₁_sub_Nx₁ : W₁ ⊆ G.neighborFinset x₁ := by
    intro z hz
    obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hz
    have hvA := hF₁_sub_A hvF
    have hvx : piv.x v = x₁ := (Finset.mem_filter.mp hvF).2
    exact (G.mem_neighborFinset x₁ (piv.w v)).mpr (hvx ▸ (piv.adj_x v hvA).symm)
  have hNx₁_eq : G.neighborFinset x₁ = W₁ := by
    symm
    refine Finset.eq_of_subset_of_card_le hW₁_sub_Nx₁ ?_
    rw [G.card_neighborFinset_eq_degree, hdx₁_eq, hW₁_card]
  have hx₁_not_W : x₁ ∉ insert piv.u (piv.A ∪ piv.B ∪ piv.A.image piv.w) :=
    Finset.disjoint_left.mp piv.disjoint_X hx₁
  have hx₁_ne_u : x₁ ≠ piv.u := fun h ↦ hx₁_not_W (h ▸ Finset.mem_insert_self _ _)
  have hx₁_not_A : x₁ ∉ piv.A := fun h ↦
    hx₁_not_W (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
  have hx₁_not_W₁ : x₁ ∉ W₁ := fun h ↦ by
    obtain ⟨v, hvF, hv_eq⟩ := Finset.mem_image.mp h
    exact hx₁_not_W (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (hv_eq ▸ Finset.mem_image_of_mem piv.w (hF₁_sub_A hvF))))
  have hdisj_F₁_W₁ : Disjoint F₁ W₁ := by
    refine Finset.disjoint_left.mpr fun z hzF hzW ↦ ?_
    have hzW' : z ∈ piv.A.image piv.w := by
      obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hzW
      exact Finset.mem_image_of_mem piv.w (hF₁_sub_A hvF)
    exact Finset.disjoint_left.mp piv.disjoint_W hzW'
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hF₁_sub_A hzF)))
  have hu_not_F₁ : piv.u ∉ F₁ := fun h ↦ by
    have hadj : G.Adj piv.u piv.u := (G.mem_neighborFinset piv.u piv.u).mp
      (hNu ▸ hF₁_sub_A h)
    exact G.loopless.irrefl piv.u hadj
  have hu_not_W₁ : piv.u ∉ W₁ := fun h ↦ by
    obtain ⟨v, hvF, hv_eq⟩ := Finset.mem_image.mp h
    exact Finset.disjoint_left.mp piv.disjoint_W
      (hv_eq ▸ Finset.mem_image_of_mem piv.w (hF₁_sub_A hvF))
      (Finset.mem_insert_self _ _)
  let isoF : Fin k₁ ≃o F₁ := F₁.orderIsoOfFin rfl
  let g : V → ℝ := fun z ↦
    if z = x₁ then 2
    else if z ∈ F₁ then -1
    else if hw : ∃ i : Fin k₁, piv.w (isoF i).1 = z then
      if Odd ((Classical.choose hw).1 + 1) then -1 else 1
    else 0
  have hg_x₁ : g x₁ = 2 := by simp [g]
  have hg_ne : g ≠ 0 := fun h ↦ by
    have h0 := congr_fun h x₁
    rw [hg_x₁] at h0
    norm_num at h0
  have hg_F₁ : ∀ v ∈ F₁, g v = -1 := fun v hv ↦ by
    have hvx : v ≠ x₁ := fun h ↦ hx₁_not_A (h ▸ hF₁_sub_A hv)
    simp [g, hvx, hv]
  have hg_w : ∀ i : Fin k₁, g (piv.w (isoF i).1) =
      if Odd (i.1 + 1) then (-1 : ℝ) else 1 := by
    intro i
    have hwi_ne_x₁ : piv.w (isoF i).1 ≠ x₁ := fun h ↦
      hx₁_not_W₁ (h ▸ Finset.mem_image_of_mem _ (isoF i).2)
    have hwi_not_F₁ : piv.w (isoF i).1 ∉ F₁ := fun h ↦
      Finset.disjoint_left.mp hdisj_F₁_W₁ h (Finset.mem_image_of_mem _ (isoF i).2)
    have hex : ∃ j : Fin k₁, piv.w (isoF j).1 = piv.w (isoF i).1 := ⟨i, rfl⟩
    have hch : Classical.choose hex = i := by
      have hspec := Classical.choose_spec hex
      have hinj := hinj_w_F₁ (isoF (Classical.choose hex)).2 (isoF i).2 hspec
      exact isoF.injective (Subtype.ext hinj)
    simp only [g, hwi_ne_x₁, ↓reduceIte, hwi_not_F₁, hex, ↓reduceDIte, hch]
  have hg_zero_outside : ∀ z ∉ insert x₁ (F₁ ∪ W₁), g z = 0 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_union, not_or] at hz
    have hno : ¬ ∃ i : Fin k₁, piv.w (isoF i).1 = z := by
      rintro ⟨i, rfl⟩
      exact hz.2.2 (Finset.mem_image_of_mem piv.w (isoF i).2)
    simp [g, hz.1, hz.2.1, hno]
  let S_g : Finset V := insert x₁ (F₁ ∪ W₁)
  have hden_g : normLapGapDen G g = 8 * (k₁ : ℝ) := by
    rw [normLapGapDen_apply G, ← Finset.sum_subset (Finset.subset_univ S_g)
      (fun z _ hz ↦ by rw [hg_zero_outside z hz]; ring)]
    rw [Finset.sum_insert (fun h ↦ by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hx₁_not_A (hF₁_sub_A h1)
      · exact hx₁_not_W₁ h2)]
    rw [Finset.sum_union hdisj_F₁_W₁, hg_x₁, hdx₁_eq]
    have hsum_F₁ : ∑ v ∈ F₁, (G.degree v : ℝ) * g v ^ 2 = 2 * (k₁ : ℝ) := by
      have hterm : ∀ v ∈ F₁, (G.degree v : ℝ) * g v ^ 2 = 2 := fun v hv ↦ by
        rw [piv.degree_A_eq_two v (hF₁_sub_A hv), hg_F₁ v hv]
        norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum_W₁ : ∑ z ∈ W₁, (G.degree z : ℝ) * g z ^ 2 = 2 * (k₁ : ℝ) := by
      rw [Finset.sum_image hinj_w_F₁]
      have hterm : ∀ v ∈ F₁, (G.degree (piv.w v) : ℝ) * g (piv.w v) ^ 2 = 2 := fun v hv ↦ by
        let i := isoF.symm ⟨v, hv⟩
        have hvi : (isoF i).1 = v := by simp [i]
        rw [piv.degree_w_eq_two v (hF₁_sub_A hv), ← hvi, hg_w i]
        split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hsum_F₁, hsum_W₁]
    ring
  have hNv_F₁ : ∀ v ∈ F₁, G.neighborFinset v = {piv.u, piv.w v} := fun v hv ↦ by
    have hvA := hF₁_sub_A hv
    have hvu : G.Adj v piv.u := ((G.mem_neighborFinset piv.u v).mp (hNu ▸ hvA)).symm
    have hvw : G.Adj v (piv.w v) := piv.adj_w v hvA
    have huw : piv.u ≠ piv.w v := fun h ↦
      Finset.disjoint_left.mp piv.disjoint_W
        (Finset.mem_image_of_mem piv.w hvA) (h ▸ Finset.mem_insert_self _ _)
    exact neighborFinset_eq_pair_of_deg2 (piv.degree_A_eq_two v hvA) hvu hvw huw
  have hNw_F₁ : ∀ v ∈ F₁, G.neighborFinset (piv.w v) = {v, x₁} := fun v hv ↦ by
    have hvA := hF₁_sub_A hv
    have hvx : piv.x v = x₁ := (Finset.mem_filter.mp hv).2
    have hwv : G.Adj (piv.w v) v := (piv.adj_w v hvA).symm
    have hwx₁ : G.Adj (piv.w v) x₁ := hvx ▸ piv.adj_x v hvA
    have hvx₁ : v ≠ x₁ := fun h ↦ hx₁_not_A (h ▸ hvA)
    exact neighborFinset_eq_pair_of_deg2 (piv.degree_w_eq_two v hvA) hwv hwx₁ hvx₁
  let T_g : Finset V := insert piv.u S_g
  have hnum_g : normLapGapNum G g ≤
      (k₁ : ℝ) ^ 2 / (k : ℝ) + (k₁ : ℝ)⁻¹ + (k₁ : ℝ) := by
    rw [normLapGapNum_apply G, ← Finset.sum_subset (Finset.subset_univ T_g)]
    · rw [Finset.sum_insert (fun h ↦ by
        simp only [S_g, Finset.mem_insert, Finset.mem_union] at h
        rcases h with h1 | h2 | h3
        · exact hx₁_ne_u h1.symm
        · exact hu_not_F₁ h2
        · exact hu_not_W₁ h3)]
      rw [Finset.sum_insert (fun h ↦ by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hx₁_not_A (hF₁_sub_A h1)
        · exact hx₁_not_W₁ h2)]
      rw [Finset.sum_union hdisj_F₁_W₁]
      have hterm_u : (G.degree piv.u : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset piv.u, g z) ^ 2 =
          (k₁ : ℝ) ^ 2 / (k : ℝ) := by
        rw [hNu, hdu_eq, ← Finset.sum_subset hF₁_sub_A
          (fun z hzA hzF ↦ hg_zero_outside z (by
            simp only [Finset.mem_insert, Finset.mem_union, not_or]
            refine ⟨fun h ↦ hx₁_not_A (h ▸ hzA), hzF, fun hzW ↦ ?_⟩
            obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hzW
            exact Finset.disjoint_left.mp piv.disjoint_W
              (Finset.mem_image_of_mem piv.w (hF₁_sub_A hvF))
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ hzA))))]
        have hsum_f1 : ∑ z ∈ F₁, g z = -(k₁ : ℝ) := by
          rw [Finset.sum_congr rfl hg_F₁, Finset.sum_const, nsmul_eq_mul]
          ring
        rw [hsum_f1, div_eq_inv_mul]
        ring
      have hterm_x₁ : (G.degree x₁ : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset x₁, g z) ^ 2 ≤
          (k₁ : ℝ)⁻¹ := by
        rw [hdx₁_eq, hNx₁_eq, Finset.sum_image hinj_w_F₁]
        have hsum_eq : ∑ v ∈ F₁, g (piv.w v) =
            ∑ i : Fin k₁, (if Odd (i.1 + 1) then (-1 : ℝ) else 1) := by
          rw [← Finset.sum_coe_sort F₁, ← Equiv.sum_comp isoF.toEquiv]
          exact Finset.sum_congr rfl fun i _ ↦ hg_w i
        rw [hsum_eq]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg k₁))
          (alt_sign_sum_sq_le_one k₁)
      have hterm_F₁ : ∑ v ∈ F₁, (G.degree v : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset v, g z) ^ 2 =
          (k₁ : ℝ) / 2 := by
        have h1 : ∀ v ∈ F₁, (G.degree v : ℝ)⁻¹ * (∑ z ∈ G.neighborFinset v, g z) ^ 2 = 1 / 2 := by
          intro v hv
          rw [piv.degree_A_eq_two v (hF₁_sub_A hv), hNv_F₁ v hv,
            Finset.sum_pair (fun h ↦ Finset.disjoint_left.mp piv.disjoint_W
              (Finset.mem_image_of_mem piv.w (hF₁_sub_A hv))
              (by rw [← h]; exact Finset.mem_insert_self _ _))]
          have hgu : g piv.u = 0 := hg_zero_outside piv.u (by
            simp only [Finset.mem_insert, Finset.mem_union, not_or]
            exact ⟨hx₁_ne_u.symm, hu_not_F₁, hu_not_W₁⟩)
          let i := isoF.symm ⟨v, hv⟩
          have hvi : (isoF i).1 = v := by simp [i]
          rw [hgu, ← hvi, hg_w i]
          split_ifs <;> norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        ring
      have hterm_W₁ : ∑ z ∈ W₁, (G.degree z : ℝ)⁻¹ * (∑ a ∈ G.neighborFinset z, g a) ^ 2 =
          (k₁ : ℝ) / 2 := by
        rw [Finset.sum_image hinj_w_F₁]
        have h1 : ∀ v ∈ F₁, (G.degree (piv.w v) : ℝ)⁻¹ *
            (∑ a ∈ G.neighborFinset (piv.w v), g a) ^ 2 = 1 / 2 := by
          intro v hv
          rw [piv.degree_w_eq_two v (hF₁_sub_A hv), hNw_F₁ v hv,
            Finset.sum_pair (fun h ↦ hx₁_not_A (by rw [← h]; exact hF₁_sub_A hv)),
            hg_F₁ v hv, hg_x₁]
          norm_num
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        ring
      linarith
    · intro z _ hzT
      have hsum0 : ∑ a ∈ G.neighborFinset z, g a = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ hg_zero_outside a ?_
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        have hza : G.Adj z a := (G.mem_neighborFinset z a).mp ha
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl
          have hz_mem : z ∈ W₁ := hNx₁_eq ▸ (G.mem_neighborFinset a z).mpr hza.symm
          exact hzT (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ hz_mem)))
        · intro haF
          have hz_mem : z ∈ ({piv.u, piv.w a} : Finset V) :=
            hNv_F₁ a haF ▸ (G.mem_neighborFinset a z).mpr hza.symm
          rcases Finset.mem_insert.mp hz_mem with rfl | hz2
          · exact hzT (Finset.mem_insert_self _ _)
          · rw [Finset.mem_singleton.mp hz2] at hzT
            exact hzT (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_union_right _
                (Finset.mem_image_of_mem piv.w haF))))
        · intro haW
          obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp haW
          have hz_mem : z ∈ ({v, x₁} : Finset V) :=
            hNw_F₁ v hvF ▸ (G.mem_neighborFinset (piv.w v) z).mpr hza.symm
          rcases Finset.mem_insert.mp hz_mem with rfl | hz2
          · exact hzT (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem (Finset.mem_union_left _ hvF)))
          · rw [Finset.mem_singleton.mp hz2] at hzT
            exact hzT (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rw [hsum0]
      ring
  have hray := Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG hN hε g
  rw [hden_g] at hray
  have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  by_contra hne_k
  have hk₁_lt_k : k₁ + 1 ≤ k := by omega
  have hk₁_ge4_r : (4 : ℝ) ≤ k₁ := by exact_mod_cast hdx₁_ge4
  have hk_ge_r : (k₁ : ℝ) + 1 ≤ k := by exact_mod_cast hk₁_lt_k
  have hdiv_k : (k₁ : ℝ) ^ 2 / (k : ℝ) ≤ (k₁ : ℝ) ^ 2 / ((k₁ : ℝ) + 1) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hk_ge_r
  have hinv_k₁ : (k₁ : ℝ)⁻¹ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hk₁_ge4_r
  have hbad : (k₁ : ℝ) ^ 2 / ((k₁ : ℝ) + 1) + 1 / 4 < (k₁ : ℝ) := by
    rw [div_add_div _ _ (by linarith) (by norm_num), div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

private lemma isBipartiteBookGraph_of_pivot_B_empty {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : normLapGapFromOne G = 1 / 2)
    (piv : MinDegreeTwoPivot G) (hB : piv.B = ∅) :
    IsBipartiteBookGraph G := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hNu : G.neighborFinset piv.u = piv.A := by
    rw [piv.neighborFinset_u_eq, hB, Finset.union_empty]
  set k : ℕ := #piv.A
  have hk_ge4 : 4 ≤ k := by
    have h1 : G.degree piv.u = k := by rw [← G.card_neighborFinset_eq_degree, hNu]
    have h2 := piv.four_le_degree_u
    omega
  have hA_ne : piv.A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hA_ne
  set x₁ : V := piv.x v₀
  have hx₁ : x₁ ∈ piv.A.image piv.x := Finset.mem_image_of_mem piv.x hv₀
  have hfib_card : #(piv.A.filter fun v ↦ piv.x v = x₁) = k :=
    second_test_eq_fib_card hG hN hε piv hB x₁ hx₁
  have hfib_eq : piv.A.filter (fun v ↦ piv.x v = x₁) = piv.A :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hfib_card])
  have hx_all : ∀ v ∈ piv.A, piv.x v = x₁ := fun v hv ↦ by
    rw [← hfib_eq] at hv; exact (Finset.mem_filter.mp hv).2
  have hdx₁ : G.degree x₁ = k := by
    rw [piv.degree_x_eq_fiber_card hB x₁ hx₁, hfib_card]
  let W : Finset V := piv.A.image piv.w
  have hW_card : #W = k := Finset.card_image_of_injOn piv.injOn_w
  have hW_sub_Nx₁ : W ⊆ G.neighborFinset x₁ := by
    intro z hz
    obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hz
    exact (G.mem_neighborFinset x₁ (piv.w v)).mpr (hx_all v hvA ▸ (piv.adj_x v hvA).symm)
  have hNx₁ : G.neighborFinset x₁ = W := by
    symm
    refine Finset.eq_of_subset_of_card_le hW_sub_Nx₁ ?_
    rw [G.card_neighborFinset_eq_degree, hdx₁, hW_card]
  have hx₁_not_W : x₁ ∉ insert piv.u (piv.A ∪ piv.B ∪ W) :=
    Finset.disjoint_left.mp piv.disjoint_X hx₁
  have hux₁_ne : piv.u ≠ x₁ := fun h ↦ hx₁_not_W (h ▸ Finset.mem_insert_self _ _)
  let isoA : Fin k ≃o piv.A := piv.A.orderIsoOfFin rfl
  let vFun : Fin k → V := fun i ↦ (isoA i).1
  let wFun : Fin k → V := fun i ↦ piv.w (vFun i)
  have hv_mem_A : ∀ i : Fin k, vFun i ∈ piv.A := fun i ↦ (isoA i).2
  have hv_inj : Function.Injective vFun := fun i j hij ↦ isoA.injective (Subtype.ext hij)
  have hw_inj : Function.Injective wFun := fun i j hij ↦
    hv_inj (piv.injOn_w (hv_mem_A i) (hv_mem_A j) hij)
  have hu_not_v : piv.u ∉ Set.range vFun := by
    rintro ⟨i, hi⟩
    have hadj : G.Adj piv.u (vFun i) := (G.mem_neighborFinset piv.u (vFun i)).mp
      (hNu ▸ hv_mem_A i)
    rw [hi] at hadj
    exact G.loopless.irrefl piv.u hadj
  have hu_not_w : piv.u ∉ Set.range wFun := by
    rintro ⟨i, hi⟩
    exact Finset.disjoint_left.mp piv.disjoint_W
      (by rw [← hi]; exact Finset.mem_image_of_mem piv.w (hv_mem_A i))
      (Finset.mem_insert_self _ _)
  have hx₁_not_v : x₁ ∉ Set.range vFun := by
    rintro ⟨i, hi⟩
    exact hx₁_not_W (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [← hi]; exact hv_mem_A i))))
  have hx₁_not_w : x₁ ∉ Set.range wFun := by
    rintro ⟨i, hi⟩
    exact hx₁_not_W (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (by rw [← hi]; exact Finset.mem_image_of_mem piv.w (hv_mem_A i))))
  have hvw_disj : Disjoint (Set.range vFun) (Set.range wFun) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact Finset.disjoint_left.mp piv.disjoint_W
      (by rw [← hj]; exact Finset.mem_image_of_mem piv.w (hv_mem_A j))
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (hv_mem_A i)))
  have hNv_A : ∀ v ∈ piv.A, G.neighborFinset v = {piv.u, piv.w v} := fun v hv ↦ by
    have hvu : G.Adj v piv.u := ((G.mem_neighborFinset piv.u v).mp (hNu ▸ hv)).symm
    have hvw : G.Adj v (piv.w v) := piv.adj_w v hv
    have huw : piv.u ≠ piv.w v := fun h ↦
      Finset.disjoint_left.mp piv.disjoint_W
        (Finset.mem_image_of_mem piv.w hv) (by rw [← h]; exact Finset.mem_insert_self _ _)
    exact neighborFinset_eq_pair_of_deg2 (piv.degree_A_eq_two v hv) hvu hvw huw
  have hNw_A : ∀ v ∈ piv.A, G.neighborFinset (piv.w v) = {v, x₁} := fun v hv ↦ by
    have hwv : G.Adj (piv.w v) v := (piv.adj_w v hv).symm
    have hwx₁ : G.Adj (piv.w v) x₁ := hx_all v hv ▸ piv.adj_x v hv
    have hvx₁ : v ≠ x₁ := fun h ↦ hx₁_not_W
      (Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_left _ (by rw [← h]; exact hv))))
    exact neighborFinset_eq_pair_of_deg2 (piv.degree_w_eq_two v hv) hwv hwx₁ hvx₁
  let S : Finset V := insert piv.u (insert x₁ (piv.A ∪ W))
  have hS_closed : ∀ a ∈ S, ∀ b : V, G.Adj a b → b ∈ S := by
    intro a ha b hab
    simp only [S, Finset.mem_insert, Finset.mem_union] at ha ⊢
    rcases ha with rfl | rfl | haA | haW
    · have hbA : b ∈ piv.A := hNu ▸ (G.mem_neighborFinset piv.u b).mpr hab
      exact Or.inr (Or.inr (Or.inl hbA))
    · have hbW : b ∈ W := hNx₁ ▸ (G.mem_neighborFinset x₁ b).mpr hab
      exact Or.inr (Or.inr (Or.inr hbW))
    · have hb_mem : b ∈ ({piv.u, piv.w a} : Finset V) :=
        hNv_A a haA ▸ (G.mem_neighborFinset a b).mpr hab
      rcases Finset.mem_insert.mp hb_mem with hbu | hb2
      · exact Or.inl hbu
      · rw [Finset.mem_singleton.mp hb2]
        exact Or.inr (Or.inr (Or.inr (Finset.mem_image_of_mem piv.w haA)))
    · obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp haW
      have hb_mem : b ∈ ({v, x₁} : Finset V) :=
        hNw_A v hvA ▸ (G.mem_neighborFinset (piv.w v) b).mpr hab
      rcases Finset.mem_insert.mp hb_mem with hbv | hb2
      · rw [hbv]; exact Or.inr (Or.inr (Or.inl hvA))
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp hb2))
  have hcov_fin : S = Finset.univ := by
    ext z
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨p⟩ := hG.preconnected piv.u z
    suffices hwalk : ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S from
      hwalk p (Finset.mem_insert_self _ _)
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _ hxy _ ih => intro hx; exact ih (hS_closed x hx y hxy)
  have hcov : ({piv.u, x₁} ∪ Set.range vFun ∪ Set.range wFun : Set V) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    have hz : z ∈ S := hcov_fin.symm ▸ Finset.mem_univ z
    simp only [S, Finset.mem_insert, Finset.mem_union] at hz
    rcases hz with rfl | rfl | hzA | hzW
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr rfl))
    · exact Or.inl (Or.inr ⟨isoA.symm ⟨z, hzA⟩, by simp [vFun]⟩)
    · obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hzW
      exact Or.inr ⟨isoA.symm ⟨v, hvA⟩, by simp [wFun, vFun]⟩
  refine (isBipartiteBookGraph_iff_exists_verts).mpr
    ⟨k, by omega, piv.u, x₁, vFun, wFun, hux₁_ne, hv_inj, hw_inj,
      hu_not_v, hu_not_w, hx₁_not_v, hx₁_not_w, hvw_disj, hcov, ?_⟩
  intro a b
  constructor
  · intro hab
    have ha : a ∈ S := hcov_fin.symm ▸ Finset.mem_univ a
    have hb : b ∈ S := hcov_fin.symm ▸ Finset.mem_univ b
    simp only [S, Finset.mem_insert, Finset.mem_union] at ha hb
    rcases ha with rfl | rfl | haA | haW
    · have hbA : b ∈ piv.A := hNu ▸ (G.mem_neighborFinset piv.u b).mpr hab
      let i := isoA.symm ⟨b, hbA⟩
      exact ⟨i, Or.inl (by simp [vFun, i])⟩
    · have hbW : b ∈ W := hNx₁ ▸ (G.mem_neighborFinset x₁ b).mpr hab
      obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hbW
      let i := isoA.symm ⟨v, hvA⟩
      exact ⟨i, Or.inr (Or.inl (by simp [wFun, vFun, i]))⟩
    · rcases hb with rfl | rfl | hbA | hbW
      · let i := isoA.symm ⟨a, haA⟩
        exact ⟨i, Or.inl (by simp [vFun, i, Sym2.eq_swap])⟩
      · exfalso
        have hb_mem : x₁ ∈ ({piv.u, piv.w a} : Finset V) :=
          hNv_A a haA ▸ (G.mem_neighborFinset a x₁).mpr hab
        rcases Finset.mem_insert.mp hb_mem with h1 | h2
        · exact hux₁_ne h1.symm
        · exact hx₁_not_w ⟨isoA.symm ⟨a, haA⟩,
            by simp [wFun, vFun, (Finset.mem_singleton.mp h2).symm]⟩
      · exfalso
        have hb_mem : b ∈ ({piv.u, piv.w a} : Finset V) :=
          hNv_A a haA ▸ (G.mem_neighborFinset a b).mpr hab
        rcases Finset.mem_insert.mp hb_mem with h1 | h2
        · exact hu_not_v ⟨isoA.symm ⟨b, hbA⟩, by simp [vFun, h1]⟩
        · exact Finset.disjoint_left.mp piv.disjoint_W
            (by rw [Finset.mem_singleton.mp h2]; exact Finset.mem_image_of_mem piv.w haA)
            (Finset.mem_insert_of_mem (Finset.mem_union_left _ hbA))
      · have hb_mem : b ∈ ({piv.u, piv.w a} : Finset V) :=
          hNv_A a haA ▸ (G.mem_neighborFinset a b).mpr hab
        rcases Finset.mem_insert.mp hb_mem with h1 | h2
        · exfalso
          obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp hbW
          exact hu_not_w ⟨isoA.symm ⟨v, hvA⟩, by simp [wFun, vFun, h1]⟩
        · let i := isoA.symm ⟨a, haA⟩
          refine ⟨i, Or.inr (Or.inr ?_)⟩
          have hv_eq : vFun i = a := by simp [vFun, i]
          have hw_eq : wFun i = piv.w a := by simp [wFun, vFun, i]
          rw [hv_eq, hw_eq, Finset.mem_singleton.mp h2]
    · obtain ⟨v, hvA, rfl⟩ := Finset.mem_image.mp haW
      have hb_mem : b ∈ ({v, x₁} : Finset V) :=
        hNw_A v hvA ▸ (G.mem_neighborFinset (piv.w v) b).mpr hab
      let i := isoA.symm ⟨v, hvA⟩
      have hv_eq : vFun i = v := by simp [vFun, i]
      have hw_eq : wFun i = piv.w v := by simp [wFun, vFun, i]
      rcases Finset.mem_insert.mp hb_mem with hbv | hb2
      · refine ⟨i, Or.inr (Or.inr ?_)⟩
        rw [hbv, hv_eq, hw_eq, Sym2.eq_swap]
      · rw [Finset.mem_singleton.mp hb2]
        refine ⟨i, Or.inr (Or.inl ?_)⟩
        rw [hw_eq, Sym2.eq_swap]
  · rintro ⟨i, hsym⟩
    have huv_i : G.Adj piv.u (vFun i) := (G.mem_neighborFinset piv.u (vFun i)).mp
      (hNu ▸ hv_mem_A i)
    have hvw_i : G.Adj (vFun i) (wFun i) := piv.adj_w (vFun i) (hv_mem_A i)
    have hwx₁_i : G.Adj (wFun i) x₁ :=
      hx_all (vFun i) (hv_mem_A i) ▸ piv.adj_x (vFun i) (hv_mem_A i)
    rcases hsym with h1 | h2 | h3
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv_i
      · exact huv_i.symm
    · rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hwx₁_i.symm
      · exact hwx₁_i
    · rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hvw_i
      · exact hvw_i.symm

end Reconstruction

/-! ### 3. Theorem 22 (``): Minimum Degree `d = 2` Characterization -/

section MainTheoremD2

variable {V : Type*} [Fintype V]

/-- If a connected finite simple graph `G` on `3 ≤ Fintype.card V` vertices has minimum degree
`G.minDegree = 2` and normalized Laplacian spectral gap `normLapGapFromOne G = 1 / 2`, then `G` is
either a petal graph or a bipartite book graph. -/
theorem Connected.isPetalGraph_or_isBipartiteBookGraph_of_minDegree_eq_two
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : G.minDegree = 2) (hε : normLapGapFromOne G = 1 / 2) :
    IsPetalGraph G ∨ IsBipartiteBookGraph G := by
  let _ := Classical.decEq V
  by_contra hnot
  push Not at hnot
  obtain ⟨piv⟩ := exists_minDegreeTwoPivot hG hN hd hε hnot.1 hnot.2
  rcases piv.A_eq_empty_or_B_eq_empty with hA | hB
  · exact hnot.1 (isPetalGraph_of_pivot_A_empty hG piv hA)
  · exact hnot.2 (isBipartiteBookGraph_of_pivot_B_empty hG hN hε piv hB)

/-- For any connected finite simple graph `G` on `3 ≤ Fintype.card V` vertices with smallest degree
`G.minDegree = 2`, `normLapGapFromOne G ≤ 1 / 2`, with equality if and only if `G` is either a
petal graph or a bipartite book graph. -/
theorem Connected.normLapGapFromOne_le_and_eq_half_iff_of_minDegree_eq_two
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : G.minDegree = 2) :
    normLapGapFromOne G ≤ 1 / 2 ∧
      (normLapGapFromOne G = 1 / 2 ↔ IsPetalGraph G ∨ IsBipartiteBookGraph G) := by
  refine ⟨Connected.normLapGapFromOne_le_half hG hN, ?_⟩
  constructor
  · exact Connected.isPetalGraph_or_isBipartiteBookGraph_of_minDegree_eq_two hG hN hd
  · rintro (hp | hb)
    · exact IsPetalGraph.normLapGapFromOne_eq_half hp
    · exact IsBipartiteBookGraph.normLapGapFromOne_eq_half hb

end MainTheoremD2

end Papers.arxiv_2110_08751

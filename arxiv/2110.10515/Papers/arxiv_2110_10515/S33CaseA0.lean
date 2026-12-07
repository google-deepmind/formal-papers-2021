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

import PaperLib.Combinatorics.GraphMinor.GridForcing.MinorPacking
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Section 6 Case `a = 0, k ≤ 3` Elimination (`arXiv:2110.10515`, Section 6)

Formalizes Case 2 (`a = 0, k ≤ 3`) of Lemma `\ref{cm5}` (`cm5_a0_k_le3_absurd`) for
Ghosh–Győri–Paulos–Xiao (`arXiv:2110.10515v3`) under standard Lean axioms, ruling out any
`(doubleStar 3 3)`-free topologically planar graph of order `n ≥ 9` with all degrees in `{4, 5}`
and at most three vertices of degree `4`.

## Main declarations

* `Papers.«arxiv-2110.10515».cm5_a0_k_le3_absurd`: contradiction via outerplanar neighborhood edge
  counting, Euler's formula, and explicit $K_5$ or $K_{3,3}$ minors.

## Source correspondence

Corresponds to `Case 2: a = 0` in `Lemma \ref{cm5}` (`main.tex`
lines 1533–1542).
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section CaseA0Helpers

private lemma card_coe_set_a0 {V : Type*} (S : Finset V) :
    Fintype.card ↥(S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma card_edgeFinset_insert_a0 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} {S : Finset V} (hvS : v ∉ S) :
    (G.induce ((insert v S : Finset V) : Set V)).edgeFinset.card =
      (G.neighborFinset v ∩ S).card + (G.induce (S : Set V)).edgeFinset.card := by
  have hpart := card_edgeFinset_induce_union G (H₀ := {v}) (S₁ := S)
    (Finset.disjoint_singleton_left.mpr hvS)
  have hsing : (G.induce (({v} : Finset V) : Set V)).edgeFinset.card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset] at he
    have ha : a.1 = v := by simpa using a.2
    have hb : b.1 = v := by simpa using b.2
    exact he.ne (ha.trans hb.symm)
  have hcut : cutEdgeCount G {v} S = (G.neighborFinset v ∩ S).card := by
    rw [cutEdgeCount_def, Finset.sum_singleton]
  rw [Finset.singleton_union] at hpart
  omega

private lemma outer_deg_split_s33 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v w : V} (hw : w ∈ G.neighborFinset v) :
    G.degree w = 1 + (G.neighborFinset w ∩ G.neighborFinset v).card +
      outerEdgeCount G (insert v (G.neighborFinset v)) w := by
  classical
  let N := G.neighborFinset v
  let H := insert v N
  have hpart : G.neighborFinset w =
      insert v ((G.neighborFinset w ∩ N) ∪ (G.neighborFinset w \ H)) := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, H]
    constructor
    · intro hzw
      by_cases hzv : z = v
      · exact Or.inl hzv
      · by_cases hzN : z ∈ N
        · exact Or.inr (Or.inl ⟨hzw, hzN⟩)
        · exact Or.inr (Or.inr ⟨hzw, by simp [hzv, hzN]⟩)
    · rintro (hzv | ⟨hzw, _⟩ | ⟨hzw, _⟩)
      · rw [hzv]; exact (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hw).symm
      · exact hzw
      · exact hzw
  have hdisj : Disjoint (G.neighborFinset w ∩ N) (G.neighborFinset w \ H) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦
      (Finset.mem_sdiff.mp hz2).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hz1).2)
  have hv_not : v ∉ (G.neighborFinset w ∩ N) ∪ (G.neighborFinset w \ H) := by
    intro hv'
    rcases Finset.mem_union.mp hv' with h1 | h2
    · exact G.notMem_neighborFinset_self v (Finset.mem_inter.mp h1).2
    · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_insert_self v N)
  have hcard := congrArg Finset.card hpart
  rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hv_not,
    Finset.card_union_of_disjoint hdisj, ← outerEdgeCount_def] at hcard
  dsimp only [N, H] at hcard
  omega

private lemma unique_outer_neighbor_adj_both {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (doubleStar 3 3).Free G)
    {v u : V} (hu : u ∈ G.neighborFinset v) (hdu : G.degree u = 4)
    (hudeg : (G.neighborFinset u ∩ G.neighborFinset v).card = 2) :
    ∃ x ∉ insert v (G.neighborFinset v), G.Adj u x ∧
      (G.degree x = 5 → ∀ p ∈ G.neighborFinset u ∩ G.neighborFinset v, G.Adj x p) ∧
      (G.degree x = 4 → ∃ p ∈ G.neighborFinset u ∩ G.neighborFinset v, G.Adj x p) := by
  classical
  let N := G.neighborFinset v
  let H := insert v N
  change (G.neighborFinset u ∩ N).card = 2 at hudeg
  have hsplit := outer_deg_split_s33 G hu
  have hout1 : outerEdgeCount G H u = 1 := by
    change G.degree u = 1 + (G.neighborFinset u ∩ N).card + outerEdgeCount G H u at hsplit
    omega
  rw [outerEdgeCount_def] at hout1
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hout1
  have hx_mem : x ∈ G.neighborFinset u \ H := hx_eq ▸ Finset.mem_singleton_self x
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hx_mem).1
  have hxH : x ∉ H := (Finset.mem_sdiff.mp hx_mem).2
  have hnvx : ¬ G.Adj v x := fun h ↦
    hxH (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x).mpr h))
  have hinter_sub : G.neighborFinset u ∩ G.neighborFinset x ⊆ G.neighborFinset u ∩ N := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzu, hzx⟩
    have hxz : G.Adj x z := (G.mem_neighborFinset x z).mp hzx
    by_cases hzv : z = v
    · exact absurd (hzv ▸ hxz.symm) hnvx
    · by_cases hzH : z ∈ H
      · exact Finset.mem_inter.mpr ⟨hzu, (Finset.mem_insert.mp hzH).resolve_left hzv⟩
      · have hz_mem : z ∈ G.neighborFinset u \ H := Finset.mem_sdiff.mpr ⟨hzu, hzH⟩
        rw [hx_eq, Finset.mem_singleton] at hz_mem
        exact absurd hz_mem (fun h ↦ G.notMem_neighborFinset_self x (h ▸ hzx))
  refine ⟨x, hxH, hux, ?_, ?_⟩
  · intro hdx5 p hp
    have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hux (by omega) (by omega)
    have hcard_le := Finset.card_le_card hinter_sub
    have heq : G.neighborFinset u ∩ G.neighborFinset x = G.neighborFinset u ∩ N :=
      Finset.eq_of_subset_of_card_le hinter_sub (by omega)
    have hmem : p ∈ G.neighborFinset u ∩ G.neighborFinset x := heq ▸ hp
    exact (G.mem_neighborFinset x p).mp (Finset.mem_inter.mp hmem).2
  · intro hdx4
    have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hux (by omega) (by omega)
    have hpos : 0 < (G.neighborFinset u ∩ G.neighborFinset x).card := by omega
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact ⟨p, hinter_sub hp, (G.mem_neighborFinset x p).mp (Finset.mem_inter.mp hp).2⟩

private lemma k33_singleton_absurd {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar)
    {a₁ a₂ a₃ b₁ b₂ b₃ : V}
    (ha : a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃) (hb : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₂ ≠ b₃)
    (hdisj : Disjoint ({a₁, a₂, a₃} : Finset V) ({b₁, b₂, b₃} : Finset V))
    (hadj : (G.Adj a₁ b₁ ∧ G.Adj a₁ b₂ ∧ G.Adj a₁ b₃) ∧
      (G.Adj a₂ b₁ ∧ G.Adj a₂ b₂ ∧ G.Adj a₂ b₃) ∧
      (G.Adj a₃ b₁ ∧ G.Adj a₃ b₂ ∧ G.Adj a₃ b₃)) : False := by
  let B : Fin 3 ⊕ Fin 3 → Set V
    | .inl 0 => {a₁} | .inl 1 => {a₂} | .inl 2 => {a₃}
    | .inr 0 => {b₁} | .inr 1 => {b₂} | .inr 2 => {b₃}
  have hsing : ∀ z : V, (G.induce ({z} : Set V)).Connected := fun z ↦
    { preconnected := fun ⟨p, hp⟩ ⟨q, hq⟩ ↦ by
        rw [Set.mem_singleton_iff] at hp hq; subst hp hq; exact SimpleGraph.Reachable.refl _
      nonempty := ⟨⟨z, Set.mem_singleton z⟩⟩ }
  have hdisj_elem : ∀ a ∈ ({a₁, a₂, a₃} : Finset V), a ∉ ({b₁, b₂, b₃} : Finset V) :=
    fun a h ↦ Finset.disjoint_left.mp hdisj h
  have hminor : IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
    rw [isMinor_iff]
    refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · rintro (i | j)
      · fin_cases i <;> simp [B]
      · fin_cases j <;> simp [B]
    · rintro (i | j)
      · fin_cases i <;> exact hsing _
      · fin_cases j <;> exact hsing _
    · intro p q hpq
      rw [Set.disjoint_left]
      intro z hzp hzq
      rcases p with i | j <;> rcases q with i' | j'
      · fin_cases i <;> fin_cases i' <;> simp only [B, Set.mem_singleton_iff] at hzp hzq
        · exact hpq rfl
        · exact ha.1 (hzp.symm.trans hzq)
        · exact ha.2.1 (hzp.symm.trans hzq)
        · exact ha.1.symm (hzp.symm.trans hzq)
        · exact hpq rfl
        · exact ha.2.2 (hzp.symm.trans hzq)
        · exact ha.2.1.symm (hzp.symm.trans hzq)
        · exact ha.2.2.symm (hzp.symm.trans hzq)
        · exact hpq rfl
      · fin_cases i <;> fin_cases j' <;> simp only [B, Set.mem_singleton_iff] at hzp hzq <;>
          exact hdisj_elem z (by simp [hzp]) (by simp [hzq])
      · fin_cases j <;> fin_cases i' <;> simp only [B, Set.mem_singleton_iff] at hzp hzq <;>
          exact hdisj_elem z (by simp [hzq]) (by simp [hzp])
      · fin_cases j <;> fin_cases j' <;> simp only [B, Set.mem_singleton_iff] at hzp hzq
        · exact hpq rfl
        · exact hb.1 (hzp.symm.trans hzq)
        · exact hb.2.1 (hzp.symm.trans hzq)
        · exact hb.1.symm (hzp.symm.trans hzq)
        · exact hpq rfl
        · exact hb.2.2 (hzp.symm.trans hzq)
        · exact hb.2.1.symm (hzp.symm.trans hzq)
        · exact hb.2.2.symm (hzp.symm.trans hzq)
        · exact hpq rfl
    · intro p q hpq
      have hpair : ∀ i j : Fin 3, ∃ a ∈ B (.inl i), ∃ b ∈ B (.inr j), G.Adj a b := by
        intro i j
        fin_cases i <;> fin_cases j
        · exact ⟨a₁, rfl, b₁, rfl, hadj.1.1⟩
        · exact ⟨a₁, rfl, b₂, rfl, hadj.1.2.1⟩
        · exact ⟨a₁, rfl, b₃, rfl, hadj.1.2.2⟩
        · exact ⟨a₂, rfl, b₁, rfl, hadj.2.1.1⟩
        · exact ⟨a₂, rfl, b₂, rfl, hadj.2.1.2.1⟩
        · exact ⟨a₂, rfl, b₃, rfl, hadj.2.1.2.2⟩
        · exact ⟨a₃, rfl, b₁, rfl, hadj.2.2.1⟩
        · exact ⟨a₃, rfl, b₂, rfl, hadj.2.2.2.1⟩
        · exact ⟨a₃, rfl, b₃, rfl, hadj.2.2.2.2⟩
      rcases p with i | j <;> rcases q with i' | j'
      · simp at hpq
      · exact hpair i j'
      · obtain ⟨a, ha, b, hb, hab⟩ := hpair i' j
        exact ⟨b, hb, a, ha, hab.symm⟩
      · simp at hpq
  exact hpl.not_isMinor_completeBipartiteGraph_fin3 hminor

private lemma cm5_a0_m3_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    (hmax5 : ∀ w : V, G.degree w ≤ 5) (hmin4 : ∀ w : V, 4 ≤ G.degree w)
    (hB4 : (Finset.univ.filter fun w : V ↦ G.degree w = 4).card ≤ 3)
    {v : V} (hdv : G.degree v = 5)
    (hS5_card : (G.neighborFinset v ∩ Finset.univ.filter fun w : V ↦ G.degree w = 5).card = 3) :
    False := by
  classical
  let B₄ := Finset.univ.filter fun w : V ↦ G.degree w = 4
  let B₅ := Finset.univ.filter fun w : V ↦ G.degree w = 5
  let N := G.neighborFinset v
  let H := insert v N
  let S₅ := N ∩ B₅
  let S₄ := N ∩ B₄
  have hB4' : B₄.card ≤ 3 := by convert hB4
  have hS5_card' : S₅.card = 3 := by convert hS5_card
  have hN_card : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdv]
  have hdisj_S : Disjoint S₅ S₄ := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
    have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
  have hS_union : S₅ ∪ S₄ = N := by
    ext w; simp only [S₅, S₄, B₅, B₄, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw; have h4 := hmin4 w; have h5 := hmax5 w
      rcases (by omega : G.degree w = 5 ∨ G.degree w = 4) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  have hS4_card : S₄.card = 2 := by
    have := Finset.card_union_of_disjoint hdisj_S; rw [hS_union, hN_card, hS5_card'] at this; omega
  have hS5_deg : ∀ s ∈ S₅, 3 ≤ (G.neighborFinset s ∩ N).card ∧
      (G.neighborFinset s ∩ N).card ≤ 4 := fun s hs ↦ by
    have hvs : G.Adj v s := (G.mem_neighborFinset v s).mp (Finset.inter_subset_left hs)
    have hds : G.degree s = 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
    have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvs (by omega) (by omega)
    have hsub : G.neighborFinset s ∩ N ⊆ N.erase s := fun z hz ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ G.notMem_neighborFinset_self s (h ▸ (Finset.mem_inter.mp hz).1),
        (Finset.mem_inter.mp hz).2⟩
    have hle := (Finset.card_le_card hsub).trans
      (by rw [Finset.card_erase_of_mem (Finset.inter_subset_left hs), hN_card])
    rw [Finset.inter_comm] at hcomm
    change G.degree v + G.degree s ≤ 3 + 3 + 1 + (G.neighborFinset s ∩ N).card at hcomm
    omega
  have hS4_deg : ∀ u ∈ S₄, (G.neighborFinset u ∩ N).card = 2 := fun u hu ↦ by
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.inter_subset_left hu)
    have hdu : G.degree u = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvu (by omega) (by omega)
    by_contra hne
    rw [Finset.inter_comm] at hcomm
    change G.degree v + G.degree u ≤ 3 + 3 + 1 + (G.neighborFinset u ∩ N).card at hcomm
    have hu_ge3 : 3 ≤ (G.neighborFinset u ∩ N).card := by omega
    let S' := insert u S₅
    have hu_not_S5 : u ∉ S₅ := Finset.disjoint_right.mp hdisj_S hu
    have hS'_sub : S' ⊆ N := Finset.insert_subset_iff.mpr
      ⟨Finset.inter_subset_left hu, Finset.inter_subset_left⟩
    have hS'_card : S'.card = 4 := by rw [Finset.card_insert_of_notMem hu_not_S5, hS5_card']
    have hS'_deg : ∀ w ∈ S', 3 ≤ (G.neighborFinset w ∩ N).card := fun w hw ↦ by
      rcases Finset.mem_insert.mp hw with rfl | hw5
      · exact hu_ge3
      · exact (hS5_deg w hw5).1
    have hdiff1 : (S₄.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu, hS4_card]
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hy_mem : y ∈ S₄.erase u := hy_eq ▸ Finset.mem_singleton_self y
    have hyS4 : y ∈ S₄ := Finset.erase_subset _ _ hy_mem
    have hyu : y ≠ u := (Finset.mem_erase.mp hy_mem).1
    have hyN : y ∈ N := Finset.inter_subset_left hyS4
    have hy_not_S' : y ∉ S' := fun hy' ↦ by
      rcases Finset.mem_insert.mp hy' with rfl | hy5
      · exact hyu rfl
      · exact Finset.disjoint_left.mp hdisj_S hy5 hyS4
    have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hyN
    have hdy : G.degree y = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hyS4).2).2
    have hy_comm := card_commonNeighbors_ge_of_doubleStar_free hfree hvy (by omega) (by omega)
    rw [Finset.inter_comm] at hy_comm
    exact outerplanar_five_four_ge3_absurd hpl hdv hS'_sub hS'_card hS'_deg hyN hy_not_S'
      (by omega)
  have hsum_N := two_mul_card_edgeFinset_neighborSet G v
  have houter := outerplanar_subset_edge_bound_s33 hpl v (Finset.Subset.refl N)
  have hedge_iso := card_edgeFinset_induce_neighborFinset G v
  have hNv_card : (G.neighborFinset v).card = 5 := hN_card
  dsimp only [N] at houter hedge_iso
  rw [hNv_card] at houter
  norm_num at houter
  have hsum_14 : ∑ w ∈ N, (G.neighborFinset w ∩ N).card = 14 := by
    have hS5_ge9 : 9 ≤ ∑ s ∈ S₅, (G.neighborFinset s ∩ N).card := by
      calc 9 = ∑ _s ∈ S₅, 3 := by simp [hS5_card']
        _ ≤ _ := Finset.sum_le_sum fun s hs ↦ (hS5_deg s hs).1
    have hS4_eq4 : ∑ u ∈ S₄, (G.neighborFinset u ∩ N).card = 4 := by
      calc _ = ∑ _u ∈ S₄, 2 := Finset.sum_congr rfl hS4_deg
        _ = 4 := by simp [hS4_card]
    have hpart_sum : ∑ w ∈ N, (G.neighborFinset w ∩ N).card =
        (∑ s ∈ S₅, (G.neighborFinset s ∩ N).card) + ∑ u ∈ S₄, (G.neighborFinset u ∩ N).card := by
      have hpart_sum' : ∑ w ∈ S₅ ∪ S₄, (G.neighborFinset w ∩ N).card =
          (∑ s ∈ S₅, (G.neighborFinset s ∩ N).card) + ∑ u ∈ S₄, (G.neighborFinset u ∩ N).card :=
        Finset.sum_union hdisj_S
      rwa [hS_union] at hpart_sum'
    dsimp only [N] at hS5_ge9 hS4_eq4 hpart_sum ⊢
    omega
  have hS5_sum10 : ∑ s ∈ S₅, (G.neighborFinset s ∩ N).card = 10 := by
    have hS4_eq4 : ∑ u ∈ S₄, (G.neighborFinset u ∩ N).card = 4 := by
      calc _ = ∑ _u ∈ S₄, 2 := Finset.sum_congr rfl hS4_deg
        _ = 4 := by simp [hS4_card]
    have hpart_sum' : ∑ w ∈ S₅ ∪ S₄, (G.neighborFinset w ∩ N).card =
        (∑ s ∈ S₅, (G.neighborFinset s ∩ N).card) + ∑ u ∈ S₄, (G.neighborFinset u ∩ N).card :=
      Finset.sum_union hdisj_S
    rw [hS_union] at hpart_sum'
    omega
  have hs0_ex : ∃ s₀ ∈ S₅, (G.neighborFinset s₀ ∩ N).card = 4 := by
    by_contra hnone; push Not at hnone
    have hle3 : ∀ s ∈ S₅, (G.neighborFinset s ∩ N).card ≤ 3 := fun s hs ↦ by
      have := (hS5_deg s hs).2; have := hnone s hs; omega
    have hsum_le9 : ∑ s ∈ S₅, (G.neighborFinset s ∩ N).card ≤ 9 := by
      calc _ ≤ ∑ _s ∈ S₅, 3 := Finset.sum_le_sum hle3
        _ = 9 := by simp [hS5_card']
    omega
  obtain ⟨s₀, hs₀, hs₀_deg4⟩ := hs0_ex
  have hs₀_N : s₀ ∈ N := Finset.inter_subset_left hs₀
  have hs₀_full : G.neighborFinset s₀ ∩ N = N.erase s₀ :=
    Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ G.notMem_neighborFinset_self s₀ (h ▸ (Finset.mem_inter.mp hz).1),
        (Finset.mem_inter.mp hz).2⟩)
      (by rw [Finset.card_erase_of_mem hs₀_N, hN_card, hs₀_deg4])
  have hs₀_adj : ∀ z ∈ N, z ≠ s₀ → G.Adj s₀ z := fun z hz hne ↦
    (G.mem_neighborFinset s₀ z).mp
      (Finset.mem_inter.mp (hs₀_full ▸ Finset.mem_erase.mpr ⟨hne, hz⟩)).1
  have hs₀_no_out : ∀ x ∉ H, ¬ G.Adj s₀ x := fun x hxH hadj ↦ by
    have hsplit := outer_deg_split_s33 G hs₀_N
    have hds₀ : G.degree s₀ = 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hs₀).2).2
    have hout0 : outerEdgeCount G H s₀ = 0 := by
      change G.degree s₀ = 1 + (G.neighborFinset s₀ ∩ N).card + outerEdgeCount G H s₀ at hsplit
      omega
    have hx_in : x ∈ G.neighborFinset s₀ \ H :=
      Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset s₀ x).mpr hadj, hxH⟩
    rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hout0
    exact hout0 x hx_in
  obtain ⟨u₁, u₂, hu12, hS4_eq⟩ := Finset.card_eq_two.mp hS4_card
  have hu1_S4 : u₁ ∈ S₄ := by rw [hS4_eq]; simp
  have hu2_S4 : u₂ ∈ S₄ := by rw [hS4_eq]; simp
  have hu1_N : u₁ ∈ N := Finset.inter_subset_left hu1_S4
  have hu2_N : u₂ ∈ N := Finset.inter_subset_left hu2_S4
  have hu1_ne_s0 : u₁ ≠ s₀ := fun h ↦ Finset.disjoint_left.mp hdisj_S (h ▸ hs₀) hu1_S4
  have hu2_ne_s0 : u₂ ≠ s₀ := fun h ↦ Finset.disjoint_left.mp hdisj_S (h ▸ hs₀) hu2_S4
  have hS5_erase : (S₅.erase s₀).card = 2 := by rw [Finset.card_erase_of_mem hs₀, hS5_card']
  obtain ⟨s₁, s₂, hs12, hS5_eq⟩ := Finset.card_eq_two.mp hS5_erase
  have hs1_mem : s₁ ∈ S₅.erase s₀ := by rw [hS5_eq]; simp
  have hs2_mem : s₂ ∈ S₅.erase s₀ := by rw [hS5_eq]; simp
  have hs1_S5 : s₁ ∈ S₅ := Finset.erase_subset _ _ hs1_mem
  have hs2_S5 : s₂ ∈ S₅ := Finset.erase_subset _ _ hs2_mem
  have hs1_N : s₁ ∈ N := Finset.inter_subset_left hs1_S5
  have hs2_N : s₂ ∈ N := Finset.inter_subset_left hs2_S5
  have hs1_ne_s0 : s₁ ≠ s₀ := (Finset.mem_erase.mp hs1_mem).1
  have hs2_ne_s0 : s₂ ≠ s₀ := (Finset.mem_erase.mp hs2_mem).1
  have hs1_ne_u1 : s₁ ≠ u₁ := fun h ↦ Finset.disjoint_left.mp hdisj_S hs1_S5 (h ▸ hu1_S4)
  have hs1_ne_u2 : s₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hdisj_S hs1_S5 (h ▸ hu2_S4)
  have hs2_ne_u1 : s₂ ≠ u₁ := fun h ↦ Finset.disjoint_left.mp hdisj_S hs2_S5 (h ▸ hu1_S4)
  have hs2_ne_u2 : s₂ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hdisj_S hs2_S5 (h ▸ hu2_S4)
  have hN_erase_eq : N.erase s₀ = {s₁, s₂, u₁, u₂} := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzs0, hzN⟩
      rw [← hS_union, Finset.mem_union] at hzN
      rcases hzN with hz5 | hz4
      · have : z ∈ S₅.erase s₀ := Finset.mem_erase.mpr ⟨hzs0, hz5⟩
        rw [hS5_eq] at this
        rcases Finset.mem_insert.mp this with rfl | hmem
        · simp
        · rw [Finset.mem_singleton.mp hmem]; simp
      · rw [hS4_eq] at hz4
        rcases Finset.mem_insert.mp hz4 with rfl | hmem
        · simp
        · rw [Finset.mem_singleton.mp hmem]; simp
    · rw [Finset.card_erase_of_mem hs₀_N, hN_card,
        Finset.card_insert_of_notMem (by simp [hs12, hs1_ne_u1, hs1_ne_u2]),
        Finset.card_insert_of_notMem (by simp [hs2_ne_u1, hs2_ne_u2]), Finset.card_pair hu12]
  have hnu12 : ¬ G.Adj u₁ u₂ := fun hadj ↦ by
    have hu1_eq : G.neighborFinset u₁ ∩ N = {s₀, u₂} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ s₀).mpr (hs₀_adj u₁ hu1_N hu1_ne_s0).symm,
          hs₀_N⟩, Finset.singleton_subset_iff.mpr
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr hadj, hu2_N⟩)⟩)
        (by rw [Finset.card_pair hu2_ne_s0.symm, hS4_deg u₁ hu1_S4])
    have hu2_eq : G.neighborFinset u₂ ∩ N = {s₀, u₁} := by
      symm
      refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ s₀).mpr (hs₀_adj u₂ hu2_N hu2_ne_s0).symm,
          hs₀_N⟩, Finset.singleton_subset_iff.mpr
            (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr hadj.symm, hu1_N⟩)⟩)
        (by rw [Finset.card_pair hu1_ne_s0.symm, hS4_deg u₂ hu2_S4])
    have hs1_sub : G.neighborFinset s₁ ∩ N ⊆ {s₀, s₂} := fun z hz ↦ by
      rcases Finset.mem_inter.mp hz with ⟨hz1, hzN⟩
      by_cases hzs0 : z = s₀
      · simp [hzs0]
      · have hmem : z ∈ ({s₁, s₂, u₁, u₂} : Finset V) :=
          hN_erase_eq ▸ Finset.mem_erase.mpr ⟨hzs0, hzN⟩
        rcases Finset.mem_insert.mp hmem with hzs1 | hmem'
        · exact absurd (hzs1 ▸ hz1) (G.notMem_neighborFinset_self s₁)
        · rcases Finset.mem_insert.mp hmem' with hzs2 | hmem''
          · simp [hzs2]
          · rcases Finset.mem_insert.mp hmem'' with hzu1 | hmem'''
            · have hs1u : s₁ ∈ G.neighborFinset u₁ ∩ N := Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset u₁ s₁).mpr
                  (hzu1 ▸ ((G.mem_neighborFinset s₁ z).mp hz1).symm), hs1_N⟩
              rw [hu1_eq] at hs1u
              rcases Finset.mem_insert.mp hs1u with h | h
              · exact absurd h hs1_ne_s0
              · rw [Finset.mem_singleton] at h; exact absurd h hs1_ne_u2
            · have hzu2 : z = u₂ := Finset.mem_singleton.mp hmem'''
              have hs1u : s₁ ∈ G.neighborFinset u₂ ∩ N := Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset u₂ s₁).mpr
                  (hzu2 ▸ ((G.mem_neighborFinset s₁ z).mp hz1).symm), hs1_N⟩
              rw [hu2_eq] at hs1u
              rcases Finset.mem_insert.mp hs1u with h | h
              · exact absurd h hs1_ne_s0
              · rw [Finset.mem_singleton] at h; exact absurd h hs1_ne_u1
    have hcard_s1 := (Finset.card_le_card hs1_sub).trans Finset.card_le_two
    have := (hS5_deg s₁ hs1_S5).1; omega
  have hu1_hit_S5 : ∃ t₁ ∈ S₅.erase s₀, G.Adj u₁ t₁ := by
    have hsub : G.neighborFinset u₁ ∩ N ⊆ {s₀, s₁, s₂} := fun z hz ↦ by
      rcases Finset.mem_inter.mp hz with ⟨hzu, hzN⟩
      by_cases hzs0 : z = s₀
      · simp [hzs0]
      · have hmem : z ∈ ({s₁, s₂, u₁, u₂} : Finset V) :=
          hN_erase_eq ▸ Finset.mem_erase.mpr ⟨hzs0, hzN⟩
        rcases Finset.mem_insert.mp hmem with hzs1 | hmem'
        · simp [hzs1]
        · rcases Finset.mem_insert.mp hmem' with hzs2 | hmem''
          · simp [hzs2]
          · rcases Finset.mem_insert.mp hmem'' with hzu1 | hmem'''
            · exact absurd (hzu1 ▸ hzu) (G.notMem_neighborFinset_self u₁)
            · have hzu2 : z = u₂ := Finset.mem_singleton.mp hmem'''
              exact absurd ((G.mem_neighborFinset u₁ u₂).mp (hzu2 ▸ hzu)) hnu12
    by_contra hnone; push Not at hnone
    have hsub1 : G.neighborFinset u₁ ∩ N ⊆ {s₀} := fun z hz ↦ by
      rcases Finset.mem_insert.mp (hsub hz) with hzs0 | h'
      · simp [hzs0]
      · rcases Finset.mem_insert.mp h' with hzs1 | h''
        · exact absurd ((G.mem_neighborFinset u₁ s₁).mp (hzs1 ▸ (Finset.mem_inter.mp hz).1))
            (hnone s₁ hs1_mem)
        · have hzs2 : z = s₂ := Finset.mem_singleton.mp h''
          exact absurd ((G.mem_neighborFinset u₁ s₂).mp (hzs2 ▸ (Finset.mem_inter.mp hz).1))
            (hnone s₂ hs2_mem)
    have hc1 := (Finset.card_le_card hsub1).trans_eq (Finset.card_singleton s₀)
    have := hS4_deg u₁ hu1_S4; omega
  obtain ⟨t₁, ht1_mem, hu1_t1⟩ := hu1_hit_S5
  have ht1_S5 : t₁ ∈ S₅ := Finset.erase_subset _ _ ht1_mem
  have ht1_ne_s0 : t₁ ≠ s₀ := (Finset.mem_erase.mp ht1_mem).1
  have ht1_N : t₁ ∈ N := Finset.inter_subset_left ht1_S5
  have ht1_ne_u1 : t₁ ≠ u₁ := fun h ↦ Finset.disjoint_left.mp hdisj_S ht1_S5 (h ▸ hu1_S4)
  have ht1_ne_u2 : t₁ ≠ u₂ := fun h ↦ Finset.disjoint_left.mp hdisj_S ht1_S5 (h ▸ hu2_S4)
  have hu1_nbrs : G.neighborFinset u₁ ∩ N = {s₀, t₁} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ s₀).mpr (hs₀_adj u₁ hu1_N hu1_ne_s0).symm,
        hs₀_N⟩, Finset.singleton_subset_iff.mpr
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ t₁).mpr hu1_t1, ht1_N⟩)⟩)
      (by rw [Finset.card_pair ht1_ne_s0.symm, hS4_deg u₁ hu1_S4])
  have hdu1 : G.degree u₁ = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu1_S4).2).2
  have hdu2 : G.degree u₂ = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu2_S4).2).2
  obtain ⟨x₁, hx1H, hu1_x1, hx1_5, hx1_4⟩ :=
    unique_outer_neighbor_adj_both hfree hu1_N hdu1 (hS4_deg u₁ hu1_S4)
  obtain ⟨x₂, hx2H, hu2_x2, hx2_5, _⟩ :=
    unique_outer_neighbor_adj_both hfree hu2_N hdu2 (hS4_deg u₂ hu2_S4)
  have hx1_deg4 : G.degree x₁ = 4 := by
    have h4 := hmin4 x₁; have h5 := hmax5 x₁
    by_contra hne4
    have hx1_5' : G.degree x₁ = 5 := by omega
    have hxs0 := hx1_5 hx1_5' s₀ (by rw [hu1_nbrs]; simp)
    exact hs₀_no_out x₁ hx1H hxs0.symm
  have hx2_deg4 : G.degree x₂ = 4 := by
    have h4 := hmin4 x₂; have h5 := hmax5 x₂
    by_contra hne4
    have hx2_5' : G.degree x₂ = 5 := by omega
    have hxs0 := hx2_5 hx2_5' s₀ (Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset u₂ s₀).mpr (hs₀_adj u₂ hu2_N hu2_ne_s0).symm, hs₀_N⟩)
    exact hs₀_no_out x₂ hx2H hxs0.symm
  have hx12_eq : x₁ = x₂ := by
    by_contra hne
    have hsub : ({u₁, u₂, x₁, x₂} : Finset V) ⊆ B₄ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact (Finset.mem_inter.mp hu1_S4).2
      · exact (Finset.mem_inter.mp hu2_S4).2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1_deg4⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2_deg4⟩
    have hu1_not : u₁ ∉ ({u₂, x₁, x₂} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hu12, fun h ↦ hx1H (by rw [← h]; exact Finset.mem_insert_of_mem hu1_N),
        fun h ↦ hx2H (by rw [← h]; exact Finset.mem_insert_of_mem hu1_N)⟩
    have hu2_not : u₂ ∉ ({x₁, x₂} : Finset V) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h ↦ hx1H (by rw [← h]; exact Finset.mem_insert_of_mem hu2_N),
        fun h ↦ hx2H (by rw [← h]; exact Finset.mem_insert_of_mem hu2_N)⟩
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu1_not, Finset.card_insert_of_notMem hu2_not,
      Finset.card_pair hne] at h4
    omega
  subst hx12_eq
  obtain ⟨p, hp_mem, hxp⟩ := hx1_4 hx1_deg4
  have hp_t1 : p = t₁ := by
    rw [hu1_nbrs] at hp_mem
    rcases Finset.mem_insert.mp hp_mem with rfl | hp'
    · exact absurd hxp.symm (hs₀_no_out x₁ hx1H)
    · exact Finset.mem_singleton.mp hp'
  subst hp_t1
  have hv_ne_s0 : v ≠ s₀ := ((G.mem_neighborFinset v s₀).mp hs₀_N).ne
  have hv_ne_x1 : v ≠ x₁ := fun h ↦ hx1H (h ▸ Finset.mem_insert_self v N)
  have hs0_ne_x1 : s₀ ≠ x₁ := fun h ↦ hx1H (h ▸ Finset.mem_insert_of_mem hs₀_N)
  have hdisj_k33 : Disjoint ({v, s₀, x₁} : Finset V) ({u₁, u₂, p} : Finset V) := by
    rw [Finset.disjoint_left]
    intro z hzl hzr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzr hzl
    have hzH : z ∈ H := by
      rcases hzr with hzu | hzu | hzp
      · rw [hzu]; exact Finset.mem_insert_of_mem hu1_N
      · rw [hzu]; exact Finset.mem_insert_of_mem hu2_N
      · rw [hzp]; exact Finset.mem_insert_of_mem ht1_N
    rcases hzl with hzv | hzs | hzx
    · rcases hzr with hzu | hzu | hzp
      · exact ((G.mem_neighborFinset v u₁).mp hu1_N).ne (hzv.symm.trans hzu)
      · exact ((G.mem_neighborFinset v u₂).mp hu2_N).ne (hzv.symm.trans hzu)
      · exact ((G.mem_neighborFinset v p).mp ht1_N).ne (hzv.symm.trans hzp)
    · rcases hzr with hzu | hzu | hzp
      · exact hu1_ne_s0 (hzu.symm.trans hzs)
      · exact hu2_ne_s0 (hzu.symm.trans hzs)
      · exact ht1_ne_s0 (hzp.symm.trans hzs)
    · exact hx1H (hzx ▸ hzH)
  exact k33_singleton_absurd hpl
    ⟨hv_ne_s0, hv_ne_x1, hs0_ne_x1⟩ ⟨hu12, ht1_ne_u1.symm, ht1_ne_u2.symm⟩ hdisj_k33
    ⟨⟨(G.mem_neighborFinset v u₁).mp hu1_N, (G.mem_neighborFinset v u₂).mp hu2_N,
        (G.mem_neighborFinset v p).mp ht1_N⟩,
      ⟨hs₀_adj u₁ hu1_N hu1_ne_s0, hs₀_adj u₂ hu2_N hu2_ne_s0, hs₀_adj p ht1_N ht1_ne_s0⟩,
      ⟨hu1_x1.symm, hu2_x2.symm, hxp⟩⟩

private lemma cm5_a0_m2_absurd {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    (hmax5 : ∀ w : V, G.degree w ≤ 5) (hmin4 : ∀ w : V, 4 ≤ G.degree w)
    (hB4 : (Finset.univ.filter fun w : V ↦ G.degree w = 4).card ≤ 3)
    {v : V} (hdv : G.degree v = 5)
    (hS5_card : (G.neighborFinset v ∩ Finset.univ.filter fun w : V ↦ G.degree w = 5).card = 2) :
    False := by
  classical
  let B₄ := Finset.univ.filter fun w : V ↦ G.degree w = 4
  let B₅ := Finset.univ.filter fun w : V ↦ G.degree w = 5
  let N := G.neighborFinset v
  let H := insert v N
  let S₅ := N ∩ B₅
  let S₄ := N ∩ B₄
  have hB4' : B₄.card ≤ 3 := by convert hB4
  have hS5_card' : S₅.card = 2 := by convert hS5_card
  have hN_card : N.card = 5 := by rw [G.card_neighborFinset_eq_degree, hdv]
  have hdisj_S : Disjoint S₅ S₄ := Finset.disjoint_left.mpr fun w h1 h2 ↦ by
    have := (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
  have hS_union : S₅ ∪ S₄ = N := by
    ext w; simp only [S₅, S₄, B₅, B₄, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw; have h4 := hmin4 w; have h5 := hmax5 w
      rcases (by omega : G.degree w = 5 ∨ G.degree w = 4) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  have hS4_card : S₄.card = 3 := by
    have := Finset.card_union_of_disjoint hdisj_S; rw [hS_union, hN_card, hS5_card'] at this; omega
  have hB4_eq : B₄ = S₄ := by
    symm
    refine Finset.eq_of_subset_of_card_le Finset.inter_subset_right ?_
    rw [hS4_card]; exact hB4'
  have hout_deg5 : ∀ x ∉ H, G.degree x = 5 := fun x hxH ↦ by
    have h4 := hmin4 x; have h5 := hmax5 x
    by_contra hne5
    have hxB4 : x ∈ B₄ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [hB4_eq] at hxB4
    exact hxH (Finset.mem_insert_of_mem (Finset.inter_subset_left hxB4))
  have hS5_deg : ∀ s ∈ S₅, 3 ≤ (G.neighborFinset s ∩ N).card ∧
      (G.neighborFinset s ∩ N).card ≤ 4 := fun s hs ↦ by
    have hvs : G.Adj v s := (G.mem_neighborFinset v s).mp (Finset.inter_subset_left hs)
    have hds : G.degree s = 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
    have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvs (by omega) (by omega)
    have hsub : G.neighborFinset s ∩ N ⊆ N.erase s := fun z hz ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ G.notMem_neighborFinset_self s (h ▸ (Finset.mem_inter.mp hz).1),
        (Finset.mem_inter.mp hz).2⟩
    have hle := (Finset.card_le_card hsub).trans
      (by rw [Finset.card_erase_of_mem (Finset.inter_subset_left hs), hN_card])
    rw [Finset.inter_comm] at hcomm
    change G.degree v + G.degree s ≤ 3 + 3 + 1 + (G.neighborFinset s ∩ N).card at hcomm
    omega
  have hS4_deg : ∀ u ∈ S₄, 2 ≤ (G.neighborFinset u ∩ N).card ∧
      (G.neighborFinset u ∩ N).card ≤ 3 := fun u hu ↦ by
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.inter_subset_left hu)
    have hdu : G.degree u = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    have hcomm := card_commonNeighbors_ge_of_doubleStar_free hfree hvu (by omega) (by omega)
    have hsplit := outer_deg_split_s33 G (Finset.inter_subset_left hu)
    rw [Finset.inter_comm] at hcomm
    change G.degree v + G.degree u ≤ 3 + 3 + 1 + (G.neighborFinset u ∩ N).card at hcomm
    change G.degree u = 1 + (G.neighborFinset u ∩ N).card + outerEdgeCount G H u at hsplit; omega
  have hsum_N := two_mul_card_edgeFinset_neighborSet G v
  have houter := outerplanar_subset_edge_bound_s33 hpl v (Finset.Subset.refl N)
  have hedge_iso := card_edgeFinset_induce_neighborFinset G v
  have hNv_card : (G.neighborFinset v).card = 5 := hN_card
  dsimp only [N] at houter hedge_iso
  rw [hNv_card] at houter
  norm_num at houter
  have hsum_N_fold : ∑ w ∈ N, (G.neighborFinset w ∩ N).card =
      2 * (G.induce (N : Set V)).edgeFinset.card := by
    dsimp only [N]; omega
  have houter7 : (G.induce (N : Set V)).edgeFinset.card ≤ 7 := by
    dsimp only [N]; omega
  have hsum_deg_22 : ∑ w ∈ N, G.degree w = 22 := by
    rw [← hS_union, Finset.sum_union hdisj_S]
    have h5 : ∑ s ∈ S₅, G.degree s = 10 := by
      calc _ = ∑ s ∈ S₅, 5 := Finset.sum_congr rfl fun s hs ↦
            (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
        _ = 10 := by simp [hS5_card']
    have h4 : ∑ u ∈ S₄, G.degree u = 12 := by
      calc _ = ∑ u ∈ S₄, 4 := Finset.sum_congr rfl fun u hu ↦
            (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
        _ = 12 := by simp [hS4_card]
    omega
  have hbudget : (∑ w ∈ N, (G.neighborFinset w ∩ N).card) + ∑ w ∈ N, outerEdgeCount G H w = 17 := by
    have hsp : ∑ w ∈ N, G.degree w =
        ∑ w ∈ N, (1 + (G.neighborFinset w ∩ N).card + outerEdgeCount G H w) :=
      Finset.sum_congr rfl fun w hw ↦ by simpa [N, H] using outer_deg_split_s33 G hw
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      hN_card] at hsp
    omega
  have hge12 : 12 ≤ ∑ w ∈ N, (G.neighborFinset w ∩ N).card := by
    have hpart_sum' : ∑ w ∈ S₅ ∪ S₄, (G.neighborFinset w ∩ N).card =
        (∑ s ∈ S₅, (G.neighborFinset s ∩ N).card) + ∑ u ∈ S₄, (G.neighborFinset u ∩ N).card :=
      Finset.sum_union hdisj_S
    rw [hS_union] at hpart_sum'
    have h5 : 6 ≤ ∑ s ∈ S₅, (G.neighborFinset s ∩ N).card := by
      calc 6 = ∑ _s ∈ S₅, 3 := by simp [hS5_card']
        _ ≤ _ := Finset.sum_le_sum fun s hs ↦ (hS5_deg s hs).1
    have h4 : 6 ≤ ∑ u ∈ S₄, (G.neighborFinset u ∩ N).card := by
      calc 6 = ∑ _u ∈ S₄, 2 := by simp [hS4_card]
        _ ≤ _ := Finset.sum_le_sum fun u hu ↦ (hS4_deg u hu).1
    omega
  have he_cases : (G.induce (N : Set V)).edgeFinset.card = 6 ∨
      (G.induce (N : Set V)).edgeFinset.card = 7 := by
    omega
  rcases he_cases with he6 | he7
  · have hout_sum5 : ∑ w ∈ N, outerEdgeCount G H w = 5 := by omega
    have hout_le1 : ∀ w ∈ N, outerEdgeCount G H w ≤ 1 := fun w hw ↦ by
      have hsp := outer_deg_split_s33 G hw
      change G.degree w = 1 + (G.neighborFinset w ∩ N).card + outerEdgeCount G H w at hsp
      rw [← hS_union, Finset.mem_union] at hw
      rcases hw with hw5 | hw4
      · have hdw : G.degree w = 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw5).2).2
        have := (hS5_deg w hw5).1; omega
      · have hdw : G.degree w = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw4).2).2
        have := (hS4_deg w hw4).1; omega
    have hout_eq1 : ∀ w ∈ N, outerEdgeCount G H w = 1 := fun w hw ↦ by
      by_contra hlt1
      have h0 : outerEdgeCount G H w = 0 := by have := hout_le1 w hw; omega
      have hrest : ∑ z ∈ N.erase w, outerEdgeCount G H z ≤ 4 := by
        calc _ ≤ ∑ _z ∈ N.erase w, 1 := Finset.sum_le_sum fun z hz ↦
              hout_le1 z (Finset.erase_subset _ _ hz)
          _ = 4 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hw, hN_card]
      rw [← Finset.add_sum_erase _ _ hw] at hout_sum5; omega
    have hS4_deg2 : ∀ u ∈ S₄, (G.neighborFinset u ∩ N).card = 2 := fun u hu ↦ by
      have hsp := outer_deg_split_s33 G (Finset.inter_subset_left hu)
      have hdw : G.degree u = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
      have ho := hout_eq1 u (Finset.inter_subset_left hu)
      change G.degree u = 1 + (G.neighborFinset u ∩ N).card + outerEdgeCount G H u at hsp; omega
    have hS5_deg3 : ∀ s ∈ S₅, (G.neighborFinset s ∩ N).card = 3 := fun s hs ↦ by
      have hsp := outer_deg_split_s33 G (Finset.inter_subset_left hs)
      have hdw : G.degree s = 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hs).2).2
      have ho := hout_eq1 s (Finset.inter_subset_left hs)
      change G.degree s = 1 + (G.neighborFinset s ∩ N).card + outerEdgeCount G H s at hsp; omega
    obtain ⟨u₁, hu₁_S4⟩ := Finset.card_pos.mp (by omega : 0 < S₄.card)
    have hu₁_N : u₁ ∈ N := Finset.inter_subset_left hu₁_S4
    have hdu₁ : G.degree u₁ = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁_S4).2).2
    obtain ⟨x₁, hx₁_H, hu₁_x1, hx₁_5, _⟩ :=
      unique_outer_neighbor_adj_both hfree hu₁_N hdu₁ (hS4_deg2 u₁ hu₁_S4)
    have hdx₁ : G.degree x₁ = 5 := hout_deg5 x₁ hx₁_H
    have hx₁_hit_u1N : ∀ p ∈ G.neighborFinset u₁ ∩ N, G.Adj x₁ p := hx₁_5 hdx₁
    have hx₁_T_sub : insert u₁ (G.neighborFinset u₁ ∩ N) ⊆ G.neighborFinset x₁ ∩ N := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₁ _).mpr hu₁_x1.symm, hu₁_N⟩
      · exact Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset x₁ z).mpr (hx₁_hit_u1N z hz'), (Finset.mem_inter.mp hz').2⟩
    have hnot_sub_S4 : ¬ (G.neighborFinset u₁ ∩ N ⊆ S₄) := fun hsub ↦ by
      obtain ⟨s₁, s₂, hs12, hS5_eq⟩ := Finset.card_eq_two.mp hS5_card'
      have hs1_S5 : s₁ ∈ S₅ := by rw [hS5_eq]; simp
      have hs2_S5 : s₂ ∈ S₅ := by rw [hS5_eq]; simp
      have hnot_u1 : ∀ s ∈ S₅, ¬ G.Adj s u₁ := fun s hs hadj ↦ by
        have hmem : s ∈ G.neighborFinset u₁ ∩ N :=
          Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset u₁ s).mpr hadj.symm, Finset.inter_subset_left hs⟩
        exact Finset.disjoint_left.mp hdisj_S hs (hsub hmem)
      have hs_hits_both : ∀ s ∈ S₅, G.neighborFinset u₁ ∩ N ⊆ G.neighborFinset s := fun s hs ↦ by
        have hsub_s : G.neighborFinset s ∩ N ⊆
            (G.neighborFinset u₁ ∩ N) ∪ (S₅.erase s) := fun z hz ↦ by
          rcases Finset.mem_inter.mp hz with ⟨hzs, hzN⟩
          have hz_ne_s : z ≠ s := fun h ↦ G.notMem_neighborFinset_self s (h ▸ hzs)
          rw [← hS_union, Finset.mem_union] at hzN
          rcases hzN with hz5 | hz4
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hz_ne_s, hz5⟩)
          · have hzu1 : z ≠ u₁ := fun h ↦ hnot_u1 s hs (h ▸ (G.mem_neighborFinset s z).mp hzs)
            have hS4_sub : S₄ ⊆ insert u₁ (G.neighborFinset u₁ ∩ N) := fun w hw ↦ by
              by_cases hwu : w = u₁
              · rw [hwu]; exact Finset.mem_insert_self u₁ _
              · have hu_not : u₁ ∉ G.neighborFinset u₁ ∩ N :=
                  fun h ↦ G.notMem_neighborFinset_self u₁ (Finset.mem_inter.mp h).1
                have heq : insert u₁ (G.neighborFinset u₁ ∩ N) = S₄ :=
                  Finset.eq_of_subset_of_card_le
                    (Finset.insert_subset_iff.mpr ⟨hu₁_S4, hsub⟩)
                    (by rw [Finset.card_insert_of_notMem hu_not, hS4_deg2 u₁ hu₁_S4, hS4_card])
                exact heq ▸ hw
            exact Finset.mem_union_left _ ((Finset.mem_insert.mp (hS4_sub hz4)).resolve_left hzu1)
        have hdisj_u1_s : Disjoint (G.neighborFinset u₁ ∩ N) (S₅.erase s) :=
          Finset.disjoint_left.mpr fun z hz1 hz2 ↦
            Finset.disjoint_left.mp hdisj_S (Finset.erase_subset _ _ hz2) (hsub hz1)
        have heq_all : G.neighborFinset s ∩ N = (G.neighborFinset u₁ ∩ N) ∪ (S₅.erase s) :=
          Finset.eq_of_subset_of_card_le hsub_s (by
            rw [Finset.card_union_of_disjoint hdisj_u1_s, hS4_deg2 u₁ hu₁_S4,
              Finset.card_erase_of_mem hs, hS5_card', hS5_deg3 s hs])
        intro p hp
        exact (Finset.mem_inter.mp (heq_all ▸ Finset.mem_union_left _ hp)).1
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hS4_deg2 u₁ hu₁_S4]; omega)
      have hpS4 : p ∈ S₄ := hsub hp
      have hsub_p : ({u₁, s₁, s₂} : Finset V) ⊆ G.neighborFinset p ∩ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzu | hzs1 | hzs2
        · rw [hzu]
          exact Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset p u₁).mpr ((G.mem_neighborFinset u₁ p).mp
              (Finset.mem_inter.mp hp).1).symm, hu₁_N⟩
        · rw [hzs1]
          exact Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset p s₁).mpr ((G.mem_neighborFinset s₁ p).mp
              (hs_hits_both s₁ hs1_S5 hp)).symm, Finset.inter_subset_left hs1_S5⟩
        · rw [hzs2]
          exact Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset p s₂).mpr ((G.mem_neighborFinset s₂ p).mp
              (hs_hits_both s₂ hs2_S5 hp)).symm, Finset.inter_subset_left hs2_S5⟩
      have hu1_not : u₁ ∉ ({s₁, s₂} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj_S (h ▸ hs1_S5) hu₁_S4,
          fun h ↦ Finset.disjoint_left.mp hdisj_S (h ▸ hs2_S5) hu₁_S4⟩
      have hc3 := Finset.card_le_card hsub_p
      rw [Finset.card_insert_of_notMem hu1_not, Finset.card_pair hs12, hS4_deg2 p hpS4] at hc3
      omega
    have hu₂_ex : ∃ u₂ ∈ S₄, u₂ ∉ insert u₁ (G.neighborFinset u₁ ∩ N) := by
      have hlt : (S₄ ∩ insert u₁ (G.neighborFinset u₁ ∩ N)).card < S₄.card := by
        obtain ⟨q, hq1, hq2⟩ := Finset.not_subset.mp hnot_sub_S4
        have hqN : q ∈ N := (Finset.mem_inter.mp hq1).2
        have hq_not : q ∉ S₄ ∩ insert u₁ (G.neighborFinset u₁ ∩ N) := fun h ↦
          hq2 (Finset.mem_inter.mp h).1
        have hsub : S₄ ∩ insert u₁ (G.neighborFinset u₁ ∩ N) ⊆
            (insert u₁ (G.neighborFinset u₁ ∩ N)).erase q := fun z hz ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hq_not (h ▸ hz), (Finset.mem_inter.mp hz).2⟩
        have hle := (Finset.card_le_card hsub).trans
          (by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hq1),
            Finset.card_insert_of_notMem fun h ↦ G.notMem_neighborFinset_self u₁
              (Finset.mem_inter.mp h).1, hS4_deg2 u₁ hu₁_S4])
        omega
      obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_inter S₄ (insert u₁ (G.neighborFinset u₁ ∩ N))
        omega : 0 < (S₄ \ insert u₁ (G.neighborFinset u₁ ∩ N)).card)
      exact ⟨u₂, (Finset.mem_sdiff.mp hu₂).1, (Finset.mem_sdiff.mp hu₂).2⟩
    obtain ⟨u₂, hu₂_S4, hu₂_not⟩ := hu₂_ex
    have hu₂_N : u₂ ∈ N := Finset.inter_subset_left hu₂_S4
    have hdu₂ : G.degree u₂ = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₂_S4).2).2
    obtain ⟨x₂, hx₂_H, hu₂_x2, hx₂_5, _⟩ :=
      unique_outer_neighbor_adj_both hfree hu₂_N hdu₂ (hS4_deg2 u₂ hu₂_S4)
    have hx_uniq : ∀ z ∈ N, ∀ y ∉ H, G.Adj z y → G.Adj z x₁ → y = x₁ := fun z hz y hyH hzy hzx1 ↦ by
      have ho1 := hout_eq1 z hz
      rw [outerEdgeCount_def] at ho1
      obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp ho1
      have hy_mem : y ∈ G.neighborFinset z \ H := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset z y).mpr hzy, hyH⟩
      have hx1_mem : x₁ ∈ G.neighborFinset z \ H := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset z x₁).mpr hzx1, hx₁_H⟩
      rw [hx₀, Finset.mem_singleton] at hy_mem hx1_mem
      exact hy_mem.trans hx1_mem.symm
    have hx2_eq_x1 : x₂ = x₁ := by
      by_contra hne
      have hx₂_T_sub : insert u₂ (G.neighborFinset u₂ ∩ N) ⊆ G.neighborFinset x₂ ∩ N := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₂ _).mpr hu₂_x2.symm, hu₂_N⟩
        · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₂ z).mpr
            (hx₂_5 (hout_deg5 x₂ hx₂_H) z hz'), (Finset.mem_inter.mp hz').2⟩
      have hdisj_x : Disjoint (insert u₁ (G.neighborFinset u₁ ∩ N))
          (insert u₂ (G.neighborFinset u₂ ∩ N)) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          have hzN : z ∈ N := (hx₁_T_sub hz1 |> Finset.mem_inter.mp).2
          have hzx1 : G.Adj z x₁ := ((G.mem_neighborFinset x₁ z).mp
            (hx₁_T_sub hz1 |> Finset.mem_inter.mp).1).symm
          have hzx2 : G.Adj z x₂ := ((G.mem_neighborFinset x₂ z).mp
            (hx₂_T_sub hz2 |> Finset.mem_inter.mp).1).symm
          exact hne (hx_uniq z hzN x₂ hx₂_H hzx2 hzx1)
      have hcard_disj := Finset.card_le_card
        (Finset.union_subset (Finset.Subset.trans hx₁_T_sub Finset.inter_subset_right)
          (Finset.Subset.trans hx₂_T_sub Finset.inter_subset_right))
      rw [Finset.card_union_of_disjoint hdisj_x,
        Finset.card_insert_of_notMem fun h ↦ G.notMem_neighborFinset_self u₁
          (Finset.mem_inter.mp h).1,
        Finset.card_insert_of_notMem fun h ↦ G.notMem_neighborFinset_self u₂
          (Finset.mem_inter.mp h).1,
        hS4_deg2 u₁ hu₁_S4, hS4_deg2 u₂ hu₂_S4, hN_card] at hcard_disj
      omega
    have hx₁_ge4 : 4 ≤ (G.neighborFinset x₁ ∩ N).card := by
      have hsub : insert u₂ (insert u₁ (G.neighborFinset u₁ ∩ N)) ⊆
          G.neighborFinset x₁ ∩ N := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₁ u₂).mpr
          (hx2_eq_x1 ▸ hu₂_x2.symm), hu₂_N⟩, hx₁_T_sub⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu₂_not, Finset.card_insert_of_notMem
        fun h ↦ G.notMem_neighborFinset_self u₁ (Finset.mem_inter.mp h).1,
        hS4_deg2 u₁ hu₁_S4] at hle
      omega
    by_cases hall5 : (G.neighborFinset x₁ ∩ N).card = 5
    · have hH1_edges : (G.induce ((insert x₁ H : Finset V) : Set V)).edgeFinset.card = 16 := by
        have he1 := card_edgeFinset_insert_a0 G hx₁_H
        have hH_edges := card_edgeFinset_insert_a0 G (G.notMem_neighborFinset_self v)
        have hcut5 : (G.neighborFinset x₁ ∩ H).card = 5 := by
          have hsub : G.neighborFinset x₁ ∩ H ⊆ G.neighborFinset x₁ ∩ N := by
            intro z hz
            rcases Finset.mem_inter.mp hz with ⟨hzx, hzH⟩
            rcases Finset.mem_insert.mp hzH with hzv | hzN
            · rw [hzv] at hzx
              exact absurd ((G.mem_neighborFinset x₁ v).mp hzx).symm
                fun hadj ↦ hx₁_H (Finset.mem_insert_of_mem ((G.mem_neighborFinset v x₁).mpr hadj))
            · exact Finset.mem_inter.mpr ⟨hzx, hzN⟩
          have h1 := Finset.card_le_card hsub
          have h2 := Finset.card_le_card
            (Finset.inter_subset_inter_left (Finset.subset_insert v N) :
              G.neighborFinset x₁ ∩ N ⊆ G.neighborFinset x₁ ∩ H)
          omega
        have hcutH : (N ∩ N).card = 5 := by
          rw [Finset.inter_self, hN_card]
        change (G.induce ((insert x₁ H : Finset V) : Set V)).edgeFinset.card =
          (G.neighborFinset x₁ ∩ H).card + (G.induce (H : Set V)).edgeFinset.card at he1
        change (G.induce (H : Set V)).edgeFinset.card =
          (N ∩ N).card + (G.induce (N : Set V)).edgeFinset.card at hH_edges
        omega
      have hEuler := card_edgeFinset_le_three_mul_sub_six
        (G := G.induce ((insert x₁ H : Finset V) : Set V)) (hpl.induce _) (by
          rw [card_coe_set_a0, Finset.card_insert_of_notMem hx₁_H,
            Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v : v ∉ N), hN_card]; omega)
      rw [card_coe_set_a0, Finset.card_insert_of_notMem hx₁_H,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v : v ∉ N), hN_card] at hEuler
      omega
    · have hcard_4 : (G.neighborFinset x₁ ∩ N).card = 4 := by
        have := Finset.card_le_card (Finset.inter_subset_right : G.neighborFinset x₁ ∩ N ⊆ N)
        omega
      have hdiff1 : (N \ (G.neighborFinset x₁ ∩ N)).card = 1 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hN_card, hcard_4]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff1
      have hw_mem : w ∈ N \ (G.neighborFinset x₁ ∩ N) := hw_eq ▸ Finset.mem_singleton_self w
      have hwN : w ∈ N := (Finset.mem_sdiff.mp hw_mem).1
      have hw_not_x1 : ¬ G.Adj x₁ w := fun h ↦
        (Finset.mem_sdiff.mp hw_mem).2
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x₁ w).mpr h, hwN⟩)
      have hx1_erase_eq : G.neighborFinset x₁ ∩ N = N.erase w :=
        Finset.eq_of_subset_of_card_le (fun z hz ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hw_not_x1 (h ▸ (G.mem_neighborFinset x₁ z).mp (Finset.mem_inter.mp hz).1),
            (Finset.mem_inter.mp hz).2⟩)
          (by rw [Finset.card_erase_of_mem hwN, hN_card, hcard_4])
      have hwS5 : w ∈ S₅ := by
        by_contra hnot5
        have hwS4 : w ∈ S₄ := ((Finset.mem_union.mp (hS_union.symm ▸ hwN)).resolve_left hnot5)
        have hdw : G.degree w = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hwS4).2).2
        obtain ⟨xw, hxwH, hwxw, hxw5, _⟩ :=
          unique_outer_neighbor_adj_both hfree hwN hdw (hS4_deg2 w hwS4)
        have hxw_ne : xw ≠ x₁ := fun h ↦ hw_not_x1 (h ▸ hwxw.symm)
        have hxw_sub : insert w (G.neighborFinset w ∩ N) ⊆ {w} := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.mem_singleton_self _
          · have hzN := (Finset.mem_inter.mp hz').2
            by_cases hzw : z = w
            · simp [hzw]
            · have hzx1 : G.Adj z x₁ := ((G.mem_neighborFinset x₁ z).mp
                (Finset.mem_inter.mp (hx1_erase_eq ▸ Finset.mem_erase.mpr ⟨hzw, hzN⟩)).1).symm
              have hzxw : G.Adj z xw := (hxw5 (hout_deg5 xw hxwH) z hz').symm
              exact absurd (hx_uniq z hzN xw hxwH hzxw hzx1) hxw_ne
        have hc3 := (Finset.card_le_card hxw_sub).trans_eq (Finset.card_singleton w)
        rw [Finset.card_insert_of_notMem fun h ↦ G.notMem_neighborFinset_self w
          (Finset.mem_inter.mp h).1, hS4_deg2 w hwS4] at hc3
        omega
      have hw_deg3 := hS5_deg3 w hwS5
      obtain ⟨b₁, b₂, b₃, hb12, hb13, hb23, hNw_eq⟩ := Finset.card_eq_three.mp hw_deg3
      have hb1_mem : b₁ ∈ G.neighborFinset w ∩ N := by simp [hNw_eq]
      have hb2_mem : b₂ ∈ G.neighborFinset w ∩ N := by simp [hNw_eq]
      have hb3_mem : b₃ ∈ G.neighborFinset w ∩ N := by simp [hNw_eq]
      have hb_x1 : G.Adj x₁ b₁ ∧ G.Adj x₁ b₂ ∧ G.Adj x₁ b₃ := by
        have hsub : G.neighborFinset w ∩ N ⊆ G.neighborFinset x₁ ∩ N := fun z hz ↦
          hx1_erase_eq ▸ Finset.mem_erase.mpr
            ⟨fun h ↦ G.notMem_neighborFinset_self w (h ▸ (Finset.mem_inter.mp hz).1),
              (Finset.mem_inter.mp hz).2⟩
        exact ⟨(G.mem_neighborFinset x₁ b₁).mp (Finset.mem_inter.mp (hsub hb1_mem)).1,
          (G.mem_neighborFinset x₁ b₂).mp (Finset.mem_inter.mp (hsub hb2_mem)).1,
          (G.mem_neighborFinset x₁ b₃).mp (Finset.mem_inter.mp (hsub hb3_mem)).1⟩
      have hv_ne_x1 : v ≠ x₁ := fun h ↦ hx₁_H (h ▸ Finset.mem_insert_self v N)
      have hv_ne_w : v ≠ w := ((G.mem_neighborFinset v w).mp hwN).ne
      have hx1_ne_w : x₁ ≠ w := fun h ↦ hx₁_H (h ▸ Finset.mem_insert_of_mem hwN)
      have hdisj_k33 : Disjoint ({v, x₁, w} : Finset V) ({b₁, b₂, b₃} : Finset V) := by
        rw [Finset.disjoint_left]
        intro z hzl hzr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzr hzl
        have hzN : z ∈ N := by
          rcases hzr with hzb | hzb | hzb <;> rw [hzb]
          · exact (Finset.mem_inter.mp hb1_mem).2
          · exact (Finset.mem_inter.mp hb2_mem).2
          · exact (Finset.mem_inter.mp hb3_mem).2
        rcases hzl with hzv | hzx | hzw
        · exact ((G.mem_neighborFinset v z).mp hzN).ne hzv.symm
        · exact hx₁_H (Finset.mem_insert_of_mem (hzx ▸ hzN))
        · rcases hzr with hzb | hzb | hzb
          · exact G.notMem_neighborFinset_self w
              ((hzw.symm.trans hzb) ▸ (Finset.mem_inter.mp hb1_mem).1)
          · exact G.notMem_neighborFinset_self w
              ((hzw.symm.trans hzb) ▸ (Finset.mem_inter.mp hb2_mem).1)
          · exact G.notMem_neighborFinset_self w
              ((hzw.symm.trans hzb) ▸ (Finset.mem_inter.mp hb3_mem).1)
      exact k33_singleton_absurd hpl
        ⟨hv_ne_x1, hv_ne_w, hx1_ne_w⟩ ⟨hb12, hb13, hb23⟩ hdisj_k33
        ⟨⟨(G.mem_neighborFinset v b₁).mp (Finset.mem_inter.mp hb1_mem).2,
            (G.mem_neighborFinset v b₂).mp (Finset.mem_inter.mp hb2_mem).2,
            (G.mem_neighborFinset v b₃).mp (Finset.mem_inter.mp hb3_mem).2⟩,
          hb_x1,
          ⟨((G.mem_neighborFinset w b₁).mp (Finset.mem_inter.mp hb1_mem).1),
            ((G.mem_neighborFinset w b₂).mp (Finset.mem_inter.mp hb2_mem).1),
            ((G.mem_neighborFinset w b₃).mp (Finset.mem_inter.mp hb3_mem).1)⟩⟩
  · have hout_sum3 : ∑ w ∈ N, outerEdgeCount G H w = 3 := by omega
    have hu1_ex : ∃ u₁ ∈ S₄, (G.neighborFinset u₁ ∩ N).card = 2 := by
      by_contra hnone; push Not at hnone
      have hS4_3 : ∀ u ∈ S₄, (G.neighborFinset u ∩ N).card = 3 := fun u hu ↦ by
        have := hS4_deg u hu; have := hnone u hu; omega
      have hpart_sum' : ∑ w ∈ S₅ ∪ S₄, (G.neighborFinset w ∩ N).card =
          (∑ s ∈ S₅, (G.neighborFinset s ∩ N).card) + ∑ u ∈ S₄, (G.neighborFinset u ∩ N).card :=
        Finset.sum_union hdisj_S
      rw [hS_union] at hpart_sum'
      have h5 : 6 ≤ ∑ s ∈ S₅, (G.neighborFinset s ∩ N).card := by
        calc 6 = ∑ _s ∈ S₅, 3 := by simp [hS5_card']
          _ ≤ _ := Finset.sum_le_sum fun s hs ↦ (hS5_deg s hs).1
      have h4 : ∑ u ∈ S₄, (G.neighborFinset u ∩ N).card = 9 := by
        calc _ = ∑ _u ∈ S₄, 3 := Finset.sum_congr rfl hS4_3
          _ = 9 := by simp [hS4_card]
      omega
    obtain ⟨u₁, hu₁_S4, hu₁_deg2⟩ := hu1_ex
    have hu₁_N : u₁ ∈ N := Finset.inter_subset_left hu₁_S4
    have hdu₁ : G.degree u₁ = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hu₁_S4).2).2
    obtain ⟨x, hxH, hu₁_x, hx_5, _⟩ :=
      unique_outer_neighbor_adj_both hfree hu₁_N hdu₁ hu₁_deg2
    have hdx : G.degree x = 5 := hout_deg5 x hxH
    have hx_nbrs := hx_5 hdx
    obtain ⟨p, q, hpq, hu₁_pq⟩ := Finset.card_eq_two.mp hu₁_deg2
    have hp_mem : p ∈ G.neighborFinset u₁ ∩ N := by simp [hu₁_pq]
    have hq_mem : q ∈ G.neighborFinset u₁ ∩ N := by simp [hu₁_pq]
    have hp_N : p ∈ N := (Finset.mem_inter.mp hp_mem).2
    have hq_N : q ∈ N := (Finset.mem_inter.mp hq_mem).2
    have hxp : G.Adj x p := hx_nbrs p hp_mem
    have hxq : G.Adj x q := hx_nbrs q hq_mem
    have hu₁_ne_p : u₁ ≠ p := fun h ↦ G.notMem_neighborFinset_self u₁
      (h ▸ (Finset.mem_inter.mp hp_mem).1)
    have hu₁_ne_q : u₁ ≠ q := fun h ↦ G.notMem_neighborFinset_self u₁
      (h ▸ (Finset.mem_inter.mp hq_mem).1)
    let T : Finset V := {u₁, p, q}
    have hT_sub : T ⊆ N := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzu | hzp | hzq
      · rwa [hzu]
      · rwa [hzp]
      · rwa [hzq]
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu₁_ne_p, hu₁_ne_q]), Finset.card_pair hpq]
    have hT_out : ∀ z ∈ T, 1 ≤ outerEdgeCount G H z := fun z hz ↦ by
      rw [outerEdgeCount_def]
      refine Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨?_, hxH⟩⟩
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzu | hzp | hzq
      · rw [hzu]; exact (G.mem_neighborFinset u₁ x).mpr hu₁_x
      · rw [hzp]; exact (G.mem_neighborFinset p x).mpr hxp.symm
      · rw [hzq]; exact (G.mem_neighborFinset q x).mpr hxq.symm
    have hrest_out0 : ∀ z ∈ N \ T, outerEdgeCount G H z = 0 := fun z hz ↦ by
      have hzN : z ∈ N := (Finset.mem_sdiff.mp hz).1
      have hzT : z ∉ T := (Finset.mem_sdiff.mp hz).2
      have hT_sum : 3 ≤ ∑ w ∈ T, outerEdgeCount G H w := by
        calc 3 = ∑ _w ∈ T, 1 := by simp [hT_card]
          _ ≤ _ := Finset.sum_le_sum hT_out
      have hsplit_out : ∑ w ∈ N, outerEdgeCount G H w =
          (∑ w ∈ T, outerEdgeCount G H w) + ∑ w ∈ N \ T, outerEdgeCount G H w := by
        rw [← Finset.sum_sdiff hT_sub, add_comm]
      have hsum_rem : ∑ w ∈ N \ T, outerEdgeCount G H w = 0 := by omega
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hz).trans
        hsum_rem.le)
    have hrest_card : (N \ T).card = 2 := by
      rw [Finset.card_sdiff_of_subset hT_sub, hN_card, hT_card]
    obtain ⟨u₂, u₃, hu23, hrest_eq⟩ := Finset.card_eq_two.mp hrest_card
    have hu₂_mem : u₂ ∈ N \ T := by simp [hrest_eq]
    have hu₃_mem : u₃ ∈ N \ T := by simp [hrest_eq]
    have hu₂_N : u₂ ∈ N := (Finset.mem_sdiff.mp hu₂_mem).1
    have hu₃_N : u₃ ∈ N := (Finset.mem_sdiff.mp hu₃_mem).1
    have hu₂_not_T : u₂ ∉ T := (Finset.mem_sdiff.mp hu₂_mem).2
    have hu₃_not_T : u₃ ∉ T := (Finset.mem_sdiff.mp hu₃_mem).2
    have hno_u1 : ∀ w ∈ N \ T, ¬ G.Adj w u₁ := fun w hw hadj ↦ by
      have hmem : w ∈ G.neighborFinset u₁ ∩ N :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ w).mpr hadj.symm, (Finset.mem_sdiff.mp hw).1⟩
      rw [hu₁_pq] at hmem
      exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_insert_of_mem hmem)
    have hrest_deg3 : ∀ w ∈ N \ T, G.degree w = 4 ∧ (G.neighborFinset w ∩ N).card = 3 :=
        fun w hw ↦ by
      have hwN : w ∈ N := (Finset.mem_sdiff.mp hw).1
      have hsp := outer_deg_split_s33 G hwN
      have ho0 := hrest_out0 w hw
      change G.degree w = 1 + (G.neighborFinset w ∩ N).card + outerEdgeCount G H w at hsp
      have hw_not_S5 : w ∉ S₅ := fun hw5 ↦ by
        have hdw : G.degree w = 5 := (Finset.mem_filter.mp (Finset.mem_inter.mp hw5).2).2
        have hle3 : (G.neighborFinset w ∩ N).card ≤ 3 := by
          have hsub : G.neighborFinset w ∩ N ⊆ (N.erase w).erase u₁ := fun z hz ↦ by
            rcases Finset.mem_inter.mp hz with ⟨hzw, hzN⟩
            exact Finset.mem_erase.mpr ⟨fun h ↦ hno_u1 w hw (h ▸ (G.mem_neighborFinset w z).mp hzw),
              Finset.mem_erase.mpr ⟨fun h ↦ G.notMem_neighborFinset_self w (h ▸ hzw), hzN⟩⟩
          have hu1_not_w : u₁ ∈ N.erase w :=
            Finset.mem_erase.mpr
              ⟨fun h ↦ (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self u₁ _), hu₁_N⟩
          exact (Finset.card_le_card hsub).trans
            (by rw [Finset.card_erase_of_mem hu1_not_w, Finset.card_erase_of_mem hwN, hN_card])
        omega
      have hwS4 : w ∈ S₄ := (Finset.mem_union.mp (hS_union.symm ▸ hwN)).resolve_left hw_not_S5
      have hdw : G.degree w = 4 := (Finset.mem_filter.mp (Finset.mem_inter.mp hwS4).2).2
      exact ⟨hdw, by omega⟩
    have hu₂_nbrs : G.neighborFinset u₂ ∩ N = {u₃, p, q} := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · rcases Finset.mem_inter.mp hz with ⟨hzu, hzN⟩
        by_cases hzu₁ : z = u₁
        · exact absurd (hzu₁ ▸ (G.mem_neighborFinset u₂ z).mp hzu) (hno_u1 u₂ hu₂_mem)
        · have hz_ne_u₂ : z ≠ u₂ := fun h ↦ G.notMem_neighborFinset_self u₂ (h ▸ hzu)
          by_cases hzT : z ∈ T
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT
            rcases hzT with rfl | rfl | rfl <;> [exact absurd rfl hzu₁; simp; simp]
          · have hmem : z ∈ N \ T := Finset.mem_sdiff.mpr ⟨hzN, hzT⟩
            rw [hrest_eq] at hmem
            rcases Finset.mem_insert.mp hmem with rfl | hz'
            · exact absurd rfl hz_ne_u₂
            · rw [Finset.mem_singleton.mp hz']; simp
      · have hu3_not_pq : u₃ ∉ ({p, q} : Finset V) := fun h ↦
          hu₃_not_T (Finset.mem_insert_of_mem h)
        rw [Finset.card_insert_of_notMem hu3_not_pq, Finset.card_pair hpq,
          (hrest_deg3 u₂ hu₂_mem).2]
    have hu₃_nbrs : G.neighborFinset u₃ ∩ N = {u₂, p, q} := by
      refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_
      · rcases Finset.mem_inter.mp hz with ⟨hzu, hzN⟩
        by_cases hzu₁ : z = u₁
        · exact absurd (hzu₁ ▸ (G.mem_neighborFinset u₃ z).mp hzu) (hno_u1 u₃ hu₃_mem)
        · have hz_ne_u₃ : z ≠ u₃ := fun h ↦ G.notMem_neighborFinset_self u₃ (h ▸ hzu)
          by_cases hzT : z ∈ T
          · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hzT
            rcases hzT with rfl | rfl | rfl <;> [exact absurd rfl hzu₁; simp; simp]
          · have hmem : z ∈ N \ T := Finset.mem_sdiff.mpr ⟨hzN, hzT⟩
            rw [hrest_eq] at hmem
            rcases Finset.mem_insert.mp hmem with rfl | hz'
            · simp
            · rw [Finset.mem_singleton.mp hz'] at hz_ne_u₃; exact absurd rfl hz_ne_u₃
      · have hu2_not_pq : u₂ ∉ ({p, q} : Finset V) := fun h ↦
          hu₂_not_T (Finset.mem_insert_of_mem h)
        rw [Finset.card_insert_of_notMem hu2_not_pq, Finset.card_pair hpq,
          (hrest_deg3 u₃ hu₃_mem).2]
    have hu2_u3 : G.Adj u₂ u₃ :=
      (G.mem_neighborFinset u₂ u₃).mp (Finset.mem_inter.mp (by rw [hu₂_nbrs]; simp)).1
    have hu2_p : G.Adj u₂ p :=
      (G.mem_neighborFinset u₂ p).mp (Finset.mem_inter.mp (by rw [hu₂_nbrs]; simp)).1
    have hu2_q : G.Adj u₂ q :=
      (G.mem_neighborFinset u₂ q).mp (Finset.mem_inter.mp (by rw [hu₂_nbrs]; simp)).1
    have hu3_p : G.Adj u₃ p :=
      (G.mem_neighborFinset u₃ p).mp (Finset.mem_inter.mp (by rw [hu₃_nbrs]; simp)).1
    have hu3_q : G.Adj u₃ q :=
      (G.mem_neighborFinset u₃ q).mp (Finset.mem_inter.mp (by rw [hu₃_nbrs]; simp)).1
    let B : Fin 5 → Set V
      | 0 => {v} | 1 => {u₂} | 2 => {u₃} | 3 => {p, x} | 4 => {q}
    have hsing : ∀ z : V, (G.induce ({z} : Set V)).Connected := fun z ↦
      { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          rw [Set.mem_singleton_iff] at ha hb; subst ha hb; exact SimpleGraph.Reachable.refl _
        nonempty := ⟨⟨z, Set.mem_singleton z⟩⟩ }
    have hB3_conn : (G.induce (B 3)).Connected :=
      { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
          have h1 : (G.induce ({p, x} : Set V)).Adj ⟨p, by simp⟩ ⟨x, by simp⟩ := hxp.symm
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact h1.reachable
          · exact h1.symm.reachable
          · exact SimpleGraph.Reachable.refl _
        nonempty := ⟨⟨p, by simp [B]⟩⟩ }
    have hv_ne : ∀ w ∈ N, v ≠ w := fun w hw ↦ ((G.mem_neighborFinset v w).mp hw).ne
    have hpx_ne : p ≠ x := fun h ↦ hxH (h ▸ Finset.mem_insert_of_mem hp_N)
    have hu2_ne_p : u₂ ≠ p := fun h ↦ hu₂_not_T (h ▸ by simp [T])
    have hu2_ne_q : u₂ ≠ q := fun h ↦ hu₂_not_T (h ▸ by simp [T])
    have hu3_ne_p : u₃ ≠ p := fun h ↦ hu₃_not_T (h ▸ by simp [T])
    have hu3_ne_q : u₃ ≠ q := fun h ↦ hu₃_not_T (h ▸ by simp [T])
    have hx_ne : ∀ w ∈ N, x ≠ w := fun w hw h ↦ hxH (h ▸ Finset.mem_insert_of_mem hw)
    have hv_ne_x : v ≠ x := fun h ↦ hxH (h ▸ Finset.mem_insert_self v N)
    have hminor : IsMinor (completeGraph (Fin 5)) G := by
      rw [isMinor_iff]
      refine ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
      · intro i; fin_cases i <;> simp [B]
      · intro i; fin_cases i
        · exact hsing v
        · exact hsing u₂
        · exact hsing u₃
        · exact hB3_conn
        · exact hsing q
      · have hdisjB : ∀ {i j : Fin 5}, i < j → Disjoint (B i) (B j) := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
          · simp [B, hv_ne u₂ hu₂_N]
          · simp [B, hv_ne u₃ hu₃_N]
          · simp [B, hv_ne p hp_N, hv_ne_x]
          · simp [B, hv_ne q hq_N]
          · simp [B, hu23]
          · simp [B, hu2_ne_p, (hx_ne u₂ hu₂_N).symm]
          · simp [B, hu2_ne_q]
          · simp [B, hu3_ne_p, (hx_ne u₃ hu₃_N).symm]
          · simp [B, hu3_ne_q]
          · simp [B, hpq.symm, (hx_ne q hq_N).symm]
        intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hdisjB hlt
        · exact (hij rfl).elim
        · exact (hdisjB hgt).symm
      · have hadjB : ∀ {i j : Fin 5}, i < j → ∃ a ∈ B i, ∃ b ∈ B j, G.Adj a b := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
          · exact ⟨v, rfl, u₂, rfl, (G.mem_neighborFinset v u₂).mp hu₂_N⟩
          · exact ⟨v, rfl, u₃, rfl, (G.mem_neighborFinset v u₃).mp hu₃_N⟩
          · exact ⟨v, rfl, p, by simp [B], (G.mem_neighborFinset v p).mp hp_N⟩
          · exact ⟨v, rfl, q, rfl, (G.mem_neighborFinset v q).mp hq_N⟩
          · exact ⟨u₂, rfl, u₃, rfl, hu2_u3⟩
          · exact ⟨u₂, rfl, p, by simp [B], hu2_p⟩
          · exact ⟨u₂, rfl, q, rfl, hu2_q⟩
          · exact ⟨u₃, rfl, p, by simp [B], hu3_p⟩
          · exact ⟨u₃, rfl, q, rfl, hu3_q⟩
          · exact ⟨x, by simp [B], q, rfl, hxq⟩
        intro i j hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hadjB hlt
        · exact (hij rfl).elim
        · obtain ⟨a, ha, b, hb, hab⟩ := hadjB hgt
          exact ⟨b, hb, a, ha, hab.symm⟩
    exact hpl.not_isMinor_completeGraph_fin5 hminor

end CaseA0Helpers

section CaseA0Main

/-- Rules out a `(doubleStar 3 3)`-free topologically planar graph of order `n ≥ 9` whose degrees
all lie in `{4, 5}` and which has at most three vertices of degree `4`. -/
theorem cm5_a0_k_le3_absurd {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    (h9 : 9 ≤ Fintype.card V)
    (hmin4 : ∀ v : V, 4 ≤ G.degree v) (hmax5 : ∀ v : V, G.degree v ≤ 5)
    (hB4 : (Finset.univ.filter fun v : V ↦ G.degree v = 4).card ≤ 3) :
    False := by
  classical
  let B₄ := Finset.univ.filter fun v : V ↦ G.degree v = 4
  let B₅ := Finset.univ.filter fun v : V ↦ G.degree v = 5
  have hB4' : B₄.card ≤ 3 := by convert hB4
  have hdisj : Disjoint B₄ B₅ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hunion : B₄ ∪ B₅ = Finset.univ := by
    ext v; simp only [B₄, B₅, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have h4 := hmin4 v; have h5 := hmax5 v; omega
  have hcard_sum : B₄.card + B₅.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hB5_pos : 0 < B₅.card := by omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hB5_pos
  have hdv : G.degree v = 5 := (Finset.mem_filter.mp hv).2
  let S₅ := G.neighborFinset v ∩ B₅
  let S₄ := G.neighborFinset v ∩ B₄
  have hS5_le3 := deg_five_neighbor_deg_five_le_three hpl hfree hmin4 hmax5 hdv
  have hS5_le3' : S₅.card ≤ 3 := by convert hS5_le3
  have hS4_le3 : S₄.card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans hB4'
  have hS_disj : Disjoint S₅ S₄ := Finset.disjoint_left.mpr fun w h1 h2 ↦
    Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h2).2 (Finset.mem_inter.mp h1).2
  have hS_union : S₅ ∪ S₄ = G.neighborFinset v := by
    ext w; simp only [S₅, S₄, B₅, B₄, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw; have h4 := hmin4 w; have h5 := hmax5 w
      rcases (by omega : G.degree w = 5 ∨ G.degree w = 4) with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  have hS_sum : S₅.card + S₄.card = 5 := by
    rw [← Finset.card_union_of_disjoint hS_disj, hS_union, G.card_neighborFinset_eq_degree, hdv]
  have hcases : S₅.card = 3 ∨ S₅.card = 2 := by omega
  rcases hcases with h3 | h2
  · exact cm5_a0_m3_absurd hpl hfree hmax5 hmin4 hB4 hdv (by convert h3)
  · exact cm5_a0_m2_absurd hpl hfree hmax5 hmin4 hB4 hdv (by convert h2)

end CaseA0Main

end Papers.arxiv_2110_10515

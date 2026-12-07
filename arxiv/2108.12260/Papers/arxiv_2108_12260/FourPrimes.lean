module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manideepa Saha, Sucharita Biswas, Angsuman Das, "On Perfectness of Annihilating-Ideal Graph of
\mathbb{Z}_n", arXiv:2108.12260 (2021-08-26), https://arxiv.org/abs/2108.12260,
DOI: 10.22049/cco.2021.27382.1252. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2108_12260.Defs

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2108_12260.CycleHelpers

/-!
# Perfection of the Annihilating-Ideal Graph of $\mathbb{Z}_{p_1 p_2 p_3 p_4}$

This module formalizes the sufficiency direction for the product of four pairwise distinct primes
$n = p_1 p_2 p_3 p_4$: the annihilating-ideal graph `annihilatingIdealGraph (ZMod n)` contains
neither an odd hole nor an odd antihole (proved under standard Lean axioms), and is therefore
perfect via the Strong Perfect Graph Theorem (`PaperLib.SimpleGraph.IsBerge.isPerfect`), isolated
inside `namespace Papers.arxiv_2108_12260`.

The proof constructs an explicit graph isomorphism between `annihilatingDivisorGraph n` and the
14-vertex graph on non-constant Boolean tuples `b : Fin 4 → Bool` where two distinct vertices
`u, v` are adjacent iff `∀ i, u.1 i = true ∨ v.1 i = true`, and excludes induced odd cycles of
length `t ≥ 5` in both the graph and its complement via Hamming-weight (`1`, `2`, `3`) and
coordinate-complement arguments.

## Main declarations

- `Papers.arxiv_2108_12260.not_hasOddHole_annihilatingIdealGraph_prod_four_primes`
- `Papers.arxiv_2108_12260.not_hasOddHole_compl_annihilatingIdealGraph_prod_four_primes`
- `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_prod_four_primes`
- `Papers.arxiv_2108_12260.not_hasOddHole_annihilatingIdealGraph_four_primes`
- `Papers.arxiv_2108_12260.not_hasOddHole_compl_annihilatingIdealGraph_four_primes`
- `Papers.arxiv_2108_12260.isPerfect_annihilatingIdealGraph_four_primes`

## Source correspondence

All references are to `arXiv:2108.12260v1`:

- Lemma 2.2, `⇐` direction (Section 2):
  `not_hasOddHole_annihilatingIdealGraph_four_primes`,
  `not_hasOddHole_compl_annihilatingIdealGraph_four_primes`,
  `isPerfect_annihilatingIdealGraph_four_primes`, and their `Fin 4 → ℕ` product counterparts
  `not_hasOddHole_annihilatingIdealGraph_prod_four_primes`,
  `not_hasOddHole_compl_annihilatingIdealGraph_prod_four_primes`,
  `isPerfect_annihilatingIdealGraph_prod_four_primes`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_12260

open SimpleGraph
open PaperLib.SimpleGraph (HasOddHole)

section FourPrimesBitModel

private abbrev FourPrimesVertex :=
  {b : Fin 4 → Bool // (∃ i, b i = true) ∧ (∃ i, b i = false)}

private def fourPrimesBitGraph : SimpleGraph FourPrimesVertex where
  Adj u v := u ≠ v ∧ ∀ i, u.1 i = true ∨ v.1 i = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun i ↦ (h.2 i).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma fourPrimesBitGraph_adj {u v : FourPrimesVertex} :
    fourPrimesBitGraph.Adj u v ↔ u ≠ v ∧ ∀ i, u.1 i = true ∨ v.1 i = true :=
  Iff.rfl

private def bitFlip (u : FourPrimesVertex) : FourPrimesVertex :=
  ⟨fun i ↦ !(u.1 i),
    let ⟨i, hi⟩ := u.2.2; ⟨i, by simp [hi]⟩,
    let ⟨i, hi⟩ := u.2.1; ⟨i, by simp [hi]⟩⟩

@[simp]
private lemma bitFlip_apply (u : FourPrimesVertex) (i : Fin 4) :
    (bitFlip u).1 i = !(u.1 i) :=
  rfl

@[simp]
private lemma bitFlip_bitFlip (u : FourPrimesVertex) : bitFlip (bitFlip u) = u := by
  ext i
  simp

private def bitWeight (u : FourPrimesVertex) : ℕ :=
  (Finset.univ.filter fun i ↦ u.1 i = true).card

private lemma one_le_bitWeight (u : FourPrimesVertex) : 1 ≤ bitWeight u := by
  obtain ⟨i, hi⟩ := u.2.1
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma bitWeight_le_three (u : FourPrimesVertex) : bitWeight u ≤ 3 := by
  obtain ⟨i, hi⟩ := u.2.2
  have hsub : (Finset.univ.filter fun j ↦ u.1 j = true) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    rintro rfl
    simp [hi] at hj
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private lemma bitWeight_bitFlip (u : FourPrimesVertex) :
    bitWeight (bitFlip u) = 4 - bitWeight u := by
  have hunion : (Finset.univ.filter fun i ↦ (bitFlip u).1 i = true) ∪
      (Finset.univ.filter fun i ↦ u.1 i = true) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, bitFlip_apply,
      iff_true]
    cases hi : u.1 i <;> simp [hi]
  have hdisj : Disjoint (Finset.univ.filter fun i ↦ (bitFlip u).1 i = true)
      (Finset.univ.filter fun i ↦ u.1 i = true) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitFlip_apply] at h1 h2
    simp [h2] at h1
  have hadd := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin] at hadd
  dsimp only [bitWeight]
  omega

private lemma four_le_bitWeight_add_of_adj {u v : FourPrimesVertex}
    (hadj : fourPrimesBitGraph.Adj u v) : 4 ≤ bitWeight u + bitWeight v := by
  rw [fourPrimesBitGraph_adj] at hadj
  have huniv : Finset.univ ⊆ (Finset.univ.filter fun i ↦ u.1 i = true) ∪
      (Finset.univ.filter fun i ↦ v.1 i = true) := by
    intro i _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hadj.2 i with h | h <;> simp [h]
  calc
    4 = (Finset.univ : Finset (Fin 4)).card := by simp
    _ ≤ ((Finset.univ.filter fun i ↦ u.1 i = true) ∪
          (Finset.univ.filter fun i ↦ v.1 i = true)).card := Finset.card_le_card huniv
    _ ≤ bitWeight u + bitWeight v := Finset.card_union_le _ _

private lemma eq_decide_ne_of_bitWeight_eq_three {u : FourPrimesVertex} (hw : bitWeight u = 3)
    {i : Fin 4} (hi : u.1 i = false) : ∀ j, u.1 j = decide (j ≠ i) := by
  have hsub : (Finset.univ.filter fun j ↦ u.1 j = true) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j⟩
    rintro rfl
    simp [hi] at hj
  have heq : (Finset.univ.filter fun j ↦ u.1 j = true) = Finset.univ.erase i :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      exact hw.symm.le)
  intro j
  by_cases hj : j = i
  · subst hj; simp [hi]
  · have hmem : j ∈ Finset.univ.filter fun k ↦ u.1 k = true := by
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    rw [Finset.mem_filter] at hmem
    simp [hj, hmem.2]

private lemma adj_of_bitWeight_eq_three {u v : FourPrimesVertex}
    (hu : bitWeight u = 3) (hv : bitWeight v = 3) (hne : u ≠ v) :
    fourPrimesBitGraph.Adj u v := by
  rw [fourPrimesBitGraph_adj]
  refine ⟨hne, fun i ↦ ?_⟩
  by_contra! hboth
  have hui : u.1 i = false := Bool.eq_false_iff.mpr hboth.1
  have hvi : v.1 i = false := Bool.eq_false_iff.mpr hboth.2
  have hu_eq := eq_decide_ne_of_bitWeight_eq_three hu hui
  have hv_eq := eq_decide_ne_of_bitWeight_eq_three hv hvi
  exact hne (Subtype.ext (funext fun j ↦ (hu_eq j).trans (hv_eq j).symm))

private lemma eq_bitFlip_of_adj_of_bitWeight_eq_one {u v : FourPrimesVertex}
    (hadj : fourPrimesBitGraph.Adj u v) (hu : bitWeight u = 1) : v = bitFlip u := by
  rw [fourPrimesBitGraph_adj] at hadj
  obtain ⟨i, hi⟩ := u.2.1
  have hfalse : ∀ k, k ≠ i → u.1 k = false := by
    intro k hki
    by_contra hkt
    have hkt' : u.1 k = true := Bool.eq_true_of_not_eq_false hkt
    have hsub : {i, k} ⊆ Finset.univ.filter fun j ↦ u.1 j = true := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> simp [hi, hkt']
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hki.symm] at hcard
    change 2 ≤ bitWeight u at hcard
    omega
  have hv_true : ∀ k, k ≠ i → v.1 k = true := fun k hki ↦
    (hadj.2 k).resolve_left (by simp [hfalse k hki])
  obtain ⟨m, hm⟩ := v.2.2
  have hmi : m = i := by
    by_contra hne
    have hmt := hv_true m hne
    simp [hm] at hmt
  subst hmi
  ext j
  rw [bitFlip_apply]
  by_cases hj : j = m
  · subst hj; simp [hi, hm]
  · simp [hfalse j hj, hv_true j hj]

private lemma eq_bitFlip_of_adj_of_bitWeight_eq_two {u v : FourPrimesVertex}
    (hadj : fourPrimesBitGraph.Adj u v) (hu : bitWeight u = 2) (hv : bitWeight v = 2) :
    v = bitFlip u := by
  rw [fourPrimesBitGraph_adj] at hadj
  let su := Finset.univ.filter fun i ↦ u.1 i = true
  let sv := Finset.univ.filter fun i ↦ v.1 i = true
  have hunion : su ∪ sv = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, su, sv]
    exact hadj.2 i
  have hcard_union : (su ∪ sv).card = 4 := by rw [hunion, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint su sv := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
    have hadd := Finset.card_union_add_card_inter su sv
    have hsu : su.card = 2 := hu
    have hsv : sv.card = 2 := hv
    omega
  ext i
  rw [bitFlip_apply]
  cases hiu : u.1 i with
  | false =>
    have hmem : i ∈ su ∪ sv := hunion ▸ Finset.mem_univ i
    rcases Finset.mem_union.mp hmem with h1 | h2
    · simp [su, hiu] at h1
    · simp only [sv, Finset.mem_filter, Finset.mem_univ, true_and] at h2
      simp [h2]
  | true =>
    have hmem : i ∈ su := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiu⟩
    have hnot : i ∉ sv := Finset.disjoint_left.mp hdisj hmem
    simp only [sv, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hnot
    simp [hnot]

private lemma eq_bitFlip_or_bitWeight_eq_three_of_adj_of_bitWeight_eq_two {u v : FourPrimesVertex}
    (hadj : fourPrimesBitGraph.Adj u v) (hu : bitWeight u = 2) :
    v = bitFlip u ∨ bitWeight v = 3 := by
  have hsum := four_le_bitWeight_add_of_adj hadj
  have hle := bitWeight_le_three v
  have hcases : bitWeight v = 2 ∨ bitWeight v = 3 := by omega
  rcases hcases with hv2 | hv3
  · exact Or.inl (eq_bitFlip_of_adj_of_bitWeight_eq_two hadj hu hv2)
  · exact Or.inr hv3

private lemma eq_bitFlip_or_eq_bitFlip_of_adj_of_not_adj {u v₁ v₂ : FourPrimesVertex}
    (hu : bitWeight u = 2) (h1 : fourPrimesBitGraph.Adj u v₁)
    (h2 : fourPrimesBitGraph.Adj u v₂) (hne : v₁ ≠ v₂)
    (hnadj : ¬ fourPrimesBitGraph.Adj v₁ v₂) :
    v₁ = bitFlip u ∨ v₂ = bitFlip u := by
  rcases eq_bitFlip_or_bitWeight_eq_three_of_adj_of_bitWeight_eq_two h1 hu with h | hw1
  · exact Or.inl h
  · rcases eq_bitFlip_or_bitWeight_eq_three_of_adj_of_bitWeight_eq_two h2 hu with h | hw2
    · exact Or.inr h
    · exact absurd (adj_of_bitWeight_eq_three hw1 hw2 hne) hnadj

end FourPrimesBitModel

section FourPrimesNoOddHoles

open scoped Fin.NatCast in
private lemma cycle_ne_of_add {V : Type*} {G : SimpleGraph V} {t : ℕ} [NeZero t]
    (f : cycleGraph t ↪g G) {i j : Fin t} {k : ℕ} (hk1 : 1 ≤ k) (hkt : k + 1 ≤ t)
    (hadd : i + (k : Fin t) = j) : f i ≠ f j := by
  rw [← hadd]
  exact cycleGraph_ne_add_nat f hk1 hkt i

private lemma not_adj_two_neg_one_of_eq_bitFlip {t : ℕ} [NeZero t] (ht : 5 ≤ t)
    (h : cycleGraph t ↪g fourPrimesBitGraph) (h01 : h 1 = bitFlip (h 0)) : False := by
  have h0m1 : fourPrimesBitGraph.Adj (h 0) (h (-1)) := cycleGraph_adj_zero_neg_one h (by omega)
  have h12 : fourPrimesBitGraph.Adj (h 1) (h 2) := cycleGraph_adj_one_two h (by omega)
  rw [fourPrimesBitGraph_adj] at h0m1 h12
  have hne : h 2 ≠ h (-1) :=
    (cycle_ne_of_add h (k := 3) (by omega) (by omega)
      (by open scoped Fin.NatCast Fin.CommRing in ring)).symm
  have hadj : fourPrimesBitGraph.Adj (h 2) (h (-1)) := by
    rw [fourPrimesBitGraph_adj]
    refine ⟨hne, fun i ↦ ?_⟩
    have h0i := h0m1.2 i
    have h1i := h12.2 i
    rw [h01, bitFlip_apply] at h1i
    cases h0v : (h 0).1 i with
    | false =>
      rw [h0v] at h0i
      exact Or.inr (h0i.resolve_left (by decide))
    | true =>
      rw [h0v] at h1i
      exact Or.inl (h1i.resolve_left (by decide))
  exact cycleGraph_not_adj_two_neg_one h ht hadj

private lemma not_hasOddHole_fourPrimesBitGraph : ¬ HasOddHole fourPrimesBitGraph := by
  rw [not_hasOddHole_iff_forall_embedding_false]
  intro t _ ht f
  have : NeZero t := ⟨by omega⟩
  have hne02 : f 0 ≠ f 2 :=
    cycle_ne_of_add f (k := 2) (by omega) (by omega)
      (by open scoped Fin.NatCast Fin.CommRing in ring)
  have hs : ∃ s : Fin t, bitWeight (f s) = 2 := by
    by_cases h0 : bitWeight (f 0) = 2
    · exact ⟨0, h0⟩
    · by_cases h2 : bitWeight (f 2) = 2
      · exact ⟨2, h2⟩
      · have h0_ne1 : bitWeight (f 0) ≠ 1 := by
          intro h01
          have hsum1 := four_le_bitWeight_add_of_adj (cycleGraph_adj_zero_one f (by omega))
          have hsum2 := four_le_bitWeight_add_of_adj (cycleGraph_adj_zero_neg_one f (by omega))
          have hw1 : bitWeight (f 1) = 3 := by have := bitWeight_le_three (f 1); omega
          have hwm1 : bitWeight (f (-1)) = 3 := by have := bitWeight_le_three (f (-1)); omega
          have hne1m1 : f 1 ≠ f (-1) :=
            (cycle_ne_of_add f (k := 2) (by omega) (by omega)
              (by open scoped Fin.NatCast Fin.CommRing in ring)).symm
          exact cycleGraph_not_adj_one_neg_one f ht (adj_of_bitWeight_eq_three hw1 hwm1 hne1m1)
        have h2_ne1 : bitWeight (f 2) ≠ 1 := by
          intro h21
          have hadj23 := cycleGraph_adj_two_three f (by omega)
          have hadj21 := (cycleGraph_adj_one_two f (by omega)).symm
          have hsum3 := four_le_bitWeight_add_of_adj hadj23
          have hsum1 := four_le_bitWeight_add_of_adj hadj21
          have hw3 : bitWeight (f 3) = 3 := by have := bitWeight_le_three (f 3); omega
          have hw1 : bitWeight (f 1) = 3 := by have := bitWeight_le_three (f 1); omega
          have hne13 : f 1 ≠ f 3 :=
            cycle_ne_of_add f (k := 2) (by omega) (by omega)
              (by open scoped Fin.NatCast Fin.CommRing in ring)
          exact cycleGraph_not_adj_one_three f ht (adj_of_bitWeight_eq_three hw1 hw3 hne13)
        have hw0 : bitWeight (f 0) = 3 := by
          have := one_le_bitWeight (f 0); have := bitWeight_le_three (f 0); omega
        have hw2 : bitWeight (f 2) = 3 := by
          have := one_le_bitWeight (f 2); have := bitWeight_le_three (f 2); omega
        exact absurd (adj_of_bitWeight_eq_three hw0 hw2 hne02) (cycleGraph_not_adj_zero_two f ht)
  obtain ⟨s, hs⟩ := hs
  let g := embeddingRotate f s
  have hwg0 : bitWeight (g 0) = 2 := by simpa [g] using hs
  have hne1m1 : g 1 ≠ g (-1) :=
    (cycle_ne_of_add g (k := 2) (by omega) (by omega)
      (by open scoped Fin.NatCast Fin.CommRing in ring)).symm
  rcases eq_bitFlip_or_eq_bitFlip_of_adj_of_not_adj hwg0
      (cycleGraph_adj_zero_one g (by omega)) (cycleGraph_adj_zero_neg_one g (by omega))
      hne1m1 (cycleGraph_not_adj_one_neg_one g ht) with h1 | hm1
  · exact not_adj_two_neg_one_of_eq_bitFlip ht g h1
  · exact not_adj_two_neg_one_of_eq_bitFlip ht (embeddingReflect g) (by simpa using hm1)

private lemma not_compl_five_cycle_of_two_eq_bitFlip (h : cycleGraph 5 ↪g fourPrimesBitGraphᶜ)
    (hw0 : bitWeight (h 0) = 2) (h02 : h 2 = bitFlip (h 0)) : False := by
  have hw2 : bitWeight (h 2) = 2 := by rw [h02, bitWeight_bitFlip]; omega
  have h03 : fourPrimesBitGraph.Adj (h 0) (h 3) := compl_cycleGraph_adj_zero_three h (by omega)
  have h3_ne_2 : h 3 ≠ h 2 := h.injective.ne (by decide)
  have hw3 : bitWeight (h 3) = 3 :=
    (eq_bitFlip_or_bitWeight_eq_three_of_adj_of_bitWeight_eq_two h03 hw0).resolve_left
      (by rwa [← h02])
  have h24 : fourPrimesBitGraph.Adj (h 2) (h 4) := compl_cycleGraph_adj_two_four h (by omega)
  have h4_ne_0 : h 4 ≠ h 0 := h.injective.ne (by decide)
  have hw4 : bitWeight (h 4) = 3 :=
    (eq_bitFlip_or_bitWeight_eq_three_of_adj_of_bitWeight_eq_two h24 hw2).resolve_left
      (by rwa [h02, bitFlip_bitFlip])
  have h3_ne_4 : h 3 ≠ h 4 := h.injective.ne (by decide)
  exact compl_cycleGraph_not_adj_three_four h (by omega)
    (adj_of_bitWeight_eq_three hw3 hw4 h3_ne_4)

private lemma not_hasOddHole_compl_fourPrimesBitGraph : ¬ HasOddHole fourPrimesBitGraphᶜ := by
  rw [not_hasOddHole_iff_forall_embedding_false]
  intro t hodd ht f
  have : NeZero t := ⟨by omega⟩
  have hs : ∃ s : Fin t, bitWeight (f s) ≤ 2 := by
    by_cases h0 : bitWeight (f 0) ≤ 2
    · exact ⟨0, h0⟩
    · by_cases h1 : bitWeight (f 1) ≤ 2
      · exact ⟨1, h1⟩
      · have hw0 : bitWeight (f 0) = 3 := by have := bitWeight_le_three (f 0); omega
        have hw1 : bitWeight (f 1) = 3 := by have := bitWeight_le_three (f 1); omega
        have hne01 : f 0 ≠ f 1 :=
          cycle_ne_of_add f (k := 1) (by omega) (by omega)
            (by open scoped Fin.NatCast Fin.CommRing in ring)
        exact absurd (adj_of_bitWeight_eq_three hw0 hw1 hne01)
          (compl_cycleGraph_not_adj_zero_one f (by omega))
  obtain ⟨s, hs⟩ := hs
  let g := embeddingRotate f s
  have hwg0_le : bitWeight (g 0) ≤ 2 := by simpa [g] using hs
  have hwg0_ge : 1 ≤ bitWeight (g 0) := one_le_bitWeight (g 0)
  have hcases : bitWeight (g 0) = 1 ∨ bitWeight (g 0) = 2 := by omega
  rcases hcases with hw1 | hw2
  · have h2 : g 2 = bitFlip (g 0) :=
      eq_bitFlip_of_adj_of_bitWeight_eq_one (compl_cycleGraph_adj_zero_two g ht) hw1
    have h3 : g 3 = bitFlip (g 0) :=
      eq_bitFlip_of_adj_of_bitWeight_eq_one (compl_cycleGraph_adj_zero_three g ht) hw1
    have hne23 : g 2 ≠ g 3 :=
      cycle_ne_of_add g (k := 1) (by omega) (by omega)
        (by open scoped Fin.NatCast Fin.CommRing in ring)
    exact hne23 (h2.trans h3.symm)
  · have hne23 : g 2 ≠ g 3 :=
      cycle_ne_of_add g (k := 1) (by omega) (by omega)
        (by open scoped Fin.NatCast Fin.CommRing in ring)
    have h23 : g 2 = bitFlip (g 0) ∨ g 3 = bitFlip (g 0) :=
      eq_bitFlip_or_eq_bitFlip_of_adj_of_not_adj hw2
        (compl_cycleGraph_adj_zero_two g ht) (compl_cycleGraph_adj_zero_three g ht)
        hne23 (compl_cycleGraph_not_adj_two_three g (by omega))
    have ht_cases : t = 5 ∨ 7 ≤ t := by
      obtain ⟨k, rfl⟩ := hodd
      omega
    rcases ht_cases with rfl | ht7
    · rcases h23 with h2 | h3
      · exact not_compl_five_cycle_of_two_eq_bitFlip g hw2 h2
      · refine not_compl_five_cycle_of_two_eq_bitFlip (embeddingReflect g) (by simpa using hw2) ?_
        have hneg2 : (-(2 : Fin 5) : Fin 5) = 3 :=
          Fin.ext (by rw [Fin.val_neg]; simp [Fin.ext_iff])
        simpa [hneg2] using h3
    · have hnem2m3 : g (-2) ≠ g (-3) :=
        (cycle_ne_of_add g (k := 1) (by omega) (by omega)
          (by open scoped Fin.NatCast Fin.CommRing in ring)).symm
      have hm23 : g (-2) = bitFlip (g 0) ∨ g (-3) = bitFlip (g 0) :=
        eq_bitFlip_or_eq_bitFlip_of_adj_of_not_adj hw2
          (compl_cycleGraph_adj_zero_neg_two g ht) (compl_cycleGraph_adj_zero_neg_three g ht)
          hnem2m3 (compl_cycleGraph_not_adj_neg_two_neg_three g (by omega))
      have hne_m2_2 : g (-2) ≠ g 2 :=
        cycle_ne_of_add g (k := 4) (by omega) (by omega)
          (by open scoped Fin.NatCast Fin.CommRing in ring)
      have hne_m3_2 : g (-3) ≠ g 2 :=
        cycle_ne_of_add g (k := 5) (by omega) (by omega)
          (by open scoped Fin.NatCast Fin.CommRing in ring)
      have hne_m2_3 : g (-2) ≠ g 3 :=
        cycle_ne_of_add g (k := 5) (by omega) (by omega)
          (by open scoped Fin.NatCast Fin.CommRing in ring)
      have hne_m3_3 : g (-3) ≠ g 3 :=
        cycle_ne_of_add g (k := 6) (by omega) (by omega)
          (by open scoped Fin.NatCast Fin.CommRing in ring)
      rcases h23 with h2 | h3 <;> rcases hm23 with hm2 | hm3
      · exact hne_m2_2 (hm2.trans h2.symm)
      · exact hne_m3_2 (hm3.trans h2.symm)
      · exact hne_m2_3 (hm2.trans h3.symm)
      · exact hne_m3_3 (hm3.trans h3.symm)

end FourPrimesNoOddHoles

section FourPrimesIsomorphism

private lemma prime_dvd_prod_prime_pow_iff {p : Fin 4 → ℕ} (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (e : Fin 4 → ℕ) (i : Fin 4) :
    p i ∣ ∏ j, p j ^ e j ↔ 1 ≤ e i := by
  have hpi : p i = ∏ j : Fin 4, p j ^ (if j = i then 1 else 0) := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hpi, prod_prime_pow_dvd_iff hp hinj]
  constructor
  · intro h
    simpa using h i
  · intro h j
    split_ifs with hji
    · subst hji; exact h
    · exact Nat.zero_le _

private lemma exists_bool_exponents_of_dvd_prod_four_primes {p : Fin 4 → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) {m : ℕ}
    (hm : m ∣ ∏ i, p i) :
    m = ∏ i, p i ^ (if decide (p i ∣ m) then 1 else 0) := by
  have hm' : m ∣ ∏ i, p i ^ (1 : ℕ) := by simpa using hm
  obtain ⟨e, he, hmeq⟩ := exists_exponents_of_dvd_prod_prime_pow hp hinj (fun _ ↦ 1) hm'
  have hpow : ∀ i, e i = if decide (p i ∣ m) then 1 else 0 := fun i ↦ by
    have hiff : decide (p i ∣ m) = true ↔ 1 ≤ e i := by
      rw [decide_eq_true_eq, hmeq, prime_dvd_prod_prime_pow_iff hp hinj e i]
    have hei := he i
    cases hd : decide (p i ∣ m) with
    | false =>
      have h0 : e i = 0 := by
        by_contra hne
        have hge : 1 ≤ e i := by omega
        have ht := hiff.mpr hge
        simp [hd] at ht
      simp [h0]
    | true =>
      have h1 : e i = 1 := by
        have hge := hiff.mp hd
        omega
      simp [h1]
  conv_lhs => rw [hmeq]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hpow i]

private def divisorGraphFourPrimesIso {p : Fin 4 → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    annihilatingDivisorGraph (∏ i, p i) ≃g fourPrimesBitGraph where
  toFun m :=
    ⟨fun i ↦ decide (p i ∣ m.1),
      by
        by_contra! h
        have hm1 : m.1 = 1 := by
          calc
            m.1 = ∏ i, p i ^ (if decide (p i ∣ m.1) then 1 else 0) :=
              exists_bool_exponents_of_dvd_prod_four_primes hp hinj m.2.1
            _ = ∏ i, p i ^ 0 := Finset.prod_congr rfl fun i _ ↦ by
              simp [Bool.eq_false_iff.mpr (h i)]
            _ = 1 := by simp
        have := m.2.2.1
        omega,
      by
        by_contra! h
        have hmn : m.1 = ∏ i, p i := by
          calc
            m.1 = ∏ i, p i ^ (if decide (p i ∣ m.1) then 1 else 0) :=
              exists_bool_exponents_of_dvd_prod_four_primes hp hinj m.2.1
            _ = ∏ i, p i ^ 1 := Finset.prod_congr rfl fun i _ ↦ by
              simp [Bool.eq_true_of_not_eq_false (h i)]
            _ = ∏ i, p i := by simp
        have := m.2.2.2
        omega⟩
  invFun b :=
    ⟨∏ i, p i ^ (if b.1 i then 1 else 0),
      by
        have h : (∏ i, p i ^ if b.1 i then 1 else 0) ∣ ∏ i, p i ^ (1 : ℕ) :=
          dvd_prod_prime_pow_of_le p fun i ↦ by cases b.1 i <;> simp
        simpa using h,
      by
        obtain ⟨j, hj⟩ := b.2.1
        exact one_lt_prod_prime_pow_of_pos hp (j := j) (by simp [hj]),
      by
        obtain ⟨j, hj⟩ := b.2.2
        have h : (∏ i, p i ^ if b.1 i then 1 else 0) < ∏ i, p i ^ (1 : ℕ) :=
          prod_prime_pow_lt_of_le_of_lt hp hinj
            (fun i ↦ by cases b.1 i <;> simp) (j := j) (by simp [hj])
        simpa using h⟩
  left_inv m := by
    ext
    exact (exists_bool_exponents_of_dvd_prod_four_primes hp hinj m.2.1).symm
  right_inv b := by
    ext i
    dsimp only
    have hiff : p i ∣ ∏ j, p j ^ (if b.1 j then 1 else 0) ↔ b.1 i = true := by
      rw [prime_dvd_prod_prime_pow_iff hp hinj]
      cases b.1 i <;> simp
    cases hb : b.1 i
    · rw [decide_eq_false_iff_not, hiff, hb]; decide
    · rw [decide_eq_true_iff, hiff, hb]
  map_rel_iff' {m₁ m₂} := by
    simp only [fourPrimesBitGraph_adj, annihilatingDivisorGraph_adj, ne_eq, Subtype.ext_iff]
    have hm₁ := exists_bool_exponents_of_dvd_prod_four_primes hp hinj m₁.2.1
    have hm₂ := exists_bool_exponents_of_dvd_prod_four_primes hp hinj m₂.2.1
    have hne_iff :
        (fun i ↦ decide (p i ∣ m₁.1)) ≠ (fun i ↦ decide (p i ∣ m₂.1)) ↔ m₁.1 ≠ m₂.1 := by
      refine ⟨fun h heq ↦ h (by rw [heq]), fun h heq ↦ h ?_⟩
      rw [hm₁, hm₂]
      exact congrArg (fun f : Fin 4 → Bool ↦ ∏ i, p i ^ (if f i then 1 else 0)) heq
    have hdvd_iff :
        (∀ i, decide (p i ∣ m₁.1) = true ∨ decide (p i ∣ m₂.1) = true) ↔
          (∏ i, p i) ∣ m₁.1 * m₂.1 := by
      have hdvd_pow := prod_prime_pow_dvd_mul_iff hp hinj (fun _ ↦ 1)
        (fun i ↦ if decide (p i ∣ m₁.1) then 1 else 0)
        (fun i ↦ if decide (p i ∣ m₂.1) then 1 else 0)
      rw [← hm₁, ← hm₂] at hdvd_pow
      simp only [pow_one] at hdvd_pow
      rw [hdvd_pow]
      refine forall_congr' fun i ↦ ?_
      cases decide (p i ∣ m₁.1) <;> cases decide (p i ∣ m₂.1) <;> simp
    exact and_congr hne_iff hdvd_iff

end FourPrimesIsomorphism

section FourPrimesMain

/-- For any four pairwise distinct primes `p : Fin 4 → ℕ`, the annihilating-ideal graph of
`ZMod (∏ i, p i)` contains no odd hole. -/
theorem not_hasOddHole_annihilatingIdealGraph_prod_four_primes {p : Fin 4 → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (∏ i, p i))) := by
  rw [hasOddHole_annihilatingIdealGraph_zmod_iff_divisorGraph,
    PaperLib.SimpleGraph.Iso.hasOddHole_iff (divisorGraphFourPrimesIso hp hinj)]
  exact not_hasOddHole_fourPrimesBitGraph

/-- For any four pairwise distinct primes `p : Fin 4 → ℕ`, the complement of the annihilating-ideal
graph of `ZMod (∏ i, p i)` contains no odd hole. -/
theorem not_hasOddHole_compl_annihilatingIdealGraph_prod_four_primes {p : Fin 4 → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (∏ i, p i)))ᶜ := by
  rw [hasOddHole_compl_annihilatingIdealGraph_zmod_iff_divisorGraph,
    PaperLib.SimpleGraph.Iso.hasOddHole_iff (divisorGraphFourPrimesIso hp hinj).compl]
  exact not_hasOddHole_compl_fourPrimesBitGraph

/-- For any four pairwise distinct primes `p : Fin 4 → ℕ`, the annihilating-ideal graph of
`ZMod (∏ i, p i)` is perfect. -/
theorem isPerfect_annihilatingIdealGraph_prod_four_primes {p : Fin 4 → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    (annihilatingIdealGraph (ZMod (∏ i, p i))).IsPerfect :=
  PaperLib.SimpleGraph.IsBerge.isPerfect
    ⟨not_hasOddHole_annihilatingIdealGraph_prod_four_primes hp hinj,
      not_hasOddHole_compl_annihilatingIdealGraph_prod_four_primes hp hinj⟩

private lemma fin4_prime {p₁ p₂ p₃ p₄ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime) :
    ∀ i : Fin 4, (fun | (0 : Fin 4) => p₁ | 1 => p₂ | 2 => p₃ | 3 => p₄) i |>.Prime :=
  fun i ↦ by fin_cases i <;> assumption

private lemma fin4_inj {p₁ p₂ p₃ p₄ : ℕ}
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    Function.Injective (fun | (0 : Fin 4) => p₁ | 1 => p₂ | 2 => p₃ | 3 => p₄) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private lemma prod_fin4_eq (p₁ p₂ p₃ p₄ : ℕ) :
    (∏ i : Fin 4, (fun | (0 : Fin 4) => p₁ | 1 => p₂ | 2 => p₃ | 3 => p₄) i) =
      p₁ * p₂ * p₃ * p₄ :=
  Fin.prod_univ_four _

/-- For any four pairwise distinct primes `p₁, p₂, p₃, p₄`, the annihilating-ideal graph of
`ZMod (p₁ * p₂ * p₃ * p₄)` contains no odd hole. -/
theorem not_hasOddHole_annihilatingIdealGraph_four_primes {p₁ p₂ p₃ p₄ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (p₁ * p₂ * p₃ * p₄))) := by
  rw [← prod_fin4_eq p₁ p₂ p₃ p₄]
  exact not_hasOddHole_annihilatingIdealGraph_prod_four_primes
    (fin4_prime h₁ h₂ h₃ h₄) (fin4_inj h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄)

/-- For any four pairwise distinct primes `p₁, p₂, p₃, p₄`, the complement of the annihilating-ideal
graph of `ZMod (p₁ * p₂ * p₃ * p₄)` contains no odd hole. -/
theorem not_hasOddHole_compl_annihilatingIdealGraph_four_primes {p₁ p₂ p₃ p₄ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (p₁ * p₂ * p₃ * p₄)))ᶜ := by
  rw [← prod_fin4_eq p₁ p₂ p₃ p₄]
  exact not_hasOddHole_compl_annihilatingIdealGraph_prod_four_primes
    (fin4_prime h₁ h₂ h₃ h₄) (fin4_inj h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄)

/-- For any four pairwise distinct primes `p₁, p₂, p₃, p₄`, the annihilating-ideal graph of
`ZMod (p₁ * p₂ * p₃ * p₄)` is perfect. -/
theorem isPerfect_annihilatingIdealGraph_four_primes {p₁ p₂ p₃ p₄ : ℕ}
    (h₁ : p₁.Prime) (h₂ : p₂.Prime) (h₃ : p₃.Prime) (h₄ : p₄.Prime)
    (h₁₂ : p₁ ≠ p₂) (h₁₃ : p₁ ≠ p₃) (h₁₄ : p₁ ≠ p₄)
    (h₂₃ : p₂ ≠ p₃) (h₂₄ : p₂ ≠ p₄) (h₃₄ : p₃ ≠ p₄) :
    (annihilatingIdealGraph (ZMod (p₁ * p₂ * p₃ * p₄))).IsPerfect :=
  PaperLib.SimpleGraph.IsBerge.isPerfect
    ⟨not_hasOddHole_annihilatingIdealGraph_four_primes h₁ h₂ h₃ h₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄,
      not_hasOddHole_compl_annihilatingIdealGraph_four_primes h₁ h₂ h₃ h₄ h₁₂ h₁₃ h₁₄ h₂₃ h₂₄ h₃₄⟩

end FourPrimesMain

section ConcreteExample

example :
    ¬ HasOddHole (annihilatingIdealGraph (ZMod (2 * 3 * 5 * 7))) ∧
      ¬ HasOddHole (annihilatingIdealGraph (ZMod (2 * 3 * 5 * 7)))ᶜ ∧
      (annihilatingIdealGraph (ZMod (2 * 3 * 5 * 7))).IsPerfect :=
  ⟨not_hasOddHole_annihilatingIdealGraph_four_primes
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    not_hasOddHole_compl_annihilatingIdealGraph_four_primes
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    isPerfect_annihilatingIdealGraph_four_primes
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end ConcreteExample

end Papers.arxiv_2108_12260

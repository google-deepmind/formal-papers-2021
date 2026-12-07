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

public import Papers.arxiv_2110_10515.S33Lower
public import Papers.arxiv_2110_10515.S33EdgeClaims
public import Papers.arxiv_2110_10515.S33Minor
public import Papers.arxiv_2110_10515.S33CaseA0

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Planar Turán Number of $S_{3,3}$ (`arXiv:2110.10515`, Section 6)

Formalizes the upper bound and Theorem 1(v) of Section 6 (`\section{Planar Tur\'an number of
$S_{3,3}$}`) for Ghosh–Győri–Paulos–Xiao (`arXiv:2110.10515v3`) under standard Lean axioms on
canonical `SimpleGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.IsTopologicallyPlanar`, and
`SimpleGraph.planarExtremalNumber` carriers.

## Main declarations

* `Papers.«arxiv-2110.10515».claim_clm6_6`,
  `Papers.«arxiv-2110.10515».claim_clm5_6`,
  `Papers.«arxiv-2110.10515».claim_clm4_6`: unconditional $6$-$6$, $5$-$6$, and $4$-$6$ edge
  reduction claims (`Claims \ref{clm6-6}`, `\ref{clm5-6}`, `\ref{clm4-6}`).
* `Papers.«arxiv-2110.10515».lemma_cm5`: final degree-partition lemma (`Lemma \ref{cm5}`).
* `Papers.«arxiv-2110.10515».theorem_3_3_upper_all`: upper bound `e(G) ≤ 5 / 2 * n - 2` for
  every nonempty `(doubleStar 3 3)`-free topologically planar simple graph (`1 ≤ n`).
* `Papers.«arxiv-2110.10515».theorem_doublestarsmain_v_upper`,
  `Papers.«arxiv-2110.10515».theorem_doublestarsmain_v_even`,
  `Papers.«arxiv-2110.10515».theorem_doublestarsmain_v_repaired`: upper bound, even-$n$ Theorem
  1(v), and sharp repaired Theorem 1(v) (`⌊5 / 2 * n⌋ - 5 ≤ ex_P(n, S_{3,3}) ≤ 5 / 2 * n - 2`
  for `n ≥ 3`).

## Source correspondence

Corresponds to `main.tex` line 164 (`Theorem \ref{doublestarsmain}`
(v)) and lines 1012–1542 (`\section{Planar Tur\'an number of $S_{3,3}$}`).

## Formalization notes

See `README.md#formalization-notes` (lower bound in `Theorem \ref{doublestarsmain}(v)`
requires `⌊5 / 2 * n⌋ - 5` for odd `n ≥ 11`, since `ex_P(11, S_{3,3}) ≤ 22 < 22.5`).
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section Section6Proof

private lemma bound_real_of_nat_s33 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : 2 * G.edgeFinset.card + 4 ≤ 5 * Fintype.card V) :
    (G.edgeFinset.card : ℝ) ≤ 5 / 2 * (Fintype.card V : ℝ) - 2 := by
  have h' : (2 * G.edgeFinset.card + 4 : ℝ) ≤ 5 * (Fintype.card V : ℝ) := by exact_mod_cast h
  linarith

private lemma nat_of_bound_real_s33 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : (G.edgeFinset.card : ℝ) ≤ 5 / 2 * (Fintype.card V : ℝ) - 2) :
    2 * G.edgeFinset.card + 4 ≤ 5 * Fintype.card V := by
  have h' : (2 * G.edgeFinset.card + 4 : ℝ) ≤ 5 * (Fintype.card V : ℝ) := by linarith
  exact_mod_cast h'

private lemma card_coe_set_s33 {V : Type*} (S : Finset V) :
    Fintype.card ↥(S : Set V) = S.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]

private lemma edgeFinset_card_eq_ncard_s33 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeFinset.card = G.edgeSet.ncard := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

private lemma small_order_bound_s33 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (h1 : 1 ≤ Fintype.card V) (h8 : Fintype.card V ≤ 8) :
    2 * G.edgeFinset.card + 4 ≤ 5 * Fintype.card V := by
  by_cases h2 : Fintype.card V ≤ 2
  · have hle := card_edgeFinset_le_of_card_le_two G h2
    omega
  · have hEuler := card_edgeFinset_le_three_mul_sub_six hpl (by omega)
    omega

private lemma six_ge4_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    (ih : ∀ S : Finset V, 1 ≤ S.card → S.card < Fintype.card V →
      2 * (G.induce (S : Set V)).edgeSet.ncard + 4 ≤ 5 * S.card)
    (h9 : 9 ≤ Fintype.card V)
    {x y : V} (hxy : G.Adj x y) (hdx : 4 ≤ G.degree x) (hdy : G.degree y = 6) :
    2 * G.edgeFinset.card + 4 ≤ 5 * Fintype.card V := by
  classical
  let H : Finset V := insert y (G.neighborFinset y)
  obtain ⟨hHcard, hHbound⟩ := six_ge4_cut_bound_s33 G hpl hfree hxy hdx hdy
  change H.card = 7 at hHcard
  change (G.induce (H : Set V)).edgeFinset.card + ∑ v ∈ H, outerEdgeCount G H v ≤ 16 at hHbound
  have hHc_card : (Hᶜ : Finset V).card = Fintype.card V - 7 := by
    rw [Finset.card_compl, hHcard]
  have hIH := ih (Hᶜ) (by omega) (by omega)
  rw [← edgeFinset_card_eq_ncard_s33] at hIH
  have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
  omega

private lemma lemma_cm5_core {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    (h9 : 9 ≤ Fintype.card V)
    (hmin3 : ∀ v : V, 3 ≤ G.degree v)
    (hno46 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 4 ∧ G.degree y = 6)
    (hno56 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 6)
    (hno66 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 6 ∧ G.degree y = 6) :
    2 * G.edgeFinset.card + 4 ≤ 5 * Fintype.card V := by
  classical
  let A := Finset.univ.filter fun v : V ↦ G.degree v = 3
  let B := Finset.univ.filter fun v : V ↦ G.degree v = 4 ∨ G.degree v = 5
  let C := Finset.univ.filter fun v : V ↦ 6 ≤ G.degree v
  have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_AC : Disjoint A C := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_BC : Disjoint B C := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj_AB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
  have hABC : A ∪ B ∪ C = Finset.univ := by
    ext v
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hmin3 v; omega
  have hcard_part : A.card + B.card + C.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj_AB, ← Finset.card_union_of_disjoint hdisj_AB_C, hABC,
      Finset.card_univ]
  by_cases hC : C.Nonempty
  · obtain ⟨c₀, hc₀⟩ := hC
    have hc_adj_A : ∀ c ∈ C, ∀ w : V, G.Adj c w → w ∈ A := fun c hc w hcw ↦ by
      have hdc : 6 ≤ G.degree c := (Finset.mem_filter.mp hc).2
      have hdw3 := hmin3 w
      by_contra hwA
      have hdw4 : 4 ≤ G.degree w := by
        by_contra hlt
        exact hwA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      by_cases hdc7 : 7 ≤ G.degree c
      · exact claim_clm1 hfree hcw hdc7 hdw4
      · by_cases hdw7 : 7 ≤ G.degree w
        · exact claim_clm1 hfree hcw.symm hdw7 (by omega)
        · have hdc6 : G.degree c = 6 := by omega
          have hcases : G.degree w = 4 ∨ G.degree w = 5 ∨ G.degree w = 6 := by omega
          rcases hcases with h4 | h5 | h6
          · exact hno46 ⟨w, c, hcw.symm, h4, hdc6⟩
          · exact hno56 ⟨w, c, hcw.symm, h5, hdc6⟩
          · exact hno66 ⟨w, c, hcw.symm, h6, hdc6⟩
    have hA_ge6 : 6 ≤ A.card := by
      have hsub : G.neighborFinset c₀ ⊆ A := fun w hw ↦
        hc_adj_A c₀ hc₀ w ((G.mem_neighborFinset c₀ w).mp hw)
      have hle := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hle
      have := (Finset.mem_filter.mp hc₀).2
      omega
    have hC_ge1 : 1 ≤ C.card := Finset.card_pos.mpr ⟨c₀, hc₀⟩
    have hbip := card_bipartite_cutEdgeCount_le hpl hdisj_AC (by omega)
    have hsumA : ∑ v ∈ A, G.degree v = 3 * A.card := by
      calc _ = ∑ _v ∈ A, 3 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = 3 * A.card := by simp [mul_comm]
    have hsumB : ∑ v ∈ B, G.degree v ≤ 5 * B.card := by
      calc _ ≤ ∑ _v ∈ B, 5 := Finset.sum_le_sum fun v hv ↦ by
            have := (Finset.mem_filter.mp hv).2; omega
        _ = 5 * B.card := by simp [mul_comm]
    have hsumC : ∑ v ∈ C, G.degree v = cutEdgeCount G A C := by
      rw [cutEdgeCount_comm G A C, cutEdgeCount_def]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hsub : G.neighborFinset c ⊆ A := fun w hw ↦
        hc_adj_A c hc w ((G.mem_neighborFinset c w).mp hw)
      rw [Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree]
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsplit : ∑ v : V, G.degree v =
        (∑ v ∈ A, G.degree v) + (∑ v ∈ B, G.degree v) + ∑ v ∈ C, G.degree v := by
      rw [← Finset.sum_union hdisj_AB, ← Finset.sum_union hdisj_AB_C, hABC]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hC
    have hmax5 : ∀ v : V, G.degree v ≤ 5 := fun v ↦ by
      by_contra h6
      have hvC : v ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
      rw [hC] at hvC
      exact Finset.notMem_empty v hvC
    let B₄ := Finset.univ.filter fun v : V ↦ G.degree v = 4
    let B₅ := Finset.univ.filter fun v : V ↦ G.degree v = 5
    have hdisj_45 : Disjoint B₄ B₅ := Finset.disjoint_left.mpr fun v h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hdisj_A45 : Disjoint A (B₄ ∪ B₅) := Finset.disjoint_union_right.mpr
      ⟨Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega,
        Finset.disjoint_left.mpr fun v h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega⟩
    have hB_eq : B = B₄ ∪ B₅ := by
      ext v; simp only [B, B₄, B₅, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hB_card : B.card = B₄.card + B₅.card := by
      rw [hB_eq, Finset.card_union_of_disjoint hdisj_45]
    have hdeg_sum_eq :
        2 * G.edgeFinset.card = 3 * A.card + 4 * B₄.card + 5 * B₅.card := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hsplit : ∑ v : V, G.degree v =
          (∑ v ∈ A, G.degree v) + (∑ v ∈ B₄, G.degree v) + ∑ v ∈ B₅, G.degree v := by
        have hAB : A ∪ (B₄ ∪ B₅) = Finset.univ := by
          rw [← hB_eq]; rw [hC, Finset.union_empty] at hABC; exact hABC
        rw [add_assoc, ← Finset.sum_union hdisj_45, ← Finset.sum_union hdisj_A45, hAB]
      have hsA : ∑ v ∈ A, G.degree v = 3 * A.card := by
        calc _ = ∑ _v ∈ A, 3 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
          _ = 3 * A.card := by simp [mul_comm]
      have hs4 : ∑ v ∈ B₄, G.degree v = 4 * B₄.card := by
        calc _ = ∑ _v ∈ B₄, 4 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
          _ = 4 * B₄.card := by simp [mul_comm]
      have hs5 : ∑ v ∈ B₅, G.degree v = 5 * B₅.card := by
        calc _ = ∑ _v ∈ B₅, 5 := Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2
          _ = 5 * B₅.card := by simp [mul_comm]
      omega
    have hC0 : C.card = 0 := by rw [hC, Finset.card_empty]
    by_cases hdef : 4 ≤ 2 * A.card + B₄.card
    · omega
    · exfalso
      have hcases : A.card = 0 ∨ (A.card = 1 ∧ B₄.card = 0) ∨ (A.card = 1 ∧ B₄.card = 1) := by
        omega
      rcases hcases with hA0 | ⟨hA1, h40⟩ | ⟨hA1, h41⟩
      · have hmin4 : ∀ v : V, 4 ≤ G.degree v := fun v ↦ by
          by_contra hlt4
          have hvA : v ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := hmin3 v; omega⟩
          have := Finset.card_pos.mpr ⟨v, hvA⟩
          omega
        exact cm5_a0_k_le3_absurd hpl hfree h9 hmin4 hmax5 (show B₄.card ≤ 3 by omega)
      · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hA1
        have hxA : x ∈ A := hx_eq ▸ Finset.mem_singleton_self x
        have hdx : G.degree x = 3 := (Finset.mem_filter.mp hxA).2
        have hB5_all : ∀ v : V, v ≠ x → G.degree v = 5 := fun v hvx ↦ by
          have hv_notA : v ∉ A := by rw [hx_eq, Finset.mem_singleton]; exact hvx
          have hv_not4 : v ∉ B₄ := fun h ↦ by
            have := Finset.card_pos.mpr ⟨v, h⟩; omega
          have hdv3 := hmin3 v
          have hdv5 := hmax5 v
          have hne3 : G.degree v ≠ 3 := fun h ↦
            hv_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hne4 : G.degree v ≠ 4 := fun h ↦
            hv_not4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        have hsub : Finset.univ.erase x ⊆ G.neighborFinset x := fun v hv ↦ by
          have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
          by_contra hnvx
          exact deg_five_neighbors_deg_five_absurd hpl hfree (hB5_all v hvx) fun w hw ↦
            hB5_all w fun h ↦ hnvx ((G.mem_neighborFinset x v).mpr
              (h ▸ ((G.mem_neighborFinset v w).mp hw)).symm)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
          G.card_neighborFinset_eq_degree, hdx] at hle
        omega
      · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hA1
        obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp h41
        have hxA : x ∈ A := hx_eq ▸ Finset.mem_singleton_self x
        have hy4 : y ∈ B₄ := hy_eq ▸ Finset.mem_singleton_self y
        have hdx : G.degree x = 3 := (Finset.mem_filter.mp hxA).2
        have hdy : G.degree y = 4 := (Finset.mem_filter.mp hy4).2
        have hxy_ne : x ≠ y := fun h ↦ by rw [h] at hdx; omega
        have hB5_all : ∀ v : V, v ≠ x → v ≠ y → G.degree v = 5 := fun v hvx hvy ↦ by
          have hv_notA : v ∉ A := by rw [hx_eq, Finset.mem_singleton]; exact hvx
          have hv_not4 : v ∉ B₄ := by rw [hy_eq, Finset.mem_singleton]; exact hvy
          have hdv3 := hmin3 v
          have hdv5 := hmax5 v
          have hne3 : G.degree v ≠ 3 := fun h ↦
            hv_notA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hne4 : G.degree v ≠ 4 := fun h ↦
            hv_not4 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          omega
        by_cases hn9 : Fintype.card V = 9
        · exact cm5_n9_a1_k1_absurd hpl hfree hn9 hxy_ne hdx hdy hB5_all
        · have hn10 : 10 ≤ Fintype.card V := by omega
          have hsub : Finset.univ \ ({x, y} : Finset V) ⊆
              G.neighborFinset x ∪ G.neighborFinset y := fun v hv ↦ by
            have hv_diff := Finset.mem_sdiff.mp hv
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_diff
            by_contra hnot
            refine deg_five_neighbors_deg_five_absurd hpl hfree
              (hB5_all v hv_diff.2.1 hv_diff.2.2) fun w hw ↦ ?_
            refine hB5_all w (fun h ↦ hnot (Finset.mem_union_left _ ?_))
              (fun h ↦ hnot (Finset.mem_union_right _ ?_))
            · exact (G.mem_neighborFinset x v).mpr (h ▸ ((G.mem_neighborFinset v w).mp hw)).symm
            · exact (G.mem_neighborFinset y v).mpr (h ▸ ((G.mem_neighborFinset v w).mp hw)).symm
          have hle := Finset.card_le_card hsub
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Finset.card_pair hxy_ne] at hle
          have hunion := (Finset.card_union_le (G.neighborFinset x) (G.neighborFinset y))
          rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hdx, hdy] at hunion
          omega

private lemma theorem_3_3_upper_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → 1 ≤ n → G.IsTopologicallyPlanar → (doubleStar 3 3).Free G →
      2 * G.edgeFinset.card + 4 ≤ 5 * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard h1 hpl hfree
    classical
    have hIH : ∀ S : Finset V, 1 ≤ S.card → S.card < Fintype.card V →
        2 * (G.induce (S : Set V)).edgeSet.ncard + 4 ≤ 5 * S.card := by
      intro S hS1 hSlt
      rw [← edgeFinset_card_eq_ncard_s33]
      have hcardS := card_coe_set_s33 S
      exact ih S.card (hcard ▸ hSlt) (G.induce (S : Set V)) hcardS hS1
        (hpl.induce (S : Set V)) (free_induce hfree (S : Set V))
    subst hcard
    by_cases hn8 : Fintype.card V ≤ 8
    · exact small_order_bound_s33 hpl h1 hn8
    · have h9 : 9 ≤ Fintype.card V := by omega
      by_cases hdeg2 : ∃ v : V, G.degree v ≤ 2
      · obtain ⟨v, hdv⟩ := hdeg2
        have hdel := card_edgeFinset_erase_vertex G v
        have hrem := hIH ({v}ᶜ) (by rw [Finset.card_compl, Finset.card_singleton]; omega)
          (by rw [Finset.card_compl, Finset.card_singleton]; omega)
        rw [← edgeFinset_card_eq_ncard_s33, Finset.card_compl, Finset.card_singleton] at hrem
        omega
      · push Not at hdeg2
        have hmin3 : ∀ v : V, 3 ≤ G.degree v := fun v ↦ hdeg2 v
        by_cases h33 : ∃ x y : V, G.Adj x y ∧ G.degree x = 3 ∧ G.degree y = 3
        · obtain ⟨x, y, hxy, hdx, hdy⟩ := h33
          have hdel := card_edgeFinset_erase_pair G hxy
          have hcomp_card : (({x, y}ᶜ : Finset V)).card = Fintype.card V - 2 := by
            rw [Finset.card_compl, Finset.card_pair hxy.ne]
          have hrem := hIH ({x, y}ᶜ) (by omega) (by omega)
          rw [← edgeFinset_card_eq_ncard_s33, hcomp_card] at hrem
          omega
        · by_cases h66 : ∃ x y : V, G.Adj x y ∧ G.degree x = 6 ∧ G.degree y = 6
          · obtain ⟨x, y, hxy, hdx, hdy⟩ := h66
            exact six_ge4_step G hpl hfree hIH h9 hxy (by omega) hdy
          · by_cases h56 : ∃ x y : V, G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 6
            · obtain ⟨x, y, hxy, hdx, hdy⟩ := h56
              exact six_ge4_step G hpl hfree hIH h9 hxy (by omega) hdy
            · by_cases h46 : ∃ x y : V, G.Adj x y ∧ G.degree x = 4 ∧ G.degree y = 6
              · obtain ⟨x, y, hxy, hdx, hdy⟩ := h46
                exact six_ge4_step G hpl hfree hIH h9 hxy (by omega) hdy
              · exact lemma_cm5_core G hpl hfree h9 hmin3 h46 h56 h66

/-- Upper bound `e(G) ≤ (5 / 2) * n - 2` for every nonempty `(doubleStar 3 3)`-free
topologically planar finite simple graph `G` (`1 ≤ Fintype.card V`). -/
theorem theorem_3_3_upper_all {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : 1 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G) :
    (G.edgeFinset.card : ℝ) ≤ 5 / 2 * (Fintype.card V : ℝ) - 2 :=
  bound_real_of_nat_s33 (theorem_3_3_upper_aux (Fintype.card V) G rfl h1 hpl hfree)

private lemma six_ge4_claim_s33 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : 1 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : 4 ≤ G.degree x) (hdy : G.degree y = 6) :
    (G.edgeFinset.card : ℝ) ≤ 5 / 2 * (Fintype.card V : ℝ) - 2 := by
  classical
  by_cases hn8 : Fintype.card V ≤ 8
  · exact bound_real_of_nat_s33 (small_order_bound_s33 hpl h1 hn8)
  · refine bound_real_of_nat_s33
      (six_ge4_step G hpl hfree ?_ (by omega) hxy hdx hdy)
    intro S hS1 _
    rw [← edgeFinset_card_eq_ncard_s33, ← card_coe_set_s33 S]
    exact nat_of_bound_real_s33 (theorem_3_3_upper_all (G.induce (S : Set V))
      (by rw [card_coe_set_s33]; exact hS1) (hpl.induce _) (free_induce hfree _))

/-- Section 6, Claim `\ref{clm6-6}` (`arXiv:2110.10515`): if a `(doubleStar 3 3)`-free
topologically planar graph `G` (`1 ≤ Fintype.card V`) contains a `6`–`6` edge, then
`(G.edgeFinset.card : ℝ) ≤ (5 / 2) * (Fintype.card V : ℝ) - 2`. -/
theorem claim_clm6_6 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : 1 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : G.degree x = 6) (hdy : G.degree y = 6) :
    (G.edgeFinset.card : ℝ) ≤ 5 / 2 * (Fintype.card V : ℝ) - 2 :=
  six_ge4_claim_s33 G h1 hpl hfree hxy (by omega) hdy

/-- Section 6, Claim `\ref{clm5-6}` (`arXiv:2110.10515`): if a `(doubleStar 3 3)`-free
topologically planar graph `G` (`1 ≤ Fintype.card V`) contains a `5`–`6` edge, then
`(G.edgeFinset.card : ℝ) ≤ (5 / 2) * (Fintype.card V : ℝ) - 2`. -/
theorem claim_clm5_6 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : 1 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : G.degree x = 5) (hdy : G.degree y = 6) :
    (G.edgeFinset.card : ℝ) ≤ 5 / 2 * (Fintype.card V : ℝ) - 2 :=
  six_ge4_claim_s33 G h1 hpl hfree hxy (by omega) hdy

/-- Section 6, Claim `\ref{clm4-6}` (`arXiv:2110.10515`): if a `(doubleStar 3 3)`-free
topologically planar graph `G` (`1 ≤ Fintype.card V`) contains a `4`–`6` edge, then
`(G.edgeFinset.card : ℝ) ≤ (5 / 2) * (Fintype.card V : ℝ) - 2`. -/
theorem claim_clm4_6 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : 1 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : G.degree x = 4) (hdy : G.degree y = 6) :
    (G.edgeFinset.card : ℝ) ≤ 5 / 2 * (Fintype.card V : ℝ) - 2 :=
  six_ge4_claim_s33 G h1 hpl hfree hxy (by omega) hdy

/-- Section 6, Lemma `\ref{cm5}` (`arXiv:2110.10515`): under the Section 6 standing minimum-degree
`≥ 3` assumption, if a `(doubleStar 3 3)`-free topologically planar graph `G` (`1 ≤ Fintype.card V`)
has no `4`–`6`, `5`–`6`, or `6`–`6` edge (generalizing the paper statement by not requiring the
no-`3`–`3`-edge reduction), then `(G.edgeFinset.card : ℝ) ≤ (5 / 2) * (Fintype.card V : ℝ) - 2`. -/
theorem lemma_cm5 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h1 : 1 ≤ Fintype.card V) (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 3).Free G)
    (hmin3 : ∀ v : V, 3 ≤ G.degree v)
    (hno46 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 4 ∧ G.degree y = 6)
    (hno56 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 6)
    (hno66 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 6 ∧ G.degree y = 6) :
    (G.edgeFinset.card : ℝ) ≤ 5 / 2 * (Fintype.card V : ℝ) - 2 := by
  classical
  by_cases hn8 : Fintype.card V ≤ 8
  · exact bound_real_of_nat_s33 (small_order_bound_s33 hpl h1 hn8)
  · exact bound_real_of_nat_s33
      (lemma_cm5_core G hpl hfree (by omega) hmin3 hno46 hno56 hno66)

/-- Upper-bound half of Theorem 1(v) of `arXiv:2110.10515`: for every `n ≥ 1`,
`(planarExtremalNumber n (doubleStar 3 3) : ℝ) ≤ (5 / 2) * n - 2`. -/
theorem theorem_doublestarsmain_v_upper {n : ℕ} (hn : 1 ≤ n) :
    (planarExtremalNumber n (doubleStar 3 3) : ℝ) ≤ 5 / 2 * (n : ℝ) - 2 :=
  planarExtremalNumber_doubleStar_le_real fun G _ hpl hfree ↦ by
    simpa only [Fintype.card_fin] using theorem_3_3_upper_all G (by simpa) hpl hfree

/-- Even-order Theorem 1(v) of `arXiv:2110.10515`: for every even `n ≥ 4`,
`(5 / 2) * n - 5 ≤ planarExtremalNumber n (doubleStar 3 3) ≤ (5 / 2) * n - 2`. -/
theorem theorem_doublestarsmain_v_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    5 / 2 * (n : ℝ) - 5 ≤ (planarExtremalNumber n (doubleStar 3 3) : ℝ) ∧
      (planarExtremalNumber n (doubleStar 3 3) : ℝ) ≤ 5 / 2 * (n : ℝ) - 2 :=
  ⟨theorem_doublestarsmain_v_lower_even hn heven,
    theorem_doublestarsmain_v_upper (by omega)⟩

/-- Sharp repaired **Theorem 1(v) of `arXiv:2110.10515`**: for every `n ≥ 3`,
`⌊(5 / 2) * n⌋ - 5 ≤ planarExtremalNumber n (doubleStar 3 3) ≤ (5 / 2) * n - 2`. -/
theorem theorem_doublestarsmain_v_repaired {n : ℕ} (hn : 3 ≤ n) :
    ((5 * n / 2 : ℕ) : ℝ) - 5 ≤ (planarExtremalNumber n (doubleStar 3 3) : ℝ) ∧
      (planarExtremalNumber n (doubleStar 3 3) : ℝ) ≤ 5 / 2 * (n : ℝ) - 2 :=
  ⟨theorem_doublestarsmain_v_lower_repaired hn,
    theorem_doublestarsmain_v_upper (by omega)⟩

end Section6Proof

end Papers.arxiv_2110_10515

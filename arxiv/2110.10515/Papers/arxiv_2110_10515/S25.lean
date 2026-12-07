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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith

/-!
# Planar Turán Number of $S_{2,5}$ (`arXiv:2110.10515`, Section 5)

Formalizes Section 5 and Theorem 1(iv) of Debarun Ghosh, Ervin Győri, Addisu Paulos, and
Chuanqi Xiao, *Planar Turán Number of Double Stars* (`arXiv:2110.10515v3`) on canonical
`SimpleGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.IsTopologicallyPlanar`, and
`SimpleGraph.planarExtremalNumber` carriers, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.10515».theorem_2_5_upper_graph`: inductive upper bound
  `e(G) ≤ (20 / 7) * n` for every `n`-vertex `(doubleStar 2 5)`-free topologically planar graph
  `G`.
* `Papers.«arxiv-2110.10515».claim_deg8_s25`,
  `Papers.«arxiv-2110.10515».claim_deg7_s25`,
  `Papers.«arxiv-2110.10515».claim_6_6_s25`: unconditional Section 5 reduction claims for a
  vertex of degree at least `8`, a vertex of degree `7`, and a `6`–`6` edge.
* `Papers.«arxiv-2110.10515».theorem_doublestarsmain_iv`: Theorem 1(iv), proving
  `planarExtremalNumber n (doubleStar 2 5) ≤ (20 / 7) * n` for all `n ≥ 1`.

## Source correspondence

Corresponds to `main.tex` (`\ref{doublestarsmain}` item `(iv)`,
line 163, and `\section{Planar Tur\'an number of $S_{2,5}$}`, lines 630–1009).

## Formalization notes

None for the formalized statements. (In the proof of Claim 1 on line 638, `main.tex` writes
`$d(v) \ge 7$` where `$d(v) \ge 8$` is stated in Claim 1 and used in the argument.)
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section UpperBound

private lemma notMem_nb {V : Type*} (G : SimpleGraph V) (v : V) [Fintype V]
    [DecidableRel G.Adj] : v ∉ G.neighborFinset v :=
  fun h ↦ G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)

private lemma delete_subset_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} {m : ℕ} (hHne : H.Nonempty)
    (hle : G.edgeFinset.card ≤ (G.induce ((Hᶜ : Finset V) : Set V)).edgeFinset.card + m)
    (hm : (m : ℝ) ≤ 20 / 7 * (H.card : ℝ))
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  have hHn : H.card ≤ Fintype.card V := Finset.card_le_univ H
  have hcardS : Fintype.card ↥((Hᶜ : Finset V) : Set V) = Fintype.card V - H.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_compl]
  have hSbound := hIH Hᶜ (by have := Finset.card_pos.mpr hHne; omega)
  have hleR : (G.edgeFinset.card : ℝ) ≤
      ((G.induce ((Hᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) + m := by exact_mod_cast hle
  rw [hcardS, Nat.cast_sub hHn] at hSbound
  linarith

private lemma delete_deg_le_two_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u : V} (hdu : G.degree u ≤ 2)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  classical
  have hdel := card_edgeFinset_erase_vertex G u
  refine delete_subset_step G (H := {u}) (m := 2) ⟨u, Finset.mem_singleton_self u⟩ (by omega) ?_ hIH
  simp only [Finset.card_singleton, Nat.cast_one, Nat.cast_ofNat]; norm_num

private lemma outerEdgeCount_eq_zero_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {v : V}
    (hsub : G.neighborFinset v ⊆ H) : outerEdgeCount G H v = 0 := by
  rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact hsub

private lemma card_edgeFinset_induce_commonNeighbors_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    {x y : V} (hxy : G.Adj x y) {S₁ : Finset V}
    (hS : S₁ ⊆ G.neighborFinset x ∩ G.neighborFinset y) (hne : S₁.Nonempty) :
    (G.induce (S₁ : Set V)).edgeFinset.card + 1 ≤ S₁.card := by
  have hacyc := isAcyclic_induce_commonNeighbors hpl hxy (S₁ : Set V) fun z hz ↦ by
    have hz' := hS (by simpa using hz)
    simpa only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Set.mem_inter_iff,
      SimpleGraph.mem_neighborSet] using hz'
  exact card_edgeFinset_induce_le_sub_one_of_isAcyclic G hacyc hne

private lemma degree_le_two_of_adj_of_eight_le_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 2 5).Free G)
    {v u : V} (hv : 8 ≤ G.degree v) (hvu : G.Adj v u) : G.degree u ≤ 2 := by
  classical
  by_contra hgt
  have hunion := card_union_neighborFinset_le_of_doubleStar_free (doubleStar_free_comm.mp hfree)
    hvu (by omega) (by omega)
  have hcard := Finset.card_le_card (Finset.insert_subset
    (Finset.mem_union_right _ ((G.mem_neighborFinset u v).mpr hvu.symm))
    Finset.subset_union_left : insert v (G.neighborFinset v) ⊆ _)
  rw [Finset.card_insert_of_notMem (notMem_nb G v), G.card_neighborFinset_eq_degree] at hcard; omega

private lemma deg8_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : (doubleStar 2 5).Free G)
    {v : V} (hv : 8 ≤ G.degree v)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; omega :
    0 < (G.neighborFinset v).card)
  exact delete_deg_le_two_step G
    (degree_le_two_of_adj_of_eight_le_degree hfree hv ((G.mem_neighborFinset v u).mp hu)) hIH

private lemma degree_le_two_of_outerEdgeCount_pos_of_degree_eq_seven {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 2 5).Free G)
    {v u : V} (hv : G.degree v = 7) (hvu : u ∈ G.neighborFinset v)
    (hout : 0 < outerEdgeCount G (insert v (G.neighborFinset v)) u) : G.degree u ≤ 2 := by
  let H : Finset V := insert v (G.neighborFinset v)
  change 0 < outerEdgeCount G H u at hout
  have hvu_adj : G.Adj v u := (G.mem_neighborFinset v u).mp hvu
  by_contra hgt
  have hle : H.card + outerEdgeCount G H u ≤ 5 + 2 + 1 :=
    card_subset_add_outerEdgeCount_le (doubleStar_free_comm.mp hfree) hvu_adj
      (by omega : 5 + 1 ≤ G.degree v) (by omega : 2 + 1 ≤ G.degree u) Subset.rfl
      (Finset.insert_subset (Finset.mem_union_right _ ((G.mem_neighborFinset u v).mpr hvu_adj.symm))
        Finset.subset_union_left)
  have hH : H.card = 8 := by
    rw [Finset.card_insert_of_notMem (notMem_nb G v), G.card_neighborFinset_eq_degree, hv]
  omega

private lemma deg7_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 5).Free G) {v : V} (hv : G.degree v = 7)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  classical
  let H : Finset V := insert v (G.neighborFinset v)
  by_cases hout : ∃ u ∈ G.neighborFinset v, 0 < outerEdgeCount G H u
  · obtain ⟨u, hu, hu_out⟩ := hout
    exact delete_deg_le_two_step G
      (degree_le_two_of_outerEdgeCount_pos_of_degree_eq_seven hfree hv hu hu_out) hIH
  · push Not at hout
    have hHcard : H.card = 8 := by
      rw [Finset.card_insert_of_notMem (notMem_nb G v), G.card_neighborFinset_eq_degree, hv]
    have hout0 : ∀ x ∈ H, outerEdgeCount G H x = 0 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with hxv | hxv
      · exact hxv ▸ outerEdgeCount_eq_zero_of_subset (Finset.subset_insert _ _)
      · exact Nat.eq_zero_of_le_zero (hout x hxv)
    have hcardH : Fintype.card ↥(H : Set V) = 8 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hHcard]
    have hH_edges := card_edgeFinset_le_three_mul_sub_six (hpl.induce (H : Set V)) (by omega)
    have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
    have hsum0 : ∑ x ∈ H, outerEdgeCount G H x = 0 := Finset.sum_eq_zero hout0
    refine delete_subset_step G (H := H) (m := 18) ⟨v, Finset.mem_insert_self _ _⟩ (by omega) ?_ hIH
    rw [hHcard]; norm_num

private lemma outerEdgeCount_le_one_of_adj_deg_six {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 2 5).Free G)
    {H : Finset V} {u v : V} (huv : G.Adj u v) (hdu : G.degree u = 6)
    (huH : u ∈ H) (hNuH : G.neighborFinset u ⊆ H) : outerEdgeCount G H v ≤ 1 := by
  by_contra hgt
  have hinner : 1 ≤ innerEdgeCount G H v := by
    rw [innerEdgeCount_def]
    exact Finset.card_pos.mpr
      ⟨u, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huH⟩⟩
  let Hu : Finset V := insert u (G.neighborFinset u)
  have hHu_card : Hu.card = 7 := by
    rw [Finset.card_insert_of_notMem (notMem_nb G u), G.card_neighborFinset_eq_degree, hdu]
  have hHu_union : Hu ⊆ G.neighborFinset u ∪ G.neighborFinset v :=
    Finset.insert_subset (Finset.mem_union_right _ ((G.mem_neighborFinset v u).mpr huv.symm))
      Finset.subset_union_left
  have hle : Hu.card + outerEdgeCount G H v ≤ 5 + 2 + 1 :=
    outerEdgeCount_le_of_inner_and_subset (doubleStar_free_comm.mp hfree) huv
      (by omega : 5 + 1 ≤ G.degree u) (Finset.insert_subset huH hNuH) hHu_union (by omega)
  omega

private lemma outerEdgeCount_eq_zero_of_deg_six_insert {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 2 5).Free G)
    {H : Finset V} {u v z : V} (huv : G.Adj u v) (hvz : G.Adj v z) (hdu : G.degree u = 6)
    (hzu : z ≠ u) (huH : u ∈ H) (hzH : z ∈ H) (hHcard : H.card = 8)
    (hHsub : H ⊆ insert z (insert u (G.neighborFinset u))) : outerEdgeCount G H v = 0 := by
  have hinner : 2 ≤ innerEdgeCount G H v := by
    rw [innerEdgeCount_def, ← Finset.card_pair hzu.symm]
    refine Finset.card_le_card fun w hw ↦ ?_
    rcases Finset.mem_insert.mp hw with hwu | hw'
    · rw [hwu]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huH⟩
    · rw [Finset.mem_singleton.mp hw']
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v z).mpr hvz, hzH⟩
  have hH_union : H ⊆ G.neighborFinset u ∪ G.neighborFinset v := fun w hw ↦ by
    rcases Finset.mem_insert.mp (hHsub hw) with hwz | hw'
    · rw [hwz]; exact Finset.mem_union_right _ ((G.mem_neighborFinset v z).mpr hvz)
    · rcases Finset.mem_insert.mp hw' with hwu | hwu
      · rw [hwu]; exact Finset.mem_union_right _ ((G.mem_neighborFinset v u).mpr huv.symm)
      · exact Finset.mem_union_left _ hwu
  exact outerEdgeCount_eq_zero_of_inner_ge (doubleStar_free_comm.mp hfree) huv
    (by omega) Subset.rfl hH_union hinner (by omega)

private lemma exists_neighbor_outside_common {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hdu : G.degree u = 6) (hS4 : (G.neighborFinset u ∩ G.neighborFinset v).card = 4) :
    ∃ w : V, G.Adj u w ∧ w ≠ v ∧ w ∉ G.neighborFinset u ∩ G.neighborFinset v ∧
      G.neighborFinset u = insert w (insert v (G.neighborFinset u ∩ G.neighborFinset v)) := by
  let S := G.neighborFinset u ∩ G.neighborFinset v
  have hvS : v ∉ S := fun h ↦ notMem_nb G v (Finset.mem_inter.mp h).2
  have hsub : insert v S ⊆ G.neighborFinset u :=
    Finset.insert_subset ((G.mem_neighborFinset u v).mpr huv) Finset.inter_subset_left
  have hne : (G.neighborFinset u \ insert v S).Nonempty := by
    rw [← Finset.card_pos]
    have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (insert v S)
    rw [Finset.inter_eq_right.mpr hsub, Finset.card_insert_of_notMem hvS,
      G.card_neighborFinset_eq_degree, hdu, hS4] at hsp; omega
  obtain ⟨w, hw⟩ := hne
  rcases Finset.mem_sdiff.mp hw with ⟨hwu, hw_nins⟩
  have heq : G.neighborFinset u = insert w (insert v S) := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hwu hsub) ?_).symm
    rw [Finset.card_insert_of_notMem hw_nins, Finset.card_insert_of_notMem hvS,
      G.card_neighborFinset_eq_degree, hdu, hS4]
  exact ⟨w, (G.mem_neighborFinset u w).mp hwu, fun h ↦ hw_nins (h ▸ Finset.mem_insert_self _ _),
    fun h ↦ hw_nins (Finset.mem_insert_of_mem h), heq⟩

private lemma neighborFinset_eq_insert_common_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hdu : G.degree u = 6) (hS5 : (G.neighborFinset u ∩ G.neighborFinset v).card = 5) :
    G.neighborFinset u = insert v (G.neighborFinset u ∩ G.neighborFinset v) := by
  have hvS : v ∉ G.neighborFinset u ∩ G.neighborFinset v :=
    fun h ↦ notMem_nb G v (Finset.mem_inter.mp h).2
  refine (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset ((G.mem_neighborFinset u v).mpr huv) Finset.inter_subset_left) ?_).symm
  rw [Finset.card_insert_of_notMem hvS, hS5, G.card_neighborFinset_eq_degree, hdu]

private lemma card_edgeFinset_induce_four_le {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y e f : V}
    (hnfx : ¬ G.Adj x f) (hney : ¬ G.Adj y e) :
    (G.induce (({x, y, e, f} : Finset V) : Set V)).edgeFinset.card ≤
      3 + if G.Adj e f then 1 else 0 := by
  let H₀ : Finset V := {x, y, e, f}
  have ⟨hx₀, hy₀, he₀, hf₀⟩ : x ∈ H₀ ∧ y ∈ H₀ ∧ e ∈ H₀ ∧ f ∈ H₀ := by simp [H₀]
  let S3 : Finset (Sym2 ↥(H₀ : Set V)) :=
    {s(⟨x, hx₀⟩, ⟨y, hy₀⟩), s(⟨x, hx₀⟩, ⟨e, he₀⟩), s(⟨y, hy₀⟩, ⟨f, hf₀⟩)}
  let S4 : Finset (Sym2 ↥(H₀ : Set V)) :=
    if G.Adj e f then insert s(⟨e, he₀⟩, ⟨f, hf₀⟩) S3 else S3
  have hS3_sub : S3 ⊆ S4 := by
    by_cases hef : G.Adj e f <;> simp [S4, hef, Finset.subset_insert]
  have hmem (z : ↥(H₀ : Set V)) :
      z = ⟨x, hx₀⟩ ∨ z = ⟨y, hy₀⟩ ∨ z = ⟨e, he₀⟩ ∨ z = ⟨f, hf₀⟩ := by
    rcases (by simpa [H₀] using z.2 : z.1 = x ∨ z.1 = y ∨ z.1 = e ∨ z.1 = f) with
      h | h | h | h <;> simp [Subtype.ext_iff, h]
  have hsub : (G.induce (H₀ : Set V)).edgeFinset ⊆ S4 := by
    intro ed hed
    induction ed using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.induce_adj] at hed
    rcases hmem a with rfl | rfl | rfl | rfl <;> rcases hmem b with rfl | rfl | rfl | rfl <;>
      solve
      | exact (G.loopless.irrefl _ hed).elim
      | exact (hnfx hed).elim
      | exact (hnfx hed.symm).elim
      | exact (hney hed).elim
      | exact (hney hed.symm).elim
      | (apply hS3_sub; simp [S3])
      | (apply hS3_sub; rw [Sym2.eq_swap]; simp [S3])
      | simp [S4, show G.Adj e f from hed]
      | (rw [Sym2.eq_swap]; simp [S4, show G.Adj e f from hed.symm])
  have hS4 : S4.card ≤ 3 + if G.Adj e f then 1 else 0 := by
    by_cases hef : G.Adj e f <;> simp only [S4, hef, ↓reduceIte]
    · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_three 1)
    · exact Finset.card_le_three
  exact (Finset.card_le_card hsub).trans hS4

private lemma edge_6_6_five_triangles_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 5).Free G) {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = 6) (hdy : G.degree y = 6)
    (hS5 : (G.neighborFinset x ∩ G.neighborFinset y).card = 5)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hS₁card : S₁.card = 5 := hS5
  let H₀ : Finset V := {x, y}
  let H : Finset V := H₀ ∪ S₁
  have hxS : x ∉ S₁ := fun h ↦ notMem_nb G x (Finset.mem_inter.mp h).1
  have hyS : y ∉ S₁ := fun h ↦ notMem_nb G y (Finset.mem_inter.mp h).2
  have hdisj : Disjoint H₀ S₁ := by simp [H₀, hxS, hyS]
  have hH₀card : H₀.card = 2 := Finset.card_pair hxy.ne
  have hHcard : H.card = 7 := by rw [Finset.card_union_of_disjoint hdisj, hH₀card, hS₁card]
  have ⟨hxH, hyH⟩ : x ∈ H ∧ y ∈ H := by simp [H, H₀]
  have hNx_sub : G.neighborFinset x ⊆ H := by
    rw [neighborFinset_eq_insert_common_five hxy hdx hS₁card]
    exact Finset.insert_subset hyH Finset.subset_union_right
  have hNy_sub : G.neighborFinset y ⊆ H := by
    rw [neighborFinset_eq_insert_common_five hxy.symm hdy
      (by simpa [Finset.inter_comm] using hS₁card), Finset.inter_comm]
    exact Finset.insert_subset hxH Finset.subset_union_right
  have hout_S₁ : ∀ s ∈ S₁, outerEdgeCount G H s ≤ 1 := fun s hs ↦
    outerEdgeCount_le_one_of_adj_deg_six hfree
      ((G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1) hdx hxH hNx_sub
  have hsum_out : ∑ v ∈ H, outerEdgeCount G H v ≤ 5 := by
    rw [Finset.sum_union hdisj, Finset.sum_pair hxy.ne,
      outerEdgeCount_eq_zero_of_subset hNx_sub, outerEdgeCount_eq_zero_of_subset hNy_sub]
    have hs := Finset.sum_le_sum hout_S₁
    simp only [Finset.sum_const, hS₁card, smul_eq_mul, mul_one] at hs; omega
  have hcardH₀ : Fintype.card ↥(H₀ : Set V) = 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset, hH₀card]
  have hH₀_edges := card_edgeFinset_le_of_card_le_two (G.induce (H₀ : Set V)) (by omega)
  have hcut : cutEdgeCount G H₀ S₁ ≤ 10 := by
    rw [cutEdgeCount_def, Finset.sum_pair hxy.ne]
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := S₁))
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y) (s₂ := S₁))
    omega
  have hS₁_edges : (G.induce (S₁ : Set V)).edgeFinset.card + 1 ≤ S₁.card :=
    card_edgeFinset_induce_commonNeighbors_le G hpl hxy Subset.rfl
      (Finset.card_pos.mp (by rw [hS₁card]; omega))
  have hH_edges := card_edgeFinset_induce_union G hdisj
  change (G.induce (H : Set V)).edgeFinset.card = _ at hH_edges
  have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
  refine delete_subset_step G (H := H) (m := 20) ⟨x, hxH⟩ (by omega) ?_ hIH
  rw [hHcard]; norm_num

private lemma edge_6_6_four_triangles_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 5).Free G) {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = 6) (hdy : G.degree y = 6)
    (hS4 : (G.neighborFinset x ∩ G.neighborFinset y).card = 4)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hS₁card : S₁.card = 4 := hS4
  have hxS : x ∉ S₁ := fun h ↦ notMem_nb G x (Finset.mem_inter.mp h).1
  have hyS : y ∉ S₁ := fun h ↦ notMem_nb G y (Finset.mem_inter.mp h).2
  obtain ⟨e, hex, hey, heS, hNx_eq⟩ := exists_neighbor_outside_common hxy hdx hS₁card
  obtain ⟨f, hfy, hfx, hfS', hNy_eq'⟩ :=
    exists_neighbor_outside_common hxy.symm hdy (by rw [Finset.inter_comm]; exact hS₁card)
  have hfS : f ∉ S₁ := fun h ↦ hfS' (by simpa [S₁, Finset.inter_comm] using h)
  have hNy_eq : G.neighborFinset y = insert f (insert x S₁) := by
    simpa [S₁, Finset.inter_comm] using hNy_eq'
  have hney : ¬ G.Adj y e := fun h ↦ heS (by simp [hex, h])
  have hnfx : ¬ G.Adj x f := fun h ↦ hfS' (by simp [h, hfy])
  have hef_ne : e ≠ f := fun h ↦ hnfx (h ▸ hex)
  let H₀ : Finset V := {x, y, e, f}
  let H : Finset V := H₀ ∪ S₁
  have hdisj : Disjoint H₀ S₁ := by
    simp only [H₀, Finset.disjoint_insert_left, Finset.disjoint_singleton_left]
    exact ⟨hxS, hyS, heS, hfS⟩
  have hx1 : x ∉ ({y, e, f} : Finset V) := by simp [hxy.ne, hex.ne, hfx.symm]
  have hy1 : y ∉ ({e, f} : Finset V) := by simp [hey.symm, hfy.ne]
  have hH₀card : H₀.card = 4 := by
    rw [Finset.card_insert_of_notMem hx1, Finset.card_insert_of_notMem hy1, Finset.card_pair hef_ne]
  have hHcard : H.card = 8 := by rw [Finset.card_union_of_disjoint hdisj, hH₀card, hS₁card]
  have ⟨hxH, hyH, heH, hfH⟩ : x ∈ H ∧ y ∈ H ∧ e ∈ H ∧ f ∈ H := by simp [H, H₀]
  have hNx_sub : G.neighborFinset x ⊆ H := by
    rw [hNx_eq]; exact Finset.insert_subset heH (Finset.insert_subset hyH Finset.subset_union_right)
  have hNy_sub : G.neighborFinset y ⊆ H := by
    rw [hNy_eq]; exact Finset.insert_subset hfH (Finset.insert_subset hxH Finset.subset_union_right)
  have hH_ins_fx : H ⊆ insert f (insert x (G.neighborFinset x)) :=
    Finset.union_subset (fun z hz ↦ by
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hNx_eq]; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      (Finset.inter_subset_left.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  have hH_ins_ey : H ⊆ insert e (insert y (G.neighborFinset y)) :=
    Finset.union_subset (fun z hz ↦ by
      simp only [H₀, Finset.mem_insert, Finset.mem_singleton] at hz
      rw [hNy_eq]; rcases hz with rfl | rfl | rfl | rfl <;> simp)
      (Finset.inter_subset_right.trans
        ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _)))
  have hout_e_le := outerEdgeCount_le_one_of_adj_deg_six hfree hex hdx hxH hNx_sub
  have hout_f_le := outerEdgeCount_le_one_of_adj_deg_six hfree hfy hdy hyH hNy_sub
  have hout_ef : G.Adj e f → outerEdgeCount G H e = 0 ∧ outerEdgeCount G H f = 0 := fun hef ↦
    ⟨outerEdgeCount_eq_zero_of_deg_six_insert hfree hex hef hdx hfx hxH hfH hHcard hH_ins_fx,
     outerEdgeCount_eq_zero_of_deg_six_insert hfree hfy hef.symm hdy hey hyH heH hHcard hH_ins_ey⟩
  have hout_s_le : ∀ s ∈ S₁, outerEdgeCount G H s ≤ 1 := fun s hs ↦
    outerEdgeCount_le_one_of_adj_deg_six hfree
      ((G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1) hdx hxH hNx_sub
  have hout_s_zero : ∀ s ∈ S₁, G.Adj e s ∨ G.Adj f s → outerEdgeCount G H s = 0 := by
    rintro s hs (hes | hfs)
    · exact outerEdgeCount_eq_zero_of_deg_six_insert hfree ((G.mem_neighborFinset y s).mp
        (Finset.mem_inter.mp hs).2) hes.symm hdy hey hyH heH hHcard hH_ins_ey
    · exact outerEdgeCount_eq_zero_of_deg_six_insert hfree ((G.mem_neighborFinset x s).mp
        (Finset.mem_inter.mp hs).1) hfs.symm hdx hfx hxH hfH hHcard hH_ins_fx
  have hH₀_edges : (G.induce (H₀ : Set V)).edgeFinset.card ≤ 3 + if G.Adj e f then 1 else 0 :=
    card_edgeFinset_induce_four_le G hnfx hney
  let Ae : Finset V := G.neighborFinset e ∩ S₁
  let Af : Finset V := G.neighborFinset f ∩ S₁
  have hAe_le : Ae.card ≤ 2 := card_neighborFinset_inter_common_le_two hpl hxy hex hey Subset.rfl
  have hAf_le : Af.card ≤ 2 :=
    card_neighborFinset_inter_common_le_two hpl hxy.symm hfy hfx (by rw [Finset.inter_comm])
  have hcut : cutEdgeCount G H₀ S₁ ≤ 8 + Ae.card + Af.card := by
    rw [cutEdgeCount_def, Finset.sum_insert hx1, Finset.sum_insert hy1, Finset.sum_pair hef_ne]
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := S₁))
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y) (s₂ := S₁))
    dsimp only [Ae, Af]; omega
  have hS₁_edges : (G.induce (S₁ : Set V)).edgeFinset.card + 1 ≤ S₁.card :=
    card_edgeFinset_induce_commonNeighbors_le G hpl hxy Subset.rfl
      (Finset.card_pos.mp (by rw [hS₁card]; omega))
  have hsum_out : ∑ v ∈ H, outerEdgeCount G H v ≤
      outerEdgeCount G H e + outerEdgeCount G H f + (4 - (Ae ∪ Af).card) := by
    rw [Finset.sum_union hdisj, Finset.sum_insert hx1, Finset.sum_insert hy1,
      Finset.sum_pair hef_ne, outerEdgeCount_eq_zero_of_subset hNx_sub,
      outerEdgeCount_eq_zero_of_subset hNy_sub]
    have hU_sub : Ae ∪ Af ⊆ S₁ := Finset.union_subset inter_subset_right inter_subset_right
    have hzero : ∑ s ∈ Ae ∪ Af, outerEdgeCount G H s = 0 := Finset.sum_eq_zero fun s hs ↦
      hout_s_zero s (hU_sub hs) (by rcases Finset.mem_union.mp hs with h | h <;>
        [left; right] <;> exact (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1)
    have hsum_S₁ : ∑ s ∈ S₁, outerEdgeCount G H s ≤ 4 - (Ae ∪ Af).card := by
      have hs1 := Finset.sum_le_sum fun s (hs : s ∈ S₁ \ (Ae ∪ Af)) ↦
        hout_s_le s (Finset.sdiff_subset hs)
      rw [← Finset.sum_sdiff hU_sub, hzero, add_zero]
      simp only [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_sdiff_of_subset hU_sub, hS₁card] at hs1; exact hs1
    omega
  have hU_inter := Finset.card_union_add_card_inter Ae Af
  have hI_le : (Ae ∩ Af).card ≤ Ae.card := Finset.card_le_card Finset.inter_subset_left
  have hU_le : (Ae ∪ Af).card ≤ 4 :=
    (Finset.card_le_card (Finset.union_subset inter_subset_right inter_subset_right)).trans
      hS₁card.le
  have hef_bound :
      (if G.Adj e f then 1 else 0) + outerEdgeCount G H e + outerEdgeCount G H f ≤ 2 := by
    by_cases hef : G.Adj e f
    · obtain ⟨he0, hf0⟩ := hout_ef hef; simp only [hef, ↓reduceIte, he0, hf0]; omega
    · simp only [hef, ↓reduceIte]; omega
  have hH_edges := card_edgeFinset_induce_union G hdisj
  change (G.induce (H : Set V)).edgeFinset.card = _ at hH_edges
  have hpart := card_edgeFinset_eq_induce_add_sum_outer G H
  refine delete_subset_step G (H := H) (m := 22) ⟨x, hxH⟩ (by omega) ?_ hIH
  rw [hHcard]; norm_num

private lemma edge_6_6_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 2 5).Free G) {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = 6) (hdy : G.degree y = 6)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  classical
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hge4 : 4 ≤ S₁.card := by
    have h : G.degree x + G.degree y ≤ 2 + 5 + 1 + S₁.card :=
      card_commonNeighbors_ge_of_doubleStar_free hfree hxy (by omega) (by omega)
    omega
  have hle5 : S₁.card ≤ 5 := by
    have hyS : y ∉ S₁ := fun h ↦ notMem_nb G y (Finset.mem_inter.mp h).2
    have hle : (insert y S₁).card ≤ (G.neighborFinset x).card := Finset.card_le_card
      (Finset.insert_subset ((G.mem_neighborFinset x y).mpr hxy)
        (Finset.inter_subset_left : S₁ ⊆ G.neighborFinset x))
    rw [Finset.card_insert_of_notMem hyS, G.card_neighborFinset_eq_degree, hdx] at hle; omega
  by_cases h5 : S₁.card = 5
  · exact edge_6_6_five_triangles_step G hpl hfree hxy hdx hdy h5 hIH
  · have h4 : S₁.card = 4 := by omega
    exact edge_6_6_four_triangles_step G hpl hfree hxy hdx hdy h4 hIH

private lemma theorem_2_5_upper_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTopologicallyPlanar → (doubleStar 2 5).Free G →
      (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard hpl hfree
    classical
    have hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
        ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
          20 / 7 * (Fintype.card ↥(S : Set V) : ℝ) := fun S hlt ↦
      ih (Fintype.card ↥(S : Set V)) (hcard ▸ hlt) (G.induce (S : Set V)) rfl
        (hpl.induce (S : Set V)) (free_induce hfree (S : Set V))
    rw [← hcard]
    by_cases hcase8 : ∃ v : V, 8 ≤ G.degree v
    · obtain ⟨v, hv⟩ := hcase8; exact deg8_step G hfree hv hIH
    · push Not at hcase8
      by_cases hcase7 : ∃ v : V, G.degree v = 7
      · obtain ⟨v, hv⟩ := hcase7; exact deg7_step G hpl hfree hv hIH
      · push Not at hcase7
        by_cases hcase66 : ∃ x y : V, G.Adj x y ∧ G.degree x = 6 ∧ G.degree y = 6
        · obtain ⟨x, y, hxy, hdx, hdy⟩ := hcase66; exact edge_6_6_step G hpl hfree hxy hdx hdy hIH
        · push Not at hcase66
          have hdeg11 : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ 11 := fun u v huv ↦ by
            have := hcase8 u; have := hcase7 u; have := hcase8 v; have := hcase7 v
            have := hcase66 u v huv; omega
          have hcs : (4 : ℝ) * (G.edgeFinset.card : ℝ) ≤ 11 * (Fintype.card V : ℝ) := by
            exact_mod_cast cauchy_schwarz_edge_bound G hdeg11
          linarith [show (0 : ℝ) ≤ Fintype.card V from Nat.cast_nonneg _]

/-- Every `(doubleStar 2 5)`-free topologically planar finite simple graph `G` satisfies
`(G.edgeFinset.card : ℝ) ≤ (20 / 7) * (Fintype.card V : ℝ)`. -/
theorem theorem_2_5_upper_graph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 5).Free G) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) :=
  theorem_2_5_upper_aux (Fintype.card V) G rfl hpl hfree

/-- Section 5, Claim 1 (`arXiv:2110.10515`): if a `(doubleStar 2 5)`-free topologically planar
graph `G` contains a vertex `v` of degree at least `8`, then
`(G.edgeFinset.card : ℝ) ≤ (20 / 7) * (Fintype.card V : ℝ)`. -/
theorem claim_deg8_s25 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 5).Free G)
    {v : V} (hv : 8 ≤ G.degree v) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) :=
  deg8_step G hfree hv fun _ _ ↦ theorem_2_5_upper_graph _ (hpl.induce _) (free_induce hfree _)

/-- Section 5, Claim `\ref{deg7_S_2,5}` (`arXiv:2110.10515`): if a `(doubleStar 2 5)`-free
topologically planar graph `G` contains a vertex `v` of degree `7`, then
`(G.edgeFinset.card : ℝ) ≤ (20 / 7) * (Fintype.card V : ℝ)`. -/
theorem claim_deg7_s25 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 5).Free G)
    {v : V} (hv : G.degree v = 7) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) :=
  deg7_step G hpl hfree hv fun _ _ ↦ theorem_2_5_upper_graph _ (hpl.induce _) (free_induce hfree _)

/-- Section 5, Claim 3 (`arXiv:2110.10515`): if a `(doubleStar 2 5)`-free topologically planar
graph `G` contains a `6`–`6` edge `x ~ y`, then
`(G.edgeFinset.card : ℝ) ≤ (20 / 7) * (Fintype.card V : ℝ)`. -/
theorem claim_6_6_s25 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 2 5).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : G.degree x = 6) (hdy : G.degree y = 6) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) :=
  edge_6_6_step G hpl hfree hxy hdx hdy fun _ _ ↦
    theorem_2_5_upper_graph _ (hpl.induce _) (free_induce hfree _)

/-- **Theorem 1(iv) of `arXiv:2110.10515`**: for every `n ≥ 1`, the planar Turán number of
`doubleStar 2 5` satisfies `(planarExtremalNumber n (doubleStar 2 5) : ℝ) ≤ (20 / 7) * (n : ℝ)`. -/
theorem theorem_doublestarsmain_iv {n : ℕ} (hn : 1 ≤ n) :
    (planarExtremalNumber n (doubleStar 2 5) : ℝ) ≤ 20 / 7 * (n : ℝ) := by
  refine planarExtremalNumber_doubleStar_le_real fun G _ hpl hfree ↦ ?_
  by_cases hn2 : n ≤ 2
  · have hle : G.edgeFinset.card ≤ n - 1 := by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_of_card_le_two G (by simpa)
    have h1 : (G.edgeFinset.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_sub hn, Nat.cast_one] at h1
    linarith [show (1 : ℝ) ≤ n from by exact_mod_cast hn]
  · simpa only [Fintype.card_fin] using theorem_2_5_upper_graph G hpl hfree

end UpperBound

end Papers.arxiv_2110_10515

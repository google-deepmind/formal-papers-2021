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
import Mathlib.Tactic.Ring

/-!
# Planar Turán Number of $S_{3,4}$ (`arXiv:2110.10515`, Section 7)

Formalizes Section 7 and Theorem 1(vi) of Debarun Ghosh, Ervin Győri, Addisu Paulos, and
Chuanqi Xiao, *Planar Turán Number of Double Stars* (`arXiv:2110.10515v3`) on canonical
`SimpleGraph`, `SimpleGraph.doubleStar`, `SimpleGraph.IsTopologicallyPlanar`, and
`SimpleGraph.planarExtremalNumber` carriers, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.10515».claim_S34_8`: Claim `\ref{S3,4_8}`, showing that in any
  `(doubleStar 3 4)`-free graph, no vertex of degree at least `8` is adjacent to a vertex of
  degree at least `4`.
* `Papers.«arxiv-2110.10515».claim_S34_7_7`, `Papers.«arxiv-2110.10515».claim_S34_6_7`,
  `Papers.«arxiv-2110.10515».claim_S34_5_7`, `Papers.«arxiv-2110.10515».claim_S34_6_6`:
  unconditional Section 7 reduction claims for `7`–`7`, `6`–`7`, `5`–`7`, and `6`–`6` edges.
* `Papers.«arxiv-2110.10515».theorem_3_4_upper_graph`: inductive upper bound
  `e(G) ≤ (20 / 7) * n` for every `n`-vertex `(doubleStar 3 4)`-free topologically planar graph
  `G`.
* `Papers.«arxiv-2110.10515».theorem_doublestarsmain_vi`: Theorem 1(vi), proving
  `planarExtremalNumber n (doubleStar 3 4) ≤ (20 / 7) * n` for all `n ≥ 1`.

## Source correspondence

Corresponds to `main.tex` (`\ref{doublestarsmain}` item `(vi)`,
line 165, and `\section{Planar Tur\'an number of $S_{3,4}$}`, lines 1544–2122).

## Formalization notes

None for the formalized statements. (On line 2121 of `main.tex`, the concluding case assumes
`d(x) + d(y) ≤ 11` after ruling out `7`–`7`, `6`–`7`, `5`–`7`, and `6`–`6` edges, overlooking
edges between vertices of degree at most `3` and degree at least `8`; here that case is handled
explicitly via `claim_S34_8` and the three-part degree partition `(A, B, C)`.)
-/

@[expose] public section

namespace Papers.arxiv_2110_10515

open SimpleGraph Finset

section Helpers

private lemma delete_subset_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H : Finset V} {m : ℕ}
    (hHne : H.Nonempty)
    (hle : G.edgeFinset.card ≤
      (G.induce ((Hᶜ : Finset V) : Set V)).edgeFinset.card + m)
    (hm : (m : ℝ) ≤ 20 / 7 * (H.card : ℝ))
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
        20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  let S : Finset V := (Hᶜ : Finset V)
  have hHpos : 1 ≤ H.card := Finset.card_pos.mpr hHne
  have hHn : H.card ≤ Fintype.card V := Finset.card_le_univ H
  have hcardS : Fintype.card ↥(S : Set V) = Fintype.card V - H.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_compl]
  have hSbound := hIH S (by omega)
  have hleR : (G.edgeFinset.card : ℝ) ≤
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) + (m : ℝ) := by
    exact_mod_cast hle
  have hcastS : (Fintype.card ↥(S : Set V) : ℝ) = (Fintype.card V : ℝ) - (H.card : ℝ) := by
    rw [hcardS, Nat.cast_sub hHn]
  rw [hcastS] at hSbound
  linarith

private lemma delete_union_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {H₀ S₁ : Finset V} {m : ℕ}
    (hdisj : Disjoint H₀ S₁) (hx : (H₀ ∪ S₁).Nonempty)
    (hm : (m : ℝ) ≤ 20 / 7 * ((H₀ ∪ S₁).card : ℝ))
    (hle : (G.induce (H₀ : Set V)).edgeFinset.card + cutEdgeCount G H₀ S₁ +
      (G.induce (S₁ : Set V)).edgeFinset.card +
        ∑ v ∈ H₀ ∪ S₁, outerEdgeCount G (H₀ ∪ S₁) v ≤ m)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
        20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  have hpart := card_edgeFinset_eq_induce_add_sum_outer G (H₀ ∪ S₁)
  have huni := card_edgeFinset_induce_union G hdisj
  exact delete_subset_step G (H := H₀ ∪ S₁) (m := m) hx (by omega) hm hIH

private lemma outerEdgeCount_eq_zero_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {v : V}
    (hsub : G.neighborFinset v ⊆ H) : outerEdgeCount G H v = 0 := by
  rw [outerEdgeCount_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact hsub

private lemma insert_neighborFinset_subset_union {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    insert u (G.neighborFinset u) ⊆ G.neighborFinset u ∪ G.neighborFinset v := by
  intro w hw
  rcases Finset.mem_insert.mp hw with hwu | hwu
  · rw [hwu]; exact Finset.mem_union_right _ ((G.mem_neighborFinset v u).mpr huv.symm)
  · exact Finset.mem_union_left _ hwu

private lemma card_insert_neighborFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (insert u (G.neighborFinset u)).card = G.degree u + 1 := by
  have hu_not : u ∉ G.neighborFinset u := fun h ↦
    G.loopless.irrefl u ((G.mem_neighborFinset u u).mp h)
  rw [Finset.card_insert_of_notMem hu_not, G.card_neighborFinset_eq_degree]

private lemma neighborFinset_subset_of_common_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = (G.neighborFinset x ∩ G.neighborFinset y).card + 1)
    (hyH : y ∈ H) (hS₁H : G.neighborFinset x ∩ G.neighborFinset y ⊆ H) :
    G.neighborFinset x ⊆ H := by
  let S₁ := G.neighborFinset x ∩ G.neighborFinset y
  have hyS : y ∉ S₁ := fun h ↦
    G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (Finset.mem_inter.mp h).2)
  have hsub : insert y S₁ ⊆ G.neighborFinset x :=
    Finset.insert_subset ((G.mem_neighborFinset x y).mpr hxy) Finset.inter_subset_left
  have hcard : (G.neighborFinset x).card ≤ (insert y S₁).card := by
    rw [G.card_neighborFinset_eq_degree, hdx, Finset.card_insert_of_notMem hyS]
  rw [← Finset.eq_of_subset_of_card_le hsub hcard]
  exact Finset.insert_subset hyH hS₁H

private lemma two_le_inner_of_common {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {x y s : V} (hxy : x ≠ y)
    (hsx : G.Adj x s) (hsy : G.Adj y s) (hxH : x ∈ H) (hyH : y ∈ H) :
    2 ≤ innerEdgeCount G H s := by
  rw [innerEdgeCount_def]
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset s ∩ H := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with hwx | hwy
    · rw [hwx]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s x).mpr hsx.symm, hxH⟩
    · rw [Finset.mem_singleton.mp hwy]
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y).mpr hsy.symm, hyH⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_pair hxy] at hle

private lemma three_le_inner_of_common {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset V} {x y u s : V} (hxy : x ≠ y)
    (hux : u ≠ x) (huy : u ≠ y) (hsx : G.Adj x s) (hsy : G.Adj y s) (hus : G.Adj u s)
    (hxH : x ∈ H) (hyH : y ∈ H) (huH : u ∈ H) :
    3 ≤ innerEdgeCount G H s := by
  rw [innerEdgeCount_def]
  have hsub : ({u, x, y} : Finset V) ⊆ G.neighborFinset s ∩ H := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with hwu | hw'
    · rw [hwu]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s u).mpr hus.symm, huH⟩
    · rcases Finset.mem_insert.mp hw' with hwx | hwy
      · rw [hwx]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s x).mpr hsx.symm, hxH⟩
      · rw [Finset.mem_singleton.mp hwy]
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s y).mpr hsy.symm, hyH⟩
  have hu_not : u ∉ ({x, y} : Finset V) := by simp [hux, huy]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hu_not, Finset.card_pair hxy] at hle
  exact hle

private lemma card_inter_add_one_le_inner {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H S₁ : Finset V} {u v : V}
    (huv : G.Adj u v) (huH : u ∈ H) (huS : u ∉ S₁) (hS₁H : S₁ ⊆ H) :
    (G.neighborFinset v ∩ S₁).card + 1 ≤ innerEdgeCount G H v := by
  rw [innerEdgeCount_def]
  let A := G.neighborFinset v ∩ S₁
  have huA : u ∉ A := fun h ↦ huS (Finset.inter_subset_right h)
  have hsub : insert u A ⊆ G.neighborFinset v ∩ H := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with hwu | hwA
    · rw [hwu]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huH⟩
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwA).1,
        hS₁H (Finset.mem_inter.mp hwA).2⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem huA] at hle

private lemma card_inter_add_two_le_inner {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H S₁ : Finset V} {u z v : V}
    (huv : G.Adj u v) (hvz : G.Adj v z) (huz : u ≠ z) (huH : u ∈ H) (hzH : z ∈ H)
    (huS : u ∉ S₁) (hzS : z ∉ S₁) (hS₁H : S₁ ⊆ H) :
    (G.neighborFinset v ∩ S₁).card + 2 ≤ innerEdgeCount G H v := by
  rw [innerEdgeCount_def]
  let A := G.neighborFinset v ∩ S₁
  have hzA : z ∉ A := fun h ↦ hzS (Finset.inter_subset_right h)
  have huA : u ∉ insert z A := fun h ↦ by
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact huz h1
    · exact huS (Finset.inter_subset_right h2)
  have hsub : insert u (insert z A) ⊆ G.neighborFinset v ∩ H := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with hwu | hw'
    · rw [hwu]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v u).mpr huv.symm, huH⟩
    · rcases Finset.mem_insert.mp hw' with hwz | hwA
      · rw [hwz]; exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v z).mpr hvz, hzH⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwA).1,
          hS₁H (Finset.mem_inter.mp hwA).2⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem huA, Finset.card_insert_of_notMem hzA] at hle

private lemma notMem_inter_neighbor_left {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    x ∉ G.neighborFinset x ∩ G.neighborFinset y := fun h ↦
  G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_inter.mp h).1)

private lemma notMem_inter_neighbor_right {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    y ∉ G.neighborFinset x ∩ G.neighborFinset y := fun h ↦
  G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (Finset.mem_inter.mp h).2)

private lemma card_commonNeighbors_le_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : G.Adj x y) :
    (G.neighborFinset x ∩ G.neighborFinset y).card + 1 ≤ G.degree x := by
  have hsub : insert y (G.neighborFinset x ∩ G.neighborFinset y) ⊆ G.neighborFinset x :=
    Finset.insert_subset ((G.mem_neighborFinset x y).mpr hxy) Finset.inter_subset_left
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_insert_of_notMem (notMem_inter_neighbor_right G x y),
    G.card_neighborFinset_eq_degree] at hle

private lemma card_hub_add_outer_le_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 4).Free G)
    {H : Finset V} {u v : V} (huv : G.Adj u v) (hdu : 5 ≤ G.degree u)
    (huH : u ∈ H) (hNuH : G.neighborFinset u ⊆ H)
    (h4 : 4 ≤ innerEdgeCount G H v + outerEdgeCount G H v) :
    G.degree u + 1 + outerEdgeCount G H v ≤ 8 := by
  have hle := outerEdgeCount_le_of_inner_and_subset (doubleStar_free_comm.mp hfree) huv
    (by omega : 4 + 1 ≤ G.degree u) (Finset.insert_subset huH hNuH)
    (insert_neighborFinset_subset_union huv) h4
  have hcard := card_insert_neighborFinset G u
  change (insert u (G.neighborFinset u)).card + outerEdgeCount G H v ≤ 4 + 3 + 1 at hle
  omega

private lemma outerEdgeCount_le_one_of_mem_common {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 4).Free G)
    {H : Finset V} {x y s : V} (hxy : x ≠ y) (hdx : 6 ≤ G.degree x)
    (hxH : x ∈ H) (hyH : y ∈ H) (hNxH : G.neighborFinset x ⊆ H)
    (hs : s ∈ G.neighborFinset x ∩ G.neighborFinset y) :
    outerEdgeCount G H s ≤ 1 := by
  have hsx : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1
  have hsy : G.Adj y s := (G.mem_neighborFinset y s).mp (Finset.mem_inter.mp hs).2
  have hin := two_le_inner_of_common hxy hsx hsy hxH hyH
  by_contra hgt
  have h := card_hub_add_outer_le_eight hfree hsx (by omega) hxH hNxH (by omega)
  omega

private lemma outerEdgeCount_eq_zero_of_mem_common_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 4).Free G)
    {H : Finset V} {x y u s : V} (hxy : x ≠ y) (hdx : G.degree x = 7)
    (hxH : x ∈ H) (hyH : y ∈ H) (hNxH : G.neighborFinset x ⊆ H)
    (hs : s ∈ G.neighborFinset x ∩ G.neighborFinset y)
    (huH : u ∈ H) (hux : u ≠ x) (huy : u ≠ y) (hus : G.Adj u s) :
    outerEdgeCount G H s = 0 := by
  have hsx : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1
  have hsy : G.Adj y s := (G.mem_neighborFinset y s).mp (Finset.mem_inter.mp hs).2
  have hin := three_le_inner_of_common hxy hux huy hsx hsy hus hxH hyH huH
  by_contra hgt
  have h := card_hub_add_outer_le_eight hfree hsx (by omega) hxH hNxH (by omega)
  omega

private lemma outerEdgeCount_add_inner_le_three_of_hub_seven {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 4).Free G)
    {H : Finset V} {u v : V} (huv : G.Adj u v) (hdu : G.degree u = 7)
    (huH : u ∈ H) (hNuH : G.neighborFinset u ⊆ H) (hout : 1 ≤ outerEdgeCount G H v) :
    innerEdgeCount G H v + outerEdgeCount G H v ≤ 3 := by
  by_contra hgt
  have h := card_hub_add_outer_le_eight hfree huv (by omega) huH hNuH (by omega)
  omega

private lemma card_hub_six_insert_add_outer_le_eight {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : (doubleStar 3 4).Free G)
    {H : Finset V} {u v z : V} (huv : G.Adj u v) (hvz : G.Adj v z) (hdu : G.degree u = 6)
    (hzu : z ≠ u) (hzNu : z ∉ G.neighborFinset u) (huH : u ∈ H) (hzH : z ∈ H)
    (hNuH : G.neighborFinset u ⊆ H)
    (h4 : 4 ≤ innerEdgeCount G H v + outerEdgeCount G H v) :
    8 + outerEdgeCount G H v ≤ 8 := by
  let S : Finset V := insert z (insert u (G.neighborFinset u))
  have hSsub : S ⊆ H := Finset.insert_subset hzH (Finset.insert_subset huH hNuH)
  have hSunion : S ⊆ G.neighborFinset u ∪ G.neighborFinset v := fun w hw ↦ by
    rcases Finset.mem_insert.mp hw with hwz | hw'
    · rw [hwz]; exact Finset.mem_union_right _ ((G.mem_neighborFinset v z).mpr hvz)
    · exact insert_neighborFinset_subset_union huv hw'
  have hz_nins : z ∉ insert u (G.neighborFinset u) := by simp [hzu, hzNu]
  have hScard : S.card = 8 := by
    rw [Finset.card_insert_of_notMem hz_nins, card_insert_neighborFinset G u, hdu]
  have hle := outerEdgeCount_le_of_inner_and_subset (doubleStar_free_comm.mp hfree) huv
    (by omega : 4 + 1 ≤ G.degree u) hSsub hSunion h4
  change S.card + outerEdgeCount G H v ≤ 4 + 3 + 1 at hle
  omega

private lemma exists_one_neighbor_outside_common {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) {d : ℕ}
    (hdu : G.degree u = d) (hS : (G.neighborFinset u ∩ G.neighborFinset v).card + 2 = d) :
    ∃ w : V, G.Adj u w ∧ w ≠ v ∧ w ∉ G.neighborFinset u ∩ G.neighborFinset v ∧
      G.neighborFinset u = insert w (insert v (G.neighborFinset u ∩ G.neighborFinset v)) := by
  let S := G.neighborFinset u ∩ G.neighborFinset v
  change S.card + 2 = d at hS
  have hvS : v ∉ S := fun h ↦
    G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp h).2)
  have hsub : insert v S ⊆ G.neighborFinset u :=
    Finset.insert_subset ((G.mem_neighborFinset u v).mpr huv) Finset.inter_subset_left
  have hne : (G.neighborFinset u \ insert v S).Nonempty := by
    rw [← Finset.card_pos]
    have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (insert v S)
    rw [Finset.inter_eq_right.mpr hsub, Finset.card_insert_of_notMem hvS,
      G.card_neighborFinset_eq_degree, hdu] at hsp
    omega
  obtain ⟨w, hw⟩ := hne
  rcases Finset.mem_sdiff.mp hw with ⟨hwu, hw_nins⟩
  have heq : G.neighborFinset u = insert w (insert v S) := by
    refine (Finset.eq_of_subset_of_card_le (Finset.insert_subset hwu hsub) ?_).symm
    rw [Finset.card_insert_of_notMem hw_nins, Finset.card_insert_of_notMem hvS,
      G.card_neighborFinset_eq_degree, hdu]
    omega
  exact ⟨w, (G.mem_neighborFinset u w).mp hwu, fun h ↦ hw_nins (h ▸ Finset.mem_insert_self _ _),
    fun h ↦ hw_nins (Finset.mem_insert_of_mem h), heq⟩

private lemma exists_two_neighbors_outside_common {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    (hdu : G.degree u = 7) (hS : (G.neighborFinset u ∩ G.neighborFinset v).card = 4) :
    ∃ e f : V, e ≠ f ∧ G.Adj u e ∧ G.Adj u f ∧ e ≠ v ∧ f ≠ v ∧
      e ∉ G.neighborFinset u ∩ G.neighborFinset v ∧
      f ∉ G.neighborFinset u ∩ G.neighborFinset v ∧
      G.neighborFinset u =
        insert e (insert f (insert v (G.neighborFinset u ∩ G.neighborFinset v))) := by
  let S := G.neighborFinset u ∩ G.neighborFinset v
  have hvS : v ∉ S := fun h ↦
    G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (Finset.mem_inter.mp h).2)
  have hsub : insert v S ⊆ G.neighborFinset u :=
    Finset.insert_subset ((G.mem_neighborFinset u v).mpr huv) Finset.inter_subset_left
  have hcardR : (G.neighborFinset u \ insert v S).card = 2 := by
    have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (insert v S)
    rw [Finset.inter_eq_right.mpr hsub, Finset.card_insert_of_notMem hvS,
      G.card_neighborFinset_eq_degree, hdu, hS] at hsp
    omega
  obtain ⟨e, f, hef, hReq⟩ := Finset.card_eq_two.mp hcardR
  have heR : e ∈ G.neighborFinset u \ insert v S := hReq ▸ Finset.mem_insert_self e {f}
  have hfR : f ∈ G.neighborFinset u \ insert v S :=
    hReq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self f)
  rcases Finset.mem_sdiff.mp heR with ⟨heu, he_nins⟩
  rcases Finset.mem_sdiff.mp hfR with ⟨hfu, hf_nins⟩
  have heq : G.neighborFinset u = insert e (insert f (insert v S)) := by
    have hun := Finset.sdiff_union_of_subset hsub
    rw [hReq] at hun
    simpa only [Finset.insert_eq, Finset.union_assoc] using hun.symm
  exact ⟨e, f, hef, (G.mem_neighborFinset u e).mp heu, (G.mem_neighborFinset u f).mp hfu,
    fun h ↦ he_nins (h ▸ Finset.mem_insert_self _ _),
    fun h ↦ hf_nins (h ▸ Finset.mem_insert_self _ _),
    fun h ↦ he_nins (Finset.mem_insert_of_mem h),
    fun h ↦ hf_nins (Finset.mem_insert_of_mem h), heq⟩

private lemma card_edgeFinset_induce_four_le_of_missing {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y e f : V}
    (hnfx : ¬ G.Adj x f) (hxe_or_ye : ¬ G.Adj x e ∨ ¬ G.Adj y e) :
    (G.induce (({x, y, e, f} : Finset V) : Set V)).edgeFinset.card ≤
      3 + if G.Adj e f then 1 else 0 := by
  let H₀ : Finset V := {x, y, e, f}
  have hx₀ : x ∈ H₀ := by simp [H₀]
  have hy₀ : y ∈ H₀ := by simp [H₀]
  have he₀ : e ∈ H₀ := by simp [H₀]
  have hf₀ : f ∈ H₀ := by simp [H₀]
  let vx : ↥(H₀ : Set V) := ⟨x, hx₀⟩
  let vy : ↥(H₀ : Set V) := ⟨y, hy₀⟩
  let ve : ↥(H₀ : Set V) := ⟨e, he₀⟩
  let vf : ↥(H₀ : Set V) := ⟨f, hf₀⟩
  let mxe : Sym2 ↥(H₀ : Set V) := if G.Adj x e then s(vx, ve) else s(vy, ve)
  let S3 : Finset (Sym2 ↥(H₀ : Set V)) := {s(vx, vy), mxe, s(vy, vf)}
  let S4 : Finset (Sym2 ↥(H₀ : Set V)) :=
    if G.Adj e f then insert s(ve, vf) S3 else S3
  have hmem_S3_S4 : ∀ z ∈ S3, z ∈ S4 := fun z hz ↦ by
    by_cases hef : G.Adj e f <;> simp [S4, hef, hz]
  have hxy_S4 : s(vx, vy) ∈ S4 := hmem_S3_S4 _ (by simp [S3])
  have hyf_S4 : s(vy, vf) ∈ S4 := hmem_S3_S4 _ (by simp [S3])
  have hmxe_S4 : mxe ∈ S4 := hmem_S3_S4 _ (by simp [S3])
  have hsub : (G.induce (H₀ : Set V)).edgeFinset ⊆ S4 := by
    intro ed hed
    induction ed using Sym2.ind with | _ a b =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.induce_adj] at hed
    have ha : a.1 = x ∨ a.1 = y ∨ a.1 = e ∨ a.1 = f := by simpa [H₀] using a.2
    have hb : b.1 = x ∨ b.1 = y ∨ b.1 = e ∨ b.1 = f := by simpa [H₀] using b.2
    rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb
    · exact (G.loopless.irrefl _ (ha ▸ hb ▸ hed)).elim
    · rw [show a = vx from Subtype.ext ha, show b = vy from Subtype.ext hb]; exact hxy_S4
    · have hxe : G.Adj x e := ha ▸ hb ▸ hed
      rw [show a = vx from Subtype.ext ha, show b = ve from Subtype.ext hb]
      simpa only [mxe, hxe, ↓reduceIte] using hmxe_S4
    · exact (hnfx (ha ▸ hb ▸ hed)).elim
    · rw [show a = vy from Subtype.ext ha, show b = vx from Subtype.ext hb,
        Sym2.eq_swap]; exact hxy_S4
    · exact (G.loopless.irrefl _ (ha ▸ hb ▸ hed)).elim
    · have hye : G.Adj y e := ha ▸ hb ▸ hed
      have hnxe : ¬ G.Adj x e := hxe_or_ye.resolve_right (fun h ↦ h hye)
      rw [show a = vy from Subtype.ext ha, show b = ve from Subtype.ext hb]
      simpa only [mxe, hnxe, ↓reduceIte] using hmxe_S4
    · rw [show a = vy from Subtype.ext ha, show b = vf from Subtype.ext hb]; exact hyf_S4
    · have hxe : G.Adj x e := (ha ▸ hb ▸ hed).symm
      rw [show a = ve from Subtype.ext ha, show b = vx from Subtype.ext hb, Sym2.eq_swap]
      simpa only [mxe, hxe, ↓reduceIte] using hmxe_S4
    · have hye : G.Adj y e := (ha ▸ hb ▸ hed).symm
      have hnxe : ¬ G.Adj x e := hxe_or_ye.resolve_right (fun h ↦ h hye)
      rw [show a = ve from Subtype.ext ha, show b = vy from Subtype.ext hb, Sym2.eq_swap]
      simpa only [mxe, hnxe, ↓reduceIte] using hmxe_S4
    · exact (G.loopless.irrefl _ (ha ▸ hb ▸ hed)).elim
    · by_cases hef : G.Adj e f
      · rw [show a = ve from Subtype.ext ha, show b = vf from Subtype.ext hb]; simp [S4, hef]
      · exact (hef (ha ▸ hb ▸ hed)).elim
    · exact (hnfx (ha ▸ hb ▸ hed).symm).elim
    · rw [show a = vf from Subtype.ext ha, show b = vy from Subtype.ext hb,
        Sym2.eq_swap]; exact hyf_S4
    · by_cases hef : G.Adj e f
      · rw [show a = vf from Subtype.ext ha, show b = ve from Subtype.ext hb,
          Sym2.eq_swap]; simp [S4, hef]
      · exact (hef (ha ▸ hb ▸ hed).symm).elim
    · exact (G.loopless.irrefl _ (ha ▸ hb ▸ hed)).elim
  have hS4 : S4.card ≤ 3 + if G.Adj e f then 1 else 0 := by
    by_cases hef : G.Adj e f <;> simp only [S4, hef, ↓reduceIte]
    · have hS3 : S3.card ≤ 3 := Finset.card_le_three
      have hins := Finset.card_insert_le s(ve, vf) S3
      omega
    · exact Finset.card_le_three
  exact (Finset.card_le_card hsub).trans hS4

end Helpers

section UpperBound

/-- Section 7, Claim `\ref{S3,4_8}` (`arXiv:2110.10515`): in any `(doubleStar 3 4)`-free finite
simple graph `G`, no vertex of degree at least `8` is adjacent to a vertex of degree at least `4`.
-/
theorem claim_S34_8 {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (doubleStar 3 4).Free G) {x y : V} (hxy : G.Adj x y) (hx : 8 ≤ G.degree x) :
    G.degree y ≤ 3 := by
  classical
  by_contra hgt
  have hunion := card_union_neighborFinset_le_of_doubleStar_free (doubleStar_free_comm.mp hfree)
    hxy (by omega : 4 + 1 ≤ G.degree x) (by omega : 3 + 1 ≤ G.degree y)
  have hsub := insert_neighborFinset_subset_union hxy
  have hcard := card_insert_neighborFinset G x
  have hle := Finset.card_le_card hsub
  omega

private lemma edge_7_7_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 4).Free G) {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = 7) (hdy : G.degree y = 7)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
        20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  classical
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hxS : x ∉ S₁ := notMem_inter_neighbor_left G x y
  have hyS : y ∉ S₁ := notMem_inter_neighbor_right G x y
  have hS₁card : S₁.card = 6 := by
    have hge := card_commonNeighbors_ge_of_doubleStar_free hfree hxy (by omega) (by omega)
    have hle := card_commonNeighbors_le_sub_one G hxy
    change G.degree x + G.degree y ≤ 3 + 4 + 1 + S₁.card at hge
    change S₁.card + 1 ≤ G.degree x at hle
    omega
  let H₀ : Finset V := {x, y}
  let H : Finset V := H₀ ∪ S₁
  have hdisj : Disjoint H₀ S₁ := by
    rw [Finset.disjoint_left]; intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hxS
    · exact (Finset.mem_singleton.mp hz') ▸ hyS
  have hHcard : H.card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxy.ne, hS₁card]
  have hxH : x ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hyH : y ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hNx_sub : G.neighborFinset x ⊆ H :=
    neighborFinset_subset_of_common_card hxy (by dsimp only [S₁] at hS₁card; omega) hyH
      Finset.subset_union_right
  have hNy_sub : G.neighborFinset y ⊆ H := by
    refine neighborFinset_subset_of_common_card hxy.symm ?_ hxH ?_
    · dsimp only [S₁] at hS₁card; rw [Finset.inter_comm]; omega
    · rw [Finset.inter_comm]; exact Finset.subset_union_right
  have hout_s_le : ∀ s ∈ S₁, outerEdgeCount G H s ≤ 1 := fun s hs ↦
    outerEdgeCount_le_one_of_mem_common hfree hxy.ne (by omega) hxH hyH hNx_sub hs
  have hout_s_iso : ∀ s ∈ S₁ \ (∅ : Finset V), (∃ u ∈ S₁, G.Adj u s) →
      outerEdgeCount G H s = 0 := fun s hs ⟨u, huS, hus⟩ ↦
    outerEdgeCount_eq_zero_of_mem_common_adj hfree hxy.ne hdx hxH hyH hNx_sub
      (Finset.sdiff_subset hs) (Finset.mem_union_right _ huS)
      (fun h ↦ hxS (h ▸ huS)) (fun h ↦ hyS (h ▸ huS)) hus
  have hacyc : (G.induce (S₁ : Set V)).IsAcyclic :=
    isAcyclic_induce_commonNeighbors hpl hxy (S₁ : Set V) fun z hz ↦ by simpa [S₁] using hz
  have hforest := (card_edgeFinset_induce_add_outer_le_of_isAcyclic G hacyc
    (Finset.empty_subset S₁) (outerEdgeCount G H) (by simp)
    (fun s hs ↦ hout_s_le s (Finset.sdiff_subset hs)) hout_s_iso).1
  have hH₀_edges : (G.induce (H₀ : Set V)).edgeFinset.card ≤ 1 := by
    have hcard : Fintype.card ↥(H₀ : Set V) = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_pair hxy.ne]
    exact (card_edgeFinset_le_of_card_le_two (G.induce (H₀ : Set V)) (by omega)).trans (by omega)
  have hcut : cutEdgeCount G H₀ S₁ ≤ 12 := by
    rw [cutEdgeCount_def, Finset.sum_pair hxy.ne]
    have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := S₁))
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y) (s₂ := S₁))
    omega
  have hsum_out : ∑ v ∈ H, outerEdgeCount G H v = ∑ s ∈ S₁, outerEdgeCount G H s := by
    rw [Finset.sum_union hdisj, Finset.sum_pair hxy.ne,
      outerEdgeCount_eq_zero_of_subset hNx_sub, outerEdgeCount_eq_zero_of_subset hNy_sub,
      zero_add, zero_add]
  refine delete_union_step G (m := 19) hdisj ⟨x, hxH⟩
    (by rw [show H₀ ∪ S₁ = H from rfl, hHcard]; norm_num) ?_ hIH
  change (G.induce (H₀ : Set V)).edgeFinset.card + cutEdgeCount G H₀ S₁ +
    (G.induce (S₁ : Set V)).edgeFinset.card + ∑ v ∈ H, outerEdgeCount G H v ≤ 19
  omega

private lemma edge_6_7_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 4).Free G) {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = 6) (hdy : G.degree y = 7)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
        20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  classical
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hxS : x ∉ S₁ := notMem_inter_neighbor_left G x y
  have hyS : y ∉ S₁ := notMem_inter_neighbor_right G x y
  have hS₁card : S₁.card = 5 := by
    have hge := card_commonNeighbors_ge_of_doubleStar_free hfree hxy (by omega) (by omega)
    have hle := card_commonNeighbors_le_sub_one G hxy
    change G.degree x + G.degree y ≤ 3 + 4 + 1 + S₁.card at hge
    change S₁.card + 1 ≤ G.degree x at hle
    omega
  obtain ⟨f, hfy, hfx, hfS', hNy_eq'⟩ :=
    exists_one_neighbor_outside_common hxy.symm hdy
      (by dsimp only [S₁] at hS₁card; rw [Finset.inter_comm]; omega)
  have hfS : f ∉ S₁ := fun h ↦ hfS' (by simpa [S₁, Finset.inter_comm] using h)
  have hNy_eq : G.neighborFinset y = insert f (insert x S₁) := by
    simpa [S₁, Finset.inter_comm] using hNy_eq'
  have hnfx : ¬ G.Adj x f := fun h ↦
    hfS (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x f).mpr h,
      (G.mem_neighborFinset y f).mpr hfy⟩)
  let H₀ : Finset V := {x, y, f}
  let H : Finset V := H₀ ∪ S₁
  have hdisj : Disjoint H₀ S₁ := by
    rw [Finset.disjoint_left]; intro z hz
    have hz' : z = x ∨ z = y ∨ z = f := by simpa [H₀] using hz
    rcases hz' with rfl | rfl | rfl
    exacts [hxS, hyS, hfS]
  have hx1 : x ∉ ({y, f} : Finset V) := by simp [hxy.ne, hfx.symm]
  have hHcard : H.card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hx1,
      Finset.card_pair hfy.ne, hS₁card]
  have hxH : x ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hyH : y ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hfH : f ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hNx_sub : G.neighborFinset x ⊆ H :=
    neighborFinset_subset_of_common_card hxy (by dsimp only [S₁] at hS₁card; omega) hyH
      Finset.subset_union_right
  have hNy_sub : G.neighborFinset y ⊆ H := by
    rw [hNy_eq]
    exact Finset.insert_subset hfH (Finset.insert_subset hxH Finset.subset_union_right)
  let F : Finset V := G.neighborFinset f ∩ S₁
  have hFS : F ⊆ S₁ := Finset.inter_subset_right
  have hF_le : F.card ≤ 2 :=
    card_neighborFinset_inter_common_le_two hpl hxy.symm hfy hfx (by rw [Finset.inter_comm])
  have hkf_out : F.card + outerEdgeCount G H f ≤ 2 := by
    have hin := card_inter_add_one_le_inner hfy hyH hyS Finset.subset_union_right
    change F.card + 1 ≤ innerEdgeCount G H f at hin
    by_cases hout : 1 ≤ outerEdgeCount G H f
    · have h3 := outerEdgeCount_add_inner_le_three_of_hub_seven hfree hfy hdy hyH hNy_sub hout
      omega
    · omega
  have hout_s_le : ∀ s ∈ S₁, outerEdgeCount G H s ≤ 1 := fun s hs ↦
    outerEdgeCount_le_one_of_mem_common hfree hxy.ne.symm (by omega) hyH hxH hNy_sub
      (by simpa [S₁, Finset.inter_comm] using hs)
  have hout_s_zero_of_adj : ∀ s ∈ S₁, ∀ u ∈ H, u ≠ x → u ≠ y → G.Adj u s →
      outerEdgeCount G H s = 0 := fun s hs u huH hux huy hus ↦
    outerEdgeCount_eq_zero_of_mem_common_adj hfree hxy.ne.symm hdy hyH hxH hNy_sub
      (by simpa [S₁, Finset.inter_comm] using hs) huH huy hux hus
  have hF0 : ∀ s ∈ F, outerEdgeCount G H s = 0 := fun s hsF ↦
    hout_s_zero_of_adj s (hFS hsF) f hfH hfx hfy.ne.symm
      ((G.mem_neighborFinset f s).mp (Finset.mem_inter.mp hsF).1)
  have hSiso : ∀ s ∈ S₁ \ F, (∃ u ∈ S₁, G.Adj u s) → outerEdgeCount G H s = 0 :=
    fun s hs ⟨u, huS, hus⟩ ↦
      hout_s_zero_of_adj s (Finset.sdiff_subset hs) u (Finset.mem_union_right _ huS)
        (fun h ↦ hxS (h ▸ huS)) (fun h ↦ hyS (h ▸ huS)) hus
  have hacyc : (G.induce (S₁ : Set V)).IsAcyclic :=
    isAcyclic_induce_commonNeighbors hpl hxy (S₁ : Set V) fun z hz ↦ by simpa [S₁] using hz
  have hforest := card_edgeFinset_induce_add_outer_le_of_isAcyclic G hacyc hFS
    (outerEdgeCount G H) hF0 (fun s hs ↦ hout_s_le s (Finset.sdiff_subset hs)) hSiso
  have hH₀_edges : (G.induce (H₀ : Set V)).edgeFinset.card ≤ 2 := by
    let vx : ↥(H₀ : Set V) := ⟨x, by simp [H₀]⟩
    let vy : ↥(H₀ : Set V) := ⟨y, by simp [H₀]⟩
    let vf : ↥(H₀ : Set V) := ⟨f, by simp [H₀]⟩
    let S2 : Finset (Sym2 ↥(H₀ : Set V)) := {s(vx, vy), s(vy, vf)}
    have hsub : (G.induce (H₀ : Set V)).edgeFinset ⊆ S2 := by
      intro e he
      induction e using Sym2.ind with | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.induce_adj] at he
      have ha : a.1 = x ∨ a.1 = y ∨ a.1 = f := by simpa [H₀] using a.2
      have hb : b.1 = x ∨ b.1 = y ∨ b.1 = f := by simpa [H₀] using b.2
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
      · exact (G.loopless.irrefl _ (ha ▸ hb ▸ he)).elim
      · rw [show a = vx from Subtype.ext ha, show b = vy from Subtype.ext hb]; simp [S2]
      · exact (hnfx (ha ▸ hb ▸ he)).elim
      · rw [show a = vy from Subtype.ext ha, show b = vx from Subtype.ext hb,
          Sym2.eq_swap]; simp [S2]
      · exact (G.loopless.irrefl _ (ha ▸ hb ▸ he)).elim
      · rw [show a = vy from Subtype.ext ha, show b = vf from Subtype.ext hb]; simp [S2]
      · exact (hnfx (ha ▸ hb ▸ he).symm).elim
      · rw [show a = vf from Subtype.ext ha, show b = vy from Subtype.ext hb,
          Sym2.eq_swap]; simp [S2]
      · exact (G.loopless.irrefl _ (ha ▸ hb ▸ he)).elim
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hcut : cutEdgeCount G H₀ S₁ ≤ 10 + F.card := by
    rw [cutEdgeCount_def, Finset.sum_insert hx1, Finset.sum_pair hfy.ne]
    have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := S₁))
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y) (s₂ := S₁))
    dsimp only [F]
    omega
  have hsum_out : ∑ v ∈ H, outerEdgeCount G H v =
      outerEdgeCount G H f + ∑ s ∈ S₁, outerEdgeCount G H s := by
    rw [Finset.sum_union hdisj, Finset.sum_insert hx1, Finset.sum_pair hfy.ne,
      outerEdgeCount_eq_zero_of_subset hNx_sub, outerEdgeCount_eq_zero_of_subset hNy_sub]
    omega
  have hbound : (G.induce (S₁ : Set V)).edgeFinset.card + ∑ s ∈ S₁, outerEdgeCount G H s +
      F.card + outerEdgeCount G H f ≤ 7 := by
    by_cases hFne : F.Nonempty
    · have := hforest.2 (Or.inl hFne); omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      have hFc0 : F.card = 0 := by rw [hFne, Finset.card_empty]
      have := hforest.1; omega
  refine delete_union_step G (m := 19) hdisj ⟨x, hxH⟩
    (by rw [show H₀ ∪ S₁ = H from rfl, hHcard]; norm_num) ?_ hIH
  change (G.induce (H₀ : Set V)).edgeFinset.card + cutEdgeCount G H₀ S₁ +
    (G.induce (S₁ : Set V)).edgeFinset.card + ∑ v ∈ H, outerEdgeCount G H v ≤ 19
  omega

private lemma edge_5_7_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 4).Free G) {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = 5) (hdy : G.degree y = 7)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
        20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  classical
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hxS : x ∉ S₁ := notMem_inter_neighbor_left G x y
  have hyS : y ∉ S₁ := notMem_inter_neighbor_right G x y
  have hS₁card : S₁.card = 4 := by
    have hge := card_commonNeighbors_ge_of_doubleStar_free hfree hxy (by omega) (by omega)
    have hle := card_commonNeighbors_le_sub_one G hxy
    change G.degree x + G.degree y ≤ 3 + 4 + 1 + S₁.card at hge
    change S₁.card + 1 ≤ G.degree x at hle
    omega
  obtain ⟨e, f, hef_ne, hey, hfy, hex, hfx, heS', hfS', hNy_eq'⟩ :=
    exists_two_neighbors_outside_common hxy.symm hdy (by rw [Finset.inter_comm]; exact hS₁card)
  have heS : e ∉ S₁ := fun h ↦ heS' (by simpa [S₁, Finset.inter_comm] using h)
  have hfS : f ∉ S₁ := fun h ↦ hfS' (by simpa [S₁, Finset.inter_comm] using h)
  have hNy_eq : G.neighborFinset y = insert e (insert f (insert x S₁)) := by
    simpa [S₁, Finset.inter_comm] using hNy_eq'
  have hnex : ¬ G.Adj x e := fun h ↦
    heS (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x e).mpr h,
      (G.mem_neighborFinset y e).mpr hey⟩)
  have hnfx : ¬ G.Adj x f := fun h ↦
    hfS (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x f).mpr h,
      (G.mem_neighborFinset y f).mpr hfy⟩)
  let H₀ : Finset V := {x, y, e, f}
  let H : Finset V := H₀ ∪ S₁
  have hdisj : Disjoint H₀ S₁ := by
    rw [Finset.disjoint_left]; intro z hz
    have hz' : z = x ∨ z = y ∨ z = e ∨ z = f := by simpa [H₀] using hz
    rcases hz' with rfl | rfl | rfl | rfl
    exacts [hxS, hyS, heS, hfS]
  have hx1 : x ∉ ({y, e, f} : Finset V) := by simp [hxy.ne, hex.symm, hfx.symm]
  have hy1 : y ∉ ({e, f} : Finset V) := by simp [hey.ne, hfy.ne]
  have hHcard : H.card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hx1,
      Finset.card_insert_of_notMem hy1, Finset.card_pair hef_ne, hS₁card]
  have hxH : x ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hyH : y ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have heH : e ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hfH : f ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hNx_sub : G.neighborFinset x ⊆ H :=
    neighborFinset_subset_of_common_card hxy (by dsimp only [S₁] at hS₁card; omega) hyH
      Finset.subset_union_right
  have hNy_sub : G.neighborFinset y ⊆ H := by
    rw [hNy_eq]
    exact Finset.insert_subset heH (Finset.insert_subset hfH
      (Finset.insert_subset hxH Finset.subset_union_right))
  let Ae : Finset V := G.neighborFinset e ∩ S₁
  let Af : Finset V := G.neighborFinset f ∩ S₁
  let F : Finset V := Ae ∪ Af
  have hFS : F ⊆ S₁ := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hAe_le : Ae.card ≤ 2 :=
    card_neighborFinset_inter_common_le_two hpl hxy.symm hey hex (by rw [Finset.inter_comm])
  have hAf_le : Af.card ≤ 2 :=
    card_neighborFinset_inter_common_le_two hpl hxy.symm hfy hfx (by rw [Finset.inter_comm])
  have hke_out : Ae.card + outerEdgeCount G H e ≤ 2 := by
    have hin := card_inter_add_one_le_inner hey hyH hyS Finset.subset_union_right
    change Ae.card + 1 ≤ innerEdgeCount G H e at hin
    by_cases hout : 1 ≤ outerEdgeCount G H e
    · have h3 := outerEdgeCount_add_inner_le_three_of_hub_seven hfree hey hdy hyH hNy_sub hout
      omega
    · omega
  have hkf_out : Af.card + outerEdgeCount G H f ≤ 2 := by
    have hin := card_inter_add_one_le_inner hfy hyH hyS Finset.subset_union_right
    change Af.card + 1 ≤ innerEdgeCount G H f at hin
    by_cases hout : 1 ≤ outerEdgeCount G H f
    · have h3 := outerEdgeCount_add_inner_le_three_of_hub_seven hfree hfy hdy hyH hNy_sub hout
      omega
    · omega
  have hke_ef : G.Adj e f → 1 ≤ outerEdgeCount G H e →
      Ae.card + outerEdgeCount G H e ≤ 1 := fun hef hout ↦ by
    have hin := card_inter_add_two_le_inner hey hef hfy.ne hyH hfH hyS hfS
      Finset.subset_union_right
    change Ae.card + 2 ≤ innerEdgeCount G H e at hin
    have h3 := outerEdgeCount_add_inner_le_three_of_hub_seven hfree hey hdy hyH hNy_sub hout
    omega
  have hkf_ef : G.Adj e f → 1 ≤ outerEdgeCount G H f →
      Af.card + outerEdgeCount G H f ≤ 1 := fun hef hout ↦ by
    have hin := card_inter_add_two_le_inner hfy hef.symm hey.ne hyH heH hyS heS
      Finset.subset_union_right
    change Af.card + 2 ≤ innerEdgeCount G H f at hin
    have h3 := outerEdgeCount_add_inner_le_three_of_hub_seven hfree hfy hdy hyH hNy_sub hout
    omega
  have hout_s_le : ∀ s ∈ S₁, outerEdgeCount G H s ≤ 1 := fun s hs ↦
    outerEdgeCount_le_one_of_mem_common hfree hxy.ne.symm (by omega) hyH hxH hNy_sub
      (by simpa [S₁, Finset.inter_comm] using hs)
  have hout_s_zero_of_adj : ∀ s ∈ S₁, ∀ u ∈ H, u ≠ x → u ≠ y → G.Adj u s →
      outerEdgeCount G H s = 0 := fun s hs u huH hux huy hus ↦
    outerEdgeCount_eq_zero_of_mem_common_adj hfree hxy.ne.symm hdy hyH hxH hNy_sub
      (by simpa [S₁, Finset.inter_comm] using hs) huH huy hux hus
  have hF0 : ∀ s ∈ F, outerEdgeCount G H s = 0 := fun s hsF ↦ by
    rcases Finset.mem_union.mp hsF with hs_e | hs_f
    · exact hout_s_zero_of_adj s (Finset.inter_subset_right hs_e) e heH hex hey.ne.symm
        ((G.mem_neighborFinset e s).mp (Finset.mem_inter.mp hs_e).1)
    · exact hout_s_zero_of_adj s (Finset.inter_subset_right hs_f) f hfH hfx hfy.ne.symm
        ((G.mem_neighborFinset f s).mp (Finset.mem_inter.mp hs_f).1)
  have hSiso : ∀ s ∈ S₁ \ F, (∃ u ∈ S₁, G.Adj u s) → outerEdgeCount G H s = 0 :=
    fun s hs ⟨u, huS, hus⟩ ↦
      hout_s_zero_of_adj s (Finset.sdiff_subset hs) u (Finset.mem_union_right _ huS)
        (fun h ↦ hxS (h ▸ huS)) (fun h ↦ hyS (h ▸ huS)) hus
  have hacyc : (G.induce (S₁ : Set V)).IsAcyclic :=
    isAcyclic_induce_commonNeighbors hpl hxy (S₁ : Set V) fun z hz ↦ by simpa [S₁] using hz
  have hforest := card_edgeFinset_induce_add_outer_le_of_isAcyclic G hacyc hFS
    (outerEdgeCount G H) hF0 (fun s hs ↦ hout_s_le s (Finset.sdiff_subset hs)) hSiso
  have hH₀_edges : (G.induce (H₀ : Set V)).edgeFinset.card ≤ 3 + if G.Adj e f then 1 else 0 :=
    card_edgeFinset_induce_four_le_of_missing G hnfx (Or.inl hnex)
  have hcut : cutEdgeCount G H₀ S₁ ≤ 8 + Ae.card + Af.card := by
    rw [cutEdgeCount_def, Finset.sum_insert hx1, Finset.sum_insert hy1, Finset.sum_pair hef_ne]
    have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := S₁))
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y) (s₂ := S₁))
    dsimp only [Ae, Af]
    omega
  have hsum_out : ∑ v ∈ H, outerEdgeCount G H v =
      outerEdgeCount G H e + outerEdgeCount G H f + ∑ s ∈ S₁, outerEdgeCount G H s := by
    rw [Finset.sum_union hdisj, Finset.sum_insert hx1, Finset.sum_insert hy1,
      Finset.sum_pair hef_ne, outerEdgeCount_eq_zero_of_subset hNx_sub,
      outerEdgeCount_eq_zero_of_subset hNy_sub]
    omega
  have hcomb : (if G.Adj e f then 1 else 0) + (Ae.card + outerEdgeCount G H e) +
      (Af.card + outerEdgeCount G H f) +
      ((G.induce (S₁ : Set V)).edgeFinset.card + ∑ s ∈ S₁, outerEdgeCount G H s) ≤ 8 := by
    by_cases hFne : F.Nonempty
    · have hS3 := hforest.2 (Or.inl hFne)
      by_cases hef : G.Adj e f <;> simp only [hef, ↓reduceIte] <;> omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      have hAe0 : Ae.card = 0 := by
        rw [Finset.card_eq_zero]
        exact Finset.subset_empty.mp (hFne ▸ Finset.subset_union_left)
      have hAf0 : Af.card = 0 := by
        rw [Finset.card_eq_zero]
        exact Finset.subset_empty.mp (hFne ▸ Finset.subset_union_right)
      have hS4 := hforest.1
      by_cases hef : G.Adj e f
      · simp only [hef, ↓reduceIte]
        have he1 : outerEdgeCount G H e ≤ 1 := by
          by_cases h : 1 ≤ outerEdgeCount G H e
          · have := hke_ef hef h; omega
          · omega
        have hf1 : outerEdgeCount G H f ≤ 1 := by
          by_cases h : 1 ≤ outerEdgeCount G H f
          · have := hkf_ef hef h; omega
          · omega
        omega
      · simp only [hef, ↓reduceIte]; omega
  refine delete_union_step G (m := 19) hdisj ⟨x, hxH⟩
    (by rw [show H₀ ∪ S₁ = H from rfl, hHcard]; norm_num) ?_ hIH
  change (G.induce (H₀ : Set V)).edgeFinset.card + cutEdgeCount G H₀ S₁ +
    (G.induce (S₁ : Set V)).edgeFinset.card + ∑ v ∈ H, outerEdgeCount G H v ≤ 19
  omega

private lemma edge_6_6_five_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 4).Free G) {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = 6) (hdy : G.degree y = 6)
    (hS5 : (G.neighborFinset x ∩ G.neighborFinset y).card = 5)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
        20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hxS : x ∉ S₁ := notMem_inter_neighbor_left G x y
  have hyS : y ∉ S₁ := notMem_inter_neighbor_right G x y
  let H₀ : Finset V := {x, y}
  let H : Finset V := H₀ ∪ S₁
  have hdisj : Disjoint H₀ S₁ := by
    rw [Finset.disjoint_left]; intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hxS
    · exact (Finset.mem_singleton.mp hz') ▸ hyS
  have hHcard : H.card = 7 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hxy.ne, hS5]
  have hxH : x ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hyH : y ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hNx_sub : G.neighborFinset x ⊆ H :=
    neighborFinset_subset_of_common_card hxy (by omega) hyH Finset.subset_union_right
  have hNy_sub : G.neighborFinset y ⊆ H := by
    refine neighborFinset_subset_of_common_card hxy.symm ?_ hxH ?_
    · rw [Finset.inter_comm]; omega
    · rw [Finset.inter_comm]; exact Finset.subset_union_right
  have hS₁card : S₁.card = 5 := hS5
  have hout_S₁ : ∀ s ∈ S₁, outerEdgeCount G H s ≤ 1 := fun s hs ↦
    outerEdgeCount_le_one_of_mem_common hfree hxy.ne (by omega) hxH hyH hNx_sub hs
  have hsum_out : ∑ v ∈ H, outerEdgeCount G H v ≤ 5 := by
    rw [Finset.sum_union hdisj, Finset.sum_pair hxy.ne,
      outerEdgeCount_eq_zero_of_subset hNx_sub, outerEdgeCount_eq_zero_of_subset hNy_sub,
      zero_add, zero_add]
    calc ∑ s ∈ S₁, outerEdgeCount G H s ≤ ∑ _s ∈ S₁, 1 := Finset.sum_le_sum hout_S₁
      _ = 5 := by simp [hS₁card]
  have hH₀_edges : (G.induce (H₀ : Set V)).edgeFinset.card ≤ 1 := by
    have hcard : Fintype.card ↥(H₀ : Set V) = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        Finset.card_pair hxy.ne]
    exact (card_edgeFinset_le_of_card_le_two (G.induce (H₀ : Set V)) (by omega)).trans (by omega)
  have hcut : cutEdgeCount G H₀ S₁ ≤ 10 := by
    rw [cutEdgeCount_def, Finset.sum_pair hxy.ne]
    have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := S₁))
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y) (s₂ := S₁))
    change (G.neighborFinset x ∩ S₁).card ≤ S₁.card at h1
    change (G.neighborFinset y ∩ S₁).card ≤ S₁.card at h2
    omega
  have hS₁_edges : (G.induce (S₁ : Set V)).edgeFinset.card ≤ 4 := by
    have hacyc := isAcyclic_induce_commonNeighbors hpl hxy (S₁ : Set V) fun z hz ↦ by
      simpa [S₁] using hz
    have hle := card_edgeFinset_induce_le_sub_one_of_isAcyclic G hacyc
      (Finset.card_pos.mp (by omega))
    omega
  refine delete_union_step G (m := 20) hdisj ⟨x, hxH⟩
    (by rw [show H₀ ∪ S₁ = H from rfl, hHcard]; norm_num) ?_ hIH
  change (G.induce (H₀ : Set V)).edgeFinset.card + cutEdgeCount G H₀ S₁ +
    (G.induce (S₁ : Set V)).edgeFinset.card + ∑ v ∈ H, outerEdgeCount G H v ≤ 20
  omega

private lemma edge_6_6_four_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 4).Free G) {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = 6) (hdy : G.degree y = 6)
    (hS4 : (G.neighborFinset x ∩ G.neighborFinset y).card = 4)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
        20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hxS : x ∉ S₁ := notMem_inter_neighbor_left G x y
  have hyS : y ∉ S₁ := notMem_inter_neighbor_right G x y
  obtain ⟨e, hex, hey, heS, hNx_eq⟩ := exists_one_neighbor_outside_common hxy hdx (by omega)
  obtain ⟨f, hfy, hfx, hfS', hNy_eq'⟩ :=
    exists_one_neighbor_outside_common hxy.symm hdy (by rw [Finset.inter_comm]; omega)
  have hfS : f ∉ S₁ := fun h ↦ hfS' (by simpa [S₁, Finset.inter_comm] using h)
  have hNy_eq : G.neighborFinset y = insert f (insert x S₁) := by
    simpa [S₁, Finset.inter_comm] using hNy_eq'
  have hney : ¬ G.Adj y e := fun h ↦
    heS (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x e).mpr hex,
      (G.mem_neighborFinset y e).mpr h⟩)
  have hnfx : ¬ G.Adj x f := fun h ↦
    hfS (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x f).mpr h,
      (G.mem_neighborFinset y f).mpr hfy⟩)
  have hef_ne : e ≠ f := fun h ↦ hnfx (h ▸ hex)
  let H₀ : Finset V := {x, y, e, f}
  let H : Finset V := H₀ ∪ S₁
  have hdisj : Disjoint H₀ S₁ := by
    rw [Finset.disjoint_left]; intro z hz
    have hz' : z = x ∨ z = y ∨ z = e ∨ z = f := by simpa [H₀] using hz
    rcases hz' with rfl | rfl | rfl | rfl
    exacts [hxS, hyS, heS, hfS]
  have hx1 : x ∉ ({y, e, f} : Finset V) := by simp [hxy.ne, hex.ne, hfx.symm]
  have hy1 : y ∉ ({e, f} : Finset V) := by simp [hey.symm, hfy.ne]
  have hHcard : H.card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hx1,
      Finset.card_insert_of_notMem hy1, Finset.card_pair hef_ne, hS4]
  have hxH : x ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hyH : y ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have heH : e ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hfH : f ∈ H := Finset.mem_union_left _ (by simp [H₀])
  have hNx_sub : G.neighborFinset x ⊆ H := by
    rw [hNx_eq]
    exact Finset.insert_subset heH (Finset.insert_subset hyH Finset.subset_union_right)
  have hNy_sub : G.neighborFinset y ⊆ H := by
    rw [hNy_eq]
    exact Finset.insert_subset hfH (Finset.insert_subset hxH Finset.subset_union_right)
  have heNy : e ∉ G.neighborFinset y := fun h ↦ hney ((G.mem_neighborFinset y e).mp h)
  have hfNx : f ∉ G.neighborFinset x := fun h ↦ hnfx ((G.mem_neighborFinset x f).mp h)
  let Ae : Finset V := G.neighborFinset e ∩ S₁
  let Af : Finset V := G.neighborFinset f ∩ S₁
  have hAe_le : Ae.card ≤ 2 :=
    card_neighborFinset_inter_common_le_two hpl hxy hex hey Subset.rfl
  have hAf_le : Af.card ≤ 2 :=
    card_neighborFinset_inter_common_le_two hpl hxy.symm hfy hfx (by rw [Finset.inter_comm])
  have hS₁card : S₁.card = 4 := hS4
  have hin_e := card_inter_add_one_le_inner hex hxH hxS Finset.subset_union_right
  have hin_f := card_inter_add_one_le_inner hfy hyH hyS Finset.subset_union_right
  change Ae.card + 1 ≤ innerEdgeCount G H e at hin_e
  change Af.card + 1 ≤ innerEdgeCount G H f at hin_f
  have hout_e_le2 : outerEdgeCount G H e ≤ 2 := by
    by_contra hgt
    have h := card_hub_add_outer_le_eight hfree hex (by omega) hxH hNx_sub (by omega)
    omega
  have hout_f_le2 : outerEdgeCount G H f ≤ 2 := by
    by_contra hgt
    have h := card_hub_add_outer_le_eight hfree hfy (by omega) hyH hNy_sub (by omega)
    omega
  have hout_e_ke1 : 1 ≤ Ae.card → outerEdgeCount G H e ≤ 1 := fun h1 ↦ by
    by_contra hgt
    have h := card_hub_add_outer_le_eight hfree hex (by omega) hxH hNx_sub (by omega)
    omega
  have hout_f_kf1 : 1 ≤ Af.card → outerEdgeCount G H f ≤ 1 := fun h1 ↦ by
    by_contra hgt
    have h := card_hub_add_outer_le_eight hfree hfy (by omega) hyH hNy_sub (by omega)
    omega
  have hout_ef_bound : G.Adj e f →
      outerEdgeCount G H e ≤ (if 1 ≤ Ae.card then 0 else 1) ∧
      outerEdgeCount G H f ≤ (if 1 ≤ Af.card then 0 else 1) := fun hef ↦ by
    have hin_ef_e := card_inter_add_two_le_inner hex hef hfx.symm hxH hfH hxS hfS
      Finset.subset_union_right
    have hin_ef_f := card_inter_add_two_le_inner hfy hef.symm hey.symm hyH heH hyS heS
      Finset.subset_union_right
    change Ae.card + 2 ≤ innerEdgeCount G H e at hin_ef_e
    change Af.card + 2 ≤ innerEdgeCount G H f at hin_ef_f
    constructor
    · by_cases h1 : 1 ≤ Ae.card <;> simp only [h1, ↓reduceIte] <;>
        · by_contra hgt
          have h := card_hub_six_insert_add_outer_le_eight hfree hex hef hdx hfx hfNx hxH hfH
            hNx_sub (by omega)
          omega
    · by_cases h1 : 1 ≤ Af.card <;> simp only [h1, ↓reduceIte] <;>
        · by_contra hgt
          have h := card_hub_six_insert_add_outer_le_eight hfree hfy hef.symm hdy hey heNy hyH heH
            hNy_sub (by omega)
          omega
  have hout_s_le : ∀ s ∈ S₁, outerEdgeCount G H s ≤ 1 := fun s hs ↦
    outerEdgeCount_le_one_of_mem_common hfree hxy.ne (by omega) hxH hyH hNx_sub hs
  have hout_s_zero : ∀ s ∈ S₁, G.Adj e s ∨ G.Adj f s → outerEdgeCount G H s = 0 := by
    intro s hs hadj
    have hsx : G.Adj x s := (G.mem_neighborFinset x s).mp (Finset.mem_inter.mp hs).1
    have hsy : G.Adj y s := (G.mem_neighborFinset y s).mp (Finset.mem_inter.mp hs).2
    rcases hadj with hes | hfs
    · have hin := three_le_inner_of_common hxy.ne hex.ne.symm hey hsx hsy hes hxH hyH heH
      by_contra hgt
      have h := card_hub_six_insert_add_outer_le_eight hfree hsy hes.symm hdy hey heNy hyH heH
        hNy_sub (by omega)
      omega
    · have hin := three_le_inner_of_common hxy.ne hfx hfy.ne.symm hsx hsy hfs hxH hyH hfH
      by_contra hgt
      have h := card_hub_six_insert_add_outer_le_eight hfree hsx hfs.symm hdx hfx hfNx hxH hfH
        hNx_sub (by omega)
      omega
  have hH₀_edges : (G.induce (H₀ : Set V)).edgeFinset.card ≤ 3 + if G.Adj e f then 1 else 0 :=
    card_edgeFinset_induce_four_le_of_missing G hnfx (Or.inr hney)
  have hcut : cutEdgeCount G H₀ S₁ ≤ 8 + Ae.card + Af.card := by
    rw [cutEdgeCount_def, Finset.sum_insert hx1, Finset.sum_insert hy1, Finset.sum_pair hef_ne]
    have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset x) (s₂ := S₁))
    have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := G.neighborFinset y) (s₂ := S₁))
    change (G.neighborFinset x ∩ S₁).card ≤ S₁.card at h1
    change (G.neighborFinset y ∩ S₁).card ≤ S₁.card at h2
    dsimp only [Ae, Af]
    omega
  have hS₁_edges : (G.induce (S₁ : Set V)).edgeFinset.card ≤ 3 := by
    have hacyc := isAcyclic_induce_commonNeighbors hpl hxy (S₁ : Set V) fun z hz ↦ by
      simpa [S₁] using hz
    have hle := card_edgeFinset_induce_le_sub_one_of_isAcyclic G hacyc
      (Finset.card_pos.mp (by omega))
    omega
  have hsum_out : ∑ v ∈ H, outerEdgeCount G H v ≤
      outerEdgeCount G H e + outerEdgeCount G H f + (4 - (Ae ∪ Af).card) := by
    rw [Finset.sum_union hdisj, Finset.sum_insert hx1, Finset.sum_insert hy1,
      Finset.sum_pair hef_ne, outerEdgeCount_eq_zero_of_subset hNx_sub,
      outerEdgeCount_eq_zero_of_subset hNy_sub, zero_add, zero_add]
    have hU_sub : Ae ∪ Af ⊆ S₁ :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hsum_S₁ : ∑ s ∈ S₁, outerEdgeCount G H s ≤ 4 - (Ae ∪ Af).card := by
      rw [← Finset.sum_sdiff hU_sub]
      have hzero : ∑ s ∈ Ae ∪ Af, outerEdgeCount G H s = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ hout_s_zero s (hU_sub hs) ?_
        rcases Finset.mem_union.mp hs with hs_e | hs_f
        · exact Or.inl ((G.mem_neighborFinset e s).mp (Finset.mem_inter.mp hs_e).1)
        · exact Or.inr ((G.mem_neighborFinset f s).mp (Finset.mem_inter.mp hs_f).1)
      rw [hzero, add_zero]
      calc
        ∑ s ∈ S₁ \ (Ae ∪ Af), outerEdgeCount G H s
            ≤ ∑ _s ∈ S₁ \ (Ae ∪ Af), 1 :=
          Finset.sum_le_sum fun s hs ↦ hout_s_le s (Finset.sdiff_subset hs)
        _ = (S₁ \ (Ae ∪ Af)).card := by simp
        _ = 4 - (Ae ∪ Af).card := by rw [Finset.card_sdiff_of_subset hU_sub, hS₁card]
    omega
  have hU_inter := Finset.card_union_add_card_inter Ae Af
  have hI_le1 : (Ae ∩ Af).card ≤ Ae.card := Finset.card_le_card Finset.inter_subset_left
  have hI_le2 : (Ae ∩ Af).card ≤ Af.card := Finset.card_le_card Finset.inter_subset_right
  have hU_le : (Ae ∪ Af).card ≤ 4 :=
    (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right)).trans hS₁card.le
  have hcomb : (if G.Adj e f then 1 else 0) + (Ae ∩ Af).card +
      outerEdgeCount G H e + outerEdgeCount G H f ≤ 4 := by
    by_cases hef : G.Adj e f
    · obtain ⟨he_ef, hf_ef⟩ := hout_ef_bound hef
      simp only [hef, ↓reduceIte]
      by_cases hke : 1 ≤ Ae.card <;> by_cases hkf : 1 ≤ Af.card <;>
        simp only [hke, hkf, ↓reduceIte] at he_ef hf_ef <;> omega
    · simp only [hef, ↓reduceIte]
      by_cases hke : 1 ≤ Ae.card <;> by_cases hkf : 1 ≤ Af.card
      · have := hout_e_ke1 hke; have := hout_f_kf1 hkf; omega
      · omega
      · omega
      · omega
  refine delete_union_step G (m := 22) hdisj ⟨x, hxH⟩
    (by rw [show H₀ ∪ S₁ = H from rfl, hHcard]; norm_num) ?_ hIH
  change (G.induce (H₀ : Set V)).edgeFinset.card + cutEdgeCount G H₀ S₁ +
    (G.induce (S₁ : Set V)).edgeFinset.card + ∑ v ∈ H, outerEdgeCount G H v ≤ 22
  omega

private lemma edge_6_6_step {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 4).Free G) {x y : V} (hxy : G.Adj x y)
    (hdx : G.degree x = 6) (hdy : G.degree y = 6)
    (hIH : ∀ (S : Finset V), Fintype.card ↥(S : Set V) < Fintype.card V →
      ((G.induce (S : Set V)).edgeFinset.card : ℝ) ≤
        20 / 7 * (Fintype.card ↥(S : Set V) : ℝ)) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  classical
  let S₁ : Finset V := G.neighborFinset x ∩ G.neighborFinset y
  have hge4 : 4 ≤ S₁.card := by
    have h := card_commonNeighbors_ge_of_doubleStar_free hfree hxy (by omega) (by omega)
    change G.degree x + G.degree y ≤ 3 + 4 + 1 + S₁.card at h
    omega
  have hle5 : S₁.card ≤ 5 := by
    have hyS : y ∉ S₁ := fun h ↦
      G.loopless.irrefl y ((G.mem_neighborFinset y y).mp (Finset.mem_inter.mp h).2)
    have hsub : insert y S₁ ⊆ G.neighborFinset x :=
      Finset.insert_subset ((G.mem_neighborFinset x y).mpr hxy) Finset.inter_subset_left
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hyS, G.card_neighborFinset_eq_degree, hdx] at hle
    omega
  by_cases h5 : S₁.card = 5
  · exact edge_6_6_five_step G hpl hfree hxy hdx hdy h5 hIH
  · have h4 : S₁.card = 4 := by omega
    exact edge_6_6_four_step G hpl hfree hxy hdx hdy h4 hIH

private lemma small_order_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hn : Fintype.card V ≤ 42) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  by_cases hn2 : Fintype.card V ≤ 2
  · have hle := card_edgeFinset_le_of_card_le_two G hn2
    by_cases h0 : Fintype.card V = 0
    · have hcard0 : G.edgeFinset.card = 0 := by omega
      rw [hcard0, h0]; norm_num
    · have h1 : 1 ≤ Fintype.card V := Nat.pos_of_ne_zero h0
      have hleR : (G.edgeFinset.card : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
        exact_mod_cast hle
      rw [Nat.cast_sub h1, Nat.cast_one] at hleR
      have hnR : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1
      linarith
  · have hle : (G.edgeFinset.card : ℝ) + 6 ≤ 3 * (Fintype.card V : ℝ) := by
      exact_mod_cast card_edgeFinset_le_three_mul_sub_six hpl (by omega)
    have hnR : (Fintype.card V : ℝ) ≤ 42 := by exact_mod_cast hn
    linarith

private lemma remaining_degree_partition_bound {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar)
    (hfree : (doubleStar 3 4).Free G)
    (hno77 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 7 ∧ G.degree y = 7)
    (hno67 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 6 ∧ G.degree y = 7)
    (hno57 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 7)
    (hno66 : ¬ ∃ x y : V, G.Adj x y ∧ G.degree x = 6 ∧ G.degree y = 6) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) := by
  classical
  by_cases hle7 : ∀ v : V, G.degree v ≤ 7
  · have hdeg11 : ∀ u v : V, G.Adj u v → G.degree u + G.degree v ≤ 11 := by
      intro u v huv
      have hu := hle7 u
      have hv := hle7 v
      by_contra hgt
      rcases le_or_gt (G.degree u) (G.degree v) with hle | hlt
      · have hcases : (G.degree u = 5 ∧ G.degree v = 7) ∨ (G.degree u = 6 ∧ G.degree v = 7) ∨
            (G.degree u = 7 ∧ G.degree v = 7) ∨ (G.degree u = 6 ∧ G.degree v = 6) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hno57 ⟨u, v, huv, h1, h2⟩
        · exact hno67 ⟨u, v, huv, h1, h2⟩
        · exact hno77 ⟨u, v, huv, h1, h2⟩
        · exact hno66 ⟨u, v, huv, h1, h2⟩
      · have hcases : (G.degree v = 5 ∧ G.degree u = 7) ∨ (G.degree v = 6 ∧ G.degree u = 7) ∨
            (G.degree v = 7 ∧ G.degree u = 7) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hno57 ⟨v, u, huv.symm, h1, h2⟩
        · exact hno67 ⟨v, u, huv.symm, h1, h2⟩
        · exact hno77 ⟨v, u, huv.symm, h1, h2⟩
    have hcs : (4 : ℝ) * (G.edgeFinset.card : ℝ) ≤ 11 * (Fintype.card V : ℝ) := by
      exact_mod_cast cauchy_schwarz_edge_bound G hdeg11
    have hn0 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    linarith
  · push Not at hle7
    obtain ⟨c₀, hc₀⟩ := hle7
    let A : Finset V := Finset.univ.filter (fun v ↦ G.degree v ≤ 3)
    let B : Finset V := Finset.univ.filter (fun v ↦ 4 ≤ G.degree v ∧ G.degree v ≤ 7)
    let C : Finset V := Finset.univ.filter (fun v ↦ 8 ≤ G.degree v)
    have hdisj_AB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj_AC : Disjoint A C := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj_BC : Disjoint B C := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj_AB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩
    have hABC : A ∪ B ∪ C = Finset.univ := by
      ext v
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hn_eq : A.card + B.card + C.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj_AB, ← Finset.card_union_of_disjoint hdisj_AB_C,
        hABC, Finset.card_univ]
    have hC_adj_A : ∀ c ∈ C, ∀ v : V, G.Adj c v → v ∈ A := fun c hc v hcv ↦ by
      have hc8 : 8 ≤ G.degree c := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, claim_S34_8 hfree hcv hc8⟩
    have hB_adj_AB : ∀ u ∈ B, ∀ v : V, G.Adj u v → v ∈ A ∨ v ∈ B := fun u hu v huv ↦ by
      have hu4 : 4 ≤ G.degree u := (Finset.mem_filter.mp hu).2.1
      have hv7 : G.degree v ≤ 7 := by
        by_contra hgt
        have hv3 := claim_S34_8 hfree huv.symm (by omega)
        omega
      by_cases hv3 : G.degree v ≤ 3
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega, hv7⟩)
    let eAB : ℕ := cutEdgeCount G A B
    let eAC : ℕ := cutEdgeCount G A C
    let sB : ℕ := ∑ v ∈ B, G.degree v
    have hdeg_A_sum : ∑ v ∈ A, G.degree v ≤ 3 * A.card := by
      calc ∑ v ∈ A, G.degree v ≤ ∑ _v ∈ A, 3 :=
            Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
        _ = 3 * A.card := by simp [mul_comm]
    have hdeg_C_eq : ∑ v ∈ C, G.degree v = eAC := by
      rw [show eAC = cutEdgeCount G C A from cutEdgeCount_comm G A C, cutEdgeCount_def]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hsub : G.neighborFinset c ⊆ A := fun v hv ↦
        hC_adj_A c hc v ((G.mem_neighborFinset c v).mp hv)
      rw [Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree]
    have htwo_e : 2 * G.edgeFinset.card ≤ 3 * A.card + sB + eAC := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hsplit : ∑ v : V, G.degree v =
          (∑ v ∈ A, G.degree v) + (∑ v ∈ B, G.degree v) + (∑ v ∈ C, G.degree v) := by
        rw [← Finset.sum_union hdisj_AB, ← Finset.sum_union hdisj_AB_C, hABC]
      omega
    have heAB_AC : eAB + eAC ≤ 3 * A.card := by
      have h1 : ∀ a ∈ A, (G.neighborFinset a ∩ B).card + (G.neighborFinset a ∩ C).card ≤
          G.degree a := fun a _ ↦ by
        rw [← Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_BC),
          ← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
          Finset.inter_subset_left)
      have hsum : eAB + eAC ≤ ∑ a ∈ A, G.degree a := by
        rw [show eAB = cutEdgeCount G A B from rfl, show eAC = cutEdgeCount G A C from rfl,
          cutEdgeCount_def, cutEdgeCount_def, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum h1
      omega
    have hA_ge_8 : 8 ≤ A.card := by
      have hsub : G.neighborFinset c₀ ⊆ A := fun v hv ↦
        hC_adj_A c₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀⟩) v
          ((G.mem_neighborFinset c₀ v).mp hv)
      have hle := Finset.card_le_card hsub
      rw [G.card_neighborFinset_eq_degree] at hle
      omega
    have hC_ge_1 : 1 ≤ C.card := Finset.card_pos.mpr
      ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀⟩⟩
    have heAC_bound : eAC + 4 ≤ 2 * (A.card + C.card) :=
      card_bipartite_cutEdgeCount_le hpl hdisj_AC (by omega)
    have hB_deg_split : ∀ v ∈ B,
        G.degree v = (G.neighborFinset v ∩ B).card + (G.neighborFinset v ∩ A).card := by
      intro v hv
      have hsub : G.neighborFinset v ⊆ A ∪ B := fun w hw ↦
        Finset.mem_union.mpr (hB_adj_AB v hv w ((G.mem_neighborFinset v w).mp hw))
      calc G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
        _ = (G.neighborFinset v ∩ (A ∪ B)).card := by rw [Finset.inter_eq_left.mpr hsub]
        _ = (G.neighborFinset v ∩ A ∪ G.neighborFinset v ∩ B).card := by
          rw [Finset.inter_union_distrib_left]
        _ = (G.neighborFinset v ∩ A).card + (G.neighborFinset v ∩ B).card :=
          Finset.card_union_of_disjoint (Disjoint.mono Finset.inter_subset_right
            Finset.inter_subset_right hdisj_AB)
        _ = (G.neighborFinset v ∩ B).card + (G.neighborFinset v ∩ A).card := add_comm _ _
    have hsB_sub : ∑ v ∈ B, (G.neighborFinset v ∩ B).card + eAB = sB := by
      rw [show eAB = cutEdgeCount G B A from cutEdgeCount_comm G A B, cutEdgeCount_def,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v hv ↦ (hB_deg_split v hv).symm
    have hB_adj_11 : ∀ u ∈ B, ∀ v ∈ B, G.Adj u v → G.degree u + G.degree v ≤ 11 := by
      intro u hu v hv huv
      have huB := (Finset.mem_filter.mp hu).2
      have hvB := (Finset.mem_filter.mp hv).2
      by_contra hgt
      rcases le_or_gt (G.degree u) (G.degree v) with hle | hlt
      · have hcases : (G.degree u = 5 ∧ G.degree v = 7) ∨ (G.degree u = 6 ∧ G.degree v = 7) ∨
            (G.degree u = 7 ∧ G.degree v = 7) ∨ (G.degree u = 6 ∧ G.degree v = 6) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hno57 ⟨u, v, huv, h1, h2⟩
        · exact hno67 ⟨u, v, huv, h1, h2⟩
        · exact hno77 ⟨u, v, huv, h1, h2⟩
        · exact hno66 ⟨u, v, huv, h1, h2⟩
      · have hcases : (G.degree v = 5 ∧ G.degree u = 7) ∨ (G.degree v = 6 ∧ G.degree u = 7) ∨
            (G.degree v = 7 ∧ G.degree u = 7) := by omega
        rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hno57 ⟨v, u, huv.symm, h1, h2⟩
        · exact hno67 ⟨v, u, huv.symm, h1, h2⟩
        · exact hno77 ⟨v, u, huv.symm, h1, h2⟩
    have hB_double_sum_le :
        ∑ u ∈ B, ∑ _v ∈ G.neighborFinset u ∩ B, (G.degree u + G.degree _v) ≤
          11 * ∑ u ∈ B, (G.neighborFinset u ∩ B).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      calc ∑ v ∈ G.neighborFinset u ∩ B, (G.degree u + G.degree v)
          ≤ ∑ _v ∈ G.neighborFinset u ∩ B, 11 := Finset.sum_le_sum fun v hv ↦ by
            rcases Finset.mem_inter.mp hv with ⟨huv, hvB⟩
            exact hB_adj_11 u hu v hvB ((G.mem_neighborFinset u v).mp huv)
        _ = 11 * (G.neighborFinset u ∩ B).card := by simp [mul_comm]
    have hB_swap : (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ B, G.degree v) =
        ∑ v ∈ B, (G.neighborFinset v ∩ B).card * G.degree v := by
      have hfilt : ∀ (X : Finset V) (f : V × V → ℕ),
          (∑ u ∈ X, ∑ v ∈ G.neighborFinset u ∩ X, f (u, v)) =
            ∑ p ∈ (X ×ˢ X).filter (fun p ↦ G.Adj p.1 p.2), f p := fun X f ↦ by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext v; simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm])
          fun _ _ ↦ rfl
      rw [hfilt B (fun p ↦ G.degree p.2)]
      have hbij : (∑ p ∈ (B ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2), G.degree p.2) =
          ∑ p ∈ (B ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2), G.degree p.1 := by
        refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
        · rintro ⟨u, v⟩ hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
        · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
        · rintro ⟨v, u⟩ hq
          simp only [Finset.mem_filter, Finset.mem_product] at hq
          exact ⟨(u, v),
            by simp only [Finset.mem_filter, Finset.mem_product, hq.1.2, hq.1.1,
              hq.2.symm, and_self], rfl⟩
        · intro p _; rfl
      rw [hbij, ← hfilt B (fun p ↦ G.degree p.1)]
      exact Finset.sum_congr rfl fun v _ ↦
        (Finset.sum_const (G.degree v)).trans (smul_eq_mul _ _)
    have hB_double_sum_eq :
        (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ B, (G.degree u + G.degree v)) =
          2 * ∑ v ∈ B, (G.neighborFinset v ∩ B).card * G.degree v := by
      have hsplit : (∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ B, (G.degree u + G.degree v)) =
          (∑ u ∈ B, (G.neighborFinset u ∩ B).card * G.degree u) +
            ∑ u ∈ B, ∑ v ∈ G.neighborFinset u ∩ B, G.degree v := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      rw [hsplit, hB_swap, two_mul]
    have hB_sq_le : ∑ v ∈ B, G.degree v ^ 2 ≤
        (∑ v ∈ B, (G.neighborFinset v ∩ B).card * G.degree v) + 7 * eAB := by
      have hterm : ∀ v ∈ B, G.degree v ^ 2 ≤
          (G.neighborFinset v ∩ B).card * G.degree v + 7 * (G.neighborFinset v ∩ A).card := by
        intro v hv
        have hv7 : G.degree v ≤ 7 := (Finset.mem_filter.mp hv).2.2
        have hsp := hB_deg_split v hv
        calc G.degree v ^ 2 = G.degree v * G.degree v := sq _
          _ = ((G.neighborFinset v ∩ B).card + (G.neighborFinset v ∩ A).card) * G.degree v := by
            rw [← hsp]
          _ = (G.neighborFinset v ∩ B).card * G.degree v +
              (G.neighborFinset v ∩ A).card * G.degree v := add_mul _ _ _
          _ ≤ (G.neighborFinset v ∩ B).card * G.degree v +
              7 * (G.neighborFinset v ∩ A).card := by
            have := Nat.mul_le_mul_left (G.neighborFinset v ∩ A).card hv7
            omega
      have hsum_term := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_term
      have heAB_comm : (∑ v ∈ B, (G.neighborFinset v ∩ A).card) = eAB := by
        rw [show eAB = cutEdgeCount G A B from rfl, cutEdgeCount_comm G A B, cutEdgeCount_def]
      rwa [heAB_comm] at hsum_term
    have h2sq : 2 * ∑ v ∈ B, G.degree v ^ 2 ≤ 11 * sB + 3 * eAB := by omega
    have hcs_Z : (560 : ℤ) * (sB : ℤ) - 1600 * (B.card : ℤ) ≤
        49 * ∑ v ∈ B, (G.degree v : ℤ) ^ 2 := by
      have hpt : ∀ v ∈ B, (560 : ℤ) * (G.degree v : ℤ) - 1600 ≤
          49 * (G.degree v : ℤ) ^ 2 := fun v _ ↦ by
        have hsq : (0 : ℤ) ≤ (7 * (G.degree v : ℤ) - 40) ^ 2 := sq_nonneg _
        linarith
      have hsum := Finset.sum_le_sum hpt
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const] at hsum
      simpa [sB, smul_eq_mul, mul_comm] using hsum
    have hcs_N : 560 * sB ≤ 49 * (∑ v ∈ B, G.degree v ^ 2) + 1600 * B.card := by
      have : (560 : ℤ) * (sB : ℤ) ≤
          49 * (∑ v ∈ B, (G.degree v ^ 2 : ℕ) : ℤ) + 1600 * (B.card : ℤ) := by
        push_cast; linarith
      exact_mod_cast this
    have hsB_bound : 581 * sB ≤ 3200 * B.card + 147 * eAB := by omega
    have hfinal_nat : 7 * G.edgeFinset.card ≤ 20 * Fintype.card V := by omega
    have hfinal_real : (7 : ℝ) * (G.edgeFinset.card : ℝ) ≤ 20 * (Fintype.card V : ℝ) := by
      exact_mod_cast hfinal_nat
    linarith

private lemma theorem_3_4_upper_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsTopologicallyPlanar → (doubleStar 3 4).Free G →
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
    by_cases hn42 : Fintype.card V ≤ 42
    · exact small_order_bound G hpl hn42
    · by_cases h77 : ∃ x y : V, G.Adj x y ∧ G.degree x = 7 ∧ G.degree y = 7
      · obtain ⟨x, y, hxy, hdx, hdy⟩ := h77
        exact edge_7_7_step G hpl hfree hxy hdx hdy hIH
      · by_cases h67 : ∃ x y : V, G.Adj x y ∧ G.degree x = 6 ∧ G.degree y = 7
        · obtain ⟨x, y, hxy, hdx, hdy⟩ := h67
          exact edge_6_7_step G hpl hfree hxy hdx hdy hIH
        · by_cases h57 : ∃ x y : V, G.Adj x y ∧ G.degree x = 5 ∧ G.degree y = 7
          · obtain ⟨x, y, hxy, hdx, hdy⟩ := h57
            exact edge_5_7_step G hpl hfree hxy hdx hdy hIH
          · by_cases h66 : ∃ x y : V, G.Adj x y ∧ G.degree x = 6 ∧ G.degree y = 6
            · obtain ⟨x, y, hxy, hdx, hdy⟩ := h66
              exact edge_6_6_step G hpl hfree hxy hdx hdy hIH
            · exact remaining_degree_partition_bound G hpl hfree h77 h67 h57 h66

/-- Every `(doubleStar 3 4)`-free topologically planar finite simple graph `G` satisfies
`(G.edgeFinset.card : ℝ) ≤ (20 / 7) * (Fintype.card V : ℝ)`. -/
theorem theorem_3_4_upper_graph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 4).Free G) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) :=
  theorem_3_4_upper_aux (Fintype.card V) G rfl hpl hfree

/-- Section 7, Claim `\ref{S3,4_7,7}` (`arXiv:2110.10515`): if a `(doubleStar 3 4)`-free
topologically planar graph `G` contains a `7`–`7` edge `x ~ y`, then
`(G.edgeFinset.card : ℝ) ≤ (20 / 7) * (Fintype.card V : ℝ)`. -/
theorem claim_S34_7_7 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 4).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : G.degree x = 7) (hdy : G.degree y = 7) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) :=
  edge_7_7_step G hpl hfree hxy hdx hdy fun S _ ↦
    theorem_3_4_upper_graph (G.induce (S : Set V)) (hpl.induce (S : Set V))
      (free_induce hfree (S : Set V))

/-- Section 7, Claim `\ref{S3,4_6,7}` (`arXiv:2110.10515`): if a `(doubleStar 3 4)`-free
topologically planar graph `G` contains a `6`–`7` edge `x ~ y`, then
`(G.edgeFinset.card : ℝ) ≤ (20 / 7) * (Fintype.card V : ℝ)`. -/
theorem claim_S34_6_7 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 4).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : G.degree x = 6) (hdy : G.degree y = 7) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) :=
  edge_6_7_step G hpl hfree hxy hdx hdy fun S _ ↦
    theorem_3_4_upper_graph (G.induce (S : Set V)) (hpl.induce (S : Set V))
      (free_induce hfree (S : Set V))

/-- Section 7, Claim `\ref{S3,4_5,7}` (`arXiv:2110.10515`): if a `(doubleStar 3 4)`-free
topologically planar graph `G` contains a `5`–`7` edge `x ~ y`, then
`(G.edgeFinset.card : ℝ) ≤ (20 / 7) * (Fintype.card V : ℝ)`. -/
theorem claim_S34_5_7 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 4).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : G.degree x = 5) (hdy : G.degree y = 7) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) :=
  edge_5_7_step G hpl hfree hxy hdx hdy fun S _ ↦
    theorem_3_4_upper_graph (G.induce (S : Set V)) (hpl.induce (S : Set V))
      (free_induce hfree (S : Set V))

/-- Section 7, Claim `\ref{S3,4_6,6}` (`arXiv:2110.10515`): if a `(doubleStar 3 4)`-free
topologically planar graph `G` contains a `6`–`6` edge `x ~ y`, then
`(G.edgeFinset.card : ℝ) ≤ (20 / 7) * (Fintype.card V : ℝ)`. -/
theorem claim_S34_6_6 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpl : G.IsTopologicallyPlanar) (hfree : (doubleStar 3 4).Free G)
    {x y : V} (hxy : G.Adj x y) (hdx : G.degree x = 6) (hdy : G.degree y = 6) :
    (G.edgeFinset.card : ℝ) ≤ 20 / 7 * (Fintype.card V : ℝ) :=
  edge_6_6_step G hpl hfree hxy hdx hdy fun S _ ↦
    theorem_3_4_upper_graph (G.induce (S : Set V)) (hpl.induce (S : Set V))
      (free_induce hfree (S : Set V))

/-- **Theorem 1(vi) of `arXiv:2110.10515`**: for every `n ≥ 1`, the planar Turán number of
`doubleStar 3 4` satisfies `(planarExtremalNumber n (doubleStar 3 4) : ℝ) ≤ (20 / 7) * (n : ℝ)`. -/
theorem theorem_doublestarsmain_vi {n : ℕ} (hn : 1 ≤ n) :
    (planarExtremalNumber n (doubleStar 3 4) : ℝ) ≤ 20 / 7 * (n : ℝ) := by
  refine planarExtremalNumber_doubleStar_le_real fun G _ hpl hfree ↦ ?_
  by_cases hn2 : n ≤ 2
  · have hle : G.edgeFinset.card ≤ n - 1 := by
      simpa only [Fintype.card_fin] using card_edgeFinset_le_of_card_le_two G (by simpa)
    have h1 : (G.edgeFinset.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_sub hn, Nat.cast_one] at h1
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · simpa only [Fintype.card_fin] using theorem_3_4_upper_graph G hpl hfree

end UpperBound

end Papers.arxiv_2110_10515

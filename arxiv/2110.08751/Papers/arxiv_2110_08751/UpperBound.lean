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

/-!
# Upper Bound `ε ≤ 1 / 2` on the Normalized Laplacian Spectral Gap from `1`

This module formalizes Section 3.1 (``) of Jürgen Jost, Raffaella Mulas, and
Dong Zhang, *Petals and books: The largest Laplacian spectral gap from 1* (`arXiv:2110.08751v5`),
proving that every finite connected simple graph `G` on at least `3` vertices satisfies
`G.normLapGapFromOne ≤ 1 / 2`:

1. **Path-graph spectral gap bounds (`P₄` and `P₅`)**: variational test-function evaluations
   establishing `(pathGraph 4).normLapGapFromOne ≤ 1 / 2` and
   `(pathGraph 5).normLapGapFromOne = 0`.
2. **Strict Rayleigh inequality and symmetric-difference degree bounds**: under the counterfactual
   hypothesis `1 / 2 < G.normLapGapFromOne` on a connected graph with `3 ≤ Fintype.card V`, derives
   `(1 / 4) * G.normLapGapDen f < G.normLapGapNum f` for `f ≠ 0` (`\eqref{eq:important}`),
   existence of a neighbor of degree at most `3` at every vertex (``), and
   nonemptiness together with `1 / 2 < ∑ w ∈ N(u) ∆ N(v), ((deg w)⁻¹ - 1 / 4)` whenever
   `u ≠ v` share a common neighbor (``, `\eqref{eq:repeat-key}`).
3. **Exclusion of low-degree `2`-paths**: rules out common neighbors of distinct degree-`1`
   vertices and distinct `2`-paths `u ~ v ~ w` of degrees in `{1, 2}` (``,
   via structural recognition as `P₄` or `P₅`) as well as distinct `2`-paths `u ~ v ~ w` of
   degrees in `{2, 3}` (``).
4. **Degree-filtered neighborhoods and contradiction assembly**: defines
   `neighborFinsetDegTwoThree`, `neighborFinsetDegGeFour`, and `neighborFinsetDegTwo`, proves
   `#(G.neighborFinsetDegTwoThree v) ≤ 1` (``), bounds neighbors of degree-`1`
   vertices by degree `≤ 2` (``), locates `u ~ v ~ w` with `deg u, deg w ≤ 3`
   (``) and refines to `deg u = 1`, `deg v = 2`, `deg w ∈ {2, 3}`
   (``), and deduces `G.normLapGapFromOne ≤ 1 / 2` (``).

## Main declarations

- **Path spectral gap bounds**: `normLapGapFromOne_pathGraph_four_le_half`,
  `normLapGapFromOne_pathGraph_five`,
  `normLapGapFromOne_pathGraph_five_lt_half`.
- **Strict Rayleigh and symmetric-difference lemmas**:
  `Connected.quarter_mul_normLapGapDen_lt_normLapGapNum`,
  `Connected.exists_mem_neighborFinset_degree_le_three`,
  `Connected.symmDiff_neighborFinset_nonempty_of_half_lt`,
  `Connected.half_lt_sum_symmDiff_neighborFinset`,
  `Connected.symmDiff_nonempty_and_half_lt_sum_of_half_lt`.
- **Forbidden low-degree `2`-paths**:
  `Connected.not_exists_adj_adj_of_degree_eq_one`,
  `Connected.not_adj_adj_of_degree_le_two`,
  `Connected.not_adj_adj_of_two_le_degree_le_three`.
- **Degree-filtered neighborhoods and main upper bound**:
  `neighborFinsetDegTwoThree`, `neighborFinsetDegTwoThree_def`,
  `mem_neighborFinsetDegTwoThree`, `neighborFinsetDegGeFour`,
  `neighborFinsetDegGeFour_def`, `mem_neighborFinsetDegGeFour`,
  `neighborFinsetDegTwo`, `neighborFinsetDegTwo_def`,
  `mem_neighborFinsetDegTwo`,
  `Connected.card_neighborFinsetDegTwoThree_le_one`,
  `Connected.degree_le_two_of_adj_degree_eq_one`,
  `Connected.exists_adj_adj_degree_le_three`,
  `Connected.exists_adj_adj_degree_one_two_two_or_three`,
  `Connected.normLapGapFromOne_le_half`.

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`), Section 3.1
(``, lines 247–523):
- Lines 308, 328, 521 (`P₄` and `P₅` spectral gap bounds):
  `normLapGapFromOne_pathGraph_four_le_half`,
  `normLapGapFromOne_pathGraph_five`.
- Equation `\eqref{eq:important}` (lines 256–258):
  `Connected.quarter_mul_normLapGapDen_lt_normLapGapNum`.
- Lemma 7 (``, lines 260–267):
  `Connected.exists_mem_neighborFinset_degree_le_three`.
- Lemma 8 (`` and `\eqref{eq:repeat-key}`, lines 271–291):
  `Connected.symmDiff_neighborFinset_nonempty_of_half_lt`,
  `Connected.half_lt_sum_symmDiff_neighborFinset`,
  `Connected.symmDiff_nonempty_and_half_lt_sum_of_half_lt`.
- Lemma 9 (``, lines 293–332):
  `Connected.not_exists_adj_adj_of_degree_eq_one`,
  `Connected.not_adj_adj_of_degree_le_two`.
- Lemma 10 (``, lines 336–459):
  `Connected.not_adj_adj_of_two_le_degree_le_three`.
- Filtered neighborhoods (lines 461–466) and Lemma 11 (``, lines 468–488):
  `neighborFinsetDegTwoThree`, `neighborFinsetDegGeFour`,
  `neighborFinsetDegTwo`,
  `Connected.card_neighborFinsetDegTwoThree_le_one`.
- Lemma 12 (``, lines 490–501):
  `Connected.degree_le_two_of_adj_degree_eq_one`.
- Lemma 13 (``, lines 503–511):
  `Connected.exists_adj_adj_degree_le_three`.
- Lemma 14 (``, lines 513–518):
  `Connected.exists_adj_adj_degree_one_two_two_or_three`.
- Theorem 6 (``, lines 249–254 and 520–522):
  `Connected.normLapGapFromOne_le_half`.

## Implementation notes

- In Lemma 8 (``, lines 271–275), "Given two vertices `u` and `v`" denotes
  distinct vertices (`u ≠ v`).
- In Lemma 10 (``, lines 336–337), Lemma 13 (``,
  lines 503–505), and Lemma 14 (``, lines 513–515), "three vertices `u ~ v ~ w`"
  denotes three distinct vertices (`u ≠ w`, with `u ≠ v` and `v ≠ w` automatic from irreflexivity).
- In Case 2 of Lemma 9 (``, line 328), `\eqref{eq:repeat-key}` applied to
  `N(u) ∆ N(w) = {u₁, w₁}` forces at least one of `u₁, w₁` to have degree `1`; if both have
  degree `1`, the graph is `P₅` (`normLapGapFromOne_pathGraph_five`), while if only one has
  degree `1`, the `2`-path `(u₁, u, v)` or `(w₁, w, v)` reduces to Case 1 (`P₄`).
- In Case 3 of Lemma 10 (``, line 386), if the two degree-`2` vertices in
  `N(u) ∆ N(w)` consist of `u₁ ∈ N(u) \ N(w)` and `w₁ ∈ N(w) \ N(u)` (while the remaining neighbor
  of `w` has degree `3`), `u₁ ~ u ~ v` reduces to Case 2 (`(2, 2, 3)`); similarly, in Case 5
  (line 431), a degree-`2` vertex `x ∈ N(u) ∆ N(w)` reduces to Case 3 via `x ~ u ~ v` or
  `x ~ w ~ v`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2110_08751

open SimpleGraph

/-! ### 1. Spectral Gap Bounds for `pathGraph 4` and `pathGraph 5` -/

section PathGraphBounds

private lemma neighborFinset_pathGraph_four_zero : (pathGraph 4).neighborFinset 0 = {1} := by
  ext i; fin_cases i <;> simp [mem_neighborFinset, pathGraph_adj]
private lemma neighborFinset_pathGraph_four_one : (pathGraph 4).neighborFinset 1 = {0, 2} := by
  ext i; fin_cases i <;> simp [mem_neighborFinset, pathGraph_adj]
private lemma neighborFinset_pathGraph_four_two : (pathGraph 4).neighborFinset 2 = {1, 3} := by
  ext i; fin_cases i <;> simp [mem_neighborFinset, pathGraph_adj]
private lemma neighborFinset_pathGraph_four_three : (pathGraph 4).neighborFinset 3 = {2} := by
  ext i; fin_cases i <;> simp [mem_neighborFinset, pathGraph_adj]

/-- For the `4`-vertex path `P₄ = pathGraph 4` (which is isomorphic to the `1`-book graph), the
normalized Laplacian spectral gap from `1` is at most `1 / 2`. -/
theorem normLapGapFromOne_pathGraph_four_le_half :
    normLapGapFromOne (pathGraph 4) ≤ 1 / 2 := by
  let f : Fin 4 → ℝ := ![2, 1, -1, -2]
  have hf : f ≠ 0 := fun h ↦ by have h0 := congr_fun h 0; norm_num [f] at h0
  have hleast := Connected.isLeast_normLapGapRayleigh (connected_pathGraph_add_one 3)
    (by simp : 3 ≤ Fintype.card (Fin 4))
  have hsq : normLapGapFromOne (pathGraph 4) ^ 2 ≤ normLapGapRayleigh (pathGraph 4) f :=
    hleast.2 ⟨f, hf, rfl⟩
  have hd0 : (pathGraph 4).degree 0 = 1 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_pathGraph_four_zero]; rfl
  have hd1 : (pathGraph 4).degree 1 = 2 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_pathGraph_four_one]; rfl
  have hd2 : (pathGraph 4).degree 2 = 2 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_pathGraph_four_two]; rfl
  have hd3 : (pathGraph 4).degree 3 = 1 := by
    rw [← card_neighborFinset_eq_degree, neighborFinset_pathGraph_four_three]; rfl
  have hnum : normLapGapNum (pathGraph 4) f = 3 := by
    rw [normLapGapNum_apply (pathGraph 4), Fin.sum_univ_four,
      neighborFinset_pathGraph_four_zero, neighborFinset_pathGraph_four_one,
      neighborFinset_pathGraph_four_two, neighborFinset_pathGraph_four_three, hd0, hd1, hd2, hd3]
    norm_num [f]
  have hden : normLapGapDen (pathGraph 4) f = 12 := by
    rw [normLapGapDen_apply (pathGraph 4), Fin.sum_univ_four, hd0, hd1, hd2, hd3]
    norm_num [f]
  rw [normLapGapRayleigh_apply, hnum, hden] at hsq
  nlinarith [normLapGapFromOne_nonneg (pathGraph 4)]

private lemma neighborFinset_pathGraph_five_zero : (pathGraph 5).neighborFinset 0 = {1} := by
  ext i; fin_cases i <;> simp [mem_neighborFinset, pathGraph_adj]
private lemma neighborFinset_pathGraph_five_one : (pathGraph 5).neighborFinset 1 = {0, 2} := by
  ext i; fin_cases i <;> simp [mem_neighborFinset, pathGraph_adj]
private lemma neighborFinset_pathGraph_five_two : (pathGraph 5).neighborFinset 2 = {1, 3} := by
  ext i; fin_cases i <;> simp [mem_neighborFinset, pathGraph_adj]
private lemma neighborFinset_pathGraph_five_three : (pathGraph 5).neighborFinset 3 = {2, 4} := by
  ext i; fin_cases i <;> simp [mem_neighborFinset, pathGraph_adj]
private lemma neighborFinset_pathGraph_five_four : (pathGraph 5).neighborFinset 4 = {3} := by
  ext i; fin_cases i <;> simp [mem_neighborFinset, pathGraph_adj]

/-- For the `5`-vertex path `P₅ = pathGraph 5`, `1` is a normalized Laplacian eigenvalue (witnessed
by `![1, 0, -1, 0, 1]`), so `(pathGraph 5).normLapGapFromOne = 0`. -/
theorem normLapGapFromOne_pathGraph_five :
    normLapGapFromOne (pathGraph 5) = 0 := by
  let f : Fin 5 → ℝ := ![1, 0, -1, 0, 1]
  have hf : f ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0
    norm_num [f] at h0
  have hleast := Connected.isLeast_normLapGapRayleigh (connected_pathGraph_add_one 4)
    (by simp : 3 ≤ Fintype.card (Fin 5))
  have hsq : normLapGapFromOne (pathGraph 5) ^ 2 ≤ normLapGapRayleigh (pathGraph 5) f :=
    hleast.2 ⟨f, hf, rfl⟩
  have hnum : normLapGapNum (pathGraph 5) f = 0 := by
    rw [normLapGapNum_apply (pathGraph 5)]
    simp only [Fin.sum_univ_five, neighborFinset_pathGraph_five_zero,
      neighborFinset_pathGraph_five_one, neighborFinset_pathGraph_five_two,
      neighborFinset_pathGraph_five_three, neighborFinset_pathGraph_five_four]
    norm_num [f]
  rw [normLapGapRayleigh_apply, hnum, zero_div] at hsq
  nlinarith [normLapGapFromOne_nonneg (pathGraph 5)]

/-- The `5`-vertex path `P₅ = pathGraph 5` has normalized Laplacian spectral gap strictly less than
`1 / 2`. -/
theorem normLapGapFromOne_pathGraph_five_lt_half :
    normLapGapFromOne (pathGraph 5) < 1 / 2 := by
  rw [normLapGapFromOne_pathGraph_five]
  norm_num

end PathGraphBounds

/-! ### 2. Strict Rayleigh Inequality, Degree-`≤ 3` Neighbors, and Key Symmetric-Difference Bound -/

section KeyInequalities

variable {V : Type*} [Fintype V]

private lemma connected_degree_pos_of_three_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (v : V) :
    0 < G.degree v := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩

/-- If `G` is a connected graph on `3 ≤ Fintype.card V` vertices with
`1 / 2 < normLapGapFromOne G`, then `(1 / 4) * normLapGapDen G f < normLapGapNum G f` for every
nonzero function `f : V → ℝ`. -/
theorem Connected.quarter_mul_normLapGapDen_lt_normLapGapNum {G : SimpleGraph V}
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {f : V → ℝ} (hf : f ≠ 0) :
    (1 / 4 : ℝ) * (normLapGapDen G) f < (normLapGapNum G) f := by
  have h := (mul_normLapGapDen_lt_normLapGapNum hG) (by omega) (c := 1 / 2) (by norm_num) hε hf
  norm_num at h
  exact h

/-- In a connected graph `G` on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
every vertex `v` has a neighbor `w ∈ G.neighborFinset v` of degree `G.degree w ≤ 3`. -/
theorem Connected.exists_mem_neighborFinset_degree_le_three {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) (v : V) :
    ∃ w ∈ G.neighborFinset v, G.degree w ≤ 3 := by
  let _ := Classical.decEq V
  let f : V → ℝ := Pi.single v 1
  have hf : f ≠ 0 := fun h ↦ by
    have hv := congr_fun h v
    simp [f] at hv
  have hlt := (Connected.quarter_mul_normLapGapDen_lt_normLapGapNum hG) hN hε hf
  rw [(normLapGapDen_single_one G) v, (normLapGapNum_single_one G) v] at hlt
  by_contra! hall
  have hle : ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)⁻¹ ≤ (1 / 4 : ℝ) * G.degree v := by
    calc ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)⁻¹
        ≤ ∑ _w ∈ G.neighborFinset v, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hw4 : (4 : ℝ) ≤ G.degree w := by exact_mod_cast (hall w hw)
          rw [one_div]
          exact inv_anti₀ (by norm_num) hw4
      _ = (1 / 4 : ℝ) * G.degree v := by
          rw [Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
          ring
  linarith

/-- If `G` is connected on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
`u ≠ v`, and `u` and `v` share a common neighbor, then
`symmDiff (G.neighborFinset u) (G.neighborFinset v)` is nonempty. -/
theorem Connected.symmDiff_neighborFinset_nonempty_of_half_lt [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) {u v : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) :
    (symmDiff (G.neighborFinset u) (G.neighborFinset v)).Nonempty := by
  have hlt := two_mul_sq_lt_sum_symmDiff_of_lt_normLapGapFromOne
    (connected_degree_pos_of_three_le hG hN) (c := 1 / 2) (by norm_num) hε huv hinter
  refine Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ ?_
  rw [hemp, Finset.sum_empty] at hlt
  norm_num at hlt

/-- If `G` is connected on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
`u ≠ v`, and `(G.neighborFinset u ∩ G.neighborFinset v).Nonempty`, then
`1 / 2 < ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), ((G.degree w : ℝ)⁻¹ - 1 / 4)`. -/
theorem Connected.half_lt_sum_symmDiff_neighborFinset [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) {u v : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) :
    (1 / 2 : ℝ) <
      ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
        ((G.degree w : ℝ)⁻¹ - 1 / 4) := by
  have h := two_mul_sq_lt_sum_symmDiff_of_lt_normLapGapFromOne
    (connected_degree_pos_of_three_le hG hN) (c := 1 / 2) (by norm_num) hε huv hinter
  norm_num at h ⊢
  exact h

/-- Under `G.Connected`, `3 ≤ Fintype.card V`, `1 / 2 < normLapGapFromOne G`, `u ≠ v`, and
`(G.neighborFinset u ∩ G.neighborFinset v).Nonempty`, the symmetric difference
`symmDiff (G.neighborFinset u) (G.neighborFinset v)` is nonempty and satisfies
`1 / 2 < ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), ((deg w)⁻¹ - 1 / 4)`. -/
theorem Connected.symmDiff_nonempty_and_half_lt_sum_of_half_lt [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) {u v : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) :
    (symmDiff (G.neighborFinset u) (G.neighborFinset v)).Nonempty ∧
      (1 / 2 : ℝ) <
        ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
          ((G.degree w : ℝ)⁻¹ - 1 / 4) :=
  ⟨(Connected.symmDiff_neighborFinset_nonempty_of_half_lt hG) hN hε huv hinter,
    (Connected.half_lt_sum_symmDiff_neighborFinset hG) hN hε huv hinter⟩

end KeyInequalities

/-! ### 3. Exclusion of Low-Degree `2`-Paths (`lemma:easycase` and `lemma:elementary-1`) -/

section LowDegreePaths

variable {V : Type*} [Fintype V]

private lemma neighborFinset_eq_singleton_of_degree_eq_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (hdu : G.degree u = 1) (hadj : G.Adj u v) :
    G.neighborFinset u = {v} := by
  let _ := Classical.decEq V
  refine (Finset.card_eq_one.mp (by rwa [G.card_neighborFinset_eq_degree])).elim fun z hz ↦ ?_
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
  rw [hz, Finset.mem_singleton] at hv
  exact hv ▸ hz

private lemma card_sdiff_singleton_neighborFinset [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    #(G.neighborFinset u \ {v}) = G.degree u - 1 := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
    (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset u v).mpr hadj)),
    Finset.card_singleton, G.card_neighborFinset_eq_degree]

private lemma symmDiff_neighborFinset_of_degree_eq_one [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V}
    (hdu : G.degree u = 1) (huv : G.Adj u v) (hvw : G.Adj v w) :
    symmDiff (G.neighborFinset u) (G.neighborFinset w) = G.neighborFinset w \ {v} := by
  rw [neighborFinset_eq_singleton_of_degree_eq_one hdu huv]
  ext z
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_sdiff]
  exact ⟨fun h ↦ h.elim (fun ⟨hz, hnot⟩ ↦ absurd (hz ▸ (G.mem_neighborFinset w v).mpr
    hvw.symm) hnot) id, Or.inr⟩

private lemma card_symmDiff_neighborFinset_add_two_le [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V}
    (hint : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty) :
    #(symmDiff (G.neighborFinset u) (G.neighborFinset w)) + 2 ≤ G.degree u + G.degree w := by
  have h1 : 1 ≤ #(G.neighborFinset u ∩ G.neighborFinset w) := Finset.card_pos.mpr hint
  have hA : #(G.neighborFinset u) = #(G.neighborFinset u \ G.neighborFinset w) +
      #(G.neighborFinset u ∩ G.neighborFinset w) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
  have hB : #(G.neighborFinset w) = #(G.neighborFinset w \ G.neighborFinset u) +
      #(G.neighborFinset u ∩ G.neighborFinset w) := by
    rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hS : #(symmDiff (G.neighborFinset u) (G.neighborFinset w)) =
      #(G.neighborFinset u \ G.neighborFinset w) + #(G.neighborFinset w \ G.neighborFinset u) := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [G.card_neighborFinset_eq_degree] at hA hB
  omega

private lemma two_le_degree_of_adj_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w) :
    2 ≤ G.degree v := by
  let _ := Classical.decEq V
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_pair huw]
  refine Finset.card_le_card fun z hz ↦ ?_
  rcases Finset.mem_insert.mp hz with hzu | hz'
  · exact hzu ▸ (G.mem_neighborFinset v u).mpr huv.symm
  · exact (Finset.mem_singleton.mp hz') ▸ (G.mem_neighborFinset v w).mpr hvw

private lemma neighborFinset_eq_pair_of_degree_eq_two [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u w : V}
    (hdv : G.degree v = 2) (huv : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w) :
    G.neighborFinset v = {u, w} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · rcases Finset.mem_insert.mp hx with hxu | hx'
    · exact hxu ▸ (G.mem_neighborFinset v u).mpr huv
    · exact (Finset.mem_singleton.mp hx') ▸ (G.mem_neighborFinset v w).mpr hvw
  · rw [G.card_neighborFinset_eq_degree, hdv, Finset.card_pair huw]

private lemma exists_other_neighbor_of_degree_eq_two [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (hdu : G.degree u = 2) (hadj : G.Adj u v) :
    ∃ x : V, x ≠ v ∧ G.Adj u x ∧ G.neighborFinset u = {v, x} := by
  have hcard : #(G.neighborFinset u \ {v}) = 1 := by
    rw [card_sdiff_singleton_neighborFinset hadj, hdu]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hx_mem : x ∈ G.neighborFinset u \ {v} := hx ▸ Finset.mem_singleton_self x
  have hxv : x ≠ v := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hx_mem).2
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hx_mem).1
  exact ⟨x, hxv, hux, neighborFinset_eq_pair_of_degree_eq_two hdu hadj hux hxv.symm⟩

private lemma exists_third_neighbor_of_degree_eq_three [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v u w : V}
    (hdv : G.degree v = 3) (huv : G.Adj v u) (hvw : G.Adj v w) (huw : u ≠ w) :
    ∃ x : V, x ≠ u ∧ x ≠ w ∧ G.Adj v x ∧ G.neighborFinset v = {u, w, x} := by
  have hsub : ({u, w} : Finset V) ⊆ G.neighborFinset v := fun z hz ↦ by
    rcases Finset.mem_insert.mp hz with hzu | hz'
    · exact hzu ▸ (G.mem_neighborFinset v u).mpr huv
    · exact (Finset.mem_singleton.mp hz') ▸ (G.mem_neighborFinset v w).mpr hvw
  have hcard : #(G.neighborFinset v \ {u, w}) = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair huw,
      G.card_neighborFinset_eq_degree, hdv]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hx_mem : x ∈ G.neighborFinset v \ {u, w} := hx ▸ Finset.mem_singleton_self x
  have hx_not : x ∉ ({u, w} : Finset V) := (Finset.mem_sdiff.mp hx_mem).2
  have hxu : x ≠ u := fun h ↦ hx_not (by simp [h])
  have hxw : x ≠ w := fun h ↦ hx_not (by simp [h])
  have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp (Finset.mem_sdiff.mp hx_mem).1
  refine ⟨x, hxu, hxw, hvx, (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm⟩
  · rcases Finset.mem_insert.mp hz with hzu | hz'
    · exact hzu ▸ (G.mem_neighborFinset v u).mpr huv
    · rcases Finset.mem_insert.mp hz' with hzw | hz''
      · exact hzw ▸ (G.mem_neighborFinset v w).mpr hvw
      · exact (Finset.mem_singleton.mp hz'') ▸ (G.mem_neighborFinset v x).mpr hvx
  · rw [G.card_neighborFinset_eq_degree, hdv,
      Finset.card_insert_of_notMem (by simp [huw, hxu.symm]), Finset.card_pair hxw.symm]

private lemma eq_univ_of_closed_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {S : Finset V} (hne : S.Nonempty)
    (hclosed : ∀ s ∈ S, G.neighborFinset s ⊆ S) :
    S = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun y ↦ ?_
  obtain ⟨s₀, hs₀⟩ := hne
  obtain ⟨p⟩ := hG.preconnected s₀ y
  induction p with
  | nil => exact hs₀
  | @cons a b _ hadj _ ih => exact ih (hclosed a hs₀ ((G.mem_neighborFinset a b).mpr hadj))

private lemma exists_deg_one_mem_symmDiff_of_card_le_two [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) {u v : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)
    (hcard : #(symmDiff (G.neighborFinset u) (G.neighborFinset v)) ≤ 2) :
    ∃ z ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), G.degree z = 1 := by
  have hlt := (Connected.half_lt_sum_symmDiff_neighborFinset hG) hN hε huv hinter
  by_contra! hall
  have hsum : ∑ z ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
      ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ 1 / 2 := by
    calc ∑ z ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), ((G.degree z : ℝ)⁻¹ - 1 / 4)
        ≤ ∑ _z ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hpos := connected_degree_pos_of_three_le hG hN z
          have hne1 := hall z hz
          have h2 : (2 : ℝ) ≤ G.degree z := by exact_mod_cast (show 2 ≤ G.degree z by omega)
          have hinv : (G.degree z : ℝ)⁻¹ ≤ 1 / 2 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) h2
          linarith
      _ = (#(symmDiff (G.neighborFinset u) (G.neighborFinset v)) : ℝ) * (1 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 2 := by
          have hc : (#(symmDiff (G.neighborFinset u) (G.neighborFinset v)) : ℝ) ≤ 2 := by
            exact_mod_cast hcard
          linarith
  linarith

/-- In a connected graph `G` on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
two distinct vertices `u ≠ w` of degree `1` have no common neighbor. -/
theorem Connected.not_exists_adj_adj_of_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u w : V} (hdu : G.degree u = 1) (hdw : G.degree w = 1) (huw : u ≠ w) :
    ¬ ∃ v : V, G.Adj u v ∧ G.Adj v w := by
  let _ := Classical.decEq V
  rintro ⟨v, huv, hvw⟩
  have hnu := neighborFinset_eq_singleton_of_degree_eq_one hdu huv
  have hnw := neighborFinset_eq_singleton_of_degree_eq_one hdw hvw.symm
  have hinter : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty := by rw [hnu, hnw]; simp
  have hne := (Connected.symmDiff_neighborFinset_nonempty_of_half_lt hG) hN hε huw hinter
  rw [hnu, hnw, symmDiff_self] at hne
  exact Finset.not_nonempty_empty hne

private lemma not_adj_adj_deg_one_two_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu : G.degree u = 1) (hdv : G.degree v = 2) (hdw : G.degree w = 2) :
    False := by
  let _ := Classical.decEq V
  have hnu := neighborFinset_eq_singleton_of_degree_eq_one hdu huv
  have hnv := neighborFinset_eq_pair_of_degree_eq_two hdv huv.symm hvw huw
  obtain ⟨w₁, hw₁v, hww₁, hnw⟩ := exists_other_neighbor_of_degree_eq_two hdw hvw.symm
  have hinter : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv,
      (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
  have hsd : symmDiff (G.neighborFinset u) (G.neighborFinset w) = {w₁} := by
    rw [symmDiff_neighborFinset_of_degree_eq_one hdu huv hvw, hnw]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hnv⟩ ↦ h.resolve_left hnv, fun h ↦ ⟨Or.inr h, h ▸ hw₁v⟩⟩
  obtain ⟨z, hz, hdz⟩ := exists_deg_one_mem_symmDiff_of_card_le_two hG hN hε huw hinter
    (by rw [hsd, Finset.card_singleton]; decide)
  have hzw₁ : z = w₁ := Finset.mem_singleton.mp (hsd ▸ hz)
  have hdw₁ : G.degree w₁ = 1 := hzw₁ ▸ hdz
  have hnw₁ := neighborFinset_eq_singleton_of_degree_eq_one hdw₁ hww₁.symm
  set S : Finset V := {u, v, w, w₁}
  have hS_univ : S = Finset.univ := by
    refine eq_univ_of_closed_adj hG ⟨u, by simp [S]⟩ fun s hs x hx ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (Finset.mem_singleton.mp (hnu ▸ hx)))
    · rcases Finset.mem_insert.mp (hnv ▸ hx) with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp hx')))
    · rcases Finset.mem_insert.mp (hnw ▸ hx) with rfl | hx'
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hx')))
    · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp (hnw₁ ▸ hx))))
  have huw₁_ne : u ≠ w₁ := fun h ↦ by
    have hm : w ∈ G.neighborFinset u := (G.mem_neighborFinset u w).mpr (h ▸ hww₁.symm)
    exact hvw.ne.symm (Finset.mem_singleton.mp (hnu ▸ hm))
  have hcard4 : Fintype.card V = 4 := by
    rw [← Finset.card_univ, ← hS_univ]
    rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw, huw₁_ne]),
      Finset.card_insert_of_notMem (by simp [hvw.ne, hw₁v.symm]),
      Finset.card_pair hww₁.ne]
  have hdeg_le : ∀ x : V, G.degree x ≤ 2 := fun x ↦ by
    have hx : x ∈ S := hS_univ.symm ▸ Finset.mem_univ x
    rcases Finset.mem_insert.mp hx with rfl | hx₁
    · omega
    · rcases Finset.mem_insert.mp hx₁ with rfl | hx₂
      · omega
      · rcases Finset.mem_insert.mp hx₂ with rfl | hx₃
        · omega
        · rw [Finset.mem_singleton.mp hx₃]; omega
  obtain ⟨e⟩ := (Connected.nonempty_iso_pathGraph_of_forall_degree_le_two hG) hdeg_le ⟨u, hdu⟩
  rw [hcard4] at e
  have hle4 : normLapGapFromOne G ≤ 1 / 2 := by
    rw [Iso.normLapGapFromOne_eq e]
    exact normLapGapFromOne_pathGraph_four_le_half
  linarith

/-- In a connected graph `G` on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
there do not exist vertices `u ~ v ~ w` with `u ≠ w` and `1 ≤ deg u ≤ 2`, `1 ≤ deg v ≤ 2`,
`1 ≤ deg w ≤ 2`. -/
theorem Connected.not_adj_adj_of_degree_le_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu1 : 1 ≤ G.degree u) (hdu2 : G.degree u ≤ 2)
    (hdv1 : 1 ≤ G.degree v) (hdv2 : G.degree v ≤ 2)
    (hdw1 : 1 ≤ G.degree w) (hdw2 : G.degree w ≤ 2) :
    False := by
  let _ := Classical.decEq V
  have hdv_ge := two_le_degree_of_adj_adj huw huv hvw
  have hdv : G.degree v = 2 := by omega
  rcases (show G.degree u = 1 ∨ G.degree u = 2 by omega) with hdu | hdu <;>
    rcases (show G.degree w = 1 ∨ G.degree w = 2 by omega) with hdw | hdw
  · exact (Connected.not_exists_adj_adj_of_degree_eq_one hG) hN hε hdu hdw huw ⟨v, huv, hvw⟩
  · exact not_adj_adj_deg_one_two_two hG hN hε huw huv hvw hdu hdv hdw
  · exact not_adj_adj_deg_one_two_two hG hN hε huw.symm hvw.symm huv.symm hdw hdv hdu
  · obtain ⟨u₁, hu₁v, huu₁, hnu⟩ := exists_other_neighbor_of_degree_eq_two hdu huv
    obtain ⟨w₁, hw₁v, hww₁, hnw⟩ := exists_other_neighbor_of_degree_eq_two hdw hvw.symm
    have hinter : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty :=
      ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv,
        (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
    have hsd_sub : symmDiff (G.neighborFinset u) (G.neighborFinset w) ⊆ {u₁, w₁} := by
      rw [hnu, hnw]
      intro z hz
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with ⟨ hzv | hzu₁, hnot⟩ | ⟨hzv | hzw₁, hnot⟩
      · exact absurd (Or.inl hzv) hnot
      · exact Or.inl hzu₁
      · exact absurd (Or.inl hzv) hnot
      · exact Or.inr hzw₁
    have hcard := (Finset.card_le_card hsd_sub).trans (Finset.card_insert_le u₁ {w₁})
    obtain ⟨z, hz, hdz⟩ := exists_deg_one_mem_symmDiff_of_card_le_two hG hN hε huw hinter hcard
    rcases Finset.mem_insert.mp (hsd_sub hz) with hzu₁ | hz'
    · exact not_adj_adj_deg_one_two_two hG hN hε hu₁v huu₁.symm huv (hzu₁ ▸ hdz) hdu hdv
    · have hzw₁ := Finset.mem_singleton.mp hz'
      exact not_adj_adj_deg_one_two_two hG hN hε hw₁v hww₁.symm hvw.symm (hzw₁ ▸ hdz) hdw hdv

private lemma not_deg_three_with_two_pendant_neighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w u₁ w₁ : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdv : G.degree v = 3) (huu₁ : G.Adj u u₁) (hdu₁ : G.degree u₁ = 1)
    (hww₁ : G.Adj w w₁) (hdw₁ : G.degree w₁ = 1) :
    False := by
  let _ := Classical.decEq V
  have hnu₁ := neighborFinset_eq_singleton_of_degree_eq_one hdu₁ huu₁.symm
  have hnw₁ := neighborFinset_eq_singleton_of_degree_eq_one hdw₁ hww₁.symm
  obtain ⟨v₁, hv₁u, hv₁w, _, hnv⟩ :=
    exists_third_neighbor_of_degree_eq_three hdv huv.symm hvw huw
  have hu₁v : u₁ ≠ v := fun h ↦ by subst h; omega
  have hw₁v : w₁ ≠ v := fun h ↦ by subst h; omega
  have hu₁w₁ : u₁ ≠ w₁ := fun h ↦ by
    have hm : w ∈ G.neighborFinset u₁ := h ▸ hnw₁ ▸ Finset.mem_singleton_self w
    exact huw (Finset.mem_singleton.mp (hnu₁ ▸ hm)).symm
  let f : V → ℝ := Pi.single v 1 - Pi.single u₁ 1 - Pi.single w₁ 1
  have hf : f ≠ 0 := fun h ↦ by
    have hv := congr_fun h v
    simp [f, hu₁v.symm, hw₁v.symm] at hv
  have hlt := (Connected.quarter_mul_normLapGapDen_lt_normLapGapNum hG) hN hε hf
  have hden : (normLapGapDen G) f = 5 := by
    rw [(normLapGapDen_apply G),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ v),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu₁v, Finset.mem_univ u₁⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu₁w₁.symm, Finset.mem_erase.mpr
        ⟨hw₁v, Finset.mem_univ w₁⟩⟩)]
    have hrest : ∑ z ∈ ((Finset.univ.erase v).erase u₁).erase w₁,
        (G.degree z : ℝ) * f z ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hzw₁ : z ≠ w₁ := (Finset.mem_erase.mp hz).1
      have hzu₁ : z ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hzv : z ≠ v :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2).1
      simp [f, hzv, hzu₁, hzw₁]
    rw [hrest, add_zero, hdv, hdu₁, hdw₁]
    simp [f, hu₁v, hu₁v.symm, hw₁v, hw₁v.symm, hu₁w₁, hu₁w₁.symm]
    norm_num
  have hsum_single : ∀ (a z : V),
      ∑ x ∈ G.neighborFinset z, (Pi.single a (1 : ℝ)) x =
        if z ∈ G.neighborFinset a then 1 else 0 := fun a z ↦ by
    have hcomm : a ∈ G.neighborFinset z ↔ z ∈ G.neighborFinset a := by
      simp [mem_neighborFinset, G.adj_comm]
    by_cases hza : z ∈ G.neighborFinset a
    · rw [Finset.sum_eq_single a (fun x _ hxa ↦ by simp [hxa])
        (fun hnot ↦ absurd (hcomm.mpr hza) hnot)]
      simp [hza]
    · rw [Finset.sum_eq_zero fun x hx ↦ by
        have hxa : x ≠ a := fun h ↦ hza (hcomm.mp (h ▸ hx)); simp [hxa]]
      simp [hza]
  have hnum : (normLapGapNum G) f = (G.degree v₁ : ℝ)⁻¹ := by
    rw [(normLapGapNum_apply G)]
    have hterm : ∀ z : V,
        (G.degree z : ℝ)⁻¹ * (∑ x ∈ G.neighborFinset z, f x) ^ 2 =
          if z = v₁ then (G.degree v₁ : ℝ)⁻¹ else 0 := fun z ↦ by
      have hfsum : ∑ x ∈ G.neighborFinset z, f x = if z = v₁ then 1 else 0 := by
        simp only [f, Pi.sub_apply, Finset.sum_sub_distrib, hsum_single, hnv, hnu₁, hnw₁,
          Finset.mem_insert, Finset.mem_singleton]
        by_cases hzu : z = u
        · subst hzu; simp [huw, hv₁u.symm]
        · by_cases hzw : z = w
          · subst hzw; simp [hzu, hv₁w.symm]
          · by_cases hzv₁ : z = v₁
            · subst hzv₁; simp [hzu, hzw]
            · simp [hzu, hzw, hzv₁]
      rw [hfsum]
      by_cases hzv₁ : z = v₁
      · subst hzv₁; simp
      · simp [hzv₁]
    simp_rw [hterm]
    simp
  have hdv₁_pos : (1 : ℝ) ≤ G.degree v₁ := by
    exact_mod_cast connected_degree_pos_of_three_le hG hN v₁
  have hinv_le : (G.degree v₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hdv₁_pos
  rw [hden, hnum] at hlt
  linarith

private lemma not_pendant_neighbor_of_deg_two_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w u₁ : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdv : G.degree v = 2) (hdw : 2 ≤ G.degree w)
    (huu₁ : G.Adj u u₁) (hdu₁ : G.degree u₁ = 1) :
    False := by
  let _ := Classical.decEq V
  have hnu₁ := neighborFinset_eq_singleton_of_degree_eq_one hdu₁ huu₁.symm
  have hnv := neighborFinset_eq_pair_of_degree_eq_two hdv huv.symm hvw huw
  have hu₁v : u₁ ≠ v := fun h ↦ by subst h; omega
  have hinter : (G.neighborFinset u₁ ∩ G.neighborFinset v).Nonempty := by
    rw [hnu₁, hnv]; exact ⟨u, by simp⟩
  have hsd : symmDiff (G.neighborFinset u₁) (G.neighborFinset v) = {w} := by
    rw [symmDiff_neighborFinset_of_degree_eq_one hdu₁ huu₁.symm huv, hnv]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hnu⟩ ↦ h.resolve_left hnu, fun h ↦ ⟨Or.inr h, h ▸ huw.symm⟩⟩
  obtain ⟨z, hz, hdz⟩ := exists_deg_one_mem_symmDiff_of_card_le_two hG hN hε hu₁v hinter
    (by rw [hsd, Finset.card_singleton]; decide)
  have hzw := Finset.mem_singleton.mp (hsd ▸ hz)
  have : G.degree w = 1 := hzw ▸ hdz
  omega

private lemma not_pendant_neighbor_of_deg_three_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w w₁ : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu2 : 2 ≤ G.degree u) (hdu3 : G.degree u ≤ 3) (hdv : G.degree v = 3)
    (hww₁ : G.Adj w w₁) (hdw₁ : G.degree w₁ = 1) :
    False := by
  let _ := Classical.decEq V
  have hnw₁ := neighborFinset_eq_singleton_of_degree_eq_one hdw₁ hww₁.symm
  have hw₁v : w₁ ≠ v := fun h ↦ by subst h; omega
  have hinter₁ : (G.neighborFinset w₁ ∩ G.neighborFinset v).Nonempty :=
    ⟨w, Finset.mem_inter.mpr ⟨by simp [hnw₁], (G.mem_neighborFinset v w).mpr hvw⟩⟩
  have hsd₁ := symmDiff_neighborFinset_of_degree_eq_one hdw₁ hww₁.symm hvw.symm
  have hcard₁ : #(symmDiff (G.neighborFinset w₁) (G.neighborFinset v)) ≤ 2 := by
    rw [hsd₁, card_sdiff_singleton_neighborFinset hvw, hdv]
  obtain ⟨v₁, hv₁_mem, hdv₁⟩ :=
    exists_deg_one_mem_symmDiff_of_card_le_two hG hN hε hw₁v hinter₁ hcard₁
  rw [hsd₁, Finset.mem_sdiff] at hv₁_mem
  have hvv₁ : G.Adj v v₁ := (G.mem_neighborFinset v v₁).mp hv₁_mem.1
  have hnv₁ := neighborFinset_eq_singleton_of_degree_eq_one hdv₁ hvv₁.symm
  have hv₁u : v₁ ≠ u := fun h ↦ by subst h; omega
  have hinter₂ : (G.neighborFinset v₁ ∩ G.neighborFinset u).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨by simp [hnv₁], (G.mem_neighborFinset u v).mpr huv⟩⟩
  have hsd₂ := symmDiff_neighborFinset_of_degree_eq_one hdv₁ hvv₁.symm huv.symm
  have hcard₂ : #(symmDiff (G.neighborFinset v₁) (G.neighborFinset u)) ≤ 2 := by
    rw [hsd₂, card_sdiff_singleton_neighborFinset huv]; omega
  obtain ⟨u₁, hu₁_mem, hdu₁⟩ :=
    exists_deg_one_mem_symmDiff_of_card_le_two hG hN hε hv₁u hinter₂ hcard₂
  rw [hsd₂, Finset.mem_sdiff] at hu₁_mem
  exact not_deg_three_with_two_pendant_neighbors hG hN hε huw huv hvw hdv
    ((G.mem_neighborFinset u u₁).mp hu₁_mem.1) hdu₁ hww₁ hdw₁

private lemma two_le_card_deg_two_symmDiff_of_no_deg_one [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) {u w : V} (huw : u ≠ w)
    (hint : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty)
    (hdu : G.degree u ≤ 3) (hdw : G.degree w ≤ 3)
    (hno1 : ∀ z ∈ symmDiff (G.neighborFinset u) (G.neighborFinset w), 2 ≤ G.degree z) :
    2 ≤ #((symmDiff (G.neighborFinset u) (G.neighborFinset w)).filter
      fun z ↦ G.degree z = 2) := by
  have hlt := (Connected.half_lt_sum_symmDiff_neighborFinset hG) hN hε huw hint
  have hc_sd := card_symmDiff_neighborFinset_add_two_le hint
  set S := symmDiff (G.neighborFinset u) (G.neighborFinset w)
  have hS_card : #S ≤ 4 := by omega
  by_contra! hc
  have hle1 : #(S.filter fun z ↦ G.degree z = 2) ≤ 1 := by omega
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun z ↦ G.degree z = 2)
    (fun z ↦ (G.degree z : ℝ)⁻¹ - 1 / 4)).symm
  have hcard_split := Finset.card_filter_add_card_filter_not (s := S) (fun z ↦ G.degree z = 2)
  have hsum2 : ∑ z ∈ S.filter (fun z ↦ G.degree z = 2), ((G.degree z : ℝ)⁻¹ - 1 / 4) =
      (#(S.filter fun z ↦ G.degree z = 2) : ℝ) * (1 / 4) := by
    calc ∑ z ∈ S.filter (fun z ↦ G.degree z = 2), ((G.degree z : ℝ)⁻¹ - 1 / 4)
        = ∑ _z ∈ S.filter (fun z ↦ G.degree z = 2), (1 / 4 : ℝ) :=
          Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]; norm_num
      _ = (#(S.filter fun z ↦ G.degree z = 2) : ℝ) * (1 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hsum3 : ∑ z ∈ S.filter (fun z ↦ ¬ G.degree z = 2), ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤
      (#(S.filter fun z ↦ ¬ G.degree z = 2) : ℝ) * (1 / 12) := by
    calc ∑ z ∈ S.filter (fun z ↦ ¬ G.degree z = 2), ((G.degree z : ℝ)⁻¹ - 1 / 4)
        ≤ ∑ _z ∈ S.filter (fun z ↦ ¬ G.degree z = 2), (1 / 12 : ℝ) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          have hz_ge2 := hno1 z (Finset.mem_filter.mp hz).1
          have hz_ne2 := (Finset.mem_filter.mp hz).2
          have hz3 : (3 : ℝ) ≤ G.degree z := by exact_mod_cast (show 3 ≤ G.degree z by omega)
          have hinv : (G.degree z : ℝ)⁻¹ ≤ 1 / 3 := by
            rw [one_div]; exact inv_anti₀ (by norm_num) hz3
          linarith
      _ = (#(S.filter fun z ↦ ¬ G.degree z = 2) : ℝ) * (1 / 12) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc2 : (#(S.filter fun z ↦ G.degree z = 2) : ℝ) ≤ 1 := by exact_mod_cast hle1
  have hc_tot : (#(S.filter fun z ↦ G.degree z = 2) : ℝ) +
      (#(S.filter fun z ↦ ¬ G.degree z = 2) : ℝ) ≤ 4 := by
    exact_mod_cast (hcard_split.trans_le hS_card)
  rw [hsplit, hsum2] at hlt
  linarith

private lemma not_adj_adj_deg_two_three_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu : G.degree u = 2) (hdv : G.degree v = 3) (hdw : G.degree w = 2) :
    False := by
  let _ := Classical.decEq V
  have hint : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv,
      (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
  have hcard : #(symmDiff (G.neighborFinset u) (G.neighborFinset w)) ≤ 2 := by
    have := card_symmDiff_neighborFinset_add_two_le hint; omega
  obtain ⟨z, hz, hdz⟩ := exists_deg_one_mem_symmDiff_of_card_le_two hG hN hε huw hint hcard
  rcases Finset.mem_symmDiff.mp hz with ⟨hzu, _⟩ | ⟨hzw, _⟩
  · exact not_pendant_neighbor_of_deg_three_adj hG hN hε huw.symm hvw.symm huv.symm
      (by omega) (by omega) hdv ((G.mem_neighborFinset u z).mp hzu) hdz
  · exact not_pendant_neighbor_of_deg_three_adj hG hN hε huw huv hvw
      (by omega) (by omega) hdv ((G.mem_neighborFinset w z).mp hzw) hdz

private lemma two_le_card_deg_two_of_adj_adj [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) {u v w : V} (huw : u ≠ w)
    (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu2 : 2 ≤ G.degree u) (hdu3 : G.degree u ≤ 3)
    (hdv2 : 2 ≤ G.degree v) (hdv3 : G.degree v ≤ 3)
    (hdw2 : 2 ≤ G.degree w) (hdw3 : G.degree w ≤ 3) :
    2 ≤ #((symmDiff (G.neighborFinset u) (G.neighborFinset w)).filter
      fun z ↦ G.degree z = 2) := by
  have hint : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u v).mpr huv,
      (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
  refine two_le_card_deg_two_symmDiff_of_no_deg_one hG hN hε huw hint hdu3 hdw3 fun z hz ↦ ?_
  have hpos := connected_degree_pos_of_three_le hG hN z
  by_contra! hz1
  have hdz : G.degree z = 1 := by omega
  rcases (show G.degree v = 2 ∨ G.degree v = 3 by omega) with hdv | hdv
  · rcases Finset.mem_symmDiff.mp hz with ⟨hzu, _⟩ | ⟨hzw, _⟩
    · exact not_pendant_neighbor_of_deg_two_adj hG hN hε huw huv hvw hdv hdw2
        ((G.mem_neighborFinset u z).mp hzu) hdz
    · exact not_pendant_neighbor_of_deg_two_adj hG hN hε huw.symm hvw.symm huv.symm hdv hdu2
        ((G.mem_neighborFinset w z).mp hzw) hdz
  · rcases Finset.mem_symmDiff.mp hz with ⟨hzu, _⟩ | ⟨hzw, _⟩
    · exact not_pendant_neighbor_of_deg_three_adj hG hN hε huw.symm hvw.symm huv.symm
        hdw2 hdw3 hdv ((G.mem_neighborFinset u z).mp hzu) hdz
    · exact not_pendant_neighbor_of_deg_three_adj hG hN hε huw huv hvw
        hdu2 hdu3 hdv ((G.mem_neighborFinset w z).mp hzw) hdz

private lemma not_adj_adj_deg_two_two_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu : G.degree u = 2) (hdv : G.degree v = 2) (hdw : G.degree w = 3) :
    False := by
  let _ := Classical.decEq V
  have h2 := two_le_card_deg_two_of_adj_adj hG hN hε huw huv hvw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set F := (symmDiff (G.neighborFinset u) (G.neighborFinset w)).filter fun z ↦ G.degree z = 2
  have hex_w : ∃ x ∈ G.neighborFinset w \ G.neighborFinset u, G.degree x = 2 := by
    by_contra! hnot_w
    have hsub : F ⊆ G.neighborFinset u \ {v} := fun z hz ↦ by
      obtain ⟨hz_sd, hdz⟩ := Finset.mem_filter.mp hz
      rcases Finset.mem_symmDiff.mp hz_sd with ⟨hzu, hznw⟩ | ⟨hzw, hznu⟩
      · exact Finset.mem_sdiff.mpr ⟨hzu, Finset.notMem_singleton.mpr fun hzv ↦
          hznw (hzv ▸ (G.mem_neighborFinset w v).mpr hvw.symm)⟩
      · exact absurd hdz (hnot_w z (Finset.mem_sdiff.mpr ⟨hzw, hznu⟩))
    have hle1 : #F ≤ 1 := (Finset.card_le_card hsub).trans
      (by rw [card_sdiff_singleton_neighborFinset huv, hdu])
    omega
  obtain ⟨x, hx_mem, hdx⟩ := hex_w
  obtain ⟨hxw, hxnu⟩ := Finset.mem_sdiff.mp hx_mem
  have hvx : v ≠ x := fun h ↦ hxnu (h ▸ (G.mem_neighborFinset u v).mpr huv)
  exact not_adj_adj_deg_two_three_two hG hN hε hvx hvw ((G.mem_neighborFinset w x).mp hxw)
    hdv hdw hdx

private lemma not_adj_adj_deg_two_three_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu : G.degree u = 2) (hdv : G.degree v = 3) (hdw : G.degree w = 3) :
    False := by
  let _ := Classical.decEq V
  have h2 := two_le_card_deg_two_of_adj_adj hG hN hε huw huv hvw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set F := (symmDiff (G.neighborFinset u) (G.neighborFinset w)).filter fun z ↦ G.degree z = 2
  by_cases hex_u : ∃ u₁ ∈ G.neighborFinset u \ G.neighborFinset w, G.degree u₁ = 2
  · obtain ⟨u₁, hu₁_mem, hdu₁⟩ := hex_u
    obtain ⟨hu₁u, hu₁nw⟩ := Finset.mem_sdiff.mp hu₁_mem
    have hu₁v : u₁ ≠ v := fun h ↦ hu₁nw (h ▸ (G.mem_neighborFinset w v).mpr hvw.symm)
    exact not_adj_adj_deg_two_two_three hG hN hε hu₁v ((G.mem_neighborFinset u u₁).mp hu₁u).symm
      huv hdu₁ hdu hdv
  · push Not at hex_u
    have hsub : F ⊆ G.neighborFinset w \ G.neighborFinset u := fun z hz ↦ by
      obtain ⟨hz_sd, hdz⟩ := Finset.mem_filter.mp hz
      rcases Finset.mem_symmDiff.mp hz_sd with ⟨hzu, hznw⟩ | ⟨hzw, hznu⟩
      · exact absurd hdz (hex_u z (Finset.mem_sdiff.mpr ⟨hzu, hznw⟩))
      · exact Finset.mem_sdiff.mpr ⟨hzw, hznu⟩
    obtain ⟨w₁, hw₁F, w₂, hw₂F, hw₁w₂⟩ := Finset.one_lt_card.mp (show 1 < #F by omega)
    have hw₁_adj := (G.mem_neighborFinset w w₁).mp (Finset.mem_sdiff.mp (hsub hw₁F)).1
    have hw₂_adj := (G.mem_neighborFinset w w₂).mp (Finset.mem_sdiff.mp (hsub hw₂F)).1
    exact not_adj_adj_deg_two_three_two hG hN hε hw₁w₂ hw₁_adj.symm hw₂_adj
      (Finset.mem_filter.mp hw₁F).2 hdw (Finset.mem_filter.mp hw₂F).2

private lemma not_adj_adj_deg_three_two_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu : G.degree u = 3) (hdv : G.degree v = 2) (hdw : G.degree w = 3) :
    False := by
  let _ := Classical.decEq V
  have h2 := two_le_card_deg_two_of_adj_adj hG hN hε huw huv hvw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨x, hxF⟩ := Finset.card_pos.mp (by omega : 0 < #((symmDiff (G.neighborFinset u)
    (G.neighborFinset w)).filter fun z ↦ G.degree z = 2))
  obtain ⟨hx_sd, hdx⟩ := Finset.mem_filter.mp hxF
  rcases Finset.mem_symmDiff.mp hx_sd with ⟨hxu, hxnw⟩ | ⟨hxw, hxnu⟩
  · have hxv : x ≠ v := fun h ↦ hxnw (h ▸ (G.mem_neighborFinset w v).mpr hvw.symm)
    exact not_adj_adj_deg_two_three_two hG hN hε hxv ((G.mem_neighborFinset u x).mp hxu).symm
      huv hdx hdu hdv
  · have hvx : v ≠ x := fun h ↦ hxnu (h ▸ (G.mem_neighborFinset u v).mpr huv)
    exact not_adj_adj_deg_two_three_two hG hN hε hvx hvw ((G.mem_neighborFinset w x).mp hxw)
      hdv hdw hdx

private lemma not_adj_adj_deg_three_three_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu : G.degree u = 3) (hdv : G.degree v = 3) (hdw : G.degree w = 3) :
    False := by
  let _ := Classical.decEq V
  have h2 := two_le_card_deg_two_of_adj_adj hG hN hε huw huv hvw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨x, hxF⟩ := Finset.card_pos.mp (by omega : 0 < #((symmDiff (G.neighborFinset u)
    (G.neighborFinset w)).filter fun z ↦ G.degree z = 2))
  obtain ⟨hx_sd, hdx⟩ := Finset.mem_filter.mp hxF
  rcases Finset.mem_symmDiff.mp hx_sd with ⟨hxu, hxnw⟩ | ⟨hxw, hxnu⟩
  · have hxv : x ≠ v := fun h ↦ hxnw (h ▸ (G.mem_neighborFinset w v).mpr hvw.symm)
    exact not_adj_adj_deg_two_three_three hG hN hε hxv ((G.mem_neighborFinset u x).mp hxu).symm
      huv hdx hdu hdv
  · have hxv : x ≠ v := fun h ↦ hxnu (h ▸ (G.mem_neighborFinset u v).mpr huv)
    exact not_adj_adj_deg_two_three_three hG hN hε hxv ((G.mem_neighborFinset w x).mp hxw).symm
      hvw.symm hdx hdw hdv

/-- In a connected graph `G` on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
there do not exist vertices `u ~ v ~ w` with `u ≠ w` and `2 ≤ deg u ≤ 3`, `2 ≤ deg v ≤ 3`,
`2 ≤ deg w ≤ 3`. -/
theorem Connected.not_adj_adj_of_two_le_degree_le_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu2 : 2 ≤ G.degree u) (hdu3 : G.degree u ≤ 3)
    (hdv2 : 2 ≤ G.degree v) (hdv3 : G.degree v ≤ 3)
    (hdw2 : 2 ≤ G.degree w) (hdw3 : G.degree w ≤ 3) :
    False := by
  rcases (show G.degree u = 2 ∨ G.degree u = 3 by omega) with hdu | hdu <;>
    rcases (show G.degree v = 2 ∨ G.degree v = 3 by omega) with hdv | hdv <;>
    rcases (show G.degree w = 2 ∨ G.degree w = 3 by omega) with hdw | hdw
  · exact (Connected.not_adj_adj_of_degree_le_two hG) hN hε huw huv hvw
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact not_adj_adj_deg_two_two_three hG hN hε huw huv hvw hdu hdv hdw
  · exact not_adj_adj_deg_two_three_two hG hN hε huw huv hvw hdu hdv hdw
  · exact not_adj_adj_deg_two_three_three hG hN hε huw huv hvw hdu hdv hdw
  · exact not_adj_adj_deg_two_two_three hG hN hε huw.symm hvw.symm huv.symm hdw hdv hdu
  · exact not_adj_adj_deg_three_two_three hG hN hε huw huv hvw hdu hdv hdw
  · exact not_adj_adj_deg_two_three_three hG hN hε huw.symm hvw.symm huv.symm hdw hdv hdu
  · exact not_adj_adj_deg_three_three_three hG hN hε huw huv hvw hdu hdv hdw

end LowDegreePaths

/-! ### 4. Degree-Filtered Neighborhoods and Proof of Theorem 6 (``) -/

section FilteredNeighborhoodsAndMain

variable {V : Type*} [Fintype V]

/-- The finset `N_{2,3}(v) = {w ∈ N(v) | 2 ≤ deg w ≤ 3}` of neighbors of `v` having degree `2` or
`3`. -/
def neighborFinsetDegTwoThree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w ↦ 2 ≤ G.degree w ∧ G.degree w ≤ 3

/-- Definitional expansion of `neighborFinsetDegTwoThree`. -/
theorem neighborFinsetDegTwoThree_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (neighborFinsetDegTwoThree G) v =
      (G.neighborFinset v).filter fun w ↦ 2 ≤ G.degree w ∧ G.degree w ≤ 3 :=
  rfl

@[simp, grind =]
theorem mem_neighborFinsetDegTwoThree {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ (neighborFinsetDegTwoThree G) v ↔ G.Adj v w ∧ 2 ≤ G.degree w ∧ G.degree w ≤ 3 := by
  simp [neighborFinsetDegTwoThree_def, mem_neighborFinset]

/-- The finset `N_{≥ 4}(v) = {w ∈ N(v) | 4 ≤ deg w}` of neighbors of `v` having degree at least
`4`. -/
def neighborFinsetDegGeFour (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w ↦ 4 ≤ G.degree w

/-- Definitional expansion of `neighborFinsetDegGeFour`. -/
theorem neighborFinsetDegGeFour_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (neighborFinsetDegGeFour G) v = (G.neighborFinset v).filter fun w ↦ 4 ≤ G.degree w :=
  rfl

@[simp, grind =]
theorem mem_neighborFinsetDegGeFour {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ (neighborFinsetDegGeFour G) v ↔ G.Adj v w ∧ 4 ≤ G.degree w := by
  simp [neighborFinsetDegGeFour_def, mem_neighborFinset]

/-- The finset `N_2(v) = {w ∈ N(v) | deg w = 2}` of neighbors of `v` having degree `2`. -/
def neighborFinsetDegTwo (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter fun w ↦ G.degree w = 2

/-- Definitional expansion of `neighborFinsetDegTwo`. -/
theorem neighborFinsetDegTwo_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (neighborFinsetDegTwo G) v = (G.neighborFinset v).filter fun w ↦ G.degree w = 2 :=
  rfl

@[simp, grind =]
theorem mem_neighborFinsetDegTwo {G : SimpleGraph V} [DecidableRel G.Adj] {v w : V} :
    w ∈ (neighborFinsetDegTwo G) v ↔ G.Adj v w ∧ G.degree w = 2 := by
  simp [neighborFinsetDegTwo_def, mem_neighborFinset]

private lemma quarter_mul_deg_add_card_lt_sum_sdiff_of_pendant_subset [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) {v : V} (hdv2 : 2 ≤ G.degree v)
    {A : Finset V} (hA : A ⊆ G.neighborFinset v)
    (hpendant : ∀ u ∈ A, ∃ x : V, G.Adj u x ∧ G.degree x = 1) :
    (1 / 4 : ℝ) * ((G.degree v : ℝ) + #A) <
      ∑ z ∈ G.neighborFinset v \ A, (G.degree z : ℝ)⁻¹ := by
  let T : Finset V := Finset.univ.filter fun x ↦ G.degree x = 1 ∧ ∃ u ∈ A, G.Adj u x
  have hv_not_T : v ∉ T := fun hv ↦ by
    have h1 := (Finset.mem_filter.mp hv).2.1
    omega
  have hT_unique_nb : ∀ x ∈ T, ∀ z : V, G.Adj z x ↔ z ∈ A ∧ G.Adj z x := by
    intro x hx z
    obtain ⟨hdx, u, huA, hux⟩ := (Finset.mem_filter.mp hx).2
    have hnx := neighborFinset_eq_singleton_of_degree_eq_one hdx hux.symm
    refine ⟨fun hzx ↦ ?_, And.right⟩
    have hm : z ∈ G.neighborFinset x := (G.mem_neighborFinset x z).mpr hzx.symm
    exact ⟨Finset.mem_singleton.mp (hnx ▸ hm) ▸ huA, hzx⟩
  let φ : V → V := fun u ↦
    if hu : ∃ x : V, G.Adj u x ∧ G.degree x = 1 then Classical.choose hu else u
  have hφ_spec : ∀ u ∈ A, G.Adj u (φ u) ∧ G.degree (φ u) = 1 ∧ φ u ∈ T := fun u huA ↦ by
    have hex := hpendant u huA
    have hφ_eq : φ u = Classical.choose hex := by simp [φ, hex]
    obtain ⟨hadj, hd1⟩ := hφ_eq.symm ▸ Classical.choose_spec hex
    exact ⟨hadj, hd1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1, u, huA, hadj⟩⟩
  have hcard_le : #A ≤ #T := by
    refine Finset.card_le_card_of_injOn φ (fun u huA ↦ (hφ_spec u huA).2.2) ?_
    intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨hadj₁, hd₁, _⟩ := hφ_spec u₁ hu₁
    obtain ⟨hadj₂, _, _⟩ := hφ_spec u₂ hu₂
    rw [heq] at hadj₁
    have hnx := neighborFinset_eq_singleton_of_degree_eq_one (heq ▸ hd₁) hadj₂.symm
    have hm : u₁ ∈ G.neighborFinset (φ u₂) := (G.mem_neighborFinset _ _).mpr hadj₁.symm
    exact Finset.mem_singleton.mp (hnx ▸ hm)
  let f : V → ℝ := fun z ↦ if z = v then 1 else if z ∈ T then -1 else 0
  have hf : f ≠ 0 := fun h0 ↦ by
    have hv := congr_fun h0 v
    simp [f] at hv
  have hlt := (Connected.quarter_mul_normLapGapDen_lt_normLapGapNum hG) hN hε hf
  have hden_ge : (G.degree v : ℝ) + #A ≤ (normLapGapDen G) f := by
    calc (G.degree v : ℝ) + #A
        ≤ (G.degree v : ℝ) + #T := by
          have hc : (#A : ℝ) ≤ #T := by exact_mod_cast hcard_le
          linarith
      _ = ∑ z ∈ insert v T, (G.degree z : ℝ) * f z ^ 2 := by
          rw [Finset.sum_insert hv_not_T]
          have hfv : (G.degree v : ℝ) * f v ^ 2 = G.degree v := by simp [f]
          have hfT : ∑ z ∈ T, (G.degree z : ℝ) * f z ^ 2 = #T := by
            calc ∑ z ∈ T, (G.degree z : ℝ) * f z ^ 2
                = ∑ _z ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun z hz ↦ by
                  have hzv : z ≠ v := fun h ↦ hv_not_T (h ▸ hz)
                  simp [f, hzv, hz, (Finset.mem_filter.mp hz).2.1]
              _ = #T := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          rw [hfv, hfT]
      _ ≤ (normLapGapDen G) f := by
          rw [(normLapGapDen_apply G)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
            by positivity
  have hsum_nb : ∀ z : V,
      ∑ y ∈ G.neighborFinset z, f y =
        if z ∈ G.neighborFinset v \ A then 1 else 0 := fun z ↦ by
    have hv_in : v ∈ G.neighborFinset z ↔ z ∈ G.neighborFinset v := by
      simp [mem_neighborFinset, G.adj_comm]
    by_cases hzv_nb : z ∈ G.neighborFinset v
    · rw [← Finset.add_sum_erase _ _ (hv_in.mpr hzv_nb)]
      have hfv : f v = 1 := by simp [f]
      rw [hfv]
      by_cases hzA : z ∈ A
      · obtain ⟨hadjφ, hdφ, hφT⟩ := hφ_spec z hzA
        have hφ_in_erase : φ z ∈ (G.neighborFinset z).erase v :=
          Finset.mem_erase.mpr ⟨fun h ↦ hv_not_T (h ▸ hφT),
            (G.mem_neighborFinset z (φ z)).mpr hadjφ⟩
        rw [← Finset.add_sum_erase _ _ hφ_in_erase]
        have hfφ : f (φ z) = -1 := by
          have hne : φ z ≠ v := fun h ↦ hv_not_T (h ▸ hφT)
          simp [f, hne, hφT]
        have hrest : ∑ y ∈ ((G.neighborFinset z).erase v).erase (φ z), f y = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hyφ : y ≠ φ z := (Finset.mem_erase.mp hy).1
          have hyv : y ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyz : G.Adj z y := (G.mem_neighborFinset z y).mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          have hy_not_T : y ∉ T := fun hyT ↦
            (Connected.not_exists_adj_adj_of_degree_eq_one hG) hN hε (Finset.mem_filter.mp hyT).2.1
              hdφ hyφ ⟨z, hyz.symm, hadjφ⟩
          simp [f, hyv, hy_not_T]
        have hz_not_sd : z ∉ G.neighborFinset v \ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hzA
        rw [hfφ, hrest, add_zero]
        simp [hz_not_sd]
      · have hrest : ∑ y ∈ (G.neighborFinset z).erase v, f y = 0 := by
          refine Finset.sum_eq_zero fun y hy ↦ ?_
          have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
          have hyz : G.Adj z y := (G.mem_neighborFinset z y).mp (Finset.mem_erase.mp hy).2
          have hy_not_T : y ∉ T := fun hyT ↦ hzA ((hT_unique_nb y hyT z).mp hyz).1
          simp [f, hyv, hy_not_T]
        rw [hrest, add_zero]
        simp [Finset.mem_sdiff.mpr ⟨hzv_nb, hzA⟩]
    · have hz_not_sd : z ∉ G.neighborFinset v \ A := fun h ↦ hzv_nb (Finset.mem_sdiff.mp h).1
      have hz_not_A : z ∉ A := fun h ↦ hzv_nb (hA h)
      have hzero : ∑ y ∈ G.neighborFinset z, f y = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        have hyv : y ≠ v := fun h ↦ hzv_nb (hv_in.mp (h ▸ hy))
        have hyz : G.Adj z y := (G.mem_neighborFinset z y).mp hy
        have hy_not_T : y ∉ T := fun hyT ↦ hz_not_A ((hT_unique_nb y hyT z).mp hyz).1
        simp [f, hyv, hy_not_T]
      simp [hzero, hz_not_sd]
  have hnum : (normLapGapNum G) f = ∑ z ∈ G.neighborFinset v \ A, (G.degree z : ℝ)⁻¹ := by
    rw [(normLapGapNum_apply G)]
    have hterm : ∀ z : V,
        (G.degree z : ℝ)⁻¹ * (∑ y ∈ G.neighborFinset z, f y) ^ 2 =
          if z ∈ G.neighborFinset v \ A then (G.degree z : ℝ)⁻¹ else 0 := fun z ↦ by
      rw [hsum_nb z]
      by_cases hz : z ∈ G.neighborFinset v \ A <;> simp [hz]
    simp_rw [hterm, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext z; simp) fun _ _ ↦ rfl
  linarith

private lemma exists_pendant_of_two_mem_neighborFinsetDegTwoThree
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) {v u₁ u₂ : V}
    (hu₁ : u₁ ∈ (neighborFinsetDegTwoThree G) v) (hu₂ : u₂ ∈ (neighborFinsetDegTwoThree G) v)
    (h12 : u₁ ≠ u₂) :
    (∃ x : V, G.Adj u₁ x ∧ G.degree x = 1) ∨ (∃ x : V, G.Adj u₂ x ∧ G.degree x = 1) := by
  let _ := Classical.decEq V
  obtain ⟨hvu₁, hdu₁2, hdu₁3⟩ := mem_neighborFinsetDegTwoThree.mp hu₁
  obtain ⟨hvu₂, hdu₂2, hdu₂3⟩ := mem_neighborFinsetDegTwoThree.mp hu₂
  by_contra! hnone
  obtain ⟨hno₁, hno₂⟩ := hnone
  have hint : (G.neighborFinset u₁ ∩ G.neighborFinset u₂).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ v).mpr hvu₁.symm,
      (G.mem_neighborFinset u₂ v).mpr hvu₂.symm⟩⟩
  have hlt := (Connected.half_lt_sum_symmDiff_neighborFinset hG) hN hε h12 hint
  rw [Finset.symmDiff_def, Finset.sum_union disjoint_sdiff_sdiff] at hlt
  have hbranch : ∀ (a b : V), G.Adj v a → G.Adj v b → 2 ≤ G.degree a → G.degree a ≤ 3 →
      (∀ x : V, G.Adj a x → G.degree x ≠ 1) →
      ∑ z ∈ G.neighborFinset a \ G.neighborFinset b, ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ 1 / 4 := by
    intro a b hva hvb hda2 hda3 hnoa
    set S := G.neighborFinset a \ G.neighborFinset b
    have hS_sub : S ⊆ G.neighborFinset a \ {v} := fun z hz ↦ by
      obtain ⟨hza, hznb⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨hza, Finset.notMem_singleton.mpr fun hzv ↦
        hznb (hzv ▸ (G.mem_neighborFinset b v).mpr hvb.symm)⟩
    have hS_card : #S ≤ 2 := by
      have hsub_c := Finset.card_le_card hS_sub
      rw [card_sdiff_singleton_neighborFinset hva.symm] at hsub_c
      omega
    have hge2 : ∀ z ∈ S, 2 ≤ G.degree z := fun z hz ↦ by
      have hpos := connected_degree_pos_of_three_le hG hN z
      have hne1 := hnoa z ((G.mem_neighborFinset a z).mp (Finset.mem_sdiff.mp hz).1)
      omega
    have hterm_le : ∀ z ∈ S, (G.degree z : ℝ)⁻¹ - 1 / 4 ≤ 1 / 4 := fun z hz ↦ by
      have h2 : (2 : ℝ) ≤ G.degree z := by exact_mod_cast hge2 z hz
      have hinv : (G.degree z : ℝ)⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) h2
      linarith
    by_contra! hgt
    have hS_ge2 : 2 ≤ #S := by
      by_contra! hc1
      have hle : ∑ z ∈ S, ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ (#S : ℝ) * (1 / 4) := by
        calc ∑ z ∈ S, ((G.degree z : ℝ)⁻¹ - 1 / 4)
            ≤ ∑ _z ∈ S, (1 / 4 : ℝ) := Finset.sum_le_sum hterm_le
          _ = (#S : ℝ) * (1 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hc1' : (#S : ℝ) ≤ 1 := by exact_mod_cast (show #S ≤ 1 by omega)
      linarith
    obtain ⟨x, y, hxy, hS_pair⟩ := Finset.card_eq_two.mp (show #S = 2 by omega)
    rw [hS_pair, Finset.sum_pair hxy] at hgt
    have hxS : x ∈ S := hS_pair ▸ Finset.mem_insert_self x {y}
    have hyS : y ∈ S := hS_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
    have hgx_le := hterm_le x hxS
    have hgy_le := hterm_le y hyS
    have hdx_le3 : G.degree x ≤ 3 := by
      by_contra! hx4
      have hx4' : (4 : ℝ) ≤ G.degree x := by exact_mod_cast hx4
      have hinv : (G.degree x : ℝ)⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hx4'
      linarith
    have hdy_le3 : G.degree y ≤ 3 := by
      by_contra! hy4
      have hy4' : (4 : ℝ) ≤ G.degree y := by exact_mod_cast hy4
      have hinv : (G.degree y : ℝ)⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hy4'
      linarith
    exact (Connected.not_adj_adj_of_two_le_degree_le_three hG) hN hε hxy
      ((G.mem_neighborFinset a x).mp (Finset.mem_sdiff.mp hxS).1).symm
      ((G.mem_neighborFinset a y).mp (Finset.mem_sdiff.mp hyS).1)
      (hge2 x hxS) hdx_le3 hda2 hda3 (hge2 y hyS) hdy_le3
  linarith [hbranch u₁ u₂ hvu₁ hvu₂ hdu₁2 hdu₁3 hno₁,
    hbranch u₂ u₁ hvu₂ hvu₁ hdu₂2 hdu₂3 hno₂]

/-- In a connected graph `G` on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
every vertex `v` satisfies `#(neighborFinsetDegTwoThree G v) ≤ 1`. -/
theorem Connected.card_neighborFinsetDegTwoThree_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G)) (v : V) :
    #((neighborFinsetDegTwoThree G) v) ≤ 1 := by
  let _ := Classical.decEq V
  by_contra! hge2
  have hsub23 : (neighborFinsetDegTwoThree G) v ⊆ G.neighborFinset v := Finset.filter_subset _ _
  have hdv2 : 2 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact (show 2 ≤ #((neighborFinsetDegTwoThree G) v) by omega).trans (Finset.card_le_card hsub23)
  let N₁ := (G.neighborFinset v).filter fun w ↦ G.degree w = 1
  have hN₁_le1 : #N₁ ≤ 1 := Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
    by_contra h12
    exact (Connected.not_exists_adj_adj_of_degree_eq_one hG) hN hε
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2 h12
      ⟨v, ((G.mem_neighborFinset v w₁).mp (Finset.mem_filter.mp hw₁).1).symm,
        (G.mem_neighborFinset v w₂).mp (Finset.mem_filter.mp hw₂).1⟩
  let A := ((neighborFinsetDegTwoThree G) v).filter fun u ↦ ∃ x : V, G.Adj u x ∧ G.degree x = 1
  have hA_sub : A ⊆ G.neighborFinset v := (Finset.filter_subset _ _).trans hsub23
  have hmaster := quarter_mul_deg_add_card_lt_sum_sdiff_of_pendant_subset hG hN hε hdv2 hA_sub
    (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
  let B := (neighborFinsetDegTwoThree G) v \ A
  have hB_le1 : #B ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ by
    by_contra h12
    obtain ⟨hu₁23, hu₁nA⟩ := Finset.mem_sdiff.mp hu₁
    obtain ⟨hu₂23, hu₂nA⟩ := Finset.mem_sdiff.mp hu₂
    rcases exists_pendant_of_two_mem_neighborFinsetDegTwoThree hG hN hε hu₁23 hu₂23 h12 with
      hp₁ | hp₂
    · exact hu₁nA (Finset.mem_filter.mpr ⟨hu₁23, hp₁⟩)
    · exact hu₂nA (Finset.mem_filter.mpr ⟨hu₂23, hp₂⟩)
  have hAB_card : #A + #B = #((neighborFinsetDegTwoThree G) v) := by
    dsimp [B]
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
  have hpart : G.neighborFinset v \ A = N₁ ∪ (B ∪ (neighborFinsetDegGeFour G) v) := by
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_union, N₁, B, A, Finset.mem_filter,
      mem_neighborFinsetDegTwoThree, mem_neighborFinsetDegGeFour, mem_neighborFinset]
    refine ⟨fun ⟨hzv, hznA⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hpos := connected_degree_pos_of_three_le hG hN z
      by_cases hz1 : G.degree z = 1
      · exact Or.inl ⟨hzv, hz1⟩
      · by_cases hz3 : G.degree z ≤ 3
        · have hz23 : G.Adj v z ∧ 2 ≤ G.degree z ∧ G.degree z ≤ 3 := ⟨hzv, by omega, hz3⟩
          exact Or.inr (Or.inl ⟨hz23, fun ⟨_, hp⟩ ↦ hznA ⟨hz23, hp⟩⟩)
        · exact Or.inr (Or.inr ⟨hzv, by omega⟩)
    · rcases h with ⟨hzv, hz1⟩ | ⟨⟨hzv, _, _⟩, hznA⟩ | ⟨hzv, hz4⟩
      · exact ⟨hzv, fun ⟨⟨_, h2, _⟩, _⟩ ↦ by omega⟩
      · exact ⟨hzv, hznA⟩
      · exact ⟨hzv, fun ⟨⟨_, _, h3⟩, _⟩ ↦ by omega⟩
  have hdisj_B4 : Disjoint B ((neighborFinsetDegGeFour G) v) :=
    Finset.disjoint_left.mpr fun _ hzB hz4 ↦ by
      have := (mem_neighborFinsetDegTwoThree.mp (Finset.mem_sdiff.mp hzB).1).2.2
      have := (mem_neighborFinsetDegGeFour.mp hz4).2
      omega
  have hdisj_N₁ : Disjoint N₁ (B ∪ (neighborFinsetDegGeFour G) v) :=
    Finset.disjoint_left.mpr fun z hz1 hzB4 ↦ by
      have h1 : G.degree z = 1 := (Finset.mem_filter.mp hz1).2
      rcases Finset.mem_union.mp hzB4 with hzB | hz4
      · have := (mem_neighborFinsetDegTwoThree.mp (Finset.mem_sdiff.mp hzB).1).2.1; omega
      · have := (mem_neighborFinsetDegGeFour.mp hz4).2; omega
  have hdeg_split : G.degree v = #N₁ + #A + #B + #((neighborFinsetDegGeFour G) v) := by
    have hsdiff : #(G.neighborFinset v \ A) = G.degree v - #A := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hA_sub, G.card_neighborFinset_eq_degree]
    have hA_le : #A ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card hA_sub
    have hu_card : #(G.neighborFinset v \ A) =
        #N₁ + (#B + #((neighborFinsetDegGeFour G) v)) := by
      rw [hpart, Finset.card_union_of_disjoint hdisj_N₁, Finset.card_union_of_disjoint hdisj_B4]
    omega
  have hrhs_le : ∑ z ∈ G.neighborFinset v \ A, (G.degree z : ℝ)⁻¹ ≤
      (#N₁ : ℝ) + (1 / 2) * #B + (1 / 4) * #((neighborFinsetDegGeFour G) v) := by
    rw [hpart, Finset.sum_union hdisj_N₁, Finset.sum_union hdisj_B4]
    have hs1 : ∑ z ∈ N₁, (G.degree z : ℝ)⁻¹ = #N₁ := by
      calc ∑ z ∈ N₁, (G.degree z : ℝ)⁻¹
          = ∑ _z ∈ N₁, (1 : ℝ) := Finset.sum_congr rfl fun z hz ↦ by
            rw [(Finset.mem_filter.mp hz).2]; norm_num
        _ = #N₁ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsB : ∑ z ∈ B, (G.degree z : ℝ)⁻¹ ≤ (1 / 2) * #B := by
      calc ∑ z ∈ B, (G.degree z : ℝ)⁻¹
          ≤ ∑ _z ∈ B, (1 / 2 : ℝ) := Finset.sum_le_sum fun z hz ↦ by
            have h2 : (2 : ℝ) ≤ G.degree z := by
              exact_mod_cast (mem_neighborFinsetDegTwoThree.mp (Finset.mem_sdiff.mp hz).1).2.1
            rw [one_div]; exact inv_anti₀ (by norm_num) h2
        _ = (1 / 2) * #B := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hs4 : ∑ z ∈ (neighborFinsetDegGeFour G) v, (G.degree z : ℝ)⁻¹ ≤
        (1 / 4) * #((neighborFinsetDegGeFour G) v) := by
      calc ∑ z ∈ (neighborFinsetDegGeFour G) v, (G.degree z : ℝ)⁻¹
          ≤ ∑ _z ∈ (neighborFinsetDegGeFour G) v, (1 / 4 : ℝ) := Finset.sum_le_sum fun z hz ↦ by
            have h4 : (4 : ℝ) ≤ G.degree z := by
              exact_mod_cast (mem_neighborFinsetDegGeFour.mp hz).2
            rw [one_div]; exact inv_anti₀ (by norm_num) h4
        _ = (1 / 4) * #((neighborFinsetDegGeFour G) v) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  rcases (show #N₁ = 0 ∨ #N₁ = 1 by omega) with hN₁0 | hN₁1
  · have hB1' : (#B : ℝ) ≤ 1 := by exact_mod_cast hB_le1
    have hA1' : (1 : ℝ) ≤ #A := by exact_mod_cast (show 1 ≤ #A by omega)
    have hdeg_r : (G.degree v : ℝ) = (#A : ℝ) + #B + #((neighborFinsetDegGeFour G) v) := by
      exact_mod_cast (show G.degree v = #A + #B + #((neighborFinsetDegGeFour G) v) by omega)
    have hN₁0' : (#N₁ : ℝ) = 0 := by exact_mod_cast hN₁0
    linarith
  · obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hN₁1
    have hw₀_mem : w₀ ∈ N₁ := hw₀ ▸ Finset.mem_singleton_self w₀
    have hvw₀ : G.Adj v w₀ := (G.mem_neighborFinset v w₀).mp (Finset.mem_filter.mp hw₀_mem).1
    have hdw₀ : G.degree w₀ = 1 := (Finset.mem_filter.mp hw₀_mem).2
    have hB0 : #B = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u huB ↦ ?_)
      obtain ⟨hu23, hunA⟩ := Finset.mem_sdiff.mp huB
      obtain ⟨hvu, hdu2, hdu3⟩ := mem_neighborFinsetDegTwoThree.mp hu23
      have hnw₀ := neighborFinset_eq_singleton_of_degree_eq_one hdw₀ hvw₀.symm
      have hw₀u : w₀ ≠ u := fun h ↦ by subst h; omega
      have hint : (G.neighborFinset w₀ ∩ G.neighborFinset u).Nonempty :=
        ⟨v, Finset.mem_inter.mpr ⟨by simp [hnw₀], (G.mem_neighborFinset u v).mpr hvu.symm⟩⟩
      have hsd := symmDiff_neighborFinset_of_degree_eq_one hdw₀ hvw₀.symm hvu
      have hcard_sd : #(symmDiff (G.neighborFinset w₀) (G.neighborFinset u)) ≤ 2 := by
        rw [hsd, card_sdiff_singleton_neighborFinset hvu.symm]; omega
      obtain ⟨x, hx_mem, hdx⟩ :=
        exists_deg_one_mem_symmDiff_of_card_le_two hG hN hε hw₀u hint hcard_sd
      rw [hsd, Finset.mem_sdiff] at hx_mem
      exact hunA (Finset.mem_filter.mpr ⟨hu23, x, (G.mem_neighborFinset u x).mp hx_mem.1, hdx⟩)
    have hA2' : (2 : ℝ) ≤ #A := by exact_mod_cast (show 2 ≤ #A by omega)
    have hB0' : (#B : ℝ) = 0 := by exact_mod_cast hB0
    have hN₁1' : (#N₁ : ℝ) = 1 := by exact_mod_cast hN₁1
    have hdeg_r : (G.degree v : ℝ) = 1 + #A + #((neighborFinsetDegGeFour G) v) := by
      exact_mod_cast (show G.degree v = 1 + #A + #((neighborFinsetDegGeFour G) v) by omega)
    linarith

/-- In a connected graph `G` on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
if `G.Adj w v` and `G.degree w = 1`, then `G.degree v ≤ 2`. -/
theorem Connected.degree_le_two_of_adj_degree_eq_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G))
    {w v : V} (hwv : G.Adj w v) (hdw : G.degree w = 1) :
    G.degree v ≤ 2 := by
  let _ := Classical.decEq V
  by_contra! hdv3
  let A := G.neighborFinset v \ {w}
  have hA_sub : A ⊆ G.neighborFinset v := Finset.sdiff_subset
  have hw_in : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hwv.symm
  have hA_card : #A = G.degree v - 1 := card_sdiff_singleton_neighborFinset hwv.symm
  have hpendant : ∀ u ∈ A, ∃ x : V, G.Adj u x ∧ G.degree x = 1 := by
    intro u huA
    obtain ⟨huv_mem, huw_not⟩ := Finset.mem_sdiff.mp huA
    have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp huv_mem
    have hwu : w ≠ u := (Finset.notMem_singleton.mp huw_not).symm
    have hnw := neighborFinset_eq_singleton_of_degree_eq_one hdw hwv
    have hint : (G.neighborFinset w ∩ G.neighborFinset u).Nonempty :=
      ⟨v, Finset.mem_inter.mpr ⟨by simp [hnw], (G.mem_neighborFinset u v).mpr hvu.symm⟩⟩
    have hlt := (Connected.half_lt_sum_symmDiff_neighborFinset hG) hN hε hwu hint
    rw [symmDiff_neighborFinset_of_degree_eq_one hdw hwv hvu] at hlt
    by_contra! hno1
    have hle_sum : ∑ z ∈ G.neighborFinset u \ {v}, ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ 1 / 4 := by
      calc ∑ z ∈ G.neighborFinset u \ {v}, ((G.degree z : ℝ)⁻¹ - 1 / 4)
          ≤ ∑ z ∈ (G.neighborFinset u \ {v}).filter (fun z ↦ G.degree z ≤ 3),
              ((G.degree z : ℝ)⁻¹ - 1 / 4) := by
            rw [← Finset.sum_filter_add_sum_filter_not (G.neighborFinset u \ {v})
              (fun z ↦ G.degree z ≤ 3)]
            have hneg : ∑ z ∈ (G.neighborFinset u \ {v}).filter (fun z ↦ ¬ G.degree z ≤ 3),
                ((G.degree z : ℝ)⁻¹ - 1 / 4) ≤ 0 := Finset.sum_nonpos fun z hz ↦ by
              have hz4 : (4 : ℝ) ≤ G.degree z := by
                have := (Finset.mem_filter.mp hz).2; exact_mod_cast (show 4 ≤ G.degree z by omega)
              have hinv : (G.degree z : ℝ)⁻¹ ≤ 1 / 4 := by
                rw [one_div]; exact inv_anti₀ (by norm_num) hz4
              linarith
            linarith
        _ ≤ ∑ _z ∈ (G.neighborFinset u \ {v}).filter (fun z ↦ G.degree z ≤ 3), (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            have hzu := (G.mem_neighborFinset u z).mp
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
            have hpos := connected_degree_pos_of_three_le hG hN z
            have hne1 := hno1 z hzu
            have hz2 : (2 : ℝ) ≤ G.degree z := by exact_mod_cast (show 2 ≤ G.degree z by omega)
            have hinv : (G.degree z : ℝ)⁻¹ ≤ 1 / 2 := by
              rw [one_div]; exact inv_anti₀ (by norm_num) hz2
            linarith
        _ ≤ 1 / 4 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            have hfilt_sub : (G.neighborFinset u \ {v}).filter (fun z ↦ G.degree z ≤ 3) ⊆
                (neighborFinsetDegTwoThree G) u := fun z hz ↦ by
              obtain ⟨hz_sd, hz3⟩ := Finset.mem_filter.mp hz
              have hzu := (G.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp hz_sd).1
              have hpos := connected_degree_pos_of_three_le hG hN z
              have hne1 := hno1 z hzu
              exact mem_neighborFinsetDegTwoThree.mpr ⟨hzu, by omega, hz3⟩
            have hc1 : (#((G.neighborFinset u \ {v}).filter fun z ↦ G.degree z ≤ 3) : ℝ) ≤ 1 := by
              exact_mod_cast (Finset.card_le_card hfilt_sub).trans
                ((Connected.card_neighborFinsetDegTwoThree_le_one hG) hN hε u)
            linarith
    linarith
  have hmaster := quarter_mul_deg_add_card_lt_sum_sdiff_of_pendant_subset hG hN hε (by omega)
    hA_sub hpendant
  have hsdiff_eq : G.neighborFinset v \ A = {w} := by
    dsimp [A]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ ↦ not_and.mp h ‹z ∈ G.neighborFinset v› |> not_not.mp,
      fun h ↦ ⟨h ▸ hw_in, fun ⟨_, hnw⟩ ↦ hnw h⟩⟩
  rw [hsdiff_eq, Finset.sum_singleton, hdw] at hmaster
  have hdv3' : (3 : ℝ) ≤ G.degree v := by exact_mod_cast hdv3
  have hA_r : (#A : ℝ) = (G.degree v : ℝ) - 1 := by
    rw [hA_card, Nat.cast_sub (by omega), Nat.cast_one]
  norm_num [hA_r] at hmaster
  linarith

/-- In a connected graph `G` on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
there exist vertices `u ~ v ~ w` with `u ≠ w`, `G.degree u ≤ 3`, and `G.degree w ≤ 3`. -/
theorem Connected.exists_adj_adj_degree_le_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : 1 / 2 < (normLapGapFromOne G)) :
    ∃ u v w : V, u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧ G.degree u ≤ 3 ∧ G.degree w ≤ 3 := by
  let _ := Classical.decEq V
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := ‹Nonempty V›
  obtain ⟨a, _, hda⟩ := (Connected.exists_mem_neighborFinset_degree_le_three hG) hN hε x₀
  obtain ⟨b, hb_mem, hdb⟩ := (Connected.exists_mem_neighborFinset_degree_le_three hG) hN hε a
  have hab : G.Adj a b := (G.mem_neighborFinset a b).mp hb_mem
  have hnot_both_one : ¬ (G.degree a = 1 ∧ G.degree b = 1) := by
    rintro ⟨hda1, hdb1⟩
    have hna := neighborFinset_eq_singleton_of_degree_eq_one hda1 hab
    have hnb := neighborFinset_eq_singleton_of_degree_eq_one hdb1 hab.symm
    have huniv : ({a, b} : Finset V) = Finset.univ := by
      refine eq_univ_of_closed_adj hG ⟨a, by simp⟩ fun s hs z hz ↦ ?_
      rcases Finset.mem_insert.mp hs with hsa | hs'
      · rw [hsa, hna, Finset.mem_singleton] at hz; simp [hz]
      · rw [Finset.mem_singleton.mp hs', hnb, Finset.mem_singleton] at hz; simp [hz]
    have hcard_le2 : Fintype.card V ≤ 2 := by
      rw [← Finset.card_univ, ← huniv]; exact Finset.card_insert_le a {b}
    omega
  have hex_pair : ∃ u₁ u₂ : V, G.Adj u₁ u₂ ∧ G.degree u₁ ≤ 3 ∧ G.degree u₂ ≤ 3 ∧
      2 ≤ G.degree u₂ := by
    have hpa := connected_degree_pos_of_three_le hG hN a
    have hpb := connected_degree_pos_of_three_le hG hN b
    by_cases hdb2 : 2 ≤ G.degree b
    · exact ⟨a, b, hab, hda, hdb, hdb2⟩
    · exact ⟨b, a, hab.symm, hdb, hda, by omega⟩
  obtain ⟨u₁, u₂, hu₁u₂, _, hdu₂, hdu₂2⟩ := hex_pair
  have hpos_sdiff : 0 < #(G.neighborFinset u₂ \ {u₁}) := by
    rw [card_sdiff_singleton_neighborFinset hu₁u₂.symm]; omega
  obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hpos_sdiff
  obtain ⟨hvu₂_mem, hvu₁_not⟩ := Finset.mem_sdiff.mp hv_mem
  have hu₂v : G.Adj u₂ v := (G.mem_neighborFinset u₂ v).mp hvu₂_mem
  have hu₁v : u₁ ≠ v := (Finset.notMem_singleton.mp hvu₁_not).symm
  have hint : (G.neighborFinset u₁ ∩ G.neighborFinset v).Nonempty :=
    ⟨u₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ u₂).mpr hu₁u₂,
      (G.mem_neighborFinset v u₂).mpr hu₂v.symm⟩⟩
  have hlt := (Connected.half_lt_sum_symmDiff_neighborFinset hG) hN hε hu₁v hint
  have hex_w : ∃ w ∈ symmDiff (G.neighborFinset u₁) (G.neighborFinset v), G.degree w ≤ 3 := by
    by_contra! hall4
    have hnonpos : ∑ w ∈ symmDiff (G.neighborFinset u₁) (G.neighborFinset v),
        ((G.degree w : ℝ)⁻¹ - 1 / 4) ≤ 0 := Finset.sum_nonpos fun w hw ↦ by
      have hw4 : (4 : ℝ) ≤ G.degree w := by exact_mod_cast hall4 w hw
      have hinv : (G.degree w : ℝ)⁻¹ ≤ 1 / 4 := by
        rw [one_div]; exact inv_anti₀ (by norm_num) hw4
      linarith
    linarith
  obtain ⟨w, hw_sd, hdw⟩ := hex_w
  rcases Finset.mem_symmDiff.mp hw_sd with ⟨hwu₁, hwnv⟩ | ⟨hwv, hwnu₁⟩
  · have hwu₂ : w ≠ u₂ := fun h ↦ hwnv (h ▸ (G.mem_neighborFinset v u₂).mpr hu₂v.symm)
    exact ⟨w, u₁, u₂, hwu₂, ((G.mem_neighborFinset u₁ w).mp hwu₁).symm, hu₁u₂, hdw, hdu₂⟩
  · have hwu₂ : w ≠ u₂ := fun h ↦ hwnu₁ (h ▸ (G.mem_neighborFinset u₁ u₂).mpr hu₁u₂)
    exact ⟨w, v, u₂, hwu₂, ((G.mem_neighborFinset v w).mp hwv).symm, hu₂v.symm, hdw, hdu₂⟩

/-- In a connected graph `G` on `3 ≤ Fintype.card V` vertices with `1 / 2 < normLapGapFromOne G`,
there exist vertices `u ~ v ~ w` with `u ≠ w`, `G.degree u = 1`, `G.degree v = 2`, and
`G.degree w = 2 ∨ G.degree w = 3`. -/
theorem Connected.exists_adj_adj_degree_one_two_two_or_three {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hε : 1 / 2 < (normLapGapFromOne G)) :
    ∃ u v w : V, u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧
      G.degree u = 1 ∧ G.degree v = 2 ∧ (G.degree w = 2 ∨ G.degree w = 3) := by
  let _ := Classical.decEq V
  obtain ⟨u, v, w, huw, huv, hvw, hdu3, hdw3⟩ := (Connected.exists_adj_adj_degree_le_three hG) hN hε
  have hpu := connected_degree_pos_of_three_le hG hN u
  have hpw := connected_degree_pos_of_three_le hG hN w
  have hnot_both1 : ¬ (G.degree u = 1 ∧ G.degree w = 1) := fun ⟨hu1, hw1⟩ ↦
    (Connected.not_exists_adj_adj_of_degree_eq_one hG) hN hε hu1 hw1 huw ⟨v, huv, hvw⟩
  have hnot_both23 : ¬ (2 ≤ G.degree u ∧ 2 ≤ G.degree w) := by
    rintro ⟨hu2, hw2⟩
    have hu_mem := mem_neighborFinsetDegTwoThree.mpr ⟨huv.symm, hu2, hdu3⟩
    have hw_mem := mem_neighborFinsetDegTwoThree.mpr ⟨hvw, hw2, hdw3⟩
    have h2 : 2 ≤ #((neighborFinsetDegTwoThree G) v) := by
      rw [← Finset.card_pair huw]
      refine Finset.card_le_card fun z hz ↦ ?_
      rcases Finset.mem_insert.mp hz with hzu | hz'
      · exact hzu ▸ hu_mem
      · exact (Finset.mem_singleton.mp hz') ▸ hw_mem
    have hle1 := (Connected.card_neighborFinsetDegTwoThree_le_one hG) hN hε v
    omega
  have hdv_ge2 := two_le_degree_of_adj_adj huw huv hvw
  by_cases hdu1 : G.degree u = 1
  · have hdv_le2 := (Connected.degree_le_two_of_adj_degree_eq_one hG) hN hε huv hdu1
    exact ⟨u, v, w, huw, huv, hvw, hdu1, by omega, by omega⟩
  · have hdw1 : G.degree w = 1 := by omega
    have hdv_le2 := (Connected.degree_le_two_of_adj_degree_eq_one hG) hN hε hvw.symm hdw1
    exact ⟨w, v, u, huw.symm, hvw.symm, huv.symm, hdw1, by omega, by omega⟩

/-- Every finite connected simple graph `G` on `3 ≤ Fintype.card V` vertices has normalized
Laplacian spectral gap from `1` at most `1 / 2`. -/
theorem Connected.normLapGapFromOne_le_half {G : SimpleGraph V}
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) :
    (normLapGapFromOne G) ≤ 1 / 2 := by
  by_contra! hε
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  obtain ⟨u, v, w, huw, huv, hvw, hdu, hdv, hdw⟩ :=
    (Connected.exists_adj_adj_degree_one_two_two_or_three hG) hN hε
  have hnu := neighborFinset_eq_singleton_of_degree_eq_one hdu huv
  have hint : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty :=
    ⟨v, Finset.mem_inter.mpr ⟨by simp [hnu], (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
  have hsd := symmDiff_neighborFinset_of_degree_eq_one hdu huv hvw
  have hcard : #(symmDiff (G.neighborFinset u) (G.neighborFinset w)) ≤ 2 := by
    rw [hsd, card_sdiff_singleton_neighborFinset hvw.symm]; omega
  obtain ⟨w₁, hw₁_mem, hdw₁⟩ :=
    exists_deg_one_mem_symmDiff_of_card_le_two hG hN hε huw hint hcard
  rw [hsd, Finset.mem_sdiff] at hw₁_mem
  have hww₁ : G.Adj w w₁ := (G.mem_neighborFinset w w₁).mp hw₁_mem.1
  have hdw_le2 := (Connected.degree_le_two_of_adj_degree_eq_one hG) hN hε hww₁.symm hdw₁
  exact not_adj_adj_deg_one_two_two hG hN hε huw huv hvw hdu hdv (by omega)

end FilteredNeighborhoodsAndMain

end Papers.arxiv_2110_08751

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

public import Papers.arxiv_2110_08751.SpectralGap

/-!
# Optimal-Case Preliminaries and the Minimum-Degree `d ≥ 3` Spectral Gap Bound

This module formalizes the optimal-case preliminary inequalities at the beginning of Section 3.2
and the complete minimum-degree `d ≥ 3` analysis of Section 3.2.1 in Jürgen Jost, Raffaella Mulas,
and Dong Zhang, *Petals and books: The largest Laplacian spectral gap from 1*
(`arXiv:2110.08751v5`):

1. **Section 3.2 optimal-case preliminaries**: for any connected simple graph `G` on `|V| ≥ 3`
   vertices with `G.normLapGapFromOne = 1 / 2` (or `1 / 2 ≤ G.normLapGapFromOne`), establishes the
   global Rayleigh inequality `(1 / 4) * G.normLapGapDen f ≤ G.normLapGapNum f` and the non-strict
   symmetric-difference bound `1 / 2 ≤ ∑ w ∈ N(u) ∆ N(v), ((deg w)⁻¹ - 1 / 4)` together with
   nonemptiness of `N(u) ∆ N(v)` whenever `u ≠ v` share a common neighbor.
2. **Section 3.2.1 (`d ≥ 3` case)**: proves bottom-up that if a connected simple graph `G` on
   `|V| ≥ 3` vertices with minimum degree `d = G.minDegree ≥ 3` satisfied
   `√(d - 1) / d < G.normLapGapFromOne`, then:
   - every nonzero `f` satisfies `((d - 1) / d ^ 2) * G.normLapGapDen f < G.normLapGapNum f`, and
     every distinct pair `u ≠ v` with a common neighbor satisfies `N(u) ∆ N(v) ≠ ∅` and
     `2 * ((d - 1) / d ^ 2) < ∑ w ∈ N(u) ∆ N(v), ((deg w)⁻¹ - (d - 1) / d ^ 2)`;
   - any `u ≠ v` with a common neighbor has at least `2 * d - 1` vertices of degree `d` or `d + 1`
     in `N(u) ∆ N(v)`, and at least `2 * d - 3` vertices of degree `d` when that count is at most
     `2 * d`;
   - there exist distinct `u ≠ v` sharing a common neighbor with `deg u, deg v ∈ {d, d + 1}`, and
     hence distinct `u ≠ v` sharing a common neighbor with `deg u = deg v = d`;
   - combining this minimum-degree pair with the `2 * d - 1` lower bound yields a contradiction,
     proving `G.normLapGapFromOne ≤ √(d - 1) / d < 1 / 2` whenever `G.minDegree ≥ 3`.

## Main declarations

- **Section 3.2 optimal-case preliminaries**:
  `Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_le`,
  `Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half`,
  `Connected.symmDiff_neighborFinset_nonempty_of_normLapGapFromOne_ge_half`,
  `Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half`,
  `Connected.symmDiff_nonempty_and_half_le_sum_of_normLapGapFromOne_eq_half`.
- **Section 3.2.1 (`d ≥ 3`) preliminary lemmas**:
  `Connected.minDegree_sub_one_div_sq_mul_normLapGapDen_lt_normLapGapNum`,
  `Connected.symmDiff_neighborFinset_nonempty_of_sqrt_minDegree_lt`,
  `Connected.two_mul_minDegree_sub_one_div_sq_lt_sum_symmDiff`,
  `Connected.two_mul_minDegree_sub_one_le_card_filter_symmDiff`,
  `Connected.two_mul_minDegree_sub_three_le_card_filter_eq_minDegree`,
  `Connected.exists_inter_nonempty_degree_eq_minDegree_or_succ`,
  `Connected.exists_inter_nonempty_degree_eq_minDegree`.
- **Section 3.2.1 main theorem (`d ≥ 3` upper bound)**:
  `sqrt_sub_one_div_lt_half_of_three_le`,
  `Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div_of_three_le`,
  `Connected.normLapGapFromOne_lt_half_of_three_le_minDegree`,
  `Connected.normLapGapFromOne_le_and_lt_half_of_three_le_minDegree`.

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`):
- Section 3.2 (``, lines 535–543, `\eqref{eq:important-equa}` and Lemma 15,
  unlabelled `\eqref{eq:repeat-key-opti}`):
  `Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_le`,
  `Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half`,
  `Connected.symmDiff_neighborFinset_nonempty_of_normLapGapFromOne_ge_half`,
  `Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half`,
  `Connected.symmDiff_nonempty_and_half_le_sum_of_normLapGapFromOne_eq_half`.
- Section 3.2.1 (``, lines 559–572, Lemma 17, unlabelled
  `\eqref{eq:important-equa-d}` and `\eqref{eq:repeat-key-opti-d}`):
  `Connected.minDegree_sub_one_div_sq_mul_normLapGapDen_lt_normLapGapNum`,
  `Connected.symmDiff_neighborFinset_nonempty_of_sqrt_minDegree_lt`,
  `Connected.two_mul_minDegree_sub_one_div_sq_lt_sum_symmDiff`.
- Section 3.2.1, Lemma 18 (``, lines 574–583):
  `Connected.two_mul_minDegree_sub_one_le_card_filter_symmDiff`.
- Section 3.2.1, Lemma 19 (``, lines 584–596):
  `Connected.two_mul_minDegree_sub_three_le_card_filter_eq_minDegree`.
- Section 3.2.1, Lemma 20 (``, lines 597–606):
  `Connected.exists_inter_nonempty_degree_eq_minDegree_or_succ`.
- Section 3.2.1, Lemma 21 (``, lines 607–612):
  `Connected.exists_inter_nonempty_degree_eq_minDegree`.
- Section 3.2.1, Theorem 16 (``, lines 547–552 and 620–628):
  `sqrt_sub_one_div_lt_half_of_three_le`,
  `Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div_of_three_le`,
  `Connected.normLapGapFromOne_lt_half_of_three_le_minDegree`,
  `Connected.normLapGapFromOne_le_and_lt_half_of_three_le_minDegree`.

## Implementation notes

- As in Section 3.1, the symmetric-difference lemmas on lines 539–543, 564–567, 574–583, and
  584–596 implicitly take `u` and `v` to be distinct vertices (`u ≠ v`), and the existential pairs
  constructed in lines 597–606 and 607–612 are distinct (`u ≠ v`) because they are chosen inside
  `N(u') \ N(v')` (or `N(v') \ N(u')`).
- In the proof of Lemma 18 (``, line 579), the middle step writes
  `< (2d - 2)(1/d - (d-1)/d^2)` where `≤` holds when all `2d - 2` vertices have degree `d`; this
  non-strict upper bound still contradicts the strict lower bound `\eqref{eq:repeat-key-opti-d}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2110_08751

open SimpleGraph

/-! ### 1. Section 3.2 Optimal-Case Preliminaries (`ε ≥ 1 / 2` and `ε = 1 / 2`) -/

section OptimalCasePreliminaries

variable {V : Type*} [Fintype V]

private lemma connected_degree_pos_of_three_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (w : V) : 0 < G.degree w := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu⟩ := exists_ne w
  obtain ⟨p⟩ := hG.preconnected w u
  cases p with
  | nil => exact absurd rfl hu
  | cons hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩

/-- For any connected graph `G` on at least `3` vertices satisfying `1 / 2 ≤ G.normLapGapFromOne`,
every function `f : V → ℝ` satisfies `(1 / 4) * G.normLapGapDen f ≤ G.normLapGapNum f`. -/
theorem Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_le {G : SimpleGraph V}
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hgap : (1 / 2 : ℝ) ≤ (normLapGapFromOne G))
    (f : V → ℝ) :
    (1 / 4 : ℝ) * (normLapGapDen G) f ≤ (normLapGapNum G) f := by
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ (normLapGapFromOne G) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hgap 2
  have hle := (mul_normLapGapDen_le_normLapGapNum hG) (by omega) hsq f
  linarith

/-- For any connected graph `G` on at least `3` vertices with `G.normLapGapFromOne = 1 / 2`,
every function `f : V → ℝ` satisfies `(1 / 4) * G.normLapGapDen f ≤ G.normLapGapNum f`. -/
theorem Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half {G : SimpleGraph V}
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hgap : (normLapGapFromOne G) = 1 / 2)
    (f : V → ℝ) :
    (1 / 4 : ℝ) * (normLapGapDen G) f ≤ (normLapGapNum G) f :=
  (Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_le hG) hN hgap.symm.le f

/-- For any connected graph `G` on at least `3` vertices with `1 / 2 ≤ G.normLapGapFromOne`, any
two distinct vertices `u ≠ v` have nonempty neighborhood symmetric difference
`symmDiff (G.neighborFinset u) (G.neighborFinset v)`. -/
theorem Connected.symmDiff_neighborFinset_nonempty_of_normLapGapFromOne_ge_half [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hgap : (1 / 2 : ℝ) ≤ (normLapGapFromOne G)) {u v : V} (huv : u ≠ v) :
    (symmDiff (G.neighborFinset u) (G.neighborFinset v)).Nonempty :=
  symmDiff_neighborFinset_nonempty_of_le_normLapGapFromOne
    (connected_degree_pos_of_three_le hG hN) (by norm_num : (0 : ℝ) < 1 / 2) hgap huv

/-- For any connected graph `G` on at least `3` vertices with `1 / 2 ≤ G.normLapGapFromOne`, if
distinct vertices `u ≠ v` share a common neighbor, then
`1 / 2 ≤ ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v), ((deg w)⁻¹ - 1 / 4)`. -/
theorem Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hgap : (1 / 2 : ℝ) ≤ (normLapGapFromOne G)) {u v : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) :
    (1 / 2 : ℝ) ≤
      ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
        ((G.degree w : ℝ)⁻¹ - 1 / 4) := by
  have h := two_mul_sq_le_sum_symmDiff_of_le_normLapGapFromOne
    (connected_degree_pos_of_three_le hG hN) (by norm_num : (0 : ℝ) ≤ 1 / 2) hgap huv hinter
  norm_num at h ⊢
  exact h

/-- Optimal-case symmetric-difference lemma at `G.normLapGapFromOne = 1 / 2`: for any connected
graph `G` on at least `3` vertices with `G.normLapGapFromOne = 1 / 2` and distinct vertices
`u ≠ v` with `(G.neighborFinset u ∩ G.neighborFinset v).Nonempty`, `N(u) ∆ N(v)` is nonempty and
`1 / 2 ≤ ∑ w ∈ N(u) ∆ N(v), ((deg w)⁻¹ - 1 / 4)`. -/
theorem Connected.symmDiff_nonempty_and_half_le_sum_of_normLapGapFromOne_eq_half [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hgap : (normLapGapFromOne G) = 1 / 2) {u v : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) :
    (symmDiff (G.neighborFinset u) (G.neighborFinset v)).Nonempty ∧
      (1 / 2 : ℝ) ≤
        ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
          ((G.degree w : ℝ)⁻¹ - 1 / 4) :=
  ⟨(Connected.symmDiff_neighborFinset_nonempty_of_normLapGapFromOne_ge_half hG) hN hgap.symm.le huv,
    (Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half hG) hN hgap.symm.le huv hinter⟩

end OptimalCasePreliminaries

/-! ### 2. Section 3.2.1: Preliminary Lemmas and Main Bound for Minimum Degree `d ≥ 3` -/

section MinDegreeThree

variable {V : Type*} [Fintype V]

private lemma sqrt_sub_one_div_nonneg_and_sq {d : ℕ} (hd : 3 ≤ d) :
    0 ≤ Real.sqrt ((d : ℝ) - 1) / (d : ℝ) ∧
      (Real.sqrt ((d : ℝ) - 1) / (d : ℝ)) ^ 2 = ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_nn : 0 ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    linarith
  refine ⟨div_nonneg (Real.sqrt_nonneg _) hd_pos.le, ?_⟩
  rw [div_pow, Real.sq_sqrt hd1_nn]

/-- If a connected graph `G` on at least `3` vertices with `3 ≤ G.minDegree` satisfies
`√(G.minDegree - 1) / G.minDegree < G.normLapGapFromOne`, then every nonzero `f : V → ℝ` satisfies
`((G.minDegree - 1) / G.minDegree ^ 2) * G.normLapGapDen f < G.normLapGapNum f`. -/
theorem Connected.minDegree_sub_one_div_sq_mul_normLapGapDen_lt_normLapGapNum {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : 3 ≤ G.minDegree)
    (hgap : Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) < (normLapGapFromOne G))
    {f : V → ℝ} (hf : f ≠ 0) :
    ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) ^ 2 * (normLapGapDen G) f <
      (normLapGapNum G) f := by
  obtain ⟨hc0, hcsq⟩ := sqrt_sub_one_div_nonneg_and_sq hd
  have hleast := ((Connected.isLeast_normLapGapRayleigh hG) hN).2 ⟨f, hf, rfl⟩
  have hden_pos : 0 < (normLapGapDen G) f :=
    normLapGapDen_pos_of_ne_zero (fun w ↦ lt_of_lt_of_le (by omega) (G.minDegree_le_degree w)) hf
  have hsq_lt : ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) ^ 2 < (normLapGapFromOne G) ^ 2 := by
    rw [← hcsq]
    exact pow_lt_pow_left₀ hgap hc0 two_ne_zero
  rw [normLapGapRayleigh_apply, le_div_iff₀ hden_pos] at hleast
  exact (mul_lt_mul_of_pos_right hsq_lt hden_pos).trans_le hleast

/-- Under `G.Connected`, `3 ≤ Fintype.card V`, `3 ≤ G.minDegree`, and
`√(G.minDegree - 1) / G.minDegree < G.normLapGapFromOne`, any two distinct vertices `u ≠ v` have
nonempty neighborhood symmetric difference `symmDiff (G.neighborFinset u) (G.neighborFinset v)`. -/
theorem Connected.symmDiff_neighborFinset_nonempty_of_sqrt_minDegree_lt [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : 3 ≤ G.minDegree)
    (hgap : Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) < (normLapGapFromOne G))
    {u v : V} (huv : u ≠ v) :
    (symmDiff (G.neighborFinset u) (G.neighborFinset v)).Nonempty := by
  obtain ⟨hc0, _⟩ := sqrt_sub_one_div_nonneg_and_sq hd
  exact symmDiff_neighborFinset_nonempty_of_lt_normLapGapFromOne
    (connected_degree_pos_of_three_le hG hN) hc0 hgap huv

/-- Under `G.Connected`, `3 ≤ Fintype.card V`, `3 ≤ G.minDegree`, and
`√(G.minDegree - 1) / G.minDegree < G.normLapGapFromOne`, any two distinct vertices `u ≠ v` with
`(G.neighborFinset u ∩ G.neighborFinset v).Nonempty` satisfy
`2 * ((d - 1) / d ^ 2) < ∑ w ∈ N(u) ∆ N(v), ((deg w)⁻¹ - (d - 1) / d ^ 2)`. -/
theorem Connected.two_mul_minDegree_sub_one_div_sq_lt_sum_symmDiff [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : 3 ≤ G.minDegree)
    (hgap : Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) < (normLapGapFromOne G))
    {u v : V} (huv : u ≠ v) (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) :
    2 * (((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) ^ 2) <
      ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
        ((G.degree w : ℝ)⁻¹ - ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) ^ 2) := by
  obtain ⟨hc0, hcsq⟩ := sqrt_sub_one_div_nonneg_and_sq hd
  have h := two_mul_sq_lt_sum_symmDiff_of_lt_normLapGapFromOne
    (connected_degree_pos_of_three_le hG hN) hc0 hgap huv hinter
  rwa [hcsq] at h

private lemma inv_sub_minDegree_ratio_nonpos {d k : ℕ} (hd : 3 ≤ d) (hk : d + 2 ≤ k) :
    (k : ℝ)⁻¹ - ((d : ℝ) - 1) / (d : ℝ) ^ 2 ≤ 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hk_ge : (d : ℝ) + 2 ≤ k := by exact_mod_cast hk
  have hinv_le : (k : ℝ)⁻¹ ≤ ((d : ℝ) + 2)⁻¹ := inv_anti₀ hd2_pos hk_ge
  have hd_ge3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hdiff : ((d : ℝ) + 2)⁻¹ - ((d : ℝ) - 1) / (d : ℝ) ^ 2 =
      (2 - (d : ℝ)) / (((d : ℝ) + 2) * (d : ℝ) ^ 2) := by
    field_simp [hd_pos.ne', hd2_pos.ne']
    ring
  have hneg : (2 - (d : ℝ)) / (((d : ℝ) + 2) * (d : ℝ) ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

private lemma inv_sub_minDegree_ratio_le_inv_sq {d k : ℕ} (hd : 3 ≤ d) (hk : d ≤ k) :
    (k : ℝ)⁻¹ - ((d : ℝ) - 1) / (d : ℝ) ^ 2 ≤ 1 / (d : ℝ) ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hk_ge : (d : ℝ) ≤ k := by exact_mod_cast hk
  have hinv_le : (k : ℝ)⁻¹ ≤ (d : ℝ)⁻¹ := inv_anti₀ hd_pos hk_ge
  have hid : (d : ℝ)⁻¹ - ((d : ℝ) - 1) / (d : ℝ) ^ 2 = 1 / (d : ℝ) ^ 2 := by
    field_simp [hd_pos.ne']
    ring
  linarith

/-- Lower bound on low-degree vertices in `N(u) ∆ N(v)`: if a connected graph `G` on at least `3`
vertices with `d = G.minDegree ≥ 3` satisfies `√(d - 1) / d < G.normLapGapFromOne` and distinct
`u ≠ v` share a common neighbor, then `N(u) ∆ N(v)` contains at least `2 * d - 1` vertices of
degree `d` or `d + 1`. -/
theorem Connected.two_mul_minDegree_sub_one_le_card_filter_symmDiff [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : 3 ≤ G.minDegree)
    (hgap : Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) < (normLapGapFromOne G))
    {u v : V} (huv : u ≠ v) (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) :
    2 * G.minDegree - 1 ≤
      #((symmDiff (G.neighborFinset u) (G.neighborFinset v)).filter
        fun w ↦ G.degree w = G.minDegree ∨ G.degree w = G.minDegree + 1) := by
  by_contra! hlt
  set d : ℕ := G.minDegree
  set q : ℝ := ((d : ℝ) - 1) / (d : ℝ) ^ 2
  set S := symmDiff (G.neighborFinset u) (G.neighborFinset v)
  set A := S.filter fun w ↦ G.degree w = d ∨ G.degree w = d + 1
  have hcard_le : #A ≤ 2 * d - 2 := by omega
  have hcard_real : (#A : ℝ) ≤ 2 * (d : ℝ) - 2 := by
    have hsub : ((2 * d - 2 : ℕ) : ℝ) = 2 * (d : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    exact hsub ▸ Nat.cast_le.mpr hcard_le
  have hsplit := (Finset.sum_filter_add_sum_filter_not S
    (fun w ↦ G.degree w = d ∨ G.degree w = d + 1)
    (fun w ↦ (G.degree w : ℝ)⁻¹ - q)).symm
  have hnot_le :
      ∑ w ∈ S.filter (fun w ↦ ¬ (G.degree w = d ∨ G.degree w = d + 1)),
        ((G.degree w : ℝ)⁻¹ - q) ≤ 0 := by
    refine Finset.sum_nonpos fun w hw ↦ ?_
    have hnotP := (Finset.mem_filter.mp hw).2
    have hmin : d ≤ G.degree w := G.minDegree_le_degree w
    exact inv_sub_minDegree_ratio_nonpos hd (by omega)
  have hP_le : ∑ w ∈ A, ((G.degree w : ℝ)⁻¹ - q) ≤ 2 * q := by
    calc ∑ w ∈ A, ((G.degree w : ℝ)⁻¹ - q)
        ≤ ∑ _w ∈ A, (1 / (d : ℝ) ^ 2) :=
          Finset.sum_le_sum fun w _ ↦ inv_sub_minDegree_ratio_le_inv_sq hd (G.minDegree_le_degree w)
      _ = (#A : ℝ) * (1 / (d : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (d : ℝ) - 2) * (1 / (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = 2 * q := by dsimp [q]; ring
  have hgt := (Connected.two_mul_minDegree_sub_one_div_sq_lt_sum_symmDiff hG) hN hd hgap huv hinter
  change 2 * q < ∑ w ∈ S, ((G.degree w : ℝ)⁻¹ - q) at hgt
  linarith

/-- Refined minimum-degree count in `N(u) ∆ N(v)`: if a connected graph `G` on at least `3`
vertices with `d = G.minDegree ≥ 3` satisfies `√(d - 1) / d < G.normLapGapFromOne`, distinct
`u ≠ v` share a common neighbor, and `N(u) ∆ N(v)` has at most `2 * d` vertices of degree `d` or
`d + 1`, then `N(u) ∆ N(v)` has at least `2 * d - 3` vertices of degree `d`. -/
theorem Connected.two_mul_minDegree_sub_three_le_card_filter_eq_minDegree [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : 3 ≤ G.minDegree)
    (hgap : Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) < (normLapGapFromOne G))
    {u v : V} (huv : u ≠ v) (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)
    (hcard_le :
      #((symmDiff (G.neighborFinset u) (G.neighborFinset v)).filter
        fun w ↦ G.degree w = G.minDegree ∨ G.degree w = G.minDegree + 1) ≤ 2 * G.minDegree) :
    2 * G.minDegree - 3 ≤
      #((symmDiff (G.neighborFinset u) (G.neighborFinset v)).filter
        fun w ↦ G.degree w = G.minDegree) := by
  by_contra! hlt
  set d : ℕ := G.minDegree
  set q : ℝ := ((d : ℝ) - 1) / (d : ℝ) ^ 2
  set S := symmDiff (G.neighborFinset u) (G.neighborFinset v)
  set P : V → Prop := fun w ↦ G.degree w = d ∨ G.degree w = d + 1
  set B := S.filter fun w ↦ G.degree w = d
  set C := S.filter fun w ↦ G.degree w = d + 1
  have hB_nat : #B ≤ 2 * d - 4 := by omega
  have hB_real : (#B : ℝ) ≤ 2 * (d : ℝ) - 4 := by
    have hsub : ((2 * d - 4 : ℕ) : ℝ) = 2 * (d : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    exact hsub ▸ Nat.cast_le.mpr hB_nat
  have hC_sub : C ⊆ S.filter P := fun w hw ↦ by
    simp only [C, P, Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, Or.inr hw.2⟩
  have hC_real : (#C : ℝ) ≤ 2 * (d : ℝ) := by
    exact_mod_cast (Finset.card_le_card hC_sub).trans hcard_le
  have hBC_eq : S.filter P = B ∪ C := by
    ext w; simp only [B, C, P, Finset.mem_filter, Finset.mem_union]; tauto
  have hBC_disj : Disjoint B C := Finset.disjoint_left.mpr fun w hB hC ↦ by
    have h1 := (Finset.mem_filter.mp hB).2
    have h2 := (Finset.mem_filter.mp hC).2
    omega
  have hsplit := (Finset.sum_filter_add_sum_filter_not S P
    (fun w ↦ (G.degree w : ℝ)⁻¹ - q)).symm
  have hnot_le : ∑ w ∈ S.filter (fun w ↦ ¬ P w), ((G.degree w : ℝ)⁻¹ - q) ≤ 0 := by
    refine Finset.sum_nonpos fun w hw ↦ ?_
    have hnotP : ¬ (G.degree w = d ∨ G.degree w = d + 1) := (Finset.mem_filter.mp hw).2
    have hmin : d ≤ G.degree w := G.minDegree_le_degree w
    exact inv_sub_minDegree_ratio_nonpos hd (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hB_sum : ∑ w ∈ B, ((G.degree w : ℝ)⁻¹ - q) ≤ (2 * (d : ℝ) - 4) / (d : ℝ) ^ 2 := by
    have hval : ∀ w ∈ B, (G.degree w : ℝ)⁻¹ - q = 1 / (d : ℝ) ^ 2 := fun w hw ↦ by
      rw [(Finset.mem_filter.mp hw).2]
      dsimp [q]; field_simp [hd_pos.ne']; ring
    calc ∑ w ∈ B, ((G.degree w : ℝ)⁻¹ - q)
        = ∑ _w ∈ B, (1 / (d : ℝ) ^ 2) := Finset.sum_congr rfl hval
      _ = (#B : ℝ) * (1 / (d : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (d : ℝ) - 4) * (1 / (d : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hB_real (by positivity)
      _ = (2 * (d : ℝ) - 4) / (d : ℝ) ^ 2 := by ring
  have hC_sum : ∑ w ∈ C, ((G.degree w : ℝ)⁻¹ - q) ≤ 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
    have hval : ∀ w ∈ C, (G.degree w : ℝ)⁻¹ - q = 1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1)) :=
      fun w hw ↦ by
        rw [(Finset.mem_filter.mp hw).2, Nat.cast_add, Nat.cast_one]
        dsimp [q]; field_simp [hd_pos.ne', hd1_pos.ne']; ring
    calc ∑ w ∈ C, ((G.degree w : ℝ)⁻¹ - q)
        = ∑ _w ∈ C, (1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1))) := Finset.sum_congr rfl hval
      _ = (#C : ℝ) * (1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (d : ℝ)) * (1 / ((d : ℝ) ^ 2 * ((d : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hC_real (by positivity)
      _ = 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by field_simp [hd_pos.ne', hd1_pos.ne']
  have htwo_lt : 2 / ((d : ℝ) * ((d : ℝ) + 1)) < 2 / (d : ℝ) ^ 2 := by
    have hsq_lt : (d : ℝ) ^ 2 < (d : ℝ) * ((d : ℝ) + 1) := by nlinarith
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) hsq_lt
  have hP_lt : ∑ w ∈ S.filter P, ((G.degree w : ℝ)⁻¹ - q) < 2 * q := by
    rw [hBC_eq, Finset.sum_union hBC_disj]
    calc ∑ w ∈ B, ((G.degree w : ℝ)⁻¹ - q) + ∑ w ∈ C, ((G.degree w : ℝ)⁻¹ - q)
        ≤ (2 * (d : ℝ) - 4) / (d : ℝ) ^ 2 + 2 / ((d : ℝ) * ((d : ℝ) + 1)) :=
          add_le_add hB_sum hC_sum
      _ < (2 * (d : ℝ) - 4) / (d : ℝ) ^ 2 + 2 / (d : ℝ) ^ 2 := by linarith
      _ = 2 * q := by dsimp [q]; ring
  have hgt := (Connected.two_mul_minDegree_sub_one_div_sq_lt_sum_symmDiff hG) hN hd hgap huv hinter
  change 2 * q < ∑ w ∈ S, ((G.degree w : ℝ)⁻¹ - q) at hgt
  linarith

private lemma exists_pair_in_sdiff_filter [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} {Q : V → Prop} [DecidablePred Q]
    (h2 : 2 ≤ #((G.neighborFinset a \ G.neighborFinset b).filter Q)) :
    ∃ u v : V, u ≠ v ∧ (G.neighborFinset u ∩ G.neighborFinset v).Nonempty ∧ Q u ∧ Q v := by
  have h1 : 1 < #((G.neighborFinset a \ G.neighborFinset b).filter Q) := by omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1
  have huN : u ∈ G.neighborFinset a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).1
  have hvN : v ∈ G.neighborFinset a := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).1).1
  have ha_u : a ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u a).mpr ((G.mem_neighborFinset a u).mp huN).symm
  have ha_v : a ∈ G.neighborFinset v :=
    (G.mem_neighborFinset v a).mpr ((G.mem_neighborFinset a v).mp hvN).symm
  exact ⟨u, v, huv, ⟨a, Finset.mem_inter.mpr ⟨ha_u, ha_v⟩⟩,
    (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩

omit [Fintype V] in
private lemma card_filter_symmDiff_eq_add [DecidableEq V] (A B : Finset V) (Q : V → Prop)
    [DecidablePred Q] :
    #((symmDiff A B).filter Q) = #((A \ B).filter Q) + #((B \ A).filter Q) := by
  rw [Finset.symmDiff_def, Finset.filter_union,
    Finset.card_union_of_disjoint (disjoint_sdiff_sdiff.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]

omit [Fintype V] in
private lemma card_symmDiff_add_two_mul_card_inter_nat [DecidableEq V] (A B : Finset V) :
    #(symmDiff A B) + 2 * #(A ∩ B) = #A + #B := by
  have hA : #A = #(A \ B) + #(A ∩ B) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter A B),
      Finset.sdiff_union_inter]
  have hB : #B = #(B \ A) + #(A ∩ B) := by
    rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hsymm : #(symmDiff A B) = #(A \ B) + #(B \ A) := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  omega

/-- Existence of a pair of vertices of degree `d` or `d + 1` sharing a common neighbor when
`√(d - 1) / d < G.normLapGapFromOne` (`d = G.minDegree ≥ 3`). -/
theorem Connected.exists_inter_nonempty_degree_eq_minDegree_or_succ [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : 3 ≤ G.minDegree)
    (hgap : Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) < (normLapGapFromOne G)) :
    ∃ u v : V,
      u ≠ v ∧ (G.neighborFinset u ∩ G.neighborFinset v).Nonempty ∧
        (G.degree u = G.minDegree ∨ G.degree u = G.minDegree + 1) ∧
        (G.degree v = G.minDegree ∨ G.degree v = G.minDegree + 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w'⟩ := (inferInstance : Nonempty V)
  have hcard_w' : 1 < #(G.neighborFinset w') := by
    rw [G.card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by omega : 1 < G.minDegree) (G.minDegree_le_degree w')
  obtain ⟨u', hu', v', hv', hu'v'⟩ := Finset.one_lt_card.mp hcard_w'
  have hw'_inter : (G.neighborFinset u' ∩ G.neighborFinset v').Nonempty :=
    ⟨w', Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset u' w').mpr ((G.mem_neighborFinset w' u').mp hu').symm,
        (G.mem_neighborFinset v' w').mpr ((G.mem_neighborFinset w' v').mp hv').symm⟩⟩
  have h16 := (Connected.two_mul_minDegree_sub_one_le_card_filter_symmDiff hG) hN hd hgap
    hu'v' hw'_inter
  rw [card_filter_symmDiff_eq_add] at h16
  rcases (by omega :
      G.minDegree ≤ #((G.neighborFinset u' \ G.neighborFinset v').filter
        fun w ↦ G.degree w = G.minDegree ∨ G.degree w = G.minDegree + 1) ∨
      G.minDegree ≤ #((G.neighborFinset v' \ G.neighborFinset u').filter
        fun w ↦ G.degree w = G.minDegree ∨ G.degree w = G.minDegree + 1)) with hleft | hright
  · exact exists_pair_in_sdiff_filter ((by omega : 2 ≤ G.minDegree).trans hleft)
  · exact exists_pair_in_sdiff_filter ((by omega : 2 ≤ G.minDegree).trans hright)

/-- Existence of a pair of vertices of minimum degree `d = G.minDegree` sharing a common neighbor
when `√(d - 1) / d < G.normLapGapFromOne` (`d ≥ 3`). -/
theorem Connected.exists_inter_nonempty_degree_eq_minDegree [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : 3 ≤ G.minDegree)
    (hgap : Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) < (normLapGapFromOne G)) :
    ∃ u v : V,
      u ≠ v ∧ (G.neighborFinset u ∩ G.neighborFinset v).Nonempty ∧
        G.degree u = G.minDegree ∧ G.degree v = G.minDegree := by
  obtain ⟨u', v', hu'v', hinter, hdu', hdv'⟩ :=
    (Connected.exists_inter_nonempty_degree_eq_minDegree_or_succ hG) hN hd hgap
  have hinter_pos : 1 ≤ #(G.neighborFinset u' ∩ G.neighborFinset v') :=
    Finset.card_pos.mpr hinter
  have hsymm_le : #(symmDiff (G.neighborFinset u') (G.neighborFinset v')) ≤ 2 * G.minDegree := by
    have hsum := card_symmDiff_add_two_mul_card_inter_nat
      (G.neighborFinset u') (G.neighborFinset v')
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hsum
    omega
  have hfilt_le :
      #((symmDiff (G.neighborFinset u') (G.neighborFinset v')).filter
        fun w ↦ G.degree w = G.minDegree ∨ G.degree w = G.minDegree + 1) ≤ 2 * G.minDegree :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hsymm_le
  have h17 := (Connected.two_mul_minDegree_sub_three_le_card_filter_eq_minDegree hG)
    hN hd hgap hu'v' hinter hfilt_le
  rw [card_filter_symmDiff_eq_add] at h17
  rcases (by omega :
      2 ≤ #((G.neighborFinset u' \ G.neighborFinset v').filter
        fun w ↦ G.degree w = G.minDegree) ∨
      2 ≤ #((G.neighborFinset v' \ G.neighborFinset u').filter
        fun w ↦ G.degree w = G.minDegree)) with hleft | hright
  · exact exists_pair_in_sdiff_filter hleft
  · exact exists_pair_in_sdiff_filter hright

/-- For every natural number `d ≥ 3`, `√(d - 1) / d < 1 / 2`. -/
theorem sqrt_sub_one_div_lt_half_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    Real.sqrt ((d : ℝ) - 1) / (d : ℝ) < 1 / 2 := by
  have hd_ge3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hd1_nn : 0 ≤ (d : ℝ) - 1 := by linarith
  have hsq_lt : (2 * Real.sqrt ((d : ℝ) - 1)) ^ 2 < (d : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hd1_nn]
    have hpos : 0 < ((d : ℝ) - 2) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  have hlt : 2 * Real.sqrt ((d : ℝ) - 1) < d :=
    lt_of_pow_lt_pow_left₀ 2 hd_pos.le hsq_lt
  rw [div_lt_div_iff₀ hd_pos zero_lt_two]
  linarith

/-- Main upper bound for minimum degree `d ≥ 3`: for any connected finite simple graph `G` on
`3 ≤ Fintype.card V` vertices with `3 ≤ G.minDegree`,
`G.normLapGapFromOne ≤ √(G.minDegree - 1) / G.minDegree`. -/
theorem Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div_of_three_le {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : 3 ≤ G.minDegree) :
    (normLapGapFromOne G) ≤ Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) := by
  let _ := Classical.decEq V
  by_contra! hgap
  obtain ⟨u, v, huv, hinter, hdu, hdv⟩ :=
    (Connected.exists_inter_nonempty_degree_eq_minDegree hG) hN hd hgap
  have hinter_pos : 1 ≤ #(G.neighborFinset u ∩ G.neighborFinset v) :=
    Finset.card_pos.mpr hinter
  have hsymm_le : #(symmDiff (G.neighborFinset u) (G.neighborFinset v)) ≤ 2 * G.minDegree - 2 := by
    have hsum := card_symmDiff_add_two_mul_card_inter_nat
      (G.neighborFinset u) (G.neighborFinset v)
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree, hdu, hdv] at hsum
    omega
  have hfilt_le :
      #((symmDiff (G.neighborFinset u) (G.neighborFinset v)).filter
        fun w ↦ G.degree w = G.minDegree ∨ G.degree w = G.minDegree + 1) ≤
        2 * G.minDegree - 2 :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans hsymm_le
  have h16 := (Connected.two_mul_minDegree_sub_one_le_card_filter_symmDiff hG) hN hd hgap huv hinter
  omega

/-- Strict sub-extremality for minimum degree `d ≥ 3`: for any connected finite simple graph `G` on
`3 ≤ Fintype.card V` vertices with `3 ≤ G.minDegree`, `G.normLapGapFromOne < 1 / 2`. -/
theorem Connected.normLapGapFromOne_lt_half_of_three_le_minDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : 3 ≤ G.minDegree) :
    (normLapGapFromOne G) < 1 / 2 :=
  ((Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div_of_three_le hG) hN hd).trans_lt
    (sqrt_sub_one_div_lt_half_of_three_le hd)

/-- Combined statement for minimum degree `d ≥ 3`: for any connected finite simple graph `G` on
`3 ≤ Fintype.card V` vertices with `3 ≤ G.minDegree`,
`G.normLapGapFromOne ≤ √(G.minDegree - 1) / G.minDegree` and
`√(G.minDegree - 1) / G.minDegree < 1 / 2`. -/
theorem Connected.normLapGapFromOne_le_and_lt_half_of_three_le_minDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : 3 ≤ G.minDegree) :
    (normLapGapFromOne G) ≤ Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) ∧
      Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) < 1 / 2 :=
  ⟨(Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div_of_three_le hG) hN hd,
    sqrt_sub_one_div_lt_half_of_three_le hd⟩

end MinDegreeThree

end Papers.arxiv_2110_08751

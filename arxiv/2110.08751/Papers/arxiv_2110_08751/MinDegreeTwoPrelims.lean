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

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Papers.arxiv_2110_08751.MinDegreeThree
public import Papers.arxiv_2110_08751.PetalBookGraphs

/-!
# Minimum-Degree `d = 2` Preliminaries: Cycles, Degree-2 Chains, and Degree-3 Exclusion

This module formalizes the preliminary propositions and structural lemmas of Section 3.2.2
(minimum degree `d = 2`) in Jürgen Jost, Raffaella Mulas, and Dong Zhang, *Petals and books: The
largest Laplacian spectral gap from 1* (`arXiv:2110.08751v5`):
1. Cycle spectral gap (`normLapGapFromOne_cycleGraph_eq_half_iff`): `ε(C_N) = 1 / 2` iff
   `N = 3 ∨ N = 6` (`N ≥ 3`).
2. Three consecutive degree-2 vertices force `C₃` or `C₆` (hence a petal or book graph).
3. Every degree-2 vertex has a degree-2 neighbor, and adjacent degree-2 vertices exist.
4. A degree-`(2, 2, 3)` path forces `bipartiteBookGraph 3` (the `8`-vertex `3`-book graph).
5. Outside `bipartiteBookGraph 3` (and hence outside bipartite book graphs), no vertex has degree
   `3`.

## Main declarations

- `normLapGapFromOne_cycleGraph_three`, `normLapGapFromOne_cycleGraph_six`,
  `normLapGapFromOne_cycleGraph_lt_half`, `normLapGapFromOne_cycleGraph_eq_half_iff`.
- `Connected.nonempty_iso_cycleGraph_three_or_six_of_path_deg_two`,
  `Connected.isPetalGraph_or_isBipartiteBookGraph_of_path_deg_two`.
- `Connected.exists_adj_degree_eq_two_of_degree_eq_two`, `Connected.exists_adj_degree_eq_two`.
- `Connected.nonempty_iso_bipartiteBookGraph_three_of_path_deg_two_two_three`,
  `Connected.isBipartiteBookGraph_of_path_deg_two_two_three`.
- `Connected.degree_ne_three_of_not_iso_book`,
  `Connected.degree_ne_three_of_not_isBipartiteBookGraph`.

## Implementation notes

- In the proof of Proposition 27 (``, `Gap1.tex` line 752, case `deg z = 4`), the
  test function written as `f(z_2) := f(u) := -1`, `f(z) := 1` is a typo for
  `f(z_2) = f(v) = -1`, `f(z) = 1` (which yields the displayed bound
  `1/3 + 3·(1/2) ≥ (1/4)(2 + 4 + 2)`), and the subsequent `\eqref{eq:repeat-key-opti}` applies to
  `(z_1, u)` (sharing `z`), not `(z_2, v)`.

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`, Section 3.2.2):
- Proposition 23 (``, lines 644–670): `normLapGapFromOne_cycleGraph_*`.
- Proposition 24 (``, lines 674–679):
  `Connected.nonempty_iso_cycleGraph_three_or_six_of_path_deg_two`,
  `Connected.isPetalGraph_or_isBipartiteBookGraph_of_path_deg_two`.
- Lemma 25 (``, lines 683–690) and Lemma 26 (``, lines 713–738):
  `Connected.exists_adj_degree_eq_two`, `Connected.exists_adj_degree_eq_two_of_degree_eq_two`.
- Proposition 27 (``, lines 740–754):
  `Connected.nonempty_iso_bipartiteBookGraph_three_of_path_deg_two_two_three`,
  `Connected.isBipartiteBookGraph_of_path_deg_two_two_three`.
- Lemma 28 (``, lines 758–767): `Connected.degree_ne_three_of_not_iso_book`,
  `Connected.degree_ne_three_of_not_isBipartiteBookGraph`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset
open scoped symmDiff

namespace Papers.arxiv_2110_08751

open SimpleGraph

/-! ### 1. Proposition 23 (``): Spectral Gap of Cycle Graphs `C_N` (`3 ≤ N`) -/

section CycleGraphGap

private lemma mem_range_ascNormLapEigenvalue_cycleGraph_iff {N : ℕ} (hN : 3 ≤ N) (μ : ℝ) :
    μ ∈ Set.range (cycleGraph N).ascNormLapEigenvalue ↔
      ∃ j : ℕ, 2 * j ≤ N ∧ μ = 1 - Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by
  have hreg : (cycleGraph N).IsRegularOfDegree 2 := isRegularOfDegree_cycleGraph hN
  rw [hreg.mem_range_ascNormLapEigenvalue_iff_charpoly (by omega)]
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (mem_roots_charpoly_cycleGraph_iff hN θ).mp hθ
    exact ⟨j, hj, by ring⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨2 * Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)),
      (mem_roots_charpoly_cycleGraph_iff hN _).mpr ⟨j, hj, rfl⟩, by ring⟩

private lemma abs_cos_lt_half_of_mem_Ioo {x : ℝ} (hx1 : Real.pi / 3 < x)
    (hx2 : x < 2 * Real.pi / 3) :
    |Real.cos x| < 1 / 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hupper : Real.cos x < 1 / 2 := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hx1
  have hlower : -(1 / 2 : ℝ) < Real.cos x := by
    have hcos2 : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
      have hsub : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
      rw [hsub, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [← hcos2]
    exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  exact abs_lt.mpr ⟨hlower, hupper⟩
/-- The `3`-cycle `cycleGraph 3` has normalized Laplacian spectral gap `1 / 2` from `1`. -/
theorem normLapGapFromOne_cycleGraph_three :
    normLapGapFromOne (cycleGraph 3) = 1 / 2 := by
  have hcos : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  refine le_antisymm ?_ ?_
  · have hex : (3 / 2 : ℝ) ∈ Set.range (cycleGraph 3).ascNormLapEigenvalue :=
      (mem_range_ascNormLapEigenvalue_cycleGraph_iff (by omega) _).mpr
        ⟨1, by omega, by rw [hcos]; norm_num⟩
    calc normLapGapFromOne (cycleGraph 3)
        ≤ |1 - (3 / 2 : ℝ)| := normLapGapFromOne_le_of_mem_range hex
      _ = 1 / 2 := by norm_num
  · rw [normLapGapFromOne_eq_inf' (cycleGraph 3)]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    obtain ⟨j, hj, heq⟩ :=
      (mem_range_ascNormLapEigenvalue_cycleGraph_iff (by omega) _).mp ⟨i, rfl⟩
    rw [heq]
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · norm_num
    · rw [hcos]; norm_num
/-- The `6`-cycle `cycleGraph 6` has normalized Laplacian spectral gap `1 / 2` from `1`. -/
theorem normLapGapFromOne_cycleGraph_six :
    normLapGapFromOne (cycleGraph 6) = 1 / 2 := by
  have h1 : Real.cos (2 * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = 1 / 2 := by
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi / 3 by push_cast; ring,
      Real.cos_pi_div_three]
  have h2 : Real.cos (2 * Real.pi * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi * ((2 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have h3 : Real.cos (2 * Real.pi * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) = -1 := by
    rw [show 2 * Real.pi * ((3 : ℕ) : ℝ) / ((6 : ℕ) : ℝ) = Real.pi by push_cast; ring,
      Real.cos_pi]
  refine le_antisymm ?_ ?_
  · have hex : (1 / 2 : ℝ) ∈ Set.range (cycleGraph 6).ascNormLapEigenvalue :=
      (mem_range_ascNormLapEigenvalue_cycleGraph_iff (by omega) _).mpr
        ⟨1, by omega, by rw [h1]; norm_num⟩
    calc normLapGapFromOne (cycleGraph 6)
        ≤ |1 - (1 / 2 : ℝ)| := normLapGapFromOne_le_of_mem_range hex
      _ = 1 / 2 := by norm_num
  · rw [normLapGapFromOne_eq_inf' (cycleGraph 6)]
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    obtain ⟨j, hj, heq⟩ :=
      (mem_range_ascNormLapEigenvalue_cycleGraph_iff (by omega) _).mp ⟨i, rfl⟩
    rw [heq]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · norm_num
    · rw [h1]; norm_num
    · rw [h2]; norm_num
    · rw [h3]; norm_num
/-- For every `N ≥ 3` with `N ≠ 3` and `N ≠ 6`, the cycle graph `cycleGraph N` satisfies
`normLapGapFromOne (cycleGraph N) < 1 / 2`. -/
theorem normLapGapFromOne_cycleGraph_lt_half {N : ℕ} (hN : 3 ≤ N) (h3 : N ≠ 3) (h6 : N ≠ 6) :
    normLapGapFromOne (cycleGraph N) < 1 / 2 := by
  have hcos_lt : ∀ j : ℕ, 2 * j ≤ N →
      |Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ))| < 1 / 2 →
      normLapGapFromOne (cycleGraph N) < 1 / 2 := fun j hj hlt ↦ by
    have hmem := (mem_range_ascNormLapEigenvalue_cycleGraph_iff hN
      (1 - Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)))).mpr ⟨j, hj, rfl⟩
    calc normLapGapFromOne (cycleGraph N)
        ≤ |1 - (1 - Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)))| :=
          normLapGapFromOne_le_of_mem_range hmem
      _ = |Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ))| := by rw [sub_sub_cancel]
      _ < 1 / 2 := hlt
  rcases (by omega : N = 4 ∨ N = 5 ∨ 7 ≤ N) with rfl | rfl | h7
  · refine hcos_lt 1 (by omega) ?_
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two]; norm_num
  · exact hcos_lt 1 (by omega) (abs_cos_lt_half_of_mem_Ioo (by push_cast; linarith [Real.pi_pos])
      (by push_cast; linarith [Real.pi_pos]))
  · let j : ℕ := (N + 1) / 4
    have hlo_real : (N : ℝ) < 6 * (j : ℝ) := by exact_mod_cast (by dsimp [j]; omega : N < 6 * j)
    have hhi_real : 3 * (j : ℝ) < (N : ℝ) := by exact_mod_cast (by dsimp [j]; omega : 3 * j < N)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hpi : 0 < Real.pi := Real.pi_pos
    exact hcos_lt j (by dsimp [j]; omega) (abs_cos_lt_half_of_mem_Ioo
      (by rw [div_lt_div_iff₀ (by norm_num) hN_pos]; nlinarith)
      (by rw [div_lt_div_iff₀ hN_pos (by norm_num)]; nlinarith))
/-- For every `N ≥ 3`, the cycle graph `cycleGraph N` has normalized Laplacian spectral gap `1 / 2`
from `1` if and only if `N = 3 ∨ N = 6`. -/
theorem normLapGapFromOne_cycleGraph_eq_half_iff {N : ℕ} (hN : 3 ≤ N) :
    normLapGapFromOne (cycleGraph N) = 1 / 2 ↔ N = 3 ∨ N = 6 :=
  ⟨fun heq ↦ by by_contra hnot; push Not at hnot
                linarith [normLapGapFromOne_cycleGraph_lt_half hN hnot.1 hnot.2],
   fun h ↦ h.elim (fun h3 ↦ h3 ▸ normLapGapFromOne_cycleGraph_three)
     (fun h6 ↦ h6 ▸ normLapGapFromOne_cycleGraph_six)⟩
end CycleGraphGap

/-! ### 2. Local Neighborhood Helpers for Degree `2` and `3` Vertices -/

section LocalNeighborhoodHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
private lemma symmDiff_pair_subset {a b d : V} : symmDiff ({a, b} : Finset V) {a, d} ⊆ {b, d} := by
  intro z hz; rw [Finset.mem_symmDiff] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto

omit [Fintype V] in
private lemma symmDiff_pair_triple_subset {a b c d : V} :
    symmDiff ({a, b} : Finset V) {a, c, d} ⊆ {b, c, d} := by
  intro z hz; rw [Finset.mem_symmDiff] at hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto

private lemma neighborFinset_eq_pair_of_degree_two {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a : V} (hv : G.degree v = 2) (hva : G.Adj v a) :
    ∃ b : V, b ≠ a ∧ G.Adj v b ∧ G.neighborFinset v = {a, b} := by
  have ha_mem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr hva
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp (show #((G.neighborFinset v).erase a) = 1 by
    rw [Finset.card_erase_of_mem ha_mem, G.card_neighborFinset_eq_degree, hv])
  have hb_mem : b ∈ (G.neighborFinset v).erase a := hb ▸ Finset.mem_singleton_self b
  refine ⟨b, (Finset.mem_erase.mp hb_mem).1,
    (G.mem_neighborFinset v b).mp (Finset.mem_erase.mp hb_mem).2, ?_⟩
  rw [← Finset.insert_erase ha_mem, hb]

private lemma neighborFinset_eq_pair_of_adj_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b : V} (hv : G.degree v = 2) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) :
    G.neighborFinset v = {a, b} := by
  exact (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (G.mem_neighborFinset v x).mpr hva
    · exact (G.mem_neighborFinset v x).mpr hvb) (by
    rw [Finset.card_pair hab, G.card_neighborFinset_eq_degree, hv])).symm

private lemma neighborFinset_eq_triple_of_degree_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a : V} (hv : G.degree v = 3) (hva : G.Adj v a) :
    ∃ b c : V, b ≠ a ∧ c ≠ a ∧ b ≠ c ∧ G.Adj v b ∧ G.Adj v c ∧
      G.neighborFinset v = {a, b, c} := by
  have ha_mem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr hva
  obtain ⟨b, c, hbc, hpair⟩ := Finset.card_eq_two.mp (show #((G.neighborFinset v).erase a) = 2 by
    rw [Finset.card_erase_of_mem ha_mem, G.card_neighborFinset_eq_degree, hv])
  have hb := Finset.mem_erase.mp (hpair ▸ Finset.mem_insert_self b {c})
  have hc := Finset.mem_erase.mp (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  exact ⟨b, c, hb.1, hc.1, hbc, (G.mem_neighborFinset v b).mp hb.2,
    (G.mem_neighborFinset v c).mp hc.2, by rw [← Finset.insert_erase ha_mem, hpair]⟩

private lemma neighborFinset_eq_triple_of_degree_three_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b : V} (hv : G.degree v = 3) (hva : G.Adj v a) (hvb : G.Adj v b) (hab : a ≠ b) :
    ∃ c : V, c ≠ a ∧ c ≠ b ∧ G.Adj v c ∧ G.neighborFinset v = {a, b, c} := by
  have ha_mem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr hva
  have hb_mem : b ∈ (G.neighborFinset v).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, (G.mem_neighborFinset v b).mpr hvb⟩
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show #(((G.neighborFinset v).erase a).erase b) = 1 by
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem,
      G.card_neighborFinset_eq_degree, hv])
  have hc1 := Finset.mem_erase.mp (hc ▸ Finset.mem_singleton_self c)
  have hc2 := Finset.mem_erase.mp hc1.2
  exact ⟨c, hc2.1, hc1.1, (G.mem_neighborFinset v c).mp hc2.2,
    by rw [← Finset.insert_erase ha_mem, ← Finset.insert_erase hb_mem, hc]⟩

private lemma neighborFinset_eq_triple_of_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b c : V} (hv : G.degree v = 3) (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    G.neighborFinset v = {a, b, c} :=
  (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset v x).mpr hva
    · exact (G.mem_neighborFinset v x).mpr hvb
    · exact (G.mem_neighborFinset v x).mpr hvc) (by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc,
      G.card_neighborFinset_eq_degree, hv])).symm

omit [DecidableEq V] in
private lemma inv_deg_sub_quarter_le_quarter {G : SimpleGraph V} [DecidableRel G.Adj]
    (hd : G.minDegree = 2) (w : V) :
    (G.degree w : ℝ)⁻¹ - 1 / 4 ≤ 1 / 4 := by
  have h2 : (2 : ℝ) ≤ G.degree w := by
    have := G.minDegree_le_degree w; exact_mod_cast (by omega : 2 ≤ G.degree w)
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2]

omit [DecidableEq V] in
private lemma inv_deg_sub_quarter_le_twelfth {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V} (hw : 3 ≤ G.degree w) :
    (G.degree w : ℝ)⁻¹ - 1 / 4 ≤ 1 / 12 := by
  have h3 : (3 : ℝ) ≤ G.degree w := by exact_mod_cast hw
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 3) h3]

omit [DecidableEq V] in
private lemma inv_deg_sub_quarter_nonpos {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V} (hw : 4 ≤ G.degree w) :
    (G.degree w : ℝ)⁻¹ - 1 / 4 ≤ 0 := by
  have h4 : (4 : ℝ) ≤ G.degree w := by exact_mod_cast hw
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4]

omit [DecidableEq V] in
private lemma sum_inv_deg_sub_quarter_le_twelfth_mul_card_deg_three {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} (hge3 : ∀ x ∈ S, 3 ≤ G.degree x) :
    ∑ x ∈ S, ((G.degree x : ℝ)⁻¹ - 1 / 4) ≤ (#(S.filter fun x ↦ G.degree x = 3) : ℝ) / 12 := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun x ↦ G.degree x = 3)]
  have hnot : ∑ x ∈ S.filter (fun x ↦ ¬ G.degree x = 3), ((G.degree x : ℝ)⁻¹ - 1 / 4) ≤ 0 :=
    Finset.sum_nonpos fun x hx ↦ inv_deg_sub_quarter_nonpos (by
      have := hge3 x (Finset.mem_filter.mp hx).1; have := (Finset.mem_filter.mp hx).2; omega)
  have h3 : ∑ x ∈ S.filter (fun x ↦ G.degree x = 3), ((G.degree x : ℝ)⁻¹ - 1 / 4) =
      (#(S.filter fun x ↦ G.degree x = 3) : ℝ) / 12 := by
    calc ∑ x ∈ S.filter (fun x ↦ G.degree x = 3), ((G.degree x : ℝ)⁻¹ - 1 / 4)
        = ∑ _x ∈ S.filter (fun x ↦ G.degree x = 3), (1 / 12 : ℝ) :=
          Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]; norm_num
      _ = (#(S.filter fun x ↦ G.degree x = 3) : ℝ) / 12 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

private lemma card_symmDiff_le_four_of_deg_three {G : SimpleGraph V} [DecidableRel G.Adj]
    {a b : V} (hda : G.degree a = 3) (hdb : G.degree b = 3)
    (hinter : (G.neighborFinset a ∩ G.neighborFinset b).Nonempty) :
    #(symmDiff (G.neighborFinset a) (G.neighborFinset b)) ≤ 4 := by
  have hA : #(G.neighborFinset a) =
      #(G.neighborFinset a \ G.neighborFinset b) +
        #(G.neighborFinset a ∩ G.neighborFinset b) := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hB : #(G.neighborFinset b) =
      #(G.neighborFinset b \ G.neighborFinset a) +
        #(G.neighborFinset a ∩ G.neighborFinset b) := by
    rw [Finset.inter_comm, ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter _ _),
      Finset.sdiff_union_inter]
  have hsymm : #(symmDiff (G.neighborFinset a) (G.neighborFinset b)) =
      #(G.neighborFinset a \ G.neighborFinset b) +
        #(G.neighborFinset b \ G.neighborFinset a) := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have hinter_pos := Finset.card_pos.mpr hinter
  rw [G.card_neighborFinset_eq_degree, hda] at hA
  rw [G.card_neighborFinset_eq_degree, hdb] at hB
  omega

private lemma exists_deg_two_in_symmDiff_of_deg_three {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2) {a b : V} (hab : a ≠ b)
    (hda : G.degree a = 3) (hdb : G.degree b = 3)
    (hinter : (G.neighborFinset a ∩ G.neighborFinset b).Nonempty) :
    ∃ x ∈ symmDiff (G.neighborFinset a) (G.neighborFinset b), G.degree x = 2 := by
  have hsum := (Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half hG) hN hε.symm.le
    hab hinter
  have hcard := card_symmDiff_le_four_of_deg_three hda hdb hinter
  by_contra! hall
  have hle :
      ∑ x ∈ symmDiff (G.neighborFinset a) (G.neighborFinset b),
          ((G.degree x : ℝ)⁻¹ - 1 / 4) ≤ 1 / 3 := by
    calc ∑ x ∈ symmDiff (G.neighborFinset a) (G.neighborFinset b), ((G.degree x : ℝ)⁻¹ - 1 / 4)
        ≤ ∑ _x ∈ symmDiff (G.neighborFinset a) (G.neighborFinset b), (1 / 12 : ℝ) :=
          Finset.sum_le_sum fun x hx ↦ inv_deg_sub_quarter_le_twelfth (by
            have := hd ▸ G.minDegree_le_degree x; have := hall x hx; omega)
      _ = (#(symmDiff (G.neighborFinset a) (G.neighborFinset b)) : ℝ) * (1 / 12) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 / 3 := by
          have : (#(symmDiff (G.neighborFinset a) (G.neighborFinset b)) : ℝ) ≤ 4 := by
            exact_mod_cast hcard
          linarith
  linarith

private lemma degree_eq_two_of_symmDiff_subset_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2) {u v a b : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)
    (hsub : symmDiff (G.neighborFinset u) (G.neighborFinset v) ⊆ {a, b}) :
    a ≠ b ∧ G.degree a = 2 ∧ G.degree b = 2 := by
  have hsum := (Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half hG) hN hε.symm.le
    huv hinter
  let g : V → ℝ := fun w ↦ max ((G.degree w : ℝ)⁻¹ - 1 / 4) 0
  have hmono : ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
      ((G.degree w : ℝ)⁻¹ - 1 / 4) ≤ ∑ w ∈ ({a, b} : Finset V), g w :=
    (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_right _ _)
  have hhab : a ≠ b := by
    rintro rfl; rw [Finset.pair_eq_singleton, Finset.sum_singleton] at hmono
    linarith [max_le (inv_deg_sub_quarter_le_quarter hd a) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [Finset.sum_pair hhab] at hmono
  have hdeg : ∀ x y : V, g x + g y ≥ 1 / 2 → G.degree x = 2 := fun x y hxy ↦ by
    have hmin := hd ▸ G.minDegree_le_degree x; by_contra hne
    have h1 : g x ≤ 1 / 12 := max_le (inv_deg_sub_quarter_le_twelfth (by omega)) (by norm_num)
    have h2 : g y ≤ 1 / 4 := max_le (inv_deg_sub_quarter_le_quarter hd y) (by norm_num)
    linarith
  exact ⟨hhab, hdeg a b (by linarith), hdeg b a (by linarith)⟩

private lemma degree_eq_two_of_symmDiff_subset_triple_of_ge_three {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2) {u v c a b : V} (huv : u ≠ v)
    (hinter : (G.neighborFinset u ∩ G.neighborFinset v).Nonempty) (hc : 3 ≤ G.degree c)
    (hsub : symmDiff (G.neighborFinset u) (G.neighborFinset v) ⊆ {c, a, b}) :
    a ≠ b ∧ G.degree a = 2 ∧ G.degree b = 2 := by
  have hsum := (Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half hG) hN hε.symm.le
    huv hinter
  let g : V → ℝ := fun w ↦ max ((G.degree w : ℝ)⁻¹ - 1 / 4) 0
  have hmono : ∑ w ∈ symmDiff (G.neighborFinset u) (G.neighborFinset v),
      ((G.degree w : ℝ)⁻¹ - 1 / 4) ≤ ∑ w ∈ ({c, a, b} : Finset V), g w :=
    (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_right _ _)
  have hsum_ins : ∀ (x : V) (s : Finset V), ∑ w ∈ insert x s, g w ≤ g x + ∑ w ∈ s, g w :=
    fun x s ↦ by
      by_cases hx : x ∈ s
      · rw [Finset.insert_eq_of_mem hx]; linarith [le_max_right ((G.degree x : ℝ)⁻¹ - 1 / 4) 0]
      · rw [Finset.sum_insert hx]
  have h3le : ∑ w ∈ ({c, a, b} : Finset V), g w ≤ g c + g a + g b := by
    have h1 := hsum_ins c {a, b}; have h2 := hsum_ins a {b}
    rw [Finset.sum_singleton] at h2; linarith
  have hgc : g c ≤ 1 / 12 := max_le (inv_deg_sub_quarter_le_twelfth hc) (by norm_num)
  have hhab : a ≠ b := by
    rintro rfl
    rw [show ({c, a, a} : Finset V) = {c, a} by ext w; simp] at hmono
    have h2 := hsum_ins c {a}; rw [Finset.sum_singleton] at h2
    have hga : g a ≤ 1 / 4 := max_le (inv_deg_sub_quarter_le_quarter hd a) (by norm_num)
    linarith
  have hdeg : ∀ x y : V, g c + g x + g y ≥ 1 / 2 → G.degree x = 2 := fun x y hxy ↦ by
    have hmin := hd ▸ G.minDegree_le_degree x; by_contra hne
    have hx : g x ≤ 1 / 12 := max_le (inv_deg_sub_quarter_le_twelfth (by omega)) (by norm_num)
    have hy : g y ≤ 1 / 4 := max_le (inv_deg_sub_quarter_le_quarter hd y) (by norm_num)
    linarith
  exact ⟨hhab, hdeg a b (by linarith), hdeg b a (by linarith)⟩

omit [DecidableEq V] in
private lemma exists_longest_deg_two_path {G : SimpleGraph V} [DecidableRel G.Adj]
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu : G.degree u = 2) (hdv : G.degree v = 2) (hdw : G.degree w = 2) :
    ∃ (a b : V) (p : G.Walk a b),
      p.IsPath ∧ 2 ≤ p.length ∧ (∀ x ∈ p.support, G.degree x = 2) ∧
        ∀ (a' b' : V) (q : G.Walk a' b'),
          q.IsPath → (∀ x ∈ q.support, G.degree x = 2) → q.length ≤ p.length := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (a b : V) (p : G.Walk a b),
      p.IsPath ∧ p.length = k ∧ ∀ x ∈ p.support, G.degree x = 2
  let L : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hp0_path : (Walk.cons huv (Walk.cons hvw Walk.nil)).IsPath := by
    rw [Walk.isPath_def]; simp [Walk.support_cons, huv.ne, hvw.ne, huw]
  have hp0_deg : ∀ x ∈ (Walk.cons huv (Walk.cons hvw Walk.nil)).support, G.degree x = 2 := by
    intro x hx
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h2_mem : 2 ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, u, w,
      Walk.cons huv (Walk.cons hvw Walk.nil), hp0_path, rfl, hp0_deg⟩
    have hlt := hp0_path.length_lt; simp only [Walk.length_cons, Walk.length_nil] at hlt; omega
  have hmax_mem : L.max' ⟨2, h2_mem⟩ ∈ (Finset.range (Fintype.card V + 1)).filter P :=
    Finset.max'_mem L ⟨2, h2_mem⟩
  obtain ⟨a, b, p, hp_path, hp_len, hp_deg⟩ := (Finset.mem_filter.mp hmax_mem).2
  refine ⟨a, b, p, hp_path, hp_len ▸ Finset.le_max' L 2 h2_mem, hp_deg,
    fun a' b' q hq_path hq_deg ↦ ?_⟩
  have hq_mem : q.length ∈ L :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hq_path.length_lt; omega),
      a', b', q, hq_path, rfl, hq_deg⟩
  exact hp_len ▸ Finset.le_max' L q.length hq_mem
end LocalNeighborhoodHelpers

/-! ### 3. Proposition 24 (``): Three Degree-2 Vertices Force `C₃` or `C₆` -/

section PropA1

variable {V : Type*} [Fintype V]

private lemma start_neighbor_mem_longest_deg_two_path {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2) {a b : V} (p : G.Walk a b) (hp_path : p.IsPath)
    (hp_len2 : 2 ≤ p.length) (hp_deg : ∀ z ∈ p.support, G.degree z = 2)
    (hp_max : ∀ (a' b' : V) (q : G.Walk a' b'),
      q.IsPath → (∀ z ∈ q.support, G.degree z = 2) → q.length ≤ p.length)
    {x : V} (hxa : G.Adj x a) :
    x ∈ p.support := by
  classical
  by_contra hx_not
  have hda : G.degree a = 2 := hp_deg a p.start_mem_support
  have hdeg_x : G.degree x = 2 := by
    cases p with
    | nil => simp at hp_len2
    | @cons _ p1 _ ha1 p' =>
      cases p' with
      | nil => simp at hp_len2
      | @cons _ p2 _ h12 p'' =>
        have hnodup := hp_path.support_nodup
        simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnodup
        have ha_ne_p2 : a ≠ p2 := fun h ↦ hnodup.1 (Or.inr (h ▸ p''.start_mem_support))
        have hx_ne_p1 : x ≠ p1 := fun h ↦ hx_not (by simp [h])
        have hNa := neighborFinset_eq_pair_of_adj_adj hda ha1 hxa.symm hx_ne_p1.symm
        obtain ⟨y, _, _, hNp2⟩ :=
          neighborFinset_eq_pair_of_degree_two (hp_deg p2 (by simp)) h12.symm
        exact (degree_eq_two_of_symmDiff_subset_pair hG hN hd hε ha_ne_p2
          ⟨p1, Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset a p1).mpr ha1, (G.mem_neighborFinset p2 p1).mpr h12.symm⟩⟩
          (by rw [hNa, hNp2]; exact symmDiff_pair_subset)).2.1
  have hq_path : (Walk.cons hxa p).IsPath := (Walk.cons_isPath_iff hxa p).mpr ⟨hp_path, hx_not⟩
  have hq_deg : ∀ z ∈ (Walk.cons hxa p).support, G.degree z = 2 := fun z hz ↦ by
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hdeg_x
    · exact hp_deg z hz'
  have hle := hp_max x b (Walk.cons hxa p) hq_path hq_deg
  simp only [Walk.length_cons] at hle; omega

omit [Fintype V] in
private lemma mem_of_walk_closed {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ v : V, G.Adj u v → v ∈ S) {a z : V} (w : G.Walk a z) (ha : a ∈ S) :
    z ∈ S := by
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ ha _ hadj)
/-- If a connected graph `G` on at least `3` vertices with `G.minDegree = 2` and
`normLapGapFromOne G = 1 / 2` contains a `3`-vertex path `u ~ v ~ w` of degree-2 vertices
(`u ≠ w`), then `G` is isomorphic to `cycleGraph 3` or `cycleGraph 6`. -/
theorem Connected.nonempty_iso_cycleGraph_three_or_six_of_path_deg_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2)
    (hpath : ∃ u v w : V, u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧
      G.degree u = 2 ∧ G.degree v = 2 ∧ G.degree w = 2) :
    Nonempty (G ≃g cycleGraph 3) ∨ Nonempty (G ≃g cycleGraph 6) := by
  let _ := Classical.decEq V
  obtain ⟨u₀, v₀, w₀, hu₀w₀, hu₀v₀, hv₀w₀, hdu₀, hdv₀, hdw₀⟩ := hpath
  obtain ⟨a, b, p, hp_path, hp_len2, hp_deg, hp_max⟩ :=
    exists_longest_deg_two_path hu₀w₀ hu₀v₀ hv₀w₀ hdu₀ hdv₀ hdw₀
  have hclosed :
      ∀ v ∈ {z : V | z ∈ p.support}, ∀ x : V, G.Adj v x → x ∈ {z : V | z ∈ p.support} := by
    intro v hv x hvx
    obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [Walk.getVert_zero] at hi
      exact start_neighbor_mem_longest_deg_two_path hG hN hd hε p hp_path hp_len2 hp_deg hp_max
        (hi ▸ hvx.symm)
    · rcases eq_or_lt_of_le hile with rfl | hilt
      · rw [Walk.getVert_length] at hi
        have hx_rev := start_neighbor_mem_longest_deg_two_path hG hN hd hε p.reverse
          hp_path.reverse (by simpa using hp_len2)
          (fun z hz ↦ hp_deg z (by simpa [Walk.support_reverse] using hz))
          (fun a' b' q hq1 hq2 ↦ by simpa using hp_max a' b' q hq1 hq2)
          (hi ▸ hvx.symm)
        simpa [Walk.support_reverse] using hx_rev
      · have hprev_adj : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
          have := p.adj_getVert_succ (i := i - 1) (by omega)
          have hsub : i - 1 + 1 = i := by omega
          rw [hsub] at this; exact this.symm
        have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun heq ↦ by
          have := hp_path.getVert_injOn (by simp; omega) (by simp; omega) heq; omega
        have hNv := neighborFinset_eq_pair_of_adj_adj (hi ▸ hp_deg v hv) hprev_adj
          (p.adj_getVert_succ hilt) hne
        have hx_mem : x ∈ G.neighborFinset (p.getVert i) :=
          (G.mem_neighborFinset _ x).mpr (hi ▸ hvx)
        rw [hNv, Finset.mem_insert, Finset.mem_singleton] at hx_mem
        rcases hx_mem with rfl | rfl
        · exact p.getVert_mem_support (i - 1)
        · exact p.getVert_mem_support (i + 1)
  have hall_deg : ∀ z : V, G.degree z = 2 := fun z ↦ by
    obtain ⟨w⟩ := hG.preconnected a z
    exact hp_deg z (mem_of_walk_closed hclosed w p.start_mem_support)
  obtain ⟨e⟩ := (Connected.nonempty_iso_cycleGraph_of_forall_degree_eq_two hG) hN hall_deg
  have hcyc_gap : normLapGapFromOne (cycleGraph (Fintype.card V)) = 1 / 2 := by
    rw [← (Iso.normLapGapFromOne_eq e), hε]
  rcases (normLapGapFromOne_cycleGraph_eq_half_iff hN).mp hcyc_gap with h3 | h6
  · exact Or.inl ⟨h3 ▸ e⟩
  · exact Or.inr ⟨h6 ▸ e⟩
/-- Under `G.Connected`, `3 ≤ Fintype.card V`, `G.minDegree = 2`, and `normLapGapFromOne G = 1 / 2`,
a `3`-vertex path of degree-2 vertices implies that `G` is a petal graph or a bipartite book
graph. -/
theorem Connected.isPetalGraph_or_isBipartiteBookGraph_of_path_deg_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2)
    (hpath : ∃ u v w : V, u ≠ w ∧ G.Adj u v ∧ G.Adj v w ∧
      G.degree u = 2 ∧ G.degree v = 2 ∧ G.degree w = 2) :
    (IsPetalGraph G) ∨ (IsBipartiteBookGraph G) := by
  rcases (Connected.nonempty_iso_cycleGraph_three_or_six_of_path_deg_two hG) hN hd hε hpath with
    h3 | h6
  · obtain ⟨e⟩ := h3
    exact Or.inl ((Iso.isPetalGraph_iff e).mpr isPetalGraph_cycleGraph_three)
  · obtain ⟨e⟩ := h6
    exact Or.inr ((Iso.isBipartiteBookGraph_iff e).mpr isBipartiteBookGraph_cycleGraph_six)

private lemma not_path_deg_two_of_exists_degree_ge_three {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2) {z : V} (hz : 3 ≤ G.degree z)
    {u v w : V} (huw : u ≠ w) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu : G.degree u = 2) (hdv : G.degree v = 2) (hdw : G.degree w = 2) :
    False := by
  have hcyc : ∀ {n : ℕ}, 3 ≤ n → Nonempty (G ≃g cycleGraph n) → False := by
    rintro n hn ⟨e⟩
    have hdeg : G.degree z = (cycleGraph n).degree (e z) :=
      (e.toEmbedding.degree_eq_of_neighborSet_subset_range
        fun y _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩).symm
    rw [(isRegularOfDegree_cycleGraph hn).degree_eq] at hdeg; omega
  rcases (Connected.nonempty_iso_cycleGraph_three_or_six_of_path_deg_two hG) hN hd hε
      ⟨u, v, w, huw, huv, hvw, hdu, hdv, hdw⟩ with h3 | h6
  · exact hcyc (by omega) h3
  · exact hcyc (by omega) h6
end PropA1

/-! ### 4. Lemmas 25 and 26 (``, ``): Adjacent Degree-2 Vertices -/

section LemmaA4AndA3

variable {V : Type*} [Fintype V]
/-- If a connected graph `G` on at least `3` vertices with `G.minDegree = 2` and
`normLapGapFromOne G = 1 / 2` has a vertex `v` of degree `2`, then `v` has a neighbor `u` of
degree `2`. -/
theorem Connected.exists_adj_degree_eq_two_of_degree_eq_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2) {v : V} (hv : G.degree v = 2) :
    ∃ u : V, G.Adj u v ∧ G.degree u = 2 := by
  let _ := Classical.decEq V
  by_contra! hall
  obtain ⟨u, w, huw, hNv⟩ := Finset.card_eq_two.mp (by rw [G.card_neighborFinset_eq_degree, hv])
  have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp (hNv ▸ Finset.mem_insert_self u {w})
  have hvw : G.Adj v w :=
    (G.mem_neighborFinset v w).mp (hNv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
  have hdu3 : 3 ≤ G.degree u := by
    have := hd ▸ G.minDegree_le_degree u; have := hall u hvu.symm; omega
  have hdw3 : 3 ≤ G.degree w := by
    have := hd ▸ G.minDegree_le_degree w; have := hall w hvw.symm; omega
  have hclaim1_side : ∀ {a b : V}, G.Adj v a → G.Adj v b → G.neighborFinset v = {a, b} →
      3 ≤ G.degree b → ∀ x ∈ G.neighborFinset a \ G.neighborFinset b, 3 ≤ G.degree x := by
    intro a b hva hvb hNv' hdb3 x hx
    have hxa : G.Adj a x := (G.mem_neighborFinset a x).mp (Finset.mem_sdiff.mp hx).1
    have hxv : x ≠ v := fun h ↦
      (Finset.mem_sdiff.mp hx).2 ((G.mem_neighborFinset b x).mpr (h ▸ hvb.symm))
    have hmin_x := hd ▸ G.minDegree_le_degree x
    by_contra hlt
    obtain ⟨y, _, _, hNx⟩ := neighborFinset_eq_pair_of_degree_two (by omega) hxa.symm
    have hdb2 := (degree_eq_two_of_symmDiff_subset_pair hG hN hd hε hxv.symm
      ⟨a, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset v a).mpr hva, (G.mem_neighborFinset x a).mpr hxa.symm⟩⟩
      (by rw [hNv', hNx]; exact symmDiff_pair_subset)).2.1
    omega
  have hclaim1 : ∀ x ∈ symmDiff (G.neighborFinset u) (G.neighborFinset w), 3 ≤ G.degree x := by
    intro x hx; rw [Finset.symmDiff_def, Finset.mem_union] at hx
    rcases hx with hx1 | hx2
    · exact hclaim1_side hvu hvw hNv hdw3 x hx1
    · exact hclaim1_side hvw hvu (by rw [hNv]; ext z; simp [or_comm]) hdu3 x hx2
  let S := symmDiff (G.neighborFinset u) (G.neighborFinset w)
  let S3 := S.filter fun x ↦ G.degree x = 3
  have hS3_ge6 : 6 ≤ #S3 := by
    have hhalf := (Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half hG) hN hε.symm.le huw
      ⟨v, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u v).mpr hvu.symm, (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
    have hle := sum_inv_deg_sub_quarter_le_twelfth_mul_card_deg_three hclaim1
    exact_mod_cast (by linarith : (6 : ℝ) ≤ (#S3 : ℝ))
  obtain ⟨w₁, hw₁_mem⟩ : (S3 \ {u, w}).Nonempty := Finset.card_pos.mp (by
    have h1 := Finset.card_le_card_sdiff_add_card (s := S3) (t := ({u, w} : Finset V))
    have h2 : #({u, w} : Finset V) ≤ 2 := Finset.card_le_two; omega)
  have hw₁_deg : G.degree w₁ = 3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁_mem).1).2
  have hw₁_S : w₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁_mem).1).1
  have hfinish : ∀ {a b : V}, G.Adj v b → G.neighborFinset v = {a, b} →
      3 ≤ G.degree a → 3 ≤ G.degree b → w₁ ∈ G.neighborFinset b \ G.neighborFinset a → False := by
    intro a b hvb hNv' hda3 hdb3 hw₁_in
    have hbw₁ : G.Adj b w₁ := (G.mem_neighborFinset b w₁).mp (Finset.mem_sdiff.mp hw₁_in).1
    have hvw₁ : v ≠ w₁ := fun h ↦ by rw [← h] at hw₁_deg; omega
    obtain ⟨x₁, x₂, _, _, hx₁x₂, hw₁x₁, hw₁x₂, hNw₁⟩ :=
      neighborFinset_eq_triple_of_degree_three hw₁_deg hbw₁.symm
    obtain ⟨_, hdx₁, hdx₂⟩ := degree_eq_two_of_symmDiff_subset_triple_of_ge_three
      (a := x₁) (b := x₂) hG hN hd hε hvw₁
      ⟨b, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset v b).mpr hvb, (G.mem_neighborFinset w₁ b).mpr hbw₁.symm⟩⟩ hda3
      (by rw [hNv', Finset.pair_comm, hNw₁]; exact symmDiff_pair_triple_subset)
    have hnot_adj_x : ¬ G.Adj x₁ x₂ := fun hadj_x ↦ by
      have hNx₁ := neighborFinset_eq_pair_of_adj_adj hdx₁ hw₁x₁.symm hadj_x hw₁x₂.ne
      have hdb2 := (degree_eq_two_of_symmDiff_subset_triple_of_ge_three (a := b) (b := x₁)
        hG hN hd hε hw₁x₁.ne.symm
        ⟨x₂, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset x₁ x₂).mpr hadj_x, (G.mem_neighborFinset w₁ x₂).mpr hw₁x₂⟩⟩
        (by omega : 3 ≤ G.degree w₁) (by
          intro z hz; rw [Finset.mem_symmDiff, hNx₁, hNw₁] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)).2.1
      omega
    obtain ⟨y₁, hy₁_ne, hx₁y₁, hNx₁⟩ := neighborFinset_eq_pair_of_degree_two hdx₁ hw₁x₁.symm
    obtain ⟨y₂, _, _, hNx₂⟩ := neighborFinset_eq_pair_of_degree_two hdx₂ hw₁x₂.symm
    obtain ⟨_, hdy₁, _⟩ := degree_eq_two_of_symmDiff_subset_pair (a := y₁) (b := y₂) hG hN hd hε
      hx₁x₂ ⟨w₁, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset x₁ w₁).mpr hw₁x₁.symm, (G.mem_neighborFinset x₂ w₁).mpr hw₁x₂.symm⟩⟩
      (by rw [hNx₁, hNx₂]; exact symmDiff_pair_subset)
    obtain ⟨z₁, hz₁_ne, hy₁z₁, hNy₁⟩ := neighborFinset_eq_pair_of_degree_two hdy₁ hx₁y₁.symm
    have hdz₁ : G.degree z₁ = 2 := (degree_eq_two_of_symmDiff_subset_triple_of_ge_three
      (a := z₁) (b := x₂) hG hN hd hε hy₁_ne ⟨x₁, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset y₁ x₁).mpr hx₁y₁.symm, (G.mem_neighborFinset w₁ x₁).mpr hw₁x₁⟩⟩ hdb3
      (by intro z hz; rw [Finset.mem_symmDiff, hNy₁, hNw₁] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto)).2.1
    exact not_path_deg_two_of_exists_degree_ge_three hG hN hd hε hdb3 hz₁_ne.symm hx₁y₁ hy₁z₁
      hdx₁ hdy₁ hdz₁
  dsimp only [S] at hw₁_S
  rw [Finset.symmDiff_def, Finset.mem_union] at hw₁_S
  rcases hw₁_S with hw₁_u | hw₁_w
  · exact hfinish hvu (by rw [hNv]; ext z; simp [or_comm]) hdw3 hdu3 hw₁_u
  · exact hfinish hvw hNv hdu3 hdw3 hw₁_w
/-- If a connected graph `G` on at least `3` vertices has `G.minDegree = 2` and
`normLapGapFromOne G = 1 / 2`, then there exist adjacent vertices `u ~ v` with `G.degree u = 2`
and `G.degree v = 2`. -/
theorem Connected.exists_adj_degree_eq_two {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2) :
    ∃ u v : V, G.Adj u v ∧ G.degree u = 2 ∧ G.degree v = 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  have hdv : G.degree v = 2 := by omega
  obtain ⟨u, huv, hdu⟩ := (Connected.exists_adj_degree_eq_two_of_degree_eq_two hG) hN hd hε hdv
  exact ⟨u, v, huv, hdu, hdv⟩
end LemmaA4AndA3

/-! ### 5. Proposition 27 (``): `(2, 2, 3)` Paths Force `bipartiteBookGraph 3` -/

section PropA2

variable {V : Type*} [Fintype V]
/-- In a connected graph `G` on at least `3` vertices with `G.minDegree = 2` and
`normLapGapFromOne G = 1 / 2`, if `u ~ v ~ w` have degrees `(2, 2, 3)`, then `¬ G.Adj w u` and
every neighbor of `w` has degree `2`. -/
private lemma propA2_deg_three_neighbors_deg_two {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2) {u v w : V} (huv : G.Adj u v) (hvw : G.Adj v w)
    (hdu : G.degree u = 2) (hdv : G.degree v = 2) (hdw : G.degree w = 3) :
    ¬ G.Adj w u ∧ ∀ y : V, G.Adj w y → G.degree y = 2 := by
  let _ := Classical.decEq V
  have hnot_wu : ¬ G.Adj w u := by
    intro hwu
    have huw : u ≠ w := hwu.ne.symm
    have hNv := neighborFinset_eq_pair_of_adj_adj hdv huv.symm hvw huw
    have hNu := neighborFinset_eq_pair_of_adj_adj hdu huv hwu.symm hvw.ne
    obtain ⟨w₁, hw₁u, hw₁v, hww₁, hNw⟩ :=
      neighborFinset_eq_triple_of_degree_three_pair hdw hwu hvw.symm huv.ne
    have hdw₁ : G.degree w₁ = 2 := by
      have hsymm_sub : symmDiff (G.neighborFinset u) (G.neighborFinset w) ⊆ {w, u, w₁} := by
        intro z hz; rw [Finset.mem_symmDiff, hNu, hNw] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hinter : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty :=
        ⟨v, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset u v).mpr huv, (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
      exact (degree_eq_two_of_symmDiff_subset_triple_of_ge_three
        hG hN hd hε huw hinter (by omega : 3 ≤ G.degree w) hsymm_sub).2.2
    obtain ⟨x, hxw₁, hdx⟩ := (Connected.exists_adj_degree_eq_two_of_degree_eq_two hG) hN hd hε hdw₁
    have hxw : x ≠ w := fun h ↦ by rw [h] at hdx; omega
    have hxu : x ≠ u := fun h ↦ by
      have : w₁ ∈ G.neighborFinset u := (G.mem_neighborFinset u w₁).mpr (h ▸ hxw₁)
      rw [hNu] at this; simp [hw₁v, hww₁.ne.symm] at this
    have hxv : x ≠ v := fun h ↦ by
      have : w₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v w₁).mpr (h ▸ hxw₁)
      rw [hNv] at this; simp [hw₁u, hww₁.ne.symm] at this
    have hNw₁ := neighborFinset_eq_pair_of_adj_adj hdw₁ hww₁.symm hxw₁.symm hxw.symm
    obtain ⟨x', hx'_ne, hxx', hNx⟩ := neighborFinset_eq_pair_of_degree_two hdx hxw₁
    have hdx'3 : 3 ≤ G.degree x' := by
      have hmin := hd ▸ G.minDegree_le_degree x'
      by_contra hlt
      exact not_path_deg_two_of_exists_degree_ge_three hG hN hd hε (by omega : 3 ≤ G.degree w)
        hx'_ne.symm hxw₁.symm hxx' hdw₁ hdx (by omega)
    have hx'_ne_u : x' ≠ u := fun h ↦ by rw [h] at hdx'3; omega
    have hx'_ne_v : x' ≠ v := fun h ↦ by rw [h] at hdx'3; omega
    have hx'_ne_w : x' ≠ w := fun h ↦ by
      have : x ∈ G.neighborFinset w := (G.mem_neighborFinset w x).mpr (h ▸ hxx'.symm)
      rw [hNw] at this; simp [hxu, hxv, hxw₁.ne] at this
    let f : V → ℝ := fun z ↦
      if z = w then 2 else if z = u then -1 else if z = v then -1
      else if z = w₁ then 1 else if z = x then -1 else 0
    have hsupp : ∀ z : V, z ∉ ({w, u, v, w₁, x} : Finset V) → f z = 0 := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [f, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2]
    have hfu : f u = -1 := by simp [f, huw]
    have hfv : f v = -1 := by simp [f, hvw.ne, huv.ne.symm]
    have hfw : f w = 2 := by simp [f]
    have hfw₁ : f w₁ = 1 := by simp [f, hww₁.ne.symm, hw₁u, hw₁v]
    have hfx : f x = -1 := by simp [f, hxw, hxu, hxv, hxw₁.ne]
    have hden : (normLapGapDen G) f = 20 := by
      rw [(normLapGapDen_apply G), ← Finset.sum_subset (s₁ := {w, u, v, w₁, x})
        (Finset.subset_univ _)
        (fun z _ hz ↦ by rw [hsupp z hz]; ring),
        Finset.sum_insert (by simp [huw.symm, hvw.ne.symm, hww₁.ne, hxw.symm]),
        Finset.sum_insert (by simp [huv.ne, hw₁u.symm, hxu.symm]),
        Finset.sum_insert (by simp [hw₁v.symm, hxv.symm]),
        Finset.sum_insert (by simp [hxw₁.ne.symm]), Finset.sum_singleton,
        hdw, hdu, hdv, hdw₁, hdx, hfw, hfu, hfv, hfw₁, hfx]; norm_num
    have hsum_nb : ∀ z : V, z ∉ ({w, u, v, w₁, x, x'} : Finset V) →
        ∑ y ∈ G.neighborFinset z, f y = 0 := fun z hz ↦ Finset.sum_eq_zero fun y hy ↦ hsupp y (by
      have hzy : G.Adj z y := (G.mem_neighborFinset z y).mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz ⊢
      refine ⟨fun hyw ↦ ?_, fun hyu ↦ ?_, fun hyv ↦ ?_, fun hyw₁ ↦ ?_, fun hyx ↦ ?_⟩
      · have h := (G.mem_neighborFinset w z).mpr (hyw ▸ hzy.symm)
        rw [hNw] at h; simp [hz.2.1, hz.2.2.1, hz.2.2.2.1] at h
      · have h := (G.mem_neighborFinset u z).mpr (hyu ▸ hzy.symm)
        rw [hNu] at h; simp [hz.1, hz.2.2.1] at h
      · have h := (G.mem_neighborFinset v z).mpr (hyv ▸ hzy.symm)
        rw [hNv] at h; simp [hz.1, hz.2.1] at h
      · have h := (G.mem_neighborFinset w₁ z).mpr (hyw₁ ▸ hzy.symm)
        rw [hNw₁] at h; simp [hz.1, hz.2.2.2.2.1] at h
      · have h := (G.mem_neighborFinset x z).mpr (hyx ▸ hzy.symm)
        rw [hNx] at h; simp [hz.2.2.2.1, hz.2.2.2.2.2] at h)
    have hsum_w : ∑ y ∈ G.neighborFinset w, f y = -1 := by
      rw [hNw, Finset.sum_insert (by simp [huv.ne, hw₁u.symm]),
        Finset.sum_insert (by simp [hw₁v.symm]), Finset.sum_singleton, hfu, hfv, hfw₁]; ring
    have hsum_u : ∑ y ∈ G.neighborFinset u, f y = 1 := by
      rw [hNu, Finset.sum_pair hvw.ne, hfv, hfw]; ring
    have hsum_v : ∑ y ∈ G.neighborFinset v, f y = 1 := by
      rw [hNv, Finset.sum_pair huw, hfu, hfw]; ring
    have hsum_w₁ : ∑ y ∈ G.neighborFinset w₁, f y = 1 := by
      rw [hNw₁, Finset.sum_pair hxw.symm, hfw, hfx]; ring
    have hsum_x : ∑ y ∈ G.neighborFinset x, f y = 1 := by
      have hfx' := hsupp x' (by simp [hx'_ne_w, hx'_ne_u, hx'_ne_v, hx'_ne, hxx'.ne.symm])
      rw [hNx, Finset.sum_pair hx'_ne.symm, hfw₁, hfx']; ring
    have hsum_x' : ∑ y ∈ G.neighborFinset x', f y = -1 := by
      rw [Finset.sum_eq_single x]
      · exact hfx
      · intro y hy hyx; apply hsupp y
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have hx'y : G.Adj x' y := (G.mem_neighborFinset x' y).mp hy
        refine ⟨fun hyw ↦ ?_, fun hyu ↦ ?_, fun hyv ↦ ?_, fun hyw₁ ↦ ?_, hyx⟩
        · have h := (G.mem_neighborFinset w x').mpr (hyw ▸ hx'y.symm)
          rw [hNw] at h; simp [hx'_ne_u, hx'_ne_v, hx'_ne] at h
        · have h := (G.mem_neighborFinset u x').mpr (hyu ▸ hx'y.symm)
          rw [hNu] at h; simp [hx'_ne_v, hx'_ne_w] at h
        · have h := (G.mem_neighborFinset v x').mpr (hyv ▸ hx'y.symm)
          rw [hNv] at h; simp [hx'_ne_u, hx'_ne_w] at h
        · have h := (G.mem_neighborFinset w₁ x').mpr (hyw₁ ▸ hx'y.symm)
          rw [hNw₁] at h; simp [hx'_ne_w, hxx'.ne.symm] at h
      · intro hnot; exact absurd ((G.mem_neighborFinset x' x).mpr hxx'.symm) hnot
    have hnum_le : (normLapGapNum G) f ≤ 8 / 3 := by
      rw [(normLapGapNum_apply G),
        ← Finset.sum_subset (s₁ := {w, u, v, w₁, x, x'}) (Finset.subset_univ _)
          (fun z _ hz ↦ by rw [hsum_nb z hz]; ring),
        Finset.sum_insert (by simp [huw.symm, hvw.ne.symm, hww₁.ne, hxw.symm, hx'_ne_w.symm]),
        Finset.sum_insert (by simp [huv.ne, hw₁u.symm, hxu.symm, hx'_ne_u.symm]),
        Finset.sum_insert (by simp [hw₁v.symm, hxv.symm, hx'_ne_v.symm]),
        Finset.sum_insert (by simp [hxw₁.ne.symm, hx'_ne.symm]),
        Finset.sum_insert (by simp [hxx'.ne]), Finset.sum_singleton,
        hdw, hdu, hdv, hdw₁, hdx, hsum_w, hsum_u, hsum_v, hsum_w₁, hsum_x, hsum_x']
      have hx'_inv : (G.degree x' : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by exact_mod_cast hdx'3)
      norm_num at hx'_inv ⊢; linarith
    linarith [(Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG) hN hε f]
  refine ⟨hnot_wu, fun y hwy ↦ ?_⟩
  by_cases hyv : y = v
  · exact hyv ▸ hdv
  · obtain ⟨u₁, hu₁v, huu₁, hNu⟩ := neighborFinset_eq_pair_of_degree_two hdu huv
    have hdu₁3 : 3 ≤ G.degree u₁ := by
      have hmin := hd ▸ G.minDegree_le_degree u₁; by_contra hlt
      exact not_path_deg_two_of_exists_degree_ge_three hG hN hd hε (by omega : 3 ≤ G.degree w)
        hu₁v huu₁.symm huv (by omega) hdu hdv
    obtain ⟨w₁, w₂, _, _, _, _, _, hNw⟩ := neighborFinset_eq_triple_of_degree_three hdw hvw.symm
    have hsymm_sub : symmDiff (G.neighborFinset u) (G.neighborFinset w) ⊆ {u₁, w₁, w₂} := by
      intro z hz; rw [Finset.mem_symmDiff, hNu, hNw] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
    have hinter : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty :=
      ⟨v, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u v).mpr huv, (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
    obtain ⟨_, hdw₁, hdw₂⟩ := degree_eq_two_of_symmDiff_subset_triple_of_ge_three
      hG hN hd hε (fun h ↦ by rw [h] at hdu; omega) hinter hdu₁3 hsymm_sub
    have hy_in : y ∈ G.neighborFinset w := (G.mem_neighborFinset w y).mpr hwy
    rw [hNw, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy_in
    rcases hy_in with rfl | rfl | rfl
    · exact hdv
    · exact hdw₁
    · exact hdw₂
/-- Two distinct degree-`(2, 2)` legs attached to a degree-3 hub `w` must terminate at the same
outer vertex (`c₁ = c₂`). -/
private lemma propA2_outer_hub_eq [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : (normLapGapFromOne G) = 1 / 2)
    {w a₁ b₁ c₁ a₂ b₂ c₂ b₃ : V} (hdw : G.degree w = 3)
    (hNw' : G.neighborFinset w = {b₁, b₂, b₃})
    (hb₁b₃ : b₁ ≠ b₃) (hb₂b₃ : b₂ ≠ b₃)
    (hNb₁ : G.neighborFinset b₁ = {w, a₁}) (hNb₂ : G.neighborFinset b₂ = {w, a₂})
    (hNa₁ : G.neighborFinset a₁ = {b₁, c₁}) (hNa₂ : G.neighborFinset a₂ = {b₂, c₂})
    (hdb₃ : G.degree b₃ = 2) (hda₁ : G.degree a₁ = 2) (hda₂ : G.degree a₂ = 2)
    (hdc₁3 : 3 ≤ G.degree c₁) (hdc₂3 : 3 ≤ G.degree c₂)
    (ha₁a₂ : a₁ ≠ a₂) (ha₁w : a₁ ≠ w) (ha₂w : a₂ ≠ w)
    (hc₁b₁ : c₁ ≠ b₁) (hc₁b₂ : c₁ ≠ b₂) (hc₁b₃ : c₁ ≠ b₃)
    (hc₂b₁ : c₂ ≠ b₁) (hc₂b₂ : c₂ ≠ b₂) (hc₂b₃ : c₂ ≠ b₃) :
    c₁ = c₂ := by
  by_contra hc₁c₂
  let f : V → ℝ := fun t ↦ if t = w then 1 else if t = a₁ then -1 else if t = a₂ then -1 else 0
  have hsupp : ∀ t : V, t ∉ ({w, a₁, a₂} : Finset V) → f t = 0 := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [f, ht.1, ht.2.1, ht.2.2]
  have hden : (normLapGapDen G) f = 7 := by
    rw [(normLapGapDen_apply G), ← Finset.sum_subset (s₁ := {w, a₁, a₂}) (Finset.subset_univ _)
      (fun t _ ht ↦ by rw [hsupp t ht]; ring),
      Finset.sum_insert (by simp [ha₁w.symm, ha₂w.symm]),
      Finset.sum_pair ha₁a₂, hdw, hda₁, hda₂]
    simp [f, ha₁w, ha₂w, ha₁a₂.symm]; norm_num
  have hnb_zero : ∀ t : V, t ∉ ({b₃, c₁, c₂} : Finset V) →
      ∑ y ∈ G.neighborFinset t, f y = 0 := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    by_cases htb₁ : t = b₁
    · subst htb₁; rw [hNb₁, Finset.sum_pair ha₁w.symm]; simp [f, ha₁w]
    · by_cases htb₂ : t = b₂
      · subst htb₂; rw [hNb₂, Finset.sum_pair ha₂w.symm]; simp [f, ha₂w, ha₁a₂.symm]
      · refine Finset.sum_eq_zero fun y hy ↦ hsupp y ?_
        have hty : G.Adj t y := (G.mem_neighborFinset t y).mp hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun hyw ↦ ?_, fun hya₁ ↦ ?_, fun hya₂ ↦ ?_⟩
        · have h := (G.mem_neighborFinset w t).mpr (hyw ▸ hty.symm)
          rw [hNw'] at h; simp [htb₁, htb₂, ht.1] at h
        · have h := (G.mem_neighborFinset a₁ t).mpr (hya₁ ▸ hty.symm)
          rw [hNa₁] at h; simp [htb₁, ht.2.1] at h
        · have h := (G.mem_neighborFinset a₂ t).mpr (hya₂ ▸ hty.symm)
          rw [hNa₂] at h; simp [htb₂, ht.2.2] at h
  have hsum_b₃ : ∑ y ∈ G.neighborFinset b₃, f y = 1 := by
    rw [Finset.sum_eq_single w]
    · simp [f]
    · intro y hy hyw; apply hsupp y
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hb₃y : G.Adj b₃ y := (G.mem_neighborFinset b₃ y).mp hy
      refine ⟨hyw, fun hya₁ ↦ ?_, fun hya₂ ↦ ?_⟩
      · have h := (G.mem_neighborFinset a₁ b₃).mpr (hya₁ ▸ hb₃y.symm)
        rw [hNa₁] at h; simp [hb₁b₃.symm, hc₁b₃.symm] at h
      · have h := (G.mem_neighborFinset a₂ b₃).mpr (hya₂ ▸ hb₃y.symm)
        rw [hNa₂] at h; simp [hb₂b₃.symm, hc₂b₃.symm] at h
    · intro hnot
      exact absurd ((G.mem_neighborFinset b₃ w).mpr
        ((G.mem_neighborFinset w b₃).mp (by rw [hNw']; simp)).symm) hnot
  have hsum_c₁ : ∑ y ∈ G.neighborFinset c₁, f y = -1 := by
    rw [Finset.sum_eq_single a₁]
    · simp [f, ha₁w]
    · intro y hy hya₁; apply hsupp y
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hc₁y : G.Adj c₁ y := (G.mem_neighborFinset c₁ y).mp hy
      refine ⟨fun hyw ↦ ?_, hya₁, fun hya₂ ↦ ?_⟩
      · have h := (G.mem_neighborFinset w c₁).mpr (hyw ▸ hc₁y.symm)
        rw [hNw'] at h; simp [hc₁b₁, hc₁b₂, hc₁b₃] at h
      · have h := (G.mem_neighborFinset a₂ c₁).mpr (hya₂ ▸ hc₁y.symm)
        rw [hNa₂] at h; simp [hc₁b₂, hc₁c₂] at h
    · intro hnot
      exact absurd ((G.mem_neighborFinset c₁ a₁).mpr
        ((G.mem_neighborFinset a₁ c₁).mp (by rw [hNa₁]; simp)).symm) hnot
  have hsum_c₂ : ∑ y ∈ G.neighborFinset c₂, f y = -1 := by
    rw [Finset.sum_eq_single a₂]
    · simp [f, ha₂w, ha₁a₂.symm]
    · intro y hy hya₂; apply hsupp y
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hc₂y : G.Adj c₂ y := (G.mem_neighborFinset c₂ y).mp hy
      refine ⟨fun hyw ↦ ?_, fun hya₁ ↦ ?_, hya₂⟩
      · have h := (G.mem_neighborFinset w c₂).mpr (hyw ▸ hc₂y.symm)
        rw [hNw'] at h; simp [hc₂b₁, hc₂b₂, hc₂b₃] at h
      · have h := (G.mem_neighborFinset a₁ c₂).mpr (hya₁ ▸ hc₂y.symm)
        rw [hNa₁] at h; simp [hc₂b₁, Ne.symm hc₁c₂] at h
    · intro hnot
      exact absurd ((G.mem_neighborFinset c₂ a₂).mpr
        ((G.mem_neighborFinset a₂ c₂).mp (by rw [hNa₂]; simp)).symm) hnot
  have hnum_le : (normLapGapNum G) f ≤ 7 / 6 := by
    rw [(normLapGapNum_apply G), ← Finset.sum_subset (s₁ := {b₃, c₁, c₂}) (Finset.subset_univ _)
      (fun t _ ht ↦ by rw [hnb_zero t ht]; ring),
      Finset.sum_insert (by simp [hc₁b₃.symm, hc₂b₃.symm]), Finset.sum_pair hc₁c₂,
      hdb₃, hsum_b₃, hsum_c₁, hsum_c₂]
    have h1 : (G.degree c₁ : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast hdc₁3)
    have h2 : (G.degree c₂ : ℝ)⁻¹ ≤ (3 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast hdc₂3)
    norm_num at h1 h2 ⊢; linarith
  linarith [(Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG) hN hε f]
/-- In the `8`-vertex configuration with `N(w) = {v, w₁, w₂}` and `u, x₁, x₂` all adjacent to `z`,
the degree of `z` is at most `4`. -/
private lemma propA2_hub_degree_le_four [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hε : (normLapGapFromOne G) = 1 / 2)
    {w z v w₁ w₂ u x₁ x₂ : V}
    (hdw : G.degree w = 3) (hdu : G.degree u = 2) (hdx₁ : G.degree x₁ = 2)
    (hdx₂ : G.degree x₂ = 2) (hdz_pos : 0 < G.degree z)
    (hNw : G.neighborFinset w = {v, w₁, w₂})
    (hNv : G.neighborFinset v = {u, w}) (hNw₁ : G.neighborFinset w₁ = {w, x₁})
    (hNw₂ : G.neighborFinset w₂ = {w, x₂})
    (hNu : G.neighborFinset u = {v, z}) (hNx₁ : G.neighborFinset x₁ = {w₁, z})
    (hNx₂ : G.neighborFinset x₂ = {w₂, z})
    (huz : G.Adj u z) (hx₁z : G.Adj x₁ z) (hx₂z : G.Adj x₂ z)
    (huw : u ≠ w) (hx₁w : x₁ ≠ w) (hx₂w : x₂ ≠ w)
    (hux₁ : u ≠ x₁) (hux₂ : u ≠ x₂) (hx₁x₂ : x₁ ≠ x₂)
    (hzv : z ≠ v) (hzw₁ : z ≠ w₁) (hzw₂ : z ≠ w₂) :
    G.degree z ≤ 4 := by
  let f : V → ℝ := fun t ↦
    if t = w then 1 else if t = u then -1 else if t = x₁ then -1 else if t = x₂ then -1 else 0
  have hsupp : ∀ t : V, t ∉ ({w, u, x₁, x₂} : Finset V) → f t = 0 := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [f, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2]
  have hden : (normLapGapDen G) f = 9 := by
    rw [(normLapGapDen_apply G), ← Finset.sum_subset (s₁ := {w, u, x₁, x₂}) (Finset.subset_univ _)
      (fun t _ ht ↦ by rw [hsupp t ht]; ring),
      Finset.sum_insert (by simp [huw.symm, hx₁w.symm, hx₂w.symm]),
      Finset.sum_insert (by simp [hux₁, hux₂]), Finset.sum_pair hx₁x₂, hdw, hdu, hdx₁, hdx₂]
    simp [f, huw, hx₁w, hx₂w, hux₁.symm, hux₂.symm, hx₁x₂.symm]; norm_num
  have hnb_zero : ∀ t : V, t ≠ z → ∑ y ∈ G.neighborFinset t, f y = 0 := fun t htz ↦ by
    by_cases htv : t = v
    · subst htv; rw [hNv, Finset.sum_pair huw]; simp [f, huw]
    · by_cases htw₁ : t = w₁
      · subst htw₁; rw [hNw₁, Finset.sum_pair hx₁w.symm]; simp [f, hx₁w, hux₁.symm]
      · by_cases htw₂ : t = w₂
        · subst htw₂; rw [hNw₂, Finset.sum_pair hx₂w.symm]; simp [f, hx₂w, hux₂.symm, hx₁x₂.symm]
        · refine Finset.sum_eq_zero fun y hy ↦ hsupp y ?_
          have hty : G.Adj t y := (G.mem_neighborFinset t y).mp hy
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun hyw ↦ ?_, fun hyu ↦ ?_, fun hyx₁ ↦ ?_, fun hyx₂ ↦ ?_⟩
          · have h := (G.mem_neighborFinset w t).mpr (hyw ▸ hty.symm)
            rw [hNw] at h; simp [htv, htw₁, htw₂] at h
          · have h := (G.mem_neighborFinset u t).mpr (hyu ▸ hty.symm)
            rw [hNu] at h; simp [htv, htz] at h
          · have h := (G.mem_neighborFinset x₁ t).mpr (hyx₁ ▸ hty.symm)
            rw [hNx₁] at h; simp [htw₁, htz] at h
          · have h := (G.mem_neighborFinset x₂ t).mpr (hyx₂ ▸ hty.symm)
            rw [hNx₂] at h; simp [htw₂, htz] at h
  have hsum_z : ∑ y ∈ G.neighborFinset z, f y = -3 := by
    have hsub_z : ({u, x₁, x₂} : Finset V) ⊆ G.neighborFinset z := fun y hy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact (G.mem_neighborFinset z y).mpr huz.symm
      · exact (G.mem_neighborFinset z y).mpr hx₁z.symm
      · exact (G.mem_neighborFinset z y).mpr hx₂z.symm
    rw [← Finset.sum_subset hsub_z fun y hy hy_not ↦ ?_,
      Finset.sum_insert (by simp [hux₁, hux₂]), Finset.sum_pair hx₁x₂]
    · simp [f, huw, hx₁w, hx₂w, hux₁.symm, hux₂.symm, hx₁x₂.symm]; norm_num
    · apply hsupp y; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not ⊢
      refine ⟨fun hyw ↦ ?_, hy_not.1, hy_not.2.1, hy_not.2.2⟩
      have h := (G.mem_neighborFinset w z).mpr (hyw ▸ ((G.mem_neighborFinset z y).mp hy).symm)
      rw [hNw] at h; simp [hzv, hzw₁, hzw₂] at h
  have hnum : (normLapGapNum G) f = 9 / (G.degree z : ℝ) := by
    rw [(normLapGapNum_apply G), Finset.sum_eq_single z]
    · rw [hsum_z]; ring
    · intro t _ htz; rw [hnb_zero t htz]; ring
    · intro hnot; exact absurd (Finset.mem_univ z) hnot
  have hineq := (Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG) hN hε f
  rw [hden, hnum, le_div_iff₀ (Nat.cast_pos.mpr hdz_pos)] at hineq
  exact_mod_cast (by linarith : (G.degree z : ℝ) ≤ 4)
/-- Rules out `G.degree z = 4` in the `8`-vertex configuration by showing every neighbor of the
fourth neighbor `z₁` of `z` has degree at least `3` and deriving a degree-`(2, 2, 3)`
contradiction. -/
private lemma propA2_hub_degree_ne_four [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2)
    {w z v w₁ w₂ u x₁ x₂ : V}
    (hdw : G.degree w = 3) (hdv : G.degree v = 2) (hdx₁ : G.degree x₁ = 2)
    (hdx₂ : G.degree x₂ = 2)
    (hNw : G.neighborFinset w = {v, w₁, w₂})
    (hNv : G.neighborFinset v = {u, w}) (hNw₁ : G.neighborFinset w₁ = {w, x₁})
    (hNw₂ : G.neighborFinset w₂ = {w, x₂})
    (hNu : G.neighborFinset u = {v, z}) (hNx₁ : G.neighborFinset x₁ = {w₁, z})
    (hNx₂ : G.neighborFinset x₂ = {w₂, z})
    (huz : G.Adj u z) (hx₁z : G.Adj x₁ z) (hx₂z : G.Adj x₂ z)
    (hw₁v : w₁ ≠ v) (hw₂v : w₂ ≠ v) (hw₁w₂ : w₁ ≠ w₂)
    (hx₁w : x₁ ≠ w) (hx₂w : x₂ ≠ w) (hux₁ : u ≠ x₁) (hux₂ : u ≠ x₂) (hx₁x₂ : x₁ ≠ x₂)
    (hzw : z ≠ w) (hzu : z ≠ u) (hzv : z ≠ v) (hzw₁ : z ≠ w₁) (hzw₂ : z ≠ w₂)
    (hzx₁ : z ≠ x₁) (hzx₂ : z ≠ x₂) :
    G.degree z ≠ 4 := by
  intro hdz4
  have hsub_ux : ({u, x₁, x₂} : Finset V) ⊆ G.neighborFinset z := fun t ht ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact (G.mem_neighborFinset z t).mpr huz.symm
    · exact (G.mem_neighborFinset z t).mpr hx₁z.symm
    · exact (G.mem_neighborFinset z t).mpr hx₂z.symm
  obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp (show #(G.neighborFinset z \ {u, x₁, x₂}) = 1 by
    rw [Finset.card_sdiff_of_subset hsub_ux, G.card_neighborFinset_eq_degree, hdz4,
      Finset.card_insert_of_notMem (by simp [hux₁, hux₂]), Finset.card_pair hx₁x₂])
  have hz₁_mem : z₁ ∈ G.neighborFinset z \ {u, x₁, x₂} := hz₁_eq ▸ Finset.mem_singleton_self z₁
  have hzz₁ : G.Adj z z₁ := (G.mem_neighborFinset z z₁).mp (Finset.mem_sdiff.mp hz₁_mem).1
  have hz₁_not : z₁ ∉ ({u, x₁, x₂} : Finset V) := (Finset.mem_sdiff.mp hz₁_mem).2
  have hz₁u : z₁ ≠ u := fun h ↦ hz₁_not (by simp [h])
  have hz₁v : z₁ ≠ v := fun h ↦ by
    have h1 := (G.mem_neighborFinset v z).mpr (h ▸ hzz₁.symm); rw [hNv] at h1; simp [hzu, hzw] at h1
  have hz₁w : z₁ ≠ w := fun h ↦ by
    have h1 := (G.mem_neighborFinset w z).mpr (h ▸ hzz₁.symm)
    rw [hNw] at h1; simp [hzv, hzw₁, hzw₂] at h1
  have hNz : G.neighborFinset z = {u, x₁, x₂, z₁} := by
    have hu := Finset.sdiff_union_of_subset hsub_ux
    rw [hz₁_eq] at hu; rw [← hu]; ext t; simp [or_comm]
  have hz₁_nbr_ge3 : ∀ a : V, G.Adj z₁ a → 3 ≤ G.degree a := by
    intro z₂ hz₁z₂
    have hmin := hd ▸ G.minDegree_le_degree z₂; by_contra hlt
    have hdz₂ : G.degree z₂ = 2 := by omega
    have hz₂z : z₂ ≠ z := fun h ↦ by rw [h] at hdz₂; omega
    have hz₂v : z₂ ≠ v := fun h ↦ by
      have h1 := (G.mem_neighborFinset v z₁).mpr (h ▸ hz₁z₂.symm)
      rw [hNv] at h1; simp [hz₁u, hz₁w] at h1
    have hz₂w₁ : z₂ ≠ w₁ := fun h ↦ by
      have h1 := (G.mem_neighborFinset w₁ z₁).mpr (h ▸ hz₁z₂.symm)
      rw [hNw₁] at h1; simp [hz₁w, show z₁ ≠ x₁ from fun h' ↦ hz₁_not (by simp [h'])] at h1
    have hz₂w₂ : z₂ ≠ w₂ := fun h ↦ by
      have h1 := (G.mem_neighborFinset w₂ z₁).mpr (h ▸ hz₁z₂.symm)
      rw [hNw₂] at h1; simp [hz₁w, show z₁ ≠ x₂ from fun h' ↦ hz₁_not (by simp [h'])] at h1
    obtain ⟨z₃, hz₃z₁, hz₂z₃, hNz₂⟩ := neighborFinset_eq_pair_of_degree_two hdz₂ hz₁z₂.symm
    let f : V → ℝ := fun t ↦ if t = z then 1 else if t = v then -1 else if t = z₂ then -1 else 0
    have hsupp : ∀ t : V, t ∉ ({z, v, z₂} : Finset V) → f t = 0 := fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      simp [f, ht.1, ht.2.1, ht.2.2]
    have hden : (normLapGapDen G) f = 8 := by
      rw [(normLapGapDen_apply G), ← Finset.sum_subset (s₁ := {z, v, z₂}) (Finset.subset_univ _)
        (fun t _ ht ↦ by rw [hsupp t ht]; ring),
        Finset.sum_insert (by simp [hzv, hz₂z.symm]), Finset.sum_pair hz₂v.symm, hdz4, hdv, hdz₂]
      simp [f, hzv.symm, hz₂z, hz₂v]; norm_num
    have hnb_zero : ∀ t : V, t ∉ ({w, x₁, x₂, z₃} : Finset V) →
        ∑ y ∈ G.neighborFinset t, f y = 0 := fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      by_cases htu : t = u
      · subst htu; rw [hNu, Finset.sum_pair hzv.symm]; simp [f, hzv.symm]
      · by_cases htz₁ : t = z₁
        · rw [htz₁]
          have hsub2 : ({z, z₂} : Finset V) ⊆ G.neighborFinset z₁ := fun y hy ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact (G.mem_neighborFinset z₁ y).mpr hzz₁.symm
            · exact (G.mem_neighborFinset z₁ y).mpr hz₁z₂
          rw [← Finset.sum_subset hsub2 fun y hy hy_not ↦ ?_, Finset.sum_pair hz₂z.symm]
          · simp [f, hz₂z, hz₂v]
          · apply hsupp y; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy_not ⊢
            refine ⟨hy_not.1, fun hyv ↦ ?_, hy_not.2⟩
            have h1 := (G.mem_neighborFinset v z₁).mpr
              (hyv ▸ ((G.mem_neighborFinset z₁ y).mp hy).symm)
            rw [hNv] at h1; simp [hz₁u, hz₁w] at h1
        · refine Finset.sum_eq_zero fun y hy ↦ hsupp y ?_
          have hty : G.Adj t y := (G.mem_neighborFinset t y).mp hy
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun hyz ↦ ?_, fun hyv ↦ ?_, fun hyz₂ ↦ ?_⟩
          · have h := (G.mem_neighborFinset z t).mpr (hyz ▸ hty.symm)
            rw [hNz] at h; simp [htu, ht.2.1, ht.2.2.1, htz₁] at h
          · have h := (G.mem_neighborFinset v t).mpr (hyv ▸ hty.symm)
            rw [hNv] at h; simp [htu, ht.1] at h
          · have h := (G.mem_neighborFinset z₂ t).mpr (hyz₂ ▸ hty.symm)
            rw [hNz₂] at h; simp [htz₁, ht.2.2.2] at h
    have hz₃w : z₃ ≠ w := fun h ↦ by
      have h1 := (G.mem_neighborFinset w z₂).mpr (h ▸ hz₂z₃.symm)
      rw [hNw] at h1; simp [hz₂v, hz₂w₁, hz₂w₂] at h1
    have hz₃x₁ : z₃ ≠ x₁ := fun h ↦ by
      have h1 := (G.mem_neighborFinset x₁ z₂).mpr (h ▸ hz₂z₃.symm)
      rw [hNx₁] at h1; simp [hz₂w₁, hz₂z] at h1
    have hz₃x₂ : z₃ ≠ x₂ := fun h ↦ by
      have h1 := (G.mem_neighborFinset x₂ z₂).mpr (h ▸ hz₂z₃.symm)
      rw [hNx₂] at h1; simp [hz₂w₂, hz₂z] at h1
    have hfw₁0 : f w₁ = 0 := hsupp w₁ (by simp [hzw₁.symm, hw₁v, hz₂w₁.symm])
    have hfw₂0 : f w₂ = 0 := hsupp w₂ (by simp [hzw₂.symm, hw₂v, hz₂w₂.symm])
    have hsum_w : ∑ y ∈ G.neighborFinset w, f y = -1 := by
      rw [hNw, Finset.sum_insert (by simp [hw₁v.symm, hw₂v.symm]), Finset.sum_pair hw₁w₂,
        hfw₁0, hfw₂0]; simp [f, hzv.symm]
    have hsum_x₁ : ∑ y ∈ G.neighborFinset x₁, f y = 1 := by
      rw [hNx₁, Finset.sum_pair hzw₁.symm, hfw₁0]; simp [f]
    have hsum_x₂ : ∑ y ∈ G.neighborFinset x₂, f y = 1 := by
      rw [hNx₂, Finset.sum_pair hzw₂.symm, hfw₂0]; simp [f]
    have hsum_z₃ : ∑ y ∈ G.neighborFinset z₃, f y = -1 := by
      rw [Finset.sum_eq_single z₂]
      · simp [f, hz₂z, hz₂v]
      · intro y hy hyz₂; apply hsupp y
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have hz₃y : G.Adj z₃ y := (G.mem_neighborFinset z₃ y).mp hy
        refine ⟨fun hyz ↦ ?_, fun hyv ↦ ?_, hyz₂⟩
        · have hz₃u : z₃ = u := by
            have h1 := (G.mem_neighborFinset z z₃).mpr (hyz ▸ hz₃y.symm)
            rw [hNz] at h1
            simpa [hz₃x₁, hz₃x₂, hz₃z₁] using h1
          have h2 := (G.mem_neighborFinset u z₂).mpr (hz₃u ▸ hz₂z₃.symm)
          rw [hNu] at h2; simp [hz₂v, hz₂z] at h2
        · have hz₃u : z₃ = u := by
            have h1 := (G.mem_neighborFinset v z₃).mpr (hyv ▸ hz₃y.symm)
            rw [hNv] at h1
            simpa [hz₃w] using h1
          have h2 := (G.mem_neighborFinset u z₂).mpr (hz₃u ▸ hz₂z₃.symm)
          rw [hNu] at h2; simp [hz₂v, hz₂z] at h2
      · intro hnot; exact absurd ((G.mem_neighborFinset z₃ z₂).mpr hz₂z₃.symm) hnot
    have hnum_le : (normLapGapNum G) f ≤ 11 / 6 := by
      rw [(normLapGapNum_apply G),
        ← Finset.sum_subset (s₁ := {w, x₁, x₂, z₃}) (Finset.subset_univ _)
          (fun t _ ht ↦ by rw [hnb_zero t ht]; ring),
        Finset.sum_insert (by simp [hx₁w.symm, hx₂w.symm, hz₃w.symm]),
        Finset.sum_insert (by simp [hx₁x₂, hz₃x₁.symm]), Finset.sum_pair hz₃x₂.symm,
        hdw, hdx₁, hdx₂, hsum_w, hsum_x₁, hsum_x₂, hsum_z₃]
      have hz₃_inv : (G.degree z₃ : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by exact_mod_cast (hd ▸ G.minDegree_le_degree z₃))
      norm_num at hz₃_inv ⊢; linarith
    linarith [(Connected.quarter_mul_normLapGapDen_le_normLapGapNum_of_eq_half hG) hN hε f]
  have hinter_z₁u : (G.neighborFinset z₁ ∩ G.neighborFinset u).Nonempty :=
    ⟨z, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset z₁ z).mpr hzz₁.symm, (G.mem_neighborFinset u z).mpr huz⟩⟩
  have hsum_z₁u :=
    (Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half hG) hN hε.symm.le hz₁u hinter_z₁u
  have hv_not_Nz₁ : v ∉ G.neighborFinset z₁ := fun h ↦ by
    have h1 := (G.mem_neighborFinset v z₁).mpr ((G.mem_neighborFinset z₁ v).mp h).symm
    rw [hNv] at h1; simp [hz₁u, hz₁w] at h1
  have hsymm_z₁u_eq :
      symmDiff (G.neighborFinset z₁) (G.neighborFinset u) =
        insert v ((G.neighborFinset z₁).erase z) := by
    ext t
    simp only [Finset.mem_symmDiff, hNu, Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
    have hz_in : z ∈ G.neighborFinset z₁ := (G.mem_neighborFinset z₁ z).mpr hzz₁.symm
    constructor
    · rintro (⟨ht1, ht2⟩ | ⟨rfl | rfl, ht2⟩)
      · exact Or.inr ⟨fun h ↦ ht2 (Or.inr h), ht1⟩
      · exact Or.inl rfl
      · exact (ht2 hz_in).elim
    · rintro (rfl | ⟨htz, ht1⟩)
      · exact Or.inr ⟨Or.inl rfl, hv_not_Nz₁⟩
      · exact Or.inl ⟨ht1, fun h ↦ h.elim (fun hv ↦ hv_not_Nz₁ (hv ▸ ht1)) htz⟩
  let B3 := ((G.neighborFinset z₁).erase z).filter fun b ↦ G.degree b = 3
  have hB3_ge3 : 3 ≤ #B3 := by
    rw [hsymm_z₁u_eq, Finset.sum_insert (by simp [hv_not_Nz₁]), hdv] at hsum_z₁u
    have hle := sum_inv_deg_sub_quarter_le_twelfth_mul_card_deg_three
      (S := (G.neighborFinset z₁).erase z) fun b hb ↦
        hz₁_nbr_ge3 b ((G.mem_neighborFinset z₁ b).mp (Finset.mem_erase.mp hb).2)
    rw [show ((2 : ℕ) : ℝ)⁻¹ - 1 / 4 = 1 / 4 by norm_num] at hsum_z₁u
    exact_mod_cast (by linarith : (3 : ℝ) ≤ (#B3 : ℝ))
  have hdz₁_ge4 : 4 ≤ G.degree z₁ := by
    have hcard : #B3 ≤ #((G.neighborFinset z₁).erase z) :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset z₁ z).mpr hzz₁.symm),
      G.card_neighborFinset_eq_degree] at hcard; omega
  obtain ⟨b₁, hb₁, b₂, hb₂, hb₁b₂⟩ := Finset.one_lt_card.mp (by omega : 1 < #B3)
  have hdb₁ : G.degree b₁ = 3 := (Finset.mem_filter.mp hb₁).2
  have hdb₂ : G.degree b₂ = 3 := (Finset.mem_filter.mp hb₂).2
  have hz₁b₁ : G.Adj z₁ b₁ :=
    (G.mem_neighborFinset z₁ b₁).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb₁).1).2
  have hz₁b₂ : G.Adj z₁ b₂ :=
    (G.mem_neighborFinset z₁ b₂).mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb₂).1).2
  obtain ⟨b', hb'_mem, hdb'⟩ := exists_deg_two_in_symmDiff_of_deg_three hG hN hd hε hb₁b₂ hdb₁ hdb₂
    ⟨z₁, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset b₁ z₁).mpr hz₁b₁.symm, (G.mem_neighborFinset b₂ z₁).mpr hz₁b₂.symm⟩⟩
  obtain ⟨c', hc'b', hdc'⟩ := (Connected.exists_adj_degree_eq_two_of_degree_eq_two hG) hN hd hε hdb'
  have hcontra : ∀ {b : V}, G.degree b = 3 → G.Adj z₁ b → G.Adj b b' → False := fun hb hzb hbb' ↦ by
    have := (propA2_deg_three_neighbors_deg_two hG hN hd hε hc'b' hbb'.symm hdc' hdb' hb).2 z₁
      hzb.symm; omega
  rw [Finset.symmDiff_def, Finset.mem_union] at hb'_mem
  rcases hb'_mem with hb'1 | hb'2
  · exact hcontra hdb₁ hz₁b₁ ((G.mem_neighborFinset b₁ b').mp (Finset.mem_sdiff.mp hb'1).1)
  · exact hcontra hdb₂ hz₁b₂ ((G.mem_neighborFinset b₂ b').mp (Finset.mem_sdiff.mp hb'2).1)
/-- Given `8` pairwise distinct vertices in a connected graph `G` with the exact
`bipartiteBookGraph 3` neighborhoods, `G` is isomorphic to `bipartiteBookGraph 3`. -/
private lemma propA2_iso_bipartiteBookGraph_three [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {w z v w₁ w₂ u x₁ x₂ : V}
    (hNw : G.neighborFinset w = {v, w₁, w₂}) (hNz : G.neighborFinset z = {u, x₁, x₂})
    (hNv : G.neighborFinset v = {u, w}) (hNw₁ : G.neighborFinset w₁ = {w, x₁})
    (hNw₂ : G.neighborFinset w₂ = {w, x₂}) (hNu : G.neighborFinset u = {v, z})
    (hNx₁ : G.neighborFinset x₁ = {w₁, z}) (hNx₂ : G.neighborFinset x₂ = {w₂, z})
    (hzw : z ≠ w) (hvw : v ≠ w) (hw₁w : w₁ ≠ w) (hw₂w : w₂ ≠ w) (huw : u ≠ w)
    (hx₁w : x₁ ≠ w) (hx₂w : x₂ ≠ w) (hzv : z ≠ v) (hzw₁ : z ≠ w₁) (hzw₂ : z ≠ w₂)
    (hzu : z ≠ u) (hzx₁ : z ≠ x₁) (hzx₂ : z ≠ x₂) (hw₁v : w₁ ≠ v) (hw₂v : w₂ ≠ v)
    (huv : u ≠ v) (hx₁v : x₁ ≠ v) (hx₂v : x₂ ≠ v) (hw₁w₂ : w₁ ≠ w₂) (hw₁u : w₁ ≠ u)
    (hw₁x₁ : w₁ ≠ x₁) (hx₂w₁ : x₂ ≠ w₁) (hw₂u : w₂ ≠ u) (hx₁w₂ : x₁ ≠ w₂) (hw₂x₂ : w₂ ≠ x₂)
    (hux₁ : u ≠ x₁) (hux₂ : u ≠ x₂) (hx₁x₂ : x₁ ≠ x₂) :
    Nonempty (G ≃g bipartiteBookGraph 3) := by
  let f : Fin 2 ⊕ (Fin 3 × Fin 2) → V
    | .inl 0 => w
    | .inl 1 => z
    | .inr (0, 0) => v
    | .inr (1, 0) => w₁
    | .inr (2, 0) => w₂
    | .inr (0, 1) => u
    | .inr (1, 1) => x₁
    | .inr (2, 1) => x₂
  have himg3 : ∀ g : Fin 3 → V, Finset.univ.image g = {g 0, g 1, g 2} := fun g ↦ by
    ext t; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩)
        (fun h12 ↦ h12.elim (fun h1 ↦ ⟨1, h1.symm⟩) (fun h2 ↦ ⟨2, h2.symm⟩))⟩
  have hnb : ∀ p : Fin 2 ⊕ (Fin 3 × Fin 2),
      G.neighborFinset (f p) = ((bipartiteBookGraph 3).neighborFinset p).image f := by
    rintro (b | ⟨i, b⟩)
    · fin_cases b <;>
        rw [neighborFinset_bipartiteBookGraph_inl, Finset.map_eq_image, Finset.image_image,
          himg3] <;> simp [f, hNw, hNz]
    · fin_cases i <;> fin_cases b <;> rw [neighborFinset_bipartiteBookGraph_inr] <;>
        simp [f, hNv, hNw₁, hNw₂, hNu, hNx₁, hNx₂, Finset.pair_comm]
  have hinj : Function.Injective f := by
    intro p q hpq
    rcases p with b₁ | ⟨i₁, b₁⟩ <;> rcases q with b₂ | ⟨i₂, b₂⟩
    · fin_cases b₁ <;> fin_cases b₂ <;> simp [f, hzw, hzw.symm] at hpq ⊢
    · fin_cases b₁ <;> fin_cases i₂ <;> fin_cases b₂ <;>
        simp [f, hvw.symm, hw₁w.symm, hw₂w.symm, huw.symm, hx₁w.symm, hx₂w.symm,
          hzv, hzw₁, hzw₂, hzu, hzx₁, hzx₂] at hpq
    · fin_cases i₁ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        simp [f, hvw, hw₁w, hw₂w, huw, hx₁w, hx₂w,
          hzv.symm, hzw₁.symm, hzw₂.symm, hzu.symm, hzx₁.symm, hzx₂.symm] at hpq
    · fin_cases i₁ <;> fin_cases b₁ <;> fin_cases i₂ <;> fin_cases b₂ <;>
        simp [f, hw₁v, hw₁v.symm, hw₂v, hw₂v.symm, huv, huv.symm, hx₁v, hx₁v.symm,
          hx₂v, hx₂v.symm, hw₁w₂, hw₁w₂.symm, hw₁u, hw₁u.symm, hw₁x₁, hw₁x₁.symm,
          hx₂w₁, hx₂w₁.symm, hw₂u, hw₂u.symm, hx₁w₂, hx₁w₂.symm, hw₂x₂, hw₂x₂.symm,
          hux₁, hux₁.symm, hux₂, hux₂.symm, hx₁x₂, hx₁x₂.symm] at hpq ⊢
  have hclosed : ∀ a ∈ Set.range f, ∀ b : V, G.Adj a b → b ∈ Set.range f := by
    rintro _ ⟨p, rfl⟩ b hab
    have hb : b ∈ ((bipartiteBookGraph 3).neighborFinset p).image f := by
      rw [← hnb p]; exact (G.mem_neighborFinset _ _).mpr hab
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨q, rfl⟩
  have hsurj : Function.Surjective f := fun a ↦ by
    obtain ⟨p⟩ := hG.preconnected w a
    exact mem_of_walk_closed hclosed p ⟨.inl 0, rfl⟩
  let iso : bipartiteBookGraph 3 ≃g G :=
    { toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩
      map_rel_iff' := fun {p q} ↦ by
        change G.Adj (f p) (f q) ↔ (bipartiteBookGraph 3).Adj p q
        rw [← G.mem_neighborFinset, hnb p, Finset.mem_image]
        exact ⟨fun ⟨r, hr, hrf⟩ ↦ by
            rw [← hinj hrf]; exact ((bipartiteBookGraph 3).mem_neighborFinset p r).mp hr,
          fun hpq ↦ ⟨q, ((bipartiteBookGraph 3).mem_neighborFinset p q).mpr hpq, rfl⟩⟩ }
  exact ⟨iso.symm⟩
/-- If a connected graph `G` on at least `3` vertices with `G.minDegree = 2` and
`normLapGapFromOne G = 1 / 2` contains a path `u ~ v ~ w` with `G.degree u = 2`,
`G.degree v = 2`, and `G.degree w = 3`, then `G` is isomorphic to the `3`-book graph
`bipartiteBookGraph 3` on `8` vertices. -/
theorem Connected.nonempty_iso_bipartiteBookGraph_three_of_path_deg_two_two_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : G.minDegree = 2) (hε : (normLapGapFromOne G) = 1 / 2)
    (hpath : ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧
      G.degree u = 2 ∧ G.degree v = 2 ∧ G.degree w = 3) :
    Nonempty (G ≃g bipartiteBookGraph 3) := by
  let _ := Classical.decEq V
  obtain ⟨u, v, w, huv, hvw, hdu, hdv, hdw⟩ := hpath
  obtain ⟨hnot_wu, hw_nbr_deg2⟩ :=
    propA2_deg_three_neighbors_deg_two hG hN hd hε huv hvw hdu hdv hdw
  have huw : u ≠ w := fun h ↦ by rw [h] at hdu; omega
  have hNv := neighborFinset_eq_pair_of_adj_adj hdv huv.symm hvw huw
  obtain ⟨w₁, w₂, hw₁v, hw₂v, hw₁w₂, hww₁, hww₂, hNw⟩ :=
    neighborFinset_eq_triple_of_degree_three hdw hvw.symm
  have hdw₁ := hw_nbr_deg2 w₁ hww₁; have hdw₂ := hw_nbr_deg2 w₂ hww₂
  have hw₁u : w₁ ≠ u := fun h ↦ hnot_wu (h ▸ hww₁)
  have hw₂u : w₂ ≠ u := fun h ↦ hnot_wu (h ▸ hww₂)
  obtain ⟨x₁, hx₁w, hw₁x₁, hNw₁⟩ := neighborFinset_eq_pair_of_degree_two hdw₁ hww₁.symm
  obtain ⟨x₂, hx₂w, hw₂x₂, hNw₂⟩ := neighborFinset_eq_pair_of_degree_two hdw₂ hww₂.symm
  obtain ⟨hux₁, _, hdx₁⟩ := degree_eq_two_of_symmDiff_subset_pair (a := u) (b := x₁)
    hG hN hd hε hw₁v.symm ⟨w, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v w).mpr hvw, (G.mem_neighborFinset w₁ w).mpr hww₁.symm⟩⟩
    (by rw [hNv, Finset.pair_comm, hNw₁]; exact symmDiff_pair_subset)
  obtain ⟨hux₂, _, hdx₂⟩ := degree_eq_two_of_symmDiff_subset_pair (a := u) (b := x₂)
    hG hN hd hε hw₂v.symm ⟨w, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v w).mpr hvw, (G.mem_neighborFinset w₂ w).mpr hww₂.symm⟩⟩
    (by rw [hNv, Finset.pair_comm, hNw₂]; exact symmDiff_pair_subset)
  have hx₁v : x₁ ≠ v := fun h ↦ by
    have h1 := (G.mem_neighborFinset v w₁).mpr (h ▸ hw₁x₁.symm)
    rw [hNv] at h1; simp [hw₁u, hww₁.ne.symm] at h1
  have hx₂v : x₂ ≠ v := fun h ↦ by
    have h1 := (G.mem_neighborFinset v w₂).mpr (h ▸ hw₂x₂.symm)
    rw [hNv] at h1; simp [hw₂u, hww₂.ne.symm] at h1
  have hx₁w₂ : x₁ ≠ w₂ := fun h ↦
    (propA2_deg_three_neighbors_deg_two hG hN hd hε (h ▸ hw₁x₁) hww₂.symm hdw₁ hdw₂ hdw).1 hww₁
  have hx₂w₁ : x₂ ≠ w₁ := fun h ↦
    (propA2_deg_three_neighbors_deg_two hG hN hd hε (h ▸ hw₂x₂) hww₁.symm hdw₂ hdw₁ hdw).1 hww₂
  have hx₁x₂ : x₁ ≠ x₂ := fun h ↦
    not_path_deg_two_of_exists_degree_ge_three hG hN hd hε (by omega : 3 ≤ G.degree w)
      hw₁w₂ hw₁x₁ (h ▸ hw₂x₂.symm) hdw₁ hdx₁ hdw₂
  obtain ⟨z₀, hz₀v, huz₀, hNu⟩ := neighborFinset_eq_pair_of_degree_two hdu huv
  obtain ⟨y₁, hy₁w₁, hx₁y₁, hNx₁⟩ := neighborFinset_eq_pair_of_degree_two hdx₁ hw₁x₁.symm
  obtain ⟨y₂, hy₂w₂, hx₂y₂, hNx₂⟩ := neighborFinset_eq_pair_of_degree_two hdx₂ hw₂x₂.symm
  have hdeg_ge3 : ∀ {a b c : V}, G.Adj a b → G.Adj b c → a ≠ c →
      G.degree a = 2 → G.degree b = 2 → 3 ≤ G.degree c := by
    intro a b c hab hbc hac hda hdb
    have hmin := hd ▸ G.minDegree_le_degree c; by_contra hlt
    exact not_path_deg_two_of_exists_degree_ge_three hG hN hd hε (by omega : 3 ≤ G.degree w)
      hac hab hbc hda hdb (by omega)
  have hdz₀3 := hdeg_ge3 huv.symm huz₀ hz₀v.symm hdv hdu
  have hdy₁3 := hdeg_ge3 hw₁x₁ hx₁y₁ hy₁w₁.symm hdw₁ hdx₁
  have hdy₂3 := hdeg_ge3 hw₂x₂ hx₂y₂ hy₂w₂.symm hdw₂ hdx₂
  have hdeg_ne2 : ∀ {a b : V}, 3 ≤ G.degree a → G.degree b = 2 → a ≠ b :=
    fun ha hb h ↦ by rw [h] at ha; omega
  have hy₁y₂_eq : y₁ = y₂ :=
    propA2_outer_hub_eq hG hN hε hdw (by rw [hNw]; ext t; simp [or_comm, or_left_comm])
      hw₁v hw₂v hNw₁ hNw₂ hNx₁ hNx₂ hdv hdx₁ hdx₂ hdy₁3 hdy₂3 hx₁x₂ hx₁w hx₂w
      (hdeg_ne2 hdy₁3 hdw₁) (hdeg_ne2 hdy₁3 hdw₂) (hdeg_ne2 hdy₁3 hdv)
      (hdeg_ne2 hdy₂3 hdw₁) (hdeg_ne2 hdy₂3 hdw₂) (hdeg_ne2 hdy₂3 hdv)
  have hz₀y₁_eq : z₀ = y₁ :=
    propA2_outer_hub_eq hG hN hε hdw hNw hw₂v.symm hw₁w₂
      (by rw [hNv]; ext t; simp [or_comm]) hNw₁ hNu hNx₁ hdw₂ hdu hdx₁ hdz₀3 hdy₁3 hux₁ huw hx₁w
      (hdeg_ne2 hdz₀3 hdv) (hdeg_ne2 hdz₀3 hdw₁) (hdeg_ne2 hdz₀3 hdw₂)
      (hdeg_ne2 hdy₁3 hdv) (hdeg_ne2 hdy₁3 hdw₁) (hdeg_ne2 hdy₁3 hdw₂)
  set z : V := z₀
  have hzy₁ : y₁ = z := hz₀y₁_eq.symm
  have hzy₂ : y₂ = z := hy₁y₂_eq.symm.trans hzy₁
  rw [hzy₁] at hx₁y₁ hNx₁
  rw [hzy₂] at hx₂y₂ hNx₂
  have hzw : z ≠ w := fun h ↦ hnot_wu (h ▸ huz₀.symm)
  have hzu := hdeg_ne2 hdz₀3 hdu; have hzv := hdeg_ne2 hdz₀3 hdv
  have hzw₁ := hdeg_ne2 hdz₀3 hdw₁; have hzw₂ := hdeg_ne2 hdz₀3 hdw₂
  have hzx₁ := hdeg_ne2 hdz₀3 hdx₁; have hzx₂ := hdeg_ne2 hdz₀3 hdx₂
  have hdz_le4 := propA2_hub_degree_le_four hG hN hε hdw hdu hdx₁ hdx₂ (by omega)
    hNw hNv hNw₁ hNw₂ hNu hNx₁ hNx₂ huz₀ hx₁y₁ hx₂y₂ huw hx₁w hx₂w hux₁ hux₂ hx₁x₂ hzv hzw₁ hzw₂
  have hdz_ne4 := propA2_hub_degree_ne_four hG hN hd hε hdw hdv hdx₁ hdx₂
    hNw hNv hNw₁ hNw₂ hNu hNx₁ hNx₂ huz₀ hx₁y₁ hx₂y₂ hw₁v hw₂v hw₁w₂ hx₁w hx₂w hux₁ hux₂ hx₁x₂
    hzw hzu hzv hzw₁ hzw₂ hzx₁ hzx₂
  have hdz3 : G.degree z = 3 := by omega
  have hNz := neighborFinset_eq_triple_of_adj hdz3 huz₀.symm hx₁y₁.symm hx₂y₂.symm hux₁ hux₂ hx₁x₂
  exact propA2_iso_bipartiteBookGraph_three hG hNw hNz hNv hNw₁ hNw₂ hNu hNx₁ hNx₂
    hzw hvw.ne hww₁.ne.symm hww₂.ne.symm huw hx₁w hx₂w hzv hzw₁ hzw₂ hzu hzx₁ hzx₂
    hw₁v hw₂v huv.ne hx₁v hx₂v hw₁w₂ hw₁u hw₁x₁.ne hx₂w₁ hw₂u hx₁w₂ hw₂x₂.ne hux₁ hux₂ hx₁x₂
/-- Under `G.Connected`, `3 ≤ Fintype.card V`, `G.minDegree = 2`, and `normLapGapFromOne G = 1 / 2`,
a path `u ~ v ~ w` with degrees `(2, 2, 3)` implies `IsBipartiteBookGraph G`. -/
theorem Connected.isBipartiteBookGraph_of_path_deg_two_two_three {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2)
    (hpath : ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧
      G.degree u = 2 ∧ G.degree v = 2 ∧ G.degree w = 3) :
    (IsBipartiteBookGraph G) := by
  obtain ⟨e⟩ := (Connected.nonempty_iso_bipartiteBookGraph_three_of_path_deg_two_two_three hG) hN hd
    hε hpath
  exact ⟨3, by omega, ⟨e⟩⟩
end PropA2

/-! ### 6. Lemma 28 (``): Exclusion of Degree-3 Vertices Outside `B₃` -/

section LemmaA5

variable {V : Type*} [Fintype V]
/-- If a connected graph `G` on at least `3` vertices with `G.minDegree = 2` and
`normLapGapFromOne G = 1 / 2` is not isomorphic to `bipartiteBookGraph 3`, then `G` has no vertex
of degree `3`. -/
theorem Connected.degree_ne_three_of_not_iso_book {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : (normLapGapFromOne G) = 1 / 2)
    (hnb3 : ¬ Nonempty (G ≃g bipartiteBookGraph 3)) (u : V) :
    G.degree u ≠ 3 := by
  let _ := Classical.decEq V
  intro hdu
  have hdeg3_nbr_ge3 : ∀ {a b : V}, G.degree a = 3 → G.Adj a b → 3 ≤ G.degree b := by
    intro a b hda hab
    have hmin := hd ▸ G.minDegree_le_degree b; by_contra hlt
    have hdb : G.degree b = 2 := by omega
    obtain ⟨c, hcb, hdc⟩ := (Connected.exists_adj_degree_eq_two_of_degree_eq_two hG) hN hd hε hdb
    exact hnb3 ((Connected.nonempty_iso_bipartiteBookGraph_three_of_path_deg_two_two_three hG) hN
      hd hε
      ⟨c, b, a, hcb, hab.symm, hdc, hdb, hda⟩)
  have hno_dist2_le3 : ∀ {v w : V}, G.Adj u v → G.Adj v w → u ≠ w → 4 ≤ G.degree w := by
    intro v w huv hvw huw
    have hmin := hd ▸ G.minDegree_le_degree w
    have hinter_uw : (G.neighborFinset u ∩ G.neighborFinset w).Nonempty :=
      ⟨v, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset u v).mpr huv, (G.mem_neighborFinset w v).mpr hvw.symm⟩⟩
    have hsymm_ge := (Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half hG) hN hε.symm.le
      huw
      hinter_uw
    by_contra hlt
    rcases (by omega : G.degree w = 2 ∨ G.degree w = 3) with hdw2 | hdw3
    · obtain ⟨u₁, u₂, _, _, _, huu₁, huu₂, hNu⟩ :=
        neighborFinset_eq_triple_of_degree_three hdu huv
      obtain ⟨w₁, _, _, hNw⟩ := neighborFinset_eq_pair_of_degree_two hdw2 hvw.symm
      have hsymm_sub : symmDiff (G.neighborFinset u) (G.neighborFinset w) ⊆ {u₁, u₂, w₁} := by
        intro z hz; rw [Finset.mem_symmDiff, hNu, hNw] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
      have hdu₁ := hdeg3_nbr_ge3 hdu huu₁
      have hdu₂ := hdeg3_nbr_ge3 hdu huu₂
      have hle := (degree_eq_two_of_symmDiff_subset_triple_of_ge_three
        hG hN hd hε huw hinter_uw hdu₁ hsymm_sub).2.1
      omega
    · obtain ⟨z, hz, hdz2⟩ := exists_deg_two_in_symmDiff_of_deg_three hG hN hd hε huw hdu hdw3
        hinter_uw
      rw [Finset.symmDiff_def, Finset.mem_union] at hz
      rcases hz with hz1 | hz2
      · have := hdeg3_nbr_ge3 hdu ((G.mem_neighborFinset u z).mp (Finset.mem_sdiff.mp hz1).1)
        omega
      · have := hdeg3_nbr_ge3 hdw3 ((G.mem_neighborFinset w z).mp (Finset.mem_sdiff.mp hz2).1)
        omega
  have hNu_gt1 : 1 < #(G.neighborFinset u) := by
    rw [G.card_neighborFinset_eq_degree, hdu]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hNu_gt1
  have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
  have huy : G.Adj u y := (G.mem_neighborFinset u y).mp hy
  have hsum_xy := (Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half hG) hN hε.symm.le hxy
    ⟨u, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset x u).mpr hux.symm, (G.mem_neighborFinset y u).mpr huy.symm⟩⟩
  have hnonpos :
      ∑ w ∈ symmDiff (G.neighborFinset x) (G.neighborFinset y),
          ((G.degree w : ℝ)⁻¹ - 1 / 4) ≤ 0 := by
    refine Finset.sum_nonpos fun w hw ↦ ?_
    have hwu : u ≠ w := by
      rintro rfl; rw [Finset.mem_symmDiff] at hw
      rcases hw with ⟨_, h⟩ | ⟨_, h⟩
      · exact h ((G.mem_neighborFinset y u).mpr huy.symm)
      · exact h ((G.mem_neighborFinset x u).mpr hux.symm)
    rw [Finset.symmDiff_def, Finset.mem_union] at hw
    rcases hw with hw1 | hw2
    · exact inv_deg_sub_quarter_nonpos
        (hno_dist2_le3 hux ((G.mem_neighborFinset x w).mp (Finset.mem_sdiff.mp hw1).1) hwu)
    · exact inv_deg_sub_quarter_nonpos
        (hno_dist2_le3 huy ((G.mem_neighborFinset y w).mp (Finset.mem_sdiff.mp hw2).1) hwu)
  linarith

/-- If a connected graph `G` on at least `3` vertices with `G.minDegree = 2` and
`normLapGapFromOne G = 1 / 2` is not a bipartite book graph, then `G` has no vertex of degree
`3`. -/
theorem Connected.degree_ne_three_of_not_isBipartiteBookGraph {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (hd : G.minDegree = 2)
    (hε : normLapGapFromOne G = 1 / 2) (hnb : ¬ IsBipartiteBookGraph G) (u : V) :
    G.degree u ≠ 3 :=
  Connected.degree_ne_three_of_not_iso_book hG hN hd hε (fun ⟨e⟩ ↦ hnb ⟨3, by omega, ⟨e⟩⟩) u
end LemmaA5
end Papers.arxiv_2110_08751

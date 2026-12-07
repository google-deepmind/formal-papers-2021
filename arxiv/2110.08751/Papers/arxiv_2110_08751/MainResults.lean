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

public import Papers.arxiv_2110_08751.MinDegreeOneCore
public import Papers.arxiv_2110_08751.NeighborhoodLaplacian
public import Papers.arxiv_2110_08751.PetalBookGraphs
public import Papers.arxiv_2110_08751.SpectralGap

import Papers.arxiv_2110_08751.MinDegreeThree
import Papers.arxiv_2110_08751.MinDegreeTwo
import Papers.arxiv_2110_08751.UpperBound

/-!
# Main Theorems of *Petals and Books: The Largest Laplacian Spectral Gap from 1*

This module assembles the headline results of Jürgen Jost, Raffaella Mulas, and Dong Zhang,
*Petals and books: The largest Laplacian spectral gap from 1* (`arXiv:2110.08751v5`,
*Journal of Graph Theory*, DOI `10.1002/jgt.22999`):

1. **Minimum-degree `d = 1` strict sub-extremality (Theorem 29, ``)**: re-exported
   from `MinDegreeOneCore` (`Connected.normLapGapFromOne_lt_half_of_minDegree_eq_one`).
2. **Main extremal theorem (Theorem 1, ``)**: for any connected finite simple graph
   `G` on `3 ≤ Fintype.card V` vertices, `normLapGapFromOne G ≤ 1 / 2`, and equality holds if and
   only if `G` is either a petal graph (`IsPetalGraph G`, when `Fintype.card V` is odd) or a
   bipartite book graph (`IsBipartiteBookGraph G`, when `Fintype.card V` is even).
3. **Spectral determination of petal and book graphs (line 154)**: petal graphs and bipartite book
   graphs are uniquely determined among all finite simple graphs by their normalized Laplacian
   characteristic polynomial (`G.normLapMatrix.charpoly = H.normLapMatrix.charpoly`), and among
   connected finite simple graphs by their distinct eigenvalue set and vertex count
   (`Set.range G.ascNormLapEigenvalue = Set.range H.ascNormLapEigenvalue` and
   `Fintype.card V = Fintype.card W`).
4. **Minimum-degree Alon–Boppana-type upper bound (Theorem 4, ``)**: for any
   connected finite simple graph `G` on `3 ≤ Fintype.card V` vertices with smallest degree
   `2 ≤ G.minDegree`, `normLapGapFromOne G ≤ Real.sqrt (G.minDegree - 1) / G.minDegree`.
5. **Maximal gap interval `(1 / 2, 3 / 2)` (Remark 2, lines 199–202)** and **Neighborhood Laplacian
   convergence bounds (Theorem 5, ``)**: proved unconditionally from Theorem 1 and
   `NeighborhoodLaplacian`.

## Main declarations

- `Papers.arxiv_2110_08751.Connected.normLapGapFromOne_le_and_eq_half_iff`: Theorem 1
  (``).
- `Papers.arxiv_2110_08751.Connected.normLapGapFromOne_eq_half_iff_of_odd_or_even`,
  `Papers.arxiv_2110_08751.Connected.normLapGapFromOne_eq_half_iff_isPetalGraph_of_odd`,
  `Papers.arxiv_2110_08751.Connected.normLapGapFromOne_eq_half_iff_isBipartiteBookGraph_of_even`:
  parity-separated equality characterizations of Theorem 1.
- `nonempty_iso_of_charpoly_normLapMatrix_eq_of_petal_or_book`,
  `Connected.nonempty_iso_of_range_ascNormLapEigenvalue_eq_of_petal_or_book`:
  unconditional (and distinct-eigenvalue) spectral determination of petal and book graphs.
- `Papers.arxiv_2110_08751.Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div`:
  Theorem 4 (``).
- `Papers.arxiv_2110_08751.eq_half_and_eq_three_halves_of_isNormLapGapInterval_connected`,
  `Papers.arxiv_2110_08751.isNormLapGapInterval_connected_half_three_halves_main`:
  unconditional maximality of the gap interval `(1 / 2, 3 / 2)` (Remark 2).
- `Papers.arxiv_2110_08751.Connected.neighborhoodNormLap_sharp_bounds`: Theorem 5
  (``).

## Source correspondence

Corresponds to `arXiv:2110.08751v5` (`Gap1.tex`):
- Section 2 (``), Theorem 1 (``, lines 146–151), spectral
  uniqueness remark (line 154), Remark 2 (lines 199–202), Theorem 4 (``,
  lines 205–210), and Theorem 5 (``, lines 226–239).
- Section 3.2.3 (``), Theorem 29 (lines 984–989), re-exported from
  `MinDegreeOneCore`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_08751

open SimpleGraph

section MainTheorems

variable {V : Type*} [Fintype V]

/-- For any connected finite simple graph `G` on `3 ≤ Fintype.card V` vertices, the normalized
Laplacian spectral gap from `1` satisfies `normLapGapFromOne G ≤ 1 / 2`, and equality
`normLapGapFromOne G = 1 / 2` holds if and only if `G` is either a petal graph (`IsPetalGraph G`)
or a bipartite book graph (`IsBipartiteBookGraph G`). -/
theorem Connected.normLapGapFromOne_le_and_eq_half_iff
    {G : SimpleGraph V} (hG : G.Connected) (hN : 3 ≤ Fintype.card V) :
    normLapGapFromOne G ≤ 1 / 2 ∧
      (normLapGapFromOne G = 1 / 2 ↔ IsPetalGraph G ∨ IsBipartiteBookGraph G) := by
  let _ := Classical.decRel G.Adj
  refine ⟨Connected.normLapGapFromOne_le_half hG hN, ?_⟩
  constructor
  · intro hε
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hmin_pos : 1 ≤ G.minDegree := by
      have : Nonempty V := inferInstance
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [hv, ← G.card_neighborFinset_eq_degree]
      obtain ⟨u, hu⟩ := exists_ne v
      obtain ⟨p⟩ := hG.preconnected v u
      cases p with
      | nil => exact absurd rfl hu
      | cons hadj _ => exact Finset.card_pos.mpr ⟨_, (G.mem_neighborFinset _ _).mpr hadj⟩
    rcases (by omega : G.minDegree = 1 ∨ G.minDegree = 2 ∨ 3 ≤ G.minDegree) with
      hd1 | hd2 | hd3
    · by_cases hP4 : Nonempty (G ≃g pathGraph 4)
      · obtain ⟨e⟩ := hP4
        exact Or.inr ((Iso.isBipartiteBookGraph_iff e).mpr isBipartiteBookGraph_pathGraph_four)
      · exfalso
        have hlt := Connected.normLapGapFromOne_lt_half_of_minDegree_eq_one hG hN hd1 hP4
        linarith
    · exact Connected.isPetalGraph_or_isBipartiteBookGraph_of_minDegree_eq_two hG hN hd2 hε
    · exfalso
      have hlt := Connected.normLapGapFromOne_lt_half_of_three_le_minDegree hG hN hd3
      linarith
  · rintro (hp | hb)
    · exact IsPetalGraph.normLapGapFromOne_eq_half hp
    · exact IsBipartiteBookGraph.normLapGapFromOne_eq_half hb

/-- Parity-separated equality characterization: on a connected finite simple graph `G` with
`3 ≤ Fintype.card V`, `normLapGapFromOne G = 1 / 2` holds if and only if either
`Odd (Fintype.card V)` and `IsPetalGraph G`, or `Even (Fintype.card V)` and
`IsBipartiteBookGraph G`. -/
theorem Connected.normLapGapFromOne_eq_half_iff_of_odd_or_even
    {G : SimpleGraph V} (hG : G.Connected) (hN : 3 ≤ Fintype.card V) :
    normLapGapFromOne G = 1 / 2 ↔
      (Odd (Fintype.card V) ∧ IsPetalGraph G) ∨
        (Even (Fintype.card V) ∧ IsBipartiteBookGraph G) := by
  rw [(Connected.normLapGapFromOne_le_and_eq_half_iff hG hN).2]
  constructor
  · rintro (hp | hb)
    · exact Or.inl ⟨IsPetalGraph.odd_card hp, hp⟩
    · exact Or.inr ⟨IsBipartiteBookGraph.even_card hb, hb⟩
  · rintro (⟨_, hp⟩ | ⟨_, hb⟩)
    · exact Or.inl hp
    · exact Or.inr hb

/-- If `G` is a connected finite simple graph on `3 ≤ Fintype.card V` vertices and
`Odd (Fintype.card V)`, then `normLapGapFromOne G = 1 / 2 ↔ IsPetalGraph G`. -/
theorem Connected.normLapGapFromOne_eq_half_iff_isPetalGraph_of_odd
    {G : SimpleGraph V} (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hodd : Odd (Fintype.card V)) :
    normLapGapFromOne G = 1 / 2 ↔ IsPetalGraph G := by
  rw [Connected.normLapGapFromOne_eq_half_iff_of_odd_or_even hG hN]
  refine ⟨fun h ↦ h.elim And.right (fun ⟨hev, _⟩ ↦ (Nat.not_odd_iff_even.mpr hev hodd).elim),
    fun hp ↦ Or.inl ⟨hodd, hp⟩⟩

/-- If `G` is a connected finite simple graph on `3 ≤ Fintype.card V` vertices and
`Even (Fintype.card V)`, then `normLapGapFromOne G = 1 / 2 ↔ IsBipartiteBookGraph G`. -/
theorem Connected.normLapGapFromOne_eq_half_iff_isBipartiteBookGraph_of_even
    {G : SimpleGraph V} (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (heven : Even (Fintype.card V)) :
    normLapGapFromOne G = 1 / 2 ↔ IsBipartiteBookGraph G := by
  rw [Connected.normLapGapFromOne_eq_half_iff_of_odd_or_even hG hN]
  refine ⟨fun h ↦ h.elim (fun ⟨hodd, _⟩ ↦ (Nat.not_even_iff_odd.mpr hodd heven).elim) And.right,
    fun hb ↦ Or.inr ⟨heven, hb⟩⟩

private lemma nonempty_iso_of_card_eq_and_gap_eq_of_petal_or_book
    {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) (hN : 3 ≤ Fintype.card V) (hcard : Fintype.card V = Fintype.card W)
    (hgapH : normLapGapFromOne H = 1 / 2)
    (hopt : IsPetalGraph G ∨ IsBipartiteBookGraph G) :
    Nonempty (G ≃g H) := by
  have hoptH : IsPetalGraph H ∨ IsBipartiteBookGraph H :=
    ((Connected.normLapGapFromOne_le_and_eq_half_iff hH (hcard ▸ hN)).2).mp hgapH
  rcases hopt with hpG | hbG
  · rcases hoptH with hpH | hbH
    · obtain ⟨eG⟩ := IsPetalGraph.nonempty_iso_friendshipGraph hpG
      obtain ⟨eH⟩ := IsPetalGraph.nonempty_iso_friendshipGraph hpH
      rw [← hcard] at eH
      exact ⟨eG.trans eH.symm⟩
    · exfalso
      have hodd := IsPetalGraph.odd_card hpG
      have hev := IsBipartiteBookGraph.even_card hbH
      rw [← hcard] at hev
      exact Nat.not_odd_iff_even.mpr hev hodd
  · rcases hoptH with hpH | hbH
    · exfalso
      have hev := IsBipartiteBookGraph.even_card hbG
      have hodd := IsPetalGraph.odd_card hpH
      rw [← hcard] at hodd
      exact Nat.not_odd_iff_even.mpr hev hodd
    · obtain ⟨eG⟩ := IsBipartiteBookGraph.nonempty_iso_bipartiteBookGraph hbG
      obtain ⟨eH⟩ := IsBipartiteBookGraph.nonempty_iso_bipartiteBookGraph hbH
      rw [← hcard] at eH
      exact ⟨eG.trans eH.symm⟩

/-- Unconditional spectral determination of petal and book graphs via characteristic polynomials:
if `G` and `H` are finite simple graphs with equal normalized Laplacian characteristic polynomials
`G.normLapMatrix.charpoly = H.normLapMatrix.charpoly` and `G` is a petal graph or a bipartite book
graph, then `G` and `H` are isomorphic. -/
theorem nonempty_iso_of_charpoly_normLapMatrix_eq_of_petal_or_book
    {W : Type*} [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hchar : G.normLapMatrix.charpoly = H.normLapMatrix.charpoly)
    (hopt : IsPetalGraph G ∨ IsBipartiteBookGraph G) :
    Nonempty (G ≃g H) := by
  have hG : G.Connected := hopt.elim IsPetalGraph.connected IsBipartiteBookGraph.connected
  have hN : 3 ≤ Fintype.card V :=
    hopt.elim IsPetalGraph.three_le_card fun hb ↦
      le_trans (by decide) (IsBipartiteBookGraph.four_le_card hb)
  have hH : H.Connected := SimpleGraph.connected_of_charpoly_normLapMatrix_eq hG hchar.symm
  have hcard : Fintype.card V = Fintype.card W := by
    simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree hchar
  have hgapG : normLapGapFromOne G = 1 / 2 :=
    ((Connected.normLapGapFromOne_le_and_eq_half_iff hG hN).2).mpr hopt
  exact nonempty_iso_of_card_eq_and_gap_eq_of_petal_or_book hH hN hcard
    ((normLapGapFromOne_eq_of_charpoly_eq hchar).symm.trans hgapG) hopt

/-- Spectral determination of petal and book graphs via eigenvalue sets and vertex count: if `G` is
a petal graph or a bipartite book graph and `H` is a connected finite simple graph with
`Fintype.card V = Fintype.card W` and
`Set.range G.ascNormLapEigenvalue = Set.range H.ascNormLapEigenvalue`, then `G` and `H` are
isomorphic. -/
theorem Connected.nonempty_iso_of_range_ascNormLapEigenvalue_eq_of_petal_or_book
    {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.Connected) (hcard : Fintype.card V = Fintype.card W)
    (hspec : Set.range G.ascNormLapEigenvalue = Set.range H.ascNormLapEigenvalue)
    (hopt : IsPetalGraph G ∨ IsBipartiteBookGraph G) :
    Nonempty (G ≃g H) := by
  have hG : G.Connected := hopt.elim IsPetalGraph.connected IsBipartiteBookGraph.connected
  have hN : 3 ≤ Fintype.card V :=
    hopt.elim IsPetalGraph.three_le_card fun hb ↦
      le_trans (by decide) (IsBipartiteBookGraph.four_le_card hb)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hgapG : normLapGapFromOne G = 1 / 2 :=
    ((Connected.normLapGapFromOne_le_and_eq_half_iff hG hN).2).mpr hopt
  have hgap_eq : normLapGapFromOne G = normLapGapFromOne H := by
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj⟩ := exists_ascNormLapEigenvalue_abs_one_sub_eq H
      exact hj ▸ normLapGapFromOne_le_of_mem_range (hspec.symm ▸ ⟨j, rfl⟩)
    · obtain ⟨i, hi⟩ := exists_ascNormLapEigenvalue_abs_one_sub_eq G
      exact hi ▸ normLapGapFromOne_le_of_mem_range (hspec ▸ ⟨i, rfl⟩)
  exact nonempty_iso_of_card_eq_and_gap_eq_of_petal_or_book hH hN hcard
    (hgap_eq.symm.trans hgapG) hopt

/-- For any connected finite simple graph `G` on `3 ≤ Fintype.card V` vertices with smallest degree
`2 ≤ G.minDegree`, `normLapGapFromOne G ≤ Real.sqrt (G.minDegree - 1) / G.minDegree`. -/
theorem Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hN : 3 ≤ Fintype.card V)
    (hd : 2 ≤ G.minDegree) :
    normLapGapFromOne G ≤ Real.sqrt ((G.minDegree : ℝ) - 1) / (G.minDegree : ℝ) := by
  rcases eq_or_lt_of_le hd with hd2 | hd3
  · rw [← hd2]
    push_cast
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one]
    exact Connected.normLapGapFromOne_le_half hG hN
  · exact Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div_of_three_le hG hN hd3

/-- Maximality of `(1 / 2, 3 / 2)` among normalized Laplacian gap intervals for connected graphs:
any gap interval `(a, b)` for connected finite simple graphs containing `(1 / 2, 3 / 2)` satisfies
`a = 1 / 2` and `b = 3 / 2`. -/
theorem eq_half_and_eq_three_halves_of_isNormLapGapInterval_connected
    {a b : ℝ} (hsub : Set.Ioo (1 / 2 : ℝ) (3 / 2) ⊆ Set.Ioo a b)
    (hgap : IsNormLapGapInterval (fun G ↦ G.Connected) a b) :
    a = 1 / 2 ∧ b = 3 / 2 := by
  have ha_le : a ≤ 1 / 2 := by
    by_contra! hlt
    let x : ℝ := min ((a + 1 / 2) / 2) 1
    have hx : x ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) :=
      ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
    have hax : a < x := (hsub hx).1
    have hxa : x ≤ (a + 1 / 2) / 2 := min_le_left _ _
    linarith
  have hb_ge : 3 / 2 ≤ b := by
    by_contra! hlt
    let y : ℝ := max ((b + 3 / 2) / 2) 1
    have hy : y ∈ Set.Ioo (1 / 2 : ℝ) (3 / 2) :=
      ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt (by linarith) (by norm_num)⟩
    have hyb : y < b := (hsub hy).2
    have hby : (b + 3 / 2) / 2 ≤ y := le_max_left _ _
    linarith
  obtain ⟨_, hN₀⟩ := hgap
  obtain ⟨N, hN4, G, hG, hall⟩ := hN₀ 4
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  have hN3 : 3 ≤ Fintype.card (Fin N) := by omega
  have hN4' : 4 ≤ Fintype.card (Fin N) := by omega
  have : Nonempty (Fin N) := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := exists_ascNormLapEigenvalue_abs_one_sub_eq G
  have hge_half : 1 / 2 ≤ normLapGapFromOne G := by
    by_contra! hlt
    rw [← hi₀, abs_lt] at hlt
    exact hall i₀ (hsub ⟨by linarith, by linarith⟩)
  have hmain := Connected.normLapGapFromOne_le_and_eq_half_iff hG hN3
  have heq_half : normLapGapFromOne G = 1 / 2 := le_antisymm hmain.1 hge_half
  have hmem_both : (1 / 2 : ℝ) ∈ Set.range G.ascNormLapEigenvalue ∧
      (3 / 2 : ℝ) ∈ Set.range G.ascNormLapEigenvalue := by
    rcases hmain.2.mp heq_half with hp | hb
    · exact IsPetalGraph.mem_range_ascNormLapEigenvalue_half_and_three_halves hp hN4'
    · exact IsBipartiteBookGraph.mem_range_ascNormLapEigenvalue_half_and_three_halves hb
  obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hmem_both
  have hnot1 : (1 / 2 : ℝ) ∉ Set.Ioo a b := hi₁ ▸ hall i₁
  have hnot2 : (3 / 2 : ℝ) ∉ Set.Ioo a b := hi₂ ▸ hall i₂
  have ha_ge : 1 / 2 ≤ a := by
    by_contra! hlt
    exact hnot1 ⟨hlt, by linarith⟩
  have hb_le : b ≤ 3 / 2 := by
    by_contra! hlt
    exact hnot2 ⟨by linarith, hlt⟩
  exact ⟨le_antisymm ha_le ha_ge, le_antisymm hb_le hb_ge⟩

/-- The open interval `(1 / 2, 3 / 2)` is a maximal normalized Laplacian gap interval for the class
of connected finite simple graphs. -/
theorem isNormLapGapInterval_connected_half_three_halves_main :
    IsNormLapGapInterval (fun G ↦ G.Connected) (1 / 2) (3 / 2) ∧
      ∀ a b : ℝ, a ≤ 1 / 2 → 3 / 2 ≤ b → (a < 1 / 2 ∨ 3 / 2 < b) →
        ¬ IsNormLapGapInterval (fun G ↦ G.Connected) a b := by
  refine ⟨isNormLapGapInterval_connected_half_three_halves, fun a b ha hb hlt hgap ↦ ?_⟩
  have hsub : Set.Ioo (1 / 2 : ℝ) (3 / 2) ⊆ Set.Ioo a b :=
    fun _ hx ↦ ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
  obtain ⟨rfl, rfl⟩ := eq_half_and_eq_three_halves_of_isNormLapGapInterval_connected hsub hgap
  rcases hlt with h | h <;> exact lt_irrefl _ h

/-- For any connected finite simple graph `G` on `3 ≤ Fintype.card V` vertices and every `l : ℕ`,
there exists an eigenvalue `λ^[l]` of the neighborhood Laplacian `Δ^[l]` satisfying
`|1 - λ^[l]| ≤ 1 / 2 ^ l`; moreover, when `Even l`,
`1 - 1 / 2 ^ l ≤ maxNeighborhoodNormLapEigenvalue G l ≤ 1`, and both bounds are sharp (witnessed by
`friendshipGraph 1` and `pathGraph 3`). -/
theorem Connected.neighborhoodNormLap_sharp_bounds
    {G : SimpleGraph V} (hG : G.Connected) (hN : 3 ≤ Fintype.card V) (l : ℕ) :
    (∃ i : Fin (Fintype.card V),
      |1 - ascNeighborhoodNormLapEigenvalue G l i| ≤ 1 / (2 : ℝ) ^ l) ∧
    (Even l → 1 - 1 / (2 : ℝ) ^ l ≤ maxNeighborhoodNormLapEigenvalue G l ∧
      maxNeighborhoodNormLapEigenvalue G l ≤ 1) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hgap := Connected.normLapGapFromOne_le_half hG hN
  exact ⟨exists_ascNeighborhoodNormLapEigenvalue_abs_one_sub_le_inv_two_pow hgap l,
    fun hev ↦ ⟨one_sub_inv_two_pow_le_maxNeighborhoodNormLapEigenvalue hgap hev,
      maxNeighborhoodNormLapEigenvalue_le_one G hev⟩⟩

end MainTheorems

end Papers.arxiv_2110_08751

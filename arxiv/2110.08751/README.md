# Petals and Books: The Largest Laplacian Spectral Gap from 1

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jürgen Jost, Raffaella Mulas, and Dong Zhang, *Petals and books: The
largest Laplacian spectral gap from 1* (`arXiv:2110.08751v5` / `arXiv:2110.08751`, v2, 2023-07-05,
*Journal of Graph Theory*, DOI `10.1002/jgt.22999`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Formalization Notes

None.

All compiled definitions, propositions, lemmas, and theorems in Jürgen Jost, Raffaella Mulas, and
Dong Zhang, *Petals and books: The largest Laplacian spectral gap from 1* (`arXiv:2110.08751v5`,
2023-07-05, *Journal of Graph Theory*, DOI `10.1002/jgt.22999`,
`Gap1.tex`) are mathematically accurate as stated. Minor
typographical variable-label slips in intermediate proof prose (such as writing
$f(z_2) := f(u) := -1$ for $f(z_2) = f(v) = -1$ and $(z_2, v)$ for $(z_1, u)$ on line 752 in the
proof of Proposition 27 (``), and writing $i = 1, \dots, k$ for $i = 1, \dots, r$ on
line 822 in the proof of Theorem 22 (``)) do not affect any statement or the validity
of the proof strategy.

## Source & Attribution

- **Title**: *Petals and books: The largest Laplacian spectral gap from 1*
- **Author(s)**: Jürgen Jost, Raffaella Mulas, Dong Zhang
- **Copyright**: Copyright © 2023 Jürgen Jost, Raffaella Mulas, Dong Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08751 (`arXiv:2110.08751v5`, `arXiv:2110.08751`, v2); DOI: https://doi.org/10.1002/jgt.22999; Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations in this formalization are isolated inside `namespace Papers.arxiv_2110_08751`
and stated on canonical `SimpleGraph` and normalized-Laplacian spectral carriers
(`ascNormLapEigenvalue`, `normLapMatrix`, `rwNormLap`, `friendshipGraph`, `cycleGraph`,
`pathGraph`).

Every definition, remark, proposition, lemma, and theorem in `Gap1.tex` (`arXiv:2110.08751v5`) is
proved under standard Lean axioms:

1. **Extremal bound and classification (Theorem 1, ``)**: for every finite
   connected simple graph `G` on `N ≥ 3` vertices, the normalized Laplacian spectral gap from `1`,
   `ε(G) = min_i |1 - λ_i(G)|`, satisfies `ε(G) ≤ 1 / 2`, with equality `ε(G) = 1 / 2` if and only
   if `G` is isomorphic to an `m`-petal graph `friendshipGraph m` (`N = 2m + 1` odd) or an `m`-book
   graph `bipartiteBookGraph m` (`N = 2m + 2` even). Consequently, petal and book graphs are
   unconditionally determined among all finite simple graphs by their normalized Laplacian spectrum
   (line 154).
2. **Minimum-degree Alon–Boppana-type bound (Theorem 4 ``, Theorem 16
   ``)**: for every finite connected simple graph `G` on `N ≥ 3` vertices with
   minimum degree `d ≥ 2`, `ε(G) ≤ √(d - 1) / d`, and strictly `ε(G) < 1 / 2` whenever `d ≥ 3`.
3. **Maximal gap interval and neighborhood Laplacians (Remark 2, Theorem 5 ``)**:
   `(1 / 2, 3 / 2)` is a maximal gap interval for the normalized Laplacian across connected graphs,
   and for every order `ℓ : ℕ`, the `ℓ`-th neighborhood normalized Laplacian
   `Δ^[ℓ] = I - (I - Δ)^ℓ` has an eigenvalue within `1 / 2^ℓ` of `1`; when `ℓ` is even, its
   largest eigenvalue lies in `[1 - 1 / 2^ℓ, 1]`, with both endpoints sharp.

## Module & Source Correspondence

All modules are re-exported by `Papers/arxiv_2110_08751.lean`:

| Paper Section / Environment | Lean Module | Key Declarations in `Papers.arxiv_2110_08751` |
|:--- |:--- |:--- |
| Sec. 2 (``), Def. 1, Def. 2 | `PetalBookGraphs.lean` | `bipartiteBookGraph`, `IsPetalGraph`, `IsBipartiteBookGraph`, `isPetalGraph_iff_exists_verts`, `isBipartiteBookGraph_iff_exists_verts`, `friendshipGraphOneIsoCycleGraphThree`, `bipartiteBookGraphOneIsoPathGraphFour`, `bipartiteBookGraphTwoIsoCycleGraphSix` |
| Sec. 2, Def. 1 & Remark 1 (spectra) | `PetalBookSpectra.lean` | `ascNormLapEigenvalue_friendshipGraph`, `inf_abs_one_sub_ascNormLapEigenvalue_friendshipGraph`, `ascNormLapEigenvalue_bipartiteBookGraph`, `inf_abs_one_sub_ascNormLapEigenvalue_bipartiteBookGraph`, `exists_lt_abs_cos_lt_half_of_cycle` |
| Sec. 2, Prop. 2 (``), Lemma 3 (``) | `SpectralGap.lean` | `normLapGapFromOne`, `normLapGapFromOne_eq_of_charpoly_eq`, `maxNormLapDistFromOne`, `Connected.maxNormLapDistFromOne_bounds_and_eq_iff`, `Connected.isLeast_normLapGapRayleigh`, `two_mul_sq_mul_card_inter_lt_sum_symmDiff_of_lt_normLapGapFromOne` |
| Sec. 2, Remark 2, Theorem 5 (``) | `NeighborhoodLaplacian.lean` | `IsNormLapGapInterval`, `isNormLapGapInterval_connected_half_three_halves`, `neighborhoodRwNormLap`, `ascNeighborhoodNormLapEigenvalue`, `maxNeighborhoodNormLapEigenvalue`, `exists_ascNeighborhoodNormLapEigenvalue_abs_one_sub_le_inv_two_pow`, `one_sub_inv_two_pow_le_maxNeighborhoodNormLapEigenvalue`, `maxNeighborhoodNormLapEigenvalue_friendshipGraph_one`, `maxNeighborhoodNormLapEigenvalue_pathGraph_three` |
| Sec. 3.1 (``), Lemmas 7–14, Theorem 6 (``) | `UpperBound.lean` | `Connected.exists_mem_neighborFinset_degree_le_three`, `Connected.half_lt_sum_symmDiff_neighborFinset`, `Connected.not_adj_adj_of_degree_le_two`, `Connected.not_adj_adj_of_two_le_degree_le_three`, `Connected.card_neighborFinsetDegTwoThree_le_one`, `Connected.degree_le_two_of_adj_degree_eq_one`, `Connected.normLapGapFromOne_le_half` |
| Sec. 3.2 & Sec. 3.2.1 (``), Lemmas 15, 17–21, Theorem 16 (``) | `MinDegreeThree.lean` | `Connected.half_le_sum_symmDiff_of_normLapGapFromOne_ge_half`, `Connected.two_mul_minDegree_sub_one_le_card_filter_symmDiff`, `Connected.exists_inter_nonempty_degree_eq_minDegree`, `Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div_of_three_le`, `Connected.normLapGapFromOne_lt_half_of_three_le_minDegree` |
| Sec. 3.2.2 (``), Props. 23, 24, 27, Lemmas 25, 26, 28 | `MinDegreeTwoPrelims.lean` | `normLapGapFromOne_cycleGraph_eq_half_iff`, `Connected.isPetalGraph_or_isBipartiteBookGraph_of_path_deg_two`, `Connected.exists_adj_degree_eq_two_of_degree_eq_two`, `Connected.exists_adj_degree_eq_two`, `Connected.isBipartiteBookGraph_of_path_deg_two_two_three`, `Connected.degree_ne_three_of_not_iso_book`, `Connected.degree_ne_three_of_not_isBipartiteBookGraph` |
| Sec. 3.2.2 (``), Theorem 22 (``) | `MinDegreeTwoDecomp.lean`, `MinDegreeTwo.lean` | `MinDegreeTwoPivot`, `nonempty_minDegreeTwoPivot_friendshipGraph`, `exists_minDegreeTwoPivot`, `Connected.isPetalGraph_or_isBipartiteBookGraph_of_minDegree_eq_two`, `Connected.normLapGapFromOne_le_and_eq_half_iff_of_minDegree_eq_two` |
| Sec. 3.2.3 (``), Theorem 29 | `MinDegreeOneCore.lean` | `Connected.normLapGapFromOne_lt_half_of_minDegree_eq_one` |
| Sec. 2 & Sec. 3.2.3 assembly (Theorem 1 ``, Remark 2, Theorem 4 ``, Theorem 5 ``) | `MainResults.lean` | `Connected.normLapGapFromOne_le_and_eq_half_iff`, `Connected.normLapGapFromOne_eq_half_iff_of_odd_or_even`, `nonempty_iso_of_charpoly_normLapMatrix_eq_of_petal_or_book`, `Connected.nonempty_iso_of_range_ascNormLapEigenvalue_eq_of_petal_or_book`, `Connected.normLapGapFromOne_le_sqrt_minDegree_sub_one_div`, `eq_half_and_eq_three_halves_of_isNormLapGapInterval_connected`, `isNormLapGapInterval_connected_half_three_halves_main`, `Connected.neighborhoodNormLap_sharp_bounds` |

# A Schwartz-Zippel Type Estimate for Homogenous Finite Field Polynomials (`arXiv:2112.05618v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ghurumuruhan Ganesan, *"A Schwartz-Zippel Type Estimate for Homogenous Finite Field Polynomials"* (`arXiv:2112.05618v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Schwartz-Zippel Type Estimate for Homogenous Finite Field Polynomials*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2021 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.05618 (`arXiv:2112.05618v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every definition, intermediate equation, theorem, proposition, and application in `arXiv:2112.05618v1` is formalized inside `namespace Papers.arxiv_2112_05618` on canonical `Mathlib` and `PaperLib` carriers:

- **Multivariate polynomials**: `MvPolynomial σ F`, `MvPolynomial.IsHomogeneous`, `MvPolynomial.degreeOf`, and `MvPolynomial.eval` (`Mathlib`). Following Equation (1.1) of the paper, `IsMultilinearHomogeneous k Q` characterizes nonzero homogeneous degree-`k` polynomials with individual degree at most `1` in each variable, proved equivalent to the subset-sum expansion $\sum_{\#I = k} \delta_I \prod_{i \in I} x_i$ (`isMultilinearHomogeneous_iff_exists_subsetPoly`).
- **Discrete probability**: `PMF`, `PMF.ofFintype`, `PMF.filter`, `PMF.toOuterMeasure` (`Mathlib`), and `PMF.uniformFintype` (`PaperLib.InformationTheory.Entropy.Shannon`).
- **Bipartite matchings and Edmonds matrices**: `SimpleGraph`, `SimpleGraph.IsBipartiteWith`, `SimpleGraph.Subgraph.IsPerfectMatching`, `SimpleGraph.IsMatchingFree` (`Mathlib`), and `SimpleGraph.edmondsMatrix` (`PaperLib.Combinatorics.SimpleGraph.EdmondsMatrix`).

All declarations depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero external conjecture hypotheses.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2112_05618.lean` | Top-level umbrella importing all modules of the formalization. |
| `Papers/arxiv_2112_05618/Defs.lean` | Equation (1.1) multilinear homogeneous polynomials (`IsMultilinearHomogeneous`, `subsetMonomial`, `subsetPoly`, `isMultilinearHomogeneous_iff_exists_subsetPoly`), affine zero sets (`zeroSet`), product uniform distributions (`iidPMF`, `iidUniformPMF`, `eventProb`, `zeroProb`), and Equation (2.1) extremal zero probability (`maxZeroProb`, `exists_isMultilinearHomogeneous_zeroProb_eq_maxZeroProb`). |
| `Papers/arxiv_2112_05618/ZeroBounds.lean` | Section 2 probabilistic conditioning and recursion (`zeroProb_deg_one`, `maxZeroProb_one`, `exists_var_decomp`, `zeroProb_decomp_eq`, `condZeroProb_decomp_of_ne_zero`, `eventProb_ne_zero_and_decomp_eq_zero`, `maxZeroProb_le_rec`, `maxZeroProb_le_iter`, `maxZeroProb_le`, `zeroProb_ge`), Theorem 1 (`zeroSet_ncard_bounds`), monomial sharpness (`ncard_zeroSet_subsetMonomial`), binomial order-of-magnitude bounds (`zeroSet_ncard_order_bounds`), and recovery of the Schwartz–Zippel bound (`zeroSet_ncard_le_schwartz_zippel`). |
| `Papers/arxiv_2112_05618/PerfectMatching.lean` | Section 3.1 bipartite perfect-matching characterization via the Edmonds determinant (`exists_isPerfectMatching_iff_exists_perm`, `det_edmondsMatrix_eq_zero_iff_isMatchingFree`, `bipartiteEdgeEdmondsMatrix`), multilinear homogeneity (`isMultilinearHomogeneous_det_edmondsMatrix`, `isMultilinearHomogeneous_det_bipartiteEdgeEdmondsMatrix`), single-trial and `n`-trial randomized decision algorithms over $\mathbb{F}_q$ ($q \ge k + 1$) and binary $\mathbb{F}_2$ (`ZMod 2`) inputs (`edmondsSingleWrongProb_le_schwartz_zippel`, `edmondsTrialsWrongProb_le_schwartz_zippel`, `edmondsSingleWrongProb_zmod2_le`, `edmondsTrialsWrongProb_zmod2_le`), and a non-degenerate $C_6$ bipartite witness (`bipartiteCycle6_error_bounds_witness`). |
| `Papers/arxiv_2112_05618/CommonZeros.lean` | Section 3.2 Proposition 1 (`exists_common_zeroSet`, `exists_common_zero`, `exists_common_zero_fin`) proved via the lower-bound disjoint-union pigeonhole argument, together with concrete witnesses over `GaloisField 3 2` and `ZMod 3`. |

## Formalization Notes

- **Positive-degree convention (`1 ≤ k`)**: Theorem 1 (`zeroSet_ncard_bounds`, `zeroSet_ncard_ge`, `zeroSet_ncard_order_bounds`, `zeroProb_ge`) and Proposition 1 (`exists_common_zeroSet`, `exists_common_zero`, `exists_common_zero_fin`) explicitly include the hypothesis `hk : 1 ≤ k`, clarifying the source paper's implicit positive-degree convention (evident from the `(q - 1) ^ (k - 1)` exponent and the `k = 1` base case; degree-`0` nonzero constants have empty zero sets). The upper bounds (`zeroProb_le`, `zeroSet_ncard_le`, `zeroProb_le_schwartz_zippel`, `zeroSet_ncard_le_schwartz_zippel`) are proved for all `k : ℕ`.

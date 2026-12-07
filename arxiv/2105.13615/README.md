# A Lower Bound for Essential Covers of the Cube

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gal Yehuda and Amir Yehudayoff, *A lower bound for essential covers of the cube* (`arXiv:2105.13615v1`), proving that every essential hyperplane cover of the $n$-dimensional sign hypercube $\{\pm 1\}^n$ has size $e(n) \ge \Omega(n^{0.52})$.

## Source & Attribution

- **Title**: *A Lower Bound for Essential Covers of the Cube*
- **Author(s)**: Gal Yehuda, Amir Yehudayoff
- **Copyright**: Copyright © 2024 Gal Yehuda, Amir Yehudayoff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.13615 (`arXiv:2105.13615v1`); DOI: https://doi.org/10.1007/s00493-024-00093-4; Combinatorica
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, claim, lemma, and theorem of `main.tex` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or megatheorems. All results are stated on canonical shared carriers from `Mathlib` and `PaperLib` (`SignCube.IsEssentialCover`, `SignCube.IsSignVec`, `SignCube.vertex`, `BooleanCube.rowSupport`, `BooleanCube.colSupport`, `dotProduct`, `Function.support`, `Measure.pi`, `ProbabilityTheory.variance`, `IsAntichain`, and `Asymptotics.IsBigO`).

- **Main Theorem (`Theorem*`, Section 1 & Section 2)**: Formalized on `SignCube.IsEssentialCover` in concrete threshold form (`exists_threshold_essentialCover_size_gt`, showing that for all sufficiently large $n$, every essential cover of $\{\pm 1\}^n$ has size $k > n^{0.52} / 10$), for the minimum essential cover size $e(n)$ (`exists_threshold_minEssentialCoverSize_gt`), and in asymptotic $\Omega(n^{0.52})$ form (`essentialCoverSize_omega` and `isBigO_rpow_minEssentialCoverSize`).
- **Introductory Proof-Complexity Context (Section 1.1)**: Section 1.1 contains no theorem or corollary environments and informally surveys how $e(n) = \Omega(n^{0.52})$ and $e(n^2) = \Omega(n^{1.04})$ combine with external proof-complexity bounds of Part–Tzameret (2021) for tree-like $\mathrm{Res}(\mathrm{lin}_{\mathbb{Q}})$ and Dantchev–Galesi–Ghani–Martin (`arXiv:2102.07622`) for Stabbing Planes refutations on the $n \times n$ grid; the quadratic-dimension asymptotic bound $n^{1.04} = O(e(n^2))$ is proved directly on `minEssentialCoverSize` (`isBigO_rpow_minEssentialCoverSize_sq`) without formalizing external proof-system syntax.

## Module Structure & Source Correspondence

All declarations live in `namespace Papers.arxiv_2105_13615` and are re-exported by `Papers/arxiv_2105_13615.lean`:

| Source Item (`main.tex`) | Module | Lean Declarations |
|:--- |:--- |:--- |
| Section 1, Definition 1 (`essential-condition:*`) & $e(n)$ | `Papers/arxiv_2105_13615/Defs.lean` | `SignCube.IsEssentialCover` (reused), `exists_isEssentialCover`, `minEssentialCoverSize`, `exists_minEssentialCoverSize_cover` |
| Section 1, `Theorem*` & asymptotic bounds | `Papers/arxiv_2105_13615/MainTheorem.lean` | `exists_threshold_essentialCover_size_gt`, `exists_threshold_minEssentialCoverSize_gt`, `essentialCoverSize_omega`, `isBigO_rpow_minEssentialCoverSize`, `isBigO_rpow_minEssentialCoverSize_sq`, `exists_essentialCover_above_threshold` |
| Section 2.1, Definition 2 (`definition:many_scales`) | `Papers/arxiv_2105_13615/Defs.lean` | `scaleCount`, `HasManyScalesCube`, `HasManyScalesCubeWithSmallest` |
| Section 2.1 & Section 3, Lemma 3 (`main_dcomposition`) | `Papers/arxiv_2105_13615/Defs.lean`, `Papers/arxiv_2105_13615/MatrixDecomposition.lean` | `MatrixDecomp`, `exists_matrix_decomp` |
| Section 2.2, Phase I | `Papers/arxiv_2105_13615/Phases.lean` | `exists_phaseOne_assignment` |
| Section 2.3, Phase II & Claim 4 (`claim:n2`) | `Papers/arxiv_2105_13615/Phases.lean` | `exists_phaseTwo_assignment` |
| Section 2.3, Claim 5 (`anti-concentration:sparse-vectors`) | `Papers/arxiv_2105_13615/AntiConcentration.lean` | `uniformSignCubeMeasure_dotProduct_eq_le` |
| Section 2.3, Lemma 6 (`lemma12_previous`) | `Papers/arxiv_2105_13615/AntiConcentration.lean` | `exists_antiConcentration_hasManyScales_signCube`, `exists_antiConcentration_hasManyScalesCube` |
| Section 2.4, Phase III & Claim 7 (`clm:finalone`) | `Papers/arxiv_2105_13615/MainTheorem.lean` | `exists_phaseThree_assignment` |
| Section 2.4, Lemma 8 (`lemma:bang`, Bang's plank lemma) | `Papers/arxiv_2105_13615/PlankRounding.lean` | `exists_bang_signVec` |
| Section 2.4, Claim 9 (`clm:linalg`, linear rounding) | `Papers/arxiv_2105_13615/PlankRounding.lean` | `exists_linear_rounding` |
| Section 2.4, Theorem 10 (Bernstein's inequality) | `Papers/arxiv_2105_13615/PlankRounding.lean` | `bernstein_one_sided_le_of_bound_two`, `bernstein_two_sided_le`, `bernstein_two_sided_le_of_bound_two` |
| Section 2.4 & Section 4, Claim 11 (`anti_chain_vertex`) & Theorem 15 (`theorem:product_dist`) | `Papers/arxiv_2105_13615/ProductAntichain.lean` | `antichain_pi_measure_le`, `exists_antichain_pi_measure_le`, `dotProduct_eq_pi_measure_le`, `dotProduct_eq_pi_measure_le_of_ne_zero`, `exists_dotProduct_eq_pi_measure_le` |
| Section 3, Lemma 12 (`lemma:decomposing`) | `Papers/arxiv_2105_13615/ColumnPeeling.lean` | `exists_column_peeling_decomp_on`, `exists_column_peeling_decomp` |
| Section 3, Lemma 13 (`lemma:nati`, Linial–Radhakrishnan sparsity) | `Papers/arxiv_2105_13615/Defs.lean` | `card_rowSupport_lt_two_mul_of_isEssentialCover`, `ncard_support_lt_two_mul_of_isEssentialCover` |
| Section 3, Claim 14 (concave power-sum inequality) | `Papers/arxiv_2105_13615/ColumnPeeling.lean` | `sum_rpow_ge_of_sum_ge` |

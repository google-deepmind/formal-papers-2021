# A Four-Mean Theorem and Its Application to Pseudospectra

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Ransford and Nathan Walsh, *"A four-mean theorem and its
application to pseudospectra"* (`arXiv:2109.14472v2`, staged source
`paper_v6.tex`, dated 9 July 2022).

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *A four-mean theorem and its application to pseudospectra*
- **Author(s)**: Thomas Ransford, Nathan Walsh
- **Copyright**: Copyright © 2021 Thomas Ransford, Nathan Walsh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.14472 (`arXiv:2109.14472v2`, staged from `paper_v6.tex`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, propositions, lemmas, corollaries, and optimization problems in
`paper_v6.tex`—as well as both cited external
matrix results invoked in Section 4 (the Fortier Bourque–Ransford polynomial Frobenius identity
`[FR09]`, pp. 516–517, and the Armentia–Gracia–Velasco similarity theorem `[AGV12]`)—are
formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All paper-specific definitions, theorems, and helpers reside inside
`namespace Papers.arxiv_2109_14472`.

## Module Overview & Source Correspondence

All modules are re-exported by [`Papers/arxiv_2109_14472.lean`](Papers/arxiv_2109_14472/).

| Module | Paper section & labels | Key Lean declarations |
|:--- |:--- |:--- |
| [`ThreeMean.lean`](Papers/arxiv_2109_14472/ThreeMean.lean) | Section `` (``, ``, ``, ``) | `threeMeanConstraints`, `threeMeanProblem_soln`, `threeMeanTheorem` |
| [`FourMean.lean`](Papers/arxiv_2109_14472/FourMean.lean) | Sections `` & `` (``, ``, ``, ``, ``, ``) | `fourMeanConstraints`, `fourMeanAuxPoly_ne_zero`, `fourMeanAuxTwo_ne_zero`, `fourMeanProblem_soln`, `fourMeanTheorem`, `fourMeanCorollary` |
| [`Sharpness.lean`](Papers/arxiv_2109_14472/Sharpness.lean) | Sections `` & `` (`HasSuperIdenticalPseudospectra`, ``, ``, sharpness of ``, ``) | `HasSuperIdenticalPseudospectra`, `sharpnessMatrixA`, `sharpnessMatrixB`, `hasSuperIdenticalPseudospectra_sharpnessMatrix`, `sharpnessExample4x4`, `norm_aeval_lt_sqrt_sub_two_mul_sharp_four`, `quantitativeSimilarity_unbounded` |
| [`MatrixSimilarity.lean`](Papers/arxiv_2109_14472/MatrixSimilarity.lean) | Cited results in Sections `` & `` (`[FR09]` pp. 516–517, `[AGV12]`, ``) | `HasSuperIdenticalPseudospectra.sum_sq_singularValues_aeval`, `HasSuperIdenticalPseudospectra.isSimilar` |
| [`SuperIdentical.lean`](Papers/arxiv_2109_14472/SuperIdentical.lean) | Sections `` & `` (``, ``–``, ``, ``) | `superIdentical_singularValues_sq_means`, `norm_aeval_lt_sqrt_sub_two_mul`, `norm_aeval_lt_sqrt_sub_two_mul_thm` |

## Mathematical Highlights

- **Three-mean and four-mean optimization (`ThreeMean.lean`, `FourMean.lean`)**: Reformulates
  extremal ratios of maxima under elementary symmetric constraints on nonnegative tuples via
  compactness and Lagrange multipliers (`IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt`),
  combining Descartes' rule of signs (`Polynomial.roots_countP_pos_le_signVariations`) and mean
  value monotonicity for the auxiliary polynomials `fourMeanAuxPoly_ne_zero` and
  `fourMeanAuxTwo_ne_zero`. The equality cases reduce inductively to the three-mean characterization,
  and the positive-tuple corollary (`fourMeanCorollary`) follows by inversion.
- **Polynomial Frobenius identity (`MatrixSimilarity.lean`)**: Proves
  $\sum_{j=0}^{N-1} s_j(p(A))^2 = \sum_{j=0}^{N-1} s_j(p(B))^2$ for every complex polynomial `p`
  without contour integration by expanding $\mathrm{tr}(((I - r e^{i\theta} A)^{-1})^* (I - r e^{i\theta} A)^{-1})$
  as a real-analytic power series in $r$ (`HasFPowerSeriesOnBall`) and matching all mixed trace
  moments $\mathrm{tr}((A^*)^j A^k) = \mathrm{tr}((B^*)^j B^k)$.
- **Similarity from super-identical pseudospectra (`MatrixSimilarity.lean`)**: Passes to Jordan
  normal forms $J_1, J_2$ and analyzes the singular-value dichotomy of upper Jordan blocks at
  shifts $z = \nu - \varepsilon$ to equate the exact block multiplicities $(r_i, \mu_i)$, yielding
  `Matrix.IsSimilar A B`.
- **Sharp norm bound and unbounded similarity (`SuperIdentical.lean`, `Sharpness.lean`)**: Combines
  the elementary symmetric singular-value relations (`superIdentical_singularValues_sq_means`, proved
  via Bézout coprimality with the characteristic polynomial and continuity under $p + \varepsilon$)
  with `fourMeanTheorem` and rank preservation to deduce $\|p(A)\| < \sqrt{N - 2} \|p(B)\|$ unless
  $p(A) = p(B) = 0$. The $4 \times 4$ Fortier Bourque–Ransford family (`sharpnessMatrixA`,
  `sharpnessMatrixB`) has super-identical pseudospectra by direct Gram characteristic polynomial
  computation and yields both $\sqrt{2}$ sharpness (`norm_aeval_lt_sqrt_sub_two_mul_sharp_four`) and
  unbounded similarity condition numbers (`quantitativeSimilarity_unbounded`).

# Marchenko–Pastur Law for a Random Tensor Model (`arXiv:2111.04296`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Marchenko-Pastur law for a random tensor model*
- **Author(s)**: Pavel Yaskov
- **Copyright**: Copyright © 2023 Pavel Yaskov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.04296 (`arXiv:2111.04296v1`); DOI: https://doi.org/10.1214/23-ecp527; Electronic Communications in Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes 100% of the definitions, lemmas, and theorems of Pavel Yaskov,
*"Marchenko-Pastur law for a random tensor model"*, *Electronic Communications in Probability*
**28** (2023), Paper No. 9 (`arXiv:2111.04296v1`, DOI: `10.1214/23-ecp527`), in Lean 4 with zero
`sorry`.

All results in the paper—including the subset-quadruple counting bound (Lemma 3.1), the
`O(p K_n d^2 / n)` quadratic-form variance inequality for symmetric random tensors (Theorem 2.2),
the complex-analytic saddle-point expansion for elementary symmetric polynomials (Lemma 2.5), the
weak law of large numbers for elementary symmetric `U`-statistics (Theorem 2.4, using the
Kolmogorov–Rogozin inequality from `PaperLib.Probability.AntiConcentration.KolmogorovRogozin`
and Maclaurin's inequality from `PaperLib.Geometry.GeometricFlow.ShiftedCurvature`, both proved
under standard Lean axioms), and both sufficiency and necessity of the uniform truncated-moment
condition for the random tensor Marchenko–Pastur law (Theorem 2.3)—are proved in full.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2111_04296/Defs.lean` | `[n]_d` index type (`tensorProductIndex`), symmetric tensor vector (`symmetricTensorVector`), Definition 1.1 (`IsRandomTensorModel`), sample matrix & Marchenko–Pastur convergence predicates, Condition `(A)`, Theorem 2.1 (`theorem_2_1_part1`, `theorem_2_1_part2`), and Rademacher witness. |
| `Papers/arxiv_2111_04296/SubsetQuadrupleCounting.lean` | Combinatorial counting of subset quadruples `(i, j, k, l) \in ([n]_d)^4` covering every element at least twice (`lemma_3_1`, Lemma 3.1). |
| `Papers/arxiv_2111_04296/TensorQuadFormVariance.lean` | Explicit-generator tensor predicate (`IsRandomTensorModelWith`), maximal fourth moment `K_n` (`maxFourthMoment`), diagonal, off-diagonal, and general quadratic-form variance bounds (`theorem_2_2_diag`, `theorem_2_2_offDiag`, `theorem_2_2_general`, `theorem_2_2`, Theorem 2.2). |
| `Papers/arxiv_2111_04296/SaddlePointAsymptotics.lean` | Unique positive saddle-point root (`saddlePointRadius`), almost-sure `ρ d / n → 1` asymptotics, and contour-integral saddle-point expansion (`lemma_2_5`, Lemma 2.5). |
| `Papers/arxiv_2111_04296/ElemSymmScaling.lean` | Maclaurin inequalities (`maclaurin_esymm_le`, `maclaurin_esymm_one_ge`), nondegeneracy criterion, and Kolmogorov–Rogozin–Feige `d^2 = o(n)` scaling bounds. |
| `Papers/arxiv_2111_04296/ElemSymmSymmetrization.lean` | Truncation operators (`truncBelow`, `truncAbove`), sufficiency `(iii) → (ii)` (`ii_of_iii`), and Lévy symmetrization maximal inequality (`symm_max_le_two_sum`). |
| `Papers/arxiv_2111_04296/ElemSymmMeanEquiv.lean` | Characteristic-function symmetrization proof of `(ii) → (iii)` and full equivalence `theorem_2_4_ii_iff_iii`. |
| `Papers/arxiv_2111_04296/ElemSymmSufficiency.lean` | Deterministic saddle-point bounds (`saddleMainTerm_bounds`), slow-multiplier sequence lemma, and sufficiency `(ii) → (i)` (`i_of_ii`). |
| `Papers/arxiv_2111_04296/ElemSymmLLN.lean` | Necessity `(i) → (ii)` via Chebyshev and Feige bounds, full Theorem 2.4 (`theorem_2_4_i_iff_ii`, `theorem_2_4_i_iff_iii`, `theorem_2_4`), and two-point non-vacuity witness (`twoPointElemSymmLLN_nonvacuous`). |
| `Papers/arxiv_2111_04296/TensorMarchenkoPastur.lean` | Uniform truncated-moment condition (`HasUniformTruncatedTensorMoments`), truncation/telescoping/variance/trace verification of Condition `(A)` (`conditionA_of_hasUniformTruncatedTensorMoments`), sufficiency half of Theorem 2.3 (`theorem_2_3_sufficient`), and Rademacher witness. |
| `Papers/arxiv_2111_04296/TensorMarchenkoPasturConverse.lean` | Necessity half of Theorem 2.3 (`theorem_2_3_necessary`), combined equivalence (`theorem_2_3`), and three-point `{-√2, 0, √2}` witness (`threePoint_theorem_2_3_nonvacuous`). |

## Formalization Notes

None.

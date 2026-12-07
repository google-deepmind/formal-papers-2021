# Formalization of *A Generalized Cross Ratio* (`arXiv:2106.10570`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Michael R. Pilla's paper *A Generalized Cross Ratio*, verified entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry` placeholders.

## Formalization Notes

### 1. Theorem 1 (`main.tex`, Section 4, line 407)

- **Compiled statement**: Theorem 1 states that identifying coordinates
  $$z^i_j = \frac{u^i_j}{u^{N+1}_j} \quad (j = 1, \dots, N)$$
  with $u^{N+3} = (0, 0, \dots, 0, 1, 0)^T$ reduces the generalized cross ratio in $\mathbf{CP}^N$ to the generalized cross ratio in $\mathbf{CP}^{N-1}$.
- **Note**: In `z^i_j = u^i_j / u^{N+1}_j`, the superscript $N+1$ (point index) and subscript $j$ (coordinate index) are swapped relative to standard dehomogenization $z^i_j = u^i_j / u^i_{N+1}$ (which is what the compiled proof uses on lines 436–461 to normalize each column $u^i$ so its $(N+1)$-th entry becomes $1$). Literally dividing every point's $j$-th entry by the $j$-th entry of $u^{N+1}$ fails to preserve the cross ratio even when all denominators are nonzero.
- **Counterexample (`Papers/arxiv_2106_10570/GeneralizedCrossRatio.lean`)**: `Papers.arxiv_2106_10570.errata_thm1_literal_counterexample` constructs $N = 2$ and five projectively distinct vectors
  $$u^1 = (1, 0, 1)^T, \quad u^2 = (2, 0, 1)^T, \quad u^3 = (3, 1, 2)^T, \quad u^4 = (4, 0, 1)^T, \quad u^5 = (0, 1, 0)^T$$
  in $\mathbb{C}^3$ with every coordinate of $u^3$ nonzero and $u^1_3, u^2_3, u^3_3, u^4_3 \neq 0$, showing that the literal identification $z^i_j = u^i_j / u^3_j$ gives $\mathbb{CP}^1$ cross ratio $4/3$, whereas the $\mathbb{CP}^2$ cross ratio of $(u^1, u^2, u^3, u^4, u^5)$ is $-2/3 \neq 4/3$.
- **Formalization**: `Papers.arxiv_2106_10570.crossRatio_dim_reduction` (and `crossRatio_dim_reduction_succ`) proves the intended statement for all $N \ge 2$ using $z^i_j = u^i_j / u^i_{N+1}$.

## Source & Attribution

- **Title**: *A Generalized Cross Ratio*
- **Author(s)**: Michael R. Pilla
- **Copyright**: Copyright © 2021 Michael R. Pilla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10570 (`arXiv:2106.10570v1`); DOI: https://doi.org/10.1090/conm/799/16019; Contemporary Mathematics, Vol. 799 (2024), 41–52
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every definition, lemma, and theorem in Sections 1–6 of `main.tex` (`arXiv:2106.10570`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Theorem 1 (`main.tex`, line 407) contains a coordinate-division subscript/superscript swap in its statement ($z^i_j = u^i_j / u^{N+1}_j$ instead of $z^i_j = u^i_j / u^i_{N+1}$); see [Formalization Notes](#formalization-notes) for the counterexample refuting the literal formula and the proved repair.
- Section 6 closes with an open research question (lines 673–675) asking whether Theorem 7 admits a higher-dimensional analogue on the boundary of an ellipsoid; as an open problem rather than a claimed result, it is not stated as a theorem.

## Module Map

| File | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_10570/LinearFractional.lean` | Section 3 (LFM definition, Equation (3), associated matrices, projective action) | `LinearFractionalMap`, `assocMatrix`, `ofAssocMatrix`, `comp`, `inv`, `denom`, `eval`, `evalEuclidean`, `DefinedOn`, `affineLift`, `embedAffine`, `projEval`, `eval_comp`, `eval_inv_eval`, `injOn_of_det_ne_zero` |
| `Papers/arxiv_2106_10570/MobiusBackground.lean` | Sections 1–2 & Section 3 Example | `crossRatio1D`, `mobius_const_iff_det_eq_zero`, `existsUnique_pgl_smul_three_1D`, `eq_pgl_smul_of_crossRatio1D_eq`, `bracket2`, `crossRatioProj1D`, `examplePhi`, `examplePhi_assocMatrix_det` |
| `Papers/arxiv_2106_10570/GeneralizedCrossRatio.lean` | Section 4 (Defs 3–6, $V_4$ symmetry, Thms 1–3, Lem 1) | `projBracket`, `omitTwo`, `omitPairBracket`, `crossRatioTwo`, `crossRatioPair`, `crossRatio`, `crossRatioTuple`, `crossRatioTwo_perm_invariant_iff`, `crossRatio_dim_reduction`, `errata_thm1_literal_counterexample`, `crossRatio_smul`, `projBracket_mulVec`, `crossRatio_mulVec` |
| `Papers/arxiv_2106_10570/Transitivity.lean` | Section 5 (Def 7, Thms 4–6, non-$(N+3)$-transitivity) | `crossRatioMapTwo`, `IndepHypVec`, `IndepHypProj`, `normalizingLFM`, `existsUnique_normalizingLFM`, `existsUnique_proj_map_of_indepHypVec`, `existsUnique_proj_map_of_indepHypProj`, `existsUnique_lfm_of_indepHypVec`, `eq_smul_id_of_fixes_indepHyp`, `eq_smul_id_of_fixes_indepHypProj`, `not_transitivity_add_three`, `transitivity_nonvacuous_finTwo` |
| `Papers/arxiv_2106_10570/Geometry.lean` | Section 6 (Thms 7–8) | `extRealLine`, `IsExtGeneralizedCircle`, `crossRatio1D_mem_extRealLine_iff_isExtGeneralizedCircle`, `crossRatio1D_mem_real_iff_isExtGeneralizedCircle`, `crossRatio_finite_im_eq_zero_iff_isGeneralizedCircle`, `IsEllipsoid`, `definedOn_closedBall_iff`, `injOn_ball_imp_det_ne_zero`, `evalEuclidean_image_ball_isEllipsoid`, `examplePhi_image_ball_isEllipsoid` |
| [Formalization Notes](#formalization-notes) | Statement discrepancy note | Details on Theorem 1 (line 407) and counterexample/repair |

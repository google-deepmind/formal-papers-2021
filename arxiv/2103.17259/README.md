# Formalization of *An Orthogonal Equivalence Theorem for Third Order Tensors*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An Orthogonal Equivalence Theorem for Third Order Tensors* (`arXiv:2103.17259`, submitted 2021-03-29; compiled source `main.tex`).

## Formalization Notes

Formalization notes for `main.tex` (`arXiv:2103.17259`, submitted 2021-03-29).

### 1. Proposition 4.4 (``): Slice-Maximum Step in the Proof of Subadditivity of $\sigma_1$

- **Source location**: `main.tex`, Section 4, Proposition 4.4 (``, lines 357–396).
- **Note**: Proposition 4.4 states that for $\mathcal{A}, \mathcal{A}', \mathcal{A}'' \in \mathbb{R}^{m \times n \times p}$ with $\mathcal{A} = \mathcal{A}' + \mathcal{A}''$,
  $$\sigma_1(\mathcal{A}) \le \sigma_1(\mathcal{A}') + \sigma_1(\mathcal{A}'').$$
  In the compiled proof (lines 389–396), after establishing $\sigma_1(\Delta^{(i)}) \le \sigma_1(\Delta'^{(i)}) + \sigma_1(\Delta''^{(i)})$ for each $i = 1, \dots, p$, the proof takes the maximum over $i$ to obtain
  $$\max_{i=1,\dots,p}\{\sigma_1(\Delta^{(i)})\} \le \max_{i=1,\dots,p}\{\sigma_1(\Delta'^{(i)})\} + \max_{i=1,\dots,p}\{\sigma_1(\Delta''^{(i)})\}$$
  and immediately concludes $\sigma_1(\mathcal{A}) \le \sigma_1(\mathcal{A}') + \sigma_1(\mathcal{A}'')$. (Line 384 also writes $A^{(i)}$ in place of $A^{(l)}$ inside the sum over $l$.)
  However, as recorded in Section 5 (``, lines 430–434), $\sigma_1(\mathcal{A}) = \mathcal{S}(1,1,1) = \frac{1}{p}\sum_{l=1}^p \sigma_1(\Delta^{(l)})$ is the arithmetic average of the slice largest singular values rather than their maximum, so the inequality for slice maxima does not by itself imply $\sigma_1(\mathcal{A}) \le \sigma_1(\mathcal{A}') + \sigma_1(\mathcal{A}'')$.
- **Compiling Lean witnesses** (`Papers/arxiv_2103_17259/BestApproximation.lean`):
  - `exists_largestSingularValue_lt_sup_dftSlice_explicit` and `exists_largestSingularValue_lt_sup_dftSlice` exhibit a $1 \times 1 \times 2$ tensor $\mathcal{A}$ ($a_{111}=1, a_{112}=2$) whose DFT slices have largest singular values $3$ and $1$, giving $\sigma_1(\mathcal{A}) = 2 < 3 = \max_l \sigma_1(\Delta^{(l)})$.
  - `exists_sum_largestSingularValue_lt_sup_dftSlice_add` exhibits nonzero $1 \times 1 \times 2$ tensors $\mathcal{A}', \mathcal{A}''$ with $\sigma_1(\mathcal{A}') + \sigma_1(\mathcal{A}'') = 2 + 1 = 3 < 4 = \max_l \sigma_1(\Delta(\mathcal{A}' + \mathcal{A}'')^{(l)})$, showing that the intermediate slice-maximum bound does not yield $\sigma_1(\mathcal{A}' + \mathcal{A}'') \le \sigma_1(\mathcal{A}') + \sigma_1(\mathcal{A}'')$ without passing to the average.
- **Proved statement** (`Papers/arxiv_2103_17259/SingularValues.lean`): The proposition statement $\sigma_1(\mathcal{A}' + \mathcal{A}'') \le \sigma_1(\mathcal{A}') + \sigma_1(\mathcal{A}'')$ itself holds unconditionally (formalized as `largestSingularValue_add_le`) by averaging the slicewise inequalities $\sigma_1(\Delta^{(l)}) \le \sigma_1(\Delta'^{(l)}) + \sigma_1(\Delta''^{(l)})$ with factor $1/p$.

## Source & Attribution

- **Title**: *An Orthogonal Equivalence Theorem for Third Order Tensors*
- **Author(s)**: Liqun Qi, Chen Ling, Jinejie Liu (spelled Jinjie Liu in `main.tex`), Chen Ouyang
- **Copyright**: Copyright © 2021 Liqun Qi, Chen Ling, Jinejie Liu, Chen Ouyang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.17259 (`arXiv:2103.17259v3`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all formalizable definitions, theorems, propositions, corollaries, remarks, and concrete tensor examples from Sections 2–6 of `main.tex`, including the explicit `3 × 3 × 3` f-diagonal tensor example, the negative diagonal entry witness for the Kilmer–Martin mapping, and the T-rank non-subadditivity counterexample.
- **Namespace**: All paper-specific declarations live in `namespace Papers.arxiv_2103_17259` and are re-exported by [`Papers/arxiv_2103_17259.lean`](Papers/arxiv_2103_17259/).

## Section-to-Module Mapping

| Source section (`main.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Section 2 (Preliminaries, lines 155–200) | [`Preliminaries.lean`](Papers/arxiv_2103_17259/Preliminaries.lean) | `Tensor3`, `horizontalSlice`, `lateralSlice`, `frontalSlice`, `frobNormSq`, `frobNorm`, `bcirc`, `bcircInv`, `tensorTranspose`, `idTensor`, `IsFDiagonal`, `diagEntry`, `unfold`, `fold`, `tProd`, `IsTensorInv`, `IsOrthogonalTensor`, `tubalRank` |
| Section 3 (Kilmer–Martin Mapping & Orthogonal Equivalence, lines 201–297) & Section 5 Eqs. (5.1)–(5.2) | [`KilmerMartin.lean`](Papers/arxiv_2103_17259/KilmerMartin.lean) | `dftOmega`, `dftSlice`, `dftBlockDiag`, `ofReal_apply_eq_inv_dftSlice`, `svdDiagSlice`, `svdBlockDiag`, `kilmerMartinMap`, `kilmerMartinMap_zero_zero_zero`, `kilmerMartinU`, `kilmerMartinV`, `eq_kilmerMartin_tsvd`, `tSingularValue`, `card_tSingularValue_ne_zero_eq_tubalRank`, `IsOrthogonallyEquivalent`, `kilmerMartinMap_eq_of_isOrthogonallyEquivalent` (Thm. 3.2), `tubalRank_and_tSingularValue_set_eq_of_isOrthogonallyEquivalent` (Cor. 3.3) |
| Section 3 (Props. 3.4–3.5, lines 302–315) & Section 4 (Singular Values & T-Rank, lines 319–396) | [`SingularValues.lean`](Papers/arxiv_2103_17259/SingularValues.lean) | `singularValues`, `largestSingularValue`, `tRank`, `kilmerMartinMapTrunc`, `truncTSVD`, `tRank_and_singularValue_set_eq_of_isOrthogonallyEquivalent` (Cor. 4.2), `exists_diagEntry_kilmerMartinMap_neg`, `tRank_eq_one_of_single_nonzero` (Prop. 4.3), `largestSingularValue_add_le` (Prop. 4.4), `abs_apply_le_largestSingularValue`, `abs_apply_le_largestSingularValue_of_isFDiagonal` (Prop. 3.5), `abs_apply_le_largestSingularValue_of_isOrthogonallyEquivalent_fDiagonal` (Prop. 3.4) |
| Section 3 (lines 298–300) & Section 6 item 2 (`3 × 3 × 3` tensor) | [`Examples.lean`](Papers/arxiv_2103_17259/Examples.lean) | `exampleTensor333`, `isFDiagonal_exampleTensor333`, `exampleB`, `exampleC`, `exampleD`, `exampleE`, `exampleTensor333_eq_sum`, `dftSlice_exampleTensor333_{zero,one,two}`, `singularValues_dftSlice_exampleTensor333_{zero,one,two}`, `kilmerMartinMap_exampleTensor333_eq`, `exampleTensor333_ne_kilmerMartinMap`, `tubalRank_exampleTensor333` |
| Section 5 (Best T-Rank One Approximation, lines 419–486) & Section 6 item 2 (lines 519–526) | [`BestApproximation.lean`](Papers/arxiv_2103_17259/BestApproximation.lean) | `apply_eq_inv_dftSlice_re`, `largestSingularValue_lt_sup_slice`, `exists_largestSingularValue_lt_sup_dftSlice`, `exists_sum_largestSingularValue_lt_sup_dftSlice_add`, `largestSingularValue_eq_and_max_abs_apply_le` (Thm. 5.1), `best_tRank_one_approx` & `best_tRank_one_approx_of_tRank_eq_one` (Thm. 5.2), `tRank_exampleTensor333`, `tRank_not_subadditive`, `exists_tRank_not_subadditive_four`, `intended_domain_nonvacuous_witness` |

## Source Notes

See `## Formalization Notes` for a proof-step discrepancy recorded in Proposition 4.4 (``), together with compiling Lean witnesses and the unconditional proof of Proposition 4.4 via slicewise averaging.

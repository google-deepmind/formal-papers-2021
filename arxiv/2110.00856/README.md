# Efficiently Transforming from Values of a Function on a Sparse Grid to Basis Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert Wodraszka and Tucker Carrington Jr., *"Efficiently transforming from values of a function on a sparse grid to basis coefficients"* (`arXiv:2110.00856v1`, Proceedings of SGA 2018; source: `sga.tex`).

## Formalization Notes

Source: Robert Wodraszka and Tucker Carrington Jr., *"Efficiently transforming from values of a function on a sparse grid to basis coefficients"* (`arXiv:2110.00856v1`, Proceedings of SGA 2018; `sga.tex`).

None.

## Source & Attribution

- **Title**: *Efficiently transforming from values of a function on a sparse grid to basis coefficients*
- **Author(s)**: Robert Wodraszka, Tucker Carrington Jr.
- **Copyright**: Copyright © 2021 Robert Wodraszka, Tucker Carrington Jr. (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.00856v1 (`arXiv:2110.00856v1`, submitted 2021-10-02); Proceedings of SGA 2018
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, identities, sequential transformation algorithms, operation counts, and cost comparisons in `arXiv:2110.00856v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. All declarations live in `namespace Papers.arxiv_2110_00856`.

## Section-to-Module Mapping

| Paper Section | Equations / Sections | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Introduction) | Eqs. (1)–(5) | `Papers/arxiv_2110_00856/ZAPPLBasis.lean` | `evalMatrix1D`, `lagrangeTypeFun`, `lagrangeTypeFun_eval_node`, `span_lagrangeTypeFun_eq`, `tensorLagrangeInterp_eval_node`, `deltaOp`, `tensorOp`, `smolyakOp`, `smolyakOp_eval_node`, `smolyakOp_mem_span` |
| Section 2 (1-D ZAPPL basis functions) | Eq. (6) | `Papers/arxiv_2110_00856/ZAPPLBasis.lean` | `IsZAPPL`, `isZAPPL_iff_isLowerTriangular`, `evalMatrix1D_inv_isLowerTriangular`, `zapplCoeffMatrix`, `zapplBasis`, `zapplBasis_isZAPPL`, `zapplBasis_span_eq`, `evalMatrix1D_zapplBasis_eq` |
| Section 3.1 (Linear system & full sequential sums) | Eqs. (7)–(14) | `Papers/arxiv_2110_00856/BlockChopping.lean`, `Papers/arxiv_2110_00856/SequentialTransform.lean`, `Papers/arxiv_2110_00856/Complexity.lean` | `sparseGridSet`, `sparseCollocMatrix`, `tensorInterp_eq_iff_eq_inv_mulVec`, `kronMatrix`, `kronMatrix_mul`, `kronMatrix_inv`, `fullSeqTransform`, `fullSeqTransform_eq_kronMatrix_mulVec`, `fullSeqMultCount_eq`, `card_sparseGridSet` |
| Section 3.2 (ZAPPL sequential summation & cost) | Eqs. (15)–(25) | `Papers/arxiv_2110_00856/BlockChopping.lean`, `Papers/arxiv_2110_00856/SequentialTransform.lean`, `Papers/arxiv_2110_00856/Complexity.lean` | `choppingMatrix`, `inv_transpose_choppingMatrix_mul_mul_choppingMatrix`, `sparseCollocMatrix_inv_apply`, `aMaxZAPPL`, `iMaxZAPPL`, `zapplSeqTransform`, `zapplSeqTransform_eq_inv_mulVec`, `tensorInterp_zapplSeqTransform_eval_node`, `nestedSumMultCount_eq_choose`, `stageMultCount_eq_choose`, `totalZAPPLMultCount_rat_eq` |
| Section 3.3 (Comparison with separate-grids method) | Eqs. (26)–(28), Figs. 1–3 | `Papers/arxiv_2110_00856/Complexity.lean` | `sepGridMultCount`, `sepGridCostOrth`, `sepGridCostNonOrth`, `sepGridMultCount_zero`, `sepGridMultCount_one`, `sepGridMultCount_b_zero`, `sepGridMultCount_b_one`, `benchmark_b_four_dim_two`, `benchmark_b_four_dim_three`, `witness_zapplSeqTransform_interp` |
| Section 5 (General monotone pruning conditions) | Section 5 | `Papers/arxiv_2110_00856/BlockChopping.lean` | `monotonePrunedSet`, `kronMatrix_evalMatrix1D_eq_zero_of_isZAPPL_of_monotone` |

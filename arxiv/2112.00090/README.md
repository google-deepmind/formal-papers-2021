# Formalization of `arXiv:2112.00090v1`: A Rigidity Property of Complete Systems of Mutually Unbiased Bases

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No statement discrepancies were found in the compiled theorems, lemmas, or corollaries of `main.tex` (`arXiv:2112.00090v1`).

### Formalization Notes

- In Theorem `\ref{main}`, the phrase "arranged into $d+1$ orthogonal bases" refers to unit-norm orthonormal bases (as stated in the abstract and proof). Both `exists_completeMUB_orthonormalBasis_sq` and `exists_completeMUB_orthonormalBasis` package the resulting bases as `OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))`.
- The edge-count and Hilbert–Schmidt Gram matrix estimates (`orthogonalityEdgeCount_le`, `orthogonalityEdgeCount_eq_and_hsGramMatrix_proj`, `isRegularOfDegree_orthogonalityGraph`) include the explicit dimension guard `0 < d`, matching the denominators `1 / √d` and `1 / d` in the source paper.
- The orthogonality graph is indexed on `Fin n` (`orthogonalityGraph b`) and shown canonically isomorphic to `orthogonalityGraphOnRange b` (`Set.range b`) for all `2 ≤ d` via `injective_of_unit_of_inner_sq_eq` and `orthogonalityGraphIsoRange`.

## Source & Attribution

- **Title**: *A rigidity property of complete systems of mutually unbiased bases*
- **Author(s)**: Máté Matolcsi, Mihály Weiner
- **Copyright**: Copyright © 2021 Máté Matolcsi, Mihály Weiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.00090 (`arXiv:2112.00090v1`); DOI: https://doi.org/10.1142/S1230161221500128; arXiv quant-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, corollaries, and main theorems of `main.tex` (`arXiv:2112.00090v1`) are formalized completely in Lean 4 inside `namespace Papers.arxiv_2112_00090` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

- **Umbrella export**: [Papers/arxiv_2112_00090.lean](Papers/arxiv_2112_00090/)
- **Trace-rank inequality and MUB definitions**: [TraceInequality.lean](Papers/arxiv_2112_00090/TraceInequality.lean)
  - `AreUnbiased`, `IsMutuallyUnbiased`, `IsCompleteMUB`, `toOrthonormalBasis`
  - `orthogonalityGraph`, `orthogonalityGraphOnRange`, `orthogonalityGraphIsoRange`, `orthogonalityEdgeCount`
  - `trace_re_sq_le_rank_mul_trace_mul_self`, `trace_re_sq_eq_rank_mul_trace_mul_self_iff` (using Mathlib's `IsStarProjection`)
- **Gram matrices, edge bounds, and Hilbert–Schmidt projection**: [GramAndGraph.lean](Papers/arxiv_2112_00090/GramAndGraph.lean)
  - Uses Mathlib's canonical `Matrix.gram ℂ b`, `Matrix.vecMulVec`, `IsStarProjection`, and TauCeti's Frobenius inner product `Matrix.frobeniusInnerProductSpace`
  - `orthogonalityEdgeCount_le_of_sq`, `orthogonalityEdgeCount_le`
  - `tracelessRankOneMatrix`, `frobenius_inner_tracelessRankOneMatrix`, `hsGramMatrix`
  - `orthogonalityEdgeCount_eq_and_hsGramMatrix_proj_of_sq`, `orthogonalityEdgeCount_eq_and_hsGramMatrix_proj` (unlabelled Lemma in Section 2)
- **Adjacency spectrum, graph decomposition, and main rigidity theorem**: [Rigidity.lean](Papers/arxiv_2112_00090/Rigidity.lean)
  - `adjMatrix_orthogonalityGraph_eq`, `trace_adjMatrix_cube_eq`, `isRegularOfDegree_orthogonalityGraph`
  - `orthogonalityGraphIsoDisjointCompleteUnion` (isomorphism onto `SimpleGraph.disjointUnion` of `d + 1` copies of `SimpleGraph.completeGraph (Fin d)`)
  - `exists_completeMUB_of_ortho_or_unbiased_sq`, `exists_completeMUB_of_ortho_or_unbiased`, `exists_completeMUB_orthonormalBasis_sq`, `exists_completeMUB_orthonormalBasis`
- **Intended-domain witness (`d = 2`, `n = 6`)**: [Witness.lean](Papers/arxiv_2112_00090/Witness.lean)
  - `witnessMUBVectors`, `witnessMUB_complete`, `witnessMUB_orthonormalBasis`, `witnessMUB_graphIso`, `witnessMUB_edgeCount_and_proj`, `witness_traceRankEquality_rankOne`

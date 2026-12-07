# Hypergraph Representation via Axis-Aligned Point-Subspace Cover (`arXiv:2111.13555v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Oksana Firman and Joachim Spoerhase, *Hypergraph
Representation via Axis-Aligned Point-Subspace Cover* (`arXiv:2111.13555v4`, DMTCS 2025).

## Formalization Notes

Formalization notes for Oksana Firman and Joachim Spoerhase, *Hypergraph Representation via
Axis-Aligned Point-Subspace Cover* (`arXiv:2111.13555v4`, `dmtcs-poin-line-covering.tex`).

1. **Explicit finiteness and no-isolated-vertices preconditions in Theorems 1 and 2**: The source
   paper implicitly restricts attention to finite hypergraphs without isolated vertices (indeed,
   `pointSubspaceHypergraph d ℓ P` always has a finite vertex set and no isolated vertices, whereas
   an isolated vertex is vacuously vertex-separable). In `Characterization.lean`, `isLineRepresentable_iff`,
   `isLabeledRepresentable_iff`, and `isRepresentable_iff` surface `V(H.toHypergraph).Finite` and
   `HasNoIsolatedVertices H.toHypergraph` as explicit hypotheses, while
   `isLineRepresentable_iff_finite_noIsolated_isLineVertexSeparable` and
   `isLabeledRepresentable_iff_finite_noIsolated_isVertexSeparable` state the corresponding
   unconditional equivalences.
2. **Unary integer point-list carrier in Theorem 3**: In `MatchingNPHard.lean`,
   `pointLineMatching3DLanguage_isNPHard` is formulated over the geometric 3D integer point-list
   carrier `PointLineMatching3DInstance` (`List (ℕ × ℕ × ℕ) × ℕ`) with the injective unary
   encoding `encodePointLineMatching3D` (which is stronger than binary coordinate encoding and
   bridges to hypergraph matching via `le_matchingNum_reductionPointsReal_iff`), rather than the
   incidence-matrix carrier `HypergraphIncidenceInstance` used for polynomial-time recognition in
   `Recognition.lean`.

## Source & Attribution

- **Title**: *Hypergraph Representation via Axis-Aligned Point-Subspace Cover*
- **Author(s)**: Oksana Firman and Joachim Spoerhase
- **Source**: <https://arxiv.org/abs/2111.13555> (`arXiv:2111.13555v4`, submitted 2021-11-26,
  updated 2025-02-12; published in *Discrete Mathematics & Theoretical Computer Science*, vol. 27:2,
  Combinatorics, February 13, 2025, `dmtcs:11676`; DOI: `10.46298/dmtcs.11676`)
- **Copyright**: Copyright © 2021 Oksana Firman and Joachim Spoerhase (retained under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications**: This Lean 4 formalization ([`Papers/arxiv_2111_13555.lean`](Papers/arxiv_2111_13555/),
  the submodules under `Papers/arxiv_2111_13555/`, and `README.md`) is an
  AI-generated adapted work translating the mathematical definitions, theorems, and proofs from the
  source paper into Lean 4. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all compiled mathematical definitions, theorems, lemmas,
  remarks, counterexamples, complexity results, and outlook constructions in `arXiv:2111.13555v4`
  (`dmtcs-poin-line-covering.tex`: Abstract, Sections 1–4, Sections 4.1–4.2).
- **Formalization notes**: See `## Formalization Notes`.

## Module Map

| Source section | Lean module | Main formalized results |
|:--- |:--- |:--- |
| Sec. 1–3 | [`Defs.lean`](Papers/arxiv_2111_13555/Defs.lean) | `PartiteHypergraph`, `PartiteIso`, `axisAlignedSubspace`, `pointSubspaceHypergraph`, `pointLineHypergraph`, `IsLabeledRepresentable`, `IsRepresentable`, `IsLineRepresentable`, `IsVertexPath`, `IsEdgePath`, `coordCut`, `IsVertexSeparable`, `IsEdgeSeparable`, `IsLineVertexSeparable`, `IsLineEdgeSeparable`, `auxGraph`, `lineAuxGraph` |
| Abstract, Sec. 1–3 | [`Characterization.lean`](Papers/arxiv_2111_13555/Characterization.lean) | `PartiteHypergraph.IsLineEdgeSeparable.isLinear`, `IsLineVertexSeparable.isLineEdgeSeparable`, `IsVertexSeparable.isEdgeSeparable`, `fig2Hypergraph`, `exists_isLineEdgeSeparable_and_not_isLineVertexSeparable`, `isLineRepresentable_iff`, `isLabeledRepresentable_iff`, `isRepresentable_iff`, `isRepresentable_sub_one`, `isLineRepresentable_two`, `exists_not_isRepresentable_of_lt_sub_one`, `exists_not_isLineRepresentable_of_three_le` |
| Sec. 4.1 | [`MatchingReduction.lean`](Papers/arxiv_2111_13555/MatchingReduction.lean) | `ShareAxisLine`, `IsAxisPointMatching`, `vertexPath`, `setA`, `setB`, `inter_vertexPath_eq_setA_of_card`, `edgeInner`, `card_inter_edgeInner_le`, `card_inter_edgeInner_le_one_of_endpoints_mem`, `reductionPoints`, `reductionPointsReal`, `exists_isAxisPointMatching_reductionPointsReal_sq_iff` |
| Sec. 4.1 | [`MatchingNPHard.lean`](Papers/arxiv_2111_13555/MatchingNPHard.lean) | `isAxisPointMatching_iff_isMatching`, `le_matchingNum_reductionPointsReal_iff`, `PointLineMatching3DInstance`, `pointLineMatching3DLanguage`, `polyTimeManyOneReducible_independentSet_pointLineMatching3D`, `pointLineMatching3DLanguage_isNPHard`, `yesWitnessPointLineMatching3D_mem`, `noWitnessPointLineMatching3D_not_mem` |
| Sec. 4.2 | [`PlaneDirections.lean`](Papers/arxiv_2111_13555/PlaneDirections.lean) | `dirOfVec`, `planeDirEdge`, `planeDirHypergraph`, `planeDirPart`, `unitCubeMatrixMeasure`, `unitCubeMatrixMeasure_ae_plane_representation`, `k4GoodPoints`, `k4GoodDirs`, `k4BadDirs`, `k4Good_every_pair_collinear`, `not_exists_partite_iso_k4BadDirs` |
| Sec. 4.2 | [`PlaneBridge.lean`](Papers/arxiv_2111_13555/PlaneBridge.lean) | `planeDirPartiteHypergraph`, `IsPlaneDirRepresentable`, `exists_ae_planeDirPartiteIso_of_isLineRepresentable`, `isPlaneDirRepresentable_of_isLineRepresentable`, `fig6PartiteHypergraph`, `exists_isPlaneDirRepresentable_and_not_isLineRepresentable_three`, `isPlaneDirRepresentable_k4Good`, `not_isPlaneDirRepresentable_k4BadDirs`, `not_exists_partiteIso_relabel_k4BadDirs` |
| Abstract, Sec. 1–3 | [`Recognition.lean`](Papers/arxiv_2111_13555/Recognition.lean) | `pointSubspaceHypergraph.translateIso`, `infinite_representations_of_nonempty_edges`, `candSubspace`, `isLabeledRepresentable_iff_candSubspace_injective`, `candPartiteIso`, `HypergraphIncidenceInstance`, `IsValidPartiteInstance`, `toPartiteHypergraph`, `labeledRepLanguage`, `repLanguage`, `inP_labeledRepLanguage`, `inP_repLanguage`, `singleEdgeInstance31CandPartiteIso`, `exists_labeledRepLanguage_witness`, `exists_repLanguage_witness` |
| Umbrella | [`../arxiv_2111_13555.lean`](Papers/arxiv_2111_13555/) | Re-exports all seven modules |

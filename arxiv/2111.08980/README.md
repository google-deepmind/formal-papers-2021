# Span of a Graph: Keeping the Safety Distance (`arXiv:2111.08980v5`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, observations, propositions, theorems,
zero-span characterizations, polynomial-time algorithms, and graph-family bounds from Iztok Banič
and Andrej Taranenko, *Span of a Graph: Keeping the Safety Distance* (`arXiv:2111.08980v5`;
Discrete Mathematics & Theoretical Computer Science, vol. 25:1, 2023).

All proofs are checked under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external axiom dependencies.

## Source & Attribution

- **Title**: *Span of a Graph: Keeping the Safety Distance*
- **Author(s)**: Iztok Banič, Andrej Taranenko
- **Copyright**: Copyright © 2021 Iztok Banič, Andrej Taranenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08980 (`arXiv:2111.08980v5`); DOI: https://doi.org/10.46298/dmtcs.9859; Discrete Mathematics & Theoretical Computer Science, vol. 25:1, Graph Theory (March 1, 2023) dmtcs:9859
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every definition, construction, lemma, observation, proposition, theorem,
  and polynomial-time algorithm in Sections 2–6 of `dmtcs-final.tex`.
  The five open problems posed in the paper (characterizing all graphs where the edge and vertex
  variants coincide in each model, characterizing graphs with strong vertex span `n`, and bounding
  the difference between strong vertex and edge spans) are open questions rather than claimed
  theorems; all proved assertions around them, including nonemptiness of the `n`-friendly family
  for every `n ≥ 1` and infinite families with equal vertex and edge spans, are proved in full.

## Module Map

All paper declarations live in `namespace Papers.arxiv_2111_08980` and build on canonical
shared graph-metric and vertex-span carriers (`SimpleGraph.strongVertexSpan`,
`SimpleGraph.directVertexSpan`, `SimpleGraph.cartesianVertexSpan`, `SimpleGraph.Subgraph.projDistMin`,
`SimpleGraph.pairDistMin`, `SimpleGraph.offDiagBoxSubgraph`, and `SimpleGraph.bridgeReachSet`).

- [`Defs.lean`](Papers/arxiv_2111_08980/Defs.lean): Graph difference `subgraphDiff`, component characterization
  `IsComponentSubgraph`, weak and edge-surjective homomorphisms (`IsWeakHom`, `IsEdgeSurjective`),
  image subgraph `weakHomImage`, distance preservation (Lemma 2.1), product projections
  (Observation 2.2), homomorphism distance `homDistMin` / `ehomDistMin` (Definition 2.3),
  diameter and radius bounds (Observation 2.4, Lemma 2.5), product-subgraph minimum distance
  `SimpleGraph.Subgraph.projDistMin` (Definition 2.6), aligned and opposite weak homomorphisms
  (Definitions 3.6 and 3.11), edge-spanning subgraphs `Subgraph.EdgeSpansBothFactors`, and the
  six path-defined spans (Definitions 3.1, 3.7, and 3.12).
- [`SpanEquiv.lean`](Papers/arxiv_2111_08980/SpanEquiv.lean): Path-to-connected-graph equivalences (Proposition 3.3,
  Observation 3.9, Observation 3.14), product-subgraph characterizations matching the canonical
  shared vertex-span invariants and `traversalEdgeSpan` (Theorems 3.4, 3.5, 3.10, and 3.15),
  monotonicity, isomorphism invariance, attaining subgraphs, radius/vertex bounds
  (Observations 3.2, 3.8, and 3.13), and tree equalities between edge and vertex spans.
- [`ZeroSpanStrong.lean`](Papers/arxiv_2111_08980/ZeroSpanStrong.lean): Strong 0-span characterization (Theorem 4.1) via
  the explicit 2-vertex witness `strongEdgePairSubgraph` and Figure 2 subgraph
  `strongBridgeSubgraph`, together with radius-1 equality (Theorem 4.2).
- [`ZeroSpanDirect.lean`](Papers/arxiv_2111_08980/ZeroSpanDirect.lean): Direct 0-span characterization (Theorem 4.4) and
  radius-1 equality (Theorem 4.5).
- [`ZeroSpanCartesian.lean`](Papers/arxiv_2111_08980/ZeroSpanCartesian.lean): Cartesian 0-span characterization
  (Theorem 4.7), radius-1/path equality (Theorem 4.8), and path-graph edge-span corollaries
  (`strongEdgeSpan_pathGraph`, `directEdgeSpan_pathGraph`, `cartesianEdgeSpan_pathGraph`,
  `pathGraph_radius_gt_one_span_eq_witness`).
- [`AlgorithmCore.lean`](Papers/arxiv_2111_08980/AlgorithmCore.lean): Computable decision procedure
  `existsSafeWalkAtGivenDistance` (Algorithm 5.1, Theorem 5.1) and span computation
  `computeSpan` (Algorithm 5.2, Theorem 5.2) via BFS shortest paths and component
  decomposition of `G_I`, with exact equivalence proofs (`existsSafeWalkAtGivenDistance_eq_true_iff`,
  `existsSafeWalkAtGivenDistance_eq_true_iff_exists_walk`, `computeSpan_eq_targetSpan`) and
  executable `decide`-verified witnesses on `pathGraph 4` and `K_3`.
- [`Algorithm.lean`](Papers/arxiv_2111_08980/Algorithm.lean): Mechanical `TimeM ℕ`
  (`Cslib.Algorithms.Lean.TimeM`) operation-count instrumentation of Algorithms 5.1 and 5.2
  (`existsSafeWalkAtGivenDistanceM`, `computeSpanM`), proving exact return equivalence
  (`existsSafeWalkAtGivenDistanceM_ret`, `computeSpanM_ret`), unit-cost instrumented bounds
  (`algCheckWalkDSteps_le` `≤ 11 * n⁴`, `algSpanSteps_le` `≤ 16 * n⁵`) directly on `.time`
  of the executed `Finset` procedures, and a `decide`-verified `TimeM ℕ` witness
  (`timeM_complete3_witness`).
- [`AlgorithmPolyTime.lean`](Papers/arxiv_2111_08980/AlgorithmPolyTime.lean): Machine-verified
  `Turing.MultiTapeTM.ComputableInPolyTime` polynomial-time certificates for Theorems 5.1–5.2
  (`existsSafeWalkAtGivenDistance_polyTime`, `existsSafeWalkAtGivenDistance_unary_polyTime`,
  `computeRadius_polyTime`, `computeSpan_polyTime`, `computeSpan_binary_polyTime`) over
  adjacency-matrix graph encodings `encFinGraph`.
- [`FriendlyGraphs.lean`](Papers/arxiv_2111_08980/FriendlyGraphs.lean): `n`-friendly graphs `IsNFriendly` (Definition 6.2),
  nonemptiness `exists_isNFriendly`, even and harmonic-even graphs (`IsEvenGraph`,
  `IsHarmonicEvenGraph`), the three example families (`IsHarmonicEvenGraph.isNFriendly_diam`,
  `cycleGraph_isNFriendly`, `hypercubeGraph_isNFriendly`), span bounds (`IsNFriendly.span_bounds`,
  Observation 6.3), and joint non-vacuity witnesses on `cycleGraph 6` and `hypercubeGraph 3`.

## Source Correspondence

| Source Reference (`dmtcs-final.tex`) | Formalization |
|:--- |:--- |
| Section 2: `H - G`, components, `IsWeakHom`, `IsEdgeSurjective`, `weakHomImage`, Lemma 2.1 | `subgraphDiff`, `isComponentSubgraph_iff_exists_connectedComponent`, `IsWeakHom.edist_weakHomImage_le`, `IsWeakHom.connected_weakHomImage` (`Defs.lean`) |
| Section 2: Observation 2.2 (product projections) | `{fst,snd}_{boxProd,tensorProd,strongProd}_isWeakHom` (`Defs.lean`) |
| Section 2: Definition 2.3, Observation 2.4, Lemma 2.5, Definition 2.6 | `homDistMin`, `ehomDistMin`, `ehomDistMin_le_ediam`, `homDistMin_le_diam`, `homDistMin_le_toNat_radius`, `SimpleGraph.Subgraph.projDistMin` (`Defs.lean`) |
| Section 3: Definition 3.1, Observation 3.2, Proposition 3.3, Theorems 3.4–3.5 | `strongEdgeSpan`, `strongVertexSpanPath`, `strongEdgeSpan_le_strongVertexSpan`, `strongVertexSpanPath_eq_sSup_connected`, `strongEdgeSpan_eq_sSup_connected`, `strongVertexSpanPath_eq_strongVertexSpan`, `strongEdgeSpan_eq_sSup_subgraph` (`Defs.lean`, `SpanEquiv.lean`) |
| Section 3: Definitions 3.6–3.7, Observations 3.8–3.9, Theorem 3.10 | `IsAlignedWeakHom`, `directEdgeSpan`, `directVertexSpanPath`, `directEdgeSpan_le_directVertexSpan`, `directVertexSpanPath_eq_sSup_connected`, `directEdgeSpan_eq_sSup_connected`, `directVertexSpanPath_eq_directVertexSpan`, `directEdgeSpan_eq_sSup_subgraph` (`Defs.lean`, `SpanEquiv.lean`) |
| Section 3: Definitions 3.11–3.12, Observations 3.13–3.14, Theorem 3.15 | `IsOppositeWeakHom`, `cartesianEdgeSpan`, `cartesianVertexSpanPath`, `cartesianEdgeSpan_le_cartesianVertexSpan`, `cartesianVertexSpanPath_eq_sSup_connected`, `cartesianEdgeSpan_eq_sSup_connected`, `cartesianVertexSpanPath_eq_cartesianVertexSpan`, `cartesianEdgeSpan_eq_sSup_subgraph` (`Defs.lean`, `SpanEquiv.lean`) |
| Section 4: Theorem 4.1, Figure 2, Theorem 4.2 | `strongEdgePairSubgraph_spec`, `strongBridgeSubgraph_spec`, `strong_span_eq_zero_tfae`, `strongEdgeSpan_eq_strongVertexSpan_of_subsingleton_or_radius_eq_one` (`ZeroSpanStrong.lean`) |
| Section 4: Theorems 4.4–4.5 | `one_le_directEdgeSpan_of_nontrivial`, `direct_span_eq_zero_tfae`, `directEdgeSpan_eq_directVertexSpan_of_subsingleton_or_radius_eq_one` (`ZeroSpanDirect.lean`) |
| Section 4: Theorems 4.7–4.8, path & tree equalities | `cartesian_span_eq_zero_tfae`, `cartesianEdgeSpan_eq_cartesianVertexSpan_of_pathGraph_or_radius_eq_one`, `strongEdgeSpan_pathGraph`, `directEdgeSpan_pathGraph`, `cartesianEdgeSpan_pathGraph`, `{strong,direct,cartesian}EdgeSpan_eq_*_of_isTree` (`SpanEquiv.lean`, `ZeroSpanCartesian.lean`) |
| Section 5: Algorithm 5.1, Theorem 5.1, Algorithm 5.2, Theorem 5.2 | `existsSafeWalkAtGivenDistance_eq_true_iff`, `existsSafeWalkAtGivenDistance_eq_true_iff_exists_walk`, `algCheckWalkDSteps_le`, `existsSafeWalkAtGivenDistance_polyTime`, `computeSpan_eq_targetSpan`, `algSpanSteps_le`, `computeSpan_polyTime` (`AlgorithmCore.lean`, `Algorithm.lean`, `AlgorithmPolyTime.lean`) |
| Section 6: Definition 6.2, even/harmonic-even graphs, examples, Observation 6.3 | `IsNFriendly`, `exists_isNFriendly`, `IsEvenGraph`, `IsHarmonicEvenGraph`, `IsHarmonicEvenGraph.isNFriendly_diam`, `cycleGraph_isNFriendly`, `hypercubeGraph_isNFriendly`, `IsNFriendly.span_bounds`, `cycleGraph_six_witness`, `hypercubeGraph_three_witness` (`FriendlyGraphs.lean`) |

## Formalization Notes

- **Boundary guard on harmonic-even graphs (`FriendlyGraphs.lean`)**: Definition 6.2 requires
  `n ≥ 1` for `n`-friendly graphs. Because the one-vertex graph `K₁` is vacuously harmonic-even
  with `diam(K₁) = 0 < 1`, `IsHarmonicEvenGraph.isNFriendly_diam` includes the routine
  `[Nontrivial V]` hypothesis so that `diam(G) ≥ 1`.
- **Complexity model for Theorems 5.1–5.2 (`AlgorithmCore.lean`, `Algorithm.lean`, `AlgorithmPolyTime.lean`)**:
  Both `existsSafeWalkAtGivenDistance` and `computeSpan` are implemented as fully computable
  `Bool`/`ℕ` procedures with exact correctness proofs across all six `(MoveRule, SpanGoal)`
  combinations (`AlgorithmCore.lean`). Complexity is proved in two machine-checked layers:
  (1) `Algorithm.lean` instruments every BFS step, distance update, induced-subgraph check,
  component flood-fill, vertex/edge spanning scan, and downward radius search in
  `Cslib.Algorithms.Lean.TimeM`, proving `algCheckWalkDSteps_le` (`≤ 11 * n^4`) and
  `algSpanSteps_le` (`≤ 16 * n^5`) directly on `.time` of the executed `Finset` procedures;
  (2) `AlgorithmPolyTime.lean` certifies uniform multi-tape Turing-machine polynomial time
  (`Turing.MultiTapeTM.ComputableInPolyTime`) via `existsSafeWalkAtGivenDistance_polyTime` and
  `computeSpan_polyTime` over `FinGraph := Σ n : ℕ, SimpleGraph (Fin n)` encoded by
  `encFinGraph` (unary vertex count `n` paired with its `n × n` adjacency bit list, linearly
  related to the `n²` adjacency-matrix representation).
- **Minor notation alignments**: In Theorem 3.15, the formalization uses the graph `H` throughout
  (matching the rest of the theorem statement rather than the typographical `G` in the second
  display), and in Theorem 4.8 the radius-1 case directly establishes equality of the Cartesian
  edge and vertex spans.

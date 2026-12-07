# Metric Dimension on Sparse Graphs and Its Applications to Zero Forcing Sets (`arXiv:2111.07845v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All entries below apply to the compiled source `main.tex` (`arXiv:2111.07845v2`).

### 1. One-Vertex Path `P_1` in `L(G) ≤ dim(G)` (``, ``, ``)

- **Source text (`arXiv:2111.07845v2`)**: `main.tex` lines 278 and 369 define `L(G) = 1` whenever `G` is a path `P_n` for some `n ≥ 1`, and Lemma `` (`main.tex` lines 281–283), Lemma `` (`main.tex` lines 285–287), and Theorem `` (`main.tex` lines 138–140, 373) state `dim(G) ≥ L(G)` and `dim(T) = L(T)` for all connected graphs `G` and trees `T`.
- **Note**: On the 1-vertex path `P_1` (`pathGraph 1`), every pair of distinct vertices is vacuously resolved by `∅`, so `dim(P_1) = 0 < 1 = L(P_1)` (while `Z(P_1) = 1 = L(P_1)` holds).
- **Lean witness and resolution**: Proved in `Papers/arxiv_2111_07845/LowerBoundEdge.lean` (`pathGraph_one_counterexample_lowerbound`). The lower bound `lowerBoundL_le_metricDim`, tree identity `isTree_metricDim_eq_lowerBoundL`, and two-sided statement `lowerBoundL_le_metricDim_and_le_add_six_mul_cyclomaticNumber` carry `[Nontrivial V]`. Note that `lowerBoundL_le_zeroForcingNumber`, the upper bound `metricDim_le_lowerBoundL_add_six_mul_cyclomaticNumber`, Corollary `` (`metricDim_le_spanningTree_add_six_mul_cyclomaticNumber`), and Theorem `` (`metricDim_le_zeroForcingNumber_add_six_mul_cyclomaticNumber`) hold without `[Nontrivial V]`.

### 2. Path Graphs in the Equality Characterization ``

- **Source text (`arXiv:2111.07845v2`)**: Lemma `` (`main.tex` lines 295–297, citing Eroh et al. 2017) states that for every tree `T`, `dim(T) ≤ Z(T)`, with equality if and only if `T` has no interior degree-2 vertices and each major vertex has terminal degree at least `2`.
- **Note**: Under the paper's compiled definition (`main.tex` lines 267–270), an interior degree-2 vertex is any degree-2 vertex not lying on a path between a terminal vertex and its major vertex. A path `P_n` with `n ≥ 3` has no major vertices, so its internal degree-2 vertices are interior degree-2 vertices even though `dim(P_n) = Z(P_n) = 1`; meanwhile `P_1` satisfies `dim(P_1) = 0 < 1 = Z(P_1)` yet vacuously has no interior degree-2 vertices or major vertices.
- **Lean witness and resolution**: Proved on `P_3` in `Papers/arxiv_2111_07845/TreeZeroForcing.lean` (`pathGraph_three_counterexample_treecomp`). Both the non-path characterization `isTree_metricDim_eq_zeroForcingNumber_iff_of_not_isPathGraph` and the full characterization on nontrivial finite trees `isTree_metricDim_eq_zeroForcingNumber_iff` (disjoining `IsPathGraph T`) are formalized.

### 3. Formalization Notes on Sections 3.2 and 3.3

- **Distinctness in `` (`main.tex` line 518)**: Lemma `` asks for `u, v ∈ V(G)` with equal distance vectors to `S` to belong to the same connected component of `G \ M`. When `u = v ∈ M`, neither vertex lies in `G \ M`, so `exists_same_comp_of_forall_mem_resolvingSetS_dist_eq` (`Papers/arxiv_2111_07845/ResolvingSameAndTypeA.lean`) states `u ≠ v` explicitly, matching the proof's intended distinct-pair case.
- **Type C endpoint-path components with `|∂H| = 2` in `` (`main.tex` line 699)**: The proof of `` decomposes Type C path components attached at an extremity by single boundary vertices `m ∈ M`. A Type C component attached at a path endpoint can also have border `compBorderM H` of cardinality `2` (two parallel edges from `M` to the same attachment vertex `x` of `H`), where `m` need not contribute a terminal degree in `G`; in Lean (`ResolvingBasisDefs.lean`, `ComponentSizeBound.lean`), grouping by `compBorderM H` via `typeCEndpointRep` omits `S_H = ∅` for one representative per border class and charges the remaining `|∂H| = 2` components against the cyclic rank slack `(2c - 2)` in `card_typeBCompFinset_add_card_extraTwoBorderTypeCFinset_le`.

## Source & Attribution

- **Title**: *Metric dimension on sparse graphs and its applications to zero forcing sets*
- **Author(s)**: Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo
- **Copyright**: Copyright © 2021 Nicolas Bousquet, Quentin Deschamps, Aline Parreau, Ignacio M. Pelayo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.07845 (`arXiv:2111.07845`, version `arXiv:2111.07845v2`, submitted 2021-11-15); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, lemmas, propositions, theorems, and corollaries in `main.tex` (980 compiled lines up to `\end{document}`; un-`\input`ed `archive.tex` excluded) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms. All paper-specific declarations live inside `namespace Papers.arxiv_2111_07845`, built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`SimpleGraph.metricDim`, `SimpleGraph.zeroForcingNumber`, `SimpleGraph.cyclomaticNumber`, `SimpleGraph.IsUnicyclic`, `SimpleGraph.IsCactus`, `SimpleGraph.SpanningTree`). The Eroh–Kang–Yi Cycle-Rank Conjecture (``) is formalized as a `Prop` predicate `SimpleGraph.CycleRankConjecture` in `PaperLib/Combinatorics/SimpleGraph/CycleRankConjecture.lean`, and open questions `` and `` are formalized as `Prop` predicates in `Papers/arxiv_2111_07845/SpanningTreeQuestions.lean`.

Two minor statement discrepancies in `arXiv:2111.07845v2` (`P_1` for the lower bound `L(G) ≤ \dim(G)`, and the omission of path graphs in ``) together with formal proof notes are documented with Lean counterexamples in `## Formalization Notes`.

## Module & Theorem Correspondence

| Source Reference (`arXiv:2111.07845v2`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Section 2.2, `` | `IsMajorVertex`, `IsTerminalOf`, `terminalDegree`, `sigmaParam`, `exParam`, `IsPathGraph`, `lowerBoundL` | `Papers/arxiv_2111_07845/LowerBoundDefs.lean` |
| Lemma `` | `lowerBoundL_le_metricDim` (`[Nontrivial V]`), `lowerBoundL_le_zeroForcingNumber`, `pathGraph_one_counterexample_lowerbound` | `Papers/arxiv_2111_07845/LowerBoundEdge.lean` |
| Lemma `` | `isTree_isMetricGenerator_of_terminal_subset`, `isTree_exists_finset_card_eq_lowerBoundL_terminal`, `isTree_metricDim_eq_lowerBoundL` | `Papers/arxiv_2111_07845/TreeBasis.lean` |
| Lemma `` | `isTree_metricDim_le_zeroForcingNumber`, `isTree_metricDim_eq_zeroForcingNumber_iff_of_not_isPathGraph`, `isTree_metricDim_eq_zeroForcingNumber_iff`, `pathGraph_three_counterexample_treecomp` | `Papers/arxiv_2111_07845/TreeZeroForcing.lean` |
| Lemma `` | `AreTwins`, `AreTwins.mem_left_or_right_of_isMetricGenerator` | `Papers/arxiv_2111_07845/Elementary.lean` |
| Lemma `` | `ne_dist_or_ne_dist_of_length_eq_dist`, `ne_edist_or_ne_edist_of_length_eq_edist` | `Papers/arxiv_2111_07845/Elementary.lean` |
| Lemma `` | `cycDist`, `resolves_range_of_cycle_dist`, `resolves_range_of_cycle_dist_finset` | `Papers/arxiv_2111_07845/Elementary.lean` |
| Lemma `` | `connectedComponent_induce_compl_eq_of_disjoint` | `Papers/arxiv_2111_07845/Elementary.lean` |
| Lemma `` | `isUnicyclic_deleteEdges_cycle_not_reachable`, `isUnicyclic_resolves_cycleVerts_of_odd_length` | `Papers/arxiv_2111_07845/CycleDecomposition.lean` |
| Lemma ``, Appendix A (``) | `metricDim_le_metricDim_deleteEdges_add_one` | `Papers/arxiv_2111_07845/CycleEdgeDeletion.lean` |
| Section 3.1, `` | `isUnicyclic_metricDim_le_lowerBoundL_add_three` | `Papers/arxiv_2111_07845/FeedbackDecomposition.lean` |
| Section 3.1 min degree-≥3 FVS lemma (`main.tex:403`), `X`, `M` | `exists_min_feedbackVertexSet_degree_ge_three`, `fvsSetX`, `junctionSetM` | `Papers/arxiv_2111_07845/FeedbackDecomposition.lean` |
| `` & corollary, Types A/B/C, `P` | `card_compBorderM_le_two`, `IsTypeAComp`, `IsTypeBComp`, `IsTypeCComp`, `compMidpoint`, `midpointSetP` | `Papers/arxiv_2111_07845/FeedbackComponents.lean` |
| ``, ``, ``, `` | `shortest_walk_to_compMidpoint_subset_compVerts`, `compProj`, `card_junctionSetM_le`, `card_midpointSetP_le` | `Papers/arxiv_2111_07845/FeedbackProjections.lean` |
| Section 3.1 construction of `S_H` and `S` | `compBasisSH`, `compBasisUnion`, `resolvingSetS` | `Papers/arxiv_2111_07845/ResolvingBasisDefs.lean`, `ResolvingBasisClean.lean`, `ResolvingBasisProps.lean` |
| Lemma `` | `card_compBasisUnion_le`, `card_resolvingSetS_le` | `Papers/arxiv_2111_07845/ComponentSizeBound.lean` |
| ``, ``, `` | `exists_same_comp_of_forall_mem_resolvingSetS_dist_eq`, `compProj_eq_of_isTypeAComp`, `eq_of_isTypeAComp` | `Papers/arxiv_2111_07845/ResolvingSameAndTypeA.lean` |
| ``, ``, ``, `` | `compProj_eq_of_isTypeBComp`, `eq_of_isTypeBComp`, `eq_of_isTypeCComp`, `isMetricGenerator_resolvingSetS` | `Papers/arxiv_2111_07845/ResolvingTypeBC.lean` |
| Theorem `` | `metricDim_le_lowerBoundL_add_six_mul_cyclomaticNumber`, `lowerBoundL_le_metricDim_and_le_add_six_mul_cyclomaticNumber` | `Papers/arxiv_2111_07845/MainResults.lean` |
| Corollary `` | `metricDim_le_of_isTree_le_add_six_mul_cyclomaticNumber`, `metricDim_le_spanningTree_add_six_mul_cyclomaticNumber` | `Papers/arxiv_2111_07845/MainResults.lean` |
| Theorem `` | `metricDim_le_zeroForcingNumber_add_six_mul_cyclomaticNumber` | `Papers/arxiv_2111_07845/MainResults.lean` |
| Questions ``, ``, witness `G_2` | `QuestionDimLeLowerBoundAddTwoCycleRank`, `QuestionDimLeSpanningTreeAddCycleRank`, `questionDimLeSpanningTreeAddCycleRank_imp_cycleRankConjecture`, `c4BouquetTwoGraph_tightness_witness` | `Papers/arxiv_2111_07845/SpanningTreeQuestions.lean` |
| Conjecture `` | `SimpleGraph.CycleRankConjecture` | `PaperLib/Combinatorics/SimpleGraph/CycleRankConjecture.lean` |
| Lemma ``, Lemma `` | `zeroForcingNumber_deleteEdges_singleton_bounds`, `mem_forcingSeq_of_zeroForcingNumber_addEdge_lt` | `Papers/arxiv_2111_07845/ZeroForcing.lean` |
| Lemma `` | `exists_mem_cycle_zeroForcingNumber_deleteEdges_le`, `exists_spanningTree_zeroForcingNumber_le` | `Papers/arxiv_2111_07845/ZeroForcingCycles.lean` |
| Corollary ``, Corollary `` | `isUnicyclic_metricDim_le_zeroForcingNumber_add_two`, `isUnicyclic_metricDim_le_zeroForcingNumber_add_one` | `Papers/arxiv_2111_07845/CactusZeroForcing.lean` |
| Theorem ``, no-even-cycles consequence | `isCactus_iff_connected_and_hasEdgeDisjointCycles`, `isCactus_metricDim_le_cyclomaticNumber_add_zeroForcingNumber`, `metricDim_le_zeroForcingNumber_add_cyclomaticNumber_of_forall_odd_simpleCycle`, `bowtieGraph_witness` | `Papers/arxiv_2111_07845/CactusZeroForcing.lean` |
| ``, ``, ``, `` | `exists_incident_cycle_edge_zeroForcingNumber_deleteEdges_le_of_cycleBranchTermDeg`, `isOddUnicyclic_resolves_cycleVerts_of_not_subset_branch`, `isOddUnicyclic_metricDim_le_deleteEdges_of_forall_isRootedTreeBranch`, `isOddUnicyclic_metricDim_le_zeroForcingNumber` | `Papers/arxiv_2111_07845/OddUnicyclicBranches.lean`, `OddUnicyclicCases.lean`, `OddUnicyclic.lean` |

## Verification

Verified via scoped `lake build PaperLib.Combinatorics.SimpleGraph.CycleRankConjecture`, `lake exe runLinter --no-build`, scoped `lake exe module-system`, and `lake exe axioms --module`.

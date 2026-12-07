# A Simple Algorithm for Graph Reconstruction (`arXiv:2112.04549`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Simple Algorithm for Graph Reconstruction* by Claire Mathieu and Hang Zhou (`arXiv:2112.04549`, ESA 2021), proved unconditionally under standard Lean axioms with zero `sorry` and zero megatheorem axioms (including self-contained proofs of the cited configuration-model simplicity/connectivity switching bound, Frieze–Karoński Lemma 11.12, and Abrahamsen et al. Lemma 16 for betweenness simulation).

## Source & Attribution

- **Title**: *A Simple Algorithm for Graph Reconstruction*
- **Author(s)**: Claire Mathieu, Hang Zhou
- **Copyright**: Claire Mathieu and Hang Zhou
- **Source**: https://arxiv.org/abs/2112.04549 (`arXiv:2112.04549v1`); DOI: https://doi.org/10.4230/LIPIcs.ESA.2021.68
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All declarations live in `namespace Papers.arxiv_2112_04549` and are exported through `Papers/arxiv_2112_04549.lean`.

| Paper item (`main.tex`, per-environment numbering) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Algorithm 1 (L148–162) | `simpleAlgo`, `simpleParallelAlgo` | `Defs` |
| Theorem 1 (L171–176) | `simpleAlgo_randomRegular_queryComplexity`, `simpleAlgo_randomRegular_remark` | `RandomRegular` |
| Corollary 1 (L182–186) | `allDistancesAlgo`, `allDistancesAlgo_eval_eq`, `corollary_all_distances`, `corollary_all_distances_remark` | `OtherModels` |
| Corollary 2 (L189–193) | `betweennessAllDistAlgo`, `betweennessAllDistAlgo_expected_queries_le_log2`, `betweennessReconAlgo`, `corollary_betweenness` | `Betweenness`, `OtherModels` |
| Corollary 3 (L195–199) | `parallelModifiedAlgo`, `parallelModifiedAlgo_spec`, `corollary_parallel` | `OtherModels` |
| Corollary 4 (L203–207) | `corollary_metric_dimension`, `corollary_metric_dimension_remark` | `RandomRegular` |
| Theorem 2 (L215–221) | `simpleAlgo_boundedDegree_queryComplexity` | `BoundedDegree` |
| Definition 1 (L240–244) | `Distinguishes`, `distinguishers` | `Defs` |
| Fact 1 (L253–256) | `edgeFinset_subset_candidateEdges` | `Defs` |
| Lemma 1 (L260–265) | `simpleAlgo_eval_eq`, `simpleAlgo_countQueries_eq`, `simpleParallelAlgo_spec` | `Defs` |
| Lemma 2 (L281–286) | `badPairs`, `expect_candidateEdges_sdiff_le`, `expect_candidateEdges_sdiff_le_add_littleO` | `Defs` |
| Lemma 3 (L319–325) | `lemma_random`, `lemma_random_of_ge_log2_sq`, `lemma_random_remark` | `RandomRegular` |
| Lemma 4 (Structural Lemma, L344–350) | `structural_lemma`, `structural_lemma_remark` | `StructuralLemma` |
| Fact 2 (L377–382) | `exploreFinal_indisp_pred`, `exploreFinal_indisp_inj`, `card_dispEdges_incident_U_le_le` | `Exploration` |
| Definition 2 (L386–390) | `IsAllIndispensable`, `IsInteresting`, `interestingSet` | `Exploration` |
| Lemma 5 (L397–400) | `interestingSet_union_subset_distinguishers` | `Exploration` |
| Lemma 6 (L402–407) | `lemma_number_interesting`, `lemma_number_interesting_remark` | `StructuralLemma` |
| Lemma 7 (L491–500) | `lemma_dispensable`, `lemma_dispensable_remark` | `DispensableSeq` |
| Remark 1 (L209–210, L677–685) | `lemma_dispensable_remark`, `structural_lemma_remark`, `simpleAlgo_randomRegular_remark`, `corollary_all_distances_remark`, `corollary_metric_dimension_remark` | `DispensableSeq`, `StructuralLemma`, `RandomRegular`, `OtherModels` |
| Lemma 8 (L693–700) | `candidateEdges_eq_edgeFinset_iff_card_eq`, `lemma_single_iteration`, `lemma_single_iteration_remark` | `RandomRegular` |
| Algorithm 2 (L715–728) | `simpleModifiedIter`, `singleIterSuccessProb`, `simpleModifiedExpectedIters` | `SimpleModified` |
| Lemma 9 (L730–735; repaired) | `simpleModifiedIter_eval_of_card_eq`, `twinCycleConnectedRegular_nonterminating`, `simpleModified_unconditional_expected_iters_eq_top`, `simpleModified_unconditional_expected_iters_paper_eq_top`, `simpleModified_twoRegular_expected_iters`, `simpleModified_highProb_expected_iters` | `SimpleModified` |
| Lemma 10 (L771–775) | `HasNoncommonNeighbor`, `lemma_metric_dimension` | `RandomRegular` |
| Definition 3 (L800–804) | `IsResolvingSet`, `metricDimension` (via `SimpleGraph.IsMetricGenerator`, `SimpleGraph.metricDim`) | `Defs` |
| Lemma 11 (L808–813) | `isResolvingSet_of_hasNoncommonNeighbor_and_candidateEdges_eq`, `lemma_landmarks`, `lemma_landmarks_remark` | `RandomRegular` |
| Lemma 12 (L856–860) | `card_badAt_le`, `card_badPairs_le` | `BoundedDegree` |
| Lemma 13 (L901–904) | `card_badAtMidpoint_even_le`, `card_badAtMidpoint_le` | `BoundedDegree` |
| Lemma 14 (L941–944) | `card_midpoints_le` | `BoundedDegree` |
| Cited external results (proved unconditionally) | `prob_config_isSimple_ge`, `prob_config_simple_and_connected_ge` (Wormald 1999 / Bollobás 1980); `prob_config_exists_dense_subgraph_le` (Frieze–Karoński Lemma 11.12); `betweennessAllDistAlgo_eval`, `betweennessAllDistAlgo_expected_queries_le_log2` (Abrahamsen et al. Lemma 16) | `ConfigurationModel`, `SimplicitySwitching`, `Betweenness` |

## Upstream Libraries Reused

- **`Cslib`**: `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`) for sequential oracle query trees (`DistanceQuery`, `AllDistancesQuery`, `BetweennessQuery`) with exact `eval` and `countQueries`.
- **`CslibFrontier`**: `Cslib.FreeM.tabulate` (`CslibFrontier.Algorithms.Lean.Query.FreeM.Tabulate`), `Cslib.Probability.PMF.uniformOfFintype` and finite expectation API (`CslibFrontier.Probability.PMF.Uniform`, `CslibFrontier.Probability.PMF.Expect`), and graph metric lemmas (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric`).
- **`TauCeti`**: `TauCeti.PerfectMatching` (`TauCeti.Combinatorics.Enumerative.PerfectMatching`) for configuration-model matchings `Config n Δ`, and cycle-graph adjacency lemmas (`TauCeti.Combinatorics.SimpleGraph.CycleGraph`).
- **`PaperLib`**: `SimpleGraph.IsMetricGenerator` and `SimpleGraph.metricDim` (`PaperLib.Combinatorics.SimpleGraph.MetricDimension`) for resolving sets and metric dimension (Definition 3, Corollary 4).
- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.dist`/`edist`, `SimpleGraph.cycleGraph`, `Real.logb`, `Asymptotics.IsBigO`, `Filter.Tendsto`, `ENNReal`, and combinatorics.

## Conventions

Throughout `arXiv:2112.04549`, `\log` denotes the base-2 logarithm `log2 x := Real.logb 2 x`, matching the identity `n^{1 - 7 / 2^{\log \log n + 2}} = 2^{-7/4} n` in `main.tex:516`. All logarithmic expressions, asymptotic classes (`IsTildeO`, `IsPolylog`, `IsOmegaLog`), and sample-size schedules (`paperSampleSize`, `remarkSampleSize`) use `log2`.

## Formalization Notes

### Unconditional vs. High-Probability Expectation in Lemma 9 (`main.tex:730-743`, `arXiv:2112.04549`)

In `main.tex:730-743`, the proof of Lemma 9 deduces that the expected number of iterations of the `repeat ... until |\hat E| = Δ n / 2` loop in `SIMPLE-MODIFIED` (Algorithm 2) is `1 + o(1)` from the joint single-iteration bound `P_{G, S}[|\hat E| = Δ n / 2] = 1 - o(1)` (Lemma 8). Because the graph `G` stays fixed across loop iterations while only `S` is resampled, the conditional expected number of iterations given `G` is `1 / p_G` (where `p_G = P_S[|\hat E(G, S)| = Δ n / 2]`), and the unconditional expectation over `(G, S)` is `E_G[1 / p_G]` rather than `1 / E_G[p_G]`.

For every `Δ ≥ 3`, there exist connected `Δ`-regular simple graphs with `p_G = 0`: any pair of non-adjacent *false twins* (`IsFalseTwin`) with identical open neighborhoods is indistinguishable from every vertex outside the pair (`not_distinguishes_of_isFalseTwin`), so a connected `Δ`-regular graph containing `s + 1` pairwise disjoint false-twin pairs (constructed from `K_{Δ,Δ} - e` gadgets) satisfies `|\hat E(G, S)| > Δ n / 2` for every `s`-vertex sample `S` (`card_candidateEdges_gt_of_falseTwinPairs`). Consequently, `SIMPLE-MODIFIED` never terminates on such graphs, and the unconditional expected iteration count in `ℝ≥0∞` equals `⊤`:

- Explicit counterexample for all `Δ ≥ 3`, `s ≥ 1` at `n = 2 Δ (s + 1)`: `twinCycleConnectedRegular`, `twinCycleConnectedRegular_nonterminating`, and `simpleModified_unconditional_expected_iters_eq_top` (instantiated concretely at `Δ = 3, s = 1, n = 12` in `witness_simpleModified_counterexample_12`).
- Asymptotic counterexample for all `Δ ≥ 3` and every sufficiently large `n` with `Even (Δ * n)` at `s = ⌊(log₂ n)^2⌋`: `spliceTwinChainConnectedRegular`, `spliceTwinChainConnectedRegular_nonterminating`, and `simpleModified_unconditional_expected_iters_paper_eq_top`.

Both natural repairs of Lemma 9 hold unconditionally and are formalized in `SimpleModified.lean`:
1. Soundness upon termination holds for every connected `Δ`-regular graph (`simpleModifiedIter_eval_of_card_eq`).
2. For `Δ = 2`, every connected `2`-regular graph is a cycle with no false twins (`n ≥ 5`), and unconditional expected iterations equal `1 + o(1)` (`simpleModified_twoRegular_expected_iters`).
3. For every `Δ ≥ 2`, there is a high-probability graph event `GoodSimpleModifiedGraph` of probability `1 - o(1)` on which every graph terminates in `1 + o(1)` expected iterations (`simpleModified_highProb_expected_iters`).

Furthermore, all three downstream headline corollaries (Corollary 1, Corollary 2, Corollary 3) hold unconditionally for every `Δ ≥ 2` without any non-terminating graphs by using a single-pass degree-excess cleanup (`excessDegVerts`, `allDistancesAlgo`, `betweennessReconAlgo`) or 1-round early exit with Round-2 fallback (`parallelModifiedAlgo`), formalized in `OtherModels.lean`.

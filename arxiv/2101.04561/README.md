# Covering hypergraphs are eulerian (`arXiv:2101.04561v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mateja Šajna and Andrew Wagner, *"Covering hypergraphs are eulerian"* (`arXiv:2101.04561v1`).

## Source & Attribution

- **Title**: *Covering hypergraphs are eulerian*
- **Author(s)**: Mateja Šajna, Andrew Wagner
- **Copyright**: Copyright © 2021 Mateja Šajna, Andrew Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04561 (`arXiv:2101.04561v1`); Journal of Graph Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, corollaries, and main theorems of `arXiv:2101.04561v1` (`CoveringPaper.tex`) are formalized inside `namespace Papers.arxiv_2101_04561` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all cited background results proved directly in Lean rather than assumed as extra axioms.

## Module Map

| Module | Paper Coverage | Key Declarations (`Papers.arxiv_2101_04561.*`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2101_04561.lean` | Root umbrella | Re-exports all 12 paper modules |
| `Defs.lean` | §2 `Preliminaries`, §4.1 `G_F` & interchanging/diminishing cycles | `IsCovering`, `HyperWalk`, `IsEulerTour`, `EulerFamily`, `IsEulerian`, `IsQuasiEulerian`, `IsMinimumEulerFamily`, `IsEulerIncidenceSubgraph`, `correspondingGraph`, `graphSymmDiff`, `IsInterchangingCycle`, `IsDiminishingCycle` |
| `IncidenceGraph.lean` | §4.1 `thm:incidencegraph`, `lem:interchange` | `isEulerIncidenceSubgraph_correspondingGraph`, `nonTrivialCompCount_correspondingGraph`, `exists_eulerFamily_of_isEulerIncidenceSubgraph`, `isQuasiEulerian_iff_exists_isEulerIncidenceSubgraph`, `isEulerian_iff_exists_isEulerIncidenceSubgraph`, `isEulerIncidenceSubgraph_graphSymmDiff`, `exists_eulerFamily_graphSymmDiff` |
| `QuasiEulerian.lean` | §4.1 `cor:quasieuleriancovering` | `exists_isEulerIncidenceSubgraph_of_isCovering`, `covering3_isQuasiEulerian` |
| `BlockCutLemmas.lean` | §4.2 `prop:noncut`, `cor:noncut` | `ncard_block_le_ncard_not_isCutVertex`, `two_le_ncard_not_isCutVertex_of_isBlock`, `graph_ncard_block_le_ncard_not_isCutVertex`, `two_le_ncard_noncut_inl_of_isEulerIncidenceSubgraph`, `le_ncard_noncut_inl_of_isCycle` |
| `CycleHelpers.lean` | §§4.2–4.4 incidence-degree & cycle helpers | `bipartiteCycle`, `bipartiteCycle_isCycle`, `isInterchangingCycle_bipartiteCycle_iff`, `IsEulerIncidenceSubgraph.reachable_deleteEdges_singleton`, `IsEulerIncidenceSubgraph.reachable_deleteEdges_pair_of_cycle`, `exists_min_degree_minimumEulerFamily` |
| `DiminishingCycles.lean` | §4.2 `lem:dimcycle`, `cor:simpledimcycle`, `cor:dimcycle`, `cor:3comps`, `lem:isolated` | `nonTrivialCompCount_induce_graphSymmDiff_le_one`, `isDiminishingCycle_of_distinct_components`, `isDiminishingCycle_of_noncut_inl`, `isEulerian_of_three_le_ncard_connectedComponent`, `eulerFamily_size_eq_two`, `not_isDiminishingCycle_of_isMinimumEulerFamily` |
| `OrderSevenSetup.lean` | §4.3 `lem:order7setup` (1)–(5) | `exists_order7_setup_tuple`, `order7setup_ne`, `order7setup_adj_of_mem`, `order7setup_reachable_ab`, `order7setup_edge_abx`, `order7setup_not_reachable_v₀` |
| `OrderSevenCase1.lean` | §4.3 `thm:order7` Case 1 (`fig:Case1`) | `order7_case1_edges`, `order7_case1_contradiction` |
| `OrderSevenCase2.lean` | §4.3 `thm:order7` Case 2 | `order7_case2_contradiction` |
| `OrderSeven.lean` | §4.3 `thm:order7` Case 3 (`fig:Case3a`, `fig:Case3b`) & assembly | `order7_case3_contradiction`, `covering3_isEulerian_of_seven_le_card_verts` |
| `SmallOrders.lean` | §4.4 `lem:coveringorder3-5` (`n = 3` and `3 ≤ n ≤ 6`) | `isEulerian_of_card_verts_eq_three`, `covering3_isEulerian_of_card_verts_le_six` |
| `MainTheorem.lean` | §1 & §3 `thm:covering`, `thm:main`, witnesses | `covering3_isEulerian`, `covering_isEulerian_iff`, `covering_exists_eulerTour_iff`, `completeEraseHypergraph`, `complete3On4_isEulerian`, `complete4On5_isEulerian`, `singleEdge3On3`, `singleEdge3On3_not_isEulerian` |

## Shared Carriers

The formalization uses canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers rather than ad-hoc structures:

- `MultiHypergraph V E` and its bipartite Levi incidence graph `H.leviGraph` (`PaperLib.Combinatorics.Hypergraph.MultiHypergraph`)
- `SimpleGraph` Eulerianity, cycle matroid, and matroid intersection (`PaperLib.Combinatorics.Graph.Eulerian`, `PaperLib.Combinatorics.SimpleGraph.Eulerian`, `PaperLib.Combinatorics.Graph.CycleMatroid`, `PaperLib.Combinatorics.Matroid.BasisExchange`, `PaperLib.Combinatorics.Matroid.Intersection`)
- Graph and simple-graph blocks, cut vertices, and block-cut forests (`TauCeti.Combinatorics.SimpleGraph.Connectivity.Block`, `TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest`, `TauCeti.Combinatorics.Graph.Connectivity.Block`, `TauCeti.Combinatorics.Graph.Connectivity.Component`)

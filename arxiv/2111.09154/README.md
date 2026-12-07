# Execution Order Matters in Greedy Algorithms with Limited Information (`arXiv:2111.09154`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of all mathematical definitions, algorithms, examples, and
theorems in Rohit Konda, David Grimsman, and Jason Marden, *"Execution Order Matters in Greedy
Algorithms with Limited Information"* (`arXiv:2111.09154`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Execution Order Matters in Greedy Algorithms with Limited Information*
- **Author(s)**: Rohit Konda, David Grimsman, Jason Marden
- **Copyright**: Copyright © 2021 Rohit Konda, David Grimsman, Jason Marden (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.09154 (`arXiv:2111.09154v3`); arXiv:2111.09154
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live under `namespace Papers.arxiv_2111_09154` and are re-exported from
`Papers/arxiv_2111_09154.lean`.

| Source Item (`main.tex`) | Lean Declaration(s) | Statement Summary |
| :--- | :--- | :--- |
| Model & Greedy Rule (`eq:opt`, `eq:choice_gre`, lines 113–123) | `IsOptimalProfile`, `partialGreedyProfile`, `IsGreedyProfile` | Multi-agent optimal profile and sequential greedy profile along an ordering `π`. |
| Communication Time (`eq:gtexp`, lines 135–145) | `commTime`, `minCommTime`, `maxCommTime`, `minCommTime_eq_maxCommTime_iff_eq_top` | Undirected greedy communication time `T(G, π)`, best/worst values `T_min(G)` / `T_max(G)`, and complete-graph characterization (`T_min(G) = T_max(G) ↔ G = ⊤`). |
| Motivating 6-Node Path Example (Figs. `fig:simcom1`, `fig:simcom2`, lines 159, 168, 177) | `minCommTime_pathGraph`, `maxCommTime_pathGraph`, `commTime_pathGraph_six` | Exact line-graph formulas `T_min(P_n) = n - 1` and `T_max(P_n) = ⌊n² / 2⌋ - 1`, giving `5` and `17` for `n = 6`. |
| Spanning-Walk Equivalence & Tree Formula (`eq:minspan`, lines 147, 361–377) | `minCommTime_eq_minSpanningWalkLen`, `isTree_minCommTime_eq` | `T_min(G)` equals minimum spanning-walk edge length; on any tree `T`, `T_min(T) = 2(n - 1) - diam(T)`. |
| Star-Graph Witness (Fig. `fig:worstcom`, lines 177, 189) | `minCommTime_starGraph`, `minCommTime_starGraph_seven` | Exact star-graph formula `T_min(S_n) = 2n - 4` (`10` for `n = 7`). |
| **Theorem 1** (`thm:main`, `eq:gtworstb`, `eq:gtworstw`, lines 195–203) | `thm_main_min`, `thm_main_max`, `thm_main` | For `n ≥ 3`, `max_G T_min(G) = 2n - 4` and `max_G T_max(G) = ⌊n² / 2⌋ - 1` over connected undirected graphs `G` on `n` vertices. |
| **Algorithm 1** (`alg:distopt`, lines 237–265) | `NeighborPicker`, `DistAlgState`, `algStart`, `algStep`, `algRun`, `algTime`, `algOrdering`, `algRun_halted`, `algRun_isGreedyProfile`, `commTime_algOrdering_le` | Executable DFS-style distributed greedy algorithm, termination, greedy-profile soundness, and ordering communication bound `T(G, π_alg) ≤ 2n - 2`. |
| **Proposition 1** (`eq:algtime`, lines 224–235) | `algTime_eq_two_mul_sub_two`, `prop_alg_time`, `algTime_starGraph_four` | For `n ≥ 1`, `T_alg(G, v_seed) = 2n - 2` on every connected undirected graph `G` and seed `v_seed`, hence `max_{G, v_seed} T_alg(G, v_seed) = 2n - 2`. |
| Directed Extremal Examples (Figs. `fig:dircom1`, `fig:dircom2`, lines 275–285, 410–420) | `dirCycle`, `dirMaxCommTime_dirCycle`, `dirMaxCommTime_dirCycle_six`, `worstBestDigraph`, `dirMinCommTime_worstBestDigraph`, `dirMinCommTime_worstBestDigraph_eight` | Directed cycle `T_max(C_n) = (n - 1)^2` (`25` for `n = 6`) and petal-stem digraph `T_min(D_n) = ⌊n/2⌋ · ⌈n/2⌉` (`16` for `n = 8`). |
| **Proposition 2** (`prop:worstdir`, `eq:gtworstbdir`, `eq:gtworstwdir`, lines 288–296) | `dirMaxCommTime_le_sq_sub_one`, `dirMinCommTime_le_half_mul_ceil`, `prop_worstdir_min`, `prop_worstdir_max`, `prop_worstdir` | For `n ≥ 3`, `max_D T_min(D) = ⌊n/2⌋ · ⌈n/2⌉` and `max_D T_max(D) = (n - 1)^2` over strongly connected directed graphs `D` on `n` vertices. |
| Submodular Maximization Guarantee (`sec:AA`, lines 325–335) | `setUnionWelfare`, `submodularWelfare`, `isSubmodular_iff_paper_diminishing_returns`, `greedy_submodular_half_approx`, `greedy_submodular_half_approx_of_isOptimal`, `distOptAlg_submodular_half_approx`, `submodular_greedy_nonvacuous_witness` | `W(aGreedy) ≥ (1 / 2) * W(aOpt)` for monotone, normalized, submodular set-union objectives, end-to-end guarantee for Algorithm 1, and a `3`-agent non-vacuity witness. |

## Module Structure & Upstream Reuse

- `Papers/arxiv_2111_09154/Defs.lean`: Core definitions and lemmas on `SimpleGraph` (`Mathlib.Combinatorics.SimpleGraph.{Basic,Metric}`), `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), and `TauCeti.ArrowWalk` (`TauCeti.Combinatorics.Digraph.ArrowWalk`).
- `Papers/arxiv_2111_09154/BestOrdering.lean`: Spanning-walk equivalence, rooted-tree sector decomposition on `PaperLib.Combinatorics.SimpleGraph.RootedTree`, `SimpleGraph.starGraph`, and Theorem 1 (`eq:gtworstb`).
- `Papers/arxiv_2111_09154/WorstOrdering.lean`: Centroid upper bound, `SimpleGraph.pathGraph`, and Theorem 1 (`eq:gtworstw` and combined `thm_main`).
- `Papers/arxiv_2111_09154/DistributedAlgorithm.lean`: Algorithm 1 state machine, loop invariants, Proposition 1 (`eq:algtime`), and greedy execution soundness.
- `Papers/arxiv_2111_09154/DirectedBounds.lean`: Longest simple path construction, `dirCycle`, `worstBestDigraph`, and Proposition 2 (`prop:worstdir`).
- `Papers/arxiv_2111_09154/SubmodularGreedy.lean`: Multi-agent submodular maximization built on `Cslib.Algorithms.Lean.Submodular.IsSubmodular` and `weightedCoverage` from `CslibFrontier.Algorithms.Lean.Submodular.Basic`.

### Scope & Modeling Conventions

- **Directed connectivity**: Proposition 2 is formalized for strongly connected directed graphs (`IsStronglyConnected D`), matching the explicit assumption in the paper's proof (`main.tex:422`) required for all pairwise directed distances `dirDist D u v` to be finite.
- **Path-length convention**: Communication times count graph edges (`|p| - 1` where `|p|` is vertex count), matching Eqs. `eq:gtexp`, `eq:gtworstb`, `eq:gtworstw`, `eq:algtime`, `eq:gtworstbdir`, and `eq:gtworstwdir` (`minSpanningWalkLen` likewise counts walk edges).
- **Simulations**: Section 4 (`sec:sim`, empirical Erdős–Rényi plots in Figs. `fig:graph1` and `fig:graph2`) and the informal literature comparison in Section 5.1 contain no mathematical theorem claims and are outside the scope of formal proof.

# Formalization of *Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity Computation*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Enumeration of Far-Apart Pairs by Decreasing Distance for Faster Hyperbolicity Computation*
- **Author(s)**: David Coudert, André Nusser, Laurent Viennot
- **Copyright**: Copyright © 2021 David Coudert, André Nusser, Laurent Viennot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12523 (`arXiv:2104.12523v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, structural lemmas, corollaries, algorithms, and appendix analyses of Coudert, Nusser, and Viennot (`arXiv:2104.12523`) in Lean 4 (`v4.36.0`) under `namespace Papers.arxiv_2104_12523` and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 (`sec:experimental`, `main.tex:506-873`) consists of empirical benchmarks and timing/memory plots (apart from the analytical BFS cache access bound at `main.tex:527`, which is formalized).

### Upstream Carriers Reused

- **Mathlib**: `SimpleGraph`, `SimpleGraph.dist`, `SimpleGraph.eccent`, `SimpleGraph.diam`, `SimpleGraph.IsTree`, `SimpleGraph.boxProd`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.starGraph`, `MetricSpace`, and `gromovProduct` (`Mathlib.Topology.MetricSpace.GromovProduct`).
- **PaperLib**: rooted-tree leaves, children, and unique parents (`SimpleGraph.IsTree.IsLeaf`, `SimpleGraph.IsTree.IsChild`, `SimpleGraph.IsTree.existsUnique_parent` from `PaperLib.Combinatorics.SimpleGraph.RootedTreeAut`); path decompositions and canonical pathwidth (`SimpleGraph.IsPathDecomposition`, `SimpleGraph.HasPathwidthLe`, `SimpleGraph.pathwidth` from `PaperLib.Combinatorics.StructuralDecomposition.Pathwidth`).
- **CslibFrontier**: breadth-first reachability search (`Cslib.Reachability.search`, `Cslib.Reachability.mem_search_iff`, `Cslib.Reachability.reflTransGen_of_mem_search` from `CslibFrontier.Algorithms.Reachability.BreadthFirst`).

## Module Structure

- [Papers/arxiv_2104_12523.lean](Papers/arxiv_2104_12523/): top-level umbrella re-exporting all submodules.
- [Defs.lean](Papers/arxiv_2104_12523/Defs.lean): graph eccentricity, far vertices, far-apart pairs (Definition 1), shortest-path trees, four-point hyperbolicity (Definition 2), and equivalence with Mathlib's `gromovProduct` formulation.
- [FarApart.lean](Papers/arxiv_2104_12523/FarApart.lean): shortest-path tree existence, Lemma 1 (`lem:far`), Corollaries 1, 2, and 5, complete-graph and 2D grid far-apart characterizations, 4-cycle leaf-count sharpness, and Appendix B reverse BFS.
- [Iterator.lean](Papers/arxiv_2104_12523/Iterator.lean): the Section 3 lazy decreasing-distance far-apart pair iterator, level compaction (Improvement 1), lazy eccentricity bound, `mates` retrieval (Section 4.4), and table-size sum bound.
- [Hyperbolicity.lean](Papers/arxiv_2104_12523/Hyperbolicity.lean): Lemmas 2–5 (`lem:certificate`, `lem:shape`, `lem:skippable`, `lem:valuable`) and correctness of Algorithm 1 (`alg:hyp`).
- [PrunedBFS.lean](Papers/arxiv_2104_12523/PrunedBFS.lean): Equation (1), Lemmas 6–7, Corollaries 3–4, pruned-BFS distance exactness via `Cslib.Reachability.search`, bounded-capacity LRU BFS caching, correctness of Algorithm 2 (`alg:hyp2`), and the BFS cache access bound (`main.tex:527`).
- [Tradeoffs.lean](Papers/arxiv_2104_12523/Tradeoffs.lean): Appendix A linear-ordering vertex separation, Kinnersley's equivalence with `SimpleGraph.pathwidth`, the Appendix A pathwidth storage counterexample and repaired bound (`main.tex:904-907`), the bandwidth live-interval and storage bounds (`main.tex:911`), and concrete `C₄` (`δ = 1`) and `C₅` (`δ = 1 / 2`) ground witnesses.

## Statement Correspondence

All declarations below live in `namespace Papers.arxiv_2104_12523`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`def:far`, `main.tex:189-191`) | `IsFar`, `IsFarApart`, `farVertices`, `farVerticesAtDist`, `isFar_iff_forall_ne_dist_add_ne` | `Defs.lean` |
| Complete graph & 2D grid examples (`main.tex:193`) | `isFarApart_top_iff`, `dist_boxProd`, `isFarApart_boxProd_iff`, `card_unordered_farApart_grid` | `FarApart.lean` |
| Lemma 1 (`lem:far`, `main.tex:198-203`) | `isFar_iff_forall_isShortestPathTree_isLeaf`, `exists_isShortestPathTree`, `exists_isShortestPathTree_with_edge` | `FarApart.lean` |
| Corollary 1 (`cor:ecc`, `main.tex:208-210, 216`) | `isFar_of_dist_eq_ecc`, `farVertices_nonempty`, `farVerticesAtDist_ecc_nonempty` | `FarApart.lean` |
| Corollary 2 (`cor:diameterisfarapart`, `main.tex:212-214`) | `isFarApart_of_dist_eq_diam` | `FarApart.lean` |
| Section 3 iterator & table-size bound (`sec:iterator`, `main.tex:222-270`) | `FarApartTable`, `enumerateFarApartDownTo`, `enumerateFarApartPairs`, `enumerateFarApartDownTo_spec`, `enumerateFarApartPairs_spec`, `sum_card_farVerticesAtDist_le` | `Iterator.lean` |
| Definition 2 (`def:hyperbolic`, `main.tex:277-285`) | `fourPointSum₁`, `fourPointSum₂`, `fourPointSum₃`, `twiceDeltaFour`, `deltaFour`, `hyperbolicity`, `IsDeltaHyperbolic`, `isDeltaHyperbolic_iff_gromovProduct` | `Defs.lean` |
| Lemma 2 (`lem:certificate`, `main.tex:308-310`) | `exists_farApart_deltaFour_eq_hyperbolicity_sum₁_max`, `exists_farApart_deltaFour_eq_hyperbolicity` | `Hyperbolicity.lean` |
| Lemma 3 (`lem:shape`, `main.tex:312-316`) | `deltaFour_le_all_pairwise_dists`, `deltaFour_le_dist_of_ne_idx`, `deltaFour_le_half_min_of_sum₁_max` | `Hyperbolicity.lean` |
| Algorithm 1 (`alg:hyp`, `main.tex:331-355`) | `borassiPairUpdate`, `borassiLoop`, `borassiHyperbolicity`, `borassiHyperbolicity_eq_hyperbolicity`, `borassiHyperbolicity_enumerateFarApartPairs_eq` | `Hyperbolicity.lean` |
| Lemma 4 (`lem:skippable`, `main.tex:363-371`) | `IsSkippable`, `IsAcceptable`, `deltaFour_le_of_isSkippable`, `isAcceptable_both_of_deltaFour_gt` | `Hyperbolicity.lean` |
| Lemma 5 (`lem:valuable`, `main.tex:375-378`) | `IsValuable`, `exists_isValuable_of_deltaFour_gt` | `Hyperbolicity.lean` |
| Section 4.4 `mates` retrieval (`main.tex:395-405`) | `matesAt`, `matesAt_spec` | `Iterator.lean` |
| Algorithm 2 (`alg:hyp2`, `main.tex:412-441`) | `BfsCache`, `cacheAccess`, `cacheAccess_spec`, `alg2PairUpdate`, `alg2Loop`, `coudertNusserViennotHyperbolicity`, `coudertNusserViennotHyperbolicity_eq_hyperbolicity` | `PrunedBFS.lean` |
| Equation (1) & Lemma 6 (`eq:prune`, `lem:prunedBFS`, `main.tex:465-482`) | `pruneThreshold`, `prunedBfsVisited`, `prunedBfsSet`, `prunedBfsDist_eq_dist`, `acceptable_subset_prunedBfsSet`, `acceptable_subset_prunedBfsSet_right`, `acceptable_subset_prunedBfsVisited_tighter` | `PrunedBFS.lean` |
| Lemma 7 (`lem:prunedBFS:distance`, `main.tex:486-488`) | `prunedBfsSet_eq_of_dist_eq` | `PrunedBFS.lean` |
| Corollary 3 (`cor:prunedBFS:eq`, `main.tex:491-493`) | `prunedBfsSet_subset_of_dist_le` | `PrunedBFS.lean` |
| Corollary 4 (`cor:prunedBFS:sub`, `main.tex:495-497`) | `prunedBfsSet_subset_of_delta_le`, `cached_prunedBfs_valid`, `filter_acceptable_smaller_prunedBfs` | `PrunedBFS.lean` |
| BFS cache access bound (`main.tex:527`) | `alg2CacheAccesses`, `alg2_cacheAccesses_le` | `PrunedBFS.lean` |
| Appendix A pathwidth & vertex separation (`sec:tradeoffs`, `main.tex:904-907`) | `storedSet`, `vertexSepOfOrdering`, `vertexSeparation`, `vertexSeparation_eq_pathwidth`, `card_storedSet_le_vertexSep_add_rev`, `starGraph_refutes_appendixA_pathwidth_bound` | `Tradeoffs.lean` |
| Appendix A bandwidth bounds (`main.tex:911`) | `dilation`, `graphBandwidth`, `stored_interval_span_le_two_mul_dilation`, `card_iterations_storing_le_two_mul_dilation_add_one`, `card_storedSet_le_two_mul_dilation_add_one`, `exists_ordering_bandwidth_storage_bound` | `Tradeoffs.lean` |
| Corollary 5 & 4-cycle sharpness (`cor:meanleaf`, `main.tex:919-923`) | `card_farVertices_le_card_rootedLeaves`, `cycleGraph4_farVertices_and_spt_leaves` | `FarApart.lean` |
| Appendix B reverse BFS lemma (`main.tex:928-944`) | `reverseBfsLayer`, `reverseBfsGe`, `reverseBfsLayer_eq_dist_eq`, `reverseBfsGe_eq_dist_ge`, `reverseBfs_work_eq` | `FarApart.lean` |
| Ground witnesses & joint non-vacuity | `hyperbolicity_cycleGraph4`, `hyperbolicity_cycleGraph5`, `alg1_and_alg2_cycleGraph4`, `alg1_and_alg2_cycleGraph5`, `cycleGraph4_joint_witness` | `Tradeoffs.lean` |

## Formalization Notes

- **Appendix A pathwidth storage bound (`main.tex:904-907`, `arXiv:2104.12523`)**: In Appendix A (`sec:tradeoffs`), for a vertex ordering $\pi : V \to \{1, \dots, n\}$, line 904 defines the set of vertices whose distance vectors are stored at iteration $i$ as
  $$S(G, \pi, i) = \{u \in V \mid \exists uv \in E,\ \pi(u) < i \le \pi(v)\} \cup \{\pi^{-1}(i)\} \cup \{v \in V \mid \exists uv \in E,\ \pi(u) \le i \le \pi(v)\},$$
  line 906 recalls the vertex-separation characterization $\mathrm{pw}(G) = \min_\pi p(G, \pi)$ where $p(G, \pi) = \max_i \lvert \{u \in V \mid \exists uv \in E,\ \pi(u) < i \le \pi(v)\} \rvert$ (proved equivalent to `SimpleGraph.pathwidth` in `Papers.arxiv_2104_12523.vertexSeparation_eq_pathwidth`), and line 907 states that $\lvert S(G, \pi, i) \rvert \le 2 p(G, \pi) + 1$ and hence some ordering stores distances from at most $2 \mathrm{pw}(G) + 1$ vertices at every iteration. Because $p(G, \pi)$ is not invariant under reversing $\pi$ — the third set in $S(G, \pi, i)$ (modulo $\pi^{-1}(i)$) is bounded by $p(G, \pi^{\mathrm{rev}})$ rather than $p(G, \pi)$, and $S(G, \pi, i)$ always contains the closed neighborhood of $\pi^{-1}(i)$ — this upper bound does not hold in general. For every $k \ge 3$, the connected tree $K_{1, k}$ (`SimpleGraph.starGraph (0 : Fin (k + 1))`) has $\mathrm{pw}(K_{1, k}) = 1$, so $2 \mathrm{pw}(K_{1, k}) + 1 = 3$, while for every linear ordering $\pi$ the iteration $i = \pi(0)$ stores all $k + 1 > 3$ vertices; moreover, for the pathwidth-optimal ordering $\pi_0$ achieving $p(K_{1, k}, \pi_0) = 1$, iteration $\pi_0(0)$ satisfies $\lvert S(K_{1, k}, \pi_0, \pi_0(0)) \rvert = k + 1 > 2 p(K_{1, k}, \pi_0) + 1$. This is formally witnessed under standard Lean axioms in `Papers.arxiv_2104_12523.starGraph_refutes_appendixA_pathwidth_bound` (together with `Papers.arxiv_2104_12523.pathwidth_starGraph_eq_one`, `Papers.arxiv_2104_12523.starGraph_storedSet_card_at_center`, and `Papers.arxiv_2104_12523.degree_add_one_le_card_storedSet`), and the sharp repaired upper bound $\lvert S(G, \pi, i) \rvert \le p(G, \pi) + p(G, \pi^{\mathrm{rev}}) + 1$ is proved in `Papers.arxiv_2104_12523.card_storedSet_le_vertexSep_add_rev`. None of the main results in Sections 2–4 or Appendix B depend on line 907, and the bandwidth storage bounds in `main.tex:911` hold verbatim (`Papers.arxiv_2104_12523.exists_ordering_bandwidth_storage_bound`).

# Deep Multilevel Graph Partitioning (`arXiv:2105.02022`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, multilevel invariants, balancing guarantees,
adaptive recursive bipartitioning analysis, general-$k$ subdivision counts, and parallel
running-time theorem (**Theorem 1**, ``) from *Deep Multilevel Graph
Partitioning* (`arXiv:2105.02022`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Deep Multilevel Graph Partitioning*
- **Author(s)**: Lars Gottesbüren, Tobias Heuer, Peter Sanders, Christian Schulz, Daniel Seemaier
- **Copyright**: Copyright © 2021 Lars Gottesbüren, Tobias Heuer, Peter Sanders, Christian Schulz, and Daniel Seemaier (`\Copyright{Lars Gottesbüren and Tobias Heuer and Peter Sanders and Christian Schulz and Daniel Seemaier}`, `main.tex:27`)
- **Source**: https://arxiv.org/abs/2105.02022 (`arXiv:2105.02022v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, invariants, propositions, and the main theorem in Sections 1–4 and
Appendix B of `main.tex` are formalized inside
`namespace Papers.arxiv_2105_02022` on top of Mathlib's `SimpleGraph`, `Finset`, `Nat.log` /
`Nat.clog`, `Real.logb`, and `Asymptotics.IsBigO`. Section 5 (`sec:eval`) and Appendices C–E
report C++ empirical benchmark measurements (`KaMinPar`) and contain no mathematical theorem
claims.

**Generalizations preserved faithfully:**
- **Theorem 1** (`running_time`, `running_time_isBigO`) holds for **all** PE counts $p \ge 1$
  (generalizing the power-of-two PE splitting used informally in Section 3) and for any halving
  coarsening function satisfying $\lfloor m / 2 \rfloor \le \mathrm{halve}(m) \le \lceil m / 2 \rceil$
  (`IsHalvingCoarsening`), covering both floor and ceiling halving.
- **Projection overload bound** (`Partition.project_overload_le`) proves the sharp bound
  $c(V_r) - L_{\max, k}(G) \le \max_{u \in V_c} c_c(u) - \max_{v \in V} c(v) \le \max_{u \in V_c} c_c(u)$
  when uncoarsening a contracted graph $G_c$ back to $G$.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2105_02022.lean](Papers/arxiv_2105_02022/) | Top-level re-export umbrella for `Papers.arxiv_2105_02022`. |
| [Defs.lean](Papers/arxiv_2105_02022/Defs.lean) | Weighted graphs (`WeightedGraph` on `SimpleGraph V`), induced subgraphs, `k`-way `Partition`, edge cuts (`Partition.cut`), boundary nodes, `L_k` and `L_{max, k}` balance bounds, `Clustering`, `WeightedGraph.contract`, `Partition.project`, projection invariance, and `ceilPow2` / `floorPow2`. |
| [Balance.lean](Papers/arxiv_2105_02022/Balance.lean) | Average-block existence, constructive greedy `L_{max, k}`-balanced partitioning, sharp contrast with `L_k`, terminating greedy rebalancing (`Partition.rebalancePartition`), coarsening cluster-weight cap `U = ε * c(V) / k'`, relative gain, logarithmic degree buckets, adaptive recursive bipartitioning (`RecursiveBipartition.leaf_weight_le`), and general-`k` heavy/light block counts (`generalK_heavy_light_counts`). |
| [DeepMGP.lean](Papers/arxiv_2105_02022/DeepMGP.lean) | Target block counts (`targetBlockCount`, `subTargetBlockCount`), `Partition.bipartitionBlocks`, parallel best-of-two selection (`selectBetterPartition`), `CoarseningHierarchy` and bottom-up Deep MGP execution satisfying invariants **(P)** and **(B)**, `ParallelCostModel`, and recursive parallel execution time `deepMGPTime`. |
| [Runtime.lean](Papers/arxiv_2105_02022/Runtime.lean) | Proof of **Theorem 1** (`running_time` and `running_time_isBigO`), Appendix B component bounds (`replication_phase_time_le`, `bipartition_case_a_bound`, `bipartition_case_b_bound`, `bipartition_case_c_time_le`), and unconditional non-degenerate joint-hypothesis witnesses. |

## Source-to-Lean Correspondence

| Compiled TeX (`main.tex`) | Lean declaration (`Papers.arxiv_2105_02022.*`) |
| :--- | :--- |
| §2 Weighted graph, sets, induced subgraph (`L507-513`) | `WeightedGraph`, `WeightedGraph.ofSimpleGraph`, `WeightedGraph.induce`, `WeightedGraph.setNodeWeight`, `WeightedGraph.setEdgeWeight` |
| §2 `k`-way partition, `L_{max, k}`, `L_k`, `cut(Π)`, boundary (`L514-526`) | `Partition`, `WeightedGraph.maxBalanceBound`, `WeightedGraph.traditionalBalanceBound`, `Partition.cut`, `Partition.cut_eq_sum_cutEdges`, `Partition.IsBoundary`, `Clustering` |
| §1–§2 Contraction & projection preserve weights, cut, and `L_k` (`L445-446, 535-538`) | `WeightedGraph.contract`, `Partition.project`, `WeightedGraph.contract_totalNodeWeight`, `Partition.project_blockWeight`, `Partition.project_cut`, `Partition.project_isTraditionallyBalanced_iff` |
| §2 Adaptive imbalance `ε'` preserves global `ε`-balance (`L581-591, 697`) | `adaptiveImbalance`, `adaptiveImbalance_pow_two_eq`, `RecursiveBipartition`, `RecursiveBipartition.leaf_weight_le` |
| §3 Deep MGP Algorithm 1 & 2, invariants **(P)** and **(B)** (`L663-748`) | `targetBlockCount`, `subTargetBlockCount`, `Partition.bipartitionBlocks`, `CoarseningHierarchy.runUncoarsening_isBalanced`, `CoarseningHierarchy.runDeepMGP_isBalanced` |
| §3 Parallel best-of-two selection (`L769-771`) | `selectBetterPartition`, `selectBetterPartition_isBalanced`, `selectBetterPartition_cut_of_both_balanced` |
| §3 General `k`: `k - floor₂(k)` heavy and `2 floor₂(k) - k` light blocks (`L776-787`) | `iterSplitFinalCounts`, `splitHeavyCounts`, `generalK_heavy_light_counts` |
| §3 `L_{max, k}` existence, greedy algorithm, rebalancing, overload bound (`L789-805`) | `greedyBalancedPartition_isBalanced`, `exists_balanced_partition`, `exists_no_traditionallyBalanced_partition`, `Partition.rebalancePartition_isBalanced`, `Partition.project_overload_le` |
| §3 **Theorem 1** (``, `L816-830`) & Appendix B (`L1198-1221`) | `ParallelCostModel`, `IsHalvingCoarsening`, `HasScalableComponents`, `deepMGPTime`, `replication_phase_time_le`, `bipartition_case_a_bound`, `bipartition_case_b_bound`, `bipartition_case_c_time_le`, `running_time`, `running_time_isBigO` |
| §4.1, §4.3 Cluster weight cap `U`, degree buckets, relative gain (`L842-863, 904-907`) | `WeightedGraph.maxClusterWeightBound`, `Partition.isTraditionallyBalanced_of_isBalanced_of_maxNodeWeight_le`, `degreeBucket`, `mem_degreeBucket_bounds`, `Partition.blockExcess`, `relativeGain`, `relativeGain_nonneg_iff` |
| Non-vacuity witnesses | `running_time_nonvacuity_witness`, `graph_contraction_and_adaptive_bipartition_witness` |

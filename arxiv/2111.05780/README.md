# Approximating Bottleneck Spanning Trees on Partitioned Tuples of Points (`arXiv:2111.05780`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of **Ahmad Biniaz, Anil Maheshwari, and Michiel Smid**, *"Approximating bottleneck spanning trees on partitioned tuples of points"* (`arXiv:2111.05780`, 2021), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Approximating bottleneck spanning trees on partitioned tuples of points*
- **Author(s)**: Ahmad Biniaz, Anil Maheshwari, Michiel Smid
- **Copyright**: Copyright © 2021 Ahmad Biniaz, Anil Maheshwari, Michiel Smid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05780 (`arXiv:2111.05780v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled theorem, corollary, approximation algorithm, NP-hardness / inapproximability reduction, structural tree theorem, tightness bound, worked example, and bottleneck TSP extension in `main.tex` (up to `\end{document}`, excluding commented-out `\iffalse ... \fi` text) is formalized under `namespace Papers.arxiv_2111_05780` and exported by [`Papers/arxiv_2111_05780.lean`](Papers/arxiv_2111_05780/).

Both the abstract metric-space existence theorems (on arbitrary finite `PseudoMetricSpace V`) and the full uniform multi-tape Turing-machine polynomial-time (`ComputableInPolyTime`) algorithms and polynomial-time many-one reductions (`NPHard`, `P enc = NP enc`) are formally verified.

## Formalized Results

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2111_05780.*`) | Module |
| :--- | :--- | :--- |
| **Theorem 1** (`\label{Konig-thr}`, L151–155): König's common system of representatives | `konig_common_system_of_representatives` | [`KonigLabeling.lean`](Papers/arxiv_2111_05780/KonigLabeling.lean) |
| **Theorem 2** (`\label{labeling-thr}`, L173–179): Common equipartition labeling + polynomial-time algorithm | `exists_common_partition_labeling`, `exists_common_partition_labeling_injOn`, `commonPartitionLabeling`, `computableInPolyTime_commonPartitionLabeling`, `commonPartitionLabeling_correct` | [`KonigLabeling.lean`](Papers/arxiv_2111_05780/KonigLabeling.lean) |
| **Section 2 Example** (L157–185): 12-element common CSR and 3-labeling | `konig_example_system`, `labeling_example_valid` | [`KonigLabeling.lean`](Papers/arxiv_2111_05780/KonigLabeling.lean) |
| **Section 2.1** (L187–222): $4$-approximation for metric $2$-DBST | `exists_twoDBST_approx`, `exists_polytime_twoDBST_approx` | [`DisjointBST.lean`](Papers/arxiv_2111_05780/DisjointBST.lean), [`PolyTimeDBST.lean`](Papers/arxiv_2111_05780/PolyTimeDBST.lean) |
| **Section 2.2 Remark** (L224–250): Spider lower bound ($2k - 2$) for $k$-bucket tree partitioning | `spiderTree`, `k_bucket_spider_lower_bound` | [`DisjointBST.lean`](Papers/arxiv_2111_05780/DisjointBST.lean) |
| **Theorem 3** (`\label{kDBST-thr}`, L251–257): $(3k - 2)$-approximation for metric $k$-DBST (metric + TM polytime) | `exists_kDBST_approx_of_mst`, `exists_kDBST_approx`, `exists_polytime_kDBST_approx` | [`DisjointBST.lean`](Papers/arxiv_2111_05780/DisjointBST.lean), [`PolyTimeDBST.lean`](Papers/arxiv_2111_05780/PolyTimeDBST.lean) |
| **Theorem 4** (`\label{2GBST-hardness}`, L264–289): NP-hardness and `< 2` metric inapproximability of $2$-GBST (from 3-SAT) | `metricTwoGBSTDecision_npHard`, `P_eq_NP_of_metric_twoGBST_approx` | [`Hardness2GBST.lean`](Papers/arxiv_2111_05780/Hardness2GBST.lean) |
| **Corollary 1** (`\label{2GBST-hardness-cor}`, L291–296): Non-metric inapproximability of $2$-GBST for any factor | `P_eq_NP_of_nonmetric_twoGBST_approx` | [`Hardness2GBST.lean`](Papers/arxiv_2111_05780/Hardness2GBST.lean) |
| **Theorem 5** (`\label{2GBST-thr}`, L307–318): $3$-approximation for metric $2$-GBST (metric + TM polytime) | `exists_twoGBST_approx`, `exists_polytime_twoGBST_approx` | [`TreeSelection.lean`](Papers/arxiv_2111_05780/TreeSelection.lean), [`PolyTime2GBST.lean`](Papers/arxiv_2111_05780/PolyTime2GBST.lean) |
| **Theorem 6** (`\label{T1T2-thr}`, L344–397): Distance-$\le 3$ cluster-selection tree on any tree + tightness | `exists_cluster_selection_tree_dist_le_three`, `cluster_selection_dist_three_tight` | [`TreeSelection.lean`](Papers/arxiv_2111_05780/TreeSelection.lean) |
| **Theorem 7** (`\label{2PBST-hardness}`, L407–416): NP-hardness and `< 2` metric inapproximability of $k$-PBST for $k \ge 2$ (from 3-EXACT COVER) | `metricPBSTDecision_npHard`, `P_eq_NP_of_metric_kPBST_approx` | [`DyerFrieze.lean`](Papers/arxiv_2111_05780/DyerFrieze.lean), [`HardnessPBST.lean`](Papers/arxiv_2111_05780/HardnessPBST.lean) |
| **Corollary 2** (`\label{2PBST-hardness-cor}`, L418–425): Non-metric inapproximability of $k$-PBST for any factor | `P_eq_NP_of_nonmetric_kPBST_approx` | [`HardnessPBST.lean`](Papers/arxiv_2111_05780/HardnessPBST.lean) |
| **Theorem 8** (`\label{PBST-thr}`, L438–441): Factor-$2$ ($k \in \{2, 3\}$) / factor-$3$ ($k \ge 4$) approximation for metric $k$-PBST (metric + TM polytime) | `exists_kPBST_approx_of_mst`, `exists_kPBST_approx`, `exists_polytime_kPBST_approx` | [`PartitionBST.lean`](Papers/arxiv_2111_05780/PartitionBST.lean), [`PolyTimePBST.lean`](Papers/arxiv_2111_05780/PolyTimePBST.lean) |
| **Theorem 9** (`\label{partitioning-thr}`, L449–530): Balanced tree partitioning (distance $\le 2$ for $k \in \{2, 3\}$, $\le 3$ for $k \ge 4$) + tightness for $k = 2, 3, \ge 4$ | `pbstApproxFactor`, `balanced_tree_partition`, `exists_tree_two_split`, `exists_tree_three_partition`, `exists_tree_cube_partition`, `tree_partition_two_tight`, `tree_partition_three_tight`, `tree_partition_ge_four_tight` | [`TreeTwoSplit.lean`](Papers/arxiv_2111_05780/TreeTwoSplit.lean), [`TreeThreePartition.lean`](Papers/arxiv_2111_05780/TreeThreePartition.lean), [`TreePartition.lean`](Papers/arxiv_2111_05780/TreePartition.lean) |
| **Section 1.2** (L125–143): Tree-cube Hamiltonicity (Sekanina) and bottleneck TSP extensions ($k$-DTSP, $2$-DTSP, $2$-GTSP, $k$-PTSP) | `isHamiltonian_graphPower_three_of_isTree`, `exists_tour_of_isTree_le_three_mul`, `exists_isTree_of_tour_le`, `exists_kDTSP_approx`, `exists_twoDTSP_approx`, `exists_twoGTSP_approx`, `exists_kPTSP_approx` | [`TreeCubeHamiltonian.lean`](Papers/arxiv_2111_05780/TreeCubeHamiltonian.lean), [`DisjointBST.lean`](Papers/arxiv_2111_05780/DisjointBST.lean), [`TreeSelection.lean`](Papers/arxiv_2111_05780/TreeSelection.lean), [`PartitionBST.lean`](Papers/arxiv_2111_05780/PartitionBST.lean) |
| **Non-degenerate ground witnesses** | `witness_konig_and_labeling`, `witness_kDBST_metric`, `witness_twoGBST_metric`, `witness_kPBST_metric`, `witness_listEquipartition_polytime`, `witness_encoded_twoGBST_polytime`, `witness_encoded_kDBST_polytime`, `witness_encoded_kPBST_polytime` | [`Witnesses.lean`](Papers/arxiv_2111_05780/Witnesses.lean) |

## Module Architecture

- **Core definitions & graph tools:** [`Defs.lean`](Papers/arxiv_2111_05780/Defs.lean), [`TreeCubeHamiltonian.lean`](Papers/arxiv_2111_05780/TreeCubeHamiltonian.lean)
- **Section 2 ($k$-DBST & König labeling):** [`KonigLabeling.lean`](Papers/arxiv_2111_05780/KonigLabeling.lean), [`DisjointBST.lean`](Papers/arxiv_2111_05780/DisjointBST.lean), [`PolyTimeDBSTSplit.lean`](Papers/arxiv_2111_05780/PolyTimeDBSTSplit.lean), [`PolyTimeDBST.lean`](Papers/arxiv_2111_05780/PolyTimeDBST.lean)
- **Section 3 ($2$-GBST):** [`Hardness2GBST.lean`](Papers/arxiv_2111_05780/Hardness2GBST.lean), [`TreeSelection.lean`](Papers/arxiv_2111_05780/TreeSelection.lean), [`PolyTime2GBSTPhase1.lean`](Papers/arxiv_2111_05780/PolyTime2GBSTPhase1.lean), [`PolyTime2GBST.lean`](Papers/arxiv_2111_05780/PolyTime2GBST.lean)
- **Section 4 ($k$-PBST & balanced tree partitioning):** [`DyerFrieze.lean`](Papers/arxiv_2111_05780/DyerFrieze.lean), [`HardnessPBST.lean`](Papers/arxiv_2111_05780/HardnessPBST.lean), [`TreeTwoSplit.lean`](Papers/arxiv_2111_05780/TreeTwoSplit.lean), [`TreeThreePartition.lean`](Papers/arxiv_2111_05780/TreeThreePartition.lean), [`TreePartition.lean`](Papers/arxiv_2111_05780/TreePartition.lean), [`PartitionBST.lean`](Papers/arxiv_2111_05780/PartitionBST.lean)
- **Polynomial-time Turing-machine graph & $k$-PBST primitives:** [`PolyTimeBFS.lean`](Papers/arxiv_2111_05780/PolyTimeBFS.lean), [`PolyTimeMST.lean`](Papers/arxiv_2111_05780/PolyTimeMST.lean), [`PolyTimeTreeOps.lean`](Papers/arxiv_2111_05780/PolyTimeTreeOps.lean), [`PolyTimePBSTSplit.lean`](Papers/arxiv_2111_05780/PolyTimePBSTSplit.lean), [`PolyTimePBSTTwoSplit.lean`](Papers/arxiv_2111_05780/PolyTimePBSTTwoSplit.lean), [`PolyTimePBSTSekanina.lean`](Papers/arxiv_2111_05780/PolyTimePBSTSekanina.lean), [`PolyTimePBSTThreeHelpers.lean`](Papers/arxiv_2111_05780/PolyTimePBSTThreeHelpers.lean), [`PolyTimePBSTThreeB2.lean`](Papers/arxiv_2111_05780/PolyTimePBSTThreeB2.lean), [`PolyTimePBSTThreeB3.lean`](Papers/arxiv_2111_05780/PolyTimePBSTThreeB3.lean), [`PolyTimePBSTThreeSplit.lean`](Papers/arxiv_2111_05780/PolyTimePBSTThreeSplit.lean), [`PolyTimePBST.lean`](Papers/arxiv_2111_05780/PolyTimePBST.lean)
- **Joint non-vacuity witnesses:** [`Witnesses.lean`](Papers/arxiv_2111_05780/Witnesses.lean)

## Upstream Dependencies Reused

- **Mathlib:** `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsHamiltonian`, `SimpleGraph.dist`, `SimpleGraph.edist`, `PseudoMetricSpace`, `Finset`, `Equiv.Perm`, Hall's marriage theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`).
- **Cslib / CslibFrontier:**
  - `SimpleGraph.IsMST` (`CslibFrontier.Combinatorics.SimpleGraph.MST`)
  - `Turing.MultiTapeTM.ComputableInPolyTime` and combinators (`PolyTime.List`, `PolyTime.Nat`, `PolyTime.Membership`, `PolyTime.Sort`)
  - `Cslib.Complexity.P`, `Cslib.Complexity.NP`, `Cslib.Complexity.NPHard`
  - `Cslib.Complexity.ThreeSAT`, `ThreeSAT.npComplete`, `Cslib.Complexity.ThreeExactCover`, `ThreeExactCover.npComplete`
  - `Cslib.Complexity.KCenter.IsInstance`, `Cslib.Complexity.KCenter.encDistMatrix`, `Cslib.Complexity.TSP.dist`, `Cslib.Complexity.TSP.finDist`
  - `CslibFrontier.Combinatorics.Graph.BipartiteMatching.hopcroftKarp`, `HopcroftKarp.computableInPolyTime_hopcroftKarp`, `HopcroftKarp.hopcroftKarp_isMaximumMatching`

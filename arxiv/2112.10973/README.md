# Minimizing Congestion for Balanced Dominators (`arXiv:2112.10973`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Minimizing Congestion for Balanced Dominators*
- **Author(s)**: Yosuke Mizutani, Annie Staker, Blair D. Sullivan
- **Copyright**: \copyrightyear{2022}
- **Source**: https://arxiv.org/abs/2112.10973 (`arXiv:2112.10973v2`); DOI: https://doi.org/10.1145/3534678.3539371
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all theoretical definitions, structural theorems, greedy and flow-based
algorithms, ILP/QP formulations, NP-hardness reductions, and fixed-parameter tractability results
of *Minimizing Congestion for Balanced Dominators* (`arXiv:2112.10973`) in Lean 4 under
`namespace Papers.arxiv_2112_10973`. Every theorem is proved unconditionally under standard
Lean axioms, with one verified source discrepancy in `thm:prop-cong-bound` (requiring no isolated
vertices) documented with both a counterexample and a sharp repair below.

## Formalization Notes

- **Theorem `thm:prop-cong-bound` (`main.tex:488-502`,
  `arXiv:2112.10973`)**: The paper states $\mathrm{mac}(G) \le (\overline{d} + 1)/2$ for every
  graph $G$, arguing that the complement $\overline{D} = V \setminus D$ of a minimal dominating set
  $D$ is also dominating. When $G$ has an isolated vertex $v$, every dominating set must contain
  $v$, so $V \setminus D$ is not dominating and the bound fails: on $G = K_2 \sqcup K_1$ (three
  vertices, one edge, $\overline{d} = 2/3$), every dominating set contains the isolated vertex and
  at least one endpoint of the edge, yielding $\mathrm{mac}(G) = 1 > 5/6 = (\overline{d} + 1)/2$.
  - **Counterexample (standard Lean axioms):**
    `Papers.arxiv_2112_10973.mac_le_avgDegree_counterexample` (`SparseDomSet.lean`) constructs
    $K_2 \sqcup K_1$ on `Fin 3` and proves `¬ (mac G 1 ≤ (avgDegree G + 1) / 2)`.
  - **Sharp repair:** Adding the hypothesis `∀ v : V, 0 < G.degree v` (no isolated vertices)
    restores Ore's complement-of-minimal-dominating-set property
    (`Papers.arxiv_2112_10973.isDominatingSet_compl_of_minimal`) and yields
    `Papers.arxiv_2112_10973.mac_le_avgDegree_add_one_div_two`.
- **Unconditional NP-hardness of Dominating Set on regular graphs (`main.tex:437-445`)**: Rather
  than axiomatizing the cited NP-hardness of Dominating Set on regular graphs, `Regularization.lean`
  proves `Papers.arxiv_2112_10973.RegularDominatingSet_npHard` directly via a polynomial-time
  reduction from `Cslib.Complexity.DominatingSet` (`Cslib.Complexity.DominatingSet_npHard`), which
  then feeds into `Papers.arxiv_2112_10973.MCDSRadiusOne_npHard` and
  `Papers.arxiv_2112_10973.MCDS_npHard`.
- **Complexity encodings and operation counting**: All NP-hardness and FPT theorems
  (`MCDSHardness.lean`, `BNPHardnessX3C.lean`, `BNPHardnessSAT.lean`, `BNPFPT.lean`) are proved
  over explicit binary encodings in `Cslib.Complexity` (`NPHard`, `PolyTimeReducible`, `FPT`,
  `Turing.MultiTapeTM.ComputableInPolyTime`). The explicit graph algorithms `\AlgPrtWeight`,
  `solveSBA`, and `\AlgPrtLayer` are paired with an explicit elementary-operation counter `Costed`
  (`Defs.lean`) witnessing the stated $O(n + m)$ and $O(|L|n^3)$ step bounds.
- **Landmark self-assignment in `\AlgPrtQP` (`main.tex:965-987`)**: `IsPrtQPFeasible`
  (`PrtWeightAndQP.lean`) includes `∀ u ∈ L, x u u = 1`, matching the standing convention that
  every landmark belongs to its own piece (`main.tex:618, 631, 969, 986-987`).

## Statement-to-Declaration Mapping

All declarations below live in `namespace Papers.arxiv_2112_10973`.

| Source item (`main.tex`) | Module | Lean declaration(s) |
| :--- | :--- | :--- |
| Def. (`393-399`): $r$-congestion, average $r$-congestion, $\mathrm{mac}^r(G)$ | `Defs.lean` | `rCongestion`, `totalRCongestion`, `avgRCongestion`, `minTotalRCongestion`, `mac` |
| Lemma `lem:prop-avgcong` (`404-407`) | `SparseDomSet.lean` | `totalRCongestion_eq_sum_closedBall`, `avgRCongestion_eq_sum_closedBall` |
| $G^r$ equivalence (`427-429`) | `Defs.lean`, `SparseDomSet.lean` | `graphPower`, `isRDominatingSet_iff_graphPower`, `mac_graphPower` |
| Theorem `thm:hardness-mac` (`432-445`) | `Regularization.lean`, `MCDSHardness.lean` | `RegularDominatingSet_npHard`, `MCDSRadiusOne_npHard`, `MCDS_npHard` |
| Perfect code characterization (`447-448`) | `Defs.lean`, `SparseDomSet.lean` | `IsRPerfectCode`, `one_le_mac`, `exists_isRPerfectCode_iff_mac_eq_one` |
| Theorem `thm:prop-pce` (`465-478`) | `SparseDomSet.lean` | `CanEditToPerfectCode`, `pce`, `pce_nat_bounds`, `pce_le_and_le_two_mul_pce` |
| Theorem `thm:prop-cong-bound` (`488-502`) | `SparseDomSet.lean` | `mac_le_avgDegree_counterexample`, `isDominatingSet_compl_of_minimal`, `mac_le_avgDegree_add_one_div_two` |
| Theorem `thm:dom-degree-unbounded` (`537-549`) | `GreedyDomSet.lean` | `IsAlgDegreeTrace`, `bicliqueWithLeaves`, `algDegree_bicliqueWithLeaves_gap`, `algDegree_does_not_approximate` |
| Theorem `thm:approx-ratio-greedy` (`556-559`) | `GreedyDomSet.lean` | `IsAlgRatioTrace`, `algRatio`, `algRatioTrace_approx_harmonic`, `algRatio_correct_and_harmonic`, `algRatioTrace_approx_sqrt_pow`, `algRatio_approx_sqrt_pow` |
| ILP `\AlgMDS` and `\AlgMAC` (`576-595`) | `SparseDomSet.lean` | `IsDomILPFeasible`, `ilpSupport`, `isDomILPFeasible_iff`, `ilpMAC_objective_eq_totalRCongestion` |
| Def. (`626-632`): Neighborhood partitioning & `BNP` (`645-650`) | `Defs.lean`, `BNPProblem.lean` | `IsLandmarkSet`, `distToLandmarks`, `IsNeighborhoodPartition`, `pieceSquareSum`, `pieceVariance`, `IsOptimalBNP`, `BNP` |
| Theorem `thm:min-var-square-relation` (`659-662`) | `CompactKernel.lean` | `pieceVariance_eq_pieceSquareSum_div`, `pieceVariance_le_iff_pieceSquareSum_le`, `isOptimalBNP_iff_min_pieceSquareSum` |
| Theorem `thm:hardness-bnp` (`669-672`) | `BNPHardnessX3C.lean`, `BNPHardnessSAT.lean` | `BNP_npHard`, `BNPMaxDistEqTwo_npHard`, `BNPTwoLandmarks_npHard`, `bnp_npHard_suite` |
| Lemma (`688-717`): `BNP` NP-hard for $\max_v d(v,L) \le 2$ ($= 2$) | `BNPHardnessX3C.lean` | `x3cToBNP`, `x3cToBNP_maxDist`, `x3cToBNP_mem_iff`, `BNPMaxDistEqTwo_npHard`, `BNPMaxDistLeTwo_npHard` |
| Lemma (`722-759`): `BNP` NP-hard for $\lvert L \rvert = 2$ | `BNPHardnessSAT.lean` | `satToBNP`, `satToBNP_card_landmarks`, `satToBNP_mem_iff`, `BNPTwoLandmarks_npHard` |
| Theorem `thm:runtime-bnp` (`769-775`) | `MinCostFlowBNP.lean`, `PrtLayer.lean` | `SBAInstance`, `sbaNetwork`, `solveSBA`, `solveSBA_valid`, `solveSBA_optimal`, `solveSBA_steps_le`, `bnp_polytime_of_dist_le_one` |
| Def. `def:nbr-knl` (`804-808`): Neighborhood kernel | `Defs.lean` | `neighborhoodKernelAdj`, `isNeighborhoodPartition_iff_kernelInNeighbor` |
| Def. `def:compact-nbr-knl` (`822-847`): Compact neighborhood kernel | `CompactKernel.lean` | `CompactNeighborhoodKernel`, `compactKernel_eq_canonical`, `compactKernel_inDegree_le_maxDegree`, `isNeighborhoodPartition_iff_compactKernel`, `card_validNeighborhoodPartitions_le_pow` |
| Theorem (`861-877`): `\AlgPrtWeight` validity & $O(n+m)$ time | `PrtWeightAndQP.lean` | `prtWeight`, `prtWeight_isNeighborhoodPartition`, `prtWeight_steps_le` |
| Theorem `thm:prt-layer-analysis` (`890-914`) | `PrtLayer.lean` | `prtLayer`, `prtLayer_isNeighborhoodPartition`, `prtLayer_steps_le`, `prtLayer_optimal_of_dist_le_one`, `prtLayer_analysis_of_isDominatingSet` |
| Theorem `thm:bnp-fpt` (`926-944`) | `BNPBFSHelpers.lean`, `BNPFPT.lean` | `BNPBoundedDeg`, `bnpEquidistantCount`, `BNPBoundedDeg_mem_FPT` |
| Branch-and-bound lower bound (`951-956`) | `PrtWeightAndQP.lean` | `partialPartition_squareSum_lower_bound` |
| QP `\AlgPrtQP` (`971-987`) | `PrtWeightAndQP.lean` | `IsPrtQPFeasible`, `prtQPObjective`, `isPrtQPFeasible_of_isNeighborhoodPartition`, `exists_isNeighborhoodPartition_of_isPrtQPFeasible` |
| Joint non-vacuity witnesses | `Witnesses.lean` | `cycle4_joint_nonvacuous`, `path4_perfectCode_nonvacuous`, `sba_joint_nonvacuous`, `decisionProblems_nonvacuous` |

## Upstream Declarations Reused

- **`CslibFrontier`**: `SimpleGraph.IsDominatingSet`, `SimpleGraph.isDominatingSet_iff`
  (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet`);
  `SimpleGraph.edist_*` (`CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric`);
  `Cslib.Algorithms.Lean.SetCover.greedy` (`CslibFrontier.Algorithms.Lean.SetCover.Greedy`);
  harmonic-number bounds (`CslibFrontier.Foundations.NumberTheory.Harmonic`).
- **`Cslib`**: `Cslib.Complexity.Graph`, `Cslib.Complexity.DominatingSet`,
  `Cslib.Complexity.DominatingSet_npHard`, `Cslib.Complexity.ThreeExactCover`,
  `Cslib.Complexity.ThreeExactCover_npHard`, `Cslib.Complexity.SAT`,
  `Cslib.Complexity.CookLevin.SAT_npHard`, `Cslib.Complexity.NPHard`,
  `Cslib.Complexity.PolyTimeReducible`, `Cslib.Complexity.FPT`,
  `Cslib.Complexity.DecidableInExpTime.of_exhaustiveSearch`,
  `Cslib.Complexity.DecidableInExpTime.mem_FPT`, and
  `Turing.MultiTapeTM.ComputableInPolyTime.*`.
- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.Walk`, `SimpleGraph.edist`, `SimpleGraph.degree`,
  `Finset`, `Fintype`, `Nat.sInf`, and `harmonic`.

## Modules

- `Papers/arxiv_2112_10973.lean`: top-level umbrella re-exporting all submodules.
- `Papers/arxiv_2112_10973/Defs.lean`: core graph, congestion, landmark, partition, and `Costed` definitions.
- `Papers/arxiv_2112_10973/SparseDomSet.lean`: Section 3 structural results, `PCE` bounds, `thm:prop-cong-bound` counterexample and repair, and ILP formulations.
- `Papers/arxiv_2112_10973/GreedyDomSet.lean`: `\AlgDegree` inapproximability and `\AlgRatio` harmonic/`O(√(Δ^r))` approximation.
- `Papers/arxiv_2112_10973/Regularization.lean`: NP-hardness of Dominating Set on regular graphs.
- `Papers/arxiv_2112_10973/MCDSHardness.lean`: NP-hardness of `MCDS`.
- `Papers/arxiv_2112_10973/CompactKernel.lean`: variance–square-sum equivalence and compact neighborhood kernels.
- `Papers/arxiv_2112_10973/PrtWeightAndQP.lean`: `\AlgPrtWeight`, branch-and-bound lower bound, and `\AlgPrtQP`.
- `Papers/arxiv_2112_10973/MinCostFlowBNP.lean`: `SBA` min-cost flow reduction and exact `O(|L| n^3)` solver.
- `Papers/arxiv_2112_10973/PrtLayer.lean`: `\AlgPrtLayer` validity, runtime, and optimality for `max_v d(v, L) ≤ 1`.
- `Papers/arxiv_2112_10973/BNPProblem.lean`: binary encodings and decision problems for `BNP`.
- `Papers/arxiv_2112_10973/BNPHardnessX3C.lean`: NP-hardness of `BNP` with `max_v d(v, L) = 2` (and `≤ 2`) from `X3C`.
- `Papers/arxiv_2112_10973/BNPHardnessSAT.lean`: NP-hardness of `BNP` with `|L| = 2` from `SAT`.
- `Papers/arxiv_2112_10973/BNPBFSHelpers.lean`: polynomial-time BFS, kernel verification, and equidistant-vertex enumeration.
- `Papers/arxiv_2112_10973/BNPFPT.lean`: FPT membership of `BNP` on bounded-degree graphs parameterized by equidistant vertices.
- `Papers/arxiv_2112_10973/Witnesses.lean`: concrete non-degenerate joint-hypothesis non-vacuity witnesses.

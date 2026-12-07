# Proving Exact Values for the $2$-Limited Broadcast Domination Number on Grid Graphs (`arXiv:2110.08943`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aaron Slobodin, Gary MacGillivray, and Wendy Myrvold, *"Proving exact values for the $2$-limited broadcast domination number on grid graphs"*, `arXiv:2110.08943`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or external hypotheses.

## Formalization Notes

Aaron Slobodin, Gary MacGillivray, and Wendy Myrvold, *"Proving exact values for the $2$-limited broadcast domination number on grid graphs"*, `arXiv:2110.08943` (*Discrete Mathematics & Theoretical Computer Science*, vol. 25:2, 2023, `dmtcs:11478`, DOI: `10.46298/dmtcs.11478`).

None.

## Source & Attribution

- **Title**: *Proving exact values for the $2$-limited broadcast domination number on grid graphs*
- **Author(s)**: Aaron Slobodin, Gary MacGillivray, Wendy Myrvold
- **Copyright**: Copyright © 2021 Aaron Slobodin, Gary MacGillivray, Wendy Myrvold (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.08943 (`arXiv:2110.08943v4`); DOI: https://doi.org/10.46298/dmtcs.11478; Discrete Mathematics & Theoretical Computer Science, vol. 25:2, Graph Theory (November 22, 2023) dmtcs:11478
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All compiled definitions, integer linear programming characterizations, observations, algorithms, worked examples, lemmas, theorems, and corollaries in `computational_paper.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General broadcast domination foundations (`PaperLib.Combinatorics.Domination.Broadcast`, `PaperLib.Combinatorics.Domination.BroadcastPacking`)**:
   - $k$-limited and unrestricted broadcasts on `SimpleGraph V`, broadcast hearing (`SimpleGraph.BroadcastHears`), subset and global domination (`SimpleGraph.BroadcastDominates`, `SimpleGraph.IsDominatingBroadcast`, `SimpleGraph.IsLimitedDominatingBroadcast`), broadcast range (`SimpleGraph.broadcastRange`), broadcast cost (`SimpleGraph.broadcastCost`), and the $k$-limited and unrestricted broadcast domination numbers $\gamma_{b,k}(G)$ (`SimpleGraph.limitedBroadcastDomNum`) and $\gamma_b(G)$ (`SimpleGraph.broadcastDomNum`).
   - Equivalence with classical domination at $k = 1$, stabilization at $k \ge \mathrm{ediam}(G)$ and $k = |V|$, isomorphism invariance, and Cartesian product (`boxProd`) commutativity and spanning-subgraph factor antitonicity.
   - Induced sub-broadcasts $f|_X$ (`SimpleGraph.broadcastInduce`), pointwise joins $f \oplus g$ (`SimpleGraph.broadcastSup`), masked differences $f \ominus g$ (`SimpleGraph.broadcastMaskSub`), exact cost decomposition, residual subset domination, and range-optimality of induced sub-broadcasts.
   - Equivalence between $\gamma_{b,k}(G)$ ($k \ge 1$) and the zero--one integer linear program (`SimpleGraph.limitedBroadcastDomNum_eq_sInf_ilp`), plus the $2$-packing normal form for optimal $2$-limited dominating broadcasts (`SimpleGraph.exists_optimal_isLimitedDominatingBroadcast_two_packing`) and its $14$-vertex tree sharpness witness (`SimpleGraph.doubleSpiderGraph`).

2. **Section 3 backtracking pruning and inductive lower-bound framework (`Papers.arxiv_2110_08943`)**:
   - `Defs.lean`: residue functions (`cycleFourRes`, `pathCycleFourUpperRes`, `pathFourCycleRes`, `pathFourPathRes`), transfer-automaton data structures, and cyclic window embeddings and pushforwards (`gridColSet`, `gridCoreCols`, `gridInnerCols`, `stripEmbed`, `stripPush`).
   - `WindowPruning.lean`: interior column domination (`GridDoesNotDominate`, `not_gridDoesNotDominate_of_dominating`, `limitedBroadcastDomNum_strip_sub_twelve_le`), forbidden broadcast structures (`GridForbiddenBroadcast`, `exists_optimal_not_gridForbiddenBroadcast`), and sub-broadcast range optimality (`GridHasBroadcast`, `not_gridHasBroadcast_lt_of_optimal`).
   - `ColumnContraction.lean` & `InductiveCheck.lean`: stepwise bound increments $m_i$ (`boundStepMax`, `coe_nat_eq_boundStepMax_iff_int`), range-column sorting (`sortedRangeCols`), nearest-undeleted cyclic column contraction (`contractCycleBroadcast_dominates_sdiff`), Algorithm 1 and Lemma 3.1 (`GridInductiveArgument`, `le_limitedBroadcastDomNum_of_gridInductiveArgument`), and the worked five-row window verification (`pathGraph_five_window_inductiveArgument`).
   - `NecessarySubcases.lean` & `LowerBoundAlgorithm.lean`: forced boundary extensions and exhaustive subcase checks (`gridNecessaryExt`, `GridNecessaryBroadcast`, `GridAllSubcases`), Algorithm 2 and Theorem 3.3 (`GridProvedLowerBound`, `le_limitedBroadcastDomNum_of_gridProvedLowerBound`), and a non-vacuous certified instantiation on $C_3 \mathbin{\square} C_n$ (`cycleGraph_three_div_three_le_limitedBroadcastDomNum`).

3. **Constructive upper bounds and Section 4 exact / periodic formulas (`Papers.arxiv_2110_08943`)**:
   - `PeriodicTilings.lean` & `UpperBounds.lean`: constructive periodic path-tiling and cyclic-splicing broadcast engines proving all twelve upper bounds cited in Example 2.2 and Section 4 directly under standard Lean axioms.
   - `ColumnMoves.lean` & `TransferAutomaton.lean`: kernel-verified transfer-automaton potential and modular slack-congruence lower-bound engines (`automaton_cost_mul_ge`, `exists_automaton_slack_congr`) over symmetry-canonicalized four-column sliding windows.
   - `SmallTorusProducts.lean`: exact values and bounds for $\gamma_{b,2}(C_3 \mathbin{\square} C_n) = \lceil 2n / 3 \rceil$ ($n \ge 3$), $\gamma_{b,2}(P_m \mathbin{\square} C_3) = \lceil 2m / 3 \rceil$ ($m \ge 3$), $\gamma_{b,2}(C_4 \mathbin{\square} C_n)$ ($n \ge 4$), $\gamma_{b,2}(P_m \mathbin{\square} C_4)$ ($m \ge 3$), $\gamma_{b,2}(C_5 \mathbin{\square} C_n) = n$ ($n \ge 5$), and $m \le \gamma_{b,2}(P_m \mathbin{\square} C_5) \le m + 1$ ($m \ge 3$).
   - `SixRowTorus.lean`: exact values and bounds for $\gamma_{b,2}(C_6 \mathbin{\square} C_n)$ ($n \ge 6$) and $\gamma_{b,2}(P_m \mathbin{\square} C_6)$ ($m \ge 3$).
   - `PathCycleProducts.lean`: exact values and periodic optimality for $\gamma_{b,2}(P_4 \mathbin{\square} C_n)$ ($n \ge 3$), $\gamma_{b,2}(P_4 \mathbin{\square} P_n)$ ($n \ge 4$), $\gamma_{b,2}(P_5 \mathbin{\square} C_n) = n + (n \bmod 2)$ ($n \ge 3$), and $\gamma_{b,2}(P_5 \mathbin{\square} P_n)$ ($n \ge 5$).

Note on Section 5 (Future Work): the open problems in Section 5 and the unproved announcement remark on $C_8 \mathbin{\square} C_n$ (deferred by the authors to a separate paper) are outside the proved results of `arXiv:2110.08943`; the empirical runtime summary counts in Tables 1--4, 6, and 8 record the C++ / Gurobi execution trace rather than separate mathematical propositions.

# Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large Metropolitan Network

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, exact branch-price-and-cut formulation, and iterated tabu search metaheuristic from Subramanyam, Cokyasar, Larson, and Stinson (`arXiv:2112.12769v2`).

## Formalization Notes

Source: Anirudh Subramanyam, Taner Cokyasar, Jeffrey Larson, and Monique Stinson, *Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large Metropolitan Network* (`arXiv:2112.12769v2`, `content.tex`).

### 1. Path-Level Triangle Inequality in Proposition 1 (Section 4.2, lines 331–374)

- **Source location**: `content.tex`, Section 4.1 (line 215) and Section 4.2 (Proposition 1, lines 331–374).
- **Note**: Section 4.1 (line 215) states the triangle inequality only for triples of directed arcs:
  $$d_{ij} + d_{jk} \ge d_{ik} \quad \text{for all } (i, j), (j, k), (i, k) \in \mathcal{A}.$$
  In the proof of Proposition 1 (line 373), the argument invokes $\delta_\pi \le \delta_p$ for an arbitrary path $\pi$ contained in the transitive closure $\mathcal{C}_p$ of an elementary route $p \in \mathcal{R}$. When the underlying digraph $\mathcal{G} = (\mathcal{V}, \mathcal{A})$ is incomplete ($\mathcal{A} \subsetneq \mathcal{A}_{\text{complete}}$), an arc $(v_i, v_j) \in \mathcal{C}_p$ can shortcut two or more intermediate vertices $v_{i+1}, \dots, v_{j-1}$ along $p$ even when intermediate chords $(v_i, v_{i+2}), \dots$ are absent from $\mathcal{A}$. Consequently, the three-arc triangle inequality does not imply the path-level triangle inequality $\delta_\pi \le \delta_p$, and the infeasible path elimination constraint (2e) can exclude the image of a feasible REEVRP solution (rendering (2) and its LP relaxation infeasible).
- **Counterexample**: [`Papers/arxiv_2112_12769/Prop1Counterexample.lean`](Papers/arxiv_2112_12769/Prop1Counterexample.lean) constructs an explicit well-formed sparse directed acyclic instance `prop1CounterexNetwork` on $n = 6$ customers (`Fin 8`) that satisfies the three-arc triangle inequality (`prop1CounterexNetwork_hasArcTriangleIneq`), fails the path-level triangle inequality along `[3, 4, 5, 7]` (`3 < 5 = d_{3,7}`, `prop1CounterexNetwork_not_hasPathTriangleIneq`), admits a feasible two-vehicle REEVRP solution (`prop1Counterex_isReevrpSolution`), and admits no LP-feasible or IP-feasible solution to (2) for any choice of `ng`-sets (`prop1Counterex_not_exists_setPartLPFeasible`, `prop1Counterex_not_exists_setPartFeasible`).
- **Formalized statement**: In [`Papers/arxiv_2112_12769/SetPartitioningEquiv.lean`](Papers/arxiv_2112_12769/SetPartitioningEquiv.lean), Proposition 1 (`setPartLamOfSolution_isSetPartFeasible`) is proved under the path-level triangle inequality `ReevrpNetwork.HasPathTriangleIneq`, together with corollaries (`setPartLamOfSolution_isSetPartFeasible_of_eq_complete` and `setPartLamOfSolution_isSetPartFeasible_of_le_shortestPathDist`) showing that the three-arc triangle inequality suffices whenever $\mathcal{G}$ is complete or arc distances are bounded above by shortest-path distances (as in the Section 6.1 POLARIS network construction).

## Source & Attribution

- **Title**: *Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large Metropolitan Network*
- **Author(s)**: Anirudh Subramanyam, Taner Cokyasar, Jeffrey Larson, Monique Stinson
- **Copyright**: Copyright © 2021 Anirudh Subramanyam, Taner Cokyasar, Jeffrey Larson, Monique Stinson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12769 (`arXiv:2112.12769v2`, submitted 2021-12-23); DOI: https://doi.org/10.1016/j.trc.2022.103830
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in this formalization are proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical scope**: Covers the full mathematical development in Sections 4–6 of `content.tex`:
  - Section 4.1: directed network formulation, vehicle types, path accumulations ($\eta_p, \delta_p, \tau_p$), nonlinear piecewise-linear REEV/CV path cost (1), route feasibility `(C1)`–`(C3)`, solution feasibility `(D1)`–`(D2)`, optimal objective attainment, and comparative-static monotonicity.
  - Section 4.2: extended vehicle subtypes $\mathcal{K}^+ = \{k_e, k_g, k_c\}$, `ng`-sets and `ng`-elementarity `(C1')`, backward-looking forbidden sets $F_p$, path transitive closures $\mathcal{C}_p$, the set-partitioning integer program (2) with infeasible path elimination constraints (2e), LP relaxation lower bounds, and Propositions 1 and 2 establishing exact formulation equivalence (with the standing path-triangle-inequality clarification documented in `## Formalization Notes`).
  - Section 4.3: SPPRC pricing arc costs and reduced costs, robustness of cuts under pricing duals, Lagrangian pricing dual lower bounds, disposable vs. weak dominance in labeling dynamic programming (including a counterexample showing strict distance dominance fails under the nondisposable lower distance limit), path-growing IPEC separation, validity of rounded capacity inequalities, validity and strict LP strengthening of (4), reduced-cost route elimination, and integrality of primary/secondary branching variables.
  - Section 5: semi-feasible schedules, penalized merit function (5) and exact penalty thresholds, constant-time incremental route evaluation, intra- and inter-route 1-0 relocate, 1-1 exchange, and 2-opt neighborhood operators with $O(n^2)$ size bound, sequential restricted-candidate-list construction heuristic, average-cost-per-load / route-proximity perturbation, tabu search with aspiration criterion, and Algorithm 1 iterated tabu search metaheuristic.
  - Section 6: pure-BEV big-$M$ threshold specialization, analytical per-mile energy cost formulas and Chicago baseline parameters, and multi-run optimality gap and deviation metrics.
- **Empirical boundary**: Empirical solver wall-clock timings, CPLEX/VRPSolver computational runs, and POLARIS/Chicago GIS map simulations in Section 6 are empirical case-study measurements outside mathematical theorem scope.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2112_12769.lean`](Papers/arxiv_2112_12769/) | Top-level umbrella re-exporting all modules in `namespace Papers.arxiv_2112_12769` |
| [`Network.lean`](Papers/arxiv_2112_12769/Network.lean) | Directed network carrier, well-formedness, path accumulations, triangle inequalities, shortest-path metric bridge, and Chicago baseline calibration |
| [`Routes.lean`](Papers/arxiv_2112_12769/Routes.lean) | Depot paths, elementary routes, incidence counts, exact flow conservation, nonlinear path costs, feasible solutions, and optimal attainment |
| [`NgRoutes.lean`](Papers/arxiv_2112_12769/NgRoutes.lean) | `ng`-sets, backward-looking forbidden sets, `(C1')` `ng`-elementarity, path transitive closures, and set-partitioning IP/LP models |
| [`SetPartitioningEquiv.lean`](Papers/arxiv_2112_12769/SetPartitioningEquiv.lean) | Propositions 1 and 2 establishing exact REEVRP / set-partitioning equivalence and pure-BEV big-$M$ specialization |
| [`Prop1Counterexample.lean`](Papers/arxiv_2112_12769/Prop1Counterexample.lean) | Sparse `n = 6` counterexample showing three-arc triangle inequality alone is insufficient for Proposition 1 |
| [`BpcPricing.lean`](Papers/arxiv_2112_12769/BpcPricing.lean) | SPPRC pricing arc costs, dual multipliers, Lagrangian dual lower bounds, and disposable vs. weak dominance rules |
| [`BpcCutsBranching.lean`](Papers/arxiv_2112_12769/BpcCutsBranching.lean) | IPEC path-growing separation, rounded capacity cuts, strengthening inequality (4), route elimination, and branching variables |
| [`PenalizedEval.lean`](Papers/arxiv_2112_12769/PenalizedEval.lean) | Semi-feasible schedules, penalized merit function, exact penalty thresholds, and $O(1)$ incremental route evaluation |
| [`TabuMoves.lean`](Papers/arxiv_2112_12769/TabuMoves.lean) | Six elementary VRP move operators (1-0 relocate, 1-1 exchange, 2-opt; intra/inter) and quadratic neighborhood bound |
| [`ConstructionPerturb.lean`](Papers/arxiv_2112_12769/ConstructionPerturb.lean) | Sequential RCL greedy construction heuristic and average-cost-per-load / route-proximity perturbation |
| [`TabuMetaheuristic.lean`](Papers/arxiv_2112_12769/TabuMetaheuristic.lean) | Tabu search with aspiration, Algorithm 1 iterated tabu search, VND/GVNS bridges, and multi-run gap metrics |

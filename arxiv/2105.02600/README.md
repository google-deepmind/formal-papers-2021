# Optimal Subgraph on Disturbed Network (`arXiv:2105.02600v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, mixed-integer linear programming (MILP) reformulation, feasible/optimal solution correspondence, and line-threshold scenario analysis in *Optimal Subgraph on Disturbed Network* (`arXiv:2105.02600v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled source `main.tex` in `arXiv:2105.02600v1`. Compiling Lean counterexamples on the concrete 6-stop, 3-centroid network `exampleNetwork` and OSDNP instance `exampleProblem` (`Scenario.lean`) are provided in [`Errata.lean`](Papers/arxiv_2105_02600/Errata.lean).

### 1. Subscript Typo in `TWT_V` (`main.tex`, Section 3, line 108)

- **Source statement**: After defining `Opt_V(u_1, u_2)` in Eq. (2) (line 104), line 108 defines the total weighted traveling time of the full network `PTN` as
  $$TWT_V = \sum_{(u_1, u_2) \in U^2} OD[u_1][u_2] Opt_{V_{sol}}(u_1, u_2).$$
- **Note**: The right-hand side evaluates `Opt_{V_{sol}}` rather than `Opt_V`. On `exampleNetwork` with `V_{sol} = \{0\}`, `TWT_{V_{sol}} = 400` whereas the full-network total weighted traveling time is `TWT_V = 360` (`erratum_twt_full_vs_subset` in `Errata.lean`).
- **Formalization**: `TransitNetwork.exactTotalWeightedTimeFull` (`Problem.lean`) sums `OD[u_1][u_2] * Opt_V(u_1, u_2)`.

### 2. Sign Reversal in Total Weighted Delay (`main.tex`, Section 3, line 114)

- **Source statement**: Line 114 states `TWT_V \leq TWT_{V_{sol}}` and writes the non-negative total weighted delay induced by choosing `V_{sol}` as `TWT_V - TWT_{V_{sol}} \geq 0`.
- **Note**: Since `TWT_V \leq TWT_{V_{sol}}`, the difference `TWT_V - TWT_{V_{sol}}` is non-positive (`-40 < 0` on `exampleNetwork` with `V_{sol} = \{0\}`; `erratum_delay_sign_reversal` in `Errata.lean`). The non-negative delay is `TWT_{V_{sol}} - TWT_V \geq 0`.
- **Formalization**: `TransitNetwork.exactTotalWeightedTimeFull_le` and `TransitNetwork.totalWeightedTimeFull_le` (`Problem.lean`) prove `TWT_V ≤ TWT_{V_{sol}}`.

### 3. Domain of Minimum in Assumption Eq. (3) (`main.tex`, Section 3, line 127)

- **Source statement**: Eq. (3) writes
  $$Opt_{V_{sol}}(u_1, u_2) = \min_{(v_1, v_2) \in V^2} d(u_1, v_1) + PC[acc(u_1)][acc(u_2)] + d(u_2, v_2),$$
  followed on line 135 by Eq. (4):
  $$Opt_{V_{sol}}(u_1, u_2) = d_{acc}^{V_{sol}}(u_1) + d_{acc}^{V_{sol}}(u_2) + PC[acc(u_1)][acc(u_2)].$$
- **Note**: Taking the minimum in Eq. (3) over `(v_1, v_2) \in V^2` rather than `(v_1, v_2) \in V_{sol}^2` yields `d_{acc}(u_1) + d_{acc}(u_2) + PC[acc(u_1)][acc(u_2)]` (`7` for `(u_1, u_2) = (1, 2)` on `exampleNetwork`), which disagrees with Eq. (4) (`11` when `V_{sol} = \{0\}`; `erratum_assumption_full_domain` in `Errata.lean`).
- **Formalization**: `TransitNetwork.optTravelTime` (`Problem.lean`) follows Eq. (4), and `TransitNetwork.optTravelTime_eq_inf'_product` proves its equality with the minimum over `(v_1, v_2) \in V_{sol}^2`.

### 4. Missing Binary Upper Bound `x(v) \leq 1` in Program `(P)` (`main.tex`, Section 4, line 180)

- **Source statement**: Program `(P)` specifies the domain of the stop-selection vector `x` as `x \in {\Z^+}^{n_t}` without an explicit upper bound `x(v) \leq 1`, whereas the proof of the equivalence theorem (lines 230 and 259) defines `V_{sol} = \{v \in V \mid x(v) = 1\}` and treats `x` as a `0/1` indicator vector.
- **Note**: Without `x(v) \leq 1`, setting `x(v) = 2` on a stop `v \in D_u^k` with `d(u, v) = M` makes `d(u, v) + (1 - x(v))M = 0` in constraint `(2)`, yielding a solution satisfying `d_{acc}^x \geq 0` (`M = 4`, `x = (0, 0, 0, 2, 0, 0)`, `d_{acc}^x = (0, 0, 0)` on `exampleProblem`; `erratum_unbounded_integer_x` in `Errata.lean`) and breaking the one-to-one correspondence with stop subsets `V_{sol} \subseteq V`.
- **Formalization**: `SubgraphProblem.IsProgramFeasible` (`MILP.lean`) enforces `∀ v : V, x v ≤ 1`, under which `SubgraphProblem.feasibleSubgraphEquivProgram` and `SubgraphProblem.optimalSubgraphEquivProgram` (`Correspondence.lean`) establish exact bijections.

### 5. Missing Intersection with Line `l` in `p_{ros}^{V^*_{sol}}(l)` (`main.tex`, Section 5.2, line 391)

- **Source statement**: For a bus line `l = \{s_1, \dots, s_{|l|}\}` and an optimal solution `V^*_{sol}`, line 391 defines the percentage of remaining open stops on line `l` as `p_{ros}^{V^*_{sol}}(l) = \frac{|V^*_{sol}|}{|l|}`.
- **Note**: The numerator omits the intersection with `l` (`|V^*_{sol} \cap l|`). Whenever `|V^*_{sol}| > |l|` (for example `V^*_{sol} = \{0, 1, 2\}` and `l = \{0, 3\}`), `|V^*_{sol}| / |l| = 3/2 > 1` rather than the fraction `|V^*_{sol} \cap l| / |l| = 1/2 \in [0, 1]` (`erratum_line_open_fraction_numerator` in `Errata.lean`).
- **Formalization**: `SubgraphProblem.remainingOpenFraction` (`Scenario.lean`) defines `p_{ros}^{V^*_{sol}}(l)` as `|V^*_{sol} \cap l| / |l|` (and `0` when `l = \emptyset`), satisfying `0 ≤ remainingOpenFraction vStar l ≤ 1`.

### 6. Big-`M'` Ordering Hypothesis `M ≤ M'` in Linearization (`main.tex`, Section 4, line 199)

- **Source statement**: In the proof of the MILP linearization Proposition (Section 4, line 199), the source asks only that `M'` be an upper bound on `d(\hat{u}, v)` while suggesting `M' = M` as an instance.
- **Note**: When `y_v = 0` and `y_{v^*} = 1` (`v^* \neq v`), the linearized lower bound `X_{\hat{u},v} - M'(1 - y_v) - \sum_{v' \neq v} M' y_{v'} \leq d_{acc}^x(\hat{u})` simplifies to `d(\hat{u}, v) + (1 - x(v))M - 2M' \leq d_{acc}^x(\hat{u})`. Since `X_{\hat{u},v}` can reach `d(\hat{u}, v) + M` when `x(v) = 0`, choosing `M' < M` can violate this inequality even when `d(\hat{u}, v) \leq M'`.
- **Formalization**: `SubgraphProblem.proposition_linearization_iff` (`MILP.lean`) explicitly includes `hM' : M ≤ M'` alongside `hM : ∀ u v, I.net.accessTime u v ≤ M`.

## Source & Attribution

- **Title**: *Optimal Subgraph on Disturbed Network*
- **Author(s)**: Matthieu Guillot, El-Houssaine Aghezzaf, Nour-Eddin El Faouzi, Angelo Furno
- **Copyright**: Copyright © 2021 Matthieu Guillot, El-Houssaine Aghezzaf, Nour-Eddin El Faouzi, Angelo Furno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02600 (`arXiv:2105.02600v1`); arXiv cs.DM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary of Results

All mathematical definitions, propositions, equivalence theorems, and structural properties in Sections 3, 4, and 5.2 of `arXiv:2105.02600v1` are formalized and machine-checked under standard Lean axioms:

1. **Problem Formulation (Section 3, `Problem.lean`)**: Formalizes the public transportation graph `PTN = (V, E_t)` (`SimpleGraph V`), complete bipartite urban access graph `UN = (U ∪ V, E_u)` (`completeBipartiteGraph U V`), minimum access times `d_{acc}(u)` and `d_{acc}^{V_{sol}}(u)`, nearest stops `acc(u)`, exact and access-simplified itinerary travel times `Opt_{V_{sol}}(u_1, u_2)`, monotonicity of total weighted traveling time `TWT_V ≤ TWT_{V_{sol}}`, feasibility constraints `A)`–`C)`, finiteness of `\mathcal{V_F}`, and existence of an optimal subgraph whenever `\mathcal{V_F}` is nonempty.
2. **MILP Linearization (Section 4, `MILP.lean`)**: Formalizes the candidate stop sets `D_u^k`, the mathematical program `(P)`, and the big-`M'` binary-variable linearization proposition (`SubgraphProblem.proposition_linearization_iff`), and embeds the linearized constraint system explicitly into `Optimization.milpFeasibleSet` (`SubgraphProblem.linearized_iff_mem_milpFeasibleSet`).
3. **OSDNP–MILP Bijections (Section 4, `Correspondence.lean`)**: Constructs explicit equivalences (`Equiv`) between feasible stop subsets of OSDNP and feasible solutions of `(P)` (`SubgraphProblem.feasibleSubgraphEquivProgram`, Theorem part `i)`) and between optimal solutions of OSDNP and optimal solutions of `(P)` (`SubgraphProblem.optimalSubgraphEquivProgram`, Theorem part `ii)`), via the exact objective relation `TWT_{V_{sol}} = programObjective(d_{acc}^{V_{sol}}) + baseTransitTime`.
4. **Operational Line-Threshold Scenarios & Benchmarks (Section 5.2 & Figures 1–4, `Scenario.lean`)**: Formalizes open-stop line fractions `p_{ros}^{V^*_{sol}}(l)`, threshold line partitions `(L_k^t, L_d^t)`, scenario stop subsets `V_{\mathcal{S}}`, access slacks `uf(u)`, and violated centroid sets `UF_{\mathcal{S}}`, proving emptiness of `UF_{\mathcal{S}}` for `t ≤ 0`, monotonicity of `|L_d^t|` and `|UF_{\mathcal{S}}|` in `t`, and preservation of centroids served by stops outside `L`, alongside a concrete 6-stop, 3-centroid network witness.

Empirical CPLEX solver experiments and numerical tables on the Lyon transit dataset in Section 5.1–5.2 (`main.tex` lines 285–386 and 402–440) are empirical computations rather than mathematical theorems and are not reproduced as external solver runs.

## Module Structure

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3 | [`Problem.lean`](Papers/arxiv_2105_02600/Problem.lean) | `TransitNetwork`, `SubgraphProblem`, `IsFeasibleSubgraph`, `IsOptimalSubgraph`, `exactTotalWeightedTimeFull_le`, `totalWeightedTimeFull_le`, `exists_isOptimalSubgraph_of_nonempty` |
| Section 4 (Proposition) | [`MILP.lean`](Papers/arxiv_2105_02600/MILP.lean) | `admissibleStops`, `programObjective`, `IsProgramFeasible`, `IsProgramOptimal`, `IsLinearizedFeasible`, `proposition_linearization_iff`, `linearized_iff_mem_milpFeasibleSet` |
| Section 4 (Theorem `i)`–`ii)`) | [`Correspondence.lean`](Papers/arxiv_2105_02600/Correspondence.lean) | `stopIndicator`, `supportStops`, `feasibleSubgraphEquivProgram`, `baseTransitTime`, `totalWeightedTime_eq_programObjective_add`, `optimalSubgraphEquivProgram`, `exists_isProgramOptimal_of_nonempty` |
| Section 5.2 & Figs. 1–4 | [`Scenario.lean`](Papers/arxiv_2105_02600/Scenario.lean) | `remainingOpenFraction`, `keptLines`, `deletedLines`, `scenarioStops`, `accessSlack`, `unfeasibleCentroids`, `unfeasibleCentroids_mono`, `exampleNetwork`, `exampleProblem_isFeasibleSubgraph` |
| Source discrepancy counterexamples | [`Errata.lean`](Papers/arxiv_2105_02600/Errata.lean) | `erratum_twt_full_vs_subset`, `erratum_delay_sign_reversal`, `erratum_assumption_full_domain`, `erratum_unbounded_integer_x`, `erratum_line_open_fraction_numerator` |

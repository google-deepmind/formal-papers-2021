# Formalization of *A Modified Adaptive Genetic Algorithm for Multi-product Multi-period Inventory Routing Problem* (`arXiv:2104.09031v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records three mathematical formulation discrepancies identified while formalizing
Meysam Mahjoob, Seyed Sajjad Fazeli, Soodabeh Milanlouei, and Leyla Sadat Tavassoli, *A Modified
Adaptive Genetic Algorithm for Multi-product Multi-period Inventory Routing Problem*
(`arXiv:2104.09031v2`, `Manuscript.tex`). Each item cites the exact
compiled LaTeX location, exhibits a compiling Lean 4 counterexample satisfying all standing
assumptions of the paper, and points to the amended theorem proved in `Papers/arxiv_2104_09031/`.

---

### 1. Domain Quantifier $\forall i \in \bar{I}$ and Zero-Delivery Customer Subtours in Constraints (5)–(6)

- **Compiled source location (`arXiv:2104.09031v2`)**: `Manuscript.tex`, Section 2.2–2.3, line 231
  ($\bar{I} = I \cup \{w_0\}$), line 261 (``), lines 262–263 (``), and
  line 268 (*"The sub-tour in any feasible solution is eliminated by constraint (\ref{Cons5})."*).
- **Note**:
  1. **All-node quantifier $\forall i \in \bar{I}$ vs. customer set $\forall i \in I$**:
     Constraint (``) requires
     $$\sum_{j \in \bar{I}} \alpha^p y_{j, i, t}^{v, p} - \sum_{k \in \bar{I}} \alpha^p y_{i, k, t}^{v, p} \ge 0 \qquad \forall i \in \bar{I},\; t \in T,\; v \in V,\; p \in P,$$
     including the supplier node $w_0 \in \bar{I}$. Because the sum of net inflows
     $\sum_{i \in \bar{I}} (\sum_{j \in \bar{I}} y_{j, i, t}^{v, p} - \sum_{k \in \bar{I}} y_{i, k, t}^{v, p})$
     over the entire closed vertex set $\bar{I}$ vanishes identically by double-sum reindexing,
     pointwise nonnegativity across all $i \in \bar{I}$ with $\alpha^p > 0$ forces zero net
     delivery at every customer in every period. Whenever cumulative customer demand exceeds
     initial customer inventory (in particular under zero initial customer inventory and positive
     demands, as in Section 3.1.2), the literal system `(2)–(9)` (`IsLiteralFeasibleMILP`) admits
     no feasible solution. Similarly, writing $\forall i \in \bar{I}$ in (``)
     references supplier variables $r_{w_0, t}^p$ and $d_{w_0, t}^p$ not introduced in Section 2.2
     and forces total horizon demand across $\bar{I}$ to be bounded by initial stock, contrary to
     Section 2.1's standing assumption that product availability at the supplier is unrestricted.
  2. **Zero-delivery customer subtours under repaired (``) on $I$**:
     When (``) and (``) are restricted to customers $i \in I$, constraint
     (``) guarantees that every vehicle route component delivering a strictly positive
     quantity of product to some customer connects to the supplier $w_0$ (the Gavish–Graves
     single-commodity subtour-elimination mechanism). However, (``) on $I$ does not by
     itself exclude a disconnected customer cycle $C \subseteq I$ carrying zero commodity load
     ($y = 0$), for example on a second vehicle during a period in which the customers on $C$ draw
     from previously delivered inventory.
- **Lean counterexamples (`ModelFormulation.lean`)**:
  - `Papers.arxiv_2104_09031.netVehicleDelivery_eq_zero_of_isAllNodeFlowNonneg`,
    `Papers.arxiv_2104_09031.not_exists_isLiteralFeasibleMILP_of_initInventory_lt_sum_demand`, and
    `Papers.arxiv_2104_09031.not_exists_isLiteralFeasibleMILP_explanatoryExample` (proving infeasibility
    of literal `(2)–(9)` on the well-posed 4-customer, 2-product, 4-period, 2-vehicle benchmark
    `explanatoryExampleInst` from Section 3.1.2).
  - `Papers.arxiv_2104_09031.sum_allNode_endInventory_eq` and
    `Papers.arxiv_2104_09031.sum_allNode_demand_le_initInventory_of_nonneg`.
  - `Papers.arxiv_2104_09031.exists_customer_subtour_isNonSplitFeasibleMILP_explanatoryExample`
    (constructing a non-split feasible solution on `explanatoryExampleInst` containing a
    zero-load 2-customer cycle disjoint from $w_0$).
- **Amended statements (`Defs.lean`, `ModelFormulation.lean`, `ScheduleDecoder.lean`)**:
  - `Papers.arxiv_2104_09031.IsCustomerFlowNonneg`, `Papers.arxiv_2104_09031.IsInventoryBalanced`, and
    `Papers.arxiv_2104_09031.IsFeasibleMILP` scope (``) and (``) to $i \in I$,
    inhabited on `explanatoryExampleInst` by
    `Papers.arxiv_2104_09031.exists_isNonSplitFeasibleMILP_explanatoryExampleInst`.
  - `Papers.arxiv_2104_09031.reachable_from_supplier_of_pos_netVehicleDelivery` and
    `Papers.arxiv_2104_09031.reachable_to_supplier_of_reachable_from_supplier` prove that every customer
    receiving positive delivery on vehicle $v$ in period $t$ lies on a directed active-arc walk
    from and back to $w_0$.
  - `Papers.arxiv_2104_09031.pruneUnreachableRoutes_isFeasibleMILP`,
    `Papers.arxiv_2104_09031.mmirpObjective_pruneUnreachableRoutes_lt`, and
    `Papers.arxiv_2104_09031.reachable_from_supplier_of_isMin_mmirpObjective` prove that pruning
    depot-unreachable components preserves MILP (and non-split) feasibility and strictly lowers
    `mmirpObjective` whenever any pruned arc has positive travel cost, so every global minimizer
    under positive off-diagonal travel costs is subtour-free.

---

### 2. Per-Vehicle Out-Degree Bound vs. Non-Split Customer Visits in Constraint (2)

- **Compiled source location (`arXiv:2104.09031v2`)**: `Manuscript.tex`, Section 2.3, line 258
  (``) and line 268 (*"Constraints (\ref{Cons2}) ensure that each customer is visited
  at most once in every period."*), together with Section 3.1.2, line 310 (*"Split delivery should
  be avoided."*).
- **Note**: Constraint (``) states
  $$\sum_{j \in \bar{I}} x_{i, j, t}^v \le 1 \qquad \forall i \in \bar{I},\; t \in T,\; v \in V,$$
  which bounds the outgoing degree of node $i$ separately for each vehicle $v \in V$. When the
  heterogeneous fleet contains $|V| \ge 2$ vehicles, distinct vehicles $v_1 \ne v_2$ may both visit
  the same customer $i \in I$ in the same period $t$ while satisfying (``), producing
  a split delivery. Enforcing at most one visit per customer per period across the fleet (while
  still allowing multiple vehicles to dispatch from the supplier $w_0$) requires summing over
  $v \in V$ at customer nodes: $\sum_{v \in V} \sum_{j \in \bar{I}} x_{i, j, t}^v \le 1$ for all
  $i \in I$ and $t \in T$.
- **Lean counterexample (`ModelFormulation.lean`)**:
  - `Papers.arxiv_2104_09031.exists_split_visit_isFeasibleMILP_explanatoryExample` constructs a feasible
    solution of `IsFeasibleMILP explanatoryExampleInst` on the 4-customer, 2-vehicle benchmark in
    which both vehicles visit customer `0` in period `0`
    ($\sum_{v} \sum_{w} x_{v, 0, \mathrm{some}\,0, w} = 2 > 1$).
- **Amended statements (`Defs.lean`, `ModelFormulation.lean`, `ScheduleDecoder.lean`)**:
  - `Papers.arxiv_2104_09031.IsNonSplitRouted` and `Papers.arxiv_2104_09031.IsNonSplitFeasibleMILP` impose the
    fleet-wide customer visit bound $\sum_{v \in V} \sum_{w \in \bar{I}} x_{v, t, \mathrm{some}\,i, w} \le 1$,
    under which `Papers.arxiv_2104_09031.subsingleton_activeVehicle_customer_of_isNonSplitRouted` proves
    at most one vehicle visits each customer per period and
    `Papers.arxiv_2104_09031.isNonSplitFeasibleMILP_decodedMMIRPSolution` proves that every admissible
    chromosome-and-tour schedule lifts to `IsNonSplitFeasibleMILP`.

---

### 3. Threshold Sign and Mutation-Rate Update Variable in Algorithm 2 (`AGO`)

- **Compiled source location (`arXiv:2104.09031v2`)**: `Manuscript.tex`, Section 3.1.6,
  Algorithm 2 (``), lines 362–368 (adapting Mak, Wong, and Wang, 2000).
- **Note**: Algorithm 2 writes
  - `if` $\bar{F}_{pr}^k / \bar{F}_{of}^k - 1 \ge 0.1$:
    $mr^{k+1} \gets cr^k + 0.005$, $cr^{k+1} \gets cr^k + 0.05$;
  - `elif` $\bar{F}_{pr}^k / \bar{F}_{of}^k - 1 \le 0.1$:
    $mr^{k+1} \gets cr^k - 0.005$, $cr^{k+1} \gets cr^k - 0.05$;
  - `else`:
    $mr^{k+1} \gets cr^k$, $cr^{k+1} \gets cr^k$.

  Two typographical discrepancies appear in these update rules:
  1. Because `elif` compares against $+0.1$ rather than $-0.1$, totality of the linear order on
     $\mathbb{R}$ implies that every pair of parent and offspring average fitness values enters one
     of the first two branches, rendering the `else` branch unreachable and decreasing operator
     rates even when offspring strictly improve upon parents by up to $10\%$ (e.g.
     $\bar{F}_{pr}^k = 105$, $\bar{F}_{of}^k = 100$).
  2. All three `mr^{k+1}` assignments add $\pm 0.005$ (or $0$) to the crossover rate $cr^k$ rather
     than the current mutation rate $mr^k$, discarding $mr^k$ and setting $mr^{k+1}$ near the high
     crossover rate despite Section 3.1.5's requirement (line 346) of a low mutation probability.
- **Lean counterexamples (`GeneticOperators.lean`)**:
  - `Papers.arxiv_2104_09031.literalAGOStep_dichotomy` and
    `Papers.arxiv_2104_09031.literalAGOStep_default_ne_else` (unreachability of the `else` branch).
  - `Papers.arxiv_2104_09031.literalAGOStep_decreases_cr_on_strict_improvement` (rate reduction on
    strictly improving positive population averages `105` vs. `100`).
  - `Papers.arxiv_2104_09031.literalAGOStep_independent_of_mr` and
    `Papers.arxiv_2104_09031.literalAGOStep_mr_jump` (independence from $mr^k$ and jump from
    `mr = 0.02, cr = 0.80` to `mr' > 0.79`).
- **Amended statements (`GeneticOperators.lean`)**:
  - `Papers.arxiv_2104_09031.repairedAGOStep` and `Papers.arxiv_2104_09031.clampedAGOStep` replace the `elif`
    threshold by $-0.1$ and update $mr^{k+1}$ from $mr^k$, establishing three inhabited regimes
    (`Papers.arxiv_2104_09031.repairedAGOStep_branches_achieved`), monotonicity with respect to offspring
    cost improvement (`Papers.arxiv_2104_09031.repairedAGOStep_mono_offspring`), constant $1\!:\!10$
    step-ratio conservation (`Papers.arxiv_2104_09031.repairedAGOStep_ratio_conserved`), and `[0, 1]`
    invariance along multi-generation trajectories (`Papers.arxiv_2104_09031.mem_Icc_agoTrajectory`).

## Source & Attribution

- **Title**: *A Modified Adaptive Genetic Algorithm for Multi-product Multi-period Inventory Routing Problem*
- **Authors**: Meysam Mahjoob, Seyed Sajjad Fazeli, Soodabeh Milanlouei, and Leyla Sadat Tavassoli
- **Source**: https://arxiv.org/abs/2104.09031 (`arXiv:2104.09031v2`, submitted 2021-04-18)
- **Copyright**: Copyright © 2021 Meysam Mahjoob, Seyed Sajjad Fazeli, Soodabeh Milanlouei, and Leyla Sadat Tavassoli, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0`, the original work is licensed "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications & Adaptation**: These Lean 4 modules (`Papers/arxiv_2104_09031.lean` and `Papers/arxiv_2104_09031/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the `arXiv:2104.09031v2` LaTeX manuscript (`Manuscript.tex`).
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement, approval, or sponsorship by the original authors or licensors.

---

## Scope and Formalized Content

Every declaration in `Papers.arxiv_2104_09031` is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, megatheorems, or conditional
conjecture hypotheses.

- **Formalized mathematical content**:
  - **Section 2 (``, ``)**: Multi-product multi-period inventory
    routing problem (MMIRP) network with heterogeneous vehicles, deterministic multi-period
    demands, product unit weights, customer storage limits, mixed-integer linear programming
    objective (``) and constraints (``–``), linear-programming
    relaxation lower bounds, Gavish–Graves commodity-flow subtour connectivity, and optimality-based
    elimination of zero-delivery subtours.
  - **Sections 3.1.1–3.1.2**: Binary $|I| \times |T|$ chromosome matrix representation,
    order-up-to-next-delivery shipment and inventory decoder, Fubini equivalence between the MILP
    holding objective and the Section 3.1.2 waiting-period cost formula, storage-violation delivery
    insertion repair, constructive lifting of feasible chromosomes and single-period vehicle tours
    to non-split feasible MILP solutions, and exact verification of the Section 3.1.2 explanatory
    shipment (`25`, `64`, total `89`) and inventory-cost (`114`) calculations.
  - **Sections 3.1.3–3.1.6 (``, ``, ``,
    ``)**: Algorithm 1 complementary-cost roulette-wheel selection probability mass
    function and Lebesgue interval partition on $(0, 1]$, row and column matrix crossover and swap
    mutation operators with feasibility-preservation properties, and Algorithm 2 adaptive operator
    rate updates.
  - **Sections 4, 4.1 & 4.2 (``, ``)**: Unique minimax optimality of
    the depot $(10, 10)$ on the $[0, 20]^2$ benchmark grid, Table 1's 32-configuration /
    96-instance parameter suite, exact multiplicative and dominance identities for the
    `Difficulty`, `Closeness`, and `Saving` metrics, paired Student's $t$-test confidence-interval
    and $p$-value duality on `ProbabilityTheory.studentTTwoSidedPValue` and
    `ProbabilityTheory.studentTCritical` (`TauCeti.Probability.studentTMeasure`), and analytical
    verification that the two-sided Student-$t$ $p$-value at $\nu = 95$ and $t = -9.52$ lies in
    $(1.7 \times 10^{-15}, 1.8 \times 10^{-15})$ (hence $< 0.05$).
- **Outside formalization scope**: Implementation of the external Lin–Kernighan–Helsgaun (`LKH`)
  traveling-salesman heuristic referenced in Section 3.1.2 and empirical execution of the 96
  randomly generated benchmark instances in CPLEX 11.0 and MATLAB 2019a; the external figure and
  result-table graphics (`Network.jpg`, `Fig2-chromosomes.pdf`, `lkh.jpg`, `Crossover.jpg`,
  `mutatio.jpg`, `Tab3-1.pdf`, `Tab3-2.pdf`, `Objectives_fig.pdf`, `Closeness.pdf`, `Saving.pdf`)
  are not bundled in the staged LaTeX source archive.

---

## Section-to-Module Mapping

| Manuscript Section (`arXiv:2104.09031v2`) | Lean 4 Module | Key Contents (`namespace Papers.arxiv_2104_09031`) |
|:--- |:--- |:--- |
| Sections 2.1–2.3, 3.1.1–3.1.2, 3.1.6, Table 1 | `Papers.arxiv_2104_09031.Defs` | `MMIRPInstance`, `MMIRPSolution`, `mmirpObjective`, MILP/LP constraint predicates, `Chromosome`, `AGORates`, `BenchmarkConfig`, 4-customer benchmark `explanatoryExampleInst` |
| Section 2.3 (``, ``–``) | `Papers.arxiv_2104_09031.ModelFormulation` | Global commodity conservation, fleet capacity bounds, Gavish–Graves positive-delivery subtour connectivity, zero-delivery subtour pruning, non-split visit uniqueness, LP lower-bound transfer |
| Sections 3.1.1–3.1.2 | `Papers.arxiv_2104_09031.ScheduleDecoder` | `lastServicePeriod`, `decodedDelivery`, `decodedInventory`, Fubini holding-duration identity, `insertService` repair, `decodedMMIRPSolution` MILP lifting, explanatory example verification |
| Sections 3.1.3–3.1.6 (``, ``) | `Papers.arxiv_2104_09031.GeneticOperators` | `rouletteProb` / `roulettePMF`, `(0, 1]` Lebesgue sampling partition, `rowCrossover` / `colCrossover` / swap mutations, `literalAGOStep` vs. `repairedAGOStep` |
| Sections 4 & 4.1 (``, ``) | `Papers.arxiv_2104_09031.BenchmarkMetrics` | $[0, 20]^2$ minimax depot $(10, 10)$, Table 1 32-cell parameter family, `difficultyMetric` / `closenessMetric` / `savingMetric` algebraic and dominance identities |
| Section 4.2 | `Papers.arxiv_2104_09031.StatisticalAnalysis` | 5-run instance averaging, `pairedTStatistic`, `pairedConfidenceInterval` duality with `ProbabilityTheory.studentTTwoSidedPValue` and `ProbabilityTheory.studentTCritical`, analytical $p \in (1.7 \times 10^{-15}, 1.8 \times 10^{-15})$ proof at $\nu = 95, t = -9.52$ |

See `## Formalization Notes` for details on the three compiled-source statement
discrepancies and their repaired counterparts.

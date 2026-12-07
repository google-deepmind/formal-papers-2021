# Policies for the Dynamic Traveling Maintainer Problem with Alerts

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, stochastic decision process, heuristic and
reinforcement-learning policy classes, renewal-reward analysis, and finite-state MDP reductions from
*Policies for the Dynamic Traveling Maintainer Problem with Alerts* (`arXiv:2105.15119v2`, dated
2021-05-31), proved under standard Lean axioms inside `namespace Papers.arxiv_2105_15119`.

## Formalization Notes

The notes below record compiled statement and display discrepancies encountered while formalizing
Paulo da Costa, Peter Verleijsdonk, Simon Voorberg, Alp Akcay, Stella Kapodistria,
Willem van Jaarsveld, and Yingqian Zhang, *Policies for the Dynamic Traveling Maintainer Problem
with Alerts*, `arXiv:2105.15119v2` (the source archive, dated 2021-05-31), together
with their formal Lean 4 counterexamples and amended formulations inside
`namespace Papers.arxiv_2105_15119`.

### 1. Discount Factor Boundary $\gamma = 1$ in Appendix A, Theorem 1 (``)

- **Compiled location**: `appendix.tex`, lines 14–20 (``).
- **Note**: Theorem 1 states *"Let $\gamma \in [0, 1]$ be the discounting factor and
  $\tau \in \mathbb{N}$ be a maintenance deadline"* for the closed-form quotient of $J(\pi^{\mathbf{L}}(\tau))$
  (contrast Section 4.6, `problem.tex:101`, which assumes $\gamma \in [0, 1)$). At the right endpoint
  $\gamma = 1$, the single-cycle indicator events $\{T_m^{\mathrm{f}} \le \tau\}$ and
  $\{T_m^{\mathrm{f}} > \tau\}$ partition the probability space, so the denominator
  $1 - 1^{t_m^{\mathrm{CM}}} \mathbb{P}(T_m^{\mathrm{f}} \le \tau) - 1^{t_m^{\mathrm{PM}}} \mathbb{P}(T_m^{\mathrm{f}} > \tau)$
  vanishes identically (`0 / 0`), and the underlying infinite renewal reward series diverges whenever
  cycle costs are positive (moreover, the auxiliary geometric sum $(\gamma^t - 1) / (\gamma - 1)$ in
  $\bar{c}_m^{\mathrm{PM}}, \bar{c}_m^{\mathrm{CM}}$ has a removable singularity at $\gamma = 1$, as
  reflected in Footnote 1 of `solutions.tex:34` taking $\lim_{\gamma \to 1} (1 - \gamma) J(\tau)$).
- **Lean witness & repair** (`Papers/arxiv_2105_15119/TimeBasedMaintenance.lean`):
  - `tbmDenominator_one_eq_zero`: proves `tbmDenominator a 1 τ = 0` for every `AssetDegradation` and
    every `τ : ℕ`.
  - `not_summable_tbmTerm_at_one`: proves that on `twoAssetWitness.assets 0`, the infinite renewal
    series fails to converge at $\gamma = 1$ along every trajectory and deadline $\tau$.
  - `tbmDiscountedCost_eq_div` and `one_sub_tbmDiscountWeights_pos`: prove strict positivity of the
    denominator and the exact closed-form quotient on $0 \le \gamma < 1$, complemented by the
    vanishing-discount limit `tendsto_one_sub_mul_tbmDiscountedCost` as $\gamma \to 1^-$.

### 2. Unweighted Sufficient Conditions `(i)–(iv)` for Suboptimality of Voluntary Deadline Violations

- **Compiled location**: `solutions.tex`, Section 5.2, line 41.
- **Note**: Section 5.2 states that voluntary violations of deterministic maintenance
  deadlines are suboptimal in the constructed TMP whenever four time-homogeneous inequalities `(i)–(iv)`
  hold for all $m \in \mathcal{M}$. Conditions `(iii)` and `(iv)` compare an undiscounted single-machine
  penalty $\gamma \bar{c}_m^{\mathrm{CM}} - \bar{c}_m^{\mathrm{PM}}$ (or
  $c_m^{\mathrm{DT}} + (\gamma - 1)\bar{c}_m^{\mathrm{CM}}$) against the undiscounted sum
  $\sum_{m' \ne m} (1 - \gamma)\bar{c}_{m'}^{\mathrm{PM}}$, omitting the relative discount factor
  $\gamma^{d_m - 1}$ (or $\gamma^H$ on a bounded horizon $H$) when asset $m$'s deadline occurs much
  later than an earlier preventive maintenance action on asset $m'$.
- **Lean witness & repair** (`Papers/arxiv_2105_15119/TravelingMaintainer.lean`):
  - `exists_literalConditions_counterexample`: constructs a two-asset network with cost-ordered
    positive parameters and $\gamma = 4/5 \in (0, 1)$ satisfying all four printed conditions
    `LiteralConditionsIThroughIV`, together with a two-stop route and feasible schedules showing that
    voluntarily violating asset `1`'s deadline strictly lowers total discounted route cost
    ($22.336 < 22.8$) below every deadline-respecting feasible schedule.
  - `tmhOptimizeStarts_optimal_deadlineRespecting`, `suffix_delay_suboptimal_of_conditions`,
    `unit_suffix_delay_suboptimal_of_conditions`, and `tmhOptimizeStarts_global_optimal_of_weighted`:
    prove optimality among all deadline-respecting schedules unconditionally, suboptimality of suffix
    delays under `(i)–(iv)`, and global optimality over all feasible schedules under the horizon-weighted
    conditions `WeightedConditionsIThroughIV`.

### 3. Slack Sign, Preventive Margin, and Loop Boundary in Appendix B, Algorithm 2 (``)

- **Compiled location**: `appendix.tex`, lines 68–75 (``).
- **Note**: In `Optimize a schedule` (Algorithm 2), line 68 sets
  $\delta = \mathbf{t}_{\mathrm{opt}}^\sigma(2|\mathcal{M}_t|) - \tilde{T}_{\sigma(|\mathcal{M}_t|)}^{\mathrm{f}}$
  and line 74 sets $\delta = \min\{\delta, \mathbf{t}_{\mathrm{opt}}^\sigma(2i) - \tilde{T}_{\sigma(i)}^{\mathrm{f}}\}$
  after decrementing $i$. Because preventive maintenance requires starting at or before
  $\tilde{T}_m^{\mathrm{f}} - 1$ (`solutions.tex:39, 47`), available forward slack for an early
  preventive repair is $(\tilde{T}_{\sigma(i)}^{\mathrm{f}} - 1) - \mathbf{t}^\sigma(2i)$, whereas the
  printed difference has the opposite sign (nonpositive when early, positive only when already past the
  deadline, where adding $\delta > 0$ further delays corrective maintenance and strictly increases cost
  under `(ii)`), and line 74 evaluates index $2i = 0$ on the final iteration $i = 1 \mapsto 0$ of the
  1-indexed array $\{1, \dots, 2|\mathcal{M}_t| + 1\}$.
- **Lean witness & repair** (`Papers/arxiv_2105_15119/TravelingMaintainer.lean`):
  - `tmhLiteralOptimize_eq_self_of_lt`, `tmpScheduleCost_lt_tmhLiteralOptimize_of_late`, and
    `tmhLiteralOptimize_erratum_early_and_late`: formalize the literal recurrence `tmhLiteralOptimize`
    and exhibit early schedules left unimproved alongside late schedules whose cost strictly increases.
  - `tmhOptimizeStarts`, `isFeasibleSchedule_tmhOptimizeStarts`, and
    `isDeadlineRespecting_tmhOptimizeStarts`: formalize the intended backward slack-pushing pass with
    slack cap $(d_i - 1) - s_i$ and prove feasibility, deadline preservation, and schedule optimality.

### 4. Worst-Case Route Count $|\Sigma_{\mathcal{M}_t}| = |\mathcal{M}_t|!$ vs. $\mathcal{O}(2^M)$

- **Compiled location**: `solutions.tex`, Section 5.2, line 45.
- **Note**: Section 5.2 writes *"as $|\Sigma_{\mathcal{M}_t}| = |\mathcal{M}_t|!$,
  which in the worst case implies a run time of $\mathcal{O}(2^M)$"*. In the worst case
  $|\mathcal{M}_t| = M$, the permutation count $M!$ grows super-exponentially: it strictly exceeds
  $2^M$ for every $M \ge 4$, strictly exceeds $C \cdot 2^M$ for every constant $C$ and all
  $M \ge C + 4$, and therefore is not $\mathcal{O}(2^M)$ as $M \to \infty$.
- **Lean witnesses** (`Papers/arxiv_2105_15119/TravelingMaintainer.lean`):
  - `card_perm_gt_two_pow`: proves `2 ^ M < Fintype.card (Equiv.Perm (Fin M))` for all $M \ge 4$.
  - `mul_two_pow_lt_card_perm`, `forall_exists_mul_two_pow_lt_card_perm`, and
    `eventually_mul_two_pow_lt_card_perm`: prove `C * 2 ^ M < Fintype.card (Equiv.Perm (Fin M))`
    for all $M \ge C + 4$ and eventually along `Filter.atTop` for every real constant $c$.
  - `not_card_perm_isBigO_two_pow`: proves
    `¬ ((fun M : ℕ ↦ (Fintype.card (Equiv.Perm (Fin M)) : ℝ)) =O[Filter.atTop] (fun M : ℕ ↦ (2 : ℝ) ^ M))`.

### 5. Pre-Action vs. Post-Action Downtime Indicator in Equation (``)

- **Compiled location**: `problem.tex`, Section 4.4, lines 87–91
  (``).
- **Note**: The prose in Section 4.3 (`problem.tex:69`) and Section 4.4
  (`problem.tex:87`) states that initiating preventive maintenance advances $x_\ell$ to
  $x_\ell^{\mathrm{f}}$ in $h^u$ so the machine is down throughout its $t_\ell^{\mathrm{PM}}$ repair
  periods, matching $\bar{c}_m^{\mathrm{PM}} = c_m^{\mathrm{PM}} + c_m^{\mathrm{DT}} \sum_{i=0}^{t_m^{\mathrm{PM}}-1} \gamma^i$
  in Section 5.2 / Appendix A and the unit-duration ratio $(c^{\mathrm{CM}} + c^{\mathrm{DT}}) / (c^{\mathrm{PM}} + c^{\mathrm{DT}})$
  in Table 1 (`numresults.tex:53`). However, Equation (1) writes the pre-action indicator
  $\mathbf{1}_{\{x_m = x_m^{\mathrm{f}}\}}$, which omits downtime in the initiation period of PM
  (yielding only $t_\ell^{\mathrm{PM}} - 1$ downtime steps; for $t_\ell^{\mathrm{PM}} = 1$, zero
  downtime steps).
- **Lean comparison & repair** (`Papers/arxiv_2105_15119/Model.lean`):
  - Both `stepCostLiteral` (pre-action indicator) and `stepCost` (post-action `actionStep` indicator)
    are formalized; `stepCost_eq_stepCostLiteral_of_not_pm` proves they coincide outside PM initiation,
    `stepCost_pm_sub_stepCostLiteral` proves their exact $c_\ell^{\mathrm{DT}}$ difference at PM
    initiation (evaluated concretely in `stepCost_twoAssetWitness_eval`), and `tmpMachineCost_eq_step_sum`
    confirms post-action `stepCost` matches $\bar{c}_m^{\mathrm{PM}}$.

### 6. Next-State Action-Selection Argument in the Displayed DDQN Loss

- **Compiled location**: `solutions.tex`, Section 5.3.1, line 76.
- **Note**: The displayed one-step DDQN loss writes
  $q_{\bar{w}}(o_{t+1}, \arg\min_{u'} q_w(o_t, u'))$, evaluating the inner greedy action selection at
  $o_t$ rather than at the next state $o_{t+1}$ (whereas the $n$-step target in `solutions.tex:110`
  and Algorithm 3 line 113 in `appendix.tex` evaluate $\arg\min_{u'}$ at $o_{t+n}$). Because admissible
  actions depend on remaining busy time $\delta$, an action admissible at idle $o_t$ ($\delta = 0$) need
  not be admissible at busy $o_{t+1}$ ($\delta > 0$).
- **Lean witness & repair** (`Papers/arxiv_2105_15119/DistributionalRL.lean`):
  - `ddqn_literal_inadmissible_witness`: exhibits a reachable one-step transition $(s_t, s_{t+1})$ on
    `twoAssetWitness` where `.maintain` uniquely minimizes $q_w(o_t, \cdot)$ on $\mathcal{U}(o_t)$ yet
    `.maintain ∉ obsAdmissibleActions o_{t+1}`.
  - `ddqnLoss` and `ddqnGreedyAction`: evaluate greedy action selection on $\mathcal{U}(o_{t+1})$.

### 7. Summation Upper Bound in the Geometric Residual-Lifetime Display

- **Compiled location**: `numresults.tex`, Section 6.1, line 6.
- **Note**: For 1-based state indices $x_m^{\mathrm{h}} = 1$, $x_m^{\mathrm{a}} = 2$,
  and failed state $x_m^{\mathrm{f}}$, Section 6.1 writes
  $T_m^{\mathrm{f}} = \sum_{k=2}^{x_m^{\mathrm{f}}} \mathrm{Geo}(p_m^{\mathrm{a}}) \overset{\mathrm{d}}{=} x_m^{\mathrm{f}} - 2 + \mathrm{NegBin}(x_m^{\mathrm{f}} - 2, p_m^{\mathrm{a}})$.
  Transitions occur out of the $x_m^{\mathrm{f}} - 2$ non-failed alert states
  $\{2, \dots, x_m^{\mathrm{f}} - 1\}$, matching the right-hand side, whereas the printed upper index
  $k = x_m^{\mathrm{f}}$ includes one extra $\mathrm{Geo}(p_m^{\mathrm{a}})$ summand.
- **Lean witness & repair** (`Papers/arxiv_2105_15119/ExperimentalModels.lean`):
  - `assetQ1_residualLifetime_offByOne_witness`: proves that on `assetQ1` ($x_m^{\mathrm{f}} = 3$, one
    alert state), `residualLifetimePMF 1 = ENNReal.ofReal (3 / 10) ≠ 0`, whereas the 2-term sum
    $\sum_{k=2}^{3} \mathrm{Geo}(3/10)$ assigns probability `0` to `1`.
  - `finSumPNatPMF_geometricPNatPMF` and `residualLifetimePMF_eq_shiftedNegBin`: prove the exact
    shifted negative binomial identity for the `alertStates`-fold geometric sum.

### Minor Typographical Notes (Handled Directly in Definitions)

- In `problem.tex:62–65` (Section 4.3), the unchanged elapsed-time entries on the right-hand side of
  $h \xrightarrow{u} h^u$ are printed as $\hat{t}_k^u$ rather than $\hat{t}_k$; `actionStep` preserves
  unchanged `h.elapsed k` coordinates and resets `(actionStep h .maintain).elapsed h.loc = 0` under PM.
- In `numresults.tex:55` (Table 1, row `C2`), $(c^{\mathrm{CM}} + c^{\mathrm{DT}}) / (c^{\mathrm{PM}} + c^{\mathrm{DT}}) = (2 + 10) / (1 + 10) = 12 / 11 \approx 1.09$
  is rounded to `1` in the summary column (`costStructures_ordered_and_ratios` records exact `12 / 11`).

## Source & Attribution

- **Title**: *Policies for the Dynamic Traveling Maintainer Problem with Alerts*
- **Author(s)**: Paulo da Costa, Peter Verleijsdonk, Simon Voorberg, Alp Akcay, Stella Kapodistria, Willem van Jaarsveld, Yingqian Zhang
- **Copyright**: Copyright © 2021 Paulo da Costa, Peter Verleijsdonk, Simon Voorberg, Alp Akcay, Stella Kapodistria, Willem van Jaarsveld, Yingqian Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.15119 (`arXiv:2105.15119v2`, dated 2021-05-31); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content**:
  - **DTMPA sequential decision model (Sections 3–4)**: multi-state asset degradation with discrete
    renewal sojourn laws on $\mathbb{N}^+$, guarded hazard rates, finite-convolution laws of time to
    alert $T_m^{\mathrm{a}}$ and residual lifetime $T_m^{\mathrm{f}}$, phase censoring
    $\mathcal{N}_m \to \{\tilde{x}^{\mathrm{h}}, \tilde{x}^{\mathrm{a}}, \tilde{x}^{\mathrm{f}}\}$,
    ordered information levels $\mathbf{L}_0 < \mathbf{L}_1 < \mathbf{L}_2 < \mathbf{L}_3$, hidden
    and observable network state spaces, state-dependent admissible actions $\mathcal{U}(h)$,
    two-stage transition kernel $h \xrightarrow{u} h^u \to h'$, pre-action and post-action network
    costs, history-dependent randomized policies, Ionescu–Tulcea trajectory probability measures,
    infinite-horizon expected discounted cost $J(\pi)$, and Appendix A cycle-counting and
    elapsed-time supremum identities.
  - **Ranking heuristics (Section 5.1)**: failure-time `(F)`, travel-time `(T)`, and economic
    cost-savings `(C)` rankings, lexicographic multi-criterion selection, reactive and greedy
    $\mathbf{L}_1$ policies, admissibility, observable measurability, and failure-priority theorems.
  - **Traveling Maintainer Heuristic and $\tau$-TBM renewal theorem (Section 5.2, Appendices A–B)**:
    single-asset $\tau$-TBM renewal reward process, regenerative Bellman equation and closed-form
    discounted cost quotient (Theorem 1), vanishing-discount average-cost limit as $\gamma \to 1^-$,
    tight initial route schedules (Algorithm 1), backward slack optimization (Algorithm 2),
    deadline-respecting and horizon-weighted global schedule optimality, full permutation route
    selection with uniform random tie-breaking among longest-duration schedules, and the resulting
    $\mathbf{L}_2$ policy (`tmhPolicy`).
  - **Distributional reinforcement learning (Section 5.3, Appendices C & E)**: truncated $n$-step
    returns $C^{t:t+n}$, state-action value function $q^\pi(o, u)$ and one-step Bellman identity,
    DDQN loss, empirical mid-quantile mixture $z_\psi$, $n$QR-DDQN asymmetric Huber loss
    (`eq:qrddqn-nstep-loss`), global differentiability and coordinate gradients, convexity,
    small-$\kappa$ pinball convergence, $1$-Wasserstein mid-quantile optimality, Bellman target
    $\gamma$-contraction, injective $\mathbb{R}^{3M+2}$ feature encoding, continuous feedforward
    neural networks (`NeuralNetwork.AffineLayer`, `NeuralNetwork.relu`), Adam parameter updates
    (`Optimization.AdamParams`), and $\epsilon$-greedy $\mathbf{L}_0$ policies (Algorithm 3).
  - **Experimental MDP models & observability (Sections 6.1–6.4)**: finite-state $\mathbf{L}_3$ MDP
    reduction under geometric sojourn laws and bounded delays, upper-bidiagonal transition matrices
    `Q1`–`Q4`, cost structures `C1`–`C3`, benchmark asset networks, shifted negative binomial law of
    $T_m^{\mathrm{f}}$ bridged to `TauCeti.Probability.negativeBinomialMeasure`, $\mathbf{L}_0 =
    \mathbf{L}_3$ optimal cost equivalence on three-state `Q1` networks vs. strict phase censoring
    on `Q2`–`Q4`, and logarithmic truncation-horizon error bounds.
- **Empirical boundary**: Empirical Monte Carlo simulation tables, confidence intervals, state
  visitation histograms, and trained neural-network weights reported in Section 7 (`numresults.tex`,
  lines 75–342) are numerical simulation outputs rather than mathematical theorems and are outside
  deductive scope.
- **Statement discrepancies**: Minor boundary, discount-factor, and indexing discrepancies in the
  compiled preprint (together with formal counterexamples and amended theorems) are documented in
  `## Formalization Notes`.

## Module Map

| Module | Source Sections | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2105_15119.lean` | All | Top-level umbrella re-exporting all formalization modules. |
| `Papers/arxiv_2105_15119/Model.lean` | Sections 3, 4.1–4.4 | Degradation phases, information levels, `AssetDegradation`, hazard and lifetime laws, `MaintenanceNetwork`, `HiddenState`, `ObsState`, `MaintAction`, `stepPMF`, `stepCost`, and `twoAssetWitness`. |
| `Papers/arxiv_2105_15119/Trajectory.lean` | Sections 4.5–4.6, Appendix A (Defs. 1–2) | Joint hidden/observable trajectory kernel, `HistoryPolicy`, Ionescu–Tulcea `policyTrajMeasure`, `discountedPolicyCost`, truncation bounds, info-level dominance, and cycle/elapsed-time identities. |
| `Papers/arxiv_2105_15119/RankingHeuristics.lean` | Section 5.1 | `(F)`, `(T)`, `(C)` scores, lexicographic ranking orders, `reactivePolicy` and `greedyPolicy`, $\mathbf{L}_1$ admissibility, and structural comparisons. |
| `Papers/arxiv_2105_15119/ScheduleOptimization.lean` | Section 5.2, Appendix B (Algs. 1–2) | Combined PM/CM cycle costs, TMH deadlines, TMP schedule feasibility and cost, tight initial schedule (`tmhInitialStarts`), and literal vs. slack-repaired backward optimization (`tmhOptimizeStarts`). |
| `Papers/arxiv_2105_15119/TravelingMaintainer.lean` | Section 5.2, Appendix B (Alg. 2) | Schedule-optimality theorems, formalization notes counterexamples, joint-satisfiability witness, permutation route selection, uniform longest-duration tie-breaking (`tmhUniformTiedPermPMF`), and `tmhPolicy`. |
| `Papers/arxiv_2105_15119/TimeBasedMaintenance.lean` | Section 5.2, Section 6.4, Appendix A (Thm. 1) | $\tau$-TBM renewal process, Theorem 1 closed-form discounted cost, $\gamma = 1$ boundary witness, $\gamma \to 1^-$ average-cost limit, optimal $\tau^*$, and logarithmic horizon bound. |
| `Papers/arxiv_2105_15119/DistributionalRL.lean` | Section 5.3, Appendices C & E | Truncated $n$-step returns, $q^\pi$ Bellman equation, DDQN and $n$QR-DDQN quantile Huber losses, differentiability/convexity/Wasserstein optimality, $\mathbb{R}^{3M+2}$ neural network, Adam step, and Algorithm 3 $\epsilon$-greedy policy. |
| `Papers/arxiv_2105_15119/GeometricMDP.lean` | Section 6 | Elapsed-free `FiniteHiddenState` reduction and optimal stationary deterministic $\mathbf{L}_3$ policy theorem under geometric sojourn laws. |
| `Papers/arxiv_2105_15119/ExperimentalModels.lean` | Sections 6.1–6.3 | Matrices `Q1`–`Q4`, cost structures `C1`–`C3`, benchmark networks, shifted negative binomial convolution law (`negativeBinomialMeasure`), and `Q1` $\mathbf{L}_0 = \mathbf{L}_3$ optimality equivalence. |

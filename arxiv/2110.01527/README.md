# A Markov Process Approach to Untangling Intention Versus Execution in Tennis

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, Bellman equations, rollout policies, and
point-win absorption theorems of:

> Timothy C. Y. Chan, Douglas S. Fearing, Craig Fernandes, and Stephanie Kovalchik, *"A Markov
> process approach to untangling intention versus execution in tennis"*, `arXiv:2110.01527v1`
> (`math.OC`, 2021).

All formalized definitions, lemmas, and theorems live inside `namespace Papers.arxiv_2110_01527`
and hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external `megatheorem` axioms or unproved conjecture hypotheses.

## Formalization Notes

Source: Timothy C. Y. Chan, Douglas S. Fearing, Craig Fernandes, and Stephanie Kovalchik, *"A
Markov process approach to untangling intention versus execution in tennis"*, `arXiv:2110.01527v1`
(`main.tex`).

### 1. Chronological vs. Backward Epoch Indexing in $n$-Step Rollout Policies (Section 4.2.2, `main.tex` lines 482–492)

- **Compiled statement**: For $n \ge 1$, Equation (6) (``, `main.tex`
  lines 482–485) defines the decision rule $d^n$ as a one-step maximizer against
  $V_\varepsilon^{\pi_\varepsilon^{n-1}}$:
  $$d^n(s) \in \arg\max_{a \in A} \left\{\sum_{s' \in S} P_\varepsilon(s' \mid s, a)\left(r(s, a, s') + V_\varepsilon^{\pi_\varepsilon^{n-1}}(s')\right)\right\}, \quad \forall s \in S.$$
  Lines 487–492 then write the $n$-step policy tuple in forward index order as
  $\pi_\varepsilon^n = (d^1, d^2, \ldots, d^n, \hat d, \hat d, \ldots)$ while stating in Equation
  (7) (``) that its value function satisfies
  $$V_\varepsilon^{\pi_\varepsilon^n}(s) = \max_{a \in A} \left\{\sum_{s' \in S} P_\varepsilon(s' \mid s, a)\left(r(s, a, s') + V_\varepsilon^{\pi_\varepsilon^{n-1}}(s')\right)\right\}, \quad \forall s \in S.$$
- **Mathematical note**: For $n = 1$, both indexings coincide as $(d^1, \hat d, \hat d, \ldots)$
  (`chronologicalRolloutSchedule_one_eq_nStepRolloutSchedule`). For $n \ge 2$, however, achieving
  the dynamic-programming value $\max_a \sum_{s'} P_\varepsilon(s' \mid s, a)(r(s, a, s') +
  V_\varepsilon^{\pi_\varepsilon^{n-1}}(s'))$ requires applying $d^n$ at the initial decision epoch
  (when $n$ optimized shots remain), followed by $d^{n-1}, \ldots, d^1$, and then $\hat d$, i.e.,
  the backward-ordered schedule $\pi_\varepsilon^n = (d^n, d^{n-1}, \ldots, d^1, \hat d, \hat d,
  \ldots)$. Executing the chronological tuple $(d^1, d^2, \ldots, d^n, \hat d, \ldots)$ applies the
  myopic one-shot rule $d^1$ first and need not satisfy Equation (7).
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2110_01527.exists_court_gaussian_chronological_lt_nStepLookaheadValue`
    and `Papers.arxiv_2110_01527.exists_court_gaussian_chronological_winProb_lt_nStepLookaheadValue`
    (`Papers/arxiv_2110_01527/SelectiveRollout.lean`) construct a calibrated bivariate Gaussian
    `twoShotTransitionPMF` kernel at $\varepsilon = 1$ (satisfying $90\%$ calibration
    `IsPerfectExecutionCalibrated`, `45` pairwise-disjoint bounded convex `StarConvex ℝ` inbound
    action regions, positive-definite covariances, out-of-bounds loss/serve-fault positivity, and
    `defaultFirstServeFaultProb` `0.91`) and a permissible baseline intention distribution on the
    full `5,292`-transient-state / `45`-action tennis carriers (`PointState CourtTransientState`,
    `TennisAction`, `tennisPermissibleActions`) in which $d^1$ and $d^2$ are uniquely determined at
    two rally states, Equation (7) is at least $81 / 100$, and the chronological two-step policy
    $(d^1, d^2, \hat d, \ldots)$ achieves point-win probability at most $27 / 50 < 81 / 100$.
  - `Papers.arxiv_2110_01527.evalDetPrefix_backwardGreedyPrefix_eq_nStepLookaheadValue`,
    `Papers.arxiv_2110_01527.nStepLookaheadValue_eq_winTransition_prob`, and
    `Papers.arxiv_2110_01527.nStepLookaheadValue_eq_eventuallyWin_prob`
    (`Papers/arxiv_2110_01527/LookaheadPolicy.lean`) prove that the backward-ordered schedule
    `nStepRolloutSchedule` $(d^n, d^{n-1}, \ldots, d^1, \hat d, \ldots)$ satisfies Equation (7) and
    realizes `nStepLookaheadValue` as its exact Markov point-win probability for every
    $n \in \mathbb{N}$.

### 2. Absorbing Boundary Convention at $s = W$ in Theorem 1 (Section 4.2.3, `main.tex` lines 426 and 529–531)

- **Compiled statement**: Section 4.2.1 (`main.tex` line 426) specifies the boundary condition
  $V_\varepsilon^\pi(s) = 0$ whenever $s$ is an absorbing state ($W$ or $L$), consistent with the
  reward definition $r(s, a, s') = 1$ for $s \neq W, s' = W$ and $0$ otherwise (`main.tex` line
  408). Theorem 1 (``, `main.tex` lines 529–531) states without domain
  restriction on $s \in S$: *"Given any policy $\pi$, $V_\varepsilon^\pi(s)$ equals the probability
  that Player A wins the point given that the current state is $s$ and under execution error level
  $\varepsilon$."*
- **Mathematical note**: On all transient states and at $s = L$ (i.e., for every $s \neq W$), the
  state-hit absorption event $\{\exists n \ge 0,\, S_n = W\}$ and the reward-`+1` winning
  transition event $\{\exists n \ge 0,\, S_n \neq W \land S_{n+1} = W\}$ have identical probability
  equal to $V_\varepsilon^\pi(s)$. At the already-won absorbing boundary state $s = W$, however,
  $V_\varepsilon^\pi(W) = 0$ agrees with the probability $0$ of making a future point-winning
  transition from $W$, whereas the state-absorption event $\{\exists n \ge 0,\, S_n = W\}$ holds at
  $n = 0$ with probability $1$.
- **Counterexample and repair in Lean**:
  - `Papers.arxiv_2110_01527.mrpValue_win_ne_eventuallyWin_prob`
    (`Papers/arxiv_2110_01527/AbsorptionLaw.lean`) and its calibrated Gaussian
    `twoShotTransitionPMF` court instantiation
    `Papers.arxiv_2110_01527.exists_court_gaussian_mrpValue_win_ne_eventuallyWin_prob`
    (`Papers/arxiv_2110_01527/SelectiveRollout.lean`) exhibit this $0 \neq 1$ boundary distinction
    at $s = \mathrm{PointState.win}$ on `PointState CourtTransientState` and `TennisAction` under
    all standing Section 4.1.3 calibration, disjoint-inbound-region, covariance, and out-of-bounds
    hypotheses.
  - `Papers.arxiv_2110_01527.mrpValue_eq_eventuallyWin_prob`,
    `Papers.arxiv_2110_01527.mdpOptimalValue_eq_eventuallyWin_prob`, and
    `Papers.arxiv_2110_01527.nStepLookaheadValue_eq_eventuallyWin_prob` prove equality with the
    state-absorption probability `eventuallyWinEvent` for all $s \neq W$, while
    `Papers.arxiv_2110_01527.mrpValue_eq_winTransition_prob`,
    `Papers.arxiv_2110_01527.mdpOptimalValue_eq_winTransition_prob`, and
    `Papers.arxiv_2110_01527.nStepLookaheadValue_eq_winTransition_prob` prove equality with the
    winning-transition probability `winTransitionEvent` across all states $s \in S$ (including
    $s = W$).

## Source & Attribution

- **Title**: *A Markov process approach to untangling intention versus execution in tennis*
- **Author(s)**: Timothy C. Y. Chan, Douglas S. Fearing, Craig Fernandes, Stephanie Kovalchik
- **Copyright**: Copyright © 2021 Timothy C. Y. Chan, Douglas S. Fearing, Craig Fernandes, Stephanie Kovalchik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01527 (`arXiv:2110.01527v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical definitions, Bellman systems, and absorption theorems have been translated and proved in Lean 4; see `## Formalization Notes` for two minor statement notes on absorbing boundary conventions and multi-step rollout indexing. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, equation, algorithmic estimator, structural inequality, and theorem
in `arXiv:2110.01527v1` is formalized under standard Lean axioms:

- **Section 4.1.1 (States)**: `84` discretized court cells (`1..42` on Player A's half and
  `43..84` on Player B's half), three shot types (`serve`, `serveReturn`, `rally`), `5,292`
  unfiltered court triples (`CourtTransientState`), adjoining absorbing `win` ($W$) and `lose` ($L$)
  states (`PointState`), and the `3,600 + 2 = 3,602` filtered point-state count.
- **Section 4.1.2 (Actions & Policies)**: nine coarse court target categories (`ActionCategory`),
  `45` total shot intentions (`6` serve + `39` serve-return/rally in `TennisAction`),
  state-dependent permissible action sets (`tennisPermissibleActions`) whose union recovers all
  `45` actions, and deterministic/randomized policy admissibility (`IsPermissibleDetPolicy`,
  `IsPermissibleIntentionDist`).
- **Section 4.1.3 & Algorithm 1 (Transition Probabilities & Execution Error)**:
  - Bivariate Gaussian shot-landing distributions $\mathcal{N}(\boldsymbol{\mu}_{s,a},
    \varepsilon\boldsymbol{\Sigma}_{s,a})$ (`executionGaussian`), unit-scale recovery at
    $\varepsilon = 1$, $90\%$ perfect-execution calibration (`IsPerfectExecutionCalibrated`,
    `exists_calibrated_courtRectangle`), covariance Loewner monotonicity, `StarConvex ℝ` /
    `Convex ℝ` out-of-intention error monotonicity in $\varepsilon$, and $\varepsilon \to \infty$
    asymptotics.
  - Inbound empirical intention distributions $f_s(a)$ (`empiricalIntentionPMF`), serve-fault
    Bayes' rule (`condProb_firstServe_given_fault`, `sackmann_serve_fault_bayes_approx`,
    `serveFaultPMF` with `0.91` self-transition and `0.09` point-loss probabilities), population
    two-shot generative transition kernels (`twoShotTransitionPMF`), out-of-bounds absorption
    (`isAbsorbingMDP_twoShot_of_oob`), and finite-sample Algorithm 1 transition estimators
    (`empiricalTransitionPMF`).
- **Section 4.1.4 (Rewards)**: terminal point-win transition reward $r(s, a, s') = 1$ for
  $s \neq W \land s' = W$ and $0$ otherwise (`pointReward`).
- **Sections 4.2.1–4.2.2 (MRP, MDP, and $n$-Step Greedy Rollout Equations (1)–(7))**:
  undiscounted multi-step transient contraction without artificial discount factors
  (`maxTransientMass_card_lt_one`, `absorbingContractionFactor`), unique MRP and MDP Bellman fixed
  points (`mrpValue`, `mdpOptimalValue`), stationary optimal deterministic policies
  (`optimalDetPolicy`), one-period and $n$-step greedy decision rules and rollout values
  (`nStepGreedyRule`, `nStepLookaheadValue`), optimal baseline fixed-point stability, horizon
  monotonicity, the sandwich bound $V_\varepsilon^{\hat\pi}(s) \le V_\varepsilon^{\pi_\varepsilon^n}(s)
  \le V_\varepsilon^*(s)$ (`nStepLookaheadValue_sandwich`), and convergence
  $V_\varepsilon^{\pi_\varepsilon^n} \to V_\varepsilon^*$.
- **Section 4.2.3 (Theorem 1, `` — Point-Win Absorption Probability)**: canonical
  Markov chain path laws on `ℕ → PointState T` for both stationary policies (`policyPathLaw`) and
  non-stationary rollout schedules (`nonstatPolicyPathLaw`), proving equality of `mrpValue`,
  `mdpOptimalValue`, and `nStepLookaheadValue` with the probability of winning the point
  (`mrpValue_eq_eventuallyWin_prob`, `mrpValue_eq_winTransition_prob`,
  `mdpOptimalValue_eq_eventuallyWin_prob`, `nStepLookaheadValue_eq_eventuallyWin_prob`).
- **Sections 5.2, 5.3, and 5.5 (Error Scenarios, Playstyles, and Selective Optimization)**:
  state-subset execution-error kernels (`scenarioTransition`), starting-state value rollbacks
  (`weightedServeValue`, `weightedServeReturnValue`, `startingStateValue`), closed-subset
  independence between serve and serve-return rollbacks, `50%` conservative (`MD`, `MA`) versus
  aggressive playstyle intention distributions (`playstyleTiltedPMF`, `playstyleMassScaledPMF`),
  selective epoch-by-epoch shot-type optimization (`selectiveBellmanOp`, `selectiveRolloutValue`),
  and an end-to-end joint calibrated Gaussian MDP non-vacuity instantiation on
  `CourtTransientState` and `45` pairwise-disjoint inbound `TennisAction` regions
  (`exists_tennisCourt_gaussianMDP_nonvacuous`).

Empirical outputs from the proprietary VON CRAMM trajectory simulator trained on Australian Open
tracking data (heatmaps, simulated curve tables in Appendix A, and match-level summary numbers in
Section 5) are external simulation artifacts rather than mathematical theorems; all mathematical
estimators, scenario constructions, and structural properties underlying Section 5 are formalized.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2110_01527.lean` | Top-level umbrella re-exporting all formalization modules |
| `Papers/arxiv_2110_01527/Defs.lean` | Court cells, `CourtTransientState`, `PointState`, `ShotOutcome`, `TennisAction`, policy admissibility, `pointReward` |
| `Papers/arxiv_2110_01527/BellmanOperator.lean` | `IsAbsorbingTransition`, `IsAbsorbingMDP`, `IsZeroAtAbsorbing`, `actionBellmanVal`, `mrpBellmanOp`, `mdpBellmanOp` |
| `Papers/arxiv_2110_01527/ExecutionError.lean` | `executionGaussian`, $90\%$ calibration, `StarConvex ℝ` spread monotonicity, `empiricalIntentionPMF`, serve-fault Bayes' rule |
| `Papers/arxiv_2110_01527/TransitionKernel.lean` | `serveFaultPMF`, `twoShotTransitionPMF`, OOB absorption, $\varepsilon \to \infty$ limits, Algorithm 1 `empiricalTransitionPMF` |
| `Papers/arxiv_2110_01527/PlaystyleScenario.lean` | `scenarioTransition`, court shot-type/side subsets, `startingStateValue`, `playstyleTiltedPMF`, `playstyleMassScaledPMF` |
| `Papers/arxiv_2110_01527/BellmanValue.lean` | Loop-splicing contraction (`maxTransientMass_card_lt_one`), `mrpValue` (Eq. 1), `mdpOptimalValue` (Eq. 2), `optimalDetPolicy` (Eq. 3) |
| `Papers/arxiv_2110_01527/AbsorptionLaw.lean` | `policyPathLaw`, `nonstatPolicyPathLaw`, Theorem 1 (``) absorption identities |
| `Papers/arxiv_2110_01527/LookaheadPolicy.lean` | One-step and $n$-step greedy rollouts (Eqs. 4–7), sandwich bounds, non-stationary path-law identities |
| `Papers/arxiv_2110_01527/SelectiveRollout.lean` | `selectiveBellmanOp`, `selectiveRolloutValue`, serve/return rollback independence, disjoint court Gaussian MDP non-vacuity and counterexamples |

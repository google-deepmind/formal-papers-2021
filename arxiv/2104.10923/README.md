# Optimal Communication and Control Strategies in a Multi-Agent MDP Problem (`arXiv:2104.10923v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sagar Sudhakara, Dhruva Kartik, Rahul Jain, and Ashutosh Nayyar,
*"Optimal communication and control strategies in a multi-agent MDP problem"*, `arXiv:2104.10923v1`
(2021), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
external `megatheorem` axioms and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Optimal communication and control strategies in a multi-agent MDP problem*
- **Author(s)**: Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar
- **Copyright**: Copyright © 2021 Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10923 (`arXiv:2104.10923v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every analytical definition, lemma, proposition, theorem, remark, appendix argument, and two-agent
cyber-defense model in `arXiv:2104.10923v1` (excluding the external numerical Julia SARSOP solver
approximations reported in Tables 3 and 4) is formalized inside `namespace Papers.arxiv_2104_10923`
under standard Lean axioms:

- **Decentralized Multi-Agent MDP & Communication Models (Section 2 & Section 5)**:
  Finite-horizon two-agent stochastic control systems `TwoAgentCommMDP` with independent initial
  state and disturbance distributions (`PMF`), binary communication actions `CommAct`, OR-channel
  aggregation `commOr`, noiseless and erasure channel outputs (`noiselessMsg`, `channelPMF` with
  erasure rate $p_e \in [0, 1]$), full-history and simplified decentralized strategies
  (`AgentStrategy`, `JointStrategy`, `SimplifiedAgentStrategy`, `SimplifiedJointStrategy`), exact
  trajectory distributions (`rolloutBefore`, `rolloutAfter`), and expected cumulative objectives
  for constant and state-dependent communication costs (`expectedTotalCost`,
  `expectedStateDepTotalCost`).
- **Conditional Independence & Simplified Strategies (Section 3 & Appendices A, B, D.1, D.2)**:
  Product factorization of joint local histories given common information before and after
  communication and strategy-independence of each agent's conditional marginal (`Lemma 1`,
  `condProbBefore_eq_mul`, `condProbAfter_eq_mul`, `condMarginalBefore_eq_of_eq_self`), single-agent
  Markovian transition kernels and conditional stage costs (`Facts 1–2`, bridged to the general
  finite-horizon MDP carrier `ProbabilityTheory.NonstationaryMDP` in
  `PaperLib.Probability.Decision.MarkovDecisionProcess.FiniteHorizon`), and structural optimality
  of simplified strategies (`Proposition 1`, `exists_simplifiedJointStrategy_le_stateDep`,
  `exists_simplifiedJointStrategy_le_stateDep_of_commonPred`).
- **Centralized Coordinator Reformulation & Dynamic Programs (Sections 4 & 5, Remark 1 & Appendices
  C, D.3)**:
  Equivalence between centralized coordinator prescription strategies and both simplified and
  full-history decentralized strategies (`Lemma 2`, `coordinatorEquivSimplified`,
  `coordExpectedStateDepCost_le_forall_iff`, `coordExpectedStateDepCost_le_forall_jointStrategy_iff`,
  `noiselessCoordExpectedCost_le_forall_jointStrategy_iff`), factorized coordinator beliefs and
  sequential Bayes/transition updates `etaNoiseless`, `etaErasure`, and `betaUpdate` (`Lemmas 3–4`),
  exact backward dynamic programming and global optimality for noiseless constant-$\rho$ and
  state-dependent $\rho(X_t)$ communication costs (`Theorem 1` and eqs. (37)–(38),
  `noiselessExpectedTotalCost_optNoiselessCoordinatorStrategy_le`,
  `expectedStateDepTotalCost_optStateDepCoordinatorStrategy_le`), Banach $\ell^\infty$ contraction,
  stationary Bellman-greedy optimal prescription policies (`optInfiniteHorizonCommPolicy`,
  `optInfiniteHorizonCtrlPolicy`), geometric value-iteration convergence, and an explicit
  $O(\vartheta^n)$ finite-horizon approximation bound for the infinite-horizon time-invariant
  discounted formulation (`Remark 1` and Section 7 `Remark 2`,
  `contractingWith_infiniteHorizonBellmanOp`, `infiniteHorizonOptValue`,
  `dist_iterate_zero_infiniteHorizonBellmanOp_le`), and the repaired erasure-channel coordinator
  dynamic program summing over $(Z^{\mathrm{er}}_t, M^{1,2}_t)$ (`Theorem 2`,
  `expectedStateDepTotalCost_optErasureCoordinatorStrategy_le`).
- **Constrained Communication Dynamic Programming (Section 6)**:
  Pathwise minimum-silence, maximum-silence, and total-budget communication constraints
  `CommConstraints` and counters $(S^a_t, S^b_t)$, constraint-preserving reduction to coordinator
  strategies (`exists_compliantCoordinatorStrategy_le`), verbatim Theorem 3 dynamic program and
  global optimality when $T \le N \lor T \le s_{\max}$
  (`paperConstrainedCoordinatorStrategy_optimal`), horizon-$3$ counterexample when $N < T$ and
  $s_{\max} < T$ (`paperConstrainedDP_deadEnd_counterexample`), and the repaired extended-real
  (`EReal`) dynamic program characterizing feasibility, achieving global optimality across all
  parameter regimes, and agreeing identically with the verbatim recursion when
  $T \le N \lor T \le s_{\max}$ (`exists_compliantJoint_iff_constrainedDPValue_lt_top`,
  `optConstrainedCoordinatorStrategy_optimal`,
  `paperConstrainedDPValueBefore_eq_constrainedDPValueBefore_of_horizon_le`).
- **Two-Agent Cyber-Defense Model (Section 7)**:
  Exact transition kernels (Table 1), discounted stage costs (Table 2), symmetric and asymmetric
  rate regimes (Tables 3 and 4), exact two-stage analytical cost evaluations and communication-
  coordination tradeoff theorems in both regimes, and concrete non-vacuity instantiations of
  simplified strategies, noiseless coordinator DP, infinite-horizon Bellman contraction, and
  constrained coordinator DP.
  The approximate floating-point numbers reported in Tables 3 and 4 from an external Julia SARSOP
  POMDP solver are numerical experiments outside the analytical theorems; the exact infinite-horizon
  discounted Bellman operator, unique fixed point `infiniteHorizonOptValue`, and global optimality
  over infinite-horizon strategies approximated there are formalized in `InfiniteHorizonDP.lean`,
  `InfiniteHorizonOptimality.lean`, and `DefenderExample.lean`.

## Formalization Notes

Three statement details in the compiled source of `arXiv:2104.10923v1` require mild clarifications
or domain refinements relative to their verbatim displays; in all three cases (Case 1), we formalize
both compiling multi-state counterexamples and the sharp repaired theorems together with all
downstream consequences under standard Lean axioms:

1. **Erasure-Channel Post-Communication Belief Update Depends on $M^i_t$ (`Coordinator.tex:178–188` Lemma 4 ``, and `AN_App_erasure.tex:329`)**:
   Lemma 4 and the summary display on line 329 of `AN_App_erasure.tex` write the erasure belief
   update as $\Pi^i_{t^+} = \eta^{\mathrm{er}_i}_t(\Pi^i_t, \Gamma^i_t, Z^{\mathrm{er}}_t)$,
   omitting the realized communication decision $M^i_t$. Because $C_{t^+} = (Z^{\mathrm{er}}_{1:t},
   M^{1,2}_{1:t})$ exposes $M^{1,2}_t$ to the coordinator even when the channel erases the state
   packet ($Z^{\mathrm{er}}_t = \phi$), Bayes' rule conditions $\Pi^i_t$ on $\{\Gamma^i_t(X^i_t) =
   M^i_t\}$ whenever $Z^{\mathrm{er}}_t = \phi$ and $p_e > 0$ (matching Case II/III and eq. (132)
   `` at `AN_App_erasure.tex:297–326`).
   - *Counterexample*: `Papers.arxiv_2104_10923.erasure_beliefUpdate_without_commAct_counterexample`
     (on `erasureBeliefCounterexampleMDP` and `erasureBeliefCounterexampleStrategy` in
     `ErasureCounterexamples.lean`) exhibits two positive-probability post-communication histories
     sharing $(\Pi^1_1, \Gamma^1_1, Z^{\mathrm{er}}_1 = \phi)$ with distinct posteriors ($1 \ne 0$).
   - *Repaired formulation*: `Papers.arxiv_2104_10923.TwoAgentCommMDP.etaErasure` and
     `Papers.arxiv_2104_10923.TwoAgentCommMDP.toReal_coordBeliefAfter_eq_condAgentStateProb`
     (`CoordinatorBeliefs.lean`) take $m^i_t$ explicitly and reduce to `etaNoiseless` at $p_e = 0$
     (`coordBeliefAfter_eq_etaNoiseless_of_pos`).

2. **Erasure-Channel Dynamic Program Sums Over $M^{1,2}_t \in \{0, 1\}^2$ on $Z^{\mathrm{er}}_t = \phi$ (`Coordinator.tex:208–225` Theorem 2 ``)**:
   Theorem 2 writes the $Z^{\mathrm{er}}_t = \phi$ continuation in $V_t(\pi^1, \pi^2)$ as a single
   term $P(Z^{\mathrm{er}}_t = \phi \mid \pi^{1,2}, \gamma^{1,2}) V_{t^+}(\eta^{\mathrm{er}}_t(
   \pi^{1,2}, \gamma^{1,2}, \phi))$. When $p_e > 0$, the four realized communication pairs
   $m = (m^1, m^2) \in \{0, 1\}^2$ induce distinct post-communication posteriors in $C_{t^+}$ on
   which $\Lambda_t = d_{t^+}(C_{t^+})$ can condition.
   - *Counterexample*: `Papers.arxiv_2104_10923.erasure_singlePosteriorDP_counterexample` (on
     `erasureSinglePosteriorMDP` in `ErasureCounterexamples.lean`) proves that the true optimal
     expected cost is $1 / 6$, whereas evaluating the $Z^{\mathrm{er}}_t = \phi$ term at a single
     posterior gives $0 \ne 1 / 6$ under `etaNoiseless` and $1 / 3 \ne 1 / 6$ under the
     $M^{1,2}_t$-marginalized posterior `erasureZOnlyPosterior`.
   - *Repaired formulation*: `Papers.arxiv_2104_10923.TwoAgentCommMDP.erasureDPValueBefore`,
     `optErasureCoordinatorStrategy`, `expectedStateDepTotalCost_optErasureCoordinatorStrategy_le`,
     and `expectedTotalCost_optErasureCoordinatorStrategy_le` (`ErasureDP.lean`) sum the `none`
     branch over $m \in \{0, 1\}^2$, achieve global optimality over all full-history strategies for
     all $p_e \in [0, 1]$, and collapse identically to Theorem 1 at $p_e = 0$.

3. **Boundary Substitution at Dead-End Counter States in Constrained Communication (`constrained.tex:17–31` Theorem 3 ``)**:
   Theorem 3 sets $V_{T+1}(\pi^1, \pi^2, s^a, s^b) := 0$ and specifies boundary substitutions
   $\gamma \equiv 0$ whenever $s^b = N \lor s^a < s_{\min}$ and $\gamma \equiv 1$ whenever $s^b < N
   \land s^a = s_{\max}$. When $N < T$ and $s_{\max} < T$, a trajectory can reach $(s^a, s^b) =
   (s_{\max}, N)$ before stage $T$, where neither silence ($s^a + 1 > s_{\max}$) nor communication
   ($s^b + 1 > N$) is admissible; substituting $\gamma \equiv 0$ with finite continuation value
   treats that dead-end counter state as feasible.
   - *Counterexample*: `Papers.arxiv_2104_10923.paperConstrainedDP_deadEnd_counterexample` (on
     `constrainedDeadEndMDP` and `constrainedDeadEndConstraints` with $T = 3, s_{\min} = 0,
     s_{\max} = 1, N = 1$ in `ConstrainedCounterexample.lean`) proves that a compliant strategy
     exists with minimum compliant cost $1 / 2$, whereas the verbatim recursion
     `paperConstrainedDPValueBefore` returns $0 < 1 / 2$ and its greedy policy
     `paperConstrainedCoordinatorStrategy` violates `IsCommCompliantCoord`.
   - *Repaired formulations*:
     - When $T \le N$ or $T \le s_{\max}$, $(s_{\max}, N)$ is unreachable before stage $T$ and the
       verbatim recursion of Theorem 3 is compliant and globally optimal
       (`paperConstrainedCoordinatorStrategy_optimal` in `ConstrainedVerbatimDP.lean`).
     - Across all parameter regimes $(T, s_{\min}, s_{\max}, N)$, minimizing over
       `IsLocallyAdmissiblePresc` in `EReal` (returning $\top$ at dead-end counter states)
       characterizes feasibility (`exists_compliantJoint_iff_constrainedDPValue_lt_top`), yields a
       compliant globally optimal coordinator strategy (`optConstrainedCoordinatorStrategy_optimal`),
       and coincides identically with the verbatim recursion whenever $T \le N \lor T \le s_{\max}$
       (`paperConstrainedDPValueBefore_eq_constrainedDPValueBefore_of_horizon_le` in
       `ConstrainedComm.lean`).

## Section-to-Module Mapping

| Paper Section / Appendix (`arXiv:2104.10923v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| General finite-horizon MDP prerequisite (Appendix B) | `PaperLib/Probability/Decision/MarkovDecisionProcess/FiniteHorizon.lean` | `ProbabilityTheory.NonstationaryMDP`, `exists_markovStrategy_totalExpectedCost_le` |
| Section 2 (`prob_for.tex`) & Section 5 (`Coordinator.tex` eqs. (29), (37)) | `Papers/arxiv_2104_10923/Model.lean` | `TwoAgentCommMDP`, `commOr`, `channelPMF`, `CommonInfoBefore`, `CommonInfoAfter`, `JointStrategy`, `SimplifiedJointStrategy`, `expectedTotalCost`, `expectedStateDepTotalCost` |
| Section 3, Lemma 1 (`Prelim_results.tex`), Section 5 & Appendices A, D.1 (`AN_Appendix.tex`, `AN_App_erasure.tex`) | `Papers/arxiv_2104_10923/ConditionalIndependence.lean` | `condProbBefore_eq_mul`, `condProbAfter_eq_mul`, `condMarginalBefore_eq_of_eq_self`, `noiseless_condProbBefore_eq_mul`, `noiseless_condProbAfter_eq_mul` |
| Appendices B & D.2, Facts 1–2 (`AN_AppB.tex`, `AN_App_erasure.tex`) | `Papers/arxiv_2104_10923/SingleAgentMDP.lean` | `reducedCommKernel`, `reducedCtrlKernel`, `reducedCommCost`, `reducedCtrlCost`, `condProbReducedAfter_eq_reducedCommKernel`, `condExpCtrlCost_eq_reducedCtrlCost`, `singleAgentMDP` |
| Section 3, Proposition 1 (`Prelim_results.tex`), Section 5 & Appendices B, D.2 | `Papers/arxiv_2104_10923/SimplifiedStrategies.lean` | `singleAgentMDP_totalExpectedCost_eq`, `exists_simplifiedAgentStrategy_le_stateDep`, `exists_simplifiedJointStrategy_le_stateDep`, `exists_simplifiedJointStrategy_le_stateDep_of_commonPred` |
| Sections 4 & 5, Lemmas 2–4 (`Coordinator.tex`) & Appendices C, D.3 (`AN_AppC_v2.tex`, `AN_App_erasure.tex`) | `Papers/arxiv_2104_10923/CoordinatorBeliefs.lean` | `CoordinatorStrategy`, `coordinatorEquivSimplified`, `coordExpectedStateDepCost_le_forall_iff`, `etaNoiseless`, `etaErasure`, `betaUpdate`, `coordBeliefBefore`, `coordBeliefAfter`, `condJointStateProbBefore_eq_prod_coordBelief`, `condJointStateProbAfter_eq_prod_coordBelief` |
| Section 4, Lemma 2 & Theorem 1, & Section 5 eqs. (37)–(38) (`Coordinator.tex`) | `Papers/arxiv_2104_10923/CoordinatorDP.lean` | `noiselessCoordExpectedCost_le_forall_jointStrategy_iff`, `coordExpectedStateDepCost_le_forall_jointStrategy_iff`, `noiselessDPValueBefore`, `noiselessDPValueAfter`, `optNoiselessCoordinatorStrategy`, `noiselessExpectedTotalCost_optNoiselessCoordinatorStrategy_le`, `stateDepDPValueBefore`, `expectedStateDepTotalCost_optStateDepCoordinatorStrategy_le` |
| Section 4, Remark 1 & Section 7 Remark 2 (`Coordinator.tex`, `experiments.tex`) | `Papers/arxiv_2104_10923/InfiniteHorizonDP.lean`, `Papers/arxiv_2104_10923/InfiniteHorizonOptimality.lean` | `BeliefValueSpace`, `TimeInvariantTwoAgentCommMDP`, `infiniteHorizonBellmanOp`, `contractingWith_infiniteHorizonBellmanOp`, `infiniteHorizonOptValue`, `optInfiniteHorizonCommPolicy`, `optInfiniteHorizonCtrlPolicy`, `tendsto_iterate_infiniteHorizonBellmanOp`, `dist_iterate_zero_infiniteHorizonBellmanOp_le`, `abs_optFiniteHorizon_sub_infiniteHorizonOptValue_le`, `infiniteHorizonDiscountedCost`, `optInfiniteHorizonCoordinatorStrategy`, `infiniteHorizonDiscountedCost_optInfiniteHorizonCoordinatorStrategy_le` |
| Section 5, eqs. (33)–(34) & repaired Theorem 2 (`Coordinator.tex`, `AN_App_erasure.tex`) | `Papers/arxiv_2104_10923/ErasureDP.lean` | `probErasureObsNone`, `probErasureObsSome`, `erasureDPValueBefore`, `erasureDPValueAfter`, `optErasureCoordinatorStrategy`, `expectedStateDepTotalCost_optErasureCoordinatorStrategy_le`, `expectedTotalCost_optErasureCoordinatorStrategy_le` |
| Section 5, Lemma 4 & Theorem 2 counterexamples | `Papers/arxiv_2104_10923/ErasureCounterexamples.lean` | `erasureBeliefCounterexampleMDP`, `erasure_beliefUpdate_without_commAct_counterexample`, `erasureSinglePosteriorMDP`, `erasure_singlePosteriorDP_counterexample` |
| Section 6, constraints (1)–(3) & coordinator reduction (`constrained.tex`) | `Papers/arxiv_2104_10923/ConstrainedModel.lean` | `CommConstraints`, `stepCommCounters`, `commCounters`, `ObeysCommConstraints`, `IsCommCompliantJoint`, `IsCommCompliantCoord`, `exists_compliantCoordinatorStrategy_le` |
| Section 6, verbatim Theorem 3 DP (`constrained.tex`) | `Papers/arxiv_2104_10923/ConstrainedVerbatimDP.lean` | `paperConstrainedDPValueBefore`, `paperConstrainedDPValueAfter`, `paperConstrainedCoordinatorStrategy`, `paperConstrainedDPValueBefore_le_noiselessExpectedTotalCost`, `paperConstrainedCoordinatorStrategy_optimal` |
| Section 6, Theorem 3 boundary counterexample | `Papers/arxiv_2104_10923/ConstrainedCounterexample.lean` | `constrainedDeadEndConstraints`, `constrainedDeadEndMDP`, `paperConstrainedDP_deadEnd_counterexample` |
| Section 6, repaired `EReal` constrained DP & Section 7 cyber-defense instantiation | `Papers/arxiv_2104_10923/ConstrainedComm.lean` | `IsLocallyAdmissiblePresc`, `constrainedDPValueBefore`, `constrainedDPValueAfter`, `optConstrainedCoordinatorStrategy`, `exists_compliantJoint_iff_constrainedDPValue_lt_top`, `optConstrainedCoordinatorStrategy_optimal`, `paperConstrainedDPValueBefore_eq_constrainedDPValueBefore_of_horizon_le`, `defenderDetMDP_constrained_optimal` |
| Section 7, cyber-defense model & Tables 1–4 (`experiments.tex`) | `Papers/arxiv_2104_10923/DefenderModel.lean`, `Papers/arxiv_2104_10923/DefenderExample.lean` | `DefenderAction`, `DefenderRates`, `defenderMDP`, `defenderDetMDP`, `defenderTimeInvariantMDP`, `defenderRatesSymmetric`, `defenderRatesAsymmetric`, `noiselessExpectedTotalCost_adaptiveCoord_lt_alwaysCommCoord`, `noiselessExpectedTotalCost_adaptiveCoord_lt_alwaysCommCoord_asym` |
| Paper umbrella export | `Papers/arxiv_2104_10923.lean` | Re-exports all modules of `Papers.arxiv_2104_10923` |

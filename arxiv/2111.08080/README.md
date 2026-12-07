# A Constrained Optimal Control Framework for Vehicle Platoons with Delayed Communication

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2111.08080v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with every paper-specific declaration placed inside
`namespace Papers.arxiv_2111_08080`.

## Formalization Notes

The notes below record four statement discrepancies identified while formalizing
`arXiv:2111.08080v1` (*A Constrained Optimal Control Framework for Vehicle Platoons with Delayed
Communication* by A M Ishtiaque Mahbub, Behdad Chalaki, and Andreas A. Malikopoulos), together
with the corresponding Lean counterexamples and amended theorems in
`namespace Papers.arxiv_2111_08080`.

---

### 1. Exit-Time Feasibility Bound Formulas (Section 3.1, `` and ``)

- **Source location**: `main_v1.tex`, Section 3.1, Equations (16)–(17)
  (``, ``, lines 412–435 of `arXiv:2111.08080v1`).
- **Note**:
  1. Equation (16) defines the lower feasible exit-time bound as
     `\underline{t}_i^f = \min \{ t^f_{i,u_{\max}}, t^f_{i,v_{\max}} \}`. Because both
     `u_i(t_i^0) \le u_{\max}` (`T \ge t^f_{i,u_{\max}}`) and `v_i(t_i^f) \le v_{\max}`
     (`T \ge t^f_{i,v_{\max}}`) must hold simultaneously, taking `\min` instead of `\max` permits
     exit times that violate the stricter upper bound. On the paper's Section 4 highway parameters
     (`p_i^f - p_i^0 = 560` m, `v_i^0 = 15` m/s, `v_{\max} = 16.67` m/s, `u_{\max} = 3` m/s²,
     `t_i^0 = 0`), `\min \{ t^f_{i,u_{\max}}, t^f_{i,v_{\max}} \} = t^f_{i,u_{\max}} < 17.5` s
     yields an exit speed `v_i(t_i^f) > 16.67` m/s exceeding `v_{\max}`.
  2. When `9 v_i(t_i^0)^2 + 12 (p_i(t_i^f) - p_i(t_i^0)) u_{\min} \ge 0` with `u_{\min} < 0`,
     Equation (17) defines `\overline{t}_i^f = \max \{ t^f_{i,u_{\min}}, t^f_{i,v_{\min}} \}`.
     However, `u_i(t_i^0) \ge u_{\min}` fails on the open interval between the two positive roots
     `t^f_{i,u_{\min}} < t^f_{i,u_{\min},\mathrm{upper}}` of the upward quadratic
     `(-u_{\min}) T^2 - 3 v_0 T + 3 L`. On `L = 50` m, `v_0 = 15` m/s, `v_{\min} = 2` m/s,
     `u_{\min} = -3` m/s² (`t_i^0 = 0`), `\max \{ 5, 150/19 \} = 150/19` s gives initial
     acceleration `u_i(0) = -247/75 < -3 = u_{\min}`.
  3. Both Equations (16) and (17) write elapsed travel-duration expressions without adding the
     entry time `t_i^0` (or `t_i^0 + \tau_{\max}` in Section 3.3), which evaluates below `t_i^0`
     whenever `t_i^0` exceeds the travel duration.
- **Lean counterexamples**:
  - `Papers.arxiv_2111_08080.paperRawMinBound_violates_v_max_on_vissim`
    (`Papers/arxiv_2111_08080/CubicSpline.lean`)
  - `Papers.arxiv_2111_08080.paperRawMaxBound_violates_u_min`
    (`Papers/arxiv_2111_08080/CubicSpline.lean`)
  - `Papers.arxiv_2111_08080.paperRawMinBound_lt_entry_time_of_nonzero_t₀`
    (`Papers/arxiv_2111_08080/CubicSpline.lean`)
- **Amended statements**:
  - `Papers.arxiv_2111_08080.feasibleControlAndSpeed_iff_exact`,
    `Papers.arxiv_2111_08080.feasibleControlAndSpeed_of_mem_Icc_primary`,
    `Papers.arxiv_2111_08080.feasibleControlAndSpeed_iff_mem_Icc_primary_of_disc_neg`,
    `Papers.arxiv_2111_08080.feasibleControlAndSpeed_iff_mem_Icc_primary_of_le_four_mul`, and
    `Papers.arxiv_2111_08080.cruisingExitTime_mem_Icc_primary`
    (`Papers/arxiv_2111_08080/CubicSpline.lean`), using `minFeasibleExitTime` (`t_0 + \max`) and
    `maxFeasibleExitTimePrimary` (`t_0 + \min`).

---

### 2. Open-Loop Follower Control Under Nonzero Initial Disturbances (Section 3.2, `` and ``)

- **Source location**: `main_v1.tex`, Section 3.2, Definition 3.1
  (``, lines 445–447), Proposition 1
  (``, lines 462–464), and Lemma 3.3
  (``, lines 479–490 of `arXiv:2111.08080v1`).
- **Note**:
  Definition 3.1 requires that for *any* bounded initial disturbances to all CAVs in the platoon,
  the position fluctuations remain uniformly bounded (string stability) and converge to zero as
  `t \to \infty` (local stability). Proposition 1 and Lemma 3.3 assign the purely open-loop control
  law `u_{i,j}(t) = u^*_{i,0}(t)` without position or velocity feedback. Under double-integrator
  dynamics `\ddot{p}_{i,j} = u_{i,j}`, the fluctuation `e_{i,j}(t) = p_{i,j}(t) - p^*_{i,j}(t)`
  satisfies `\ddot{e}_{i,j}(t) = 0`, so `e_{i,j}(t) = \delta p_{i,j} + \delta v_{i,j} (t - t_i^0)`.
  Even when all Section 2 standing assumptions (speed bounds `0 < v_{\min} \le v \le v_{\max}`,
  control bounds `u_{\min} \le u \le u_{\max}`, and positive bumper-to-bumper spacing) hold on
  Section 4's highway parameters:
  1. A bounded nonzero initial position offset (`\delta p_{i,1} = -1`, `\delta v_{i,1} = 0`)
     persists unchanged as `e_{i,1}(t) = -1` for all `t \ge t_i^0` and does not converge to `0`.
  2. A bounded nonzero initial speed offset (`\delta p_{i,1} = 0`, `\delta v_{i,1} = -1`) causes
     `e_{i,1}(t) = -(t - t_i^0)` to grow without bound as `t \to \infty`.
- **Lean counterexamples**:
  - `Papers.arxiv_2111_08080.openLoopFollower_not_locallyStable_under_pos_perturbation`
    (`Papers/arxiv_2111_08080/FollowerControl.lean`)
  - `Papers.arxiv_2111_08080.openLoopFollower_not_stringStable_under_vel_perturbation`
    (`Papers/arxiv_2111_08080/FollowerControl.lean`)
- **Amended statements**:
  1. **Unperturbed entry formation** (`\delta p = \delta v = 0`, matching `IsFormedPlatoonAtEntry`
     and the frequency-domain transfer-ratio calculation `\|U_{i,j}(s) / U_{i,j-1}(s)\| = 1` in
     the proof of Lemma 3.3): `Papers.arxiv_2111_08080.lemma_follower_control_1`,
     `Papers.arxiv_2111_08080.laplaceTransferRatio_norm_eq_one`,
     `Papers.arxiv_2111_08080.platoonHInfTransferGain_cubicControl_eq_one`, and
     `Papers.arxiv_2111_08080.openLoopFollower_exact_formation_and_unit_transfer`.
  2. **Closed-loop feedforward + PD feedback** using all three broadcast components of
     `memberInfoSet` `\mathcal{I}_{i,j}(t) = \{p_{i,0}(t), v_{i,0}(t), u_{i,0}(t)\}`:
     `Papers.arxiv_2111_08080.closedLoopFollowerControl` (`k_p = \alpha^2`, `k_v = 2\alpha`,
     `\alpha > 0`) satisfies full string and local stability under Definition 3.1
     (`Papers.arxiv_2111_08080.closedLoopFollower_isPlatoonStable` and
     `Papers.arxiv_2111_08080.closedLoopFollower_isPlatoonStable_actualLeader`) and reduces
     identically to `u^*_{i,0}(t)` when initial disturbances vanish
     (`Papers.arxiv_2111_08080.closedLoopFollower_reduces_to_optimal_when_unperturbed`).

---

### 3. Inter-Arrival Accessibility Under Variable Delay Intervals (Section 3.3, ``)

- **Source location**: `main_v1.tex`, Section 3.3, Proposition 2
  (``, lines 496–501 of `arXiv:2111.08080v1`).
- **Note**:
  Proposition 2 states that when bidirectional communication delay takes values in
  `[\tau_{\min}, \tau_{\max}]` (`0 \le \tau_{\min} \le \tau_{\max}`), platoon `i`'s optimal
  trajectory (computed after cruising until `t_i^0 + \tau_{\max}`) is accessible at the coordinator
  when platoon `j`'s request arrives provided `t_j^0 - t_i^0 \ge \tau_{\max}`. The proof evaluates
  platoon `j`'s request arrival at `t_j^0 + 0.5\,\tau_{\max}` as well as platoon `i`'s upload
  arrival at `t_i^0 + 1.5\,\tau_{\max}`. When `\tau_{\min} < \tau_{\max}`, however, one-way leg
  delays vary across `[0.5\,\tau_{\min}, 0.5\,\tau_{\max}]`: if platoon `i`'s upload experiences the
  maximum leg delay `0.5\,\tau_{\max}` while platoon `j`'s request experiences the minimum leg delay
  `0.5\,\tau_{\min}` at `t_j^0 - t_i^0 = \tau_{\max}`, platoon `j`'s request reaches the
  coordinator at `t_i^0 + \tau_{\max} + 0.5\,\tau_{\min} < t_i^0 + 1.5\,\tau_{\max}`, strictly
  before platoon `i`'s trajectory arrives.
- **Lean counterexample**:
  - `Papers.arxiv_2111_08080.prop_delayCond_variable_delay_counterexample`
    (`Papers/arxiv_2111_08080/DelayedCoordination.lean`)
- **Amended statements**:
  - Fixed worst-case leg timing (`0.5\,\tau_{\max}` on every leg, or `\tau_{\min} = \tau_{\max}`):
    `Papers.arxiv_2111_08080.prop_delayCond_fixed_worst_case`.
  - Sharp necessary and sufficient condition across all one-way delays in
    `[0.5\,\tau_{\min}, 0.5\,\tau_{\max}]`:
    `t_j^0 - t_i^0 \ge \frac{3}{2}\tau_{\max} - \frac{1}{2}\tau_{\min}`
    (`Papers.arxiv_2111_08080.prop_delayCond_robust_iff` and
    `Papers.arxiv_2111_08080.prop_delayCond_robust_eq_tau_max_iff`).

---

### 4. Sequential Lateral Safety Loop Without Revalidation or Upper-Bound Guard (Section 3.4, ``)

- **Source location**: `main_v1.tex`, Section 3.4, Algorithm 2
  (``, lines 550–567 of `arXiv:2111.08080v1`).
- **Note**:
  Algorithm 2 initializes `t_i^f \gets \underline{t}_i^f`, advances `t_i^f \gets t_i^f + dt` in a
  rear-end `while` loop, and then iterates `for j \in lateral` advancing `t_i^f \gets t_i^f + dt`
  until platoon `j`'s lateral constraint holds, without re-checking previously processed platoons
  or checking `t_i^f \le \overline{t}_i^f`. Because the lateral safe set for a conflicting platoon
  `j_1` is the union of two disjoint half-lines ("before `j_1`" and "after `j_1`"), incrementing
  `t_i^f` to clear a later conflicting platoon `j_2` can push `t_i^f` out of `j_1`'s "before"
  region into `j_1`'s collision interval, and can also step past `\overline{t}_i^f`.
- **Lean counterexamples**:
  - `Papers.arxiv_2111_08080.algo2_sequential_lateral_invalidation_witness`
    (`Papers/arxiv_2111_08080/DelayedCoordination.lean`)
  - `Papers.arxiv_2111_08080.algo2_sequential_unbounded_overflow_witness`
    (`Papers/arxiv_2111_08080/DelayedCoordination.lean`)
- **Formalized statement**:
  - Evaluating the combined rear-end and all-platoon lateral safety predicate over the bounded grid
    `\underline{t}_i^f + n \cdot dt \le \overline{t}_i^f` (`algo2GridSearch?` and
    `algo2UnifiedSafetyPred`) terminates in at most `\lfloor (\overline{t}_i^f -
    \underline{t}_i^f) / dt \rfloor` steps and returns the minimal grid-feasible exit time
    satisfying every state, control, rear-end, and lateral safety constraint simultaneously
    (`Papers.arxiv_2111_08080.algo2GridSearch?_delayedPlatoon_sound`).

## Source & Attribution

- **Title**: *A Constrained Optimal Control Framework for Vehicle Platoons with Delayed Communication*
- **Author(s)**: A M Ishtiaque Mahbub, Behdad Chalaki, Andreas A. Malikopoulos
- **Copyright**: Copyright © 2021 A M Ishtiaque Mahbub, Behdad Chalaki, Andreas A. Malikopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08080 (`arXiv:2111.08080v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, lemmas, propositions, optimization problems,
and coordination algorithms in Sections 2 and 3 of `arXiv:2111.08080v1`, together with the
deterministic highway on-ramp parameters of Section 4, proved under standard Lean axioms (zero
`sorry` and zero external megatheorems or open-conjecture hypotheses):

- **Analytical and algorithmic sections formalized (Sections 2, 3.1–3.4, and Section 4 parameters)**:
  queue and platoon indexing, longitudinal double-integrator vehicle dynamics, speed/control box
  constraints, inter-platoon speed-dependent rear-end spacing, intra-platoon gap invariance,
  minimax lateral merging safety, coordinator and intra-platoon information sets, unique cubic
  boundary-value trajectories, variational quadratic-energy optimality under unspecified exit
  speed, exact closed-form exit-time feasibility bounds, compactness and minimum attainment for
  the single-level leader optimization problem, follower trajectory optimality and complex Laplace
  transfer ratios, bounded inter-platoon communication delay analysis, cruising-then-cubic delayed
  trajectories, discrete exit-time grid search, and a joint two-platoon coordination witness on
  Section 4's highway on-ramp parameters.
- **Empirical software experiments outside deductive scope (Section 4.2)**:
  microscopic traffic simulations executed externally in PTV VISSIM v11.0 via Python 2.7 COM
  interfaces (randomized 400-vehicle traffic streams, Wiedemann human-driver baselines, polynomial
  fuel-consumption metamodel curves, and Table 1 empirical averages) are numerical simulation
  benchmarks rather than formal theorems.
- **Statement discrepancies and amended theorems**:
  four analytical/algorithmic statement discrepancies in `arXiv:2111.08080v1` are documented with
  concrete counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2111.08080v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Section 2 (``): Network topology, dynamics, safety constraints, assumptions, and information structure | `Papers/arxiv_2111_08080/Modeling.lean` | `platoonQueue`, `activePlatoonQueue`, `platoonMembers`, `platoonFollowers`, `platoonSize`, `IsDoubleIntegratorOn`, `IsFormedPlatoonAtEntry`, `lastMemberExitTime`, `lastMember_pos_eq_exit_iff_from_entry`, `SatisfiesControlBounds`, `SatisfiesSpeedBounds`, `IsInterPlatoonRearEndSafe`, `IsIntraPlatoonRearEndSafe`, `IsLateralSafeMin`, `isLateralSafeMin_iff`, `IsBoundedDelay`, `IsInitialPlatoonStateFeasible`, `PlatoonInfoSet`, `memberInfoSet` |
| Section 3.1 (``): Unconstrained cubic trajectories, variational optimality, and closed-form exit-time bounds | `Papers/arxiv_2111_08080/CubicSpline.lean` | `cubicControl`, `cubicSpeed`, `cubicPosition`, `optimalLeaderCoeffs`, `eq_optimalLeaderCoeffs_of_boundary`, `doubleIntegratorEnergy`, `optimalLeaderCoeffs_energy_minimizer`, `optimalLeaderCoeffs_energy_unique_of_continuousOn`, `optimalLeaderCoeffs_bolzaCost_minimizer`, `minFeasibleExitTime`, `maxFeasibleExitTimePrimary`, `feasibleControlAndSpeed_iff_exact`, `cruisingExitTime_mem_Icc_primary` |
| Section 3.1 (``, ``): Single-level constrained leader exit-time optimization | `Papers/arxiv_2111_08080/LeaderControl.lean` | `leaderBoxFeasibleInterval`, `IsLeaderRearEndFeasible`, `IsLeaderLateralFeasible`, `leaderSafeExitTimes`, `isCompact_leaderSafeExitTimes_leaderBox`, `exists_isLeast_leaderSafeExitTimes`, `problem1_optimal_solution`, `problem1_optimal_solution_from_info`, `multiPlatoon_problem1_active_witness` |
| Section 3.2 (``): Follower optimality, intra-platoon safety, Laplace transfer ratio, and platoon stability | `Papers/arxiv_2111_08080/FollowerControl.lean` | `IsPlatoonStringStable`, `IsPlatoonLocallyStable`, `IsPlatoonStable`, `finiteLaplaceTransform`, `platoonHInfTransferGain`, `laplaceTransferRatio_norm_eq_one`, `lemma_follower_control_1`, `openLoopFollower_exact_formation_and_unit_transfer`, `closedLoopFollowerControl`, `closedLoopFollower_isPlatoonStable` |
| Sections 3.3–3.4 & Section 4 (``, ``, ``): Delayed communication, coordination algorithms, and highway benchmark | `Papers/arxiv_2111_08080/DelayedCoordination.lean` | `prop_delayCond_fixed_worst_case`, `prop_delayCond_robust_iff`, `delayedLeaderControl`, `delayedLeaderSpeed`, `delayedLeaderPosition`, `hasDerivAt_delayedLeaderPosition`, `delayedLeader_feasible_of_mem_Icc_primary`, `algo2GridSearch?`, `algo2GridSearch?_delayedPlatoon_sound`, `vissim_highway_two_platoon_coordination_witness` |
| Umbrella export | `Papers/arxiv_2111_08080.lean` | Public re-export of all five modules |

# Predictive Control and Communication Co-Design via Two-Way Gaussian Process Regression and AoI-Aware Scheduling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, intermediate lemmas, propositions, theorems,
counterexamples, and repaired characterizations of `arXiv:2101.11647v1` inside
`namespace Papers.arxiv_2101_11647`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source
`IEEE_TCOM_V2_JH.tex` of Abanoub M. Girgis, Jihong Park, Mehdi
Bennis, and Mérouane Debbah, *"Predictive Control and Communication Co-Design via Two-Way Gaussian
Process Regression and AoI-Aware Scheduling"* (`arXiv:2101.11647v1`), together with the
corresponding counterexamples and amended theorems formalized in
`namespace Papers.arxiv_2101_11647` under standard Lean axioms.

1. **Sign of downlink action estimation/prediction errors in the four-regime state evolution**
   (`IEEE_TCOM_V2_JH.tex`, Section II-E, Eqs. (18)–(21), line 318).
   Substituting $\bar{\mathbf{u}}^d_{i,k} = \mathbf{u}^d_{i,k} + \mathbf{v}^d_{i,k}$ (Eq. (5))
   and $\hat{\mathbf{u}}^d_{i,k} = \mathbf{u}^d_{i,k} + \mathbf{e}^d_{i,k}$ (Eq. (13)) with
   $\mathbf{u}^d_{i,k} = -\mathbf{\Phi}_i \mathbf{x}^c_{i,k}$ (Eq. (16)) into
   $\mathbf{x}^u_{i,k+1} = \mathbf{A}_i \mathbf{x}^u_{i,k} + \mathbf{B}_i \mathbf{u}^a_{i,k} +
   \mathbf{w}_k$ (Eqs. (1) and (17)) gives
   $\mathbf{B}_i(-\mathbf{\Phi}_i \mathbf{x}^c_{i,k} + \mathbf{e}^d_{i,k}) =
   -\mathbf{B}_i(\mathbf{\Phi}_i \mathbf{x}^c_{i,k} - \mathbf{e}^d_{i,k})$ (and similarly
   $-\mathbf{B}_i(\mathbf{\Phi}_i \mathbf{x}^c_{i,k} - \mathbf{v}^d_{i,k})$ when $\xi^d_{i,k} = 1$),
   whereas Eqs. (18)–(21) write
   $-\mathbf{B}_i(\mathbf{\Phi}_i \mathbf{x}^c_{i,k} + \mathbf{e}^d_{i,k})$ and
   $-\mathbf{B}_i(\mathbf{\Phi}_i \mathbf{x}^c_{i,k} + \mathbf{v}^d_{i,k})$, differing by
   $2 \mathbf{B}_i ((1 - \xi^d_{i,k}) \mathbf{e}^d_{i,k} + \xi^d_{i,k} \mathbf{v}^d_{i,k})$. For
   zero-mean Gaussian errors, negating $(\mathbf{e}^d, \mathbf{v}^d)$ preserves all second-moment
   expectations in Sections III–IV.
   - *Counterexample & repair*: `pendulum_regime_sign_discrepancy` (`PendulumBenchmark.lean`);
     `plantNextState_actuatorAction_sub_regimeNextState` and
     `plantNextState_actuatorAction_eq_regimeNextState` (`FeedbackActuation.lean`).

2. **Continuous-time vs. discrete-time Stein Lyapunov equation**
   (`IEEE_TCOM_V2_JH.tex`, Section III-A, Eq. (23), line 351).
   Line 351 states that $\mathcal{Z} \succ 0$ is the unique positive-definite solution to
   $(\mathbf{A}^c_i)^\top \mathcal{Z} + \mathcal{Z} \mathbf{A}^c_i = -\mathbb{I}_D$ for the
   discrete-time closed-loop matrix $\mathbf{A}^c_i = \mathbf{A}_i - \mathbf{B}_i \mathbf{\Phi}_i$.
   A Schur-stable discrete-time matrix with positive real eigenvalues (such as
   $\mathbf{A}^c = \frac{1}{2} \mathbb{I}_D$) admits no positive-definite solution to the
   continuous-time equation $(\mathbf{A}^c)^\top \mathcal{Z} + \mathcal{Z} \mathbf{A}^c =
   -\mathbb{I}_D$, whereas the discrete-time Stein Lyapunov equation
   $(\mathbf{A}^c_i)^\top \mathcal{Z} \mathbf{A}^c_i - \mathcal{Z} = -\mathbb{I}_D$ admits a unique
   positive-definite solution whenever $\mathbf{A}^c_i$ is Schur-stable.
   - *Counterexample & repair*: `continuous_lyapunov_discrepancy` (`LyapunovStability.lean`);
     `existsUnique_posDef_steinLyapunov` (`FeedbackActuation.lean`) and
     `pendulum_existsUnique_stabilizingDARE_and_stein` (`PendulumBenchmark.lean`).

3. **Lemma 2 numerator grouping, uplink cross-term trace, and Cesàro `limsup` equivalence**
   (`IEEE_TCOM_V2_JH.tex`, Section III-A, Lemma 2, Eqs. (27)–(29), lines 378–398; Appendix B,
   Eqs. (50)–(57), lines 705–743).
   Three algebraic issues arise in Lemma 2 and its proof in Appendix B:
   - Rearranging $\mathbb{E}[\mathcal{L}(\mathbf{x}^u_{i,k+1}) \mid \dots] \le \zeta_i
     \mathbb{E}[\mathcal{L}(\mathbf{x}^u_{i,k}) \mid \hat{\mathbf{x}}^u_{i,k}]$ gives the state
     drift term $\|\mathbf{A}^c_i \hat{\mathbf{x}}^u_{i,k}\|_{\mathcal{Z}^{1/2}}^2 - \zeta_i
     \|\hat{\mathbf{x}}^u_{i,k}\|_{\mathcal{Z}^{1/2}}^2$ (`repairedStabilityNumerator`), whereas
     Eqs. (27)–(29) and Appendix B, Eqs. (50)–(57), group this difference as
     $\|(\mathbf{A}^c_i - \zeta_i \mathbf{I}_D)\hat{\mathbf{x}}^u_{i,k}\|_{\mathcal{Z}^{1/2}}^2
     \ge 0$ (`paperStabilityNumerator`), which reverses sign whenever
     $\|\mathbf{A}^c_i \hat{\mathbf{x}}^u_{i,k}\|_{\mathcal{Z}^{1/2}}^2 < \zeta_i
     \|\hat{\mathbf{x}}^u_{i,k}\|_{\mathcal{Z}^{1/2}}^2$.
   - Expanding $\mathbb{E}[\|\mathbf{A}^c_i \mathbf{e}^u + \mathbf{B}_i \mathbf{\Phi}_i
     \mathbf{e}^u\|_{\mathcal{Z}^{1/2}}^2] = \mathrm{Tr}[\mathbf{A}_i^\top \mathcal{Z} \mathbf{A}_i
     \mathcal{J}^u]$ in the open-loop regime minus $\mathrm{Tr}[(\mathbf{A}^c_i)^\top \mathcal{Z}
     \mathbf{A}^c_i \mathcal{J}^u + (\mathbf{B}_i \mathbf{\Phi}_i)^\top \mathcal{Z}
     (\mathbf{B}_i \mathbf{\Phi}_i) \mathbf{V}^u]$ in the sensing-loop regime yields uplink variance
     reduction $\mathrm{Tr}[(\mathbf{A}_i^\top \mathcal{Z} \mathbf{A}_i - (\mathbf{A}^c_i)^\top
     \mathcal{Z} \mathbf{A}^c_i)\mathcal{J}^u - (\mathbf{B}_i \mathbf{\Phi}_i)^\top \mathcal{Z}
     (\mathbf{B}_i \mathbf{\Phi}_i)\mathbf{V}^u]$ (`ulVarianceGain`), differing from
     $\mathrm{Tr}[(\mathbf{B}_i \mathbf{\Phi}_i)^\top \mathcal{Z} (\mathbf{B}_i \mathbf{\Phi}_i)
     (\mathcal{J}^u - \mathbf{V}^u)]$ in Appendix B, Eq. (51), by
     $+\mathrm{Tr}[((\mathbf{A}^c_i)^\top \mathcal{Z} \mathbf{B}_i \mathbf{\Phi}_i +
     (\mathbf{B}_i \mathbf{\Phi}_i)^\top \mathcal{Z} \mathbf{A}^c_i)\mathcal{J}^u]$
     (`ulVarianceGain_sub_paperUlDenom`).
   - Passing from per-step contraction Eq. (25) to Cesàro `limsup` inequalities unconditionally
     preserves the forward direction: per-step contraction implies Cesàro `limsup` dominance
     (`cesaroLimsup_le_of_forall_step`), and nonpositive time-averaged drift implies
     `cesaroLimsupReal m ≤ cesaroLimsupReal ξ` (`cesaroLimsupReal_le_of_drift_nonpos`). However,
     the converse time-averaged drift implication fails when the schedule indicator Cesàro mean
     `cesaroMean ξ` oscillates (`cesaroLimsupReal_drift_converse_oscillating_counterexample`), and
     the full equivalence requires constant variance gains and convergent Cesàro means.
   - *Counterexamples & repairs* (`LyapunovStability.lean`): `lemma2_forward_counterexample`,
     `lemma2_converse_counterexample`, `cesaroLimsupReal_drift_converse_oscillating_counterexample`,
     `ulVarianceGain_sub_paperUlDenom`, `repaired_joint_contraction_iff`,
     `repaired_ul_only_contraction_iff`, `repaired_dl_only_contraction_iff`,
     `repaired_coupled_contraction_iff`, `cesaroLimsup_le_of_forall_step`,
     `cesaroLimsupReal_le_of_drift_nonpos`, `cesaroLimsupReal_drift_nonpos_iff`,
     `cesaroLimsupReal_expected_drift_coupled_iff`, `cesaroLimsupReal_expected_drift_ul_only_iff`,
     and `cesaroLimsupReal_expected_drift_dl_only_iff`.

4. **Simultaneous decoupled and coupled lower bounds in Problem $\mathcal{P}2$**
   (`IEEE_TCOM_V2_JH.tex`, Section III-B, Eqs. (30), (30b)–(30d), lines 416–426).
   Problem $\mathcal{P}2$ imposes Eq. (30b) ($\bar{\alpha}^u_i \ge
   \overline{\mathcal{G}_{\mathrm{lb}}(\mathfrak{m}^u_{i,k})}$), Eq. (30c)
   ($\bar{\alpha}^d_i \ge \overline{\mathcal{G}_{\mathrm{lb}}(\mathfrak{m}^d_{i,k})}$), and
   Eq. (30d) ($\overline{\alpha^u_i \alpha^d_i} \ge
   \overline{\mathcal{G}_{\mathrm{lb}}(\mathfrak{m}_{i,k})}$) simultaneously. A decoupled schedule
   satisfying $\alpha^u_{i,k} \alpha^d_{i,k} = 0$ (e.g. alternating UL-only and DL-only slots) can
   satisfy every constraint of $\mathcal{P}1$ while having $\overline{\alpha^u_i \alpha^d_i} = 0 <
   \overline{\mathcal{G}_{\mathrm{lb}}(\mathfrak{m}_{i,k})}$; under coupled co-scheduling
   ($\alpha^d_{i,k} = \alpha^u_{i,k}$) with positive variance gains, all three repaired
   $\mathcal{P}2$ bounds hold.
   - *Counterexample & repairs* (`LyapunovStability.lean`):
     `isP1Feasible_decoupled_not_isP2Feasible_counterexample`,
     `cesaroLimsup_clampUnit_ul_le_of_isP1Feasible`,
     `cesaroLimsup_clampUnit_dl_le_of_isP1Feasible`, and
     `isP2Feasible_repaired_of_isP1Feasible_coupled`.

5. **Concave vs. convex Jensen direction in Problem $\mathcal{P}3$**
   (`IEEE_TCOM_V2_JH.tex`, Section IV, Eq. (32), Problem $\mathcal{P}3$, lines 439–449).
   Because $\mathcal{G}(\gamma) = \log(1 + \gamma)$ is strictly concave on $(-1, \infty)$, Jensen's
   inequality yields $\frac{1}{K} \sum_{k=1}^K \log(1 + \gamma_k) \le \log(1 + \frac{1}{K}
   \sum_{k=1}^K \gamma_k)$, so oscillating auxiliary sequences $\gamma_k$ satisfying
   $\bar{\beta} \le \bar{\gamma}$ can achieve a strictly smaller time-averaged cost
   $\overline{\mathcal{C}(\gamma_k)}$ than $\mathcal{C}(\bar{\beta}, \bar{\hat{P}})$. Constant
   auxiliaries embed $\mathcal{P}2$ values exactly, and convex nondecreasing cost functions satisfy
   the lower-bound direction $g(\bar{z}) \le \overline{g(\gamma)}$.
   - *Counterexample & repairs* (`DriftPlusPenalty.lean`): `p3_logCost_strict_gap_counterexample`,
     `strictConcaveOn_logCost`, `cesaroMean_logCost_le`, `isP3AuxFeasible_const_of_tendsto`, and
     `convex_cost_cesaroMean_ge`.

6. **Stationary-point maximization vs. endpoint minimization in subproblems $\mathcal{P}4.1$ and
   $\mathcal{P}4.2$** (`IEEE_TCOM_V2_JH.tex`, Section IV, Eqs. (37)–(40), lines 470–487).
   Subproblems $\mathcal{P}4.1$ and $\mathcal{P}4.2$ minimize $\mathcal{A}(\gamma) =
   V \omega \log(1 + \gamma) - Q \gamma$ on $[1, B_{\max}]$ and $[0, P^l_{\max}]$. For $V, \omega >
   0$, $\mathcal{A}$ is strictly concave ($\mathcal{A}''(\gamma) = -V \omega / (1 + \gamma)^2 < 0$),
   so the projected stationary-point formulas Eqs. (39) and (40) uniquely maximize
   $\mathcal{A}$ on $[\mathrm{lo}, \mathrm{hi}]$, whereas global minimization on $[\mathrm{lo},
   \mathrm{hi}]$ is achieved at an endpoint $\{\mathrm{lo}, \mathrm{hi}\}$.
   - *Counterexamples & repairs* (`DriftPlusPenalty.lean`):
     `paperAuxAoISol_not_isMinOn_counterexample`, `paperAuxPowerSol_not_isMinOn_counterexample`,
     `endpointAuxMin_le_auxSubproblemObj`, and `auxSubproblemObj_le_paperAuxSol`.

7. **Positive-weight idle-link regime in scheduling subproblem $\mathcal{P}4.5$**
   (`IEEE_TCOM_V2_JH.tex`, Section IV, Eqs. (44)–(45), lines 507–519).
   Subproblem $\mathcal{P}4.5$ minimizes $\sum_{i=1}^M (\alpha^u_i \mathbb{Q}^1_i +
   \alpha^d_i \mathbb{Q}^2_i + \alpha^u_i \alpha^d_i \mathbb{Q}^3_i + \mathcal{Q}^{l_1}_i)$ subject
   to $\alpha^l_i \in \{0, 1\}$ and $\sum_{i=1}^M \alpha^l_i \le 1$. The rule Eq. (45)
   (`paperActiveSchedule`, with `≤` tie-breaking on equality) enforces $\sum_{i=1}^M \alpha^l_i =
   1$; when positive power virtual queues make $\mathbb{Q}^1_i, \mathbb{Q}^2_i > 0$ dominate
   $\mathbb{Q}^3_i = -Q^C_i$, feasible idle schedules ($\sum_i \alpha^l_i = 0$) achieve a strictly
   smaller objective value. `paperActiveSchedule` is optimal over active schedules and globally
   optimal whenever $\mathbb{Q}^1_{j_1}, \mathbb{Q}^2_{j_2} \le 0$, while `exactOptimalSchedule`
   achieves unconditional global optimality across all 5 active/idle regimes when $Q^C_i \ge 0$ and
   yields exact joint global optimality of $(\alpha^*, P^*)$ for $\mathcal{P}4.3$.
   - *Counterexample & repairs* (`DriftPlusPenalty.lean`): `p45_positive_weight_idle_counterexample`,
     `p45Obj_paperActiveSchedule_le`, `p45Obj_exactOptimalSchedule_le`, and
     `p43Obj_joint_global_min`.

8. **Fourth eigenvalue digit transposition in the Section V inverted-pendulum matrix**
   (`IEEE_TCOM_V2_JH.tex`, Section V, Eq. (46), lines 545–559).
   Line 559 lists the approximate eigenvalues of $\mathbf{A}_i$ (`pendulumA`) as
   $\{3.85, 0.42, 0.92, 1.00\}$. Exact evaluation of $\det(\mu I_4 - \mathbf{A}_i)$ proves
   $0.42 \notin \sigma(\mathbf{A}_i)$ and localizes the four distinct real eigenvalues to
   $(3.85, 3.86)$, $\{1\}$, $(0.92, 0.93)$, and $(0.24, 0.25)$ ($0.2438\ldots$ written as $0.42$).
   Because the dominant eigenvalue exceeds $1$, open-loop spectral instability holds verbatim.
   - *Counterexample & localization* (`PendulumBenchmark.lean`):
     `notMem_spectrum_pendulumA_42_div_100`, `det_smul_one_sub_pendulumA`,
     `pendulumA_four_real_eigenvalues`, `isOpenLoopUnstable_pendulumA`, and
     `not_isSchurStable_pendulumA`.

## Source & Attribution

- **Title**: *Predictive Control and Communication Co-Design via Two-Way Gaussian Process Regression and AoI-Aware Scheduling*
- **Author(s)**: Abanoub M. Girgis, Jihong Park, Mehdi Bennis, Mérouane Debbah
- **Copyright**: Copyright © 2021 Abanoub M. Girgis, Jihong Park, Mehdi Bennis, Mérouane Debbah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.11647 (`arXiv:2101.11647v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Sections II–V and Appendices A–B of `IEEE_TCOM_V2_JH.tex`
  (`arXiv:2101.11647v1`) are formalized on upstream `Mathlib`, `TauCeti`, and `PaperLib`
  linear-algebra, control, Riccati/Stein, filtering, convexity, and Gaussian-process carriers.
  Where compiled equations or optimization steps in `arXiv:2101.11647v1` contain sign, grouping,
  Jensen-direction, or active-schedule discrepancies, both explicit counterexamples on genuine
  domain carriers and sharp amended theorems are proved; see `## Formalization Notes`.
- **Analytical Section V coverage**: Numerical Monte Carlo trajectory plots and empirical histograms
  in Section V (Figures 3–7, lines 561–676) are empirical evaluations rather than mathematical
  theorems; all analytical objects and properties in Section V (the four-dimensional linearized
  inverted-pendulum matrices, exact characteristic polynomial and four real eigenvalues, open-loop
  spectral instability, Kalman controllability, stabilizing DARE and discrete Stein Lyapunov
  solutions, infinite-horizon Kolmogorov Gaussian process realization, and multi-system $M = 2, 20$
  joint feasibility and scheduling/power optimality) are formalized in `PendulumBenchmark.lean`.

## Module Map

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2101_11647/ChannelEstimation.lean` | Secs. II-A–II-C, III-A–III-B | Discrete-time LTI plant (`plantNextState`), spectral open-loop instability (`IsOpenLoopUnstable`, `not_isSchurStable_of_isOpenLoopUnstable`), MIMO reception (`channelOutput`), Frobenius SNR (`channelSNR`), binary contention schedules (`IsBinarySchedule`, `IsAtMostOneScheduled`), AoI recursion and last reception epoch (`aoiStep`, `aoiSeq`, `lastRxEpoch_aoiSeq_eq`), linear MMSE estimator and Gauss–Markov trace/Loewner optimality (`mmseEstimate`, `mmseErrorCov`, `posSemidef_vecCov_linearEstimator_sub_mmseErrorCov`, `trace_mmseErrorCov_le_vecCov_linearEstimator`), logarithmic cost (`logCost`, `linkCommCost`), unit clamping (`clampUnit`), and Cesàro `limsup` (`cesaroMean`, `cesaroLimsup`, `cesaroLimsupReal`). |
| `Papers/arxiv_2101_11647/FeedbackActuation.lean` | Secs. II-E, III-A | Indicator-switched controller state (`controllerState`), LQR state feedback (`lqrAction`, `closedLoopMatrix`), existence and uniqueness of positive-definite stabilizing DARE and discrete Stein Lyapunov solutions (`existsUnique_posDef_isStabilizingDARE`, `existsUnique_posDef_steinLyapunov`), actuator and mirror action observations (`actuatorAction`, `controllerActionObs`), and four-regime wireless LTI state evolution (`openLoopNextState`, `sensingLoopNextState`, `actuatingLoopNextState`, `closedLoopNextState`, `regimeNextState`) with exact error-residual expansions. |
| `Papers/arxiv_2101_11647/GaussianProcess.lean` | Secs. II-C–II-D | Joint Gaussian MMSE conditional law, independence, and conditional expectation (`condDistrib_mmse_eq`, `indepFun_mmseError_channelOutput`, `condExp_mmse_eq`), squared-exponential plus periodic GPR covariance kernel (`seKernel`, `periodicKernel`, `gprKernel`) and Mercer positive semidefiniteness (`posSemidef_gprKernel`, `posDef_gprNoisyGramMatrix_gprKernel`), `IsGaussianProcess` joint law (`hasLaw_isGaussianProcess_gprJoint`), Gaussian posterior conditional law and conditional expectation (`gprPosteriorMean`, `gprPosteriorVar`, `condDistrib_gpr_eq`, `condExp_gpr_eq`), $L^2$ Gauss–Markov moments (`gprPredError_mean_variance_cov`), and diagonal error covariance (`gprPredCovDiag`, `vecCov_eq_gprPredCovDiag`). |
| `Papers/arxiv_2101_11647/LyapunovStability.lean` | Secs. III-A–III-B, Apps. A–B | Quadratic Lyapunov function and matrix-square-root weighted norm (`quadLyapunov`, `sqrtWeightedNormSq_eq_quadLyapunov`), Lemma 1 conditional and unconditional expectations (`lemma1_condExp_quadLyapunov`, `lemma1_integral_quadLyapunov_uncorrelated`), four-regime expected future Lyapunov value (`integral_quadLyapunov_regimeNextState`), Problem $\mathcal{P}1$ (`IsP1Feasible`), Lemma 2 per-step and Cesàro `limsup` contraction threshold equivalences alongside counterexamples (`repaired_joint_contraction_iff`, `repaired_coupled_contraction_iff`, `cesaroLimsupReal_expected_drift_coupled_iff`, `lemma2_forward_counterexample`, `lemma2_converse_counterexample`), and Problem $\mathcal{P}2$ clamped reformulation (`IsP2Feasible`, `isP2Feasible_repaired_of_isP1Feasible_coupled`, `isP1Feasible_decoupled_not_isP2Feasible_counterexample`). |
| `Papers/arxiv_2101_11647/DriftPlusPenalty.lean` | Sec. IV | Lindley virtual queues and pathwise/mean-rate stability (`virtualQueueStep`, `virtualQueueSeq`, `IsPathwiseRateStable`, `IsMeanRateStable`), Problem $\mathcal{P}3$ concave vs. convex Jensen analysis (`strictConcaveOn_logCost`, `p3_logCost_strict_gap_counterexample`, `convex_cost_cesaroMean_ge`), conditional Lyapunov drift-plus-penalty bounds (`twoLinkDriftPlusPenalty_le`, `condDriftPlusPenalty_le_ae`), auxiliary subproblems $\mathcal{P}4.1$–$\mathcal{P}4.2$ (`endpointAuxMin_le_auxSubproblemObj`, `auxSubproblemObj_le_paperAuxSol`), and joint power and UL-DL scheduling subproblems $\mathcal{P}4.3$–$\mathcal{P}4.5$ (`optimalTxPower`, `paperActiveSchedule`, `exactOptimalSchedule`, `p45Obj_paperActiveSchedule_le`, `p45Obj_exactOptimalSchedule_le`, `p43Obj_joint_global_min`). |
| `Papers/arxiv_2101_11647/PendulumBenchmark.lean` | Sec. V | 4D inverted-pendulum matrices (`pendulumA`, `pendulumB`, `pendulumInitState`), exact characteristic polynomial and four-eigenvalue localization (`det_smul_one_sub_pendulumA`, `pendulumA_four_real_eigenvalues`, `isOpenLoopUnstable_pendulumA`), Kalman controllability and stabilizing DARE/Stein witnesses (`isControllable_pendulum`, `pendulum_existsUnique_stabilizingDARE_and_stein`), infinite-horizon Kolmogorov GPR process measure (`gprCanonicalLaw`, `gprCanonicalLaw_sim_posterior`), and polymorphic multi-system joint non-vacuity (`pendulum_network_joint_nonvacuity`). |

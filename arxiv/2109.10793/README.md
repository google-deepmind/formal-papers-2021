# Formalization of *Physics-informed Neural Networks-based Model Predictive Control for Multi-link Manipulators* (`arXiv:2109.10793v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two mathematical formulation discrepancies identified while formalizing
Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger, *Physics-informed Neural
Networks-based Model Predictive Control for Multi-link Manipulators* (`arXiv:2109.10793v1`,
`NicKFU21.tex`). Each item cites the exact compiled LaTeX location,
provides a compiling Lean 4 counterexample satisfying all standing assumptions of the manuscript,
and points to the amended theorem proved in `Papers/arxiv_2109_10793/`.

---

### 1. Local vs. Global State Lipschitz Continuity for Global Carathéodory Existence on $\mathbb{T}$

- **Compiled source location (`arXiv:2109.10793v1`)**: `NicKFU21.tex`, Section 2
  (*Problem formulation*), Equations (1) and (2), lines 209–224 (*"We assume that $f$ is
  continuous and (locally) Lipschitz-continuous with respect to the state, such that the initial
  value problem (1) has a unique (weak) solution for each $\boldsymbol{u} \in
  L^\infty(\mathbb{T}, \mathcal{U})$, cf.~Sonntag (1989) [Thm.~54]. The corresponding solution
  operator (also called flow) that maps the control and initial value to the solution at time
  $t \ge t_0$, is denoted with $\boldsymbol{\varphi}(t, \boldsymbol{u}, \boldsymbol{x}_0) =
  \boldsymbol{x}(t)$."*).
- **Note**: Continuity of $\boldsymbol{f}$ together with *local* Lipschitz continuity in the
  state guarantees **uniqueness** of Carathéodory (weak/integral) solutions on any interval
  $[t_0, T] \subseteq \mathbb{T}$ on which a solution exists, as well as *local* existence on a
  sufficiently small neighborhood of $t_0$ (which is what Sontag, *Mathematical Control Theory*,
  Theorem 54 establishes). However, local Lipschitz continuity in the state does not prevent
  finite-time blow-up before reaching a prescribed time $t \in \mathbb{T}$ ($t > t_0$). For example,
  on $\mathbb{T} = [0, 2]$ with $t_0 = 0$, $n = m = 1$, $\mathcal{X} = \mathbb{R}$,
  $\mathcal{U} = [-1/2, 1/2]$, smooth locally Lipschitz field $f(x, u) = x^2$, initial state
  $x_0 = 1$, and constant control $u \equiv 0 \in L^\infty([0, 2], [-1/2, 1/2])$, the unique local
  trajectory $x(t) = (1 - t)^{-1}$ blows up as $t \to 1^-$, so no Carathéodory solution exists across
  $[0, 2]$. Global existence of a unique Carathéodory solution across an arbitrary compact horizon
  $[t_0, T] \subseteq \mathbb{T}$ for every $\boldsymbol{u} \in L^\infty([t_0, T], \mathcal{U})$
  holds when $\boldsymbol{f}(\cdot, \boldsymbol{v})$ is uniformly Lipschitz in the state.
- **Lean counterexample (`ControlSystem.lean`)**:
  - `Papers.arxiv_2109_10793.contDiff_riccatiControlField`,
    `Papers.arxiv_2109_10793.locallyLipschitz_of_contDiff`,
    `Papers.arxiv_2109_10793.isAdmissibleControlOn_zero_riccati`, and
    `Papers.arxiv_2109_10793.not_exists_isCaratheodorySolutionOn_riccati` prove that
    `riccatiControlField` ($f(x, u) = x_0^2$ on `EuclideanSpace ℝ (Fin 1)`) is $C^\infty$ (hence
    continuous and locally Lipschitz in the state on bounded sets) and $u \equiv 0$ belongs to
    $L^\infty([0, 2], \overline{B}(0, 1/2))$, yet no Carathéodory solution exists on $[0, 2]$ from
    $x_0 = 1$.
- **Amended statements (`ControlSystem.lean`)**:
  - **Uniqueness under local Lipschitz continuity**:
    `Papers.arxiv_2109_10793.eqOn_of_isCaratheodorySolutionOn_locallyLipschitz` proves that local
    Lipschitz continuity in the state on bounded sets together with $\boldsymbol{u} \in
    L^\infty([t_0, T])$ suffices for uniqueness of Carathéodory solutions on $[t_0, T]$.
  - **Global existence and uniqueness under uniform state Lipschitz continuity**:
    `Papers.arxiv_2109_10793.existsUnique_caratheodory_Icc` and
    `Papers.arxiv_2109_10793.isCaratheodorySolutionOn_controlFlow` prove global existence and
    uniqueness on $[t_0, T]$ when $\boldsymbol{f}$ is jointly continuous and uniformly Lipschitz in
    the state.

---

### 2. Initial-Time Offset $t_0$ in the Shifted Control Input and Sampled-Data Transition (4)

- **Compiled source location (`arXiv:2109.10793v1`)**: `NicKFU21.tex`, Section 3
  (*Methods*), Equation (4), lines 266–271 (*"For
  simplicity we choose an equidistant time grid, i.e., $t_k = k\tau + t_0$ with constant sampling
  period $\tau > 0$. Introducing the shifted input $\boldsymbol{u}_k \coloneqq \boldsymbol{u}(\cdot +
  k\tau)$ for $k = 0, 1, \ldots, N - 1$ we thus obtain $\boldsymbol{x}_{k+1} =
  \boldsymbol{\varphi}(\tau, \boldsymbol{u}_k, \boldsymbol{x}_k)$ with $\boldsymbol{x}_k =
  \boldsymbol{x}(t_k)$ for $k = 0, 1, \ldots, N$."*; compare Section 2, lines 216, 219, 223, and
  Section 3.3, line 368).
- **Note**: In Section 2 (Equations (1) and (2)), $t_0 \in
  \mathbb{T}$ is a general initial time and $\boldsymbol{\varphi}(t, \boldsymbol{u}, \boldsymbol{x}_0)
  = \boldsymbol{x}(t)$ denotes the solution at time $t \ge t_0$ initialized at $t_0$. In Section 3,
  the equidistant grid retains general $t_0$ via $t_k = k\tau + t_0$, whereas the shifted input
  $\boldsymbol{u}_k \coloneqq \boldsymbol{u}(\cdot + k\tau)$ omits $+ t_0$ and
  Equation (4) evaluates $\boldsymbol{\varphi}$ at $\tau$ rather than over an
  elapsed duration $\tau$ from $t_0 = 0$. Whenever $t_0 \ne 0$:
  1. For $s \in [0, \tau]$, $\boldsymbol{u}_k(s) = \boldsymbol{u}(s + k\tau)$ samples
     $\boldsymbol{u}$ on $[k\tau, (k+1)\tau]$ rather than $[t_k, t_{k+1}] = [t_0 + k\tau,
     t_0 + (k+1)\tau]$.
  2. If $\boldsymbol{\varphi}$ is initialized at $t_0$ as in Equation (2), evaluating at
     $t = \tau$ fails $t \ge t_0$ whenever $\tau < t_0$ (and evolves for duration $\tau - t_0 \ne
     \tau$ when $0 < t_0 < \tau$).
- **Lean counterexample (`Discretization.lean`)**:
  - `Papers.arxiv_2109_10793.contDiff_integratorControlField`,
    `Papers.arxiv_2109_10793.lipschitzWith_integratorControlField`,
    `Papers.arxiv_2109_10793.isAdmissibleControlOn_stepAtOneControl`, and
    `Papers.arxiv_2109_10793.nonzero_init_literalShiftedInput_discrepancy` consider the smooth,
    uniformly state-Lipschitz scalar integrator $f(x, u) = u$ on `EuclideanSpace ℝ (Fin 1)` with
    initial time $t_0 = 1$, sampling period $\tau = 1/5 > 0$, initial state $x_0 = 0$, and admissible
    step control $u(t) = \mathbf{1}_{[1, \infty)}(t) \in L^\infty([1, 6/5], [0, 1])$. The unique
    Carathéodory trajectory satisfies $x(t_1) = x(6/5) = 1/5 \ne 0$, whereas at $k = 0$ both the
    elapsed-time flow and the $t_0$-initialized flow driven by the literal shifted input
    `literalShiftedInput u (1/5) 0` evaluate to $0 \ne x(t_1)$.
- **Amended statements (`Discretization.lean`)**:
  - Defining the initial-time-aware shifted input `Papers.arxiv_2109_10793.shiftedInput` by
    $\boldsymbol{u}_k(s) \coloneqq \boldsymbol{u}(s + t_k) = \boldsymbol{u}(s + k\tau + t_0)$ (which
    reduces definitionally to `literalShiftedInput` at $t_0 = 0$ via
    `Papers.arxiv_2109_10793.shiftedInput_zero_init`) and using the elapsed-time solution operator
    `Papers.arxiv_2109_10793.elapsedFlow` ($\Delta t \ge 0$ initialized at $0$),
    `Papers.arxiv_2109_10793.caratheodory_step_eq_elapsedFlow` and
    `Papers.arxiv_2109_10793.caratheodory_grid_eq_stateRollout` prove the exact sampled-data cocycle
    identity $\boldsymbol{x}(t_{k+1}) = \boldsymbol{\varphi}_{\mathrm{elapsed}}(\tau,
    \boldsymbol{u}_k, \boldsymbol{x}(t_k))$ for all $t_0 \in \mathbb{R}$, $\tau \ge 0$, and
    $k < N$ (with literal $t_0 = 0$ specialization
    `Papers.arxiv_2109_10793.caratheodory_grid_zero_init_eq_literal`).

## Source & Attribution

- **Title**: *Physics-informed Neural Networks-based Model Predictive Control for Multi-link Manipulators*
- **Authors**: Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger
- **Source**: https://arxiv.org/abs/2109.10793 (`arXiv:2109.10793v1`, submitted 2021-09-22)
- **Copyright**: Copyright © 2021 Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of `CC BY 4.0`, the original work is licensed "as-is" and "as-available", without warranties or conditions of any kind.
- **Modifications & Adaptation**: These Lean 4 modules (`Papers/arxiv_2109_10793/*.lean`) together with `README.md` constitute an AI-generated mathematical formalization adapted from the `arXiv:2109.10793v1` LaTeX manuscript (`NicKFU21.tex`).
- **Non-Endorsement**: Nothing in this formalization or documentation implies endorsement, approval, or sponsorship by the original authors or licensors.

---

## Scope

Every declaration in `Papers.arxiv_2109_10793` is proved in Lean under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external axiomatized pillars,
or open-conjecture hypotheses.

- **Formalized mathematical content**:
  - **Section 1 (Notation)**: Positive-semidefinite weighted Euclidean seminorm
    $\|\boldsymbol{x}\|_{\boldsymbol{Q}} = \sqrt{\boldsymbol{x}^\top \boldsymbol{Q} \boldsymbol{x}}$
    on `EuclideanSpace ℝ (Fin n)`, positive-semidefinite Cauchy–Schwarz and triangle inequalities,
    kernel characterization, and bundled `Seminorm ℝ (EuclideanSpace ℝ (Fin n))`.
  - **Section 2 (*Problem formulation*)**: Continuous-time nonlinear control systems
    (1) with $L^\infty(\mathbb{T}, \mathcal{U})$ inputs (`MeasureTheory.MemLp _ ⊤`), Carathéodory
    uniqueness under local state Lipschitz continuity, global Carathéodory existence and uniqueness
    under uniform state Lipschitz continuity, finite-time Riccati blow-up counterexample under local
    Lipschitz continuity alone, the implicit differential-algebraic residual (3), the 2-DOF
    multi-link manipulator Euler–Lagrange equations and $4 \times 4$ block-descriptor reformulation,
    exact equivalence with (3) for nonsingular mass matrices $\boldsymbol{M}(\boldsymbol{q})$, and
    the concrete smooth positive-definite 2-DOF serial robot `powerCubeManipulator` (using
    representative synthetic 2-DOF parameters to instantiate the symbolic equations of motion, as
    `NicKFU21.tex` cites external references without tabulating explicit numerical PowerCube model
    coefficients).
  - **Section 3 intro (*Methods*) & Section 3.3 (*PINN-based MPC*)**:
    Equidistant time grids $t_k = k\tau + t_0$, initial-time-aware vs. literal shifted control inputs
    and exact sampled-data Carathéodory cocycle rollout (4), zero-order-hold controls, isometric
    linear embedding of $\mathbb{R}^m$ into $L^\infty([0, \tau], \mathbb{R}^m)$, $C^\infty$
    smoothness of state trajectories on open sampling intervals $(t_k, t_{k+1})$, and corner
    nondifferentiability at control-switching times.
  - **Sections 3.2 (*Physics-Informed Neural Networks*), 3.3 (*PINN-based MPC*) & 4.2 (*PINN in self-loop prediction*)**:
    Euclidean flat weight parameterization $\boldsymbol{\omega} \in \mathbb{R}^p$ of feedforward
    `NeuralNetwork.ANNChain` architectures, joint $C^\infty$ smoothness of `Real.tanh`-activated
    PINN surrogate flows `tanhPinnFlow`, Section 4.1's 4-layer width-64 topology
    `section4PinnTemplate` ($9092$ parameters), data, physics, and combined collocation losses
    $L(\boldsymbol{\omega}) = L_{\mathrm{data}}(\boldsymbol{\omega}) +
    L_{\mathrm{phys}}(\boldsymbol{\omega})$, implicit residual scaling, ODE-free $t = 0$ initial
    training targets, Grönwall flow-approximation bounds, self-loop discrete Grönwall error
    accumulation with 20-step sharpness witness, and joint-angle mean absolute error.
  - **Sections 1, 3.1 (*Nonlinear Model Predictive Control*), 3.3 (*PINN-based MPC*), 4.1 (*Network topology and training*) & 4.3 (*PINN in closed-loop*)**:
    Quadratic tracking stage cost (5) and Section 4.3 angle-only specialization under
    $\boldsymbol{Q} = \mathrm{diag}(1, 1, 0, 0)$ and $\boldsymbol{R} = \mathrm{diag}(10^{-6},
    10^{-6})$, moving-horizon optimal control problem (6) and Weierstrass existence of optimal
    control sequences, receding-horizon closed-loop feedback trajectories, adjoint-free forward
    sensitivity Fréchet derivative recursion for PINN-based NMPC, supplementary surrogate-vs-nominal
    objective perturbation and suboptimality bounds (both global `LipschitzWith` and bounded-domain
    `LipschitzOnWith` formulations, including explicit instantiation to the quadratic stage cost (5)
    on closed balls and `section4StateBox`), 7-dimensional Latin Hypercube Sampling stratification
    and univariate marginal quadrature bounds ($M_{\mathrm{phys}} = 20000$ on $[0,
    \widetilde{\tau}] \times \mathcal{X} \times \mathcal{U}$), explicit Euler Schur instability at
    $h = \tau = 0.2\,\mathrm{s}$ vs. 10-substep stability at $h = 0.02\,\mathrm{s}$ (illustrated on a
    representative underdamped joint mode $\zeta = 1/2, \omega_0 = 10$ alongside the general sharp
    threshold $h < 2\zeta/\omega_0$), and joint intended-domain non-vacuity verification.
- **Outside formalization scope**: Execution of the external TensorFlow / L-BFGS 800,000-epoch
  numerical optimization code (`doi:10.5281/zenodo.5520662`), empirical RK45 plant simulation and
  Apple M1 execution-time benchmarks in Table 1 (*PINN in closed-loop*), and external figure
  graphics (`img/schunk_scematic.pdf_tex`, `MPC_scheme.pdf`, `PINN.pdf`, `PINN_self_loop.pdf`,
  `PINN_closed_loop.pdf`, `control_robot_mpc_PINN_ol_u.pdf`, `control_robot_mpc_PINN_ol.pdf`,
  `trajectory.pdf`, `control_robot_mpc_PINN.pdf`, `control_robot_mpc_PINN_error.pdf`, and
  `control_robot_mpc_PINN_u.pdf`), which are not included in the staged LaTeX source archive.

---

## Section-to-Module Mapping

All declarations reside in `namespace Papers.arxiv_2109_10793`.

| Manuscript Section (`arXiv:2109.10793v1`) | Lean 4 Module | Key Contents |
|:--- |:--- |:--- |
| Section 1 (Notation) & Section 2 (*Problem formulation*) | `Papers.arxiv_2109_10793.ControlSystem` | `weightedSeminorm`, `weightedMatrixSeminorm`, `IsAdmissibleControlOn`, `IsCaratheodorySolutionOn`, `existsUnique_caratheodory_Icc`, `not_exists_isCaratheodorySolutionOn_riccati`, `controlFlow`, `elapsedFlow`, `daeResidual`, `ManipulatorEquation`, `powerCubeManipulator` |
| Section 4.1 (*Network topology and training*) & Section 4.3 (Table 1) | `Papers.arxiv_2109_10793.SamplingAndEuler` | `euclidBox`, `section4StateBox`, `section4ControlBox`, `section4SamplingBox`, `IsLatinHypercubeSample`, `midpointLHS`, `abs_mean_sub_integral_div_le_of_isLatinHypercubeSample`, `section4Q`, `section4R`, `eulerSubstepPropagator`, `isSchurStable_eulerJointStepMatrix_iff` |
| Section 3 intro (*Methods*) & Section 3.3 (*PINN-based MPC*) | `Papers.arxiv_2109_10793.Discretization` | `timeGrid`, `literalShiftedInput`, `shiftedInput`, `nonzero_init_literalShiftedInput_discrepancy`, `caratheodory_grid_eq_stateRollout`, `zohControl`, `zohStep`, `constControlLp`, `contDiffOn_Ioo_of_isCaratheodorySolutionOn_zoh`, `not_differentiableAt_timeGrid_of_zoh_jump` |
| Sections 3.2 (*Physics-Informed Neural Networks*), 3.3 & 4.2 (*PINN in self-loop prediction*) | `Papers.arxiv_2109_10793.PhysicsInformedSurrogate` | `chainOfWeights`, `tanhPinnFlow`, `contDiff_tanhPinnFlow`, `section4PinnTemplate`, `pinnResidual`, `pinnDataLossVal`, `pinnPhysLossVal`, `pinnCombinedLoss`, `norm_surrogate_sub_flowOfLipschitz_le`, `selfLoopRollout`, `norm_selfLoopRollout_sub_le`, `jointAngleMAE` |
| Sections 1, 3.1 (*Nonlinear Model Predictive Control*), 3.3 & 4.3 (*PINN in closed-loop*) | `Papers.arxiv_2109_10793.ModelPredictiveControl` | `quadraticStageCost`, `lipschitzOnWith_quadraticStageCost_closedBall`, `quadraticStageCost_section4`, `horizonRollout`, `mpcHorizonCost`, `IsOptimalMpcSequence`, `exists_isOptimalMpcSequence`, `closedLoopMpcTrajectory`, `rolloutSensitivity`, `hasFDerivAt_pinnQuadraticMpcHorizonCost`, `abs_mpcHorizonCost_sub_le_on`, `mpcHorizonCost_nominal_of_surrogate_isMinOn_le_on`, `section4_powerCube_pinn_mpc_nonvacuity` |

See `## Formalization Notes` for details on the two compiled-source statement
discrepancies and their repaired counterparts.

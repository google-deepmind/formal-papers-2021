# Solving Bang-Bang Problems Using The Immersed Interface Method and Integer Programming

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryan H. Vogt and Sarah Strikwerda, *Solving Bang-Bang Problems Using The
Immersed Interface Method and Integer Programming* (`arXiv:2104.08649`, version `v1`).

## Formalization Notes

The notes below record statement discrepancies and implicit regularity conventions encountered while
formalizing Ryan H. Vogt and Sarah Strikwerda, *Solving Bang-Bang Problems Using The Immersed
Interface Method and Integer Programming* (`arXiv:2104.08649`, version `v1`), together with the
corresponding Lean 4 verification theorems in `Papers/arxiv_2104_08649/`.

### 1. Forward State IIM Correction Evaluation Point (Section 3, Eq. (18))

- **Source location**: Section 3, Eq. (18).
- **Note**: Eq. (18) prints the forward state IIM correction at an irregular grid point
  $t_n \le \alpha_i \le t_{n+1}$ as
  $$\bar{C}^n = \frac{1}{\Delta t}\Bigl(q_i + \bigl(-K q_i + C[w]_{t=\alpha_i} + [f]_{t=\alpha_i}\bigr)(t_n - \alpha_i)\Bigr),$$
  evaluating the linear derivative-jump term at $t_n - \alpha_i$ rather than $t_{n+1} - \alpha_i$.
  In the Taylor expansion (Eq. (16)) that precedes Eq. (18), $T(t_{n+1})$ is expanded from
  the $+$ side about $\alpha_i$ using $(t_{n+1} - \alpha_i)$ and $T(t_n)$ is expanded from the $-$
  side about $\alpha_i$ using $(t_n - \alpha_i)$; eliminating $T^+(\alpha_i)$ and
  $\frac{dT}{dt}^+(\alpha_i)$ in terms of $T^-(\alpha_i)$ and $\frac{dT}{dt}^-(\alpha_i)$ yields
  the jump coefficient $(t_{n+1} - \alpha_i)$.
- **Formalization & Counterexample**: `stateIIMCorrection` uses $(t_{n+1} - \alpha_i)$ to achieve
  $\mathcal{O}(\Delta t)$ local truncation error (`abs_stateLocalDefect_le_of_exactState`).
  `printedStateIIMCorrection` records the printed formula with $(t_n - \alpha_i)$, and
  `Papers.arxiv_2104_08649.erratum1_printed_stateIIM_defect_ge` proves that for $N = 2$, $K = 1$,
  $C = 3$, $T_s = 0$, $T_0 = 0$, $f = 0$, $t_{\mathrm{final}} = 1$, $v = (0, 1)$, and every odd
  grid $N_t = 2 m + 1$ ($m \ge 1$), the printed scheme incurs local truncation defect $\ge 3/2$ at
  the irregular step $m$ and fails to converge as $\Delta t \to 0$.

### 2. Backward Adjoint Finite-Difference Sign and Moment System (Section 4)

- **Source location**: Section 4 (unnumbered regular and irregular adjoint finite-difference
  displays and undetermined-coefficient moment system following Eqs. (19)–(20)).
- **Note**:
  1. The regular backward difference display for the strong adjoint equation
     $-\frac{d\lambda}{dt} = -K\lambda - (T - \hat{T}) + g$ (Eq. (7)) prints
     $$\frac{\lambda^n - \lambda^{n-1}}{\Delta t} = -K\lambda^n - (T^n - \hat{T}^n) + g^n + \mathcal{O}(\Delta t),$$
     omitting the leading minus sign in front of $(\lambda^n - \lambda^{n-1})/\Delta t$ (so the
     scheme approximates $+\frac{d\lambda}{dt}$ rather than $-\frac{d\lambda}{dt}$).
  2. The irregular backward difference display at the end of Section 4 prints
     $$\frac{\lambda^n - \lambda^{n-1}}{\Delta t} + \bar{C}^{n,\lambda} = -K\lambda^n - (T^n - \hat{T}^n) + g^n + \mathcal{O}(\Delta t),$$
     dropping the same leading minus sign on $(\lambda^n - \lambda^{n-1})/\Delta t$; the
     sign-consistent irregular equation is
     $-\frac{\lambda^n - \lambda^{n-1}}{\Delta t} + \bar{C}^{n,\lambda} = -K\lambda^n - (T^n - \hat{T}^n) + g^n + \mathcal{O}(\Delta t)$,
     matching the weights $c_1^{n,\lambda} = -1/\Delta t$, $c_2^{n,\lambda} = 1/\Delta t$.
  3. The second undetermined-coefficient moment equation for
     $c_1^{n,\lambda} = -1/\Delta t$, $c_2^{n,\lambda} = 1/\Delta t$ prints
     $$c_1^{n,\lambda}(t_n - \alpha_i) + c_2^{n,\lambda}(t_{n-1} - \alpha_i) = 1,$$
     whereas substituting $c_1^{n,\lambda} = -1/\Delta t$, $c_2^{n,\lambda} = 1/\Delta t$ with
     $t_n - t_{n-1} = \Delta t$ yields $-1$ (corresponding to expanding $+\frac{d\lambda}{dt}^+(\alpha_i)$
     via $c_1^{n,\lambda}\lambda^n + c_2^{n,\lambda}\lambda^{n-1} = -\frac{d\lambda}{dt}^+(\alpha_i)$).
- **Formalization & Counterexamples**: `adjointIIMStep` and `adjointIIMCorrection` use the
  sign-consistent regular and irregular backward schemes and moment condition
  (`abs_adjointLocalDefect_le_of_exactAdjoint`).
  `Papers.arxiv_2104_08649.erratum2_printed_adjoint_regular_defect_witness` proves that for
  $N = 1$, $K = 1$, $C = 1$, $T_s = 0$, $T_0 = 0$, $f = 0$, $\hat{T} = -1$, $g = 0$,
  $t_{\mathrm{final}} = 1$, $v = (0)$, and all $N_t \ge 2$, the printed regular equation has
  truncation defect $> 3/2$ at $t = 1$; `erratum2_printed_adjoint_weights_mismatch` proves
  $c_1^{n,\lambda}(t_n - \alpha) + c_2^{n,\lambda}(t_{n-1} - \alpha) = -1 \ne 1$ for every
  $\Delta t > 0$.

### 3. Exact Solution Formula for the Alternating Control Benchmark (Section 9, Eq. (30))

- **Source location**: Section 9, Eq. (30).
- **Note**: For the alternating control $v_i = 1$ ($i$ odd), $v_i = 0$ ($i$ even) (Eq. (29)) on
  $[0, 10]$ ($N = 10$, $K = 1$, $C = 3$, $T_0 = 70$, $T_s = 50$, $f = 0$), Eq. (30) prints
  $$T_{\mathrm{true}}(t) = \begin{cases}
    T_0 e^{-Kt} + T_s - T_s e^{-Kt} + \frac{C}{K} - \frac{C}{K} e^{-Kt}, & t \in \Omega_i,\ i \text{ odd}, \\
    T_0 e^{-Kt} + T_s - T_s e^{-Kt}, & t \in \Omega_i,\ i \text{ even},
  \end{cases}$$
  which resets the initial state at every switching point $\tau_i$ rather than propagating the
  continuous ODE state $T(\tau_i)$ from the preceding interval. As a result, the printed formula
  is discontinuous across every switching point $\tau_i$ and does not solve the state ODE on
  $\Omega_i$ for $i \ge 2$.
- **Formalization & Counterexamples**: `altExactState_piece_recurrence` proves the exact
  continuous piece-by-piece recurrence
  $T(t) = T(\tau_i) e^{-K(t - \tau_i)} + (T_s + (C/K) v_i)(1 - e^{-K(t - \tau_i)})$.
  `Papers.arxiv_2104_08649.erratum3_printedAltStateFormula_jump_at_one` proves that the printed
  formula `printedAltStateFormula` has a nonzero jump $-3(1 - e^{-1}) \ne 0$ at $t = 1$ (whereas
  `exactState` has jump $0$), and `erratum3_printedAltStateFormula_ne_exactState` proves that the
  two disagree at $t = 3/2$.

### 4. Variational Boundary Condition, Integrability, Mesh Spacing, and Notation Notes

- **Essential test-function condition in weak adjoint equation (Section 2, Eq. (5))**: Eq. (5)
  states the weak adjoint equation for all $\tilde{T} \in H^1(\Omega)$ without noting the essential
  condition $\tilde{T}(0) = 0$ required by the fixed initial state $T(0) = T_0$. Varying
  $T + \varepsilon \tilde{T}$ in $\mathcal{L}$ with $\lambda(t_{\mathrm{final}}) = 0$ yields the
  boundary term $-\lambda(0)\tilde{T}(0)$ (`hasDerivAt_controlLagrangian_state_general`), which
  vanishes when $\tilde{T}(0) = 0$ (`hasDerivAt_controlLagrangian_state`).
- **Piecewise continuity and integrability on closed pieces (Sections 1–2)**:
  Sections 1–2 write $f, g \in C(\Omega_i \setminus \partial\Omega_i)$; the formalization assumes
  interval integrability on $[0, t_{\mathrm{final}}]$ for integral solutions and continuous
  extensions onto the closed intervals $[\tau_i, \tau_{i+1}]$ where piecewise-$C^1$/$C^2$ regularity
  is invoked, together with $\hat{T} \in L^2(0, t_{\mathrm{final}})$ for the tracking objective.
- **Resolved-mesh spacing and half-open switching assignment (Sections 3–5, Proposition 1)**:
  Sections 3–4 define irregular grid points via the closed inequalities $t_n \le \alpha_i \le t_{n+1}$
  (forward state) and $t_{n-1} \le \alpha_i \le t_n$ (backward adjoint). When a switching point
  $\alpha_i$ aligns with a mesh node, the closed condition would assign $\alpha_i$ to both adjacent
  steps and double-count the interface jump; likewise, Proposition 1 requires at most one switching
  point per time step. The formalization makes explicit the resolved-mesh condition
  $\Delta t \le \min_i (\tau_{i+1} - \tau_i)$ (`switchingPoint_unique_in_step`) together with
  half-open switching assignment $\alpha_i \in [t_n, t_{n+1})$ for the forward state scheme
  (`IsStateIrregular`) and $\alpha_i \in (t_{n-1}, t_n]$ for the backward adjoint scheme
  (`IsAdjointIrregular`), ensuring each switching point is accounted for in exactly one step.
- **Subinterval step size in discrete gradient (Section 7, Eq. (28))**: Eq. (28) writes
  $\Delta t / 2$ inside the sum over $N_t^i$ steps on $\Omega_i$; `discreteGradComponent` and
  `discreteGradComponentSeq` parameterize the subinterval step explicitly by
  $(\tau_{i+1} - \tau_i) / N_t^i$, coinciding with the global step $\Delta t$ when global mesh
  nodes align with $\tau_i$ and $\tau_{i+1}$.
- **Symbol overloading (`T` vs `tFinal`)**: Sections 1–2 reuse `T` for $t_{\mathrm{final}}$ in
  $|\Omega_i| = T / N$ (Section 1) and $\lambda(T) = 0$ (Eq. (7)); the formalization uses `tFinal`
  for the terminal time and `T` for the state trajectory.

## Source & Attribution

- **Title**: *Solving Bang-Bang Problems Using The Immersed Interface Method and Integer Programming*
- **Author(s)**: Ryan H. Vogt, Sarah Strikwerda
- **Copyright**: Copyright © 2021 Ryan H. Vogt, Sarah Strikwerda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.08649 (`arXiv:2104.08649v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, variational identities, finite-difference consistency/stability/convergence
theorems, block linear system equivalences, composite trapezoidal error bounds, steepest-descent
binary trust-region guarantees, benchmark recurrences, and formalization notes counterexample proofs are
formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content (Sections 1–10)**:
  - Model bang-bang temperature-tracking optimal control problem (Eqs. (1)–(2)),
    restricted strong state (Eq. (6)) and adjoint (Eq. (7)) ODEs,
    continuous piecewise-$C^1$ integral solutions, piecewise-$C^2$ regularity, and exact interface
    jump identities.
  - Formal Lagrangian (Section 2, Eq. (3)), weak state and adjoint formulations (Eqs. (4)–(5)),
    Gateaux variational derivatives, and reduced-space Fréchet and Hilbert gradients (Eq. (8)).
  - Augmented Immersed Interface Method (IIM) forward state (Section 3, Eqs. (9)–(18)) and
    backward adjoint (Section 4, Eqs. (19)–(20)) finite-difference schemes, Proposition 1
    first-order local truncation error and consistency, discrete Grönwall stability, and global
    $\mathcal{O}(\Delta t)$ convergence (Section 5).
  - Augmented state and adjoint block matrix systems (Section 6, Eqs. (21)–(22)),
    invertibility, and exact equivalence with the forward and backward IIM rollouts.
  - Composite trapezoidal discretizations $\hat{J}^{\Delta t}$ and $(g_{\Delta t})_i$ (Section 7,
    Eqs. (23)–(28)), $\mathcal{O}(\Delta t^2)$ quadrature convergence on exact piecewise-$C^2$
    trajectories, and coupled $\mathcal{O}(\Delta t)$ convergence on numerical IIM rollouts.
  - Steepest-descent binary trust-region method (Section 8, Algorithm 1):
    binary feasibility preservation, monotone objective descent, unconditional finite termination,
    and $1$-opt stationarity at termination.
  - Continuous-relaxation rounding heuristic, exact alternating benchmark piece recurrence
    (Section 9, Eqs. (29)–(30)), general vector-valued constraint Lagrangian (Section 10,
    Eqs. (31)–(32)), and formal witnesses for typographical discrepancies in `arXiv:2104.08649v1`
    (see `## Formalization Notes`).
- **Non-theorem simulation logs**: Numerical convergence-rate tables (Tables 1–2), empirical CPU
  runtime benchmarks (Table 3), trust-region objective reduction benchmarks (Table 4), and external
  plot files (Figures 1–3; `plots/*.png`, `plots/*.pdf`, not included in the arXiv source archive)
  are empirical simulation outputs rather than mathematical theorems.

## Module Structure

### Paper Formalization (`Papers/arxiv_2104_08649/`)

- [`Papers/arxiv_2104_08649.lean`](Papers/arxiv_2104_08649/): Root export module
  (`Papers.arxiv_2104_08649`) importing all six paper modules.
- [`Papers/arxiv_2104_08649/ModelProblem.lean`](Papers/arxiv_2104_08649/ModelProblem.lean):
  Partition nodes, piecewise-constant control `bangControl`, exact integral solutions `exactState`
  and `exactAdjoint`, piecewise-$C^2$ bounds, jump identities, and reduced objective
  `reducedTrackingObj`.
- [`Papers/arxiv_2104_08649/LagrangianGradient.lean`](Papers/arxiv_2104_08649/LagrangianGradient.lean):
  Formal Lagrangian `controlLagrangian`, weak state/adjoint equations, Gateaux variations, and
  reduced-space Fréchet/Hilbert gradients.
- [`Papers/arxiv_2104_08649/ImmersedInterfaceSchemes.lean`](Papers/arxiv_2104_08649/ImmersedInterfaceSchemes.lean):
  Forward state and backward adjoint IIM corrections and rollouts, Proposition 1 local truncation
  error bounds, discrete Grönwall stability, global $\mathcal{O}(\Delta t)$ convergence, and
  formalization notes witnesses for Sections 3–4.
- [`Papers/arxiv_2104_08649/DiscreteBlockSystems.lean`](Papers/arxiv_2104_08649/DiscreteBlockSystems.lean):
  Block matrix formulations for the augmented state and adjoint systems, invertibility, and
  equivalence with the IIM rollouts.
- [`Papers/arxiv_2104_08649/DiscreteObjectiveGradient.lean`](Papers/arxiv_2104_08649/DiscreteObjectiveGradient.lean):
  Composite trapezoidal discretizations of the objective and reduced gradient,
  $\mathcal{O}(\Delta t^2)$ quadrature error bounds, and $\mathcal{O}(\Delta t)$ coupled IIM error
  bounds.
- [`Papers/arxiv_2104_08649/TrustRegionAndBenchmarks.lean`](Papers/arxiv_2104_08649/TrustRegionAndBenchmarks.lean):
  Algorithm 1 trust-region trajectory properties, relaxation rounding heuristic, alternating
  benchmark recurrence, general vector-valued Lagrangian, and formalization notes witness for
  Section 9.

### Reusable Library Extensions (`PaperLib/`)

- `PaperLib/NumericalAnalysis/FiniteDifference/ImmersedInterface.lean`: One-sided limits and
  jump operators, undetermined-coefficients two-point IIM weights, jump corrections, and
  $\mathcal{O}(h)$ truncation bounds on regular and irregular intervals.
- `PaperLib/NumericalAnalysis/TimeIntegration/NonautonomousOneStep.lean`: Discrete Grönwall
  stability and consistency-plus-stability convergence for step-indexed one-step methods.
- `PaperLib/NumericalAnalysis/Quadrature/PiecewiseTrapezoid.lean`: Interior-$C^2$ Peano kernel
  identity, piecewise-$C^2$ composite trapezoidal $\mathcal{O}(n^{-2})$ convergence, and nodal
  stability.
- `PaperLib/Optimization/TrustRegion/BinaryTrustRegion.lean`: Binary $\ell_1$-distance,
  coordinate flip gains, closed-form greedy binary knapsack subproblem solver, and steepest-descent
  binary trust-region state machine.

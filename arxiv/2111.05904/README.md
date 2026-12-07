# An Optimal Engagement Zone Avoidance Scenario in 2-D

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the planar engagement-zone avoidance optimal control problems, Pontryagin
necessary conditions, closed-form boundary and interior feedback laws, cross-scenario comparisons,
and benchmark trajectory properties from `arXiv:2111.05904`, verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source version: Isaac E. Weintraub, Alexander Von Moll, Christian Carrizales, Nicholas Hanlon, and
Zachariah Fuchs, *An Optimal Engagement Zone Avoidance Scenario in 2-D*, `arXiv:2111.05904`
(submitted 2021-11-10, `main.tex`).

Below we record four algebraic and endpoint-boundary discrepancies encountered while formalizing the
compiled derivations in `main.tex`, together with Lean counterexamples on genuine planar states and
trajectories satisfying the paper's standing assumptions and the corresponding amended theorems.

---

### 1. Quadratic-Formula Numerator in Active Boundary Heading (Section IV.B, Theorem 2)

- **Source location**: `main.tex`, Section IV.B, Theorem 2 (`thm:ScenarioB2`, line 403) and its
  proof (`eq:quadraticStep2` on line 468 and `eq:OptimControlB` on line 473; see also the minor
  subscript typo `2 y_2 \tau` for `2 y_T \tau` in `eq:quadraticStep` on line 463), in
  `arXiv:2111.05904`.
- **Note**: Substituting the half-angle identities $\tau = \tan(\psi_T / 2)$ into the active
  engagement-zone boundary equation $x_T \cos\psi_T + y_T \sin\psi_T + \sigma_1 = 0$
  (`eq:simpleRhoD`) yields the quadratic equation
  $$(\sigma_1 - x_T)\tau^2 + 2 y_T \tau + (\sigma_1 + x_T) = 0.$$
  When applying the quadratic formula in `eq:quadraticStep2` and `eq:OptimControlB`,
  the constant term $c = \sigma_1 + x_T$ appears in place of the half-linear coefficient $b/2 = y_T$
  in the leading numerator term:
  $$\psi_T^* = 2 \tan^{-1}\!\left(\frac{-(\sigma_1 + x_T) \pm \sqrt{y_T^2 - (\sigma_1 - x_T)(\sigma_1 + x_T)}}{\sigma_1 - x_T}\right).$$
  The leading numerator term from $-(2 y_T) / 2$ should be $-y_T$ rather than $-(\sigma_1 + x_T)$
  (and when $\sigma_1 = x_T$, the quadratic degenerates to a linear equation in $\tau$ together with
  the $\psi_T = \pi$ root).
- **Lean counterexample**: `Papers.arxiv_2111_05904.paperPrintedBoundaryHeading_counterexample`
  (`Papers/arxiv_2111_05904/ScenarioAB.lean`). At $R_{\max} = 10 > 0$ and $\mathbf{x} = (3, 4)^\top$
  ($d = 5 \le R_{\max}$ and $\sigma_1 = 0 \ne x_T$), the two branches of the printed formula yield
  path-constraint values $c(\mathbf{x}, \psi_T) = 33/13 \ne 0$ and $c(\mathbf{x}, \psi_T) =
  -27/73 \ne 0$, so neither branch keeps the target on the engagement-zone boundary.
- **Formalized statement**: `Papers.arxiv_2111_05904.ezPathConstraint_eq_zero_iff_eq_ezBoundaryHeading`
  and `Papers.arxiv_2111_05904.ezPathConstraint_eq_zero_iff_of_sigma1_eq`
  (`Papers/arxiv_2111_05904/ScenarioAB.lean`), proving that for $R_{\max} > 0$, $\mathbf{x} \ne 0$,
  $d(\mathbf{x}) \le R_{\max}$, and $\sigma_1 \ne x_T$, an admissible heading $\psi_T \in (-\pi, \pi]$
  satisfies $c(\mathbf{x}, \psi_T) = 0$ if and only if
  $$\psi_T = 2 \tan^{-1}\!\left(\frac{-y_T \pm \sqrt{y_T^2 - (\sigma_1 - x_T)(\sigma_1 + x_T)}}{\sigma_1 - x_T}\right),$$
  and giving the exact linear characterization when $\sigma_1 = x_T$.

---

### 2. Chain-Rule Factor in Interior Costate Partial Derivatives (Section IV.C, Equation (50))

- **Source location**: `main.tex`, Section IV.C, `eq:partialsC` (Equation (50), lines 540–544),
  evaluating `eq:costatesC1` (lines 532–536) from `eq:HamiltonianC3` (line 525), in
  `arXiv:2111.05904`.
- **Note**: On the interior of the engagement zone ($d < \rho_{\max}$), differentiating
  $$\frac{R_{\max}}{2(x_T^2 + y_T^2)}\left(\sqrt{x_T^2 + y_T^2} - x_T\cos\psi_T - y_T\sin\psi_T\right)$$
  with respect to $x_T$ and $y_T$ via $\frac{\partial}{\partial x_T}(x_T^2 + y_T^2)^{-1} =
  -2 x_T (x_T^2 + y_T^2)^{-2}$ cancels the factor of $2$ in the denominator of the first term.
  Equation `eq:partialsC` retains the factor of $2$ in the denominator, printing
  $\frac{R_{\max} x_T}{2(x_T^2 + y_T^2)^2}(\cdots)$ instead of
  $\frac{R_{\max} x_T}{(x_T^2 + y_T^2)^2}(\cdots)$ (and analogously for $\dot{p}_{y_T}$), while
  implicitly specializing the running-cost weight $k_{EZ}$ of `eq:ObjectiveC` to $1$.
- **Lean counterexample**: `Papers.arxiv_2111_05904.paperPrintedCostateRhs_counterexample`
  (`Papers/arxiv_2111_05904/ScenarioCD.lean`). At $v_T = 1$, $R_{\max} = 4$, $k_{EZ} = 1$,
  $\mathbf{x} = (3/5, 4/5)^\top$, $\mathbf{p} = (1, 1)^\top$, and $\psi_T = -\pi/2 \in (-\pi, \pi]$
  (strictly inside the engagement zone with $d = 1 < 18/5 = \rho_{\max}$), both components of
  $-\partial\mathscr{H}_C / \partial\mathbf{x}$ differ from the printed expressions in
  `eq:partialsC`.
- **Formalized statement**: `Papers.arxiv_2111_05904.hasDerivAt_hamiltonianC_x` and
  `Papers.arxiv_2111_05904.hasDerivAt_hamiltonianC_y` (`Papers/arxiv_2111_05904/ScenarioCD.lean`),
  establishing the exact partial derivatives $-\text{costateRhsCx}$ and $-\text{costateRhsCy}$ for
  general $k_{EZ}$ (and specialized to $k_{EZ} = 1$ in `costateRhsCx_one_weight` and
  `costateRhsCy_one_weight`).

---

### 3. Normalization Radical and Factors in Interior Stationary Heading (Section IV.C, Equations (52)–(53))

- **Source location**: `main.tex`, Section IV.C, `eq:OptimControlC1` (Equation (52), line 554) and
  `eq:OptimControlC2` (Equation (53), line 559), solving `eq:StationaryC` (line 548), in
  `arXiv:2111.05904`.
- **Note**: Rewriting the stationarity condition `eq:StationaryC` (at $k_{EZ} = 1$) as
  $-A_x \sin\psi_T + A_y \cos\psi_T = 0$ with
  $$A_x = p_{x_T} v_T - \frac{R_{\max} x_T}{2(x_T^2 + y_T^2)}, \qquad
    A_y = p_{y_T} v_T - \frac{R_{\max} y_T}{2(x_T^2 + y_T^2)},$$
  the minimizing unit vector is $(-A_x, -A_y) / \sqrt{A_x^2 + A_y^2}$. In `eq:OptimControlC1`,
  the outer square-root radical on $A_x^2 + A_y^2$ in the denominator is omitted and the middle term
  is printed as $\frac{R_{\max}}{4(x_T^2 + y_T^2)}$ rather than
  $\frac{R_{\max}^2}{4(x_T^2 + y_T^2)}$. Clearing denominators in `eq:OptimControlC2`
  likewise omits the square-root radical (and the $(x_T^2 + y_T^2)$ factor inside the radical),
  introduces an extraneous factor of $2$ in the numerator (printing $2 R_{\max} x_T - 4 p_{x_T}
  (x_T^2 + y_T^2)$ instead of $R_{\max} x_T - 2 p_{x_T} v_T (x_T^2 + y_T^2)$), drops the speed
  factor $v_T$ in that numerator term, and uses the principal branch $\cos^{-1}(\cdot) \in [0, \pi]$
  without tracking the sign of $-A_y$.
- **Lean counterexample**: `Papers.arxiv_2111_05904.paperPrintedHeadingC_counterexample`
  (`Papers/arxiv_2111_05904/ScenarioCD.lean`). At $v_T = 2 > 0$, $R_{\max} = 12 > 0$, $k_{EZ} = 1$,
  $\mathbf{x} = (3/5, 4/5)^\top$, and $\mathbf{p} = (4, 0)^\top$, the arguments of $\cos^{-1}$ in
  both `eq:OptimControlC1` and `eq:OptimControlC2` lie strictly in $(-1, 1)$
  ($-22/47$ and $-1/106$), both resulting headings place the state strictly inside the engagement
  zone ($c(\mathbf{x}, \psi_T) > 0$), and neither satisfies the stationarity equation
  $\partial\mathscr{H}_C / \partial\psi_T = 0$.
- **Formalized statement**: `Papers.arxiv_2111_05904.hamiltonianCInterior_interiorMinHeadingC_le`,
  `Papers.arxiv_2111_05904.cos_interiorMinHeadingC_one`,
  `Papers.arxiv_2111_05904.cos_interiorMinHeadingC_one_cleared`, and
  `Papers.arxiv_2111_05904.interiorMinHeadingC_one_eq_arccos`
  (`Papers/arxiv_2111_05904/ScenarioCD.lean`), proving global minimization of the interior
  Hamiltonian at `interiorMinHeadingC` across $(-\pi, \pi]$ together with the exact normalized
  cosine and $\cos^{-1}$ formulas.

---

### 4. Upper Endpoint of the Arrival-Time Interval $[t_{f,A}, t_{f,B}]$ (Sections III.D & IV.C)

- **Source location**: `main.tex`, Section IV.C unnumbered Remark (lines 564–570,
  $t_{f,C} \in [t_{f,A}, t_{f,B})$) and Section III.D line 275 / Section IV.D line 574
  ($t_{\mathrm{go}} \in [t_{f,A}, t_{f,B})$; compare Section V line 609, which writes the closed
  interval $[t_{f,A}, t_{f,B}]$, and lines 273–274, where the prose labels Scenarios A and B in
  reverse order), in `arXiv:2111.05904`.
- **Note**: As noted in Section IV.B (lines 492–493), whenever the straight-line trajectory
  from $\mathbf{x}_0$ to $\mathbf{x}_f$ does not intersect the engagement zone, $t_{f,A} = t_{f,B}$.
  In that case, the half-open interval $[t_{f,A}, t_{f,B})$ is empty, whereas the straight-line
  trajectory is also globally optimal for Scenario C with $t_{f,C} = t_{f,A} = t_{f,B} \in
  [t_{f,A}, t_{f,B}]$.
- **Lean counterexample**: `Papers.arxiv_2111_05904.remark_tfC_halfOpen_counterexample`
  (`Papers/arxiv_2111_05904/Benchmarks.lean`). For $v_T = 1$, $R_{\max} = 2$, $k_{EZ} = 1$,
  $\mathbf{x}_0 = (3, 0)^\top$, and $\mathbf{x}_f = (3, 4)^\top$ (both endpoints strictly outside
  the engagement zone), $t_{f,A} = t_{f,B} = 4$, the straight-line trajectory is a global Scenario C
  minimizer with arrival time $t_{f,C} = 4$, and $[t_{f,A}, t_{f,B}) = \emptyset$.
- **Formalized statement**: `Papers.arxiv_2111_05904.tfC_mem_Icc_minArrivalTimeAB` and
  `Papers.arxiv_2111_05904.tfC_lt_minArrivalTimeB_iff_pos_costD`
  (`Papers/arxiv_2111_05904/Benchmarks.lean`), proving $t_{f,C} \in [t_{f,A}, t_{f,B}]$ for every
  Scenario C optimal trajectory and $t_{f,C} \in [t_{f,A}, t_{f,B})$ if and only if positive
  engagement-zone penalty ($k_{EZ} > 0$ and $J_D > 0$) is incurred.

## Source & Attribution

- **Title**: *An Optimal Engagement Zone Avoidance Scenario in 2-D*
- **Author(s)**: Isaac E. Weintraub, Alexander Von Moll, Christian Carrizales, Nicholas Hanlon, Zachariah Fuchs
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2111.05904 (`arXiv:2111.05904v2`); arXiv math.OC (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, theorems, derivations, cross-scenario
comparisons, and concrete benchmark geometry in `arXiv:2111.05904` under standard Lean axioms,
with zero custom axioms or external megatheorems. All paper-specific declarations are placed in
`namespace Papers.arxiv_2111_05904` on the two-dimensional Euclidean state and costate space
`EuclideanSpace ℝ (Fin 2)`.

- **Section III — Kinematics, Cardioid Engagement Zone & Optimal Control Formulations
  (`Model.lean`)**:
  - Constant-speed holonomic planar motion $\dot{x}_T = v_T \cos\psi_T$,
    $\dot{y}_T = v_T \sin\psi_T$ with admissible headings $\psi_T \in (-\pi, \pi]$
    (`targetVelocity`, `admissibleHeadingSet`, `wrapHeading`) and terminal set $\mathscr{C}$
    (`terminalSet`).
  - Dynamic cardioid engagement-zone models $\rho(\theta; \lambda, \xi)$ (`generalEzRange`,
    `ezModelRange`) and worst-case line-of-sight envelope
    $\rho_{\max}(\xi) = \frac{R_{\max}}{2}(\cos\xi + 1)$ (`ezMaxRange`), proving that avoiding
    $\rho_{\max}$ at $\theta = \lambda$ is equivalent to avoiding the cardioid engagement zone across
    all orientations $\theta \in \mathbb{R}$ (`ezMaxRange_le_iff_forall_ezModelRange_le`).
  - Hard path constraint $c(\mathbf{x}, u) = \rho_{\max}(\xi) - d(\mathbf{x}) \le 0$
    (`ezPathConstraint`), soft penalty $g_{EZ}(\mathbf{x}, u) = \max(0, \rho_{\max}(\xi)/d - 1)$
    (`ezPenalty`) with continuity on $(\mathbb{R}^2 \setminus \{0\}) \times \mathbb{R}$
    (`continuousOn_ezPenalty`), piecewise-$C^1$ admissible trajectory predicates bridged to
    `Dynamics.IsPiecewiseAdmissibleProcess`, and the four objective functionals $J_A, J_B, J_C, J_D$
    (`costA`, `costB`, `costC`, `costD`) bridged to `Dynamics.bolzaCost`.
- **Sections IV.A & IV.B — Unconstrained and Hard-Constrained Minimum-Time Control
  (`ScenarioAB.lean`)**:
  - Scenario A Hamiltonian $\mathscr{H}_A$, costate stationarity and constancy, global minimum
    arrival time $t_{f,A} = \|\mathbf{x}_f - \mathbf{x}_0\| / v_T$ (`minArrivalTimeA`), global
    optimality (`minArrivalTimeA_le_of_admissible`), and trajectory rigidity proving that any
    admissible trajectory arriving at $t_{f,A}$ coincides pointwise with `straightLineTrajectory`
    (`eq_straightLineTrajectory_of_admissible_minArrivalTimeA`).
  - Scenario B multiplier-augmented Hamiltonian $\mathscr{H}_B$ and Theorem 1
    (`constant_heading_and_straight_line_of_inactive_arc`), proving constant costate, constant
    optimal heading, and straight-line motion on inactive-constraint subintervals.
  - Exact Cartesian trigonometric and Weierstrass half-angle quadratic reduction of the active
    boundary condition $\rho_{\max}(\xi) = d$, discriminant feasibility criterion
    $0 \le \Delta \iff d \le R_{\max}$ (`exists_heading_ezPathConstraint_eq_zero_iff`), the
    repaired two-branch closed-form boundary headings `ezBoundaryHeadingPlus` and
    `ezBoundaryHeadingMinus` (`ezPathConstraint_eq_zero_iff_eq_ezBoundaryHeading`) alongside the
    degenerate locus $\sigma_1 = x_T$ (`ezPathConstraint_eq_zero_iff_of_sigma1_eq`), forward
    invariance of $\{d(\mathbf{x}) \ge R_{\max}/2\}$ (`half_Rmax_le_targetRange_of_ezAvoiding`),
    `UCU` arc structure (`IsUCUTrajectory`), and comparison theorems $t_{f,B} \ge t_{f,A}$
    (`minArrivalTimeA_le_minArrivalTimeB`) and $t_{f,B} = t_{f,A}$ when the straight line avoids
    the engagement zone (`minArrivalTimeB_eq_minArrivalTimeA_of_straightLine_ezAvoiding`).
- **Sections IV.C & IV.D — Soft-Constrained and Fixed-Horizon Pontryagin Analysis
  (`ScenarioCD.lean`)**:
  - Scenario C and Scenario D Pontryagin Hamiltonians (`hamiltonianC`, `hamiltonianD`), smooth
    Cartesian interior representation (`hamiltonianCInterior`), and neighborhood equivalences on the
    strict interior and exterior of the engagement zone.
  - Exact interior costate dynamics $\dot{\mathbf{p}} = -\partial\mathscr{H}_C/\partial\mathbf{x}$
    (`costateRhsCx`, `costateRhsCy`, `hasDerivAt_hamiltonianC_x`, `hasDerivAt_hamiltonianC_y`) and
    vanishing exterior partials (`hasDerivAt_hamiltonianC_x_outside`,
    `hasDerivAt_hamiltonianC_y_outside`).
  - Heading stationarity (`hasDerivAt_hamiltonianC_heading`), global minimization of the interior
    Hamiltonian via `interiorSwitchingVec` and `interiorMinHeadingC`
    (`hamiltonianCInterior_interiorMinHeadingC_le`), repaired closed-form cosine and `Real.arccos`
    identities (`cos_interiorMinHeadingC_one`, `cos_interiorMinHeadingC_one_cleared`,
    `interiorMinHeadingC_one_eq_arccos`), and Scenario D fixed-horizon optimality conditions.
- **Cross-Scenario Asymptotics & Section V Benchmark (`Benchmarks.lean`)**:
  - Equivalence of Scenario C at $k_{EZ} = 0$ with Scenario A (`optimalCostC_zero_weight`,
    `scenarioC_zero_weight_minimizer_eq_straightLine`), monotone value sandwich
    $t_{f,A} \le J_C^* \le t_{f,B}$ (`minArrivalTimeA_le_optimalCostC_le_minArrivalTimeB`),
    $O(1 / k_{EZ})$ decay of the integrated engagement-zone penalty $J_D \to 0$ as
    $k_{EZ} \to \infty$ (`costD_le_div_kEZ_of_scenarioC_optimal`, `tendsto_costD_atTop_zero`),
    sharp closed-interval bound $t_{f,C} \in [t_{f,A}, t_{f,B}]$ (`tfC_mem_Icc_minArrivalTimeAB`,
    `tfC_lt_minArrivalTimeB_iff_pos_costD`), and collapse of Scenario D at $t_{\mathrm{go}} =
    t_{f,A}$ to the Scenario A straight-line trajectory (`scenarioD_at_minArrivalTimeA_eq_straightLine`).
  - Complete analytical verification of the Section V benchmark configuration
    $\mathbf{x}_0 = (1, 3)^\top$, $\mathbf{x}_f = (-1/2, -3)^\top$, $v_T = 1$, $R_{\max} = 2$,
    $t_{\mathrm{go}} = 25/4 = 6.25$: exterior endpoint verification, exact
    $t_{f,A} = \sqrt{153}/2$, proof that the straight-line path enters the engagement zone,
    constructive two-segment avoidance trajectory via $(-3, 1)^\top$, and exact separation
    $t_{f,A} < 25/4 < 3 + \frac{3\sqrt{5}}{2} \le t_{f,B}$ (`benchmarkTgoD_mem_Ioo_minArrivalTimeAB`,
    `benchmark_exists_pos_ezPathConstraint_at_tgoD`). Section V's numerical Legendre-Gauss-Radau
    collocation and COBYLA nonlinear programming solver plots are numerical illustrations and are not
    modeled as solver execution traces; instead, the exact analytical properties of that benchmark
    instance are proved directly.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section III (Kinematics, EZ Model, Scenarios A–D) | `Papers/arxiv_2111_05904/Model.lean` | `targetVelocity`, `losAngle`, `bearingAngle`, `ezModelRange`, `ezMaxRange`, `ezPathConstraint`, `ezPenalty`, `IsAdmissibleTrajectory`, `costA`, `costB`, `costC`, `costD` |
| Sections IV.A & IV.B (Scenarios A & B, Thms. 1–2) | `Papers/arxiv_2111_05904/ScenarioAB.lean` | `hamiltonianA`, `straightLineHeading`, `minArrivalTimeA`, `straightLineTrajectory`, `hamiltonianB`, `constant_heading_and_straight_line_of_inactive_arc`, `sigma1`, `ezBoundaryHeadingPlus`, `ezBoundaryHeadingMinus`, `half_Rmax_le_targetRange_of_ezAvoiding`, `IsUCUTrajectory`, `minArrivalTimeB` |
| Sections IV.C & IV.D (Scenarios C & D Necessary Conditions) | `Papers/arxiv_2111_05904/ScenarioCD.lean` | `hamiltonianC`, `hamiltonianCInterior`, `hamiltonianD`, `costateRhsCx`, `costateRhsCy`, `interiorSwitchingVec`, `interiorMinHeadingC`, `cos_interiorMinHeadingC_one`, `cos_interiorMinHeadingC_one_cleared` |
| Cross-Scenario Remarks & Section V Benchmark | `Papers/arxiv_2111_05904/Benchmarks.lean` | `optimalCostC`, `optimalCostC_zero_weight`, `tendsto_costD_atTop_zero`, `tfC_mem_Icc_minArrivalTimeAB`, `scenarioD_at_minArrivalTimeA_eq_straightLine`, `benchmarkX0`, `benchmarkXf`, `benchmarkDetourTrajectory`, `benchmarkTgoD_mem_Ioo_minArrivalTimeAB` |

Statement discrepancies identified during formalization are documented with concrete counterexamples
and amended formulations in `## Formalization Notes`.

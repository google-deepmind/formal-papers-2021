# Interplay Between Instantaneous and Delayed Feedback with Delayed State Dependence

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical bifurcation, stability, and normal-form theory from
Antony R. Humphries, Bernd Krauskopf, Stefan Ruschel, and Jan Sieber, *Nonlinear effects of
instantaneous and delayed state dependence in a delayed feedback loop* (`arXiv:2110.01850v3`),
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below record statement discrepancies and scope clarifications found while formalizing the
staged LaTeX source `hkrs_sdDDE_arXiv2.tex` (`arXiv:2110.01850v3`, A. R. Humphries, B. Krauskopf,
S. Ruschel, and J. Sieber). Each discrepancy is accompanied by a machine-checked counterexample and
its amended formulation in the Lean 4 modules under standard Lean axioms.

### 1. Upper Inequality in the Straight-Line Locus $\mathbf{L}$ (Section 2.3.3, Eq. (10))

- **Printed statement**: Eq. (10) (Section 2.3.3) defines
  \[
    \mathbf{L} = \left\{ (\alpha, \beta) \in \mathbb{R}^2 \;\middle|\;
      \alpha\!\left(\beta + \frac{1 - \alpha b}{1 - b}\right) = 0
      \text{ with } 0 \le \alpha \le 1,\; \beta \le -\frac{1}{1 - b} \right\}.
  \]
- **Note**: For any $b \in (0, 1)$ and $\alpha \in (0, 1]$, one has
  $-\frac{1 - \alpha b}{1 - b} > -\frac{1}{1 - b}$. Thus the printed inequality
  $\beta \le -\frac{1}{1 - b}$ excludes every point on the slanted straight-line branch
  $\beta = -\frac{1 - \alpha b}{1 - b}$ with $\alpha \in (0, 1]$, collapsing the printed set to the
  vertical half-line $\{\alpha = 0,\; \beta \le -1 / (1 - b)\}$ and contradicting the immediately
  following sentence in Section 2.3.3 describing $\mathbf{L}$ as the union of the slanted segment
  from $\mathbf{DZ} = (1, -1)$ to $(0, -1 / (1 - b))$ and the vertical half-line.
- **Counterexample & repair** (`Papers/arxiv_2110_01850/StraightLineOrbits.lean`):
  - `erratum_printedStraightLineLocus_collapse` proves that `printedStraightLineLocus b` equals
    $\{\alpha = 0,\; \beta \le -1 / (1 - b)\}$ for all $b \in (0, 1)$.
  - `erratum_printedStraightLineLocus_half_witness` exhibits $(\alpha, \beta, b) = (1/2, -3/2, 1/2)$
    (satisfying $\alpha + \beta = -1 < 0$ and $0 < b < 1$), where $u_*(t) = \frac{2}{3} t$ is a
    global non-constant straight-line solution of Eq. (3) and
    $(1/2, -3/2) \in \mathrm{straightLineLocus}(1/2) \setminus \mathrm{printedStraightLineLocus}(1/2)$.
  - Replacing the upper bound by $\beta \le -\frac{1 - \alpha b}{1 - b}$ (`straightLineLocus`)
    agrees at $b = 0$ (`straightLineLocus_zero`) and yields the exact two-branch union
    (`straightLineLocus_eq_union`).

### 2. Sign in the Combined Delay Expression Along Straight-Line Orbits (Section 2.3.3)

- **Printed statement**: Section 2.3.3 writes $\tau_* = 1 - u_*(\cdot - b)$ for the
  state-dependent delay along $u_*(t) = k_* t + k_2$ and asks for $\tau_* \ge 0$ and
  $\frac{d}{dt}\tau_* \ge 0$ for all $t$, equating this to $0 \le \alpha \le \min\{1, 1/b\}$.
- **Note**: In Eq. (3), the state-dependent delay is $\tau(t) = 1 + u(t - b)$
  (with a plus sign), and no non-constant affine function $u_*(t) = k_1 t + k_2$ ($k_1 \ne 0$) can
  satisfy $1 + u_*(t - b) \ge 0$ (or $1 - u_*(t - b) \ge 0$) globally for all $t \in \mathbb{R}$.
  Moreover, for $b \in [0, 1)$, $\min\{1, 1/b\} = 1$.
- **Counterexample & repair** (`Papers/arxiv_2110_01850/StraightLineOrbits.lean`):
  - `not_forall_affine_causal_delay_of_ne_zero` proves that for every $k_1 \ne 0$, both
    $1 + (k_1(t - b) + k_2)$ and $1 - (k_1(t - b) + k_2)$ take negative values on $\mathbb{R}$.
  - `straightLineSlope_and_lag_monotone_iff` proves that simultaneous nonnegativity of the
    straight-line slope $k_*(\alpha, b)$ and the lag-argument derivative
    $\frac{d}{dt}(t - 1 - u_*(t - b)) = 1 - k_*(\alpha, b)$ characterizes $\alpha \in [0, 1]$ for
    $b \in [0, 1)$, while `straightLine_causal_delay_iff` proves that causality
    $1 + u_*(t - b) \ge 0$ holds on the forward half-line $t \ge b - (1 + k_2) / k_*(\alpha, b)$
    for $\alpha \in [0, 1)$.

### 3. Parameter Transformation Matrix (Section 4, Eq. (14)) and Nonlinear Remainder (Section 4.1)

- **Printed statement**: Eq. (14) (Section 4) prints the parameter transformation as
  \[
    \begin{bmatrix} \alpha \\ \beta \end{bmatrix} =
    \begin{bmatrix} 1 \\ -1 \end{bmatrix} +
    \begin{bmatrix} 1/3 & 1/2 \\ -1/6 & 1/2 \end{bmatrix}
    \begin{bmatrix} p \\ q \end{bmatrix},
  \]
  and Section 4.1 writes the nonlinear part of the right-hand side as
  $f_{(p,q)}(u) = (p/6 - q/2)u(0) + (p/6 + q)u(-1 - u(-b))$.
- **Note**: With the second row $[-1/6,\; 1/2]$ (`printedDZParamMap`), the locus $\{p = 0\}$
  gives $\alpha + \beta = q \ne 0$ instead of the zero-eigenvalue line $\mathbf{Z} = \{\alpha + \beta = 0\}$,
  and the negative $p$-axis $(p, q) = (-\omega^2, 0)$ gives $\beta = -1 + \omega^2 / 6 > -1$
  rather than the quadratic tangent $\beta = -1 - \omega^2 / 6$ of the principal Hopf curve
  $\mathbf{H}$ at $\mathbf{DZ}$. In Section 4.1, `printedDZNonlinearPart` vanishes identically at
  $(p, q) = (0, 0)$, omitting the leading-order state-dependent delay nonlinearity
  $f_{\mathrm{dzParamMap}(p,q), b}(u) - L(u)$.
- **Counterexamples & repairs** (`Papers/arxiv_2110_01850/CenterManifoldDZ.lean`):
  - `erratum_printedDZParamMap` proves `printedDZParamMap (0, 1) = (3/2, -1/2) ∉ zeroEigenvalueLine`
    and `-1 < (printedDZParamMap (-ω^2, 0)).2` for all $\omega \ne 0$.
  - `erratum_printedDZNonlinearPart_zero` proves `printedDZNonlinearPart 0 0 b u = 0` for all
    $b, u$, whereas the repaired remainder `dzNonlinearPerturbation` satisfies
    `dzNonlinearPerturbation 0 0 0 (fun θ ↦ 1 + θ) = 1`.
  - Replacing the second row by $[1/6,\; -1/2]$ (`dzParamMap`) aligns $\{p = 0\}$ with $\mathbf{Z}$
    (`dzParamMap_mem_zeroEigenvalueLine_iff`) and $(-\omega^2, 0)$ with the quadratic Hopf tangent
    (`dzParamMap_neg_sq_zero`).

### 4. Stability Threshold Along the Line of Equilibria at $p = 0$ (Section 4)

- **Printed statement**: Section 4 states that at $p = 0$ the line of equilibria
  $\dot{y} = 0$ is stable for $y < -q$ and unstable for $y > -q$.
- **Note**: In the second-order center-manifold ODE
  $\ddot{y} = p y + q \dot{y} + 2 y \dot{y} + (2/3 - 2b)\dot{y}^2$ (Eq. (16)), the
  linearization about $(y, \dot{y}) = (y_0, 0)$ at $p = 0$ has Jacobian
  $\begin{bmatrix} 0 & 1 \\ 0 & q + 2 y_0 \end{bmatrix}$, so the nonzero transverse eigenvalue is
  $q + 2 y_0$, which changes sign at $y_0 = -q / 2$ (as correctly stated in Section 4.1),
  not at $y_0 = -q$.
- **Counterexample & repair** (`Papers/arxiv_2110_01850/CenterManifoldDynamics.lean`):
  - `erratum_lineOfEquilibria_stability_threshold` proves that `cmf2TransverseEig (-2) (3 / 2) = 1 > 0`
    even though $3/2 < -(-2) = 2$, and `cmf2TransverseEig 2 (-3 / 2) = -1 < 0` even though
    $-3/2 > -2$.
  - `cmf2ZeroP_equilibrium_and_jacobian`, `cmf2TransverseEig_neg_iff`, and
    `cmf2TransverseEig_pos_iff` establish the exact stability threshold $y < -q / 2$ and
    instability threshold $y > -q / 2$.

### 5. First Row of the Homological Coefficient Matrix $M$ (Appendix A)

- **Printed statement**: Appendix A states that the boundary invariance equation
  contributes coefficients $B'(0) - L[\theta \mapsto \int_0^\theta B(s)\,ds] = (-1, 3/2)$
  for $A^j_{c,\kappa}$, yielding the $3 \times 3$ matrix
  \[
    M = \begin{bmatrix} 0 & -1 & 3/2 \\ 1 & 0 & -1/36 \\ 0 & 1 & -1/3 \end{bmatrix}.
  \]
- **Note**: From Eqs. (21)–(23) at $\theta = 0$ with $\Lambda_\kappa = 0$, the derivative
  $h^j_\kappa(0)' = B(0) A_{c,\kappa} + r_{h,\kappa}(0)$ involves $B(0) = [1, 0]$ rather than
  $B'(0) = [0, 1]$. Evaluating $B(0) - L[\theta \mapsto \int_0^\theta B(s)\,ds]$ gives
  $[1, 0] - [1, -1/2] = [0, 1/2]$, so the first row of $M$ is $[0,\; 0,\; 1/2]$ (with determinant
  $1/2$), not $[0,\; -1,\; 3/2]$ (which has determinant $7/6$).
- **Counterexample & repair** (`Papers/arxiv_2110_01850/CenterManifoldDZ.lean`):
  - `erratum_printedAppendixMatrix_coeff` proves that solving $M [h_0, g_1, g_2]^T = [1, 0, 0]^T$
    with `printedAppendixMatrix` produces $g_2 = 6 / 7$ (which would yield $(6 / 7) y \dot{y}$
    instead of $2 y \dot{y}$ in Lemma 1), whereas the corrected matrix `dzHomologicalMatrix` with
    first row $[0,\; 0,\; 1/2]$ produces $g_2 = 2$, recovering Lemma 1 (Eq. (16)) verbatim.

### 6. Global vs. Local Scope of Liebscher Connecting Arcs at $p = 0$ (Section 4.1)

- **Printed statement**: Section 4.1 states without restriction on $b$ that at $p = 0$ a family of
  arcs in $\{\dot{y} < 0\}$ connects each equilibrium $(y_1, 0)$ with $y_1 > -q / 2$ to a unique
  equilibrium $(y_2, 0)$ with $y_2 < -q / 2$.
- **Note**: In the quadratic truncation (Eq. (16)), global existence of a time-parametrized
  heteroclinic connecting trajectory for every $y_1 > -q / 2$ holds when $b \le 1 / 3$, whereas for
  $b > 1 / 3$ the integrating-factor integral $\int_0^y e^{-(2 / 3 - 2 b) s} (q + 2 s)\,ds$
  converges to a finite limit as $y \to -\infty$, so connecting trajectories exist locally near
  $y = -q / 2$ for arbitrary $b \in \mathbb{R}$.
- **Counterexample & repair** (`Papers/arxiv_2110_01850/LiebscherArcs.lean`, re-exported by `CenterManifoldDynamics.lean`):
  - `erratum_liebscher_global_arc_counterexample` proves at $q = 0$, $b = 1 > 1 / 3$, $y_1 = 1 > 0$
    that $I_{0,1}(y_2, 0) > -9 / 8 > I_{0,1}(1, 0)$ for every $y_2 < 0$, so neither a level-set
    endpoint $y_2 < 0$ nor a heteroclinic ODE solution of `IsTruncatedCMF2Sol 0 0 1` connecting
    $(1, 0)$ as $t \to -\infty$ to $(y_2, 0)$ as $t \to +\infty$ exists.
  - `exists_liebscher_connecting_arc` (for $b \le 1 / 3$ globally) and
    `exists_liebscher_connecting_arc_local` (locally near $-q / 2$ for arbitrary $q, b \in \mathbb{R}$)
    both construct unique endpoints $y_2 < -q / 2$, invariant graphs $w(y)$, and global monotone
    heteroclinic solutions $(y_{\mathrm{sol}}, w_{\mathrm{sol}})$ of `IsTruncatedCMF2Sol 0 q b`
    converging to $(y_1, 0)$ as $t \to -\infty$ and $(y_2, 0)$ as $t \to +\infty$.

## Source & Attribution

- **Title**: *Nonlinear effects of instantaneous and delayed state dependence in a delayed feedback loop*
- **Author(s)**: Antony R. Humphries, Bernd Krauskopf, Stefan Ruschel, Jan Sieber
- **Copyright**: Copyright © 2021 Antony R. Humphries, Bernd Krauskopf, Stefan Ruschel, Jan Sieber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01850 (`arXiv:2110.01850`, formalized from `arXiv:2110.01850v3`, source file `hkrs_sdDDE_arXiv2.tex`); DOI: https://doi.org/10.3934/dcdsb.2022042; AIMS Mathematics (Discrete Contin. Dyn. Syst. / Calc. Var.)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Analytical vs. numerical scope**: The source paper combines exact analytical derivations
  (linear stability via Hayes' theorem, nonlinear stability cone, affine straight-line orbits and
  locus $\mathbf{L}$, causality boundary characterization of $\mathbf{M}$, position exchange at
  $b = 1 / 3$, spectral projection and second-order center-manifold reduction at $\mathbf{DZ}$,
  Liebscher connecting arcs, slow-fast reduction, conserved Lyapunov potential $V$, and Hopf
  criticality across $b = 1 / 3$) with numerical path-following diagrams computed in DDE-BIFTOOL
  and fifth-order symbolic center-manifold continuation plots (curves $\mathbf{F}$, $\mathbf{GH}$,
  $\mathbf{CP}$, $\mathbf{MF}$ in Sections 2.2–2.3, 3.1–3.2, and 4.2). All analytical equations,
  invariant sets, stability criteria, normal-form reductions, and source-formula repairs in
  `arXiv:2110.01850v3` are formalized; numerical continuation curves are outside analytical theorem
  scope.

## Module Map

All modules reside under `namespace Papers.arxiv_2110_01850`:

- [`StateDependentModel.lean`](Papers/arxiv_2110_01850/StateDependentModel.lean) (Section 1):
  Dimensional and dimensionless scalar state-dependent DDEs (Eqs. (1)–(3)),
  bidirectional scaling equivalences, history-segment functional `sdDDEContFunctional` on
  $C([-\tau_{\max}, 0], \mathbb{R})$ (Eq. (4)), failure of Fréchet differentiability and local
  Lipschitz continuity at $0$ on $C^0$, directional differentiability along $C^1$ rays, and the
  compatible $C^1$ solution manifold $C^1_{\mathrm{comp}}$ with causality bounds
  $b, 1 + \phi(-b) \in [0, \tau_{\max}]$.
- [`LinearStability.lean`](Papers/arxiv_2110_01850/LinearStability.lean) (Section 2.1, building on
  `PaperLib.Analysis.ODE.Hayes`): Exponential and trigonometric eigenmodes of the unit-delay
  linearization (Eqs. (5)–(6)), zero-eigenvalue line $\mathbf{Z}$, double-zero point
  $\mathbf{DZ} = (1, -1)$, principal Hopf curve $\mathbf{H}$ (Eq. (7)), open linear stability wedge
  via Hayes' root-location theorem, and disjointness from higher Hopf branches $H_n$ ($n \ge 1$).
- [`GlobalConeStability.lean`](Papers/arxiv_2110_01850/GlobalConeStability.lean) (Sections 2.2, 2.3, and 3):
  One-parameter family of constant equilibria along $\mathbf{Z}$, Mallet-Paret–Nussbaum singular
  perturbation form at $b = 0$, global exponential and asymptotic stability in the cone
  $|\beta| + \alpha < 0$ via Halanay's inequality, uniform causality $\tau \ge 0 \iff u \ge -1$,
  minimum-$-1$ periodicity threshold characterizing $\mathbf{M}$, and non-existence of nontrivial
  causal periodic orbits in the stability cone.
- [`StraightLineOrbits.lean`](Papers/arxiv_2110_01850/StraightLineOrbits.lean) (Sections 2.3.3 and 3.2):
  Classification of non-constant affine solutions (Eq. (8)), singular-perturbation rescaling as
  $\alpha \to 0$ (Eq. (9)), two-branch decomposition of the straight-line locus $\mathbf{L}$
  (Eq. (10)), and relative position exchange between $\mathbf{L}$ and $\mathbf{H}$ near
  $\mathbf{DZ}$ across $b = 1 / 3$.
- [`CenterManifoldDZ.lean`](Papers/arxiv_2110_01850/CenterManifoldDZ.lean) (Section 4 and Appendix A):
  Codimension-three point $\mathbf{DZGH} = (1, -1, 1 / 3)$, generator $A$ and domain $D(A)$
  (Eq. (13)), adjoint spectral functional $B^\dagger$, idempotent $P = B B^\dagger$, Jordan matrix
  $J_0$, parameter unfolding $(p, q)$ near $\mathbf{DZ}$ (Eq. (14)), coordinate transformation
  (Eq. (15)), all-orders homological reduction (Appendix A, Eqs. (21)–(23) and orthogonality
  conditions), and Lemma 1 (Eq. (16)) including uniqueness of the quadratic center-manifold vector
  field.
- [`LiebscherArcs.lean`](Papers/arxiv_2110_01850/LiebscherArcs.lean) (Section 4.1 at $p = 0$, re-exported
  by `CenterManifoldDynamics.lean`): Integrating-factor first integral `cmf2ZeroPIntegral`,
  time-parametrized heteroclinic ODE connecting trajectories (`exists_liebscher_connecting_arc`,
  `exists_liebscher_connecting_arc_local`), and `erratum_liebscher_global_arc_counterexample` for
  $b > 1 / 3$.
- [`CenterManifoldDynamics.lean`](Papers/arxiv_2110_01850/CenterManifoldDynamics.lean) (Section 4.1):
  Transverse stability along the line of equilibria at $p = 0$, slow-fast rescaled system (Eq. (17)),
  critical slow manifold $v = y / (q + 2 y)$ and singular branches at $q = 0$, conservative system
  (Eq. (18)) and conserved Lyapunov potential $V$ (Eq. (19)) at $(q, b) = (0, 1 / 3)$ with barrier
  theorem and strict center minimum, Guckenheimer–Holmes first Lyapunov coefficient
  `cmf2HopfFirstLyapunov` derived from `cmf2RescaledAccel p 0 b`, and dynamical Hopf Lyapunov
  function `cmf2HopfLyapunovFn` with strict local minimum (`cmf2HopfLyapunovFn_strict_local_min`)
  and exact orbital derivative sign (`cmf2HopfLyapunovFn_deriv_sign_near_zero`).
- [`CenterManifoldHopf.lean`](Papers/arxiv_2110_01850/CenterManifoldHopf.lean) (Section 4.1):
  Trajectory-level Hopf stability and instability for `cmf2Accel p 0 b` ($p < 0$) via
  `cmf2HopfLyapunovFn`, establishing Chetaev exit instability (`cmf2Hopf_instability_of_lt_third`)
  for $b < 1 / 3$ (subcritical), Lyapunov stability (`cmf2Hopf_lyapunov_stable_of_ge_third`) for
  $b \ge 1 / 3$, and forward-time local asymptotic stability
  (`cmf2Hopf_asymptotic_stable_of_gt_third`) for $b > 1 / 3$ (supercritical).

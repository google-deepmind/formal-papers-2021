# Numerical procedure for optimal control of hybrid systems with sliding modes, Part I

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Radoslaw Pytlak and Damian Suski, *"Numerical procedure
for optimal control of hybrid systems with sliding modes, Part I"* (`arXiv:2101.05829v1`, 2021-01-14).

## Source & Attribution

- **Title**: *Numerical procedure for optimal control of hybrid systems with sliding modes, Part I*
- **Author(s)**: Radoslaw Pytlak, Damian Suski
- **Copyright**: Copyright © 2021 Radoslaw Pytlak, Damian Suski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05829v1 (`arXiv:2101.05829v1`, 2021-01-14); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems in `Papers/arxiv_2101_05829/` (together with the general Runge–Kutta
perturbation and Butcher order theorems proved for reuse in
`PaperLib.NumericalAnalysis.TimeIntegration`) are formalized with zero `sorry`s and depend
strictly on the **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Paper scope (`Part I`)**: Formalizes every mathematical construction and claim across
  Sections 2–5: sliding-mode Filippov dynamics and index-2 DAE reduction, piecewise-constant
  optimal control problem `(P)`, exact penalty / QP direction-finding / Armijo line-search
  algorithm, continuous hybrid ODE-to-sliding-DAE adjoint system and jump/terminal conditions,
  discrete Runge–Kutta adjoint equations and Hager transformation, and the full variable-step
  convergence analysis (forward `O(h_m^4)` stage, adjoint `O(h_m^4)`/`O(h_m^3)`, and
  reduced-gradient `O(h_m^3)` for 3-stage Radau IIA/IA). Section 1 (Introduction) and Section 6
  (Conclusions) are narrative prose introducing the setting and previewing Part II (index-2 DAE
  convergence and numerical experiments).
- **Formalization adjustments**: Minor typographical discrepancies, algebraic repairs, and
  explicit convention/regularity clarifications encountered during formalization (the
  sliding-mode exit conditions in Eqs. (2.13)–(2.18), the nonnegativity guard $0 \le \beta$ in
  subproblem $\mathbf{P}_c(u)$ when $E = \emptyset$, the $R(k+1)$ vs. $R(k)$ index shift in
  Eq. (5.52), the printed sign in $\bar{a}_{22}$ in Eq. (5.84), and the general-tableau
  $\min(p, q+1)$ convergence exponents together with explicit `ContDiff` and contraction step-size
  hypotheses in Eqs. (5.95)–(5.105)) are documented in
  [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2101_05829/`)

- [`Papers/arxiv_2101_05829.lean`](Papers/arxiv_2101_05829/): root module exporting all seven
  paper submodules.
- [`SlidingMode.lean`](Papers/arxiv_2101_05829/SlidingMode.lean): Section 2–3 switching surface, crossing vs. sliding
  equivalence to `PaperLib.Analysis.ODE.Filippov`, Filippov sliding vector field, exit criteria,
  index-2 sliding DAE multiplier vanishing (`z = 0`), piecewise-constant admissible control space
  `𝒰`, and optimal control problem `(P)`.
- [`ExactPenalty.lean`](Papers/arxiv_2101_05829/ExactPenalty.lean): Section 4 exact penalty `F̄_c`, symmetric
  positive-definite metric `IsCoerciveSymmetricMetric`, direction-finding QP subproblem
  `(P_c(u))`, existence/uniqueness of `(d̄, β̄)`, nonpositivity and stationarity of `σ_c^H`, finite
  termination of penalty adjustment `t_c ≤ 0`, and Armijo line-search termination.
- [`HybridAdjoint.lean`](Papers/arxiv_2101_05829/HybridAdjoint.lean): Section 4 continuous ODE-to-sliding-DAE hybrid
  trajectory, adjoint sliding DAE, unique terminal consistency `(ν₁, λ_f(t_f), λ_g(t_f))`, unique
  switching-time jump `(π, λ_f(t_t^-))`, pre-switching adjoint ODE, directional derivative
  `hybridDirectionalDeriv`, and a concrete 2D hybrid witness.
- [`DiscreteAdjoint.lean`](Papers/arxiv_2101_05829/DiscreteAdjoint.lean): Section 5 augmented discrete Runge–Kutta
  state residual `F`, block Jacobians `F_{X^+}`, `F_X`, `F_u` and their Hilbert-space adjoints,
  contraction invertibility of `F_{X^+}` and `F_{X^+}^T`, block discrete adjoints, equivalence with
  Hager's adjoint RK scheme and `T.adjointTableau`, discrete reduced-gradient identity, 3-stage
  Radau IIA double-integrator witness, and the `R(k+1)` index counterexample.
- [`ForwardConvergence.lean`](Papers/arxiv_2101_05829/ForwardConvergence.lean): 3-stage Radau IIA/IA order certificates,
  counterexample for the printed $\bar{a}_{22}$ sign discrepancy, compact cutoff fields and flow
  compatibility, and forward global state/stage error bounds (`O(h_m^p)`, `O(h_m^{min(p, q+1)})`).
- [`AdjointConvergence.lean`](Papers/arxiv_2101_05829/AdjointConvergence.lean): four-component backward adjoint cutoff
  flow, local step error `O(h_k h_m^{p̄_d})`, global discrete adjoint state error `O(h_m^{p̄_d})`,
  and Hager adjoint stage global error `O(h_m^{q̄_d + 1})` (`4` and `3` for 3-stage Radau IIA).
- [`Convergence.lean`](Papers/arxiv_2101_05829/Convergence.lean): discrete reduced-gradient local `O(h_k h_m^{p̃_d})`
  and global `O(h_m^{p̃_d})` convergence (`O(h_m^3)` for 3-stage Radau IIA), together with a joint
  2D double-integrator convergence witness.

### Supporting General Infrastructure (`PaperLib.NumericalAnalysis.TimeIntegration`)

- `PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaPerturbation`: a priori perturbed
  Runge–Kutta stage/step stability bounds in the Lipschitz contraction regime and variable-step
  discrete Grönwall global error propagation.
- `PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExt`: quadrature error bounds via
  `Quadrature.UnitRule`, Butcher's superconvergence theorem (`B(p), C(q), D(r)` with
  `p ≤ 2q + 2` and `p ≤ q + r + 1`), sharp order-5 certificates for `radauIIA3Tableau` and
  `radauIA3Tableau`, and non-autonomous stage/local-error bounds `O(|h|^{q+1})` and `O(|h|^{p+1})`.

## Source-to-Lean Correspondence

| Paper Reference | Formalized Declaration(s) | Module |
| :--- | :--- | :--- |
| §2, Eqs. (2.1)–(2.8) | `switchingSurface`, `modeOneRegion`, `modeTwoRegion`, `IsTransversalCrossing12`, `IsTransversalCrossing21`, `IsAttractingSliding`, `IsEscapingSliding`, `isFilippovCrossing_iff_transversal`, `isAttractingSliding_iff_isFilippovAttracting` | [`SlidingMode.lean`](Papers/arxiv_2101_05829/SlidingMode.lean) |
| §2, Eqs. (2.9)–(2.18) | `filippovAlpha`, `filippovVectorField`, `filippovVectorField_eq_filippovSlidingVec`, `map_filippovVectorField_eq_zero`, `filippovAlpha_unique`, `filippovAlpha_mem_Ioo_of_attracting`, `filippovAlpha_eq_zero_iff`, `filippovAlpha_neg_iff`, `filippovAlpha_sub_one_eq_zero_iff`, `one_lt_filippovAlpha_iff` | [`SlidingMode.lean`](Papers/arxiv_2101_05829/SlidingMode.lean) |
| §2, Eqs. (2.19)–(2.20) | `IsSlidingDAESolution`, `slidingDAE_multiplier_eq_zero`, `slidingDAE_hasDerivAt_filippovVectorField` | [`SlidingMode.lean`](Papers/arxiv_2101_05829/SlidingMode.lean) |
| §3, Eqs. (3.1)–(3.6) | `controlGrid`, `controlSubinterval`, `evalPiecewiseControl`, `IsAdmissibleDiscreteControl`, `convex_admissibleControlFunctionSet`, `reducedObjective`, `reducedEqConstraint`, `reducedIneqConstraint`, `IsFeasibleControl`, `IsOptimalControl` | [`SlidingMode.lean`](Papers/arxiv_2101_05829/SlidingMode.lean) |
| §4, Eqs. (4.1)–(4.3) | `constraintViolation`, `exactPenalty`, `IsCoerciveSymmetricMetric`, `IsQPSubproblemFeasible`, `qpEpigraphObj`, `qpReducedObj`, `existsUnique_qpReducedObj_minimizer`, `existsUnique_qpEpigraphObj_minimizer` | [`ExactPenalty.lean`](Papers/arxiv_2101_05829/ExactPenalty.lean) |
| §4, Eqs. (4.4)–(4.5) | `descentFunction`, `penaltyTestFunction`, `descentFunction_nonpos`, `descentFunction_eq_zero_iff_eq_zero`, `exists_penalty_geometric_test_nonpos`, `exists_armijo_step_le` | [`ExactPenalty.lean`](Papers/arxiv_2101_05829/ExactPenalty.lean) |
| §4, Eqs. (4.6)–(4.18) | `IsHybridODEToSlidingTrajectory`, `IsAdjointSlidingDAE`, `IsTerminalAdjointConsistency`, `existsUnique_terminalAdjointConsistency`, `IsTransitionAdjointJump`, `existsUnique_transitionAdjointJump`, `IsPreSwitchingAdjointODE`, `hybridDirectionalDeriv`, `twoDim_hybridAdjoint_witness` | [`HybridAdjoint.lean`](Papers/arxiv_2101_05829/HybridAdjoint.lean) |
| §5, Eqs. (5.19)–(5.64) | `rkDiscreteResidual`, `discreteJacXp`, `discreteJacX`, `discreteJacU`, `discreteJacXpAdj`, `discreteJacXAdj`, `discreteJacUAdj`, `discreteJacXpEquiv`, `discreteJacXpAdjEquiv`, `IsDiscreteAdjointPair`, `discreteAdjoint_stage_mul_eq_zero`, `discreteAdjointPair_iff_hagerAdjointRK`, `hagerAdjointRK_iff_adjointTableau_nonauto`, `neg_discreteJacUAdj_eq_hager`, `sum_neg_discreteJacUAdj_eq_hager`, `radauIIA3_doubleIntegrator_witness`, `forwardEuler_reducedGrad_index_erratum_counterexample` | [`DiscreteAdjoint.lean`](Papers/arxiv_2101_05829/DiscreteAdjoint.lean) |
| §5, Eqs. (5.65)–(5.84) | `radauIIA3_order_properties`, `radauIA3_order_properties`, `radauIA3_printed_entry22_sign_erratum`, `forward_state_and_stage_global_error`, `forward_radauIIA3_global_error`, `ButcherTableau.isOrder_of_quadrature_stage_adjoint`, `ButcherTableau.norm_step_sub_of_perturbed_const_uniform_le`, `ButcherTableau.norm_grid_sub_le_of_local_error_zero_init` | [`ForwardConvergence.lean`](Papers/arxiv_2101_05829/ForwardConvergence.lean) |
| §5, Eqs. (5.85)–(5.100) | `discrete_adjoint_local_and_global_error`, `discrete_adjoint_radauIIA3_global_error` | [`AdjointConvergence.lean`](Papers/arxiv_2101_05829/AdjointConvergence.lean) |
| §5, Eqs. (5.101)–(5.105) | `discrete_reduced_gradient_convergence`, `discrete_reduced_gradient_radauIIA3_convergence`, `radauIIA3_convergence_witness` | [`Convergence.lean`](Papers/arxiv_2101_05829/Convergence.lean) |

## Verification

Verified on a clean checkout with:

```bash
lake build \
  PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaPerturbation \
  PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExt
lake exe runLinter --no-build \
  PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaPerturbation \
  PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExt
lake exe module-system Papers.arxiv_2101_05829 \
  PaperLib.NumericalAnalysis.TimeIntegration.RungeKuttaPerturbation \
  PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExt
lake exe axioms --module Papers.arxiv_2101_05829
```

## Formalization Notes

This section records minor statement discrepancies, algebraic repairs, and explicit convention
clarifications identified in Radoslaw Pytlak and Damian Suski, *"Numerical procedure for optimal
control of hybrid systems with sliding modes, Part I"* (`arXiv:2101.05829v1`, 2021-01-14) during
formalization. All theorems and counterexamples compile under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Sliding-Mode Exit Conditions (Section 2, Eqs. (2.13)–(2.18))

- **Source location**: Section 2, Eqs. (2.13)–(2.18) (`arXiv:2101.05829v1`).
- **Discrepancy**: From Eq. (2.12), the Filippov convex-combination weight is
  $$\alpha(x, u) = \frac{g_x(x) f^1(x, u)}{g_x(x)\bigl(f^1(x, u) - f^2(x, u)\bigr)}.$$
  Eqs. (2.13)–(2.15) simultaneously write $\alpha(x(t_t), u(t_t)) = 0$ together with
  $g_x(x(t_t)) f^1(x(t_t), u(t_t)) < 0$ (and $g_x f^2 < 0$), while Eqs. (2.16)–(2.18)
  simultaneously write $\alpha(x(t_t), u(t_t)) - 1 = 0$ together with
  $g_x(x(t_t)) f^2(x(t_t), u(t_t)) > 0$ (and $g_x f^1 > 0$). Under non-degeneracy
  $g_x(f^1 - f^2) \neq 0$, these equalities and strict inequalities cannot hold simultaneously:
  $\alpha = 0$ forces $g_x f^1 = 0$ and $\alpha - 1 = 0$ forces $g_x f^2 = 0$.
- **Formalization**: [`Papers/arxiv_2101_05829/SlidingMode.lean`](Papers/arxiv_2101_05829/SlidingMode.lean) separates the
  boundary-vanishing conditions from the strict exit regimes as exact equivalences:
  [`Papers.arxiv_2101_05829.filippovAlpha_eq_zero_iff`](Papers/arxiv_2101_05829/SlidingMode.lean)
  ($\alpha = 0 \iff g_x f^1 = 0$) and
  [`Papers.arxiv_2101_05829.filippovAlpha_neg_iff`](Papers/arxiv_2101_05829/SlidingMode.lean)
  ($\alpha < 0 \iff g_x f^1 < 0$), alongside
  [`Papers.arxiv_2101_05829.filippovAlpha_sub_one_eq_zero_iff`](Papers/arxiv_2101_05829/SlidingMode.lean)
  ($\alpha - 1 = 0 \iff g_x f^2 = 0$) and
  [`Papers.arxiv_2101_05829.one_lt_filippovAlpha_iff`](Papers/arxiv_2101_05829/SlidingMode.lean)
  ($1 < \alpha \iff 0 < g_x f^2$).

---

### 2. Nonnegativity Guard $0 \le \beta$ in the Direction-Finding QP Subproblem $\mathbf{P}_c(u)$ (Section 4)

- **Source location**: Section 4, direction-finding subproblem $\mathbf{P}_c(u)$ following Eq. (4.3)
  (`arXiv:2101.05829v1`).
- **Discrepancy**: The epigraph subproblem $\mathbf{P}_c(u)$ minimizes
  $\langle \nabla \bar{F}_0(u), d \rangle + c\beta + \frac{1}{2} d^T H d$ over $d \in \mathcal{U} - u$
  and $\beta \in \mathbb{R}$, subject to $|\bar{g}_i^1(u) + \langle \nabla \bar{g}_i^1(u), d \rangle| \le \beta$
  ($i \in E$) and $\bar{g}_j^2(u) + \langle \nabla \bar{g}_j^2(u), d \rangle \le \beta$ ($j \in I$).
  When $E \neq \emptyset$, the absolute-value constraints automatically enforce $0 \le \beta$;
  however, when $E = \emptyset$ (no equality constraints), omitting $0 \le \beta$ allows $\beta$ to
  take negative values (and makes the subproblem unbounded below when $E = I = \emptyset$), breaking
  equivalence with the nonnegative linearized violation $\max\bigl(0, \max_{j \in I}(\bar{g}_j^2(u) + \langle \nabla \bar{g}_j^2(u), d \rangle)\bigr)$
  underlying Eq. (4.2).
- **Formalization**: [`Papers.arxiv_2101_05829.IsQPSubproblemFeasible`](Papers/arxiv_2101_05829/ExactPenalty.lean) adds the
  explicit guard $0 \le \beta$. Whenever $E$ is nonempty, this guard is redundant, as proved in
  [`Papers.arxiv_2101_05829.isQPSubproblemFeasible_of_nonempty_eq`](Papers/arxiv_2101_05829/ExactPenalty.lean). With
  $0 \le \beta$, existence and uniqueness of $(\bar{d}, \bar{\beta})$
  ([`Papers.arxiv_2101_05829.existsUnique_qpEpigraphObj_minimizer`](Papers/arxiv_2101_05829/ExactPenalty.lean)),
  nonpositivity of $\sigma_c^H(u)$
  ([`Papers.arxiv_2101_05829.descentFunction_nonpos`](Papers/arxiv_2101_05829/ExactPenalty.lean)), penalty adjustment, and
  Armijo termination hold uniformly for all finite index sets $E, I$.

---

### 3. Index Shift on the Auxiliary Adjoint Variable $R$ in the Discrete Reduced Gradient (Section 5, Eqs. (5.23) and (5.52))

- **Source location**: Section 5, Eq. (5.23) and Eq. (5.52) with the accompanying componentwise
  derivation (`arXiv:2101.05829v1`).
- **Discrepancy**: Eq. (5.23) defines the auxiliary discrete adjoint variable at step $k$ by
  $$F_{X^+}^T(k)\,R(k) = \Lambda(k+1), \qquad \Lambda(k) = -F_X^T(k)\,R(k).$$
  The sentence immediately following Eq. (5.24) instead refers to $R(k+1)$, and Eq. (5.52) together
  with the subsequent componentwise lines write
  $-F_u^T(k)\,(F_{X^+}^T(k))^{-1}\Lambda(k+1) = -F_u^T(k)\,R(k+1)$ rather than $-F_u^T(k)\,R(k)$,
  even though the expansion itself substitutes the components $r_i(k)$ and $r(k)$ of $R(k)$.
- **Counterexample**: [`Papers.arxiv_2101_05829.forwardEuler_reducedGrad_index_erratum_counterexample`](Papers/arxiv_2101_05829/DiscreteAdjoint.lean)
  constructs a two-step Forward Euler discretization ($h = 1$, linear dynamics $f(x, u) = x + u$,
  terminal adjoint $\Lambda(2) = (0, 1)$) satisfying all standing discrete-adjoint hypotheses,
  where
  $$-F_u^T(0)\,(F_{X^+}^T(0))^{-1}\Lambda(1) = -F_u^T(0)\,R(0) = 2 \neq 1 = -F_u^T(0)\,R(1).$$
- **Formalization**: Using the consistent step index $R(k) = (F_{X^+}^T(k))^{-1}\Lambda(k+1)$
  yields the exact Hager reduced-gradient identity
  $-F_u^T(k)\,R(k) = h(k)\sum_{i=1}^s b_i f_u^T(x_i(k+1), u(k))\lambda_i(k)$ in
  [`Papers.arxiv_2101_05829.neg_discreteJacUAdj_eq_hager`](Papers/arxiv_2101_05829/DiscreteAdjoint.lean) and
  [`Papers.arxiv_2101_05829.sum_neg_discreteJacUAdj_eq_hager`](Papers/arxiv_2101_05829/DiscreteAdjoint.lean), on which all
  downstream reduced-gradient convergence theorems in
  [`Papers/arxiv_2101_05829/Convergence.lean`](Papers/arxiv_2101_05829/Convergence.lean) are proved.

---

### 4. Sign Discrepancy in Entry $\bar{a}_{22}$ of the Printed 3-Stage Radau IA Matrix $\bar{A}$ (Section 5, Eq. (5.84))

- **Source location**: Section 5, Eq. (5.84) (`arXiv:2101.05829v1`).
- **Discrepancy**: In the matrix $\bar{A}$ of the adjoint 3-stage Radau IA Runge–Kutta scheme
  corresponding to 3-stage Radau IIA via $\bar{a}_{ij} = \frac{a_{ji} b_j}{b_i}$, Eq. (5.84) prints
  the `(2, 2)` entry as
  $$\bar{a}_{22}^{\mathrm{printed}} = \frac{11}{45} - \frac{7\sqrt{6}}{360},$$
  whereas the adjoint relation $\bar{a}_{22} = a_{22}$ (and Hairer–Wanner 1996, p. 73) gives
  $$\bar{a}_{22} = \frac{11}{45} + \frac{7\sqrt{6}}{360}.$$
- **Counterexample**: [`Papers.arxiv_2101_05829.radauIA3_printed_entry22_sign_erratum`](Papers/arxiv_2101_05829/ForwardConvergence.lean)
  defines [`Papers.arxiv_2101_05829.printedRadauIA3Tableau`](Papers/arxiv_2101_05829/ForwardConvergence.lean) verbatim from
  Eq. (5.84) and proves under standard Lean axioms that
  $\bar{a}_{22}^{\mathrm{printed}} \neq \bar{a}_{22}$ and that the printed tableau fails node
  consistency ($\bar{c}_2 = \sum_j \bar{a}_{2j}$) as well as stage orders $C(1)$ and $C(2)$.
- **Formalization**: Using `ButcherTableau.radauIA3Tableau` with the true entry
  $\frac{11}{45} + \frac{7\sqrt{6}}{360}$,
  [`Papers.arxiv_2101_05829.radauIA3_order_properties`](Papers/arxiv_2101_05829/ForwardConvergence.lean) proves $B(5)$,
  $C(2)$, $D(3)$, node consistency, and classical order $5$, and all downstream adjoint and
  reduced-gradient convergence results in
  [`Papers/arxiv_2101_05829/AdjointConvergence.lean`](Papers/arxiv_2101_05829/AdjointConvergence.lean) and
  [`Papers/arxiv_2101_05829/Convergence.lean`](Papers/arxiv_2101_05829/Convergence.lean) hold in full.

---

### 5. General-Tableau Convergence Exponents and Explicit Regularity / Step-Size Hypotheses (Section 5, Eqs. (5.95)–(5.105))

- **Source location**: Section 5, Eqs. (5.95)–(5.105) (`arXiv:2101.05829v1`).
- **Discrepancy and clarification**: In Eq. (5.82), the forward stage global error for a general
  tableau of classical order $p$ and stage order $q$ is $O(h_m^{\min(p, q+1)})$. In the subsequent
  general-tableau adjoint and reduced-gradient error formulas, Eqs. (5.95)–(5.105) write
  $\bar{p}_d = \min(\bar{p}, q+1)$, $\bar{q}_d + 1 = \min(\bar{q}+1, \bar{p}_d, q+2)$, and
  $\tilde{p}_d = \min(\tilde{p}, q+1, \bar{q}_d+1)$, omitting $p$ from the forward stage exponent
  $\min(p, q+1)$. For 3-stage Radau IIA/IA ($p = \bar{p} = \tilde{p} = 5$, $q = 3$, $\bar{q} = 2$),
  $q + 1 = 4 \le 5 = p$, so all Radau IIA/IA rates are unaffected ($\bar{p}_d = 4$,
  $\bar{q}_d + 1 = 3$, $\tilde{p}_d = 3$). For general tableaux with $p < q + 1$, however, the
  forward stage perturbation scales as $O(h_m^{\min(p, q+1)})$ and $p$ must be retained.
  Additionally, where the paper informally assumes Lipschitz continuity of $f$ and its partial
  derivatives and invokes stiff-regime coercivity bounds, the formalization states explicit
  regularity (`ContDiff ℝ (max p q + 1)`, specializing to `ContDiff ℝ 6` for forward 3-stage Radau
  IIA and `ContDiff ℝ 7` for adjoint/reduced-gradient 3-stage Radau IIA/IA) and non-stiff
  contraction step-size thresholds $h_0 > 0$.
- **Formalization**: [`Papers.arxiv_2101_05829.discrete_adjoint_local_and_global_error`](Papers/arxiv_2101_05829/AdjointConvergence.lean)
  and [`Papers.arxiv_2101_05829.discrete_reduced_gradient_convergence`](Papers/arxiv_2101_05829/Convergence.lean) restore
  $\min(p, q+1)$ in the general-tableau exponents, while
  [`Papers.arxiv_2101_05829.discrete_adjoint_radauIIA3_global_error`](Papers/arxiv_2101_05829/AdjointConvergence.lean) and
  [`Papers.arxiv_2101_05829.discrete_reduced_gradient_radauIIA3_convergence`](Papers/arxiv_2101_05829/Convergence.lean)
  recover the exact 3-stage Radau IIA/IA rates $O(h_k h_m^4)$, $O(h_m^4)$, $O(h_m^3)$, and
  $O(h_m^3)$ uniformly over arbitrary variable-step grids.

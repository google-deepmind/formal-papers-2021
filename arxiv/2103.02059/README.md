# Observer Path Planning for Maximum Information (`arXiv:2103.02059v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the optimal control formulations, Pontryagin Maximum Principle,
analytical optimality conditions, polar coordinate formulation, and numerical discretization
convergence results from C. Yalçın Kaya, *Observer Path Planning for Maximum Information*
(`arXiv:2103.02059v2`, *Optimization*, 2021).

## Formalization Notes

1. **Section 4 (`bot6.tex`, lines 605–606, polar coordinate ODE for `β`)**:
   In the Section 4 paragraph *Formulation in polar coordinates* of `arXiv:2103.02059v2`
   (`bot6.tex`, lines 605–606), the polar bearing-angle differential equation is written as
   $$\dot{\beta}(t) = \frac{v}{r(t)}\sin(\beta(t) - \theta(t))\,.$$
   Under the stated definitions $r(t) = (x(t)^2 + y(t)^2)^{1/2}$, $\tan\beta(t) = y(t)/x(t)$ (with
   $x = r\cos\beta$, $y = r\sin\beta$), and Cartesian dynamics
   $\dot{x}(t) = v\cos\theta(t)$, $\dot{y}(t) = v\sin\theta(t)$, differentiating
   $x = r\cos\beta$ and $y = r\sin\beta$ yields
   $$\dot{\beta}(t) = \frac{v}{r(t)}\sin(\theta(t) - \beta(t)) = -\frac{v}{r(t)}\sin(\beta(t) - \theta(t))\,,$$
   so the stated formula omits a minus sign (equivalently, reverses the argument of $\sin$).

   - **Formal repair**: `Papers.arxiv_2103_02059.polarBearing_hasDerivAt` and
     `Papers.arxiv_2103_02059.exists_polar_lift_of_isAdmissibleP3` in
     [`PolarCoordinates.lean`](Papers/arxiv_2103_02059/PolarCoordinates.lean) prove the exact identity
     $\dot{\beta}(t) = (v/r(t))\sin(\theta(t) - \beta(t)) = -(v/r(t))\sin(\beta(t) - \theta(t))$
     globally on $(0, t_f)$ along any `(P3)`-admissible trajectory.
   - **Formal counterexample**: `Papers.arxiv_2103_02059.polar_beta_sign_counterexample` in
     [`PolarCoordinates.lean`](Papers/arxiv_2103_02059/PolarCoordinates.lean) exhibits an explicit
     `(P3)`-admissible straight-line trajectory ($t_f = 1$, $v = 40$, $(x_0, y_0) = (5, 0)$,
     $\theta_0 = \pi/2$, $u \equiv 0$, $x(t) = 5$, $y(t) = 40t$, $\beta(t) = \arctan(8t)$) on
     which $(v/r(t))\sin(\beta(t) - \theta(t)) < 0$ whereas $\dot{\beta}(t) > 0$ (explicitly
     $\dot{\beta}(0) = +8 \neq -8$ and $\dot{\beta}(1/2) > 0$ while $(v/r(1/2))\sin(\beta(1/2) - \theta(1/2)) < 0$).

## Source & Attribution

- **Title**: *Observer Path Planning for Maximum Information*
- **Author(s)**: C. Yalçın Kaya
- **Copyright**: Copyright © 2021 C. Yalçın Kaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02059 (`arXiv:2103.02059v2`, source file `bot6.tex`,
  dated 2021-03-02); DOI: https://doi.org/10.1080/02331934.2021.2011868; *Optimization*, 2021
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All analytical results in Sections 1, 2, and 4 and the benchmark feasibility and discretization
convergence theorems supporting Section 3 are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars:

- **Formalized**: relative kinematics and bearing measurements on `Real.arctan2`, Fisher
  information matrix symmetry, positive semidefiniteness, and determinant positivity; Mayer
  reformulation `(P1)` and extensions `(P2)` and `(P3)`; `(P1)`–`(P2)` infimum equivalence, `(P2)`
  nonexistence/initial-course obstruction, and `(P3) → (P1)` convergence as the curvature bound
  `a → ∞`; local and global Pontryagin Maximum Principle for `(P1)` and `(P3)` via smooth
  origin-avoiding regularization; nonvanishing adjoints and expanded adjoint ODEs; bang-bang
  switching law, switching-point transitions, `λ̇_θ(tf) = 0`, singular-arc characterization, `(P1)`
  optimal control law (in both tangent/modulo-`π` and two-argument `Real.arctan2 (-λ_y) (-λ_x)`
  modulo-`2π` minimizer forms), terminal indeterminacy, arc synthesis, and `x`-axis reflection
  symmetry; global `C¹` polar coordinate lift `(r, β)` with corrected `β̇` sign and a concrete
  `(P3)`-admissible counterexample to the Section 4 sign; non-vacuity on the Oshman–Davidson
  benchmark; and convergence of the Euler (`Dynamics.timeGridNode`/`timeGridStep`) and composite
  trapezoidal (`intervalIntegral.compositeTrapezoidal`) quadrature discretizations of the Mayer
  objective.
- **Outside deductive scope**: the finite-dimensional numerical NLP experiments in Section 3 (AMPL /
  Ipopt solves on 1,000 grid points, Figures 2–6, and Table 1 numerical objective values).

## Module Overview

| Module | Contents |
|:--- |:--- |
| [`Model.lean`](Papers/arxiv_2103_02059/Model.lean) | Kinematics (`relativePos`, `hasDerivAt_relativePos`), `Real.arctan2` identities, `fisherMatrix`, positive semidefiniteness, `det_fisherMatrix_pos`, `fisherMatrix_posDef`, `W^{1,2}` / `L^2` / `L^∞` carriers |
| [`Formulations.lean`](Papers/arxiv_2103_02059/Formulations.lean) | `(P1)`/`(P2)`/`(P3)` admissibility & optimality, trajectory projections, `det_fisherMatrix_eq_P3`, `isOptimalP1_iff_max_det_fisherMatrix`, `isOptimalP3_iff_max_det_fisherMatrix`, sub-range boundedness |
| [`RampApproximation.lean`](Papers/arxiv_2103_02059/RampApproximation.lean) | Smooth initial-heading ramp approximations in `L¹` and integral stability bounds |
| [`ProblemEquivalence.lean`](Papers/arxiv_2103_02059/ProblemEquivalence.lean) | `approx_P2_of_isAdmissibleP1`, `sublevel_P2_iff_P1`, `nonempty_admissible_P2_iff_P1`, `bddBelow_mayerObjective_P2_iff_P1`, `inf_mayerObjective_P2_eq_P1` |
| [`LocalPMP.lean`](Papers/arxiv_2103_02059/LocalPMP.lean) | Fixed-initial-state local Pontryagin Maximum Principle and smooth radial cutoff `regInvR4` |
| [`RegularizedFields.lean`](Papers/arxiv_2103_02059/RegularizedFields.lean) | Smoothly regularized fields `regFieldP3`, `regFieldP1`, `IsRegularControlField`, Jacobian agreement |
| [`Adjoints.lean`](Papers/arxiv_2103_02059/Adjoints.lean) | Hamiltonians `hamiltonianP3`/`P1`, terminal cost gradients, `adjointP3_expanded_iff`, `adjointP1_expanded_iff` |
| [`MaximumPrinciple.lean`](Papers/arxiv_2103_02059/MaximumPrinciple.lean) | Nonvanishing adjoints (`adjointP3_ne_zero`, `adjointP1_ne_zero`), `local_maximumPrinciple_P3`, `maximumPrinciple_P3` |
| [`MaximumPrincipleP1.lean`](Papers/arxiv_2103_02059/MaximumPrincipleP1.lean) | `local_maximumPrinciple_P1`, `maximumPrinciple_P1`, `(P2)` nonexistence (`not_isOptimalP2_of_no_optimal_P1`) |
| [`Optimality.lean`](Papers/arxiv_2103_02059/Optimality.lean) | Propositions 1–3, Fact 1 (`hasDerivWithinAt_switching_terminal`), Remark 2, Corollary 1 (`bang_and_interior_arcs_P3`) |
| [`SymmetryAndLimit.lean`](Papers/arxiv_2103_02059/SymmetryAndLimit.lean) | Switching sign transitions, `(P2)` initial-course necessity, `(P3) → (P1)` limits (`a → ∞`), `x`-axis reflection symmetry |
| [`PolarCoordinates.lean`](Papers/arxiv_2103_02059/PolarCoordinates.lean) | Global polar lift (`exists_polar_lift_of_isAdmissibleP3`), `polar_fisherIntegrands_eq`, Section 4 `β̇` sign counterexample |
| [`Discretization.lean`](Papers/arxiv_2103_02059/Discretization.lean) | Oshman–Davidson benchmark non-vacuity & sub-range boundedness, Euler & composite trapezoidal Mayer objective convergence |
| [`../arxiv-2103.02059.lean`](Papers/arxiv_2103_02059/) | Root module exporting the formalization |

## Source Correspondence

| Source section / result | Lean declaration(s) |
|:--- |:--- |
| Sec. 1, Eqs. `(1)`–`(2)`: Relative position, kinematics, `tan(β + w) = y / x` | `relativePos`, `hasDerivAt_relativePos`, `tan_arctan2`, `cos_arctan2`, `sin_arctan2` |
| Sec. 1, Eq. `(3)`: Fisher information matrix `F(θ)` | `fisherMatrix`, `fisherMatrix_symm`, `fisherMatrix_posSemidef_of_continuousOn`, `det_fisherMatrix_pos`, `fisherMatrix_posDef` |
| Sec. 2: Mayer reformulation `(P1)`, `(P2)`, `(P3)` | `IsAdmissibleP1`, `IsOptimalP1`, `IsAdmissibleP2`, `IsOptimalP2`, `IsAdmissibleP3`, `IsOptimalP3`, `det_fisherMatrix_eq_P3`, `isOptimalP1_iff_max_det_fisherMatrix`, `isOptimalP3_iff_max_det_fisherMatrix` |
| Sec. 2: `(P2)` nonexistence / initial-course obstruction | `sublevel_P2_iff_P1`, `bddBelow_mayerObjective_P2_iff_P1`, `inf_mayerObjective_P2_eq_P1`, `exists_optimal_P1_of_optimal_P2`, `not_isOptimalP2_of_no_optimal_P1`, `optimalControlP2_initial_course_necessary` |
| Sec. 2: `(P3) → (P1)` as `a → ∞` | `approx_P3_of_isAdmissibleP1`, `tendsto_inf_mayerObjective_P3_atTop`, `tendsto_inf_mayerObjective_P3_free_theta0_atTop`, `tendsto_inf_mayerObjective_P3_atTop_of_lt_initial_range` |
| Sec. 2.1, Eqs. `(4)`–`(6c)`: `(P3)` Hamiltonian & adjoint ODEs | `hamiltonianP3`, `terminalCostP3`, `IsAdjointP3`, `adjointP3_expanded_iff` |
| Sec. 2.1: Maximum Principle for `(P3)` | `adjointP3_ne_zero`, `local_maximumPrinciple_P3`, `maximumPrinciple_P3` |
| Sec. 2.1, Proposition 1 & bang-bang/singular regimes | `optimalControlP3_of_switching`, `IsBangBangOn`, `IsSingularOn`, `bangBang_ae_abs_eq`, `optimalControlP3_switch_of_sign_change` |
| Sec. 2.1, Fact 1 (`λ̇_θ(tf) = 0`) | `hasDerivWithinAt_switching_terminal`, `hasDerivWithinAt_switching_terminal_of_admissible` |
| Sec. 2.1, Proposition 2 (singular arc) | `singular_control_eq_zero`, `singular_control_tan_eq`, `singular_control_arctan_mod_pi`, `singular_control_of_optimalP3` |
| Sec. 2.2, Eqs. `(9)`–`(10e)`: `(P1)` Hamiltonian & adjoints | `hamiltonianP1`, `terminalCostP1`, `IsAdjointP1`, `adjointP1_expanded_iff`, `maximumPrinciple_P1` |
| Sec. 2.2, Proposition 3, Remark 2, Corollary 1 | `optimalControlP1_minimizer_eq`, `optimalControlP1_principal_arctan_eq`, `optimalControlP1_stationarity`, `optimalControlP1_terminal_indeterminate`, `optimalControlP1_terminal_indeterminate_of_admissible`, `bang_and_interior_arcs_P3` |
| Sec. 3: Oshman–Davidson benchmark & Euler/trapezoidal schemes | `oshmanDavidson_benchmark_admissible_P3`, `oshmanDavidson_benchmark_admissible_P1`, `oshmanDavidson_subrange_nonempty_and_bddBelow_P1`, `tendsto_euler_mayerObjective_P3`, `tendsto_trapezoidal_mayerObjective_P3` |
| Sec. 3.2: Reflection symmetry about the `x`-axis | `reflectXAxisStateP3`, `isOptimalP3_reflectXAxis`, `reflectXAxisStateP1`, `isOptimalP1_reflectXAxis` |
| Sec. 4: Polar coordinates `(r, β)` (corrected `β̇` sign) | `polarRadius`, `polarRadius_hasDerivAt`, `polarBearing_hasDerivAt`, `polar_fisherIntegrands_eq`, `exists_polar_lift_of_isAdmissibleP3`, `polar_beta_sign_counterexample` |

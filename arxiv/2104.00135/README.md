# Optimal Driving Strategies for a Fleet of Trains on Level Track (`arXiv:2104.00135v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, optimality conditions, convex timetable structure,
and stochastic separation analysis from `arXiv:2104.00135v4` (`tsft_arxiv_20220616.tex`, updated
15 June 2022; internal TeX title date 11 February 2022). All declarations live in
`namespace Papers.arxiv_2104_00135` and compile under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems or open-conjecture hypotheses.

## Formalization Notes

Source examined: Phil Howlett, Peter Pudney, and Amie Albrecht (listed in arXiv metadata as Amie
Albrecht, Phil Howlett, and Peter Pudney), *"Optimal driving strategies for a fleet of trains on
level track with prescribed intermediate signal times and safe separation"*, `arXiv:2104.00135v4`
(`tsft_arxiv_20220616.tex`, updated 15 June 2022; internal TeX title date 11 February 2022).

During formalization, five minor typographical or boundary-indexing discrepancies were identified in
compiled displays of `arXiv:2104.00135v4`. None alters the qualitative convexity, stationarity, or
algorithmic conclusions of the paper; each is documented below alongside its Lean counterexample on
the paper's concrete carriers and its amended theorem.

---

### 1. Odd-Section Active-Separation Timetable Entries (Section 5, Table 2, lines 391–392)

- **Source location**: Section 5 ("The time constraints for individual trains in the fleet"),
  Table 2, rows $\mathfrak{T}_{k+1}$ and $\mathfrak{T}_{k+2}$, column $t_{i, 2k - 2}$, lines
  391–392 of `tsft_arxiv_20220616.tex` (`arXiv:2104.00135v4`).
- **Note**: For odd section count $n = 2k + 1$, the active-separation recursion
  $t_{i+1, j-1} = t_{i, j+1}$ ($j = 1, \dots, n - 1$) equates $t_{k+1, 2k - 2}$ with $t_{k, 2k}$,
  which is the penultimate signal entry $h_{3k - 1}$ in row $\mathfrak{T}_k$ directly above and two
  columns to the right, and equates $t_{k+2, 2k - 2}$ with $t_{k+1, 2k} = h_{3k}$. Table 2 prints
  $h_{3k - 2}$ in column $t_{i, 2k-2}$ of both row $\mathfrak{T}_{k+1}$ (line 391) and row
  $\mathfrak{T}_{k+2}$ (line 392) instead of $h_{3k-1}$ and $h_{3k}$, respectively.
- **Lean counterexamples**:
  - `Papers.arxiv_2104_00135.erratum4_table2_counterexample` (in
    `Papers/arxiv_2104_00135/FleetSchedule.lean`) evaluates `fleetSchedule 3 5 T h` ($k = 2$,
    $n = 5$, $m = 3$, zero-based parameter vector `h : Fin 6 → ℝ` where `h 3` represents $h_4 =
    h_{3k-2}$ and `h 4` represents $h_5 = h_{3k-1}$), proving `fleetSchedule 3 5 T h 2 2 = h 4` and
    `h 3 ≠ h 4` for every feasible schedule `IsFeasibleTrainSchedule (fleetSchedule 3 5 T h)`.
  - `Papers.arxiv_2104_00135.erratum4_table2_row_kPlus2_counterexample` (in
    `Papers/arxiv_2104_00135/FleetSchedule.lean`) evaluates `fleetSchedule 4 5 T h` ($k = 2$,
    $n = 5$, $m = 4$, zero-based parameter vector `h : Fin 7 → ℝ` where `h 3` represents $h_4 =
    h_{3k-2}$ and `h 5` represents $h_6 = h_{3k}$), proving `fleetSchedule 4 5 T h 3 2 = h 5` and
    `h 3 ≠ h 5` for every feasible schedule `IsFeasibleTrainSchedule (fleetSchedule 4 5 T h)`.
- **Formalized statement**: `Papers.arxiv_2104_00135.fleetSchedule`,
  `Papers.arxiv_2104_00135.isActiveSeparated_fleetSchedule`, and
  `Papers.arxiv_2104_00135.fleetSchedule_eq_coord` define and characterize the exact recursive
  schedule for arbitrary $m$ and $n$.

---

### 2. Boundary Signal Terms in Fleet Cost Partial Derivatives (Section 6 Equation (18), lines 427–433; Section 7 Equation (23), line 480)

- **Source location**: Section 6 ("The optimization problem with constant-speed strategies"),
  Equation (18), lines 427–433 of `tsft_arxiv_20220616.tex` (`arXiv:2104.00135v4`), and
  analogously Section 7 ("The optimization problem with realistic optimal driving strategies"),
  Equation (23), line 480.
- **Note**: For a single train $i$, the partial derivatives $\partial L_i / \partial h_k$ (Equation
  (18)) and $\partial J_i / \partial h_k$ (Equation (23)) are written as
  $\sum_{j \in \mathcal{F}_{i,k}} [\psi_i(W_{i,j+1}) - \psi_i(W_{i,j})]$ and
  $\sum_{j \in \mathcal{F}_{i,k}} [\psi_i(V_{i,j+1}) - \psi_i(V_{i,j})]$, treating every index
  $j \in \mathcal{F}_{i,k}$ as an interior signal flanked by both a preceding section $j$ and a
  succeeding section $j + 1$. For trains $i \ge 2$ in Tables 1 and 2, the initial departure time
  $t_{i,0}$ and terminal arrival time $t_{i,n} = t_{i,0} + T$ also depend on parameters $h_k$
  (for example, $t_{2,0} = h_2$ and $t_{2,n} = h_2 + T$): an occurrence at $j = 0$ contributes only
  $+\psi_i(W_{i,1})$ (resp. $+\psi_i(V_{i,1})$), and an occurrence at $j = n$ contributes only
  $-\psi_i(W_{i,n})$ (resp. $-\psi_i(V_{i,n})$).
- **Lean counterexample**: `Papers.arxiv_2104_00135.erratum2_partial_counterexample` (in
  `Papers/arxiv_2104_00135/ConstantSpeedOpt.lean`) constructs a genuine 4-section `TrackPartition 4`
  with `class385Train` resistance and a feasible parameter vector `h ∈ feasibleParamSet 2 4 400`,
  proving that for the second train (`i = 1` in zero-based indexing) and parameter `h 1` ($h_2$),
  `fleetScheduleIndexSet 2 4 1 1 = {0, 4}` contains zero interior signal indices whereas the true
  partial derivative of `trainConstSpeedCost` with respect to `h 1` is strictly nonzero.
- **Formalized statement**: `Papers.arxiv_2104_00135.hasDerivAt_trainConstSpeedCost_update` (and
  its realistic counterparts `Papers.arxiv_2104_00135.hasDerivAt_realisticFleetCost_coord` and
  `Papers.arxiv_2104_00135.hasDerivAt_realisticFleetCost_fleetSchedule`) state the exact
  all-index difference
  $\sum_{j: j.\mathrm{castSucc} \in \mathcal{F}_{i,k}} \psi_{i,j} -
  \sum_{j: j.\mathrm{succ} \in \mathcal{F}_{i,k}} \psi_{i,j}$, with interior specializations
  `Papers.arxiv_2104_00135.hasDerivAt_trainConstSpeedCost_update_interior`,
  `Papers.arxiv_2104_00135.realisticGradientExpr_interior`, and
  `Papers.arxiv_2104_00135.hasDerivAt_realisticFleetCost_coord_interior` when
  $0, n \notin \mathcal{F}_{i,k}$.

---

### 3. Dimension and Index Range in the Tridiagonal Hessian Leading Principal Minor Formula (Section 6, lines 444–456)

- **Source location**: Section 6 ("The optimization problem with constant-speed strategies"),
  matrix dimension $P_i \in \mathbb{R}^{n \times n}$ (line 444) and unnumbered display for
  $\det P_{i,r}$ and definition of $\mathcal{P}_r$ (lines 452–456) of `tsft_arxiv_20220616.tex`
  (`arXiv:2104.00135v4`).
- **Note**: For an $n$-section journey with fixed endpoint times $g_{i,0}$ and $g_{i,n} =
  g_{i,0} + T$, there are $n - 1$ free interior signal times $g_{i,1}, \dots, g_{i,n-1}$, so the
  single-train Hessian $P_i$ has dimension $(n - 1) \times (n - 1)$ (rather than $n \times n$) and
  its $r$-th leading principal minor ($1 \le r \le n - 1$) depends only on the first $r + 1$ section
  weights $\beta_{i,1}, \dots, \beta_{i,r+1}$: $\det P_{i,r}$ sums $\prod_{j=1}^r \beta_{i,\sigma(j)}$
  over strictly increasing $r$-tuples $1 \le \sigma(1) < \cdots < \sigma(r) \le r + 1$. Line 456
  writes the upper bound as $\sigma(r) \le n$ instead of $\sigma(r) \le r + 1$.
- **Lean counterexample**: `Papers.arxiv_2104_00135.erratum1_minor_counterexample` (in
  `Papers/arxiv_2104_00135/ConstantSpeedHessian.lean`) instantiates concrete section curvature
  weights $\beta = \mathrm{sectionCurvatureWeight}\; P\; \mathrm{class385Train.toTrainResistance}\;
  g$ on a 3-section `TrackPartition 3` (`![0, 1000, 3000, 6000]`) and strictly increasing signal
  schedule `g = ![0, 100, 200, 300]` ($r = 1$), proving that
  `(leadingMinor (singleTrainHessian β) 1 _).det = β 0 + β 1` is strictly distinct from the sum
  over $1$-element subsets of `Fin 3` ($\beta_0 + \beta_1 + \beta_2$).
- **Formalized statement**: `Papers.arxiv_2104_00135.hasDerivAt_deriv_trainConstSpeedCost_eq_singleTrainHessian`
  bridges the interior second partial derivatives of `trainConstSpeedCost` to
  `singleTrainHessian (sectionCurvatureWeight P R g)` of size `(n - 1) × (n - 1)`,
  `det_leadingMinor` proves that for every $r \le n - 1$ the $r \times r$ leading principal minor
  determinant equals the sum of products over $r$-element subsets of `Fin (r + 1)`, and
  `det_leadingMinor_pos` and `posDef_singleTrainHessian` establish strict positivity and positive
  definiteness.

---

### 4. Normalization Factor in the Journey-Time Error Gaussian Density (Section 11.2, Equation (47), line 1173)

- **Source location**: Section 11.2 ("An elementary stochastic model"), Equation (47), line 1173
  of `tsft_arxiv_20220616.tex` (`arXiv:2104.00135v4`).
- **Note**: For a zero-mean Gaussian journey-time error $\rho$ of variance $\theta^2 t$
  (or more generally $\theta^2 (t - t_{j-1})$ on $[t_{j-1}, t_j]$), Equation (47) prints the
  probability density as $f(\rho) = (1 / (\theta \sqrt{2 \pi t})) \exp[-\rho^2 / (\theta^2 t)]$,
  omitting the factor of $2$ in the denominator of the exponent. Without that factor of $2$, the
  displayed function integrates over $\mathbb{R}$ to $1 / \sqrt{2}$ rather than $1$.
- **Lean counterexample**: `Papers.arxiv_2104_00135.integral_paperUnscaledNormalFormula` and
  `Papers.arxiv_2104_00135.integral_paperUnscaledNormalFormula_ne_one` (in
  `Papers/arxiv_2104_00135/StochasticSeparation.lean`) prove that for every $\theta > 0$ and
  $t > 0$, the Lebesgue integral of `paperUnscaledNormalFormula θ t` over `ℝ` equals
  $1 / \sqrt{2} \neq 1$.
- **Formalized statement**: `Papers.arxiv_2104_00135.hasLaw_journeyTimeError`,
  `Papers.arxiv_2104_00135.gaussianPDFReal_journeyTimeError_eq`, and
  `Papers.arxiv_2104_00135.integral_repairedNormalDensity_eq_one` prove that `journeyTimeError`
  has law `gaussianReal 0 (θ ^ 2 * (t - t₀))` with exact unit-mass Lebesgue density
  $(\theta \sqrt{2 \pi (t - t_0)})^{-1} \exp(-\rho^2 / (2 \theta^2 (t - t_0)))$.

---

### 5. Missing Resistance Factor in the Case 2 Peak-Speed Partial Derivative (Appendix A.1, line 1403)

- **Source location**: Appendix A.1 ("Optimal strategies with intermediate time constraints"), Case 2,
  fourth display equation for $\partial \mathcal{J} / \partial V_2$, line 1403 of
  `tsft_arxiv_20220616.tex` (`arXiv:2104.00135v4`).
- **Note**: Differentiating the Case 2 Lagrangian
  $\mathcal{J}(\mathbf{U}, \mathbf{V}) = J(\mathbf{U}, \mathbf{V}) + \lambda \xi_2 +
  \mu_1(\tau_1 - h_1) + \mu_2(\tau_2 - h_2 + h_1)$ with respect to the peak speed $V_2 \in
  (0, V_{\sup})$ combines the acceleration and coasting integrands at $V_2$ via
  $\frac{1}{H(V_2) - r(V_2)} + \frac{1}{r(V_2)} = \frac{H(V_2)}{r(V_2)(H(V_2) - r(V_2))}$, yielding
  $\frac{\partial \mathcal{J}}{\partial V_2} = \frac{[\varphi(V_2) - \lambda V_2 + \mu_2]
  H(V_2)}{r(V_2)(H(V_2) - r(V_2))}$. Line 1403 omits the factor $r(V_2)$ in the denominator. Because
  $r(V_2) > 0$ for all $V_2 > 0$, the zero locus $\varphi(V_2) - \lambda V_2 + \mu_2 = 0$ on line
  1405 and the resulting switching-speed formula $U_1 = U_s^\dag(U_2, V_1, V_2)$ in Equation (61)
  remain unchanged.
- **Lean counterexample**:
  `Papers.arxiv_2104_00135.deriv_case2Lagrangian_v₂_ne_unscaled_class385Train` (in
  `Papers/arxiv_2104_00135/IntermediateConstraints.lean`) evaluates the derivative of
  `case2Lagrangian` on `class385Train` at concrete interior speeds $0 < V_1 < U_1 < V_2 < V_{\sup}$
  and $0 < U_2 < V_2$, proving inequality with the unscaled expression when
  $\varphi(V_2) - \lambda V_2 + \mu_2 \neq 0$.
- **Formalized statement**: `Papers.arxiv_2104_00135.hasDerivAt_case2Lagrangian_v₂` proves the exact
  derivative formula with $r(V_2)(H(V_2) - r(V_2))$ in the denominator, and
  `Papers.arxiv_2104_00135.case2Lagrangian_stationary_iff` proves the resulting stationarity
  equivalence.

---

### Additional Formalization Note on Cancelled Intermediate Algebra Displays

In Appendix A.2 ("Cost gradient with respect to journey time for journeys with intermediate time
constraints", lines 1440, 1445, 1455, 1520, 1525, and 1535 of `tsft_arxiv_20220616.tex`,
`arXiv:2104.00135v4`), intermediate chain-rule expansion lines contain isolated subscript or
boundary-term slips that cancel before the final cost-gradient Equations (71), (72), (86), and (88)
(all four final equations hold without modification). In
`Papers/arxiv_2104_00135/IntermediateGradients.lean`, both the intermediate sensitivity identities
(`case1Time1_deriv_rel`, `case1Time2_deriv_rel`, `case2_accelCost_elim`) and the final cost
gradients (`hasDerivAt_case1Cost_h₁`, `hasDerivAt_case1Cost_h₂`, `hasDerivAt_case2Cost_h₁`,
`hasDerivAt_case2Cost_h₂`) are proved in exact form.

## Source & Attribution

- **Title**: *Optimal driving strategies for a fleet of trains on level track with prescribed intermediate signal times and safe separation*
- **Author(s)**: Amie Albrecht, Phil Howlett, Peter Pudney (listed in compiled TeX header order as Phil Howlett, Peter Pudney, Amie Albrecht)
- **Copyright**: Copyright © 2021–2022 Amie Albrecht, Phil Howlett, Peter Pudney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.00135 (`arXiv:2104.00135v4`, updated 15 June 2022); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Faithfulness Summary

Every analytical definition, piecewise-smooth point-mass differential equation, position-domain
inverse speed profile, phase-space integral, Lagrangian stationarity equivalence, single-section
and multi-section cost-time gradient, active-separation timetable recursion, tridiagonal Hessian
curvature bridge and minor determinant formula, strict-convexity and uniqueness theorem,
steepest-descent directional derivative and finite-termination bound, rolling-stock performance
comparison, Wiener journey-time error law, Gaussian minimum-separation cumulative distribution
formula, and Donsker functional / step-walk uniform approximation theorem proved in
`arXiv:2104.00135v4` is formalized under standard Lean axioms.

Two background remarks that the source cites from external literature without proof — the
Pontryagin maximum-principle classification of permissible optimal control modes (`[alb4]`, §1.4)
and the heuristic local-convexity remark for realistic fleet cost functions (`[alb9]`, §7, together
with §7's note that $n \ge 3$ journeys without a final-section speedhold parallel the $n = 2$ Case 2
derivation proved in Appendix A.2) — motivate the strategy parameterization in Lean rather than
being internal theorems of `arXiv:2104.00135v4`. In the Glasgow–Edinburgh shuttle case studies (§10
and §11.3), the track geometry, rolling-stock models (`class385Train`, `altTrain`), limiting-speed
and braking-speed enclosures, unconstrained speeds and cost bounds, safe-separation violations,
delayed-schedule timespan properties, timetable templates and concrete timetables
(`cs2Table5Schedule`, `cs2MinSepTimes`, `cs2BufferedTimes`, `cs4Table7Schedule`,
`cs6ScheduledTimes`), twelve-entry constant-speed and realistic cost gradient formulas, concrete
Class 385 stationarity, trajectory, and differentiable implicit-curve witnesses, and simulated
Trial 1 / Trial 107 minimum-separation properties are proved in Lean; the paper's illustrative
typical-speed numerical quadrature values (§10 intro), multi-step floating-point Newton iterates,
and empirical 10,000-trial MATLAB sample averages are numerical illustrations rather than
closed-form algebraic identities. Minor typographical and boundary-indexing discrepancies in
compiled displays are recorded with Lean counterexamples and amended theorems in
`## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2104.00135v4`) | Lean Module(s) | Key Formalized Results |
|:--- |:--- |:--- |
| §1.1–§1.4, §1.10, §10 intro, §11.1 (track partition, equations of motion, resistance $\varphi, \psi$, $U_b, U_s, U_s^\dag$, $V_{\sup}$, time-position bijection) | `Dynamics.lean` | `TrackPartition`, `TrainResistance`, `TrainPerformance`, `vSup`, `davisResistance`, `class385Train`, `altTrain`, `glasgowEdinburghTrack`, `RealisticTrajectory`, `tractiveCost`, `elapsedTimeProfile`, `bijOn_elapsedTimeProfile` |
| §1.3–§1.4, §11.1 (piecewise-smooth phase integrals, inverse-position speed profile $v(x) = x_a^{-1}(x)$, multi-phase `RealisticTrajectory` construction) | `SectionProfile.lean` | `dist_eq_integral_of_maxAccel`, `elapsed_sub_eq_integral_of_maxAccel`, `tractiveCost_eq_integral_of_maxAccel`, `dist_eq_integral_of_coast`, `dist_eq_integral_of_maxBrake`, `forwardAccelPos`, `backwardAccelPos`, `forwardAccelSpeed`, `backwardAccelSpeed`, `sectionAccelSpeedProfile`, `sectionAccelTrajectory`, `sectionAccelTrajectory_tractiveCost`, `class385Train_sectionAccelTrajectory_witness` |
| §1.4, §1.7 (single-section rapid-transit & long-haul strategies, trajectory bridges, $dJ / dT = -\psi(V)$) | `SingleJourney.lean` | `rapidTransitDist`, `rapidTransitTime`, `rapidTransitCost`, `hasDerivAt_rapidTransitCost_eq_neg_psi`, `longHaulHoldLength`, `longHaulTime`, `longHaulCost`, `RealisticTrajectory.optimal_longHaul_time_and_cost`, `hasDerivAt_longHaulCost_of_time`, `class385Train_longHaul_curve_witness` |
| §1.2, §1.6–§1.8, §5 (safe/active/buffered separation, Problem 1–3 decoupling, multi-stop journeys, buffer-shift invariance, Tables 1–2 `fleetSchedule`, `feasibleParamSet`) | `FleetSchedule.lean` | `IsFeasibleTrainSchedule`, `IsSafelySeparated`, `card_separation_constraints`, `card_active_constraint_combinations`, `IsActiveSeparated`, `IsBufferedSeparated`, `RealisticTrajectory.shiftElapsed`, `isMinOn_fleet_tractiveCost_iff`, `IsStoppedSubjourneyFamily`, `gluedSubjourneyControl`, `tractiveCost_gluedSubjourneyControl_eq_sum`, `isMinOn_stoppedSubjourney_tractiveCost_iff`, `fleetSchedule`, `fleetSchedule_closedForm_of_le_half`, `convex_feasibleParamSet`, `nonempty_feasibleParamSet`, `isOpen_feasibleParamSet` |
| §1.5, §6, §10 Case Studies 1–2 (Problem 4 constant-speed fleet cost, exact first & second partial derivatives, Glasgow–Edinburgh timetables) | `ConstantSpeedOpt.lean` | `constSpeedSection`, `trainConstSpeedCost`, `weightedTrainConstSpeedCost`, `fleetConstSpeedCost`, `strictConvexOn_sectionCost`, `uniform_constSpeedCost_le`, `hasDerivAt_trainConstSpeedCost_update`, `hasDerivAt_deriv_trainConstSpeedCost_update`, `cs1Schedule_feasible_and_not_safelySeparated`, `cs1DelayedSchedule_properties`, `cs2MinSepTimes_feasible_and_safelySeparated`, `cs2BufferedTimes_feasible_and_buffered` |
| §6 (curvature weights $\beta_{i,j}$, tridiagonal Hessian $P_i$, leading principal minors, Sylvester positivity, fleet strict convexity, global optimality & uniqueness) | `ConstantSpeedHessian.lean` | `sectionCurvatureWeight`, `singleTrainHessian`, `hasDerivAt_deriv_trainConstSpeedCost_eq_singleTrainHessian`, `posDef_singleTrainHessian`, `det_leadingMinor`, `det_leadingMinor_pos`, `strictConvexOn_fleetConstSpeedCost`, `isMinOn_fleetConstSpeedCost_iff_deriv_eq_zero`, `eq_of_deriv_update_fleetConstSpeedCost_eq_zero` |
| §7 (unified transition integrands, $n$-section realistic speedhold/time/cost, local speed sensitivities, unconditional switching/braking cancellation, 2D implicit curves) | `MultiSectionStrategy.lean`, `MultiSectionGradient.lean` | `transitionAccel`, `multiSectionHold`, `multiSectionTime`, `multiSectionCost`, `multiSectionSpeed_deriv_rel_zero`, `multiSectionSpeed_deriv_rel_interior`, `multiSectionSpeed_deriv_rel_last`, `hasDerivAt_multiSectionCost_of_switchingSpeed`, `hasDerivAt_multiSectionCost_coord_interior`, `exists_class385Train_twoSection_implicit_curve`, `class385Train_multiSection_curve_witness` |
| §7, §9, §10 Case Studies 2, 4 & 5 (Problem 5 realistic fleet cost gradient, Table 5 & Table 7 12-entry shuttle gradients, steepest descent & termination, non-identical rolling stock) | `RealisticFleet.lean` | `AffineShiftSchedule`, `fleetScheduleAffine`, `realisticGradientExpr_eq_constSpeedGradientExpr`, `hasDerivAt_realisticFleetCost_coord`, `hasDerivAt_realisticFleetCost_fleetSchedule`, `realisticFleetCost_gradient_eq_zero_of_isMinOn_feasibleParamSet`, `class385Train_realisticFleet_curve_witness`, `cs2Table5Schedule`, `cs2ConstSpeedGradient_eq_cs4GradientExpr`, `cs4Grad_component_0`–`cs4Grad_component_11`, `exists_steepestDescent_strict_decrease`, `steepestDescent_termination_bound`, `altTrain_resistance_zero_lt_class385Train`, `altTrain_vSup_lt_class385Train` |
| §8, §10 Case Study 3, Appendix A.1–A.2 (two-section Case 1 & Case 2 Lagrangians, stationarity, signal-time cost gradients, progressive Stage 1–3 equations) | `IntermediateConstraints.lean`, `IntermediateGradients.lean` | `case1Lagrangian_stationary_iff`, `case2Lagrangian_stationary_iff`, `class385Train_case1_witness`, `class385Train_case2_witness`, `hasDerivAt_case1Cost_h₁`, `hasDerivAt_case1Cost_h₂`, `hasDerivAt_case2Cost_h₁`, `hasDerivAt_case2Cost_h₂`, `progStage2_speeds_lt_and_gt`, `progStage3_speeds_comparison`, `progStage3_coasting_reversal` |
| §1.10, §11.1–§11.3, Case Study 6, Appendix A.3 (Hadamard product, Wiener journey-time model, Gaussian minimum-separation CDFs, Donsker invariance principle, step-walk proximity) | `StochasticSeparation.lean` | `hadamardProd`, `stochasticElapsedTime`, `hasLaw_journeyTimeError`, `gaussianPDFReal_journeyTimeError_eq`, `existsUnique_stochastic_position`, `probReal_cs6RowMin_le`, `probReal_cs6TotalMin_le`, `tendstoInDistribution_piecewiseWalk_rat`, `tendsto_donskerWalk_stdWienerMeasure_of_unit_sq`, `ae_tendsto_iSup_abs_piecewiseWalk_sub_stepWalk`, `exists_joint_brownian_and_gaussian_innovations` |

# Initial-Boundary Value Problem for 1D Pressureless Gas Dynamics (`arXiv:2104.10537v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lukas Neumann, Michael Oberguggenberger, Manas R. Sahoo, and
Abhrojyoti Sen, *Initial-boundary value problem for 1D pressureless gas dynamics*
(`IBV_PGD_ArXiv18_04_21.tex`,
`arXiv:2104.10537v1`).

## Source & Attribution

- **Title**: *Initial-boundary value problem for 1D pressureless gas dynamics*
- **Author(s)**: Lukas Neumann, Michael Oberguggenberger, Manas R. Sahoo, Abhrojyoti Sen
- **Copyright**: Copyright © 2022 Lukas Neumann, Michael Oberguggenberger, Manas R. Sahoo, Abhrojyoti Sen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10537 (`arXiv:2104.10537`, formalized from `arXiv:2104.10537v1`); DOI: https://doi.org/10.1016/j.jde.2022.01.058; Journal of Differential Equations (Rank #69)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every declaration lives strictly inside `namespace Papers.arxiv_2104_10537`, built on canonical
`Mathlib` measure-theoretic, Lebesgue--Stieltjes, Radon--Nikodym, convex-hull, and calculus
carriers together with `TauCeti.MeasureTheory.Measure.Stieltjes` and
`TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`. All proofs hold
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero extra axioms.

All compiled definitions, constructions, intermediate lemmas, propositions, theorems, and
explicit Section 6 examples in `arXiv:2104.10537v1` (`IBV_PGD_ArXiv18_04_21.tex`, lines 1--1731)
are formalized, under the following faithful precision notes:

- **Discrepancies and sharp repairs**: Concrete admissible counterexamples under all standing
  hypotheses and sharp repaired/qualified theorems are documented in [Formalization Notes](#formalization-notes) for:
  1. Lemma `` apex exclusion (`erratum_l1_apex_counterexample`,
     `initPotentialFun_lt_along_segment`);
  2. Theorem `` cross-regime characteristic-triangle nesting
     (`erratum_l4_crossing_counterexample`, `charTriangle_subset_or_subset_of_*`);
  3. Lemma `` boundary-rarefaction non-uniqueness and crossing non-existence
     (`erratum_curves_bdry_rarefaction_nonunique`, `erratum_curves_crossing_nonexistence`,
     `isForwardCharCurve_forwardCharCurve`);
  4. Lemma `` extended boundary bracket sets `bdryLowerSet`/`bdryUpperSet`,
     non-antitonicity of $S_b(t)$, and crossing-data triangle non-nesting
     (`erratum_contcurves_orig_B_counterexample`, `erratum_contcurves_Sb_nonmonotone_counterexample`,
     `erratum_contcurves_nesting_counterexample`, `countable_exceptionalSet`,
     `initCharCurve_ae_hasDerivAt`, `bdryCharCurve_ae_hasDerivAt`);
  5. Section 5 Entropy Theorem at isolated equal-potential points
     (`erratum_entropy_isolated_eq_counterexample`, `velocity_lt_velocityLeftLim_of_eq_iff`,
     `oleinik_entropy_up_to_boundary`);
  6. Section 6 TikZ / example notes for `fig:bildInBd` and `fig:twoDel` (`ExampleStickyBoundary.lean`,
     `ExampleTwoDeltas.lean`).
- **Test-function regularity**: `weak_mqE_system` ($m_t + q_x = 0$ and $q_t + (2E)_x = 0$) uses
  compactly supported `ContDiff ℝ 2` test functions on $(0, \infty)^2$, while
  `weak_system_m_second_eq`, `weak_system_m_and_euler`, and `thm_boundary_solution` take compactly
  supported `ContDiff ℝ 3` test functions so first partial derivatives remain $C^2$ when applying
  $H_x = -q$ and $H_t = 2E$ via symmetry of second derivatives.
- **Example 2 (`fig:bildInBd`) admissibility**: As noted at line 1562 of the source, setting
  $\rho_0(x) = 0$ for $x > 2$ lies outside the standing hypothesis $\rho_0 > 0$;
  `ExampleStickyBoundary.lean` formalizes an exact admissible extension ($\rho_0 \equiv 1$,
  $u_0(y) = 2$ for $y > 2$) matching Figure `\ref{bildInBd}` identically on $0 \le x \le 2$.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2104_10537'
lake exe axioms --module 'Papers.arxiv_2104_10537'
```

## Module Guide

Top-level umbrella module:
- [`../arxiv-2104.10537.lean`](Papers/arxiv_2104_10537/): Re-exports all 31 leaf modules.

### Generalized Potentials and Geometry (Section 2)
- [`InitialPotential.lean`](Papers/arxiv_2104_10537/InitialPotential.lean): Initial potential $F(y, x, t)$ and $F(x, t)$,
  compactness and extremal minimizers $y_*(x, t), y^*(x, t)$, Lemma ``(2,4),
  Lemma ``, Remark ``(b), segment uniqueness Lemma ``
  (`initPotentialFun_lt_along_segment`), and `erratum_l1_apex_counterexample`.
- [`BoundaryPotential.lean`](Papers/arxiv_2104_10537/BoundaryPotential.lean): Boundary potential $G(\tau, x, t)$ and
  $G(x, t)$, extremal minimizers $\tau_*(x, t), \tau^*(x, t)$, Lemma ``(1,3,5),
  Remark ``, Lemma ``, Lemma ``, and
  Remark ``(a).
- [`EqualPotentialSet.lean`](Papers/arxiv_2104_10537/EqualPotentialSet.lean): Compact interval structure $I(t) = [l(t), r(t)]$
  of $\{x \ge 0 \mid F(x, t) = G(x, t)\}$, rarefaction regime, and persistence forward in time
  (Lemma ``, Corollary ``).
- [`CharacteristicTriangles.lean`](Papers/arxiv_2104_10537/CharacteristicTriangles.lean): Characteristic triangles
  $\Delta(x, t)$, convex-hull characterizations (Definition ``), equal-time interior
  disjointness (Lemmas ``, ``), and slab covering (Lemma ``).
- [`CharacteristicNesting.lean`](Papers/arxiv_2104_10537/CharacteristicNesting.lean): Within-regime and conditional
  cross-regime triangle nesting (Theorem ``) and `erratum_l4_crossing_counterexample`.

### Velocity, Mass Potential, Density Measure, and Traces (Sections 2--4)
- [`SolutionDefs.lean`](Papers/arxiv_2104_10537/SolutionDefs.lean): Generalized velocity $u(x, t)$ (Definition ``)
  and mass potential $m(x, t)$ (Definition ``), denominator positivity, shock squeeze
  bounds, uniform $L^\infty$ bound, joint Borel measurability, spatial monotonicity, and one-sided
  limits.
- [`SolutionMeasures.lean`](Papers/arxiv_2104_10537/SolutionMeasures.lean): Stieltjes density measure $\rho = \partial_x m$
  (`densityMeasure`, `interiorMassMeasure`, Definition ``), momentum potential
  $q(x, t)$ (`\eqref{e3.1}`), boundary velocity sign characterization (Lemma ``),
  and active witnesses (`exists_admissible_initShock_witness`, `exists_admissible_bdryShock_witness`,
  `exists_admissible_bdryDirac_witness`).
- [`InitialTrace.lean`](Papers/arxiv_2104_10537/InitialTrace.lean): Quadratic variational rate and initial traces
  $u(x, t) \to u_0(x)$ a.e., $m(x, t) \to \int_0^x \rho_0$, and $\rho(\cdot, t) \rightharpoonup \rho_0$
  as $t \searrow 0$ (Theorem `` initial traces) plus
  `exists_admissible_initialTrace_witness`.
- [`BoundaryTrace.lean`](Papers/arxiv_2104_10537/BoundaryTrace.lean): Boundary velocity trace $u(x, t) \to u_b(t)$ a.e.,
  plus smooth boundary traces $\rho \to \rho_b$, $u \to u_b$, and $\rho u \to \rho_b u_b$ as
  $x \searrow 0$ for $C^1$ $u_b$ and locally Lipschitz $\rho_b$ when $G(0, t) < F(0, t)$
  (Theorem `` boundary traces) plus `exists_admissible_smooth_bdryTrace_witness`.

### Forward and Generalized Characteristics (Sections 2--3)
- [`ForwardCharacteristicDefs.lean`](Papers/arxiv_2104_10537/ForwardCharacteristicDefs.lean): `IsForwardCharCurve`,
  `IsForwardCharCurveOn`, canonical selector `forwardCharCurve`, unconditional global Lipschitz
  continuity, and double-difference-quotient slope helpers.
- [`ForwardCharacteristicSlopes.lean`](Papers/arxiv_2104_10537/ForwardCharacteristicSlopes.lean): All five right-derivative
  slope limits and `hasDerivWithinAt_velocity_of_monotoneOn_charTriangle`
  (Lemma `` (i)--(v)).
- [`ForwardCharacteristics.lean`](Papers/arxiv_2104_10537/ForwardCharacteristics.lean): Forward characteristic a.e. ODE,
  measurability, existence/uniqueness under $G(0, \tau) < F(0, \tau)$ or $u_0 \ge 0$,
  `erratum_curves_bdry_rarefaction_nonunique`, and `erratum_curves_crossing_nonexistence`.
- [`GeneralizedCharacteristicDefs.lean`](Papers/arxiv_2104_10537/GeneralizedCharacteristicDefs.lean): Extended bracket sets,
  Filippov curves `initCharCurve` ($X(\eta, t)$) and `bdryCharCurve` ($Y(\xi, t)$), and
  unconditional `countable_exceptionalSet` (Lemma ``).
- [`GeneralizedCharacteristicRegularity.lean`](Papers/arxiv_2104_10537/GeneralizedCharacteristicRegularity.lean): Unconditional
  global `velocitySupBound`-Lipschitz continuity in time, coercivity, and joint Borel measurability
  of $X$ and $Y$.
- [`GeneralizedCharacteristics.lean`](Papers/arxiv_2104_10537/GeneralizedCharacteristics.lean): Time measurability of
  $u(X, t)$ / $u(Y, t)$, unconditional a.e. ODEs (`initCharCurve_ae_hasDerivAt`,
  `bdryCharCurve_ae_hasDerivAt`), conditional global triangle monotonicity, and initial uniqueness
  (`eq_initCharCurve_of_monotoneOn_charTriangle`).
- [`GeneralizedCharacteristicUniqueness.lean`](Papers/arxiv_2104_10537/GeneralizedCharacteristicUniqueness.lean): Boundary
  uniqueness (`eq_bdryCharCurve_of_monotoneOn_charTriangle`), literal paper definitions `origBMinus` /
  `origBPlus`, and the three Section 3 counterexamples (`erratum_contcurves_orig_B_counterexample`,
  `erratum_contcurves_Sb_nonmonotone_counterexample`,
  `erratum_contcurves_nesting_counterexample`).

### Conservation Laws, Weak Solution System, and Entropy (Sections 3--5)
- [`MassConservation.lean`](Papers/arxiv_2104_10537/MassConservation.lean): Combined potential $\mu = \min(F, G)$,
  $\int m\,dx$ and $\int q\,dt$ integral identities (Lemma ``,
  `\eqref{e3.13}`--`\eqref{eq3.20}`), and weak conservation $\partial_t m + \partial_x q = 0$
  (`\eqref{e3.22}`).
- [`MomentumMeasure.lean`](Papers/arxiv_2104_10537/MomentumMeasure.lean): Monotone Stieltjes variation decomposition of $q$,
  symmetric ball-ratio derivative, and $q^+(b, t) - q^+(a, t) = \int_{(a, b]} u\,dm$
  (Lemma ``(i)).
- [`MomentumConservation.lean`](Papers/arxiv_2104_10537/MomentumConservation.lean): Local signed momentum measure
  `momentumSignedMeasureOn`, $dq = u\,dm$ a.e. on $(0, R]$, spatial IBP, first equation of
  `\eqref{system_m}`, and weak continuity equation `\eqref{e1.1}`.
- [`GlobalConservation.lean`](Papers/arxiv_2104_10537/GlobalConservation.lean): Section 4 Conservation Theorem
  ($\rho_0 \in L^1([0, \infty))$): global mass conservation, global signed momentum measure and
  $dq = u\,dm$ on $(0, \infty)$, momentum equality for $G(0, t) \le F(0, t)$, sharp lower bound
  for $F(0, t) < G(0, t)$, and `exists_integrable_conservation_witnesses`.
- [`EntropyCondition.lean`](Papers/arxiv_2104_10537/EntropyCondition.lean): Section 5 Entropy Theorem: spatial left/right
  velocity limits, continuity characterization, unconditional interior and boundary Oleinik entropy
  inequalities, exact isolated-equality criterion (`velocity_lt_velocityLeftLim_of_eq_iff`),
  `erratum_entropy_isolated_eq_counterexample`, and `exists_admissible_entropy_shock_witness`.
- [`EnergyPotential.lean`](Papers/arxiv_2104_10537/EnergyPotential.lean): Kinetic energy potential $E(x, t)$
  (Definition ``, `\eqref{e3.2}`), measurability, mass-variation bound, one-sided
  limits, Rankine--Hugoniot energy jump identity, and Stieltjes decomposition (Lemma ``(ii)).
- [`EnergyConservation.lean`](Papers/arxiv_2104_10537/EnergyConservation.lean): Symmetric ball-ratio convergence to
  $\frac{1}{2} u^2$, `energySignedMeasureOn`, Radon--Nikodym identity $dE = \frac{1}{2} u^2\,dm$
  on $(0, R]$, and IBP against $C^1_c((0, \infty))$ test functions (Lemma ``(ii)).
- [`ActionIntervalCalculus.lean`](Papers/arxiv_2104_10537/ActionIntervalCalculus.lean): Support-box containment, indicator
  antiderivatives, and parametric Leibniz differentiation along pointwise differentiable curves.
- [`EnergyActionFubini.lean`](Papers/arxiv_2104_10537/EnergyActionFubini.lean): Unified Fubini action functional
  `actionFubini`, level-set equivalences away from $l(t)$, spatial integral identity
  `\eqref{e3.24}`, and joint Borel measurability.
- [`EnergyActionWeakTime.lean`](Papers/arxiv_2104_10537/EnergyActionWeakTime.lean): Weak temporal derivative
  $\partial_t H = 2E$ for `actionFubini` via `AbsolutelyContinuousOnInterval` along generalized
  characteristics.
- [`EnergyActionPotential.lean`](Papers/arxiv_2104_10537/EnergyActionPotential.lean): Action potential $H = \min(H_1, H_2)$
  branches, variational formula `\eqref{e3.26}`, inequalities `\eqref{e3.29.2}`, vanishing on
  $I(t)$ with one-sided limits, `\eqref{e3.24}`, and distributional $H_x = -q$ and $H_t = 2E$
  (Lemma ``).
- [`GeneralizedSolution.lean`](Papers/arxiv_2104_10537/GeneralizedSolution.lean): Weak equation $q_t + (2E)_x = 0$,
  `\eqref{e3.30}`, Section 3 main theorems (`weak_mqE_system`, `weak_system_m_and_euler`),
  Theorem `` (`thm_boundary_solution`), and joint active witness
  `exists_admissible_thm_boundary_witness`.

### Explicit Examples (Section 6)
- [`Examples.lean`](Papers/arxiv_2104_10537/Examples.lean): Shared piecewise-quadratic calculus/minimization helpers and
  Example 1 (Figure `\ref{fig:raref}`: initial shock absorbing a boundary rarefaction fan before
  colliding with $x = 0$ at $t = 16/3$).
- [`ExampleStickyBoundary.lean`](Papers/arxiv_2104_10537/ExampleStickyBoundary.lean): Example 2 (Figure `\ref{bildInBd}`:
  sticky boundary Dirac mass detaching at $t = 4 + 2\sqrt{3}$ with nonzero departure speed
  $(\sqrt{3} - 1)/2$).
- [`ExampleTwoDeltas.lean`](Papers/arxiv_2104_10537/ExampleTwoDeltas.lean): Example 3 (Figure `\ref{fig:twoDel}`: merging
  of an initial shock and a boundary shock at $(9/8, 7/4)$ converging asymptotically to $x = 3/4$).

## Formalization Notes

This file documents statement discrepancies and figure/example clarifications identified while
formalizing Lukas Neumann, Michael Oberguggenberger, Manas R. Sahoo, and Abhrojyoti Sen,
*Initial-boundary value problem for 1D pressureless gas dynamics*
(`IBV_PGD_ArXiv18_04_21.tex`,
`arXiv:2104.10537v1`, J. Differential Equations 2022,
DOI [`10.1016/j.jde.2022.01.058`](https://doi.org/10.1016/j.jde.2022.01.058)).
Every discrepancy below admits an explicit witness on genuine data satisfying all standing
hypotheses and has a sharp repaired or qualified formulation proved under standard Lean axioms in
`namespace Papers.arxiv_2104_10537`.

---

### 1. Strict Minimizer Uniqueness at the Apex in Lemma `` (lines 199--202)

- **Source statement**: Lemma `` states that if $y(x, t)$ minimizes
  $F(\cdot, x, t)$ over $[0, \infty)$ and $(x', t')$ lies on the line segment joining
  $(y(x, t), 0)$ and $(x, t)$, then $F(y, x', t') > F(y(x, t), x', t')$ for all
  $y \ne y(x, t)$.
- **Discrepancy**: Unlike the boundary analogue Lemma `` (lines 207--210), which
  explicitly stipulates $(\bar x, \bar t) \ne (x, t)$, Lemma `` omits the exclusion
  $(x', t') \ne (x, t)$. Whenever $(x, t)$ is a shock where $F(\cdot, x, t)$ admits multiple
  minimizers $y_*(x, t) < y^*(x, t)$, taking $(x', t') = (x, t)$ fails strict uniqueness.
- **Counterexample (`InitialPotential.lean`)**: `Papers.arxiv_2104_10537.erratum_l1_apex_counterexample`
  exhibits admissible data $\rho_0 \equiv 1$ and $u_0(\eta) = 2\cdot\mathbf{1}_{\eta < 2} - 2\cdot\mathbf{1}_{\eta \ge 2}$
  at $(x, t) = (2, 1/2)$, where $1$ and $3$ both minimize $F(\cdot, 2, 1/2)$ with value $-1/2$.
- **Repaired formulation (`InitialPotential.lean`)**: `Papers.arxiv_2104_10537.initPotentialFun_lt_along_segment`,
  `initArgmin_eq_singleton_along_segment`, `yMin_eq_along_segment`, and `yMax_eq_along_segment`
  prove strict uniqueness and minimizer constancy along the half-open segment $t' \in [0, t)$
  (equivalently $(x', t') \ne (x, t)$ when $t > 0$).

---

### 2. Cross-Time Nesting of Characteristic Triangles in Theorem `` (lines 499--504)

- **Source statement**: Theorem `` states unconditionally that for any two points
  $(x_1, t_1)$ and $(x_2, t_2)$ in $[0, \infty) \times (0, \infty)$ whose characteristic
  triangles $\Delta(x_1, t_1)$ and $\Delta(x_2, t_2)$ intersect, either
  $\Delta(x_1, t_1) \subseteq \Delta(x_2, t_2)$ or $\Delta(x_2, t_2) \subseteq \Delta(x_1, t_1)$.
- **Discrepancy**: When negative initial velocity ($u_0 < 0$) creates an early sticky-boundary
  phase $F(0, \tau) < G(0, \tau)$ that is subsequently overtaken by stronger boundary influx
  $G(0, t) < F(0, t)$, a later boundary triangle can pass through the apex of an earlier initial
  triangle whose base on $\{t = 0\}$ is not contained in the later triangle's boundary/initial base.
- **Counterexample (`CharacteristicNesting.lean`)**: `Papers.arxiv_2104_10537.erratum_l4_crossing_counterexample`
  constructs admissible piecewise-constant rational data $\rho_0 \equiv 1$,
  $u_0(y) = -40 \cdot \mathbf{1}_{y \le 2}$, $\rho_b \equiv 1$, and
  $u_b(\eta) = 10 \cdot \mathbf{1}_{\eta \le 1} + \frac{1}{10}\mathbf{1}_{\eta > 1}$, showing
  that $\Delta(1/100, 11/10)$ and $\Delta(1/5, 3)$ intersect at $(1/100, 11/10) \in (0, \infty)^2$
  while $(2, 0) \in \Delta(1/100, 11/10) \setminus \Delta(1/5, 3)$ and
  $(1/5, 3) \in \Delta(1/5, 3) \setminus \Delta(1/100, 11/10)$.
- **Repaired formulations (`CharacteristicTriangles.lean`, `CharacteristicNesting.lean`)**:
  - Equal-time interior disjointness holds unconditionally
    (`disjoint_charTriangle_interior_of_pos`, `disjoint_charTriangle_zero_interior`).
  - Within-regime nesting holds unconditionally in both the strict initial regime $F < G$
    (`charTriangle_subset_or_subset_of_init_lt`) and the boundary regime $G < F$
    (`charTriangle_subset_or_subset_of_bdry_lt`).
  - Cross-regime nesting holds globally whenever $G(0, \tau) \le F(0, \tau)$ for all
    $\tau \in (0, \max(t_1, t_2)]$ (`charTriangle_subset_or_subset_of_inter_interior`,
    `charTriangle_subset_or_subset_of_inter_boundary_nontrivial`), including all nonnegative
    initial velocities $u_0 \ge 0$ (`bdryPotential_zero_lt_initPotential_zero_of_u₀_nonneg`).

---

### 3. Forward Characteristic Curves in Lemma `` (lines 580--618)

- **Source statement**: Lemma `` asserts unconditionally that for every point
  $(x_1, t_1) \in [0, \infty) \times (0, \infty)$ there exists a unique forward Lipschitz curve
  $x = X(t)$ ($t \ge t_1$, $X(t_1) = x_1$) along which $t \mapsto \Delta(X(t), t)$ is increasing,
  together with right-derivative formulas across the five potential regimes (i)--(v).
- **Discrepancies**:
  1. **Non-uniqueness at $x_1 = 0$ in a boundary rarefaction**: When $x_1 = 0$ and
     $G(0, t_1) < F(0, t_1)$, a boundary rarefaction fan leaves multiple monotone-triangle rays
     starting from $(0, t_1)$.
  2. **Non-existence across negative-velocity regime reversals**: Under negative-velocity crossing
     data, an interior triangle can intersect a later triangle without either being contained in the
     other (Section 2 above), preventing any curve from $(x_1, t_1)$ from having monotone
     triangles up to later times.
- **Counterexamples (`ForwardCharacteristics.lean`)**:
  - `Papers.arxiv_2104_10537.erratum_curves_bdry_rarefaction_nonunique`: with $\rho_0 \equiv 1$,
    $u_0 \equiv 3$, $\rho_b \equiv 1$, and $u_b(\eta) = 2\cdot\mathbf{1}_{\eta \le 1} + \mathbf{1}_{\eta > 1}$,
    every ray $X_\alpha(t) = \alpha (t - 1)$ with $\alpha \in [1, 2]$ satisfies
    `IsForwardCharCurve` from $(0, 1)$.
  - `Papers.arxiv_2104_10537.erratum_curves_crossing_nonexistence`: for the crossing data of
    `erratum_l4_crossing_counterexample`, no curve `X` satisfies `IsForwardCharCurveOn` from
    $(1/100, 11/10)$ up to $t = 3$.
- **Repaired formulations (`ForwardCharacteristicDefs.lean`, `ForwardCharacteristicSlopes.lean`, `ForwardCharacteristics.lean`)**:
  - Unconditional global Lipschitz continuity of any nonnegative monotone-triangle curve
    (`lipschitzOnWith_of_monotoneOn_charTriangle`), all five right-derivative formulas
    (`tendsto_slope_of_init_lt`, `tendsto_slope_of_bdry_lt`, `tendsto_slope_of_eq_of_ne`,
    `tendsto_slope_of_eq_of_zero`, `tendsto_slope_zero_of_init_lt`,
    `hasDerivWithinAt_velocity_of_monotoneOn_charTriangle`), and the a.e. ODE + measurability
    (`IsForwardCharCurve.ae_hasDerivAt`, `IsForwardCharCurve.measurable_velocity_comp`).
  - Existence and uniqueness of `forwardCharCurve` for all $x_1, t_1 > 0$ under
    $\forall \tau > 0,\, G(0, \tau) < F(0, \tau)$ (`isForwardCharCurve_forwardCharCurve`,
    `eq_forwardCharCurve_of_isForwardCharCurve`), and unconditionally when $u_0 \ge 0$
    (`isForwardCharCurve_forwardCharCurve_of_u₀_nonneg`).

---

### 4. Generalized Characteristics Construction in Lemma `` (lines 780--902)

- **Source statement and proof**: Lemma `` constructs Filippov-type
  generalized characteristic curves $X(\eta, t)$ and $Y(\xi, t)$ outside a countable exceptional set
  $S$, claiming:
  1. $B^\pm(\xi, t) = \{x \ge 0 \mid F(x, t) \ge G(x, t) \text{ and } \tau_*(x, t) \lessgtr \xi\}$
     (with $b^\pm(\xi, t) = \sup B^\pm(\xi, t)$ or $0$ when empty, lines 801--822) coincide away
     from $S_b(t)$;
  2. $S_b(t)$ increases as $t$ decreases, yielding $S = \bigcup_{n \in \mathbb{N}} S(1/n)$
     (lines 851--856);
  3. Along $X(\eta, t)$ for $(\eta, 0) \notin S$, the triangles $t \mapsto \Delta(X(\eta, t), t)$
     form a globally increasing family on $[0, \infty)$ (lines 866--884).
- **Discrepancies**:
  1. Restricting both $B^-(\xi, t)$ and $B^+(\xi, t)$ to $\{x \ge 0 \mid F(x, t) \ge G(x, t)\}$
     leaves $B^-(\xi, t)$ unable to cross past the equal-potential junction when $F < G$ holds on
     the right (or $B^+(\xi, t)$ defined via $\sup$ instead of $\inf$ while $x \mapsto \tau_*(x, t)$
     is decreasing), causing $b^-(\xi, t) \ne b^+(\xi, t)$ on entire intervals of $\xi$.
  2. For negative-velocity crossing data, $S_b(t)$ need not be antitonic in $t$: boundary
     rarefactions can re-appear at later times after an early sticky-boundary phase.
  3. For negative-velocity crossing data, $t \mapsto \Delta(X(\eta, t), t)$ can fail global
     monotonicity on $[0, \infty)$ even for $(\eta, 0) \notin S$.
- **Counterexamples (`GeneralizedCharacteristicUniqueness.lean`)**:
  - `Papers.arxiv_2104_10537.erratum_contcurves_orig_B_counterexample`: for unit constant data
    $\rho_0 \equiv 1, u_0 \equiv 0, \rho_b \equiv 1, u_b \equiv 1$ at $t = 1$, every
    $\xi \in (1/2, 1)$ satisfies `origBMinus ... ξ 1 = 1 / 2` while
    `origBPlus ... ξ 1 = 1 - ξ`, so `origBMinus ≠ origBPlus` on the whole interval $(1/2, 1)$.
  - `Papers.arxiv_2104_10537.erratum_contcurves_Sb_nonmonotone_counterexample`: for the crossing
    data of `erratum_l4_crossing_counterexample`, `(0, 1) ∈ bdryExceptionalSetAt ... 3` while
    `(0, 1) ∉ bdryExceptionalSetAt ... (11 / 10)` ($11/10 < 3$).
  - `Papers.arxiv_2104_10537.erratum_contcurves_nesting_counterexample`: for the same crossing
    data, `(1, 0) ∉ exceptionalSet`, `initCharCurve ... 1 (11 / 10) = 0`, `initCharCurve ... 1 3 = 1`,
    and $(0, 11/10) \in \Delta(0, 11/10) \setminus \Delta(1, 3)$, so
    $t \mapsto \Delta(X(1, t), t)$ is not `MonotoneOn` $[0, \infty)$.
- **Repaired formulations (`GeneralizedCharacteristicDefs.lean`, `GeneralizedCharacteristicRegularity.lean`, `GeneralizedCharacteristics.lean`, `GeneralizedCharacteristicUniqueness.lean`)**:
  - Defining extended bracket sets `initLowerSet` ($A^-_{\mathrm{ext}}$), `initUpperSet` ($A^+$),
    `bdryLowerSet` ($B^-_{\mathrm{ext}}(\xi, t) = \{x > 0 \mid F(x, t) \le G(x, t) \lor \tau_*(x, t) > \xi\}$),
    and `bdryUpperSet` ($B^+(\xi, t) = \{x \ge 0 \mid G(x, t) < F(x, t) \land \tau_*(x, t) < \xi\}$)
    makes `initCharLeft`/`initCharRight` and `bdryCharLeft`/`bdryCharRight` bracket $x \ge 0$
    cleanly, and rational time indexing proves unconditional `countable_exceptionalSet`.
  - Unconditional global Lipschitz regularity (`lipschitzWith_initCharCurve_time`,
    `lipschitzWith_bdryCharCurve_time`) and unconditional a.e. characteristic ODEs
    (`initCharCurve_ae_hasDerivAt`, `bdryCharCurve_ae_hasDerivAt`) are proved via local
    monotonicity and local-minimum arguments without relying on global triangle nesting.
  - Global triangle monotonicity along $X(\eta, t)$ and $Y(\xi, t)$ holds under
    $\forall \tau > 0,\, G(0, \tau) < F(0, \tau)$ (`monotoneOn_charTriangle_initCharCurve_of_bdry_lt`,
    `monotoneOn_charTriangle_bdryCharCurve_of_bdry_lt`) and for $u_0 \ge 0$
    (`monotoneOn_charTriangle_initCharCurve_of_u₀_nonneg`,
    `monotoneOn_charTriangle_bdryCharCurve_of_u₀_nonneg`), and any monotone-triangle curve
    coincides uniquely with `initCharCurve` / `bdryCharCurve`
    (`eq_initCharCurve_of_monotoneOn_charTriangle`, `eq_bdryCharCurve_of_monotoneOn_charTriangle`).

---

### 5. Section 5 Entropy Theorem at Isolated Equal-Potential Points (lines 1426--1476)

- **Source statement**: The Section 5 Entropy Theorem (lines 1426--1435) asserts that at every
  discontinuity $(x, t) \in (0, \infty)^2$ of $u(\cdot, t)$,
  $u(x^-, t) > u(x, t) > u(x^+, t)$. In the proof for isolated points with $F(x, t) = G(x, t)$
  (lines 1455--1473), the inequality
  $$F(y^*(x, t), x, t) - G(\tau^*(x, t), x, t) < F(y^*(x, t), 0, \tau^*(x, t)) - G(\tau^*(x, t), 0, \tau^*(x, t))$$
  is asserted unconditionally to deduce $u(x, t) < x / (t - \tau^*(x, t)) = u(x^-, t)$.
- **Discrepancy**: While $0 \le F(y^*, x, t) - G(\tau^*, x, t) = 0$ holds at $(x, t)$, the sign of
  $F(y^*(x, t), 0, \tau^*(x, t)) - G(\tau^*(x, t), 0, \tau^*(x, t))$ depends on the data when
  $u_0 < 0$ is allowed. Consequently $u(x^-, t) < u(x, t)$ can occur at an isolated equal-potential
  discontinuity even though $u(x^+, t) < u(x, t)$ and $u(x^+, t) < u(x^-, t)$ always hold.
- **Counterexample (`EntropyCondition.lean`)**: `Papers.arxiv_2104_10537.erratum_entropy_isolated_eq_counterexample`
  exhibits admissible data $\rho_0 \equiv 1$, $u_0(\eta) = -8\cdot\mathbf{1}_{\eta \le 2}$,
  $\rho_b \equiv 6$, and $u_b(\eta) = 2\cdot\mathbf{1}_{\eta \le 1} + \frac{1}{4}\mathbf{1}_{\eta > 1}$
  at $(x_0, t_0) = (1, 3)$, where $F(1, 3) = G(1, 3) = -48$, $I(3) = \{1\}$ (isolated), $u(\cdot, 3)$
  is discontinuous at $1$, $u(1^+, 3) = -1/3 < 4/7 = u(1, 3)$, yet
  $u(1^-, 3) = 1/2 < 4/7 = u(1, 3)$.
- **Repaired formulations (`EntropyCondition.lean`)**:
  - `velocityRightLim_lt_velocityLeftLim_of_not_continuousAt` ($u(x^+, t) < u(x^-, t)$) and
    `velocityRightLim_lt_velocity_of_not_continuousAt` ($u(x^+, t) < u(x, t)$) hold unconditionally at
    every interior discontinuity, as does `ae_boundary_entropy_condition` at $x = 0$.
  - `velocity_lt_velocityLeftLim_of_eq_iff` gives the exact equivalence
    $u(x, t) < u(x^-, t) \iff G(\tau^*(x, t), 0, \tau^*(x, t)) < F(y^*(x, t), 0, \tau^*(x, t))$
    whenever $F(x, t) = G(x, t)$, and `velocity_lt_velocityLeftLim_of_ne`,
    `interior_entropy_condition_of_bdryPotentialFun_lt`,
    `interior_entropy_condition_of_bdryPotential_zero_lt`,
    `interior_entropy_condition_of_u0_nonneg`, and `oleinik_entropy_up_to_boundary` recover the
    full two-sided entropy inequality whenever $F \ne G$, on boundary-dominated/nonnegative-velocity
    data, or under the sharp potential criterion.

---

### 6. Section 6 Figures and Explicit Examples (`fig:bildInBd` and `fig:twoDel`)

- **Example 2 (`fig:bildInBd`, lines 1562--1616; `ExampleStickyBoundary.lean`)**:
  1. As noted explicitly by the authors at line 1562, choosing $\rho_0(x) = 0$ for $x > 2$ lies
     outside the standing hypothesis $\rho_0 > 0$. Setting $\rho_0 \equiv 1$ and $u_0(y) = 2$ for
     $y > 2$ gives an exact admissible realization (`ex2Rho0`, `ex2U0`, `ex2_admissible`) whose
     potentials and solution formulas on $0 \le x \le 2$ coincide identically with
     Figure `\ref{bildInBd}`.
  2. At line 1604, the TikZ diagram writes the heuristic ratio $u = q / m = -2$ inside the
     constant-mass vacuum corner ($m = 2$, $q = -4$, $\rho = 0$), whereas Definition `\ref{d2}`
     assigns $u(x, t) = (x - 2) / t$ (`ex2_interior_const_mass`).
- **Example 3 (`fig:twoDel`, lines 1617--1731; `ExampleTwoDeltas.lean`)**:
  1. Line 1631 (upper-left TikZ plot of $F$) prints $-\tfrac{(2t + 6)^2 - 12t}{2}$ instead of
     $-\tfrac{(2t + x)^2 - 12t}{2}$ (which is printed correctly at line 1687; proved in
     `ex3_initPotential`).
  2. Lines 1627 and 1632 draw the boundary of $\{F = 0\}$ as a straight segment from $(2, 0)$ to
     $(0, 4)$ labeled $t = -2x + 4$. In fact, for $t > 4/3$ ($x < t$) the zero-crossing of $F$
     bends along $x + 2t = 2\sqrt{3t}$ to $(0, 3)$, while $t = -2x + 4$ on $4/3 < t < 7/4$ carries
     $\rho = 3t\,\delta$ as an $F = G$ shock (`ex3_initPotential`, `ex3_init_shock_curve`).
  3. Lines 1682, 1684, and 1713 print the merged shock curve (for $t \ge 7/4$) as
     $t = \tfrac{3x + 2}{8x - 6}$ and $x = \tfrac{3}{4} + \tfrac{17}{32t - 12}$ (evaluating at
     $t = 7/4$ to $25/22 \ne 9/8$); solving $F(x, t) = G(x, t)$ gives
     $t = \tfrac{2x + 3}{8x - 6}$ and $x = \tfrac{3}{4} + \tfrac{18}{32t - 8}$, which meets the
     triple junction $(9/8, 7/4)$ continuously and converges to $3/4$ (`ex3_merger_point_and_curve`,
     `ex3_merged_shock_tendsto_three_quarters`).

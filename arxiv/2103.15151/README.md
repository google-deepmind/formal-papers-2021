# A Kinetic Theory Approach to Model Crowd Dynamics with Disease Contagion

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, analytical properties, mean-field kinetic
derivation, and numerical discretizations in Daewa Kim and Annalisa Quaini, *A kinetic theory
approach to model crowd dynamics with disease contagion* (`arXiv:2103.15151v2`).

## Formalization Notes

This file records statement discrepancies identified while formalizing Daewa Kim and Annalisa
Quaini, *A kinetic theory approach to model crowd dynamics with disease contagion*,
`arXiv:2103.15151v2` (<https://arxiv.org/abs/2103.15151>, `crowd_dynamics_v2.tex`).

### 1. Summation-Index Slip in Equation (15)

- **Compiled source location (`arXiv:2103.15151v2`)**: Section 3, last
  line of equation (15) (`crowd_dynamics_v2.tex` line 986):
  $$\frac{d}{dt}\langle h^N, \psi \rangle_{x,q}
    = \langle h^N, \psi_x v \cos\theta_n \rangle_{x,q}
      + \frac{\gamma}{N}\sum_{n=1}^{N} \psi_q
        \max\left\{\left(\frac{\sum_{m=1}^{N}\kappa_{n,m} q_n}{\sum_{m=1}^{N}\kappa_{n,m}}
          - q_n\right), 0\right\}.$$
- **Note**: When substituting the surrounding sickness level
  $q_n^\ast = \frac{\sum_{m=1}^{N}\kappa_{n,m} q_m}{\sum_{m=1}^{N}\kappa_{n,m}}$ from equation (13)
  (`crowd_dynamics_v2.tex` line 945) into the third line of equation (15),
  the numerator in the fourth line is written with $q_n$ rather than $q_m$. Because $q_n$ is
  independent of the summation index $m$ and $\sum_{m=1}^{N}\kappa_{n,m} > 0$ for every interaction
  radius $R > 0$, the literal ratio simplifies to $q_n$, so
  $\max\{\frac{\sum_{m=1}^{N}\kappa_{n,m} q_n}{\sum_{m=1}^{N}\kappa_{n,m}} - q_n, 0\} = 0$
  identically for all states and test functions. The intended summand $\kappa_{n,m} q_m$ is used
  immediately afterward in `crowd_dynamics_v2.tex` line 1003
  ($\frac{1}{N}\sum_{m=1}^{N}\kappa(|x_n - x_m|) q_m = \kappa \ast m(x_n)$) and in equation (16)
  (line 1009).
- **Lean counterexample on intended-domain carriers**:
  - `Papers.arxiv_2103_15151.literal_line986_contagion_sum_eq_zero` (`ContagionKinetic.lean`)
    proves that for every $R > 0$, the literal contagion sum with $q_n$ in the numerator equals $0$.
  - `Papers.arxiv_2103_15151.exists_counterexample_eq_testfunction_line986`
    (`ContagionKinetic.lean`) evaluates a stationary two-agent corridor solution ($N = 2$, $R = 1$,
    $\gamma = 50$, $v = 0$, $\theta = 0$, positions $x_0 = 3, x_1 = 5 \in [0, 10]$, healthy initial
    exposure $q_0(0) = 0 \in [0, 1)$, spreader exposure $q_1(0) = 1$, confined to
    $[0, 10] \times [0, 1]$ on $[0, 10]$) against a smooth compactly supported test function
    $\psi \in C_c^\infty(\mathbb{R}^2)$ and proves that
    $\frac{d}{dt}\langle h^2(t), \psi\rangle_{x,q}\big|_{t=0^+} = d > 0$, whereas the literal
    right-hand side of line 986 evaluates to $0$.
- **Formalized statement**: Replacing $q_n$ by $q_m$ in the numerator (i.e., keeping
  $q_n^\ast = \frac{\sum_{m=1}^{N}\kappa_{n,m} q_m}{\sum_{m=1}^{N}\kappa_{n,m}}$) yields the exact
  weak evolution identity proved in
  `Papers.arxiv_2103_15151.hasDerivWithinAt_integral_empiricalProbMeasure` and its convolution
  form `Papers.arxiv_2103_15151.hasDerivWithinAt_integral_empiricalProbMeasure_conv`
  (`ContagionKinetic.lean`).

### 2. Dimensionless CFL Ratio for Hobby Airport Parameters (Section 2.4)

- **Compiled source location (`arXiv:2103.15151v2`)**: Section 2.3 (`crowd_dynamics_v2.tex`
  line 701) states the dimensionless Courant–Friedrichs–Lewy condition
  $$\max\left\{\frac{\tau}{\Delta x},\; \frac{\tau}{\Delta y}\right\} \le 1,$$
  while Section 2.4 (`crowd_dynamics_v2.tex` lines 732–739)
  specifies reference scales $D = 137.5\,\mathrm{m}$, $V_M = 2\,\mathrm{m/s}$
  ($T = D / V_M = 68.75\,\mathrm{s}$), mesh widths $\Delta x = \Delta y = 1.9\,\mathrm{m}$,
  time step $\Delta t = 5.7\,\mathrm{s}$, and $M = 3$ substeps.
- **Note**: Converting the dimensional substep $\tau_{\mathrm{dim}} = \Delta t / M = 1.9\,\mathrm{s}$
  and mesh width $\Delta x_{\mathrm{dim}} = 1.9\,\mathrm{m}$ to dimensionless variables
  $\hat{\tau} = \tau_{\mathrm{dim}} / T = 1.9 / 68.75$ and
  $\widehat{\Delta x} = \Delta x_{\mathrm{dim}} / D = 1.9 / 137.5$ yields
  $\hat{\tau} / \widehat{\Delta x} = V_M \tau_{\mathrm{dim}} / \Delta x_{\mathrm{dim}} = 2 > 1$,
  violating the stated dimensionless CFL bound.
- **Lean counterexample on intended-domain carriers**:
  - `Papers.arxiv_2103_15151.not_satisfiesCrowdCFL_hobbyAirport_literal`
    (`CrowdDiscretization.lean`) proves that under the literal Section 2.4 scales,
    $\hat{\tau} / \widehat{\Delta x} = 2$ and
    `¬ SatisfiesCrowdCFL ((57 / 10 / 3) / refTime (275 / 2) 2) ((19 / 10) / (275 / 2)) ((19 / 10) / (275 / 2))`.
- **Formalized statement**: Satisfying the dimensionless CFL condition under $V_M = 2\,\mathrm{m/s}$
  requires $\tau_{\mathrm{dim}} \le \Delta x_{\mathrm{dim}} / V_M = 0.95\,\mathrm{s}$ (e.g., $M = 6$
  substeps for $\Delta t = 5.7\,\mathrm{s}$), realized and verified in
  `Papers.arxiv_2103_15151.hobbyAirport_eightDir_witness` and
  `Papers.arxiv_2103_15151.hobbyAirport_nonuniform_lf_witness` (`CrowdDiscretization.lean`).

### 3. Staggered $q$-Subinterval Index Range (Section 3.1)

- **Compiled source location (`arXiv:2103.15151v2`)**: Section 3.1 (`crowd_dynamics_v2.tex`
  lines 1047–1050) writes that $[0, 1]$ is partitioned into subintervals
  $[q_{l - 1/2}, q_{l + 1/2}]$ for $l \in \{1, 2, \dots, N_q\}$, where $q_l = l\,\Delta q$ and
  $q_{l + 1/2} = (l + \frac{1}{2})\Delta q$.
- **Note**: With $N_q \ge 1$ and $N_q\,\Delta q = 1$, the union over $l \in \{1, \dots, N_q\}$
  equals $[\frac{1}{2}\Delta q,\, 1 + \frac{1}{2}\Delta q]$ rather than $[0, 1]$: it omits the
  initial half-cell $[0, \frac{1}{2}\Delta q)$ around $q_0 = 0$ and overshoots $1$ to
  $1 + \frac{1}{2}\Delta q$.
- **Lean counterexample on intended-domain carriers**:
  - `Papers.arxiv_2103_15151.not_mem_biUnion_contagionHalfQ_one_to_Nq`
    (`ContagionDiscretization.lean`) proves that for every $N_q \ge 1$ and $\Delta q$ with
    $N_q\,\Delta q = 1$, $0$ does not belong to
    $\bigcup_{l=1}^{N_q} [q_{l - 1/2}, q_{l + 1/2}]$, $1 + \Delta q / 2$ does belong to it, and the
    union is strictly distinct from $[0, 1]$.
- **Formalized statement**: Indexing $l \in \{0, 1, \dots, N_q\}$ and clipping boundary half-cells
  to $[0, 1]$ yields an exact covering of $[0, D] \times [0, 1]$, proved in
  `Papers.arxiv_2103_15151.biUnion_dualCells_contagionHalf_eq_Icc_prod`
  (`ContagionDiscretization.lean`).

## Source & Attribution

- **Title**: *A kinetic theory approach to model crowd dynamics with disease contagion*
- **Authors / Creators**: Daewa Kim (Department of Mathematics, West Virginia University) and
  Annalisa Quaini (Department of Mathematics, University of Houston)
- **Source e-print**: `arXiv:2103.15151v2` (April 2, 2021) — <https://arxiv.org/abs/2103.15151>
- **Copyright**: Copyright © 2021 Daewa Kim and Annalisa Quaini, retained under the Creative Commons
  Attribution 4.0 International license
- **Source License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  canonical summary: <https://creativecommons.org/licenses/by/4.0/>;
  full legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Disclaimer of Warranties**: The source work and this adaptation are provided without warranties
  of any kind, as set forth in Section 5 of `CC BY 4.0` (Disclaimer of Warranties and Limitation of
  Liability).
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2103_15151.lean` and
  `Papers/arxiv_2103_15151/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formal mathematical adaptation derived from the `arXiv:2103.15151v2` LaTeX preprint.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by the original authors or
  their institutions.

## Mathematical Scope

All formalized declarations compile with zero `sorry`s, zero custom axioms, zero external
megatheorems, and zero unproven conjecture hypotheses, building on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers (including `Polygon.polarAngle`,
`NumericalAnalysis.FiniteVolume.LaxFriedrichs`, `ProbabilityTheory.cauchyPDFReal`,
`MeasureTheory.ProbabilityMeasure`, `LevyProkhorov`, and `BoundedContinuousFunction.arzela_ascoli`).

- **Analytical and numerical-method coverage**: Every mathematical definition, game-theoretic
  transition table, ODE/PDE balance law, empirical-to-kinetic derivation step (including Prokhorov
  tightness, Arzelà–Ascoli pointwise-in-time weak$^\ast$ subsequence extraction, and passage to the
  nonlinear kinetic limit), operator-splitting and finite-volume/upwind discretization, CFL
  condition, discrete conservation/positivity invariant, and benchmark initial-condition formula in
  Sections 2 and 3 of `arXiv:2103.15151v2` is formalized on canonical measure-theoretic, Euclidean,
  and calculus carriers, with explicit non-degenerate non-vacuity witnesses for the continuous PDE,
  Lie splitting substeps, and discrete schemes.
- **Empirical simulation plots**: The multi-step floating-point simulation snapshots and
  egress-time curves reported in Section 2.4 (William P. Hobby Airport configurations $a, b, c$,
  Figs. 2–7) and Section 3.2 (narrow-corridor contour evolutions, Figs. 9–12) are modeled through
  their exact reference scales, obstacle effective-area containments, CFL budgets, and closed-form
  initial exposure profiles (`IC1`, `IC2`, `IC1-bis`, `IC2-bis`) rather than numerical
  time-marching execution.
- **Formalization notes**: Three minor discrepancies in `arXiv:2103.15151v2` (equation (15)
  summation index, Section 2.4 dimensionless Hobby Airport CFL ratio,
  and Section 3.1 staggered $q$-subinterval indexing) are documented with compiling counterexamples
  and adjusted formulations in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section (`arXiv:2103.15151v2`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2 (Eqs. (1)–(4)) | `Papers/arxiv_2103_15151/WalkingSpeed.lean` | Polar velocity vectors on $\mathbb{R}^2$, discrete angle grid $I_\theta$ & cyclic adjacency `adjPrev`/`adjNext`, Dirac-sum angular measure `reducedVelocityMeasure` & `localDensity`, dimensionless scaling equivalences, Hermite polynomial uniqueness `eq_slowdownPolynomial_of_hermite`, global $C^1(\mathbb{R})$ regularity `contDiff_walkingSpeed`, antitonicity `antitoneOn_walkingSpeed`, and $[0, 1]$ speed bounds |
| Sections 2.1–2.2 (Eqs. (5)–(8)) | `Papers/arxiv_2103_15151/CrowdKineticModel.lean` | Exit distance `exitDist` & `IsExitMinimizer`, ray–wall collision `wallCollisionDist`, $4\times$ obstacle effective-area theorem `volume_rect2D_double_eq_four_mul`, circular metric `angularDist` & triangle inequality, row-stochastic wall/pedestrian game tables `wallTransitionProb` & `pedTransitionProb`, `Polygon.polarAngle` reuse & guarded preferred angles, closed-loop macroscopic continuity `localDensity_hasDerivWithinAt_neg_div_flux_closed_geom`, and non-vacuity witness `exists_nontrivial_crowdKineticSolution` |
| Sections 2.3–2.4 (Eqs. (9)–(12)) | `Papers/arxiv_2103_15151/CrowdDiscretization.lean` | Lie splitting `IsLieStep1/2/3Solution` with traveling-wave & equilibrium witnesses, 2D cell averages `crowdCellAvg2D` & conservative Lax–Friedrichs / forward-Euler updates `discreteCrowdStep1/2/3` via `NumericalAnalysis.FiniteVolume`, discrete mass conservation & CFL positivity, Section 2.4 CFL counterexample `not_satisfiesCrowdCFL_hobbyAirport_literal`, and Hobby Airport uniform/non-uniform witnesses |
| Section 3, microscopic model (Eqs. (13)–(14)) | `Papers/arxiv_2103_15151/ContagionAgent.lean` | Cauchy contagion kernel `contagionKernel` ($C^\infty$, strict decrease, global Lipschitz bound, unit integral over $\mathbb{R}$), surrounding sickness `surroundingSickness`, global ODE existence `exists_microContagionSolution` & uniqueness `eqOn_of_isMicroContagionSolution`, monotonicity, invariance of $[0, 1]$, spreader constancy $q_n(t) = 1$, healthy exponential barrier $q_n(t) \in [0, 1)$, $\gamma$-comparison `exposure_le_of_gamma_le`, and closed-form two-agent witness |
| Section 3, kinetic derivation (Eqs. (15)–(19)) | `Papers/arxiv_2103_15151/ContagionKinetic.lean` | Empirical measure `empiricalProbMeasure` in $\mathcal{P}(\mathbb{R}^2)$, Prokhorov tightness & compactness `isCompact_closure_range_empiricalProbMeasure`, Lévy–Prokhorov time equicontinuity & Arzelà–Ascoli subsequence extraction `exists_subseq_tendsto_empiricalProbMeasure_time`, marginal convolutions `surroundingSickness_eq_div_kernelConvMeasure`, weak identities & rigorous mean-field limit `exists_subseq_weakContagionKineticSolution`, 2D integration by parts `IsClassicalContagionKineticSolution.integral_deriv_mul_eq`, and continuum-to-corridor bridges |
| Sections 3.1–3.2 (Eqs. (20)–(22)) | `Papers/arxiv_2103_15151/ContagionDiscretization.lean` | Primal/staggered $(x, q)$ cell coverings of $[0, D] \times [0, 1]$ & Section 3.1 index-range counterexample `not_mem_biUnion_contagionHalfQ_one_to_Nq`, `SatisfiesContagionCFL` & `contagionCFLStep`, semi-discrete upwind & forward-Euler schemes `contagionSemiDiscreteRHS` / `contagionEulerStep`, discrete 2D conservation & corridor outflow bounds, CFL positivity, $O(\Delta x + \Delta q)$ $C^2$ consistency `abs_contagionSemiDiscreteRHS_sub_pde_le`, and narrow-corridor `IC1`/`IC2`/`IC1-bis`/`IC2-bis` $\arctan$ formulas with $0 < q^\ast_{\mathrm{IC2}}(x) < q^\ast_{\mathrm{IC1}}(x) < 1$ |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2103_15151'
```

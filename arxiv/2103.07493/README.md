# Control Theory Approach to Continuous-Time Finite State Mean Field Games

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yurii Averboukh, *"Control theory approach to
continuous-time finite state mean field games"*, `arXiv:2103.07493v2` (compiled source:
`averboukh_finite_mfg_b.tex`).

## Source & Attribution

- **Title**: *Control theory approach to continuous-time finite state mean field games*
- **Author(s)**: Yurii Averboukh
- **Copyright**: Copyright © 2021 Yurii Averboukh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07493 (`arXiv:2103.07493v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, and corollary in the compiled source
(`averboukh_finite_mfg_b.tex`) is formalized inside `namespace Papers.arxiv_2103_07493` and proved
strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axiomatized theorems.

All mathematical objects use shared canonical carriers from `Mathlib`, `TauCeti`, and
`PaperLib`, including:
- `Convex.probSimplex`, `Convex.probSimplexInt`, `Convex.simplexBarycenter`, and
  `Convex.simplexTangent` (`PaperLib.Analysis.Convex.SemiconvexSmooth`) for distributions in
  $\Sigma^d$ and their tangent directions;
- `Matrix.IsMarkovGenerator` (`PaperLib.Probability.MarkovProcess.MatrixUniformization`) and
  `Matrix.IsLocallyIntegrableGenerator` / `Matrix.markovEvolution`
  (`PaperLib.Probability.MarkovProcess.RateEvolution`) for continuous-time Markov transition rate
  matrices and forward Kolmogorov evolutions;
- `ODE.IsCaratheodoryLipschitzOn` (`PaperLib.Analysis.ODE.Caratheodory`) and
  `ODE.IsAbsolutelyContinuousOn` (`PaperLib.Analysis.ODE.DifferentialInclusion`) for
  Carathéodory ODEs and differential inclusions;
- `HasClosedGraphOn` and `exists_isKakutaniFixedPtOn_of_continuousOn_injOn`
  (`PaperLib.Topology.FixedPoint.FanGlicksberg` and `.ProbabilityMeasure`) for the
  Fan–Glicksberg fixed-point proof of Theorem ``;
- `MeasureTheory.exists_measurable_ae_filippov` and `MeasureTheory.measurableSelection`
  (`PaperLib.MeasureTheory.Constructions.{FilippovSelection,MeasurableSelection}`) for
  measurable selectors in dynamic programming and the relaxed master equation; and
- Poisson point-process and Slivnyak–Mecke machinery
  (`TauCeti.Probability.PointProcess.Poisson.*`,
  `PaperLib.Probability.StochasticGeometry.CampbellMecke.*`) for constructing representative-player
  jump processes solving the generator martingale problem.

Minor typographical and statement discrepancies in `arXiv:2103.07493v2`—together with repaired
statements, concrete standard-Lean-axioms counterexamples (`signDiscrepancyMFG`,
`viabilitySignDiscrepancyMFG`, `printedThetaHat`, `twoStateMasterValueShifted`), and intended-domain
non-vacuity witnesses (`twoStateBenchmarkMFG`, `twoStateMasterMFG`)—are documented in
[Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Coverage (`averboukh_finite_mfg_b.tex`) | Key Declarations (`Papers.arxiv_2103_07493`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2103_07493.lean` | Full paper export | Public imports of all 12 submodules |
| `Defs.lean` | §2.1 (``), §3 (``), §5 (``) | `MeanFieldGame`, `MeanFieldGame.IsRegular`, `hamiltonian`, `IsPureStrategyOn`, `IsRelaxedStrategyOn`, `SolvesLinearKolmogorovOn`, `SolvesKolmogorovOn`, `SolvesBellmanOn`, `IsUnrelaxedMFGSolution`, `IsMFGSolutionWith`, `IsMFGSolution`, `IsValueMultifunction`, `maxValueMultifunction`, `twoStateBenchmarkMFG` |
| `WellPosedness.lean` | §3 ODE well-posedness & optimality equivalences (``, ``, ``, ``) | `IsRegular.exists_solvesLinearKolmogorovOn`, `IsRegular.solvesLinearKolmogorovOn_eq_sum_basis`, `IsRegular.exists_solvesKolmogorovOn`, `IsRegular.exists_solvesBellmanOn`, `IsRegular.isOptimalRelaxedControl_iff_ae_argmax_probabilityMeasure`, `IsRegular.isOptimalRelaxedControl_iff_ae_deriv_eq` |
| `MasterClassical.lean` | §2.2 (``, ``, ``, ``, Remark) | `HasSimplexMeasureDerivAt`, `IsC1OnTimeSimplex`, `timeDeriv`, `simplexMeasureDeriv`, `optimalDriftSet`, `IsRegular.classical_master_inclusion_of_unrelaxed_value`, `IsRegular.classical_master_eq_of_unique_argmax`, `twoStateMasterMFG`, `twoStateMasterValue`, `classical_master_eq_twoStateMasterMFG` |
| `ControlMeasures.lean` | Appendix (``, ``, ``, ``, ``) | `controlMeasureSet`, `IsRelaxedStrategyOn.controlMeasure`, `disintegrateControlMeasure`, `SolvesControlMeasureKolmogorovOn`, `controlMeasureFlow`, `controlMeasureValue`, `optimalControlGraph`, `controlMeasureBestResponse`, `IsRegular.isMFGSolution_iff_exists_controlMeasure` |
| `Existence.lean` | §3 & Appendix (``, ``, ``) | `IsRegular.continuousOn_controlMeasureFlowMap`, `IsRegular.continuousOn_controlMeasureValueMap`, `IsRegular.upperHemicontinuousOn_controlMeasureBestResponse`, `IsRegular.exists_isMFGSolutionWith`, `IsRegular.exists_isMFGSolution`, `IsRegular.maxValueMultifunction_nonempty` |
| `OptimalControl.lean` | §4 (``, ``, ``, `` & `\xymatrix`, Corollary on `J'`) | `controlObjective`, `coordControlObjective`, `reducedControlObjective`, `IsAdmissibleControlProcess`, `IsOptimalControlSolution`, `IsReducedOptimalControlSolution`, `IsRegular.controlObjective_nonneg`, `IsRegular.optimal_control_tfae`, `IsRegular.reduced_optimal_control_tfae`, `exists_mfg_printedControlObjective_eq_neg_two` |
| `PoissonJumpMeasure.lean` | §3 uniformized jump-measure helpers | `finitePart`, `markAt`, `matrixSample`, `jumpCount`, `jumpTime`, `evalPoissonChain`, `Xminus`, `evalPoissonChain_telescope` |
| `ProbabilityRep.lean` | §3 (``, ``, dynamic-programming upper bound) | `generatorOp`, `IsRepresentativeMotion`, `processLaw`, `IsRepresentativeMotion.law_solvesLinearKolmogorovOn`, `IsRepresentativeMotion.integral_payoff_eq`, `IsRegular.exists_measurable_optimal_pure_strategy`, `IsRegular.representativeMotion_payoff_le` |
| `RepresentativeMotion.lean` | §3 (existence of representative motion line 166, ``, ``) | `IsRegular.exists_isRepresentativeMotion`, `IsRegular.exists_isRepresentativeMotion_ulift`, `representativePayoff`, `IsRegular.representativePayoff_le_of_solvesBellmanOn`, `IsRegular.representativePayoff_eq_of_isMFGSolutionWith`, `IsRegular.isMFGSolutionWith_iff_representativeMotion_optimal` |
| `Viability.lean` | §5 (``, ``, ``, ``, ``, ``, ``) | `viabilityDrift`, `SolvesViabilityZOn`, `IsViableSet`, `IsRegular.isValueMultifunction_of_isViableSet`, `IsRegular.viability_z_sub_eq`, `IsRegular.monotoneOn_viability_z`, `backwardAttainableSet`, `IsRegular.maxValueMultifunction_eq_backwardAttainableSet`, `IsRegular.maxValueMultifunction_eq_of_forall_ne_zero`, `exists_mfg_printedViabilityZ_counterexample`, `not_exists_unconstrained_printedThetaHat_twoStateBenchmarkMFG`, `maxValueMultifunction_eq_and_nonempty_twoStateBenchmarkMFG` |
| `RelaxedInclusion.lean` | §5 (``, ``, ``) | `relaxedOptimalDriftSet`, `IsRegular.relaxedOptimalDriftSet_eq_convexHull_optimalDriftSet`, `SatisfiesRelaxedMasterInclusion`, `IsPrintedSmoothRelaxedMasterSolution`, `IsSmoothRelaxedMasterSolution`, `relaxedMasterDriftSet`, `IsRegular.exists_diffInclusion_sol_relaxedMasterDriftSet` |
| `MasterRelaxed.lean` | §5 (``, lines 405–455) | `IsRegular.isMFGSolutionWith_of_isSmoothRelaxedMasterSolution`, `IsRegular.isValueMultifunction_singleton_of_isSmoothRelaxedMasterSolution`, `twoStateMasterValueShifted`, `not_isValueMultifunction_twoStateMasterValueShifted`, `isValueMultifunction_singleton_twoStateMasterValue` |

## Verification

Build and check axioms from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_07493'
lake exe axioms --module 'Papers.arxiv_2103_07493'
```

## Formalization Notes

All notes below refer to the compiled LaTeX source
`averboukh_finite_mfg_b.tex` (`arXiv:2103.07493v2`) by Yurii
Averboukh. Each item documents a minor typographical or statement discrepancy between the printed
text and the rest of the paper's internal proof chain, together with the repaired Lean 4
definitions/theorems and (where applicable) concrete standard-Lean-axioms counterexamples on regular
games satisfying all standing conditions `(C1)`–`(C3)`.

1. **Terminal boundary argument in the Bellman equation (``, `averboukh_finite_mfg_b.tex:74`, `arXiv:2103.07493v2`)**:
   Line 74 prints the terminal boundary condition as $\phi_i(T) = \sigma(i, T)$, whereas the
   objective (``, line 45), the vector notation $\sigma(m)$ (line 135), and
   the relaxed Bellman equation (``, line 147) evaluate $\sigma$ at the terminal
   distribution $m(T)$, i.e., $\phi_i(T) = \sigma(i, m(T))$.
   In `Papers/arxiv_2103_07493/Defs.lean`, `Papers.arxiv_2103_07493.MeanFieldGame.terminalVec`,
   `Papers.arxiv_2103_07493.MeanFieldGame.IsUnrelaxedMFGSolutionWith`, and
   `Papers.arxiv_2103_07493.MeanFieldGame.IsMFGSolutionWith` impose
   `φ G.horizon = G.terminalVec (m G.horizon)`.

2. **Arguments and left $\mu$-factor in the classical master equation (`averboukh_finite_mfg_b.tex:89, 96, 108–111`, `arXiv:2103.07493v2`)**:
   - Line 89 defines $\mathcal{O}(t, m, \phi)$ using $\phi_j(t)$ and $m(t)$ inside the set
     comprehension rather than the pointwise parameters $\phi_j$ and $m$.
   - Both `` (line 96) and the single-valued master equation in the Remark
     (line 111) print the Hamiltonian time argument as $t$ ($H(t, \mu, \Phi(s, \mu))$) rather than
     $s$ (and line 111 prints $\phi$ rather than $\Phi(s, \mu)$ inside
     $\partial H / \partial \phi$), whereas the proof on line 104 evaluates at $(s, \mu)$ and
     $\Phi(s, \mu)$.
   - Line 111 omits the left row-vector factor $\mu$ in front of
     $(\partial H / \partial \phi)(\partial \Phi / \partial \mu)$: when each coordinate maximizer
     $\bar{u}_i$ is unique, $\mathcal{O}(s, \mu, \Phi(s, \mu)) = \{\mu \mathcal{Q}(s, \mu, \bar{u})\}$
     where $\mathcal{Q}_{i,j}(s, \mu, \bar{u}) = (\partial H_i / \partial \phi_j)(s, \mu, \Phi(s, \mu))$.
   These are repaired in `Papers/arxiv_2103_07493/MasterClassical.lean` via
   `Papers.arxiv_2103_07493.MeanFieldGame.optimalDriftSet`,
   `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.classical_master_inclusion_of_unrelaxed_value`,
   and `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.classical_master_eq_of_unique_argmax`
   (verified on the explicit two-state benchmark in
   `Papers.arxiv_2103_07493.classical_master_eq_twoStateMasterMFG`).

3. **Relaxed Hamiltonian summation index and matrix entry notation (`averboukh_finite_mfg_b.tex:133, 151`, `arXiv:2103.07493v2`)**:
   On line 133 and in `` (line 151), the summation upper limit is printed as $q$
   instead of the state-space dimension $d$, and $Q(t, m, u)$ stands for the entry
   $Q_{i,j}(t, m, u)$. (In Section 3 prose, line 163 also prints $[r, s]$ where $[s, r]$ with
   $s < r$ is meant.) These are formalized with dimension $d$ and entry $Q_{i,j}$ in
   `Papers/arxiv_2103_07493/Defs.lean`
   (`Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.hamiltonianCoord_eq_sSup_probabilityMeasure`
   and `Papers.arxiv_2103_07493.MeanFieldGame.IsOptimalRelaxedControl`).

4. **Running-payoff integral sign in `J` and control typo in (v) (``, ``, `averboukh_finite_mfg_b.tex:193, 251`, `arXiv:2103.07493v2`)**:
   In `` (line 193), the objective functional $J$ is printed with
   $+\int_{t_0}^T \mu(t) g(t, m(t), \nu(t))\,dt$, whereas `` (line 225),
   `` (line 235), the reduced objective $J'$ (line 293), and lines 357–358
   all use $-\int_{t_0}^T \mu(t) g(t, m(t), \nu(t))\,dt$.
   - *Counterexample*: in `Papers/arxiv_2103_07493/OptimalControl.lean`, on the regular two-state
     game `Papers.arxiv_2103_07493.signDiscrepancyMFG`
     (`Papers.arxiv_2103_07493.isRegular_signDiscrepancyMFG`, with $Q \equiv 0$, $g \equiv -1$,
     $\sigma \equiv 0$, $T = 1$), `Papers.arxiv_2103_07493.exists_mfg_printedControlObjective_eq_neg_two`
     produces a relaxed equilibrium and admissible control process attaining
     `controlObjective = 0` while `Papers.arxiv_2103_07493.MeanFieldGame.printedControlObjective`
     (with $+\int$) takes value $-2 < 0$, refuting both `` ($J \ge 0$) and
     `` ($J = 0$ at equilibrium) for the $+\int$ sign.
   - *Repair*: `Papers.arxiv_2103_07493.MeanFieldGame.controlObjective` uses $-\int$, under
     which `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.controlObjective_nonneg` and
     `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.optimal_control_tfae` hold.
   - Additionally, in `` (line 251),
     $(\phi^*(\cdot), m^*(\cdot), \mu^*(\cdot), \nu(\cdot))$ prints $\nu(\cdot)$ in place of
     $\nu^*(\cdot)$.

5. **Hamiltonian sign in the auxiliary viability ODE (``, `averboukh_finite_mfg_b.tex:315, 344, 398`, `arXiv:2103.07493v2`)**:
   Line 315 prints the Hamiltonian term in the $z$-ODE as $-\mu(t) H(t, m(t), \phi(t))$, arising
   from line 344 in the proof of `` where $\frac{d}{dt}[\mu(t)\phi(t)]$ along
   $\phi' = -H$ is written with $+\mu(t) H(t, m(t), \phi(t))$ instead of
   $-\mu(t) H(t, m(t), \phi(t))$.
   - *Counterexample*: in `Papers/arxiv_2103_07493/Viability.lean`, on the regular two-state game
     `Papers.arxiv_2103_07493.viabilitySignDiscrepancyMFG`
     (`Papers.arxiv_2103_07493.isRegular_viabilitySignDiscrepancyMFG`, with $Q \equiv 0$,
     $g \equiv 1$, $\sigma \equiv 0$, $T = 1$),
     `Papers.arxiv_2103_07493.exists_mfg_printedViabilityZ_counterexample` constructs an
     equilibrium trajectory and solution $z(t) = -2t$ to
     `Papers.arxiv_2103_07493.MeanFieldGame.SolvesPrintedViabilityZOn` (using
     `Papers.arxiv_2103_07493.MeanFieldGame.printedViabilityDrift` with $-\mu H$) satisfying
     $z(1) = -2 < 0 = z(0)$, refuting both monotonicity (``) and
     ``.
   - *Repair*: `Papers.arxiv_2103_07493.MeanFieldGame.viabilityDrift` uses
     $+\mu(t) H(t, m(t), \phi(t))$, under which
     `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.viability_z_sub_eq` and
     `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.monotoneOn_viability_z` hold. Also on line
     398, integrating `` from $z(T) = 0$ and $\phi(T) = \sigma(m(T))$ yields
     $z(s) = -(\mu(s)\phi(s) - \mu(T)\sigma(m(T)) - \int_s^T \mu(t)g(t, m(t), \nu(t))\,dt)$
     (both expressions equal $0$ along an equilibrium trajectory).

6. **Simplex normalization of $\hat{\vartheta}$ in the backward-attainability characterization (``, ``, `averboukh_finite_mfg_b.tex:363, 367–373`, `arXiv:2103.07493v2`)**:
   Line 363 defines $\hat{\vartheta} = (1/\sqrt{d}, \ldots, 1/\sqrt{d})$, which has Euclidean norm
   $1$ and coordinate sum $\sqrt{d} \neq 1$ for every $d \ge 2$, hence lies outside $\Sigma^d$.
   Because `\mathcal{A}_*` (lines 367–368) requires $\mu$ to evolve in $\Sigma^d$ with
   $\mu(T) \in \Sigma^d$—and even without intermediate simplex constraints, row-sum conservation
   $\sum_j \mathcal{Q}_{i,j} = 0$ preserves $\sum_i \mu_i(t) = \sqrt{d} \neq 1$—no trajectory of
   `` starting at $\hat{\vartheta}$ can reach $\Sigma^d$.
   - *Counterexamples*: in `Papers/arxiv_2103_07493/Viability.lean`,
     `Papers.arxiv_2103_07493.printedThetaHat_notMem_probSimplex` ($d \ge 2$) and, on the
     regular game `Papers.arxiv_2103_07493.twoStateBenchmarkMFG`,
     `Papers.arxiv_2103_07493.backwardAttainableSet_printedThetaHat_eq_empty_twoStateBenchmarkMFG`,
     `Papers.arxiv_2103_07493.maxValueMultifunction_ne_printedThetaHat_slice_twoStateBenchmarkMFG`,
     and `Papers.arxiv_2103_07493.not_exists_unconstrained_printedThetaHat_twoStateBenchmarkMFG`.
   - *Repair*: using the simplex barycenter `Convex.simplexBarycenter (Fin d)` ($1/d$ in each
     coordinate) or any interior simplex point $\vartheta \in \Sigma^d$ with nonzero coordinates
     (`Convex.probSimplexInt (Fin d)`, clarifying `` that $\vartheta$ lies in
     $\Sigma^d$ with positive coordinates) gives
     `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.maxValueMultifunction_eq_backwardAttainableSet`
     and
     `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.maxValueMultifunction_eq_of_forall_ne_zero`
     (witnessed on `twoStateBenchmarkMFG` by
     `Papers.arxiv_2103_07493.maxValueMultifunction_eq_and_nonempty_twoStateBenchmarkMFG`).

7. **Time/state arguments and omitted terminal condition in the relaxed master equation (``, ``, `averboukh_finite_mfg_b.tex:407–416, 423, 442, 451`, `arXiv:2103.07493v2`)**:
   - Line 407 (``), line 409, line 423 (``), and
     line 442 (``) contain minor argument-name mismatches ($t$ vs.
     $s$ in $H$, and $m$ vs. $m(t)$).
   - Substantively, `` (lines 411–412) omits the terminal boundary
     condition $\Phi(T, \mu) = \sigma(\mu)$, even though the proof of ``
     explicitly uses $\Phi(T, m(T)) = \sigma(m(T))$ in `` (line 451).
     Without $\Phi(T, \mu) = \sigma(\mu)$, adding any nonzero constant vector preserves
     `` while breaking the terminal MFG condition $\phi(T) = \sigma(m(T))$.
   - *Counterexample*: in `Papers/arxiv_2103_07493/MasterRelaxed.lean`,
     `Papers.arxiv_2103_07493.twoStateMasterValueShifted` (shifting
     `Papers.arxiv_2103_07493.twoStateMasterValue` by $(1, 1)$ on
     `Papers.arxiv_2103_07493.twoStateMasterMFG`) satisfies the printed definition
     `Papers.arxiv_2103_07493.MeanFieldGame.IsPrintedSmoothRelaxedMasterSolution`
     (`Papers.arxiv_2103_07493.isPrintedSmoothRelaxedMasterSolution_twoStateMasterValueShifted`),
     yet fails `IsValueMultifunction`
     (`Papers.arxiv_2103_07493.not_isValueMultifunction_twoStateMasterValueShifted`).
   - *Repair*: `Papers.arxiv_2103_07493.MeanFieldGame.IsSmoothRelaxedMasterSolution` includes
     `∀ μ ∈ Convex.probSimplex (Fin d), Φ (G.horizon, μ) = G.terminalVec μ`, under which
     `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isValueMultifunction_singleton_of_isSmoothRelaxedMasterSolution`
     holds (witnessed by `Papers.arxiv_2103_07493.isValueMultifunction_singleton_twoStateMasterValue`).

8. **Control-measure Kolmogorov equation and Hamiltonian argument in the Appendix (``, ``, ``, `averboukh_finite_mfg_b.tex:477, 509, 512`, `arXiv:2103.07493v2`)**:
   - Line 477 prints $\frac{d}{dt} m_j(t) = m_{0,j} + \int_{[t_0, t] \times U} \dots$ instead of
     the integral form $m_j(t) = m_{0,j} + \int_{[t_0, t] \times U} \dots$.
   - Lines 509 and 512 print $H_i(t, m[t, \hat{\alpha}], u)$ in place of
     $H_i(t, m[t, \hat{\alpha}], \phi[t, \hat{\alpha}])$ (and line 512 writes $\hat{\alpha}$ for
     $\hat{\alpha}_i$; lines 473, 582, and 585 contain minor typographical slips $\nu'$ for
     $\nu''$ and missing subscript $i$ on $\mathcal{K}$).
   Formalized in `Papers/arxiv_2103_07493/ControlMeasures.lean` as
   `Papers.arxiv_2103_07493.MeanFieldGame.SolvesControlMeasureKolmogorovOn` and
   `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.isMFGSolution_iff_exists_controlMeasure`.

9. **Time-partition nodes and upper integration limit in `` (`averboukh_finite_mfg_b.tex:530, 555, 558, 570`, `arXiv:2103.07493v2`)**:
   Line 555 sets $\tau_l^L = Tl/L$ and line 558 restricts to $[0, \tau_l^L]$, which covers $[0, T]$
   rather than a general interval $[t_0, T]$; using shifted nodes $t_0 + (T - t_0)l/L$ on
   $[t_0, \tau_l^L]$ handles arbitrary $t_0 \in [0, T]$. Similarly, line 570 prints upper limit $T$
   instead of $t$ in $\int_{t_0}^t C_2 \|m^n(\tau) - m^*(\tau)\|\,d\tau$ before applying
   Grönwall's inequality (and line 530 prints $\alpha^*$ for $\alpha$). Formalized in
   `Papers/arxiv_2103_07493/Existence.lean` via
   `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.continuousOn_controlMeasureFlowMap` and
   `Papers.arxiv_2103_07493.MeanFieldGame.IsRegular.tendsto_controlMeasureFlowMap`.

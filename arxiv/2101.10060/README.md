# A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a Round Trip (`arXiv:2101.10060v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, propositions, lemmas, theorems, corollaries, and analytical remarks in *"A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a Round Trip"* (`arXiv:2101.10060v1`). All declarations live inside `namespace Papers.arxiv_2101_10060` and are verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical `Mathlib` and `TauCeti` carriers (`Matrix.vandermonde`, `EuclideanSpace ℝ (Fin n)`, `Matrix.specialOrthogonalGroup (Fin n) ℝ`, `MvPolynomial`, `ZMod n`, `Function.Periodic.iteratedDeriv`, `Lex (Fin n → ℤ)`, `ContDiff`, `fderiv`, `iteratedDeriv`, `TendstoUniformlyOn`, `MeasureTheory.IntegrableOn`, and `intervalIntegral`).

## Formalization Notes

The notes below record statement discrepancies observed during the Lean 4 formalization of Denis Nikitin, Carlos Canudas-de-Wit, and Paolo Frasca, *"A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a Round Trip"* (`arXiv:2101.10060v1`, `ODE_to_PDE_paper.tex`). For each item, a compiling counterexample under the source hypotheses and the repaired formalization are provided under `namespace Papers.arxiv_2101_10060`.

---

### 1. Multidimensional Taylor Denominator (`|h|!` vs. `h!`)

- **Source location**: Section IV-A, Eq. (27) (`ODE_to_PDE_paper.tex:750`).
- **Note**: Eq. (27) writes the multidimensional linear continuation PDE as
  $$\frac{\partial \rho}{\partial t} = \sum_{\substack{h \in \mathbb{Z}_+^n \\ |h| \le d}} c_h \frac{\Delta x^h}{|h|!} \frac{\partial^{|h|}\rho}{\partial x^h}, \qquad c_h = \sum_{j=1}^N a_j s_j^h,$$
  dividing by the total-order scalar factorial $|h|! = (\sum_{k=1}^n h_k)!$ rather than the multivariate Taylor multi-index factorial $h! = \prod_{k=1}^n h_k!$. The two coincide when $|h| \le 1$, and also for pure single-coordinate multi-indices, but differ whenever $|h| \ge 2$ and at least two components of $h$ are positive.
- **Counterexample**: `Papers.arxiv_2101_10060.multidimPaperPdePoly_ne_shift_sum_mixed_bilinear` in [`Papers/arxiv_2101_10060/NonlinearAndExtensions.lean`](Papers/arxiv_2101_10060/NonlinearAndExtensions.lean) exhibits $n = 2$, $d = 2$, $s_1 = (1, 1)$, $a_1 = 1$, $\Delta x = (1, 1)$, and the quadratic polynomial $p(x_1, x_2) = x_1 x_2$, where the `|h|!`-scaled operator evaluates at $x = 0$ to `1 / 2` instead of the shifted lattice value `1`.
- **Formalization**: `Papers.arxiv_2101_10060.multidimExactPdePoly` divides by `multiIndexFactorial h` ($\prod_{k=1}^n h_k!$), proved exact for all polynomials of total degree $\le d$ in `Papers.arxiv_2101_10060.eval_multidimExactPdePoly_eq_sum_shift` (and proved identical to the source formula for $d \le 1$ in `Papers.arxiv_2101_10060.multidimPaperPdePoly_eq_exact_of_le_one`).

---

### 2. Omitted $k = 0$ Term in Space-Dependent and Unequally-Spaced PDEs

- **Source location**: Section IV-B, Eq. (29) (`ODE_to_PDE_paper.tex:767`) and Section IV-C, Eq. (30) (`ODE_to_PDE_paper.tex:853`).
- **Note**: Both displayed continuations (Eqs. (29) and (30)) sum from $k = 1$ to $d$:
  $$\frac{\partial \rho}{\partial t} = \sum_{k=1}^d c_k(x) \frac{\Delta x^k}{k!} \frac{\partial^k \rho}{\partial x^k} \qquad \text{and} \qquad \frac{\partial \rho}{\partial t} = \sum_{k=1}^d c_k(x) \frac{1}{k!} \frac{\partial^k \rho}{\partial x^k},$$
  omitting the $k = 0$ reaction term $c_0(x)\,\rho(x)$ (which is present in Section II's homogeneous Eq. (14), `ODE_to_PDE_paper.tex:443`).
- **Counterexample**: `Papers.arxiv_2101_10060.spaceDepPdeRhs_omit_zero_ne_ode` in [`Papers/arxiv_2101_10060/NonlinearAndExtensions.lean`](Papers/arxiv_2101_10060/NonlinearAndExtensions.lean) takes the scalar decay ODE $\dot\rho_i = -\rho_i$ ($N_i = 1$, $s_{i,1} = 0$, $a_{i,1} = -1$) on the uniform grid $x_i = i$ with constant state $\rho \equiv 1$; the $k = 1..d$ sum evaluates to `0` everywhere rather than `-1`.
- **Formalization**: `Papers.arxiv_2101_10060.spaceDepPdeRhs` and `Papers.arxiv_2101_10060.unequalSpacingPdeRhs` sum over $k \in \{0, \dots, d\}$, proved exact/valid in `Papers.arxiv_2101_10060.spaceDepPdeRhs_eq_linearPdeRhs_at_node`, `Papers.arxiv_2101_10060.spaceDep_forall_isValidContinuation`, and `Papers.arxiv_2101_10060.sum_mul_taylor_poly_eq_unequalSpacingPdeRhs`.

---

### 3. Virial Decay Exponent for Isotropic Pressure Convergence

- **Source location**: Section V-A, Eq. (37) (`ODE_to_PDE_paper.tex:961`) and Section V-C, Eq. (58) (`ODE_to_PDE_paper.tex:1150–1152`).
- **Note**: Section V-A, Eq. (37), assumes $\int_\varepsilon^{+\infty} s^{n-1} f(s)\,ds < \infty$ for every $\varepsilon > 0$ so that the cumulative particle force sum converges, and Section V-C writes that this condition also ensures convergence of the isotropic pressure series (Eq. (58))
  $$P = \sum_{r^2 \in \mathbb{N}} \frac{\beta(r)}{r} l^{1-n} f(lr).$$
  Because $\beta(r) \propto r^n$, the shell-summed virial summand scales as $r^{n-1} f(lr)$, matching the radial integral $\int_\varepsilon^{+\infty} s^n f(s)\,ds$ (one additional power of distance $s$ from the pairwise virial factor $x_i - x_j$). Thus $\int_\varepsilon^{+\infty} s^{n-1} f(s)\,ds < \infty$ suffices for the force sum but does not guarantee convergence of $P$.
- **Counterexample**: `Papers.arxiv_2101_10060.not_summable_isotropicPressure_of_forceDecay_1d` in [`Papers/arxiv_2101_10060/EulerDerivation.lean`](Papers/arxiv_2101_10060/EulerDerivation.lean) uses $n = 1$, $l = 1$, and the positive decreasing force magnitude $f(s) = s^{-2}$, verifying both `SatisfiesForceDecay 1 f` ($\int_\varepsilon^\infty s^0 s^{-2}\,ds < \infty$) and summability of the 1D lattice force sum $\sum_{q \ne 0} F(x_0 - x_q)$ at $x_i = i$, while proving that the virial pressure series `isotropicPressure 1 f 1` fails to be summable (its square-indexed terms equal $(k + 1)^{-1}$).
- **Formalization**: `Papers.arxiv_2101_10060.summable_isotropicPressure_of_virial_decay` assumes nonnegative antitone decay with $\int_\varepsilon^\infty s^n f(s)\,ds < \infty$ for all $\varepsilon > 0$; `Papers.arxiv_2101_10060.hasDerivAt_isotropicPressure`, `Papers.arxiv_2101_10060.gradX_isotropicPressure_eq_tsum`, `Papers.arxiv_2101_10060.theorem3_euler_from_isotropic_continuation`, and `Papers.arxiv_2101_10060.theorem3_lagrangian_to_euler` use the corresponding $C^1$ antitone virial decay envelope $|f(s)| + s |f'(s)| \le B(s)$ with $\int_\varepsilon^\infty s^n B(s)\,ds < \infty$.

---

### 4. Sign in the Nearest-Neighbor Grid Force Equation

- **Source location**: Section V-C, Remark 2, Eq. (60) (`ODE_to_PDE_paper.tex:1175`).
- **Note**: Specializing the all-to-all Newton equation $\dot v_i = \sum_{q \ne 0} F(x_i - x_{i+q})$ (Eq. (38)) to nearest-neighbor grid shifts $q \in \{\pm e_k : 1 \le k \le n\}$, Eq. (60) prints a subtraction between $F(x_i - x_{i-e_k})$ and $F(x_i - x_{i+e_k})$:
  $$\dot v_i = \sum_{k=1}^n \left(F(x_i - x_{i-e_k}) - F(x_i - x_{i+e_k})\right).$$
  Because $F(-z) = -F(z)$, a minus sign corresponds to $-\sum_{k=1}^n (F(x_{i+e_k} - x_i) - F(x_i - x_{i-e_k}))$, whereas keeping both differences oriented from neighbor to $x_i$ requires `+` (`F(x_i - x_{i-e_k}) + F(x_i - x_{i+e_k})`).
- **Counterexample**: `Papers.arxiv_2101_10060.grid_minus_sign_uniform_lattice_nonzero` in [`Papers/arxiv_2101_10060/EulerGridAndWitnesses.lean`](Papers/arxiv_2101_10060/EulerGridAndWitnesses.lean) evaluates the printed minus-sign sum on the 1D uniform lattice $x_i = i$ with $f(s) = s^{-3}$ (which satisfies `SatisfiesForceDecay 1 f`) and shows it is nonzero at equilibrium.
- **Formalization**: `Papers.arxiv_2101_10060.gridForceSum` (`gridForceSum_eq`) uses `F(x_i - x_{i-e_k}) + F(x_i - x_{i+e_k})`, which vanishes on the uniform lattice and reduces under local isotropy to the compressible Euler equations with grid pressure $P = f(l)/l^{n-1}$ in `Papers.arxiv_2101_10060.remark2_grid_euler`.

## Source & Attribution

- **Title**: *A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a Round Trip*
- **Author(s)**: Denis Nikitin, Carlos Canudas-de-Wit, Paolo Frasca
- **Copyright**: Copyright © 2021 Denis Nikitin, Carlos Canudas-de-Wit, Paolo Frasca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.10060 (`arXiv:2101.10060v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Verified source**: All claims and line numbers correspond to `arXiv:2101.10060v1` (`ODE_to_PDE_paper.tex`, 1656 compiled lines).
- **Axioms**: Every module builds under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or `sorry`.
- **Source statement repairs**: Four minor mathematical discrepancies found in the preprint statements (the multidimensional factorial denominator in Section IV-A, the omitted $k = 0$ reaction term in Sections IV-B/IV-C, the virial decay integrability exponent for all-to-all pressure convergence in Sections V-A/V-C, and a sign in the grid force sum of Section V-C Remark 2) are formally shown not to hold as stated via counterexample on canonical carriers and proved in amended form; see `## Formalization Notes`.
- **Non-theorem figures & numerical simulations**: All diagram-supported constructions (`FIG_linear`, `FIG_transport_PDE_spectrum`, `FIG_graph_sin`, `FIG_graph_def6`, `FIG_boundary`, `FIG_boundary_drones`) are formalized. In Section V-C (`Proposition 2`), the exact algebraic outer-product identity is proved; the parenthetical literature citation on the asymptotic lattice sphere count $\#_r q \propto r^{n-1}$ is replaced by direct proofs of the shell-count upper bounds needed for virial convergence. In Section VI-D (`Numerical Simulation`, `FIG_vel_l2` and `FIG_full`), the explicit 3D desired velocity field (`windowDesiredVelocity`), its smoothness and divergence, and a concrete 3D closed-loop non-vacuity trajectory (`closedLoop_swarm_3d_nonvacuity`) are formalized, while the numerical simulation plots themselves lie outside formal theorem scope.

## Module Map

- [`Papers/arxiv_2101_10060.lean`](Papers/arxiv_2101_10060/) — Umbrella module re-exporting all nine submodules.
- [`Papers/arxiv_2101_10060/LinearContinuation.lean`](Papers/arxiv_2101_10060/LinearContinuation.lean) — Section II-A..D: 1D linear ODE continuation, Vandermonde stencil matrices, Lagrange Taylor remainder bounds for forward/central differences, Definitions 1–3 (`IsValidDiscretization`, `IsValidContinuation`, `continuationAccuracyOrder`), Theorem 1 ($N \le d + 1$ criterion and extra-stencil accuracy), and 1D transport/symmetric examples.
- [`Papers/arxiv_2101_10060/SpectralConvergence.lean`](Papers/arxiv_2101_10060/SpectralConvergence.lean) — Section II-E: angular Fourier transform, ODE and PDE spectral symbols (`odeSpectrum`, `pdeSpectrum`), Theorem 2 and Corollary 1 (compactness of ODE spectrum, uniform convergence on bounded frequency sets, polynomial unboundedness and failure of uniform convergence on $\mathbb{R}$), Corollaries 2–4 (instability persistence, odd-order stability equivalence, and high-frequency artificial instability from even terms), and full stability characterization of the 1D transport ODE continuation.
- [`Papers/arxiv_2101_10060/NonlinearAndExtensions.lean`](Papers/arxiv_2101_10060/NonlinearAndExtensions.lean) — Sections III–IV: nonlinear ODEs, computational graphs (`CompGraph`), Definitions 4–6 (`AreSimilarInputs`, `CompGraph.avgPosition`, `CompGraph.SameStructure`), Remark 1 (`commonRootLeft`/`commonRootRight`), Kuramoto oscillator graph continuation, periodic `ZMod n` and time-dependent extensions, multidimensional polynomial Taylor continuation (`multidimExactPdePoly` + formalization note counterexample), space-dependent and unequally spaced extensions (plus formalization note counterexample), ghost-cell boundary conditions for the 1D Heat equation (Dirichlet, Neumann, Robin), and continuous-index Moskowitz derivatives.
- [`Papers/arxiv_2101_10060/VectorCalculus.lean`](Papers/arxiv_2101_10060/VectorCalculus.lean) — Section V and Appendix: spatial calculus on `EuclideanSpace ℝ (Fin n)`, Proposition 1 (`prop1_divergence_identity`), Assumption 1 (`IsIsotropicMatrix` via `Matrix.specialOrthogonalGroup (Fin n) ℝ`), Appendix Lemma 1 (`lemma1_det_jacobian_transport`), and Appendix Lemma 2 (`lemma2_isotropic_divergence_zero`).
- [`Papers/arxiv_2101_10060/EulerKinematics.lean`](Papers/arxiv_2101_10060/EulerKinematics.lean) — Section V-A..C: pairwise central interaction forces (`interactionForce`), lexicographic force antisymmetrization (`newtonianForceSum_eq_lexForceSum`), inverse-index kinematics for $M(x, t)$ (`indexMap_transport_pde`, `compressionTensor_transport_pde`, `eulerian_velocity_timeDeriv`), and Proposition 2 (`prop2_outerProd_lexSphere_sum`) over lexicographically positive lattice shells `lexSphereFinset`.
- [`Papers/arxiv_2101_10060/EulerDerivation.lean`](Papers/arxiv_2101_10060/EulerDerivation.lean) — Section V-C: shell-wise isotropic pressure gradient reduction, sharp virial pressure summability (`summable_isotropicPressure_of_virial_decay`) and counterexample (`not_summable_isotropicPressure_of_forceDecay_1d`), termwise spatial differentiation (`hasDerivAt_isotropicPressure`, `gradX_isotropicPressure_eq_tsum`), and Theorem 3 (`theorem3_euler_from_isotropic_continuation`, `theorem3_lagrangian_to_euler`).
- [`Papers/arxiv_2101_10060/EulerGridAndWitnesses.lean`](Papers/arxiv_2101_10060/EulerGridAndWitnesses.lean) — Section V-C Remark 2 and witnesses: nearest-neighbor grid topology (`remark2_grid_euler`, pressure law $P = f(l) / l^{n-1}$, and grid sign counterexample `grid_minus_sign_uniform_lattice_nonzero`) together with non-vacuous 2D conformal (`euler_nonvacuity_2d_conformal`) and 3D inverse-fifth-power (`euler_nonvacuity_3d`) trajectories.
- [`Papers/arxiv_2101_10060/SwarmControl.lean`](Papers/arxiv_2101_10060/SwarmControl.lean) — Section VI-A: double-integrator swarm ODE (`IsSwarmOde`), controlled Eulerian PDE (`IsControlledSwarmPde`, `swarmPde_of_continuation`), reference density transport (`IsDesiredDensityPde`), open-loop density-deviation evolution (`openLoop_densityDeviation_secondDeriv`), nonlinear feedback control (`continuousSwarmControl`, `closedLoop_densityDeviation_dampedWave`), and 1D Dirichlet damped-wave energy dissipation (`dampedWaveEnergy1D_dissipation`).
- [`Papers/arxiv_2101_10060/SwarmDiscretization.lean`](Papers/arxiv_2101_10060/SwarmDiscretization.lean) — Section VI-B..D: distributed neighbor-stencil discretizations (`discretePosJacobian`, `discreteVelJacobian`, `discreteGradDetPos`, `discreteSwarmControl_eq_substituted`), exact cardinality proofs (`velNeighborOffsets_card` $= 2n$, `posSecondDerivOffsets_card` $= 2n^2$), ghost-agent velocity and position boundary conditions (`ghostAgentVelocity`, `ghostAgentPosition`), 3D window-maneuver desired velocity (`windowDesiredVelocity`), and 3D closed-loop non-vacuity (`closedLoop_swarm_3d_nonvacuity`).
- `## Formalization Notes` — Statement discrepancies in `arXiv:2101.10060v1`, compiling counterexamples, and repaired formalizations.

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2101_10060
```

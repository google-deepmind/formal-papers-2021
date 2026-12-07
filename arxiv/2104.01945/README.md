# Multilevel Stein Variational Gradient Descent with Applications to Bayesian Inverse Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Terrence Alsup, Luca Venturi, and Benjamin Peherstorfer,
*"Multilevel Stein variational gradient descent with applications to Bayesian inverse problems"*
(`arXiv:2104.01945v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The following discrepancies in the compiled preprint `arXiv:2104.01945v1`
(*Multilevel Stein variational gradient descent with applications to Bayesian inverse problems*,
Terrence Alsup, Luca Venturi, and Benjamin Peherstorfer) were identified during formalization and
resolved in the Lean 4 statements.

### 1. Single-Level SVGD Integration Time and Cost Bound (`Section 3.3`, Proposition 1, Eq. (7))

- **Source location**: `mlsvgd-preprint.tex`, lines 351–391
  (Proposition 1, Eq. (7)).
- **Note**: To achieve $\mathrm{KL}(\mu^{\mathrm{SL}} \parallel \pi^{(L)}) \le \varepsilon^2 / 2$
  from the exponential decay bound
  $\mathrm{KL}(\mu^{\mathrm{SL}}_T \parallel \pi^{(L)}) \le e^{-\lambda T}\,\mathrm{KL}(\mu_0 \parallel \pi^{(L)})$,
  solving $e^{-\lambda T}\,\mathrm{KL}(\mu_0 \parallel \pi^{(L)}) \le \varepsilon^2 / 2$ yields
  \[
    T \ge \frac{1}{\lambda}\log\!\left(\frac{2\,\mathrm{KL}(\mu_0 \parallel \pi^{(L)})}{\varepsilon^2}\right)
    = \frac{2}{\lambda}\log\!\left(\frac{\sqrt{2\,\mathrm{KL}(\mu_0 \parallel \pi^{(L)})}}{\varepsilon}\right),
  \]
  and nonnegative integration time $T \ge 0$ additionally requires
  $2\,\mathrm{KL}(\mu_0 \parallel \pi^{(L)}) \ge \varepsilon^2$ (otherwise $T = 0$ already suffices).
  In Eq. (7) (and in the unnumbered display on line 386), the factor of $2$
  was placed in the denominator instead of the numerator, printing
  $\log(\sqrt{\mathrm{KL}(\mu_0 \parallel \pi^{(L)})} / (\sqrt{2}\,\varepsilon))$, which differs
  from the exact bound by an additive $\log 2$ inside the logarithm (and is negative when
  $\varepsilon^2 / 2 \le \mathrm{KL}(\mu_0 \parallel \pi^{(L)}) < 2\varepsilon^2$).
- **Resolution**: `Papers.arxiv_2104_01945.singleLevelSVGD_cost_complexity` proves the exact
  bound with $\log(\sqrt{2\,\mathrm{KL}(\mu_0 \parallel \pi^{(L)})} / \varepsilon)$ under
  $\varepsilon^2 / 2 \le \mathrm{KL}(\mu_0 \parallel \pi^{(L)})$, and
  `Papers.arxiv_2104_01945.singleLevelSVGD_cost_complexity_unconditional` provides the
  unconditional bound for all $0 < \varepsilon < \sqrt{2 k_1}$ using
  $\log \max(1, \sqrt{2\,\mathrm{KL}(\mu_0 \parallel \pi^{(L)})} / \varepsilon)$.

### 2. Constant Cancellation and Initial Level-1 Cost in Theorem 1 (`Section 4`, Theorem 1, Eq. (37))

- **Source location**: `mlsvgd-preprint.tex`, lines 588–633
  (Theorem 1, Eq. (37)).
- **Note**:
  1. In Appendix B (Lemma 1, lines 918 and 950),
     $|Z_1 - Z_2| \le \frac{b_1}{2}\|G_1 - G_2\|_{L^2(\pi_0)}$ and
     $C = \frac{3}{2} b_1 b_2$, so $k_1 = \frac{3}{2} b_1 b_2 b_0$ and
     $k_2 = \frac{3}{2} b_1 b_2 b_0 (1 + s^\alpha)$. In the proof of Theorem 1 (line 629),
     substituting $|Z_{\ell-1} - Z_\ell| \le \frac{b_1}{2}\|G_{\ell-1} - G_\ell\|_{L^2(\pi_0)}$
     together with $Z_{\ell-1}^{-1} \le b_2$ yields
     $k_3 = (\frac{b_1 b_3}{2} + \frac{b_1 b_2}{2}) b_0 (1 + s^\alpha)$ (with an overall factor of
     $b_1$ on both terms). Consequently,
     \[
       \frac{k_2 + k_3}{k_1}
       = \frac{\frac{3}{2} b_1 b_2 + \frac{1}{2} b_1 b_3 + \frac{1}{2} b_1 b_2}{\frac{3}{2} b_1 b_2}(1 + s^\alpha)
       = (1 + s^\alpha)\left(\frac{4}{3} + \frac{b_3}{3 b_2}\right),
     \]
     whereas line 591 prints $b_3 / (3 b_1 b_2)$ (which holds whenever $b_1 \le 1$).
  2. Proposition 3 assumes $\pi^{(0)} = \mu_0$ so that
     the level-$1$ input satisfies $\mathrm{KL}(\mu_0 \parallel \pi^{(1)}) = \mathrm{KL}(\pi^{(0)} \parallel \pi^{(1)}) \le k_2 s^{-\alpha}$.
     For a general initial distribution $\mu_0$ satisfying only the uniform bound
     $\mathrm{KL}(\mu_0 \parallel \pi^{(\ell)}) \le k_0$ from Assumption 2,
     reaching $\mathrm{KL}(\mu^{(1)}_{T_1} \parallel \pi^{(1)}) \le k_1 s^{-\alpha}$ at level $1$
     adds the initialization term $(c_0 s^\gamma / \lambda)\log \max(1, 2 k_0 s^\alpha / (3 b_1 b_2 b_0))$.
- **Resolution**: `Papers.arxiv_2104_01945.bayesInverse_mlsvgd_cost_complexity` and
  `Papers.arxiv_2104_01945.bayesInverse_mlsvgd_cost_complexity_prior_init` prove the general-initial-distribution
  bound with $b_3 / (3 b_2)$ and the explicit level-$1$ initialization term;
  `Papers.arxiv_2104_01945.bayesInverse_mlsvgd_cost_complexity_anchored` proves the single-term
  bound when $\pi^{(0)} = \mu_0$; and
  `Papers.arxiv_2104_01945.bayesInverse_mlsvgd_cost_complexity_of_b1_le_one` and
  `Papers.arxiv_2104_01945.bayesInverse_mlsvgd_cost_complexity_anchored_of_b1_le_one` recover
  the literal expression with $b_3 / (3 b_1 b_2)$ whenever $b_1 \le 1$.

### 3. Cantilever Free-End Boundary Conditions and Smooth Stiffness Recursion (`Appendix E.3`)

- **Source location**: `mlsvgd-preprint.tex`, lines 1033–1051
  (Euler–Bernoulli beam subsection of Appendix E.3).
- **Note**:
  1. Line 1034 prints the free-end boundary condition at $x = 1$ as
     $\frac{\partial^3}{\partial x^3} u|_{x=1} = 0$ twice, omitting the zero bending-moment
     condition $u''(1) = 0$ and the zero shear-force condition
     $\partial_x(E(x)\partial_x^2 u(x))|_{x=1} = 0$ of a cantilever beam.
  2. Line 1048 prints the smooth piecewise-constant stiffness recursion as
     $\hat{E}_i(x, \theta_i) = (1 - I(x, \alpha_i))\hat{E}_i(x, \theta_{i-1})$, omitting the
     convex-combination term $+ I(x, \alpha_i)\theta_i$ (and repeating index $i$ on the right-hand
     side instead of $i - 1$). Without the $+ I(x, \alpha_i)\theta_i$ term, each transition step
     multiplies by $1 - I(x, \alpha_i) \to 0$ as $x \to +\infty$, so the product decays to $0$
     rather than converging to the final segment stiffness $\theta_d$.
- **Resolution**:
  1. `Papers.arxiv_2104_01945.IsEulerBernoulliSolution` imposes the physically and mathematically
     well-posed cantilever boundary conditions $u(0) = 0$, $u'(0) = 0$, $u''(1) = 0$, and
     $(E u'')'(1) = 0$, for which `Papers.arxiv_2104_01945.unique_isEulerBernoulliSolution`
     proves uniqueness and `Papers.arxiv_2104_01945.isEulerBernoulliSolution_uniformLoad`
     verifies the classical solution $u(x) = x^4 - 4x^3 + 6x^2$ for $E \equiv 1$, $f \equiv 24$.
  2. `Papers.arxiv_2104_01945.smoothedBeamStiffnessWithScale` and
     `Papers.arxiv_2104_01945.smoothedBeamStiffness` implement the convex-combination recursion
     $\hat{E}_{k+1}(x) = (1 - I_\tau(x, \alpha_k))\hat{E}_k(x) + I_\tau(x, \alpha_k)\theta_k$,
     proving strict positivity (`smoothedBeamStiffness_pos`), smoothness
     (`contDiff_smoothedBeamStiffness`), and convergence to $\theta_{d-1}$ as $x \to +\infty$
     (`tendsto_smoothedBeamStiffnessWithScale_atTop`), while
     `Papers.arxiv_2104_01945.rawMultiplicativeBeamStiffness` and
     `Papers.arxiv_2104_01945.tendsto_rawMultiplicativeBeamStiffness_atTop` formally exhibit the
     vanishing limit $\lim_{x \to +\infty} \hat{E}^{\mathrm{raw}}_d(x) = 0$ of the un-repaired
     multiplicative formula.

### 4. General-Initialization Hypothesis in Lemma 2 (`Appendix B`, Lemma 2)

- **Note**: In `Papers.arxiv_2104_01945.bayesInverse_bias_and_mlbias_convergent` (and its
  variants `bayesInverse_bias_and_mlbias_convergent_of_linear` and
  `bayesInverse_bias_and_mlbias_convergent_of_zero`), an arbitrary initial distribution $\mu_0$
  is explicitly assumed to satisfy the uniform initial relative-entropy bound
  `hk₀ : ∀ l : ℕ, 1 ≤ l → klDiv (μ₀ : Measure Θ) (bayesPosterior π₀ Γ y (G_seq l)) ≤ ENNReal.ofReal k₀`
  (which the paper's Lemma 2 proof implicitly carries over from Assumption 2). When initializing at
  the prior $\mu_0 = \pi_0$, `Papers.arxiv_2104_01945.exists_prior_init_klDiv_bound` discharges
  `hk₀` automatically from the $L^2(\pi_0)$ forward-model convergence hypothesis.

### 5. Lemma 1 Constants and Trajectory-Specific Envelope in Theorem 1 (`Section 4`, Theorem 1)

- **Source location**: `mlsvgd-preprint.tex`, lines 577–633
  (Assumption 6 and Theorem 1).
- **Note**: Theorem 1 refers to the uniform constants $b_1, b_2 > 0$ produced in Lemma 1
  (`Papers.arxiv_2104_01945.exists_bayesPosterior_uniform_bounds`), which depend only on the prior
  $\pi_0$, observation covariance $\Gamma$, data $y$, and forward-model hierarchy $G_\ell \to G$,
  and assumes the density envelope $\mu^{(\ell)}_{T_\ell}(\theta) \le b_3 \pi_0(\theta)$ along
  the MLSVGD integration-time schedule $(T_\ell)_{\ell \ge 1}$.
- **Resolution**: `Papers.arxiv_2104_01945.exists_bayesPosterior_uniform_bounds` establishes the
  existence of uniform Lemma 1 bounds $b_1, b_2 > 0$, and all five Theorem 1 theorems
  (`bayesInverse_mlsvgd_cost_complexity`, `bayesInverse_mlsvgd_cost_complexity_anchored`,
  `bayesInverse_mlsvgd_cost_complexity_prior_init`,
  `bayesInverse_mlsvgd_cost_complexity_of_b1_le_one`, and
  `bayesInverse_mlsvgd_cost_complexity_anchored_of_b1_le_one`) take $b_1, b_2$ satisfying those
  Lemma 1 bounds and require `IsSVGDEnvelopeBounded` **only along the specific MLSVGD time
  schedule** used in the proof (using the explicit prior-initialization bound
  `bayesPriorInitKLBound` in `bayesInverse_mlsvgd_cost_complexity_prior_init`).

### 6. Step Budget for Totality in Algorithm 1 (`Section 4.1`, Algorithm 1)

- **Source location**: `mlsvgd-preprint.tex`, lines 642–678
  (Algorithm 1 and Eq. (43)).
- **Note**: Algorithm 1 is a heuristic discrete algorithm using an unbounded post-check
  `Repeat ... Until` loop that executes at least one forward Euler SVGD step per level, computes
  the gradient-norm estimator $\hat{\mathbf{g}}^{(\ell)}_t$ from the update terms at the
  pre-update particles (Eq. (43)), advances $t \leftarrow t + \delta$, and terminates once
  $\hat{\mathbf{g}}^{(\ell)}_t \le \varepsilon$. Because Lean 4 requires total functions,
  `discreteMLSVGDLevelRun` takes an explicit step budget `maxSteps : ℕ`.
- **Resolution**: For every `1 ≤ maxSteps`, `discreteMLSVGDLevelRun` executes the post-check
  `Repeat ... Until` loop taking at least one Euler step per level (`1 ≤ res.2` in
  `discreteMLSVGDLevelRun_stopping_spec` and `L ≤ totalSteps` in `discreteMLSVGD_le_totalSteps`),
  and `discreteMLSVGDLevelRun_stabilizes` proves that once `maxSteps` exceeds a hitting time `k`
  with $\hat{\mathbf{g}}^{(\ell)}_k \le \varepsilon$, the returned ensemble and step count are
  independent of `maxSteps` and coincide with the unbounded loop.

## Source & Attribution

- **Title**: *Multilevel Stein variational gradient descent with applications to Bayesian inverse problems*
- **Author(s)**: Terrence Alsup, Luca Venturi, Benjamin Peherstorfer
- **Copyright**: Copyright © 2021 Terrence Alsup, Luca Venturi, Benjamin Peherstorfer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01945 (`arXiv:2104.01945`, staged version `arXiv:2104.01945v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The formalization covers all analytical definitions, standing assumptions, lemmas, propositions,
theorems, the discrete adaptive-stopping algorithm, and the partial differential equation forward
models from `arXiv:2104.01945v1`:

1. **Mean-Field and Discrete SVGD Preliminaries (Section 2, Section 3.1, Appendix A)**:
   - Scaled Hellinger metric $d_{\mathrm{H}}(\mu, \eta) = \sqrt{\frac{1}{2} H^2(\mu, \eta)}$,
     metric axioms, dominating-measure integral formula, and comparison
     $2\,d_{\mathrm{H}}(\mu, \eta)^2 \le \mathrm{KL}(\mu \parallel \eta)$.
   - $L^2(\mu)$ norm $\|f\|_{L^2(\mu)}$, SVGD velocity field, $N$-particle SVGD ordinary
     differential equation, forward Euler discretization, weak mean-field continuity PDE solved by
     empirical particle trajectories, single-level cost $c_L T$, and recursive multilevel SVGD
     measure hierarchy and cost $\sum_{\ell=1}^L c_\ell T_\ell$.
2. **Continuous Single-Level and Multilevel SVGD Cost Complexity (Sections 3.2–3.3, Appendix C)**:
   - Standing assumptions on geometric cost growth (`IsCostBounded`), target fidelity bias decay
     (`IsBiasConvergent`), exponential SVGD KL contraction (`IsSVGDContracting`), and
     consecutive-level bias decay (`IsMLBiasConvergent`, `IsMLBiasConvergentFromOne`).
   - Exact three-measure KL decomposition with remainder (`klDiv_triangle_with_remainder`,
     `klDiv_triangle_with_density_remainder`), high-fidelity truncation level
     `highFidelityLevel`, single-level cost complexity (`singleLevelSVGD_cost_complexity`,
     `singleLevelSVGD_cost_complexity_unconditional`), bounded-remainder MLSVGD cost complexity
     (`mlsvgd_cost_complexity`, `mlsvgd_cost_complexity_general_init`), and geometrically
     decaying-remainder MLSVGD cost complexity (`mlsvgd_cost_complexity_convergent_remainder`,
     `mlsvgd_cost_complexity_convergent_remainder_general_init`).
3. **Bayesian Inverse Problems (Section 4, Appendix B)**:
   - Gaussian-misfit Bayesian posteriors (`bayesNormalizing`, `bayesPosteriorDensity`,
     `bayesPosterior`, `bayesPosteriorProb`) with positive-definite noise covariance $\Gamma$,
     $L^2(\pi_0)$ forward-model convergence (`IsModelErrorConvergent`), and SVGD density envelope
     boundedness (`IsSVGDEnvelopeBounded`).
   - Uniform Lemma 1 bounds (`exists_bayesPosterior_uniform_bounds`), linear $L^2(\pi_0)$
     posterior KL stability (`klDiv_bayesPosterior_le_linear`,
     `klDiv_bayesPosterior_le_linear_eventually`), geometric bias decay
     (`bayesInverse_bias_and_mlbias_convergent`, `bayesInverse_bias_and_mlbias_convergent_of_zero`),
     uniform prior-initialization KL bound (`exists_prior_init_klDiv_bound`,
     `bayesPriorInitKLBound`), three-measure posterior remainder decay
     (`klRemainder_bayesPosterior_le`), and continuous MLSVGD cost complexity for Bayesian inverse
     problems (`bayesInverse_mlsvgd_cost_complexity`, `bayesInverse_mlsvgd_cost_complexity_anchored`,
     `bayesInverse_mlsvgd_cost_complexity_prior_init`, and `b₁ ≤ 1` specializations).
4. **Discrete Adaptive-Stopping MLSVGD Algorithm (Section 4.1, Algorithm 1)**:
   - Empirical gradient-norm estimator `svgdGradientNormEstimate`, single-level post-check
     `Repeat ... Until` loop `discreteMLSVGDLevelRun` with exact stopping specification
     (`discreteMLSVGDLevelRun_stopping_spec`) and step-budget stabilization
     (`discreteMLSVGDLevelRun_stabilizes`), and full multi-level algorithm `discreteMLSVGD` with
     cumulative step decomposition (`discreteMLSVGD_totalSteps`) and bounds
     (`discreteMLSVGD_le_totalSteps`, `discreteMLSVGD_totalSteps_le`).
5. **PDE Forward Models and Discretizations (Section 5, Appendix E)**:
   - 2D nonlinear reaction–diffusion PDE (`IsReactionDiffusionSolution`) with maximum-principle
     uniqueness, 5-point finite-difference discretization (`IsDiscreteReactionDiffusionSolution`)
     with summation-by-parts uniqueness, 12-point bilinear observation operator, Gaussian prior and
     kernel gradient, Euler–Bernoulli cantilever beam PDE (`IsEulerBernoulliSolution`) with
     uniqueness and uniform-load benchmark solution, smooth sigmoid stiffness parameterization
     (`smoothedBeamStiffness`), and 41-point observation map.
   - Empirical numerical benchmarks and simulation plots in Section 5 and Appendix E (runtime
     timings, MCMC reference comparisons, and ensemble error plots) are numerical experiments
     rather than mathematical theorems and are not formalized.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2104_01945.Preliminaries` | Sec. 2.1–2.2, Sec. 3.1, App. A | `dHell`, `l2Norm`, `svgdVelocityField`, `IsSVGDParticleODE`, `svgdEulerStep`, `IsWeakMeanFieldSVGD`, `isWeakMeanFieldSVGD_empirical_of_ODE`, `singleLevelCost`, `mlsvgdMeasure`, `mlsvgdCost` |
| `Papers.arxiv_2104_01945.CostComplexity` | Sec. 3.2–3.3, App. C | `IsCostBounded`, `IsBiasConvergent`, `IsSVGDContracting`, `IsMLBiasConvergent`, `klRemainder`, `klDiv_triangle_with_remainder`, `highFidelityLevel`, `singleLevelSVGD_cost_complexity`, `mlsvgd_cost_complexity`, `mlsvgd_cost_complexity_convergent_remainder` |
| `Papers.arxiv_2104_01945.BayesianInverse` | Sec. 4, App. B | `bayesPosterior`, `IsModelErrorConvergent`, `IsSVGDEnvelopeBounded`, `exists_bayesPosterior_uniform_bounds`, `klDiv_bayesPosterior_le_linear`, `bayesInverse_bias_and_mlbias_convergent`, `klRemainder_bayesPosterior_le`, `bayesInverse_mlsvgd_cost_complexity`, `bayesInverse_mlsvgd_cost_complexity_anchored`, `bayesInverse_mlsvgd_cost_complexity_prior_init` |
| `Papers.arxiv_2104_01945.DiscreteAlgorithm` | Sec. 4.1 (Alg. 1) | `svgdGradientNormEstimate`, `discreteMLSVGDLevelRun`, `discreteMLSVGDLevelRun_stopping_spec`, `discreteMLSVGDLevelRun_stabilizes`, `discreteMLSVGD`, `discreteMLSVGD_totalSteps`, `discreteMLSVGD_le_totalSteps` |
| `Papers.arxiv_2104_01945.PDEModels` | Sec. 5.1–5.2, App. E.3 | `IsReactionDiffusionSolution`, `unique_isReactionDiffusionSolution`, `IsDiscreteReactionDiffusionSolution`, `unique_isDiscreteReactionDiffusionSolution`, `diffusionObservationMap`, `gaussianKernel`, `hasGradientAt_gaussianKernel`, `IsEulerBernoulliSolution`, `unique_isEulerBernoulliSolution`, `smoothedBeamStiffness`, `beamObservationMap` |

## Reusable Library Extensions

- `PaperLib.InformationTheory.KullbackLeibler.ReferenceTriangle`: scaled Hellinger metric
  (`InformationTheory.hellingerMetric`), dominating-measure invariance, triangle inequality,
  Hellinger–KL comparison, three-measure relative-entropy decomposition
  (`InformationTheory.toReal_klDiv_eq_add_integral_llr_sub`,
  `InformationTheory.toReal_klDiv_withDensity_eq_add_integral`), and a concrete three-point
  witness (`InformationTheory.exists_finThree_klDiv_triangle_remainder_ne_zero`).
- `PaperLib.Statistics.Bayesian.CovariantInverse`: finite-dimensional covariant Gaussian-misfit
  Bayesian posteriors (`ProbabilityTheory.covMisfitPotential`, `ProbabilityTheory.covPosterior`),
  spectral precision operator-norm bounds (`ProbabilityTheory.norm_inv_toEuclideanLin_le`),
  quantitative $L^2(\pi_0)$ posterior KL stability
  (`ProbabilityTheory.klDiv_covPosterior_le_of_bounds`), uniform approximation convergence rates
  (`ProbabilityTheory.exists_klDiv_covPosterior_le_of_tendsto`), prior-to-posterior relative
  entropy (`ProbabilityTheory.klDiv_covPosterior_prior_eq`), and a non-diagonal $2 \times 2$
  Gaussian witness (`ProbabilityTheory.exists_covPosterior_klDiv_rate_witness`).

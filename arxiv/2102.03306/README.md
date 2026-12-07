# Differential Equations, Splines and Gaussian Processes (`arXiv:2102.03306`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lars Lau Raket, *"Differential equations, splines and Gaussian processes"* (`arXiv:2102.03306`, 2021; staged `SOURCE_LICENSE.txt` records `arXiv:2102.03306` without a version suffix), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records statement discrepancies identified in Lars Lau Raket, *"Differential equations, splines and Gaussian processes"* (`arXiv:2102.03306`, `1note.tex`; staged `SOURCE_LICENSE.txt` records `arXiv:2102.03306` without a version suffix), together with their formalized counterexamples and repairs in `namespace Papers.arxiv_2102_03306`.

### 1. Section 2.2 & Example 2.6: Homogeneous Neumann Boundary Condition Display (`1note.tex:225, 252-255`)

- **Source location**: Section 2.2, p. 4 (`1note.tex:225`) and Example 2.6 (`1note.tex:252-255`).
- **Source statement**: Line 225 displays homogeneous Neumann boundary conditions as $f'(0) = f'(1)$ (omitting $= 0$), whereas line 229 displays higher-order Neumann boundary conditions as $f^{(k)}(0) = f^{(k)}(1) = 0$ and Exercise 1 (`1note.tex:885`) writes $f'(0) = f'(1) = 0$. Example 2.6 states that under homogeneous Neumann boundary conditions, $\ker(-\partial_t^2)$ consists of all constant functions and adding $f(0) = 0$ makes the kernel trivial.
- **Discrepancy and counterexample**: Because every affine function $f(t) = a t + b \in \ker(-\partial_t^2)$ has constant derivative $f'(t) = a$, the equal-derivative condition $f'(0) = f'(1)$ alone holds for all affine functions. In particular, $f(t) = t$ satisfies $f \in \mathcal{C}^2$, $-\partial_t^2 f = 0$, $f'(0) = f'(1) = 1$, and $f(0) = 0$, yet $f(1) = 1 \neq 0$ (`equalEndpointDeriv_counterexample` in `Papers/arxiv_2102_03306/PoissonGreen.lean`).
- **Formalization**: Under the standard homogeneous Neumann condition $f'(0) = 0 \land f'(1) = 0$ (`SatisfiesHomogeneousNeumann`, matching `1note.tex:229, 885`), $\ker(-\partial_t^2)$ consists of all constant functions (`laplaceOp_eq_zero_and_neumann_iff_const`) and adding $f(0) = 0$ makes the kernel trivial (`eq_zero_of_laplaceOp_eq_zero_of_neumann_and_zero`).

### 2. Example 2.8: Factor of $2$ in the Twice-Integrated-by-Parts Display for $\frac{1}{2} a_0$ (`1note.tex:333-336`)

- **Source location**: Section 2.3, Example 2.8 (*Constant term*), p. 6 (`1note.tex:333-336`).
- **Source statement**: For $a_0 = 2 \int_0^1 f(s)\,\mathrm{d}s$, the display equates $\frac{1}{2} a_0 = \int_0^1 f(s)\,\mathrm{d}s$ to
  $$f(1)(2 + c_1) - f(0) c_1 - f'(1)(1 + c_1 + c_0) + f'(0) c_0 - \int_0^1 (s^2 + c_1 s + c_0) h(s)\,\mathrm{d}s.$$
- **Discrepancy and counterexample**: Because $(s^2 + c_1 s + c_0)'' = 2$, integrating by parts twice yields $2 \int_0^1 f(s)\,\mathrm{d}s = a_0$ rather than $\frac{1}{2} a_0 = \int_0^1 f(s)\,\mathrm{d}s$. For the constant function $f(s) = 1$ with $c_1 = c_0 = 0$ ($h = -f'' = 0$), $\int_0^1 f(s)\,\mathrm{d}s = 1$, whereas the unhalved right-hand side evaluates to $2 \neq 1$ (`example2_8_unhalved_ibp_counterexample` in `Papers/arxiv_2102_03306/FourierGreen.lean`).
- **Formalization**: The unhalved right-hand side equals $a_0 = 2 \int_0^1 f(s)\,\mathrm{d}s$ (`fourierCoeffA_zero_ibp`), and multiplying by $\frac{1}{2}$ gives the exact identity for $\frac{1}{2} a_0 = \int_0^1 f(s)\,\mathrm{d}s$ (`half_fourierCoeffA_zero_ibp`).

### 3. Example 2.9: Minimum vs. Maximum in the Closed Form of the Cosine Series $c(s, t)$ (`1note.tex:368-375`)

- **Source location**: Section 2.3, Example 2.9 (*Cosine series*), p. 7 (`1note.tex:368-375`).
- **Source statement**: Summing $c(s, t) = \sum_{i=1}^\infty \frac{1}{2 i^2 \pi^2} \cos(2 i \pi s)\cos(2 i \pi t)$ via Eq. (15) (`1note.tex:364`, $\sum_{i=1}^\infty \frac{1}{4 i^2 \pi^2}\cos(2 i \pi u) = \frac{1}{4}(u(u - 1) + 1/6)$ for $u \in [0, 1]$), line 368 writes
  $$c(s, t) = \frac{1}{12} + \frac{1}{2}(s^2 + t^2 - s \wedge t) - \frac{1}{2}\mathbf{1}_{[1, 2]}(s + t)(s + t - 1).$$
- **Discrepancy and counterexample**: In the sum $\frac{1}{4}\big(|s - t|(|s - t| - 1) + (s + t)(s + t - 1) + \frac{1}{3}\big)$, the linear terms combine as $-\frac{1}{4}(|s - t| + s + t) = -\frac{1}{2}\max(s, t) = -\frac{1}{2}(s \vee t)$ rather than $-\frac{1}{2}\min(s, t) = -\frac{1}{2}(s \wedge t)$. At $(s, t) = (0, 1/2)$, $c(0, 1/2) = \sum_{i=1}^\infty \frac{1}{2 i^2 \pi^2}\cos(i \pi) = -\frac{1}{24}$, whereas the literal formula with $s \wedge t = \min(0, 1/2) = 0$ evaluates to $\frac{1}{12} + \frac{1}{8} = \frac{5}{24} \neq -\frac{1}{24}$ (`cosineGreenSeries_zero_half` and `cosineGreenPaperFormula_zero_half_ne` in `Papers/arxiv_2102_03306/FourierGreen.lean`).
- **Formalization**: Replacing $s \wedge t = \min(s, t)$ by $s \vee t = \max(s, t)$ (`cosineGreenClosedForm`) gives the exact closed-form identity $c(s, t) = \frac{1}{12} + \frac{1}{2}(s^2 + t^2 - \max(s, t)) - \frac{1}{2}\mathbf{1}_{[1, 2]}(s + t)(s + t - 1)$ on $[0, 1]^2$ (`cosineGreenSeries_eq_closedForm` and `cosineGreenClosedForm_piecewise`).

### 4. Example 2.12: Missing Factor of $2$ and $t$-Dependence in the Diagonal Compensating Kernel (`1note.tex:448-456`)

- **Source location**: Section 2.4, Example 2.12 (*Linear combinations of coefficients*), p. 8 (`1note.tex:448-456`).
- **Source statement**: For a linear constraint $\sum_{i=1}^\infty c_i a_i = 0$ on the cosine Fourier coefficients $a_i$ of $f$, line 448 defines the diagonal compensating kernel $\mathcal{G}_c(s, t) = \sum_{i=1}^\infty c_i \frac{1}{2 i^2 \pi^2}\cos(2 i \pi s)\cos(2 i \pi t)$, line 451 states $-\partial_t^2 \mathcal{G}_c(s, t) = \sum_{i=1}^\infty c_i \cos(2 i \pi s)\cos(2 i \pi t)$, and line 455 claims $\int_0^1 (-\partial_t^2 \mathcal{G}_c(s, t)) s_f(s)\,\mathrm{d}s = \frac{1}{2}\sum_{i=1}^\infty c_i a_i = 0$.
- **Discrepancy and counterexample**: First, since $-\partial_t^2 \cos(2 i \pi t) = 4 i^2 \pi^2 \cos(2 i \pi t)$, differentiating $\mathcal{G}_c$ produces a factor of $2$, namely $-\partial_t^2 \mathcal{G}_c(s, t) = \sum_{i=1}^\infty 2 c_i \cos(2 i \pi s)\cos(2 i \pi t)$ (`laplaceOp_diagCompensatingKernel` under $\sum_{i=1}^\infty |c_i| < \infty$). Second, integrating against $f(s)$ over $s \in [0, 1]$ retains the factor $\cos(2 i \pi t)$ inside the sum: the true Laplacian integral equals $\sum_{i=1}^\infty c_i a_i \cos(2 i \pi t)$ (`integral_laplaceOp_diagCompensatingKernel_mul`) and the unscaled line-451 kernel integral equals $\frac{1}{2}\sum_{i=1}^\infty c_i a_i \cos(2 i \pi t)$ (`integral_paperDiagCompensatingOp_mul`). For $c_1 = 1$, $c_2 = -1$ ($c_i = 0$ for $i \ge 3$), and $f(s) = \cos(2\pi s) + \cos(4\pi s)$ (so $a_1 = a_2 = 1$ and $\sum_{i=1}^\infty c_i a_i = 0$), evaluating at $t = 1/2$ gives $-2 \neq 0$ for the true $-\partial_t^2 \mathcal{G}_c$ integral and $-1 \neq 0$ for the unscaled line-451 expression (`example2_12_diagonal_counterexample` in `Papers/arxiv_2102_03306/FourierGreen.lean`).
- **Formalization**: The diagonal compensating integral vanishes at $t = 0$ and $t = 1$ where $\cos(2 i \pi t) = 1$ (`example2_12_diagonal_vanishes_at_zero`), while a separable rank-one compensating kernel $\mathcal{G}_{\mathrm{sep}}(s, t) = \big(\sum_{i=1}^\infty \frac{c_i}{2 i^2 \pi^2}\cos(2 i \pi s)\big) g(t)$ (`rankOneCompensatingKernel`) satisfies $\int_0^1 (-\partial_s^2 \mathcal{G}_{\mathrm{sep}}(s, t)) f(s)\,\mathrm{d}s = 0$ for all $t \in \mathbb{R}$ whenever $\sum_{i=1}^\infty |c_i| < \infty$ and $\sum_{i=1}^\infty c_i a_i = 0$ (`example2_12_rankOneCompensatingKernel_vanishes`).

### 5. Example 2.13: Derivative Periodicity Condition for the Balanced Periodic Green's Function (`1note.tex:463-483`)

- **Source location**: Section 2.5, Example 2.13 (*Balanced, periodic functions*, `1note.tex:463-483`), p. 9.
- **Source statement**: Lines 464–468 specify $\mathscr{H}$ as the subspace of $f \in \mathcal{C}^2([0, 1])$ satisfying $\int_0^1 f(t)\,\mathrm{d}t = 0$ and endpoint periodicity $f(0) = f(1)$, without requiring $f'(0) = f'(1)$, and assert that $\mathcal{G}(s, t) = \frac{1}{2}|s - t|^2 - \frac{1}{2}|s - t| + \frac{1}{12}$ (`balancedPeriodicGreen`) is the Green's function for $-\partial_t^2$ on $\mathscr{H}$.
- **Discrepancy and counterexample**: Integrating $\mathcal{G}(s, t)(-f''(t))$ by parts twice on $[0, 1]$ leaves a boundary term proportional to $f'(1) - f'(0)$. In particular, $f(t) = t^2 - t + \frac{1}{6}$ satisfies $f \in \mathcal{C}^2$, $\int_0^1 f(t)\,\mathrm{d}t = 0$, and $f(0) = f(1) = \frac{1}{6}$, yet $-\partial_t^2 f(t) = -2$ and $\int_0^1 \mathcal{G}(0, t)(-2)\,\mathrm{d}t = 0 \neq \frac{1}{6} = f(0)$ (`balancedPeriodicGreen_requires_equalEndpointDeriv_counterexample` in `Papers/arxiv_2102_03306/ExamplesGreen.lean`).
- **Formalization**: Adding derivative periodicity $f'(0) = f'(1)$ (`SatisfiesEqualEndpointDeriv`) eliminates the boundary term and makes `balancedPeriodicGreen` a Green's function for $-\partial_t^2$ on $\{f \in \mathcal{C}^2 : \int_0^1 f = 0,\, f(0) = f(1),\, f'(0) = f'(1)\}$ (`isGreenFunctionOn_balancedPeriodicGreen` in `Papers/arxiv_2102_03306/ExamplesGreen.lean`).

## Source & Attribution

- **Title**: *Differential equations, splines and Gaussian processes*
- **Author(s)**: Lars Lau Raket
- **Copyright**: Copyright © 2021 Lars Lau Raket (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03306 (`arXiv:2102.03306v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, numbered example, equation, and exercise from `arXiv:2102.03306` (`1note.tex`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` carriers (`MemLp`, `ContDiff ℝ`, `iteratedDeriv`, `deriv`, `intervalIntegral`, `Submodule ℝ`, `HasSum`/`tsum`, `Matrix`, `Matrix.PosSemidef`/`Matrix.PosDef`, and `ProbabilityTheory.IsPreBrownianReal`). Five minor statement discrepancies in `1note.tex` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2102_03306/Defs.lean`: Core definitions inside `namespace Papers.arxiv_2102_03306`, including the 1D Laplace operator `laplaceOp` ($-\partial_t^2 f = -f''$), `doubleIntegralSolution`, the integral operator `greenIntegralOp`, the integral Green's function predicate `IsGreenFunctionOn`, boundary-condition and symmetry predicates, all explicit Green's function kernels (`indicatorKernel`, `affineGreenCandidate`, `dirichletGreen`, `mixedGreen`, `balancedPeriodicGreen`, `oddGreen`, `mixedZeroMeanGreen`, `dirichletZeroMeanGreen`, `polyMotionGreen`, `polyBridgeGreen`, `cubicBridgeGreen`), Fourier basis functions and infinite series (`fourierCosBasis`, `fourierSinBasis`, `fourierCoeffA`, `fourierCoeffB`, `cosineGreenSeries`, `cosineGreenClosedForm`, `cosineGreenPaperFormula`, `fourierGreenSeries`, `dirichletFourierGreenSeries`, `sineGreenSeries`), smoothing spline functionals and matrices (`classicalSplineObjective`, `dataFidelity`, `roughnessPenalty`, `negLogLikelihood`, `penalizedLogLikelihood`, `greenMatrix`, `greenCrossMatrix`, `greenEvalVec`, `smoothingSplineCoeffs`, `smoothingSplineEstimator`), and Gaussian process conditioning operators (`schurCondMean`, `schurCondCov`, `mapEstimator`, `finiteDiffDerivKernel`, `neumannCondCovMatrix`).
- `Papers/arxiv_2102_03306/PoissonGreen.lean`: Section 2.1 (Poisson equation $-\partial_t^2 f = h$, double-integral solution for $h \in L^2([0, 1])$ in `laplaceOp_doubleIntegralSolution`, indicator step kernel Examples 2.1–2.2, affine kernel characterization of $-\partial_t^2$ on $\mathcal{C}^2$ in Example 2.3, and twice-integrated-by-parts identity plus symmetry characterization for the piecewise-affine candidate in Example 2.4), Section 2.2 (homogeneous Dirichlet Green's function $\min(s, t) - s t$ in Example 2.5, homogeneous Neumann kernel with counterexample and repair in Example 2.6, and mixed Dirichlet-Neumann Green's function $\min(s, t)$ in Example 2.7), and Section 5 Exercises 1–4.
- `Papers/arxiv_2102_03306/FourierGreen.lean`: Section 2.3 (action of $-\partial_t^2$ on the Fourier basis, $L^2([0, 1])$ orthogonality relations, Poisson Fourier coefficient formulas, Example 2.8 constant-coefficient integration by parts with counterexample and repair, and Example 2.9 closed-form summation of the cosine Green's series via `hasSum_one_div_nat_pow_mul_cos` with counterexample and repair), Section 2.4 (Example 2.10 Dirichlet Fourier series summation to $\min(s, t) - s t$, Example 2.11 zero-coefficient modes via `fourierCoeffA_laplaceOp` and `fourierCoeffB_laplaceOp`, and Example 2.12 infinite-series diagonal and rank-one compensating kernels `diagCompensatingKernel` and `rankOneCompensatingKernel` with counterexample and repairs), and Section 5 Exercise 6 (`exercise6_fourierSeries_dirichlet_iff`, `exercise6_dirichlet_fourierCoeffA_iff`).
- `Papers/arxiv_2102_03306/ExamplesGreen.lean`: Section 2.5 (Example 2.13 balanced periodic Green's function $\frac{1}{2}|s - t|^2 - \frac{1}{2}|s - t| + \frac{1}{12}$ with counterexample showing $f'(0) = f'(1)$ is needed and adjusted formulation, Example 2.14 reflection-odd Green's function, Example 2.15 mixed-boundary zero-integral Green's function $\min(s, t) - \frac{3}{4}(s^2 - 2s)(t^2 - 2t)$, Example 2.16 Dirichlet zero-integral Green's function $\min(s, t) - s t - 3(1 - s)s(1 - t)t$, Example 2.17 second-order polynomial motion Green's function $\frac{3}{4}(s - 2)s(t - 2)t$ on $\ker(\partial_t^3)$ with mixed boundary conditions, and Example 2.18 second-order polynomial bridge Green's function $3s(1 - s)t(1 - t)$ on $\ker(\partial_t^3)$ with homogeneous Dirichlet conditions) and Section 5 Exercise 5 (cubic polynomial bridge Green's function on $\ker(\partial_t^4)$ with homogeneous Dirichlet conditions).
- `Papers/arxiv_2102_03306/SplinesGaussian.lean`: Section 1 (interpolation dominance for smoothing splines), Section 3 (Gâteaux derivatives of the roughness penalty and data fidelity terms in Example 3.1, weak Euler–Lagrange stationarity theorem `smoothingSplineEstimator_eulerLagrange_stationary` linking `IsGreenFunctionOn` to `smoothingSplineEstimator`, linear system $(G + \lambda I_m)\boldsymbol{c} = \boldsymbol{y}$, positive semidefiniteness of `greenMatrix` for `mixedGreen`, `dirichletGreen`, `polyMotionGreen`, and `polyBridgeGreen`, positive definiteness of $G + \lambda I_m$ for $\lambda > 0$, and explicit Green's matrix smoothing spline estimator), Section 4 (Brownian motion zero-mean and covariance $\min(s, t)$ on `ProbabilityTheory.IsPreBrownianReal`, Example 4.1 Brownian bridge conditioning, Section 4.2 equivalence of the Bayesian Gaussian process MAP estimator with the smoothing spline estimator when $\lambda = \tau^{-2}$, and Section 4.3 Examples 4.2–4.4 finite-difference Neumann conditioning), and Section 5 Exercises 7–13 (including boundary derivatives for Exercise 9, kernel symmetry for Exercise 10, and the Brownian motion kernel decomposition for Exercise 13).

## Source Correspondence

All Lean declarations reside in `namespace Papers.arxiv_2102_03306`, corresponding 1:1 to every compiled example, equation, and exercise of `1note.tex`.

### Compiled Equations (`Eq. (1)`–`Eq. (27)`)

- **Eq. (1)–Eq. (2)** (`1note.tex:105-115`): `classicalSplineObjective`, `dataFidelity`, `roughnessPenalty`, `classicalSplineObjective_le_of_interpolates`
- **Eq. (3)** (`1note.tex:120-126`): `laplaceOp`, `doubleIntegralSolution`, `laplaceOp_doubleIntegralSolution`, `laplaceOp_doubleIntegralSolution_of_continuous`
- **Eq. (4)–Eq. (5)** (`1note.tex:135-141`): `greenIntegralOp`, `IsGreenFunctionOn`, `IsGreenFunctionOn.integral_mul_laplaceOp_eq`, `IsGreenFunctionOn.greenIntegralOp_laplaceOp_eq`
- **Eq. (6)** (`1note.tex:162`): `indicatorKernel`, `integral_indicatorKernel_mul_deriv`, `integral_indicatorKernel_left_mul_deriv`
- **Eq. (7)** (`1note.tex:211`): `affineGreenCandidate`, `integral_affineGreenCandidate_mul_laplaceOp`, `affineGreenCandidate_symm_imp_affine`
- **Eq. (8)** (`1note.tex:245`): `dirichletGreen`, `isGreenFunctionOn_dirichletGreen`
- **Eq. (9)** (`1note.tex:267`): `mixedGreen`, `isGreenFunctionOn_mixedGreen`
- **Eq. (10)–Eq. (11)** (`1note.tex:279-290`): `fourierCosBasis`, `fourierSinBasis`, `fourierCoeffA`, `fourierCoeffB`, `laplaceOp_fourierCosBasis`, `laplaceOp_fourierSinBasis`
- **Eq. (12)** (`1note.tex:317`): `fourier_poisson_coeff_cos`, `fourier_poisson_coeff_sin`, `fourierCoeffA_laplaceOp`, `fourierCoeffB_laplaceOp`
- **Eq. (13)** (`1note.tex:327`): `fourierCoeffA_zero_ibp`, `half_fourierCoeffA_zero_ibp`, `fourierGreenSeries`
- **Eq. (14)–Eq. (16)** (`1note.tex:353-369`): `fourierCosBasis_mul_self`, `hasSum_fourierCosBasis_div_four_sq_pi_sq`, `cosineGreenSeries`, `cosineGreenClosedForm`, `cosineGreenSeries_eq_closedForm`, `cosineGreenClosedForm_piecewise`
- **Eq. (17)** (`1note.tex:405`): `fourierSinBasis_mul_self`, `fourierCosBasis_mul_add_fourierSinBasis_mul`
- **Eq. (18)** (`1note.tex:470`): `balancedPeriodicGreen`, `fourierGreenSeries_eq_balancedPeriodicGreen`, `isGreenFunctionOn_balancedPeriodicGreen`
- **Eq. (19)** (`1note.tex:533`): `dirichletZeroMeanGreen`, `isGreenFunctionOn_dirichletZeroMeanGreen`
- **Eq. (20)–Eq. (22)** (`1note.tex:617-633`): `negLogLikelihood`, `penalizedLogLikelihood`, `negLogLikelihood_penalizedLogLikelihood_rel`, `penalizedLogLikelihood_le_of_interpolates`
- **Eq. (23)–Eq. (24)** (`1note.tex:640-657`): `hasDerivAt_roughnessPenalty`, `roughness_gateaux_ibp`, `roughness_gateaux_ibp_laplaceOp`, `hasDerivAt_dataFidelity`, `hasDerivAt_penalizedLogLikelihood_of_dirichlet`
- **Eq. (25)–Eq. (26)** (`1note.tex:684-715`): `greenMatrix`, `coef_stationarity_iff_system`, `coef_system_iff_matrix_eq`, `smoothingSplineCoeffs_unique_sol`, `smoothingSplineEstimator`, `smoothingSplineEstimator_eulerLagrange_stationary`
- **Eq. (27)** (`1note.tex:819`): `mapEstimator`, `schurCondMean_eq_mapEstimator`, `mapEstimator_eq_smoothingSplineEstimator`

### Compiled Examples (`Example 2.1`–`Example 4.4`)

- **Example 2.1** (`1note.tex:144-154`): `indicatorKernel`, `integral_indicatorKernel_mul_deriv`, `neg_integral_indicatorKernel_mul_deriv_of_eq_zero`
- **Example 2.2** (`1note.tex:171-174`): `integral_indicatorKernel_left_mul_deriv`, `integral_indicatorKernel_left_mul_deriv_of_eq_zero`
- **Example 2.3** (`1note.tex:182-193`): `laplaceOp_eq_zero_iff_affine`, `laplaceOp_not_injective_on_contDiff_two`
- **Example 2.4** (`1note.tex:197-216`): `affineGreenCandidate`, `integral_affineGreenCandidate_mul_laplaceOp`, `affineGreenCandidate_zero_right`, `affineGreenCandidate_one_right`, `affineGreenCandidate_symm_imp_affine`
- **Example 2.5** (`1note.tex:233-250`): `homogeneousDirichletSubspace`, `eq_zero_of_laplaceOp_eq_zero_of_dirichlet`, `affineGreenCandidate_eq_dirichletGreen`, `isGreenFunctionOn_dirichletGreen`
- **Example 2.6** (`1note.tex:252-255`): `homogeneousNeumannSubspace`, `laplaceOp_eq_zero_and_neumann_iff_const`, `eq_zero_of_laplaceOp_eq_zero_of_neumann_and_zero`, `equalEndpointDeriv_counterexample`
- **Example 2.7** (`1note.tex:257-272`): `eq_zero_of_laplaceOp_eq_zero_of_mixedBoundary`, `affineGreenCandidate_eq_mixedGreen`, `isGreenFunctionOn_mixedGreen`
- **Example 2.8** (`1note.tex:321-344`): `fourierCoeffA_zero_ibp`, `half_fourierCoeffA_zero_ibp`, `example2_8_unhalved_ibp_counterexample`
- **Example 2.9** (`1note.tex:347-380`): `cosineGreenSeries_eq_closedForm`, `cosineGreenClosedForm_piecewise`, `cosineGreenSeries_zero_half`, `cosineGreenPaperFormula_zero_half_ne`
- **Example 2.10** (`1note.tex:387-425`): `fourierSeries_eq_of_dirichlet`, `dirichletFourierGreen_algebraic_eq`, `dirichletFourierGreenSeries_eq_dirichletGreen`
- **Example 2.11** (`1note.tex:427-434`): `fourierCoeffA_laplaceOp`, `fourierCoeffB_laplaceOp`, `example2_11_zero_cosine_mode`, `example2_11_zero_cosine_mode_of_periodic`
- **Example 2.12** (`1note.tex:437-459`): `diagCompensatingKernel`, `laplaceOp_diagCompensatingKernel`, `integral_laplaceOp_diagCompensatingKernel_mul`, `integral_paperDiagCompensatingOp_mul`, `example2_12_diagonal_counterexample`, `example2_12_diagonal_vanishes_at_zero`, `rankOneCompensatingKernel`, `example2_12_rankOneCompensatingKernel_vanishes`
- **Example 2.13** (`1note.tex:463-483`): `laplaceOp_eq_zero_and_zeroIntegral_iff`, `eq_zero_of_laplaceOp_eq_zero_of_zeroIntegral_and_periodic`, `fourierGreenSeries_eq_balancedPeriodicGreen`, `isGreenFunctionOn_balancedPeriodicGreen`, `balancedPeriodicGreen_requires_equalEndpointDeriv_counterexample`
- **Example 2.14** (`1note.tex:485-501`): `isOddAboutHalf_endpoint_tfae`, `hasZeroIntegralOnUnit_of_isOddAboutHalf`, `oddGreen_eq_half_sub_dirichletGreen`, `sineGreenSeries_eq_oddGreen`, `isGreenFunctionOn_oddGreen`
- **Example 2.15** (`1note.tex:503-528`): `integral_mixedGreen`, `integral_mixedZeroMeanGreen`, `isGreenFunctionOn_mixedZeroMeanGreen`
- **Example 2.16** (`1note.tex:531-557`): `integral_dirichletGreen`, `integral_dirichletZeroMeanGreen`, `isGreenFunctionOn_dirichletZeroMeanGreen`
- **Example 2.17** (`1note.tex:560-582`): `eq_quadratic_on_unit_of_iteratedDeriv_three_eq_zero`, `quadratic_satisfiesMixedBoundary_iff`, `integral_polyMotionGreen`, `isGreenFunctionOn_polyMotionGreen`
- **Example 2.18** (`1note.tex:584-610`): `eq_quadratic_on_unit_of_iteratedDeriv_three_eq_zero`, `quadratic_satisfiesHomogeneousDirichlet_iff`, `integral_polyBridgeGreen`, `isGreenFunctionOn_polyBridgeGreen`
- **Example 3.1** (`1note.tex:645-657`): `hasDerivAt_roughnessPenalty`, `roughness_gateaux_ibp`, `roughness_gateaux_ibp_laplaceOp`, `roughness_gateaux_of_dirichlet`, `roughness_gateaux_of_mixed`
- **Example 4.1** (`1note.tex:752-786`): `brownian_threePoint_greenMatrix`, `brownianBridge_schurCondMean`, `brownianBridge_schurCondCov`
- **Example 4.2** (`1note.tex:827-852`): `finiteDiffDerivKernel`, `neumannCondCovMatrix`, `example4_2_schurCondCov_eq_neumannCondCovMatrix`
- **Example 4.3** (`1note.tex:854-857`): `example4_3_finiteDiffDerivKernel_mixedGreen`, `example4_3_neumannCondCovMatrix_mixedGreen`
- **Example 4.4** (`1note.tex:860-874`): `example4_4_finiteDiffDerivKernel_dirichletGreen`, `example4_4_dirichletGreen_denom`, `example4_4_neumannCondCovMatrix_dirichletGreen`, `example4_4_neumannCondCovMatrix_tendsto`

### Exercises (`Exercise 1`–`Exercise 13`, Section 5, `1note.tex:879-918`)

- **Exercise 1** (`1note.tex:881-887`): `exercise1_dirichlet_unit_laplaceOp_witness`, `exercise1_dirichlet_has_unit_laplaceOp`, `exercise1_mixed_unit_laplaceOp_witness`, `exercise1_mixed_has_unit_laplaceOp`, `exercise1_neumann_no_unit_laplaceOp`, `exercise1_H3_no_unit_laplaceOp`
- **Exercise 2** (`1note.tex:889-893`): `zeroIntegralSubspace`, `mem_zeroIntegralSubspace_iff`
- **Exercise 3** (`1note.tex:894-898`): `periodicEndpointsSubspace`, `mem_periodicEndpointsSubspace_iff`
- **Exercise 4** (`1note.tex:899-907`): `isSymmetricAboutHalf_iff_Icc_half`, `isOddAboutHalf_iff_Icc_half`, `symmetricAboutHalfSubspace`, `oddAboutHalfSubspace`
- **Exercise 5** (`1note.tex:908`): `eq_cubic_on_unit_of_iteratedDeriv_four_eq_zero`, `cubic_satisfiesHomogeneousDirichlet_iff`, `isGreenFunctionOn_cubicBridgeGreen`
- **Exercise 6** (`1note.tex:909`): `exercise6_fourierSeries_dirichlet_iff`, `exercise6_dirichlet_fourierCoeffA_iff`
- **Exercise 7** (`1note.tex:910`): `exercise7_tiedDownBrownian_mean`, `exercise7_tiedDownBrownian_cov`
- **Exercise 8** (`1note.tex:911`): `exercise8_backwardBrownian_cov_kernel`, `exercise8_backwardBrownian_cov`
- **Exercise 9** (`1note.tex:912`): `exercise9_indepForwardBackward_cov_kernel`, `exercise9_indepForwardBackward_boundary`, `exercise9_indepForwardBackward_boundary_deriv`, `exercise9_indepForwardBackward_cov`
- **Exercise 10** (`1note.tex:913`): `exercise10_coupledForwardBackward_symm`, `exercise10_coupledForwardBackward_cov_symm`, `exercise10_coupledForwardBackward_cov`
- **Exercise 11** (`1note.tex:915`): `exercise11_posteriorQuadratic_nonneg`, `exercise11_posteriorDensity_le_at_mean`
- **Exercise 12** (`1note.tex:916`): `exercise12_brownian_cov_future_increment_zero`, `exercise12_brownian_indepFun_future_increments`
- **Exercise 13** (`1note.tex:917`): `exercise13_mixedGreen_decomp`, `exercise13_polyMotionGreen_cov`

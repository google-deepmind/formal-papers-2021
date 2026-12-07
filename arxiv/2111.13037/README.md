# Learning Dynamical Systems from Data: A Simple Cross-Validation Perspective, Part III: Irregularly-Sampled Time Series

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2111.13037v2` (`submitted2.tex`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

Three kernel formulas in the compiled source (`submitted2.tex`, `arXiv:2111.13037v2`), together with the five-term composite kernel from Section 3, Equation (7) of the earlier v1 preprint (preserved for backward compatibility), fail positive semidefiniteness as printed. Each formula is formalized verbatim, refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and accompanied by a sharp positive-semidefinite repair in `Papers/arxiv_2111_13037/KernelFamilies.lean` and `Papers/arxiv_2111_13037/ExperimentalKernel.lean`:

1. **Appendix 5.1, Example (6) (`submitted2.tex`, `arXiv:2111.13037v2`) — Printed triangular kernel with squared distance:**
   - **Printed statement:** $K(x, y) = \max\{0, 1 - \|x - y\|_2^2 / \sigma\}$ with $\sigma > 0$ on a compact domain $\mathcal{X} \subset \mathbb{R}^n$ is listed as a reproducing (positive-semidefinite) kernel.
   - **Issue & disproof:** Squaring the Euclidean distance inside the truncated linear cutoff destroys positive semidefiniteness even in dimension $1$: for any $\sigma > 0$, on $[0, \sqrt{\sigma}] \subset \mathbb{R}$ the nodes $(0, \frac{1}{2}\sqrt{\sigma}, \sqrt{\sigma})$ with weights $(3, -4, 3)$ yield quadratic form $3^2(1) + (-4)^2(1) + 3^2(1) + 2(3)(-4)(3/4) + 2(-4)(3)(3/4) + 2(3)(3)(0) = 34 - 36 = -2 < 0$. Formalized in `Papers.arxiv_2111_13037.triangularKernel` and disproved in `Papers.arxiv_2111_13037.not_posSemidef_triangularKernel_Icc`, `Papers.arxiv_2111_13037.not_posSemidef_triangularKernel_real`, and `Papers.arxiv_2111_13037.not_posSemidef_triangularKernel_euclid`.
   - **Adjusted formulation:** Replacing $\|x - y\|_2^2$ by $\|x - y\|_2$ in 1D gives the standard tent (Bartlett) kernel $K_{\mathrm{tent}}(x, y) = \max\{0, 1 - |x - y| / \sigma\}$, proved positive semidefinite for all $\sigma > 0$ in `Papers.arxiv_2111_13037.posSemidef_tentKernel_real`.

2. **Appendix 5.1, Example (7) (`submitted2.tex`, `arXiv:2111.13037v2`) — Radial locally periodic kernel in dimension $n \ge 2$:**
   - **Printed statement:** $K(x, y) = \sigma^2 \exp(-2 \sin^2(\pi \|x - y\|_2 / p) / \ell^2) \exp(-\|x - y\|_2^2 / (2 \ell^2))$ with $\sigma, \ell, p > 0$ is listed as a reproducing kernel on $\mathcal{X} \subset \mathbb{R}^n$.
   - **Issue & disproof:** While positive semidefinite in dimension $1$ (`Papers.arxiv_2111_13037.posSemidef_locallyPeriodicKernel_real` and `posSemidef_locallyPeriodicKernel_euclid1`), substituting the Euclidean norm $\|x - y\|_2$ into the periodic factor fails positive semidefiniteness in dimension $2$: at $\sigma = 1, \ell = 1, p = 12/100$, the four vertices $(0, 0), (5/100, 0), (0, 12/100), (5/100, 12/100) \in [0, 1]^2$ with weights $(1, 1, -1, -1)$ produce a strictly negative quadratic form (using the $5$-$12$-$13$ right triangle). Formalized in `Papers.arxiv_2111_13037.locallyPeriodicKernel` and disproved in `Papers.arxiv_2111_13037.not_posSemidef_locallyPeriodicKernel_unitSquare` and `Papers.arxiv_2111_13037.not_posSemidef_locallyPeriodicKernel_euclid2`.
   - **Adjusted formulation:** Taking the coordinate-wise tensor product $K_{\mathrm{prod}}(x, y) = \sigma^2 \prod_{i=1}^d \exp(-2\sin^2(\pi |x_i - y_i|/p)/\ell^2)\exp(-(x_i - y_i)^2/(2\ell^2))$ yields a positive-semidefinite kernel in every dimension $d \in \mathbb{N}$ (`Papers.arxiv_2111_13037.prodLocallyPeriodicKernel`, `Papers.arxiv_2111_13037.posSemidef_prodLocallyPeriodicKernel`).

3. **Section 3 (`submitted2.tex`, `arXiv:2111.13037v2`) — Printed unnumbered 24-parameter experimental kernel (`Papers/arxiv_2111_13037/ExperimentalKernel.lean`):**
   - **Printed statement:**
     $$K_\theta(x, y) = a_1^2 e^{-\frac{\|x-y\|^2}{2a_2^2}} + \beta_1^2 (x^\top y + \beta_2)^2 + c_1^2 (c_2^2 + c_3^2 \|x-y\|)^{-1/2} + \gamma_1^2 (\gamma_2^2 + \|x-y\|^2)^{-\gamma_3} + d_1^2 (1 + d_2^{-2}\|x-y\|)^{-1} + p_1^2 p_2 \max(0, 1 - p_3) + p_4 e^{-\frac{\|x-y\|^2}{2p_5^2}} + q_1^2 e^{\frac{-\sin^2(\pi q_2^{-1}\|x-y\|^2)}{q_3^2}} e^{-\frac{\|x-y\|^2}{q_4^2}} + s_1^2 e^{-\frac{\sin(\pi s_2^{-1}\|x-y\|^2)}{s_3^2}}.$$
   - **Issue & disproof:** Several defects appear in the printed formula: (i) the sixth term $p_1^2 p_2 \max(0, 1 - p_3)$ omits the spatial distance dependence of the intended triangular kernel and leaves $p_2$ unsquared; (ii) $p_4$ in the seventh Gaussian term is unsquared, allowing negative diagonal entries when $p_4 < 0$ (`Papers.arxiv_2111_13037.not_posSemidef_experimentalKernel_of_diag_neg`); (iii) the eighth locally periodic term applies $\sin^2$ to $\|x - y\|^2$; (iv) the ninth term applies an unsquared $\sin$ to $\|x - y\|^2$, making $K(0, y) = s_1^2 e^{1/s_3^2} > s_1^2 = K(0, 0) = K(y, y)$ when isolated (`Papers.arxiv_2111_13037.not_posSemidef_experimentalKernel_of_s_only`), and violating positive semidefiniteness even when all $24$ parameters equal $1$ (`Papers.arxiv_2111_13037.defaultExperimentalKernelParams`, disproved for every $d \ge 1$ on $(0, \frac{1}{4}, \frac{5}{4}, \frac{3}{2})e_0$ with weights $(1, -1, -1, 1)$ in `Papers.arxiv_2111_13037.not_posSemidef_experimentalKernel_default`); and (v) $\beta_2 < 0$ or $\gamma_3 < 0$ also break positive semidefiniteness. Formalized verbatim in `Papers.arxiv_2111_13037.experimentalKernel`.
   - **Adjusted formulation:** Restoring the coordinate-product tent factor $\prod_{i=1}^d \max(0, 1 - |x_i - y_i|/p_3^2)$ in the sixth term and replacing the eighth and ninth terms by coordinatewise products $\prod_{i=1}^d e^{-\sin^2(\pi q_2^{-1}|x_i-y_i|)/q_3^2} e^{-(x_i-y_i)^2/q_4^2}$ and $\prod_{i=1}^d e^{-\sin^2(\pi s_2^{-1}|x_i-y_i|)/s_3^2}$ yields `Papers.arxiv_2111_13037.repairedExperimentalKernel`, proved positive semidefinite in arbitrary dimension $d \in \mathbb{N}$ under the natural domain conditions $\beta_2 \ge 0$, $c_2 \ne 0$, $\gamma_2 \ne 0$, $\gamma_3 \ge 0$, $p_2 \ge 0$, $p_3 \ne 0$, and $p_4 \ge 0$ in `Papers.arxiv_2111_13037.posSemidef_repairedExperimentalKernel` (and at all-unit parameters in `posSemidef_repairedExperimentalKernel_default`).

4. **Section 3, Equation (7) (earlier v1 preprint; replaced in `submitted2.tex`, `arXiv:2111.13037v2` by the 24-parameter kernel above) — Printed five-term composite kernel (`Papers/arxiv_2111_13037/KernelFamilies.lean`):**
   - **Printed statement:**
     $$K(x, y) = \gamma_0^2 \max\left(0, 1 - \frac{\|x - y\|_2^2}{\sigma_0^2}\right) + \gamma_1^2 e^{\frac{\|x - y\|_1^2}{\sigma_1^2}} + \gamma_2^2 e^{\frac{-\|x - y\|_2}{\sigma_2^2}} + \gamma_3^2 e^{-\sigma_3 \sin^2(\sigma_4 \pi \|x - y\|_2^2)} e^{\frac{-\|x - y\|_2^2}{\sigma_5^2}} + \gamma_4^2 \|x - y\|_2^2.$$
   - **Issue & disproof:** Several typos appear in the printed display: (i) the first term uses $\|x - y\|_2^2 / \sigma_0^2$ rather than a 1D/product tent kernel; (ii) the second term has a positive exponent $+\|x - y\|_1^2 / \sigma_1^2$ instead of a negative exponent $-\|x - y\|_2^2 / \sigma_1^2$; (iii) the fourth term uses $\|x - y\|_2^2$ inside $\sin^2$ on $\mathbb{R}^d$; and (iv) the fifth term adds $+\gamma_4^2 \|x - y\|_2^2$ rather than a quadratic polynomial kernel $\gamma_4^2 (1 + \langle x, y \rangle)^2$, causing $K(x, y) \to +\infty$ as $\|x - y\|_2 \to \infty$ while the diagonal $K(x, x) = \gamma_0^2 + \gamma_1^2 + \gamma_2^2 + \gamma_3^2$ remains constant, violating the PSD Cauchy–Schwarz bound $|K(x, y)| \le \sqrt{K(x, x) K(y, y)}$. Formalized verbatim in `Papers.arxiv_2111_13037.compositeKernel` and disproved whenever $d \ge 1$ and $\gamma_4 \ne 0$ in `Papers.arxiv_2111_13037.not_posSemidef_compositeKernel_of_gamma4` and `Papers.arxiv_2111_13037.not_posSemidef_compositeKernel_default`.
   - **Adjusted formulation:** Combining the coordinate-product tent kernel, Gaussian kernel, Laplace kernel, coordinate-product locally periodic kernel, and degree-$2$ polynomial kernel gives `Papers.arxiv_2111_13037.repairedCompositeKernel`, proved positive semidefinite for all $d \in \mathbb{N}$ and $\sigma_0 \ne 0$ in `Papers.arxiv_2111_13037.posSemidef_repairedCompositeKernel`.

5. **Section 2.3, Property (b) (`submitted2.tex`, `arXiv:2111.13037v2`) — Domain of $\lambda$ in regularized loss:**
   - **Note:** Property (b) writes "when $\lambda \ge 0$ then $\rho(\theta)$ is the relative difference $1 - \frac{\|u_\beta\|_{K_\theta}^2 + \lambda^{-1}|u_\beta(X^\beta)-Y^\beta|^2}{\|u_\pi\|_{K_\theta}^2 + \lambda^{-1}|u_\pi(X^\pi)-Y^\pi|^2}$". The penalty $\lambda^{-1}$ is well-defined for $\lambda > 0$ (`Papers.arxiv_2111_13037.kernelFlowsRho_pos_eq_relRegLoss`), while the limiting case $\lambda = 0$ is Property (a) (`Papers.arxiv_2111_13037.kernelFlowsRho_zero_eq_relSqError`).

## Source & Attribution

- **Title**: *Learning dynamical systems from data: A simple cross-validation perspective, part III: Irregularly-Sampled Time Series*
- **Author(s)**: Jonghyeon Lee, Edward De Brouwer, Boumediene Hamzi, Houman Owhadi
- **Copyright**: Copyright © 2021 Jonghyeon Lee, Edward De Brouwer, Boumediene Hamzi, Houman Owhadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13037 (`arXiv:2111.13037v2`); DOI: https://doi.org/10.1016/j.physd.2023.133853; Physica D: Nonlinear Phenomena Volume 454, 15 November 2023, 133853
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, theorems, propositions, optimal-recovery
representations, cross-validation identities, and benchmark dynamical-system models of
`arXiv:2111.13037v2` under standard Lean axioms:

1. **Reproducing Kernel Hilbert Spaces, Moore–Aronszajn, and Feature Maps**
   (`Papers/arxiv_2111_13037/ReproducingKernel.lean`):
   - Non-circular intrinsic reproducing kernel predicate `IsReproducingKernelOf` on an
     inner-product space of functions realized via `coeFn : H → X → ℝ`, plus the canonical
     scalar `RKHS ℝ H X ℝ` interface (`rkhsScalarKernel`, `rkhsKernelSection`).
   - Uniqueness, symmetry, finite quadratic-form nonnegativity
     ($0 \le \sum_{i,j=1}^q \beta_i \beta_j K(x_i, x_j)$), positive semidefiniteness, section
     inner-product identity $\langle K(x, \cdot), K(y, \cdot) \rangle_{\mathcal{H}} = K(x, y)$,
     and pointwise evaluation bounds $|f(x)| \le \sqrt{K(x, x)} \|f\|_{\mathcal{H}}$
     (Appendix 5.1, Definition 5.1 and Proposition 5.1).
   - The Moore–Aronszajn theorem on `hK.KolmogorovSpace` and its Riesz point-evaluation converse
     (Appendix 5.1, Theorem 5.1), and the Kolmogorov feature-map characterization
     $K(x, y) = \langle \Phi(x), \Phi(y) \rangle_{\mathcal{F}}$ (Appendix 5.1, Theorem 5.2).

2. **Standard Kernel Families, Experimental Kernels, Refutations, and Repairs**
   (`Papers/arxiv_2111_13037/KernelFamilies.lean`, `Papers/arxiv_2111_13037/ExperimentalKernel.lean`):
   - The seven standard kernel families of Appendix 5.1 (constant, linear, polynomial, Laplace,
     Gaussian, triangular, and locally periodic), the unnumbered 24-parameter experimental kernel
     of Section 3 (`submitted2.tex`), and the five-term composite kernel of Section 3, Equation (7)
     (earlier v1 preprint).
   - Positive semidefiniteness proofs for Examples (1)–(5) on general real inner-product spaces
     and for the 1D locally periodic kernel (`posSemidef_locallyPeriodicKernel_real`,
     `posSemidef_locallyPeriodicKernel_euclid1`).
   - Standard-Lean-axiom counterexamples and sharp positive-semidefinite repairs for the
     misstated kernel formulas in the source manuscripts (see `## Formalization Notes`):
     - Example (6) triangular kernel (`not_posSemidef_triangularKernel_Icc`, `_real`, `_euclid`)
       and its 1D tent-kernel repair (`tentKernel`, `posSemidef_tentKernel_real`).
     - 2D locally periodic kernel (`not_posSemidef_locallyPeriodicKernel_unitSquare`, `_euclid2`)
       and its coordinate-product repair (`prodLocallyPeriodicKernel`,
       `posSemidef_prodLocallyPeriodicKernel`).
     - Section 3 24-parameter experimental kernel (`ExperimentalKernel.lean`:
       `not_posSemidef_experimentalKernel_of_diag_neg`,
       `not_posSemidef_experimentalKernel_of_s_only`, `not_posSemidef_experimentalKernel_default`)
       and its coordinate-product positive-semidefinite repair (`repairedExperimentalKernel`,
       `posSemidef_repairedExperimentalKernel`, `posSemidef_repairedExperimentalKernel_default`).
     - Equation (7) composite kernel (`KernelFamilies.lean`:
       `not_posSemidef_compositeKernel_of_gamma4`, `_default`) and its five-term
       positive-semidefinite repair (`repairedCompositeKernel`, `posSemidef_repairedCompositeKernel`).

3. **Optimal Recovery in Banach and Hilbert Spaces, Representer Theorem, and Kriging Bounds**
   (`Papers/arxiv_2111_13037/OptimalRecovery.lean`):
   - Sample Gram matrices $K(X, X)$ and cross-evaluation vectors $K(z, X)$.
   - Banach-space quadratic norm $\|u\|_Q^2 = [Q^{-1} u, u]$ induced by a symmetric positive
     isomorphism $Q : \mathcal{B}^* \simeq \mathcal{B}$, the dual variational norm identity
     $\|u\|_Q^2 = \sup_{\phi \in \mathcal{B}^*, [\phi, Q\phi] > 0} [\phi, u]^2 / [\phi, Q\phi]$,
     the explicit Banach-space optimal recovery solution
     $v^* = \sum_{i,j=1}^N y_i \Theta^{-1}_{i,j} Q \phi_j$ (Appendix 5.2, Equation (15)), direct
     Banach-space `Q`-norm `sSup` minimax optimality (`dualOptimalRecoveryFixedDataRisk_vStar_le`,
     `dualOptimalRecoveryGamePayoff_optimalRecoverySol_le`), strict minimax uniqueness
     (`dualOptimalRecoveryFixedDataRisk_vStar_lt_of_ne`), and a non-vacuity witness on
     `EuclideanSpace ℝ (Fin 2)`.
   - Hilbert-space optimal recovery $v^* = \sum_{i,j=1}^N y_i \Theta^{-1}_{i,j} q_j$, measurement
     consistency, orthogonality of residuals, Pythagorean decomposition, exact `sSup` minimax
     optimality (`optimalRecoveryFixedDataRisk_vStar_le`,
     `optimalRecoveryGamePayoff_optimalRecoverySol_le`), and strict minimax uniqueness
     (`optimalRecoveryFixedDataRisk_vStar_lt_of_ne`) (Appendix 5.2, Equations (13)–(14)).
   - The classical RKHS representer theorem $v^*(z) = K(z, X) K(X, X)^{-1} y = y^{\mathsf{T}} K(X, X)^{-1} K(X, z)$,
     the RKHS norm lower bound $\sqrt{y^{\mathsf{T}} K(X, X)^{-1} y} \le \|u\|_{\mathcal{H}}$,
     and the kriging pointwise error estimate $|u(z) - v^*(z)| \le \sigma(z) \|u\|_{\mathcal{H}}$
     with conditional variance $\sigma^2(z) = K(z, z) - K(z, X) K(X, X)^{-1} K(X, z) \ge 0$
     (Appendix 5.2, Equations (16)–(18)).

4. **Kernel Ridge Regression and the Kernel Flows Algorithm**
   (`Papers/arxiv_2111_13037/KernelFlows.lean`):
   - Nugget-regularized Gram matrices $K(X, X) + \lambda I$ ($\lambda > 0$, bridged to
     `ProbabilityTheory.nuggetMatrix`), positive definiteness and invertibility, and the scalar
     and vector-valued kernel ridge regression (KRR) predictors
     $u_N(x) = K(x, X)(K(X, X) + \lambda I)^{-1} Y$ (Sections 2.2–2.3, Equations (3) and (4)).
   - Exact RKHS variational optimality of the KRR representer element $u_N \in \mathcal{H}$,
     residual identity $u_N(X_i) - Y_i = -\lambda \alpha_i$, Pythagorean loss decomposition, and
     minimum regularized loss identity
     $\|u_N\|_{\mathcal{H}}^2 + \lambda^{-1} \|u_N(X) - Y\|_2^2 = Y^{\mathsf{T}}(K(X, X) + \lambda I)^{-1} Y$.
   - The Kernel Flows cross-validation loss
     $$\rho(\theta) := 1 - \frac{Y^{\beta, \mathsf{T}} (K_\theta(X^\beta, X^\beta) + \lambda I)^{-1} Y^\beta}{Y^{\pi, \mathsf{T}} (K_\theta(X^\pi, X^\pi) + \lambda I)^{-1} Y^\pi}$$
     (Section 2.3, Equation (5) and Appendix 5.2), proving:
     - Property (a): at $\lambda = 0$, $\rho(\theta) = \|u_\pi - u_\beta\|_{\mathcal{H}}^2 / \|u_\pi\|_{\mathcal{H}}^2$;
     - Property (b): for $\lambda > 0$, $\rho(\theta)$ equals the relative difference in regularized
       regression losses between $(X^\beta, Y^\beta)$ and $(X^\pi, Y^\pi)$;
     - Property (c): under injective subsampling $\beta \subseteq \pi$, $0 \le \rho(\theta) \le 1$;
     - Step 4: local strict decrease along $\theta \leftarrow \theta - \eta \nabla_\theta \rho(\theta)$
       whenever $\nabla_\theta \rho(\theta) \neq 0$.

5. **Newton Basis, Cholesky Factorization, and Real-Time Incremental RKHS Updates**
   (`Papers/arxiv_2111_13037/NewtonBasis.lean`):
   - Existence of a positive-diagonal invertible lower-triangular Cholesky factorization
     $A = L L^{\mathsf{T}}$ for any real positive-definite matrix (`exists_posDef_cholesky`).
   - Cholesky-orthonormalized Newton basis functions $v_j(x) = \sum_{i=1}^N B_{ij} K(x, x_i)$ for
     $B = L^{-\mathsf{T}}$, proving RKHS orthonormality
     $\langle v_j, v_k \rangle_{\mathcal{H}} = \delta_{jk}$, span equivalence
     $\mathrm{span}\{v_1, \dots, v_N\} = \mathrm{span}\{K_{x_1}, \dots, K_{x_N}\}$, and basis
     conversion formulas.
   - Block Cholesky update for appended sample batches (`exists_block_cholesky_update`) and the
     exact incremental real-time RKHS interpolant update
     $f_{\mathrm{new}}(x) = f_{\mathrm{old}}(x) + \sum_{j=1}^m c_{\mathrm{new}, j} v_{N+j}(x)$
     (`rkhsOptimalRecovery_append_eq_add_newton`, Section 3, Remark).

6. **Irregularly-Sampled Time-Series Delay Embeddings, Rollout, and Evaluation Metrics**
   (`Papers/arxiv_2111_13037/IrregularTimeSeries.lean`):
   - Inter-observation time differences $\Delta_k = t_{k+1} - t_k$, quantized irregular sampling
     $\Delta_k = \alpha_k \delta_t$ ($1 \le \alpha_k \le \alpha$), regular delay embeddings
     $X_k = (x_k, \dots, x_{k+\tau-1})$ (Equation (1)), forward Euler discretization
     $x_{k+1} = x_k + (t_{k+1} - t_k) f^\dagger(x_k)$ (Equation (6)), and the proposed time-aware
     irregular delay embedding $X_k = ((x_k, \Delta_k), \dots, (x_{k+\tau-1}, \Delta_{k+\tau-1}))$
     (Equation (7)).
   - The irregular-sampling separation theorem: any autonomous flow $\Phi$ sampled at arbitrary
     times satisfies the exact time-aware irregular delay model $x_{k+1} = \Phi(\Delta_k, x_k)$,
     whereas under irregular sampling with distinct step sizes from the same state, no time-unaware
     map $f(x_k)$ can represent the trajectory, illustrated by a concrete continuous periodic-flow
     witness (`exists_continuous_periodic_flow_irregular_separation`).
   - Multi-step chunked autoregressive rollout over chunks of length $h + d$, and the test forecast
     evaluation metrics $\mathrm{MSE}$ and $R^2$, including the characterization $R^2 < 0$ if and
     only if the predictor's $\mathrm{MSE}$ exceeds the sample-mean predictor's $\mathrm{MSE}$.

7. **Benchmark Dynamical Systems**
   (`Papers/arxiv_2111_13037/BenchmarkSystems.lean`):
   - Hénon map ($a = 1.4, b = 0.3$, Subsection 3.1): exact Fréchet derivative (`HasFDerivAt`),
     Jacobian matrix and constant determinant $-b$, global diffeomorphic inverse for $b \ne 0$, and
     fixed-point classification.
   - Van der Pol oscillator ($\epsilon = 0.01$, Subsection 3.2): unique equilibrium at
     $(-1/2, 27/32)$, exact Fréchet derivative, and Jacobian trace/determinant.
   - Lorenz system ($\sigma = 10, \rho = 28, \beta = 8/3$, Subsection 3.3): $\mathbb{Z}_2$-symmetry,
     exact Fréchet derivative, constant negative phase-space divergence
     $-(\sigma + 1 + \beta) = -41/3$, and complete three-equilibrium classification.
   - Note: numerical experiment plots and empirical benchmark metrics in Table 1 and Figures 1–9
     (`submitted2.tex`, Section 3) are empirical simulation outputs rather than formal
     mathematical claims; the underlying metrics ($\mathrm{MSE}$, $R^2$), hyperparameter definitions,
     and dynamical-system equations are formalized in `IrregularTimeSeries.lean` and
     `BenchmarkSystems.lean`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2.1, 2.2, 2.4, 2.5 | Irregular time steps, regular vs. Euler vs. time-aware delay embeddings | `Papers/arxiv_2111_13037/IrregularTimeSeries.lean` |
| Section 2.2, 2.3 | Kernel ridge regression, Kernel Flows loss $\rho(\theta)$, properties (a)–(c) | `Papers/arxiv_2111_13037/KernelFlows.lean` |
| Section 3 (unnumbered) | 24-parameter experimental kernel (`submitted2.tex`), disproof, and positive-semidefinite repair | `Papers/arxiv_2111_13037/ExperimentalKernel.lean` |
| Section 3 (v1 Eq. 7) | Five-term composite kernel (earlier v1 preprint), disproof, and positive-semidefinite repair | `Papers/arxiv_2111_13037/KernelFamilies.lean` |
| Section 3 (Remark) | Cholesky factorization, Newton basis, block Cholesky real-time update | `Papers/arxiv_2111_13037/NewtonBasis.lean` |
| Section 3, 3.1, 3.2, 3.3 | Chunked rollout, $\mathrm{MSE}$ & $R^2$; Hénon, Van der Pol, and Lorenz systems | `Papers/arxiv_2111_13037/IrregularTimeSeries.lean`, `Papers/arxiv_2111_13037/BenchmarkSystems.lean` |
| Section 5 (Appendix 5.1) | RKHS definition, Proposition 5.1, Theorems 5.1 & 5.2 | `Papers/arxiv_2111_13037/ReproducingKernel.lean` |
| Section 5 (Appendix 5.1, Ex. 1–7) | Seven standard kernel families, 1D/2D proofs, disproofs, and repairs | `Papers/arxiv_2111_13037/KernelFamilies.lean` |
| Section 5 (Appendix 5.2) | Banach & Hilbert optimal recovery game, representer theorem, kriging bound (Eqs. 13–18) | `Papers/arxiv_2111_13037/OptimalRecovery.lean` |
| Synthesis | End-to-end irregular Kernel Flows pipeline theorem | `Papers/arxiv_2111_13037/Umbrella.lean` |

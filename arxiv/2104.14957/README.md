# Formalization of Sembach, Burgard, and Schulz (`arXiv:2104.14957v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

During formalization of `arXiv:2104.14957v2` (Lena Sembach, Jan Pablo Burgard, and Volker H. Schulz, *A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models*), three statement discrepancies were verified by compiling Lean 4 counterexamples in `Papers/arxiv_2104_14957/Errata.lean` and paired with sharp corrected theorems, and three additional formula or hypothesis clarifications were incorporated to make all theorems and algorithms formally self-contained.

### 1. Signs of the Penalty Riemannian Hessian (`Chapters/RiemSetting_GMM.tex`, Theorem 4, lines 350–351)

- **Source statement**: In `arXiv:2104.14957v2` (`Chapters/RiemSetting_GMM.tex`, lines 350–351), the displayed penalty Riemannian Hessian $\mathrm{Hess}(\mathrm{Pen}(\theta))[\xi_\theta] = (\zeta_S^{\mathrm{pen}}, \zeta_\eta^{\mathrm{pen}})$ carries positive coefficients in both the covariance and softmax-weight components (and writes index $l$ on $\zeta_{\eta_l}^{\mathrm{pen}}$):
  $$\zeta_{S_l}^{\mathrm{pen}} = \frac{\beta}{4}(\Psi S_l^{-1} \xi_{S_l} + \xi_{S_l} S_l^{-1} \Psi), \qquad \zeta_{\eta_l}^{\mathrm{pen}} = K \zeta \alpha_r \left(\xi_{\eta_r} - \sum_{j=1}^{K-1} \alpha_j \xi_{\eta_j}\right).$$
- **Note**: In `Chapters/RiemSetting_GMM.tex`, Theorem 3 (line 279) gives the penalty Riemannian gradient
  $$\operatorname{grad} \mathrm{Pen}(\theta)_{S_l} = -\frac{1}{2}(\rho S_l - \beta \Psi), \qquad \operatorname{grad} \mathrm{Pen}(\theta)_{\eta_r} = \zeta(1 - K \alpha_r).$$
  Taking the Fréchet derivative of $G_l(S_l) = -\frac{1}{2}(\rho S_l - \beta\Psi)$ along $\xi_{S_l}$ gives $-\frac{\rho}{2}\xi_{S_l}$, and subtracting the affine-invariant Levi-Civita connection term $\frac{1}{2}(\xi_{S_l} S_l^{-1} G_l + G_l S_l^{-1}\xi_{S_l})$ cancels the $\rho$ terms and yields $-\frac{\beta}{4}(\Psi S_l^{-1} \xi_{S_l} + \xi_{S_l} S_l^{-1}\Psi)$. Likewise, differentiating $\zeta(1 - K\alpha_r)$ along $\xi_\eta$ yields $-K\zeta\alpha_r(\xi_{\eta_r} - \sum_{j=1}^{K-1}\alpha_j\xi_{\eta_j})$. With positive signs (`paperRawRiemHessPen`), the displayed penalty Hessian has the opposite sign of the Levi-Civita covariant derivative of $\operatorname{grad} \mathrm{Pen}(\theta)$.
- **Counterexamples & Amended Theorem**:
  - Counterexamples on the genuine manifold $(\mathbb{P}^2)^2 \times \mathbb{R}^1$ at $S_0 = S_1 = I_2, \eta = (0), \Psi = I_2, \beta = 1, \zeta = 1$: `erratum_penaltyHessian_matrix_ne`, `erratum_penaltyHessian_weight_ne`, and `erratum_paperRawRiemHessPen_not_leviCivita` in `Papers/arxiv_2104_14957/Errata.lean`.
  - Amended formula and Levi-Civita identity: `riemHessPen` in `Papers/arxiv_2104_14957/Defs.lean` and `riemHessPen_eq_leviCivita`, `riemHessPenalized_eq_leviCivita` in `Papers/arxiv_2104_14957/Hessian.lean`.

### 2. Single-Component Unpenalized Boundedness (`Chapters/Appendix/Unboundedness.tex`, Theorem 7, lines 5–23)

- **Source statement**: In `arXiv:2104.14957v2` (`Chapters/Appendix/Unboundedness.tex`, lines 5–23), Theorem 7 states that the unpenalized reformulated log-likelihood $\hat{\mathcal{L}}(\theta)$ is unbounded from above for all $K \ge 1$.
- **Note**: While unboundedness holds for every $K \ge 2$ (by collapsing one component covariance matrix onto a single observation while keeping the remaining components fixed) and holds for $K = 1$ whenever the augmented observations $y_i = (x_i, 1)^T$ fail to span $\mathbb{R}^{d+1}$, for $K = 1$ with full-span augmented observations ($\mathrm{span}\{y_1, \dots, y_m\} = \mathbb{R}^{d+1}$), the sample scatter matrix $G = \sum_{i=1}^m y_i y_i^T$ is strictly positive definite, so $\hat{\mathcal{L}}(S) = c - \frac{m}{2}\log\det S - \frac{1}{2}\operatorname{tr}(G S^{-1})$ is bounded from above on $\mathbb{P}^{d+1}$.
- **Counterexample & Amended Theorems**:
  - Counterexample for $d = 1, K = 1, m = 2$ with $x_0 = (0), x_1 = (1)$: `erratum_bddAbove_reformulatedLogLik_one_component_fullSpan` in `Papers/arxiv_2104_14957/Errata.lean`.
  - Sharp amended theorems: `not_bddAbove_reformulatedLogLik_of_two_le` (unboundedness for all $K \ge 2$) and `not_bddAbove_reformulatedLogLik_of_not_span` (unboundedness for all $K \ge 1$ when $\mathrm{span}\{y_1, \dots, y_m\} \neq \mathbb{R}^{d+1}$) in `Papers/arxiv_2104_14957/Boundedness.lean`.

### 3. Algorithm 1 Parameter Ordering for Convergence (`Chapters/RNTR.tex`, Algorithm 1, lines 14 and 23–34)

- **Source statement**: In `arXiv:2104.14957v2` (`Chapters/RNTR.tex`, Algorithm 1, lines 14 and 23–34), the input hyperparameters require $\rho' \in [0, 1/4)$ and $0 \le \omega_1 \le \omega_2 \le 1$, without imposing $\rho' < \omega_1$ (nor $\omega_1 < 1$ in the local-step acceptance condition). The proof of Theorem 5 also writes $\rho' > 0$ at line 64.
- **Note**: When $\omega_1 \le \rho'$, a non-stationary iterate $\theta^0$ with a single-step exact unpreconditioned tCG step whose agreement ratio satisfies $\omega_1 \le \rho_0 \le \rho'$ skips the radius reduction ($\Delta_{t+1} = \Delta_t$) while rejecting the step ($\theta^{t+1} = \theta^t$), freezing forever at the non-stationary point $\theta^0$ without either shrinking $\Delta_t$ or converging to $\operatorname{grad} \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t) = 0$.
- **Counterexample & Amended Theorems**:
  - Counterexample on $(\mathbb{P}^2)^2 \times \mathbb{R}^1$ ($d = 1, K = 2, m = 2$) with $\Psi = \mathrm{diag}(2, 1)$, $x_0 = (1), x_1 = (-1)$, $\rho' = 1/8$, $\omega_1 = 1/32 \le \rho'$, $\Delta_0 = 3$, $S^0 = (\mathrm{diag}(33/8, 1), \mathrm{diag}(33/8, 1))$, $\eta^0 = (0)$, and unpreconditioned `tcgRun`: `erratum_rtr_frozen_at_nonstationary_when_omega1_le_rhoPrime` in `Papers/arxiv_2104_14957/Errata.lean`.
  - Amended theorems requiring `p.rhoPrime < p.omega1` and `p.omega1 < 1` (with `0 < p.rhoPrime` already built into `RTRParams`): `tendsto_riemGradPenalized_norm_zero_of_isRTRSequence` and `tendsto_riemGradPenalized_zero_of_isRTRSequence` in `Papers/arxiv_2104_14957/GlobalConvergence.lean`, and `local_superlinear_convergence_rtr_tcg` in `Papers/arxiv_2104_14957/LocalConvergence.lean`.

### 4. Preconditioned tCG Conjugate-Direction Update (`Chapters/Appendix/tCG.tex`, Algorithm 2, line 25)

- **Source statement**: In `arXiv:2104.14957v2` (`Chapters/Appendix/tCG.tex`, Algorithm 2, line 25), the conjugate-direction update factor is printed as
  $$\beta_{n+1}^{\mathrm{tCG}} = \frac{\langle z_{n+1}, z_{n+1} \rangle_{\theta^t}}{\langle z_n, z_n \rangle_{\theta^t}}$$
  after setting $z_{n+1} = M_t r_{n+1}$.
- **Note**: While this expression agrees with the standard update when $M_t = I$ (so $z_n = r_n$), for a general symmetric positive definite preconditioner $M_t \neq c I$ maintaining $H_t$-conjugacy of the Krylov search directions $p_n$ requires the standard preconditioned CG formula
  $$\beta_{n+1}^{\mathrm{tCG}} = \frac{\langle r_{n+1}, z_{n+1} \rangle_{\theta^t}}{\langle r_n, z_n \rangle_{\theta^t}}.$$
- **Formalization**: `tcgStep` in `Papers/arxiv_2104_14957/Defs.lean` uses $\langle r_{n+1}, z_{n+1} \rangle_{\theta^t} / \langle r_n, z_n \rangle_{\theta^t}$, which yields the Krylov conjugacy, monotone model decrease, and finite-step termination guarantees in `Papers/arxiv_2104_14957/TCg.lean` and `Papers/arxiv_2104_14957/TCgKrylov.lean`.

### 5. Wishart and Dirichlet Prior Positivity Hypotheses (`Chapters/RiemSetting_GMM.tex`, Theorem 2, lines 160–175)

- **Source statement**: In `arXiv:2104.14957v2` (`Chapters/RiemSetting_GMM.tex`, lines 160–175), the Wishart and Dirichlet penalty parameters are introduced as real numbers ($\gamma, \beta, \rho, \nu, \kappa \in \mathbb{R}$, $\Lambda \in \mathbb{R}^{d \times d}$) without explicitly stating positivity hypotheses in the statement of Theorem 2.
- **Note**: Upper boundedness of the penalized log-likelihood $\hat{\mathcal{L}}_{\mathrm{pen}}$ and positive definiteness of the augmented Wishart scale matrix $\Psi$ depend on the standard prior positivity conditions.
- **Formalization**: `bddAbove_penalizedLogLik` and `penalizedLogLik_le_upperBound` in `Papers/arxiv_2104_14957/Boundedness.lean` make the hypotheses $K \ge 1$, $\Psi \succ 0$ (`Ψ.PosDef`), $\rho > 0$, $\beta > 0$, and $\zeta \ge 0$ explicit; `posDef_wishartPsi` establishes $\Psi \succ 0$ under $\gamma > 0$, $\beta > 0$, $\kappa > 0$, and $\Lambda \succ 0$ (`Λ.PosDef`).

### 6. Explicit Subproblem, Preconditioner, and Superlinear-Order Hypotheses (`Chapters/RNTR.tex`, Algorithm 1 & Theorems 5–6)

- **Source statement**: In `arXiv:2104.14957v2` (`Chapters/RNTR.tex`), Algorithm 1 specifies an approximate solution of the trust-region subproblem without stating the Cauchy-decrease inequality inline, Algorithm 2 accepts an optional preconditioner $M_t$ without explicitly stating symmetric positive definiteness, and Theorem 6 states $\delta < 1$ without the lower bound $0 < \delta$.
- **Note**: Global convergence (Theorem 5) relies on the Absil et al. Cauchy-decrease condition for the subproblem step, and local superlinear convergence of order $\delta + 1 > 1$ (Theorem 6) requires $0 < \delta < 1$ together with symmetric positive definiteness of the preconditioner $M_t$ (and Krylov step-count bounds).
- **Formalization**: `IsRTRSequence` in `Papers/arxiv_2104_14957/Defs.lean` makes the Absil Cauchy-decrease condition explicit (discharged from Algorithm 2 via `isRTRSequence_of_tcgRun` in `Papers/arxiv_2104_14957/TCgKrylov.lean`), and `local_superlinear_convergence_rtr_tcg` in `Papers/arxiv_2104_14957/LocalConvergence.lean` adds $0 < \delta < 1$ and the SPD preconditioner hypotheses.

## Source & Attribution

- **Title**: *A Riemannian Newton Trust-Region Method for Fitting Gaussian Mixture Models*
- **Author(s)**: Lena Sembach, Jan Pablo Burgard, Volker H. Schulz
- **Copyright**: Copyright © 2021 Lena Sembach, Jan Pablo Burgard, Volker H. Schulz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14957 (`arXiv:2104.14957v2`); DOI: https://doi.org/10.1007/s11222-021-10071-1; Stat Comput 32, 8 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

This Lean 4 formalization translates the mathematical definitions, constructions, theorems, and proofs of `arXiv:2104.14957v2` into Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Mathematical Content

All theoretical results and algorithmic specifications of `arXiv:2104.14957v2` (Sections 2–3 and Appendices A–B) are formalized under standard Lean axioms inside `namespace Papers.arxiv_2104_14957`:

- **Gaussian Mixture Model & Reformulated Penalized Problem (Section 2)**:
  - Original $K$-component GMM density $\mathcal{L}(\mu, \Sigma, \alpha)$ on $\mathbb{R}^d$ over the open probability simplex $\Delta_K$, augmented observations $y_i = (x_i, 1)^T \in \mathbb{R}^{d+1}$, $q$-Gaussian evaluations, softmax mixing-weight parametrization $\alpha_j(\eta)$, and the reformulated penalized log-likelihood $\hat{\mathcal{L}}_{\mathrm{pen}}(S, \eta)$ on $(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$ with Wishart covariance penalty and Dirichlet weight penalty.
  - **Theorem 1** (`isLocalMax_original_of_isLocalMax_reformulated`, `isLocalMax_reformulated_embedParams_of_isLocalMax_original`): Equivalence of local maximizers between the original GMM log-likelihood and the reformulated problem.
  - **Theorem 2** (`bddAbove_penalizedLogLik`): Upper boundedness of $\hat{\mathcal{L}}_{\mathrm{pen}}$ on $(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$ for $\Psi \succ 0$, $\rho, \beta > 0$, and $\zeta \ge 0$, together with boundary divergence as $\det(S_j) \to 0^+$.
  - **Theorem 7 / Appendix A** (`not_bddAbove_reformulatedLogLik_of_two_le`, `not_bddAbove_reformulatedLogLik_of_not_span`): Unboundedness of the unpenalized reformulated log-likelihood $\hat{\mathcal{L}}$ for $K \ge 2$ and for $K \ge 1$ when the augmented observations lie in a proper subspace.
- **Riemannian Geometry, Gradient, and Hessian (Section 2)**:
  - Product Riemannian metric $\langle \cdot, \cdot \rangle_\theta$ on $(\mathbb{P}^{d+1})^K \times \mathbb{R}^{K-1}$, exponential retraction $R_\theta$, and torsion-free metric-compatible Levi-Civita connection.
  - **Theorem 3** (`riemInner_riemGradPenalized_eq_fderiv`): Exact Riemannian gradient $\operatorname{grad} \hat{\mathcal{L}}_{\mathrm{pen}}(\theta)$.
  - **Theorem 4** (`riemHessPenalized_eq_leviCivita`, `riemInner_riemHessPenalized_symm`): Exact Riemannian Hessian $\operatorname{Hess} \hat{\mathcal{L}}_{\mathrm{pen}}(\theta)[\xi]$, verified equal to the Levi-Civita covariant derivative $\nabla_\xi \operatorname{grad} \hat{\mathcal{L}}_{\mathrm{pen}}(\theta)$ and self-adjoint with respect to $\langle \cdot, \cdot \rangle_\theta$.
- **Riemannian Newton Trust-Region & Truncated Conjugate Gradient Algorithms (Section 3 & Appendix B)**:
  - **Algorithm 1** (`RTRParams`, `rtrQuadModel`, `IsRTRSequence`): Riemannian Newton Trust-Region method with quadratic subproblem model $\hat{m}_\theta(s)$ and Cauchy-sufficient decrease.
  - **Algorithm 2** (`TCgParams`, `TCgState`, `trBoundaryStep`, `tcgStep`, `tcgRun`): Preconditioned truncated Conjugate Gradient (tCG) subproblem solver, including trust-region sphere placement at boundary/nonpositive-curvature truncation (`norm_add_trBoundaryStep_smul`, `tcgRun_norm_le`), monotone decrease of the quadratic model (`tcgRun_quadModel_antitone`), Cauchy decrease (`tcgRun_cauchy_decrease`), and untruncated superlinear residual bound (`tcgRun_residual_le_of_not_truncated`).
  - **Theorem 5** (`tendsto_riemGradPenalized_norm_zero_of_isRTRSequence`, `tendsto_riemGradPenalized_zero_of_isRTRSequence`): Global convergence $\lim_{t \to \infty} \operatorname{grad} \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t) = 0$ of Algorithm 1.
  - **Theorem 6** (`local_superlinear_convergence_rtr_tcg`): Local superlinear convergence $\|\operatorname{grad} \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^{t+1})\|_{\theta^{t+1}} \le c \|\operatorname{grad} \hat{\mathcal{L}}_{\mathrm{pen}}(\theta^t)\|_{\theta^t}^{\delta + 1}$ of Algorithm 1 with tCG subproblem solves near a nondegenerate local minimizer of $f = -\hat{\mathcal{L}}_{\mathrm{pen}}$.

*(Section 4 and Appendix C report empirical numerical benchmarks and are outside the scope of mathematical theorem formalization.)*

## Module Map

| Module | Paper Section / Result | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2104_14957/Defs.lean` | Sections 2–3, Appendix B | `gmmLogLik`, `reformulatedLogLik`, `penalizedLogLik`, `riemInner`, `expRetraction`, `riemGradPenalized`, `riemHessPenalized`, `IsRTRSequence`, `tcgRun` |
| `Papers/arxiv_2104_14957/Reformulation.lean` | Section 2.2, Theorem 1 | `isLocalMax_original_of_isLocalMax_reformulated`, `isLocalMax_reformulated_embedParams_of_isLocalMax_original` |
| `Papers/arxiv_2104_14957/Boundedness.lean` | Section 2.2, Theorem 2; Appendix A, Theorem 7 | `bddAbove_penalizedLogLik`, `tendsto_penalizedLogLik_atBot_of_det_tendsto_zero`, `not_bddAbove_reformulatedLogLik_of_two_le`, `not_bddAbove_reformulatedLogLik_of_not_span` |
| `Papers/arxiv_2104_14957/MetricAndGradient.lean` | Section 2.3, Theorem 3 | `posDef_expRetraction`, `spdConnection_torsion_free`, `spdConnection_metric_compatible`, `riemInner_riemGradPenalized_eq_fderiv` |
| `Papers/arxiv_2104_14957/Hessian.lean` | Section 2.3, Theorem 4 | `riemHessPenalized_eq_leviCivita`, `riemInner_riemHessPenalized_symm` |
| `Papers/arxiv_2104_14957/Errata.lean` | Section 2.3 (Theorem 4), Appendix A (Theorem 7), Section 3.1 (Algorithm 1) | `erratum_penaltyHessian_matrix_ne`, `erratum_penaltyHessian_weight_ne`, `erratum_bddAbove_reformulatedLogLik_one_component_fullSpan`, `erratum_rtr_frozen_at_nonstationary_when_omega1_le_rhoPrime` |
| `Papers/arxiv_2104_14957/TCg.lean` | Appendix B, Algorithm 2 | `tcgRun_norm_le`, `tcgRun_quadModel_antitone`, `tcgRun_cauchy_decrease`, `tcgRun_residual_le_of_not_truncated` |
| `Papers/arxiv_2104_14957/RTRCompactness.lean` | Section 3.1, Compactness & Norm Equivalence | `penalizedLogLik_mono_of_isRTRSequence`, `exists_minEigenvalue_lower_bound_of_isRTRSequence`, `isCompact_rtrIterateRegion`, `norm_equiv_on_rtrIterateRegion` |
| `Papers/arxiv_2104_14957/Smoothness.lean` | Section 3.1, $C^3$ Regularity & Local Lipschitz Bounds | `contDiffAt_penalizedLogLik`, `contDiffAt_expRetraction`, `local_c2_lipschitz`, `continuousOn_riemHessPenalized`, `continuousOn_riemGradPenalized_norm` |
| `Papers/arxiv_2104_14957/RTRStepBounds.lean` | Section 3.1, Step & Block Ascent Bounds | `exists_rtr_block_ascent`, `rtr_step_props` |
| `Papers/arxiv_2104_14957/GlobalConvergence.lean` | Section 3.1, Theorem 5 | `tendsto_riemGradPenalized_norm_zero_of_isRTRSequence`, `tendsto_riemGradPenalized_zero_of_isRTRSequence` |
| `Papers/arxiv_2104_14957/LocalStrongConvexity.lean` | Section 3.1, Local Strong Convexity | `tangentSubmodule`, `local_neighborhood_strong_convexity` |
| `Papers/arxiv_2104_14957/RetractionTaylor.lean` | Section 3.1, Retraction Derivatives & Cubic Taylor | `riemNorm_add_le`, `local_c3_retraction_taylor`, `local_grad_expRetraction_quad_bound` |
| `Papers/arxiv_2104_14957/RetractionBounds.lean` | Section 3.1, Retraction Taylor Bounds | `local_c3_retraction_bounds` |
| `Papers/arxiv_2104_14957/TCgKrylov.lean` | Section 3.1 & Appendix B, Krylov Termination & RTR Coupling | `RiemTangent`, `riemHessNegOp`, `tcgRun_halted_of_finrank_le`, `isRTRSequence_of_tcgRun` |
| `Papers/arxiv_2104_14957/LocalConvergence.lean` | Section 3.1, Theorem 6 | `isLocalMinOn_of_grad_eq_zero_of_hess_pos`, `local_superlinear_convergence_rtr_tcg` |
| `Papers/arxiv_2104_14957/RTRNonvacuity.lean` | Section 3.1, Joint Non-Vacuity Witness | `rtr_nonvacuity_witness` |

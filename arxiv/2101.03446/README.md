# The Shifted ODE Method for Underdamped Langevin MCMC (`arXiv:2101.03446v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of the mathematical definitions, expansions, schemes, and convergence
theorems of **James Foster, Terry Lyons, and Harald Oberhauser**, *"The shifted ODE method for
underdamped Langevin MCMC"* (`arXiv:2101.03446v2`), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The shifted ODE method for underdamped Langevin MCMC*
- **Author(s)**: James Foster, Terry Lyons, Harald Oberhauser
- **Copyright**: Copyright © 2021 James Foster, Terry Lyons, Harald Oberhauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03446 (`arXiv:2101.03446v2`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

Let $f : \mathbb{R}^d \to \mathbb{R}$ be an $m$-strongly convex, $C^2$ potential with $M$-Lipschitz
gradient $\nabla f$ (`HasULDBounds m M f`). For friction $\gamma > 0$, inverse mass $u > 0$, and
noise amplitude $\sigma := \sqrt{2\gamma u}$ (`sigmaVal γ u`), the **underdamped Langevin diffusion
(ULD)** $(x_t, v_t) \in \mathbb{R}^d \times \mathbb{R}^d$ solves
$$dx_t = v_t\,dt, \qquad dv_t = -\gamma v_t\,dt - u\nabla f(x_t)\,dt + \sigma\,dW_t,$$
whose unique invariant probability distribution is the product Gibbs measure
$\pi(dx, dv) \propto \exp(-f(x) - \frac{1}{2u}\|v\|^2)\,dx\,dv$ (`uldGibbs u f`) with position
marginal $\pi_x(dx) \propto e^{-f(x)}\,dx$ (`posGibbs f`).

On each time step $[t_n, t_{n+1}]$ of length $h_n = t_{n+1} - t_n$, Foster, Lyons, and Oberhauser
extract three mutually independent centered multivariate Gaussian features of the driving Brownian
path $W$ (`hk_st_laws_and_indep`):
- Increment $W_n := W_{t_n, t_{n+1}} \sim \mathcal{N}(0, h_n I_d)$,
- Space-time Lévy area $H_n := H_{t_n, t_{n+1}} \sim \mathcal{N}(0, \frac{1}{12} h_n I_d)$,
- Space-time-time Lévy area $K_n := K_{t_n, t_{n+1}} \sim \mathcal{N}(0, \frac{1}{720} h_n I_d)$.

Driving the underdamped Langevin controlled differential equation by the three-piece linear path
$X$ matching $(W_n, H_n, K_n)$ with vertical endpoint jumps $\pm(H_n + 6K_n)$
(`shiftedPiecewisePath`) reduces each step to a single smooth inhomogeneous ODE (`shiftedOdeField`)
$$\frac{d}{dt}\binom{\widehat{x}^n}{\widehat{v}^n}
  = \binom{\widehat{v}^n + \sigma(H_n + 6K_n)}{-\gamma\big(\widehat{v}^n + \sigma(H_n + 6K_n)\big) - u\nabla f(\widehat{x}^n)}
    + \frac{W_n - 12K_n}{h_n}\binom{0}{\sigma}$$
followed by the terminal velocity kick $+12\sigma K_n$ (`shiftedStepMap`, `shiftedApprox`).

Across 35 submodules exported by `Papers/arxiv-2101.03446.lean` (within
`namespace Papers.arxiv_2101_03446`), this formalization covers all mathematical sections and
appendices of `arXiv:2101.03446v2`:

1. **Exact ULD, Stationary Gibbs Theory, & OU Integrals (Sections 2 & 4, Appendices C & E)**:
   - Global pathwise SDE existence/uniqueness (`uldFlow`), normalized Gibbs measures `posGibbs`,
     `velGibbs`, and `uldGibbs` (`isProbabilityMeasure_posGibbs`, `isProbabilityMeasure_uldGibbs`),
     stationary invariance $(x_t, v_t) \sim \pi$ for all $t \ge 0$ (`hasLaw_uldFlow_uldGibbs`,
     `hasLaw_uldX_posGibbs_filtered`), and global stationary energy/gradient bounds
     $\|\nabla f(x_t)\|_{L_2} \le \sqrt{Md}$ and $\|\nabla f(x_t)\|_{L_4} \le 3^{1/4}\sqrt{Md}$
     (`lpNorm_grad_uldX_two_le_filtered`, `lpNorm_grad_uldX_four_le_filtered`).
   - Exact joint Gaussian law and orthogonal decomposition of the Ornstein–Uhlenbeck stochastic
     integrals $\big(\int_s^t e^{-\gamma(t-\tau)}\,dW_\tau, \int_s^t \int_s^\tau e^{-\gamma(\tau-r)}\,dW_r\,d\tau\big)$
     (`ouIntegrals_joint_hasLaw`, `ouDoubleInt_decomposition_and_indep`) and randomized-midpoint
     bisection (`randomizedMidpointBisection_isUniform`, `randomizedMidpoint_ouIntegrals_step4`).
2. **Stochastic/CDE Taylor Expansions, Piecewise Paths, & Numerical Schemes (Sections 1.2, 3.1–3.4, 4, 5, 7)**:
   - Fourth-order pathwise Taylor expansions for ULD and controlled ODEs (`uld_taylor_expansion`,
     `cde_taylor_expansion`), two-piece and three-piece linear path integral identities
     (`twoPiecePath_integral`, `twoPiecePath_iterated_integral`, `shiftedPiecewisePath_integral`,
     `shiftedPiecewisePath_iterated_integral`), SORT (`sortStep`, `sortChain`,
     `sortStep_zero_zero_eq_sortHamiltonianStep`), quasi-symplectic SOFA (`sofaStep`, `sofaChain`,
     `sofaStep_eq_forestRuth_composition`, `det_fderiv_sofaStep_eq_exp`), log-ODE (`logOdeStep`,
     `logOdeStep_eq_shiftedStepMap_zero`), Strang splitting (`strangStep`), OBABO (`obaboStep`),
     randomized midpoint (`randomizedMidpointStep`), left-point (`leftPointStep`), midpoint SORT
     (`sortMidpointStep`), and strong-law convergence of the Monte Carlo strong error estimator
     (`strongErrorEstimator`, `tendsto_strongErrorEstimator_ae`).
3. **Exponential Contraction & Error Propagation (Appendix B)**:
   - Coordinate transformation $P_{\lambda,\eta}$ (`coordTransform`), exponential contractivity
     under `alphaValRep` (`norm_coordTransform_arcFlowFrom_sub_le`, `condLpNorm_yTildeErr_succ_le`),
     error-flow bound (`norm_coordTransform_arcFlowFrom_diff_le`,
     `condLpNorm_yTildeErr_succ_sub_yErr_le`), and mean-square error propagation
     (`lpNorm_yErr_succ_sq_le`).
4. **Main Convergence Theorem across Three Smoothness Regimes (Section 3.5 & Appendices C–D)**:
   - **First-order ($C^2$, $M$-Lipschitz $\nabla f$)**: $O(\sqrt{d}\,h^{3/2})$ global $L_2$ and
     $W_2$ bounds (`lpNorm_shiftedX_sub_uldX_low_le`, `exists_main_low_estimate`,
     `wassersteinEDist_toReal_shiftedX_low_le`), plus the $O(h_{\max})$ condition-number asymptotic
     (`mainConstC1_zero_eq_constLeadC1Rep`, `exists_mainConstC1_sub_constLeadC1Rep_le`).
   - **Second-order ($M_2$-Lipschitz $\nabla^2 f$)**: $O(d\,h^{5/2})$ global $L_2$ and $W_2$ bounds
     (`lpNorm_shiftedX_sub_uldX_med_le`, `exists_main_med_estimate`,
     `wassersteinEDist_toReal_shiftedX_med_le`).
   - **Third-order ($M_2$-Lipschitz $\nabla^2 f$ and $M_3$-Lipschitz $\nabla^3 f$)**:
     $O(d^{3/2}\,h^3)$ global $L_2$ and $W_2$ bounds exploiting the $O(d^{3/2}\,h^4)$
     conditional-mean local cancellation (`lpNorm_condExp_third_local_estimate`,
     `lpNorm_shiftedX_sub_uldX_high_le`, `exists_main_high_estimate`,
     `wassersteinEDist_toReal_shiftedX_high_le`).

Minor algebraic, typographical, and constant-transcription discrepancies identified during
line-by-line verification against `arXiv:2101.03446v2` are documented with machine-checked
witnesses under [Formalization Notes](#formalization-notes) (`ErrataExpansions.lean` and
`Errata.lean`).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2101.03446.lean` | Top-level umbrella re-exporting all 35 paper submodules |
| `Notation.lean` | Euclidean spaces `Euc d`, `Euc2 d`, `lpNorm`, `condLpNorm`, regularity classes (`HasC1ULDBounds`, `HasULDBounds`, `HasLipschitzHessian`, `HasLipschitzThirdDeriv`), operator-norm bounds on `hessianOperator` and `thirdDerivMap`, and scalar constants |
| `PreliminaryInequalities.lean` | Norm-sum, integral Jensen, unconditional/conditional Minkowski inequalities, `lpNorm_add_sq_trick`, and multilinear $L_p$ H\"older bounds (`lpNorm_linearMap_sub_mul_le`, `lpNorm_bilinearMap_sub_apply_le`) |
| `PiecewisePaths.lean` | Two-piece (`twoPiecePath`) and three-piece (`shiftedPiecewisePath`) linear paths, `brownianH`/`brownianK`/`brownianM`/`brownianN`, and iterated integral/combining identities |
| `BrownianIntegrals.lean` | Joint Gaussian law and mutual independence of $(W_{s,t}, H_{s,t}, K_{s,t})$ (`hk_st_laws_and_indep`) |
| `BrownianBridges.lean` | Piecewise and shifted Brownian bridges (`brownianBridgePiecewise`, `shiftedBrownianBridge`), $L_p$ scaling (`lpNorm_shiftedBrownianBridge_le`), and iterated integral identity (`iteratedIntegral_shiftedBrownianBridge_eq`) |
| `OUIntegrals.lean` | Ornstein–Uhlenbeck stochastic integrals (`ouWienerInt`, `ouDoubleInt`), combining laws, joint Gaussian covariance law (`ouIntegrals_joint_hasLaw`), and midpoint bisection (`randomizedMidpointBisection_isUniform`) |
| `Processes.lean` | Filtered $d$-dimensional Brownian motion (`IsFilteredBrownianVec`) and running-maximum $L_p$ integrability (`memLp_brownianRunningMax`) |
| `ULDProcess.lean` | Exact underdamped Langevin SDE drift/noise and pathwise global solution (`uldFlow`, `uldX`, `uldV`) |
| `GibbsMeasure.lean` | Coercivity, integrability, and probability normalization of `posGibbs`, `velGibbs`, and `uldGibbs` |
| `GradientMoments.lean` | Integration by parts under `posGibbs` and $L_2$/$L_4$ gradient moment bounds for $C^2$ potentials |
| `GaussianSmoothing.lean` | Gaussian-mollified potential `gaussianSmooth` preserving strong convexity and Lipschitz gradient bounds |
| `GaussianSmoothingBounds.lean` | $C^1$ potential $L_2$/$L_4$ gradient moment bounds (`integral_grad_sq_posGibbs`, `integral_grad_norm_four_posGibbs`) via mollification |
| `StationaryGibbsPrep.lean` | Phase-space diffusion matrices and test-function infrastructure for Kolmogorov stationarity |
| `StationaryGibbsIBP.lean` | Infinitesimal generator $\mathcal{L}$ integration-by-parts identity $\int \mathcal{L}\varphi\,d\pi = 0$ |
| `StationaryGibbsKolmogorov.lean` | Smooth-potential stationary invariance via Itô's formula and generator vanishing |
| `StationaryGibbs.lean` | Stationary law $(x_t, v_t) \sim \pi$ (`hasLaw_uldFlow_uldGibbs`, `hasLaw_uldX_posGibbs_filtered`) and global stationary $L_p$ bounds (`lpNorm_uldV_eq_filtered`, `lpNorm_grad_uldX_four_le_filtered`) |
| `GlobalGrowthBounds.lean` | Global velocity and local growth bounds (`lpNorm_arcV_le_of_hasLaw_uldGibbs_filtered`, `lpNorm_uldX_sub_le_filtered`, `lpNorm_arcX_sub_le_filtered`, `lpNorm_uldV_sub_le_filtered`, `lpNorm_arcV_sub_le_filtered`) |
| `ShiftedODEProcess.lean` | Time grids (`IsTimeGrid`, `constGrid`), `shiftedOdeField`, `arcFlowFrom`, `shiftedApprox`, `primeApprox`, `coordTransform`, and error processes `yErr`, `yTildeErr`, `yPrimeErr` |
| `ShiftedODEMoments.lean` | Stepwise $L_p$ envelopes and measurability of ULD/shifted-ODE differences |
| `DimensionFree.lean` | Grönwall helpers, `alphaValRep`, and exponential contractivity (`norm_coordTransform_arcFlowFrom_sub_le`, `condLpNorm_yTildeErr_succ_le`, `lpNorm_yTildeErr_succ_le`) |
| `ErrorPropagation.lean` | Error-flow bound (`constC1Rep`, `norm_coordTransform_arcFlowFrom_diff_le`, `condLpNorm_yTildeErr_succ_sub_yErr_le`) and error propagation (`lpNorm_yErr_succ_sq_le`) |
| `IntegralExpansions.lean` | Exact integral expansions (`arcV_sub_uldV_integral_expansion`, `grad_arcX_sub_uldX_integral_expansion`, `grad_uldX_expansion`, `grad_arcX_expansion`) |
| `TaylorExpansions.lean` | Fourth-order Taylor expansions for ULD and controlled ODEs (`uld_taylor_expansion`, `cde_taylor_expansion`) |
| `FirstOrderEstimates.lean` | Inside-step unconditional/conditional $L_p$ bounds (`lpNorm_inside_estimate`, `condLpNorm_inside_estimate`) |
| `FirstOrderMean.lean` | Conditional-expectation inside-step bounds (`lpNorm_condExp_inside_estimate`) |
| `FirstOrderGlobal.lean` | First-order local and constant-step global error bounds (`lpNorm_first_local_estimate`, `lpNorm_first_local_estimate_y`, `lpNorm_yErr_constGrid_low_le`, `lpNorm_yErr_constGrid_low_order_le`, `constLeadC1Rep`) |
| `Schemes.lean` | SORT (`sortStep`), SOFA (`sofaStep`, `det_fderiv_sofaStep_eq_exp`), log-ODE (`logOdeStep`), Strang (`strangStep`), OBABO (`obaboStep`), randomized midpoint (`randomizedMidpointStep`), left-point (`leftPointStep`), midpoint SORT (`sortMidpointStep`), and `strongErrorEstimator` (`tendsto_strongErrorEstimator_ae`) |
| `HessianLocal.lean` | Second-order gradient-integral bound under $M_2$-Lipschitz Hessian (`constC7Rep`, `lpNorm_grad_arcX_sub_uldX_integral_le`) |
| `HessianEstimates.lean` | Second-order local $O(d\,h^{7/2})$ and global $O(d\,h^{5/2})$ bounds (`lpNorm_second_local_estimate`, `lpNorm_second_local_estimate_y`, `lpNorm_yErr_constGrid_med_le`, `lpNorm_yErr_constGrid_med_order_le`) |
| `ThirdOrderTaylor.lean` | High-order gradient Taylor expansions and remainder estimates (`grad_uldX_high_order_taylor`, `grad_arcX_high_order_taylor`, `lpNorm_gradRemUld_le`, `lpNorm_gradRemArc_le`) |
| `ThirdOrderLocal.lean` | Conditional-mean gradient deviation bound (`lpNorm_condExp_grad_arcX_sub_uldX_le`) |
| `ThirdOrderGlobal.lean` | Third-order conditional-mean local bounds (`lpNorm_condExp_third_local_estimate`, `lpNorm_condExp_third_local_estimate_y`) and global $O(d^{3/2}\,h^3)$ $y$-bounds (`lpNorm_yErr_constGrid_high_sq_le`, `lpNorm_yErr_constGrid_high_order_le`) |
| `MainConvergence.lean` | Monotonicity of constants in $(d, h)$, **Theorem 3.7** (`lpNorm_shiftedX_sub_uldX_low_le`, `lpNorm_shiftedX_sub_uldX_med_le`, `lpNorm_shiftedX_sub_uldX_high_le`, `exists_main_low_estimate`, `exists_main_med_estimate`, `exists_main_high_estimate`), $W_2$ bounds (`wassersteinEDist_toReal_shiftedX_low_le`, `wassersteinEDist_toReal_shiftedX_med_le`, `wassersteinEDist_toReal_shiftedX_high_le`), and eq. `(3.22)` (`mainConstC1_zero_eq_constLeadC1Rep`, `exists_mainConstC1_sub_constLeadC1Rep_le`) |
| `ErrataExpansions.lean` | Witness potentials (`quadPotential`, `sinQuadPotential`) and machine-checked witnesses for Formalization Notes 1–4 |
| `Errata.lean` | `joint_standing_hypotheses_witness` and machine-checked witnesses/comparisons for Formalization Notes 5–12 |

## Source-to-Lean Correspondence

| Paper Reference (`arXiv:2101.03446v2`) | Lean 4 Declaration(s) (`Papers.arxiv_2101_03446`) |
| :--- | :--- |
| Section 1.2, Definition 1.1 (`def:shifted_ode`) & Section 2.4 | `shiftedOdeField`, `rescaledShiftedField`, `arcFlowFrom`, `shiftedStepMap`, `rescaledFlow_one_sub_eq_shiftedStepMap`, `shiftedApprox`, `shiftedX`, `shiftedV` |
| Section 1.2, Definition 1.2 (`def:sort_method`) & Section 3.3 | `sortStep`, `sortChain`, `sortStep_eq_literal`, `sortHamiltonianStep`, `sortStep_zero_zero_eq_sortHamiltonianStep` |
| Section 1.2, Definition 1.3 (`def:sofa_method`) & Section 3.4 | `sofaPhi`, `sofaFlowA`, `sofaFlowB`, `sofaStep`, `sofaChain`, `sofaStep_eq_forestRuth_composition`, `det_fderiv_sofaStep_eq_exp` |
| Section 2, eq. `(1.1)` (`eq:ULD`), exact ULD & Gibbs measure | `uldDrift`, `uldFlow`, `uldX`, `uldV`, `posGibbs`, `velGibbs`, `uldGibbs`, `hasLaw_uldFlow_uldGibbs`, `hasLaw_uldX_posGibbs_filtered` |
| Section 3.1, Theorem 3.1 (`thm:ULD_Taylor`) | `uldTaylorMainX`, `uldTaylorMainV`, `uldTaylorRemX`, `uldTaylorRemV`, `uld_taylor_expansion` |
| Section 3.1, Theorem 3.3 (`thm:CDE_Taylor`) | `cde_taylor_expansion` |
| Section 3.2, Theorem 3.4 (two-piece linear path, `L603–606`) | `twoPiecePath`, `twoPiecePath_integral`, `twoPiecePath_iterated_integral` |
| Section 3.2, Theorem 3.5 (`thm:hk_st`) & Theorem 3.6 (three-piece path, `L651–658`) | `brownianH`, `brownianK`, `hk_st_laws_and_indep`, `shiftedPiecewisePath`, `shiftedPiecewisePath_integral`, `shiftedPiecewisePath_iterated_integral` |
| Section 3.5, **Theorem 3.7** (`thm:the_estimates`, `eq:low_estimate`, `eq:med_estimate`, `eq:high_estimate`) | `lpNorm_shiftedX_sub_uldX_low_le`, `lpNorm_shiftedX_sub_uldX_med_le`, `lpNorm_shiftedX_sub_uldX_high_le`, `exists_main_low_estimate`, `exists_main_med_estimate`, `exists_main_high_estimate` |
| Section 3.5, Remark 3.8 ($W_2 \le L_2$ coupling, `L742–745`) & Table 1 | `wassersteinEDist_shiftedX_posGibbs_le`, `wassersteinEDist_toReal_shiftedX_low_le`, `wassersteinEDist_toReal_shiftedX_med_le`, `wassersteinEDist_toReal_shiftedX_high_le` |
| Section 3.5, eq. `(3.22)` leading constant asymptotic (`L758–760`) | `constLeadC1Rep`, `mainConstC1_zero_eq_constLeadC1Rep`, `exists_mainConstC1_sub_constLeadC1Rep_le` |
| Section 4, 5, 7, related ULD schemes & strong error estimator | `logOdeStep`, `logOdeStep_eq_shiftedStepMap_zero`, `strangStep`, `obaboStep`, `randomizedMidpointStep`, `leftPointStep`, `sortMidpointStep`, `strongErrorEstimator`, `tendsto_strongErrorEstimator_ae` |
| Appendix A, preliminary inequalities, bridges & expansions (Theorems A.1–A.13) | `norm_sum_rpow_le`, `norm_integral_rpow_le`, `lpNorm_add_le`, `lpNorm_integral_le`, `lpNorm_condExp_le`, `lpNorm_add_sq_trick`, `lpNorm_brownianBridge_le`, `lpNorm_shiftedBrownianBridge_le`, `hasLaw_H_add_six_K`, `iteratedIntegral_shiftedBrownianBridge_eq`, `arcV_sub_uldV_integral_expansion`, `grad_arcX_sub_uldX_integral_expansion`, `grad_uldX_expansion`, `grad_arcX_expansion` |
| Appendix B, contractivity, error flow & propagation (Theorems B.1, B.4, B.5) | `coordTransform`, `alphaValRep`, `norm_coordTransform_arcFlowFrom_sub_le`, `condLpNorm_yTildeErr_succ_le`, `constC1Rep`, `norm_coordTransform_arcFlowFrom_diff_le`, `condLpNorm_yTildeErr_succ_sub_yErr_le`, `lpNorm_yErr_succ_sq_le` |
| Appendix C, standard-assumption local, global & energy bounds (Theorems C.1–C.12) | `lpNorm_inside_estimate`, `condLpNorm_inside_estimate`, `lpNorm_condExp_inside_estimate`, `lpNorm_first_local_estimate`, `lpNorm_first_local_estimate_y`, `lpNorm_yErr_constGrid_low_le`, `lpNorm_yErr_constGrid_low_order_le`, `lpNorm_uldV_eq_filtered`, `lpNorm_arcV_le_of_hasLaw_uldGibbs_filtered`, `lpNorm_grad_uldX_two_le_filtered`, `lpNorm_grad_uldX_four_le_filtered`, `lpNorm_uldX_sub_le_filtered`, `lpNorm_arcX_sub_le_filtered`, `lpNorm_uldV_sub_le_filtered`, `lpNorm_arcV_sub_le_filtered` |
| Appendix D.1, Lipschitz-Hessian estimates (Theorems D.1, D.4–D.7, Corollary D.8) | `lpNorm_linearMap_sub_mul_le`, `lpNorm_grad_arcX_sub_uldX_integral_le`, `lpNorm_second_local_estimate`, `lpNorm_second_local_estimate_y`, `lpNorm_yErr_constGrid_med_le`, `lpNorm_yErr_constGrid_med_order_le` |
| Appendix D.2, Lipschitz-third-derivative estimates (Theorems D.2, D.9–D.13, Corollary D.14) | `lpNorm_bilinearMap_apply_le`, `lpNorm_bilinearMap_sub_apply_le`, `grad_uldX_high_order_taylor`, `grad_arcX_high_order_taylor`, `lpNorm_gradRemUld_le`, `lpNorm_gradRemArc_le`, `lpNorm_condExp_grad_arcX_sub_uldX_le`, `lpNorm_condExp_third_local_estimate`, `lpNorm_condExp_third_local_estimate_y`, `lpNorm_yErr_constGrid_high_sq_le`, `lpNorm_yErr_constGrid_high_order_le` |
| Appendix E, generating & combining Brownian/OU integrals (Theorems E.2, E.3, Corollary E.4, Theorem E.5, Steps 1–4) | `brownianM_combine`, `brownianN_combine`, `brownianM_eq`, `brownianN_eq`, `ouIntegrals_joint_hasLaw`, `ouDoubleInt_decomposition_and_indep`, `ouWienerInt_combine`, `ouDoubleInt_combine`, `randomizedMidpointBisection_isUniform`, `randomizedMidpoint_ouIntegrals_step4` |

## Formalization Notes

During line-by-line formalization of **James Foster, Terry Lyons, and Harald Oberhauser**, *"The
shifted ODE method for underdamped Langevin MCMC"* (`arXiv:2101.03446v2`,
`Shifted_ODE_Method_for_Underdamped_Langevin_MCMC.tex`), minor algebraic, typographical, indexing,
and constant-transcription discrepancies were identified. None affect the asymptotic convergence rates
$O(\sqrt{d}\,h^{3/2})$, $O(d\,h^{5/2})$, or $O(d^{3/2}\,h^3)$ of Theorem 3.7 (`thm:the_estimates`)
or the quasi-symplectic structure of SOFA.

A joint standing-hypothesis witness verifying simultaneous satisfiability of all potential,
contraction, and measure assumptions (`HasULDBounds`, `HasLipschitzHessian`,
`HasLipschitzThirdDeriv`, `0 < alphaValRep`, `IsProbabilityMeasure`, and positivity of the global
constants) is provided in `Papers.arxiv_2101_03446.joint_standing_hypotheses_witness`.

### Note 1 — Single integral of the two-piece linear path (`Section 3.2`, `.tex` line 605)

- **Source text (`L602–606`)**: For the two-piece linear path $X : [s, t] \to \mathbb{R}^d$ joining
  $X_s$ to $X_a = X_s + b$ on $[s, a]$ and $X_a$ to $X_t = X_s + c$ on $[a, t]$ ($X_t = c$ when
  $X_s = 0$, $s < a < t$), line 605 prints
  $$\int_s^t (X_r - X_s)\,dr = \frac{1}{2}(t - s)(b + c).$$
- **Adjustment**: Integrating $(X_r - X_s)$ piecewise over $[s, a]$ (average $\frac{1}{2}b$) and
  $[a, t]$ (average $\frac{1}{2}(b + c)$) gives
  $$\frac{1}{2}(a - s)b + \frac{1}{2}(t - a)(b + c) = \frac{1}{2}(t - s)b + \frac{1}{2}(t - a)c,$$
  which differs from $\frac{1}{2}(t - s)(b + c)$ unless $a = s$ (note that $(t - a)$ replaces
  $(t - s)$ on $c$).
- **Lean declarations**:
  - Discrepancy witness: `Papers.arxiv_2101_03446.errata_twoPiecePath_integral_ne_literal`
  - Repaired identity: `Papers.arxiv_2101_03446.twoPiecePath_integral`

### Note 2 — Basepoint offset $+W_s$ on $(s, t)$ in the three-piece path (`Section 3.2`, `.tex` lines 654–657)

- **Source text (`L652–657`)**: The displayed piecewise definition of $X_r$ sets $X_r = W_s$ at
  $r = s$ and $X_r = W_t$ at $r = t$, while writing
  $X_r = (H_{s,t} + 6K_{s,t}) + \frac{r - s}{t - s}(W_{s,t} - 12K_{s,t})$ for $r \in (s, t)$ without
  adding the basepoint $W_s$.
- **Adjustment**: Including $+W_s$ on $r \in (s, t)$ ensures $X_r - X_s = (H_{s,t} + 6K_{s,t}) +
  \frac{r - s}{t - s}(W_{s,t} - 12K_{s,t})$ whenever $W_s \ne 0$, matching the increment and iterated
  integrals of $W$ on $[s, t]$.
- **Lean declarations**:
  - Literal definition & witness: `Papers.arxiv_2101_03446.literalThreePiecePath`,
    `Papers.arxiv_2101_03446.errata_literalThreePiecePath_integral_ne`
  - Repaired path & identities: `Papers.arxiv_2101_03446.shiftedPiecewisePath`,
    `Papers.arxiv_2101_03446.shiftedPiecewisePath_integral`,
    `Papers.arxiv_2101_03446.shiftedPiecewisePath_iterated_integral`

### Note 3 — High-order stochastic and CDE Taylor expansions (`Section 3.1`, `.tex` lines 536 & 576)

1. **Theorem 3.1 (`thm:ULD_Taylor`, `eq:complex_v_remainder`, `L536`)**:
   - Line 536 prints $-u\int_s^t \int_s^{r_1} \int_s^{r_2} \big(\nabla^3 f(x_{r_3})(v_{r_3}, v_{r_2})
     - \nabla^3 f(x_s)(v_s, v_s)\big)\,dr_3\,dr_2\,dr_1$ alongside the separate integral
     $-\sigma u \int_s^t \int_s^{r_1} \int_s^{r_2} \big(\nabla^3 f(x_{r_3})(v_{r_3}, W_{s,r_2}) -
     \nabla^3 f(x_s)(v_s, W_{s,r_2})\big)\,dr_3\,dr_2\,dr_1$. Because $v_{r_2} = v_s + (v_{r_2} -
     v_s - \sigma W_{s,r_2}) + \sigma W_{s,r_2}$, writing $v_{r_2}$ in the first integral
     double-counts $-\sigma u \int\!\!\!\int\!\!\!\int \nabla^3 f(x_{r_3})(v_{r_3}, W_{s,r_2})$.
   - **Lean declarations**: `Papers.arxiv_2101_03446.uldTaylorRemVLiteral`,
     `Papers.arxiv_2101_03446.uldTaylorRemVLiteral_sub_uldTaylorRemV`,
     `Papers.arxiv_2101_03446.errata_uld_taylor_literal_remV_false`, and repaired
     `Papers.arxiv_2101_03446.uld_taylor_expansion`.
2. **Theorem 3.3 (`thm:CDE_Taylor`, `L576`)**:
   - Line 576 prints $\overline{x}_t = \overline{x}_s + \overline{x}_s h - \cdots$ in place of
     $\overline{x}_s + \overline{v}_s h - \cdots$.
   - **Lean declarations**: `Papers.arxiv_2101_03446.cdeTaylorLiteralMainX`,
     `Papers.arxiv_2101_03446.cdeTaylorLiteralMainX_sub_uldTaylorMainX`,
     `Papers.arxiv_2101_03446.errata_cde_taylor_literal_xs_h_false`, and repaired
     `Papers.arxiv_2101_03446.cde_taylor_expansion`.

### Note 4 — Signs on triple integrals in Theorem A.11 (`Appendix A`, `.tex` lines 1297–1298)

- **Source text (`L1296–1298`)**: Theorem A.11 (`thm:v_integral_expansion`) states
  $$\int_{t_n}^{t_{n+1}} (\widetilde{v}_r - v_r)\,dr + \sigma h_n(H_n + 6K_n)
    = \gamma^2 \!\int\!\!\!\int\!\!\!\int (v_{r_3} - \widetilde{v}_{r_3})
      + u \!\int\!\!\!\int (\nabla f(x_{r_2}) - \nabla f(\widetilde{x}_{r_2}))
      + \tfrac{1}{6}\gamma^2\sigma h_n^3(H_n + 6K_n)
      + \gamma u \!\int\!\!\!\int\!\!\!\int (\nabla f(x_{r_3}) - \nabla f(\widetilde{x}_{r_3})).$$
- **Adjustment**: In the proof (`L1314–1319`), expanding the double integral
  $+\gamma \int_{t_n}^{t_{n+1}} \int_{t_n}^t (v_s - \widetilde{v}_s - \sigma B_{t_n, s} -
  12\sigma K_n \frac{s - t_n}{h_n})\,ds\,dt$ by substituting $v_s - \widetilde{v}_s$ (`L1304–1305`)
  introduces $-\gamma$ from the velocity drift and $-u$ from the gradient drift, giving both
  triple-integral coefficients the negative signs $-\gamma^2$ and $-\gamma u$ (leaving $+u$ on the
  double integral and $+\frac{1}{6}\gamma^2\sigma h_n^3(H_n + 6K_n)$ unchanged). All downstream
  triangle-inequality norm bounds take absolute values of these terms and are unaffected.
- **Lean declarations**:
  - Difference identity & polynomial-path witness:
    `Papers.arxiv_2101_03446.v_integral_expansion_literal_sub_lhs`,
    `Papers.arxiv_2101_03446.errata_v_integral_expansion_literal_false`
  - Repaired expansion: `Papers.arxiv_2101_03446.arcV_sub_uldV_integral_expansion`

### Note 5 — Contraction rate $\alpha$ (`min` vs `max`) and implicit $\alpha > 0$ (`L724–740`, `L759`, `L1415`, `L1451–1455`, `L1682`, `L2031`, `L2228`)

- **Source text (`L731`, `L759`, `L1415`, `L1451–1455`)**: In Theorem B.1 (`thm:exp_contract`, `Appendix B`),
  bounding a quadratic form below via $x^\top S x \ge \alpha_{\min} \|x\|^2$ requires the
  **minimum** of the two diagonal blocks after completing the square (`L1445–1451`),
  $$\alpha^{\mathrm{rep}} = \frac{\min\big((\gamma - \lambda)^2 - uM,\; um - \lambda^2\big)}
    {\gamma - 2\lambda},$$
  whereas `.tex` lines 731, 759, 1415, and 1451–1455 print $\max\big((\gamma - \lambda)^2 - uM,\;
  um - \lambda^2\big)$. For instance, at $\gamma = 2, u = 5, m = M = 1, \lambda = 0$, the printed
  $\max$ gives $+\frac{5}{2} > 0$ even though the linear ODE matrix $\bigl(\begin{smallmatrix} 0 & 1 \\
  -5 & -2 \end{smallmatrix}\bigr)$ in $P_{0,2}$-coordinates strictly expands initial vectors along
  $(1, -2)^\top$. Correspondingly, the leading constant $c_1$ in eq. `(3.22)` (`L759`) divides by
  $\min((\gamma - \lambda)^2 - uM,\; um - \lambda^2)$ (`constLeadC1Rep`). In addition, Theorem 3.7
  (`L724–740`) and Theorems C.8 (`thm:const_step_low_estimate`, `L1682`), D.7 (`thm:const_step_med_estimate`,
  `L2031`), and D.13 (`thm:const_step_high_estimate`, `L2228`) implicitly require contraction positivity
  $\alpha^{\mathrm{rep}} > 0$ (so $1/\alpha^{\mathrm{rep}} > 0$ and $1 - e^{-\alpha^{\mathrm{rep}} h} > 0$);
  this is stated explicitly as `(hα : 0 < alphaValRep γ u m M lam)` in Lean.
- **Lean declarations**:
  - Discrepancy & flow witnesses: `Papers.arxiv_2101_03446.alphaValRep_lt_alphaVal`,
    `Papers.arxiv_2101_03446.constLeadC1_ne_constLeadC1Rep`,
    `Papers.arxiv_2101_03446.errata_exp_contract_literal_alphaVal_false`
  - Repaired definitions & theorems: `Papers.arxiv_2101_03446.alphaValRep`,
    `Papers.arxiv_2101_03446.constLeadC1Rep`,
    `Papers.arxiv_2101_03446.norm_coordTransform_arcFlowFrom_sub_le`,
    `Papers.arxiv_2101_03446.condLpNorm_yTildeErr_succ_le`,
    `Papers.arxiv_2101_03446.mainConstC1_zero_eq_constLeadC1Rep`

### Note 6 — Initial position discrepancy in Theorem B.4 (`Appendix B`, `.tex` line 1475)

- **Source text (`L1468–1476`, proof `L1483–1504`)**: Theorem B.4 (`thm:error_flow`) assumes no equality of
  initial positions $x_{t_n}$ and $\widetilde{x}_n$. At line 1484 of the proof,
  $\nabla f(\widehat{x}_r^n) - \nabla f(\wideparen{x}_r^n)$ is bounded using only
  $\int_{t_n}^r \|\widehat{v}_w^n - \wideparen{v}_w^n\|$, omitting the initial position difference
  $M\|\widetilde{x}_n - x_{t_n}\| \le \frac{M}{\eta - \lambda}\|y_n\|$.
- **Adjustment**: Retaining the $M\|\widetilde{x}_n - x_{t_n}\|$ term adds
  $\frac{2uM}{\eta - \lambda}\big(1 + \frac{1}{2}(\gamma + uMh)h e^{\gamma h + \frac{1}{2}uMh^2}\big)$
  to $C_1^{(h)}$ (`constC1Rep`), which preserves $C_1^{\mathrm{rep}}(h) = O(1)$ as $h \downarrow 0$
  and leaves all global convergence orders unchanged.
- **Lean declarations**:
  - Comparison & ODE flow witness: `Papers.arxiv_2101_03446.constC1_lt_constC1Rep`,
    `Papers.arxiv_2101_03446.errata_error_flow_literal_constC1_false`
  - Repaired constant & theorems: `Papers.arxiv_2101_03446.constC1Rep`,
    `Papers.arxiv_2101_03446.norm_coordTransform_arcFlowFrom_diff_le`,
    `Papers.arxiv_2101_03446.condLpNorm_yTildeErr_succ_sub_yErr_le`,
    `Papers.arxiv_2101_03446.lpNorm_yTildeErr_succ_sub_yErr_le`

### Note 7 — Noise factor $\sigma$ in $C_4^{(d,p,h)}$ (`Appendices C–D`, `.tex` lines 1558, 1747, 1833)

- **Source text (`L1558`, proof `L1586–1590`)**: In Theorem C.1 (`thm:inside_estimate`), the Brownian
  bridge contribution in $\widetilde{v}_r - v_r$ (`L1305`) carries the prefactor $\sigma =
  \sqrt{2\gamma u}$: $\|\sigma \widetilde{B}_{t_n, r}\|_{L_p} = \|\sigma(B_{t_n, r} +
  12\frac{r - t_n}{h_n}K_n)\|_{L_p} \le \sigma C_B^{(d,p)} \sqrt{d(r - t_n)}$, whereas the
  displayed formula for $C_4^{(d,p,h)}$ at line 1558 (and its
  propagated occurrences in $C_{|\widetilde{v}|}$ at `L1747` and $C_{\widetilde{v}}$ at `L1833`)
  writes $C_B^{(d,p)}$ without $\sigma$. When $\sigma > 1$ (e.g. $\gamma = 1, u = 50, \sigma = 10$),
  evaluating at $r = t_1 = h$ (where the bridge vanishes and the leading term is
  $12\sigma K_0$ of $L_2$-norm $2\sqrt{5}\,h^{1/2}$) exceeds $(1 + \frac{1}{\sqrt{5}})h^{1/2} + O(h^{3/2})$.
- **Lean declarations**:
  - Comparison & stochastic $L_2$ witness:
    `Papers.arxiv_2101_03446.constC4Paper_lt_constC4Rep_of_one_lt_sigma`,
    `Papers.arxiv_2101_03446.errata_first_estimates_literal_constC4Paper_false`
  - Repaired constants & theorem: `Papers.arxiv_2101_03446.constC4Rep`,
    `Papers.arxiv_2101_03446.constCAbsWVRep`, `Papers.arxiv_2101_03446.constCWVRep`,
    `Papers.arxiv_2101_03446.lpNorm_inside_estimate`

### Note 8 — Substitution of $C_3$ vs $C_2$ in $C_6$ (`Appendix C`, `.tex` lines 1642, 1662, 1672)

- **Source text (`L1642`, `L1662–1663`, `L1672`)**: In Theorem C.5 (`thm:first_local_estimate`) and
  Theorem C.6 (`thm:first_local_estimate_y`), bounding the double gradient integral
  $(\gamma - \lambda)u\iint \|\nabla f(x_{r_2}) - \nabla f(\widetilde{x}_{r_2})\|_{L_p}$ uses the
  position bound $\|x_{r_2} - \widetilde{x}_{r_2}\|_{L_p} \le C_3^{(d,p,h_n)}\sqrt{dh_n}(r_2 - t_n)$
  (`L1551`), integrating to $\frac{1}{6}(\gamma - \lambda)uM C_3^{(d,p,h_n)} \sqrt{d}\,h_n^{7/2}$,
  whereas lines 1642, 1662, and 1672 print $C_2^{(d,p,h_n)}$ in that slot.
- **Lean declarations**:
  - Comparison theorems: `Papers.arxiv_2101_03446.constC6Lam_lt_constC6LamRep`,
    `Papers.arxiv_2101_03446.constC6_lt_constC6Rep`
  - Repaired constants & theorems: `Papers.arxiv_2101_03446.constC6LamRep`,
    `Papers.arxiv_2101_03446.constC6Rep`, `Papers.arxiv_2101_03446.lpNorm_first_local_estimate`,
    `Papers.arxiv_2101_03446.lpNorm_first_local_estimate_y`

### Note 9 — Subscripts $C_7$ vs $C_6$ and $C_8$ vs $C_7$ in Appendix D.1 (`.tex` lines 2022, 2036, 2053)

- **Source text (`L2016–2054`)**:
  1. Theorem D.6 (`thm:second_local_estimate_y`, `L2022`) derives the $(\lambda, \eta)$-transformed
     second-order local error from Theorem D.5 (`thm:second_local_estimate`, `L1982–1990`), whose
     leading $h_n^{7/2}$ coefficient is $u C_7^{(d,h_n)}$ (multiplied by $2$ from
     $\|v\| + \|\eta x + v\| \le 2\|v\| + \eta\|x\|$), but line 2022 prints $2u C_6^{(d,h_n)}$
     (which does not depend on the Hessian Lipschitz constant $M_2$).
  2. Theorem D.7 (`thm:const_step_med_estimate`, `L2036`) and Corollary D.8 (`cor:hessian_order`,
     `L2053`) similarly print $C_7$ in place of $C_8$, even though the proof (`L2045`) explicitly
     invokes Theorem D.6 (`thm:second_local_estimate_y`, whose constant is $C_8$, `constC8YRep`).
- **Lean declarations**:
  - Comparison witnesses: `Papers.arxiv_2101_03446.constC8Paper_lt_constC8YRep_of_large_M2`,
    `Papers.arxiv_2101_03446.constC7Rep_lt_constC8YRep`,
    `Papers.arxiv_2101_03446.constC7_lt_constC8YRep_at_witness`
  - Repaired constant & theorems: `Papers.arxiv_2101_03446.constC8YRep`,
    `Papers.arxiv_2101_03446.lpNorm_second_local_estimate_y`,
    `Papers.arxiv_2101_03446.lpNorm_yErr_constGrid_med_le`,
    `Papers.arxiv_2101_03446.lpNorm_yErr_constGrid_med_order_le`

### Note 10 — Constant coefficients in Theorem D.10 ($C_9$) and Theorem D.13 ($C_{11}$) (`Appendix D.2`, `.tex` lines 2136–2137, 2167–2169, & 2237)

1. **Theorem D.10 (`thm:fx_third_estimate`, `L2136–2137`, proof `L2147–2171`)**:
   - In the proof of Theorem D.10, the first double integral $\int_{t_n}^t \int_{t_n}^s \nabla^3 f(x_{t_n})(\widetilde{v}_q - v_{t_n} + \sigma(H_n + 6K_n), \widetilde{v}_s - v_{t_n} + \sigma(H_n + 6K_n))\,dq\,ds$ (`L2163`) uses $\|\widetilde{v}_q - v_{t_n}\|_{L_4} \le C_{\widetilde{v}}^{\mathrm{rep}}(4)\sqrt{d(q - t_n)}$ and $\|\sigma(H_n + 6K_n)\|_{L_4} = \sigma C_K(4)\sqrt{dh_n}$, while the $-v_q + v_{t_n}$ term (`L2166`) uses $\|v_q - v_{t_n}\|_{L_4} \le C_v(4)\sqrt{d(q - t_n)}$. Integrating over $[t_n, s] \times [t_n, t]$ produces coefficients $\frac{2}{3} C_{\widetilde{v}}^{\mathrm{rep}}(4)(\sigma C_K(4))$, $\frac{1}{2}(\sigma C_K(4))^2$, and $\frac{2}{9} C_v(4)^2$ (`constC9Rep`), whereas lines 2136 and 2167–2169 print $\frac{14}{25} C_{\widetilde{v}} C_K$, $\frac{1}{2} C_K^2$ (missing $\sigma$), and $\frac{1}{6} C_v^2$. In addition, lines 2137 and 2169 print an unbound $C_5(p)$ in the $M$-term (which is evaluated in $\|\cdot\|_{L_2}$, forcing $p = 2$, `constC5 d 2`).
2. **Theorem D.13 (`thm:const_step_high_estimate`, `L2237` vs proof `L2263–2277`)**:
   - Because Appendix D uses the symbol $C_8$ both for the second-order local $y$-constant in
     Theorem D.6 (`thm:second_local_estimate_y`, `L2022`, `constC8YRep`) and for the
     third-derivative Taylor remainder constant in Theorem D.9 (`thm:high_order_taylor`,
     `L2096–2097`, `constC8Third`), line 2263 of the proof bounds
     $\|y_{n+1}'\|_{L_2} \le C_8 d h^{7/2}$ using Theorem D.6 (`constC8YRep`) and also
     squares $C_1(h) \|y_{n+1}'\|_{L_2}$ in the third term, whereas line 2237 omits the
     $(C_8^{\mathrm{rep}})^2$ factor in the third summand of $C_{11}$ (`constC11FullRep`).
- **Lean declarations**:
  - Comparison theorems: `Papers.arxiv_2101_03446.constC9_lt_constC9Rep`,
    `Papers.arxiv_2101_03446.constC11Paper_lt_constC11FullRep`
  - Repaired constants & theorems: `Papers.arxiv_2101_03446.constC9Rep`,
    `Papers.arxiv_2101_03446.constC10Rep`, `Papers.arxiv_2101_03446.constC11FullRep`,
    `Papers.arxiv_2101_03446.lpNorm_condExp_grad_arcX_sub_uldX_le`,
    `Papers.arxiv_2101_03446.lpNorm_yErr_constGrid_high_order_le`

### Note 11 — Phase-volume Jacobian determinant of SOFA in dimension $d$ (`Section 3.4`, `.tex` line 718)

- **Source text (`L705–719`)**: Checking Definition 2.1 of Milstein, Repin, and Tretyakov (2002) for
  the $2d$-dimensional SOFA map $(\overrightarrow{x}_n, \overrightarrow{v}_n) \mapsto
  (\overrightarrow{x}_{n+1}, \overrightarrow{v}_{n+1})$ on $\mathbb{R}^d \times \mathbb{R}^d$, lines
  715–718 compute the Jacobian determinant as a six-factor chain-rule product of intermediate
  split-step Jacobians,
  $$\frac{D(\overrightarrow{x}_{n+1}, \overrightarrow{v}_{n+1})}{D(\overrightarrow{x}_n, \overrightarrow{v}_n)}
    = 1 \cdot e^{-\gamma(\frac{1}{2}+\phi)h_n} \cdot e^{\gamma\phi h_n} \cdot e^{\gamma\phi h_n}
      \cdot e^{-\gamma(\frac{1}{2}+\phi)h_n} \cdot 1
    = e^{-\gamma h_n}.$$
- **Adjustment**: Each velocity-update stage acts on a $d$-dimensional momentum block
  $\mathbb{R}^d$, so each $e^{\gamma c h_n}$ factor should be $(e^{\gamma c h_n})^d =
  e^{\gamma c d h_n}$, yielding the $d$-dimensional phase-volume determinant $e^{-\gamma d h_n}$.
  Crucially, $e^{-\gamma d h_n}$ remains strictly independent of $(\overrightarrow{x}_n,
  \overrightarrow{v}_n)$, so SOFA satisfies the phase-volume contractivity condition of
  quasi-symplecticity in every dimension $d \ge 1$.
- **Lean declarations**:
  - Dimension-$d$ comparison witness ($d \ge 2$):
    `Papers.arxiv_2101_03446.errata_sofaStep_det_ne_literal_exp`
  - Repaired determinant theorem: `Papers.arxiv_2101_03446.det_fderiv_sofaStep_eq_exp`

### Note 12 — Hessian integral expansion (`L1332`, `L1931`) and step-index typography (`L1668`, `L2018`)

- **Hessian integral expansion (Theorem A.12, `L1332` & Theorem D.4, `L1931`)**:
  Line 1332 prints $\nabla^2 f(x_s)$ in the fourth double integral instead of $\nabla^2 f(\wideparen{x}_s^n)$
  (which is the integrand derived in the proof at `L1354`). Correspondingly, line 1931 (`C_7`) swaps
  $C_x(4)$ and $C_{\wideparen{x}}(4)$ between terms 2 and 3. Both are repaired in
  `grad_arcX_sub_uldX_integral_expansion` and `constC7Rep` (together with the `constC4Rep` factor
  from Note 7; see `constC7_lt_constC7Rep_of_M2_zero`).
- **Step-index typography (Theorem C.6, `L1668` & Theorem D.6, `L2018`)**:
  Lines 1668 and 2018 write $y_n'$ in place of $y_{n+1}'$ for the local error over $[t_n, t_{n+1}]$
  with step size $h_n$ (matching the proof invocation at `L2263`); formalized with $y_{n+1}'$ in
  `lpNorm_first_local_estimate_y` and `lpNorm_second_local_estimate_y`.

### Note 13 — Midpoint assumption $u = \frac{1}{2}(s + t)$ in Appendix E Step 1 (`.tex` lines 2461–2466)

- **Source text (`L2461–2466`)**: Step 1 of the randomized midpoint bisection procedure splits
  $[s, t]$ at $u \in (s, t)$ and selects between $X \sim U[s, u]$ and $Y \sim U[u, t]$ using an
  independent Rademacher variable $R \in \{-1, 1\}$ ($\mathbb{P}(R = 1) = \mathbb{P}(R = -1) = \frac{1}{2}$)
  to form a uniform sample $Z \sim U[s, t]$.
- **Adjustment**: Equal mixing weights $(\frac{1}{2}, \frac{1}{2})$ yield $Z \sim U[s, t]$ if and
  only if $u = \frac{1}{2}(s + t)$ is the midpoint of $[s, t]$ (otherwise the resulting density on
  $[s, u]$ is $\frac{1}{2(u - s)} \ne \frac{1}{t - s}$). The formalization makes $u = \frac{1}{2}(s + t)$
  explicit in `Papers.arxiv_2101_03446.randomizedMidpointBisection_isUniform`.

### Note 14 — Minor source typographical conventions (`L270`, `L394–399`, `L410`)

- **Gibbs density velocity sign (§2.2, `L410`)**: Line 410 prints $e^{-f(x) + \frac{1}{2u}\|v\|_2^2}$
  in place of the integrable Gibbs density $e^{-f(x) - \frac{1}{2u}\|v\|_2^2}$ (matching §1, `L93`);
  `uldGibbs` uses the negative sign.
- **Discrete Lévy area increment (Definition 1.1, `L270`)**: Line 270 prints $W_t - W_{t_{n+1}}$
  instead of $W_t - W_{t_n}$ inside $K_n$; `brownianK` uses $W_t - W_{t_n}$ (matching §2.4, `L406`).
- **Derivative-Lipschitz domains & constant (eqs. `(2.3)`–`(2.4)`, `L394–399`)**: Lines 394–399
  write $x, y \in \mathbb{R}^{d \times d}$ / $\mathbb{R}^{d \times d \times d}$ and $M_2$ in
  eq. `(2.4)`; `HasLipschitzHessian` and `HasLipschitzThirdDeriv` take $x, y \in \mathbb{R}^d$ and
  Lipschitz constant $M_3$ in eq. `(2.4)`.

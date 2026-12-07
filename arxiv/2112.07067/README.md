# Dynamic Learning of Correlation Potentials for a Time-Dependent Kohn-Sham System

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical derivations, propagator calculus, and discrete adjoint systems from `arXiv:2112.07067v2`.

## Formalization Notes

1. **Penultimate-step Jacobian evaluation point in the delay-difference adjoint equation (`adjtdks.tex`, Section 2, Equation (14b))**:
   - **Statement in `arXiv:2112.07067v2`**: In the two-step memory Lagrangian (Equation (13)), the constraint sum runs over $k = 1, \dots, K-1$ with terms
     $$[\boldsymbol{\lambda}_{k+1}^R]^T \bigl(\boldsymbol{\phi}_{k+1}^R - \boldsymbol{F}_{\Delta t}^R(\boldsymbol{\phi}_k, \boldsymbol{\phi}_{k-1}; \boldsymbol{\theta})\bigr) + [\boldsymbol{\lambda}_{k+1}^I]^T \bigl(\boldsymbol{\phi}_{k+1}^I - \boldsymbol{F}_{\Delta t}^I(\boldsymbol{\phi}_k, \boldsymbol{\phi}_{k-1}; \boldsymbol{\theta})\bigr).$$
     For the final constraint index $k = K-1$, $\boldsymbol{F}_{\Delta t}$ is evaluated at $(\boldsymbol{\phi}_{K-1}, \boldsymbol{\phi}_{K-2}; \boldsymbol{\theta})$, which matches the general recurrence (Equation (14c)) at $k = K-1$ (with $\boldsymbol{\lambda}_{K+1} = 0$). However, Equation (14b) writes
     $$\boldsymbol{\lambda}_{K-1} = 4\bigl[(2|\boldsymbol{\phi}_{K-1}|^2 - \tilde{\boldsymbol{n}}_{K-1}) \circ \boldsymbol{\phi}_{K-1}\bigr] + [\boldsymbol{\lambda}_K^R]^T \nabla_{\boldsymbol{\phi}}\boldsymbol{F}_{\Delta t}^R(\boldsymbol{\phi}_K, \boldsymbol{\phi}_{K-1}; \boldsymbol{\theta}) + [\boldsymbol{\lambda}_K^I]^T \nabla_{\boldsymbol{\phi}}\boldsymbol{F}_{\Delta t}^I(\boldsymbol{\phi}_K, \boldsymbol{\phi}_{K-1}; \boldsymbol{\theta}),$$
     evaluating $\nabla_{\boldsymbol{\phi}}\boldsymbol{F}_{\Delta t}$ at $(\boldsymbol{\phi}_K, \boldsymbol{\phi}_{K-1}; \boldsymbol{\theta})$ rather than $(\boldsymbol{\phi}_{K-1}, \boldsymbol{\phi}_{K-2}; \boldsymbol{\theta})$.
   - **Counterexample**: When $\nabla_{\boldsymbol{\phi}}\boldsymbol{F}_{\Delta t}$ varies with the state (as in the nonlinear TDKS propagator), evaluating $\nabla_{\boldsymbol{\phi}}\boldsymbol{F}_{\Delta t}$ at $(\boldsymbol{\phi}_K, \boldsymbol{\phi}_{K-1}; \boldsymbol{\theta})$ produces an incorrect multiplier $\boldsymbol{\lambda}_{K-1}$ and violates both Lagrangian stationarity and the parameter gradient identity (Equation (15)). In `Papers/arxiv_2112_07067/MemoryAdjoint.lean`, `Papers.arxiv_2112_07067.erratum_lambKm1_counterexample` exhibits a concrete $K = 3$, $J = 0$ trajectory ($F^R(\phi, \phi'; \theta) = \theta (\phi^R)^2$, $F^I = 0$, $\phi_0 = 0$, $\phi_1 = 2$, $\tilde{n} = 0$, $\theta = 1$) where the true reduced-loss derivative at $\theta = 1$ is $1574912$, the stationary multiplier at $k = K-1 = 2$ is $\lambda_2^R = 262656$ (yielding gradient $1574912$), whereas the printed formula (`printedLambKm1`) evaluates $\nabla_{\phi} F^R$ at $(\phi_3, \phi_2; 1) = (16, 4; 1)$ and yields $\lambda_{2,\mathrm{printed}}^R = 1049088 \neq 262656$ and gradient $4720640 \neq 1574912$.
   - **Formalization**: Evaluating $\nabla_{\boldsymbol{\phi}}\boldsymbol{F}_{\Delta t}$ at $(\boldsymbol{\phi}_{K-1}, \boldsymbol{\phi}_{K-2}; \boldsymbol{\theta})$ in `memoryAdjointRecursion_penultimate` restores exact stationarity (`memoryAdjoint_stationarity`) and the reduced parameter gradient identity (`hasFDerivAt_memoryReducedLoss`).

2. **Fixed initial states and admissible variation range for the two-step memory Lagrangian (`adjtdks.tex`, Section 2, immediately following Equation (13), vs. Appendix A.2)**:
   - **Statement in `arXiv:2112.07067v2`**: Immediately after Equation (13), Section 2 states that Equations (14a)–(14c) are obtained by setting $\delta \mathscr{L} = 0$ for all variations $\delta\boldsymbol{\phi}_k^R$ and $\delta\boldsymbol{\phi}_k^I$ for $k \geq 1$. However, as described in Appendix A.2 (*Initializing TDKS Simulations with Memory*), the two-step memory dynamics $\boldsymbol{\phi}_{k+1} = \boldsymbol{F}_{\Delta t}(\boldsymbol{\phi}_k, \boldsymbol{\phi}_{k-1}; \boldsymbol{\theta})$ ($k = 1, \dots, K-1$) fix both initial states $\boldsymbol{\phi}_0$ and $\boldsymbol{\phi}_1$. Consistently, the constraint sum in Equation (13) starts at $k = 1$ (so $\boldsymbol{\lambda}_1$ does not appear in $\mathscr{L}$ to cancel the $k = 1$ variation).
   - **Formalization**: Consistent with Appendix A.2, `memoryAdjoint_stationarity` and `hasFDerivAt_memoryReducedLoss` in `Papers/arxiv_2112_07067/MemoryAdjoint.lean` require $\delta\boldsymbol{\phi}_0 = \delta\boldsymbol{\phi}_1 = 0$ (free state variations for $k \geq 2$), which ensures exact stationarity of the two-step memory Lagrangian and yields the reduced parameter gradient identity (Equation (15)).

## Source & Attribution

- **Title**: *Dynamic Learning of Correlation Potentials for a Time-Dependent Kohn-Sham System*
- **Author(s)**: Harish S. Bhat, Kevin Collins, Prachi Gupta, Christine M. Isborn
- **Copyright**: Copyright © 2021 Harish S. Bhat, Kevin Collins, Prachi Gupta, Christine M. Isborn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.07067 (`arXiv:2112.07067v2`); Proceedings of The 4th Annual Learning for Dynamics and Control Conference, PMLR 168:546-558, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, operator-splitting unitarity properties, propagator Fréchet and partial derivatives, and discrete adjoint stationarity and total gradient theorems established in Sections 2 and Appendix A.1–A.4 of `arXiv:2112.07067v2` (`adjtdks.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Sections 3–4 and Appendix A.5–A.6 report numerical experiments (solving the 2D TDSE for training data, training feedforward SELU neural networks via L-BFGS-B in JAX/SciPy, and comparing training/test MSE curves), which are empirical benchmarks rather than mathematical theorems.

## Module Map

| Module | Source correspondence | Summary of formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_07067.lean` | Umbrella export | Re-exports all five formalization modules. |
| `Papers/arxiv_2112_07067/Defs.lean` | Section 2, Appendix A.1–A.2 (Eqs. (3)–(4), (7)–(8), (12), (19)–(23)) | Electron density $n = 2|\phi|^2$, soft-Coulomb potentials $v^{\mathrm{ext}}$ and $W^{ee}$, spatial grid, symmetric quadrature matrix $W$, fourth-order discrete Laplacians $\Delta$ and $\Delta_2 = \Delta \otimes_K I + I \otimes_K \Delta$, Strang-split TDKS propagators $\boldsymbol{F}_{\Delta t}$, and real/imaginary state splitting. |
| `Papers/arxiv_2112_07067/Unitarity.lean` | Appendix A.1–A.2 (Eqs. (21), (23)) | Symmetry of $W, \Delta, \mathcal{K}, \Delta_2$, Hermiticity of complexified kinetic and diagonal potential operators, `Matrix.unitaryGroup` membership of $\mathcal{P}_{\mathcal{K}}$ and $\exp(-iV\Delta t)$, and single-step and multi-step conservation of discrete $\ell^2$ norm and total electron charge. |
| `Papers/arxiv_2112_07067/PropagatorGradients.lean` | Appendix A.3–A.4 (Eqs. (25)–(30)) | Fréchet derivatives (`HasFDerivAt` over $\mathbb{R}$) and entrywise partial derivatives of $\boldsymbol{F}_{\Delta t}$ with respect to $\phi_m^R, \phi_m^I, v^C_m$, the $2 \times 2$ real/imaginary Jacobian blocks, and chain-rule derivatives with respect to $\phi_m^R, \phi_m^I, \phi_m^{\prime,R}, \phi_m^{\prime,I}, \theta_m$ for two-step memory models. |
| `Papers/arxiv_2112_07067/PointwiseAdjoint.lean` | Section 2, Appendix A.3 (Eqs. (9)–(11), (24a)–(24c)) | Discrete squared density loss, real-variable Lagrangian, backward adjoint recursion, directional variation and stationarity for perturbations with $\delta\boldsymbol{\phi}_0 = 0$, and total reduced gradient $\nabla_{\boldsymbol{v}^C_\ell}\mathscr{L}$. |
| `Papers/arxiv_2112_07067/MemoryAdjoint.lean` | Section 2 (Eqs. (13), (14a)–(14c), (15)) | Two-step memory Lagrangian, delay-difference backward adjoint recursion, stationarity for perturbations with $\delta\boldsymbol{\phi}_0 = \delta\boldsymbol{\phi}_1 = 0$, total reduced parameter gradient $\nabla_{\boldsymbol{\theta}}\mathscr{L}$, and a counterexample and adjusted formulation for the penultimate-step Jacobian argument in Eq. (14b). |

## Key Formalized Results

- **Unitarity and charge conservation (`Unitarity.lean`)**: `kineticPropagator_1D_mem_unitaryGroup`, `potentialPropagator_mem_unitaryGroup`, `tdksStrangMatrix_mem_unitaryGroup`, `tdksPropagator_sqNorm_eq`, `tdksPropagator_totalDensity_eq`, `tdksTrajectory_totalDensity_conserved`, and `schroTrajectory_sqNorm_conserved`.
- **Propagator derivatives (`PropagatorGradients.lean`)**: `tdksPropagator_apply`, `hasFDerivAt_tdksPropagator_real`, `tdksPropagator_partial_phiR`, `hasFDerivAt_tdksPropagator_imag`, `tdksPropagator_partial_phiI`, `hasFDerivAt_tdksPropagator_vC`, `tdksPropagator_partial_vC`, `tdksBlockJacobian_mulVec`, `tdksMemoryPropagator_partial_phiR`, `tdksMemoryPropagator_partial_phiI`, `tdksMemoryPropagator_partial_phi'R`, `tdksMemoryPropagator_partial_phi'I`, and `tdksMemoryPropagator_partial_theta`.
- **First adjoint system (`PointwiseAdjoint.lean`)**: `pointwiseAdjointRecursion_terminal`, `pointwiseAdjointRecursion_step`, `hasFDerivAt_pointwiseLagrangian_state`, `pointwiseAdjoint_stationarity`, and `hasFDerivAt_pointwiseReducedLoss`.
- **Second delay-difference adjoint system (`MemoryAdjoint.lean`)**: `memoryAdjointRecursion_terminal`, `memoryAdjointRecursion_penultimate`, `memoryAdjointRecursion_step`, `hasFDerivAt_memoryLagrangian_state`, `memoryAdjoint_stationarity`, `hasFDerivAt_memoryReducedLoss`, and `erratum_lambKm1_counterexample`.

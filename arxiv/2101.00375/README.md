# The Vortex Dynamics in Incompressible Viscous Turbulent Flows (`arXiv:2101.00375v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiawei Li and Zhongmin Qian, *"The vortex dynamics in incompressible
viscous turbulent flows"* (`arXiv:2101.00375v2`).

## Source & Attribution

- **Title**: *The vortex dynamics in incompressible viscous turbulent flows*
- **Author(s)**: Jiawei Li, Zhongmin Qian
- **Copyright**: Copyright © 2021 Jiawei Li, Zhongmin Qian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00375 (`arXiv:2101.00375v2`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- All definitions, constructions, intermediate identities, and theorems in Sections 2–4 of
  `arXiv:2101.00375v2` are formalized inside `namespace Papers.arxiv_2101_00375` with zero
  `sorry` placeholders and zero non-standard axioms.
- Smoothness ($C^2$–$C^4$), Bochner integrability, differentiation under the integral sign, and
  vanishing spatial-divergence expectations are stated explicitly where formal differentiations,
  expectation exchanges, and asymptotic limits are performed.
- Where the source preprint contains algebraic or sign discrepancies in displayed equations
  (such as the factor in `tr3`/`trs2-eq`, the kinetic energy balance `eng-balance`, the strain
  eigenvalue dispersion $P$, the quartic coefficient in $(\partial_t - L^\star)\mathrm{tr}(S^3)$,
  the factor of $2$ in $\partial_t \langle \|\bm{u}\|^2 \rangle$, the sign order of $p^{\pm\sigma}$,
  and the $\pm\sigma^2$ prefactor in $f_\pm$), the formalization proves the exact corrected
  identities together with compiling counterexamples to the literal expressions; see
  [Formalization Notes](#formalization-notes).

## Module Map

- [`Papers/arxiv_2101_00375.lean`](Papers/arxiv_2101_00375/): Root module importing all six leaf
  modules below.
- [`FluidVariables.lean`](Papers/arxiv_2101_00375/FluidVariables.lean) (Section 2): Velocity-gradient tensor
  `velGradMatrix`, symmetric rate-of-strain `strainMatrix`, skew-symmetric vorticity part
  `vorticitySkewMatrix`, strain–vorticity decompositions (`tr2-sw`, `tr3-sw`), exact divergence
  identities (`tr2`, repaired `tr3`, `grad-tr sw1`, contraction $S : \nabla^2 p$), Taylor diffusion
  generator `taylorGenerator` ($L$), formal adjoint `taylorAdjoint` ($L^\star$), Bakry–Émery
  iterated *carré du champ* operators (`bochner1`), and ordered strain eigenvalues
  `strainEigenvalues` with dispersion `strainEigenvalueDispersion` and $\mathrm{tr}(S^4) =
  \frac{1}{2}|S|^4$.
- [`VorticityDynamics.lean`](Papers/arxiv_2101_00375/VorticityDynamics.lean) (Section 2): Evolution equations under
  $\partial_t - L^\star$ for vorticity (`vorticity_sub_taylorAdjoint_eq`, Eq. `eq:ns-f-1`),
  kinetic energy (`vel_norm_sq_sub_taylorAdjoint_eq`, Eq. `eng-balance`), enstrophy
  (`half_vorticity_norm_sq_sub_taylorAdjoint_eq`, Eq. `enstropy 1`), strain tensor
  (`strainMatrix_sub_taylorAdjoint_eq`, Eq. `ric-evo 1`), strain norm squared
  (`strainNormSq_sub_taylorAdjoint_eq`, `strainNormSq_sub_taylorAdjoint_eq_div`, Eqs. `evo-2`,
  `trs2-eq`), and cubic strain trace (`trace_strain_cube_sub_taylorAdjoint_eq`).
- [`IsotropicEnsemble.lean`](Papers/arxiv_2101_00375/IsotropicEnsemble.lean) (Section 3): Divergence fluxes, zero ensemble
  expectation `meanTaylorAdjoint_eq_zero` of $L^\star f$, homogeneous/isotropic ensemble structure
  `IsotropicFlowEnsemble`, periodic-box `[0, L]^3` Lebesgue instantiation `periodicBoxEnsemble`,
  and non-vacuity witness `exists_nontrivial_isotropicFlowEnsemble`.
- [`IsotropicTurbulence.lean`](Papers/arxiv_2101_00375/IsotropicTurbulence.lean) (Section 3): Homogeneous isotropic
  identities of Theorem 1 (`mean_strainNormSq_eq_half_vorticity_sq`, `mean_trace_strain_cube_eq`,
  `mean_strainGradNormSq_eq_half_vorticityGradNormSq`), kinetic energy and strain dissipation
  rates (`timeDeriv_mean_vel_norm_sq`, `timeDeriv_mean_half_vel_norm_sq`,
  `timeDeriv_mean_strainNormSq_add`), nonlinear transformation law (`phi eq1`), regularized
  enstrophy inequality (`phi 2`), and Theorem 2 entropy decay (`entropyFunctional_antitone`,
  `sharpEntropyFunctional_antitone`).
- [`SimilarityRescaling.lean`](Papers/arxiv_2101_00375/SimilarityRescaling.lean) (Section 4): Reynolds number
  `reynoldsNumber`, convective time scale `charTimeScale`, dimensionless Navier–Stokes, vorticity,
  and enstrophy equations (`isClassicalNavierStokes3D_dimless`, `dimless_vorticity_equation`,
  `dimless_enstrophy_equation`), and constant-velocity fundamental solutions
  `constVelFundamentalSol` ($\Gamma_\pm$).
- [`SimilarityScale.lean`](Papers/arxiv_2101_00375/SimilarityScale.lean) (Section 4): Qian–Zheng 1D transition kernel
  `qianZhengKernel1D` ($p^\beta$) and rescaled kernel `rescaledKernel1D` ($f_\pm$), strict
  monotonicity in $\beta$, large-$\sigma$ asymptotics, constant-strain matrix-exponential
  vorticity flow `constStrainVorticityFlow`, first-order exponential approximation bound
  `norm_exp_smul_sub_one_add_le`, and scale-invariant vorticity breakdown/creation time scale
  `breakdownPhysicalTime_eq` ($\kappa\delta_* = 2\nu / U^2$).

## Formalization Notes

The following discrepancies between displayed equations in Jiawei Li and Zhongmin Qian, *"The vortex
dynamics in incompressible viscous turbulent flows"* (`arXiv:2101.00375v2`), and exact
three-dimensional vector-calculus / analytical identities were identified and resolved in the
formalization. Each item is accompanied by a compiling counterexample on genuine Navier–Stokes
solutions or standard analytical domains and a proof of the repaired identity.

1. **Section 2, Eq. (`tr3`), line 171 — coefficient in the divergence representation of $\mathrm{tr}\,\bm{A}^3$.**
   - **Preprint statement**: $\mathrm{tr}\,\bm{A}^3 = \nabla \cdot [\bm{u} \cdot \nabla(\bm{u} \cdot \nabla \bm{u}) - \frac{1}{2}(\nabla \cdot (\bm{u} \cdot \nabla \bm{u})) \bm{u}]$.
   - **Discrepancy**: For a $C^3$ divergence-free vector field $\bm{u}$ on $\mathbb{R}^3$, expanding $\nabla \cdot (\bm{u} \cdot \nabla(\bm{u} \cdot \nabla \bm{u}))$ yields $\mathrm{tr}\,\bm{A}^3 + \frac{3}{2}\langle \bm{u}, \nabla(\mathrm{tr}\,\bm{A}^2)\rangle$, whereas Betchov's reverse ordering $\nabla \cdot (((\bm{u} \cdot \nabla \bm{u}) \cdot \nabla)\bm{u})$ yields $\mathrm{tr}\,\bm{A}^3 + \frac{1}{2}\langle \bm{u}, \nabla(\mathrm{tr}\,\bm{A}^2)\rangle$. Thus the subtracted term has coefficient $\frac{3}{2}$ with outer advection $\bm{u} \cdot \nabla(\bm{u} \cdot \nabla \bm{u})$ and coefficient $\frac{1}{2}$ in Betchov's ordering.
   - **Formalization**: Repaired in `trace_velGradMatrix_cube_eq_spatialDiv_three_halves` and `trace_velGradMatrix_cube_eq_spatialDiv_betchov` (`FluidVariables.lean`); refuted in its literal form on the stationary harmonic-potential Navier–Stokes solution `(harmonicCubicVel, harmonicCubicPress)` at $(1, 0, 0)$ in `harmonicCubic_refutes_literal_eq_tr3` (where $\mathrm{tr}\,\bm{A}^3 = 0$ while the literal RHS equals $2$).

2. **Section 2, Eq. (`eng-balance`), line 255 — viscous and Laplacian terms in the kinetic energy evolution.**
   - **Preprint statement**: $(\partial_t - L^\star)|\bm{u}|^2 = -\nu|\bm{\omega}|^2 + \nu\nabla \cdot (\bm{u} \times \bm{\omega}) - 2\nabla \cdot (p\bm{u})$.
   - **Discrepancy**: Using $\nabla \cdot (\bm{u} \times \bm{\omega}) = |\bm{\omega}|^2 + \bm{u} \cdot \Delta \bm{u}$, the exact identity for a classical Navier–Stokes solution with density $\rho > 0$ and kinematic viscosity $\nu$ is $(\partial_t - L^\star)|\bm{u}|^2 = -2\nu|\bm{\omega}|^2 + 2\nu\nabla \cdot (\bm{u} \times \bm{\omega}) - \nu\Delta|\bm{u}|^2 - 2\rho^{-1}\nabla \cdot (p\bm{u})$ (equivalently $-2\nu|\bm{\omega}|^2 - 2\nu\nabla \cdot ((\bm{u} \cdot \nabla)\bm{u}) - 2\rho^{-1}\nabla \cdot (p\bm{u})$).
   - **Formalization**: Repaired in `vel_norm_sq_sub_taylorAdjoint_eq` and `vel_norm_sq_sub_taylorAdjoint_eq_convection` (`VorticityDynamics.lean`); refuted on the viscous sinusoidal shear Navier–Stokes solution `viscousSinShearVel3D 1` with $p = 0$, $\rho = 1$, $\nu = 1$ at $(0, 0)$ in `viscousSinShearVel3D_refutes_literal_eng_balance` (where LHS $= -2 \ne 0$).

3. **Section 2, Eq. (`trs2-eq`), lines 290–293 — coefficient propagated from Eq. (`tr3`).**
   - **Preprint statement**: The second divergence bracket in $(\partial_t - L^\star)\mathrm{tr}\,\bm{S}^2$ is written as $-\nabla \cdot [2\bm{u} \cdot \nabla(\bm{u} \cdot \nabla \bm{u}) - (\nabla \cdot (\bm{u} \cdot \nabla \bm{u}))\bm{u}]$, carrying over the $\frac{1}{2}$ factor from Eq. (`tr3`).
   - **Discrepancy**: Substituting the repaired $\frac{3}{2}$ coefficient from Eq. (`tr3`) produces coefficient $3$ on $(\nabla \cdot (\bm{u} \cdot \nabla \bm{u}))\bm{u}$.
   - **Formalization**: Repaired in `strainNormSq_sub_taylorAdjoint_eq_div` (`VorticityDynamics.lean`); refuted in its literal form on `(harmonicCubicVel, harmonicCubicPress)` at $((1, 0, 0), 0)$ in `harmonicCubic_refutes_literal_trs2_eq`.

4. **Section 2, lines 303–306 — eigenvalue dispersion $P$ of the trace-free rate-of-strain tensor.**
   - **Preprint statement**: For eigenvalues $a \ge b \ge c$ of $\bm{S}$ with $a + b + c = 0$, the preprint defines $P = \frac{1}{3}((a - b)^2 + (b - c)^2 + (c - a)^2)$ and states $P = \frac{1}{3}\,\mathrm{tr}\,\bm{S}^2$.
   - **Discrepancy**: Expanding $(a - b)^2 + (b - c)^2 + (c - a)^2 = 2(a^2 + b^2 + c^2) - 2(ab + bc + ca)$ and using $(a + b + c)^2 = 0$ gives $(a - b)^2 + (b - c)^2 + (c - a)^2 = 3(a^2 + b^2 + c^2)$, so $P = \mathrm{tr}\,\bm{S}^2 = |\bm{S}|^2$ (with prefactor $1$, not $\frac{1}{3}$).
   - **Formalization**: Repaired in `strainEigenvalueDispersion_eq_strainNormSq` (`FluidVariables.lean`); refuted on the stationary hyperbolic-strain Navier–Stokes solution `(hyperbolicStrainVel, hyperbolicStrainPress)` at the origin in `hyperbolicStrain_refutes_dispersion_one_third` (where $P(0) = 2 \ne \frac{2}{3}$).

5. **Section 2, line 319 — leading quartic coefficient in $(\partial_t - L^\star)\mathrm{tr}(\bm{S}^3)$.**
   - **Preprint statement**: $(\partial_t - L^\star)\mathrm{tr}(\bm{S}^3) = -3|\bm{S}|^4 + \frac{3}{4}(|\bm{S}|^2|\bm{\omega}|^2 - |\bm{S}\bm{\omega}|^2) - 6\nu S^i_k \partial_{x_l} S^j_i \partial_{x_l} S^k_j - 3 S^k_i S^j_k \partial_{x_i}\partial_{x_j} p$.
   - **Discrepancy**: By Cayley–Hamilton for a trace-free $3 \times 3$ symmetric matrix, $\mathrm{tr}(\bm{S}^4) = \frac{1}{2}|\bm{S}|^4$ (`trace_strainMatrix_pow_four_eq`), so $-3\,\mathrm{tr}(\bm{S}^4) = -\frac{3}{2}|\bm{S}|^4$ rather than $-3|\bm{S}|^4$.
   - **Formalization**: Repaired in `trace_strain_cube_sub_taylorAdjoint_eq` (`VorticityDynamics.lean`); refuted on `(hyperbolicStrainVel, hyperbolicStrainPress)` with $\rho = 1, \nu = 1$ at $(0, 0)$ in `hyperbolicStrain_refutes_literal_trace_strain_cube_evol` (where LHS $= 0 \ne -6$).

6. **Section 3, line 364 & Theorem 2, Eq. (`enstropy`), line 376 — factor of $2$ in the kinetic energy dissipation rate.**
   - **Preprint statement**: Line 364 writes $\frac{\partial}{\partial t}\langle |\bm{u}|^2 \rangle = -\nu\langle |\bm{\omega}|^2 \rangle$.
   - **Discrepancy**: Taking the ensemble average of Eq. (`eng-balance`) gives $\frac{\partial}{\partial t}\langle \|\bm{u}\|^2 \rangle = -2\nu\langle \|\bm{\omega}\|^2 \rangle$, while $-\nu\langle \|\bm{\omega}\|^2 \rangle$ is the dissipation rate of $\frac{1}{2}\langle \|\bm{u}\|^2 \rangle$. In Theorem 2 (Eq. `enstropy`), exact cancellation of the enstrophy production upper bound $\frac{1}{\sqrt{2}}\langle \|\bm{\omega}\|^2 \rangle$ occurs at coefficient $\frac{1}{2\sqrt{2}\nu}$, whereas the preprint's coefficient $\frac{1}{\sqrt{2}\nu}$ also yields a monotonically nonincreasing functional for $\nu > 0$ because $\langle \|\bm{u}\|^2 \rangle$ is itself nonincreasing.
   - **Formalization**: Proved in `timeDeriv_mean_vel_norm_sq`, `timeDeriv_mean_half_vel_norm_sq`, `sharpEntropyFunctional_antitone`, and `entropyFunctional_antitone` (`IsotropicTurbulence.lean`); refuted in its literal form on the periodic-box ensemble of `viscousSinShearVel3D 1` in `periodicBox_sinShear_refutes_literal_energy_dissipation`.

7. **Section 4, line 461 — sign ordering of the Qian–Zheng kernel bounds $p^{\pm\sigma}$.**
   - **Preprint statement**: $\sigma^3 \prod_{i=1}^3 p^\sigma(\sigma\xi_i, t - \tau, \sigma x_i) \le \Gamma(\tau, \bm{\xi}, t, \bm{x}) \le \sigma^3 \prod_{i=1}^3 p^{-\sigma}(\sigma\xi_i, t - \tau, \sigma x_i)$.
   - **Discrepancy**: Since $\beta \mapsto p^\beta(x, t, y)$ is strictly increasing for $t > 0$ (`strictMono_qianZhengKernel1D`), for $\sigma > 0$ and $\delta = t - \tau > 0$ one has $p^{-\sigma}(\sigma\xi_i, \delta, \sigma x_i) < p^\sigma(\sigma\xi_i, \delta, \sigma x_i)$, so the lower and upper bounds have the opposite signs $p^{-\sigma}$ and $p^\sigma$.
   - **Formalization**: Proved in `strictMono_qianZhengKernel1D` and `rescaledKernel1D_neg_lt_pos` (`SimilarityScale.lean`), with concrete refutation `rescaledKernel1D_refutes_swapped_order` at $(\sigma, \delta, \xi, x) = (1, 1, 0, 0)$.

8. **Section 4, line 467 (and lines 473–490, 512–516) — scaling power of $\sigma$ in the tail term of $f_\pm$.**
   - **Preprint statement**: Defining $f_\pm(\sigma, \xi, \delta, x) \equiv \sigma p^{\pm\sigma}(\sigma\xi, \delta, \sigma x)$, line 467 writes $\pm\sigma\Psi(\dots)$ instead of $\pm\sigma^2\Psi(\dots)$, propagating to $\pm\sigma$ in the large-$\sigma$ asymptotics (lines 473–490) and $\sigma \int_{|\xi - x| < \delta} \theta^i\,d\xi$ (lines 512–516).
   - **Discrepancy**: Multiplying $p^{\pm\sigma}(\sigma\xi, \delta, \sigma x) = \dots \pm \sigma\Psi(\dots)$ by $\sigma$ gives prefactor $\pm\sigma^2$ on $\Psi$ (which preserves the characteristic decay/creation time scale $\kappa\delta_* = 2\nu / U^2$).
   - **Formalization**: Repaired in `rescaledKernel1D_eq`, `tendsto_rescaledKernel1D_pos_sub_gaussian_lt`, and `rescaledKernel1D_pos_tail_eq_half` (`SimilarityScale.lean`); refuted at $(\sigma, \delta, \xi, x) = (2, 1, 0, 0)$ in `rescaledKernel1D_refutes_linear_sigma_prefactor`.

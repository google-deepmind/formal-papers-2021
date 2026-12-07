# A General-Purpose, Inelastic, Rotation-Free Kirchhoff–Love Shell Formulation for Peridynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, variational derivations, constitutive and damage models, analytical benchmarks, implementation algorithm, and tangent linearization in Masoud Behzadinasab, Mert Alaydin, Nathaniel Trask, and Yuri Bazilevs, *A General-Purpose, Inelastic, Rotation-Free Kirchhoff–Love Shell Formulation for Peridynamics* (`arXiv:2107.13062v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies identified during the Lean 4 formalization of Masoud Behzadinasab, Mert Alaydin, Nathaniel Trask, and Yuri Bazilevs, *A General-Purpose, Inelastic, Rotation-Free Kirchhoff–Love Shell Formulation for Peridynamics* (`arXiv:2107.13062v1`, `main.tex`), together with compiling counterexamples and amended formulations.

### 1. Clamped Circular Plate Exact Deflection Formula (Section 4.2.1, Eq. (96); `main.tex` line 1207)

- **Source statement**: For a circular plate of radius $R$ and flexural rigidity $D = \frac{E h^3}{12(1 - \nu^2)}$ clamped along $x^2 + y^2 = R^2$ and subjected to a uniform transverse load $q$, Section 4.2.1, Eq. (96) (`main.tex` line 1207) states
  $$w = -\frac{q}{64 D}(x^2 + y^2 - R^2).$$
- **Note**: The outer square on $(x^2 + y^2 - R^2)^2$ is omitted. Without the outer square, $w$ is quadratic rather than biharmonic ($\Delta^2 w = 0$ instead of $D \Delta^2 w = -q$) and has nonzero radial slope $\frac{\partial w}{\partial r} = -\frac{q R}{32 D} \neq 0$ along the clamped boundary $x^2 + y^2 = R^2$ whenever $q \neq 0$, $R > 0$, and $D \neq 0$.
- **Compiling counterexample**: `Papers.arxiv_2107_13062.paperCircularPlateDeflection_discrepancy` and `Papers.arxiv_2107_13062.not_isClampedCircularPlateSol_paperCircularPlate_benchmark` in [PlateAndBeamBenchmarks.lean](Papers/arxiv_2107_13062/PlateAndBeamBenchmarks.lean) prove that the un-squared formula violates the clamped circular plate boundary-value problem `IsClampedCircularPlateSol` (both generally for $R > 0, D \neq 0, q \neq 0$ and specifically at the paper's benchmark parameters $R = 10$, $h = 0.1$, $E = 10^5$, $\nu = 0.3$, $q = 10^{-3}$).
- **Formalized statement**: `Papers.arxiv_2107_13062.clampedCircularPlateDeflection`, defined by
  $$w(x, y) = -\frac{q}{64 D}(x^2 + y^2 - R^2)^2,$$
  is proved in `isClampedCircularPlateSol_clampedCircularPlateDeflection` to satisfy $D \Delta^2 w = -q$ on $\mathbb{R}^2$ and both clamped boundary conditions $w = 0$ and $\nabla w = 0$ on $\{x^2 + y^2 = R^2\}$.

### 2. Simply Supported Sinusoidal Plate Loading on $(0, L) \times (0, L)$ (Section 4.2.2, Eq. (97); `main.tex` lines 1232–1236)

- **Source statement**: For a square plate on $(0, L) \times (0, L)$ simply supported along all four edges ($w = \Delta w = 0$ on $\partial((0, L)^2)$), Section 4.2.2, Eq. (97) (`main.tex` lines 1232–1236) writes the transverse pressure load as
  $$p(X, Y) = p_0 \sin(\pi X / L) \cos(\pi Y / L)$$
  and states that the maximum deflection occurs at the plate center $(L/2, L/2)$ with value
  $$w_{\max} = \frac{p_0 L^4}{4 \pi^4 D}.$$
- **Note**: On $(0, L) \times (0, L)$, the reflection $(X, Y) \mapsto (X, L - Y)$ maps the domain and simply supported boundary conditions onto themselves while negating $\cos(\pi Y / L)$ (since $\cos(\pi(L - Y)/L) = -\cos(\pi Y / L)$). By uniqueness of classical solutions to the simply supported Kirchhoff plate equation $D \Delta^2 w = p$ on $(0, L)^2$ (`eq_on_rectSet_of_isSimplySupportedPlateSol`), any solution must satisfy $w(X, L - Y) = -w(X, Y)$, forcing the center deflection to vanish: $w(L/2, L/2) = 0 \neq \frac{p_0 L^4}{4 \pi^4 D}$ whenever $p_0 \neq 0$, $L > 0$, and $D > 0$.
- **Compiling counterexample**: `Papers.arxiv_2107_13062.paperSinCosLoad_center_discrepancy` and `Papers.arxiv_2107_13062.paperSinCosLoad_benchmark_discrepancy` in [PlateAndBeamBenchmarks.lean](Papers/arxiv_2107_13062/PlateAndBeamBenchmarks.lean) prove that no solution to `IsSimplySupportedPlateSol` on $(0, L)^2$ with loading `paperSinCosLoad` can attain `navierMaxDeflection` at $(L/2, L/2)$ (including at the benchmark parameters $h = 0.375$, $E = 4.8 \times 10^5$, $\nu = 0.38$, $p_0 = 10^{-3}$).
- **Formalized statement**: Two equivalent repairs are formalized and proved unique in [PlateAndBeamBenchmarks.lean](Papers/arxiv_2107_13062/PlateAndBeamBenchmarks.lean):
  1. Shifting the plate domain to $(0, L) \times (-L/2, L/2)$ with the paper's original loading $p_0 \sin(\pi X / L)\cos(\pi Y / L)$, attaining $w_{\max}$ at $(L/2, 0)$ (`navierCenteredSol`, `isSimplySupportedPlateSol_navierCenteredSol`, `eq_navierCenteredSol_of_isSimplySupportedPlateSol`);
  2. Keeping the domain $(0, L) \times (0, L)$ with loading $p_0 \sin(\pi X / L)\sin(\pi Y / L)$, attaining $w_{\max}$ at $(L/2, L/2)$ (`navierShiftedSol`, `isSimplySupportedPlateSol_navierShiftedSol`, `eq_navierShiftedSol_of_isSimplySupportedPlateSol`).
  In both cases, the unique simply supported deflection attains the Navier center value $\frac{p_0 L^4}{4 \pi^4 D}$.

### 3. Intermediate Parenthesization Sign Slip in 3D Bond Position and Velocity Expansions (Eq. (56), `main.tex` line 699, and Eq. (57), `main.tex` line 710)

- **Source statement**: In Section 3.3, Eq. (56) (`main.tex` line 699) expands $\mathbf{x}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle} = \mathbf{x}^{\mathrm{3D}}_{(\mathrm{Q})} - \mathbf{x}^{\mathrm{3D}}_{(\mathrm{P})}$ as
  $$x^{\mathrm{3D}}_{i\langle\mathrm{P}-\mathrm{Q}\rangle} = \left(x^{\mathrm{2D}}_{i(\mathrm{Q})} + \xi_3 \frac{h_{(\mathrm{Q})}}{2} n_{i(\mathrm{Q})}\right) - \left(x^{\mathrm{2D}}_{i(\mathrm{P})} - \xi_3 \frac{h_{(\mathrm{P})}}{2} n_{i(\mathrm{P})}\right)$$
  before writing the simplified expression $x^{\mathrm{2D}}_{i\langle\mathrm{P}-\mathrm{Q}\rangle} + \frac{\xi_3}{2}(h_{(\mathrm{Q})} n_{i(\mathrm{Q})} - h_{(\mathrm{P})} n_{i(\mathrm{P})})$ on line 700. An analogous inner minus sign appears in the second parenthesis of Eq. (57) (`main.tex` line 710) for $v^{\mathrm{3D}}_{i\langle\mathrm{P}-\mathrm{Q}\rangle}$ before lines 711–712.
- **Note**: Because $\mathbf{x}^{\mathrm{3D}}_{(\mathrm{P})} = \mathbf{x}^{\mathrm{2D}}_{(\mathrm{P})} + \xi_3 \frac{h_{(\mathrm{P})}}{2} \mathbf{n}_{(\mathrm{P})}$, the second parenthesis in line 699 has an inner minus sign instead of $+$, so the literal line-699 expression differs from $\mathbf{x}^{\mathrm{3D}}_{(\mathrm{Q})} - \mathbf{x}^{\mathrm{3D}}_{(\mathrm{P})}$ by $\xi_3 h_{(\mathrm{P})} \mathbf{n}_{(\mathrm{P})}$ (and line 710 differs from $\mathbf{v}^{\mathrm{3D}}_{(\mathrm{Q})} - \mathbf{v}^{\mathrm{3D}}_{(\mathrm{P})}$ by $\xi_3 h_{(\mathrm{P})} \dot{\mathbf{n}}_{(\mathrm{P})}$).
- **Compiling counterexample**: `Papers.arxiv_2107_13062.bondPos3DLine699_sub_bondPos3D`, `Papers.arxiv_2107_13062.bondVel3DLine710_sub`, and `Papers.arxiv_2107_13062.bondPos3DLine699_ne_bondPos3D_gaussNode` in [ForceState.lean](Papers/arxiv_2107_13062/ForceState.lean) prove the exact discrepancy identity and show that the literal line-699 expression disagrees with `bondPos3D` at the nonzero through-thickness Gauss–Legendre quadrature points $\xi_3 = \pm \sqrt{3/5}$ whenever $h_{(\mathrm{P})} \neq 0$ and $\mathbf{n}_{(\mathrm{P})} \neq 0$.
- **Formalized statement**: `Papers.arxiv_2107_13062.bondPos3D` and `Papers.arxiv_2107_13062.bondVel3DDisc` / `bondVel3DCont` use the true difference $\mathbf{x}^{\mathrm{3D}}_{(\mathrm{Q})} - \mathbf{x}^{\mathrm{3D}}_{(\mathrm{P})}$, matching line 700 and lines 711–712 identically (`bondPos3D_eq`).

### 4. Minor Notation Notes

- **Eq. (68) (`main.tex` line 825)**: Line 825 writes $\Phi^1_{\xi_1}, \Phi^1_{\xi_2}$ for the first-order kernel components written $\Phi_{\xi_1}, \Phi_{\xi_2}$ in lines 811 and 845.
- **Appendix A Step 9 (`main.tex` line 1740)**: Line 1740 refers to "Kirchhoff stress tensor $\boldsymbol{\sigma}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$ using Eq. (59)", where Eq. (59) (`main.tex` line 727) defines the Kirchhoff stress tensor as $\boldsymbol{\tau}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle} = J^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle} \boldsymbol{\sigma}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$.

## Source & Attribution

- **Title**: *A General-Purpose, Inelastic, Rotation-Free Kirchhoff–Love Shell Formulation for Peridynamics*
- **Author(s)**: Masoud Behzadinasab, Mert Alaydin, Nathaniel Trask, Yuri Bazilevs
- **Copyright**: Copyright © 2021 Masoud Behzadinasab, Mert Alaydin, Nathaniel Trask, Yuri Bazilevs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.13062v1 (`arXiv:2107.13062v1`); DOI: https://doi.org/10.1016/j.cma.2021.114422
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Formalizes all analytical formulations, derivations, discrete/continuum operators, constitutive and damage algorithms, analytical benchmark solutions, and tangent linearization identities across Sections 2–4 and Appendices A–B of `arXiv:2107.13062v1`. Numerical finite-element/peridynamic simulation plots, curve comparisons, and parallel runtime measurements reported in Section 4 are computational experiments rather than formal mathematical theorems.
- **Statement discrepancies**: Three minor formula/sign discrepancies in the source preprint are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

All declarations live inside `namespace Papers.arxiv_2107_13062` and are re-exported by [Papers/arxiv_2107_13062.lean](Papers/arxiv_2107_13062/):

- [LocalParameterization.lean](Papers/arxiv_2107_13062/LocalParameterization.lean) (Section 2.1): Meshfree Principal Component Analysis (PCA) neighborhood covariance, spectral tangent basis, local parametric coordinates $(\xi_1, \xi_2)$, and exact recovery of planar point clouds.
- [ShellKinematics.lean](Papers/arxiv_2107_13062/ShellKinematics.lean) (Section 2.2 & Section 4.1): Rotation-free Kirchhoff–Love shell kinematics, surface normal rate $\dot{\mathbf{n}}$, auxiliary tensors $\mathbf{A}, \mathbf{B}^1, \mathbf{B}^2$, Jacobian $\mathbf{F}^{\mathrm{3D}}$, spatial velocity gradient $\nabla \mathbf{v}^{\mathrm{3D}}$, and analytical normals and principal curvatures for elliptical cylinders and surfaces of revolution.
- [EnergyBalance.lean](Papers/arxiv_2107_13062/EnergyBalance.lean) (Section 3.1): Rate-form energy balance, through-thickness integration of translational and rotational kinetic energy, Fubini/summation-by-parts duality, and localization from weak power balance to the strong peridynamic equation of motion.
- [ReproducingKernel.lean](Papers/arxiv_2107_13062/ReproducingKernel.lean) (Section 3.2): Reproducing-kernel (RK) first- and second-order parametric derivative operators, moment matrices $\mathbf{M}^{[n]}$, polynomial exactness up to degree $n$, cubic ($n = 3$) instantiation, and non-degeneracy for $n \ge 2$.
- [ForceState.lean](Papers/arxiv_2107_13062/ForceState.lean) (Section 3.3): Bond-stabilized 3D velocity gradient, coupling tensors $\boldsymbol{\beta}^{\mathrm{3D}}$ and $\boldsymbol{\gamma}^{\mathrm{3D}}$, auxiliary states $\mathbf{a}^{\mathrm{3D}}$ and $\mathbf{b}^{\mathrm{3D}}$, continuum and Gauss-quadrature peridynamic force states, and exact power conjugacy.
- [CorotationalUpdate.lean](Papers/arxiv_2107_13062/CorotationalUpdate.lean) (Section 3.4): Objective unrotated stress update $\hat{\boldsymbol{\sigma}}^{(n+1)} = \hat{\boldsymbol{\sigma}}^{(n)} + \dot{\boldsymbol{\sigma}}(\hat{\mathbf{D}})\,\Delta t$, Flanagan–Taylor polar spin and left-stretch rate integration (Algorithm 1), and Cayley-map preservation of $SO(3)$.
- [PlasticityPlaneStress.lean](Papers/arxiv_2107_13062/PlasticityPlaneStress.lean) (Sections 3.5–3.6 & 4.3): Rate-independent $J_2$ von Mises plasticity radial return, linear and Voce-linear isotropic hardening laws, consistent algorithmic tangent modulus $\hat{\mathbb{C}}^{\mathrm{alg}}$, plane-stress through-thickness Newton enforcement ($\hat{\sigma}_{33} = 0$, Algorithm 2), and midpoint Jacobian and thickness updates.
- [DamageAndQuadrature.lean](Papers/arxiv_2107_13062/DamageAndQuadrature.lean) (Section 3.7 & Section 4 (intro)): Bond-associative damage degradation $\omega_{\langle\eta\rangle} = \omega_\eta(|\boldsymbol{\eta}|)\,\omega_D(D_{\langle\eta\rangle})$, $C^2$ cubic B-spline influence kernel, critical bond stretch $s_0 = \sqrt{5\pi G_0 / (9 E \delta)}$, ductile plasticity-driven damage law, and 3-point Gauss–Legendre through-thickness quadrature.
- [PlateAndBeamBenchmarks.lean](Papers/arxiv_2107_13062/PlateAndBeamBenchmarks.lean) (Sections 4.2–4.3): Clamped circular plate, simply supported sinusoidal plate (with uniqueness of the simply supported biharmonic BVP), Euler–Bernoulli pure bending beam arc and follower-force couple, and discrete displacement-vector norm $\mathrm{U}_{\mathrm{Norm}}$.
- [ImplementationAlgorithm.lean](Papers/arxiv_2107_13062/ImplementationAlgorithm.lean) (Appendix A): Initialization phase (Steps 1–3) and per-time-step evaluation pipeline (Steps 1–13) with end-to-end invariants for $SO(3)$ rotation preservation, yield admissibility, positive Jacobian and thickness, linear momentum conservation, and damage irreversibility.
- [Linearization.lean](Papers/arxiv_2107_13062/Linearization.lean) (Appendix B): Analytical velocity variations along the kinematic-constitutive chain, tangent stiffness matrix $\mathbf{K}$, Fréchet differentiability of the discrete static residual, translational invariance, and momentum conservation.

## Building

```bash
lake build Papers_arxiv_2107_13062
```

# `arXiv:2108.09396v1` — Immersed Boundary Simulations of Cell-Cell Interactions in Whole Blood

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`, zero `sorry`s) of the analytical, discrete-operator,
constitutive, and geometric content of Kassen, Barrett, Shankar, and Fogelson
(`arXiv:2108.09396v1`, submitted 2021-08-20). All Lean declarations live in
`namespace Papers.arxiv_2108_09396`.

## Formalization Notes

Five minor sign and numerical prefactor discrepancies in the compiled source (`correction.tex`,
Appendix A boundary Taylor expansion; `forces.tex`, Appendix B second Piola–Kirchhoff tension
stress, Canham–Helfrich bending force, and dissipative force; and `fluid-discretization.tex`,
Section 3.2 discrete momentum equation) are formalized below with compiling counterexample
witnesses and exact amended statements.

Compiled source files (the source archive, reachable from `modeling-paper.tex`
before `\end{document}`): Andrew Kassen, Aaron Barrett, Varun Shankar, and Aaron L. Fogelson,
*Immersed boundary simulations of cell-cell interactions in whole blood*, *Journal of Computational
Physics* **467** (2022), 111499 (`DOI: 10.1016/j.jcp.2022.111499`, `arXiv:2108.09396v1`,
submitted 2021-08-20).

All five items below concern compiled formulas where exact algebraic rearrangement, Taylor
expansion, or first-variation differentiation of the paper's own governing equations and
energy/power densities gives a different sign or prefactor than the expression printed in the text.
All Lean declarations reside in `namespace Papers.arxiv_2108_09396`.

---

### Note 1: Sign of the Cubic Term in the Staggered-Grid Boundary Taylor Expansion (`correction.tex`, Appendix A)

1. **Source location (`correction.tex`, Appendix A, lines 33–40)**:
   In the boundary Taylor expansion of the linear ghost-cell second difference
   `h⁻² [2 γ_{i,k} - 3 u_{i,0,k} + u_{i,1,k}]` about `(h i, 0.5 h, h(k + 0.5))`,
   the middle line prints a minus sign on the cubic term of `u_{i,1,k} = u(y₀ + h)`:
   $$u + h u_y + \frac{h^2}{2} u_{yy} - \frac{h^3}{6} u_{yyy},$$
   and concludes with:
   $$\frac{3}{4} u_{yy} - \frac{5h}{24} u_{yyy} + \mathcal{O}(h^2).$$

2. **Mathematical explanation of the discrepancy**:
   Because the step from `y₀ = 0.5 h` to `y₁ = 1.5 h` is `+h`, the Taylor series of `u(y₀ + h)` has
   a positive third-order term `+(h³ / 6) u_{yyy}`. Combining `2(-h³ / 48) u_{yyy}` from `2 γ = 2 u(y₀ - h/2)`
   with `+(h³ / 6) u_{yyy}` from `u₁ = u(y₀ + h)` gives
   $$h^{-2}\left(-\frac{h^3}{24} + \frac{h^3}{6}\right) u_{yyy} = +\frac{h}{8} u_{yyy},$$
   rather than `-5h / 24 * u_{yyy}`. Note that the paper's main conclusions—the leading zeroth-order
   factor `3 / 4 * u_{yy}` and first-order `O(h)` consistency after scaling by `4 / 3`—remain
   completely valid. On `u(y) = y³`, `u''(h/2) = 3h` and `u'''(h/2) = 6`, so the exact stencil
   `(2 u(0) - 3 u(h/2) + u(3h/2)) / h²` evaluates to `3h = (3/4)(3h) + (h/8)(6)`, whereas
   `(3/4)(3h) - (5h/24)(6) = h ≠ 3h` for every `h ≠ 0`.

3. **Compiling Lean counterexample (`Papers/arxiv_2108_09396/BoundaryTaylor.lean`)**:
   - `Papers.arxiv_2108_09396.boundarySecondDiff_cubic_ne_printed`: proves for `u(y) = y³` and any `h ≠ 0` that
     `boundarySecondDiff h (u 0) (u (h / 2)) (u (3 * h / 2)) = (3 / 4) * u''(h / 2) + (h / 8) * u'''(h / 2) = 3 * h`
     and `≠ (3 / 4) * u''(h / 2) - (5 * h / 24) * u'''(h / 2)`.

4. **Amended theorems (`Papers/arxiv_2108_09396/BoundaryTaylor.lean`)**:
   - `Papers.arxiv_2108_09396.isBigO_boundarySecondDiff_numerator`: undivided expansion with `+(1 / 8) u'''(h/2) h³`
     on `𝓝 0`.
   - `Papers.arxiv_2108_09396.isBigO_boundarySecondDiff_taylor`,
     `Papers.arxiv_2108_09396.tendsto_boundarySecondDiff`, and
     `Papers.arxiv_2108_09396.isBigO_scaled_boundarySecondDiff`: exact `O(h²)` expansion, convergence to
     `(3 / 4) u''(0)`, and `O(h)` consistency after scaling by `4 / 3` on `𝓝[≠] 0`.

---

### Note 2: Area-Dilation Factor `I₂ + 1` in the Second Piola–Kirchhoff Stress Tensor (`forces.tex`, Appendix B, line 40)

1. **Source location (`forces.tex`, Appendix B, lines 36–41)**:
   For strain energy density `W(I₁, I₂)` expressed in the invariants `I₁ = 2 ε_μ^μ` and
   `I₂ = 4 ε + I₁ = det(g) det(ghat⁻¹) - 1`, line 40 states the second Piola–Kirchhoff stress as
   $$s^{\alpha\beta} = 2 \frac{\partial W}{\partial I_1} \hat{g}^{\alpha\beta} + 2 I_2 \frac{\partial W}{\partial I_2} g^{\alpha\beta}.$$

2. **Mathematical explanation of the discrepancy**:
   Since `I₂ + 1 = det(g) det(ghat⁻¹)`, Jacobi's determinant derivative formula gives
   $$\delta I_2 = \det(\hat{g}^{-1}) \, \delta(\det g) = \det(\hat{g}^{-1}) \det(g) \operatorname{tr}(g^{-1} \delta g) = (I_2 + 1) \operatorname{tr}(g^{-1} \delta g),$$
   so differentiating `W(I₁(g), I₂(g))` produces
   $$s^{\alpha\beta} = 2 \frac{\partial W}{\partial I_1} \hat{g}^{\alpha\beta} + 2 (I_2 + 1) \frac{\partial W}{\partial I_2} g^{\alpha\beta}.$$
   At the undeformed rest state `g = ghat`, one has `I₁ = I₂ = 0`, and both Skalak's law
   and the neo-Hookean law (`cell-energies.tex`) satisfy
   `∂W/∂I₁ = E / 2` and `∂W/∂I₂ = -E / 2`. Consequently, the exact stress vanishes identically
   (`s = 0`) at rest, whereas the printed formula omits the `+1` in `I₂ + 1` and evaluates to
   nonzero residual tension `E ghat⁻¹` whenever `E ≠ 0`, producing a nonzero inward radial force
   density `-(E / R) (cos θ, sin θ, 0)` on a circular cylinder of radius `R > 0` at rest.

3. **Compiling Lean counterexamples (`Papers/arxiv_2108_09396/ElasticForces.lean`)**:
   - `Papers.arxiv_2108_09396.piolaKirchhoffStressPrinted_rest_ne_zero`: proves that at rest `g = ghat = 1`,
     `I₂ = 0`, and `(dWdI1, dWdI2) = (E / 2, -E / 2)` (verified at `(0, 0)` for Skalak and
     neo-Hookean energies in `hasFDerivAt_skalakEnergy_zero` and `hasFDerivAt_neoHookeanEnergy_zero`),
     `piolaKirchhoffStressPrinted (E / 2) (-E / 2) 0 1 1 = E • 1 ≠ 0` for any `E ≠ 0`.
   - `Papers.arxiv_2108_09396.tensionForceDensity_printed_rest_cylinder_ne_zero`: proves on the
     circular cylinder `X(θ, z) = (R cos θ, R sin θ, z)` (`0 < R`) at rest `X = Xhat` that
     evaluating `tensionForceDensity` with `piolaKirchhoffStressPrinted` produces the nonzero radial
     residual force `-(E / R) • (cos θ, sin θ, 0)` whenever `E ≠ 0`.

4. **Amended definitions and theorems (`Papers/arxiv_2108_09396/ElasticForces.lean`)**:
   - `Papers.arxiv_2108_09396.hasDerivAt_strainTensorInv2`,
     `Papers.arxiv_2108_09396.hasDerivAt_strainEnergy_eq_half_trace_piolaKirchhoff`: rigorous Jacobi-formula
     derivation of `piolaKirchhoffStress`.
   - `Papers.arxiv_2108_09396.piolaKirchhoffStress_rest_eq_zero`,
     `Papers.arxiv_2108_09396.tensionForceDensity_rest_eq_zero`:
     vanishing of exact stress and tension force in the reference configuration whenever
     `dWdI1 + dWdI2 = 0`.

---

### Note 3: Prefactor `-2κ` vs. `-4κ` in the Canham–Helfrich Bending Force (`forces.tex`, Appendix B)

1. **Source location (`forces.tex`, Appendix B, lines 60–64; `cell-energies.tex`, line 68)**:
   From the Canham–Helfrich bending energy density `W_CH(H) = 2 κ (H - H')²` (`cell-energies.tex`),
   line 63 of `forces.tex` prints the normal bending force density:
   $$\mathbf{F}_{\mathrm{CH}} = -4\kappa\left(\Delta(H - H') + 2(H - H')(H^2 - K + H H')\right)\mathbf{n}.$$

2. **Mathematical explanation of the discrepancy**:
   Because `W_CH(H) = 2 κ (H - H')²` already carries the factor `2` (unlike the alternative
   convention `(κ / 2)(2H - c₀)²` or `κ(H - H')²`), taking `F_CH = -δ ∫ W_CH dA` for normal
   variations `δX = φ n` produces the prefactor `-2κ` rather than `-4κ` (with our sign convention
   for `H` relative to outward unit normal `n`: `H = -1/R` on a sphere of radius `R` and
   `H = -1/(2R)` on a circular cylinder of radius `R`). Specifically:
   - On a sphere of radius `R > 0`, `E_sphere(R) = 4πR² · 2κ(-1/R - H')² = 8πκ(1 + R H')²` has
     radial derivative `16πκ H'(1 + R H')`; dividing `-E'_sphere(R)` by surface area `4πR²`
     gives `-4κ H'(1 + R H') / R²`, which matches `-2κ` in `canhamHelfrichForce`, whereas `-4κ`
     gives twice that value when `κ ≠ 0`, `H' ≠ 0`, `1 + R H' ≠ 0`.
   - On a circular cylinder of radius `R > 0` and length `L > 0` with `H' = 0` (the RBC spontaneous
     curvature used in `cell-energies.tex`), `E_cyl(R) = 2πRL · 2κ(-1/(2R))² = πκL / R` has radial
     derivative `-πκL / R²`, so the outward radial restoring force per area is
     `-E'_cyl(R) / (2πRL) = κ / (2 R³)`. The formula with `-2κ` reproduces `κ / (2 R³)`, whereas
     `-4κ` gives `κ / R³`.

3. **Compiling Lean counterexamples (`Papers/arxiv_2108_09396/BendingForces.lean`)**:
   - `Papers.arxiv_2108_09396.canhamHelfrichForcePrinted_sphere_ne`: discrepancy on spheres with `κ ≠ 0`,
     `R > 0`, `H' ≠ 0`, `1 + R H' ≠ 0`.
   - `Papers.arxiv_2108_09396.canhamHelfrichForcePrinted_cyl_ne`: discrepancy on cylinders at `H' = 0` for any
     `κ ≠ 0`, `R > 0`.

4. **Amended definitions and theorems (`Papers/arxiv_2108_09396/BendingForces.lean`)**:
   - `Papers.arxiv_2108_09396.canhamHelfrichForce`,
     `Papers.arxiv_2108_09396.canhamHelfrichForce_sphere_eq_neg_deriv_div_area`,
     `Papers.arxiv_2108_09396.canhamHelfrichForce_cyl_eq`, and
     `Papers.arxiv_2108_09396.canhamHelfrichForce_outwardCylinder`
     (bridged directly to `ParametricSurface.meanCurvature` and `ParametricSurface.gaussCurvature`).

---

### Note 4: Viscosity Prefactor `ν/2` vs. `ν` in the Dissipative Force Density (`forces.tex`, Appendix B)

1. **Source location (`forces.tex`, Appendix B, lines 74–77; `cell-energies.tex`, line 81)**:
   From the dissipative power density (`cell-energies.tex`)
   $$W_{\mathrm{dissip}} = \frac{\nu}{2}\left(\frac{\dot{\lambda}_1^2}{\lambda_1^2} + \frac{\dot{\lambda}_2^2}{\lambda_2^2}\right) = \frac{\nu}{8}\operatorname{tr}\!\left((g^{-1}\dot{g})^2\right),$$
   line 76 of `forces.tex` prints the dissipative force density:
   $$\mathbf{F}_{\mathrm{dissip}} = \frac{\nu}{\sqrt{g}}\left(\sqrt{g}\, g^{\alpha\mu} \dot{g}_{\mu\lambda} g^{\lambda\beta} \mathbf{X}_{,\beta}\right)_{,\alpha}.$$

2. **Mathematical explanation of the discrepancy**:
   Along principal stretches `g = diag(λ₁², λ₂²)`, differentiating `g` gives
   `gdot = diag(2 λ₁ dλ₁, 2 λ₂ dλ₂)`, so `tr((g⁻¹ gdot)²) = 4 (dλ₁² / λ₁² + dλ₂² / λ₂²)`.
   Hence `W_dissip = (ν / 8) tr(g⁻¹ gdot g⁻¹ gdot)`. Varying `gdot` with respect to surface velocity
   gives `δ W_dissip = (ν / 4) tr(g⁻¹ gdot g⁻¹ δgdot) = (1 / 2) tr((ν / 2) g⁻¹ gdot g⁻¹ δgdot)`.
   Thus the first variation `-δ ∫ W_dissip dA` with respect to velocity `U` yields the viscous stress
   `(ν / 2) g⁻¹ gdot g⁻¹` (prefactor `ν / 2`), whereas the printed dissipative force equation in
   `forces.tex` carries prefactor `ν`, generating twice the local dissipation rate for every
   nonzero symmetric `gdot` when `ν ≠ 0` (and evaluating to `(4 ν, 0, 0)` instead of `(2 ν, 0, 0)`
   on the flat plane `X(p) = (p₀, p₁, 0)` under `U(p) = (p₀², 0, 0)`).

3. **Compiling Lean counterexamples (`Papers/arxiv_2108_09396/DissipativeForces.lean`)**:
   - `Papers.arxiv_2108_09396.viscousStress_printed_vs_exact_mismatch`: for any `ν ≠ 0`, `g.PosDef`,
     `gdot.IsSymm`, and `gdot ≠ 0`, `tr(viscousStress ν g gdot * gdot) = 2 * tr(viscousStress (ν / 2) g gdot * gdot) ≠ tr(viscousStress (ν / 2) g gdot * gdot)`.
   - `Papers.arxiv_2108_09396.dissipativeForceDensity_planar_stretch_ne`: on `X(p) = (p₀, p₁, 0)` and
     `U(p) = (p₀², 0, 0)`, `dissipativeForceDensity ν X U ξ ≠ dissipativeForceDensity (ν / 2) X U ξ`
     whenever `ν ≠ 0`.

4. **Amended theorems (`Papers/arxiv_2108_09396/DissipativeForces.lean`)**:
   - `Papers.arxiv_2108_09396.trace_inv_mul_diag_stretch`,
     `Papers.arxiv_2108_09396.dissipativePower_eq_eighth_trace_diag_stretch`,
     and `Papers.arxiv_2108_09396.hasDerivAt_dissipativePower`: exact equivalence `W_dissip = (ν / 8) tr((g⁻¹ gdot)²)`
     and variational stress `viscousStress (ν / 2) g gdot`.
   - `Papers.arxiv_2108_09396.trace_inv_mul_symm_sq_nonneg`,
     `Papers.arxiv_2108_09396.trace_inv_mul_symm_sq_eq_zero_iff`:
     nonnegativity and strict positivity characterization of local viscous dissipation for
     positive definite `g`.

---

### Note 5: Sign of `ρ⁻¹ (f^{n+1} - ∇_h p^n)` in the Backward-Forward Euler Momentum Equation (`fluid-discretization.tex`, Section 3.2)

1. **Source location (`fluid-discretization.tex`, Section 3.2, lines 44–62; `immersed-boundary.tex`, line 10)**:
   Discretizing the Navier–Stokes momentum equation (`immersed-boundary.tex`)
   $$\rho\left(\frac{\partial \mathbf{u}}{\partial t} + \nabla\cdot(\mathbf{u}\otimes\mathbf{u})\right) = \mu\Delta\mathbf{u} - \nabla p + \mathbf{f},$$
   line 45 of `fluid-discretization.tex` prints the discrete Helmholtz solve:
   $$(I - k\rho^{-1}\mu\Delta_h)\mathbf{u}^\ast = \mathbf{u}^n - k\left[\nabla_h\cdot(\mathbf{u}^n\otimes\mathbf{u}^n) + \rho^{-1}\left(\mathbf{f}^{n+1} - \nabla_h p^n\right)\right],$$
   paired with the Brown–Cortez–Minion PmII updates `p^{n+1} = p^n + (ρ I - k μ Δ_h) q^{n+1}`
   (line 57) and `u^{n+1} = u* - k ∇_h q^{n+1}` (line 61).

2. **Mathematical explanation of the discrepancy**:
   Dividing the Navier–Stokes momentum equation by `ρ` and advancing `μ Δ u` implicitly and the
   remaining terms explicitly gives
   $$(I - k\rho^{-1}\mu\Delta_h)\mathbf{u}^\ast = \mathbf{u}^n - k\left[\nabla_h\cdot(\mathbf{u}^n\otimes\mathbf{u}^n) - \rho^{-1}\left(\mathbf{f}^{n+1} - \nabla_h p^n\right)\right],$$
   i.e., `+ k ρ⁻¹ f^{n+1} - k ρ⁻¹ ∇_h p^n`. Because the printed discrete momentum equation writes
   `+ ρ⁻¹ (f^{n+1} - ∇_h p^n)` inside `-k[⋯]`, the sign on both the external body force and the
   pressure gradient is reversed. Moreover, eliminating `u* = u^{n+1} + k ∇_h q^{n+1}` under the
   amended sign absorbs `+ (ρ I - k μ Δ_h) q^{n+1}` into `p^n` to recover the exact PmII pressure
   update `p^{n+1} = p^n + (ρ I - k μ Δ_h) q^{n+1}`, whereas the printed sign absorbs the opposite
   update `p^n - (ρ I - k μ Δ_h) q^{n+1}`.

3. **Compiling Lean counterexample (`Papers/arxiv_2108_09396/FluidDiscretization.lean`)**:
   - `Papers.arxiv_2108_09396.macMomentumRHSPrinted_pmII_ne`: on a `2 × 2 × 2` periodic MAC grid
     with `k = ρ = h = 1`, `μ = 0`, `uPrev = 0`, `pPrev = 0`, `q = 1_{(0,0,0)}`,
     `uStar = macGrad 1 q`, and `fNext = -uStar`, `uStar` solves the printed momentum stage
     `macHelmholtz 1 1 0 1 uStar = macMomentumRHSPrinted 1 1 1 0 fNext 0`, `q` solves the PmII
     Poisson equation `1 * Δ_h q = ∇_h · uStar`, and `pmIIVelocityUpdate 1 1 uStar q` is discretely
     divergence-free, yet `macHelmholtz 1 1 0 1 (pmIIVelocityUpdate 1 1 uStar q) ≠ macMomentumRHSPrinted 1 1 1 0 fNext (pmIIPressureUpdate 1 1 0 1 0 q)`.

4. **Amended definitions and theorems (`Papers/arxiv_2108_09396/FluidDiscretization.lean`)**:
   - `Papers.arxiv_2108_09396.macMomentumRHS`: repaired momentum right-hand side
     `U - k • (macAdvection h U - ρ⁻¹ • (f - macGrad h p))`.
   - `Papers.arxiv_2108_09396.macHelmholtz_pmIIVelocityUpdate_eq`: exact Brown–Cortez–Minion PmII
     momentum-pressure consistency theorem replacing `pPrev` with
     `pmIIPressureUpdate ρ k μ h pPrev qNext`.

## Source & Attribution

- **Title**: *Immersed boundary simulations of cell-cell interactions in whole blood*
- **Author(s)**: Andrew Kassen, Aaron Barrett, Varun Shankar, Aaron L. Fogelson
- **Copyright**: Copyright © 2021 Andrew Kassen, Aaron Barrett, Varun Shankar, Aaron L. Fogelson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.09396v1 (`arXiv:2108.09396v1`, 2021-08-20); DOI: https://doi.org/10.1016/j.jcp.2022.111499; *Journal of Computational Physics* **467** (2022), 111499
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope and Boundaries

- **Compiled-source scope**: Covers every `.tex` file reachable from
  `modeling-paper.tex` through `\end{document}`: `introduction.tex`,
  `methods.tex`, `immersed-boundary.tex`, `fluid-discretization.tex` (with `disc-figure.tex`),
  `cell-energies.tex`, `rbf-interpolation.tex`, `rbf-quadrature.tex`, `results.tex`
  (`convergence.tex`, `energy.tex` with `energy-fig.tex`, `rbc-behaviors.tex`, `collisions.tex`,
  `whole-blood.tex`), `discussion.tex`, `correction.tex`, and `forces.tex`. Un-`\input`ed draft
  files (`cell-models.tex`, `rbf-interpolation_new.tex`) are excluded.
- **What is formalized**: Exact continuous 3D Navier–Stokes Couette shear flows, discrete 1D/3D IB
  delta kernels (`romaKernel1D`, `cosineKernel1D`, `cubicBSpline1D`, `tensorKernel3D`) and
  integer-grid partition of unity, continuum and discrete RBF-IB interpolation/spreading adjointness
  vs. two-set non-adjointness, the spatial convergence ratio and parametric `L²` norm, spread-form
  discrete total energy, fictitious collision force, the Agresar timestep condition, continuous and
  periodic 3D staggered MAC operators, Morinishi `Div.-S2` momentum and kinetic-energy conservation,
  MAC Helmholtz symmetry/coercivity/injectivity, Projection Method II exact discrete
  incompressibility and momentum-pressure consistency, staggered-grid boundary Taylor analysis and
  symmetric positive definite Helmholtz boundary correction with unique timestep solvability,
  constitutive energy/power laws and surface energy functional with reference Evans–Fung RBC,
  ellipsoidal platelet, and flat/bumpy endothelium surfaces, spherical Bauer/endothelium spiral
  nodes, non-vacuous `(m + 1)²`-dimensional spherical-harmonic polyharmonic spline interpolation
  and discrete differentiation matrices, `φ(r) = r` spherical quadrature with rotational constancy
  of `Lφ`, and variational elastic/bending/viscous membrane force densities.
- **What lies outside deductive formalization**: The large-scale 3D floating-point numerical
  simulation runs, convergence tables, wall-profile/trajectory plots, and biological behavior
  observations (`rbc-behaviors.tex`, `collisions.tex`, `whole-blood.tex`, `discussion.tex`) are
  empirical HPC simulation outputs rather than proved theorems; for those sections, the
  formalization covers the analytical PDE flows, kernel definitions, convergence ratio identity,
  discrete energy, collision force, stopping criterion, and boundary/cell parametrizations.

---

## Module Architecture (`13` Leaf Modules + Umbrella)

- Umbrella: `Papers/arxiv_2108_09396.lean` (`Papers.arxiv_2108_09396`)
- **Module 1 — `DiscreteKernels.lean`** (`immersed-boundary.tex`, `convergence.tex`,
  `collisions.tex`, `whole-blood.tex`):
  1D/3D compactly supported regularized delta kernels (`romaKernel1D`, `cosineKernel1D`,
  `cubicBSpline1D`, `tensorKernel3D`) with nonnegativity, symmetry, compact support, unit stencil
  sums, first-moment identities, and 1D/3D integer-lattice partition of unity
  (`sum_tensorKernel3D_eq_one`).
- **Module 2 — `ImmersedBoundary.lean`** (`immersed-boundary.tex`, `convergence.tex`, `energy.tex`,
  `rbc-behaviors.tex`, `collisions.tex`, `whole-blood.tex`):
  Continuous 3D incompressible Navier–Stokes Couette shear flows (`couetteVelocity`,
  `isClassicalNavierStokesOn_couetteVelocity`), continuum regularized IB interpolation/spreading and
  formal `L²` power balance (`continuumInterp`, `continuumSpread`, `continuumPowerBalance_eq`),
  discrete RBF-IB interpolation/spreading with one-set adjointness (`discretePowerBalance_eq`) and
  a compactly supported two-set non-adjointness witness (`exists_nonadjoint_rbfib_witness`),
  `convergence_ratio_eq`, `paramSurfaceL2Sq`, `discreteSpreadTotalEnergy_eq_discreteTotalEnergy`,
  `fictitiousCollisionForce`, and `agresar_stopping_condition_iff`.
- **Module 3 — `FluidDiscretization.lean`** (`fluid-discretization.tex`, `disc-figure.tex`):
  Continuous centered difference/average operators (`centeredDiff`, `centeredAvg`,
  `centeredDiff_centeredDiff`), 3D staggered MAC operators (`MACVelocity`, `macDiv`, `macGrad`,
  `macLaplacian`), Morinishi `Div.-S2` discrete advection (`macAdvection`) with exact momentum
  conservation (`sum_macAdvection_eq_zero`) and divergence-free kinetic-energy conservation
  (`sum_macVelocity_mul_macAdvection_eq_zero`), MAC Helmholtz symmetry/coercivity/injectivity
  (`macHelmholtz`, `sum_sq_le_sum_mul_macHelmholtz`, `injective_macHelmholtz`), Projection Method II
  exact discrete incompressibility (`macDiv_pmIIVelocityUpdate_eq_zero`,
  `sum_pmIIVelocityUpdate_mul_macGrad_eq_zero`), PmII momentum-pressure elimination
  (`macHelmholtz_pmIIVelocityUpdate_eq`), and `## Formalization Notes` Note 5 counterexample
  (`macMomentumRHSPrinted_pmII_ne`).
- **Module 4 — `BoundaryTaylor.lean`** (`correction.tex`):
  Linear ghost-cell extrapolation (`ghostValue`), staggered boundary second difference
  (`boundarySecondDiff`), exact `O(h²)` Taylor expansion (`isBigO_boundarySecondDiff_taylor`),
  zeroth-order `3/4` limit (`tendsto_boundarySecondDiff`), `O(h)` consistency after scaling
  (`isBigO_scaled_boundarySecondDiff`), and the `## Formalization Notes` Note 1 cubic witness
  (`boundarySecondDiff_cubic_ne_printed`).
- **Module 5 — `BoundaryCorrection.lean`** (`correction.tex`):
  3D staggered-grid modified identity and discrete Laplacian (`StaggeredGrid3D`, `modifiedIdentity`,
  `modifiedDiscreteLaplacian`), symmetric positive definiteness of the modified Helmholtz operator
  (`modifiedHelmholtz`, `posDef_modifiedHelmholtz`, `isUnit_modifiedHelmholtz`), unique solvability
  of the modified timestepping stage (`modifiedTimestepRHS`, `existsUnique_modifiedTimestep`), and
  non-symmetry of naive `4/3` boundary row scaling (`not_isSymm_naiveBoundaryScale`).
- **Module 6 — `CellEnergies.lean`** (`cell-energies.tex`):
  Hookean spring energy (`hookeanEnergy`), damped spring power (`dampedSpringPower`), strain
  invariants (`strainInv1`, `strainInv2`), Skalak's law (`skalakEnergy`), neo-Hookean law
  (`neoHookeanEnergy`), Canham–Helfrich bending energy (`canhamHelfrichEnergy`), and viscoelastic
  dissipative power (`dissipativePower`).
- **Module 7 — `ReferenceSurfaces.lean`** (`cell-energies.tex`, `whole-blood.tex`):
  Smooth reference parametrizations for the Evans–Fung biconcave RBC (`rbcRefSurface`,
  axisymmetry, equatorial symmetry, biconcavity `0.105 < 0.27`), ellipsoidal platelet
  (`plateletRefSurface`), periodic flat/bumpy endothelium walls (`flatEndoSurface`,
  `bumpyEndoSurface`, `bumpyEndoHeight_mean_eq_one`), and the surface energy functional
  (`surfaceEnergyFunctional`).
- **Module 8 — `SurfaceRBF.lean`** (`rbf-interpolation.tex`, `rbf-quadrature.tex`,
  `whole-blood.tex`):
  Spherical parametrization (`sphereParam`, `sphereParamVec`), chordal distance formula, pullback
  surface Jacobian `|cos φ|`, Bauer spiral nodes (`bauerPhi`, `bauerTheta`, `bauerPoint`) avoiding
  both poles with global injectivity (`injective_bauerPoint`), periodic endothelium spiral
  (`endoSpiralPhi`, `endoSpiralTheta`, `injective_endoSpiral`), and surface quadrature weight
  pullbacks (`paramQuadWeight`, `surfaceQuadWeight`).
- **Module 9 — `SphericalRBF.lean`** (`rbf-interpolation.tex`):
  Ambient degree-`≥ 2` polynomial non-unisolvency on `S²` (`not_isPolyUnisolventOn_sphere`), the
  `(m + 1)²`-dimensional spherical harmonic space (`sphericalHarmonicsUpTo`,
  `finrank_sphericalHarmonicsUpTo`), strict conditional positive definiteness on `S²`
  (`isStrictlyCPD_sphere_signedPolyharmonicKernel`, `isStrictlyCPD_rbcSphereKernel`,
  `isStrictlyCPD_neg_chordal_constants`), non-vacuous existence of unisolvent spherical node sets
  for every degree `m` (`exists_isSphericalHarmonicUnisolvent_sphere`), invertibility equivalence
  (`isUnit_sphericalRBFSaddleMatrix_iff`, `isSphericalHarmonicUnisolvent_iff_mulVec_injective`),
  spherical RBF interpolation and exact spherical harmonic reproduction (`sphericalRBFInterpolant`,
  `sphericalRBFInterpolant_node`, `sphericalRBFInterpolant_eq_of_mem`), and discrete surface
  operator matrices (`discreteRBFMatrix`, `discreteRBFMatrix_mulVec_interpolant`).
- **Module 10 — `RBFQuadrature.lean`** (`rbf-quadrature.tex`):
  Chordal inner-product identity (`norm_sub_sq_sphere`), unconditional rotational constancy of the
  spherical radial integral `Lφ` (`integral_radial_toSphere_eq`), `φ(r) = r` RBF spherical
  quadrature (`rbfQuadMatrix`, unconditional invertibility `isUnit_rbfQuadMatrix`,
  `existsUnique_rbfQuadSolution`, orthogonal invariance, regular octahedron weights
  `rbfQuadSolution_octahedron`, and `integral_chordalDist_sphere`).
- **Module 11 — `ElasticForces.lean`** (`forces.tex`, `cell-energies.tex`):
  Hookean/damped spring force (`springForce`), Green–Lagrange strain tensor
  (`greenLagrangeStrain`), invariant calculus via Jacobi's determinant formula
  (`hasDerivAt_strainTensorInv1`, `hasDerivAt_strainTensorInv2`), variational second Piola–Kirchhoff
  stress (`piolaKirchhoffStress`) and tension force density (`tensionForceDensity`), plus the
  `## Formalization Notes` Note 2 rest-state counterexamples (`piolaKirchhoffStressPrinted_rest_ne_zero`,
  `tensionForceDensity_printed_rest_cylinder_ne_zero`).
- **Module 12 — `BendingForces.lean`** (`forces.tex`, `cell-energies.tex`):
  Shape tensor and Weingarten curvature bridges (`shapeTensor_trace_eq_two_mul_meanCurvature`,
  `shapeTensor_det_eq_gaussCurvature`) and Canham–Helfrich normal bending force
  (`canhamHelfrichForce`) verified radially on spheres and outward cylinders, plus the `## Formalization Notes`
  Note 3 counterexamples (`canhamHelfrichForcePrinted_sphere_ne`,
  `canhamHelfrichForcePrinted_cyl_ne`).
- **Module 13 — `DissipativeForces.lean`** (`forces.tex`, `cell-energies.tex`):
  Viscoelastic metric rate (`metricRate`), viscous stress (`viscousStress`), local dissipation
  coercivity (`trace_inv_mul_symm_sq_eq_zero_iff`), and dissipative force
  (`dissipativeForceDensity`), plus the `## Formalization Notes` Note 4 counterexamples
  (`viscousStress_printed_vs_exact_mismatch`, `dissipativeForceDensity_planar_stretch_ne`).

---

## Source Correspondence Summary

All Lean declarations below reside in `namespace Papers.arxiv_2108_09396`.

| Compiled Source Section | Module(s) | Key Lean Declarations | Mathematical Content |
|:--- |:--- |:--- |:--- |
| Immersed Boundary & RBF-IB (`immersed-boundary.tex`) | `DiscreteKernels`, `ImmersedBoundary` | `couetteVelocity`, `isClassicalNavierStokesOn_couetteVelocity`, `continuumInterp`, `continuumSpread`, `continuumPowerBalance_eq`, `discreteInterp`, `discreteSpread`, `discretePowerBalance_eq`, `exists_nonadjoint_rbfib_witness` | Continuous incompressible Navier–Stokes Couette shear flows, continuum and discrete RBF-IB interpolation/spreading, classical adjointness, and two-set non-adjointness for `n_s > n_d`. |
| Fluid Discretization (`fluid-discretization.tex`, `disc-figure.tex`) | `FluidDiscretization` | `centeredDiff`, `centeredAvg`, `MACVelocity`, `macDiv`, `macGrad`, `macAdvection`, `sum_macVelocity_mul_macAdvection_eq_zero`, `macHelmholtz`, `injective_macHelmholtz`, `pmIIVelocityUpdate`, `macDiv_pmIIVelocityUpdate_eq_zero`, `macHelmholtz_pmIIVelocityUpdate_eq`, `macMomentumRHSPrinted_pmII_ne` | Continuous and 3D MAC staggered-grid operators, Morinishi `Div.-S2` discrete momentum & kinetic-energy conservation, MAC Helmholtz symmetry/coercivity, PmII exact incompressibility, and PmII momentum-pressure elimination (Note 5). |
| Cell Energies (`cell-energies.tex`) | `CellEnergies`, `ReferenceSurfaces` | `surfaceEnergyFunctional`, `hookeanEnergy`, `dampedSpringPower`, `strainInv1`, `strainInv2`, `skalakEnergy`, `neoHookeanEnergy`, `canhamHelfrichEnergy`, `dissipativePower`, `rbcRefSurface`, `plateletRefSurface` | Surface energy functional, five constitutive energy/power laws (nonnegativity, rigidity, derivatives at rest), and smooth Evans–Fung RBC and ellipsoidal platelet reference geometries. |
| Geometry of Reconstructed Surfaces: RBF Interpolation & Quadrature (`rbf-interpolation.tex`, `rbf-quadrature.tex`) | `SurfaceRBF`, `SphericalRBF`, `RBFQuadrature` | `sphereParam`, `bauerPoint`, `injective_bauerPoint`, `sphericalHarmonicsUpTo`, `finrank_sphericalHarmonicsUpTo`, `isStrictlyCPD_rbcSphereKernel`, `exists_isSphericalHarmonicUnisolvent_sphere`, `isUnit_sphericalRBFSaddleMatrix_iff`, `sphericalRBFInterpolant`, `discreteRBFMatrix`, `integral_radial_toSphere_eq`, `rbfQuadMatrix`, `isUnit_rbfQuadMatrix`, `rbfQuadSolution_octahedron` | Spherical parametrization & chordal metric, injective pole-avoiding Bauer spiral, non-vacuous `(m + 1)²`-dimensional spherical-harmonic PHS interpolation and differentiation matrices, rotational constancy of `Lφ`, and unconditionally invertible spherical quadrature. |
| Results: Convergence, Energy Estimates, RBC Behaviors, Collisions, & Whole Blood (`convergence.tex`, `energy.tex`, `rbc-behaviors.tex`, `collisions.tex`, `whole-blood.tex`) | `DiscreteKernels`, `ImmersedBoundary`, `ReferenceSurfaces`, `SurfaceRBF` | `romaKernel1D`, `cosineKernel1D`, `cubicBSpline1D`, `sum_tensorKernel3D_eq_one`, `convergence_ratio_eq`, `paramSurfaceL2Sq`, `discreteSpreadTotalEnergy_eq_discreteTotalEnergy`, `fictitiousCollisionForce`, `agresar_stopping_condition_iff`, `endoSpiralPhi`, `endoSpiralTheta`, `bumpyEndoHeight`, `bumpyEndoHeight_mean_eq_one` | Discrete 1D/3D delta kernels (partition of unity, moments, compact support), convergence ratio & `L²` norm, spread-form discrete total energy, fictitious collision force, Agresar stopping inequality, Couette regimes, and bumpy vs. flat endothelium mean height. |
| Appendix A: Boundary Error Correction for Staggered Grids (`correction.tex`) | `BoundaryTaylor`, `BoundaryCorrection` | `ghostValue`, `boundarySecondDiff`, `isBigO_boundarySecondDiff_taylor`, `tendsto_boundarySecondDiff`, `isBigO_scaled_boundarySecondDiff`, `boundarySecondDiff_cubic_ne_printed`, `modifiedIdentity`, `modifiedDiscreteLaplacian`, `posDef_modifiedHelmholtz`, `existsUnique_modifiedTimestep`, `not_isSymm_naiveBoundaryScale` | Linear ghost extrapolation `O(h²)` Taylor expansion (0th-order `3/4` factor, Note 1 cubic term), `O(h)` consistency after scaling, modified Helmholtz SPD proof, unique timestep solvability, and non-symmetry of naive `4/3` row scaling. |
| Appendix B: Force Models (`forces.tex`) | `ElasticForces`, `BendingForces`, `DissipativeForces` | `springForce`, `greenLagrangeStrain`, `piolaKirchhoffStress`, `piolaKirchhoffStressPrinted_rest_ne_zero`, `tensionForceDensity_printed_rest_cylinder_ne_zero`, `tensionForceDensity`, `shapeTensor`, `canhamHelfrichForce`, `canhamHelfrichForcePrinted_cyl_ne`, `metricRate`, `viscousStress`, `dissipativeForceDensity`, `dissipativeForceDensity_planar_stretch_ne` | Variational derivation of elastic, bending, and viscoelastic membrane force densities from the constitutive laws of `cell-energies.tex` and counterexample witnesses for Notes 2–4. |

---

# Revisiting Shikhmurzaev's Approach to the Contact Line Problem (`arXiv:2112.12406v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Revisiting Shikhmurzaev's approach to the contact line problem*
- **Author(s)**: Amrita Ghosh, Barbara Niethammer, Juan J. L. Velazquez
- **Copyright**: Copyright © 2021 Amrita Ghosh, Barbara Niethammer, Juan J. L. Velazquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12406 (`arXiv:2112.12406`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Verification Status

This directory formalizes the compiled LaTeX preprint `Revision_new.tex` (`arXiv:2112.12406v4`, together with its solid-wedge figures `1.jpg`–`3.jpg`) in Lean 4 (`v4.36.0`, `module` system). Every declaration is placed strictly inside `namespace Papers.arxiv_2112_12406` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

All modules, theorems, reductions, asymptotic limits, and non-vacuity / discrepancy counterexample witnesses compile with zero `sorry`s and depend exclusively on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no custom axioms, external megatheorems, or unproved conjecture binders are introduced.

Ten localized sign, index, trace, omission, or definition discrepancies identified in `arXiv:2112.12406v4` during formal proof construction are documented with constructive counterexample witnesses and sharp repairs in [Formalization Notes](#formalization-notes).

## Canonical Upstream Infrastructure Reused

* `PaperLib.Geometry.TangentialCalculus.Divergence` (`IsCompactOrientedC2Surface`, `ambientJacobian`, `ambientGrad`, `ambientHessian`, `vecSurfaceDiv`, `tensorSurfaceDiv`, `meanCurvature`, `scalarTangentialGrad`, `tangentProj`, `IsUnitNormal`, `IsTangentialVec`, `IsInPlaneTensor`, `euclideanSurfaceMeasure`, `euclideanCurveMeasure`, `upperSphereGraphChart`, `circularCylinderChart`, `planeNormal`, `sphereUnitNormal`, `ofEuclidean3`, `toEuclidean3`)
* `PaperLib.Geometry.SmoothBoundary.Stationarity` & `TauCeti.Geometry.Euclidean.Volume.Measure` (`TauCeti.PDE.IsCompactSmoothDomain`, `TauCeti.PDE.boundaryOutwardUnitNormal`, `TauCeti.PDE.surfaceMeasure`, `TauCeti.PDE.divVec`)
* `TauCeti.Analysis.Matrix.Frobenius` (`⟪A, B⟫_ℝ`)

## Module Map

| Module | Paper Coverage | Main Contents |
| :--- | :--- | :--- |
| [`SurfaceGeometry.lean`](Papers/arxiv_2112_12406/SurfaceGeometry.lean) | §2.1.1, §2.3.1, §3.1.1, App. A.1–A.3 | Ambient tensor calculus, deviatoric stress splittings, rigid velocity kinematics (`rigidVelocity`), moving-interface transport, surface IBP, 2D graph geometry |
| [`ConservationLaws.lean`](Papers/arxiv_2112_12406/ConservationLaws.lean) | §2.2, §2.2.1 | Distributional mass/momentum/energy pairings and weak-to-strong Du Bois–Reymond mass conservation (`spatialMassFluxPairing_eq_ibp`, `weakMassResidualSpatial_forall_eq_zero_iff_strong`) |
| [`MomentumLaws.lean`](Papers/arxiv_2112_12406/MomentumLaws.lean) | §2.2.2 | Bulk, gas, interfacial, capillary, and contact-line momentum residuals and spatial tensor integration by parts (`spatialMomentumFluxPairing_eq_ibp_threePhaseJumps`) |
| [`EnergyLaws.lean`](Papers/arxiv_2112_12406/EnergyLaws.lean) | §2.2.3 | Total/internal energy balances, kinetic subtraction derivations, and contact-line Galilean energy equivalence (`contactLineTotalEnergyResidual_iff_internalEnergy`) |
| [`EntropyProduction.lean`](Papers/arxiv_2112_12406/EntropyProduction.lean) | §2.3.1 `(2.36)`–`(2.49)` | Entropy fluxes, Gibbs–Euler relations, bulk entropy production, and discrepancy witnesses for `(2.39)` and `(2.49)` |
| [`InterfacialEntropy.lean`](Papers/arxiv_2112_12406/InterfacialEntropy.lean) | §2.3.1 `(2.50)`–`(2.51)` | Exact Weingarten-coupled interfacial entropy production (`liquidInterfaceEntropyProduction_exact`, `gasSolidInterfaceEntropyProduction_exact`) and circular-cylinder discrepancy witnesses |
| [`IsothermalLimit.lean`](Papers/arxiv_2112_12406/IsothermalLimit.lean) | §2.1.1, §2.3.2, §2.3.4 | Fourier heat conduction, high-conductivity limits, and 3D two-domain nonlinear heat transmission constancy (`isothermal_transmission_eq_const`) + radial sharpness |
| [`OnsagerConstitutive.lean`](Papers/arxiv_2112_12406/OnsagerConstitutive.lean) | §1 `(1.1)`, §2.3.2 `(2.52)`–`(2.62)` | Empirical dynamic contact-angle law, Onsager linear constitutive equations, Second-Law `*_nonneg`, and deviatoric trace witnesses for `(2.53)` and `(2.56)` |
| [`ContactLineConstitutive.lean`](Papers/arxiv_2112_12406/ContactLineConstitutive.lean) | §2.3.3 `(2.63)`–`(2.81)` | Uniform gas pressure `(2.63)`, Marangoni/slip/barotropic closures, Young's law, missing condition `(2.81)`, and discrepancy witnesses for `(2.65)`, `(2.72)`, `(2.74)` |
| [`ThinFilmReduced.lean`](Papers/arxiv_2112_12406/ThinFilmReduced.lean) | §3.1.2 `(3.17)`–`(3.19)` | Hydrostatic capillary pressure, quadratic Poiseuille–Marangoni velocity profile, and Leibniz depth-integrated free-surface conservation |
| [`ThinFilmLimits.lean`](Papers/arxiv_2112_12406/ThinFilmLimits.lean) | §3.1.2 `(3.15)`–`(3.16)`, §3.2, Rmk 1–2 | Fourth-order `IsSmallSlipThinFilmPDE`, `IsSmallSlipContactBC`, no-slip (`β → ∞`) and large-slip (`β → 0⁺`) asymptotics, and parabolic droplet witnesses |
| [`SolidWedgeMeniscus.lean`](Papers/arxiv_2112_12406/SolidWedgeMeniscus.lean) | §3.3, Figs. 4–5 (`1.jpg`–`3.jpg`) | Entering-wedge kinematics, classical Navier-slip jump vs. Shikhmurzaev continuous meniscus creation, and Sturm–Liouville inner uniqueness (`wedge_inner_bvp_unique`) |
| [`ThinFilmScaling.lean`](Papers/arxiv_2112_12406/ThinFilmScaling.lean) | §3.1, §3.1.1 | Nondimensional thin-film rescaling maps, strain-rate tractions, Navier–Stokes rescaling, and reciprocal Reynolds-number discrepancy witness |
| [`ThinFilmAsymptotics.lean`](Papers/arxiv_2112_12406/ThinFilmAsymptotics.lean) | §3.1.1 `(3.1)`–`(3.4)` | Fourth-order cosine Taylor remainder and full `ε → 0⁺` derivation (`rescaledLubrication_to_smallSlipThinFilm`) |
| [`ModelSummary.lean`](Papers/arxiv_2112_12406/ModelSummary.lean) | §2.4 `(2.92)`–`(2.95c)` | Summary isothermal system, end-to-end §2.1–§2.4 synthesis (`shikhmurzaev_isothermal_summary_of_constitutive`), planar 3D-to-2D bridge, and curved domain witnesses |

## Formalization Notes

This section records mathematical statement discrepancies identified in the compiled preprint `Revision_new.tex` (Amrita Ghosh, Barbara Niethammer, and Juan J. L. Velazquez, *"Revisiting Shikhmurzaev's approach to the contact line problem"*, `arXiv:2112.12406v4`) during Lean 4 formalization. Each entry cites the exact location in `arXiv:2112.12406v4`, explains the discrepancy under the paper's standing assumptions, and points to the verified Lean 4 counterexample theorem and sharp repair proved under standard Lean axioms.

---

### 1. Gas–Solid Interface Entropy Balance `(2.39)` (`Revision_new.tex`, Section 2.3.1)

- **Source statement**: On $\Sigma_3$, `(2.39)` writes the curvature-advection term as $\kappa_\Sigma \varrho^s_1 s^s_3 v^s_{3,n}$.
- **Discrepancy and repair**: On $\Sigma_3$ (interface $i = 3$), the surface entropy density is $\varrho^s_3 s^s_3$, so the normal-motion curvature term arising from surface Reynolds transport is $\kappa_\Sigma \varrho^s_3 s^s_3 v^s_{3,n}$ (matching `(2.19)`/`(2.38)` with index $3$ in place of $1$). Whenever $\kappa_\Sigma \neq 0$, $\varrho^s_3 = 0$, $\varrho^s_1 \neq 0$, $s^s_3 \neq 0$, and $v^s_{3,n} \neq 0$, the printed term fails to equal the surface entropy transport derivative.
- **Formalization**: [`EntropyProduction.lean`](Papers/arxiv_2112_12406/EntropyProduction.lean) defines both `gasSolidInterfaceEntropyResidualSource` and the repaired `gasSolidInterfaceEntropyResidual`, proves `gasSolidInterfaceEntropyResidualSource_sub_corrected` and `gasSolidInterfaceEntropyResidualSource_ne_corrected`, and provides the curved spherical-patch counterexample `exists_curved_ne_gasSolidInterfaceEntropyResidualSource`.

### 2. Gas-Phase Bulk Entropy Production `(2.49)` (`Revision_new.tex`, Section 2.3.1)

- **Source statement**: With bulk gas density neglected ($\varrho^G = 0$, Section 2.1.1 and `(2.22)`, `(2.27)`, `(2.37)`, `(2.41)`), `(2.49)` includes the volume-expansion term $(p^G / T)\,\mathrm{div}\,\mathbf{v}^G$ inside $\sigma^G$.
- **Discrepancy and repair**: Because $\varrho^G = 0$ removes $\varrho^G D_t u^G$ and $(1/T)(p^G/\varrho^G)\,\mathrm{div}\,\mathbf{v}^G$ simultaneously from the gas internal energy and Gibbs differentials, combining the zero-density gas momentum balance $\mathrm{div}\,\mathbb{S}^G = 0$, internal energy balance $\mathrm{div}\,\mathbf{J}^G_q = \mathbb{S}^G : \mathbb{D}\mathbf{v}^G$, and entropy balance $\mathrm{div}\,\mathbf{J}^G_s = \sigma^G$ yields $\sigma^G = \mathbf{J}^G_q \cdot \nabla_{\mathbf{x}}(1/T) + (1/T)\widetilde{\mathbb{S}^G} : \mathbb{D}\mathbf{v}^G - (P^G/T)\,\mathrm{div}\,\mathbf{v}^G$, without $(p^G/T)\,\mathrm{div}\,\mathbf{v}^G$ (recovering `(2.49)` only when $p^G = 0$ or $\mathrm{div}\,\mathbf{v}^G = 0$).
- **Formalization**: [`EntropyProduction.lean`](Papers/arxiv_2112_12406/EntropyProduction.lean) proves `bulk_gas_entropy_production_derived_eq`, `gasEntropyProductionSource_sub_derived`, `gasEntropyProductionSource_ne_derived`, and the explicit balance witness `exists_ne_gasEntropyProductionSource_derived`.

### 3. Liquid-Adjacent Interfacial Entropy Production `(2.50)` (`Revision_new.tex`, Section 2.3.1)

- **Source statement**: On $\Sigma_1$ and $\Sigma_2$, `(2.50)` writes $(1/T)\widetilde{\mathbb{S}^s_i} : \mathbb{D}\mathbf{v}^s_{i,\tau}$ and omits the relative kinetic-jump term and bulk normal viscous traction term $(1/T)(\mathbf{n}_i \cdot \mathbb{S}^\xi \cdot \mathbf{n}_i)(v^\xi_n - v^s_{i,n})$.
- **Discrepancy and repair**: Because $\mathbb{D}\mathbf{v}^s_i = \mathbb{D}\mathbf{v}^s_{i,\tau} + v^s_{i,n}\mathbb{D}\mathbf{n}_i$, substituting mass, capillary momentum, total-minus-kinetic internal energy, and Gibbs balances introduces the Weingarten normal-speed coupling $v^s_{i,n} T^{-1}\langle\widetilde{\mathbb{S}^s_i}, \mathbb{D}\mathbf{n}_i\rangle$, together with $-(2T)^{-1}\varrho^L(v^L_n - v^s_{i,n})|\mathbf{v}^L - \mathbf{v}^s_i|^2$ and $-T^{-1}(\mathbf{n}_i \cdot \mathbb{S}^\xi \cdot \mathbf{n}_i)(v^\xi_n - v^s_{i,n})$.
- **Formalization**: [`InterfacialEntropy.lean`](Papers/arxiv_2112_12406/InterfacialEntropy.lean) proves the exact identity `liquidInterfaceEntropyProduction_exact`, the discrepancy formula `liquidInterfaceEntropyProductionExact_sub_source`, and the curved circular-cylinder Weingarten counterexamples `exists_curved_surfaceSymmGrad_ne_tangential` and `exists_curved_liquidInterfaceEntropyProductionExact_ne_source`.

### 4. Gas–Solid Interfacial Entropy Production `(2.51)` (`Revision_new.tex`, Section 2.3.1)

- **Source statement**: On $\Sigma_3$, `(2.51)` writes $(1/T)\widetilde{\mathbb{S}^s_3} : \mathbb{D}\mathbf{v}^s_{3,\tau}$ and omits the bulk normal stress power terms on $\Sigma_3$.
- **Discrepancy and repair**: Analogously to `(2.50)`, decomposing $\mathbf{v}^s_3$ on a curved surface adds the Weingarten coupling $v^s_{3,n} T^{-1}\langle\widetilde{\mathbb{S}^s_3}, \mathbb{D}\mathbf{n}_3\rangle$ and the bulk normal traction power terms $T^{-1}(v^G_n - v^s_{3,n})(\mathbf{n}_3 \cdot \mathbb{S}^G \cdot \mathbf{n}_3) - T^{-1}(v^S_n - v^s_{3,n})(\mathbf{n}_3 \cdot \mathbb{S}^S \cdot \mathbf{n}_3)$.
- **Formalization**: [`InterfacialEntropy.lean`](Papers/arxiv_2112_12406/InterfacialEntropy.lean) proves `gasSolidInterfaceEntropyProduction_exact`, `gasSolidInterfaceEntropyProductionExact_sub_source`, and the curved circular-cylinder counterexample `exists_curved_gasSolidInterfaceEntropyProduction_exact`.

### 5. Gas Viscous Stress Trace Compatibility `(2.53)` (`Revision_new.tex`, Section 2.3.2)

- **Source statement**: Alongside $p^G - P^G = (c^G/T)\,\mathrm{div}\,\mathbf{v}^G$, `(2.53)` writes $\mathbb{S}^G = -p^G\mathbb{I} + (c^G/T)\,\mathrm{div}\,\mathbf{v}^G\,\mathbb{I} + (b^G/T)\mathbb{D}\mathbf{v}^G$ using the untraced strain rate $\mathbb{D}\mathbf{v}^G$.
- **Discrepancy and repair**: Computing $P^G = -\frac{1}{3}\mathrm{tr}(\mathbb{S}^G)$ from the printed formula gives $p^G - P^G = ((c^G + b^G/3)/T)\,\mathrm{div}\,\mathbf{v}^G$, inconsistent with $p^G - P^G = (c^G/T)\,\mathrm{div}\,\mathbf{v}^G$ whenever $b^G > 0$ and $\mathrm{div}\,\mathbf{v}^G \neq 0$. Replacing $\mathbb{D}\mathbf{v}^G$ by its traceless deviatoric part $\mathbb{D}\mathbf{v}^G - \frac{1}{3}(\mathrm{div}\,\mathbf{v}^G)\mathbb{I}$ restores exact trace consistency.
- **Formalization**: [`OnsagerConstitutive.lean`](Papers/arxiv_2112_12406/OnsagerConstitutive.lean) compares `gasViscousStressSource` against `gasViscousStressDeviatoric` and proves the explicit counterexample `exists_gasViscousStressSource_trace_discrepancy`.

### 6. Interfacial Viscous Stress Trace Compatibility `(2.56)` (`Revision_new.tex`, Section 2.3.2)

- **Source statement**: Equation `(2.56)` writes $\mathbb{S}^s_i + P^s_i(\mathbb{I} - \mathbf{n}_i \otimes \mathbf{n}_i) = (b^s_i / T)\mathbb{D}\mathbf{v}^s_i$ (or $\mathbb{D}_\Gamma \mathbf{v}^s_i$) without subtracting the tangential trace $\frac{1}{2}(\mathrm{div}_\Sigma \mathbf{v}^s_i) P_i$.
- **Discrepancy and repair**: Taking $P^s_i = -\frac{1}{2}\mathrm{tr}(\mathbb{S}^s_i)$ with the printed right-hand side shifts $P^s_i$ by $-(b^s_i/(2T))\,\mathrm{div}_\Sigma \mathbf{v}^s_i$ whenever $b^s_i > 0$ and $\mathrm{div}_\Sigma \mathbf{v}^s_i \neq 0$. Replacing the right-hand side by $(b^s_i/T)(\mathbb{D}_\Gamma \mathbf{v}^s_i - \frac{1}{2}(\mathrm{div}_\Sigma \mathbf{v}^s_i) P_i)$ makes the constitutive stress purely traceless and recovers $P^s_i$ identically.
- **Formalization**: [`OnsagerConstitutive.lean`](Papers/arxiv_2112_12406/OnsagerConstitutive.lean) proves the unit circular-cylinder counterexample `exists_curved_surfaceViscousStressSource_discrepancy` using `surfaceViscousStressSource` and `surfaceViscousStressDeviatoric`.

### 7. Sign of the Mean-Curvature Term in Ideal Surface Stress Divergence `(2.65)` (`Revision_new.tex`, Section 2.3.3)

- **Source statement**: For the ideal surface stress $\mathbb{S}^s_i = -p^s_i (\mathbb{I} - \mathbf{n}_i \otimes \mathbf{n}_i)$, `(2.65)` writes $\mathrm{div}_\Sigma \mathbb{S}^s_i = -\nabla_\tau p^s_i - p^s_i \kappa_\Sigma \mathbf{n}_i$.
- **Discrepancy and repair**: Since $\mathrm{div}_\Sigma (\mathbb{I} - \mathbf{n}_i \otimes \mathbf{n}_i) = -\kappa_\Sigma \mathbf{n}_i$ under the convention $\kappa_\Sigma = \mathrm{div}_\Sigma \mathbf{n}_i$ (so $\kappa_\Sigma = 2$ on the unit sphere with outward normal), the product rule gives $\mathrm{div}_\Sigma(-p^s_i P_i) = -\nabla_\tau p^s_i + p^s_i \kappa_\Sigma \mathbf{n}_i$, opposite in sign on the normal term. The normal capillary balance `(2.71)` and `(2.93d)` use this $+p^s_i \kappa_\Sigma \mathbf{n}_i$ sign.
- **Formalization**: [`ContactLineConstitutive.lean`](Papers/arxiv_2112_12406/ContactLineConstitutive.lean) proves `tensorSurfaceDiv_idealSurfaceStress`, the exact difference `tensorSurfaceDiv_idealSurfaceStress_sub_source`, and the upper-sphere counterexample `exists_curved_idealSurfaceStressDiv_ne_source`.

### 8. Index Range of the Free-Surface Tangential Stress Balance `(2.72)` (`Revision_new.tex`, Section 2.3.3)

- **Source statement**: Equation `(2.72)` states $(b^L/T)[(\mathbb{D}\mathbf{v}^L)\cdot \mathbf{n}_i]_\tau - \nabla_\tau p^s_i = 0$ for both $i = 1, 2$.
- **Discrepancy and repair**: On the liquid–gas interface $\Sigma_1$ ($i = 1$), the inviscid gas stress $\mathbb{S}^G = -p^G \mathbb{I}$ has zero tangential traction, yielding `(2.72)` for $i = 1$. On the liquid–solid interface $\Sigma_2$ ($i = 2$), the solid shear traction $[\mathbb{S}^S \mathbf{n}_2]_\tau$ does not vanish and is eliminated via the tangential slip law `(2.59)` to yield `(2.75)` (and `(2.94c)`), so `(2.72)` fails on $\Sigma_2$ whenever $\beta_2 > 0$ and $(\mathbf{v}^L - \mathbf{v}^S)_\tau \neq 0$.
- **Formalization**: [`ContactLineConstitutive.lean`](Papers/arxiv_2112_12406/ContactLineConstitutive.lean) proves `liquidGas_marangoni_eq` ($i = 1$), `generalized_navier_slip_liquidSolid` ($i = 2$, `(2.75)`), and the shear-flow counterexample `exists_liquidSolid_marangoni_counterexample` on $\Sigma_2$.

### 9. Sign of the Barotropic Surface-Pressure Equation of State `(2.74)` (`Revision_new.tex`, Section 2.3.3)

- **Source statement**: Equation `(2.74)` writes $p^s_i = \gamma_i (\varrho^s_{i,0} - \varrho^s_i)$ for $i = 1, 2$.
- **Discrepancy and repair**: Both Section 2.4 (`(2.93g)`, `(2.94f)`) and the positive equilibrium surface tension $\sigma_{ie} = -p^s_i(\varrho^s_{ie}) > 0$ (Section 3.1, with $\varrho^s_{ie} < \varrho^s_{i,0}$ and $\gamma_i > 0$) require $p^s_i = \gamma_i (\varrho^s_i - \varrho^s_{i,0})$.
- **Formalization**: [`ContactLineConstitutive.lean`](Papers/arxiv_2112_12406/ContactLineConstitutive.lean) contrasts `barotropicSurfacePressure` against `barotropicSurfacePressureSource` and proves `barotropicSurfacePressure_eq_neg_source` and `exists_barotropicSurfacePressureSource_sign_erratum`.

### 10. Reciprocal Definition of the Thin-Film Reynolds Number (`Revision_new.tex`, Section 3.1.1)

- **Source statement**: Prior to the rescaled horizontal Navier–Stokes equation, Section 3.1.1 defines $\mathrm{Re} = \mu^2 / (\varrho^L \varepsilon^3 \sigma_{1e} L)$, then writes $\mathrm{Re}\,(\partial_{\bar t}\bar u + \bar u\,\partial_{\bar x}\bar u + \bar v\,\partial_{\bar y}\bar u) = (\partial_{\bar x}^2\bar u + \varepsilon^{-2}\partial_{\bar y}^2\bar u) - \varepsilon^{-2}\partial_{\bar x}\bar p$ and passes to $\varepsilon^2\mathrm{Re} \ll 1$.
- **Discrepancy and repair**: Under the nondimensionalization in Section 3.1.1 ($\bar x = x/L$, $\bar y = y/(\varepsilon L)$, $\bar u = (\mu / (\varepsilon^3 \sigma_{1e})) u$, $\bar t = (\varepsilon^3 \sigma_{1e} / (L\mu)) t$, $\bar p = (\varepsilon L / \sigma_{1e}) p$), transforming `(2.92)` multiplies the inertial terms by $\mathrm{Re}_{\mathrm{derived}} = \varrho^L \varepsilon^3 \sigma_{1e} L / \mu^2$, the exact reciprocal of the printed formula. Using $\mathrm{Re}_{\mathrm{derived}}$ makes the rescaled Navier–Stokes equation and the asymptotic condition $\varepsilon^2 \mathrm{Re} \to 0$ consistent.
- **Formalization**: [`ThinFilmScaling.lean`](Papers/arxiv_2112_12406/ThinFilmScaling.lean) proves `thinFilmReynoldsSource_mul_derived`, `thinFilmReynoldsSource_ne_derived`, `exists_counterexample_thinFilmReynolds`, and `physNavierStokesXResidual_rescaled_eq` using `thinFilmReynoldsDerived`.

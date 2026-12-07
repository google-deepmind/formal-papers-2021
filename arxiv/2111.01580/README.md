# Potential Vector Fields in $\mathbb{R}^4$ and New Generalizations of the Cauchy–Riemann System (`arXiv:2111.01580v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dmitry Bryukhov, *Potential Vector Fields in $\mathbb{R}^4$ and New Generalizations of the Cauchy–Riemann System* (`arXiv:2111.01580v2`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `Bryukhov_arXiv_10_Dec_2021.tex` of Dmitry Bryukhov, *Potential Vector Fields in $\mathbb{R}^4$ and New Generalizations of the Cauchy–Riemann System*, `arXiv:2111.01580v2`. Each item records a statement or formula discrepancy together with its amended theorem and compiling Lean counterexample in `namespace Papers.arxiv_2111_01580`.

### 1. Second Principal Invariant $II_{\mathbf{J}(\vec V)}$ of a Symmetric $4 \times 4$ Matrix

- **Source location**: `arXiv:2111.01580v2`, Section 1.2 (*Preliminaries*), unnumbered display following Eq. (1.15) (`Bryukhov_arXiv_10_Dec_2021.tex`, lines 457–460).
- **Note**: For a symmetric $4 \times 4$ Hessian/Jacobian matrix $\mathbf{J}(\vec V)$, the displayed formula writes
  $$II_{\mathbf{J}(\vec V)} = J_{00} J_{11} + J_{00} J_{22} + J_{00} J_{33} + J_{11} J_{22} + J_{11} J_{33} + J_{22} J_{33},$$
  omitting the six squared off-diagonal terms $-(J_{01}^2 + J_{02}^2 + J_{03}^2 + J_{12}^2 + J_{13}^2 + J_{23}^2)$ required for the sum of the $2 \times 2$ principal minors in Eq. (1.15) (note that Section 3's proof of Theorem 3.1 uses the complete minor sum including the off-diagonal squares).
- **Counterexample & amended statement** ([`Foundations.lean`](Papers/arxiv_2111_01580/Foundations.lean)):
  - Counterexample: `Papers.arxiv_2111_01580.secondInvariant_formula_counterexample` shows that for the $C^\infty$ harmonic potential $h(x) = x_0 x_1$ on $\mathbb{R}^4$ ($\Delta h = 0$), the symmetric Hessian $\mathbf{J}(\mathrm{grad}\,h)$ has characteristic polynomial $\lambda^4 - \lambda^2$ (`principalInvariant2 J = -1`), whereas the diagonal-only sum $\sum_{i < j} J_{ii} J_{jj}$ evaluates to $0$.
  - Amended statement: `Papers.arxiv_2111_01580.principalInvariant2` and `Papers.arxiv_2111_01580.charpoly_eq_principalInvariants` include the six squared off-diagonal terms and establish $\det(\lambda I - A) = \lambda^4 - I_A \lambda^3 + II_A \lambda^2 - III_A \lambda + IV_A$ for every symmetric $4 \times 4$ real matrix $A$.

### 2. Converse Direction of the First and Second Criteria in Section 2

- **Source location**: `arXiv:2111.01580v2`, Section 2, Proposition 2.3 (*The first criterion*), Remark 2.4, and Proposition 2.5 (*The second criterion*) in `Bryukhov_arXiv_10_Dec_2021.tex`.
- **Note**: Proposition 2.3 states that an $\alpha$-hyperbolic harmonic potential $h$ ($\alpha > 0$) on a simply connected open domain $\Lambda \subset \{x \in \mathbb{R}^4 \mid x_3 > 0\}$ is also an $\alpha$-axial-hyperbolic harmonic potential on $\Lambda$ *if and only if* $x_2 \partial_1 h = x_1 \partial_2 h$, $x_3 \partial_1 h = x_1 \partial_3 h$, and $x_3 \partial_2 h = x_2 \partial_3 h$, and that $x_m = 0$ implies $\partial_m h = 0$ within the joint class; Proposition 2.5 states that $h$ belongs to the joint class *if and only if* $\partial_\theta h = 0$ and $\partial_\psi h = 0$ in cylindrical coordinates. Subtracting $x_3$ times Eq. (2.8) from $(x_1^2 + x_2^2 + x_3^2)$ times Eq. (2.4) shows that for $\alpha \neq 0$ and $x_3 > 0$, simultaneous satisfaction of the two second-order PDEs is equivalent to the single scalar relation
  $$x_1 (x_1 \partial_3 h - x_3 \partial_1 h) + x_2 (x_2 \partial_3 h - x_3 \partial_2 h) = 0,$$
  or in cylindrical coordinates $\cot\theta\,\partial_\theta h + (\cot\psi / \sin^2\theta)\,\partial_\psi h = 0$. Consequently, the three pairwise axial-symmetry equations (and $\partial_\theta h = \partial_\psi h = 0$) are sufficient, and characterize meridional potentials when axial symmetry is imposed directly as in Eq. (1.6) (`isHodgeSystemAt_and_axialCR_two_of_axialSymm`), but non-meridional angular potentials satisfy both second-order equations simultaneously.
- **Counterexamples & amended statements** ([`HyperbolicCriteria.lean`](Papers/arxiv_2111_01580/HyperbolicCriteria.lean)):
  - Counterexamples: `Papers.arxiv_2111_01580.first_and_second_criterion_converse_counterexample` proves that on the convex (hence simply connected) open domain $\Lambda = \{x \in \mathbb{R}^4 \mid x_1, x_2, x_3 > 0\}$, $h(x) = \arctan(x_2 / x_1)$ satisfies both `IsAlphaHyperbolicHarmonicPotentialOn α h Λ` and `IsAlphaAxialHyperbolicHarmonicPotentialOn α h Λ` for every $\alpha > 0$, while $x_2 \partial_1 h(x) \neq x_1 \partial_2 h(x)$ for all $x \in \Lambda$ and $\partial_\theta h \neq 0$, $\partial_\psi h \neq 0$ at $\mathrm{cylToCart}(0, 1, \pi/4, \pi/4) \in \Lambda$. Similarly, `Papers.arxiv_2111_01580.coord_zero_vanishing_converse_counterexample` proves that $h(x) = \arctan(x_1 / x_2)$ on the convex open domain $\Lambda' = \{x \in \mathbb{R}^4 \mid x_2, x_3 > 0\}$ belongs to both potential classes for all $\alpha > 0$, yet at $q_0 = (0, 0, 1, 1) \in \Lambda'$ satisfies $q_0(1) = 0$ and $\partial_1 h(q_0) = 1 \neq 0$.
  - Amended statements: `Papers.arxiv_2111_01580.weinstein_and_axialWeinstein_iff` and `Papers.arxiv_2111_01580.weinstein_and_axialWeinstein_cyl_iff` establish the exact necessary and sufficient conditions, while `Papers.arxiv_2111_01580.isAxialWeinsteinHarmonicAt_of_weinstein_of_axialSymm`, `Papers.arxiv_2111_01580.isAlphaAxialHyperbolicHarmonicPotentialOn_of_axialSymm`, `Papers.arxiv_2111_01580.partialDeriv_eq_zero_of_coord_eq_zero_of_axialSymm`, and `Papers.arxiv_2111_01580.isAxialWeinsteinHarmonicAt_of_weinstein_of_cyl_angular_zero` prove the sufficiency directions.

### 3. Chain-Rule Factors of $\breve{\beta}$ in the Section 3 Bessel $J_{-3/2}$ Example

- **Source location**: `arXiv:2111.01580v2`, Section 3, unnumbered `Example` (`Bryukhov_arXiv_10_Dec_2021.tex`, lines 1261–1322).
- **Note**: For the $\alpha = -2$ separated GASPE potential $g(x_0, \rho) = e^{\breve{\beta} x_0} \rho^{-3/2} J_{-3/2}(\breve{\beta} \rho)$ ($\rho > 0$), differentiating $J_{-3/2}(\breve{\beta} \rho)$ with respect to $\rho$ introduces a chain-rule factor of $\breve{\beta}$ on $J'_{-3/2}(\breve{\beta} \rho)$ and $\breve{\beta}^2$ on $J''_{-3/2}(\breve{\beta} \rho)$. The displayed expressions omit these $\breve{\beta}$ factors inside the radial derivatives (matching literally when $\breve{\beta} = 1$).
- **Counterexample & amended statements** ([`MeridionalJacobian.lean`](Papers/arxiv_2111_01580/MeridionalJacobian.lean)):
  - Counterexample: `Papers.arxiv_2111_01580.partialRho_besselModifHarmPotential_unscaled_counterexample` proves at $\breve{\beta} = 2$, $x_0 = 0$, $\rho = \pi / 2$ that $g$ satisfies `IsGASPEAt (-2)` while $\partial_\rho g(0, \pi / 2)$ differs from the unscaled expression $(\pi / 2)^{-3/2}(J'_{-3/2}(\pi) - \frac{3}{\pi} J_{-3/2}(\pi))$.
  - Amended statements: `Papers.arxiv_2111_01580.partialRho_besselModifHarmPotential`, `Papers.arxiv_2111_01580.partialX0_besselModifHarmVRho`, `Papers.arxiv_2111_01580.partialRho_besselModifHarmVRho`, `Papers.arxiv_2111_01580.isRoot_charpoly_besselModifHarm_iff`, and `Papers.arxiv_2111_01580.isDegeneratePoint_besselModifHarm_iff` establish the exact general-$\breve{\beta} > 0$ formulas, with `Papers.arxiv_2111_01580.besselModifHarm_unit_beta_formulas` recording the $\breve{\beta} = 1$ specialization.

### 4. Chain-Rule Factors of $\breve{\beta}$ in the Section 6 Bessel $J_{-1/2}$ Example

- **Source location**: `arXiv:2111.01580v2`, Section 6, unnumbered `Example` (`Bryukhov_arXiv_10_Dec_2021.tex`, lines 1921–1982).
- **Note**: Parallel to Section 3's example, for the $\alpha = 0$ separated harmonic potential $g(x_0, \rho) = e^{\breve{\beta} x_0} \rho^{-1/2} J_{-1/2}(\breve{\beta} \rho)$ ($\rho > 0$), differentiating $J_{-1/2}(\breve{\beta} \rho)$ with respect to $\rho$ introduces chain-rule factors of $\breve{\beta}$ before $J'_{-1/2}(\breve{\beta} \rho)$ and $\breve{\beta}^2$ before $J''_{-1/2}(\breve{\beta} \rho)$, which are omitted when $\breve{\beta} \neq 1$.
- **Counterexample & amended statements** ([`HarmonicMeridional.lean`](Papers/arxiv_2111_01580/HarmonicMeridional.lean)):
  - Counterexample: `Papers.arxiv_2111_01580.besselNegHalf_unscaled_partialRho_counterexample` proves at $\breve{\beta} = 2$, $x_0 = 0$, $\rho = \pi / 2$ that $\partial_\rho g(0, \pi / 2)$ differs from the unscaled expression $(\pi / 2)^{-1/2}(J'_{-1/2}(\pi) - \frac{1}{\pi} J_{-1/2}(\pi))$.
  - Amended statements: `Papers.arxiv_2111_01580.partialRho_besselNegHalfPotential`, `Papers.arxiv_2111_01580.partialX0_besselNegHalfVRho`, `Papers.arxiv_2111_01580.partialRho_besselNegHalfVRho`, `Papers.arxiv_2111_01580.eigenvalues_besselNegHalfField_iff`, and `Papers.arxiv_2111_01580.isDegeneratePoint_besselNegHalfField_iff` establish the exact general-$\breve{\beta} > 0$ formulas, with `Papers.arxiv_2111_01580.besselNegHalf_unit_specialization` recording the $\breve{\beta} = 1$ specialization.

### Minor Typographical Notes (No Statement Repair Needed)

The following self-correcting typographical slips in prose/notation do not affect any formal theorem statement:
- `Bryukhov_arXiv_10_Dec_2021.tex`, Section 1.2, Eq. (1.14): the fourth column of the right-hand matrix writes $\partial u_l / \partial x_2$ instead of $\partial u_l / \partial x_3$.
- `Bryukhov_arXiv_10_Dec_2021.tex`, Section 1.2: writes $u_0 + i u_1 + j u_2 + j u_3$ instead of $u_0 + i u_1 + j u_2 + k u_3$.
- `Bryukhov_arXiv_10_Dec_2021.tex`, Section 2: writes $x_2^\alpha$ instead of $x_3^\alpha$ in the conformal metric display on $\{x_3 > 0\}$.
- `Bryukhov_arXiv_10_Dec_2021.tex`, Section 2: writes $\partial h / \partial x_1$ three times instead of $\partial h / \partial x_1, \partial h / \partial x_2, \partial h / \partial x_3$ in $F(x) = \overline{\mathrm{grad}\,h(x)}$.

## Source & Attribution

- **Title**: *Potential Vector Fields in $\mathbb{R}^4$ and New Generalizations of the Cauchy-Riemann System*
- **Author**: Dmitry Bryukhov (`https://orcid.org/0000-0002-8977-3282`)
- **Copyright**: Copyright © 2021 Dmitry Bryukhov, retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2111.01580 (formalized version: `arXiv:2111.01580v2`, `Bryukhov_arXiv_10_Dec_2021.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2111_01580.lean` and `Papers/arxiv_2111_01580/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2111.01580v2`, translating its definitions, PDE systems, Jacobian spectral formulas, integral transforms, and examples into machine-checked Lean 4 statements and proofs (with minor statement discrepancies documented in `## Formalization Notes`). No endorsement by or affiliation with the original author is implied.

## Scope

- **Mathematical scope**: Covers all six sections (Sections 1–6) of `arXiv:2111.01580v2`, including:
  1. Static potential vector fields $\mathrm{div}(\phi \vec V) = 0$, curl-free fields, variable-coefficient generalized Cauchy–Riemann systems, conformal Laplace–Beltrami and continuity equations, characteristic orthogonality, critical and degenerate sets, and $4 \times 4$ symmetric Jacobian/Hessian principal invariants.
  2. The $\alpha$-hyperbolic (`\phi = x_3^{-\alpha}`) and $\alpha$-axial-hyperbolic (`\phi = \rho^{-\alpha}`) families $(H_4^\alpha)$ and $(A_4^\alpha)$, Weinstein equations in Cartesian and cylindrical coordinates, criteria comparing the two classes, the generalized axially symmetric potential equation (GASPE), generalized Stokes–Beltrami stream functions, and separation of variables via hyperbolic functions and real-order Bessel functions $J_{(\alpha-1)/2}, Y_{(\alpha-1)/2}$.
  3. Meridian half-plane Vekua and vector-field systems, the explicit $4 \times 4$ meridional Jacobian matrix, its four principal invariants, factored characteristic polynomial, exact eigenvalue formulas, degenerate-point and zero-divergence corollaries, four-dimensional $\alpha$-meridional mappings of the first and second kind, and the $\alpha = -2$ modified harmonic Bessel $J_{-3/2}$ model.
  4. Radial differential operators $\partial_{\mathrm{rad}}$ and $\overline{\partial}_{\mathrm{rad}}$, radially holomorphic and anti-holomorphic functions and primitives, elementary quaternionic functions ($x^n, e^x, \cos x, \sin x, \ln x$), the radially holomorphic potential in $\mathbb{R}^4$, the $\alpha = 2$ Jacobian eigenvalues $\lambda_{0,1} = V_\rho / \rho$, $\lambda_{2,3} = \pm |F'|$, and real-coefficient quaternionic Möbius transformations $F(x) = (ax + b)(cx + d)^{-1}$ ($ad - bc = 1$).
  5. Original functions, one-sided Laplace–Fueter and Fourier–Fueter cosine/sine integral transforms, integer-order quaternionic Bessel functions $J_n(x)$, Neumann's power series $(x/2)^m$, Chebyshev-weighted Fourier–Fueter integral representations for $J_{2n}(x)$ and $J_{2n+1}(x)$, and the resulting $\alpha = 2$ potential meridional vector fields (including the order-zero $J_0(x)$ model).
  6. Four-dimensional harmonic ($\alpha = 0$) meridional mappings of the first and second kind, the depressed quartic characteristic polynomial, eigenvalues, degenerate-point equations, and the Bessel $J_{-1/2}$ harmonic potential model.
- **Statement discrepancies**: Four minor formula/converse discrepancies in `arXiv:2111.01580v2` are documented with both sharp amended statements and compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

Umbrella module: [`Papers/arxiv_2111_01580.lean`](Papers/arxiv_2111_01580/) (`Papers.arxiv_2111_01580`, namespace `Papers.arxiv_2111_01580`), reusing `PaperLib.Analysis.Quaternion.AxialSphere`, `PaperLib.Analysis.SpecialFunctions.Bessel`, and `PaperLib.Analysis.CylinderFunction.Hankel`.

| Module | Source section (`Bryukhov_arXiv_10_Dec_2021.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Foundations.lean`](Papers/arxiv_2111_01580/Foundations.lean) | Section 1 & shared Section 2 PDE predicates | `IsStaticPotentialFieldAt`, `IsGenCRSystemAt`, `isStaticPotentialFieldAt_iff_isGenCRSystemAt`, `IsContinuityEqAt`, `laplaceBeltrami`, `IsRieszSystemAt`, `IsHodgeSystemAt`, `IsAxialSymmAt`, `criticalSet`, `jacobianMatrix`, `principalInvariant1`–`principalInvariant4`, `charpoly_eq_principalInvariants`, `degenerateSet`, `IsAlphaHyperbolicFieldAt`, `IsAlphaAxialFieldAt` |
| [`HyperbolicCriteria.lean`](Papers/arxiv_2111_01580/HyperbolicCriteria.lean) | Section 1.1 & Section 2 criteria and cylindrical PDEs | `isGenCRSystemAt_comp_three_iff`, `isGenCRSystemAt_comp_cylRho_iff`, `isAlphaHyperbolicFieldAt_iff_cr`, `isAlphaAxialFieldAt_iff_cr`, `isHodgeSystemAt_and_axialCR_two_of_axialSymm`, `weinstein_and_axialWeinstein_iff`, `isAxialWeinsteinHarmonicAt_of_weinstein_of_axialSymm`, `axialWeinstein_cylToCart`, `weinstein_cylToCart`, `weinstein_and_axialWeinstein_cyl_iff`, `isAxialWeinsteinHarmonicAt_of_weinstein_of_cyl_angular_zero` |
| [`GasptSeparation.lean`](Papers/arxiv_2111_01580/GasptSeparation.lean) | Section 2 GASPT & separation of variables | `IsGASPEAt`, `IsConjugateGASPEAt`, `IsGenStokesBeltramiAt`, `gradient_meridionalPotential`, `isAxialWeinstein_meridionalPotential_iff_isGASPEAt`, `isWeinstein_meridionalPotential_iff_isGASPEAt`, `isGASPEAt_of_isGenStokesBeltrami`, `isGASPEAt_sep_iff_ode`, `sep_ode_cosh_sinh`, `sep_ode_besselJ_besselY`, `isGASPEAt_separated_bessel` |
| [`MeridionalJacobian.lean`](Papers/arxiv_2111_01580/MeridionalJacobian.lean) | Section 3 meridional Jacobian, mappings & $\alpha = -2$ Bessel $J_{-3/2}$ model | `IsAlphaVekuaMeridAt`, `IsAlphaMeridFieldSysAt`, `meridionalVectorField`, `alphaMeridJacobian`, `jacobianMatrix_meridionalVectorField_eq`, `charpoly_alphaMeridJacobian`, `isRoot_charpoly_meridionalVectorField_iff`, `isDegeneratePoint_meridionalVectorField_iff`, `isDegeneratePoint_of_divergence_meridionalVectorField_eq_zero`, `IsAlphaMeridMappingFirstKindOn`, `IsAlphaMeridMappingSecondKindOn`, `isRoot_charpoly_modifHarmMeridJacobian_iff`, `besselModifHarmPotential` |
| [`RadiallyHolomorphic.lean`](Papers/arxiv_2111_01580/RadiallyHolomorphic.lean) | Section 4 radial holomorphicity, potential & $\alpha = 2$ eigenvalues | `radialDeriv`, `radialCauchyRiemann`, `IsRadiallyHolomorphicOn`, `IsRadiallyAntiHolomorphicOn`, `IsRadiallyHolomorphicPrimitiveOn`, `fueterLift`, `IsStokesBeltramiAt`, `IsRadiallyHolomorphicPotentialOn`, `isRadiallyHolomorphicPotentialOn_properties`, `fueterMeridJacobian`, `charpoly_fueterMeridField`, `eigenvalues_fueterMeridField_iff` |
| [`QuaternionicMoebius.lean`](Papers/arxiv_2111_01580/QuaternionicMoebius.lean) | Section 4 quaternionic Möbius transformations & Example | `quatMoebius`, `radialDeriv_quatMoebius`, `isRadiallyHolomorphicOn_quatMoebius`, `isRadiallyAntiHolomorphicOn_star_quatMoebius_unitC`, `moebiusPotential`, `isRadiallyHolomorphicPotentialOn_moebius_upperHalf`, `moebiusField`, `moebiusJacobianMatrix`, `charpoly_moebiusField`, `eigenvalues_moebiusField_iff`, `degenerateSet_moebiusField_eq_empty` |
| [`QuaternionicSpecial.lean`](Papers/arxiv_2111_01580/QuaternionicSpecial.lean) | Sections 1.2, 4 & 5 elementary functions, Fueter transforms & $J_n(x)$ | `quatRho`, `quatUnitIm`, `quatAngle`, `quatCos`, `quatSin`, `quatLog`, `IsOriginalFunction`, `laplaceFueter`, `star_laplaceFueter`, `fourierFueterCos`, `fourierFueterCos_decomp`, `fourierFueterSin`, `fourierFueterSin_decomp`, `quatBesselJ`, `quatBesselJ_sliceEmbed`, `hasSum_half_pow_eq_quatBesselJ`, `fourierFueterCos_chebyshevWeight_eq_quatBesselJ`, `fourierFueterSin_chebyshevWeight_eq_quatBesselJ`, `quatBesselJ_zero_eq_integral` |
| [`QuaternionicTransformFields.lean`](Papers/arxiv_2111_01580/QuaternionicTransformFields.lean) | Section 5 radial holomorphicity & potential meridional vector fields | `IsOriginalFunction.measurable`, `isRadiallyHolomorphicOn_laplaceFueter`, `isRadiallyAntiHolomorphicOn_star_laplaceFueter`, `isRadiallyHolomorphicOn_fourierFueterCos`, `isAlphaAxialFieldAt_two_fourierFueterCos`, `isRadiallyHolomorphicOn_fourierFueterSin`, `isAlphaAxialFieldAt_two_fourierFueterSin`, `isRadiallyHolomorphicOn_quatBesselJ`, `besselZeroMeridV0`, `besselZeroMeridVRho`, `isAlphaAxialFieldAt_two_besselZeroMerid` |
| [`HarmonicMeridional.lean`](Papers/arxiv_2111_01580/HarmonicMeridional.lean) | Section 6 harmonic meridional mappings & Bessel $J_{-1/2}$ model | `IsHarmonicVekuaMeridAt`, `IsHarmonicMeridFieldSysAt`, `harmonicMeridField`, `harmonicMeridJacobian`, `charpoly_harmonicMeridJacobian_depressed`, `harmonicMeridEigenvalue_charpoly_isRoot_iff`, `isDegeneratePoint_harmonicMeridField_iff`, `IsHarmonicMeridMappingFirstKindOn`, `IsHarmonicMeridMappingSecondKindOn`, `besselNegHalfPotential`, `besselNegHalfField`, `eigenvalues_besselNegHalfField_iff`, `isDegeneratePoint_besselNegHalfField_iff` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2111_01580
lake exe axioms --module Papers.arxiv_2111_01580
```

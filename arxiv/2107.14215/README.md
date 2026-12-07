# A New Non-Linear Instability for Scalar Fields (`arXiv:2107.14215v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A new non-linear instability for scalar fields* by Farbod Hassani,
Pan Shi, Julian Adamek, Martin Kunz, and Peter Wittwer (`arXiv:2107.14215v2`, published in
*Physical Review D* **105**, L021304 (2022), DOI: `10.1103/PhysRevD.105.L021304`).

## Scope & Verification

All mathematical definitions, differential equations, reductions, first integrals, quadrature
formulas, Beta/Gamma blow-up time evaluations, critical exponents, and higher-order radial
asymptotics in `arXiv:2107.14215v2` (`Blowup-PRL/main.tex`) are
formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero custom axioms or `sorry`s.

- **arXiv `v2` revision (`Blowup-PRL/main.tex:164, 352-354`)**:
  Relative to `v1` (`main.tex`), the `v2` source (`Blowup-PRL/main.tex`) adds expository remarks
  on ultraviolet EFT parameters (`Blowup-PRL/main.tex:164`) and a discussion comparing the
  present second-order instability to covariant $P(X)$ fluid caustics
  (`Blowup-PRL/main.tex:352-354`). All mathematical equations ``
  through `` and both `## Formalization Notes` items remain unchanged in `v2`.
- **General initial data & forward-time separatrix (`Blowup-PRL/main.tex:276, 299-302`)**:
  In `GeneralBlowup.lean`, `not_exists_global_solution_curvatureODE_of_ne_zero` proves that no
  two-sided $C^2$ solution of $\kappa'' = 4 \kappa^2$ on $\mathbb{R}$ exists for any nontrivial
  initial condition $(\kappa(0), \kappa'(0)) \ne (0, 0)$ (via time-reversal symmetry), while
  `not_exists_forward_global_solution_curvatureODE` and `separatrix_blowupCurvatureProfile`
  establish the sharp forward-time dichotomy on $[0, \infty)$: every nontrivial initial state
  blows up in finite forward time except the zero-energy escape separatrix
  $\kappa(0) > 0, \kappa'(0) = -\sqrt{\frac{8}{3}\kappa(0)^3}$ realized by
  $\kappa(\tau) = \frac{3}{2(\tau + T_0)^2}$ ($T_0 > 0$).
- **Empirical simulation snapshots (``, ``)**:
  Figures 1 and 2 in `Blowup-PRL/main.tex:217-228, 327-337` are numerical snapshots from
  $3+1$-dimensional $k$-evolution cosmological $N$-body simulations and $1+1$-dimensional
  spherically symmetric PDE integrations illustrating the finite-time blow-up analyzed
  mathematically in the section *Mathematical results* (``,
  `Blowup-PRL/main.tex:239-343`).
- **Formalization notes (`## Formalization Notes`)**:
  Two local transcription discrepancies in the higher-order radial Taylor expansion discussion
  (`Blowup-PRL/main.tex:314-321`, ``) — the missing factor of $2$ in
  $b(\tau) = 2\kappa(\tau) = \frac{3}{(\tau - \tau_b)^2}$ (printed as
  $\frac{3/2}{(\tau - \tau_b)^2}$) and the denominator exponent $2\beta + 2$ (printed as
  $2\beta - 2$) in $d(\tau) = \frac{c_4}{(\tau_b - \tau)^{2\beta + 2}}$ — remain unchanged in
  `v2` and are formalized with both explicit counterexamples to the literal printed expressions and
  full proofs of the repaired ODE solutions; see `## Formalization Notes`.

## Module Structure & Source Correspondence

| Module | Source Reference (`Blowup-PRL/main.tex`) | Main Lean Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_14215/Defs.lean` | ``, `` (`Blowup-PRL/main.tex:152-165`) | `kineticScalar`, `kEssenceActionDensity`, `eftActionDensity` |
| `Papers/arxiv_2107_14215/Defs.lean` | ``, ``, EFT $w$ & $c_s^2$ (`Blowup-PRL/main.tex:168-199, 235-237`) | `eftEquationOfState`, `eftSoundSpeedSq`, `eftSoundSpeedSq_pos`, `eftSoundSpeedSq_lt_one`, `tendsto_eftSoundSpeedSq_atTop`, `cubicGradientDivergence` (`EuclideanSpace.divergence`), `spatialLaplacian` (`InnerProductSpace.instLaplacian`), `kEssenceLinearLHS`, `kEssenceLinearLHS_zero_sound_speed`, `instabilityCoeff`, `instabilityCoeff_pos`, `kEssenceNonlinearRHS`, `SatisfiesFullKEssencePDE` |
| `Papers/arxiv_2107_14215/Defs.lean` | ``–`` (`Blowup-PRL/main.tex:245-321`) | `SatisfiesQuadraticGradientPDEOn`, `SatisfiesQuadraticGradientPDE`, `SatisfiesRadialQuadraticPDEOn`, `SatisfiesRadialQuadraticPDE`, `sphericallySymmetricField`, `quadraticRadialAnsatz`, `SatisfiesCurvatureODEOn`, `SatisfiesCurvatureODE`, `curvatureForce`, `curvaturePotential`, `curvatureEnergyConstant`, `curvatureMechanicalEnergy`, `blowupRescaledVar`, `blowupTimeBound`, `cosmologicalBlowupTime`, `blowupCurvatureProfile`, `quarticRadialExpansion`, `leadingQuadraticCoeff`, `criticalExponentBeta`, `quarticCoeffProfile` |
| `Papers/arxiv_2107_14215/ReductionAndODE.lean` | ``, ``, Footnote 2 (`Blowup-PRL/main.tex:245-262, 306`) | `secondTimeDeriv_eq_zero_at_critical_point`, `spatialGradient_eq_zero_of_initial_critical_point`, `eq_zero_at_stationary_critical_point`, `eq_zero_at_initial_critical_point`, `spatialGradient_sphericallySymmetricField_center`, `norm_spatialGradient_sq_sphericallySymmetricField`, `satisfiesQuadraticGradientPDEOn_sphericallySymmetricField_iff`, `satisfiesQuadraticGradientPDE_sphericallySymmetricField_iff`, `satisfiesRadialQuadraticPDEOn_neg_iff`, `satisfiesRadialQuadraticPDEOn_rescale_iff` |
| `Papers/arxiv_2107_14215/ReductionAndODE.lean` | ``, ``, first integral & quadrature (`Blowup-PRL/main.tex:263-288`) | `radialDeriv_quadraticRadialAnsatz`, `secondRadialDeriv_quadraticRadialAnsatz`, `secondTimeDeriv_quadraticRadialAnsatz`, `quadraticRadialAnsatz_satisfiesRadialQuadraticPDEOn_iff`, `quadraticRadialAnsatz_satisfiesRadialQuadraticPDE_iff`, `initial_curvature_from_radial_derivatives`, `deriv_curvaturePotential`, `deriv_curvatureMechanicalEnergy_eq_zero`, `curvature_first_integral`, `curvature_deriv_pos_and_strictMono`, `curvature_quadrature_eq` |
| `Papers/arxiv_2107_14215/BlowupAndAsymptotics.lean` | ``, `` (`Blowup-PRL/main.tex:289-297, 307-309`) | `blowupRescaledVar_cubed`, `quadrature_change_of_variables`, `integrableOn_inv_sqrt_one_add_cube_Ioi`, `blowupTimeBound_pos`, `time_le_blowupTimeBound`, `integral_Ioi_zero_inv_sqrt_one_add_cube`, `blowupTimeBound_zero_eq_cosmologicalBlowupTime`, `eq_cosmologicalBlowupTime_of_tendsto_atTop`, `cosmologicalBlowupTime_pos`, `strictAntiOn_cosmologicalBlowupTime_Ioi`, `not_exists_global_solution_curvatureODE` |
| `Papers/arxiv_2107_14215/BlowupAndAsymptotics.lean` | ``, `` (`Blowup-PRL/main.tex:298-325`) | `deriv_blowupCurvatureProfile`, `iteratedDeriv_two_blowupCurvatureProfile`, `blowupCurvatureProfile_satisfiesCurvatureODEOn`, `blowupCurvatureProfile_critical_exponent_limit`, `integral_Ioi_inv_sqrt_eight_thirds_cube`, `tendsto_sub_sq_mul_of_tendsto_atTop`, `tendsto_div_blowupCurvatureProfile_of_tendsto_atTop`, `quarticRadialExpansion_at_zero`, `quarticRadialExpansion_pde_residual`, `leadingQuadraticCoeff_satisfies_ode`, `not_literalLeadingQuadraticCoeff_satisfies_ode`, `criticalExponentBeta_quadratic_eq`, `criticalExponentBeta_bounds`, `quarticCoeffProfile_satisfies_ode`, `not_literalQuarticCoeffProfile_satisfies_ode`, `exists_threeDim_sphericallySymmetric_blowup_solution` |
| `Papers/arxiv_2107_14215/GeneralBlowup.lean` | ``, ``, ``, ``, `` (`Blowup-PRL/main.tex:251-276, 299-321`) | `cosmologicalBlowupTime_mul_const`, `quarticRadialExpansion_repaired_residual`, `not_exists_forward_global_solution_of_pos`, `not_exists_global_solution_curvatureODE_of_ne_zero`, `not_exists_forward_global_solution_curvatureODE`, `separatrix_blowupCurvatureProfile`, `exists_threeDim_sphericallySymmetric_blowup_solution_of_alpha_ne_zero`, `sphericallySymmetric_blowup_critical_point_persistence` |

## Formalization Notes

- **Paper**: Farbod Hassani, Pan Shi, Julian Adamek, Martin Kunz, and Peter Wittwer, *A new non-linear instability for scalar fields*, `arXiv:2107.14215v2` (*Phys. Rev. D* **105**, L021304 (2022), DOI: `10.1103/PhysRevD.105.L021304`).

### 1. Leading Quadratic Coefficient $b(\tau)$ in the Higher-Order Radial Expansion (`Blowup-PRL/main.tex:314-316`)

- **Location**: Section "Mathematical results", third bullet (`Blowup-PRL/main.tex:314-316`, `arXiv:2107.14215v2`).
- **Original statement**: In Eq. (16) (`Blowup-PRL/main.tex:314`), the radial expansion around $r = 0$ is written as
  $$\pi(\tau, r) = b(\tau) \frac{r^2}{2} + d(\tau) \frac{r^4}{4!} + \cdots,$$
  and `Blowup-PRL/main.tex:316` states: *"In that case we find a leading order blow-up behaviour $b(\tau) = \frac{3/2}{(\tau - \tau_b)^2}$ as discussed above"*.
- **Note**: In Eq. (8) (``, `Blowup-PRL/main.tex:265`), the quadratic radial ansatz was defined without the $\frac{1}{2}$ factor as $\pi_s(\tau, r) = \kappa(\tau) r^2$, where $2 \kappa(\tau) = \partial_r^2 \pi_s(\tau, 0)$ is the radial curvature (`Blowup-PRL/main.tex:268`) and $\kappa(\tau) = \frac{3}{2(\tau - \tau_b)^2}$ (``, `Blowup-PRL/main.tex:300`) solves $\kappa''(\tau) = 4 \kappa(\tau)^2$. Comparing $\kappa(\tau) r^2 = b(\tau) \frac{r^2}{2}$ gives $b(\tau) = 2 \kappa(\tau) = \frac{3}{(\tau - \tau_b)^2}$, which satisfies the $O(r^2)$ ODE $b''(\tau) = 2 b(\tau)^2$ (see `Papers.arxiv_2107_14215.quarticRadialExpansion_pde_residual`). The literal expression $b_{\mathrm{lit}}(\tau) = \frac{3/2}{(\tau - \tau_b)^2}$ copies $\kappa(\tau)$ directly without the factor of $2$, so $b_{\mathrm{lit}}''(\tau) = \frac{9}{(\tau - \tau_b)^4} \ne \frac{9}{2(\tau - \tau_b)^4} = 2 b_{\mathrm{lit}}(\tau)^2$ for every $\tau \ne \tau_b$.
- **Formalization**:
  - Counterexample to the literal coefficient: `Papers.arxiv_2107_14215.not_literalLeadingQuadraticCoeff_satisfies_ode`
  - Amended definition and verification: `Papers.arxiv_2107_14215.leadingQuadraticCoeff`, `Papers.arxiv_2107_14215.leadingQuadraticCoeff_eq_two_mul_blowupCurvatureProfile`, and `Papers.arxiv_2107_14215.leadingQuadraticCoeff_satisfies_ode`

### 2. Denominator Exponent in the Quartic Coefficient $d(\tau)$ (``, `Blowup-PRL/main.tex:317-321`)

- **Location**: Section "Mathematical results", Eq. (17) (``, `Blowup-PRL/main.tex:317-321`, `arXiv:2107.14215v2`).
- **Original statement**: Equations (16)–(17) (`Blowup-PRL/main.tex:314-321`) state that in the expansion $\pi(\tau, r) = b(\tau) \frac{r^2}{2} + d(\tau) \frac{r^4}{4!} + \cdots$,
  $$d(\tau) = \frac{\text{const.}}{\left(\tau_{b}-\tau\right)^{2 \beta-2}} + \cdots, \qquad \beta = -1.25 + \frac{\sqrt{97}}{4} = 1.212\ldots$$
- **Note**: Matching the $r^4 / 4!$ coefficient in $\partial_\tau^2 \pi = (\partial_r \pi)^2$ yields the linearized fourth-order ODE
  $$d''(\tau) = 8 b(\tau) d(\tau) = \frac{24}{(\tau_b - \tau)^2} d(\tau)$$
  (`Papers.arxiv_2107_14215.quarticRadialExpansion_pde_residual`). In the companion scale-invariant analysis cited in `Blowup-PRL/main.tex:304` ($\pi(\tau, r) = (\tau_b - \tau)^{2\beta - 2} F(r (\tau_b - \tau)^{-\beta})$), the overall prefactor carries exponent $2\beta - 2$, while expanding $F(\xi)$ to fourth order in $\xi = r (\tau_b - \tau)^{-\beta}$ introduces an additional factor $(\tau_b - \tau)^{-4\beta}$, so the $r^4$ coefficient scales as
  $$d(\tau) \propto (\tau_b - \tau)^{(2\beta - 2) - 4\beta} = (\tau_b - \tau)^{-(2\beta + 2)} = \frac{\text{const.}}{(\tau_b - \tau)^{2\beta + 2}}.$$
  Indeed, for $d(\tau) = c_4 (\tau_b - \tau)^{-p}$, the Euler-Cauchy indicial equation $d''(\tau) = \frac{24}{(\tau_b - \tau)^2} d(\tau)$ is $p(p + 1) = 24$. Setting $p = 2\beta + 2$ gives $(2\beta + 2)(2\beta + 3) = 4\beta^2 + 10\beta + 6 = 24$, i.e. $2\beta^2 + 5\beta - 9 = 0$, whose positive root is precisely $\beta = \frac{-5 + \sqrt{97}}{4} = -1.25 + \frac{\sqrt{97}}{4} \approx 1.2122$ (`Papers.arxiv_2107_14215.criticalExponentBeta_quadratic_eq`). By contrast, the literal denominator exponent $p_{\mathrm{lit}} = 2\beta - 2 \approx 0.4244$ gives $p_{\mathrm{lit}}(p_{\mathrm{lit}} + 1) = (2\beta - 2)(2\beta - 1) = 20 - 16\beta \approx 0.605 \notin \{24, 12\}$, so $d_{\mathrm{lit}}(\tau) = \frac{c_4}{(\tau_b - \tau)^{2\beta - 2}}$ fails the $O(r^4)$ ODE for every $c_4 \ne 0$ and $\tau < \tau_b$ under both the repaired and literal $b(\tau)$.
- **Formalization**:
  - Counterexample to the literal exponent $2\beta - 2$: `Papers.arxiv_2107_14215.not_literalQuarticCoeffProfile_satisfies_ode`
  - Amended definition and verification with denominator exponent $2\beta + 2$: `Papers.arxiv_2107_14215.quarticCoeffProfile`, `Papers.arxiv_2107_14215.criticalExponentBeta_quadratic_eq`, and `Papers.arxiv_2107_14215.quarticCoeffProfile_satisfies_ode`

## Source & Attribution

- **Title**: *A new nonlinear instability for scalar fields*
- **Author(s)**: Farbod Hassani, Pan Shi, Julian Adamek, Martin Kunz, Peter Wittwer
- **Copyright**: Copyright © 2021 Farbod Hassani, Pan Shi, Julian Adamek, Martin Kunz, Peter Wittwer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.14215 (`arXiv:2107.14215v2`); DOI: https://doi.org/10.1103/PhysRevD.105.L021304; Phys. Rev. D 105, 021304 (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

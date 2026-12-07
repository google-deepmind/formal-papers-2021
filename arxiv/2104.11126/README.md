# Formalization of *On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`module` system) formalization of Simone Calogero, *On self-gravitating polytropic
elastic balls* (`arXiv:2104.11126`, DOI `10.1007/s00023-022-01205-w`), contained inside
`namespace Papers.arxiv_2104_11126` and exported via [`Papers/arxiv_2104_11126.lean`](Papers/arxiv_2104_11126/)
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On self-gravitating polytropic elastic balls*
- **Author(s)**: Simone Calogero
- **Copyright**: Copyright © 2021 Simone Calogero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11126 (`arXiv:2104.11126v2`); DOI: https://doi.org/10.1007/s00023-022-01205-w
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Analytical results formalized**: All 12 definitions, 5 lemmas, 4 propositions, and 2 theorems
  from the compiled paper (`Polytropic_prestressed12_rev.tex`, arXiv v2) are formalized with
  repaired hypotheses where source adjustments apply (documented in
  [Formalization Notes](#formalization-notes)).
* **Open conjecture (`Conjecture 1`)**: **Conjecture 1** (threshold curves
  `\gamma_\star(\nu)` and `\beta_\star(\nu, \gamma)` characterizing existence of static
  self-gravitating polytropic elastic balls) is formalized strictly as a named `Prop` definition
  (`StaticPolytropicExistenceConjecture` in [`StaticMain.lean`](Papers/arxiv_2104_11126/StaticMain.lean)) — neither
  proved nor assumed as an axiom.
* **Out of scope**: Numerical computations and region plots in Figures 1–5 (as well as numerical
  remarks on `\gamma_\star(\nu)` limits and collapsing homologous balls for `\alpha < 0`) are
  empirical/numerical illustrations and are outside the scope of analytic formalization.

## Module Map & Paper Correspondence

| Module | Paper Section / Results | Core Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2104_11126.lean`](Papers/arxiv_2104_11126/) | Top-level export | `public import` of all 15 modules below |
| [`Defs.lean`](Papers/arxiv_2104_11126/Defs.lean) | §2, §2.1, §2.3 (Definitions 1–4, eq. (2.13), Saint-Venant–Kirchhoff model) | `IsStronglyRegularBallWith`, `IsSelfGravitatingBall`, `IsElasticConstitutive`, `IsHyperelasticWith`, `IsElasticBallWith`, `IsFluidConstitutive`, `polytropicFluidStoredEnergy`, `svkStoredEnergy` |
| [`DynamicalEquiv.lean`](Papers/arxiv_2104_11126/DynamicalEquiv.lean) | §2.2 (eqs. (2.14)–(2.15), Lemma 1, Lemma 2) | `aHat`, `bHat`, `IsElasticConstitutive.tendsto_bHat_diag`, `avgDensity_timeDeriv_eq`, `AreDynamicallyEquivalent`, `areDynamicallyEquivalent_iff`, `areDynamicallyEquivalent_iff_of_same_params`, `exists_fluidConstitutive_areDynamicallyEquivalent_of_bHat_zero` |
| [`LagrangianMotion.lean`](Papers/arxiv_2104_11126/LagrangianMotion.lean) | §2.3 (Lagrangian configuration map, NLW system), §2.5 (boundary conditions) | `lagConfigMap`, `hasDerivWithinAt_lagConfigMap_zero`, `lagDeformationGrad`, `det_lagDeformationGrad`, `IsLagNLWSol`, `eulerOfLag_continuity_and_eqseta`, `eulerMomentum_iff_lagNLW`, `lagBoundaryShear_iff_bc`, `lagConfigMap_deriv_zero_ne_one_counterexample` |
| [`Constitutive.lean`](Papers/arxiv_2104_11126/Constitutive.lean) | §2.3 (eq. (2.10), Servo–Noll condition), §2.4 (hyperbolicity, Baker–Ericksen, Lemma 3), §2.5 (CBS condition) | `isHyperelastic_iff_crossPartial`, `servonodopo_equiv`, `hyperbolicityMatrix`, `eval_charpoly_hyperbolicityMatrix_eq_zero_iff`, `SatisfiesWeakBakerEricksen`, `SatisfiesStrongBakerEricksen`, `IsHyperelasticWith.hessian_one_one_posDef`, `IsHyperelasticWith.storedEnergy_ge_diag_of_strongBE`, `SatisfiesCBSWith`, `cbs_printed_pTan_counterexample` |
| [`PolytropicBase.lean`](Papers/arxiv_2104_11126/PolytropicBase.lean) | §3 (polytropic shear, `Q(y)`, pressures, Table 1, Proposition 3), §4 (pressure functions, `\theta`) | `polyShear`, `polyFRadShear`, `polyAdmissible`, `polyBoundaryShear`, `polyQ`, `polyB`, `polyPRad`, `polyPTan`, `polyStoredEnergy`, `polyTheta`, `polyFRad`, `polyFTan`, `contDiffOn_polyQ`, `isHyperelasticWith_poly`, `isElasticConstitutive_poly`, `polyQ_nonneg_iff`, `polyStoredEnergy_nonneg_iff` |
| [`PolytropicScale.lean`](Papers/arxiv_2104_11126/PolytropicScale.lean) | §3 (scale invariance, Proposition 1, Proposition 2, Definition 11, fluid equivalence remark L1738, Proposition 3) | `IsScaleInvariantConstitutive`, `IsGeneralizedPolytropicConstitutive`, `scaleinvpro_forward`, `scaleinvpro_converse`, `scaleinvpro_c2_counterexample`, `polypro_converse`, `threePowerShear`, `isGeneralizedPolytropicConstitutive_poly`, `areDynamicallyEquivalent_poly_diag`, `not_areDynamicallyEquivalent_poly_diag_same_kappa`, `satisfiesStrongBakerEricksen_poly_iff`, `satisfiesStrongNonnegStoredEnergy_poly_iff` |
| [`PolytropicODE.lean`](Papers/arxiv_2104_11126/PolytropicODE.lean) | §4.1, §4.2, Appendix (static & homologous radial ODEs) | `avgDensityStatic`, `polyRadialRHS`, `IsPolyRadialSol`, `IsMaximalPolyRadialSol`, `polyH`, `IsPolyRadialSol.stronglyRegular_and_secondDeriv`, `IsPolyRadialSol.lt_avgDensityStatic_and_deriv_neg` |
| [`PolytropicODEExistence.lean`](Papers/arxiv_2104_11126/PolytropicODEExistence.lean) | Appendix (existence, uniqueness, maximal interval `[0, R_max)`) | `exists_local_isPolyRadialSol`, `eqOn_of_isPolyRadialSol`, `existsUnique_maximalPolyRadialSol`, `IsMaximalPolyRadialSol.compact_exit` |
| [`PolytropicODEBoundary.lean`](Papers/arxiv_2104_11126/PolytropicODEBoundary.lean) | Appendix (Lemma 5 (i) & (ii)) | `IsMaximalPolyRadialSol.tendsto_zero_of_lt_top`, `IsMaximalPolyRadialSol.tendsto_zero_atTop` |
| [`StaticGeneral.lean`](Papers/arxiv_2104_11126/StaticGeneral.lean) | §2.6 (general static equilibrium, static system, Lemma 4) | `IsGeneralStaticEq`, `IsStaticElasticSol`, `IsMaximalStaticElasticSol`, `isStaticElasticSol_poly_iff`, `IsStaticElasticSol.stronglyRegular_and_secondDeriv`, `IsStaticElasticSol.contDiffOn_two`, `IsStaticElasticSol.pRad_le_pTan` |
| [`StaticBall.lean`](Papers/arxiv_2104_11126/StaticBall.lean) | §2.6 (Type A / Type B static ball definition, truncation of static elastic balls) | `StaticBallType`, `IsStaticElasticBallWith`, `IsStaticElasticBallOfType`, `staticTruncRho`, `staticTruncPRad`, `staticTruncPTan`, `isStaticElasticBallOfType_of_truncation_of_weakBakerEricksen`, `isStaticElasticBallOfType_of_extinction`, `isStaticElasticBallOfType_unique` |
| [`StaticDynamics.lean`](Papers/arxiv_2104_11126/StaticDynamics.lean) | Appendix (dynamical system, Dulac argument, Lyapunov `L(y, W)`, Proposition 4) | `polyUpsilon`, `polyPhi`, `staticEqY`, `dulac_divergence_neg`, `lyapunovU`, `lyapunovV`, `lyapunovL`, `teoremone_partA`, `teoremone_partB`, `proposition_teoremone` |
| [`StaticMain.lean`](Papers/arxiv_2104_11126/StaticMain.lean) | §4.1 & Appendix (Conjecture 1, Theorem 1, parameter regions) | `IsStaticPolyElasticBallOfType`, `IsStaticPolyElasticBall`, `StaticPolytropicExistenceConjecture`, `existsUnique_staticPolyBall_typeA`, `existsUnique_staticPolyBall_typeB`, `maintheostatic`, `maintheostatic_typeA_nonvacuous`, `maintheostatic_typeB_posBeta_nonvacuous`, `maintheostatic_typeB_negBeta_nonvacuous`, `zeroBoundaryShear_polytropicFluid_typeA_nonvacuous` |
| [`HomologousScale.lean`](Papers/arxiv_2104_11126/HomologousScale.lean) | §4.2 (homologous ansatz, scaling ODEs) | `homologousU`, `homologousDelta`, `homologousEta`, `homologous_separated_of_scaleInv`, `expandingScale`, `expandingScale_ode`, `collapsingHorizon`, `collapsingScale`, `collapsingScale_ode` |
| [`Homologous.lean`](Papers/arxiv_2104_11126/Homologous.lean) | §4.2 (homologous radial ODE, Theorem 2) | `IsHomologousPolyProfile`, `IsExpandingHomologousPolyBall`, `existsUnique_expandingHomologousPolyBall`, `mainhomo_nonvacuous`, `mainhomo_nu_half_nonvacuous`, `mainhomo_central_density_cube_counterexample`, `mainhomo_nu_half_beta_four_thirds_no_interior_zero` |

## Formalization Notes

Compiled source: `Polytropic_prestressed12_rev.tex` (arXiv v2, 2022-11-09; Simone Calogero,
*On self-gravitating polytropic elastic balls*, `arXiv:2104.11126`, DOI
`10.1007/s00023-022-01205-w`).

All Lean symbols referenced below live in `namespace Papers.arxiv_2104_11126`.

1. **Polytropic fluid stored energy, eq. (2.13) (`Polytropic_prestressed12_rev.tex`,
   line 515) — missing `\gamma = 1` branch**:
   * **Printed text**: Gives `\widehat{w}_\mathrm{pf}(\delta) =
     \frac{\kappa}{\gamma}\left(\frac{\delta^{\gamma-1}-1}{\gamma-1}+\delta^{-1}-1\right)`
     without separating the `\gamma = 1` case (which is later stated explicitly in Section 3,
     Table 1).
   * **Mathematical correction**: For `\gamma = 1`, the stored energy is
     `\kappa(\log\delta + \delta^{-1} - 1)`.
   * **Formalization**: `polytropicFluidStoredEnergy` ([`Defs.lean`](Papers/arxiv_2104_11126/Defs.lean)) branches on
     `\gamma = 1` so that `isHyperelasticWith_polytropicFluid` holds for all `\kappa > 0` and
     `\gamma > 0`.

2. **Lemma 1 (`Polytropic_prestressed12_rev.tex`, lines 589–599) — unstated
   shared-parameter assumption for `q'(1) = 0`**:
   * **Printed text**: Asserts that any two dynamically equivalent elastic constitutive functions
     differ as in eq. (2.16) with `q(1) = q'(1) = 0`, citing eq. (2.5) in lines 598–599.
   * **Mathematical correction**: Matching `\widehat{a} = \widetilde{a}` implies
     `\prad(\delta, \eta) = \ptilderad(\delta, \eta) + q(\eta)` and eq. (2.5a) forces
     `q(1) = 0`, whereas `q'(1) = 0` follows from eq. (2.5b) only when both constitutive
     functions share the same `(\kappa, \nu)` (specifically, the same factor
     `2\kappa(1 - 2\nu)/(1 + \nu)`).
   * **Formalization**: `areDynamicallyEquivalent_iff` ([`DynamicalEquiv.lean`](Papers/arxiv_2104_11126/DynamicalEquiv.lean))
     proves the general characterization with `q(1) = 0` for possibly distinct `(\kappa, \nu)` and
     `(\kappa', \nu')`, while `areDynamicallyEquivalent_iff_of_same_params` establishes
     `q(1) = q'(1) = 0` when both share `(\kappa, \nu)`. (See also item 9 below.)

3. **Center derivatives in Section 2.3 (`Polytropic_prestressed12_rev.tex`, lines 824
   and 839) — printed `= 1` instead of `\delta(t, 0)^{\pm 1/3}`**:
   * **Printed text**: Writes `\phi_t'(0) = 1` (line 824) and `\psi_t'(0) = 1` (line 839) for
     `\phi_t(r) = (\eta(t, r) r^3)^{1/3}` and `\psi_t = \phi_t^{-1}`.
   * **Mathematical correction**: Since `\eta(t, 0) = \delta(t, 0)`, one has
     `\phi_t'(0) = \delta(t, 0)^{1/3}` and `\psi_t'(0) = \delta(t, 0)^{-1/3}`.
   * **Counterexample & repair**: `lagConfigMap_deriv_zero_ne_one_counterexample` and
     `hasDerivWithinAt_lagConfigMap_zero` ([`LagrangianMotion.lean`](Papers/arxiv_2104_11126/LagrangianMotion.lean)).

4. **Eigenvalues of `A(v)` in Section 2.4 (`Polytropic_prestressed12_rev.tex`, line 999) —
   missing `\mathcal{K}^{-1}` factor**:
   * **Printed text**: Displays eigenvalues of the principal-symbol matrix `A(v)` as
     `u` and `u \pm \sqrt{\widehat{a}(\delta, \eta)}`.
   * **Mathematical correction**: Since row 3 column 1 of `A(v)` contains `\widehat{a}/\mathcal{K}`,
     the true eigenvalues are `u` and `u \pm \sqrt{\widehat{a}(\delta, \eta) / \mathcal{K}}`.
   * **Formalization**: `charpoly_hyperbolicityMatrix_eq_prod` and
     `eval_charpoly_hyperbolicityMatrix_eq_zero_iff` ([`Constitutive.lean`](Papers/arxiv_2104_11126/Constitutive.lean)).

5. **Lemma 4(i) (`Polytropic_prestressed12_rev.tex`, lines 1097–1122) — global
   nonvanishing of `\widehat{a}` for `C^2([0, R))` regularity**:
   * **Printed text**: Assumes `\widehat{a}(\delta(0), \delta(0)) \neq 0` at the center and
     concludes `\delta \in C^2([0, R))` on the full interval `[0, R)`.
   * **Mathematical observation**: The central condition `\widehat{a}(\delta(0), \delta(0)) \neq 0`
     establishes local `C^2([0, r_1))` regularity near the origin (together with `\delta'(0) = 0`,
     the exact value of `\delta''(0)`, and `|\delta'(r)| \le C r` on `(0, r_1)`), whereas
     extending `C^2` regularity across the entire interval `[0, R)` via the static ODE requires
     `\widehat{a}(\delta(r), \eta(r)) \neq 0` for all `r \in [0, R)`.
   * **Formalization**: `IsStaticElasticSol.stronglyRegular_and_secondDeriv` and
     `IsStaticElasticSol.deriv_abs_le_mul_on_Ioo` establish the local `C^2([0, r_1))` regularity
     and derivative bound from `\widehat{a}(\delta(0), \delta(0)) \neq 0` alone, while
     `IsStaticElasticSol.contDiffOn_two` ([`StaticGeneral.lean`](Papers/arxiv_2104_11126/StaticGeneral.lean)) includes
     the explicit nonvanishing hypothesis `\widehat{a}(\delta(r), \eta(r)) \neq 0` on `[0, R)`.

6. **CBS differential condition (`Polytropic_prestressed12_rev.tex`, line 1186) —
   `\ptan` printed instead of `\prad`**:
   * **Printed text**: Writes `(y_\mathrm{b}\partial_\delta \prad + \partial_\eta \ptan)(y_\mathrm{b}\eta, \eta) = 0`.
   * **Mathematical correction**: Differentiating `\eta \mapsto \prad(y_\mathrm{b}\eta, \eta)` gives
     `(y_\mathrm{b}\partial_\delta \prad + \partial_\eta \prad)(y_\mathrm{b}\eta, \eta) = 0`.
   * **Counterexample & repair**: `cbs_printed_pTan_counterexample` (polytropic model at
     `κ = 1, ν = 0, γ = 2, β = 1`) and `satisfiesCBSWith_pos_iff_deriv`
     ([`Constitutive.lean`](Papers/arxiv_2104_11126/Constitutive.lean)).

7. **Proposition 1 (`Polytropic_prestressed12_rev.tex`, lines 1418–1437) —
   insufficient `C^2` regularity hypothesis on `g`**:
   * **Printed text**: Assumes `f_\mathrm{rad}, f_\mathrm{tan}, g : (0, \infty) \to \mathbb{R}`
     are `C^2` and asserts that the scale-invariant constitutive representation defines an elastic
     constitutive function in the sense of Definition 2.
   * **Mathematical correction**: Because the representation defines `\ptan` using `g'(\eta)` and
     Definition 2 requires `\ptan \in C^2((0, \infty)^2)`, the representation defines a `C^2`
     elastic constitutive function if and only if `g \in C^3((0, \infty))`.
   * **Counterexample & repair**: `scaleinvpro_c2_counterexample` exhibits a `C^2` function `g`
     whose induced `\ptan` fails to be `C^2`; `scaleinvpro_forward` and `scaleinvpro_converse`
     prove the sharp `C^3` characterization ([`PolytropicScale.lean`](Papers/arxiv_2104_11126/PolytropicScale.lean)).

8. **Removable singularity of `Q(y)` at `y = 1` (`Polytropic_prestressed12_rev.tex`, line 1703)**:
   * **Printed text**: The defining formula for `Q(y)` divides by `1 - y` without specifying the
     value at `y = 1`, where `Q(1)` is later evaluated implicitly (e.g., in the shifted pressure
     formulas of Section 4).
   * **Formalization**: `polyQ` defines `Q(1) = (1 - 2\nu)/(1 + \nu)`, verified to be the smooth
     extension across `y = 1` in `tendsto_polyQ_one` and `contDiffOn_polyQ`
     ([`PolytropicBase.lean`](Papers/arxiv_2104_11126/PolytropicBase.lean)).

9. **Remark on fluid equivalence for `\beta = \gamma` (`Polytropic_prestressed12_rev.tex`,
   line 1738) — rescaled bulk modulus**:
   * **Printed text**: States that for `\beta = \gamma` and `\nu \in (-1, 1/2)`, the polytropic
     elastic model is dynamically equivalent to the polytropic fluid model eq. (2.12)
     (`\widehat{p}(\delta) = (\kappa / \gamma)(\delta^\gamma - 1)`).
   * **Mathematical correction**: Matching `\widehat{a}(\delta, \eta)` for `\nu \in (-1, 1/2)`
     requires rescaling the bulk modulus to `\widetilde{\kappa} = 3\kappa\frac{1 - \nu}{1 + \nu}`,
     not `\kappa`.
   * **Counterexample & repair**: `not_areDynamicallyEquivalent_poly_diag_same_kappa` and
     `areDynamicallyEquivalent_poly_diag` ([`PolytropicScale.lean`](Papers/arxiv_2104_11126/PolytropicScale.lean)).

10. **Shifted tangential pressure in Section 4 (`Polytropic_prestressed12_rev.tex`,
    line 1835) — duplicate `F_\mathrm{rad}` label**:
    * **Printed text**: Prints `F_\mathrm{rad}(\delta, \eta) =` on both lines 1834 and 1835.
    * **Mathematical correction**: Line 1835 defines `F_\mathrm{tan}(\delta, \eta)`.
    * **Formalization**: `polyFTan` ([`PolytropicBase.lean`](Papers/arxiv_2104_11126/PolytropicBase.lean)).

11. **Theorem 2 (`Polytropic_prestressed12_rev.tex`, lines 2032–2049) — central
    density exponent and `\nu = 1/2, \beta = 4/3` endpoint**:
    * **Printed text**: Claims `\rho(0, t) = \mathcal{K}\delta_0^c / \omega(t)` (line 2033), and
      states existence of an expanding homologous ball of type `\mathrm{A}` under `\alpha > 0` and
      `1 < \beta \le 4/3` with the standing assumption `-1 < \nu \le 1/2` (line 2032).
    * **Mathematical corrections**:
      (a) By the homologous ansatz, `\rho(0, t) = \mathcal{K}\delta_0^c / \omega(t)^3`,
          which differs strictly from `\mathcal{K}\delta_0^c / \omega(t)` for every `t > 0`
          (since `\omega(t) > 1`).
      (b) At `(\nu, \beta) = (1/2, 4/3)` (permitted by `-1 < \nu \le 1/2` and `1 < \beta \le 4/3`),
          `y_\mathrm{b} = 0` and the profile `(Z_0, \delta_0)` has no interior solution
          `Z \in (0, Z_0)` to `y_0(Z) = y_\mathrm{b}` (contradicting the boundary condition step on
          line 2049). The sharp condition excluding solely this corner is
          `-1 < \nu \le 1/2`, `1 < \beta \le 4/3`, and `\beta < 4(1 - \nu)/(1 + \nu)`, which
          guarantees `y_\mathrm{b} \in (0, 1)` (including the entire segment
          `\{\nu = 1/2, 1 < \beta < 4/3\}`).
    * **Counterexamples & repair**: `mainhomo_central_density_cube_counterexample`,
      `mainhomo_nu_half_beta_four_thirds_no_interior_zero`,
      `existsUnique_expandingHomologousPolyBall`, and `mainhomo_nu_half_nonvacuous`
      ([`Homologous.lean`](Papers/arxiv_2104_11126/Homologous.lean)).

12. **Proof of Lemma 5(ii) (`Polytropic_prestressed12_rev.tex`,
    lines 2163–2165) — unboundedness of `B(y)/y` at `\beta = 1`**:
    * **Printed proof step**: For `\beta \ge 1`, writes
      `\frac{B(\delta/\eta)}{\delta/\eta} \le c` using the claim that `B(y)/y` is bounded on
      `y \in (0, 1)`.
    * **Mathematical correction**: While bounded for `\beta > 1`, at `\beta = 1` one has
      `B(y)/y = y - \log y - 1 \to +\infty` as `y \to 0^+`. The statement of Lemma 5(ii) remains
      true at `\beta = 1`.
    * **Formalization**: `IsMaximalPolyRadialSol.tendsto_zero_atTop`
      ([`PolytropicODEBoundary.lean`](Papers/arxiv_2104_11126/PolytropicODEBoundary.lean)) proves the `\beta = 1` case via
      an integrating factor for `r^{3(1-\gamma)} (\log \delta(r) - \log \delta_c)`.

# Relativistic BGK Model for Massless Particles in the FLRW Spacetime (`arXiv:2104.13405v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Byung-Hoon Hwang, Ho Lee, and Seok-Bae Yun
- **Title**: *Relativistic BGK model for massless particles in the FLRW spacetime*
- **Publication**: *Kinetic and Related Models* (2021), DOI `10.3934/krm.2021031`
- **Source**: `arXiv:2104.13405v1` (`main.tex`)
- **Umbrella target**: `Papers.arxiv_2104_13405` ([`Papers/arxiv_2104_13405.lean`](Papers/arxiv_2104_13405/))

## Source & Attribution

- **Title**: *Relativistic BGK model for massless particles in the FLRW spacetime*
- **Author(s)**: Byung-Hoon Hwang, Ho Lee, Seok-Bae Yun
- **Copyright**: Copyright © 2021 Byung-Hoon Hwang, Ho Lee, Seok-Bae Yun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.13405 (`arXiv:2104.13405v1`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Regularity Conventions

This formalization covers all compiled mathematical definitions, reductions, lemmas, and main theorems of `main.tex` (excluding commented-out draft passages) in Lean 4 (`v4.36.0`), with all declarations inside `namespace Papers.arxiv_2104_13405`, zero `sorry`s, zero megatheorem axioms, and zero unproved hypotheses.

Two standard analytic regularity assumptions are stated explicitly in the formal theorems:
- **Uniqueness on `[0, ∞)`** (`relativisticBGK_maxwellBoltzmann_unique`, `relativisticBGK_boseEinstein_unique`, `relativisticBGK_maxwellBoltzmann_juttner_unique`, `relativisticBGK_boseEinstein_juttner_unique`, `relativisticBGK_boseEinstein_coupled_unique`): assumes `L¹₁` integrability at each `t ≥ 0` and local `L¹₁` domination on a neighborhood of each `t ≥ 0` so differentiation under the Lebesgue integral sign applies rigorously.
- **Contravariant PDE lift** (`bgkRelaxationSolution_solves_contravariant_flrw`, `bgkRelaxationSolution_solves_original_andersonWitting`): assumes differentiability of the initial datum `F₀` at `R(x₀)² • p` for `p ≠ 0`.

## Formalization Notes

Two minor repairable formula discrepancies in the compiled TeX of `arXiv:2104.13405v1` are verified with machine-checked counterexamples under standard Lean axioms and paired with their sharp repaired theorems:

1. **Characteristic initial value formula (``, `main.tex:139-145`, `arXiv:2104.13405v1`)**:
   - The compiled text states that the characteristic IVP `dp/dt = -2 (R'(t)/R(t)) p`, `p(0) = y` is solved by `p(t) = R(t)⁻² y`.
   - Under the standing FLRW scale factor `R(t) = C (t + t₀)^{1/2}` (`C > 0`, `t₀ > 0`), separating variables gives `R(t)² p(t) = R(0)² p(0)`, so the unique solution is `p(t) = (R(0) / R(t))² y`. The printed formula matches `p(0) = y` only when `R(0) = 1`; whenever `R(0) ≠ 1` and `y ≠ 0`, `p(0) = R(0)⁻² y ≠ y`. (The covariant change of variables `v = R(t)² p` in line 146 holds for all `R(0) > 0` because `R(t)² p(t) = R(0)² y` is constant along every characteristic.)
   - **Formal counterexample**: `Papers.arxiv_2104_13405.characteristic_naive_formula_ne_initial` in [`FLRWPDE.lean`](Papers/arxiv_2104_13405/FLRWPDE.lean) takes `R(t) = flrwScaleFactor 1 4 t = √(t + 4)` (`R(0) = 2`) and `y = EuclideanSpace.single 0 1`, proving that `p(t) = (R t)⁻¹ ^ 2 • y` solves the ODE on `(-4, ∞)` while `p(0) ≠ y`.
   - **Repaired theorems**: `Papers.arxiv_2104_13405.characteristic_ivp_iff` proves `p(t) = (R(0) / R(t))² • y` for general positive `C¹` scale factors `R`, and `Papers.arxiv_2104_13405.characteristic_ivp_eq_of_zero_eq_one` recovers `p(t) = R(t)⁻² • y` under `R(0) = 1`.

2. **Scaling exponents in intermediate Bose–Einstein moments (``, `main.tex:287-292`, `arXiv:2104.13405v1`)**:
   - In the proof of Lemma `\ref{form of J(F) 2}`, inserting `J(F)(v) = (exp(c + γ |v|) - 1)⁻¹` into `\eqref{cancel 2}` is printed with positive powers `γ³` and `γ⁴`: `γ³ ∫ (exp(c + |v|) - 1)⁻¹ dv = ρ` and `γ⁴ ∫ |v| (exp(c + |v|) - 1)⁻¹ dv = 3 ρ T`.
   - Substituting `u = γ v` on `ℝ³` (`c > 0`, `γ > 0`) yields `dv = γ⁻³ du` and `|v| dv = γ⁻⁴ |u| du`, so the correct identities carry negative exponents `γ⁻³` and `γ⁻⁴`, which recover `\eqref{v cgamma}` in Lemma `\ref{form of J(F) 2}`.
   - **Formal counterexample**: `Papers.arxiv_2104_13405.boseProfile_naive_scaling_ne` in [`JuttnerDistribution.lean`](Papers/arxiv_2104_13405/JuttnerDistribution.lean) proves at `c = 1`, `γ = 2` that `(∫ v, boseProfile 1 2 v) ≠ 2³ * boseDensityIntegral 1` and `(∫ v, ‖v‖ * boseProfile 1 2 v) ≠ 2⁴ * boseEnergyIntegral 1`.
   - **Repaired theorems**: `Papers.arxiv_2104_13405.integral_boseProfile` and `Papers.arxiv_2104_13405.integral_norm_mul_boseProfile` in [`BoseEinsteinAnalytic.lean`](Papers/arxiv_2104_13405/BoseEinsteinAnalytic.lean), and `Papers.arxiv_2104_13405.boseProfile_moments_iff` in [`JuttnerDistribution.lean`](Papers/arxiv_2104_13405/JuttnerDistribution.lean).

## Section-to-Module Mapping

All declarations below are exported inside `namespace Papers.arxiv_2104_13405`.

| Source section / label | Key contents | Module & declarations |
| :--- | :--- | :--- |
| Shared primitives (Sections 1–3) | Coordinate basis `stdBasis4`, FLRW metric matrix/bilinear form, massless four-momenta, isotropy predicate, Landau–Lifshitz four-velocity, `flrwScaleFactor`, `RelativisticStatistics` | [`Defs.lean`](Papers/arxiv_2104_13405/Defs.lean): `stdBasis4`, `flrwMetricMatrix`, `flrwInvMetricMatrix`, `flrwMetric`, `contravariantFourMomentum`, `covariantFourMomentumOfContra`, `covariantFourMomentum`, `IsIsotropicDist`, `landauLifshitzVelocity`, `flrwScaleFactor`, `RelativisticStatistics` |
| Section 1.2 (``, ``, Friedmann & Christoffel) | Canonical GRW Lorentzian metric `flrwSpacetimeMetric` (`IsLorentzianMetric 3`, `TimeOrientation`), Levi-Civita Christoffel symbols, lightlike four-momenta, Landau–Lifshitz tensor decomposition, Friedmann ODE existence & uniqueness `R(t) = C √(t + t₀)` | [`FLRWSpacetime.lean`](Papers/arxiv_2104_13405/FLRWSpacetime.lean): `flrwSpacetimeMetric`, `isLorentzianMetric_flrwSpacetimeMetric`, `flrwTimeOrientation`, `flrwChristoffel`, `isLightlikeVector_contravariantFourMomentum`, `energyMomentumTensor_eq_landauLifshitz`, `friedmann_radiation_ode_of_kinetic`, `flrwScaleFactor_friedmann_ode`, `eq_flrwScaleFactor_of_friedmann_ode`, `flrwScaleFactor_spacetime_witness` |
| Sections 1.1–1.2 (``, ``, ``, ``, ``) | Kinetic bridges to `N^α_{;α} = 0` and `T^{αβ}_{;α} = 0`, full 4-index spacetime-momentum Anderson–Witting PDE reduction, characteristic IVP & Case-1 counterexample, bidirectional covariant pullback PDE equivalence | [`FLRWPDE.lean`](Papers/arxiv_2104_13405/FLRWPDE.lean): `particleFourFlow_eq_flrwHomogeneousFourFlow`, `energyMomentumTensor_eq_flrwRadiationTensor`, `flrwHomogeneousFourFlow_covariantDiv_eq_zero`, `flrwRadiationTensor_covariantDiv_eq_zero`, `andersonWitting_fourIndex_flrw_reduction`, `andersonWitting_flrw_reduction_hasFDerivAt`, `characteristic_ivp_iff`, `characteristic_ivp_eq_of_zero_eq_one`, `characteristic_naive_formula_ne_initial`, `covariantPullback_pde_iff`, `andersonWitting_covariant_pde_iff` |
| Sections 1.2 & 2 (``, ``, ``) | 3D radial quadratures, MB moments (`8π`, `24π`), polylogarithm & `riemannZeta` bridges via `Real.polylog`, `c = 0` boundary identities, strict monotonicity & range of `β(c)` | [`BoseEinsteinAnalytic.lean`](Papers/arxiv_2104_13405/BoseEinsteinAnalytic.lean): `integral_exp_neg_norm`, `integral_norm_mul_exp_neg_norm`, `boseExpSeries_eq_polylog`, `zetaSeries_eq_re_riemannZeta`, `integral_boseEinstein_radial`, `integral_boseProfile`, `integral_norm_mul_boseProfile`, `boseBeta`, `boseBeta_zero`, `aperyRatioBound_eq_riemannZeta`, `strictAntiOn_boseBeta_Ici`, `existsUnique_boseBeta_eq` |
| Section 2 (``, ``, ``, ``, ``) | Contravariant↔covariant cancellation & Jüttner bridges, unique determination of `(μ_E, T_E)` and `(c, γ)`, Case-1 `` counterexample | [`JuttnerDistribution.lean`](Papers/arxiv_2104_13405/JuttnerDistribution.lean): `SatisfiesCovariantCancellation`, `SatisfiesContravariantCancellation`, `satisfiesContravariantCancellation_iff_covariant`, `maxwellJuttner_contra_eq_covariant`, `boseJuttner_contra_eq_covariant`, `mbEquilibrium`, `boseEquilibrium`, `existsUnique_maxwellJuttner_of_cancellation`, `existsUnique_boseJuttner_of_cancellation`, `boseProfile_naive_scaling_ne` |
| Section 2 (arbitrary timelike `U_E`) | Integrability, sharp non-integrability/positivity obstructions for `T_E ≤ 0` and `μ_E ≥ 0`, forced alignment `U_E = (1, 0, 0, 0)`, non-comoving timelike witness | [`JuttnerFrame.lean`](Papers/arxiv_2104_13405/JuttnerFrame.lean): `maxwellJuttner_velocity_eq_landauLifshitz`, `boseJuttner_velocity_eq_landauLifshitz`, `existsUnique_maxwellJuttner_frame_of_cancellation`, `existsUnique_boseJuttner_frame_of_cancellation`, `not_integrable_maxwellJuttner_of_temp_nonpos`, `not_integrable_boseJuttner_of_temp_neg`, `boseJuttner_zero_neg_of_chemPot_pos`, `not_continuousAt_boseJuttner_zero_of_chemPot_zero`, `exists_noncomoving_timelike_integrable_witness` |
| Sections 1.2 & 3 (``, ``, ``, ``, ``) | Global equilibria `J⁰`, explicit solution `exp(-t) F₀ + (1 - exp(-t)) J⁰`, coupled BE system existence, unique Jüttner frame bridge, moment conservation, uniqueness on `[0, ∞)` | [`CauchyProblem.lean`](Papers/arxiv_2104_13405/CauchyProblem.lean): `globalEquilibrium`, `bgkRelaxationSolution`, `bgkRelaxationSolution_solves_cauchy`, `bgkRelaxationSolution_solves_boseEinstein_coupled`, `bgkRelaxationSolution_unique_juttner_frame`, `mbEquilibrium_moment_conservation`, `boseEquilibrium_moment_conservation`, `relativisticBGK_maxwellBoltzmann_unique`, `relativisticBGK_boseEinstein_unique`, `relativisticBGK_maxwellBoltzmann_juttner_unique`, `relativisticBGK_boseEinstein_juttner_unique` |
| Sections 1.2 & 3 (``, contravariant lift & joint witnesses) | Bose–Einstein iteration & coupled `(c, γ)` uniqueness under `0 < c`, 3D change-of-variables macroscopic bridges, lift to `` / `` / ``, complete joint-hypothesis non-equilibrium witnesses | [`BoseIteration.lean`](Papers/arxiv_2104_13405/BoseIteration.lean): `boseIteration_solves_scheme`, `boseIteration_eq`, `relativisticBGK_boseEinstein_coupled_unique`, `particleFourFlow_contravariantPullback`, `energyMomentumTensor_contravariantPullback`, `bgkRelaxationSolution_solves_contravariant_flrw`, `bgkRelaxationSolution_solves_original_andersonWitting`, `bgkRelaxationSolution_kinetic_conservation`, `bgkRelaxationSolution_domination`, `mbNonEqInit_witness`, `boseNonEqInit_witness` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2104_13405'
```

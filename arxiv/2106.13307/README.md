# Formalization of `arxiv-2106.13307`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of L. Koralov and B. Vainberg, *Global limit theorem for parabolic equations
with a potential*, `arXiv:2106.13307v2` (2022), DOI
[`10.1137/21m1429370`](https://doi.org/10.1137/21m1429370), *SIAM Journal on Mathematical
Analysis*.

## Scope

Every compiled definition, construction, lemma, main theorem (Theorem 1.1(a), 1.1(b), and 1.1(c)),
remark (Remarks 1–3), Lemma 2.1, and Section 3 (Appendix) matching result of `arXiv:2106.13307v2` is
formalized and proved in full inside `namespace Papers.arxiv_2106_13307` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axiomatized pillars.

Three typographical discrepancies in the source TeX (`main.tex:162`, `main.tex:816`, and
`main.tex:865`) are logged in [Formalization Notes](#formalization-notes), refuted by formal counterexamples, and
repaired in [`Validation.lean`](Papers/arxiv_2106_13307/Validation.lean) and downstream modules. A concrete `d = 1`
compactly supported potential and `C²` `H²(ℝ¹)` ground state (`validation_hasPositiveEigenvalue_and_cones`)
jointly inhabit `HasPositiveEigenvalue` and all three space-time cones (`interiorCone`,
`exteriorCone`, `transitionCone`).

## Module Map

- [`Papers/arxiv_2106_13307.lean`](Papers/arxiv_2106_13307/) — root export importing all 23 modules
  of the formalization.
- [`Basic.lean`](Papers/arxiv_2106_13307/Basic.lean) — unperturbed heat kernel `p0`, velocity `velocityParam`, unit
  direction `unitDir`, space-time cones (`interiorCone`, `exteriorCone`, `transitionCone`), Duhamel
  exponent splitting, and cone-boundary inequalities.
- [`LaplaceAsymptotics.lean`](Papers/arxiv_2106_13307/LaplaceAsymptotics.lean) — Mills-ratio bounds for `1 + erf u` and
  uniform half-line Laplace-type integral asymptotics (Lemma 2.1).
- [`DuhamelKernel.lean`](Papers/arxiv_2106_13307/DuhamelKernel.lean) — Dyson–Volterra series `dysonTerm` and `dysonKernel`,
  Duhamel equation (`dysonKernel_eq_p0_add_duhamel`), constant-potential comparison bounds, and
  cone-quotient identities.
- [`DysonPDE.lean`](Papers/arxiv_2106_13307/DysonPDE.lean) — continuity, initial-data Dirac limit (Eq. (1)), smooth
  parabolic PDE satisfaction, and exterior lower bound for `dysonKernel`.
- [`DysonSemigroup.lean`](Papers/arxiv_2106_13307/DysonSemigroup.lean) — symmetry (`dysonKernel_symm`), right-hand Duhamel
  formula, and Chapman–Kolmogorov semigroup identity (`dysonKernel_chapman_kolmogorov`).
- [`StationarySpectrum.lean`](Papers/arxiv_2106_13307/StationarySpectrum.lean) — stationary operator
  `stationaryOp = (1/2) Δ + v` on `H²(ℝᵈ)`, `HasPositiveEigenvalue`, self-adjoint Schrödinger
  reduction, and finiteness of eigenvalues above positive thresholds.
- [`DysonResolvent.lean`](Papers/arxiv_2106_13307/DysonResolvent.lean) — integral operator `dysonOp t`, `C₀`-semigroup
  `dysonSemigroup`, growth bound, Laplace transform / resolvent identity, and eigenfunction action.
- [`SpectralSemigroup.lean`](Papers/arxiv_2106_13307/SpectralSemigroup.lean) — spectral PVM representation of
  `dysonSemigroup` and `dysonOp` on `L²(ℝᵈ; ℂ)` and norm decay away from the discrete spectrum.
- [`PrincipalEigenvalue.lean`](Papers/arxiv_2106_13307/PrincipalEigenvalue.lean) — principal eigenvalue `principalEigenvalue`,
  positivity and simplicity prep, `spectralGap`, and Helmholtz convolution representation `eigenRep`.
- [`HelmholtzKernel.lean`](Papers/arxiv_2106_13307/HelmholtzKernel.lean) — resolvent kernel `helmholtzKernel` via
  `Real.besselK`, decay bounds, and `L²`-convolution `helmholtzConv`.
- [`HelmholtzAsymptotics.lean`](Papers/arxiv_2106_13307/HelmholtzAsymptotics.lean) — exterior Helmholtz PDE, comparison
  bounds, far-field profile `helmholtzFarField`, and asymptotic expansion at infinity.
- [`GroundState.lean`](Papers/arxiv_2106_13307/GroundState.lean) — normalized positive `C⁰` ground state `groundState`,
  simplicity of `λ₀`, orthogonal-complement decay, `groundStateFarField` (Eq. (8)), and
  far-field asymptotics (Eq. (7)).
- [`SaddlePointJacobian.lean`](Papers/arxiv_2106_13307/SaddlePointJacobian.lean) — saddle-point change of variables
  `sigmaSaddle`, `hSaddle`, Gaussian saddle integral (Eq. (44)), transition factor
  `bTransition` (Eq. (51)), `gamma1Coeff` (Eq. (53)), `gamma2Coeff` (Eq. (54)), and
  partial-fraction identity.
- [`SaddlePointExpansion.lean`](Papers/arxiv_2106_13307/SaddlePointExpansion.lean) — continuity of `gamma1Coeff`,
  `gamma2Coeff` and uniform Duhamel–saddle-point asymptotic expansion (Eq. (52)).
- [`ExteriorDuhamel.lean`](Papers/arxiv_2106_13307/ExteriorDuhamel.lean) — Duhamel amplitude `duhamelAmplitude`, exterior
  amplitude `exteriorAmplitude` (Eq. (4)), truncation estimates, and exterior Duhamel
  expansion (Eq. (3), Eq. (31)).
- [`ShortTimeDuhamel.lean`](Papers/arxiv_2106_13307/ShortTimeDuhamel.lean) — short-time cut kernel `shortTimeKernel` and
  uniform short-time Duhamel expansion (Eq. (39), Eq. (40)).
- [`LargeThetaAsymptotics.lean`](Papers/arxiv_2106_13307/LargeThetaAsymptotics.lean) — large-velocity asymptotic expansions
  of `exteriorAmplitude` (Eq. (5)) for `C⁰`, `C¹`, and `C²` potentials.
- [`Validation.lean`](Papers/arxiv_2106_13307/Validation.lean) — explicit `d = 1` non-vacuity witness and formal
  counterexamples / repairs for the three notes in `## Formalization Notes`.
- [`InteriorLimit.lean`](Papers/arxiv_2106_13307/InteriorLimit.lean) — remainder decompositions `dysonBeta` and
  `dysonBetaTail`, Theorem 1.1(a) (`interiorLimit_theorem`, Eq. (2)), and Remark 1
  (`interiorLimit_farField`, Eq. (9)).
- [`ExteriorLimit.lean`](Papers/arxiv_2106_13307/ExteriorLimit.lean) — uniform exterior lower bound (Eq. (32)),
  continuity and strict positivity/boundedness of `exteriorAmplitude`, Theorem 1.1(b)
  (`exteriorLimit_theorem`, Eq. (3)), Remark 3 (`exteriorAmplitude_truncation`), and ball-supported
  `C⁰`/`C¹`/`C²` large-`θ` expansions.
- [`GlobalAmplitudes.lean`](Papers/arxiv_2106_13307/GlobalAmplitudes.lean) — cutoff velocity `thetaSplit`, global
  amplitudes `globalA1` and `globalA2`, continuity/boundedness on `θ ≤ ε₀⁻¹`, and tail/short-time
  expansions of `dysonBeta`.
- [`GlobalLimitTheorem.lean`](Papers/arxiv_2106_13307/GlobalLimitTheorem.lean) — ground-state/far-field ratios, parabolic
  cone phase algebra, and Theorem 1.1(c) (`globalLimit_theorem`, `globalLimit_theorem_far`,
  Eq. (6)).
- [`GlobalConeMatching.lean`](Papers/arxiv_2106_13307/GlobalConeMatching.lean) — Remark 2 and Section 3 (Appendix):
  interior matching (`globalLimit_matches_interior`), transition-layer bound
  (`globalLimit_cone_layer_comparison`), pole order (`exteriorPoleCoeff_bounds`,
  `globalLimit_exterior_term_order`), pole identification
  (`globalLimit_exterior_firstTerm_asymptotic`), and exterior matching
  (`globalLimit_matches_exterior`).

## Paper-to-Lean Fidelity Table

| Paper Ref | Paper Statement | Lean Declaration(s) | File | Carriers & Hypotheses | Axioms & Status | Fidelity Notes |
|---|---|---|---|---|---|---|
| Setup & PDE (`main.tex:135–166`, Eq. (1)) | Unperturbed kernel `p₀`, fundamental solution `p` of `∂ₜ p = (1/2) Δ p + v p`, cones `C_ε^{int}`, `C_ε^{ext}` | `p0`, `dysonKernel`, `interiorCone`, `exteriorCone`, `tendsto_integral_dysonKernel_mul`, `hasDerivAt_dysonKernel_exterior` | `Basic.lean`, `DuhamelKernel.lean`, `DysonPDE.lean` | `EuclideanSpace ℝ (Fin d)` `[NeZero d]`, `Continuous v`, `tsupport v ⊆ ball 0 R` | Proved (standard Lean axioms) | Normalization repair of `p0` at `main.tex:162` |
| Spectrum & Ground State (`main.tex:138–150, 303–530`) | Positive principal eigenvalue `λ₀`, spectral gap, positive normalized `ψ ∈ H²(ℝᵈ)` | `stationaryOp`, `HasPositiveEigenvalue`, `principalEigenvalue`, `spectralGap`, `groundState` | `StationarySpectrum.lean`, `PrincipalEigenvalue.lean`, `GroundState.lean` | `TauCeti.LaplacianH2Space`, `TauCeti.schrodingerPMap`, `Real.besselK` | Proved (standard Lean axioms) | Canonical whole-space Schrödinger spectral PVM and semigroup |
| Theorem 1.1(a) (Eq. (2), `main.tex:167–172`) | Interior cone asymptotics `p(t,x,y) = e^{λ₀ t} ψ(x) ψ(y) (1 + O(e^{-δt}))` | `interiorLimit_theorem` | `InteriorLimit.lean` | Exact `ε > 0`, `(t,x) ∈ interiorCone λ₀ ε y`, `‖y‖ ≤ R` | Proved (standard Lean axioms) | Exact quantifier and error-rate match |
| Theorem 1.1(b) (Eqs. (3)–(4), `main.tex:173–182, 188`) | Exterior cone asymptotics `p = p₀ a(θ,α,y) + O(p₀ t / ‖x-y‖²)`, `a > 0` continuous & bounded | `exteriorAmplitude`, `exteriorLimit_theorem`, `continuousOn_exteriorAmplitude`, `exteriorAmplitude_pos_and_bounded` | `ExteriorDuhamel.lean`, `ExteriorLimit.lean` | Exact `ε > 0`, `(t,x) ∈ exteriorCone λ₀ ε y`, `‖y‖ ≤ R` | Proved (standard Lean axioms) | Exact match including positivity/boundedness away from `√(2λ₀)` |
| Theorem 1.1(b) Large-`θ` (Eq. (5), `main.tex:183–187`) | `a(θ,α,y) = 1 + θ⁻¹ ∫₀^∞ v(y + sα) ds + o(θ⁻¹)` (`C⁰`), `O(θ^{-3/2})` (`C¹`), `O(θ⁻²)` (`C²`) | `exteriorAmplitude_largeTheta_ball_c0`, `exteriorAmplitude_largeTheta_ball_c1`, `exteriorAmplitude_largeTheta_ball_c2` | `LargeThetaAsymptotics.lean`, `ExteriorLimit.lean` | Exact `C⁰`, `C¹`, `C²` regularity on `v` | Proved (standard Lean axioms) | All three regularity regimes formalized |
| Theorem 1.1(c) (Eq. (6), `main.tex:190–198`) | Global asymptotics on `θ ≤ ε₀⁻¹`, `t + ‖x-y‖ → ∞` with `(1 + erf) a₁` and `p₀ a₂` | `thetaSplit`, `globalA1`, `globalA2`, `globalLimit_theorem`, `globalLimit_theorem_far` | `GlobalAmplitudes.lean`, `GlobalLimitTheorem.lean` | `TauCeti.Real.erf`, `0 < ε₀`, `0 < t`, `θ ≤ ε₀⁻¹`, `‖y‖ ≤ R` | Proved (standard Lean axioms) | Exact unshifted (`‖x‖^{-1/2}`, `‖x-y‖⁻¹`) and globally shifted bounds |
| Remark 1 (Eqs. (7)–(9), `main.tex:201–223`) | Far-field representation of `ψ(x)` and interior-cone corollary | `groundState_eq_helmholtzConv`, `groundStateFarField`, `groundState_asymptotic_atInfty`, `interiorLimit_farField` | `GroundState.lean`, `InteriorLimit.lean` | `Real.besselK` asymptotics, `X₀ ≤ ‖x‖` | Proved (standard Lean axioms) | Exact integral formula `C(x̂)` and far-field error |
| Remark 2 (`main.tex:225–252`) | Matching Theorem 1.1(c) with 1.1(a) in `C_ε^{int}`, transition layer order, and matching with 1.1(b) | `globalLimit_matches_interior`, `globalLimit_cone_layer_comparison`, `globalLimit_exterior_term_order` | `GlobalConeMatching.lean` | `interiorCone`, `√t |θ - √(2λ₀)| ≤ 1`, `1 ≤ √t (θ - √(2λ₀))` | Proved (standard Lean axioms) | Proves all regimes of Remark 2 |
| Remark 3 (`main.tex:253–257`) | Exponential decay of the outer `s`-integral defining `a(θ, α, y)` | `exteriorAmplitude_truncation` | `ExteriorLimit.lean` | `√(2λ₀) < θ₀ ≤ θ`, `0 ≤ T` | Proved (standard Lean axioms) | Uniform `C exp(-δ T)` truncation error |
| Lemma 2.1 (Eq. (43), `main.tex:682–716`) | Uniform asymptotic expansion of `∫_{-∞}^l h(τ) e^{-ωτ²} dτ` as `ω → ∞` | `halfLineGaussianIntegral`, `laplaceHalfLineApprox`, `halfLineGaussianIntegral_asymptotic_uniform` | `LaplaceAsymptotics.lean` | `ContDiff ℝ 2 h` with quadratic-exponential growth bound | Proved (standard Lean axioms) | Explicit `O(ω^{-1/2} (ω l²)^{-1} e^{-ω l²})` / `O(ω^{-1})` error |
| Saddle Point & Duhamel (Eqs. (44), (51)–(54)) | Saddle-point reduction of `∫ p₀ v ψ`, `γ₁`, `γ₂`, and uniform `O(‖x‖^{-1/2})` / `O(‖x-y‖⁻¹)` error | `integral_p0_mul_exp_eq_saddle`, `bTransition`, `gamma1Coeff`, `gamma2Coeff`, `saddlePoint_duhamel_asymptotic` | `SaddlePointJacobian.lean`, `SaddlePointExpansion.lean` | `0 < λ₀`, `θ ≤ ε₀⁻¹`, `θ ≥ θ_split` | Proved (standard Lean axioms) | Typographical repair of Eq. (54) at `main.tex:816` |
| Section 3 (Appendix) (`main.tex:832–886`) | Exact pole identification and cancellation `d(θ,α,y) + a₂(θ,α,y) = a(θ,α,y)` | `exteriorPoleCoeff`, `exteriorPoleCoeff_bounds`, `globalLimit_exterior_firstTerm_asymptotic`, `globalLimit_matches_exterior` | `GlobalConeMatching.lean` | `√(2λ₀) < θ` | Proved (standard Lean axioms) | Typographical sign repair at `main.tex:865` |
| Validation & Formalization notes (`main.tex:162, 816, 865`) | Concrete witness and formalization-note counterexamples | `validation_hasPositiveEigenvalue_and_cones`, `misprintedP0_integral_ne_one`, `misprintedGamma2_ne_gamma2Coeff`, `misprintedAppendixFactor_ne_true`, `tendsto_trueAppendixFactor_and_diverges_misprinted` | `Validation.lean` | `d = 1`, `R = 2`, `λ₀ = 1/2`, `validationPotential` | Proved (standard Lean axioms) | Joint non-vacuity and formalization-note counterexamples |

## Formalization Notes

Source paper: L. Koralov, B. Vainberg, *Global limit theorem for parabolic equations with a
potential*, `arXiv:2106.13307v2` (2022), DOI `10.1137/21m1429370`, *SIAM Journal on
Mathematical Analysis*.

All items below are typographical discrepancies identified during formalization.
Each discrepancy is accompanied by a formal counterexample and adjusted formulation proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
[`Papers/arxiv_2106_13307/Validation.lean`](Papers/arxiv_2106_13307/Validation.lean). No downstream result of the paper is
refuted or omitted.

### 1. Normalization factor in `p₀` (`main.tex:162`, `arXiv:2106.13307v2`)

- **Printed formula**: The unperturbed heat kernel is printed as
  `p₀(t, x) = (2π)^{-d/2} exp(-|x|² / (2t))`, omitting `t` inside `(2πt)^{-d/2}`.
- **Counterexample**: [`Papers.arxiv_2106_13307.misprintedP0_integral_ne_one`](Papers/arxiv_2106_13307/Validation.lean)
  proves that for every `d ≥ 1`, `t > 0`, and `t ≠ 1`, the misprinted kernel `misprintedP0 d t`
  integrates over `ℝᵈ` to `t^{d/2} ≠ 1` rather than `1`.
- **Formalization**: [`Papers.arxiv_2106_13307.p0`](Papers/arxiv_2106_13307/Basic.lean) defines
  `p0 t x = TauCeti.heatKernel (t / 2) x = (2πt)^{-d/2} exp(-‖x‖² / (2t))`, which satisfies
  `integral_p0` (`∫ x, p0 t x = 1` for `t > 0`), `hasDerivAt_p0`, and `p0_convolution_p0`, matching
  all downstream arguments in the paper.

### 2. Extraneous `(2π)^{-d/2}` prefactor in `γ₂` (Eq. (54), `main.tex:816`, `arXiv:2106.13307v2`)

- **Printed formula**: The display equation Eq. (54) for `γ₂(θ, α, y)` includes an extraneous
  prefactor `(2π)^{-d/2}` alongside `ψ(y) θ^{-d/2} (h(0) - h(g)) / (2g)`.
- **Counterexample**: [`Papers.arxiv_2106_13307.misprintedGamma2_eq_mul_gamma2Coeff`](Papers/arxiv_2106_13307/Validation.lean),
  [`Papers.arxiv_2106_13307.misprintedGamma2_ne_gamma2Coeff_of_ne_zero`](Papers/arxiv_2106_13307/Validation.lean), and
  [`Papers.arxiv_2106_13307.misprintedGamma2_ne_gamma2Coeff`](Papers/arxiv_2106_13307/Validation.lean) show that the
  printed expression equals `(2π)^{-d/2}` times the true coefficient and strictly differs from it on
  the explicit witness `validationPotential` / `validationProfile` at
  `d = 1, λ₀ = 1/2, θ = 2, α = e₀, y = 0`.
- **Formalization**: [`Papers.arxiv_2106_13307.gamma2Coeff`](Papers/arxiv_2106_13307/SaddlePointJacobian.lean) omits the
  extraneous `(2π)^{-d/2}` factor, matching the factor `(2πt)^{-d/2} = t^{-d/2} (2π)^{-d/2}`
  already factored into `p₀(t, x - y)`. It satisfies `gamma2Coeff_partial_fraction`,
  `saddlePoint_duhamel_asymptotic`, and exact pole cancellation in `globalLimit_matches_exterior`.

### 3. Sign discrepancy in the Section 3 (Appendix) partial-fraction identity (`main.tex:865`, `arXiv:2106.13307v2`)

- **Printed formula**: In the Section 3 (Appendix) verification of pole cancellation at
  `θ = √(2λ₀)`, the partial-fraction decomposition of `(θ/√(2λ₀))^{(1-d)/2}` and `γ₂` prints a
  minus sign in `-(θ / √(2λ₀))^{(1-d)/2} / (√(2λ₀)(√(2λ₀) - θ)) + 2 / (θ² - 2λ₀)`.
- **Counterexample**: [`Papers.arxiv_2106_13307.misprintedAppendixFactor_ne_true`](Papers/arxiv_2106_13307/Validation.lean)
  evaluates the misprinted expression at `d = 1, λ₀ = 1/2, θ = 2` to `5 / 3` versus `-1 / 3` for
  the repaired expression, and
  [`Papers.arxiv_2106_13307.tendsto_trueAppendixFactor_and_diverges_misprinted`](Papers/arxiv_2106_13307/Validation.lean)
  proves that `|misprintedAppendixFactor d lam0 θ|` diverges to `+∞` as `θ → √(2λ₀)`, whereas the
  repaired factor `trueAppendixFactor d lam0 θ` converges to a finite limit.
- **Formalization**: [`Papers.arxiv_2106_13307.trueAppendixFactor`](Papers/arxiv_2106_13307/Validation.lean),
  [`Papers.arxiv_2106_13307.gamma2Coeff_partial_fraction`](Papers/arxiv_2106_13307/SaddlePointJacobian.lean), and
  [`Papers.arxiv_2106_13307.globalLimit_matches_exterior`](Papers/arxiv_2106_13307/GlobalConeMatching.lean) use the
  positive numerator sign `+(θ / √(2λ₀))^{(1-d)/2}`, yielding exact cancellation of the
  `1 / (θ - √(2λ₀))` pole across the transition boundary.

## Source & Attribution

- **Title**: *Global Limit Theorem for Parabolic Equations with a Potential*
- **Author(s)**: L. Koralov, B. Vainberg
- **Copyright**: Copyright © 2022 L. Koralov, B. Vainberg (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2106.13307> (`arXiv:2106.13307` / `arXiv:2106.13307v2`);
  DOI: <https://doi.org/10.1137/21m1429370>; published in *SIAM Journal on Mathematical
  Analysis* (2022).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: AI-generated Lean 4 formalization and companion
  documentation adapted from the source preprint (with three typographical repairs
  documented in [Formalization Notes](#formalization-notes)); no endorsement or affiliation by the original authors is
  implied.

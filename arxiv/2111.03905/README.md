# Geodesic Curves in Gaussian Random Field Manifolds (`arXiv:2111.03905v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexandre L. M. Levada, *Geodesic curves in Gaussian random field manifolds* (`arXiv:2111.03905v1`, `elsarticle-template.tex`).

## Formalization Notes

This note documents six statement discrepancies in the compiled LaTeX source (`elsarticle-template.tex`, lines 1–894, `arXiv:2111.03905v1`) of Alexandre L. M. Levada, *Geodesic curves in Gaussian random field manifolds*. Each discrepancy is verified against genuine carriers retaining all standing and local hypotheses via explicit counterexamples and amended theorems in `Papers/arxiv_2111_03905/ErrataCounterexamples.lean` and the companion modules, strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Fifth Natural Parameter `c₅` in Besag Pseudo-Likelihood (`elsarticle-template.tex:126, 132`)

- **Compiled statement**: In the exponential-family factorization of the pseudo-likelihood (Section 2.1, `elsarticle-template.tex:126, 132`), the fifth term is written as `- (β / (2 σ²)) ∑_i ∑_{j ∈ η_i} ∑_{k ∈ η_i} x_j x_k` and `c₅(θ) = -β / (2 σ²)`.
- **Note**: Expanding `(x_i - μ - β ∑_{j ∈ η_i} (x_j - μ))²` squares the factor `β` on the double-neighbor sum, yielding `c₅(θ) = -β² / (2 σ²)`.
- **Counterexamples**:
  - `Papers.arxiv_2111_03905.erratum_pseudoLikelihood_c5_ne`: `paperPseudoLikelihoodC5 θ ≠ gmrfNaturalParam Δ θ 4` whenever `σ² ≠ 0`, `β ≠ 0`, and `β ≠ 1`.
  - `Papers.arxiv_2111_03905.erratum_pseudoLikelihood_zmod5_counterexample`: on the periodic `5 × 5` torus `ZMod 5 × ZMod 5` with second-order neighborhood `latticeNbr2 5 5` (`Δ = 8`), `θ = (0, 1, 2) ∈ gmrfParamOpen 8`, and `x ≡ 1`, `log (gmrfPseudoLikelihood ...)` differs from the compiled five-parameter dot product using `paperNaturalParam`.
- **Amended formalization**: `Papers.arxiv_2111_03905.gmrfNaturalParam` (`c₅ = -β² / (2 σ²)`), `log_gmrfPseudoLikelihood_eq_dotProduct`, `gmrfPseudoLikelihood_eq_exp`, and `gmrfPseudoLikelihood_zmod5_eq_exp`.

### 2. Factor `1 / 4` on `β⁴` in `g₂₂` and Propagated Partial Derivatives (`elsarticle-template.tex:294, 381, 491, 502`)

- **Compiled statement**: The `β⁴` term in `g₂₂` omits the factor `1 / 4` from `1 / (4 σ⁸)` (`elsarticle-template.tex:294` writes `+ β⁴ ∑ ...` and `\ref{eq:g22}` at line 381 writes `+ 3 β⁴ ‖Σ_p⁻ ⊗ Σ_p⁻‖₊`). This propagates into `∂_{σ²} g₂₂` (`elsarticle-template.tex:491`, `+ 3 β⁴`) and `∂_β g₂₂` (`elsarticle-template.tex:502`, `+ 12 β³`).
- **Note**: Isserlis' theorem applied to `E[(x_i - μ - β ∑_j (x_j - μ))⁴] / (4 σ⁸)` produces `(3 / (4 σ⁸)) β⁴ (∑_{j,k} σ_{jk})² = (3 / 4) (β⁴ / σ⁸) ‖Σ_p⁻ ⊗ Σ_p⁻‖₊`, giving `(3 / 4) β⁴` in `g₂₂` and `∂_{σ²} g₂₂`, and `3 β³` in `∂_β g₂₂`.
- **Counterexamples**: Verified on the non-diagonal `Fin 8` Schur witness (`witnessRho`, `witnessSigmaM`, `witnessTheta`):
  - `Papers.arxiv_2111_03905.erratum_fisher22_counterexample` (disproving `paperFisher22` against the exact score-variance integral `∫ (∂_{σ²} log p)²`).
  - `Papers.arxiv_2111_03905.erratum_dSigma2_fisher22_counterexample` (disproving `paperDSigma2Fisher22` against `HasDerivAt` of `gmrfFisher22` in `σ²`).
  - `Papers.arxiv_2111_03905.erratum_dBeta_fisher22_counterexample` (disproving `paperDBetaFisher22` against `HasDerivAt` of `gmrfFisher22` in `β`).
- **Amended formalization**: `gmrfFisher22`, `fisherIntegralMatrix_eq_gmrfFisherMatrix`, `gmrfFisher22_kronecker`, `gmrfFisher22_eq_sum`, `dSigma2_gmrfFisher22`, `dBeta_gmrfFisher22`, `hasDerivAt_gmrfFisher22_var`, and `hasDerivAt_gmrfFisher22_beta`.

### 3. Spurious Factor `β` in `∂_β g₃₃` (`elsarticle-template.tex:504`)

- **Compiled statement**: Line 504 writes `∂_{θ₃} g₃₃ = -(1 / σ⁴) (6 β ‖ρ ⊗ Σ_p⁻‖₊ - 6 β ‖Σ_p⁻ ⊗ Σ_p⁻‖₊)`.
- **Note**: Differentiating `g₃₃ = ‖Σ_p⁻‖₊ / σ² + (2 ‖ρ ⊗ ρ‖₊ - 6 β ‖ρ ⊗ Σ_p⁻‖₊ + 3 β² ‖Σ_p⁻ ⊗ Σ_p⁻‖₊) / σ⁴` with respect to `β` removes `β` from the linear term, yielding `-(1 / σ⁴) (6 ‖ρ ⊗ Σ_p⁻‖₊ - 6 β ‖Σ_p⁻ ⊗ Σ_p⁻‖₊)`.
- **Counterexample**: `Papers.arxiv_2111_03905.erratum_dBeta_fisher33_counterexample` proves on `(witnessRho, witnessSigmaM, witnessTheta)` that `paperDBetaFisher33` cannot be the `β`-derivative of `gmrfFisher33`.
- **Amended formalization**: `dBeta_gmrfFisher33`, `dBeta_gmrfFisher33_kronecker`, and `hasDerivAt_gmrfFisher33_beta`.

### 4. Curve Energy, Unsquared Length–Energy Inequality, and Constant-Speed Characterization (`elsarticle-template.tex:436, 442–443`)

- **Compiled statement**: Line 436 writes `E(γ) = (1 / 2) ∫_a^b √(g(γ'(t), γ'(t))) dt`; line 442 writes `L(γ) ≤ 2 (b - a) E(γ)`; and line 443 states equality holds iff `γ` is parametrized by arc length (unit speed), glossed as constant speed.
- **Note**: Riemannian energy integrates the squared speed `(1 / 2) ∫_a^b g(γ'(t), γ'(t)) dt` (`TauCeti.Manifold.energy`); omitting the square collapses `E_paper(γ) = L(γ) / 2`. Cauchy–Schwarz yields `L(γ)² ≤ 2 (b - a) E(γ)`, and equality holds iff `γ` has constant speed (not necessarily unit speed `1`).
- **Counterexamples**:
  - `Papers.arxiv_2111_03905.paperCurveEnergy_eq_half_pathELength`: proves `paperCurveEnergy I γ a b = (1 / 2) * (pathELength I γ a b).toReal` on any Riemannian manifold.
  - `Papers.arxiv_2111_03905.erratum_paperCurveEnergy_length_counterexample`: refutes `L(γ) ≤ 2 (b - a) E_paper(γ)` on `EuclideanSpace ℝ (Fin 3)` for `γ(t) = (t, 1, 0)` on `[0, 1/2]`.
  - `Papers.arxiv_2111_03905.erratum_trueEnergy_unsquared_length_counterexample`: refutes the unsquared `L(γ) ≤ 2 (b - a) E(γ)` even using true `TauCeti.Manifold.energy` on `γ(t) = (t / 2, 1, 0)` on `[0, 1]`.
  - `Papers.arxiv_2111_03905.erratum_const_speed_not_unit_speed_equality`: exhibits `γ(t) = (2t, 1, 0)` on `[0, 2]` with constant speed `2 ≠ 1` attaining equality `L(γ)² = 2 (b - a) E(γ)`.
- **Amended formalization**: `riemannian_pathELength_sq_le_two_mul_energy`, `riemannian_pathELength_sq_eq_iff_const_speed`, `riemannian_unit_speed_length_energy`, and `exists_const_speed_reparametrization_Icc` in `LengthEnergy.lean`.

### 5. Sign discrepancy in the Expanded Geodesic ODE System (`elsarticle-template.tex:458–460`)

- **Compiled statement**: While line 450 gives the standard equation `θ_k'' + ∑_{ij} Γ_{ij}^k θ_i' θ_j' = 0`, lines 458–460 write `θ_k''(t) - ∑_{ij} Γ_{ij}^k θ_i'(t) θ_j'(t) = 0`.
- **Note**: Moving the Christoffel quadratic term to the right-hand side reverses its sign (`θ_k'' = - ∑_{ij} Γ_{ij}^k θ_i' θ_j'`, as written later at lines 580–582), so the minus sign on the left-hand side at lines 458–460 is inconsistent with both line 450 and lines 580–582.
- **Counterexample**: `Papers.arxiv_2111_03905.erratum_geodesic_ode_sign_counterexample` shows that along the true GMRF geodesic `γ(t) = (0, exp(t), 0)` at `t = 0` inside `gmrfSchurDomain` (with `ρ = 0`, non-diagonal `witnessSigmaM`), `γ` satisfies `θ_k'' + ∑ Γ θ_i' θ_j' = 0` for all `k`, whereas `paperGeodesicSignResidual ... 1 = 2 ≠ 0`.
- **Amended formalization**: `isGeodesicCurveOn_gmrf_iff_ode`, `isGeodesicCurveOn_gmrf_iff_firstOrder`, and `expGeodesicGmrfCurve_isGeodesicCurveOn` in `GeodesicManifold.lean`. (Additionally, Section 4 lines 754–765 discuss numerical bifurcation under time reversal, whereas exact Riemannian geodesics satisfy exact time-reversal symmetry `isGeodesicCurveOn_gmrf_timeReversal` when the terminal velocity is negated to `-γ'(a + b - t)`.)

### 6. RK4 Velocity-Stage Arguments and Euclidean Discrete Arc Length in Algorithm 1 (`elsarticle-template.tex:619–647, 725`)

- **Compiled statement**: In Algorithm 1 (``, `elsarticle-template.tex:619–647`), lines 619, 626, and 633 set `δ = [k_r, l_r, m_r]` (the position increments) and evaluate intermediate stages at `α + 0.5 δ` / `α + δ` while freezing `Γ_1, Γ_2, Γ_3` at the initial point `θ`; lines 634–639 also overwrite `[k_2, l_2, m_2, x_2, y_2, z_2]` instead of computing stage-4 increments `[k_3, l_3, m_3, x_3, y_3, z_3]`; and line 647 (along with the discrete approximation at line 725) sums Euclidean tangent norms `‖α(t)‖ h` / `‖γ'(i)‖ h`.
- **Note**: Standard coupled 4th-order Runge–Kutta for `γ' = α, α' = accel(γ, α)` passes the velocity increment `[x_r, y_r, z_r]` into `α`, passes the position increment `[k_r, l_r, m_r]` into `γ` (re-evaluating `Γ(γ)` at each stage), uses distinct stage-4 accumulators `[k_3, ..., z_3]`, and measures Riemannian arc length via the Fisher metric norm `√(g(γ_k)(α_k, α_k)) h` (over grid indices `k = 0, ..., n`).
- **Counterexamples**:
  - `Papers.arxiv_2111_03905.erratum_alg1_stage2_ne_rk4Stage2`: at `witnessTheta` with `α₀ = (0, 1, 0)` and `h = 1`, `paperAlg1Stage2` differs from `rk4Stage2 (secondOrderVF ...)` (`accel` has nonzero components `60122 / 69901` and `-275 / 69901`).
  - `Papers.arxiv_2111_03905.erratum_euclidean_length_ne_riemannian`: at `witnessTheta` with `α₀ = (1, 0, 0)` and `n = 0, [a, b] = [0, 1]`, `paperEuclideanDiscreteLength` gives `1`, whereas the true Riemannian metric length `rk4DiscreteRiemannLength` gives `√(69 / 320) ≠ 1`.
- **Amended formalization**: `secondOrderVF`, `rk4Stage1_secondOrderVF`..`rk4Stage4_secondOrderVF`, `gmrfGeodesicVF`, `gmrfDiscreteRiemannLength`, `tendsto_gmrfBilinearRiemannSum_integral`, and `tendsto_gmrfBilinearChordSum_integral` in `DiscreteArcLength.lean` and `RungeKuttaGeodesic.lean`.

## Source & Attribution

- **Title**: *Geodesic curves in Gaussian random field manifolds*
- **Author(s)**: Alexandre L. M. Levada
- **Copyright**: Copyright © 2021 Alexandre L. M. Levada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03905 (`arXiv:2111.03905v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes the mathematical content of Sections 2, 3, and 4 of `elsarticle-template.tex` (compiled lines 1–894): the local conditional GMRF density, Besag pseudo-likelihood curved exponential-family factorization, `β = 0` Gaussian degeneration, 2D lattice neighborhood systems (`Δ = 4, 8, 12`), score derivatives and Fisher metric tensor components (`g₁₁, g₂₂, g₂₃, g₃₃`) in coordinate-sum and Kronecker tensorial form, the `9 × 9` patch covariance block decomposition (Figure 3 / `matriz_covariancia.pdf`) and Schur-complement positive-definiteness and coercivity, local GMRF differential entropy, the `3 × 3` inverse metric tensor and metric partial derivatives, all 27 Christoffel symbols, the Riemannian length–energy inequality and constant-speed characterization, the smooth Fisher manifold `GmrfManifold` (`TauCeti.WithMetric`) with Levi-Civita geodesic ODE / 6D first-order equivalence and exact time-reversal symmetry, uniform-grid RK4 discretization and metric arc-length convergence, non-vacuity on non-diagonal `Fin 8` covariance witnesses, and genuine-carrier counterexamples plus amended formulations for six statement discrepancies in the compiled source (see `## Formalization Notes`).
- **Out-of-scope numerical experiments**: Empirical MCMC sampling, diagonal regularization (`+ λ I` with `λ = 0.01`), Table 1 numerical distance measurements, trajectory plots (`Figures 5–7`), and Section 5 concluding commentary carry no mathematical theorem claims to formalize.

## Module Architecture

- `Papers/arxiv_2111_03905.lean`: Umbrella export module for `Papers.arxiv_2111_03905`.
- `Papers/arxiv_2111_03905/Defs.lean`: Parameter vector `θ = (μ, σ², β)`, open domains (`gmrfParamOpen`, `gmrfSchurDomain`), block patch covariance decomposition (`patchCenterVar`, `patchCrossCov`, `patchNbrCov`, `patchCovMatrix`), entry sums (`vecEntrySum`, `matEntrySum`), local conditional GMRF density, Besag pseudo-likelihood, natural parameters, sufficient statistics, Fisher matrix entries, and entropy formulas.
- `Papers/arxiv_2111_03905/PseudoLikelihood.lean`: Normalized Gaussian local conditional density (`ProbabilityTheory.gaussianPDFReal`), exact five-parameter log-pseudo-likelihood factorization (`log_gmrfPseudoLikelihood_eq_dotProduct`, `gmrfPseudoLikelihood_eq_exp`), `β = 0` Gaussian reduction, lattice neighborhoods on `ℤ × ℤ` and `ZMod M × ZMod N` (`Δ = 4, 8, 12`), and `ZMod 5 × ZMod 5` instantiation (`gmrfPseudoLikelihood_zmod5_eq_exp`).
- `Papers/arxiv_2111_03905/FisherTensor.lean`: Pointwise log-density and density score derivatives (`gmrfScoreMu`, `gmrfScoreVar`, `gmrfScoreBeta`), Gaussian score integrability, zero expected scores, exact score-product Fisher integrals (`fisherIntegralMatrix_eq_gmrfFisherMatrix`) via `PaperLib.Probability.Moments.Isserlis`, and Kronecker / summation forms (`gmrfFisher*_kronecker`, `gmrfFisher*_eq_sum`).
- `Papers/arxiv_2111_03905/SchurEntropy.lean`: Fig. 3 equivalence `patchCenterEquiv : Unit ⊕ Fin 8 ≃ Fin 9`, Schur-complement positive-definiteness (`patchCovMatrix_posDef_iff`, `gmrfSchurDomain_iff_patchCovMatrix_posDef`), Fisher SPD and coercivity (`gmrfFisherMatrix_posDef`, `isCoercive_gmrfFisherBilin`), GMRF differential entropy (`integral_neg_log_gmrfLocalDensity`, `gaussianEntropy_eq_diffEntropy`), and explicit non-diagonal `Fin 8` witnesses (`witnessSigmaM`, `witnessRho`, `witnessTheta`).
- `Papers/arxiv_2111_03905/ChristoffelFormulas.lean`: `3 × 3` inverse Fisher metric (`gmrfInvFisherMatrix`, `gmrfFisherMatrix_inv`), coordinate partial derivatives (`dSigma2_gmrfFisher*`, `dBeta_gmrfFisher*`, `hasDerivAt_gmrfFisherMatrix_coord`), all 27 Christoffel symbols (13 zero, 14 nonzero / 10 distinct), symmetric matrices `gmrfChristoffelMatrix`, and quadratic acceleration `gmrfGeodesicAccel_eq_quad`.
- `Papers/arxiv_2111_03905/LengthEnergy.lean`: Interval Cauchy–Schwarz inequality, Riemannian length vs. energy `L(γ)² ≤ 2 (b - a) E(γ)` (`riemannian_pathELength_sq_le_two_mul_energy`), exact constant-speed equality characterization (`riemannian_pathELength_sq_eq_iff_const_speed`), unit-speed reparametrization (`exists_const_speed_reparametrization_Icc`), and energy minimization (`riemannian_energy_min_implies_const_speed`).
- `Papers/arxiv_2111_03905/DiscreteArcLength.lean`: Uniform grid Riemann/chord sums (`riemannLeftSum`, `euclideanChordSum`, `bilinearChordSum`, `bilinearRiemannSum`), integral convergence theorems, and general second-order ODE RK4 infrastructure (`secondOrderVF`, `rk4Stage1_secondOrderVF`..`rk4Stage4_secondOrderVF`, `rk4DiscreteRiemannLength`).
- `Papers/arxiv_2111_03905/GeodesicManifold.lean`: Smooth Fisher manifold `GmrfManifold` (`TauCeti.WithMetric (gmrfRiemannianMetric ...)`), chart metric and Levi-Civita Christoffel identification (`leviCivita_christoffelSymbol_gmrf_eq`), second-order and 6D first-order geodesic ODE equivalences (`isGeodesicCurveOn_gmrf_iff_ode`, `isGeodesicCurveOn_gmrf_iff_firstOrder`), constant Fisher speed and `L² = 2 (b - a) E`, exact time-reversal symmetry (`isGeodesicCurveOn_gmrf_timeReversal`), and analytical non-constant witness `expGeodesicGmrfCurve` (`L = 1 / √2`, `E = 1 / 4`).
- `Papers/arxiv_2111_03905/RungeKuttaGeodesic.lean`: Coupled 6D vector field `gmrfGeodesicVF`, unpacked RK4 geodesic step (`rk4Step_gmrfGeodesicVF`), Fisher metric discrete arc length `gmrfDiscreteRiemannLength`, convergence along `C¹` curves in `gmrfSchurDomain`, and non-vacuity witness evaluations.
- `Papers/arxiv_2111_03905/ErrataCounterexamples.lean`: Genuine-carrier disproofs and comparison to amended theorems for all six compiled-source discrepancies documented in `## Formalization Notes`.

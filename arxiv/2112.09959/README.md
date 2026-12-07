# Mean-Covariance Robust Risk Measurement (`arXiv:2112.09959v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Viet Anh Nguyen, Soroosh Shafiee, Damir Filipović, and Daniel Kuhn**,
*"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`; originally submitted
December 2021, v3 updated October 2, 2025).

All mathematical definitions, theorems, propositions, lemmas, corollaries, and edge-case
counterexamples across Sections 1–5 and Appendices A–E are formalized in the namespace
`Papers.arxiv_2112_09959` and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records thirteen formalization notes, edge-case hypothesis adjustments, and
design refinements identified during the Lean 4 formalization of **Viet Anh Nguyen, Soroosh
Shafiee, Damir Filipović, and Daniel Kuhn**, *"Mean-Covariance Robust Risk Measurement"*
(`arXiv:2112.09959v3`). Items 1–9 are accompanied by constructive machine-checked counterexample
witnesses together with the corresponding sharp amended theorems; Items 10–13 record exact
structural refinements in the Mahalanobis pushforward geometry, `L²(Q)` risk-measure domain,
non-degeneracy / Dirac proof-step scope (`covMatrix Q₀ ≠ 0`), and `ℝ`-valued finiteness and
integrability guards.

---

### 1. Definition 6 (`def:element`) & Theorem 3 (`theorem:gelbrich:amb`) — Closure under PSD Affine Compositions

- **Source location**: Section 2, Definition 6 (`arxiv.tex:337–343`), and Section 3.1, Theorem 3
  (`arxiv.tex:461–466`).
- **Observation**: Definition 6 defines the generated set as single-step pushforwards
  `{P_hat ∘ (A ξ + b)⁻¹ : A ∈ S_+^n, b ∈ ℝ^n}` and asserts that it satisfies Definition 1
  (`IsStructuralAmbiguitySet`, closure under positive semidefinite affine pushforwards). Because
  the product `A₂ A₁` of two symmetric positive semidefinite matrices in dimension `n ≥ 2` need
  not be symmetric positive semidefinite, single-step pushforwards are not closed under
  iteration for a general non-Gaussian nominal law `P_hat`. Under the iterated closure
  `generatedStructuralSet P_hat` (smallest `IsStructuralAmbiguitySet` containing `P_hat`),
  Theorem 3 (`W_ρ(P_hat) = G_ρ(μHat, SHat)`) can fail as a strict inclusion `W_ρ ⊂ G_ρ` for
  non-Gaussian nominal laws even when `SHat ≻ 0`. Conversely, Theorem 3 holds verbatim for the
  single-step family `generatedPreStructuralSet P_hat`, and holds for `generatedStructuralSet P_hat`
  as well when `P_hat` is Gaussian with `SHat ≻ 0` (where single-step and iterated closures
  coincide).
- **Counterexample witnesses**:
  `Papers.arxiv_2112_09959.errata1_generatedPreStructuralSet_not_structural_fin2`,
  `Papers.arxiv_2112_09959.errata1b_generatedStructuralSet_wasserstein_strict_subset_gelbrich`
  (`ErrataWitnessesStructural.lean`).
- **Amended theorems**:
  `Papers.arxiv_2112_09959.isStructuralAmbiguitySet_generatedStructuralSet`,
  `Papers.arxiv_2112_09959.generatedPreStructuralSet_eq_gaussianAmbiguitySet`,
  `Papers.arxiv_2112_09959.wassersteinAmbiguitySet_eq_gelbrichAmbiguitySet_of_posDef`,
  `Papers.arxiv_2112_09959.wassersteinAmbiguitySet_eq_gelbrichAmbiguitySet_generatedStructural_of_gaussian`
  (`AmbiguitySets.lean`, `WassersteinEquivalence.lean`, `RiskMeasureFamilies.lean`).

### 2. Theorem 4 Proof (`theorem:finite-sample`) — Missing Square Root in Schmitt Matrix Perturbation Bound

- **Source location**: Section 3.2, Theorem 4 (`arxiv.tex:482–495`), and Appendix B
  (`arxiv.tex:1668–1672`).
- **Observation**: Applying Schmitt's matrix square-root Lipschitz bound to `SHat^(1/2) - S^(1/2)`
  yields factor `1 / √(λ_min(S))` (equivalently `1 / (√(λ_min(SHat)) + √(λ_min(S)))`), whereas
  the displayed derivation in Appendix B omits the square root on `λ_min(S)` and writes
  `1 / λ_min(S)`. Even for `n = 1`, `A = 0 ⪰ 0` and `B = [4] ≻ 0` give
  `‖A^(1/2) - B^(1/2)‖_F = 2 > 1 = (1/4) ‖A - B‖_F`.
- **Counterexample witness**:
  `Papers.arxiv_2112_09959.errata2_schmitt_bound_without_sqrt_false`
  (`ErrataWitnessesStructural.lean`).
- **Amended theorems**:
  `Papers.arxiv_2112_09959.frobenius_sqrt_sub_sqrt_le`,
  `Papers.arxiv_2112_09959.finite_sample_gelbrich`
  (`SubGaussianFiniteSample.lean`).

### 3. Lemma 5 (`lemma:sample-mean`) — Whitening Variance-Proxy Constant `σ / √(λ_min(S))` vs `σ / √‖S‖`

- **Source location**: Appendix B, Lemma 5 (`arxiv.tex:1701–1725`).
- **Observation**: In the proof of Lemma 5, whitening `ξ̃ = S^(-1/2)(ξ - μ)` scales directions by
  `S^(-1/2)`, whose operator norm is `‖S^(-1/2)‖ = 1 / √(λ_min(S))` rather than `1 / √‖S‖`.
  When `λ_min(S) ≪ ‖S‖`, no constant `C ≤ σ / √‖S‖` can satisfy the claimed concentration bound.
- **Counterexample witness**:
  `Papers.arxiv_2112_09959.errata3_lemma5_proxy_bound_false`
  (`ErrataWitnessesConcentration.lean`).
- **Amended theorems**:
  `Papers.arxiv_2112_09959.sample_mean_concentration_explicit`,
  `Papers.arxiv_2112_09959.sample_mean_concentration`
  (`SampleMeanConcentration.lean`).

### 4. Lemma 6 (`lemma:sample-cov`) — Mean-Dependent Cross Term in Uncentered Sample Second Moment

- **Source location**: Appendix B, Lemma 6 (`arxiv.tex:1741–1761`), and Corollary 2
  (`arxiv.tex:507–518`).
- **Observation**: Under Definition 10 (`definition:sub-Gaussian`, which bounds centered MGFs
  `E_P[exp(⟪z, ξ - μ⟫)] ≤ exp(‖z‖² σ² / 2)`), `MHat_N - M = Σ̃_N + μ (μHat_N - μ)ᵀ + (μHat_N - μ) μᵀ`
  contains a linear cross term of scale `‖μ‖ · σ / √N`. Consequently, the uncentered sample
  second-moment concentration radius cannot be independent of `‖μ‖` across arbitrary translations
  of a fixed sub-Gaussian law. The paper's `‖μ‖`-free radius holds verbatim for the centered
  second-moment deviation, and holds in general once the `2 ‖μ‖` cross-term contribution is
  included.
- **Counterexample witness**:
  `Papers.arxiv_2112_09959.errata4_lemma6_uncentered_bound_false_large_mu`
  (`ErrataWitnessesConcentration.lean`).
- **Amended theorems**:
  `Papers.arxiv_2112_09959.centered_sample_second_moment_concentration`,
  `Papers.arxiv_2112_09959.sample_second_moment_concentration`,
  `Papers.arxiv_2112_09959.empirical_gelbrich_concentration`
  (`StatisticalGuarantees.lean`).

### 5. Corollary 3 — Convexity of `G_ρ(μHat, SHat)` Requires Convexity of the Structural Set `S`

- **Source location**: Section 3.3, Corollary 3 (`arxiv.tex:548–552`).
- **Observation**: Because `G_ρ(μHat, SHat)` is the intersection of `S` with the pre-image of the
  convex set `V_ρ(μHat, SHat)` under the linear map `Q ↦ (E_Q[ξ], E_Q[ξ ξᵀ])`, `G_ρ(μHat, SHat)`
  is convex whenever `S` is convex (e.g., `S = M2 n`), whereas for non-convex structural
  ambiguity sets `S` (such as symmetric, symmetric linear unimodal, or Gaussian families) convex
  combinations of two elements of `G_ρ(μHat, SHat)` can leave `S`.
- **Counterexample witness**:
  `Papers.arxiv_2112_09959.errata5_gelbrichAmbiguitySet_not_convex_of_nonconvex_S`
  (`ErrataWitnessesRisk.lean`).
- **Formalized statement**:
  `Papers.arxiv_2112_09959.convex_gelbrichAmbiguitySet_of_convex`
  (`MomentBallGeometry.lean`).

### 6. Corollary 4 (`corol:1/N`) — Coercivity Threshold and Domain Convexity for Portfolio Uniqueness

- **Source location**: Section 4.2, Corollary 4 (`arxiv.tex:671–676`), and Appendix C
  (`arxiv.tex:1965–1972`).
- **Observation**: On an unbounded closed convex subset `Ω ⊆ {w : ∑_i w_i = 1}` when
  `ρ ≤ ‖μHat‖ / √(1 + α²)`, the linear drift `-⟪μHat, w⟫` can dominate the norm penalty
  `ρ √(1 + α²) ‖w‖` so that no minimizer exists; and on a closed non-convex `Ω` containing
  `(1/n) e` (which Corollary 4 allows), minimizers at finite `ρ` need not be unique, although
  every family of minimizers still converges to `(1/n) e` as `ρ → +∞`.
- **Counterexample witnesses**:
  `Papers.arxiv_2112_09959.errata6a_cor4_unbounded_omega_unbounded_below`,
  `Papers.arxiv_2112_09959.errata6b_cor4_nonconvex_omega_nonunique`
  (`ErrataWitnessesRisk.lean`).
- **Amended theorems**:
  `Papers.arxiv_2112_09959.exists_minimizer_portfolioLinearGelbrichObj`,
  `Papers.arxiv_2112_09959.existsUnique_minimizer_portfolioLinearGelbrichObj`,
  `Papers.arxiv_2112_09959.tendsto_minimizer_equalWeight`,
  `Papers.arxiv_2112_09959.tendsto_minimizer_gelbrichRisk_equalWeight`
  (`LinearRiskReduction.lean`).

### 7. Proposition 7 (iii) (`proposition:VaR`) — Symmetric Linear Unimodal VaR Coefficient on `(0, 1/2]`

- **Source location**: Section 4.3, Proposition 7 (iii) (`arxiv.tex:704–713, 710`) and Appendix C
  (`arxiv.tex:2014–2016`).
- **Observation**: Proposition 7 (iii) (`arxiv.tex:710`) states `α = 2 / (3 √(2 β))` for
  `β < 1/2` and `α = 0` for `β ≥ 1/2` by citing the general unimodal Gauss–Vysochanskii–Petunin
  bound. Under central symmetry (`IsSymmetricLinearUnimodal`), the extremal mixture of symmetric
  uniform distributions tightens the sharp standard risk coefficient to the continuous piecewise
  formula:
  `α = 2 / (3 √(2 β))` for `β ∈ (0, 1/6]`,
  `α = √3 (1 - 2 β)` for `β ∈ (1/6, 1/2)`, and
  `α = 0` for `β ≥ 1/2`
  (matching at `β = 1/6` with `α = 2 / √3` and vanishing at `β = 1/2`). At `β = 1/4`, the sharp
  coefficient is `√3 / 2`, and every standardized symmetric linear unimodal law satisfies
  `VaR_{1/4} ≤ √(6/7) < 2 / (3 √(1/2))`.
- **Counterexample witness**:
  `Papers.arxiv_2112_09959.errata7_prop7_iii_symmetricUnimodal_var_gap`
  (`ErrataWitnessesRisk.lean`).
- **Amended theorems**:
  `Papers.arxiv_2112_09959.intrinsicStandardRiskCoeff_var_symmetricLinearUnimodal`,
  `Papers.arxiv_2112_09959.standardRiskCoeff_var_symmetricLinearUnimodal`
  (`QuantileRiskCoeffs.lean`).

### 8. Theorems 7–10 (`theorem:poly-var`, `theorem:poly-cvar`, `theorem:quad-var`, `theorem:quad-cvar`) — Non-Negativity `w ≥ 0` and Slater Radius `ρ > 0`

- **Source location**: Section 5.1, Theorems 7 and 8 (`arxiv.tex:903–929`, Appendix D
  `arxiv.tex:2184`), and Section 5.2, Theorems 9 and 10 (`arxiv.tex:947–971`).
- **Observation**: For `ℓ(ξ) = -wᵀ max(A ξ + a, B ξ + b)` (`sect:polyhedralVaR`), concavity of `ℓ`
  and feasibility of the dual constraint `0 ≤ ζ ≤ w` (`arxiv.tex:912, 2184`) require componentwise
  non-negativity `w ≥ 0` (together with `ρ > 0` for strong conic Slater duality in Theorems 7 and
  9). When `w` has a negative entry, `0 ≤ ζ ≤ w` is empty and `ℓ` becomes convex rather than
  concave, so Gelbrich CVaR can strictly exceed Gelbrich VaR.
- **Counterexample witnesses**:
  `Papers.arxiv_2112_09959.errata8a_poly_var_negative_w_infeasible`,
  `Papers.arxiv_2112_09959.errata8b_poly_cvar_negative_w_gap`
  (`ErrataWitnessesRisk.lean`).
- **Amended theorems**:
  `Papers.arxiv_2112_09959.polyhedralGelbrichVaR_eq_sInf_sdp`,
  `Papers.arxiv_2112_09959.polyhedralGelbrichCVaR_eq_gelbrichVaR`
  (`PolyhedralGelbrichVaR.lean`), `Papers.arxiv_2112_09959.quadGelbrichVaR_eq_sInf_sdp`, and
  `Papers.arxiv_2112_09959.quadGelbrichCVaR_eq_gelbrichVaR` (`QuadraticGelbrichVaR.lean`).

### 9. Section 4.3 Prose (`eq:rep`) — Step Distortion Threshold `1_{[1 - β, 1]}` vs `1_{[β, 1]}` for `VaR_β`

- **Source location**: Section 4.3 (`arxiv.tex:793–799`).
- **Observation**: Under the representation `R_Q(ℓ(ξ)) = ∫_0^1 Q-VaR_{1 - τ}(ℓ(ξ)) dh(τ)`
  (`eq:rep`), the Dirac mass inducing `Q-VaR_β` must sit at `τ = 1 - β` (just as the CVaR
  distortion `max(τ - 1 + β, 0) / β` in the same sentence has kink at `1 - β`), so the step
  distortion for `Q-VaR_β` is `h(τ) = 1_{[1 - β, 1]}(τ)`, whereas `h(τ) = 1_{[β, 1]}(τ)` induces
  `Q-VaR_{1 - β}` whenever `β ≠ 1/2`.
- **Counterexample witness**:
  `Papers.arxiv_2112_09959.errata9_var_distortion_step_threshold`
  (`ErrataWitnessesRisk.lean`).
- **Formalized statement**:
  `Papers.arxiv_2112_09959.distortionRiskFamily_var`
  (`DistortionRiskMeasures.lean`).

### 10. Section 4.4 (`sec:extension`) — Mahalanobis–Wasserstein `H`-PSD Affine Pushforward

- **Source location**: Section 4.4 (`arxiv.tex:807–825`).
- **Observation**: Where `arxiv.tex:817` remarks that Theorems 1 and 2 extend verbatim to the
  Mahalanobis–Wasserstein distance `W_{2,H}` and Mahalanobis–Gelbrich distance `G_H` for `H ≻ 0`,
  the affine pushforward map `ξ ↦ B ξ + b` achieving tightness in Theorem 2
  (`W_{2,H}(Q₁, Q₂) = G_H((μ₁, S₁), (μ₂, S₂))`) must be `H`-self-adjoint positive semidefinite
  in the Mahalanobis inner product — equivalently `B = L⁻¹ A L` for `L = H^(1/2)` and Euclidean
  `A ∈ S_+^n` — rather than Euclidean positive semidefinite `A ∈ S_+^n`, reducing to `A ∈ S_+^n`
  when `H = I`.
- **Formalized statement**:
  `Papers.arxiv_2112_09959.mahalanobisWassersteinDist2_eq_of_posDef`
  (`MahalanobisGelbrichRisk.lean`).

### 11. Definition 12 (`def:risk:measure`) — `L²(Q)` Domain for `ℝ`-Valued Risk Measure Axioms

- **Source location**: Section 4.1, Definition 12 (`arxiv.tex:598–607`).
- **Observation**: On any atomless probability distribution `Q` (such as a non-degenerate Gaussian),
  no `ℝ`-valued functional can satisfy translation invariance and monotonicity across all
  unrestricted Borel measurable functions `ℓ : ℝ^n → ℝ` (since unbounded measurable losses exist).
  Because `Q ∈ M2 n` carries finite second moments (`MemLp id 2 Q`), the formalization quantifies
  the `ℝ`-valued properties `IsTranslationInvariantRisk Q Rq`, `IsPosHomogeneousRisk Q Rq`,
  `IsMonotoneRisk Q Rq`, `IsConvexRisk Q Rq`, and `IsCoherentRisk Q Rq` over `MemLp ℓ 2 Q`
  (`ℓ ∈ L²(Q)`), which contains all linear portfolio losses `ξ ↦ -⟪w, ξ⟫` and allows faithful,
  non-vacuous instantiation of Theorem 5, Proposition 5, and coherence across
  `expectationRiskFamily`, `cvarRiskFamily`, `varRiskFamily`, `meanStdRiskFamily`,
  `spectralRiskFamily`, `kusuokaRiskFamily`, and Lipschitz `distortionRiskFamily`.
- **Formalized statements**:
  `Papers.arxiv_2112_09959.IsCoherentRisk`,
  `Papers.arxiv_2112_09959.isCoherentRisk_expectationRiskFamily` (`RiskMeasureFamilies.lean`),
  `Papers.arxiv_2112_09959.isCoherentRisk_cvarRiskFamily` (`QuantileRiskCoeffs.lean`),
  `Papers.arxiv_2112_09959.isCoherentRisk_spectralRiskFamily`,
  `Papers.arxiv_2112_09959.isCoherentRisk_kusuokaRiskFamily` (`SpectralRiskCoeffs.lean`),
  `Papers.arxiv_2112_09959.isTranslationInvariantRisk_distortionRiskFamily_of_lipschitz`
  (`DistortionRiskMeasures.lean`).

### 12. Propositions 4, 5, 6, 9 & Theorem 5 — Non-Degeneracy `covMatrix Q₀ ≠ 0` and Dirac Proof-Step Scope

- **Source location**: Section 4.1–4.3, Proposition 4 (`proposition:alpha`), Theorem 5
  (`theorem:meanstd`), Proposition 5 (`prop:alpha:positive`, `arxiv.tex:652–655`, Appendix C
  `arxiv.tex:1953–1962`), Proposition 6 (`prop:WC`), and Proposition 9 (`proposition:meanstd`).
- **Observation**: Proposition 5 assumes a law-invariant family of coherent risk measures on all of
  `M2 n` (`∀ Q ∈ M2 n, IsCoherentRisk Q (R Q)`) together with a symmetric distribution `Q₀ ∈ S`. In
  the proof (`arxiv.tex:1954`), `Q₀` is pushed forward by a positive semidefinite affine map to
  realize mean `μ` and covariance `S₀`, which implicitly requires `Q₀` to have non-degenerate
  covariance (`TauCeti.covMatrix Q₀ ≠ 0`, or `.PosDef` for arbitrary `S₀ ⪰ 0`). When `S = {δ_c}`
  consists solely of Dirac masses (`covMatrix Q₀ = 0`), `S` is structural and contains symmetric
  distributions (`δ_0`), yet `structuredChebyshevSet S 0 1 = ∅` (so the supremum is empty, `-∞`
  mathematically and `0` in Lean via `Real.sSup ∅ = 0`). Requiring `(TauCeti.covMatrix Q₀).PosDef`
  (or `TauCeti.covMatrix Q₀ ≠ 0` under stability / for `intrinsicStandardRiskCoeff`) guarantees
  nonemptiness of the Chebyshev slice and enables `StandardRiskStability.lean` to strictly
  generalize Proposition 5 from `M2 n`-wide coherence to coherence on `S` alone
  (`∀ Q ∈ S, IsCoherentRisk Q (R Q)`). The same non-degeneracy hypothesis
  `∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0` (encoding `α > -∞` and nonempty standardized Chebyshev
  slices) is explicitly recorded in **Proposition 4** (`standardRiskCoeff_eq_intrinsic`,
  `standardRiskCoeff_indep`), **Theorem 5** (`worstCaseRisk_linear_gelbrich`, via `hQ₀`),
  **Proposition 6** (`worstCaseMoments_linear_gelbrich`), and **Proposition 9**
  (`standardRiskCoeff_meanStd`).
- **Witness**:
  `Papers.arxiv_2112_09959.note12_prop5_dirac_empty_chebyshev`
  (`ErrataWitnessesRisk.lean`).
- **Formalized theorems**:
  `Papers.arxiv_2112_09959.standardRiskCoeff_nonneg_of_coherent`,
  `Papers.arxiv_2112_09959.standardRiskCoeff_nonneg_of_coherent_of_stable`,
  `Papers.arxiv_2112_09959.intrinsicStandardRiskCoeff_nonneg_of_coherent`
  (`StandardRiskStability.lean`),
  `Papers.arxiv_2112_09959.standardRiskCoeff_eq_intrinsic`,
  `Papers.arxiv_2112_09959.worstCaseRisk_linear_gelbrich`,
  `Papers.arxiv_2112_09959.worstCaseMoments_linear_gelbrich`,
  `Papers.arxiv_2112_09959.standardRiskCoeff_meanStd`.

### 13. Proposition 5, Theorem 6, Proposition 11, and Proposition 12 — `ℝ`-Valued Finiteness and Integrability Guards

- **Source location**: Section 4.1, Proposition 5 (`prop:alpha:positive`), Section 5.1, Theorem 6
  (`theorem:WC-exp`), and Section 4.3, Propositions 11 (`proposition:coherent`) and 12
  (`proposition:distortion`).
- **Observation**: Because Lean's Bochner integral, `Real.sInf`, and `Real.sSup` are `ℝ`-valued
  (returning `0` on non-integrable functions or empty/unbounded sets rather than `±∞`), the
  formalizations of Proposition 5, Theorem 6, Proposition 11, and Proposition 12 make explicit the
  standard finiteness and integrability preconditions that are implicit in extended-real notation:
  - **Proposition 5** (`Papers.arxiv_2112_09959.standardRiskCoeff_nonneg_of_coherent`,
    `Papers.arxiv_2112_09959.standardRiskCoeff_nonneg_of_coherent_of_stable`,
    `Papers.arxiv_2112_09959.intrinsicStandardRiskCoeff_nonneg_of_coherent`,
    `StandardRiskStability.lean`): includes the `BddAbove` finiteness guard ensuring the
    standardized risk supremum is finite (`< +∞`) rather than collapsing via `Real.sSup` default
    `0` (discharged explicitly for CVaR in `standardRiskCoeff_nonneg_cvar_of_structural`).
  - **Theorem 6** (`Papers.arxiv_2112_09959.worstCaseExpectation_gelbrich_eq_sInf_sdp`,
    `NonlinearExpectation.lean`): includes the integrability guard `hInt` for the loss function
    `ℓ` over `G_ρ(μHat, SHat)` and the quadratic-majorant dual nonemptiness guard `hY_ne`
    (ruling out super-quadratic losses where the SDP dual feasible set is empty and the worst-case
    expectation is `+∞`).
  - **Proposition 11** (`Papers.arxiv_2112_09959.intrinsicStandardRiskCoeff_kusuoka_M2`,
    `Papers.arxiv_2112_09959.standardRiskCoeff_kusuoka_M2`, `SpectralRiskCoeffs.lean`): includes
    the nonemptiness guard `hΨ_ne` and uniform `L²(0, 1)`-boundedness guard `hΨ_bdd` on the
    generating family of risk spectra `Ψ`, ensuring the supremum `√(sup_{ψ ∈ Ψ} ∫_0^1 ψ² - 1)`
    is non-vacuous and finite.
  - **Proposition 12** (`Papers.arxiv_2112_09959.intrinsicStandardRiskCoeff_distortion_M2`,
    `Papers.arxiv_2112_09959.standardRiskCoeff_distortion_M2`, `DistortionRiskCoeffs.lean`):
    includes the `ℝ`-valued square-integrability guard `hCvx_sq` for the derivative `h'_cvx` of
    the convex envelope on `(0, 1)`, ensuring `√(∫_0^1 (h'_cvx)² - 1)` is finite.

## Source & Attribution

- **Title**: *Mean-Covariance Robust Risk Measurement*
- **Author(s)**: Viet Anh Nguyen, Soroosh Shafiee, Damir Filipović, Daniel Kuhn
- **Copyright**: Copyright © 2021 Viet Anh Nguyen, Soroosh Shafiee, Damir Filipović, Daniel Kuhn
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09959 (`arXiv:2112.09959v3`; arXiv q-fin.PM, 2021; v3
  updated 2025-10-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic foundation**: Verified under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero custom axioms.
- **Canonical mathematical carriers**: Borel probability measures with finite second moments on
  `EuclideanSpace ℝ (Fin n)` (`MeasureTheory.MemLp id 2`), covariance matrices
  `TauCeti.covMatrix`, 2-Wasserstein distances `TauCeti.wassersteinEDist 2`, continuous functional
  calculus matrix square roots `CFC.sqrt`, Value-at-Risk `ProbabilityTheory.rvValueAtRisk`,
  Conditional Value-at-Risk `ProbabilityTheory.rvExpectedShortfall`, spectral risk measures
  `ProbabilityTheory.spectralRiskMeasure`, Lebesgue–Stieltjes measures `StieltjesFunction.measure`,
  and convex envelopes `Convex.convexEnvelopeOf`.
- **Empirical section note**: Section 6 (*Numerical Results*, `arxiv.tex:1022–1217`) reports
  synthetic 20-asset Gaussian portfolio simulations (§6.1, `arxiv.tex:1060–1115`) and
  rolling-window index-tracking experiments on `DowJones`, `FF49Industries`, and `FTSE100`
  (§6.2, `arxiv.tex:1121–1210`), and contains no formal mathematical statements.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `AmbiguitySets.lean` | Sections 1–2, 3.1, 4.4, Lemma 1 (`lemma:Gelbrich-SDP`): structural ambiguity sets (`M2`, symmetric, unimodal, elliptical), Gelbrich, Wasserstein, and Mahalanobis ambiguity sets |
| `WassersteinEquivalence.lean` | Section 3.1, Appendix B: Theorem 1 (`theorem:gelbrich`), Lemma 4 (`lemma:affine-coupling`), Theorem 2 (`theorem:Wasserstein=Gelbrich`), Proposition 1 (`prop:gelbrich-projection`), Theorem 3 (`theorem:gelbrich:amb`), Corollary 1 (`cor:gelbrich-risk`) |
| `MomentBallGeometry.lean` | Section 3.3: Proposition 2 (`prop:compact:U`), Proposition 3 (`prop:compact:V`), Corollary 3 (`convex_gelbrichAmbiguitySet_of_convex`), two-layer decompositions (`eq:two-layer-a`, `eq:two-layer-b`) |
| `SupportFunctionBasic.lean` | Appendix A.1: block-PSD complements, compactness/attainment for `U_ρ` and `V_ρ`, spectral resolvent identities |
| `SupportFunctionBlocks.lean` | Appendix A.1: block-matrix trace lower bounds and primal-dual certificate lemmas for `U_ρ` and `V_ρ` |
| `SupportFunctionU.lean` | Appendix A.1: Proposition 13 (`proposition:support:U`) and Lemma 2 (`lemma:extremal:support:U`) for `supportFunU` |
| `SupportFunctions.lean` | Appendix A.1: Proposition 14 (`proposition:support:V`) and Lemma 3 (`lemma:extremal:support:V`) for `supportFunV` |
| `SubGaussianFiniteSample.lean` | Section 3.2, Appendix B: Definition 10 (`definition:sub-Gaussian`), Schmitt `1/√λ_min` perturbation bound, Theorem 4 (`theorem:finite-sample`) |
| `SampleMeanConcentration.lean` | Section 3.2, Appendix B: empirical estimators and Lemma 5 (`lemma:sample-mean`, repaired) |
| `StatisticalGuarantees.lean` | Section 3.2, Appendix B: Lemma 6 (`lemma:sample-cov`, centered and general uncentered forms) and Corollary 2 (`corollary:finite-sample:SAA`) |
| `RiskMeasureFamilies.lean` | Section 4.1: Definitions 11–14 (`def:law-invariant`, `def:risk:measure`, `def:alpha`, `def:stable`) on `L²(Q)`, expectation coherence, and Gaussian/symmetric/`M2` stability |
| `UnimodalSymmStability.lean` | Section 4.1: stability of symmetric linear unimodal ambiguity sets and Remark 1 (`remark:construction`) quantile-coupled law-invariant extension |
| `StandardRiskStability.lean` | Sections 4.1–4.2, Appendix C: Proposition 4 (`proposition:alpha`), Chebyshev linear risk evaluation, Proposition 5 (`prop:alpha:positive`) |
| `LinearRiskBasic.lean` | Section 4.2, Appendix C: worst-case mean/covariance formulas `(μ*, S*)`, Cauchy–Schwarz moment bounds, Markowitz–Gelbrich objective |
| `LinearRiskReduction.lean` | Section 4.2, Appendix C: Theorem 5 (`theorem:meanstd`), Corollary 4 (`corol:1/N`, repaired), Proposition 6 (`prop:WC`) |
| `QuantileRiskCoeffs.lean` | Section 4.3, Appendix C: `L²(Q)` axioms, CVaR coherence, Proposition 7 (`proposition:VaR`, Parts (i)–(iv), with exact Part (iii) symmetric linear unimodal formula), and Theorem 5 VaR instantiation |
| `CVaRMeanStdRiskCoeffs.lean` | Section 4.3, Appendix C: Proposition 8 (`proposition:CVaR`, Parts (i)–(iv)), Proposition 9 (`proposition:meanstd`), Proposition 5 & Theorem 5 CVaR/mean-std instantiations |
| `SpectralRiskCoeffs.lean` | Section 4.3, Appendix C: Definitions 15–16 (`def:spectral-risk-measure`), `L²(Q)` spectral/Kusuoka coherence, Propositions 10–11 (`proposition:spectral`, `proposition:coherent`), and Theorem 5 instantiations |
| `DistortionRiskMeasures.lean` | Section 4.3: Definition 17 (`def:distortion-risk-measure`), Lebesgue–Stieltjes representation (`eq:rep`), `L²(Q)` Lipschitz distortion axioms, expectation/VaR/CVaR specializations |
| `DistortionRiskCoeffs.lean` | Section 4.3, Appendix C: convex-envelope machinery and Proposition 12 (`proposition:distortion`) |
| `MahalanobisGelbrichRisk.lean` | Section 4.4 (`sec:extension`): Mahalanobis–Gelbrich / Wasserstein bounds, `H`-PSD tightness, and linear portfolio Gelbrich risk |
| `NonlinearExpectationTools.lean` | Section 5.1, Appendix D: conic representability, Slater duality, recession/homogenization lemmas for Theorem 6 |
| `NonlinearExpectation.lean` | Section 5.1, Appendix D: Theorem 6 (`theorem:WC-exp`) semidefinite program for worst-case expectations |
| `WorstCaseProbability.lean` | Appendix D: Corollary 5 (`corollary:WC-prob`) SDP reformulation for worst-case probabilities and VaR reductions |
| `PolyhedralGelbrichVaR.lean` | Section 5.1, Appendix D: Theorem 7 (`theorem:poly-var`, repaired) and Theorem 8 (`theorem:poly-cvar`, repaired) |
| `QuadraticGelbrichVaR.lean` | Section 5.2, Appendix D: Theorem 9 (`theorem:quad-var`, repaired) and Theorem 10 (`theorem:quad-cvar`) |
| `PiecewiseQuadTrackingRisk.lean` | Section 5.3, Appendix D: Corollary 6 (`corollary:WC-pq`) and Theorem 11 (`theorem:tracking`, `p = 1` and `p = 2`) |
| `MeanVarianceRisk.lean` | Appendix E (`sect:mean:var`): Theorem 12 (`theorem:meanvar`, SOCP reformulation) and Proposition 15 (`prop:WC:meanvar`) |
| `ErrataWitnessesStructural.lean` | Constructive counterexample witnesses for Formalization Notes 1–2 (`Definition 6` composition and un-square-rooted Schmitt bound) |
| `ErrataWitnessesConcentration.lean` | Constructive counterexample witnesses for Formalization Notes 3–4 (Lemma 5 whitening proxy and uncentered Lemma 6 large-mean regime) |
| `ErrataWitnessesRisk.lean` | Constructive witnesses for Formalization Notes 5–9 and Note 12 (Corollary 3, Corollary 4, Proposition 7(iii), Theorems 7–8, VaR step distortion, and Proposition 5 Dirac empty-Chebyshev slice) |

## Source Correspondence Summary

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Definitions 1–6 (`def:structural`–`def:element`) | `IsStructuralAmbiguitySet`, `M2`, `IsSymmetricDist`, `IsLinearUnimodal`, `IsLogConcaveDist`, `IsEllipticalDist`, `generatedPreStructuralSet`, `generatedStructuralSet` |
| Definitions 7–9 (`def:Gelbrich`, `def:gelbrich-hull`, `definition:wasserstein`) | `gelbrichDist`, `gelbrichAmbiguitySet`, `wassersteinDist2`, `wassersteinAmbiguitySet` |
| Theorems 1–3, Proposition 1, Corollary 1, Lemma 4 | `gelbrichDist_le_wassersteinDist2`, `wassersteinDist2_affine_posSemidef_eq`, `image_moments_wassersteinAmbiguitySet_eq_of_posDef`, `wassersteinAmbiguitySet_eq_gelbrichAmbiguitySet_of_posDef`, `wassersteinAmbiguitySet_eq_gelbrichAmbiguitySet_generatedStructural_of_gaussian`, `worstCaseRisk_wasserstein_eq_gelbrich`, `wassersteinDist2_linear_posSemidef_eq` |
| Definition 10, Theorem 4, Corollary 2, Lemmas 5–6 | `IsSubGaussianDist`, `finite_sample_gelbrich`, `empirical_gelbrich_concentration`, `sample_mean_concentration`, `sample_second_moment_concentration` |
| Propositions 2–3, Corollary 3 | `convex_meanCovBall`, `isCompact_meanCovBall`, `isCompact_secondMomentBall`, `convex_secondMomentBall`, `convex_gelbrichAmbiguitySet_of_convex` |
| Definitions 11–14, Remark 1, Propositions 4–6, Theorem 5, Corollary 4 | `IsLawInvariantFamily`, `IsCoherentRisk`, `standardRiskCoeff`, `IsStableAmbiguitySet`, `isLawInvariantFamily_lawInvariantExtensionFromAtomless`, `standardRiskCoeff_eq_intrinsic`, `standardRiskCoeff_nonneg_of_coherent`, `worstCaseRisk_linear_gelbrich`, `worstCaseRisk_linear_wasserstein_generated`, `worstCaseRisk_linear_wasserstein_generatedStructural`, `existsUnique_minimizer_portfolioLinearGelbrichObj`, `tendsto_minimizer_gelbrichRisk_equalWeight`, `worstCaseMoments_linear_gelbrich` |
| Definitions 15–17, Propositions 7–12, Section 4.4 | `intrinsicStandardRiskCoeff_var_*`, `intrinsicStandardRiskCoeff_cvar_*`, `intrinsicStandardRiskCoeff_meanStd`, `spectralRiskFamily`, `kusuokaRiskFamily`, `intrinsicStandardRiskCoeff_spectral_M2`, `intrinsicStandardRiskCoeff_kusuoka_M2`, `isCoherentRisk_cvarRiskFamily`, `isCoherentRisk_spectralRiskFamily`, `isCoherentRisk_kusuokaRiskFamily`, `worstCaseRisk_linear_gelbrich_cvar_M2`, `worstCaseRisk_linear_gelbrich_spectral_M2`, `worstCaseRisk_linear_gelbrich_kusuoka_M2`, `distortionRiskFamily`, `intrinsicStandardRiskCoeff_distortion_M2`, `worstCaseRisk_linear_mahalanobisGelbrich` |
| Theorems 6–11, Corollaries 5–6 | `worstCaseExpectation_gelbrich_eq_sInf_sdp`, `worstCaseProb_gelbrich_eq_sInf_sdp`, `polyhedralGelbrichVaR_eq_sInf_sdp`, `polyhedralGelbrichCVaR_eq_gelbrichVaR`, `quadGelbrichVaR_eq_sInf_sdp`, `quadGelbrichCVaR_eq_gelbrichVaR`, `piecewiseQuadExpectation_gelbrich_eq_sInf_sdp`, `trackingErrorL1_gelbrich_eq_sInf_sdp`, `trackingErrorL2_gelbrich_eq_sInf_sdp` |
| Lemma 1, Propositions 13–14, Lemmas 2–3 | `gelbrichDistSq_eq_sInf_sdp`, `supportFunU_eq_sInf`, `existsUnique_maximizer_supportFunU`, `supportFunV_eq_sInf`, `existsUnique_maximizer_supportFunV` |
| Theorem 12, Proposition 15 | `worstCaseRisk_meanVariance_gelbrich_eq_socp`, `worstCaseRisk_meanVariance_wasserstein_eq_socp`, `worstCaseMoments_meanVariance_gelbrich_of_structural`, `worstCaseMoments_meanVariance_gelbrich_M2` |

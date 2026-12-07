# Convergence Analysis and Implicit Regularization of Feedback Alignment for Deep Linear Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2110.10815v1` inside `namespace Papers.arxiv_2110_10815`.

## Formalization Notes

The notes below record four minor statement discrepancies encountered while formalizing
`arXiv:2110.10815v1` (*Convergence Analysis and Implicit Regularization of Feedback Alignment for
Deep Linear Networks*, Manuela Girotti, Ioannis Mitliagkas, and Gauthier Gidel, 2021), together
with compiling counterexamples on genuine carriers and the corresponding sharp amended statements
in `namespace Papers.arxiv_2110_10815`.

### 1. Covariance Whitening Exponent in `\eqref{FAsystem}` (`scalar.tex:59–65`, `highdim.tex:41`, `arXiv:2110.10815v1`)

- **Source location**: `scalar.tex`, lines 59–65
  (``), and the analogous substitution in
  `highdim.tex`, line 41 (`arXiv:2110.10815v1`).
- **Note**: Starting from the SVD-transformed dynamics
  `W̃₁' = D (Λ_xy - W̃₂ W̃₁ Λ_xx)` and `W̃₂' = (Λ_xy - W̃₂ W̃₁ Λ_xx) W̃₁ᵀ` (`scalar.tex:51–52`),
  `scalar.tex:59` defines `W₁' := W̃₁ Λ_xx^{-1/2}`, `W₂' := Λ_xx^{-1/2} W̃₂`, and
  `D' := D Λ_xx^{-1/2}`, and states in `\eqref{FAsystem}` (`scalar.tex:63–65`) that `(W₁', W₂')`
  satisfies the whitened system `W₁'' = D' (Λ_xx^{1/2} Λ_xy Λ_xx^{-1/2} - W₂' W₁')` and
  `W₂'' = (Λ_xx^{1/2} Λ_xy Λ_xx^{-1/2} - W₂' W₁') W₁'ᵀ`. Because `W̃₁ = W₁' Λ_xx^{1/2}` and
  `W̃₂ = Λ_xx^{1/2} W₂'`, the quadratic term `W̃₂ W̃₁ Λ_xx` carries an uncancelled factor of `Λ_xx²`
  rather than reducing to `W₂' W₁'` whenever `Λ_xx ≠ I`.
- **Counterexample**: `Papers.arxiv_2110_10815.fAsystem_whitening_exponent_counterexample`
  (`Papers/arxiv_2110_10815/MatrixDynamics.lean`) constructs a `1 × 1` Dirac empirical distribution
  with finite second moments, positive-definite `Σ_xx = Λ_xx = [4]`, `Σ_xy = Λ_xy = [1]`, `D = [1]`,
  and stationary solution `W̃₁(t) = [1]`, `W̃₂(t) = [1/4]`, for which `(W₁', W₂')` under the `-1/2`
  exponent fails to satisfy `\eqref{FAsystem}`.
- **Amended statements**: On rectangular-diagonal trajectories (`scalar.tex:76–86`,
  `highdim.tex:43–54`), rescaling with `+1/2` exponents `θ₁^i = √σ_i θ̃₁^i`, `θ₂^i = √σ_i θ̃₂^i`,
  `d'^i = √σ_i d^i` (and for `L ≥ 2` layers, rescaling the first and last layers by `√σ_i` with
  `d'_0 = √σ_i d_0`, `d'_ℓ = d_ℓ / √σ_i` for intermediate hidden layers, and top-layer constant
  `1`) reduces the anisotropic diagonal dynamics to the exact isotropic scalar FA systems
  `\eqref{FAflow}` and `\eqref{eq84}`, proven in
  `Papers.arxiv_2110_10815.twoLayer_diag_decoupling` and
  `Papers.arxiv_2110_10815.multiLayer_diag_decoupling`
  (`Papers/arxiv_2110_10815/MatrixDynamics.lean`).

### 2. Critical-Time Midpoint Displays in Appendix C (`app_impl_reg.tex:54–55,93`, `arXiv:2110.10815v1`)

- **Source location**: Appendix C (``),
  `app_impl_reg.tex`, lines 54–55 (upper branch
  `θ₁(0) = r₂ + e^{-δ}`) and line 93 (lower branch `θ₁(0) = r₂ - e^{-δ}`) (`arXiv:2110.10815v1`).
- **Note**: Main-text Theorem 7 (``, `impl_reg.tex:41`) states only
  that at the critical rescaled time `t = T = 2 / ((r₃ - r₂)(r₂ - r₁))`, the limit `α^i` satisfies
  `α^i ∈ (r₂^i, r₃^i)`, which holds without modification. In Appendix C, however, the displayed
  formulas in `app_impl_reg.tex:54–55` and `app_impl_reg.tex:93` omit the `θ₁(δ T)` logarithmic
  terms on the right-hand side of `\eqref{r3-theta1}` when passing to the limit `δ → +∞`, yielding
  closed-form expressions `α` and `α̃` that can lie strictly outside `(r₂, r₃)` and `(r₁, r₂)`,
  respectively.
- **Counterexamples**:
  - `Papers.arxiv_2110_10815.app_midpoint_upper_formula_counterexample`
    (`Papers/arxiv_2110_10815/ImplicitRegularization.lean`): for `d = 1/2`, `K = -7`, `λ = 6`
    (`Δ > 0`, cubic roots `r₁ = -2 < r₂ = -1 < r₃ = 3`), the formula in `app_impl_reg.tex:54–55`
    evaluates to `-2221 / 625 < -1 = r₂`, so `θ₁(δ T) ∈ (-1, 3)` does not converge to it.
  - `Papers.arxiv_2110_10815.app_midpoint_lower_formula_counterexample`
    (`Papers/arxiv_2110_10815/ImplicitRegularization.lean`): for `d = 1/2`, `K = -21`, `λ = 20`
    (`Δ > 0`, cubic roots `r₁ = -4 < r₂ = -1 < r₃ = 5`), the formula in `app_impl_reg.tex:93`
    evaluates strictly above `r₂ = -1`, so `θ₁(δ T) ∈ (-4, -1)` does not converge to it.
- **Amended statements**: `Papers.arxiv_2110_10815.fa_implicit_anti_regularization` and
  `Papers.arxiv_2110_10815.fa_implicit_anti_regularization_lower`
  (`Papers/arxiv_2110_10815/ImplicitRegularization.lean`) prove that `θ₁(δ T)` converges as
  `δ → +∞` to the unique solutions `faMidpointUpper r₁ r₂ r₃ ∈ (r₂, r₃)` and
  `faMidpointLower r₁ r₂ r₃ ∈ (r₁, r₂)` of the exact three-logarithm balance equation, establishing
  main-text Theorem 7 in full.

### 3. Prefactor `3 λ` Paired with the Linearized Rate in 2-Layer Midpoint FA (`discrete.tex:66–76`, `arXiv:2110.10815v1`)

- **Source location**: `discrete.tex`, lines 66–76
  (``, `arXiv:2110.10815v1`).
- **Note**: Appendix D.1 Theorem `` (`app_discreteFAconv.tex:69–79`)
  proves the global bound `|y_t x_t - λ| ≤ 3 λ (1 - (η / 2)(2 d λ)^{2/3})^t` for all `t ≥ 0` and
  all `0 < η < 2 / (3 (2 d λ)^{2/3})`, which holds verbatim. Main-text ``
  (`discrete.tex:71`) retains the explicit prefactor `3 λ` while writing the faster asymptotic
  contraction factor `1 - (3 η / 2)(2 d λ)^{2/3}`. As `η` approaches `2 / (3 (2 d λ)^{2/3})`, the
  factor `1 - (3 η / 2)(2 d λ)^{2/3}` tends to `0` whereas `|y_1 x_1 - λ|` stays positive, so the
  fixed prefactor `3 λ` cannot hold uniformly at `t = 1` with the faster base.
- **Counterexample**: `Papers.arxiv_2110_10815.conv_discreteFA_prefactor_counterexample`
  (`Papers/arxiv_2110_10815/DiscreteMidpoint.lean`) verifies that for `d = 1`, `λ = 1/2`,
  `η = 3/5 < 2/3`, and `t = 1`, `3 λ (1 - (3 η / 2)(2 d λ)^{2/3})^1 = 3 / 20 < 973 / 2000 = |y_1 x_1 - λ|`.
- **Amended statements**: `Papers.arxiv_2110_10815.conv_discreteFA_global` proves the global
  `3 λ` bound with contraction factor `1 - (η / 2)(2 d λ)^{2/3}` (``),
  and `Papers.arxiv_2110_10815.conv_discreteFA_asymptotic_rate` proves existence of `C > 0`
  achieving the sharper linearized contraction factor `1 - (3 η / 2)(2 d λ)^{2/3}` for all `t ≥ 0`
  (`Papers/arxiv_2110_10815/DiscreteMidpoint.lean`).

### 4. Step-Size Dependence of `C_λ` at the Linearized Rate in `L`-Layer Midpoint FA (`discrete.tex:88–94`, `app_discreteFAconv.tex:155–171`, `arXiv:2110.10815v1`)

- **Source location**: `discrete.tex`, lines 88–94
  (``), and the unlabelled `L`-layer theorem in Appendix D.1,
  `app_discreteFAconv.tex`, lines 155–171 (containing equation
  `` at line 162; `arXiv:2110.10815v1`).
- **Note**: Both statements assert the existence of a constant `C_λ > 0` depending on `λ`
  (and independent of `η`, e.g. `(2^L - 1) λ` in `app_discreteFAconv.tex:212`) such that
  `|∏_ℓ θ_ℓ^{(t)} - λ| ≤ C_λ (1 - η d_1 (2^L - 1) (𝔎 λ^{2^L - 2})^{1/(2^L - 1)})^t` for all
  `0 < η < 1 / (d_1 (2^L - 1) (𝔎 λ^{2^L - 2})^{1/(2^L - 1)})`. Sending `η` toward that upper step
  bound drives the geometric factor arbitrarily close to `0` while either `|∏_ℓ θ_ℓ^{(1)} - λ|` or
  `|∏_ℓ θ_ℓ^{(2)} - λ|` stays bounded away from `0`, so the prefactor for the linearized rate must
  depend on `η`, whereas the `η`-independent prefactor `(2^L - 1) λ` holds globally with rate
  `1 - η d_1 (𝔎 λ^{2^L - 2})^{1/(2^L - 1)}`.
- **Counterexamples**: `Papers.arxiv_2110_10815.conv_discreteFA_multiL_no_eta_uniform_const`
  refutes any `η`-independent prefactor `C_λ > 0` for every `L ≥ 2`, `d_ℓ > 0`, `λ > 0`, and
  candidate constant `K_cand > 0` at `t ∈ {1, 2}`, and
  `Papers.arxiv_2110_10815.conv_discreteFA_multiL_counterexample` gives the concrete `L = 3`
  instance `d = (1, 4)`, `λ = 1`, `η = 1/8`, `t = 1` (`7 / 8 < 2097151 / 2097152`)
  (`Papers/arxiv_2110_10815/DiscreteMidpoint.lean`).
- **Amended statements**: `Papers.arxiv_2110_10815.conv_discreteFA_multiL_global` proves the
  global `(2^L - 1) λ` bound with contraction factor `1 - η d_1 (𝔎 λ^{2^L - 2})^{1/(2^L - 1)}`,
  and `Papers.arxiv_2110_10815.conv_discreteFA_multiL_asymptotic_rate` proves for each admissible
  `η` the existence of `C > 0` achieving the linearized contraction factor
  `1 - η d_1 (2^L - 1) (𝔎 λ^{2^L - 2})^{1/(2^L - 1)}` for all `t ≥ 0`
  (`Papers/arxiv_2110_10815/DiscreteMidpoint.lean`).

## Source & Attribution

- **Title**: *Convergence Analysis and Implicit Regularization of Feedback Alignment for Deep Linear Networks*
- **Author(s)**: Manuela Girotti, Ioannis Mitliagkas, Gauthier Gidel
- **Copyright**: Copyright © 2021 Manuela Girotti, Ioannis Mitliagkas, Gauthier Gidel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.10815 (`arXiv:2110.10815v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2110.10815v1` (latest non-withdrawn version).
- **Coverage**: Formalizes all mathematical definitions, propositions, intermediate lemmas, remarks, and theorems across Sections 1–5 and Appendices A–D of `arXiv:2110.10815v1` (`intro.tex`, `scalar.tex`, `highdim.tex`, `impl_reg.tex`, `discrete.tex`, `app_discreteProp.tex`, `app_FAconv_scalar.tex`, `app_FAconv_scalarK.tex`, `app_FAconv_Prop.tex`, `app_FAconv_layers.tex`, `app_impl_reg.tex`, `app_discreteFAconv.tex`, `app_discreteFAconv2.tex`). Section 6 (`numerics.tex`) and Appendix E (`app_experiment.tex`) describe numerical ODE plots and synthetic linear-autoencoder simulations and contain no mathematical theorems or propositions. Four minor statement discrepancies in `arXiv:2110.10815v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Mapping

| Source section (`arXiv:2110.10815v1`) | Lean module | Key formalized declarations (`namespace Papers.arxiv_2110_10815`) |
|:--- |:--- |:--- |
| §1–§5 shared carriers (`intro.tex`, `scalar.tex`, `highdim.tex`, `discrete.tex`) | `Papers/arxiv_2110_10815/Defs.lean` | `SamplePair`, `sigmaXX`, `sigmaXY`, `twoLayerPredict`, `mseLossTwoLayer`, `faSampleDrift₁`, `faSampleDrift₂`, `prefixMatrix`, `suffixMatrix`, `netMatrix`, `multiLayerPredict`, `mseLossMulti`, `faSampleDriftMulti`, `rectDiag`, `hasMatrixDerivWithinAt`, `isScalarFASol`, `faIntegrationConst`, `faDiscriminant`, `isMultiLayerFASol`, `layerInitCoeff`, `layerProdConst`, `eulerFASeq`, `midpointFASeqTwo`, `midpointFASeqMulti` |
| §2.0, §3.0, App. A.1 & B.1 (`scalar.tex:1–86`, `highdim.tex:1–55`, `app_discreteProp.tex`, `app_FAconv_Prop.tex`) | `Papers/arxiv_2110_10815/MatrixDynamics.lean` | `hasFiniteSecondMoments`, `mseLossTwoLayer_hasDerivAt_W₁`, `mseLossTwoLayer_hasDerivAt_W₂`, `prop_fa_dyn`, `twoLayer_svd_change_of_vars`, `fAsystem_whitening_exponent_counterexample`, `twoLayer_diag_decoupling_isotropic`, `twoLayer_diag_decoupling`, `prefixMatrix_mul_suffixMatrix`, `mseLossMulti_hasDerivAt`, `prop_fa_dyn_multi`, `multiLayer_svd_change_of_vars`, `multiLayer_diag_decoupling_isotropic`, `multiLayer_diag_decoupling` |
| §2.1, App. A.2 & A.3 (`scalar.tex:90–203`, `app_FAconv_scalar.tex`, `app_FAconv_scalarK.tex`) | `Papers/arxiv_2110_10815/ScalarConvergence.lean` | `scalarFA_conservation`, `exists_unique_scalarFASol`, `scalarFASol`, `prop_t1_monotone`, `scalarFA_implicit_eq_zeroK`, `fa_conv_scalar`, `fa_conv_scalar_sharp`, `scalarFA_zero_signal_explicit`, `prop_t1_k_monotone`, `scalarFA_implicit_eq_posDisc`, `scalarFA_posDisc_exp_rate`, `scalarFA_discriminant_zero_monotone`, `volume_discriminant_zero_eq_zero`, `fa_conv_general`, `scalarFA_nonvacuity_fig1a` |
| §3, App. B.2 (`highdim.tex:58–73`, `app_FAconv_layers.tex`) | `Papers/arxiv_2110_10815/DeepLinearConvergence.lean` | `multiLayerFA_power_law_reduction`, `multiLayerFA_of_reduced_sol`, `multiLayerRoot`, `multiLayerFA_unique_on_Ici`, `multiLayer_theta1_monotone`, `fa_conv_multiLayer_detailed`, `fa_conv_Llayers`, `fa_conv_Llayers_fig4_witness` |
| §3, App. B.1 (`highdim.tex:25–70`, `app_FAconv_Prop.tex`) | `Papers/arxiv_2110_10815/MatrixConvergence.lean` | `multiLayer_matrix_fa_conv_isotropic`, `multiLayer_matrix_fa_conv`, `multiLayer_matrix_fa_empirical_witness` |
| §4, App. C (`impl_reg.tex`, `app_impl_reg.tex`) | `Papers/arxiv_2110_10815/ImplicitRegularization.lean` | `exists_cubic_three_roots_of_posDisc`, `faTransitionTime`, `faMidpointUpper`, `faMidpointLower`, `fa_implicit_anti_regularization`, `fa_implicit_anti_regularization_lower`, `faTransitionTime_strictMono_lam`, `app_midpoint_upper_formula_counterexample`, `app_midpoint_lower_formula_counterexample`, `faVanishingTime`, `fa_vanishing_time_spec`, `fa_vanishing_time_asymptotics`, `fa_vanishing_time_strictAnti_lam`, `fa_anti_vs_regularization_ordering`, `implicit_reg_fig2_witness` |
| §5.2, App. D.1 (`discrete.tex:32–99`, `app_discreteFAconv.tex`) | `Papers/arxiv_2110_10815/DiscreteMidpoint.lean` | `midpointTwo_snd_eq_sq_div`, `midpointTwo_step_mapsTo_Icc`, `midpointTwo_seq_monotone_bounded`, `midpointTwo_one_step_exact`, `conv_discreteFA_prefactor_counterexample`, `conv_discreteFA_global`, `conv_discreteFA_asymptotic_rate`, `midpointMulti_layer_power_law`, `midpointMulti_seq_monotone_bounded`, `conv_discreteFA_multiL_no_eta_uniform_const`, `conv_discreteFA_multiL_counterexample`, `conv_discreteFA_multiL_global`, `conv_discreteFA_multiL_asymptotic_rate` |
| §5.1, App. D.2 (`discrete.tex:1–31`, `app_discreteFAconv2.tex`) | `Papers/arxiv_2110_10815/DiscreteEuler.lean` | `euler_yt_eq`, `euler_xt_step`, `euler_St_step`, `euler_aux_seq_monotone_conv`, `eulerDiagRoot`, `eulerRegion`, `isCompact_eulerRegion`, `convex_eulerRegion`, `euler_seq_mem_region`, `eulerFixedPt_limit_le_diagRoot`, `euler_lemma_ellt1`, `euler_lemma_ellt2`, `euler_lemma_ellt3`, `conv_discreteEulerFA_explicit`, `conv_discreteEulerFA`, `conv_discreteEulerFA_witness` |
| Umbrella export | `Papers/arxiv_2110_10815.lean` | Re-exports all eight modules above |

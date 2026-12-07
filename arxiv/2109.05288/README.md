# Coarse-Graining Entropy Production Scaling in Active Disordered Media

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all definitions, analytical derivations, scaling laws, and
discrepancy repairs from:

> Luca Cocconi, Guillaume Salbreux, and Gunnar Pruessner,
> *"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
> `arXiv:2109.05288v2`, Phys. Rev. E **105**, L042601 (2022).

## Source & Attribution

- **Title**: *Scaling of Entropy Production under Coarse Graining in Active Disordered Media*
- **Author(s)**: Luca Cocconi, Guillaume Salbreux, Gunnar Pruessner
- **Copyright**: Copyright © 2021 Luca Cocconi, Guillaume Salbreux, Gunnar Pruessner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05288 (`arXiv:2109.05288v2`); DOI: https://doi.org/10.1103/PhysRevE.105.L042601; arXiv cond-mat.stat-mech (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration lives inside `namespace Papers.arxiv_2109_05288` and compiles with zero
  `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **One-dimensional periodic ring (`d = 1`)**: Derrida's exact steady-state weight `r_n`, steady
  probability measure, and homogeneous net current `J`; Schnakenberg cycle-affinity identity
  `Ṡ_i = J A`; weak-disorder `O(ε³)` expansions for both microscopic entropy production and
  block coarse-grained `mesoEntropyPerState`; Hurst exponent scaling `N^{2H - 2}` and chi-squared
  distribution; and exact block-size `L`-independence of mean mesoscopic entropy production per
  mesostate (`K ≥ 3`).
- **Static Martin–Siggia–Rose path-integral formalism (Appendix A)**: discrete continuity and
  antisymmetric rate identities, summation by parts, Gaussian noise integration, Grassmann ghost
  algebra (`ExteriorAlgebra`) and nilpotency eliminations, 1D and `d`-dimensional discrete Fourier
  transforms on `ZMod N` and `Fin d → ZMod N`, upper critical dimension `d_c = 2`, correlated
  lattice noise covariance, exact tree-level diagrammatic current cancellations, and the
  continuum solenoidal spectral tensor `(4λ/V)(δ_{ab} - k_a k_b / ‖k‖²) ‖k‖^{-η}` (transversality,
  trace, and `k → 0` hyperuniformity for `η < 0` vs white-noise limit for `η = 0`).
- **Interface entropy scaling and UV-regularized correlation asymptotics (Appendices B–C)**:
  interface reduction of `mesoEntropyPerState` and its large-block equivalence
  `eq:scal_si_mes` (`(d N^d / (h L^{d-1})) σ²_J(L)`), exact `-1 < η < d` integrability domain of
  the normal-wavevector `k_x`-integral, exact closed-form evaluation of `C^R_{xx}(0, r; β)` via
  Pfaff-extended hypergeometric functions (`d ≥ 3`) and trigonometric formulas (`d = 2`), DLMF
  15.8.2 asymptotic remainder `A(d, η) r^{η - d} + O(r^{η - d - 1})`, exact Poisson kernel at
  `η = 1`, zero-mode spectral cancellation `eq:cancell_hypun` (`-1 < η ≤ 1`), strict positivity of
  the Class I dipole integral `-∫ ‖r‖ C^R_{xx}(0, r; β)` via Schwinger parameterization and
  Gaussian Fourier transforms, and Torquato's `(d - 1)`-ball overlap fraction `γ_m(L; r)` with
  its `O((r/L)³)` linear remainder.
- **Full five-regime scaling laws & trichotomy (`eq:var_hyunif`, `eq:main_res`)**:
  - **Class I (`-1 < η < 0`)**: `L^{2-d} Var(J; B_L)` converges to a strictly positive `β^η`-scaled
    perimeter limit; `mesoEntropyPerStateAsymp` scales as `L⁻¹` and tends to `0`.
  - **Class II (`η = 0`)**: `(L^{d-2} log(L/β))⁻¹ Var(J; B_L)` converges to a strictly positive
    `β`-independent logarithmic limit; `mesoEntropyPerStateAsymp` scales as `L⁻¹ log(L/β)` and
    tends to `0`.
  - **Class IIIa (`0 < η < 1`)**: `L^{2-d-η} Var(J; B_L)` converges to a strictly positive
    `β`-independent limit; `mesoEntropyPerStateAsymp` scales as `L^{η - 1}` and tends to `0`.
  - **Class IIIb (`η = 1`, marginal)**: `L^{1-d} Var(J; B_L)` converges to
    `v_{B_1} · interfaceSpectralDensityCoeff lam V 1 > 0` (driven by the positive zero-mode
    integral of the Poisson kernel); `mesoEntropyPerStateAsymp` converges to a finite nonzero
    constant.
  - **Class IIIc (`1 < η < d`)**: `L^{2-d-η} Var(J; B_L)` converges to a strictly positive
    `β`-independent limit; `mesoEntropyPerStateAsymp` grows as `L^{η - 1} → +∞` (genuinely
    non-equilibrium macroscopic scaling).
  - **Non-solenoidal white noise**: constant spectral density produces `L^{d-1}` area scaling.
- **Empirical plots vs schematic figures**: numerical simulation plots (`proper_hurst.pdf`,
  `proper_gff.pdf`, `comparison_symmetrised_rates.pdf`) reflect empirical Monte Carlo curves, while
  the geometric setups in `manuscript_figure.pdf` and `schematic_fluxes.pdf` are faithfully
  captured in the discrete ring/lattice definitions and `(d - 1)`-dimensional hyperplane interface
  geometry. Six mathematical statement discrepancies identified in `arXiv:2109.05288v2` are
  proved with explicit counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

- `Papers.arxiv_2109_05288.Defs` (`Defs.lean`): Markov coarse-grained entropy definitions, 1D
  ring and `d`-dimensional lattice operators, spectral tensor, regularized correlations, and
  Torquato overlap.
- `Papers.arxiv_2109_05288.Ring1D` (`Ring1D.lean`): 1D ring exact Derrida steady state,
  Schnakenberg formula, weak disorder, Hurst/chi-squared laws, 1D block coarse-graining
  invariance, and the `K = 2` two-block collapse repair.
- `Papers.arxiv_2109_05288.FieldTheory` (`FieldTheory.lean`): static MSR identities, Grassmann
  ghosts, lattice DFTs, `d_c = 2`, correlated Gaussian weights, spectral tensor properties, and
  Appendix A repairs.
- `Papers.arxiv_2109_05288.SpectralCorrelation` (`SpectralCorrelation.lean`): interface entropy
  expectation equivalence, `k_x`-integral domain repair, and `d = 2` / spherical Laplace
  reductions for `d ≥ 3`.
- `Papers.arxiv_2109_05288.TorquatoOverlap` (`TorquatoOverlap.lean`): ball overlap properties,
  variance convolution theorem, linear remainder estimate, and Torquato coefficient/domain repairs.
- `Papers.arxiv_2109_05288.RegularizedCorrelation` (`RegularizedCorrelation.lean`): Pfaff
  hypergeometric evaluation, asymptotic expansion, global bounds, and Appendix C.2 repairs.
- `Papers.arxiv_2109_05288.CorrelationZeroMode` (`CorrelationZeroMode.lean`): unified exact
  correlation, `η = 1` Poisson kernel, `L^1`/dipole integrability, zero-mode cancellation, and
  Class I dipole positivity.
- `Papers.arxiv_2109_05288.InterfaceVarianceBase` (`InterfaceVarianceBase.lean`): Euclidean ball
  scaling, Class I (`-1 < η < 0`), general `L^1` area scaling, Class IIIb (`η = 1`), and
  marginal `η = 1` scaling mechanism.
- `Papers.arxiv_2109_05288.InterfaceVarianceClassII` (`InterfaceVarianceClassII.lean`): radial
  exterior/annulus/ball integrals and Class II (`η = 0`) logarithmic scaling.
- `Papers.arxiv_2109_05288.InterfaceVariance` (`InterfaceVariance.lean`): Class IIIa
  (`0 < η < 1`), Class IIIc (`1 < η < d`), `β`-dependence repair, non-solenoidal white noise, and
  `eq:main_res` scaling + trichotomy.
- `Papers.arxiv_2109_05288.MainResults` (`MainResults.lean`): top-level summary theorems and
  concrete 1D and 3D joint non-vacuity realizations.
- `Papers.arxiv_2109_05288` (`Papers/arxiv_2109_05288.lean`): root module exporting the full
  formalization.

## Formalization Notes

All items below record mathematical statement discrepancies verified against the compiled source
(`main.tex` and `supp.tex`, `arXiv:2109.05288v2`, DOI
`10.1103/PhysRevE.105.L042601`). Every discrepancy has an explicit standard-Lean-axioms
counterexample/disproof theorem and sharp repair in `Papers.arxiv_2109_05288`. (Note: the v1
product-index typo in `eq:derrida_v` was already fixed in `arXiv:2109.05288v2` at `supp.tex:253`,
Eq. (S1); `erratum_derrida_product_counterexample` in `Ring1D.lean` is retained for reference.)

1. **1D block coarse-graining with `K = 2` blocks (Eqs. (9)–(10), `main.tex:346-349`; cf. `eq:si_meso`, Eq. (5) at `main.tex:286`)**
   - **Source statement**: Evaluates the 1D coarse-grained entropy production for `N`-site rings
     partitioned into `N / L` blocks of size `L` as a positive sum of `(N / L)` boundary
     logarithmic ratios `J * ln((π_b w_{b,b+1}) / (π_{b+1} w_{b+1,b}))` without requiring
     `K = N / L ≥ 3`.
   - **Discrepancy & repair**: When `K = 2` (two mesostate blocks on the periodic ring, e.g.
     `N = 4`, `L = 2`), every directed edge leaving block `0` enters block `1` and vice versa, so
     the coarse-grained currents between the two blocks satisfy `j_{0,1} = j_{1,0}` by
     stationarity and `coarseGrainedEntropyProduction` vanishes identically (`0`), even when `J > 0`,
     `markovEntropyProduction > 0`, and the naive boundary sum is strictly positive. Requiring
     `3 ≤ K` guarantees non-overlapping forward/backward boundary transitions and validates the
     exact boundary formula (`N / L = K`).
   - **Lean verification**: `Papers.arxiv_2109_05288.erratum_1d_two_block_vanishes` and
     `Papers.arxiv_2109_05288.coarseGrainedEntropyProduction_ringBlockPartition_eq`
     (`Ring1D.lean`).

2. **1D tree-level density correlator numerator factor (`eq:corr_fn_den`, Eq. (S36), `supp.tex:662`)**
   - **Source statement**: Reports the nonzero-mode 1D discrete tree-level density correlator as
     `4 λ / (2 N h sin(θ / 2))² · N` without the `cos²(θ / 2)` factor from the symmetrized
     current vertex `(2 cos²(θ / 2))²` combined with `sin²(θ) = 4 sin²(θ / 2) cos²(θ / 2)`.
   - **Discrepancy & repair**: At `N = 4` and mode `n = 2` (`θ = π`), `cos(θ / 2) = cos(π / 2) = 0`,
     so the exact tree-level density correlator evaluates to `0`, whereas the source formula gives
     `λ / (4 h²) > 0` for `λ > 0`, `h ≠ 0`. Restoring `cos²(θ / 2)` matches the diagrammatic
     sum exactly for every `n ≠ 0`.
   - **Lean verification**: `Papers.arxiv_2109_05288.erratum_density_correlator_counterexample`
     and `Papers.arxiv_2109_05288.treeLevelDensityCorrelator1D_eq_diagram` (`FieldTheory.lean`).

3. **Integrability domain of the normal-wavevector integral (`eq:spectral_density_hyp`, Eq. (S65), `supp.tex:1358-1361`)**
   - **Source statement**: Claims the reduced `(d - 1)`-dimensional spectral integral
     `∫_{-∞}^{∞} dk_x ‖k̃‖² / (‖k̃‖² + k_x²)^{1 + η/2}` converges for `"η < d"`.
   - **Discrepancy & repair**: As `|k_x| → ∞`, the integrand decays like `|k_x|^{-(2 + η)}`, which
     is integrable on `ℝ` if and only if `-1 < η`. In `d = 2` at `η = -1 < 2` and `k̃ ≠ 0`, the
     unregularized `k_x`-integral diverges (`O(1/|k_x|)`), while on a lattice with UV cutoff
     `[-π/ℓ, π/ℓ]` the integral exists for all `η ∈ ℝ`. The continuum hypergeometric
     representation therefore requires `-1 < η < d`.
   - **Lean verification**: `Papers.arxiv_2109_05288.integrable_normalWavevector_kernel_iff`,
     `Papers.arxiv_2109_05288.erratum_kx_integral_diverges_le_neg_one`, and
     `Papers.arxiv_2109_05288.erratum_kx_integral_diverges_d2_neg_one`
     (`SpectralCorrelation.lean`).

4. **Appendix C.2 angular Beta denominator and hypergeometric asymptotics (`eq:theta_int_interm`, Eq. (S68), `supp.tex:1370`; `eq:asympt_sypergeom`, Eq. (S71), `supp.tex:1377-1383, 1414`)**
   - **#4.1 Angular Beta denominator & series powers (`eq:theta_int_interm`, Eq. (S68), `supp.tex:1370`)**:
     In `∫_{-1}^1 (1 - u²)^{(d-4)/2} u^{2n} du`, the source writes `Γ(n + d/2 - 1)` instead of
     `Γ(n + (d - 1)/2)` in the Beta denominator, and `eq:theta_int_interm` drops the `β` dependence
     in the expansion prefactor. At `d = 4`, neither the `n = 0` integral (`2 ≠ √π`) nor the ratio
     between `n = 0` and `n = 1` matches even up to an overall constant (`2 / (2/3) = 3 ≠ 2`).
     Verified by `Papers.arxiv_2109_05288.erratum_theta_beta_denom_counterexample` and
     `Papers.arxiv_2109_05288.integral_Ioo_one_sub_sq_mul_pow_even`
     (`RegularizedCorrelation.lean`).
   - **#4.2 Complex branch sign, vacuous `a - b ∈ ℤ`, and `η = 1` Gamma pole (`eq:asympt_sypergeom`, Eq. (S71), `supp.tex:1377-1383, 1414`)**:
     Writing `z^{-a}` for `z = -r² / β² < 0` yields a non-real complex number (`Im ≠ 0`),
     whereas Pfaff/DLMF 15.8.2 uses `(-z)^{-a}`. Moreover, `b - a = 1/2 ∉ ℤ` so the exclusion
     `"unless a - b is an integer"` never triggers; instead, `λ₁` vanishes at `η = 1` due to
     the pole of `Γ((η - 1)/2)`, making `C^R_{xx}(0, r; β) = O(|r|^{-d})` rather than
     `~ |r|^{η - d}`.
     Verified by `Papers.arxiv_2109_05288.erratum_asympt_sign_and_pole` and
     `Papers.arxiv_2109_05288.regularizedInterfaceCorrExact_eta_one_isBigO`
     (`RegularizedCorrelation.lean`).

5. **Appendix C.3 Torquato overlap, `η = 1` behavior, and `β` scaling (`supp.tex:1402-1406, 1421, 1430, 1438, 1454, 1464-1476`)**
   - **#5.1 Torquato linear coefficient (`supp.tex:1402-1404`)**: Writes
     `c(d) = 2 Γ(1 + d/2) / (√π Γ((d + 1)/2))` using the bulk dimension `d` instead of the
     interface dimension `m = d - 1` and with an extra factor of `2` (`4/π` vs `1/2` at `d = 2`;
     `3/2` vs `2/π` at `d = 3`). Repaired via `torquatoLinearCoeff (d - 1)`.
   - **#5.2 Overlap integration domain (`supp.tex:1406, 1430, 1438, 1454`)**: Integrates over
     `Ω = ball 0 L` instead of `ball 0 (2 L)` (the support of `γ_m(L; r)`), omitting the positive
     annulus `L ≤ ‖r‖ < 2 L` (even for `C ≡ 1` on `d = 2`, `3/2 < 2`). Both #5.1 and #5.2 are
     verified by `Papers.arxiv_2109_05288.erratum_torquato_coeff_and_domain`
     (`TorquatoOverlap.lean`).
   - **#5.3 Marginal `η = 1` behavior (`supp.tex:1421`)**: Claims `C_{xx}` at `η = 1` is a
     Dirac delta and its zeroth-order `γ` term is `O(1)`. In fact, `C^R_{xx}(0, r; β)` is an
     everywhere strictly positive smooth Poisson kernel, the `(1 - γ)` overlap term decays to `0`
     (`o(L^{d-1})`), and the zeroth-order term `v_{B_L} ∫ C^R_{xx}` provides the entire leading
     `L^{d-1}` area scaling. Verified by
     `Papers.arxiv_2109_05288.erratum_eta_one_dirac_and_zeroth_term`
     (`InterfaceVarianceBase.lean`).
   - **#5.4 Cutoff `β` dependence (Eqs. (S77)–(S78), `supp.tex:1464-1476`)**: Attributes `β^{-η}`
     scaling to `0 < η < d` and no `β` factor to `η < 0`. Exact evaluation gives `β^η` scaling in
     Class I (`-1 < η < 0`) and complete `β`-independence of the leading scaling prefactor across
     all three Class III sub-regimes (`0 < η < 1`, `η = 1`, `1 < η < d`). Verified by
     `Papers.arxiv_2109_05288.erratum_beta_dependence` (`InterfaceVariance.lean`).

6. **Appendix A algebraic, sign, and zero-mode slips (`supp.tex:440, 449, 845, 1003`)**
   - **#6.1 Truncated 1D vertex (`supp.tex:440, 449`)**: In the small-`k` RG analysis, `supp.tex:440, 449`
     explicitly retains `+ h.o.t.` and drops higher-order terms on RG relevance grounds (`O(k^4)`).
     At finite `N`, dropping `(1/2) ∂_d^2 J̃` leaves an exact algebraic residual
     `(4 λ / N) sin^4(θ / 2)` (which equals `λ ≠ 0` at `N = 4, n = 2`) rather than exact
     finite-`N` cancellation. Verified by
     `Papers.arxiv_2109_05288.erratum_truncated_current_correlator_nonzero` (`FieldTheory.lean`).
   - **#6.2 Continuum action signs (`supp.tex:845`)**: Omitting outer parentheses after the minus
     sign in the continuum MSR action flips signs on the last three terms. Verified by
     `Papers.arxiv_2109_05288.erratum_continuum_action_signs` (`FieldTheory.lean`).
   - **#6.3 Negative-`η` zero mode (`supp.tex:1003`)**: At `k' = 0` and `η < 0`, `(4λ/V²) ‖0‖^{-η}
     δ_{n,m} V = 0 ≠ 4λ/V` (the zero-mode coupling matches `4λ/V` only when `η = 0`). Verified by
     `Papers.arxiv_2109_05288.erratum_zero_mode_negative_eta` (`FieldTheory.lean`).

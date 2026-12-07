# Formalization of `arXiv:2103.15694v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Musa Furkan Keskin, Henk Wymeersch, and Visa Koivunen,
*"MIMO-OFDM Joint Radar-Communications: Is ICI Friend or Foe?"* (`arXiv:2103.15694v1`).

## Scope

All mathematical definitions, identities, lemmas, optimality characterizations, algorithm
invariants, and scenario verifications from `main.tex` (Sections II–V
and Supplementary Material Section I) are formalized inside `namespace Papers.arxiv_2103_15694`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalization note resolved**: Supplementary Material Section I, Eq. (76)
  (`main.tex:2204-2210`), evaluates the Hadamard
  product $\sigma_x^2 \mathbf{I} \odot \sum_{n=0}^{N-1} d_n \mathbf{f}_n \mathbf{f}_n^H$ as
  $(\sigma_x^2 + \sum_{n=0}^{N-1} d_n)\mathbf{I}$ instead of
  $((\sigma_x^2 / N)\sum_{n=0}^{N-1} d_n)\mathbf{I}$. Both a concrete proper complex Gaussian
  counterexample (`Papers.arxiv_2103_15694.eq_76_erratum_counterexample`) and the exact repaired
  derivation (`Papers.arxiv_2103_15694.integral_scmCrossKernel`,
  `Papers.arxiv_2103_15694.integral_spatialCovMatrix_eq_model_of_separated`) are proved; see
  `## Formalization Notes`.
- **Empirical simulations and prose remarks**: Section V-B reports 100-run Monte Carlo detection
  probability, false discovery rate, and range/velocity RMSE curves (Figures 6–9 and Table 2), and
  Section VI gives concluding prose remarks; these empirical plot evaluations carry no additional
  theorem statements beyond the exact benchmark models, Table 1 parameter identities, and Fig. 3
  multi-target resolvability proved in `ConventionalBenchmark.lean`. Note also that Table 1 labels
  the ICI-exploitation unambiguous velocity row $N v_{\max}$ with value $\pm 62500\,\mathrm{m/s}$,
  which equals the exact formula $\frac{c N}{4 f_c T} = \frac{T_{\mathrm{sym}}}{T} N v_{\max} =
  2560\,v_{\max}$ (`table1_parameters_consistent`, `cfoRatio_eq`), matching the text's
  approximation in Section III-C.

## Module Map

- `Papers/arxiv_2103_15694.lean`: umbrella module re-exporting all eight submodules.
- [`Papers/arxiv_2103_15694/Defs.lean`](Papers/arxiv_2103_15694/Defs.lean): Section II transmit/receive OFDM baseband
  signal model (Eqs. (1)–(5)), ULA/delay/Doppler steering vectors and fast-time ICI matrix
  `D(ν)` (Eqs. (6)–(8)), unitary DFT identities, multi-target frame/slice equivalence
  (Eqs. (9)–(15)), orthogonal projectors, and unstructured CP-constrained channel model
  (Eqs. (20)–(23)).
- [`Papers/arxiv_2103_15694/SpatialCovarianceDecomp.lean`](Papers/arxiv_2103_15694/SpatialCovarianceDecomp.lean):
  Supplementary Material Section I deterministic sample spatial covariance matrix (SCM)
  decomposition into direct, cross-target, signal-noise cross, and noise terms, together with the
  Hadamard cross-kernel identity (`scmCrossKernel_eq_hadamard`).
- [`Papers/arxiv_2103_15694/SpatialCovariance.lean`](Papers/arxiv_2103_15694/SpatialCovariance.lean): Lemma 1
  stochastic SCM expectation under independent zero-mean noise and
  isotropic data symbols (`integral_spatialCovMatrix_eq_model_of_separated`), the Eq. (76)
  counterexample (`eq_76_erratum_counterexample`) and repaired kernel
  (`integral_scmCrossKernel`), quantitative separation bound
  (`norm_integral_spatialCovMatrix_sub_model_le`), and explicit proper complex Gaussian product
  measure realization (`integral_spatialCovMatrix_scmJointMeasure_eq_model_of_separated`).
- [`Papers/arxiv_2103_15694/MusicIdentifiability.lean`](Papers/arxiv_2103_15694/MusicIdentifiability.lean): Section III-A
  Step 1 MUSIC rank-`K` signal covariance (`rank_modelSignalCovMatrix`), eigenvalue spectrum
  (`eigenvalues₀_modelSpatialCovMatrix_spec`), exact noise-subspace orthogonality characterization
  (`musicDenominator_eq_zero_iff`, `musicSpectrum_pos_of_nonTarget_halfWavelength`), and a
  non-vacuity witness (`musicIdentifiability_nonempty_witness`).
- [`Papers/arxiv_2103_15694/ApesEstimation.lean`](Papers/arxiv_2103_15694/ApesEstimation.lean): Sections III-B and III-C
  APES bilinear least-squares and Capon closed-form minimization (`isLeast_apesObjective_channel`,
  `isLeast_caponQuadForm_steeringConstraintSet`, `apesObjective_min_iff_apesCfoMetric_max`),
  spatial zero-forcing multi-target recovery (`exists_zeroForcing_beamformer_apesRecovery`),
  rank-1 2-D FFT least-squares concentration (`delayDopplerLsObjective_min_iff_correlation_max`,
  `delayDopplerCorrelation_grid_eq_twoDimDft`), slow-time Doppler aliasing vs. fast-time ICI
  resolvability (`dopplerAliased_targets_resolvable_by_ici`), and Eq. (36) CFO-assisted Doppler
  ambiguity resolution (`resolveDopplerAmbiguity_exact`, `resolveDopplerAmbiguity_of_cfoError`).
- [`Papers/arxiv_2103_15694/GlrtDetection.lean`](Papers/arxiv_2103_15694/GlrtDetection.lean): Sections IV-A and IV-C
  angle-cell Gaussian GLRT (`angleCellGlrtRatio_eq_complexGaussian_ratio`,
  `angleCellLogGlrt_eq_capon_sub_apes`), Loewner dominance `Q(ν) ≼ R` (Footnote 5),
  `[0, 1]`-valued normalized CFO spectrum (`normalizedCfoSpectrum_nonneg`,
  `normalizedCfoSpectrum_le_one`, `normalizedCfoSpectrum_le_iff_angleCellLogGlrt_le`),
  delay-Doppler GLRT (`step3LogGlrt_eq_sup_correlation`), Footnote 6 resolution comparison
  (`dopplerResolution_lt_cfoResolution`), and Algorithm 3 recovery
  (`step3DelayDopplerRecover_exact`, `step3DelayDopplerRecover_exact_of_cfoError`).
- [`Papers/arxiv_2103_15694/OmpCancellation.lean`](Papers/arxiv_2103_15694/OmpCancellation.lean): Section IV-B and
  Algorithm 2 stacked OMP atom matrices, sparsity rank bound `P ≤ N / L`
  (`card_le_div_of_isUnit_ompAtomGram`), multi-target APES joint optimality
  (`isLeast_multiTargetApesObj_joint`), exact residual atom orthogonality
  (`atom_conjTranspose_mulVec_residual_eq_zero`), Loewner nesting monotonicity
  (`ompNullSpaceScm_append_le`), and Algorithm 2 loop invariants (`ompCancelLoop_invariant`,
  `ompCancelLoop_residual_orthog`).
- [`Papers/arxiv_2103_15694/ConventionalBenchmark.lean`](Papers/arxiv_2103_15694/ConventionalBenchmark.lean): Section V
  2-D FFT benchmark operators and unitary frequency-domain ICI leakage kernel
  (`conventionalFreqSlowTime_iciFree_eq`, `conventionalFreqSlowTime_eq`,
  `conventionalFreqSlowTime_iciDistortion_pos`, `iciFree_aliased_pair_eq_singleTarget`),
  end-to-end Algorithm 1 (APES-UML) recovery (`apesUml_endToEnd_recovery`), exact Table 1
  parameter consistency (`table1_parameters_consistent`), and the Fig. 3 five-target 4D ICI
  resolvability witness (`fig3_fiveTarget_scenario_resolvable`).

## Formalization Notes

Source version: `arXiv:2103.15694v1` (`main.tex`).

### 1. Scalar factor $\gamma$ in Supplementary Material Section I, Eq. (76)

- **Location**: `main.tex:2204-2210` (`arXiv:2103.15694v1`, Supplementary Material Section I, Eq. (76), derivation of Lemma 1).
- **Compiled statement**: With $\mathbb{E}\{\mathrm{vec}(\mathbf{X})\mathrm{vec}(\mathbf{X})^H\} = \sigma_x^2 \mathbf{I}$, unitary DFT matrix $\mathbf{F}_N = [\mathbf{f}_0, \dots, \mathbf{f}_{N-1}]$ ($[\mathbf{F}_N]_{\ell,n} = N^{-1/2} e^{-j 2\pi n \ell / N}$), and $d_n = [\mathbf{D}(\nu_{k_2} - \nu_{k_1})]_{n,n}$, the proof evaluates
  $$\mathbb{E}\{\mathbf{A}_m\} = \sigma_x^2 \mathbf{I} \odot \sum_{n=0}^{N-1} d_n \mathbf{f}_n \mathbf{f}_n^H = \left(\sigma_x^2 + \sum_{n=0}^{N-1} d_n\right) \mathbf{I}.$$
- **Note**: Because the Hadamard product multiplies entries elementwise and every diagonal entry of $\mathbf{f}_n \mathbf{f}_n^H$ equals $|[\mathbf{f}_n]_r|^2 = 1/N$, the exact expectation is
  $$\mathbb{E}\{\mathbf{A}_m\} = \left(\frac{\sigma_x^2}{N} \sum_{n=0}^{N-1} d_n\right) \mathbf{I},$$
  so the scalar prefactor $\gamma$ is the scaled product $(\sigma_x^2 / N)\sum_{n=0}^{N-1} d_n$ rather than the sum $\sigma_x^2 + \sum_{n=0}^{N-1} d_n$.
- **Formal counterexample** (under standard Lean axioms, on the standing proper complex Gaussian covariance model $\mathbb{E}\{\mathrm{vec}(\mathbf{X})\mathrm{vec}(\mathbf{X})^H\} = \sigma_x^2 \mathbf{I}$):
  `Papers.arxiv_2103_15694.eq_76_erratum_counterexample` in `Papers/arxiv_2103_15694/SpatialCovariance.lean` evaluates the case $N = 2, M = 1, f_c = 1, T = 1, \nu_1 = 0, \nu_2 = 2, \sigma_x = 1$, where $\mathbb{E}\{\mathbf{A}_0\} = 1 \cdot \mathbf{I}_2$ while $(\sigma_x^2 + \sum_{n=0}^{1} d_n)\mathbf{I}_2 = 3 \cdot \mathbf{I}_2 \neq 1 \cdot \mathbf{I}_2$.
- **Adjusted formulation & downstream verification**:
  `Papers.arxiv_2103_15694.integral_scmCrossKernel` proves the exact identity $\mathbb{E}\{\mathbf{A}_m\} = \bigl((\sigma_x^2 / N)\sum_{n=0}^{N-1} d_n\bigr)\mathbf{I}_N$, and `Papers.arxiv_2103_15694.integral_scmCrossTerm` propagates it to $\mathbb{E}\{\mathbf{R}^{\mathrm{cross}}\}$. The conclusion of Lemma 1 (`Papers.arxiv_2103_15694.integral_spatialCovMatrix_eq_model_of_separated`) holds unaltered because the repaired prefactor still multiplies $\mathbf{b}^H(\tau_{k_1})\mathbf{b}(\tau_{k_2})\mathbf{c}^H(\nu_{k_2})\mathbf{c}(\nu_{k_1})$, which vanishes under Eq. (17). Moreover, the repaired prefactor satisfies $|\gamma| \le \sigma_x^2$ independently of $N$, yielding the quantitative separation bound `Papers.arxiv_2103_15694.norm_integral_spatialCovMatrix_sub_model_le`.

### 2. Cyclic-prefix origin shift and closed `rect` window in Section II-A/B, Eq. (1) to Eq. (5)

- **Location**: Section II-A, Eq. (1) (`s_m(t)`) and Section II-B, Eq. (5) (`y_{i,m}[\ell]`).
- **Note**: Literal Eq. (1) (`ofdmBasebandSymbol`) uses $e^{j 2\pi n \Delta f t}$ without the symbol-and-CP origin shift $-m T_{\mathrm{sym}} - T_{\mathrm{cp}}$ and defines $\mathrm{rect}$ as the closed indicator on $[0, 1]$. Consequently, sampling the continuous-time baseband return at $t = m T_{\mathrm{sym}} + T_{\mathrm{cp}} + \ell T / N$ in `Papers.arxiv_2103_15694.continuousBasebandReturn_sample_eq` honestly carries the extra subcarrier-symbol phase factor $e^{j 2\pi n (m+1) T_{\mathrm{cp}} \Delta f}$ (which is non-trivial for Table 1's $T_{\mathrm{cp}} \Delta f = 1/4$) together with the boundary guard `0 < ℓ ∨ τ < T_cp` to exclude adjacent-symbol overlap at $t - \tau = m T_{\mathrm{sym}}$.
- **Downstream verification**: At $T_{\mathrm{cp}} = \tau = 0$ with $\ell > 0$, `Papers.arxiv_2103_15694.continuousBasebandReturn_sample_eq_zero_cp` recovers Eq. (5) verbatim, and Eq. (5) (`sampledSymbolReturn`) together with all downstream results are formalized verbatim.

## Source & Attribution

- **Title**: *MIMO-OFDM Joint Radar-Communications: Is ICI Friend or Foe?*
- **Author(s)**: Musa Furkan Keskin, Henk Wymeersch, Visa Koivunen
- **Copyright**: Copyright © 2021 Musa Furkan Keskin, Henk Wymeersch, Visa Koivunen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.15694 (`arXiv:2103.15694v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

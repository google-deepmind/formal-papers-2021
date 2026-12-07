# Asymptotic Analysis of Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical model, uplink ergodic spectral
efficiency bound, LMMSE receiver optimality, deterministic-equivalent (DE) large-system analysis,
power allocation fixed-point and Perron–Frobenius convergence, projected gradient ascent (PGA)
phase-shift optimization with Wirtinger calculus, and alternating optimization convergence from:

- **Authors**: Anastasios Papazafeiropoulos, Cunhua Pan, Ahmet Elbir, Van Nguyen, Pandelis
  Kourtessis, and Symeon Chatzinotas
- **Title**: *Asymptotic Analysis of Max-Min Weighted SINR for IRS-Assisted MISO Systems with
  Hardware Impairments*
- **Preprint**: `arXiv:2107.02626v1` (https://arxiv.org/abs/2107.02626)

## Source & Attribution

- **Title**: *Asymptotic Analysis of Max-Min Weighted SINR for IRS-Assisted MISO Systems with Hardware Impairments*
- **Author(s)**: Anastasios Papazafeiropoulos, Cunhua Pan, Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, Symeon Chatzinotas
- **Copyright**: Copyright © 2021 Anastasios Papazafeiropoulos, Cunhua Pan, Ahmet Elbir, Van Nguyen, Pandelis Kourtessis, Symeon Chatzinotas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.02626 (`arXiv:2107.02626v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, lemmas, propositions, and theorems in `Papers/arxiv_2107_02626/` are formalized
inside `namespace Papers.arxiv_2107_02626`. Key mathematical carriers and supporting reusable
library leaves:

- **Carriers**: BS antenna arrays of size $M = \mathrm{card}(m)$, IRS arrays of size
  $N = \mathrm{card}(n)$, and $K = \mathrm{card}(k)$ single-antenna UEs live on Mathlib's complex
  matrix and vector spaces (`Matrix m n ℂ`, `Matrix.hadamard`, `Matrix.PosSemidef`,
  `Matrix.PosDef`), measure-theoretic mutual information (`InformationTheory.mutualInfoRV`),
  circularly symmetric complex Gaussian laws (`TauCeti.Probability.properComplexGaussianMeasure`),
  Marchenko–Pastur resolvent transforms (`TauCeti.Probability.marchenkoPastur`), and complex
  Wirtinger calculus (`TauCeti.conjWirtingerDeriv`).
- **Supporting `PaperLib` modules**:
  - `PaperLib/InformationTheory/KullbackLeibler/ComplexGaussianChannel.lean` (standard Lean
    axioms): scalar proper complex Gaussian channel mutual information and worst-case uncorrelated
    additive noise lower bound (`ofReal_log_le_mutualInfoRV_complexGaussian_add_uncorrelated`).
  - `PaperLib/Probability/RandomMatrix/DeterministicEquivalent.lean` (standard Lean axioms):
    DE resolvent existence/uniqueness, resolvent Lipschitz stability, fourth-moment complex
    Gaussian quadratic-form concentration (Hoydis et al. 2013, Lem. 4), and almost-sure diagonal
    sum convergence.
  - `PaperLib/Probability/RandomMatrix/DeterministicEquivalentStability.lean` and
    `PaperLib/Probability/RandomMatrix/GaussianResolventConcentration.lean` (standard Lean
    axioms): operator-norm resolvent bounds, Sherman–Morrison rank-one trace perturbation bounds,
    fixed-point stability, McDiarmid variance/concentration bounds, and quadratic-form $L^2$ bounds.
  - `PaperLib/Probability/RandomMatrix/DeterministicEquivalentPillar.lean` (standard Lean
    axioms): Hoydis–ten Brink–Debbah (2013, Thm. 1) deterministic-equivalent theorem
    (`PaperLib.ProbabilityTheory.hoydis_tenBrink_debbah_detEquiv_tendsto`) together with
    zero-covariance base-case, Marchenko–Pastur fixed-point, and zero-noise sharpness theorems.
- **Numerical Simulations (Section V)**: Section V consists of 3GPP Urban Micro Monte Carlo plots
  (Fig. 1(a)–(c)); its analytical saturation claims—strict monotonicity of $\bar{\gamma}_k$ in
  $\delta_k$, the finite hardware-impairment ceiling $\bar{\gamma}_k < 1/\kappa_{\mathrm{UE}}$ and
  limit $\lim_{\delta_k \to \infty} \bar{\gamma}_k = 1/\kappa_{\mathrm{UE}}$ when
  $\kappa_{\mathrm{UE}} > 0$, and unbounded growth when $\kappa_{\mathrm{UE}} = 0$—are formalized
  in `ReceiverAndDE.lean`.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2107.02626v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II, Eqs. (1)–(3), IRS reflection matrices | `Papers/arxiv_2107_02626/SystemModel.lean` | `directChannel`, `irsUserChannel`, `losPhase`, `losChannelMatrix`, `irsReflectionMatrix`, `irsReflectionFromAngles`, `IsUnitModulusPhase`, `irsReflectionMatrix_mul_conjTranspose_of_isUnitModulusPhase` |
| Section II-1 (IRS-HIs) and Remark 1 | `Papers/arxiv_2107_02626/SystemModel.lean` | `irsPhaseErrorMatrix`, `compositeChannel`, `tildeRIRS`, `effectiveCovariance`, `effectiveCovariance_posSemidef`, `remark1_effectiveCovariance_of_mCF_eq_zero`, `remark1_effectiveCovariance_of_uncorrelated_irs`, `remark1_phase_invariance`, `remark1_phase_dependence_of_offDiag_ne_zero`, `remark1_effectiveCovariance_phase_dependence` |
| Section II-2 (AT-HIs), Eqs. (5)–(6) | `Papers/arxiv_2107_02626/SystemModel.lean` | `txDistortionVar`, `rxDistortionCov`, `txDistortionMatrix`, `rxDistortionMatrix`, `rxDistortionMatrix_eq_rxDistortionCov` |
| Section III, Eq. (7), Lemma 1, Eq. (8) | `Papers/arxiv_2107_02626/UplinkSINR.lean` | `uplinkReceivedSignal`, `combinerOutput`, `effectiveNoise`, `interferencePlusNoiseMatrix`, `instantaneousSINR`, `lemma1_combinerOutput_decomp`, `lemma1_instantaneousSINR_eq_ratio`, `lemma1_effectiveNoise_secondMoment_and_uncorrelated`, `lemma1_mutualInfoRV_ge_ofReal_log`, `lemma1_ergodic_spectral_efficiency_lower_bound`, `lemma1_ergodic_spectral_efficiency_lower_bound_logb` |
| Section III-A, Problem $(\mathcal{P}1)$, Eqs. (9)–(12) | `Papers/arxiv_2107_02626/SystemModel.lean`, `Papers/arxiv_2107_02626/UplinkSINR.lean` | `weightedSINR`, `minWeightedSINR`, `sinr_constraint_iff_le_minWeightedSINR`, `equalized_weightedSINR_characterization`, `IsFeasibleP1`, `problemP1_optimal_power_equalizes_weightedSINR`, `problemP1_feasible_optimal_power_equalizes_weightedSINR` |
| Section IV, Proposition 1, Eqs. (13)–(14) | `Papers/arxiv_2107_02626/ReceiverAndDE.lean` | `totalReceiveMatrix`, `optimalLMMSEReceiver`, `sigmaMatrix`, `optimalSINR`, `normalizedLMMSEReceiver`, `optimalLMMSEReceiver_eq_smul_sigmaMatrix_mulVec`, `proposition1_instantaneousSINR_optimalLMMSEReceiver`, `proposition1_instantaneousSINR_le_optimalSINR`, `proposition1_normalizedLMMSEReceiver_optimal` |
| Section IV, Lemma 2, Eqs. (15)–(17), and Footnote 4 | `Papers/arxiv_2107_02626/ReceiverAndDE.lean` | `sigmaKInvMatrix`, `sigmaKMatrix`, `deResolventInvMatrix`, `deResolventMatrix`, `deResolventTrueInvMatrix`, `deResolventTrueMatrix`, `deDeltaTrueFixedPoint`, `sigmaMatrix_mulVec_self`, `lemma2_optimalSINR_eq_sigmaK_ratio`, `footnote4_hadamard_one_entry_le`, `footnote4_rxDistortion_ae_tendsto`, `footnote4_rxDistortion_ae_tendsto_of_strictMono`, `footnote4_rxDistortion_ae_tendsto_seq`, `lemma2_deSINR_ae_tendsto`, `lemma2_deSINR_ae_tendsto_of_strictMono`, `lemma2_deSINR_ae_tendsto_seq` |
| Section IV, Proposition 2 supporting fixed-point and Hilbert-contraction analysis | `Papers/arxiv_2107_02626/DEFixedPointAnalysis.lean`, `Papers/arxiv_2107_02626/HilbertContraction.lean` | `deDeltaTrueFixedPoint_le_trace_div`, `deDeltaTrueFixedPoint_lower_bound`, `deDeltaTrueFixedPoint_antitone`, `deDeltaTrueFixedPoint_scale_sub_ge`, `coupledDeDelta`, `coupledDeDelta_hilbert_fixed_point`, `coupledDeDelta_glob_and_uniq`, `one_add_subhomog_le_rpow`, `hilbert_contraction_fixed_point` |
| Section IV, Proposition 2, Eq. (18) | `Papers/arxiv_2107_02626/PowerOptimization.lean` | `vecHadamard`, `onesVec`, `uVec`, `onesMulTranspose`, `proposition2_deWeightedSINR_eq_hadamard_form`, `powerFixedPointMatrix`, `proposition2_fixed_point_iff`, `optimalPowerClosedForm`, `coupledPowerFixedPointMatrix`, `coupledNormalizedPowerIterTauEst`, `coupledNormalizedPowerIterStep`, `proposition2_existsUnique_optimal_power`, `proposition2_normalized_power_iter_geometric_convergence`, `proposition2_existsUnique_optimal_power_fixedDelta`, `proposition2_fixed_point_iter_geometric_convergence`, `proposition2_normalized_power_iter_geometric_convergence_fixedDelta` |
| Section IV, Problem $(\mathcal{P}2)$ and projected gradient ascent, Eqs. (21)–(23) | `Papers/arxiv_2107_02626/PhaseOptAndConvergence.lean` | `pgaUnprojectedStep`, `unitModulusProj`, `pgaProjectedStep`, `norm_unitModulusProj`, `unitModulusProj_eq_exp_I_arg`, `pgaProjectedStep_isUnitModulusPhase`, `norm_sub_unitModulusProj_sq_le`, `pgaProjectedStep_minimizes_sq_dist` |
| Section IV, Lemma 3, Eq. (25), and Appendix A, Eqs. (27)–(31) | `Papers/arxiv_2107_02626/PhaseOptAndConvergence.lean` | `wirtingerDerivRk`, `trace_mul_wirtingerDerivRk`, `trace_mul_hadamard_one_wirtingerDerivRk`, `conjWirtingerDeriv_effectiveCovariance`, `conjWirtingerDeriv_matrix_inv`, `conjWirtingerDeriv_deDeltaParam`, `wirtingerDeriv_deWeightedSINR`, `conjWirtingerDeriv_ofReal_deWeightedSINR`, `lemma3_conjWirtingerDeriv_tauStar_eq`, `lemma3_conjWirtingerDeriv_tauStar_trueDE_eq` |
| Section IV, alternating optimization convergence and intended-domain non-vacuity | `Papers/arxiv_2107_02626/AlternatingOpt.lean` | `instantaneousSINR_le_of_isFeasibleP1`, `minWeightedSINR_le_of_isFeasibleP1`, `trace_effectiveCovariance_le_of_isUnitModulusPhase`, `deDeltaTrueFixedPoint_le_of_isUnitModulusPhase`, `deWeightedSINRUpperBound`, `deMinWeightedSINR_le_of_feasible`, `alternating_optimization_converges`, `alternating_optimization_P1_converges`, `alternating_optimization_P1_fixedChannel_converges`, `alternating_optimization_DE_converges`, `exists_intended_domain_joint_miso_irs_witness` |
| Section V, asymptotic saturation under AT-HIs vs ideal hardware | `Papers/arxiv_2107_02626/ReceiverAndDE.lean` | `deSINR_nonneg`, `deSINR_strictMono_delta`, `deSINR_lt_inv_kappaUE`, `deSINR_tendsto_inv_kappaUE`, `deSINR_ideal_hardware_eq`, `deSINR_ideal_hardware_unbounded` |

## Formalization Notes

During formalization of `arXiv:2107.02626v1`, five minor repairable statement discrepancies were
identified; each has been formalized with its sharp repaired statement and a concrete
counterexample proved under standard Lean axioms. Additional formalization details for the
asymptotic limits, coupled Proposition 2 analysis, and Section IV alternating optimization are
recorded below.

1. **Parenthesis placement on the resolvent matrix $\mathbf{T}$ in Lemma 2**
   (Section IV, Lemma 2, Eq. (15); `arXiv:2107.02626v1`):
   The definition of $\mathbf{T}$ following Eq. (15) prints the opening parenthesis of
   $(\cdots)^{-1}$ after $\sum_{i \neq k}^{K} \frac{p_i}{M}$ rather than before the sum, whereas
   the deterministic equivalent of the leave-one-out resolvent $\boldsymbol{\Sigma}_k$ (proof of
   Lemma 2) and its differentiation in Appendix A (Eqs. (29)–(31)) invert the entire sum as
   $\mathbf{T} = (\mathbf{T}^{-1})^{-1}$.
   - Repaired definitions: `Papers.arxiv_2107_02626.deResolventInvMatrix`,
     `Papers.arxiv_2107_02626.deResolventMatrix`,
     `Papers.arxiv_2107_02626.deResolventTrueInvMatrix`,
     `Papers.arxiv_2107_02626.deResolventTrueMatrix` (`ReceiverAndDE.lean`).
   - Counterexample: `Papers.arxiv_2107_02626.errata_lemma2_resolvent_parenthesis_counterexample`
     (`ReceiverAndDE.lean`) verifies on an $M = 2, K = 2$ system ($\mathbf{R}_i = \mathbf{I}_2$,
     $p_i = 1$, $\delta_i = 1$, $\kappa_{\mathrm{UE}} = \kappa_{\mathrm{BS}} = 0$, $\sigma^2 = 1$)
     that the literal parenthesization `literalLine186T` evaluates to $\frac{1}{3}\mathbf{I}_2$
     whereas `deResolventMatrix` equals $\frac{4}{5}\mathbf{I}_2 \neq \frac{1}{3}\mathbf{I}_2$.

2. **Resolvent denominator scaling factor $p_i(1 + \kappa_{\mathrm{UE}})$ in Lemma 2**
   (Section IV, Lemma 2, Eq. (15); `arXiv:2107.02626v1`):
   In the leave-one-out resolvent $\boldsymbol{\Sigma}_k$ (proof of Lemma 2), each rank-one summand
   has effective covariance $\widetilde{\mathbf{R}}_i = p_i(1 + \kappa_{\mathrm{UE}})\mathbf{R}_i$,
   so by Hoydis–ten Brink–Debbah (2013, Thm. 1) the denominator is
   $1 + p_i(1 + \kappa_{\mathrm{UE}})\delta_i$ rather than $1 + \delta_i$ (the two coincide when
   $p_i(1 + \kappa_{\mathrm{UE}}) = 1$, proved in
   `Papers.arxiv_2107_02626.deResolventInvMatrix_eq_deResolventTrueInvMatrix_of_unit_eff_power`).
   - Repaired definitions and limit: `Papers.arxiv_2107_02626.deResolventTrueMatrix`,
     `Papers.arxiv_2107_02626.deDeltaTrueFixedPoint`,
     `Papers.arxiv_2107_02626.lemma2_deSINR_ae_tendsto` (`ReceiverAndDE.lean`).
   - Counterexample: `Papers.arxiv_2107_02626.errata_lemma2_missing_power_factor_counterexample`
     (`ReceiverAndDE.lean`) shows that for the isotropic Marchenko–Pastur system $K = M \ge 1$ with
     $\mathbf{R}_i = \mathbf{I}_M$, $p_i = 2$, $\kappa_{\mathrm{UE}} = \kappa_{\mathrm{BS}} = 0$,
     $\sigma^2 = 1$, the true DE parameter is
     $\delta_{\mathrm{true}} = \frac{1}{2} = \frac{1}{2}\mathrm{Re}\,m_{\mathrm{MP}(1)}(-\frac{1}{2})$,
     whereas the unscaled equation gives $\sqrt{2} - 1 \neq \frac{1}{2}$, and the unscaled
     resolvent breaks scaling invariance under $(p, \sigma^2, \delta) \mapsto (2p, 2\sigma^2, \frac{1}{2}\delta)$.

3. **Sum-power budget normalization and coupled $\boldsymbol{\delta}(\mathbf{p})$ in Proposition 2**
   (Section IV, Proposition 2, Eq. (18); `arXiv:2107.02626v1`): Substituting the active sum-power
   constraint $\frac{1}{M}\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p}^\star = p_{\max}$ (Eq. (10)) as
   $1 = \frac{1}{M p_{\max}}\boldsymbol{\beta}^{\mathsf{T}}\mathbf{p}^\star$ introduces the factor
   $\frac{1}{M p_{\max}}$ multiplying $\mathbf{1}\boldsymbol{\beta}^{\mathsf{T}}$ whenever
   $M p_{\max} \neq 1$; likewise, the unnumbered display in the proof of Proposition 2 already
   includes $\eta_k$ in the denominator and equals $\bar{\tau}_k = \bar{\gamma}_k / \eta_k$ (and
   $\mathbf{u}$ is $[1/\delta_1, \ldots, 1/\delta_K]^{\mathsf{T}}$ per the proof of Proposition 2
   rather than the residual $1/G_{kk}$ notation in its statement). Furthermore, in the full model
   $\delta_k(\mathbf{p})$ depends on $\mathbf{p}$ through `deDeltaTrueFixedPoint`.
   - Repaired statements: `Papers.arxiv_2107_02626.powerFixedPointMatrix`,
     `Papers.arxiv_2107_02626.proposition2_fixed_point_iff`,
     `Papers.arxiv_2107_02626.proposition2_fixed_point_unit_budget_iff`,
     `Papers.arxiv_2107_02626.coupledDeDelta`,
     `Papers.arxiv_2107_02626.coupledPowerFixedPointMatrix`,
     `Papers.arxiv_2107_02626.proposition2_existsUnique_optimal_power`,
     `Papers.arxiv_2107_02626.proposition2_normalized_power_iter_geometric_convergence`,
     together with fixed-$\boldsymbol{\delta}$ companions
     `Papers.arxiv_2107_02626.proposition2_existsUnique_optimal_power_fixedDelta` and
     `Papers.arxiv_2107_02626.proposition2_normalized_power_iter_geometric_convergence_fixedDelta`
     (`PowerOptimization.lean`, `DEFixedPointAnalysis.lean`, `HilbertContraction.lean`).
   - Counterexample: `Papers.arxiv_2107_02626.errata_proposition2_unnormalized_budget_counterexample`
     (`PowerOptimization.lean`) verifies on an $M = 2, K = 2$ system with $p_{\max} = 1$
     ($M p_{\max} = 2$) that the normalized fixed-point equation holds while the unnormalized
     `powerFixedPointMatrixUnitBudget` evaluates to $(2, 2) \neq (1, 1)$.

4. **Factor $p_k$ inside the squared denominator of Lemma 3 (Eq. (25)) and Appendix A (Eq. (27))**
   (Section IV, Eq. (25) and Appendix A, Eq. (27); `arXiv:2107.02626v1`): Differentiating
   $\bar{\tau}^\star = \frac{p_k}{\eta_k}\frac{\delta_k}{1 + \kappa_{\mathrm{UE}} p_k \delta_k}$
   yields denominator $(1 + \kappa_{\mathrm{UE}} p_k \delta_k)^2$ rather than
   $(1 + \kappa_{\mathrm{UE}} \delta_k)^2$ (they agree when $p_k = 1$ or
   $\kappa_{\mathrm{UE}}\delta_k = 0$, proved in
   `Papers.arxiv_2107_02626.wirtingerDeriv_deWeightedSINR_unit_power`).
   - Repaired statements: `Papers.arxiv_2107_02626.wirtingerDeriv_deWeightedSINR`,
     `Papers.arxiv_2107_02626.conjWirtingerDeriv_ofReal_deWeightedSINR`
     (`PhaseOptAndConvergence.lean`).
   - Counterexample: `Papers.arxiv_2107_02626.errata_appendixA_eq20_missing_pk_in_denom_counterexample`
     (`PhaseOptAndConvergence.lean`) verifies at $p_k = 2, \eta_k = 1, \kappa_{\mathrm{UE}} = 1, \delta_k = 1$
     that the exact derivative is $\frac{2}{9}$ whereas the printed prefactor gives
     $\frac{1}{2} \neq \frac{2}{9}$.

5. **Sign, outer prefactor, and path-loss factor on the final sum of Lemma 3**
   (Section IV, Lemma 3, Eq. (25) and Appendix A, Eq. (31); `arXiv:2107.02626v1`): Expanding
   Appendix A Eq. (31) and substituting into Appendix A Eq. (27) gives a $+$ sign (from multiplying
   two minus signs), multiplies the final $\partial \delta_i / \partial \phi_n^*$ sum by the outer
   chain-rule prefactor $\frac{p_k}{\eta_k M (1 + \kappa_{\mathrm{UE}} p_k \delta_k)^2}$, and
   carries no extra $\beta_{2,i}$ factor since $\mathbf{R}_i$ is not differentiated in that term.
   - Repaired statements: `Papers.arxiv_2107_02626.lemma3_conjWirtingerDeriv_tauStar_eq` and
     `Papers.arxiv_2107_02626.lemma3_conjWirtingerDeriv_tauStar_trueDE_eq`
     (`PhaseOptAndConvergence.lean`).
   - Counterexample: `Papers.arxiv_2107_02626.errata_lemma3_eq19_last_term_counterexample`
     (`PhaseOptAndConvergence.lean`) constructs via the implicit function theorem a differentiable
     local fixed-point map $\boldsymbol{\delta} : \mathbb{C}^2 \to \mathbb{R}^2$ on a consistent
     $M = 2, N = 2, K = 2$ system, proving that the true Wirtinger derivative
     $\partial \bar{\tau}^\star / \partial \phi_0^*$ and `lemma3RepairedRhs` both equal
     $\frac{2}{7}$ whereas `lemma3LiteralEq19Rhs` evaluates to $\frac{3}{28} \neq \frac{2}{7}$.

6. **Asymptotic almost-sure convergence without external Borel–Cantelli hypothesis and coupled alternating optimization**
   (Section IV, Footnote 4, Lemma 2, and alternating optimization; `arXiv:2107.02626v1`):
   - `Papers.arxiv_2107_02626.footnote4_rxDistortion_ae_tendsto` and
     `Papers.arxiv_2107_02626.lemma2_deSINR_ae_tendsto` (`ReceiverAndDE.lean`) prove almost-sure
     convergence as $M \to \infty$ unconditionally under standard Lean axioms (discharging
     $\sum_M M^{-2} < \infty$ internally via $p$-series summability), with
     `*_of_strictMono` and `*_seq` variants retained for arbitrary antenna sequences.
   - `Papers.arxiv_2107_02626.alternating_optimization_P1_converges` (`AlternatingOpt.lean`)
     couples the IRS phase iterates $\boldsymbol{\phi}^{(t)}$ directly into the channel vectors
     $\mathbf{h}_j(\boldsymbol{\phi}^{(t)})$ via `compositeChannel`, retaining
     `alternating_optimization_P1_fixedChannel_converges` for fixed-channel iterations.

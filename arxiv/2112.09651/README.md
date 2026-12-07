# Data Privacy and Utility Trade-Off Based on Mutual Information Neural Estimator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework and theorems of Qihong Wu, Jinchuan Tang,
Shuping Dang, and Gaojie Chen, *"Data Privacy and Utility Trade-Off Based on Mutual Information
Neural Estimator"* (`arXiv:2112.09651v1`).

Two source presentation discrepancies in `bare_jrnl.tex`
(`arXiv:2112.09651v1`) are resolved via proved counterexamples and sharp repaired formulations under
standard Lean axioms; see `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Data Privacy and Utility Trade-Off Based on Mutual Information Neural Estimator*
- **Author(s)**: Qihong Wu, Jinchuan Tang, Shuping Dang, Gaojie Chen
- **Copyright**: Copyright © 2021 Qihong Wu, Jinchuan Tang, Shuping Dang, Gaojie Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.09651 (`arXiv:2112.09651v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2112_09651` across five submodules:

1. **System Model and Markov Chain $S \to X \to Y$ (Section II, Fig. 1)**:
   - Measure-theoretic formulation of the privacy mechanism $S \to X \to Y$ for a prior joint
     distribution $\rho$ on $S \times X$ and a Markov transition kernel $\kappa : X \leadsto Y$,
     yielding the induced joint distributions `privacyMechanismJointSY` on $S \times Y$ and
     `privacyMechanismJointXY` on $X \times Y$.
   - Data processing inequalities $I(S; Y) \le I(S; X)$
     (`mutualInfo_privacyMechanismJointSY_le_source`) and $I(S; Y) \le I(X; Y)$
     (`mutualInfo_privacyMechanismJointSY_le_utility`,
     `mutualInfo_privacyMechanismJointSY_le_utility_of_standardBorel`), together with vanishing
     privacy leakage $I(S; Y) = 0$ under input-independent output mechanisms
     (`mutualInfo_privacyMechanismJointSY_const`).
2. **Logarithmic Inference Threat Model (Section III-A, Eqs. 1–6)**:
   - Expected logarithmic inference cost `priorExpectedLogLoss` (in nats) and
     `priorExpectedLogLossBits` (in base-$2$ bits, valued in `ℝ≥0∞` so zero-probability belief
     support mismatches preserve $+\infty$ via `logLoss_apply_eq_zero` / `logLossBits_apply_eq_zero`),
     unique optimality of the true prior belief $q_0^* = P_S$, and attainment of the Shannon entropy
     $H(S)$ (`isLeast_priorExpectedLogLoss`, `priorExpectedLogLoss_eq_pmfShannonEntropy_iff`,
     `sInf_range_priorExpectedLogLossBits`).
   - Pointwise optimal posterior belief $q_y^* = P_{S \mid Y = y}$ (`posteriorBelief`) after
     observing published data $Y = y$, and the identity equating expected minimum posterior
     logarithmic loss across $Y$ to conditional Shannon entropy $H(S \mid Y)$
     (`expectedMinPosteriorLogLoss_eq_condEntropyReal`,
     `expectedMinPosteriorLogLossBits_eq_condEntropyBits_of_opt`).
   - Expected inference cost gain identity $\Delta C = H(S) - H(S \mid Y) = I(S; Y) =
     D_{\mathrm{KL}}(P_{S,Y} \parallel P_S \otimes P_Y)$ in nats and bits
     (`inferenceCostGain_eq_toReal_mutualInfo`, `inferenceCostGain_eq_toReal_klDiv`,
     `inferenceCostGainBits_eq_toReal_mutualInfoBits`, `inferenceCostGainBits_toMeasure_eq_sub`),
     non-negativity (`inferenceCostGain_nonneg`, `inferenceCostGainBits_nonneg`), vanishing
     characterization via statistical independence (`inferenceCostGain_eq_zero_iff`,
     `inferenceCostGainBits_eq_zero_iff`, `inferenceCostGainRV_eq_zero_iff_indepFun`), and
     intended-domain non-vacuity (`exists_inferenceCostGainBits_pos_and_zero`).
3. **Donsker–Varadhan Representation and Mutual Information Neural Estimator (Section III-B &
   Appendix, Eqs. 7–12, 15–17, Theorem 1, Definition 1, Algorithm 1)**:
   - Extended `ℝ≥0∞`-valued base-$2$ KL divergence and mutual information (`klDivBits`,
     `mutualInfoBits`) and their Radon–Nikodym and density formulas
     (`toReal_klDivBits_eq_integral_logb`, `toReal_mutualInfoBits_withDensity_eq_integral`).
   - Step-by-step formalization of the Appendix proof of the Donsker–Varadhan variational lower
     bound via the exponentially tilted Gibbs measure $G = Q.\mathrm{tilted}(T)$: the
     log-likelihood ratio identity (`integral_sub_log_integral_exp_eq_integral_llr_tilted`,
     Eq. 15), the exact variational gap identity
     $\Delta = D_{\mathrm{KL}}(P \parallel Q) - (\mathbb{E}_P[T] - \log \mathbb{E}_Q[e^T]) =
     D_{\mathrm{KL}}(P \parallel G)$ (`dvGap_eq_toReal_klDiv_tilted`, Eq. 16), and the resulting
     Donsker–Varadhan inequality with equality iff $P = Q.\mathrm{tilted}(T)$
     (`integral_sub_log_integral_exp_le_toReal_klDiv`,
     `integral_sub_log_integral_exp_eq_toReal_klDiv_iff`, Eq. 17).
   - Full Donsker–Varadhan supremum representation of Kullback–Leibler divergence over all
     integrable functions (`klDiv_eq_iSup_dv` in nats, `klDivBits_eq_iSup_dv_rpow_two` and
     `klDivBits_eq_iSup_dv_scaled` in base-$2$ bits, Theorem 1 / Eq. 9), function-family lower
     bounds (`iSup_family_dv_le_klDiv`, `iSup_family_dv_rpow_two_le_klDivBits`, Eq. 10), and
     neural-network parameterized mutual information lower bounds (`neuralMutualInfoBound`,
     `neuralMutualInfoBoundBits`, `neuralMutualInfoBound_le_mutualInfo`,
     `neuralMutualInfoBoundBits_le_mutualInfoBits`, Eq. 11).
   - Empirical MINE objective and estimator in nats and base-$2$ bits (`mineObjective`,
     `mineEstimator`, `mineObjectiveBits`, `mineEstimatorBits`, Definition 1 / Eq. 12) built on
     canonical `TauCeti.Probability.empiricalMeasureOfFintype`, identification with the empirical
     Donsker–Varadhan functional (`mineObjective_eq_empirical_dv`, `mineObjectiveBits_eq_empirical_dv`),
     upper bounds by empirical KL divergence and empirical mutual information
     (`mineEstimator_le_klDiv_empirical`, `mineEstimator_le_mutualInfo_empirical`,
     `mineEstimatorBits_le_klDivBits_empirical`, `mineEstimatorBits_le_mutualInfoBits_empirical`),
     and non-degenerate positivity witness (`exists_neuralMutualInfoBound_and_mineEstimator_pos`).
4. **Privacy-Utility Trade-Off Formulations and Analytical Channel Properties (Section III-C,
   Eqs. 13–14, and Section IV-B/C/D)**:
   - Measure-theoretic and discrete primal privacy funnel $\inf_{E[d(X,Y)] \le D} I(S; Y)$
     (`measurePrimalPrivacyFunnel`, `primalPrivacyFunnel`, Eq. 13; objective identification
     `discretePrivacyLeakageNat_eq_inferenceCostGain`): non-negativity, antitonicity in the
     distortion budget $D$ (`measurePrimalPrivacyFunnel_anti`, `primalPrivacyFunnel_anti`),
     convexity of privacy leakage in the channel kernel (`discretePrivacyLeakageNat_channelMix_le`,
     `convexOn_primalPrivacyFunnel`), reduction to Shannon's rate-distortion function when $S = X$
     (`primalPrivacyFunnel_diag_eq_rateDistortion`), and non-degenerate binary witnesses
     (`exists_primalPrivacyFunnel_pos_and_zero`, `exists_nontrivial_measurePrimalPrivacyFunnel`).
   - Dual MINE and exact privacy-utility trade-offs $T_\epsilon(X; Y) = \sup_{I(S; Y) \le \epsilon}
     I(X; Y)$ in nats, base-$2$ bits, and finite-sample empirical form
     (`minePrivacyUtilityTradeOff`, `minePrivacyUtilityTradeOffBits`,
     `measurePrivacyUtilityTradeOff`, `measurePrivacyUtilityTradeOffBits`,
     `exactPrivacyUtilityTradeOff`, `empiricalMinePrivacyUtilityTradeOffBits`, Eq. 14): monotonicity
     in the privacy budget $\epsilon$ (`minePrivacyUtilityTradeOff_mono`,
     `minePrivacyUtilityTradeOffBits_mono`, `measurePrivacyUtilityTradeOff_mono`,
     `measurePrivacyUtilityTradeOffBits_mono`, `exactPrivacyUtilityTradeOff_mono`,
     `empiricalMinePrivacyUtilityTradeOffBits_mono`), exact-to-MINE feasibility relaxation
     (`exactPrivacyFeasibleKernels_subset_mine`, `exactPrivacyFeasibleKernelsBits_subset_mineBits`,
     `empiricalExactFeasibleMapsBits_subset_mineBits`), bridge from finite-sample empirical maps
     to Markov-kernel base-$2$ MINE (`empiricalMinePrivacyUtilityTradeOffBits_le_minePrivacyUtilityTradeOffBits`),
     source-entropy upper bound (`exactPrivacyUtilityTradeOff_le_entropy`), zero-budget statistical
     independence (`mem_exactPrivacyFeasibleKernels_zero_iff_indep`,
     `mem_exactDiscretePrivacyFeasibleSet_zero_iff_indep`), and non-degenerate binary separation
     (`exists_nontrivial_privacy_utility_tradeoff`, `exists_nontrivial_measurePrivacyUtilityTradeOff`,
     `exists_nontrivial_minePrivacyUtilityTradeOff`,
     `exists_nontrivial_measurePrivacyUtilityTradeOffBits`,
     `exists_nontrivial_minePrivacyUtilityTradeOffBits`,
     `exists_nontrivial_empiricalMinePrivacyUtilityTradeOffBits`).
   - Analytical Gaussian and Laplacian sensitivity properties from Section IV-C/D on canonical
     `ProbabilityTheory.gaussianReal`, `TauCeti.Probability.laplaceMeasure`, and `Kernel ℝ ℝ`:
     exact measure-theoretic AWGN mutual information
     $I(X; X + Z) = \frac{1}{2}\ln(1 + v_X / v_Z)$
     (`mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel`), invariance under signal and
     noise mean shifts (`mutualInfo_gaussianAdditiveKernel_mean_invariant`,
     `mutualInfo_gaussianAdditiveKernel_noiseMean_invariant`, `klDiv_gaussianReal_shift`), strict
     monotonicity in signal variance (`mutualInfo_gaussianAdditiveKernel_strictMono_signalVar`),
     strict antitonicity in Gaussian noise variance
     (`mutualInfo_gaussianAdditiveKernel_strictAnti_noiseVar`,
     `mutualInfo_gaussianAdditiveKernel_paper_std_lt`), continuous Gaussian privacy-mechanism
     witness (`exists_continuous_gaussian_privacy_mechanism_witness`), and Laplacian shift
     invariance and strict scale antitonicity (`mutualInfo_laplaceAdditiveKernel_noiseMean_invariant`,
     `klDiv_laplaceAdditiveKernel_apply_shift`, `klDiv_laplaceAdditiveKernel_apply_strictAnti_scale`).
     Empirical neural-network training curves in Section IV (Figures 4–9 and Table II training
     hyperparameters) are numerical simulation experiments outside formal scope.

## Formalization Notes

When formalizing `bare_jrnl.tex` (`arXiv:2112.09651v1`), two minor
typographical/convention discrepancies were encountered and resolved via proved counterexamples
(with standing-hypothesis non-vacuity witnesses) and repaired formulations:

1. **Mixed base-$2$ logarithm and base-$e$ exponential in Theorem 1 / Eq. (9) (`bare_jrnl.tex:648–653`), Eq. (10) (`bare_jrnl.tex:660–663`), Eq. (11) (`bare_jrnl.tex:667–669`), Definition 1 / Eq. (12) (`bare_jrnl.tex:674–676`), and Appendix Eqs. (15)–(17) (`bare_jrnl.tex:1001–1028`, `arXiv:2112.09651v1`)**:
   - The source text writes $D_{\mathrm{KL}}(P \parallel Q) = \sup_{T : \Omega \to \mathbb{R}} E_P[T] - \log_2(E_Q[e^T])$, and the Appendix derivation at `bare_jrnl.tex:1007` rewrites $E_P[T(x) - \log_2(Z)]$ as $E_P[\log_2 e^{T(x)} - \log_2(Z)]$ (with an additional copy-paste typo at `bare_jrnl.tex:1019` writing $Q(x)$ in the denominator of $\int P(x)\log_2(P(x)/Q(x))\,\mathrm{d}x = D_{\mathrm{KL}}(P \parallel G)$). Because $\log_2(e^{T(x)}) = T(x)/\ln 2 \neq T(x)$ for $T(x) \neq 0$, mixing unscaled $E_P[T]$ with $\log_2(E_Q[e^T])$ breaks the variational upper bound and makes the supremum $+\infty$ even at $P = Q$.
   - **Proved counterexamples & non-vacuity witness**: `Papers.arxiv_2112_09651.literal_mixedBase_dv_counterexample` (constant $T \equiv -1$ yields $\mathbb{E}_P[-1] - \log_2 \mathbb{E}_P[e^{-1}] = (\ln 2)^{-1} - 1 > 0$ despite $D_{\mathrm{KL}}(P \parallel P) = 0$), `Papers.arxiv_2112_09651.literal_mixedBase_dv_unbounded` (the literal mixed-base supremum exceeds every real threshold $M \in \mathbb{R}$ when $P = Q$), and `Papers.arxiv_2112_09651.exists_literal_mixedBase_dv_counterexample_witness` (instantiating `[IsProbabilityMeasure P]` on `uniformBoolMeasure`).
   - **Repaired statements & dependents**: `Papers.arxiv_2112_09651.klDiv_eq_iSup_dv` (natural base, matching Belghazi et al. and `InformationTheory.klDiv`), `Papers.arxiv_2112_09651.klDivBits_eq_iSup_dv_rpow_two` (consistent base $2$ via $2^T$), `Papers.arxiv_2112_09651.klDivBits_eq_iSup_dv_scaled` (scaled linear term $T / \ln 2$), Appendix tilted-measure proof (`Papers.arxiv_2112_09651.integral_sub_log_integral_exp_eq_integral_llr_tilted`, `Papers.arxiv_2112_09651.dvGap_eq_toReal_klDiv_tilted`, `Papers.arxiv_2112_09651.integral_sub_log_integral_exp_le_toReal_klDiv`), function-family and neural bounds (`Papers.arxiv_2112_09651.iSup_family_dv_le_klDiv`, `Papers.arxiv_2112_09651.iSup_family_dv_rpow_two_le_klDivBits`, `Papers.arxiv_2112_09651.neuralMutualInfoBound_le_mutualInfo`, `Papers.arxiv_2112_09651.neuralMutualInfoBoundBits_le_mutualInfoBits`), and downstream trade-off results in `PrivacyUtilityTradeOff.lean` and `EmpiricalPrivacyTradeOff.lean`.

2. **Same-sample joint index in the log-partition sum of Algorithm 1 (Step 3, `bare_jrnl.tex:703–705`) and Algorithm 2 (Step 6, `bare_jrnl.tex:755–757`, `arXiv:2112.09651v1`)**:
   - In Algorithm 1, Step 1 draws $k$ joint minibatch samples $(s^{(1)}, y^{(1)}), \dots, (s^{(k)}, y^{(k)}) \sim P_{SY}$ and Step 2 draws marginal samples $\bar{y}^{(1)}, \dots, \bar{y}^{(n)} \sim P_Y$, matching Definition 1 (`bare_jrnl.tex:675`) where the second expectation uses $P_S^{(n)} \otimes \hat{P}_Y^{(n)}$. Step 3 (`bare_jrnl.tex:704`), however, writes $y^{(i)}$ instead of $\bar{y}^{(i)}$ inside the exponential sum (and similarly $(x^{(i)}, y^{(i)})$ in Algorithm 2, `bare_jrnl.tex:756`). Under any consistent logarithm base, Jensen's inequality forces that same-sample difference to be $\le 0$ for every test function $T_\theta$.
   - **Proved counterexamples & non-vacuity witness**: `Papers.arxiv_2112_09651.alg1_sameSample_objective_nonpos`, `Papers.arxiv_2112_09651.alg1_sameSample_objective_lt_zero`, `Papers.arxiv_2112_09651.alg1_sameSample_objective_rpow_two_nonpos`, `Papers.arxiv_2112_09651.alg1_sameSample_objective_rpow_two_lt_zero`, and `Papers.arxiv_2112_09651.exists_alg1_sameSample_objective_lt_zero_witness`.
   - **Repaired statements**: `Papers.arxiv_2112_09651.mineObjective`, `Papers.arxiv_2112_09651.mineEstimator`, `Papers.arxiv_2112_09651.mineObjectiveBits`, and `Papers.arxiv_2112_09651.mineEstimatorBits` formalize Definition 1 over the product of empirical marginals, proving `mineObjective_eq_empirical_dv`, `mineObjectiveBits_eq_empirical_dv`, `mineEstimator_le_klDiv_empirical`, `mineEstimator_le_mutualInfo_empirical`, `mineEstimatorBits_le_klDivBits_empirical`, `mineEstimatorBits_le_mutualInfoBits_empirical`, and `exists_neuralMutualInfoBound_and_mineEstimator_pos`.

## Section-to-Module Mapping

| Source Section (`arXiv:2112.09651v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II (Fig. 1) | `Papers/arxiv_2112_09651/PrivacyUtilityTradeOff.lean` | `privacyMechanismJointSY`, `privacyMechanismJointXY`, `mutualInfo_privacyMechanismJointSY_le_source`, `mutualInfo_privacyMechanismJointSY_le_utility`, `mutualInfo_privacyMechanismJointSY_le_utility_of_standardBorel`, `mutualInfo_privacyMechanismJointSY_const` |
| Section III-A (Eqs. 1–6) | `Papers/arxiv_2112_09651/InferenceMetric.lean` | `logLoss`, `logLossBits`, `logLoss_apply_eq_zero`, `priorExpectedLogLoss`, `priorExpectedLogLossBits`, `isLeast_priorExpectedLogLoss`, `priorExpectedLogLoss_eq_pmfShannonEntropy_iff`, `posteriorBelief`, `expectedMinPosteriorLogLoss_eq_condEntropyReal`, `inferenceCostGain`, `inferenceCostGainBits`, `inferenceCostGain_eq_toReal_mutualInfo`, `inferenceCostGain_eq_toReal_klDiv`, `inferenceCostGainBits_toMeasure_eq_sub`, `exists_inferenceCostGainBits_pos_and_zero` |
| Section III-B & Appendix (Eqs. 7–12, 15–17, Theorem 1, Definition 1, Algorithm 1) | `Papers/arxiv_2112_09651/InferenceMetric.lean`, `Papers/arxiv_2112_09651/MutualInformationEstimator.lean` | `klDivBits`, `mutualInfoBits`, `integral_sub_log_integral_exp_eq_integral_llr_tilted`, `dvGap`, `dvGap_eq_toReal_klDiv_tilted`, `integral_sub_log_integral_exp_le_toReal_klDiv`, `literal_mixedBase_dv_counterexample`, `literal_mixedBase_dv_unbounded`, `exists_literal_mixedBase_dv_counterexample_witness`, `klDiv_eq_iSup_dv`, `klDivBits_eq_iSup_dv_rpow_two`, `klDivBits_eq_iSup_dv_scaled`, `iSup_family_dv_le_klDiv`, `neuralMutualInfoBound`, `neuralMutualInfoBoundBits`, `neuralMutualInfoBound_le_mutualInfo`, `mineObjective`, `mineEstimator`, `mineObjectiveBits`, `mineEstimatorBits`, `mineEstimator_le_klDiv_empirical`, `mineEstimator_le_mutualInfo_empirical`, `mineEstimatorBits_le_mutualInfoBits_empirical`, `alg1_sameSample_objective_nonpos`, `alg1_sameSample_objective_lt_zero`, `alg1_sameSample_objective_rpow_two_nonpos`, `alg1_sameSample_objective_rpow_two_lt_zero`, `exists_alg1_sameSample_objective_lt_zero_witness` |
| Section III-C (Eqs. 13–14) & Section IV-B/C/D | `Papers/arxiv_2112_09651/PrivacyUtilityTradeOff.lean`, `Papers/arxiv_2112_09651/EmpiricalPrivacyTradeOff.lean`, `Papers/arxiv_2112_09651/GaussianPrivacyChannel.lean` | `measurePrimalPrivacyFunnel`, `primalPrivacyFunnel`, `discretePrivacyLeakageNat_eq_inferenceCostGain`, `primalPrivacyFunnel_anti`, `primalPrivacyFunnel_diag_eq_rateDistortion`, `exists_nontrivial_measurePrimalPrivacyFunnel`, `minePrivacyUtilityTradeOff`, `minePrivacyUtilityTradeOff_mono`, `minePrivacyUtilityTradeOffBits`, `minePrivacyUtilityTradeOffBits_mono`, `measurePrivacyUtilityTradeOff`, `measurePrivacyUtilityTradeOffBits`, `empiricalExactFeasibleMapsBits`, `empiricalMineFeasibleMapsBits`, `empiricalMinePrivacyUtilityTradeOffBits`, `empiricalMinePrivacyUtilityTradeOffBits_mono`, `empiricalMinePrivacyUtilityTradeOffBits_le_minePrivacyUtilityTradeOffBits`, `exactPrivacyUtilityTradeOff`, `exactPrivacyUtilityTradeOff_mono`, `mem_exactPrivacyFeasibleKernels_zero_iff_indep`, `exists_nontrivial_measurePrivacyUtilityTradeOff`, `exists_nontrivial_minePrivacyUtilityTradeOff`, `exists_nontrivial_measurePrivacyUtilityTradeOffBits`, `exists_nontrivial_minePrivacyUtilityTradeOffBits`, `exists_nontrivial_empiricalMinePrivacyUtilityTradeOffBits`, `gaussianAdditiveKernel`, `mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel`, `mutualInfo_gaussianAdditiveKernel_mean_invariant`, `mutualInfo_gaussianAdditiveKernel_noiseMean_invariant`, `mutualInfo_gaussianAdditiveKernel_strictAnti_noiseVar`, `mutualInfo_gaussianAdditiveKernel_paper_std_lt`, `exists_continuous_gaussian_privacy_mechanism_witness`, `laplaceAdditiveKernel`, `mutualInfo_laplaceAdditiveKernel_noiseMean_invariant`, `klDiv_laplaceAdditiveKernel_apply_strictAnti_scale`, `exists_nontrivial_privacy_utility_tradeoff` |

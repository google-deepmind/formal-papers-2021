# Advantages of NOMA for Multi-User BackCom Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Advantages of NOMA for Multi-User BackCom Networks*
- **Author(s)**: Zhiguo Ding, H. Vincent Poor
- **Copyright**: Copyright © 2021 Zhiguo Ding, H. Vincent Poor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14830 (`arXiv:2105.14830v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope and Verification

This formalization covers the analytical system models, expectation identities, matrix pre-whitening and QR factorizations, successive interference cancellation (SIC) sum-capacity derivations, convex optimization formulations, closed-form special-function expectations, asymptotic approximations, analytical parameter monotonicity, and NOMA-versus-OMA throughput dominance results of `arXiv:2105.14830v1` across:

- **Section 2** (Full-duplex SDMA ambient BackCom downlink and uplink system model and interference expectation),
- **Section 3.1** (Approach I: noise pre-whitening, MMSE/SIC detector SINR-to-rate derivation, uplink MAC sum capacity, SIC order invariance, Problem `(P1)` convexity/concavity/attainment, Remarks 1–3, and NOMA-versus-OMA dominance),
- **Section 3.2 & Appendix A** (Approach II: rectangular QR detection for $M \le N$, backward-substitution SIC, Problem `(P2)`/`(P3)` closed-form ergodic rate equivalence via the exponentially scaled exponential integral $\mathcal{E}(x) = e^{1/x} E_1(1/x)$, Lemma 1 concavity and attainment via second-derivative calculus, Remark 4 incomplete-gamma small-$x$ approximation bounds, and Remark 5 QR-SIC suboptimality relative to MAC sum capacity and overloaded $M > N$ nullspace and upper-triangular equalizer obstruction),
- **Section 4** (OFDMA ambient BackCom system model, interference expectation, subcarrier pre-whitening, stacked MAC sum capacity, MMSE-SIC detector SINR-to-rate derivation, SIC order invariance, Problem `(P4)` concavity/attainment, and OFDMA-NOMA versus OMA dominance), and
- **Section 5** (Subcarrier-normalized sum-rate metric, analytical reflection-coefficient monotonicity and self-interference antitonicity, and concrete non-degenerate SDMA, QR-suboptimality, overloaded $M > N$, OFDMA, and probability-space expectation witnesses; the empirical MATLAB Monte Carlo simulation plots in Figs. 1–3 are numerical plots outside formal proof scope, while the underlying rate metrics and qualitative monotonicity/dominance trends are proved analytically).

All definitions and theorems are checked in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

---

## Module Overview and Source Correspondence

| Source Reference (`arXiv:2105.14830v1`) | Lean Module | Key Declarations (`Papers.arxiv_2105_14830`) |
| :--- | :--- | :--- |
| Sec. 2: SDMA broadcast signal $\mathbf{s}_0$, eq. (1) $y_k$, eq. (2) $\mathbf{y}_{\mathrm{BS}}$ | [`SDMAModel.lean`](Papers/arxiv_2105_14830/SDMAModel.lean) | `SDMABackComSystem`, `broadcastSignal`, `downlinkInterference`, `downlinkRxSignal`, `uplinkBSObservation` |
| Sec. 2: Backscatter interference power $\mathcal{E}_{x_k, s_m}\{I I^*\}$ & downlink rate $R_k^{\mathrm{D}}$ | [`SDMAModel.lean`](Papers/arxiv_2105_14830/SDMAModel.lean) | `integral_normSq_downlinkInterference`, `downlinkInterferencePower`, `downlinkSINR`, `downlinkRate` |
| Sec. 3.1: Noise-plus-SI covariance & pre-whitening, eq. (3) | [`SDMAModel.lean`](Papers/arxiv_2105_14830/SDMAModel.lean) | `noiseSICovariance`, `posDef_noiseSICovariance`, `preWhiteningMatrix`, `preWhiteningMatrix_mul_noiseSICovariance_mul_conjTranspose`, `whitenedChannelVec`, `whitenedChannelMatrix`, `powerAllocDiag`, `preWhitening_uplinkBSObservation_eq` |
| Sec. 3.1: MMSE/SIC detector, SIC rates $R_m^{\mathrm{MAC}}$, eq. (4), sum capacity $R_{\mathrm{sum}}^{\mathrm{MAC}}$, eq. (5), order invariance | [`SDMAModel.lean`](Papers/arxiv_2105_14830/SDMAModel.lean) | `macCovTerm`, `macInterferenceNoiseCov`, `posDef_macInterferenceNoiseCov`, `macEffectiveSignalVec`, `macSICDetector`, `macSICDetectorSINR`, `macDeviceRate`, `macDeviceRate_eq_logb_one_add_detector_sinr`, `macDeviceRate_last`, `macDeviceRatePerm`, `macSumCapacity`, `sum_macDeviceRate_eq_macSumCapacity`, `sum_macDeviceRatePerm_eq_macSumCapacity`, `macSumCapacity_eq_logb_det_re_one_add_mul` |
| Sec. 3.1 & Sec. 5: Problem `(P1)`, target-rate QoS threshold, Remark 1, NOMA vs. OMA dominance, reflection & $\alpha$ monotonicity | [`SDMAModel.lean`](Papers/arxiv_2105_14830/SDMAModel.lean) | `sdmaFeasibleSet`, `downlinkRate_ge_iff_interference_le`, `convex_sdmaFeasibleSet`, `isCompact_sdmaFeasibleSet`, `concaveOn_macSumCapacity`, `concaveOn_macSumCapacity_feasible`, `exists_isMaxOn_macSumCapacity`, `omaSumRate`, `omaSumRate_eq_sum_logb_one_add_normSq`, `omaSumRate_le_macSumCapacity`, `withSIFactor`, `macSumCapacity_mono_reflection`, `macSumCapacity_anti_siFactor` |
| Sec. 3.2: Rectangular QR factorization $\tilde{\mathbf{H}} = \mathbf{Q}\mathbf{R}$, eq. (6), backward-substitution SIC, eq. (7) | [`QRDesign.lean`](Papers/arxiv_2105_14830/QRDesign.lean) | `SDMABackComSystem.exists_qr_decomposition`, `SDMABackComSystem.qrDetectedObservation_eq`, `SDMABackComSystem.qrWhitenedNoise_covariance_eq_one`, `SDMABackComSystem.qrUpperTriangular_sic_residual`, `normSq_diag_eq_re_sq_of_nonneg`, `SDMABackComSystem.qrDeviceRate`, `SDMABackComSystem.qrDeviceRate_eq_re_sq`, `SDMABackComSystem.qrSumRate` |
| Sec. 3.2: Ergodic QR sum rate, eq. (8), Problem `(P2)`, eqs. (9)–(13), Problem `(P3)` equivalence | [`QRDesign.lean`](Papers/arxiv_2105_14830/QRDesign.lean) | `SDMABackComSystem.qrErgodicDeviceRate`, `SDMABackComSystem.qrErgodicDeviceRate_eq_integral_Ioi_sub`, `SDMABackComSystem.qrErgodicSumRate`, `SDMABackComSystem.qrProblemP3Objective`, `SDMABackComSystem.qrErgodicSumRate_eq_logb_exp_mul_qrProblemP3Objective`, `SDMABackComSystem.integrable_qrDeviceRate_broadcast`, `SDMABackComSystem.integral_log_qrDeviceSNR_broadcast_eq`, `SDMABackComSystem.integral_qrDeviceRate_broadcast_eq`, `SDMABackComSystem.integral_qrSumRate_broadcast_eq`, `SDMABackComSystem.isMaxOn_expected_qrSumRate_iff_isMaxOn_qrProblemP3Objective` |
| Sec. 3.2 & App. A: Lemma 1 concavity/attainment, eqs. (21)–(25) | [`QRDesign.lean`](Papers/arxiv_2105_14830/QRDesign.lean) | `appendixA_u`, `appendixA_g`, `appendixA_firstDeriv_expScaledE1`, `appendixA_secondDeriv_expScaledE1`, `appendixA_secondDeriv_eq_mul_u`, `appendixA_hasDerivAt_u`, `appendixA_helper_g_nonneg`, `appendixA_u_nonpos`, `appendixA_secondDeriv_neg`, `SDMABackComSystem.concaveOn_qrProblemP3Objective`, `SDMABackComSystem.concaveOn_qrProblemP3Objective_feasible`, `SDMABackComSystem.concaveOn_qrErgodicDeviceRate`, `SDMABackComSystem.concaveOn_qrErgodicSumRate`, `SDMABackComSystem.concaveOn_qrErgodicSumRate_feasible`, `SDMABackComSystem.exists_isMaxOn_qrErgodicSumRate` |
| Sec. 3.2: Remark 4 incomplete-gamma small-$x$ approximation, eqs. (14)–(15) | [`QRDesign.lean`](Papers/arxiv_2105_14830/QRDesign.lean) | `expScaledE1_eq_exp_mul_upperIncompleteGamma`, `abs_expScaledE1_sub_self_le_sq`, `tendsto_expScaledE1_div_zero`, `remark4_smallX_approx_witness` |
| Sec. 3.2 & Sec. 5: Remark 5 QR-SIC vs. MAC suboptimality, reflection monotonicity & overloading $M > N$ obstruction | [`QRDesign.lean`](Papers/arxiv_2105_14830/QRDesign.lean) | `SDMABackComSystem.qrSumRate_mono_reflection`, `SDMABackComSystem.qrErgodicSumRate_mono_reflection`, `SDMABackComSystem.qrSumRate_le_macSumCapacity`, `SDMABackComSystem.integrable_macSumCapacity_broadcast`, `SDMABackComSystem.qrErgodicSumRate_le_ergodicMacSumCapacity`, `SDMABackComSystem.overloaded_matrix_ker_nontrivial` |
| Sec. 4: OFDMA downlink signal, interference power & QoS rate, eq. (16) | [`OFDMAModel.lean`](Papers/arxiv_2105_14830/OFDMAModel.lean) | `OFDMABackComSystem`, `ofdmaDownlinkInterference`, `ofdmaDownlinkRxSignal`, `integral_normSq_ofdmaDownlinkInterference`, `ofdmaDownlinkSINR`, `ofdmaDownlinkRate`, `ofdmaDownlinkRate_ge_iff_interference_le` |
| Sec. 4: OFDMA uplink signal, eq. (17), subcarrier pre-whitening, eqs. (18)–(19) | [`OFDMAModel.lean`](Papers/arxiv_2105_14830/OFDMAModel.lean) | `ofdmaUplinkBSObservation`, `ofdmaSubcarrierNoiseVar`, `ofdmaWhiteningScale`, `ofdmaWhitenedNoise`, `ofdmaWhitenedSubcarrierVec`, `ofdmaWhitenedSubcarrierObs`, `ofdmaWhitenedChannelMatrix`, `ofdmaStackedWhitenedBS`, `ofdmaStackedWhitenedBS_eq`, `ofdmaWhitenedNoise_covariance_eq_one` |
| Sec. 4 & Sec. 5: OFDMA MMSE-SIC detector, MAC SIC rates, sum capacity, eq. (20), Problem `(P4)`, OMA dominance, normalized sum rate & monotonicity | [`OFDMAModel.lean`](Papers/arxiv_2105_14830/OFDMAModel.lean) | `ofdmaEffectiveChannelMatrix`, `ofdmaEffectiveChannelCol`, `ofdmaMACInterferenceNoiseCov`, `ofdmaMACSICDetector`, `ofdmaMACSICDetectorSINR`, `ofdmaMACDeviceRate`, `ofdmaMACDeviceRate_eq_logb_one_add_detector_sinr`, `ofdmaMACDeviceRate_last`, `ofdmaMACDeviceRatePerm`, `ofdmaMACSumCapacity`, `sum_ofdmaMACDeviceRate_eq_ofdmaMACSumCapacity`, `sum_ofdmaMACDeviceRatePerm_eq_ofdmaMACSumCapacity`, `ofdmaMACSumCapacity_eq_logb_det_re_one_add_mul`, `ofdmaNormalizedSumRate`, `ofdmaFeasibleSet`, `convex_ofdmaFeasibleSet`, `isCompact_ofdmaFeasibleSet`, `concaveOn_ofdmaMACSumCapacity`, `exists_isMaxOn_ofdmaMACSumCapacity`, `ofdmaOMASumRate`, `ofdmaOMASumRate_le_ofdmaMACSumCapacity`, `ofdmaMACSumCapacity_mono_reflection`, `ofdmaNormalizedSumRate_mono_reflection`, `OFDMABackComSystem.withSIFactor`, `ofdmaMACSumCapacity_anti_siFactor`, `ofdmaNormalizedSumRate_anti_siFactor` |
| Secs. 2–5: Non-degenerate SDMA, QR-SIC, strict suboptimality, overloaded $M > N$, OFDMA & probability-space witnesses | [`Witnesses.lean`](Papers/arxiv_2105_14830/Witnesses.lean) | `benchmarkSystem`, `benchmarkSystem_feasible_and_noma_gt_oma`, `qrBenchmarkSystem`, `qrBenchmarkSystem_qr_and_feasible`, `qrStrictSuboptWitness`, `qrStrictSuboptWitness_strict_subopt`, `overloadedMACWitness`, `overloadedMACWitness_feasible_ker_and_pos_capacity`, `nondegenerateOFDMAWitness`, `nondegenerateOFDMAWitness_feasible_and_noma_gt_oma`, `sdma_downlinkInterference_expectation_witness`, `ofdma_downlinkInterference_expectation_witness` |

---

## Formalization Notes

None.

---

## Notational Normalizations

Minor typographical slippages in the LaTeX source (`arXiv:2105.14830v1`) are normalized silently to their intended mathematical expressions:

- In the boundary displays for $m = M$ of $R_M^{\mathrm{MAC}}$ in Sections 3.1 and 4, the final conjugate-transpose vector $\tilde{\mathbf{h}}_m^H$ (resp. $\bar{\mathbf{h}}_m^H$) is regularized to $\tilde{\mathbf{h}}_M^H$ (resp. $\bar{\mathbf{h}}_M^H$).
- In Section 3.2, eq. (6) (``), left-multiplying $\tilde{\mathbf{y}}_{\mathrm{BS}} = \tilde{\mathbf{H}}\mathbf{D}\mathbf{s} + \tilde{\mathbf{n}}_{\mathrm{BS}}$ by $\mathbf{Q}^H$ produces noise term $\mathbf{Q}^H \tilde{\mathbf{n}}_{\mathrm{BS}}$ (written $\mathbf{Q}\tilde{\mathbf{n}}_{\mathrm{BS}}$ in the preprint display; both share covariance $\mathbf{I}_N$ since $\mathbf{Q}$ is unitary).
- In Problems `(P2)` and `(P3)`, the duplicated constraint reference `\eqref{1st:1}, \eqref{1st:1}` is normalized to include both the downlink interference bounds and the box constraints $0 \le \eta_m \le 1$.
- In Remark 4, eq. (15), the sign in $f(x) = -e^{1/x} E_i(-1/x) = e^{1/x}\Gamma(0, 1/x)$ (written $-e^{1/x}\Gamma(0, 1/x)$ in the display) is normalized to match $-E_i(-1/x) = \Gamma(0, 1/x) > 0$.
- In Section 4, the inline interference definition $I_o$ is normalized from $G_{m,k}^k$ to $G_{m,k}$ to match the received-signal equation directly above it.

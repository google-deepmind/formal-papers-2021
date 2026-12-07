# Capacity Region Bounds for the $K$-user Dispersive Nonlinear Optical WDM Channel with Peak Power Constraints

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Viswanathan Ramachandran, Gabriele Liga, Astrid Barreiro, and Alex Alvarado, *"Capacity Region Bounds for the K user Dispersive Nonlinear Optical WDM Channel with Peak Power Constraints"* (`arXiv:2110.09405v3`).

## Formalization Notes

The following notes document minor technical clarifications and conventions adopted in the Lean 4 formalization of `arXiv:2110.09405v3`:

1. **Interior boundary guards in Lemma 1 (Eq. (17))**: In Lemma 1, the upper bound Eq. (16) holds at every symbol index $i \in \{0, \dots, n-1\}$, whereas the constant-amplitude equality Eq. (17) ($|x_w[i-m]|^2 = P_w$ for all $m \in \mathcal{M}$) does not hold at boundary slots $i < M$ or $i + M \ge n$ because out-of-range symbols are zero-padded per Footnote 2 ($X_w[i-l] = 0$ for $i-l < 1$ or $i-l > n$). Consistent with Appendix A ($M \le l \le n - M$), the formalization adds the interior guards `M ≤ i.1` and `i.1 + M < n` to `interfererWeightedSum_eq_of_constAmp`, `nliPhaseShift_eq_max_of_constAmp`, and `nliPhaseShift_eq_max_of_psk` without weakening Theorems 1 or 2.
2. **Guard-interval scaling and closure in Definition 5 (Eq. (13))**: Because the perturbative channel model (Eq. (7)) has finite memory $2M$, concatenating length-$n_1$ and length-$n_2$ block codes (`concatWDMCode`) requires a $2M$-symbol guard interval, and integer blocklength rounding introduces small rate-rounding overhead. Direct block concatenation therefore yields achievability of $\theta \cdot \mathrm{timeShareTuple}(t, R_1, R_2)$ for all $\theta \in (0, 1)$ (`smul_timeShareTuple_isAchievable`), and membership of the exact convex combination in $\mathcal{C}_K$ (`timeShareTuple_mem_capacityRegion`, `convex_capacityRegion`) follows from the topological closure in Definition 2.
3. **Multi-user TIN region containment condition**: While the single-user TIN lower bound $L_k^{\mathrm{TIN}}$ (Eq. (15)) is strictly below $L_k$ (Eq. (22)) whenever $P_k > 0$ and XPM is positive (`tinLowerBoundRate_lt_lowerBoundRate`), the simultaneous multi-user TIN cube $\prod_k [0, L_k^{\mathrm{TIN}}]$ is not unconditionally contained in the time-sharing simplex $\mathcal{C}_{\mathrm{in}}$ (`timeSharingSimplex`): for instance, when XPM coupling vanishes ($c = 0$, $\sigma_{\mathrm{NLI}}^2 = 0$) and $K \ge 2$, the corner $(L_1^{\mathrm{TIN}}, \dots, L_K^{\mathrm{TIN}})$ has $\sum_k L_k^{\mathrm{TIN}} / L_k = K > 1$. The formalization states the sharp condition $\sum_k L_k^{\mathrm{TIN}} / L_k \le 1$ in `tinInnerBoundRegion_subset_timeSharingSimplex_of_sum_le_one` (and `mem_timeSharingSimplex_iff` guards by $\forall k,\, 0 < L_k$ to avoid $0/0$ division when $P_k = 0$).
4. **ASE noise variance convention ($\sigma_k^2$ per real quadrature)**: While Section II-A prose refers to $\sigma_k^2$ as the noise variance per complex dimension, Eqs. (15), (19), (22), (30), (36), and (44) all use $\sigma_k^2$ as the variance per real quadrature (total complex variance $2\sigma_k^2$). `wdmNoiseMeasure` adopts $\sigma_k^2$ per real quadrature ($\mathcal{CN}(0, 2\sigma_k^2)$), matching all rate expressions in the paper.

## Source & Attribution

- **Title**: *Capacity Region Bounds for the K user Dispersive Nonlinear Optical WDM Channel with Peak Power Constraints*
- **Author(s)**: Viswanathan Ramachandran, Gabriele Liga, Astrid Barreiro, Alex Alvarado
- **Copyright**: Copyright © 2021 Viswanathan Ramachandran, Gabriele Liga, Astrid Barreiro, Alex Alvarado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09405 (`arXiv:2110.09405v3`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all formal mathematical definitions, constructions, lemmas, theorems, and quantitative remarks in Sections I–III and Appendices A–C of the paper (conceptual Remarks 2 and 4 and the schematic Figure 3 in Example 2 have no standalone formal theorem statements and are omitted):

- Perturbative two-pulse collision coefficients $c_{k,w}^m = \gamma S_{k,w}^{0,m,m} \ge 0$, discrete-time finite-memory XPM channel model, ASE noise law, non-energy-preserving amplitude gain, and Example 1 ($K = 3$, $M = 2$).
- Peak-power-constrained multi-user block codes with non-cooperating decoders, average block error probability, achievable rate tuples, closed convex compact operational capacity region $\mathcal{C}_K$, single-user capacities $C_k$, and time-sharing achievability via guard-interval block concatenation.
- Lemma 1 (sliding-window optimal interferer bound) and Appendix A.
- Theorem 1 (genie-aided outer bound $\mathcal{C}_{\mathrm{out}}$) and Appendix B (Fano's inequality, Markov data processing, tensorization, 2D AM–GM covariance determinant bound, and Gaussian KL dominance).
- Theorem 2 (single-user achievability lower bound $C_k \ge L_k$) and Appendix C (constant-amplitude interferers, complex AWGN reduction, Shamai-type disk-uniform polar factorization, 2D Shannon–Stam–Lieb entropy power bound, and time-sharing simplex $\mathcal{C}_{\mathrm{in}}$).
- Remark 3 ($K = 1$ scalar capacity characterization), Remark 5 (universal $< \log_2 e$ gap and high-SNR $\log_2 e$ limit), treating interference as noise (TIN) baseline comparisons, and $16$-PSK constant-amplitude interferers.

Numerical split-step Fourier method (SSFM) fiber simulations, system parameter tables, and plotted dBm curves in Section IV are outside the formal deductive scope, except for the exact analytical baseline comparisons and PSK properties proved in `Remarks.lean`.

## Module Map

### Supporting General Channel-Capacity Library Module

- `PaperLib/InformationTheory/ChannelCapacity/ContinuousGaussian.lean`:
  Universe-polymorphic constellation quantization and measurable block-code pullback (`quantizedDiscreteChannel`, `exists_measurableBlockCode_of_quantized`), circular complex Gaussian and disk-uniform laws (`circularGaussianMeasure`, `diskUniformMeasure`), 2D Shannon–Stam–Lieb mutual-information bound (`circularAWGN_mutualInfo_diskUniform_ge`), and complex AWGN peak-power operational achievability (`isAchievableMaxRate_circularAWGN_of_lt_mutualInfo`).

### Paper Formalization Modules (`Papers.arxiv_2110_09405`)

- `Papers/arxiv_2110_09405/ChannelModel.lean`: Perturbative coefficients, `WDMChannelParams`, `physicalWDMChannelParams`, `nliPhaseShift`, `wdmSignalOutput`, `wdmNoiseMeasure`, `wdmOutputMeasure`, `wdmBlockOutputMeasure`, and `example1Params` / `example1_wdmSignalOutput_eq`.
- `Papers/arxiv_2110_09405/ChannelCodes.lean`: `WDMCode`, `msgCount`, `uniformMsgMeasure`, `wdmChannelKernelBlock`, `wdmJointMeasure`, and `wdmCodeErrorProb`.
- `Papers/arxiv_2110_09405/OperationalCapacity.lean`: `IsAchievableRateTuple`, `capacityRegion`, `downwardClosed_capacityRegion`, `isCompact_capacityRegion`, `singleUserCapacity`, `exists_mem_capacityRegion_eq_singleUserCapacity`, `IsInnerBound`, and `IsOuterBound`.
- `Papers/arxiv_2110_09405/TimeSharing.lean`: `timeShareTuple`, guard-interval block concatenation `concatWDMCode`, `timeShareTuple_mem_capacityRegion`, and `convex_capacityRegion`.
- `Papers/arxiv_2110_09405/OuterBoundLemma.lean`: `slidingWindow`, `interfererWeightedSum_le_sup_slidingWindow`, `interfererWeightedSum_le_of_satisfiesPeakPower`, `nliPhaseShift_eq_max_of_constAmp`, `complexToEuclidean2`, `wdmSingleOutputEuclideanLaw`, `det_covMatrix_wdmSingleOutputEuclideanLaw_le`, and `multivariateDiffEntropy_wdmSingleOutputEuclideanLaw_le`.
- `Papers/arxiv_2110_09405/InnerBound.lean`: `diskAmplitudePDF`, `diskAmplitudeMeasure_prod_diskPhaseMeasure_map_polarCoord`, `lowerBoundRate`, `wdmOutputMeasure_update_constAmpInterfererSignal`, `achievableRate_corner_of_lt`, `lowerBoundRate_le_singleUserCapacity`, `timeSharingSimplex`, `isInnerBound_timeSharingSimplex`, and `mem_timeSharingSimplex_iff`.
- `Papers/arxiv_2110_09405/OuterBound.lean`: `upperBoundRate`, `outerBoundRegion`, `klDiv_wdmOutputMeasure_le`, `multivariateDiffEntropy_sub_noise_le_upperBound`, `le_upperBoundRate_of_code`, `le_upperBoundRate_of_isAchievable`, `isOuterBound_outerBoundRegion`, `singleUserCapacity_le_upperBoundRate`, and `timeSharingSimplex_subset_outerBoundRegion`.
- `Papers/arxiv_2110_09405/Remarks.lean`: `mem_capacityRegion_iff_numUsers_one`, `upperBoundRate_sub_lowerBoundRate_lt_logb_exp`, `upperBoundRate_sub_lowerBoundRate_tendsto_atTop`, `normSq_wdmSignalOutput_gt`, `naiveLinearUpperBound_le_upperBoundRate`, `zeroInterfererLowerBound_le_lowerBoundRate`, `tinLowerBoundRate_lt_lowerBoundRate`, `tinInnerBoundRegion_subset_timeSharingSimplex_of_sum_le_one`, `pskSymbol_injective`, and `nliPhaseShift_eq_max_of_psk`.

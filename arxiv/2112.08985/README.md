# Effective Rate of RIS-aided Networks with Location and Phase Estimation Uncertainty

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Long Kong, Steven Kisseleff, Symeon Chatzinotas, Björn Ottersten, and Melike Erol-Kantarci
* **arXiv**: `arXiv:2112.08985v2` (https://arxiv.org/abs/2112.08985)
* **Namespace**: `Papers.arxiv_2112_08985`

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from: Long Kong, Steven Kisseleff, Symeon Chatzinotas,
Björn Ottersten, and Melike Erol-Kantarci, *"Effective Rate of RIS-aided Networks with Location and
Phase Estimation Uncertainty"*, `arXiv:2112.08985v2` (https://arxiv.org/abs/2112.08985). Original
paper copyright (c) 2021 the authors, licensed under **CC BY 4.0**
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.

## Scope & Verification

Every formalizable definition, signal and channel model, probability distribution, Meijer-$G$ /
Fox-$H$ integral transform, proposition, and remark in `arXiv:2112.08985v2` is formalized inside
`namespace Papers.arxiv_2112_08985` and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`
(`TauCeti.Analysis.SpecialFunctions.Beta`), and `PaperLib`
(`PaperLib.Analysis.SpecialFunctions.ModifiedBessel.*`,
`PaperLib.Analysis.FoxWright.{GeneralFoxH,MeijerG,MeijerGIdentities,MeijerGConvolutions}`)
carriers:

* **Sections I–III**: completely formalized from first principles, including the full signal and SNR
  algebra (`Eq. (1)–(2)`), polar-Rayleigh / complex-Gaussian / Gamma-Basset derivation of the
  cascaded gain law (`Eq. (4)–(5)`), planar HPPP annular spatial law on `EuclideanSpace ℝ (Fin 2)`
  for $0 \le R_1 < R_2$ (`Eq. (6)–(7)`), quotient pushforward laws for destination SNR, Proposition 1
  (`Eq. (3)`, `Eq. (8)`), Proposition 2 (`Eq. (9)–(10)`, `Eq. (12)`), and Remark 1 (`Eq. (13)–(14)`).
* **Remark 2 (`Eq. (15)`) clarification**: Remark 2's asymptotic convergence
  $\mathcal{R} - \mathcal{R}^\infty \to 0$ requires $1 < A$ and $1 < L$, omitted in
  `arXiv:2112.08985v2`. We formalize the sharp repaired theorem under $1 < A$ and $1 < L$, together
  with compiling counterexamples for $0 < A < 1$ (including Section IV Fig. 4 parameters), $A = 1$,
  and $L = 1$; see [Formalization Notes](#formalization-notes).
* **Section IV (Numerical Analysis)**: the Monte-Carlo plots (`10^6` runs in Figs. 2–4, 6) are
  empirical numerical evaluations outside formal proof scope, while the exact monotonicities in
  $\bar{\gamma}$, $\rho$, $L$, $A$, $\theta$, and $R_2$ (plus fixed-distance $\bar{\gamma}$ and $L$
  monotonicities and physical `expectedEffectiveRate` gains in $L \in \mathbb{N}$), the asymptotic
  monotonicities in $\bar{\gamma}$, $L$, and $R_2$ under $1 < A$ and $1 < L$ (note that
  $\mathcal{R}^\infty$ is not globally antitone wrt $A > 1$), ideal-CSI ($\varepsilon = 0$) dominance
  over phase errors, fixed-vs-annular comparisons, and joint non-vacuity on the Section IV
  benchmark regime are formally proved.

## Section-to-Module Mapping

| Paper Section / Result | Equations / Source | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| General Fox-$H$ & Meijer-$G$ Mellin-Barnes Theory | Section I, `[12]`, `[15, Chpt. 8.3–8.4]` | `PaperLib/Analysis/FoxWright/{GeneralFoxH,MeijerG}.lean` | `Complex.sectorialFoxH`, `Real.sectorialFoxH`, `Complex.sectorialMeijerG`, `Real.sectorialMeijerG`, `Real.sectorialMeijerG_eq_sectorialFoxH`, `Real.sectorialMeijerG_eqOn_Ioi_of_mellin_eqOn_Ioo` |
| Classical Meijer-$G$ & Prudnikov Convolutions | `[12, Eq. (9.34.3)]`, `[15, Eq. (1.16.4.1), (2.25.1.1)]` | `PaperLib/Analysis/FoxWright/{MeijerGIdentities,MeijerGConvolutions}.lean` | `Real.sectorialMeijerG_zero_two_two_zero_eq_besselK`, `Real.sectorialMeijerG_one_one_one_one_eq_Gamma_mul_one_add_rpow_neg`, `Real.sectorialMeijerG_one_three_two_one_eq_integral`, `Real.sectorialMeijerG_one_three_three_one_eq_integral`, `Real.sectorialMeijerG_two_four_three_two_eq_integral` |
| Section I & II/III Special-Function Specializations | Section I, Eq. (5) `(a)`, Eq. (11) | `Papers/arxiv_2112_08985/MeijerG.lean` | `meijerG0220`, `rpow_sqrt_mul_besselK_eq_meijerG0220`, `meijerG1111`, `foxH1111`, `one_add_rpow_neg_eq_meijerG1111`, `one_add_rpow_neg_eq_foxH1111` |
| Section II/III Paper Transform Specializations | `[15, Eq. (1.16.4.1), (2.25.1.1)]` | `Papers/arxiv_2112_08985/MeijerGTransforms.lean` | `meijerG1321`, `integral_Icc_rpow_mul_meijerG0220`, `meijerG1331`, `meijerG2432`, `integral_one_add_rpow_mul_meijerG0220`, `integral_one_add_rpow_mul_meijerG1321`, `tendsto_meijerG2432_nhdsGT_zero` |
| Section II: System Model & Analytic CDF/PDFs | Eq. (1)–(2), Eq. (4)–(7) | `Papers/arxiv_2112_08985/SystemModel.lean` | `phaseError`, `reflectionCoeff`, `cascadedChannelSum`, `receivedSignal`, `instantaneousSNR`, `normSq_receivedSignal_div_eq_instantaneousSNR`, `cascadedGainCDF`, `cascadedGainPDF`, `hasDerivAt_cascadedGainCDF`, `ringDistancePDF`, `pathLossPDF`, `integral_rpow_mul_pathLossPDF` |
| Section II: Cascaded Channel Gain Distribution | Eq. (4)–(5), `[16, Eq. (43)]` | `Papers/arxiv_2112_08985/ChannelDistributions.lean` | `rayleighProdUniform_map_polarCoord`, `hasLaw_polarCoord_symm_of_indep`, `linearComb_pi_gaussianReal_hasLaw`, `basset_gamma_exponential_integral`, `hasLaw_cascadedGain`, `hasPDF_cascadedGain`, `pdf_cascadedGain`, `cdf_cascadedGain` |
| Section II: Planar HPPP Spatial & Path-Loss Laws | Eq. (6)–(7), `[17, Eq. (28)]` | `Papers/arxiv_2112_08985/SpatialPathLossLaw.lean` | `planarAnnulus`, `ringSpatialMeasure`, `hppp_cond_singlePoint_eq_ringSpatialMeasure`, `hasLaw_norm_ringSpatial`, `hasPDF_norm_ringSpatial`, `hasLaw_secondHopPathLoss`, `hasPDF_secondHopPathLoss`, `risNetworkSpace`, `exists_risNetworkModel` |
| Section II Proposition 1 & Section III Remark 1 SNR PDFs | Eq. (3), Eq. (8), Eq. (14) | `Papers/arxiv_2112_08985/DestinationSNR.lean` | `cascadedGainPDF_eq_meijerG0220`, `destinationSNRIntegralPDF`, `destinationSNRPDF`, `destinationSNRIntegralPDF_eq_destinationSNRPDF`, `integral_destinationSNRPDF`, `fixedDistanceSNRPDF`, `integral_fixedDistanceSNRPDF` |
| Section II/III Quotient SNR Pushforward Laws | $\gamma_D = \bar{\gamma} X / Y$, $\gamma_D = \bar{\gamma} X$ | `Papers/arxiv_2112_08985/DestinationSNRLaw.lean` | `hasLaw_instantaneousSNR`, `hasPDF_instantaneousSNR`, `pdf_instantaneousSNR`, `hasLaw_fixedDistanceSNR`, `hasPDF_fixedDistanceSNR`, `pdf_fixedDistanceSNR` |
| Section III: Effective Rate, Proposition 2 & Remark 1 | Eq. (9)–(10), Eq. (12)–(13) | `Papers/arxiv_2112_08985/EffectiveRate.lean` | `delayExponent`, `expectedEffectiveRate`, `effectiveRateClosedForm`, `effectiveRateMomentIntegral_eq_closedForm`, `effectiveRateIntegral_eq_closedForm`, `expectedEffectiveRate_quotient_eq_closedForm`, `effectiveRatePhaseErrorClosedForm`, `expectedEffectiveRate_fixedDistance_eq_closedForm` |
| Section III Remark 2, Boundaries & Section IV Asymptotics | Eq. (15), Fig. 2, Fig. 4, `[19]` | `Papers/arxiv_2112_08985/HighSNRAsymptotics.lean` | `asymptoticMoment`, `asymptoticEffectiveRate`, `tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_atTop`, `tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_rho_atTop`, `errata_remark2_fig4_counterexample`, `asymptoticMoment_denom_zero_of_A_eq_one`, `asymptoticMoment_denom_zero_of_L_eq_one`, `strictMonoOn_asymptoticEffectiveRate_γBar`, `strictMonoOn_asymptoticEffectiveRate_L` |
| Section IV: Exact Monotonicities & Fixed-Distance Bounds | Figs. 2, 4, 6 | `Papers/arxiv_2112_08985/SectionIVMonotonicity.lean` | `strictMonoOn_effectiveRateClosedForm_γBar`, `strictMonoOn_effectiveRateClosedForm_ρ`, `strictMonoOn_effectiveRatePhaseErrorClosedForm_γBar`, `strictAntiOn_effectiveRateClosedForm_A`, `strictAntiOn_effectiveRateClosedForm_θ`, `effectiveRateMomentClosedForm_eq_integral_phaseError`, `effectiveRatePhaseErrorClosedForm_lt_effectiveRateClosedForm`, `effectiveRateClosedForm_lt_effectiveRatePhaseErrorClosedForm` |
| Section IV: Exact RIS-Element-Count ($L$) Monotonicity | Fig. 2 (`ER_RIS_WCNC.tex` line 262) | `Papers/arxiv_2112_08985/SectionIVElementMonotonicity.lean` | `strictAntiOn_effectiveRatePhaseErrorMomentClosedForm_L`, `strictMonoOn_effectiveRatePhaseErrorClosedForm_L`, `strictAntiOn_effectiveRateMomentClosedForm_L`, `strictMonoOn_effectiveRateClosedForm_L`, `expectedEffectiveRate_quotient_lt_of_lt_risElements`, `expectedEffectiveRate_fixedDistance_lt_of_lt_risElements` |
| Section IV: Coverage Degradation, Ideal CSI & Non-Vacuity | Figs. 3, 6, Benchmark | `Papers/arxiv_2112_08985/SectionIVComparisons.lean` | `strictAntiOn_effectiveRateClosedForm_R₂`, `strictAntiOn_asymptoticEffectiveRate_R₂`, `cascadedGain_sq_sum_sub_eq`, `cascadedGain_le_zero`, `expectedEffectiveRate_le_idealPhase`, `sectionIV_benchmark_nonvacuity` |

## Formalization Notes

### 1. Remark 2 (Section III, Eq. (15)): Omitted Hypotheses $1 < A$ and $1 < L$

* **Source location**: `ER_RIS_WCNC.tex` (`arXiv:2112.08985v2`), Section III, Remark 2, Eq. (lines 234–245), together with the parameter regime plotted in Section IV, Fig. 4 (lines 291–297).
* **Discrepancy**: Remark 2 states that as $\rho \to \infty$ (hence $\bar{\gamma} \to \infty$), the effective rate from Proposition 2 satisfies
  $$\mathcal{R}^\infty \approx -\frac{1}{A}\log_2\!\left(\frac{R_2^{2+\delta} - R_1^{2+\delta}}{\bar{\gamma}(2\delta + 4)(L - 1)(A - 1)(R_2^2 - R_1^2)}\right),$$
  without assuming $A > 1$ or $L > 1$. Mathematically, the Meijer $G$-function $G_{2,4}^{3,2}$ in Proposition 2 has small-argument Mellin–Barnes poles at $s = 0$, $s = 1 - A$, and $s = 1 - L$; Eq. (15) retains only the $s = 0$ pole contribution $\Gamma(L-1)\Gamma(A-1) = \frac{\Gamma(L)\Gamma(A)}{(L-1)(A-1)}$. Under the paper's standing assumptions ($A > 0$, $L \ge 1$, $\delta > 0$, $0 \le R_1 < R_2$):
  1. When $0 < A < 1$ and $L > 1$ (which occurs in the paper's own Fig. 4 parameter configuration $\theta = 0.1$, $TB = 1$, $A = \theta TB / \ln 2 \approx 0.144 < 1$, $L = 20$, $R_2 = 8$), the argument of $\log_2(\cdot)$ in Eq. (15) is **strictly negative**, whereas the exact Proposition 2 moment remains strictly inside $(0, 1)$ and the exact effective rate remains strictly positive (and in fact the true leading high-SNR moment scales as $O(\bar{\gamma}^{-A})$ rather than $O(\bar{\gamma}^{-1})$).
  2. When $A = 1$ or $L = 1$ (single-element RIS), the denominator of the expression inside $\log_2(\cdot)$ in Eq. (15) vanishes, whereas exact Proposition 2 remains positive and finite.
* **Lean counterexample witnesses** (`Papers/arxiv_2112_08985/HighSNRAsymptotics.lean`):
  * `errata_remark2_fig4_counterexample`: exhibits the Fig. 4 parameter configuration (`θ = 1/10`, `T = 1`, `B = 1`, `L = 20`, `δ = 2`, `γBar = 1`, `R₁ = 2`, `R₂ = 8`) where `0 < A`, `A < 1`, `asymptoticMoment A 20 2 1 2 8 < 0`, while `0 < effectiveRateMomentClosedForm A 20 2 1 2 8 < 1` and `0 < effectiveRateClosedForm A 20 2 1 2 8`.
  * `asymptoticMoment_neg_of_lt_one`: proves `asymptoticMoment A L δ γBar R₁ R₂ < 0` for all `0 < A < 1`, `1 < L`, `0 < δ`, `0 < γBar`, `0 ≤ R₁ < R₂`.
  * `asymptoticMoment_denom_zero_of_A_eq_one` and `asymptoticMoment_denom_zero_of_L_eq_one`: prove vanishing of the Eq. (15) denominator at `A = 1` and `L = 1` while `effectiveRateClosedForm` remains strictly positive.
* **Sharp repaired theorem** (`Papers/arxiv_2112_08985/HighSNRAsymptotics.lean`):
  * Under the explicit hypotheses `1 < A` and `1 < L` (alongside `0 < δ` and `0 ≤ R₁ < R₂`), `tendsto_mul_effectiveRateMomentClosedForm_atTop`, `tendsto_effectiveRateMomentClosedForm_div_asymptoticMoment_atTop`, `tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_atTop`, and `tendsto_effectiveRateClosedForm_sub_asymptoticEffectiveRate_rho_atTop` prove the exact Remark 2 convergence $\mathcal{R} - \mathcal{R}^\infty \to 0$ as $\bar{\gamma} \to \infty$ (and as $\rho \to \infty$).

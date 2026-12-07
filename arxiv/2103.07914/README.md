# Rate-Splitting Multiple Access for Multi-Antenna Joint Radar and Communications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *Rate-Splitting Multiple Access for Multi-Antenna Joint Radar and Communications*
by Chengcheng Xu, Bruno Clerckx, Shiwa Chen, Yijie Mao, and Jianyun Zhang (`arXiv:2103.07914v1`,
DOI: `10.1109/JSTSP.2021.3110312`) under standard Lean axioms.

## Source & Attribution

- **Title**: *Rate-Splitting Multiple Access for Multi-Antenna Joint Radar and Communications*
- **Author(s)**: Chengcheng Xu, Bruno Clerckx, Shiwa Chen, Yijie Mao, Jianyun Zhang
- **Copyright**: Copyright © 2021 Chengcheng Xu, Bruno Clerckx, Shiwa Chen, Yijie Mao, Jianyun Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07914 (`arXiv:2103.07914v1`); DOI: https://doi.org/10.1109/JSTSP.2021.3110312; arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This formalization covers all mathematical definitions, structural identities, equivalences,
majorization bounds, closed-form updates, complexity expressions, and analytical derivations in
Sections II–VI and the Appendix of `arXiv:2103.07914v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Multi-Antenna DFRC System Model & Transmission Modes** (`Papers/arxiv_2103_07914/SystemModel.lean`, Sections II & III, `RS_Radcom.tex:526–640`):
   - **Precoder and signal model**: $N_{\mathrm{t}}$-antenna transmitter serving $K$ single-antenna
     downlink users while tracking $M$ radar azimuth angles with 1-layer RSMA and a dedicated radar
     sequence, modeled by the complex precoder matrix
     $\mathbf{P} = [\mathbf{p}_{\mathrm{c}}, \mathbf{p}_1, \dots, \mathbf{p}_K, \mathbf{p}_{\mathrm{r}}] \in \mathbb{C}^{N_{\mathrm{t}} \times (K+2)}$
     (Eqs. (1)–(2); `commonPrecoder`, `privatePrecoder`, `radarPrecoder`, `mkPrecoder`,
     `transmitSignal`, `receivedSignal`).
   - **Transmit covariance and antenna power**: Hermitian positive-semidefinite transmit covariance
     $\mathbf{R}_X = \mathbf{P}\mathbf{P}^H = \mathbf{p}_{\mathrm{c}}\mathbf{p}_{\mathrm{c}}^H + \sum_{k \in \mathcal{K}} \mathbf{p}_k\mathbf{p}_k^H + \mathbf{p}_{\mathrm{r}}\mathbf{p}_{\mathrm{r}}^H$
     (`transmitCovariance`, `transmitCovariance_isHermitian`, `transmitCovariance_posSemidef`,
     `transmitCovariance_eq_outerProducts`), per-antenna average power
     $\mathrm{diag}(\mathbf{P}\mathbf{P}^H)_n$ (`antennaTransmitPower`,
     `transmitCovariance_diag_apply`, `antennaTransmitPower_eq_streams`), and total transmit power
     $\mathrm{tr}(\mathbf{P}\mathbf{P}^H)$ (`totalTransmitPower`, `trace_transmitCovariance`,
     `totalTransmitPower_eq_streamNormSq`).
   - **Transmission modes and baselines**: Unified indicator model ($\delta_{\mathrm{c}} \in \{0, 1\}$,
     Table I) capturing RSMA/SDMA without radar sequence, with radar sequence and SIC, and with
     radar sequence without SIC (`IsRsmaNoRadarMode`, `IsRsmaRadarSicMode`,
     `IsRsmaRadarNoSicMode`, `IsSdmaNoRadarMode`, `IsSdmaRadarSicMode`, `IsSdmaRadarNoSicMode`),
     along with Time-Division ($t_{\mathrm{C}} = \alpha, t_{\mathrm{R}} = 1 - \alpha, P_{\mathrm{R}} = P_{\mathrm{C}} = P_{\mathrm{t}}$;
     `IsTdrcAllocation`, `tdrc_time_sum_eq_one`) and Frequency-Division
     ($t_{\mathrm{C}} = t_{\mathrm{R}} = 1, P_{\mathrm{R}} + P_{\mathrm{C}} = P_{\mathrm{t}}$;
     `IsFdrcAllocation`) Radar and Communications baselines (Table II).
   - **SINRs, rates, and radar beampattern metrics**: Common and private SINRs (Eqs. (3)–(4);
     `commonSinr`, `privateSinr`), monotonicity between non-SIC and SIC modes
     (`commonSinr_one_le_zero`, `privateSinr_one_le_zero`), Shannon achievable rates (Eqs. (5)–(6);
     `commonRate`, `privateRate`, `minCommonRate`), Weighted Sum Rate (Eq. (7); `weightedSumRate`,
     `sdmaWeightedSumRate`, `sdmaWeightedSumRate_le_weightedSumRate`), Uniform Linear Array (ULA)
     steering vector $\mathbf{a}(\theta)$ with $\lVert \mathbf{a}(\theta) \rVert_2^2 = N_{\mathrm{t}}$
     (`steeringVector`, `vecNormSq_steeringVector`, `hermitianInner_steeringVector_self`),
     transmit beampattern $P_{\mathrm{B}}(\theta) = \mathbf{a}^H(\theta)\mathbf{P}\mathbf{P}^H\mathbf{a}(\theta)$
     (`transmitBeampattern`, `hermitianInner_transmitCovariance_steeringVector`,
     `transmitBeampattern_eq_streams`), and beampattern MSE/RMSE (Eq. (8); `beampatternMse`,
     `beampatternRmse`).
   - **Joint DFRC Problem (9), radar-into-common absorption, and non-vacuity**: Joint optimization
     objective $(1 - \lambda)\mathrm{WSR}(\mathbf{c}, \mathbf{P}) - \lambda\,\mathrm{MSE}(\mathbf{P})$
     and feasibility constraints (Eqs. (9a)–(9d); `dfrcObjective`, `IsCommonRateFeasible`,
     `IsNonnegRateSplit`, `IsPerAntennaPowerFeasible`, `IsDfrcFeasible`), proof that absorbing the
     radar precoder into the common stream ($\tilde{\mathbf{p}}_{\mathrm{c}} = \mathbf{p}_{\mathrm{r}}, \tilde{\mathbf{p}}_{\mathrm{r}} = \mathbf{0}$)
     preserves the transmit covariance, per-antenna power, beampattern MSE, and private rates while
     achieving at least as high a DFRC objective as SDMA with radar sequence under both SIC and
     non-SIC modes (`absorbRadarIntoCommon`, `transmitCovariance_absorbRadarIntoCommon`,
     `beampatternMse_absorbRadarIntoCommon`, `privateRate_absorbRadarIntoCommon`,
     `dfrcObjective_sdma_le_rsma_noRadar_of_absorbRadar`,
     `dfrcObjective_sdmaNoSic_le_rsma_noRadar_of_absorbRadar`), and a concrete multi-antenna
     multi-user non-vacuity witness with strictly positive common-rate allocations
     (`exists_nondegenerate_isDfrcFeasible`).

2. **ADMM Consensus Reformulation & WMMSE Communication Subproblem** (`Papers/arxiv_2103_07914/AdmmWmmse.lean`, Sections IV & V-A, `RS_Radcom.tex:642–813`):
   - **Vectorized ADMM variables and selection operators**: Vectorized state
     $\mathbf{v} = [\mathbf{c}^T, \mathrm{vec}(\mathbf{P})^T]^T$ (`AdmmVar`, `precoderOfPVec`,
     `admmVarOfPrecoder`), selection operators $\mathbf{D}_{\mathrm{p}}, \mathbf{D}_{\mathrm{c}}, \mathbf{D}_k, \mathbf{D}_{\mathrm{r}}, \mathbf{e}_k$
     (`selectPVec`, `selectCommon`, `selectPrivate`, `selectRadar`, `selectRate`), and consensus
     equivalence between Problem (10) and Problem (9)
     (`admmCommObjective_add_admmRadarObjective_eq_neg_dfrcObjective`,
     `vecNormSq_selectPVec_eq_of_isAdmmRadarFeasible`,
     `isAdmmConsensusFeasible_iff_isDfrcFeasible`).
   - **Augmented Lagrangian updates and residuals**: ADMM subproblem objectives for the
     $\mathbf{v}$-update (Eq. (11)/(14); `admmVUpdateObjective`) and $\mathbf{u}$-update (Eq. (12);
     `admmUUpdateObjective`), dual variable update (Eq. (13); `admmDualUpdate`), and primal/dual
     residuals $\mathbf{r}^{t+1}, \mathbf{q}^{t+1}$ (Algorithm 1; `admmPrimalResidual`,
     `admmDualResidual`).
   - **MMSE equalizers, convexity, and Rate–WMMSE transformation**: Common and private MSEs
     (Eqs. (15)–(19); `commonMse`, `privateMse`, `commonMse_eq_sum_normSq`,
     `privateMse_eq_sum_normSq`, `convexOn_commonMse`, `convexOn_privateMse`), completion-of-the-square
     optimality of the scalar MMSE equalizers $g_{\mathrm{c},k}^{\mathrm{MMSE}}, g_k^{\mathrm{MMSE}}$
     (Eq. (20); `commonMmseEqualizer`, `privateMmseEqualizer`, `commonMse_eq_mmse_add_sq`,
     `privateMse_eq_mmse_add_sq`, `commonMmse_le_commonMse`, `privateMmse_le_privateMse`), exact
     SINR–MMSE and Rate–MMSE identities $1 + \gamma_k = (\varepsilon_k^{\mathrm{MMSE}})^{-1}$ and
     $R_k = -\log_2(\varepsilon_k^{\mathrm{MMSE}})$ (`one_add_commonSinr_eq_inv_commonMmse`,
     `one_add_privateSinr_eq_inv_privateMmse`, `commonRate_eq_neg_logb_commonMmse`,
     `privateRate_eq_neg_logb_privateMmse`), augmented WMSE variational minimization with weights
     $w_{\mathrm{c},k}^{\delta_{\mathrm{c}}}, w_k^{\delta_{\mathrm{c}}}$ (Eq. (21); `commonWmse`,
     `privateWmse`, `commonMmseWeight`, `privateMmseWeight`, `commonWmse_at_mmse`,
     `privateWmse_at_mmse`, `normalizedCommonWmse_ge_one_sub_commonRate`,
     `normalizedPrivateWmse_ge_one_sub_privateRate`), convexity of the WMMSE QCQP objective in
     $(\mathbf{c}, \mathbf{P})$ (`RS_Radcom.tex:797`; `convexOn_wmmseVUpdateObjective`), and exact
     variational and pointwise equivalence of the repaired WMMSE subproblem (Eq. (22), Algorithm 2)
     with the ADMM $\mathbf{v}$-update Problem (11)/(14) (`wmmseCommonConstraint_iff_isCommonRateFeasible`,
     `wmmseVUpdateObjective_at_mmse_eq`, `normalizedWmmseVUpdateObjective`,
     `vUpdateObjective_add_const_le_normalizedWmmseVUpdateObjective`,
     `normalizedWmmseVUpdateObjective_at_mmse_eq`).

3. **Majorization-Minimization Radar Subproblem & Computational Complexity** (`Papers/arxiv_2103_07914/Majorization.lean`, Sections V-B & V-C, `RS_Radcom.tex:815–1050`):
   - **Stream selection matrices and Lemma 1**: Block selection matrices $\mathbf{D}_{\mathrm{p},k}$
     (Eq. (23); `selectStreamBlock`, `streamSelectionMatrix`, `sum_outerProduct_selectStreamBlock`)
     and Lemma 1 Hermitian quadratic majorization with exact tangency at $\mathbf{x} = \mathbf{x}_0$
     (`quadratic_majorization_of_posSemidef`, `quadratic_majorization_self`).
   - **Quartic objective and two-stage MM majorizers**: Block-diagonal steering matrix
     $\mathbf{Z}_m = \sum_{k=1}^{K+2} \mathbf{D}_{\mathrm{p},k}^H \mathbf{a}(\theta_m)\mathbf{a}^H(\theta_m)\mathbf{D}_{\mathrm{p},k}$
     (`beampatternBlockMatrix`, `beampatternBlockMatrix_eq_sum`, `beampatternQuadForm`,
     `beampatternQuadForm_eq_transmitBeampattern`, `vecNormSq_beampatternBlockMatrix`), exact
     rank-one spectral maximum eigenvalue $\lambda_{\max}(\mathbf{Q}_m) = (K+2)N_{\mathrm{t}}^2$
     (`beampatternRankOneMatrix`, `beampatternRankOneMatrix_mulVec_self`,
     `posSemidef_beampatternRankOneMaxEig_sub`, `beampatternRankOneMaxEig_eq_max_eigenvalue`),
     reduction of the $\mathbf{u}$-update Problem (24) on the constant-power manifold to
     $f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}})$ (Eq. (25); `uUpdateQuarticObjective`,
     `admmUUpdateObjective_eq_uUpdateQuarticObjective_add_const`), and the two-stage MM
     majorization chain
     $f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}) \le f_{\mathrm{u}}^1(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k) \le f_{\mathrm{u}}^2(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k)$
     with exact tangency at $\mathbf{p}_{\mathrm{u}} = \mathbf{p}_{\mathrm{u}}^k$ (Eqs. (26)–(31);
     `beampatternQuadForm_sq_le_quarticTermMajorizer`, `uUpdateQuarticObjective_le_firstMajorizer`,
     `uUpdateFirstMajorizer_self`, `firstMajorizerMaxEig`, `posSemidef_firstMajorizerMaxEig_sub`,
     `uUpdateFirstMajorizer_le_secondMajorizer`, `uUpdateFirstMajorizer_le_secondMajorizer_maxEig`,
     `uUpdateSecondMajorizer_self`).
   - **Per-antenna closed-form update, monotone MM descent, and complexity**: Per-antenna
     sub-vector decomposition $\hat{\mathbf{p}}_j \in \mathbb{C}^{K+2}$ (Eq. (32); `antennaSubvec`,
     `pVecOfAntennaSubvecs`, `vecNormSq_antennaSubvec`, `hermitianInner_eq_sum_antennaSubvec`),
     Cauchy-Schwarz closed-form optimal update
     $\hat{\mathbf{p}}_j^* = \frac{\sqrt{P_{\mathrm{t}}/N_{\mathrm{t}}}}{\lVert \hat{\mathbf{k}}_j \rVert_2}\hat{\mathbf{k}}_j$
     (Eq. (33), Algorithm 3; `mmClosedFormAntennaSubvec`, `mmClosedFormAntennaSubvec_normSq`,
     `re_hermitianInner_mmClosedFormAntennaSubvec`, `mmClosedFormAntennaSubvec_le`), monotone MM
     descent guarantees $f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}^*) \le f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}^k)$
     for both general upper bounds and the exact maximum eigenvalue $\lambda_{\max}(\mathbf{Q}')$
     (`uUpdateQuarticObjective_mmStep_le`, `uUpdateQuarticObjective_mmStep_le_maxEig`), and
     computational complexity expressions (Section V-C; `admmIterationComplexityOrder`,
     `wmmseQcqpComplexityOrder`, `wmmseQcqpComplexityOrder_le_three_mul_admmIterationComplexityOrder`,
     `admmNoRadarComplexityOrder`).

4. **Radar Interference Power Ratio, Interference-to-Beampattern Ratio & Appendix Spectral Analysis** (`Papers/arxiv_2103_07914/IbrAnalysis.lean`, Sections VI-B, VI-E & Appendix, `RS_Radcom.tex:1060–1076, 1190–1191, 1322–1359`):
   - **Radar-sequence IPR and zero-forcing**: Radar-sequence interference power
     $\mathrm{IPR} = \sum_{k \in \mathcal{K}} \lvert \mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} \rvert$
     (`radarInterferencePower`), equivalence of $\mathrm{IPR} = 0$ with zero-forcing orthogonality
     $\mathbf{h}_k^H \mathbf{p}_{\mathrm{r}} = 0$ (`radarInterferencePower_eq_zero_iff`), and
     equality of non-SIC and SIC SINRs under zero-forcing
     (`sinr_one_eq_zero_of_radarInterferencePower_eq_zero`).
   - **IBR, LB-IBR, and Appendix spectral decomposition**: Interference-to-Beampattern Ratio
     $\mathrm{IBR}(\theta_m)$ (Eq. (34); `interferenceToBeampatternRatio`), lower and upper spectral
     bounds $\mathrm{LB\text{-}IBR}(\theta_m)$ (Eq. (35)) and $\mathrm{UB\text{-}IBR}(\theta_m)$
     (`ibrEigenvalue`, `lbIbr`, `ubIbr`), Appendix block matrices
     $\mathbf{M}, \mathbf{L}, \mathbf{M}^\dagger$ (Eq. (36); `ibrMatrixM`, `ibrMatrixL`,
     `ibrMatrixMPseudoInv`, `ibrMatrixM_eq_sum`, `ibrMatrixL_eq_sum`, `ibr_eq_rayleighQuotient`),
     scaled idempotence $\mathbf{M}^2 = N_{\mathrm{t}}\mathbf{M}$ (`ibrMatrixM_mul_self`), all four
     Moore-Penrose pseudoinverse equations and canonical `Matrix.pinv` equality
     (`ibrMatrixM_pseudoInv_identities`, `isMoorePenroseInverse_ibrMatrixM`, `pinv_ibrMatrixM`),
     characteristic polynomial equality
     $\chi(\mathbf{M}^\dagger\mathbf{L}) = \chi(\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M})$
     (`ibrMatrixMPseudoInv_mul_ibrMatrixL_eq`, `charpoly_pinv_ibrMatrixM_mul_ibrMatrixL`),
     block-diagonal spectral identity for $\mathbf{M}\mathbf{L}\mathbf{M}$ (Eq. (37);
     `ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM`), steering-mode eigenvectors and kernel annihilation
     (`steeringModeVector_ne_zero`, `ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM_isHermitian`,
     `ibrMatrixMPseudoInv_mul_ibrMatrixL_mulVec_mode`,
     `ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM_mulVec_eq_zero_of_ker`), and sharp Rayleigh-quotient
     bounds on the steering subspace $\mathrm{col}(\mathbf{M})$ (`lbIbr_le_projectedIbr`,
     `lbIbr_le_ibr_of_inSteeringSubspace`).

Empirical numerical Monte Carlo simulation plots in Section VI are not formal theorem statements;
all analytical quantities and mathematical claims introduced in Section VI ($\mathrm{IPR}$,
$\mathrm{IBR}(\theta_m)$, $\mathrm{LB\text{-}IBR}(\theta_m)$, and the Appendix derivation) are
formalized in `Papers/arxiv_2103_07914/IbrAnalysis.lean`. Discrepancies identified in the compiled
preprint `arXiv:2103.07914v1`, together with compiling Lean counterexamples and repaired
statements, are documented in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section (`arXiv:2103.07914v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II (`RS_Radcom.tex:526–589`) & Section III (`RS_Radcom.tex:590–640`) | `Papers/arxiv_2103_07914/SystemModel.lean` | `mkPrecoder`, `transmitSignal`, `receivedSignal`, `transmitCovariance`, `transmitCovariance_posSemidef`, `antennaTransmitPower`, `totalTransmitPower`, `IsRsmaNoRadarMode`, `IsRsmaRadarSicMode`, `IsRsmaRadarNoSicMode`, `IsSdmaNoRadarMode`, `IsSdmaRadarSicMode`, `IsSdmaRadarNoSicMode`, `IsTdrcAllocation`, `IsFdrcAllocation`, `commonSinr`, `privateSinr`, `commonRate`, `privateRate`, `weightedSumRate`, `steeringVector`, `transmitBeampattern`, `beampatternMse`, `dfrcObjective`, `IsDfrcFeasible`, `dfrcObjective_sdma_le_rsma_noRadar_of_absorbRadar`, `dfrcObjective_sdmaNoSic_le_rsma_noRadar_of_absorbRadar`, `exists_nondegenerate_isDfrcFeasible` |
| Section IV (`RS_Radcom.tex:642–712`) & Section V-A (`RS_Radcom.tex:717–813`) | `Papers/arxiv_2103_07914/AdmmWmmse.lean` | `AdmmVar`, `selectPVec`, `selectCommon`, `selectPrivate`, `selectRadar`, `selectRate`, `admmCommObjective`, `admmRadarObjective`, `isAdmmConsensusFeasible_iff_isDfrcFeasible`, `admmVUpdateObjective`, `admmUUpdateObjective`, `admmDualUpdate`, `admmPrimalResidual`, `admmDualResidual`, `commonMse`, `privateMse`, `convexOn_commonMse`, `convexOn_privateMse`, `commonMmseEqualizer`, `privateMmseEqualizer`, `commonMse_eq_mmse_add_sq`, `privateMse_eq_mmse_add_sq`, `one_add_commonSinr_eq_inv_commonMmse`, `one_add_privateSinr_eq_inv_privateMmse`, `commonRate_eq_neg_logb_commonMmse`, `privateRate_eq_neg_logb_privateMmse`, `commonWmse_at_mmse`, `privateWmse_at_mmse`, `normalizedCommonWmse_ge_one_sub_commonRate`, `convexOn_wmmseVUpdateObjective`, `wmmseVUpdateObjective_at_mmse_eq`, `vUpdateObjective_add_const_le_normalizedWmmseVUpdateObjective` |
| Section V-B (`RS_Radcom.tex:815–1041`) & Section V-C (`RS_Radcom.tex:1043–1050`) | `Papers/arxiv_2103_07914/Majorization.lean` | `streamSelectionMatrix`, `sum_outerProduct_selectStreamBlock`, `quadratic_majorization_of_posSemidef`, `quadratic_majorization_self`, `beampatternBlockMatrix`, `beampatternBlockMatrix_eq_sum`, `beampatternQuadForm`, `beampatternQuadForm_eq_transmitBeampattern`, `vecNormSq_beampatternBlockMatrix`, `beampatternRankOneMatrix`, `beampatternRankOneMaxEig_eq_max_eigenvalue`, `uUpdateQuarticObjective`, `admmUUpdateObjective_eq_uUpdateQuarticObjective_add_const`, `beampatternQuadForm_sq_le_quarticTermMajorizer`, `uUpdateQuarticObjective_le_firstMajorizer`, `firstMajorizerMaxEig`, `posSemidef_firstMajorizerMaxEig_sub`, `uUpdateFirstMajorizer_le_secondMajorizer`, `uUpdateFirstMajorizer_le_secondMajorizer_maxEig`, `uUpdateSecondMajorizer_self`, `antennaSubvec`, `mmClosedFormAntennaSubvec`, `mmClosedFormAntennaSubvec_normSq`, `mmClosedFormAntennaSubvec_le`, `uUpdateQuarticObjective_mmStep_le`, `uUpdateQuarticObjective_mmStep_le_maxEig`, `admmIterationComplexityOrder`, `wmmseQcqpComplexityOrder`, `wmmseQcqpComplexityOrder_le_three_mul_admmIterationComplexityOrder`, `admmNoRadarComplexityOrder` |
| Section VI-B (`RS_Radcom.tex:1060–1076`), Section VI-E (`RS_Radcom.tex:1190–1191`) & Appendix (`RS_Radcom.tex:1322–1359`) | `Papers/arxiv_2103_07914/IbrAnalysis.lean` | `radarInterferencePower`, `radarInterferencePower_eq_zero_iff`, `sinr_one_eq_zero_of_radarInterferencePower_eq_zero`, `interferenceToBeampatternRatio`, `ibrEigenvalue`, `lbIbr`, `ubIbr`, `privateSelectionMatrix`, `ibrMatrixM`, `ibrMatrixL`, `ibrMatrixMPseudoInv`, `ibrMatrixM_eq_sum`, `ibrMatrixL_eq_sum`, `ibr_eq_rayleighQuotient`, `ibrMatrixM_mul_self`, `ibrMatrixM_pseudoInv_identities`, `isMoorePenroseInverse_ibrMatrixM`, `pinv_ibrMatrixM`, `ibrMatrixMPseudoInv_mul_ibrMatrixL_eq`, `charpoly_pinv_ibrMatrixM_mul_ibrMatrixL`, `ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM`, `steeringModeVector_ne_zero`, `ibrMatrixMPseudoInv_mul_ibrMatrixL_mulVec_mode`, `ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM_mulVec_eq_zero_of_ker`, `lbIbr_le_projectedIbr`, `lbIbr_le_ibr_of_inSteeringSubspace`, `ibr_lt_lbIbr_counterexample` |

## Formalization Notes

This document records mathematical discrepancies identified during the Lean 4 formalization of
*Rate-Splitting Multiple Access for Multi-Antenna Joint Radar and Communications* by Chengcheng Xu,
Bruno Clerckx, Shiwa Chen, Yijie Mao, and Jianyun Zhang (`arXiv:2103.07914v1`,
`RS_Radcom.tex`), together with the corresponding compiling Lean 4
counterexamples and repaired theorems.

---

### 1. Unconstrained LB-IBR Inequality Outside the Steering Subspace (Section VI-B & Appendix, `arXiv:2103.07914v1`)

- **Compiled source location**: `arXiv:2103.07914v1`, Section VI-B, Eq. (34) (``,
  `RS_Radcom.tex:1063`), Eq. (35) (``, `RS_Radcom.tex:1068`), and Appendix,
  Eqs. (36)–(37) (`RS_Radcom.tex:1322–1359`).
- **Source statement**: For SDMA-assisted DFRC without radar sequence ($K$ private precoders
  $\mathbf{p}_1, \dots, \mathbf{p}_K \in \mathbb{C}^{N_{\mathrm{t}}}$ satisfying the uniform
  per-antenna power constraint), Eq. (34) and Eq. (36) define the Interference-to-Beampattern Ratio
  at radar angle $\theta_m$ as
  $$\mathrm{IBR}(\theta_m) = \frac{\sum_{k \in \mathcal{K}} \sum_{j \ne k} \mathbf{h}_j^H \mathbf{p}_k \mathbf{p}_k^H \mathbf{h}_j}{\sum_{k \in \mathcal{K}} \mathbf{a}(\theta_m)^H \mathbf{p}_k \mathbf{p}_k^H \mathbf{a}(\theta_m)} = \frac{\mathbf{p}'^H \mathbf{L} \mathbf{p}'}{\mathbf{p}'^H \mathbf{M} \mathbf{p}'},$$
  and Eq. (35) together with the Appendix states the lower bound
  $$\mathrm{LB\text{-}IBR}(\theta_m) = \frac{1}{N_{\mathrm{t}}^2} \min_{k \in \mathcal{K}} \left(\sum_{j \ne k} \lvert \mathbf{a}(\theta_m)^H \mathbf{h}_j \rvert^2\right) \le \mathrm{IBR}(\theta_m)$$
  by replacing the Rayleigh quotient bound $\lambda_{\min}(\mathbf{M}^{-1}\mathbf{L})$ with the
  minimum nonzero eigenvalue of $\mathbf{M}^\dagger \mathbf{L}$ (equivalently
  $\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M}$, though Eq. (37) at
  `RS_Radcom.tex:1348–1355` writes $\mathbf{M}\mathbf{L}\mathbf{M}$ on its left-hand side while
  including the $1/N_{\mathrm{t}}^3$ scalar factor on its right-hand side).
- **Description of discrepancy**: Every underlying matrix and spectral identity in the Appendix
  holds once the $1/N_{\mathrm{t}}^3$ factor is placed on both sides of Eq. (37):
  $\frac{1}{N_{\mathrm{t}}}\mathbf{M}\mathbf{M} = \mathbf{M}$,
  $\mathbf{M}^\dagger = \frac{1}{N_{\mathrm{t}}^2}\mathbf{M}$,
  $\chi(\mathbf{M}^\dagger\mathbf{L}) = \chi(\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M})$,
  $\mathbf{M}\mathbf{L}\mathbf{M} = \sum_{k \in \mathcal{K}} \left[\sum_{j \ne k} \lvert \mathbf{a}(\theta_m)^H \mathbf{h}_j \rvert^2\right] \mathbf{D}_{\mathrm{p},k}^H \mathbf{a}(\theta_m)\mathbf{a}(\theta_m)^H \mathbf{D}_{\mathrm{p},k}$,
  and the $K$ steering-mode eigenvalues of $\frac{1}{N_{\mathrm{t}}^3}\mathbf{M}\mathbf{L}\mathbf{M}$
  on $\mathrm{col}(\mathbf{M})$ are
  $\lambda_k(\theta_m) = \frac{1}{N_{\mathrm{t}}^2}\sum_{j \ne k} \lvert \mathbf{a}(\theta_m)^H \mathbf{h}_j \rvert^2$.
  However, because $\mathbf{M}$ has rank $K < K N_{\mathrm{t}}$ for $N_{\mathrm{t}} \ge 2$
  (giving $(N_{\mathrm{t}} - 1)K$ zero eigenvalues on $\ker(\mathbf{M})$), the numerator
  $\mathbf{p}'^H \mathbf{L} \mathbf{p}'$ depends on the component of $\mathbf{p}'$ in
  $\ker(\mathbf{M})$ as well as its projection onto $\mathrm{col}(\mathbf{M})$. In particular,
  zero-forcing precoders ($\mathbf{h}_j^H \mathbf{p}_k = 0$ for $j \ne k$) satisfying full DFRC
  feasibility (including the uniform per-antenna power constraint) and having a positive
  beampattern denominator $\mathbf{p}'^H \mathbf{M} \mathbf{p}' > 0$ achieve
  $\mathrm{IBR}(\theta_m) = 0$ while $\mathrm{LB\text{-}IBR}(\theta_m) > 0$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2103_07914.ibr_lt_lbIbr_counterexample` in
  `Papers/arxiv_2103_07914/IbrAnalysis.lean` constructs a non-degenerate $N_{\mathrm{t}} = 2$,
  $K = 2$ SDMA-without-radar-sequence system ($\Delta = 1/2$, $\theta_m = 0$, $P_{\mathrm{t}} = 2$,
  $\mathbf{h}_1 = [1, -2]^T$, $\mathbf{h}_2 = [2, 1]^T$,
  $\mathbf{p}_1 = \frac{1}{\sqrt{5}}[1, -2]^T$, $\mathbf{p}_2 = \frac{1}{\sqrt{5}}[2, 1]^T$)
  satisfying `IsSdmaNoRadarMode P 0`, `IsDfrcFeasible h 2 0 0 P`, `IsPerAntennaPowerFeasible 2 P`,
  and `ibrDenominator (1 / 2) 0 p = 2 > 0`, for which
  `interferenceToBeampatternRatio h (1 / 2) 0 p = 0 < 1 / 4 = lbIbr h (1 / 2) 0`.
- **Repaired Lean theorems**:
  - `Papers.arxiv_2103_07914.ibrMatrixM_mul_self`,
    `Papers.arxiv_2103_07914.ibrMatrixM_pseudoInv_identities`,
    `Papers.arxiv_2103_07914.pinv_ibrMatrixM`,
    `Papers.arxiv_2103_07914.charpoly_pinv_ibrMatrixM_mul_ibrMatrixL`,
    `Papers.arxiv_2103_07914.ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM`,
    `Papers.arxiv_2103_07914.ibrMatrixMPseudoInv_mul_ibrMatrixL_mulVec_mode`, and
    `Papers.arxiv_2103_07914.ibrMatrixM_mul_ibrMatrixL_mul_ibrMatrixM_mulVec_eq_zero_of_ker`
    prove all matrix, Moore-Penrose pseudoinverse, characteristic-polynomial, and spectral
    identities from the Appendix.
  - `Papers.arxiv_2103_07914.lbIbr_le_projectedIbr` proves the sharp two-sided Rayleigh-quotient
    bound $\mathrm{LB\text{-}IBR}(\theta_m) \le \frac{\mathbf{p}'^H(\frac{1}{N_{\mathrm{t}}^2}\mathbf{M}\mathbf{L}\mathbf{M})\mathbf{p}'}{\mathbf{p}'^H \mathbf{M} \mathbf{p}'} \le \mathrm{UB\text{-}IBR}(\theta_m)$
    for all precoders with $\mathbf{p}'^H \mathbf{M} \mathbf{p}' > 0$.
  - `Papers.arxiv_2103_07914.lbIbr_le_ibr_of_inSteeringSubspace` proves the sharp inequality
    $\mathrm{LB\text{-}IBR}(\theta_m) \le \mathrm{IBR}(\theta_m) \le \mathrm{UB\text{-}IBR}(\theta_m)$
    for all precoders in the steering subspace $\mathrm{col}(\mathbf{M})$
    (`IsInSteeringSubspace Δ θ_m p`).

---

### 2. Rate–WMMSE Base-2 Logarithm Normalization and Sign Convention in Subproblem (22) (Section V-A, `arXiv:2103.07914v1`)

- **Compiled source location**: `arXiv:2103.07914v1`, Section V-A, Eqs. (20)–(22)
  (`` at `RS_Radcom.tex:770`, `` at `RS_Radcom.tex:780`,
  `` at `RS_Radcom.tex:787`).
- **Source statement**: Eqs. (5)–(6) (`RS_Radcom.tex:601–602`) define achievable rates with base-2
  logarithms $R_k^{\delta_{\mathrm{c}}} = \log_2(1 + \gamma_k^{\delta_{\mathrm{c}}})$. Eq. (21)
  defines the augmented WMSEs as
  $\xi_{\mathrm{c},k}^{\delta_{\mathrm{c}}} = w_{\mathrm{c},k}^{\delta_{\mathrm{c}}}\varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}}} - \log_2(w_{\mathrm{c},k}^{\delta_{\mathrm{c}}})$
  and
  $\xi_k^{\delta_{\mathrm{c}}} = w_k^{\delta_{\mathrm{c}}}\varepsilon_k^{\delta_{\mathrm{c}}} - \log_2(w_k^{\delta_{\mathrm{c}}})$
  with optimal weights
  $w_{\mathrm{c},k}^{\delta_{\mathrm{c}},\mathrm{MMSE}} = (\varepsilon_{\mathrm{c},k}^{\delta_{\mathrm{c}},\mathrm{MMSE}})^{-1}$
  and
  $w_k^{\delta_{\mathrm{c}},\mathrm{MMSE}} = (\varepsilon_k^{\delta_{\mathrm{c}},\mathrm{MMSE}})^{-1}$
  yielding $\xi_{\mathrm{c},k}^{\delta_{\mathrm{c}},\mathrm{MMSE}} = 1 - R_{\mathrm{c},k}^{\delta_{\mathrm{c}}}$
  and $\xi_k^{\delta_{\mathrm{c}},\mathrm{MMSE}} = 1 - R_k^{\delta_{\mathrm{c}}}$.
  Eq. (22) (``, `RS_Radcom.tex:787`) then writes the communication subproblem objective
  as
  $$\min_{\mathbf{v}^{t+1}} -(1-\lambda)\sum_{k \in \mathcal{K}} \mu_k\left(-C_k + \xi_k^{\delta_{\mathrm{c}}}\right) + \frac{\rho}{2}\left\lVert \mathbf{D}_{\mathrm{p}}\mathbf{v}^{t+1} - \mathbf{D}_{\mathrm{p}}\mathbf{u}^t + \mathbf{d}^t \right\rVert_2^2.$$
- **Description of discrepancy**:
  1. When rates are measured in bits/s/Hz via $\log_2$, differentiating
     $w_k \varepsilon_k - \log_2(w_k)$ with respect to $w_k$ yields the stationary point
     $w_k^* = (\ln 2 \cdot \varepsilon_k)^{-1}$ rather than $w_k^{\mathrm{MMSE}} = \varepsilon_k^{-1}$;
     equivalently, the unit weight $w_k^{\mathrm{MMSE}} = (\varepsilon_k^{\mathrm{MMSE}})^{-1}$ is
     the global minimizer of the normalized augmented WMSE
     $\tilde{\xi}_k(g_k, w_k) = \frac{w_k \varepsilon_k - 1}{\ln 2} - \log_2(w_k) + 1$, which
     coincides with $w_k \varepsilon_k - \log_2(w_k)$ at $w_k = (\varepsilon_k^{\mathrm{MMSE}})^{-1}$
     and satisfies $\min_{g_k, w_k > 0} \tilde{\xi}_k(g_k, w_k) = 1 - R_k^{\delta_{\mathrm{c}}}$.
  2. Because $\xi_k^{\delta_{\mathrm{c}},\mathrm{MMSE}} = 1 - R_k^{\delta_{\mathrm{c}}}$ already
     negates the private rate $R_k^{\delta_{\mathrm{c}}}$, placing a leading minus sign in front
     of $(1-\lambda)\sum_{k \in \mathcal{K}} \mu_k(-C_k + \xi_k^{\delta_{\mathrm{c}}})$ in
     Eq. (22) introduces a double negation: at the MMSE weights it evaluates to
     $+(1-\lambda)\sum_{k \in \mathcal{K}} \mu_k(C_k + R_k^{\delta_{\mathrm{c}}} - 1) = +(1-\lambda)\mathrm{WSR} - (1-\lambda)\sum_k \mu_k$,
     which has the opposite sign of the ADMM $\mathbf{v}$-update objective
     $-(1-\lambda)\mathrm{WSR}$ in Eq. (11)/(14). Dropping the leading minus sign gives
     $+(1-\lambda)\sum_{k \in \mathcal{K}} \mu_k(\xi_k^{\delta_{\mathrm{c}}} - C_k)$, which
     equals $-(1-\lambda)\mathrm{WSR} + (1-\lambda)\sum_k \mu_k$ at the MMSE weights.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2103_07914.commonWmse_lt_one_sub_commonRate_at_scaled_weight` in
    `Papers/arxiv_2103_07914/AdmmWmmse.lean` proves that evaluating the unnormalized formula
    $w_{\mathrm{c},k} \varepsilon_{\mathrm{c},k}^{\mathrm{MMSE}} - \log_2(w_{\mathrm{c},k})$ at
    $w_{\mathrm{c},k} = (\ln 2 \cdot \varepsilon_{\mathrm{c},k}^{\mathrm{MMSE}})^{-1}$ yields a
    strictly smaller value than $1 - R_{\mathrm{c},k}$.
  - `Papers.arxiv_2103_07914.literalWmmseObjective_double_negation_counterexample` in
    `Papers/arxiv_2103_07914/AdmmWmmse.lean` proves on a non-degenerate $N_{\mathrm{t}} = 2$,
    $K = 2$, $P_{\mathrm{t}} = 2$, $\lambda = 1/2 \in (0, 1)$ feasible DFRC instance that the
    literal double-negated expression from Eq. (22) strictly disagrees with the ADMM
    $\mathbf{v}$-update objective plus $(1-\lambda)\sum_k \mu_k$.
- **Repaired Lean theorems**:
  - `Papers.arxiv_2103_07914.commonWmse_at_mmse` and
    `Papers.arxiv_2103_07914.privateWmse_at_mmse` verify the exact evaluation
    $\xi_k(g_k^{\mathrm{MMSE}}, w_k^{\mathrm{MMSE}}) = 1 - R_k$ at
    $w_k^{\mathrm{MMSE}} = (\varepsilon_k^{\mathrm{MMSE}})^{-1}$.
  - `Papers.arxiv_2103_07914.normalizedCommonWmse_ge_one_sub_commonRate` and
    `Papers.arxiv_2103_07914.normalizedPrivateWmse_ge_one_sub_privateRate` prove global
    variational optimality $\tilde{\xi}_k(g_k, w_k) \ge 1 - R_k$ for all $g_k \in \mathbb{C}$ and
    $w_k > 0$, with equality at $(g_k^{\mathrm{MMSE}}, w_k^{\mathrm{MMSE}})$.
  - `Papers.arxiv_2103_07914.wmmseCommonConstraint_iff_isCommonRateFeasible`,
    `Papers.arxiv_2103_07914.wmmseVUpdateObjective_at_mmse_eq`,
    `Papers.arxiv_2103_07914.convexOn_wmmseVUpdateObjective`,
    `Papers.arxiv_2103_07914.vUpdateObjective_add_const_le_normalizedWmmseVUpdateObjective`, and
    `Papers.arxiv_2103_07914.normalizedWmmseVUpdateObjective_at_mmse_eq` prove convexity and exact
    variational and pointwise equivalence between the repaired WMMSE objective
    $(1-\lambda)\sum_{k \in \mathcal{K}} \mu_k (\xi_k - C_k) + (\rho/2)\lVert \mathbf{D}_{\mathrm{p}}(\mathbf{v} - \mathbf{u}^t) + \mathbf{d}^t \rVert_2^2$
    and the ADMM $\mathbf{v}$-update objective plus $(1-\lambda)\sum_{k \in \mathcal{K}} \mu_k$.

---

### 3. Sign of the $-\rho\hat{\mathbf{d}}^t$ Term in the MM Linear Direction Vector $\hat{\mathbf{k}}'$ (Section V-B, `arXiv:2103.07914v1`)

- **Compiled source location**: `arXiv:2103.07914v1`, Section V-B, Eq. (31) (``,
  `RS_Radcom.tex:909–914`), the inline definition of $\hat{\mathbf{k}}'$ (``,
  `RS_Radcom.tex:916`), Eq. (32) (``, `RS_Radcom.tex:919`), and Eq. (33)
  (``, `RS_Radcom.tex:951`).
- **Source statement**: Eq. (31a) formulates the second-stage MM subproblem as
  $$\min_{\mathbf{p}_{\mathrm{u}}} \mathfrak{R}\left\{\mathbf{p}_{\mathrm{u}}^H \left[2(\mathbf{Q}' - \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k - \rho\hat{\mathbf{d}}^t\right]\right\},$$
  and line 916 defines
  $\hat{\mathbf{k}}' = -2(\mathbf{Q}' - \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k - \rho\hat{\mathbf{d}}^t$
  with the closed-form antenna update
  $\hat{\mathbf{p}}_j^{\mathrm{opt}} = \frac{\sqrt{P_{\mathrm{t}}/N_{\mathrm{t}}}}{\lVert \hat{\mathbf{k}}_j \rVert_2}\hat{\mathbf{k}}_j$
  in Eq. (33). (In addition, Eq. (31b) writes the per-antenna stream sum upper index as $K+1$
  instead of $K+2$, whereas Eq. (32) and Algorithm 3 use all $K+2$ stream entries per antenna.)
- **Description of discrepancy**: Because Eq. (33) aligns $\hat{\mathbf{p}}_j$ in the positive
  direction of $\hat{\mathbf{k}}_j$ (maximizing $\mathfrak{R}\{\hat{\mathbf{p}}_j^H \hat{\mathbf{k}}_j\}$
  by Cauchy-Schwarz), converting the minimization of
  $\mathfrak{R}\{\mathbf{p}_{\mathrm{u}}^H [2(\mathbf{Q}' - \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k - \rho\hat{\mathbf{d}}^t]\}$
  into maximization of $\mathfrak{R}\{\mathbf{p}_{\mathrm{u}}^H \hat{\mathbf{k}}'\}$ requires
  negating both terms of the bracket:
  $$\hat{\mathbf{k}}_{\mathrm{neg}}' = -\left[2(\mathbf{Q}' - \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k - \rho\hat{\mathbf{d}}^t\right] = -2(\mathbf{Q}' - \lambda_{\max}(\mathbf{Q}')\mathbf{I})\mathbf{p}_{\mathrm{u}}^k + \rho\hat{\mathbf{d}}^t.$$
  Leaving the second term as $-\rho\hat{\mathbf{d}}^t$ moves $\mathbf{p}_{\mathrm{u}}$ in the
  ascent direction of the ADMM penalty term $-\rho\mathfrak{R}\{\mathbf{p}_{\mathrm{u}}^H \hat{\mathbf{d}}^t\}$
  and can strictly increase the linear majorizer $f_{\mathrm{u}}^2(\mathbf{p}_{\mathrm{u}}, \mathbf{p}_{\mathrm{u}}^k)$.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2103_07914.mmDirection_sign_discrepancy_counterexample` in
  `Papers/arxiv_2103_07914/Majorization.lean` shows on a non-degenerate $N_{\mathrm{t}} = 2$,
  $K = 2$, $P_{\mathrm{t}} = 2$ feasible precoder $\mathbf{p}_{\mathrm{u}}^k$ satisfying
  `IsPerAntennaPowerFeasible 2 (precoderOfPVec p_uk)` with $\lambda = 0$, $\rho = 1$, exact
  $\lambda_{\max}(\mathbf{Q}')$ (`firstMajorizerMaxEig`), and $\hat{\mathbf{d}}^t = \mathbf{p}_{\mathrm{u}}^k$
  that the closed-form update Eq. (33) along `literalMmLinearDirection` produces $-\mathbf{p}_{\mathrm{u}}^k$
  and strictly increases `uUpdateSecondMajorizer`.
- **Repaired Lean theorems**:
  `Papers.arxiv_2103_07914.mmClosedFormAntennaSubvec_normSq`,
  `Papers.arxiv_2103_07914.mmClosedFormAntennaSubvec_le`,
  `Papers.arxiv_2103_07914.uUpdateQuarticObjective_mmStep_le`, and
  `Papers.arxiv_2103_07914.uUpdateQuarticObjective_mmStep_le_maxEig` in
  `Papers/arxiv_2103_07914/Majorization.lean` prove that the closed-form update Eq. (33) along the
  negated direction `mmNegLinearDirection` satisfies the uniform per-antenna power constraint over
  all $K+2$ streams and guarantees monotone descent
  $f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}^*) \le f_{\mathrm{u}}^2(\mathbf{p}_{\mathrm{u}}^*, \mathbf{p}_{\mathrm{u}}^k) \le f_{\mathrm{u}}(\mathbf{p}_{\mathrm{u}}^k)$.

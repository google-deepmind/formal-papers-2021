# On the Success Probability of Three Detectors for the Box-Constrained Integer Linear Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Jinming Wen and Xiao-Wen Chang
- **Source**: `arXiv:2108.00492v1` (https://arxiv.org/abs/2108.00492)
- **Namespace**: `Papers.arxiv_2108_00492`
- **Module Directory**: `Papers/arxiv_2108_00492/`

## Scope

This directory contains a Lean 4 formalization of `arXiv:2108.00492v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All analytical sections and appendices of the paper—Sections I–III, Section V, and Appendices A–F (Theorems 1–10, Corollaries 1–5, Lemma 1, Examples 1–2, thin QR factorization and original-model equivalence, and all intermediate equations and remarks)—are formalized in full on canonical Mathlib and TauCeti matrix, Euclidean norm, Lebesgue integral, error-function, and Gaussian measure carriers. Section IV of the source paper consists solely of numerical simulation plots and tables comparing empirical detection rates with the analytical formulas of Sections II–III and contains no mathematical propositions or theorems.

## Mathematical Overview

The paper studies the box-constrained integer linear model

$$y = A \hat{x} + v, \qquad v \sim \mathcal{N}(0, \sigma^2 I_m), \qquad \hat{x} \in \mathcal{B} = [\ell_1, u_1] \times \cdots \times [\ell_n, u_n] \subset \mathbb{Z}^n,$$

reduced via thin QR factorization of the full-column-rank matrix $A = Q R$ (with $Q \in \mathbb{R}^{m \times n}$, $Q^T Q = I_n$, and $R \in \mathbb{R}^{n \times n}$ upper triangular with $r_{ii} > 0$) to

$$\tilde{y} = R \hat{x} + \tilde{v}, \qquad \tilde{v} = Q^T v \sim \mathcal{N}(0, \sigma^2 I_n).$$

Three box-constrained detectors—the box-constrained rounding detector $x^{\mathrm{BR}}$, the box-constrained Babai detector $x^{\mathrm{BB}}$, and the box-constrained integer least squares (BILS) detector $x^{\mathrm{BL}}$—are analyzed under two settings:
1. **Deterministic $\hat{x}$**: $\hat{x} \in \mathcal{B}$ is a fixed vector, with success probabilities $P_{\mathrm{D}}^{\mathrm{BR}}(\hat{x})$, $P_{\mathrm{D}}^{\mathrm{BB}}(\hat{x})$, and $P_{\mathrm{D}}^{\mathrm{BL}}(\hat{x})$.
2. **Random $\hat{x}$**: $\hat{x}$ is uniformly distributed over $\mathcal{B}$ independently of $\tilde{v}$, with success probabilities $P_{\mathrm{R}}^{\mathrm{BR}}$, $P_{\mathrm{R}}^{\mathrm{BB}}$, and $P_{\mathrm{R}}^{\mathrm{BL}}$.

These are compared both against their unconstrained counterparts ($P^{\mathrm{OR}}$, $P^{\mathrm{OB}}$, $P^{\mathrm{OL}}$) and against one another.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section I & Section II-A | `Papers/arxiv_2108_00492/Defs.lean` | `bilsBox`, `bilsFinbox`, `card_bilsFinbox_eq_prod`, `bilsObjective`, `qrBilsObjective`, `qr_transformed_model`, `bilsObjective_eq_qrBilsObjective_add`, `bilsObjective_le_iff_qrBilsObjective_le`, `isMinOn_bilsObjective_iff_qrBilsObjective`, `IsBILSSolution`, `IsOILSSolution`, `roundNearestInt`, `boxClampInt`, `bilsRealLS`, `ordRoundingDetector`, `boxRoundingDetector`, `babaiCoord`, `ordBabaiDetector`, `boxBabaiDetector`, `boxRoundingInterval`, `ordRoundingDetector_eq_iff`, `boxRoundingDetector_eq_iff`, `ordBabaiDetector_eq_iff`, `boxBabaiDetector_eq_iff` |
| Section I Table I & Section II-C Eq. (22) | `Papers/arxiv_2108_00492/SuccessProb.lean` | `gaussianVecMeasure`, `gaussianVecMeasure_real_eq_integral`, `detDetectorSuccessProb`, `randDetectorSuccessProb`, `randDetectorSuccessProb_eq_sum_detDetectorSuccessProb`, `detBoxRoundingSuccessProb`, `randBoxRoundingSuccessProb`, `ordRoundingSuccessProb`, `detBoxBabaiSuccessProb`, `randBoxBabaiSuccessProb`, `ordBabaiSuccessProb`, `detBILSSuccessProb`, `randBILSSuccessProb`, `ordILSSuccessProb`, `phiSigma`, `phiSigma_eq_intervalIntegral_zero`, `phiSigma_eq_intervalIntegral_half`, `phiSigma_eq_setIntegral_Ioc_half`, `phiSigma_eq_setIntegral_Icc_half`, `phiSigma_pos`, `phiSigma_lt_one`, `strictMono_phiSigma` |
| Section II-D Lemma 1 & Appendix D | `Papers/arxiv_2108_00492/GaussianInequality.lean` | `symmERealInterval`, `symmChoiceInterval`, `integral_Icc_exp_neg_mul_sq_add_le`, `integral_symmERealInterval_exp_neg_mul_sq_add_le`, `integral_exp_neg_norm_upperTriangular_le_prod_ereal`, `integral_exp_neg_norm_upperTriangular_le_prod_choice`, `integral_exp_neg_norm_upperTriangular_le_prod_Icc`, `integral_exp_neg_norm_lowerTriangular_le_prod_ereal`, `integral_exp_neg_norm_lowerTriangular_le_prod_choice` |
| Section II-B, Section II-C, Section III-A & Appendices A, F | `Papers/arxiv_2108_00492/RoundingBabai.lean` | `detBoxRoundingSuccessProb_eq_integral` (Theorem 1), `ordRoundingSuccessProb_le_detBoxRoundingSuccessProb` (Corollary 1), `detBoxRoundingSuccessProb_eq_ordRoundingSuccessProb_iff` (Corollary 1 iff), `randBoxRoundingSuccessProb_eq_sum_choice_integral` (Theorem 2), `ordRoundingSuccessProb_lt_randBoxRoundingSuccessProb` (Corollary 2), `tendsto_randBoxRoundingSuccessProb_ordRoundingSuccessProb` (Corollary 2 limit), `detBoxBabaiSuccessProb_eq_prod` (Theorem 3), `ordBabaiSuccessProb_le_detBoxBabaiSuccessProb` (Corollary 3), `detBoxBabaiSuccessProb_le_prod_half_one_add_phiSigma` (Corollary 3), `randBoxBabaiSuccessProb_eq_prod` (Theorem 4), `ordBabaiSuccessProb_lt_randBoxBabaiSuccessProb` (Theorem 4), `tendsto_randBoxBabaiSuccessProb_ordBabaiSuccessProb` (Theorem 4), `ordRoundingSuccessProb_le_ordBabaiSuccessProb`, `detBoxRoundingSuccessProb_le_detBoxBabaiSuccessProb_of_interior`, `randBoxRoundingSuccessProb_le_randBoxBabaiSuccessProb` (Theorem 9) |
| Section II-D, Section III-B & Appendices B–C | `Papers/arxiv_2108_00492/BILSSuccessProb.lean` | `exists_isBILSSolution`, `exists_isOILSSolution`, `bilsVoronoiRegion`, `oilsVoronoiRegion`, `detBILSSuccessProb_eq_integral` (Theorem 5), `detBILSSuccessProb_eq_of_isBILSSolution`, `ordILSSuccessProb_eq_of_isOILSSolution`, `ordILSSuccessProb_le_detBILSSuccessProb` (Corollary 4), `detBILSSuccessProb_le_half_one_add_phiSigma_of_ne` (Theorem 6), `norm_upperCol_eq_norm_col`, `detBILSSuccessProb_le_half_one_add_phiSigma_min_col`, `detBILSSuccessProb_le_half_one_add_phiSigma_min_upperCol` (Theorem 6), `randBILSSuccessProb_eq_sum_detBILSSuccessProb` (Theorem 7), `randBILSSuccessProb_eq_of_isBILSSolution`, `ordILSSuccessProb_le_randBILSSuccessProb` (Corollary 5), `randDetectorSuccessProb_le_randBILSSuccessProb`, `randBoxBabaiSuccessProb_le_randBILSSuccessProb`, `ordBabaiSuccessProb_le_ordILSSuccessProb`, `detBoxBabaiSuccessProb_le_detBILSSuccessProb_of_interior` (Theorem 10) |
| Section I & Section II-A Eqs. (5), (6), (8) | `Papers/arxiv_2108_00492/QRReduction.lean` | `exists_qr_of_linearIndependent_cols`, `isMinOn_bilsObjective_univ_iff_qrBilsObjective`, `bilsRealLS_isUniqueMin`, `bilsRealLS_qr_isUniqueMin`, `map_transpose_mulVec_gaussianVecMeasure`, `hasLaw_transpose_mulVec_gaussianVecMeasure`, `detOriginalSuccessProb_eq_qr`, `randOriginalSuccessProb_eq_qr`, `detOriginalBILSSuccessProb_eq_qr`, `randOriginalBILSSuccessProb_eq_qr` |
| Section II-D Theorem 8, Appendix E & Section III-B diagonal tightness | `Papers/arxiv_2108_00492/BILSUpperBound.lean` | `bilsDualVoronoiRegion`, `bilsDualBoxRadius`, `detBILSSuccessProb_eq_dualVoronoi_integral`, `detBILSSuccessProb_le_dualBox_integral`, `bilsUpperBoundMu`, `randBILSSuccessProb_le_bilsUpperBoundMu` (Theorem 8), `bilsUpperBoundMu_eq_randBoxBabaiSuccessProb_of_isDiag`, `randBILSSuccessProb_eq_randBoxBabaiSuccessProb_of_isDiag`, `randBILSSuccessProb_eq_bilsUpperBoundMu_of_isDiag`, `boxBabaiDetector_eq_boxRoundingDetector_of_isDiag`, `isBILSSolution_boxBabaiDetector_of_isDiag` |
| Section III Examples 1 & 2, Section II-D & Section V remarks | `Papers/arxiv_2108_00492/DetectorExamples.lean` | `bilsVoronoiRegion_anti_box`, `detBILSSuccessProb_anti_box`, `randBILSSuccessProb_le_half_one_add_phiSigma_min_col`, `randBoxRounding_le_randBoxBabai_le_randBILS_le_bilsUpperBoundMu`, `example1Matrix`, `detBoxRoundingSuccessProb_example1_eq_integral`, `detBoxBabaiSuccessProb_example1_eq`, `detBoxBabaiSuccessProb_lt_detBoxRoundingSuccessProb_example1` (Example 1), `example2Matrix`, `detBoxBabaiSuccessProb_example2_eq`, `mem_bilsVoronoiRegion_example2_iff`, `bilsVoronoiRegion_example2_eq_union`, `detBILSSuccessProb_example2_eq_integral`, `detBILSSuccessProb_lt_detBoxBabaiSuccessProb_example2` (Example 2) |

## Source & Attribution

- **Title**: *On the Success Probability of Three Detectors for the Box-Constrained Integer Linear Model*
- **Author(s)**: Jinming Wen, Xiao Wen Chang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2108.00492 (`arXiv:2108.00492v1`); arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

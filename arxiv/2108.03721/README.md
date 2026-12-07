# Mean-Square Analysis of the NLMS Algorithm (`arXiv:2108.03721v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source (`Report_v2.tex`, `arXiv:2108.03721v1`) during Lean 4 formalization, together with their amended statements and formal counterexamples.

---

### Note 1: Cross-Moment $\mathbb{E}[s_{k\bar{k}}^2]$ (Eq. (32)–(35))

- **Location**: `Report_v2.tex`, Section IV-C (Eq. (32)–(35)).
- **Source statement**: For distinct indices $k \neq \bar{k}$ ($M \ge 3$) and pairwise distinct eigenvalues $\lambda_j > 0$, Eq. (32) writes
  $$\mathbb{E}[s_{k\bar{k}}^2] = \frac{p_k}{\lambda_k \lambda_{\bar{k}}} - \sum_{\substack{i=1 \\ i \neq k,\bar{k}}}^M p_i \left( \frac{2c_{ki} + 2c_{\bar{k}i}}{\sqrt{\lambda_k \lambda_{\bar{k}}}} + \ln(\lambda_{ki})^{2 c_{ki}\bar{\sigma}_{ki}} + \ln(\lambda_{\bar{k}i})^{2 c_{\bar{k}i}\bar{\sigma}_{\bar{k}i}} \right),$$
  with $\bar{\sigma}_{ji} = \frac{\sigma_j^{k\bar{k}}}{\lambda_i - \lambda_j}$ and $c_{ki} = \frac{(-\bar{\sigma}_{ki})^{M-1}}{\bar{\sigma}_{\bar{k}i} - \bar{\sigma}_{ki}}$ in Eq. (33)–(34), and Eq. (35) expands this into
  $$\mathbb{E}[s_{k\bar{k}}^2] = \frac{p_k}{\lambda_k\lambda_{\bar{k}}} - \frac{2(-1)^{M-1}\lambda_{k\bar{k}}^{(M-2)/2}}{\sqrt{\lambda_k\lambda_{\bar{k}}}} \left\{ \sum_{\substack{i=1 \\ i \neq k,\bar{k}}}^M \frac{p_i(1 + \ln(\lambda_{ki}))}{(\lambda_i - \lambda_k)^{M-2}\left[1 - \frac{\lambda_{\bar{k}k}^2(\lambda_i - \lambda_k)}{\lambda_i - \lambda_{\bar{k}}}\right]} + \sum_{\substack{i=1 \\ i \neq k,\bar{k}}}^M \frac{p_i(1 + \ln(\lambda_{\bar{k}i}))}{(\lambda_i - \lambda_{\bar{k}})^{M-2}\left[1 - \frac{\lambda_{k\bar{k}}^2(\lambda_i - \lambda_{\bar{k}})}{\lambda_i - \lambda_k}\right]} \right\}.$$
- **Note**:
  1. In Eq. (32), the leading constant term omits $p_{\bar{k}}$, since $1 - \sum_{i \neq k,\bar{k}} p_i = p_k + p_{\bar{k}}$ rather than $p_k$.
  2. In Eq. (32), the logarithmic terms are written as exponentiations $\ln(\lambda_{ki})^{2c_{ki}\bar{\sigma}_{ki}}$ and $\ln(\lambda_{\bar{k}i})^{2c_{\bar{k}i}\bar{\sigma}_{\bar{k}i}}$ instead of linear products $2c_{ki}\bar{\sigma}_{ki}\ln(\lambda_{ki})$ and $2c_{\bar{k}i}\bar{\sigma}_{\bar{k}i}\ln(\lambda_{\bar{k}i})$.
  3. In Eq. (33)–(34), the residue coefficients $c_{ki}$ and $c_{\bar{k}i}$ use the power $(-\bar{\sigma}_{ki})^{M-1}$ and $(-\bar{\sigma}_{\bar{k}i})^{M-1}$ instead of $(-\bar{\sigma}_{ki})^2$ and $(-\bar{\sigma}_{\bar{k}i})^2$ after canceling $x^{M-3}$ from $x^{M-1}$.
  4. Eq. (35) propagates these errors and introduces a broken $(1 + \ln \lambda_{ki})$ factoring.
- **Formal counterexamples**:
  - `Papers.arxiv_2108_03721.counterexample_finalsmom2` (`Papers/arxiv_2108_03721/IsotropicMoments.lean`) proves on $M = 4$ with $\lambda = (1, 2, 3, 4)$ and $(k, \bar{k}) = (0, 1)$ that $\mathbb{E}[s_{01}^2] \le 1/2 < 1 < \mathrm{paperSkkbarMom2Raw}(1, 2, 3, 4)$.
  - `Papers.arxiv_2108_03721.counterexample_finalsmom22` (`Papers/arxiv_2108_03721/IsotropicMoments.lean`) proves on the same instance that $\mathrm{paperSkkbarMom2Expanded}(1, 2, 3, 4) < 0 \le \mathbb{E}[s_{01}^2]$.
- **Amended formalization**: `Papers.arxiv_2108_03721.expect_rvSkkbar_sq` and `Papers.arxiv_2108_03721.whitenedB_offDiag_closed` / `momentB_offDiag_closed` (`Papers/arxiv_2108_03721/IsotropicMoments.lean`) establish the exact closed-form partial-fraction formula for $\mathbb{E}[s_{k\bar{k}}^2]$ and $B(k, \bar{k})$ for all $M \ge 3$ and pairwise distinct $\lambda_j > 0$.

---

### Note 2: Second Moment $\mathbb{E}[r^2]$ (Eq. (38))

- **Location**: `Report_v2.tex`, Section IV-D (Eq. (38)).
- **Source statement**: Evaluating $\mathbb{E}[r^2]$ from the PDF $p_r(x)$ in Eq. (37), the paper writes
  $$\mathbb{E}[r^2] = \sum_{m=1}^M \frac{\lambda_m^{M-1}}{|\Lambda| \prod_{\substack{i=1 \\ i \neq m}}^M (\lambda_{mi} - 1)} \int_0^\infty \frac{e^{-1/(\lambda_m x)}}{x^2}\,dx = \sum_{m=1}^M \frac{\lambda_m^M}{|\Lambda| \prod_{\substack{i=1 \\ i \neq m}}^M (\lambda_{mi} - 1)}.$$
- **Note**: The integral written in Eq. (38) integrates the density kernel $x^{-2} e^{-1/(\lambda_m x)}$ from $p_r(x)$ without multiplying by $x^2$. By the Lagrange interpolation identity (`sum_lagrangeWeight_eq_one` / `paperRMom2Raw_eq_one`), the resulting right-hand side is identically equal to $1$ for every $M \ge 1$ and every tuple of pairwise distinct nonzero eigenvalues $\lambda_1, \dots, \lambda_M$.
- **Formal counterexample**:
  - `Papers.arxiv_2108_03721.paperRMom2Raw_eq_one` (`Papers/arxiv_2108_03721/ReciprocalMomentsR.lean`) proves $\mathrm{paperRMom2Raw}(\lambda) = 1$ identically for all $M \ge 1$ and injective nonzero $\lambda$.
  - `Papers.arxiv_2108_03721.counterexample_secMomr` (`Papers/arxiv_2108_03721/ReciprocalMomentsR.lean`) proves on $M = 4$ with $\lambda = (2, 3, 4, 5)$ that $\mathbb{E}[r^2] \le 1 / 24 < 1 = \mathrm{paperRMom2Raw}(2, 3, 4, 5)$.
- **Amended formalization**: `Papers.arxiv_2108_03721.expect_rvR_sq` and `Papers.arxiv_2108_03721.expect_rvR_sq_det_form` (`Papers/arxiv_2108_03721/ReciprocalMomentsR.lean`) prove the exact closed-form identity
  $$\mathbb{E}[r^2] = -\sum_{m=1}^M \frac{p_m}{\lambda_m^2} \ln \lambda_m = -\sum_{m=1}^M \frac{\lambda_m^{M-2} \ln \lambda_m}{|\Lambda| \prod_{i \neq m} (\lambda_{mi} - 1)}$$
  for all $M \ge 3$ and pairwise distinct $\lambda_j > 0$.

## Source & Attribution

- **Title**: *Mean-square Analysis of the NLMS Algorithm*
- **Author(s)**: Tareq Y. Al-Naffouri, Muhammad Moinuddin, Anum Ali
- **Copyright**: Copyright © 2021 Tareq Y. Al-Naffouri, Muhammad Moinuddin, Anum Ali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.03721 (`arXiv:2108.03721v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a `sorry`-free Lean 4 formalization of `arXiv:2108.03721v1` (`Report_v2.tex`), built on canonical `Mathlib` and `TauCeti` carriers (`Matrix`, `Matrix.PosDef`, `Matrix.IsHermitian`, `Matrix.unitaryGroup`, `TauCeti.Probability.properComplexGaussianMeasure`, `TauCeti.Probability.expMeasure`, `TauCeti.Probability.gammaMeasure`, `TauCeti.Probability.hypoexponentialMeasure`, `ProbabilityTheory.cdf`, `MeasureTheory.HasPDF`). All declarations live inside `namespace Papers.arxiv_2108_03721` and depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

| Module | Contents | Paper Correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv_2108.03721.lean` | Root umbrella re-exporting all 8 paper modules | Full paper |
| `Papers/arxiv_2108.03721/Defs.lean` | Quadratic forms, Lagrange interpolation weights, beta & Euler hypergeometric functions, $\mathcal{CN}(0,\Lambda)$ Gaussian laws, whitened variables ($s_k, s_{k\bar{k}}, z_k, r, a_k$), moment matrices ($A, B, C, F$), whitening factorizations, Table 2/3 identities | Sections II–III (Eq. (6)–(17), Tables 2–3) |
| `Papers/arxiv_2108.03721/ExponentialIntegrals.lean` | Exact improper exponential-rational integrals $\int_0^\infty e^{-ax}/(b+cx)\,dx$ and $\int_0^\infty e^{-ax}/(b+cx)^2\,dx$ in closed form | Appendix A / Section IV integral evaluations |
| `Papers/arxiv_2108.03721/IsotropicMoments.lean` | CDFs and first/second moments of $s_{k\bar{k}}$ and $s_k$, closed-form entries of $A$ and $B$, and counterexamples for Eq. (32) / (35) | Section IV-A–C, Appendix A (Eq. (20)–(35)) |
| `Papers/arxiv_2108.03721/ReciprocalMomentsR.lean` | CDF, PDF, and repaired second moment $\mathbb{E}[r^2]$, plus counterexample for literal Eq. (38) | Section IV-D (Eq. (36)–(38)) |
| `Papers/arxiv_2108.03721/ReciprocalMomentsZ.lean` | Conditional PDF & second moment of $z_k$ given $a_k$, marginal PDF of $a_k$, and unconditional $\mathbb{E}[z_k^2]$ | Section IV-E (Eq. (41)–(45)) |
| `Papers/arxiv_2108.03721/Performance.lean` | NLMS update & weight-error recursion, unitary diagonalization invariance, trace identities, and exact one-step weighted variance recursion | Section II-A–B (Eq. (1)–(5)) |
| `Papers/arxiv_2108.03721/LearningCurves.lean` | Closed-form diagonal entries of $\bar{C}$ and $C$, transient EMSE/MSD learning curves, and exact mean stability criterion | Section II–IV, Table 1 (Rows 1–3) |
| `Papers/arxiv_2108.03721/SteadyState.lean` | Exact mean-square stability criterion, asymptotic tracking and steady-state EMSE/MSD limits, and Section V exponential Toeplitz correlation model | Section II-B (Eq. (8)), Table 1 (Rows 4–7), Section V |

## Main Formalized Results

1. **System Model, Diagonalization & Weighted Variance Recursion (`Performance.lean`)**:
   - `estError_eq_weightError`, `weightError_succ`, `weightError_succ_proj`: exact NLMS weight-error recursion with time-varying optimal weight $w_i^o = w_{i-1}^o + q_i$.
   - `weightError_unitary_conj`, `vecNormSq_weightError_unitary_conj`, `dotProduct_weightError_unitary_conj`, `hasLaw_map_star_mulVec_properComplexGaussian`: unitary diagonalization $R = U \Lambda U^H$ invariance reducing correlated Gaussian regressors $\mathcal{CN}(0, R)$ to independent diagonal Gaussian regressors $\mathcal{CN}(0, \Lambda)$.
   - `weighted_variance_step`: exact one-step weighted variance recursion $\mathbb{E}[\|\tilde{w}_{i+1}\|_\sigma^2] = \mathbb{E}[\|\tilde{w}_i\|_{F\sigma}^2] + \mu^2 \sigma_v^2 \mathbb{E}[\|u_i\|_\sigma^2 / (\|u_i\|^2)^2] + \mathbb{E}[\|q_i\|_{F\sigma}^2]$ for $M \ge 2$ with $F = I - \mu A + \mu^2 B$.
2. **Closed-Form Moments of $s_k$, $s_{k\bar{k}}$, $r$, $z_k$, $A$, $B$, and $C$ (`IsotropicMoments.lean`, `ReciprocalMomentsR.lean`, `ReciprocalMomentsZ.lean`, `LearningCurves.lean`)**:
   - `cdf_rvSkkbar`, `cdf_rvSk`, `expect_rvSk`, `expect_rvSk_sq`, `expect_rvSkkbar_sq`, `momentA_diag_closed`, `momentB_diag_closed`, `momentB_offDiag_closed`.
   - `cdf_rvR`, `pdfR`, `map_rvR_eq_withDensity`, `expect_rvR_sq` (repaired closed-form $\mathbb{E}[r^2]$).
   - `condPdfZk`, `map_mobius_zk_eq_withDensity`, `condMomZkSq`, `integral_sq_condPdfZk`, `pdfAk`, `map_rvAk_diagComplexGaussian_eq_withDensity`, `expect_rvZk_sq`, `momentC_diag_closed`.
3. **Stability Criteria, Transient Learning Curves, Steady-State Limits & Section V Model (`LearningCurves.lean`, `SteadyState.lean`)**:
   - `weighted_variance_transient`, `emse_learning_curve`, `emse_learning_curve_trace`, `msd_learning_curve`, `msd_learning_curve_trace` (Table 1, Rows 1–2).
   - `mean_weightError_step`, `mean_stability_iff`, `tendsto_mean_weightError_zero`: necessary and sufficient mean stability condition $0 < \mu < 2 / \lambda_{\max}(\frac{1}{2} A)$ (Table 1, Row 3).
   - `mean_square_stability_eigenvalues_lt_one`: Schur stability ($|\lambda_k(F)| < 1$) under $0 < \mu < 1 / \lambda_{\max}(A^{-1/2} B A^{-1/2})$ (Table 1, Row 4).
   - `tendsto_tracking_emse`, `tendsto_tracking_emse_trace`, `tendsto_steadyState_emse`, `tendsto_steadyState_emse_trace`, `tendsto_steadyState_msd`, `tendsto_steadyState_msd_trace` (Eq. (8) and Table 1, Rows 5–7).
   - `benchmarkOptimalWeight`, `toeplitzCorrMatrix`, `toeplitzCorrMatrix_zero`, `toeplitzCorrMatrix_posDef` (Section V simulation setup).

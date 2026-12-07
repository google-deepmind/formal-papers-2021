# A Compound Poisson Perspective of Ewens–Pitman Sampling Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Emanuele Dolera and Stefano Favaro, *A compound Poisson perspective of Ewens-Pitman sampling model* (`arXiv:2111.02731v1`).

## Formalization Notes

The notes below record minor typographical discrepancies in intermediate display formulas of Emanuele Dolera and Stefano Favaro, *A compound Poisson perspective of Ewens-Pitman sampling model* (`arXiv:2111.02731v1`, `main.tex`), together with their corrected statements and Lean 4 verification. None of these items affects the validity of Theorems 1, 2, or 4.

---

### 1. Missing Exponential Factor in the PGF of $\tilde{X}_{\alpha, z, n}$ (`main.tex` line 505)

- **Source location**: `arXiv:2111.02731v1`, `main.tex`, line 505 (proof of Theorem 4 (ii)).
- **Source statement**: For $\alpha < 0$, $z < 0$, $n \in \mathbb{N}$, and $s \in [0, 1]$, the probability generating function of $\tilde{X}_{\alpha, z, n}$ (defined in Eq. (18), line 362) is written as
  $$\mathbb{E}\!\left[s^{\tilde{X}_{\alpha,z,n}}\right] := \frac{B_n(-sz)}{B_n(-z)}.$$
- **Note**: By definition (Eq. (18)), for $x \ge 1$,
  $$\Pr[\tilde{X}_{\alpha,z,n} = x] = \frac{1}{\sum_{j=1}^n \mathscr{C}(n, j; \alpha) z^j}\, \frac{e^z (-z)^x \Gamma(-x\alpha + n)}{x!\, \Gamma(-x\alpha)},$$
  and $\Pr[\tilde{X}_{\alpha,z,n} = 0] = 0$. Summing $s^x \Pr[\tilde{X}_{\alpha,z,n} = x]$ over $x \ge 1$ yields
  $$\mathbb{E}\!\left[s^{\tilde{X}_{\alpha,z,n}}\right] = e^{z(1 - s)}\, \frac{B_n(\alpha, sz)}{B_n(\alpha, z)} = e^{z(1 - s)}\, \frac{B_n(-sz)}{B_n(-z)},$$
  where $B_n(w) := \sum_{j=0}^n \mathscr{C}(n, j; -\sigma) (-w)^j = B_n(\alpha, -w)$ for $\alpha = -\sigma$ and $z = -\zeta$. The printed expression omits the prefactor $e^{z(1 - s)}$ (for instance, at $s = 0$ one has $\mathbb{E}[0^{\tilde{X}_{\alpha,z,n}}] = 0$, whereas at $s = 1/2$, $\alpha = -1$, $z = -1$, $n = 1$ one has $\mathbb{E}[(1/2)^{\tilde{X}_{-1,-1,1}}] = \frac{1}{2} e^{-1/2} \ne \frac{1}{2} = B_1(1/2)/B_1(1)$). In the asymptotic step immediately following (Eq. (26)), $s_n = s^{n^{\alpha/(1-\alpha)}} \to 1$ as $n \to \infty$, so $e^{z(1 - s_n)} \to 1$ and the weak convergence conclusion Eq. (26) remains valid.
- **Lean counterexample & amended theorem**:
  - Counterexample at $\alpha = -1 < 0$, $z = -1 < 0$, $n = 1 \ge 1$, $s = 1/2$: `Papers.arxiv_2111_02731.tildeXPMF_pgf_counterexample_at_neg_one` in `Papers/arxiv_2111_02731/NegativeRegimeMain.lean`.
  - Repaired PGF identity for all $\alpha < 0$, $z < 0$, $s > 0$, $n \ge 1$: `Papers.arxiv_2111_02731.hasSum_pow_mul_tildeXPMF` in `Papers/arxiv_2111_02731/NegativeRegimeMain.lean`.

---

### 2. Parameter Symbol & Equation Reference Typos in Intermediate Displays (`main.tex` lines 331, 335, 339, 417)

- **Source locations**: `arXiv:2111.02731v1`, `main.tex`, lines 331, 335, 339 (proof of Theorem 1 (ii)) and line 417 (discussion after Theorem 2 (ii)).
- **Discrepancies**:
  1. On lines 331 and 335, the fixed parameter $\zeta = -z > 0$ is written as $w$ in $e^{-w(s-1)}$ (line 331) and $(\sigma w)^{\frac{1}{1+\sigma}}$ (line 335).
  2. On line 339, the falling factorial moment in the negative regime ($\alpha = -\sigma < 0$, $z = -\zeta < 0$) is printed as $\mathbb{E}[(M_r(-\sigma, \zeta, n))_{[s]}]$ with $+\zeta$ instead of $-\zeta$; the subsequent lines 343–347 evaluate at $(-\zeta)^j$ and $(-\zeta)^s$.
  3. On line 417, the mixing distribution of $m$ in Theorem 2 (ii) is cited as Eq. (17) ($\bar{X}_{\alpha,\theta,n}$) instead of Eq. (18) ($\tilde{X}_{\alpha,z,n}$).
- **Lean formalization**: Formalized with the consistent parameters $\alpha < 0, z < 0$ and mixing law `tildeXMeasure` (Eq. (18)) in `Papers.arxiv_2111_02731.nbSamplingProb_eq_tsum_epSamplingProb` (`Papers/arxiv_2111_02731/SamplingModels.lean`) and `Papers.arxiv_2111_02731.tendsto_nbCoord_neg` (`Papers/arxiv_2111_02731/NegativeRegimeMain.lean`).

## Source & Attribution

- **Title**: *A compound Poisson perspective of Ewens-Pitman sampling model*
- **Author(s)**: Emanuele Dolera, Stefano Favaro
- **Copyright**: Copyright © 2021 Emanuele Dolera, Stefano Favaro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.02731 (`arXiv:2111.02731v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all formal definitions, distributional identities, and asymptotic theorems in Sections 1 and 2 of `arXiv:2111.02731v1` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Section 1 (Introduction)**: Ewens–Pitman sampling model (`EP-SM`), Ewens sampling model (`E-SM`, $\alpha = 0$), and log-series compound Poisson sampling model (`LS-CPSM`) with exact equivalence $p_{\mathrm{LS}}(\theta, n; x) = p_{\mathrm{EP}}(0, \theta, n; x)$.
- **Section 2 (Main Results)**:
  - Negative binomial compound Poisson sampling model (`NB-CPSM`) in both parameter regimes ($\alpha \in (0, 1), z > 0$ and $\alpha < 0, z < 0$), the underlying compound Poisson population conditioning constructions for `LS-CPSM` and `NB-CPSM` (Eqs. (2)–(5), `CompoundPoissonModel.lean`), and weak/pointwise convergence to `LS-CPSM` as $\alpha \to 0$ with $z = \theta / \alpha$.
  - **Theorem 1** (Eqs. (6)–(9)): large-$n$ weak limits in `ProbabilityMeasure ℝ` of the block count $K(\alpha, z, n)$ and frequency counts $M_r(\alpha, z, n)$ under `NB-CPSM` in both regimes ($\alpha \in (0, 1), z > 0$ and $\alpha < 0, z < 0$).
  - Latent mixing distributions $\bar{X}_{\alpha, \theta, n} \stackrel{d}{=} G_{\theta + n, 1}^{\alpha} S_{\alpha, \theta}$ (Eq. (17)) and $\tilde{X}_{\alpha, z, n}$ on $\mathbb{N}$ (Eq. (18)).
  - **Theorem 2**: exact compound-Poisson / randomized-EP-SM mixture identities relating `EP-SM` and `NB-CPSM` in both parameter regimes.
  - **Theorem 4** (Eqs. (22)–(25)): Pitman's $\alpha$-diversity weak limit $K_n(\alpha, \theta) / n^{\alpha} \stackrel{w}{\longrightarrow} S_{\alpha, \theta}$ for $\alpha \in (0, 1), \theta > -\alpha$ (`tendsto_epBlockCount_div_rpow_pos`), proved following `main.tex` via Theorem 2 (i) (`epBlockCount_singleton_eq_integral_barX`), the total-variation approximation Eq. (24) (`tendsto_tvDist_nbBlockCount_shifted_poisson`, built on the uniform Sibuya local limit theorem `tendsto_sibuya_llt_uniform`), Eq. (25) (`kolmogorovCdfDist_epBlockCount_div_sml_le` instantiating `kolmogorovCdfDist_epBlockCount_div_le`), $L^1$ Scheffé convergence of $d_n(t)/d_n^*(t)$ (`tendsto_integral_abs_sub_dStar`), and dominated convergence / Poisson law of large numbers; and the negative-regime rescaled block-count limit $K(\alpha, z, n) / n^{-\alpha / (1 - \alpha)} \stackrel{w}{\longrightarrow} (\alpha z)^{1/(1-\alpha)} / (-\alpha)$ for $\alpha < 0, z < 0$ via Theorem 2 (ii) and $\tilde{X}_{\alpha, z, n}$ concentration (Eq. (26)).
- **Section 3 (Discussion)**: Expository remarks and an open conjecture regarding $\alpha$-stable Poisson–Kingman sampling models (no formal theorems are stated in Section 3).

All declarations live in `namespace Papers.arxiv_2111_02731`.

## Module Structure & Source Correspondence

| Module | Source Reference (`arXiv:2111.02731v1`) | Main Formalized Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2111_02731/GeneralizedFactorial.lean` | Preliminaries on generalized factorial coefficients $\mathscr{C}(n, k; \alpha)$ & Charalambides–Toscano identities | `genFactCoeff`, `sum_genFactCoeff_mul_ascPochhammer`, `sum_genFactCoeff_mul_pow_eq_sum_regularizedUpperGamma`, `sum_genFactCoeff_neg_eq_stirling`, `hasSum_genFactCoeff_neg_poisson` |
| `Papers/arxiv_2111_02731/AsymptoticHelpers.lean` | Gamma ratio, regularized upper incomplete Gamma, Poisson tail, & Chen–Stein TV bounds | `tendsto_gamma_add_div_gamma_add_mul_rpow`, `tendsto_regularizedUpperGamma_nat_atTop`, `tendsto_sum_ascPochhammer_tail_zero`, `tendsto_shifted_poisson_div_rpow`, `tvDist_poissonMeasure_le_div_sqrt` |
| `Papers/arxiv_2111_02731/ScaledMittagLeffler.lean` | Eq. (17): positive $\alpha$-stable density $f_\alpha$, scaled Mittag–Leffler law $S_{\alpha,\theta}$, & $\bar{X}_{\alpha,\theta,n}$ | `posStableDensity`, `posStableMeasure`, `scaledMittagLefflerPDFReal`, `scaledMittagLefflerMeasure`, `isMomentDeterminate_scaledMittagLefflerMeasure`, `barXMeasure`, `barXPDFReal` |
| `Papers/arxiv_2111_02731/PartitionFrequencies.lean` | Frequency-vector combinatorics on $\{x \in \mathbb{N}^n : \sum_{i=1}^n i x_i = n\}$ | `blockCount`, `totalSize`, `freqVecs`, `freqVecsWithBlocks`, `epBlockWeightOne`, `epAscendingProd`, `sum_freqVecs_epAscendingProd_mul_epBlockWeightOne`, `sum_freqVecs_descFactorial_mul` |
| `Papers/arxiv_2111_02731/SamplingModels.lean` | Sections 1–2.1 & Theorem 2 (Eqs. (1)–(5), (18)) | `epSamplingProb`, `epSamplingMeasure`, `lsCompoundPoissonProb`, `lsCompoundPoissonProb_eq_epSamplingProb_zero`, `nbNormalizer`, `nbSamplingProb`, `nbSamplingMeasure`, `tendsto_nbSamplingProb_zero`, `tildeXPMF`, `tildeXMeasure`, `epSamplingProb_eq_integral_nbSamplingProb`, `epSamplingProb_eq_lintegral_barXMeasure`, `hasSum_epSamplingProb_mul_tildeXPMF`, `nbSamplingProb_eq_tsum_epSamplingProb` |
| `Papers/arxiv_2111_02731/CompoundPoissonModel.lean` | Sections 1 & 2.1 (Eqs. (2)–(5)): compound Poisson conditioning constructions for LS-CPSM & NB-CPSM | `logSeriesPMF`, `nbTypePMF`, `cpSampleMeasure`, `lsCompoundPoisson_cond_eq_lsCompoundPoissonProb`, `cond_cpSampleMeasure_map_cpFreqVec_ls`, `nbCompoundPoisson_cond_eq_nbSamplingProb`, `cond_cpSampleMeasure_map_cpFreqVec_nb` |
| `Papers/arxiv_2111_02731/NegativeRegimeAsymptotics.lean` | Section 2.1 negative-regime weight bounds & discrete concentration helpers | `negRegimeWeight`, `hasSum_negRegimeWeight`, `negRegimeWeight_succ_div`, `sum_inv_add_bounds`, `prod_one_add_div_bounds`, `tendsto_dirac_of_tendsto_measureReal_abs_sub_ge`, `tendsto_tildeXMeasure_upper_tail` |
| `Papers/arxiv_2111_02731/PositiveRegimeAsymptotics.lean` | Theorem 1 (i) (Eq. (6)): $B_n(\alpha, z) \sim -z e^z (-\alpha)_{(n)}$ & $K(\alpha, z, n) \stackrel{w}{\longrightarrow} 1 + P_z$ | `tendsto_pmf_of_tendsto_pgf_Ioo`, `tendsto_nbNormalizer_div_exp_mul_ascPochhammer`, `tendsto_nbBlockCount_pos` |
| `Papers/arxiv_2111_02731/NormalizerAsymptotics.lean` | Theorem 4 (i) (`main.tex` line 475): normalizer ratio $d_n(t)/d_n^*(t)$ & $L^1$ Scheffé convergence | `dStar`, `tendsto_nbNormalizer_div_dStar`, `tendsto_integral_abs_sub_dStar` |
| `Papers/arxiv_2111_02731/SibuyaFourier.lean` | Theorem 4 (i): Fourier integral representation for $\mathscr{C}(n, k; \alpha)$ | `factorial_div_mul_genFactCoeff_eq_integral` |
| `Papers/arxiv_2111_02731/SibuyaLocalLimit.lean` | Theorem 4 (i) (Eq. (24)): uniform Sibuya local limit theorem & total-variation approximation | `tendsto_sibuya_llt_uniform`, `tendsto_tvDist_nbBlockCount_shifted_poisson` |
| `Papers/arxiv_2111_02731/PositiveRegimeDiversity.lean` | Theorem 4 (i) (Eq. (25)): first two Kolmogorov-distance convergence terms | `tendsto_kolmogorovCdfDist_ep_nb_mix`, `tendsto_kolmogorovCdfDist_nb_mix_poisson_mix` |
| `Papers/arxiv_2111_02731/PositiveRegimeLimits.lean` | Theorem 1 (i) (Eq. (7)), Theorem 2 (i) block-count mixture, & Theorem 4 (i) (Eqs. (22), (25)) | `tendsto_nbCoord_pos`, `kolmogorovCdfDist_epBlockCount_div_le`, `kolmogorovCdfDist_epBlockCount_div_sml_le`, `epBlockCount_singleton_eq_integral_barX`, `tendsto_epBlockCount_div_rpow_pos` |
| `Papers/arxiv_2111_02731/NegativeRegimeLimits.lean` | Proof of Theorem 4 (ii) (Eq. (26)): $\tilde{X}_{\alpha, z, n} / n^{-\alpha/(1-\alpha)} \stackrel{w}{\longrightarrow} (\alpha z)^{1/(1-\alpha)} / (-\alpha)$ | `tendsto_tildeXMeasure_lower_tail`, `tendsto_tildeXMeasure_div_rpow` |
| `Papers/arxiv_2111_02731/NegativeRegimeMain.lean` | Theorem 1 (ii) (Eqs. (8)–(9)) & Theorem 4 (ii) (Eqs. (21), (23)) | `tendsto_nbNormalizer_sub_div_nbNormalizer`, `epBlockCount_neg_expected_deficit`, `tendsto_epBlockCount_neg`, `tendsto_nbBlockCount_div_rpow_neg`, `tendsto_nbCoord_neg`, `hasSum_pow_mul_tildeXPMF` |

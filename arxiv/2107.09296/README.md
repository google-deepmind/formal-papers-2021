# Generalized Maximum Likelihood Estimation of the Mean of Parameters of Mixtures, with Applications to Sampling (`arXiv:2107.09296`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Generalized maximum likelihood estimation of the mean of parameters of mixtures, with applications to sampling*
- **Author(s)**: Eitan Greenshtein, Ya'acov Ritov
- **Copyright**: Copyright © 2021 Eitan Greenshtein, Ya'acov Ritov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.09296 (`arXiv:2107.09296v2`, updated 2022-07-28); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, examples, lemmas, theorems, corollaries, remarks, and confidence-interval results of Greenshtein and Ritov (`arXiv:2107.09296v2`, `GMLE-EJS.july26.tex`, updated 2022-07-28) inside `namespace Papers.arxiv_2107_09296`, verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or megatheorems.

In particular, both cited external ingredients in Section 3.1.1—bivariate Poisson mixture identifiability (Karlis and Xekalaki 2005) and weak consistency of the bivariate Poisson GMLE (Kiefer and Wolfowitz 1956)—as well as the multinomial Wilks chi-squared limit in Section 5 are proved directly in Lean under standard Lean axioms.

In Section 3.1.2 of the v2 manuscript (`GMLE-EJS.july26.tex`, Eqs. (3)–(4), L473–486), the authors also include an informal linear-span and inverse-function-theorem discussion of non-identifiability for Model (i) when $\kappa_i$ takes values in a bounded set; the concrete $\kappa = 1$ non-identifiability result is formalized in Example 1 (`not_isMixtureIdentifiable_modelOneKernel_one`, `exampleOne_gmle_and_disagreement`). Sections 4 (*Simulations*, Tables 1–4) and 6 (*Real Data Example*, Tel-Aviv home-ownership Table 5) consist of empirical simulation tables and real-data illustrations without mathematical theorems and are not formalized.

## Module Structure

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2107_09296.Defs` | Sections 1–2, 3.1.1 | `etaFunctional`, `naiveEstimator`, `extremeCollapsingEstimator`, `modelOneKernel`, `modelTwoKernel`, `reparamXi`, `bivPoissonKernel`, Poisson thinning (`modelTwoKernel_eq_bivPoissonKernel`), Section 2.1 truncated reweighting (`truncatedReweight_eq_etaFunctional`) |
| `Papers.arxiv_2107_09296.PoissonIdentifiability` | Section 3.1.1 | Compactified bivariate Poisson kernel on $[0,1]^2$ (`expEmbed`, `compactBivPoissonKernel`), bivariate and univariate Poisson mixture identifiability (`isMixtureIdentifiable_bivPoissonKernel`, `isMixtureIdentifiable_poissonKernel1D`) |
| `Papers.arxiv_2107_09296.ModelTwoConsistency` | Section 3.1.1 | Lindsay's first-order GMLE inequality (`avg_div_mixingDensity_le_one_of_isGMLE`), Theorem 1 (`theorem_modelTwo_gmle_weak_consistency`), Corollary 1 (`corollary_modelTwo_eta_consistency`, `corollary_modelTwo_eta_consistency_ae_continuous`), mean-$p$ consistency via $\psi_\varepsilon$ (`theorem_modelTwo_mean_p_consistency`) |
| `Papers.arxiv_2107_09296.Representations` | Sections 3.1.2, 3.2 | Example 1 (`exampleOne_gmle_and_disagreement`, `not_isMixtureIdentifiable_modelOneKernel_one`), Theorem 2 (`theorem_agreement`, `theorem_agreement_of_integrable`), Theorem 3 (`theorem_expfam_multi`, `theorem_expfam`, `theorem_expfam_gaussian_witness`, `theorem_expfam_exponential_witness`), Example 2 (`exampleTwo_gmle_and_unique_mean`) |
| `Papers.arxiv_2107_09296.TriangularUniformSLLN` | Section 3.3, Appendix | `AssumptionsA1toA5`, `withReplacementMeasure` ($G_1^n$), `withoutReplacementMeasure` ($G_2^n$), Eq. (6) (`eq_three_sum_expectation`), fourth-moment concentration (`pi_measureReal_abs_avg_sub_le`), expected log-likelihood limit (`tendsto_expectedLogLik`), Appendix Lemma 1 (`lemma_one_withReplacement`, `lemma_one_withoutReplacement`) |
| `Papers.arxiv_2107_09296.WeakConvergence` | Section 3.3 | KL maximizer uniqueness (`expectedLogLik_le_self`, `eq_of_expectedLogLik_eq_self`), Theorem 4 (`theorem_weak_convergence_withoutReplacement`, `theorem_weak_convergence_withReplacement` and continuous-function variants), compound-decision posterior convergence Remark (`remark_compound_decision_posterior_convergence`, `remark_compound_decision_posterior_convergence_fixed`), compact Poisson non-vacuity witness (`assumptionsA1toA5_compactPoisson`) |
| `Papers.arxiv_2107_09296.ConfidenceInterval` | Section 5 | `empProp`, `cellLogLik`, `multinomialWilksStat`, `gammaAlpha`, `etaLower`, `etaUpper`, convexity of $\Gamma_\alpha$ (`convexComb_mem_gammaAlpha`), multinomial Wilks $\chi^2_{M-1}$ convergence (`tendstoInDistribution_multinomialWilksStat_multinomialMeasure`), asymptotic conservative $(1-\alpha)$ coverage (`liminf_coverage_ge_of_wilks`) |

## Paper-to-Lean Result Correspondence

| Paper Result (`GMLE-EJS.july26.tex`, arXiv v2) | Lean Declaration (`Papers.arxiv_2107_09296.*`) |
| :--- | :--- |
| Section 2.1 truncated reweighting (L334–342) | `truncatedReweight_eq_etaFunctional` |
| Section 3.1.1 Poisson thinning reparametrization (L381–388) | `reparamXi`, `modelTwoKernel_eq_bivPoissonKernel`, `mixingDensity_modelTwoKernel_eq_bivPoissonKernel` |
| Section 3.1.1 bivariate Poisson identifiability (L390–398) | `isMixtureIdentifiable_bivPoissonKernel` |
| Theorem 1 (L390–398) | `theorem_modelTwo_gmle_weak_consistency` |
| Corollary 1 (L399–403) | `corollary_modelTwo_eta_consistency`, `corollary_modelTwo_eta_consistency_ae_continuous` |
| Section 3.1.1 mean-$p$ consistency via $\psi_\varepsilon$ (L406–409) | `psiEps`, `theorem_modelTwo_mean_p_consistency` |
| Example 1 (L460–470) | `not_isMixtureIdentifiable_modelOneKernel_one`, `exampleOne_gmle_and_disagreement`, `exampleOne_witness_fin4` |
| Theorem 2, Eq. (5) (L513–518) | `theorem_agreement`, `theorem_agreement_of_integrable` |
| Theorem 3 (L581–590) | `theorem_expfam_multi`, `theorem_expfam`, `theorem_expfam_gaussian_witness`, `theorem_expfam_exponential_witness` |
| Example 2 (L621–629) | `exampleTwo_gmle_and_unique_mean`, `exampleTwo_witness_fin2` |
| Section 3.3 Eq. (6) (L766) | `eq_three_sum_expectation` |
| Appendix Lemma 1 (L1307–1318) | `lemma_one_withReplacement`, `lemma_one_withoutReplacement` |
| Theorem 4 (L662–667, L706–736) | `theorem_weak_convergence_withoutReplacement`, `theorem_weak_convergence_withoutReplacement_of_continuous`, `theorem_weak_convergence_withReplacement`, `theorem_weak_convergence_withReplacement_of_continuous` |
| Section 3.3 Remark on compound decision (L941–947) | `remark_compound_decision_posterior_convergence`, `remark_compound_decision_posterior_convergence_fixed` |
| Section 5 confidence interval (L1110–1149) | `convexComb_mem_gammaAlpha`, `mem_Icc_etaLower_etaUpper_of_mem`, `tendstoInDistribution_multinomialWilksStat_multinomialMeasure`, `liminf_coverage_ge_of_wilks` |

## Formalization Notes

All mathematical claims in Eitan Greenshtein and Ya'acov Ritov, *Generalized maximum likelihood estimation of the mean of parameters of mixtures, with applications to sampling* (`arXiv:2107.09296v2`, `GMLE-EJS.july26.tex`, updated 2022-07-28) are formalized under standard Lean axioms. During formalization, two minor technical formulations in the manuscript were strengthened or repaired so that the theorems hold rigorously as stated, and several standing hypotheses were made explicit:

1. **Corollary 1 (`GMLE-EJS.july26.tex`, L399–403) — ambient boundedness and continuity of $\psi$**:
   The manuscript states Corollary 1 for $\psi(\xi_1, \xi_2)$ continuous and bounded on the support of $(\xi_1, \xi_2)$ under $G_\xi$. Because weak convergence $\hat{G}_\xi \Rightarrow G_\xi$ allows $\hat{G}_\xi$ to place mass outside $\operatorname{supp}(G_\xi)$ (for instance, when $G_\xi = \delta_{(1,1)}$ and $\psi = \mathbf{1}_{\{(1,1)\}}$, $\psi$ is continuous and bounded on $\operatorname{supp}(G_\xi)$ yet $E_{\hat{G}_\xi}[\psi]$ need not converge to $1$), the formalization requires $\psi$ to be globally bounded on $\mathbb{R}_{\ge 0}^2$ and either globally continuous (`corollary_modelTwo_eta_consistency`) or continuous at $G_\xi$-almost every point of the ambient space $\mathbb{R}_{\ge 0}^2$ (`corollary_modelTwo_eta_consistency_ae_continuous`, via the Portmanteau theorem). This preserves all intended applications, including the approximating functions $\psi_\varepsilon$ used for mean-$p$ consistency (`theorem_modelTwo_mean_p_consistency`).

2. **Assumption A5 in Theorem 4 and Appendix Lemma 1 (`GMLE-EJS.july26.tex`, L732–735, L1373–1374) — outer log-truncation**:
   In Assumption A5 (and the finite-cover step in the proof of Appendix Lemma 1), the manuscript defines $f_G^{(M)}(Y) = [f_G(Y)]_M$ (truncating the density itself) and considers the sup-norm neighborhood $\| \log(f_G^{(M)}) - \log(f_{G_0}^{(M)}) \|_\infty < \varepsilon$. Because $f_G(y) > 0$ can approach $0$, inner truncation $[f_G(y)]_M = \max(-M, \min(f_G(y), M))$ does not bound $\log(f_G^{(M)}(y))$ from below, so the sup-norm difference can diverge even for standard compactly supported families such as a compact Poisson mixture. The formalization replaces inner truncation with outer log-truncation $[\log f_G(y)]_M$ (`logTrunc M (mixingDensity f G y)`), which aligns with the proof's truncation of $|\log f_G(y)| \ge M$ and is verified to hold on a compact Poisson family (`assumptionsA1toA5_compactPoisson`).

3. **Manuscript version and equation numbering (`arXiv:2107.09296v2`)**:
   This formalization corresponds to the arXiv v2 source `GMLE-EJS.july26.tex` (updated 2022-07-28). A few Lean declaration names retain earlier v1 numbering (for example, `eq_three_sum_expectation` formalizes v2 Eq. (6), and the Appendix uniform-SLLN steps correspond to v2 Eqs. (13) and (17)). As noted above, v2 also adds an informal bounded-$\kappa$ non-identifiability discussion in Section 3.1.2 (Eqs. (3)–(4), L473–486).

4. **Explicit standing hypotheses**:
   - In Theorem 2 (`theorem_agreement`, `theorem_agreement_of_integrable`), the positive-density denominator condition $0 < f_{\hat{G}}(Y_i)$ is stated explicitly, and boundedness of $\eta$ is generalized to $\hat{G}$-integrability.
   - In the Section 3.3 compound-decision Remark (`remark_compound_decision_posterior_convergence`, `remark_compound_decision_posterior_convergence_fixed`), the paper's "under suitable conditions ... $\liminf f_{G^n}(Y_i^n) > 0$" is formalized as continuity of $\eta$ together with uniform convergence of the likelihood profiles $f(y_n, \cdot)$ on compact $\Omega$.
   - In Section 5 (`gammaAlpha`), the positivity condition $p_G^j > 0$ for all cells $j$ is included explicitly so that $\log(p_G^j)$ is well-defined without relying on Lean's `Real.log 0 = 0` convention.

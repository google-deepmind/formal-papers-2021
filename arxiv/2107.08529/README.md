# Regression Model Selection via Log-Likelihood Ratio and Constrained Minimum Criterion (`arXiv:2107.08529v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Regression model selection via log-likelihood ratio and constrained minimum criterion*
- **Author(s)**: Min Tsao
- **Copyright**: Copyright © 2021 Min Tsao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08529 (`arXiv:2107.08529v2`); arXiv stat.ME (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization proves the theoretical results of Min Tsao (`arXiv:2107.08529v2`, `main.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Model selection criteria and accuracy metrics (Sections 1–3)**: active/inactive predictor predicates, zero-padded submodel embeddings, AIC, BIC, the maximum log-likelihood ratio $\lambda(\beta) = -2\{l(\beta) - l(\hat{\beta})\}$, the level-$\alpha$ chi-squared confidence region $\mathcal{C}_\alpha$, the Constrained Minimum Criterion (CMC) selections minimizing parameter $L_0$ norm or predictor count, $\alpha$-monotonicity of selected model size, and the false active rate (FAR), false inactive rate (FIR), and overall error rate ($\mathrm{FIR} + \mathrm{FAR}$).
- **Asymptotic properties of the CMC (Section 2)**: formalization of the three standing asymptotic assumptions (full-model MLE consistency, asymptotic $\chi^2_{p+1}$ null distribution of $\lambda(\beta^t)$, and shrinkage of $\mathcal{C}_\alpha$), the active-support preservation event $A$, CMC solution consistency ($\hat{\beta}_\alpha \xrightarrow{p} \beta^t$), the asymptotic true-model selection probability lower bound ($\liminf_{n \to \infty} P(\hat{M}_\alpha = M^t) \ge 1 - \alpha$), and a joint non-vacuity witness on a two-predictor Gaussian model.
- **Regression model families (Section 3)**: exact log-likelihoods, log-likelihood ratio identities, link-function inverses and strict monotonicity, Bregman-divergence cumulant convexity inequalities, score-equation optimality equivalences, full-rank MLE uniqueness, and three-observation non-vacuity witnesses for Gaussian linear regression, Binomial logistic regression, and Poisson log-linear regression.

Empirical Monte Carlo simulation studies (Section 3, Tables 1–3) and the empirical logistic regression analysis of the South African heart disease dataset (Section 4, Tables 4–5) are outside the scope of this formalization.

## Module Structure

| Module | Source correspondence | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2107_08529/Criteria.lean` | Sections 1–3 (Eqs. (1)–(4), (7), (9)) | Active/inactive variables, submodel embeddings, AIC/BIC/LLR, $\mathcal{C}_\alpha$, CMC selections, FAR/FIR/overall error, and three-predictor benchmark witness. |
| `Papers/arxiv_2107_08529/Asymptotics.lean` | Section 2 (Eqs. (5)–(6), (8), (10)–(11); Theorem 2.1) | Standing asymptotic assumptions, active-support preservation event, CMC consistency and asymptotic true-model lower bound, and two-predictor Gaussian witness. |
| `Papers/arxiv_2107_08529/RegressionFamilies.lean` | Section 3 (Eqs. (16)–(18)) | Log-likelihoods, score-equation optimality, and full-rank MLE uniqueness for Gaussian linear, Binomial logistic, and Poisson log-linear regression. |

## Formalization Notes

- **Limit inferior in Theorem 2.1(ii) (Eq. (11))**: Eq. (11) of the paper states $\lim_{n \to +\infty} P(\hat{M}_\alpha = M_j^t) \ge 1 - \alpha$, implicitly assuming that the limit exists. Under the three standing assumptions (Eqs. (5), (6), and (8)) alone, the sequence $P(\hat{M}_\alpha = M_j^t)$ need not converge (it may oscillate while remaining asymptotically bounded below by $1 - \alpha$). In `Papers.arxiv_2107_08529.cmc_consistency_and_asymptotic_trueModel_prob_bySize` and `Papers.arxiv_2107_08529.cmc_consistency_and_asymptotic_trueModel_prob_byL0`, we formalize the conclusion in both $\varepsilon$-asymptotic form ($\forall \varepsilon > 0, \forall^\infty i,\; 1 - \alpha - \varepsilon \le P(\hat{M}_\alpha = M^t)$) and limit-inferior form ($1 - \alpha \le \liminf P(\hat{M}_\alpha = M^t)$), which captures the full strength of the proof without requiring existence of the limit.
- **CMC formulations (`cmcSelectBySize` vs. `cmcSelectByL0`), non-zero coordinate hypothesis, MLE optimality, and tie-breaking**:
  - We formalize both the predictor-count minimization (`cmcSelectBySize`, minimizing $|M|$ over plausible models) and the literal $L_0$-norm minimization (`cmcSelectByL0`, minimizing $\|\hat{\beta}_M\|_0$ as written in Eq. (9)).
  - The size-minimizing theorem (`cmc_consistency_and_asymptotic_trueModel_prob_bySize`) requires no non-zero coordinate condition on submodel MLEs. For the literal $L_0$-norm variant (`cmc_consistency_and_asymptotic_trueModel_prob_byL0`), an almost-sure non-zero coordinate assumption on plausible submodel MLEs (`hnz : ∀ i, ∀ᵐ ω ∂(P i), ...`) is included, matching the paper's Section 2 remark that continuous submodel MLEs have non-zero coordinates with probability one; both variants are jointly instantiated on the two-predictor Gaussian witness (`asymptotics_gaussian_two_predictor_witness` and `asymptotics_gaussian_two_predictor_byL0_witness`).
  - Both Theorem 2.1 variants take explicit MLE-optimality inequalities for the full model (`hfull`) and the true submodel (`hTrueSubMLE`), using non-strict `≤` (`logLik i ω βTrue ≤ logLik i ω (augmentSubmodelVec (trueModel βTrue) (subMLE i ω (trueModel βTrue)))`) in place of the strict `<` written in the informal proof of Eq. (15) (allowing equality when $\hat{\beta}_{M^t} = \beta^t$).
  - When multiple plausible models achieve the minimum size or $L_0$ norm and also tie in maximum log-likelihood (the paper specifies choosing the model with the highest likelihood), any remaining exact ties are broken deterministically via the injective binary encoding `finsetCode` on `Finset (Fin p)`.

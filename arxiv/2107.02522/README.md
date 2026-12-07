# A Non-Bayesian View of Hempel's Paradox of the Ravens

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yudi Pawitan's paper *"A nonBayesian view of Hempel's paradox of the ravens"* (`arXiv:2107.02522v3`).

## Formalization Notes

The notes below record two prose statements in Yudi Pawitan, *"A nonBayesian view of Hempel's paradox of the ravens"* (`arXiv:2107.02522v3`, `main.tex`) that require qualification, together with the formalized counterexamples and sharp statements included in the Lean 4 development.

### 1. Non-Uniqueness and Positivity of the Hypergeometric Likelihood (`main.tex`, Section 2, line 105)

- **Source statement**: In Section 2 ("Hypergeometric model", following Equation `eq:N4`), after deriving $L(N_1,\ldots,N_4) = N_4 / N$ for the single observation $(n_1 = n_2 = n_3 = 0, n_4 = 1)$, the text states:
  > *"The MLE is $(\widehat{N}_1=\widehat{N}_2=\widehat{N}_3=0, \widehat{N}_4=1$), at which point the likelihood is equal 1 and zero everywhere else."*
- **Mathematical analysis**: On the feasible parameter domain $N_4 \ge 1$, the likelihood $L(N_1, N_2, N_3, N_4) = N_4 / (N_1 + N_2 + N_3 + N_4)$ satisfies $L \le 1$ everywhere and attains $L(0, 0, 0, 1) = 1$, so $(0, 0, 0, 1)$ is indeed a maximum likelihood estimator (specifically, the minimal-$N$ maximizer). However:
  1. $(0, 0, 0, 1)$ is not the unique maximizer: for every $N_4 \ge 2$ (for example $(0, 0, 0, 2)$), $L(0, 0, 0, N_4) = N_4 / N_4 = 1$.
  2. $L(N_1, N_2, N_3, N_4)$ is strictly positive—rather than zero—whenever $N_4 \ge 1$ (for example, $L(1, 0, 0, 1) = 1/2$), and vanishes if and only if $N_4 = 0$.
  The author's substantive conclusion remains unaffected: $(0, 0, 0, 1)$ fails $S_1$ ($N_1 > N_3 = 0$), and $L$ is invariant under any redistribution of $N_1 + N_3$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2107_02522.hypergeomLikelihood_nonunique_mle_counterexample` in [`HypergeomPoisson.lean`](Papers/arxiv_2107_02522/HypergeomPoisson.lean).
  - Sharp characterizations: `Papers.arxiv_2107_02522.hypergeomLikelihood_unvaxYoung_eq_one_iff`, `Papers.arxiv_2107_02522.hypergeomLikelihood_unvaxYoung_pos_iff`, and `Papers.arxiv_2107_02522.hypergeomLikelihood_minimal_mle` in [`HypergeomPoisson.lean`](Papers/arxiv_2107_02522/HypergeomPoisson.lean).

### 2. Effect of Known Marginal Proportions under Sampling Plan B (`main.tex`, Section 2, line 250)

- **Source statement**: In Section 2 ("Sampling plan B"), after noting that sampling young individuals yields conditional probability $p = \theta_4 / (\theta_2 + \theta_4)$ and likelihood $L(p) = p$ with unconstrained MLE $\widehat{p} = 1$, the text states:
  > *"However, unlike plan A, the conclusion is not affected by the extra information on the proportions of old peopple or vaccinated people, as given in Table~\ref{tab:prop2}."*
- **Mathematical analysis**: When margins are unknown, or when only the age marginal $\theta_1 + \theta_3 = \alpha$ is known, $p_B = \theta_4 / (\theta_2 + \theta_4)$ carries no information about $(\theta_1, \theta_3)$. However, when both marginals are fixed as in Table `tab:prop2`(T2) ($\theta_1 + \theta_3 = 0.5$ and $\theta_1 + \theta_2 = 0.6$), the simplex has only one free parameter $\theta_4 \in [0, 0.4]$, with $\theta_2 = 0.5 - \theta_4$ and $\theta_3 = 0.4 - \theta_4$. Consequently,
  $$p_B(\theta) = \frac{\theta_4}{\theta_2 + \theta_4} = \frac{\theta_4}{0.5} = 2\theta_4 \in [0, 0.8]$$
  is strictly increasing in $\theta_4$, so for any sample size $n \ge 1$ the Plan B likelihood $L_B(\theta; n, n) = p_B(\theta)^n = (2\theta_4)^n$ is uniquely maximized at $\widehat{\theta}_4 = 0.4$, forcing $\widehat{\theta}_3 = 0$ and $\widehat{\theta}_1 = 0.5$ ($S_1$), just as under Plan A. (By contrast, under Table `tab:prop2`(T1) where $\theta_1 + \theta_2 = 0.2$, $\widehat{p}_B = 1$ forces $\widehat{\theta}_3 = 0.3 > 0$.)
- **Formalization**:
  - Unconstrained non-identifiability: `Papers.arxiv_2107_02522.planB_mle_iff` and `Papers.arxiv_2107_02522.planB_unidentifiable_old` in [`MultinomialPlans.lean`](Papers/arxiv_2107_02522/MultinomialPlans.lean).
  - Counterexample and sharp behavior under Table `tab:prop2`(T2): `Papers.arxiv_2107_02522.planB_known_both_T2_supports_S1` in [`MultinomialPlans.lean`](Papers/arxiv_2107_02522/MultinomialPlans.lean).

## Source & Attribution

- **Title**: *A nonBayesian view of Hempel's paradox of the ravens*
- **Author(s)**: Yudi Pawitan
- **Copyright**: Copyright © 2021 Yudi Pawitan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.02522 (`arXiv:2107.02522v3`); arXiv stat.OT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, likelihood models, constrained maximum-likelihood theorems, large-sample comparisons, and plausible-reasoning results in `main.tex` (`arXiv:2107.02522v3`) are formalized inside `namespace Papers.arxiv_2107_02522` using canonical `Mathlib` and `TauCeti` probability measures (`TauCeti.Probability.multivariateHypergeometricMeasure`, `ProbabilityTheory.poissonMeasure`, `TauCeti.Probability.multinomialMeasure`, `Convexity.StdSimplex`, and `ProbabilityTheory.binomial`) and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two prose remarks in `arXiv:2107.02522v3` that require qualification are documented with formalized counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2107_02522.lean`](Papers/arxiv_2107_02522/): root export module importing all submodules below.
- [`Papers/arxiv_2107_02522/Defs.lean`](Papers/arxiv_2107_02522/Defs.lean): $2 \times 2$ contingency-table indexing (`cellVec`, `unvaxYoungSample`), logical contraposition (`contraposition_equiv`), parametric hypotheses $S_1$ and $S_2$ across count, Poisson-rate, and simplex models (`HasAllOldVaxCounts`, `HasAllOldVaxRates`, `HasAllOldVaxProb`, and `HasAllUnvaxYoung*`), likelihood functions (`hypergeomLikelihood`, `poissonLikelihood`, `multinomLikelihood`, `planBLikelihood`, `planCLikelihood`), and constrained maximum-likelihood predicates (`IsMLEOn`, `IsUniqueMLEOn`).
- [`Papers/arxiv_2107_02522/HypergeomPoisson.lean`](Papers/arxiv_2107_02522/HypergeomPoisson.lean): Section 2 likelihood, MLE, non-identifiability, and factorization theorems for the hypergeometric model (`hypergeomLikelihood_unvaxYoung`, `hypergeomLikelihood_minimal_mle`, `hypergeomLikelihood_invariant_old_split`, `hypergeomLikelihood_nonunique_mle_counterexample`) and the independent Poisson model (`poissonLikelihood_unvaxYoung`, `poissonLikelihood_mle`, `poissonLikelihood_factorization`, `poissonLikelihood_ratio_identifiability`).
- [`Papers/arxiv_2107_02522/MultinomialPlans.lean`](Papers/arxiv_2107_02522/MultinomialPlans.lean): Section 2 multinomial analyses across sampling plans A, B, and C under unknown margins (`planA_unknown_margins_mle`, `planA_unknown_margins_unidentifiable`), known age marginal (`KnownAgeSimplex`, `planA_known_age_mle_iff`, `planA_known_age_half_family`), and known age and vaccination marginals (`KnownBothMarginsSimplex`, `planA_known_both_T1_falsifies_S1`, `planA_known_both_mle`, `planB_mle_iff`, `planB_known_both_T2_supports_S1`, `planC_eq_one_iff_S2`, `planC_mle_iff`), together with Section 3 $n = 10{,}000$ comparisons (`sample_10000_summary`, `finite_sample_known_margins_10000`) and Section 4 plausible-reasoning asymmetry (`plausible_reasoning_asymmetry`).
- `## Formalization Notes`: statement discrepancies and formalized repairs for `arXiv:2107.02522v3`.

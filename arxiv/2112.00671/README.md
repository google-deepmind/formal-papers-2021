# Lean 4 Formalization of `arXiv:2112.00671v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes Damián G. Hernández and Inés Samengo, *"Inferring a property of a large system from a small number of samples"* (`arXiv:2112.00671v1`, DOI: `10.3390/e24010125`, `template.tex`).

## Scope & Summary

All compiled mathematical definitions, derivations, and analytical claims in Sections 2 and 3 (Equations (1)–(30), covering all 29 labeled equations; `template.tex:229` omits `\nonumber` on the first line of its `eqnarray` environment, shifting compiled equation numbers by `+1` from Eq. (3) onward) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), together with a reusable `PaperLib` library module establishing Kummer's Euler integral representation for confluent hypergeometric functions.

- **General Bayesian & MaxEnt Framework (Section 2, Eqs. (1)–(18))**: Posterior mean MSE optimality, level-surface / fiber sufficiency and existence of fiber-constant equivalent priors, exact multinomial Kullback–Leibler representation and empirical frequency optimality, hierarchical prior decomposition, maximum-entropy exponential base priors via relative differential entropy minimization, cumulant derivatives, strict monotonicity of the exponential-to-mixed coordinate map, and the marginal-likelihood peak equilibrium $\langle F \mid \mathbf{n}, \beta_0 \rangle = \langle F \mid \beta_0 \rangle$.
- **Marginal Probability Estimation (Section 3.1, Eqs. (19)–(22))**: Exact closed-form evaluation in terms of Kummer's confluent hypergeometric function ${}_1\mathrm{F}_1$, formal counterexample and sharp Beta-prefactor repair for the missing normalization factor in compiled Eq. (20) (`eq13:posteriorq1x`, `template.tex:414`) and `template.tex:418` (see `## Formalization Notes` below), exact member posterior mean (Eq. (21)), and unique global maximization with exact plug-in recovery $\langle q_1 \mid \mathbf{n}, \beta_0 \rangle = f_1 = n_1 / n$ in the no-coincidence regime (Eq. (22)).
- **Mutual Information Estimation (Section 3.2, Eqs. (23)–(27))**: Factorized exponential prior and posterior distributions on $[0, 1]^{k_x}$, additive log marginal likelihood decomposition, invariance of the marginal likelihood when no state has coincidences ($n_x \le 1$), and full Laplace-asymptotic sharpness proving non-constancy if and only if at least one state has $n_x \ge 2$.
- **Entropy Estimation on the Probability Simplex (Section 3.3, Eqs. (28)–(30))**: Canonical `Dirichlet(1, ..., 1)` uniform simplex measure, Shannon entropy bounds, maximum-entropy optimality and cumulant equilibrium on the simplex, and an unconditional joint non-vacuity witness theorem (`exists_nondegenerate_inference_system`).
- **Figures**: Figures 1–3 (`figs/figure1.pdf`, `figs/figure2.pdf`, `figs/figure3.pdf`) illustrate the level-surface foliation, hyperparameter intersection, and numerical toy simulations; all mathematical formulas referenced in their captions are covered by the corresponding equations above.

## Source & Attribution

- **Title**: *Inferring a property of a large system from a small number of samples*
- **Author(s)**: Damián G. Hernández, Inés Samengo
- **Copyright**: © 2021
- **Source**: https://arxiv.org/abs/2112.00671 (`arXiv:2112.00671v1`); DOI: https://doi.org/10.3390/e24010125; arXiv physics.data-an (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Missing Beta Normalizing Factor in Eq. (20) and Posterior Partition Function (Section 3.1)

- **Source location**: Section 3.1 (`sect:marginal`), compiled Eq. (20) (`eq13:posteriorq1x`, `template.tex:414`) and `template.tex:418` (`arXiv:2112.00671v1`). Note that `template.tex:229` omits `\nonumber` on the first line of its `eqnarray` environment, shifting compiled equation numbers by `+1` from Eq. (3) onward so that `eq13:posteriorq1x` compiles as Eq. (20) (and Equations (1)–(30) cover all 29 labeled equations).
- **Compiled source statement**:
  - Compiled Eq. (20) writes the conditional posterior density for $q_{1|x} \in [0, 1]$ given sample counts $(n_{1x}, n_{0x})$ with $n_x = n_{1x} + n_{0x}$ and hyperparameter $\beta$ as
    $$p(q_{1|x} \mid n_{1x}, n_{0x}, \beta) = \frac{q_{1|x}^{n_{1x}} (1 - q_{1|x})^{n_{0x}} \, \mathrm{e}^{\beta q_{1|x} / k_x}}{M(n_{1x} + 1, n_x + 2, \beta / k_x)},$$
    where $M(a, b, z) = {}_1\mathrm{F}_1(a; b; z)$ is Kummer's confluent hypergeometric function.
  - Line 418 states that the corresponding posterior partition function is
    $$\mathcal{Z}(\mathbf{n}, \beta) = \prod_x M(n_{1x} + 1, n_x + 2, \beta / k_x).$$
- **Mathematical discrepancy**: By Kummer's Euler integral representation (`SpecialFunctions.integral_Icc_pow_mul_one_sub_pow_mul_exp` in `PaperLib/Analysis/SpecialFunctions/Hypergeometric/KummerIntegral.lean`),
  $$\int_0^1 t^{n_{1x}} (1 - t)^{n_{0x}} \mathrm{e}^{\gamma t} \, dt = \frac{n_{1x}!\, n_{0x}!}{(n_x + 1)!} \, {}_1\mathrm{F}_1(n_{1x} + 1; n_x + 2; \gamma).$$
  Both Eq. (20) and the partition function formula at `template.tex:418` omit the Beta normalizing constant $B(n_{1x} + 1, n_{0x} + 1) = \frac{n_{1x}!\, n_{0x}!}{(n_x + 1)!}$. Consequently:
  1. For every sample count pair with $n_x = n_{1x} + n_{0x} \ge 1$, the density written in Eq. (20) integrates over $[0, 1]$ to $\frac{n_{1x}!\, n_{0x}!}{(n_x + 1)!} < 1$ rather than $1$ (for example, when $n_{1x} = 1, n_{0x} = 0$, the integral is $1/2 \neq 1$).
  2. Whenever $\sum_x n_x \ge 1$, the written expression $\prod_x {}_1\mathrm{F}_1(n_{1x} + 1; n_x + 2; \beta / k_x)$ differs from the true posterior partition function $\mathcal{Z}(\mathbf{n}, \beta) = \int d\bm{q}'\, e^{\beta q_1(\bm{q}')} \prod_x {q'_{1|x}}^{n_{1x}} (1 - q'_{1|x})^{n_{0x}}$ defined in Eq. (15) (`eq08:posterior`, `template.tex:334`).
- **Formal counterexample in Lean 4**:
  - `Papers.arxiv_2112_00671.paperMarginalPosteriorDensity` and `Papers.arxiv_2112_00671.integral_paperMarginalPosteriorDensity`: proves that the integral over $[0, 1]$ equals $\frac{a!\,b!}{(a + b + 1)!}$.
  - `Papers.arxiv_2112_00671.integral_paperMarginalPosteriorDensity_ne_one`: proves the integral is strictly less than $1$ (hence $\neq 1$) for all $a + b \ge 1$ and $\gamma \in \mathbb{R}$.
  - `Papers.arxiv_2112_00671.exists_not_normalized_paperMarginalPosteriorDensity`: explicit single-sample witness $(a, b, \gamma) = (1, 0, 0)$.
  - `Papers.arxiv_2112_00671.exists_paperMarginalPartition_ne_posteriorPartition`: explicit witness $(k_x = 1, n_{1,0} = 1, n_{0,0} = 0, \beta = 0)$ where the written partition function evaluates to $1$ while the true partition function evaluates to $1/2$.
- **Sharp repair and downstream preservation**:
  - Restoring the missing Beta prefactor yields `Papers.arxiv_2112_00671.repairedMarginalPosteriorDensity`:
    $$p_{\mathrm{repaired}}(q_{1|x} \mid n_{1x}, n_{0x}, \beta) = \frac{(n_x + 1)!}{n_{1x}!\, n_{0x}!} \cdot \frac{q_{1|x}^{n_{1x}} (1 - q_{1|x})^{n_{0x}} \, \mathrm{e}^{\beta q_{1|x} / k_x}}{{}_1\mathrm{F}_1(n_{1x} + 1; n_x + 2; \beta / k_x)},$$
    which integrates to $1$ over $[0, 1]$ for all $n_{1x}, n_{0x} \in \mathbb{N}$ and $\beta \in \mathbb{R}$ (`Papers.arxiv_2112_00671.integral_repairedMarginalPosteriorDensity`) and gives the exact product Radon–Nikodym density of the posterior distribution (`Papers.arxiv_2112_00671.maxEntPosterior_marginalProb_eq_withDensity`), with exact partition function `Papers.arxiv_2112_00671.posteriorPartition_marginalProb_eq`.
  - Because the Beta prefactor $\frac{n_{1x}!\, n_{0x}!}{(n_x + 1)!}$ does not depend on $\beta$, it cancels identically in the posterior expectation ratio Eq. (21) (`eq14:guessq1`, `template.tex:425`) and in the logarithmic $\beta$-derivative $\partial_\beta \log(\mathcal{Z}(\mathbf{n}, \beta) / \mathcal{Z}_0(\beta))$ for Eq. (22) (`eq15:solq1peak`, `template.tex:433`). All downstream results in Section 3.1 (`Papers.arxiv_2112_00671.memberPosteriorMean_marginalProb_eq`, `Papers.arxiv_2112_00671.memberPosteriorMean_eq_priorMean_marginalProb_iff`, `Papers.arxiv_2112_00671.memberPosteriorMean_marginalProb_eq_empirical_of_eq_priorMean`, and `Papers.arxiv_2112_00671.existsUnique_peak_marginalLikelihood_marginalProb_of_no_coincidences`) hold without modification.

## Module Architecture & Equation Mapping

- `Papers/arxiv_2112_00671.lean`: Top-level re-export umbrella for `Papers.arxiv_2112_00671`.
- `Papers/arxiv_2112_00671/BayesianFramework.lean`: Sections 2.1–2.3 (Eqs. (1)–(12): `posteriorMean_minimizes_mse`, `posteriorMean_eq_of_map_prod_eq`, `exists_fiberConstant_prior_eq_posteriorMean`, `multinomialLikelihood_eq_exp_neg_klDiv`, `multinomialLikelihood_eq_empirical_iff`, `posteriorMean_of_comp_prior_multinomial`, `posteriorMean_comp_eq_integral`).
- `Papers/arxiv_2112_00671/MaxEntPrior.lean`: Sections 2.4–2.6 (Eqs. (13)–(18): `relDiffEntropy_le_maxEntPrior`, `relDiffEntropy_eq_maxEntPrior_iff`, `strictMonoOn_priorMean`, `existsUnique_beta_of_priorMean_mem_Ioo`, `maxEntPosterior_eq_posteriorMeasure`, `hasDerivAt_log_posteriorPartition`, `variance_maxEntPosterior_eq_iteratedDeriv_two`, `hasDerivAt_log_marginalLikelihood`, `memberPosteriorMean_eq_priorMean_of_isLocalMax`).
- `Papers/arxiv_2112_00671/FactorizedBivariate.lean`: Shared factorization framework on `[0, 1]^k` (`unitCubeMeasure`, `bivariateLikelihood`, `additiveProperty`, `priorPartition_additiveProperty_eq_prod`, `posteriorPartition_additiveProperty_eq_prod`, `marginalLikelihood_additiveProperty_eq_prod`, `memberPosteriorMean_additiveProperty_eq_avg`, `priorMean_additiveProperty_eq_oneDim`).
- `Papers/arxiv_2112_00671/MarginalProbability.lean`: Section 3.1 (Eqs. (19)–(22): `marginalProb`, `maxEntPrior_marginalProb_eq_withDensity`, `integral_paperMarginalPosteriorDensity_ne_one`, `repairedMarginalPosteriorDensity`, `integral_repairedMarginalPosteriorDensity`, `maxEntPosterior_marginalProb_eq_withDensity`, `memberPosteriorMean_marginalProb_eq`, `memberPosteriorMean_eq_priorMean_marginalProb_iff`, `memberPosteriorMean_marginalProb_eq_empirical_of_eq_priorMean`, `existsUnique_peak_marginalLikelihood_marginalProb_of_no_coincidences`).
- `Papers/arxiv_2112_00671/MutualInformation.lean`: Section 3.2 (Eqs. (23)–(27): `binarySymmetricMI`, `bivariateMutualInfo_eq_double_sum`, `exp_mul_binarySymmetricMI_eq_rpow`, `maxEntPrior_bivariateMutualInfo_eq_withDensity`, `maxEntPosterior_bivariateMutualInfo_eq_withDensity`, `log_marginalLikelihood_bivariateMutualInfo_eq_sum_coincidences`, `marginalLikelihood_bivariateMutualInfo_const_of_no_coincidences`, `deriv_log_marginalLikelihood_bivariateMutualInfo_eq_zero_of_no_coincidences`).
- `Papers/arxiv_2112_00671/MutualInformationSharpness.lean`: Section 3.2 coincidence sharpness (`oneDimFactorPartition_binarySymmetricMI_ratio_ne_const_of_two_le_sum`, `not_const_marginalLikelihood_bivariateMutualInfo_iff_exists_coincidence`).
- `Papers/arxiv_2112_00671/SimplexEntropy.lean`: Section 3.3 (Eqs. (28)–(30): `simplexMeasure`, `simplexEntropy_eq_neg_sum_mul_log`, `simplexEntropy_le_log_of_mem_simplex`, `exp_mul_simplexEntropy_eq_prod`, `maxEntPrior_simplexEntropy_eq_withDensity`, `posteriorPartition_simplexEntropy_eq_integral`, `maxEntPosterior_simplexEntropy_eq_withDensity`, `relDiffEntropy_le_maxEntPrior_simplexEntropy`, `hasDerivAt_log_posteriorPartition_simplexEntropy`, `memberPosteriorMean_eq_priorMean_of_isLocalMax_simplexEntropy`, and joint non-vacuity witness `exists_nondegenerate_inference_system`).
- `PaperLib/Analysis/SpecialFunctions/Hypergeometric/KummerIntegral.lean`: Paper-independent Beta and Kummer integral representations, positivity, moment-ratio fixed-point and sign equivalences, and strict monotonicity for ${}_1\mathrm{F}_1$.

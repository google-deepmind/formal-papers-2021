# On Generalized Schürmann Entropy Estimators (`arXiv:2111.11175v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peter Grassberger, *"On Generalized Schürmann Entropy Estimators"* (`arXiv:2111.11175v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During the Lean 4 formalization of Peter Grassberger, *"On Generalized Schürmann Entropy Estimators"* (`arXiv:2111.11175v1`, `schuermann.tex`), four minor typographical discrepancies in intermediate formulas and a figure caption were identified and resolved:

1. **Second term $G_2$ of Grassberger's sequence (`schuermann.tex`, line 212)**:
   - **Preprint text**: Immediately after Eq. (17), $G_n = \psi(n) + (-1)^n \int_0^1 \frac{x^{n-1}}{x+1}\,dx$, line 212 writes $G_1 = G_2 = -\gamma - \ln 2$, $G_{2n+1} = G_{2n}$, and $G_{2n+2} = G_{2n} + \frac{2}{2n+1}$.
   - **Corrected identity**: Evaluating Eq. (17) at $n = 2$ gives
     $$G_2 = \psi(2) + \int_0^1 \frac{x}{x+1}\,dx = (-\gamma + 1) + (1 - \ln 2) = 2 - \gamma - \ln 2,$$
     whereas $G_1 = -\gamma - \ln 2$ and the recurrences $G_{2n+1} = G_{2n}$ and $G_{2n+2} = G_{2n} + \frac{2}{2n+1}$ hold for all $n \ge 1$.
   - **Formalization**: Proved in `grassbergerSeq_two` and disproved for the unshifted value in `not_grassbergerSeq_two_eq_neg_gamma_sub_log_two` (`DigammaAndPoisson.lean`).

2. **Exponential integral upper bound (`schuermann.tex`, line 251)**:
   - **Preprint text**: Line 251 states $0 < E_1(bz) < \exp(-bz)$ for any real $b > 0$ (and $z > 0$).
   - **Corrected identity**: Because $E_1(x) \sim -\gamma - \ln x \to +\infty$ as $x \to 0^+$, $E_1(bz) < \exp(-bz)$ fails for small $bz$ (for example at $b = 1, z = 1/100$, where $E_1(1/100) > 1 > e^{-1/100}$). From Eq. (13), $E_1(x) = \int_1^\infty \frac{e^{-xt}}{t}\,dt < \int_1^\infty e^{-xt}\,dt = \frac{e^{-x}}{x}$, the standard sharp inequality is
     $$0 < E_1(bz) < \frac{\exp(-bz)}{bz} \quad (b > 0,\; z > 0).$$
   - **Formalization**: Proved in `expIntegralE1_lt_exp_neg_div` and refuted at $b = 1, z = 1/100$ in `not_expIntegralE1_lt_exp_neg_at_small` (`DigammaAndPoisson.lean`).

3. **Sign in the recurrence for $g_{n+1}(a)$ (`schuermann.tex`, line 322)**:
   - **Preprint text**: For $g_n(a) = (-1)^n \int_0^a \frac{x^{n-1}}{x+1}\,dx$ (the integral residual in Eq. (19)), Eq. (30) (line 322) writes $g_1(a) = -\ln(1+a)$ and $g_{n+1}(a) = g_n(a) + (-a)^n / n$.
   - **Corrected identity**: Adding $g_{n+1}(a)$ and $-g_n(a)$ gives
     $$g_{n+1}(a) - g_n(a) = (-1)^{n+1} \int_0^a \frac{x^n + x^{n-1}}{x+1}\,dx = (-1)^{n+1} \frac{a^n}{n} = -\frac{(-a)^n}{n},$$
     so $g_{n+1}(a) = g_n(a) - (-a)^n / n$ for $a \ge 0$ and $n \ge 1$ (which combines with $\psi(n+1) = \psi(n) + 1/n$ to give $G_{n+1}(a) = G_n(a) + \frac{1 - (-a)^n}{n}$).
   - **Formalization**: Proved in `schuermannResidual_succ_eq` and refuted at $a = 1, n = 1$ in `not_schuermannResidual_succ_add_at_one` (`GeneralizedSchuermann.lean`).

4. **Bias-optimal parameter $a_1^*$ in Figure 2 caption (`schuermann.tex`, line 360)**:
   - **Preprint text**: For the ternary distribution $p_0 = 0.625$, $p_1 = 0.25$, $p_2 = 0.125$, the caption of Figure 2 states that the parameter line $a_2 = 1 + 4(a_1 - 1)$ ends at the bias-free values $a_1^* = 2.5$ and $a_2^* = 7.0$.
   - **Corrected identity**: By Eq. (28), $a_i^* = (1 - p_i)/p_i$, so for $p_1 = 0.25 = 1/4$ the bias-optimal parameter is $a_1^* = (1 - 1/4)/(1/4) = 3$ (whereas $a_1 = 2.5 = 5/2$ is the point on the plotted line $a_2 = 1 + 4(a_1 - 1)$ where $a_2 = 7.0 = a_2^*$).
   - **Formalization**: Proved in `optimalSchuermannParam_asymmetric_ternary` and `not_optimalSchuermannParam_asymmetric_ternary_one_eq_five_halves` (`AsymptoticsAndSpecializations.lean`).

## Source & Attribution

- **Title**: *On Generalized Sch\"urmann Entropy Estimators*
- **Author(s)**: Peter Grassberger
- **Copyright**: Copyright © 2021 Peter Grassberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.11175 (`arXiv:2111.11175v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, identities, asymptotic limits, and analytical benchmarks in `schuermann.tex` (`arXiv:2111.11175v1`), using canonical probability, special-function, and information-theoretic carriers (`TauCeti.Probability.multinomialMeasure`, `ProbabilityTheory.binomial`, `ProbabilityTheory.poissonMeasure`, `Real.digamma`, `Real.eulerMascheroniConstant`, `Real.expIntegralE1`, and `InformationTheory` entropy/mutual information):

- **Multinomial Marginals, Bias, Variance & Naive Estimator (`Eqs. (1)–(12)`)**: factorial multinomial probability mass, one-box binomial and two-box trinomial marginals, binomial-to-Poisson rare-event convergence, expected-count Shannon entropy identity, expectation and bias decompositions for box-additive estimators, $L^2$ integrability and variance decomposition into one-box binomial variances and two-box trinomial covariances, and nonpositive / strictly negative bias of the naive maximum-likelihood estimator $\hat{H}_{\mathrm{naive}}$.
- **Digamma Identities, Exponential Integral $E_1$ & Grassberger's Sequence (`Eqs. (13)–(18), (29)`)**: positive-integer digamma recurrences and bounds, integral representation and sharp upper bound $0 < E_1(bz) < e^{-bz}/(bz)$, Grassberger's exact binomial identity for $\mathbb{E}_{N,p}[n\psi(n)]$ and its Poisson limit $z\ln z + z E_1(z)$, and the recurrences and Poisson expectation of $G_n$.
- **Generalized Schürmann Estimators & Zero-Bias Theorem (`Eqs. (19)–(28), (30)`)**: base values and recurrences for $g_n(a)$ and $G_n(a)$, exact Poisson and binomial expectation identities for $n G_n(a)$, the generalized Schürmann estimator $\hat{H}_{\mathrm{opt}} = \psi(N) - \frac{1}{N} \sum_i n_i G_{n_i}(a_i)$, exact unbiasedness at $a_i^* = (1 - p_i)/p_i$, existence of nonnegative parameters achieving zero bias and finite variance for every discrete distribution on a finite alphabet, and the two-box uniform specialization $p_0 = p_1 = 1/2$, $a_0 = a_1 = 1$.
- **Asymptotic Variance Blow-Up, Benchmarks & Mutual Information**: sign alternation and exponential growth of $|g_n(a)|$ and $|G_n(a)|$ for $a > 1$, singleton lower bound and exponential divergence of $\mathrm{Var}_{N,p}[\hat{H}_{\mathrm{opt}}]$ when $p_i a_i^2 > 1$, exact analytical identities and rational bounds for the uniform binary ($N = 3$), asymmetric binary $(3/4, 1/4)$, and asymmetric ternary $(5/8, 1/4, 1/8)$ benchmarks, and the binary mutual information identity $I(X:Y) = H(Y) - H(Y \mid X)$. Empirical Monte Carlo simulation plots in Figures 1–3 are represented by their underlying exact distributions, bias-optimal parameters, entropy values, and variance blow-up conditions rather than pseudorandom sampling runs.

## Module Map

- [`Papers/arxiv_2111_11175.lean`](Papers/arxiv_2111_11175/): root module re-exporting all submodules below.
- [`Papers/arxiv_2111_11175/Defs.lean`](Papers/arxiv_2111_11175/Defs.lean): core definitions (`trinomialProb`, `shannonEntropyBoxes`, `boxExpectation`, `poissonExpectation`, `grassbergerEstimator`, `generalizedBoxEstimator`, `naiveEntropyEstimator`, `grassbergerSeq`, `schuermannResidual`, `schuermannSeq`, `grassbergerGEstimator`, `schuermannPoissonEstimator`, `generalizedSchuermannEstimator`, `optimalSchuermannParam`, `multinomialExpectation`, `multinomialBias`, `multinomialVariance`) and equational API.
- [`Papers/arxiv_2111_11175/MultinomialMarginals.lean`](Papers/arxiv_2111_11175/MultinomialMarginals.lean): multinomial, binomial, trinomial, and Poisson limit theorems, Shannon entropy bridges, expectation and variance decompositions, and negative bias of $\hat{H}_{\mathrm{naive}}$.
- [`Papers/arxiv_2111_11175/DigammaAndPoisson.lean`](Papers/arxiv_2111_11175/DigammaAndPoisson.lean): digamma recurrences, exponential integral $E_1$ representation and sharp bound, binomial and Poisson digamma identities, and Grassberger's sequence $G_n$.
- [`Papers/arxiv_2111_11175/GeneralizedSchuermann.lean`](Papers/arxiv_2111_11175/GeneralizedSchuermann.lean): Schürmann sequences $g_n(a)$ and $G_n(a)$, Poisson and binomial expectation identities, and the Zero-Bias and Finite-Variance Theorem.
- [`Papers/arxiv_2111_11175/AsymptoticsAndSpecializations.lean`](Papers/arxiv_2111_11175/AsymptoticsAndSpecializations.lean): sign alternation and exponential growth for $a > 1$, variance blow-up for $p_i a_i^2 > 1$, binary and ternary benchmark identities, and binary mutual information decompositions.
- `## Formalization Notes`: minor formula discrepancies identified in `arXiv:2111.11175v1` together with formal counterexamples and corrected theorems.

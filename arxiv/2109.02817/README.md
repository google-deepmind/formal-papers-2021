# Exact and Asymptotic Tests for Sufficient Followup in Censored Survival Data (`arXiv:2109.02817`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ross Maller, Sidney Resnick, and Soudabeh Shemehsavar, *Exact and Asymptotic Tests for Sufficient Followup in Censored Survival Data* (`arXiv:2109.02817`), built on `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

Formalization notes for Ross Maller, Sidney Resnick, and Soudabeh Shemehsavar, *Exact and Asymptotic Tests for Sufficient Followup in Censored Survival Data* (`arXiv:2109.02817`, `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`, June 2022 revision, lines 1–3089 up to `\end{document}`; initial submission date 2021-09-06). All counterexamples below compile in Lean 4 under standard Lean axioms.

### 1. Observed Right Endpoint $\tau_H = \tau_G \ne \tau_F$ When $0 \le p < 1$ (Theorem 5.1, Cases 2 and 3)

- **Source location**: Theorem 5.1, Cases 2 and 3, lines 1506 and 1525 of `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`.
- **Note**: Theorem 5.1 states $\tau_F < \tau_G < 2\tau_F \implies \tau_H = \tau_F$ (Case 2) and $2\tau_F < \tau_G < \infty \implies \tau_H = \tau_F$ (Case 3) under the standing assumption $0 < p \le 1$. However, as established in Subsection 2.1 (lines 557–561), when $p < 1$ we have $\tau_{F^*} = \infty$ and $\tau_H = \tau_{F^*} \wedge \tau_G = \tau_G$. Whenever $0 \le p < 1$ and $\tau_F < \tau_G$, immune individuals contribute positive survival probability $(1 - p)\overline{G}(t) > 0$ on $(\tau_F, \tau_G)$, so $\tau_H = \tau_G \ne \tau_F$.
- **Lean witness & formalization**: `erratum_rightEndpoint_obsMeasure_eq_tauG_ne_tauF` and `erratum_rightEndpoint_obsMeasure_uniform_example` in [`AsymptoticsErrata.lean`](Papers/arxiv_2109_02817/AsymptoticsErrata.lean) (using `rightEndpoint_obsMeasure_of_lt_one` from [`Setup.lean`](Papers/arxiv_2109_02817/Setup.lean)) prove $\tau_H = \tau_G \ne \tau_F$ in general and concretely for $F = \mathrm{Uniform}[0, 1]$, $G = \mathrm{Uniform}[0, 3]$, $p = 1/2$ ($\tau_F = 1 < 3 = \tau_G = \tau_H$).
- **Formalized statement**: In [`AsymptoticsAlt.lean`](Papers/arxiv_2109_02817/AsymptoticsAlt.lean), Cases 2 and 3 are stated directly in terms of $\tau_F$ and $\tau_G$ without identifying $\tau_H$ with $\tau_F$.

### 2. Boundary Degeneracy at $p = 1$ (Theorem 5.1, Cases 2 and 3)

- **Source location**: Theorem 5.1, lines 1488 and 1506–1534 of `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`.
- **Note**: Theorem 5.1 assumes $0 < p \le 1$ throughout. When $p = 1$ and $\tau_F < \tau_G$, the conditioning event $\{0 < M_u(n) < M(n)\}$ vanishes asymptotically (or identically):
  - If $G(\tau_F) = 0$ (no censoring before $\tau_F$), then $M_u(n) = M(n)$ almost surely and $D_n = P(0 < M_u(n) < M(n)) = 0$ for all $n \ge 1$.
  - Even when $G(\tau_F) > 0$ (e.g., $F = \mathrm{Uniform}[0, 1]$, $G = \mathrm{Uniform}[0, 3]$, $p = 1$), both endpoint tail conditions Eq. (5.1) ($a_G = 1/3 > 0$) and Eq. (5.3) ($a_F = 1 > 0$) hold and $\nu^A = 5/6 \in (0, 1)$, yet $D_n \to 0$, $P(Q_n = 0) \to 1$, and $P(\sqrt{n}(Q_n - \nu^A)/\sqrt{\nu^A(1-\nu^A)} \le 0) \to 1 \ne 1/2 = \Phi(0)$.
- **Lean witness & formalization**: `erratum_p_eq_one_denomFn_zero` and `erratum_p_eq_one_followupStat_degenerate` in [`AsymptoticsErrata.lean`](Papers/arxiv_2109_02817/AsymptoticsErrata.lean).
- **Formalized statement**: `tendsto_standardizedFollowupStat_case2`, `tendsto_standardizedFollowupStat_case3`, and their conditional/`TendstoInDistribution` counterparts in [`AsymptoticsAlt.lean`](Papers/arxiv_2109_02817/AsymptoticsAlt.lean) impose the sharp hypothesis $0 < p < 1$.

### 3. Spurious $1 - p\overline{G}(\tau_F)$ Denominator in $\nu^A$ and $\nu^B$ (Theorem 5.1 and Section 6)

- **Source location**: Theorem 5.1 (lines 1519–1534) and Section 6 (lines 2139–2162) of `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`.
- **Note**: The source writes
  $$\nu^B = \frac{p \int_{2\tau_F - \tau_G}^{\tau_F} \overline{G}(y)\,\mathrm{d}F(y)}{1 - p\overline{G}(\tau_F)}, \qquad \nu^A = \frac{p \int_0^{\tau_F} \overline{G}(y)\,\mathrm{d}F(y)}{1 - p\overline{G}(\tau_F)}$$
  (`nuBPaper`, `nuAPaper` in [`Power.lean`](Papers/arxiv_2109_02817/Power.lean)). However, in $\rho^{A/B}(t, x) = (1 - p_c^>(t, x)) \pi^{A/B}(t, x)$, the factor $H(t)$ cancels and the denominator $\int_{(t, x]} \overline{F}^*(y)\,\mathrm{d}G(y) + H(t)$ converges to $(1 - p)\overline{G}(\tau_F) + (1 - (1 - p)\overline{G}(\tau_F)) = 1$ as $(t, x) \to (\tau_F, \tau_G)$. Consequently, the true limiting binomial success parameters have denominator $1$:
  $$\nu_{\mathrm{true}}^B = p \int_{(2\tau_F - \tau_G, \tau_F]} \overline{G}(y)\,\mathrm{d}F(y), \qquad \nu_{\mathrm{true}}^A = p \int_{(0, \tau_F]} \overline{G}(y)\,\mathrm{d}F(y)$$
  (`nuBTrue`, `nuATrue` in [`Power.lean`](Papers/arxiv_2109_02817/Power.lean)). Whenever $0 < p < 1$, $\overline{G}(\tau_F) > 0$, and the integral is positive, `nuATrue < nuAPaper` and `nuBTrue < nuBPaper`. Moreover, `nuAPaper` can exceed $1$ (making $\sqrt{\nu^A(1 - \nu^A)}$ undefined over $\mathbb{R}$), and even when `nuAPaper ∈ (0, 1)`, centering $Q_n$ at `nuAPaper` drives $P(Z_n \le 0) \to 1 \ne \Phi(0)$.
- **Lean witness & formalization**:
  - `rhoA_at_endpoints_eq_nuATrue`, `rhoB_at_endpoints_eq_nuBTrue`, `nuATrue_lt_nuAPaper`, `nuATrue_ne_nuAPaper`, `nuBTrue_lt_nuBPaper`, `nuBTrue_ne_nuBPaper`, and `one_lt_nuAPaper_uniform_example` ($F = U[0, 1]$, $G = U[1, 3]$, $p = 4/5$, where `nuATrue = 4/5` and `nuAPaper = 4 > 1`) in [`Power.lean`](Papers/arxiv_2109_02817/Power.lean).
  - `erratum_nuAPaper_centering_diverges` in [`AsymptoticsErrata.lean`](Papers/arxiv_2109_02817/AsymptoticsErrata.lean) ($F = U[0, 1]$, $G = U[0, 3]$, $p = 1/2$, where `nuATrue = 5/12` and `nuAPaper = 5/8 ∈ (0, 1)` yet the centered statistic diverges at $0$ to $1 \ne 1/2$).
- **Formalized statement**: [`AsymptoticsAlt.lean`](Papers/arxiv_2109_02817/AsymptoticsAlt.lean) and [`Power.lean`](Papers/arxiv_2109_02817/Power.lean) use `nuATrue` and `nuBTrue` for all limiting distribution and asymptotic power statements.

### 4. Necessity of Local Regularity of $F$ at $2\tau_F - \tau_G$ in Case 2 (Theorem 5.1)

- **Source location**: Theorem 5.1 Case 2 (Eq. (5.4), lines 1506–1523) of `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`.
- **Note**: For $\tau_F < \tau_G < 2\tau_F$, the source assumes only the upper-endpoint tail behavior Eq. (5.3) ($\overline{F}(\tau_F - z) = a_F(1 + o(1))z$ at $\tau_F$) and Eq. (5.1) at $\tau_G$, without a local continuity modulus on $F$ at the lower integration threshold $y_0 = 2\tau_F - \tau_G$. Because $\tau_G - M(n)$ and $\tau_F - M_u(n)$ fluctuate at order $1/n$, the quantity $2M_u(n) - M(n) - y_0$ fluctuates at order $1/n$; a modulus $|F(y_0 + h) - F(y_0)| \asymp |h|^{1/2}$ shifts $\rho^B(M_u(n), M(n))$ by $\Omega(n^{-1/2})$ on an $\Omega(1)$-probability subset, altering the $\sqrt{n}$-scale Gaussian limit.
- **Lean witness & formalization**: `cuspSurvivalMeasure` and `erratum_case2_cusp_not_normal` in [`AsymptoticsCuspErratum.lean`](Papers/arxiv_2109_02817/AsymptoticsCuspErratum.lean) construct an atomless susceptible law on $[0, 1]$ ($\tau_F = 1$, uniform on $(0, 1/2) \cup (3/4, 1)$ so Eq. (5.3) holds with $a_F = 1$, and $F(y) = 1/2 + \frac{1}{2}\sqrt{y - 1/2}$ on $[1/2, 3/4]$), paired with $G = \mathrm{Uniform}[0, 3/2]$ ($\tau_G = 3/2$, $a_G = 2/3$) and $p = 1/2$, proving that $\nu^B \in (0, 1)$ yet $P(\sqrt{n}(Q_n - \nu^B)/\sqrt{\nu^B(1-\nu^B)} \le 0)$ fails to converge to $\Phi(0) = 1/2$.
- **Formalized statement**: `tendsto_standardizedFollowupStat_case2`, `tendsto_cond_standardizedFollowupStat_case2`, and `tendstoInDistribution_standardizedFollowupStat_case2` in [`AsymptoticsAlt.lean`](Papers/arxiv_2109_02817/AsymptoticsAlt.lean) include the local regularity hypothesis `(cdf μF (y₀ + h) - cdf μF y₀) / √|h| → 0` as $h \to 0$ at $y_0 = 2\tau_F - \tau_G$ (satisfied automatically whenever `cdf μF` is locally Lipschitz or differentiable at $y_0$; `tendsto_cdf_sub_div_sqrt_of_lipschitzOnWith`, `tendsto_cdf_sub_div_sqrt_of_hasDerivAt`).

### 5. Ali–Mikhail–Haq (AMH) Generator Boundary at $\theta = 1$ (Section 7)

- **Source location**: Section 7 (lines 2518–2526) of `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`.
- **Note**: The source states the AMH generator $\Phi(t) = \log((1 - \theta(1 - t))/t)$ for $\theta \in [-1, 1]$. At $\theta = 1$, $(1 - (1 - t))/t = 1$, so $\Phi(t) = 0$ identically on $(0, 1]$, which is constant rather than strictly decreasing (`IsStrictLaplaceGenerator` fails for the corresponding inverse generator $\psi_1(s) = 0$). Nonetheless, the closed-form copula $C_{\mathrm{AMH}}(w_1, w_2) = w_1 w_2 / (1 - \theta(1 - w_1)(1 - w_2))$ extends continuously to $\theta = 1$ as a genuine bivariate copula (`w₁ w₂ / (w₁ + w₂ - w₁ w₂)`).
- **Lean witness & formalization**: `amhGenerator_one_eq_zero`, `not_isStrictLaplaceGenerator_amhLaplaceGen_one`, and the continuous copula family `amhCopula` for all $\theta \in [-1, 1]$ in [`DependentCensoring.lean`](Papers/arxiv_2109_02817/DependentCensoring.lean).

### 6. Minor Display Typography and Rounded Constants

- **Frank copula subscript typo (Section 7, line 2515)**: In the displayed formula for $J_{\mathrm{Frank}}(w_1, w_2)$, the source prints `(e^{-\theta _2}-1)` for `(e^{-\theta w_2}-1)`; [`DependentCensoring.lean`](Papers/arxiv_2109_02817/DependentCensoring.lean) formalizes the intended symmetric Frank copula (`swap_frankCopula`).
- **Rounded numerical values (Sections 6 and 8, lines 2122, 2700, 2717)**: The source reports $K_{0.95} = 9.41$, $(3/4)^3 = 0.42$, and p-value $0.02$ at $nQ_n = 13$. [`Power.lean`](Papers/arxiv_2109_02817/Power.lean) establishes the exact exponential characterization `three_quarters_rpow_critQuantile95_add_one` and strict enclosing bounds $9.40 < K_{0.95} < 9.42$ (`critQuantile95_bounds`), $(3/4)^3 = 27/64 \in (0.42, 0.43)$ (`geomOneQuarterTail_three_eq`, `geomOneQuarterTail_three_bounds`), and $0.02 < (3/4)^{13} < 0.025$ (`geomOneQuarterTail_thirteen_bounds`).

## Source & Attribution

- **Title**: *Exact and Asymptotic Tests for Sufficient Followup in Censored Survival Data*
- **Author(s)**: Ross Maller, Sidney Resnick, Soudabeh Shemehsavar
- **Copyright**: Copyright © 2021 Ross Maller, Sidney Resnick, Soudabeh Shemehsavar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02817 (`arXiv:2109.02817v2`); arXiv math.ST (2021) (`Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex`, June 2022 revision; initial submission date 2021-09-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source scope**: Covers the compiled text of `Exact_and_Asymptotic_Tests_for_Sufficient_Followup.tex` up to `\end{document}` (lines 1–3089; post-`\end{document}` material and `%`-commented draft sections are excluded).
- **Theorem scope & amended statements**: All mathematical definitions, finite-sample distributions, asymptotic theorems, power monotonicity/limit properties, copula/Sklar constructions, SEER glioma numerical bounds, and benchmark parameter setups are formalized faithfully. Four amended hypotheses/formulas in Theorem 5.1 and one generator boundary condition in Section 7 are documented with compiling Lean counterexamples in `## Formalization Notes`.
- **Empirical plots & simulations**: Monte Carlo simulation runs, R generalized-gamma fits, and Kaplan–Meier figures (Figures 1–7) are not re-executed; instead, the exact probability laws, quantile simulation maps, benchmark examples, and SEER glioma statistic computations (`nQ_n = 3` and `13`) are formalized rigorously.

## Mathematical Summary & Module Map

Module namespace: `Papers.arxiv_2109_02817` (covering the 12 modules below).

| Module | Source Coverage | Key Formalized Results |
|:--- |:--- |:--- |
| [`Setup.lean`](Papers/arxiv_2109_02817/Setup.lean) | Sec. 2–3, Sec. 4 setup (Subsec. 2.1, Eqs. (4.1)–(4.4)) | `IsNonnegContinuousProb`, cure-model measures (`indivMeasure`, `sampleMeasure`, `obsMeasure`, `obsPairMeasure`), sample observables (`sampleMaxTime`, `sampleMaxUncensored`, `sampleDelta`, `followupCount`, `followupStat`), Cases (a)–(d), kernels (`piA`, `piB`, `pcGt`, `rhoA`, `rhoB`, `jFun`, `jointMaxLawMeasure`, `denomFn`) |
| [`KernelBounds.lean`](Papers/arxiv_2109_02817/KernelBounds.lean) | Sec. 4 kernels (Eqs. (4.1)–(4.4)) | `[0, 1]` bounds, `unitInterval` kernels (`pcGtUnit`, `rhoAUnit`, `rhoBUnit`, `rhoUnit`), measurability, a.s. positivity, pairwise distinctness, endpoint support bounds |
| [`SampleSplitting.lean`](Papers/arxiv_2109_02817/SampleSplitting.lean) | Sec. 4 (Eq. (4.7), Lemma 4.1) | Observable-space disintegration, chamber decomposition, `jointMaxLawMeasure_eq_map_restrict`, Lemma 4.1 Parts (i) & (ii) (`cond_numCensoredGt_eq_of_mem`, `cond_followupCount_eq_of_mem`) |
| [`FiniteSample.lean`](Papers/arxiv_2109_02817/FiniteSample.lean) | Sec. 4 Theorem 4.1 (Eqs. (4.7)–(4.10)) | Exact conditional PMF `cond_followupCount_eq`, `cond_followupStat_eq`, `denomFn_eq_measureReal_event`, and iterated-integral formulas `finiteSampleA_eq_iterated*`, `finiteSampleB_eq_iterated*` |
| [`Power.lean`](Papers/arxiv_2109_02817/Power.lean) | Sec. 6 & Sec. 8 | `critQuantile95` (`9.40 < K_{0.95} < 9.42`), `nuATrue`, `nuBTrue`, `nuAPaper`, `nuBPaper`, `rhoA_at_endpoints_eq_nuATrue`, `rhoB_at_endpoints_eq_nuBTrue`, `approxPower`, `truncExpMeasure`, SEER glioma calculations (`geomOneQuarterTail`) |
| [`DependentCensoring.lean`](Papers/arxiv_2109_02817/DependentCensoring.lean) | Sec. 7 | `frankCopula`, `amhCopula`, `amhGenerator_one_eq_zero`, `improperQuantile`, `simObsPair`, `depObsPairMeasure`, Sklar recovery `map_prod_uniformMeasure_simObsPair`, `Copula.measure` specializations (`sklar_obsTime_survival_frankCopula`, `sklar_obsTime_survival_amhCopula`), benchmark evaluations |
| [`AsymptoticBounds.lean`](Papers/arxiv_2109_02817/AsymptoticBounds.lean) | Sec. 5 shared lemmas | Finite-sample tail identities (`measureReal_sampleMaxTime_le`, `measureReal_sampleMaxUncensored_le`) and 1D Stieltjes pushforward integration (`integral_Ioc_censoredIncrement_pow_mul`, `integral_Ioc_jFun_comp`) |
| [`AsymptoticRates.lean`](Papers/arxiv_2109_02817/AsymptoticRates.lean) | Sec. 5 rate bounds (Theorem 5.1) | Uniform Binomial–Poisson bound `uniform_binomial_sub_poissProb_le`, gamma/exponential limit `tendsto_integral_poissProb_exp_top`, uniform Berry–Esseen bound `uniform_binomial_sub_cdf_gaussianReal` |
| [`AsymptoticsNull.lean`](Papers/arxiv_2109_02817/AsymptoticsNull.lean) | Sec. 5 Theorem 5.1 Case 1 (Eq. (5.2)), Remark (i) | `one_sub_jFun_asymptotic`, `tendsto_denomFn_one_case1`, `tendsto_cond_followupCount_case1`, `tendstoInDistribution_followupCount_case1`, `tendstoInMeasure_followupStat_zero_case1`, `case1_exp_uniform_witness` |
| [`AsymptoticsAlt.lean`](Papers/arxiv_2109_02817/AsymptoticsAlt.lean) | Sec. 5 Theorem 5.1 Cases 2 & 3 (Eqs. (5.4)–(5.5)) | `standardizedFollowupStat`, `tendsto_denomFn_one_alt`, Case 2 & Case 3 asymptotic normality (`tendstoInDistribution_standardizedFollowupStat_case2`, `*_case3`, conditional forms), witnesses `case2_truncExp_uniform_witness`, `case3_truncExp_uniform_witness` |
| [`AsymptoticsErrata.lean`](Papers/arxiv_2109_02817/AsymptoticsErrata.lean) | Sec. 5 Theorem 5.1 notes (1–3) | Compiling counterexamples for `τ_H = τ_G ≠ τ_F` (`erratum_rightEndpoint_obsMeasure_eq_tauG_ne_tauF`), `p = 1` degeneracy (`erratum_p_eq_one_denomFn_zero`, `erratum_p_eq_one_followupStat_degenerate`), and `nuAPaper ∈ (0, 1)` centering divergence (`erratum_nuAPaper_centering_diverges`) |
| [`AsymptoticsCuspErratum.lean`](Papers/arxiv_2109_02817/AsymptoticsCuspErratum.lean) | Sec. 5 Theorem 5.1 Case 2 note (4) | `cuspSurvivalMeasure` and `erratum_case2_cusp_not_normal` demonstrating the necessity of local $F$-regularity at $2\tau_F - \tau_G$ |

## Reused Upstream Libraries

This formalization imports canonical survival, extreme-value, copula, probability-metric, Berry–Esseen, Poisson–Binomial, and Gaussian distribution libraries from `Mathlib`, `TauCeti`, and `PaperLib`:

- `PaperLib.Statistics.Survival.Defs` (`survivalFun`, endpoint characterizations)
- `PaperLib.Probability.ExtremeValue.MaxStability` (`rightEndpoint`)
- `PaperLib.Probability.Copula.Archimedean.StrictLaplace` (`Copula`, `IsStrictLaplaceGenerator`, `strictLaplaceInv`, `jointCdf`, `jointSurvival`, `cdfUnit`) and `PaperLib.Probability.Copula.Measure` (`Copula.measure`)
- `PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate` (`abs_measureReal_sum_le_sub_cdf_gaussianReal_le`)
- `PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky`
- `PaperLib.Probability.Distributions.CountConvergence`
- `TauCeti.Probability.Distributions.{Exponential.Basic,Uniform.Basic,Gaussian.Cdf,Truncation,PoissonBinomial.Basic,PoissonBinomial.Count}`, `TauCeti.Probability.{Quantile,Independence.InfinitePi}`, and `TauCeti.MeasureTheory.{Integral.Exp.Decay,Measure.ProbabilityMeasure.Cdf,Measure.Real}`.

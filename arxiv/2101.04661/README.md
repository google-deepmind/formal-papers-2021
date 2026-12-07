# A New Method for Constructing Continuous Distributions on the Unit Interval (`arXiv:2101.04661v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the conditional convolution method on $(0, 1)$, its bivariate copula and
known-distribution benchmarks, the eight exponential/gamma/Lindley unit-interval families, and the
statistical theory of the one-parameter Lindley–Gamma conditional convolution ($\mathrm{LCG}$)
distribution from Aniket Biswas and Subrata Chakraborty (`arXiv:2101.04661v1`).

Every theorem in this formalization is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with all declarations isolated inside
`namespace Papers.arxiv_2101_04661`.

## Formalization Notes

All notes below refer to the compiled LaTeX source `Version_1.tex`
(`arXiv:2101.04661v1`, `2021-01-12`).

1. **Section 3.2, Distribution 1 — Numerator sign in Eq. (3.5)**
   (`Version_1.tex`, lines 104–109):
   For independent $X \sim \mathrm{Exp}(\theta_1)$ and $Y \sim \mathrm{Exp}(\theta_2)$ with
   $\theta_1 \neq \theta_2$, evaluating
   $$f_Z(1) = \int_0^1 \theta_1 e^{-\theta_1 (1 - y)} \theta_2 e^{-\theta_2 y}\,dy$$
   gives
   $$f_Z(1) = \frac{\theta_1 \theta_2 (e^{-\theta_2} - e^{-\theta_1})}{\theta_1 - \theta_2} > 0.$$
   The unlabelled intermediate display Eq. (3.5) (line 106) prints the numerator with reversed order
   $e^{-\theta_1} - e^{-\theta_2}$, making the printed quotient strictly negative for all
   $\theta_1, \theta_2 > 0$ with $\theta_1 \neq \theta_2$. The subsequent unit-interval conditional
   density in Eq. (3.6) ($\delta e^{-\delta u} / (1 - e^{-\delta})$ for
   $\delta = \theta_1 - \theta_2 \neq 0$) is unaffected.
   - **Formalization**: `Papers.arxiv_2101_04661.convSumPDF_expIndep_one`,
     `Papers.arxiv_2101_04661.convSumPDF_expIndep_one_pos`, and
     `Papers.arxiv_2101_04661.condUnitPDF_expIndep` in `Papers/arxiv_2101_04661/KnownAndExponential.lean`.
   - **Witnesses**: `Papers.arxiv_2101_04661.paper_expIndep_convSumPDF_neg` and
     `Papers.arxiv_2101_04661.convSumPDF_expIndep_two_one_ne_paper` ($\theta_1 = 2, \theta_2 = 1$).

2. **Section 3.2, Distribution 7 — Incomplete gamma notation, domain, and exponent sign in Eqs. (3.15)–(3.16)**
   (`Version_1.tex`, lines 216–228):
   For independent $X \sim \mathrm{Exp}(\theta)$ and $Y \sim \mathrm{Gamma}(\beta, \alpha)$ (shape
   $\beta$, rate $\alpha$; written $G(\alpha, \beta)$ in the paper's rate-first notation) with
   $\delta = \alpha - \theta$:
   - In Eq. (3.15) (line 218), the numerator prints single-argument $\Gamma(\alpha - \theta)$
     in place of the two-argument upper incomplete gamma function $\Gamma(\beta, \alpha - \theta)$
     (defined at line 222 and used in Eq. (3.16)), and the change-of-variables formula
     applies on $\delta = \alpha - \theta > 0$ ($\alpha > \theta$).
   - In Eq. (3.16) (line 225), the exponential factor is printed as $e^{\delta(1 - u)}$ with
     a positive sign in the exponent instead of $e^{-\delta(1 - u)}$ (arising from
     $e^{-\theta u} e^{-\alpha(1 - u)} / e^{-\theta} = e^{-\delta(1 - u)}$). With positive sign in
     the exponent, the printed expression fails to integrate to $1$ over $(0, 1)$ for $\delta > 0$
     (for instance at $\beta = 1, \delta = 1$ it integrates to $e \neq 1$).
   - **Formalization**: `Papers.arxiv_2101_04661.convSumPDF_expGamma_one_eq_integral`,
     `Papers.arxiv_2101_04661.convSumPDF_expGamma_one_of_lt`, `Papers.arxiv_2101_04661.dist7PDFReal`,
     and `Papers.arxiv_2101_04661.condUnitPDF_expGamma` in
     `Papers/arxiv_2101_04661/LindleyGammaDistributions.lean`.
   - **Witness**: `Papers.arxiv_2101_04661.paper_dist7_printed_integral_ne_one`
     ($\beta = 1, \delta = 1$).

3. **Section 4.2, LCG Maximum Likelihood Estimation — Cubic vs. quadratic score equation in Eqs. (4.24)–(4.25)**
   (`Version_1.tex`, lines 301–308):
   Differentiating the log-likelihood $l(\beta \mid \bm{u})$ in Eq. (4.24) with respect to
   $\beta > 0$ yields
   $$\frac{1}{n} l'(\beta \mid \bm{u}) = \frac{1}{\beta} + \frac{1}{1 + \beta} -
   \frac{1}{2 + \beta} - T(\bm{u}), \qquad
   T(\bm{u}) = -\frac{1}{n} \sum_{i=1}^n \log(1 - u_i) > 0.$$
   Clearing the common denominator $\beta(1 + \beta)(2 + \beta)$ gives the cubic score equation
   $$T(\bm{u})\beta^3 + (3T(\bm{u}) - 1)\beta^2 + (2T(\bm{u}) - 4)\beta - 2 = 0,$$
   whereas Eq. (4.25) displays the quadratic equation
   $$T(\bm{u})\beta^2 + (3T(\bm{u}) - 1)\beta + (2T(\bm{u}) - 4) = 0$$
   (dividing the polynomial terms by $\beta$ and omitting $-2$). No positive root of Eq. (4.25)
   is a stationary point of $l(\beta \mid \bm{u})$ for any sample; in particular, for
   $T(\bm{u}) \ge 2$ (such as $n = 1, u_1 = 1 - e^{-3}$, where $T(\bm{u}) = 3$), the quadratic has
   nonnegative coefficients (with strictly positive leading and linear coefficients, and strictly
   positive constant term for $T(\bm{u}) > 2$) and no positive root, whereas the cubic score
   equation always admits a unique strictly positive root maximizing $l(\beta \mid \bm{u})$ on
   $(0, \infty)$. The quadratic form in Eq. (4.25) also appears in the Appendix C2 R implementation
   underlying the empirical tables.
   - **Formalization**: `Papers.arxiv_2101_04661.hasDerivAt_lcgLogLikelihood`,
     `Papers.arxiv_2101_04661.deriv_lcgLogLikelihood_eq_zero_iff`,
     `Papers.arxiv_2101_04661.strictConcaveOn_lcgLogLikelihood`,
     `Papers.arxiv_2101_04661.lcgMLE`, and
     `Papers.arxiv_2101_04661.existsUnique_isMaxOn_lcgLogLikelihood` in
     `Papers/arxiv_2101_04661/LCGDistribution.lean`.
   - **Witnesses**: `Papers.arxiv_2101_04661.deriv_lcgLogLikelihood_ne_zero_of_paper_quadratic` and
     `Papers.arxiv_2101_04661.exists_sample_no_pos_root_paper_quadratic` ($n = 1, u_1 = 1 - e^{-3}$).

## Source & Attribution

- **Title**: *A new method for constructing continuous distributions on the unit interval*
- **Author(s)**: Aniket Biswas, Subrata Chakraborty
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2101.04661v1 (`arXiv:2101.04661v1`); arXiv math.ST (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, conditional convolution identities, regular
  conditional distribution (`condDistrib`) disintegrations, Farlie–Gumbel–Morgenstern copula
  constructions, known uniform/beta benchmarks (Section 3.1), new unit-interval distributions 1–8
  (Section 3.2), $\mathrm{LCG}(\beta)$ CDF/hazard/IFR/moments/quantile-inversion/MME/MLE theory
  (Section 4), and $1 - U$ reflection and multivariate partial-sum extensions (Section 5) in
  `Version_1.tex` (`arXiv:2101.04661v1`).
- **Outside deductive scope**: Empirical Monte Carlo simulation output (Table 1), empirical AIC
  goodness-of-fit values on the SC16 and P3 datasets (Section 4.3, Table 2), and R scripts
  (Appendix C1–C2).
- **Statement discrepancies**: Two local sign/notational repairs in Eq. (3.5) and
  Eqs. (3.15)–(3.16), together with a substantive cubic-vs.-quadratic MLE score discrepancy in
  Eq. (4.25), are documented with formal witnesses in `## Formalization Notes`.

## Module Overview

- [`Papers/arxiv_2101_04661.lean`](Papers/arxiv_2101_04661/): Umbrella import module exporting the
  complete formalization.
- [`Papers/arxiv_2101_04661/Method.lean`](Papers/arxiv_2101_04661/Method.lean): General conditional convolution framework
  on $(0, \infty) \times (0, \infty)$ (`convSumPDF`, `condUnitPDF`, `condUnitMeasure`), Markov
  kernel disintegration (`condConvKernel`, `condDistrib_add_ae_eq_condConvKernel`), FGM bivariate
  density and copula bridge (`fgmJointPDF`, `fgmJointMeasure_Iic_prod`), baseline `lindleyMeasure`,
  and Section 5 reflection and partial-sum identities.
- [`Papers/arxiv_2101_04661/KnownAndExponential.lean`](Papers/arxiv_2101_04661/KnownAndExponential.lean): Section 1 &
  Section 3.1 uniform (`Exp` + `Exp`) and beta (`Gamma` + `Gamma`) benchmarks, Distribution 1
  (`dist1Measure`), and Distribution 2 (`dist2Measure`).
- [`Papers/arxiv_2101_04661/LindleyGammaDistributions.lean`](Papers/arxiv_2101_04661/LindleyGammaDistributions.lean):
  Section 3.2 Distributions 3–8 (`dist3Measure` through `dist7Measure` and the LCG derivation
  `condUnitMeasure_lindleyGamma`).
- [`Papers/arxiv_2101_04661/LCGDistribution.lean`](Papers/arxiv_2101_04661/LCGDistribution.lean): Section 4
  $\mathrm{LCG}(\beta)$ two-Beta mixture decomposition, CDF, hazard rate and `IsIFR`/`IsNBU` aging,
  mean and variance, inverse-transform sampling (`lcgInvCDF`), method-of-moments estimator (`lcgMME`),
  and cubic maximum likelihood estimator (`lcgMLE`).
- `## Formalization Notes`: Formalization notes and compiling witnesses
  for statement discrepancies in `Version_1.tex`.

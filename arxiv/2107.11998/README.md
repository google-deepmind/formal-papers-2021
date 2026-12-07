# Bivariate Generalized Weibull Distribution (`arXiv:2107.11998v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ashok Kumar Pathak, Mohd. Arshad, Qazi J. Azhad, Mukti Khetan, and Arvind
Pandey, *"A Novel Bivariate Generalized Weibull Distribution with Properties and Applications"*
(`arXiv:2107.11998v1`, `GBWDist.tex`), isolated inside
`namespace Papers.arxiv_2107_11998` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *A Novel Bivariate Generalized Weibull Distribution with Properties and Applications*
- **Author(s)**: Ashok Kumar Pathak, Mohd. Arshad, Qazi J. Azhad, Mukti Khetan, Arvind Pandey
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2107.11998 (`arXiv:2107.11998v1`); DOI: https://doi.org/10.1080/01966324.2023.2239963; American Journal of Mathematical and Management Sciences Volume 42, 2023 - Issue 4
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical content (`arXiv:2107.11998v1`)**: All definitions, constructions,
  theorems, propositions, remarks, and Appendix proofs across Sections 2–6 and the nested
  likelihood ratio test constructions in Section 8 are formalized in Lean 4 under standard Lean
  axioms (with zero custom axioms and zero external axiomatic pillars).
- **Excluded empirical material**: The Monte Carlo simulation tables and MCMC trace plots in
  Section 7 and the empirical National Football League data summary and fit comparisons in Section 8
  are empirical/computational and are not formalized as mathematical theorems.
- **Source discrepancies and minor TeX typos**: Nine mathematical discrepancies (with compiling
  genuine-carrier counterexamples and sharp repaired theorems) and two minor typographical notation
  typos in the compiled source are documented in [Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Source section | Lean module | Main formalized results |
| :--- | :--- | :--- |
| Umbrella entrypoint | [`Papers/arxiv_2107_11998.lean`](Papers/arxiv_2107_11998/) | Re-exports all ten paper submodules under `Papers.arxiv_2107_11998`. |
| Section 2 (analytic family, series, marginals) | [`Papers/arxiv_2107_11998/Defs.lean`](Papers/arxiv_2107_11998/Defs.lean) | `bgwZ`, `bgwCDF`, `bgwSurvival`, `bgwPDFReal`, `bgwPDF`, `bgwMeasure`, binomial series expansions (Eq. (2.7)), mixed partial derivative recovery, probability normalization, `HasBivariatePDF`, `ProbabilityTheory.ewMeasure` marginals, `jointCdf`/`jointSurvival`, and swap symmetry. |
| Section 2 (stochastic construction, submodels) | [`Papers/arxiv_2107_11998/StochasticModel.lean`](Papers/arxiv_2107_11998/StochasticModel.lean) | Sibuya trial PMF and PGF (Eq. (2.1)), i.i.d. Weibull random-minimum construction via `MeasureTheory.Measure.infinitePi` (`map_bgwTrialMin_eq_bgwMeasure`), `bgeCDF`/`bgeMeasure` (Eq. (2.5)), `bgrCDF`/`bgrMeasure` (Eq. (2.6)), and $\theta = 1$ `IndepFun`. |
| Section 3 (Thm 3.1, Thm 3.2, Appendix) | [`Papers/arxiv_2107_11998/ConditionalRegression.lean`](Papers/arxiv_2107_11998/ConditionalRegression.lean) | `bgwCondPDFReal`, `bgwCondCDF`, `bgwCondSurvival`, regular conditional Markov kernel `bgwCondKernel`, disintegration & `condDistrib` (Theorem 3.1), regression function `condExp` series (Theorem 3.2, Eq. (3.1)), and $a = 1$ BGE formula. |
| Section 3 (Thm 3.3, Thm 3.4, Remark 3.1, Appendix) | [`Papers/arxiv_2107_11998/MomentsReliability.lean`](Papers/arxiv_2107_11998/MomentsReliability.lean) | Product moments (Theorem 3.3, Eqs. (3.2)–(3.3)), marginal moments (Eq. (3.4)), variances, `pearsonCorr`, $\min(X, Y) \sim \mathrm{EW}(a, b_1 + b_2, \theta)$ (Theorem 3.4), repaired $\mathbb{P}(X < Y) = b_1 / (b_1 + b_2)$ with counterexample, and Remark 3.1. |
| Section 4 (Props 4.1–4.6, Thm 4.1, Sec 4.1) | [`Papers/arxiv_2107_11998/DependenceAgeing.lean`](Papers/arxiv_2107_11998/DependenceAgeing.lean) | Holland–Wang `bgwLocalDep` (Proposition 4.4), `IsTP2Density`/`IsTP2Cdf` (Theorem 4.1), `IsLeftCornerSetDecreasing`/`IsLeftTailDecreasing` (Proposition 4.3), `IsPosRegressionDepKernel`, `IsPosQuadrantDep`, `cov ≥ 0`, `bgwHazardRate` (Eq. (4.1)), `bgwHazardGrad₁`/`₂` (Eqs. (4.2)–(4.3)), conditional antitonicity, and repaired bivariate DHR for $0 < a \le 1$ with $a > 1$ counterexamples. |
| Section 5 (Eqs. (5.1)–(5.2), Prop 5.1) | [`Papers/arxiv_2107_11998/CopulaConcordance.lean`](Papers/arxiv_2107_11998/CopulaConcordance.lean) | `bgwCopula`, `sklarCopula` identification (Eqs. (5.1)–(5.2)), repaired Eq. (5.2) factored form with counterexample, `spearmanRho`, `spearmanFootrule`, `blestMeasure`, repaired `kendallTau` (series, digamma, Beta–digamma, $\theta = 1/2$) with $\theta = 1$ counterexample. |
| Section 5 (Thm 5.1, Sec 5.1–5.2, Thm 5.2, Appendix) | [`Papers/arxiv_2107_11998/TailRegression.lean`](Papers/arxiv_2107_11998/TailRegression.lean) | Prop 4.2 derivative counterexample, Thm 5.1 via Capéraà–Genest ($0 \le \tau \le \rho$, strict on $(0, 1)$, $\theta = 1$ counterexample), `HasLowerTailDep (2 - 2^θ)`, `HasUpperTailDep 0` with quotient counterexample, and repaired Theorem 5.2 `detteRegDep` (Eq. (5.3), Theorem 5.2) with $\theta = 1/2$ counterexample. |
| Section 5, Fig. 2 (PQD ordering & $\theta \to 1^-$ limits) | [`Papers/arxiv_2107_11998/ConcordanceLimits.lean`](Papers/arxiv_2107_11998/ConcordanceLimits.lean) | `indep_le_bgwCopula`, `spearmanFootrule_bgwCopula_nonneg`/`pos`/`one`, `blestMeasure_bgwCopula_nonneg`/`pos`/`one`, `tendsto_bgwCopula_one`, and $\theta \to 1^-$ convergence to $0$ across $\rho, \phi, B, \tau, r$ (Figure 2). |
| Section 6.1 & Section 8 LRT | [`Papers/arxiv_2107_11998/Estimation.lean`](Papers/arxiv_2107_11998/Estimation.lean) | `bgwLikelihood`, `bgwSampleMeasure`, `bgwLogLikelihood` (Eq. (6.1)), score equations (`bgwScoreA`, `bgwScoreB₁`, `bgwScoreB₂`, `bgwScoreTheta`) with $\partial_\theta$ sign counterexample, local-max score vanishing, and nested BGE/BGR LRT nonnegativity. |
| Section 6.2 (Bayesian estimation) | [`Papers/arxiv_2107_11998/BayesianEstimation.lean`](Papers/arxiv_2107_11998/BayesianEstimation.lean) | `bgwPriorMeasure` & posterior proportionality (Eqs. (6.2)–(6.3)), full conditional kernels (Section 6.2), `genEntropyLoss`, exact & positively scaled general entropy Bayes optimality (`genEntropyBayesEst_optimal`, `genEntropyBayesEst_optimal_scaled`), post-burn-in MCMC optimality (`genEntropyMcmcEst_optimal`), and intended-domain `BddAbove` witness. |

## Reusable Library Modules Added

In addition to existing canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, this
formalization introduced four paper-independent `PaperLib` leaf modules:

- `PaperLib.Probability.Distributions.ExponentiatedWeibull`:
  univariate exponentiated Weibull measure, density, CDF, survival function, and Weibull
  specialization.
- `PaperLib.Statistics.Dependence.BivariateDependence`:
  planar positive dependence hierarchy (`IsTP2Density`, `IsTP2Cdf`, `IsLeftCornerSetDecreasing`,
  `IsLeftTailDecreasing`, `IsPosRegressionDepKernel`) and implications to `IsPosQuadrantDep` and
  conditional hazard antitonicity.
- `PaperLib.Statistics.Dependence.CopulaFunctionals`:
  Spearman's footrule (`Copula.spearmanFootrule`), Blest's rank correlation (`Copula.blestMeasure`),
  and Dette–Siburg–Stoimenov regression dependence (`Copula.detteRegDep`).
- `PaperLib.Statistics.Dependence.Concordance.CaperaaGenest`:
  Capéraà–Genest (1993) inequality (`kendallTau ≤ spearmanRho`) and strict criterion under LTD/RTI
  and `TP₂` densities.

## Formalization Notes

The following discrepancies were identified when formalizing the compiled source
`GBWDist.tex` (`arXiv:2107.11998v1`). Each entry cites the exact
source location, explains the discrepancy, points to a compiling Lean counterexample on genuine
carriers satisfying all standing assumptions of the paper, and references the repaired theorem
proved under standard Lean axioms.

1. **Theorem 3.4(ii) (`GBWDist.tex:386`) — swapped numerator parameter in stress-strength reliability**
   - **Printed statement**: $P(X < Y) = \dfrac{b_2}{b_1 + b_2}$.
   - **Discrepancy**: For $(X, Y) \sim \mathrm{BGW}(a, b_1, b_2, \theta)$ with $a, b_1, b_2 > 0$ and $0 < \theta \le 1$, the survival parameters $b_1$ and $b_2$ enter $S(x, y) = 1 - (1 - e^{-b_1 x^a - b_2 y^a})^\theta$ as Weibull rates, so larger $b_1$ produces stochastically smaller $X$ and therefore larger $P(X < Y)$. Indeed, the paper's own Appendix proof of Theorem 3.4(ii) (`GBWDist.tex:1005–1006`) evaluates the integral as $1 - \dfrac{b_2}{b_1 + b_2} = \dfrac{b_1}{b_1 + b_2}$.
   - **Lean counterexample**: `Papers.arxiv_2107_11998.measureReal_lt_bgwMeasure_counterexample` (`Papers/arxiv_2107_11998/MomentsReliability.lean`) at $(a, b_1, b_2, \theta) = (1, 2, 1, 1)$ proves `(bgwMeasure 1 2 1 1).real {p : ℝ × ℝ | p.1 < p.2} = 2 / 3 ≠ 1 / (2 + 1)`.
   - **Repaired theorem**: `Papers.arxiv_2107_11998.measureReal_lt_bgwMeasure` establishes `= b₁ / (b₁ + b₂)` for all $a, b_1, b_2 > 0$ and $0 < \theta \le 1$.

2. **Proof of Proposition 4.2 (`GBWDist.tex:432–435`) — exponent typo on $(1 - e^{-b_1 x^a})$ in conditional survival derivative**
   - **Printed formula**:
     $$\frac{\partial}{\partial x} P(Y > y \mid X = x) = (\theta - 1) a b_1 x^{a-1}(e^{-b_2 y^a} - 1)(1 - e^{-b_1 x^a})^{\theta - 2} e^{-Z(x, y; \psi)} (1 - e^{-Z(x, y; \psi)})^{\theta - 2}.$$
   - **Discrepancy**: Differentiating $S(y \mid x) = e^{-b_2 y^a}(1 - e^{-Z})^{\theta - 1}(1 - e^{-b_1 x^a})^{1 - \theta}$ with respect to $x$ yields the denominator exponent $(1 - e^{-b_1 x^a})^{-\theta}$ rather than $(1 - e^{-b_1 x^a})^{\theta - 2}$. The sign of the derivative and Proposition 4.2 (positive regression dependence) themselves remain valid because $(1 - e^{-b_1 x^a}) > 0$.
   - **Lean counterexample**: `Papers.arxiv_2107_11998.deriv_bgwCondSurvival_left_printed_counterexample` (`Papers/arxiv_2107_11998/TailRegression.lean`) at $(a, b_1, b_2, \theta, x, y) = (1, 1, 1, 1/2, 1, 1)$.
   - **Repaired theorems**: `Papers.arxiv_2107_11998.hasDerivAt_bgwCondSurvival_left` and `Papers.arxiv_2107_11998.deriv_bgwCondSurvival_left` (`Papers/arxiv_2107_11998/DependenceAgeing.lean`).

3. **Proposition 4.6 (`GBWDist.tex:512–514`) — omitted $0 < a \le 1$ restriction for bivariate DHR**
   - **Printed statement**: "The BGW distribution in (2.3) is bivariate decreasing hazard rate (DHR)."
   - **Discrepancy**: Bivariate DHR holds across $0 < a \le 1$ (with $b_1, b_2 > 0$ and $0 < \theta \le 1$), but fails whenever $a > 1$: at the valid parameters $(a, b_1, b_2, \theta) = (2, 1, 1, 1)$, the hazard gradient components $\eta_1(x, y) = 2x$ and $\eta_2(x, y) = 2y$, the Basu bivariate hazard rate $h(x, y) = 4xy$, and the residual-life survival ratios all fail DHR monotonicity.
   - **Lean counterexamples** (`Papers/arxiv_2107_11998/DependenceAgeing.lean`, all at $(a, b_1, b_2, \theta) = (2, 1, 1, 1)$):
     - `Papers.arxiv_2107_11998.bgwHazardGrad₁_not_anti_counterexample` ($\eta_1(1, 1) = 2 < 4 = \eta_1(2, 1)$),
     - `Papers.arxiv_2107_11998.bgwHazardGrad₂_not_anti_counterexample` ($\eta_2(1, 1) = 2 < 4 = \eta_2(1, 2)$),
     - `Papers.arxiv_2107_11998.bgwHazardRate_not_anti_counterexample` ($h(1, 1) = 4 < 16 = h(2, 2)$),
     - `Papers.arxiv_2107_11998.bgwSurvival_dhr_counterexample` ($S(3, 3) S(1, 1) < S(2, 2)^2$).
   - **Repaired theorems**: `bgwHazardGrad₁_anti_of_le_one`, `antitoneOn_bgwHazardGrad₁_of_le_one`, `bgwHazardGrad₂_anti_of_le_one`, `antitoneOn_bgwHazardGrad₂_of_le_one`, `bgwHazardRate_anti_of_le_one`, `antitoneOn_bgwHazardRate_of_le_one`, `bgwSurvival_mul_le_add_mul_of_le_one`, and `jointSurvival_bgwMeasure_mul_le_add_mul_of_le_one` (`Papers/arxiv_2107_11998/DependenceAgeing.lean`) under $0 < a \le 1$.

4. **Equation (5.2) (`GBWDist.tex:527`) — sign typo in factored copula expression**
   - **Printed formula**: $C(s, t) = s + t - st \{s^{-1/\theta} - t^{-1/\theta} - 1\}^\theta$.
   - **Discrepancy**: Factoring $s^{1/\theta} t^{1/\theta}$ out of $1 - (1 - s^{1/\theta})(1 - t^{1/\theta})$ gives $+ t^{-1/\theta}$ rather than $- t^{-1/\theta}$, i.e., $s + t - st(s^{-1/\theta} + t^{-1/\theta} - 1)^\theta$ for $s, t \in (0, 1]$.
   - **Lean counterexample**: `Papers.arxiv_2107_11998.bgwCopula_printed_factored_counterexample` (`Papers/arxiv_2107_11998/CopulaConcordance.lean`) at $\theta = 1$, $s = t = 1/2$ (`1 / 4` vs. `5 / 4`).
   - **Repaired theorem**: `Papers.arxiv_2107_11998.bgwCopula_eq_factored_of_pos` (`Papers/arxiv_2107_11998/CopulaConcordance.lean`).

5. **Proposition 5.1 (Kendall's $\tau$) (`GBWDist.tex:536`) — prefactor exponent and Beta parameter shift**
   - **Printed formula**: $\tau(X, Y) = 1 + 4\theta B(2, 2\theta + 1)(\Psi(2) - \Psi(2\theta + 1))$.
   - **Discrepancy**: Evaluation of $4\int_0^1 \int_0^1 C_\theta(u, v)\,dC_\theta(u, v) - 1$ yields
     $$\tau(\mathrm{BGW}(a, b_1, b_2, \theta)) = 1 - 4\theta^2 \sum_{j=0}^\infty \frac{(-1)^j \binom{2\theta - 2}{j}}{(j + 2)^2}$$
     for all $0 < \theta \le 1$, which equals $1 + \frac{2\theta}{2\theta - 1}(\Psi(2) - \Psi(2\theta + 1))$ for $\theta \in (0, 1] \setminus \{1/2\}$, equals $2 - \pi^2/6$ at $\theta = 1/2$, and equals $1 + 4\theta^2 B(2, 2\theta - 1)(\Psi(2) - \Psi(2\theta + 1))$ on $(1/2, 1]$. The printed formula drops the square on $\theta$ in $4\theta^2$ and shifts $2\theta - 1$ to $2\theta + 1$ in $B(2, \cdot)$.
   - **Lean counterexample**: `Papers.arxiv_2107_11998.kendallTau_bgwMeasure_printed_counterexample` (`Papers/arxiv_2107_11998/CopulaConcordance.lean`) at $(a, b_1, b_2, \theta) = (1, 1, 1, 1)$ proves `kendallTau (bgwMeasure 1 1 1 1) = 0` whereas the printed expression evaluates to `5 / 6`.
   - **Repaired theorems**: `kendallTau_bgwMeasure_eq_tsum`, `kendallTau_bgwMeasure_eq_digamma`, `kendallTau_bgwMeasure_eq_beta_digamma`, and `kendallTau_bgwMeasure_one_half` (`Papers/arxiv_2107_11998/CopulaConcordance.lean`).

6. **Theorem 5.1 (`GBWDist.tex:547–549`) — strict inequality $\rho > \tau$ fails at $\theta = 1$**
   - **Printed statement**: For $(X, Y) \sim \mathrm{BGW}(a, b_1, b_2, \theta)$, $\rho(X, Y)$ and $\tau(X, Y)$ are non-negative and $\rho(X, Y) > \tau(X, Y)$.
   - **Discrepancy**: For $0 < \theta < 1$, strict inequality $0 < \tau < \rho$ holds by Capéraà–Genest (1993) Proposition 2.3; however, at the independence boundary $\theta = 1$, $C_1$ is the independence copula and $\rho = \tau = 0$.
   - **Lean counterexample**: `Papers.arxiv_2107_11998.kendallTau_spearmanRho_bgwMeasure_theta_one_counterexample` (`Papers/arxiv_2107_11998/TailRegression.lean`) at $(a, b_1, b_2, \theta) = (1, 1, 1, 1)$.
   - **Repaired theorems**: `kendallTau_le_spearmanRho_bgwMeasure` ($0 \le \tau \le \rho$ on $(0, 1]$) and `kendallTau_lt_spearmanRho_bgwMeasure` ($0 < \tau < \rho$ on $(0, 1)$) (`Papers/arxiv_2107_11998/TailRegression.lean`).

7. **Section 5.1 (Upper tail dependence) (`GBWDist.tex:573`) — omitted square in intermediate quotient**
   - **Printed formula**: $\lambda_U(C) = \lim_{t \to 1^-} \dfrac{1 - \{1 - (1 - t^{1/\theta})\}^\theta}{1 - t} = 0$.
   - **Discrepancy**: In $1 - 2t + C(t, t) = 1 - \{1 - (1 - t^{1/\theta})^2\}^\theta$, the exponent $2$ on $(1 - t^{1/\theta})$ was omitted from the intermediate quotient. Without that exponent, the printed numerator simplifies to $1 - t$, making the quotient equal to $1$ identically on $(0, 1)$ with limit $1 \ne 0$. The stated final value $\lambda_U(C_\theta) = 0$ holds with the squared factor restored.
   - **Lean counterexample**: `Papers.arxiv_2107_11998.bgwUpperTail_printed_formula_counterexample` (`Papers/arxiv_2107_11998/TailRegression.lean`).
   - **Repaired theorems**: `hasUpperTailDep_bgwCopula` and `hasUpperTailDep_sklarCopula_bgwMeasure` (`Papers/arxiv_2107_11998/TailRegression.lean`).

8. **Theorem 5.2 and Appendix proof (`GBWDist.tex:586, 1021`) — binomial exponent $\binom{\theta - 1}{j}$ instead of $\binom{2\theta - 2}{j}$**
   - **Printed formula**:
     $$r(X, Y) = 4 + 6\theta^2 \sum_{j=0}^\infty \binom{\theta - 1}{j} (-1)^j \bigl[ B(2 - \theta, j + 1) B(\theta, j + 3) - 2 B(1, j + 1) B(\theta, j + 2) \bigr].$$
   - **Discrepancy**: Expanding $\{1 - (1 - s^{1/\theta})(1 - t^{1/\theta})\}^{2(\theta - 1)}$ in the Appendix proof of Theorem 5.2 (`GBWDist.tex:1021`) produces generalized binomial coefficients $\binom{2\theta - 2}{j}$ in the quadratic term rather than $\binom{\theta - 1}{j}$. At $\theta = 1/2$, the printed series converges to a strictly negative number, whereas $0 \le r(C_{1/2}) \le 1$.
   - **Lean counterexample**: `Papers.arxiv_2107_11998.detteRegDep_bgwCopula_printed_counterexample` (`Papers/arxiv_2107_11998/TailRegression.lean`) at $\theta = 1/2$.
   - **Repaired theorems**: `detteRegDep_bgwCopula_eq_single_tsum`, `detteRegDep_bgwCopula`, `detteRegDep_sklarCopula_bgwMeasure`, and `detteRegDep_bgwCopula_pos` (`Papers/arxiv_2107_11998/TailRegression.lean`).

9. **Section 6.1 ($\theta$-score equation) (`GBWDist.tex:619`) — sign typo on final sum**
   - **Printed formula**:
     $$\frac{n}{\theta} + \sum_{i=1}^n \ln(1 - e^{-Z(x_i, y_i; \psi)}) + \sum_{i=1}^n \frac{e^{-Z(x_i, y_i; \psi)}}{1 - \theta e^{-Z(x_i, y_i; \psi)}} = 0.$$
   - **Discrepancy**: Since $\frac{\partial}{\partial \theta} \ln(1 - \theta e^{-Z_i}) = -\frac{e^{-Z_i}}{1 - \theta e^{-Z_i}}$, the second sum enters with a minus sign:
     $$\frac{n}{\theta} + \sum_{i=1}^n \ln(1 - e^{-Z(x_i, y_i; \psi)}) - \sum_{i=1}^n \frac{e^{-Z(x_i, y_i; \psi)}}{1 - \theta e^{-Z(x_i, y_i; \psi)}} = 0.$$
   - **Lean counterexample**: `Papers.arxiv_2107_11998.deriv_bgwLogLikelihood_theta_ne_printed_plus_counterexample` (`Papers/arxiv_2107_11998/Estimation.lean`) at $n = 1$, $z_0 = (1, 1)$, and $(a, b_1, b_2, \theta) = (1, 1, 1, 1/2)$.
   - **Repaired theorems**: `bgwScoreTheta`, `hasDerivAt_bgwLogLikelihood_theta`, and `bgwScore_eq_zero_of_isLocalMax_bgwLikelihood` (`Papers/arxiv_2107_11998/Estimation.lean`).

### Minor Typographical Notation Notes

1. **Section 4, Proposition 4.4 (`GBWDist.tex:464`) — exponent symbol $y^{b-1}$ instead of $y^{a-1}$**
   - **Printed formula**:
     $$\delta(x, y) = a^2 b_1 b_2 x^{a-1} y^{b-1} e^{-Z(x, y; \psi)}\left[\frac{(2 - \theta)}{(1 - e^{-Z(x, y; \psi)})^2} - \frac{\theta}{(1 - \theta e^{-Z(x, y; \psi)})^2}\right].$$
   - **Typographical note**: The symbol $b$ is unbound in $\mathrm{BGW}(a, b_1, b_2, \theta)$ (the rate parameters are $b_1, b_2$ and the common shape parameter is $a$); differentiating $\ln f(x, y)$ with respect to $x$ and $y$ produces $y^{a-1}$. Formalized with $y^{a-1}$ in `Papers.arxiv_2107_11998.bgwLocalDep` and `Papers.arxiv_2107_11998.deriv_deriv_log_bgwPDFReal` (`Papers/arxiv_2107_11998/DependenceAgeing.lean`).

2. **Section 3, Theorem 3.1(i) (`GBWDist.tex:313`) — parameter vector symbol $\phi$ instead of $\psi$**
   - **Printed formula**:
     $$f(y \mid x) = \frac{a b_2 y^{a-1} e^{-b_2 y^a}\left(1 - e^{-Z(x, y; \phi)}\right)^{\theta - 2}\left(1 - \theta e^{-Z(x, y; \psi)}\right)}{\left\{1 - e^{-b_1 x^a}\right\}^{\theta - 1}}.$$
   - **Typographical note**: The first factor writes $Z(x, y; \phi)$ instead of $Z(x, y; \psi) = b_1 x^a + b_2 y^a$ with $\psi = (a, b_1, b_2)$ as in the second factor and parts (ii)–(iii). Formalized with $Z(x, y; \psi)$ in `Papers.arxiv_2107_11998.bgwCondPDFReal` (`Papers/arxiv_2107_11998/ConditionalRegression.lean`).

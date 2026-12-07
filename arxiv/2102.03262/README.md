# Formalization of `arXiv:2102.03262v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mehmet Niyazi Çankaya**, *On the estimating equations and objective functions for parameters of exponential power distribution: Application for disorder* (`arXiv:2102.03262v1`), inside `namespace Papers.arxiv_2102_03262`.

## Formalization Notes

Source: Mehmet Niyazi Çankaya, *On the estimating equations and objective functions for parameters of exponential power distribution: Application for disorder*, `arXiv:2102.03262v1` (`EEq.tex`, `table1.tex`, `table2.tex`).

All statement discrepancies listed below arise in the compiled LaTeX source under the paper's standing assumptions ($x, \mu \in \mathbb{R}$, $\sigma > 0$, $\alpha > 0$, with $\alpha > 3/2$ and $k, t > 0$ in Appendix C). For each item, the sharp mathematical statement is proved in the corresponding module and a concrete counterexample on canonical exponential power carriers is proved in `Papers/arxiv_2102_03262/ErrataCounterexamples.lean`.

### 1. Location $\log_q$-Score Sign, Scale Factor, and Table 1 Tail Limit (`EEq.tex:240`, `table1.tex:6–8`, `table2.tex:6`)

- **Compiled source**: In Section 4.5, Eq. (28) (`EEq.tex:240`) writes, for $y = (x - \mu)/\sigma > 0$,
  $${}^\mu\psi_{\log_q}(x; \boldsymbol{\theta}) = \frac{\partial}{\partial \mu}\log_q(f(x; \boldsymbol{\theta})) = -f(x; \boldsymbol{\theta})^{1 - q} \alpha y^{\alpha - 1},$$
  and Table 1 (`table1.tex:6–8`) lists $\lim_{x \to \infty} {}^\mu\psi_{\log_q}$ as $-\alpha$ at $(q = 1, \alpha = 1)$, $+\infty$ at $(q > 1, 0 < \alpha < 1)$, and $-\infty$ at $(q > 1, \alpha \ge 1)$ (with the corresponding $\beta = 0$ row in Table 2, `table2.tex:6`).
- **Mathematical note and repair**: Differentiating $-(x - \mu)^\alpha \sigma^{-\alpha}$ with respect to $\mu$ introduces $\frac{\partial y}{\partial \mu} = -\frac{1}{\sigma}$, so on $x > \mu$ the exact partial derivative is
  $$\frac{\partial}{\partial \mu}\log_q(f(x; \boldsymbol{\theta})) = +f(x; \boldsymbol{\theta})^{1 - q} \frac{\alpha}{\sigma} y^{\alpha - 1}$$
  (`hasDerivAt_realQLog_generalizedNormalPDFReal_mu` and `paperDisplayedLogQScoreMu_eq_neg_sigma_mul` in `ScoreRobustness.lean`). In addition, when $q > 1$ and $0 < \alpha < 1$, the factor $f(x; \boldsymbol{\theta})^{1 - q} \propto \exp((q - 1) y^\alpha)$ grows super-polynomially as $y \to \infty$, so the printed expression $-f^{1 - q} \alpha y^{\alpha - 1}$ tends to $-\infty$ rather than $+\infty$, whereas the true derivative $+f^{1 - q} \frac{\alpha}{\sigma} y^{\alpha - 1}$ tends to $+\infty$ for all $\alpha > 0$ when $q > 1$ (`tendsto_paperDisplayedLogQScoreMu_atTop_of_one_lt` and `tendsto_epLogQScoreMu_atTop_of_one_lt`). Notably, for the robust regime $0 < q < 1$ emphasized in Section 4.5, both expressions converge to $0$.
- **Formal counterexamples**: `Papers.arxiv_2102_03262.counterexample_logqM_deriv_ne_paperDisplayed` and `Papers.arxiv_2102_03262.counterexample_table1_q_gt_one_alpha_lt_one` in `ErrataCounterexamples.lean`.

### 2. Left-Hand Side Argument in Distorted Log-Likelihood Score Equations (`EEq.tex:253–259`)

- **Compiled source**: Line 251 defines $\Psi_{\log}^D$ as the parameter gradient of the distorted log-likelihood $\log(\beta + f(x; \boldsymbol{\theta}))$, and the right-hand sides of Eqs. (31)–(33) (`EEq.tex:253–259`) carry the weight $\frac{f(x; \boldsymbol{\theta})}{\beta + f(x; \boldsymbol{\theta})}$, whereas the left-hand sides write $\frac{\partial}{\partial \theta} \log\left(\frac{f(x; \boldsymbol{\theta})}{\beta + f(x; \boldsymbol{\theta})}\right)$. In addition, as in Eq. (28), the right-hand side of Eq. (31) carries $-\alpha y^{\alpha - 1}$ instead of the exact location derivative $+\frac{\alpha}{\sigma} y^{\alpha - 1}$ on $x > \mu$.
- **Mathematical note and repair**: By the chain rule, $\frac{\partial}{\partial \theta} \log(\beta + f) = \frac{f}{\beta + f} \frac{\partial}{\partial \theta}\log f$, whereas $\frac{\partial}{\partial \theta} \log\left(\frac{f}{\beta + f}\right) = \frac{\beta}{\beta + f} \frac{\partial}{\partial \theta}\log f$ (which does not vanish as $x \to \infty$ for $\beta > 0$). `ScoreRobustness.lean` proves the derivative and Table 2 tail-limit theorems for the intended distorted log-likelihood $\log(\beta + f(x; \boldsymbol{\theta}))$ (`hasDerivAt_log_add_generalizedNormalPDFReal_mu`, `hasDerivAt_log_add_generalizedNormalPDFReal_sigma`, `hasDerivAt_log_add_generalizedNormalPDFReal_alpha`).
- **Formal counterexample**: `Papers.arxiv_2102_03262.counterexample_logDS_lhs_ratio_ne_rhs` in `ErrataCounterexamples.lean` ($\beta = 1, \mu = 0, \sigma = 1, \alpha = 2, x = 1$).

### 3. Positive Semidefiniteness Criterion for Asymmetric Score Fisher Matrices (`EEq.tex:464`)

- **Compiled source**: In Appendix B.1 (`EEq.tex:464`), the asymmetric square matrices $F_{\log_q}$ and $F_{\log}(S^D)$ are stated to be positive semidefinite whenever their upper principal submatrix determinants are nonnegative (also phrased in $2 \times 2$ form via the square of the diagonal integrand exceeding the off-diagonal product).
- **Mathematical note and repair**: Because $v^T F v = v^T \left(\frac{1}{2}(F + F^T)\right) v$ for all $v \in \mathbb{R}^d$, an asymmetric real matrix $F$ defines a nonnegative quadratic form (`IsQuadPosSemidef F`) if and only if its symmetric part $\frac{1}{2}(F + F^T)$ is positive semidefinite (`isQuadPosSemidef_iff_posSemidef_symmPart` in `FisherInformation.lean`); for $d = 2$ this requires $F_{00} \ge 0$, $F_{11} \ge 0$, and $(F_{01} + F_{10})^2 \le 4 F_{00} F_{11}$ (`isQuadPosSemidef_fin_two_iff`), rather than $F_{01} F_{10} \le F_{00} F_{11}$. On the actual exponential power distribution with $n = 1$, $q = 1/2 \in (0, 1)$, $\mu = 0$, $\sigma = 14/5 > 0$, and $\alpha = 2 > 3/2$, the $2 \times 2$ $(\mu, \sigma)$ submatrix $A$ of $F_{\log_q}$ is lower triangular ($A_{01} = 0$) with $A_{00} > 0$, $A_{11} > 0$, $\det A = A_{00} A_{11} > 0$, and $A_{00}^2 > A_{01} A_{10} = 0$, yet $(4 A_{00} A_{11}) / A_{10}^2 = 5 / 49 < 1$ so $(7, 1) A (7, 1)^T < 0$.
- **Formal counterexample**: `Papers.arxiv_2102_03262.counterexample_epQScoreFisher_minors_pos_not_quadPosSemidef` in `ErrataCounterexamples.lean`.

### 4. Central Lower-Incomplete-Gamma Shape Parameter in $E_{\mu\sigma}$ (`EEq.tex:496–497`)

- **Compiled source**: In Appendix C.1, Eq. (C4) (`EEq.tex:496–497`) writes the central-interval ($j = 2$) contribution to $E_{\mu\sigma}\left[\frac{\partial S}{\partial \mu}\frac{\partial S}{\partial \sigma}\right]$ with lower incomplete gamma shape parameter $2 - 3/\alpha_2$:
  $$(\alpha_2^2 - \alpha_2)^2 \left[-\gamma(2 - 3/\alpha_2, (k/\sigma)^{\alpha_2}) + \gamma(2 - 3/\alpha_2, (t/\sigma)^{\alpha_2})\right].$$
- **Mathematical note and repair**: On the outer intervals ($j = 1, 3$), line 496 uses the shape parameter $(2\alpha_j - 2)/\alpha_2$; specializing $\alpha_j = \alpha_2$ on the central interval gives $(2\alpha_2 - 2)/\alpha_2 = 2 - 2/\alpha_2$, proved in `epCombinedFisherMuSigma_eq` (`EPFisherElements.lean`). When $\alpha_1 = \alpha_2 = \alpha_3 = 2$, $\mu = 0$, $\sigma = 1$, $k = 1$, and $t = 2$, the integrand $(\partial_\mu S)(\partial_\sigma S) f_2$ is smooth and odd over all of $\mathbb{R}$ so the true integral vanishes, whereas replacing $2 - 2/\alpha_2 = 1$ by $2 - 3/\alpha_2 = 1/2$ yields a strictly negative value.
- **Formal counterexample**: `Papers.arxiv_2102_03262.counterexample_epCombinedFisherMuSigma_paperDisplayed_ne` in `ErrataCounterexamples.lean`.

### 5. Sign Transcriptions in $E_{\mu\mu}$ and $E_{\alpha\sigma}$ of $F_{\log_q}$ (`EEq.tex:522–523`, `EEq.tex:551–552`)

- **Compiled source**:
  1. In Appendix C.2, Eq. (C7) (`EEq.tex:522–523`) writes the linear factor inside $E_{\mu\mu}$ as $2 + 3\sigma(q - 1) - q + \alpha(2 + 2\sigma(1 - q) + q)$.
  2. In Appendix C.2, Eq. (C14) (`EEq.tex:551–552`) writes the digamma factor in $E_{\alpha\sigma}$ as $\log(2 - q) - 1 + \psi^{(0)}(2 - 1/\alpha)$.
- **Mathematical note and repair**:
  1. Combining the $(1 - q) S^2 \partial_\mu S$ moment ($\Gamma(3 - 3/\alpha) = (2 - 3/\alpha)\Gamma(2 - 3/\alpha)$) with the $(\partial_\mu S)^2$ moment ($\Gamma(2 - 3/\alpha)$) gives $-2$ rather than $+2$ inside $\alpha(\cdots)$, namely $2 + 3\sigma(q - 1) - q + \alpha(-2 + 2\sigma(1 - q) + q)$ (`integral_epQScoreFisher_mu_mu` in `EPFisherElements.lean`). With $+2$, the printed expression is strictly negative at $\sigma = 1, \alpha = 2, q = 1/2$ (and at $q = 1$, where the integrand is $(\partial_\mu S)^2 f \ge 0$), whereas the true integral is strictly positive.
  2. Because both $(1 - q) S^2 \partial_\alpha S$ and $(1 - q) S^2 \partial_\sigma S$ are odd around $\mu$, their integrals vanish and $E_{\alpha\sigma} = E_{\sigma\alpha}$ (`epQScoreFisher_alpha_sigma_eq_sigma_alpha`); matching Eq. (C12) (`EEq.tex:541–542`), the factor is $\log(2 - q) - 1 - \psi^{(0)}(2 - 1/\alpha)$ (`integral_epQScoreFisher_alpha_sigma`).
- **Formal counterexamples**: `Papers.arxiv_2102_03262.counterexample_epQScoreFisher_mu_mu_paperDisplayed_neg` and `Papers.arxiv_2102_03262.counterexample_epQScoreFisher_alpha_sigma_paperDisplayed_ne` in `ErrataCounterexamples.lean`.

## Source & Attribution

- **Title**: *On the estimating equations and objective functions for parameters of exponential power distribution: Application for disorder*
- **Author(s)**: Mehmet Niyazi Çankaya
- **Copyright**: Copyright © 2021 Mehmet Niyazi Çankaya (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03262v1 (`arXiv:2102.03262v1`); arXiv `math.ST` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, identities, asymptotic limit classifications, positive-semidefiniteness criteria, and closed-form Fisher information integrals in Sections 1–6 and Appendices A–C of `arXiv:2102.03262v1` are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported external megatheorems and zero open-conjecture hypotheses.

Non-theorem empirical and numerical reporting material — specifically the Grytviken temperature and cDNA microarray empirical data fits in Section 7 (Tables 3–4), the MATLAB `R2013a` genetic-algorithm snippet in Appendix A.2, and the Monte Carlo simulation summary tables in Appendix A.3 (Tables 5–8) — lies outside mathematical theorem statements, while all analytical formulas and statistical metrics underlying those sections (the Rademacher–Gamma variate generator in Appendix A.1, the bias–variance identity $\widehat{\mathrm{MSE}} = \widehat{\mathrm{Var}} + \widehat{\mathrm{Bias}}^2$ and zero-bias characterization in Appendix A.3, and the sorted empirical MAE metric in Appendix A.4) are formalized. Five minor formula and linear-algebra statement discrepancies in Section 4.5, Appendix B.1, and Appendix C are documented with amended theorems and concrete genuine-carrier counterexamples in `## Formalization Notes` and `ErrataCounterexamples.lean`.

## Canonical Upstream Carriers Used

- **Exponential power (generalized normal) distribution**: `TauCeti.Probability.generalizedNormalPDFReal`, `TauCeti.Probability.generalizedNormalMeasure`, `TauCeti.Probability.map_rademacher_prod_gammaMeasure_generalizedNormalMeasure`, and `ProbabilityTheory.IndepFun.hasLaw_generalizedNormalMeasure` (`TauCeti.Probability.Distributions.GeneralizedNormal`).
- **$q$-calculus and Tsallis $q$-entropy**: `QCalculus.qDeriv` (`PaperLib.Analysis.QCalculus.Basic`), `InformationTheory.qLog`, and `InformationTheory.tsallisEntropy` (`PaperLib.InformationTheory.Entropy`).
- **Gamma, incomplete Gamma, and polygamma functions**: `Real.Gamma` (`Mathlib.Analysis.SpecialFunctions.Gamma`), `Real.digamma` (`TauCeti.Analysis.SpecialFunctions.Gamma.Real`), `Real.polygamma` (`PaperLib.Analysis.SpecialFunctions.Polygamma`), `TauCeti.lowerIncompleteGamma` (`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic`), and `Real.upperIncompleteGamma` (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`).
- **Matrices and Moore–Penrose pseudoinverses**: `Matrix.PosSemidef`, `Matrix.covariancePseudoInverse` (`TauCeti.Analysis.Matrix.CovariancePseudoInverse`), and `LinearMap.moorePenroseInverse` (`TauCeti.Analysis.InnerProductSpace.MoorePenrose`).

## Module Map

| Module | Paper sections covered | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2102_03262.lean` | Umbrella | Re-exports all modules of `Papers.arxiv_2102_03262`. |
| `Papers/arxiv_2102_03262/TsallisEntropy.lean` | Section 2 | Power partition function, negated Jackson $q$-derivative bridge to `QCalculus.qDeriv`, deformed $q$-logarithm `realQLog`, strict concavity for $q > 0$, Shannon $q \to 1$ limits, and Tsallis $q$-entropy identities. |
| `Papers/arxiv_2102_03262/DistortedLikelihood.lean` | Sections 1, 3, 4 (preliminaries) | Distorted likelihood and log-likelihood, equivalence of likelihood maximization and cross-entropy minimization at $\beta = 0, q = 1$, generalized M-objectives, coordinatewise score chain rules, and first-order local-extremum optimality. |
| `Papers/arxiv_2102_03262/EstimatingEquations.lean` | Sections 4.1–4.4, Appendix A.1 | Rademacher–Gamma generation of the exponential power law, exact $\log$-likelihood partial derivatives, MLE weight $m$ and fixed-point estimating equations, Huber's objective and score, three-region combined scores $S^*$ and $S^{*H}$, and unified weighted-score fixed-point equivalences and redescending limits for MqLE ($S_q$) and MDLE ($S^D$). |
| `Papers/arxiv_2102_03262/ScoreRobustness.lean` | Section 4.5 (Tables 1–2) | Exact parameter-gradient scores of $\log_q f$ and $\log(\beta + f)$, reflection symmetry around $\mu$, complete asymptotic tail-limit classifications for Tables 1 and 2 across all $(q, \alpha)$ and $(\beta, \alpha)$ regimes, and `iff` characterizations of finite tail limits ($q < 1$ and $\beta > 0$). |
| `Papers/arxiv_2102_03262/FisherInformation.lean` | Section 5, Appendix B | Score-derivative Fisher matrices $F_{\log}$, $F_{\log_q}$, and $F_{\log}(S^D)$, reductions at $q = 1$ and $\beta = 0$, product/quotient-rule integrand identities, Determinants and Pivot tests and `Matrix.PosSemidef` for $F_{\log}$, symmetric-part quadratic-form PSD criteria for asymmetric matrices, and Moore–Penrose pseudoinverse bridges. |
| `Papers/arxiv_2102_03262/GammaLogMoments.lean` | Appendix C prerequisites | First and second logarithmic moments of $\Gamma(s)$ in terms of `Real.digamma` and `Real.polygamma 1`, and power-exponential substitution integrals on rays and intervals. |
| `Papers/arxiv_2102_03262/EPFisherElements.lean` | Appendix C.1–C.2 | Closed-form incomplete-Gamma formulas for $E_{\mu\mu}$, $E_{\mu\sigma}$, and $E_{\sigma\sigma}$ under $S^*$ and $S^{*H}$, and all nine closed-form entries of the $3 \times 3$ score-$S_q$ Fisher matrix $F_{\log_q}$ together with its $q = 1$ specialization. |
| `Papers/arxiv_2102_03262/InformationCriteria.lean` | Section 6, Appendix A.3–A.4 | Fisher confidence-ellipsoid volume (monotonicity and $d = 2, 3$ forms), score-based AIC/cAIC/BIC criteria and penalty comparisons, population score zero-mean centering under `generalizedNormalMeasure`, sample MSE bias–variance decomposition, and sorted empirical MAE metric properties. |
| `Papers/arxiv_2102_03262/ErrataCounterexamples.lean` | Synthesis & `## Formalization Notes` | Cross-section synthesis bridges linking Sections 5–6 and Appendix C, plus compiling counterexamples on canonical exponential power carriers for all five items in `## Formalization Notes`. |

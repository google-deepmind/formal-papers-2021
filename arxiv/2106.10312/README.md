# Weighted Fractional Generalized Cumulative Past Entropy and Its Properties (`arXiv:2106.10312v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Weighted fractional generalized cumulative past entropy and its properties*
- **Author(s)**: Suchandan Kayal, N. Balakrishnan
- **Copyright**: Copyright © 2021 Suchandan Kayal, N. Balakrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.10312 (`arXiv:2106.10312v2`); arXiv math.ST (submitted 2021-06-18, revised 2022-07-13)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, propositions, examples, and theorems of `arXiv:2106.10312v2` (*Weighted fractional generalized cumulative past entropy and its properties*, by Suchandan Kayal and N. Balakrishnan), exported under the namespace `Papers.arxiv_2106_10312` via [`Papers/arxiv_2106_10312.lean`](Papers/arxiv_2106_10312/).

- **Scope & formalization notes**:
  - *Omitted non-theorem numerical and graphical material*: empirical blood-cancer patient dataset computations (Table 3, Fig. 3), numerical evaluations of Example 3.1 (Table 4), and illustrative plots of Table 2 (Fig. 1) and Section 2.1 (Fig. 2) are omitted as non-theorem data/plots; the mathematical sign-reversal phenomenon illustrated in Fig. 2 is formalized in `stochOrderLe_not_implies_wfCumPastEntropy_le`.
  - *Horizon, support, and integrability conditions*:
    - Propositions 2.3 (`prop2_3_star_dispersiveLe` plus bounded-support `prop2_3_star_dispersiveLe_bounded`), 2.4 (`prop2_4_hazardRateLe_isDFR_{left,right}`), and 2.6 (`prop2_4_star_indep_logConcave_sum`) and Section 3 asymptotic results (Example 3.3, Theorem 3.2, Theorem 3.3) are stated on `(0, ∞)` (`s = ⊤`), while Proposition 2.1 provides both `s = ⊤` (`wfCumPastEntropy_affine`) and transformed finite-horizon `a * s + b` (`wfCumPastEntropy_affine_finite`) forms.
    - Proposition 2.3 makes explicit the left-support positivity requirement `∀ x > 0, 0 < cdf μ x` needed for `≤_disp ⇒ ≤_st`.
    - Theorems depending on expectations, densities, differentiation, or limit interchange carry explicit Lebesgue/moment integrability hypotheses (e.g., `Integrable id` in Proposition 2.5 and Proposition 2.9(iii), `γ > 1` in Eq. (2.41), and weighted tail integrability `IntegrableOn (fun x ↦ ψ x * x ^ (-p * γ)) (Ioi 1)` in infinite-horizon Theorem 3.1).
  - *Source-statement adjustments & API clarifications*: Source-statement repairs and refutations in `arXiv:2106.10312v2`—spanning Table 2, the Section 2 `γ → 0⁺` divergence claim (Eq. (2.4)), Section 2.1 DCX ordering (Eq. (2.19)), the omitted common left-support hypothesis in Proposition 2.3, Proposition 2.9(ii), Eqs. (2.32) and (2.41), Examples 3.1 and 3.3 (Eqs. (3.5) and (3.9)), and the `1 / 2 ≤ γ` threshold in Theorem 3.2—together with support-horizon parameterization notes for Propositions 2.1, 2.3, and 2.6, are documented with compiling genuine-distribution witnesses and proved statements in `## Formalization Notes` below.
  - *LaTeX proposition numbering note*: Due to duplicate/out-of-order internal proposition labels in `manuscript.tex` (where the log-concave sum proposition appears after Proposition 2.5, and Section 2.4 reuses internal labels for Propositions 2.3 and 2.4), LaTeX's section counter compiles Section 2's propositions sequentially as Propositions 2.1–2.12. The Lean identifiers `prop2_4_star_*`, `prop2_6_*`, `prop2_7_*`, `prop2_8_*`, `prop2_9_prh_*`, `prop2_3_prh_*`, and `prop2_4_prh_*` preserve the source's internal identifier names, while the Module Map and Formalization Notes below use the exact compiled proposition and equation numbers.

## Module Map

| Module | Paper Coverage (`manuscript.tex`) | Key Exported Declarations (`Papers.arxiv_2106_10312`) |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2106_10312/Basic.lean) | Definition 1.1; Section 2 Eqs. (2.1)–(2.18) & generating function $G_\beta(K)$; Propositions 2.1–2.2; Section 4 Eq. (4.10) | `stochOrderLe`, `hazardRateLe`, `dispersiveLe`, `decreasingConvexOrder`, `wfCumPastEntropy`, `fracCumPastEntropy`, `weightedCumPastEntropy`, `wfCumResEntropy`, `normWfCumPastEntropy`, `meanRemainingPastScore`, `dynamicWfCumPastEntropy`, `wfCumPastEntropyGenFun`, `hasDerivAt_wfCumPastEntropyGenFun_one`, `wfCumPastEntropy_nonneg`, `wfCumPastEntropy_dirac`, `wfCumPastEntropy_nonadditive`, `tendsto_wfCumPastEntropy_nhdsGT_zero_finite`, `tendsto_wfCumPastEntropy_nhdsGT_zero_linear_finite`, `tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_of_div`, `tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_infinite`, `tendsto_wfCumPastEntropy_nhdsGT_zero_infinite_erratum_counterexample`, `wfCumPastEntropy_symm_eq`, `wfCumPastEntropy_affine`, `wfCumPastEntropy_affine_finite`, `wfCumPastEntropy_affine_fixed_horizon_erratum_counterexample`, `wfCumPastEntropy_eq_expectation_score`, `tendsto_normWfCumPastEntropy_nhdsGT_zero`, `tendsto_normWfCumPastEntropy_one`, `dynamicWfCumPastEntropy_eq_cond` |
| [`Examples.lean`](Papers/arxiv_2106_10312/Examples.lean) | Example 2.1; Tables 1 & 2 (Power and Fréchet distributions); Section 2.1 counterexample | `example2_1_fracCumPastEntropy_eq`, `example2_1_linear_weight`, `example2_1_quadratic_weight`, `powerMeasure`, `frechetMeasure`, `table1_power_linear`, `table1_power_quadratic`, `table1_frechet_linear`, `table1_frechet_quadratic`, `table2_power_linear_repaired`, `table2_power_quadratic_repaired`, `table2_power_erratum_counterexample`, `table2_frechet_linear_repaired`, `table2_frechet_quadratic_repaired`, `table2_frechet_erratum_counterexample`, `stochOrderLe_not_implies_wfCumPastEntropy_le` |
| [`Orderings.lean`](Papers/arxiv_2106_10312/Orderings.lean) | Section 2.1 Eq. (2.19) (DCX display), Propositions 2.3, 2.4, 2.5 | `eq2_17_decreasingConvexOrder_score`, `eq2_17_dcx_erratum_counterexample`, `prop2_3_star_dispersiveLe`, `prop2_3_star_dispersiveLe_bounded`, `prop2_3_star_erratum_counterexample`, `prop2_4_hazardRateLe_isDFR_left`, `prop2_4_hazardRateLe_isDFR_right`, `derivMeanRemainingPastScore`, `stochOrderDiffDensity`, `prop2_5_probabilistic_mean_value` |
| [`Bounds.lean`](Papers/arxiv_2106_10312/Bounds.lean) | Section 2.2 Propositions 2.6, 2.7, 2.8, 2.9(i)–(iii), 2.10 | `prop2_4_star_indep_logConcave_sum`, `prop2_4_star_fixed_horizon_erratum_counterexample`, `prop2_6_rpow_weight_ge_one`, `prop2_6_rpow_weight_le_one`, `prop2_7_antitone_lower`, `prop2_7_monotone_upper`, `prop2_8_i_one_sub_cdf_lower`, `shannonLogNormConst`, `shannonLogNormConst_eq_quantile`, `prop2_8_ii_repaired`, `prop2_8_ii_erratum_counterexample`, `prop2_8_iii_jensen_mean_lower`, `prop2_9_prh_ge_one`, `prop2_9_prh_le_one` |
| [`FractionalAndReversedHazard.lean`](Papers/arxiv_2106_10312/FractionalAndReversedHazard.lean) | Section 2.3 Eqs. (2.30)–(2.32); Section 2.4 Eqs. (2.33)–(2.43), Propositions 2.11 & 2.12, Example 2.2 | `leftRiemannLiouvilleIntegral`, `weightedRiemannLiouvilleIntegral_eq_integral`, `tendsto_weightedRiemannLiouvilleIntegral_wfCumPastEntropy`, `eq2_17_gamma_typo_counterexample`, `IsProportionalReversedHazard`, `prh_reversedHazardRate_eq`, `prhExp1`, `prhExp2`, `prop2_3_prh_wfCumPastEntropy`, `example2_2_prh_power`, `eq2_26_prh_weight_shift_repaired`, `eq2_26_prh_weight_shift_erratum_counterexample`, `eq2_27_prh_recurrence_one`, `prop2_4_prh_recurrence_nat`, `prop2_3_prh_witness_power` |
| [`EmpiricalSpacings.lean`](Papers/arxiv_2106_10312/EmpiricalSpacings.lean) | Section 3 Beta and exponential spacing laws and moment expansions | `hasLaw_uniformSpacing_betaMeasure`, `integral_uniformSpacing`, `variance_uniformSpacing`, `covariance_uniformSpacing`, `iIndepFun_expSpacing_and_hasLaw`, `integral_const_mul_sum_mul`, `variance_const_mul_sum_mul`, `uniformSpacing_transformed_moments` |
| [`Empirical.lean`](Papers/arxiv_2106_10312/Empirical.lean) | Section 3 Eqs. (3.1)–(3.9); Theorem 3.1; Examples 3.1, 3.2, 3.3 | `empiricalWfCumPastEntropy`, `eq3_1_empiricalCdf_piecewise`, `eq3_2_empiricalWfCumPastEntropy_sum`, `eq3_2_empiricalWfCumPastEntropy_linear`, `eq3_2_empiricalWfCumPastEntropy_pdf`, `theorem_3_1_strong_consistency_bounded`, `theorem_3_1_strong_consistency_infinite`, `example3_1_power2_mean`, `example3_1_power2_variance_repaired`, `example3_1_variance_erratum_counterexample`, `weibull2Measure`, `example3_2_weibull_mean`, `example3_2_weibull_variance`, `example3_3_ae_expansion`, `example3_3_general_pdf_mean`, `example3_3_general_pdf_variance_repaired`, `example3_3_variance_erratum_counterexample` |
| [`AsymptoticsWeibull.lean`](Papers/arxiv_2106_10312/AsymptoticsWeibull.lean) | Section 3 Example 3.2 & Theorem 3.2 (`1 / 2 ≤ γ` CLT and `0 < γ < 1 / 2` counterexample) | `weibullSpacingCoef`, `weibullEmpiricalMean`, `weibullEmpiricalVar`, `weibullPDFReal_two_inv_sqrt_eq`, `theorem_3_2_lyapunov_ratio_fails_lt_half`, `theorem_3_2_weibull_clt`, `theorem_3_2_weibull_clt_false_lt_half`, `theorem_3_2_weibull_clt_counterexample`, `theorem_3_2_weibull_mean_eq`, `theorem_3_2_weibull_var_eq`, `theorem_3_2_weibull_clt_empirical` |
| [`Asymptotics.lean`](Papers/arxiv_2106_10312/Asymptotics.lean) | Section 3 Example 3.3 moments & Theorem 3.3 (general continuous-CDF CLT) | `generalPdfEmpiricalMean`, `generalPdfEmpiricalVar`, `theorem_3_3_general_pdf_mean_eq`, `theorem_3_3_general_pdf_var_eq`, `theorem_3_3_general_pdf_clt`, `theorem_3_3_general_pdf_clt_empirical` |

## Formalization Notes

During the formalization of `arXiv:2106.10312v2` (`manuscript.tex`), several formulas and claims required repair or refutation under the paper's standing assumptions, and several finite-horizon statements required clarifying how the support upper bound $s$ is parameterized in Lean. Each item below is accompanied by compiling standard-Lean-axioms theorems and witnesses on genuine probability distributions.

### Note 1: Extra $\Gamma(\gamma + 1)$ Denominators in Table 2 (Power and Fréchet Distributions)

- **Source location**: `manuscript.tex:296-316` (`arXiv:2106.10312v2`, Table 2, rows `305` and `307` for $NCPE_\gamma^{\psi(x)=x}(X)$ and $NCPE_\gamma^{\psi(x)=x^2}(X)$).
- **Detail**: Because $\Gamma(1 + 1) = \Gamma(2) = 1$, $(CPE^\psi(X))^\gamma$ contributes no $\Gamma(2)^\gamma$ factor in the denominator of $NCPE_\gamma^\psi(X) = CPE_\gamma^\psi(X) / (CPE^\psi(X))^\gamma$, whereas Table 2 retains an extra $\Gamma(\gamma + 1)$ factor in both rows:
  1. For the Power distribution $K(x) = (x / b)^c$ on $(0, b)$ ($b > 0, c > 0$), `manuscript.tex:305` prints $\frac{(c + 2)^{\gamma - 1}}{\Gamma(\gamma + 1) b^{2(\gamma - 1)}}$ and $\frac{(c + 3)^{\gamma - 1}}{\Gamma(\gamma + 1) b^{3(\gamma - 1)}}$, whereas the exact values are $\frac{(c + 2)^{\gamma - 1}}{b^{2(\gamma - 1)}}$ and $\frac{(c + 3)^{\gamma - 1}}{b^{3(\gamma - 1)}}$.
  2. For the Fréchet distribution $K(x) = \exp(-b x^{-c})$ on $(0, \infty)$ ($b > 0, c > 0$), `manuscript.tex:307` prints $\frac{1}{(\Gamma(\gamma + 1))^2} \frac{c^{\gamma - 1}}{b^{\frac{m+1}{c}(\gamma - 1)}} \frac{\Gamma(\gamma - \frac{m+1}{c})}{(\Gamma(1 - \frac{m+1}{c}))^\gamma}$ for $m \in \{1, 2\}$, whereas only a single factor $(\Gamma(\gamma + 1))^{-1}$ appears in front.
- **Formalized counterexamples and repairs** ([`Examples.lean`](Papers/arxiv_2106_10312/Examples.lean)):
  - Counterexamples: `Papers.arxiv_2106_10312.table2_power_erratum_counterexample` (`b = 1, c = 1, γ = 2`, where $NCPE_2^x(X) = 3 \neq 3 / \Gamma(3) = 3/2$) and `Papers.arxiv_2106_10312.table2_frechet_erratum_counterexample` (`b = 1, c = 4, γ = 2`, where the prefactor is $1 / \Gamma(3) = 1/2 \neq 1 / \Gamma(3)^2 = 1/4$).
  - Repaired theorems: `Papers.arxiv_2106_10312.table2_power_linear_repaired`, `Papers.arxiv_2106_10312.table2_power_quadratic_repaired`, `Papers.arxiv_2106_10312.table2_frechet_linear_repaired`, and `Papers.arxiv_2106_10312.table2_frechet_quadratic_repaired`.

### Note 2: General-Weight Infinite-Horizon Limit as $\gamma \to 0^+$

- **Source location**: `manuscript.tex:148, 160` (`arXiv:2106.10312v2`, Section 2, Eqs. (2.4)–(2.5), $\gamma \to 0^+$ limit for $s = +\infty$).
- **Detail**: Eq. (2.4) (`manuscript.tex:148`) states for general nonnegative weights $\psi$ on $(0, \infty)$ that $\lim_{\gamma \to 0^+} CPE_\gamma^\psi(X) = +\infty$. This divergence requires $\int_0^\infty \psi(x) K(x)\,dx = \infty$ (which holds automatically for $\psi(x) = x$ in Eq. (2.5), `manuscript.tex:160`, whenever $K(x) < 1$ on $(0, \infty)$, but fails for integrable weights such as $\psi(x) = e^{-x}$).
- **Formalized counterexample and repairs** ([`Basic.lean`](Papers/arxiv_2106_10312/Basic.lean)):
  - Counterexample: `Papers.arxiv_2106_10312.tendsto_wfCumPastEntropy_nhdsGT_zero_infinite_erratum_counterexample` for $X \sim \mathrm{Exp}(1)$ and $\psi(x) = e^{-x} > 0$, where $\lim_{\gamma \to 0^+} CPE_\gamma^\psi(X) = 1/2 < \infty$.
  - Repaired theorems: `Papers.arxiv_2106_10312.tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_of_div` (divergent $\int_{(0,\infty)} \psi(x) K(x)\,dx = \infty$) and `Papers.arxiv_2106_10312.tendsto_lintegral_wfCumPastEntropy_nhdsGT_zero_infinite` ($\psi(x) = x$).

### Note 3: Support-Horizon Parameterization Under Affine Transformations (Proposition 2.1)

- **Source location**: `manuscript.tex:126, 212-220, 244-248` (`arXiv:2106.10312v2`, Proposition 2.1, Eqs. (2.11)–(2.12)).
- **Detail**: In `manuscript.tex:126`, $s$ denotes each random variable's own support upper bound $(0, s)$ rather than an external fixed truncation cutoff. Accordingly, for $Y = aX + b$ ($a > 0, b \ge 0$), if $X$ has support $(0, s)$, then $Y$ has transformed support $(b, as + b) \subseteq (0, as + b)$, and Eqs. (2.11)–(2.12) hold faithfully both on $(0, \infty)$ ($s = \top$) and with the transformed upper support bound $as + b$ on the left-hand side. In Lean's API, where `wfCumPastEntropy μ ψ γ s` takes an explicit horizon parameter $s$, passing the same finite truncation cutoff $s$ to both $Y$ and $X$ does not preserve equality when $b > 0$ or $a \neq 1$ because mass shifts across $s$; this is an API-parameterization caveat rather than a source error.
- **Formalized theorems and fixed-truncation witness** ([`Basic.lean`](Papers/arxiv_2106_10312/Basic.lean)):
  - Faithfully formalized affine identities: `Papers.arxiv_2106_10312.wfCumPastEntropy_affine_finite` and `Papers.arxiv_2106_10312.wfCumPastEntropy_affine_linear_finite` (horizon $as + b$), together with `Papers.arxiv_2106_10312.wfCumPastEntropy_affine` and `Papers.arxiv_2106_10312.wfCumPastEntropy_affine_linear` on $(0, \infty)$.
  - Fixed-truncation API caveat witness: `Papers.arxiv_2106_10312.wfCumPastEntropy_affine_fixed_horizon_erratum_counterexample` for $X \sim \mathrm{Unif}(0, 1)$, $a = 1$, $b = 1$, $\psi(x) = 1$, $\gamma = 1$, and fixed cutoff $s = 1$, where $CPE_1^1(X + 1; 1) = 0 < 1/4 = 1 \cdot CPE_1^1(X; 1)$.

### Note 4: Decreasing Convex Order Implication for $CPE_\gamma^\psi$ in Section 2.1 (Eq. (2.19))

- **Source location**: `manuscript.tex:327-330` (`arXiv:2106.10312v2`, Eq. (2.19) in Section 2.1).
- **Detail**: For a decreasing nonnegative weight $\psi$, Eq. (2.19) (`manuscript.tex:329`) writes
  $$X_1 \le_{dcx} X_2 \implies E[\tau_\gamma^\psi(X_1)] \le E[\tau_\gamma^\psi(X_2)] \implies CPE_\gamma^\psi(X_1) \le CPE_\gamma^\psi(X_2).$$
  The function $\tau_{1,\gamma}^\psi(u) = \frac{1}{\Gamma(\gamma+1)} \int_u^s \psi(x)(-\ln K_1(x))^\gamma\,dx$ from Eq. (2.16) depends on the distribution function $K_1$ of $X_1$, so while Proposition 2.2 gives $CPE_\gamma^\psi(X_1) = E[\tau_{1,\gamma}^\psi(X_1)] \le E[\tau_{1,\gamma}^\psi(X_2)]$, the right-hand expectation $E[\tau_{1,\gamma}^\psi(X_2)]$ does not equal $CPE_\gamma^\psi(X_2) = E[\tau_{2,\gamma}^\psi(X_2)]$.
- **Formalized counterexample and repair** ([`Orderings.lean`](Papers/arxiv_2106_10312/Orderings.lean)):
  - Counterexample: `Papers.arxiv_2106_10312.eq2_17_dcx_erratum_counterexample` for $X_1 \sim \mathrm{Unif}(1, 5)$, $X_2 \sim \mathrm{Unif}(0, 1)$, strictly decreasing positive weight $\psi(x) = 1 + e^{-x}$, $\gamma = 1$, and $s = 6$, where $X_2 \le_{st} X_1$ yields $X_1 \le_{dcx} X_2$, yet $CPE_1^\psi(X_2) \le 1/2 < 1 \le CPE_1^\psi(X_1)$.
  - Valid first inequality: `Papers.arxiv_2106_10312.eq2_17_decreasingConvexOrder_score` ($CPE_\gamma^\psi(X_1) \le E[\tau_{1,\gamma}^\psi(X_2)]$).

### Note 5: Common Left-Support Guard in Proposition 2.3 and Support-Horizon Parameterization in Propositions 2.3 and 2.6

- **Source location**: `manuscript.tex:126, 335-352` (Proposition 2.3) and `manuscript.tex:401-409` (Proposition 2.6) in `arXiv:2106.10312v2`.
- **Detail**:
  1. *Common left-support hypothesis in Proposition 2.3 (source repair)*: On $[0, \infty)$, dispersive order $X_1 \le_{disp} X_2$ implies usual stochastic order $X_1 \le_{st} X_2$ only under a common left-endpoint condition (e.g., $\forall x > 0, K_1(x) > 0$). Without this hypothesis, shifting $X_1$ to the right preserves $\le_{disp}$ while violating both $\le_{st}$ and the monotone-weight $CPE_\gamma^\psi$ inequality (`manuscript.tex:338, 351`).
  2. *Support-horizon parameterization in Propositions 2.3 and 2.6 (API caveat, not a source erratum)*: As in Note 3, $s$ in `manuscript.tex:126` denotes each random variable's own support upper bound rather than an external fixed truncation cutoff. Consequently, Proposition 2.3 and Proposition 2.6 hold faithfully over each variable's full support (represented in Lean by `s = ⊤`, or by a common upper bound containing the support of $X_2$ in `prop2_3_star_dispersiveLe_bounded`). Passing an arbitrary smaller fixed truncation cutoff $s$ to `wfCumPastEntropy` fails when $X_2$ (or $X_1 + X_2$) places mass above $s$; the fixed-$s$ witnesses below document this Lean API parameterization caveat rather than a source error.
- **Formalized theorems and witnesses** ([`Orderings.lean`](Papers/arxiv_2106_10312/Orderings.lean), [`Bounds.lean`](Papers/arxiv_2106_10312/Bounds.lean)):
  - Counterexample to Proposition 2.3 without left-support positivity (plus fixed-truncation API witness): `Papers.arxiv_2106_10312.prop2_3_star_erratum_counterexample` (`Unif(10, 11) ≤_disp Unif(0, 2)` violating `≤_st` with $4/9 < 47/18$, alongside the fixed-truncation API witness `Unif(0, 1) ≤_disp Unif(0, 100)` at $s = 1$ with $\le 11/400 < 1/4$).
  - Fixed-truncation API caveat witness for Proposition 2.6: `Papers.arxiv_2106_10312.prop2_4_star_fixed_horizon_erratum_counterexample` (independent $\mathrm{Unif}(0, 1)$ variables truncated at $s = 1$ with $\psi \equiv 1, \gamma = 1$, where $CPE_1^1(X_1 + X_2; 1) = \ln 2 / 6 + 1/9 < 1/4 = CPE_1^1(X_1; 1)$).
  - Proved theorems: `Papers.arxiv_2106_10312.prop2_3_star_dispersiveLe` (with `∀ x > 0, 0 < cdf μ x` on `(0, ∞)`), `Papers.arxiv_2106_10312.prop2_3_star_dispersiveLe_bounded` (`ν (Ioi b) = 0`), and `Papers.arxiv_2106_10312.prop2_4_star_indep_logConcave_sum` (on `(0, ∞)`).

### Note 6: Missing $(\Gamma(\gamma + 1))^{-1}$ Factor in Proposition 2.9(ii)

- **Source location**: `manuscript.tex:450-457`, part (ii) at `manuscript.tex:454` (`arXiv:2106.10312v2`, Proposition 2.9(ii); Lean identifiers `prop2_8_ii_*` mirror the numbering before accounting for the out-of-order log-concave sum proposition compiling as Proposition 2.6).
- **Detail**: Proposition 2.9(ii) states $CPE_\gamma^\psi(X) \ge D(\gamma) e^{H(X)}$, where $H(X) = -\int_0^s k(x) \ln k(x)\,dx$ and $D(\gamma) = \exp\bigl(\int_0^s k(x) \ln[\psi(x) K(x) (-\ln K(x))^\gamma]\,dx\bigr)$. Applying Jensen's inequality to the exponential function against $k(x)\,dx$ gives $\int_0^s \psi(x) K(x) (-\ln K(x))^\gamma\,dx \ge D(\gamma) e^{H(X)}$, so the true lower bound is $\frac{D(\gamma)}{\Gamma(\gamma + 1)} e^{H(X)}$.
- **Formalized counterexample and repair** ([`Bounds.lean`](Papers/arxiv_2106_10312/Bounds.lean)):
  - Counterexample: `Papers.arxiv_2106_10312.prop2_8_ii_erratum_counterexample` for $X \sim \mathrm{Unif}(0, 1)$, $\psi(x) = 1$, $\gamma = 3$, $s = 1$, where $CPE_3^1(X) = 1/16 < e^{-1 - 3\gamma_{\mathrm{Euler}}} = D(3) e^{H(X)}$.
  - Repaired theorem: `Papers.arxiv_2106_10312.prop2_8_ii_repaired`.

### Note 7: Denominator $\Gamma(\gamma)$ in Intermediate Fractional-Integral Display (Eq. (2.32))

- **Source location**: `manuscript.tex:497` (`arXiv:2106.10312v2`, intermediate expression in Eq. (2.32)).
- **Detail**: Expanding $J_{a^+; \ln K}^{\gamma+1}(\psi K^2 / k)(t)$ defined via $(\Gamma(\gamma + 1))^{-1}$ in Eq. (2.31) (`manuscript.tex:491`), the intermediate expression on `manuscript.tex:497` prints $\frac{1}{\Gamma(\gamma)}$ in front of the integral before arriving at $CPE_\gamma^\psi(X)$ on `manuscript.tex:498`. The correct prefactor matching Eq. (2.31) and the limit is $\frac{1}{\Gamma(\gamma + 1)}$.
- **Formalized counterexample and repair** ([`FractionalAndReversedHazard.lean`](Papers/arxiv_2106_10312/FractionalAndReversedHazard.lean)):
  - Counterexample: `Papers.arxiv_2106_10312.eq2_17_gamma_typo_counterexample` at $X \sim \mathrm{Unif}(0, 1)$, $\psi \equiv 1$, $k \equiv 1$, $\gamma = 2$, $a = 1/4$, $t = 1$, where $(\Gamma(3))^{-1} = 1/2 \neq 1 = (\Gamma(2))^{-1}$.
  - Repaired theorems: `Papers.arxiv_2106_10312.weightedRiemannLiouvilleIntegral_eq_integral` and `Papers.arxiv_2106_10312.tendsto_weightedRiemannLiouvilleIntegral_wfCumPastEntropy`.

### Note 8: Shifted Fractional Order in Eq. (2.41) (Proportional Reversed Hazards Representation)

- **Source location**: `manuscript.tex:557` (`arXiv:2106.10312v2`, Eq. (2.41)).
- **Detail**: Under $K_2(x) = [K_1(x)]^\eta$, Eq. (2.41) prints $+ \eta \gamma^{-1} CPE_{\gamma + 1}^{\psi_2}(X_2)$, whereas expanding $\mathcal{E}_2^\eta(\gamma)$ using $k_2(x) = \eta \lambda_1(x) K_2(x)$ yields $+\eta \, CPE_{\gamma - 1}^{\psi_2}(X_2)$ for $\gamma > 1$.
- **Formalized counterexample and repair** ([`FractionalAndReversedHazard.lean`](Papers/arxiv_2106_10312/FractionalAndReversedHazard.lean)):
  - Counterexample: `Papers.arxiv_2106_10312.eq2_26_prh_weight_shift_erratum_counterexample` for $X_1 = X_2 \sim \mathrm{Unif}(0, 1)$, $\eta = 1$, $\gamma = 2$, and $\psi(x) = x$, where $CPE_2^x(X_2) = 1/27$, whereas the printed right-hand side evaluates to $-11/162 < 0$.
  - Repaired theorem: `Papers.arxiv_2106_10312.eq2_26_prh_weight_shift_repaired`.

### Note 9: Omitted Off-Diagonal Spacing Covariances in Examples 3.1 and 3.3

- **Source location**: `manuscript.tex:683` (Eq. (3.5) in Example 3.1) and `manuscript.tex:737` (Eq. (3.9) in Example 3.3) in `arXiv:2106.10312v2`.
- **Detail**: Consecutive $\mathrm{Unif}(0, 1)$ spacings $D_l = U_{(l)} - U_{(l-1)}$ ($1 \le l \le n - 1$) are exchangeable $\mathrm{Beta}(1, n)$ variables with nonzero negative covariance $\mathrm{Cov}(D_{l_1}, D_{l_2}) = -\frac{1}{(n + 1)^2 (n + 2)}$ ($l_1 \neq l_2$). Both Eq. (3.5) and Eq. (3.9) sum only the diagonal variance terms and omit the off-diagonal covariance sum.
- **Formalized counterexamples and repairs** ([`EmpiricalSpacings.lean`](Papers/arxiv_2106_10312/EmpiricalSpacings.lean), [`Empirical.lean`](Papers/arxiv_2106_10312/Empirical.lean)):
  - Counterexamples: `Papers.arxiv_2106_10312.example3_1_variance_erratum_counterexample` and `Papers.arxiv_2106_10312.example3_3_variance_erratum_counterexample` at $n = 3, \gamma = 1$.
  - Repaired theorems: `Papers.arxiv_2106_10312.example3_1_power2_variance_repaired` and `Papers.arxiv_2106_10312.example3_3_general_pdf_variance_repaired` (via `Papers.arxiv_2106_10312.covariance_uniformSpacing`).

### Note 10: Fractional-Order Threshold $\gamma \ge 1/2$ and CLT Failure for $0 < \gamma < 1/2$ in Theorem 3.2

- **Source location**: `manuscript.tex:742-748` (`arXiv:2106.10312v2`, Theorem 3.2).
- **Detail**: Theorem 3.2 asserts asymptotic normality of the standardized empirical estimator for $k(x) = 2\lambda x e^{-\lambda x^2}$ and $\psi(x) = x$ for all $\gamma > 0$. By Rényi's spacing representation, the normalized statistic equals $\sum_{k=1}^{N-1} w_{N, k}(E_k - 1)$ with independent $E_k \sim \mathrm{Exp}(1)$ and $\sum_k w_{N,k}^2 = 1$, where the top spacing ($l = N - 1$, $k = 1$) satisfies $a_{N, N-1} \asymp N^{-\gamma}$ while $\sum_{l=1}^{N-1} a_{N,l}^2$ behaves as $\asymp N^{-1}$ ($\gamma > 1/2$), $\asymp \frac{\ln N}{N}$ ($\gamma = 1/2$), and $\asymp N^{-2\gamma}$ ($0 < \gamma < 1/2$). Consequently:
  - For $1/2 \le \gamma$ (including the critical boundary $\gamma = 1/2$, where the Lyapunov third-moment ratio is $O((\ln N)^{-3/2}) \to 0$), Lyapunov's condition holds and the standardized estimator converges in distribution to $\mathcal{N}(0, 1)$.
  - For $0 < \gamma < 1/2$, the single top spacing contributes at least a fixed positive fraction $c > 0$ of the total variance for all $N$, so the characteristic function modulus at $t = 1$ satisfies $\lvert \varphi_N(1) \rvert^2 \ge e^{c - 1} / (1 + c) > e^{-1} = \lvert \varphi_{\mathcal{N}(0,1)}(1) \rvert^2$ uniformly in $N$, refuting convergence in distribution to $\mathcal{N}(0, 1)$.
- **Formalized counterexamples and repairs** ([`AsymptoticsWeibull.lean`](Papers/arxiv_2106_10312/AsymptoticsWeibull.lean)):
  - Disproof for $0 < \gamma < 1/2$: `Papers.arxiv_2106_10312.theorem_3_2_lyapunov_ratio_fails_lt_half`, `Papers.arxiv_2106_10312.theorem_3_2_weibull_clt_false_lt_half`, and the explicit `Measure.infinitePi` witness `Papers.arxiv_2106_10312.theorem_3_2_weibull_clt_counterexample` ($\lambda = 1, \gamma = 1/4$).
  - Asymptotic normality on the full closed range $1/2 \le \gamma$: `Papers.arxiv_2106_10312.theorem_3_2_weibull_clt`.

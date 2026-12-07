# Formalization of *Normal Tempered Stable Processes and the Pricing of Energy Derivatives* (`arXiv:2105.03071v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Piergiacomo Sabino's paper *Normal Tempered Stable Processes and the Pricing of Energy Derivatives* (`arXiv:2105.03071v1`).

## Source & Attribution

- **Title**: *Normal Tempered Stable Processes and the Pricing of Energy Derivatives*
- **Author(s)**: Piergiacomo Sabino
- **Copyright**: Copyright © 2021 Piergiacomo Sabino (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.03071 (`arXiv:2105.03071v1`); arXiv q-fin.CP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Formalized Scope**: All mathematical definitions, analytical formulas, stochastic process constructions, simulation recursions, asymptotics, cumulants, and derivative pricing identities across Sections 2–4 of `Sabino_NCTS.tex` (`arXiv:2105.03071v1`) are formalized in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability and special-function carriers.
- **Outside Scope**: Empirical Python/R Monte Carlo simulation studies, calibrated market parameters, numerical tables (`Tables/*.tex`), and empirical sample/calibration plots (`Figures/*`) in Sections 3.2 and 4.1–4.4, together with the informal concluding remarks in Section 5, are empirical/computational commentary rather than mathematical theorems and are not formalized.

## Module Map

1. `Papers/arxiv_2105_03071.lean` — Root module re-exporting the 16 leaf modules below.
2. `Papers/arxiv_2105_03071/MixturesAndNTS.lean` — Section 2.1–2.2: normal variance-mean mixtures (`normalVarianceMeanMix`, `condDistrib_normalVarianceMeanMix`, `normalVarianceMeanMixPDF`, characteristic function, non-vacuity witness) and subordinated Brownian motion (`subordinatedBrownianMotion`, Lévy property, càdlàg paths).
3. `Papers/arxiv_2105_03071/NTSProcess.lean` — Section 2.2: unit-mean variance-$\nu$ classical tempered stable subordinators (`ntsSubordinatorMeasure`, Laplace exponent, mean $1$, variance $\nu$, IG specialization) and NTS processes (`ntsProcess`, characteristic exponent, NIG specialization).
4. `Papers/arxiv_2105_03071/OrnsteinUhlenbeckPathwise.lean` — Section 2.3: pathwise Lévy-driven OU stochastic convolution (`ouIntegralProcess`, `ouProcess`), integral SDE equivalence and uniqueness, càdlàg regularity, and Riemann-sum path approximations.
5. `Papers/arxiv_2105_03071/OrnsteinUhlenbeckCharFun.lean` — Section 2.3: measurability, stationary OU increments, state-innovation independence, and the Lévy-driven OU characteristic-function identity (`charFun_ouIntegralProcess`, `charFun_ouProcess_of_indep`).
6. `Papers/arxiv_2105_03071/OrnsteinUhlenbeck.lean` — Section 2.3: self-decomposability (`isSelfDecomposable_iff_exists_indep`), stationary invariant OU law equivalence, infinite divisibility (`isInfinitelyDivisible_ouIntegralProcess`), Gaussian/Poisson witnesses, and independent-increments counterexample.
7. `Papers/arxiv_2105_03071/SymmetricOUNTSProcess.lean` — Section 3: four-parameter SNTS parametrization (`sntsCharExp`, `sntsProcess`), OU-SNTS convolution and process (`ouSNTSIntegral`, `ouSNTSProcess`), variance-mixture subordination identity (`charFun_ouSNTSIntegral_eq_laplace_subordinator_ou`), and subordinator/OU MGFs.
8. `Papers/arxiv_2105_03071/SymmetricOUNTSMoments.lean` — Exponential integrability, moment generating function, and cumulant generating function API for general `ntsProcess` and `ouSNTSIntegral`.
9. `Papers/arxiv_2105_03071/SymmetricOUNTSDecomposition.lean` — Section 3 (Proposition 3.1 & Remark 1): gamma-mixture jump density, compound Poisson jump law, exact three-term OU-SNTS decomposition (`charFun_ouSNTSProcess_eq_decomp`), joint independence witness, and single-Gaussian representation $Z_Y(t) \stackrel{d}{=} \sigma X \sqrt{M_1 + M_2}$.
10. `Papers/arxiv_2105_03071/SymmetricOUNTSSimulation.lean` — Section 3.1 (Algorithm 1): exact Markov grid skeleton recursion (`ouSNTSSimStep`, `ouSNTSSkeleton`), multi-step joint innovation independence (`iIndepFun_ouSNTS_step_innovations`), full path-level distributional identity (`identDistrib_ouSNTSProcess_eq_ouSNTSSkeleton`), and unshifted-recursion counterexample.
11. `Papers/arxiv_2105_03071/SymmetricOUNTSApproximations.lean` — Section 3.1–3.2 asymptotics: small-step jump intensity asymptotic $\Lambda_\omega / \Delta t^2 \to c \Gamma(1 - \alpha) b \beta^\alpha$, zero-jump asymptotics, and Approximation 1/2 small-step consistency versus finite-step bias.
12. `Papers/arxiv_2105_03071/SymmetricOUNTSCharFun.lean` — Section 3 (Proposition 3.2, Remark 2, Corollary 3.3) & Section 4.1: closed-form hypergeometric representations of $J$ and $\tilde{J}$, Remark 2 Euler transformation, Pfaff evaluation, and elementary logarithmic evaluation at $\alpha = 1/2$.
13. `Papers/arxiv_2105_03071/SymmetricOUNTSCumulants.lean` — Section 3.2: symmetric NTS Lévy density via modified Bessel $K_{\alpha + 1/2}$, all odd and even SNTS cumulants via Mellin moments, NIG specialization, and OU-SNTS cumulant formulas.
14. `Papers/arxiv_2105_03071/SpotAndCallOptions.lean` — Sections 4.1–4.3: one-factor spot model, Hambly et al. risk-neutral forward condition, closed-form drift $h(t)$, daily call-option strip, two-factor spot and month-ahead forward dynamics, AR(1) calibration spread recursion, and arithmetic Asian call bounds.
15. `Papers/arxiv_2105_03071/SwingOptions.lean` — Section 4.4: Bellman dynamic programming recursion (`swingValue`), monotonicity in rights, full-swing `120-120` collapse to a call strip, one-factor OU-SNTS Markov transition instantiation, and un-decremented recursion counterexample.
16. `Papers/arxiv_2105_03071/SwingOptionsTwoFactor.lean` — Section 4.4: two-factor `(N₁, N₂)` NTS and NIG Markov transition kernels (`twoFactorNTSStepLaw`), transition-law consistency (`hasLaw_twoFactorNTS_transition`), Lyapunov integrability, monotonicity, and full-swing `120-120` collapse.
17. `Papers/arxiv_2105_03071/ForwardAndNOAModels.lean` — Section 4.5: Kiesel–Lévy Samuelson exponential forward factor and two-time martingale step, delivery-averaged swap weights $\Gamma_1, \Gamma_2$, exponential swap martingale step, and Piccirilli–Sassi–Varga NOA swap martingale identity and closed-form characteristic function.

## Formalization Notes

All references below are to the compiled LaTeX source `Sabino_NCTS.tex` of `arXiv:2105.03071v1`. Each source discrepancy identified under the paper's standing assumptions is repaired in the main statements and accompanied by a compiling standard-Lean-axioms counterexample inside `Papers.arxiv_2105_03071`.

1. **Omitted mixing density in normal variance-mean mixture PDF (`Sabino_NCTS.tex:318-320`, Eq. (2), `arXiv:2105.03071v1`)**:
   - The printed density omits the mixing density factor $f_V(v)$ inside the integral over $(0, \infty)$. Without $f_V(v)$, `unweightedNormalMixIntegrand 0 0 1 0` equals $v \mapsto (2\pi v)^{-1/2}$, which is not integrable on $(0, \infty)$ (`Papers.arxiv_2105_03071.not_integrableOn_unweightedNormalMixIntegrand`) and differs from the true density (`Papers.arxiv_2105_03071.integral_unweightedNormalMixIntegrand_ne_normalVarianceMeanMixPDF`).
   - Repaired in `Papers.arxiv_2105_03071.normalVarianceMeanMixPDF` and `Papers.arxiv_2105_03071.map_normalVarianceMeanMix_eq_withDensity`.

2. **Omitted integration variable in unit-mean CTS subordinator Lévy density (`Sabino_NCTS.tex:350`, Eq. (6), `arXiv:2105.03071v1`)**:
   - The printed formula writes $e^{-(1-\alpha)/\nu}$ instead of $e^{-(1-\alpha)x/\nu}$. Without $x$ in the exponent, $\int_0^\infty x \ell_L(x)\,dx$ diverges for all $0 < \alpha < 1$ and $\nu > 0$ (`Papers.arxiv_2105_03071.not_integrableOn_mul_unscaledNtsSubordinatorDensity`), contradicting $\mathbb{E}[L(1)] = 1$.
   - Repaired in `Papers.arxiv_2105_03071.ntsSubordinatorDensity`, `Papers.arxiv_2105_03071.ntsSubordinator_mean_eq_one`, and `Papers.arxiv_2105_03071.ntsSubordinator_variance_eq_nu`.

3. **Remark describing $Z_L(\cdot)$ as an additive process (`Sabino_NCTS.tex:384`, Section 2.3, `arXiv:2105.03071v1`)**:
   - Line 384 remarks that the OU stochastic convolution $Z_L(t) = \int_0^t e^{-b(t-s)}\,dL(s)$ is not a Lévy process but rather an additive process. In Sato's terminology, an additive process must have independent increments (`HasIndepIncrements`), whereas $Z_L(t) - Z_L(s) = (e^{-b(t-s)} - 1) Z_L(s) + \int_s^t e^{-b(t-r)}\,dL(r)$ couples $Z_L(t) - Z_L(s)$ to $Z_L(s)$ for $b > 0$.
   - Verified for the unit-Poisson driver by `Papers.arxiv_2105_03071.not_isLevyProcess_ouIntegralProcess_unitPoissonProcess` and `Papers.arxiv_2105_03071.not_hasIndepIncrements_ouIntegralProcess_unitPoissonProcess`; the true Markov/innovation structure is formalized in `Papers.arxiv_2105_03071.ouIntegralProcess_add`, `Papers.arxiv_2105_03071.identDistrib_ouIncrement`, and `Papers.arxiv_2105_03071.indepFun_ouProcess_ouIncrement`.

4. **Omitted volatility factor $\sigma$ in Remark 1 and Algorithm 1 (`Sabino_NCTS.tex:595`, Remark 1 / Eq. (23), and `Sabino_NCTS.tex:693`, Algorithm 1, `arXiv:2105.03071v1`)**:
   - Remark 1 (Eq. (23)) writes $Z_Y(t) \stackrel{d}{=} X\sqrt{M_1 + M_2}$ and Algorithm 1 line 693 writes $z_m \gets x\sqrt{m_1 + m_2}$, omitting the factor $\sigma$ (Algorithm 1 also prints `1 - \omega_m{\alpha}` on line 685 for `1 - \omega_m^{\alpha}`, loop index `i = 1, \dots, n` on line 690 for `p`, and `a_i` on line 694 for `a_m`). For any $\sigma^2 \ne 1$, the unscaled mixture has a strictly different characteristic function at $u = 1$ (`Papers.arxiv_2105_03071.charFun_unscaled_snts_mix_ne_charFun_ouSNTSIntegral`, `Papers.arxiv_2105_03071.charFun_unscaled_sum_mix_ne_charFun_ouSNTSIntegral`).
   - Repaired as $Z_Y(t) \stackrel{d}{=} \sigma X\sqrt{M_1 + M_2}$ in `Papers.arxiv_2105_03071.charFun_ouSNTSIntegral_eq_scaled_sum_mix` and `Papers.arxiv_2105_03071.map_scaled_sum_mix_eq_map_ouSNTSIntegral`.

5. **Linear $u$ instead of $u^2$ inside the integrand of $J$ (`Sabino_NCTS.tex:609`, Proposition 3.2, Eq. (25), `arXiv:2105.03071v1`)**:
   - Line 609 prints $(z + \frac{\sigma^2}{2}u)^\alpha$ in the integrand while lines 610–611 evaluate with $\frac{\sigma^2 u^2}{2}$. For $u \notin \{0, 1\}$ and $\sigma \ne 0$, the linear-$u$ integral differs strictly from `ouSNTSIntegralJ` (`Papers.arxiv_2105_03071.ouSNTSIntegralJ_linear_ne_quadratic`).
   - Repaired in `Papers.arxiv_2105_03071.ouSNTSIntegralJ` and `Papers.arxiv_2105_03071.charFun_ouSNTSIntegral_eq_integralJ`.

6. **Gauss hypergeometric series convergence domain for $J$ and global Pfaff continuation (`Sabino_NCTS.tex:610-611, 642-645`, Proposition 3.2 / Eq. (25) and Remark 2 / Eq. (28), `arXiv:2105.03071v1`)**:
   - Because Mathlib's `ordinaryHypergeometric` represents ${}_2F_1(a, b; c; z)$ by its Gauss power series (which converges for $|z| < 1$), the direct series identities `Papers.arxiv_2105_03071.ouSNTSIntegralJ_eq_hypergeometric` (Proposition 3.2, Eq. (25)) and `Papers.arxiv_2105_03071.ouSNTSIntegralJ_eq_euler_hypergeometric` (Remark 2, Eq. (28)) require the convergence-radius guard $2\beta_2 < \sigma^2 u^2$ (ensuring $|-2\beta_i/(\sigma^2 u^2)| < 1$ for $0 < \beta_1 \le \beta_2$).
   - The globally valid analytic continuation for all $\sigma \ne 0$ and $u \ne 0$ is proved via Pfaff's transformation in `Papers.arxiv_2105_03071.ouSNTSIntegralJ_eq_pfaff_hypergeometric`, alongside the unrestricted integral formula `Papers.arxiv_2105_03071.charFun_ouSNTSIntegral_eq_integralJ` and elementary $\alpha = 1/2$ closed form `Papers.arxiv_2105_03071.ouSNTSIntegralJ_half_eq_prop32`.

7. **Divergent ${}_2F_1$ arguments and sign mismatch in $\tilde{J}$ (`Sabino_NCTS.tex:659-660`, Corollary 3.3, Eq. (30), `arXiv:2105.03071v1`)**:
   - Lines 659–660 evaluate ${}_2F_1(1, 1; 1 - \alpha; \pm \frac{2\beta_i}{\sigma^2 s^2})$ with opposite signs ($+$ vs $-$), and on the entire non-zero CGF domain $0 < \frac{1}{2}\sigma^2 s^2 < \beta_1 \le \beta_2$ both arguments satisfy $|\pm \frac{2\beta_i}{\sigma^2 s^2}| > 1$, so both hypergeometric series diverge (`Papers.arxiv_2105_03071.not_summable_hypergeometric_iTilde_series`, `Papers.arxiv_2105_03071.not_summable_paper_iTilde_eval`).
   - Repaired by the convergent hypergeometric evaluation with arguments $1 - \frac{\sigma^2 s^2}{2\beta_i} \in (0, 1)$ in `Papers.arxiv_2105_03071.ouSNTSIntegralJTilde_eq_hypergeometric`, matching `Papers.arxiv_2105_03071.cgf_ouSNTSIntegral_eq_jTilde`.

8. **Unshifted innovation in the skeleton recursion (`Sabino_NCTS.tex:672`, Eq. (31), `arXiv:2105.03071v1`)**:
   - Line 672 writes $N(t_m) = a_m N(t_{m-1}) + Z_Y(t_{m-1})$ rather than adding an independent step innovation $Z_m = \int_{t_{m-1}}^{t_m} e^{-b(t_m - s)}\,dY(s) \stackrel{d}{=} Z_Y(t_m - t_{m-1})$. On a uniform grid $0, \Delta t, 2\Delta t$, the literal expression $e^{-b\Delta t} N(\Delta t) + Z_Y(\Delta t)$ has a strictly different characteristic function and law from $N(2\Delta t)$ (`Papers.arxiv_2105_03071.exists_charFun_unshifted_recursion_ne_ouSNTSProcess`, `Papers.arxiv_2105_03071.map_unshifted_recursion_ne_map_ouSNTSProcess`).
   - Repaired using independent `ouIncrement` innovations in `Papers.arxiv_2105_03071.ouSNTSProcess_eq_ouSNTSSkeleton`, `Papers.arxiv_2105_03071.iIndepFun_ouSNTS_step_innovations`, and `Papers.arxiv_2105_03071.identDistrib_ouSNTSProcess_eq_ouSNTSSkeleton`.

9. **Extraneous factor of $1/4$ in the small-step jump intensity asymptotic (`Sabino_NCTS.tex:707`, Section 3.1, `arXiv:2105.03071v1`)**:
   - Line 707 writes $\Lambda_\omega = \frac{c\Gamma(1-\alpha)b\beta^\alpha}{4}\,\Delta t^2 + o(\Delta t^2)$. The exact expansion gives $\lim_{\Delta t \to 0^+} \Lambda_\omega / \Delta t^2 = c\Gamma(1-\alpha)b\beta^\alpha$ without the factor $1/4$ (`Papers.arxiv_2105_03071.tendsto_ouSNTSJumpIntensity_div_sq`, `Papers.arxiv_2105_03071.tendsto_ouSNTSJumpIntensity_div_sq_ne_quarter`).

10. **Sign of $\alpha$ in the exponent of $A(\alpha, \nu, \sigma)$ for even SNTS cumulants (`Sabino_NCTS.tex:742`, Eq. (34), `arXiv:2105.03071v1`)**:
    - Line 742 prints $A(\alpha, \nu, \sigma)^{-2n - \alpha - 1/2}$ instead of $A(\alpha, \nu, \sigma)^{-2n + \alpha - 1/2}$. Whenever $A(\alpha, \nu, \sigma) \ne 1$ — including on Sabino's benchmark parameters $(\sigma, \alpha, \nu) = (0.3, 0.5, 2.5)$ — the printed formula differs strictly from $c_{L_Y, 2n}$ (`Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_even_ne_paper_exponent`, `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_even_ne_paper_exponent_benchmark`).
    - Repaired in `Papers.arxiv_2105_03071.integral_pow_mul_sntsLevyDensity` and `Papers.arxiv_2105_03071.cumulant_ntsProcess_sym_even`.

11. **Missing factor of $2$ in the denominator of the risk-neutral drift $h(t)$ (`Sabino_NCTS.tex:813`, Eq. (37), `arXiv:2105.03071v1`)**:
    - Line 813 prints denominator $\alpha b$ instead of $2\alpha b$ from Eq. (29) (line 653). Under the printed drift `ouSNTSPaperDrift`, $\mathbb{E}[S(t)] \ne F(0, t)$ strictly whenever $F(0, t) > 0$, $t > 0$, $\sigma \ne 0$, and $\frac{1}{2}\sigma^2 < \frac{1-\alpha}{\nu}$ (`Papers.arxiv_2105_03071.expectation_oneFactorSpotPrice_paper_drift_eq`, `Papers.arxiv_2105_03071.expectation_oneFactorSpotPrice_paper_drift_ne_forward`).
    - Repaired in `Papers.arxiv_2105_03071.ouSNTSRiskNeutralDrift` and `Papers.arxiv_2105_03071.expectation_oneFactorSpotPrice_zero_init_eq_forward`.

12. **Un-decremented exercise rights in the swing Bellman recursion (`Sabino_NCTS.tex:952, 954, 957`, Eq. (42), `arXiv:2105.03071v1`)**:
    - Line 952 keeps $n$ instead of decrementing $n \mapsto n - 1$ in the exercise branch (line 954 also writes $n < N$ instead of $1 \le n \le N$, and line 957 overlaps at $n = 0, t = T$). Without decrementing, `swingValueUnDecremented` degenerates to the full call strip (`Papers.arxiv_2105_03071.swingValueUnDecremented_succ_eq_callStripValue`) and strictly exceeds the true swing value on a concrete 2-date OU-SNTS model (`Papers.arxiv_2105_03071.swingValueUnDecremented_gt_swingValue`).
    - Repaired in `Papers.arxiv_2105_03071.swingValue` and `Papers.arxiv_2105_03071.swingValue_castSucc`.

13. **Samuelson forward factor prefactor $e^{-bT}$ instead of $e^{-b(T-t)}$ (`Sabino_NCTS.tex:983`, Section 4.5, `arXiv:2105.03071v1`)**:
    - Line 983 rewrites $\int_0^t e^{-b(T-u)}\,dL_1(u)$ as $e^{-bT} Z_1(t)$ instead of $e^{-b(T-t)} Z_1(t)$. Whenever $b \ne 0$ and $t \ne 0$, the misprinted prefactor differs both pathwise (`Papers.arxiv_2105_03071.samuelsonForwardFactor_ne_paper_factor`) and in characteristic function (`Papers.arxiv_2105_03071.charFun_samuelsonForwardFactor_ne_paper_factor`).
    - Repaired in `Papers.arxiv_2105_03071.samuelsonForwardFactor_eq` and `Papers.arxiv_2105_03071.samuelsonForwardFactor_self`.

14. **NOA first factor evaluated at $\Gamma_1(T, T_1, T_2)$ instead of $\Gamma_1(t, T_1, T_2)$ (`Sabino_NCTS.tex:1013-1015`, Section 4.5, `arXiv:2105.03071v1`)**:
    - Lines 1013–1015 write $X_1(t, T_1, T_2) = \Gamma_1(T, T_1, T_2) Z(t)$ instead of $\Gamma_1(t, T_1, T_2) Z_1(t)$ (line 1004 also prints $\Gamma(T_1, T_2)$ for $\Gamma_2(T_1, T_2)$). For $b > 0$, $0 < t < T$, $T_1 < T_2$, $\gamma_1 \ne 0$, and $\sigma \ne 0$, both the weight and characteristic function differ strictly from the maturity-$T$ evaluation (`Papers.arxiv_2105_03071.noaFirstFactor_ne_maturity_gamma1`).
    - Repaired in `Papers.arxiv_2105_03071.noaFirstFactor_eq_noaGamma1_mul_ouIntegral`, `Papers.arxiv_2105_03071.charFun_noaFirstFactor`, and `Papers.arxiv_2105_03071.charFun_noaSwapPrice_eq_integralJ`.

## Verification

Verified under Lean 4 (`v4.36.0`) via scoped build, linter, module-system, and axiom checks on `Papers.arxiv_2105_03071` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

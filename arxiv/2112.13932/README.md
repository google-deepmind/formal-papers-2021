# Distributionally Robust Bootstrap Optimization (`arXiv:2112.13932v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, sound lemmas, tractable convex reformulation,
numerical analysis, and formal refutations of the finite-sample concentration bounds from:

* **Authors**: Tyler Summers, Maryam Kamgarpour
* **Title**: *Distributionally Robust Bootstrap Optimization*
* **Identifier**: `arXiv:2112.13932v1` (https://arxiv.org/abs/2112.13932)

All definitions, proofs, counterexamples, and disproofs in `Papers/arxiv_2112_13932/` compile under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Scope and Refutation Summary**: All regression, bootstrap, ambiguity-set, deterministic and
second-moment residual bounds (Lemmas 1–5), concentration-conditional safety reductions, Remark
radius scaling, Theorem 3 tractable CVaR reformulation (with repaired hypotheses and counterexamples
to the printed errors), Section V certainty-equivalent analysis, and joint non-vacuity witnesses are
formally proved. Seven compiled concentration inequalities — convex $\alpha$-subexponential
concentration (Theorem 4), Theorem 5, both parts of Theorem 6 (equations (24)–(25)), Proposition 1,
and Theorem 1 (both for the printed second and third unnumbered displays at lines 289 and 290–293
and for the repaired radii) — are formally refuted under standard Lean axioms with all standing and
local hypotheses satisfied; Corollary 1 and the unlabeled expected-value Theorem 2 instantiated with
Theorem 1's radius are omitted as downstream results depending on the refuted Theorem 1 (while their
valid abstract concentration-conditional forms are proved unconditionally).

## Formalization Notes

* **Paper**: Tyler Summers, Maryam Kamgarpour, *Distributionally Robust Bootstrap Optimization*,
  `arXiv:2112.13932v1` (2021), source file `Arxiv_LSE_DistRobust.tex`.

All counterexamples and disproofs below are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `Papers/arxiv_2112_13932/`, with all standing hypotheses
(`AlphaSubExpNoiseAssumption` and invertible Gram matrix $X_n^T X_n$) and local hypotheses
satisfied, and paired with joint standing-hypothesis non-vacuity witnesses
`Papers.arxiv_2112_13932.nonvacuity_bootstrap_regression` and
`Papers.arxiv_2112_13932.outOfSample_safety_guarantee_nonvacuous`.

### Refuted Concentration Claims

1. **Theorem 4 (Convex $\alpha$-subexponential concentration, `Arxiv_LSE_DistRobust.tex:636-641`, `arXiv:2112.13932v1`, citing Proposition 1.2 of Sambale 2020)**
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_13932.refute_convexconc` (`TailRefutations.lean`).
   - **Reason**: For $\alpha > 2$, a convex $L$-Lipschitz function of i.i.d. $\alpha$-subexponential
     random variables does not satisfy a single-exponent tail $2 \exp(-c t^\alpha /
     (L^\alpha \|X_1\|_{\Psi_\alpha}^\alpha))$ uniformly across all $n \ge 1$ and $t \ge 0$; for
     $\alpha = 4$, Rademacher coordinates satisfy Assumption 1 while $f(x) = n^{-1/2} \sum_{i=1}^n
     x_i$ at $t = \sqrt{n}/2$ has central binomial probability $\ge 2^{-n}$, which exceeds
     $2 \exp(-c' n^2)$ for large $n$ for every constant $c > 0$. (Valid $\alpha$-subexponential
     concentration has a Gaussian $t^2$ regime for moderate $t$, not $t^\alpha$ for $\alpha > 2$.)

2. **Proposition 1 (`Arxiv_LSE_DistRobust.tex:743-749`, `arXiv:2112.13932v1`)**
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_13932.refute_prop_conc1` (`TailRefutations.lean`).
   - **Reason**: Inherits the $\alpha > 2$ convex concentration failure at $p = 1$,
     $X_n = \mathbf{1}_n$ ($n \ge 9$), $t = 1/2$, and i.i.d. Rademacher residuals ($\alpha = 4$):
     the all-$+1$ realization has probability $2^{-n}$ and yields $d_2(F_n, \hat{F}_n) = 1 \ge
     \sqrt{2/n} + 1/2$, while $\bar{L} \le \sqrt{2/n}$ makes the claimed upper bound
     $2 \exp(-c' n^2) < 2^{-n}$ for large $n$.

3. **Theorem 6, equation (24) (`Arxiv_LSE_DistRobust.tex:706-710`, `arXiv:2112.13932v1`)**
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_13932.refute_thm_wassconc2_sq` (`TailRefutations.lean`).
   - **Reason**: With $n = 1$ and symmetric discrete Weibull-4 residuals (`symWeibullFourMeasure`,
     $\alpha = 4$), $d_2(F, F_1)^2 \ge |\omega_0|^2$, so $P(d_2(F, F_1)^2 \ge m) \ge \exp(-m^2)$,
     which exceeds $c_3 \exp(-c_4 m^4)$ for large $m$ for all $c_3, c_4 > 0$. (For $t > 1$, the
     correct large-deviation exponent in $d_2(F, F_n)^2 \ge t$ is $t^{\alpha/2}$, not $t^\alpha$.)

4. **Theorem 6, equation (25) (`Arxiv_LSE_DistRobust.tex:711-715`, `arXiv:2112.13932v1`)**
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_13932.refute_thm_wassconc2_linear` (`TailRefutations.lean`).
   - **Reason**: Passing from equation (24) ($d_2(F, F_n)^2 \ge t^2$ with exponent $n (t^2)^2 = n t^4$
     or $n t^2$ when $t \le 1$) to equation (25) ($d_2(F, F_n) \ge t$) prints $t$ in place of
     $t^2$ in the $t \le 1$ exponent. For i.i.d. Rademacher residuals ($\alpha = 4$) with
     $n = 2k^2$ and $t = 1/k \le 1$, central binomial deviations yield
     $P(d_2(F, F_n) \ge 1/k) \gtrsim (2k^2+1)^{-1} e^{-4} > c_3 \exp(-2 c_4 k)$ for large $k$.

5. **Theorem 5 (`Arxiv_LSE_DistRobust.tex:661-667`, `arXiv:2112.13932v1`)**
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_13932.refute_thm_wassconc1` (`TailRefutations.lean`).
   - **Reason**: Theorem 5 states a joint probability bound in terms of $k$ alone, whereas
     $\Phi(\hat{F}_n)$ and $\Phi_k^*(\hat{F}_n)$ depend on the random data $\varepsilon_n$ (whose
     sample size $n$ is fixed). For $n = 3, p = 1, X = [1, 0, 0]^T$, symmetric discrete Weibull-4
     residuals ($\alpha = 4$), and $t = k$, an event of probability $(1 - e^{-1}) e^{-16 k^4} 27^{-k}$
     gives $d_1(\Phi(\hat{F}_3), \Phi_k^*(\hat{F}_3)) \ge k$, exceeding $c_1 \exp(-c_2 k^5)$ for
     large $k$ for all $c_1, c_2 > 0$. (Conditioned on observed data $y_n$, unconditional exponential
     concentration holds as $k \to \infty$, proved in `bootstrap_empirical_exp_tail`.)

6. **Theorem 1 — printed second and third unnumbered displays (`Arxiv_LSE_DistRobust.tex:281-297`, `arXiv:2112.13932v1`)**
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_13932.refute_thm_mainconcbound_printed` (`Refutations.lean`).
   - **Reason**: Both the printed second and third unnumbered displays (lines 289 and 290–293,
     `bootstrapRadius2Printed`, `bootstrapRadius3Printed`) and the underlying triangle-inequality
     bound fail: at fixed $p = 1$ and $\alpha = 4$, for any $c_1, c_2, c_3, c_4, c > 0$, setting
     $n = 10, k = 1, \delta = \min(2^{-11}, \min(c_1, c_3)) \in (0, 1)$ (so $\delta < 3c_1$ and
     $\delta < 3c_3$, guaranteeing positive logarithms in $\epsilon_1, \epsilon_2, \epsilon_3$),
     $X = \mathbf{1}_{10}$, and scaled Rademacher residuals ($\sigma = S, K = 2S$, $S \to \infty$),
     the printed radius grows as $\sqrt{1/5}\, S + O(S^{1/4}) + O(1) < S$, while the all-$+S$
     realization occurs with probability $2^{-10} > \delta$ and yields
     $d_1(\Phi(F), \Phi_1^*(\hat{F}_{10})) \ge S$.

7. **Theorem 1 — repaired radius formulas (`Arxiv_LSE_DistRobust.tex:281-297`, `arXiv:2112.13932v1`)**
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2112_13932.refute_thm_mainconcbound_repaired` (`Refutations.lean`).
   - **Reason**: Even after repairing the typos in Theorem 1's second and third unnumbered displays
     (lines 289 and 290–293, yielding `bootstrapRadius1 + bootstrapRadius2 + bootstrapRadius3`),
     the paper's reduction treats $\Phi(\hat{F}_n)$ as if it were centered at $\beta$ when applying
     Lemma 2 (equation (18)), whereas in the bootstrap algorithm (6)–(7) both
     $\Phi_{\hat{\beta}_n}(\hat{F}_n)$ and $\Phi_k^*(\hat{F}_n)$ are centered at $\hat{\beta}_n$.
     Thus $d_1(\Phi_\beta(F), \Phi_k^*(\hat{F}_n))$ incurs the estimation-center shift
     $\|\hat{\beta}_n - \beta\|_2$ (`wassersteinDist_paramDist_shift_eq`), which is absent from
     $\epsilon_1 + \epsilon_2 + \epsilon_3$. Fixing $p = 1$ and unit Rademacher residuals ($\sigma =
     1, \alpha = 4, K = 2$, $F = \text{rademacherScaledMeasure } 1$), for any $c_1, c_2, c_3, c_4,
     c > 0$ and sufficiently large $w$ with $n = 32 w^8, k = w^{12}, \delta = \exp(-w^4) \in
     (0, 1)$ (satisfying $\delta < 3c_1, \delta < 3c_3, \ln(3c_1\delta^{-1})/c_2 \le k$, and
     $\ln(3c_3\delta^{-1})/c_4 \le n$), the estimation bias $1/(16w^2)$ exceeds
     $\epsilon_1 + \epsilon_2 + \epsilon_3 = O(w^{-3})$ and causes violation probability $> \delta$.

**Downstream results not formalized (depend on refuted Theorem 1)**:
- Corollary 1 (`Arxiv_LSE_DistRobust.tex:531-536`, `arXiv:2112.13932v1`) when instantiated with Theorem 1's radius (refuted by `Papers.arxiv_2112_13932.refute_thm_mainconcbound_printed` and `Papers.arxiv_2112_13932.refute_thm_mainconcbound_repaired`).
- Unlabeled Theorem 2 (`Arxiv_LSE_DistRobust.tex:538-546`, `arXiv:2112.13932v1`) when instantiated with Theorem 1's radius.
- The abstract concentration-conditional reductions valid for any Wasserstein radius satisfying
  $P(d_q(\Phi(F), \Phi_k^*(\hat{F}_n)) \ge \epsilon) \le \delta$ are proved unconditionally in
  `Papers.arxiv_2112_13932.outOfSample_safety_guarantee_of_concentration` and
  `Papers.arxiv_2112_13932.expected_value_safety_guarantee_of_concentration` (`SafetyAndReformulation.lean`).

### Repaired Discrepancies (with Counterexamples)

1. **Theorem 1 second and third unnumbered displays: parenthesis and constant typos (`Arxiv_LSE_DistRobust.tex:289, 290-293`)**
   - **Note**: The second unnumbered display (line 289) prints
     $\left(\frac{\bar{L}\|\varepsilon_{n1}\|_{\Psi_\alpha} \ln(6\delta^{-1})}{c}\right)^{1/\alpha}$
     instead of $\bar{L}\|\varepsilon_{n1}\|_{\Psi_\alpha}
     \left(\frac{\ln(6\delta^{-1})}{c}\right)^{1/\alpha}$, and the third unnumbered display (line
     292) prints $c_3 n$ instead of $c_4 n$ in the $n < \ln(3 c_3 \delta^{-1})/c_4$ branch.
   - **Counterexamples & Exact Inversions**: `Papers.arxiv_2112_13932.bootstrapRadius2_ne_printed`
     and `Papers.arxiv_2112_13932.bootstrapRadius3_ne_printed` (`Refutations.lean`); exact
     inversions proved in `sambaleTail2_bootstrapRadius2_eq` and
     `fournierGuillinTail3_bootstrapRadius3_eq` (`Concentration.lean`).

2. **Theorem 3 and equation (13) CVaR reformulation (`Arxiv_LSE_DistRobust.tex:550-563, 582-591`)**
   - **Note**: The tractable reformulation in Theorem 3 (and its Section V specialization, equation
     (13)) prints $\epsilon \lambda_j + \frac{1}{k}\mathbf{1}^T s_j \le \Delta_j$ (omitting the
     CVaR level factor $\gamma$ on the right-hand side $\gamma \Delta_j$) and writes
     $\|x\|_* \le \lambda_j$ instead of $\|u_j(x)\|_* \le \lambda_j$, where $u_j(x)$ is the
     $\beta$-gradient of $a_j(\beta)^T x - b_j(\beta)$. (In equation (13), $u(x) = x$, so only
     $\gamma \Delta_1$ is missing.)
   - **Counterexamples & Repaired Proofs**:
     `Papers.arxiv_2112_13932.theorem3_printed_missing_gamma_counterexample` and
     `Papers.arxiv_2112_13932.theorem3_printed_dual_norm_counterexample`, together with the exact
     equivalences `isDRCVaRFeasible_affine_iff_tractable`,
     `isDRRiskFeasible_cvarFunctional_iff_tractable`,
     `isDRCVaRFeasible_multi_affine_iff_tractable`, `isDRCVaRFeasible_bootstrap_iff_tractable`,
     and `isDRCVaRFeasible_multi_iff_tractable` (`Reformulation.lean`).

3. **Theorem 3 nonnegativity constraint $x \ge 0$ (`Arxiv_LSE_DistRobust.tex:559` vs. Problem (5) `210-216`)**
   - **Note**: Theorem 3 (line 559) prints $x \ge 0$ in the reformulated program even though
     Problem (5) (lines 210–216) optimizes over unconstrained $x \in \mathbf{R}^d$.
   - **Handling**: The single-constraint and Problem (5) equivalences
     (`isDRCVaRFeasible_affine_iff_tractable`, `isDRRiskFeasible_cvarFunctional_iff_tractable`,
     `isDRCVaRFeasible_bootstrap_iff_tractable`) hold for unconstrained $x \in \mathbf{R}^d$, while
     `isDRCVaRFeasible_multi_affine_iff_tractable` and `isDRCVaRFeasible_multi_iff_tractable` place
     $x \ge 0$ symmetrically on both sides of the equivalence (`Reformulation.lean`).

## Source & Attribution

- **Original Title**: *Distributionally Robust Bootstrap Optimization*
- **Original Authors / Creators**: Tyler Summers and Maryam Kamgarpour
- **Copyright Notice**: Copyright © 2021 Tyler Summers, Maryam Kamgarpour
- **Source URI**: https://arxiv.org/abs/2112.13932 (`arXiv:2112.13932v1`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  - Canonical summary: https://creativecommons.org/licenses/by/4.0/
  - Full legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties of any
  kind, as set forth in Section 5 of the CC BY 4.0 legal code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This directory and `Papers/arxiv_2112_13932.lean`
  constitute an AI-generated Lean 4 formalization and accompanying documentation adapted from the
  source preprint `arXiv:2112.13932v1`.
- **Non-Endorsement Notice**: Nothing in this adaptation constitutes or implies permission to
  assert or imply that the original authors or attribution parties endorse this formalization or
  its use.

## Module Map

- `Papers/arxiv_2112_13932/Defs.lean`:
  Linear regression data model (1), $\alpha$-subexponential i.i.d. noise assumption (Assumption 1),
  OLS matrix and estimator (2), original/certainty-equivalent/distributionally robust optimization
  problems (3)–(5), residual bootstrap procedure (6)–(8), Wasserstein ambiguity set (9), discrepancy
  matrix $M$ and $M^{1/2}$, spectral norms $L, \bar{L}$, and both the printed and exact radius
  components of Theorem 1.
- `Papers/arxiv_2112_13932/ResidualBounds.lean`:
  Lemma 5, Lemma 2 (equation (18)), projection/discrepancy matrix PSD and trace identities,
  Lemma 3, and Lemma 4.
- `Papers/arxiv_2112_13932/SafetyAndReformulation.lean`:
  Lemma 1 (both conditional and unconditional exponential tail bounds), OLS unbiasedness, and
  concentration-conditional safety reductions for Corollary 1 and Theorem 2.
- `Papers/arxiv_2112_13932/Concentration.lean`:
  Proposition 1 convexity, Lipschitz constant, and deviation reduction; Theorem 1 three-piece
  triangle-inequality and union-bound reduction; center-shift distance identity
  $d_q(\Phi_{\beta_1}(G), \Phi_{\beta_2}(G)) = \|\beta_2 - \beta_1\|_2$; exact inversions of the
  three tail formulas; unconditional conditional-bootstrap exponential concentration; and Remark
  asymptotic scaling.
- `Papers/arxiv_2112_13932/Reformulation.lean`:
  CVaR functional, Rockafellar–Uryasev equivalence, and Problem (5) CVaR bridge
  (`isDRRiskFeasible_cvarFunctional_iff_tractable`); general affine Theorem 3 (Sec. IV) and
  equation (13) (Sec. V) exact tractable reformulations (with counterexamples
  `theorem3_printed_missing_gamma_counterexample` and
  `theorem3_printed_dual_norm_counterexample`, plus documentation of Theorem 3's $x \ge 0$ addition
  at line 559); and Section V certainty-equivalent optimality and violation analysis.
- `Papers/arxiv_2112_13932/NoiseWitnesses.lean`:
  Scaled Rademacher and symmetric discrete Weibull-4 (`symWeibullFourMeasure`, $\alpha = 4$)
  Assumption 1 witnesses, exact Orlicz $\Psi_\alpha$ norms, and central-deviation binomial lower
  bounds (`choose_add_ge_exp`, `rademacherProdMeasure_sum_eq_ge`).
- `Papers/arxiv_2112_13932/Witnesses.lean`:
  Design-matrix bounds (`onesColMatrix`, `firstUnitColMatrix`), Kantorovich–Rubinstein and Dirac
  Wasserstein lower bounds, and joint non-vacuity witnesses `nonvacuity_bootstrap_regression`
  and `outOfSample_safety_guarantee_nonvacuous`.
- `Papers/arxiv_2112_13932/TailRefutations.lean`:
  Formal refutations under standard Lean axioms for Theorem 4, Proposition 1, Theorem 6
  equations (24)–(25), and Theorem 5.
- `Papers/arxiv_2112_13932/Refutations.lean`:
  Counterexamples `bootstrapRadius2_ne_printed` and `bootstrapRadius3_ne_printed`, and formal
  refutations of Theorem 1 both with printed radii (`refute_thm_mainconcbound_printed`, fixed $p = 1,
  \alpha = 4$ and $\delta < 3c_1, \delta < 3c_3$) and with repaired radii
  (`refute_thm_mainconcbound_repaired`, fixed $p = 1, F, \sigma, \alpha, K$, $\delta < 3c_1,
  \delta < 3c_3$, and $\ln(3c_1\delta^{-1})/c_2 \le k, \ln(3c_3\delta^{-1})/c_4 \le n$).

## Fidelity Table

| Paper Artifact | Location | Kind | Lean Declaration | Module | Status | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Equation (1) | Sec. II.A | Definition | `Papers.arxiv_2112_13932.linearRegressionData` | `Defs.lean` | Formalized | Linear regression model $y_n = X_n \beta + \varepsilon_n$ |
| Assumption 1 | Sec. II.A | Structure | `Papers.arxiv_2112_13932.AlphaSubExpNoiseAssumption` | `Defs.lean` | Formalized | I.i.d. mean-zero $\alpha$-subexponential noise ($\alpha > 2$) |
| Equation (2) | Sec. II.A | Definition | `Papers.arxiv_2112_13932.olsEstimator` | `Defs.lean` | Formalized | OLS estimator $\hat{\beta}_n = (X_n^T X_n)^{-1} X_n^T y_n$ |
| Equations (3)–(5) | Sec. II.B | Definition | `Papers.arxiv_2112_13932.IsOriginalFeasible`, `IsCertaintyEquivalentFeasible`, `IsDRRiskFeasible`, `IsDRRiskOptimal` | `Defs.lean` | Formalized | Original, CE, and DR optimization feasibility and optimality |
| Equations (6)–(8) | Sec. II.C–D | Definition | `Papers.arxiv_2112_13932.estimatedResiduals`, `centeredEmpiricalResidualDist`, `paramDist`, `bootstrapParamEstimate`, `empiricalBootstrapParamDist`, `wassersteinDist` | `Defs.lean` | Formalized | Residual bootstrap procedure, $\Phi_k^*(\hat{F}_n)$, and $d_q$ |
| Equation (9) | Sec. II.D | Definition | `Papers.arxiv_2112_13932.bootstrapAmbiguitySet` | `Defs.lean` | Formalized | Wasserstein bootstrap ambiguity set $\mathcal{P}$ |
| Theorem 1 | Sec. III / App. | Theorem | `Papers.arxiv_2112_13932.refute_thm_mainconcbound_printed`, `refute_thm_mainconcbound_repaired`, `bootstrapRadius2_ne_printed`, `bootstrapRadius3_ne_printed`, `thm_mainconcbound_three_piece_le` | `Refutations.lean`, `Concentration.lean` | Refuted | Typographical errors in lines 289, 290–293 separated; formal refutations for printed and repaired radii; center shift identified |
| Remark (Radius Scaling) | Sec. III | Remark | `Papers.arxiv_2112_13932.bootstrapRadius2_scaling_eq`, `Papers.arxiv_2112_13932.bootstrapRadius3_scaling_eq` | `Concentration.lean` | Proved | $O(n^{-1/2})$ and $O(n^{-1})$ scaling under $L, \bar{L} = O(1/\sqrt{n})$ |
| Corollary 1 | Sec. IV | Corollary | `Papers.arxiv_2112_13932.outOfSample_safety_guarantee_of_concentration` | `SafetyAndReformulation.lean` | Not formalized at Thm 1 radius | Theorem 1 instantiation omitted (depends on refuted Theorem 1); general concentration-conditional reduction proved |
| Theorem 2 | Sec. IV | Theorem | `Papers.arxiv_2112_13932.expected_value_safety_guarantee_of_concentration`, `AlphaSubExpNoiseAssumption.integral_olsEstimator_eq` | `SafetyAndReformulation.lean` | Not formalized at Thm 1 radius | Theorem 1 instantiation omitted (depends on refuted Theorem 1); unbiasedness + general reduction proved |
| Theorem 3 & eq. (13) | Sec. IV–V | Theorem | `Papers.arxiv_2112_13932.isDRCVaRFeasible_affine_iff_tractable`, `isDRRiskFeasible_cvarFunctional_iff_tractable`, `isDRCVaRFeasible_bootstrap_iff_tractable`, `theorem3_printed_missing_gamma_counterexample`, `theorem3_printed_dual_norm_counterexample` | `Reformulation.lean` | Repaired & proved | Repaired ($\gamma \Delta_j$ RHS and $\|u_j(x)\|_* \le \lambda_j$) with counterexamples to printed displays; $x \ge 0$ note logged in `## Formalization Notes` |
| Section V Analysis | Sec. V | Analysis | `Papers.arxiv_2112_13932.certaintyEquivalent_example_optimal`, `certaintyEquivalent_example_violation_gt` | `Reformulation.lean` | Proved | Exact CE optimality and violation $> 150$; `Figure1.pdf` contains empirical Monte Carlo boxplots |
| Theorem 4 | App. | Theorem | `Papers.arxiv_2112_13932.refute_convexconc` | `TailRefutations.lean` | Refuted | Disproved for $\alpha = 4 > 2$ with Rademacher coordinates |
| Lemma 1 | App. | Lemma | `Papers.arxiv_2112_13932.lem_betabound_conditional`, `lem_betabound_unconditional` | `SafetyAndReformulation.lean` | Proved | Conditional and unconditional exponential tail finiteness |
| Theorem 5 | App. | Theorem | `Papers.arxiv_2112_13932.refute_thm_wassconc1`, `bootstrap_empirical_exp_tail` | `TailRefutations.lean`, `Concentration.lean` | Refuted | Joint bound refuted ($n = 3, X = [1,0,0]^T$); conditional-$y_n$ rate proved |
| Lemma 2 (eq. (18)) | App. | Lemma | `Papers.arxiv_2112_13932.wassersteinDist_one_paramDist_le` | `ResidualBounds.lean` | Proved | $d_1(\Phi_{\beta_0}(F), \Phi_{\beta_0}(\hat{F}_n)) \le \sqrt{n} L d_2(F, \hat{F}_n)$ |
| Theorem 6 (eqs. (24)–(25)) | App. | Theorem | `Papers.arxiv_2112_13932.refute_thm_wassconc2_sq`, `refute_thm_wassconc2_linear` | `TailRefutations.lean` | Refuted | Equation (24) disproved via Weibull-4 ($n = 1$); (25) via Rademacher ($n = 2k^2$) |
| Lemma 3 | App. | Lemma | `Papers.arxiv_2112_13932.wassersteinDist_two_empiricalResidualDist_le` | `ResidualBounds.lean` | Proved | $d_2(F_n, \hat{F}_n) \le \frac{1}{\sqrt{n}} \|M^{1/2} \varepsilon_n\|_2$ |
| Lemma 4 | App. | Lemma | `Papers.arxiv_2112_13932.integral_wassersteinDist_two_empiricalResidualDist_le` | `ResidualBounds.lean` | Proved | $\mathbf{E}[d_2(F_n, \hat{F}_n)] \le \sigma \sqrt{(p+1)/n}$ |
| Proposition 1 | App. | Proposition | `Papers.arxiv_2112_13932.refute_prop_conc1`, `prop_conc1_measureReal_le` | `TailRefutations.lean`, `Concentration.lean` | Refuted | Tail inequality disproved for $\alpha = 4$; intermediate reduction proved |
| Lemma 5 | App. | Lemma | `Papers.arxiv_2112_13932.measureReal_ge_add_le`, `measureReal_ge_add3_le` | `ResidualBounds.lean` | Proved | Additive union bound |

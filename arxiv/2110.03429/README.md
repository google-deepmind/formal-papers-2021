# Non-asymptotic tails estimations for sums of random vectors having moderate decreasing tails (`arXiv:2110.03429v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. R. Formica, E. Ostrovsky, and L. Sirota, *Non-asymptotic tails estimations for sums of random vectors having moderate decreasing tails* ([`arXiv:2110.03429v1`](https://arxiv.org/abs/2110.03429v1)), under `namespace Papers.arxiv_2110_03429` using **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiom pillars or open conjectures.

Every compiled definition, proposition, theorem, example, and remark in `main.tex` is formalized. Three statements in the source preprint contain mathematical discrepancies when slowly varying weights vanish at infinity or when $-1 < \gamma < 0$ (Proposition 2.1(B)–(C) for $\gamma \le -1$, the regional Young-Fenchel tail bound in Theorem 2.1 for $\gamma < -1$, and Theorem 3.1's entropic exponent for $-1 < \gamma < 0$). Each literal discrepancy is refuted by an explicit compiling counterexample under standard Lean axioms and repaired sharply across all downstream results (including both repaired Theorem 3.1 for all $\gamma > -1$ and verbatim Theorem 3.1 for $\gamma > 0$); see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Non-asymptotic tails estimations for sums of random vectors having moderate decreasing tails*
- **Author(s)**: M. R. Formica, E. Ostrovsky, L. Sirota
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2110.03429v1 (`arXiv:2110.03429v1`); arXiv math.PR (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| File | Contents |
| :--- | :--- |
| [`Papers/arxiv_2110_03429.lean`](Papers/arxiv_2110_03429/) | Public umbrella exporting all 10 formalization modules |
| [`Defs.lean`](Papers/arxiv_2110_03429/Defs.lean) | Normalized sums `normedSum`, tails `tailProb`/`uniformTail`, weak centering/second moments, `HasMDT`, GLS seminorms, `regionalYoungFenchel`, `thetaProfile`, `thetaProfileCorrected`, `naturalPseudoDist`, `metricEntropyExpIntegral`, `repairedEntropyIntegral` |
| [`GrandLebesgueTails.lean`](Papers/arxiv_2110_03429/GrandLebesgueTails.lean) | Unit GLS norm for `naturalFunction`, Markov/Young-Fenchel exponential tail bound, layer-cake moment/GLS equivalences, finite weak second moment under `HasMDT` |
| [`QuantileHelpers.lean`](Papers/arxiv_2110_03429/QuantileHelpers.lean) | Slowly varying weight `ceWeight`, `(0, 1)` Lebesgue probability `ceUnitProb`, symmetric quantile realization `symmQuantileRV` with exact tail and $L^p$/centering properties |
| [`OneDimMomentsAndTails.lean`](Papers/arxiv_2110_03429/OneDimMomentsAndTails.lean) | Proposition 2.1 (Eq. (11)) for $\gamma > -1$ and corrected/bounded-below $\gamma \le -1$, plus Theorem 2.1 (Eq. (14), Eq. (12)) in both $\gamma > -1$ and corrected general $\gamma \in \mathbb{R}$ forms |
| [`ErrataOneDimCounterexamples.lean`](Papers/arxiv_2110_03429/ErrataOneDimCounterexamples.lean) | Compiling counterexamples `counterexample_caseC_thetaProfile_and_theorem2_1` ($\gamma = -2$) and `counterexample_caseB_thetaProfile` ($\gamma = -1$) |
| [`ErrataFieldCounterexamples.lean`](Papers/arxiv_2110_03429/ErrataFieldCounterexamples.lean) | Compiling random-field counterexample `counterexample_theorem3_1_neg_gamma` ($\gamma = -1/2$) and joint non-vacuity witness `exists_nontrivial_theorem3_1_witness` ($\gamma = 1$) |
| [`OneDimExamples.lean`](Papers/arxiv_2110_03429/OneDimExamples.lean) | Section 1 Monte Carlo remark (`monteCarlo_confidence_bound_of_gt_neg_one`), Section 2 Examples I–III (Eq. (15)–(16), sharp and literal bounds, and lower-tail sharpness witnesses) |
| [`ChainingModulus.lean`](Papers/arxiv_2110_03429/ChainingModulus.lean) | Potter's bound on $(0, \infty)$, $\psi_\gamma$ tilt ratio, finite maximal $L^p$ inequality, covering/summability lemmas, backward dyadic chaining, and $L^2$ modulus bound |
| [`RandomFieldsChaining.lean`](Papers/arxiv_2110_03429/RandomFieldsChaining.lean) | Section 3 uniform $G\psi_\gamma(\beta)$ bounds (`rosenthalFieldConst`, Rosenthal sums/differences), continuous modification, repaired Theorem 3.1 ($\gamma > -1$), and verbatim Theorem 3.1 ($\gamma > 0$) |
| [`RandomFieldExamples.lean`](Papers/arxiv_2110_03429/RandomFieldExamples.lean) | Example 3.1 covering bounds and sharp exponent threshold ($d/\alpha < \beta/(\gamma+1)$ vs $d/\alpha < \beta$), plus Section 4 Central Limit Theorems in $C(Z, \rho)$ |

## Paper-to-Lean Result Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) | Status & Notes |
| :--- | :--- | :--- |
| Sec. 1, Eq. (1)–(4), Def. 1.1 (`97–152`) | `normedSum`, `tailProb`, `uniformTail`, `IsWeaklyCentered`, `HasFiniteWeakSecondMoment`, `HasMDT` | Proved as stated |
| Sec. 1 Finite variance (`160–161`) | `memLp_two_of_hasMDT`, `hasFiniteWeakSecondMoment_of_hasMDT` | Proved as stated |
| Sec. 1 Monte Carlo remark (`165–183`) | `monteCarloMean`, `normedSum_sub_eq_monteCarloMean`, `isWeaklyCentered_sub_bochner`, `tailProb_monteCarloMean_le`, `monteCarlo_confidence_bound_of_gt_neg_one` | Proved as stated |
| Sec. 2 GLS identities (`281–313`) | `naturalFunction_gls_norm_eq_one`, `tailProb_le_exp_neg_regionalYoungFenchel`, `eLpNorm_rpow_eq_lintegral_tailProb`, `grandLebesgueIntervalENorm_eq_iSup_lintegral_tailProb` | Proved as stated |
| Sec. 2 Prop. 2.1 (`341–441`), Eq. (8)–(11) | `eLpNorm_rpow_le_mul_thetaProfile_of_gt_neg_one`, `thetaProfile_le_mul_eLpNorm_rpow_of_gt_neg_one`, `eLpNorm_rpow_le_mul_thetaProfileCorrected`, `eLpNorm_rpow_le_mul_thetaProfile_of_lt_neg_one_bddBelow`, `eLpNorm_rpow_le_mul_thetaProfile_of_eq_neg_one_bddBelow_near_beta`, `counterexample_caseC_thetaProfile_and_theorem2_1`, `counterexample_caseB_thetaProfile` | Literal $\gamma > -1$ proved; literal $\gamma \le -1$ refuted + sharp repair proved ([Formalization Notes](#formalization-notes) §1) |
| Sec. 2 Thm. 2.1 (`445–480`), Eq. (12), Eq. (14) | `iSup_normedSum_eLpNorm_rpow_le`, `theorem_2_1_of_gt_neg_one`, `theorem_2_1_corrected`, `counterexample_caseC_thetaProfile_and_theorem2_1` | $\gamma > -1$ proved; $\gamma < -1$ raw $\tau^*$ refuted + sharp repair proved ([Formalization Notes](#formalization-notes) §2) |
| Sec. 2 Example I (`491–518`), Eq. (15), Eq. (16) | `example_1_uniformTail_le`, `example_1_lower_bound`, `exists_iid_mdt_exact_witness_of_lt_beta`, `exists_iid_mdt_asymptotic_witness` | Proved as stated |
| Sec. 2 Examples II & III (`521–548`) | `example_2_uniformTail_sharp`, `example_2_uniformTail_literal`, `example_2_uniformTail_bddBelow_quasi`, `example_2_lower_bound`, `example_3_uniformTail_sharp`, `example_3_uniformTail_literal`, `example_3_uniformTail_bddBelow`, `example_3_lower_bound` | Literal inequalities proved + $u^{-\beta}$-sharpened versions proved |
| Sec. 3 Uniform $G\psi_\gamma$ estimates (`589–609`, `648–667`) | `normedSum_grandLebesgueIntervalENorm_le`, `exists_uniform_gls_bound_of_hasMDT`, `normedSum_field_gls_le`, `normedSum_field_diff_gls_le` | Proved as stated |
| Sec. 3 Thm. 3.1 (`619–672`), Eq. (21)–(23) | `theorem_3_1_repaired`, `theorem_3_1_repaired_of_le`, `theorem_3_1_verbatim`, `theorem_3_1_verbatim_of_le`, `counterexample_theorem3_1_neg_gamma`, `exists_nontrivial_theorem3_1_witness` | Literal $-1 < \gamma < 0$ refuted + sharp repair for $\gamma > -1$ and verbatim $\gamma > 0$ proved ([Formalization Notes](#formalization-notes) §3) |
| Sec. 3 Example 3.1 (`676–692`) | `coveringNumber_le_of_holder_bounded`, `le_coveringNumber_of_holder_closedBall`, `example_3_1_metricEntropyExpIntegral_lt_top_iff`, `example_3_1_repairedEntropyIntegral_lt_top_iff`, `example_3_1_theorem_3_1_repaired`, `example_3_1_theorem_3_1_verbatim` | Sufficiency proved without convexity or $\alpha \le 1$; necessity adds nonempty interior / closed ball + lower $\alpha$-Hölder bound ([Formalization Notes](#formalization-notes) §4) |
| Sec. 4 CLT in $C(Z, \rho)$ (`696–703`) | `uniform_modulus_tail_of_field_gls`, `covariance_normedSum_eq`, `section4_clt_in_continuousMap_of_le`, `section4_clt_in_continuousMap`, `section4_clt_in_continuousMap_of_complete`, `section4_clt_in_continuousMap_verbatim` | Proved in both repaired ($\gamma > -1$) and verbatim ($\gamma > 0$) regimes |

## Formalization Notes

Mathematical discrepancies identified in M. R. Formica, E. Ostrovsky, and L. Sirota, *Non-asymptotic tails estimations for sums of random vectors having moderate decreasing tails* ([`arXiv:2110.03429v1`](https://arxiv.org/abs/2110.03429v1)), verified against `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each entry below is proved false in its literal compiled formulation via an explicit compiling counterexample and paired with a sharp mathematical repair used for all downstream deductions.

### 1. Moment growth profile $\theta[\gamma]_{\beta, V}(p)$ for $\gamma \le -1$ when $V(y) \to 0$

- **Source location**: `main.tex:351–353, 360–362, 366–372` (Eq. (9) for $\gamma = -1$, Eq. (10) for $\gamma < -1$, and Proposition 2.1, Eq. (11), `arXiv:2110.03429v1`).
- **Literal statement**: For $\beta > 2$ and slowly varying $V > 0$, Proposition 2.1 asserts that $\sup_{\xi \in \mathrm{MDT}(\beta, \gamma, V)} \bigl(p^{-1} \mathbf{E}|\xi|^p\bigr) \asymp \theta[\gamma]_{\beta, V}(p)$ on $p \in [2, \beta)$, where Eq. (9)–(10) define
  - $\theta[-1]_{\beta, V}(p) = |\ln(\beta - p)|\, V((\beta - p)^{-1})$ for $\gamma = -1$ (Eq. (9)), and
  - $\theta[\gamma]_{\beta, V}(p) = V((\beta - p)^{-1})$ for $\gamma < -1$ (Eq. (10)).
- **Why it fails**: When $\lim_{y \to \infty} V(y) = 0$ (for example $V(y) = (\ln(y + e))^{-1}$), the bulk contribution to $\mathbf{E}|\xi|^p$ from $[e, \infty)$ is governed by $\int_1^{(\beta-p)^{-1}} y^{-1} V(y)\,\mathrm{d}y$ ($\gamma = -1$) or $\int_1^\infty y^\gamma V(y)\,\mathrm{d}y$ ($\gamma < -1$), rather than the endpoint value $V((\beta - p)^{-1})$. Specifically:
  - For $\beta = 3$, $\gamma = -2$, $V(y) = (\ln(y + e))^{-1}$, we have $\theta[-2]_{3, V}(p) \to 0$ as $p \to 3^-$, while a centered $\mathrm{MDT}(3, -2, V)$ random variable $\xi$ on $((0, 1), \mathrm{d}x)$ satisfies $\mathbf{E}|\xi|^p \ge 1/20000$ for all $p \in [2, 3)$.
  - For $\beta = 3$, $\gamma = -1$, $V(y) = (\ln(y + e))^{-1}$, we have $\theta[-1]_{3, V}(p) \to 1$ as $p \to 3^-$, while an explicit centered $\mathrm{MDT}(3, -1, V)$ random variable $\xi$ on $((0, 1), \mathrm{d}x)$ with $c_0 u^{-3}(\ln u)^{-1}V(\ln u) \le T[\xi](u)$ for all $u \ge e$ (for a positive constant $c_0 > 0$) satisfies $p^{-1} \mathbf{E}|\xi|^p \to +\infty$ as $p \to 3^-$.
- **Lean disproofs (standard Lean axioms)**:
  - `Papers.arxiv_2110_03429.counterexample_caseC_thetaProfile_and_theorem2_1` ([`ErrataOneDimCounterexamples.lean`](Papers/arxiv_2110_03429/ErrataOneDimCounterexamples.lean))
  - `Papers.arxiv_2110_03429.counterexample_caseB_thetaProfile` ([`ErrataOneDimCounterexamples.lean`](Papers/arxiv_2110_03429/ErrataOneDimCounterexamples.lean))
- **Sharp repair**: Replace Eq. (9)–(10) by `Papers.arxiv_2110_03429.thetaProfileCorrected` (`Defs.lean`), using $1 + \int_1^{(\beta-p)^{-1}} y^{-1} V(y)\,\mathrm{d}y$ when $\gamma = -1$ and the constant profile $1$ when $\gamma < -1$ (absorbing the convergent $p$-independent integral $1 + \int_1^\infty y^\gamma V(y)\,\mathrm{d}y$ into the multiplicative prefactor $C(\beta, \gamma, V)$). This bounds $p$-th moments unconditionally for every slowly varying $V > 0$ (`eLpNorm_rpow_le_mul_thetaProfileCorrected`), and the literal `thetaProfile` upper bound is also proved under bounded-below / quasi-monotonicity hypotheses (`eLpNorm_rpow_le_mul_thetaProfile_of_lt_neg_one_bddBelow`, `eLpNorm_rpow_le_mul_thetaProfile_of_eq_neg_one_bddBelow_near_beta` in `OneDimMomentsAndTails.lean`).

### 2. Regional Young-Fenchel tail bound in Theorem 2.1 for $\gamma < -1$ when $V(y) \to 0$

- **Source location**: `main.tex:445–452` (Theorem 2.1, Eq. (12), `arXiv:2110.03429v1`).
- **Literal statement**: Theorem 2.1 asserts $Q[\xi](C u) \le \exp(-\tau^*(\ln u))$ using $\tau(p) := \ln \theta[\gamma]_{\beta, V}(p)$ and the regional Young-Fenchel transform on $[2, \beta)$.
- **Why it fails**: In the $\gamma < -1$ regime with $\lim_{y \to \infty} V(y) = 0$, $\theta[\gamma]_{\beta, V}(p) = V((\beta - p)^{-1}) \to 0$ as $p \to \beta^-$, so $\tau(p) = \ln \theta[\gamma]_{\beta, V}(p) \to -\infty$. Consequently `regionalYoungFenchel` $\tau^*(y) = \sup_{p \in [2, \beta)} (p y - \tau(p)) = +\infty$ for every $y \in \mathbb{R}$, making $\exp(-\tau^*(\ln u)) = 0$ even for random variables with strictly positive MDT tails $T[\xi](u) > 0$ for all $u \ge e$.
- **Lean disproof (standard Lean axioms)**:
  - `Papers.arxiv_2110_03429.counterexample_caseC_thetaProfile_and_theorem2_1` ([`ErrataOneDimCounterexamples.lean`](Papers/arxiv_2110_03429/ErrataOneDimCounterexamples.lean))
- **Sharp repair**: `Papers.arxiv_2110_03429.theorem_2_1_corrected` (`OneDimMomentsAndTails.lean`) establishes the non-trivial finite regional Young-Fenchel tail bound for `normedSum` using `thetaProfileCorrected`, yielding both the sharp uniform tail estimate `example_3_uniformTail_sharp` ($Q[\xi](u) \le C_3 u^{-\beta}$) and the literal bound `example_3_uniformTail_literal` in `OneDimExamples.lean`.

### 3. Metric-entropy integral exponent in Theorem 3.1 for $-1 < \gamma < 0$

- **Source location**: `main.tex:619–672` (Theorem 3.1, Eq. (21), Eq. (22), Eq. (23), `arXiv:2110.03429v1`).
- **Literal statement**: Theorem 3.1 asserts that for every $\gamma > -1$, convergence of the power entropic integral $\int_0^{C_5} N(Z, \rho, \varepsilon)^{(\gamma+1)/\beta}\,\mathrm{d}\varepsilon < \infty$ (`metricEntropyExpIntegral`) guarantees almost-sure sample-path continuity and uniform $G\psi_\gamma$ supremum bounds for separable centered uniform-$\mathrm{MDT}(\beta, \gamma, V)$ random fields and their normalized partial sums.
- **Why it fails**: In the $G\psi_\gamma(\beta)$ maximal inequality for a finite set of cardinality $M$, the generating-function tilt ratio $\psi_\gamma(\beta - c / (1 + \ln M)) / \psi_\gamma(\beta - c)$ grows like $(1 + \ln M)^{(\gamma+2)/\beta}$, multiplying the leading $M^{1/\beta}$ factor from $\ell^q$ union-to-maximum comparison as $q \to \beta^-$. Thus backward dyadic chaining requires $N(\varepsilon)^{1/\beta}$ times logarithmic terms. When $-1 < \gamma < 0$, the literal exponent $(\gamma+1)/\beta$ is strictly smaller than $1/\beta$: taking $\beta = 3$, $\gamma = -1/2$, and $V \equiv 1$, there exist a probability space $(\Omega, \mu)$ and a measurable separable centered uniform-$\mathrm{MDT}(3, -1/2, 1)$ random field $\eta$ on a compact countable metric space $(Z, \rho)$ whose metric literally equals the natural $G\psi_{-1/2}(3)$ distance $\rho(z_1, z_2) = \|\eta(z_1) - \eta(z_2)\|_{G\psi_{-1/2}}$ (`naturalPseudoDist`), with $C_5 = \sup_{z \in Z} \|\eta(z)\|_{G\psi_{-1/2}} \in (0, \infty)$ and $\int_0^{C_5} N(Z, \rho, \varepsilon)^{1/6}\,\mathrm{d}\varepsilon < \infty$, yet $\eta$ is almost surely unbounded ($\mu\{\omega : \forall M, \exists z, |\eta(z, \omega)| > M\} = 1$) and fails almost-sure sample-path continuity.
- **Lean disproof & non-vacuity witness (standard Lean axioms)**:
  - `Papers.arxiv_2110_03429.counterexample_theorem3_1_neg_gamma` ([`ErrataFieldCounterexamples.lean`](Papers/arxiv_2110_03429/ErrataFieldCounterexamples.lean))
  - `Papers.arxiv_2110_03429.exists_nontrivial_theorem3_1_witness` ([`ErrataFieldCounterexamples.lean`](Papers/arxiv_2110_03429/ErrataFieldCounterexamples.lean), joint non-vacuity witness on $[0, 1]$ with $\beta = 3$, $\gamma = 1$, $V \equiv 1$)
- **Sharp repair & verbatim $\gamma > 0$ validity**:
  - `Papers.arxiv_2110_03429.repairedEntropyIntegral` (`Defs.lean`) adds the sharp chaining integrand $N(\varepsilon)^{1/\beta} (1 + \ln_+ N(\varepsilon))^{(\gamma+2)/\beta}$, under which `theorem_3_1_repaired` and `theorem_3_1_repaired_of_le` (`RandomFieldsChaining.lean`) prove all conclusions of Theorem 3.1 for every $\gamma > -1$.
  - Whenever $\gamma > 0$, $(\gamma+1)/\beta > 1/\beta$ dominates $N(\varepsilon)^{1/\beta} (1 + \ln_+ N(\varepsilon))^{(\gamma+2)/\beta}$, so `theorem_3_1_verbatim` and `theorem_3_1_verbatim_of_le` (`RandomFieldsChaining.lean`) establish the literal Theorem 3.1 as printed. Both repaired ($\gamma > -1$) and verbatim ($\gamma > 0$) versions extend faithfully to Example 3.1 and the Section 4 CLT in $C(Z, \rho)$ (`RandomFieldExamples.lean`).

### 4. Non-degeneracy and lower Hölder hypotheses in the necessity (`→`) direction of Example 3.1

- **Source location**: `main.tex:676–693` (Example 3.1, `arXiv:2110.03429v1`).
- **Literal statement**: For a bounded convex subset $Z = D \subset \mathbb{R}^d$ and $\rho(z_1, z_2) \le C_9 |z_1 - z_2|^\alpha$ ($\alpha \in (0, 1]$), `main.tex:691` states that the entropic integral condition (Eq. (21)) holds if and only if $\beta / (\gamma + 1) > d / \alpha$.
- **Why the necessity (`→`) direction requires additional hypotheses**: An upper Hölder bound $\rho(z_1, z_2) \le C_9 \|\varphi(z_1) - \varphi(z_2)\|^\alpha$ on a bounded convex subset $D \subset \mathbb{R}^d$ does not prevent $D$ from being lower-dimensional (such as a singleton or line segment) or $\rho$ from degenerating (such as $\rho \equiv 0$), in which case the entropic integral converges for all $\beta, \gamma, d, \alpha$.
- **Lean formalization (`RandomFieldExamples.lean`)**:
  - The sufficiency (`←`) direction (`example_3_1_metricEntropyExpIntegral_lt_top` and `example_3_1_repairedEntropyIntegral_lt_top`) holds under boundedness and the upper Hölder bound alone (dropping convexity and $\alpha \le 1$).
  - The biconditional (`iff`) statements (`example_3_1_metricEntropyExpIntegral_lt_top_iff`, `example_3_1_metricEntropyExpIntegral_lt_top_iff_of_interior`, `example_3_1_repairedEntropyIntegral_lt_top_iff`, `example_3_1_repairedEntropyIntegral_lt_top_iff_of_interior`) add the non-degeneracy hypothesis that $\varphi(Z)$ has nonempty interior (or contains a nontrivial closed ball) together with a matching lower $\alpha$-Hölder bound $c_9 \|\varphi(z_1) - \varphi(z_2)\|^\alpha \le \rho(z_1, z_2)$ (`c₉ > 0`).

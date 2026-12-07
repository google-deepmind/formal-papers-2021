# On the Growth and Zeros of Polynomials Attached to Arithmetic Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Bernhard Heim and Markus Neuhauser, *"On the growth and zeros of
polynomials attached to arithmetic functions"* (`arXiv:2101.04654v1`, 2021-01-12, latest
non-withdrawn version), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *On the growth and zeros of polynomials attached to arithmetic functions*
- **Author(s)**: Bernhard Heim, Markus Neuhauser
- **Copyright**: Copyright © 2021 Bernhard Heim, Markus Neuhauser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.04654 (`arXiv:2101.04654v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Verified scope**: All definitions, recursive and generating-series identities, Section 1
  Nekrasov–Okounkov hook-length formula (`Eq. (ON)`) and Klein $j$-invariant / Faber polynomial
  identities, Section 2 growth/non-vanishing theorems (Improvements A and B, comparison of A vs. B,
  and $\kappa$ lower bounds), Section 3.1 ($g \equiv 1$ toy product formula), Section 3.2
  ($1 / E_4(\tau)$ reciprocal coefficients and exponential asymptotics), Section 3.3 (associated
  Laguerre polynomials $L_n^{(1)}$ and Chebyshev polynomials $U_n$), and Section 3.4 / Introduction
  (Dedekind $\eta$ powers, D'Arcais polynomials $P_n^\sigma$, Ramanujan $\tau$ / Lehmer conjecture
  equivalence, Table 4, $\kappa = 119/11$, $\kappa = 10.815$, $\kappa = 10.82$, and the quadratic
  bounds $r > n^2 - 1$ and $x < -(n^2 + 1)$) are formalized inside
  `namespace Papers.arxiv_2101_04654` under standard Lean axioms.
- **Numerical approximations and external background**: In Section 1, the cited Weber cubic root
  polynomial identity from `[HN20A]` ($Q_{j,n}(x) = Q_{\gamma_2,n}(x) + 2x Q_{\gamma_2,n}'(x) +
  \frac{x^2}{2} Q_{\gamma_2,n}''(x)$) is background context for the Faber-polynomial specialization
  $\varphi_n'(0)/n$. Table 5 ($\min \{\mathrm{Re}(x) : P_n^{\sigma,\mathrm{id}}(x) = 0\}$ for
  $n \le 1000$, ``) reports exact minimal real parts of complex zeros for
  $n = 1, 2, 3, 4$ (formalized in `table5_dArcais_small_minimal_zeros`) and floating-point
  numerical approximations for $n \ge 5$ (not formalized).
- **Statement discrepancies**: Verified discrepancies in the compiled source are documented with
  formal counterexamples and repaired theorems under `## Formalization Notes` below.

## Module Map

| Module | Contents | Key Declarations |
| :--- | :--- | :--- |
| [Basic.lean](Papers/arxiv_2101_04654/Basic.lean) | Eq. `(gh)`, `(P)`, `(Q)`, $G_1, G_2$, radii, $\kappa_A, \kappa_B$ | `attachedPoly`, `pPoly_generating_series`, `qPoly_generating_series`, `gOneSeries`, `gTwoSeries` |
| [ImprovementA.lean](Papers/arxiv_2101_04654/ImprovementA.lean) | Eq. `(old)`, Sec. 2.1 & 4 (Theorems 1–2, Corollary 1, Proposition) | `eval_attachedPoly_sub_div_lt`, `norm_eval_attachedPoly_bounds_A`, `eval_attachedPoly_ne_zero_A`, `kappaA_ge_four_mul_norm` |
| [ImprovementB.lean](Papers/arxiv_2101_04654/ImprovementB.lean) | Sec. 2.2 & 5 (Theorems 3–4, Corollary 2, Proposition `untereschranke`) | `eval_attachedPoly_sub_shift_lt`, `norm_eval_attachedPoly_bounds_B`, `eval_attachedPoly_ne_zero_B`, `kappaB_ge_three_halves_sqrt` |
| [ComparisonAndToy.lean](Papers/arxiv_2101_04654/ComparisonAndToy.lean) | Sec. 2.3 (A vs. B) and Sec. 3.1 ($g \equiv 1$ toy example) | `sInf_kappaB_le_sInf_kappaA`, `norm_eval_attachedPoly_constOne_eq_prod`, `attachedPoly_constOne_eq_prod` |
| [EisensteinReciprocal.lean](Papers/arxiv_2101_04654/EisensteinReciprocal.lean) | Sec. 3.2 ($1 / E_4$, growth majorants, coefficient inequalities) | `eisenstein4RecipCoeff`, `eisenstein4RecipCoeff_mul_qExpansion_E4`, `eisenstein4RecipCoeff_sub_shift_lt`, discrepancy counterexamples |
| [EisensteinReciprocalAsymptotics.lean](Papers/arxiv_2101_04654/EisensteinReciprocalAsymptotics.lean) | Sec. 3.2 (Theorem 5 `abschaetzung`, Eq. `eq:beta`, Tables 1–2, Remark, analytic $1/E_4$) | `eisenstein4_abschaetzung`, `eisenstein4_eq_beta`, `table1_eisenstein4RecipCoeff_div_240`, `eisenstein4_inv_hasSum`, `eisenstein4_remark_982_bounds` |
| [OrthogonalPolynomials.lean](Papers/arxiv_2101_04654/OrthogonalPolynomials.lean) | Sec. 3.3 ($L_n^{(1)}$, Chebyshev $U_n$, Eq. `eq:tschebyscheff`, Table 3) | `eval_genLaguerre`, `pPoly_idSeq`, `qPoly_idSeq`, `chebyshevU_hasSum_of_real_lt_one`, `norm_eval_genLaguerre_one_bounds` |
| [DedekindEta.lean](Papers/arxiv_2101_04654/DedekindEta.lean) | Sec. 1 & 3.4 (Eq. `(1)`, Euler product, $P_n^\sigma$, $\tau(n)$, Lehmer) | `pPoly_sigma1Seq_eq_dArcais`, `etaPowerCoeff`, `dArcais_hasSum_exp_tsum_sigma`, `eta_zpow_eq_cexp_mul_tsum`, `lehmerTauConjecture_iff_dArcais` |
| [DedekindEtaBounds.lean](Papers/arxiv_2101_04654/DedekindEtaBounds.lean) | Sec. 3.4 Table 4, Corollary 3, Remark (a)–(c), Proposition `10.815`, Eq. `(improve)` | `dArcais_ne_zero_cor_top`, `dArcais_ne_zero_prop`, `etaPowerCoeff_ne_zero_improve`, `etaPowerCoeff_ne_zero_of_gt_sq_sub_one` |
| [IntroIdentities.lean](Papers/arxiv_2101_04654/IntroIdentities.lean) | Sec. 1 Nekrasov–Okounkov `Eq. (ON)` and Klein $j$ / Faber polynomials | `dArcais_eq_sum_hookMultiset`, `nekrasov_okounkov_eta_zpow_neg`, `jFaberPoly_deriv_zero_mul_shiftedJ`, `jFaberPoly_deriv_zero_div_eq_qPoly` |

## Upstream Carriers Reused

- Polynomials, formal power series, exponential and binomial series (`Polynomial`, `PowerSeries`,
  `PowerSeries.exp`, `FormalMultilinearSeries.ofScalars`, `Ring.choose`,
  `hasSum_choose_mul_geometric_of_norm_lt_one`).
- Arithmetic functions, Bernoulli numbers, harmonic bounds, Eisenstein series, partitions, D'Arcais
  polynomials, Nekrasov–Okounkov hook polynomials, and logarithmic series (`ArithmeticFunction.sigma`,
  `ArithmeticFunction.sigma_one_le_mul_one_add_log`, `bernoulli`, `harmonic`,
  `PowerSeries.eisensteinSeriesQ`, `PowerSeries.pentagonalSeries`, `Nat.Partition.partitionSeries`,
  `Polynomial.dArcais`, `Nat.Partition.hookMultiset`, `Nat.Partition.nekrasov_okounkov`,
  `PowerSeries.eulerPowerSeries`, `PowerSeries.logOf`).
- Orthogonal polynomials and modular forms (`Polynomial.genLaguerre`, `Polynomial.Chebyshev.U`,
  `Polynomial.Chebyshev.U_real_cos`, `ModularForm.E₄`, `UpperHalfPlane.qExpansion`,
  `ModularForm.eta`, `ModularForm.discriminant`, `ModularForm.ramanujanTau`,
  `ModularForm.LehmerTauConjecture`, `ModularForm.jFaberPoly`, `ModularForm.jLaurentIntCoeff`).

## Formalization Notes

The following minor statement discrepancies in the compiled source (`main.tex`, `arXiv:2101.04654v1`) are each accompanied by a formal counterexample (proved under standard Lean axioms) and a repaired theorem inside `namespace Papers.arxiv_2101_04654`:

1. **Missing factor $1/n$ in Introduction formula for $P_n^{\mathrm{id}}(x)$** (`main.tex:257`, `arXiv:2101.04654v1`): Line 257 writes $P_n^{\mathrm{id}}(x) = x \, L_{n-1}^{(1)}(-x)$, omitting the $1/n$ factor present in Section 3.3 (line 786: $P_n^{\mathrm{id}}(x) = \frac{x}{n} L_{n-1}^{(1)}(-x)$).
   - Counterexample: `Papers.arxiv_2101_04654.pPoly_idSeq_intro_counterexample` in [OrthogonalPolynomials.lean](Papers/arxiv_2101_04654/OrthogonalPolynomials.lean) ($n = 2, x = 1$, where $P_2^{\mathrm{id}}(1) = 3/2 \ne 3 = 1 \cdot L_1^{(1)}(-1)$).
   - Repaired theorems: `Papers.arxiv_2101_04654.pPoly_idSeq` and `Papers.arxiv_2101_04654.eval_pPoly_idSeq`.

2. **Parameter $T_{\varepsilon_2}$ for $\kappa_2 = 539/16$ in Section 3.2** (`main.tex:617-619`, `arXiv:2101.04654v1`): The text states $\kappa_2 = \frac{539}{16}$ for $\varepsilon_2 = \frac{5}{21}$ and $T_{\varepsilon_2} = \frac{3}{20}$. At $T = \frac{3}{20}$, Improvement B yields $\kappa_2 = \frac{329}{16} \ne \frac{539}{16}$ and $G_2(3/20) \ge \frac{477}{400} > \frac{5}{21}$.
   - Counterexample: `Papers.arxiv_2101_04654.eisenstein4_L619_counterexample` in [EisensteinReciprocal.lean](Papers/arxiv_2101_04654/EisensteinReciprocal.lean).
   - Repaired theorem: `Papers.arxiv_2101_04654.gTwoSeries_sigma3_at_3_50` ($T_{\varepsilon_2} = \frac{3}{50}$ with $\varepsilon_2 = \frac{5}{21}$ gives $G_2(3/50) < \frac{5}{21}$ and $\kappa_2 = \frac{539}{16}$).

3. **Grouping and index range in Section 3.2 coefficient inequalities for $\beta_n$** (`main.tex:661-670`, `arXiv:2101.04654v1`): Line 665 prints $|\beta_n - \beta_1|\,|\beta_{n-1}| < \varepsilon_1 |\beta_1 \beta_{n-1}|$ (closing the absolute-value bar before $\beta_{n-1}$, false at $n = 2$); line 667 prints $|\beta_n - (\beta_1 + 9)| < \varepsilon_2 |\beta_1 \beta_{n-1}|$ (omitting the factor $\beta_{n-1}$ multiplying $\beta_1 + 9$, false at $n = 2$); and both the repaired shifted remainder inequality (line 667) and the two-sided bound (lines 668–669) require $n \ge 2$ rather than $n \ge 1$ (since $\beta_0 = 1$, $h(0) = 0$, and $|\beta_1| = 240 > 231 + 240/982$).
   - Counterexamples: `Papers.arxiv_2101_04654.eisenstein4_L665_literal_counterexample`, `Papers.arxiv_2101_04654.eisenstein4_L667_literal_counterexample`, `Papers.arxiv_2101_04654.eisenstein4_L667_repaired_at_one_counterexample`, and `Papers.arxiv_2101_04654.eisenstein4_L668_at_one_counterexample` in [EisensteinReciprocal.lean](Papers/arxiv_2101_04654/EisensteinReciprocal.lean).
   - Repaired theorems: `Papers.arxiv_2101_04654.eisenstein4RecipCoeff_sub_mul_lt` ($n \ge 1$), `Papers.arxiv_2101_04654.eisenstein4RecipCoeff_sub_shift_lt` ($n \ge 2$), and `Papers.arxiv_2101_04654.eisenstein4RecipCoeff_bounds_B` ($n \ge 2$).

4. **Row indexing in Section 3.2 Table 2** (`main.tex:737-754`, ``, `arXiv:2101.04654v1`): Rows are labeled $n = 0, 1, \dots, 9$ under $\frac{\beta_n}{240 \cdot 230^{n-1}}$ and $\frac{\beta_n}{240 \cdot 232^{n-1}}$, starting with $-1.00000000$, whereas at $n = 0$ the ratio is $\frac{\beta_0}{240 \cdot 230^{-1}} = \frac{23}{24} \ne -1$ and the displayed values correspond to $n = 1, \dots, 10$.
   - Counterexample: `Papers.arxiv_2101_04654.eisenstein4_table2_index_counterexample` in [EisensteinReciprocalAsymptotics.lean](Papers/arxiv_2101_04654/EisensteinReciprocalAsymptotics.lean).

5. **Asymptotic base in Section 3.2 Remark for $\varepsilon_2 = 1/982$** (`main.tex:758-767`, `arXiv:2101.04654v1`): Line 762 displays $230.7648^{n-1} \le \frac{(-1)^n \beta_n}{240} \le 231.2353^{n-1}$, which corresponds to $231 \pm \frac{231}{982}$ rather than the bases $231 \pm \frac{240}{982} \approx 230.755601, 231.244399$ yielded by Theorem 5 (`abschaetzung`). Because $230.7648 > e^{\pi\sqrt{3}} \approx 230.764588$, the printed lower bound fails for sufficiently large $n$.
   - Counterexample: `Papers.arxiv_2101_04654.eisenstein4_remark_762_counterexample` in [EisensteinReciprocalAsymptotics.lean](Papers/arxiv_2101_04654/EisensteinReciprocalAsymptotics.lean).
   - Repaired theorems: `Papers.arxiv_2101_04654.eisenstein4_remark_982_bounds` and `Papers.arxiv_2101_04654.eisenstein4_remark_982_decimal_bounds` ($230.7556^{n-1} \le (-1)^n \beta_n / 240 \le 231.2444^{n-1}$).

6. **Real domain restriction for the Chebyshev generating series** (`main.tex:792`, `arXiv:2101.04654v1`): The generating series $\sum_{n=0}^\infty U_n(x) q^n = \frac{1}{1 - 2xq + q^2}$ is stated for $|x|, |q| < 1$ without restricting $x$ to $\mathbb{R}$; for complex $x$ with $|x| < 1$, the denominator can vanish inside $|q| < 1$.
   - Counterexample: `Papers.arxiv_2101_04654.chebyshevU_tsum_complex_counterexample` in [OrthogonalPolynomials.lean](Papers/arxiv_2101_04654/OrthogonalPolynomials.lean) ($x = -\frac{3}{4} i$, $q = \frac{1}{2} i$).
   - Repaired theorems: `Papers.arxiv_2101_04654.chebyshevU_hasSum_of_real_lt_one` ($x \in \mathbb{R}$, $|x| < 1$, $\|q\| < 1$), `Papers.arxiv_2101_04654.chebyshevU_real_hasSum_of_abs_lt_one`, and `Papers.arxiv_2101_04654.chebyshevU_powerSeries_mul`.

7. **Sign in Section 3.3 Laguerre estimates** (`main.tex:842-847`, `arXiv:2101.04654v1`): Evaluating Theorem 4 at $-x$ via $P_n^{\mathrm{id}}(-x) = \frac{-x}{n} L_{n-1}^{(1)}(x)$ yields $|-x + 2n| = |x - 2n|$ rather than the printed $|x + 2n|$.
   - Counterexample: `Papers.arxiv_2101_04654.genLaguerre_one_printed_bounds_counterexample` in [OrthogonalPolynomials.lean](Papers/arxiv_2101_04654/OrthogonalPolynomials.lean) ($n = 1$, $x = \pm 10$).
   - Repaired theorems: `Papers.arxiv_2101_04654.norm_eval_genLaguerre_one_bounds` and `Papers.arxiv_2101_04654.norm_eval_genLaguerre_one_bounds'`.

8. **Coefficient shift in Introduction formula for $\varphi_n'(0)/n$** (`main.tex:230-241`, `arXiv:2101.04654v1`): With $c^*(n) := c(n)/744$ unshifted, line 238 states $\frac{\varphi_n'(0)}{n} = Q_{j,n}(-744)$, which at $n = 1$ gives $1 \ne -196884 = Q_{j,1}(-744)$. Matching $1 / (q \, j(\tau)) = (1 + 744 q + 196884 q^2 + \dots)^{-1}$ requires the shifted coefficients $c_{\mathrm{shift}}^*(k) = c(k - 1)/744$ ($k \ge 1$) and polynomial index $n - 1$: $\frac{\varphi_n'(0)}{n} = Q_{n-1}^{c_{\mathrm{shift}}^*}(-744)$ for $n \ge 1$.
   - Counterexample: `Papers.arxiv_2101_04654.jFaberPoly_intro_unshifted_counterexample` in [IntroIdentities.lean](Papers/arxiv_2101_04654/IntroIdentities.lean).
   - Repaired theorem: `Papers.arxiv_2101_04654.jFaberPoly_deriv_zero_div_eq_qPoly`.

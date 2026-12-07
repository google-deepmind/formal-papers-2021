# Integral Recurrences from A to Z (`arXiv:2102.10170v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Robert Dougherty-Bliss, *Integral Recurrences from A to Z* (`arXiv:2102.10170v1`).

## Scope

Every proposition, corollary, integral recurrence, closed-form evaluation, and irrationality result in the compiled source of `arXiv:2102.10170v1` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external `megatheorem` dependencies. Three minor discrepancies in the compiled preprint—an omitted normalization factor in Equation (3) of Section 4, an omitted non-vanishing hypothesis in the irrationality criterion of Section 5, and an asymptotic growth claim in the proof of irrationality of `e`—are documented with formal counterexamples and repairs in `## Formalization Notes`. Expository remarks referencing external literature (such as the upper bound $\mu(e) \le 2$ from van der Poorten, Zeilberger–Zudilin's bound on $\mu(\pi)$, and Beukers's integrals for $\zeta(2)$ and $\zeta(3)$) are outside the paper's proved propositions.

## Modules

- [`Papers/arxiv_2102_10170.lean`](Papers/arxiv_2102_10170/): Umbrella module exporting all declarations in `namespace Papers.arxiv_2102_10170`.
- [`AZMethod.lean`](Papers/arxiv_2102_10170/AZMethod.lean):
  - **Introduction**: Evaluation of $I(n) = \int_{-\infty}^{\infty} x^{2n} / (x^2 + 1)^{n+1}\,dx = (\pi / 4^n)\binom{2n}{n}$ (`introIntegral_az_recurrence`, `introIntegral_succ`, `introIntegral_zero`, `introIntegral_eq`).
  - **Section 1 (Quickstart guide to the AZ algorithm)**: Forward shift operators (`shiftSeq`, `shiftFun`), linear recurrence operator (`linRecOp`), Fibonacci recurrence (`fib_shift_recurrence`), finite Wilf–Zeilberger telescoping (`wz_sum_Ico_eq`, `wz_sum_Ico_eq_zero`), and general Almkvist–Zeilberger definite and improper integral recurrence principles (`az_intervalIntegral_eq`, `az_intervalIntegral_unit_eq`, `az_intervalIntegral_unit_eq_zero`, `az_integral_Ioi_eq_zero`, `az_integral_univ_eq_zero`).
  - **Section 2 (Factorials)**: Proposition $\int_0^\infty e^{-x} x^n\,dx = n!$ via the AZ certificate (`hasDerivAt_factorialCert`, `factorialIntegral_az_recurrence`, `factorialIntegral_eq_factorial`).
  - **Section 3 ("A Complicated Integral")**: Proposition $\int_0^\infty x^n / (x + 1)^{n + r + 1}\,dx = [r\binom{r + n}{n}]^{-1}$ for $r > 0$ (`hasDerivAt_complicatedCert`, `complicatedIntegral_az_recurrence`, `complicatedIntegral_eq`).
- [`CentralBinomial.lean`](Papers/arxiv_2102_10170/CentralBinomial.lean):
  - **Section 4 (Central binomial coefficients)**: Proposition on the recurrence $(N - \frac{n+1}{2(2n+3)}) I(n) = 0$ for $I(n) = \int_0^1 (x(1 - x))^n\,dx$ (`hasDerivAt_centralBinomCert`, `hasDerivAt_centralBinomCert_normalized`, `centralBinom_eq3_unnormalized_counterexample`, `centralBinomIntegral_az_recurrence`), initial values $I(1), \dots, I(7)$ (`centralBinomIntegral_initial_values`), Corollary 1 closed form $I(n) = [(2n + 1)\binom{2n}{n}]^{-1}$ (`centralBinomIntegral_eq`, `centralBinomIntegral_eq_centralBinom`), binomial expansion (`centralBinomIntegral_eq_alternating_sum`), and Corollary 2 alternating-sum identity (`sum_choose_alternating_div_eq`).
- [`EulerIrrationality.lean`](Papers/arxiv_2102_10170/EulerIrrationality.lean):
  - **Section 5 (Irrationality and Euler's Constant)**: Proposition 1 second-order recurrence for $I(n) = \int_0^1 (x(1 - x))^n e^{-x}\,dx$ (`hasDerivAt_eulerCert`, `eulerIntegral_az_recurrence`, `eulerIntegral_add_two`), integer sequences `eulerA` and `eulerB` with $I(n) = a_n + b_n e^{-1}$ (`eulerIntegral_eq_eulerA_add_eulerB_mul_exp_neg_one`), strict positivity, exponential decay, growth of $|b_n|$, and convergence $-a_n / b_n \to e^{-1}$ (`eulerIntegral_pos`, `eulerIntegral_le`, `abs_eulerA_add_eulerB_mul_exp_neg_one_le`, `tendsto_neg_eulerA_div_eulerB`), Proposition 2 irrationality criterion and counterexample (`irrational_of_rational_approx`, `rational_approx_without_ne_counterexample`, `irrational_of_linear_form_tendsto_zero`), and Proposition 3 irrationality of $e$ and $e^{-1}$, irrationality exponent lower bound $\mu(e) \ge 2$, $\delta = 1$ rational approximations, and asymptotic counterexamples (`irrational_exp_neg_one`, `irrational_exp_one`, `two_le_irrationalityExponent_exp_one`, `exists_rational_approx_delta_one_exp_one`, `not_one_div_four_pow_le_div_abs_eulerB`, `not_abs_eulerA_add_eulerB_exp_le_div_abs_eulerB`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`main.tex`) of Robert Dougherty-Bliss, *Integral Recurrences from A to Z* (`arXiv:2102.10170v1`), together with formal counterexamples and repairs verified in Lean 4 under standard Lean axioms.

### 1. Missing normalization factor in Equation (3) (Section 4, `main.tex:278-281`)

- **Compiled statement**: In the proof of the Proposition in Section 4 (Central binomial coefficients), after reporting the `AZd` output `n + 1 + (-4 n - 6) N, (-1 + 2 x) (-1 + x) x`, Equation (3) writes
  $$\left(N - \frac{n + 1}{2(2n + 3)}\right) (x(1 - x))^n = \frac{d}{dx} (2x - 1)(x - 1) x (x(1 - x))^n.$$
- **Note**: The left-hand side has been divided by $-(4n + 6) = -2(2n + 3)$ to make the operator monic in $N$, whereas the certificate on the right-hand side was left unscaled. Consequently the two sides differ by the factor $-2(2n + 3)$.
- **Formal counterexample**: `Papers.arxiv_2102_10170.centralBinom_eq3_unnormalized_counterexample` in [`CentralBinomial.lean`](Papers/arxiv_2102_10170/CentralBinomial.lean) shows that at $n = 0$, $x = 1/2$, the right-hand side derivative equals $-1/2$ while the left-hand side equals $1/12$.
- **Formalization**: The raw identity `hasDerivAt_centralBinomCert` holds with left-hand side $(n + 1)(x(1 - x))^n - (4n + 6)(x(1 - x))^{n+1}$, and dividing the certificate by $-2(2n + 3)$ gives the normalized identity `hasDerivAt_centralBinomCert_normalized`, whose integration over $[0, 1]$ yields the stated Proposition (`centralBinomIntegral_az_recurrence`).

### 2. Omitted non-vanishing condition in the irrationality criterion (Section 5, `main.tex:408-415`)

- **Compiled statement**: The second Proposition of Section 5 states that if $\alpha \in \mathbb{R}$ and there exist integer sequences $a_n, b_n$ with $|b_n| \to \infty$ and $|\alpha - a_n / b_n| \le C / |b_n|^{1 + \delta}$ for some $C > 0$ and $\delta > 0$, then $\alpha$ is irrational.
- **Note**: The proof writes $|\alpha - a_n / b_n| = |(b_n a - b a_n) / b| / |b_n| \ge C' / |b_n|$ for a rational $\alpha = a / b$, which requires $b_n a - b a_n \ne 0$, i.e. $\alpha \ne a_n / b_n$. Without ruling out exact equality $\alpha = a_n / b_n$, any rational $\alpha = p / q$ satisfies the inequality trivially via $a_n = (n + 1)p$ and $b_n = (n + 1)q$.
- **Formal counterexample**: `Papers.arxiv_2102_10170.rational_approx_without_ne_counterexample` in [`EulerIrrationality.lean`](Papers/arxiv_2102_10170/EulerIrrationality.lean) verifies the hypotheses for the rational number $\alpha = 0$ with $a_n = 0$, $b_n = n + 1$, $C = 1$, and $\delta = 1$.
- **Formalization**: Adding the hypothesis `∀ n, α ≠ (a n : ℝ) / (b n : ℝ)` yields a sound theorem (`irrational_of_rational_approx`), proved by the paper's argument.

### 3. Growth rate of `b_n` in the proof of irrationality of `e` (Section 5, `main.tex:449-461`)

- **Compiled statement**: In the proof of the third Proposition of Section 5 ("$e$ is irrational with $\delta = 1$"), the recurrence $(N^2 + 2(2n + 3)(n + 2) N - (n + 1)(n + 2)) b_n = 0$ is used to claim that $1 / 4^n \le C' / |b_n|$ for some constant $C'$, and hence that $|a_n + b_n e^{-1}| \le C' / |b_n|$ and $|a_n / b_n + e^{-1}| \le C' / |b_n|^{1 + \delta}$ with $\delta = 1$ for the sequences $a_n, b_n$ arising from $I(n) = \int_0^1 (x(1 - x))^n e^{-x}\,dx = a_n + b_n e^{-1}$.
- **Note**: The root $N = 1/4$ of $4N - 1 = 0$ governs the minimal solution $I(n)$ of the recurrence, whereas the dominant integer solution $b_n$ grows superexponentially: `four_pow_mul_factorial_sq_le_abs_eulerB_succ` proves $|b_{n + 1}| \ge 4^n (n!)^2$ for all $n$. Meanwhile, `eulerIntegral_ge_subinterval` proves $I(n) \ge \frac{1}{2e}(3/16)^n$. Thus $|b_n| / 4^n \to \infty$ and $I(n)|b_n| \to \infty$, so neither $1 / 4^n \le C' / |b_n|$ nor $|a_n + b_n e^{-1}| \le C' / |b_n|$ (equivalently $|a_n / b_n + e^{-1}| \le C' / |b_n|^2$) holds for any constant $C'$.
- **Formal counterexamples**: `Papers.arxiv_2102_10170.not_one_div_four_pow_le_div_abs_eulerB`, `Papers.arxiv_2102_10170.tendsto_eulerIntegral_mul_abs_eulerB_atTop`, and `Papers.arxiv_2102_10170.not_abs_eulerA_add_eulerB_exp_le_div_abs_eulerB` in [`EulerIrrationality.lean`](Papers/arxiv_2102_10170/EulerIrrationality.lean).
- **Formalization**: The conclusions of the Proposition remain true. Because $0 < I(n) = a_n + b_n e^{-1} \le (1 - e^{-1}) / 4^n \to 0$, the direct linear-form criterion (`irrational_of_linear_form_tendsto_zero`) immediately yields the irrationality of $e^{-1}$ (`irrational_exp_neg_one`) and hence of $e$ (`irrational_exp_one`) from the paper's integral sequence without any upper bound on $|b_n|$. From the irrationality of $e$, Dirichlet's approximation theorem then gives both the irrationality exponent lower bound $\mu(e) \ge 2$ (`two_le_irrationalityExponent_exp_one`) and the existence of integer sequences witnessing $\delta = 1$ (`exists_rational_approx_delta_one_exp_one`).

## Source & Attribution

- **Title**: *Integral Recurrences from A to Z*
- **Author(s)**: Robert Dougherty-Bliss
- **Copyright**: Copyright © 2021 Robert Dougherty-Bliss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.10170 (`arXiv:2102.10170v1`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

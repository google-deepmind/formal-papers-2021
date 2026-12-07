# Some new properties on degenerate Bell polynomials (`arXiv:2108.06260`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seongho Park, *Some new properties on degenerate Bell polynomials* (`main.tex`).

## Formalization Notes

Notes on statement hypotheses and typographical misprints in Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seongho Park, *Some new properties on degenerate Bell polynomials* (`main.tex`, `arXiv:2108.06260`).

### 1. Non-vanishing denominator condition in Theorem 12 (`main.tex:464--469`) and Equation `(51)` (`main.tex:472`)

- **Source statement**: In the derivation of Theorem 12 (`main.tex:455`), the factor $(j - m\lambda)_{n - k, \lambda}$ is rewritten as $\frac{(j)_{m + n - k, \lambda}}{(j)_{m, \lambda}}$, yielding
  $$\mathrm{Bel}_{n + m, \lambda}(x) = \sum_{k=0}^{n} \sum_{j=0}^{m} \binom{n}{k} S_{2, \lambda}(m, j) \mathrm{Bel}_{k, \lambda}(x) \frac{(j)_{m + n - k, \lambda}}{(j)_{m, \lambda}} x^j$$
  for all $m, n \ge 0$, together with its specialization at $x = 1$ in Equation `(51)` (`main.tex:472`).
- **Note**: For $m \ge 1$ and $j = 0$, $(0)_{m, \lambda} = 0$ (while $S_{2, \lambda}(m, 0) = 0$). More importantly, for $1 \le j \le m$, $(j)_{m, \lambda} = \prod_{r=0}^{m-1} (j - r\lambda)$ vanishes whenever $j = r\lambda$ for some $0 \le r < m$, and at such parameters $S_{2, \lambda}(m, j)$ can be nonzero. For instance, at $m = 3$, $n = 1$, $\lambda = 2$, $x = 1$, and $j = 2$, we have $(2)_{3, 2} = 2 \cdot 0 \cdot (-2) = 0$ while $S_{2, 2}(3, 2) = -3 \ne 0$, so the ratio $\frac{(2)_{3, 2}}{(2)_{3, 2}}$ is undefined (and under totalized division by zero in $\mathbb{Q}$, the right-hand side evaluates to $-14$, whereas $\mathrm{Bel}_{4, 2}(1) = -5$).
- **Counterexample & Repaired Formalization** (`Papers/arxiv_2108_06260/DegenerateBellIdentities.lean`):
  - `Papers.arxiv_2108_06260.exists_thm12_zero_denom_counterexample` proves that at $(m, n, \lambda, x) = (3, 1, 2, 1)$, $(2)_{3, 2} = 0$, $S_{2, 2}(3, 2) = -3$, $\mathrm{Bel}_{4, 2}(1) = -5$, and the literal fractional sum evaluates to $-14$.
  - `Papers.arxiv_2108_06260.degBell_add_index_divisionFree` proves the unconditional division-free identity (Equation `(48)`) over any commutative ring $A$.
  - `Papers.arxiv_2108_06260.degBell_add_index` and `Papers.arxiv_2108_06260.degBellNumber_add_index` prove the fractional Theorem 12 and Equation `(51)` over any field $K$ under the sharp non-vanishing hypothesis $\forall j \in \{1, \dots, m\},\ (j)_{m, \lambda} \ne 0$.

### 2. Minor typographical misprints in intermediate displays

- **Equation `(51)` (`main.tex:472`)**: Prints $S_{2, j}(m, j)$ in place of $S_{2, \lambda}(m, j)$. Formalized with $S_{2, \lambda}(m, j)$ in `degBellNumber_add_index`.
- **Equation `(54)` (`main.tex:489`)**: Prints $\mathrm{Bel}_{n + k - j, \lambda}(-x)$ in place of $\mathrm{Bel}_{n - k - j, \lambda}(-x)$; the following line (`main.tex:490`) and Theorem 13 (`main.tex:502`) use the intended index $n - k - j$. Formalized with $n - k - j$ in `sum_degStirlingSecond_mul_degDescFactorial_mul_pow`.
- **Equation `(36)` and Theorem 9 (`main.tex:343, 358`)**: Write $\int_0^x \mathrm{Bel}_{n, \lambda}(x)\,dx$, overloading $x$ as both integration variable and upper limit. Formalized with a distinct bound variable $t$ in `integral_degBell`.

## Source & Attribution

- **Title**: *Some new properties on degenerate Bell polynomials*
- **Author(s)**: Taekyun Kim, Dae San Kim, Hyunseok Lee, Seongho Park
- **Copyright**: Copyright © 2021 Taekyun Kim, Dae San Kim, Hyunseok Lee, Seongho Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06260 (`arXiv:2108.06260v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, lemmas, propositions, theorems, corollaries, remarks, and numbered equations `(1)`–`(61)` in `main.tex` (`arXiv:2108.06260`) are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms:

- **Algebraic generality**: Polynomial, Stirling, Bell, and Carlitz degenerate Bernoulli identities are proved over arbitrary commutative rings $A$ (or commutative $\mathbb{Q}$-algebras $R$), generalizing the paper's $\mathbb{R}$-valued statements.
- **Analytic & differential identities**: Convergent Dobinski series, classical $\lambda \to 0$ limits, definite integrals on $[0, x]$ (Theorem 9), and repeated applications of $\frac{d}{dt}$ (Lemma 1) and $x^{1 - \lambda} \frac{d}{dx}$ on $(0, \infty)$ (Theorem 3, Proposition 10, Theorem 11) are proved over $\mathbb{R}$.
- **Theorem 12 & Equation `(51)` domain guard**: Theorem 12 (`main.tex:464--469`) and Equation `(51)` (`main.tex:472`) divide by $(j)_{m, \lambda}$. The formalization provides both the unconditional division-free identity over any commutative ring (`degBell_add_index_divisionFree`) and the fractional identity over any field $K$ under the non-vanishing hypothesis $\forall j \in \{1, \dots, m\},\ (j)_{m, \lambda} \ne 0$ (`degBell_add_index`, `degBellNumber_add_index`), together with a compiling counterexample (`exists_thm12_zero_denom_counterexample`) when $(j)_{m, \lambda} = 0$; see `## Formalization Notes`.

## Module Structure

- [`Papers/arxiv_2108_06260.lean`](Papers/arxiv_2108_06260/) — Top-level module re-exporting all six formalization modules.
- [`Papers/arxiv_2108_06260/DegenerateStirling.lean`](Papers/arxiv_2108_06260/DegenerateStirling.lean) — Degenerate rising factorials $\langle x \rangle_{n, \lambda}$, Kim's degenerate Stirling numbers $S_{2, \lambda}(n, k)$ and $S_{1, \lambda}(n, k)$, polynomial basis expansions, two-sided Kronecker orthogonality, and triangular recurrences.
- [`Papers/arxiv_2108_06260/DegenerateAbsStirling.lean`](Papers/arxiv_2108_06260/DegenerateAbsStirling.lean) — Degenerate absolute Stirling numbers $\genfrac{[}{]}{0pt}{}{n}{k}_\lambda$, sign relation with $S_{1, \lambda}(n, k)$, rising-factorial expansions, recurrence, $\lambda \to 0$ limits, and integer separation witnesses.
- [`Papers/arxiv_2108_06260/DegenerateBell.lean`](Papers/arxiv_2108_06260/DegenerateBell.lean) — Degenerate Bell polynomials $\mathrm{Bel}_{n, \lambda}(X)$ and numbers $\mathrm{Bel}_{n, \lambda}$, Dobinski-type series, exponential-Bell sums $S_{n, \lambda}$, Theorems 2, 4, 5, Equation `(29)`, Remark 6, and Corollary 7.
- [`Papers/arxiv_2108_06260/DegenerateBellIdentities.lean`](Papers/arxiv_2108_06260/DegenerateBellIdentities.lean) — Theorem 8 (binomial addition), Equation `(39)` (finite-difference formula), Theorem 12 and Equation `(51)` (index-addition formulas and zero-denominator counterexample), Theorem 13, and Equation `(60)` (monomial inversion).
- [`Papers/arxiv_2108_06260/DegenerateBernoulliIntegral.lean`](Papers/arxiv_2108_06260/DegenerateBernoulliIntegral.lean) — Carlitz's degenerate Bernoulli numbers $\beta_{n, \lambda}$ (Equations `(3)`–`(4)`) and Theorem 9 (polynomial antiderivative and definite integral $\int_0^x \mathrm{Bel}_{n, \lambda}(t)\,dt$).
- [`Papers/arxiv_2108_06260/DegenerateDifferentialOperators.lean`](Papers/arxiv_2108_06260/DegenerateDifferentialOperators.lean) — Lemma 1 (Equation `(15)`), Equation `(34)`, Theorem 11, Equation `(17)`, Theorem 3 (Equation `(22)`), Equations `(44)`–`(45)`, and Proposition 10 (Equation `(41)`).

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2108_06260` | Module |
|:--- |:--- |:--- |
| Eqs. `(1)`–`(2)` (`86--94`) | `degenerateDescFactorial`, `Real.degenerateExp` (imported) | `DegenerateStirling` |
| Eqs. `(3)`–`(4)` (`95--102`) | `degBernoulliSeries`, `degBernoulliSeries_mul_degExp_sub_one`, `degBernoulli`, `degBernoulli_zero_left`, `tendsto_degBernoulli_zero` | `DegenerateBernoulliIntegral` |
| Eqs. `(5)`–`(6)` (`103--111`) | `descPochhammer_eq_sum_signedStirlingFirst`, `X_pow_eq_sum_stirlingSecond_descPochhammer` (imported) | `DegenerateStirling` |
| Eq. `(7)` (`112--115`) | `degStirlingFirst`, `descPochhammer_eq_sum_degStirlingFirst`, `descPochhammer_eval_eq_sum_degStirlingFirst` | `DegenerateStirling` |
| Eq. `(8)` (`116--119`) | `degStirlingSecond`, `degDescPochhammer_eq_sum_degStirlingSecond`, `degDescFactorial_eq_sum_degStirlingSecond` | `DegenerateStirling` |
| Eq. `(9)` (`120--129`) | `degAscFactorial`, `degAscPochhammer`, `degAbsStirlingFirst`, `ascPochhammer_eq_sum_degAbsStirlingFirst`, `ascPochhammer_eval_eq_sum_degAbsStirlingFirst` | `DegenerateStirling`, `DegenerateAbsStirling` |
| Eqs. `(10)`–`(14)` (`130--154`) | `degBellPoly`, `degBell`, `degBellNumber`, `degBell_zero_left`, `tendsto_degBell_zero`, `hasSum_degBell_dobinski`, `tsum_degBell_dobinski` | `DegenerateBell` |
| **Lemma 1**, Eq. `(15)` (`166--171`) | `iteratedDeriv_exp_mul_degenerateExp` | `DegenerateDifferentialOperators` |
| Eq. `(17)` (`178`) | `degEulerOp_iter_exp_mul` | `DegenerateDifferentialOperators` |
| Eqs. `(18)`–`(19)`, `(23)`–`(24)` (`180--187, 228--239`) | `degBellExpSum`, `exp_mul_degBellNumber_eq_degBellExpSum`, `degBellExpSum_zero`..`degBellExpSum_three` | `DegenerateBell` |
| **Theorem 2** (`205--210`) | `degBellNumber_succ` | `DegenerateBell` |
| **Theorem 3**, Eq. `(22)` (`222--227`) | `degEulerOp_iter_exp`, `hasSum_degEulerOp_iter_exp`, `degEulerOp_iter_exp_eq_tsum` | `DegenerateDifferentialOperators` |
| **Theorem 4** (`257--263`) | `degBellPoly_succ_eq_derivative_add`, `degBell_succ_eq_deriv_add` | `DegenerateBell` |
| Eq. `(29)` (`273`) | `derivative_degBellPoly` | `DegenerateBell` |
| **Theorem 5** (`286--291`) | `degBellPoly_succ`, `degBell_succ` | `DegenerateBell` |
| **Remark 6** (`293--304`) | `remark6_degBellPoly_decomp`, `nsmul_degBellPoly_eq_sum` | `DegenerateBell` |
| **Corollary 7** (`312--317`) | `X_mul_derivative_degBellPoly` | `DegenerateBell` |
| Eq. `(34)` (`326`) | `degEulerOp_rpow_mul_degBell_mul_exp` | `DegenerateDifferentialOperators` |
| **Theorem 8** (`335--340`) | `degBell_add`, `degBellPoly_add` | `DegenerateBellIdentities` |
| **Theorem 9**, Eqs. `(36)`–`(37)` (`341--361`) | `degBellAntiderivPoly`, `derivative_degBellAntiderivPoly`, `integral_degBell` | `DegenerateBernoulliIntegral` |
| Eq. `(39)` (`369--372`) | `sum_choose_neg_one_pow_mul_degDescFactorial`, `inv_factorial_mul_sum_choose_neg_one_pow_mul_degDescFactorial` | `DegenerateBellIdentities` |
| **Proposition 10**, Eq. `(41)` (`385--391`) | `prop10_degEulerOp_iter_exp_rpow` | `DegenerateDifferentialOperators` |
| Eq. `(43)` (`402`) | `degStirlingSecond_succ_succ`, `degStirlingSecond_succ_eq_ite` | `DegenerateStirling` |
| **Theorem 11** (`407--413`) | `degEulerOp_iter_eq_sum` | `DegenerateDifferentialOperators` |
| Eqs. `(44)`–`(45)` (`431--438`) | `degEulerOp_iter_rpow`, `degEulerOp_iter_mul` | `DegenerateDifferentialOperators` |
| **Theorem 12**, Eqs. `(48)`, `(50)`–`(51)` (`452--473`) | `degBell_add_index_divisionFree`, `degBell_add_index`, `degBellNumber_add_index` | `DegenerateBellIdentities` |
| **Theorem 13** (`499--504`) | `sum_degStirlingSecond_mul_degDescFactorial_mul_pow` | `DegenerateBellIdentities` |
| Eq. `(56)` (`508`) | `neg_one_pow_mul_degStirlingFirst_eq_degAbsStirlingFirst`, `degStirlingFirst_eq_neg_one_pow_mul_degAbsStirlingFirst` | `DegenerateAbsStirling` |
| Eq. `(58)` (`519`) | `ascPochhammer_eval_eq_sum_signed_degStirlingFirst` | `DegenerateAbsStirling` |
| Eq. `(60)` (`529`) | `X_pow_eq_sum_degBellPoly_mul_degStirlingFirst`, `pow_eq_sum_degBell_mul_degStirlingFirst`, `pow_eq_sum_degBell_mul_degAbsStirlingFirst` | `DegenerateBellIdentities` |
| Recurrence after Eq. `(61)` (`541`) | `degAbsStirlingFirst_succ_succ`, `degAbsStirlingFirst_succ_eq_ite` | `DegenerateAbsStirling` |

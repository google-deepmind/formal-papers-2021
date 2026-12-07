# Weighted Sylvester Sums on the Frobenius Set (`arXiv:2105.08274v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takao Komatsu and Yuan Zhang, *Weighted Sylvester sums on the Frobenius
set* (`arXiv:2105.08274v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Scope & Summary of Results

This formalization covers all definitions, lemmas, theorems, corollaries, remarks, and numerical
evaluations in Sections 1–4 of `arXiv:2105.08274v1` inside `namespace Papers.arxiv_2105_08274`:

1. **Definitions & Rødseth Decomposition (`Papers/arxiv_2105_08274/Defs.lean`)**:
   - The set $\mathrm{NR}(a, b)$ of positive integers not representable as $s a + t b$ ($s, t \in
     \mathbb{N}$) defined on `AddSubmonoid.numericalGaps`, finiteness and Frobenius-number bounds
     ($n \le a b - a - b$), weighted Sylvester sums
     $S_m^{(\lambda)}(a, b) = \sum_{n \in \mathrm{NR}(a, b)} \lambda^{n-1} n^m$, $a \leftrightarrow
     b$ symmetry (`nonrepresentableSet_comm`, `nonrepresentableFinset_comm`, `sylvesterSum_comm`),
     the alternating sum relation $T_m(a, b) = -S_m^{(-1)}(a, b)$, and Rødseth's difference and
     residue-class decompositions (`mem_nonrepresentableSet_iff_rodseth_sub`,
     `mem_nonrepresentableSet_iff_rodseth`, `sylvesterSum_eq_double_sum`).
2. **Gap Polynomial & Brown–Shiue Identity (`Papers/arxiv_2105_08274/GapPolynomial.lean`)**:
   - Representation count $r(n)$, gap generating polynomial $f(X)$, bridges to
     `AddSubmonoid.gapPolynomial` and `AddSubmonoid.gapPowerSum` (including Sylvester's 1884 formula
     $S_0^{(1)}(a, b) = (a - 1)(b - 1)/2$ in `sylvesterSum_zero_one`), Stirling-number derivative
     expansion $S_m^{(\lambda)}(a, b) = \sum_{k=1}^m \genfrac{\{}{\}}{0pt}{}{m}{k} \lambda^{k-1}
     f^{(k)}(\lambda)$ (`sylvesterSum_eq_sum_stirlingSecond_mul_derivative`), and specializations
     for $m \in \{1, 2, 3, 4, 5\}$.
   - **Lemma 1** (`brownShiue_poly_identity`, `eval_sylvesterGapPoly_eq_div`), the sum form
     `eval_brownShiueNumPoly_eq_sum`, the denominator derivative `eval_derivative_brownShiueDenPoly`,
     and the repaired second-derivative quotient rule `eval_iterate_two_derivative_of_mul_eq` (see
     `## Formalization Notes`).
3. **Explicit Rational Formulas for $m = 1$ (`Papers/arxiv_2105_08274/SmallMFormula.lean`)**:
   - Repaired evaluated derivative `eval_derivative_brownShiueNumPoly` for $g'(\lambda)$ and formal
     counterexample (`printed_derivative_brownShiueNumPoly_counterexample`) for the printed exponent
     on line 161 (see `## Formalization Notes`).
   - **Theorem 1** (`sylvesterSum_one`) & **Corollary 1** (`sylvesterSum_one_two`): explicit closed
     form for $S_1^{(\lambda)}(a, b)$ and its $\lambda = 2$ specialization, the explicit enumeration
     `nonrepresentableFinset_three_seventeen`, the exact evaluation $S_1^{(2)}(3, 17) = 37515351605$,
     repaired exact evaluations at $(a, b) = (3, 17)$ for
     $\lambda \in \{5, 1/2, -1, -5/3, \sqrt{2}, -\sqrt{2}\}$, and a formal counterexample
     (`printed_sylvesterSum_three_seventeen_counterexample`) for the six printed values on
     lines 198–202 (see `## Formalization Notes`).
4. **Explicit Second-Order Rational Formulas (`Papers/arxiv_2105_08274/SecondOrderFormula.lean`)**:
   - Repaired explicit closed forms for $S_2^{(\lambda)}(a, b)$ (`sylvesterSum_two`) and
     $f''(\lambda)$ (`eval_iterate_two_derivative_sylvesterGapPoly`), together with formal
     counterexamples at $(a, b, \lambda) = (2, 3, 2)$ (`printed_sylvesterSum_two_counterexample`,
     `printed_deriv_two_sylvesterGapPoly_counterexample`) for the two printed Section 3 displays
     (see `## Formalization Notes`).
5. **Apostol–Bernoulli Stirling Formulas & Generating Series (`Papers/arxiv_2105_08274/ApostolGenFun.lean`)**:
   - Stirling-number representations of Apostol–Bernoulli numbers
     (`apostolBernoulliNumber_eq_sum_stirlingSecond`), polynomials
     (`apostolBernoulli_eq_sum_stirlingSecond`), and Stirling numbers of the second kind
     (`stirlingSecond_eq_sum_choose`), low-index values
     $\mathcal{B}_0(\lambda), \dots, \mathcal{B}_5(\lambda)$ and $B_0, \dots, B_6$, the analytic
     convergence-disk counterexample (`printed_apostol_convergence_disk_counterexample`; see
     `## Formalization Notes`), the repaired analytic generating-function convergence theorems on
     pole-free disks around $z = 0$ (`hasSum_apostolBernoulli_eval_of_ne_one`,
     `hasSum_apostolBernoulliNumber_of_ne_one`, `hasSum_apostolBernoulli_eval_real_of_pos`,
     `hasSum_apostolBernoulliNumber_real_of_pos`, `hasSum_apostolBernoulli_eval_one`), and the
     exponential generating function identities (`cleared_sylvesterExpGenSeries_eq`,
     `apostol_sylvesterExpGenSeries_eq`).
6. **Apostol–Bernoulli Formulas for General $m$ (`Papers/arxiv_2105_08274/ApostolFormula.lean`)**:
   - **Theorem 2** (`sylvesterSum_eq_apostolBernoulli`): general closed form for
     $S_m^{(\lambda)}(a, b)$ when $\lambda \neq 0$, $\lambda^a \neq 1$, and $\lambda^b \neq 1$,
     its $m = 1$ reduction to Theorem 1 (`sylvesterSum_eq_apostolBernoulli_one_eq_sylvesterSum_one`),
     and concrete $(2, 3)$ verification (`sylvesterSum_two_three_two_apostolBernoulli_eq_one`).
   - Coprimality root-of-unity remark (`eq_one_of_pow_eq_one_of_coprime`), **Theorem 3**
     (`sylvesterSum_eq_bernoulli_apostolBernoulli`) and its symmetric $\lambda^b = 1$ counterpart
     (`sylvesterSum_eq_bernoulli_apostolBernoulli_right`) together with
     `sylvesterSum_two_three_one_bernoulli_apostolBernoulli_eq_one`, plus the classical
     Brown–Shiue (1993) and Rødseth (1994) formulas $S_1^{(1)}(a, b)$ (`sylvesterSum_one_one`)
     and $S_2^{(1)}(a, b)$ (`sylvesterSum_two_one`).
   - Odd-power Euler polynomial specialization (`apostolBernoulliNumber_neg_one_pow_of_odd`),
     **Corollary 2** (`sylvesterSum_neg_one_one_of_even_odd`,
     `sylvesterSum_neg_one_two_of_even_odd`), explicit enumeration of $\mathrm{NR}(4, 11)$
     (`nonrepresentableFinset_four_eleven`), and the concrete evaluations
     $S_1^{(-1)}(4, 11) = 80$ and $S_2^{(-1)}(4, 11) = 1870$.

## Formalization Notes

All references below are to the compiled LaTeX source of Takao Komatsu and Yuan Zhang, *Weighted
Sylvester sums on the Frobenius set*, `arXiv:2105.08274v1` (`main.tex`).

## Source & Attribution

- **Title**: Weighted Sylvester sums on the Frobenius set
- **Authors**: Takao Komatsu, Yuan Zhang
- **Source**: [arXiv:2105.08274](https://arxiv.org/abs/2105.08274) (`arXiv:2105.08274v1`, submitted 2021-05-18)
- **Source License**: [CC0 1.0 Universal (Public Domain Dedication)](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Provenance**: The Lean 4 formalization modules in `Papers/arxiv_2105_08274/` and the accompanying documentation (`README.md`) are an AI-generated Lean 4 formalization adapted from `arXiv:2105.08274v1`. No endorsement by the original authors is implied, and the formalization is provided without warranty of any kind.

## 1. Exponent slip in the intermediate expression for $g'(\lambda)$

- **Source location**: `arXiv:2105.08274v1`, Section 2, intermediate display for $g'(\lambda)$
  (`main.tex`, lines 160–163).
- **Note**: In the first numerator term of $g'(\lambda)$, the printed formula writes
  $-(a + b)\lambda^{a + b + 1}$ instead of $-(a + b)\lambda^{a + b - 1}$ (while the subsequent
  display for $S_1^{(\lambda)}(a, b)$ on lines 166–169 uses the intended identity).
- **Counterexample**: At $(a, b, \lambda) = (2, 3, 2)$ over $\mathbb{Q}$, $g'(2) = 17$, whereas
  the printed expression evaluates to $-63$. This discrepancy is formalized in
  `Papers.arxiv_2105_08274.printed_derivative_brownShiueNumPoly_counterexample`
  (`Papers/arxiv_2105_08274/SmallMFormula.lean`).
- **Formalized statement**: Formalized for all $a \ge 1$, $b \in \mathbb{N}$, $\lambda \ne 1$, and
  $\lambda^a \ne 1$ in `Papers.arxiv_2105_08274.eval_derivative_brownShiueNumPoly`
  (`Papers/arxiv_2105_08274/SmallMFormula.lean`).

## 2. Numerical evaluations of $S_1^{(\lambda)}(3, 17)$ for $\lambda \in \{5, 1/2, -1, -5/3, \pm\sqrt{2}\}$

- **Source location**: `arXiv:2105.08274v1`, Section 2, unnumbered display (`main.tex`, lines 197–203).
- **Note**: While the explicit evaluation $S_1^{(2)}(3, 17) = 37515351605$ (lines 190–194) is
  exact, the six subsequent values printed in lines 198–202 do not match $S_1^{(\lambda)}(3, 17) =
  \sum_{n \in \mathrm{NR}(3, 17)} \lambda^{n-1} n$ over the $16$ nonrepresentable positive integers
  $\mathrm{NR}(3, 17) = \{1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 19, 22, 25, 28, 31\}$:
  - $\lambda = 5$ (line 198): printed $900879734470832437423896$; true value
    $29081116749318487066136$.
  - $\lambda = 1/2$ (line 199): printed $\frac{8822132865}{1073741824}$; true value
    $\frac{3242812223}{1073741824}$.
  - $\lambda = -1$ (line 200): printed $408$; true value $8$.
  - $\lambda = -5/3$ (line 201): printed $\frac{760508529478902941119864}{205891132094649}$; true
    value $\frac{24148853362728398417944}{205891132094649}$.
  - $\lambda = \pm\sqrt{2}$ (line 202): printed $34250061 \pm 6965604\sqrt{2}$; true value
    $1129197 \pm 255082\sqrt{2}$.
- **Counterexample**: All six inequalities are formalized jointly in
  `Papers.arxiv_2105_08274.printed_sylvesterSum_three_seventeen_counterexample`
  (`Papers/arxiv_2105_08274/SmallMFormula.lean`).
- **Amended statements**: Proved for each weight in
  `sylvesterSum_three_seventeen_five`, `sylvesterSum_three_seventeen_half`,
  `sylvesterSum_three_seventeen_neg_one`, `sylvesterSum_three_seventeen_neg_five_thirds`,
  `sylvesterSum_three_seventeen_sqrt_two`, and `sylvesterSum_three_seventeen_neg_sqrt_two`
  (`Papers/arxiv_2105_08274/SmallMFormula.lean`).

## 3. Algebraic slips in the Section 3 displays for $f''(x)$, $f''(\lambda)$, and $S_2^{(\lambda)}(a, b)$

- **Source location**: `arXiv:2105.08274v1`, Section 3, unnumbered displays (`main.tex`, lines 212,
  229–232, and 234–237).
- **Note**:
  1. On line 212, the second term of the quotient rule for $f''(x)$ prints
     $2 g'(x) h'(x) + h(x)''(x)$ instead of $2 g'(x) h'(x) + g(x) h''(x)$ (repaired in
     `Papers.arxiv_2105_08274.eval_iterate_two_derivative_of_mul_eq`,
     `Papers/arxiv_2105_08274/GapPolynomial.lean`).
  2. On line 231, the final term of $f''(\lambda)$ prints
     $\frac{2 (\lambda^{ab} - 1) X_1}{\lambda^3 (\lambda^a - 1)^3 (\lambda^b - 1)^3}$ instead of
     $\frac{2 (\lambda^{ab} - 1) X_1^2}{\lambda^2 (\lambda^a - 1)^3 (\lambda^b - 1)^3}$.
  3. On lines 234–237, the printed display for $S_2^{(\lambda)}(a, b)$ reads
     $$-\frac{\lambda + 1}{(\lambda - 1)^2} +
     \frac{a^2 b^2 \lambda^{ab - 1}}{(\lambda^a - 1)(\lambda^b - 1)} -
     \frac{2 a b \lambda^{ab} X_1 + (\lambda^{ab} - 1) X_2}{\lambda (\lambda^a - 1)^2 (\lambda^b - 1)^2} +
     \frac{2 (\lambda^{ab} - 1) X_1}{\lambda^2 (\lambda^a - 1)^3 (\lambda^b - 1)^3},$$
     containing three slips: $(\lambda - 1)^2$ instead of $(\lambda - 1)^3$ in the first term,
     $X_1$ instead of $X_1^2$ in the last numerator, and $\lambda^2$ instead of $\lambda$ in the
     last denominator.
- **Counterexamples**: For $(a, b, \lambda) = (2, 3, 2)$ over $\mathbb{Q}$, $f''(2) = 0$ whereas the
  printed line 231 display evaluates to $-2720 / 49$
  (`Papers.arxiv_2105_08274.printed_deriv_two_sylvesterGapPoly_counterexample`), and
  $S_2^{(2)}(2, 3) = 1$ whereas the printed lines 234–237 display evaluates to $-5391 / 49$
  (`Papers.arxiv_2105_08274.printed_sylvesterSum_two_counterexample`), both in
  `Papers/arxiv_2105_08274/SecondOrderFormula.lean`.
- **Amended statements**:
  $$f''(\lambda) = -\frac{2}{(\lambda - 1)^3} +
  \frac{a b (a b - 1) \lambda^{ab - 2}}{(\lambda^a - 1)(\lambda^b - 1)} -
  \frac{2 a b \lambda^{ab} X_1}{\lambda^2 (\lambda^a - 1)^2 (\lambda^b - 1)^2} -
  \frac{(\lambda^{ab} - 1)(X_2 - X_1)}{\lambda^2 (\lambda^a - 1)^2 (\lambda^b - 1)^2} +
  \frac{2 (\lambda^{ab} - 1) X_1^2}{\lambda^2 (\lambda^a - 1)^3 (\lambda^b - 1)^3},$$
  $$S_2^{(\lambda)}(a, b) = -\frac{\lambda + 1}{(\lambda - 1)^3} +
  \frac{a^2 b^2 \lambda^{ab - 1}}{(\lambda^a - 1)(\lambda^b - 1)} -
  \frac{2 a b \lambda^{ab} X_1 + (\lambda^{ab} - 1) X_2}{\lambda (\lambda^a - 1)^2 (\lambda^b - 1)^2} +
  \frac{2 (\lambda^{ab} - 1) X_1^2}{\lambda (\lambda^a - 1)^3 (\lambda^b - 1)^3},$$
  proved for all coprime positive integers $a, b$ and all $\lambda \neq 0$ with $\lambda^a \neq 1$
  and $\lambda^b \neq 1$ in
  `Papers.arxiv_2105_08274.eval_iterate_two_derivative_sylvesterGapPoly` and
  `Papers.arxiv_2105_08274.sylvesterSum_two` (`Papers/arxiv_2105_08274/SecondOrderFormula.lean`).

## 4. Generating-series convergence disk and minor typographical slips in Section 4

- **`main.tex`, lines 255 and 260 (``, ``)**: The
  analytic generating-series definitions quote the convergence disk $|z + \log \lambda| < 2\pi$
  (from Apostol 1951). Because $\lambda e^z - 1 = 0$ at $z = -\log \lambda$ when $\lambda \ne 1$,
  that disk contains the pole at $z = -\log \lambda$, and the true disk of convergence around
  $z = 0$ has radius $\min_{k \in \mathbb{Z}} |-\log \lambda + 2\pi i k|$ (so $|z| < |\log \lambda|$
  for positive real $\lambda \ne 1$). For $\lambda = 2$, both $z = 1$ and the pole $z = -\log 2$
  satisfy $|z + \log 2| < 2\pi$, yet $2 e^{-\log 2} - 1 = 0$ and $\sum_{n=0}^\infty
  \mathcal{B}_n(2) / n!$ diverges, formalized in
  `Papers.arxiv_2105_08274.printed_apostol_convergence_disk_counterexample`
  (`Papers/arxiv_2105_08274/ApostolGenFun.lean`). The repaired analytic generating-function
  convergence theorems hold on every pole-free disk $\|z\| < R$ around $z = 0$ over $\mathbb{C}$
  (`hasSum_apostolBernoulli_eval_of_ne_one`, `hasSum_apostolBernoulliNumber_of_ne_one`), on the
  sharp real interval $|t| < |\log \lambda|$ for $\lambda > 0$, $\lambda \ne 1$
  (`hasSum_apostolBernoulli_eval_real_of_pos`, `hasSum_apostolBernoulliNumber_real_of_pos`), and
  on $\|z\| < 2\pi$ at $\lambda = 1$ (`hasSum_apostolBernoulli_eval_one`), all in
  `Papers/arxiv_2105_08274/ApostolGenFun.lean`, while the algebraic generating-series results in
  `ApostolGenFun.lean` and `ApostolFormula.lean` use formal power series and do not depend on the
  analytic disk bound.
- **`main.tex`, line 258**: Refers to $\mathcal{B}_n(x, 1)$ as "the classical Bernoulli numbers"
  rather than "the classical Bernoulli polynomials" (verified over formal power series in
  `PaperLib/NumberTheory/BernoulliPolynomial/ApostolBernoulli.lean`).
- **`main.tex`, line 276 (``)**: The outer sum upper limit is truncated as
  `\sum_{k=1}` instead of `\sum_{k=1}^n`, and the same condition `(n \ge 0)` applies at $n = 0$
  where the sum is empty ($\mathcal{B}_0(x, \lambda) = 0$); formalized with upper bound $n$ in
  `Papers.arxiv_2105_08274.apostolBernoulli_eq_sum_stirlingSecond`
  (`Papers/arxiv_2105_08274/ApostolGenFun.lean`).
- **`main.tex`, line 324**: In the intermediate generating-series product leading to Theorem 2
  (``), the second series is written $\sum_{j=0}^\infty \mathcal{B}_j(\lambda^b) b^i \frac{z^j}{j!}$
  with exponent $b^i$ instead of $b^j$; the subsequent lines (lines 325–326) and the statement of
  Theorem 2 (`Papers.arxiv_2105_08274.sylvesterSum_eq_apostolBernoulli`) use the intended
  exponent $b^{m-i+1}$ and hold as stated.
- **`main.tex`, line 375**: The remark following Theorem 3 (``) states
  $\mathcal{B}_n((-1)^a) = -n E_{n-1}(0)/2$ for $n \ge 0$; at $n = 0$ the index $n - 1$ is
  $-1$ (where the factor $n = 0$ makes the product vanish, matching $\mathcal{B}_0(-1) = 0$), and
  for all $n \ge 1$ the formula holds literally
  (`Papers.arxiv_2105_08274.apostolBernoulliNumber_neg_one_pow_of_odd`).

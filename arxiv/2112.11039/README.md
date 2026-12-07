# Formalization of *A finite sum involving generalized falling factorial polynomials and degenerate Eulerian polynomials* (`arXiv:2112.11039v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Taekyun Kim and
Dae San Kim, *A finite sum involving generalized falling factorial polynomials and degenerate
Eulerian polynomials*, `arXiv:2112.11039v1` (`main.tex`).
Sections 1 and 2 (equations `(1)`–`(35)` and Theorems 1–5), together with Theorem 6, Theorem 9,
and Theorem 10 in Section 3, hold as stated under the paper's standing conventions (in particular
$\mathbb{N} = \{1, 2, 3, \dots\}$). Three algebraic discrepancies in Section 3 of
`arXiv:2112.11039v1` are noted below along with real counterexamples satisfying all standing
assumptions and the corresponding amended statements proved in
`Papers/arxiv_2112_11039/DegenerateEulerian.lean`.

---

### 1. Theorem 8 (Section 3, p. 5, lines 362–367; eq. `(41)`, line 358 of `arXiv:2112.11039v1`)

#### Source statement
For $m, n \ge 1$, Theorem 8 states
$$\sum_{k=1}^{m} (k)_{n,\lambda} x^{k}
  = \frac{x A_{n,\lambda}(x)}{(1-x)^{n+1}}
    - x^{m+2} \sum_{l=0}^{n} \binom{n}{l} (m+1)_{n-l,\lambda} \frac{A_{l,\lambda}(x)}{(1-x)^{l+1}}.$$

#### Discrepancy analysis
In line 357 of equation `(41)`, the proof applies the iterated operator
$x^{n\lambda} (x^{1-\lambda} \frac{d}{dx})^{n}$ to the product $x^{m+1} \cdot \frac{1}{1-x}$ by
the Leibniz rule:
$$x^{n\lambda} \left(x^{1-\lambda} \frac{d}{dx}\right)^{n} \frac{x^{m+1}}{1-x}
  = \sum_{l=0}^{n} \binom{n}{l} (m+1)_{n-l,\lambda} x^{m+1}
      \cdot x^{l\lambda} \left(x^{1-\lambda} \frac{d}{dx}\right)^{l} \frac{1}{1-x}.$$
Equation `(39)` gives
$x^{l\lambda} (x^{1-\lambda} \frac{d}{dx})^{l} \frac{1}{1-x} = \frac{x A_{l,\lambda}(x)}{(1-x)^{l+1}}$
for positive integers $l \ge 1$, whereas at $l = 0$ one has
$x^{0} (x^{1-\lambda} \frac{d}{dx})^{0} \frac{1}{1-x} = \frac{1}{1-x} = \frac{A_{0,\lambda}(x)}{1-x}$
without the extra factor of $x$. Applying the $l \ge 1$ formula to the $l = 0$ summand multiplies
that term by $x$, so the printed right-hand side exceeds $\sum_{k=1}^{m} (k)_{n,\lambda} x^{k}$ by
$$\frac{(m+1)_{n,\lambda} x^{m+1}}{1-x} - \frac{(m+1)_{n,\lambda} x^{m+2}}{1-x}
  = (m+1)_{n,\lambda} x^{m+1},$$
and therefore equals $\sum_{k=1}^{m+1} (k)_{n,\lambda} x^{k}$ rather than
$\sum_{k=1}^{m} (k)_{n,\lambda} x^{k}$.

#### Counterexample and amended statements
- **Counterexample (`theorem8_printed_counterexample`)**: At $\lambda = \frac{1}{3} \in \mathbb{R}$,
  $m = 1$, $n = 1$, and $x = \frac{1}{2} \in (-1, 1) \subseteq \mathbb{R}$ (so $|x| < 1$ and every
  power series in equations `(36)` and `(39)`–`(41)` converges absolutely), the left-hand side is
  $\frac{1}{2}$ while the printed right-hand side evaluates to $1 \ne \frac{1}{2}$. The exact
  difference identity over any field for $x \ne 1$ is recorded in `printed_theorem8_rhs_sub_lhs`.
- **Repaired Leibniz-split form (`sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ`
  and `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ_real`)**: Separating
  the $l = 0$ summand in equation `(41)` yields, for $m, n \ge 1$ and $x \ne 1$,
  $$\sum_{k=1}^{m} (k)_{n,\lambda} x^{k}
    = \frac{x A_{n,\lambda}(x)}{(1-x)^{n+1}}
      - \frac{(m+1)_{n,\lambda} x^{m+1}}{1-x}
      - x^{m+2} \sum_{l=1}^{n} \binom{n}{l} (m+1)_{n-l,\lambda}
          \frac{A_{l,\lambda}(x)}{(1-x)^{l+1}}.$$
- **Repaired Chu–Vandermonde form (`sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly`
  and `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_real`)**: Expanding
  $(m + j + 1)_{n,\lambda} = \sum_{l=0}^{n} \binom{n}{l} (m)_{n-l,\lambda} (j+1)_{l,\lambda}$
  yields the compact equivalent identity, valid for $n \ge 1$, all $m \ge 0$, and $x \ne 1$,
  $$\sum_{k=1}^{m} (k)_{n,\lambda} x^{k}
    = \frac{x A_{n,\lambda}(x)}{(1-x)^{n+1}}
      - x^{m+1} \sum_{l=0}^{n} \binom{n}{l} (m)_{n-l,\lambda}
          \frac{A_{l,\lambda}(x)}{(1-x)^{l+1}}.$$

---

### 2. Theorem 11 (Section 3, p. 6, lines 418–423; eq. `(46)`, line 412 of `arXiv:2112.11039v1`)

#### Source statement
For integers $j, m \ge 0$, Theorem 11 states
$${m+1 \brack j+1}_{\lambda}
  = \sum_{k=j}^{m} \binom{k}{j}
      \left\{ {m \brack k}_{\lambda} \langle 1 \rangle_{k-j,\lambda}
        - \lambda (k+1) {m+1 \brack k+2}_{\lambda} \langle 1 \rangle_{k-j,\lambda} \right\}.$$

#### Discrepancy analysis
In passing from line 410 to line 412 of equation `(46)`, the factor
$$\frac{1}{x} \langle x \rangle_{k+1,\lambda}
  = \frac{1}{x} \cdot x (x + \lambda) (x + 2\lambda) \cdots (x + k\lambda)
  = \langle x + \lambda \rangle_{k,\lambda}$$
was written as $\langle x + 1 \rangle_{k,\lambda}$. By the Chu–Vandermonde identity for rising
degenerate factorials, $\langle x + \lambda \rangle_{k,\lambda}
= \sum_{j=0}^{k} \binom{k}{j} \langle \lambda \rangle_{k-j,\lambda} \langle x \rangle_{j,\lambda}$,
so the factor multiplying ${m+1 \brack k+2}_{\lambda}$ in the second summand is
$\langle \lambda \rangle_{k-j,\lambda}$ rather than $\langle 1 \rangle_{k-j,\lambda}$. The two
expressions coincide when $\lambda \in \{0, 1\}$ (and when $k = j$), which masks the difference at
the classical specializations $\lambda = 0$ and $\lambda = 1$, but they diverge for general
$\lambda \in \mathbb{R}$ once $m \ge j + 1$ and $m \ge 2$.

#### Counterexample and amended statement
- **Counterexample (`theorem11_printed_counterexample`)**: At $\lambda = 2 \in \mathbb{R}$,
  $m = 2$, and $j = 0$, one has $\langle x \rangle_{3} = \langle x \rangle_{3,2}
  - 3 \langle x \rangle_{2,2}$, so ${3 \brack 1}_{2} = 0$, whereas the printed right-hand side
  evaluates to $6 - 5 + 3 = 4 \ne 0$.
- **Amended statement (`unsignedDegStirlingFirst_succ_succ_eq_sum` and
  `unsignedDegStirlingFirst_succ_succ_eq_sum_real`)**: For every commutative ring $R$, every
  $\lambda \in R$, and all integers $j, m \ge 0$,
  $${m+1 \brack j+1}_{\lambda}
    = \sum_{k=j}^{m} \binom{k}{j}
        \left\{ {m \brack k}_{\lambda} \langle 1 \rangle_{k-j,\lambda}
          - \lambda (k+1) {m+1 \brack k+2}_{\lambda} \langle \lambda \rangle_{k-j,\lambda} \right\}.$$

---

### 3. Remark 7(b) (Section 3, p. 5, lines 340–343 of `arXiv:2112.11039v1`)

#### Source statement
Remark 7(b) states that from Theorem 10, $A_{n,\lambda}(t)$ has degree $n - 1$ for $n \ge 1$, and
concludes that
$$\left\langle \begin{matrix} n \\ n \end{matrix} \right\rangle_{\lambda}
  = \sum_{k=0}^{n+1} (-1)^{k} \binom{n+1}{k} (n - k + 1)_{n,\lambda} = 0$$
for any $\lambda$ and $n \ge 1$.

#### Discrepancy analysis
The upper bound $\deg A_{n,\lambda}(t) \le n - 1$ and the displayed vanishing identity
$\langle \begin{smallmatrix} n \\ n \end{smallmatrix} \rangle_{\lambda} = 0$ hold unconditionally
for every $\lambda$ and every $n \ge 1$. However, by Theorem 10, the coefficient of $t^{n-1}$ in
$A_{n,\lambda}(t)$ is
$$\left\langle \begin{matrix} n \\ n - 1 \end{matrix} \right\rangle_{\lambda}
  = \langle 1 \rangle_{n,\lambda} = \prod_{j=0}^{n-1} (1 + j\lambda),$$
which vanishes whenever $\lambda = -1/j$ for some $1 \le j \le n - 1$. At those exceptional real
values of $\lambda$ (for $n \ge 2$), $A_{n,\lambda}(t)$ has degree strictly smaller than $n - 1$.

#### Counterexample and sharp statements
- **Counterexample (`degenerateEulerianPoly_neg_one_two_counterexample`)**: At
  $\lambda = -1 \in \mathbb{R}$ and $n = 2$, $A_{2,-1}(X) = 2 \in \mathbb{R}[X]$ is a nonzero
  constant polynomial of degree $0 \ne 2 - 1$.
- **Unconditional bound and top-index vanishing (`natDegree_degenerateEulerianPoly_le`,
  `degenerateEulerianNumber_self`)**: Over any commutative ring $R$, for all $\lambda \in R$ and
  $n \ge 1$, $\mathrm{natDegree}\, A_{n,\lambda} \le n - 1$ and
  $\langle \begin{smallmatrix} n \\ n \end{smallmatrix} \rangle_{\lambda} = 0$.
- **Exact degree condition (`degenerateEulerianNumber_pred`, `natDegree_degenerateEulerianPoly`,
  `degree_degenerateEulerianPoly`)**: For $n \ge 1$, the coefficient of $X^{n-1}$ in
  $A_{n,\lambda}(X)$ is $\langle 1 \rangle_{n,\lambda}$, and whenever
  $\langle 1 \rangle_{n,\lambda} \ne 0$, $A_{n,\lambda}(X)$ has exact degree $n - 1$.

## Source & Attribution

- **Title**: *A finite sum involving generalized falling factorial polynomials and degenerate Eulerian polynomials*
- **Authors**: Taekyun Kim, Dae San Kim
- **Source**: https://arxiv.org/abs/2112.11039 (`arXiv:2112.11039v1`, submitted 2021-12-21; DOI: `10.1142/S0218348X22401910`)
- **Copyright**: Copyright © 2021 Taekyun Kim, Dae San Kim. Retained under the Creative Commons Attribution 4.0 International License.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of `CC BY 4.0`, the source work is provided as-is and without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2112_11039/` (together with `Papers/arxiv_2112_11039.lean`, and `README.md`) constitute an AI-generated formalization adapted from `arXiv:2112.11039v1`; no endorsement by the original authors or licensors is implied.

---

## Mathematical Scope

This directory formalizes `arXiv:2112.11039v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero megatheorems.

- **Section 1 (Introduction and preliminaries, equations `(1)`–`(16)`)**: generalized falling and
  rising factorials $(x)_{n,\lambda}$ and $\langle x \rangle_{n,\lambda}$ on commutative rings,
  formal and real degenerate exponentials $e_\lambda^x(t)$, transition degenerate Stirling numbers
  of the first kind $S_{1,\lambda}(n, k)$, unsigned degenerate Stirling numbers of the first kind
  ${n \brack k}_\lambda$, degenerate Stirling numbers of the second kind $S_{2,\lambda}(n, k)$,
  degenerate $\lambda$-binomial coefficients $\binom{x}{n}_\lambda$, degenerate Bernoulli
  polynomials and numbers $\beta_{n,\lambda}(x)$ and $\beta_{n,\lambda}$, degenerate
  Frobenius–Euler polynomials and numbers $H_{n,\lambda}(x \mid u)$ and $H_{n,\lambda}(u)$
  ($u \ne 1$), and classical $\lambda = 0$ / $\lambda \to 0$ specializations.
- **Section 2 (Finite sums of generalized falling factorials, equations `(17)`–`(35)` and
  Theorems 1–5)**: general weighted finite sums $\sum_{k=\alpha}^m (k)_{\alpha,\lambda} a_k$
  in terms of $S_{2,\lambda}(\alpha, k)$ (Theorem 1), unweighted evaluations via binomial
  coefficients and shifted degenerate Stirling numbers (Theorems 2 and 3, plus the
  $\lambda$-binomial sum `(23)`), degenerate Bernoulli difference evaluation (equation `(30)` and
  Theorem 4), and geometric-weight evaluations $\sum_{k=\alpha}^m (k)_{\alpha,\lambda} x^k$ via
  degenerate Frobenius–Euler polynomials (Theorem 5), proved both over general algebraic carriers
  and specialized to $\mathbb{R}$ and $\mathbb{C}$.
- **Section 3 (Degenerate Eulerian polynomials and numbers, equations `(36)`–`(46)`, Theorem 6,
  Remark 7, and Theorems 8–11)**: rational/power-series definition of $A_{n,\lambda}(x)$ (both in
  formal power series $R\llbracket X \rrbracket$ and as convergent real Taylor series on $|x| < 1$),
  explicit coefficient formula via degenerate Eulerian numbers
  $\langle \begin{smallmatrix} n \\ m \end{smallmatrix} \rangle_\lambda$ (Theorem 6), comparison
  with Carlitz's polynomial $E_{n,\lambda}(x)$ and degree/leading-coefficient analysis (Remark 7),
  finite power-weighted falling-factorial sums via $A_{l,\lambda}(x)$ (Theorem 8, repaired in both
  Leibniz-split and Chu–Vandermonde forms), exponential generating function (Theorem 9), polynomial
  recurrence (Theorem 10), and recurrence for unsigned degenerate Stirling numbers of the first
  kind ${m+1 \brack j+1}_\lambda$ (Theorem 11, repaired with $\langle \lambda \rangle_{k-j,\lambda}$).

Three minor statement discrepancies in Section 3 of `arXiv:2112.11039v1` (Theorem 8, Theorem 11,
and the exact-degree remark in Remark 7(b)) are documented with real counterexamples and sharp
amended theorems in `## Formalization Notes`.

---

## Module Layout

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_11039.lean` | Umbrella | Re-exports all paper modules with top-level summary |
| `Papers/arxiv_2112_11039/Preliminaries.lean` | Section 1 (`(1)`–`(7)`, `(12)`–`(16)`, `(22)`, `(24)`, `(26)`, `(27)`, `(33)`) | Rising degenerate factorials, transition degenerate Stirling numbers, $\lambda$-binomials, degenerate Bernoulli & Frobenius–Euler polynomials |
| `Papers/arxiv_2112_11039/FallingFactorialSums.lean` | Section 2 (`(17)`–`(35)`, Theorems 1–5) | Weighted, unweighted, Bernoulli, and Frobenius–Euler falling-factorial summation identities |
| `Papers/arxiv_2112_11039/DegenerateEulerian.lean` | Section 1 (`(8)`–`(11)`) & Section 3 (`(36)`–`(46)`, Theorem 6, Remark 7, Theorems 8–11) | Degenerate Eulerian polynomials & numbers, EGF, recurrences, and verified repairs/counterexamples |

---

## Theorem Correspondence

All paper declarations reside in `namespace Papers.arxiv_2112_11039`.

| Source Item (`arXiv:2112.11039v1`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Theorem 1 | `sum_Icc_degenerateDescFactorial_mul`, `sum_Icc_degenerateDescFactorial_mul_real` | `FallingFactorialSums.lean` |
| Theorem 2 | `sum_Icc_degenerateDescFactorial_eq_choose`, `sum_Icc_degenerateDescFactorial_eq_choose_real` | `FallingFactorialSums.lean` |
| Theorem 3 | `sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ`, `sum_Icc_degenerateDescFactorial_eq_degStirlingSecond_succ_real` | `FallingFactorialSums.lean` |
| Theorem 4 | `degBernoulli_sub_div_eq_sum_degStirlingSecond`, `degBernoulli_sub_div_eq_sum_degStirlingSecond_real`, `sum_Icc_degenerateDescFactorial_eq_degBernoulli`, `sum_Icc_degenerateDescFactorial_eq_degBernoulli_real` | `FallingFactorialSums.lean` |
| Theorem 5 | `sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler`, `sum_Icc_degenerateDescFactorial_mul_pow_eq_degFrobeniusEuler_complex`, `degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond`, `degFrobeniusEuler_sub_div_eq_sum_degStirlingSecond_complex` | `FallingFactorialSums.lean` |
| Theorem 6 | `degenerateEulerianPoly_eq_sum`, `eval_degenerateEulerianPoly_eq_sum`, `eval_degenerateEulerianPoly_eq_sum_real` | `DegenerateEulerian.lean` |
| Remark 7(a)–(b) | `carlitzDegenerateEulerianPoly_eq_X_mul`, `natDegree_degenerateEulerianPoly_le`, `degenerateEulerianNumber_self`, `degenerateEulerianNumber_pred`, `degree_degenerateEulerianPoly`, `degenerateEulerianPoly_neg_one_two_counterexample` | `DegenerateEulerian.lean` |
| Theorem 8 (repaired + counterexample) | `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ`, `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_succ_real`, `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly`, `sum_Icc_degenerateDescFactorial_mul_pow_eq_degenerateEulerianPoly_real`, `printed_theorem8_rhs_sub_lhs`, `theorem8_printed_counterexample` | `DegenerateEulerian.lean` |
| Theorem 9 | `PowerSeries.degEulerianExpSeries_eq`, `PowerSeries.degEulerianExpSeries_eq_real`, `PowerSeries.degEulerianExpSeries_mul_sub_eq_C` | `DegenerateEulerian.lean` |
| Theorem 10 | `degenerateEulerianPoly_eq_sum_lt`, `eval_degenerateEulerianPoly_eq_sum_lt`, `eval_degenerateEulerianPoly_eq_sum_lt_real` | `DegenerateEulerian.lean` |
| Theorem 11 (repaired + counterexample) | `unsignedDegStirlingFirst_succ_succ_eq_sum`, `unsignedDegStirlingFirst_succ_succ_eq_sum_real`, `theorem11_printed_counterexample` | `DegenerateEulerian.lean` |

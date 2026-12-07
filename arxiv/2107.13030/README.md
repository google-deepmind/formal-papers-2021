# One Level Summations for Powers of Fibonacci and Lucas Polynomials (`arXiv:2107.13030v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of **Helmut Prodinger, *One level summations for powers of Fibonacci and Lucas polynomials*** (`arXiv:2107.13030v1`).

## Source & Attribution

- **Title**: *One level summations for powers of Fibonacci and Lucas polynomials*
- **Author**: Helmut Prodinger (Department of Mathematics, University of Stellenbosch)
- **Source**: [https://arxiv.org/abs/2107.13030](https://arxiv.org/abs/2107.13030) (`arXiv:2107.13030`, version `arXiv:2107.13030v1`, 27 July 2021)
- **Copyright**: Copyright © 2021 Helmut Prodinger (retained under the Creative Commons license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind, as set out in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This formalization (`Papers/arxiv_2107_13030.lean`, `Papers/arxiv_2107_13030/*.lean`, and `Papers/arxiv_2107_13030/README.md`) is an AI-generated adapted work translating and formalizing the mathematical definitions, identities, theorems, and derivations of the source preprint in Lean 4.
- **Non-Endorsement**: Nothing in this repository implies endorsement by or affiliation with Helmut Prodinger or the University of Stellenbosch.

## Scope

- **Coverage**: Complete formalization of **Sections 1–3** (100% of mathematical definitions, displayed formulas, Theorem 1, sample derivations, Remark specializations, recursion reductions, and conclusions) of `main.tex` (`arXiv:2107.13030v1`).
- **Carriers & Modeling Notes**:
  - Fibonacci polynomials $F_n(X)$ and companion Lucas polynomials $L_n(X)$ are modeled over arbitrary semirings and commutative rings via `Polynomial.fibonacciPoly` (`PaperLib.NumberTheory.FibonacciPolynomial.Basic`) and `Polynomial.lucasPoly` (`PaperLib.NumberTheory.FibonacciPolynomial.Lucas`), specializing at $X = 1$ to `Nat.fib` and `Nat.lucas` (`PaperLib.Data.Nat.Zeckendorf`) and at $X = 2$ to `Nat.pell` and `Nat.pellLucas`.
  - Rational-function identities dividing by $(x^2 + 4)^d$ or $x^2 + 4$ (Theorem 1, the $F_n^7$ and $F_n^6$ sample computations, and Section 3's product formula for $F_n F_{n+d}$) are proved simultaneously as cleared-denominator polynomial identities in $R[X]$ over any commutative ring $R$, as exact fraction identities in the rational function field `RatFunc K` over any field $K$ (where $X^2 + 4 \ne 0$ unconditionally), as evaluated identities over any field $K$ at $x$ with $x^2 + 4 \ne 0$, unconditionally over $\mathbb{R}$, and specialized at $x = 1$ over $\mathbb{Q}$.
  - Integer exponents $(-1)^{s(n-1)}$ and $(-1)^{d(n-1)}$ for $n \ge 0$ in Theorem 1 are formalized using integer subtraction `((n : ℤ) - 1)` via field `zpow` so that $n = 0$ behaves with exact mathematical signs rather than truncated natural-number subtraction; summation ranges $0 \le s \le d - 1$ are provided both as `Finset.range d` (for all $d \ge 0$) and as `Finset.range (d - 1 + 1)` under $1 \le d$.
  - Three typographical discrepancies in `arXiv:2107.13030v1` (lines 157, 183, and 208) are documented with compiling counterexamples and repaired theorems under [Formalization Notes](#formalization-notes) below.

## Modules

| Module | Coverage |
| :--- | :--- |
| [`Papers/arxiv_2107_13030.lean`](Papers/arxiv_2107_13030/) | Umbrella module re-exporting all submodules |
| [`FibonacciNumbers.lean`](Papers/arxiv_2107_13030/FibonacciNumbers.lean) | Section 1 (lines 90–129): formal and analytic Fibonacci generating functions, binomial sums for $F_{n+1}$, Kuhapatanakul's double sum for $F_{n+1}^2$, and linearizations and single sums for $F_n^2$, $L_n$, and $F_n^3$ |
| [`BinetAndReduction.lean`](Papers/arxiv_2107_13030/BinetAndReduction.lean) | Section 1 (lines 132–145) & Section 2 (lines 147–163): general initial conditions, two-parameter scaling reduction $f_{n+2} = x f_{n+1} + y f_n$, Pell/Pell–Lucas non-vacuity witnesses, characteristic roots, Binet forms, and single-sum binomial expansions of $F_n(x)$ and $L_n(x)$ |
| [`Linearization.lean`](Papers/arxiv_2107_13030/Linearization.lean) | Section 2 (lines 166–210): Theorem 1 ($F_n^{2d+1}$ and $F_n^{2d}$), full step-by-step sample $F_n^7$ and $F_n^6$ derivations, Remark specializations to Fibonacci/Lucas numbers, and odd/even Lucas polynomial and number power linearizations ($L_n^{2d+1}$ and $L_n^{2d}$) |
| [`Conclusion.lean`](Papers/arxiv_2107_13030/Conclusion.lean) | Section 3 (lines 212–219): Binet product formula and single-sum expansions for $F_n F_{n+d}$ and $F_n F_{n+1}$ |

## Paper-to-Lean Correspondence

All paper-specific declarations live inside `namespace Papers.arxiv_2107_13030` (abbreviated below by unqualified names where clear, alongside `Polynomial.fibonacciPoly` and `Polynomial.lucasPoly` from `PaperLib`).

| Paper Item (`main.tex`, `arXiv:2107.13030v1`) | Lean Declaration(s) |
| :--- | :--- |
| Sec. 1, lines 90–93: Generating function $\sum_{n \ge 0} F_n z^n = \frac{z}{1 - z - z^2} = z \sum_{k \ge 0} (z + z^2)^k = \sum_{k \ge 0} z^{k+1}(1 + z)^k$ | `isUnit_one_sub_X_sub_X_sq`, `fibPowerSeries_mul_one_sub`, `fibPowerSeries_eq_X_mul_inv`, `tsum_fib_mul_pow`, `div_one_sub_sub_sq_eq_mul_tsum`, `mul_tsum_add_sq_eq_tsum_pow_succ_mul`, `fib_generating_function_chain`, `tsum_fib_mul_pow_one_third` |
| Sec. 1, lines 94–97: $F_{n+1} = \sum_{k \ge 0} [z^{n-k}](1+z)^k = \sum_{0 \le k \le n} \binom{k}{n-k} = \sum_{0 \le i \le n/2} \binom{n-i}{i}$ | `fib_succ_eq_tsum_coeff`, `fib_succ_eq_sum_coeff_one_add_X_pow`, `fib_succ_eq_sum_choose_sub`, `fib_succ_eq_sum_sub_choose` |
| Sec. 1, lines 100–103: Kuhapatanakul's double sum $F_{n+1}^2 = \sum_{0 \le j \le i \le 2n/3} \binom{i}{j} \binom{2n - 2i - j}{i}$ | `fib_succ_sq_eq_double_sum` |
| Sec. 1, lines 107–110: $F_n^2 = \frac{2}{5} F_{2(n+1)} - \frac{3}{5} F_{2n} - \frac{2}{5}(-1)^n = \frac{L_{2n}}{5} + \frac{2(-1)^{n-1}}{5}$ | `fib_sq_eq_linear_fib`, `fib_sq_eq_lucas_div_five`, `fib_sq_eq_lucas_div_five_of_one_le` |
| Sec. 1, lines 112–119: $L_n$ ($n \ge 1$) and single sum for $F_n^2$ ($n \ge 1$) | `lucas_eq_sum_div_choose`, `fib_sq_eq_single_sum` |
| Sec. 1, lines 120–128: $F_n^3 = \frac{1}{5} F_{3n} - \frac{3}{5}(-1)^n F_n$ and single-sum form | `fib_cube_eq_linear_fib`, `fib_cube_eq_single_sum` |
| Sec. 1, lines 132–144: Fibonacci and Lucas polynomials $F_n(x), L_n(x)$, arbitrary initial conditions, and $f_{n+2} = x f_{n+1} + y f_n$ substitution | `Polynomial.fibonacciPoly`, `Polynomial.lucasPoly`, `two_mul_sol_eq_eval_fibonacciPoly_add_lucasPoly`, `sol_eq_eval_fibonacciPoly_add_lucasPoly`, `sol_twoParam_iff_scaled_oneParam`, `lucasU_neg_eq_pow_mul_eval_fibonacciPoly`, `lucasV_neg_eq_pow_mul_eval_lucasPoly`, `pell_add_two_eq_eval_fibonacciPoly_add_lucasPoly`, `lucasUV_six_neg_nine_eq_three_pow_pell` |
| Sec. 2, lines 149–157: Characteristic roots $\alpha, \beta = \frac{x \pm \sqrt{x^2+4}}{2}$, $\alpha - \beta = \sqrt{x^2+4}$ (repaired), $\alpha \beta = -1$, and Binet forms | `fibonacciRootPos`, `fibonacciRootNeg`, `fibonacciRootPos_sq`, `fibonacciRootNeg_sq`, `fibonacciRootPos_add_fibonacciRootNeg`, `fibonacciRootPos_mul_fibonacciRootNeg`, `fibonacciRootPos_sub_fibonacciRootNeg`, `eval_fibonacciPoly_eq_binet`, `eval_lucasPoly_eq_binet`, `sub_mul_eval_fibonacciPoly_add`, `eval_lucasPoly_add` |
| Sec. 2, lines 158–163: Single-sum expansions of $F_n(x)$ and $L_n(x)$ for $n \ge 1$ | `fibonacciPoly_eq_sum`, `eval_fibonacciPoly_eq_sum`, `coeff_lucasPoly_succ`, `coeff_lucasPoly_sub_two_mul`, `lucasPoly_eq_sum`, `lucasPoly_eq_sum_div`, `eval_lucasPoly_eq_sum_div`, `eval_lucasPoly_four_one_half` |
| Sec. 2, Theorem 1 (lines 166–176) & Remark (lines 196–197): Linearization of $F_n^{2d+1}$ ($n, d \ge 0$) and $F_n^{2d}$ ($n \ge 0, d \ge 1$ and $d \ge 0$) and number specializations | `pow_mul_fibonacciPoly_pow_two_mul_add_one`, `pow_mul_fibonacciPoly_pow_two_mul`, `ratFunc_fibonacciPoly_pow_two_mul_add_one`, `ratFunc_fibonacciPoly_pow_two_mul`, `ratFunc_fibonacciPoly_pow_two_mul_of_one_le`, `eval_fibonacciPoly_pow_two_mul_add_one`, `eval_fibonacciPoly_pow_two_mul`, `eval_fibonacciPoly_pow_two_mul_of_one_le`, `eval_real_fibonacciPoly_pow_two_mul_add_one`, `eval_real_fibonacciPoly_pow_two_mul`, `eval_real_fibonacciPoly_pow_two_mul_of_one_le`, `fib_pow_two_mul_add_one`, `fib_pow_two_mul` |
| Sec. 2, lines 178–195: Sample derivations for $F_n^7$ and $F_n^6$ | `ratFunc_fibonacciPoly_pow_seven`, `eval_real_fibonacciPoly_pow_seven`, `eval_real_fibonacciPoly_pow_seven_binet_step`, `eval_real_fibonacciPoly_pow_seven_binet_chain`, `ratFunc_fibonacciPoly_pow_six`, `eval_real_fibonacciPoly_pow_six`, `eval_real_fibonacciPoly_pow_six_binet_chain` |
| Sec. 2, lines 199–209: Odd and even power linearizations $L_n^{2d+1}$ and $L_n^{2d}$ (repaired index $L_{(2d-2s)n}$) | `lucasPoly_pow_two_mul_add_one`, `eval_real_lucasPoly_pow_two_mul_add_one_binet_chain`, `lucas_pow_two_mul_add_one`, `lucasPoly_pow_two_mul`, `eval_real_lucasPoly_pow_two_mul_binet_chain`, `lucas_pow_two_mul` |
| Sec. 3, lines 212–219: Shifted product $F_n F_{n+d} = \frac{1}{x^2+4} L_{2n+d} - \frac{L_d}{x^2+4}(-1)^n$, special case $F_n F_{n+1}$, and single-sum form | `sub_pow_mul_sub_pow_add_eq`, `mul_fibonacciPoly_mul_fibonacciPoly_add`, `ratFunc_fibonacciPoly_mul_add`, `eval_fibonacciPoly_mul_add`, `eval_real_fibonacciPoly_mul_add`, `mul_fibonacciPoly_mul_fibonacciPoly_succ`, `ratFunc_fibonacciPoly_mul_succ`, `eval_real_fibonacciPoly_mul_succ`, `eval_fibonacciPoly_mul_add_eq_single_sum`, `eval_real_fibonacciPoly_mul_succ_eq_single_sum`, `fib_mul_fib_add_eq_lucas_div_five`, `fib_mul_fib_succ_eq_single_sum`, `fibonacciPoly_three_mul_five_int_check` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2107_13030'
```

## Formalization Notes

### Source Discrepancies and Formalization Notes (`arXiv:2107.13030v1`)

Source: Helmut Prodinger, *One level summations for powers of Fibonacci and Lucas polynomials*, `arXiv:2107.13030v1` (27 July 2021, [https://arxiv.org/abs/2107.13030](https://arxiv.org/abs/2107.13030), `main.tex`).

This note records three typographical discrepancies encountered in Section 2 of `arXiv:2107.13030v1`. For each item, we cite the exact compiled LaTeX location, point to a compiling Lean 4 counterexample on the paper's canonical carriers satisfying all standing assumptions, and give the repaired identity proved in [`BinetAndReduction.lean`](Papers/arxiv_2107_13030/BinetAndReduction.lean) and [`Linearization.lean`](Papers/arxiv_2107_13030/Linearization.lean).

---

### 1. Even-Power Lucas Polynomial Index `L_{(2d+1-2s)n}` vs. `L_{(2d-2s)n}`

- **Compiled source location (`arXiv:2107.13030v1`)**: `main.tex`, Section 2, lines 206–209.
- **Discrepancy**: In the derivation of even powers of Lucas polynomials, lines 206–208 read
  $$\begin{aligned}
  L_n^{2d} &= \sum_{0 \le s \le 2d} \binom{2d}{s} \alpha^{(2d-s)n} \beta^{sn} \\
  &= \sum_{0 \le s \le d-1} \binom{2d}{s} (-1)^{sn} \bigl(\alpha^{(2d-2s)n} + \beta^{(2d-2s)n}\bigr) + \binom{2d}{d} (-1)^{dn} \\
  &= \sum_{0 \le s \le d-1} \binom{2d}{s} (-1)^{sn} L_{(2d+1-2s)n} + \binom{2d}{d} (-1)^{dn}.
  \end{aligned}$$
  The middle step has $\alpha^{(2d-2s)n} + \beta^{(2d-2s)n} = L_{(2d-2s)n}$, whereas the final line writes the odd-exponent index $L_{(2d+1-2s)n}$ carried over from line 203. At $d = 1, n = 1$ in $\mathbb{Z}[X]$, $L_1(X)^2 = X^2$, while the literal line-208 expression gives $L_3(X) - 2 = X^3 + 3X - 2 \ne X^2$ (at $X = 1$, $L_1^2 = 1 \ne 4 - 2 = 2$).
- **Lean counterexamples (`Linearization.lean`)**:
  - `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul_literal_line208_ne` ($d = 1, n = 1$ in $\mathbb{Z}[X]$)
  - `Papers.arxiv_2107_13030.lucas_pow_two_mul_literal_line208_ne` ($d = 1, n = 1, x = 1$ in $\mathbb{Z}$)
- **Repaired statements (`Linearization.lean`)**:
  - `Papers.arxiv_2107_13030.lucasPoly_pow_two_mul` (over any commutative ring $R$, with $L_{(2d-2s)n}(X)$)
  - `Papers.arxiv_2107_13030.eval_real_lucasPoly_pow_two_mul_binet_chain` (three-step real Binet derivation)
  - `Papers.arxiv_2107_13030.lucas_pow_two_mul` (specialization to companion Lucas numbers)

---

### 2. Characteristic Root Difference `\alpha - \beta = \sqrt{x^2 + 1}` vs. `\sqrt{x^2 + 4}`

- **Compiled source location (`arXiv:2107.13030v1`)**: `main.tex`, Section 2, line 157 (following lines 149–155).
- **Discrepancy**: After defining the roots of $\lambda^2 = x \lambda + 1$ as $\alpha, \beta = \frac{x \pm \sqrt{x^2 + 4}}{2}$ (lines 149–152), line 157 states *"Note that $\alpha - \beta = \sqrt{x^2 + 1}$ and $\alpha \beta = -1$."* Direct subtraction gives $\alpha - \beta = \sqrt{x^2 + 4}$, which is strictly greater than $\sqrt{x^2 + 1}$ for every $x \in \mathbb{R}$ (for example, at $x = 1$, $\alpha - \beta = \sqrt{5} \ne \sqrt{2}$). All subsequent denominators in Sections 2 and 3 use the intended identity $(\alpha - \beta)^2 = x^2 + 4$.
- **Lean counterexample (`BinetAndReduction.lean`)**:
  - `Papers.arxiv_2107_13030.fibonacciRootPos_sub_fibonacciRootNeg_ne_sqrt_sq_add_one` (proving `fibonacciRootPos x - fibonacciRootNeg x ≠ Real.sqrt (x ^ 2 + 1)` for all `x : ℝ`)
- **Repaired statements (`BinetAndReduction.lean`)**:
  - `Papers.arxiv_2107_13030.fibonacciRootPos_sub_fibonacciRootNeg` (`fibonacciRootPos x - fibonacciRootNeg x = Real.sqrt (x ^ 2 + 4)`)
  - `Papers.arxiv_2107_13030.fibonacciRootPos_sub_sq` (`(fibonacciRootPos x - fibonacciRootNeg x) ^ 2 = x ^ 2 + 4`)

---

### 3. Omitted Exponent `n` on `\alpha, \beta` in the Intermediate `F_n^7` Pairing Step

- **Compiled source location (`arXiv:2107.13030v1`)**: `main.tex`, Section 2, line 183 (within the sample derivation on lines 180–186).
- **Discrepancy**: In simplifying $-35 \alpha^{4n} \beta^{3n} + 35 \alpha^{3n} \beta^{4n}$ via $\alpha \beta = -1$ in the numerator of $F_n^7$, line 183 writes $-35 (-1)^n \alpha + 35 (-1)^n \beta$ instead of $-35 (-1)^n \alpha^n + 35 (-1)^n \beta^n$. Dividing the literal line-183 numerator by $(\alpha - \beta)(x^2 + 4)^3$ replaces the final term $-35 (-1)^n F_n$ by $-35 (-1)^n$, which differs whenever $F_n(x) \ne 1$ (for example at $x = 1, n = 3$, where $F_3 = 2$ and $F_3^7 = 128 \ne \frac{15965}{125}$). Line 185 immediately restores $-35 (-1)^n F_n$ and holds as stated.
- **Lean counterexample (`Linearization.lean`)**:
  - `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_literal_line183_ne` ($x = 1, n = 3$ in $\mathbb{R}$)
- **Repaired statements (`Linearization.lean`)**:
  - `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_binet_step` and `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven_binet_chain` (paired intermediate Binet numerator with $\alpha^n$ and $\beta^n$, and full four-step chain)
  - `Papers.arxiv_2107_13030.ratFunc_fibonacciPoly_pow_seven` and `Papers.arxiv_2107_13030.eval_real_fibonacciPoly_pow_seven` (confirming line 185)

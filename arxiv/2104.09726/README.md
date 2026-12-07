# Stirling numbers with level $2$ and poly-Bernoulli numbers with level $2$ (`arXiv:2104.09726v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Takao Komatsu, *Stirling numbers with level $2$ and poly-Bernoulli numbers with level $2$* (`arXiv:2104.09726v3`, April 19, 2021).

## Scope

All definitions, explicit formulas, generating-function identities, integral representations, congruences, numerical tables, and von Staudt–Clausen / denominator results in Sections 1–8 of `arXiv:2104.09726v3` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s or external axioms. Section 9 (*Open problems*) consists of informal commentary without formal theorem statements and is excluded. Five minor typographical or algebraic discrepancies in the source preprint are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Stirling numbers with level $2$ and poly-Bernoulli numbers with level $2$*
- **Author(s)**: Takao Komatsu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.09726 (`arXiv:2104.09726v3`); arXiv math.NT (submitted April 19, 2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Sections | Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2104_09726.lean](Papers/arxiv_2104_09726/) | Sections 1–8 | Umbrella re-export module |
| [HigherLevelStirling.lean](Papers/arxiv_2104_09726/HigherLevelStirling.lean) | Section 1 | Combinatorial cycle-minima and block-minima definitions of higher-level Stirling numbers, recurrences, bijections for $s \ge 1$, and $s = 1$ specializations |
| [StirlingIdentities.lean](Papers/arxiv_2104_09726/StirlingIdentities.lean) | Sections 1, 5 | Rising/falling level-$s$ factorial polynomial expansions, signed Stirling numbers, two-sided orthogonality, central factorial polynomial expansions, $T(2n, 2k) = \genfrac{\{}{\}}{0pt}{}{n}{k}_2$, and $\lvert t(2n, 2k) \rvert = \genfrac{[}{]}{0pt}{}{n}{k}_2$ |
| [StirlingExpressions.lean](Papers/arxiv_2104_09726/StirlingExpressions.lean) | Sections 2, 4 | Explicit difference and binomial formulas, $s = 3$ counterexample, Theorem `th:100`, OGF, corrected EGF and $s$-multisection (`th:200`, Remark 2), and $(2\sin(x/2))^{2m}$ expansion |
| [PolyCauchyLevel2.lean](Papers/arxiv_2104_09726/PolyCauchyLevel2.lean) | Sections 3, 4 | $\mathrm{Lif}_{2, k}(z)$, compositional-inverse $\mathrm{arcsinh}(X)$ power series, poly-Cauchy numbers with level $2$, and real convergence on $\lvert x \rvert < 1$ |
| [PolyBernoulliLevel2.lean](Papers/arxiv_2104_09726/PolyBernoulliLevel2.lean) | Sections 3, 4 | Formal level-$2$ polylogarithm and poly-Bernoulli EGF, odd-index vanishing, Theorem `th1`, multinomial formula (`th:exp`), Bernoulli recurrence (`th:relation-bbb`), and small-index evaluations ($0 \le 2n \le 10$) |
| [PolyBernoulliAnalytic.lean](Papers/arxiv_2104_09726/PolyBernoulliAnalytic.lean) | Sections 3, 8 | Complex and real convergence of $\mathrm{Li}_{2, k}(2\sin(z/2)) / (2\sin(z/2))$, $k = 1$ logarithmic closed form, and iterated logarithmic integral representation (`th:iterated`) |
| [PolyCauchyAndDoubleSum.lean](Papers/arxiv_2104_09726/PolyCauchyAndDoubleSum.lean) | Sections 5, 6 | Reciprocal identities between $\mathfrak{C}_{2n}^{(k)}$ and $\mathfrak{B}_{2n}^{(k)}$ (`th:pc2-pb2`, `th:pb2-pc2`), Theorem `th:330` (`b-sum`, `c-sum`), nonnegativity for $k \le 0$, and corrected double summation formula (`th:doublesum`) |
| [CongruencesAndVonStaudt.lean](Papers/arxiv_2104_09726/CongruencesAndVonStaudt.lean) | Sections 7, 8 | Congruences modulo $6$, $5$, $7$, exact values and Table 1 fractional parts for $\mathfrak{B}_{2n}$ ($0 \le 2n \le 20$), level-$2$ von Staudt–Clausen theorem (`th:vs-c`), prime-product denominators, and cosecant-number denominator equality |

## Verification

- All modules opt into Lean's `module` system, build cleanly under `lake build`, and pass `runLinter` (including axiom auditing) and `module-system` checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formalization notes for compiled statements in Takao Komatsu, *Stirling numbers with level $2$ and poly-Bernoulli numbers with level $2$* (`arXiv:2104.09726v3`, `main.tex`). Only active compiled LaTeX statements before `\end{document}` are considered.

### 1. Sign of central factorial numbers of the first kind (`Section 1`, `main.tex` line 96)

- **Printed statement**: The paper writes $\genfrac{[}{]}{0pt}{}{n}{k}_2 = t(2n, 2k)$ where $t(n, k)$ are the central factorial numbers of the first kind (defined by $x^{[n]} = \sum_{k=0}^n t(n, k) x^k$ in Butzer–Schmidt–Stark–Vogt).
- **Discrepancy**: For odd $n - k$, $t(2n, 2k)$ is negative while $\genfrac{[}{]}{0pt}{}{n}{k}_2$ is nonnegative; the exact relation is $t(2n, 2k) = (-1)^{n - k} \genfrac{[}{]}{0pt}{}{n}{k}_2$, i.e., $\lvert t(2n, 2k) \rvert = \genfrac{[}{]}{0pt}{}{n}{k}_2$.
- **Lean counterexample**: [`centralFactorialFirst_four_two_ne_stirlingFirstLevel`](Papers/arxiv_2104_09726/StirlingIdentities.lean) establishes $t(4, 2) = -1 \ne 1 = \genfrac{[}{]}{0pt}{}{2}{1}_2$.
- **Repaired formalization**: [`centralFactorialFirst_two_mul_eq`](Papers/arxiv_2104_09726/StirlingIdentities.lean) and [`natAbs_centralFactorialFirst_two_mul`](Papers/arxiv_2104_09726/StirlingIdentities.lean).

### 2. Lower product index in exponential generating functions (`Section 2`, Theorem `th:200` line 205 and Remark 2 line 221)

- **Printed statements**: Both Theorem `th:200` (line 205, together with lines 234, 253, 255 in its proof) and Remark 2 (line 221) print $\prod_{i=1, i \ne j}^k (j^s - i^s)$ in the denominator of the $j$-th summand.
- **Discrepancy**: The explicit expression (line 152) and proof (lines 231–233) start the denominator product at $i = 0$, and omitting $i = 0$ removes a factor of $j^s$ from every $j$-th denominator. At $s = 1, k = 2, x = 0$ (Theorem `th:200`) and $s = 2, k = 2, z = 0$ (Remark 2), the left-hand side series vanish at $0$, whereas the printed right-hand sides evaluate to $\frac{1}{2}$ and $\frac{1}{4}$ respectively.
- **Lean counterexamples**: [`tsum_stirlingSecondLevel_div_factorial_ne_printed_erase_one`](Papers/arxiv_2104_09726/StirlingExpressions.lean) (Theorem `th:200`) and [`tsum_stirlingSecondLevel_pow_mul_div_factorial_ne_printed_erase_one`](Papers/arxiv_2104_09726/StirlingExpressions.lean) (Remark 2).
- **Repaired formalization**: [`complex_hasSum_stirlingSecondLevel_div_factorial`](Papers/arxiv_2104_09726/StirlingExpressions.lean), [`real_hasSum_stirlingSecondLevel_div_factorial`](Papers/arxiv_2104_09726/StirlingExpressions.lean), [`sum_exp_div_prod_erase_one_eq`](Papers/arxiv_2104_09726/StirlingExpressions.lean), and [`complex_hasSum_stirlingSecondLevel_pow_mul_div_factorial`](Papers/arxiv_2104_09726/StirlingExpressions.lean) using `(Finset.range (k + 1)).erase j` ($i = 0, \dots, k$, $i \ne j$).

### 3. Coefficient of $9^{-k}$ in $\mathfrak{B}_{10}^{(k)}$ (`Section 4`, `main.tex` line 389)

- **Printed statement**: $\mathfrak{B}_{10}^{(k)} = \frac{2}{3^k} - \frac{2040}{5^k} + \frac{105840}{7^k} - \frac{32659200}{9^k} + \frac{3628800}{11^k}$.
- **Discrepancy**: Evaluating Theorem `th1` at $n = 5$ with $\genfrac{\{}{\}}{0pt}{}{5}{4}_2 = 30$ gives $(-1)^{5-4} \cdot 30 \cdot 8! = -1209600$, rather than $-32659200$ (which differs by an extra factor of $27$, while the remaining terms and the $k = 1$ value $\mathfrak{B}_{10} = \frac{6936718}{33}$ on line 759 match $-1209600$).
- **Lean counterexample**: [`polyBernoulliLevel2_ten_ne_printed`](Papers/arxiv_2104_09726/PolyBernoulliLevel2.lean) proves the printed formula fails for every $k \in \mathbb{Z}$.
- **Repaired formalization**: [`polyBernoulliLevel2_ten_right`](Papers/arxiv_2104_09726/PolyBernoulliLevel2.lean) proves $\mathfrak{B}_{10}^{(k)} = \frac{2}{3^k} - \frac{2040}{5^k} + \frac{105840}{7^k} - \frac{1209600}{9^k} + \frac{3628800}{11^k}$.

### 4. Trigonometric factor in the double summation formula (`Section 6`, Theorem `th:doublesum`, `main.tex` lines 608 and 620–622)

- **Printed statement**:
  $$\sum_{n=0}^{\infty} \sum_{k=0}^{\infty} \mathfrak{B}_{2n}^{(-2k)} \frac{x^{2n}}{(2n)!} \frac{y^{2k}}{(2k)!} = \frac{\cos x \cosh y}{2(1 - \cos x)(1 - \cosh 2y) + \cos^2 x}.$$
- **Discrepancy**: Line 620 substitutes $(2\sin(x/2))^2 = 1 - \cos x$ instead of $(2\sin(x/2))^2 = 2(1 - \cos x)$. With the correct identity, the factor $1 - e^{\pm 2y} \cdot 2(1 - \cos x)$ produces $\frac{(2\cos x - 1)\cosh y}{4(1 - \cos x)(1 - \cosh(2y)) + (2\cos x - 1)^2}$ on the convergence domain $\lvert x \rvert < \pi / 3$ and $2 e^{\lvert y \rvert} \lvert \sin(x/2) \rvert < 1$. At $(x, y) = (\pi / 4, 0)$, the series sums to $\frac{1}{\sqrt{2} - 1}$ while the printed formula evaluates to $\sqrt{2}$.
- **Lean counterexample**: [`polyBernoulliLevel2_neg_two_mul_ne_printed`](Papers/arxiv_2104_09726/PolyCauchyAndDoubleSum.lean).
- **Repaired formalization**: [`hasSum_polyBernoulliLevel2_neg_two_mul_double`](Papers/arxiv_2104_09726/PolyCauchyAndDoubleSum.lean), [`hasSum_polyBernoulliLevel2_neg_two_mul_iterated`](Papers/arxiv_2104_09726/PolyCauchyAndDoubleSum.lean), [`tsum_tsum_polyBernoulliLevel2_neg_two_mul`](Papers/arxiv_2104_09726/PolyCauchyAndDoubleSum.lean), and [`tsum_tsum_polyBernoulliLevel2_neg_two_mul_swap`](Papers/arxiv_2104_09726/PolyCauchyAndDoubleSum.lean).

### 5. Bernoulli index in cosecant numbers (`Section 8`, `main.tex` line 775)

- **Printed statement**: Line 775 writes the cosecant numbers as $-2(2^{2n-1} - 1) B_{2^n}$.
- **Discrepancy**: Both the cited references (`\cite{Norlund,Riordan}`) and the denominator coincidence with $\mathfrak{B}_{2n}$ require $B_{2n}$ rather than $B_{2^n}$. At $n = 3$, substituting $B_{2^3} = B_8 = -\frac{1}{30}$ yields denominator $15$, whereas $\mathrm{den}(\mathfrak{B}_6) = 21$.
- **Lean counterexample**: [`den_cosecantTypo_three_ne_den_bernoulliLevel2`](Papers/arxiv_2104_09726/CongruencesAndVonStaudt.lean).
- **Repaired formalization**: [`cosecantNumber`](Papers/arxiv_2104_09726/CongruencesAndVonStaudt.lean) using `_root_.bernoulli (2 * n)` and [`den_cosecantNumber_eq_den_bernoulliLevel2`](Papers/arxiv_2104_09726/CongruencesAndVonStaudt.lean).

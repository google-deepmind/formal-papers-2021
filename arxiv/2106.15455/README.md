# Formalization of *The orthogonal Shmaliy polynomials are Hahn polynomials* (`arXiv:2106.15455v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Enno Diekema's preprint *"The orthogonal Shmaliy polynomials are Hahn polynomials"* (`arXiv:2106.15455v1`, `Ufir.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `Ufir.tex`
(`arXiv:2106.15455v1`, Enno Diekema, *"The orthogonal Shmaliy polynomials are Hahn polynomials"*).
Each item is accompanied by a compiling formal counterexample in
[`Papers/arxiv-2106.15455/ErrataCounterexamples.lean`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) and a proved
corrected statement in the main formalization modules.

1. **Section 2, line 113 (`h_m(n, N)` determinant sum)**:
   The display prints
   $$h_m(n, N) = \sum_{i=0}^m (-1)^i \frac{M^{(m)}_{(i+1),1}(N)}{|H_m(N)|},$$
   omitting the monomial factor $n^i$ present in line 91 ($h_m(n, N) = \sum_{i=0}^m a_{im}(N) n^i$).
   - **Counterexample**: [`erratum_line_113_missing_pow`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) at $m = 1, N = 2, n = 0$ over $\mathbb{Q}$, where the factorless sum equals $0$ while $h_1(0, 2) = 1$.
   - **Formalization**: [`shmaliyPoly`](Papers/arxiv_2106_15455/ShmaliyPolynomials.lean) includes the factor $n^i$.

2. **Section 2, line 118 (moment-vanishing property)**:
   The second display prints
   $$\sum_{n=0}^{N-1} x^q h_m(n, N) = 0 \qquad 1 \le q \le n,$$
   writing the constant/free variable $x$ in place of the summation variable $n$ and the summation index $n$ in place of the polynomial degree $m$ in the upper bound.
   - **Counterexamples**: [`erratum_line_118_constant_x`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) ($m = 1, N = 2, q = 1, x = 1$ gives $\sum_{n=0}^1 1^1 h_1(n, 2) = 1 \ne 0$) and [`erratum_line_118_upper_bound_n`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) ($m = 1, N = 3, q = 2$ gives $\sum_{n=0}^2 n^2 h_1(n, 3) = -1/3 \ne 0$).
   - **Formalization**: [`shmaliyPoly_moment_eq_zero`](Papers/arxiv_2106_15455/ShmaliyPolynomials.lean) proves $\sum_{n=0}^{N-1} n^q h_m(n, N) = 0$ for $1 \le q \le m$.

3. **Section 2, line 131 (squared norm $(d_m)^2$)**:
   The display prints
   $$(d_m)^2 = \frac{(m+1)(N-m-1)}{N(N)_{m+1}} = \frac{(m+1)\Gamma(N-1)\Gamma(N)}{\Gamma(N-m-1)N\Gamma(N+m+1)}.$$
   The second (Gamma-function) expression is exact, whereas the first expression omits the falling-factorial factor $(N - 2)_{m-1} = \Gamma(N - 1)/((N - m - 1)\Gamma(N - m - 1))$ for $m \ge 2$ (so the numerator should be $(m + 1)(N - m - 1)_m = (m + 1)\Gamma(N - 1)/\Gamma(N - m - 1)$).
   - **Counterexample**: [`erratum_line_131_norm_sq`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) at $m = 2, N = 4$ over $\mathbb{Q}$, where the first expression gives $1/160$ while both the Gamma expression and $\sum_{n=0}^3 \rho(n, 4) h_2(n, 4)^2$ equal $1/80$.
   - **Formalization**: [`shmaliyNormSq`](Papers/arxiv_2106_15455/HahnOrthogonality.lean) uses $(m + 1)(N - m - 1)_m / (N (N)_{m+1})$, proved equivalent to the Gamma expression in [`shmaliyNormSq_eq_gamma`](Papers/arxiv_2106_15455/HahnOrthogonality.lean) and to the weighted discrete norm in [`shmaliy_orthogonality_self`](Papers/arxiv_2106_15455/HahnOrthogonality.lean).

4. **Section 2, lines 135–136 (three-term recurrence relation)**:
   The display prints
   $$h_m(n, N) = 2\frac{m^2(2N-1)-(4m^2-1)n}{m(2m-1)(N+m)} h_{m-1}(n, N) - \frac{(2m+1)(N-m)}{(2m-1)(N+m)} h_{m-1}(n, N),$$
   repeating $h_{m-1}(n, N)$ in the second term instead of $h_{m-2}(n, N)$.
   - **Counterexample**: [`erratum_line_136_recurrence`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) at $m = 2, N = 3, n = 0$ over $\mathbb{Q}$, where the printed right-hand side evaluates to $5/6$ while $h_2(0, 3) = 1$.
   - **Formalization**: [`shmaliy_three_term_recurrence`](Papers/arxiv_2106_15455/ShmaliyRecurrence.lean) and [`shmaliyPoly_three_term_recurrence`](Papers/arxiv_2106_15455/ShmaliyRecurrence.lean) use $h_{m-2}(n, N)$ in the second term for $m \ge 2$.

5. **Section 2, lines 143–144 (explicit formula for $h_3(n, N)$)**:
   The display prints
   $$h_3(n, N) = \frac{120(2N-1)n^2 - 140n^3}{N(N+1)(N+2)(N+3)} - \frac{8(2N^3-3N^2+7N-3) + 20(6N^2-6N+5)n}{N(N+1)(N+2)(N+3)},$$
   with a minus sign instead of a plus sign before the constant term $8(2N^3 - 3N^2 + 7N - 3)$.
   - **Counterexample**: [`erratum_line_144_h3_sign`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) at $N = 4, n = 0$ over $\mathbb{Q}$, where the printed expression gives $-1$ while $h_3(0, 4) = 1$.
   - **Formalization**: [`shmaliyHyper22_three`](Papers/arxiv_2106_15455/ShmaliyRecurrence.lean) and [`shmaliyPoly_three`](Papers/arxiv_2106_15455/ShmaliyRecurrence.lean) prove the corrected expression with $+ 8(2N^3 - 3N^2 + 7N - 3)$.

6. **Section 2, lines 201–209 (Hahn polynomial representation of $h_m(n, N)$)**:
   Line 201 omits the $-1$ shift in the argument $y - N - \beta - 1$ of the transformed Hahn polynomial (inherited from Appendix A `(A.1)`), which propagates to lines 205 and 209 as $Q_m(N - n; 0, 1, N - 2)$ instead of $Q_m(N - n - 1; 0, 1, N - 2)$. In addition, line 209 mis-simplifies the prefactor $\frac{(m+1)^2 (-m)_m (N - 1 - m)_m}{N (2)_m (N + 1)_m}$ to $\frac{(m + 1)(N + m + 1)}{N(N + 1)}$ instead of $(-1)^m \frac{(m + 1)(N - 1 - m)_m}{N(N + 1)_m}$ (even with the corrected shift $N - n - 1$, line 209's prefactor evaluates to $-25/6 \ne 5/6$ at $m = 1, N = 3, n = 0$).
   - **Counterexample**: [`erratum_line_209_hahn_shift`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) at $m = 1, N = 3, n = 0$ over $\mathbb{Q}$, where line 209's right-hand side gives $-20/3$ while $h_1(0, 3) = 5/6$.
   - **Formalization**: [`shmaliyHyper22_eq_hahnPoly`](Papers/arxiv_2106_15455/ShmaliyPolynomials.lean) and [`shmaliyHyper22_eq_hahnPoly_of_le`](Papers/arxiv_2106_15455/ShmaliyPolynomials.lean) prove the identity with $Q_m(N - n - 1; 0, 1, N - 2)$ and the prefactor $(-1)^m \frac{(m + 1)(N - 1 - m)_m}{N(N + 1)_m}$.

7. **Section 4, lines 506–510 (frequency-domain integrals on $[0, 2\pi]$)**:
   Lines 506–510 state that both $\int_0^{2\pi} H(e^{j\omega T})\,d(\omega T)$ and $\int_0^{2\pi} |H(e^{j\omega T})|^2\,d(\omega T)$ vanish (from substituting $z = e^{j\omega T}$ without accounting for the $1/(jz)$ Jacobian pole at $z = 0$). For a nonzero causal FIR filter with positive DC gain, neither integral vanishes.
   - **Counterexample**: [`erratum_line_508_freq_integrals`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) at $N = 1, \alpha = 0$, where $\int_0^{2\pi} H(e^{i\theta}, 1, 0)\,d\theta = \pi \ne 0$ and $\int_0^{2\pi} \|H(e^{i\theta}, 1, 0)\|^2\,d\theta = \pi / 2 \ne 0$.
   - **Formalization**: [`integral_hahnFilterFreqResponse`](Papers/arxiv_2106_15455/OrthogonalUfirFilter.lean), [`integral_hahnFilterFreqResponse_ne_zero`](Papers/arxiv_2106_15455/OrthogonalUfirFilter.lean), [`integral_norm_sq_hahnFilterFreqResponse`](Papers/arxiv_2106_15455/OrthogonalUfirFilter.lean), and [`integral_norm_sq_hahnFilterFreqResponse_pos`](Papers/arxiv_2106_15455/OrthogonalUfirFilter.lean) evaluate both integrals exactly and prove their strict positivity for all $N \ge 1$ and $\alpha > -2$.

8. **Appendix A, equation `(A.2)`, line 533**:
   The display prints $\frac{(a)_n(c+d-a-b)_n}{(c)_n}(d)_n$ with $(d)_n$ outside the denominator parentheses instead of $\frac{(a)_n(c+d-a-b)_n}{(c)_n(d)_n}$.
   - **Counterexample**: [`erratum_line_533_thomae_A2`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) at $n = 1, a = 1, b = 1, c = 2, d = 3$ over $\mathbb{Q}$ ($15/2 \ne 5/6$).
   - **Formalization**: [`thomae_A2`](Papers/arxiv_2106_15455/ThomaeTransformations.lean).

9. **Appendix A, equation `(A.5)`, line 536**:
   The second upper parameter of the transformed ${}_3F_2(1)$ is printed as $a + b - c - d - n$, omitting $+ 1$ ($a + b - c - d - n + 1$).
   - **Counterexample**: [`erratum_line_536_thomae_A5`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) at $n = 1, a = 1, b = 1, c = 2, d = 3$ over $\mathbb{Q}$ ($4/3 \ne 5/6$).
   - **Formalization**: [`thomae_A5`](Papers/arxiv_2106_15455/ThomaeTransformations.lean).

10. **Appendix B, rows 4–8 (lines 548–561) and rows 21–24 (lines 586–594)**:
    Rows 4–8 omit the $+1$ shift inherited from `(A.1)` (shifting $x - N - \beta - 1$ to $x - N - \beta$ in rows 4 and 6/7, $N - x - n$ to $N - x - 1 - n$ in row 5, and $-n - x - \alpha - 1$ to $-n - x - \alpha - 2$ in row 8; in addition, row 7 on lines 558–559 duplicates row 6 on lines 556–557 verbatim). Rows 21–24 omit the $+1$ shift inherited from `(A.5)` (shifting $x - N - \beta - 1$ to $x - N - \beta$ in row 21, $-n - x - \alpha - 1$ to $-n - x - \alpha - 2$ in row 22, $-N + x - \beta - 1$ to $-N + x - \beta$ in row 23, and $\beta$ to $\beta - 1$ in row 24).
    - **Counterexamples**: [`erratum_line_549_appendix_B_row4`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) ($0 \ne 1$) and [`erratum_line_588_appendix_B_row21`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) ($2 \ne 1$) at $n = 1, x = 0, \alpha = 0, \beta = 0, N = 2$ over $\mathbb{Q}$.
    - **Formalization**: [`hahn_transform_4`](Papers/arxiv_2106_15455/HahnTransformations.lean)–[`hahn_transform_8`](Papers/arxiv_2106_15455/HahnTransformations.lean) and [`hahn_transform_21`](Papers/arxiv_2106_15455/HahnTransformations.lean)–[`hahn_transform_24`](Papers/arxiv_2106_15455/HahnTransformations.lean).

## Source & Attribution

- **Title**: *The orthogonal Shmaliy polynomials are Hahn polynomials*
- **Author(s)**: Enno Diekema
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2106.15455 (`arXiv:2106.15455v1`); arXiv math.CA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Paper Section | Key Formalized Contents |
|:--- |:--- |:--- |
| [`ThomaeTransformations.lean`](Papers/arxiv_2106_15455/ThomaeTransformations.lean) | Appendix A | Terminating ${}_3F_2(1)$ and ${}_2F_1(z)$ series, all seven Thomae transformations `(A.1)`–`(A.7)`, Pfaff's transformation, and terminating ${}_2F_1$ reversal. |
| [`HahnTransformations.lean`](Papers/arxiv_2106_15455/HahnTransformations.lean) | Sec. 4 & Appendix B | Discrete Hahn polynomials $Q_n(x; \alpha, \beta, N)$, weight $w(x; \alpha, \beta, N)$, normalization ratio $k_n / h_n$, and all 32 transformations of Appendix B. |
| [`ShmaliyPolynomials.lean`](Papers/arxiv_2106_15455/ShmaliyPolynomials.lean) | Section 2 | Power sums $c_k(N)$ and Bernoulli polynomial identity, Hankel matrix $H_m(N)$, Shmaliy polynomials $h_m(n, N)$, unbiasedness and moment vanishing, and ${}_3F_2(1)$ forms `(2.1)` and `(2.2)`. |
| [`HahnOrthogonality.lean`](Papers/arxiv_2106_15455/HahnOrthogonality.lean) | Section 2 | Discrete orthogonality of Hahn polynomials, equivalence between Hankel-determinant and ${}_3F_2(1)$ Shmaliy polynomials, and discrete orthogonality and squared norm $(d_m)^2$ of $h_m(n, N)$. |
| [`ShmaliyRecurrence.lean`](Papers/arxiv_2106_15455/ShmaliyRecurrence.lean) | Section 2 | Corrected three-term recurrence relation and explicit low-degree formulas for $h_0, h_1, h_2, h_3$. |
| [`ShmaliyTransferFunction.lean`](Papers/arxiv_2106_15455/ShmaliyTransferFunction.lean) | Section 3 | UFIR transfer function $H_m(z, N)$, intermediate forms `(3.1)` and `(3.2)`, Pfaff and reversal reductions, Jacobi polynomial representation, and frequency response $z = e^{j\omega T}$. |
| [`OrthogonalDerivative.lean`](Papers/arxiv_2106_15455/OrthogonalDerivative.lean) | Section 4 (Thm. 4.1) | Dominated-convergence proof of $\lim_{\delta \downarrow 0} D_\delta^n[f](x) = f^{(n)}(x)$ for continuous orthogonal polynomials. |
| [`OrthogonalUfirFilter.lean`](Papers/arxiv_2106_15455/OrthogonalUfirFilter.lean) | Section 4 | Discrete Hahn low-pass UFIR filter `(4.1)`, special cases $\beta = 0$ and $\alpha = 0, 1$, transfer functions `(4.2)`–`(4.4)` and `(4.5)`, Jacobi polynomial form, DC/Nyquist limits `(4.6)`, rational forms for $\alpha = 0, 1, 2$, and exact frequency integrals on $[0, 2\pi]$. |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean) | Formalization notes & Witnesses | Formal counterexamples on `ℚ`, `ℝ`, `ℂ` for all discrepancies in `arXiv:2106.15455v1`, plus intended-domain joint-satisfiability witnesses. |

## Formalization Context

- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
- **Preprint formalization notes**: Several typographical and algebraic slips in `arXiv:2106.15455v1` (such as omitted $+1$ shifts in `(A.5)` and Appendix B, a repeated $h_{m-1}$ index in the Section 2 recurrence, a sign discrepancy in $h_3(n, N)$, and the non-vanishing frequency integrals in Section 4) are documented with formal counterexamples and adjusted formulations in `## Formalization Notes` and [`ErrataCounterexamples.lean`](Papers/arxiv_2106_15455/ErrataCounterexamples.lean).
- **Numerical illustrations**: Figures 1–4 (`plot1`, `plot2`, `plot5`, `plot6`) in Sections 3 and 4 are numerical plots illustrating filter magnitude responses and floating-point precision loss at small $\omega T$; they do not introduce additional mathematical definitions or theorem statements.

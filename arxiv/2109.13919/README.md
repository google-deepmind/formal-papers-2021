# A Remark on Mathieu's Series (`arXiv:2109.13919v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Affouf, *A Remark on Mathieu's Series* (`arXiv:2109.13919v1`, 2021-09-22), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following mathematical discrepancies were identified while formalizing M. Affouf, *A Remark on Mathieu's Series* (`arXiv:2109.13919v1`, `main.tex`). Each item lists the compiled source location, the discrepancy under the paper's standing assumptions, the compiling Lean counterexample on canonical carriers, and the proved amended theorem.

### 1. Normalization Factor in the Historical Display `` (`main.tex`, line 42)

- **Source statement (`arXiv:2109.13919v1`, `main.tex`, lines 41–44, ``)**:
  $$\sum_{n=1}^{\infty} \frac{2n}{(n^2 + h)^2} < \frac{1}{2h} \qquad (h > 0).$$
- **Note**: Mathieu's 1890 inequality has right-hand side $\frac{1}{h}$ when written with $2n$ in the numerator, equivalent to $F(h) = \sum_{n=1}^{\infty} \frac{n}{(n^2 + h)^2} < \frac{1}{2h}$ as stated immediately below in `` (line 49). With $\frac{1}{2h}$ on the right-hand side and $2n$ in the numerator, the inequality fails e.g. at $h = 1 > 0$, where $2 F(1) > \frac{2}{3} > \frac{1}{2}$.
- **Lean counterexample**: `Papers.arxiv_2109_13919.not_tsum_two_mul_lt_one_div_two_mul_one` and `Papers.arxiv_2109_13919.not_forall_pos_tsum_two_mul_lt_one_div_two_mul` (`IntegralBounds.lean`).
- **Formalized statement**: `Papers.arxiv_2109_13919.tsum_two_mul_lt_one_div` (`IntegralBounds.lean`), proving $\sum_{n=0}^{\infty} \frac{2(n + 1)}{((n + 1)^2 + h)^2} < \frac{1}{h}$ for all $h > 0$, alongside `Papers.arxiv_2109_13919.mathieuSeries_lt_one_div_two_mul` (``, line 49).

### 2. Intermediate Derivative and Maclaurin Expressions for $f(x) = (x / (e^x - 1))'$ (`main.tex`, lines 91–92, 104, 110)

- **Source statements (`arXiv:2109.13919v1`, `main.tex`, `` lines 91–92, line 104, and line 110)**:
  - Line 91 prints $f'(x) = \frac{2x e^x}{(e^x - 1)^3} - \frac{x e^x + 2e^x}{(e^x - 1)^2}$.
  - Line 92 prints $f''(x) = \frac{-6x e^{3x}}{(e^x - 1)^4} - \frac{6x e^{2x} + 6e^{2x}}{(e^x - 1)^3} - \frac{x e^x + 3e^x}{(e^x - 1)^2}$.
  - Line 104 combines $f''(x)$ over $(e^x - 1)^4$ as $\frac{(3 - x)e^{2x} - 4x e^x - x - 3}{(e^x - 1)^4}$.
  - Line 110 expands the numerator as $(3 - x)e^{2x} - 4x e^x - x - 3 = -\frac{x^5}{10}\left[1 + x + \frac{23}{126}x^2 + \frac{1}{14}x^3 + \cdots\right]$.
- **Note**: Differentiating $f(x) = \frac{1}{e^x - 1} - \frac{x e^x}{(e^x - 1)^2}$ (line 90, which is exact) for $x \neq 0$ yields $e^{2x}$ rather than $e^x$ in the first numerator of $f'(x)$, a plus sign rather than a minus sign before $\frac{6x e^{2x} + 6e^{2x}}{(e^x - 1)^3}$ in $f''(x)$, an overall factor of $e^x$ multiplying $(3 - x)e^{2x} - 4x e^x - x - 3$ in line 104, and Maclaurin expansion $-\frac{x^5}{30}\left[1 + x + \frac{23}{42}x^2 + \frac{3}{14}x^3 + \cdots\right]$ (leading coefficient $-\frac{1}{30}$ rather than $-\frac{1}{10}$). None of these intermediate algebraic typos affect the qualitative sign $f''(x) < 0$ for all $x > 0$ (line 112), the limit $\lim_{x \to 0} f'(x) = \frac{1}{6}$ (line 120), the integration-by-parts formula `` (line 98), or the main two-sided bounds in lines 115, 123, and 128.
- **Lean counterexamples**:
  - `Papers.arxiv_2109_13919.deriv_bernoulliQuotientDeriv_log_two_ne_printed` (at $x = \log 2 > 0$, line 91),
  - `Papers.arxiv_2109_13919.deriv_deriv_bernoulliQuotientDeriv_log_two_ne_printed_three_terms` (at $x = \log 2 > 0$, line 92),
  - `Papers.arxiv_2109_13919.deriv_deriv_bernoulliQuotientDeriv_ne_printed_single_frac` (for all $x > 0$, line 104),
  - `Papers.arxiv_2109_13919.not_tendsto_bernoulliNumerator_div_pow_five_neg_one_tenth` (as $x \to 0^+$, line 110),
  all in `IntegralBounds.lean`.
- **Amended theorems**: `Papers.arxiv_2109_13919.deriv_bernoulliQuotientDeriv_eq`, `Papers.arxiv_2109_13919.deriv_deriv_bernoulliQuotientDeriv_eq_three_terms`, `Papers.arxiv_2109_13919.deriv_deriv_bernoulliQuotientDeriv_eq`, `Papers.arxiv_2109_13919.hasSum_bernoulliNumerator_taylor`, and `Papers.arxiv_2109_13919.tendsto_bernoulliNumerator_div_pow_five` (`IntegralBounds.lean`).

### 3. Odd- vs. Even-Zeta Identification in the Small-Parameter Expansion and Lower Bound (`main.tex`, lines 134–173)

- **Source statements (`arXiv:2109.13919v1`, `main.tex`, lines 134–139, 150–173)**:
  - The Lemma (lines 134–139, repeated in lines 158–168) states that for small $h > 0$,
    $$\sum_{n=1}^{\infty} \frac{n}{(n^2 + h)^2} = \sum_{n=1}^{\infty} \frac{(-1)^{n+1}}{(2n - 1)!}\,\zeta(2n)\,h^{n-1} = \frac{\pi^2}{6} - \frac{\pi^4}{90 \cdot 3!} h + \frac{\pi^6}{945 \cdot 5!} h^2 - \cdots,$$
    obtained from the Bose–Einstein integral expansion in lines 146–148 via line 153 ($2 F(h) = \zeta(2) - \frac{h}{3!}\zeta(4) + \cdots$), and line 173 concludes $F(h) > \frac{\pi^2}{6}$ for small $h > 0$.
- **Note**: While the sine-Taylor Bose–Einstein integral expansion of $2 F(h)$ in lines 146–148 holds on $|h| < 1$, the Bose–Einstein moment formula is $\int_0^\infty \frac{x^{2n}}{e^x - 1}\,dx = \Gamma(2n + 1)\,\zeta(2n + 1) = (2n)!\,\zeta(2n + 1)$ rather than $\zeta(2n)$ (line 150), and passing from $2 F(h)$ in line 153 to $F(h)$ in line 159 also drops the factor of $2$. Substituting $(2n)!\,\zeta(2n + 1)$ and dividing by $2(2n - 1)!$ gives the odd-zeta series $\sum_{n=1}^{\infty} (-1)^{n+1} n\,\zeta(2n + 1)\,h^{n-1}$ for $|h| < 1$. In particular, $F(h)$ is strictly decreasing on $[0, \infty)$ with $F(0) = \zeta(3) < \frac{5}{4} < \frac{\pi^2}{6}$, so $F(h) < \frac{\pi^2}{6}$ for every $h \ge 0$, while the alternating odd-zeta series yields the genuine small-$h$ lower bound $F(h) > \zeta(3) - 2\zeta(5)h$ for all $h > 0$.
- **Lean counterexamples** (`ZetaExpansion.lean`):
  - `Papers.arxiv_2109_13919.integral_sq_div_exp_sub_one_ne_riemannZeta_two_re` (counterexample to $\int_0^\infty \frac{x^2}{e^x - 1}\,dx = \mathrm{Re}\,\zeta(2)$ at $n = 1$),
  - `Papers.arxiv_2109_13919.mathieuSeries_ne_printed_even_zeta_tsum` and `Papers.arxiv_2109_13919.not_exists_pos_forall_Ioo_mathieuSeries_eq_printed_even_zeta_tsum` (counterexample to equality with the convergent even-zeta series for every $h \in (0, \frac{1}{2}]$ and on every interval $(0, \delta)$),
  - `Papers.arxiv_2109_13919.two_mul_mathieuSeries_ne_printed_even_zeta_tsum` and `Papers.arxiv_2109_13919.not_exists_pos_forall_Ioo_two_mul_mathieuSeries_eq_printed_even_zeta_tsum` (counterexample to line 153 for every $h \in (0, \frac{1}{10}]$ and on every interval $(0, \delta)$),
  - `Papers.arxiv_2109_13919.mathieuSeries_lt_pi_sq_div_six` and `Papers.arxiv_2109_13919.not_exists_pos_forall_Ioo_pi_sq_div_six_lt_mathieuSeries` (proving $F(h) < \frac{\pi^2}{6}$ for all $h \ge 0$).
- **Amended theorems** (`ZetaExpansion.lean`):
  - `Papers.arxiv_2109_13919.integral_pow_two_mul_div_exp_sub_one` ($\int_0^\infty \frac{x^{2n}}{e^x - 1}\,dx = (2n)!\,\mathrm{Re}\,\zeta(2n + 1)$ for $n \ge 1$),
  - `Papers.arxiv_2109_13919.hasSum_boseEinstein_series_two_mul_mathieuSeries` and `Papers.arxiv_2109_13919.two_mul_mathieuSeries_eq_tsum_boseEinstein_integral` (exactness of lines 146–148 on $|h| < 1$ and $0 < h < 1$),
  - `Papers.arxiv_2109_13919.hasSum_odd_zeta_mathieuSeries`, `Papers.arxiv_2109_13919.mathieuSeries_eq_tsum_odd_zeta`, and `Papers.arxiv_2109_13919.two_mul_mathieuSeries_eq_tsum_odd_zeta` (repaired odd-zeta expansions on $|h| < 1$ and $0 < h < 1$),
  - `Papers.arxiv_2109_13919.odd_zeta_linear_lower_lt_mathieuSeries` and `Papers.arxiv_2109_13919.odd_zeta_linear_lower_beats_asymptotic_lower_at_one_fourth` ($F(h) > \mathrm{Re}\,\zeta(3) - 2\,\mathrm{Re}\,\zeta(5)\,h$ for all $h > 0$).

## Source & Attribution

- **Title**: *A Remark on Mathieu's Series*
- **Author(s)**: M. Affouf
- **Copyright**: Copyright © 2021 M. Affouf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.13919 (`arXiv:2109.13919v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, theorems, integral identities, inequalities, and series expansions from `arXiv:2109.13919v1` are formalized inside `namespace Papers.arxiv_2109_13919` under standard Lean axioms, with no external axioms or megatheorems:

1. **Mathieu's series and Schröder's small-parameter bound (`Defs.lean`)**:
   - Mathieu's series $F(h) = \sum_{n=1}^{\infty} \frac{n}{(n^2 + h)^2}$ (`mathieuSeries`), summability, positivity, strict decrease on $(-1, \infty)$, and $F(0) = \mathrm{Re}\,\zeta(3)$ (`mathieuSeries_zero`).
   - Schröder's small-parameter upper bound $F(h) < \frac{1}{(1 + h)^2} + \frac{2}{(4 + h)^2} + \frac{1}{2(4 + h)}$ for $0 \le h < 2$ (`mathieuSeries_lt_schroder_bound`, proved more generally on $(-1, 21)$ via `mathieuSeries_lt_schroder_bound_of_lt`).
   - The generalized Mathieu series $\sum_{n=1}^{\infty} \frac{n}{(n^2 + h)^\mu}$ (`generalizedMathieuSeries`, specializing at $\mu = 2$ to `mathieuSeries`) and the alternating Mathieu series $S(h) = \sum_{n=1}^{\infty} (-1)^{n-1} \frac{n}{(n^2 + h)^2}$ (`alternatingMathieuSeries`, with $S(0) = \frac{3}{4}\,\mathrm{Re}\,\zeta(3)$ in `alternatingMathieuSeries_zero`) posed for further study in the paper's concluding remarks (lines 180–193; the monotonicity remark on line 193 is noted by the author as an open analytical question and is not claimed as a proved theorem in the source).

2. **Integral representations, Bernoulli-quotient calculus, and two-sided bounds (`IntegralBounds.lean`)**:
   - Laplace-cosine and differentiated Laplace-sine integrals (`integral_exp_neg_mul_cos`, `integral_exp_neg_nat_mul_cos_sqrt`, `hasDerivAt_integral_exp_neg_nat_mul_cos_sqrt`, `integral_mul_exp_neg_nat_mul_sin_sqrt`).
   - Termwise geometric-series summation and Zmorovitch's Bose–Einstein integral identity $\int_0^\infty \frac{x}{e^x - 1}\sin(\sqrt{h}\,x)\,dx = 2\sqrt{h}\,F(h)$ (`integral_mul_tsum_exp_neg_mul_sin_sqrt`, `integral_div_exp_sub_one_mul_sin_sqrt`), together with the Fermi–Dirac analogue for $S(h)$ (`integral_div_exp_add_one_mul_sin_sqrt`) and $\lim_{h \to \infty} S(h) = 0$ (`tendsto_alternatingMathieuSeries_atTop_nhds_zero`).
   - Higher derivatives of $x / (e^x - 1)$, all-orders Maclaurin series and strict negativity $f''(x) < 0$ on $(0, \infty)$ (`hasSum_bernoulliNumerator_taylor`, `deriv_deriv_bernoulliQuotientDeriv_neg`), and punctured limit $\lim_{x \to 0} f'(x) = \frac{1}{6}$ (`tendsto_deriv_bernoulliQuotientDeriv_nhdsNE_zero`).
   - Three-fold integration by parts $F(h) = \frac{1}{2h} + \frac{1}{2h^2}\int_0^\infty f''(x)(1 - \cos(\sqrt{h}\,x))\,dx$ (`mathieuSeries_eq_one_div_two_mul_add_integral`) and the main two-sided inequality $\frac{1}{2h} - \frac{1}{6h^2} < F(h) < \frac{1}{2h}$ for all $h > 0$ (`mathieuSeries_bounds`).

3. **Bose–Einstein moments and Riemann zeta power-series expansion (`ZetaExpansion.lean`)**:
   - Exact sine-Taylor Bose–Einstein integral series $2 F(h) = \sum_{n=0}^{\infty} \frac{(-1)^n}{(2n + 1)!}\left(\int_0^\infty \frac{x^{2(n + 1)}}{e^x - 1}\,dx\right) h^n$ for $0 < h < 1$ (`two_mul_mathieuSeries_eq_tsum_boseEinstein_integral`).
   - Evaluation $\int_0^\infty \frac{x^{2n}}{e^x - 1}\,dx = (2n)!\,\mathrm{Re}\,\zeta(2n + 1)$ (`integral_pow_two_mul_div_exp_sub_one`), yielding the repaired odd-zeta power-series expansion $F(h) = \sum_{n=0}^{\infty} (-1)^n (n + 1)\,\mathrm{Re}\,\zeta(2n + 3)\,h^n$ for $|h| < 1$ and $0 < h < 1$ (`hasSum_odd_zeta_mathieuSeries`, `mathieuSeries_eq_tsum_odd_zeta`) and the small-parameter sandwich $\mathrm{Re}\,\zeta(3) - 2\,\mathrm{Re}\,\zeta(5)\,h < F(h) < \mathrm{Re}\,\zeta(3)$ for all $h > 0$ (`odd_zeta_linear_lower_lt_mathieuSeries`, `mathieuSeries_lt_riemannZeta_three_re`).

Statement discrepancies in intermediate derivative expressions, historical normalization, and the even- vs. odd-zeta identification are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Layout

| Module | Paper Coverage (`arXiv:2109.13919v1`) | Description |
|:--- |:--- |:--- |
| `Papers/arxiv_2109_13919/Defs.lean` | Eq. (1) (``), Eq. (4) (``), Eq. (10) (`` def), Eqs. (22)–(23) | Core series and Bernoulli-quotient definitions, convergence, monotonicity, special values at `0`, and Schröder's small-`h` bound |
| `Papers/arxiv_2109_13919/IntegralBounds.lean` | Eqs. (2)–(3) (``, ``), Eqs. (5)–(16) (``, ``–``, lines 104–130) | Laplace/Bose–Einstein/Fermi–Dirac integrals, Bernoulli-quotient derivatives and Maclaurin negativity, three-fold integration by parts, and two-sided bounds |
| `Papers/arxiv_2109_13919/ZetaExpansion.lean` | Lemma & Proof, Eqs. (17)–(21) (lines 134–173) | Bose–Einstein odd-zeta moment evaluation, sine-Taylor integral expansion, repaired odd-zeta power-series expansion, small-`h` lower bound, and even-zeta counterexamples |
| `Papers/arxiv_2109_13919.lean` | Full paper | Top-level umbrella module re-exporting all submodules |

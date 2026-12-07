# An Algebraic Approach to $q$-Partial Fractions and Sylvester Denumerants (`arXiv:2104.10989`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of N. Uday Kiran, *An Algebraic Approach to $q$-Partial Fractions and Sylvester Denumerants* (`arXiv:2104.10989`, `main.tex`). All theorems, lemmas, propositions, definitions, and worked examples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *An Algebraic Approach to q-Partial Fractions and Sylvester Denumerants*
- **Author(s)**: N. Uday Kiran
- **Copyright**: Copyright © 2022 N. Uday Kiran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.10989 (`arXiv:2104.10989v3`); DOI: https://doi.org/10.1007/s11139-022-00595-z; The Ramanujan Journal
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

All declarations live inside `namespace Papers.arxiv_2104_10989` across the ten modules under `Papers/arxiv_2104_10989/`:

| Module | Paper Sections & Content |
| --- | --- |
| `Papers/arxiv_2104_10989/ExtendedCoverUp.lean` | Sections 1.2 & 2: localization `S_a^{-1} K[X]`, remainder homomorphism (Lemma 2.0.2), Generalized Remainder Theorem (Theorem 2.0.3), symbolic evaluation `polyEval`/`locEval` (Definition 2.0.1, Lemma 2.0.4, Lemma 2.0.5), remainder reduction and Fundamental Lemma (Lemma 2.1.1, Lemma 2.1.2), Extended Cover-Up Method (Theorem 1.2.1), worked example $1/((x^2+a^2)(x^3+b^3))$ (Example 2.1.1), and power cover-up (Theorem 2.2.1). |
| `Papers/arxiv_2104_10989/DegenerateBernoulli.lean` | Sections 3, 5, 6.1 & 7: auxiliary polynomials $\Psi_m(x)$, Substitution Rule 1 (Lemma 3.1.1), Carlitz degenerate Bernoulli numbers and reciprocal degenerate Bernoulli numbers $\tilde{\beta}_k(m)$, $\tilde{\beta}_k^{(r)}(m)$, residue polynomials $f_k^{(m)}(x)$ and $\tilde{\beta}_k(m, x)$, Gessel's formula (Theorem 6.0.3), and $m^k$-polynomiality (Lemma 6.1.1). |
| `Papers/arxiv_2104_10989/FiniteFourier.lean` | Sections 3.2, 7.2 & 7.3: divided-difference operator $D_b$, Taylor expansion in $1 - x^b$ (Theorem 3.2.1), remainder of $x^k$ modulo $1 - x^b$ (Lemma 3.2.2), discrete Fourier inversion on complex roots of unity (Eq. (32)), power series for periodic and repeated-root denominators (Eqs. (34)–(35)), floor trigonometric sum, and backward-difference binomial identity (Section 7.3). |
| `Papers/arxiv_2104_10989/FourierDedekindSum.lean` | Sections 3.2, 6 & 7.3: generalized Fourier–Dedekind sums $S_t^{(m,r,p(x))}$ (Definition 6.0.1), Properties 1–4, `eval`-to-Fourier–Dedekind power series bridge (Example 3.2.1), Zagier higher-dimensional Dedekind sums (Example 6.0.2), and zero-dimensional reciprocity (Section 6). |
| `Papers/arxiv_2104_10989/QPartialFraction.lean` | Sections 1.1, 1.2, 3.1, 4 & 5: Substitution Rule 2 (Lemma 3.1.2), Table 1 identities, preparation lemmas (Lemma 4.0.3, Lemma 4.0.4, exact two-factor partial fraction Theorem 4.0.5), and the general $q$-Partial Fraction Decomposition (Theorem 1.1.2). |
| `Papers/arxiv_2104_10989/Denumerant.lean` | Sections 1 & 5.1: Sylvester denumerants $d(t; \mathbf{A})$, generating functions (Eq. (1), Eq. (2)), explicit $q$-partial fraction denumerant representations (Eq. (46)), and the worked example $\{9, 17, 31\}$ (Example 5.1.1). |
| `Papers/arxiv_2104_10989/SylvesterWaves.lean` | Sections 1.1, 7.1, 7.2 & 7.3: polynomial wave $W_1(t; \mathbf{A})$ (Theorem 1.1.1 / Eq. (6) and Section 7.1), root-of-unity evaluation (Theorem 7.2.1), and the Sylvester wave decomposition and Structure Theorem (Theorem 1.1.3 / Eq. (10) and Section 7.2). |
| `Papers/arxiv_2104_10989/SylvesterExamples.lean` | Sections 1.1 & 7.2: worked Sylvester-wave examples $p_5(t)$ (Example 1.1.1) and $\mathbf{C} = (n_1, n_1, n_2)$ (Example 7.2.1), including Euler's recurrence and explicit two-part wave expansion. |
| `Papers/arxiv_2104_10989/Reciprocity.lean` | Sections 1.1, 6 & 7.3: formal rational-function reciprocity ($F^o(x) = -F(1/x)$, $G^o(x) = -G(1/x)$), higher-order finite-difference identity (Section 7.3), general Reciprocity Theorem for equal multiplicities $r_1 = \dots = r_k = r$ (Theorem 1.1.4 and Theorem 7.3.1), and the $r = 1$ Reciprocity Theorem (Theorem 6.0.1). |
| `Papers/arxiv_2104_10989/ReciprocityApplications.lean` | Section 6: Rademacher ($k = 2, 3$) and Sylvester ($k = 2$) reciprocity consequences on partial-fraction coefficients (Theorem 6.0.2), together with formal counterexamples and sharp repairs for printed discrepancies. |

### Notes on Figures and Source Discrepancies

- Figures `plot_31111.png` (`main.tex:258`) and `plot_3343.png` (`main.tex:1450`) are numerical amplitude plots illustrating Sylvester wave growth; figure `scheme1.png` (`main.tex:1123`) is a conceptual triangle diagram summarizing the connections between $q$-partial fractions, Fourier–Dedekind sums, and reciprocity proved in `FourierDedekindSum.lean` and `Reciprocity.lean`.
- Eleven localized discrepancies in printed intermediate formulas, summation limits, signs, and side conditions in `main.tex` are documented and sharply repaired; see [Formalization Notes](#formalization-notes).

## Formalization Notes

Source: N. Uday Kiran, *An Algebraic Approach to $q$-Partial Fractions and Sylvester Denumerants* (`arXiv:2104.10989`, `main.tex`, DOI: `10.1007/s11139-022-00595-z`).

Every entry below records a compiled claim in `main.tex` that fails literally as printed under the paper's standing assumptions, together with its sharp repaired theorem proved under standard Lean axioms in `namespace Papers.arxiv_2104_10989` (and formal counterexamples in Lean for the non-trivial discrepancies).

1. **Section 1.1, Theorem 1.1.3 (Structure Theorem), Eq. (10) (`main.tex:226`)**
   - *Printed statement*: The leading periodic coefficient $P_j(\xi_j)$ is written with upper summation limit $\sum_{\alpha=1}^{r_j-1}$ instead of $\sum_{\alpha=1}^{n_j-1}$.
   - *Formal disproof*: `Papers.arxiv_2104_10989.structure_theorem_upper_limit_counterexample` (`SylvesterWaves.lean`), at $\mathbf{A} = (1, 2)$ ($m = 1, n_1 = 2, r_1 = 1, p = 1, t = 0$, with $\gcd(1, 2) = 1$), where the literal sum over $1 \le \alpha < 1$ is empty ($0 \ne \frac{1}{4}$).
   - *Sharp repair*: Proved with upper limit $n_j - 1$ in `Papers.arxiv_2104_10989.waveLeadingCoeff`, `Papers.arxiv_2104_10989.sylvesterWave_quasiPoly`, and `Papers.arxiv_2104_10989.sylvesterWave_asymptotic`.

2. **Section 1.1, Example 1.1.1 ($p_5(t)$) (`main.tex:238`)**
   - *Printed statement*: The intermediate trigonometric sum for the linear coefficient of $W_4(t)$ is written with prefactor $\frac{1}{4}$ instead of $\frac{1}{4^2}$ (while the final stated value $\frac{(-1)^t}{2^6} t + O(1)$ is correct).
   - *Formal disproof*: `Papers.arxiv_2104_10989.exmp_p5_W4_printed_factor_counterexample` (`SylvesterExamples.lean`), showing at $t = 0$ that the literal printed prefactor $\frac{1}{4}$ gives $\frac{1}{16} \ne \frac{1}{64}$.
   - *Sharp repair*: Proved with prefactor $\frac{1}{4^2}$ yielding $\frac{(-1)^t}{2^6}$ in `Papers.arxiv_2104_10989.exmp_p5_W4_leading`.

3. **Section 1.2, Table 1, Entry 5 (`main.tex:359`)**
   - *Printed statement*: Lists $\mathrm{eval}(1/\Psi_m(x)^r; (1-x)^{k+1}) = \frac{1}{m}\sum_{j=0}^{k}\frac{(-1)^j}{j!}\tilde{\beta}_j^{(r)}(m)(1-x)^j$ with leading factor $\frac{1}{m}$ instead of $\frac{1}{m^r}$.
   - *Formal disproof*: `Papers.arxiv_2104_10989.table1_inv_psiPoly_pow_counterexample` (`QPartialFraction.lean`), at $m = 2, r = 2, k = 0$ ($\frac{1}{4} \ne \frac{1}{2}$).
   - *Sharp repair*: Proved with the exact prefactor $\frac{1}{m^r}$ in `Papers.arxiv_2104_10989.polyEval_inv_psiPoly_pow_one_sub_X_pow`.

4. **Section 2.1, Example 2.1.1 ($\frac{1}{(x^2+a^2)(x^3+b^3)}$) (`main.tex:648, 652`)**
   - *Printed statement*: Prints $a_2(x) = \frac{-a^2 x^2 - b^3 x - a^4}{a^6 + b^6}$ with constant term $-a^4$ instead of $+a^4$.
   - *Formal disproof*: `Papers.arxiv_2104_10989.partialFraction_sq_add_cube_add_rat_source_counterexample` (`ExtendedCoverUp.lean`), at $a = b = 1$.
   - *Sharp repair*: Proved with numerator $-a^2 x^2 - b^3 x + a^4$ for all $a, b > 0$ in `Papers.arxiv_2104_10989.partialFraction_sq_add_cube_add_rat`.

5. **Section 3.1, Lemma 3.1.2 (Substitution Rule 2)**
   - *Printed statement*: States that for any positive integers $r$ and $b$, if $\gcd(g(x), \Psi_b(x)) = 1$ and $h(x) = \mathrm{eval}(f(x)/g(x); \Psi_b(x)^r)$, then $h(\xi_b) = f(\xi_b)/g(\xi_b)$ for $\xi_b = e^{2\pi i/b}$.
   - *Discrepancy at $b = 1$*: When $b = 1$, $\Psi_1(x) = 1$ and $\xi_1 = 1$, so $\Psi_1(x)^r = 1$ forces $h(x) = (\alpha(x) f(x)) \bmod 1 = 0$, giving $h(1) = 0 \ne f(1)/g(1)$ whenever $f(1) \ne 0$ (e.g., $f = 1, g = 1, r = 1$). The proof requires $\Psi_b(\zeta) = 0$, which holds precisely when $\zeta \ne 1$ (equivalently $b \ge 2$ for $\zeta = \xi_b^l$ with $1 \le l < b$).
   - *Sharp repair*: Proved under the exact condition $\zeta \ne 1$ (with $\zeta^b = 1$) in `Papers.arxiv_2104_10989.polyEval_eval_of_pow_eq_one`, and for $\xi_b^l$ with $1 \le l < b$ (requiring $b \ge 2$) in `Papers.arxiv_2104_10989.polyEval_eval_rootOfUnity` (`QPartialFraction.lean`).

6. **Section 3.2, Eq. (32) (`main.tex:781`)**
   - *Printed statement*: Replaces $h(\xi_b^j)$ by $f(\xi_b^j)/g(\xi_b^j)$ for all $0 \le j \le b-1$, including $j = 0$ ($\xi_b^0 = 1$). Because $\Psi_b(1) = b \ne 0$, congruence modulo $\Psi_b(x)$ only determines $h(\xi_b^j) = f(\xi_b^j)/g(\xi_b^j)$ for $1 \le j \le b-1$.
   - *Formal disproof*: `Papers.arxiv_2104_10989.finiteFourier_eval_quotient_counterexample` (`FiniteFourier.lean`), at $b = 2, f(x) = x, g(x) = 1$.
   - *Sharp repair*: Proved separating the $j = 0$ term $h(1)$ from the $1 \le j \le b - 1$ quotient terms in `Papers.arxiv_2104_10989.finiteFourier_eval_repaired`.

7. **Section 3.2, Eqs. (34) and (35) (`main.tex:845-850`)**
   - *Printed statement*: Writes the power series coefficient of $(1 - x^b)^{-(r-j-1)}$ as $\binom{\lfloor n'/b\rfloor - r - j - 2}{r + j + 2}$ (and $\binom{\lfloor n'/b\rfloor - r - 2}{r + 2}$ for $j = 0$) without requiring $b \mid n'$ and with inverted signs in the binomial parameters.
   - *Formal disproof*: `Papers.arxiv_2104_10989.gen_hij_nat_choose_counterexample` (at $b = 2, r = 2, j = 0$ with non-underflowing $n' = 18$ giving $\binom{5}{4} = 5 \ne 1$, and $n' = 1$ giving $1 \ne 0$) and `Papers.arxiv_2104_10989.gen_hij_int_choose_counterexample` (at $n' = 0, 1$ via `Ring.choose`) in `FiniteFourier.lean`.
   - *Sharp repair*: Proved with the exact divisibility condition $b \mid n'$ and binomial coefficient $\binom{n'/b + l - 1}{l - 1}$ in `Papers.arxiv_2104_10989.coeff_inv_one_sub_X_pow_pow` and `Papers.arxiv_2104_10989.gen_hij_repaired`.

8. **Section 6, Property 3 of Generalized Fourier–Dedekind Sums (`main.tex:1087`)**
   - *Printed statement*: Claims $S_t^{(m,r,p(x))}(\lambda n_1, \dots, \lambda n_k; b) = S_t^{(m,r,p(x))}(n_1, \dots, n_k; b)$ whenever $\gcd(\lambda, b) = 1$, for general $(m, r, p, t)$. Reindexing $j \mapsto \lambda j \bmod b$ replaces $t$ by $\lambda t$ and changes both $(1 - \xi_b^j)^m$ and $p(\xi_b^j)$.
   - *Formal disproof*: `Papers.arxiv_2104_10989.genFDS_scale_counterexample` ($m = 0, p = 1, t = 1, b = 3, \lambda = 2$) and `Papers.arxiv_2104_10989.genFDS_scale_counterexample_t_zero` ($m = 1, p = 1, t = 0, b = 3, \lambda = 2$) in `FourierDedekindSum.lean`.
   - *Sharp repair*: Proved for $m = 0, p = 1$ with $t \mapsto \lambda t$ in `Papers.arxiv_2104_10989.genFDS_scale_repaired`, and at $t = 0$ with $m = 0$ and constant $p$ in `Papers.arxiv_2104_10989.genFDS_scale_C_zero_repaired`.

9. **Section 6, Example 6.0.2 (Zagier Higher-Dimensional Dedekind Sum) (`main.tex:1169`)**
   - *Printed statement*: Claims $Z_t^{(m)} = S_t^{(m,1,\theta(x))}$ where $\theta(x) = \prod(1+x^{n_i}) + \prod(1-x^{n_i})$.
   - *Formal disproof*: `Papers.arxiv_2104_10989.zagierSum_eq_genFDS_theta_counterexample` (`FourierDedekindSum.lean`), at $k = 1, m = 0, t = 0, n_1 = 1, b = 3$ ($Z_0^{(0)} = 0 \ne \frac{2}{3} = S_0^{(0,1,\theta)}$).
   - *Sharp repair*: Proved the exact relations $Z_t^{(m)}(n; b) = 2 S_{-t}^{(m,1,\prod(1+x^{n_i}))}(n; b)$ in `Papers.arxiv_2104_10989.zagierSum_eq_two_mul_genFDS` and $S_{-t}^{(m,1,\theta)}(n; b) = \frac{1}{2} Z_t^{(m)}(n; b) + S_{-t}^{(m,1,1)}(b)$ in `Papers.arxiv_2104_10989.genFDS_zagierTheta_eq`.

10. **Section 6, Theorem 6.0.2 (Reciprocity Conditions on Coefficients) (`main.tex:1175-1208`)**
    - **Item 1 (Rademacher reciprocity, $k = 2$, `main.tex:1179-1182`)**: Uses the truncated decomposition dropping $c_1$ (as in `main.tex:1047`) and prints the range $1 \le n < n_1 n_2$ instead of $1 \le n < n_1 + n_2$. Disproved at $n_1 = 3, n_2 = 5, n = 8$ by `Papers.arxiv_2104_10989.rademacher_k2_bound_counterexample` (`ReciprocityApplications.lean`) and proved sharply in both canonical and truncated normalizations in `rademacher_k2_canonical_zero`, `rademacher_k2_canonical_pos`, `rademacher_k2_truncated_zero`, and `rademacher_k2_truncated_pos`.
    - **Item 2 & Proof (Sylvester reciprocity, $k = 2$, `main.tex:1187-1189, 1205`)**: Both $d(t; n_1, n_2) + d(n_1 n_2 - t; n_1, n_2) = 1$ and the coefficient identity require $n_1 \nmid t$ and $n_2 \nmid t$ (otherwise the sum of denumerants equals $2$). Disproved at $n_1 = 3, n_2 = 5, t = 3$ by `Papers.arxiv_2104_10989.sylvester_k2_denumerant_divisible_counterexample` and `Papers.arxiv_2104_10989.sylvester_k2_divisible_counterexample` (`ReciprocityApplications.lean`), and proved sharply for $n_1 \nmid t, n_2 \nmid t$ in `sylvester_k2_denumerant_reciprocity`, `sylvester_k2_canonical`, and `sylvester_k2_truncated`.
    - **Item 3 (Rademacher reciprocity, $k = 3$, `main.tex:1193-1198`)**: In the truncated normalization dropping $c_2$, omits the factor $1/2$ at $n = 0$ (exact value $(2 s' - s + 1)/2$), reverses the sign for $1 \le n < s$ (exact value $-(n - 1)(n + 1 - s)/2$), and prints the upper bound $n < s'$ instead of $n < s$. Disproved at $(2, 3, 5)$ (at $n = 0$ and $n = 2$) by `Papers.arxiv_2104_10989.rademacher_k3_printed_counterexample` (`ReciprocityApplications.lean`), and proved sharply in `rademacher_k3_canonical_zero`, `rademacher_k3_canonical_pos`, `rademacher_k3_truncated_zero`, and `rademacher_k3_truncated_pos`.

11. **Section 7.2, Floor Trigonometric Sum (`main.tex:1367`)**
    - *Printed statement*: Prints $\lfloor t/n \rfloor = \frac{t}{n} + \frac{1}{2n} + \frac{1}{2} + \frac{1}{n}\sum_{j=1}^{n-1}\frac{\xi_n^{-jt}}{1-\xi_n^j}$ with $+\frac{1}{2}$ instead of $-\frac{1}{2}$.
    - *Formal disproof*: `Papers.arxiv_2104_10989.floor_div_trig_sum_sign_counterexample` (`FiniteFourier.lean`), at $n = 2, t = 0$.
    - *Sharp repair*: Proved with $-\frac{1}{2}$ in `Papers.arxiv_2104_10989.floor_div_eq_trig_sum`.

# On Some Summation Formulas (`arXiv:2111.15151`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Taekyun Kim, Dae San Kim, Hyunseok Lee** (listed as Hyunseok Kwon in the arXiv metadata record), **and Jongkyum Kwon**, *"On Some Summation Formulas"* (`arXiv:2111.15151v1`, submitted 2021-11-30).

## Formalization Notes

The notes below record typographical discrepancies observed while formalizing `main.tex` (`arXiv:2111.15151v1`, *On Some Summation Formulas*, by Taekyun Kim, Dae San Kim, Hyunseok Lee, and Jongkyum Kwon).

**Equation numbering note**: In `main.tex`, the fourth numbered equation (defining $H_n$) carries no `\label`, Theorem 1's four equations carry `\label{A}`–`\label{D}` (compiled Eqs. (5)–(8)), and Section 2 restarts TeX labels at `\label{5}`–`\label{32}` (compiled Eqs. (9)–(36), shifted by $+4$). Throughout this README and the Lean docstrings, equations are cited by their compiled equation numbers together with their source `\label` keys to avoid collision.

### 1. Extraneous Outer Square in Section 2, Eq. (27) (source label `23`)

- **Source location**: `main.tex` (`arXiv:2111.15151v1`), Section 2, compiled Eq. (27) (source `\label{23}`, line 240):
  $$\sum_{n=1}^{\infty}\frac{2^{2n-1}}{n(2n+1)\binom{2n}{n}}\bigg\{\bigg(H_{2n+1}-\frac{1}{2}H_{n}\bigg)^{2}+ \bigg(H_{2n+1}^{(2)}-\frac{1}{4}H_{n}^{(2)}\bigg)^{2} \bigg\} = 6.$$
- **Note**: In the preceding step, compiled Eq. (25) (source `\label{21}`, line 229), the bracketed expression is
  $$\left(H_{2n+1}-\frac{1}{2}H_{n}\right)^{2} + \left(H_{2n+1}^{(2)}-\frac{1}{4}H_{n}^{(2)}\right),$$
  where the second term is linear in $H_{2n+1}^{(2)} - \frac{1}{4}H_{n}^{(2)}$ (matching $f_{n,2}(0)$ from compiled Eq. (24), source `\label{20}`). When combining compiled Eq. (25) (`\label{21}`) with compiled Eq. (26) (`\label{22}`) to form compiled Eq. (27) (`\label{23}`), an extraneous outer square `^2` was printed on $\left(H_{2n+1}^{(2)} - \frac{1}{4}H_n^{(2)}\right)^2$. Since
  $$H_{2n+1}^{(2)} - \frac{1}{4}H_{n}^{(2)} = \sum_{k=0}^{n} \frac{1}{(2k+1)^2} \ge 1 + \frac{1}{9} = \frac{10}{9} > 1 \quad \text{for all } n \ge 1,$$
  squaring this positive quantity strictly increases every term of the series (as the prefactor $\frac{2^{2n-1}}{n(2n+1)\binom{2n}{n}}$ is strictly positive for all $n \ge 1$). Consequently, the literal printed series converges to a real number strictly greater than $6$.
- **Lean counterexample & repaired formalization** (`Papers/arxiv_2111_15151/MainTheorems.lean`):
  - `Papers.arxiv_2111_15151.eq23_literal_summable`: proves that the literal printed series with the outer square is summable.
  - `Papers.arxiv_2111_15151.six_lt_eq23_literal_tsum`, `Papers.arxiv_2111_15151.eq23_literal_tsum_ne_six`, and `Papers.arxiv_2111_15151.not_hasSum_eq23_literal_six`: prove that its infinite sum is strictly greater than $6$, hence unequal to $6$ and not `HasSum _ 6`.
  - `Papers.arxiv_2111_15151.eq23_repaired_hasSum` and `Papers.arxiv_2111_15151.eq23_repaired_tsum`: prove that removing the extraneous outer square yields the exact sum $6$.

### 2. Omitted Addition Operator at Line Break in Section 1, Example (b)

- **Source location**: `main.tex` (`arXiv:2111.15151v1`), Section 1, Example (b) (lines 131–134).
- **Note**: Across the display line break inside the braces of both the finite identity (line 131–132) and the infinite identity (line 133–134), a `+` sign is omitted between $6\left(H_{2n+1} - \frac{1}{2}H_n\right)^2\left(H_{2n+1}^{(2)} - \frac{1}{4}H_n^{(2)}\right)$ and $3\left(H_{2n+1}^{(2)} - \frac{1}{4}H_n^{(2)}\right)^2$. Compiled Eq. (31) (source `\label{27}`, line 262) gives the complete expansion $F^{(4)}(x) = F(x)(\beta_n^4 + 6\beta_n^2\beta_n^{(1)} + 3(\beta_n^{(1)})^2 + 4\beta_n\beta_n^{(2)} + \beta_n^{(3)})$ with the `+` sign present.
- **Repaired formalization** (`Papers/arxiv_2111_15151/MainTheorems.lean`):
  - `Papers.arxiv_2111_15151.example_b_finite`, `Papers.arxiv_2111_15151.example_b_infinite_hasSum`, and `Papers.arxiv_2111_15151.example_b_infinite_tsum` formalize the intended identities including the `+` sign.

## Source & Attribution

- **Title**: *On Some Summation Formulas*
- **Author(s)**: Taekyun Kim, Dae San Kim, Hyunseok Lee (Hyunseok Kwon in arXiv metadata), Jongkyum Kwon
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2111.15151 (`arXiv:2111.15151v1`); arXiv math.NT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The paper derives finite alternating binomial summation formulas for reciprocal odd powers and infinite series evaluations involving generalized harmonic numbers $H_n^{(r)} = \sum_{k=1}^n k^{-r}$ via iterated logarithmic derivatives of the parametric Beta integral
$$F_n(x) = \int_0^1 (1 - t^2)^n t^x \, dt$$
and $m$-dimensional unit-cube integrals $\int_{(0,1]^m} (1 - x_1^2 \cdots x_m^2)^n \, dx_1 \cdots dx_m$.

Every definition, intermediate integral and differential lemma, Theorem 1 (compiled Eqs. (5)–(8), source `\label{A}`–`\label{D}`), Example (a) ($r = 3$), Example (b) ($r = 4$), and Section 2 identity in `main.tex` (`arXiv:2111.15151v1`) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no custom axioms or `sorry` placeholders. Generalized harmonic numbers reuse `Harmonic.genHarmonic` and `Harmonic.oddHarmonic` from `PaperLib.NumberTheory.Harmonic.Defs`, and Beta/Gamma identities reuse `ProbabilityTheory.beta`, `Complex.betaIntegral`, and `TauCeti.integral_rpow_mul_one_sub_rpow`.

## Module Architecture & Section Mapping

- [`Papers/arxiv_2111_15151.lean`](Papers/arxiv_2111_15151/): Top-level module re-exporting all submodules under `namespace Papers.arxiv_2111_15151`.
- [`Papers/arxiv_2111_15151/Defs.lean`](Papers/arxiv_2111_15151/Defs.lean) (Sections 1 & 2: compiled Eqs. (2)–(3) [`\label{2}`–`\label{3}`], Eqs. (7)–(8) [`\label{C}`–`\label{D}`], and Eqs. (13), (23)–(24), (30)–(32), (36) [`\label{9}`, `\label{19}`–`\label{20}`, `\label{26}`–`\label{28}`, `\label{32}`]):
  - Rational logarithmic-derivative function `betaFn` ($\beta_n(x) = -\sum_{k=0}^n (x + 2k + 1)^{-1}$), smoothness on $(-1, \infty)$ (`contDiffOn_betaFn`), higher-order derivative formula `iteratedDeriv_betaFn`, and zero-point evaluations `betaFn_zero_point` and `iteratedDeriv_betaFn_zero`.
  - Iterated logarithmic-derivative sequence `iterLogDeriv` ($f_{n,0}(x) = 1$, $f_{n,s+1}(x) = \beta_n(x) f_{n,s}(x) + f_{n,s}'(x)$), smoothness (`contDiffOn_iterLogDeriv`), universal multivariate Bell polynomial representation `bellPoly` (`iterLogDeriv_eq_eval_bellPoly`, `iterLogDeriv_eq_eval_map_bellPoly`), and explicit evaluations at orders $s = 2, 3, 4, 5$ (`iterLogDeriv_two_eq`, `iterLogDeriv_three_eq`, `iterLogDeriv_four_eq`, `iterLogDeriv_five_eq`, and zero-point forms `iterLogDeriv_two_zero`, `iterLogDeriv_three_zero`, `iterLogDeriv_four_zero`).
  - Parametric integral `paramIntegral` ($F_n(x) = \int_0^1 (1 - t^2)^n t^x \, dt$), binomial series `paramIntegral_eq_sum`, and Beta–Gamma identity `gamma_beta_identity`.
- [`Papers/arxiv_2111_15151/InfiniteSeries.lean`](Papers/arxiv_2111_15151/InfiniteSeries.lean) (Section 2: compiled Eqs. (9), (12), (19)–(20), (26), (35) [`\label{5}`, `\label{8}`, `\label{15}`–`\label{16}`, `\label{22}`, `\label{31}`]):
  - Product Lebesgue probability measure `unitCubeMeasure` on $(0, 1]^m \subseteq \mathbb{R}^m$.
  - Unit-cube integral identity `alternating_odd_pow_sum_eq_cube_integral`, non-negativity `alternating_odd_pow_sum_nonneg`, and Tonelli/Fubini infinite series evaluation `hasSum_inv_mul_alternating_odd_pow_sum` and `tsum_inv_mul_alternating_odd_pow_sum` showing $\sum_{n=1}^\infty \frac{1}{n} \sum_{k=0}^n \binom{n}{k} (-1)^k (2k+1)^{-m} = 2m$ for all $m \in \mathbb{N}$.
- [`Papers/arxiv_2111_15151/BetaIntegral.lean`](Papers/arxiv_2111_15151/BetaIntegral.lean) (Sections 1 & 2: compiled Eq. (5) [`\label{A}`], Eqs. (9)–(11) [`\label{5}`–`\label{7}`], Eqs. (14)–(18) [`\label{10}`–`\label{14}`], Eqs. (21)–(25) [`\label{17}`–`\label{21}`], and Eqs. (28)–(34) [`\label{24}`–`\label{30}`]):
  - Change-of-variables Beta evaluation `paramIntegral_eq_half_beta`, factorial-product formula `paramIntegral_eq_factorial_div_prod`, and zero-point identity `paramIntegral_zero`.
  - Higher-order derivative series `iteratedDeriv_paramIntegral_eq_sum`, logarithmic-power integral evaluation `integral_one_sub_sq_pow_mul_log_pow_mul_rpow`, first-order ODE `hasDerivAt_paramIntegral` ($F_n'(x) = F_n(x)\beta_n(x)$), and higher-order factorization `iteratedDeriv_paramIntegral_eq_mul_iterLogDeriv` ($F_n^{(s)}(x) = F_n(x) f_{n,s}(x)$).
  - General finite alternating odd-power summation formulas `alternating_odd_pow_sum_eq` and `alternating_odd_pow_sum_zero_eq`, plus low-order specializations `centralBinom_mul_sum_odd_inv_eq`, `centralBinom_mul_sum_odd_sq_inv_eq`, and `two_mul_centralBinom_mul_sum_odd_cube_inv_eq`.
- [`Papers/arxiv_2111_15151/MainTheorems.lean`](Papers/arxiv_2111_15151/MainTheorems.lean) (Section 1 Theorem 1, Examples (a)–(b), and Section 2 series specializations & formalization notes):
  - Theorem 1 (`theorem_1_finite_sum`, `theorem_1_finite_sum_pnat`, `theorem_1_infinite_hasSum`, `theorem_1_infinite_tsum`, `theorem_1_infinite_hasSum_pnat`, `theorem_1_infinite_tsum_pnat`, `theorem_1_recurrence`, `theorem_1_base`, `theorem_1_polynomial`, `theorem_1_beta_deriv_zero`).
  - Explicit order $r = 3$ and $r = 4$ examples (`example_a_finite`, `example_a_infinite_hasSum`, `example_a_infinite_tsum`, `example_b_finite`, `example_b_infinite_hasSum`, `example_b_infinite_tsum`).
  - Low-order series evaluations (`eq8_centralBinom_inv_hasSum`, `eq15_harmonic_hasSum`, `eq22_alternating_cube_hasSum`), repaired quadratic harmonic series (`eq23_repaired_hasSum`, `eq23_repaired_tsum`), disproof of the literal printed Eq. (27) (`\label{23}`) variant (`eq23_literal_summable`, `six_lt_eq23_literal_tsum`, `eq23_literal_tsum_ne_six`, `not_hasSum_eq23_literal_six`), and exact rational evaluations (`sanity_check_n1_r2`, `sanity_check_n1_r3`).

## Main Formalized Results

| Source Reference (`arXiv:2111.15151v1`) | Lean Declaration(s) in `Papers.arxiv_2111_15151` |
|:--- |:--- |
| Theorem 1, Eq. (5) (source `\label{A}`, finite sum) | `theorem_1_finite_sum`, `theorem_1_finite_sum_pnat`, `alternating_odd_pow_sum_zero_eq` |
| Theorem 1, Eq. (6) (source `\label{B}`, infinite sum) | `theorem_1_infinite_hasSum`, `theorem_1_infinite_tsum`, `theorem_1_infinite_hasSum_pnat`, `theorem_1_infinite_tsum_pnat` |
| Theorem 1, Eq. (7) (source `\label{C}`) & polynomial structure | `theorem_1_recurrence`, `theorem_1_base`, `theorem_1_polynomial`, `bellPoly`, `iterLogDeriv_eq_eval_bellPoly` |
| Theorem 1, Eq. (8) (source `\label{D}`, $\beta_n^{(j)}(0)$) | `theorem_1_beta_deriv_zero`, `iteratedDeriv_betaFn_zero` |
| Example (a) ($r = 3$) | `example_a_finite`, `example_a_infinite_hasSum`, `example_a_infinite_tsum` |
| Example (b) ($r = 4$) | `example_b_finite`, `example_b_infinite_hasSum`, `example_b_infinite_tsum` |
| Section 2, Eqs. (9)–(12) (source `\label{5}`–`\label{8}`) | `integral_one_sub_sq_pow_eq_sum`, `paramIntegral_zero`, `centralBinom_mul_sum_odd_inv_eq`, `eq8_centralBinom_inv_hasSum` |
| Section 2, Eqs. (13)–(20) (source `\label{9}`–`\label{16}`) | `paramIntegral_eq_sum`, `paramIntegral_eq_half_beta`, `paramIntegral_eq_factorial_div_prod`, `deriv_paramIntegral_zero`, `centralBinom_mul_sum_odd_sq_inv_eq`, `eq15_harmonic_hasSum` |
| Section 2, Eqs. (21)–(27) (source `\label{17}`–`\label{23}`) | `iteratedDeriv_two_paramIntegral_zero`, `two_mul_centralBinom_mul_sum_odd_cube_inv_eq`, `eq22_alternating_cube_hasSum`, `eq23_repaired_hasSum` |
| Section 2, Eqs. (28)–(36) (source `\label{24}`–`\label{32}`) | `integral_one_sub_sq_pow_mul_log_pow_mul_rpow`, `iteratedDeriv_paramIntegral_eq_mul_iterLogDeriv`, `iterLogDeriv_five_eq`, `alternating_odd_pow_sum_eq`, `hasSum_inv_mul_alternating_odd_pow_sum` |

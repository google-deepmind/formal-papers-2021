# Some Weighted Generalized Fibonacci Number Summation Identities, Part 2

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. J. Kronenburg's paper *Some Weighted Generalized Fibonacci Number
Summation Identities, Part 2* (`arXiv:2106.11838`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no additional axioms or conjectures.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of
M. J. Kronenburg, *Some Weighted Generalized Fibonacci Number Summation Identities, Part 2*
(`arXiv:2106.11838`, dated 2021-06-22). Each item documents a discrepancy in the printed formula,
provides a formally verified counterexample over `ℚ` satisfying all standing assumptions of the
paper, and identifies the amended theorem proved in this formalization.

### 1. Missing factor `x` on the constant terms of $Z_1$ and $Z_2$ (Section 5, lines 320–339)

- **Printed statement**: In Section 5, lines 322–323 and 333–334 define
  $$Z_1 = \frac{1}{5\Delta_1}\bigl\{x^{n+1}\bigl[(-1)^{b+d}L_{a+c+(b+d)n}x - L_{a+c+(b+d)(n+1)}\bigr] - \bigl[(-1)^{b+d}L_{a+c-(b+d)} - L_{a+c}\bigr]\bigr\}$$
  and
  $$Z_2 = -\frac{(-1)^c}{5\Delta_2}\bigl\{x^{n+1}(-1)^{d(n+1)}\bigl[(-1)^b L_{a-c+(b-d)n}x - L_{a-c+(b-d)(n+1)}\bigr] - \bigl[(-1)^b L_{a-c-(b-d)} - L_{a-c}\bigr]\bigr\},$$
  asserting $\sum_{k=0}^n x^k F_{a+bk} F_{c+dk} = Z_1 + Z_2$ (line 339).
- **Note**: The constant-in-$n$ terms $(-1)^{b+d} L_{a+c-(b+d)}$ in $Z_1$ and
  $(-1)^b L_{a-c-(b-d)}$ in $Z_2$ each omit a factor of $x$.
- **Counterexample**: At $a = b = c = d = 1$, $x = 2$, $n = 0$ (where $\Delta_1 = -1 \neq 0$ and
  $\Delta_2 = 9 \neq 0$), the printed sum $Z_1 + Z_2$ does not equal $\sum_{k=0}^0 2^k F_1^2 = 1$.
  Verified in `Papers.arxiv_2106_11838.quadZ1_printed_add_quadZ2_printed_counterexample`
  (`QuadraticSums.lean`).
- **Formalized statement**: Including the factor $x$ on both terms (`quadZ1`, `quadZ2`) restores
  $\sum_{k=0}^n x^k F_{a+bk} F_{c+dk} = Z_1 + Z_2$, proved in
  `Papers.arxiv_2106_11838.sum_pow_mul_fib_mul_fib` (`QuadraticSums.lean`).

### 2. Swapped indices in the $F_m L_n$ expansion (Section 5, line 364)

- **Printed statement**: Section 5, line 364 states $F_m L_n = F_{m-1} F_n + F_{m+1} F_n$.
- **Note**: Expanding $L_n = F_{n-1} + F_{n+1}$ yields $F_m L_n = F_m F_{n-1} + F_m F_{n+1}$,
  whereas the printed right-hand side equals $L_m F_n$.
- **Counterexample**: At $m = 1, n = 0$, $F_1 L_0 = 1 \cdot 2 = 2$, while
  $F_0 F_0 + F_2 F_0 = 0$. Verified in
  `Papers.arxiv_2106_11838.fib_mul_lucas_printed_counterexample` (`QuadraticSums.lean`).
- **Amended statements**: Both $F_m L_n = F_m F_{n-1} + F_m F_{n+1}$ and
  $L_m F_n = F_{m-1} F_n + F_{m+1} F_n$ are proved in
  `Papers.arxiv_2106_11838.fib_mul_lucas_eq_fib_add` and
  `Papers.arxiv_2106_11838.lucas_mul_fib_eq_fib_add` (`QuadraticSums.lean`).

### 3. Extraneous determinant factor in $\beta L_n + \alpha F_n$ (Section 5, line 393)

- **Printed statement**: With $\alpha = \frac{1}{2}(G_{-1} + G_1)$ and $\beta = \frac{1}{2} G_0$,
  Section 5, line 393 states $\beta L_n + \alpha F_n = (G_{-1} G_1 - G_0^2) G_n$.
- **Note**: By the coordinate representation $G_n = \alpha F_n + \beta L_n$ (line 344),
  $\beta L_n + \alpha F_n = G_n$ with no factor $G_{-1} G_1 - G_0^2$ (and line 397 uses
  $\beta L_n + \alpha F_n = G_n$ directly).
- **Counterexample**: Over `ℚ`, the generalized Fibonacci sequence $G = \mathrm{genFib}(3, -5)$
  has $G_{-1} G_1 - G_0^2 = 31 \notin \{0, 1\}$, and at $n = 0$,
  $\beta L_0 + \alpha F_0 = 3 \neq 93 = (G_{-1} G_1 - G_0^2) G_0$. Verified in
  `Papers.arxiv_2106_11838.beta_lucas_add_alpha_fib_printed_counterexample` (`QuadraticSums.lean`).
- **Formalized statement**: $\beta L_n + \alpha F_n = G_n$ is proved in
  `Papers.arxiv_2106_11838.IsGenFib.beta_lucas_add_alpha_fib` (`QuadraticSums.lean`).

### 4. Upper summation index in the $d = b$ binomial identity (Section 5, line 473)

- **Printed statement**: Section 5, line 473 writes
  $\sum_{k=0}^n \binom{v}{k} (-1)^{(b+1)k} x^k = (1 - (-1)^b x)^v$.
- **Note**: The upper limit of summation is printed as $n$ instead of $v$.
- **Counterexample**: For $n = 0, v = 1, b = 1, x = 2$, the left-hand side is $1$, whereas
  $(1 - (-1)^1 \cdot 2)^1 = 3$. Verified in
  `Papers.arxiv_2106_11838.sum_choose_printed_upper_limit_counterexample` (`QuadraticSums.lean`).
- **Formalized statement**: Summing up to $v$ gives
  $\sum_{k=0}^v \binom{v}{k} (-1)^{(b+1)k} x^k = (1 - (-1)^b x)^v$, proved in
  `Papers.arxiv_2106_11838.sum_choose_neg_one_pow_mul_pow` (`QuadraticSums.lean`).

### 5. Seed mismatch in the shifted self-product expansion (Section 8, lines 654–655)

- **Printed statement**: Section 8, lines 654–655 write
  $$G_{p+k} G_{q+k} = \frac{1}{5}\Bigl\{\bigl[(3H_0 - H_1)G_{p+q+2k} + (2H_1 - H_0)G_{p+q+2k+1}\bigr] + (-1)^q\bigl[(2H_0 + H_1)G_{p-q} - (2H_1 - H_0)G_{p-q+1}\bigr](-1)^k\Bigr\}.$$
- **Note**: The left-hand side is $G_{p+k} G_{q+k}$, while the right-hand side uses the
  seeds $H_0, H_1$ of a second sequence $H$ rather than $G_0, G_1$ (equivalently, the left-hand
  side corresponds to $G_{p+k} H_{q+k}$).
- **Counterexample**: For $G = F$, $H = L$ over `ℚ` at $p = 1, q = 0, k = 0$, the left-hand side is
  $F_1 F_0 = 0$ while the printed right-hand side evaluates to $2$. Verified in
  `Papers.arxiv_2106_11838.mul_shift_self_printed_H_seed_counterexample` (`BinomialSums.lean`).
- **Amended statements**: Both the self-product identity with seeds $G_0, G_1$ and the
  two-sequence identity for $G_{p+k} H_{q+k}$ with seeds $H_0, H_1$ are proved in
  `Papers.arxiv_2106_11838.mul_shift_self_eq_fifth` and
  `Papers.arxiv_2106_11838.mul_shift_eq_fifth` (`BinomialSums.lean`).

### 6. Sequence-name misprint in the alternating mixed cubic sum (Section 12, line 1355)

- **Printed statement**: In Section 12, lines 1353–1355 give
  $$\sum_{k=0}^n (-1)^k G_{p+k} H_{q+k} K_{r-k} = \frac{1}{2}\bigl[(-1)^n(G_{p+n+1}H_{q+n+1}K_{r-n} + G_{p+n-1}H_{q+n-1}K_{r-n-1} - G_{p+n}H_{q+n}K_{r-n+1}) + G_p H_q K_{r+1} + G_{p-2} H_{q-2} K_r - G_{p-1} H_{q-1} G_{r+2}\bigr].$$
- **Note**: The final factor is printed as $G_{r+2}$ rather than $K_{r+2}$.
- **Counterexample**: Over `ℚ`, taking $G = H = F$ and $K = L$ at $p = 2, q = 2, r = 0, n = 0$,
  the left-hand side is $F_2^2 L_0 = 2$, while the printed right-hand side evaluates to $3$ (with
  $K_2 = 3$ replaced by $G_2 = 1$). Verified in
  `Papers.arxiv_2106_11838.sum_alt_cubic_add_add_sub_printed_counterexample` (`CubicSums.lean`).
- **Formalized statement**: Replacing $G_{r+2}$ by $K_{r+2}$ yields the valid identity proved in
  `Papers.arxiv_2106_11838.sum_alt_cubic_add_add_sub` (`CubicSums.lean`).

## Source & Attribution

- **Title**: *Some Weighted Generalized Fibonacci Number Summation Identities, Part 2*
- **Author(s)**: M. J. Kronenburg
- **Copyright**: Copyright © 2021 M. J. Kronenburg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11838 (`arXiv:2106.11838v2`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All 14 sections of the compiled LaTeX source (`main.tex`,
`arXiv:2106.11838`) are formalized inside `namespace Papers.arxiv_2106_11838` under standard Lean
axioms, built on canonical bilateral integer Fibonacci (`Int.fib`) and Lucas (`Int.lucas`)
sequences, general commutative-ring/characteristic-zero-field recurrence sequences (`IsGenFib`,
`genFib`), and Mathlib's real analysis (`Real.goldenRatio`, `ContDiff`, `HasSum`, `tsum`) for the
Taylor-limit and generating-function sections.

Six printed formula discrepancies in `main.tex` are recorded in
`## Formalization Notes`, each with a verified counterexample over `ℚ` and a proof of the repaired
identity.

## Section-to-Module Map

| Source section (`main.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Sec. 1 (L44–110): Quadratic weighted summation identities | [`QuadraticSums.lean`](Papers/arxiv_2106_11838/QuadraticSums.lean) | `quadDelta1`, `quadDelta2`, `quadP2`, `quadQ2`, weighted sums with weights $1, k, \dots, k^5$, and $d=0, b=0$ reductions |
| Sec. 2 (L111–169): Special cases $d=b$ and $d=-b$ | [`QuadraticSums.lean`](Papers/arxiv_2106_11838/QuadraticSums.lean) | Specialized $Q_2$ formulas, Taylor limit formula, and $b=1, d=\pm 1$ limits to $x = \mp 1$ |
| Sec. 3 (L170–215): Cubic weighted summation identities | [`CubicSums.lean`](Papers/arxiv_2106_11838/CubicSums.lean) | Four general weighted cubic summation formulas (``–``) in ring, field, and rational forms |
| Sec. 4 (L216–307): Generalized Fibonacci identities | [`Identities.lean`](Papers/arxiv_2106_11838/Identities.lean) | `IsGenFib`, `genFib`, canonical embeddings of `Int.fib` and `Int.lucas`, and all algebraic generalized Fibonacci identities |
| Sec. 5 (L308–477): Derivation of quadratic summation identities | [`QuadraticSums.lean`](Papers/arxiv_2106_11838/QuadraticSums.lean) | $Z_1, Z_2, Z_1^*, Z_2^*$, $G_m G_n / L_m L_n / F_m L_n / L_m F_n$ sums, $R_1, R_2, S_1, S_2$, ``, ``, and $d=b$ binomial step |
| Sec. 6 (L478–524): Derivation of cubic summation identities | [`CubicSums.lean`](Papers/arxiv_2106_11838/CubicSums.lean) | Triple-product reduction and auxiliary weighted quadratic and alternating linear sums |
| Sec. 7 (L525–642): Cubic and quartic Fibonacci/Lucas sums | [`Identities.lean`](Papers/arxiv_2106_11838/Identities.lean), [`CubicSums.lean`](Papers/arxiv_2106_11838/CubicSums.lean) | Product-to-sum summands (``–``), power reductions, and closed-form sums of $F_k^3, F_{2k}^3, F_k^4, L_k^3, L_k^4$ |
| Sec. 8 (L643–705): Derivation of quadratic binomial sums | [`BinomialSums.lean`](Papers/arxiv_2106_11838/BinomialSums.lean) | `kronDelta`, shifted self-product, linear binomial Fibonacci sum, and alternating/plain binomial moment sums |
| Sec. 9 (L706–789): Infinite series and generating functions | [`GeneratingFunctions.lean`](Papers/arxiv_2106_11838/GeneratingFunctions.lean) | Bilateral Binet Lucas formula, denominator factorizations/nonvanishing, exponential growth bounds, all 12 quadratic and cubic generating functions (`HasSum` and `tsum`), and convergence-radius sharpness |
| Sec. 10 (L790–830): Simplification & fast binary computation | [`Identities.lean`](Papers/arxiv_2106_11838/Identities.lean) | Multilinear basis-invariance theorem for sums of products and fast binary evaluation (`fastFibLucasPair`, `fastFib`, `fastGenFib`) |
| Sec. 11 (L831–1327): List of quadratic examples | [`QuadraticExamples.lean`](Papers/arxiv_2106_11838/QuadraticExamples.lean) | All 74 quadratic summation examples ($x = \pm 1, \pm 2, \pm 3, \pm 1/2, \pm 1/3$) and concrete `ℚ` benchmark |
| Sec. 12 (L1328–1439): List of cubic examples | [`CubicSums.lean`](Papers/arxiv_2106_11838/CubicSums.lean) | All 7 generalized cubic examples (``–`` and companions) and all weighted Fibonacci/Lucas cubic and quartic examples |
| Sec. 13 (L1440–1685): List of quadratic binomial examples | [`BinomialSums.lean`](Papers/arxiv_2106_11838/BinomialSums.lean), [`BinomialAltSums.lean`](Papers/arxiv_2106_11838/BinomialAltSums.lean) | All 18 quadratic binomial identities for $x = 1$ and all 13 alternating quadratic binomial identities for $x = -1$ |
| Sec. 14 (L1686–1735): List of cubic binomial examples | [`BinomialCubicSums.lean`](Papers/arxiv_2106_11838/BinomialCubicSums.lean) | All 6 cubic binomial summation identities and concrete `ℚ` specialization on `Int.fib` and `Int.lucas` |

## Building

```bash
lake build
```

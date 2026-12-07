# Chebyshev–Fibonacci Polynomial Relations Using Generating Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint:

> Robert Frontczak and Taras Goy, *Chebyshev-Fibonacci polynomial relations using generating functions*, `arXiv:2103.08015v1` (`math.CO`, submitted 14 March 2021).

## Formalization Notes

The notes below record ten typographical discrepancies encountered while formalizing the compiled source `main.tex` of Robert Frontczak and Taras Goy, *Chebyshev-Fibonacci polynomial relations using generating functions* (`arXiv:2103.08015v1`). In each case, the Lean development includes both a machine-checked counterexample to the literal printed formula on its intended domain and a proof of the amended statement following the authors' generating-function method.

---

### 1. Section 3, Corollary 4, Identity 3 (`main.tex`, line 275)

- **Printed formula**:
  $$9x^2 F_{2n}(3x) = C_{2n+1}(x) - C_{2n-1}(x) - (27x^2 - 4) \sum_{k=1}^{n-1} C_{2(n-k)-1}(x) F_{2k+1}(3x) \quad (n \ge 1).$$
- **Note**: Substituting $x \mapsto 3x$ into the first identity of Theorem 2 (``, `main.tex` line 217, where the sum starts at $k = 0$) and using $F_{2n+1}(3x) - F_{2n-1}(3x) = 3x F_{2n}(3x)$ retains the $k = 0$ summand $(27x^2 - 4) C_{2n-1}(x) F_1(3x)$. At $(n, x) = (1, 1)$, the left-hand side evaluates to $9 \cdot F_2(3) = 27$, whereas the printed right-hand side (with empty sum $\sum_{k=1}^0$) evaluates to $C_3(1) - C_1(1) = 99 - 3 = 96$.
- **Counterexample**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_cor4_eq3_counterexample` (`OrdinaryIdentities.lean`).
- **Formalized statement**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.nine_mul_X_sq_mul_fibonacciPoly_two_mul_comp` (`OrdinaryIdentities.lean`), summing over $0 \le k \le n - 1$ (`Finset.range n`).

---

### 2. Section 3, Corollary 4, Identity 7 (`main.tex`, line 281)

- **Printed formula**:
  $$6x F_{2n}(3x) = x B_{2n}(x) - (27x^2 - 4) \sum_{k=1}^{n-1} B_{2(n-k)}(x) F_{2k}(3x) \quad (n \ge 1).$$
- **Note**: Substituting $x \mapsto 3x$ into `\eqref{f2-u1}` (`main.tex` line 246, $2x F_{2n}(x) = x U_{2n-1}(x) - (3x^2 - 4)\sum_{k=1}^{n-1} U_{2(n-k)-1}(x) F_{2k}(x)$) produces $3x B_{2n}(x)$ rather than $x B_{2n}(x)$ as the leading right-hand term. At $(n, x) = (1, 1)$, the left-hand side is $6 \cdot F_2(3) = 18$, whereas the printed right-hand side is $B_2(1) = 6$.
- **Counterexample**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_cor4_eq7_counterexample` (`OrdinaryIdentities.lean`).
- **Formalized statement**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.six_mul_X_mul_fibonacciPoly_two_mul_comp` (`OrdinaryIdentities.lean`), with leading right-hand term `3 * X * balancingPoly R (2 * n)`.

---

### 3. Section 4, Theorem 5, Identities `\eqref{exp-t-f}` and `\eqref{exp-u-f}` (`main.tex`, lines 295–299)

- **Printed formulas**: Both right-hand sums in Theorem 5 (`` on line 296 and `` on line 298) are printed with upper summation limit $n - 1$:
  $$\sum_{k=1}^{n-1} \binom{n}{k} 2^{k-1} \bigl(\sqrt{x^2-1}\bigr)^{n-k} \bigl(1 + (-1)^{n-k}\bigr) F_k(x),$$
  $$\sum_{k=1}^{n-1} \binom{n}{k} 2^{k-1} \bigl(\sqrt{x^2-1}\bigr)^{n-1-k} \bigl(\alpha(x) - (-1)^{n-k}\beta(x)\bigr) F_k(x).$$
- **Note**: On the right-hand side, at $k = n$ the parity factors evaluate to $1 + (-1)^0 = 2$ and $\alpha(x) - \beta(x) = 2\sqrt{x^2-1}$, contributing the nonzero term $2^n F_n(x)$ (as shown in the unsimplified sum $\sum_{k=1}^n$ in the proof on `main.tex` line 317). At $(n, x) = (1, 2)$, both left-hand sides equal $2$, while both printed right-hand sums over $1 \le k \le 0$ are empty ($0$).
- **Counterexamples**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_thm5_eq1_counterexample` and `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_thm5_eq2_counterexample` (`ExponentialIdentities.lean`).
- **Amended theorems**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.sum_choose_chebyshevT_eq_sum_choose_fibonacciPoly`, `Papers.arxiv_2103_08015.ChebyshevFibonacci.sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly_split`, and `Papers.arxiv_2103_08015.ChebyshevFibonacci.sum_choose_chebyshevU_eq_sum_choose_fibonacciPoly` (`ExponentialIdentities.lean`), summing over $1 \le k \le n$ (`Finset.Icc 1 n`).

---

### 4. Section 4, Proof of Theorem 7, Second Functional Equation (`main.tex`, lines 374–375)

- **Printed formula**:
  $$\sqrt{x^2-1}\sinh\Bigl(\frac{(2x^3-x)\sqrt{x^2+4}}{x^2+2}z\Bigr)\omega_2(z,x) = 2\sqrt{x^2+4}\Bigl(x\sinh\bigl(2x\sqrt{x^2-1}z\bigr) + \sqrt{x^2-1}\cosh\bigl(2x\sqrt{x^2-1}z\bigr)\Bigr)\phi_2\Bigl(\frac{4x^2-2}{x^2+2}z, x\Bigr).$$
- **Note**: Combining the closed forms for $\omega_2(z, x)$ (`main.tex` lines 144–145; note line 368 also writes `\eqref{egf-u1}` where $\omega_2$ is used) and $\phi_2(z, x)$ (``, line 161) places the factor $2$ on the left-hand side rather than the right-hand side. At $(z, x) = (1, 2)$, the printed right-hand side equals $4$ times the nonzero left-hand side. (The second binomial identity of Theorem 7 on lines 364–365 itself reflects the factor $2$ on the left-hand side and holds as stated.)
- **Counterexample**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_thm7_proof_eq2_counterexample` (`ExponentialGenFun.lean`).
- **Amended theorems**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.omega2Series_functional_eq` and `Papers.arxiv_2103_08015.ChebyshevFibonacci.omega2Fun_functional_eq` (`ExponentialGenFun.lean`).

---

### 5. Section 4, Theorem 8, Identity 4 (`main.tex`, lines 390–391)

- **Printed formula**:
  $$\sum_{k=0}^{n} \binom{n}{k} \Bigl(\frac{\sqrt{x^2+4}(2x^2-1)}{x}\Bigr)^{n-k-1}\bigl(1-(-1)^{n-k}\bigr) U_{2k+1}(x) = x \sum_{k=1}^{n} \binom{n}{k} \Bigl(\frac{4x^2-2}{x}\Bigr)^{k-1} \bigl(2x\sqrt{x^2-1}\bigr)^{n-k-1} \bigl(\alpha^2(x)-(-1)^{n-k}\beta^2(x)\bigr) F_k(x).$$
- **Note**: Extracting coefficients from the exponential generating function relation between $\omega_1(z, x)$ and $\phi\bigl(\frac{4x^2-2}{x}z, x\bigr)$ gives a right-hand prefactor of $2x$ (matching Identity 2 on line 387) rather than $x$. At $(n, x) = (1, 2)$, the left-hand side is $2 U_1(2) = 8$, while the printed right-hand side is $2 \cdot (4\cdot 2\sqrt{3}) / (4\sqrt{3}) = 4$.
- **Counterexample**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_thm8_eq4_counterexample` (`MixedExponentialIdentities.lean`).
- **Formalized statement**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.sum_choose_chebyshevU_two_mul_add_one_eq_fibonacciPoly` (`MixedExponentialIdentities.lean`), with right-hand prefactor `2 * x`.

---

### 6. Section 4, Theorem 8, Identity 6 (`main.tex`, lines 394–395)

- **Printed formula**:
  $$x\sum_{k=0}^{n} \binom{n}{k} \Bigl(\frac{x^2+2}{2x}\Bigr)^{k-1} \Bigl(\frac{x\sqrt{x^2+4}}{x}\Bigr)^{n-k-1} \bigl(\rho(x)-(-1)^{n-k}\sigma(x)\bigr) U_k(x) = \sum_{k=0}^{n} \binom{n}{k} \Bigl(\frac{(x^2+2)\sqrt{x^2-1}}{2x}\Bigr)^{n-k-1} \bigl(\alpha(x)-(-1)^{n-k}\beta(x)\bigr) F_{2k+1}(x).$$
- **Note**: In the second power on the left-hand side, the denominator is printed as $x$ instead of $2$ (compare Identities 5, 7, and 8 on lines 392, 396, and 400, which have $\frac{x\sqrt{x^2+4}}{2}$). At $(n, x) = (1, 3)$, the printed left-hand side evaluates to $\frac{252}{11}$ whereas the right-hand side evaluates to $\frac{186}{11}$.
- **Counterexample**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_thm8_eq6_counterexample` (`MixedExponentialIdentities.lean`).
- **Formalized statement**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.sum_choose_chebyshevU_eq_fibonacciPoly_two_mul_add_one` (`MixedExponentialIdentities.lean`), with left-hand base `x * Complex.sqrt (x ^ 2 + 4) / 2`.

---

### 7. Section 4, Theorem 8, Identity 7 (`main.tex`, lines 396–397)

- **Printed formula**:
  $$\sum_{k=0}^{n} \binom{n}{k} \Bigl(\frac{x^2+2}{2x}\Bigr)^k \Bigl(\frac{x\sqrt{x^2+4}}{2}\Bigr)^{n-k-1} \bigl(1-(-1)^{n-k}\bigr) T_k(x) = \sum_{k=1}^{n} \binom{n}{k} \Bigl(\frac{(x^2+2)\sqrt{x^2-1}}{2x}\Bigr)^{n-k} \bigl(1+(-1)^{n-k}\bigr) F_{2k}(x).$$
- **Note**: Factoring $\bigl(\frac{x\sqrt{x^2+4}}{2}\bigr)^{n-k} = \frac{x\sqrt{x^2+4}}{2}\bigl(\frac{x\sqrt{x^2+4}}{2}\bigr)^{n-k-1}$ and canceling $\frac{\sqrt{x^2+4}}{2}$ leaves a leading factor $x$ on the left-hand side (matching Identities 5 and 8 on lines 392 and 400). At $(n, x) = (1, 2)$, the printed left-hand side evaluates to $2$, whereas the right-hand side evaluates to $2 F_2(2) = 4$.
- **Counterexample**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_thm8_eq7_counterexample` (`MixedExponentialIdentities.lean`).
- **Formalized statement**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.sum_choose_chebyshevT_eq_fibonacciPoly_two_mul` (`MixedExponentialIdentities.lean`), with leading left-hand factor `x`.

---

### 8. Section 4, Theorem 8, Identity 8 (`main.tex`, lines 400–401)

- **Printed formula**:
  $$x\sum_{k=0}^{n} \binom{n}{k} \Bigl(\frac{x^2+2}{2x}\Bigr)^{k-1} \Bigl(\frac{x\sqrt{x^2+4}}{2}\Bigr)^{n-k-1} \bigl(1-(-1)^{n-k}\bigr) U_k(x) = \sum_{k=0}^{n} \binom{n}{k} \Bigl(\frac{(x^2+2)\sqrt{x^2-1}}{2x}\Bigr)^{n-k-1} \bigl(\alpha(x)+(-1)^{n-k}\beta(x)\bigr) F_{2k}(x).$$
- **Note**: In $\omega\bigl(\frac{x^2+2}{2x}z, x\bigr)$, the hyperbolic factor $x\sinh(\cdots) + \sqrt{x^2-1}\cosh(\cdots)$ has coefficients proportional to $\alpha(x) - (-1)^m \beta(x)$ rather than $\alpha(x) + (-1)^m \beta(x)$ (compare Identity 6 on line 395). At $(n, x) = (1, 2)$, the $k = 1$ summand on the printed right-hand side contains $\alpha(2) + \beta(2) = 4$ instead of $\alpha(2) - \beta(2) = 2\sqrt{3}$, yielding $\frac{16}{3\sqrt{3}}$ on the printed right-hand side against $\frac{8}{3}$ on the left-hand side.
- **Counterexample**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_thm8_eq8_counterexample` (`MixedExponentialIdentities.lean`).
- **Formalized statement**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.sum_choose_chebyshevU_eq_fibonacciPoly_two_mul` (`MixedExponentialIdentities.lean`), with right-hand factor `alpha x - (-1 : ℂ) ^ (n - k) * beta x`.

---

### 9. Section 4, Theorem 8, Identity 9 (`main.tex`, lines 402–403)

- **Printed formula**:
  $$x\sum_{k=0}^{n} \binom{n}{k} \Bigl(\frac{x^2+2}{4x^2-2}\Bigr)^k \Bigl(\frac{x\sqrt{x^2+4}}{2}\Bigr)^{n-k} \bigl(1-(-1)^{n-k}\bigr) T_{2k+1}(x) = \sum_{k=0}^{n} \binom{n}{k} \Bigl(\frac{x(x^2+2)\sqrt{x^2-1}}{2x^2-1}\Bigr)^{n-k} \bigl(\alpha(x)+(-1)^{n-k}\beta(x)\bigr) F_{2k}(x).$$
- **Note**: Dividing the exponential generating function relation by $\sqrt{x^2+4}$ reduces the exponent on $\frac{x\sqrt{x^2+4}}{2}$ from $n - k$ to $n - k - 1$ while contributing the leading factor $x$ (compare Identities 10–12 on lines 404–409). At $(n, x) = (1, 2)$, the printed left-hand side evaluates to $8\sqrt{8}$, whereas the right-hand side evaluates to $8$.
- **Counterexample**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_thm8_eq9_counterexample` (`MixedExponentialIdentities.lean`).
- **Formalized statement**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.sum_choose_chebyshevT_two_mul_add_one_eq_fibonacciPoly_two_mul` (`MixedExponentialIdentities.lean`), with left-hand exponent `(n : ℤ) - k - 1`.

---

### 10. Section 5, Corollary 9, Identity 5 (`main.tex`, lines 439–440)

- **Printed formula**:
  $$5 L_{2(2n-1)} = 9 \cdot 4^n + 36 \cdot 4^{-n} + 11 \sum_{k=1}^{n-1} \bigl(4^k - 4^{-k}\bigr) L_{2(2n-2k-1)} \quad (n \ge 1).$$
- **Note**: Specializing $x^2 F_{2n-1}(x) = x T_{2n-1}(x) - (3x^2 - 4)\sum_{k=1}^{n-1} T_{2(n-k)-1}(x) F_{2k}(x)$ (`main.tex` line 245) at $x = 3/2$ and multiplying by $-20$ yields coefficient $15$ (matching the preceding four identities of Corollary 9 on lines 434–438) rather than $5$ on $L_{2(2n-1)}$. At $n = 1$, $L_2 = 3$, so the printed left-hand side is $5 \cdot 3 = 15$, while the right-hand side is $9 \cdot 4 + 36 \cdot 4^{-1} = 45$.
- **Counterexample**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.erratum_cor9_eq5_counterexample` (`FibonacciLucasIdentities.lean`).
- **Formalized statement**: `Papers.arxiv_2103_08015.ChebyshevFibonacci.fifteen_mul_lucas_two_mul_sub_one` (`FibonacciLucasIdentities.lean`), with left-hand side `15 * (Nat.lucas (2 * (2 * n - 1)) : K)`.

## Source & Attribution

- **Title**: *Chebyshev-Fibonacci polynomial relations using generating functions*
- **Author(s)**: Robert Frontczak, Taras Goy
- **Copyright**: Copyright © 2021 Robert Frontczak, Taras Goy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.08015 (`arXiv:2103.08015v1`); arXiv `math.CO` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated into Lean 4, including repairs and counterexamples for ten typographical discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, generating-function identity, functional equation, theorem, corollary, and numerical specialization in Sections 1–5 of `arXiv:2103.08015v1` is formalized inside `namespace Papers.arxiv_2103_08015` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No external megatheorems and no unproved conjecture hypotheses are used.

All statements are formulated on canonical shared carriers:

- Chebyshev polynomials of the first and second kinds: `Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U` (`Mathlib.RingTheory.Polynomial.Chebyshev`).
- Catalan's Fibonacci polynomials: `Polynomial.fibonacciPoly` (`PaperLib.NumberTheory.FibonacciPolynomial.Basic`).
- Fibonacci and Lucas numbers: `Nat.fib` and `Nat.lucas`, together with `LinearRecurrence.lucasV` (`PaperLib.Data.Nat.Zeckendorf`, `PaperLib.Algebra.LinearRecurrence.Lucas`).
- Ordinary and exponential generating series: `PowerSeries`, `LinearRecurrence.orderTwo` (`PaperLib.Algebra.LinearRecurrence.GeneratingFunction`), and `PowerSeries.egf` (`PaperLib.Combinatorics.Analytic.GeneratingSeries`), alongside complex analytic `HasSum` / `tsum` identities on `ℂ`.

Where rational bases or square-root denominators appear in complex Binet formulas, exponential generating functions, or Section 4 binomial identities, explicit non-vanishing hypotheses (`x ≠ 0`, `x ^ 2 - 1 ≠ 0`, `x ^ 2 + 2 ≠ 0`, `x ^ 2 + 4 ≠ 0`, `2 * x ^ 2 - 1 ≠ 0`) are included whenever required to avoid division by zero. Ten typographical discrepancies in `arXiv:2103.08015v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2103_08015.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2103_08015/Preliminaries.lean` | Section 1 characteristic roots (`alpha`, `beta`, `rho`, `sigma`), complex Binet formulas, binomial sum expansions for `T_n`, `U_n`, and `F_n`, even/odd three-term recurrences, and Section 3 balancing (`balancingPoly`) and Lucas-balancing (`lucasBalancingPoly`) polynomials with Chebyshev composition bridges (``) |
| `Papers/arxiv_2103_08015/OrdinaryIdentities.lean` | Section 2 ordinary generating functions (``–``, ``–``), 18 formal power-series functional equations over `R[X]`, Section 3 Theorem 1 (``), Theorem 2 (``), Theorem 3 (``), Corollary 4 (balancing / Lucas-balancing identities), and counterexamples for Discrepancies 1–2 |
| `Papers/arxiv_2103_08015/ExponentialGenFun.lean` | Section 2 formal (`PowerSeries ℂ`) and complex analytic (`HasSum` / `tsum`) exponential generating functions (``–``), all Section 4 formal EGF functional equations, repaired analytic functional equation `omega2Fun_functional_eq`, and counterexample for Discrepancy 4 |
| `Papers/arxiv_2103_08015/ExponentialIdentities.lean` | Section 4 Theorem 5 (``, ``), Theorem 6 (``, ``), Theorem 7 (even-index binomial identities), and counterexamples for Discrepancy 3 |
| `Papers/arxiv_2103_08015/MixedExponentialIdentities.lean` | Section 4 Theorem 8 (all 12 mixed-index binomial identities across Regimes A, B, and C) and counterexamples for Discrepancies 5–9 |
| `Papers/arxiv_2103_08015/Specializations.lean` | Section 5 evaluations of `T_n`, `U_n`, and `F_n` at `3 / 2` (``), `Complex.I / 2`, `Real.sqrt 5 / 2`, `-Real.sqrt 5`, and `4` in terms of `Nat.fib` and `Nat.lucas` |
| `Papers/arxiv_2103_08015/FibonacciLucasIdentities.lean` | Section 5 Corollaries 9, 10, and 11 (Fibonacci and Lucas summation and binomial identities) and counterexample for Discrepancy 10 |

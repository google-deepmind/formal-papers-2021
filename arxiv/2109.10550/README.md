# Bell-Based Apostol-Type Polynomials and Their Properties (`arXiv:2109.10550v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the mathematical discrepancies and domain clarifications identified between the compiled LaTeX source (`main.tex`, `arXiv:2109.10550v1`, Nabiullah Khan and Saddam Husain, *Bell based Apostol type polynomials and its properties*) and the Lean 4 formalization in `Papers.arxiv_2109_10550`. Each item below cites the exact compiled source location, states the mathematical discrepancy, points to compiling Lean counterexamples on canonical complex and natural-number carriers where applicable, and documents the formalized statements.

---

### 1. Parameter Domain of $\delta$ and Pole at $(\lambda, \delta) = (-1, 0)$

- **Source location**:
  - Section 1, Eq. (1.21) (`main.tex`, lines 202–205)
  - Section 2, Definition 2.1, Eq. (2.1) (`main.tex`, lines 232–239)
  - Section 3, Theorem 3.3, Eq. (3.4) (`main.tex`, lines 434–438)
- **Note**:
  In Eq. (1.21) and Definition 2.1 (Eq. (2.1)), the parameters are stated as $\alpha \in \mathbb{N}_0$ and $\lambda, \eta, \delta \in \mathbb{C}$, defining ${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$ via the exponential generating series
  $$\sum_{n \ge 0} {}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) \frac{t^n}{n!} = \left(\frac{2^\eta t^\delta}{\lambda e^t + 1}\right)^\alpha e^{x_1 t + x_2(e^t - 1)} \qquad (\lvert t \rvert < \lvert \log(-\lambda) \rvert).$$
  1. For non-integer complex exponents $\delta \in \mathbb{C} \setminus \mathbb{N}_0$ with $\alpha \ge 1$ (for instance $\alpha = 1, \lambda = 1, \eta = 0, x_1 = x_2 = 0$, and $\delta = 1/2$ or $\delta = -1$), the right-hand side is not analytic at $t = 0$ and cannot be represented by any convergent power series $\sum_{n=0}^{\infty} a_n \frac{t^n}{n!}$ on any interval $(0, r)$ with $r > 0$. Moreover, Theorem 3.3 (Eq. (3.4)) indexes the polynomial degree as $n + \delta$ and writes $(n + \delta)!$, which requires $\delta \in \mathbb{N}_0$.
  2. When $\lambda = -1$, $-\lambda = 1$ has principal logarithm $\log(1) = 0$, so the open disk $\{t \in \mathbb{C} : \lvert t \rvert < \lvert \log(-\lambda) \rvert\}$ is empty; for $\delta = 0$ and $\alpha \ge 1$, the denominator $\lambda e^t + 1 = 1 - e^t$ vanishes at $t = 0$, giving a pole rather than a power series at $t = 0$. (When $\lambda = -1$ and $\delta \ge 1$, the factor $t / (1 - e^t)$ has a removable singularity at $t = 0$, as used in Eq. (1.23).)
- **Lean counterexamples** (`Papers/arxiv_2109_10550/DerivativesAndErrata.lean`):
  - `Papers.arxiv_2109_10550.not_exists_hasSum_genFun_half` ($\alpha = 1, \lambda = 1, \eta = 0, x_1 = x_2 = 0, \delta = 1/2$)
  - `Papers.arxiv_2109_10550.not_exists_hasSum_genFun_neg_one` ($\alpha = 1, \lambda = 1, \eta = 0, x_1 = x_2 = 0, \delta = -1$)
  - `Papers.arxiv_2109_10550.norm_log_neg_neg_one` and `Papers.arxiv_2109_10550.not_exists_hasSum_genFun_lam_neg_one_delta_zero` ($\alpha = 1, \lambda = -1, \eta = 0, x_1 = x_2 = 0, \delta = 0$)
- **Amended formalization**:
  In `Definition.lean` and `Properties.lean`, $\delta$ is typed as `delta : ℕ` ($\delta \in \mathbb{N}_0$). The analytic generating-function identity `hasSum_bellApostolPoly` is proved for all $\lambda \in \mathbb{C} \setminus \{0, -1\}$ on $\lvert t \rvert < \lvert \log(-\lambda) \rvert$ (together with `hasSum_bellApostolPoly_zero_lam` on all of $\mathbb{C}$ for $\lambda = 0$ and `hasSum_bellApostolGenFun_neg_one` on $\lvert t \rvert < 2\pi$ for $\lambda = -1$ and $\delta > 0$), and Theorem 3.3 (`bivariateBellPoly_eq_bellApostolPoly_order_one`) assumes `lam ≠ -1 ∨ 0 < delta`.

---

### 2. Left Subscript $\mathfrak{B}$ on the First Summand Factor in Theorem 2.1 (Eq. (2.3))

- **Source location**:
  - Section 2.1, Theorem 2.1, Eq. (2.3) (`main.tex`, lines 268–273; cf. lines 281 and 288 of the proof)
- **Note**:
  Eq. (2.3) prints
  $${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) = \sum_{k=0}^{n} \binom{n}{k} {}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(x_1; \lambda; \eta, \delta)\, \mathfrak{B}_{n-k}(x_2),$$
  carrying the left subscript $\mathfrak{B}$ on the single-variable polynomial in the summand. In the paper's notation (see Theorem 2.3, lines 319 and 326), the single-variable Bell-based polynomial ${}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(y; \lambda; \eta, \delta)$ denotes ${}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(0, y; \lambda; \eta, \delta)$, whereas the proof of Theorem 2.1 (lines 281 and 288) uses the Lu–Luo generalized Apostol-type polynomial $\mathcal{F}_k^{(\alpha)}(x_1; \lambda; \eta, \delta) = {}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(x_1, 0; \lambda; \eta, \delta)$. With ${}_{\mathfrak{B}}\mathcal{F}_k^{(\alpha)}(0, x_1; \lambda; \eta, \delta)$ in the summand, Eq. (2.3) fails at $(n, \alpha, x_1, x_2) = (2, 0, 1, 0)$, where the left-hand side is $\mathfrak{B}_2(1, 0) = 1$ and the printed right-hand side is $\sum_{k=0}^{2} \binom{2}{k} \mathfrak{B}_k(0, 1)\, \mathfrak{B}_{2-k}(0) = 2$.
- **Lean counterexample** (`Papers/arxiv_2109_10550/DerivativesAndErrata.lean`):
  - `Papers.arxiv_2109_10550.theorem_2_1_printed_counterexample`
- **Repaired formalization** (`Papers/arxiv_2109_10550/Properties.lean`):
  - `Papers.arxiv_2109_10550.bellApostolPoly_eq_sum_luLuoApostol_touchard`, using `luLuoApostolPoly k alpha x₁ lam eta delta` in accordance with the proof of Theorem 2.1.

---

### 3. Polynomial Index $n$ Instead of $n - j$ in Theorem 3.4 (Eq. (3.5))

- **Source location**:
  - Section 3, Theorem 3.4, Eq. (3.5) (`main.tex`, lines 458–462)
- **Note**:
  Eq. (3.5) prints
  $${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta) = \sum_{j=0}^{n} \sum_{k \ge 0} \binom{n}{j} (x_1)_k\, \mathcal{S}_2(j, k)\, {}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_2; \lambda; \eta, \delta),$$
  with subscript $n$ instead of $n - j$ on the final factor ${}_{\mathfrak{B}}\mathcal{F}_{n-j}^{(\alpha)}(x_2; \lambda; \eta, \delta) = {}_{\mathfrak{B}}\mathcal{F}_{n-j}^{(\alpha)}(0, x_2; \lambda; \eta, \delta)$. As printed, at $(n, \alpha, x_1, x_2) = (1, 0, 2, 0)$, the left-hand side evaluates to ${}_{\mathfrak{B}}\mathcal{F}_1^{(0)}(2, 0; \lambda; \eta, \delta) = 2$, while the printed right-hand side evaluates to $\sum_{j=0}^{1} \binom{1}{j} 2^j \cdot {}_{\mathfrak{B}}\mathcal{F}_1^{(0)}(0, 0; \lambda; \eta, \delta) = 3 \cdot 0 = 0$.
- **Lean counterexample** (`Papers/arxiv_2109_10550/DerivativesAndErrata.lean`):
  - `Papers.arxiv_2109_10550.theorem_3_4_printed_counterexample`
- **Repaired formalization** (`Papers/arxiv_2109_10550/Properties.lean`):
  - `Papers.arxiv_2109_10550.bellApostolPoly_eq_sum_descPochhammer_stirlingSecond` (finite sum over $k \le j$) and `Papers.arxiv_2109_10550.bellApostolPoly_eq_sum_tsum_descPochhammer_stirlingSecond` (`tsum` over $k \in \mathbb{N}_0$), with subscript `n - j`.

---

### 4. Parameter Specialization in Remark 2.1 ($\eta = \delta = \lambda = 1$ vs. $\delta = 0$)

- **Source location**:
  - Section 2, Remark 2.1 (`main.tex`, lines 248–250)
- **Note**:
  Remark 2.1 states that choosing $\eta = \delta = \lambda = 1$ in Eq. (2.1) reduces ${}_{\mathfrak{B}}\mathcal{F}_n^{(\alpha)}(x_1, x_2; \lambda; \eta, \delta)$ to "Bell based Euler polynomials of order $\alpha$". With $\eta = \delta = \lambda = 1$, the generating factor is $\left(\frac{2t}{e^t + 1}\right)^\alpha$, which defines the Bell-based **Genocchi** polynomials of order $\alpha$ (reducing at $x_2 = 0, \alpha = 1$ to `Polynomial.genocchi`), whereas Bell-based **Euler** polynomials of order $\alpha$ correspond to $\eta = \lambda = 1, \delta = 0$ (matching Eq. (1.24), reducing at $x_2 = 0, \alpha = 1$ to `Polynomial.euler`).
- **Formalization** (`Papers/arxiv_2109_10550/Definition.lean`, `Properties.lean`):
  - `bellApostolEulerPoly` (`hasSum_bellApostolEulerPoly`, `bivariateBellPoly_eq_bellApostolEulerPoly_order_one`) preserves Remark 2.1's literal parameters $\eta = \delta = \lambda = 1$ and is bridged to `apostolGenocchiOrderPoly` and `Polynomial.genocchi` via `bellApostolEulerPoly_zero_right` and `bellApostolEulerPoly_one_zero_right`.
  - The Euler-parameter specialization $\eta = \lambda = 1, \delta = 0$ is likewise proved via `hasSum_bellApostolPoly_eulerParams`, `bellApostolPoly_eulerParams_zero_right`, `bellApostolPoly_eulerParams_one_zero_right`, and `bivariateBellPoly_eq_bellApostolPoly_eulerParams_order_one`.

---

### 5. Order $\alpha \in \mathbb{N}_0$ in Section 1 Background Equations (1.16)–(1.18)

- **Source location**:
  - Section 1, Eqs. (1.16)–(1.18) (`main.tex`, lines 154–188)
- **Note**:
  Equations (1.16)–(1.18) introduce the generalized Apostol–Bernoulli, Apostol–Euler, and Apostol–Genocchi polynomials of order $\alpha \in \mathbb{C}$, before specializing to $\alpha \in \mathbb{N}_0$ in Eq. (1.21) and the reductions Eqs. (1.23)–(1.25). Moreover, for generic $\lambda$ in Eqs. (1.16) and (1.18) (such as $\lambda = 2$ in Eq. (1.16) and $\lambda = 1$ in Eq. (1.18) at $x_1 = 0$), the generating functions vanish at $t = 0$ and behave like $t^\alpha$ as $t \to 0^+$, so they admit no power-series expansion at $t = 0$ for fractional orders such as $\alpha = 1/2$.
- **Lean counterexamples** (`Papers/arxiv_2109_10550/DerivativesAndErrata.lean`):
  - `Papers.arxiv_2109_10550.not_exists_hasSum_apostolBernoulli_half` ($\alpha = 1/2, \lambda = 2, x_1 = 0$)
  - `Papers.arxiv_2109_10550.not_exists_hasSum_apostolGenocchi_half` ($\alpha = 1/2, \lambda = 1, x_1 = 0$)
- **Formalization** (`Papers/arxiv_2109_10550/Definition.lean`):
  - `apostolBernoulliOrderPoly`, `apostolEulerOrderPoly`, and `apostolGenocchiOrderPoly` are typed with `alpha : ℕ` ($\alpha \in \mathbb{N}_0$), matching Eq. (1.21) and Eqs. (1.23)–(1.25).

---

### Routine Notational Conventions

- In Section 1 (Eqs. (1.19)–(1.20), lines 192 and 197), the summation variable under $\sum$ is printed as $n \ge 0$ while the summand varies in the first index $m$ of $\mathcal{S}_2(m, n; x_1)$ and $\mathcal{S}_2(m, n)$; formalized with summation index `m : ℕ` (`hasSum_stirlingSecondPoly`, `hasSum_stirlingSecond`).
- In Section 1 (Eqs. (1.23)–(1.25), lines 213, 217, and 221), the right-hand side writes $\mathcal{F}(x_1; \dots)$ as shorthand for $\mathcal{F}_n^{(\alpha)}(x_1; \dots)$; formalized with explicit indices `(n alpha : ℕ)`.
- Throughout Sections 2–4, theorems stated for $n \in \mathbb{N}$ (positive integers in the paper's notation) also hold at $n = 0$ (with truncated natural-number subtraction $0 - 1 = 0$ in Theorem 4.1, where both sides vanish) and are formalized uniformly for all `n : ℕ`.

## Source & Attribution

- **Title**: *Bell based Apostol type polynomials and its properties*
- **Author(s)**: Nabiullah Khan, Saddam Husain
- **Copyright**: Copyright © 2021 Nabiullah Khan, Saddam Husain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10550 (`arXiv:2109.10550v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are AI-generated mathematical formalizations adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, remarks, specializations, and theorems of Khan and Husain's preprint *Bell based Apostol type polynomials and its properties* (`arXiv:2109.10550v1`, `main.tex`).

Every formalizable result in the compiled source is proved without `sorry` or custom axioms, using formal power series (`PowerSeries ℂ`), univariate and bivariate polynomial rings (`ℂ[X]` and `MvPolynomial (Fin 2) ℂ`), and complex-analytic Taylor series convergence (`HasSum`) and differentiation (`HasDerivAt`, `deriv`, `Polynomial.derivative`). Source discrepancies and parameter-domain clarifications are documented with compiling Lean counterexamples in `## Formalization Notes`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Preliminaries`](Papers/arxiv_2109_10550/Preliminaries.lean) | Formal exponential generating series `formalEGF` and Taylor-series bridge `hasSum_of_differentiableOn_ball`; Touchard polynomials, Bell numbers, and bivariate Bell polynomials (Eqs. (1.1)–(1.3)); Stirling polynomials of the second kind (Eqs. (1.19)–(1.20)) and falling-factorial monomial expansion. |
| [`Definition`](Papers/arxiv_2109_10550/Definition.lean) | Bell-based Apostol-type polynomials `bellApostolPoly` (Eq. (2.1)) and numbers `bellApostolNum` (Eq. (2.2)), Lu–Luo generalized Apostol-type polynomials `luLuoApostolPoly` (Eq. (1.21)) and numbers `luLuoApostolNum` (Eq. (1.22)), polynomial carriers `bellApostolUnivariatePoly` and `bellApostolMvPoly`, complex-analytic convergence on the pole-free disk $\lvert t \rvert < \lvert \log(-\lambda) \rvert$, Remarks 2.1–2.3, and reductions (Eqs. (1.16)–(1.18), (1.23)–(1.25)). |
| [`Properties`](Papers/arxiv_2109_10550/Properties.lean) | Section 2.1 correlation and binomial identities (Theorems 2.1–2.4, Eqs. (2.3)–(2.6)) and Section 3 implicit summation, forward-difference, bivariate Bell recovery, and falling-factorial / Stirling expansions (Theorem 3.1, Remark 3.1, Theorems 3.2–3.4, Eqs. (3.1)–(3.5)). |
| [`DerivativesAndErrata`](Papers/arxiv_2109_10550/DerivativesAndErrata.lean) | Section 4 partial derivative formulas with respect to $x_1$ and $x_2$ (Theorems 4.1–4.2, Eqs. (4.1) and (4.3)), compiling Lean counterexamples for the source statement discrepancies, and the non-degenerate joint domain witness `intended_domain_joint_witness`. |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2109_10550.*`) | Notes |
|:--- |:--- |:--- |
| Eq. (1.1) (Bivariate Bell) | `bivariateBellPoly`, `bivariateBellSeries`, `hasSum_bivariateBellPoly`, `bivariateBellPoly_add` | Entire generating series on `ℂ` |
| Eq. (1.2) (Classical Bell / Touchard) | `touchardPoly`, `touchardPoly_eq_touchardBellPoly`, `touchardSeries`, `bivariateBellPoly_zero_left`, `hasSum_touchardPoly` | Specializes and bridges to `Combinatorics.touchardBellPoly` |
| Eq. (1.3) (Bell numbers) | `touchardPoly_one_right`, `bivariateBellPoly_zero_one`, `hasSum_bellNumber` | Bridges to `Nat.bell` |
| Eqs. (1.16)–(1.18) (Apostol–Bernoulli/Euler/Genocchi) | `apostolBernoulliOrderPoly`, `apostolEulerOrderPoly`, `apostolGenocchiOrderPoly` | `alpha : ℕ`; see `## Formalization Notes` #5 |
| Eqs. (1.19)–(1.20) (Stirling polynomials & numbers) | `stirlingSecondPoly`, `stirlingSecondPoly_zero`, `hasSum_stirlingSecondPoly`, `hasSum_stirlingSecond` | Sums over first index `m : ℕ` |
| Eqs. (1.21)–(1.22) (Lu–Luo Apostol polynomials) | `luLuoApostolPoly`, `luLuoApostolNum`, `hasSum_luLuoApostolPoly` | `delta : ℕ`; see `## Formalization Notes` #1 |
| Eqs. (1.23)–(1.25) (Apostol–Bernoulli/Euler/Genocchi reductions) | `apostolBernoulliOrderPoly_eq_luLuo`, `apostolEulerOrderPoly_eq_luLuo`, `apostolGenocchiOrderPoly_eq_luLuo`, `apostolBernoulliOrderPoly_one`, `apostolEulerOrderPoly_one` | Bridges at $\alpha = 1$ to `Polynomial.apostolBernoulli`, `Polynomial.apostolEuler`, `Polynomial.bernoulli`, `Polynomial.euler`, and `Polynomial.genocchi` |
| Definition 2.1, Eqs. (2.1)–(2.2) | `bellApostolPoly`, `bellApostolNum`, `hasSum_bellApostolPoly`, `hasSum_bellApostolNum`, `bellApostolUnivariatePoly`, `bellApostolMvPoly` | Also covers $\lambda = 0$ and $\lambda = -1, \delta > 0$; see `## Formalization Notes` #1 |
| Remark 2.1 ($\eta = \delta = \lambda = 1$) | `bellApostolEulerPoly`, `bellApostolEulerPoly_zero_order`, `hasSum_bellApostolEulerPoly`, `bellApostolEulerPoly_zero_right`, `hasSum_bellApostolPoly_eulerParams` | Literal $\eta = \delta = \lambda = 1$ gives Genocchi; $\delta = 0$ gives Euler; see `## Formalization Notes` #4 |
| Remark 2.2 ($\alpha = 0$) | `bellApostolPoly_zero_order` | Reduces to `bivariateBellPoly` |
| Remark 2.3 ($x_2 = 0$) | `bellApostolPoly_zero_right` | Reduces to `luLuoApostolPoly` |
| Section 2.1, Theorem 2.1 (Eq. (2.3)) | `bellApostolPoly_eq_sum_luLuoApostol_touchard` | Repaired with `luLuoApostolPoly` per proof; see `## Formalization Notes` #2 |
| Section 2.1, Theorem 2.2 (Eq. (2.4)) | `bellApostolPoly_eq_sum_luLuoApostolNum_bivariateBell` | Holds for all $n \in \mathbb{N}_0$ |
| Section 2.1, Theorem 2.3 (Eq. (2.5)) | `bellApostolPoly_eq_sum_bellApostol_pow` | Binomial expansion in $x_1$ |
| Section 2.1, Theorem 2.4 (Eq. (2.6)) | `bellApostolPoly_add_left_eq_sum_luLuoApostol_bivariateBell` | Shifted correlation identity |
| Section 3, Theorem 3.1 (Eq. (3.1)) | `bellApostolPoly_add_order_add` | Implicit addition in order and variables |
| Section 3, Remark 3.1 (Eq. (3.2)) | `bellApostolPoly_add_one_left` | Unit forward shift in $x_1$ |
| Section 3, Theorem 3.2 (Eq. (3.3)) | `bellApostolPoly_succ_add_one_sub` | Forward difference identity |
| Section 3, Theorem 3.3 (Eq. (3.4)) | `bivariateBellPoly_eq_bellApostolPoly_order_one`, `bivariateBellPoly_eq_bellApostolEulerPoly_order_one`, `bivariateBellPoly_eq_bellApostolPoly_eulerParams_order_one` | With `delta : ℕ` and `lam ≠ -1 ∨ 0 < delta`; see `## Formalization Notes` #1 & #4 |
| Section 3, Theorem 3.4 (Eq. (3.5)) | `bellApostolPoly_eq_sum_descPochhammer_stirlingSecond`, `bellApostolPoly_eq_sum_tsum_descPochhammer_stirlingSecond` | Repaired with index `n - j`; see `## Formalization Notes` #3 |
| Section 4, Theorem 4.1 (Eq. (4.1)) | `derivative_bellApostolUnivariatePoly`, `hasDerivAt_bellApostolPoly_left`, `deriv_bellApostolPoly_left` | Derivative with respect to $x_1$ |
| Section 4, Theorem 4.2 (Eq. (4.3)) | `hasDerivAt_bellApostolPoly_right`, `deriv_bellApostolPoly_right` | Derivative with respect to $x_2$ |

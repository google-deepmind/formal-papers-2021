# Formalization of `arXiv:2107.02571`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization (under standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`) of:

> Taekyun Kim, Dmitry V. Dolgy, Dae San Kim, Hye Kyung Kim, Seong Ho Park,
> *A note on degenerate generalized Laguerre polynomials and Lah numbers*,
> `arXiv:2107.02571` (July 6, 2021).

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled source `main.tex` (`arXiv:2107.02571`, July 6, 2021). Each item below is accompanied by a verified Lean counterexample in `Papers/arxiv_2107_02571/LaguerreSeq.lean` or `Papers/arxiv_2107_02571/DegeneratePoisson.lean`.

### 1. Missing $\lambda$ factor in Eq. (12) (`main.tex`, line 209)

- **Source statement**: Setting $\alpha = -1$ in Theorem 3 (Eq. (12), line 209), the preprint writes
  $$\frac{x}{n! e_\lambda(-x)} \frac{d^n}{dx^n}\big[e_\lambda(-x) x^{n-1}\big] = L_{n,\lambda}^{(-1)}\!\left(\frac{x}{1-x}\right).$$
- **Note**: Substituting $\alpha = -1$ into Theorem 3 (`L_{n,\lambda}^{(\alpha)}(x / (1 - \lambda x))`) gives $x / (1 - \lambda x)$, not $x / (1 - x)$. At $\lambda = 2$, $x = 1/3$, $n = 1$ (where $x > 0$ and $1 - \lambda x = 1/3 > 0$), the left-hand side equals $L_{1,2}^{(-1)}(1) = -1$, whereas $L_{1,2}^{(-1)}(x/(1-x)) = L_{1,2}^{(-1)}(1/2) = -1/2$.
- **Formalization**:
  - Amended statement: `Papers.arxiv_2107_02571.rodrigues_degGenLaguerre_neg_one` in `Papers/arxiv_2107_02571/Derivatives.lean`.
  - Counterexample: `Papers.arxiv_2107_02571.erratum_eq12_counterexample` in `Papers/arxiv_2107_02571/LaguerreSeq.lean`.

### 2. Boundary condition $n \ge 1$ for the second equality in Theorem 4 (`main.tex`, lines 225, 228–230)

- **Source statement**: Theorem 4 states for all $n \ge 0$ that
  $$L_{n,\lambda}^{(-1)}(x) = \frac{1}{n!} \sum_{k=0}^n (-x)^k (1)_{k,\lambda} L(n,k) = \sum_{k=0}^n (1)_{k,\lambda} (-x)^k \frac{1}{k!} \binom{n-1}{k-1},$$
  substituting $L(n,k) = \binom{n-1}{k-1}\frac{n!}{k!}$ from line 225.
- **Note**: The first equality holds for all $n \ge 0$ (since $L(0,0) = 1$), whereas at $n = 0$ the $k = 0$ term uses $\binom{-1}{-1}$, which equals $0$ under the standard binomial convention $\binom{r}{m} = 0$ for negative integers $m < 0$ (and the $1 \le k \le n$ sum used in eq. (18), line 249, is empty at $n = 0$), giving $0 \neq 1 = L_{0,\lambda}^{(-1)}(x)$.
- **Formalization**:
  - Amended statements: `degGenLaguerre_neg_one_eq_sum_lahNumber` (for all $n \ge 0$), `degGenLaguerre_neg_one_eq_sum_choose` (for $1 \le n$), and `eval_degGenLaguerre_neg_one_eq_sum_lahNumber` (with explicit $1 \le n$) in `Papers/arxiv_2107_02571/Derivatives.lean`.
  - Counterexample: `Papers.arxiv_2107_02571.erratum_thm4_n_zero_counterexample` in `Papers/arxiv_2107_02571/LaguerreSeq.lean`.

### 3. Nonnegativity regime for the degenerate Poisson distribution (`main.tex`, lines 298–301)

- **Source statement**: Section 3 introduces $X_\lambda$ as a random variable with probability mass function
  $$p(i) = P\{X_\lambda = i\} = e_\lambda^{-1}(\alpha) \frac{\alpha^i}{i!} (1)_{i,\lambda} \quad (i = 0, 1, 2, \dots)$$
  for arbitrary $\lambda \in \mathbb{R}$ and $\alpha > 0$.
- **Note**: Unless $\lambda \le 0$ (with $|\lambda \alpha| < 1$ for convergence) or $\lambda = 1/N$ for a positive integer $N \ge 1$ (where the support is finite in $\{0, \dots, N\}$), the factor $(1)_{i,\lambda}$ takes negative values for sufficiently large $i$. For instance, at $\lambda = 2/3$ and $\alpha = 1$, $|\lambda \alpha| = 2/3 < 1$ and $\sum_{i=0}^\infty p_{2/3}(i; 1) = 1$, yet $(1)_{3, 2/3} = -1/9 < 0$ so $p_{2/3}(3; 1) < 0$.
- **Formalization**:
  - Repaired `PMF ℕ` constructions: `degPoissonPMF`, `degPoissonPMFNonpos`, and `degPoissonPMFInvNat` in `Papers/arxiv_2107_02571/DegeneratePoisson.lean`.
  - Counterexample: `Papers.arxiv_2107_02571.exists_degPoissonWeight_neg_witness` in `Papers/arxiv_2107_02571/DegeneratePoisson.lean`.

### 4. Index typo $\binom{n-1}{n-l}$ in Eq. (26) (`main.tex`, lines 344–347)

- **Source statement**: In the expansion of $-t / (1 - (1 + \lambda x) t)$, line 344 starts with a stray equals sign and omits $-t$ on the left (`= \frac{1}{(1-t)-x\lambda t}`), and line 347 writes
  $$-\sum_{k=1}^\infty \left(\sum_{l=1}^k x^{l-1} \lambda^{l-1} \binom{n-1}{n-l}\right) t^k,$$
  where the free dummy variable $n$ appears inside the $t^k$ coefficient instead of $k$ (the subsequent line 352 corrects this to $\binom{k-1}{k-l}$).
- **Note**: For $n = 3$, $k = 2$, $l = 2$, $\binom{k-1}{k-l} = \binom{1}{0} = 1 \neq 2 = \binom{3-1}{3-2}$, so both the $t^2$ power-series coefficient of $-t/(1-(1+\lambda x)t)$ and the resulting derivative expression for $y_{3,\lambda}'(x)$ disagree with the stated sum when $\binom{n-1}{n-l}$ is used.
- **Formalization**:
  - Amended identity: `deriv_degLaguerreSeq_eq_sum` in `Papers/arxiv_2107_02571/LaguerreSeq.lean`.
  - Counterexample: `Papers.arxiv_2107_02571.erratum_eq25_counterexample` in `Papers/arxiv_2107_02571/LaguerreSeq.lean`.

### 5. Typo $e_\lambda(-\frac{x}{1-x} t)$ in Eq. (29) (`main.tex`, line 378)

- **Source statement**: Line 378 writes
  $$\sum_{n=0}^\infty y_{n,\lambda}(x) t^n = (1-t)^{-\alpha-1} e_\lambda\!\left(-\frac{x}{1-x} t\right) = \sum_{n=0}^\infty L_{n,\lambda}^{(\alpha)}(x) t^n.$$
- **Note**: The denominator inside $e_\lambda(\cdot)$ should be $1 - t$ (as in Eqs. (8) and (21)), not $1 - x$. For $x = 2$, $\lambda = 0$, $t = 1/3$, $\alpha = 0$, the corrected expression evaluates to $\frac{3}{2} e^{-1}$, whereas $(1 - t)^{-1} e_\lambda(-x t / (1 - x)) = \frac{3}{2} e^{2/3}$.
- **Formalization**:
  - Repaired specialization: `degLaguerreSeq_eq_degGenLaguerre` in `Papers/arxiv_2107_02571/LaguerreSeq.lean`.
  - Counterexample: `Papers.arxiv_2107_02571.erratum_eq28_counterexample` in `Papers/arxiv_2107_02571/LaguerreSeq.lean`.

## Source & Attribution

- **Title**: *A note on degenerate generalized Laguerre polynomials and Lah numbers*
- **Author(s)**: Taekyun Kim, Dmitry V. Dolgy, Dae San Kim, Hye Kyung Kim, Seong Ho Park
- **Copyright**: Copyright © 2021 Taekyun Kim, Dmitry V. Dolgy, Dae San Kim, Hye Kyung Kim, Seong Ho Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.02571 (`arXiv:2107.02571v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Domain Conditions

All formalizable theorems in Sections 1–4 of `arXiv:2107.02571` (Theorems 1–5, Corollary 6, Theorem 7, and Corollary 8, together with the generating-function, Gamma-function, and Section 3 degenerate Poisson moment identities) are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Where the paper omits domain or regularity hypotheses (such as analytic convergence radii, Gamma non-pole conditions, or parameter regimes making degenerate Poisson weights nonnegative), the sharp hypotheses are stated explicitly; Theorem 7 is proved for arbitrary formal power series `A` (generalizing the invertible-series assumption); and five minor typographical or domain omissions in the source preprint are documented with Lean counterexamples in `## Formalization Notes`.

## Module Architecture & Section Mapping

| Module | Source Section | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_2107_02571/Basic.lean` | Sections 1–2 (Eqs. (8)–(9), (13), Theorem 1, Eqs. (17)–(18)) | `degGenLaguerre`, `degGenLaguerre_zero_left`, `degGenLaguerre_zero_zero_eq_laguerre`, `degGenLaguerreGenSeries_neg_one`, `coeff_degGenLaguerreGenSeries`, `hasSum_degGenLaguerre_mul_pow`, `eval_degGenLaguerre_eq_gamma`, `eval_degGenLaguerre_neg_one_eq_gamma` |
| `Papers/arxiv_2107_02571/Derivatives.lean` | Section 2 (Theorems 2–5, Corollary 6, Eqs. (10)–(19)) | `degGenLaguerre_ladder`, `iteratedDeriv_rpow_mul_degenerateExp_neg_div`, `rodrigues_degGenLaguerre`, `rodrigues_degGenLaguerre_neg_one`, `degGenLaguerre_neg_one_eq_sum_lahNumber`, `degGenLaguerre_neg_one_eq_sum_choose`, `eval_degGenLaguerre_neg_one_eq_sum_lahNumber`, `iteratedDeriv_degenerateExp_one_div`, `iteratedDeriv_degenerateExp_one_div_eq_choose` |
| `Papers/arxiv_2107_02571/DegeneratePoisson.lean` | Section 3 (Eq. (20), degenerate Poisson moments) | `integral_descFactorial_poissonMeasure`, `integral_choose_poissonMeasure`, `degPoissonWeight`, `degPoissonPMF`, `degPoissonPMFNonpos`, `degPoissonPMFInvNat`, `integral_descFactorial_degPoissonPMF`, `sum_lahNumber_mul_integral_degPoissonPMF`, `iteratedDeriv_degenerateExp_one_div_eq_lah_integral` |
| `Papers/arxiv_2107_02571/LaguerreSeq.lean` | Section 4 (Eqs. (21)–(29), Theorem 7, Corollary 8) | `degLaguerreSeq`, `degLaguerreSeq_zero`, `degLaguerreSeq_eq_degGenLaguerre`, `deriv_degLaguerreSeqGenSeries`, `deriv_degLaguerreSeq_recurrence`, `deriv_degLaguerreSeq_eq_sum`, `deriv_degGenLaguerre_recurrence`, `deriv_degGenLaguerre_eq_sum` |
| `Papers/arxiv_2107_02571.lean` | Umbrella export | Re-exports all four submodules |

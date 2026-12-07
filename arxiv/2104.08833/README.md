# Degenerate Fubini-Type Polynomials Associated with Degenerate Apostol-Bernoulli and Apostol-Euler Polynomials of Order $\alpha$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Muhammet Cihat Dağlı, *Degenerate Fubini-type polynomials associated with degenerate Apostol-Bernoulli and Apostol-Euler polynomials of order $\alpha$* (`arXiv:2104.08833v1`).

All definitions, intermediate Bell-polynomial identities, analytic generating-function expansions, classical $\lambda \to 0$ limits, canonical library polynomial bridges, and recurrence relations (Theorems 3.2--3.7 and Remark 3.8) in `main.tex` (`arXiv:2104.08833v1`) are formalized under standard Lean axioms. For Theorem 3.1, Eqs. `(3.1)` and `(3.2)` (`main.tex:436-478`), the literal compiled formulas disagree with the generating function definitions `(1.4)` and `(1.2)` at $(n, \alpha, \lambda) = (1, 1, 1)$; this formalization commits both standard-Lean-axioms refutations/counterexamples and the repaired explicit identities (see `## Formalization Notes`).

## Source & Attribution

- **Title**: *Degenerate Fubini-type polynomials associated with degenerate Apostol-Bernoulli and Apostol-Euler polynomials of order $\alpha$*
- **Author(s)**: Muhammet Cihat Dağlı
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.08833 (`arXiv:2104.08833v1`); arXiv math.NT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Definitions (`Papers/arxiv_2104_08833/Defs.lean`)**: Formal exponential generating series in $\mathbb{R}\llbracket X \rrbracket$, real polynomial and number sequences ($a_n^{(\alpha)}(x; \lambda)$, $a_n^{(\alpha)}(\lambda)$, $a_n^{(\alpha)}(x)$, $a_n^{(\alpha)}$, $E_n^{(\alpha)}(x; \lambda; \gamma)$, $B_n^{(m)}(x; \lambda; \gamma)$), and real generating function `degFubiniGenFun`, reusing canonical `Mathlib` and `PaperLib` carriers (`degenerateDescFactorial 1`, `Ring.choose`, `PowerSeries.degExp`, `PowerSeries.binomialSeries`, `PowerSeries.degenerateBernoulliNumberSeries`, and `Real.degenerateExp`).
- **Generating functions, bridges & classical limits (`Papers/arxiv_2104_08833/GeneratingFunctions.lean`)**: Formal power series functional equations, the bridge identity $a_n^{(\alpha)}(x; \lambda) = 2^{-3\alpha} E_n^{(2\alpha)}(x; \lambda; -1/2)$ (Eq. `(1.5)`), specializations to `degenerateFubiniPolyOrder`, `Bernoulli.degenerateBernoulli`, `Polynomial.degenerateEuler`, `apostolBernoulliFun`, `Polynomial.higherOrderApostolBernoulli`, `Polynomial.norlundBernoulli`, `apostolEulerFun`, `Polynomial.norlundEuler`, `Polynomial.euler`, `Polynomial.bernoulli`, and `Nat.orderedBell`, and $\lambda \to 0$ classical limits.
- **Analytic generating-function expansions (`Papers/arxiv_2104_08833/AnalyticExpansions.lean`)**: Real-analyticity at $t = 0$ and convergent Taylor expansions for `degFubiniGenFun` (Eq. `(1.4)`), `fubiniTypePoly` on $|t| < \log 2$ (Eq. `(1.3)`), `degApostolEulerPoly` for $\gamma > -1$ (Eq. `(1.2)`), and `degApostolBernoulliPoly` for integer order $m \in \mathbb{N}$ (Eq. `(1.1)`).
- **Bell polynomial identities & explicit formulas (`Papers/arxiv_2104_08833/BellIdentities.lean`)**: Section 2 incomplete Bell polynomial identities (Eqs. `(2.1)`--`(2.6)`), `ringChoose_eq_gammaChoose`, repaired Theorem 3.1 explicit formulas (Eqs. `(3.1)` and `(3.2)`) in both `Ring.choose` and `Real.gammaChoose` forms with counterexamples at $(1, 1, 1)$ and universally quantified refutations, and Theorem 3.2 Stirling-number formulas (Eqs. `(3.4)` and `(3.5)`).
- **Recurrences & Apostol polynomial identities (`Papers/arxiv_2104_08833/Recurrences.lean`)**: Theorem 3.3 Stirling recurrences (Eqs. `(3.7)` and `(3.8)`), Theorem 3.4 degenerate Apostol--Bernoulli relation (Eq. `(3.9)`), Theorem 3.5 degenerate falling-factorial convolution, Theorems 3.6 and 3.7 shift and differential-translation recurrences (Eq. `(3.14)` and its $\lambda \to 0$ specialization), Remark 3.8 counterpart identities for degenerate and classical Apostol--Euler and degenerate Apostol--Bernoulli polynomials, and the non-vacuity and separation witness `exists_degFubini_witness`.

## Formalization Notes

- **Theorem 3.1, Eqs. `(3.1)` and `(3.2)` (`main.tex:433-527`, `arXiv:2104.08833v1`)**:
  In `main.tex`, Theorem 3.1 states for $n \ge 1$ and $\lambda \neq 0$:
  $$a_n^{(\alpha)}(\lambda) = (n-1)! \sum_{k=1}^n \frac{\langle -2\alpha \rangle_k}{2^{\alpha+k}} \frac{(-1)^k}{\lambda^{k-1} k!} \sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{\lambda l - 1}{n - 1},$$
  $$E_n^{(2\alpha)}(0;\lambda;-1/2) = (n-1)! \sum_{k=1}^n \frac{\langle -2\alpha \rangle_k}{2^{k-2\alpha}} \frac{(-1)^k}{\lambda^{k-1} k!} \sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{\lambda l - 1}{n - 1}.$$
  In the proof (`main.tex:483-527`), three steps introduce discrepancies against the generating function definitions `(1.4)` and `(1.2)`:
  1. Differentiating $u = (1 + t)^\lambda$ in place of $u = g(t) = (1 + \lambda t)^{1/\lambda}$ at `main.tex:495`, substituting $\lambda^{-1}\langle \lambda \rangle_m$ instead of $\lambda^m \langle 1/\lambda \rangle_m$.
  2. Omitting the factor $(-1)^k$ from $\frac{\mathrm{d}^k}{\mathrm{d}u^k}(2 - u)^{-2\alpha} = (-1)^k \langle -2\alpha \rangle_k (2 - u)^{-2\alpha - k}$.
  3. Taking $u \to 0$ instead of $u = (1 + \lambda t)^{1/\lambda} \to 1$ as $t \to 0$ at `main.tex:522`, introducing a spurious factor $2^{-2\alpha - k}$.

  At $(n, \alpha, \lambda) = (1, 1, 1)$, the generating function $\frac{2}{(2 - (1 + t))^2} = \frac{2}{(1 - t)^2} = \sum_{n=0}^\infty 2(n+1) t^n$ yields $a_1^{(1)}(1) = 4$ and $E_1^{(2)}(0; 1; -1/2) = 2^3 a_1^{(1)}(1) = 32$, whereas the literal right-hand sides of Eqs. `(3.1)` and `(3.2)` evaluate to $-1/2$ and $-4$, respectively (under both `Ring.choose` and `Real.gammaChoose`).

  For all $n \ge 1$, $\alpha \in \mathbb{R}$, and $\lambda \neq 0$, the exact identities proved in `Papers/arxiv_2104_08833/BellIdentities.lean` are:
  $$a_n^{(\alpha)}(\lambda) = 2^\alpha (n-1)! \lambda^{n-1} \sum_{k=1}^n \frac{\langle -2\alpha \rangle_k}{k!} \sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{l / \lambda - 1}{n - 1},$$
  $$E_n^{(2\alpha)}(0;\lambda;-1/2) = 2^{4\alpha} (n-1)! \lambda^{n-1} \sum_{k=1}^n \frac{\langle -2\alpha \rangle_k}{k!} \sum_{l=1}^k (-1)^l l \binom{k}{l} \binom{l / \lambda - 1}{n - 1}.$$

  - **Theorem 3.1, Eq. `(3.1)` (`main.tex:436`, `arXiv:2104.08833v1`)**:
    Refuted under all standing and local hypotheses (`1 ≤ n`, `lam ≠ 0`) by `Papers.arxiv_2104_08833.not_source_eq23`, `Papers.arxiv_2104_08833.not_source_eq23_gammaChoose`, and `Papers.arxiv_2104_08833.eq23_counterexample`. The repaired identity is proved in `Papers.arxiv_2104_08833.degFubiniNum_eq_sum_ringChoose` (all $\lambda \neq 0$) and `Papers.arxiv_2104_08833.degFubiniNum_eq_sum_gammaChoose` ($\lambda > 0$).
  - **Theorem 3.1, Eq. `(3.2)` (`main.tex:466`, `arXiv:2104.08833v1`)**:
    Refuted under all standing and local hypotheses (`1 ≤ n`, `lam ≠ 0`) by `Papers.arxiv_2104_08833.not_source_eq24`, `Papers.arxiv_2104_08833.not_source_eq24_gammaChoose`, and `Papers.arxiv_2104_08833.eq24_counterexample`. The repaired identity is proved in `Papers.arxiv_2104_08833.degApostolEulerPoly_zero_neg_half_eq_sum_ringChoose` (all $\lambda \neq 0$) and `Papers.arxiv_2104_08833.degApostolEulerPoly_zero_neg_half_eq_sum_gammaChoose` ($\lambda > 0$).
  - **Downstream results:** All subsequent results in Section 3 (Theorems 3.2--3.7 and Remark 3.8) are mathematically independent of Eqs. `(3.1)`--`(3.2)` and are formalized unconditionally.

- **Theorem 3.3, Eq. `(3.7)` (`main.tex:669-678`, `arXiv:2104.08833v1`)**:
  In Theorem 3.3, setting $x = 0$ in the polynomial recurrence $\sum_{k=0}^n \binom{n}{k} \sum_{i=0}^{n-k} \langle 2\alpha \rangle_i (-1)^i S(n-k, i) a_k^{(\alpha)}(x) = 2^\alpha x^n$ gives $2^\alpha \cdot 0^n$ on the right-hand side. For $n \ge 1$ this vanishes, yielding Eq. `(3.7)`; at the boundary index $n = 0$, however, the left-hand side evaluates to $a_0^{(\alpha)} = 2^\alpha \neq 0$. Accordingly, `Papers.arxiv_2104_08833.sum_choose_stirlingSecond_mul_fubiniTypeNum` in `Papers/arxiv_2104_08833/Recurrences.lean` makes the implicit boundary condition `1 ≤ n` explicit (while the polynomial recurrence `sum_choose_stirlingSecond_mul_fubiniTypePoly` and the Apostol--Euler recurrence `sum_choose_stirlingSecond_mul_apostolEulerPoly` hold for all $n \in \mathbb{N}$).

## Section-to-Module Mapping

| Source section / item | Lean module | Main declarations |
| :--- | :--- | :--- |
| Section 1 (Eqs. `(1.1)`--`(1.4)`) | `Papers/arxiv_2104_08833/Defs.lean` | `fubiniKernelSeries`, `degFubiniSeries`, `degFubiniPoly`, `degFubiniNum`, `fubiniTypePoly`, `fubiniTypeNum`, `degApostolEulerSeries`, `degApostolEulerPoly`, `apostolEulerPoly`, `degApostolBernoulliSeries`, `degApostolBernoulliPoly`, `degFubiniGenFun` |
| Section 1 (Eq. `(1.5)`, specializations, $\lambda \to 0$ limits) | `Papers/arxiv_2104_08833/GeneratingFunctions.lean` | `degFubiniPoly_eq_degApostolEulerPoly`, `degApostolEulerPoly_neg_half_eq`, `degFubiniNum_half_natCast_eq_degenerateFubiniPolyOrder`, `degApostolEulerPoly_one_one_right`, `apostolEulerPoly_eq_norlundEuler`, `degApostolBernoulliPoly_zero_one_eq_norlundBernoulli`, `fubiniTypeNum_half_eq_orderedBell`, `continuous_degFubiniPoly`, `tendsto_degFubiniPoly_zero`, `tendsto_degApostolEulerPoly_zero`, `tendsto_degApostolBernoulliPoly_zero` |
| Section 1 (Eqs. `(1.1)`--`(1.4)` analytic series) | `Papers/arxiv_2104_08833/AnalyticExpansions.lean` | `analyticAt_degFubiniGenFun_zero`, `eventually_hasSum_degFubiniPoly`, `hasSum_degFubiniPoly`, `hasSum_fubiniTypePoly`, `eventually_hasSum_degApostolEulerPoly`, `eventually_hasSum_degApostolBernoulliPoly` |
| Section 2 (Eqs. `(2.1)`--`(2.6)`) | `Papers/arxiv_2104_08833/BellIdentities.lean` | `coeff_subst_expGenSeries`, `iteratedDeriv_comp_eq_sum_incompleteBellPoly`, `incompleteBellPoly_smul_pow`, `incompleteBellPoly_const_one_eq_stirlingSecond`, `incompleteBellPoly_fallingFactorial_eq_sum`, `incompleteBellPoly_prod_sub_eq_sum`, `incompleteBellPoly_fallingFactorial_eq_sum_ringChoose`, `incompleteBellPoly_prod_sub_eq_sum_ringChoose`, `ringChoose_eq_gammaChoose` |
| Section 3, Theorem 3.1 (Eqs. `(3.1)`--`(3.2)`) | `Papers/arxiv_2104_08833/BellIdentities.lean` | `degFubiniNum_eq_sum_ringChoose`, `degFubiniNum_eq_sum_gammaChoose`, `degApostolEulerPoly_zero_neg_half_eq_sum_ringChoose`, `degApostolEulerPoly_zero_neg_half_eq_sum_gammaChoose`, `eq23_counterexample`, `eq24_counterexample`, `not_source_eq23`, `not_source_eq24`, `not_source_eq23_gammaChoose`, `not_source_eq24_gammaChoose` |
| Section 3, Theorem 3.2 (Eqs. `(3.4)`--`(3.5)`) | `Papers/arxiv_2104_08833/BellIdentities.lean` | `fubiniTypeNum_eq_sum_stirlingSecond`, `fubiniTypePoly_eq_sum_stirlingSecond`, `apostolEulerPoly_neg_half_eq_sum_stirlingSecond` |
| Section 3, Theorem 3.3 (Eqs. `(3.7)`--`(3.8)`) | `Papers/arxiv_2104_08833/Recurrences.lean` | `sum_choose_stirlingSecond_mul_fubiniTypePoly`, `sum_choose_stirlingSecond_mul_fubiniTypeNum`, `sum_choose_stirlingSecond_mul_apostolEulerPoly` |
| Section 3, Theorem 3.4 (Eq. `(3.9)`) | `Papers/arxiv_2104_08833/Recurrences.lean` | `degFubiniPoly_eq_degApostolBernoulliPoly` |
| Section 3, Theorem 3.5 | `Papers/arxiv_2104_08833/Recurrences.lean` | `degFubiniPoly_eq_sum_choose_degenerateDescFactorial` |
| Section 3, Theorems 3.6 & 3.7 (Eq. `(3.14)`) | `Papers/arxiv_2104_08833/Recurrences.lean` | `degFubiniPoly_add_one`, `degFubiniPoly_succ_add`, `fubiniTypePoly_succ` |
| Section 3, Remark 3.8 & witness | `Papers/arxiv_2104_08833/Recurrences.lean` | `degApostolEulerPoly_add_one`, `degApostolEulerPoly_succ_add`, `apostolEulerPoly_add_one`, `apostolEulerPoly_succ_add`, `degApostolBernoulliPoly_add_one`, `degApostolBernoulliPoly_succ_add`, `exists_degFubini_witness` |

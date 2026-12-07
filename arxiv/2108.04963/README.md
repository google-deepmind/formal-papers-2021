# The $q$-Golden Ratio, Catalan Numbers, and an Identity of Sauermann--Wigderson (`arXiv:2108.04963v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kevin Carde, *"The $q$-golden ratio, Catalan numbers, and an identity of Sauermann--Wigderson"* (`arXiv:2108.04963v1`, 2021).

## Source & Attribution

- **Title**: *The $q$-golden ratio, Catalan numbers, and an identity of Sauermann--Wigderson*
- **Author(s)**: Kevin Carde
- **Copyright**: Copyright © 2021 Kevin Carde (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.04963 (`arXiv:2108.04963v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, and proof arguments of `arXiv:2108.04963v1` are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero `sorry`s.

- **Canonical carriers**: $q$-Fibonacci polynomials are represented as polynomials `qFib R n : R[X]` over a semiring `R`, formal power series ratios live in `R⟦X⟧` (`PowerSeries R`) using `PowerSeries.invOfUnit` and `PowerSeries.posSqrt (1 + 4 * X)` (and in the formal Laurent series field `K⸨X⸩` for literal division by `2 * X`), Catalan numbers and their generating function use `catalan` and `PowerSeries.catalanSeries`, standard Fibonacci numbers and the golden ratio use `Nat.fib` and `Real.goldenRatio`, and positive-integer compositions are modeled on both `Composition m` and `Combinatorics.posCompositions m`.
- **Indexing convention notes**: Because `qFib R 0 = 1` and `qFib R 1 = 1` while `Nat.fib 0 = 0`, `Nat.fib 1 = 1`, `Nat.fib 2 = 1`, evaluating `qFib R n` at `1` equals `Nat.fib (n + 1)` (`eval_one_qFib`). In Section 3's Sauermann--Wigderson identity (`main.tex`, lines 115–121), the sum is over tuples of positive integers summing to $m$ and the right-hand side writes $C_{m-1}$, so positivity $1 \le m$ is made explicit alongside $m \le n$.

## Module Map

- [`Papers/arxiv_2108_04963.lean`](Papers/arxiv_2108_04963/): top-level entry point re-exporting all formalization modules.
- [`Papers/arxiv_2108_04963/QFibonacci.lean`](Papers/arxiv_2108_04963/QFibonacci.lean) (Section 1, `main.tex` lines 24–53):
  - `qFib`, `qFib_zero`, `qFib_one`, `qFib_add_two`, `qFib_rec`: recursive definition of $F_n(q)$ (`main.tex`, lines 26–28).
  - `eval_one_qFib`, `eval_one_qFib_nat`: specialization $F_n(1) = \mathrm{fib}(n+1)$ (`main.tex`, line 29).
  - `coeff_qFib`, `qFib_eq_sum_Icc`, `qFib_eq_sum_range`: explicit binomial formula $F_n(q) = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n-k}{k} q^k$ (`main.tex`, lines 33–46).
  - `fib_succ_eq_sum_choose`: diagonal binomial sum for standard Fibonacci numbers at $q = 1$ (`main.tex`, lines 48–52).
- [`Papers/arxiv_2108_04963/QGoldenRatio.lean`](Papers/arxiv_2108_04963/QGoldenRatio.lean) (Section 2, `main.tex` lines 54–96):
  - `qFibRatio`, `qFibInvRatio`, `qGoldenRatio`, `qGoldenRatioInv`: consecutive $q$-Fibonacci ratios and $\varphi(q) = \frac{1 + \sqrt{1 + 4q}}{2}$ in `R⟦X⟧`.
  - `X_pow_dvd_qFibRatio_sub_iff_X_pow_dvd_qFibInvRatio_sub`, `X_pow_dvd_qFibRatio_sub_qGoldenRatio`, `X_pow_dvd_qFibInvRatio_sub_qGoldenRatioInv`, `le_order_qFibRatio_sub_qGoldenRatio`, `coeff_qFibRatio_eq_coeff_qGoldenRatio`, `trunc_qFibRatio_eq_trunc_qGoldenRatio`: inductive proof of $F_{n+1}(q)/F_n(q) = \varphi(q) + O(q^{n+1})$ (`main.tex`, lines 59–88).
  - `laurentSeries_qFib_ratio_eq`, `laurentSeries_qFib_inv_ratio_eq`: exact Laurent-field formulations writing $-\frac{1 - \sqrt{1 + 4q}}{2q}$ in `K⸨X⸩`.
  - `tendsto_qFibRatio_atTop`, `tendsto_order_qFibRatio_sub_qGoldenRatio_atTop`: convergence as $n \to \infty$ (`main.tex`, line 64).
  - `one_add_X_mul_qGoldenRatioInv`, `qGoldenRatio_sq_sub_self_sub_X`, `qGoldenRatioReal`, `qGoldenRatioReal_one`, `qGoldenRatioReal_sq`, `tendsto_eval_one_qFib_ratio_atTop`: quadratic equation $\varphi(q)^2 - \varphi(q) - q = 0$, evaluation $\varphi(1) = \varphi$, and real convergence $F_{n+1}(1)/F_n(1) \to \varphi$ (`main.tex`, lines 56, 65, 90–95).
- [`Papers/arxiv_2108_04963/SauermannWigderson.lean`](Papers/arxiv_2108_04963/SauermannWigderson.lean) (Section 3, `main.tex` lines 97–140):
  - `coeff_qGoldenRatioInv`, `rescale_neg_one_qGoldenRatioInv`, `qGoldenRatioInv_eq_rescale_neg_one_catalanSeries`: identification of $\varphi(-q)^{-1}$ with `PowerSeries.catalanSeries` (`main.tex`, lines 99–104).
  - `coeff_qFibInvRatio_eq_signed_catalan`, `coeff_laurentSeries_qFib_inv_ratio_eq_signed_catalan`, `coeff_zero_qFibInvRatio`–`coeff_four_qFibInvRatio`: Catalan coefficients $(-1)^k C_k$ of $F_n(q)/F_{n+1}(q)$ for $0 \le k \le n$ (`main.tex`, lines 108–110).
  - `X_mul_qFib_pred_eq_sum`, `coeff_qFib_sub_one`, `X_pow_dvd_invOfUnit_qFib_sub_geomSum`, `coeff_neg_X_mul_qFibInvRatio_eq_geomSum`, `sauermannWigdersonTerm`, `sum_posCompositionsOfLength_sauermannWigdersonTerm`: generating-function expansion of $-q F_{n-1}(q) / F_n(q)$ (`main.tex`, lines 122–138).
  - `sauermann_wigderson_identity`, `sauermann_wigderson_identity_posCompositions`, `sauermann_wigderson_identity_int`, `sauermann_wigderson_three_three`, `coeff_qFibInvRatio_sharp_one_two`, `not_X_pow_two_dvd_qFibRatio_zero_sub_qGoldenRatio`: the Sauermann--Wigderson identity (`main.tex`, lines 115–121) together with concrete evaluation and cutoff sharpness checks.

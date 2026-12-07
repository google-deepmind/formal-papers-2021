# A formula for the $n^{th}$ derivative of the quotient of two functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christos Xenophontos, *A formula for the $n^{th}$ derivative of the quotient of two functions* (`arXiv:2110.09292v1`).

## Source & Attribution

- **Title**: *A formula for the $n^{th}$ derivative of the quotient of two functions*
- **Author(s)**: Christos Xenophontos
- **Copyright**: Copyright © 2021 Christos Xenophontos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09292 (`arXiv:2110.09292v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for functions `u, v : 𝕜 → 𝕜` that are `n`-times continuously differentiable at `x` (`ContDiffAt 𝕜 n u x` and `ContDiffAt 𝕜 n v x`) with `v x ≠ 0`. The main factorial-normalized statements are formulated over an arbitrary nontrivially normed field `𝕜` of characteristic zero (`[NontriviallyNormedField 𝕜] [CharZero 𝕜]`, specializing immediately to `ℝ` and `ℂ`), alongside a characteristic-free binomial-coefficient formulation over any `[NontriviallyNormedField 𝕜]`.

## Module Map

- [`Papers/arxiv_2110_09292.lean`](Papers/arxiv_2110_09292/): root umbrella re-exporting all formalization modules.
- [`Papers/arxiv_2110_09292/LeibnizSystem.lean`](Papers/arxiv_2110_09292/LeibnizSystem.lean): normalized derivatives `taylorCoeff`, the `(n + 1) × (n + 1)` lower triangular Toeplitz system `quotientDerivMatrix`, Leibniz's expansion for `u = (u / v) * v`, and the matrix equation `L *ᵥ Y = U`.
- [`Papers/arxiv_2110_09292/QuotientFormula.lean`](Papers/arxiv_2110_09292/QuotientFormula.lean): back-substitution solution of the lower triangular system, the recursive quotient derivative formula, the reciprocal `1 / v` specialization, and explicit checks for `n = 0, 1, 2`.

## Source Correspondence

| Source (`main.tex`) | Lean declaration (`Papers.arxiv_2110_09292`) | Mathematical content |
|:--- |:--- |:--- |
| Lines 88–91 (Leibniz expansion of `u = yv`) | `iteratedDeriv_eq_sum_choose`, `iteratedDeriv_eq_sum_factorial` | $u^{(r)}(x) = \sum_{j=0}^r \frac{r!}{(r-j)! j!} (u/v)^{(j)}(x) v^{(r-j)}(x)$ |
| Lines 94–97 (Factorial-normalized expansion) | `taylorCoeff`, `taylorCoeff_eq_sum` | $\frac{u^{(r)}(x)}{r!} = \sum_{j=0}^r \frac{(u/v)^{(j)}(x)}{j!} \frac{v^{(r-j)}(x)}{(r-j)!}$ |
| Lines 101–128 (Lower triangular linear system) | `taylorVec`, `quotientDerivMatrix`, `quotientDerivMatrix_det`, `quotientDerivMatrix_mulVec_taylorVec` | $(n+1) \times (n+1)$ lower triangular Toeplitz system $L Y = U$ with $\det L = v(x)^{n+1}$ |
| Lines 130–137 (Back-substitution step) | `lowerTriangular_backSub_row`, `lowerTriangular_mulVec_unique`, `taylorCoeff_div_eq_backSub`, `iteratedDeriv_div_div_factorial_eq` | $\frac{(u/v)^{(n)}(x)}{n!} = \frac{1}{v(x)} \left(\frac{u^{(n)}(x)}{n!} - \sum_{j=1}^n \frac{v^{(n+1-j)}(x)}{(n+1-j)!} \frac{(u/v)^{(j-1)}(x)}{(j-1)!}\right)$ |
| Lines 139–143 (Main quotient derivative formula) | `iteratedDeriv_div_eq`, `iteratedDeriv_div_eq_range`, `iteratedDeriv_div_eq_choose` | $\left(\frac{u}{v}\right)^{(n)}(x) = \frac{1}{v(x)} \left(u^{(n)}(x) - n! \sum_{j=1}^n \frac{v^{(n+1-j)}(x)}{(n+1-j)!} \frac{(u/v)^{(j-1)}(x)}{(j-1)!}\right)$ |
| Lines 75–77 & low-order checks | `iteratedDeriv_one_div_eq`, `iteratedDeriv_div_zero`, `iteratedDeriv_div_one`, `iteratedDeriv_div_two` | Specialization to $(1/v)^{(n)}$ and explicit checks at $n = 0, 1, 2$ |

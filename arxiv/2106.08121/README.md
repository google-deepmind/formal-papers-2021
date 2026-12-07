# Formalization of "A Minimalist Proof of the Law of Quadratic Reciprocity" (`arXiv:2106.08121v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes`: `None.`

## Source & Attribution

- **Title**: *A Minimalist Proof of the Law of Quadratic Reciprocity*
- **Author(s)**: Bogdan Veklych
- **Copyright**: Copyright © 2021 Bogdan Veklych (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.08121 (`arXiv:2106.08121v1`); DOI: https://doi.org/10.1080/00029890.2019.1655331; *The American Mathematical Monthly* 126 (10): 928 (2019)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization translates Bogdan Veklych's minimalist proof of the law of quadratic reciprocity (`arXiv:2106.08121v1`) into Lean 4 using canonical `Mathlib` carriers (`ZMod p`, `quadraticChar`, `legendreSym`, `ZMod.χ₄`, and `Function.minimalPeriod`). Every step in the source note is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without invoking quadratic Gauss sums or Mathlib's built-in `legendreSym.quadratic_reciprocity`.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2106_08121`](Papers/arxiv_2106_08121/) | Top-level export module |
| [`Papers.arxiv_2106_08121.ConvolutionSum`](Papers/arxiv_2106_08121/ConvolutionSum.lean) | Definition of $S_n(t)$, scaling identities, $S_2(0)$ and $S_2(1)$ evaluations, odd-$n$ recurrence $S_{n+2}(1) = S_n(1)(-1/p)p$, closed form for $S_n(1)$, and Euler's criterion congruence for $S_q(1) \pmod q$ |
| [`Papers.arxiv_2106_08121.QuadraticReciprocity`](Papers/arxiv_2106_08121/QuadraticReciprocity.lean) | Single-position cyclic shifts, minimal-period dichotomy ($1$ or $q$), divisibility of non-constant orbit sums by $q$, diagonal congruence $S_q(1) \equiv (q/p) \pmod q$, the law of quadratic reciprocity, and concrete witnesses |

## Proof Outline and Main Declarations

1. **Legendre convolution sums (`ConvolutionSum.lean`)**:
   - `legendreConvSum p n t`: defines $S_n(t) = \sum_{x_1 + \dots + x_n = t} \left(\frac{x_1 \cdots x_n}{p}\right)$ on `ZMod p` (with `legendreConvSum_eq_sum_legendreSym` linking directly to `legendreSym p`).
   - `legendreConvSum_scaling`, `legendreConvSum_scaling_of_odd`, `legendreConvSum_zero_of_odd`, `legendreConvSum_eq_quadraticChar_mul_one`, `legendreConvSum_two_of_ne_zero`: proves $S_n(t) = (a/p)^n S_n(t/a)$, hence $S_n(0) = 0$ and $S_n(a) = (a/p) S_n(1)$ for odd $n$ and odd prime $p$, as well as $S_2(a) = S_2(1)$ for $a \neq 0$.
   - `legendreConvSum_two_zero`, `legendreConvSum_two_one`: establishes $S_2(0) = (-1/p)(p - 1)$ and $S_2(1) = -(-1/p)$ by the inversion reindexing $y = x^{-1}$.
   - `legendreConvSum_add_two_one`, `legendreConvSum_odd_one`, `legendreConvSum_odd_one_eq_pow`: splits $S_{n+2}(1) = \sum_{t} S_n(t) S_2(1 - t)$ to obtain $S_{n+2}(1) = S_n(1)(-1/p)p$ and $S_n(1) = p^{(n-1)/2} (-1)^{\frac{p-1}{2}\frac{n-1}{2}}$ for odd $n$.
   - `legendreConvSum_prime_one_modEq_euler`: applies Euler's criterion (`legendreSym.eq_pow`) to deduce $S_q(1) \equiv (p/q)(-1)^{\frac{p-1}{2}\frac{q-1}{2}} \pmod q$ for any odd prime $q$.

2. **Cyclic shifts and quadratic reciprocity (`QuadraticReciprocity.lean`)**:
   - `cyclicShift`, `minimalPeriod_cyclicShift_eq_one_or_prime`, `minimalPeriod_cyclicShift_eq_one_iff`, `card_shiftOrbit_of_not_const`: shows the period of a $q$-tuple under repeated single-position cyclic shifting divides $q$, hence is $1$ (constant tuple) or $q$ ($q$ distinct shifts).
   - `legendreConvSum_prime_one_modEq_const`, `legendreConvSum_prime_one_modEq_legendreSym`: partitions non-constant $q$-tuples into orbits of size $q$ to show their total contribution is divisible by $q$, and evaluates the unique constant tuple $(q^{-1}, \dots, q^{-1})$ for $q \neq p$ to obtain $S_q(1) \equiv (q^{-1}/p)^q = (q/p) \pmod q$.
   - `quadratic_reciprocity_distinct`, `quadratic_reciprocity`, `quadratic_reciprocity'`: compares the two congruences modulo $q \ge 3$ for the $\pm 1$-valued quantities to prove the law of quadratic reciprocity, accompanied by concrete checks for $(p, q) = (3, 5)$ and $(3, 7)$.

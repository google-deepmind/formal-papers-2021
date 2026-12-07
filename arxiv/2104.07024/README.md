# Explicit Formula for the $n$-th Derivative of a Quotient (`arXiv:2104.07024v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Roudy El Haddad, *Explicit Formula for the $n$-th Derivative of a Quotient* (`arXiv:2104.07024v4`).

## Formalization Notes

# Source Statement Discrepancies (`arXiv:2104.07024v4`)

This document records mathematical statement discrepancies identified while formalizing Roudy El Haddad, *Explicit Formula for the $n$-th Derivative of a Quotient* (`arXiv:2104.07024v4`, `DerivativeOfAQuotient.tex`).

## Source & Attribution

- **Title**: *Explicit Formula for the $n$-th Derivative of a Quotient*
- **Author**: Roudy El Haddad (Université La Sagesse, Faculté de génie, Polytech)
- **Copyright**: Copyright © 2021 Roudy El Haddad, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2104.07024 (`arXiv:2104.07024v4`, submitted 13 April 2021); published in *Open Journal of Mathematical Analysis*, Vol. 6 (2022), Issue 2, pp. 120–129, DOI: [`10.30538/psrp-oma2022.0117`](https://doi.org/10.30538/psrp-oma2022.0117).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source paper is provided without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of Creative Commons Attribution 4.0 International (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2104_07024.lean` and `Papers/arxiv_2104_07024/*.lean`), together with this `README.md`, constitute an AI-generated formalization adapted from `arXiv:2104.07024v1`, translating and formalizing the paper's definitions, statements, and proofs in Lean 4. No endorsement by, or affiliation with, the original author or copyright holder is implied.

## Scope & Mathematical Modeling

Every definition, lemma, proposition, theorem, corollary, and remark identity in the compiled source of `arXiv:2104.07024v4` (Sections 1–4) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all paper declarations isolated inside `namespace Papers.arxiv_2104_07024`.

Key mathematical modeling features:

1. **Sharp pointwise higher differentiability (`IteratedDifferentiableAt`)**: Rather than strengthening the paper's "$n$ times differentiable" hypothesis to local $C^n$ regularity (`ContDiffAt`), the formalization builds on inductive pointwise $n$-th order differentiability `IteratedDifferentiableAt 𝕜 n f x` over any nontrivially normed field `𝕜` in `PaperLib/Analysis/Calculus/IteratedDifferentiable.lean`, together with Xenophontos's recursive quotient and reciprocal formulas and the classical non-$C^1$ witness $x \mapsto x^2 \sin(1 / x)$ at $x = 0$.
2. **Canonical integer partitions (`Nat.Partition`)**: Partitions of $m \in \mathbb{N}$ are modeled directly on Mathlib's `Nat.Partition m`, equipped with the explicit equivalence `Papers.arxiv_2104_07024.equivMultiplicityTuple` to multiplicity tuples $(y_1, \dots, y_m)$ satisfying $\sum_{i=1}^m i\, y_i = m$.
3. **Explicit domain and boundary guards**: Standard calculus and combinatorial domain conditions are made explicit in Lean signatures: `v x ≠ 0` for reciprocals and quotients; `∀ i ∈ Finset.Icc 1 n, u i x ≠ 0` when forming `deriv (u i) x / u i x` in Proposition 2.1 (proved alongside the unconditional erased-product derivative formula `Papers.arxiv_2104_07024.deriv_Icc_prod_eq_sum_mul_prod_erase`); `1 ≤ ∑ i ∈ s, Y i` for shifted-multinomial identities where the upper multinomial index is $\sum Y_i - 1$; `1 ≤ m` (and `1 ≤ n` when setting $m = n$ in Corollary 4.1) for positive-integer power exponents; and `0 < x`, `x ≠ 1`, `1 ≤ n`, `0 < v x` for real logarithmic derivatives in Section 4.2.
4. **Source statement discrepancy (`## Formalization Notes`)**: In Section 4.2, Proposition 4.5, the first displayed equation writes $(\sum y_{k,i})!$ instead of $\sum y_{k,i}$ in the denominator, whereas the second displayed equation holds as printed. Both the valid printed second formula and the repaired first formula are proved alongside a smooth counterexample at $n = 3$; see `## Formalization Notes`.

## Module Mapping

All paper declarations below reside in `namespace Papers.arxiv_2104_07024`.

| Paper section (`arXiv:2104.07024v4`) | Module | Highlighted declarations |
|:--- |:--- |:--- |
| Prerequisite calculus & Xenophontos's recurrence (Section 2, proof lines 186–191) | `PaperLib/Analysis/Calculus/IteratedDifferentiable.lean` | `IteratedDifferentiableAt`, `IteratedDifferentiable`, `iteratedDeriv_mul_of_iteratedDifferentiableAt`, `iteratedDeriv_finset_prod_of_iteratedDifferentiableAt`, `iteratedDeriv_div_eq_recurrence`, `iteratedDeriv_inv_eq_recurrence` |
| Section 2 & Section 4: Partition multiplicities, Lemma 2.1, Proposition 2.2, Eqs. (1)–(3) & (7)–(9) | `Papers/arxiv_2104_07024/PartitionMultinomial.lean` | `Papers.arxiv_2104_07024.equivMultiplicityTuple`, `Papers.arxiv_2104_07024.partCountMultinomial`, `Papers.arxiv_2104_07024.shiftedMultinomial`, `Papers.arxiv_2104_07024.sum_range_shiftedMultinomial_eq_partCountMultinomial`, `Papers.arxiv_2104_07024.sum_piAntidiag_le_multinomial`, `Papers.arxiv_2104_07024.sum_sub_partition_eq_sum_shiftedMultinomial`, `Papers.arxiv_2104_07024.coeffC`, `Papers.arxiv_2104_07024.coeffP`, `Papers.arxiv_2104_07024.coeffQ` |
| Section 2 & Section 3: Theorem 2.1 (Reciprocal rule), Proposition 2.1, Theorem 3.1 (Quotient rule), and Remarks | `Papers/arxiv_2104_07024/ReciprocalQuotient.lean` | `Papers.arxiv_2104_07024.reciprocalDerivFactor`, `Papers.arxiv_2104_07024.iteratedDeriv_inv_eq_partition_sum`, `Papers.arxiv_2104_07024.iteratedDeriv_one_div_eq_partition_sum`, `Papers.arxiv_2104_07024.deriv_Icc_prod_eq_sum_mul_prod_erase`, `Papers.arxiv_2104_07024.deriv_Icc_prod_eq_prod_mul_sum_div`, `Papers.arxiv_2104_07024.iteratedDeriv_div_eq_partition_sum`, `Papers.arxiv_2104_07024.iteratedDeriv_div_eq_sigma_partition_sum` |
| Section 4.1: Propositions 4.1–4.3, Corollaries 4.1–4.2, and Remark (Partition identities) | `Papers/arxiv_2104_07024/PartitionIdentities.lean` | `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_mul_inv_factorial_pow`, `Papers.arxiv_2104_07024.sum_partCountMultinomial_mul_coeffQBar`, `Papers.arxiv_2104_07024.sum_card_factorial_mul_coeffPBar`, `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_mul_choose_pow`, `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_mul_self_choose_pow`, `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_mul_multiset_choose_pow`, `Papers.arxiv_2104_07024.sum_partCountMultinomial_neg_one_pow_eq_ite` |
| Section 4.2: Propositions 4.4–4.5 (Special logarithmic $n$-th derivatives) | `Papers/arxiv_2104_07024/SpecialDerivatives.lean` | `Papers.arxiv_2104_07024.iteratedDeriv_log_of_pos`, `Papers.arxiv_2104_07024.iteratedDeriv_one_div_log_eq_partition_sum_coeffC`, `Papers.arxiv_2104_07024.iteratedDeriv_logb_eq_partition_sum`, `Papers.arxiv_2104_07024.iteratedDeriv_logb_eq_partition_sum_coeffC`, `Papers.arxiv_2104_07024.iteratedDeriv_logb_natCast_eq_partition_sum_coeffC`, `Papers.arxiv_2104_07024.iteratedDeriv_log_comp_eq_partition_sum_pred_factorial`, `Papers.arxiv_2104_07024.iteratedDeriv_log_comp_eq_partition_sum_div_card`, `Papers.arxiv_2104_07024.iteratedDeriv_three_log_one_add_ne_factorial_denom` |
| Umbrella re-export | `Papers/arxiv_2104_07024.lean` | Re-exports all four paper modules above |

## 1. Extraneous Factorial in the First Formula of Proposition 4.5

- **Location in `arXiv:2104.07024v4`**: Section 4.2 (*Special $n$-th derivatives*), Proposition 4.5, first displayed equation (`DerivativeOfAQuotient.tex`, line 555) and proof step (`DerivativeOfAQuotient.tex`, line 584).
- **Source statement**: Proposition 4.5 states two expressions for the $n$-th derivative of $\ln v(x)$:
  $$(\ln v)^{(n)} = n! \sum_{\sum i y_{k,i} = n} \binom{\sum y_{k,i}}{y_{k,1}, \ldots, y_{k,n}} \frac{(-1)^{\sum y_{k,i} - 1}}{(\sum y_{k,i})!\, v^{\sum y_{k,i}}} \prod_{i=1}^{n} \left[\frac{v^{(i)}}{i!}\right]^{y_{k,i}}$$
  and
  $$(\ln v)^{(n)} = n! \sum_{\sum i y_{k,i} = n} \frac{(\sum y_{k,i} - 1)!\, (-1)^{\sum y_{k,i} - 1}}{v^{\sum y_{k,i}}} \prod_{i=1}^{n} \frac{1}{y_{k,i}!} \left[\frac{v^{(i)}}{i!}\right]^{y_{k,i}}.$$
- **Note**: In passing from line 583 to line 584 of the proof, the shifted multinomial coefficient is rewritten as
  $$\binom{\sum Y_{k,i} - 1}{Y_{k,1}, \ldots, Y_{k,\ell} - 1, \ldots, Y_{k,n}} = \binom{\sum Y_{k,i}}{Y_{k,1}, \ldots, Y_{k,n}} \frac{Y_{k,\ell}}{(\sum Y_{k,i})!}$$
  rather than dividing by the part count $\sum Y_{k,i}$ without a factorial:
  $$\binom{\sum Y_{k,i} - 1}{Y_{k,1}, \ldots, Y_{k,\ell} - 1, \ldots, Y_{k,n}} = \frac{(\sum Y_{k,i} - 1)!}{Y_{k,1}! \cdots (Y_{k,\ell} - 1)! \cdots Y_{k,n}!} = \binom{\sum Y_{k,i}}{Y_{k,1}, \ldots, Y_{k,n}} \frac{Y_{k,\ell}}{\sum Y_{k,i}}.$$
  Expanding $\binom{\sum y_{k,i}}{y_{k,1}, \ldots, y_{k,n}} / (\sum y_{k,i}) = (\sum y_{k,i} - 1)! / \prod_{i=1}^n y_{k,i}!$ yields the **second** displayed equation of Proposition 4.5 (line 556), which is valid as printed. In contrast, the **first** displayed equation (line 555) divides by $(\sum y_{k,i})!$ rather than $\sum y_{k,i}$, missing a factor of $(\sum y_{k,i} - 1)!$ on every partition with $\sum y_{k,i} \ge 3$. Because $r! = r$ for $r \in \{1, 2\}$, the two expressions coincide for $n \in \{1, 2\}$ and first differ at $n = 3$ on the partition $1 + 1 + 1 = 3$ ($\sum y_{k,i} = 3$, $3! = 6 \neq 3$).
- **Counterexample (`Papers.arxiv_2104_07024.iteratedDeriv_three_log_one_add_ne_factorial_denom` in `Papers/arxiv_2104_07024/SpecialDerivatives.lean`)**: Take the smooth affine function $v(y) = 1 + y$ on $\mathbb{R}$ at $x = 0$ (where $v$ is $C^\infty$ and $v(0) = 1 > 0$, so $\ln v(y) = \ln(1 + y)$ is smooth near $0$) and $n = 3$. Then $v'(0) = 1$ and $v''(0) = v'''(0) = 0$, so only the partition $1 + 1 + 1 = 3$ ($y_1 = 3, y_2 = y_3 = 0$, $\sum y_i = 3$) contributes:
  - True third derivative: $(\ln(1 + y))^{(3)}\big|_{y=0} = 2$.
  - Second displayed equation (line 556): $3! \cdot \frac{2! (-1)^2}{1^3} \cdot \frac{1}{3!} \cdot 1^3 = 2$.
  - Unedited first displayed equation (line 555): $3! \cdot \binom{3}{3, 0, 0} \cdot \frac{(-1)^2}{3! \cdot 1^3} \cdot 1^3 = 1 \neq 2$.
- **Formalized resolution (`Papers/arxiv_2104_07024/SpecialDerivatives.lean`)**:
  - `Papers.arxiv_2104_07024.iteratedDeriv_log_comp_eq_partition_sum_pred_factorial` proves the printed second equation of Proposition 4.5 for all $n \ge 1$ under `IteratedDifferentiableAt ℝ n v x` and `0 < v x`.
  - `Papers.arxiv_2104_07024.iteratedDeriv_log_comp_eq_partition_sum_div_card` proves the repaired first equation (with `p.parts.card` in place of `(p.parts.card)!` in the denominator) under the same hypotheses.

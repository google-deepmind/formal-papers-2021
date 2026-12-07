# On the Sum of Digits of $1/M$ in $\mathbb{F}_q[x]$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ze'ev Rudnick's paper *"On the sum of digits of $1/M$ in
$\mathbb{F}_q[x]$"* (`arXiv:2108.10142v1`).

## Formalization Notes

None.

All definitions, equations, example tables, and theorems in Subsections 1–3 of
`main.tex` (`arXiv:2108.10142v1`, submitted 2021-08-23) were
verified during formalization with no mathematical discrepancies.

## Source & Attribution

- **Title**: *On the sum of digits of $1/M$ in $\mathbb{F}_q[x]$*
- **Author(s)**: Zeev Rudnick
- **Copyright**: Copyright © 2021 Zeev Rudnick (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.10142v1 (`arXiv:2108.10142v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, equations, example tables, and theorems in Subsections 1–3 of
`main.tex` (`arXiv:2108.10142v1`, submitted 2021-08-23) are
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero
external axioms or unproven conjecture assumptions. (Girstmair's class-number bias formula for
integers in Subsection 1 is cited in the source note only as historical background.)

## Module Architecture & Section Correspondence

| Source Location | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Subsection 1 (Integers), Eq. (1) | `Papers/arxiv_2108_10142/IntegerDigits.lean` | Base-$b$ digits of $1/p$, minimal period $T = \mathrm{ord}(b, p) \mid (p - 1)$, average digit $A(p)$ and Cesàro limit, Midy complementarity, and $A(p) = (b - 1)/2$ for even periods and primitive roots. |
| Subsection 2 (Polynomials) | `Papers/arxiv_2108_10142/PolynomialExpansion.lean` | Polynomial norm $\lvert f \rvert = q^{\deg f}$, Euler totient $\Phi(f)$ and $\Phi(P) = \lvert P \rvert - 1$, base-$B$ Laurent expansions of rational functions in $\mathbb{F}_q(x)$ and $\mathbb{F}_q((x^{-1}))$ with convergence and uniqueness, and minimal period $T = \mathrm{ord}(B, M)$ of $1/M(x)$. |
| Subsection 3 (Sum of digits), Eq. (2), Theorem 1 & Tables 1–2 | `Papers/arxiv_2108_10142/SumOfDigits.lean` | Sum of digits $S_B(M)(x)$, average digit $A_B(P)(x)$ for irreducible $P$, period-one case $B - 1 = K M$, base-$B$ digit reversal of $K = (B^T - 1)/M$, vanishing theorem $S_B(M) = 0$ for $\gcd(M, B(B - 1)) = 1$, irreducible dichotomy, and all rows of Tables 1 and 2 over $\mathbb{F}_2$. |
| Umbrella export | `Papers/arxiv_2108_10142.lean` | Re-exports all modules under `namespace Papers.arxiv_2108_10142`. |

## Main Declarations

- `Papers.arxiv_2108_10142.intRecipDigit`, `Papers.arxiv_2108_10142.intRecipPeriod`,
  `Papers.arxiv_2108_10142.intAvgDigit`, `Papers.arxiv_2108_10142.intAvgDigit_of_primitive_root`:
  base-$b$ digits, minimal period, average digit, and unbiased primitive-root formula over $\mathbb{Z}$.
- `Papers.arxiv_2108_10142.polyNorm`, `Papers.arxiv_2108_10142.polyNorm_eq_card_pow_natDegree`,
  `Papers.arxiv_2108_10142.polyTotient`, `Papers.arxiv_2108_10142.polyTotient_irreducible`:
  norm and Euler totient on $\mathbb{F}_q[x]$.
- `Papers.arxiv_2108_10142.ratFuncDigit`, `Papers.arxiv_2108_10142.hasSum_ratFuncDigit`,
  `Papers.arxiv_2108_10142.ratFuncDigit_unique`, `Papers.arxiv_2108_10142.recipDigit`,
  `Papers.arxiv_2108_10142.recipPeriod`, `Papers.arxiv_2108_10142.recipPeriod_dvd_of_periodic`:
  base-$B$ rational-function expansions, convergence in `RatFunc.CompletionAtInfty`, and minimal
  periodicity of $1/M(x)$.
- `Papers.arxiv_2108_10142.sumDigits`, `Papers.arxiv_2108_10142.avgDigit`,
  `Papers.arxiv_2108_10142.recipQuot`,
  `Papers.arxiv_2108_10142.sumDigits_eq_sum_qExpansionCoeff`,
  `Papers.arxiv_2108_10142.sumDigits_eq_zero_of_isCoprime`,
  `Papers.arxiv_2108_10142.avgDigit_eq_zero_of_irreducible`,
  `Papers.arxiv_2108_10142.irreducible_sumDigits_and_avgDigit_dichotomy`:
  sum and average of digits, digit reversal of $(B^T - 1)/M$, main vanishing theorem, and
  irreducible dichotomy.
- `Papers.arxiv_2108_10142.table1_row1`–`Papers.arxiv_2108_10142.table1_row7`,
  `Papers.arxiv_2108_10142.table2_row1`–`Papers.arxiv_2108_10142.table2_row5`,
  `Papers.arxiv_2108_10142.period_one_nonvanishing_witness_zmod3`:
  concrete verification of Tables 1 and 2 over $\mathbb{F}_2$ and a non-vanishing period-1 witness
  over $\mathbb{F}_3$.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2108_10142
lake exe axioms --module Papers.arxiv_2108_10142
```

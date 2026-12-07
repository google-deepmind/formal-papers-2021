# Palindromic and Colored Superdiagonal Compositions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Palindromic and Colored Superdiagonal Compositions* by Jazmín Mantilla,
Wilson Olaya-León, and José L. Ramírez (`arXiv:2101.07733v1`).

## Source & Attribution

- **Title**: *Palindromic and Colored Superdiagonal Compositions*
- **Authors**: Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez
- **Copyright**: Copyright © 2021 Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez (retained
  under the source paper license)
- **Source**: https://arxiv.org/abs/2101.07733 (`arXiv:2101.07733v1`, submitted January 19, 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind;
  see Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2101_07733.lean` and
  `Papers/arxiv_2101_07733/*.lean`) together with `README.md` are an AI-generated
  formalization adapted and translated into Lean 4 from the mathematical definitions, statements,
  and proofs of `arXiv:2101.07733v1`. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope & Foundations

Every definition, theorem, proposition, corollary, generating-function identity, table, and
numerical example in `arXiv:2101.07733v1` is formalized and proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no custom axioms.
All declarations reside strictly inside `namespace Papers.arxiv_2101_07733`:

- Integer compositions are modeled directly on Mathlib's canonical `Composition n` carrier, with
  palindromicity (`IsPalindromic`) defined by block reversal (`c.reverse = c`) and the
  superdiagonal condition $\sigma_i \ge i$ (`IsSuperdiagonal`) defined across all parts
  `i : Fin c.length`.
- Agarwal's $n$-color compositions are modeled by `NColorComposition n`, pairing a composition
  `comp : Composition n` with a color assignment `∀ i : Fin comp.length, Fin (comp.blocksFun i)`.
- Bivariate and univariate formal generating functions are formalized over `MvPowerSeries (Fin 2) ℤ`
  and `PowerSeries ℤ` equipped with their product (coefficientwise) topologies
  (`MvPowerSeries.WithPiTopology` and `PowerSeries.WithPiTopology`), with explicit `Summable` proofs
  and multiplicative inverses of units via `Ring.inverse`.
- Integer-indexed binomial coefficients in combinatorial enumeration formulas are provided both via
  the subset-counting binomial coefficient `subsetChoose` / `subsetBinom` (vanishing when the
  upper index is negative) and via Mathlib's `Nat.choose` (above the minimum superdiagonal weight
  threshold) and `Ring.choose` (generalized binomial coefficients on `ℤ`).

## Module Structure

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2101_07733.lean` | Public re-export of all paper modules |
| Sections 1–3 (Carriers) | `Papers/arxiv_2101_07733/Defs.lean` | `IsPalindromic`, `IsSuperdiagonal`, `IsPalindromicSuperdiagonal`, `subsetChoose`, `subsetBinom`, `PalindromicSuperdiagComp` ($\mathcal{S}_{\mathsf{Pal}}$), `NColorComposition`, and counting sequences $s(n, k)$, $s(n)$, $c(n, m)$, $c(n)$ |
| Section 1 (Enumerations) | `Papers/arxiv_2101_07733/IntroEnum.lean` | Hoggatt–Bicknell palindromic counts ($2^{\lfloor n/2 \rfloor}$ and $\{1, 2\}$-part Fibonacci counts), Deutsch et al. superdiagonal formula, and worked $n = 4$ classifications (Equation (1)) |
| Section 2 (Closed Formulas) | `Papers/arxiv_2101_07733/PalindromicCount.lean` | Explicit binomial formulas for $s(2n, 2k)$ and $s(n, 2k - 1)$ (Theorem 2.2) |
| Section 2 (Generating Series) | `Papers/arxiv_2101_07733/PalindromicSeries.lean` | Bivariate generating function $S(x, y)$ (Theorem 2.1), univariate specialization $S(x, 1)$, complete worked $n = 10$ classification, full Table 1 ($1 \le n \le 26, 1 \le k \le 5$), and $s(0), \dots, s(28)$ |
| Section 3 (Polynomials) | `Papers/arxiv_2101_07733/ColoredPoly.lean` | Auxiliary polynomials $Q_m(x)$ (Equation (4)), Stirling–binomial coefficient expansion $T(m, k)$ (Proposition 3.1), and $n = 21$ witness |
| Section 3 (Generating Series) | `Papers/arxiv_2101_07733/ColoredSeries.lean` | Generating series $C_m(x)$ and $C(x)$ (Theorem 3.2), double-sum formulas for $c(n)$, and $c(0), \dots, c(10)$ |

## Main Formalized Results

All public names below reside in `Papers.arxiv_2101_07733`:

- **Theorem 2.1**: `palindromicSuperdiagBivarSeries_eq_tsum` — rational bivariate formal power
  series decomposition of $S(x, y) = \sum_{\sigma \in \mathcal{S}_{\mathsf{Pal}}}
  x^{|\sigma|} y^{\rho(\sigma)}$, together with the $y = 1$ specialization
  `palindromicSuperdiagSeries_eq_tsum`.
- **Theorem 2.2**: `palindromicSuperdiagPartsCount_two_mul` and
  `palindromicSuperdiagPartsCount_two_mul_sub_one` (alongside `Nat.choose` threshold
  specializations `palindromicSuperdiagPartsCount_two_mul_eq_choose` and
  `palindromicSuperdiagPartsCount_two_mul_sub_one_eq_choose`) — explicit binomial formulas for
  $s(2n, 2k)$ and $s(n, 2k - 1)$, plus full Table 1 verification
  (`palindromicSuperdiagPartsCount_table1`) and the exact $n = 10$ classification
  (`palindromicSuperdiag_ten_eq`).
- **Proposition 3.1**: `coloredSuperdiagPoly_eq_sum` and `coeff_coloredSuperdiagPoly` — expansion
  of $Q_m(x) = \prod_{\ell=1}^m (\ell - (\ell - 1)x)$ in terms of unsigned Stirling numbers of the
  first kind (`Nat.stirlingFirst`) and binomial coefficients.
- **Theorem 3.2**: `coloredSuperdiagSeries_eq_tsum` — generating function
  $C(x) = \sum_{m \ge 0} \frac{x^{\binom{m+1}{2}}}{(1 - x)^{2m}} Q_m(x)$ in `PowerSeries ℤ`.
- **Corollary 3.3**: `coloredSuperdiagCount_eq_tsum_double`,
  `coloredSuperdiagCount_eq_tsum_subsetChoose`, and `coloredSuperdiagCount_eq_sum_range_double` —
  double-sum combinatorial formulas for $c(n)$.

## Formalization Notes

- **Implicit positive-part and binomial conventions (Theorem 2.2)**: Following the source paper's
  convention for compositions with a positive number of parts, Theorem 2.2 is stated with `1 ≤ k`
  and uses the combinatorial subset-counting binomial coefficient `subsetChoose` (which vanishes
  when the upper index is negative, matching the combinatorial boundary cases such as $n = 1, k =
  1$). Separate specializations for even and odd weights ($2n$ vs. $2n - 1$) are also provided.
- **Boundary at $n = 0$ (Corollary 3.3)**: The double-sum formula for $c(n)$ holds unconditionally
  for all $n \in \mathbb{N}$ (including $c(0) = 1$) when the binomial factor is interpreted via the
  generalized polynomial binomial coefficient `Ring.choose` (`coloredSuperdiagCount_eq_tsum_double`),
  and agrees with the `subsetChoose` version for all $n \ge 1$
  (`coloredSuperdiagCount_eq_tsum_subsetChoose`).

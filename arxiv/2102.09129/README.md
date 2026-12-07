# Minimally Intersective Polynomials with Arbitrarily Many Quadratic Factors

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bhawesh Mishra, *Minimally Intersective Polynomials with Arbitrarily Many Quadratic Factors* (`arXiv:2102.09129v2`, *Integers* 22 (2022), Paper No. A15; source TeX title: *Minimally Intersective Polynomials with Arbitrarily Long Factorization*).

## Source & Attribution

- **Title**: *Minimally Intersective Polynomials with Arbitrarily Many Quadratic Factors*
- **Author(s)**: Bhawesh Mishra
- **Copyright**: Copyright © 2021 Bhawesh Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09129 (`arXiv:2102.09129v2`); Integers. 2022. 22. Paper No. A15
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and examples in Sections 1–6 of `arXiv:2102.09129v2` are formalized in Lean 4 inside `namespace Papers.arxiv_2102_09129` and exported from [`Papers/arxiv_2102_09129.lean`](Papers/arxiv_2102_09129/), including the unweakened positive asymptotic natural density statement of Theorem 1 on the full set $\{a_n \in \mathbb{N} \mid f_n(X) \text{ is minimally intersective}\}$.

Two minor statement discrepancies identified during formalization (the omitted $1/a$ modulus factor in Proposition 2 and the residue/modulus choices for $n = 5$ in Section 6.2) are documented with formal counterexamples and repaired theorems under [`## Formalization Notes`](#formalization-notes) below.

## Shared Mathematical Definitions

Reusable definitions and classical background results used across the formalization are imported from:

- `PaperLib.NumberTheory.Diophantine.IntersectiveSet`: symmetric upper density `Int.symmUpperDensity` and intersective sets `Int.IsIntersective`.
- `PaperLib.NumberTheory.Diophantine.IntersectivePolynomial`: intersective polynomials `Polynomial.IsIntersective`, rational-root predicate `Polynomial.HasRationalRoot`, minimally intersective polynomials `Polynomial.IsMinimallyIntersective`, the Kamae–Mendès France congruence characterization `Polynomial.isIntersective_iff_isEverywhereModSolvable`, and product criteria.
- `PaperLib.NumberTheory.Sieve.SquarefreeProgression`: asymptotic density `Nat.squarefreeProgressionDensity` and positive asymptotic density `ProbabilityTheory.hasAsymptoticDensity_setOf_squarefree_modEq` of square-free natural numbers in arithmetic progressions (Prachar's theorem).
- `PaperLib.NumberTheory.Real.SquarefreeCore`: square-free core `Nat.sqfreeCore` ($\mathrm{rad}(n)$ for square-free products).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (Definitions, Hensel lifting) | [`Preliminaries.lean`](Papers/arxiv_2102_09129/Preliminaries.lean) | `Int.IsIntersective`, `Polynomial.IsIntersective`, `Polynomial.IsMinimallyIntersective`, `exists_dvd_sq_sub_two_pow_of_modEq_eight`, `exists_dvd_sq_sub_prime_pow_of_legendreSym_eq_one` |
| Section 2, Proposition 1 | [`Preliminaries.lean`](Papers/arxiv_2102_09129/Preliminaries.lean) | `QuadraticProductIntersectiveCond`, `isIntersective_prod_X_sq_sub_iff` |
| Section 2, Proposition 2 | [`Preliminaries.lean`](Papers/arxiv_2102_09129/Preliminaries.lean) | `squarefree_modEq_hasPosAsymptoticDensity`, `proposition_two_literal_formula_counterexample` |
| Section 2, Lemmas 1–4 | [`Preliminaries.lean`](Papers/arxiv_2102_09129/Preliminaries.lean) | `prod_Icc_isSquare_iff_forall_eq_sqfreeCore`, `not_dvd_sq_sub_sq_of_legendreSym_ne_one`, `not_dvd_prod_sq_sub_pow`, `not_isSquare_subprod_of_gt_sqfreeCore` |
| Section 3 (Steps 1–6 construction) | [`Construction.lean`](Papers/arxiv_2102_09129/Construction.lean) | `quadFactorNatPoly`, `AdmissibleBaseParams`, `AdmissiblePrefix`, `AdmissibleLastTerm`, `AdmissibleSequence`, `exists_admissiblePrefix`, `admissibleLastTerm_hasPosAsymptoticDensity`, `exists_admissibleSequence` |
| Section 4 (Intersectivity of $f_n$) | [`MainTheorem.lean`](Papers/arxiv_2102_09129/MainTheorem.lean) | `oddIndexSubset`, `quadraticProductIntersectiveCond_of_admissibleSequence`, `isIntersective_quadFactorNatPoly_of_admissible` |
| Section 5 (Minimal intersectivity of $f_n$) | [`MainTheorem.lean`](Papers/arxiv_2102_09129/MainTheorem.lean) | `not_isIntersective_erase_of_le_sub_three`, `not_isIntersective_erase_sub_two`, `not_isIntersective_erase_sub_one`, `not_isIntersective_erase_last`, `isMinimallyIntersective_quadFactorNatPoly_of_admissible` |
| Section 1 / Section 5, Theorem 1 | [`MainTheorem.lean`](Papers/arxiv_2102_09129/MainTheorem.lean) | `theorem_one_existence`, `theorem_one_infinite`, `theorem_one_admissible_subset_hasPosAsymptoticDensity` |
| Section 1 / Section 5, Local $p$-adic square characterization | [`LocalSolvability.lean`](Papers/arxiv_2102_09129/LocalSolvability.lean) | `ModSolvableAt`, `IsPadicSquare`, `modSolvableAt_mul_iff`, `isPadicSquare_two_iff`, `isPadicSquare_odd_prime_iff` |
| Section 5, Asymptotic density of $p$-adic square sets | [`PadicSquareDensity.lean`](Papers/arxiv_2102_09129/PadicSquareDensity.lean) | `padicSquareDensity`, `padicSquareDensity_pos`, `padicSquareDensity_lt_one`, `hasAsymptoticDensity_forall_isPadicSquare` |
| Section 1 / Section 5, Theorem 1 (full asymptotic density) | [`Density.lean`](Papers/arxiv_2102_09129/Density.lean) | `theorem_one_positive_asymptotic_density`, `theorem_one_exists_prefix_pos_asymptotic_density` |
| Section 6.1 ($f_4(X)$ example) | [`Examples.lean`](Papers/arxiv_2102_09129/Examples.lean) | `exampleFourSeq`, `exampleFourPoly`, `exampleFourSeq_admissible`, `isMinimallyIntersective_exampleFourPoly` |
| Section 6.2 ($f_5(X)$ example & repair) | [`Examples.lean`](Papers/arxiv_2102_09129/Examples.lean) | `exampleFivePoly`, `exampleFiveProperDivisor_isIntersective`, `not_isMinimallyIntersective_exampleFivePoly`, `repairedExampleFivePoly`, `isMinimallyIntersective_repairedExampleFivePoly` |

## Formalization Notes

Two minor statement discrepancies in `arXiv:2102.09129v2` (`main.tex`) were identified and resolved with formal Lean 4 counterexamples and repaired statements under standard Lean axioms:

1. **Omitted $1/a$ modulus factor in Proposition 2** (`main.tex:121`, `arXiv:2102.09129v2`):
   - *Note*: Proposition 2 states that for $a, b \in \mathbb{N}$ with $\gcd(a, b)$ square-free, the asymptotic density of square-free natural numbers congruent to $b \pmod a$ is $\frac{6}{\pi^2} \prod_{p \mid a} (1 - p^{-2})^{-1}$. This omits the modulus factor $1/a$ (and the factor $\prod_{p \mid a,\, v_p(a) = 1,\, p \mid b} (1 - p^{-1})$ when $\gcd(a, b) > 1$); without $1/a$, the printed expression exceeds $6/\pi^2$ for every $a > 1$.
   - *Formal counterexample*: At $(a, b) = (2, 1)$, $\gcd(2, 1) = 1$ is square-free and the odd square-free natural numbers have density $4/\pi^2$, whereas the printed expression evaluates to $8/\pi^2 \neq 4/\pi^2$. Proved in `Papers.arxiv_2102_09129.proposition_two_literal_formula_counterexample` ([`Preliminaries.lean`](Papers/arxiv_2102_09129/Preliminaries.lean)).
   - *Repaired statement*: The exact density `Nat.squarefreeProgressionDensity a b` and its positivity for every $a \ge 1$ with $\gcd(a, b)$ square-free are proved in `ProbabilityTheory.hasAsymptoticDensity_setOf_squarefree_modEq` (`PaperLib/NumberTheory/Sieve/SquarefreeProgression.lean`) and `Papers.arxiv_2102_09129.squarefree_modEq_hasPosAsymptoticDensity` ([`Preliminaries.lean`](Papers/arxiv_2102_09129/Preliminaries.lean)). All downstream uses in Sections 3–5 only require positivity of this density and hold without change.

2. **Residue and modulus choices in the $n = 5$ example** (`main.tex:437-449`, `arXiv:2102.09129v2`):
   - *Note*: For odd $n = 5$ with $(p_1, p_2, b_1, c_1, b_2, c_2) = (3, 5, 2, 1, 2, 1)$ and $(a_1, a_2, a_4) = (15, 17, 255)$, Section 3 Step 4 (`main.tex:191-199`) requires $a_3 \equiv c_1 = 1 \pmod 3$ and Step 6 (`main.tex:227-238`) requires $a_5 \equiv b_1 = 2 \pmod 3$ and $a_5 \equiv 1 \pmod 8$, whereas Section 6.2 chooses $a_3 = 557 \equiv 2 \pmod 3$ and searches along $587641 + 142035k$ (omitting the factor $8$ from the modulus $8 \cdot 3 \cdot 5 \cdot 17 \cdot 557$), giving $a_5 = 871711 \equiv 1 \pmod 3$ and $a_5 \equiv 7 \pmod 8$. Consequently, $a_1 a_2 a_4 = 255^2$, $a_2 = 17 \equiv 1 \pmod 8$, and $a_5 = 871711$ is a quadratic residue modulo $3$, $5$, and $17$, so the proper divisor $(X^2 - 15)(X^2 - 17)(X^2 - 255)(X^2 - 871711)$ is already intersective and the printed polynomial $f_5(X)$ is not minimally intersective.
   - *Formal counterexample*: `Papers.arxiv_2102_09129.exampleFiveProperDivisor_isIntersective` and `Papers.arxiv_2102_09129.not_isMinimallyIntersective_exampleFivePoly` ([`Examples.lean`](Papers/arxiv_2102_09129/Examples.lean)) prove that `exampleFivePoly` is intersective yet not minimally intersective.
   - *Repaired example*: Replacing $(a_3, a_5) = (557, 871711)$ with $(a_3, a_5) = (277, 1739561)$ satisfies every condition of Section 3 for $n = 5$; minimal intersectivity of $(X^2 - 15)(X^2 - 17)(X^2 - 277)(X^2 - 255)(X^2 - 1739561)$ is proved in `Papers.arxiv_2102_09129.isMinimallyIntersective_repairedExampleFivePoly` ([`Examples.lean`](Papers/arxiv_2102_09129/Examples.lean)).

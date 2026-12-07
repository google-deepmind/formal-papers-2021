# On the Quantity $I(q^k) + I(n^2)$ Where $q^k n^2$ Is an Odd Perfect Number — Part II

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the preprint *"On the quantity $I(q^k) + I(n^2)$ where $q^k n^2$ is an odd
perfect number -- Part II"* (`arXiv:2108.07697v2`), continuing the study of the abundancy sum
$I(q^k) + I(n^2)$ for an odd perfect number $m = q^k n^2$ in Euler's prime-power form.

## Source & Attribution

- **Title**: *On the quantity $I(q^k) + I(n^2)$ where $q^k n^2$ is an odd perfect number -- Part II*
- **Author(s)**: Keneth Adrian Precillas Dagal, Jose Arnaldo Bebita Dris
- **Copyright**: Copyright © 2021 Keneth Adrian Precillas Dagal, Jose Arnaldo Bebita Dris (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07697 (`arXiv:2108.07697v2`); Octogon Mathematical Magazine, Vol. 30 No. 1, April 2022, pp.   30--47 (ISSN 1222-5657)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & External Dependencies

All definitions, algebraic identities, analytic monotonicity arguments, and main theorems from
Sections 1–3 of `arXiv:2108.07697v2` are formalized unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2108_07697` on
canonical arithmetic-function and abundancy carriers (`ArithmeticFunction.sigma 1`, `Nat.Perfect`,
`Nat.abundancyIndex`, and `PaperLib.NumberTheory.ExplicitPrimeAbundancy.OddEulerFactor`):

- **Unconditional strict inequality $q^k < \sigma_1(n^2)$ (`prime_pow_lt_sigma_one_sq`)**: The
  strict inequality $q^k < \sigma_1(n^2)$ (cited in the paper from Dris 2012)
  is proved directly and unconditionally from `IsOddPerfectDecomp` without additional hypotheses
  or axioms. Consequently, `abundancyIndex_sq_gt`, `improved_lowerBound_abundancySum`, and
  `exponent_lt_logb_bound` all hold unconditionally under standard Lean axioms.
- **Remark 2 ($\sigma_1(n^2)/q^k \ge 3375$)**: Because the paper states the numerical lower bound
  $\sigma_1(n^2)/q^k \ge 3375$ only as a remark citing an external computation, the specialized
  exponent bound `exponent_lt_logb_bound_of_ratio_ge_3375` (as well as the general
  `exponent_lt_logb_bound_of_ratio_ge`) takes `(h3375 : (3375 : ℝ) ≤ (σ 1 (n ^ 2) : ℝ) / (q ^ k : ℝ))`
  as an explicit hypothesis.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (Arithmetic functions & submultiplicativity) | [`Papers/arxiv_2108_07697/Arithmetic.lean`](Papers/arxiv_2108_07697/Arithmetic.lean) | `deficiency`, `aliquotSum`, `sigma_one_mul_le`, `sigma_one_mul_eq_iff`, `abundancyIndex_mul_le`, `abundancyIndex_mul_eq_iff`, `deficiency_mul_sub_eq`, `deficiency_mul_le` |
| Section 1 (Euler decomposition, $q^k < \sigma_1(n^2)$, ratio chain) | [`Papers/arxiv_2108_07697/Basic.lean`](Papers/arxiv_2108_07697/Basic.lean) | `IsOddPerfectDecomp`, `exists_isOddPerfectDecomp`, `DescartesFrenicleSorliConjecture`, `IsOddPerfectDecomp.eq_eulerSpecialPrime`, `IsOddPerfectDecomp.prime_pow_lt_sigma_one_sq`, `IsOddPerfectDecomp.ratio_chain` |
| Section 1 (Classical bounds & DFS equivalence) | [`Papers/arxiv_2108_07697/ClassicalBounds.lean`](Papers/arxiv_2108_07697/ClassicalBounds.lean) | `lowerBoundL`, `upperBoundU`, `IsOddPerfectDecomp.abundancyIndex_primePow_bounds`, `IsOddPerfectDecomp.abundancyIndex_sq_bounds`, `IsOddPerfectDecomp.abundancySum_bounds`, `IsOddPerfectDecomp.abundancySum_numerical_bounds`, `IsOddPerfectDecomp.abundancySum_eq_upperBoundU_iff`, `descartesFrenicleSorliConjecture_iff_abundancySum_eq_upperBoundU` |
| Section 2 (`Lemma 1` / ``, `Theorem 1` / ``, naive bounds) | [`Papers/arxiv_2108_07697/DeficiencyAndGCD.lean`](Papers/arxiv_2108_07697/DeficiencyAndGCD.lean) | `IsOddPerfectDecomp.deficiency_mul_eq_two_mul_aliquotSum_mul`, `IsOddPerfectDecomp.commonValue_deficiency_aliquotSum`, `IsOddPerfectDecomp.three_sub_abundancySum_eq`, `IsOddPerfectDecomp.abundancySum_loose_bounds`, `IsOddPerfectDecomp.loose_bounds_weaker_than_classical` |
| Section 3 (`Lemma 2` / ``, `Remark 1` / ``, `Lemma 3`, `Corollary 1`, partial fractions) | [`Papers/arxiv_2108_07697/DeficiencyAndGCD.lean`](Papers/arxiv_2108_07697/DeficiencyAndGCD.lean) | `IsOddPerfectDecomp.gcd_sq_sigma_one_sq_eq`, `IsOddPerfectDecomp.abundancyIndex_sq_sub_eq`, `IsOddPerfectDecomp.abundancyIndex_sq_gt_of_lt_ratio`, `IsOddPerfectDecomp.abundancyIndex_sq_ge`, `IsOddPerfectDecomp.abundancyIndex_sq_gt`, `IsOddPerfectDecomp.abundancySum_eq_rat`, `IsOddPerfectDecomp.abundancySum_eq_partial_fraction` |
| Section 3 (`Theorem 2` / ``, `Theorem 3` / ``) | [`Papers/arxiv_2108_07697/Monotonicity.lean`](Papers/arxiv_2108_07697/Monotonicity.lean) | `excessDiff`, `abundancySumFn`, `strictAntiOn_abundancySumFn`, `tendsto_abundancySumFn_atTop`, `existsUnique_abundancySumFn_eq`, `lowerBoundL_lt_abundancySumFn`, `IsOddPerfectDecomp.improved_upperBound_iff_ne_one`, `IsOddPerfectDecomp.improved_lowerBound_iff_le_int` |
| Section 3 (`Theorem 4`, `Theorem 5`, `Corollary 2`, `Remark 2` / `3375`) | [`Papers/arxiv_2108_07697/LowerBoundsAndExponent.lean`](Papers/arxiv_2108_07697/LowerBoundsAndExponent.lean) | `lowerBoundL1`, `lowerBoundLRho`, `explicit_upperBound_exponent_of_eq_l1`, `explicit_upperBound_exponent_of_eq_lrho`, `IsOddPerfectDecomp.abundancySum_ge_lowerBoundL1`, `IsOddPerfectDecomp.improved_lowerBound_abundancySum`, `IsOddPerfectDecomp.exponent_lt_logb_bound`, `IsOddPerfectDecomp.improved_lowerBound_abundancySum_rho`, `IsOddPerfectDecomp.exponent_lt_logb_bound_rho`, `IsOddPerfectDecomp.exponent_lt_logb_bound_of_ratio_ge`, `IsOddPerfectDecomp.exponent_lt_logb_bound_of_ratio_ge_3375` |
| Barrel export | [`Papers/arxiv_2108_07697.lean`](Papers/arxiv_2108_07697/) | Re-exports all modules above |

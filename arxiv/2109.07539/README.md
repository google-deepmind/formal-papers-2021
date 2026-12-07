# Erdős-Ginzburg-Ziv Type Generalizations for Linear Equations and Linear Inequalities in Three Variables (`arXiv:2109.07539v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mario Huicochea and Amanda Montejano, *Erdős-Ginzburg-Ziv type
generalizations for linear equations and linear inequalities in three variables*,
`arXiv:2109.07539v1` (15 September 2021).

## Formalization Notes

Formalization target: Mario Huicochea and Amanda Montejano, *Erdős-Ginzburg-Ziv type
generalizations for linear equations and linear inequalities in three variables*,
`arXiv:2109.07539v1` (https://arxiv.org/abs/2109.07539).

None.

## Source & Attribution

- **Title**: *Erd\H{o}s-Ginzburg-Ziv type generalizations for linear equations and linear inequalities in three variables*
- **Author(s)**: Mario Huicochea, Amanda Montejano
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2109.07539 (`arXiv:2109.07539v1`); arXiv math.CO (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, propositions, theorems, corollaries, and Rado-number evaluations in
`arXiv:2109.07539v1` are formalized inside `namespace Papers.arxiv_2109_07539` and verified
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero
megatheorems. The three open questions proposed at the end of Section 4 (Problems 1–3,
``–``) are represented as `Prop` predicates
(`Combinatorics.ZeroSumThreeStrictSubfamilyConjecture`,
`Combinatorics.ZeroSumStrictSuperfamilyConjecture`, and
`Combinatorics.ZeroSumSubfamilyPredColorConjecture`), with their witness equivalences and `k = 3`
base cases proved under standard Lean axioms.

## Module Map

### Paper Modules (`Papers/arxiv_2109_07539/`)

- `Papers/arxiv_2109_07539.lean`: Umbrella module re-exporting all sections of the formalization.
- `Papers/arxiv_2109_07539/Defs.lean`: Three-variable strict linear inequality (`ineqThreeSolSet`)
  and linear equation (`eqThreeSolSet`) solution sets over `ℕ+`, the three-variable Rado inequality
  chain (``), the integer floor inequalities of Remark 2.1 (``), and
  the step functions `psiStep`, `phiStep` and four-branch closed-form formula `ineqThreeRadoFormula`
  for Theorem 2.2.
- `Papers/arxiv_2109_07539/LinearInequalities.lean`: Section 2 (``) — complete proof
  of Theorem 2.2 (``, `radoNumber_and_zeroSumRadoNumber_ineqThree`) across all four
  coefficient regimes, explicit threshold `2`-colorings `chiOneColoring` and `chiTwoColoring`,
  Corollary 2.3 (``, `admitsEGZ_ineqThree`), and concrete regime benchmarks.
- `Papers/arxiv_2109_07539/NegativeResults.lean`: Section 1 concrete benchmarks (`AP(3)` and
  Schur's equation `x + y = z`) and Section 3 (``) — parity-doubling Theorem
  3.1 (``, `two_mul_radoNumber_half_le_zeroSumRadoNumber`), Corollary 3.2
  (``, `not_admitsEGZ_eqThree_zero_of_odd`), Corollary 3.3 (``,
  `not_admitsEGZ_shiftSchur_of_neg_even`), Corollary 3.4 (``,
  `not_admitsEGZ_shiftSchur_of_pos_mod_ten`), and congruence-sharpness witness `d = 2`
  (`admitsEGZ_shiftSchur_two`).
- `Papers/arxiv_2109_07539/OtherDirections.lean`: Section 4 (``) — `2`-adic
  valuation coloring `ordTwoModThreeColoring` refuting `3`-regularity of `x + 2y - 4z = 0`,
  Proposition 4.1 (`zeroSumRadoNumber_one_two_neg_four : R(x + 2y - 4z = 0, ℤ/3ℤ) = 8`), strict
  containment `ℱ_3 ⊂ ℱ_{ℤ/3ℤ}` (``), and characterizations and `k = 3` base cases
  for Open Problems 1–3 (``–``).

### Shared Prerequisite Modules (`PaperLib/Combinatorics/Ramsey/`)

- `PaperLib/Combinatorics/Ramsey/RadoNumber.lean`: Classical `r`-color and zero-sum
  `(ℤ/rℤ)`-Rado numbers in `ℕ∞`, the Erdős–Ginzburg–Ziv predicate `Combinatorics.AdmitsEGZ`,
  reindexing invariance, `AGL₁(ℤ/3ℤ)` normalization, and the Bialostocki–Bialostocki–Schaal chain
  `R(S, 2) ≤ R(S, ℤ/kℤ) ≤ R(S, k)`.
- `PaperLib/Combinatorics/Ramsey/HomogeneousRegularity.lean`: Infinitary `r`-regularity over
  `ℕ+`, Tychonoff compactness (`Combinatorics.isColorRegular_iff_radoNumber_ne_top`), bridge to
  `Matrix.IsPartitionRegular`, homogeneous equation families `Combinatorics.homogRegularFamily` and
  `Combinatorics.homogZeroSumRegularFamily`, and open containment conjectures.
- `PaperLib/Combinatorics/Ramsey/NonhomogeneousSchur.lean`: Classical `2`-color Rado numbers for
  `x + y - z = d` across `d ≤ 0` and `d > 0` (Landman–Robertson Theorems 9.14 and 9.15), zero-sum
  Schur Rado number `R(x + y - z = 0, ℤ/3ℤ) = 10` and finiteness for all `d ∈ ℤ`, and `AP(3)` Rado
  numbers `R(AP(3), 2) = R(AP(3), ℤ/3ℤ) = 9`.

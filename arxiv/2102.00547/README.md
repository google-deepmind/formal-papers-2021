# Maximum Number of Non-Intersecting Diagonals in Square Arrays

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Maximum Number of Non-Intersecting Diagonals in Square Arrays* by Marbarisha M. Kharkongor and Joseph Varghese Kureethara.

## Source & Attribution

- **Title**: *Maximum Number of Non-Intersecting Diagonals in Square Arrays*
- **Authors**: Marbarisha M. Kharkongor and Joseph Varghese Kureethara
- **Copyright**: Copyright © 2020–2021 Marbarisha M. Kharkongor and Joseph Varghese Kureethara (retained under the source license)
- **Source**: [arXiv:2102.00547v1](https://arxiv.org/abs/2102.00547) (`https://arxiv.org/abs/2102.00547`; publication date `2021-01-31`; published in *International Journal of Mathematical Archive*, Vol. 11, no. 2, pp. 13–21, 2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source material and this adaptation are provided as-is and without warranties of any kind (see Section 5 of the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2102_00547.lean`, `Papers/arxiv_2102_00547/*.lean`, and `Papers/arxiv_2102_00547/README.md`) is an AI-generated derivative adaptation translating and formalizing the mathematical definitions, lemmas, and theorems of `main.tex` in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable definition, lemma, theorem, and bound in `main.tex` is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero conditional assumptions.
- All declarations in `Papers/arxiv_2102_00547/*.lean` live strictly inside `namespace Papers.arxiv_2102_00547`.
- The formalization supplies a complete inductive proof of the general upper bound
  $$D_l(n) \le \frac{n^2 - n(l - 2)}{l + 1}$$
  for every positive integer $l \ge 1$ with $(l + 1) \mid n$, directly justifying the general-$l$ pattern inferred from $l = 1, 2, 3$ in Section 2 of the preprint (while bypassing minor intermediate typographical slips in the proof text of `lem:D2`, `lem:D3`, and the triangle-inequality reminder).
- Three results are proved in slightly broader natural generality: Lemma 2.1 (`Papers.arxiv_2102_00547.maxIndependentSubpaths_eq`, alongside the explicit `2 ≤ k` corollary `maxIndependentSubpaths_eq_of_two_le`) holds for all `k, l : ℕ`, and Lemmas 2.3 and 2.4 (`Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_le`, `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_le`, and their exact-equality counterparts) hold for all `n : ℕ` divisible by `3` or `4` respectively (including `n = 0`).
- **Figure 1 (`8 × 8` array illustration)**: When $(l + 1) \mid n$, Definition 2 (``) terminates with `0` remaining columns and rows after `n / (l + 1)` layers. For `n = 8, l = 2` (where `3 ∤ 8`), Definition 2(iii) terminates once fewer than `l + 1 = 3` columns and rows remain (`n / (l + 1) = 2` layers, `20` diagonals), whereas the illustrative TikZ diagram in Figure 1 also depicts the single `2`-diagonal `(6, 6)` inside the remaining `2 × 2` corner (`21` diagonals).

## Module Structure & Source Correspondence

| Module | Source reference (`main.tex`) | Key declarations (`Papers.arxiv_2102_00547.*`) |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2102_00547/Defs.lean) | Section 1 (`lines 65–74`, `436–438`; Definition 1) | `unitSquareCorners`, `PosUnitDiag`, `PosUnitDiag.latticePoints`, `PosUnitDiag.Intersects`, `PosDiagonal`, `PosDiagonal.unitDiags`, `PosDiagonal.unitSquares`, `PosDiagonal.latticePoints`, `PosDiagonal.diagIndex`, `IsPosDiagonalChain`, `posDiagonalEquivChain`, `PosDiagonal.Intersects`, `IsNonIntersectingArrangement`, `maxNonIntersectingDiagonals` |
| [`SubpathPacking.lean`](Papers/arxiv_2102_00547/SubpathPacking.lean) | Section 1 Def. 3 & $m_l(P_k)$ (`lines 433–439`); Section 2 `` (`lines 677–759`) | `SubpathOfLength`, `SubgraphDistAtLeastOne`, `IsIndependentSubpathSet`, `maxIndependentSubpaths`, `pathIntervalWalk`, `pathIntervalSubgraph`, `maxIndependentSubpaths_eq`, `maxIndependentSubpaths_eq_of_two_le` |
| [`LArrangement.lean`](Papers/arxiv_2102_00547/LArrangement.lean) | Section 1 `` (`lines 76–83`); Section 2 `` (`lines 445–505`), `` (`lines 506–512`) | `lArrangementLayer`, `lArrangement`, `lArrangementCount`, `isNonIntersectingArrangement_lArrangement`, `card_lArrangementLayer`, `lArrangementCount_eq_int`, `lArrangementCount_eq_rat`, `lArrangementCount_eq_nat`, `lArrangementCount_le_maxNonIntersectingDiagonals`, `formula_le_maxNonIntersectingDiagonals_int` |
| [`PathUpperBound.lean`](Papers/arxiv_2102_00547/PathUpperBound.lean) | Section 2 diagonal paths (`lines 670–674`), `` (`lines 761–770`), ``, ``, ``, ``, `` | `diagPathVertex`, `PosDiagonal.toDiagSubgraph`, `card_le_sum_diagPath_div`, `card_le_sum_diagPath_div_pred`, `sum_diagPath_div_eq_int`, `maxNonIntersectingDiagonals_le_int`, `maxNonIntersectingDiagonals_two_le`, `maxNonIntersectingDiagonals_three_le` |
| [`MainTheorems.lean`](Papers/arxiv_2102_00547/MainTheorems.lean) | Abstract (`line 48`), `` (`lines 771–784`), exact `l = 2, 3` equalities, and main equality (`lines 1052–1055, 1086`) | `maxNonIntersectingDiagonals_eq_lArrangementCount`, `maxNonIntersectingDiagonals_eq_int`, `maxNonIntersectingDiagonals_eq_rat`, `maxNonIntersectingDiagonals_eq_nat`, `maxNonIntersectingDiagonals_one_eq_nat`, `maxNonIntersectingDiagonals_two_eq_nat`, `maxNonIntersectingDiagonals_three_eq_nat`, `exists_nonIntersecting_witness_two_six`, `not_exists_nat_eq_formula_two_four` |
| [`../arxiv-2102.00547.lean`](Papers/arxiv_2102_00547/) | Full paper umbrella | Re-exports all five submodules |

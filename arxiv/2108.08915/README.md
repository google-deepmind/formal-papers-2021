# Namaste Franklin, from the magic squares of Narayana Pandita

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maya Mohsin Ahmed, *Namaste Franklin, from the magic squares of Narayana
Pandita*, `arXiv:2108.08915v1`. All results are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) over `Matrix (Fin n) (Fin n) ℕ`.

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Maya Mohsin
Ahmed, *Namaste Franklin, from the magic squares of Narayana Pandita*, `arXiv:2108.08915v1`
(`franklinconstruct.tex`). All counterexamples below are verified
in [`Examples.lean`](Papers/arxiv_2108_08915/Examples.lean) on genuine `Matrix (Fin n) (Fin n) ℕ` carriers under standard
Lean axioms.

1. **Table 1 / Section 1 (`N1` entry at 1-indexed `(3, 6)`)**:
   In Table 1 (``) and Example 1.1 (``),
   the displayed `8 × 8` Narayana square `N1` prints `5` at 1-indexed row 3, column 6 (`0`-indexed
   `(2, 5)`). By the Chadya–Chadaka construction (`narayanaChadya 8 2 5 = 7` and
   `narayanaFlippedChadaka 8 2 5 = 8`), the true entry is `7 + 8 = 15`, proved in
   `narayanaN1_row2_col5`. (Note that `narayanaN1 2 5 = 15` is also required for row 3 and column 6
   to sum to `260` and for `N1` to be an entry bijection.)

2. **Section 1 (Definition 1.1 vs non-magic claim) and Proposition 1.1 (``)**:
   - The remark after Definition 1.1 states that Franklin squares are not traditional magic squares
     because the main diagonals do not add to the magic sum, and Proposition 1.1 lists pandiagonal
     sums `M ± n^2 / 2` for Franklin squares and half-row/half-column/bend-diagonal formulas for
     Narayana squares as defining comparisons.
   - Counterexamples on the exact `IsFranklinSquare` and `IsNarayanaSquare` definitions:
     - `panmagicFranklin8` satisfies `IsFranklinSquare`, `IsNarayanaSquare`, and `IsMagicSquare`,
       with all pandiagonals (including main diagonals) summing to `magicSum 8 = 260`
       (`panmagicFranklin8_isFranklinSquare`, `panmagicFranklin8_isMagicSquare`,
       `panmagicFranklin8_refutes_pandiag_halfSq`).
     - `franklinF2` (Table 2) satisfies `IsFranklinSquare`, while its pandiagonal sums equal
       `252 = M - 8` and `268 = M + 8` rather than `M ± 32` (`franklinF2_pandiagSums`,
       `franklinF2_refutes_pandiag_halfSq`).
     - `narayanaTranspose8` (the matrix transpose of `N1`) satisfies `IsNarayanaSquare` while
       failing all four additional properties listed for Narayana squares in Rows 4–6 of Proposition
       1.1, Corollary 3.1, and Lemma 3.2 (`narayanaTranspose8_counterexample`).
   - Adjusted formulation: `proposition_1_1_defining_properties` states the properties forced by
     `IsFranklinSquare` and `IsNarayanaSquare`, while `proposition_1_1_constructed_families` and
     `franklinSquare_not_isMagicSquare` prove all 7 rows and the non-magic property for the
     constructed families `franklinSquare (2 ^ r)` and `narayanaSquare (2 ^ r)` (`r ≥ 3`).

3. **Section 2, Lemma 2.1 (``)**:
   - **Part 1 (``)**: The text groups `n / 2 < I < n` with
     `1 ≤ I ≤ n / 4` and restricts the middle sign to `n / 4 < I ≤ n / 2`. Actually, the middle
     sign holds for all `n / 4 < I < 3 * n / 4` (as used by the paper itself in Proposition 2.1),
     and the outer sign holds for `1 ≤ I < n / 4` and `3 * n / 4 < I < n`. At `8 × 8` row `I = 5`
     (`0`-indexed `i = 4`), `franklinSquare 8 4 0 + franklinSquare 8 5 0 = 55 + 9 = 64 = N - 1`,
     refuting `N + 1` (`errata_franklin_adjRow_row5`).
   - **Part 2 (``)**: Defining `m_I = n / 2 - 1 - 2 * (I - 1)` uniformly for
     `1 ≤ I ≤ n / 2` gives `m_3 = -1` at `n = 8, I = 3` (`0`-indexed `i = 2`), predicting
     `N + m_3 = 64` at `j = 1`, whereas `franklinSquare 8 2 0 + franklinSquare 8 (Fin.rev 2) 0 =
     53 + 9 = 62 = N - 3` (`errata_franklin_equidist_horiz_row3`). The true second-quarter offset
     (`n / 4 < I ≤ n / 2`) uses the `n / 4`-periodic form `m'_i = n / 2 - 1 - 2 * (i.val - n / 4)`
     with opposite sign (`franklinSquare_equidist_horizontal_middle`).
   - **Part 3 (``)**: The second range is written `n / 4 < J < n / 2`, omitting
     `J = n / 2`; the identity holds for all `n / 4 < J ≤ n / 2`
     (`franklinSquare_equidist_vertical_mid`).

4. **Section 2, Lemma 2.2 (``) and remark on `F2`**:
   - Lemma 2.2 and the remark immediately following it state that every Franklin square, including
     `F2`, has pandiagonal sums `M ± n^2 / 2`. Both fail on `F2` (`252, 268` instead of `228, 292`,
     `franklinF2_refutes_pandiag_halfSq`) and `panmagicFranklin8` (`260`); the theorem holds for
     `franklinSquare (2 ^ r)` (`franklinSquare_leftPandiagSum`, `franklinSquare_rightPandiagSum`).
   - In the proof of Lemma 2.2, for even 1-indexed `i` and `1 ≤ j ≤ n / 4`, the source prints
     `d_{i, n/4 + j} = n^2 + (n/2 - 2(j - 1))n` (giving `96` at `n = 8, i = 2, j = 1`), whereas
     the construction gives `n^2 + (n/2 - 2j)n` (`56 + 24 = 80`, matching the source's own `F3`
     display `n^2 + 6n, n^2 + 4n, n^2 + 2n, n^2`), proved in `franklinFlippedChadaka_halfShift_pair`
     and `errata_franklin_flippedChadaka_pair`. The proof also pairs `P_{1,c}` with `ch` and `cd`
     without noting that `y_{i,j}` and `d_{i,j}` use the *flipped* Chadaka rather than unflipped
     `cd` (`errata_franklin_flippedChadaka_pair`).

5. **Section 3, Lemma 3.1 (``)**:
   - **Part 1 (``)**: For the bottom half `n / 2 < I < n`, the
     source prints `N ± 2I`; the construction gives `N ± 2(I - n / 2)` (at `n = 8, I = 5, j = 1`,
     `61 + 6 = 67 = N + 2 ≠ 65 + 10`, proved in `errata_narayana_adjRow_bottom_row5`).
   - **Part 2 (``)**: For `n / 2 < J ≤ n`, the source pairs `a_{i, j}` with
     `a_{i, n + 1 - j}`, whereas half-row symmetry pairs within the right half using reflection
     `3n / 2 + 1 - j` (`4 + 37 = 41` vs `4 + 29 = 33 = m`, proved in
     `errata_narayana_halfRow_right_naive`).
   - **Part 3 (``)**: For `n / 2 < I ≤ n`, the source repeats the top-half
     reflection `a_{n/2 + 1 - i, j}` (which is `≤ 0` for every `n / 2 < i ≤ n`) instead of
     `a_{3n/2 + 1 - i, j}` (`narayanaSquare_add_halfCol_bottom`,
     `errata_narayana_halfCol_bottom_naive`).
   - **Parts 4–5 (``, ``)**: For the second quarter
     `n / 4 < I ≤ n / 2` and `n / 4 < J ≤ n / 2`, defining `m_i = n / 2 - 1 - 2(i - 1)` globally
     and simultaneously flipping the `±` sign yields the negated offset. At `n = 8, i = 3, j = 1`,
     `58 + 6 = 64 = N + m_3 ≠ N - m_3` (`errata_narayana_equidist_horiz_q2`), and at `i = 1, j = 3`,
     `44 + 13 = 57 = N + m_3 · 8 ≠ N - m_3 · 8` (`errata_narayana_equidist_vert_q2`).

6. **Section 3, Corollary 3.1 (``) and Lemma 3.2**:
   Both are stated for an arbitrary `n × n` Narayana square (`IsNarayanaSquare`), whereas they
   actually hold for the constructed family `narayanaSquare n` (and Example 3.2 `newNarayana8`),
   and fail for `narayanaTranspose8` (`narayanaTranspose8_counterexample`).

## Source & Attribution

- **Title**: *Namaste Franklin, from the magic squares of Narayana Pandita*
- **Author(s)**: Maya Mohsin Ahmed
- **Copyright**: Copyright © 2021 Maya Mohsin Ahmed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.08915 (`arXiv:2108.08915v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The preprint establishes an explicit construction of $2^r \times 2^r$ ($r \ge 3$) Franklin squares
and Narayana Pandita magic squares both via a recursive $N - i$ method (`N = n^2 + 1`) and as a
superimposition ("Namaste" folding) of two simpler matrices called the *Chadya* and the *flipped
Chadaka*. It also compares the defining and derived sum properties of both infinite families
(rows, columns, half-rows, half-columns, toroidal $2 \times 2$ sub-squares, bend diagonals, and
pandiagonals) and works through concrete $8 \times 8$ and $16 \times 16$ squares (`N1`, `N2`, `F1`,
`F2`, `F3`, and a modified $8 \times 8$ Narayana square in Example 3.2).

## Module Architecture

| Module | Source Coverage | Key Results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2108_08915/Defs.lean) | Section 1 definitions & Figures 1–3 | `magicPairSum`, `magicSum`, `halfSquarePlusOne`, toroidal `subSquare2x2Sum`, `leftPandiagSum`, `rightPandiagSum`, `leftBendDiagSum`, `rightBendDiagSum`, `topBendDiagSum`, `bottomBendDiagSum`, `IsEntryBijection`, `IsMagicSquare`, `IsFranklinSquare`, `IsNarayanaSquare`, `IsNarayanaSquare.isMagicSquare` |
| [`FranklinConstruction.lean`](Papers/arxiv_2108_08915/FranklinConstruction.lean) | Section 2: Algorithm 2.1, Chadya–Chadaka split, Algorithm 2.2 | `franklinSquareAlgo1`, `franklinRightDirect_eq_right_side`, `franklinChadya`, `franklinFlippedChadaka`, `franklinSquare`, `franklinSquareAlgo1_eq_franklinSquare`, `franklinSquare_isEntryBijection` |
| [`FranklinProperties.lean`](Papers/arxiv_2108_08915/FranklinProperties.lean) | Section 2: Lemma 2.1 (``) | `franklinSquare_adjRow_*`, `franklinSquare_equidist_horizontal*`, `franklinSquare_equidist_vertical*` |
| [`FranklinVerification.lean`](Papers/arxiv_2108_08915/FranklinVerification.lean) | Section 2: Proposition 2.1 | `franklinSquare_subSquare2x2Sum`, `franklinSquare_quarterColSum_q1..q4`, `franklinSquare_*HalfRowSum`, `franklinSquare_*HalfColSum`, `franklinSquare_*BendDiagSum`, `franklinSquare_isFranklinSquare`, `franklinSquareAlgo1_isFranklinSquare` |
| [`FranklinPandiagonals.lean`](Papers/arxiv_2108_08915/FranklinPandiagonals.lean) | Section 1 (p. 3) & Section 2: Lemma 2.2 (``) | `franklinChadya_halfShift_pair`, `franklinFlippedChadaka_halfShift_pair`, `franklinSquare_leftPandiagSum`, `franklinSquare_rightPandiagSum`, `franklinSquare_mainDiagSum`, `franklinSquare_antiDiagSum`, `franklinSquare_not_isMagicSquare`, `franklinSquareAlgo1_not_isMagicSquare` |
| [`NarayanaConstruction.lean`](Papers/arxiv_2108_08915/NarayanaConstruction.lean) | Section 1 & Section 3: Algorithm 3.1 (``) | `mulapanktiArray`, `ganapanktiArray`, `narayanaChadya`, `narayanaFlippedChadaka`, `narayanaSquare`, `narayanaSquareAlgo1`, `narayanaSquareAlgo1_eq_narayanaSquare`, `narayanaSquare_isEntryBijection` |
| [`NarayanaProperties.lean`](Papers/arxiv_2108_08915/NarayanaProperties.lean) | Section 3: Lemma 3.1, Corollary 3.1, Proposition 3.1, Lemma 3.2 | `narayanaSquare_add_*`, `narayanaSquare_*HalfRowSum`, `narayanaSquare_*HalfColSum`, `narayanaSquare_subSquare2x2Sum`, `narayanaSquare_leftPandiagSum`, `narayanaSquare_rightPandiagSum`, `narayanaSquare_isNarayanaSquare`, `narayanaSquareAlgo1_isNarayanaSquare`, `narayanaSquare_*BendDiagSum` |
| [`Examples.lean`](Papers/arxiv_2108_08915/Examples.lean) | Section 1 Tables 1–2, Example 3.2, Formalization notes Witnesses | `narayanaN1`, `narayanaN2`, `franklinF1`, `franklinF2`, `franklinF3`, `newNarayana8`, `panmagicFranklin8`, `narayanaTranspose8`, pointwise `errata_*` |
| [`Comparison.lean`](Papers/arxiv_2108_08915/Comparison.lean) | Section 1: Proposition 1.1 (``), `F1`/`F3` corollaries | `franklinF1_isFranklinSquare`, `franklinF1_not_isMagicSquare`, `franklinF3_isFranklinSquare`, `franklinF3_not_isMagicSquare`, `proposition_1_1_defining_properties`, `proposition_1_1_constructed_families` |

## Scope

All formalized results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero external megatheorems or open-conjecture hypotheses. Where statements in `arXiv:2108.08915v1`
quantified over arbitrary Franklin/Narayana squares or contained typos in index bounds, offsets, or
table entries, the repaired universal or family-level statements are proved and explicit genuine-carrier
counterexamples are documented in `## Formalization Notes`.

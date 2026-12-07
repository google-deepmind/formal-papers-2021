# Distance in Latin Squares (`arXiv:2107.06437v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Omar Aceval, Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor, Caitlin Owens, and Yewen Sun, *Distance in Latin Squares* (`arXiv:2107.06437v2`).

## Scope

All definitions, constructions, examples, and theorems in Sections 1–4 of `arXiv:2107.06437v2` (Section 5 consists solely of acknowledgements) are formalized inside `namespace Papers.arxiv_2107_06437` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All Latin squares are represented directly on the canonical carrier `LatinSquare (Fin n)` from [`PaperLib.Combinatorics.LatinSquare.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/LatinSquare/Basic.lean), with transversal properties connected to `LatinSquare.IsTransversal` from [`PaperLib.Combinatorics.LatinSquare.Orthogonality`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/LatinSquare/Orthogonality.lean) and modular distance arithmetic bridged to `ZMod.valMinAbs` from Mathlib.

Minor divisibility-guard, boundary-condition, and classification clarifications for Corollary 2.4, Lemma 2.7, Theorem 2.8, and Theorem 3.1 of `arXiv:2107.06437v2` are documented in `## Formalization Notes`.

## Formalization Notes

### 1. Missing Divisibility Guards in Corollary 2.4

- **Source location**: Corollary 2.4 and the sentence immediately following it, `main.tex`, lines 245–250 (`arXiv:2107.06437v2`).
- **Source statement**:
  > The inner distance of a Latin square from Algorithm 2.2 is $\min\{\pm r \pmod{n},\ \pm c \pmod{n},\ \pm(r+\alpha) \pmod{n},\ \pm(c+\beta) \pmod{n}\}$.
- **Note**: In Algorithm 2.2, the band length is $R = n / \gcd(n, |r|)$ and the stack length is $C = n / \gcd(n, |c|)$. When $\gcd(n, |r|) = 1$, we have $R = n$, so there is only a single horizontal band and no two vertically adjacent cells ever cross a band boundary (likewise, when $\gcd(n, |c|) = 1$, we have $C = n$, so there is only a single vertical stack and no two horizontally adjacent cells ever cross a stack boundary). Consequently, the cross-boundary adjacent distances $\pm(r + \alpha) \pmod n$ and $\pm(c + \beta) \pmod n$ occur in the grid if and only if $1 < \gcd(n, |r|)$ and $1 < \gcd(n, |c|)$, respectively. Without those divisibility guards, choosing $\alpha = -r$ or $\beta = -c$ when $\gcd(n, |r|) = 1$ or $\gcd(n, |c|) = 1$ (which satisfies the algorithm's coprimality requirements $\gcd(\alpha, r) = 1$ and $\gcd(\beta, c) = 1$ whenever $|r| = 1$ or $|c| = 1$, or more generally whenever $\gcd(n, |r|) = 1$ and $\alpha \equiv -r \pmod n$) yields a valid Latin square from Algorithm 2.2 whose inner distance is strictly larger than the unguarded minimum.
- **Lean counterexamples**:
  - [`not_innerDist_genAlgoSquare_naive_fin3`](Papers/arxiv_2107_06437/Algorithm.lean#L545-L559): for $n = 3$, $r = c = 1$, and $\alpha = \beta = -1$ (where $\gcd(3, 1) = 1$ and $\gcd(-1, 1) = 1$), `genAlgoSquare` produces a valid $3 \times 3$ Latin square with inner distance $1$, whereas $\min\{\pm 1, \pm 1, \pm 0, \pm 0 \pmod 3\} = 0$.
  - [`not_innerDist_genAlgoSquare_naive_fin5`](Papers/arxiv_2107_06437/Algorithm.lean#L564-L578): for $n = 5$, $r = c = 2$, and $\alpha = \beta = -1$ (where $\gcd(5, 2) = 1$ and $\gcd(-1, 2) = 1$), `genAlgoSquare` produces a valid $5 \times 5$ Latin square with inner distance $2$, whereas $\min\{\pm 2, \pm 2, \pm 1, \pm 1 \pmod 5\} = 1$.
- **Amended formalization**: [`innerDist_genAlgoSquare_eq`](Papers/arxiv_2107_06437/Algorithm.lean#L463-L540) proves for all $n \ge 2$, $1 \le r, c < n$, and $\alpha, \beta \in \mathbb{Z}$ with $\gcd(|\alpha|, |r|) = \gcd(|\beta|, |c|) = 1$ that
  $$\mathrm{innerDist}(\mathrm{genAlgoSquare}(n, r, c, \alpha, \beta)) = \min\bigl(d_{\mathrm{row}},\ d_{\mathrm{col}}\bigr),$$
  where $d_{\mathrm{row}} = \min(\mathrm{adjDist}(0, r), \mathrm{adjDist}(0, r + \alpha))$ if $1 < \gcd(n, |r|)$ and $\mathrm{adjDist}(0, r)$ otherwise, and symmetrically for $d_{\mathrm{col}}$.

### 2. Boundary Condition $n \ge 3$ in Lemma 2.7

- **Source location**: Lemma 2.7, `main.tex`, lines 334–349 (`arXiv:2107.06437v2`).
- **Source statement**:
  > There are two ways to arrange the first row and two ways to arrange the first column, up to symbol permutation, of an odd ordered Latin square that achieves the maximum inner distance.
- **Note**: The proof uses the two distinct step choices $\pm \frac{n-1}{2}$ from the first entry, which requires $n \ge 3$ (consistent with the remark at the start of Section 2.1 that the order-$1$ Latin square has only one cell and no defined inner distance). At the degenerate odd order $n = 1$, there is only $1 \ne 2$ way to arrange the single-entry first row or first column.
- **Formalization**: [`odd_maxInnerDist_first_row`](Papers/arxiv_2107_06437/MaxInnerDist.lean) and [`odd_maxInnerDist_first_col`](Papers/arxiv_2107_06437/MaxInnerDist.lean) include the explicit guard `3 ≤ n` alongside `Odd n` and prove the exact $\pm (n - 1) / 2$ arithmetic-progression characterization for both the first row and the first column.

### 3. Boundary Condition $n \ge 3$ and Circulant / Back-Circulant Classification in Theorem 2.8

- **Source location**: Theorem 2.8, `main.tex`, lines 351–379 (`arXiv:2107.06437v2`).
- **Source statement**:
  > For odd $n$, there are only $4n$ Latin squares with inner distance $\frac{n-1}{2}$. These squares are all circulant and thus in the same isotopic class.
- **Note**: Two small details are clarified in the formalization:
  1. As in Lemma 2.7, the $4n$ enumeration requires $n \ge 3$ (the proof itself starts from $n = 3$ and recalls $n \ge 3$); at $n = 1$ there is only $1 \ne 4$ Latin square of order $1$.
  2. Among the $4n$ extremal squares for odd $n \ge 3$ (indexed by $n$ choices of top-left symbol and independent signs $\pm (n - 1) / 2$ along rows and columns), the $2n$ squares whose row and column increments have opposite signs are circulant ($k = 1$), whereas the $2n$ squares whose row and column increments have the same sign are back-circulant ($k = -1$) rather than circulant (as the authors themselves note for the $9 \times 9$ example with $r = c = 4$ in Section 2.2). The isotopy conclusion remains intact: all $4n$ squares are shift-by-$\pm 1$ and hence isotopic to the circulant Latin square by Lemma 2.6.
- **Formalization**: In [`MaxInnerDist.lean`](Papers/arxiv_2107_06437/MaxInnerDist.lean), `card_filter_innerDist_eq_half_sub_one` and `eq_oddMaxInnerDistSquare_of_innerDist_eq` include the guard `3 ≤ n`, `oddMaxInnerDistSquare_isCirculant_or_isBackCirculant` proves `IsCirculant L ∨ IsBackCirculant L` ($2n$ circulant and $2n$ back-circulant), and `oddMaxInnerDistSquare_isotopic_circulant` proves that all $4n$ extremal squares are isotopic to `circulantSquare n`.

### 4. Boundary Condition $n \ge 5$ in Theorem 3.1

- **Source location**: Theorem 3.1, `main.tex`, lines 407–416 (`arXiv:2107.06437v2`).
- **Source statement**:
  > If $n \equiv 1, 5 \pmod{6}$, then $\mathrm{MiD}(P_n) = \frac{n-3}{2}$.
- **Note**: The congruence $n \equiv 1, 5 \pmod{6}$ includes $n = 1$, where $\frac{n - 3}{2} = -1$ is negative and the $1 \times 1$ square has no adjacent cells. Excluding $n = 1$ gives $n \ge 5$.
- **Formalization**: In [`Pandiagonal.lean`](Papers/arxiv_2107_06437/Pandiagonal.lean), `pandiagMaxInnerDist_eq` (together with `pandiagSquare` and `innerDist_pandiagSquare`) includes the explicit guard `5 ≤ n` alongside `n % 6 = 1 ∨ n % 6 = 5`, while `pandiagMaxInnerDist_one` records the $n = 1$ boundary value `pandiagMaxInnerDist 1 = 0`.

## Source & Attribution

- **Title**: *Distance in Latin Squares*
- **Author(s)**: Omar Aceval, Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor, Caitlin Owens, and Yewen Sun
- **Copyright**: Copyright © 2021 Omar Aceval, Paige Beidelman, Jieqi Di, James Hammer, Mitchel O'Connor, Caitlin Owens, and Yewen Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06437 (`arXiv:2107.06437`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2107_06437`) |
|:--- |:--- |:--- |
| **Section 1**: Number-theoretic preliminaries, distances (`AdjDist`, `MiD`, `MmD`), shift/circulant/pandiagonal/Sudoku definitions, Figures 1–2 | [`Defs.lean`](Papers/arxiv_2107_06437/Defs.lean) | `finToZMod`, `zmodToFin`, `coprime_increment_bijective` (Thm 1.1), `gcd_dvd_of_mul_modEq` (Thm 1.2), `gcd_mul_sub_div_two` (Thm 1.3), `adjDist`, `innerDist`, `maxInnerDist`, `IsShiftBy`, `IsCirculant`, `IsBackCirculant`, `IsPandiagonal`, `pandiagMaxInnerDist`, `IsSudoku`, `sudokuMaxInnerDist`, `fig1Square`, `fig2Circulant`, `fig2Shift2`, `fig2Shift3` |
| **Section 2.2–2.3**: Generalized algorithm (Algorithm 2.2), Latin-square proof, inner distance formula, isotopy to circulant squares, Figures 3–5 | [`Algorithm.lean`](Papers/arxiv_2107_06437/Algorithm.lean) | `genAlgoEntry`, `isLatinSquare_genAlgoEntry` (Thm 2.3), `genAlgoSquare`, `le_innerDist_genAlgoSquare`, `innerDist_genAlgoSquare_eq` (Cor 2.4), `genAlgoSquare_isotopic_circulant` (Thm 2.9), `fig3Square`, `fig4Square`, `fig5Square` |
| **Section 2.1, 2.3–2.4**: Small-order observations, upper bound, exact $\mathrm{MiD}(L_n)$, isotopy & count of odd extremal squares, Figure 6 | [`MaxInnerDist.lean`](Papers/arxiv_2107_06437/MaxInnerDist.lean) | `maxInnerDist_one`, `maxInnerDist_two`, `innerDist_le_of_three_le` (Lem 2.1), `maxInnerDist_eq` (Thm 2.5), `isShiftBy_isotopic` (Lem 2.6), `odd_maxInnerDist_first_row`, `odd_maxInnerDist_first_col` (Lem 2.7), `oddMaxInnerDistSquare`, `eq_oddMaxInnerDistSquare_of_innerDist_eq`, `card_filter_innerDist_eq_half_sub_one`, `oddMaxInnerDistSquare_isCirculant_or_isBackCirculant` (Thm 2.8) |
| **Section 3**: Pandiagonal Latin squares, transversals, Hedayat's $6 \nmid n$ criterion, exact $\mathrm{MiD}(P_n)$, Figure 7 | [`Pandiagonal.lean`](Papers/arxiv_2107_06437/Pandiagonal.lean) | `isPandiagonal_iff_isTransversal`, `exists_isPandiagonal_iff_mod_six`, `innerDist_le_of_isPandiagonal`, `pandiagSquare`, `innerDist_pandiagSquare`, `pandiagMaxInnerDist_eq` (Thm 3.1), `fig7Square` |
| **Section 4**: $(a,b)$-Sudoku transpose symmetry, general upper bound, and odd-odd upper bound | [`SudokuBounds.lean`](Papers/arxiv_2107_06437/SudokuBounds.lean) | `sudokuMaxInnerDist_comm` (Lem 4.1), `innerDist_le_of_isSudoku`, `sudokuMaxInnerDist_le` (Lem 4.3), `innerDist_le_odd_odd_of_isSudoku`, `sudokuMaxInnerDist_odd_odd_le` (Lem 4.10) |
| **Section 4**: $(2,b)$- and $(a,2)$-Sudoku exact values, odd-parameter constructions, Figure 9, and exact $(5,b)$ and $(3,b)$ formulas | [`SudokuConstructions.lean`](Papers/arxiv_2107_06437/SudokuConstructions.lean) | `sudokuTwoSquare`, `sudokuMaxInnerDist_two_left`, `sudokuMaxInnerDist_two_right` (Thm 4.2), `sudokuOddRightSquare`, `sudokuMaxInnerDist_ge_of_odd_right` (Thm 4.4), `fig9Square`, `sudokuMaxInnerDist_three_three`, `sudokuMaxInnerDist_ge_of_odd_mod_four_zero` (Thm 4.8), `sudokuMaxInnerDist_ge_of_odd_mod_four_two` (Thm 4.9), `sudokuMaxInnerDist_five_odd` (Thm 4.11), `sudokuMaxInnerDist_three_odd_or_four` (Thm 4.12) |
| **Section 4**: Algorithm 4.5 for $(2x, 2y)$-Sudoku squares, Example 4.6 (Figure 10), and lower bound | [`EvenEvenSudoku.lean`](Papers/arxiv_2107_06437/EvenEvenSudoku.lean) | `evenEvenEntry`, `evenEvenEntry_one_based`, `isLatinSquare_evenEvenEntry`, `evenEvenSquare`, `isSudoku_evenEvenSquare`, `le_innerDist_evenEvenSquare`, `sudokuMaxInnerDist_ge_of_even_even` (Thm 4.7), `fig10Square`, `fig10Square_innerDist_eq_six` (Ex 4.6) |

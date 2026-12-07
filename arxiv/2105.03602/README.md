# Permanents of $3 \times 3$ Invertible Matrices Modulo $n$ (`arXiv:2105.03602v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Theorem 1 Exponent-Brace Grouping

- **Source location**: `main.tex`, Section 1 (Theorem 1, line 89) and Section 3 (closing display, line 252) in `arXiv:2105.03602v1`.
- **Source statement**: In the $p \nmid x$ branch of Theorem 1 and the concluding display of Section 3, the source LaTeX typesets the numerator as
  $$\frac{p^{8(k-1)[|GL_3(\mathbb{Z}_p)| - g(p, 0)]}}{p - 1},$$
  placing $[|GL_3(\mathbb{Z}_p)| - g(p, 0)]$ inside the exponent braces of $p^{8(k-1)}$.
- **Discrepancy and repair**: From the immediately preceding two-term identity $|GL_3(\mathbb{Z}_{p^k})| = p^{9(k-1)}|GL_3(\mathbb{Z}_p)| = p^{k-1} g(p^k, 0) + (p^k - p^{k-1}) g(p^k, 1)$ together with Theorem 3 ($g(p^k, 0) = p^{8(k-1)} g(p, 0)$), dividing by $p^k - p^{k-1} = p^{k-1}(p - 1)$ gives the intended multiplicative factor outside the exponent:
  $$g(p^k, x) = \frac{p^{8(k-1)}\bigl(|GL_3(\mathbb{Z}_p)| - g(p, 0)\bigr)}{p - 1}.$$
  In addition, the typeclass hypothesis `[NeZero k]` makes explicit the paper's positive-integer convention $k \ge 1$.
- **Formalization**:
  - Repaired formula proved in [`Papers/arxiv_2105_03602/RangeAndLifting.lean`](Papers/arxiv_2105_03602/RangeAndLifting.lean) as `Papers.arxiv_2105_03602.permCount_prime_pow` (and `Papers.arxiv_2105_03602.permCount_prime_pow_one`).

### 2. Section 4 Stratum Table Entry

- **Source location**: `main.tex`, Section 4, summary table (row `"Only one entry in 1st row is zero"`, subcondition `"Only one entry in 2nd row is zero"`, line 268 in `arXiv:2105.03602v1`).
- **Source statement**: The table prints the number of matrices in $G_3(p, 0)$ (for an odd prime $p$) having one zero entry in the first row and one zero entry in the second row as
  $$6p(p-1)^5 + 3p(p-1)^4.$$
- **Discrepancy and repair**: For each of the three positions of the zero in the first row, there are three possible positions for the zero in the second row:
  1. When the zeros in rows 1 and 2 lie in the same column, there are $p^2(p-1)^4$ matrices.
  2. When the zeros in rows 1 and 2 lie in different columns (two choices), there are $p(p-1)^5$ matrices each.

  Summing over all three positions of the zero in the first row gives
  $$3\bigl(p^2(p-1)^4 + 2p(p-1)^5\bigr) = 3p^2(p-1)^4 + 6p(p-1)^5 = 9p(p-1)^5 + 3p(p-1)^4.$$
  The paper's own total display immediately following the itemized list (`main.tex`, line 332) uses the correct sum $3p^2(p-1)^4(p+1) = 3p(p-1)^4 + \bigl(9p(p-1)^5 + 3p(p-1)^4\bigr) + 3p(p-1)^6$ of the three `"Only one entry in 1st row is zero"` subcases.
- **Formalization**:
  - Corrected formula proved in [`Papers/arxiv_2105_03602/PrimeCount.lean`](Papers/arxiv_2105_03602/PrimeCount.lean) as `Papers.arxiv_2105_03602.card_row1_two_row2_two_nz`.
  - Concrete counterexample at $p = 3$ (`|(row1_two_row2_two_nz 3)| = 1008 ≠ 720`) formalized in [`Papers/arxiv_2105_03602/Examples.lean`](Papers/arxiv_2105_03602/Examples.lean) as `Papers.arxiv_2105_03602.erratum_table_row1_two_row2_two_nz_counterexample`.

## Source & Attribution

- **Title**: *Permanents of $3\times3$ Invertible Matrices Modulo $n$*
- **Author(s)**: Ayush Bohra, A. Satyanarayana Reddy
- **Copyright**: Copyright © 2021 Ayush Bohra, A. Satyanarayana Reddy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.03602 (`arXiv:2105.03602v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a complete Lean 4 formalization of Ayush Bohra and A. Satyanarayana Reddy, *Permanents of $3\times3$ Invertible Matrices Modulo $n$* (`arXiv:2105.03602v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

For $n \ge 1$ and $x \in \mathbb{Z}/n\mathbb{Z}$, the paper studies the set
$$G_3(n, x) = \{M \in GL_3(\mathbb{Z}/n\mathbb{Z}) \mid \mathrm{perm}(M) \equiv x \pmod{n}\}$$
and its cardinality $g(n, x) = |G_3(n, x)|$. Every definition, lemma, theorem, worked example, and numerical table in the compiled source (`arXiv:2105.03602v1`) is formalized on canonical Mathlib carriers (`Matrix.GeneralLinearGroup`, `Matrix.permanent`, `Matrix.det`, `ZMod`, `legendreSym`, and `ZMod.chineseRemainder`). See `## Formalization Notes` for two typographical discrepancies in the source preprint (an exponent-brace grouping typo in Theorem 1 and an entry in the Section 4 stratum table) that are repaired in the formalization.

## Module Map

- [`Papers/arxiv_2105_03602.lean`](Papers/arxiv_2105_03602/): Root module re-exporting all six formalization modules below.
- [`Papers/arxiv_2105_03602/Defs.lean`](Papers/arxiv_2105_03602/Defs.lean): Definitions of $G_3(n, x)$ (`permSet`), $g_3(n, x)$ (`permCount`), $G_2(n, x)$ (`permSet2`), $g_2(n, x)$ (`permCount2`), $2 \times 2$ deleted-row/column permanents $P_{ij}$ (`subPerm`), lexicographic strata $G(p^k, x, i, j)$ (`subPermClassSet`, `subPermClassCount`), and $G_{p^k}$ (`primeMultPermSet`); proofs of the Multiplicative Property (MP, `permCount_mul_of_coprime`), Invariance Property (IP, `permCount_prime_pow_mul_unit`, `permCount_prime_pow_pow_mul`, `permCount_prime_pow_unit_eq_one`), the partition identity for $|GL_3(\mathbb{Z}/p^k\mathbb{Z})|$ (`card_GL3_prime_pow_partition`), prime-power group cardinalities (`card_GL3_prime`, `card_GL3_prime_pow`), and base prime counts $g(2, 0) = 0$ (`permCount_two_zero`), $g_2(p, 0) = (p - 1)^3$ (`permCount2_prime_zero`), and $g_2(p, 1) = (p - 1)(p^2 + 1)$ (`permCount2_prime_one`).
- [`Papers/arxiv_2105_03602/RangeAndLifting.lean`](Papers/arxiv_2105_03602/RangeAndLifting.lean): Section 2 and Section 3: explicit witness matrices in the first five nonempty strata (`witnessMat11`–`witnessMat22`), the determinant-subpermanent identity (`subPerm_det_identity`) and emptiness of the remaining four strata (Lemma 5, `subPermClassSet_empty_of_lexLt`), the stratum bijections $\psi_{ij} : G(p^k, 0, i, j) \simeq G(p^k, x, i, j)$ for $p \mid x$ (Lemma 6, `subPermClassSetEquivOfDvd`), the two-value characterization of $g(p^k, x)$ (Theorem 2, `permCount_prime_pow_two_values`), the $p^{9(k-1)}$-to-$1$ mod-$p$ reduction fiber count (`card_primeMultPermSet_eq_lift`), prime-power lifting $g(p^k, 0) = p^{8(k-1)} g(p, 0)$ (Theorem 3, `permCount_prime_pow_zero`), the general prime-power formula for $g(p^k, x)$ (Theorem 1, `permCount_prime_pow`), and $g(p^k, 0, i, j) = p^{8(k-1)} g(p, 0, i, j)$ (`subPermClassCount_prime_pow_zero`).
- [`Papers/arxiv_2105_03602/PrimeCount.lean`](Papers/arxiv_2105_03602/PrimeCount.lean): Section 4 and Subsection 4.1 (Role of Quadratic Residues): partition of $G_3(p, 0)$ into seven row-1 / row-2 zero-pattern strata (`permCount_eq_sum_strata`), exact enumeration of each stratum (`card_row1_one_nz` through `card_row1_three_row2_three_nz`), cross-ratio characterization via the Legendre symbol $\left(\frac{p-3}{p}\right)$ (`crossRatioProp_iff`, `card_crossRatio_solutions`), and Theorem 4 (`permCount_odd_prime_zero`).
- [`Papers/arxiv_2105_03602/SubpermClasses.lean`](Papers/arxiv_2105_03602/SubpermClasses.lean): Subsection 4.2: proofs of Theorem 8, Parts 1–4 (`subPermClassCount_prime_one_one`, `subPermClassCount_prime_one_zero`, `subPermClassCount_prime_zero_two`, `subPermClassCount_prime_zero_one`) and the five-stratum partition sum (`subPermClassCount_prime_zero_sum`).
- [`Papers/arxiv_2105_03602/SubpermClassOneOne.lean`](Papers/arxiv_2105_03602/SubpermClassOneOne.lean): Subsection 4.3 (Independent proof of Part 5 of Theorem 8): constructive five-stratum partition of $G(p, 0, 1, 1)$ (`zeroZeroStratum1Set`–`zeroZeroStratum5Set`), exact cardinality of each stratum (`zeroZeroStratum1Count_eq`–`zeroZeroStratum5Count_eq`), and Theorem 8, Part 5 (`subPermClassCount_prime_zero_zero`).
- [`Papers/arxiv_2105_03602/Examples.lean`](Papers/arxiv_2105_03602/Examples.lean): Worked example (Example 7) for $p = 3, k = 2$ (`example_sec3_base_mem`, `example_sec3_lift3_mem`, `example_sec3_lift6_mem`, `example_sec3_fiber_card`), numerical evaluations for $p \in \{3, 5, 7, 11, 13\}$ (`permCount_three_zero` through `permCount_thirteen_zero`) and composite $n = 15$ (`permCount_fifteen_zero`), the non-solvable $p = 7$ linear system (`example_sec4_seven_no_completion`), the 36-entry Subsection 4.2 table (`table_g_n_0_ij_values`), and the $p = 3$ counterexample for the Section 4 table discrepancy (`erratum_table_row1_two_row2_two_nz_counterexample`).

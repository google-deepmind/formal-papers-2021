# Factorials and Legendre's Three-Square Theorem (`arXiv:2101.01567v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rob Burns, *Factorials and Legendre's three-square theorem* (`arXiv:2101.01567v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and reusable foundational modules in `PaperLib`.

## Formalization Notes

The notes below record minor statement discrepancies encountered while formalizing Rob Burns, *Factorials and Legendre's three-square theorem* (`arXiv:2101.01567v1`, `factorial.tex`) under standard Lean axioms. Both discrepancies occur in intermediate prose explanations inside the Section 2 Remarks and are routinely repaired without affecting any downstream theorem.

### 1. Geometric-Series Upper Index for $\frac{2}{3}(16^k - 1)$ (`factorial.tex:294`, `arXiv:2101.01567v1`)

- **Compiled claim**: In the first infinite family of Section 2 Remarks (`factorial.tex:294`), the binary expansion of $n = \frac{2}{3}(16^k - 1)$ ($k \ge 1$) is written as
  $$(1010)_2 \times \sum_{i = 0}^{k} 16^i.$$
- **Note**: For $k$ blocks of $(1010)_2$, the summation runs over $0 \le i \le k - 1$ rather than $0 \le i \le k$. In particular, at $k = 1$, $\frac{2}{3}(16^1 - 1) = 10$, whereas $10 \sum_{i = 0}^1 16^i = 170$.
- **Counterexample and formalization**:
  - Counterexample (under standard Lean axioms): `Papers.arxiv_2101_01567.errata_two_thirds_sum_upper_index_counterexample` (`Papers/arxiv_2101_01567/Applications.lean`).
  - Adjusted formulation: `Papers.arxiv_2101_01567.two_thirds_sixteen_pow_sub_one_eq_sum`, proving $\frac{2}{3}(16^k - 1) = 10 \sum_{i = 0}^{k - 1} 16^i$ for all $k \in \mathbb{N}$ (matching the analogous expression $(1100)_2 \times \sum_{i = 0}^{2k} 16^i$ for $\frac{4}{5}(16^{2k+1} - 1)$ later on the same line, where $(2k + 1) - 1 = 2k$), together with the full downstream non-three-square result `Papers.arxiv_2101_01567.not_isSumThreeSquares_factorial_two_thirds_sixteen_pow`.

### 2. Behavior of $\gamma = \nu_2(n!)$ under Doubling When $4 \mid n$ (`factorial.tex:296`, `arXiv:2101.01567v1`)

- **Compiled claim**: In the third remark of Section 2 (`factorial.tex:296`), when $4 \mid n$, it is stated that passing from $n$ to $2n$ ("adding a $0$ as the least significant digit") "has no effect on the values of $\gamma$, $\alpha_3$ and $\alpha_5$."
- **Note**: While $\alpha_3(2n) = \alpha_3(n)$ and $\alpha_5(2n) = \alpha_5(n)$ indeed hold whenever $4 \mid n$, Legendre's formula gives $\nu_2((2n)!) = \nu_2(n!) + n$. Thus doubling increases $\gamma$ by $n$, preserving the **parity** $\gamma \bmod 2$ (which is all that enters $Z \pmod 8$ in Equation `(\ref{Z})`) rather than the integer value $\gamma$ itself. For example, at $n = 12$ ($4 \mid 12$ and $12!$ is not a sum of three squares), $\nu_2(24!) = 22 \ne 10 = \nu_2(12!)$.
- **Counterexample and formalization**:
  - Counterexample (under standard Lean axioms): `Papers.arxiv_2101_01567.errata_doubling_gamma_counterexample` (`Papers/arxiv_2101_01567/Applications.lean`).
  - Adjusted formulation: `Papers.arxiv_2101_01567.multiplicity_two_factorial_two_mul` ($\nu_2((2n)!) = \nu_2(n!) + n$) and `Papers.arxiv_2101_01567.even_multiplicity_two_factorial_two_mul_iff`, together with the full downstream congruence and non-three-square invariance results `Papers.arxiv_2101_01567.fourFreePart_two_mul_mod_eight_of_four_dvd` and `Papers.arxiv_2101_01567.not_isSumThreeSquares_factorial_two_mul_of_four_dvd`.

## Source & Attribution

- **Title**: *Factorials and Legendre's three-square theorem*
- **Author(s)**: Rob Burns
- **Copyright**: Copyright © 2021 Rob Burns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01567 (`arXiv:2101.01567v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Axioms**: Every result in `Papers.arxiv_2101_01567` and in the supporting `PaperLib` modules (`PaperLib.NumberTheory.QuadraticForm.ThreeSquares.GaussLegendre` and `PaperLib.NumberTheory.Analytic.BertrandModFour`) is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no incomplete proofs and no external axioms.
- **Empirical Table 1 (``)**: The theoretical uniform-parity proportions for $Z \bmod 8$ ($1/8$ for $\{1, 3, 5, 7\}$, $1/4$ for $\{2, 6\}$, and $0$ for $\{0, 4\}$) are formalized in `Papers.arxiv_2101_01567.proportion_parityResidueModEight_eq`. The empirical sample frequencies over $n \le 1{,}000{,}000$ reported alongside those estimates in Table 1 (`factorial.tex:306-320`) are empirical computational observations rather than mathematical theorems and are not checked by exhaustive enumeration.
- **Source Discrepancies**: Two minor intermediate prose discrepancies in Section 2 Remarks (`factorial.tex:294` and `factorial.tex:296`) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`; all downstream theorems in those remarks hold as stated.

## Module Overview

### `PaperLib` Prerequisites Added
- [`PaperLib/NumberTheory/Analytic/BertrandModFour.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Analytic/BertrandModFour.lean) — Unconditional proof of Erdős's (1935) modulo-$4$ refinement of Bertrand's postulate for $p \equiv 3 \pmod 4$ ($n \ge 7$) and $p \equiv 1 \pmod 4$ ($n \ge 13$) together with exact half-window exception classifications.

### Paper Modules (`Papers.arxiv_2101_01567`)
- [`Papers/arxiv_2101_01567.lean`](Papers/arxiv_2101_01567/) — Root module re-exporting all submodules below.
- [`Introduction.lean`](Papers/arxiv_2101_01567/Introduction.lean) — Section 1 (``): non-squareness of $n!$ for $n > 1$, the sum of two squares theorem (``), Erdős's modulo-$4$ Bertrand theorem (``), Erdős's $\{1!, 2!, 6!\}$ two-squares factorial classification, and Lagrange's four-square theorem for natural numbers and factorials.
- [`BinaryWindows.lean`](Papers/arxiv_2101_01567/BinaryWindows.lean) — Section 2 (lines 89–130): Legendre's three-square theorem (``), unique $2^\gamma Z$ representation (``), binary representations and Legendre's base-$2$ valuation formula (``), and sliding $3$-bit window counts $\alpha_3, \alpha_5, \alpha_7$ (``–``).
- [`ResidueCounts.lean`](Papers/arxiv_2101_01567/ResidueCounts.lean) — Section 2 (lines 132–198): dyadic weights $A(n, x)$, shifted residue counts $A_{i,k}(n)$, residue weight sums $A_i(n)$, the double-counting lemma (``), and modulo-$2$ congruences (``, ``).
- [`MainTheorem.lean`](Papers/arxiv_2101_01567/MainTheorem.lean) — Section 2 (lines 201–271): the main congruence $Z \equiv 3^{\alpha_3(n)} (-1)^{\alpha_5(n)} \pmod 8$ (``), the $4$-free factorization $n! = 4^x Z'$ (``, ``), and the necessary and sufficient parity condition for $n!$ to be a sum of three squares.
- [`Applications.lean`](Papers/arxiv_2101_01567/Applications.lean) — Section 2 Remarks (lines 275–324): the family $2^k + w$ ($k \ge 5, 0 \le w < 8$) with sharpness at $k = 4$, the infinite families $\frac{2}{3}(16^k - 1)$ and $\frac{4}{5}(16^{2k+1} - 1)$, doubling invariance for $4 \mid n$, prefixing $(100100)_2 = 36$, uniform-parity Table 1 proportions, and the two Section 2 formalization notes counterexamples.
- [`Automaton.lean`](Papers/arxiv_2101_01567/Automaton.lean) — Section 3 (``, Figure ``): LSB-first word encodings, the $2$-state $\gamma$-parity DFAO and $3$-state startup extension, the $8$-state steady transitions and $11$-state DFAOs for $\alpha_3$ and $\alpha_5$, the product DFAO (`TauCeti.DFAO.prod`) computing the $4$-free part modulo $8$, the acceptor DFAs, and `Language.IsRegular` proofs.

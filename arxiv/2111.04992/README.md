# Mutually Orthogonal Sudoku Latin Squares and Their Graphs (`arXiv:2111.04992`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sho Kubota, Sho Suda, and Akane Urano, *Mutually orthogonal Sudoku Latin squares and their graphs*.

## Formalization Notes

Notes on two minor statement discrepancies encountered when formalizing `main.tex` (`arXiv:2111.04992`, Sho Kubota, Sho Suda, and Akane Urano, *Mutually orthogonal Sudoku Latin squares and their graphs*).

### 1. Single-Factor Boundary Branches in Theorem 4.5 (`main.tex:602-614`)

- **Source location**: `main.tex`, Section 4.2, lines 602–614 (Theorem 4.5).
- **Description**: Theorem 4.5 states that for distinct primes $p_1, \ldots, p_k$ and non-negative integers $m_1, n_1, \ldots, m_k, n_k$ with $\max(m_i, n_i) > 0$, there exist $f = \min\{\ell(p_1, m_1, n_1), \ldots, \ell(p_k, m_k, n_k)\}$ mutually orthogonal block-permutational Sudoku Latin squares of order $\prod_{i=1}^k p_i^{m_i + n_i}$ of type $(\prod_{i=1}^k p_i^{m_i}, \prod_{i=1}^k p_i^{n_i})$, where
  $$\ell(p, m, n) = \begin{cases} \max\{p^m(p - 1), p^n(p - 1)\} & \text{if } m > 0 \text{ and } n > 0, \\ \max\{p^m(p - 1), p^n - 1\} & \text{if } m > 0 \text{ and } n = 0, \\ \max\{p^m - 1, p^n(p - 1)\} & \text{if } m = 0 \text{ and } n > 0. \end{cases}$$
  When $m > 0$ and $n = 0$, we have $p^n - 1 = 0$ and $p^m(p - 1) \ge p^m > p^m - 1$, so the second branch evaluates to $p^m(p - 1)$, exceeding the universal MOLS upper bound $p^m - 1$ on an order-$p^m$ carrier (for instance, $\ell(2, 1, 0) = 2 > 1$ for order $2$ of type $(2, 1)$). Symmetrically, when $m = 0$ and $n > 0$, the third branch evaluates to $p^n(p - 1) > p^n - 1$. (Table 1 at `main.tex:620-621` already records the sharp counts $f = 1$ for $(2, (1, 2))$ and $f = 2$ for $(3, (1, 3))$.)
- **Formalization & Counterexamples (`Papers/arxiv_2111_04992/Constructions.lean`)**:
  - `printedEll` encodes the verbatim piecewise formula from `main.tex:608-612`.
  - `not_exists_mosls_printedEll_two_one_zero`, `not_exists_mols_of_printedEll_zero_right`, and `not_exists_mols_of_printedEll_zero_left` prove that no mutually orthogonal family of size `printedEll p m n` exists when $m > 0, n = 0$ or $m = 0, n > 0$.
  - `sharpEll` replaces those two single-factor branches with $p^m - 1$ and $p^n - 1$, and `exists_mosls_prod_of_primes` establishes the amended theorem for all $k \ge 1$.

### 2. Eigenvalue Multiplicities in Example 5.4 (`main.tex:886-912`)

- **Source location**: `main.tex`, Section 5, Example 5.4, line 910.
- **Description**: For the order-$6$ Sudoku Latin square $L_1$ of type $(2, 3)$ (`main.tex:888-896`), `main.tex:909` gives
  $$\mathrm{Spec}(A_{L_1}) = \{[17]^1, [-5]^2, [-4]^6, [-2]^{10}, [-1]^2, [1]^4, [2]^6, [4]^2, [5]^3\}.$$
  By Theorem 5.2 (`main.tex:687-702`) with $q = 2, r = 3$, the deleted multiset is $X = \{-2, -r - 2, qr - 2, qr - r - 2\} = \{-2, -5, 4, 1\}$, so subtracting $X$ from $\mathrm{Spec}(A_{L_1})$ decreases the multiplicities of $-5, -2, 1, 4$ by $1$ each, yielding
  $$\mathrm{Spec}(A_{L_2}) = \left\{[17]^1, [-5]^1, [-4]^6, [-2]^9, [-1]^2, [1]^3, [2]^6, [4]^1, [5]^3, \left[\frac{1}{2}\left(-1 \pm \sqrt{45 \pm 4\sqrt{17}}\right)\right]^1\right\}.$$
  In `main.tex:910`, the printed display reads $\{[17]^1, [-5]^2, [-4]^5, [-2]^9, [-1]^2, [1]^4, [2]^5, [4]^1, [5]^3, \ldots\}$, decrementing the multiplicities of $-4$ and $2$ instead of $-5$ and $1$.
- **Formalization & Counterexample (`Papers/arxiv_2111_04992/CycleSwitchingExamples.lean`)**:
  - `spectrumMultiset_moslsGraph_ex53L2` proves the exact spectrum of $G_{L_2}$ with multiplicities `[-5]^1`, `[-4]^6`, `[1]^3`, `[2]^6`.
  - `spectrumMultiset_moslsGraph_ex53L2_ne_printed` proves that `Spec(A_{L_2})` is distinct from the printed multiset in `main.tex:910` (comparing multiplicities at `-5`).

## Source & Attribution

- **Title**: *Mutually orthogonal Sudoku Latin squares and their graphs*
- **Author(s)**: Sho Kubota, Sho Suda, Akane Urano
- **Copyright**: Copyright © 2021 Sho Kubota, Sho Suda, Akane Urano (`arXiv:2111.04992v1`, retained under CC BY 4.0); journal version published in *Graphs and Combinatorics* (2023).
- **Source**: https://arxiv.org/abs/2111.04992 (`arXiv:2111.04992v1`, submitted 2021-11-09); published DOI: https://doi.org/10.1007/s00373-023-02718-9
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, concrete examples, and table entries across Sections 2–5 and Table 1 of `main.tex` (`arXiv:2111.04992`) under standard Lean axioms:

- **Section 2 (Preliminaries)**: spectrum of the 3-vertex path graph, graph equitable partitions and quotient eigenvalue inclusion, eigenvalues and multiplicities of strongly regular graphs, MOLS Hamming graphs, and simultaneous unitary diagonalization of commuting real symmetric matrices.
- **Section 3.1 (Sudoku Latin squares and block-permutational structure)**: permutation matrices, Kronecker characterization of block comparison matrices, Sudoku Latin squares of order `qr` of type `(q, r)`, block-permutational Sudoku Latin squares, transpose and isotopism invariance, and the order-`9` type-`(3, 3)` example.
- **Section 3.2 (MOSLS graphs and their spectra)**: the graph `G_{F, MOSLS}`, adjacency decomposition `A_{F, MOSLS} = A_{F, MOLS} + B`, symbol-relabeling/block-permutation/transpose graph isomorphisms, quotient matrix eigenvalues from the block partition, spectral decomposition of `B`, block-permutational commutation criterion, upper bound `f ≤ qr - max(q, r)`, closed-form MOSLS graph spectrum, and the order-`4` (`f = 2`) and order-`6` (`(2, 3)`) examples.
- **Section 4 & Table 1 (Constructions)**: finite-field construction over `AdjoinRoot f` proving block-permutationality and existence of `max(p^m(p - 1), p^n(p - 1))` MOSLS of type `(p^m, p^n)`, Kronecker product recursive construction for type `(q₁ q₂, r₁ r₂)`, prime-power product theorem (with sharp single-factor boundary correction; see `## Formalization Notes`), and all 18 lower-bound entries of Table 1 (`order ∈ {2, ..., 12}`).
- **Section 5 (Cycle switching)**: general two-row cycle switching on Latin squares, the order-`4` counterexample showing general cycle switching need not preserve the Sudoku property (Remark 5.1), block-row transposition switching on block-permutational Sudoku Latin squares, the rank-`2` adjacency perturbation `A_{L'} - A_L = uvᵀ + vuᵀ`, rank-`2` determinant calculation of the shifted characteristic polynomial and spectrum of `G_{L'}` (Theorem 5.2), non-isomorphism corollary for all `q, r ≥ 2`, and Examples 5.3 (`order = 4`), 5.4 (`order = 6`, with multiplicity correction noted in `## Formalization Notes`), and 5.5 (`order = 9`).

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2111_04992.lean` | Re-exports all 8 submodules under `Papers.arxiv_2111_04992` |
| Section 2 (`main.tex:84-196`) | `Papers/arxiv_2111_04992/Preliminaries.lean` | `IsGraphEquitablePartition`, `roots_quotient_le_spectrumMultiset`, `spectrumMultiset_eq_of_isSRGWith`, `isSRGWith_molsGraph`, `spectrumMultiset_molsGraph`, `molsProj1`, `molsProj2`, `molsProj3`, `exists_unitary_diag_of_isSymm_commute` |
| Section 3.1 (`main.tex:202-253`) | `Papers/arxiv_2111_04992/SudokuSquare.lean` | `IsPermMatrix`, `map_eq_inv_mul_mul_iff_blockComparisonMatrix_eq_kronecker`, `IsSudoku`, `IsBlockPermutational`, `reindexSudoku`, `sudokuTranspose`, `orderNineSudoku` |
| Section 3.2, Part 1 (`main.tex:256-326`) | `Papers/arxiv_2111_04992/MOSLSGraph.lean` | `moslsGraph`, `moslsRangeGraphIso`, `moslsB`, `adjMatrix_moslsGraph_eq_molsAdjMatrixFinset_add_moslsB`, `moslsGraphReindexSymbolIso`, `moslsGraphBlockPermIso`, `moslsGraphSudokuTransposeIso`, `roots_quotient_le_spectrumMultiset_moslsGraph` |
| Section 3.2, Part 2 (`main.tex:328-493`) | `Papers/arxiv_2111_04992/MOSLSSpectrum.lean` | `moslsBProj`, `spectrumMultiset_moslsB`, `commute_molsAdjMatrixFinset_moslsB`, `card_le_mul_sub_max_of_mosls`, `spectrumMultiset_moslsGraph_of_commute`, `spectrumMultiset_moslsGraph_orderFour`, `spectrumMultiset_moslsGraph_orderSix` |
| Section 4 & Table 1 (`main.tex:497-639`) | `Papers/arxiv_2111_04992/Constructions.lean` | `adjoinRootSudoku`, `isBlockPermutational_adjoinRootSudoku`, `exists_mosls_of_prime_pow`, `sudokuProd`, `exists_orthogonal_mosls_mul`, `sharpEll`, `exists_mosls_prod_of_primes`, `exists_mosls_order_two_type_one_two` through `exists_mosls_order_twelve_type_three_four` |
| Section 5, Part 1 (`main.tex:643-832`) | `Papers/arxiv_2111_04992/CycleSwitching.lean` | `cycleSwitchLatinSquare`, `not_isSudoku_remarkCycleSwitchL2`, `blockRowTranspositionSwitch`, `isSudoku_blockRowTranspositionSwitch`, `molsAdjMatrixFinset_blockRowTranspositionSwitch_sub`, `dotProduct_moslsBProj_cycleSwitchVec` |
| Section 5, Part 2 (`main.tex:682-875`) | `Papers/arxiv_2111_04992/CycleSwitchingSpectrum.lean` | `det_add_vecMulVec_add_vecMulVec`, `molsProj_cycleSwitchVec_dichotomy`, `charpoly_moslsGraph_blockRowTranspositionSwitch`, `spectrumMultiset_moslsGraph_blockRowTranspositionSwitch`, `not_isIso_moslsGraph_blockRowTranspositionSwitch` |
| Section 5, Part 3 (`main.tex:876-970`) | `Papers/arxiv_2111_04992/CycleSwitchingExamples.lean` | `ex52L1`, `ex52L2`, `spectrumMultiset_moslsGraph_ex52L2`, `ex53L1`, `ex53L2`, `spectrumMultiset_moslsGraph_ex53L2`, `spectrumMultiset_moslsGraph_ex53L2_ne_printed`, `ex54L2`, `spectrumMultiset_moslsGraph_ex54L2` |

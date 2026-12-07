# Some new symmetric Hadamard matrices (`arXiv:2101.05429v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dragomir Ž. Đoković, *"Some new symmetric Hadamard matrices"* (`arXiv:2101.05429v2`).

## Source & Attribution

- **Title**: *Some new symmetric Hadamard matrices*
- **Author(s)**: Dragomir Ž. Đoković
- **Copyright**: Copyright © 2021 Dragomir Ž. Đoković (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.05429 (`arXiv:2101.05429v2`); DOI: https://doi.org/10.31799/1684-8853-2022-2-2-10; Information and Control Systems (2022) 2 2-10
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic constructions, structural reductions, and all 52 explicit propus difference families from Sections 1, 2, 3, and 4 of `arXiv:2101.05429v2`, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- **Section 1 (Preliminaries & Propus Construction)**: 4-block difference families in finite additive groups, the parameter counting identity $\sum_{i=1}^4 k_i(k_i - 1) = \lambda(v - 1)$, Goethals–Seidel parameter sets and difference families (GSPS/GSDF), block complementation invariance, $G$-invariant matrices (bridged to `Matrix.circulant`), the reverse-identity involution $R$, $\{\pm 1\}$-incidence matrices $A_i$ (bridged to `Finset.IsNegClosed` and `IsSkewSubset`), the Goethals–Seidel Hadamard and skew-Hadamard theorems (`Matrix.IsHadamard`), propus parameter sets (PPS), normalized and exceptional PPSs, propus difference families (PDF), and the propus array $PA$ producing symmetric Hadamard matrices of order $4v$ for both $(s{**})$ and $({**}s)$ symmetry types.
- **Section 2 (Orders 508 and 764)**: Symmetry symbols $(abc)$, multiplier subgroup orbit expansions $HY$ for $H \le (\mathbb{Z}/v\mathbb{Z})^\times$, all 5 pairwise distinct PDFs for $v = 127$ with $H = \{1, 19, 107\}$ (yielding symmetric Hadamard matrices of order $508 = 4 \cdot 127$), and the PDF for $v = 191$ with $H = \{1, 39, 49, 109, 184\}$ (yielding a symmetric Hadamard matrix of order $764 = 4 \cdot 191$).
- **Section 3 (Small Orders & Undecided List)**: Explicit symmetric Hadamard matrix of order $236 = 4 \cdot 59$ from the $v = 59$ propus difference families (resolving $v = 59$ alongside $v = 127, 191$).
- **Section 4 (PPSs and PDFs for Odd $53 < v \le 63$)**: Half-range compression $X' = X \cap \{1, \dots, (v-1)/2\}$ for odd $v$, unique reconstruction of skew and symmetric blocks from $X'$ and parity of $|X|$, Example 1 ($v = 55$, $k_1 = 27$), Conjecture 1 (`PropusExistenceConjecture`), all 46 explicit PDFs across $v \in \{55, 57, 59, 61, 63\}$ (including Turyn and XXSW series members, multiplier subgroup invariances, and dual swaps), and complete verification of Conjecture 1 for every odd $v$ with $53 < v \le 63$.

## Module Structure

- [`Papers/arxiv_2101_05429.lean`](Papers/arxiv_2101_05429/Umbrella.lean): Root umbrella module re-exporting all submodules and proving `propusExistenceConjecture_53_lt_le_63`.
- [`Papers/arxiv_2101_05429/Basic.lean`](Papers/arxiv_2101_05429/Basic.lean): Section 1 difference families, GSPS/GSDF, complementation, $G$-invariant matrices, reverse-identity matrix $R$, $\{\pm 1\}$-blocks, and Goethals–Seidel Hadamard and skew-Hadamard arrays.
- [`Papers/arxiv_2101_05429/Propus.lean`](Papers/arxiv_2101_05429/Propus.lean): PPSs, PDFs, the propus array $PA$ and symmetric Hadamard theorems, symmetry symbols $(abc)$, multiplier subgroup orbit unions, half-range compression $X'$ and unique reconstruction, Conjecture 1, and difference-histogram verification on `ZMod v`.
- [`Papers/arxiv_2101_05429/Orders508And764.lean`](Papers/arxiv_2101_05429/Orders508And764.lean): Section 2 multiplier subgroups and 6 explicit PDFs for $v = 127$ (5 families) and $v = 191$ (1 family), constructing symmetric Hadamard matrices of orders $508$ and $764$.
- [`Papers/arxiv_2101_05429/SmallOrders55To59.lean`](Papers/arxiv_2101_05429/SmallOrders55To59.lean): Section 4 Example 1, all 24 explicit PDFs for $v \in \{55, 57, 59\}$, symmetric Hadamard matrix of order $236$, and exhaustive verification of Conjecture 1 at $v = 55, 57, 59$.
- [`Papers/arxiv_2101_05429/SmallOrders61To63.lean`](Papers/arxiv_2101_05429/SmallOrders61To63.lean): Section 4 all 22 explicit PDFs for $v \in \{61, 63\}$ and exhaustive verification of Conjecture 1 at $v = 61, 63$.

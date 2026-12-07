# Bottleneck Stability of Persistence Diagrams (`arXiv:2103.10723`, `v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Primoz Skraba and Katharine Turner, *Notes on an Elementary Proof for the Stability of Persistence Diagrams* (`arXiv:2103.10723`, `v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2103_10723`.

## Source & Attribution

- **Title**: *Notes on an Elementary Proof for the Stability of Persistence Diagrams*
- **Author(s)**: Primoz Skraba, Katharine Turner
- **Copyright**: Copyright © 2021 Primoz Skraba, Katharine Turner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.10723 (`arXiv:2103.10723v1`, `v1`); arXiv math.AT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate lemmas, exercises, and theorems of `notes.tex` (`arXiv:2103.10723`, `v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Setup, Algorithmic Persistence Diagrams, Exercises 1.1–1.2, Facts (1)–(3))**:
  - Finite simplicial complexes `PreAbstractSimplicialComplex V` (`hK : K.faces.Finite`), sublevel downward-closure characterization (`sublevel_downwardClosed_iff_isFaceMonotone`), and supremum norm $\|f_0 - f_1\|_\infty$ (`supNormDiff`).
  - Left-to-right column reduction of the ordered $\mathbb{Z}/2\mathbb{Z}$ boundary matrix (`orderedBoundaryMatrix`, `reducedBoundaryMatrix`), finite pivot pairs `FinitePivotPair`, essential (unpaired) classes `EssentialPivot`, and pivot maps $\mathrm{piv}_b, \mathrm{piv}_d$ (Fact (1)).
  - Invariance of the number of finite persistence pairs (`boundaryRank K hK`), essential classes, and total diagram points across all filtration functions on a fixed finite complex $K$ (Exercise 1.1).
  - Invariance of the persistence diagram under unchanged simplex orderings (Fact (2)) and under arbitrary tie-breaking extensions of a partial order to a total order (Fact (3), `orderedFullBottleneckDist_eq_zero_of_compatibleWith`, `orderedFiniteBottleneckDist_eq_zero_of_compatibleWith`, `diagBottleneckDist_finiteDiagram_eq_zero_of_compatibleWith`).
  - Bijection $L^\infty$ bottleneck distance (`finiteBottleneckDist`, `fullBottleneckDist`) and comparison with the diagonal-padded $L^\infty$ bottleneck distance (Exercise 1.2, `diagBottleneckDist_le_finiteBottleneckDist`).
- **Section 2 (Linear Interpolation, Lemmas 2.1–2.2, Exercises 2.1–2.2, Theorem 1.1)**:
  - Linear interpolation $f_t = (1 - t) f_0 + t f_1$, face-monotonicity for all $t \in [0, 1]$ (Exercise 2.1, `isFaceMonotone_lerp`), and exact scaling $\|f_\alpha - f_\beta\|_\infty = |\beta - \alpha| \|f_0 - f_1\|_\infty$ (`supNormDiff_lerp`).
  - Finiteness and $\binom{n}{2}$ upper bound on interpolation crossing times under Assumption 2.1 (`HasUniqueValues`, Lemma 2.1, `finite_crossingSet`, `ncard_crossingSet_le`).
  - Constant-order interval stability across arbitrary compatible endpoint orderings both with uniqueness at an interior point (Lemma 2.2, `orderedFullBottleneckDist_lerp_le_of_hasUniqueValues`, `orderedFiniteBottleneckDist_lerp_le_of_hasUniqueValues`) and without uniqueness via midpoint tie-breaking (Exercise 2.2, `orderedFullBottleneckDist_lerp_le_of_orderConstantOn`).
  - Main Bottleneck Stability Theorem (`thm:main`): proved under Assumption 2.1 by subdividing $[0, 1]$ at the sorted crossing times $0 = t_0 < t_1 < \dots < t_{k+1} = 1$ and telescoping via the triangle inequality (`fullBottleneckDist_stability_of_hasUniqueValues`, `finiteBottleneckDist_stability_of_hasUniqueValues`), and extended unconditionally to arbitrary face-monotone functions and compatible orderings via infinitesimal tie-breaking perturbation (`orderedFullBottleneckDist_stability`, `fullBottleneckDist_stability`, `finiteBottleneckDist_stability`, and diagonal-padded corollary `diagBottleneckDist_stability`).

## Module Structure

- [`Papers/arxiv_2103_10723.lean`](Papers/arxiv_2103_10723/): top-level export module for `Papers.arxiv_2103_10723`.
- [`Papers/arxiv_2103_10723/FiltrationOrder.lean`](Papers/arxiv_2103_10723/FiltrationOrder.lean): Section 1 setup, sublevel downward-closure characterization, `supNormDiff`, linear interpolation `lerp`, Exercise 2.1, `SimplexOrdering`, `canonicalOrdering`, and Assumption 2.1 (`HasUniqueValues`).
- [`Papers/arxiv_2103_10723/AlgorithmicDiagram.lean`](Papers/arxiv_2103_10723/AlgorithmicDiagram.lean): ordered $\mathbb{Z}/2\mathbb{Z}$ boundary matrix, column reduction, `FinitePivotPair`, `EssentialPivot`, `DiagramPoint`, Exercise 1.1, and Facts (1)–(3).
- [`Papers/arxiv_2103_10723/Stability.lean`](Papers/arxiv_2103_10723/Stability.lean): bottleneck distances, Exercise 1.2, Lemma 2.1 (`lem:finite`), Lemma 2.2 (`lem:easy`), Exercise 2.2, Theorem 1.1 (`thm:main`), non-vacuity witness on a filled 2-simplex, and real-carrier Definition 1.2 counterexample (`literalPrintedDef12_neg_on_edgeComplex`).
- [Formalization Notes](#formalization-notes): formalization notes on typographical discrepancies in Definition 1.2 and Lemma 2.2.

## Formalization Notes

1. **Definition 1.2 (`notes.tex:42-45`, `arXiv:2103.10723` `v1`) — Typographical Discrepancy in the Bottleneck Cost Formula**
   - **Source text**: Definition 1.2 prints
     $$d_B(\mathrm{Dgm}(f_0), \mathrm{Dgm}(f_1)) = \inf_{\pi \in \mathrm{bijections}} \max_{p \in \mathrm{Dgm}(f_0)} \max\{b(p) - d(\pi(p)), b(p) - d(\pi(p))\},$$
     omitting absolute values and repeating $b(p) - d(\pi(p))$ in place of $\max\{|b(p) - b(\pi(p))|, |d(p) - d(\pi(p))|\}$ (the planar $L^\infty$ bijection matching cost that the authors themselves write in Lemma 2.2, `notes.tex:139`).
   - **Counterexample**: On a finite simplicial complex consisting of a single edge $\{0, 1\}$ with filtration $f_0 = f_1$ assigning $f_0(\{0\}) = 0$, $f_0(\{1\}) = 1$, and $f_0(\{0, 1\}) = 2$, the algorithmic persistence diagram has one finite persistence pair $p = (1, 2)$ and $\|f_0 - f_1\|_\infty = 0$. Under the unique bijection $\pi = \mathrm{id}$, the literal printed expression evaluates to $b(p) - d(p) = 1 - 2 = -1 < 0$, violating nonnegativity and reflexivity $d_B(\mathrm{Dgm}(f_0), \mathrm{Dgm}(f_0)) = 0$.
   - **Lean verification**: Verified end-to-end on the single-edge simplicial complex `edgeComplex : PreAbstractSimplicialComplex (Fin 2)` in `Papers.arxiv_2103_10723.literalPrintedDef12_neg_on_edgeComplex` (and directly on the single-point diagram `![(1, 2)]` in `Papers.arxiv_2103_10723.literalPrintedDef12_neg_on_singlePoint`, both in `Papers/arxiv_2103_10723/Stability.lean`), and formalized using the planar $L^\infty$ distance $\max\{|b(p) - b(\pi(p))|, |d(p) - d(\pi(p))|\}$ (`AlgebraicTopology.bijectionBottleneckDist dist`).

2. **Lemma 2.2 Proof (`notes.tex:146`, `arXiv:2103.10723` `v1`) — Minor Typographical Notation Note**
   - **Source text**: The display equation on line 146 writes $\max\{|f_a(\mathrm{piv}_b(p)) - f_b(\mathrm{piv}_b(\mathbf{M}(p)))|, f_a(\mathrm{piv}_d(p)) - f_b(\mathrm{piv}_d(\mathbf{M}(p)))|\}$, omitting the opening vertical bar `|` on the second absolute value (present on line 139 as `|d(p) - d(\mathbf{M}(p))|`).
   - **Formalization note**: Formalized with absolute values on both birth and death coordinate differences in `Papers.arxiv_2103_10723.orderedFullBottleneckDist_self_ordering_le` (`Papers/arxiv_2103_10723/Stability.lean`).

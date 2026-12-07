# Formalization of *Upper bounds on the average number of colors in the non-equivalent colorings of a graph* (`arXiv:2105.01120v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Target source: Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, Pierre Hauweele,
*Upper bounds on the average number of colors in the non-equivalent colorings of a graph*,
`arXiv:2105.01120v1` (`avcolUB.tex`, submitted `2021-05-03`; DOI
`10.1007/s00373-023-02637-9`).

None. Every compiled theorem, proposition, lemma, corollary, table entry, figure example, and
explicit counterexample in `avcolUB.tex` formalized directly under
standard Lean axioms without statement modifications or formalization notes (noting only the standard standing
nonempty-graph convention where relevant, with both nonempty and unrestricted `Finset.range` /
`n ≠ 4` generalizations recorded in the Lean modules).

## Source & Attribution

- **Title**: *Upper bounds on the average number of colors in the non-equivalent colorings of a graph*
- **Author(s)**: Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, Pierre Hauweele
- **Copyright**: Copyright © 2021 Alain Hertz, Hadrien Mélot, Sébastien Bonte, Gauvain Devillez, Pierre Hauweele (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01120 (`arXiv:2105.01120`); DOI: https://doi.org/10.1007/s00373-023-02637-9; Springer Mathematics Journals (Rank #176)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a complete formalization of `avcolUB.tex`
(`arXiv:2105.01120v1`, submitted `2021-05-03`; later published in *Graphs and Combinatorics*, DOI
`10.1007/s00373-023-02637-9`) proved entirely **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. All declarations live
inside `namespace Papers.arxiv_2105_01120`.

Every compiled mathematical definition, table entry, figure example, lemma, proposition, theorem,
corollary, proof, and the Section 5 counterexample in `avcolUB.tex`
is formalized faithfully on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`SimpleGraph`, `SimpleGraph.Iso`, `SimpleGraph.maxDegree`, `SimpleGraph.cycleGraph`,
`SimpleGraph.pathGraph`, `SimpleGraph.sum`, `SimpleGraph.disjointUnion`, `SimpleGraph.IsSimplicial`,
`SimpleGraph.mergeVertices`, `SimpleGraph.tailTriangleGraph`, `SimpleGraph.colorPartitionCount`,
`SimpleGraph.graphicalBell`, `SimpleGraph.graphicalTwoBell`, `SimpleGraph.avgColorCount`). The
non-theorem PHOEG computational enumeration remark over all more than one billion graphs of order
`≤ 11` in Section 5 is out of scope as a computational search remark, while the concrete order-`10`,
maximum-degree-`3` counterexample comparing $\overline{\mathsf{C}}_6 \cup \mathsf{K}_4$ against
$2\mathsf{K}_4 \cup \mathsf{K}_2$ is proved unconditionally with exact rational values.

## Module Structure

- [`Papers/arxiv_2105_01120.lean`](Papers/arxiv_2105_01120/): Root module re-exporting all results
  of the paper (`Papers.arxiv_2105_01120`).
- [`Basic.lean`](Papers/arxiv_2105_01120/Basic.lean): Replicated disjoint union `replicateGraph`, the maximum-degree-`2`
  extremal family `deltaTwoExtremalGraph` ($\mathsf{U}_n$, Section 4), Section 2 `pathGraph 4`
  invariants (`pathGraph_four_invariants`, Figure 1 / `P4.eps`), deletion–contraction and
  addition–contraction identities (`colorPartitionCount_delete_edge`,
  `colorPartitionCount_add_edge`, `graphicalBell_and_twoBell_delete_edge`,
  `graphicalBell_and_twoBell_add_edge`, Eqs. (1)–(4)), Propositions 3.1–3.4
  (`avgColorCount_deleteEdges_lt_of_isSimplicial`, `avgColorCount_sum_lt_of_cross_mul`,
  `avgColorCount_lt_of_linear_comb`, `avgColorCount_sum_pathGraph_lt_cycleGraph`,
  `avgColorCount_sum_pathGraph_lt_cycleGraph_of_nonempty_or_ne_four`), and the complete-graph
  addition formula (`colorPartitionCount_sum_top_eq_sum`, Eq. `eq_addingKr`).
- [`CycleRecurrences.lean`](Papers/arxiv_2105_01120/CycleRecurrences.lean): Lemmas 3.6–3.9 covering the cycle recurrence
  (`cycleGraph_colorPartitionCount_succ`), the signed cycle-plus-triangle recurrence
  (`cycleGraph_sum_triangle_colorPartitionCount_rec`), the tail-triangle $\mathsf{Q}_n$ comparison
  (`colorPartitionCount_tailTriangleGraph_six`, `cycleGraph_sum_triangle_eq_tailTriangleGraph`),
  and cycle monotonicity inequalities for `9 ≤ n` (`cycleGraph_colorPartitionCount_lt_succ_of_le`,
  `three_mul_cycleGraph_pred_lt`, `eight_mul_cycleGraph_three_lt_four`).
- [`CycleReduction.lean`](Papers/arxiv_2105_01120/CycleReduction.lean): Cross-product determinant `cycleReduceDiff` and
  Lemma 4.5 (`avgColorCount_sum_cycleGraph_lt_sub_three_add_three`) proving
  $\mathcal{A}(G \cup \mathsf{C}_n) < \mathcal{A}(G \cup \mathsf{C}_{n-3} \cup \mathsf{C}_3)$ for
  all `6 ≤ n` and every finite simple graph `G`.
- [`TableInequalities.lean`](Papers/arxiv_2105_01120/TableInequalities.lean): All 19 `colorPartitionCount` lookup tables of
  Table 1 (`colorPartitionCount_C3_sum_K2` through `colorPartitionCount_two_C5`), Lemma 3.5
  (`eleven_inequalities` and all eleven strict comparisons), and the Section 5 order-`10`,
  maximum-degree-`3` counterexample (`avgColorCount_compl_cycleGraph_six_sum_K4`,
  `avgColorCount_two_K4_sum_K2`, `order_and_maxDegree_compl_cycleGraph_six_sum_K4`,
  `order_and_maxDegree_two_K4_sum_K2`, `concluding_counterexample_order_ten_maxDegree_three`).
- [`CompleteGraphSums.lean`](Papers/arxiv_2105_01120/CompleteGraphSums.lean): Step recurrences, Lemma 4.6
  (`graphicalBell_sum_complete_two`, `graphicalTwoBell_sum_complete_two`,
  `graphicalBell_sum_complete_three`, `graphicalTwoBell_sum_complete_three` and `*_range` forms),
  Lemma 4.7 (`graphicalBell_sum_complete_three_one`, `graphicalTwoBell_sum_complete_three_one` and
  `*_range` forms), and the `C₄` decomposition (`colorPartitionCount_sum_cycleGraph_four`,
  `graphicalBell_sum_cycleGraph_four`, `graphicalTwoBell_sum_cycleGraph_four`).
- [`TriangleSquare.lean`](Papers/arxiv_2105_01120/TriangleSquare.lean): Exact base evaluations for $p \in \{0, 1\}$,
  `colorPartitionCount_triangles_three_lt_four`, and Theorem 4.8 (`avgColorCount_triangles_comparison`,
  comparing $p\mathsf{K}_3 \cup \mathsf{C}_4$ against $(p + 1)\mathsf{K}_3 \cup \mathsf{K}_1$).
- [`ComponentSplit.lean`](Papers/arxiv_2105_01120/ComponentSplit.lean): Connected component classification for degree
  at most `2` (`isTree_of_connected_of_degree_le_two_of_not_isRegularOfDegree`,
  `nonempty_iso_pathGraph_of_connected_of_degree_le_two`,
  `connected_degree_le_two_iso_cycleGraph_or_pathGraph`), component-splitting and
  replicated-assembly isomorphisms (`splitOneComponentIso`, `splitTwoComponentsIso`,
  `nonempty_iso_replicateGraph_of_forall_component_iso`,
  `nonempty_iso_replicateGraph_sum_of_forall_ne_component_iso`), and strict path merging
  (`avgColorCount_sum_pathGraph_sum_pathGraph_lt`).
- [`MaxDegreeBounds.lean`](Papers/arxiv_2105_01120/MaxDegreeBounds.lean): Theorem 4.1
  (`avgColorCount_le_card_and_eq_iff_iso_top`), Corollary 4.2
  (`avgColorCount_le_card_of_maxDegree_eq_sub_one`), the Hertz–Mélot (2016) lower bound
  `graphicalBell_ge_card_of_maxDegree_eq_sub_two` and Theorem 4.3
  (`avgColorCount_le_of_maxDegree_eq_sub_two`), and Theorem 4.4
  (`avgColorCount_le_of_maxDegree_eq_one`).
- [`DeltaTwoBound.lean`](Papers/arxiv_2105_01120/DeltaTwoBound.lean): Theorem 4.9
  (`avgColorCount_le_deltaTwoExtremalGraph_of_maxDegree_eq_two`) establishing the tight upper bound
  $\mathcal{A}(G) \le \mathcal{A}(\mathsf{U}_n)$ and uniqueness up to isomorphism for every finite
  simple graph of order `3 ≤ n` and maximum degree `2`.
- `## Formalization Notes`: Formalization notes (`None.`).

# Formalization of arXiv:2108.07297 — *$K_4$-free graphs have sparse halves*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional, `sorry`-free Lean 4 formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) of Christian Reiher, *$K_4$-free graphs have sparse
halves* (`arXiv:2108.07297v2`, revised 2022-11-14; published in *Bulletin of the London
Mathematical Society* 55 (2023), no. 3, 1178–1195), resolving Erdős's sparse halves conjecture for
$K_4$-free graphs.

## Formalization Notes

All 18 theorem-like statements across Sections 1–4 of the paper are formalized faithfully under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no substantive divergences.
Minor domain clarifications made explicit in the Lean statements:

- **Lemma 2.2** (`SimpleGraph.CliqueFree.exists_disjoint_isIndepSet_local_density` in
  `PaperLib.Combinatorics.RamseyTuran.LocalDensity`): the paper states "for some natural number
  $m \le n$" using the combinatorics convention $m \ge 1$; the Lean statement makes `1 ≤ m`
  explicit (sharpness at $m = 0$ is witnessed by `SimpleGraph.local_density_sharpness_zero`).
- **Lemma 2.4** (`SimpleGraph.CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub`): formalized both
  for real thresholds $q \ge \frac{2}{9} m^2$ and for natural-number thresholds
  (`SimpleGraph.CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub_nat`).
- **Liu–Ma lower bound** (`Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_edgeFinset_gt_sq_div_four`):
  explicitly assumes `0 < Fintype.card V` (sharpness at $n = 0$ is witnessed by
  `Papers.arxiv_2108_07297.isSparseHalvesExtremal_fin_zero_not_gt_sq_div_four`), whereas Lemma 3.2
  (`card_edgeFinset_ge_seven_div_24`) and Theorem 1.1 (`sparse_halves_main`) hold for all $n \ge 0$,
  including $n = 0$.

## Source & Attribution

- **Title**: *$K_4$-free graphs have sparse halves*
- **Author(s)**: Christian Reiher
- **Copyright**: Copyright © 2022 Christian Reiher (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07297 (`arXiv:2108.07297v2`, submitted 2021-08-16, revised 2022-11-14); DOI: https://doi.org/10.1112/blms.12782; *Bulletin of the London Mathematical Society* 55 (2023), no. 3, 1178–1195
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

Every definition, lemma, proposition, claim, corollary, and theorem of `arXiv:2108.07297v2` is
formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms or external theorem assumptions:

1. **Ramsey–Turán and local-density prerequisites (`PaperLib.Combinatorics.RamseyTuran`)**:
   - **Vertex isolation (`Symmetrization.lean`)**: bipartite matchings between disjoint vertex
     classes (`SimpleGraph.Subgraph.IsBipartiteMatchingBetween`,
     `SimpleGraph.Subgraph.IsMaxBipartiteMatchingBetween`) and the Łuczak–Polcyn–Reiher isolating
     lemma (Lemma 2.3, `SimpleGraph.indepNum_isolateSet_sdiff_verts_eq`).
   - **Subset averaging (`SubsetEdges.lean`)**: induced-edge and cut-edge decompositions, induced
     Turán/Mantel and triangle-free independent-set bounds, and `Finset.powersetCard` double-counting
     and split-union averaging inequalities.
   - **Triangle-free local density (`LocalDensity.lean`)**: Reiher's two-independent-set local
     density lemma (Lemma 2.2, `SimpleGraph.CliqueFree.exists_disjoint_isIndepSet_local_density`)
     and the Liu–Ma global edge lower bound (Lemma 2.4,
     `SimpleGraph.CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub`) generalized to real thresholds
     $q \ge \frac{2}{9} m^2$, together with sharpness and tightness witnesses on `⊥`,
     `cycleGraph 4`, and `turanGraph 6 2`.
2. **Self-contained proof of Liu–Ma's $e(G) > \frac{1}{4} v(G)^2$ bound and density stability
   (`Papers/arxiv_2108_07297/Density.lean`)**:
   - Proves `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_edgeFinset_gt_sq_div_four`
     directly under standard Lean axioms via maximum-degree dichotomy, split-union averaging on
     neighborhoods, convex degree averaging, and triangle double-counting, then deduces Reiher's
     $e(G) \ge \frac{7}{24} v(G)^2$ bound (Lemma 3.2), the neighborhood stability inequality
     (Lemma 2.9), two-independent-set and maximum-degree upper bounds (Lemma 3.3), and
     three-independent-set stability (Lemma 4.1).
3. **Partition edge bounds, `2`-blow-up parity reduction, and full extremal characterization
   (`Basic.lean`, `Partitions.lean`, `Parity.lean`, `MainTheorem.lean`)**:
   - Formalizes the canonical `V × Bool` `2`-blow-up parity reduction (Subsection 2.1),
     partition edge lower bounds (Lemma 4.2 and Lemma 4.3), Proposition 2.1 with all three internal
     claims in Section 4 (Claims 4.4, 4.5, and 4.6), Theorem 1.1, the bidirectional `iff`
     characterization
     (`Papers.arxiv_2108_07297.isSparseHalvesExtremal_iff_six_dvd_and_iso_turanGraph`), and the
     sparse halves theorem for $K_4$-free graphs
     (`Papers.arxiv_2108_07297.exists_half_card_edgeFinset_le`).

## Source-to-Lean Correspondence

All paper-specific declarations reside in `namespace Papers.arxiv_2108_07297` and are re-exported
by `Papers/arxiv_2108_07297.lean`.

| Paper Item (`arXiv:2108.07297v2`) | Primary Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Abstract | `Papers/arxiv_2108_07297/MainTheorem.lean` | `Papers.arxiv_2108_07297.exists_half_card_edgeFinset_le` |
| Theorem 1.1 | `Papers/arxiv_2108_07297/MainTheorem.lean` | `Papers.arxiv_2108_07297.sparse_halves_main`, `Papers.arxiv_2108_07297.isSparseHalvesExtremal_iff_six_dvd_and_iso_turanGraph`, `Papers.arxiv_2108_07297.exists_half_card_edgeFinset_lt_of_not_turan` |
| Extremal graph definition (Section 1) | `Papers/arxiv_2108_07297/Basic.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal`, `Papers.arxiv_2108_07297.isSparseHalvesExtremal_turanGraph_six_mul` |
| Proposition 2.1 & Section 4 Claims 4.4, 4.5, 4.6 | `Papers/arxiv_2108_07297/MainTheorem.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.three_dvd_card_and_nonempty_iso_turanGraph_of_even` |
| Subsection 2.1 (Parity) | `Papers/arxiv_2108_07297/Parity.lean` | `Papers.arxiv_2108_07297.twoBlowup`, `Papers.arxiv_2108_07297.twoBlowup_cliqueFree`, `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.twoBlowup_of_odd`, `Papers.arxiv_2108_07297.not_isSparseHalvesExtremal_of_odd`, `Papers.arxiv_2108_07297.sparse_halves_main_of_even` |
| Lemma 2.2 | `PaperLib/Combinatorics/RamseyTuran/LocalDensity.lean` | `SimpleGraph.CliqueFree.exists_disjoint_isIndepSet_local_density`, `SimpleGraph.CliqueFree.three_mul_card_le_four_mul_of_local_density`, `SimpleGraph.local_density_sharpness_zero` |
| Lemma 2.3 | `PaperLib/Combinatorics/RamseyTuran/Symmetrization.lean` | `SimpleGraph.indepNum_isolateSet_sdiff_verts_eq` |
| Lemma 2.4 | `PaperLib/Combinatorics/RamseyTuran/LocalDensity.lean` | `SimpleGraph.CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub`, `SimpleGraph.CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub_nat` |
| Corollary 2.5 | `Papers/arxiv_2108_07297/Density.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_edgeFinset_induce_ge_of_cliqueFree_three`, `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_edgeFinset_induce_neighborFinset_ge`, `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.exists_disjoint_isIndepSet_subset_neighborFinset` |
| Lemma 2.6 & Corollary 2.7 | `Papers/arxiv_2108_07297/Basic.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_edgeFinset_induce_ge_small`, `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.indepNum_le_card_div_three` |
| Fact 2.8 | `Papers/arxiv_2108_07297/Basic.lean` | `Papers.arxiv_2108_07297.sparseHalvesQuad`, `Papers.arxiv_2108_07297.sparseHalvesQuad_sq_div_ge` |
| Lemma 2.9 | `Papers/arxiv_2108_07297/Density.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.sq_card_edgeFinset_induce_neighborFinset_ge` |
| Lemma 3.1 | `Papers/arxiv_2108_07297/Basic.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.cutEdgeCount_le_card_edgeFinset_sub` |
| Lemma 3.2 & Liu–Ma $e(G) > \frac{1}{4} v(G)^2$ | `Papers/arxiv_2108_07297/Density.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_edgeFinset_gt_sq_div_four`, `Papers.arxiv_2108_07297.isSparseHalvesExtremal_fin_zero_not_gt_sq_div_four`, `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_edgeFinset_ge_seven_div_24` |
| Lemma 3.3 | `Papers/arxiv_2108_07297/Density.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_add_card_le_two_mul_gamma`, `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.degree_le_three_halves_gamma_add_sixth` |
| Lemma 4.1 | `Papers/arxiv_2108_07297/Density.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.exists_three_disjoint_isIndepSet_sum_ge`, `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.one_sub_two_mul_gamma_pos`, `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.exists_three_disjoint_isIndepSet_mul_ge` |
| Lemma 4.2 & Lemma 4.3 | `Papers/arxiv_2108_07297/Partitions.lean` | `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_edgeFinset_ge_of_three_indep_partition`, `Papers.arxiv_2108_07297.IsSparseHalvesExtremal.card_edgeFinset_ge_of_almost_indep_partition` |

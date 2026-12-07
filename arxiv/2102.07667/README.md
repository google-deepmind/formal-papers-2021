# Ban–Linial's Conjecture and treelike snarks (`arxiv-2102.07667`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jean Paul Zerafa, *"Ban–Linial's Conjecture and treelike snarks"*, `arXiv:2102.07667v2` (*Journal of Graph Theory*, 2022, DOI: `10.1002/jgt.22837`), proving that every treelike snark admits a $2$-bisection under standard Lean axioms.

## Main Results & Source Correspondence

| Source item (`Manuscript.tex`) | Lean declaration | Module |
| --- | --- | --- |
| Conjecture (``, L45–47) | `Papers.arxiv_2102_07667.BanLinialConjecture`, `SimpleGraph.banLinialConjecture_iff_fintype` | `MainTheorem.lean`, `PaperLib/Combinatorics/InternalPartition/MonochromaticBisection.lean` |
| Petersen obstruction (L45–47, L55–57) | `SimpleGraph.not_hasKBisection_two_petersenGraph` | `PaperLib/Combinatorics/InternalPartition/MonochromaticBisection.lean` |
| Multipoles, $k$-poles, joining & Petersen $4$-pole (L64–76, Fig. 1) | `Multipole`, `Multipole.IsKPole`, `Multipole.joinDanglingEdges`, `Multipole.joinDanglingToVertex`, `petersenFourPole`, `exists_petersenPoleIso_of_adj` | `Multipole.lean` |
| Plane Halin graphs, cubic Halin graphs, consecutive & near leaves (L78–87) | `HalinGraph`, `CubicHalinGraph`, `HalinGraph.AreConsecutiveLeaves`, `HalinGraph.AreNearLeaves`, `CubicHalinGraph.exists_near_leaves` | `HalinGraph.lean` |
| Treelike snarks & snark properties (L51, L79–87) | `CubicHalinGraph.treelikeSnark`, `CubicHalinGraph.isSnark_treelikeSnark`, `IsSnark`, `IsTreelikeSnark`, `IsTreelikeSnark.isSnark` | `TreelikeSnark.lean` |
| Petersen $4$-pole $2$-colouring classification: Types A, B, C (L89–116, Figs. 2–4) | `allOneBalanced`, `allTwoBalanced`, `ijBalancedPoleColoring`, `unbalancedPoleColoring`, `hasPoleMonochromaticProp_iff` | `PetersenPoleColoring.lean` |
| Base case: $34$-vertex windmill treelike snark (L124–130, Fig. 5) | `hasKBisection_two_treelikeSnark_of_card_internalVert_eq_one`, `windmill_isSnark_and_hasKBisection_two` | `WindmillBase.lean`, `HalinWitnesses.lean`, `MainTheorem.lean` |
| Inductive planar near-leaf pruning $G \to G'$ (L131–140, Fig. 6) | `CubicHalinGraph.pruneNearLeaves`, `CubicHalinGraph.card_internalVert_pruneNearLeaves` | `HalinPruningMap.lean`, `HalinPruning.lean` |
| Inductive colouring extension Cases I–V (L142–171) | `ExtensionSpec`, `treelikeSnark_hasKBisection_of_spec`, `exists_two_bisection_of_prune` | `ExtensionSpecBase.lean`, `ExtensionSpec.lean`, `InductionStep.lean` |
| **Theorem 1** (``, L119–171) | `Papers.arxiv_2102_07667.main_theorem`, `Papers.arxiv_2102_07667.main_theorem_hasTwoBisection`, `Papers.arxiv_2102_07667.treelikeSnark_confirms_banLinial` | `MainTheorem.lean` |

## Module Structure

- `Papers/arxiv_2102_07667.lean` — Umbrella module re-exporting the entire formalization.
- `Papers/arxiv_2102_07667/Multipole.lean` — Two-colourings (`VertexColor`), multipoles, dangling-edge join operations, the Petersen $4$-pole, its $D_4$ symmetries, canonical isomorphism with the Petersen graph minus any adjacent pair `(s, t)`, and proper $3$-edge-colouring boundary-pair equality.
- `Papers/arxiv_2102_07667/HalinGraph.lean` — Plane Halin graphs and cubic Halin graphs over `SimpleGraph.CombMap` (`M.IsPlanar`), clockwise outer-face leaf cycle `succLeaf`, leaf/internal vertex counting, consecutive and near leaves, and existence of clockwise near leaves.
- `Papers/arxiv_2102_07667/HalinWitnesses.lean` — Concrete finite cubic Halin graph witnesses (`windmillCubicHalinGraph` with $1$ internal vertex and `doubleStarCubicHalinGraph` with $2$ internal vertices).
- `Papers/arxiv_2102_07667/HalinPruningMap.lean` & `Papers/arxiv_2102_07667/HalinPruning.lean` — Planar near-leaf pruning of a cubic Halin graph with at least $2$ internal vertices, preserving Euler planarity, $3$-regularity, simplicity, and clockwise outer-face orientation while decreasing the number of internal vertices by $1$.
- `Papers/arxiv_2102_07667/PetersenPoleColoring.lean` — Complete classification of monochromatically $2$-bounded $2$-vertex-colourings of the Petersen $4$-pole into the $18$ canonical Type A, Type B, and Type C colourings, plus single-terminal flip lemmas for Cases I and III.
- `Papers/arxiv_2102_07667/TreelikeSnark.lean` — Construction of `CubicHalinGraph.treelikeSnark`, order formula $|V(G)| = 12 \cdot |\mathrm{InternalVert}(H)| + 22 \ge 34$, connectedness, $3$-regularity, bridgelessness, and Class II non-$3$-edge-colourability.
- `Papers/arxiv_2102_07667/WindmillBase.lean` — Local vertex-and-pole criterion for monochromatically $2$-bounded colourings on treelike snarks and proof of the $34$-vertex base case (`#InternalVert = 1`).
- `Papers/arxiv_2102_07667/ExtensionSpecBase.lean`, `Papers/arxiv_2102_07667/ExtensionSpec.lean`, & `Papers/arxiv_2102_07667/InductionStep.lean` — Extension framework from a $2$-bisection of the pruned treelike snark $G'$ to $G$ and exhaustive case analysis of Cases I–V.
- `Papers/arxiv_2102_07667/MainTheorem.lean` — Strong induction on the number of internal vertices proving Theorem 1 (`main_theorem`), equivalence with `SimpleGraph.HasTwoBisection`, Ban–Linial Conjecture recall, and joint-hypothesis witnesses for the $34$-vertex and $46$-vertex treelike snarks.

General library foundations added in `PaperLib/`:

- `PaperLib/Combinatorics/InternalPartition/MonochromaticBisection.lean` — Bridgeless simple graphs (`SimpleGraph.IsBridgeless`), exact bisections (`SimpleGraph.IsExactBisection`), monochromatic component cardinality bounds (`SimpleGraph.HasComponentCardLe`), $k$-bisections (`SimpleGraph.IsKBisection`, `SimpleGraph.HasKBisection`), equivalence with `SimpleGraph.HasTwoBisection`, the Petersen graph obstruction (`SimpleGraph.not_hasKBisection_two_petersenGraph`), and the `IsBridgeless`/`HasKBisection 2` reformulation of `SimpleGraph.BanLinialConjecture`.

## Formalization Notes

See `## Formalization Notes` (`None.`).

- **Paper**: Jean Paul Zerafa, *"Ban–Linial's Conjecture and treelike snarks"*, `arXiv:2102.07667v2` (*Journal of Graph Theory*, 2022, DOI: `10.1002/jgt.22837`)
- **Compiled source**: `Manuscript.tex`

## Source & Attribution

- **Title**: *Ban–Linial's Conjecture and treelike snarks*
- **Author(s)**: Jean Paul Zerafa
- **Copyright**: Copyright © 2022 Jean Paul Zerafa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.07667 (`arXiv:2102.07667v2`); DOI: https://doi.org/10.1002/jgt.22837; Journal of Graph Theory (Rank #106)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

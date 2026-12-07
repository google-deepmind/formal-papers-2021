# On Certain Regular Nicely Distance-Balanced Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Blas Fernández, Štefko Miklavič, and Safet Penjić, *On certain regular nicely distance-balanced graphs*, `arXiv:2105.10655v1` (`math.CO`, 2021-05-22), under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *On certain regular nicely distance-balanced graphs*
- **Author(s)**: Blas Fernandez, Štefko Miklavič, Safet Penjić
- **Copyright**: Copyright © 2021 Blas Fernandez, Štefko Miklavič, Safet Penjić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.10655 (`arXiv:2105.10655v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Results

Every numbered definition, lemma, proposition, corollary, remark, and theorem in `main.tex` (`arXiv:2105.10655v1`) is formalized and machine-checked under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2105_10655` on canonical `SimpleGraph` carriers (`IsNicelyDistanceBalancedWith`, `ndbIndex`, `IsEdgeRegularWith`, `petersenGraph`, `completeEquipartiteGraph`, `mobiusLadderGraph`, `FiniteField.paleyGraph`, `hypercubeGraph`, `lineGraph`, `icosahedronGraph`):

- **Remark 2.3 (`rem_2_3_diam_two_classification`)** and Kutnar–Miklavič's diameter-`2` classification (`PaperLib.Combinatorics.SimpleGraph.DiameterTwoBalanced` and `DiameterTwoClassification`) are proved unconditionally under standard Lean axioms.
- **Theorem 5.8 (`thm_5_8_cubic_iso_hypercube_three`)** proves the `k = 3, d = 3` classification directly without appealing to external computer-enumeration references (`[BCCS]`).
- **Theorem 6.4 (`thm_6_4_quartic_iso_lineGraph_cube`)** proves the `k = 4, d = 3` classification directly using locally linear graph theory (`PaperLib.Combinatorics.DistanceRegular.LocallyLinear` and `LocallyLinearClassification`) and non-distance-balance of $L(M_8)$ (`PaperLib.Combinatorics.SimpleGraph.MobiusLadder`).
- **Theorem 7.2 (`thm_7_2_quintic_iso_icosahedron`)** proves the `k = 5, d = 3` classification directly via locally pentagonal icosahedron uniqueness (`PaperLib.Combinatorics.DistanceRegular.LocallyPentagonal`).
- **Theorem 1.1 (`thm_1_1_main`, `thm_1_1_main_ndbIndex`, `thm_1_1_main_iso`)** proves the complete iff characterization of finite regular nicely distance-balanced graphs with $\gamma = d + 1$: the Petersen graph, complement of the Petersen graph, $K_{t \times 3}$ ($t \ge 2$), the $8$-vertex Möbius ladder $M_8$, the $9$-vertex Paley graph, $Q_3$, $L(Q_3)$, and the icosahedron.

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2105_10655.Defs` | Section 2 | `distSphere`, `distLayer`, `lemma_2_1_i`–`iv_right`, `eq_1_isNicelyDistanceBalancedWith_iff`, `IsBalancedEdge`, `lemma_2_2`, `even_card_of_isRegularOfDegree_odd`, `two_le_diam_of_ndb_diam_add_one`, `IsGeodesicOfLength`, `geodesicExtraVert`, `geodesicExtraLevel` |
| `Papers.arxiv_2105_10655.Structure` | Section 3 | `eq1_subset_closerSet_pred_diam`, `eq2_subset_closerSet_two_one`, `geodesicSetA`, `geodesicSetB`, `prop_3_1_i`, `prop_3_1_ii`, `prop_3_2_i`, `prop_3_2_ii` |
| `Papers.arxiv_2105_10655.ValencyDiam` | Section 4 | `thm_4_1_valency`, `thm_4_2_i`–`iii`, `thm_4_2_diameter`, `prop_4_3_eccentricity`, `prop_4_4_distLayer_two_three_nonempty` |
| `Papers.arxiv_2105_10655.CubicDiamFive`, `CubicDiamFiveLow` | Section 5 (`d ≠ 5`) | `diam_five_ell_eq_five`, `diam_five_ell_eq_four`, `diam_five_ell_eq_three`, `diam_five_ell_eq_two`, `prop_5_1_diam_ne_five` |
| `Papers.arxiv_2105_10655.CubicDiamFour`, `CubicDiamFourLow` | Section 5.1 (`d ≠ 4`) | `prop_5_2_ell_ne_four`, `prop_5_3_ell_ne_three`, `prop_5_4_cliqueFree_three`, `prop_5_5_diam_ne_four` |
| `Papers.arxiv_2105_10655.CubicDiamThreeLow`, `CubicDiamThree` | Section 5.2 (`k = 3, d = 3`) | `prop_5_6_ncard_distLayer_one_two`, `cor_5_7_cliqueFree_and_distLayer_three_three_empty`, `thm_5_8_cubic_iso_hypercube_three` |
| `Papers.arxiv_2105_10655.QuarticCaseLow`, `QuarticCase` | Section 6 (`k = 4`) | `lemma_6_1_ell_eq_two_and_adj`, `prop_6_2_diam_ne_four`, `prop_6_3_ncard_distLayer_one_two`, `thm_6_4_quartic_iso_lineGraph_cube` |
| `Papers.arxiv_2105_10655.QuinticCase` | Section 7 (`k = 5`) | `prop_7_1_ncard_distLayer_one_two`, `thm_7_2_quintic_iso_icosahedron` |
| `Papers.arxiv_2105_10655.MainClassification` | Remark 2.3 & Theorem 1.1 | `rem_2_3_diam_two_classification`, `thm_1_1_main`, `thm_1_1_main_ndbIndex`, `thm_1_1_main_iso` |
| `Papers.arxiv_2105_10655` | Root export | Imports all modules above |

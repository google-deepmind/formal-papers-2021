# Tight bound for independent domination of cubic graphs without $4$-cycles (`arXiv:2112.11720`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of *Tight bound for independent domination of cubic graphs without $4$-cycles* by Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon, and Boram Park (`arXiv:2112.11720`, *J. Graph Theory* 104.2 (2023), 372–386).

All theorems, lemmas, claims, and tightness constructions of the paper are formalized on Mathlib's `SimpleGraph` carrier (together with `SimpleGraph.dominationNumber`, `SimpleGraph.indepDominationNumber`, `SimpleGraph.externalPrivateNeighborSet`, and `SimpleGraph.countDegree` in `PaperLib.Combinatorics.Domination`) and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no additional axioms.

## Source & Attribution

- **Title**: *Tight bound for independent domination of cubic graphs without $4$-cycles*
- **Author(s)**: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon, Boram Park
- **Copyright**: Copyright © 2021 Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon, Boram Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.11720 (`arXiv:2112.11720v2`); DOI: https://doi.org/10.1002/jgt.22968; J. Graph Theory 104.2 (2023) 372-386
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

All paper declarations live inside `namespace Papers.arxiv_2112_11720` and are exported via `Papers/arxiv_2112_11720.lean`:

| Paper Item (`main.tex`) | Lean Declaration |
|---|---|
| Conjecture 1.2 (Verstraëte) | `SimpleGraph.VerstraeteCubicIndepDominationConjecture` (`PaperLib/Combinatorics/Domination/Conjectures.lean`) |
| Conjecture 1.3 (Goddard et al.) | `SimpleGraph.GoddardHenningLyleSoutheyBipartiteCubicConjecture` (`PaperLib/Combinatorics/Domination/Conjectures.lean`) |
| Theorem 1.4 (Abrishami–Henning, corollary of Theorem 1.5) | `Papers.arxiv_2112_11720.eleven_mul_indepDominationNumber_le_four_mul_card_of_girth_ge_six`, `indepDominationNumber_le_four_elevenths_mul_card_of_girth_ge_six` |
| Theorem 1.5 | `Papers.arxiv_2112_11720.fourteen_mul_indepDominationNumber_le_five_mul_card`, `indepDominationNumber_le_five_fourteenths_mul_card` |
| Theorem 1.6 | `Papers.arxiv_2112_11720.fourteen_mul_indepDominationNumber_le_graphWeight`, `fourteen_mul_indepDominationNumber_le_countDegree` |
| Question 1.7 (O–West) | `SimpleGraph.OWestCubicDominationRatioQuestion` (`PaperLib/Combinatorics/Domination/Conjectures.lean`) |
| Theorem 1.8 | `Papers.arxiv_2112_11720.four_mul_indepDominationNumber_le_five_mul_dominationNumber`, `indepDominationNumber_div_dominationNumber_le_five_fourths` |
| Question 1.9 | `SimpleGraph.ExistsCubicC4FreeDominationRatioFiveFourths` (`PaperLib/Combinatorics/Domination/Conjectures.lean`) |
| Key Lemma | `Papers.arxiv_2112_11720.IsMinimalCounterexample.keyLemma` |
| Claim 2.1 (parts (i)–(vi)) | `Papers.arxiv_2112_11720.IsMinimalCounterexample.claim_vcond` |
| Claim 2.2 | `Papers.arxiv_2112_11720.IsMinimalCounterexample.degree_ne_one` |
| Claim 2.3 | `Papers.arxiv_2112_11720.IsMinimalCounterexample.exists_setB_one_and_setA_two_neighbors_of_mem_setB_one`, `succ_le_card_twoStepDegreeTwoFinset_of_mem_setA`, `neighbors_of_mem_setA_two`, `exists_setA_one_neighbor_with_setA_two_of_mem_setA_zero` |
| Claim 2.4 | `Papers.arxiv_2112_11720.IsMinimalCounterexample.setA_two_nonempty`, `exists_goodCycle`, `five_cycle_of_common_setB_zero_neighbor` |
| Claim 2.5 | `Papers.arxiv_2112_11720.degree_eq_three_of_common_neighbor_cycleXStar` |
| Claim 2.6 | `Papers.arxiv_2112_11720.not_common_neighbor_cycleYStar` |
| Claim 2.7 | `Papers.arxiv_2112_11720.finalCharge_le_zero` |
| Lemma 3.1 | `Papers.arxiv_2112_11720.two_mul_indepDominationNumber_le_of_isNearIndepDominatingSet`, `indepDominationNumber_le_add_half_countDegree_one` |
| Tightness examples (edgeless, $C_7$, $T_{k,\ell}$, $14$-vertex cubic girth-$5$, $C_5 \square K_2$, $K_{3,3}$) | `TightnessExamples.lean` (`tightSubcubicGraph_tightness`, `cubicFourteenGraph_tightness`, `cubicFourteenGraph_joint_witness`), `DominationRatio.lean` (`pentagonalPrismGraph_exceeds_five_fourteenths`, `k33_exceeds_five_fourteenths`) |

## Module Structure

### Shared Graph-Domination Infrastructure (`PaperLib/Combinatorics/Domination/`)
- `PrivateNeighbor.lean`: external private neighborhoods `SimpleGraph.externalPrivateNeighborSet` / `externalPrivateNeighborFinset`, degree-class counts `SimpleGraph.countDegree`, independent-set extension to independent dominating sets, and cut/closed-neighborhood independent domination bounds.
- `Conjectures.lean`: Rosenfeld's $i(G) \le |V(G)|/2$ bound for regular graphs, $K_{k,k}$ tightness, and canonical `Prop` definitions for the regular/cubic domination conjectures and questions cited in Section 1.

### Paper Formalization (`Papers/arxiv_2112_11720/`)
- `Defs.lean`: `IsSubcubic`, `IsCubic`, `IsC4Free`, vertex/set/graph weight functions $w_G$, boundary weight change $c_G$, $k$-neighbors, $2$-step neighbors, classes $A_i, B_i$, and near independent dominating sets.
- `BaseCases.lean`: verification of Theorem 1.6 for graphs on at most `4` vertices and connected graphs of maximum degree at most `2` on at least `5` vertices.
- `KeyLemma.lean`: `IsMinimalCounterexample`, connectivity, $|V| \ge 5$, minimum degree $\ge 1$, existence of a $3$-vertex, boundary cut-count bounds, and the Key Lemma.
- `ForbiddenConfigs.lean`: closed-neighborhood cut-edge decomposition and Claim 2.1 (i)–(vi).
- `SurgicalReductions.lean`: pendant-cycle elimination and the Case 1 ($6$-cycle) and Case 2-1 (double $5$-cycle) edge-addition surgeries for Claim 2.2.
- `NoDegreeOne.lean`: Claim 2.2 showing a minimal counterexample contains no $1$-vertex.
- `TwoThreeStructure.lean`: $A_0, A_1, A_2, B_0, B_1$ partition, Claim 2.3, Claim 2.4, and `GoodCycle`.
- `Discharging.lean`: cycle sets $X, Y, Y_1, Y_2, X^*, Y^*, U$, Claims 2.5–2.7, charge conservation, and the discharging contradiction eliminating any $1$-vertex-free minimal counterexample.
- `NearIndepDomination.lean`: Section 3 Lemma 3.1, existence of a near independent minimum dominating set, vertex-count bound $|V| \le 4 m_0 + 3 m_1$, and reduction of Theorem 1.8 to Theorem 1.5.
- `TightnessExamples.lean`: edgeless graph, $C_7$, infinite connected family $T_{k,\ell}$ ($k + \ell \ge 5$), and the $14$-vertex connected cubic girth-$5$ tightness graph ($i = 5$).
- `DominationRatio.lean`: assembly of Theorems 1.6, 1.5, 1.4, and 1.8 together with $C_4$-exclusion sharpness witnesses ($C_5 \square K_2$ and $K_{3,3}$).
- `Papers/arxiv_2112_11720.lean`: top-level umbrella re-exporting all modules.

## Formalization Notes

None.

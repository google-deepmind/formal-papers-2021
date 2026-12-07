# Edge-Treewidth: Algorithmic and Combinatorial Properties (`arXiv:2112.07524`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Edge-trewidth: Algorithmic and combinatorial properties* by Loïc Magne, Christophe Paul, Abhijat Sharma, and Dimitrios M. Thilikos (`arXiv:2112.07524`). All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical carriers from `Mathlib`, `TauCeti`, `PaperLib`, and `CslibFrontier`.

## Source & Attribution

- **Title**: *Edge-trewidth: Algorithmic and combinatorial properties*
- **Author(s)**: Loïc Magne, Christophe Paul, Abhijat Sharma, Dimitrios M. Thilikos
- **Copyright**: Copyright © 2021 Loïc Magne, Christophe Paul, Abhijat Sharma, Dimitrios M. Thilikos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.07524 (`arXiv:2112.07524v1`); arXiv:2112.07524
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Used

- `Mathlib`: `SimpleGraph`, walks, paths, cycles, blocks/cut vertices, `SimpleGraph.interedges`, finset combinatorics, and order theory.
- `PaperLib.Combinatorics.GraphMinor.Treewidth`: `SimpleGraph.treewidth` and tree decompositions.
- `PaperLib.Combinatorics.Multigraph.Basic`: `Combinatorics.Multigraph` (`IsLink`, `IsLoopless`, `edgeMultiplicity`, `toSimpleGraph`, `Iso`).
- `CslibFrontier.Computability.Complexity.Problems.{Graph,MaxCut.Simple}` and `CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate`: `Graph`, `encGraph`, `SimpleMaxCut_npComplete`, `verifyOrdering`, `componentVertices`, `PolyTimeReducible`, `NP`, `NPHard`, `NPComplete`.

## Main Results and Module Map

All public declarations live in `namespace Papers.arxiv_2112_07524` and are re-exported from [arxiv-2112.07524.lean](Papers/arxiv_2112_07524/) (internal excluded-grid helpers under `ExcludedGrid/` remain private to Section 5).

| Source result (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2 Linear & tree layouts, `etw`, `δ^{ec}`, `≤_{wtm}` | `etw`, `deltaEC`, `treeLayoutEtw`, `WeakTopMinor`, `twLayout_le_etw`, `etw_le_cwLayout` | `Defs.lean` |
| Theorem 1 (tree-layout equivalence) | `hasEtwLe_iff_hasTreeLayoutEtwLe`, `etw_eq_treeLayoutEtw`, `treewidth_le_etw` | `TreeLayout.lean` |
| Theorem 2 (`≤_{wtm}` monotonicity) | `etw_le_of_weakTopMinor`, `isWeakTopMinorClosed_etw_le` | `WeakTopMinor.lean` |
| Figure 3 (non-closure under immersion & topological minor) | `etw_fig3G1`, `etw_fig3G2`, `etw_fig3G3`, `etw_fig3G4`, non-closure theorems | `Figure3.lean` |
| Theorem 3 (`etw ≤ 1` forests & obstruction `C₂`) | `etw_le_one_iff_isMultigraphForest`, `etwObstruction_one_iff_iso_cycleC2` | `ForestAndCactus.lean` |
| Theorem 4 (`etw ≤ 2` cacti & 4 obstructions) | `etw_le_two_iff_isCactus`, `etwObstruction_two_iff_iso_obs2` | `Obstructions.lean` |
| Lemma 1 (infinitely many obstructions for `etw ≤ 3`) | `etwObstruction_three_obs3Graph`, `infinite_etwObstruction_three` | `Obstructions3.lean` |
| Lemma 2 (biconnected rooted layout bound) | `lemma2_biconnected_rooted_layout`, `rootedEtw_le_etw_sq_add` | `Blocks.lean` |
| Theorem 5 (block gluing upper bound) | `etw_le_blockMax_etw_sq_add`, `etw_le_blockMax_etw_sq_add_two` | `BlockGluing.lean`, `Blocks.lean` |
| Theorem 6 (equivalence with `max_B (tw(B) + Δ_e(B))`) | `biconnected_maxEdeg_le_etw_sq`, `etw_paramEquiv_blockParam` | `Blocks.lean` |
| Corollary 1 (structural FPT approximation dichotomy) | `corollary1_from_block_tree_decomps`, `corollary1_layout_dichotomy` | `Blocks.lean` |
| Claims 1–3 (monotonicity, antichain, lower bound for `𝔄`) | `claim1_etwUnivObs_monotone`, `claim2_etwUnivObs_antichain`, `claim3_etw_lower_bound` | `UniversalObstructions.lean` |
| Claim 4 & Theorem 7 (universal obstruction for `etw`) | `claim4_etw_upper_bound`, `theorem7_isUniversalObstruction_etw` | `UniversalObstructionsClaim4.lean` |
| Incomparability with tree-cut width (wall immersion) | `paramIncomparable_wallImmersion_etw`, `etw_thetaStarGraph_le_three` | `UniversalObstructionsIncomp.lean` |
| Observation 1 (tightness of exponential gap in Theorem 7) | `edeg_tightObsGraph_apex`, `etw_tightObsGraph_sq_ge`, `observation1_excludes_etwUnivObs`, `familyParam_tightObsGraph_lt` | `UniversalObstructionsObs1.lean` |
| §6 `MinBisection` NP-completeness | `MinBisection_mem_NP`, `polyTimeReducible_SimpleMaxCut_MinBisection`, `MinBisection_npComplete` | `MinBisection.lean` |
| §6 `EdgeTreewidth ∈ NP` | `EdgeTreewidth_mem_NP`, `mem_EdgeTreewidth_iff_finMultigraph` | `EdgeTreewidthNP.lean` |
| Claims 5–6 & Theorem 8 (`EdgeTreewidth` NP-complete) | `claim5_minBisection_to_etw`, `claim6_etw_to_minBisection`, `polyTimeReducible_MinBisection_EdgeTreewidth`, `theorem8_EdgeTreewidth_npComplete` | `NPCompleteness.lean` |

Supporting modules: `WeakTopMinorInvariants.lean`, `Cycles.lean`, `ThetaPaths.lean`, `UniversalObstructionsDefs.lean`, `UniversalObstructionsSubdiv.lean`, `UniversalObstructionsFamilies.lean`, `UniversalObstructionsWalls.lean`, `UniversalObstructionsClaim4Base.lean`, `UniversalObstructionsTreeRays.lean`, and internal excluded-grid modules under `ExcludedGrid/`.

## Formalization Notes

- **Boundary case `k = 3` in the definition of $\tilde{\varphi}_k$ (`main.tex:1516`, `arXiv:2112.07524`)**: Section 5 describes $\tilde{\varphi}_k$ as subdividing every edge of the fan $\varphi_k$ whose two endpoints both have degree $3$. For all $k \ge 4$, the apex has degree $k \ge 4$ and the interior path vertices have degree $3$, so this coincides identically with subdividing the interior path edges (`tildeFan_eq_tildeFanLiteral`). At $k = 3$, however, the apex also has degree $3$, so the literal degree-$3$ rule (`tildeFanLiteral 3`) additionally subdivides the middle spoke, which prevents $\tilde{\varphi}_3 \le_{\mathrm{wtm}} \tilde{\varphi}_4$ (`not_weakTopMinor_tildeFanLiteral_three_four`, proved under standard Lean axioms). Formalizing $\tilde{\varphi}_k$ as `tildeFan k` (subdividing the interior path edges) preserves monotonicity at $k = 3$ and agrees with `tildeFanLiteral k` for every $k \ge 4$.

## Implementation Notes

- **Figure 3, Lemma 2, Observation 1, and Section 6 indexing**: In `Figure3.lean`, exact edge-treewidth values are proved for all four graphs (`etw_fig3G1`–`etw_fig3G4`) together with non-closure under both immersion and topological minor relations. In `UniversalObstructionsObs1.lean`, the tight graph $G_{3+i}$ (`tightObsGraph i`) has exact apex edge-degree $2(i + 2)(i + 1)^i$ (`edeg_tightObsGraph_apex`), strengthening the $2(i + 1)^{i + 1}$ bound in the text, and excludes every universal obstruction at index $i$ (`observation1_excludes_etwUnivObs`, `familyParam_tightObsGraph_lt`). In `NPCompleteness.lean`, Claims 5 and 6 hold for every even-vertex graph and arbitrary $k \in \mathbb{N}$ (`claim5_minBisection_to_etw`, `claim6_etw_to_minBisection`), and `padEvenGraph` pads odd-vertex graphs with one isolated vertex to obtain a total polynomial-time reduction `polyTimeReducible_MinBisection_EdgeTreewidth`.
- **Algorithmic formulation of Corollary 1 (`main.tex:1460`, `arXiv:2112.07524`)**: Corollary 1 applies the single-exponential FPT treewidth approximation of Bodlaender et al. (2013) per block; `Blocks.lean` formalizes the exact combinatorial dichotomy (`corollary1_from_block_tree_decomps`, `corollary1_layout_dichotomy`) unconditionally under standard Lean axioms.

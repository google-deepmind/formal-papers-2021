# Fault-tolerant Identifying Codes in Special Classes of Graphs (`arXiv:2112.01685`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Devin C. Jean and Suk J. Seo, *Fault-tolerant Identifying Codes in Special
Classes of Graphs* (`arXiv:2112.01685`), built on `Mathlib` and `CslibFrontier` and verified
unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Fault-tolerant Identifying Codes in Special Classes of Graphs*
- **Author(s)**: Devin C. Jean, Suk J. Seo
- **Copyright**: Copyright © 2021 Devin C. Jean, Suk J. Seo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01685 (`arXiv:2112.01685v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- `Mathlib.Combinatorics.SimpleGraph.*`: `SimpleGraph`, `SimpleGraph.IsTree`,
  `SimpleGraph.boxProd`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`,
  `SimpleGraph.starGraph`, `SimpleGraph.edist`, `SimpleGraph.dist`.
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet`:
  `SimpleGraph.IsDominatingSet` (bridged via `IsIdentifyingCode.isDominatingSet`).
- `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic`:
  `SimpleGraph.parentTree` and `SimpleGraph.parentTree_isTree` (used for the extremal tree family
  in Theorem 7).
- `CslibFrontier.Computability.Complexity.Problems.Graph`: `Cslib.Complexity.Graph`, `encGraph`,
  `Graph.induced`, `Graph.adjBool`, `Graph.distinctVertices`.
- `CslibFrontier.Computability.Complexity.Problems.EUThreeSAT`: `Cslib.Complexity.EUThreeSAT`,
  `EUThreeSAT.syntaxCheck`, `EUThreeSAT_npComplete` (source problem for Theorem 3).

## Formalization Notes

1. **Cross-edge gluing remark in the proof of Theorem 9 (`paper.md:223`, `arXiv:2112.01685`)**:
   In the proof of Theorem 9, the preprint remarks in prose that if $S_G$ and $S_H$ are redundant
   identifying codes on disjoint graphs $G$ and $H$, then $S_G \cup S_H$ remains a redundant
   identifying code after adding any set of cross-edges between $G$ and $H$. For arbitrary
   cross-edge sets this remark does not hold: taking the complete join of two copies of $K_{1,3}$
   (`joinTwoClaws`) makes the two star centers closed twins, so the joined graph admits no
   redundant identifying code at all (`not_hasRedIC_joinTwoClaws`, proved under standard Lean
   axioms with both halves isomorphic to $K_{1,3}$). Adding the sharp matching hypothesis that
   each vertex has at most one neighbor in every other part makes the gluing principle valid
   (`isRedIC_of_partition_cross_deg_le_one`), and this exact hypothesis is satisfied in all
   applications in Theorem 9 and Section 4.3 (hypercubes).

## Implementation & Proof Notes

- **Theorem 10 (`paper.md:231`)**: The proof sketch in `paper.md:232` argues via $i, j \ge 5$
  (with $i$ or $j$ even) and the square-grid bound $\mathrm{RED:IC\%}(\mathrm{SQ}) \ge 2/5$. Our
  formalization proves both Theorem 10 unconditionally for all $i, j \ge 3$ by incidence double
  counting (`redIcNum_torus_ge`, `hasRedIC_torus`) and the infinite square-grid lower bound
  $\mathrm{RED:IC\%}(\mathrm{SQ}) \ge 2/5$ directly via slow-growth discharging
  (`two_fifths_le_minRedIcDensity_squareGrid`).
- **Theorem 12 (`paper.md:259`)**: Because the infinite cubic tree $T_3$ has exponential ball
  growth $|B_r[w]| = 3 \cdot 2^r - 2$, slow-growth discharging does not apply directly. We prove
  the $4/7$ lower bound at every basepoint via an exact $12$-state rational Bellman potential
  over $T_3$ (`four_sevenths_le_vertexDensity_infCubicTree`), and the matching $4/7$ upper bound
  via a $5$-state Type $C/A/U$ code (`cubicTreeCode`) analyzed by $\ell^1$ Markov contraction of
  $P^5$ (`codeDensity_cubicTreeCode_le`).
- **Figures and empirical tables**: The source preprint (`arXiv:2112.01685`) contains the paper
  text without separate figure image files. The NP-completeness gadgets $F_i$ and $H_j$
  (Figures 2–3) are reconstructed directly from the exact vertex count ($8N + 3M$), edge count
  ($8N + 5M$), $2$-domination forcing count ($6N + 3M$), and distinguishing properties stated in
  `paper.md:68–86`, and the extremal cubic gadgets $G_{14}$ and $G_6$ (Figures 13–14) from
  `paper.md:280–308`. The empirical computational search tables (Table 1 for trees $n \le 17$
  and Table 2 for cubic graphs $n \le 20$) are not exhaustively enumerated in Lean.

## Module Structure and Coverage Table

All public declarations live in `namespace Papers.arxiv_2112_01685` and are re-exported by
`Papers/arxiv_2112_01685.lean`.

| Paper item (`paper.md`) | Lean declaration | Module | Status |
| :--- | :--- | :--- | :--- |
| Defs 1–4 ($N[v]$, $k$-dom, $k$-dist, IC, RED:IC) | `closedNeighborSet`, `identifyingSet`, `IsKDominated`, `IsAtLeastKDominated`, `IsKDistinguished`, `IsIdentifyingCode`, `IsRedundantIdentifyingCode`, `icNum`, `redIcNum` | `Defs.lean` | Proved |
| Theorem 1 (`paper.md:39`) | `isIdentifyingCode_iff_dom_dist` | `Defs.lean` | Proved |
| Theorem 2 (`paper.md:41`) | `isRedundantIdentifyingCode_iff_dom_dist` | `Defs.lean` | Proved |
| Metric-ball density $\mathrm{RED:IC\%}(G)$ | `closedBallSet`, `ballDensityRatio`, `vertexDensity`, `codeDensity`, `minRedIcDensity`, `HasSlowGrowth` | `Density.lean` | Proved |
| Theorem 3 (`paper.md:68`, RED-IC NP-complete) | `RedICInstance`, `encRedIC`, `RedIC`, `RedIC.mem_NP`, `toRedIC`, `computableInPolyTime_toRedIC`, `toRedIC_mem_iff`, `redIC_npComplete` | `NPCompleteBase.lean`, `NPComplete.lean` | Proved |
| Observation 1 (`paper.md:101`) | `hasRedIC_imp_closedTwinFree_and_support_deg` | `ExistenceBounds.lean` | Proved |
| Observation 2 (`paper.md:102`) | `four_le_card_of_isRedIC`, `four_le_redIcNum` | `ExistenceBounds.lean` | Proved |
| Observation 3 (`paper.md:103`) | `redIcNum_clawGraph`, `redIcNum_cycleGraph_four`, `exists_iso_claw_or_cycleFour_of_card_four` | `ExistenceBounds.lean` | Proved |
| Theorem 4 (`paper.md:104`) | `hasRedIC_iff_of_connected` | `ExistenceBounds.lean` | Proved |
| Observation 4 (`paper.md:113`) | `card_le_two_pow_sub_one_of_isIC`, `card_le_two_pow_sub_one_of_icNum_le` | `ExistenceBounds.lean` | Proved |
| Theorem 5 (`paper.md:114`) | `card_le_two_pow_sub_one_of_isRedIC`, `card_le_two_pow_sub_one_of_redIcNum_le` | `ExistenceBounds.lean` | Proved |
| Corollary 1 (`paper.md:145`) | `clog_add_one_le_redIcNum_le_card`, `ceil_log2_add_one_le_redIcNum_le_card` | `ExistenceBounds.lean` | Proved |
| Sec. 3 extremal graphs ($2^{2j-1}-1$, $K_n$, $K_{p\times 2}$) | `redIcNum_extremalEvenGraph`, `not_hasRedIC_completeGraph`, `redIcNum_cocktailPartyGraph` | `ExistenceBounds.lean` | Proved |
| Observation 5 (`paper.md:149`) | `IsRedundantIdentifyingCode.mem_of_adj_deg_three_support` | `Trees.lean` | Proved |
| Observation 6 (`paper.md:150`) | `IsRedundantIdentifyingCode.mem_of_deg_two_path` | `Trees.lean` | Proved |
| Paths $P_n$, Cycles $C_n$, Infinite path $P_\infty$ | `not_hasRedIC_pathGraph`, `redIcNum_cycleGraph`, `minRedIcDensity_intPathGraph` | `Trees.lean` | Proved |
| Corollary 2 (`paper.md:157`) | `hasRedIC_iff_of_isTree` | `Trees.lean` | Proved |
| Theorem 6 (`paper.md:163`) | `redIcNum_eq_card_iff_of_isTree` | `Trees.lean` | Proved |
| Theorem 7 (`paper.md:171`) & sharpness ($n \ge 4$) | `four_fifths_bound_of_isTree`, `exists_tree_attaining_four_fifths_bound` | `Trees.lean` | Proved |
| Gluing remark counterexample & repair (`paper.md:223`) | `not_hasRedIC_joinTwoClaws`, `isRedIC_of_partition_cross_deg_le_one` | `Ladders.lean` | Proved |
| Theorem 8 (`paper.md:209`, $P_2 \square P_\infty$) | `minRedIcDensity_infLadder` | `Ladders.lean` | Proved |
| Theorem 9 (`paper.md:222`, $P_2 \square P_j$, $P_2 \square C_j$) | `redIcNum_finiteLadder`, `redIcNum_cylinderGraph` | `Cylinders.lean` | Proved |
| Theorem 10 (`paper.md:231`, $C_i \square C_j$ & $\mathrm{SQ}$) | `hasRedIC_torus`, `redIcNum_torus_ge`, `two_fifths_le_minRedIcDensity_squareGrid` | `ToriHypercubes.lean` | Proved |
| Sec. 4.3 Hypercubes ($Q_n$, $Q_5$) | `hasRedIC_hypercubeGraph`, `minRedIcDensity_hypercube_succ_le`, `redIcNum_and_density_hypercubeGraph_five`, `minRedIcDensity_hypercube_le_three_eighths` | `ToriHypercubes.lean` | Proved |
| Observations 7–8 (`paper.md:246–248`) | `hasRedIC_of_cubic_closedTwinFree`, `hasRedIC_iff_hasIC_of_cubic` | `CubicGraphs.lean` | Proved |
| Theorem 11 (`paper.md:254`, cubic $4/7$ bound) | `share_le_seven_fourths_of_cubic`, `four_mul_card_le_seven_mul_card_of_cubic`, `four_sevenths_le_minRedIcDensity_of_finite_cubic`, `four_sevenths_le_minRedIcDensity_of_slowGrowth_cubic` | `CubicGraphs.lean` | Proved |
| Sec. 4.4 extremal cubic families ($G_{14}$, $G_6$) (`paper.md:280–308`) | `isCubic_and_redIcNum_g14RingGraph`, `isCubic_and_redIcNum_g6RingGraph` | `CubicGraphs.lean` | Proved |
| Theorem 12 (`paper.md:259`, cubic tree $T_3$) | `infCubicTree_isTree`, `infCubicTree_isCubic`, `four_sevenths_le_vertexDensity_infCubicTree`, `isRedIC_cubicTreeCode`, `minRedIcDensity_infCubicTree` | `InfiniteCubicTreeBase.lean`, `InfiniteCubicTree.lean` | Proved |
| Theorem 13 (`paper.md:272`, hexagonal grid $\mathrm{HEX}$) | `isCubic_hexGrid`, `hasSlowGrowth_hexGrid`, `isRedIC_hexGridCode`, `codeDensity_hexGridCode`, `minRedIcDensity_hexGrid_bounds` | `HexagonalGrid.lean` | Proved |

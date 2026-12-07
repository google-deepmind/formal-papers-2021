# Minimum Path Star Topology Algorithms for Weighted Regions and Obstacles (`arXiv:2109.06944`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tyler King and Michael Soltys, *Minimum Path Star Topology
Algorithms for Weighted Regions and Obstacles* (`arXiv:2109.06944`).

All definitions, lemmas, theorems, algorithmic zoom-termination guarantees, asymptotic runtime
bounds, and non-degenerate intended-domain witnesses are proved unconditionally with zero `sorry`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). For Lemma 5.2 / B.1
(Weiszfeld convergence on an axis-aligned square), the formalization includes both a counterexample
to the unrestricted single-edge boundary-avoidance assertion in `main.tex:604` and a full proof
under the sharp non-degeneracy hypothesis `NotSupportedOnSingleEdge` (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Minimum Path Star Topology Algorithms for Weighted Regions and Obstacles*
- **Author(s)**: Tyler King, Michael Soltys
- **Copyright**: Copyright © 2021 Tyler King, Michael Soltys (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06944 (`arXiv:2109.06944v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2109_06944` and are re-exported by
`Papers/arxiv_2109_06944.lean`:

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2109_06944/Defs.lean` | Euclidean plane carrier `Plane = EuclideanSpace ℝ (Fin 2)`, `PlaneLine` (orthogonal projection and reflection bridged to `Submodule.starProjection` and `EuclideanGeometry.reflection`), convex hull of `N` points (Definition 4.4), rectifiable path length via `eVariationOn` (Definitions 4.1–4.3), simple polygon interiors via `TauCeti.SimplePolygon` and `TauCeti.filledHull`, obstacle-avoiding distances `obstacleDist` and `obstacleDistThrough` (Definition 4.9), piecewise-linear weighted-region paths `WeightedPolygonalPath` and `weightedDist` (Definition 4.12), and `AxisSquare` with its 8 boundary grid nodes. |
| `Papers/arxiv_2109_06944/ConvexHullBounds.lean` | Section 4 and Appendix A convex-hull bounding theorems for Euclidean space (Lemma 4.6 / A.1, Theorem 4.7 / A.2), obstacle regions (Lemma 4.10 / A.3, Theorem 4.11 / A.4), weighted regions (Lemma 4.13 / A.5, Theorem 4.14 / A.6), `TauCeti.SimplePolygon` specializations, and non-degenerate simple-polygon witness `polygon_regions_intendedDomain_witness`. |
| `Papers/arxiv_2109_06944/Weiszfeld.lean` | Section 5.1 and Appendix B.1 weighted Weiszfeld iteration, integer-multiplicity identity, boundary-hitting counterexample `weiszfeld_hits_boundary_node_counterexample`, sharp edge-support interior invariance (`NotSupportedOnSingleEdge`), MM majorizer descent, Kuhn–Ostresh cluster-point optimality, strict convexity under `NonCollinearSupport`, and non-collinear convergence. |
| `Papers/arxiv_2109_06944/WeiszfeldSquare.lean` | Square boundary collinearity characterization, closed-form two-anchor geometric-ratio convergence, and the sharp square convergence theorem `weiszfeld_square_tendsto_geometricMedian` (Lemma 5.2 / B.1). |
| `Papers/arxiv_2109_06944/Algorithms.lean` | Sections 5, 6, 7 and Appendices B.2, C: 8-neighbor discrete weighted grid paths (Definition 5.1), monotone A* heuristic admissibility (Section 5.1), shrinking-square recurrence and convergence/sharpness (`s_c ≥ 3` vs `s_c ≤ 2`), exact iteration-count bounds (Lemma 5.4 / B.2, Lemma 6.1 / C.1), Remark 6.2 specialization (`s_c = 4`, `13 ≤ r ≤ 20`), Wavefront and Algorithms 1 & 2 termination guarantees, `O(n log n log(1 / ε_c))` runtime bound via `Asymptotics.IsBigO` (Lemma 6.3 / C.2), and joint intended-domain witness `starTopology_intendedDomain_witness`. |
| `Papers/arxiv_2109_06944.lean` | Public package export module. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2109_06944` |
| --- | --- |
| Definitions 4.1–4.3 (`main.tex:171-182`) | `pathLength`, `edist_le_pathLength`, `pathLength_segment`, `iInf_pathLength_eq_edist`, `pathLength_trans` |
| Definition 4.4 (`main.tex:184-187`) | `convexHullOfPoints`, `convexHullOfPoints_eq_convexHull` |
| Lemma 4.6 / Lemma A.1 (`main.tex:193-197`, `448-465`) | `reflection_dist_ge`, `reflection_dist_gt`, `euclideanReflection_dist_ge` |
| Theorem 4.7 / Theorem A.2 (`main.tex:199-203`, `475-491`) | `euclidean_starSum_proj_lt`, `euclidean_starSum_min_in_convexHull`, `exists_euclidean_starSum_min_in_convexHull` |
| Definition 4.9 (`main.tex:211-213`) | `AvoidsObstacles`, `obstacleDist`, `obstacleDistThrough`, `obstacleDist_le_obstacleDistThrough`, `obstacleDistThrough_eq_add` |
| Lemma 4.10 / Lemma A.3 (`main.tex:215-218`, `495-511`) | `obstacle_halfplane_dist_lt`, `obstacle_halfplane_sum_lt`, `obstacle_min_in_halfplane` |
| Theorem 4.11 / Theorem A.4 (`main.tex:221-226`, `513-554`) | `obstacle_convexHull_sum_lt`, `obstacle_min_in_convexHull`, `obstacle_simplePolygon_min_in_convexHull` |
| Definition 4.12 (`main.tex:229-234`) | `WeightedPolygonalPath`, `regionWeight`, `weightedPathCost`, `weightedDist` |
| Lemma 4.13 / Lemma A.5 (`main.tex:236-240`, `558-578`) | `weighted_halfplane_dist_lt`, `weighted_halfplane_sum_lt`, `weighted_min_in_halfplane` |
| Theorem 4.14 / Theorem A.6 (`main.tex:242-246`, `580-588`) | `weighted_convexHull_sum_lt`, `weighted_min_in_convexHull`, `weighted_simplePolygon_min_in_convexHull` |
| Definition 5.1 (`main.tex:252-256`) | `GridNode`, `gridNodePos`, `IsEightNeighbor`, `Grid8Path`, `grid8PathCost`, `grid8WeightedDist`, `grid8WeightedDist_self`, `grid8WeightedDist_triangle` |
| Section 5.1 A* Monotone Heuristic (`main.tex:273-274`) | `GraphPath`, `graphPathCost`, `IsMonotoneHeuristic`, `monotone_heuristic_admissible` |
| Lemma 5.2 / Lemma B.1 (`main.tex:297-302`, `593-610`) | `geometricMedianObj`, `IsGeometricMedian`, `weiszfeldStep`, `weiszfeldSeq`, `weiszfeldStep_eq_multiplicity_sum`, `weiszfeld_hits_boundary_node_counterexample`, `NotSupportedOnSingleEdge`, `weiszfeldSeq_mem_openInterior`, `weiszfeld_descent_ineq`, `weiszfeld_mapClusterPt_isGeometricMedian`, `weiszfeld_tendsto_unique_geometricMedian`, `weiszfeld_square_tendsto_geometricMedian` |
| Lemma 5.4 / Lemma B.2 (`main.tex:316-320`, `612-632`) | `weightedSubdivFactor`, `zoomSideLength`, `zoomDiameter`, `zoomDiameter_tendsto_zero`, `zoomDiameter_ge_initial_of_le_two`, `iterationCount`, `iterationCountNat`, `zoomDiameter_le_iff_iterationCount_le`, `weightedRegions_iterationCount_exact` |
| Lemma 6.1 / Lemma C.1 (`main.tex:334-338`, `636-655`) | `obstaclesSubdivFactor`, `obstacles_iterationCount_exact` |
| Remark 6.2 (`main.tex:351-354`) | `obstacles_iterationCount_four`, `r_bounds_of_obstaclesSubdivFactor_eq_four` |
| Lemma 6.3 / Lemma C.2 (`main.tex:356-358`, `659-667`) | `obstaclesTotalQueries`, `obstaclesTotalRuntime`, `iterationCount_isBigO`, `obstaclesTotalQueries_isBigO`, `obstacles_runtime_isBigO` |
| Algorithms 1 & 2 (`main.tex:365-426`) | `obstacleWavefront`, `zoomSquareStep`, `starTopologyWeightedRegionsRun`, `starTopologyObstaclesRun`, `starTopologyWeightedRegionsRun_dist_le`, `starTopologyObstaclesRun_dist_le` |
| Non-degenerate Witnesses | `polygon_regions_intendedDomain_witness`, `starTopology_intendedDomain_witness` |

## Formalization Notes

1. **Boundary-node avoidance hypothesis in Lemma 5.2 / Lemma B.1 (`main.tex:297-302`, `593-610`, `arXiv:2109.06944`)**:
   In the proof of Lemma B.1 (`main.tex:604`), the paper writes that because the initial iterate
   `q₁` starts strictly inside the square `s_i`, the Weiszfeld iterates never coincide with any of
   the 8 boundary nodes `c(θ_n)`. Without a non-degeneracy assumption on the node weights, this
   claim fails when all positive-weight nodes lie on a single edge of the square: on the unit
   square `[-1, 1]²` with starting point `q₀ = (0, 0)` strictly in the open interior and weights
   `(1, 1, 1, 0, 0, 0, 0, 0)` supported on the top edge `(-1, 1), (0, 1), (1, 1)`, the very first
   Weiszfeld iterate lands directly on the positive-weight boundary node `(0, 1)`. This
   counterexample is formally proved in
   `Papers.arxiv_2109_06944.weiszfeld_hits_boundary_node_counterexample`. Under the sharp
   condition `NotSupportedOnSingleEdge s w` (the positive-weight boundary nodes are not all
   contained in a single side of `s`), every iterate from any interior starting point remains in
   `s.openInterior` (`weiszfeldSeq_mem_openInterior`) and converges to a geometric median in
   `s.closedSquare` (`weiszfeld_square_tendsto_geometricMedian`), covering both non-collinear
   support (via MM descent, Kuhn–Ostresh cluster-point optimality, and strict convexity) and
   two-point opposite collinear support (via exact geometric-ratio analysis).
2. **Minor typographical clarifications in Section 4 / Appendix A (`arXiv:2109.06944`)**:
   - In Theorem 4.11 / A.4 (`main.tex:223`, `515`), the displayed statement prints
     `P_j ⊓ ℓ(d(C_i, p_i)) ≠ ∅`, whereas the obstacle-avoidance condition used throughout the proof
     (`main.tex:521-554`) is disjointness from every obstacle interior (`AvoidsObstacles`).
   - In Lemma 4.13 / A.5 (`main.tex:239`, `561`), the displayed statement repeats the convex-hull
     inclusion from Theorem 4.14, while its proof (`main.tex:564-578`) establishes the half-plane
     inclusion; the formalization proves both the half-plane bound (`weighted_min_in_halfplane`)
     and the convex-hull bound (`weighted_min_in_convexHull`).

## Upstream Libraries Reused

- **Mathlib**: `EuclideanSpace ℝ (Fin 2)`, `Submodule.starProjection`,
  `EuclideanGeometry.reflection`, `convexHull`, `closedConvexHull`,
  `exists_norm_eq_iInf_of_complete_convex`, `norm_eq_iInf_iff_real_inner_le_zero`, `Path`,
  `Path.segment`, `eVariationOn`, `Affine.Triangle`, `Polygon`, `round`, `Asymptotics.IsBigO`,
  `MapClusterPt.tendsto_subseq`, and `IsCompact.tendsto_nhds_of_unique_mapClusterPt`.
- **TauCeti**: `TauCeti.SimplePolygon`, `Affine.Triangle.toSimplePolygon`, `TauCeti.filledHull`,
  `TauCeti.subset_filledHull_of_frontier_subset`, and
  `TauCeti.filledHull_subset_closedConvexHull`.

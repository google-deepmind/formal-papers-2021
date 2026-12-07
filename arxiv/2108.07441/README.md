# Limitations on Realistic Hyperbolic Graph Drawing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Eppstein, *"Limitations on Realistic Hyperbolic Graph Drawing"*
(`arXiv:2108.07441`), proving all 17 compiled results (Lemmas 1–9, Theorems 1–7, and Observation 1)
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Limitations on Realistic Hyperbolic Graph Drawing*
- **Author(s)**: David Eppstein
- **Copyright**: Copyright © 2021 David Eppstein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07441 (`arXiv:2108.07441v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every declaration lives inside `namespace Papers.arxiv_2108_07441` and is re-exported by
`Papers/arxiv_2108_07441.lean`.

| Paper claim (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 1 (`lem:max-triangle-area`, L68–75) | `lemma_max_triangle_area`, `lemma_max_triangle_area_lt` | `HyperbolicTrig.lean` |
| Lemma 2 (`lem:small-area-triangle`, L77–84) | `lemma_small_area_triangle` (sharp $\pi / (2n - 5)$); `counterexample_small_area_triangle_k3`, `counterexample_small_area_triangle_k4` (see Formalization Notes) | `VertexEdgeRes.lean` |
| Lemma 3 (`lem:tangent-rule`, L86–94) | `lemma_tangent_rule` | `HyperbolicTrig.lean` |
| Lemma 4 (`lem:right-area`, L96–103) | `lemma_right_area` | `HyperbolicTrig.lean` |
| Lemma 5 (`lem:height-to-area`, L105–112) | `lemma_height_to_area` | `HyperbolicTrig.lean` |
| Theorem 1 (`thm:all-max-planar-have-small-ve-res`, L114–121) | `theorem_all_max_planar_have_small_ve_res` | `VertexEdgeRes.lean` |
| Theorem 2 (`thm:nested-ve-res`, L133–145) | `theorem_nested_ve_res` | `NestedTriangles.lean` |
| Observation 1 (L153–161) | `observation_planar_high_vv_res`, `observation_planar_high_vv_res_forall` | `PlanarVVRes.lean` |
| Lemma 6 (`lem:inradius`, L171–178) | `lemma_inradius` | `HyperbolicIncircle.lean` |
| Lemma 7 (`lem:far-angle`, L180–195) | `lemma_far_angle` | `HyperbolicShells.lean` |
| Theorem 3 (`thm:max-planar-vv-angle`, L197–204) | `theorem_max_planar_vv_angle` | `MaxPlanarAngles.lean` |
| Theorem 4 (`thm:serpar`, L217–233) | `theorem_serpar`, `theorem_serpar_ve_res`, `theorem_serpar_vv_angle`; `counterexample_bandwidth_completeTripartiteOneOne` (see Formalization Notes) | `SeriesParallel.lean` |
| Theorem 5 (`thm:grid`, L239–252) | `theorem_grid`, `theorem_grid_ve_res`, `theorem_grid_vv_angle` | `GridVertexEdge.lean`, `GridGraphs.lean` |
| Lemma 8 (`lem:perim-area`, L260–268) | `lemma_perim_area`, `lemma_perim_area_bounds` | `HyperbolicDisks.lean` |
| Lemma 9 (`lem:quadrants`, L272–281) | `lemma_quadrants` | `HyperbolicDisks.lean` |
| Theorem 6 (`thm:complete-angles`, L289–300) | `theorem_complete_angles` | `NonplanarAngles.lean` |
| Theorem 7 (`thm:complete-bold`, L304–311) | `theorem_complete_bold`, `theorem_complete_bold_of_le_one` | `NonplanarBold.lean` |

## Module Overview

- `Defs.lean`: Core definitions of straight-line planar hyperbolic drawings (`IsHyperbolicPlanarDrawing`), vertex-vertex / vertex-edge / angular resolution, hyperbolic right triangles (`IsRightTriangleH`), incircles (`IsIncircle`), two-terminal series-parallel graphs (`IsSeriesParallel`), bandwidth (`HasBandwidthLe`, `graphBandwidth`), graph families (`nestedTrianglesGraph`, `gridGraph`, `completeTripartiteOneOne`, `boundedBandwidthSPGraph`), and bold hyperbolic drawings (`BoldHyperbolicDrawing`).
- `ParabolicBridge.lean`: Bridge between hyperbolic geometry in `ℍ` (`UpperHalfPlane`) and Euclidean straight-line geometry in `ℂ` via `UpperHalfPlane.parabolaMap`, plus local Lipschitz distortion bounds and orthogonal feet on geodesics.
- `HyperbolicTrig.lean`, `HyperbolicIncircle.lean`, `HyperbolicShells.lean`, `HyperbolicDisks.lean`: Hyperbolic triangle trigonometry, area bounds, incircles (`inradius ≤ ln √3`), exponential corner angle decay (`Lemma 7`), disk volume/perimeter asymptotics (`Lemma 8`), and perpendicular-quadrant crossing bounds (`Lemma 9`).
- `PlanarTriangleGeo.lean`, `PlanarOuterTriangle.lean`, `PlanarFaceCorner.lean`, `PlanarFacesH.lean`: Euclidean and hyperbolic planar triangulation face decomposition, outer triangle enclosure, and bounded-face counting for maximal planar graphs.
- `VertexEdgeRes.lean`, `MaxPlanarAngles.lean`: Vertex-edge resolution `O(1 / √n)` (`Theorem 1`), sharp small-area face bound (`Lemma 2`), and exponentially small angular resolution under constant vertex-vertex resolution (`Theorem 3`).
- `NestedTrianglesPlanar.lean`, `NestedTrianglesRings.lean`, `NestedTriangles.lean`: Concentric triangle nesting extraction and the tight `O(1 / n)` vertex-edge resolution bound for maximal planar nested triangle graphs (`Theorem 2`).
- `SeriesParallelGraph.lean`, `SeriesParallelNest.lean`, `SeriesParallel.lean`: Bounded-bandwidth series-parallel triangle-chain family `boundedBandwidthSPGraph` (`bandwidth ≤ 18`), proof of `Theorem 4`, and the linear bandwidth lower bound for `K_{1,1,m}`.
- `PolygonDiagonal.lean`, `PolygonTriangulation.lean`, `GridOuterFace.lean`, `GridCapture.lean`, `GridVertexEdge.lean`, `GridGraphs.lean`: Ear-clipping triangulation and dual tree of simple boundary polygons, grid outer-cycle extraction, capture-region volume counting, dual-tree corridor walks, and both parts of `Theorem 5`.
- `CanonicalOrder.lean`, `PlanarVVRes.lean`: de Fraysseix–Pach–Pollack style canonical upper-chain ordering for finite planar graphs (built on `PaperLib`'s Kuratowski–Wagner and near-triangulation modules) and parabolic-coordinate drawing achieving arbitrarily high vertex-vertex resolution (`Observation 1`).
- `NonplanarAngles.lean`, `NonplanarBold.lean`: Four-quadrant ham-sandwich partition in `ℍ` and the `O(1 / n²)` angular resolution (`Theorem 6`) and `O(1 / n)` edge-width (`Theorem 7`) bounds for complete graphs `K_n`.
- `NonVacuity.lean`: Unconditional non-degenerate joint-hypothesis witnesses for all custom geometric structures and headline theorems.

## Formalization Notes

1. **Interior face count in Lemma 2 (`lem:small-area-triangle`, `main.tex:77-84`, `arXiv:2108.07441`)**:
   The statement and proof of Lemma 2 write $2n - 3$ for the number of bounded triangular faces partitioning the outer triangle of an $n$-vertex maximal planar graph, yielding area $\le \pi / (2n - 3)$. By Euler's formula, a maximal planar graph on $n \ge 4$ vertices has $2n - 4$ total faces — one exterior face and $2n - 5$ bounded interior faces — so the sharp bound is $\pi / (2n - 5)$. We prove the sharp bound for all $n \ge 3$ in `Papers.arxiv_2108_07441.lemma_small_area_triangle` and verify by explicit hyperbolic drawings that the literal denominator $2n - 3$ is exceeded on every triangular face of $K_3$ and $K_4$ (`Papers.arxiv_2108_07441.counterexample_small_area_triangle_k3` and `Papers.arxiv_2108_07441.counterexample_small_area_triangle_k4`). Downstream results (including Theorem 1) are unaffected since $2n - 5 = \Theta(n)$.

2. **Bandwidth of $K_{1,1,n-2}$ in the proof of Theorem 4 (`thm:serpar`, `main.tex:217-233`, `arXiv:2108.07441`)**:
   The proof of Theorem 4 takes $G = K_{1,1,n-2}$ (`completeTripartiteOneOne (n - 2)`), which is indeed series-parallel and satisfies both resolution bounds, but its two universal terminals each have degree $n - 1$, forcing linear bandwidth $\ge \lfloor (n - 1) / 2 \rfloor$ rather than constant bandwidth (`Papers.arxiv_2108_07441.counterexample_bandwidth_completeTripartiteOneOne`). The theorem statement itself holds unconditionally: replacing $K_{1,1,n-2}$ with a bounded-bandwidth series-parallel triangle-chain family `boundedBandwidthSPGraph n` (having bandwidth at most $18$ for all $n$, `hasBandwidthLe_boundedBandwidthSPGraph`, and being series-parallel, `isSeriesParallel_boundedBandwidthSPGraph`), we establish the full statement of Theorem 4 in `Papers.arxiv_2108_07441.theorem_serpar`.

## Upstream Libraries Reused

- **Mathlib**: real/complex analysis, measure theory, `SimpleGraph`, `Path`, `Convex`, `Metric.infDist`, `Asymptotics.IsLittleO`, and `Filter`.
- **TauCeti**: `TauCeti.Analysis.Complex.UpperHalfPlane.*` (`Geodesic.{Segment,Semicircle,Orientation,InteriorAngle}`, `HalfPlane`, `IdealRegion`, `Measure`, `Parabola`, `Rotation`, `Stabilizer`, `Triangle`, `Triangle.Convex`) and `TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity`.
- **PaperLib**: `PaperLib.Topology.JordanCurve.*` (`Enclosure`, `PlanarGraph.{Basic,Kuratowski,Models}`, `ThetaCurve.{Basic,Crosscut,Planar}`), `PaperLib.Topology.Path.Arc`, `PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation`, and `PaperLib.Combinatorics.StructuralDecomposition.*` (`ConvexDrawingGraph`, `ConvexPolygonGeometry`, `EulerFormula`, `KuratowskiSeparators`, `NearTriangulation`, `PlanarColoring`, `PlanarCycle`, `PlanarMapChord`, `PlanarOuterCycle`, `PlanarTwoSum`, `WagnerPlanarMap`).

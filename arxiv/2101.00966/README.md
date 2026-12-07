# Formalization of `arXiv:2101.00966v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Joseph Klobusicky, *"Markov models of coarsening in two-dimensional foams with edge rupture"*.

## Source & Attribution

- **Title**: *Markov models of coarsening in two-dimensional foams with edge rupture*
- **Author(s)**: Joseph Klobusicky
- **Copyright**: Copyright © 2020 Joseph Klobusicky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00966 (`arXiv:2101.00966v2`); DOI: https://doi.org/10.1007/s00332-021-09696-3; arXiv cond-mat.stat-mech (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All Lean 4 theorems in [`Papers/arxiv_2101_00966.lean`](Papers/arxiv_2101_00966/) and the 17 leaf modules under `Papers/arxiv_2101_00966/` compile with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms.

- **Formalized mathematical content**: Definitions 1–7, Lemmas 1–3, Theorem 1 (combinatorial and topological realizability closure under edge rupture), the network Markov chain and its pathwise conservation laws (§2.3), the mean-field Markov chain on `ℓ₁(ℕ)` (§3), the càdlàg scaled densities (Eq. (18)), kinetic equations, moment sums, Smoluchowski second-moment blowup solution, and foam second-moment formula (§4), the normalized density and gelation fraction definitions (§5), and Appendix A's bridge/isthmus lemmas, 13-configuration / 12-reaction enumeration, and isthmus-neighbor left-loop transformation.
- **Statement discrepancies & repairs**: Six printed discrepancies in `manuscript.tex` (`arXiv:2101.00966v2`) are formally refuted under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_00966/ErrataCounterexamples.lean) and repaired cleanly in [`CombinatorialFoam.lean`](Papers/arxiv_2101_00966/CombinatorialFoam.lean), [`EdgeRuptureReactions.lean`](Papers/arxiv_2101_00966/EdgeRuptureReactions.lean), and [`KineticEquations.lean`](Papers/arxiv_2101_00966/KineticEquations.lean); see [Formalization Notes](#formalization-notes).
- **Numerical experiments & heuristics**: Section 5's Monte Carlo and Python `voronoi` numerical simulations (Figures 7–11) are empirical simulations outside theorem-proving scope, while all mathematical observables defined in §5 (`scaledDensity`, `normalizedDensity`, `gelFractionMeanField`, `gelFractionFoam`) and their bounds are formalized. Formal proofs of topological realizability in `EdgeRupture*` perform the geometric surgery directly on `Mathlib`, `TauCeti`, and `PaperLib` planar-map and polygonal-path carriers without assuming external Tutte or Kuratowski axioms, and Section 4's heuristic hydrodynamic limit (`N → ∞`) and conjectured finite-time blowup of $m_2(t)$ remain unproved conjectures in the paper itself and are treated faithfully as such.

## Module Map

| Module | Source sections | Key formalized declarations |
| :--- | :--- | :--- |
| [`SimpleFoam.lean`](Papers/arxiv_2101_00966/SimpleFoam.lean) | §2.1, Def. 1 (`manuscript.tex:390-486`) | `unitSquareBoundary`, `IsSimpleFoamEmbedding`, `SimpleFoam`, `interiorDegTwoReduce_outerCycle` |
| [`CombinatorialFoam.lean`](Papers/arxiv_2101_00966/CombinatorialFoam.lean) | §2.1–2.2, Defs. 2–6, Lemma 1 (`manuscript.tex:421-615`) | `IsLeftTurn`, `IsLeftPath`, `IsLeftLoop`, `CombinatorialFoam`, `edgeNeighbors`, `vertexNeighbors`, `lemma_one_neighbors`, `IsTypicalEdge`, `IsRupturable` |
| [`CubeWitness.lean`](Papers/arxiv_2101_00966/CubeWitness.lean) | §2.1–2.2 (`Q₃` witness) | `cubeSimpleFoam`, `cubeCombFoam`, `cube_interior_edge_rupturable`, `cube_boundary_edge_rupturable`, `cube_wall_edge_not_rupturable` |
| [`EdgeRuptureSurgery.lean`](Papers/arxiv_2101_00966/EdgeRuptureSurgery.lean) | §2.3, Def. 7, Lemma 3 (`manuscript.tex:647-714`) | `RuptureSite`, `RuptureSite.graph`, `RuptureSite.planarMap`, `rupturable_not_sameFace`, `RuptureSite.graph_connected` |
| [`EdgeRuptureOuter.lean`](Papers/arxiv_2101_00966/EdgeRuptureOuter.lean) | §2.3, Theorem 1 (`manuscript.tex:647-733`) | `RuptureSite.outerVertList`, `three_le_outerVertList_length`, `outerVertList_isSimpleCycle` |
| [`EdgeRuptureEmbedding.lean`](Papers/arxiv_2101_00966/EdgeRuptureEmbedding.lean) | §2.3, Theorem 1 | `RuptureSite.sitePoly`, `site_isPlanarDrawing`, `site_cycleCurve_eq` |
| [`EdgeRuptureRealizability.lean`](Papers/arxiv_2101_00966/EdgeRuptureRealizability.lean) | §2.3, Theorem 1 | `realizable_on_vertSet`, `ruptureGraph`, `rupturePlanarMap`, `rupture_realizable` |
| [`EdgeRupture.lean`](Papers/arxiv_2101_00966/EdgeRupture.lean) | §2.3, Def. 7, Theorem 1 (`manuscript.tex:647-733`) | `edgeRupture`, `edgeRupture_verts_card`, `edgeRupture_innerFaces_card`, `three_le_faceSize_of_edgeRupture` |
| [`EdgeRuptureFaces.lean`](Papers/arxiv_2101_00966/EdgeRuptureFaces.lean) | §2.3, Def. 7, Lemma 2 | `isoFaceEquiv`, `faceSize_f3'`, `faceSize_f1'`, `faceSize_f2'`, `innerFaceSizes_eq_planar` |
| [`EdgeRuptureReactions.lean`](Papers/arxiv_2101_00966/EdgeRuptureReactions.lean) | §2.3, Lemma 2, Fig. 6(b) (`manuscript.tex:664-696`) | `edgeRupture_reacttypes`, `edgeRupture_sideSumFoam_diff`, `yv1_mem_f2'`, `yv2_mem_f3'`, `edgeRupture_fig3b_darts` |
| [`AtypicalReactions.lean`](Papers/arxiv_2101_00966/AtypicalReactions.lean) | Appendix A (`manuscript.tex:470-472`, `1347-1448`, Fig. 12) | `isBridge_iff_sameFace_symm`, `two_bridges_force_third`, `ConfigKind`, `ReactionType`, `sideSum_diff_eq`, `isthmusNbrF1'`, `isthmusNbrF23'` |
| [`TenVertGeom.lean`](Papers/arxiv_2101_00966/TenVertGeom.lean) | 10-vertex planar ray/segment toolkit | `angleLess`, `zOfInt`, `ccwAngle_zOfInt_lt`, `segSep`, `ptNotOnSeg`, `bentPoly12` |
| [`TenVertSpec.lean`](Papers/arxiv_2101_00966/TenVertSpec.lean) | Certified 10-vertex cubic planar foams | `TenVertSpec`, `TenVertSpec.toSimpleFoam`, `TenVertSpec.toCombinatorialFoam` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2101_00966/ErrataCounterexamples.lean) | Errata disproofs (`manuscript.tex:559-561, 581, 585-587, 610-615, 664, 721-726, 1120`) | `errataOverlapFoam`, `errataAdjFoam`, `erratum_lemma_one_literal`, `erratum_def5_interior_literal`, `erratum_def5a_without_disjoint`, `erratum_def6_literal_closure_fails`, `erratum_def7_facerepend_reversed`, `erratum_eq_foam2nd_literal` |
| [`NetworkMarkovChain.lean`](Papers/arxiv_2101_00966/NetworkMarkovChain.lean) | §2.3 Eq. (13), §5 Eq. (45) / Figure 11 (`manuscript.tex:735-757, 1269-1276`) | `networkStepPMF`, `networkKernel`, `networkChain`, `networkStepPMF_eq_uniform`, `networkChain_ae_step`, `gelFractionFoam` |
| [`MeanFieldModel.lean`](Papers/arxiv_2101_00966/MeanFieldModel.lean) | §3 Eqs. (14)–(15), §4 Eq. (18), §5 (`manuscript.tex:791-926, 1257-1279`) | `MeanFieldSpace`, `MeanFieldState`, `probQ`, `probQTilde`, `meanFieldStepPMF`, `meanFieldKernel`, `meanFieldChain`, `scaledDensity_isCadlag`, `normalizedDensity`, `gelFractionMeanField` |
| [`KineticEquations.lean`](Papers/arxiv_2101_00966/KineticEquations.lean) | §4 Eqs. (19), (34)–(35), (40), (43)–(44) (`manuscript.tex:953-1121`) | `kinP`, `kinPTilde`, `kernelKF`, `totalGrowthH`, `ode0_iff_ode1`, `tsum_totalGrowthH`, `tsum_mul_totalGrowthH`, `m2Smol`, `foam1nd_eq_exactFoam2ndRHS` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2101_00966
lake exe axioms --module Papers.arxiv_2101_00966
```

## Formalization Notes

The notes below record source statement discrepancies identified while formalizing Joseph Klobusicky, *"Markov models of coarsening in two-dimensional foams with edge rupture"* (`arXiv:2101.00966v2`, `manuscript.tex`). Each item below is refuted under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_00966/ErrataCounterexamples.lean) and repaired in the main modules.

### Formally Refuted and Repaired Statement Discrepancies

#### 1. Lemma 1 wording (`manuscript.tex:559-561`)
- **Printed source**: *"If $e$ has four neighbors, then two will be vertex neighbors, and two will be vertex neighbors."*
- **Discrepancy**: In every combinatorial foam `𝒢 : CombinatorialFoam`, an edge has at most two edge neighbors and at most two vertex neighbors, so `(vertexNeighbors 𝒢 e).card ≤ 2` and can never equal `4`.
- **Disproof theorem**: `Papers.arxiv_2101_00966.erratum_lemma_one_literal` (universal bound `(vertexNeighbors 𝒢 e).card ≠ 4` plus concrete non-vacuous witness on `cubeCombFoam` edge `s(4, 5)`).
- **Repair**: `Papers.arxiv_2101_00966.lemma_one_neighbors` in [`CombinatorialFoam.lean`](Papers/arxiv_2101_00966/CombinatorialFoam.lean) states the intended decomposition into two edge neighbors and two disjoint vertex neighbors.

#### 2. Definition 5 typical interior edge wording (`manuscript.tex:581`)
- **Printed source**: *"An edge with four edge neighbors is a typical interior edge."*
- **Discrepancy**: Because `(edgeNeighbors 𝒢 e).card ≤ 2` for every edge in every combinatorial foam, no edge can have four edge neighbors.
- **Disproof theorem**: `Papers.arxiv_2101_00966.erratum_def5_interior_literal` (universal refutation `(edgeNeighbors 𝒢 s(d.fst, d.snd)).card ≠ 4` paired with the non-vacuous `cubeCombFoam` interior edge `s(4, 5)` satisfying the repaired condition).
- **Repair**: `Papers.arxiv_2101_00966.IsTypicalInteriorEdge` in [`CombinatorialFoam.lean`](Papers/arxiv_2101_00966/CombinatorialFoam.lean) requires an interior edge with `(allNeighbors 𝒢 e).card = 4` (two edge neighbors and two disjoint vertex neighbors).

#### 3. Definition 5(a) missing disjointness (`manuscript.tex:585-587`)
- **Printed source**: *"one and only one vertex of $e$ is in $\partial S$, and $e$ has two edge neighbors and one vertex neighbor"*.
- **Discrepancy**: Without requiring `Disjoint (edgeNeighbors 𝒢 e) (vertexNeighbors 𝒢 e)`, the single vertex neighbor can coincide with one of the two edge neighbors (so the edge has only two distinct neighboring faces, violating the non-overlapping neighbor geometry assumed by edge rupture).
- **Disproof theorem**: `Papers.arxiv_2101_00966.erratum_def5a_without_disjoint` constructs a 10-vertex planar cubic foam `errataOverlapFoam` where edge `e = s(0, 3)` has `0 ∈ ∂S`, `3 ∉ ∂S`, `(edgeNeighbors).card = 2`, and `(vertexNeighbors).card = 1`, yet `¬ Disjoint (edgeNeighbors errataOverlapFoam e) (vertexNeighbors errataOverlapFoam e)` and `(allNeighbors errataOverlapFoam e).card = 2`.
- **Repair**: `Papers.arxiv_2101_00966.IsTypicalBoundaryEdge` in [`CombinatorialFoam.lean`](Papers/arxiv_2101_00966/CombinatorialFoam.lean) adds `Disjoint (edgeNeighbors 𝒢 e) (vertexNeighbors 𝒢 e)` to clause (a).

#### 4. Definition 6 and Theorem 1 closure guards (`manuscript.tex:610-615, 721-726`)
- **Printed source**: Definition 6 requires a typical edge whose vertex neighbors have `≥ 4` sides and at least one edge neighbor has `≥ 4` sides; Theorem 1 states that $\Phi_e(\mathcal{G}) \in \mathcal{C}(S)$ for every $e \in \mathcal{R}(\mathcal{G})$.
- **Discrepancy**: Two structural guards needed for simple-graph and outer-cycle closure are omitted from literal Definition 6:
  1. Smoothing `u₀` (or `v₀`) adds the edge `{u₁, u₂}` (resp. `{v₁, v₂}`), which produces a parallel multi-edge or collapsed outer boundary when `u₁` and `u₂` are already adjacent in `G` (or when `u₁, u₂` coincides with `v₁, v₂`).
  2. Deleting boundary vertices of `e` from `outer` must leave at least `3` vertices on the simple outer cycle tracing $\partial S$.
- **Disproof theorem**: `Papers.arxiv_2101_00966.erratum_def6_literal_closure_fails` constructs a 10-vertex planar cubic foam `errataAdjFoam` where boundary spoke `e = s(0, 3)` satisfies repaired `IsTypicalBoundaryEdge`, all vertex neighbors have `5 ≥ 4` sides, and an edge neighbor has `5 ≥ 4` sides, yet `u₁ = 1` and `u₂ = 2` are already adjacent (`G.Adj 1 2`) and removing `0 ∈ ∂S` leaves only `2 < 3` outer vertices.
- **Repair**: `Papers.arxiv_2101_00966.IsRupturable` in [`CombinatorialFoam.lean`](Papers/arxiv_2101_00966/CombinatorialFoam.lean) includes `¬ G.Adj u₁ u₂`, `¬ G.Adj v₁ v₂`, `s(u₁, u₂) ≠ s(v₁, v₂)`, and the outer-cycle length bound `3 + b ≤ outer.length`, under which Theorem 1 (`edgeRupture_verts_card`, `edgeRupture_innerFaces_card`, `three_le_faceSize_of_edgeRupture`, `RuptureSite.rupture_realizable`) holds in full generality.

#### 5. Eq. (9) reversed dart order vs. Figure 6(b) (`manuscript.tex:664`)
- **Printed source**: Eq. (9) prints $f_2' = [v_2, v_1, A_3]$ alongside $f_3' = [u_1, u_2, A_4, v_2, v_1, A_2]$.
- **Discrepancy**: In the counterclockwise left-loop convention (Figure 6(b), `configs3.eps`), $f_3'$ traverses $(v_2 \to v_1)$ while $f_2'$ traverses $(v_1 \to v_2)$, so $f_2' = [v_1, v_2, A_3]$. Using `[v₂, v₁, A₃]` would repeat the directed dart $(v_2 \to v_1)$ in both faces.
- **Disproof theorem**: `Papers.arxiv_2101_00966.erratum_def7_facerepend_reversed` (supported by `edgeRupture_fig3b_darts` in [`EdgeRuptureReactions.lean`](Papers/arxiv_2101_00966/EdgeRuptureReactions.lean), which records the Figure 6(b) dart orientation) evaluates `edgeRupture cubeCombFoam s(4, 5)` and proves that dart `(v₁ → v₂)` lies in the `3`-gon `f₂'`, whereas `(v₂ → v₁)` lies in the `4`-gon `f₃'` together with `(u₁ → u₂)`.
- **Repair**: `EdgeRuptureSurgery` / `EdgeRuptureReactions` follow Figure 6(b) consistently (`f₂' = [v₁, v₂, A₃]`).

#### 6. Eq. (44) numerator sign (`manuscript.tex:1120`)
- **Printed source**:
  $$\dot m_2 = \frac{2m_2^2-16m_1m_2+16m_1^2-126u_3^2}{m_1^2(1-p_3^2)}-\frac{4m_2-2m_1-30u_3}{m_1-3u_3}.$$
- **Discrepancy**: In Eq. (43), the full sum over `(i, j) ≥ (3, 3)` evaluates to $2m_2^2 - 16m_1m_2 + 16m_1^2$, and the `(3, 3)` term contributes $(2\cdot 9 - 8\cdot 6 + 16)(3u_3)^2 = -14 \cdot 9 u_3^2 = -126 u_3^2$. Excluding `(3, 3)` subtracts $-126 u_3^2$, giving $+ 126 u_3^2$ in the numerator rather than $- 126 u_3^2$.
- **Disproof theorem**: `Papers.arxiv_2101_00966.erratum_eq_foam2nd_literal` exhibits `u = 1_{3} + 1_{4}` (`m₁ = 7`, `m₂ = 25`, `u₃ = 1`), satisfying every kinetic hypothesis, where `foam1nd u = exactFoam2ndRHS 7 25 1 ≠ literalFoam2ndRHS 7 25 1` (differing by `63 / 10`).
- **Repair**: `exactFoam2ndRHS` and `foam1nd_eq_exactFoam2ndRHS` in [`KineticEquations.lean`](Papers/arxiv_2101_00966/KineticEquations.lean) use `+ 126 u₃²`.

### Additional Formalization Notes (Non-Refuted Hypotheses & Minor Typographic Slips)

- **First-moment growth sum (`manuscript.tex:1060`, Eq. (35))**: Absolute convergence of $\sum_{n \ge 3} n H_n[u] = -6$ uses finite second moment $\sum_{k \ge 3} k^2 u_k < \infty$; `tsum_mul_totalGrowthH` assumes `Summable (fun k ↦ (k : ℝ)^2 * u k)` explicitly.
- **Appendix A Figure 12 caption (`manuscript.tex:1361-1362`)**: The caption writes *"$k$-gon"* once when referring to the $j$-gon inside the left arc of length $L$ for the isthmus and isthmus+wall diagrams; the reaction formulas in `nonrups.eps` and [`AtypicalReactions.lean`](Papers/arxiv_2101_00966/AtypicalReactions.lean) use `j` consistently.
- **Appendix A isthmus-neighbor loop label (`manuscript.tex:1444`)**: The updated vertex-neighbor left loop is printed as $f_2' = [v_1, v_2, A_2]$ (a label slip for $f_1'$ / `isthmusNbrF1'` in [`AtypicalReactions.lean`](Papers/arxiv_2101_00966/AtypicalReactions.lean), where $f_2, f_3$ merge into `isthmusNbrF23'`).

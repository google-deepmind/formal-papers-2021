# Learn Global and Optimize Local: A Data-Driven Methodology for Last-Mile Routing (`arXiv:2112.01937`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (with standard axioms `propext`, `Classical.choice`, and `Quot.sound`) of
Mayukh Ghosh, Alex Kuiper, Roshan Mahes, and Donato Maragno, *Learn Global and Optimize Local: A
Data-Driven Methodology for Last-Mile Routing*.

## Formalization Notes

All references below are to the compiled source `main.tex`
(`arXiv:2112.01937`, 2021-12-03) of Mayukh Ghosh, Alex Kuiper, Roshan Mahes, and Donato Maragno,
*Learn Global and Optimize Local: A Data-Driven Methodology for Last-Mile Routing*.

### 1. Open TSP endpoint specification in iterative zone patching

- **Source location**: `main.tex` (`arXiv:2112.01937`), Section 3.3
  (lines 441–446) and Appendix Algorithm 2 (lines 984–985).
- **Note**: Section 3.3 describes solving an open TSP (OTSP) for each zone with
  the previous zone's last stop as the starting point and an additional stop `AddStop` from the next
  zone added for direction, and then states: *"Naturally, after the solution for an OTSP is found
  with the additional stop added, the last stop is removed from the solution such that for the
  subsequent zone the starting point is again a stop in its previous zone."* When the OTSP fixes
  only the starting point and leaves the terminal vertex unconstrained (free-endpoint OTSP), an
  optimal path may visit `AddStop` before finishing the current zone, so removing the final stop
  discards a stop of the current zone and retains `AddStop`.
- **Counterexample**: Proved in `Papers/arxiv_2112_01937/HierarchicalTSP.lean` on the four-point
  planar Euclidean configuration `sharpPts` (`0 = (0, 0)` station, `1 = (1, 0)` and `2 = (3, 0)`
  in Zone A, and `3 = (2, 0)` as the Zone B guide stop):
  - `Papers.arxiv_2112_01937.sharpFreePath_isFreeOTSP` and `sharpFreePath_is_min`: the free-
    endpoint path `[0, 1, 3, 2]` attains the global minimum Euclidean cost `3`, whereas every
    path ending at `3` has cost at least `4` (`sharpFixed_pathCost_ge`).
  - `Papers.arxiv_2112_01937.sharpFreePath_guide_interior`: `[0, 1, 3, 2].dropLast` retains
    guide stop `3` and discards Zone A stop `2`.
- **Formalized statement**: Modeling each within-zone subproblem as a fixed-endpoint (`s-t`) OTSP
  from `PrevStop` to `AddStop` (`Papers.arxiv_2112_01937.IsFixedOTSP`, chained via
  `IsOTSPPatchChain`) guarantees that removing the trailing stop always removes `AddStop`, yielding
  a valid Hamiltonian tour (`patchOTSPPaths_isTSPTour`) that recovers the predicted zone sequence
  (`toZoneSeq_patchOTSPPaths_eq`).

### 2. Vanishing of `route_score` on non-identical reversed routes

- **Source location**: `main.tex` (`arXiv:2112.01937`), Section 4.1
  (lines 491–495 and 528–535).
- **Note**: Line 535 states for
  $\mathrm{route\_score} = \frac{\mathrm{SD}_{\mathrm{stop}}(A, B) \cdot
  \mathrm{ERP}_{\mathrm{norm}}(A, B)}{\mathrm{ERP}_{\mathrm{edit}}(A, B)}$ that *"a lower route
  score means that the predicted sequence coincides more with the realized sequence; `0` means they
  are exactly the same."* However, for any duplicate-free route $A$ with at least three stops
  ($n \ge 2$), the full reversal $B = A^{\mathrm{rev}}$ satisfies $B \ne A$ and
  $\mathrm{ERP}_{\mathrm{edit}}(A, B) > 0$, while $|a_i - a_{i-1}| = 1$ for every consecutive pair
  so $\mathrm{SD}_{\mathrm{stop}}(A, B) = 0$ and $\mathrm{route\_score}(A, B) = 0$. (Additionally,
  when $B = A$, $\mathrm{ERP}_{\mathrm{edit}}(A, A) = 0$, so the ratio evaluates to $0/0$ unless
  defined to be $0$ by convention.)
- **Counterexamples**: Proved in `Papers/arxiv_2112_01937/Metrics.lean` and
  `Papers/arxiv_2112_01937/Pipeline.lean`:
  - `Papers.arxiv_2112_01937.sdStop_eq_zero_iff`: for `2 ≤ n`, `sdStop a = 0` holds if and
    only if `a = 1 ∨ a = Fin.revPerm`.
  - `Papers.arxiv_2112_01937.routeScore_reverse_eq_zero` and
    `Papers.arxiv_2112_01937.pipeline_routeScore_reverse_counterexample`: on any duplicate-free
    route `A` of length at least `3` (including the 6-stop patched tour `[0, 1, 2, 3, 4, 5]`),
    `A.reverse ≠ A` and `0 < erpEdit A A.reverse`, yet `routeScore t A A.reverse = 0`.
- **Formalized statement**: `routeScore` is nonnegative (`routeScore_nonneg`) and equals `0` on
  identical duplicate-free routes under diagonal-minimal travel times (`routeScore_self`) as well
  as exact reversals (`sdSeq_reverse`); uniqueness at `0` holds modulo route reversal (and with
  `0 / 0 = 0` convention at `A = B`).

## Source & Attribution

- **Title**: *Learn Global and Optimize Local: A Data-Driven Methodology for Last-Mile Routing*
- **Author(s)**: Mayukh Ghosh, Alex Kuiper, Roshan Mahes, Donato Maragno
- **Copyright**: Copyright © 2021 Mayukh Ghosh, Alex Kuiper, Roshan Mahes, Donato Maragno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01937 (`arXiv:2112.01937v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all formalizable mathematical definitions, algorithmic procedures,
optimization formulations, structural invariants, and evaluation metrics in
`main.tex` (`arXiv:2112.01937`):

- **Section 2.1 (Traveling Salesman Problem & MTZ Formulation)**: closed Hamiltonian tours, open
  TSP paths, and the Miller–Tucker–Zemlin (MTZ) integer programming formulation with a complete
  equivalence proof (`Papers/arxiv_2112_01937/HierarchicalTSP.lean`).
- **Section 3.1 & Appendix Algorithm 1 (Learning Zone Preferences)**: planar route representation
  in `EuclideanSpace ℝ (Fin 2)`, run-length compression, iterative and canonical duplicate-zone
  reduction (`toZoneSeq`) with verification of Examples 1 and 2, station-augmented transition
  count matrices (`countMatrix`), and Eulerian flow conservation
  (`Papers/arxiv_2112_01937/ZoneSequence.lean`).
- **Sections 3.2 & 4.3 (Transition, Distance, Travel-Time, and Cost Matrices)**: row-stochastic
  Markov transition matrix `P` (`Matrix.rowStochastic`), zone centroids, normalized Euclidean
  distance matrix `D`, closest-stop selection, normalized travel-time matrix `T`, linear and
  station-adjusted cost matrices (Eqs. (2)–(3)), boundary specializations (`ω = 0`, `ω = 1`,
  `ω_L = 1`), monotonicity, and Lipschitz sensitivity (`Papers/arxiv_2112_01937/CostMatrix.lean`).
- **Section 3.3 & Appendix Algorithm 2 (Predicting the Stop Sequence)**: iterative fixed-endpoint
  within-zone OTSP patching (`IsOTSPPatchChain`, `patchOTSPPaths`), Hamiltonian tour validity,
  exact zone-sequence recovery, telescoping travel-time identity, full-TSP lower bound, and a
  four-point planar sharpness witness for unguided free-endpoint OTSP
  (`Papers/arxiv_2112_01937/HierarchicalTSP.lean`).
- **Section 4.1 (Route Prediction Metrics)**: sequence deviation (`sdStop`, `sdZone`) with exact
  vanishing characterization, insertion–deletion and Levenshtein edit counts (`erpEdit`,
  `erpEditLevenshtein`), normalized travel times (`timeNorm`, `erpNorm`), composite scores
  (`erpRatio`, `routeScore`, `performance`, Eq. (4)), and reversal degeneracy
  (`Papers/arxiv_2112_01937/Metrics.lean`).
- **End-to-End Integration & Benchmark**: unified Algorithm 1 + Algorithm 2 pipeline and a concrete
  three-zone, six-stop planar Euclidean instantiation (`Papers/arxiv_2112_01937/Pipeline.lean`).

Empirical benchmarks on the Amazon Last-Mile Routing Research Challenge dataset (Sections 4.2–4.4,
experimental plots/tables) and narrative literature review / discussion (Sections 1, 2.2–2.4, and 5)
are outside the scope of this formalization. Two statement clarifications in Sections 3.3 and 4.1
are documented with compiling counterexamples and amended formulations in
`## Formalization Notes`.

## Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 3.1, Alg. 1 | `Papers.arxiv_2112_01937.ZoneSequence` | `RouteStop`, `Route`, `runLengthEncode`, `toZoneSeq`, `example1_toZoneSeq`, `example2a_toZoneSeq`, `example2b_toZoneSeq`, `countMatrix`, `sum_countMatrix_out_eq_in` |
| Sections 3.2, 4.3 (Eqs. (2)–(3)) | `Papers.arxiv_2112_01937.CostMatrix` | `transitionMatrix`, `transitionMatrix_mem_rowStochastic`, `zoneCenter`, `normalizedDistMatrix`, `closestStopToCenter`, `normalizedTimeMatrix`, `stationWeightMatrix`, `generalCostMatrix`, `linearCostMatrix` |
| Sections 2.1, 3.2–3.3, Alg. 2 | `Papers.arxiv_2112_01937.HierarchicalTSP` | `IsTSPTour`, `IsFixedOTSP`, `IsFreeOTSP`, `IsMTZSolution`, `exists_isTSPTour_eq_mtzObj_iff`, `IsOTSPPatchChain`, `patchOTSPPaths_isTSPTour`, `toZoneSeq_patchOTSPPaths_eq`, `sum_pathCost_isOTSPPatchChain`, `sharpFreePath_is_min` |
| Section 4.1 (Eq. (4)) | `Papers.arxiv_2112_01937.Metrics` | `sdStop`, `sdStop_eq_zero_iff`, `sdZone`, `erpEdit`, `editDist_le_erpEdit`, `timeNorm`, `erpNorm`, `erpRatio`, `routeScore`, `routeScore_reverse_eq_zero`, `performance` |
| End-to-End Pipeline | `Papers.arxiv_2112_01937.Pipeline` | `learnTransitionMatrix`, `learnStationAdjustedCost`, `extractZoneSeq`, `pipeline_isTSPTour`, `pipeline_recovers_zoneSeq`, `demoZoneTour_is_optimal`, `demoPaths_telescoping_cost`, `pipeline_routeScore_reverse_counterexample` |
| Umbrella export | `Papers.arxiv_2112_01937` | Re-exports all five paper modules |

# Exact and Approximation Algorithms for Many-To-Many Point Matching in the Plane

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sayan Bandyapadhyay, Anil Maheshwari, and Michiel Smid,
*"Exact and Approximation Algorithms for Many-To-Many Point Matching in the Plane"*
(`arXiv:2109.07524`).

All 17 compiled statements (3 theorems, 8 lemmas, 5 observations, and 1 claim) from
`main.tex` are formally proved in Lean 4 (`v4.36.0`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
megatheorem or custom axioms. One literal equality in Lemma 1(ii) (`main.tex:470-472`) is
documented with a concrete 4-point planar counterexample and its sharp repaired inequality
(`cost ≤ C`) in `## Formalization Notes` below.

## Source & Attribution

- **Title**: *Exact and Approximation Algorithms for Many-To-Many Point Matching in the Plane*
- **Author(s)**: Sayan Bandyapadhyay, Anil Maheshwari, Michiel Smid
- **Copyright**: Copyright © 2021 Sayan Bandyapadhyay, Anil Maheshwari, Michiel Smid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.07524 (`arXiv:2109.07524v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2109_07524` across 15 standalone Lean 4 modules
under `Papers/arxiv_2109_07524/`, reusing canonical upstream carriers from `Mathlib`
(`EuclideanSpace ℝ (Fin 2)`, `Asymptotics.IsBigO`) and `Cslib` / `CslibFrontier`
(`Cslib.Algorithms.Lean.MaxFlow.{IsMatching, IsPerfectMatching, IsMinCostPerfectMatching, IsAugmentingPath, augment, matchedLeft, matchedRight}`, `Cslib.DataStructure.AVLTree`).

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2109_07524/Defs.lean` | Planar points, many-to-many matchings, optimal cost, bipartite reduction `I = (G, c)`, 1-feasible / 1-optimal duals, and `PlanarNN` interface (`PlanarNN.canonical`, `mkImplicitReductionWithNN`) |
| `Papers/arxiv_2109_07524/ReductionAndTwoApprox.lean` | Lemma 1 (`lem:equiv-many-perfect`, `lemma1_reduction_withNN_time_bound`) + Lemma 1(ii) counterexample & sharp repair; Section 4 nearest-neighbor 2-approximation (`twoApproxWithNN`, `thm_twoApprox`) |
| `Papers/arxiv_2109_07524/ExactHungarian.lean` | Section 3 exact Hungarian algorithm specification, dual-offset invariant, 3-component decomposition `exactDS_min_iff`, and specification-level `thm_exact_perfect` |
| `Papers/arxiv_2109_07524/ExactHungarianDSBase.lean` | `DynamicBCP` planar `𝒟₁` interface with `ValidReach` / `HasAmortizedCostBounds` + `DynamicBCP.canonical`, `AVLTree (ℝ ×ₗ ℕ)` heaps `H₁ʳ`, `H₁ᵇ`, `H₂₃`, `ExactDS`, `exactDSSearchInit`, `exactDSQuery`, and `exactDSDualAdjust` |
| `Papers/arxiv_2109_07524/ExactHungarianDS.lean` | Executed 3-component exact Hungarian algorithm wired to `PlanarNN` + `DynamicBCP` (`exactDSHungarianWithNN`, `exactDSManyToManyWithNN`, `exactDSChargeTotalWithNN`, `thm_exact_perfect_ds`, `exactDSHungarian_nonvacuity`) |
| `Papers/arxiv_2109_07524/AspectRatioAndBiclique.lean` | Lemma `lem:bounded-aspect-ratio` (`boundedAspectRatio_spec`), `BicliqueInstance` carrier, and planar dyadic-grid bi-clique cover `gridBicliqueInstanceOf` / `gridBicliqueInstance` |
| `Papers/arxiv_2109_07524/GridBicliqueBuild.lean` | Algorithmic `AVLTree`-based dyadic-grid bi-clique builder (`gridBicliqueInstanceAVLOf`, `gridBuildVisitsOf`, `gridBuildVisitsOf_le`) and equivalence proofs |
| `Papers/arxiv_2109_07524/MatchDSBase.lean` | Shared `AVLTree` batch-insertion/search/erase helpers, `O(1)` two-sided `Vector`-backed `MateTable`, vertex-index lists `I(u)`/`I(v)`, and `MATCH` construction |
| `Papers/arxiv_2109_07524/MatchDSAdvance.lean` | `MATCH` state, `AUGMENTING_PATH(v)` via `MateTable`, backtracking, path-invariant Claim, and Observation `obs:unmatched_only` |
| `Papers/arxiv_2109_07524/MatchDS.lean` | Full `FIND_MAXIMAL_APS` algorithm with threaded `MateTable` (`findMaximalAPsWithMate_correct`, `findMaximalAPsWithMate_time_bound`) |
| `Papers/arxiv_2109_07524/HungarianSearchDSBase.lean` | Multi-level `AVLTree` heap hierarchy `HSHeaps`, construction space/time Observation, and batch clique updates |
| `Papers/arxiv_2109_07524/HungarianSearchDSUpdates.lean` | `HSHeaps.{addLeft, removeRight, updateClosestPair, queryMin}` and amortized charge bounds |
| `Papers/arxiv_2109_07524/HungarianSearchDS.lean` | Full 1-feasible Hungarian search with threaded `MateTable` (`gtHungarianSearchWithMate_spec`, `gtHungarianSearchWithMate_time_bound`), matched-edge Observation (`main.tex:707-709`), and path reconstruction |
| `Papers/arxiv_2109_07524/GabowTarjanScaling.lean` | 1-optimal cost bound Lemma (`main.tex:628-630`), `(n + 1)`-scaling exactness, `gtMatch` (`≤ 4√n + 4` phases), and full bit-scaling `gtScaling` |
| `Papers/arxiv_2109_07524/GabowTarjanPTAS.lean` | Lemma (`main.tex:715-717`), Theorem 3 (`thm:ptas-perfect`) executing `ptasPrepWithNN` + `gridBicliqueInstanceAVLOf` + `gtScaling` in `O((1/ε)² · n^{3/2} · (log n)³)` total work, and joint witnesses |

## Formalized Results

Every compiled statement in `main.tex` (`\end{document}` at line 835)
maps 1-to-1 to verified declarations under `namespace Papers.arxiv_2109_07524`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Lemma 1 (`lem:equiv-many-perfect`, L470–472) | `equiv_many_to_perfect_forward`, `not_literal_equiv_many_perfect_part_ii`, `perfectToManyToManyIdx_cost_le`, `equiv_many_to_perfect_backward`, `m2mIdxOptCost_eq_reductionOptCost`, `m2mOptCost_eq_reductionOptCost`, `mkImplicitReductionWithNN`, `lemma1_reduction_withNN_time_bound` | `Defs`, `ReductionAndTwoApprox` |
| Theorem 1 (`thm:exact-perfect`, L503–505) | `exactDSHungarianWithNN`, `exactDSManyToManyWithNN`, `exactDSChargeTotalWithNN`, `thm_exact_perfect_ds`, `exactDSHungarian_nonvacuity` (`ExactHungarian.thm_exact_perfect` spec form) | `ExactHungarianDS`, `ExactHungarian` |
| Observation (L537–539, dual offset) | `exactSearch_dual_offset_inv`, `exactSearch_delta_eq` | `ExactHungarian` |
| Theorem 2 (`thm:2approx`, L563–565) | `twoApproxWithNN`, `twoApproxIdxWithNN`, `twoApproxWithNN_spec`, `twoApproxWithNN_nonvacuity`, `twoApproxMatching`, `thm_twoApprox` | `ReductionAndTwoApprox` |
| Lemma (L569–571, factor-2 bound) | `twoApproxIdxWithNN_cost_le_two_mul`, `twoApproxMatchingIdx_cost_le_two_mul`, `twoApproxMatching_cost_le_two_mul` | `ReductionAndTwoApprox` |
| Theorem 3 (`thm:ptas-perfect`, L604–606) | `ptasPrepWithNN`, `ptasPerfectMatchingWithNN`, `ptasManyToManyWithNN`, `ptasChargeTotalWithNN`, `ptasPerfectMatchingWithNN_approx`, `ptasManyToManyWithNN_approx`, `ptasBuildVisitsWithNN_le`, `thm_ptas_perfect` | `GridBicliqueBuild`, `GabowTarjanPTAS` |
| Lemma (L628–630, 1-optimal bound) | `oneOptimal_cost_bound` | `GabowTarjanScaling` |
| Lemma (`lem:bounded-aspect-ratio`, L673–675) | `boundedAspectRatio_spec` | `AspectRatioAndBiclique` |
| Observation (L707–709, matched edges in forest) | `gtSearch_matched_edge_inv`, `gtSearch_crossing_unmatched` | `HungarianSearchDS` |
| Lemma (L715–717, Gabow–Tarjan on `I₁`) | `gtScaling_spec`, `lemma_gt_on_bounded_instanceAVLOf`, `lemma_gt_on_bounded_instanceAVL`, `gtBoundedWorkBound_isBigO` | `GabowTarjanScaling`, `GabowTarjanPTAS` |
| Observation (`obs:unmatched_only`, L734–736) | `extend_probes_unmatched_only` | `MatchDSAdvance` |
| Claim (L738–740, `AUGMENTING_PATH` invariant) | `augmentingPath_path_invariant` | `MatchDSAdvance` |
| Observation (L751–753, `MATCH` build) | `matchDS_build_space_and_time` | `MatchDSBase` |
| Lemma (`lem:match-correctness`, L777–779) | `findMaximalAPsWithMate_correct` | `MatchDS` |
| Lemma (`lem:match-time`, L786–788) | `findMaximalAPsWithMate_time_bound` | `MatchDS` |
| Observation (L810–812, HS DS build) | `hungarianSearchDS_build_space_and_time` | `HungarianSearchDSBase` |
| Lemma (`lem:hstime`, L818–820) | `gtHungarianSearchWithMate_spec`, `gtHungarianSearchWithMate_time_bound` | `HungarianSearchDS` |

Joint non-vacuity of the main planar problem definitions and all three algorithms (exact,
2-approximation, and `(1 + ε)`-approximation at `ε = 1 / 2`) is verified on a concrete disjoint
non-collinear 5-point configuration (`|S| = 2`, `|T| = 3`) in `planar_nonvacuity_witness`
(`GabowTarjanPTAS.lean`, instantiating `PlanarNN.canonical` and `DynamicBCP.canonical`), and the
executed 3-component exact Hungarian algorithm is additionally inhabited for all inputs by
`exactDSHungarian_nonvacuity` (`ExactHungarianDS.lean`).

## Formalization Notes

- **Lemma 1, Part (ii) (`lem:equiv-many-perfect`, `main.tex:470-472`, `arXiv:2109.07524`)**:
  The statement in `main.tex:470-472` asserts that for any bipartite perfect matching of `I` of cost
  `C`, there is a corresponding many-to-many matching of `I'` of cost **equal** to `C`. When the
  perfect matching contains both a copy edge `(u, û) ∈ E₂` and a copy edge `(v̂, v) ∈ E₃` whose
  nearest-neighbor pairs coincide (i.e., `η_T(u) = v` and `η_S(v) = u`), both copy edges map to
  the same unordered pair `(u, v)` in the many-to-many matching, which is counted once rather than
  twice, strictly reducing the cost.
  - **Counterexample witness**: `Papers.arxiv_2109_07524.not_literal_equiv_many_perfect_part_ii`
    (`ReductionAndTwoApprox.lean`) constructs the non-degenerate 4-point disjoint planar instance
    `S = {(0, 0), (0, 1)}`, `T = {(2, 0), (2, 1)}` and the perfect matching
    `copyPerfectMatching 2 2` of `I` with cost `8`, and proves that **no** many-to-many matching
    between `S` and `T` has cost equal to `8` (every edge in `S × T` has length `2` or `√5`, and
    no subset sum equals `8`).
  - **Sharp repair and downstream preservation**: replacing "cost `C`" by "cost **at most** `C`"
    in part (ii) holds unconditionally (`perfectToManyToManyIdx_cost_le`,
    `equiv_many_to_perfect_backward`) and is sufficient for exact optimal-cost equivalence
    `OPT(I') = OPT(I)` (`m2mIdxOptCost_eq_reductionOptCost`, `m2mOptCost_eq_reductionOptCost`),
    exact optimality transfer (`isMinCostManyToManyIdx_of_minCostPerfect`), and preservation of
    every approximation factor `α` (`approx_m2mIdx_of_approx_perfect`). All downstream results
    (Theorems 1, 2, and 3) follow without loss.
- **Bounded aspect ratio guard (`lem:bounded-aspect-ratio`, `AspectRatioAndBiclique.lean`)**:
  `boundedAspectRatio_spec` requires `ε ≤ 2 * (nS + nT)` in addition to `0 < ε` (automatically
  satisfied in the PTAS regime `0 < ε ≤ 1`, and mathematically necessary whenever `C > 0` so that
  the clamped lower bound `ε * C / (2 * n)` does not exceed `C`).
- **Complexity model note**:
  - **Nearest-neighbor interface (`PlanarNN`)**: In Lemma 1 (`mkImplicitReductionWithNN`),
    Theorem 1 (`exactDSHungarianWithNN` / `thm_exact_perfect_ds`), Theorem 2 (`twoApproxWithNN` /
    `thm_twoApprox`), and Theorem 3 (`ptasPrepWithNN` / `ptasPerfectMatchingWithNN` /
    `thm_ptas_perfect`), planar nearest-neighbor preprocessing and queries are executed directly
    through `PlanarNN` (modelling Voronoi diagram + Kirkpatrick point location, and inhabited
    unconditionally by `PlanarNN.canonical`), so every theorem bounds the executed runtime counter.
  - **Exact Hungarian (`ExactHungarianDSBase`, `ExactHungarianDS`)**: The 3-component
    decomposition `𝒟 = (𝒟₁, H₁ʳ, H₁ᵇ, H₂₃)` and two-sided matching array are concretely
    executed: `H₁ʳ`, `H₁ᵇ`, and `H₂₃` are implemented on verified
    `Cslib.DataStructure.AVLTree (ℝ ×ₗ ℕ)` structures with explicit `searchVisits`, `minimumVisits`,
    and `eraseVisits` counters, and mate lookups/updates run in `O(1)` on `Vector`-backed
    `MateTable nS nT`. The external planar dynamic bichromatic closest-pair structure `𝒟₁`
    (`DynamicBCP`, inhabited by `DynamicBCP.canonical`) is parameterized by **amortized**
    build/operation cost bounds `DynamicBCP.HasAmortizedCostBounds` over reachable execution traces
    `DynamicBCP.ValidReach`, matching Kaplan et al. (2020) at `main.tex:554`. (`ExactHungarian`
    preserves the earlier specification-level `thm_exact_perfect` alongside `thm_exact_perfect_ds`.)
  - **PTAS & Scaling (`GridBicliqueBuild`, `MatchDS*`, `HungarianSearchDS*`, `GabowTarjan*`)**:
    The dyadic-grid bi-clique construction (`gridBicliqueInstanceAVLOf`, `ptasBuildVisitsWithNN`),
    `MATCH`, the multi-level Hungarian Search heap hierarchy (`HSHeaps`), and two-sided `O(1)`
    mate-table lookups/updates (`MateTable`) are all concretely executed on
    `Cslib.DataStructure.AVLTree` and `Vector`. In `MatchDS` and `HungarianSearchDS`,
    `findMaximalAPsWithMate_time_bound` and `gtHungarianSearchWithMate_time_bound` are the primary
    `lem:match-time` / `lem:hstime` lemmas wired directly into `gtScaling` and
    `ptasPerfectMatchingWithNN` with zero `matchPartner` scans (while `Finset`-wrapped
    `findMaximalAPs_time_bound` / `gtHungarianSearch_time_bound` remain as convenience wrappers).

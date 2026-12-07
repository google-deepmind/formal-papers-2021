# A Refined Approximation for Euclidean k-Means (`arXiv:2107.07358`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional Lean 4 formalization of *A Refined Approximation for Euclidean k-Means* by Fabrizio Grandoni, Rafail Ostrovsky, Yuval Rabani, Leonard J. Schulman, and Rakesh Venkat (`arXiv:2107.07358`), verified completely without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Refined Approximation for Euclidean k-Means*
- **Author(s)**: Fabrizio Grandoni, Rafail Ostrovsky, Yuval Rabani, Leonard J. Schulman, Rakesh Venkat
- **Copyright**: Copyright © 2021 Fabrizio Grandoni, Rafail Ostrovsky, Yuval Rabani, Leonard J. Schulman, Rakesh Venkat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.07358 (`arXiv:2107.07358v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

Every compiled definition, theorem, and analysis step in `main.tex` is formalized in `namespace Papers.arxiv_2107_07358`:

| Paper Reference (`main.tex`) | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Section 1 (`main.tex:119-121`) | Euclidean `k`-Means cost, cluster cost, centroid identity, pairwise identity `w_C = (1/(2\|C\|)) ∑ d²(j, j')` | `sqDist`, `sqDistToSet`, `optKMeansCost`, `sum_sqDist_eq_clusterCost_add`, `clusterCost_eq_pairwise` (`Defs.lean`) |
| Section 1.1 (`main.tex:140`) | `[DKKR03]` Lemma 24 polynomial-size center discretization (`(1 + ε)`-loss via centroids of `m`-tuples) | `dkkr03_discretization`, `exists_dkkrCentroid_cluster` (`LMPAnalysis.lean`), `dkkrCandidates` (`RatGeometry.lean`) |
| Section 1.1 (`main.tex:145-173`) | `LP_{k-Means}`, `LP_{FL}(λ)`, `DP_{FL}(λ)`, weak duality, LMP `ρ`-approximation | `KMeansLPSol`, `FacilityLocationLPSol`, `FacilityLocationDual`, `weak_duality_fl`, `weak_duality_kmeans`, `IsLMPApprox` (`Defs.lean`) |
| Section 2.1 (`main.tex:183-208`) | Primal-dual algorithm `JV(δ)` (dual-growth phase, opening times `t_i`, conflict graph `H`, maximal independent set `IS`) | `DualGrowthOutput`, `conflictAdj`, `distConflictAdj`, `IsMaximalIndepSetOn` (`LMPAnalysis.lean`); executable rational Phase 1 `jvDualGrowth` + `jvDualGrowth_toOutput_fields` (`JVAlgorithm.lean`) |
| Section 2.2 (`main.tex:212-271`) | `[ANSW20]` LMP analysis (Cases A, B, C and `ρ = max{1/(δ/2 - 1), (1 + √δ)²}`) | `lmp_caseA`, `lmp_caseB_centroid_lb`, `answ_caseB`, `lmp_caseC`, `answ_lmp_bound` (`LMPAnalysis.lean`) |
| Section 2.3 (`main.tex:273-294`) | Refined Case B averaging bound `c(j, S) ≤ Δ / s`, threshold `(δ/4) / (δ/2 - 1)`, exact optimal `δ*`, `ρ* = (1 + √δ*)² < 6.12903` | `refined_caseB`, `refined_caseB_improves_answ`, `refined_lmp_bound`, `refined_lmp_bound_deltaStar` (`LMPAnalysis.lean`); `two_lt_deltaStar`, `refined_balance_eq`, `rhoStar_lt` (`Defs.lean`) |
| Section 2.4 & **Theorem 1** (``, `main.tex:125-127`, `373-378`) | Deterministic polynomial-time `(ρ* + ε)`-approximation for Euclidean `k`-Means for any `ε > 0`, with `ρ* < 6.12903` | `theorem_euclidean_kmeans_approx`, `euclideanKMeansAlg_polyTime` (`PolyTime.lean`); `euclideanKMeansAlg_approx`, `exists_params_for_eps` (`Correctness.lean`); `pseudoApproxAlg_spec` (`PseudoApprox.lean`); `case2_for_guess_approx` (`Case2Proof.lean`); `interpolateDisjoint_spec`, `binarySearchLambda_bounds` (`GraphInterpolation.lean`) |
| Section 3 & **Theorem 2** (``, `main.tex:132-134`, `379-408`) | Cluster LP `LP'_{k-Means}`, two-pentagon and `2h`-pentagon instances in `ℝ²`, exact `w(1), w(2), w(3), w(4)`, fractional cost `5/2`, integral cost `(16 + √5)/6` (lower bound and attainment), integrality gap `≥ (16 + √5)/15 > 1.2157` | `ClusterKMeansLPSol` (`Defs.lean`); `pentagon_opt_k_cost_ge`, `optKMeansCost_multiPentagon_ge`, `optKMeansLP_multiPentagon_le`, `theorem_cluster_lp_integrality_gap_lb`, `theorem_integrality_gap_lb`, `theorem_integrality_gap_2h_pentagons`, `twoPentagon_opt_attained` (`IntegralityGap.lean`) |
| Non-vacuity witnesses | Unconditional non-degenerate witnesses for Theorem 1 (`dim = 2`, 4 points, `k = 2`) and Theorem 2 (`twoPentagonDemands`, `k = 5`, `F = twoPentagonMidpoints`) | `nonvacuity_kmeans_instance`, `nonvacuity_two_pentagon` (`PolyTime.lean`) |

## Module Overview

- `Papers/arxiv_2107_07358/Defs.lean`: Euclidean `k`-Means, cluster cost identities, `LP_{k-Means}`, `LP_{FL}(λ)`, `DP_{FL}(λ)`, `LP'_{k-Means}`, weak duality, and algebraic/numerical analysis of `δ*` and `ρ*`.
- `Papers/arxiv_2107_07358/IntegralityGap.lean`: Complete proof of Theorem 2 (``) for both `LP'_{k-Means}` and `LP_{k-Means}` on two and `2h` unit-side regular pentagons in `EuclideanSpace ℝ (Fin 2)`.
- `Papers/arxiv_2107_07358/LMPAnalysis.lean`: `[ANSW20]` and refined `JV(δ)` LMP analyses, perturbed dual-value LMP bound (`refined_lmp_perturbed`), dual Lipschitz continuity (`jv_dual_lipschitz`), `[DKKR03]` Lemma 24 discretization (`dkkr03_discretization`), and functional-graph independent set lemma.
- `Papers/arxiv_2107_07358/RatGeometry.lean`: Exact rational Euclidean geometry (`RatPoint`, `RatKMeansInstance`, `ratSqDist`, `ratCentroid`, `dkkrCandidates`, `dedupRatPoints`) bridged to `EuclideanSpace ℝ (Fin dim)`.
- `Papers/arxiv_2107_07358/JVAlgorithm.lean`: Exact rational Phase 1 dual-growth algorithm (`jvDualGrowth`), correctness invariant bridging to `DualGrowthOutput`, and step-by-step denominator/magnitude bounds for bit-complexity analysis.
- `Papers/arxiv_2107_07358/GraphInterpolation.lean`: Pure-list `greedyMIS`, disjoint-union single-defect interpolation (`interpolateDisjoint`), distance conflict graphs, and exact rational binary search over `λ` (`binarySearchLambda`).
- `Papers/arxiv_2107_07358/PseudoApprox.lean`: Deterministic `(k' + 1)`-center pseudo-approximation (`pseudoApproxAlg`) with cost at most `(1 + √δ₀)² (1 + ε') * OPT_LP(k')`.
- `Papers/arxiv_2107_07358/KMeansAlgorithm.lean`: Gonzalez farthest-first `k`-center (`gonzalezKCenter`), pure-rational `(P1)` ball filtering, `16 q`-separated greedy disjoint balls (`greedyDisjointBalls`), Case 2 candidate enumeration (`case2Candidates`), and the master algorithm `euclideanKMeansAlg`.
- `Papers/arxiv_2107_07358/Case2Proof.lean`: Complete Case 2 analysis (`exists_grid_guess`, `case2_for_guess_approx`) proving cost `≤ 3 * OPT_F` when every optimal cluster is well-separated.
- `Papers/arxiv_2107_07358/Correctness.lean`: End-to-end approximation guarantee (`euclideanKMeansAlg_approx`) combining base cases, Case 1 (`pseudoApproxAlg` at `k - 1`), and Case 2, plus parameter selection `exists_params_for_eps`.
- `Papers/arxiv_2107_07358/PolyTimeBase.lean`, `PolyTimeJV.lean`, `PolyTimePseudo.lean`, `PolyTime.lean`: Full multi-tape Turing machine polynomial-time certification (`Turing.MultiTapeTM.ComputableInPolyTime` from `CslibFrontier`) under canonical binary encoding `encRatKMeansInstance → encRatPointList`, culminating in **Theorem 1** (`theorem_euclidean_kmeans_approx`).
- `Papers/arxiv_2107_07358.lean`: Top-level umbrella module exporting all submodules.

## Implementation Notes

- **Executable Turing-machine complexity model**: In Theorem 1 (`theorem_euclidean_kmeans_approx`), polynomial time is formally certified as `Turing.MultiTapeTM.ComputableInPolyTime` (from `CslibFrontier`) under canonical binary encoding `encRatKMeansInstance` (binary dimension `dim`, binary `k`, and list of rational coordinate vectors) to `encRatPointList`. Because the paper's Section 2.4 reduces Euclidean `k`-Means to the refined LMP algorithm by citing `[ANSW20]`'s bi-criteria-to-exact-`k` reduction, this formalization proves the entire reduction (including `[DKKR03]` Lemma 24 discretization, exact-rational Phase 1 dual growth, binary search over `λ` with exact bit-length bounds, single-defect interpolation, and the Case 1 / Case 2 split via Gonzalez `k`-center and separated ball extraction) directly and unconditionally under standard Lean axioms.
- **Exact rational arithmetic in Case 2**: In the `16 q`-separated ball extraction (`greedyDisjointBalls`) and `(P1)` test (`satisfiesP1`), the formalization works directly with exact rational squared distances and exact rational centroids, avoiding floating-point or irrational rounding while keeping all intermediate numerators and denominators polynomially bounded.

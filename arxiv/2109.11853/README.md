# $k$-Center Clustering with Outliers in the Sliding-Window Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mark de Berg, Morteza Monemizadeh, and Yu Zhong, *"$k$-Center Clustering with Outliers in the Sliding-Window Model"* (`arXiv:2109.11853`).

## Source & Attribution

- **Title**: *$k$-Center Clustering with Outliers in the Sliding-Window Model*
- **Author(s)**: Mark de Berg, Morteza Monemizadeh, Yu Zhong
- **Copyright**: \Copyright{Mark de Berg and Morteza Monemizadeh and Yu Zhong}
- **Source**: https://arxiv.org/abs/2109.11853 (`arXiv:2109.11853v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

All declarations live in `namespace Papers.arxiv_2109_11853` across the modules under `Papers/arxiv_2109_11853/`. Upstream carriers reused include Mathlib's `PseudoMetricSpace` / `MetricSpace` / `ProperSpace` / `Metric.closedBall` / `Real.logb` and `Cslib.Algorithms.Lean.KCenter.optRadius` (bridged in `optRadius_le_cslib_optRadius`).

| Module | Summary |
| :--- | :--- |
| `Defs.lean` | Doubling metric spaces (`DoublingSpace`), packing bounds, timed streams (`ValidStream`), spread bounds (`HasSpreadBounds`), `(k, z)`-center optimal radius (`optRadius`), and diameter with `z` outliers (`diamWithOutliers`). |
| `StaticApprox.lean` | Static greedy decision routines (`greedyCoverDecision`, ambient 4-approx `greedyFourApproxDecision`, Charikar et al.'s discrete 3-approx `charikarThreeApproxDecision`), `StrictDecisionOracle`, `ambientFiveOracle`, and operation-count bounds. |
| `DecisionSketch.lean` | Mini-ball decision sketch (`DecisionSketch`), invariants `(Inv-1)`–`(Inv-5)` (`SketchInvariants`), `StaticApproxSolver`, Algorithm 1 (`tryToCover`), Lemma `le:correctness`, and departure handling (`handleDeparture`). |
| `ArrivalAndStream.lean` | Mini-ball insertion, Algorithm 2 (`handleArrival`), invariant preservation under arrivals (`handleArrival_invariants`), and full stream execution (`runDecisionSketch_invariants`). |
| `Optimization.lean` | Multi-scale sketch (`MultiScaleSketch`), Algorithm 3 (`findApproximateCenters`), Theorem `th:main`, Theorem `th:diameter`, binary-search query (`findApproximateCentersFast`), and Theorem `th:main-plus-alg`. |
| `LowerBoundModel.lean` | Deterministic oblivious sliding-window model (`SlidingWindowAlg`), concrete inhabitant (`exactSlidingWindowAlg`), reusable adversarial schedule (`AdversarialSchedule`), and 1D `(k, z)`-center bounds. |
| `LowerBoundsConst.lean` | Theorem `th:lower-bound-constant` and the unified layered multi-scale adversarial engine (`layered_cluster_lower_bound`). |
| `LowerBounds.lean` | Theorem `th:lower-bound-eps` for all `0 < ε < 1` (uniform constant `1/32` on `(0, 1/4]` and explicit `epsLowerBoundConst ε > 0` on `(1/4, 1)`). |
| `Witnesses.lean` | Unconditional non-degenerate joint non-vacuity witnesses (`nonvacuity_upper_bounds`, `nonvacuity_lower_bounds`) for all headline results. |

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2109_11853.*`) |
| :--- | :--- | :--- |
| Algorithm 1 (`TryToCover`) | `main.tex:528-541` | `tryToCover` |
| Lemma `le:correctness` | `main.tex:548-553` | `tryToCover_correct` |
| Algorithm 2 (`HandleArrival`) | `main.tex:601-650` | `handleArrival` |
| Invariant preservation lemma | `main.tex:654-656` | `handleArrival_invariants`, `handleDeparture_invariants`, `runDecisionSketch_invariants` |
| Algorithm 3 (`FindApproximateCenters`) | `main.tex:738-751` | `findApproximateCenters` |
| Theorem `th:main` | `main.tex:758-762` | `theorem_main` |
| Theorem `th:diameter` (arbitrary `k'`, diameter) | `main.tex:812-817` | `theorem_diameter_kPrime`, `theorem_diameter` |
| Fast query & Theorem `th:main-plus-alg` | `main.tex:862-928` | `bisectTransition`, `findApproximateCentersFast`, `theorem_main_plus_alg` |
| Lower-bound model | `main.tex:946-969` | `SlidingWindowAlg`, `exactSlidingWindowAlg` |
| Theorem `th:lower-bound-constant` | `main.tex:1023-1028` | `theorem_lower_bound_constant`, `theorem_lower_bound_constant_of_spread_le` |
| Theorem `th:lower-bound-eps` | `main.tex:1164-1169` | `theorem_lower_bound_eps_small`, `theorem_lower_bound_eps` |

## Formalization Notes

During formalization of `arXiv:2109.11853`, four subtle discrepancies in the source preprint were identified, witnessed with compiling counterexamples on standard Lean axioms, and repaired so that every downstream theorem holds unconditionally:

1. **Geometric scale start `ρ_0` and zero-radius threshold in Algorithm 3 (`main.tex:733,746-747,779`)**:
   The preprint initiates the geometric scale grid at `ρ_0 = Δ_min`, states `opt_{k,z}(P(t)) > 0 → opt_{k,z}(P(t)) ≥ Δ_min`, and reduces any expanded radius `< Δ_min` to `0`. When centers may lie anywhere in the ambient metric space (as in `main.tex:213-216`), two points `{0, 1} ⊂ ℝ` with `k = 1`, `z = 0`, `Δ_min = 1` have `opt_{1,0}(P(t)) = 1/2 < Δ_min`, causing line 6–7 of Algorithm 3 (with `ε = 1/4`) to output radius `0` (not a valid cover) and (with `ε = 1/2`) causing the `ρ_0 = Δ_min` grid to exceed `(1 + ε) · opt`. This is formally witnessed in `counterexample_findApproximateCenters_dmin_grid`. Starting the scale grid at `ρ_0 = Δ_min / 2` (`scaleRadius dmin i = 2^i * (dmin / 2)`, `numScales = ⌊log₂ σ⌋ + 2`) and setting the zero-radius threshold to `< Δ_min / 2` restores full correctness for both `theorem_main` and `theorem_main_plus_alg` with only one additional scale (`≤ log₂ σ + 2`).

2. **Omission of `P_out(t)` in Algorithm 1 line 1 (`main.tex:532` vs. `main.tex:511`)**:
   Invariant `(Inv-4)` (`main.tex:511`) defines the sketch point set as `S(t) = P_in(t) ∪ P_out(t)`, whereas line 1 of Algorithm 1 (`main.tex:532`) sets `S(t) ← ⋃_{B ∈ ℬ_in(t)} R(B)`, omitting `P_out(t)`. On `{0, 10, 100} ⊂ ℝ` with `k = 1, z = 1`, omitting `P_out(t)` allows a single ball to cover `P_in(t)` while leaving two active points in `P_out(t)` uncovered (`counterexample_tryToCover_omitting_pOut`). Including `P_out(t)` via `sk.allPoints = sk.pIn ∪ sk.pOut` makes Lemma `le:correctness` (`tryToCover_correct`) hold as stated.

3. **Discrete vs. ambient centers in Algorithm 2 Step 2 (`main.tex:614-618`)**:
   Algorithm 2 instantiates its constant-factor static decision oracle with Charikar et al.'s (2001) 3-approximation, whose greedy balls of radii `r` and `3r` are centered at input points. While this achieves a 3-approximation against *discrete* centers (`charikarThreeApproxDecision`), it can fail against *ambient-space* centers (`counterexample_charikar_discrete_vs_ambient`, 7 points in `ℝ`). As noted in `main.tex:617` (*"any other constant-factor approximation algorithm can be used"*), we formalize an unconditional ambient-space greedy 4-approximation (`greedyFourApproxDecision`) yielding `ambientFiveOracle` (`c₀ = 5` on any `PseudoMetricSpace X`, without requiring `ProperSpace`, and `ambientFourOracleOfProper` with `c₀ = 4` on proper spaces), maintaining the same `O((k(z+1)/ε^d) log σ)` space and `O((k(z+1)/ε^d)^3 log σ)` arrival bounds.

4. **Parameter scaling and full `0 < ε < 1` range in Theorem `th:lower-bound-eps` (`main.tex:1055,1148-1152`)**:
   The proof text writes `ε := ε'/8` (`main.tex:1055`) and later yields an approximation ratio `1 + ε/8` (`main.tex:1148`), which would require `ε := 8ε'` (equivalently `M = ⌊1/(4ε')⌋` subgroups per group) and only applies when `M ≥ 1` (i.e., `0 < ε' ≤ 1/4`). In `LowerBounds.lean`, we prove `theorem_lower_bound_eps_small` with the paper's base-2 construction (`M = ⌊1/(4ε)⌋`, uniform constant `1/32` for all `0 < ε ≤ 1/4`), and complete Theorem `th:lower-bound-eps` (`theorem_lower_bound_eps`) for the remaining range `1/4 < ε < 1` via a base-`B(ε)` geometric construction (`B = max 4 (⌈6/(1-ε)⌉ + 1)`) for large spread combined with `theorem_lower_bound_constant_of_spread_le` for moderate spread. The resulting explicit constant `epsLowerBoundConst ε` equals `1 / 32` uniformly on `(0, 1/4]` and `1 / (32 * log₂(max 4 (⌈6 / (1 - ε)⌉ + 1))) > 0` on `(1/4, 1)` (independent of `k, z, W, σ, alg` for each fixed `ε ∈ (0, 1)`, decaying as `ε → 1⁻`).

### Modeling Choices

* **Finite-prefix stream model (`Defs.lean`)**: Rather than modeling an infinite stream `⟨p_1, p_2, ...⟩`, streams are represented as finite prefixes `stream : Finset (TimedPoint X)` queried at arbitrary time `t : ℝ` via `activePoints stream W t` (with `ValidStream stream W` enforcing `W > 0` and unique arrival times, and `HasSpreadBounds stream dmin dmax` enforcing `0 < dmin ≤ dmax` and pairwise distance bounds across `stream`).
* **Algebraic RAM-model operation counts (`StaticApprox.lean`, `Optimization.lean`)**: Because `handleDeparture` and `handleArrival` manipulate abstract `Finset`s over an arbitrary `[PseudoMetricSpace X]` (and are `noncomputable`), `theorem_main_plus_alg` models RAM-model update costs via explicit algebraic operation-count formulas rather than instrumented step counts of the `noncomputable` Lean functions: `multiScaleDepartureOps dmin dmax := numScales dmin dmax` (`1` pointer-indexed deletion per scale), `greedyDecisionOps n := n * n + n * n + n * n` (the `O(n²)` incremental greedy decision cost), and `multiScaleArrivalOps ms := ∑ i, (Finset.range ((ms i).storage + 2)).sum greedyDecisionOps` (`O((M + 2)³ log σ)` across all scales).
* **Query binary-search timestamp probes (`Optimization.lean`)**: In addition to the single static-solver call `T(n) ≤ T(⌊M⌋₊)` on a set of size `n ≤ ⌊M⌋₊`, `findApproximateCentersFast` explicitly returns and bounds the `≤ Nat.clog 2 (numScales dmin dmax) + 1` (`O(log log σ)`) binary-search probes on scale timestamps `τ_i(t)` used to locate the transition scale `i*`.


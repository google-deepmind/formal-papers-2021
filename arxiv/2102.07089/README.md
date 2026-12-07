# Simple Vertex Coloring Algorithms (`arXiv:2102.07089`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of *Simple vertex coloring algorithms* by Jackson Morris
and Fang Song (`arXiv:2102.07089`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Simple vertex coloring algorithms*
- **Author(s)**: Jackson Morris, Fang Song
- **Copyright**: Copyright © 2021 Jackson Morris, Fang Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.07089 (`arXiv:2102.07089v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2102_07089` and are exported through the umbrella
module `Papers/arxiv_2102_07089.lean`:

- **`Papers/arxiv_2102_07089/Defs.lean`**: Proper vertex colorings (`IsValidColoring`, equivalence
  with `SimpleGraph.Coloring`), classical pair and neighbor query oracles (`GraphQuery`,
  `graphOracleSpec`, `AdjacencyList`, `GraphOracle`), deterministic and randomized query algorithms
  (`QueryStrategy`, `runSteps`, `RandomizedQueryAlg`, `IsLasVegasColoring`, `IsQueryBounded`,
  `failureProb`, Markov truncation `truncate`), and the quantum adjacency-matrix phase-oracle model
  (`AdjState`, `adjPhaseOracle`, `runAdjQuantum`).
- **`Papers/arxiv_2102_07089/Greedy.lean`**: Deterministic `Cslib.OracleComp` implementations and
  exact cost bounds for degree binary search (`binarySearchDegreeComp`, `findDegreesComp`,
  `findMaxDegreeComp`, `≤ n (⌊log₂ n⌋ + 1)` neighbor queries) and greedy `(Δ + 1)`-coloring
  (`greedyColorWithDegsComp`, `greedyColorComp`, `≤ n Δ` neighbor queries).
- **`Papers/arxiv_2102_07089/Switching.lean`**, **`TranscriptFiber.lean`**, and
  **`ClassicalLowerBound.lean`**: Complete self-contained proof of the Assadi–Chen–Khanna (2019)
  Lemma 5.6 `Ω(n √n)` lower bound for `2Δ`-coloring in the classical pair-and-neighbor query model
  (`deterministic_twoDelta_coloring_lower_bound`, `monteCarlo_twoDelta_coloring_lower_bound`) and
  **Corollary 1** (`lasVegas_twoDelta_coloring_lower_bound`,
  `lasVegas_twoDelta_coloring_no_sub_n_sqrt_n`).
- **`Papers/arxiv_2102_07089/Algorithm1.lean`**: Algorithm 1 (`(1 + ε)Δ`-Color) formalized on the
  infinite product coin space `ColorCoins n L` with product measure `colorCoinsMeasure`, proving
  **Lemma 3** (`lemma3_vertex_expected_queries_le`, `lemma3_vertex_expected_queries_sqrt`),
  always-valid halting (`algo1_isLasVegasColoring`), and total expected query complexity
  (`algo1_expected_queries_le`).
- **`Papers/arxiv_2102_07089/RandomizedColoring.lean`**: **Theorem 2** for both known vertex
  degrees (`theorem2_knownDeg`) and unknown vertex degrees (`theorem2`, `≤ 4 ε⁻¹/² n √n` expected
  queries), together with the repeated-truncation Monte Carlo conversion (`repeatTruncatedAlg`,
  `theorem2_monteCarlo`, worst-case `O(k ε⁻¹/² n √n log n)` queries with failure probability
  `≤ n⁻ᵏ`).
- **`Papers/arxiv_2102_07089/FindConflict.lean`**: Isometric embedding of `Cslib.Quantum.run` into
  the adjacency-matrix phase-oracle model `runAdjQuantum`, proving the **Section 4 Claim**
  (`findConflict_claim`, `≤ 8 √|S| + 8` queries, zero false positives, success probability
  `≥ 2/3`), amplified stages (`findConflictStagePMF_spec`, `findConflictAmplifiedPMF_spec`), and
  explicit counterexamples to the deterministic `t = 1, 2` schedule in Appendix A Algorithm 3
  (`appendix3_step1_counterexample`, `appendix3_combined_counterexample`).
- **`Papers/arxiv_2102_07089/QuantumColoring.lean`**: Algorithm 2 (`Quantum-Color`) via
  `quantumColorPMF`, proving **Lemma 6** (`lemma6_quantumColor`, deterministic query cap
  `≤ 360 (k + 2)(k + 6) (log₂ n + 1)² ε⁻³/² √(n³ / Δ)` and error `≤ n⁻ᵏ`) and **Theorem 5**
  (`theorem5HybridPMF`, `theorem5_quantumColor`, total query cap
  `≤ 362 (k + 2)(k + 6) ε⁻¹ n^{4/3} (log₂ n + 1)²` and error `≤ n⁻ᵏ`).
- **`Papers/arxiv_2102_07089/QuantumLowerBound.lean`**: **Theorem 12** via the BBBV hybrid bound
  (`Cslib.Quantum.sum_sq_norm_run_sub_le`), proving `Ω(n)` quantum adjacency-matrix query lower
  bounds for `2Δ`-coloring at bounded error `≥ 2/3` (`theorem12_twoDelta_quantum_lower_bound`) and
  `cΔ`-coloring (`c ≥ 2`) at success probability `≥ 1 - 1 / (2c)` / high probability `1 - n⁻ᵏ`
  (`theorem12_cDelta_quantum_lower_bound`, `theorem12_cDelta_whp_quantum_lower_bound`), plus the
  zero-query sharpness witness for `3`-coloring at probability `2/3`
  (`singleEdge_threeColor_zeroQuery_sharpness`).
- **`Papers/arxiv_2102_07089/Examples.lean`**: Concrete non-degenerate intended-domain
  joint-hypothesis non-vacuity witnesses (`cycle5Graph`, `complete4Graph`, `algo1Alg` at
  `n = 120000`, and an explicit `(n.choose 2)`-query phase-kickback quantum edge reader on `Fin 8`)
  exercising every main theorem.

## Upstream Libraries Reused

- **`Mathlib`**: `SimpleGraph` (adjacency, `degree`, `maxDegree`, `Coloring`), `MeasureTheory`
  (`Measure.pi`, `lintegral`, `IsProbabilityMeasure`, `PMF`), `Analysis` (`EuclideanSpace`,
  `LinearIsometry`, `Real.rpow`, `Real.sqrt`, `Real.sin`, `Real.exp`), `Combinatorics` / `Finset` /
  `Equiv.Perm`.
- **`Cslib`**: `Cslib.OracleComp` (`Cslib.Computability.OracleComp`) for deterministic classical
  query computations (`binarySearchDegreeComp`, `findDegreesComp`, `greedyColorWithDegsComp`).
- **`CslibFrontier`**: Quantum query complexity library (`Cslib.Quantum.State`, `phaseOracle`,
  `run`, `measure`, `measureProb`, `regProb`, `grover`, `orSearch`, `orStage`, `orSearch_spec`,
  `measureProb_run_orStage`, `sum_regProb_run_grover`, `sum_sq_norm_run_sub_le`).

## Mapping to Compiled Paper Results (`main.tex`)

| Paper item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2102_07089` | Notes |
| :--- | :--- | :--- |
| §2 Greedy $(\Delta+1)$-coloring (`main.tex:375–378`) & degree search (`main.tex:441`) | `evalOfOracleComp_findDegreesComp`, `costOfOracleComp_findDegreesComp_le`, `isValidColoring_greedyColorWithDegsComp`, `costOfOracleComp_greedyColorWithDegsComp_le`, `isValidColoring_greedyColorComp`, `costOfOracleComp_greedyColorComp_le` | Exact `≤ n (⌊log₂ n⌋ + 1)` degree search and `≤ n Δ` greedy coloring bounds. |
| §3 Corollary 1 (`cor:lvlb`, `main.tex:408–427`) & ACK19 Lemma 5.6 | `deterministic_twoDelta_coloring_lower_bound`, `monteCarlo_twoDelta_coloring_lower_bound`, `lasVegas_twoDelta_coloring_lower_bound`, `lasVegas_twoDelta_coloring_no_sub_n_sqrt_n` | Both ACK19 Lemma 5.6 and Corollary 1 proved unconditionally from first principles. |
| §3.1 Algorithm 1 (`main.tex:451–463`) & Theorem 2 (`theorem:theorem 2`, `main.tex:431–507`) | `algo1_isLasVegasColoring`, `algo1_expected_queries_le`, `theorem2_knownDeg`, `theorem2`, `theorem2_monteCarlo` | Covers known degrees, unknown degrees (`≤ 4 ε⁻¹/² n √n`), and Monte Carlo `1 - n⁻ᵏ` variant. |
| §3.1 Lemma 3 (`lemma:lemma 3`, `main.tex:475–494`) | `lemma3_vertex_expected_queries_le`, `lemma3_vertex_expected_queries_sqrt` | Proves `𝔼[Q_t] ≤ t / (L - Δ)` and `≤ √(n / ε)` when `Δ ≥ √(n / ε)`. |
| §4 Claim (`main.tex:540–543`, `Find-Conflict`) | `findConflict_claim`, `findConflictStagePMF_spec`, `findConflictAmplifiedPMF_spec` | Genuine quantum adjacency-matrix algorithm (`≤ 8 √|S| + 8` queries, zero false positives, success `≥ 2/3`), plus `R`-stage amplification (`(9/16)^R` false negative). |
| §4 Lemma 6 (`lemma:lemma 6`, `main.tex:574–613`) | `lemma6_quantumColor` | Algorithm 2 query cap `≤ 360 (k+2)(k+6) (log₂ n + 1)² ε⁻³/² √(n³ / Δ)` and failure prob `≤ n⁻ᵏ`. |
| §4 Theorem 5 (`theorem:theorem 5`, `main.tex:548–615`) | `theorem5_quantumColor` | Hybrid classical-quantum algorithm with query cap `≤ 362 (k+2)(k+6) ε⁻¹ n^{4/3} (log₂ n + 1)²` and failure prob `≤ n⁻ᵏ`. |
| §5 Theorem 12 (`main.tex:619–623`) | `theorem12_twoDelta_quantum_lower_bound`, `theorem12_cDelta_quantum_lower_bound`, `theorem12_cDelta_whp_quantum_lower_bound`, `singleEdge_threeColor_zeroQuery_sharpness` | Proves `≥ n / 84` for `2Δ` at `≥ 2/3` and `≥ n / (32c)` for `cΔ` at `≥ 1 - 1/(2c)` (and w.h.p. `1 - n⁻ᵏ`), plus zero-query `3`-coloring sharpness at `2/3`. |
| Appendix A Algorithm 3 (`appendix:Appendix A`, `main.tex:632–648`) | `appendix3_step1_counterexample`, `appendix3_combined_counterexample` | Counterexamples to the deterministic `t = 1, 2` claim for `t₀ > 2`; repaired by `findConflict_claim`. |
| Non-vacuity witnesses (`Examples.lean`) | `nonvacuous_corollary1`, `nonvacuous_theorem2_cycle5`, `nonvacuous_lemma3_complete4`, `nonvacuous_findConflict_cycle5`, `nonvacuous_lemma6_and_theorem5_cycle5`, `nonvacuous_theorem5_singleEdge8`, `nonvacuous_theorem12` | Concrete non-degenerate graphs and algorithms jointly satisfying all headline hypotheses. |

## Formalization Notes

1. **Appendix A, Algorithm 3 (`main.tex:632–648`, `arXiv:2102.07089`)**: The deterministic two-stage
   Grover loop (`t = 1, 2`) presented in Appendix A states in its proof (`main.tex:647`) that when
   there are `t₀ > 2` conflicting neighbors, each search with `t = 1, 2` still succeeds with
   probability at least `1/2`, giving combined failure probability at most `1/4` (hence success
   probability at least `3/4 > 2/3`). Because fixed-angle Grover rotations can over-rotate near
   even multiples of `π`, this bound does not hold for all `t₀ > 2`. We formalize two explicit
   counterexamples on concrete star graphs (`Papers.arxiv_2102_07089.conflictStarGraph`):
   - `Papers.arxiv_2102_07089.appendix3_step1_counterexample`: for `|S| = 40000` and `t₀ = 4 > 2`,
     the `t = 1` Grover run (under either floor `k₁ = 157` or ceiling `k₁ = 158`) succeeds with
     probability strictly less than `1/100 < 1/2`.
   - `Papers.arxiv_2102_07089.appendix3_combined_counterexample`: for `|S| = 1960000` and
     `t₀ = 196 > 2`, under every floor/ceiling rounding `(k₁, k₂) ∈ {1099, 1100} × {777, 778}`, the
     combined two-stage success probability is strictly less than `1/20 < 2/3`.
   To prove the Section 4 Claim (`main.tex:540–542`) and Algorithm 2 unconditionally, we instantiate
   `Find-Conflict` with the Boyer–Brassard–Høyer–Tapp (1998) random-iteration quantum search
   (`Cslib.Quantum.orSearch` / `orStage`) in `Papers.arxiv_2102_07089.findConflict_claim` and
   `Papers.arxiv_2102_07089.findConflictAmplifiedPMF_spec`.

2. **Section 4, Theorem 5 degree threshold (`main.tex:614`, `arXiv:2102.07089`)**: The concluding
   sentence of the proof of Theorem 5 writes that Algorithm 2 makes `Õ(ε⁻¹ n^{4/3})` queries when
   `Δ ≥ n^{1/3} ε⁻¹` and that the greedy algorithm suffices when `Δ ≤ n^{1/3}`, leaving the range
   `n^{1/3} < Δ < n^{1/3} ε⁻¹` uncovered for `ε < 1`. In
   `Papers.arxiv_2102_07089.theorem5HybridPMF` and
   `Papers.arxiv_2102_07089.theorem5_quantumColor`, we dispatch at the matching threshold
   `Δ < n^{1/3} / ε` (where greedy coloring uses at most `n Δ ≤ ε⁻¹ n^{4/3}` classical neighbor
   queries, matching the Theorem 5 bound across all `0 ≤ Δ < n`).

3. **Section 4, Lemma 6 amplification schedule (`main.tex:586`, `arXiv:2102.07089`)**: The proof of
   Lemma 6 states a per-call failure probability of `1/n²` for `Find-Conflict` and applies a union
   bound over all vertices to conclude total validity probability at least `1 - 1/n²`. Because up
   to `n K` calls to `Find-Conflict` may occur across all vertices and trials, our formalization
   (`Papers.arxiv_2102_07089.lemma6_quantumColor`) runs
   `R = 2 ((k + 4)(⌊log₂ n⌋ + 1) + (k + 6)) = O(k log n)` stages per call (with effective parameter
   `ε' = max(ε, 1 / n)` so `K ≤ 5 (k + 2) n²`), reducing the per-call false-negative probability to
   at most `(9/16)^R ≤ n^{-(k+4)} / 2^{k+6}` and closing the union bound cleanly at total failure
   probability `≤ 1 / n^k` for every `k ≥ 1` and `0 < ε ≤ 1`.

4. **Section 5, Theorem 12 success-probability regime for `c ≥ 3` (`main.tex:619–623`,
   `arXiv:2102.07089`)**: On single-edge graphs (`Δ = 1`), `2Δ = 2`-coloring requires `≥ n / 84`
   quantum adjacency-matrix queries even at bounded-error success probability `≥ 2/3`
   (`Papers.arxiv_2102_07089.theorem12_twoDelta_quantum_lower_bound`). For `cΔ = c ≥ 3` colors,
   however, outputting a uniformly random `3`-coloring with `0` queries already succeeds with
   probability exactly `2/3` on every single-edge graph
   (`Papers.arxiv_2102_07089.singleEdge_threeColor_zeroQuery_sharpness`). Requiring success
   probability at least `1 - 1 / (2c)` — and in particular high probability `1 - 1 / n^k` for any
   `k ≥ 1` — yields the unconditional `Ω(n / c)` lower bound proved in
   `Papers.arxiv_2102_07089.theorem12_cDelta_quantum_lower_bound` and
   `Papers.arxiv_2102_07089.theorem12_cDelta_whp_quantum_lower_bound`.

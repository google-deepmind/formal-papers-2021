# Approximation Algorithms For The Dispersion Problems in a Metric Space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of **Pawan K. Mishra and Gautam K. Das**,
*Approximation Algorithms For The Dispersion Problems in a Metric Space* (`arXiv:2105.09313`).

## Source & Attribution

- **Title**: *Approximation Algorithms For The Dispersion Problems in a Metric Space*
- **Author(s)**: Pawan K. Mishra, Gautam K. Das
- **Copyright**: Copyright © 2021 Pawan K. Mishra, Gautam K. Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09313v2 (`arXiv:2105.09313v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a finite point set $P$ of size $n$ in a metric space $(X, d)$, an integer $k$ with
$c + 1 \le k \le n$, and a fixed integer $c \ge 1$, the **$c$-dispersion problem** asks for a
subset $S \subseteq P$ of cardinality $k$ maximizing

$$\mathrm{cost}_c(S) = \min_{p \in S} \mathrm{cost}_c(p, S),$$

where $\mathrm{cost}_c(p, S)$ is the sum of the distances from $p$ to its $c$ nearest neighbors in
$S \setminus \{p\}$.

This formalization covers **100%** of the compiled definitions, algorithm, lemmas, claims, and
theorems in `main.tex` under standard Lean axioms:

1. **Section 3 (Greedy $2c$-Approximation Algorithm & $O(n^{c+1})$ Running Time)**:
   Formalizes Algorithm 1 (`GreedyDispersionAlgorithm`), Lemmas 3.1–3.4, and Theorem 3.5 both in
   arbitrary Mathlib metric spaces (with an operation-counted $O(n^{c+1})$ realization) and on
   encoded finite distance matrices as a `Turing.MultiTapeTM` polynomial-time algorithm.
2. **Section 4 ($W[1]$-Hardness Parameterized by $k$)**:
   Formalizes the $\{0, 1, 2\}$ graph-metric reduction from `IndependentSet`, the Claim equating
   $k$-independent sets with $k$-subsets of $c$-dispersion cost $2c$, and Theorem 4.1 establishing
   $W[1]$-hardness parameterized by $k$ for every fixed $c \ge 1$.
3. **Section 5 ($c = 1$ Max-Min Dispersion Corollary)**:
   Specializes Theorem 3.5 to $c = 1$, recovering the $2$-factor approximation guarantee.

## Module Structure

All declarations live in `namespace Papers.arxiv_2105_09313` and are re-exported by
`Papers.arxiv_2105_09313` (`Papers/arxiv_2105_09313.lean`):

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2105_09313.Defs` | Core definitions `pointDispersionCost`, `dispersionCost`, `IsOptimalDispersion`, `optDispersionCost`, `dispersionBallRadius`, and sorted-list / monotonicity / positivity API on Mathlib `[PseudoMetricSpace X]` / `[MetricSpace X]`. |
| `Papers.arxiv_2105_09313.GreedyApproximation` | Algorithm 1 specification `IsGreedyDispersionSeq` and `greedyDispersion`, Lemmas 3.1–3.3, strengthened disjointness lemma, Theorem 3.5 approximation guarantee (`approx_mul`, `approx_ratio`), Section 5 $c = 1$ corollary, and non-vacuity witness `section3_nonvacuity_witness`. |
| `Papers.arxiv_2105_09313.Runtime` | Operation-counted realization `timedGreedy` of Algorithm 1, correctness `timedGreedy_isGreedyDispersionSeq`, and Lemma 3.4 (`timedGreedy_steps_le`) proving the $O(n^{c+1})$ primitive-step bound for all $c \ge 1$. |
| `Papers.arxiv_2105_09313.EncodedDefs` | Binary-encoded `MetricDispersionInstance` (`encMetricDispersion`), `IsMetricMatrix` extending `Cslib.Complexity.TSP.IsMetric`, genuine `MetricSpace` carrier `MetricMatrixPoint`, executable `matrixDispersionCost`, exact cast equivalence, and `MultiTapeTM` polynomial-time computability. |
| `Papers.arxiv_2105_09313.PolyTimeApprox` | Combined Theorem 3.5 (`theorem_3_5_metric_approx_and_runtime`), executable `greedyDispersionMatrix`, `MultiTapeTM` polynomial-time $2c$-approximation theorem `theorem_3_5_polyTime_approx`, and encoded non-vacuity witness `theorem_3_5_encoded_witness`. |
| `Papers.arxiv_2105_09313.Hardness` | `GraphMetric` (`MetricSpace`), Section 4 Claim (`hasNIndepSet_iff_exists_dispersionCost_eq`), decision languages `MetricDispersion` / `MetricDispersionExact`, polynomial-time fpt-reduction `indepSetToDispersion`, Theorem 4.1 (`metricDispersion_w1Hard`, `metricDispersionExact_w1Hard`), and witness `section4_nonvacuity_witness`. |

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2105_09313.*`) | Notes |
| :--- | :--- | :--- |
| Definition of $\mathrm{cost}_c(p, S)$ and $\mathrm{cost}_c(S)$ (L70, L89) | `pointDispersionCost`, `dispersionCost`, `pointDispersionCost_eq_sum_take_sort` | Canonical Mathlib `[PseudoMetricSpace X]` / `[MetricSpace X]`. |
| Optimal $k$-subset & ball radius $r = \mathrm{cost}_c(S^*) / (2c)$ (L129–L130) | `IsOptimalDispersion`, `optDispersionCost`, `dispersionBallRadius` | Universe-polymorphic. |
| Algorithm 1 (`GreedyDispersionAlgorithm`, L113–L127) | `IsGreedyDispersionSeq`, `greedyDispersion`, `timedGreedy`, `greedyDispersionMatrix` | Abstract spec, step-counted realization, and `MultiTapeTM` polynomial-time realization. |
| Lemma 3.1 (L133–L139) | `card_properlyContainedIn_le` | Generalizes slightly by omitting the unused `c + 1 ≤ S*.card` assumption. |
| Lemma 3.2 (L141–L147) | `card_ballsProperlyContaining_le`, `card_image_ballsProperlyContaining_le` | Generalizes slightly by omitting the unused `c + 1 ≤ S*.card` assumption. |
| Lemma 3.3 (L149–L157) | `exists_ball_card_properlyContainedIn_lt`, `exists_ball_sdiff_card_properlyContainedIn_lt` | Includes both the exact Lemma 3.3 double-counting bound (omitting the unused $\mathrm{cost}_c(M) \ge r$ premise) and the strengthened disjointness version with $p^* \in S^* \setminus M$. |
| Lemma 3.4 (L160–L166) | `timedGreedy_steps_le` | Explicit constant $C_c = 10(c + 3)^2$ giving $\le C_c \cdot n^{c+1}$ primitive steps for all $c \ge 1$ and $c + 1 \le k \le n$. |
| Theorem 3.5 (L168–L185) | `IsGreedyDispersionSeq.approx_ratio`, `greedyDispersion_approx_ratio`, `theorem_3_5_metric_approx_and_runtime`, `theorem_3_5_polyTime_approx` | $2c$-factor approximation in $O(n^{c+1})$ steps on arbitrary metric spaces and in `MultiTapeTM` polynomial time on encoded finite metric spaces. |
| Section 4 graph-metric construction (L217) | `GraphMetric`, `instMetricSpaceGraphMetric`, `graphDispersionMatrix`, `isMetricMatrix_graphDispersionMatrix` | Genuine Mathlib `MetricSpace` and `IsMetricMatrix`. |
| Section 4 Claim (L220–L228) | `hasNIndepSet_iff_exists_dispersionCost_eq`, `hasNIndepSet_iff_exists_dispersionCost_ge` | Exact equivalence on any Mathlib `SimpleGraph V` for $1 \le c$ and $c + 1 \le k$. |
| Theorem 4.1 (L208–L232) | `fptReducible_independentSet_metricDispersion`, `metricDispersion_w1Hard`, `metricDispersionExact_w1Hard`, `W_one_subset_FPT_of_metricDispersion_mem_FPT` | Formalized via `Cslib.Complexity.IndependentSet_wHard` and `Cslib.Complexity.FPTReducible`. |
| Section 5 $c = 1$ remark (L235) | `greedyDispersion_one_approx_ratio` | $2$-approximation for max-min dispersion ($c = 1$). |

## Upstream Declarations Reused

- **Mathlib**: `PseudoMetricSpace`, `MetricSpace`, `SimpleGraph`, `SimpleGraph.IsNIndepSet`,
  `Finset.powersetCard`, `Finset.sort`, `List.mergeSort`, `List.insertionSort`.
- **CslibFrontier**:
  - `Cslib.Complexity.IndependentSet`, `Cslib.Complexity.IndependentSetInstance`,
    `Cslib.Complexity.IndependentSet_wHard`
    (`CslibFrontier.Computability.Complexity.Parameterized.WHierarchy.Clique`)
  - `Cslib.Complexity.FPTReducible`, `Cslib.Complexity.FPTReducible.of_computableInPolyTime`,
    `Cslib.Complexity.FPT`, `Cslib.Complexity.W`, `Cslib.Complexity.WHard`
    (`CslibFrontier.Computability.Complexity.Parameterized`)
  - `Cslib.Complexity.TSP.dist`, `Cslib.Complexity.TSP.IsMetric`
    (`CslibFrontier.Computability.Complexity.Problems.TSP.Approximation`)
  - `Turing.MultiTapeTM.ComputableInPolyTime` and polynomial-time combinators
    (`mapWithInput`, `filterWithInput`, `flatMapWithInput`, `insertionSortWithInput`,
    `listGetDWithInput`, `listTakeWithInput`, `foldlWith_spec`, `iterateWith_of_bounded_growth`,
    `binary_sum`, `binary_lt'`, `binary_le'`, `binary_add'`, `binary_min_unary'`, `unary_add'`,
    `unary_sub'`, `unary_lt'`, `unary_eq'`).

## Proof & Implementation Notes

All compiled theorem statements in `arXiv:2105.09313` hold as stated and are formalized cleanly.
During formalization, four subtle details in the paper's proof arguments were made fully rigorous:

1. **Disjointness of the witness center in Theorem 3.5 (`main.tex`:L177)**:
   Lemma 3.3 guarantees a center $p_j^* \in S^*$ whose open ball $B^\circ(p_j^*, r)$ contains fewer
   than $c$ points of $S_i$, which does not by itself rule out $p_j^* \in S_i$. In
   `exists_ball_sdiff_card_properlyContainedIn_lt`, we prove the stronger statement that there
   exists $p^* \in S^* \setminus M$ with $|B^\circ(p^*, r) \cap M| < c$ via a maximal disjoint
   packing argument on $B = S^* \setminus M$ and $C = M \setminus S^*$, ensuring $p^*$ is a valid
   new candidate in $P \setminus S_i$.
2. **Case (2) distance lower bound in Theorem 3.5 (`main.tex`:L178)**:
   In `dispersionCost_insert_ge_radius`, for any $p \in S_i$ whose $c$ nearest neighbors in
   $(S_i \cup \{p^*\}) \setminus \{p\}$ include $p^*$, we split directly on whether
   $p \in B^\circ(p^*, r)$: if $p \notin B^\circ(p^*, r)$ then $d(p, p^*) \ge r$ immediately; if
   $p \in B^\circ(p^*, r) \cap S_i$, then at most $c - 2$ points of $S_i \setminus \{p\}$ lie in
   $B^\circ(p^*, r)$, so among the remaining $c - 1$ chosen neighbors there is some
   $q \notin B^\circ(p^*, r)$, yielding $d(p, p^*) + d(p, q) \ge d(p^*, q) \ge r$ by the triangle
   inequality.
3. **$O(n^{c+1})$ running time of Lemma 3.4 at $c = 1$ (`main.tex`:L160–L166)**:
   For $c = 1$, an $O(n^3)$ loop bound would exceed $O(n^{c+1}) = O(n^2)$. Using the exact
   algebraic identity `dispersionCost_one_insert`
   ($\mathrm{cost}_1(S \cup \{p\}) = \min(\mathrm{cost}_1(S), \min_{q \in S} d(p, q))$), each
   greedy iteration for $c = 1$ runs in $O(n)$ steps by reading the maintained nearest-neighbor
   distance table, yielding $O(n^2) = O(n^{1+1})$ total steps and confirming Lemma 3.4 for every
   fixed $c \ge 1$.
4. **Parameterized boundary cases in Theorem 4.1 (`main.tex`:L213–L232)**:
   In `Cslib.Complexity.IndependentSet`, instances $(G, k)$ may have $k \le c$ or $k > |V(G)|$,
   whereas valid $c$-dispersion instances satisfy $c + 1 \le k \le n$. Our reduction
   `indepSetToDispersion c` uses the paper's unpadded graph-metric matrix whenever
   $c + 1 \le k \le |V(G)|$, pads with $c + 1$ isolated vertices (at distance $2$ from all other
   points, shifting the target size to $k + c + 1$) when $k \le c$ and $k \le |V(G)|$, and maps
   trivially infeasible instances ($|V(G)| < k$) to a fixed $(c + 1)$-point unit-metric
   no-instance with threshold $2c$, uniformly preserving the fpt parameter bound
   $k' \le k + c + 1$.

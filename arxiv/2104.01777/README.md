# Matrix Chain Multiplication and Polygon Triangulation Revisited and Generalized

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Matrix Chain Multiplication and Polygon Triangulation Revisited and Generalized* by Thong Le and Dan Gusfield (`arXiv:2104.01777`).

## Source & Attribution

- **Title**: *Matrix Chain Multiplication and Polygon Triangulation Revisited and Generalized*
- **Author(s)**: Thong Le, Dan Gusfield
- **Copyright**: Copyright © 2021 Thong Le, Dan Gusfield (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01777 (`arXiv:2104.01777v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical theorems, corollaries, algorithms, and complexity/approximation bounds of `arXiv:2104.01777` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `sorry`-free proofs throughout:

1. **Generalized monotone optimal triangulations (Section 1)**: Optimal triangulations of weighted convex polygons under any strictly monotonic triangle-weight function $f(a,b,c)$ (covering both the multiplicative matrix-chain cost $abc$ on positive weights and the additive cost $a+b+c$), proving Theorem 1.1 and Corollary 1.1.
2. **Branching search-tree algorithm and cone classification (Section 2)**: Yao's bridge and cone structure, Theorem 2.1 showing every sub-problem visited by the branching search-tree algorithm is either a triangle or a cone, and Corollary 2.1 bounding the number of distinct reachable sub-problems by $O(n^2)$.
3. **Certified $O(n^2)$ memoized implementation (Section 3)**: Full memoized solver `memoizedBSTSolve` written in `Cslib.Algorithms.Lean.TimeM ℕ`, proved to return exact `optWeight f w hn` in at most $16 n^2$ steps (`O(n^2)`).
4. **Tight $\Theta(n^2)$ worst-case lower bound (Section 4)**: Explicit star-polygon family $P^*(2n, w)$ with $2n - 2$ bridges and $(n-1)(2n-1)$ cones, proving Theorem 4.1 that every cone is visited by the branching search-tree algorithm ($\Theta(n^2)$ visited cones).
5. **Additive approximation algorithm and sharp $< 1/3$ error bound (Section 5)**: Structural Theorems 5.1 and 5.2 (including compiling counterexamples and sharp repairs for literal edge cases; see `## Formalization Notes`), the repaired $O(n)$ stack heuristic `heuristicOptimumPolygon` in `Cslib.Algorithms.Lean.TimeM ℕ` ($\le 3n$ steps), the universal sharp error bound $(W_H - W_{\mathrm{opt}})/W_{\mathrm{opt}} \le (t-1)/(3(t+2)) < 1/3$, and Theorem 5.3 characterizing the extremal monotone family and tightness up to $1/3$.

## Module Structure

All declarations live in `namespace Papers.arxiv_2104_01777` and are re-exported from [Papers/arxiv_2104_01777.lean](Papers/arxiv_2104_01777/).

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Cyclic vertex geometry on `Fin n`, `Triangulation n`, `TriangleWeightFn`, `multiplicativeWeight`, `additiveWeight`, `optWeight`, `IsOptimal`, `rankVert`, rotations and reflections. |
| `PolygonDecomposition.lean` | Unique apex decomposition, `card_diags`, `card_triangles`, existence of two external ear vertices. |
| `EarOps.lean` | Ear removal/gluing (`removeEar`, `glueEar`), vertex triangle-count and degree identities. |
| `SplitGlue.lean` | Splitting/gluing along an internal diagonal `s(0, k)` and optimal substructure. |
| `MonotoneTriangulation.lean` | Theorem 1.1 and Corollary 1.1 with multiplicative/additive specializations. |
| `BridgesAndCones.lean` | Yao's bridges, non-crossing property (`isBridge_nonCrossing`), `card_bridges_le`, cones, and `card_cones_le`. |
| `BranchingSearchTree.lean` | Branching search-tree transitions (`BSTChild`, `BSTReachable`), Theorem 2.1, Corollary 2.1. |
| `BSTRecurrence.lean` | Optimal branching recurrence and Section 3 $O(n^2)$ bridge/rank preprocessing in `TimeM ℕ`. |
| `ConeMemoSolver.lean` | Memoized cone/sub-problem solver `solveKey` in `TimeM ℕ` with correctness and amortized tick budget. |
| `QuadraticAlgorithm.lean` | Top-level `memoizedBSTSolve` in `TimeM ℕ`, exact optimality (`memoizedBSTSolve_ret_eq_optWeight`), and `≤ 16 * n ^ 2` (`O(n^2)`) complexity. |
| `TightLowerBound.lean` | Worst-case family `starWeight` ($P^*(2n, w)$), Theorem 4.1, and $\Theta(n^2)$ reachability lower bound. |
| `AdditiveTheorems.lean` | Theorems 5.1 and 5.2, counterexamples for literal edge cases, and sharp repaired ear-removal theorem. |
| `AdditiveHeuristic.lean` | Algorithm 1 literal omission witness, repaired $O(n)$ stack heuristic `heuristicOptimumPolygon` in `TimeM ℕ`, reduced-polygon decomposition, and exactness on $n \in \{3, 4\}$. |
| `AdditiveErrorBound.lean` | Inductive fan/triangulation bounds, universal sharp error bound `< 1/3`, and Theorem 5.3 (extremal monotone polygons, exact cost/error formulas, uniqueness at $n=5$, and tightness). |

## Main Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2104_01777` |
| :--- | :--- |
| Theorem 1.1 (`main.tex:224-230`) | `theorem_1_1`, `theorem_1_1_rankVert`, `theorem_1_1_multiplicative`, `theorem_1_1_additive` |
| Corollary 1.1 (`main.tex:329-333`) | `corollary_1_1`, `corollary_1_1_rankVert`, `corollary_1_1_multiplicative`, `corollary_1_1_additive` |
| Yao's bridge & cone bounds (`main.tex:389-412`) | `isBridge_nonCrossing`, `card_bridges_le`, `card_bridges_le_sub_one`, `card_cones_le` |
| Theorem 2.1 (`main.tex:421-425`) | `theorem_2_1` |
| Corollary 2.1 (`main.tex:499-502`) | `corollary_2_1`, `corollary_2_1_isBigO` |
| Section 3 $O(n^2)$ algorithm (`main.tex:505-628`) | `findBridgesAndTables`, `memoizedBSTSolve`, `memoizedBSTSolve_ret_eq_optWeight`, `memoizedBSTSolve_time_le`, `memoizedBSTSolve_time_isBigO` |
| Theorem 4.1 (`main.tex:646-649`) | `theorem_4_1`, `card_bridges_starWeight`, `card_cones_starWeight`, `card_bstReachable_starWeight_ge`, `card_bstReachable_starWeight_isTheta` |
| Theorem 5.1 (`main.tex:679-686`) | `theorem_5_1_le_of_optimal`, `theorem_5_1_strict_of_forall_optimal`, `theorem_5_1_else_v1v4`, `theorem_5_1_tie_counterexample`, `theorem_5_1_not_sufficient` |
| Theorem 5.2 (`main.tex:688-691`) | `theorem_5_2_repaired`, `isExternal_of_theorem_5_2_repaired`, `theorem_5_2_literal_counterexample` |
| Algorithm 1 (`main.tex:696-718`) | `heuristicOptimumPolygon`, `heuristicOptimumPolygon_diags_eq`, `heuristicOptimumPolygon_time_le`, `heuristicOptimumPolygon_time_isBigO`, `heuristicOptimumPolygon_decomp`, `heuristicOptimumPolygon_optimal_three`, `heuristicOptimumPolygon_optimal_four`, `algorithm_1_literal_omission_witness` |
| Theorem 5.3 & `< 1/3` bound (`main.tex:720-759`) | `heuristicOptimumPolygon_error_bound_le`, `heuristicOptimumPolygon_error_lt_one_third`, `monotoneWorstWeight`, `heuristicOptimumPolygon_monotoneWorstWeight_cost`, `optWeight_monotoneWorstWeight`, `theorem_5_3_error_formula`, `theorem_5_3_smallest_extremal_five`, `theorem_5_3_tendsto_one_third`, `theorem_5_3_exact_attains`, `theorem_5_3_tight_distinct_weights` |

## Formalization Notes

Three minor literal edge cases in Section 5 of `arXiv:2104.01777` required clarification or repair during formalization; each is documented with a compiling witness under standard Lean axioms together with the sharp repaired statement used downstream:

1. **Theorem 5.1 (`main.tex:679-686`, `arXiv:2104.01777`) — tie and quantifier clarification**:
   The text states that when $v_2, v_3$ are boundary-adjacent to $v_1$, a necessary (but not sufficient) condition for $(v_2, v_3)$ to lie in an optimal additive triangulation is $v_2 + v_3 < v_1 + v_4$, and otherwise $(v_1, v_4)$ must appear. For formalization, the quantifier on "in optimum partition" in the tie case is made explicit:
   - *Tie / quantifier clarification*: Strict $v_2 + v_3 < v_1 + v_4$ is necessary for $(v_2, v_3)$ to lie in *every* optimal triangulation (`Papers.arxiv_2104_01777.theorem_5_1_strict_of_forall_optimal`), whereas for *some* optimal triangulation containing $(v_2, v_3)$, only the non-strict inequality $v_2 + v_3 \le v_1 + v_4$ holds (`Papers.arxiv_2104_01777.theorem_5_1_le_of_optimal`). Equality is witnessed on the distinct positive 4-gon $w = (1, 2, 4, 3)$, where $v_2 + v_3 = 5 = v_1 + v_4$ and both diagonals achieve the optimal additive cost $15$ (`Papers.arxiv_2104_01777.theorem_5_1_tie_counterexample`).
   - *Moreover clause & non-sufficiency*: Whenever $(v_2, v_3)$ is absent from an optimal triangulation (in particular whenever $v_1 + v_4 < v_2 + v_3$), $(v_1, v_4)$ must appear (`Papers.arxiv_2104_01777.theorem_5_1_else_v1v4`). Non-sufficiency of $v_2 + v_3 < v_1 + v_4$ (as explicitly noted at `main.tex:681`) is also formally witnessed on the distinct positive 5-gon $w = (1, 10, 30, 31, 20)$ (`Papers.arxiv_2104_01777.theorem_5_1_not_sufficient`), where $v_2 + v_3 = 30 < 31 = v_1 + v_4$, yet no optimal triangulation contains $(v_2, v_3)$.

2. **Theorem 5.2 (`main.tex:688-691`, `arXiv:2104.01777`) — missing $v_1$ in the ear-removal condition**:
   The printed statement of Theorem 5.2 requires only $v_m > v_p$ and $v_m > v_q$ (for neighbors $v_p, v_q$ of $v_m$) to conclude that $v_m$ is connected only to $v_p$ and $v_q$ in an optimal additive triangulation. Under all standing distinct-positive-weight hypotheses, `Papers.arxiv_2104_01777.theorem_5_2_literal_counterexample` refutes this literal statement on the 4-gon $w = (1, 10, 12, 11)$: at $v_m = 12 > 10, 11$, the unique optimal triangulation uses the diagonal $(1, 12)$ rather than $(10, 11)$ for both additive weights (cost $47$ vs. $55$) and multiplicative weights (cost $252$ vs. $1430$). Adding the comparison $v_p + v_q < v_1 + v_m$ (the exact test used in Algorithm 1 at `main.tex:704`) yields the sharp repaired theorem `Papers.arxiv_2104_01777.theorem_5_2_repaired` and ear-isolation corollary `Papers.arxiv_2104_01777.isExternal_of_theorem_5_2_repaired`.

3. **Algorithm 1 (`main.tex:696-718`, `arXiv:2104.01777`) — `IF` vs. `WHILE` loop and pushing $v$ after a pop**:
   In the printed pseudocode (`main.tex:704-709`), the condition `|stack| >= 2 and y + v < v_1 + x` is written as an `IF / ELSE` block that pushes `v` only in the `ELSE` branch and pops at most once per outer iteration. On $w = (1, 2, 100, 3, 4)$, `Papers.arxiv_2104_01777.algorithm_1_literal_omission_witness` shows that the literal pseudocode omits pushing vertex $3$, producing only $1$ internal diagonal instead of the $n - 3 = 2$ diagonals required for a valid triangulation of a 5-gon. Replacing `IF` by a `WHILE` pop loop followed by an unconditional `push(v)` (matching Hu–Shing's stack traversal) yields `Papers.arxiv_2104_01777.heuristicOptimumPolygon`, which is proved to return a valid `Triangulation n` in $\le 3n$ steps (`heuristicOptimumPolygon_time_le`, `heuristicOptimumPolygon_time_isBigO`), achieve optimality for $n \in \{3, 4\}$, and satisfy the sharp $< 1/3$ relative error bound and Theorem 5.3 for all positive weights.

4. **Section 6 (`main.tex:760-806`, `arXiv:2104.01777`) — empirical benchmarks**:
   Section 6 presents experimental CPU runtimes (`Table 1`) and empirical visited-cone counts on random inputs rather than formal mathematical claims; accordingly, it is outside the scope of formal proof.

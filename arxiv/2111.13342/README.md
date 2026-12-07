# On Connected Components with Many Edges (`arXiv:2111.13342`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sammy Luo, *On connected components with many edges* (`arXiv:2111.13342`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Omitted Parameter Bounds $z \le x$, $x \le \sqrt{z}$, and $x / z \le m$ in Lemma 7 (``)

1. **Exact source location**:
   `main.tex`, lines 286–293 (`\begin{lemma}`), together with the quadratic upper bound on lines 296–298 and the proof on lines 340–351.

2. **Note**:
   The standalone statement of Lemma 7 assumes only $x, z > 0$ subject to $v_1 \ge \cdots \ge v_m \ge 0$, $\sum_{i=1}^m v_i = 1$, and $\sum_{i=1}^j v_i \le 1 - x / \sqrt{z} + j \sqrt{z}$ for all $j \in [1, m - 1]$, leaving implicit three parameter bounds from the surrounding proof of Theorem 1 (``, lines 265 and 269): $z \le x$, $x \le \sqrt{z}$, and $x / z \le m$. Without any one of these three bounds, the candidate maximizer $v^*$ (`Papers.arxiv_2111_13342.smoothingOptProfile`) or the resulting upper bound need not hold:
   - **Without $z \le x$**: take $x = 1/2$, $z = 1$, $m = 2$ (satisfying $x, z > 0$, $x \le \sqrt{z}$, and $x / z \le m$). The tuple $v = (1, 0)$ is feasible ($v_1 \le 1 - 1/2 + 1 = 3/2$), whereas $\lfloor x / z \rfloor = 0$ so the formula for $v^*$ gives $(3/2, 0)$ with $\sum_{i=1}^2 v^*_i = 3/2 \ne 1$.
   - **Without $x \le \sqrt{z}$**: take $x = 8/9$, $z = 4/9$, $m = 3$ (satisfying $0 < z \le x$ and $\lfloor x / z \rfloor + 1 = 3 \le m$, with $\sqrt{z} = 2/3$). The tuple $v = (1/3, 1/3, 1/3)$ is feasible ($v_1 = 1/3 \le 1/3$ and $v_1 + v_2 = 2/3 \le 1$), whereas $v^* = (1/3, 2/3, 0)$ violates $v^*_1 \ge v^*_2$.
   - **Without $x / z \le m$**: take $x = 1/10$, $z = 1/25$, $m = 2$ (satisfying $0 < z \le x \le \sqrt{z} = 1/5$, with $x / z = 5/2 > 2$). The tuple $v = (7/10, 3/10)$ satisfies every constraint of Lemma 7 ($v_1 \ge v_2 \ge 0$, $v_1 + v_2 = 1$, and $v_1 = 7/10 \le 1 - 1/2 + 1/5 = 7/10$), yet $\sum_{i=1}^2 v_i^2 = 29/50 = 0.58$ strictly exceeds both $\sum_{i=1}^2 (v^*_i)^2 = 53/100 = 0.53$ and the quadratic upper bound $(1 - x / \sqrt{z} + \sqrt{z})^2 + (x / z - 1) z = 11/20 = 0.55$ on line 297.

3. **Compiling Lean counterexamples**:
   In `Papers/arxiv_2111_13342/Smoothing.lean`:
   - `Papers.arxiv_2111_13342.smoothing_omitted_le_counterexample` refutes feasibility ($\sum v^*_i = 1$) without $z \le x$.
   - `Papers.arxiv_2111_13342.smoothing_omitted_sqrt_counterexample` refutes antitonicity ($v^*_1 \ge \cdots \ge v^*_m$) without $x \le \sqrt{z}$.
   - `Papers.arxiv_2111_13342.smoothing_omitted_dim_counterexample` refutes both $\sum v_i^2 \le \sum (v^*_i)^2$ and $\sum v_i^2 \le (1 - x/\sqrt{z} + \sqrt{z})^2 + (x/z - 1)z$ without $x / z \le m$.

4. **Sharp amended theorem**:
   `Papers.arxiv_2111_13342.smoothingOptProfile_antitone`, `Papers.arxiv_2111_13342.smoothingOptProfile_nonneg`, `Papers.arxiv_2111_13342.smoothingOptProfile_sum_eq_one`, `Papers.arxiv_2111_13342.smoothingOptProfile_prefix_sum_le`, `Papers.arxiv_2111_13342.smoothing_sum_sq_le_optProfile`, `Papers.arxiv_2111_13342.smoothingOptProfile_sum_sq_eq`, and `Papers.arxiv_2111_13342.smoothing_sum_sq_le` in `Papers/arxiv_2111_13342/Smoothing.lean` prove feasibility, optimality, the exact closed-form sum of squares, and the quadratic upper bound under the sharp hypotheses $0 < z \le x \le \sqrt{z}$ and $x / z \le m$ (including the boundary case $x / z = m$). Inside Theorem 1 (``) and Corollary 8 (``), all three hypotheses follow automatically in the contradiction branch $z < \frac{1}{k^2 - k + 5/4} < \frac{1}{k}$, so all main theorems of the paper hold with zero extra hypotheses.

## Source & Attribution

- **Title**: *On Connected Components with Many Edges*
- **Author(s)**: Sammy Luo
- **Copyright**: Copyright © 2023 Sammy Luo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.13342 (`arXiv:2111.13342v3`); DOI: https://doi.org/10.1137/22m1471365; SIAM Journal on Discrete Mathematics (Rank #105)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All numbered theorems, lemmas, and corollaries of `main.tex` (``, ``, ``, ``, ``, ``, ``, ``, ``, and ``), together with the $k$-split tightness construction for ``, the sharp equality $M(n, 3) = \lceil \frac{1}{6}\binom{n}{2} \rceil$ for all $n \ge 11$ with $n \ne 13, 17$ (and in particular all $n \ge 18$, lines 134 and 438), the small-$n$ evaluation $M(17, 3) = 24 > \lceil \frac{1}{6}\binom{17}{2} \rceil = 23$, and the asymptotically tight $\frac{1}{6}\binom{n}{2} - O(n)$ ($\frac{1}{6} - o(1)$) three-color circuit and trail Ramsey bounds from the Abstract and Section 3.3.

## Module Structure

All declarations live in `namespace Papers.arxiv_2111_13342` and are re-exported by `Papers/arxiv_2111_13342.lean`:

| Module | Mathematical content | Key Lean declarations |
|:--- |:--- |:--- |
| `MultipartiteInequality.lean` | Section 2: weighted Cauchy–Schwarz (``), complete multipartite edge-cut inequality (``), component-edge inequality (``), $k$-split tightness construction, $M(n, k)$ (`maxMonoCompEdges`), and $1/k^2$ coloring lower bound (``) | `weighted_cauchy_schwarz_finset`, `card_interedges_sq_ge_of_isCompleteMultipartite`, `exists_connectedComponent_edgeFinset_card_mul_ge`, `completeEquipartiteGraph_kSplit_equality`, `maxMonoCompEdges`, `exists_monochromatic_component_edgeFinset_ge_div_sq` |
| `Smoothing.lean` | Section 3.1: discrete convex smoothing lemma (``), quadratic upper bound, and compiling counterexamples for the three implicit parameter bounds | `smoothingOptProfile`, `smoothing_sum_sq_le_optProfile`, `smoothingOptProfile_sum_sq_eq`, `smoothing_sum_sq_le` |
| `ForestEulerian.lean` | Section 3.2 prerequisites: parity-fixing subforest deletion ($\le \lvert V \rvert - 1$ edges per color) and Eulerian closed-trail / circuit extraction on even-degree components | `exists_forest_parity_deleteEdges`, `exists_edgeLabeling_deleteEdges_forest`, `choose_sub_mul_le_sum_ncard_deleteEdges_labelGraph`, `exists_walk_isCircuit_ncard_of_forall_even_degree` |
| `GeneralColoringLowerBound.lean` | Section 3.1: partial-coloring smoothing reduction and Theorem 1 (``), $M(n, k) \ge \frac{1}{k^2 - k + 5/4}\binom{n}{2}$ for $k \ge 2$ | `partialColoring_smoothing_reduction`, `exists_monochromatic_component_ge_inv_quad`, `inv_quad_le_maxMonoCompEdges` |
| `ThreeColorLowerBound.lean` | Section 3.3: Lemma 9 (``), $M(n, 3) \ge \lceil \frac{1}{6}\binom{n}{2} \rceil$ for all $n$, and exact evaluation $M(17, 3) = 24$ (Figure 1) | `exists_three_coloring_component_ge_ceil_sixth`, `ceil_sixth_le_maxMonoCompEdges_three`, `threeColorWitness17`, `maxMonoCompEdges_seventeen_three` |
| `ThreeColorUpperBound.lean` | Section 3.3: Lemma 10 (``) for $n \ge 46$ (Figure 2), Theorem 2 (``), extension of $M(n, 3) = \lceil \frac{1}{6}\binom{n}{2} \rceil$ down to all $n \ge 11$ ($n \ne 13, 17$) and all $n \ge 18$, and explicit $n = 46$ witness ($M(46, 3) = 173$) | `exists_three_coloring_component_le_ceil_sixth`, `maxMonoCompEdges_three_eq_ceil_sixth`, `three_coloring_sharp_bound`, `maxMonoCompEdges_three_eq_ceil_sixth_of_ge_eleven`, `maxMonoCompEdges_three_eq_ceil_sixth_of_ge_eighteen`, `exists_explicit_three_coloring_46_witness` |
| `TrailRamsey.lean` | Section 3.2: Corollary 8 (``) multicolor closed-trail and circuit Ramsey lower bounds, plus sharpness of $2\lvert K \rvert + 1 \le \lvert V \rvert$ for nonempty circuits | `exists_monochromatic_closed_trail_ge_inv_quad_sub`, `exists_monochromatic_circuit_ge_inv_quad_sub`, `exists_two_coloring_fin4_no_monochromatic_circuit` |
| `ThreeColorTrailRamsey.lean` | Abstract & Section 3.3: asymptotically tight $\frac{1}{6}\binom{n}{2} - O(n)$ ($\frac{1}{6} - o(1)$) three-color circuit and trail Ramsey lower and upper bounds | `exists_three_coloring_circuit_ge_sixth_sub`, `exists_three_coloring_closed_trail_ge_sixth_sub`, `exists_three_coloring_all_trails_le_ceil_sixth`, `three_coloring_circuit_asymptotically_tight` |

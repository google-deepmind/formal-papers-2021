# Strong and Weighted Matchings in Inhomogenous Random Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ghurumuruhan Ganesan, *Strong and Weighted Matchings in Inhomogenous Random Graphs* (`arXiv:2108.07650v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies observed in the compiled source `str_match_ecp_fin.tex` (`arXiv:2108.07650v1`, Ghurumuruhan Ganesan, *Strong and Weighted Matchings in Inhomogenous Random Graphs*, DOI `10.1214/21-ecp408`) during formalization, together with machine-checked counterexamples and adjusted formulations in [`Errata.lean`](Papers/arxiv_2108_07650/Errata.lean).

### 1. Vertex-Ball Formula in Appendix Lemma 1 (Eq. (A.1))

- **Source location**: `str_match_ecp_fin.tex`, Appendix Lemma 1, Eq. (A.1) (lines 527–530) and its derivation (lines 556–563).
- **Compiled statement**: For a graph $H = (V, E)$ with $n$ vertices, $m$ edges, and no isolated edges, where $d_j(u)$ is the number of vertices at distance at most $j$ from $u$, the first inequality of Eq. (A.1) writes
  $$\nu_k(H) \geq \frac{m^2}{4}\left(\sum_{u \in V} d_1(u)(d_{k+1}(u) - 1)\right)^{-1}.$$
- **Note**: In the line-graph power $H_L^{(k+1)}$, a walk of length at most $k+1$ in $H$ starting from an endpoint $u$ of an edge $e = (u, v)$ can visit the same vertex multiple times via distinct intermediate vertices, so the number of edges incident to vertices reachable by paths of length at most $k+1$ is bounded by the count of *simple paths* of length $1 \le \ell \le k+1$ from $u$ rather than the cardinality of the metric ball of radius $k+1$. On the complete graph $H = K_{20}$ (`⊤ : SimpleGraph (Fin 20)`) with $k = 1$, $K_{20}$ has $m = 190$ edges, no isolated edges, and $\nu_1(K_{20}) = 1$, whereas:
  - using punctured balls ($d_1(u) = 19$, $d_2(u) = 19$), $\frac{190^2}{4 \cdot 20 \cdot 19 \cdot 18} = \frac{95}{72} > 1$;
  - using closed balls for $d_2$ ($d_1(u) = 19$, $d_2(u) = 20$), $\frac{190^2}{4 \cdot 20 \cdot 19 \cdot 19} = \frac{5}{4} > 1$;
  - using closed balls for both $d_1$ and $d_2$ ($d_1(u) = 20$, $d_2(u) = 20$), $\frac{190^2}{4 \cdot 20 \cdot 20 \cdot 19} = \frac{19}{16} > 1$.
- **Counterexample and formalization**:
  - Formalized counterexamples on `⊤ : SimpleGraph (Fin 20)`: `k20_vertexBall_counterexample` and `k20_closedVertexBall_counterexample` in [`Errata.lean`](Papers/arxiv_2108_07650/Errata.lean).
  - Amended bound: replacing $d_{k+1}(u)$ with `SimpleGraph.simplePathCount u (k + 1)` (the number of simple paths of length $1 \le \ell \le k+1$ starting at $u$) restores the valid inequality
    $$\nu_k(H) \geq \frac{m^2}{4\sum_{u \in V} d(u)\,(p_{k+1}(u) - 1)},$$
    proved in `SimpleGraph.sq_ncard_edgeSet_div_four_mul_sum_simplePathCount_le_strongMatchingNum` ([`Bounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/StrongMatching/Bounds.lean)) and exported as `strongMatching_simplePath_lower_bound` in [`AppendixLemmas.lean`](Papers/arxiv_2108_07650/AppendixLemmas.lean), together with its degree-moment corollary `strongMatching_degreeMoment_lower_bound`.

### 2. Reduction of `var(ν_k(G))` to Theorem 1 on `K_n` (Section 3, Proof of Theorem 2)

- **Source location**: `str_match_ecp_fin.tex`, Section 3, variance-reduction step in the proof of Theorem 2 (lines 409–412).
- **Compiled argument**: To deduce $\mathrm{var}(\nu_k(G)) \leq 4\,\mathbb{E}\nu_k(G)$ for $k \ge 3$, the proof applies Theorem 1 with weights $w(e) = \mathbf{1}(Z_e < p(e))$ on the complete graph $K_n$.
- **Note**: For any $k \ge 1$ and $n \ge 2$, the complete graph $K_n$ has $\nu_k(K_n) = 1$, so the minimum weight $M_k(K_n)$ of a maximum $k$-strong matching of $K_n$ with $[0, 1]$-valued edge weights satisfies $M_k(K_n) \le 1$ identically, whereas $\nu_k(G)$ can be arbitrarily large when $G \subseteq K_n$ has multiple separated edges. Moreover, unlike ordinary ($k = 0$) matchings, $\nu_k$ is non-monotone under edge addition for every $k \ge 1$: on $2K_2 \subseteq P_4 \subseteq K_4$ (`twoK2Graph ≤ twoK2PlusBridgeGraph ≤ ⊤` on `Fin 4`), $\nu_k(2K_2) = 2$ while $\nu_k(P_4) = \nu_k(K_4) = 1$ for all $k \ge 1$, even though the added edge $s(0, 2)$ lies in no maximum $k$-strong matching of either graph.
- **Counterexample & Direct Proof of Theorem 2**:
  - Formalized counterexamples: `minStrongMatchingWeight_top_le_one`, `strongMatchingNum_twoK2`, `strongMatchingNum_twoK2PlusBridge_of_pos`, and `strongMatchingNum_nonmonotone_add_edge_witness` in [`Errata.lean`](Papers/arxiv_2108_07650/Errata.lean).
  - Theorem 2 (Eq. (3.4)) itself holds as stated and is proved unconditionally in `randomGraph_strongMatchingNum_lower_bound` and `randomGraph_strongMatchingNum_bounds` ([`RandomGraphMatching.lean`](Papers/arxiv_2108_07650/RandomGraphMatching.lean)) by combining simultaneous high-probability upper- and lower-tail degree concentration with the degree-moment bound `strongMatching_degreeMoment_lower_bound`.

## Source & Attribution

- **Title**: *Strong and Weighted Matchings in Inhomogenous Random Graphs*
- **Author(s)**: Ghurumuruhan Ganesan
- **Copyright**: Copyright © 2021 Ghurumuruhan Ganesan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07650 (`arXiv:2108.07650v1`); DOI: https://doi.org/10.1214/21-ecp408; Electronic Communications in Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalized Results

Every compiled definition, lemma, and theorem in `str_match_ecp_fin.tex` (`arXiv:2108.07650v1`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`k`-Strong Matchings (Definition 1)**:
   - Equivalence between the paper's walk-separation formulation (`isStrongMatching_iff_no_walk_le`) and `SimpleGraph.IsStrongMatching` / `SimpleGraph.strongMatchingNum`, together with the `k = 0` ordinary-matching and `k = 1` induced-matching specializations (`isStrongMatching_zero_iff_disjoint`, `isStrongMatching_one_iff_induced`).
2. **Minimum Weight of a Maximum `k`-Strong Matching (Theorem 1)**:
   - **Part (a) (Eq. (2.2))**: `minStrongMatchingWeight_integral_le` (`E[M_k(H)] ≤ μ * ν_k(H)`) and `minStrongMatchingWeight_variance_le` (`Var[M_k(H)] ≤ μ₂ * ν_k(H)` via Efron–Stein, implying `Var[M_k(H)] ≤ 4 * μ₂ * ν_k(H)` in `minStrongMatchingWeight_variance_le_four_mul` and `weightedMatching_mean_var_le`). Both inequalities hold for any finite graph `H` with `E(H).Nonempty` (the paper's isolated-edge hypothesis is not needed).
   - **Part (b) (Eq. (2.4))**: `minStrongMatchingWeight_tail_ge` (`P(M_k(H) ≥ γ₁ * ν_k(H)) ≥ 1 - exp (-γ₂ * |E(H)|)`) and `minStrongMatchingWeight_linear_lower_bound` (`C(Δ, k, F₁, F₂) * ν_k(H) ≤ E[M_k(H)]`), instantiated on `SimpleGraph.pathGraph 3` for both discrete coin weights and uniform `[0, 1]` weights (`weightedMatching_pathGraph3_coin_witness`, `weightedMatching_pathGraph3_uniform_witness`).
3. **Inhomogeneous Random Graphs (Theorem 2, Eq. (3.4))**:
   - **Upper bound (`randomGraph_strongMatchingNum_upper_bound`)**: iterative BFS sphere exploration (`sphereFinset`, `exploreBall`, `exploreNew`) establishing `ν_k(G) ≤ D₂ * n ^ θ_up` with probability at least `1 - exp (-D_exp * n ^ (1 - β + δ_low))` for all large `n`, where `θ_up := 1 - kHalf k * (1 - β + δ_low)`.
   - **Lower bound (`randomGraph_strongMatchingNum_lower_bound`)**: simultaneous concentration of minimum degrees (`deg_G(v) ≥ 2`, giving `NoIsolatedEdges`), edge count, and upper degrees combined with Jensen degree-moment bounds and `strongMatching_degreeMoment_lower_bound`, yielding `ν_k(G) ≥ D₁ * n ^ θ_low` with probability at least `1 - D₃ / n ^ θ_low` for all large `n`, where `θ_low := 1 - k * (1 - β + δ_av) - 2 * (δ_av - δ_low)`.
   - **Combined two-sided theorem (`randomGraph_strongMatchingNum_bounds`)**: `P(D₁ * n ^ θ_low ≤ ν_k(G) ≤ D₂ * n ^ θ_up) ≥ 1 - D₃ / n ^ θ_low` for all large `n`, plus `theorem2_parameter_joint_witness` on the concrete product-Bernoulli random graph `G(n, n^{-3/4})`.
4. **Appendix Lemmas & Figure 1 (Appendix Lemma 1, Figure 1, and Appendix Lemma 2)**:
   - `strongMatching_maxDegree_lower_bound`, `strongMatching_simplePath_lower_bound`, `strongMatching_degreeMoment_lower_bound`, `strongMatching_ballPacking_upper_bound`, `strongMatching_puncturedBallPacking_upper_bound` (noting that `kHalf k := (k - 1) / 2` in [`Defs.lean`](Papers/arxiv_2108_07650/Defs.lean) uniformly captures both parity clauses of `k₁` in Theorem 2 and Appendix Lemma 1), `figSquaresGraph` / `figSquaresGraph_lineGraph_edgeSet_ncard` / `figSquaresGraph_matching_and_lineGraph_indepSet` (illustrating the matching/stable-set duality on a 6-vertex, 5-edge tree; Figure 1's `line_graph.eps` depicts `K_4 - e`), `unitSum_abs_sub_ge_le`, and `bernSum_abs_sub_ge_le`.
5. **Formalization Notes & Counterexamples (`## Formalization Notes` and `Errata.lean`)**:
   - See `## Formalization Notes` for machine-checked counterexamples and adjusted formulations for two compiled source discrepancies in `arXiv:2108.07650v1`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2108_07650`)

- [`Papers/arxiv_2108_07650/Defs.lean`](Papers/arxiv_2108_07650/Defs.lean) — Strong-matching walk bridge, `maxStrongMatchings`, `matchingWeight`, `minStrongMatchingWeight`, measurable `canonicalMinMatching`, `edgeIndicatorGraph`, and `kHalf`.
- [`Papers/arxiv_2108_07650/AppendixLemmas.lean`](Papers/arxiv_2108_07650/AppendixLemmas.lean) — Appendix Lemma 1 extremal bounds, Figure 1 line-graph duality illustration, and Appendix Lemma 2 multiplicative Chernoff inequalities.
- [`Papers/arxiv_2108_07650/WeightedMatching.lean`](Papers/arxiv_2108_07650/WeightedMatching.lean) — Theorem 1(a)–(b) expectation, Efron–Stein variance, exponential tail, linear lower bound, and `pathGraph 3` witnesses.
- [`Papers/arxiv_2108_07650/RandomGraphMoments.lean`](Papers/arxiv_2108_07650/RandomGraphMoments.lean) — Edge-indicator count/degree identities and simple-path second-moment expectation bound (`J_k(n) ≤ U_k(n) + V_k(n)`).
- [`Papers/arxiv_2108_07650/RandomGraphExploration.lean`](Papers/arxiv_2108_07650/RandomGraphExploration.lean) — Deterministic BFS spheres/sub-steps and Theorem 2 upper bound.
- [`Papers/arxiv_2108_07650/RandomGraphMatching.lean`](Papers/arxiv_2108_07650/RandomGraphMatching.lean) — Theorem 2 lower bound, combined two-sided asymptotic bound (Eq. (3.4)), and concrete `G(n, n^{-3/4})` joint-satisfiability witness.
- [`Papers/arxiv_2108_07650/Errata.lean`](Papers/arxiv_2108_07650/Errata.lean) — Compiling `SimpleGraph` counterexamples (`K₂₀` and `2K₂ ⊆ P₄ ⊆ K₄`) and adjusted formulations.

### Reusable `PaperLib` Foundations (`namespace SimpleGraph`)

- [`PaperLib/Combinatorics/SimpleGraph/StrongMatching/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/StrongMatching/Defs.lean) — `IsStrongMatching`, `strongMatchingNum`, non-monotonicity witnesses, and line-graph distance-power duality `ν_k(G) = α(L(G)^{(k+1)})`.
- [`PaperLib/Combinatorics/SimpleGraph/StrongMatching/Balls.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/StrongMatching/Balls.lean) — `IsIsolatedEdge`, `NoIsolatedEdges`, `puncturedBallFinset`, and metric-ball identities.
- [`PaperLib/Combinatorics/SimpleGraph/StrongMatching/Walks.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/StrongMatching/Walks.lean) — Bounded-length simple paths `simplePathLayerFinset`, `simplePathCount`, and line-graph neighborhood bounds.
- [`PaperLib/Combinatorics/SimpleGraph/StrongMatching/Bounds.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/StrongMatching/Bounds.lean) — Ball-packing upper bounds, simple-path and degree-moment lower bounds, maximum-degree lower bound, and `K₂₀` sharpness witness.

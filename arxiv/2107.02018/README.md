# Spanner Approximations in Practice (`arXiv:2107.02018`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, structural lower bounds, and
algorithm-engineering correctness properties in Markus Chimani and Finn Stutzenstein, *"Spanner
Approximations in Practice"* (`arXiv:2107.02018`). All formalized theorems are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

**Scope note:** This formalization covers the mathematical definitions (`def:spanner`,
`def:spanner-problem`), structural connectivity and approximation-ratio results, and
algorithm-engineering correctness claims for `ADDJS`, `KP`, `BBMRY`, and `EN` in Sections 1–3 and
Appendix A of `arXiv:2107.02018`. Section 4 (*Experimental Results*, C++/OGDF/CPLEX runtime and
quality benchmarks on Random, Steinlib, and Tsplib) and Appendix B (*Further diagrams*) are
empirical computational evaluations outside the scope of formal proof.

## Source & Attribution

- **Title**: *Spanner Approximations in Practice*
- **Author(s)**: Markus Chimani, Finn Stutzenstein
- **Copyright**: Copyright © 2021 Markus Chimani, Finn Stutzenstein
- **Source**: https://arxiv.org/abs/2107.02018 (`arXiv:2107.02018v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules & Main Results

All declarations live inside `namespace Papers.arxiv_2107_02018` and are re-exported by
[arxiv-2107.02018.lean](Papers/arxiv_2107_02018/). Upstream carriers are reused directly from
`Mathlib` (`SimpleGraph`, `Digraph`), `TauCeti` (`TauCeti.ArrowWalk`), `CslibFrontier`
(`SimpleGraph.vertexDist`, `SimpleGraph.IsMST`, `Digraph.IsInArborescence`,
`Digraph.IsOutArborescence`), and `PaperLib` (`SimpleGraph.IsMultSpanner`,
`SimpleGraph.exists_isMultSpanner_card_le`, `SimpleGraph.metricBallFinset`).

| Module | Source Reference (`main.tex`) | Key Declarations (`Papers.arxiv_2107_02018.*`) |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2107_02018/Defs.lean) | §1 `def:spanner` (L101–104), quality measures (L106), `def:spanner-problem` (L107–109) | `IsUnweightedMultSpanner`, `IsWeightedMultSpanner`, `spannerSize`, `spannerSparseness`, `mstWeight`, `spannerLightness`, `IsSparsestSpanner`, `IsLightestSpanner`, `exists_isSparsestSpanner`, `exists_isLightestSpanner`, `digraphDist`, `IsDirectedMultSpanner`, `IsDirectedSparsestSpanner`, `exists_isDirectedSparsestSpanner` |
| [ConnectivityBounds.lean](Papers/arxiv_2107_02018/ConnectivityBounds.lean) | §1 (L106), §2 (L147), §3 `EN` (L205) | `connected_of_isWeightedMultSpanner`, `card_connectedComponent_eq_of_isWeightedMultSpanner`, `card_sub_components_le_spannerSize_of_isWeightedMultSpanner`, `card_sub_one_le_spannerSize_of_connected`, `exists_disconnected_spanner_size_lt_card_sub_one`, `exists_isMultSpanner_approx_ratio`, `one_le_spannerLightness_of_connected` |
| [GreedyAndKP.lean](Papers/arxiv_2107_02018/GreedyAndKP.lean) | §2 (L122, L145), §3 `ADDJS`/`KP` (L181–187), §4.3 (L354) | `boundedSearchExceeds_iff_unreachable_or_lt_vertexDist`, `addjsSpanner`, `isWeightedMultSpanner_addjsSpanner`, `egirth_ge_of_addjsSpanner`, `card_edgeFinset_addjsSpanner_le`, `IsCoveredEdge`, `isUnweightedMultSpanner_two_of_forall_mem_or_covered`, `kpStar_covers_inducedEdges`, `KPInvariant`, `kpInvariant_step`, `isUnweightedMultSpanner_two_of_kpInvariant`, `isSparsestSpanner_star_completeGraph` |
| [BBMRY.lean](Papers/arxiv_2107_02018/BBMRY.lean) | §2 (L149), §3 `BBMRY` (L189–195) | `dOut`, `dIn`, `localVertices`, `localArcs`, `mem_localVertices_iff`, `localArcs_adj_iff`, `mem_localVertices_iff_of_arborescences`, `IsThinArc`, `IsThickArc`, `Settles`, `IsAntispanner`, `IsMinimalAntispanner`, `settles_iff_hits_minimalAntispanners`, `isDirectedMultSpanner_iff_hits_minimalAntispanners`, `isAntispanner_localArcs_sdiff`, `isMinimalAntispanner_iff_forall_erase`, `greedyMinimizeList`, `isMinimalAntispanner_greedyMinimize` |
| [ElkinNeiman.lean](Papers/arxiv_2107_02018/ElkinNeiman.lean) | §2 (L154), §3 `EN` (L200–214), App. A (L420–464) | `enReceiverBall_eq_enSenderBall`, `enMessage_eq_reversed`, `enFirstEdge_iff_senderShortestPathEdge`, `exists_isShortestPathFirstStep`, `enSpanner`, `isUnweightedMultSpanner_enSpanner`, `card_sub_components_le_spannerSize_enSpanner`, `enSingleVertexFailProb_eq`, `enSingleVertexFailProb_strictMono` |
| [Witnesses.lean](Papers/arxiv_2107_02018/Witnesses.lean) | Joint intended-domain witnesses | `exists_nontrivial_weighted_spanner_witness`, `exists_nontrivial_kp_shrinking_witness`, `exists_nontrivial_bbmry_antispanner_witness`, `exists_nontrivial_en_spanner_witness` |

## Formalization Notes

The following minor statement clarifications were resolved during formalization of `arXiv:2107.02018`
(`main.tex`), each paired with a compiling witness proved under
standard Lean axioms:

1. **Walks vs. simple paths in the `BBMRY` local-graph equivalence (`main.tex:190-191`)**:
   Line 190 defines the local vertex set $V^{s,t}$ via paths from $s$ to $t$ of length at most
   $\alpha \cdot d_G(s,t)$, and line 191 states
   $x \in V^{s,t} \iff d_{\mathrm{out}}(s,x) + d_{\mathrm{in}}(t,x) \le \alpha \cdot d_G(s,t)$.
   When "path" is read as a directed *walk* (`localVertices`), the equivalence holds unconditionally
   (`Papers.arxiv_2107_02018.mem_localVertices_iff`). If restricted to simple directed paths
   (`TauCeti.ArrowWalk.IsPath`), the reverse implication can fail when every short walk through $x$
   revisits a cut vertex; this is witnessed by
   `Papers.arxiv_2107_02018.exists_simplePath_vs_walk_localVertices_counterexample` on a
   positive-weighted `4`-vertex digraph.
2. **Walk-arcs vs. vertex-induced arcs for `E^{s,t}` (`main.tex:190, 195`)**:
   Line 190 refers to $G^{s,t} = (V^{s,t}, E^{s,t})$ as induced by $V^{s,t}$, while line 195
   characterizes $(u,v) \in E^{s,t} \iff d_{\mathrm{out}}(s,u) + w(u,v) + d_{\mathrm{in}}(t,v) \le \alpha \cdot d_G(s,t)$.
   Our `localArcs` follows the walk-arc characterization of line 195 (`localArcs_adj_iff`,
   `isAntispanner_localArcs_sdiff`). As witnessed by
   `Papers.arxiv_2107_02018.exists_induced_vs_walkArc_localArcs_counterexample`, a heavy arc
   between two vertices in $V^{s,t}$ belongs to the vertex-induced subgraph on $V^{s,t}$ yet fails
   the inequality of line 195.
3. **Non-strict distance inequality for antispanners (`main.tex:149`)**:
   Line 149 informally phrases an antispanner as blocking paths of length "less then
   $\alpha \cdot d_G(s,t)$", whereas `def:spanner` (line 102) and settling (line 193) use the
   non-strict bound $\le \alpha \cdot d_G(s,t)$. Consistent with lines 102 and 193–195,
   `IsAntispanner` excludes all walks of length $\le \alpha \cdot d_G(s,t)$, giving exact
   hitting-set duality (`isDirectedMultSpanner_iff_hits_minimalAntispanners`).
4. **Clarifications in Appendix A pseudocode for `EN` (`Algorithm 1`, `main.tex:444-459`)**:
   Section 3 (`main.tex:154, 203-212`) specifies the reversed-BFS formulation cleanly, which we
   formalize in `enSpanner` and prove correct in `isUnweightedMultSpanner_enSpanner`. In Appendix
   A's pseudocode listing, four minor presentation discrepancies appear relative to Section 3:
   (a) line 445 (`if e = null then e := {y, u}`) mutates the edge variable `e` in place across all
   unmarked neighbors `u` of `y = x` instead of binding a fresh per-neighbor edge `e'` (witnessed
   by `Papers.arxiv_2107_02018.exists_en_mutatedEdge_bug_counterexample`, where reusing `e`
   across neighbors of the middle vertex of a `3`-vertex path disconnects a valid `3`-spanner);
   (b) line 447 assigns `m_u := r_u - distance` rather than `r_u - (distance + 1)` (the distance
   from `x` to neighbor `u`), and omits setting `m_x := r_x` when marking `x` at line 441;
   (c) line 449 tests `distance < k` before enqueueing `u` at `distance + 1` (which allows
   dequeueing at `distance = k` and inspecting distance `k + 1`), rather than `distance + 1 < k`;
   and (d) line 459 writes `E' < (n - NumberOfComponents(G))` for `|E'| < n - c`.

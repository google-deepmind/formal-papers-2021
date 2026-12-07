# On the Edge Dimension and Fractional Edge Dimension of Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eunjeong Yi, *"On the edge dimension and fractional edge dimension of graphs"* (`arXiv:2103.07375v1`, 2021). All definitions, observations, lemmas, propositions, theorems, corollaries, and closing separation constructions of the paper are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external megatheorem axioms.

## Source & Attribution

- **Title**: *On the edge dimension and fractional edge dimension of graphs*
- **Author(s)**: Eunjeong Yi
- **Copyright**: Copyright © 2021 Eunjeong Yi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07375 (`arXiv:2103.07375`, formalized from `arXiv:2103.07375v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Order condition $|V(G)| \ge 3$ in Observation 2.1(b),(d) (`arXiv:2103.07375v1`, `main.tex:153-161`)**: Observation 2.1 states that if $x$ and $y$ are distinct twins in a graph $G$, then (a) $R \cap \{x, y\} \neq \emptyset$ for every resolving set $R$ and (c) $g(x) + g(y) \ge 1$ for every resolving function $g$, together with the edge-metric counterparts (b) $S \cap \{x, y\} \neq \emptyset$ for every edge resolving set $S$ and (d) $h(x) + h(y) \ge 1$ for every edge resolving function $h$. Unlike Observation 2.2 immediately below it (`main.tex:163`), Observation 2.1 omits the order condition $|V(G)| \ge 3$. On the connected graph $K_2$ of order $2$, the two vertices $0$ and $1$ are distinct twins (`Papers.arxiv_2103_07375.obs_twin_k2_hypotheses_nonvacuous`), yet $K_2$ has only a single edge $e = \{0, 1\}$, so $\emptyset$ trivially resolves $E(K_2)$ with $\emptyset \cap \{0, 1\} = \emptyset$ (`Papers.arxiv_2103_07375.obs_twin_b_counterexample_k2`), and the identically zero weight function $h \equiv 0$ is an edge resolving function satisfying $h(0) + h(1) = 0 < 1$ (`Papers.arxiv_2103_07375.obs_twin_d_counterexample_k2`). Adding the standing order hypothesis $3 \le |V(G)|$ restores both statements unconditionally (`Papers.arxiv_2103_07375.obs_twin_b` and `Papers.arxiv_2103_07375.obs_twin_d`), and every downstream invocation in the paper satisfies $|V(G)| \ge 3$.
- **Open questions**: Questions 2.13, 2.18, 2.19, 3.10, and 3.11 (`main.tex:588-590`, `main.tex:709-715`, and `main.tex:996-1002`) are open research questions posed by the author rather than mathematical claims.

## Mathematical Scope & Module Overview

General finite-graph definitions and foundational properties for vertex/edge resolving sets, twins, and fractional metric and fractional edge metric dimensions (`SimpleGraph.vertexResolvingSet`, `SimpleGraph.edgeResolvingSet`, `SimpleGraph.IsResolvingFun`, `SimpleGraph.IsEdgeResolvingFun`, `SimpleGraph.fractionalMetricDim`, `SimpleGraph.fractionalEdgeMetricDim` in `PaperLib/Combinatorics/SimpleGraph/FractionalMetric.lean`, building on `SimpleGraph.IsTwin` in `PaperLib/Combinatorics/SimpleGraph/FaultTolerantMetric.lean`) are reused directly. Paper-specific constructions, characterizations, and family evaluations are organized under `namespace Papers.arxiv_2103_07375` across nine leaf modules re-exported by `Papers/arxiv_2103_07375.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2103_07375/Defs.lean` | Distance coordinate vectors (`vertexCode`, `edgeCode`), $\{0, 1\}$-valued LP restriction bridges, twin equivalence-class bounds (with $K_2$ boundary analysis), general fractional bounds, minimum-degree lower bound, and Figure 1 non-isomorphic coordinate-sharing witnesses |
| `Papers/arxiv_2103_07375/Planarity.lean` | Wagner minor equivalence on finite graphs, forbidden $K_5$ and $K_{3, 3}$ subgraphs when $\dim(G) \le 2$ or $\mathrm{edim}(G) \le 2$, and the Figure 2 non-planar graph with $\dim(G) = \mathrm{edim}(G) = 2$ |
| `Papers/arxiv_2103_07375/SubgraphNonMonotonicity.lean` | Unbounded $\dim(H)/\dim(G)$ and $\dim_f(H)/\dim_f(G)$ ratios on broadcast graphs (Figure 3), $K_{4, 2} \subset G$ edge-dimension drop (Figure 4), and unbounded $\mathrm{edim}(H) - \mathrm{edim}(G)$ and $\mathrm{edim}_f(H) - \mathrm{edim}_f(G)$ differences (Figure 5) |
| `Papers/arxiv_2103_07375/ExtremalBounds.lean` | Universal bounds $[1, |V(G)|/2]$, derangement and clique/coclique blow-up characterizations of $\dim_f(G) = |V(G)|/2$, path characterizations $\dim_f(G) = 1$ and $\mathrm{edim}_f(G) = 1$, upper-extremal implication $\dim_f(G) = |V(G)|/2 \implies \mathrm{edim}_f(G) = |V(G)|/2$, and Zubrilina's graphs (Figure 6) |
| `Papers/arxiv_2103_07375/Trees.lean` | Bipartite inequality $\mathrm{edim}_f(G) \le \dim_f(G)$, terminal subtrees $T_w$, subtree edge-resolving dichotomy (`lemma_tree2`), and exact formulas $\dim_f(T) = \mathrm{edim}_f(T)$ on finite trees |
| `Papers/arxiv_2103_07375/CyclePetersen.lean` | Exact $\dim_f$ and $\mathrm{edim}_f$ formulas on cycles $C_n$ ($n \ge 3$) and the Petersen graph $\mathcal{P}$ |
| `Papers/arxiv_2103_07375/WheelGraphs.lean` | Exact $\dim_f$ and $\mathrm{edim}_f$ formulas on wheel graphs $W_n = K_1 + C_{n-1}$ ($n \ge 4$) |
| `Papers/arxiv_2103_07375/MultipartiteGrid.lean` | Exact $\dim_f$, $\mathrm{edim}$, and $\mathrm{edim}_f$ formulas on complete $k$-partite graphs $K_{a_1, \dots, a_k}$ and Cartesian grids $P_s \square P_t$ |
| `Papers/arxiv_2103_07375/EdgeFractionalGap.lean` | Arbitrarily large gaps $\mathrm{edim}(G) - \mathrm{edim}_f(G)$ on complete graphs $K_n$ and on finite trees (`uniformMajorTree`) |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declarations | Module |
| :--- | :--- | :--- |
| Section 1 coordinate codes & LP relaxations (`main.tex:129-140`) | `vertexCode`, `edgeCode`, `sInf_zero_one_isResolvingFun_eq_metricDim`, `sInf_zero_one_isEdgeResolvingFun_eq_edgeMetricDim` | `Defs.lean` |
| Twin structure & Observation 2.1 (`main.tex:150-161`) | `isClique_or_isIndepSet_twinClass`, `obs_twin_a`, `obs_twin_b`, `obs_twin_c`, `obs_twin_d`, `obs_twin_b_counterexample_k2`, `obs_twin_d_counterexample_k2` | `Defs.lean` |
| Observation 2.2 (`main.tex:163-169`) | `obs_frac_a`, `obs_frac_b` | `Defs.lean` |
| Minimum-degree helper $\delta(G) \ge 2 \implies \mathrm{edim}(G) \ge 2$ (`main.tex:173`, `main.tex:291`) | `two_le_edgeMetricDim_of_forall_two_le_degree` | `Defs.lean` |
| Figure 1(a),(b) non-isomorphic coordinate pairs (`main.tex:173-257`) | `fig1aG1`, `fig1aG2`, `exists_noniso_same_vertexCode`, `fig1bH1`, `fig1bH2`, `exists_noniso_same_edgeCode` | `Defs.lean` |
| Theorem 2.3 (Wagner planarity equivalence, `main.tex:261-263`) | `wagner_planar_iff_not_isMinor` | `Planarity.lean` |
| Theorem 2.4(a),(b) (`main.tex:265-270`) | `not_isContained_k5_and_k33_of_metricDim_eq_two`, `exists_nonplanar_metricDim_eq_two` | `Planarity.lean` |
| Theorem 2.5 (`main.tex:274-284`) | `not_isContained_k5_and_k33_of_edgeMetricDim_le_two`, `not_isContained_k5_and_k33_of_edgeMetricDim_eq_two` | `Planarity.lean` |
| Theorem 2.6 & Figure 2 (`main.tex:286-342`) | `fig2Graph`, `not_isTopologicallyPlanar_fig2Graph`, `fig2Graph_metricDim_eq_two`, `fig2Graph_edgeMetricDim_eq_two`, `exists_nonplanar_edgeMetricDim_eq_two` | `Planarity.lean` |
| Theorem 2.7 (`main.tex:346-348`) | `fracdim_bounds`, `fracdim_eq_half_card_iff_exists_derangement` | `ExtremalBounds.lean` |
| Theorem 2.8 (`main.tex:350-354`) | `cliqueCocliqueBlowup`, `fracdim_eq_half_card_iff_cliqueCocliqueBlowup` | `ExtremalBounds.lean` |
| Theorem 2.9 & Corollary 2.10 (`main.tex:358-422`) | `broadcastSubH`, `broadcastSuperG`, `exists_isContained_metricDim_ratio_gt`, `exists_isContained_fractionalMetricDim_ratio_gt` | `SubgraphNonMonotonicity.lean` |
| Lemma 2.11 & Figure 4 strict $\mathrm{edim}$ drop (`main.tex:426-479`) | `fig4Graph`, `fig4SubK42Emb`, `exists_isContained_edgeMetricDim_lt` | `SubgraphNonMonotonicity.lean` |
| Proposition 2.12 & Figure 5 (`main.tex:483-586`) | `edimDiffSubH`, `edimDiffSuperG`, `edimDiffSubH_edim_and_edim_frac_eq`, `edimDiffSuperG_edgeMetricDim_le`, `exists_isContained_edim_and_edim_frac_diff_gt` | `SubgraphNonMonotonicity.lean` |
| Proposition 2.14 (`main.tex:595-601`) | `edim_frac_bounds` | `ExtremalBounds.lean` |
| Proposition 2.15 (`main.tex:606-608`) | `dim_frac_eq_one_iff_iso_pathGraph` | `ExtremalBounds.lean` |
| Proposition 2.16 (`main.tex:612-628`) | `edim_frac_eq_one_iff_iso_pathGraph` | `ExtremalBounds.lean` |
| Theorem 2.17 & Figure 6 (`main.tex:632-707`) | `edim_frac_eq_half_card_of_dim_frac_eq_half_card`, `zubrilinaGraph`, `zubrilinaGraph_metricDim_eq`, `zubrilinaGraph_fractionalMetricDim_eq`, `zubrilinaGraph_fractionalEdgeMetricDim_eq`, `exists_edim_frac_eq_half_card_and_ratio_gt` | `ExtremalBounds.lean` |
| Theorem 3.1(a), Lemma 3.2, Proposition 3.3 (`main.tex:726-787`) | `Connected.fractionalEdgeMetricDim_le_fractionalMetricDim_of_isBipartite`, `lemma_tree2`, `tree_fractionalMetricDim_eq`, `tree_fractionalEdgeMetricDim_eq`, `tree_fractionalEdgeMetricDim_eq_fractionalMetricDim` | `Trees.lean` |
| Theorem 3.1(b) & Proposition 3.4 (`main.tex:733-737, 792-804`) | `cycleGraph_fractionalMetricDim_eq`, `cycleGraph_fractionalEdgeMetricDim_eq`, `cycleGraph_fractionalEdgeMetricDim_eq_fractionalMetricDim` | `CyclePetersen.lean` |
| Theorem 3.1(c) & Proposition 3.5 (`main.tex:738, 808-851`) | `petersenGraph_fractionalMetricDim_eq`, `petersenGraph_fractionalEdgeMetricDim_eq`, `petersenGraph_dim_frac_lt_edim_frac` | `CyclePetersen.lean` |
| Theorem 3.1(d) & Proposition 3.6 (`main.tex:739-744, 857-877`) | `wheelGraph_fractionalMetricDim_eq`, `wheelGraph_fractionalEdgeMetricDim_eq`, `wheelGraph_dim_frac_lt_edim_frac` | `WheelGraphs.lean` |
| Theorem 3.1(e) & Proposition 3.7 (`main.tex:745-752, 882-901`) | `singletonPartCount`, `completeMultipartite_fractionalMetricDim_eq`, `completeMultipartite_fractionalEdgeMetricDim_eq`, `completeMultipartite_dim_frac_le_and_lt_iff` | `MultipartiteGrid.lean` |
| Theorem 3.1(f) & Propositions 3.8–3.9 (`main.tex:753, 906-991`) | `gridGraph_fractionalMetricDim_eq`, `gridGraph_edgeMetricDim_eq`, `gridGraph_fractionalEdgeMetricDim_eq` | `MultipartiteGrid.lean` |
| Closing Remark (`main.tex:1005-1007`) | `completeGraph_edim_sub_edim_frac`, `exists_edim_sub_edim_frac_gt`, `tree_edgeMetricDim_eq_metricDim`, `uniformMajorTree`, `exists_isTree_edim_sub_edim_frac_gt` | `EdgeFractionalGap.lean` |

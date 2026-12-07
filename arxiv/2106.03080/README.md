# On Doubly Resolving Sets in Graphs (`arXiv:2106.03080v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Mohsen Jannesari's paper
*On doubly resolving sets in graphs* (listed in arXiv metadata as *On minimal doubly resolving sets
in graphs*, `arXiv:2106.03080v2`, 2021-06-06), verified unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *On minimal doubly resolving sets in graphs* (manuscript title: *On doubly resolving sets in graphs*)
- **Author(s)**: Mohsen Jannesari (Department of Science, Shahreza Campus, University of Isfahan)
- **Copyright**: Copyright © 2021 Mohsen Jannesari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.03080 (`arXiv:2106.03080`, formalized version `arXiv:2106.03080v2`, submitted 2021-06-06; `main.tex`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Two vertices $u, v$ in a connected simple graph $G$ are *doubly resolved* by $x, y \in V(G)$ if
$$d_G(v, x) - d_G(u, x) \neq d_G(v, y) - d_G(u, y).$$
A subset $W \subseteq V(G)$ is a *doubly resolving set* for $G$ if every pair of distinct vertices
is doubly resolved by some pair in $W$, a minimum-cardinality doubly resolving set is a *doubly
basis*, and its cardinality $\psi(G)$ is the *doubly resolving number* of $G$.

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2106.03080v2` is formalized
unconditionally under standard Lean axioms on canonical `Mathlib` and `PaperLib` `SimpleGraph`
carriers (`SimpleGraph.DoublyResolves`, `SimpleGraph.IsDoublyResolvingSet`,
`SimpleGraph.doublyMetricDim`, `SimpleGraph.IsDoublyResolvingBasis`, `SimpleGraph.leaves`,
`SimpleGraph.IsUnicyclic`, `SimpleGraph.AreTwins`, `SimpleGraph.join`,
`SimpleGraph.IsMetricGenerator`, `SimpleGraph.metricDim`) inside
`namespace Papers.arxiv_2106_03080`:

1. **Foundations, twins, and the order–diameter bound**:
   - Equivalence of injectivity of the ordered metric representation $r(v \mid W)$ with metric
     generation (`injective_metricRepr_iff_isMetricGenerator`), paper-specific unicyclic
     cycle–branch carriers (`cycleVerts`, `uniqueCycleSubgraph`, `cycleOrder`, `cycleBranchVerts`,
     `cycleBranchTree`), and recalls of $\psi(G) \ge 2$, $\psi(G) \le n - 1$, $\psi(K_n)$,
     $\psi(P_n)$, and $\psi(C_n)$ on canonical `SimpleGraph.doublyMetricDim`.
   - Shortest-path characterization of unresolved pairs (`doublyResolves_self`,
     `isDoublyResolvingSet_iff_notMem`, `exists_shortest_isPath_mem_of_not_doublyResolves`) and
     twin-pair forced membership and exchange (`mem_or_mem_of_areTwins_of_isDoublyResolvingSet`,
     `isDoublyResolvingSet_diff_singleton_union_of_areTwins`).
   - The upper bound $\psi(G) \le n - \mathrm{diam}(G) + 1$
     (`doublyMetricDim_le_card_sub_diam_add_one`) and sharpness on path graphs $P_n$
     (`doublyMetricDim_pathGraph_eq_sub_diam_add_one`).
2. **Exact values on standard graph families**:
   - Cycle graphs $\psi(C_n) = 2$ for odd $n \ge 3$ and $3$ for even $n \ge 4$
     (`doublyMetricDim_cycleGraph_eq`), plus vertex-transitive doubly basis existence
     (`exists_isDoublyResolvingBasis_mem_cycleGraph`).
   - Complete bipartite graphs $\psi(K_{r, s}) = n - 1$ for $1 \le r \le 2$ and $n - 2$ for
     $3 \le r \le s$ (`doublyMetricDim_completeBipartiteGraph`), and split joins
     $\psi(K_2 \vee \overline{K_n}) = n + 1$ for $n \ge 1$
     (`doublyMetricDim_join_completeGraph_two_compl`).
3. **Complete classification of extremal $(n - 1)$-doubly-resolving graphs**:
   - For $n \ge 3$, $\psi(G) = \Delta(G) = n - 1$ implies $G \cong K_n$, $K_{1, n - 1}$, or
     $K_2 \vee \overline{K_{n - 2}}$ (`iso_of_doublyMetricDim_eq_maxDegree_eq_card_sub_one`).
   - For any connected graph $G$ of order $n \ge 3$, $\psi(G) = n - 1$ if and only if $G$ is
     isomorphic to $K_n$, $K_{1, n - 1}$, $K_{2, n - 2}$, or $K_2 \vee \overline{K_{n - 2}}$
     (`doublyMetricDim_eq_card_sub_one_iff`).
4. **Trees and unicyclic graphs**:
   - Every degree-$1$ vertex belongs to every doubly resolving set and doubly basis, giving
     $l(G) \le \psi(G)$ (`mem_of_isDoublyResolvingBasis_of_degree_eq_one`,
     `card_leaves_le_doublyMetricDim`), and the leaf set `(G.leaves : Set V)` is the unique doubly
     basis of any finite tree $T$ (`isDoublyResolvingBasis_iff_eq_leaves_of_isTree`).
   - Isometric cycle subgraph $C(G)$ and rooted branch-tree decomposition $T(x)$ of unicyclic
     graphs (`nonempty_uniqueCycleSubgraph_iso_cycleGraph`, `dist_uniqueCycleSubgraph`,
     `isTree_cycleBranchTree`), sufficient conditions for `(G.leaves : Set V)` and
     `(G.leaves : Set V) ∪ U` to doubly resolve $G$
     (`isDoublyResolvingBasis_leaves_of_isUnicyclic`, `isDoublyResolvingSet_leaves_union_degTwo`),
     the sharp parity bounds $l(G) \le \psi(G) \le l(G) + 1$ (odd $m$) and
     $l(G) \le \psi(G) \le l(G) + 2$ (even $m$) for non-cycle unicyclic graphs
     (`card_leaves_le_and_doublyMetricDim_le_of_isUnicyclic`), and $\psi(G) = l(G)$ when a doubly
     basis of $C(G)$ consists of vertices of degree at least $3$ in $G$
     (`doublyMetricDim_eq_card_leaves_of_isDoublyResolvingBasis`).

## Section-to-Module Mapping

| Paper Section / Result (`main.tex`) | Lean Module | Main Declarations (`Papers.arxiv_2106_03080`) |
|:--- |:--- |:--- |
| §1 & §4 Paper-Specific Carriers | [`Papers/arxiv_2106_03080/Defs.lean`](Papers/arxiv_2106_03080/Defs.lean) | `metricRepr`, `injective_metricRepr_iff_isMetricGenerator`, `cycleVerts`, `uniqueCycleSubgraph`, `cycleOrder`, `cycleBranchVerts`, `cycleBranchTree` |
| §1 Recalls, §2 Twins & Diameter Bound (`y(G)<n-1`, `y(Kn)=n-1`, `Y(Pn)=2`, `Y(Cn)`, `chek W doubly resolving`, `twins`, `Y(G)<n-d+1`) | [`Papers/arxiv_2106_03080/BoundsAndTwins.lean`](Papers/arxiv_2106_03080/BoundsAndTwins.lean) | `doublyMetricDim_le_card_sub_one`, `doublyMetricDim_completeGraph`, `doublyMetricDim_pathGraph_eq_two`, `doublyMetricDim_cycleGraph_eq`, `doublyResolves_self`, `isDoublyResolvingSet_iff_notMem`, `exists_shortest_isPath_mem_of_not_doublyResolves`, `mem_or_mem_of_areTwins_of_isDoublyResolvingSet`, `isDoublyResolvingSet_diff_singleton_union_of_areTwins`, `doublyMetricDim_le_card_sub_diam_add_one` |
| §1 & §2–3 Graph Families (`Y(Cn)`, `Y(K r,s)`, `Y(k2 v Ks bar`) | [`Papers/arxiv_2106_03080/Families.lean`](Papers/arxiv_2106_03080/Families.lean) | `dist_cycleGraph`, `exists_isDoublyResolvingBasis_mem_cycleGraph`, `doublyMetricDim_completeBipartiteGraph`, `doublyMetricDim_join_completeGraph_two_compl` |
| §3 Universal-Vertex Extremal Classification (`Delta=n-1=psi`) | [`Papers/arxiv_2106_03080/ExtremalUniversal.lean`](Papers/arxiv_2106_03080/ExtremalUniversal.lean) | `nonempty_iso_pathGraph_or_cycleGraph_of_maxDegree_le_two`, `iso_of_doublyMetricDim_eq_maxDegree_eq_card_sub_one`, `doublyMetricDim_and_maxDegree_eq_card_sub_one_iff` |
| §3 Full Extremal Order-$(n - 1)$ Classification (`CHR Y(G)=n-1`) | [`Papers/arxiv_2106_03080/ExtremalOrderSubOne.lean`](Papers/arxiv_2106_03080/ExtremalOrderSubOne.lean) | `doublyMetricDim_eq_card_sub_one_iff`, concrete positive and negative separation witnesses |
| §4 Trees & Unicyclic Cycle–Branch Structure (`bases in trees`, `leaves`) | [`Papers/arxiv_2106_03080/UnicyclicStructure.lean`](Papers/arxiv_2106_03080/UnicyclicStructure.lean) | `card_leaves_le_doublyMetricDim`, `isDoublyResolvingBasis_iff_eq_leaves_of_isTree`, `nonempty_uniqueCycleSubgraph_iso_cycleGraph`, `dist_uniqueCycleSubgraph`, `isTree_cycleBranchTree` |
| §4 Unicyclic Doubly Resolving Theorems (`leaves are doubly resolving set`, `L(v)uWis resolving`, `doubly of unicyclic`, `Y(G)=l(G) cor`) | [`Papers/arxiv_2106_03080/Unicyclic.lean`](Papers/arxiv_2106_03080/Unicyclic.lean) | `isDoublyResolvingBasis_leaves_of_isUnicyclic`, `isDoublyResolvingSet_leaves_union_degTwo`, `card_leaves_le_and_doublyMetricDim_le_of_isUnicyclic`, `doublyMetricDim_eq_card_leaves_of_isDoublyResolvingBasis` |
| Root umbrella module | [`Papers/arxiv_2106_03080.lean`](Papers/arxiv_2106_03080/) | Re-exports all modules above |

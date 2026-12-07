# Propagating Graceful Graphs and Trees (`arXiv:2105.01514v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Propagating Graceful Graphs and Trees*
- **Author(s)**: Keneth Adrian Dagal, Kristoffer Karan Hugo
- **Copyright**: Copyright © 2021 Keneth Adrian Dagal, Kristoffer Karan Hugo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01514 (`arXiv:2105.01514v1`); arXiv math.GM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, algorithms, remarks, and theorems of
*Propagating Graceful Graphs and Trees* (`arXiv:2105.01514v1`) on canonical `Mathlib`
`SimpleGraph` and `Matrix` types, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

Following the paper's convention (attributed to Bloom, 1979), a graceful labeling of a simple
graph $G$ with $m$ edges is an injective assignment of vertex labels in $\{1, \dots, m + 1\}$
whose induced absolute edge differences $\{|f(u) - f(v)| : \{u, v\} \in E(G)\}$ equal
$\{1, \dots, m\}$. All declarations live inside `namespace Papers.arxiv_2105_01514`.

## Formalization Notes

- **Algorithm 3.1, Step 3 (Bijective relabeling convention)**: In Step 3 of Algorithm 3.1, the source paper writes to relabel $v_{n+1}$ to $v_{n+2-i}$ and relabel all vertices $v_s$ with $s > n + 2 - i$ to $v_{s+1}$. For $i \ge 2$, leaving $s = n + 2 - i$ unshifted would collide with the newly relabeled vertex at $n + 2 - i$. To obtain a bijective relabeling onto $\{1, \dots, n + 1\}$, the formalization (`treeRelabelPerm` and `treeRelabelTarget` in `TreePropagation.lean`) shifts all existing vertices with $s \ge n + 2 - i$ (in $1$-based indexing) upward by $1$ via `Fin.succAbove`.
- **Algorithm 2.3, Steps 2–3 (Symmetric off-diagonal blocks)**: In Steps 2–3 of Algorithm 2.3, the source paper writes $B$ in both off-diagonal blocks before splitting into upper and lower triangular matrices $B_U$ and $B_L$. To preserve symmetry of the adjacency matrix $T(A_g)$ for an undirected simple graph, the formalization (`IsValidUpperBlock` and `multiVertexProp` in `VertexPropagation.lean`) enforces $B_L = B_U^T$, so specifying a single `1` on each nonzero diagonal of the $n \times n_e$ upper block $B_U$ uniquely determines the lower block $B_L$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 1: Graceful graphs and adjacency matrices | `Papers/arxiv_2105_01514/GracefulGraph.lean` | `edgeWeight`, `IsGracefulLabeling`, `IsGraceful`, `IsGracefullyLabeled`, `IsGracefulAdjMatrix` |
| Section 1, Theorem 1.1 (`|G_g(n)| = (n - 1)!`) | `Papers/arxiv_2105_01514/GracefulGraph.lean` | `graphOfDiagonalChoice`, `gracefullyLabeledGraphEquivChoice`, `card_gracefullyLabeledGraph`, `card_gracefulAdjMatrix` |
| Section 1, Theorem 1.2 (Adjacency matrix characterization) | `Papers/arxiv_2105_01514/GracefulGraph.lean` | `isGracefulAdjMatrix_adjMatrix_iff`, `gracefullyLabeledGraphEquivAdjMatrix` |
| Section 2, Algorithm 2.1 (Single-vertex propagation $T_i(A_g)$) | `Papers/arxiv_2105_01514/VertexPropagation.lean` | `singleVertexProp`, `singleVertexPropGraph`, `singleVertexPropGraph_adjMatrix` |
| Section 2, Theorem 2.2 & exhaustiveness of Algorithm 2.1 | `Papers/arxiv_2105_01514/VertexPropagation.lean` | `singleVertexProp_isGracefulAdjMatrix`, `singleVertexPropGraph_isGracefullyLabeled`, `singleVertexPropGraph_isGraceful`, `singleVertexContract`, `singleVertexPropEquiv`, `card_gracefulAdjMatrix_succ` |
| Section 2, Algorithm 2.3 (Multiple-vertex block propagation) | `Papers/arxiv_2105_01514/VertexPropagation.lean` | `IsValidUpperBlock`, `multiVertexProp`, `multiVertexPropGraph`, `multiVertexPropGraph_adjMatrix` |
| Section 2, Theorem 2.4 & Remark 2.5 | `Papers/arxiv_2105_01514/VertexPropagation.lean` | `multiVertexProp_isGracefulAdjMatrix`, `multiVertexPropGraph_isGracefullyLabeled`, `multiVertexPropGraph_isGraceful`, `multiVertexPropSubgraphEmb`, `multiVertexProp_not_exhaustive` |
| Section 3, Algorithm 3.1 (Tree propagation & relabeling) | `Papers/arxiv_2105_01514/TreePropagation.lean` | `treePropRawMatrix`, `treePropRawGraph`, `treeRelabelTarget`, `treeRelabelPerm`, `treePropGraph`, `treePropMatrix`, `treePropGraph_adjMatrix` |
| Section 3, Theorem 3.2 (Tree preservation, $n \le 4$ gracefulness, inductive generation from $K_1$) | `Papers/arxiv_2105_01514/TreePropagation.lean` | `treePropRawGraph_isTree`, `treePropGraph_isTree`, `isGraceful_of_isTree_le_three`, `isGraceful_of_isTree_four`, `treePropGraph_exhaustive`, `GeneratedByAlg31`, `treePropGraph_reachable_from_one` |
| Section 4, Concluding Remarks (counterexamples separating Algorithms 2.1 and 3.1) | `Papers/arxiv_2105_01514/ConcludingRemarks.lean` | `singleVertexPropGraph_not_always_isTree`, `treePropGraph_not_always_isGracefullyLabeled`, `exists_gracefullyLabeled_no_isolated_not_isTree` |

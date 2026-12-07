# Formalization of `arXiv:2108.07551`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical theory and algorithmic correctness results in
Hisao Tamaki, *A heuristic for listing almost-clique minimal separators of a graph*
(`arXiv:2108.07551v1`).

## Source & Attribution

- **Title**: *A heuristic for listing almost-clique minimal separators of a graph*
- **Author(s)**: Hisao Tamaki
- **Copyright**: Copyright © 2021 Hisao Tamaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07551 (`arXiv:2108.07551v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all 15 formal mathematical statements (11 propositions, 3 corollaries, and
1 theorem), the inline structural characterizations, the elimination-game triangulation of
Section 2.7, and the correctness of Algorithms 1 and 2 and the minimal-triangulation heuristic
$\mathcal{A}(H, G)$ from Sections 1 and 2 of `arXiv:2108.07551v1`. All proofs compile with zero
`sorry` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3 of
the paper reports empirical runtime and atom-size measurements of a Java implementation on PACE2017
and DIMACS benchmarks, which are experimental observations rather than mathematical theorems.

All definitions and proofs live inside `namespace Papers.arxiv_2108_07551` and reuse canonical
upstream graph-theory carriers and results from `Mathlib`, `TauCeti`, and `PaperLib`, including:

- `SimpleGraph.IsTreeDecomposition`, `SimpleGraph.treewidth`, `SimpleGraph.HasTreewidthLe`,
  `SimpleGraph.IsTreeDecomposition.exists_subset_bag_of_isClique`, and
  `SimpleGraph.IsMinor.treewidth_le` from `PaperLib.Combinatorics.GraphMinor.Treewidth`;
- `SimpleGraph.IsMinor`, `SimpleGraph.IsMinorModel`, `SimpleGraph.IsStepMinor`, and
  `SimpleGraph.isMinor_induce` from `PaperLib.Combinatorics.GraphMinor.Contraction`;
- `SimpleGraph.cliqueSum`, `SimpleGraph.IsChordal.cliqueSum`, and
  `SimpleGraph.treewidth_cliqueSum` from `PaperLib.Combinatorics.GraphMinor.CliqueSum`;
- `SimpleGraph.IsChordal`, `SimpleGraph.IsVertexSep`, `SimpleGraph.IsMinVertexSep`,
  `SimpleGraph.IsSimplicial`, `SimpleGraph.IsPerfectElimination`,
  `SimpleGraph.isChordal_iff_exists_isPerfectElimination`, `SimpleGraph.IsJunctionTree`,
  `SimpleGraph.cliqueUnionGraph`, `SimpleGraph.diamondGraph`, and `SimpleGraph.cycleGraph` from
  `PaperLib.Combinatorics.SimpleGraph.Chordal.*` and
  `TauCeti.Combinatorics.SimpleGraph.CycleGraph`.

## Module Structure

- `Papers/arxiv_2108_07551.lean`: root package re-exporting all submodules.
- `Papers/arxiv_2108_07551/Defs.lean`: clique-fill graphs, external neighborhoods, components,
  minimal separators, crossing, tree-decomposition sides, minimal triangulations, rooted minors,
  clique-separator decompositions, safe/minor-safe separators, almost-clique minimal separators,
  and the heuristic family $\mathcal{A}(H, G)$.
- `Papers/arxiv_2108_07551/TreeDecompositions.lean`: full-component characterization of minimal
  separators, symmetry of crossing, clique-bag and edge-separator propositions, treewidth minor
  monotonicity, and equivalence between rooted minor models and rooted deletion/contraction
  sequences.
- `Papers/arxiv_2108_07551/ChordalTriangulations.lean`: perfect-elimination characterization of
  chordal graphs, chordal clique trees (junction trees), fill-in triangulations, minimal
  triangulations, Parra–Scheffler characterization, non-crossing of $\mathcal{A}(H, G)$, and the
  elimination-game triangulation.
- `Papers/arxiv_2108_07551/CliqueSeparators.lean`: clique-separator treewidth formula,
  clique-minimal-separator corollary, and clique-separator decomposition theorem.
- `Papers/arxiv_2108_07551/SafeSeparators.lean`: Bodlaender–Koster minor-safe separator theorems,
  safe-separator treewidth decomposition, minor-safety and safety of almost-clique minimal
  separators, and existence of optimal tree-decompositions inducing any almost-clique minimal
  separator.
- `Papers/arxiv_2108_07551/Algorithms.lean`: preservation of non-crossing families under clique
  filling, correctness of Algorithms 1 and 2 and the minimal-triangulation heuristic, and
  unconditional non-degenerate witnesses on $C_4$ and the diamond graph.

## Paper-to-Lean Mapping

| Paper item (`arXiv:2108.07551v1`) | Lean declaration (`Papers.arxiv_2108_07551.*`) |
| --- | --- |
| Minimal separator $\iff \ge 2$ full components (Section 2.1) | `isMinimalSeparator_iff_exists_two_fullComponents` |
| Symmetry of crossing on minimal separators (Section 2.1) | `crosses_comm_of_isMinimalSeparator` |
| Proposition 1 (Section 2.2) | `prop_clique_bag` |
| Corollary 1 (Section 2.2) | `cor_tw_clique` |
| Proposition 2 (Edge-separator proposition, Section 2.2) | `prop_edge_separator` (and `counterexample_edge_separator_literal`) |
| Proposition 3 (Section 2.3) | `prop_simplicial` |
| Proposition 4 (Chordal clique-tree proposition, Section 2.3) | `prop_chordal_clique_tree_exists`, `prop_chordal_clique_tree_separators` (and `counterexample_duplicate_maximal_clique_bags`) |
| Treewidth via minimal triangulations (Section 2.3) | `treewidth_eq_sInf_minimalTriangulation` |
| Proposition 5 (Fill-in triangulation proposition, Section 2.3) | `prop_fill_isTriangulation` |
| Proposition 6 (Section 2.3) | `prop_chordal_noncrossing` |
| Proposition 7 (Section 2.3) | `prop_chordal_minimal` |
| Corollary 2 (Parra–Scheffler corollary, Section 2.3) | `cor_minimalTriangulation_maximal_noncrossing` |
| Proposition 8 (Minor treewidth monotonicity, Section 2.4) | `prop_minor_treewidth_le`, `prop_stepMinor_treewidth_le` |
| Rooted minor models $\iff$ rooted contraction sequences (Section 2.4) | `isRootedMinor_iff_isRootedStepMinor` |
| Proposition 9 (Section 2.5) | `prop_clique_sep` |
| Corollary 3 (Section 2.5) | `cor_clique_minsep` |
| Proposition 10 (Section 2.5) | `prop_clique_dec` |
| Safe-separator treewidth decomposition (Section 2.6) | `safe_separator_treewidth_decomp` |
| Theorem 1 (Section 2.6) | `thm_minor_safe_of_fullComponent`, `thm_minor_safe_of_minimal`, `thm_strongly_minor_safe` (and `counterexample_minor_safe_nonminimal`) |
| Proposition 11 (Section 2.6) | `prop_almost_clique_sep_strongly_minor_safe`, `prop_almost_clique_sep`, `cor_almost_clique_sep_safe` |
| Algorithm 1 (Sections 1 & 2.6) | `treewidth_fillCliques_noncrossing_almostCliqueMinSeps`, `algorithm1_correctness` |
| Heuristic $\mathcal{A}(H, G)$ (Section 1) | `triangAlmostCliqueMinSeps_noncrossing`, `treewidth_fillCliques_triangAlmostCliqueMinSeps` |
| Algorithm 2 (Section 1) | `isAlmostCliqueMinimalSeparator_iff_exists_cliqueMinimalSeparator_delete`, `greedyNonCrossing_maximal` |
| Elimination-game triangulation (Section 2.7) | `elimTriangulation_isPerfectElimination`, `elimTriangulation_isTriangulation`, `elimTriangulation_maximal_clique_eq` |
| Optimal tree-decomposition inducing an almost-clique minimal separator (Section 3.3) | `exists_optimal_td_inducing_almostCliqueMinSep` |
| Non-degenerate witnesses ($C_4$, diamond graph) | `witness_cycleGraph_four_almostClique_and_heuristic`, `witness_diamondGraph_cliqueSeparatorDecomp` |

## Formalization Notes

Three statements in `arXiv:2108.07551v1` require minor, standard clarifications when formalized
literally; in each case we prove both a concrete counterexample to the literal wording and the
exact repaired theorem (and all downstream results hold unconditionally):

1. **Proposition 2 — Edge-side vertex union (Section 2.2):**
   The text defines $V_{\mathcal{T}}(i, j) = \bigcup_{t \in V(T(i, j))} X_t \setminus X_i$
   ("with vertices in $X_i$ removed") and immediately states that $S_{ij} = X_i \cap X_j$ equals
   $V_{\mathcal{T}}(i, j) \cap V_{\mathcal{T}}(j, i)$. Removing $X_i$ from $V_{\mathcal{T}}(i, j)$
   (and $X_j$ from $V_{\mathcal{T}}(j, i)$) makes the intersection empty whenever
   $X_i \cap X_j \neq \emptyset$. `Papers.arxiv_2108_07551.counterexample_edge_separator_literal`
   exhibits this on the 3-vertex path $P_3$ with bags $\{0, 1\}$ and $\{1, 2\}$, while
   `Papers.arxiv_2108_07551.prop_edge_separator` proves the intended statement using the standard
   unsubtracted union $V_{\mathcal{T}}(i, j) = \bigcup_{t \in V(T(i, j))} X_t$.

2. **Proposition 4 — Distinctness of maximal-clique bags in chordal clique trees (Section 2.3):**
   The proposition states that for a chordal graph $G$, there exists a tree-decomposition whose
   bags are maximal cliques of $G$, and that for *every* such tree-decomposition the induced edge
   separators are precisely the minimal separators of $G$. Without requiring distinct bags
   (i.e. a clique tree / junction tree, `SimpleGraph.IsJunctionTree`), duplicating a maximal clique
   bag across an edge induces the entire clique as an edge intersection.
   `Papers.arxiv_2108_07551.counterexample_duplicate_maximal_clique_bags` demonstrates this on
   $K_2$ with two identical bags $\{0, 1\}$, where $K_2$ has no minimal separators.
   `Papers.arxiv_2108_07551.prop_chordal_clique_tree_exists` and
   `Papers.arxiv_2108_07551.prop_chordal_clique_tree_separators` establish both parts for every
   junction tree (`IsJunctionTree`) of a finite chordal graph.

3. **Theorem 1 — Minor-safe non-minimal separators (Section 2.6):**
   Section 2.6 defines a separator $S$ to be minor-safe if for every component $C$ of $S$, the graph
   $G \setminus C$ contains a clique-minor rooted on $N_G(C)$ (rather than rooted on $S$ as in
   Bodlaender–Koster), and states Theorem 1 without assuming $S$ is minimal or has a full
   component. Under the $N_G(C)$-rooted definition, a non-minimal separator can be vacuously
   minor-safe while increasing treewidth upon filling $K(S)$:
   `Papers.arxiv_2108_07551.counterexample_minor_safe_nonminimal` constructs the connected
   5-vertex star tree $K_{1,4}$ (treewidth $1$) with separator $S = \{0, 1, 2\}$, whose components
   $\{3\}$ and $\{4\}$ each have external neighborhood $\{0\}$ (trivially admitting a $K_1$-minor
   rooted on $\{0\}$), yet $\mathrm{tw}(G \cup K(S)) \ge 2 > 1 = \mathrm{tw}(G)$. We prove both
   sharp repairs:
   - `Papers.arxiv_2108_07551.thm_minor_safe_of_fullComponent` and
     `Papers.arxiv_2108_07551.thm_minor_safe_of_minimal` (for $N_G(C)$-rooted minor-safe
     separators having at least one full component, in particular all minimal separators);
   - `Papers.arxiv_2108_07551.thm_strongly_minor_safe` (for $S$-rooted minor-safe separators,
     matching Bodlaender–Koster).

   Every downstream result in the paper (Proposition 11, Algorithm 1, Algorithm 2, and the
   heuristic $\mathcal{A}(H, G)$) acts on minimal separators and proves $S$-rooted minor-safety
   (`prop_almost_clique_sep_strongly_minor_safe`), so all downstream theorems hold unconditionally.

In addition, for the informal elimination-game remark in Section 2.7 (which states that all maximal
cliques of the resulting triangulation $H$ appear among the open neighborhoods $N_{H_{i-1}}(v_i)$),
`Papers.arxiv_2108_07551.elimTriangulation_maximal_clique_eq` formalizes the intended closed
neighborhoods $\{v_i\} \cup N_{H_{i-1}}(v_i)$.

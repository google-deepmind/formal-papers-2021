# The rank of a signed graph in terms of girth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yong Lu and Qi Wu, *"The rank of a signed graph in terms of girth"* (`arXiv:2109.02830v1`).

## Source & Attribution

- **Title**: *The rank of a signed graph in terms of girth*
- **Author(s)**: Yong Lu, Qi Wu
- **Copyright**: Copyright © 2021 Yong Lu, Qi Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02830 (`arXiv:2109.02830v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and non-vacuity/counterexample witnesses in `Papers/arxiv_2109_02830/` are formalized inside `namespace Papers.arxiv_2109_02830`.

In Mathlib, `SimpleGraph.girth` evaluates to `0` on acyclic simple graphs; accordingly, theorems whose informal formulation presupposes a finite girth (`theorem_3_2`, `lemma_3_3`, `lemma_3_4`, `lemma_3_9`, `theorem_3_10`) carry the explicit non-acyclicity guard `¬ G.IsAcyclic` (while `lemma_3_8` derives `¬ G.IsAcyclic` from `G.girth % 4 = 2`).

## Formalization Notes

- **Isolated-vertex hypothesis in Lemma 2.5 (`The_rank_of_a_signed_graph_in_terms_of_girth.tex:159-162`, `arXiv:2109.02830v1`)**: The literal statement of Lemma 2.5 does not exclude isolated vertices, whereas every graph in Figure 2 has no isolated vertices (`figure2_hasNoIsolatedVertices`). The disjoint union $C_4^- \sqcup K_1$ (`lemma_2_5_isolated_counterexample` in `SmallRank.lean`) is bipartite, multiple-free, and has rank $4$ without being switching equivalent to any graph in Figure 2. The sharp characterization `lemma_2_5` holds under the standing non-isolated hypothesis `HasNoIsolatedVertices G`.
- **Isolated-vertex hypothesis in Lemma 2.6 (`The_rank_of_a_signed_graph_in_terms_of_girth.tex:167-169`, `arXiv:2109.02830v1`)**: Similarly, every graph in Figures 3–4 has no isolated vertices (`figure3And4_hasNoIsolatedVertices`), while a signed triangle with one pendant edge plus an isolated vertex (`lemma_2_6_isolated_counterexample` in `NonbipartiteRankFour.lean`) is non-bipartite, multiple-free, and has rank $4$. The sharp characterization `lemma_2_6` holds under `HasNoIsolatedVertices G`.
- **Connectedness and order hypotheses in Lemma 2.8 (`The_rank_of_a_signed_graph_in_terms_of_girth.tex:177-179`, `arXiv:2109.02830v1`, formalized as `lemma_2_9` / `lemma_2_9_int`)**: Under the standing convention allowing disconnected graphs, the disjoint union $2C_4$ of two balanced $4$-cycles (`lemma_2_9_disconnected_counterexample` in `NullityBound.lean`) has no isolated vertices, is not a cycle, and satisfies $p(G) = 0$, $c(G) = 2$, and $\eta(G, \sigma) = 4 > p(G) + 2c(G) - 1 = 3$ (and the single-vertex graph $K_1$ satisfies $\eta(K_1, \sigma) = 1 > -1$, `lemma_2_9_single_vertex_counterexample`). The sharp inequalities `lemma_2_9` and `lemma_2_9_int` hold under `G.Connected` and `2 ≤ Fintype.card V`.

## Module Map

- [`Papers/arxiv_2109_02830.lean`](Papers/arxiv_2109_02830/) — Root re-export module.
- [`Defs.lean`](Papers/arxiv_2109_02830/Defs.lean) — Signed adjacency matrices, signed rank and nullity, walk signs, balance, switching equivalence, multiple vertices, and reduced subgraphs.
- [`GraphFamilies.lean`](Papers/arxiv_2109_02830/GraphFamilies.lean) — Path, cycle, complete bipartite, signed complete tripartite, canonical unicyclic ($F_1$, $F_2$), cycle-star join, bicyclic $\theta(p, l, q)$, and tricyclic $T_1$ graph families.
- [`RankFourCatalog.lean`](Papers/arxiv_2109_02830/RankFourCatalog.lean) — Explicit specifications of the $7$ reduced bipartite signed graphs in Figure 2 and the $37$ reduced non-bipartite signed graphs in Figures 3–4.
- [`PathCyclePendant.lean`](Papers/arxiv_2109_02830/PathCyclePendant.lean) — Lemmas 2.1, 2.2 (`lemma_2_2_a`, `lemma_2_2_b`, and bundled `lemma_2_2`), 2.3, 2.7 (`lemma_2_8`), and 2.9 (`lemma_2_7`), multiple-vertex reduction, and disconnected component rank additivity.
- [`SmallRank.lean`](Papers/arxiv_2109_02830/SmallRank.lean) — Lemmas 2.4 and 2.5, full verification of Figure 2, and `lemma_2_5_isolated_counterexample`.
- [`NonbipartiteRankFour.lean`](Papers/arxiv_2109_02830/NonbipartiteRankFour.lean) — Lemma 2.6, full verification of Figures 3–4, girth-$3$ bound for non-bipartite rank-$4$ graphs, and `lemma_2_6_isolated_counterexample`.
- [`SpecialGraphs.lean`](Papers/arxiv_2109_02830/SpecialGraphs.lean) — Lemmas 3.5 and 3.6: nonsingularity of even $\theta$-graphs and rank-girth characterizations of $\theta(5, 3, 5)$, $\theta(5, 5, 5)$, and $T_1$.
- [`NullityBound.lean`](Papers/arxiv_2109_02830/NullityBound.lean) — Lemma 2.8 (`lemma_2_9`, `lemma_2_9_int`: `signedNullity ≤ p(G) + 2c(G) - 1` for connected graphs of order $\ge 2$ not equal to a cycle) and counterexamples `lemma_2_9_disconnected_counterexample`, `lemma_2_9_single_vertex_counterexample`.
- [`CanonicalUnicyclic.lean`](Papers/arxiv_2109_02830/CanonicalUnicyclic.lean) — Girth and cycle-isomorphism API for `attachPendants`, and Lemma 3.7 ($F_1$ and $F_2$ with odd gaps).
- [`LowerBound.lean`](Papers/arxiv_2109_02830/LowerBound.lean) — Lemma 3.1, Theorem 3.2 ($r(G, \sigma) \ge g - 2$ and equality characterization with `theorem_3_2_branch_witnesses`), Lemma 3.3, and Lemma 3.4 (odd girth equality).
- [`EvenGirthStructure.lean`](Papers/arxiv_2109_02830/EvenGirthStructure.lean) — Distance-layer decomposition relative to a shortest cycle of even girth $g \ge 6$ and analysis of $|U_2| = 0$ and $|U_2| \ge 2$.
- [`EvenGirthSingleton.lean`](Papers/arxiv_2109_02830/EvenGirthSingleton.lean) — Analysis of $|U_2| = 1$ (including $\theta(4, 4, 5)$ rank exclusion) and `even_girth_structure_case`.
- [`MainTheorem.lean`](Papers/arxiv_2109_02830/MainTheorem.lean) — Lemmas 3.8 and 3.9, Theorem 3.10 (8-branch characterization of $r(G, \sigma) = g$), and concrete joint non-vacuity witnesses (`theorem_3_10_branch_witnesses`).

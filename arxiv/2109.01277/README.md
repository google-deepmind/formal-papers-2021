# Erdős–Gyárfás Conjecture for $P_8$-Free Graphs (`arXiv:2109.01277`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuping Gao and Songling Shan, *"Erdős–Gyárfás Conjecture for $P_8$-free graphs"* (`arXiv:2109.01277`).

## Source & Attribution

* **Title**: Erdős–Gyárfás Conjecture for $P_8$-free graphs
* **Authors / Creators**: Yuping Gao, Songling Shan
* **Source**: `arXiv:2109.01277v1` ([https://arxiv.org/abs/2109.01277](https://arxiv.org/abs/2109.01277)), staged source publication date `2021-09-02`
* **Copyright**: Copyright © 2021 Yuping Gao and Songling Shan (retained under CC BY 4.0; no separate copyright notice was embedded in the LaTeX source)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The source preprint is licensed without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2109_01277.lean`, `Papers/arxiv_2109_01277/*.lean`, and `README.md`) is an AI-generated formalization adapted from the source preprint, translating and formalizing the mathematical definitions, lemmas, theorems, and proofs into Lean 4 (formalization code licensed under Apache-2.0).
* **Non-Endorsement**: No endorsement of this adapted formalization by Yuping Gao or Songling Shan is implied.

## Mathematical Scope

This formalization covers **all** formalizable statements and proofs in Sections 1–3 of `cycle.tex` (stopping at `\end{document}` and excluding commented-out draft remarks). All results are proved unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

Following the finite-graph conventions of the paper (in which $\delta(G)$, $\Delta(G)$, $|V(D)|$, $|S|$, and $c(G - S)$ are finite natural numbers and Lemma 3.1 holds strictly for finite graphs), every graph theorem is stated on Mathlib's `SimpleGraph V` with `[Fintype V]` and `[DecidableRel G.Adj]` (required by `SimpleGraph.minDegree`).

## Section-to-Module Mapping

* **Umbrella module** (`Papers/arxiv_2109_01277.lean`): re-exports the five submodules below.
* **Graph tools** (`Papers/arxiv_2109_01277/GraphTools.lean`):
  * Minimum-degree extraction outside a vertex finset (`Papers.arxiv_2109_01277.nonempty_of_one_le_minDegree`, `Papers.arxiv_2109_01277.three_le_degree_of_three_le_minDegree`, `Papers.arxiv_2109_01277.exists_adj_notMem_of_filter_le`, `Papers.arxiv_2109_01277.exists_two_adj_notMem_of_filter_le`).
  * Cycle containment and chord-splitting bridges (`Papers.arxiv_2109_01277.isContained_cycleGraph_of_list`, `Papers.arxiv_2109_01277.isContained_cycleGraph_{four,five,six,eight}_of_adj`, `Papers.arxiv_2109_01277.isContained_cycleGraph_four_of_isNClique`, `Papers.arxiv_2109_01277.not_isContained_cycleGraph_five_of_not_four_of_not_hasInducedCycle`, `Papers.arxiv_2109_01277.not_isContained_cycleGraph_six_of_not_four_of_not_five_of_not_hasInducedCycle`).
  * Induced path embeddings, shortest paths to a target set, $P_3$ extraction in non-complete connected graphs, and the $k \le 7$ bound (`Papers.arxiv_2109_01277.hasInducedCycle_le_seven_of_isInducedSubgraphFree_pathGraph_eight`).
  * Connected-component reductions for `3 ≤ G.minDegree`, `IsInducedSubgraphFree`, and `⊑`.
* **Non-vacuity and sharpness witnesses** (`Papers/arxiv_2109_01277/Witnesses.lean`):
  * $K_{3,3}$ (`completeBipartiteGraph (Fin 3) (Fin 3)`): non-complete, `minDegree = 3`, $P_5$-free, contains $C_4$.
  * Petersen graph (`SimpleGraph.petersenGraph`): `minDegree = 3`, $C_4$-free, $P_8$-free, not $P_5$-free, contains $C_8$.
  * $C_5$ (`SimpleGraph.cycleGraph 5`): `minDegree = 2`, $P_5$-free and $P_8$-free, contains neither $C_4$ nor $C_8$.
* **Section 2 — $P_5$-free theorem** (`Papers/arxiv_2109_01277/P5Free.lean`):
  * Cut-sets, minimum cut-sets, and complete neighborhood components (`Papers.arxiv_2109_01277.IsCutSet`, `Papers.arxiv_2109_01277.IsMinCutSet`, `Papers.arxiv_2109_01277.IsCNC`).
  * **Claim 2.1(i)–(viii)**, including $\kappa(G) \ge 2$ (`Papers.arxiv_2109_01277.isVertexConnected_two_of_p5Free`, `Papers.arxiv_2109_01277.two_le_vertexConnectivity_of_p5Free`), and **Claim 2.2**: `Papers.arxiv_2109_01277.natCard_components_eq_two_of_isMinCutSet`.
  * **Theorem 1.1**: `Papers.arxiv_2109_01277.isContained_cycleGraph_four_of_isInducedSubgraphFree_pathGraph_five`.
* **Section 3 (Part 1) — Lemma 3.1 and $C_5$ exclusion** (`Papers/arxiv_2109_01277/P8FreeCycleFive.lean`):
  * **Lemma 3.1**: `Papers.arxiv_2109_01277.exists_hasInducedCycle_five_le_of_not_isContained_cycleGraph_four` (proved via Dirac's chordal simplicial-vertex theorem).
  * **Claim 3.2**: `Papers.arxiv_2109_01277.not_exists_common_neighbor_consec_cycleGraph_five` (via `Papers.arxiv_2109_01277.cycleGraphShift`).
  * **Claim 3.3**: `Papers.arxiv_2109_01277.not_hasInducedCycle_five_of_isInducedSubgraphFree_pathGraph_eight`.
* **Section 3 (Part 2) — $C_6$/$C_7$ exclusion and Theorem 1.2** (`Papers/arxiv_2109_01277/P8Free.lean`):
  * **Claim 3.4**: `Papers.arxiv_2109_01277.not_exists_common_neighbor_consec_cycleGraph_six`, `Papers.arxiv_2109_01277.not_hasInducedCycle_six_of_isInducedSubgraphFree_pathGraph_eight`, and `Papers.arxiv_2109_01277.eq_seven_of_hasInducedCycle_of_five_le`.
  * **Final case ($k = 7$)**: `Papers.arxiv_2109_01277.not_hasInducedCycle_seven_of_isInducedSubgraphFree_pathGraph_eight`.
  * **Theorem 1.2**: `Papers.arxiv_2109_01277.isContained_cycleGraph_four_or_eight_of_isInducedSubgraphFree_pathGraph_eight` and `Papers.arxiv_2109_01277.exists_two_pow_cycleGraph_isContained_of_isInducedSubgraphFree_pathGraph_eight`.

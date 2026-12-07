# On the Representation Number of Bipartite Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Khyodeno Mozhui and K. V. Krishna, *"On the Representation Number of Bipartite Graphs"* (`arXiv:2109.03458v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Formalization Notes

The notes below record four statement and boundary discrepancies identified in the compiled LaTeX source (`main.tex`) of Khyodeno Mozhui and K. V. Krishna, *"On the Representation Number of Bipartite Graphs"* (`arXiv:2109.03458v1`), together with compiling Lean 4 counterexamples in [`Counterexamples.lean`](Papers/arxiv_2109_03458/Counterexamples.lean) and the sharp amended statements proved in [`Algorithm.lean`](Papers/arxiv_2109_03458/Algorithm.lean) and [`UpperBounds.lean`](Papers/arxiv_2109_03458/UpperBounds.lean).

---

### 1. Isolated-Vertex Insertion for $k = 1$ (Section 3, Remark 3)

- **Source location (`arXiv:2109.03458v1`)**: `main.tex`, Section 3, Remark 3 (lines 109–117).
- **Statement in source**: For any graph $G = (V, E)$ with $|V| \ge 3$ and isolated vertices $a_1, \dots, a_t$, letting $H = G[V \setminus \{a_1, \dots, a_t\}]$, the remark states that if $w_1 w_2 \cdots w_k$ represents $H$ permutationally then $G$ is permutationally $k$-representable, and for odd $k$ exhibits $w = w_1 u r(u) w_2 \cdots w_k u$ where $u = a_1 \cdots a_t$.
- **Note**: When $k = 1$ (which is odd) and the set of isolated vertices is nonempty, $H$ must be a complete graph ($\mathcal{R}^p(H) = 1$), whereas $G$ is non-complete and therefore satisfies $\mathcal{R}^p(G) = 2 \ne 1$. In addition, for $k = 1$ the formula $w = w_1 u$ contains only a single copy of each isolated vertex, so every vertex of $H$ alternates with every isolated vertex in $w_1 u$.
- **Lean counterexample (`Counterexamples.lean`)**:
  - `isolatedCounterexampleGraph : SimpleGraph (Fin 3)` ($K_2 \sqcup K_1$, single edge `0 ~ 1` and isolated vertex `2`, satisfying `|V| = 3 ≥ 3`).
  - `isolatedCounterexampleGraph_induce_permRepNum` proves $\mathcal{R}^p(H) = 1$ for $H = G[\{0, 1\}] \cong K_2$.
  - `isolatedCounterexample_not_wordRepresents` and `isolatedCounterexample_not_wordRepresents_insertIsolatedPerms` prove that $w = w_1 u = [0, 1, 2]$ does not represent $G$ (since `0` and `2` alternate in `[0, 1, 2]` while `¬ G.Adj 0 2`).
  - `isolatedCounterexampleGraph_not_isPermKRepresentable_one` and `isolatedCounterexampleGraph_permRepNum` prove $\neg G.\mathrm{IsPermKRepresentable}\ 1$ and $\mathcal{R}^p(G) = 2 \ne \mathcal{R}^p(H)$.
- **Amended statement (`Algorithm.lean`, `UpperBounds.lean`)**: `insertIsolatedPerms_represents` and `isPermKRepresentable_of_induce_compl_isolated` assume `2 ≤ k`, under which inserting $u$ and $u^{\mathrm{rev}}$ into the first two permutations cancels all alternations involving isolated vertices and preserves permutation $k$-representability for all $k \ge 2$. In `UpperBounds.lean`, `induce_compl_isPermKRepresentable`, `isPermKRepresentable_iff_induce_compl_isolated`, `isPermRepresentable_iff_induce_compl_isolated`, `permRepNum_eq_permRepNum_induce_compl_isolated`, and `permRepNum_eq_permRepNum_induce_compl_isolated_of_ne_top` formalize the converse deletion direction and the equality $\mathcal{R}^p(G) = \mathcal{R}^p(H)$ whenever $\mathcal{R}^p(H) \ge 2$.

---

### 2. Arbitrary Ordering in Step 5(b)–(c) of the Relabeling Algorithm (Section 3.1–3.2, Theorem 1)

- **Source location (`arXiv:2109.03458v1`)**: `main.tex`, Section 3.1, Step 5(b)–(c) (lines 144–157) and Section 3.2, Theorem 1 (lines 295–329).
- **Statement in source**: Step 5(b) relabels $A_i = A \setminus N(c_i)$ arbitrarily for $i = 1, \dots, m$, and Step 5(c) relabels the remaining set $A = V_2 \cap N(c_1) \cap \cdots \cap N(c_m)$ arbitrarily as $c_{m'+1}, \dots, c_{m+n}$. Theorem 1 states that the resulting word $w = w_1 \cdots w_m w_{m+1}$ permutationally represents $G$.
- **Note**: In $w_1$, the vertices of $V_2 \cap N(c_1) = \{c_{m+k_1+1}, \dots, c_{m+n}\}$ appear in *increasing* index order, whereas in every $w_r$ ($2 \le r \le m$) the subsets $V_2 \setminus N(c_r)$ and $N(c_r)$ appear in *decreasing* index order (`Dec`). If Step 5 assigns a smaller index $q$ to a vertex $b = c_q \in N(c_1)$ whose only neighbor in $V_1$ is $c_1$ and a larger index $p > q$ to a vertex $a = c_p \in N(c_1)$ that has a neighbor $c_r$ ($r \ge 2$), then $c_q$ precedes $c_p$ in $w_1$ and also precedes $c_p$ in $w_r$ (since $c_q \in V_2 \setminus N(c_r)$ appears before $c_r$ while $c_p \in N(c_r)$ appears after $c_r$). In Case 3 of the proof of Theorem 1 (lines 321–326), the unique neighbor $c \in N(b)$ is $c = c_1$, for which $N(c_1)$ is not ordered by `Dec` in $w_1$. Consequently, the non-adjacent vertices $a, b \in V_2$ alternate in $w$.
- **Lean counterexample (`Counterexamples.lean`)**:
  - `pathFiveGraph : SimpleGraph (Fin 2 ⊕ Fin 3)` is the five-vertex path $P_5$ (`inr 0 - inl 1 - inr 1 - inl 0 - inr 2`), satisfying bipartiteness (`pathFiveGraph_isBipartiteWith`), $|V_1| = 2 \le 3 = |V_2|$ (`pathFiveV₁_card_le_pathFiveV₂_card`), and no isolated vertices (`pathFiveGraph_not_isIsolated`).
  - Starting from $c_1 = \mathrm{inl}\,0$ (`pathFiveBadEquiv`), every intermediate set $A_1 = \{\mathrm{inr}\,0\}$, $A_2 = \{\mathrm{inr}\,2\}$, and $A = \{\mathrm{inr}\,1\}$ is a singleton (`pathFive_sdiff_neighbor_inl_zero`, `pathFive_sdiff_neighbor_inl_one`, `pathFive_remaining_singleton`), uniquely producing $c_3 = \mathrm{inr}\,0$, $c_4 = \mathrm{inr}\,2$, $c_5 = \mathrm{inr}\,1$ and the two-permutation word `pathFiveBadWord` ($w_1 w_2$ of length $10$).
  - `pathFiveGraph_not_adj_inr_one_inr_two`, `pathFiveBadWord_alternatesIn_inr_one_inr_two`, and `pathFiveGraph_not_wordRepresents_badWord` prove that $\mathrm{inr}\,1$ and $\mathrm{inr}\,2$ are non-adjacent in $P_5$ yet alternate in `pathFiveBadWord`.
- **Amended statement (`Algorithm.lean`)**: Ordering $V_2 \cap N(c_1)$ by non-increasing degree (`relabelBipartiteEquiv`) ensures that whenever $c_q \in N(c_1)$ has sole neighbor $c_1$ (degree $1$) and $c_p \in N(c_1)$ has an additional neighbor $c_r$ (degree $\ge 2$), we have $p < q$. `stepSixPerms_represents` establishes correctness under this exact private-leaf separation condition on $N(c_1)$, and `relabelingWord_represents` proves that the degree-ordered relabeling algorithm represents every finite bipartite graph without isolated vertices (verified on $P_5$ by `pathFiveGraph_relabelingWord_represents`).

---

### 3. Upper Bounds for $m = 1$ (Section 3.3, Corollary 1 and Corollary 2)

- **Source location (`arXiv:2109.03458v1`)**: `main.tex`, Section 3.3, Corollary 1 (lines 338–340) and Corollary 2 (lines 344–346), under the standing assumption $m = |V_1| \le |V_2|$ with no isolated vertices (line 120).
- **Statement in source**: Corollary 1 states $\mathcal{R}^p(G) \le m$ and $\mathcal{R}(G) \le m$, and Corollary 2 states $\dim(P) \le m$ for a poset $P$ corresponding to $G$.
- **Note**: When $m = 1$ and $n = |V_2| \ge 2$, the unique bipartite graph without isolated vertices is the star $K_{1, n}$, which is complete bipartite ($N(a_1) = V_2$). Step 2 of the relabeling algorithm uses $2$ permutations rather than $1$, and because $K_{1, n}$ is not a complete graph ($n \ge 2$), $\mathcal{R}(K_{1, n}) = \mathcal{R}^p(K_{1, n}) = 2 > 1 = m$. Likewise, the corresponding star poset $P$ has $n \ge 2$ incomparable elements and therefore $\dim(P) = 2 > 1 = m$.
- **Lean counterexample (`Counterexamples.lean`)**:
  - `starGraph : SimpleGraph (Fin 1 ⊕ Fin 2)` ($K_{1, 2}$) satisfies bipartiteness (`starGraph_isBipartiteWith`), $|V_1| = 1 \le 2 = |V_2|$ (`starV₁_card_le_starV₂_card`), and no isolated vertices (`starGraph_not_isIsolated`).
  - `starGraph_permRepNum`, `starGraph_repNum`, `starGraph_permRepNum_violates_ub`, and `starGraph_repNum_violates_ub` prove $\mathcal{R}^p(K_{1, 2}) = 2 > 1$ and $\mathcal{R}(K_{1, 2}) = 2 > 1$.
  - `starPoset` has comparability graph `starGraph` (`comparabilityGraph_starPoset`) and order dimension $\dim(\mathrm{starPoset}) = 2 > 1$ (`posetDim_starPoset`, `starPoset_dim_violates_ub`).
- **Amended statement (`UpperBounds.lean`)**: `bipartite_permRepNum_le_max`, `bipartite_repNum_le_max`, and `bipartite_posetDim_le_max` prove $\mathcal{R}(G) \le \mathcal{R}^p(G) \le \max(|V_1|, 2)$ and $\dim(P) \le \max(|V_1|, 2)$ for all finite bipartite graphs (including graphs with isolated vertices), and `bipartite_permRepNum_le`, `bipartite_repNum_le`, and `bipartite_posetDim_le` prove $\mathcal{R}(G) \le \mathcal{R}^p(G) \le |V_1|$ and $\dim(P) \le |V_1|$ whenever $2 \le |V_1|$.

---

### 4. Universal-Vertex Upper Bound for $k = m$ (Section 3.3, Corollary 3)

- **Source location (`arXiv:2109.03458v1`)**: `main.tex`, Section 3.3, Corollary 3 (lines 351–353).
- **Statement in source**: Letting $\{a_{i_1}, \dots, a_{i_k}\} \subseteq V_1$ be the set of vertices adjacent to all vertices of $V_2$ in a bipartite graph $G$, Corollary 3 states $\mathcal{R}^p(G) \le m - k + 1$.
- **Note**: When $k = m$ (every vertex of $V_1$ is adjacent to all of $V_2$, so $G = K_{m, n}$ is complete bipartite), the formula $m - k + 1$ evaluates to $1$. However, for any $m, n \ge 1$ with $m + n \ge 3$ (for example $m = n = 2$), $K_{m, n}$ is not a complete graph and therefore $\mathcal{R}^p(K_{m, n}) = 2 > 1 = m - k + 1$ (Step 2 of the algorithm produces $2$ permutations rather than $1$).
- **Lean counterexample (`Counterexamples.lean`)**:
  - `kTwoTwoGraph : SimpleGraph (Fin 2 ⊕ Fin 2)` ($K_{2, 2}$) satisfies bipartiteness (`kTwoTwoGraph_isBipartiteWith`), $|V_1| = 2 \le 2 = |V_2|$ (`kTwoTwoV₁_card_le_kTwoTwoV₂_card`), and no isolated vertices (`kTwoTwoGraph_not_isIsolated`).
  - `kTwoTwoGraph_universal_card` and `kTwoTwoGraph_claimed_bound_eq_one` prove $k = 2 = m$ and $m - k + 1 = 1$, while `kTwoTwoGraph_permRepNum` and `kTwoTwoGraph_violates_universal_bound` prove $\mathcal{R}^p(K_{2, 2}) = 2 > 1$.
- **Amended statement (`UpperBounds.lean`)**: `bipartite_permRepNum_le_sub_add_of_not_isolated` proves $\mathcal{R}^p(G) \le |V_1| - k + 1$ when $G$ has no isolated vertices and $k < |V_1|$, and `bipartite_permRepNum_le_max_sub_add` proves the unconditional bound $\mathcal{R}^p(G) \le \max(|V_1| - k + 1, 2)$ for all finite bipartite graphs.

## Source & Attribution

- **Title**: *On the Representation Number of Bipartite Graphs*
- **Author(s)**: Khyodeno Mozhui, K. V. Krishna
- **Copyright**: Copyright © 2021 Khyodeno Mozhui, K. V. Krishna (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03458 (`arXiv:2109.03458v1`); arXiv cs.DM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, algorithmic constructions, worked examples, complexity claims, and theorems of `arXiv:2109.03458v1` (`main.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without additional axioms:

- **Word-representability, comparability graphs, order dimension, and crown graphs**:
  General definitions and background results from Section 2 of the paper are formalized as reusable theory in `PaperLib.Combinatorics.WordRepresentable.Basic` and `PaperLib.Combinatorics.WordRepresentable.Comparability`.
- **Relabeling algorithm and correctness (`Section 3.1`–`3.2`)**:
  Formalized in `Papers.arxiv_2109_03458.Algorithm`. Because arbitrary ordering in Step 5(b)–(c) of `arXiv:2109.03458v1` can place a private leaf of $c_1$ ahead of a higher-degree neighbor of $c_1$ (breaking Case 3 of Theorem 1 on the five-vertex path $P_5$), `relabelBipartiteEquiv` refines Step 5(c) by ordering $V_2 \cap N(c_1)$ in non-increasing order of degree. We prove both that `relabelingWord` always represents the input bipartite graph and that `stepSixPerms` succeeds under the exact private-leaf separation condition on $N(c_1)$.
- **Computable $O(mn)$ degree-bucket algorithm (`Abstract`, `Section 1`, `Section 3.1 Remark 4`, `Section 4`)**:
  Formalized in `Papers.arxiv_2109_03458.ComputableAlgorithm` and `Papers.arxiv_2109_03458.Complexity`. Replacing `Finset.toList`, `Classical.choose`, and $O(n \log n)$ `List.mergeSort`, `fastRelabelingPerms` / `computableRelabelingPerms` uses explicit `List.find?` search and $O(mn)$ degree-bucket scanning (`BipartiteGraphInput`, `fastNbrs`), proved equivalent to `stepSixPerms` (`computableRelabelingWord_represents`, `computableRelabelingPerms_isPermKRepresentable`). `fastRelabelingExec` proves an exact $O(mn)$ `Cslib.CostIsBigO` bound (`relabelingCost_isBigO_mul` under $1 \le m \le n$) and `computableInPolyTime_fastRelabelingPerms` / `computableInPolyTime_fastRelabelingWord` certify deterministic multi-tape Turing-machine polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`).
- **Worked example, Remark 3 equality, and upper bounds (`Example 1`, `Section 3 Remark 3`, `Section 3.3`)**:
  Formalized in `Papers.arxiv_2109_03458.UpperBounds`, covering the isolated-vertex deletion and representation-number equality theorems (`induce_compl_isPermKRepresentable`, `permRepNum_eq_permRepNum_induce_compl_isolated`), the 9-vertex example in Figures 1 and 2, the general upper bounds $\mathcal{R}(G) \le \mathcal{R}^p(G) \le \max(|V_1|, 2)$ (and $\le |V_1|$ whenever $|V_1| \ge 2$), tightness via crown graphs $\mathcal{R}^p(H_{m, m}) = m$ for $m \ge 2$, the Dushnik–Miller poset dimension bound $\dim(P) \le \max(|V_1|, 2)$ (and $\le |V_1|$ for $|V_1| \ge 2$), and the universal-vertex bound $\mathcal{R}^p(G) \le |V_1| - k + 1$ for $k < |V_1|$ (and $\le \max(|V_1| - k + 1, 2)$ unconditionally).
- **Counterexamples (`Papers.arxiv_2109_03458.Counterexamples`, `## Formalization Notes`)**:
  Explicit Lean counterexamples on canonical graphs and posets ($K_2 \sqcup K_1$, $P_5$, $K_{1, 2}$, and $K_{2, 2}$) document the four boundary and ordering discrepancies in `arXiv:2109.03458v1`.

## Section-to-Module Mapping

| Source Location (`arXiv:2109.03458v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2, Definition 1, Remarks 1–2 (words, alternation, $\mathcal{R}(G)$, $\mathcal{R}^p(G)$) | `PaperLib.Combinatorics.WordRepresentable.Basic` | `List.AlternatesIn`, `List.IsKUniform`, `List.IsPermWord`, `SimpleGraph.WordRepresents`, `SimpleGraph.repNum`, `SimpleGraph.permRepNum`, `SimpleGraph.IsPermRepresentable.repNum_le_permRepNum` |
| Section 2, comparability graphs, Hasse diagrams, poset dimension, crown graphs | `PaperLib.Combinatorics.WordRepresentable.Comparability` | `Order.posetDim_le_imp_isPermKRepresentable`, `SimpleGraph.isPermRepresentable_iff_isComparabilityGraph`, `SimpleGraph.isBipartite_iff_exists_transitiveOrientation_iso_hasse`, `SimpleGraph.permRepNum_crownGraph` |
| Section 3, Remark 3 (isolated vertices: insertion, deletion & equality) | `Papers.arxiv_2109_03458.Algorithm`, `Papers.arxiv_2109_03458.UpperBounds` | `insertIsolatedPerms`, `insertIsolatedPerms_represents`, `isPermKRepresentable_of_induce_compl_isolated`, `induce_compl_isPermKRepresentable`, `isPermKRepresentable_iff_induce_compl_isolated`, `isPermRepresentable_iff_induce_compl_isolated`, `permRepNum_induce_compl_le`, `permRepNum_le_max_induce_compl_isolated`, `permRepNum_eq_permRepNum_induce_compl_isolated`, `permRepNum_eq_permRepNum_induce_compl_isolated_of_ne_top` |
| Section 3.1, Steps 1–7 & Section 3.2, Theorem 1 (relabeling algorithm & correctness) | `Papers.arxiv_2109_03458.Algorithm` | `completeBipartitePerms`, `stepSixPerms`, `stepSixPerms_represents`, `stepSixPerms_represents_of_degree_antitone`, `relabelBipartiteEquiv`, `relabelingPerms`, `relabelingWord`, `relabelingWord_represents` |
| Abstract, Section 1, Section 3.1 Remark 4 & Section 4 (computable $O(mn)$ degree-bucket algorithm) | `Papers.arxiv_2109_03458.ComputableAlgorithm` | `BipartiteGraphInput`, `BipartiteGraphInput.ofSimpleGraph`, `BipartiteGraphInput.toSimpleGraph_ofSimpleGraph`, `encodeBipartiteInput`, `fastRelabelingPerms`, `fastRelabelingWord`, `computableRelabelingPerms`, `computableRelabelingWord`, `computableRelabelingPerms_isPermWord`, `computableRelabelingWord_represents`, `computableRelabelingPerms_isPermKRepresentable`, `computableRelabelingPerms_length_le_max`, `computableRelabelingPerms_length_le`, `fastRelabelingPerms_length_le_max_sub_add` |
| Abstract, Section 1, Section 3.1 Remark 4 & Section 4 ($O(mn)$ cost bound & TM polynomial time) | `Papers.arxiv_2109_03458.Complexity` | `fastRelabelingExec`, `relabelingCost`, `fastRelabelingExec_fst`, `relabelingCost_le`, `relabelingCost_le_mul`, `relabelingCost_isBigO`, `relabelingCost_isBigO_mul`, `computableInPolyTime_fastRelabelingPerms`, `computableInPolyTime_fastRelabelingWord` |
| Section 3.1, Example 1 (Figures 1–2) | `Papers.arxiv_2109_03458.UpperBounds` | `exampleOneGraph`, `exampleOneRelabeledGraph`, `exampleOneEquiv`, `exampleOneIso`, `exampleOneWord`, `exampleOneWord_represents`, `exampleOneGraph_permRepNum_le_three` |
| Section 3.3, Corollary 1 & crown-graph tightness | `Papers.arxiv_2109_03458.UpperBounds` | `bipartite_isPermKRepresentable_max`, `bipartite_permRepNum_le_max`, `bipartite_repNum_le_max`, `bipartite_permRepNum_le`, `bipartite_repNum_le`, `bipartite_permRepNum_tight_crownGraph` |
| Section 3.3, Corollary 2 (poset dimension bound) | `Papers.arxiv_2109_03458.UpperBounds` | `bipartite_posetDim_le_max`, `bipartite_posetDim_le`, `bipartite_posetDim_le_min_of_card_le` |
| Section 3.3, Corollary 3 (universal vertices bound) | `Papers.arxiv_2109_03458.UpperBounds` | `bipartite_permRepNum_le_sub_add_of_not_isolated`, `bipartite_permRepNum_le_max_sub_add`, `bipartite_repNum_le_max_sub_add` |
| Boundary & ordering counterexamples (Remark 3, Step 5, Corollaries 1–3) | `Papers.arxiv_2109_03458.Counterexamples` | `isolatedCounterexampleGraph`, `pathFiveGraph`, `starGraph`, `starPoset`, `kTwoTwoGraph` |

## Main Formalized Results

1. **Correctness of the Repaired Relabeling Algorithm (`relabelingWord_represents`, `computableRelabelingWord_represents`)**:
   For any finite bipartite graph $G$ with bipartition $(V_1, V_2)$ and no isolated vertices, `relabelingPerms` (and its computable degree-bucket realization `computableRelabelingPerms`) produces a list of permutations of $V(G)$ whose concatenation represents $G$, with length at most $\max(|V_1|, 2)$ (and at most $|V_1|$ when $|V_1| \ge 2$).
2. **$O(mn)$ Complexity and Polynomial-Time Computability (`relabelingCost_isBigO_mul`, `computableInPolyTime_fastRelabelingPerms`)**:
   The cost-counted degree-bucket execution `fastRelabelingExec` computes the exact output of `fastRelabelingPerms` (`fastRelabelingExec_fst`) in `Cslib.CostIsBigO` time $O(mn)$ under $1 \le m \le n$ (`relabelingCost_isBigO_mul`, with concrete bound `relabelingCost I ≤ 240 * (I.m * I.n)`), and both `fastRelabelingPerms` and `fastRelabelingWord` are `Turing.MultiTapeTM.ComputableInPolyTime` relative to `encodeBipartiteInput`.
3. **Isolated-Vertex Deletion, Insertion, and Equality (`permRepNum_eq_permRepNum_induce_compl_isolated`)**:
   Deleting any vertex subset preserves permutation $k$-representability (`induce_compl_isPermKRepresentable`), adding or deleting finitely many isolated vertices preserves permutation $k$-representability for all $k \ge 2$ (`isPermKRepresentable_iff_induce_compl_isolated`) and full permutation representability (`isPermRepresentable_iff_induce_compl_isolated`), and $\mathcal{R}^p(G) = \mathcal{R}^p(G[V \setminus s])$ whenever the non-isolated induced subgraph has $\mathcal{R}^p \ge 2$ (or is non-complete finite, `permRepNum_eq_permRepNum_induce_compl_isolated_of_ne_top`).
4. **Upper Bounds on Representation Numbers (`bipartite_permRepNum_le_max`, `bipartite_permRepNum_le`)**:
   For every finite bipartite graph $G$ with bipartition $(V_1, V_2)$ (including graphs with isolated vertices),
   $$\mathcal{R}(G) \le \mathcal{R}^p(G) \le \max(|V_1|, 2),$$
   and whenever $|V_1| \ge 2$, $\mathcal{R}(G) \le \mathcal{R}^p(G) \le |V_1|$. Moreover, for every $m \ge 2$, the crown graph $H_{m, m}$ has bipartition parts of size $m$ and attains $\mathcal{R}^p(H_{m, m}) = m$ (`bipartite_permRepNum_tight_crownGraph`).
5. **Poset Dimension Upper Bound (`bipartite_posetDim_le_max`, `bipartite_posetDim_le`)**:
   For every finite partial order $P$ whose comparability graph has bipartition $(V_1, V_2)$, the Dushnik–Miller order dimension satisfies $\dim(P) \le \max(|V_1|, 2)$, and $\dim(P) \le |V_1|$ whenever $|V_1| \ge 2$.
6. **Universal-Vertex Refinement (`bipartite_permRepNum_le_sub_add_of_not_isolated`, `bipartite_permRepNum_le_max_sub_add`)**:
   If $k$ vertices of $V_1$ are adjacent to all of $V_2$, then $\mathcal{R}^p(G) \le |V_1| - k + 1$ whenever $G$ has no isolated vertices and $k < |V_1|$, and $\mathcal{R}(G) \le \mathcal{R}^p(G) \le \max(|V_1| - k + 1, 2)$ unconditionally.

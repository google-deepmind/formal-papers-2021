# On the Coalition Number of Trees (`arXiv:2111.08945v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor discrepancies identified in Section 4 of `arXiv:2111.08945v3` (*On the coalition number of trees* by Davood Bakhshesh, Michael A. Henning, and Dinabandhu Pradhan, `coalition-31-October-2022-R2.tex`), together with the corresponding Lean 4 counterexample theorems and amended statements in `namespace Papers.arxiv_2111_08945`.

### 1. Definability of $K_2$ by $P_3$ in Table 1 and $\mathrm{NC}(P_3)$ in Theorem 10

- **Location in `arXiv:2111.08945v3`**: Section 4, Table 1 (row $K_2$, column $P_3$) and Theorem 10.
- **Source statement**: Table 1 lists cell $(K_2, P_3)$ as $Y$ (uppercase, indicating a theoretical consequence of Proposition 4, whereas Proposition 4 states that $P_k$ defines $K_2$ for $k \ge 4$). Counting the $Y$ entries in column $P_3$ of Table 1 (`K_2` and `K_1 \cup K_2`), Theorem 10 states $\mathrm{NC}(P_3) = 2$.
- **Mathematical analysis**: Let $V(P_3) = \{s_1, s_2, s_3\}$ with edges $\{s_1, s_2\}$ and $\{s_2, s_3\}$. In any partition $\Psi$ of $V(P_3)$, the part $A \in \Psi$ containing the central vertex $s_2$ dominates all of $P_3$. By definition of a coalition, no dominating set can form a coalition with another part, so $A$ is an isolated vertex in the coalition graph $\mathrm{CG}(P_3, \Psi)$. Since $K_2$ has no isolated vertex, no coalition partition of $P_3$ has coalition graph isomorphic to $K_2$. Indeed, the only coalition partition of $P_3$ with $|A| = 1$ for every dominating part $A$ is $\{\{s_1\}, \{s_2\}, \{s_3\}\}$, whose coalition graph is $K_1 \cup K_2$; thus $\mathrm{NC}(P_3) = 1$. (Note that Theorem 11 — the non-existence of a universal coalition path — is unaffected because $\mathrm{NC}(P_k) \le 15 < 18$ for all $k \ge 1$.)
- **Formalized counterexample and amended statements (`CoalitionGraphs.lean`)**:
  - Counterexample: `Papers.arxiv_2111_08945.not_definesCPGraph_three_top_fin_two` proves `¬ DefinesCPGraph 3 (⊤ : SimpleGraph (Fin 2))`, and `Papers.arxiv_2111_08945.ncPath_three` proves `ncPath 3 = 1`.
  - Repaired table and count: `Papers.arxiv_2111_08945.cpGraphTable` sets `(1, k) ↦ decide (4 ≤ k)` (certified by `definesCPGraph_cpGraphFamily_iff`), and `Papers.arxiv_2111_08945.ncPath_eq` proves $\mathrm{NC}(P_1) = \mathrm{NC}(P_2) = \mathrm{NC}(P_3) = 1$, $\mathrm{NC}(P_4) = 3$, $\mathrm{NC}(P_5) = 6$, $\mathrm{NC}(P_6) = 10$, $\mathrm{NC}(P_7) = \mathrm{NC}(P_8) = 12$, $\mathrm{NC}(P_9) = 14$, and $\mathrm{NC}(P_k) = 15$ for all $k \ge 10$.

### 2. Summation Upper Limit in the Proof of Proposition 9 for Odd $k \ge 13$

- **Location in `arXiv:2111.08945v3`**: Section 4, proof of Proposition 9.
- **Source construction**: For $k \ge 12$, the proof defines $A = \{s_1, s_{k-3}, s_{k-1}\}$, $B = \{s_2, s_4, s_k\}$, $C = \left(\bigcup_{i=2}^{\lceil k/2 \rceil - 3} \{s_{2i+1}\}\right) \cup \{s_3\}$, and $D = \left(\bigcup_{i=3}^{\lceil k/2 \rceil - 2} \{s_{2i}\}\right) \cup \{s_{k-2}\}$.
- **Mathematical analysis**: Proposition 9 itself ($P_k$ defines $2K_2$ for all $k \ge 8$) holds as stated, and the printed sets form a valid partition when $k \ge 12$ is even. When $k \ge 13$ is odd, $\lceil k/2 \rceil - 2 = (k - 3)/2 \ge 5$, so the $i = \lceil k/2 \rceil - 2$ term in $D$ equals $s_{2((k-3)/2)} = s_{k-3}$, which already belongs to $A$ ($A \cap D = \{s_{k-3}\}$). Replacing the upper index $\lceil k/2 \rceil - 2$ in $D$ with $\lfloor k/2 \rfloor - 2$ removes the duplicate element $s_{k-3}$ for odd $k \ge 13$ while leaving even $k \ge 12$ unchanged, yielding a pairwise disjoint coalition partition with coalition graph $2K_2$ for every $k \ge 12$.
- **Formalized witness and proof (`CoalitionGraphs.lean`, `PathPartitionsLarge.lean`)**:
  - Overlap check on the printed upper index: `Papers.arxiv_2111_08945.not_disjoint_twoK2_ceil_sets_odd` and the $k = 13$ instance `Papers.arxiv_2111_08945.not_disjoint_twoK2_ceil_sets_thirteen`.
  - Unconditional Proposition 9 theorem: `Papers.arxiv_2111_08945.definesCPGraph_twoK2Graph_of_eight_le` proves `DefinesCPGraph k twoK2Graph` for all `8 ≤ k` using $\lfloor k/2 \rfloor - 2$ in $D$ for $k \ge 12$.

## Source & Attribution

- **Title**: *On the coalition number of trees*
- **Author(s)**: Davood Bakhshesh, Michael A. Henning, Dinabandhu Pradhan
- **Copyright**: Copyright © 2021 Davood Bakhshesh, Michael A. Henning, Dinabandhu Pradhan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.08945 (`arXiv:2111.08945v3`); arXiv cs.DM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes `arXiv:2111.08945v3` (*On the coalition number of trees*) in Lean 4 inside `namespace Papers.arxiv_2111_08945` on canonical `SimpleGraph` carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`SimpleGraph.IsDominatingSet`, `SimpleGraph.IsCoalition`, `SimpleGraph.IsCoalitionPartition`, `SimpleGraph.coalitionNumber`, `SimpleGraph.coalitionGraph`, `SimpleGraph.IsTree`, `SimpleGraph.IsLeaf`, `pathGraph`, `cycleGraph`, `starGraph`, `doubleStar`, `panGraph`, `diamondGraph`, `twoK2Graph`).

All definitions, propositions, claims, theorems, and corollaries in the compiled preprint — including the cited background results in Section 1.1 (Theorems 1–3, Propositions 1–2, Corollaries 1–2) and all empirical coalition-partition witnesses in Section 4 — are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external axioms and zero unproven hypotheses. Two minor discrepancies in Section 4 of `arXiv:2111.08945v3` (`(K_2, P_3)` in Table 1 / $\mathrm{NC}(P_3)$ in Theorem 10, and a ceiling-vs-floor upper limit in the proof of Proposition 9 for odd $k \ge 13$) are documented with formal counterexample theorems in `## Formalization Notes`.

## Module Map

| Module | Contents | Source Correspondence (`coalition-31-October-2022-R2.tex`) |
|:--- |:--- |:--- |
| `Defs.lean` | `bullGraph`, `k1JoinKnSubOne`, family $\mathcal{F}_1$ (`InFamilyF1`, `InFamilyF1.iso_k2_sum_complete_of_not_connected`), $18$-graph family $\mathcal{F}$ (`cpGraphFamily`, `IsCPGraphFamily`, `cpGraphFamily_pairwise_not_iso`), `DefinesCPGraph`, `IsCPGraph`, `ncPath`, `IsUniversalCoalitionPath` | Section 1.1 (Figure 1), Section 2 (Definition 1), Section 4 |
| `Prelims.lean` | Degree, vertex-cover, and $\delta(G) = 1$ bounds (`maxDegree_coalitionGraph_le`, `vertexCoverNum_coalitionGraph_le`, `coalitionNumber_le_two_mul_maxDegree_add_one`), uniform path/cycle bounds (`coalitionNumber_le_six_pathGraph`, `coalitionNumber_le_six_cycleGraph`), membership of $\mathrm{CG}(P_k, \pi)$ in $\mathcal{F}$ (`isCPGraphFamily_coalitionGraph_pathGraph`) | Section 1.1 (Propositions 1–2, Corollaries 1–2, Theorem 1) |
| `CoalitionUpperBounds.lean` | Quadratic maximum-degree bound $4 C(G) \le (\Delta(G) + 3)^2$ (`four_mul_coalitionNumber_le_sq_add_three`, `coalitionNumber_le_sq_add_three_div_four`) and degree-gap bound $C(G) \le (\delta(G) + 1)(\Delta(G) - \delta(G) + 2)$ for $2\delta(G) < \Delta(G)$ (`coalitionNumber_le_of_two_mul_minDegree_lt_maxDegree`) | Section 1.1 (Theorem 3) |
| `PathCycleCoalition.lean` | Exact coalition numbers of paths $P_n$ (`coalitionNumber_pathGraph`) and cycles $C_n$ for $n \ge 3$ (`coalitionNumber_cycleGraph`) | Section 1.1 (Theorem 2) |
| `MaxCoalition.lean` | Characterizations of graphs with $\delta(G) = 0$ and $\mathcal{C}(G) = n$, universal-vertex-free graphs with $\delta(G) = 1$ and $\mathcal{C}(G) = n$ ($\mathcal{F}_1$), graphs with $\delta(G) = 1$ and a unique universal vertex and $\mathcal{C}(G) = n$, and trees with $\mathcal{C}(T) = n$ ($P_n$ for $n \le 4$) | Section 2 (Theorems 4–7) |
| `SecondMaxCoalition.lean` | Structural claims on the unique doubleton part $U$, characterization of trees with $\mathcal{C}(T) = n - 1$ as $\{K_{1,3}, P_5, P_6, S(2, 1)\}$ (`IsTree.coalitionNumber_eq_card_sub_one_iff`), and $\mathcal{C}(T) \le n - 2$ for trees of order $n \ge 7$ (`IsTree.coalitionNumber_le_card_sub_two`) | Section 3 (Claims 1–5, Theorem 8, Corollary 3) |
| `PathPartitionsSmall.lean` | Path-coloring verification builders, small-path constructions and obstructions ($k \le 3$ and isolated-vertex obstruction for $k \ge 4$), and constructions for $K_2, P_3, C_4$ ($k \ge 4$) and $F_1$ ($k \ge 5$) | Section 4 (Proposition 3, Corollary 4, Propositions 4–6) |
| `PathPartitionsMid.lean` | Explicit coalition partitions of $P_k$ defining $K_{1,3}, K_3, K_4 - e, P_2 \cup P_3$ ($k \ge 6$) and $P_4, P_5$ ($k \ge 7$) | Section 4 (Propositions 7–8) |
| `PathPartitionsLarge.lean` | Explicit coalition partitions of $P_k$ defining $2K_2$ ($k \ge 8$), $F_2, B_1, S(2, 1)$ ($k \ge 9$), and $S(2, 2)$ ($k \ge 10$) | Section 4 (Propositions 9–11) |
| `CoalitionGraphs.lean` | Equivalence `IsCPGraph G ↔ IsCPGraphFamily G`, 7 empirical partition witnesses, formalization notes counterexamples, complete characterization `definesCPGraph_cpGraphFamily_iff`, exact formula `ncPath_eq`, and `not_isUniversalCoalitionPath` | Section 4 (Theorem 9, Table 1, Theorems 10–11) |

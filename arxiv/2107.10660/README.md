# Characterisations for Split Graphs and Unbalanced Split Graphs (`arXiv:2107.10660v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hany Ibrahim, *Characterisations for split graphs and unbalanced split graphs* (`arXiv:2107.10660v2`, `splitGraphs.tex`).

## Formalization Notes

Statement discrepancies in the compiled source `splitGraphs.tex` (`arXiv:2107.10660v2`) under the paper's standing assumption that graphs are connected simple graphs (`splitGraphs.tex:45`):

1. **Non-dominating contraction on $K_1$ (Proposition 4, `splitGraphs.tex:67-69`)**
   - *Source statement*: "Let $G$ be a graph and $C \subseteq V(G)$. If $C$ is not dominant, then there is an edge, $e \in E(G)$, such that $G[C]$ is isomorphic to $G/e[C]$."
   - *Discrepancy*: On the connected 1-vertex complete graph $K_1$ (`(⊤ : SimpleGraph (Fin 1))`) with $C = \emptyset$, $N(C) \cup C = \emptyset \neq V(K_1)$ so $C$ is not dominating, yet $E(K_1) = \emptyset$.
   - *Counterexample & repair*: `Papers.arxiv_2107_10660.counterexample_not_isDominatingSet_top_fin_one` verifies on `(⊤ : SimpleGraph (Fin 1))` with `C = ∅` that `Connected` and `¬ IsDominatingSet ∅` hold while no edge `e ∈ edgeSet` exists. Requiring either `[Nontrivial V]` (`Papers.arxiv_2107_10660.exists_contractEdge_iso_of_not_isDominatingSet`) or `C.Nonempty` (`Papers.arxiv_2107_10660.exists_contractEdge_iso_of_not_isDominatingSet_of_nonempty`, satisfied in every downstream application where $C$ induces $C_4$ or $2K_2$) rules out $K_1$ with $C = \emptyset$.

2. **Single-vertex boundary case $K_1$ in the unbalanced split and Nordhaus–Gaddum contraction characterizations (Theorem 14, `splitGraphs.tex:596-598`, and Theorem 19, `splitGraphs.tex:642-648`)**
   - *Source statements*:
     - Theorem 14 (`splitGraphs.tex:596-598`): "Let $G$ be a split graph that is not isomorphic to any $S_n$ for $n \ge 2$. Then, $G$ is an unbalanced split if and only if there is an edge, $e \in E(G)$, such that $\omega(G/e) = \omega(G) - 1$ and $G/e$ is an unbalanced split."
     - Theorem 19 (`splitGraphs.tex:642-648`): "Graph $G$ that is not isomorphic to any $S_n$ for $n \ge 2$ is an $NG$-graph if and only if there is an edge, $e \in E(G)$, such that $\omega(G/e) = \omega(G) - 1$ and $G/e$ is unbalanced split, or $V(G)$ can be partitioned into three sets, $A, B,$ and $C$, such that $A$ induces a clique, $B$ induces an independent set, and $C$ induces $C_5$, where there are all possible edges between $A$ and $C$, and there are no edges between $B$ and $C$."
   - *Discrepancy*: On the single-vertex complete graph $K_1$ (`(⊤ : SimpleGraph (Fin 1))`), $K_1$ is connected, split, unbalanced split ($\omega(K_1) = \alpha(K_1) = 1$, admitting $(\{0\}, \emptyset)$ and $(\emptyset, \{0\})$ but no partition of sizes $(1, 1)$), Nordhaus–Gaddum extremal ($\chi(K_1) + \chi(\overline{K_1}) = 1 + 1 = |V(K_1)| + 1$), and not isomorphic to $S_n$ for any $n \ge 2$ ($|V(S_n)| = n + 1 \ge 3$). However, $E(K_1) = \emptyset$ and $|V(K_1)| = 1 < 5$, so neither disjunct on the right-hand side holds.
   - *Counterexamples & repairs*: `Papers.arxiv_2107_10660.counterexample_unbalancedSplit_top_fin_one` and `Papers.arxiv_2107_10660.counterexample_nordhausGaddum_top_fin_one` verify both counterexamples on `(⊤ : SimpleGraph (Fin 1))`. Adding `[Nontrivial V]` (`|V| ≥ 2`) repairs both characterizations (`Papers.arxiv_2107_10660.isUnbalancedSplit_iff_exists_contractEdge`, `Papers.arxiv_2107_10660.isUnbalancedSplit_iff_exists_contractEdge_int`, `Papers.arxiv_2107_10660.nordhausGaddum_contraction_or_c5_partition`, `Papers.arxiv_2107_10660.nordhausGaddum_contraction_or_c5_partition_int`), including the $K_2 \cong S_1$ case ($\omega(K_2) = 2$, $|K| = 1$) whose unique edge contracts to $K_1$.

## Source & Attribution

- **Title**: *Characterisations for split graphs and unbalanced split graphs* (source metadata: *Characterizations for split graphs and unbalanced split graphs*)
- **Author(s)**: Hany Ibrahim
- **Copyright**: Copyright © 2021 Hany Ibrahim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.10660 (`arXiv:2107.10660v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2107.10660v2` (`splitGraphs.tex`, Sections 1–4, Figures 1–2, and all numbered theorems, propositions, lemmas, and claims), including the single-edge contraction characterizations of $C_4$-containing, $2K_2$-containing, split, unbalanced split, pseudo-split, and Nordhaus–Gaddum graphs (`Defs.lean`, `Contraction.lean`, `SplitChar.lean`, `UnbalancedSplit.lean`), the $(2K_2, \text{claw})$-free splitness and perfection theorems (`isSplit_of_isEmpty_twoK2_claw_three_le_indepNum`, `isSplit_of_isEmpty_twoK2_isClawFree_three_le_indepNum`, `isPerfect_of_isEmpty_twoK2_claw_three_le_indepNum`, and `isPerfect_of_isEmpty_twoK2_isClawFree_three_le_indepNum` in `TwoK2ClawFree.lean`), and the cited Strong Perfect Graph Theorem (`strongPerfectGraph_characterisation` in `TwoK2ClawFree.lean`, `splitGraphs.tex:437-439`).
- **Carriers & Namespace**: Formulated on canonical `SimpleGraph` carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`SimpleGraph.contractEdge`, `SimpleGraph.IsDominatingSet`, `SimpleGraph.IsClawFree`, `SimpleGraph.wheelGraph`, `SimpleGraph.IsSplit`, `SimpleGraph.IsPseudoSplit`, `SimpleGraph.IsBalancedSplit`, `SimpleGraph.IsUnbalancedSplit`, `SimpleGraph.IsNordhausGaddum`, `SimpleGraph.IsPerfect`, `PaperLib.SimpleGraph.IsBerge`). In Section 4 (`splitGraphs.tex:585,626`), two minor typographical slips in inline prose definitions ("nonpositive integer" in $S_n = E_1 \vee E_n$ and $|V(G)| + |V(\bar{G})| + 1$ in the definition of Nordhaus–Gaddum graphs) are formalized using the intended mathematical definitions (`starGraph (n : ℕ)` and $\chi(G) + \chi(\overline{G}) = |V(G)| + 1$ via `SimpleGraph.IsNordhausGaddum`). All paper-specific declarations live inside `namespace Papers.arxiv_2107_10660`.

## Axioms

Every original result of the paper (Theorems 1, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, Propositions 2–6, Lemmas 7–8, and all intermediate claims and counterexamples) is proved strictly under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Only the cited background Strong Perfect Graph Theorem (Theorem 10, `Papers.arxiv_2107_10660.strongPerfectGraph_characterisation` in `Papers/arxiv_2107_10660/TwoK2ClawFree.lean`) invokes the `PaperLib` megatheorem `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite` (Chudnovsky–Robertson–Seymour–Thomas, 2006).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2107_10660/Defs.lean` | Stars (`starGraph`, bridged to `SimpleGraph.optionStarGraph`), claw (`clawGraph`, bridged to `SimpleGraph.IsClawFree`), the seven Figure 1 forbidden-graph families (`wheelFourGraph` bridged to `SimpleGraph.wheelGraph 4`, `twoJoinCycleFourGraph`, `hammerGraph`, `butterflyGraph`, `IsFigureOneGraph`), induced embedding constructors, Claims 1–4 of Section 3, and contraction projection injectivity. |
| `Papers/arxiv_2107_10660/Contraction.lean` | Propositions 2–6 (`contractionIsoOfSubsetNeighbors`, `contractionIsoOfNotMem`, `exists_contractEdge_iso_of_not_isDominatingSet`, `counterexample_not_isDominatingSet_top_fin_one`, `contractEdge_cycleGraph_iso`, `contractEdge_completeGraph_iso`) and Lemma 7 (`cycleFour_contraction_characterisation`, `claim1_c4`–`claim10_c4`). |
| `Papers/arxiv_2107_10660/SplitChar.lean` | Lemma 8 (`twoK2_contraction_characterisation`, `claim1_2k2`–`claim13_2k2`), the Földes–Hammer characterization (`foldesHammer_characterisation`), and the edge-contraction characterization of split graphs (`IsSplit.contractEdge`, `isSplit_iff_forall_contractEdge_isSplit`). |
| `Papers/arxiv_2107_10660/TwoK2ClawFree.lean` | Strong Perfect Graph Theorem (`strongPerfectGraph_characterisation`), Section 3 Claims 5–15 (`claim5_2k2_claw`–`claim15_2k2_claw`), and splitness/perfection of finite connected $(2K_2, \text{claw})$-free graphs with $\alpha(G) \ge 3$ (`isSplit_of_isEmpty_twoK2_claw_three_le_indepNum`, `isSplit_of_isEmpty_twoK2_isClawFree_three_le_indepNum`, `isPerfect_of_isEmpty_twoK2_claw_three_le_indepNum`, `isPerfect_of_isEmpty_twoK2_isClawFree_three_le_indepNum`). |
| `Papers/arxiv_2107_10660/UnbalancedSplit.lean` | Figure 2 three-way partition (`graph_split_contraction_partition`), split-partition trichotomy and balanced uniqueness (`splitPartition_trichotomy_and_unique`), unbalanced split contraction characterization (`isUnbalancedSplit_iff_exists_contractEdge`), pseudo-split and Nordhaus–Gaddum characterizations (`pseudoSplit_partition_characterisation`, `pseudoSplit_contraction_or_c5_partition`, `nordhausGaddum_iff_pseudoSplit_and_not_balancedSplit`, `nordhausGaddum_iff_unbalancedSplit_or_c5_partition`, `nordhausGaddum_contraction_or_c5_partition`), and single-vertex sharpness counterexamples. |

See `## Formalization Notes` for statement discrepancies and compiling sharpness counterexamples.

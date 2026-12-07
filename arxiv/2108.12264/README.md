# Formalization of `arXiv:2108.12264v1` (*On the length of L-Grundy sequences*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rebekah Herrman and Stephen G. Z. Smith,
*On the length of L-Grundy sequences* (`arXiv:2108.12264v1`,
`main.tex`).

## Source & Attribution

- **Title**: *On the length of L-Grundy sequences*
- **Author(s)**: Rebekah Herrman, Stephen G. Z. Smith
- **Copyright**: Copyright © 2021 Rebekah Herrman, Stephen G. Z. Smith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12264 (`arXiv:2108.12264v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled mathematical definition, proposition, lemma, theorem, corollary, example, and
resolvable open problem in `main.tex` (`arXiv:2108.12264v1`) is
formalized in `namespace Papers.arxiv_2108_12264` on top of `Mathlib`'s `SimpleGraph` and the
general Grundy / L-Grundy domination library in
`PaperLib.Combinatorics.GrundyDomination.{Basic,LGrundy}`. All declarations are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Where the source text contains statement discrepancies (open vs. closed neighborhoods, $n = 1$ in
Corollary ``, $2$-regular cycle components in Theorem ``,
the $+2$ edge-removal upper bound and $\gamma_{\mathrm{gr}}^L(K_4 \Box K_2) = 4$ claim, and minor
typographical slips), the formalization proves explicit counterexamples/disproofs alongside the
sharp corrected statements; see [Formalization Notes](#formalization-notes). Conclusion Problems 2 and 3
(`main.tex:425-431`) are both resolved (negatively for Problem 2 and positively for Problem 3),
while Conclusion Problem 1 (`main.tex:417-419`, characterizing all graphs with
$\gamma_{\mathrm{gr}}^L(G) = |V(G)|$) is an open characterization problem cited from Brešar et
al. (2017).

## Module Map

- **`Papers/arxiv_2108_12264.lean`**: Root module importing all eight paper modules.
- **`Papers/arxiv_2108_12264/MinDegreeBound.lean`**:
  - Section 1 (``) and Section 2 (``): proves
    $\gamma_{\mathrm{gr}}^L(G) \le |V(G)| - \delta(G) + 1$
    (`lGrundyDominationNumber_le_natCard_sub_minDegree_add_one`,
    `lGrundyDominationNumber_le_card_sub_minDegree_add_one`), the $\delta = 2$ specialization
    (`lGrundyDominationNumber_le_card_sub_one_of_minDegree_eq_two`), and exact sharpness on
    $C_5$ (`lGrundyDominationNumber_cycleGraph_five`).
- **`Papers/arxiv_2108_12264/SmallValuesAndCliques.lean`**:
  - Section 3.1 small examples (`lGrundyDominationNumber_pathGraph_three`,
    `lGrundyDominationNumber_k4_deleteEdge`, `lGrundyDominationNumber_bot_fin_two`),
  - ``
    (`adj_of_isLGrundySeq_pair_of_lGrundyDominationNumber_eq_two`),
  - `` (`lGrundyDominationNumber_eq_two_iff_eq_top`),
  - Unlabeled three-vertex obstruction (`not_adj_and_neighborSet_eq`,
    `lGrundyDominationNumber_ne_natCard_of_three_closedNeighborSet_eq`,
    `lGrundyDominationNumber_ne_card_of_isClique_three_deg`).
- **`Papers/arxiv_2108_12264/CliqueWithLeaves.lean`**:
  - `` (`cliqueExampleGraph`,
    `lGrundyDominationNumber_cliqueExampleGraph`),
  - ``: `oddCliqueWithLeaves` ($n = 2k - 1$), `evenCliqueWithLeaves`
    ($n = 2k - 2$), order-$1$ obstruction (`isTree_fin_one`,
    `not_forall_exists_nonTree_lGrundyDominationNumber_eq`), small connected obstruction
    (`not_exists_connected_nonTree_lGrundyDominationNumber_eq_of_le_three`), and sharp order-by-order
    existence (`exists_connected_nonTree_lGrundyDominationNumber_eq` for $n \ge 4$,
    `exists_nonTree_lGrundyDominationNumber_eq_of_ne_one` for $n \ne 1$).
- **`Papers/arxiv_2108_12264/Cycles.lean`**:
  - `` (`exists_isLGrundySeq_cycleGraph_avoid`,
    `lGrundyDominationNumber_cycleGraph`),
  - `` (`attachSingleLeaf`, `cycleWithLeaf`,
    `lGrundyDominationNumber_attachSingleLeaf_cycleGraph`, `lGrundyDominationNumber_cycleWithLeaf`,
    `lGrundyDominationNumber_eq_card_of_pendant_induce_iso_cycleGraph`).
- **`Papers/arxiv_2108_12264/Families.lean`**:
  - `` (`attachLeavesOutside`,
    `lGrundyDominationNumber_attachLeavesOutside`,
    `exists_graph_lGrundyDominationNumber_eq_two_mul_sub`),
  - `` (Brešar–Henning–Rall 2016 characterization
    `totalGrundyDominationNumber_eq_card_iff`),
  - Full-order remark and degree-$\ge 2$ leaf attachment
    (`lGrundyDominationNumber_eq_card_of_totalGrundyDominationNumber_eq_card`,
    `attachLeafAtTwoLeDegree`, `lGrundyDominationNumber_attachLeafAtTwoLeDegree`).
- **`Papers/arxiv_2108_12264/DegreeLeaves.lean`**:
  - ``: $C_3 \sqcup K_{1,3}$ counterexample
    (`not_lGrundyDominationNumber_eq_card_c3_sum_star`,
    `not_forall_lGrundyDominationNumber_eq_card`), sharp structural repairs
    (`lGrundyDominationNumber_eq_card_of_isAcyclic_deg_le_two`,
    `lGrundyDominationNumber_eq_card_of_reachable_deg_ne_two`,
    `lGrundyDominationNumber_eq_card_of_three_le_degree_has_leaf`), leaf attachment
    (`attachLeavesDegThree`, `lGrundyDominationNumber_attachLeavesDegThree_*`,
    `lGrundyDominationNumber_attachLeavesDegThree_cycleGraph_three`), and non-necessity witness
    $P_4$ (`lGrundyDominationNumber_pathGraph_four_no_deg_three`).
- **`Papers/arxiv_2108_12264/EdgeRemoval.lean`**:
  - Section 4.1 (``, ``): sharp single-edge
    deletion bounds $\pm 1$ (`lGrundyDominationNumber_le_deleteEdges_singleton_add_one`,
    `lGrundyDominationNumber_deleteEdges_singleton_le_add_one`,
    `lGrundyDominationNumber_deleteEdge_sharp`) and stated bounds (`lGrundyDominationNumber_deleteEdge_bounds`,
    `lGrundyDominationNumber_add_edges_sharp`, `lGrundyDominationNumber_add_edges_bounds`,
    `lGrundyDominationNumber_sup_fromEdgeSet_bounds`),
  - Negative resolution of Conclusion Problem 2
    (`not_exists_edge_lGrundyDominationNumber_deleteEdge_eq_add_two`,
    `not_exists_graph_realizing_all_edge_removal_bounds`),
  - Correction of $K_4 \Box K_2$ (`lGrundyDominationNumber_k4_box_k2`,
    `lGrundyDominationNumber_k4_box_k2_ne_four`, `lGrundyDominationNumber_k4_box_k2_deleteEdge`)
    and $+1$/$0$/$-1$ tightness examples (`lGrundyDominationNumber_top_deleteEdge`,
    `lGrundyDominationNumber_cycleWithLeaf_deleteEdge`, `joinedCyclesGraph`,
    `lGrundyDominationNumber_joinedCyclesGraph`,
    `lGrundyDominationNumber_joinedCyclesGraph_deleteEdge`).
- **`Papers/arxiv_2108_12264/VertexRemoval.lean`**:
  - Section 4.2 (``): vertex-deletion bounds
    (`lGrundyDominationNumber_le_induce_compl_singleton_add_two`,
    `lGrundyDominationNumber_induce_compl_singleton_bounds`),
  - Tightness examples for drops `0`, `-1`, `-2` (`lGrundyDominationNumber_top_induce_compl_singleton`,
    `lGrundyDominationNumber_pathGraph_induce_compl_zero`,
    `lGrundyDominationNumber_cycleWithLeaf_induce_compl_leaf`),
  - Positive connected $5$-vertex solution `k4WithLeaf` to Conclusion Problem 3
    (`exists_connected_graph_realizing_all_vertex_removal_bounds`).

## Formalization Notes

This document records statement discrepancies and typographical slips encountered when
formalizing Rebekah Herrman and Stephen G. Z. Smith, *On the length of L-Grundy sequences*
(`arXiv:2108.12264v1`, `main.tex`). All counterexamples,
disproofs, and sharp repairs are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) in `Papers/arxiv_2108_12264/`.

1. **Closed vs. open neighborhoods in the three-clique-vertex proposition
   (`main.tex:252-254`, `SmallValuesAndCliques.lean`)**:
   The unlabeled proposition states that if $G$ contains three pairwise adjacent vertices
   $v_1, v_2, v_3$ satisfying $N(v_1) = N(v_2) = N(v_3)$, then $\gamma_{\mathrm{gr}}^L(G) \ne n$.
   In a loopless simple graph, adjacent vertices cannot share the same open neighborhood
   (`Papers.arxiv_2108_12264.not_adj_and_neighborSet_eq`), as confirmed by the surrounding text
   (`main.tex:241, 257`). The intended hypothesis is equal closed neighborhoods
   $N[v_1] = N[v_2] = N[v_3]$, formalized and proved in
   `Papers.arxiv_2108_12264.lGrundyDominationNumber_ne_natCard_of_three_closedNeighborSet_eq`
   along with its clique-degree consequence
   `Papers.arxiv_2108_12264.lGrundyDominationNumber_ne_card_of_isClique_three_deg`.

2. **Order restriction and even-order construction in Corollary ``
   (`main.tex:287-296`, `CliqueWithLeaves.lean`)**:
   Corollary `` asserts that for every $n$, there exists a non-tree graph
   $G$ on $n$ vertices with $\gamma_{\mathrm{gr}}^L(G) = n$. At $n = 1$, every simple graph on
   one vertex is a tree (`Papers.arxiv_2108_12264.isTree_fin_one`), refuting the unrestricted
   universal claim (`Papers.arxiv_2108_12264.not_forall_exists_nonTree_lGrundyDominationNumber_eq`);
   moreover, no connected non-tree graph of order $n \le 3$ satisfies
   $\gamma_{\mathrm{gr}}^L(G) = n$
   (`Papers.arxiv_2108_12264.not_exists_connected_nonTree_lGrundyDominationNumber_eq_of_le_three`).
   In addition, the proof's construction (`main.tex:294`) attaches leaves to $k - 1$ vertices of
   $K_k$ (`oddCliqueWithLeaves`), producing only odd orders $n = 2k - 1$ (non-tree for $k \ge 3$,
   $n \ge 5$). Leaving two clique vertices without leaves (`evenCliqueWithLeaves`) produces
   connected non-trees of every even order $n = 2k - 2 \ge 4$, yielding connected non-trees for
   all $n \ge 4$ (`Papers.arxiv_2108_12264.exists_connected_nonTree_lGrundyDominationNumber_eq`),
   while edgeless graphs `⊥` supply disconnected non-trees for $n \in \{0, 2, 3\}$
   (`Papers.arxiv_2108_12264.exists_nonTree_lGrundyDominationNumber_eq_of_ne_one`).

3. **Typographical index slip in Proposition ``
   (`main.tex:346-348`, `Families.lean`)**:
   Stating the characterization of Brešar, Henning, and Rall (2016) for graphs with
   $\gamma_{\mathrm{gr}}^t(G) = |V(G)|$, `main.tex:347` writes "$y_j$ adjacent to $x_j$ means
   $i \ge j$". The intended condition is "$y_i$ adjacent to $x_j$ implies $i \ge j$", formalized
   and proved in `Papers.arxiv_2108_12264.totalGrundyDominationNumber_eq_card_iff`.

4. **Omitted $2$-regular cycle restriction in Theorem `` and remark
   (`main.tex:352-364`, `DegreeLeaves.lean`)**:
   Theorem `` omits a hypothesis ruling out $2$-regular cycle components (which
   the proof at `main.tex:359` implicitly excludes by assuming every degree-$2$ component is a path
   terminating at vertices of degree at least $3$). Without such a hypothesis, the disconnected
   graph $C_3 \sqcup K_{1,3}$ has a vertex of degree $3$ and every vertex of degree at least $3$
   has a degree-$1$ neighbor, yet $\gamma_{\mathrm{gr}}^L(C_3 \sqcup K_{1,3}) = 2 + 4 = 6 < 7$
   (`Papers.arxiv_2108_12264.not_lGrundyDominationNumber_eq_card_c3_sum_star`,
   `Papers.arxiv_2108_12264.not_forall_lGrundyDominationNumber_eq_card`). Similarly, the
   leaf-attachment remark (`main.tex:364`) leaves $2$-regular cycle components unchanged, as on
   $C_3$ (`Papers.arxiv_2108_12264.lGrundyDominationNumber_attachLeavesDegThree_cycleGraph_three`).
   The sharp structural hypothesis is that the subgraph induced on vertices of degree at most $2$
   is acyclic (`Papers.arxiv_2108_12264.lGrundyDominationNumber_eq_card_of_isAcyclic_deg_le_two`),
   which holds whenever every connected component contains a vertex of degree distinct from $2$
   (`Papers.arxiv_2108_12264.lGrundyDominationNumber_eq_card_of_reachable_deg_ne_two`) and in
   particular whenever $G$ is connected with a vertex of degree at least $3$
   (`Papers.arxiv_2108_12264.lGrundyDominationNumber_eq_card_of_three_le_degree_has_leaf`).

5. **Sharp single-edge deletion bound, $K_4 \Box K_2$ value, and Problem 2
   (`main.tex:370-391, 425-427`, `EdgeRemoval.lean`)**:
   - Theorem `` (`main.tex:373-375`) and Corollary ``
     (`main.tex:386-388`) state upper bounds $\gamma_{\mathrm{gr}}^L(G - e) \le \gamma_{\mathrm{gr}}^L(G) + 2$
     and $\gamma_{\mathrm{gr}}^L(G') \le \gamma_{\mathrm{gr}}^L(G) + 2k$. Both bounds are true
     (`Papers.arxiv_2108_12264.lGrundyDominationNumber_deleteEdge_bounds`,
     `Papers.arxiv_2108_12264.lGrundyDominationNumber_add_edges_bounds`), but the sharp upper
     bound is $\gamma_{\mathrm{gr}}^L(G - e) \le \gamma_{\mathrm{gr}}^L(G) + 1$
     (`Papers.arxiv_2108_12264.lGrundyDominationNumber_deleteEdges_singleton_le_add_one`,
     `Papers.arxiv_2108_12264.lGrundyDominationNumber_deleteEdge_sharp`), sharpening adding-$k$-edges
     to $\gamma_{\mathrm{gr}}^L(G) \pm k$
     (`Papers.arxiv_2108_12264.lGrundyDominationNumber_add_edges_sharp`). Consequently, no finite
     graph admits an edge whose deletion increases $\gamma_{\mathrm{gr}}^L$ by $2$
     (`Papers.arxiv_2108_12264.not_exists_edge_lGrundyDominationNumber_deleteEdge_eq_add_two`),
     answering Conclusion Problem 2 (`main.tex:425-427`) in the negative
     (`Papers.arxiv_2108_12264.not_exists_graph_realizing_all_edge_removal_bounds`).
   - At `main.tex:390`, the paper asserts $\gamma_{\mathrm{gr}}^L(K_4 \Box K_2) = 4$ and claims that
     deleting $u_1 v_1$ gives a $+2$ increase. In fact $\gamma_{\mathrm{gr}}^L(K_4 \Box K_2) = 5$
     (`Papers.arxiv_2108_12264.lGrundyDominationNumber_k4_box_k2`,
     `Papers.arxiv_2108_12264.lGrundyDominationNumber_k4_box_k2_ne_four`, realized by
     $((0,0), (1,0), (2,0), (3,1), (3,0))$), so deleting $u_1 v_1$ yields $6$
     (`Papers.arxiv_2108_12264.lGrundyDominationNumber_k4_box_k2_deleteEdge`), an increase of
     $+1$ rather than $+2$. The sharp $+1$ increase is achieved by $K_n - e$ for $n \ge 3$
     (`Papers.arxiv_2108_12264.lGrundyDominationNumber_top_deleteEdge`).

6. **Typographical vertex-set slip in Problem 3 (`main.tex:430`, `VertexRemoval.lean`)**:
   In Conclusion Problem 3, `main.tex:430` writes "$u_i \in E(G)$" in place of "$u_i \in V(G)$".
   Vertex deletion $G - u_i$ acts on $u_i \in V(G)$ (`VertexRemoval.lean`), and Problem 3 is
   resolved positively by the $5$-vertex connected graph `k4WithLeaf`
   (`Papers.arxiv_2108_12264.exists_connected_graph_realizing_all_vertex_removal_bounds`).

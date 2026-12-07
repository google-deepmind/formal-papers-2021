# Lean 4 Formalization of `arXiv:2103.02307v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hamid Darabi, Yaser Alizadeh, Sandi Klavžar, and Kinkar Chandra Das,
*"On the Relation Between Wiener Index and Eccentricity of a Graph"* (`arXiv:2103.02307v1`,
`arXiv:2103.02307`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record three small-order statement discrepancies identified during the Lean 4
formalization of Hamid Darabi, Yaser Alizadeh, Sandi Klavžar, and Kinkar Chandra Das, *"On the
Relation Between Wiener Index and Eccentricity of a Graph"* (`arXiv:2103.02307v1`,
`arXiv:2103.02307`, submitted `2021-03-03`). Each item below is accompanied by a machine-checked
witness on canonical finite simple-graph carriers in `Papers/arxiv_2103_02307/`.

### 1. Small-order edge case $n = 1$ in the equality characterization of Theorem 2.1 (``)

- **Source statement (`main.tex`, Theorem 2.1 ``, lines 111–116)**:
  For a connected graph $G$,
  $$W(G) \ge \varepsilon(G) + m(G) - n(G),$$
  with equality holding if and only if $G$ is obtained from $K_{n(G)}$ by removing a matching.
- **Note**: The inequality holds for every finite connected graph ($n \ge 1$), and
  the equality characterization holds for all $n \ge 2$ (`[Nontrivial V]`). For the one-vertex
  complete graph $K_1$ ($n = 1$, obtained from $K_1$ by removing the empty matching),
  $W(K_1) = 0$, $\varepsilon(K_1) = 0$, and $m(K_1) = 0$, whereas
  $\varepsilon(K_1) + m(K_1) - n(K_1) = 0 + 0 - 1 = -1 < 0 = W(K_1)$, so equality does not hold at
  $n = 1$.
- **Lean 4 resolution (`Papers/arxiv_2103_02307/LowerBounds.lean`)**:
  - `Papers.arxiv_2103_02307.wienerIndex_ge_totalEccentricity_add_edges_sub_card` and
    `Papers.arxiv_2103_02307.wienerIndex_ge_totalEccentricity_add_ncard_edgeSet_sub_card` prove
    the inequality for all finite connected graphs.
  - `Papers.arxiv_2103_02307.wienerIndex_eq_totalEccentricity_add_edges_sub_card_iff` and
    `Papers.arxiv_2103_02307.wienerIndex_eq_totalEccentricity_add_ncard_edgeSet_sub_card_iff`
    prove the equality characterization under `[Nontrivial V]` ($n \ge 2$).
  - `Papers.arxiv_2103_02307.not_wienerIndex_eq_of_subsingleton_fin_one` certifies the $K_1$
    witness at $n = 1$.

### 2. Additional small-order equality graphs $K_1$, $K_4$, and $K_5$ in Theorem 2.3(ii) (``)

- **Source statement (`main.tex`, Theorem 2.3(ii) ``, lines 194–201)**:
  For a self-centered graph $G$ of order $n$,
  $$W(G) \le \varepsilon(G) + \begin{cases} \dfrac{n(n-2)^2}{8}, & n \text{ even}, \\[6pt] \dfrac{n((n-2)^2-1)}{8}, & n \text{ odd}, \end{cases}$$
  with equality holding if and only if $G$ is an odd cycle.
- **Note**: The upper bound holds for every finite connected self-centered graph
  ($\mathrm{rad}(G) = \mathrm{diam}(G)$), and every odd cycle $C_n$ ($n \ge 3$ odd) achieves
  equality. In addition, three small complete graphs are self-centered and achieve equality:
  1. $K_1$ ($n = 1$, radius $0$): $W(K_1) = 0$, $\varepsilon(K_1) = 0$, and
     $0 + 1 \cdot ((1 - 2)^2 - 1) / 8 = 0$.
  2. $K_4$ ($n = 4$, radius $1$): $W(K_4) = 6$, $\varepsilon(K_4) = 4$, and
     $4 + 4 \cdot (4 - 2)^2 / 8 = 4 + 2 = 6$.
  3. $K_5$ ($n = 5$, radius $1$): $W(K_5) = 10$, $\varepsilon(K_5) = 5$, and
     $5 + 5 \cdot ((5 - 2)^2 - 1) / 8 = 5 + 5 = 10$.
  In the proof (lines 216–237), deducing $2$-connectedness implicitly assumes $n \ge 3$ (excluding
  $K_1$), and at radius $d = 1$ the vertex bound $d(n - d - 2)/2 = (n - 3)/2$ coincides with
  $\lfloor (n - 2)^2 / 4 \rfloor / 2$ when $n \in \{4, 5\}$.
- **Lean 4 resolution (`Papers/arxiv_2103_02307/UpperBounds.lean`)**:
  - `Papers.arxiv_2103_02307.wienerIndex_le_totalEccentricity_add_selfCentered_bound_even_rat`
    and `Papers.arxiv_2103_02307.wienerIndex_le_totalEccentricity_add_selfCentered_bound_odd_rat`
    (alongside cleared-denominator forms) prove both upper bounds for all finite connected
    self-centered graphs.
  - `Papers.arxiv_2103_02307.wienerIndex_eq_totalEccentricity_add_selfCentered_bound_rat_iff` and
    `Papers.arxiv_2103_02307.wienerIndex_eq_totalEccentricity_add_selfCentered_bound_iff`
    characterize equality as odd cycles (`G.IsOddCycle`) together with $K_1$, $K_4$, and $K_5$.
  - `Papers.arxiv_2103_02307.selfCentered_eq_fin_one_witness`,
    `Papers.arxiv_2103_02307.selfCentered_eq_fin_four_top_witness`, and
    `Papers.arxiv_2103_02307.selfCentered_eq_fin_five_top_witness` certify the three additional
    equality graphs.

### 3. Small-order edge cases $n \in \{1, 2\}$ in Theorem 3.1 (``)

- **Source statement (`main.tex`, Section 3 ``, lines 260–265)**:
  If $T$ is a tree of order $n$, then
  $$W(T) \le \frac{1}{4}(2n - 3)\varepsilon(T) + \frac{1}{4},$$
  with equality holding if and only if $T$ is the star $K_{1, n-1}$.
- **Note**: For all $n \ge 3$, the inequality holds with equality if and only if
  $T$ is a star (`T.IsStar`). For $n \in \{1, 2\}$, the unique trees are stars ($K_1 \cong K_{1,0}$
  and $P_2 \cong K_{1,1}$), where:
  1. At $n = 2$ ($T = P_2$): $W(P_2) = 1$ and $\varepsilon(P_2) = 2$, so
     $4 W(P_2) = 4 > 3 = (2 \cdot 2 - 3) \cdot 2 + 1$, and the inequality does not hold.
  2. At $n = 1$ ($T = K_1$): $W(K_1) = 0$ and $\varepsilon(K_1) = 0$, so
     $W(K_1) = 0 < \frac{1}{4} = \frac{1}{4}(2 \cdot 1 - 3) \cdot 0 + \frac{1}{4}$; the inequality
     holds strictly rather than with equality.
- **Lean 4 resolution (`Papers/arxiv_2103_02307/TreeBounds.lean`)**:
  - `Papers.arxiv_2103_02307.IsTree.wienerIndex_le_star_bound_rat_of_card_ne_two` proves the
    sharp inequality domain ($n \neq 2$), and
    `Papers.arxiv_2103_02307.IsTree.four_mul_wienerIndex_le_of_three_le_card` /
    `Papers.arxiv_2103_02307.IsTree.wienerIndex_le_star_bound_rat` give the $n \ge 3$ forms.
  - `Papers.arxiv_2103_02307.IsTree.wienerIndex_eq_star_bound_rat_iff` and
    `Papers.arxiv_2103_02307.IsTree.four_mul_wienerIndex_eq_iff_of_three_le_card` prove the sharp
    star equality characterization for all $n \ge 3$.
  - `Papers.arxiv_2103_02307.not_tree_star_bound_fin_two` and
    `Papers.arxiv_2103_02307.not_tree_star_bound_eq_fin_one` certify the $n = 2$ and $n = 1$
    witnesses.

## Source & Attribution

- **Title**: *On the Relation Between Wiener Index and Eccentricity of a Graph*
- **Author(s)**: Hamid Darabi, Yaser Alizadeh, Sandi Klavžar, Kinkar Chandra Das
- **Copyright**: Copyright © 2021 Hamid Darabi, Yaser Alizadeh, Sandi Klavžar, Kinkar Chandra Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.02307 (`arXiv:2103.02307v1`, `arXiv:2103.02307`, submitted `2021-03-03`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Every proved theorem, corollary, extremal characterization, and sharpness example in Sections 2–4 of `arXiv:2103.02307v1` is proved unconditionally under standard Lean axioms. The two open problems proposed in Section 4 (`` and the path-maximality conjecture) are formalized as canonical `Prop` definitions (`SimpleGraph.EdgeContractionDiffConjecture` and `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture`) in `PaperLib/Combinatorics/SimpleGraph/TotalEccentricity.lean` and passed as explicit hypotheses where specialized in `BridgeContraction.lean`.

## Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_2103_02307` and are exported by `Papers/arxiv_2103_02307.lean`:

- `Papers/arxiv_2103_02307/LowerBounds.lean` — Section 2 general lower bounds on $W(G)$ in terms of $\varepsilon(G)$:
  - Theorem 2.1 (``): `wienerIndex_ge_totalEccentricity_add_edges_sub_card` and decidability-free `wienerIndex_ge_totalEccentricity_add_ncard_edgeSet_sub_card`, equality characterizations `wienerIndex_eq_totalEccentricity_add_edges_sub_card_iff` and `wienerIndex_eq_totalEccentricity_add_ncard_edgeSet_sub_card_iff` for $n \ge 2$ (`[Nontrivial V]`), and the $K_1$ boundary witness `not_wienerIndex_eq_of_subsingleton_fin_one`.
  - Theorem 2.2 (``): `totalEccentricity_le_wienerIndex_of_four_le_card`, `wienerIndex_eq_totalEccentricity_iff_of_four_le_card` characterizing $\{P_4, C_4\}$, and `totalEccentricity_lt_wienerIndex_of_five_le_card` for $n \ge 5$.
- `Papers/arxiv_2103_02307/UpperBounds.lean` — Section 2 general upper bounds and Nordhaus–Gaddum corollary:
  - Dankelmann's upper bound (`wienerIndex_le_card_sub_one_div_two_mul_totalEccentricity_rat` and `two_mul_wienerIndex_le_card_sub_one_mul_totalEccentricity`) and complete-graph equality characterization (`wienerIndex_eq_card_sub_one_div_two_mul_totalEccentricity_rat_iff`).
  - Theorem 2.3(i) (``): eccentric connectivity upper bounds `two_mul_wienerIndex_le_eccentricConnectivity_bound_int` and `two_mul_wienerIndex_le_eccentricConnectivity_bound`, with equality iff $\mathrm{diam}(G) \le 2$ (`two_mul_wienerIndex_eq_eccentricConnectivity_bound_int_iff` and `two_mul_wienerIndex_eq_eccentricConnectivity_bound_int_iff_diam_le_two`).
  - Theorem 2.3(ii) (``): self-centered upper bounds `wienerIndex_le_totalEccentricity_add_selfCentered_bound_even_rat` and `wienerIndex_le_totalEccentricity_add_selfCentered_bound_odd_rat` (under `G.radius = G.ediam`, alongside cleared-denominator `ℕ`/`ℤ` forms), equality characterization `wienerIndex_eq_totalEccentricity_add_selfCentered_bound_rat_iff` covering odd cycles together with $K_1$, $K_4$, and $K_5$, and the three boundary witnesses.
  - Corollary 2.4: Nordhaus–Gaddum upper bounds `wienerIndex_add_compl_le_rat` and `wienerIndex_add_compl_le`.
- `Papers/arxiv_2103_02307/TreeBounds.lean` — Section 3 tree inequalities and exact formulas:
  - Theorem 3.1: star upper bounds `IsTree.wienerIndex_le_star_bound_rat_of_card_ne_two` ($n \ne 2$), `IsTree.wienerIndex_le_star_bound_rat` and `IsTree.four_mul_wienerIndex_le_of_three_le_card` ($n \ge 3$), star equality characterizations `IsTree.wienerIndex_eq_star_bound_rat_iff` and `IsTree.four_mul_wienerIndex_eq_iff_of_three_le_card` ($n \ge 3$), and $n \in \{1, 2\}$ boundary witnesses.
  - Theorem 3.3: line-graph identities `IsTree.totalEccentricity_eq_lineGraph_add`, `IsTree.wienerIndex_sub_totalEccentricity_eq_lineGraph`, and `IsTree.wienerIndex_sub_totalEccentricity_eq_lineGraph_rat`.
  - Theorem 3.4: unicentral and bicentral radius lower bounds on $\varepsilon(T)$ (`IsTree.totalEccentricity_ge_of_ncard_center_eq_one`, `IsTree.totalEccentricity_ge_of_ncard_center_eq_two_rat`, and piecewise `IsTree.totalEccentricity_ge_radius_bound_rat`) with path equality characterizations (`IsTree.totalEccentricity_eq_radius_bound_rat_iff`).
- `Papers/arxiv_2103_02307/CaterpillarMin.lean` — Section 3 Theorem 3.2:
  - Diametrical spine characterization `IsCaterpillar.exists_diametrical_path_dist_le_one` and `isCaterpillar_iff_exists_path_dist_le_one` bridging to canonical `SimpleGraph.IsCaterpillar`.
  - Caterpillar minimization `exists_isCaterpillar_minimizing_wienerIndex_sub_totalEccentricity` and `exists_isCaterpillar_minimizing_wienerIndex_sub_totalEccentricity_univ`.
- `Papers/arxiv_2103_02307/BridgeContraction.lean` — Section 4 conjectures, bridge contraction theorem, and sharpness examples:
  - Bridge contraction theorem `IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_le` and `IsBridge.wienerIndex_sub_totalEccentricity_contractEdge_pair_le` proving $W(G.e) - \varepsilon(G.e) \le W(G) - \varepsilon(G)$ for any bridge $e$ when $n \ge 3$.
  - Paw-graph edge-deletion counterexample `pawGraph_edge_deletion_increases_wienerIndex_sub_totalEccentricity`.
  - Conjecture specializations `edgeContractionDiffConjecture_holds` and `pathMaxWienerSubTotalEccentricityConjecture_holds_of_radius_ge_four`, exact path evaluation `wienerIndex_sub_totalEccentricity_pathGraph`, and radius-$3$ non-path equality trees `treeSeven` ($T_7$) and `treeEight` ($T_8$).

### Reusable `PaperLib` Modules

- `PaperLib/Combinatorics/SimpleGraph/TotalEccentricity.lean` — total eccentricity $\varepsilon(G)$, eccentric connectivity $\xi^c(G)$, line-graph shortest-path distance formula, Buckley's tree line-graph Wiener identity, and canonical open-conjecture predicates `SimpleGraph.EdgeContractionDiffConjecture` and `SimpleGraph.PathMaxWienerSubTotalEccentricityConjecture`.
- `PaperLib/Combinatorics/SimpleGraph/TreeCenter.lean` — Jordan's tree-center dichotomy, center-distance eccentricity profiles, and Dankelmann's unicentral and bicentral center transmission formulas.

## Formalization Notes & Boundary Notes

See `## Formalization Notes` for three small-order boundary cases in Section 2 (`` and ``(ii)) and Section 3 (Theorem 3.1), together with their machine-checked counterexample witnesses.

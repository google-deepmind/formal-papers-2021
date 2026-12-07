# Formalization of arXiv:2111.11006v1 — *Further Results on Topological Indices of Two Corona Variants of Graph Products*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All eight numbered results in `arXiv:2111.11006v1` (Lemmas 1–2 and Theorems 3–8, sharing a single theorem counter via `\newtheorem{lemma}[thm]{Lemma}` in `tabish.tex`) and all six inline $P_l, C_m$ examples are formalized faithfully without substantive mathematical divergences. We record the following formalization conventions and minor clarifications:

- **Arbitrary finite simple graphs**: The source paper states Lemmas 1–2 and Theorems 3–8 for connected simple graphs, whereas the formalized degree, edge-count, edge-weight-sum, and topological-index identities hold unconditionally for arbitrary finite simple graphs. Connectedness transfer is established separately in `Papers.arxiv_2111_11006.Connected.coronaJoin` and `Papers.arxiv_2111_11006.Connected.subdivisionVertexJoin` (the latter requiring `[Nontrivial V₁]` so that $S(G_1)$ has at least one subdivision vertex bridging $S(G_1)$ and $G_2$, shown sharp by `Papers.arxiv_2111_11006.not_connected_subdivisionVertexJoin_unit`), and joint connected witnesses are verified on $P_4 \oplus C_4$ and $P_4 \dotplus C_4$.
- **Non-degeneracy thresholds for $P_l$ and $C_m$**: The inline $P_l \oplus C_m$ and $P_l \dotplus C_m$ specializations are formalized under the standard non-degeneracy bounds (`2 ≤ l` for $F(P_l \oplus C_m)$, $F(P_l \dotplus C_m)$, $HM_1(P_l \dotplus C_m)$, and $RM_2(P_l \dotplus C_m)$; `3 ≤ l` for $HM_1(P_l \oplus C_m)$ and $RM_2(P_l \oplus C_m)$; and `3 ≤ m` for $C_m$).
- **Subdivision-edge sums in Theorems 6 and 8**: In Theorems 6 and 8 and their accompanying $P_l \dotplus C_m$ examples, the source displays leave the sums over $E(S(G_1))$ unexpanded. We formalize both the exact source expressions retaining the sum over `G₁.oneSubdivision.edgeSet` and fully reduced closed forms (`*_closed`) evaluating those sums via $|E(S(G_1))| = 2|E(G_1)|$, $\sum_{e \in E(S(G_1))} d_{G_1}(u_e) = M_1(G_1)$, and $\sum_{e \in E(S(G_1))} d_{G_1}(u_e)^2 = F(G_1)$. In the source proof of Theorem 8 (`tabish.tex`, line 413), an intermediate display writes $(2 + n_2)$ instead of $(2 + n_2 - 1)$, which is restored as $(n_2 + 1)$ on line 416; the theorem statement itself is unaffected.

## Source & Attribution

- **Title**: *Further Results on Topological Indices of Two Corona Variants of Graph Products*
- **Authors**: Rao Tabish, Muhammad Kamran Jamil, and Muhammad Waheed
- **Public-Domain Dedication**: Dedicated to the public domain by the authors in 2021 under the CC0 1.0 Universal Public Domain Dedication.
- **Source**: [https://arxiv.org/abs/2111.11006v1](https://arxiv.org/abs/2111.11006v1) — formalized version `arXiv:2111.11006v1` (`tabish.tex`, submitted 2021-11-22)
- **Source Paper License**: Creative Commons CC0 1.0 Universal Public Domain Dedication ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/); legal code: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties of any kind, as set out in Section 4(b) of the CC0 1.0 Universal legal code.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2111_11006.lean` and `Papers/arxiv_2111_11006/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2111.11006v1`. No endorsement by or affiliation with the original authors is implied.

## Scope

- **Root umbrella**: `Papers/arxiv_2111_11006.lean` (`Papers.arxiv_2111_11006`)
- **Axiom & Conjecture Status**: Complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero custom axioms and zero open-conjecture or conditional hypotheses.
- **Reused upstream foundations**:
  - `Mathlib.Combinatorics.SimpleGraph.Hasse` (`SimpleGraph.pathGraph`) and `Mathlib.Combinatorics.SimpleGraph.CycleGraph` (`SimpleGraph.cycleGraph`)
  - `PaperLib.Combinatorics.StructuralDecomposition.Modular` (`SimpleGraph.join`)
  - `PaperLib.Combinatorics.ExtremalGraphTheory.RootedGraph` (`SimpleGraph.OneSubdivVertex`, `SimpleGraph.oneSubdivision`)
  - `PaperLib.Combinatorics.TopologicalIndex` (`SimpleGraph.edgeWeightSum`, `SimpleGraph.edgeDegreeSum`, `SimpleGraph.firstZagrebIndex`, `SimpleGraph.secondZagrebIndex`, `SimpleGraph.forgottenIndex`, `SimpleGraph.firstHyperZagrebIndex`, `SimpleGraph.reducedSecondZagrebIndex`, and closed-form path/cycle index evaluations)

## Mathematical Overview

1. **Degree-Based, Hyper-Zagreb & Reduced Zagreb Foundations (`PaperLib/Combinatorics/TopologicalIndex/HyperZagreb.lean`)**:
   - Develops the first hyper-Zagreb index $HM_1(G) = \sum_{\{u, v\} \in E(G)} (d_u + d_v)^2$ (`SimpleGraph.firstHyperZagrebIndex`) and the reduced second Zagreb index $RM_2(G) = \sum_{\{u, v\} \in E(G)} (d_u - 1)(d_v - 1)$ (`SimpleGraph.reducedSecondZagrebIndex`) on arbitrary finite simple graphs, establishing $HM_1(G) = F(G) + 2 M_2(G)$, $RM_2(G) = M_2(G) - M_1(G) + |E(G)|$, unconditional nonnegativity $0 \le RM_2(G)$, star-graph vanishing $RM_2(S(r)) = 0$, spanning-subgraph monotonicity, and exact closed-form evaluations of $M_1, M_2, F, HM_1, RM_2$ on `cycleGraph m` ($m \ge 3$) and `pathGraph l` ($l \ge 2$ for $M_1, F$; $l \ge 3$ for $M_2, HM_1, RM_2$, with sharpness benchmarks on $P_2$).
2. **Corona Variants, `1`-Subdivisions & Vertex Degree Lemmas (`Products.lean`)**:
   - Models the classical corona product $G_1 \circ G_2$ (`Papers.arxiv_2111_11006.corona`) and the corona join product $G_1 \oplus G_2$ (`Papers.arxiv_2111_11006.coronaJoin`) directly on `V₁ ⊕ (V₁ × V₂)`, proving connectedness transfer (`Connected.coronaJoin`), edge-weight sum partitioning (`edgeWeightSum_coronaJoin`), and Lemma 1 (`degree_coronaJoin_inl`, `degree_coronaJoin_inr`) for arbitrary finite simple graphs without requiring connectedness.
   - Develops vertex degrees, vertex/edge cardinalities, dart bijections (`oneSubdivisionEdgeEquivDart`), and computable total endpoint projections (`oneSubdivisionOrigVert`, `oneSubdivisionSubdivVert`) on `G₁.oneSubdivision` ($S(G_1)$), then constructs the subdivision-vertex join graph $G_1 \dotplus G_2$ (`Papers.arxiv_2111_11006.subdivisionVertexJoin`) on `OneSubdivVertex G₁ ⊕ V₂`, proving connectedness transfer (`Connected.subdivisionVertexJoin` for `[Nontrivial V₁]`, plus sharpness on `Unit`) and Lemma 2 (`degree_subdivisionVertexJoin_orig`, `degree_subdivisionVertexJoin_subdiv`, `degree_subdivisionVertexJoin_right`).
3. **Corona Join Product Index Formulas & Examples (`CoronaJoin.lean`)**:
   - Proves exact closed-form expressions for $F(G_1 \oplus G_2)$ (Theorem 3, `forgottenIndex_coronaJoin`), $HM_1(G_1 \oplus G_2)$ (Theorem 5, `firstHyperZagrebIndex_coronaJoin`), and $RM_2(G_1 \oplus G_2)$ (Theorem 7, `reducedSecondZagrebIndex_coronaJoin`), derives all three inline $P_l \oplus C_m$ examples, and verifies joint connectedness and concrete values on $P_4 \oplus C_4$ (`coronaJoin_pathGraph_four_cycleGraph_four_witness`).
4. **Subdivision-Vertex Join Index Formulas & Examples (`SubdivisionVertexJoin.lean`)**:
   - Proves exact formulas for $F(G_1 \dotplus G_2)$ (Theorem 4, `forgottenIndex_subdivisionVertexJoin`), $HM_1(G_1 \dotplus G_2)$ (Theorem 6, `firstHyperZagrebIndex_subdivisionVertexJoin`), and $RM_2(G_1 \dotplus G_2)$ (Theorem 8, `reducedSecondZagrebIndex_subdivisionVertexJoin`) both in the paper's exact subdivision-edge sum form over `G₁.oneSubdivision.edgeSet` and in fully reduced closed form (`*_closed`) eliminating the subdivision-edge sum in terms of $F(G_1)$ and $M_1(G_1)$, together with all three inline $P_l \dotplus C_m$ examples and a connected $P_4 \dotplus C_4$ check (`subdivisionVertexJoin_pathGraph_four_cycleGraph_four_witness`).

## Source-to-Lean Correspondence

| Paper Item (`tabish.tex`, `arXiv:2111.11006v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Classical indices $M_1, M_2, F$ & vertex-moment identities (lines 158–168) | `PaperLib/Combinatorics/TopologicalIndex/Degree.lean` | `SimpleGraph.firstZagrebIndex`, `SimpleGraph.secondZagrebIndex`, `SimpleGraph.forgottenIndex`, `SimpleGraph.firstZagrebIndex_eq_sum_degree_sq`, `SimpleGraph.forgottenIndex_eq_sum_degree_cube` |
| Sec. 1, First hyper-Zagreb $HM_1$ & reduced second Zagreb $RM_2$ (lines 170–176) | `PaperLib/Combinatorics/TopologicalIndex/HyperZagreb.lean` | `SimpleGraph.firstHyperZagrebIndex`, `SimpleGraph.reducedSecondZagrebIndex`, `SimpleGraph.firstHyperZagrebIndex_eq_forgottenIndex_add_two_mul_secondZagrebIndex`, `SimpleGraph.reducedSecondZagrebIndex_eq` |
| Sec. 1, Subdivision $S(G)$, join $G_1 + G_2$, corona $G_1 \circ G_2$ (lines 154, 184–187) | `Products.lean` (+ `Modular.lean`, `RootedGraph.lean`) | `SimpleGraph.oneSubdivision`, `SimpleGraph.join`, `Papers.arxiv_2111_11006.corona`, `Papers.arxiv_2111_11006.degree_corona_inl`, `Papers.arxiv_2111_11006.degree_corona_inr` |
| Sec. 1, Corona join $G_1 \oplus G_2$ & subdivision-vertex join $G_1 \dotplus G_2$ (lines 191–210) | `Products.lean` | `Papers.arxiv_2111_11006.coronaJoin`, `Papers.arxiv_2111_11006.subdivisionVertexJoin`, `Papers.arxiv_2111_11006.Connected.coronaJoin`, `Papers.arxiv_2111_11006.Connected.subdivisionVertexJoin` |
| Sec. 2, Lemma 1 (lines 215–224) | `Products.lean` | `Papers.arxiv_2111_11006.degree_coronaJoin_inl`, `Papers.arxiv_2111_11006.degree_coronaJoin_inr` |
| Sec. 2, Lemma 2 (lines 226–236) | `Products.lean` | `Papers.arxiv_2111_11006.degree_subdivisionVertexJoin_orig`, `Papers.arxiv_2111_11006.degree_subdivisionVertexJoin_subdiv`, `Papers.arxiv_2111_11006.degree_subdivisionVertexJoin_right` |
| Sec. 2, Theorem 3 (lines 238–261) & $P_l \oplus C_m$ example (lines 263–266) | `CoronaJoin.lean` | `Papers.arxiv_2111_11006.forgottenIndex_coronaJoin`, `Papers.arxiv_2111_11006.forgottenIndex_coronaJoin_pathGraph_cycleGraph` |
| Sec. 2, Theorem 4 (lines 269–288) & $P_l \dotplus C_m$ example (lines 290–293) | `SubdivisionVertexJoin.lean` | `Papers.arxiv_2111_11006.forgottenIndex_subdivisionVertexJoin`, `Papers.arxiv_2111_11006.forgottenIndex_subdivisionVertexJoin_pathGraph_cycleGraph` |
| Sec. 2, Theorem 5 (lines 295–320) & $P_l \oplus C_m$ example (lines 322–325) | `CoronaJoin.lean` | `Papers.arxiv_2111_11006.firstHyperZagrebIndex_coronaJoin`, `Papers.arxiv_2111_11006.firstHyperZagrebIndex_coronaJoin_pathGraph_cycleGraph` |
| Sec. 2, Theorem 6 (lines 329–353) & $P_l \dotplus C_m$ example (lines 355–359) | `SubdivisionVertexJoin.lean` | `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin`, `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin_closed`, `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph`, `Papers.arxiv_2111_11006.firstHyperZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed` |
| Sec. 2, Theorem 7 (lines 364–391) & $P_l \oplus C_m$ example (lines 393–396) | `CoronaJoin.lean` | `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_coronaJoin`, `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_coronaJoin_pathGraph_cycleGraph` |
| Sec. 2, Theorem 8 (lines 401–424) & $P_l \dotplus C_m$ example (lines 426–429) | `SubdivisionVertexJoin.lean` | `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin`, `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin_closed`, `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph`, `Papers.arxiv_2111_11006.reducedSecondZagrebIndex_subdivisionVertexJoin_pathGraph_cycleGraph_closed` |

## Module Breakdown

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2111_11006/Products.lean` | Classical corona $G_1 \circ G_2$, corona join $G_1 \oplus G_2$, `1`-subdivision $S(G_1)$ endpoint API, subdivision-vertex join $G_1 \dotplus G_2$, connectedness, edge-weight decompositions, and Lemmas 1–2 |
| `Papers/arxiv_2111_11006/CoronaJoin.lean` | Theorems 3, 5, and 7 ($F$, $HM_1$, $RM_2$ of $G_1 \oplus G_2$), $P_l \oplus C_m$ specializations, and joint $P_4 \oplus C_4$ witness |
| `Papers/arxiv_2111_11006/SubdivisionVertexJoin.lean` | Theorems 4, 6, and 8 ($F$, $HM_1$, $RM_2$ of $G_1 \dotplus G_2$ in source and closed forms), $P_l \dotplus C_m$ specializations, and joint $P_4 \dotplus C_4$ witness |
| `Papers/arxiv_2111_11006.lean` | Root umbrella module re-exporting `Products`, `CoronaJoin`, and `SubdivisionVertexJoin` |

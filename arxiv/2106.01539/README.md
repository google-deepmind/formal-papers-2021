# Perfect Roman Domination in Middle Graphs (`arXiv:2106.01539v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kijung Kim, *"Perfect Roman domination in middle graphs"* (`arXiv:2106.01539v1`), proving every compiled definition, proposition, structural claim, and theorem of `main.tex` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

## Source & Attribution

- **Title**: *Perfect Roman domination in middle graphs*
- **Author(s)**: Kijung Kim
- **Copyright**: Copyright © 2021 Kijung Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.01539 (`arXiv:2106.01539v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axioms**: Every theorem in `Papers/arxiv_2106_01539/` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Source Coverage**: All definitions and compiled results of `main.tex` (Sections 1–2, Theorem 1.1, Proposition 2.1, Theorem 2.1 with Claims 1–6, Proposition 2.2, and Proposition 2.3) are formalized faithfully on canonical `SimpleGraph` carriers (`SimpleGraph.middleGraph`, `SimpleGraph.IsRomanDomination`, `SimpleGraph.IsPerfectRomanDomination`, `SimpleGraph.pathGraph`, `SimpleGraph.cycleGraph`).
- **Statement Discrepancy & Repair**: In `main.tex` Theorem 2.1 (L168–173), literal condition `(i)` omits the restriction to edges outside $E_2$, making both directions of the literal equivalence false on finite graphs (`pathGraph 3` for `→` and `wheelFourGraph` for `←`). Both counterexamples and the sharp repaired equivalence `(i') ∧ (ii)` are formally proved in `Characterization.lean`, and the downstream cycle characterization (`Proposition 2.3`) is proved cleanly from the repaired theorem. See [Formalization Notes](#formalization-notes) for full details.
- **Open Problems**: Section 2 concludes with two unproved research questions (`Problem 2.1` for $K_{m,n}$ and `Problem 2.2` for $K_n$, `main.tex` L344–351), which are open problems rather than theorems.

## Module Inventory

All declarations reside strictly in `namespace Papers.arxiv_2106_01539`.

| Module | Source Correspondence (`main.tex`) | Primary Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2106_01539/Defs.lean) | §1–§2 definitions, Theorem 1.1 (L129–132) | `IsMiddleRomanDom`, `IsPerfectMiddleRomanDom`, `isMiddleRomanDom_iff_isRomanDomination`, `isPerfectMiddleRomanDom_iff_isPerfectRomanDomination`, `vertexLevel`, `edgeLevel`, `middleWeight`, `middleRomanDomNumber`, `perfectMiddleRomanDomNumber`, `IsMinMiddleRomanDom`, `IsMinPerfectMiddleRomanDom`, `deleteVertices`, `middleRomanDomNumber_eq_card`, `romanDominationNumber_middleGraph` |
| [Components.lean](Papers/arxiv_2106_01539/Components.lean) | Proposition 2.1 (L159–162), component reduction (L176–177) | `isPerfectRomanDomination_sum_iff`, `perfectRomanDominationNumber_sum`, `perfectRomanDominationNumber_sigmaGraph`, `perfectRomanDominationNumber_eq_sum_connectedComponents`, `middleGraphSumIso`, `middleGraphSigmaIso`, `middleGraphConnectedComponentsIso`, `perfectMiddleRomanDomNumber_eq_sum_connectedComponents` |
| [Characterization.lean](Papers/arxiv_2106_01539/Characterization.lean) | Theorem 2.1 (L168–276), Claims 1–6 | `restrictDeleteVertices`, `restrictDeleteVertices_isMiddleRomanDom`, `restrictDeleteVertices_weight_add_le`, `claim1_vertexLevel_two_eq_empty` .. `claim6_deleteVertices_edgeLevel_two_eq_bot`, `middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff`, `wheelFourGraph`, `literal_thm_forward_counterexample_pathGraph_three`, `literal_thm_backward_counterexample_wheelFourGraph` |
| [PathGraph.lean](Papers/arxiv_2106_01539/PathGraph.lean) | Proposition 2.2 (L282–310), single-edge extension (L330–336) | `pathEdgeEquiv`, `pathPMRDF`, `pathPMRDF_isPerfectMiddleRomanDom`, `pathPMRDF_weight`, `pathPMRDF_eq_one_endpoints`, `perfectMiddleRomanDomNumber_pathGraph`, `addSingleEdge`, `isPerfectMiddleRomanDom_addSingleEdge`, `perfectMiddleRomanDomNumber_cycleGraph_le_add_one` |
| [CycleGraph.lean](Papers/arxiv_2106_01539/CycleGraph.lean) | Proposition 2.3 (L316–337) | `cycleDeleteTwoIsoPath`, `cyclePMRDF`, `cyclePMRDF_isPerfectMiddleRomanDom`, `cyclePMRDF_weight`, `perfectMiddleRomanDomNumber_cycleGraph_of_dvd`, `middleRomanDomNumber_cycleGraph_ne_perfectMiddleRomanDomNumber_of_not_dvd`, `perfectMiddleRomanDomNumber_cycleGraph_of_not_dvd`, `perfectMiddleRomanDomNumber_cycleGraph` |

## Formalization Notes

All notes below pertain strictly to the compiled source `main.tex` (`arXiv:2106.01539v1`), and every counterexample and repaired theorem is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Theorem 2.1 (`main.tex` L168–173): Restriction to Non-$E_2$ Incident Edges in Condition (i)

- **Compiled source statement** (`main.tex` L170–172):
  > $\gamma_R^\star(G) = \gamma_{pR}^\star(G)$ if and only if there exists a $\gamma_R^\star(G)$-function such that
  > (i) vertices incident to edges in $E_2$ are adjacent to vertices in $V_1$ and
  > (ii) $G - \{u, v \in V(G) \mid uv \in E_2\}$ is an empty graph.

- **Discrepancy**: In the paper's proof of Claim 5 (`main.tex` L255–260), the author takes an edge $e = uv \in E_2$ and another neighbor $w$ of $u$ such that $uw \in E_0$ (i.e., $uw \notin E_2$), and proves $w \in V_1$. This proves the universal conditional property "(i') every vertex $w$ adjacent to an endpoint $u$ of $e \in E_2$ via an edge $uw \neq e$ belongs to $V_1$", rather than the existential claim that every endpoint $u$ of $e \in E_2$ must have a neighbor in $V_1$. Consequently, both directions of the literal equivalence in Theorem 2.1 admit finite counterexamples:
  1. **Forward direction (`→`)**: On the 3-vertex path $P_3$ (`SimpleGraph.pathGraph 3`), $\gamma_R^\star(P_3) = \gamma_{pR}^\star(P_3) = 3$. However, any minimizing MRDF $f$ satisfying `(ii)` assigns weight `2` to one edge (say $v_1 v_2$), leaving the degree-1 endpoint $v_2$ with no neighbor other than $v_1 \in V_0$, so $v_2$ has no neighbor in $V_1$. Formulated and proved in `Papers.arxiv_2106_01539.literal_thm_forward_counterexample_pathGraph_three` (`Characterization.lean`).
  2. **Backward direction (`←`)**: On the 4-wheel graph $W_4$ (`Papers.arxiv_2106_01539.wheelFourGraph` on `Fin 5`, formed by the 4-cycle $0-1-2-3-0$ plus hub $4$), the labeling $f(01) = f(23) = 2$, $f(4) = 1$, and $0$ elsewhere is a $\gamma_R^\star(W_4)$-function of weight $5$ satisfying literal `(i)` (every vertex in $\{0,1,2,3\}$ is adjacent to $4 \in V_1$) and `(ii)` ($W_4 - \{0,1,2,3\} \cong K_1$ is edgeless). Yet $f$ is not a PMRDF (the edges $12$ and $30$ in $E_0$ are each adjacent to two edges in $E_2$), and in fact $\gamma_R^\star(W_4) \ne \gamma_{pR}^\star(W_4)$. Proved in `Papers.arxiv_2106_01539.literal_thm_backward_counterexample_wheelFourGraph` (`Characterization.lean`).

- **Sharp repair**: Replacing `(i)` with `(i')`:
  $$\forall e \in E_2,\ \forall u \in e,\ \forall w \in V(G),\ u w \in E(G) \setminus \{e\} \implies w \in V_1$$
  makes the equivalence hold verbatim for every finite graph $G$, proved in `Papers.arxiv_2106_01539.middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff` (`Characterization.lean`).

### 2. Tacit Conventions and Proof Clarifications

- **Claim 2, Case 1 (`main.tex` L204–211)**: When $e = uv \in E_1$ with $u, v \in V_0$, the dominating edges $e_1 = u u' \in E_2$ and $e_2 = v v' \in E_2$ may share their second endpoint ($u' = v'$). The vertex-deletion argument remains valid because the deleted vertex set $S = \{u, u', v, v'\}$ has cardinality at most $4$ while $\{e, e_1, e_2\}$ are three distinct deleted edges of total weight $1 + 2 + 2 = 5$, and pushing bridge-edge weights onto surviving neighbors (`restrictDeleteVertices`) preserves the MRDF property even if $u'$ or $v'$ has another incident edge in $E_2$ going out of $S$.
- **Proposition 2.3 (`main.tex` L316–337)**: A simple cycle $C_n$ is standardly defined for $n \ge 3$ (while Mathlib's `SimpleGraph.cycleGraph n` has no edges for $n = 1$ and a single edge for $n = 2$, yielding $\gamma_{pR}^\star(\text{cycleGraph } 1) = 1$ and $\gamma_{pR}^\star(\text{cycleGraph } 2) = 2$). Moreover, in `main.tex` L325–335, the $3 \nmid n$ proof invokes Theorem 2.1 and projects onto $C_n - \{v_{n-1}, v_n\} \cong P_{n-2}$. Using the repaired condition `(i') ∧ (ii)` from `middleRomanDomNumber_eq_perfectMiddleRomanDomNumber_iff`, `CycleGraph.lean` establishes $\gamma_R^\star(C_n) \ne \gamma_{pR}^\star(C_n)$ directly for all $n \ge 3$ with $3 \nmid n$ by bipartite edge double-counting between $S$ and $V_1$ (`middleRomanDomNumber_cycleGraph_ne_perfectMiddleRomanDomNumber_of_not_dvd`).

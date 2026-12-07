# Anti Tai Mapping for Unordered Labeled Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Mislav Blažević, Stefan Canzar, Khaled Elbassioni, and Domagoj Matijević, *Anti Tai Mapping for Unordered Labeled Trees* (`arXiv:2107.08292`), formalizing all definitions, structural lemmas, dynamic programming algorithms, and DAG generalizations from the paper on top of `Mathlib`, `Cslib`, and `PaperLib`.

## Source & Attribution

- **Title**: *Anti Tai Mapping for Unordered Labeled Trees*
- **Author(s)**: Mislav Blažević, Stefan Canzar, Khaled Elbassioni, Domagoj Matijević
- **Copyright**: Copyright © 2021 Mislav Blažević, Stefan Canzar, Khaled Elbassioni, Domagoj Matijević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.08292 (`arXiv:2107.08292v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live under `namespace Papers.arxiv_2107_08292` and are re-exported by `Papers/arxiv_2107_08292.lean`:

| Module | Contents |
|---|---|
| `Papers/arxiv_2107_08292/Defs.lean` | Core definitions of Tai mappings (Equations (1)–(2)), anti Tai mappings (Equation (4)), si-antimatchings (Equation (5)), conflict graph `antiTaiGraphOn`, QSTAB clique inequality, rooted-tree path intervals, side-children, and lowest ancestor `lowestAncestorOnPath`. |
| `Papers/arxiv_2107_08292/Decomposition.lean` | Lemmas 2.1–2.4, Theorem 2.1 (including strengthened decomposition `decomposition_theorem_strong`), Theorem 2.2 (literal counterexample `thm2_literal_counterexample`, sharp repaired equivalence `thm2_repaired`, and equivalence-class order proposition `path_equiv_class_order`). |
| `Papers/arxiv_2107_08292/SiAntimatchingDP.lean` | Dynamic programming tables for Section 2.3: both the literal recurrence (`alphaSum₁`/`alphaSum₂`, `siDPLiteralAux`/`siDPLiteralOpt`), the half-repaired recurrence (`siDPHalfMaxStrictAux`), and the sharp repaired recurrence (`alphaMax₁`/`alphaMax₂`, `siDPAux`/`siDPOpt`). |
| `Papers/arxiv_2107_08292/SiAntimatchingOptimality.lean` | Full soundness and optimality proof for the sharp repaired dynamic program of Theorem 2.3 (`thmdp_repaired`). |
| `Papers/arxiv_2107_08292/SiAntimatchingCounterexamples.lean` | Strictly positive integer-weighted counterexamples showing both directions of the literal Theorem 2.3 recurrence fail (`thmdp_literal_gt_opt_counterexample`, `thmdp_literal_lt_opt_counterexample`). |
| `Papers/arxiv_2107_08292/AntiTaiDP.lean` | Theorem 3.1 (optimal path-tree anti Tai mapping DP `gammaDP`, `maxWeightAntiTaiPathSubtree_eq_gammaDP`, `thmopt_pathTree`) and Corollary 3.1 (alternating general-tree lower bound `antiTaiLowerDPOpt_le_maxWeightAntiTai`). |
| `Papers/arxiv_2107_08292/DAG.lean` | Section 3.2 DAG reachability partial order, topological orderings, Observation 3.1 (`deltaDP`, `dag_lowerbound`), and Observation 3.2 (`dagStrictProduct`, `isDagAntiTaiMapping_iff_isAntichain_dagStrictProduct`, `dag_antichain`). |
| `Papers/arxiv_2107_08292/Witnesses.lean` | Non-degenerate intended-domain joint non-vacuity witnesses on a 4-vertex branching depth-2 tree (`branchTree4`) and a 4-vertex non-tree diamond DAG (`diamondDag4`) paired with a 3-vertex chain DAG (`chainDag3`). |

## Mapping from Paper Results to Lean 4

| Paper Item (`main.tex`) | Lean 4 Declaration (`Papers.arxiv_2107_08292.*`) | Module |
|---|---|---|
| Equations (1)–(2): Tai mapping equivalence (`main.tex:152-163`) | `IsTaiMappingEq1`, `IsTaiMapping`, `isTaiMapping_iff_eq1` | `Defs.lean` |
| Equation (4) & conflict graph `G` (`main.tex:178-185`) | `IsAntiTaiMapping`, `antiTaiGraphOn`, `isIndepSet_antiTaiGraphOn_iff`, `isClique_antiTaiGraphOn_iff`, `card_inter_le_one_of_isTaiMappingOn_of_isAntiTaiMappingOn` | `Defs.lean` |
| Equation (5) & Definition 2.1: si-antimatching (`main.tex:192-213`) | `IsSiAntimatching`, `IsSiAntimatching.toAntiTaiMapping` | `Defs.lean` |
| Lemma 2.1 (`lm:antichain`, `main.tex:238-249`) | `antichain_sdiff_maximalPath` | `Decomposition.lean` |
| Lemma 2.2 (`lm:antichain2path`, `main.tex:250-259`) | `exists_rootToLeafPath_image_antichain` | `Decomposition.lean` |
| Lemma 2.3 (`lm2:antichain2path`, `main.tex:269-283`) | `exists_maximalPath_image_sdiff_on_path` | `Decomposition.lean` |
| Theorem 2.1 (`decomposition_theorem`, `main.tex:293-297`) | `decomposition_theorem`, `decomposition_theorem_strong` | `Decomposition.lean` |
| Definition 2.2 & `L(x)` (`main.tex:302-308`) | `equivClassOnPath`, `lowestAncImage` | `Decomposition.lean` |
| Theorem 2.2 (`thm2`, `main.tex:310-326`) | `thm2_literal_counterexample`, `thm2_repaired` (see Formalization Notes) | `Decomposition.lean` |
| Unnumbered equivalence-class order proposition (`main.tex:346-349`) | `path_equiv_class_order` | `Decomposition.lean` |
| Lemma 2.4 (`wlogl`, `main.tex:366-372`) | `wlogl_exists_lowestAncestor_lt_min` | `Decomposition.lean` |
| Theorem 2.3 (`thmdp`, `main.tex:375-385`) | `thmdp_literal_gt_opt_counterexample`, `thmdp_literal_lt_opt_counterexample`, `thmdp_repaired` (see Formalization Notes) | `SiAntimatching{DP,Optimality,Counterexamples}.lean` |
| Theorem 3.1 (`thmopt`, `main.tex:395-410`) | `gammaDP`, `maxWeightAntiTaiPathSubtree_eq_gammaDP`, `thmopt_pathTree` | `AntiTaiDP.lean` |
| Corollary 3.1 (`mainc`, `main.tex:417-422`) | `antiTaiLowerDPAux`, `antiTaiLowerDPOpt`, `antiTaiLowerDPOpt_le_maxWeightAntiTai` | `AntiTaiDP.lean` |
| Observation 3.1 (`tm:DAG_lowerbound`, `main.tex:434-438`) | `deltaDP`, `dag_lowerbound` | `DAG.lean` |
| Observation 3.2 (`tm:DAG_antichain`, `main.tex:441-444`) | `dagStrictProduct`, `dagStrictProduct_transitive`, `dagStrictProduct_acyclic`, `isDagAntiTaiMapping_iff_isAntichain_dagStrictProduct`, `dag_antichain` | `DAG.lean` |

## Upstream Libraries Used

- **`PaperLib`**: `PaperLib.Combinatorics.SimpleGraph.RootedTree` (`SimpleGraph.IsTree.IsAncestor`, `IsChild`, `treeParent`, `children`, `sector`, `vertexLength`, `mem_sector_ne_iff_existsUnique_child`, `disjoint_sector_of_isChild_ne`) and `PaperLib.Combinatorics.SimpleGraph.RootedTreePoset` (`SimpleGraph.IsTree.isPartialOrder_isAncestor`).
- **`Cslib`**: `Cslib.Foundations.Relation.Defs` (`Relation.Acyclic`).
- **`Mathlib`**: `SimpleGraph.IsTree`, `SimpleGraph.pathGraph`, `SimpleGraph.isTree_pathGraph_add_one`, `SimpleGraph.IsIndepSet`, `SimpleGraph.IsClique`, `Digraph`, `IsAntichain`, `Relation.ReflTransGen`, `Relation.TransGen`.

## Formalization Notes

During formalization of `arXiv:2107.08292`, two statements in Section 2 required small, natural strengthenings/adjustments to hold verbatim in full generality. In both cases, we formalize a concrete counterexample to the literal formulation together with the sharp repaired statement and all downstream consequences.

1. **Theorem 2.2 (`thm2`, `main.tex:310-326`)**:
   - In the literal statement, the forward implication $l(b_i) < x \implies u \le v$ (for all $u \in M(B_i)$ and $v \in L(x)$) can fail for an arbitrary decomposition $(P_1^M, A_1)$ and $(P_2^M, A_2)$ when some $w \in A_2 = M(P_1^M)$ lies on $P_2$ strictly above some $u \in P_2^M = M(A_1)$ (so $w \sim u$ holds with $w < u$, making $l(w) = w < u$).
   - **Concrete counterexample**: `Papers.arxiv_2107_08292.thm2_literal_counterexample` on the 3-vertex cherry tree `cherryTree3` and the 2-vertex path `pathGraph 2`, with $M = \{(1, 0), (2, 1)\}$, $P_1 = \{0, 1\}$, and $P_2 = \{0, 1\}$: here $l(2) = 0 < 1$, yet $u = 1 \in M(\{2\})$ and $v = l(0) = 0 \in L(1)$ satisfy $u \not\le v$.
   - **Sharp repair**: Requiring that no $w \in M(P_1^M)$ is a strict ancestor of any $u \in M(A_1)$ in $T_2$ makes both directions of Theorem 2.2 (`Papers.arxiv_2107_08292.thm2_repaired`) and the unnumbered equivalence-class order proposition at `main.tex:346-349` (`Papers.arxiv_2107_08292.path_equiv_class_order`) hold without exception. Moreover, `Papers.arxiv_2107_08292.decomposition_theorem_strong` shows that every si-antimatching admits a decomposition satisfying this condition.

2. **Theorem 2.3 (`thmdp`, `main.tex:375-385`)**:
   - Two details in the literal dynamic programming formula cause both directions of the stated equality to fail on strictly positive integer weights:
     1. *Vertex weights inside $\alpha(x, v, v')$*: Weighting each vertex $y \in \tau(x)$ by $\sum_{z \in [v, v']} w(y, z)$ implicitly allows mapping the same vertex $y$ to multiple comparable vertices $z_1 < z_2$ on $[v, v']$, which violates Equation (5) (`main.tex:193`) since $y \sim y$ while $z_1 \sim z_2$. In `Papers.arxiv_2107_08292.thmdp_literal_gt_opt_counterexample` (on `cherryTree3` vs. `pathGraph 2` with constant positive weights $w \equiv 1$), the maximum si-antimatching weight is $2$ while the literal DP evaluates to at least $4$.
     2. *Exclusion of $v' = v$ in the recursive branch*: Restricting $v' \in \tau(v) \setminus \{v\}$ excludes optimal si-antimatchings whose peeled image $M(G)$ consists solely of the single vertex $\{v\}$ (so $q_r = v$). In `Papers.arxiv_2107_08292.thmdp_literal_lt_opt_counterexample` (on `cherryTree3` vs. `cherryTree3` with strictly positive weights `cherryCounterWeight` taking value $100$ on $\{(1,0), (2,1), (2,2)\}$ and $1$ elsewhere), the valid si-antimatching $\{(1,0), (2,1), (2,2)\}$ has weight $300$, whereas the literal DP evaluates to $202$ and even the partially repaired DP fixing only $\alpha$ while keeping $v' \in \tau(v) \setminus \{v\}$ (`siDPHalfMaxStrictAux`) evaluates to at most $200$.
   - **Sharp repair**: Replacing $\sum_{z \in [v, v']} w(y, z)$ by $\max_{z \in [v, v']} w(y, z)$ (`alphaMax₁`, `alphaMax₂`) and ranging $v'$ over all of $\tau(v)$ (`siDPAux`, `siDPOpt`; termination is still strictly decreasing in $|\tau(u)| + |\tau(v)|$ because $u' \in \tau(u) \setminus \{u\}$) yields exact equality for all finite rooted trees and weights in `Papers.arxiv_2107_08292.thmdp_repaired`. Note that in Corollary 3.1 (`mainc`, `main.tex:417-422`), where only a lower bound is claimed and $\gamma$ computes genuine anti Tai mappings, the literal recurrence as stated in the paper holds verbatim (`Papers.arxiv_2107_08292.antiTaiLowerDPOpt_le_maxWeightAntiTai`).

3. **Minor notational slips in `main.tex`** (handled transparently in the formalization):
   - At `main.tex:164`, the weight sum is written $\sum_{(x, y) \in M} w(u, v)$ instead of $\sum_{(x, y) \in M} w(x, y)$.
   - In Definition 2.1 (`main.tex:212`), the pair of edges is lettered $(x, x'), (y, y') \in V_1 \times V_2$ with $x \sim x' \iff y \not\sim y'$, whereas Equation (5) (`main.tex:191-194`) and all proofs in Section 2 use the standard pairing $(x, y), (x', y') \in V_1 \times V_2$ with $x \sim x' \iff y \not\sim y'$.

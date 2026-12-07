# A Branch-and-price procedure for clustering data that are graph connected (`arXiv:2104.05454v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, integer and linear programming formulations,
pricing subproblems, polyhedral relaxations, valid inequalities, separation and contraction
algorithms, Ryan–Foster branch-and-price framework, and MILP-relaxed matheuristic from
`arXiv:2104.05454v1` (`https://arxiv.org/abs/2104.05454`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Stefano Benati, Diego Ponce, Justo Puerto, and Antonio M. Rodríguez-Chía,
*"A Branch-and-price procedure for clustering data that are graph connected"*,
`arXiv:2104.05454v1` (`https://arxiv.org/abs/2104.05454`).

During the Lean 4 formalization of `main.tex` under standard Lean
axioms, four statement discrepancies were identified in the compiled source. For each item below,
both a counterexample to the literal formula on genuine graph/partition carriers (satisfying the
paper's standing assumptions $c_{ii} = 0$ and $c_{ij} = c_{ji}$) and the corresponding repaired
statement are formalized and proved in `Papers/arxiv_2104_05454/`.

---

### 1. Flow Conservation Coefficient $(n - 2)$ in $\mathbf{(F_{flow})}$ (`main.tex`, Section 3.1, line 420, Eq. `\eqref{f2:1}`)

#### Source statement
In Section 3.1 (``), formulation $\mathbf{(F_{flow})}$ states the flow
conservation inequality (``, `main.tex` line 420) for $n = \lvert V \rvert$ as
$$\sum_{i \in V : (i, k) \in A} f_{ik} - \sum_{i \in V : (k, i) \in A} f_{ki}
  \ge x_k + (n - 2)(x_j - 1), \qquad \forall k, j \in V : j > k,$$
with the accompanying explanation (`main.tex` lines 433–434) that the vertex of $S$ with greatest
index serves as the flow source sending $\lvert S \rvert - 1$ units of flow to the remaining
vertices of $S$.

#### Discrepancy and counterexample
Suppose $S \subsetneq V$ is a connected cluster of cardinality $\lvert S \rvert = n - 1$ whose
omitted vertex is the global maximum $j_{\max} = \max V$, and let $k = \max S < j_{\max}$ be the
source vertex inside $S$ (so $x_k = 1$ and $x_{j_{\max}} = 0$). Summing flow conservation over
$u \in S \setminus \{k\}$ gives at least $n - 2$ units of net inflow into $S \setminus \{k\}$.
Since all flow is supported inside $S$ by `\eqref{f2:3}` (`f_{uv} = 0` outside $S$), conservation
of total flow across $S$ forces the net inflow at the source $k$ to be at most $-(n - 2)$. However,
instantiating `\eqref{f2:1}` at $(k, j_{\max})$ requires net inflow at $k$ to be at least
$$1 + (n - 2)(0 - 1) = 3 - n,$$
which contradicts $-(n - 2) < 3 - n$ for every $n \ge 2$ (`-(n - 2) = 2 - n < 3 - n`).

- Literal formulation: `Papers.arxiv_2104_05454.IsFlowSolOrig` (`PricingFlow.lean`)
- Formalized counterexamples (`PricingFlow.lean`):
  - `Papers.arxiv_2104_05454.not_isFlowSolOrig_fin_two_singleton` ($n = 2$, $S = \{0\}$ on any
    graph over `Fin 2`)
  - `Papers.arxiv_2104_05454.not_isFlowSolOrig_fin_three_pair` ($n = 3$, connected pair
    $S = \{0, 1\}$ on `⊤ : SimpleGraph (Fin 3)`)

#### Amended statement
Replacing $(n - 2)(x_j - 1)$ with $(n - 1)(x_j - 1)$ yields the sharp big-$M$ activation bound
$1 + (n - 1)(0 - 1) = -(n - 2)$ at the source vertex when $\lvert S \rvert = n - 1$:
- Amended formulation: `Papers.arxiv_2104_05454.IsFlowSol` (`PricingFlow.lean`)
- Exact characterization and `MGCSC` optimality equivalence:
  `Papers.arxiv_2104_05454.connected_induce_iff_exists_isFlowSol_and_validIneqs` and
  `Papers.arxiv_2104_05454.isMGCSCOptimal_iff_isFlowSol` (`PricingFlow.lean`).

---

### 2. Missing $+\,\pi^h_j$ Term in Subroutine `SHRINK` (`main.tex`, Section 4.1, line 632, Algorithm 3 ``)

#### Source statement
In Section 4.1, Algorithm 3 (`Subroutine SHRINK`, ``, `main.tex` lines 624–642)
contracts two adjacent supernodes $i, j \in V^h$ into $i$, deletes $j$ from $V^{h+1}$, updates
supernode costs in Step 4 (`main.tex` line 632) via
$$\pi^{h+1}_i \gets \pi^h_i + c^h_{ij},$$
and sets $f(V^{h+1}) \gets \sum_{k \in V^{h+1}} \pi^{h+1}_k$ in Step 9 (`main.tex` line 638) to
track the partition objective (and $\min_{k \in V^{h+1}} \pi^{h+1}_k$ for `MGCSC`, `main.tex`
line 621).

#### Discrepancy and counterexample
When $j$ already represents a contracted cluster of cardinality at least $2$ with non-zero internal
clique cost $\pi^h_j \ne 0$, deleting $j$ from $V^{h+1}$ while setting
$\pi^{h+1}_i \gets \pi^h_i + c^h_{ij}$ drops the internal cost $\pi^h_j$ of supernode $j$ from
both $\pi^{h+1}_i$ and $f(V^{h+1}) = \sum_{k \in V^{h+1}} \pi^{h+1}_k$. Because the partition cost
of merging disjoint clusters $A$ and $B$ is $c(A \cup B) = c(A) + c(B) + c(A, B)$, omitting
$\pi^h_j = c(B)$ causes $f(V^{h+1})$ to diverge from the actual `GCCP` cost of the contracted
partition after two contractions. (Additionally, in Steps 5–7, non-adjacent pairs $(i, k)$ with
$e_{jk} \in E^h$ and $e_{ik} \notin E^h$ must initialize $c^h_{ik} = 0$ before adding $c^h_{jk}$,
and the loop index $k$ ranges over $V^h \setminus \{i, j\}$ so the contracted edge $e_{ji}$ is not
re-inserted as a self-loop $(i, i)$.)

- Literal Step 4 update: `Papers.arxiv_2104_05454.shrinkStepOrig` (`RandomShrink.lean`)
- Formalized counterexample (`RandomShrink.lean`):
  `Papers.arxiv_2104_05454.shrinkStepOrig_fin3_counterexample` on `⊤ : SimpleGraph (Fin 3)` with
  symmetric zero-diagonal costs ($c_{ii} = 0$ and $c_{ij} = -1$ for $i \ne j$), first merging
  $\{1\}$ and $\{2\}$ ($\pi_{\{1, 2\}} = -1$) and then merging $\{0\}$ with $\{1, 2\}$, where
  `shrinkStepOrig` computes objective $-2$ while the true `gccpCost` of $\{\{0, 1, 2\}\}$ is $-3$.

#### Amended statement
Updating the merged supernode cost via $\pi^{h+1}_i \gets \pi^h_i + \pi^h_j + c^h_{ij}$ preserves
both cluster-level and global `GCCP`/`MGCSC` objectives across arbitrary contraction sequences:
- Repaired step: `Papers.arxiv_2104_05454.shrinkStep` (`RandomShrink.lean`)
- Proved invariants: `Papers.arxiv_2104_05454.shrinkStep_isGCCPConsistent`,
  `Papers.arxiv_2104_05454.shrinkStep_gccpCost`, and
  `Papers.arxiv_2104_05454.shrinkStep_isMGCSCConsistent` (`RandomShrink.lean`).

---

### 3. Singleton-and-Pair Column Pool Sufficiency at Compatible Ryan–Foster Nodes (`main.tex`, Section 5.3, lines 742–751, Proposition)

#### Source statement
In Section 5.3 (`Farkas pricing`, `main.tex` lines 742–744), the Proposition states:
> *"Assume that one initializes the pool of columns with all the singletons $y_{\{i\}}$ for all
> $i \in V$ and all pairs $y_{\{i, j\}}$ for all $i, j \in V$. Then, if the R-F branching leads to
> a node with compatible conditions GCCP is always feasible."*

#### Discrepancy and counterexample
At a Ryan–Foster node, each right-branch ancestor constraint $(i_1, i_2) \in \mathrm{samePairs}$
restricts feasible node columns $S$ to satisfy $i_1 \in S \leftrightarrow i_2 \in S$ (`main.tex`
lines 717, 721–723). When two right-branch constraints transitively merge three vertices — for
instance $\mathrm{samePairs} = \{(0, 1), (1, 2)\}$ and $\mathrm{diffPairs} = \emptyset$ on the
complete graph $K_3$ over `Fin 3` (where every singleton and pair is already graph-connected
without needing fictitious edges) — the node conditions are compatible, as the partition
$\{\{0, 1, 2\}\}$ satisfies every branching constraint. However, any cluster $S$ satisfying
$(0 \in S \leftrightarrow 1 \in S) \land (1 \in S \leftrightarrow 2 \in S)$ is either $\emptyset$
or $\{0, 1, 2\}$ of cardinality $3$, so no singleton or pair column is admissible at that node and
the restricted master problem over singletons and pairs alone has empty feasible region.

- Formalized counterexample (`BranchAndPrice.lean`):
  `Papers.arxiv_2104_05454.farkas_singleton_pairs_fin3_counterexample` on
  `⊤ : SimpleGraph (Fin 3)` at `farkasCounterexampleNode = ⟨{(0, 1), (1, 2)}, ∅⟩`.

#### Amended statements
Both exact repairs corresponding to the Proposition and its proof discussion are proved in
`BranchAndPrice.lean`:
1. **Exact characterization for singleton-and-pair pools**:
   `Papers.arxiv_2104_05454.singletonPairs_feasible_iff_eqvClass_card_le_two` proves that the
   pool of singletons and pairs (on the complete graph with fictitious edges) admits a feasible
   restricted master solution at `node` if and only if `node` is compatible and every equivalence
   class generated by `samePairs` has cardinality at most $2$.
2. **General pool sufficiency via equivalence-class columns and big-$M$ suboptimality**:
   `Papers.arxiv_2104_05454.eqvClassPool_feasible_of_compatible` proves that including the
   equivalence-class columns of `samePairs` guarantees restricted master feasibility at every
   compatible Ryan–Foster node without size restriction, and
   `Papers.arxiv_2104_05454.penalizedGCCPCost_strict_suboptimal_of_not_connected` proves the
   accompanying big-$M$ penalty claim (`main.tex` lines 747–748) that any partition using a
   disconnected cluster is strictly suboptimal whenever $M$ exceeds the total negative off-diagonal
   cost magnitude.

---

### 4. Orientation of Symmetry-Breaking Valid Inequality for $\mathbf{(F^0_{MTZ})}$ (`main.tex`, Appendix B.3, lines 2109 and 2116–2117, Eq. `\eqref{f3:5}`)

#### Source statement
In Appendix B.3 (``, `main.tex` lines 2108–2117), the valid inequality
`\eqref{f3:5}` for the auxiliary-node arborescence formulation $\mathbf{(F^0_{MTZ})}$ is written as
$$t_{0j} + z_{ij} \le x_j, \qquad \forall (i, j) \in A : i < j,$$
followed by the claim (`main.tex` lines 2116–2117):
> *"Constraints \eqref{f3:5} establish that the fictitious node is connected with the node of the
> greatest index of $S$, therefore they break up symmetric optimal solutions."*

#### Discrepancy and counterexample
For any connected cluster $S$ of cardinality at least $2$ containing an edge between $i < j$ in
$S$, we have $x_i = x_j = 1$ and $z_{ij} = x_i x_j = 1$. If the auxiliary node $0$ connects to the
greatest-index vertex $j = \max S$ ($t_{0j} = 1$) and $(i, j) \in A$ with $i \in S$ and $i < j$,
then the literal left-hand side of `\eqref{f3:5}` evaluates to $t_{0j} + z_{ij} = 1 + 1 = 2 > 1 =
x_j$, rejecting the intended greatest-index root and instead forcing $t_{0j} = 0$ for every larger
adjacent index (selecting the minimum index when $S$ is a clique). Furthermore, if $\max S$ is not
directly adjacent in $A$ to every $i \in S \setminus \{\max S\}$, indexing only over $(i, j) \in A$
need not constrain non-adjacent smaller vertices.

- Literal inequality: `Papers.arxiv_2104_05454.SatisfiesLiteralAuxMTZSymBreak`
  (`PricingMTZ.lean`)
- Formalized counterexamples (`PricingMTZ.lean`):
  - `Papers.arxiv_2104_05454.exists_isAuxMTZSol_fin2_root_max_violates_literal` (on $K_2$ over
    `Fin 2` with $S = \{0, 1\}$, rooting at $\max S = 1$ is a valid $\mathbf{(F^0_{MTZ})}$ solution
    that violates literal `\eqref{f3:5}`)
  - `Papers.arxiv_2104_05454.literalAuxMTZSymBreak_fin2_forces_min` (literal `\eqref{f3:5}` on
    $K_2$ forces $t_{0,1} = 0$ and $t_{0,0} = 1$, i.e., the minimum index rather than greatest)

#### Amended statement
Replacing $t_{0j} \dots \le x_j$ with $t_{0i} + z_{ij} \le x_i$ for all $i < j$ forbids rooting at
any $i \in S$ whenever some $j > i$ also belongs to $S$, uniquely selecting $r = \max S$ for every
nonempty connected cluster $S$:
- Amended inequality: `Papers.arxiv_2104_05454.SatisfiesRepairedAuxMTZSymBreak`
  (`PricingMTZ.lean`)
- Exact soundness and uniqueness of greatest-index root:
  `Papers.arxiv_2104_05454.repairedAuxMTZSymBreak_root_eq_max` and
  `Papers.arxiv_2104_05454.nonempty_and_connected_induce_iff_exists_isAuxMTZSol_repaired`
  (`PricingMTZ.lean`).

## Source & Attribution

- **Title**: *A Branch-and-price procedure for clustering data that are graph connected*
- **Author(s)**: Stefano Benati, Diego Ponce, Justo Puerto, Antonio M. Rodríguez-Chía
- **Copyright**: Copyright © 2021 Stefano Benati, Diego Ponce, Justo Puerto, Antonio M. Rodríguez-Chía (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.05454 (`arXiv:2104.05454`, formalized version `arXiv:2104.05454v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations reside inside `namespace Papers.arxiv_2104_05454` and are
  re-exported by `Papers/arxiv_2104_05454.lean`.
- **Canonical carriers**: Undirected connectivity graphs are modeled on `SimpleGraph V` and
  `G.induce`, directed pricing networks on `Digraph` / `SimpleGraph.toDigraph` and `Option V`,
  clustering partitions on `Finpartition (Finset.univ : Finset V)`, restricted LP relaxations and
  duals on `LinearProgramming.StandardForm` / `LinearProgramming.StrongDuality`, and shortest-path
  cut separation on `Quiver.shortestPathDist`.
- **Formalized sections**: Sections 2, 2.1, 2.2, 3, 3.1, 3.2, 3.3 (including Algorithms 1 and 2),
  4.1, 4.2 (including Algorithms 3 and 4), 5.1, 5.2, 5.3 (Proposition, counterexample, and sharp
  repairs), 5.4, Section 6.2 (root lower bound Remark), Section 6.4 (recombination matheuristic),
  Appendix A (A.1–A.2), and Appendix B (B.1–B.3).
- **Empirical boundary**: Empirical runtime and optimality-gap benchmark tables (Tables 1–7) and
  performance-profile plots (Figures 1–2) in Section 6 report numerical solver experiments in C /
  SCIP / CPLEX and Julia and are outside the scope of mathematical formalization.
- **Source statement discrepancies**: Four statement discrepancies in `arXiv:2104.05454v1`
  (Eq. `\eqref{f2:1}`, Algorithm 3 Step 4, the Section 5.3 Farkas pricing Proposition, and
  Eq. `\eqref{f3:5}`) are documented with compiling counterexamples and proved repairs in
  `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2104_05454/Defs.lean` | Sections 2, 2.1, 3 (intro) | `connectedClusters`, `IsConnectedPartition`, `clusterCost`, `orderedPairCost`, `crossClusterCost`, `gccpCost`, `IsOptimalGCCPPartition`, `exists_isOptimalGCCPPartition`, `mgcscObj`, `IsMGCSCOptimal`, `isMGCSCOptimal_top_iff` |
| `Papers/arxiv_2104_05454/MasterProblem.lean` | Sections 2.1, 2.2, 6.2 (Remark) | `IsMPFeasible`, `partitionToMP`, `mpToPartition`, `IsMPOptimal`, `isOptimalGCCPPartition_iff_isMPOptimal`, `IsRelaxedMPFeasible`, `IsRelaxedMPOptimal`, `IsDPOptimal`, `exists_isRelaxedMPOptimal_and_isDPOptimal`, `dualSlack_eq_reducedCost`, `isRelaxedMPOptimal_univ_of_nonneg_reducedCost`, `rootLowerBound_le_gccpCost` |
| `Papers/arxiv_2104_05454/PricingFlow.lean` | Section 3.1, Appendices A.1, B.1 | `bfsTreeFlow`, `IsFlowSolOrig`, `not_isFlowSolOrig_fin_three_pair`, `IsFlowSol`, `SatisfiesFlowValidIneqs`, `connected_induce_iff_exists_isFlowSol_and_validIneqs`, `isMGCSCOptimal_iff_isFlowSol`, `auxDigraph`, `IsAuxFlowSol`, `isMGCSCOptimal_iff_isAuxFlowSol` |
| `Papers/arxiv_2104_05454/PricingMTZ.lean` | Section 3.2, Appendices A.2, B.2, B.3 | `IsMTZSol`, `SatisfiesMTZValidIneqs`, `connected_induce_iff_exists_isMTZSol_and_validIneqs`, `isMGCSCOptimal_iff_exists_isMTZOptimal`, `IsAuxMTZSol`, `isMGCSCOptimal_iff_exists_isAuxMTZOptimal`, `SatisfiesLiteralAuxMTZSymBreak`, `SatisfiesRepairedAuxMTZSymBreak`, `repairedAuxMTZSymBreak_root_eq_max` |
| `Papers/arxiv_2104_05454/Relaxations.lean` | Section 3.3, Algorithm 2 | `SatisfiesCliqueIneqs`, `satisfiesCliqueIneqs_iff_eq_mul`, `exists_violated_cliqueIneq_iff`, `connCutLHS`, `connCutLHS_valid_of_satisfiesCliqueIneqs`, `lspDist`, `connected_induce_iff_forall_lspDist_eq_zero`, `connected_induce_activeSet_iff_forall_connCutLHS_nonneg` |
| `Papers/arxiv_2104_05454/RandomShrink.lean` | Section 4.1 (Algorithms 3–4), 5.1 | `ShrinkGraph`, `IsGCCPConsistent`, `IsMGCSCConsistent`, `shrinkStepOrig_fin3_counterexample`, `shrinkStep`, `shrinkStep_gccpCost`, `greedyShrink`, `greedyShrink_terminates_le_card`, `greedyShrink_locally_optimal`, `greedyShrink_valid_mp_columns` |
| `Papers/arxiv_2104_05454/Matheuristic.lean` | Sections 4.1, 4.2, 5.1, 6.4 | `updateEdgeWeights`, `edgeSelectProb`, `sum_edgeSelectProb_eq_one`, `edgeSelectProb_updateEdgeWeights_lt`, `multiStartRS`, `neg_reducedCost_of_reachable_initShrinkMGCSC`, `IsRestrictedMPOptimal`, `exists_isRestrictedMPOptimal_le_pool`, `matheuristic_strict_improvement_fin4` |
| `Papers/arxiv_2104_05454/BranchAndPrice.lean` | Algorithm 1, Sections 5.2, 5.3, 5.4 | `pairWeight`, `ryan_foster_integral_iff`, `exists_mostFractional_pair`, `RFNode`, `RespectsRFNode`, `respectsRFNode_branch_dichotomy`, `nodeCG_lowerBound_gccpCost`, `branchAndPrice_global_optimality`, `IsRFCompatible`, `farkas_singleton_pairs_fin3_counterexample`, `singletonPairs_feasible_iff_eqvClass_card_le_two`, `eqvClassPool_feasible_of_compatible`, `penalizedGCCPCost_strict_suboptimal_of_not_connected` |
| `Papers/arxiv_2104_05454/Examples.lean` | Sections 2–5 Concrete Instances | `pathGraph3`, `isOptimalGCCPPartition_pathGraph3_top`, `pathGraph3_master_and_dual_optimality`, `pathGraph3_pricing_all_formulations`, `pathGraph3_connectivity_cut_separation`, `pathGraph3_shrink_and_matheuristic_trajectory`, `pawGraph4`, `pawGraph4_fractional_branching_and_integrality_gap` |
| `Papers/arxiv_2104_05454.lean` | Umbrella Export | Public re-export of all nine modules under `Papers.arxiv_2104_05454` |

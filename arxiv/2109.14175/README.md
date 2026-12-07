# Cooperation Method of Connected and Automated Vehicles at Unsignalized Intersections (`arXiv:2109.14175v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical models, combinatorial
optimization problems, graph-based scheduling theory, continuous-time vehicle dynamics, and
distributed feedback controllers in *Cooperation Method of Connected and Automated Vehicles at
Unsignalized Intersections: Lane Changing and Arrival Scheduling* (`arXiv:2109.14175v1`).

## Formalization Notes

Source: Chaoyi Chen, Mengchi Cai, Jiawei Wang, Kai Li, Qing Xu, Jianqiang Wang, and Keqiang Li,
*"Cooperation Method of Connected and Automated Vehicles at Unsignalized Intersections: Lane
Changing and Arrival Scheduling"*, `arXiv:2109.14175v1`
(`bare_jrnl_v1.tex`).

Every mathematical statement or formula discrepancy recorded below refers to compiled text in
`arXiv:2109.14175v1` prior to `\end{document}` and is accompanied by both a compiled Lean 4
counterexample on canonical carriers satisfying the paper's standing assumptions and the repaired
statement proved under standard Lean axioms. Routine notation and exposition points are summarized
at the end under [Minor Notation and Exposition Notes](#minor-notation-and-exposition-notes).

---

### 1. Pairwise Layer-Exchange Condition in Minimum Clique Cover Scheduling (Lemma 1)

1. **Source location**: `bare_jrnl_v1.tex` (`arXiv:2109.14175v1`),
   Section IV-D (*Minimum Clique Cover Scheduling*), Lemma 1 (lines 926–929; used
   in Algorithm 2, line 947):
   > *"If the MCC method leads to an unfeasible solution, where CAVs $i$ and $j$ have conflicting
   > trajectories, exchanging the positions of $i$ and $j$ solves the conflict. The new solution is
   > also an MCC solution."*
2. **Statement discrepancy and counterexamples**:
   - In an ordered minimum clique cover $(V_1, \dots, V_k)$ of the coexisting undirected graph (CUG)
     $\overline{\mathcal{G}}_N$, exchanging a vehicle $i \in V_a$ with a vehicle $j \in V_b$
     replaces $V_a$ by $(V_a \setminus \{i\}) \cup \{j\}$ and $V_b$ by
     $(V_b \setminus \{j\}) \cup \{i\}$. For these two sets to remain cliques in
     $\overline{\mathcal{G}}_N$, $j$ must coexist with every member of $V_a \setminus \{i\}$ and $i$
     must coexist with every member of $V_b \setminus \{j\}$. Because reachability conflicts
     $\mathcal{R}$ (and diverging lane movements $\mathcal{D}$) depend on individual vehicle
     positions and turn intentions, two vehicles with a unidirectional conflict $(i, j) \in
     \mathcal{E}_N^u$ need not share the same coexistence neighborhood in $\overline{\mathcal{G}}_N$.
   - **Counterexample on the paper's 7-CAV benchmark (Figure 7 / Table I)**: In the 7-CAV scenario
     of Section IV-B/C (`fig7Conflicts`, satisfying Eq. (12) `IsArrivalOrdered`), CAV 1 (`0`) and
     CAV 7 (`6`) have a unidirectional reachability conflict (`0 ∈ reachability 6`), CAV 1 (`0`) and
     CAV 4 (`3`) have a converging conflict (`0 ∈ converging 3`), and
     $\theta(\overline{\mathcal{G}}_7) = 4$ (`cliqueCoverNumber_fig7CUG`). Ordering Solution 3 of
     Table I as $(\{4, 7\}, \{1, 2\}, \{3, 5\}, \{6\})$ (`[{3, 6}, {0, 1}, {2, 4}, {5}]`) gives a
     minimum clique cover in which CAV 7 precedes CAV 1. Exchanging CAV 1 and CAV 7 yields
     $(\{4, 1\}, \{7, 2\}, \{3, 5\}, \{6\})$, which is not a clique cover of
     $\overline{\mathcal{G}}_7$ because $\{1, 4\} \notin \overline{\mathcal{E}}_7$ (and
     $\{2, 7\} \notin \overline{\mathcal{E}}_7$).
   - **Counterexample for same-lane diverging conflicts (`i ∈ diverging j`)**: Even restricting to
     same-lane vehicles (`Algorithm 2`, line 7) with fixed lane directions and clique sizes ranked
     in descending order, consider $N = 4$ arrival-ordered CAVs (`sameLaneCounterexampleConflicts`)
     on two non-intersecting opposite straight lanes (`crossing _ := ∅`, `converging _ := ∅`): CAV 1
     (`0`) leads CAV 4 (`3`) on one straight lane (`0 ∈ diverging 3`), CAV 2 (`1`) leads CAV 3 (`2`)
     on the opposite straight lane (`1 ∈ diverging 2`), and at the Table II parameters
     ($L_{\mathrm{CFZ}} = 500\,\mathrm{m}$, $v_{\max} = 15\,\mathrm{m/s}$,
     $u_{\max} = 5\,\mathrm{m/s^2}$, $v_{\mathrm{p}} = 10\,\mathrm{m/s}$, reachability threshold
     $1045/3\,\mathrm{m}$) arrivals spaced by $10\,\mathrm{s}$ yield reachability conflicts
     `0 ∈ reachability 2` and `0, 1 ∈ reachability 3` while `(0, 1)` and `(2, 3)` coexist. Then
     $\overline{\mathcal{G}}_4$ has edges $\{\{1, 2\}, \{3, 4\}\}$ (`{0, 1}` and `{2, 3}`),
     $\theta(\overline{\mathcal{G}}_4) = 2$, and $(\{3, 4\}, \{1, 2\})$ (`[{2, 3}, {0, 1}]`) is a
     minimum clique cover in descending cardinality order that schedules CAV 3 before CAV 2;
     exchanging CAVs 2 and 3 yields $(\{2, 4\}, \{1, 3\})$ (`[{1, 3}, {0, 2}]`), where neither set
     is a clique in $\overline{\mathcal{G}}_4$.
3. **Compiled Lean counterexamples** ([`Papers/arxiv_2109_14175/Scheduling.lean`](Papers/arxiv_2109_14175/Scheduling.lean)):
   - `Papers.arxiv_2109_14175.erratum_lemma1_fig7_counterexample`
   - `Papers.arxiv_2109_14175.erratum_lemma1_sameLane_counterexample`
4. **Repaired Lean theorems** ([`Papers/arxiv_2109_14175/Scheduling.lean`](Papers/arxiv_2109_14175/Scheduling.lean)):
   - `Papers.arxiv_2109_14175.AreExternalTwins`: $i$ and $j$ share identical coexistence neighbors
     among all $v \notin \{i, j\}$ in $\overline{\mathcal{G}}_N$ (as holds for same-movement
     same-lane vehicles without differential reachability conflicts, including CAVs 5 and 6 in
     Figure 7 / Table I).
   - `Papers.arxiv_2109_14175.isOrderedCliqueCover_swapVehiclesInLayers_of_areExternalTwins` and
     `Papers.arxiv_2109_14175.isMinimumCliqueCover_swapVehiclesInLayers_of_areExternalTwins`: under
     `AreExternalTwins G i j`, exchanging $i$ and $j$ preserves ordered clique covers and minimum
     clique covers, preserves `weightedDepthSum` (hence ATTD,
     `weightedDepthSum_swapVehiclesInLayers`), reverses their relative layer depths
     (`layerDepth_swapVehiclesInLayers_lt_of_lt`), and transforms Table I's unfeasible Solution 2
     into the precedence-feasible optimal Solution 1
     (`areExternalTwins_fig7_four_five_and_swap_tableISol2`).

---

### 2. Euclidean Cost-Matrix Formula in Vehicle-Target Assignment (Eq. (2))

1. **Source location**: `bare_jrnl_v1.tex` (`arXiv:2109.14175v1`),
   Section III-B (Eq. (2), line 615):
   $$c_{ij} = \sqrt{(x^t_k - x^r_i)^2 + (y^t_k - y^r_i)}.$$
2. **Formula discrepancy and counterexample**:
   - Lines 611–618 specify that $c_{ij}$ is the Euclidean distance from primary RCS position
     $(x^r_i, y^r_i)$ to target RCS position $(x^t_j, y^t_j)$. In Eq. (2), the target index is
     printed as $k$ rather than $j$ and the exponent $2$ on $(y^t_j - y^r_i)$ is omitted. Without
     squaring $(y^t_j - y^r_i)$, the radicand $(x^t_j - x^r_i)^2 + (y^t_j - y^r_i)$ is negative
     whenever $x^t_j = x^r_i$ and $y^t_j < y^r_i$ (e.g., $(x^r_i, y^r_i) = (0, 2)$ and
     $(x^t_j, y^t_j) = (0, 0)$, giving radicand $-2 < 0$ whereas the Euclidean distance is $2$).
3. **Compiled Lean counterexample** ([`Papers/arxiv_2109_14175/Assignment.lean`](Papers/arxiv_2109_14175/Assignment.lean)):
   - `Papers.arxiv_2109_14175.erratum_eq2_literalRadicand_neg`
4. **Repaired Lean definitions and theorems**
   ([`Papers/arxiv_2109_14175/Assignment.lean`](Papers/arxiv_2109_14175/Assignment.lean)):
   - `Papers.arxiv_2109_14175.euclideanDistGrid`, `Papers.arxiv_2109_14175.euclideanDistGrid_triangle`,
     and `Papers.arxiv_2109_14175.euclideanCostMatrix` using
     $\sqrt{(x^t_j - x^r_i)^2 + (y^t_j - y^r_i)^2}$.

---

### 3. State-Vector Subscript in Compact Virtual-Platoon Feedback Law (Eq. (20))

1. **Source location**: `bare_jrnl_v1.tex` (`arXiv:2109.14175v1`),
   Section IV-E (Eq. (20), line 1006):
   $$\bar{u}_i = -\sum_j (l_{ij} + q_{ij}) \boldsymbol{k}^T \bar{\boldsymbol{x}}_i, \quad i \in \mathbb{N}^+.$$
2. **Formula discrepancy and counterexample**:
   - Line 1001 (Eq. (19)) expands the controller as
     $\bar{u}_i = -k_p \sum_j (l_{ij} + q_{ij}) \bar{x}_{j,1} - k_v \sum_j (l_{ij} + q_{ij}) \bar{x}_{j,2}$.
     When rewritten in compact gain-vector form on line 1006, the state vector is printed with
     subscript $i$ ($\bar{\boldsymbol{x}}_i$) instead of $j$ ($\bar{\boldsymbol{x}}_j$). Because
     every row of the communication Laplacian $L = [l_{ij}]$ sums to zero ($\sum_j l_{ij} = 0$),
     factoring $\bar{\boldsymbol{x}}_i$ out of the sum over $j$ reduces the literal expression on
     line 1006 to $-q_{ii} \boldsymbol{k}^T \bar{\boldsymbol{x}}_i$, dropping all inter-vehicle
     Laplacian feedback for unpinned followers ($q_{ii} = 0$).
3. **Compiled Lean counterexample**
   ([`Papers/arxiv_2109_14175/VehicleControl.lean`](Papers/arxiv_2109_14175/VehicleControl.lean)):
   - `Papers.arxiv_2109_14175.paperLiteralEq20Control_eq_pinning_only`
   - `Papers.arxiv_2109_14175.erratum_eq20_literal_subscript_ne` (concrete 2-CAV pinned chain with
     Table II gains $k_p = 1/10$, $k_v = 3/10$ where the literal expression gives $0 \neq -1$).
4. **Repaired Lean theorem** ([`Papers/arxiv_2109_14175/VehicleControl.lean`](Papers/arxiv_2109_14175/VehicleControl.lean)):
   - `Papers.arxiv_2109_14175.platoonDistributedControl_eq_platoonLaplacianControl`: with
     $\bar{\boldsymbol{x}}_j$ inside the sum, the compact Laplacian-pinned law matches both line
     1001 and the distributed PLF feedback law (Eq. (16)) identically.

---

### Minor Notation and Exposition Notes

- **Multiplicative Big-$M$ penalty at zero distance** (`bare_jrnl_v1.tex`, Section III-B, Eqs. (3)
  and (5), lines 621–660): Because Eq. (5) minimizes
  $\sum_{i,j} c_{ij} l_{ij} a_{ij}$, a forbidden pair $(i, j)$ with $c_{ij} = 0$ would satisfy
  $c_{ij} \cdot M = 0$ (`zero_dist_forbidden_permAssignment_counterexample`). In the geometry of
  Figure 2, primary entrance positions and target exit positions of the lane-changing zone are
  disjoint ($c_{ij} \ge 1$), under which `permitted_of_optimal_permAssignment_of_bigM` and
  `permitted_of_optimal_euclideanCostMatrix_of_bigM` prove exact Big-$M$ lane-preference
  enforcement.
- **Ranked-assignment inequality direction and per-assignment optimality in Stage 1**
  (`bare_jrnl_v1.tex`, Section III-D Algorithm 1, lines 703–728, and Section
  III-E lines 745–753): Line 745 writes $C_1 \ge C_2 \ge C_k$ for the ranked assignment costs where
  non-decreasing order $C_1 \le C_2 \le C_k$ is intended (`pairwise_le_rankedAssignments`,
  `erratum_sec3e_ranked_cost_strict_lt`), as used on line 752 ($C_j \ge C_k$ for $j > k$). In
  addition, Algorithm 1 updates single-agent obstacle sets $F_i$ sequentially in one loop without a
  constraint-tree branch split, whereas global optimality in Theorem 1 (lines 747–753) uses
  per-assignment optimality of each explored plan $P_r$ ($1 \le r \le k$) and compares the incumbent
  cost $C'_{\min} = \min_{1 \le r \le k} C'_r$ against the first unexplored assignment bound
  $C_{k+1}$; finite attainment of per-assignment optimal plans and global branch-and-bound
  optimality are proved in `exists_isOptimalPlanForAssignment` and
  `iterative_branchAndBound_global_optimal`.
- **Symmetrization of the Conflict Directed Graph in the CUG complement** (`bare_jrnl_v1.tex`,
  Section IV-B Eq. (12), line 832, and Section IV-C Definitions 1–2,
  lines 839–861): Under the arrival-index convention $i < j$
  of Eq. (12), $\mathcal{E}_N$ contains only ordered pairs $(i, j)$ with $i < j$, so the literal
  ordered-pair complement $\{(i, j) \mid i \neq j \text{ and } (i, j) \notin \mathcal{E}_N\}$ is
  asymmetric whenever $\mathcal{E}_N \neq \emptyset$ (`unsymmetrizedCUGEdges_not_symm`). Forming the
  undirected complement via $(i, j) \notin \mathcal{E}_N \land (j, i) \notin \mathcal{E}_N$
  (`conflictGraph`, `coexistingGraph`) yields the symmetric CUG $\overline{\mathcal{G}}_N$ depicted
  in Figure 7b and Table I.
- **Stop-line distance sign convention and velocity-gain symbol** (`bare_jrnl_v1.tex`, Section IV-E
  lines 982–1006 and Table II line 1025): Measuring $p_i(t)$ as remaining distance to the stop line
  ($\dot{p}_i = -v_i$, $\dot{p}_0 = -v_{\mathrm{p}}$, consistent with $L_{\mathrm{prec}}$ and
  $L_{\mathrm{CFZ}}$ in Eq. (11)) yields the standard double-integrator error
  dynamics $\dot{\bar{x}}_{i,1} = \bar{x}_{i,2}$, $\dot{\bar{x}}_{i,2} = \bar{u}_i$ of Eq. (18)
  (`hasDerivAt_platoonStatePosErr`, `hasDerivAt_platoonStateVelErr`) and exponential closed-loop
  stability (`platoon_closed_loop_exponential_decay`). Line 1004 and Table II line 1025 write $k_i$
  for the velocity-error gain denoted $k_v$ in Eqs. (8), (16), and (19).

## Source & Attribution

- **Title**: *Cooperation Method of Connected and Automated Vehicles at Unsignalized Intersections:
  Lane Changing and Arrival Scheduling*
- **Authors**: Chaoyi Chen, Mengchi Cai, Jiawei Wang, Kai Li, Qing Xu, Jianqiang Wang, and Keqiang
  Li
- **Copyright**: Copyright © 2021 Chaoyi Chen, Mengchi Cai, Jiawei Wang, Kai Li, Qing Xu, Jianqiang
  Wang, and Keqiang Li (retained from the original arXiv submission under the license below)
- **Source**: [https://arxiv.org/abs/2109.14175](https://arxiv.org/abs/2109.14175), formalized from
  exact version `arXiv:2109.14175v1` (`bare_jrnl_v1.tex`, submitted
  2021-09-28)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of the
  [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules
  (`Papers/arxiv_2109_14175/*.lean`) and companion documentation (`README.md`) are
  an AI-generated formalization adapted from `arXiv:2109.14175v1`, translating its mathematical
  definitions, formulations, statements, and proofs into machine-checked Lean 4. No endorsement by
  or affiliation with the original authors or copyright holders is implied.

## Scope

- **Foundations**: Proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`), with zero `sorry`s and zero open-conjecture assumptions.
- **Mathematical scope**: Covers all mathematical definitions, optimization models, algorithms,
  analytical derivations, evaluation indices, and concrete structural benchmarks in Sections II,
  III, IV, and V-A–V-C of `arXiv:2109.14175v1` (including the 7-CAV conflict/clique-cover benchmark
  of Figure 7 and Table I, the 7-CAV spanning-tree communication topology of Figure 8, and the
  parameter specializations of Table II). Empirical microscopic traffic simulations executed in the
  external traffic simulator SUMO in Sections V-D and V-E (Figures 10–11) are numerical simulator
  benchmarks outside formal mathematical scope.
- **Formalization notes**: Statement and formula discrepancies in `arXiv:2109.14175v1` (notably the
  external-twin condition required for pair swapping in Lemma 1, the Euclidean distance square and
  subscript in Eq. (2), and the state subscript in Eq. (20)) are documented with compiled
  counterexamples and sharp amended theorems in `## Formalization Notes`.

## Module Inventory

| Module | Lines | Scope |
|:--- | ---: |:--- |
| [`Assignment.lean`](Papers/arxiv_2109_14175/Assignment.lean) | 992 | Section II control-zone geometry; Section III-A RCS nearest-lattice snapping; Section III-B Euclidean cost matrix, Big-$M$ preference matrix, 0–1 assignment-permutation bijection, Big-$M$ enforcement, and ranked $k$-best assignments |
| [`PathPlanning.lean`](Papers/arxiv_2109_14175/PathPlanning.lean) | 1304 | Section III-C orthogonal grid movement and 4 lane-changing conflict types; Section III-D collision-free path characterization, Euclidean triangle-inequality lower bound $C_k \le C'_k$, and unconditional large-horizon path existence; Section III-E finite per-assignment attainment, Theorem 1 branch-and-bound global optimality, and 2-CAV early-stopping / detour witnesses |
| [`Scheduling.lean`](Papers/arxiv_2109_14175/Scheduling.lean) | 1493 | Sections IV-B–IV-D conflict sets, CDG/CUG complement duality, cliques, minimum clique cover $\theta(G)$ and chromatic-number equivalence, BFS + greedy clique-cover heuristic, spanning-tree depth, ATTD rearrangement optimality, Table I 7-CAV benchmark, and Lemma 1 counterexamples + external-twin repair; Sections V-A–V-C Poisson arrival moments, evacuation time, ATTD, and ConstantSPAT cycle timing |
| [`VehicleControl.lean`](Papers/arxiv_2109_14175/VehicleControl.lean) | 1363 | Section IV-A–IV-B second-order constrained dynamics, MVT minimum traversal time, bang-cruise sharpness, and reachability catch-up impossibility; Section III-F Stage 1 controller stability; Section IV-E PLF Laplacian-pinned platoon control equivalence, Eq. (20) subscript counterexample, pinned-Laplacian positive definiteness, and Figure 8 closed-loop exponential Lyapunov decay |

## Source-to-Lean Correspondence

| Source Location (`bare_jrnl_v1.tex`) | Mathematical Content | Lean Module & Key Declarations (`namespace Papers.arxiv_2109_14175`) |
|:--- |:--- |:--- |
| Section II (Fig. 2, L568–L580; Table II, L1017–L1018) | Control zone $L_{\mathrm{ctrl}} = L_{\mathrm{LCZ}} + L_{\mathrm{CFZ}}$ | [`Assignment.lean`](Papers/arxiv_2109_14175/Assignment.lean): `controlZoneLength`, `controlZoneLength_pos`, `controlZoneLength_five_hundred` |
| Section III-A (Eq. (1), L599–L606) | Nearest-lattice snapping $\min_{(x^r, y^r) \in \mathbb{N}^2} ((x_i - x^r_i)^2 + (y_i - y^r_i)^2)$ | [`Assignment.lean`](Papers/arxiv_2109_14175/Assignment.lean): `rcsSnapCost`, `nearestNat`, `nearestRCSPoint`, `rcsSnapCost_nearestRCSPoint_le`, `isLeast_rcsSnapCost_range`, `rcsSnapCost_nearestRCSPoint_le_half` |
| Section III-B (Eqs. (2)–(5), L609–L663) | Euclidean cost matrix $\mathcal{C}$ (repaired Eq. (2)), preference matrix $\mathcal{L}$, 0–1 assignment IP $\mathcal{A}$, permutation bijection, Big-$M$ optimality, ranked assignments $A_1, \dots, A_{N!}$ | [`Assignment.lean`](Papers/arxiv_2109_14175/Assignment.lean): `euclideanDistGrid`, `euclideanDistGrid_triangle`, `euclideanCostMatrix`, `erratum_eq2_literalRadicand_neg`, `preferenceMatrix`, `IsAssignmentMatrix`, `permAssignmentMatrix`, `isAssignmentMatrix_iff_exists_perm`, `permitted_of_optimal_permAssignment_of_bigM`, `rankedAssignments`, `pairwise_le_rankedAssignments` |
| Section III-C (Fig. 4, L665–L685) | Orthogonal RCS motion; Node Conflicts I & II, Edge Conflict, and Intermediate Conflict | [`PathPlanning.lean`](Papers/arxiv_2109_14175/PathPlanning.lean): `IsOrthogonalStep`, `not_isOrthogonalStep_diagonal`, `IsOrthogonalPlan`, `HasVertexConflict`, `HasNodeConflictI`, `HasNodeConflictII`, `HasEdgeConflict`, `HasIntermediateConflict`, `IsCollisionFreePlan`, `isCollisionFreePlan_iff` |
| Section III-D (Eq. (6), Algorithm 1, L686–L728) | Multi-vehicle path sets $P_k$, lower bound $C_k \le C'_k$, large-horizon collision-free feasibility | [`PathPlanning.lean`](Papers/arxiv_2109_14175/PathPlanning.lean): `RealizesAssignment`, `IsFeasibleCollisionFreePlan`, `vehiclePathCost`, `planCost`, `permAssignmentObjective_le_planCost`, `exists_isFeasibleCollisionFreePlan_of_injective` |
| Section III-E (Fig. 5, Theorem 1, L730–L754) | Global optimality of iterative assignment and collision-free path planning | [`PathPlanning.lean`](Papers/arxiv_2109_14175/PathPlanning.lean): `finite_isFeasibleCollisionFreePlan`, `exists_isOptimalPlanForAssignment`, `iterative_branchAndBound_global_optimal`, `iterative_branchAndBound_global_optimal_of_strict_gt`, `exists_early_stopping_witness_two_vehicles`, `exists_collision_detour_strictly_gt_assignment_cost` |
| Section III-F (Eq. (8), L755–L770) | Stage 1 linear position/velocity feedback controller and exponential stability | [`VehicleControl.lean`](Papers/arxiv_2109_14175/VehicleControl.lean): `stageOnePosDev`, `stageOneVelDev`, `stageOneFeedback`, `hasDerivAt_stageOneEnergy`, `stageOne_closed_loop_exponential_decay` |
| Sections IV-A & IV-B (Eqs. (9)–(11), L779–L828) | Second-order vehicle dynamics with velocity/acceleration bounds; reachability conflict threshold $\frac{L_{\mathrm{prec}}}{v_{\mathrm{p}}} < \frac{L_{\mathrm{CFZ}}}{v_{\max}} + \frac{v_{\max}}{2 u_{\max}}$ | [`VehicleControl.lean`](Papers/arxiv_2109_14175/VehicleControl.lean): `IsConstrainedVehicleTrajectory`, `reachabilityThreshold`, `HasReachabilityConflict`, `reachabilityThreshold_le_traversal_time`, `general_init_vel_traversal_time_le`, `bangCruisePosition_reachabilityThreshold_sub_zero`, `lt_traversal_time_of_hasReachabilityConflict`, `reachabilityThreshold_benchmark` |
| Sections IV-B & IV-C (Eq. (12), Definitions 1–2, L829–L864) | Arrival-ordered conflict sets $\mathcal{C}_j, \mathcal{D}_j, \mathcal{V}_j, \mathcal{R}_j$, Conflict Directed Graph $\mathcal{G}_N$, Coexisting Undirected Graph $\overline{\mathcal{G}}_N$ | [`Scheduling.lean`](Papers/arxiv_2109_14175/Scheduling.lean): `IntersectionConflicts`, `IsArrivalOrdered`, `unidirectionalEdges`, `bidirectionalEdges`, `cdgEdges`, `conflictGraph`, `coexistingGraph`, `compl_coexistingGraph`, `unsymmetrizedCUGEdges_not_symm` |
| Section IV-D (Definitions 3–4, Table I, Eq. (13), Lemma 1, Algorithm 2, L867–L950) | Cliques, minimum clique cover $\theta(\overline{\mathcal{G}}_N)$, coloring duality, BFS + greedy heuristic, descending-size ATTD optimality, Table I 7-CAV solutions, Lemma 1 disproof & external-twin repair | [`Scheduling.lean`](Papers/arxiv_2109_14175/Scheduling.lean): `isClique_iff_induce_eq_top`, `IsOrderedCliqueCover`, `cliqueCoverNumber`, `IsMinimumCliqueCover`, `bfsOrder`, `greedyCliqueCover`, `mccHeuristicSchedule`, `weightedDepthSum_rankLayersDesc_le_of_perm`, `fig7Conflicts`, `cliqueCoverNumber_fig7CUG`, `tableISol1`..`tableISol6`, `erratum_lemma1_fig7_counterexample`, `erratum_lemma1_sameLane_counterexample`, `isMinimumCliqueCover_swapVehiclesInLayers_of_areExternalTwins` |
| Section IV-E (Eqs. (14)–(20), L952–L1008) | Virtual-platoon PLF controller, Laplacian-pinning equivalence, Eq. (20) subscript repair, Figure 8 spanning-tree positive definiteness & exponential convergence | [`VehicleControl.lean`](Papers/arxiv_2109_14175/VehicleControl.lean): `commLaplacian`, `commLaplacian_adjMatrix_eq_lapMatrix`, `platoonDistributedControl`, `platoonLaplacianControl`, `platoonDistributedControl_eq_platoonLaplacianControl`, `erratum_eq20_literal_subscript_ne`, `posDef_lapMatrix_add_diagonal_of_connected`, `platoon_closed_loop_exponential_decay`, `fig8_closed_loop_exponential_decay` |
| Sections V-A–V-C (Eqs. (21)–(24), Definitions 5–6, Fig. 9, L1042–L1124) | Poisson arrival normalization, mean $\lambda$, and variance $\lambda$; evacuation time $t_{\mathrm{evc}}$; average travel time delay $t_{\mathrm{ATTD}}$; dual-ring ConstantSPAT cycle | [`Scheduling.lean`](Papers/arxiv_2109_14175/Scheduling.lean): `poissonArrivalProb`, `poissonArrivalProb_eq_poissonMeasure_real`, `hasSum_poissonArrivalProb`, `hasSum_mean_poissonArrivalProb`, `hasSum_variance_poissonArrivalProb`, `evacuationTime`, `evacuationTime_platoon_minimal_iff_isMinimumCliqueCover`, `avgTravelTimeDelay`, `constantSPATCycleTime` |

# Mixed-Integer Approaches to Constrained Optimum Communication Spanning Tree Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2101.03872v1` by Alexander Veremyev and Mikhail Goubko (2021).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source
`optimal_trees_mip_approaches.tex` of Alexander Veremyev and Mikhail Goubko, *"Mixed-Integer
Approaches to Constrained Optimum Communication Spanning Tree Problem"* (`arXiv:2101.03872v1`,
2021). Each note below identifies the exact compiled location, explains the mathematical
discrepancy under the paper's standing assumptions, cites the compiling counterexample on canonical
graph carriers inside `namespace Papers.arxiv_2101_03872`, and states the amended formulation
proved in Lean.

---

### 1. Cut-Weight Factor in the Proof of Theorem 1

- **Source location**: Section 3, proof of Theorem 1 (``), unnumbered display on
  lines 143–144.
- **Printed statement**: For a tree $T$ with degree sequence $d = (1, \dots, 1, m+1, m+1)$,
  symmetric leaf requirements $A = (\mu_{ij})_{i,j=1}^{2m}$, and leaf set $S \subseteq \{1,\dots,2m\}$
  of size $m$ attached to the first internal vertex, the proof writes
  $$\sum_{i,j \in V,\, i \neq j} \mu_{ij} d_T(i,j) = 2 \sum_{i,j=1,\, i \neq j}^{2m} \mu_{ij} + \mathrm{cut}_A(S), \qquad \mathrm{cut}_A(S) := \sum_{i \in S,\, j \notin S} \mu_{ij}.$$
- **Mathematical note**: In the ordered double sum over $i \neq j$, every unordered leaf pair across
  the cut $(S, S^c)$ contributes **two** ordered pairs, $(i, j) \in S \times S^c$ and
  $(j, i) \in S^c \times S$, each at distance $3 = 2 + 1$. When $\mu$ is symmetric, those two
  ordered contributions sum to $2\,\mathrm{cut}_A(S)$ rather than $\mathrm{cut}_A(S)$. Because $2 > 0$
  is a positive constant factor, minimizing communication cost remains equivalent to minimizing
  $\mathrm{cut}_A(S)$, so Theorem 1 itself holds as stated.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.th_NP_cut_factor_counterexample` (`SectionThree.lean`)
    evaluates $m = 1$ ($|V| = 4$), unit leaf requirement on $K_2$, and $S = \{0\}$, where
    $C(T) = 6$ while $2 \sum_{i \neq j} \mu_{ij} + \mathrm{cut}_A(S) = 4 + 1 = 5$.
  - Repair: `Papers.arxiv_2101_03872.commCost_twoHubTree` and
    `Papers.arxiv_2101_03872.isOptimalTree_twoHubTree_iff_min_weightedCut` (`SectionThree.lean`),
    used in the polynomial-time Karp reduction `Papers.arxiv_2101_03872.th_NP`
    (`NPCompleteness.lean`).

---

### 2. Internal-Vertex Guard on Search-Space Inequalities

- **Source location**: Section 4 (``), line 202.
- **Printed statement**: Assuming a connected graph with $|V| \ge 3$ and arborescent degree sequence
  $d$, line 202 states that every vertex is adjacent to at least one internal vertex
  ($\sum_{j : d_j > 1} x_{ij} \ge 1$ for all $i \in V$) and that every degree-$2$ vertex is adjacent
  to at most one leaf ($d_i = 2 \implies \sum_{j : d_j = 1} x_{ij} \le 1$).
- **Mathematical note**: Both inequalities require at least **two** internal vertices ($m \ge 2$,
  equivalently $|V| \ge 4$ when a degree-$2$ vertex is present). When $|V| = 3$, the unique
  arborescent degree sequence up to permutation is $(1, 2, 1)$ with $m = 1$ internal vertex: on the
  $3$-vertex path $0 - 1 - 2$, the internal hub $1$ of degree $2$ has **zero** internal neighbors and
  **two** leaf neighbors.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.pathGraph_three_hub_leaf_neighbors` (`Basic.lean`) on
    `SimpleGraph.pathGraph 3` with $d = (1, 2, 1)$ ($|V| = 3 \ge 3$).
  - Repair: `Papers.arxiv_2101_03872.IsAdmissibleTree.exists_adj_internal` and
    `Papers.arxiv_2101_03872.IsAdmissibleTree.card_leaf_neighbors_le_one` (`Basic.lean`) prove both
    inequalities under `2 ≤ internalCount d`.

---

### 3. Omission of the Diagonal $k = \ell$ Summand in Problem F0Q

- **Source location**: Section 4.1.1 (``), Problem 2 (**F0Q**, ``),
  Eq. (3a) (``, line 244).
- **Printed statement**: For a fixed defoliated tree $T$ on the $m$ internal vertices, Eq. (3a)
  writes the leaf-assignment objective as an outer sum over distinct internal vertices
  $\sum_{k,\ell=1 : k \neq \ell}^m [\dots]$.
- **Mathematical note**: Restricting the outer sum to $k \neq \ell$ drops both the leaf–leaf pairs
  $(i, j)$ attached to the **same** internal vertex $k = \ell$ (which sit at distance $2$ in the
  reconstructed tree) and the leaf–internal pairs $(i, n_1 + k)$ where leaf $i$ is attached directly
  to internal vertex $k$ (at distance $1$). Because these omitted contributions depend on the
  assignment matrix $x$, minimizing the literal $k \neq \ell$ objective can select a strictly
  suboptimal spanning tree.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.f0qObjSource_counterexample` (`DefoliatedQAP.lean`) on
    `Fin 6` with arborescent degree sequence $d = (1, 1, 1, 2, 3, 2)$ and internal path $3 - 4 - 5$:
    the literal objective `f0qObjSource` attains its global minimum $22 < 24$ at an assignment whose
    reconstructed tree has communication cost $28 > 26$.
  - Repair: `Papers.arxiv_2101_03872.f0qObj` retains $k = \ell$, yielding the exact decomposition
    `commCost_reconstructTree_eq_f0qObj_add_internal` and optimality equivalences
    `min_commCost_reconstructTree_iff_min_f0qObj` and `isOptimalTree_top_iff_min_defoliated_f0qObj`
    (`DefoliatedQAP.lean`).

---

### 4. Right-Hand Side Coefficients in the Tree Laplacian–Distance Matrix Equation

- **Source location**: Section 4.1.2 (``), Eq. (4) (``, line 263).
- **Printed statement**: Citing Lemma 8.8 of Bapat (*Graphs and Matrices*, 2010), Eq. (4) writes
  $\mathcal{L} D + 2 I = 2(\mathbbm{1} - 2 d)\mathbbm{1}^T$.
- **Mathematical note**: Bapat's Lemma 8.8 states $\mathcal{L} D + 2 I = (2\mathbbm{1} - d)\mathbbm{1}^T$,
  whose $(i, j)$ entry is $2 - d_i$ (matching the negated off-diagonal equation
  $\sum_{k \in N_T(i)} d_{kj} - d_i d_{ij} = d_i - 2$ used later in Proposition 1 and Eq. (6b)),
  whereas $2(1 - 2 d_i) = 2 - 4 d_i$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.eq_LD_printed_counterexample`
    (`BilinearLaplacian.lean`) on $K_2$ (`⊤ : SimpleGraph (Fin 2)`): $(\mathcal{L} D + 2 I)_{0,0} = 1$,
    whereas $2(1 - 2 d_0) = -2$.
  - Repair: `SimpleGraph.IsTree.lapMatrix_mul_distanceMatrix_add_two_one` (`TreeLaplacian.lean`) and
    `Papers.arxiv_2101_03872.lapMatrix_mul_distanceMatrix_eq_tree` (`BilinearLaplacian.lean`).

---

### 5. Distinct-Vertex Guard $i \neq j$ in Proposition 1

- **Source location**: Section 4.1.2 (``), Proposition 1 (``),
  Eq. (5) (``, lines 270–275).
- **Printed statement**: Proposition 1 states $\sum_{k \in N_T(i)} d_{kj} - d_i d_{ij} = d_i - 2$
  for "any pair of vertices $i, j$" without excluding $i = j$.
- **Mathematical note**: For $i = j$, $d_{ii} = 0$ and $d_{ki} = 1$ for every $k \in N_T(i)$, so the
  left-hand side equals $d_i$ rather than $d_i - 2$ (corresponding to the $+2 I$ diagonal term in
  $\mathcal{L} D + 2 I = (2\mathbbm{1} - d)\mathbbm{1}^T$). Problem **F1Q** (Eq. (6b), line 296)
  already restricts this equation to $i \neq j$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.prop_LD_dir_diag_counterexample`
    (`BilinearLaplacian.lean`) on $K_2$ at $i = j = 0$ ($1 \neq -1$).
  - Repair: `Papers.arxiv_2101_03872.prop_LD_dir` (`BilinearLaplacian.lean`) includes `i ≠ j`.

---

### 6. Summation Index $k \neq j$ in the Second Sum of Weighted Eq. `(6b)'`

- **Source location**: Section 4.1.2 (``), unnumbered tagged equation
  `(\ref{f1q_dij_2}')` (Eq. `(6b)'`, line 319).
- **Printed statement**: For variable positive edge lengths $t_{ik}$, line 319 writes
  $$\sum_{k \neq j : (i,k) \in E_s} \frac{x_{ik}}{t_{ik}} d_{kj} - \sum_{k \neq j : (i,k) \in E_s} \frac{x_{ik}}{t_{ik}} d_{ij} = d_i - 2 \qquad \forall i \neq j.$$
- **Mathematical note**: In the unweighted identity $\sum_{k \in N_T(i)} (d_{kj} - d_{ij}) = d_i - 2$,
  the $k = j$ term in the first sum vanishes because $d_{jj} = 0$, but in the second sum the $k = j$
  term equals $-\frac{x_{ij}}{t_{ij}} d_{ij} = -1$ whenever $(i, j)$ is an edge of $T$. Excluding
  $k = j$ from the second sum omits $-1$ on every tree edge.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.weighted_f1q_printed_eq_counterexample`
    (`BilinearLaplacian.lean`) on $K_2$ with unit edge length $t \equiv 1$ at $(i, j) = (0, 1)$,
    where the printed left-hand side is $0 \neq -1 = d_0 - 2$.
  - Repair: `Papers.arxiv_2101_03872.weighted_laplacian_dist_eq_of_isTree` and
    `Papers.arxiv_2101_03872.IsWeightedF1QFeasible` (`BilinearLaplacian.lean`) sum the coefficient
    of $d_{ij}$ over all $k \in N_G(i)$.

---

### 7. Non-Tree-Edge Lower Bound in Weighted Eq. `(6e)'`

- **Source location**: Section 4.1.2 (``), unnumbered tagged equation
  `(\ref{f1q_dij_var}')` (Eq. `(6e)'`, line 323).
- **Printed statement**: Line 323 relaxes the distance box constraint to $d_{ij} = d_{ji} \ge t_{ij}$
  for all $i < j$.
- **Mathematical note**: When the host-graph edge lengths $t_{ij}$ do not satisfy the metric triangle
  inequality, the unique path between $i$ and $j$ in an admissible spanning tree $T$ avoiding a long
  direct chord $(i, j) \in E_s \setminus E(T)$ can have total length strictly smaller than $t_{ij}$,
  making $d_T(i, j) \ge t_{ij}$ infeasible for that tree. Requiring $d_{ij} \ge t_{ij} x_{ij}$ on
  candidate edges $(i, j) \in E_s$ (with $d_{ii} = 0$) suffices for all positive symmetric edge
  lengths without metric assumptions.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.weighted_f1q_printed_lb_counterexample`
    (`BilinearLaplacian.lean`) on $K_3$ with $d = (1, 2, 1)$, $t_{01} = t_{12} = 1$, and
    $t_{02} = 10$, where `pathGraph 3` has weighted distance $d_T(0, 2) = 2 < 10 = t_{02}$.
  - Repair: `Papers.arxiv_2101_03872.isTree_and_eq_weightedTreeDist_of_weighted_eq` and
    `Papers.arxiv_2101_03872.isWeightedF1QFeasible_iff_tree_and_dist` (`BilinearLaplacian.lean`).

---

### 8. Ordered vs. Upper-Triangular Commodity Indexing in Problem F0L

- **Source location**: Section 4.2.1 (``), Problem 5 (**F0L**), Eq. (10a)
  (``, line 516) vs. Eqs. (10b)–(10e) and (10g) (lines 518–524).
- **Printed statement**: Eq. (10a) sums the objective $\sum_{s,t=1 : s \neq t}^n \mu_{st} \sum_{(i,j) \in E_s} u_{ij}^{st}$
  over all ordered pairs $s \neq t$ without a factor of $2$, whereas the flow-conservation,
  capacity, and domain constraints in Eqs. (10b)–(10e) and (10g) (as well as line 508) introduce and
  constrain $u_{ij}^{st}$ only for $s < t$.
- **Mathematical note**: If $u_{ij}^{st}$ for $s > t$ is left unconstrained (or restricted only to
  $[0, 1]$), minimizing Eq. (10a) sets $u_{ij}^{st} = 0$ for all $s > t$, yielding half of the
  symmetric communication cost $C_A(T)$. Either multiplying the $s < t$ sum by $2$ (for symmetric
  $\mu$) or enforcing reverse-commodity flow symmetry $u_{ji}^{ts} = u_{ij}^{st}$ recovers $C_A(T)$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.f0l_printed_upper_only_counterexample`
    (`FlowAndIntegralMILP.lean`) on $K_2$ with $d = (1, 1)$ and unit off-diagonal requirements, where
    setting $u^{10} \equiv 0$ satisfies all $s < t$ constraints and $u \in [0, 1]$ with printed
    objective $1 \neq 2 = C_A(K_2)$.
  - Repair: `Papers.arxiv_2101_03872.f0lObj` doubles the $s < t$ sum (matching `commCost` via
    `commCost_eq_two_mul_sum_lt` and `sum_ne_eq_f0lObj_of_rev_symm`), with full validity proved in
    `Papers.arxiv_2101_03872.f0l_validity_forall` (`FlowAndIntegralMILP.lean`).

---

### 9. Subscript Typo in the Bellman Distance Recursion

- **Source location**: Section 4.2.2 (``), prose on line 534 and Eq. (11)
  (``, line 538).
- **Printed statement**: For $(i, j) \notin E$, Eq. (11) prints
  $d_{ij}(T) = 1 + \min_{k : (i,k) \in E} d_{ik}(T)$ (and line 534 prints
  $d_{ij}(T) \le 1 + d_{ik'}(T)$).
- **Mathematical note**: Because $(i, k) \in E$, $d_{ik}(T) = 1$ identically, which would make
  $1 + \min_{k : (i,k) \in E} d_{ik}(T) = 2$ for every non-adjacent pair regardless of actual path
  length. As stated in the preceding sentence on line 534 ("exceeds exactly by one the distance
  $d_{kj}(T)$") and linearized in Eq. (12c) (``, line 556), the intended summand is
  $d_{kj}(T)$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.eq_bellman_printed_counterexample`
    (`FlowAndIntegralMILP.lean`) on `SimpleGraph.pathGraph 4` at $(i, j) = (0, 3)$, where
    $d(0, 3) = 3$ while $1 + \min_{k \in N(0)} d(0, k) = 2$.
  - Repair: `Papers.arxiv_2101_03872.connected_dist_eq_bellman` and uniqueness theorem
    `Papers.arxiv_2101_03872.eq_dist_of_bellman` (`FlowAndIntegralMILP.lean`).

---

### 10. Off-Diagonal Domain of Distance Symmetry and Bounds in Problem F1L

- **Source location**: Section 4.2.2 (``), Problem 6 (**F1L**, ``),
  Eq. (12i) (``, line 562).
- **Printed statement**: Eq. (12i) writes $d_{ij} = d_{ji} \in \{1, \dots, L\}$ only for
  $\forall (i, j) \in E_s,\, i < j$, rather than for all vertex pairs $i < j$ in $V$ (compare
  Eq. (6e) of **F1Q** on line 299).
- **Mathematical note**: On any incomplete host graph $G = \langle V, E_s \rangle$ containing a
  non-edge $(i_0, j_0) \notin E_s$ with $i_0 < j_0$ (including any complete instance after applying
  the paper's own leaf–leaf edge-discarding rule on line 202), all remaining constraints of **F1L**
  are indexed by $i < j$, so the lower-triangular variable $d_{j_0 i_0}$ never appears in Eqs.
  (12b)–(12i) unless $d_{ij} = d_{ji}$ holds for non-edges as well. When $\mu_{j_0 i_0} > 0$,
  $d_{j_0 i_0}$ is unbounded below in the objective $\sum_{i \neq j} \mu_{ij} d_{ij}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.f1l_printed_domain_counterexample`
    (`FlowAndIntegralMILP.lean`) on $G = K_4 \setminus \{\{0, 1\}\}$ with $d = (1, 1, 2, 2)$ and
    unit off-diagonal $\mu$, showing that for every $B \in \mathbb{R}$ there exists a tuple
    $(x, D, y)$ satisfying all printed constraints of **F1L** with objective strictly below $B$.
  - Repair: `Papers.arxiv_2101_03872.IsF1LRelaxedFeasible` and
    `Papers.arxiv_2101_03872.IsF1LIntFeasible` (`FlowAndIntegralMILP.lean`) impose
    $d_{ij} = d_{ji} \in [1, L]$ (resp. $\{1, \dots, L\}$) for all $i \neq j$, proving Proposition 3
    in `prop_f1l_int` and `prop_f1l_relaxed`.

---

### 11. Active-Edge Lower Bound in the Weighted-Edge Remark for Problem F1L

- **Source location**: Section 4.2.2 (``), weighted-edge remark and tagged equation
  `(\ref{f1l_dij_2}')` (Eq. `(12c)'`, lines 590–594).
- **Printed statement**: Lines 590–594 state that **F1L** extends to variable edge lengths $t_{ik}$
  by replacing $1$ with $t_{ik}$ in Eq. (12c) (`d_{ij} ≥ d_{kj} + t_{ik} - M(1 - y_{ikj})`) and
  relaxing the integrality of $d_{ij}$ in Eq. (12i).
- **Mathematical note**: For an active tree edge $(i, j)$ ($x_{ij} = 1$), Eq. (12d) forces
  $\sum_{k : (i,k) \in E_s} y_{ikj} = 1 - x_{ij} = 0$, so $y_{ikj} = 0$ for every $k$ and Eq.
  `(12c)'` becomes inactive ($d_{ij} \ge d_{kj} + t_{ik} - M$). In unweighted **F1L**, the lower
  bound $d_{ij} \ge 1$ in Eq. (12i) supplies the base case $d_{ij} = 1$ on active edges; when an edge
  has length $t_{ij} > 1$, omitting the active-edge bound $d_{ij} \ge t_{ij} x_{ij}$ allows
  $d_{ij} = 1 < t_{ij}$, underestimating weighted tree distances.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.weighted_f1l_printed_lb_counterexample`
    (`FlowAndIntegralMILP.lean`) on $K_2$ with $d = (1, 1)$, edge length $t_{01} = 2$, and
    $\mu_{01} = \mu_{10} = 1$, where $d_{01} = d_{10} = 1$ satisfies Eq. `(12c)'` and continuous
    $d_{ij} \in [1, L]$ with objective $2 < 4$.
  - Repair: `Papers.arxiv_2101_03872.IsWeightedF1LFeasible` and
    `Papers.arxiv_2101_03872.IsWeightedF1LOptimal` (`FlowExtensions.lean`) enforce the
    active-edge lower bound $d_{ij} \ge t_{ij} x_{ij}$ on $(i, j) \in E_s$ with $0 \le d_{ij} \le L$
    and big-$M$ threshold $L + t_{ik} \le M$, establishing exact weighted-OCSTP validity in
    `weighted_f1l_validity_forall`, `weighted_f1l_eq_dist_of_pos`, and
    `weighted_f1l_validity_exists`.

---

### 12. Detached Bidirected Two-Cycles in the Non-Monotone "No Return to Vertex" Extension of F0L

- **Source location**: Section 4.2.1 (``), line 530, and Section 6, Table 4
  (``).
- **Printed statement**: Line 530 states that for tree search problems **F0L** can be used for
  non-monotone cost functions by adding the "no return to vertex" inequalities
  $\sum_{j : (i,j) \in E_s} u_{ij}^{st} \le 1$ and $\sum_{j : (i,j) \in E_s} u_{ji}^{st} \le 1$.
- **Mathematical note**: Even when $u_{ij}^{st} \in \{0, 1\}$ is binary and $x$ encodes an
  admissible spanning tree $T$, bounding the out-flow and in-flow at each vertex by $1$ permits a
  commodity $(s, t)$ to route one unit along the unique $s$–$t$ path in $T$ together with a
  vertex-disjoint bidirected $2$-cycle $u_{ab}^{st} = u_{ba}^{st} = 1$ across any tree edge
  $\{a, b\} \in E(T)$ disjoint from that path: at both $a$ and $b$, out-flow equals $1$ and in-flow
  equals $1$, so flow conservation and both printed vertex bounds hold while total commodity flow
  equals $d_T(s, t) + 2 \neq d_T(s, t)$. Strengthening the undirected edge capacity to the
  single-direction bound $u_{ij}^{st} + u_{ji}^{st} \le x_{ij}$ (with $u_{ij}^{st} \in \{0, 1\}$)
  rules out bidirected $2$-cycles and forces per-commodity flow to equal $d_T(s, t)$ on every
  admissible tree, whereas cyclic graphs still admit longer simple paths.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2101_03872.f0l_noReturn_printed_tree_counterexample`
    (`FlowExtensions.lean`) on $G = K_4$ with arborescent $d = (1, 2, 2, 1)$ and
    $T = \mathrm{pathGraph}\,4$, routing $(0, 1)$ on $0 \to 1$ plus the detached bidirected
    $2$-cycle $2 \to 3 \to 2$ so total arc flow is $3 \neq 1 = d_T(0, 1)$.
  - Repair: `Papers.arxiv_2101_03872.IsF0LNoReturnFeasible`,
    `Papers.arxiv_2101_03872.IsF0LNoReturnFeasible.sum_flow_eq_dist`,
    `Papers.arxiv_2101_03872.isF0LNoReturnOptimal_iff_tree`, and
    `Papers.arxiv_2101_03872.exists_isF0LNoReturnOptimal_iff_tree` (`FlowExtensions.lean`),
    together with the cyclic-network failure witness
    `Papers.arxiv_2101_03872.f0l_noReturn_cycle_counterexample` on $C_4$.

## Source & Attribution

- **Title**: *Mixed-Integer Approaches to Constrained Optimum Communication Spanning Tree Problem*
- **Author(s)**: Alexander Veremyev, Mikhail Goubko
- **Copyright**: Copyright © 2021 Alexander Veremyev, Mikhail Goubko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03872 (`arXiv:2101.03872v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, mixed-integer quadratic and linear formulations, propositions,
theorems, and structural extensions in Sections 1–4 and Section 6 of `arXiv:2101.03872v1` are
formalized inside `namespace Papers.arxiv_2101_03872` and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorems and zero unproved
conjecture or preprint hypotheses.

- **Empirical benchmark boundary**: Section 5 (``, *Computational Experiments*,
  including Tables 1–3 and Figures 1–9) reports empirical Gurobi 9.0 runtime comparisons on eight
  transportation origin–destination data sets and contains no mathematical theorems, propositions,
  lemmas, or corollaries.
- **Formalization notes and statement repairs**: Minor typographical and domain discrepancies in the
  compiled preprint (such as off-by-factor-of-2 symmetric cut/flow coefficients, omitted diagonal or
  endpoint indices, and non-edge variable domain bounds) are documented in `## Formalization Notes`, where each
  item is accompanied by a compiling counterexample on canonical graph carriers alongside the
  amended statement proved in Lean.

## Shared Prerequisite Modules (`PaperLib`)

Two paper-independent upstream leaf modules provide general graph-theoretic and complexity-theoretic
prerequisites under standard Lean axioms:

- `PaperLib.Combinatorics.DistanceSpectrum.TreeLaplacian`: Arborescent degree sequences
  (`SimpleGraph.IsArborescent`), unique step-closer neighbor property on trees, Bapat's tree
  Laplacian–distance identity `(L D + 2 I)_{ij} = 2 - deg(i)`, Goubko's bilinear Laplacian–distance
  tree characterization (`SimpleGraph.isTree_and_eq_dist_of_laplacian_dist_eq`), and internal-vertex
  tree diameter bounds.
- `PaperLib.Computability.Complexity.MinBisection`: Unweighted graph cut-size identities on
  `SimpleGraph.edgeBoundaryCard` (`PaperLib.Combinatorics.SimpleGraph.CordialLabeling`), binary
  decision encoding (`Computability.encodeMinBisection`) for the minimum balanced graph bisection
  language `Computability.minBisectionLanguage`, polynomial-time Karp reduction from
  `Computability.independentSetLanguage`, and NP-completeness
  (`Computability.minBisectionLanguage_isNPComplete`).

## Paper Module Map (`Papers/arxiv_2101_03872/`)

All declarations are exported by the umbrella module `Papers/arxiv_2101_03872.lean`:

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Basic.lean` | Sec. 1 (Eq. (1)), Sec. 4 (lines 200–208), Sec. 6 (adaptive $L_{ij}$) | `commCost`, `distIndicator`, `commCost_eq_binary_form`, `IsAdmissibleTree`, `IsOptimalTree`, `internalCount`, `maxDiameter`, `adaptiveDiameter`, `IsAdmissibleTree.not_adj_leaves`, `IsAdmissibleTree.exists_adj_internal`, `IsAdmissibleTree.card_leaf_neighbors_le_one`, `IsAdmissibleTree.dist_le_maxDiameter`, `IsAdmissibleTree.dist_le_adaptiveDiameter` |
| `SectionThree.lean` | Sec. 3, Theorem 1 combinatorial reduction (lines 140–145) | `TwoHubVert`, `twoHubDeg`, `twoHubReq`, `twoHubTree`, `isAdmissibleTree_twoHubTree`, `eq_twoHubTree_of_isAdmissibleTree`, `weightedCut`, `commCost_twoHubTree`, `isOptimalTree_twoHubTree_iff_min_weightedCut` |
| `NPCompleteness.lean` | Sec. 3, Theorem 1 (``, lines 136–148) | `FixedDegORSTPInstance`, `encodeFixedDegORSTP`, `fixedDegORSTPLanguage`, `fixedDegORSTPLanguage_inNP`, `minBisectionToORSTP`, `polyTimeManyOneReducible_minBisection_fixedDegORSTP`, `th_NP_isNPHard`, `th_NP` |
| `DefoliatedQAP.lean` | Sec. 4.1.1 (``, Eq. (2), Problem **F0Q** Eqs. (3a)–(3c)) | `IsDefoliatedTree`, `IsLeafAssignment`, `defoliateTree`, `leafAssignOfTree`, `reconstructTree`, `IsAdmissibleTree.defoliate_and_assign`, `dist_reconstructTree`, `f0qObj`, `commCost_reconstructTree_eq_f0qObj_add_internal`, `min_commCost_reconstructTree_iff_min_f0qObj`, `isOptimalTree_top_iff_min_defoliated_f0qObj` |
| `BilinearLaplacian.lean` | Sec. 4 (line 204), Sec. 4.1.2 (Eq. (4), Prop. 1 Eq. (5), **F1Q** Eqs. (6a)–(6e), **F1Q$^\urcorner$**, Eqs. `(6b)'`/`(6e)'`), Sec. 6 (Table 4) | `lapMatrix_mul_distanceMatrix_eq_tree`, `prop_LD_dir`, `tree_edge_dist_step_or`, `IsF1QFeasible`, `isF1QFeasible_iff_tree_and_dist`, `isF1QOptimal_iff_tree`, `isF1QOptimal_iff_isOptimalTree`, `isF1QCornerFeasible_iff_isF1QFeasible`, `isF1QCornerOptimal_iff_isOptimalTree`, `weightedTreeDist`, `isWeightedF1QFeasible_iff_tree_and_dist` |
| `BinaryDistanceMIP.lean` | Sec. 4.1.3 (Eq. (7), **F2Q** Eqs. (8a)–(8i), Prop. 2 Eq. (9)), Sec. 4.2.3 (**F2L** Eqs. (13a)–(13k)), Sec. 6 (connected graphs with cycles) | `IsAdmissibleConnected`, `IsOptimalConnected`, `f2qObj`, `IsF2QRelaxedFeasible`, `IsF2QBinaryFeasible`, `prop_validity_F2Q_exists`, `prop_validity_F2Q_forall`, `f2q_connected_forall`, `IsF2LRelaxedFeasible`, `isF2QRelaxedFeasible_iff_exists_f2l`, `f2l_validity_exists`, `f2l_validity_forall`, `f2l_connected_forall` |
| `FlowAndIntegralMILP.lean` | Sec. 4.2.1 (**F0L** Eqs. (10a)–(10g)), Sec. 4.2.2 (Eq. (11), **F1L** Eqs. (12a)–(12j), Prop. 3, Eq. `(12c)'`), Sec. 6 | `f0lObj`, `IsF0LFeasible`, `f0l_validity_connected`, `f0l_validity_forall`, `connected_dist_eq_bellman`, `eq_dist_of_bellman`, `IsF1LRelaxedFeasible`, `IsF1LIntFeasible`, `prop_f1l_relaxed`, `prop_f1l_int`, `prop_f1l_exists`, `prop_f1l_relaxed_connected` |
| `FlowExtensions.lean` | Sec. 4.2.1 (line 530 no-return **F0L**), Sec. 4.2.2 (Eq. `(12c)'` weighted **F1L**), Sec. 6 (Table 4) | `f0l_noReturn_printed_tree_counterexample`, `flowDistMatrix`, `IsF0LNoReturnFeasible`, `IsF0LNoReturnOptimal`, `IsF0LNoReturnFeasible.sum_flow_eq_dist`, `isF0LNoReturnOptimal_iff_tree`, `exists_isF0LNoReturnOptimal_iff_tree`, `f0l_noReturn_cycle_counterexample`, `weightedTreeDist_triangle`, `IsWeightedF1LFeasible`, `IsWeightedF1LOptimal`, `weighted_f1l_validity_forall`, `weighted_f1l_validity_exists` |

# Proportional Network Connectivity (`arXiv:2106.16242v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On proportional network connectivity* (`arXiv:2106.16242v2`).

## Formalization Notes

Notes on statement discrepancies encountered when formalizing *On proportional network connectivity* (`arXiv:2106.16242v2`, compiled source `NetworkConnectivity.tex`, lines 1–688), together with their repairs and compiling Lean 4 counterexamples. All Lean modules compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without `sorry`.

---

### 1. Cycle Graph COPVC Inner Floor Argument (Section 3.1, Corollary 3.2, Lines 178–180)

- **Paper statement**: $CO_v^r(C_n) = \lfloor (n - 1) / (\lfloor r(n - 1) \rfloor + 1) \rfloor + 1$ for all $r \in (0, 1)$.
- **Note**: Deleting one vertex from $C_n$ leaves $P_{n - 1}$, whose failure-state threshold for $C_n$ remains $\lfloor rn \rfloor$ (proportional to the original order $n$), not $\lfloor r(n - 1) \rfloor$.
- **Counterexample (`cycleGraph_four_cov_counterexample`)**: For $n = 4$ and $r = 3 / 4$, we have $\lfloor rn \rfloor = 3$, so deleting one vertex leaves $P_3$ of order $3 \le 3$, giving $CO_v^{3/4}(C_4) = 1$, whereas $\lfloor 3 / (\lfloor (3/4) \cdot 3 \rfloor + 1) \rfloor + 1 = \lfloor 3 / 3 \rfloor + 1 = 2$.
- **Amended theorem (`cov_cycleGraph`)**: For $n \ge 3$ and $r \in (0, 1)$, $CO_v^r(C_n) = \lfloor (n - 1) / (\lfloor rn \rfloor + 1) \rfloor + 1$.

### 2. Complete Bipartite Graph COPVC Small-Threshold Regime (Section 3.1, Theorem 3.4, Lines 196–198)

- **Paper statement**: For $a \le b$ and all $r \in (0, 1)$, $CO_v^r(K_{a,b}) = \min\{a, a + b - \lfloor r(a + b) \rfloor\}$.
- **Note**: The proof assumes $\lfloor r(a + b) \rfloor \ge 1$ (so that an isolated vertex of order $1$ is in a failure state). When $r(a + b) < 1$, even a single surviving vertex violates the component bound $\le r(a + b)$, so all $a + b$ vertices must be removed.
- **Counterexample (`completeBipartiteGraph_cov_counterexample`)**: For $K_{1,2}$ ($a = 1, b = 2$) and $r = 1 / 4$, $r(a + b) = 3 / 4 < 1$, so $CO_v^{1/4}(K_{1,2}) = 3$, whereas $\min\{1, 3 - \lfloor 3 / 4 \rfloor\} = 1$.
- **Amended theorems**: `cov_completeBipartiteGraph` establishes the formula under $1 \le r(a + b)$, and `cov_completeBipartiteGraph_all` gives the full piecewise formula equal to $a + b$ when $r(a + b) < 1$ and $\min\{a, a + b - \lfloor r(a + b) \rfloor\}$ otherwise.

### 3. Edge-Connectivity Domain Condition $1 \le \lfloor rn \rfloor$ and Prose Notes (Section 3.2, Theorem 3.5 & Corollary 3.6, Lines 216–265; Section 4.2, Lines 416–452)

- **Formalization note**: For any graph $G$ on $n \ge 1$ vertices, deleting edges never reduces component order below $1$. Consequently, $\mathrm{COPED}(G)$ is empty and $CO_e^r(G)$ is undefined unless $1 \le \lfloor rn \rfloor$ (equivalently $1 \le rn$). All edge-connectivity theorems (`coe_pathGraph`, `coe_cycleGraph`, `coe_completeGraph`, `coeMin_mono`, `coeMin_succ_le`, `coeMin_eq`, `coeMax_mono`, `coeMax_succ_le`, `coeMax_eq_zero_of_lt_floor`) state this hypothesis explicitly (or derive it from $0 \le q < \lfloor rn \rfloor$).
- **Minor prose slips**: On line 239, the motivation before Corollary 3.6 mentions vertex removal from $C_n$ producing $P_{n-1}$, whereas edge removal from $C_n$ produces $P_n$ (and `coe_cycleGraph` holds as stated via edge deletion to $P_n$). On line 265, the prose compares $CO_e^r(K_{a,b})$ with $\lambda_c^k(K_{a,b})$ defined as keeping all components of order at most $k - 1$, which aligns with $\lfloor rn \rfloor = k - 1$ rather than $\lfloor rn \rfloor = k$.

### 4. Maximal Failure-State Graph Description (Section 4.0, Lemma 4.4, Line 294)

- **Paper statement**: States the edge bound $p\binom{\lfloor rn \rfloor}{2} + \binom{q}{2}$ for $n = p\lfloor rn \rfloor + q$ ($0 \le q < \lfloor rn \rfloor$), and then describes the extremal graph as "the disjoint union of $\lfloor rn \rfloor$ copies of $K_p$ with $K_q$".
- **Note**: The prose swaps $p$ and $\lfloor rn \rfloor$; the formula and proof use $p$ copies of $K_{\lfloor rn \rfloor}$ together with $K_q$.
- **Counterexample (`lemma_4_4_disjoint_union_counterexample`)**: For $n = 6$ and $r = 1 / 3$ ($\lfloor rn \rfloor = 2, p = 3, q = 0$), the swapped graph $K_3 \sqcup K_3$ has component order $3 > 2$ (not a failure state) and $6$ edges, whereas $K_2 \sqcup K_2 \sqcup K_2$ is a failure state with $3 = 3\binom{2}{2} + \binom{0}{2}$ edges.
- **Amended theorems**: `card_edgeFinset_le_of_isFailureState` and `exists_isFailureState_mem_graphClass`.

### 5. Maximum Value of $CO_v^{r^-}(G(n, m))$ (Section 4.1, Lemma 4.5(d), Lines 323 & 335)

- **Paper statement**: States that the maximum possible value of $CO_v^{r^-}(G(n, m))$ is $n - \lfloor n / \lfloor rn \rfloor \rfloor$.
- **Note**: By Theorem 3.3, $CO_v^r(K_n) = n - \lfloor rn \rfloor$, rather than $n - \lfloor n / \lfloor rn \rfloor \rfloor$ ($= n - p$).
- **Counterexample (`covMin_max_counterexample`)**: For $n = 6$ and $r = 1 / 2$, $\lfloor rn \rfloor = 3$, so $CO_v^{1/2^-}(G(6, 15)) = CO_v^{1/2}(K_6) = 6 - 3 = 3$, whereas $6 - \lfloor 6 / 3 \rfloor = 4$.
- **Amended theorem (`covMin_choose_two`)**: $CO_v^{r^-}(G(n, \binom{n}{2})) = n - \lfloor rn \rfloor$ for $r \ge 0$.

### 6. Piecewise Closed Form Indexing for $CO_v^{r^-}(G(n, m))$ (Section 4.1, Theorem 4.7, Line 392)

- **Paper statement**: For $n = p\lfloor rn \rfloor + q$ ($0 \le q < \lfloor rn \rfloor$), $A = p\binom{\lfloor rn \rfloor}{2} + \binom{q}{2}$, and $B = A + q p \lfloor rn \rfloor$, labels $m$ as $m_t$ if $A + t p \lfloor rn \rfloor < m \le A + (t + 1) p \lfloor rn \rfloor$ for $0 < t \le q$, giving value $t$.
- **Note**: Using $0 < t \le q$ and $A + tp\lfloor rn \rfloor < m \le A + (t+1)p\lfloor rn \rfloor$ shifts the second regime by one step: it omits the interval $(A, A + p\lfloor rn \rfloor]$ (which maps to $1$), and its last subinterval $(B, B + p\lfloor rn \rfloor]$ overlaps the block $C_{i, j}$ thresholds (giving value $q$ where the true connectivity exceeds $q$).
- **Counterexamples**:
  - `covMin_piecewise_counterexample_gap`: At $n = 5, r = 1 / 2, m = 4$ ($K = 2, p = 2, q = 1, A = 2, B = 6$), $CO_v^{1/2^-}(G(5, 4)) = 1$, yet $m = 4$ satisfies none of the literal interval conditions.
  - `covMin_piecewise_counterexample_overlap`: At $n = 5, r = 1 / 2, m = 9$, $m = 9$ simultaneously satisfies the literal $t = 1$ branch ($6 < 9 \le 10$, giving $1$) and the $i = 1, j = K$ branch ($C_{1,2} = 8 < 9 \le 10 = C_{2,1}$, giving $3$), while the true value is $CO_v^{1/2^-}(G(5, 9)) = 3$.
- **Amended theorem (`covMin_piecewise`)**: Uses $1 \le t \le q$ and $A + (t - 1)p\lfloor rn \rfloor < m \le A + tp\lfloor rn \rfloor$.

### 7. Path-Graph Lower Bound Edge-Count Domain (Section 4.3.3, Line 546)

- **Paper statement**: States that Theorem 3.5 implies $CO_e^{r^+}(G(n, m)) \ge \lfloor (n - 1) / \lfloor rn \rfloor \rfloor$.
- **Note**: For $P_n$ to embed in a graph of $G(n, m)$, one needs $n - 1 \le m \le \binom{n}{2}$.
- **Counterexample (`coeMax_ge_coe_pathGraph_counterexample`)**: At $n = 4, m = 0, r = 1 / 2$, $CO_e^{1/2^+}(G(4, 0)) = 0 < 1 = \lfloor (4 - 1) / \lfloor 2 \rfloor \rfloor$.
- **Amended theorem (`coeMax_ge_coe_pathGraph`)**: Proves the lower bound under $n - 1 \le m \le \binom{n}{2}$ and $1 \le \lfloor rn \rfloor$.

### 8. Component-Partition Conjecture Formulation (Section 4.3.3, Conjecture 4.12, Lines 550–554)

- **Formalization note**: Conjecture 4.12 asks for $G \in G(n, m)$ attaining $CO_e^{1/k}(G) = CO_e^{1/k^+}(G(n, m))$ whose failure state can be written as the union of $k$ components of order $n / k$. If interpreted literally as $k$ connected components of order exactly $n / k$ (`StrictComponentConjecture`), the statement fails when $m$ is too small (`not_strictComponentConjecture_four_zero` at $n = 4, m = 0, k = 2$). Line 554 (writing "$n = 2$" for $k = 2$) clarifies the intended reading: the vertex sets of the surviving components partition $V(G)$ into $k$ equal parts of size $n / k$. This balanced $k$-partition formulation is formalized as `ComponentConjecture` and characterized at $k = 2$ by `componentConjecture_two_iff`.

### 9. Heuristic Proof Outline for the $r = 1 / 2$ Upper Bound (Section 4.3.3, Conjecture 4.15, Lines 588–607)

- **Outline discrepancies**:
  1. Line 601 states $CO_e^{1/2}(G) \le \frac{n^2}{4} - b(\overline{G})$ (writing $\frac{n^2}{2} - b(\overline{G})$ first in the same sentence), inverting the direction of the max-cut inequality over all (possibly unbalanced) bipartitions of $\overline{G}$. Counterexample `coe_half_gt_quarter_sq_sub_maxCutSize_compl` constructs $G = K_2 \sqcup K_4$ on $n = 6$ vertices (where neither $G$ nor $\overline{G} = K_{2,4}$ has isolated vertices), yielding $CO_e^{1/2}(G) = 3 > 1 = 6^2 / 4 - b(\overline{G})$.
  2. Line 604 simplifies $\frac{n^2}{4} - \frac{1}{2}(\overline{m} + \frac{1}{3}n)$ (with $\overline{m} = \binom{n}{2} - m$) to $\frac{m}{2} + \frac{7n}{12}$, whereas algebraically $\frac{n^2}{4} - \frac{1}{2}(\frac{n(n-1)}{2} - m + \frac{n}{3}) = \frac{m}{2} + \frac{n}{12}$. Counterexample `completeGraph_four_exceeds_one_twelfth` shows that $K_4$ ($n = 4, m = 6$) has $CO_e^{1/2}(K_4) = 4 > \frac{6}{2} + \frac{4}{12} = \frac{10}{3}$, so $\frac{m}{2} + \frac{n}{12}$ does not hold in general.
- **Unconditional resolution (`coeMax_half_le_quarter`, `coeMax_half_le_seven_twelfths`)**: Despite the gaps in the outline, Conjecture 4.15—that $CO_e^{\frac{1}{2}^+}(G(n, m)) \le \frac{m}{2} + \frac{7n}{12}$ for even $n$—is **true** unconditionally—without assuming Conjecture 4.12—via averaging over all $\binom{n}{n/2}$ balanced vertex bisections, which proves the stronger sharp bound $CO_e^{\frac{1}{2}^+}(G(n, m)) \le \frac{m}{2} + \frac{n}{4}$.

## Source & Attribution

- **Title**: *On proportional network connectivity*
- **Author(s)**: Ashley Armbruster, Jieqi Di, Nicholas Hanson, Nathan Shank
- **Copyright**: Copyright © 2021 Ashley Armbruster, Jieqi Di, Nicholas Hanson, Nathan Shank (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.16242 (`arXiv:2106.16242v2`, updated 2021-07-23); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source scope**: Covers the full compiled LaTeX text of `NetworkConnectivity.tex` (`arXiv:2106.16242v2`, lines 1–688 stopping at `\end{document}`).
- **Background theorems proved from scratch**: The extremal bipartite subgraph bounds of Edwards (1973) and Erdős–Gyárfás–Kohayakawa (1997) cited in Section 4.3.3 (Theorem 4.14) are formalized completely from scratch in `PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSubgraph` and `PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSubgraphBounds`.
- **Conjectures & unconditional results**:
  - Conjecture 4.12 (Section 4.3.3) is formalized as the `Prop` predicate `ComponentConjecture` (without being assumed as an axiom), together with its $k = 2$ equal-bipartition characterization `componentConjecture_two_iff`.
  - Conjecture 4.15 (Section 4.3.3)—that $CO_e^{\frac{1}{2}^+}(G(n, m)) \le \frac{m}{2} + \frac{7n}{12}$ for even $n$—is proved **unconditionally** (`coeMax_half_le_seven_twelfths`) via balanced-bisection averaging, establishing the sharper bound $\frac{m}{2} + \frac{n}{4}$ (`coeMax_half_le_quarter`).
  - Minor statement discrepancies uncovered during formalization (together with compiling counterexamples and amended formulations) are documented in `## Formalization Notes`.

## Module Overview

- `Papers/arxiv_2106_16242/Defs.lean`: Component order bounds, operating and failure states (`IsOperatingState`, `IsFailureState`), vertex and edge disconnecting sets (`copvd`, `coeds`), proportional connectivities (`cov`, `coe`), and extremal parameters (`covMax`, `covMin`, `coeMax`, `coeMin`) over `GraphClass n m`.
- `Papers/arxiv_2106_16242/GeneralClasses.lean`: Exact `cov` and `coe` formulas for path graphs `P_n`, cycle graphs `C_n`, complete graphs `K_n`, and complete bipartite graphs `K_{a,b}`, plus counterexamples and repairs for `C_n` and `K_{a,b}` vertex connectivity.
- `Papers/arxiv_2106_16242/MinExtremal.lean`: Maximal failure-state edge bound and construction, basic properties and exact threshold/piecewise characterizations of `covMin` and `coeMin`, plus counterexamples and repairs for Lemma 4.4, Lemma 4.5(d), and Theorem 4.7.
- `Papers/arxiv_2106_16242/MaxExtremal.lean`: Monotonicity, unit-step, and tail bounds for `covMax` and `coeMax`, and the near-complete graph example $K_n - \{e_1, e_2\}$.
- `Papers/arxiv_2106_16242/Bounds.lean`: Path-graph lower bound for `coeMax`, `ComponentConjecture` and its $k = 2$ characterization, Edwards and Erdős–Gyárfás–Kohayakawa bounds for $G(n, m)$, unconditional proof of the even-$n$ half-proportion upper bound, and proof-outline counterexamples.

## Source-to-Lean Correspondence

| Paper Item | Compiled TeX Lines | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2 Definitions | 108–134 | `IsOperatingState`, `IsFailureState`, `IsVertexDisconnectingSet`, `copvd`, `cov`, `IsEdgeDisconnectingSet`, `coeds`, `coe` |
| Section 3.1 Path COPVC (Theorem 3.1) | 153–155 | `cov_pathGraph` |
| Section 3.1 Cycle COPVC (Corollary 3.2) | 178–180 | `cov_cycleGraph`, `cycleGraph_four_cov_counterexample` |
| Section 3.1 Complete COPVC (Theorem 3.3) | 185–187 | `cov_completeGraph` |
| Section 3.1 Complete Bipartite COPVC (Theorem 3.4) | 196–198 | `cov_completeBipartiteGraph`, `cov_completeBipartiteGraph_all`, `completeBipartiteGraph_cov_counterexample` |
| Section 3.2 Path COPEC (Theorem 3.5) | 216–218 | `coe_pathGraph` |
| Section 3.2 Cycle COPEC (Corollary 3.6) | 241–243 | `coe_cycleGraph` |
| Section 3.2 Complete COPEC (Theorem 3.7) | 247–250 | `coe_completeGraph` |
| Section 4.0 $G(n,m)$ Extremal Defs | 273–289 | `GraphClass`, `covMax`, `covMin`, `coeMax`, `coeMin` |
| Section 4.0 Max Failure State (Lemma 4.4) | 293–296 | `card_edgeFinset_le_of_isFailureState`, `exists_isFailureState_mem_graphClass`, `lemma_4_4_disjoint_union_counterexample` |
| Section 4.1 $CO_v^{r^-}$ Properties (Lemma 4.5) | 317–325 | `covMin_mono`, `covMin_succ_le`, `covMin_eq_zero_of_le`, `covMin_choose_two`, `covMin_max_counterexample` |
| Section 4.1 $CO_v^{r^-}$ Threshold Thm (Theorem 4.6) | 355–368 | `covMinThreshold`, `covMin_eq_zero_of_le_threshold`, `covMin_eq_of_threshold_lt_le`, `covMin_eq_threshold` |
| Section 4.1 $CO_v^{r^-}$ Closed Form (Theorem 4.7) | 386–410 | `covMinBlockC`, `covMin_piecewise`, `covMin_piecewise_counterexample_gap`, `covMin_piecewise_counterexample_overlap` |
| Section 4.2 $CO_e^{r^-}$ Properties (Lemma 4.8) | 416–424 | `coeMin_mono`, `coeMin_succ_le`, `coeMin_eq_zero_of_le`, `coeMin_choose_two` |
| Section 4.2 $CO_e^{r^-}$ Closed Form (Theorem 4.9) | 443–452 | `coeMin_eq`, `coeMin_eq_ite` |
| Section 4.3.1 $CO_v^{r^+}$ Properties & Tails (Lemma 4.10) | 483–501 | `covMax_mono`, `covMax_succ_le`, `covMax_choose_two`, `covMax_eq_zero_of_lt_floor`, `covMax_eq_sub_floor_of_sub_lt` |
| Section 4.3.2 $CO_e^{r^+}$ Properties & Example (Lemma 4.11) | 518–538 | `coeMax_mono`, `coeMax_succ_le`, `coeMax_choose_two`, `coeMax_eq_zero_of_lt_floor`, `coeMax_choose_two_sub_two`, `coeMax_three_fourths_four_four` |
| Section 4.3.3 Path Lower Bound | 546 | `coeMax_ge_coe_pathGraph`, `coeMax_ge_coe_pathGraph_counterexample` |
| Section 4.3.3 Component Conjecture (Conjecture 4.12) | 550–554 | `ComponentConjecture`, `componentConjecture_two_iff`, `StrictComponentConjecture`, `not_strictComponentConjecture_four_zero` |
| Section 4.3.3 Bipartite Function Bounds (Theorem 4.14) | 563–576 | `bipartiteFunction_bounds` (using `SimpleGraph.maxCutSize`, `SimpleGraph.minBipartiteSubgraphSize`, `SimpleGraph.edwards_minBipartiteSubgraphSize`, `SimpleGraph.egk_no_isolated_maxCutSize_real`, `SimpleGraph.egk_connected_maxCutSize_real`) |
| Section 4.3.3 Half-Proportion Bound (Conjecture 4.15) | 581–607 | `coeMax_half_le_quarter`, `coeMax_half_le_seven_twelfths`, `coe_half_gt_quarter_sq_sub_maxCutSize_compl`, `completeGraph_four_exceeds_one_twelfth` |

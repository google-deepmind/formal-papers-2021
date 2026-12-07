# Truncated Metric Dimension for Finite Graphs (`arXiv:2106.14314v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard C. Tillquist, Rafael M. Frongillo, and Manuel E. Lladser,
*Truncated Metric Dimension for Finite Graphs* (`arXiv:2106.14314v1`).

## Source & Attribution

- **Title**: *Truncated Metric Dimension for Finite Graphs*
- **Author(s)**: Richard C. Tillquist, Rafael M. Frongillo, Manuel E. Lladser
- **Copyright**: Copyright © 2021 Richard C. Tillquist, Rafael M. Frongillo, Manuel E. Lladser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14314 (`arXiv:2106.14314v1`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every compiled definition, lemma, theorem, corollary, graph construction, and dynamic programming algorithm in `arxiv.tex` (`arXiv:2106.14314v1`), imported through [Papers/arxiv_2106_14314.lean](Papers/arxiv_2106_14314/), with all declarations strictly inside `namespace Papers.arxiv_2106_14314`.
- **Axioms**: Every theorem compiles with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external `megatheorem` axioms or open-conjecture hypotheses are assumed; cited Chartrand et al. (2000) background theorems used in Sections 3, 4.1, and 5 are proved directly inside this formalization.
- **Statement repairs and boundary remarks**:
  - Four mathematical discrepancies discovered in `arXiv:2106.14314v1` are documented with compiling Lean counterexamples and repaired statements in [Formalization Notes](#formalization-notes): (1) the order requirement $n \ge \delta + 2$ in Lemma 4.4 (``), (2) the index correction $C(w) \setminus \{x\}$ (for misprinted $C(u) \setminus \{x\}$) and $u \neq w$ in Section 5.2 Eqs. (4)–(5) and (13)–(14), (3) re-rooting at $v$ in Section 5.2 Algorithm 1 (``), and (4) the $k = 1$ vertex count $\widetilde{s}(\beta, 1) = 3\beta$ in Section 5.3.
  - The unproved informal conjecture in Section 5.3 (*"we believe, though do not show, that $\beta_k(\widetilde{S}_{\beta, k}) \le \beta_k(T)$ for any tree $T$ with $\widetilde{s}(\beta, k)$ vertices"*) is an open question in the source manuscript and is not asserted as a theorem.
  - Algorithm 1 (`treeBetaOneAlgorithm`) computes the optimal cardinality $\beta_1(T)$ matching the stated pseudocode and `treeBetaOneAlgorithm_eq_truncatedMetricDim`; the prose remark on recovering an explicit resolving set via argmin backtracking is mirrored by the constructive witness-extraction lemmas `exists_finset_card_eq_dpR` and `exists_finset_card_eq_dpR'''`.

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2106_14314/Defs.lean) | Secs. 1–2 (``, ``) | `truncatedEDist`, `truncatedDist`, `IsTruncatedResolving`, `truncatedMetricDim`, `nonemptyMetricDim`, `truncatedMetricDim_zero_eq_card_sub_one`, `truncatedMetricDim_antitone`, `truncatedMetricDim_eq_metricDim_of_diam_le` |
| [Preliminaries.lean](Papers/arxiv_2106_14314/Preliminaries.lean) | Sec. 2 (matrices, joins, $\beta = 1$) | `matrixTruncated`, `IsMatrixTruncatedResolving`, `matrixTruncatedMetricDim`, `matrixTruncatedMetricDim_distanceMatrix_eq`, `nonemptyMetricDim_eq_one_iff_nonempty_iso_pathGraph`, `connected_join`, `diam_join_le_two` |
| [Paths.lean](Papers/arxiv_2106_14314/Paths.lean) | Sec. 3 (``, ``) | `pathTruncatedMetricDimFormula`, `maxPathLen`, `truncatedMetricDim_pathGraph`, `truncatedMetricDim_eq_one_iff_nonempty_iso_pathGraph` |
| [CycleDist.lean](Papers/arxiv_2106_14314/CycleDist.lean) | Sec. 3 (cycle distances) | `dist_cycleGraph`, `cycle_dist_eq_min_arc`, `two_le_truncatedMetricDim_cycleGraph` |
| [CycleLowerBound.lean](Papers/arxiv_2106_14314/CycleLowerBound.lean) | Sec. 3 (`` lower bound) | `cycle_lower_bound_of_gt` |
| [Cycles.lean](Papers/arxiv_2106_14314/Cycles.lean) | Sec. 3 (``) | `truncatedMetricDim_cycleGraph` |
| [ExtremeGraphsTop.lean](Papers/arxiv_2106_14314/ExtremeGraphsTop.lean) | Sec. 4.1 (``, ``) | `truncatedMetricDim_one_lt_card_sub_one`, `truncatedMetricDim_top`, `truncatedMetricDim_eq_card_sub_one_iff_nonempty_iso_top`, `truncatedMetricDim_lt_card_sub_two_of_three_le_diam` |
| [ExtremeGraphsBipartite.lean](Papers/arxiv_2106_14314/ExtremeGraphsBipartite.lean) | Sec. 4.1 (`` multipartite) | `card_sub_two_le_completeBipartite`, `card_sub_two_le_join_bot`, `card_sub_two_le_join_sum_top`, `exists_bipartite_or_join_bot_of_diam_two` |
| [ExtremeGraphs.lean](Papers/arxiv_2106_14314/ExtremeGraphs.lean) | Sec. 4.1 (``) | `exists_join_sum_top_of_diam_two`, `diam_two_beta_eq_card_sub_two_iff`, `truncatedMetricDim_eq_card_sub_two_iff` |
| [DiameterDefs.lean](Papers/arxiv_2106_14314/DiameterDefs.lean) | Sec. 4.2 (``, ``) | `card_le_pow_add_truncatedMetricDim`, `truncatedMetricDim_le_pathGraph_diam_add`, `lollipopGraph`, `dist_lollipopGraph`, `diam_lollipopGraph` |
| [DiameterBounds.lean](Papers/arxiv_2106_14314/DiameterBounds.lean) | Sec. 4.2 (``) | `truncatedMetricDim_lollipopGraph`, `truncatedMetricDim_lollipopGraph_counterexample`, `diam_upper_sub_lollipop_le_one` |
| [TreesExteriorMajor.lean](Papers/arxiv_2106_14314/TreesExteriorMajor.lean) | Sec. 5 intro (Chartrand et al. Thm 5) | `IsExteriorMajor`, `assocLeaves`, `dist_eq_add_one_of_adj_isLeaf`, `nonemptyMetricDim_eq_card_leaves_sub_extMajor`, `minimal_resolving_eq_of_no_deg_two` |
| [TreesTk.lean](Papers/arxiv_2106_14314/TreesTk.lean) | Sec. 5.1 (``) | `tkPruneStep`, `tkDistPruneStep`, `IsInTkFamily`, `TkPruningSeq`, `TkDistPruningSeq`, `truncatedMetricDim_of_isInTkFamily`, `truncatedMetricDim_of_isInTkFamily_distPrune` |
| [TreesTkWitnesses.lean](Papers/arxiv_2106_14314/TreesTkWitnesses.lean) | Sec. 5.1 (witnesses) | `isInTkFamily_star4`, `distPruneSingletonWitness`, `tkPruneStep_eq_empty_of_isInTkFamily_one`, `V30`, `T30`, `twoStepTkWitness` |
| [TreesBetaOneDP.lean](Papers/arxiv_2106_14314/TreesBetaOneDP.lean) | Sec. 5.2 (locating dominating & DP specs) | `IsLocatingDominating`, `IsLocatingDominatingOn`, `dpR`, `dpR'`, `dpR''`, `dpR'''`, `dpRIn`, leaf base cases |
| [TreesBetaOneEqs.lean](Papers/arxiv_2106_14314/TreesBetaOneEqs.lean) | Sec. 5.2 (Eqs. (2)–(15)) | `dpRIn_eq`, `dpR''_eq`, `dpR'_eq`, `dpR'''_eq`, `dpR_eq`, `dpR_eq_expanded` |
| [TreesBetaOne.lean](Papers/arxiv_2106_14314/TreesBetaOne.lean) | Sec. 5.2 (``) | `evalDP`, `evalDP_eq`, `treeBetaOneAlgorithm`, `treeBetaOneAlgorithm_eq_truncatedMetricDim`, fixed-root and DP-misprint counterexamples |
| [TildeStarDefs.lean](Papers/arxiv_2106_14314/TildeStarDefs.lean) | Sec. 5.3 ($\widetilde{S}_{\beta, k}$ construction) | `TildeStarVert`, `tildeStarTree`, `isTree_tildeStarTree`, `card_tildeStarVert`, `card_tildeStarVert_one_counterexample` |
| [TildeStarDist.lean](Papers/arxiv_2106_14314/TildeStarDist.lean) | Sec. 5.3 ($\widetilde{S}_{\beta, k}$ distances) | `dist_tildeStarTree_root`, `dist_tildeStarTree_hub`, `isTruncatedResolving_tildeStarTree_hubs` |
| [ExtremeTrees.lean](Papers/arxiv_2106_14314/ExtremeTrees.lean) | Sec. 5.3 (``, $\beta_k(\widetilde{S}_{\beta, k})$) | `truncatedMetricDim_starGraph`, `truncatedMetricDim_tree_le_starGraph`, `truncatedMetricDim_tildeStarTree` |

## Shared Carriers Reused

- `SimpleGraph.IsMetricGenerator`, `SimpleGraph.metricDim`, and graph-isomorphism metric-dimension APIs from `PaperLib.Combinatorics.SimpleGraph.MetricDimension`.
- `SimpleGraph.distanceMatrix` from `PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian`.
- `SimpleGraph.join` from `PaperLib.Combinatorics.StructuralDecomposition.Modular`.
- `SimpleGraph.IsLeaf` and `SimpleGraph.leafFinset` from `PaperLib.Combinatorics.Caterpillar.Basic`.
- Rooted-tree paths, ancestors, sectors, children, and bridge-splitting distance decompositions from `PaperLib.Combinatorics.SimpleGraph.RootedTree` and `PaperLib.Combinatorics.SimpleGraph.TreeSplitting`.
- Cycle adjacency characterizations from `TauCeti.Combinatorics.SimpleGraph.CycleGraph`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2106_14314'
```

## Formalization Notes

This note records verified mathematical statement discrepancies encountered when formalizing
Richard C. Tillquist, Rafael M. Frongillo, and Manuel E. Lladser, *Truncated Metric Dimension for
Finite Graphs*, `arXiv:2106.14314v1` (`arxiv.tex`), along with
the exact Lean counterexamples and repaired statements proved under standard Lean axioms.

### 1. Lollipop Order Condition in Lemma 4.4 (``)

- **Source location**: `arxiv.tex`, Section 4.2, lines 413 and
  422–430 (``).
- **Discrepancy**: Lemma 4.4 states the formula
  $$\beta_k(U_{n,\delta}) = \begin{cases} n - \delta, & \text{if } \delta \le 2(k+1), \\ n - \delta + \beta_k(P_{\delta - 2k - 1}), & \text{otherwise} \end{cases}$$
  under the hypotheses $n \ge \delta$ and $\delta \ge 1$. When $n = \delta$, the clique part
  $K_{n-\delta+1} = K_1$ adds no vertices beyond the endpoint $c$, so $U_{\delta,\delta} \cong
  P_\delta$ has diameter $\delta - 1$ (rather than $\delta$) and $n - \delta = 0 < 1 \le
  \beta_k(U_{\delta,\delta})$. Even when $n = \delta + 1$, where the clique is $K_2$ and
  $\mathrm{diam}(U_{\delta+1,\delta}) = \delta$, the graph $U_{\delta+1,\delta} \cong P_{\delta+1}$
  may fail to satisfy $\beta_k(U_{\delta+1,\delta}) = 1$: the proof's argument requires at least
  two clique vertices outside the shared vertex $c$ (so $|K| \ge 3$, i.e., $n \ge \delta + 2$).
- **Lean counterexample**: `Papers.arxiv_2106_14314.truncatedMetricDim_lollipopGraph_counterexample`
  in [DiameterBounds.lean](Papers/arxiv_2106_14314/DiameterBounds.lean) verifies on $U_{4,3}$ ($n = 4$, $\delta = 3$,
  $k = 1$) that `(lollipopGraph 4 3).diam = 3` and `truncatedMetricDim (lollipopGraph 4 3) 1 = 2`
  (since $U_{4,3} \cong P_4$), contradicting `4 - 3 = 1`.
- **Repaired formalization**: `Papers.arxiv_2106_14314.truncatedMetricDim_lollipopGraph` in
  [DiameterBounds.lean](Papers/arxiv_2106_14314/DiameterBounds.lean) adds the sharp hypothesis `δ + 2 ≤ n` (together with
  `0 < k`, matching Section 2's standing convention).

### 2. Subtree Indices and Distinctness in Section 5.2 DP Recurrences (Eqs. (2)–(15))

- **Source location**: `arxiv.tex`, Section 5.2, lines 495 and
  509–539 (``, ``, ``, ``).
- **Discrepancy**:
  1. In Eqs. (5) (``) and (14) (``), the second inner
     summation over children of $w \in C(v)$ is misprinted as $\sum_{y \in C(u) \setminus \{x\}} R'(y)$
     instead of $\sum_{y \in C(w) \setminus \{x\}} R'(y)$ (contradicting the set decomposition
     $R_w = \{w\} \cup R''_{x_w} \cup \bigcup_{y \in C(w) \setminus \{x_w\}} R'_y$ on line 504).
  2. In Eqs. (4) (``) and (13) (``), the outer minimum writes
     $\min_{u, w \in C(v)}$ without `u ≠ w` while subtracting $\{u, w\}$ in
     $\sum_{x \in C(v) \setminus \{u, w\}} R(x)$.
  3. At leaves ($C(v) = \emptyset$), the unguarded recurrence in Eq. (2) (``)
     would evaluate an empty minimum, so line 495's leaf base values $R(v) = R'(v) = 1$,
     $R''(v) = 0$ (and $R'''(v) = +\infty$ when $v$ is a leaf) are required separately.
- **Lean counterexample**: `Papers.arxiv_2106_14314.dpR_eq_misprint_counterexample` in
  [TreesBetaOne.lean](Papers/arxiv_2106_14314/TreesBetaOne.lean) exhibits the 7-vertex tree `misprintTree` (root `0` with
  children `{1, 2}`, where `1` has one leaf child `3` and `2` has three leaf children `{4, 5, 6}`).
  On `misprintTree`, the verbatim misprinted branch expression evaluates to `≤ 3`, whereas the
  exact DP values are `dpR''' misprintTree hT 0 0 = 4` and `dpR misprintTree hT 0 0 = 4`.
- **Repaired formalization**: `Papers.arxiv_2106_14314.dpRIn_eq`, `dpR''_eq`, `dpR'_eq`,
  `dpR'''_eq`, `dpR_eq`, and `dpR_eq_expanded` in [TreesBetaOneEqs.lean](Papers/arxiv_2106_14314/TreesBetaOneEqs.lean)
  and leaf lemmas `dpR_leaf`–`dpR'''_leaf` in [TreesBetaOneDP.lean](Papers/arxiv_2106_14314/TreesBetaOneDP.lean) use
  `w ∈ (C v).erase u` (`u ≠ w`) and `(C w).erase x` for non-leaf nodes.

### 3. Fixed-Root Children vs. Re-Rooting in Algorithm 1 (``)

- **Source location**: `arxiv.tex`, Section 5.2, Algorithm 1,
  lines 544–560 (``).
- **Discrepancy**: Line 553 initializes `S ← {R(v)}` at a single root `v`, and lines 554–556
  iterate over all `v ∈ V` inserting $\sum_{u \in C(v)} R'''(u)$ using the children `C(v)` and
  subtrees $T_u$ relative to that fixed initial root. When $v$ is a leaf (other than the root),
  `C(v) = ∅`, so the empty sum equals $0 < 1 \le \beta_1(T)$. Even when restricted to non-leaf
  vertices $v \neq \text{root}$, summing over `C(v)` relative to a fixed root omits the ancestor
  branch of $T \setminus \{v\}$ attached via the parent of $v$, which can strictly underestimate
  $\beta_1(T)$ whenever the missing parent branch is not resolved for free by the remaining
  children.
- **Lean counterexamples**:
  - `Papers.arxiv_2106_14314.fixedRootAlgorithm_counterexample_path3` in
    [TreesBetaOne.lean](Papers/arxiv_2106_14314/TreesBetaOne.lean) verifies on $P_3$ rooted at `0` that the fixed-root
    algorithm returns `0 < 1 = (truncatedMetricDim (pathGraph 3) 1 : ℕ∞)`.
  - `Papers.arxiv_2106_14314.fixedRootAlgorithm_nonleaf_counterexample_path7` in
    [TreesBetaOne.lean](Papers/arxiv_2106_14314/TreesBetaOne.lean) verifies on $P_7$ rooted at internal vertex `2` that
    even at the non-leaf internal vertex `v = 3` (`C(3) = {4}`), the fixed-root sum
    `∑ u ∈ hT.childrenFinset 2 3, dpR''' (pathGraph 7) hT 2 u` equals `2`, strictly below
    `truncatedMetricDim (pathGraph 7) 1 = 3`.
- **Repaired formalization**: `Papers.arxiv_2106_14314.treeBetaOneAlgorithm` in
  [TreesBetaOne.lean](Papers/arxiv_2106_14314/TreesBetaOne.lean) re-roots $T$ at each candidate undominated vertex $v$
  (equivalently taking all neighbors $u \in N(v) = C_v(v)$ and evaluating `dpR''' T hT v u`),
  and `Papers.arxiv_2106_14314.treeBetaOneAlgorithm_eq_truncatedMetricDim` proves that this
  equals `(truncatedMetricDim T 1 : ℕ∞)` for every finite tree $T$ with $|V| \ge 2$.

### 4. Vertex Count $\widetilde{s}(\beta, k)$ at $k = 1$ (Section 5.3)

- **Source location**: `arxiv.tex`, Section 5.3, lines 581–583.
- **Discrepancy**: For $k = 1$, the construction of $\widetilde{S}_{\beta, k}$ specifies bridges of
  length $k + 1 = 2$ between $r_1$ and each $r_j$ ($j \in \{2, \dots, \beta\}$), rather than
  length $k$ as for $k \ge 2$. Each such bridge contains one internal vertex, adding $\beta - 1$
  vertices in total, whereas the closed-form formula printed on line 582,
  $$\widetilde{s}(\beta, k) = 1 + \beta(k + 1) + (\beta - 1)(k - 1 + \lfloor k^2 / 4 \rfloor),$$
  evaluates to $1 + 2\beta$ at $k = 1$ (missing the $\beta - 1$ internal bridge vertices), while
  the actual vertex count at $k = 1$ is $3\beta$. For all $k \ge 2$, the displayed formula is exact.
- **Lean counterexample**: `Papers.arxiv_2106_14314.card_tildeStarVert_one_counterexample` in
  [TildeStarDefs.lean](Papers/arxiv_2106_14314/TildeStarDefs.lean) proves `Fintype.card (TildeStarVert 2 1) = 6`, whereas
  `1 + 2 * (1 + 1) + (2 - 1) * (1 - 1 + 1 ^ 2 / 4) = 5`.
- **Repaired formalization**: `Papers.arxiv_2106_14314.card_tildeStarVert` in
  [TildeStarDefs.lean](Papers/arxiv_2106_14314/TildeStarDefs.lean) proves that `Fintype.card (TildeStarVert β k)` equals
  `3 * β` when `k = 1` and `1 + β * (k + 1) + (β - 1) * (k - 1 + k ^ 2 / 4)` when `k ≥ 2`.

### 5. Minor Typographical Notes

- **Corollary 3.2 (``, `arxiv.tex:306`)**: The display equation prints
  $\beta_i(C_n)$ instead of $\beta_k(C_n)$; `truncatedMetricDim_cycleGraph` in
  [Cycles.lean](Papers/arxiv_2106_14314/Cycles.lean) formalizes $\beta_k(C_n)$.
- **Section 5.1 Lemma 5.1 (``, `arxiv.tex:457–469`)**: Condition (4)
  removes all uniquely resolved vertices (`tkPruneStep`), which also removes a single vertex
  having representation $(k + 1, \dots, k + 1)$, whereas the proof (line 475) and the $|T_n| = 1$
  branch retain vertices with distance vector $(k + 1, \dots, k + 1)$ (`tkDistPruneStep`). Both
  interpretations are formalized and proved in `truncatedMetricDim_of_isInTkFamily` and
  `truncatedMetricDim_of_isInTkFamily_distPrune` in [TreesTk.lean](Papers/arxiv_2106_14314/TreesTk.lean).

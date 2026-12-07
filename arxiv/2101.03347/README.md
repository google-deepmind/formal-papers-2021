# A min-max regret approach for the Steiner Tree Problem with Interval Costs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the theoretical results in *A min-max regret approach for the Steiner Tree Problem with Interval Costs* (`arXiv:2101.03347`).

## Source & Attribution

- **Title**: A min-max regret approach for the Steiner Tree Problem with Interval Costs
- **Authors**: Iago A. Carvalho, Amadeu A. Coco, Thiago F. Noronha, and Christophe Duhamel
- **Copyright**: Copyright © 2021 the authors (retained under CC BY 4.0; no separate copyright line is supplied in the compiled TeX source)
- **Source**: [https://arxiv.org/abs/2101.03347](https://arxiv.org/abs/2101.03347) (`arXiv:2101.03347v1`, submission date 2021-01-09; no `vN` version suffix is present in the archived metadata)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original source material and this formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2101_03347.lean`, `Papers/arxiv_2101_03347/*.lean`) and this documentation (`README.md`) are an AI-generated adaptation of the source paper, translating definitions, formulations, algorithms, and proofs into Lean 4 and documenting four repaired formulation discrepancies under `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, formulations, algorithms, and guarantees from Sections 1, 3, 4, and 5 of `main.tex` (introduced from `frontMatter.tex`), together with the analytical warm-start relation noted in Section 6 and a concrete `Fin 4` non-terminal Steiner-hub benchmark (`Papers.arxiv_2101_03347.steinerHubBenchmark`).
- **Repaired statements**: Four notational/formulation discrepancies in Sections 3–4 (root commodity inclusion, doubled projection inequality, directed-arc worst-case scenario sum, and non-acyclic flow feasibility / Benders stopping index) are formalized in their mathematically repaired forms, with standalone counterexamples in `Papers/arxiv_2101_03347/Errata.lean` and `Papers/arxiv_2101_03347/Formulation.lean` and detailed explanations under `## Formalization Notes` below.
- **Out of scope**: Section 6 (``, Table 1) reports empirical CPLEX 12.6 computational experiments on SteinLib `WRP3-11`–`WRP3-15` benchmark instances and is not formalized.

## Module Structure

| Module / File | Source Section(s) | Summary |
| :--- | :--- | :--- |
| `PaperLib/Optimization/Combinatorial/SteinerTree.lean` | Reusable foundations | Steiner trees on `SimpleGraph.Subgraph`, edge-set injectivity, and undirected/bidirected multi-commodity flow equivalences |
| `PaperLib/Optimization/Combinatorial/IntervalRegret.lean` | Reusable foundations | Interval-data min-max regret, Averbakh's worst-case lemma, Benders finite termination, and Kasperski–Zieliński 2-approximation |
| `Papers/arxiv_2101_03347/Defs.lean` | Section 1 (``) | `steinerTrees`, `scenarioSet`, `optDetSteinerCost`, `steinerRegret`, `worstCaseSteinerScenario`, Averbakh's lemma, `steinerRobustCost`, `mmrStpOptVal`, `IsMMRSTPOptimal`, and diagonal deterministic reduction |
| `Papers/arxiv_2101_03347/Formulation.lean` | Section 3 (``) | Repaired deterministic STP multi-commodity flow ILPs, `0`–`1` bilevel ILP, linearized MILP (`IsMMRSTPMIPFeasible`, `IsDirectedMMRSTPMIPFeasible`), exact optimal-value theorems, and optimal-tree extraction |
| `Papers/arxiv_2101_03347/Benders.lean` | Section 4 (``), Section 6 warm-start | Tree-indexed and flow-indexed Benders master formulations, empty-pool unboundedness, cut-pool monotonicity, `mmrBendersUBSequence`, finite exact convergence (`mmrBenders_finite_termination`), and `mmrBenders_warmStart_le` |
| `Papers/arxiv_2101_03347/Heuristics.lean` | Section 5 (``), Section 6 comparison | Algorithm Mean (`IsAMSolution`) 2-approximation, Algorithm Upper (`IsAUSolution`) unboundedness witness, Algorithm Mean Upper (`amuSteinerTree`) 2-approximation and warm-start bound, and `Fin 4` benchmark (`steinerHubBenchmark`) |
| `Papers/arxiv_2101_03347/Errata.lean` | Sections 3–4 | Standalone counterexamples on `K_2` (`Fin 2`) and `K_3` (`Fin 3`) for the compiled-TeX discrepancies |
| `Papers/arxiv_2101_03347.lean` | Umbrella | Public re-export of all paper modules |

## Formalization Notes

All items below refer strictly to the compiled source `frontMatter.tex` and `main.tex` (`arXiv:2101.03347`). Un-`\input`ed files and `%`-commented lines are excluded.

### 1. Root Commodity Inclusion in Flow Conservation

- **Source location**: `main.tex`, Section 3 (``), equations `\eqref{eq:STP_flow}` (lines 94–102) and `\eqref{eq:MMR-STPFlow}` (lines 137–145), `arXiv:2101.03347`.
- **Discrepancy**: Flow conservation is written for every terminal `k ∈ Q` with right-hand side `1` when `j = r`, `-1` when `j = k`, and `0` otherwise. Since the root satisfies `r ∈ Q` (`frontMatter.tex:92`; `main.tex:90`), taking `k = r` and `j = r` selects the first branch (`1`), whereas summing flow conservation over all vertices `j ∈ V` cancels every arc variable to `0`, yielding `0 = 1`. Consequently, the literal constraints admit no feasible solution on any graph with `r ∈ Q`.
- **Counterexamples**:
  - `Papers.arxiv_2101_03347.not_exists_literalRootCommodityFlow` (`Papers/arxiv_2101_03347/Formulation.lean`) for arbitrary finite graphs with `r ∈ Q`.
  - `Papers.arxiv_2101_03347.not_exists_literalRootCommodityFlow_fin_two` (`Papers/arxiv_2101_03347/Errata.lean`) on the connected complete graph `K_2` (`Fin 2`) with `Q = {0, 1}`, `r = 0`, and `0 < l ≤ u`.
- **Repaired formulation**: Restricting commodity indices to `k ∈ Q` with `k ≠ r` in `SimpleGraph.IsUndirectedSteinerFlow` and `SimpleGraph.IsDirectedSteinerFlow` (`PaperLib/Optimization/Combinatorial/SteinerTree.lean`) restores feasibility and yields exact optimal-value equivalence (`Papers.arxiv_2101_03347.sInf_detStpUndirectedFlow_eq_optDetSteinerCost`, `Papers.arxiv_2101_03347.sInf_detStpDirectedFlow_eq_optDetSteinerCost`, `Papers.arxiv_2101_03347.sInf_mmrStpMipObj_eq_mmrStpOptVal`, `Papers.arxiv_2101_03347.sInf_directedMmrStpMipObj_eq_mmrStpOptVal`).

### 2. Doubled Coupling Inequality (`y_{ij}^k + y_{ij}^k ≤ x_{ij}`)

- **Source location**: `main.tex`, Section 3 (``), constraints `\eqref{eq:STP_projection}` (line 103) and `\eqref{eq:MMR-STPyAndZ}` (line 146), `arXiv:2101.03347`.
- **Discrepancy**: Both formulations print `y_{ij}^k + y_{ij}^k \leq x_{ij}` (`2 y_{ij}^k ≤ x_{ij}`). Because `x_{ij}, y_{ij}^k ∈ {0, 1}`, this forces `y_{ij}^k = 0` on every arc, making flow conservation unsatisfiable whenever `Q` contains at least one terminal `k ≠ r`. Moreover, symmetrizing the left-hand side to `y_{ij}^k + y_{ji}^k ≤ x_{ij}` while keeping directed arc variables `x_{ij}` forces both antiparallel arcs `x_{ij} = x_{ji} = 1` on each active edge, doubling the objective cost.
- **Counterexamples**:
  - `Papers.arxiv_2101_03347.not_exists_doubledCouplingBinaryFlow_fin_three` (`Papers/arxiv_2101_03347/Formulation.lean`) on `K_3` (`Fin 3`, `Q = {0, 1}`, `r = 0`).
  - `Papers.arxiv_2101_03347.not_exists_doubledCouplingBinaryFlow_fin_two` (`Papers/arxiv_2101_03347/Errata.lean`) on `K_2` (`Fin 2`, `Q = {0, 1}`, `r = 0`, `0 < l ≤ u`).
  - `Papers.arxiv_2101_03347.exists_symmetrizedDirectedArc_doubles_cost_fin_two` (`Papers/arxiv_2101_03347/Errata.lean`) showing that symmetrized coupling on directed `x_{ij}` forces objective `2 ≠ 1 = Papers.arxiv_2101_03347.optDetSteinerCost G Q c` on `K_2`.
- **Repaired formulation**: Use `y k u v ≤ xDir u v` with anti-parallel exclusion `xDir u v + xDir v u ≤ 1` in the bidirected model (`SimpleGraph.IsDirectedSteinerFlow`, `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible`), or `y k u v + y k v u ≤ x s(u, v)` on undirected edge variables (`SimpleGraph.IsUndirectedSteinerFlow`, `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible`). Both match `Papers.arxiv_2101_03347.optDetSteinerCost` and `Papers.arxiv_2101_03347.mmrStpOptVal`.

### 3. Directed-Arc Sum in the Worst-Case Scenario Subproblem

- **Source location**: `main.tex`, Section 3 (``), equations `\eqref{eq:genericObj}` (lines 118–127) and `\eqref{eq:MMR-STPRobustCost}` (line 136), `arXiv:2101.03347`.
- **Discrepancy**: Equations `\eqref{eq:genericObj}` and `\eqref{eq:MMR-STPRobustCost}` sum `(l_{ij} + (u_{ij} - l_{ij}) x_{ij}) z_{ij}` over directed arcs `(i, j) ∈ A`. Because an undirected edge `{i, j} ∈ E` corresponds to two opposite arcs `(i, j)` and `(j, i)`, two valid bidirected Steiner flows `x` and `z`—even sharing the same root `r`—can orient a shared undirected edge in opposite directions (`x_{ij} = 1, x_{ji} = 0` and `z_{ji} = 1, z_{ij} = 0`). The directed arc-by-arc product then evaluates `l_{ji}` instead of the worst-case upper weight `u_{ij}`, strictly underestimating the inner STP cost and inflating regret.
- **Counterexamples**:
  - `Papers.arxiv_2101_03347.exists_directedArcInnerCost_ne_worstCase_fin_three` (`Papers/arxiv_2101_03347/Formulation.lean`) on `K_3` (`Fin 3`, `Q = {0, 1}`, roots `0` and `1`), giving directed sum `1` versus true worst-case cost `5`.
  - `Papers.arxiv_2101_03347.exists_sameRoot_directedArc_regret_mismatch_fin_three` (`Papers/arxiv_2101_03347/Errata.lean`) on `K_3` (`Fin 3`, `Q = {0, 1, 2}`, **common root** `r = 0`, `l ≡ 1`, `u ≡ 10`), where paths `0 → 1 → 2` and `0 → 2 → 1` make the directed-arc sum `2` instead of `11` and inflate regret to `18 > 9 = Papers.arxiv_2101_03347.mmrStpOptVal G Q l u`.
- **Repaired formulation**: Evaluate the inner worst-case scenario cost over undirected edges `e : Sym2 V`, using `G.undirectedOfDirected xDir` in the bidirected formulation (`Papers.arxiv_2101_03347.bilevelInnerCost`, `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible`, `Papers.arxiv_2101_03347.IsDirectedMMRSTPMIPFeasible`, `Papers.arxiv_2101_03347.sInf_bilevelDirectedFlow_eq_mmrStpOptVal`, `Papers.arxiv_2101_03347.sInf_directedMmrStpMipObj_eq_mmrStpOptVal`).

### 4. Flow-Polytope Cycles and Benders Stopping Criterion Index

- **Source location**: `main.tex`, Section 3 (``, line 108) and Section 4 (``, line 163), `arXiv:2101.03347`.
- **Discrepancy**:
  1. Line 108 states that `\eqref{eq:STP_flow}`–`\eqref{eq:STP_yDomain}` enforce that `x` induces a spanning tree of `Q`. In fact, extra active edges forming cycles or isolated loops remain feasible in the flow polytope, so feasible `x` need not be acyclic. (Under nonnegative edge weights `0 ≤ l ≤ u`, minimization prunes redundant edges without raising cost or robust cost.)
  2. Line 163 writes the Benders continuation condition as `z^h < \min_{l \in \{1, \dots, h\}} \rho^{s(X^h)}(X^h)`, evaluating `X^h` rather than the minimization-indexed iterate `X^l` (and using undefined `\rho` for `Z`). Testing `z^h < Z(X^h)` instead of `z^h < \min_{0 ≤ k ≤ h} Z(X^k)` is not equivalent to termination at an optimal incumbent: an iteration `h` can satisfy `lb h = mmrStpOptVal = ub h` (attained by an earlier iterate `X^k`) while `Z(X^h) > lb h`.
- **Counterexamples**:
  - `Papers.arxiv_2101_03347.exists_nonAcyclic_steinerFlow_fin_three` (`Papers/arxiv_2101_03347/Errata.lean`): on `K_3` (`Fin 3`, `Q = {0, 1, 2}`, `r = 0`, `c ≡ 1`), `x ≡ 1` on all edges satisfies both `SimpleGraph.IsUndirectedSteinerFlow` and `SimpleGraph.IsDirectedSteinerFlow` while inducing cyclic `⊤` of cost `3 > 2 = Papers.arxiv_2101_03347.optDetSteinerCost G Q c`.
  - `Papers.arxiv_2101_03347.exists_benders_nonterm_zX_gt_incumbentMin` (`Papers/arxiv_2101_03347/Errata.lean`): on `K_3` (`Fin 3`, `Q = {0, 1}`, `l ≡ 1`, `u = (6, 2, 5)`), a valid Benders trajectory satisfies all hypotheses of `Papers.arxiv_2101_03347.mmrBenders_finite_termination`, hits `lb 1 = Papers.arxiv_2101_03347.mmrStpOptVal G Q l u = ub 1 = 4` at step `1` with optimal incumbent `X 0`, yet has `Z(X 1) = 6 > 4` and `¬ Papers.arxiv_2101_03347.IsMMRSTPOptimal G Q l u (X 1)`.
- **Repaired formulation**:
  - `Papers.arxiv_2101_03347.IsMMRSTPMIPFeasible.exists_isSteinerTree_le`, `Papers.arxiv_2101_03347.sInf_mmrStpMipObj_eq_mmrStpOptVal`, and `Papers.arxiv_2101_03347.exists_isMMRSTPOptimal_of_isMinOn_mip` (`Papers/arxiv_2101_03347/Formulation.lean`) extract an optimal Steiner tree under `0 ≤ l ≤ u`.
  - `Papers.arxiv_2101_03347.mmrBendersUBSequence` and `Papers.arxiv_2101_03347.mmrBenders_finite_termination` (`Papers/arxiv_2101_03347/Benders.lean`) track the running incumbent minimum `ub h = \min_{0 ≤ k ≤ h} Z(X^k)` and return an optimal incumbent `X^k` with `k ≤ T` upon termination `ub T ≤ lb T`.

### Minor Notational Clarifications

- **Scenario vs. tree-set symbols**: Section 1 defines `Γ` as the scenario set and `Φ` as the set of Steiner trees, whereas `\eqref{eq:MMR-STPRobustCost}` (`∀ z ∈ Γ`) and Section 4 (`Γ^h ⊆ Γ`, `Y^h ∈ Γ`) reuse `Γ` for the family of Steiner trees indexing cuts. The formalization keeps `Papers.arxiv_2101_03347.scenarioSet G l u` and `Papers.arxiv_2101_03347.steinerTrees G Q` distinct while using `Γ : Set G.Subgraph` for Section 4 cut pools.
- **Vertex-set symbol & inner notation**: `\eqref{eq:STP_flow}` and `\eqref{eq:MMR-STPFlow}` write `j ∈ N` for `j ∈ V`, and line 130 writes `F(y^{S^x}, S^x)` where Section 1 defines `z^S` and `S^x`. Both are normalized consistently in Lean.
- **Nonnegativity for cycle pruning**: `main.tex` line 2 states `c_{ij} ∈ \mathbb{N}_+` (and the abstract states `c_{ij} ∈ \mathbb{N}`), while Section 3 omits explicit `0 ≤ l_{ij}` when passing to the flow MILP. The MILP completeness and optimal-tree extraction theorems in `Formulation.lean` and `Benders.lean` assume `∀ e ∈ G.edgeSet, 0 ≤ l e ∧ l e ≤ u e`.

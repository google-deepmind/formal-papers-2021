# Exact Reliability Optimization for Series-Parallel Graphs Using Convex Envelopes (`arXiv:2107.13333`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the mathematical framework, definitions, propositions, remarks, and Theorem 1 of Javiera Barrera, Eduardo Moreno, Gonzalo Muñoz, and Pablo Romero, *Exact reliability optimization for series-parallel graphs using convex envelopes* (*Networks* 80:235–248, 2022, `arXiv:2107.13333`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source (`arxiv.tex`, `arXiv:2107.13333`) during formalization in Lean 4, together with Lean counterexamples and amended statements in [Envelopes.lean](Papers/arxiv_2107_13333/Envelopes.lean).

### 1. Branch Inequality Direction in Equation (2) (Section 3.2)

- **Source location**: `arxiv.tex`, Section 3.2 (``), Equation (2) (lines 244–247).
- **Note**: Equation (2) states the concave envelope of $f_1(x, y) = x \cdot y$ on $[L_x, U_x] \times [L_y, U_y]$ ($0 \le L_x \le U_x \le 1$, $0 \le L_y \le U_y \le 1$) as
  $$f_1(x,y) = x \cdot y \le \begin{cases} U_x y + x L_y - U_x L_y & \text{if } y - L_y \ge \frac{U_y - L_y}{U_x - L_x}(x - L_x), \\ x U_y + L_x y - L_x U_y & \text{if not.} \end{cases}$$
  Since $(U_x - L_x)(y - L_y) \ge (U_y - L_y)(x - L_x)$ is equivalent to $U_x y + x L_y - U_x L_y \ge x U_y + L_x y - L_x U_y$, this branch condition selects the pointwise **maximum** rather than the pointwise **minimum** of the two McCormick overestimating planes. On $[0, 1]^2$, the piecewise expression evaluates to $\max(x, y)$, which is convex rather than concave whenever $L_x < U_x$ and $L_y < U_y$. (In Section 3.3, `\eqref{eq:convexrelax}`, lines 313–316, both linear inequalities are imposed simultaneously, which enforces the pointwise minimum.)
- **Lean counterexample**: `Papers.arxiv_2107_13333.paperEq2Piecewise`, `Papers.arxiv_2107_13333.not_concaveOn_paperEq2Piecewise_unitSquare`, and `Papers.arxiv_2107_13333.not_concaveOn_paperEq2Piecewise` in [Envelopes.lean](Papers/arxiv_2107_13333/Envelopes.lean) (for $[0, 1] \times [0, 1]$, at $(0, 1)$ and $(1, 0)$ with midpoint $(1/2, 1/2)$, `paperEq2Piecewise 0 1 0 1 (1/2, 1/2) = 1/2 < 1`).
- **Formalized statement**: Reversing the branch condition to $y - L_y \le \frac{U_y - L_y}{U_x - L_x}(x - L_x)$ (taking the pointwise minimum $\min(U_x y + x L_y - U_x L_y,\, x U_y + L_x y - L_x U_y)$) yields `Convex.mccormickConcaveEnv Lx Ux Ly Uy (x, y)`, which is proved in `Papers.arxiv_2107_13333.isConcaveEnvelopeOn_f1` to be the concave envelope of $f_1$ on $[L_x, U_x] \times [L_y, U_y]$.

### 2. Branch Condition Variables in Equation (6) (`\eqref{eq:cuts}`, Section 3.3)

- **Source location**: `arxiv.tex`, Section 3.3 (``), Equation (6) (`\eqref{eq:cuts}`, lines 327–328; cf. line 349).
- **Note**: Equation (6) writes the tangent hyperplane cutting plane for $\ave{f}_3(x, y)$ at $(x^*, y^*) \in [0, U_x] \times [0, U_y] \setminus \{(0, 0)\}$ with branch guard `if x / U_x \ge y / U_y` depending on the evaluation variables $(x, y)$ rather than the tangency point $(x^*, y^*)$. Because the active branch depends on $(x, y)$, the expression is piecewise linear rather than a single linear inequality; furthermore, for $(x^*, y^*) = (0, U_y)$ on $[0, 1]^2$ and $(x, y) = (1, 1/2)$, the guard $x / U_x \ge y / U_y$ ($1 \ge 1/2$) selects the first branch and evaluates to $0 < 1/2 = \ave{f}_3(1, 1/2)$, whereas line 349 notes that the tangent hyperplane at $(0, U_y)$ is $x$.
- **Lean counterexample**: `Papers.arxiv_2107_13333.paperEq6LiteralCut` and `Papers.arxiv_2107_13333.not_valid_paperEq6LiteralCut_at_corner` in [Envelopes.lean](Papers/arxiv_2107_13333/Envelopes.lean) (`paperEq6LiteralCut 1 1 0 1 (1, 1 / 2) < f3ConcaveEnv 1 1 (1, 1 / 2)`).
- **Formalized statement**: Guarding the branch by the tangency-point condition $x^* / U_x \ge y^* / U_y$ (equivalently $x^* U_y \ge y^* U_x$) yields `Papers.arxiv_2107_13333.f3TangentCut Ux Uy xStar yStar (x, y)`, which is proved in `Papers.arxiv_2107_13333.f3TangentCut_linear`, `f3ConcaveEnv_le_f3TangentCut`, `f3TangentCut_self`, `f3TangentCut_zero_Uy`, and `f3TangentCut_Ux_zero` to be a valid linear supporting hyperplane for $\ave{f}_3$ on $[0, U_x] \times [0, U_y]$ specializing to $x$ at $(0, U_y)$ and to $y$ at $(U_x, 0)$.

## Source & Attribution

- **Title**: *Exact reliability optimization for series-parallel graphs using convex envelopes*
- **Author(s)**: Javiera Barrera, Eduardo Moreno, Gonzalo Muñoz, Pablo Romero
- **Copyright**: Copyright © 2021 Javiera Barrera, Eduardo Moreno, Gonzalo Muñoz, Pablo Romero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.13333 (`arXiv:2107.13333v1`); DOI: https://doi.org/10.1002/net.22089; Networks, 80:235-248, 2022 (Rank #150)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized**: All mathematical definitions, algorithms, equations, Theorem 1 (``), Remark 1, cutting planes, branch-and-bound local refinements, and exact global optimality guarantees across Sections 2 and 3.1–3.5 (`arxiv.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.
- **Omitted**: Empirical solver benchmarks, random graph generator runs (``), and CPLEX/SCIP timing/gap plots in Sections 3.4, 3.6, and 4.
- **Formalization notes**: Two formula typos in Equations (2) and (6) are documented with Lean counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Source section | Lean module(s) | Key declarations (`Papers.arxiv_2107_13333`) |
|:--- |:--- |:--- |
| §2 (``, Alg. 1 ``) | [SeriesParallelDefs.lean](Papers/arxiv_2107_13333/SeriesParallelDefs.lean), [EdgeSubstitution.lean](Papers/arxiv_2107_13333/EdgeSubstitution.lean), [SeriesParallel.lean](Papers/arxiv_2107_13333/SeriesParallel.lean) | `SeriesParallelSeq`, `activeForest`, `card_activeForest`, `SeriesParallelSeq.rootGraph_connected`, `algComputeReliability`, `algComputeReliability_mono`, `IsSeriesParallelWith.allTerminalReliability_eq`, `exists_threeEdge_seriesParallel_witness` |
| §3.2 (``, Thm. 1 ``), §3.3 `\eqref{eq:cuts}`, §3.5.2 (``) | [Envelopes.lean](Papers/arxiv_2107_13333/Envelopes.lean) | `f1`, `f2`, `f3`, `continuousOn_f3_unitSquare`, `isConcaveEnvelopeOn_f1`, `isConcaveEnvelopeOn_f2`, `f3ConcaveEnv`, `isConcaveEnvelopeOn_f3`, `concaveOn_f3ConcaveEnv`, `convexOn_f3_ray`, `hessianQuadForm_f3Branch1`, `f3TangentCut`, `f3ConcaveEnv_le_f3TangentCut`, `f3FixedFirstTangentCut`, `f3BoxCornerCut1`, `f3BoxCornerCut2`, `f3BoxCornerCut1_lt_f3ConcaveEnv` |
| §3.1 (`` `\eqref{eq:mainmodel}`), §3.3 (`` `\eqref{eq:convexrelax}`), §3.5.1 (``, Remark 1) | [Optimization.lean](Papers/arxiv_2107_13333/Optimization.lean) | `ExactMINLPFeasible`, `ExactMINLPFeasible.objective_eq`, `series_quadratic_iff_f3`, `ConvexRelaxBounds`, `canonicalBounds_valid`, `ConvexRelaxFeasible`, `trueSelectionReliability_le_relaxActiveObj`, `convex_fiber_convexRelaxFeasible`, `ConvexRelaxFeasible.le_relaxActiveObj`, `bendersCutBasic`, `bendersCutUpper`, `bendersCutLower`, `remark1_exact_reliability_of_cut`, `remark1_global_optimality`, `exists_reliabilityOptimization_joint_witness` |
| Umbrella module | [arxiv-2107.13333.lean](Papers/arxiv_2107_13333/) | Re-exports `SeriesParallelDefs`, `EdgeSubstitution`, `SeriesParallel`, `Envelopes`, and `Optimization` |

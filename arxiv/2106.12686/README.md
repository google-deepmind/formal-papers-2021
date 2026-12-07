# Formalization of *Revisiting Gini for Equitable Humanitarian Logistics*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following statement discrepancies were identified while formalizing the compiled source
`main.tex` (`arXiv:2106.12686`, `arXiv:2106.12686v1`). Each item
is accompanied by a compiling Lean counterexample inside `Papers.arxiv_2106_12686` together
with the amended formulation.

### 1. Missing outer sum over active areas in the nonlinear ranking constraint (Section 3, line 206, ``)

- **Compiled source**: To enforce that the $j$-th ranked demand coverage does not exceed the
  $(j+1)$-st ranked demand coverage in scenario $s \in S$, line 206 writes
  $$\sum_{r \in R, n \in N} u_{ras} X_{rans} O_{ajs} \le \sum_{r \in R, n \in N} u_{ras} X_{rans} O_{a, j+1, s}, \quad \forall a \in A_s,\ j \in [|A_s|-1]$$
  (`ReliefProblem.IsLiteralNonlinearRanked` in `Defs.lean`).
- **Discrepancy and repair**: For any binary rank assignment $O_{ajs} \in \{0, 1\}$ with
  $\sum_{j \in [|A_s|]} O_{ajs} = 1$, each active area $a \in A_s$ has a unique rank $j^*(a)$ with
  $O_{a, j^*(a), s} = 1$. Whenever area $a$ receives strictly positive demand coverage
  $c_{as} = \sum_{r, n} u_{ras} X_{rans} > 0$, evaluating the printed inequality at $j = j^*(a)$
  if $j^*(a) < |A_s|$ yields $c_{as} \cdot 1 \le c_{as} \cdot 0 = 0$, a contradiction. Thus
  every area with positive coverage is forced into the top rank $j^*(a) = |A_s|$, making the
  column-sum constraint $\sum_{a \in A_s} O_{a, |A_s|, s} = 1$ infeasible whenever $|A_s| \ge 2$
  and at least two active areas have positive coverage. Summing over $a \in A_s$ on both sides
  yields
  $$\sum_{a \in A_s} \sum_{r \in R, n \in N} u_{ras} X_{rans} O_{ajs} \le \sum_{a \in A_s} \sum_{r \in R, n \in N} u_{ras} X_{rans} O_{a, j+1, s}, \quad \forall j \in [|A_s|-1]$$
  (`ReliefProblem.IsSummedNonlinearRanked` in `Defs.lean`), which compares the $j$-th and
  $(j+1)$-st ranked coverages and is equivalent to the big-$M$ linearization
  (`ReliefProblem.exists_isGiniScenarioLinearized_iff_isSummedNonlinearRanked` in
  `GiniFormulation.lean`).
- **Counterexamples**: On the well-posed two-area instance `erratumExampleProblem`
  (`erratumExampleProblem_isWellPosed`, `erratumExampleFirstStage_feasible`),
  `erratum_literal_nonlinear_ranking_infeasible` proves that no binary ranking matrix satisfies
  `IsLiteralNonlinearRanked` whenever both active areas receive strictly positive coverage, and
  `erratum_proportional_literal_ranking_infeasible` specializes this to the feasible proportional
  allocation `erratumProportionalAllocation` (`erratumProportionalAllocation_feasible`), whereas
  `erratum_proportional_summed_ranking_feasible` verifies that `erratumExampleRanking`
  (`erratumExampleRanking_isBinaryRanked`) satisfies `IsSummedNonlinearRanked` in
  `SerranaApplication.lean`.

### 2. Repeated index $\rho_{a's}$ in the displayed Mandell (1991) Gini formula (Section 4.2, line 388, ``)

- **Compiled source**: Following the linearized `GMD` constraints
  $t_{aa's} \ge \rho_{as} c_{a's} - \rho_{a's} c_{as}$ and
  $t_{aa's} \ge \rho_{a's} c_{as} - \rho_{as} c_{a's}$ (lines 384–385, where
  $c_{as} = \sum_{r \in R, n \in N} u_{ras} X_{rans}$), line 388 displays the Mandell (1991)
  formulation as
  $$G_s = \frac{1}{U_s} \sum_{a \in A, a' \in \{A : a' > a\}} \left|\rho_{a's} \sum_{r \in R, n \in N} u_{ras} X_{rans} - \rho_{a's} \sum_{r \in R, n \in N} u_{ra's} X_{ra'ns}\right|$$
  (`ReliefProblem.mandellGiniPrinted` in `Defs.lean`), printing $\rho_{a's}$ in both terms
  inside the absolute value.
- **Discrepancy and repair**: Repeating $\rho_{a's}$ in both terms factors $\rho_{a's}$ out of
  the absolute value, measuring differences in raw coverage $c_{as}$ rather than
  demand-proportional coverage $c_{as}/\rho_{as}$, so a perfectly proportional allocation
  $c_{as} = \alpha \rho_{as}$ has nonzero printed index whenever $\rho_{as} \neq \rho_{a's}$.
  Using $\rho_{a's} c_{as} - \rho_{as} c_{a's}$ (`ReliefProblem.mandellGiniRepaired` in
  `Defs.lean`) matches the linearized `GMD` constraints (`ReliefProblem.gmdLinearObjective_gmdMinimalAux_eq`)
  and agrees with the Lorenz-curve discrete Gini coefficient under uniform equity unit shares
  $\rho_{as} = 1/|A|$ (`ReliefProblem.mandellGiniRepaired_eq_scenarioGini_of_uniform_shares` in
  `ValidInequalityAndClusters.lean`).
- **Counterexample**: `erratum_mandell_printed_nonzero_at_proportional` in
  `SerranaApplication.lean` proves on `erratumExampleProblem` at the feasible proportional
  allocation `erratumProportionalAllocation` ($c_{0,0} = \frac{1}{2}\rho_{0,0} = \frac{1}{8}$,
  $c_{1,0} = \frac{1}{2}\rho_{1,0} = \frac{3}{8}$) that `mandellGiniRepaired = 0` whereas
  `mandellGiniPrinted = 3/8 > 0`.

## Source & Attribution

- **Title**: *Revisiting Gini for equitable humanitarian logistics*
- **Author(s)**: Douglas Alem, Aakil M. Caunhye, Alfredo Moreno
- **Copyright**: Copyright © 2021 Douglas Alem, Aakil M. Caunhye, Alfredo Moreno (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.12686 (`arXiv:2106.12686`, `arXiv:2106.12686v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2106_12686` are proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s, no extra axioms, and no
assumed open conjectures.

The formalization covers all analytical mathematical models, Lorenz-curve derivations, big-$M$
rank linearizations, two-stage stochastic program deterministic-equivalent reductions,
upper-bounding Lorenz valid inequalities, cluster-based Lorenz formulations (`GiniC`), benchmark
comparisons (`SP` and `GMD`), post-hoc out-of-sample evaluation identities, and Appendix A
Serrana region (Rio de Janeiro state, Brazil) case-study data and feasibility witnesses across
Sections 2–4 and Appendix A of the compiled LaTeX source
(`main.tex`). Empirical CPLEX solver runtime logs, 100-realization
Monte Carlo simulation summaries (`tab:stats`, `tab:payoff`, Figures `fig:map`, `tradeoff1`,
`Gini_Bound`), and off-line $k_s$-means clustering runs in Sections 4.3–4.4 are outside the
analytical scope. Two typographical discrepancies identified in the compiled source are
documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2106_12686`](Papers/arxiv_2106_12686/) | Root export | Re-exports all four paper modules |
| [`Defs`](Papers/arxiv_2106_12686/Defs.lean) | Sections 2–4.2 | Two-stage location-allocation problem data, feasibility predicates, demand coverage, discrete Lorenz Gini metrics, big-$M$ rank linearization constraints, upper-bounding Lorenz valid inequality predicates, cluster-based `GiniC` predicates, and `SP`/`GMD` benchmark objectives |
| [`GiniFormulation`](Papers/arxiv_2106_12686/GiniFormulation.lean) | Sections 2–3 | Piecewise-linear decision-driven Lorenz curve, trapezoidal quadrature formula for $G_s$, exactness of the unit big-$M$ rank linearization, and equivalence between the two-stage nonlinear recourse problem and the deterministic equivalent MIP `Gini` |
| [`ValidInequalityAndClusters`](Papers/arxiv_2106_12686/ValidInequalityAndClusters.lean) | Sections 3.1, 3.2, 4.2 | Three-trapezoid upper-bounding Lorenz valid inequality `\eqref{valI}` and LP relaxation bound, cluster-based Lorenz curve `GiniC` singleton equivalence with `Gini` and factorial search-space reduction, and `SP` and `GMD` / Mandell (1991) benchmark theorems |
| [`SerranaApplication`](Papers/arxiv_2106_12686/SerranaApplication.lean) | Sections 4.1, 4.4, Appendix A | Brazilian Serrana region input data tables (`13` areas, `6` aids, `4` sizes, `18` scenarios), well-posedness and feasible decision witnesses, post-hoc evaluation formulas `\eqref{eq:G}` and `\eqref{eq:U}`, and formalization notes counterexamples |

## Shared Upstream Foundations

General mathematical infrastructure is imported from `Mathlib`, `TauCeti`, and `PaperLib`
(`PaperLib.Optimization.LorenzCurve.Basic`,
`PaperLib.Optimization.LorenzCurve.Linearization`,
`PaperLib.Analysis.Convex.Majorization`,
`PaperLib.Statistics.Clustering.KMeans`, and `TauCeti.incSort`).

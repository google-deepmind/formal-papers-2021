# Improved Fast Iterative Algorithm for Eikonal Equation for GPU Computing (`arXiv:2106.15869`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuhao Huang, *Improved Fast Iterative Algorithm for Eikonal Equation for GPU Computing* (`arXiv:2106.15869`), built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on `Mathlib`, `TauCeti`, and `PaperLib.NumericalAnalysis.Eikonal`.

## Formalization Notes

All references below are to `paper1.tex` (`arXiv:2106.15869`, Yuhao Huang, *Improved Fast Iterative Algorithm for Eikonal Equation for GPU Computing*).

### 1. 2D Local Solver Branch Thresholds in Algorithms 1.1 and 1.2 (Section 3.1.1)

- **Source location**: `paper1.tex`, Section 3.1.1, Algorithm 1.1 and Algorithm 1.2 (in contrast with Equation (4) in Section 1).
- **Description**: In the two-dimensional Godunov upwind discretization (Equation (4)),
  $$\left[\frac{(\phi_{i,j}-\phi_{i,j}^{xmin})^+}{\Delta x}\right]^2 + \left[\frac{(\phi_{i,j}-\phi_{i,j}^{ymin})^+}{\Delta y}\right]^2 = \frac{1}{F_{i,j}^2},$$
  with $\Delta x, \Delta y > 0$ and $f_{i,j} > 0$, both upwind directions are active ($\phi_{i,j} > \max(\phi^{\min x}, \phi^{\min y})$) if and only if
  $$-\frac{\Delta y}{f_{i,j}} < \phi^{\min x} - \phi^{\min y} < \frac{\Delta x}{f_{i,j}}$$
  (reducing to $|\phi^{\min x} - \phi^{\min y}| < \delta / f_{i,j}$ on a square mesh $\Delta x = \Delta y = \delta$). Algorithms 1.1 and 1.2 instead test the discriminant-nonnegativity threshold $\sqrt{(\Delta x^2 + \Delta y^2)/f_{i,j}^2}$ (and $\sqrt{2}\,\delta / f_{i,j}$ in Algorithm 1.1). Whenever $\Delta x / f_{i,j} \le \phi^{\min y} - \phi^{\min x} \le \sqrt{(\Delta x^2 + \Delta y^2)/f_{i,j}^2}$ (or symmetrically for $\Delta y / f_{i,j}$), the quadratic branch produces a root strictly smaller than $\max(\phi^{\min x}, \phi^{\min y})$, violating upwind causality and failing Equation (4).
- **Formalized counterexamples and repaired declarations**:
  - `Papers.arxiv_2106_15869.paperAlgorithm1_1_counterexample` and `Papers.arxiv_2106_15869.paperAlgorithm1_2_counterexample` (`Papers/arxiv_2106_15869/LocalSolvers.lean`) verify that for $\delta = \Delta x = \Delta y = 1$, $a_x = 0$, $a_y = 7/5$, and $f = 1$, Algorithms 1.1 and 1.2 evaluate to $4/5 < 7/5$ with upwind residual $(4/5)^2 = 16/25 \neq 1$, whereas the unique causal solution of Equation (4) is $1$.
  - `Papers.arxiv_2106_15869.godunovLocal2DAnisotropic` and `Papers.arxiv_2106_15869.godunovLocal2DIsotropic` implement the upwind causality thresholds $\Delta x / f$ and $\Delta y / f$ and are proved equal to `NumericalAnalysis.godunovLocal` in `godunovLocal2DAnisotropic_eq_godunovLocal` and `godunovLocal2DIsotropic_eq_godunovLocal`.

### 2. 3D Local Solver Branch Thresholds in Algorithm 1.3 (Section 3.1.1)

- **Source location**: `paper1.tex`, Section 3.1.1, Algorithm 1.3 (in contrast with Equation (6)).
- **Description**: For sorted axial neighbor minima $a_1 \le a_2 \le a_3$ on a cubic mesh $\Delta x = \Delta y = \Delta z = \delta > 0$ with speed $f_{i,j,k} > 0$, Algorithm 1.3 tests $|a_1 - a_3| < \delta$ for the three-axis quadratic update and $|a_1 - a_2| < \delta$ for the two-axis quadratic update. Both conditions omit the speed factor $1 / f_{i,j,k}$, and for the three-axis update, causality $\phi_{i,j,k} > a_3$ in Equation (6) holds if and only if $(a_3 - a_1)^2 + (a_3 - a_2)^2 < (\delta / f_{i,j,k})^2$ rather than $|a_1 - a_3| < \delta / f_{i,j,k}$.
- **Formalized counterexample and repaired declaration**:
  - `Papers.arxiv_2106_15869.paperAlgorithm1_3_counterexample` (`Papers/arxiv_2106_15869/LocalSolvers.lean`) verifies that for $\delta = 1$, $a_1 = 0$, $a_2 = 0$, $a_3 = 4/5$, and $f = 1$, Algorithm 1.3 enters the three-axis branch and returns $(4 + \sqrt{43})/15 < 4/5 = a_3$, failing `godunovResidual3D`.
  - `Papers.arxiv_2106_15869.godunovLocal3DIsotropic` implements the exact causal branch conditions $(a_3 - a_1)^2 + (a_3 - a_2)^2 < (\delta / f)^2$ and $a_2 - a_1 < \delta / f$ and is proved equal to `NumericalAnalysis.godunovLocal` in `godunovLocal3DIsotropic_eq_godunovLocal`.

### 3. Typographical Index Repetition in Neighbor Minima (Section 3.1.1)

- **Source location**: `paper1.tex`, Section 3.1.1, Algorithms 1.1, 1.2, and 1.3.
- **Description**: In the pseudocode blocks for Algorithms 1.1, 1.2, and 1.3, the second argument of $\phi^{\min y}$ (and $\phi^{\min z}$ in 3D) is printed with a repeated negative offset $\min(\phi_{i,j-1}, \phi_{i,j-1})$ (and $\min(\phi_{i,j,k-1}, \phi_{i,j,k-1})$) instead of the forward axial neighbor $\phi_{i,j+1}$ (and $\phi_{i,j,k+1}$) given in Equation (4). The formalization uses the symmetric axial neighbor minimum `axialNeighborMin` ($\min(\varphi(x - e_\nu), \varphi(x + e_\nu))$).

## Source & Attribution

- **Title**: *Improved Fast Iterative Algorithm for Eikonal Equation for GPU Computing*
- **Author(s)**: Yuhao Huang
- **Copyright**: Copyright © 2021 Yuhao Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.15869 (`arXiv:2106.15869v3`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Proved under standard Lean axioms**: All mathematical content of the paper — the continuous normal-flow and crossing-time derivation of the stationary Eikonal equation (Section 1, Eqs. 1–3), the 2D and 3D Godunov upwind discretizations (Eqs. 4–6), the exact closed-form 2D anisotropic, 2D isotropic, and 3D isotropic quadratic local solvers (Section 3.1.1, repaired Algorithms 1.1–1.3), the discrete grid operator, causal fixed-point uniqueness, and minimal-value wavefront locking, the three-stage Improved Fast Iterative Method (Algorithm 2 and Section 3.2, Steps 1–3) including finite-step termination and global convergence to the unique discrete Godunov solution, and the mathematical models for Examples 1–5 (Section 4, Eqs. 7–9) — is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Out of scope**: Empirical GPU/CPU wall-clock execution timings and CUDA thread-block tuning curves (Tables 1–5 and Figures 2, 4, 6, 9, 11, 12) are experimental runtime measurements rather than mathematical theorems.
- **Source discrepancies**: Minor threshold and typographical discrepancies in Section 3.1.1 (Algorithms 1.1–1.3) are documented with compiling Lean counterexamples and repaired solvers in `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Eqs. 1–3, Fig. 1) | `PaperLib.NumericalAnalysis.Eikonal.Continuous`, `Papers.arxiv_2106_15869.LocalSolvers` | `NumericalAnalysis.normalVel`, `NumericalAnalysis.tangentialVel`, `NumericalAnalysis.IsStationaryEikonalOn`, `interfaceFlowEikonal`, `interfaceFlowEikonal_of_eventuallyEq` |
| Section 1 & 3.1.1 (Eqs. 4–6, Algs. 1.1–1.3) | `PaperLib.NumericalAnalysis.Eikonal.Basic`, `Papers.arxiv_2106_15869.LocalSolvers` | `NumericalAnalysis.godunovLocal`, `godunovResidual2D`, `godunovResidual3D`, `godunovLocal2DAnisotropic`, `godunovLocal2DIsotropic`, `godunovLocal3DIsotropic`, `paperAlgorithm1_1_counterexample`, `paperAlgorithm1_2_counterexample`, `paperAlgorithm1_3_counterexample` |
| Section 2.1 & 3.1.2 (Discrete Grid & Uniqueness) | `Papers.arxiv_2106_15869.GridOperators` | `AreAxialNeighbors`, `areAxialNeighbors_fin2_iff`, `axialNeighborMin`, `gridGodunovOp`, `IsGridGodunovFixedPoint`, `IsGridGodunovSupersolution`, `eq_of_isGridGodunovFixedPoint`, `wavefront_lock_of_supersolution_step` |
| Section 3.1.2 & 3.2 (Algorithm 2: iFIM Steps 1–3) | `Papers.arxiv_2106_15869.ImprovedFIM` | `ifimInit`, `ifimUpdateStep`, `ifimUpdateRun`, `isGridGodunovFixedPoint_of_active_empty_and_source_fixed`, `ifimRemedyInit`, `ifimRemedyStep`, `ifimRemedyRun`, `ifimRemedyRun_remedy_eq_empty`, `ifimRemedyRun_isFixedPoint`, `ifim_endToEnd_eq_unique_fixedPoint` |
| Section 4.1 & 4.2 (Examples 1–5, Eqs. 7–9, Figs. 8, 13, 14) | `Papers.arxiv_2106_15869.Examples` | `example1CrossingTime`, `example1_discrete_single_pass_exact`, `example2CrossingTime`, `example2_discrete_colliding_fronts_remedy`, `example3Speed`, `example3_eikonal_fast_block`, `example4Speed`, `example4_barrier_blocked`, `example4_gradient_descent_strict_decrease`, `example5Speed`, `example5Speed_contDiff`, `example5_discrete_wellPosed` |

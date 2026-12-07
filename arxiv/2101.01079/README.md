# Counter-Terrorism Analysis Using Cooperative Game Theory (`arXiv:2101.01079`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sung Chan Choi, *"Counter-terrorism analysis using cooperative game theory"* (`arXiv:2101.01079`, submitted 2020-12-22).

## Formalization Notes

Source: Sung Chan Choi, *"Counter-terrorism analysis using cooperative game theory"*, `arXiv:2101.01079` (submitted 2020-12-22).

None.

## Source & Attribution

- **Title**: *Counter-terrorism analysis using cooperative game theory*
- **Author(s)**: Sung Chan Choi
- **Copyright**: Copyright © 2020 Sung Chan Choi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01079 (`arXiv:2101.01079v1`); arXiv math.OC (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, geometric boundary characterizations, and theorems across Sections 1 and 2 of `arXiv:2101.01079` are formalized and proved in Lean 4 under standard Lean axioms on top of `Mathlib` and `PaperLib.Optimization.GameTheory.{Basic,Bargaining,ZeroSum}`.

## Module Map

- [`Papers/arxiv_2101_01079.lean`](Papers/arxiv_2101_01079/): Public umbrella module importing all formalization components.
- [`Papers/arxiv_2101_01079/BimatrixCooperative.lean`](Papers/arxiv_2101_01079/BimatrixCooperative.lean): General finite two-player bimatrix TU/NTU definitions (`tuMaxSum`, `tuDisagreement`, `tuMidpointSolution`, `ntuFeasibleSet`, `lambdaTransferMatrix`, `lambdaTransferSolution`), connection to `GameTheory.equalSurplusAlloc`, the planar Nash bargaining midpoint strict-improvement inequality (`nashProduct_midpoint_gt_of_ne`), and planar Nash bargaining existence and uniqueness (`existsUnique_isNashBargainingSol_planar`).
- [`Papers/arxiv_2101_01079/SymmetricCounterTerrorism.lean`](Papers/arxiv_2101_01079/SymmetricCounterTerrorism.lean): Section 1 symmetric $3 \times 3$ counter-terrorism bimatrix game (`symActionPayoff`, `symMatA`, `symMatB`, `symBimatrixPayoff`), prisoner's dilemma Nash equilibrium uniqueness at `(Deter, Deter)` with payoff `(-2, -2)`, TU midpoint solution `(2, 2)`, exact rhombic characterization of the NTU feasible payoff set and its two Pareto boundary segments, unique NTU Nash bargaining solution `(2, 2)` maximizing $(u + 2)(v + 2)$ at $16$, and NTU $\lambda$-transfer uniqueness at $\lambda^* = 1$.
- [`Papers/arxiv_2101_01079/GeneralCounterTerrorism.lean`](Papers/arxiv_2101_01079/GeneralCounterTerrorism.lean): Section 2 generalized four-parameter $(B, c, b, C)$ bimatrix (`genMatA4`, `genMatB4`, `genBimatrixPayoff4`) and two-parameter $(\alpha, \beta)$ reduction (`genMatU`, `genMatV`, `genBimatrixPayoff2`), TU midpoint solution $(2 - \alpha, 2 - \alpha)$ (and $(2B - c, 2B - c)$ in original units), supporting half-spaces and Pareto boundary segments across both slope regimes $\alpha \le \beta$ (two segments $P_1, P_2$) and $\alpha \ge \beta$ (four segments $Q_1^*, Q_1, Q_2, Q_2^*$), unique NTU Nash bargaining solution $(2 - \alpha, 2 - \alpha)$ with optimal Nash product $(4 - \alpha - \beta)^2$, and NTU $\lambda$-transfer uniqueness at $\lambda^* = 1$.
- `## Formalization Notes`: Record of formalization notes and source discrepancies (`None.`).

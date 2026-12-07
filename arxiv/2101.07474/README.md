# Formalization of *Indices of equilibrium points of linear control systems with saturated state feedback*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the theoretical results in Xiao-Song Yang and
Weisheng Huang, *Indices of equilibrium points of linear control systems with saturated state
feedback* (`arXiv:2101.07474v1`), proved entirely under standard Lean axioms with zero `sorry`s.
The Section 4 numerical ODE simulations in Figures 1 and 2 (`ms.tex:263-285`, claiming
`p_1, p_2 ∈ D` and `p_3 ∉ D`) are not formally integrated, while all algebraic, spectral, and
midpoint properties of the Section 4 example (Equation `(5)`) are proved.

## Source & Attribution

- **Title**: *Indices of equilibrium points of linear control systems with saturated state feedback*
- **Author(s)**: Xiao-Song Yang, Weisheng Huang
- **Copyright**: Copyright © 2021 Xiao-Song Yang, Weisheng Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07474 (`arXiv:2101.07474v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Axioms**: Every declaration in `Papers.arxiv_2101_07474` depends strictly on standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Minor notation clarifications**:
  - In Definition 3.1 (`ms.tex:201`), the index range of the rows of the feedback matrix
    `K : Matrix (Fin m) (Fin n) ℝ` is formalized as `i : Fin m` (matching `K = (k_1, …, k_m)^T`
    at `ms.tex:194`; `ms.tex:201` writes `i ∈ {1, …, n}`).
  - In Proposition 4.1 (`ms.tex:237-239`), the hypothesis is formalized for the **boundary**
    `frontier (attractionBasin A b k hM.le)` being homeomorphic to `S^{n-1}(1)` (matching the
    surrounding discussion at `ms.tex:233, 241`; `ms.tex:238` omits the word "boundary").
  - In the Section 4 example (`ms.tex:245-287`), we formally verify all algebraic and spectral
    properties of Equation `(5)` (anti-stability of `A`, eigenvalues `-1, -2, -3` and Hurwitz
    stability of `A + b k^T`, openness and boundedness of the attraction basin, the exact three
    equilibria `{0, (-7/10, 1/10, -1), (7/10, -1/10, 1)}`, and the exact midpoint relation
    `p_3 = (p_1 + p_2) / 2` where `ms.tex:277` prints `(p_1 + p_3) / 2`). The numerical trajectory
    simulations in Figures 1 and 2 (`ms.tex:263-285`) claiming `p_1, p_2 ∈ D` and `p_3 ∉ D` by
    numerical integration are not formally integrated.

## Module Structure

- [`Papers/arxiv-2101.07474.lean`](Papers/arxiv_2101_07474/): public umbrella module exporting all
  formalized results.
- [`Papers/arxiv-2101.07474/Defs.lean`](Papers/arxiv_2101_07474/Defs.lean): normalized sphere maps, topological indices on
  balls (`ballIndex`, Definition 2.1) and at isolated zeros (`pointIndex`), eigenvalue counts
  (`negRealEigenvalueCount`), anti-stability (`IsAntiStable`), scalar and vector saturation maps
  (`sat`, `vecSat`), closed-loop feedback vector fields (`saturatedFeedbackField`,
  `singleInputField`, `closedLoopMatrix`), general position (`InGeneralPosition`, Definition 3.1),
  global ODE flow (`saturatedFlow`), and attraction basin (`attractionBasin`).
- [`Papers/arxiv-2101.07474/IndexTheory.lean`](Papers/arxiv_2101_07474/IndexTheory.lean): perturbation invariance
  (`ballIndex_add_eq`, Proposition 2.1), exact sphere-degree to Brouwer-degree bridges
  (`ballIndex_eq_brouwerDegree`, `pointIndex_eq_brouwerDegree`,
  `pointIndex_eq_sign_det_of_hasFDerivAt`), real-matrix eigenvalue sign identity
  (`sign_det_eq_neg_one_pow_negRealEigenvalueCount`), linear-plus-bounded index theorem
  (`exists_ballIndex_linear_add_eq`, Proposition 2.2), Milnor's boundary degree lemma
  (`degreeAtRegularValue_boundary_eq_zero`, Lemma 2.4), and the index-sum theorem
  (`sum_pointIndex_eq_ballIndex`, Theorem 2.3).
- [`Papers/arxiv-2101.07474/Equilibria.lean`](Papers/arxiv_2101_07474/Equilibria.lean): general position of all equilibria
  of `(4)` (`equilibrium_inGeneralPositionSingle`), local indices at the origin
  (`pointIndex_singleInputField_zero`) and at nonzero equilibria
  (`pointIndex_singleInputField_of_ne_zero`), total index sum `= 1`
  (`sum_pointIndex_singleInputField_eq_one`), and Theorem 3.1
  (`equilibria_singleInputField_eq_singleton_of_even`,
  `ncard_equilibria_singleInputField_of_even`, `ncard_equilibria_singleInputField_of_odd`,
  `equilibria_singleInputField_eq_three_of_odd`,
  `equilibria_singleInputField_three_pairwise_ne_of_odd`).
- [`Papers/arxiv-2101.07474/BasinProperties.lean`](Papers/arxiv_2101_07474/BasinProperties.lean): central symmetry, flow
  invariance, openness (`isOpen_attractionBasin`), and boundedness (`isBounded_attractionBasin`)
  of the attraction basin, existence of an equilibrium on a spherical basin boundary in odd
  dimension (`exists_equilibrium_on_frontier_attractionBasin_of_odd`), and spectral verification of
  the Section 4 example `(5)` and a 2D even-dimension witness.
- [`Papers/arxiv-2101.07474/BasinBoundary.lean`](Papers/arxiv_2101_07474/BasinBoundary.lean): Proposition 4.1
  (`no_equilibrium_on_frontier_attractionBasin_of_even`,
  `nonzero_equilibria_mem_frontier_attractionBasin_of_odd`, `proposition_4_1`), concrete
  equilibria of example `(5)` (`example_equilibria_eq`, `example_ncard_equilibria`), the 2D
  even-dimension witness (`example2D_equilibria_and_frontier`), and a 1D odd-dimension witness
  explicitly inhabiting the spherical-boundary hypothesis of Proposition 4.1
  (`attractionBasin_example1D_eq`, `nonempty_homeomorph_frontier_example1D`).

## Statement Correspondence

| Paper Item (`ms.tex`) | Lean Declaration (`Papers.arxiv_2101_07474`) |
|---|---|
| Definition 2.1 (`ms.tex:51-56`) | `ballIndex`, `ballIndex_eq_sphereDegree` |
| Proposition 2.1 (`ms.tex:62-75`) | `ballIndex_add_eq` |
| Proposition 2.2 (`ms.tex:93-95`) | `exists_ballIndex_linear_add_eq` |
| Point index (`ms.tex:99-110`) | `pointIndex`, `pointIndex_eq_sphereDegree` |
| Theorem 2.3 (`ms.tex:113-123`) | `finite_zeros_in_closedBall`, `sum_pointIndex_eq_ballIndex` |
| Lemma 2.4 (`ms.tex:128-133`) | `degreeAtRegularValue_boundary_eq_zero` |
| Definition 3.1 (`ms.tex:196-202`) | `InGeneralPosition`, `InGeneralPositionSingle` |
| Theorem 3.1 (`ms.tex:206-216`) | `equilibria_singleInputField_eq_singleton_of_even`, `ncard_equilibria_singleInputField_of_even`, `ncard_equilibria_singleInputField_of_odd`, `equilibria_singleInputField_eq_three_of_odd`, `equilibria_singleInputField_three_pairwise_ne_of_odd` |
| Proposition 4.1 (`ms.tex:237-239`) | `no_equilibrium_on_frontier_attractionBasin_of_even`, `nonzero_equilibria_mem_frontier_attractionBasin_of_odd`, `proposition_4_1` |
| Section 4 example (Equation `(5)`, `ms.tex:245-287`) | `charpoly_exampleA`, `isAntiStable_exampleA`, `charpoly_exampleClosedLoop`, `isHurwitzStable_exampleClosedLoop`, `example_equilibria_eq`, `exampleP3_eq_midpoint` |

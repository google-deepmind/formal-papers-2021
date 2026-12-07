# Hamiltonicity of Graphs Perturbed by a Random Geometric Graph (`arXiv:2102.02321`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Alberto Espuny Díaz, *Hamiltonicity of graphs perturbed by a random geometric graph*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None. (See `## Formalization Notes`.)

## Source & Attribution

- **Title**: *Hamiltonicity of graphs perturbed by a random geometric graph*
- **Author**: Alberto Espuny Díaz
- **Copyright**: Copyright © 2021–2022 Alberto Espuny Díaz (retained under the license below)
- **Source**: [https://arxiv.org/abs/2102.02321](https://arxiv.org/abs/2102.02321) (`arXiv:2102.02321v2`, *Journal of Graph Theory* manuscript dated 2022-10-07; published DOI: [https://doi.org/10.1002/jgt.22901](https://doi.org/10.1002/jgt.22901))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed without warranties as set out in Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2102_02321/` and `Papers/arxiv_2102_02321.lean`, together with this `README.md`, are an AI-generated formalization adapted from the source manuscript by translating its mathematical definitions, theorem statements, and proofs into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Module Structure

- Umbrella module: [`Papers/arxiv_2102_02321.lean`](Papers/arxiv_2102_02321/) (`'Papers.arxiv_2102_02321'`, all declarations in `namespace Papers.arxiv_2102_02321`).
- Every formalizable compiled result in `main.tex` is formalized directly on `EuclideanSpace ℝ (Fin d)`, product Lebesgue probability measures `Measure.pi`, `SimpleGraph.geometricGraph`, and `SimpleGraph.IsHamiltonian`.
- `thm_main` proves the linear-radius Hamiltonicity threshold for all `d ≥ 1` and all `α > 0` (generalizing `α ∈ (0, 1/2)`), `hamiltonian_of_dirac_perturbation` records the deterministic Dirac regime `α ≥ 1/2`, and `thm_main_intended_domain_witness` verifies joint non-vacuity on the non-Hamiltonian unbalanced complete bipartite family with `d = 2` and `α = 1/4`.
- The sublinear-degree open problem from Section 4 is stated as the `Prop` predicate `SparsePerturbationConjecture` (never assumed as an axiom).
- Informal remarks in Section 4 on $\ell_p$ norms, algorithmic $\mathcal{O}(n^2)$ runtime complexity, and pancyclicity are prose remarks without formal theorem environments in the source and are not formalized.

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2102_02321/Defs.lean) | Section 2 (``) & Section 3 setup | `unitCube`, `uniformCubeMeasure`, `rggSampleMeasure`, `rggGraph`, `unitBallVolume`, `IsCoordLipschitz`, `azuma_upper_tail`, `azuma_lower_tail`, `cellSet`, `friendGraph`, `degree_friendGraph_le`, `rggGraph_adj_of_mem_cellSet`, `IsSparseCell`, `IsDenseCell`, `IsLinkedCell`, `IsVacantCell`, `sparseCellCount`, `vacantCellCount`, `isCoordLipschitz_sparseCellCount`, `isCoordLipschitz_vacantCellCount` |
| [`Concentration.lean`](Papers/arxiv_2102_02321/Concentration.lean) | Section 3 (``, ``, ``) | `measureReal_isSparseCell_le`, `claim_fewsparse1_finite`, `claim_fewsparse1`, `unlinkedCellCount`, `measureReal_isVacantCell_le`, `claim_fewsparse2_finite`, `claim_fewsparse2`, `IsGoodEmbedding`, `measureReal_not_isGoodEmbedding_le`, `claim_fewsparse_uniform`, `claim_fewsparse` |
| [`Components.lean`](Papers/arxiv_2102_02321/Components.lean) | Section 3 (``) | `degree_le_three_pow_sub_one`, `card_connectedComponents_nat_le`, `card_connectedComponents_le`, `card_connectedComponents_le_exp_neg_div_three`, `two_mul_pow_sub_one_le_exp_neg_div_three` |
| [`CycleSurgery.lean`](Papers/arxiv_2102_02321/CycleSurgery.lean) | Section 3 (cycle construction & surgery helpers) | `IsCycleList`, `HasCycleEdge`, `isHamiltonian_of_isCycleList`, `IsCycleList.splicePath`, `IsCycleList.mergeCycles`, `exists_component_cycleList`, `exists_cycleList_of_tree_of_cycles`, `exists_cycleList_of_absorbers` |
| [`Deterministic.lean`](Papers/arxiv_2102_02321/Deterministic.lean) | Section 3 (Steps 1–4) | `isHamiltonian_of_deterministic_bounds`, `isHamiltonian_of_sparse_and_unlinked_bounds` |
| [`Main.lean`](Papers/arxiv_2102_02321/Main.lean) | Section 1 (``) & Section 3 conclusion | `thm_main_uniform`, `thm_main`, `thm_main_degree`, `hamiltonian_of_dirac_perturbation`, `thm_main_intended_domain_witness` |
| [`Optimality.lean`](Papers/arxiv_2102_02321/Optimality.lean) | Section 4 (``, optimality, conjecture) | `isolatedCount`, `isCoordLipschitz_isolatedCount`, `lemma_counterexample`, `unbalancedCompleteBipartite`, `not_isHamiltonian_of_isolated_in_partB`, `unbalancedCompleteBipartite_nonHamiltonian_aas`, `exists_nonHamiltonian_aas_of_small_radius`, `SparsePerturbationConjecture` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2102_02321'
```

# Alternative Proof of Upper Bound for Spanning Trees in a Graph (`arXiv:2103.00310v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. V. Chelpanov, *"Alternative proof of upper bound for spanning trees in a graph"* (`arXiv:2103.00310v3`), verifying every definition, lemma, proposition, theorem, statement, corollary, remark, and proof in `main.tex` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Multigraph non-degeneracy guard (Theorem 4.2 & Statement 1)**: The division-form upper bounds (`multigraph_spanningTreeCount_le`, `multigraph_spanningTreeCount_le_sortedDegree`) and equality characterization (`multigraph_spanningTreeCount_eq_iff_uniform_complete`) include the explicit non-degeneracy hypothesis `0 < G.maxMultiplicity` (`Δ ≥ 1`). This excludes edgeless multigraphs—in particular the 1-vertex graph `K₁`, where `Δ = 0` and dividing by `Δ n² = 0` is undefined. The condition holds automatically for every connected multigraph with at least two vertices, and the cleared-denominator inequality (`multigraph_spanningTreeCount_mul_le_prod`) holds unconditionally without `0 < G.maxMultiplicity`.
- **Indexed graph-join non-degeneracy guards (Section 5.1, Theorem 5.1 & Remark)**: The spectral spanning-tree formula (`card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue`), degree-product upper bound (`card_spanningTree_sigmaJoin_le`), and equality characterizations (`card_spanningTree_sigmaJoin_eq_iff`, `card_spanningTree_sigmaJoin_eq_iff_completeMultipartite`) assume `2 ≤ Fintype.card ι` (`n ≥ 2` parts) and `[∀ i, Nonempty (V i)]` (`v_i ≥ 1` for each part), ensuring that every denominator factor `v - v_i` is strictly positive.
- **Minor typographical and standing-convention clarifications**:
  - In Proposition 3 (`main.tex`), the spectral interval is written with a minor subscript typo as `μ_n ∈ [0, nΔ]` for every `k ∈ [1..n]`; the formalization (`multigraphAscEigenvalue_mem_Icc`) proves the intended bound `μ_k ∈ [0, nΔ]` for every `k`.
  - In Theorem 4.1 (`main.tex`), the introductory phrase reads "the following equality holds:" before the inequality `≤`; the formalization states the inequality and establishes the corresponding equality characterization (`G = ⊤`).
  - Standing nonempty-vertex-set conventions (`[Nonempty V]`, `[Nonempty W]`) are stated explicitly in the Lean signatures throughout, including for the Cartesian-product results in Section 5.2 (`card_spanningTree_boxProd_eq_mul_prod`, `card_spanningTree_boxProd_le`).

## Source & Attribution

- **Title**: *Alternative proof of upper bound for spanning trees in a graph*
- **Author(s)**: K. V. Chelpanov
- **Copyright**: Copyright © 2021 K. V. Chelpanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.00310 (`arXiv:2103.00310v3`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled mathematical results of `main.tex` (`arXiv:2103.00310v3`), covering simple-graph and loopless-multigraph spanning-tree degree upper bounds, their complete/uniform-complete equality characterizations, indexed graph joins (Section 5.1), and Cartesian products of graphs (Section 5.2).

## Module Overview

All paper declarations reside strictly inside `namespace Papers.arxiv_2103_00310`, re-exported by the root module [`Papers/arxiv_2103_00310.lean`](Papers/arxiv_2103_00310/):

- [`Papers/arxiv_2103_00310/SimpleGraphBound.lean`](Papers/arxiv_2103_00310/SimpleGraphBound.lean): Sections 1–4 for finite simple graphs (`SimpleGraph V`), including the sorted ascending degree sequence `sortedDegree`, augmented descending Laplacian spectrum `augLapSpectrum`, complement Schur prefix inequality `compl_schur_prefix_le`, majorization `one_add_sortedDegree_rev_majorizedBy_augLapSpectrum`, simple-graph spanning-tree upper bound `card_spanningTree_le_prod_one_add_degree_div_card_sq`, equality characterization `card_spanningTree_eq_prod_one_add_degree_div_card_sq_iff` (`G = ⊤`), and concrete `Fin 3` witnesses.
- [`Papers/arxiv_2103_00310/MultigraphLaplacian.lean`](Papers/arxiv_2103_00310/MultigraphLaplacian.lean): Section 4.1 foundation for finite loopless multigraphs (`Graph α β`), including `multigraphLapMatrix`, ascending eigenvalues `multigraphAscEigenvalue`, Kirchhoff's spectral product `multigraph_spanningTreeCount_eq_prod_div`, the multigraph complement `multigraphCompl` at maximum multiplicity `Δ`, the complement spectrum `multigraphAscEigenvalue_compl`, and the spectral interval `[0, n * Δ]`.
- [`Papers/arxiv_2103_00310/MultigraphBound.lean`](Papers/arxiv_2103_00310/MultigraphBound.lean): Section 4.1 augmented spectral majorization (`multigraphAugDegree_majorizedBy_multigraphAugSpectrum`) and the multigraph spanning-tree upper bound `multigraph_spanningTreeCount_le` (`τ(G) ≤ (∏ v, (Δ + d_v)) / (Δ * n²)` for `0 < Δ`).
- [`Papers/arxiv_2103_00310/MultigraphEquality.lean`](Papers/arxiv_2103_00310/MultigraphEquality.lean): Section 4.1 (`Statement 1`) equality characterization `multigraph_spanningTreeCount_eq_iff_uniform_complete` (equality iff every distinct vertex pair has multiplicity `Δ`) via the paper's iterative kernel-rank argument on `multigraphCompl G`, plus concrete uniform and nonuniform `Fin 3` witnesses.
- [`Papers/arxiv_2103_00310/GraphJoin.lean`](Papers/arxiv_2103_00310/GraphJoin.lean): Section 5.1 indexed graph joins (`SimpleGraph.sigmaJoin G`), vertex degrees, block-diagonal complement Laplacian, spectral spanning-tree formula `card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue`, degree-product upper bound `card_spanningTree_sigmaJoin_le`, equality iff `∀ i, G i = ⊥` (`completeMultipartiteGraph V`), and `4`-vertex witnesses.
- [`Papers/arxiv_2103_00310/CartesianProduct.lean`](Papers/arxiv_2103_00310/CartesianProduct.lean): Section 5.2 Cartesian products (`G □ H`), Kronecker-sum Laplacian `lapMatrix_boxProd_eq_kroneckerSum`, pairwise-sum spectrum `exists_equiv_ascLapEigenvalue_boxProd`, spectral product `card_spanningTree_boxProd_eq_mul_prod`, degree-product upper bound `card_spanningTree_boxProd_le`, and concrete witnesses.

## Source Mapping (`main.tex`)

| Paper Item | Lean Declaration(s) |
|:--- |:--- |
| Theorem 1.1 & Theorem 4.1 | `card_spanningTree_le_prod_one_add_sortedDegree_div_card_sq`, `card_spanningTree_le_prod_one_add_degree_div_card_sq`, `card_spanningTree_eq_prod_one_add_degree_div_card_sq_iff` |
| Section 2, Def, Lemma 2.1 & Corollary, Lemma 2.2 | `TauCeti.MajorizedBy`, `TauCeti.MajorizedBy.sum_comp_le_of_convexOn`, `Convex.prod_le_prod_of_majorizedBy`, `Matrix.IsHermitian.diag_majorizedBy_eigenvalues₀` |
| Section 3, Def, Proposition 1, Proposition 2, Theorem 3.1 & Corollary | `SimpleGraph.lapMatrix`, `SimpleGraph.ascLapEigenvalue_le_card`, `SimpleGraph.ascLapEigenvalue_compl`, `SimpleGraph.adjugate_lapMatrix_eq_card_spanningTree`, `SimpleGraph.card_spanningTree_eq_prod_ascLapEigenvalue_div` |
| Section 4.1, Def, Proposition 3, Proposition 4 | `multigraphCompl`, `multigraphAscEigenvalue_mem_Icc`, `multigraphAscEigenvalue_compl` |
| Theorem 4.2 | `multigraph_spanningTreeCount_le`, `multigraph_spanningTreeCount_le_sortedDegree`, `multigraph_spanningTreeCount_mul_le_prod` |
| Statement 1 | `multigraph_spanningTreeCount_eq_iff_uniform_complete` |
| Section 5.1, Def, Spectral Formula, Theorem 5.1 & Remark | `SimpleGraph.sigmaJoin`, `card_spanningTree_sigmaJoin_eq_prod_ascLapEigenvalue`, `card_spanningTree_sigmaJoin_le`, `card_spanningTree_sigmaJoin_eq_iff_completeMultipartite` |
| Section 5.2, Def, Lemma 5.1, Spectral Formula & Theorem 5.2 | `lapMatrix_boxProd_eq_kroneckerSum`, `exists_equiv_ascLapEigenvalue_boxProd`, `card_spanningTree_boxProd_eq_mul_prod`, `card_spanningTree_boxProd_le` |

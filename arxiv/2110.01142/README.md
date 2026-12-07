# Combinatorial Calabi Flows on Surfaces with Boundary

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yanwen Luo and Xu Xu, *"Combinatorial Calabi flows on surfaces with boundary"* (`arXiv:2110.01142`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

There are no theorem-level divergences between this formalization and the source paper (`arXiv:2110.01142v3`); all definitions, lemmas, corollaries, and theorems in Sections 1–3 are formalized faithfully as stated, including self-contained proofs of the cited background results of Guo (2011) and Xu (2021). One minor typographical slip in the source proof of Theorem 1.1 (`main.tex`, line 534) writes $\mathcal{C}(w(t)) \le e^{-\lambda_0} \mathcal{C}(w_0)$ omitting the factor $t$ in the exponent; the preceding differential inequality immediately yields $\mathcal{C}(w(t)) \le e^{-\lambda_0 t} \mathcal{C}(w_0)$, and Theorem 1.1 holds as stated.

## Source & Attribution

- **Title**: *Combinatorial Calabi flows on surfaces with boundary*
- **Author(s)**: Yanwen Luo, Xu Xu
- **Copyright**: Copyright © 2022 Yanwen Luo, Xu Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.01142 (`arXiv:2110.01142`); DOI: https://doi.org/10.1007/s00526-022-02194-8; *Calculus of Variations and Partial Differential Equations* (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, corollaries, and theorems in `main.tex` (Sections 1–3), including full self-contained proofs of the cited background results of Guo (2011) and Xu (2021) used in the paper (polytope characterization of $\mathcal{W}(\tilde{l})$, strict negative definiteness of the discrete Laplacian $\Delta$, global $C^\infty$ diffeomorphism $K : \mathcal{W}(\tilde{l}) \to \mathbb{R}^B_{>0}$, and uniform curvature blowup near $\partial \mathcal{W}(\tilde{l})$). All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized theorems and zero open-conjecture hypotheses.

## Module Map

All declarations live in `namespace Papers.arxiv_2110_01142` (under `Papers/arxiv_2110_01142/`):

| Module | Source sections / results | Key declarations |
| --- | --- | --- |
| [`IdealTriangulation.lean`](Papers/arxiv_2110_01142/IdealTriangulation.lean) | Section 1.1 (Definition 1), Section 2.2 (Lemma 2.6) | `IdealTriangulation`, `IsDiscreteMetric`, `IsVertexScaling`, `vertexScale`, `admissibleSpace`, `admissibleSpace_eq_iInter`, `isCompact_trappingBox` |
| [`RightAngledHexagon.lean`](Papers/arxiv_2110_01142/RightAngledHexagon.lean) | Section 1.1 & 1.2 (hyperbolic right-angled hexagon geometry and Jacobian) | `hexCosArc`, `hexCosArc_hexCosArc`, `hexArc`, `hexScaledArc`, `hexJacobian`, `hexJacobian_isSymm`, `hasFDerivAt_hexScaledArc`, `neg_hexJacobian_posDef` |
| [`CurvatureAndLaplacian.lean`](Papers/arxiv_2110_01142/CurvatureAndLaplacian.lean) | Section 1.1–1.2 (Theorem 1.2 (2), eq. (1.5)), Section 2.2 (Lemma 2.7) | `combCurvature`, `scaledCurvature`, `discreteLaplacian`, `neg_discreteLaplacian_posDef`, `hasFDerivAt_scaledCurvature`, `exists_pos_lt_scaledCurvature_of_edgeWeight_lt`, `fracLaplacian`, `neg_fracLaplacian_posDef`, `fracLaplacian_zero`, `fracLaplacian_one` |
| [`CurvatureDiffeo.lean`](Papers/arxiv_2110_01142/CurvatureDiffeo.lean) | Section 1.2 (Theorem 1.2 (1)–(3)), Section 2.1 (eq. (2.1)) | `posCurvatureSpace`, `energyFunctional`, `strictConvexOn_energyFunctional`, `isBounded_sublevel_energyFunctional`, `tendsto_energyFunctional_atTop_of_norm_atTop`, `scaledCurvatureDiffeo`, `guo_theorem` |
| [`CalabiFlow.lean`](Papers/arxiv_2110_01142/CalabiFlow.lean) | Section 1.2 (Definition 2 / eq. (1.4), Theorem 1.1), Section 2 (Lemma 2.1, Corollary 2.2, Lemma 2.3, Lemma 2.4, Lemma 2.5, Lemma 2.8, Corollary 2.9) | `calabiEnergy`, `calabiVectorField`, `IsCalabiFlowOn`, `IsCalabiFlow`, `calabiVectorField_eq_neg_gradient_calabiEnergy`, `antitoneOn_calabiEnergy_along_ccf`, `antitoneOn_energyFunctional_along_ccf`, `scaledCurvature_eq_of_tendsto_ccf`, `isBounded_range_ccf`, `exists_pos_le_infDist_frontier_along_ccf`, `existsUnique_global_ccf`, `main_theorem_ccf` |
| [`FractionalCalabiFlow.lean`](Papers/arxiv_2110_01142/FractionalCalabiFlow.lean) | Section 1.2 (Definition 3 / eq. (1.6), Theorem 1.3), Section 3 (Lemma 3.1, Lemma 3.2, Lemma 3.3, Lemma 3.4, Lemma 3.5, Corollary 3.6) | `fracCalabiVectorField`, `fracCalabiVectorField_zero`, `fracCalabiVectorField_one`, `IsFracCalabiFlow`, `isFracCalabiFlow_one_iff`, `antitoneOn_calabiEnergy_along_fccf`, `antitoneOn_energyFunctional_along_fccf`, `scaledCurvature_eq_of_tendsto_fccf`, `isBounded_range_fccf`, `exists_pos_le_infDist_frontier_along_fccf`, `existsUnique_global_fccf`, `main_theorem_fccf`, `oneHoledTorus_main_theorems_witness`, `pairOfPants_main_theorems_witness` |
| [`SurfaceWitnesses.lean`](Papers/arxiv_2110_01142/SurfaceWitnesses.lean) | Concrete non-degenerate ideal triangulations ($\Sigma_{1,1}$ and $\Sigma_{0,3}$) | `oneHoledTorus`, `pairOfPants` and verified face, red-edge, boundary-component, and Euler characteristic identities |

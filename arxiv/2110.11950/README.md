# Adversarial Robustness for Latent Models (`arXiv:2110.11950v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Adversarial robustness for latent models: Revisiting the robust-standard accuracies tradeoff*
- **Author(s)**: Adel Javanmard, Mohammad Mehrabi
- **Copyright**: Copyright © 2021 Adel Javanmard, Mohammad Mehrabi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.11950 (`arXiv:2110.11950v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, lemmas, propositions, corollaries, and
theorems of `arXiv:2110.11950v2` (Sections 2–3 and Appendix A) inside
`namespace Papers.arxiv_2110_11950` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems or conditional conjecture hypotheses. Empirical
numerical simulations and MNIST Mixture-of-Factor-Analyzers experiments (Section 4 and figures) are
outside the scope of mathematical formalization.

## Formalization Notes

Routine standing and domain regularity conventions left implicit in the prose are made explicit in
theorem signatures where needed:

- In Corollary 2.3 (`gmmBayesClassifier_standardRisk_le`), `0 < (π : ℝ)` and `(π : ℝ) < 1` ensure
  the log-odds shift `q = log ((1 - π) / π)` matches the conditional likelihood ratio.
- In Theorem 3.4 Part 1 (`tendsto_lpBoundaryRisk_linearClassifier`), the condition
  `(W d)ᵀ.toEuclideanLin (θ d) ≠ 0` (equivalently `‖P_{ker Wᵀ}(θ d)‖ < ‖θ d‖`) is stated
  explicitly so the denominator of `(1 - ‖P_{ker Wᵀ}(θ)‖² / ‖θ‖²)^(-1/2)` is nonzero and does
  not evaluate to `0` under Lean's totalized real division.

## Section-to-Module Mapping

| Paper Section / Label | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 2.1 (Eqs. (1)–(4)) | `Papers/arxiv_2110_11950/Defs.lean` | `binarySign`, `lpNorm`, `lpClosedBall`, `standardRisk`, `adversarialRisk`, `lpAdversarialRisk`, `boundaryRisk`, `lpBoundaryRisk`, `boundaryRisk_eq`, `lpBoundaryRisk_eq`, `lpBoundaryRisk_le_boundaryRisk_mul` |
| Section 2.2 (Eqs. (5)–(6)) | `Papers/arxiv_2110_11950/Defs.lean` | `coordMap`, `coordInv`, `minSingularValue`, `pinv_mul_self_mul_eq`, `norm_pinv_mul_self_mulVec_le`, `gmmJointMeasure`, `glmJointMeasure` |
| Section 2.3 & Appendix A.1–A.2 (Proposition 2.2, Corollary 2.3) | `Papers/arxiv_2110_11950/BayesOptimal.lean` | `bayesOptimalClassifier`, `bayesOptimalClassifier_standardRisk_le`, `gmmCondProb`, `gmmBayesClassifier`, `gmm_condKernel_real_one_ae_eq`, `gmmBayesClassifier_standardRisk_le`, `glmCondProb`, `glmBayesClassifier`, `glm_condKernel_real_one_ae_eq`, `glmBayesClassifier_standardRisk_le` |
| Section 3.1 & Appendix A.3 (Theorem 3.1, Eq. (7), & equal-singular-value Example) | `Papers/arxiv_2110_11950/GaussianMixture.lean` | `boundaryRisk_gmmBayes_le`, `lpBoundaryRisk_gmmBayes_le`, `lpBoundaryRisk_gmmBayesClassifier_le`, `tendsto_lpBoundaryRisk_gmmBayes`, `tendsto_lpBoundaryRisk_gmmBayesClassifier`, `minSingularValue_eq_sqrt_div_of_transpose_mul_self`, `tendsto_boundaryRisk_gmmBayes_equalSingularValues`, `tendsto_boundaryRisk_gmmBayes_of_dimRatio_tendsto` |
| Section 3.1 & Appendix A.4 (Proposition 3.2, Lemma A.1) | `Papers/arxiv_2110_11950/ExampleLowerBound.lean` | `phiDiffExpectation`, `antitoneOn_phiDiffExpectation`, `antitoneOn_Ioi_phiDiffExpectation`, `phiDiffExpectation_pos`, `firstCoordClassifier`, `isotropicMeanMeasure`, `uniformSphereMatrixMeasure`, `gmmMarginalMeasure`, `lpBoundaryRisk_uniformSphere_firstCoordClassifier_ge`, `exists_pos_lower_bound_firstCoordClassifier` |
| Section 3.2 & Appendix A.5 (Theorem 3.3) | `Papers/arxiv_2110_11950/GeneralizedLinear.lean` | `boundaryRisk_glmBayesClassifier_le`, `lpBoundaryRisk_glmBayesClassifier_le`, `tendsto_lpBoundaryRisk_glmBayesClassifier`, `logisticLink`, `tendsto_lpBoundaryRisk_logistic_const` |
| Section 3.3 & Appendix A.6 (Theorem 3.4, Eq. (8)) | `Papers/arxiv_2110_11950/AgnosticERM.lean` | `linearClassifier`, `logisticLoss`, `advErmLoss`, `advErmSimplifiedLoss`, `advErmLoss_eq_simplified`, `boundaryRisk_linearClassifier_le`, `lpBoundaryRisk_linearClassifier_le`, `tendsto_lpBoundaryRisk_linearClassifier`, `starProjection_ker_transpose_eq_zero_of_isMinOn`, `lpBoundaryRisk_advErm_le`, `tendsto_lpBoundaryRisk_advErm`, `tendsto_lpBoundaryRisk_advErm_sameRadius` |

# Formalization of *An adaptive mixture-population Monte Carlo method for likelihood-free inference* (`arXiv:2112.00420v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Zhijian He, Shifeng Huo, and Tianhui Yang, *"An adaptive mixture-population Monte Carlo method
> for likelihood-free inference"*, `arXiv:2112.00420v1` (`https://arxiv.org/abs/2112.00420v1`,
> 2021-12-01), `MPMC-IL-arXiv.tex`.

## Formalization Notes

The notes below record a typographical subscript discrepancy in the compiled source
`MPMC-IL-arXiv.tex` (`arXiv:2112.00420v1`, Zhijian He, Shifeng Huo,
and Tianhui Yang, *An adaptive mixture-population Monte Carlo method for likelihood-free
inference*), together with its compiling counterexample and amended statement.

### 1. Denominator Subscripts in Extended Importance Weights (Eq. (22))

- **Source location (`arXiv:2112.00420v1`)**: `MPMC-IL-arXiv.tex`,
  Section 3.1, Eq. (22) (lines 393–395), read alongside Eq. (21)
  (lines 388–390) and Algorithm 1 (lines 426 and 431).
- **Note**: After introducing the self-normalized extended-space ratio estimator
  $$\hat{I}_N(\varphi) = \frac{\sum_{i=1}^N w(\theta_{i,t}, X_{i,t})\,\varphi(\theta_{i,t})}{\sum_{i=1}^N w(\theta_{i,t}, X_{i,t})} = \sum_{i=1}^N w_{i,t}\,\varphi(\theta_{i,t}),$$
  Eq. (22) writes the normalized weights for $i = 1, \dots, N$ as
  $$w_{i,t} = \frac{w(\theta_{i,t}, X_{i,t})}{\sum_{n=1}^N w(\theta_{n,t}, X_{i,t})} = \frac{p(\theta_{i,t})\,\Psi(X_{i,t}; y_{\mathrm{obs}}, \theta_{i,t})}{\sum_{d=1}^D \hat{\alpha}_d^t q_d(\theta_{i,t}; \hat{\eta}_d^t)} \bigg/ \sum_{n=1}^N \frac{p(\theta_{n,t})\,\Psi(X_{n,t}; y_{\mathrm{obs}}, \theta_{i,t})}{\sum_{d=1}^D \hat{\alpha}_d^t q_d(\theta_{n,t}; \hat{\eta}_d^t)}.$$
  In the denominator sum over $n = 1, \dots, N$, the first expression retains the outer sample
  index $X_{i,t}$ in $w(\theta_{n,t}, X_{i,t})$ instead of $X_{n,t}$, while the second expression
  retains the outer parameter index $\theta_{i,t}$ in the third argument of
  $\Psi(X_{n,t}; y_{\mathrm{obs}}, \theta_{i,t})$ instead of $\theta_{n,t}$. Because the
  denominator then depends on the outer index $i$, the two literal expressions in
  Eq. (22) disagree with each other in general, neither sums to $1$ across
  $i = 1, \dots, N$, and neither satisfies the ratio-estimator identity Eq. (21).
  Algorithm 1 (lines 426 and 431) uses the intended denominator $\sum_{j=1}^N w_{j,t}$ with
  $w_{j,t} = p(\theta_{j,t})\,\Psi(x_{j,t}; y_{\mathrm{obs}}, \theta_{j,t}) /
  q_{(\hat{\alpha}^t, \hat{\eta}^t)}(\theta_{j,t})$.
- **Compiling counterexample**: `Papers.arxiv_2112_00420.counterexample_line394_literal_weights`
  (with literal definitions `Papers.arxiv_2112_00420.literalWeightLine394First` and
  `Papers.arxiv_2112_00420.literalWeightLine394Second`) in
  `Papers/arxiv_2112_00420/ExtendedImportanceSampling.lean` instantiates a Gaussian prior density
  $p(\theta) = \mathcal{N}(\theta \mid 0, 1)$, a Gaussian proposal density
  $q(\theta) = \mathcal{N}(\theta \mid 0, 1)$, a Gaussian auxiliary sampling density
  $p(x \mid \theta) = \mathcal{N}(x \mid 0, 1)$, and the strictly positive bounded likelihood
  estimator $\Psi(x; y_{\mathrm{obs}}, \theta) = (1 + x^2 + 2(\theta - y_{\mathrm{obs}})^2)^{-1}$
  with positive finite marginal evidence, showing on two sample pairs $((0, 0), (1, 1))$ that both
  literal expressions fail to sum to $1$, differ from one another, and disagree with the
  self-normalized ratio estimator Eq. (21).
- **Formalized statement**: Replacing the denominator summands by $w(\theta_{n,t}, X_{n,t}) =
  p(\theta_{n,t})\,\Psi(X_{n,t}; y_{\mathrm{obs}}, \theta_{n,t}) /
  \sum_{d=1}^D \hat{\alpha}_d^t q_d(\theta_{n,t}; \hat{\eta}_d^t)$ (matching Algorithm 1 lines 426
  and 431) restores equality between the two forms of Eq. (22), unit simplex
  normalization $\sum_{i=1}^N w_{i,t} = 1$, and exact agreement with Eq. (21). This is
  formalized in `Papers.arxiv_2112_00420.extendedNormalizedWeight`,
  `Papers.arxiv_2112_00420.extendedNormalizedWeight_mixture_eq`,
  `Papers.arxiv_2112_00420.isProbDist_extendedNormalizedWeight`, and
  `Papers.arxiv_2112_00420.extendedRatioEstimator_eq_ratio` in
  `Papers/arxiv_2112_00420/ExtendedImportanceSampling.lean`.

## Source & Attribution

- **Title**: *An adaptive mixture-population Monte Carlo method for likelihood-free inference*
- **Author(s)**: Zhijian He, Shifeng Huo, Tianhui Yang
- **Source**: https://arxiv.org/abs/2112.00420v1 (`arXiv:2112.00420v1`, 2021-12-01; `math.NA`)
- **Copyright**: Copyright © 2021 Zhijian He, Shifeng Huo, and Tianhui Yang (retained under CC BY 4.0).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties (Section 5 of CC BY 4.0).
- **Modifications & Non-Endorsement**: This Lean 4 formalization (`Papers/arxiv_2112_00420.lean`
  and `Papers/arxiv_2112_00420/*.lean`) and accompanying documentation (`README.md`)
  are an AI-generated formalization adapted from the source preprint; mathematical statements and
  proofs have been translated and formalized in Lean 4, and no endorsement by the original authors
  is implied.

## Scope

- **Compiled-source coverage**: Formalizes all mathematical definitions, identities, variational EM
  optimality theorems, self-normalized extended importance sampling consistency results, adaptive
  component-updating rules (Algorithms 1 and 2), and Section 4 model specifications (`g`-and-`k`
  distribution with octile summary statistics and Six City logistic random-intercept GLMM) in
  Sections 1–4 of `MPMC-IL-arXiv.tex`.
- **Empirical experiments scope**: Numerical Monte Carlo simulation plots and external `rstanarm`
  MCMC benchmark comparisons in Section 4 are not re-executed numerically; instead, all model
  likelihoods, priors, estimators, unbiasedness/positivity guarantees, and joint intended-domain
  MPMC-IL instantiations are formalized.
- **Formalization notes**: One typographical subscript discrepancy in Eq. (22) (Section 3.1,
  line 394) is documented with a compiling positive-density counterexample and repaired weight
  theorems in `## Formalization Notes`.

## Canonical Carriers Reused

- Kullback–Leibler divergence on measures and densities (`InformationTheory.klDiv`,
  `InformationTheory.densityKLDiv`, `InformationTheory.toReal_klDiv_multivariateGaussian`):
  `PaperLib.InformationTheory.KullbackLeibler.*`
- Finite discrete probability distributions and mixtures (`ProbabilityTheory.IsProbDist`,
  `ProbabilityTheory.mixtureDensity`, `ProbabilityTheory.binaryMixtureDensity`,
  `ProbabilityTheory.mixtureMeasure`): `PaperLib.Probability.ProbabilityMassFunction.Basic`,
  `PaperLib.Probability.Kernel.Mixture`
- Univariate and multivariate Gaussian, Gamma, and quantile laws
  (`ProbabilityTheory.gaussianReal`, `ProbabilityTheory.gaussianPDFReal`,
  `ProbabilityTheory.gammaMeasure`, `MeasureTheory.Measure.quantile`,
  `TauCeti.Probability.multivariateGaussian`, `TauCeti.Probability.multivariateGaussianPDFReal`,
  `TauCeti.covMatrix`): `Mathlib.Probability.*`, `TauCeti.Probability.*`
- Euclidean parameter and summary spaces (`EuclideanSpace ℝ (Fin p)`):
  `Mathlib.Analysis.InnerProductSpace.PiL2`

All paper-specific declarations live in the namespace `Papers.arxiv_2112_00420`.

## Module Architecture & Source Correspondence

| Module | Source items (`MPMC-IL-arXiv.tex`) | Main Lean declarations |
|:--- |:--- |:--- |
| [LikelihoodFreePosterior.lean](Papers/arxiv_2112_00420/LikelihoodFreePosterior.lean) | Sections 1–2 (Eq. (1), Example 2.1, Eqs. (2)–(5), Section 3.1 signed decomposition) | `Papers.arxiv_2112_00420.exists_densityKLDiv_ne_symm`, `Papers.arxiv_2112_00420.marginalEvidence`, `Papers.arxiv_2112_00420.bayesPosteriorDensity`, `Papers.arxiv_2112_00420.intractableLikelihood`, `Papers.arxiv_2112_00420.estimatorPosPart`, `Papers.arxiv_2112_00420.estimatorNegPart`, `Papers.arxiv_2112_00420.abcKernelEstimator`, `Papers.arxiv_2112_00420.abcLikelihood`, `Papers.arxiv_2112_00420.abcPosteriorDensity`, `Papers.arxiv_2112_00420.abcScaledKernel`, `Papers.arxiv_2112_00420.tendsto_abcSummaryPosterior_nhdsGT_zero`, `Papers.arxiv_2112_00420.tendsto_abcPosterior_nhdsGT_zero`, `Papers.arxiv_2112_00420.bayesPosteriorDensity_eq_of_sufficient_factorization`, `Papers.arxiv_2112_00420.tendsto_abcPosterior_nhdsGT_zero_of_sufficient`, `Papers.arxiv_2112_00420.exists_summary_posterior_ne_exact_posterior`, `Papers.arxiv_2112_00420.ssmLatentDensity`, `Papers.arxiv_2112_00420.ssmObsConditionalDensity`, `Papers.arxiv_2112_00420.ssmMarginalLikelihood`, `Papers.arxiv_2112_00420.integral_ssmLatentDensity_eq_one` |
| [MixtureEM.lean](Papers/arxiv_2112_00420/MixtureEM.lean) | Section 3 (Eqs. (6)–(15), Eqs. (19)–(20), Alg. 1 step 8) | `Papers.arxiv_2112_00420.mixtureCrossEntropy`, `Papers.arxiv_2112_00420.densityKLDiv_mixtureDensity_le_iff_mixtureCrossEntropy_ge`, `Papers.arxiv_2112_00420.mixtureJointDensity`, `Papers.arxiv_2112_00420.emLowerBound`, `Papers.arxiv_2112_00420.mixtureResponsibility`, `Papers.arxiv_2112_00420.emLowerBound_mixtureResponsibility_eq`, `Papers.arxiv_2112_00420.emQObjective`, `Papers.arxiv_2112_00420.monotone_mixtureCrossEntropy_of_em_step`, `Papers.arxiv_2112_00420.antitone_densityKLDiv_of_em_step`, `Papers.arxiv_2112_00420.emWeightUpdate`, `Papers.arxiv_2112_00420.emWeightObjective_eq_emWeightUpdate_iff`, `Papers.arxiv_2112_00420.GaussianComponent`, `Papers.arxiv_2112_00420.gaussianMixtureDensity`, `Papers.arxiv_2112_00420.populationGaussianMStep_le`, `Papers.arxiv_2112_00420.sampleGaussianMStep_le`, `Papers.arxiv_2112_00420.sampleGaussianMStep_eq_iff` |
| [ExtendedImportanceSampling.lean](Papers/arxiv_2112_00420/ExtendedImportanceSampling.lean) | Sections 3–3.1 (Eqs. (16)–(18), Eqs. (21)–(22), Algorithm 1) | `Papers.arxiv_2112_00420.importanceWeight`, `Papers.arxiv_2112_00420.normalizedISWeight`, `Papers.arxiv_2112_00420.selfNormalizedISEstimator`, `Papers.arxiv_2112_00420.estimatedCrossEntropyObjective`, `Papers.arxiv_2112_00420.extendedPosteriorDensity`, `Papers.arxiv_2112_00420.extendedProposalDensity`, `Papers.arxiv_2112_00420.extendedLikelihoodRatio`, `Papers.arxiv_2112_00420.integral_bayesPosterior_eq_extended_importance_ratio`, `Papers.arxiv_2112_00420.extendedNormalizedWeight`, `Papers.arxiv_2112_00420.extendedRatioEstimator`, `Papers.arxiv_2112_00420.GaussianMixtureProposal`, `Papers.arxiv_2112_00420.stdGaussianMixtureProposal`, `Papers.arxiv_2112_00420.mpmcilStep`, `Papers.arxiv_2112_00420.mpmcilStep_component_maximizes_sampleMStep`, `Papers.arxiv_2112_00420.tendsto_ae_extendedRatioEstimator`, `Papers.arxiv_2112_00420.tendsto_ae_mpmcilWeightUpdate`, `Papers.arxiv_2112_00420.counterexample_line394_literal_weights` |
| [ComponentUpdating.lean](Papers/arxiv_2112_00420/ComponentUpdating.lean) | Section 3.2 (Eqs. (23)–(24), Eq. (26), Algorithm 2 line 4, line 634) | `Papers.arxiv_2112_00420.fixedWindowStop`, `Papers.arxiv_2112_00420.smoothedObjective`, `Papers.arxiv_2112_00420.adaptiveWindowStop`, `Papers.arxiv_2112_00420.globalAdaptiveStop`, `Papers.arxiv_2112_00420.eventually_adaptiveWindowStop_of_tendsto`, `Papers.arxiv_2112_00420.addComponentWeights`, `Papers.arxiv_2112_00420.addMixtureComponent`, `Papers.arxiv_2112_00420.mixtureCrossEntropy_addComponent_ge_sub_drop`, `Papers.arxiv_2112_00420.densityKLDiv_addComponent_le_add_drop`, `Papers.arxiv_2112_00420.mixtureCrossEntropy_addComponent_ge_convex_comb`, `Papers.arxiv_2112_00420.removeComponentWeights`, `Papers.arxiv_2112_00420.removeMixtureComponent`, `Papers.arxiv_2112_00420.not_exists_lt_of_isProbDist_fin_one`, `Papers.arxiv_2112_00420.min_weight_le_half`, `Papers.arxiv_2112_00420.l1_dist_removeComponent_le_two_mul`, `Papers.arxiv_2112_00420.l1_dist_removeComponent_gaussian_le_two_mul` |
| [GAndKDistribution.lean](Papers/arxiv_2112_00420/GAndKDistribution.lean) | Section 4.1 (prior shift matrix $R$, Eq. (28)) | `Papers.arxiv_2112_00420.stdNormalQuantile`, `Papers.arxiv_2112_00420.gAndKTransform`, `Papers.arxiv_2112_00420.gAndKQuantile`, `Papers.arxiv_2112_00420.gAndKMeasure`, `Papers.arxiv_2112_00420.gAndKMeasure_zero_zero_eq_gaussianReal`, `Papers.arxiv_2112_00420.strictMono_gAndKTransform_zero_skew`, `Papers.arxiv_2112_00420.not_monotone_gAndKTransform_of_lt_neg_half`, `Papers.arxiv_2112_00420.strictMono_gAndKTransform`, `Papers.arxiv_2112_00420.GAndKParameters`, `Papers.arxiv_2112_00420.gAndKUnconstrainedEquiv`, `Papers.arxiv_2112_00420.gAndKPriorDensity`, `Papers.arxiv_2112_00420.integral_gAndKPriorDensity_eq_one`, `Papers.arxiv_2112_00420.octileSummary`, `Papers.arxiv_2112_00420.gAndKPopulationOctiles` |
| [LogisticMixedEffects.lean](Papers/arxiv_2112_00420/LogisticMixedEffects.lean) | Section 4.2 (Eqs. (29)–(30), Six City GLMM) | `Papers.arxiv_2112_00420.glmmIndividualLikelihood`, `Papers.arxiv_2112_00420.glmmJointLikelihood`, `Papers.arxiv_2112_00420.glmmIndividualMCEstimator`, `Papers.arxiv_2112_00420.glmmProductMCEstimator`, `Papers.arxiv_2112_00420.variance_glmmIndividualMCEstimator`, `Papers.arxiv_2112_00420.integral_glmmProductMCEstimator_glmmSampleMeasure`, `Papers.arxiv_2112_00420.sixCityCenteredAge`, `Papers.arxiv_2112_00420.logisticGLMMCondLikelihood`, `Papers.arxiv_2112_00420.logisticGLMMRandomEffectLaw`, `Papers.arxiv_2112_00420.logisticGLMMParametersEquiv`, `Papers.arxiv_2112_00420.logisticGLMM_mcEstimator_unbiased_and_pos`, `Papers.arxiv_2112_00420.sixCityGLMM_mcEstimator_unbiased_and_pos`, `Papers.arxiv_2112_00420.logisticGLMMPriorDensity`, `Papers.arxiv_2112_00420.map_log_sq_gammaMeasure_eq_withDensity` |
| [AdaptiveMPMC.lean](Papers/arxiv_2112_00420/AdaptiveMPMC.lean) | Sections 3.2 & 4 (Eq. (27), Algorithm 2, end-to-end instantiations) | `Papers.arxiv_2112_00420.extendedCrossEntropyObjective`, `Papers.arxiv_2112_00420.addGaussianProposalComponent`, `Papers.arxiv_2112_00420.maxLikelihoodRatioIndex`, `Papers.arxiv_2112_00420.addComponentMeanLR`, `Papers.arxiv_2112_00420.addComponentViaMaxLR`, `Papers.arxiv_2112_00420.removeGaussianProposalComponent`, `Papers.arxiv_2112_00420.minWeightIndex`, `Papers.arxiv_2112_00420.pruneGaussianProposal`, `Papers.arxiv_2112_00420.adaptiveMpmcilOuterStep`, `Papers.arxiv_2112_00420.adaptiveMpmcilOuterStep_wellFormed`, `Papers.arxiv_2112_00420.gAndK_mpmcil_joint_witness`, `Papers.arxiv_2112_00420.sixCityGLMM_marginalEvidence_pos`, `Papers.arxiv_2112_00420.sixCityGLMM_mpmcil_joint_witness` |

## Joint Non-Vacuity & Benchmark Witnesses

- **Section 4.1 (`g`-and-`k` ABC-MPMC-IL)**: `Papers.arxiv_2112_00420.gAndK_mpmcil_joint_witness` verifies
  simultaneous positivity and unit normalization of `gAndKPriorDensity` and
  `stdGaussianMixtureProposal 4`, positivity of likelihood ratios under the rescaled Gaussian ABC
  kernel, simplex normalization of `extendedNormalizedWeight`, and simplex/positivity/PSD
  invariance of `mpmcilStep` on any nonempty sample batch.
- **Section 4.2 (Six City GLMM MPMC-IL)**: `Papers.arxiv_2112_00420.sixCityGLMM_marginalEvidence_pos`
  and `Papers.arxiv_2112_00420.sixCityGLMM_mpmcil_joint_witness` establish unconditional strict
  positivity and finiteness of the Six City marginal evidence, exact unbiasedness of the `N_i = 500`
  Monte Carlo product estimator, and simultaneous validity of `extendedNormalizedWeight` and
  `mpmcilStep` updates.
- **Domain sharpness & structural benchmarks**:
  - `Papers.arxiv_2112_00420.not_monotone_gAndKTransform_of_lt_neg_half` proves failure of monotonicity
    for $k < -1/2$.
  - `Papers.arxiv_2112_00420.exists_summary_posterior_ne_exact_posterior` exhibits a bivariate Gaussian
    model where a non-sufficient summary statistic produces a distinct posterior.
  - `Papers.arxiv_2112_00420.counterexample_line394_literal_weights` verifies the Eq. (22)
    subscript discrepancy on a positive Gaussian/rational density model.

## Verification Commands

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module Papers.arxiv_2112_00420`
- `lake exe module-system PaperLib Papers`

# Direct and Approximately Valid Probabilistic Inference on a Class of Statistical Functionals (`arXiv:2112.10232v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Leonardo Cella** and **Ryan Martin**, *"Direct and approximately valid probabilistic inference on a class of statistical functionals"* (`arXiv:2112.10232v2`).

## Formalization Notes

- **Title**: *Direct and approximately valid probabilistic inference on a class of statistical functionals*
- **Authors**: Leonardo Cella, Ryan Martin
- **Source**: https://arxiv.org/abs/2112.10232 (`arXiv:2112.10232v2`)

None.

## Source & Attribution

- **Title**: *Direct and approximately valid probabilistic inference on a class of statistical functionals*
- **Author(s)**: Leonardo Cella, Ryan Martin
- **Copyright**: Copyright © 2021 Leonardo Cella, Ryan Martin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10232 (`arXiv:2112.10232v2`); DOI: https://doi.org/10.1016/j.ijar.2022.09.011; *International Journal of Approximate Reasoning*, volume 151, pages 205–224, 2022.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, constructions, lemmas, corollaries, remarks, algorithms, theorems, and analytical example derivations in `arXiv:2112.10232v2` (Sections 2–5) are formalized inside `namespace Papers.arxiv_2112_10232` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture hypotheses. Empirical Monte Carlo simulation plots and sample coverage tables (Figures 1–5 and Table 1) serve as numerical illustrations in the source text rather than mathematical propositions; the analytical definitions, risk-minimization identities, M/Z equivalences, causal identification formulas, and optimal-regime theorems underlying Sections 4 and 5 are formalized in full.

Reusable paper-independent capacity conjugacy, credal probability–possibility compatibility, Dubois–Prade specificity of the unit linear contour, and Zadeh extension-principle marginalization are formalized in `PaperLib/Statistics/InferentialModel/Extension.lean`, building on `PaperLib.Statistics.InferentialModel.Possibility`, `PaperLib.Statistics.Resampling.Bootstrap`, `PaperLib.Statistics.Causal.PotentialOutcome`, and `PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky`.

## Module Map

| Module | Sections | Main Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv_2112_10232/Defs.lean` | §2, §3.1, §3.2 | Parametric IM validity (`IsParametricValidIM`), conjugate capacity equivalence, preimage marginalization; i.i.d. `sampleLaw`, population/empirical M- and Z-estimation (`populationRisk`, `empiricalRisk`, `populationPsi`, `empiricalPsi`); log-relative-likelihood, `mDiscrepancy`, Wald `zDiscrepancy`; `pivotLaw`, `pivotCdf`, `oracleContour`, `oracleUpperProb`, `oracleLowerProb`, marginal IM operators, and `contourPlausibilityRegion`. |
| `Papers/arxiv_2112_10232/BootstrapDefs.lean` | §3.3, §3.4 | Multinomial weight law `multinomialBootLaw`, exact pushforward equivalence with uniform index resampling (`map_resampleCount_uniformOn_eq_multinomialBootLaw`), weighted criteria (`bootRisk`, `bootPsi`, `bootOuterCov`, `bootMDiscrepancy`, `bootZDiscrepancy`), `bootPivotLaw`, `bootPivotCdf`, `bootContour`, measurability, `mcBootContour`, finite-grid approximation `gridMaxContour` (Algorithm 1), and Kolmogorov bootstrap consistency `IsBootstrapConsistent`. |
| `Papers/arxiv_2112_10232/ExactValidity.lean` | §3.2 | Uniform probability-integral-transform law of `oracleContour` (`map_oracleContour_eq_volume_restrict`), **Lemma 1** (`oracleUpperProb_measureReal_le`, `oracleLowerProb_measureReal_gt_le`, `sSup` bounds, and equivalence `oracleUpperProb_valid_iff_oracleLowerProb`), credal-set characterization (`forall_credal_measureReal_le_iff_oracleUpperProb_le`), **Corollary 1** (`oraclePlausibilityRegion_notMem_measureReal_eq`, `isConfidenceRegion_oraclePlausibilityRegion`), **Remark** on post-data uniform validity (`setOf_exists_mem_and_oracleUpperProb_le`, `exists_oracleUpperProb_measureReal_eq`), extension-principle marginal validity, and a Gaussian squared-error M-estimation witness. |
| `Papers/arxiv_2112_10232/BootstrapValidity.lean` | §3.3, §3.4 | Remainder identity and Kolmogorov bound (`abs_bootContour_sub_oracleContour_le_kolmogorovCdfDist`), **Theorem 1** (`tendstoInDistribution_bootContour`, `limsup_bootUpperProb_measureReal_le`, `limsup_bootLowerProb_measureReal_gt_le`, equivalence `limsup_upper_le_iff_conjugateCapacity`), Monte Carlo unbiasedness and Chebyshev concentration (`integral_mcBootContour`, `mcReplicateLaw_abs_mcBootContour_sub_ge_le`), joint asymptotic coverage of plausibility regions (`tendsto_bootPlausibilityRegion_mem_measureReal`, `tendsto_mcBootPlausibilityRegion_mem_measureReal`), marginal bootstrap IM limits, and a Gaussian bootstrap-consistent witness (`isBootstrapConsistent_gaussianReal_abs`). |
| `Papers/arxiv_2112_10232/QuantileExamples.lean` | §4.1–§4.3 | Univariate quantile loss risk minimization (`isPopulationRiskMinimizer_univariateQuantileLoss`) and median contour invariance (`bootContour_univariateQuantileLoss_half`); multivariate spatial median integrability, convexity, and population M/Z equivalence (`isPopulationRiskMinimizer_spatialMedianLoss_iff_isPopulationZTarget`); Koenker–Bassett linear quantile regression risk minimization (`isPopulationRiskMinimizer_quantileRegLoss`) and marginal predictor contours. |
| `Papers/arxiv_2112_10232/DynamicTreatmentRegimes.lean` | §5.1–§5.4 | Potential outcomes (`regimePotentialOutcome`, `regimeValue`), causal identification under SUTVA, unconfoundedness, positivity, and Q-function specification (`regimeValue_eq_integral_Q`), squared-error Q-learning risk minimization (`isPopulationRiskMinimizer_qLearningLoss`), six-parameter linear hypertension Q-function (`linearQFunction`, `treatmentEffectFeature_hypertensionTrueTheta`), optimal Q-learning regime and value (`regimeValue_optimalQRegime_eq_integral_max`, `isOptimalRegime_optimalQRegime`), marginal IM commutation, and a causal Q-learning witness. |
| `Papers/arxiv_2112_10232.lean` | All | Public umbrella module re-exporting all six formalization modules. |

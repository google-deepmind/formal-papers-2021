# A Cluster Model for Growth of Random Trees (`arXiv:2106.06779`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nomvelo Karabo Sibisi, *"A Cluster Model for Growth of Random Trees"* (`arXiv:2106.06779`, `math.PR`, 2021).

## Formalization Notes

The notes below record a statement discrepancy observed while formalizing Nomvelo Karabo Sibisi, *"A Cluster Model for Growth of Random Trees"* (`arXiv:2106.06779`, submitted 2021-06-12), relative to `Cluster_Final.tex`.

### 1. Missing factor `\alpha` in the positive stable Laplace derivative (`Cluster_Final.tex:1159`, `eq:stablelplcprime`)

- **Source location**: `Cluster_Final.tex:1153-1161`, Section 6 (`sec:stabletrees`), Equations `eq:stablelplc` and `eq:stablelplcprime`.
- **Published claim**: For `\alpha > 0` and `0 < \nu < 1`, the source defines `\tilde{f}_{\alpha,\nu}(s) = \exp(-\alpha s^\nu)` (`eq:stablelplc`) and writes on the next line (`eq:stablelplcprime`):
  `-\tilde{f}'_{\alpha,\nu}(s) = (\nu / s^{1-\nu}) \, \tilde{f}_{\alpha,\nu}(s)`.
- **Observed discrepancy**: Differentiating `s \mapsto \exp(-\alpha s^\nu)` for `s > 0` by the chain rule introduces an additional factor of `\alpha` in the numerator:
  `-\tilde{f}'_{\alpha,\nu}(s) = (\alpha \nu / s^{1-\nu}) \, \tilde{f}_{\alpha,\nu}(s)`.
  Consequently, the literal equation `eq:stablelplcprime` holds only when `\alpha = 1` and fails for every `\alpha \neq 1` (since `s > 0`, `\nu > 0`, and `\exp(-\alpha s^\nu) > 0`). Notice that the intended downstream conclusion labeled **Stable 1** (`Cluster_Final.tex:1172-1173`, divergence of `-\tilde{f}'_{\alpha,\nu}(s)` to `+\infty` as `s \to 0^+` for `0 < \nu < 1`, reflecting the infinite first moment) remains valid for every `\alpha > 0` under the repaired derivative.
- **Formalization & repair (proved under standard Lean axioms in `Papers/arxiv_2106_06779/StableLevyTrees.lean`)**:
  - **Counterexample**: `Papers.arxiv_2106_06779.eq_stablelplcprime_literal_false` provides a counterexample to the literal equality omitting `\alpha` at the valid parameter values `\alpha = 2 > 0`, `\nu = 1/2 \in (0, 1)`, and `s = 1 > 0`.
  - **Sharp amended identities**: `Papers.arxiv_2106_06779.hasDerivAt_stableLaplace`, `Papers.arxiv_2106_06779.hasDerivAt_laplaceTransformDensity_posStablePDFReal`, and `Papers.arxiv_2106_06779.neg_deriv_laplaceTransformDensity_posStablePDFReal` establish `-\tilde{f}'_{\alpha,\nu}(s) = (\alpha\nu / s^{1-\nu}) \, \tilde{f}_{\alpha,\nu}(s)` for all `\alpha > 0`, `\nu \in (0, 1)`, and `s > 0`, and `Papers.arxiv_2106_06779.tendsto_neg_deriv_laplaceTransformDensity_posStablePDFReal_nhdsWithin_zero` proves the divergence as `s \to 0^+`.

## Source & Attribution

- **Title**: *A Cluster Model for Growth of Random Trees*
- **Author(s)**: Nomvelo Sibisi
- **Copyright**: Copyright © 2021 Nomvelo Sibisi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.06779 (`arXiv:2106.06779v1`); arXiv math.PR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, construction, property, theorem, corollary, and figure trajectory in `Cluster_Final.tex` (Sections 1–6, together with `\include`d figure definitions in `Figure_tree_6frames.tex` and `Figure_tree_cells.tex`; Section 7 `sec:conclusion` is prose-only) is formalized inside `namespace Papers.arxiv_2106_06779`.
- All declarations compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (Gamma, Beta, Dirichlet, stable, and Lévy distributions; recursive tree graphs; preferential attachment kernels; and exchangeable Chinese Restaurant partitions).
- **Repaired discrepancy**: `Cluster_Final.tex:1159` (`eq:stablelplcprime`) omits the factor `\alpha` in the numerator of `-\tilde{f}'_{\alpha,\nu}(s)`; this is shown not to hold as stated via counterexample (`Papers.arxiv_2106_06779.eq_stablelplcprime_literal_false`) and proved with the exact `\alpha` factor restored. See `## Formalization Notes`.
- **Notational conventions**:
  - In `eq:prefattach2` (`Cluster_Final.tex:1091`) and `eq:forest` (`Cluster_Final.tex:1106`), `\sum_j \eta k_j + \beta` stands for `\sum_j (\eta k_j + \beta) = \eta \sum_j k_j + n\beta` (consistent with the Dirichlet parameters `\mathscr{D}(\eta k_1+\beta, \dots, \eta k_n+\beta)` and the TeX source comment `% {\eta K+n\beta}`).
  - In `Cluster_Final.tex:1208`, `f_{\alpha,1/2}(x) \sim \alpha x^{-3/2}` expresses proportional scaling as `x \to +\infty`; `Papers.arxiv_2106_06779.tendsto_levyPDFReal_tail` gives the exact limit `\alpha / (2\sqrt{\pi})`.

## Module Map & Source Correspondence

Entrypoint: [`Papers/arxiv_2106_06779.lean`](Papers/arxiv_2106_06779/) exports all six modules below in `Papers.arxiv_2106_06779`.

1. [`LaplaceTransform.lean`](Papers/arxiv_2106_06779/LaplaceTransform.lean) — **Section 2 (`sec:prelim`, Notation & Laplace Definitions, `Cluster_Final.tex:546-569`)**:
   - `cdfOfPosDensity`, `tendsto_cdfOfPosDensity_atTop`, `hasDerivAt_cdfOfPosDensity`.
   - `laplaceTransformDensity`, `supportPosDensity`, `isProbabilityMeasure_supportPosDensity`, `laplaceTransformDensity_eq_laplaceTransform` (`eq:laplaceF`, `eq:laplacef`).
2. [`LaplaceConvolution.lean`](Papers/arxiv_2106_06779/LaplaceConvolution.lean) — **Section 2 (`sec:prelim`, Convolutions & Theorems 1–2, `Cluster_Final.tex:587-669`)**:
   - `laplaceConv`, `laplaceConv_comm`, `laplaceConv_assoc`, `iterLaplaceConv`, `selfLaplaceConv`, `omitLaplaceConv` (`eq:convolution`).
   - `laplaceTransformDensity_laplaceConv`, `laplaceTransformDensity_iterLaplaceConv`, `laplaceTransformDensity_selfLaplaceConv` (Theorem 1 `thm:lplcconv`, `eq:convtheorem`, `eq:selfconvtheorem`).
   - `supportPosDensity_conv_supportPosDensity`, `hasLaw_sum_iterLaplaceConv`, `hasLaw_sum_omitLaplaceConv`, `map_split_sum_pi_supportPosDensity` (Theorem 2 `thm:sumconv`).
3. [`SimplexNormalization.lean`](Papers/arxiv_2106_06779/SimplexNormalization.lean) — **Section 3 (`sec:maintheorem`, Theorem 3 & Corollary 3.1, `Cluster_Final.tex:676-809`)**:
   - `normalizedJointLaw`, `ae_pos_normalizedJointLaw`, `ae_mem_stdSimplex_normalizedJointLaw`, `ae_sum_eq_one_normalizedJointLaw`, `hasLaw_dirichletNormalize_of_iIndepFun` (sampling algorithm).
   - `normalizedChartDensityReal`, `normalizedChartPDF`, `normalizedJointLaw_eq_map_withDensity_chart`, `integrable_and_integral_normalizedChartDensityReal` (Theorem 3 `thm:jointprob`, `eq:jointprob`).
   - `normalizedMarginalDensityReal`, `normalizedMarginalPDF`, `map_eval_normalizedJointLaw`, `marginalize_normalizedChartDensityReal_eq` (Corollary 3.1 `cor:marginal`, `eq:marginal`).
4. [`GammaDirichlet.lean`](Papers/arxiv_2106_06779/GammaDirichlet.lean) — **Section 4 (`sec:gamma`, `Cluster_Final.tex:835-1016`)**:
   - Gamma shape regimes and Erlang specialization: `supportPosDensity_gammaPDFReal`, `gammaPDFReal_one_eq`, `gammaPDFReal_zero_of_one_lt`, `tendsto_gammaPDFReal_atTop`, `tendsto_gammaPDFReal_nhdsWithin_zero_atTop`, `gammaPDFReal_erlang_eq` (`eq:gamma`).
   - Gamma Laplace transform, mean, and additive convolution closure: `laplaceTransformDensity_gammaPDFReal`, `hasDerivAt_laplaceTransformDensity_gammaPDFReal`, `mean_gammaMeasure_eq_neg_deriv_laplaceTransformDensity`, `gammaMeasure_conv_gammaClosure`, `laplaceConv_gammaPDFReal`, `iterLaplaceConv_gammaPDFReal`, `omitLaplaceConv_gammaPDFReal_ae` (`eq:lplcgamma`, `eq:gammamean`, Property 1 `prop:gammaclosure`).
   - Beta and Dirichlet specializations: `integral_mul_gammaPDFReal_pair`, `normalizedJointLaw_finTwo_gammaPDFReal_map_eval_zero`, `normalizedMarginalDensityReal_finTwo_gammaPDFReal`, `mul_betaPDFReal_eq`, `beta_mean_eq_ratio` (`sec:beta`, `eq:beta`, `eq:betamean`); `normalizedJointLaw_gammaPDFReal_eq_dirichletMeasure`, `normalizedJointLaw_gammaPDFReal_rate_invariant`, `normalizedChartDensityReal_gammaPDFReal` (`sec:dirichlet`).
   - Marginals, boundary behavior, concentration, and Ferguson consistency: `map_eval_normalizedJointLaw_gammaPDFReal`, `normalizedMarginalDensityReal_gammaPDFReal`, `integral_eval_normalizedJointLaw_gammaPDFReal`, `one_sub_sum_ne_integral_eval_dirichletMeasure` (`sec:margnals`, `eq:betamarginal`, `eq:marginalmean`); `dirichletChartPDFReal_const_one`, `dirichletMeasure_const_one_eq_uniform`, `volume_real_dirichletChartRegion`, `tendsto_betaPDFReal_nhdsGT_zero_zero`, `tendsto_betaPDFReal_nhdsGT_zero_atTop`, `variance_eval_dirichletMeasure_const_mul`, `tendsto_variance_eval_dirichletMeasure_const_mul_atTop`, `tendsto_prob_eval_dirichletMeasure_const_mul_atTop`, `integral_eval_dirichletMeasure_const_mul`, `dirichletMeasure_aggregation_consistent`, `dirichletMeasure_partition_consistent` (`sec:properties`).
5. [`TreeClusterModels.lean`](Papers/arxiv_2106_06779/TreeClusterModels.lean) — **Sections 1 & 5 (`sec:intro`, `fig:treegraph`, `fig:treecells`, `sec:probmodel`, `Cluster_Final.tex:222-409, 1024-1139`)**:
   - Rooted tree vertices, clusters, attachment rules, and illustrative 18-vertex 6-frame tree: `vertexInDegree`, `isDeepVertex`, `isLeafVertex`, `vertexCluster`, `isLeafCluster`, `isDeepCluster`, `isHybridCluster`, `cluster_type_trichotomy`, `clusterLeaves`, `leafBearingClusters`, `twoStageLeafProb`, `twoStageLeafPMF`, `sum_twoStageLeafProb_eq_one`, `freeAttachmentWeight`, `freeAttachmentProb`, `figTreeSeq`, `figTreePrefix`, `isTree_figTreeGraph`, `figTree_frame1`–`figTree_frame6`, `figTree_frame6_twoStage_nonvacuity`.
   - Probabilistic attachment schemes: `hasLaw_clusterMass_gammaMeasure`, `hasLaw_normalizedWeights_dirichlet`, `hasLaw_normalizedClusterWeights_dirichlet` (`sec:probmodel`); `integral_eval_dirichletMeasure_cluster`, `integral_eval_dirichletMeasure_cluster_eta_invariant`, `preferentialAttachmentKernel_eq_clusterMean` (`sec:prefattach`, `eq:prefattach`); `hasLaw_normalizedClusterWeights_fitness_dirichlet`, `integral_eval_dirichletMeasure_fitness` (`eq:preffitness`); `gammaMeasure_cluster_conv_baseline`, `hasLaw_normalizedAffineClusterWeights_dirichlet`, `integral_eval_dirichletMeasure_affine` (`eq:prefattach2`); `forestDenom`, `forestDenom_eq`, `forestAttachProb`, `forestCreateSlotProb`, `forestCreateProb`, `sum_forestAttachProb_add_forestCreateProb_eq_one`, `randomForestPMF` (`eq:forest`); `isExchangeablePartition_chineseRestaurantMeasure_zero`, `crpTableWeights_zero_occupied`, `crpTableWeights_zero_next`, `crpTableWeights_zero_eq_dirichletMean` (Chinese Restaurant metaphor).
6. [`StableLevyTrees.lean`](Papers/arxiv_2106_06779/StableLevyTrees.lean) — **Section 6 (`sec:stabletrees`, `Cluster_Final.tex:1149-1270`)**:
   - Positive stable laws `\mathcal{S}(\alpha, \nu)`: `posStableScale`, `posStableLoc`, `posStableMeasure`, `posStablePDFReal`, `mgf_id_posStableMeasure`, `laplaceTransformDensity_posStablePDFReal` (`eq:stablelplc`).
   - Derivative counterexample and repair (`eq:stablelplcprime`): `eq_stablelplcprime_literal_false`, `hasDerivAt_stableLaplace`, `hasDerivAt_laplaceTransformDensity_posStablePDFReal`, `neg_deriv_laplaceTransformDensity_posStablePDFReal`.
   - `Stable 1` & `Stable 2`: `not_integrable_id_posStableMeasure`, `tendsto_neg_deriv_laplaceTransformDensity_posStablePDFReal_nhdsWithin_zero`, `posStableMeasure_conv_posStableMeasure`, `laplaceConv_posStablePDFReal`, `iterLaplaceConv_posStablePDFReal`, `omitLaplaceConv_posStablePDFReal_ae`.
   - Lévy specialization (`\nu = 1/2`) and Theorem 4 (`thm:levymarginal`, `eq:levymarginal`): `posStableMeasure_one_half`, `posStablePDFReal_one_half`, `levyPDFReal_half_sq_eq`, `tendsto_levyPDFReal_tail`, `levyMarginalSkewFactor`, `betaPDFReal_one_half_one_half`, `normalizedMarginalDensityReal_levy`, `normalizedMarginalDensityReal_posStable_one_half`, `map_eval_normalizedJointLaw_levy`, `levyMarginalSkewFactor_pos`, `levyMarginalSkewFactor_zero`, `levyMarginalSkewFactor_one`, `levyMarginalSkewFactor_self`, `levyMarginalSkewFactor_monotoneOn_of_le`, `levyMarginalSkewFactor_antitoneOn_of_le`, `levyMarginalSkewFactor_scale_invariant`, `nonvacuous_thm_levymarginal_fin3`.

## Verification

Verified on the frozen repository state using scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2106_06779'`, `lake exe axioms --module 'Papers.arxiv_2106_06779'`, and repository static checks.

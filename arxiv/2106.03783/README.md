# An Information-theoretic Approach to Distribution Shifts (`arXiv:2106.03783v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marco Federici, Ryota Tomioka, and Patrick Forré, *"An Information-theoretic Approach to Distribution Shifts"* (`arXiv:2106.03783v2`).

Every mathematical definition, proposition (Propositions 1–5), appendix proof and derivation (Appendices A, B, C, D, F.3, and G), graphical-model claim (Figures 1(b) and 2(a)), and discrete mutual-information property (all 42 entries of Table 1 on CMNIST, d-CMNIST, and y-CMNIST) in the compiled paper is formalized inside `namespace Papers.arxiv_2106_03783` on canonical `Mathlib`, `TauCeti`, and `PaperLib` probability and information-theoretic carriers. Five local statement discrepancies identified during formalization (in Proposition 3, Appendices B.4.1, B.4.2, and B.8, and one printed entry in Table 1) are accompanied by concrete counterexamples and sharp repaired theorems under `## Formalization Notes`.

Purely empirical neural-network training protocols and plots (Section 4 MLP/CNN trajectories, Appendix E architectures/hyper-parameters, and Appendices F.1–F.2 adversarial-step and batch-size plots) are outside the mathematical-theorem scope; every theoretical claim in Sections 4.1–4.2 and Appendix F.3 is formally proved.

## Source & Attribution

- **Title:** An Information-theoretic Approach to Distribution Shifts
- **Authors:** Marco Federici, Ryota Tomioka, Patrick Forré
- **Original copyright:** Copyright (c) 2021 the author(s) (Marco Federici, Ryota Tomioka, Patrick Forré)
- **Source identifier:** `arXiv:2106.03783v2` (https://arxiv.org/abs/2106.03783)
- **Original source license:** Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of warranties (CC BY 4.0 §5):** The original work and this adaptation are provided as-is without warranties of any kind.
- **Modifications / adaptation notice:** This directory is an AI-generated Lean 4 formalization adapting the mathematical definitions, statements, proofs, and examples from the LaTeX source into machine-checked Lean 4 code. No endorsement by the original authors is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2106_03783.lean` | Public re-export umbrella for all 12 submodules |
| `Papers/arxiv_2106_03783/Defs.lean` | Conditional KL divergence, train/test selection measures, encoder extension `encMeasure`, `inducedModel`, `generalLoss`, four regularizers (`ibReg`, `indepReg`, `suffReg`, `sepReg`), and Section 1.2 shift decomposition |
| `Papers/arxiv_2106_03783/FrameworkBounds.lean` | Proposition 1 (`prop:ood_error`), Proposition 2 (`prop:decomposition`, including deterministic-encoder equality), and Appendix B.5 variational information-loss bounds (`eq:bounds_info`) |
| `Papers/arxiv_2106_03783/PointwiseJSD.lean` | Proposition 3 (`prop:uebound`): global-$\alpha$ counterexample and sharp pointwise / zero-latent-covariate-shift Jensen–Shannon bounds |
| `Papers/arxiv_2106_03783/DivergenceInequalities.lean` | Appendix B.4.1 Sason–Verdú ratio bound and Appendix B.4.2 Gilardoni–Binette Pinsker-type bounds, with literal-statement counterexamples and sharp repairs |
| `Papers/arxiv_2106_03783/CriteriaAndPriorShift.lean` | Proposition 4 (`prop:suff`), Proposition 5 (`prop:sep`), Appendix B.8 prior-shift Bayes reweighting (counterexample and sharp repairs), Appendix B.9 criteria relations, and Appendix D sufficient-statistic invariance |
| `Papers/arxiv_2106_03783/ConditionalKLAndGraphicalModels.lean` | Appendix A.3 conditional KL characterizations of MI/CMI, Section 1.2 non-IID selection witness, and Figure 1(b) DAG vanishing and strict/reverse concept-shift chain witnesses |
| `Papers/arxiv_2106_03783/LossAndRegularizationRemarks.lean` | Section 2.3 objective decomposition, Section 3.1 lossless-encoder remark, Section 3.2 independence-criterion failure witness, and Section 3.4 constant-only separation witness |
| `Papers/arxiv_2106_03783/CrossEntropyAndIRM.lean` | Section 4.1 cross-entropy decomposition, Appendix F.3 sufficiency vs. IRM conditional-mean invariance (and counterexample to converse), and unconditional joint non-vacuity witnesses |
| `Papers/arxiv_2106_03783/CMNISTSetup.lean` | Appendix C.1–C.3 finite probability models for CMNIST, d-CMNIST, and y-CMNIST, plus DAG factorizations (Figure 2(a)) |
| `Papers/arxiv_2106_03783/CMNISTMarginalsAndTable1.lean` | Uniform digit and label marginals on train/test splits, Appendix C.4 Bayes sampling formula, and all 42 Table 1 (`tab:measures`) vanishing and strict-positivity entries |
| `Papers/arxiv_2106_03783/CMNISTCriteriaAndErrata.lean` | Table 1 d-CMNIST numerical bound on $I_{t=1}(E; C)$, Section 4.2 digit-encoder criterion evaluations, and universal impossibility of sufficiency on y-CMNIST |
| `Papers/arxiv_2106_03783/CowCamelExample.lean` | Appendix G (`app:pred_info`) cow/camel counterexample showing training-distribution stability does not guarantee global sufficiency, separation, or low OOD error |

## Source-to-Lean Map

- **Section 1.1 & Appendix A.1–A.3** (`framework.tex:1-14`, `appendix.tex:2-36`): `condKlDiv`, `condKlDivRV`, `trainMeasure`, `testMeasure`, `trainError`, `testError`, `mutualInfoRV_eq_condKlDiv_right`, `mutualInfoRV_eq_condKlDiv_left`, `condMutualInfoRV_eq_condKlDiv_right`, `condMutualInfoRV_eq_condKlDiv_left`.
- **Section 1.2 & Figure 1(b)** (`framework.tex:17-52`, `figures/graphical_model_1.tex`): `distributionShift_eq_condKlDiv`, `distributionShift_eq_covariate_add_concept`, `distributionShift_eq_zero_of_indep_noise`, `section12_non_iid_selection_witness`, `fig1b_condMutualInfoRV_eq_zero`, `fig1b_strict_chain_witness`, `fig1b_reverse_witness`.
- **Proposition 1 & Appendix B.1** (`framework.tex:57-65`, `appendix.tex:48-77`, `prop:ood_error`): `prop_ood_error`, `toReal_prop_ood_error`, `testError_pos_of_condMutualInfoRV_pos_of_trainError_eq_zero`.
- **Proposition 2 & Appendix B.2** (`framework.tex:75-80`, `appendix.tex:79-98`, `prop:decomposition`): `condKlDivRV_inducedModel_le_encLatentKlDiv`, `condKlDivRV_inducedModel_deterministic_eq`, `trainError_inducedModel_le_decomposition`, `testError_inducedModel_le_decomposition`, `trainError_inducedModel_deterministic_eq_decomposition`, `testError_inducedModel_deterministic_eq_decomposition`.
- **Proposition 3 & Appendix B.3** (`framework.tex:88-94`, `appendix.tex:100-138`, `prop:uebound`): `prop_uebound_literal_counterexample`, `prop_uebound_literal_counterexample_enc`, `prop_uebound_pointwise`, `prop_uebound_pointwise_real`, `prop_uebound_ae`, `prop_uebound_ae_real`, `prop_uebound_of_indepFun`, `prop_uebound_of_indepFun_real`.
- **Appendix B.4.1 & B.4.2** (`appendix.tex:139-183`): `appendix_b4_sason_literal_counterexample`, `sason_verdu_kl_le_mul_jensenShannonDiv`, `sason_verdu_kl_le_mul_jensenShannonDiv_fintype`, `jsdGen_second_deriv_at_one`, `appendix_b4_gilardoni_literal_counterexample`, `appendix_b4_binette_literal_counterexample`, `probTvDist_le_sqrt_two_mul_jensenShannonDiv`, `klDiv_le_ofReal_sqrt_two_mul_binetteConst_mul_sqrt_jensenShannonDiv`, `klDiv_le_ofReal_sqrt_two_mul_binetteConst_fintype`.
- **Section 2.2–2.3 & Appendix B.5** (`framework.tex:102-121`, `appendix.tex:188-214`, `eq:bounds_info`, `eq:general_obj`): `condMutualInfoRV_latent_target_given_features`, `enc_condMutualInfoRV_add_mutualInfoRV`, `condMutualInfoRV_eq_iInf_encLatentKlDiv`, `iInf_train_condMutualInfoRV_eq_iInf_encLatentKlDiv`, `generalLoss_eq_decomp`, `iInf_generalLoss_eq`.
- **Section 3.1–3.2** (`criteria.tex:12-26`): `lossless_encoder_positive_testError`, `ib_discarding_can_increase_concept_shift`, `indepReg_zero_positive_testError_witness`.
- **Section 3.3, Proposition 4 & Appendix B.6** (`criteria.tex:33-40`, `appendix.tex:216-235`, `prop:suff`): `prop_suff_rv`, `prop_suff_encMeasure`.
- **Section 3.4, Proposition 5 & Appendix B.7** (`criteria.tex:51-62`, `appendix.tex:237-268`, `prop:sep`): `prop_sep_rv`, `prop_sep_rv_of_indepFun`, `prop_sep_encMeasure`, `prop_sep_encMeasure_of_indepFun`, `sepReg_only_const_witness`.
- **Appendix B.8 (prior-shift reweighting)** (`appendix.tex:270-300`, `app:prior_shift`): `appendix_b8_prior_shift_bayes_eq`, `appendix_b8_prior_shift_literal_counterexample`, `appendix_b8_prior_shift_matched`, `appendix_b8_prior_shift_general_identity`.
- **Appendix B.9 (criteria relations)** (`appendix.tex:301-320`, `app:crit_relations`): `criteria_relation_eq`, `criteria_relation_indep`, `criteria_relation_tradeoff`, `sepReg_add_mutualInfoRV_eq_suffReg_add_indepReg`.
- **Section 4.1** (`experiments.tex:59-67`): `condCrossEntropyReal`, `toReal_condKlDivRV_eq_condCrossEntropyReal_sub_condEntropyRVReal`, `toReal_trainError_eq_condCrossEntropyReal_sub_condEntropyRVReal`, `toReal_testError_eq_condCrossEntropyReal_sub_condEntropyRVReal`.
- **Section 4.2, Figure 2(a), Appendix C & Table 1** (`experiments.tex:4-29, 72-97`, `figures/graphical_models.tex`, `appendix.tex:322-484`, `tab:measures`): `cmnistMeasure`, `dcmnistMeasure`, `ycmnistMeasure`, `{cmnist,dcmnist,ycmnist}_{train,test}_map_{D,Y}`, `{cmnist,dcmnist,ycmnist}_sampling_bayes`, all 42 `cmnist_*`/`dcmnist_*`/`ycmnist_*` Table 1 theorems, `dcmnist_train_mutualInfoRV_E_C_bounds`, `dcmnist_table1_erratum_ne`, `cmnist_digitEncoder_criteria`, `dcmnist_digitEncoder_criteria`, `ycmnist_digitEncoder_sepReg`, `ycmnist_suffReg_pos`, `ycmnist_suffReg_ne_top`, `ycmnist_encMeasure_condMutualInfoRV_Y_E_pos`.
- **Appendix D** (`appendix.tex:486-515`, `app:mi_opt`): `condMutualInfoRV_comp_given_orig_eq_zero`, `condMutualInfoRV_target_env_eq_of_sufficient_stat`, `mutualInfoRV_eq_of_sufficient_stat_target`, `ibReg_comap`, `indepReg_comap`, `suffReg_comap`, `sepReg_comap`.
- **Appendix F.3** (`appendix.tex:650-657`, `app:irm_issues`): `condMeanInvariant_of_suffReg_eq_zero`, `fin3MeanInvariant_of_suffReg_eq_zero`, `exists_irmOptimal_not_suff`.
- **Appendix G** (`appendix.tex:672-719`, `app:pred_info`): `train_predictive_info_eq`, `test_predictive_info_strict_lt`, `condEntropyRVReal_cowY_cowA_lt_cowB_test`, `suffReg_qZX_B_eq_zero`, `sepReg_qZX_B_eq_zero`, `indepReg_qZX_B_eq_zero`, `condMutualInfoRV_cowY_cowE_given_cowB_pos`, `condMutualInfoRV_cowE_cowB_given_cowY_pos`, `testError_pos_of_trainError_eq_zero_qZX_B`.
- **Joint non-vacuity witnesses**: `non_vacuity_framework_props`, `non_vacuity_criteria`, `non_vacuity_sufficient_statistic`.

## Formalization Notes

During formalization of `arXiv:2106.03783v2`, five local statement discrepancies were found, verified by counterexample under standard Lean axioms, and paired with sharp repaired theorems:

1. **Proposition 3 (`sections/neurips/framework.tex:88-94`, `sections/neurips/appendix.tex:100-138`, `arXiv:2106.03783v2`):** The literal pointwise statement uses the global selection weight $\alpha = \min\{p(t = 0), p(t = 1)\}$ in $\frac{1}{2\alpha} I(Y; T \mid Z = z)$ rather than the conditional weight $\alpha_z := \min\{p(t = 0 \mid z), p(t = 1 \mid z)\}$. When latent covariate shift makes $p(t = 1 \mid z) \ll \alpha$, the literal global-$\alpha$ inequality fails:
   - Counterexamples: `Papers.arxiv_2106_03783.prop_uebound_literal_counterexample` and `Papers.arxiv_2106_03783.prop_uebound_literal_counterexample_enc`.
   - Sharp repairs: `Papers.arxiv_2106_03783.prop_uebound_pointwise`, `Papers.arxiv_2106_03783.prop_uebound_pointwise_real`, `Papers.arxiv_2106_03783.prop_uebound_ae`, and `Papers.arxiv_2106_03783.prop_uebound_ae_real` using `pointwiseSelectionMinWeight` $\alpha_z$; the original global-$\alpha$ bound holds verbatim under zero latent covariate shift $Z \perp_P T$ (`Papers.arxiv_2106_03783.prop_uebound_of_indepFun` and `Papers.arxiv_2106_03783.prop_uebound_of_indepFun_real`).

2. **Appendix B.4.1 Sason–Verdú $f$-divergence ratio bound (`sections/neurips/appendix.tex:146-162`, `arXiv:2106.03783v2`):** The compiled display writes $\mathrm{JSD} \ge K \cdot \mathrm{KL}$ with $k(r) = f(r)/g(r)$ using unnormalized $f(r) = r \log r$ and $g(r) = \frac{1}{2}[r \log r - (r+1)\log\frac{r+1}{2}]$ (for which $f(r)$ takes negative values on $(0,1)$ and $k(r)$ has limit $4$, not $1$, at $r = 1$, and the ratio direction for upper-bounding $\mathrm{KL}$ by $\mathrm{JSD}$ is $\mathrm{KL} \le (\sup k_{\mathrm{norm}}) \cdot \mathrm{JSD}$):
   - Counterexample: `Papers.arxiv_2106_03783.appendix_b4_sason_literal_counterexample`.
   - Sharp repairs: `Papers.arxiv_2106_03783.tendsto_normSasonK_nhdsNE_one`, `Papers.arxiv_2106_03783.sason_verdu_kl_le_mul_jensenShannonDiv`, and `Papers.arxiv_2106_03783.sason_verdu_kl_le_mul_jensenShannonDiv_fintype` using the normalized convex generators $f_{\mathrm{norm}}(r) = r \log r - r + 1$ and $g_{\mathrm{norm}}(r) = \frac{1}{2}[r\log r - (r+1)\log\frac{r+1}{2}]$ with $k_{\mathrm{norm}}(1) = 4$.

3. **Appendix B.4.2 Gilardoni–Binette Pinsker-type bounds (`sections/neurips/appendix.tex:166-182`, `arXiv:2106.03783v2`):** For the JSD generator $f(t) = \frac{1}{2}[(t+1)\log\frac{2}{t+1} + t\log t]$ in natural logarithms, $f''(1) = \frac{1}{4}$ (not $4$), so $\sqrt{f''(1)/2} = \frac{1}{2\sqrt{2}}$ (or $\frac{1}{\sqrt{2}}$ with standard probability total variation $\mathrm{TV} = \frac{1}{2}\|P - Q\|_1$), rather than $\sqrt{2}$. Combining this with Binette's bound multiplies the right-hand side of the combined inequality (`sections/neurips/appendix.tex:181`) by $\sqrt{2}$ rather than $1/\sqrt{2}$:
   - Exact second derivative and counterexamples: `Papers.arxiv_2106_03783.jsdGen_second_deriv_at_one`, `Papers.arxiv_2106_03783.appendix_b4_gilardoni_literal_counterexample`, and `Papers.arxiv_2106_03783.appendix_b4_binette_literal_counterexample`.
   - Sharp repairs: `Papers.arxiv_2106_03783.tvDist_le_sqrt_eight_mul_jensenShannonDiv`, `Papers.arxiv_2106_03783.probTvDist_le_sqrt_two_mul_jensenShannonDiv`, `Papers.arxiv_2106_03783.inv_sqrt_two_mul_probTvDist_le_sqrt_jensenShannonDiv`, `Papers.arxiv_2106_03783.klDiv_le_ofReal_sqrt_two_mul_binetteConst_mul_sqrt_jensenShannonDiv`, and `Papers.arxiv_2106_03783.klDiv_le_ofReal_sqrt_two_mul_binetteConst_fintype`.

4. **Appendix B.8 prior-shift reweighting (`sections/neurips/appendix.tex:270-300`, ``, `arXiv:2106.03783v1`):** Under $p(z \mid y, t = 0) = p(z \mid y, t = 1)$, `eq:balance_p` (`sections/neurips/appendix.tex:283`) correctly expresses $p(y \mid z, t = 0) = Z^{-1} p(y \mid z, t = 1) r(y)$ with $Z = p(z \mid t = 0) / p(z \mid t = 1)$ (`Papers.arxiv_2106_03783.appendix_b8_prior_shift_bayes_eq`). For a general classifier $q(y \mid z) \neq p(y \mid z, t = 1)$, however, $q'(y \mid z) := Z^{-1} q(y \mid z) r(y)$ (`sections/neurips/appendix.tex:289`) need not sum to $1$, and the test-vs-train expectation (`sections/neurips/appendix.tex:293-297`) weights $\log\frac{p(y \mid z, t = 1)}{q(y \mid z)}$ by $p(y \mid z, t = 0)$ rather than $p(y \mid z, t = 1)$:
   - Counterexample: `Papers.arxiv_2106_03783.appendix_b8_prior_shift_literal_counterexample`.
   - Sharp repairs: `Papers.arxiv_2106_03783.appendix_b8_prior_shift_matched` (exact normalization and zero test KL when $q(\cdot \mid z) = p(\cdot \mid z, t = 1)$) and `Papers.arxiv_2106_03783.appendix_b8_prior_shift_general_identity` (exact formula with proper normalization $Z_q(z) = \sum_y q(y \mid z) r(y)$ and test-weighted log-ratio expectation for arbitrary $q$).

5. **Table 1 d-CMNIST numerical entry for $I_{t=1}(E; C)$ (`sections/neurips/appendix.tex:456`, `arXiv:2106.03783v2`):** Table 1 prints $I_{t=1}(E; C) = 0.000636$ for d-CMNIST, which is off by a factor of $10$ from the exact value induced by the Appendix C.2 distributions ($\approx 0.00636222$ nats):
   - Formal bounds and refutation of the printed value: `Papers.arxiv_2106_03783.dcmnist_train_mutualInfoRV_E_C_bounds` (proving $0.0063 < I_{t=1}(E; C) < 0.0064$) and `Papers.arxiv_2106_03783.dcmnist_table1_erratum_ne` (proving $I_{t=1}(E; C) \neq 0.000636$).

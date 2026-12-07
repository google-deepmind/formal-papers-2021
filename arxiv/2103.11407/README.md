# Formalization of `arXiv:2103.11407v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *Posterior distributions for Hierarchical Spike and Slab Indian Buffet processes*  
**Authors**: Lancelot F. James, Juho Lee, and Abhinav Pandey  
**Source**: `arXiv:2103.11407v1` (`HIBPslabposteriorSubmit.tex`)  
**Namespace**: `Papers.arxiv_2103_11407`  
**Umbrella module**: [`Papers.arxiv_2103_11407`](Papers/arxiv_2103_11407/)

## Source & Attribution

- **Title**: *Posterior distributions for Hierarchical Spike and Slab Indian Buffet processes*
- **Author(s)**: Lancelot F. James, Juho Lee, and Abhinav Pandey
- **Copyright Notice**: Copyright © 2021 Lancelot F. James, Juho Lee, and Abhinav Pandey (retained under CC BY 4.0).
- **Source**: [`https://arxiv.org/abs/2103.11407`](https://arxiv.org/abs/2103.11407) (`arXiv:2103.11407v1`); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory and [`Papers/arxiv_2103_11407.lean`](Papers/arxiv_2103_11407/) contain an AI-generated Lean 4 formalization and accompanying documentation adapted from the `arXiv:2103.11407v1` preprint (`HIBPslabposteriorSubmit.tex`), including statement discrepancy counterexamples and repairs documented under `## Formalization Notes` below.
- **Non-Endorsement**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This directory formalizes the mathematical definitions, distributional identities, ECPF marginal likelihoods, Bayes posterior disintegrations, customer/unseen-group predictive laws, and Poisson/Bernoulli/generalized Gamma specializations of Sections 1–4 of `arXiv:2103.11407v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axiomatized theorems or unproved conjecture hypotheses.

- All mathematical theorems and proofs across Sections 1–3 and the likelihood equation `(4.2)` (``) of Section 4 are formalized and verified under standard Lean axioms, together with a joint non-vacuity witness [`intended_domain_joint_nonvacuity_witness`](Papers/arxiv_2103_11407/BernoulliHIBP.lean#L956) simultaneously instantiating the coupled hierarchical posterior and predictive theorems on non-degenerate GG–sBP–Bernoulli parameters.
- Three mathematical statement discrepancies in `arXiv:2103.11407v1` are explicitly documented with compiling counterexamples and proved sharp repairs under `## Formalization Notes` below.
- **Empirical evaluations outside formal deductive scope**: The empirical MCMC simulation traces, sample histograms, and experimental log-likelihood plots in Section 4 (``, ``) and Appendix A (``, ``, ``) are empirical illustrations rather than deductive mathematical theorems and are not formalized.

## Formalization Notes

All references below are to the compiled LaTeX source `HIBPslabposteriorSubmit.tex` of `arXiv:2103.11407v1` strictly before `\end{document}`, together with Lean 4 counterexamples and sharp repairs proved under standard Lean axioms.

1. **Subordinator Laplace-Exponent Domain in Propositions 2.1 and 3.4 (`HIBPslabposteriorSubmit.tex:316`, ``; `HIBPslabposteriorSubmit.tex:754`, ``)**:
   - **Statement discrepancy**: Both statements define the independent subordinators via $-\log \mathbb{E}[e^{-\sigma_j(t)}] = t \int_0^1 (1 - e^{-s}) \rho_j(s)\,ds$ (and analogously for $\tilde{\sigma}_j$ with $\rho_{j, M_j}$), integrating only over $(0, 1)$. While $(0, 1)$ suffices when $\rho_j$ is supported on $(0, 1)$ (as in the Beta/stable-Beta process), general subordinators on $(0, \infty)$—including the Gamma, generalized Gamma, and Poisson HIBP specifications in Sections 2.5, 2.5.1, 3.6, and 3.6.1—require integrating over $(0, \infty)$.
   - **Counterexample**: [`Papers.arxiv_2103_11407.subordinator_laplace_Ioo_counterexample`](Papers/arxiv_2103_11407/PoissonSharing.lean#L145) instantiates the unit Gamma Lévy density $\rho(s) = s^{-1} e^{-s}$ on $(0, \infty)$ at $t = 1$, proving
     $$-\log \mathbb{E}[e^{-\sigma(1)}] = \log 2 = \int_0^\infty (1 - e^{-s})\rho(s)\,ds \neq \int_0^1 (1 - e^{-s})\rho(s)\,ds.$$
   - **Repaired statements**: Integrate over $(0, \infty)$ ($\mathbb{R}_{\ge 0}$), formalized in [`Papers.arxiv_2103_11407.laplace_subordinatorLaw`](Papers/arxiv_2103_11407/CRMLaws.lean#L383) and [`Papers.arxiv_2103_11407.multivariateCRMLaw_eq_map_poissonLaw`](Papers/arxiv_2103_11407/PoissonSharing.lean#L102).

2. **Missing $(\kappa + \zeta)^{r\alpha}$ Factor in Generalized Gamma ECPF `(3.12)` (`HIBPslabposteriorSubmit.tex:685`, ``; cross-referenced at line 925 Corollary 3.7 and line 969 Corollary 3.9 ``)**:
   - **Statement discrepancy**: Equation `(3.12)` writes
     $$n!\,\varrho(\mathbf{n}_r; n \mid \gamma_0, \tau_0, \kappa) = e^{-\theta_0 \gamma_0 \psi_{\alpha,\zeta}(\kappa)} \theta_0^r \gamma_0^r \left(\frac{\kappa}{\kappa + \zeta}\right)^n \prod_{k=1}^r \frac{\Gamma(n_k - \alpha)}{\Gamma(1 - \alpha)},$$
     omitting the factor $(\kappa + \zeta)^{r\alpha}$ whenever $\alpha \neq 0$ (whereas Section 4 Equation `(4.2)` correctly includes $(\kappa + \zeta)^{\alpha - n_k}$ per cluster, producing $(\kappa + \zeta)^{r\alpha - n}$).
   - **Counterexample**: [`Papers.arxiv_2103_11407.ecpf_gg_eq312_counterexample`](Papers/arxiv_2103_11407/JumpPosteriors.lean#L197) evaluates the generalized Gamma ECPF with $\alpha = 1/2$, $\zeta = 1$, $\theta_0 = 1$, $\gamma_0 = 1$, $\kappa = 1$, $r = 1$, and $\mathbf{n}_1 = (1)$, proving that the true value equals $e^{-2(\sqrt{2} - 1)} \cdot \frac{1}{2} \sqrt{2}$, strictly differing from the printed formula $e^{-2(\sqrt{2} - 1)} \cdot \frac{1}{2}$.
   - **Repaired statements**: Include $(\kappa + \zeta)^{r\alpha}$ (equivalently $(\kappa + \zeta)^{r\alpha - N} \kappa^N$ after cancelling $\kappa^{-N}$), proved in [`Papers.arxiv_2103_11407.factorial_mul_ecpf_ggLevyDensity`](Papers/arxiv_2103_11407/JumpPosteriors.lean#L183), [`Papers.arxiv_2103_11407.marginalSlabHIBP_coeff_ggLevyDensity`](Papers/arxiv_2103_11407/MarginalECPF.lean#L729), [`Papers.arxiv_2103_11407.marginalSlabHIBP_gg_poisson_eq_ecpf_delta`](Papers/arxiv_2103_11407/PoissonHIBP.lean#L1097), and [`Papers.arxiv_2103_11407.marginalSlabHIBP_gg_sbp_bernoulli_eq_ecpf_delta`](Papers/arxiv_2103_11407/BernoulliHIBP.lean#L410).

3. **Conditioning Posteriors and Predictives on Uncollapsed Subcluster Counts vs. Collapsed Atom Counts (`HIBPslabposteriorSubmit.tex:712`, ``; `745`, ``; `782`, ``; `811`, Cor. 3.3; `880`, ``; `976`, ``)**:
   - **Statement discrepancy**: Propositions 3.3–3.5 express the conditional distributions of $B_0$, $(\mu_j)$, and $Z_j^{(M_j + 1)}$ "given $((Z_j^{(i)}, i \in [M_j]), j \in [J])$", implicitly conditioning on the uncollapsed subcluster observation tuple $(\tilde{Y}_k, N_{j,k} = n_{j,k}, \hat{A}_{j,k,l})$. When only the collapsed customer measures $Z_j^{(i)}(\{\tilde{Y}_k\}) = \sum_{l=1}^{N_{j,k}} \hat{A}_{j,k,l}^{(i)}$ are observed and marks can exceed $1$ (such as in the Poisson HIBP, or multi-customer observations when multiple subclusters sum to the same total), distinct subcluster counts $N_{j,k}$ produce the same collapsed atom count, yielding a nontrivial mixture over $(N_{j,k}, \hat{A}_{j,k,l})$ rather than a single Gamma jump distribution $\Gamma(n_k - \alpha, \zeta + \kappa)$ or fixed subcluster count $n_{j,k}$.
   - **Counterexamples**: [`Papers.arxiv_2103_11407.collapsed_atom_count_two_branches_pos`](Papers/arxiv_2103_11407/MarkSpecializations.lean#L1311) and [`Papers.arxiv_2103_11407.collapsed_atom_count_two_posterior_not_single_gamma`](Papers/arxiv_2103_11407/MarkSpecializations.lean#L1338) analyze a single-group unit Gamma–Poisson atom (`ggLevyDensity 0 1 1`, $M_1 = 1$, $r_1 = 1$) at collapsed count $2$: both $(N_1 = 1, \tilde{X}_0 = 2)$ and $(N_1 = 2, \tilde{X}_0 = 1, \tilde{X}_1 = 1)$ occur with positive probability, and the posterior jump law given the collapsed count is the strict two-component mixture
     $$\frac{1 + \log 2}{2 + \log 2}\,\mathrm{Gamma}(1, 1 + \log 2) + \frac{1}{2 + \log 2}\,\mathrm{Gamma}(2, 1 + \log 2),$$
     which differs from $\mathrm{Gamma}(n, 1 + \log 2)$ for every $n \ge 1$.
   - **Repaired statements**: Explicitly state and prove the Bayes posterior and predictive disintegration theorems conditioned on the uncollapsed subcluster observation tuple $(\tilde{Y}, (n_{j,k}, \hat{A}_{j,k,l}))$ in [`Papers.arxiv_2103_11407.coupledSubclusterLaw_slice_eq_compProd_posteriorBaseCRM`](Papers/arxiv_2103_11407/BasePosterior.lean#L965), [`Papers.arxiv_2103_11407.coupledHierarchicalLaw_slice_eq_compProd`](Papers/arxiv_2103_11407/HierarchicalPosterior.lean#L162), [`Papers.arxiv_2103_11407.coupledSubclusterLaw_slice_predictive_eq_compProd`](Papers/arxiv_2103_11407/CustomerPredictiveCoupling.lean#L1087), and [`Papers.arxiv_2103_11407.coupledSubclusterLaw_slice_unseen_predictive_eq_compProd`](Papers/arxiv_2103_11407/PredictiveCoupling.lean#L228).

## Module Map

| Module | Sections / Labels | Key Declarations |
| --- | --- | --- |
| [`CRMLaws.lean`](Papers/arxiv_2103_11407/CRMLaws.lean) | Sec. 1.2, 2.1 | `crmLaw`, `crmKernel`, `subordinatorLaw`, `subordinatorLawNNReal`, `fixedAtomLawENNReal` |
| [`LevyDensities.lean`](Papers/arxiv_2103_11407/LevyDensities.lean) | Sec. 1.2, 2.1 | `sbpLevyDensity`, `bpLevyDensity`, `ggLevyDensity`, `ggLaplaceExponent`, moment integrals |
| [`MixedTruncatedPoisson.lean`](Papers/arxiv_2103_11407/MixedTruncatedPoisson.lean) | Sec. 2.4, 3.0 (``, `(3.1)`–`(3.4)`), 3.0.1 (`(3.5)`) | `zeroTruncPoissonMeasure`, `mtpUnivariateMeasure`, `mtpMultivariateMeasure`, `cond_mtpMultivariateMeasure_eq_multinomialMeasure`, `ggMtpPMF` |
| [`SpikeSlabRates.lean`](Papers/arxiv_2103_11407/SpikeSlabRates.lean) | Sec. 2.2, 3.6, 3.7 | `thinnedLevyDensity`, `gammaRate`, `psiRate`, `sbpLevyMeasureNNReal`, `ggLevyMeasureNNReal`, `gammaLevyMeasureNNReal`, `bernoulliMarkKernel`, `poissonMarkKernel`, `negBinMarkKernel`, `negBinMarkKernel_cond_nonzero_singleton` |
| [`JumpPosteriors.lean`](Papers/arxiv_2103_11407/JumpPosteriors.lean) | Sec. 3.2.1 (``), 3.7, 4.2 (``) | `ecpf`, `factorial_mul_ecpf_ggLevyDensity`, `ecpf_gg_eq312_counterexample`, `berECPF_eq_factorial_mul_ecpf`, `jumpPosteriorMeasure`, `bernoulliJointTruncMeasure`, `cond_bernoulliJointTruncMeasure_eq_multivariateHypergeometric` |
| [`HierarchicalRepresentations.lean`](Papers/arxiv_2103_11407/HierarchicalRepresentations.lean) | Sec. 2.2, 2.3 (``) | `ibpLaw`, `ibpKernel`, `hibpGroupKernel`, `hibpLaw`, `hibpJointLaw`, `multivariateCRMLaw` |
| [`PoissonSharing.lean`](Papers/arxiv_2103_11407/PoissonSharing.lean) | Sec. 2.3, 2.4 (``) | `multivariateCRMLaw_eq_map_poissonLaw`, `subordinator_laplace_Ioo_counterexample`, `ibpRate`, `ibpRateStep`, `pi_poissonMeasure_real_singleton_eq` |
| [`MixedPoissonIBP.lean`](Papers/arxiv_2103_11407/MixedPoissonIBP.lean) | Sec. 2.5 (``), 2.5.1 | `mixedPiPoissonMeasure`, `hibpGroupKernel_fixedAtomMeasure_poisson_eq`, `cond_mixedPiPoissonMeasure_uniform`, `map_sum_hibpGroupKernel_fixedAtomMeasure_poisson_gamma_eq` |
| [`SubclusterDefs.lean`](Papers/arxiv_2103_11407/SubclusterDefs.lean) | Sec. 2.6, 3.2, 3.3 | `postThinnedLevyMeasure`, `tiltedLevyMeasure`, `jointTruncMarkMeasure`, `univariateTruncMarkMeasure`, `groupJumpPosteriorKernel`, `mtpMeasureNNReal`, `baseJumpPosteriorMeasure`, `posteriorBaseCRMLaw`, `subclusterMarkLikelihood`, `unnormalizedMarkLikelihood` |
| [`JointRepresentations.lean`](Papers/arxiv_2103_11407/JointRepresentations.lean) | Sec. 2.6, 3.0 (``), 3.1 (``) | `hibpGroupKernel_eq_pi_poisson_sum_jointTruncMarkMeasure`, `hibpLaw_eq_poisson_sum_mtp_subclusters`, `map_sum_hibpLaw_eq_poisson_sum_mtp` |
| [`MarginalECPF.lean`](Papers/arxiv_2103_11407/MarginalECPF.lean) | Sec. 3.2 (``, ``), 3.2.1–3.2.2 (``), 3.3.1–3.3.2 | `posteriorBaseCRMLaw_ggLevyMeasureNNReal`, `posteriorBaseCRMLaw_sbpLevyMeasureNNReal`, `marginalSlabHIBP_sum_perm_eq_ecpf`, `marginalSlabHIBP_coeff_ggLevyDensity`, `multiGroupECPF_eq_mul_ordered_cluster` |
| [`MultiGroupECPF.lean`](Papers/arxiv_2103_11407/MultiGroupECPF.lean) | Sec. 3.2.2 (``, `(3.13)` ``) | `lemma21LocKernel`, `lemma21LocLaw`, `lemma21LocLaw_map_diracSum_eq_poissonSharingLaw`, `lemma21LocKernel_slice_eq`, `lemma21LocLaw_slice_eq`, `sigmaFinite_realLevyMeasure`, `multiGroupECPF_mecke_eq`, `multiGroupECPF_mecke_eq_mul_ordered_cluster` |
| [`MultiGroupPartition.lean`](Papers/arxiv_2103_11407/MultiGroupPartition.lean) | Sec. 3.2.2 (``, `(3.13)` ``) | `clusterPartitionEvent`, `measurableSet_clusterPartitionEvent`, `lemma21LocLaw_partition_eq_multiGroupECPF`, `lemma21LocLaw_partition_eq_mul_ordered_cluster` |
| [`MarkSpecializations.lean`](Papers/arxiv_2103_11407/MarkSpecializations.lean) | Sec. 3.6, 3.7, Notes | `jointTruncMarkMeasure_poissonMarkKernel`, `groupJumpPosteriorKernel_ggLevyMeasureNNReal_poissonMarkKernel`, `jointTruncMarkMeasure_bernoulliMarkKernel`, `bind_groupJumpPosteriorKernel_sbp_bernoulliMarkKernel_singletons`, `collapsed_atom_count_two_posterior_not_single_gamma` |
| [`BasePosterior.lean`](Papers/arxiv_2103_11407/BasePosterior.lean) | Sec. 3.3 (``, ``) | `coupledSubclusterLaw`, `hibpJointLaw_eq_coupled_posterior_subclusters`, `coupledSubclusterLaw_slice_eq_compProd_posteriorBaseCRM`, `map_sum_poissonSharingLaw_eq_mtp` |
| [`GroupPosterior.lean`](Papers/arxiv_2103_11407/GroupPosterior.lean) | Sec. 3.4 (James 2017 Thm. 3.1) | `crmIBPJointLaw_eq_coupled_posterior`, `crmKernel_add_finset_dirac_eq_map_poissonLaw` |
| [`HierarchicalJoint.lean`](Papers/arxiv_2103_11407/HierarchicalJoint.lean) | Sec. 3.4 (``) | `crmIBPKernel`, `hibpFullJointKernel`, `hibpFullJointLaw` |
| [`HierarchicalCoupling.lean`](Papers/arxiv_2103_11407/HierarchicalCoupling.lean) | Sec. 3.4 | `coupledHierarchicalLaw`, `hibpFullJointLaw_eq_coupled_hierarchical` |
| [`HierarchicalPosteriorDefs.lean`](Papers/arxiv_2103_11407/HierarchicalPosteriorDefs.lean) | Sec. 3.4 | `posteriorGroupCRMKernel`, `posteriorGroupBaseCRMKernel`, `posteriorGroupCRMLaw`, `posteriorGroupBaseCRMLaw` |
| [`HierarchicalPosterior.lean`](Papers/arxiv_2103_11407/HierarchicalPosterior.lean) | Sec. 3.4 (``, ``) | `coupledHierarchicalLaw_slice_eq_compProd`, `coupledHierarchicalLaw_slice_snd_eq_compProd` |
| [`Predictive.lean`](Papers/arxiv_2103_11407/Predictive.lean) | Sec. 3.5 (James 2017 Prop. 3.2) | `ibpKernel_add_base`, `singleGroupPredictiveKernel`, `ibpLaw_succ_split` |
| [`PredictiveBayes.lean`](Papers/arxiv_2103_11407/PredictiveBayes.lean) | Sec. 3.5 (``) | `hatZPredictiveLaw`, `posteriorGroupPredictiveLaw`, `posteriorGroupPredictiveLaw_eq_bind_singleGroupPredictiveLaw`, `hatZPredictiveLaw_eq_poisson_sum_mtp_add_obs` |
| [`UnseenPredictive.lean`](Papers/arxiv_2103_11407/UnseenPredictive.lean) | Sec. 3.5 (Cor. 3.3), Sec. 3.5.1 | `posteriorUnseenPredictiveLaw`, `posteriorUnseenPredictiveLaw_eq_poisson_sum_mtp_add_obs`, `gg_hatZ_mtp_singleton`, `gg_hatZ_Ntilde_eq_negativeBinomial` |
| [`PredictiveCouplingDefs.lean`](Papers/arxiv_2103_11407/PredictiveCouplingDefs.lean) | Sec. 3.5 | `groupPredictiveCouplingKernel`, `splitCustomerZ` |
| [`CustomerPredictiveCoupling.lean`](Papers/arxiv_2103_11407/CustomerPredictiveCoupling.lean) | Sec. 3.5 (``) | `hibpJointLaw_update_succ_eq_coupledSubclusterLaw_compProd`, `coupledSubclusterLaw_slice_predictive_eq_compProd` |
| [`PredictiveCoupling.lean`](Papers/arxiv_2103_11407/PredictiveCoupling.lean) | Sec. 3.5 (Cor. 3.3) | `hibpJointLaw_snoc_eq_coupledSubclusterLaw_compProd`, `coupledSubclusterLaw_slice_unseen_predictive_eq_compProd` |
| [`PoissonHIBP.lean`](Papers/arxiv_2103_11407/PoissonHIBP.lean) | Sec. 3.6, 3.6.1 (Cors. 3.4–3.7) | `hibpGroupKernel_poisson_eq_pi_poisson_sum_mtp`, `hibpLaw_poisson_eq_poisson_sum_mtp_subclusters`, `posteriorGroupPredictiveLaw_poisson_eq`, `marginalSlabHIBP_gg_poisson_eq_ecpf_delta`, `posteriorGroupObservedCount_gg_poisson_eq_nb` |
| [`BernoulliHIBP.lean`](Papers/arxiv_2103_11407/BernoulliHIBP.lean) | Sec. 3.7, Sec. 4 (``) | `ibpRate_sbp_bernoulli`, `jointTruncMarkMeasure_sbp_bernoulli_eq`, `marginalSlabHIBP_gg_sbp_bernoulli_eq_ecpf_delta`, `posteriorGroupPredictiveLaw_sbp_bernoulli_eq`, `section4_gg_bp_bernoulli_ecpf_eq`, `intended_domain_joint_nonvacuity_witness` |

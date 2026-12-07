# Formalization of `arXiv:2101.01466v1`: Quickest Detection of Deception Attacks in Networked Control Systems with Physical Watermarking

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the system model, LQG watermarking cost, sequential change-point detection
analysis, MIMO and MISO CUSUM detectors, convex/primal-dual watermark optimization, and numerical
benchmark systems from:

> Arunava Naha, André Teixeira, Anders Ahlén, and Subhrakanti Dey,
> *Quickest Detection of Deception Attacks in Networked Control Systems with Physical Watermarking*,
> `arXiv:2101.01466v1` (`https://arxiv.org/abs/2101.01466`).

## Source & Attribution

- **Title**: *Quickest Detection of Deception Attacks in Networked Control Systems with Physical Watermarking*
- **Author(s)**: Arunava Naha, Andre Teixeira, Anders Ahlen, Subhrakanti Dey
- **Copyright**: Copyright © 2021 Arunava Naha, Andre Teixeira, Anders Ahlen, Subhrakanti Dey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01466 (`arXiv:2101.01466v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

All 16 leaf modules in `Papers.arxiv_2101_01466` are verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and all declarations
scoped inside `namespace Papers.arxiv_2101_01466`.

- **Compiled scope**: Formalizes all compiled mathematical definitions, propositions, lemmas,
  theorems, corollaries, remarks, algorithmic soundness properties, and benchmark system models in
  `physical_watermarking_vector_case.tex` (`arXiv:2101.01466v1`).
- **Schematics vs. empirical simulation plots**: Figures 1–2 (`system_schematics_normal.png`,
  `system_schematics_attack.png`) depict the normal and attacked closed-loop estimator/controller
  architectures formalized in `SystemModel.lean` and `WatermarkedFilter.lean`. Section V's Monte
  Carlo empirical simulation curves (Figures 3–10) are empirical plots rather than formal claims
  and are not re-simulated numerically; instead, `Benchmarks.lean` formalizes the exact
  mathematical plant parameters of System-A (`Fin 2` MISO) and System-B (`Fin 4` MIMO), proves
  their controllability, observability, Schur stability/instability, and stabilizing Riccati
  solutions, and constructs explicit closed-form witnesses showing joint satisfiability of all
  main-theorem hypotheses.

## Formalization Notes

During formalization of `physical_watermarking_vector_case.tex`
(`arXiv:2101.01466v1`), five minor mathematical discrepancies and one matrix notation typography
were resolved with explicit verified counterexamples on controllable, observable stabilizing LQG
systems together with sharp repaired theorems preserving all downstream results:

1. **Lag Cross-Covariance Transpose in Lemma 1 and Corollary 1.2**
   (`physical_watermarking_vector_case.tex:494-498`, `522-538`, `958`, `1025-1050`, `arXiv:2101.01466v1`):
   Appendix C writes $E_{zz}(-k_0) = \mathbb{E}[z_{k-k_0} z_k^\top] = A_a^{k_0} E_{zz}(0)$, which
   transposes the true lag covariance $\mathbb{E}[z_{k-k_0} z_k^\top] = E_{zz}(0) (A_a^\top)^{k_0}$
   whenever $A_a E_{zz}(0) \ne E_{zz}(0) A_a^\top$. Consequently, the literal series
   $E_{xz,\mathrm{paper}}(-1) = \sum_{i=0}^\infty \mathcal{A}^i K A_a^{i+1} E_{zz}(0)$
   (`Papers.arxiv_2101_01466.paperAttackStateObsCrossCov`) and
   `Papers.arxiv_2101_01466.paperAttackInnovCov` differ from the true stationary expectations
   `Papers.arxiv_2101_01466.attackStateObsCrossCov`
   ($\sum_{i=0}^\infty \mathcal{A}^i K E_{zz}(0) (A_a^\top)^{i+1}$) and
   `Papers.arxiv_2101_01466.attackInnovCov` on asymmetric MIMO attacks (while agreeing identically
   in the scalar MISO case $m = 1$ and whenever $A_a E_{zz}(0) = E_{zz}(0) A_a^\top$, including
   System-B).
   - **Counterexample**: `Papers.arxiv_2101_01466.exists_lemma1_crossCov_counterexample` (`MimoMoments.lean`).
   - **Repaired statements**: `Papers.arxiv_2101_01466.vecCrossCov_attackObsSeq_add_right`
     (`SystemModel.lean`); `Papers.arxiv_2101_01466.vecCrossCov_stationary_attackState_obs`,
     `Papers.arxiv_2101_01466.vecCov_stationary_attackInnov`,
     `Papers.arxiv_2101_01466.attackStateObsCrossCov_eq_of_diagonalizable`,
     `Papers.arxiv_2101_01466.attackStateObsCrossCov_eq_paper_of_comm`, and
     `Papers.arxiv_2101_01466.attackInnovCov_eq_paper_of_comm` (`MimoMoments.lean`).

2. **Factor of `1/2` and Equality Boundary in the MIMO Optimality-Gap Corollary**
   (Corollary 2.1, unlabelled Corollary after Theorem 2, `physical_watermarking_vector_case.tex:566-569`, `arXiv:2101.01466v1`):
   Subtracting the sub-optimal KLD formula from the optimal expected KLD formula in Theorem 2
   cancels the shared trace, dimension, and $\log|\Sigma_\gamma|$ terms, yielding
   $$\mathbb{E}[D_{\mathrm{opt}}] - D_{\mathrm{subopt}} =
     \frac{1}{2}\log \frac{\lvert \Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top \rvert}{\lvert Q_a \rvert},$$
   rather than $\log \frac{\lvert \Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top \rvert}{\lvert Q_a \rvert}$
   (missing the leading $\frac{1}{2}$ factor). Furthermore, because
   $\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top \succeq Q_a \succ 0$ allows equality,
   the gap is nonnegative (`≥ 0`) and strictly positive if and only if
   $\Sigma_{\widetilde{\gamma}} - C B \Sigma_e B^\top C^\top \ne Q_a$ (vanishing when, e.g.,
   $A_a = 0$ and $C(A + B L) = 0$).
   - **Counterexamples**: `Papers.arxiv_2101_01466.exists_optimalityGap_missing_half_counterexample` and
     `Papers.arxiv_2101_01466.exists_optimalityGap_eq_zero_counterexample` (`MimoKld.lean`).
   - **Repaired statements**: `Papers.arxiv_2101_01466.optCusumExpectedKLD_sub_suboptCusumKLD`,
     `Papers.arxiv_2101_01466.optCusumExpectedKLD_sub_suboptCusumKLD_nonneg`, and
     `Papers.arxiv_2101_01466.optCusumExpectedKLD_sub_suboptCusumKLD_pos_iff` (`MimoKld.lean`).

3. **Zero-Watermarking and Channel-Tie Edge Cases in Theorem 4 (MISO Optimum $\Lambda_e$)**
   (Theorem 4, `physical_watermarking_vector_case.tex:709-711`, `1163-1232`, `arXiv:2101.01466v1`):
   Theorem 4 states that the optimal diagonal $\Lambda_e$ maximizing expected KLD (optimal CUSUM)
   or KLD (sub-optimal CUSUM) subject to $\Delta\mathrm{LQG} \le J$ contains "only one non-zero
   element". Under all standing MISO LQG assumptions with $J > 0$:
   (a) for the sub-optimal CUSUM test at small attacker variance $\sigma_z^2 > 0$, $\Lambda_e = 0$
   (zero non-zero entries) can be the strict unique global maximizer; and
   (b) for the optimal CUSUM test under tied eigen-channel KLD-to-LQG ratios, interior
   combinations along the budget-saturating edge with two strictly positive entries also attain the
   global maximum. Convexity on the feasible simplex ensures existence of an extreme-point global
   maximizer with *at most* one non-zero entry (and *exactly* one non-zero entry for `misoOptKld`
   when $J > 0$, or for `misoSuboptKld` when at least one axis vertex matches or exceeds zero
   watermarking), preserving the global rank-one PSD reduction $\Sigma_e = v_\lambda v_\lambda^\top$.
   - **Counterexamples**:
     `Papers.arxiv_2101_01466.exists_theorem4_subopt_unique_zero_maximizer_counterexample` and
     `Papers.arxiv_2101_01466.exists_theorem4_opt_two_nonzero_maximizer_counterexample`
     (`MisoOptimization.lean`).
   - **Repaired statements**:
     `Papers.arxiv_2101_01466.exists_extreme_maximizer_of_convexOn_simplex`,
     `Papers.arxiv_2101_01466.exists_single_nonzero_maximizer_misoOptKld`,
     `Papers.arxiv_2101_01466.unique_maximizer_misoOptKld_of_ratio_lt`,
     `Papers.arxiv_2101_01466.exists_atMostOne_nonzero_maximizer_misoSuboptKld`,
     `Papers.arxiv_2101_01466.exists_single_nonzero_maximizer_misoSuboptKld_of_gt_zero`,
     `Papers.arxiv_2101_01466.exists_rankOne_dominating_misoOptKld`, and
     `Papers.arxiv_2101_01466.exists_rankOne_dominating_misoSuboptKld` (`MisoOptimization.lean`).

4. **Sub-Optimal CUSUM Lagrangian Constant, Gradient Factor, and Hessian in Appendix H**
   (Appendix H, `physical_watermarking_vector_case.tex:1257-1279`, `arXiv:2101.01466v1`):
   (a) Negating the MISO sub-optimal KLD formula in Lemma 2 gives constant $+\frac{1}{2}$ rather
   than $-\frac{1}{2}$ in the Appendix H sub-optimal Lagrangian $L(v_\lambda, \mu)$
   (`paperSuboptWatermarkLagrangian = suboptWatermarkLagrangian - 1`; derivatives are unaffected);
   (b) the printed gradient equation in Appendix H omits the strictly positive scalar denominator
   $D(v_\lambda) = M_z \sigma_z^2 + v_\lambda^\top M_{ev} v_\lambda > 0$, where the exact relation
   is $D(v_\lambda)\,\nabla_{v_\lambda} L(v_\lambda, \mu) = C_c(v_\lambda, \mu) v_\lambda$
   (preserving the stationary locus $\nabla_{v_\lambda} L = 0 \iff C_c v_\lambda = 0$); and
   (c) the printed Hessian formula in Appendix H writes
   $H_s = C_{ca}^\top + 2 M_{ev} v_\lambda v_\lambda^\top C_{cb}$
   (`paperSuboptHessian`), omitting both $D(v_\lambda)$ and the product-rule term
   $(v_\lambda^\top M_{ev} v_\lambda) C_{cb}^\top$.
   - **Counterexample**:
     `Papers.arxiv_2101_01466.exists_appendixH_subopt_lagrangian_discrepancy_counterexample`
     (`MisoSuboptLagrangian.lean`).
   - **Repaired statements**:
     `Papers.arxiv_2101_01466.paperSuboptWatermarkLagrangian_eq_sub_one`,
     `Papers.arxiv_2101_01466.hasFDerivAt_suboptWatermarkLagrangian`,
     `Papers.arxiv_2101_01466.suboptDenom_smul_suboptLagrangianGrad`,
     `Papers.arxiv_2101_01466.suboptLagrangianGrad_eq_zero_iff`,
     `Papers.arxiv_2101_01466.suboptLagrangianHessian`,
     `Papers.arxiv_2101_01466.hasFDerivAt_suboptLagrangianGrad`,
     `Papers.arxiv_2101_01466.suboptDenom_smul_suboptLagrangianHessian_of_grad_eq_zero`, and
     `Papers.arxiv_2101_01466.primalDualRun_subopt_sound` (`MisoSuboptLagrangian.lean`).

5. **Innovation-Only Conditioning Cross-Term in Remark 10 (Eq. (56))**
   (`physical_watermarking_vector_case.tex:577-603`, `arXiv:2101.01466v1`):
   Remark 10 states that the innovation-only conditional formula
   `Papers.arxiv_2101_01466.onlyInnoKLDFormula` (Eq. (56)) matches the
   expected conditional KLD when conditioning solely on past innovations $\{\bar\gamma\}_1^{k-1}$
   and is bounded above by `Papers.arxiv_2101_01466.optCusumExpectedKLD` (Theorem 2).
   While the true conditional Gaussian variance `Papers.arxiv_2101_01466.onlyInnoCondCov` satisfies
   `onlyInnoCondCov ≥ Qa` and therefore always satisfies the true Law-of-Total-Covariance dominance
   `Papers.arxiv_2101_01466.optCusumExpectedKLD_onlyInnoCondCov_le` (equaling the expected
   Gaussian KL divergence in
   `Papers.arxiv_2101_01466.integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq`, and
   matching `onlyInnoKLDFormula` for `k ≤ 2` where `onlyInnoCrossMean = 0`), for `k ≥ 3` the
   printed trace correction `- Eμ - Eμᵀ` (`onlyInnoCrossMean`, whose `onlyInnoLagCov` factor
   carries a minus sign) can be negative definite, inflating
   `onlyInnoKLDFormula ... 3` strictly above `optCusumExpectedKLD Sγ Sγ_tilde Qa`.
   - **Counterexample**:
     `Papers.arxiv_2101_01466.exists_remark8_onlyInnoKLDFormula_gt_optCusumExpectedKLD_counterexample`
     (`MimoComparison.lean`).
   - **Repaired statements**:
     `Papers.arxiv_2101_01466.optCusumExpectedKLD_onlyInnoCondCov_le`,
     `Papers.arxiv_2101_01466.onlyInnoKLDFormula_le_optCusumExpectedKLD_of_le_two`,
     `Papers.arxiv_2101_01466.integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq`, and
     `Papers.arxiv_2101_01466.integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq_onlyInnoKLDFormula_of_le_two`
     (`MimoComparison.lean`).

6. **Appendix I Typographical Notation (`systemBAa`)**
   (Appendix I, `physical_watermarking_vector_case.tex:1330`, `arXiv:2101.01466v1`):
   For the two-output (`nm = Fin 2`) System-B plant with $\mathbf{Q}_a = \mathrm{diag}[5\; 5]$,
   the source prints $\mathbf{A}_a = \mathrm{diag}[0.4\; 0.2\; 0.2\; 0.7]$, placing `diag`
   before the flattened $2 \times 2$ entries rather than the $2 \times 2$ matrix
   $\begin{bmatrix} 0.4 & 0.2 \\ 0.2 & 0.7 \end{bmatrix}$. In `Benchmarks.lean`,
   `Papers.arxiv_2101_01466.systemBAa` uses this compatible symmetric $2 \times 2$ matrix, which
   has real eigenvalues $0.3$ and $0.8$ inside $(-1, 1)$ and commutes with `systemBQa = 5 • 1`.

## Module Map

| Module | Source Coverage | Key Formalized Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2101_01466` | Umbrella export | Re-exports all 16 leaf modules |
| [`SystemModel.lean`](Papers/arxiv_2101_01466/SystemModel.lean) | Sec. II-A, II-B, III-A | `watermarkStateStep`, `watermarkObs`, `IsStabilizingFilterDARE`, `existsUnique_isStabilizingFilterDARE`, `watermarkLqrGain`, `attackObsSeq`, `attackObsCov`, stationary lag moments |
| [`WatermarkedFilter.lean`](Papers/arxiv_2101_01466/WatermarkedFilter.lean) | Sec. II-B, III-A | `receivedObs`, `kalmanFiltSeq`, `kalmanPredSeq`, `kalmanInnovSeq`, `attackFilterMatrix`, `kalmanInnovSeq_watermarkedPlantObsSeq_congr`, normal block-diagonal covariance |
| [`LqgCost.lean`](Papers/arxiv_2101_01466/LqgCost.lean) | Theorem 3 | `lqgCostLyapunov`, `lqgWatermarkWeight`, `deltaLQG`, `tendsto_integral_cesaroWatermarkedStageCost_sub` |
| [`SylvesterSeries.lean`](Papers/arxiv_2101_01466/SylvesterSeries.lean) | Apps. C, D, F | `rectSteinSeries_add_middle`, `tsum_pow_mul_mul_pow_succ`, `rectSteinSeries_smul_one_right`, `sylvesterDiagCore`, `rectSteinSeries_eq_of_diagonalizable` |
| [`DetectionDelay.lean`](Papers/arxiv_2101_01466/DetectionDelay.lean) | Sec. III-B, III-C | `avgDetectionDelay`, `supAvgDetectionDelay`, `avgRunLength`, `arl_cusumStoppingTime_log_ge`, `ofReal_le_supAvgDetectionDelayENNReal_of_arl_ge`, `tendsto_supAvgDetectionDelay_cusumStoppingTime_div_log` |
| [`MimoDefs.lean`](Papers/arxiv_2101_01466/MimoDefs.lean) | Sec. IV-A | `optCusumCondMean`, `normalJointCov`, `attackJointCov`, `attackStateObsCrossCov`, `paperAttackStateObsCrossCov`, `attackStateCovZ`, `attackInnovCov`, `optCusumExpectedKLD`, `suboptCusumKLD` |
| [`MimoCusum.lean`](Papers/arxiv_2101_01466/MimoCusum.lean) | Theorem 1, Corollary 1.1, Apps. A–B | `kalmanInnovSeq_receivedObs_attackObsSeq_succ_eq_sum`, `chainRule_multivariateGaussianPDFReal_div`, `hasLaw_attackInnov_cond`, `optCusumProcess`, `arl_optCusumStoppingTime_ge`, `vecCov_sum_attackInnov_watermark`, `suboptCusumProcess`, `arl_suboptCusumStoppingTime_ge` |
| [`MimoMoments.lean`](Papers/arxiv_2101_01466/MimoMoments.lean) | Lemma 1, Remark 6, Corollary 1.2, Apps. C–D | `vecCov_stationary_attackState`, `vecCov_stationary_attackInnov`, `posSemidef_attackInnovCov_sub_Qa`, `attackStateObsCrossCov_eq_of_diagonalizable`, `exists_lemma1_crossCov_counterexample` |
| [`MimoKld.lean`](Papers/arxiv_2101_01466/MimoKld.lean) | Theorem 2, Corollary 2.1, App. E | `integral_toReal_klDiv_multivariateGaussian_eq_optCusumExpectedKLD`, `toReal_klDiv_multivariateGaussian_joint_eq_suboptCusumKLD`, `tendsto_supAvgDetectionDelay_optCusum_div_log`, `eventually_le_supAvgDetectionDelayENNReal_cusumStoppingTime_of_tendsto_ae`, `tendsto_supAvgDetectionDelay_suboptCusum_div_log`, `optCusumExpectedKLD_sub_suboptCusumKLD`, `optCusumExpectedKLD_sub_suboptCusumKLD_pos_iff`, `exists_optimalityGap_missing_half_counterexample`, `exists_optimalityGap_eq_zero_counterexample` |
| [`MimoSaddWitness.lean`](Papers/arxiv_2101_01466/MimoSaddWitness.lean) | Sec. III-C non-i.i.d. witness | `exists_noniid_suboptCusum_asymptotic_sadd_witness` |
| [`MimoComparison.lean`](Papers/arxiv_2101_01466/MimoComparison.lean) | Remark 10, Sec. V-F | `onlyInnoGramG`, `onlyInnoCondCov`, `onlyInnoKLDFormula`, `optCusumExpectedKLD_onlyInnoCondCov_le`, `onlyInnoKLDFormula_le_optCusumExpectedKLD_of_le_two`, `integral_toReal_klDiv_multivariateGaussian_onlyInnoCondCov_eq`, `exists_remark8_onlyInnoKLDFormula_gt_optCusumExpectedKLD_counterexample`, `npWatermarkLyapunov`, `npStatistic`, `npStoppingTime`, `npAvgDetectionDelay` |
| [`MisoKld.lean`](Papers/arxiv_2101_01466/MisoKld.lean) | Sec. IV-B, Lemma 2, Remark 13, App. F | `misoAa`, `misoAttackGainMz`, `misoWatermarkCoreMev`, `misoWatermarkGainMe`, `misoOptKld`, `misoSuboptKld`, `miso_optCusumExpectedKLD_eq`, `miso_suboptCusumKLD_eq`, `strictConvexOn_misoOptKld_sigmaZSq`, `strictConvexOn_misoSuboptKld_sigmaZSq`, `misoOptKld_min_iff`, `misoSuboptKld_min_iff` |
| [`MisoOptimization.lean`](Papers/arxiv_2101_01466/MisoOptimization.lean) | Sec. IV-C, Theorem 4, App. G | `posSemidef_spectral_decomposition`, `misoHkld`, `convexOn_misoOptKld_eigenvalues`, `posSemidef_misoSuboptDiagHessian`, `convexOn_misoSuboptKld_eigenvalues`, `exists_single_nonzero_maximizer_misoOptKld`, `exists_atMostOne_nonzero_maximizer_misoSuboptKld`, `exists_rankOne_dominating_misoOptKld`, `exists_rankOne_dominating_misoSuboptKld`, `exists_theorem4_subopt_unique_zero_maximizer_counterexample`, `exists_theorem4_opt_two_nonzero_maximizer_counterexample` |
| [`MisoLagrangian.lean`](Papers/arxiv_2101_01466/MisoLagrangian.lean) | Sec. IV-C, App. H | `vecMulVec_sqrt_smul`, `deltaLQG_smul_vecMulVec`, `misoOptKld_vecMulVec_le_iff`, `optWatermarkLagrangian`, `optLagrangianMatrix`, `hasFDerivAt_optWatermarkLagrangian`, `hasFDerivAt_optLagrangianGrad_transpose`, `misoOptKld_vecMulVec_global_max_of_kkt` |
| [`MisoSuboptLagrangian.lean`](Papers/arxiv_2101_01466/MisoSuboptLagrangian.lean) | App. H, Algorithm 1 | `suboptDenom`, `suboptWatermarkLagrangian`, `suboptLagrangianGrad`, `paperSuboptCc`, `suboptDenom_smul_suboptLagrangianGrad`, `suboptLagrangianHessian`, `paperSuboptHessian`, `hasFDerivAt_suboptLagrangianGrad`, `suboptDenom_smul_suboptLagrangianHessian_of_grad_eq_zero`, `exists_appendixH_subopt_lagrangian_discrepancy_counterexample`, `primalDualRun_opt_sound`, `primalDualRun_subopt_sound` |
| [`Benchmarks.lean`](Papers/arxiv_2101_01466/Benchmarks.lean) | Sec. V, App. I | `systemAA`–`systemA_lqg_and_miso_properties`, `systemBA`–`systemB_lqg_and_mimo_properties`, `exists_miso_openLoopUnstable_joint_witness`, `exists_mimo_openLoopUnstable_joint_witness` |

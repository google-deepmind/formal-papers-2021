# Over-the-Air Computation via Broadband Channels (`arXiv:2106.02243v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the paper
*Over-the-Air Computation via Broadband Channels* by Tianrui Qin, Wanchun Liu, Branka Vucetic,
and Yonghui Li (`arXiv:2106.02243v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Over-the-Air Computation via Broadband Channels*
- **Author(s)**: Tianrui Qin, Wanchun Liu, Branka Vucetic, Yonghui Li
- **Copyright**: Copyright © 2021 Tianrui Qin, Wanchun Liu, Branka Vucetic, Yonghui Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02243 (`arXiv:2106.02243v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, equations, propositions, remarks, and analytical comparisons in
`arXiv:2106.02243v1` are formalized and proved under standard Lean axioms:

1. **Multi-Frequency AirComp System Model and Complex Gaussian Noise (Section II)**:
   - Affine standardization $\bar{x}_k = (x_k - \mu)/\delta$ of non-zero-mean, non-unit-variance
     sensor measurements, probability-measure moment standardization, and exact squared-error
     scaling (Footnote 2).
   - Real two-dimensional vector representation $\mathbf{b}_{km}, \mathbf{r}_m, \mathbf{n}_m \in
     \mathbb{R}^2$ and $2 \times 2$ orthogonal-similarity channel matrices $\mathbf{H}_{km} \in
     \mathbb{R}^{2 \times 2}$ of complex sub-carrier coefficients $h_{km} \in \mathbb{C}$,
     together with exact equivalence between the complex and real channel output equations
     (Eqs. (2)–(4)).
   - Per-sensor transmit power constraint $\sum_{m=1}^M \mathbb{E}[\lvert b_{km} x_k \rvert^2] =
     \sum_{m=1}^M \lvert \mathbf{b}_{km} \rvert^2 \le P$ derived measure-theoretically from the
     unit-variance assumption $\mathbb{E}[x_k^2] = 1$ (Eq. (1)).
   - Fusion center linear combiner output $r = \sum_{m=1}^M \mathbf{g}_m^\top \mathbf{r}_m$,
     measure-theoretic derivation of the closed-form computation mean-squared error (CMSE) from
     $\mathbb{E}[\lvert r - \sum_{k=1}^K x_k \rvert^2]$ under uncorrelated zero-mean unit-variance
     measurements and white complex Gaussian receiver noise of variance $\sigma^2 / 2$ per real
     component (Eqs. (5)–(7)), explicit instantiation on the canonical joint Gaussian probability
     space $\mathcal{N}(0, \mathbf{I}_K) \times \mathcal{CN}(0, \sigma^2 \mathbf{I}_M)$ built on
     `TauCeti.Probability.properComplexGaussianMeasure` and `ProbabilityTheory.multivariateGaussian`,
     and the stacked $2M$-dimensional matrix formulation
     $\mathrm{CMSE} = (\mathbf{g}^\top \mathbf{S} - \mathbf{1}^\top)(\mathbf{g}^\top \mathbf{S} -
     \mathbf{1}^\top)^\top + \frac{1}{2}\sigma^2 \mathbf{g}^\top \mathbf{g}$ (Eqs. (8)–(9)).
2. **AirComp Optimization and Alternating Minimization (Section III)**:
   - Bi-convexity of the CMSE optimization problem (Eq. (10)) in $\mathbf{g}$ and
     $\{\mathbf{b}_{km}\}$, convexity of the feasible transmit power set, and joint non-convexity
     of the coupled objective in $(\mathbf{g}, \mathbf{b})$ over the feasible region whenever at
     least one channel entry is nonzero and $P > 0$.
   - Directional and Fréchet derivatives of the receive objective confirming the receive
     stationarity equation in Subsection III-A (unnumbered in compiled output), positive
     definiteness and invertibility of the regularized receive Gram matrix
     $\mathbf{S}\mathbf{S}^\top + \frac{1}{2}\sigma^2 \mathbf{I}$ for $\sigma \ne 0$, unique
     global optimality of the closed-form receive scaling vector
     $(\mathbf{g}^\star)^\top = \mathbf{1}^\top \mathbf{S}^\top (\mathbf{S}\mathbf{S}^\top +
     \frac{1}{2}\sigma^2 \mathbf{I})^{-1}$ (Proposition 1), and weak and strict monotonic decrease
     of $\lvert \mathbf{g}^\star \rvert^2$ with respect to receiver noise variance $\sigma^2$.
   - Decoupling of the transmit optimization into $K$ independent convex subproblems (Eq. (11)),
     Fréchet derivative of the per-sensor Lagrangian matching the Karush–Kuhn–Tucker (KKT)
     stationarity condition and global KKT sufficiency (Eqs. (12)–(14)), Scenario 1 rank-one
     characterization $\mathrm{rank}(\mathbf{h}_k \mathbf{h}_k^\top) =
     \mathrm{rank}([\mathbf{h}_k \mathbf{h}_k^\top, \mathbf{h}_k]) = 1 < 2M$ with infinitely many
     solutions, explicit Moore–Penrose pseudoinverse formula $(\mathbf{h}_k \mathbf{h}_k^\top)^+ =
     (\mathbf{h}_k^\top \mathbf{h}_k)^{-2} \mathbf{h}_k \mathbf{h}_k^\top$ (using
     `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`), general solution parameterization,
     orthogonality, and minimum-norm property of
     $\mathbf{b}_k^\circ = (\mathbf{h}_k \mathbf{h}_k^\top)^+ \mathbf{h}_k$ ($\lambda = 0$,
     Eqs. (15)–(17)), Scenario 2 invariant eigenpairs and reciprocal inverse eigenvalues, positive
     definiteness, invertibility, strict norm monotonicity, and unique KKT multiplier
     $\lambda^\star = \sqrt{\lvert \mathbf{h}_k \rvert^2 / P} - \lvert \mathbf{h}_k \rvert^2$
     ($\lambda > 0$, Eq. (18)), and global optimality of the closed-form transmit scaling vector
     $\mathbf{b}_k^\star$ (Proposition 2).
   - Formalization of the alternating minimization iteration sequence with guaranteed power
     feasibility, monotone CMSE decrease from any feasible initialization, and convergence.
3. **Computational Complexity Reduction, RNO vs. CNO Comparison, and Benchmarks (Sections IV–V)**:
   - Cauchy–Schwarz inequality $\mathbf{g}_m^\top \mathbf{H}_{km} \mathbf{b}_{km} \le
     \lvert \mathbf{g}_m \rvert \lvert \mathbf{H}_{km} \mathbf{b}_{km} \rvert$ on $\mathbb{R}^2$,
     zero-angle equality condition, and norm-preserving phase-aligned transmit scaling
     (Eq. (19)).
   - Equivalence of the minimum per-sensor loss and joint CMSE between the inner-product objective
     and the norm-based objective (Eqs. (20)–(21)), one-dimensional real-axis alignment zeroing
     the second coordinate of $\mathbf{g}_m$ and $\mathbf{H}_{km} \mathbf{b}_{km}$ (unnumbered
     display in Section IV), and lossless equality of the optimal infimum between the reduced
     $M$-dimensional real design problem and the full $2M$-dimensional AirComp problem.
   - Simultaneous dual-task orthogonal multiplexing across the two real coordinates of each
     complex frequency channel with zero inter-task cross-talk (Remark 1).
   - Complex-number-operation (CNO) fusion center model (Subsection IV-A, Eq. (22)),
     measure-theoretic derivation of the unreduced CNO computation MSE from Eq. (6) (both in
     general and on `airCompMeasure`), phase-alignment equivalence of its constrained infimum with
     Eq. (23), exact proof that real-number-operation (RNO) processing halves the effective
     receiver noise power (a 3 dB SNR gain), and strict RNO superiority both pointwise (whenever
     $\sigma \ne 0$ and $\tilde{\mathbf{g}} \ne \mathbf{0}$) and at the optimal infimum (whenever
     $P > 0$, $\sigma \ne 0$, and at least one channel entry is nonzero; Remark 2).
   - Analytical formalization of the Section V baseline policies (Baseline 1 fixed unit receive
     scaling and its $\frac{1}{2}\sigma^2$ noise penalty per added unutilized channel; Baseline 2
     uniform transmit power $P / M$) and an intended-domain 2-sensor 2-frequency complex broadband
     channel benchmark demonstrating strict multi-frequency diversity gain over every
     single-frequency policy. (The Monte Carlo averaging over $10^5$ random Rayleigh fading trials
     in Section V is an empirical simulation study; its underlying analytical policies and
     multi-frequency diversity mechanism are formalized deterministically in
     `RealVsComplex.lean`.)

## Section-to-Module Mapping

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (Footnote 2, Eqs. (1)–(9)) | `Papers.arxiv_2106_02243.SystemModel` | `normalizedMeasurement`, `sum_measurement_eq_scale_add`, `sq_sub_sum_measurement_eq`, `complexToRealVec`, `channelRealMatrix`, `channelRealMatrix_mulVec_complexToRealVec`, `sensorPower`, `IsFeasibleSensorTx`, `IsFeasibleTx`, `sum_integral_normSq_mul_eq_sensorPower`, `complexChannelOutput`, `realChannelOutput`, `complexToRealVec_complexChannelOutput`, `fcOutput`, `cmse`, `integral_sq_fcOutput_sub_sum_eq_cmse`, `signalMatrix`, `matrixCmse`, `cmse_eq_matrixCmse`, `effectiveChannelVec` |
| Section II (Footnote 2, Eqs. (1)–(7) canonical Gaussian model) | `Papers.arxiv_2106_02243.GaussianNoise` | `integral_normalizedMeasurement_eq_zero`, `integral_sq_normalizedMeasurement_eq_one`, `integral_sq_sub_sum_measurement_eq`, `whiteComplexGaussianNoise`, `integral_complexToRealVec_mul_whiteComplexGaussianNoise`, `airCompMeasure`, `sum_integral_normSq_mul_airCompMeasure`, `integral_sq_fcOutput_sub_sum_airCompMeasure` |
| Section II end (Eq. (10)), Section III opening, Subsection III-A (Proposition 1) | `Papers.arxiv_2106_02243.RxOptimization` | `convexOn_cmse_rx`, `convex_feasibleTxSet`, `convexOn_cmse_tx`, `not_convexOn_cmse_joint_feasible`, `not_convexOn_cmse_joint`, `hasDerivAt_matrixCmse_rx`, `hasFDerivAt_matrixCmse_rx`, `fderiv_matrixCmse_rx_eq_zero_iff`, `rxGramMatrix`, `posDef_rxGramMatrix`, `optimalRxStacked`, `optimalRx`, `cmse_optimalRx_le`, `cmse_eq_cmse_optimalRx_iff`, `dotProduct_optimalRxStacked_le_of_le`, `dotProduct_optimalRxStacked_lt_of_lt` |
| Subsection III-B (Proposition 2, Eqs. (11)–(18)) | `Papers.arxiv_2106_02243.TxOptimization` | `txLagrangian`, `hasDerivAt_txLagrangian`, `hasFDerivAt_txLagrangian`, `fderiv_txLagrangian_eq_zero_iff`, `IsTxKKT`, `isTxKKT_sq_dotProduct_sub_one_le`, `rank_outerSelf_eq_one`, `rank_augmented_outerSelf_eq_one`, `infinite_solutions_outerSelf_mulVec`, `pinv_outerSelf`, `minNormTxVec`, `outerSelf_mulVec_eq_self_iff`, `dotProduct_minNormTxVec_sub_eq_zero`, `dotProduct_minNormTxVec_le`, `mulVec_txRegMatrix_self`, `inv_mulVec_txRegMatrix_of_orthogonal`, `regTxVec`, `dotProduct_regTxVec_self_strictAnti`, `optimalTxLambda`, `dotProduct_regTxVec_eq_iff_eq_optimalTxLambda`, `optimalTxSensor`, `optimalTx`, `isTxKKT_optimalTxSensorStacked`, `sensorLoss_optimalTxSensor_le`, `cmse_optimalTx_le` |
| Section III opening (alternating minimization) | `Papers.arxiv_2106_02243.AlternatingMin` | `altMinStep`, `altMinIter`, `isFeasibleTx_altMinIter`, `cmse_altMinStep_le`, `antitone_cmse_altMinIter`, `cmse_altMinIter_le_initial`, `exists_tendsto_cmse_altMinIter` |
| Section IV (Eqs. (19)–(21), Remark 1) | `Papers.arxiv_2106_02243.ComplexityReduction` | `vecNorm2`, `dotProduct_channelRealMatrix_mulVec_le`, `alignedTxVec`, `dotProduct_channelRealMatrix_alignedTxVec`, `normSensorLoss`, `cmseNorm`, `sInf_normSensorLoss_eq_sInf_sensorLoss`, `sInf_cmseNorm_eq_sInf_cmse`, `alignedRxVec`, `alignedTxFromScalar`, `reducedCmse`, `cmse_alignedRxVec_alignedTxFromScalar_vecNorm2`, `sInf_reducedCmse_eq_sInf_cmse`, `dualTaskChannelSignal`, `fcOutput_alignedRxVec_dualTaskChannelSignal`, `fcOutput_orthogonalRxVec_dualTaskChannelSignal` |
| Subsection IV-A (Eqs. (22)–(23), Remark 2) and Section V | `Papers.arxiv_2106_02243.RealVsComplex` | `cnoFcOutput`, `cmseCnoRaw`, `integral_normSq_cnoFcOutput_sub_sum_eq_cmseCnoRaw`, `integral_normSq_cnoFcOutput_sub_sum_airCompMeasure`, `cnoAlignedTx`, `sInf_cmseCnoRaw_eq_sInf_cmseCno`, `cmseCno`, `cmseCno_sub_cmseNorm`, `cmseNorm_complexToRealVec_eq_cmseCno_half_noise`, `cmseNorm_lt_cmseCno`, `sInf_cmse_le_sInf_cmseCno`, `sInf_cmse_lt_sInf_cmseCno`, `sInf_cmse_lt_sInf_cmseCnoRaw`, `baselineOneRx`, `cmse_baselineOneRx_lt_succ`, `baselineTwoUniformPower`, `benchmarkChannel`, `benchmark_twoFreq_cmse_lt_singleFreq` |

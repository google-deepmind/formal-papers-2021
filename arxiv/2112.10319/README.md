# A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite Impulse Response Model (`arXiv:2112.10319v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ju, Chen, Mu, and Ljung (*A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite Impulse Response Model*, `arXiv:2112.10319v2`), developed under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

## Formalization Notes

All notes below refer to the compiled LaTeX source of `arXiv:2112.10319v2` (`Tutorial_ls_estimator.tex`, up to `\end{document}`, excluding commented-out text).

1. **Section IV, Theorem 7 Part 2**:
   - *Source text*: States `"such that \|\hat{S}^{-1}\|_F < \|P^{-1}\|_F is bounded"`, using strict inequality `<` and omitting the hypothesis that $\hat{\eta}_N \in \widetilde{\Omega}$ eventually almost surely (which is explicitly required in Lemma B.17).
   - *Counterexample*: When $n = 0$ or when $\widehat{\sigma^2} = 0$ (e.g., noiseless observations $Y = 0$), $\hat{S}(\eta) = P(\eta)$, so $\|\hat{S}(\eta)^{-1}\|_F = \|P(\eta)^{-1}\|_F$. This is formally witnessed for $n = 1 < N = 2$ with positive definite $\Phi^\top \Phi$ and $P$ by `FIRLeastSquares.exists_rlsHatS_inv_norm_eq_of_zero_noise` in [`RegularizedLSAsymptotics.lean`](Papers/arxiv_2112_10319/RegularizedLSAsymptotics.lean).
   - *Repaired formalization*: Non-strict $\|\hat{S}(\eta)^{-1}\|_F \le \|P(\eta)^{-1}\|_F$ holds for all $n \le N$ (`frobenius_norm_rlsHatS_inv_le`), strict inequality holds whenever $0 < n$ and $\widehat{\sigma^2} > 0$ (and hence eventually a.s. for $0 < n$, `frobenius_norm_rlsHatS_inv_lt` and `eventually_frobenius_norm_rlsHatS_inv_lt`), and eq. (48) is proved both under eventual membership $\hat{\eta}_N \in \widetilde{\Omega}$ (`tendstoAE_rlsHatS_inv_at_convergent_estimate`) and under the interior hypothesis $\eta^* \in \mathrm{int}(\widetilde{\Omega})$ (`tendstoAE_rlsHatS_inv_at_convergent_estimate_of_mem_interior`) in [`RegularizedLSAsymptotics.lean`](Papers/arxiv_2112_10319/RegularizedLSAsymptotics.lean).

2. **Section IV, Theorem 7 Part 3 (eq. (49))**:
   - *Source text*: Applies a multivariate first-order Lagrange mean-value expansion to the matrix-valued map $\eta \mapsto P(\eta)$ using a single shared intermediate point $\tilde{\eta}_N$ simultaneously across all matrix entries.
   - *Counterexample*: Even for smooth ($C^\infty$) positive-definite diagonal families $P : \mathbb{R}^1 \to \mathbb{R}^{2 \times 2}$, e.g. $P(\eta) = \mathrm{diag}(1 + \eta_0^2, 1 + \eta_0^3)$ on $[0, 1]$, no single point $\tilde{\eta}$ satisfies $P(\eta_1) - P(\eta_0) = (\eta_1 - \eta_0)_0 P'(\tilde{\eta})$ simultaneously in both diagonal entries; `FIRLeastSquares.not_exists_single_point_mvt_diag_posDef` in [`MatrixInequalities.lean`](Papers/arxiv_2112_10319/MatrixInequalities.lean) and `FIRLeastSquares.not_exists_single_point_mvt_rlsHatS_diag_posDef` in [`RegularizedLSAsymptotics.lean`](Papers/arxiv_2112_10319/RegularizedLSAsymptotics.lean) establish this failure for $n = 2 < N = 3$ with $\Phi^\top \Phi \succ 0$ and $Y = 0$.
   - *Repaired formalization*: Formalized in two faithful forms—entrywise Lagrange MVT (`rlsHatS_inv_sub_P_inv_entrywise_mvt` and `eventually_ae_rlsHatS_inv_sub_P_inv_entrywise_mvt`, with a matrix of directional derivatives evaluated at entry-dependent segment points) and Bochner-integral MVT (`rlsHatS_inv_sub_P_inv_integral_mvt` and `eventually_ae_rlsHatS_inv_sub_P_inv_integral_mvt`), together with the exact isotropic scalar case $P(\eta) = \eta I_n$ (`rlsHatS_inv_sub_P_inv_scalar_eq` and `eventually_ae_rlsHatS_inv_sub_P_inv_scalar_eq`) in [`RegularizedLSAsymptotics.lean`](Papers/arxiv_2112_10319/RegularizedLSAsymptotics.lean).

3. **Appendix B, Lemma B.27**:
   - *Source text*: Assumes only the prefix-sum bound $\mathbb{E}[(\sum_{t=1}^N \tilde{s}(t))^2] \le C_s N$, while the proof applies a uniform bound to shifted block sums $\sum_{t = N^2 + 1}^{k_N} \tilde{s}(t)$ and treats the random maximizer $k_N \in [N^2, (N+1)^2]$ as deterministic inside the expectation.
   - *Counterexample*: `FIRLeastSquares.exists_prefix_sum_sq_le_not_tendstoAE_avg_zero` in [`StochasticBounds.lean`](Papers/arxiv_2112_10319/StochasticBounds.lean) constructs zero-mean $L^2$ random variables satisfying $\mathbb{E}[(\sum_{t=1}^N s_t)^2] \le N$ for all $N \ge 1$ whose sample averages $N^{-1} \sum_{t=1}^N s_t$ fail to converge almost surely to $0$.
   - *Repaired formalization*: Formalized under the uniform shifted-block second-moment hypothesis $\mathbb{E}[(\sum_{t=M+1}^{M+N} \tilde{s}(t))^2] \le C_s N$ (`tendstoAE_avg_zero_of_shifted_sum_sq_le` and `tendstoAE_avg_zero_of_shifted_sum_sq_le_int` in [`StochasticBounds.lean`](Papers/arxiv_2112_10319/StochasticBounds.lean)), verified to hold for all applications in `arXiv:2112.10319v2` via the shift-invariant Lemma B.25 bounds (`FilteredNoiseMoments.lean`).

4. **Appendix B, Lemma B.28**:
   - *Source text*: States $\mathbb{E}\|X\|_2^{2+\delta} \le C_{\beta\gamma}$ for $X_i = \beta_i \gamma_i - \mathbb{E}[\beta_i \gamma_i]$ assuming only bounded $(4+\delta)$-th moments of $\beta_i$ and $\gamma_i$ without independence, whereas eq. (B.21) uses $\mathbb{E}|\beta_i \gamma_i|^{2+\delta} \le [\mathbb{E}|\beta_i|^{4+2\delta} \mathbb{E}|\gamma_i|^{4+2\delta}]^{1/2}$.
   - *Counterexample*: For every $\delta > 0$, `FIRLeastSquares.exists_fourth_plus_delta_not_integrable_centered_prod_two_plus_delta` in [`StochasticBounds.lean`](Papers/arxiv_2112_10319/StochasticBounds.lean) exhibits $\beta_1 = \gamma_1 \in L^{4+\delta}$ on $((0,1), \mathrm{Leb})$ whose centered product squared $X_1$ has non-integrable $\|X\|_2^{2+\delta}$.
   - *Repaired formalization*: Formalized with bounded $(4+2\delta)$-th moments for exponent $2+\delta$ (`integral_norm_centered_prod_rpow_two_add_le`), with $(4+\delta)$-th moments for exponent $2+\delta/2$ (`integral_norm_centered_prod_rpow_two_add_half_le`), and with $(2+\delta)$-th moments under pairwise independence (`integral_norm_centered_prod_rpow_two_add_le_of_indep`) in [`StochasticBounds.lean`](Papers/arxiv_2112_10319/StochasticBounds.lean).

5. **Appendix B, Lemma B.9**:
   - *Source text*: Citing Ljung (1999, Lemma 9.A2), asserts $\lim_{N\to\infty} \Pr\{S_N \le z\} = F(z)$ without requiring $z$ to be a continuity point of $F$.
   - *Counterexample*: `FIRLeastSquares.exists_sum_limit_not_tendsto_multivariateCdf_at_discontinuity` in [`AsymptoticLemmas.lean`](Papers/arxiv_2112_10319/AsymptoticLemmas.lean) exhibits deterministic $S_N = 1/N$ with $Z_{M,N} \to 0$ in $L^2$ whose limiting CDF $F(w) = \mathbf{1}_{w \ge 0}$ has $F(0) = 1$ while $\Pr\{S_N \le 0\} = 0$ for all $N \ge 1$.
   - *Repaired formalization*: Formalized with `ContinuousAt F z` (`tendsto_multivariateCdf_sum_of_continuousAt`) and unconditionally in weak-convergence / Gaussian form (`tendstoInDistribution_sum_multivariateGaussian_of_l2_approx`) in [`AsymptoticLemmas.lean`](Papers/arxiv_2112_10319/AsymptoticLemmas.lean).

6. **Section I, Assumption 3**:
   - *Source text*: Reads `"\{u(t)\}_{t=1-n}^{N-1} and \{v(t)\}_{t=1}^N are mutually independent, which means that for i=1-n,...,N-1 and j=1,...,N, u(i) and v(j) are independent"`; the parenthetical clause expresses only pairwise independence of scalars rather than joint independence of the finite vectors.
   - *Counterexample*: For $n = 3$, `FIRLeastSquares.exists_pairwise_indep_not_joint_indep_counterexample` in [`InputNoiseCoupling.lean`](Papers/arxiv_2112_10319/InputNoiseCoupling.lean) constructs processes satisfying Assumptions 1, 2, 4, and 5 and pairwise independence $\mathrm{IndepFun}(u(i), v(j))$ for all $i, j \in \mathbb{Z}$, yet failing joint vector independence and having $\mathbb{E}[u(t-1)u(t-2)v(t)] = 1 \neq 0$.
   - *Repaired formalization*: Assumption 3 is formalized as joint independence of the finite vectors $\{u(t)\}_{t=1-n}^{N-1}$ and $\{v(t)\}_{t=1}^N$ (`IsIndependentFIRInputNoise` in [`FilteredWhiteNoise.lean`](Papers/arxiv_2112_10319/FilteredWhiteNoise.lean)).

7. **Appendix B, Lemma B.18**:
   - *Source text*: Omits the outer expectation $\mathbb{E}[\cdot]$ on the left-hand side of $\lim_{N \to \infty} N [\widehat{\gamma}(\tau) - \gamma(\tau)][\widehat{\gamma}(\tau') - \gamma(\tau')]$ (cf. Shumway & Stoffer (2000), eqs. (A.48)–(A.52)).
   - *Counterexample*: `FIRLeastSquares.exists_unaveraged_sampleAutocovariance_not_tendsto` in [`FIRWitnesses.lean`](Papers/arxiv_2112_10319/FIRWitnesses.lean) constructs an i.i.d. Rademacher white-noise sequence satisfying all hypotheses of Lemma B.18 where the unaveraged random product $N(\widehat{\gamma}(1)-\gamma(1))^2$ fails to converge in probability (and hence fails to converge almost surely) to the Bartlett limit $L = 1$.
   - *Repaired formalization*: Proved with the outer expectation $\mathbb{E}[\cdot]$ (`tendsto_mul_integral_sampleAutocovariance_sub` in [`SampleAutocovariance.lean`](Papers/arxiv_2112_10319/SampleAutocovariance.lean)).

## Source & Attribution

- **Title**: *Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite Impulse Response Model* (printed in `Tutorial_ls_estimator.tex` as *A Tutorial on Asymptotic Properties of Regularized Least Squares Estimator for Finite Impulse Response Model*)
- **Author(s)**: Yue Ju, Tianshi Chen, Biqiang Mu, Lennart Ljung
- **Copyright**: Copyright © 2021 Yue Ju, Tianshi Chen, Biqiang Mu, Lennart Ljung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10319 (`arXiv:2112.10319v2`, 2021-12-19); arXiv math.ST (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Axiom foundation**: All declarations in `Papers.arxiv_2112_10319` are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), verified by `lake exe axioms`.
- **Compiled TeX fidelity**: Every formalizable definition, standing assumption, remark, theorem, and lemma compiled in `Tutorial_ls_estimator.tex` (`arXiv:2112.10319v2`) is formalized in `namespace Papers.arxiv_2112_10319.FIRLeastSquares`, covering:
  - **Section I & III Setup & Assumptions 1–5** (`Section I`, `eqs. (1)–(7)`, Assumptions 1–3; `Section III`, Assumptions 4–5): pre-windowed FIR design matrix $\Phi$ (`firDesignMatrix`, $u(t) = 0$ for $t < 0$) and stationary FIR design matrix $\Phi_{\mathrm{stat}}$ (`stationaryDesignMatrix`), OLS estimator `lsEstimator` and residual variance estimator `lsNoiseVarEstimator`, Toeplitz input covariance $\Sigma$ (`inputCovMatrix`), standing process assumptions (`IsFIRInputProcess`, `IsFIRNoiseProcess`, `IsIndependentFIRInputNoise`, `HasBoundedEighthMoments`, `HasBoundedSixteenthMoments`), and Remark 1 Gaussian moment witnesses.
  - **Section II Theorems 1–3**: building-block a.s. convergence, Kronecker second-moment limit, explicit Bartlett covariance $C_\Gamma$, joint Gaussian CLT, and Gaussian covariance identities (`Theorem 1`, eqs. (9)–(21b)); OLS parameter and noise-variance a.s. consistency and joint asymptotic normality (`Theorem 2`, eqs. (22)–(26)); and all seven $O_p(\cdot)$ boundedness-in-probability rates (`Theorem 3`, eqs. (27)–(33)), for both pre-windowed and stationary designs.
  - **Section III Theorems 4–6**: finite-$N$ uniform polynomial decay rates for $\mathbb{E}\|\Phi^\top V / N\|_2^4 \le \widetilde{M} N^{-2}$, $\mathbb{E}\|\Phi^\top V / N\|_2^8 \le \widetilde{M} N^{-4}$, $\mathbb{E}\|\Phi^\top \Phi / N - \Sigma\|_F^4 \le \widetilde{M} N^{-2}$, $\mathbb{E}|V^\top V / N - \sigma^2|^4 \le \widetilde{M} N^{-2}$, $\mathbb{E}\|\Phi^\top \Phi / N - \Sigma\|_F^8 \le \widetilde{M} N^{-4}$, and $\mathbb{E}|V^\top V / N - \sigma^2|^8 \le \widetilde{M} N^{-4}$, for both design matrices.
  - **Section IV Theorem 7 (Parts 1–4)**: RLS covariance matrix `rlsCovMatrix`, kernel-form estimator `rlsEstimator`, empirical covariance $\hat{S}(\eta) = P(\eta) + \widehat{\sigma^2}(\Phi^\top \Phi)^{-1}$ (`rlsHatS`), positivity and resolvent/derivative formulas (Part 4, eqs. (51)–(53b)), pointwise a.s. limits and $\sqrt{N}$-rates (Part 1, eqs. (43)–(47)), Frobenius-norm bounds and a.s. uniform compact / convergent-hyperparameter convergence (Part 2, eq. (48)), and entrywise, integral, and isotropic mean-value expansions (Part 3, eqs. (49)–(50)), for both design matrices.
  - **Appendix B (Lemmas B.1–B.28)**: matrix norm, log-determinant, and spectral trace bounds (B.1, B.16, B.23); ergodic sample autocovariance (B.2); Markov, Borel–Cantelli, Cauchy–Schwarz, $C_r$, Lyapunov, $M$-dependent CLT, $L^2$-sum limit, tightness/$O_p$, continuous mapping, modes of convergence, Slutsky, Kolmogorov SLLN, squeeze, uniform convergence at a convergent estimate, and convergence-of-moments lemmas (B.3–B.15, B.17, B.19–B.22); Bartlett sample autocovariance formula (B.18); sample SNR limit (B.24); and second-, fourth-, and eighth-moment causal linear-filter bounds and centered product bounds (B.25–B.28).
  - **Joint Intended-Domain Witnesses**: for every model order $n \in \mathbb{N}$ and $\theta_0 \in \mathbb{R}^n$, `exists_rademacher_geometric_fir_asymptotics_witness` and `exists_gaussian_geometric_fir_asymptotics_witness` exhibit genuine probability spaces with geometric impulse response $h(k) = 2^{-k}$ ($\Sigma_{0,1} = 2/3 \neq 0$ for $n \ge 2$) jointly realizing Theorems 1–7.
- **Statement discrepancies**: Seven mathematical discrepancies in the compiled source are documented—with compiling counterexamples and repaired Lean theorems—in `## Formalization Notes`. Commented-out draft passages in `Tutorial_ls_estimator.tex` are excluded from the compiled source scope.

## Canonical Upstream Carriers Used

- Causal linear processes and white noise (`ProbabilityTheory.causalLinearProcess`, `ProbabilityTheory.IsWhiteNoise`) from `PaperLib.Statistics.TimeSeries.ARMAFilter`.
- Multiple OLS objective, Gram matrix, residual, and estimator (`ProbabilityTheory.multipleOlsEstimate`, `ProbabilityTheory.olsObjective`, `ProbabilityTheory.gramMatrix`, `ProbabilityTheory.multipleOlsResidual`) from `PaperLib.Statistics.LinearModel.MultipleOLS`.
- Central limit theorem, multivariate delta method, Slutsky, Polya uniform CDF, and moment-convergence infrastructure from `PaperLib.Probability.CentralLimitTheorem.{LindebergFeller,MatrixSlutsky,MomentConvergence,MultivariateDelta,PolyaSlutsky}`.
- Frobenius norm, matrix measurability, multivariate Gaussian laws, and infinite-product independence from `TauCeti.Analysis.Matrix.{Frobenius,MeasurableSpace}`, `TauCeti.Probability.Distributions.Gaussian.Multivariate`, `TauCeti.Probability.Independence.{DisjointBlocks,InfinitePi}`, and `Mathlib`.

## Module Map

| Module | Summary of Formalized Content |
|:--- |:--- |
| [`Papers.arxiv_2112_10319`](Papers/arxiv_2112_10319/) | Root module publicly exporting all 18 formalization modules |
| [`MatrixInequalities.lean`](Papers/arxiv_2112_10319/MatrixInequalities.lean) | Lemmas B.1, B.16, B.23; deterministic LS/RLS algebra; matrix-inverse derivatives; MVT counterexample |
| [`ConvergenceTools.lean`](Papers/arxiv_2112_10319/ConvergenceTools.lean) | `TendstoAE`, `TendstoInProb`, `IsBigOP`, `multivariateCdf`, `IsMDependentArray`; Lemmas B.3–B.8 |
| [`AsymptoticLemmas.lean`](Papers/arxiv_2112_10319/AsymptoticLemmas.lean) | Lemmas B.8–B.15, B.17, B.19–B.22 and CDF discontinuity counterexample |
| [`StochasticBounds.lean`](Papers/arxiv_2112_10319/StochasticBounds.lean) | Amended Lemmas B.27–B.28 and prefix-only / $(4+\delta)$-moment counterexamples |
| [`FilteredWhiteNoise.lean`](Papers/arxiv_2112_10319/FilteredWhiteNoise.lean) | FIR model setup (`firDesignMatrix`, `stationaryDesignMatrix`), boundary $L^p$ bounds, Assumptions 1–5, Remark 1 |
| [`InputNoiseCoupling.lean`](Papers/arxiv_2112_10319/InputNoiseCoupling.lean) | Global $P \otimes P$ input-noise coupling and Assumption 3 pairwise-vs-joint counterexample |
| [`TruncatedNoiseMoments.lean`](Papers/arxiv_2112_10319/TruncatedNoiseMoments.lean) | Finite-tap functional-digraph even-moment pairing bounds and Fatou helpers |
| [`FilteredNoiseMoments.lean`](Papers/arxiv_2112_10319/FilteredNoiseMoments.lean) | Infinite-horizon causal linear-filter 2nd, 4th, and 8th moment bounds (Lemmas B.25–B.26) |
| [`BartlettCovariance.lean`](Papers/arxiv_2112_10319/BartlettCovariance.lean) | `sampleAutocovariance`, Bartlett series summability, pairwise fourth-moment covariance identity |
| [`SampleAutocovariance.lean`](Papers/arxiv_2112_10319/SampleAutocovariance.lean) | Amended Lemma B.18 Bartlett sample autocovariance covariance limit |
| [`FIRWitnesses.lean`](Papers/arxiv_2112_10319/FIRWitnesses.lean) | Lemma B.18 unaveraged counterexample; non-degenerate Rademacher & Gaussian geometric-filter witnesses |
| [`MomentBoundsAndErgodic.lean`](Papers/arxiv_2112_10319/MomentBoundsAndErgodic.lean) | Lemma B.2 ergodic autocovariance/cross-mean limits; Section III Theorems 4–6 (both designs) |
| [`BuildingBlockAsymptotics.lean`](Papers/arxiv_2112_10319/BuildingBlockAsymptotics.lean) | Theorem 1 a.s. limits, explicit $C_\Gamma$, Kronecker limit; Lemma B.24 sample SNR limit |
| [`BuildingBlockMoments.lean`](Papers/arxiv_2112_10319/BuildingBlockMoments.lean) | Theorem 1 finite-$N$ second-moment/uncorrelatedness identities and product $M$-dependence |
| [`BuildingBlockCLT.lean`](Papers/arxiv_2112_10319/BuildingBlockCLT.lean) | Theorem 1 joint Gaussian CLT (eq. (12)) and limit Gaussian covariance identities (eqs. (13)–(18)) |
| [`LSEstimatorConsistency.lean`](Papers/arxiv_2112_10319/LSEstimatorConsistency.lean) | Section I OLS optimality; Theorem 2 a.s. consistency (eqs. (22)–(24)); Section IV eq. (43) |
| [`RegularizedLSAsymptotics.lean`](Papers/arxiv_2112_10319/RegularizedLSAsymptotics.lean) | Section IV `rlsHatS`, Theorem 7 Parts 1–4, zero-noise and single-point MVT counterexamples |
| [`LSEstimatorAsymptotics.lean`](Papers/arxiv_2112_10319/LSEstimatorAsymptotics.lean) | Theorem 2 eq. (25) joint CLT; Theorem 3 eqs. (27)–(33) $O_p$; joint geometric-filter witnesses |

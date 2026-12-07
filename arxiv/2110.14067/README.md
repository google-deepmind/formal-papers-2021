# Formalization of `arXiv:2110.14067`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Simultaneous statistical inference for second order parameters of time series under weak conditions* by Yunyi Zhang, Efstathios Paparoditis, and Dimitris N. Politis (`arXiv:2110.14067`, 2021 preprint; published in *The Annals of Statistics*, 2024, DOI `https://doi.org/10.1214/24-aos2439`).

## Source & Attribution

- **Title**: *Simultaneous statistical inference for second order parameters of time series under weak conditions*
- **Author(s)**: Yunyi Zhang, Efstathios Paparoditis, Dimitris N. Politis
- **Copyright**: Copyright © 2021–2024 Yunyi Zhang, Efstathios Paparoditis, Dimitris N. Politis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.14067 (`arXiv:2110.14067v2`, 2021 preprint); published version: *The Annals of Statistics*, 2024, DOI: https://doi.org/10.1214/24-aos2439
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source TeX (`Arxiv.tex`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Compiled TeX Source**: `Arxiv.tex` (lines 1–2337, the revised `arXiv:2110.14067` TeX source corresponding to the 2024 *Annals of Statistics* publication; the exact arXiv `vN` revision tag is not recorded in the local source bundle, and the uncompiled draft `NonstationaryAR_Aug_22.tex` is ignored).
- **Coverage**: Every mathematical definition, example (Examples 1–2), algorithm (Algorithm 1), lemma (Lemmas 1, 2(i)–(ii), 3, 4(i)–(iii), and Appendix Lemma A.1), theorem (Theorems 1, 2(i)–(ii), 3, and 4(i)–(iii)), and corollary (Corollary 1) in `Arxiv.tex` is formalized in Lean 4 inside `namespace Papers.arxiv_2110_14067` (with reusable Gaussian tail, Stein/anti-concentration, and comparison infrastructure in `PaperLib/Probability/GaussianTail/`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses. Section 6 (*Numerical Results*, Monte Carlo experiments, Figures 1–2, Table 2) and Section 7 (*Conclusions*) are empirical simulations and expository prose rather than mathematical claims.
- **Joint Intended-Domain Witness**: `Papers.arxiv_2110_14067.joint_secondOrder_inference_ar1Benchmark_witness` verifies that the stationary causal Gaussian AR(1) process `ar1BenchmarkFunctional` ($\rho = 1 / 2$) jointly satisfies all hypotheses and conclusions of Theorems 2(i)–(ii), 3, and 4(i)–(iii).

## Formalization Notes

- **Lemma 2(ii) (Bounded-order $T$-varying causal AR recognition, `isShortRangeDependent_causalAR_of_bddOrder` in `AutoregressiveRecognition.lean`)**: For a fixed-order causal AR($p$) process (`isShortRangeDependent_causalAR`, `isShortRangeDependent_causalAR_whiteNoise`), compactness of the closed unit disc $\{z \in \mathbb{C} : |z| \le 1\}$ guarantees a positive lower bound on $|1 - \sum_{j=1}^p a_j z^j|$, matching `Arxiv.tex` without extra hypotheses. When the order $p_T = O(1)$ and coefficients $a_{T, j}$ vary with $T$, pointwise nonvanishing on $|z| \le 1$ for each $T$ does not prevent roots from approaching the unit circle as $T \to \infty$ (for instance, $a_T = 1 - 1 / (T + 2)$ has no root in $|z| \le 1$ for any fixed $T$, yet approaches the unit root $z = 1$). Accordingly, `isShortRangeDependent_causalAR_of_bddOrder` makes explicit a uniform coefficient bound `ha` ($\exists C_a \ge 0$, eventually $\forall j$, $|a_{T, j}| \le C_a$) and a uniform closed-unit-disc root floor `hroot_unif` ($\exists c_0 > 0$, eventually $c_0 \le \|1 - \sum_{j=1}^{p_T} a_{T, j} z^j\|$ on $\|z\| \le 1$) so the MA($\infty$) coefficients decay uniformly in $T$.
- **Lemma 3 (Inline $o_p(1)$ corollary, `tendsto_covEstRate_zero` and `lagWindowCovMatrix_sub_normalizedSumCovMatrix_isLittleOProb` in `CovarianceEstimation.lean`)**: While the main convergence rate of Lemma 3 (Eq. (15), `lagWindowCovMatrix_sub_normalizedSumCovMatrix_isBigOProb`) holds for all $\mathcal{B} \ge 0$, the inline remark immediately following Lemma 3 (`Arxiv.tex`, lines 439–442) sets $k_T = T^{4\alpha\mathcal{B}}$ to deduce $o_p(1)$ consistency when $\alpha > 9 / 4$. At the boundary $\mathcal{B} = 0$, this formula yields $k_T = 1$, which does not diverge to $\infty$ and leaves `kernelBiasRate α 1 = 1` non-vanishing. The Lean formalization adds the guard `hℬ : 0 < ℬ` in `tendsto_covEstRate_zero` and `lagWindowCovMatrix_sub_normalizedSumCovMatrix_isLittleOProb` (for $\mathcal{B} = 0$, any growing bandwidth $k_T \to \infty$ with $k_T = o(T^{1/2 - 8\alpha_{p_1}/m})$ still yields $o_p(1)$ directly from the main rate of Lemma 3).
- **Theorem 2 (`simultaneous_autocov_gaussian_approx` and `simultaneous_autocorr_gaussian_approx` in `SimultaneousInference.lean`)**: Section 3's standing assumption that $\{X_i\}$ is weakly stationary with $\mathbf{E}X_i = 0$ is made explicit via the hypothesis `hstat`. In addition, the limiting covariance entry in Theorem 2(i) (`Arxiv.tex`, line 487) has a minor typographical index slip ($j$ printed in place of $j_1, j_2$); the formalization uses the intended $(j_1, j_2)$ cross-covariance $T^{-1}\sum_{i_1=1}^T \sum_{i_2=1}^T \mathbf{E}[(X_{i_1}X_{i_1 - j_1} - \sigma_{j_1})(X_{i_2}X_{i_2 - j_2} - \sigma_{j_2})]$.
- **Corollary 1 (`isARCoeffs_of_arProcess` and `eq_inv_mulVec_of_arProcess_of_posDef` in `YuleWalker.lean`)**: Two omissions in Corollary 1 (`Arxiv.tex`, lines 605–614) are repaired in the formalization. First, the assumption that $X_i$ satisfies the AR($p$) recursion of Eq. (22) was commented out in `Arxiv.tex` (`%In addition suppose $X_i$ satisfies eq. \eqref{eq.def_AR}.`); Lean restores this hypothesis as `har`. Second, requiring only white-noise innovations $\varepsilon_i \sim \text{WN}(0, \sigma^2)$ in Eq. (22) without orthogonality to past observations does not force the Yule–Walker equations to hold (for instance, rewriting a stationary mean-zero AR(1) process with parameter $1 / 2$ as $X_i = 2 X_{i - 1} + \varepsilon_i$ produces genuine white noise $\varepsilon_i$ for which $a = (2)$ fails `IsARCoeffs` because $\mathbf{E}[\varepsilon_i X_{i - 1}] \neq 0$). Lean therefore makes explicit innovation–past orthogonality `horth : ∀ (i : ℤ) (k : Fin p), ∫ ω, ε i ω * X (i - (k.1 + 1 : ℤ)) ω ∂P = 0` together with `hε_lp : ∀ i : ℤ, MemLp (ε i) 2 P`.

## Claim-to-Lean Map

| Source item (`Arxiv.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Notation ($O_p$, $o_p$, $L^m$ norm, lines 186–189) | `IsBigOProb`, `IsLittleOProb`, `eLpNorm_sup'_abs_le` | `OrderInProbability` |
| Example 1 (lines 94–133, 947–955) | `example1LinearNoise`, `example1NonlinearNoise`, `example1NonstationaryNoise`, `isWhiteNoise_example1*`, `integral_ar1_mul_eq` | `AutoregressiveRecognition` |
| Causal process & Example 2 (Eqs. (2)–(3), lines 200–235) | `causalProcess`, `locallyStationaryFunctional`, `coupledCausalProcess`, `physDepCoeff`, `supPhysDepCoeff` | `PhysicalDependence` |
| Definition 1 & Remark 2 (Eq. (5), lines 236–252) | `IsMediumRangeDependent`, `IsShortRangeDependent`, `IsShortRangeDependentScalar` | `MediumRangeDependence` |
| Covariance decay (Eq. (6), lines 264–272) | `abs_integral_mul_causalProcess_le`, `mediumRangeDependent_cov_decay` | `PhysicalDependence`, `MediumRangeDependence` |
| Lemma 1 (Eqs. (7)–(8), lines 278–295) | `mediumRangeDependent_linearComb_bound`, `mediumRangeDependent_linearComb_condExp_bound`, `shortRangeDependent_linearComb_*` | `MediumRangeDependence` |
| Lemma 2(i) (lines 305–312) | `quadraticCombFunctional`, `isMediumRangeDependent_quadraticLinearComb`, `isShortRangeDependent_quadraticLinearComb_of_bdd` | `MediumRangeDependence` |
| Lemma 2(ii) (Eq. (9), lines 314–319) | `arCharPoly`, `isShortRangeDependent_causalAR`, `isShortRangeDependent_causalAR_of_bddOrder`, `isShortRangeDependent_causalAR_whiteNoise` | `AutoregressiveRecognition` |
| Exponent conditions (Eq. (12), Remark 4, lines 344–378) | `GaussianApproxExponentCond`, `gaussianApproxExponentCond_example`, `gaussianApproxExponentCond_zero_*`, `normalizedSumCovMatrix` | `ExponentConditions` |
| Theorem 1 (Eqs. (10)–(13), lines 333–363) | `gaussian_approx_of_isMediumRangeDependent`, `gaussian_approx_quadraticLinearComb`, `gaussian_approx_quadraticLinearComb_hasLaw` | `GaussianApproximation` |
| Definition 2 & Remark 5 (Eq. (14), lines 395–416) | `IsLagWindowKernel`, `kernelMatrix`, `IsLagWindowKernel.posSemidef_kernelMatrix`, `isLagWindowKernel_gaussian`, `kernelBiasRate` | `LagWindowKernel` |
| Lemma 3 (Eq. (15) & inline corollary, lines 418–442) | `lagWindowCovMatrix`, `lagWindowCovMatrix_sub_normalizedSumCovMatrix_isBigOProb`, `lagWindowCovMatrix_sub_normalizedSumCovMatrix_isLittleOProb` | `CovarianceEstimation` |
| Theorem 2(i)–(ii) (Eqs. (17)–(21), lines 459–510) | `simultaneous_autocov_gaussian_approx`, `simultaneous_autocov_gaussian_approx_hasLaw`, `simultaneous_autocorr_gaussian_approx`, `simultaneous_autocorr_gaussian_approx_hasLaw` | `SimultaneousInference` |
| Definition 3 & Corollary 1 (Eqs. (22)–(26), lines 586–614) | `IsARCoeffs`, `isARCoeffs_iff_mse_minimizer`, `existsUnique_isARCoeffs_of_posDef`, `isARCoeffs_of_arProcess` | `YuleWalker` |
| Theorem 3 (Eqs. (27)–(29), lines 683–701) | `simultaneous_ar_gaussian_approx`, `simultaneous_ar_gaussian_approx_hasLaw` | `SimultaneousInference` |
| Lemma 4(i)–(ii) (Eqs. (30)–(32), lines 722–755) | `consistentVariance_autocov`, `consistentVariance_autocorr` | `ConsistentVarianceAutocov` |
| Lemma 4(iii) (Eqs. (33)–(34), lines 759–778) | `consistentVariance_ar` | `ConsistentVariance` |
| Algorithm 1 & tests (Eqs. (35)–(43), lines 786–867) | `secondOrderResidual`, `bootstrapMultiplierMeasure`, `bootSampleAutocovLag`, `bootSampleAutocorrLag`, `bootSampleARCoeffs`, `bootAutocovRoot`, `bootAutocorrRoot`, `bootARCoeffsRoot`, `sampleQuantile`, `in*ConfBand`, `reject*Null` | `BootstrapProcedure` |
| Theorem 4(i) (Eq. (45), lines 884–897) | `bootAutocovRoot_kolmogorov_isBigOProb`, `bootAutocovRoot_kolmogorov_isBigOProb_hasLaw` | `WildBootstrapAutocov` |
| Theorem 4(ii) (Eq. (46), lines 901–906) | `bootAutocorrRoot_kolmogorov_isLittleOProb`, `bootAutocorrRoot_kolmogorov_isLittleOProb_hasLaw` | `WildBootstrapAutocorr` |
| Theorem 4(iii) (Eq. (47), lines 910–915) | `bootARCoeffsRoot_kolmogorov_isLittleOProb`, `bootARCoeffsRoot_kolmogorov_isLittleOProb_hasLaw`, `joint_secondOrder_inference_ar1Benchmark_witness` | `WildBootstrap` |
| Appendix smooth maximum & Lemma A.1 (Eqs. (A.1)–(A.5), lines 1094–1228) | `smoothMax`, `smoothAbsMax`, `smoothMaxTest`, `exists_sSup_gaussian_max_abs_antiConcentration`, `exists_sSup_gaussian_max_abs_comparison` | `PaperLib/Probability/GaussianTail/{SmoothMax,MaxAntiConcentration,MaxComparison}` |

## Module Structure

### Supporting `PaperLib/` Modules

- `PaperLib/Probability/GaussianTail/SmoothMax.lean`: $C^3$ smooth maximum $F_\tau$, smooth absolute maximum $G_\tau$, quartic bump $g_{\psi, z}$, composite test $h_{\tau, \psi, z}$, coordinate partial-derivative $\ell^1$ bounds, and Taylor remainder bounds.
- `PaperLib/Probability/GaussianTail/MaxAntiConcentration.lean`: multivariate Gaussian Stein integration-by-parts identity, Slepian–Stein $C^2$ interpolation inequality, global Mills-ratio upper bound, and Chernozhukov–Chetverikov–Kato anti-concentration inequalities for maxima.
- `PaperLib/Probability/GaussianTail/MaxComparison.lean`: smooth-maximum Kolmogorov reduction and $O(\Delta^{1/6})$ Gaussian maximum comparison bounds with `Fin 2` witnesses.

### `Papers/arxiv_2110_14067/` Modules

- `Papers/arxiv_2110_14067.lean`: package root exporting all 21 paper modules.
- `OrderInProbability.lean`: stochastic order calculus (`IsBigOProb`, `IsLittleOProb`) and finite-maximum $L^p$ bounds.
- `LagWindowKernel.lean`: lag-window kernel class, positive semidefinite Toeplitz kernel matrices, Gaussian kernel witness, and three-regime bias rates.
- `YuleWalker.lean`: sample autocovariances/autocorrelations, Yule–Walker AR($p$) coefficients, Moore–Penrose pseudoinverse, and Toeplitz perturbation bounds.
- `PhysicalDependence.lean`: finite-lag filtrations, physical dependence coefficients, locally stationary functionals, and non-asymptotic Burkholder–Davis–Gundy bounds.
- `MediumRangeDependence.lean`: medium-range and short-range dependence, linear-combination moment bounds (Lemma 1), and quadratic linear-combination recognition (Lemma 2(i)).
- `AutoregressiveRecognition.lean`: causal AR($p$) recognition (Lemma 2(ii)) and Example 1 white-noise benchmarks.
- `ExponentConditions.lean`: block-scale exponent system `GaussianApproxExponentCond` and normalized partial-sum covariance matrices.
- `CovarianceEstimation.lean`: lag-window covariance estimator matrix and uniform max-entry convergence rates (Lemma 3).
- `SampleDeviation.lean`: sample autocovariance, autocorrelation, and Yule–Walker linearization deviation rates.
- `BootstrapProcedure.lean`: Algorithm 1 residual/multiplier definitions, measurability, conditional expectation bridge, and exact multiplier laws.
- `GaussianApproximation.lean`: Slutsky perturbation and high-dimensional Gaussian approximation for quadratic linear combinations (Theorem 1).
- `PluginVarianceEstimators.lean`: plug-in empirical influence sequences, lag-window variance estimators, and Borel measurability.
- `LagWindowPluginRate.lean`: shared probability-rate algebra, lag-window boundary bounds, and unified plug-in rate lemmas.
- `ConsistentVarianceAutocov.lean`: uniform consistency rates for sample autocovariance and autocorrelation lag-window covariance estimators (Lemma 4(i)–(ii)).
- `ConsistentVariance.lean`: uniform consistency rate for AR($p$) lag-window covariance estimation (Lemma 4(iii)).
- `InfluenceProcesses.lean`: population influence processes and stationary causal Gaussian AR(1) benchmark (`ar1BenchmarkFunctional`).
- `SimultaneousInference.lean`: simultaneous Gaussian approximations for autocovariances, autocorrelations, and AR($p$) coefficients (Theorems 2(i)–(ii) and 3).
- `BootstrapComparison.lean`: conditional Gaussian comparison rates and MRD diagonal covariance growth bounds.
- `WildBootstrapAutocov.lean`: conditional $L^{m/4}$ residual-sum tail bounds and wild bootstrap consistency for autocovariances (Theorem 4(i)).
- `WildBootstrapAutocorr.lean`: wild bootstrap consistency for simultaneous autocorrelations (Theorem 4(ii)).
- `WildBootstrap.lean`: wild bootstrap consistency for Yule–Walker AR($p$) coefficients (Theorem 4(iii)) and joint AR(1) benchmark witness.
- `formalization.yaml`: machine-readable formalization provenance and axiom metadata (`v0.4`).

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via `lake build Papers_arxiv_2110_14067` (with `warningAsError = true` and Mathlib standard linters enabled), module-system checks, and kernel axiom checks.

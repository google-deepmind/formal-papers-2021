# Formalization of Hörmann, Kuenzer, and Rice (`arXiv:2105.01412v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Estimating the conditional distribution in functional regression problems*
- **Author(s)**: Siegfried Hörmann, Thomas Kuenzer, Gregory Rice
- **Copyright**: Copyright © 2021 Siegfried Hörmann, Thomas Kuenzer, Gregory Rice (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01412 (`arXiv:2105.01412v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical assumptions, definitions, propositions, theorems,
corollaries, examples, and remarks in Sections 1–4, Section 6, and Appendix A of
`ConditionalDistribution.tex` (`arXiv:2105.01412v1`, 2021-05-04).

Numerical simulation experiments and empirical data illustrations in Section 5
(`s:realdata:sim`) and Appendix B (`s:additionalsim`) are outside the scope of deductive
formalization. Five verified mathematical discrepancies in the source text are documented in
[Formalization Notes](#formalization-notes) together with compiling counterexamples and repaired formulations.

## Module Map

Root export: [`Papers/arxiv_2105_01412.lean`](Papers/arxiv_2105_01412/) (`Papers.arxiv_2105_01412`).

| Module | Mathematical Content |
| :--- | :--- |
| [`Model.lean`](Papers/arxiv_2105_01412/Model.lean) | Functional regression model (`RegressionModel`), causal error independence (`IsErrorIndep`), conditional probability (`condProb`), residual bootstrap `hatPB` (`boot`), conditional Gaussian laws `hatPGaussHilbert` / `hatPGaussC` (`Gauss`), and consistency assumptions (`PredictionConsistency`, `HilbertGaussConsistency`, `ContinuousGaussConsistency`) |
| [`BootstrapConsistency.lean`](Papers/arxiv_2105_01412/BootstrapConsistency.lean) | Oracle ergodic convergence (`tendsto_ae_empirical_condProb`), modified continuous mapping (`tendstoInMeasure_comp_sub_of_identDistrib`), and consistency of `boot` (`tendstoInMeasure_hatPB`) |
| [`GaussianNoiseConvergence.lean`](Papers/arxiv_2105_01412/GaussianNoiseConvergence.lean) | Residual covariance convergence in nuclear and sup norms and conditional Gaussian noise weak convergence (`tendstoInMeasure_gaussNoiseLawHilbert`, `tendstoInMeasure_gaussNoiseLawC`) |
| [`GaussianConsistency.lean`](Papers/arxiv_2105_01412/GaussianConsistency.lean) | Conditional Slutsky lemma (`tendstoInMeasure_conditionalSlutsky`), consistency of `Gauss` (`tendstoInMeasure_hatPGaussHilbert`, `tendstoInMeasure_hatPGaussC`), and pointwise/uniform prediction sets (`pointPredSet`, `unifPredSet`) |
| [`UniformQuantile.lean`](Papers/arxiv_2105_01412/UniformQuantile.lean) | Uniform convergence over monotone and antitone set families on `[a, b] ⊆ ℝ` and extended-real `[a, b] ⊆ EReal` (`p:uniformconv`), plus specializations to `hatPB`, `hatPGaussHilbert`, and `hatPGaussC` |
| [`ConditionalQuantile.lean`](Papers/arxiv_2105_01412/ConditionalQuantile.lean) | Conditional level-inversion estimators `xiP`/`hatXiP` and `xiPEReal`/`hatXiPEReal`, right-continuity, and Corollary `cor:unif` Parts (i) and (ii) on compact `[a, b] ⊆ ℝ` and extended-real `[a, b] ⊆ EReal` |
| [`ScalarQuantile.lean`](Papers/arxiv_2105_01412/ScalarQuantile.lean) | Scalar-on-function conditional quantile estimation `q_p(T(Y) | X)` on both compact intervals `[a, b] ⊆ ℝ` (`condQuantile`) and the full real line `ℝ` (`condQuantileReal`) for `p ∈ (0, 1)` |
| [`OperatorEstimator.lean`](Papers/arxiv_2105_01412/OperatorEstimator.lean) | Empirical covariance operators (`hatCovX`, `hatCovYX`, `hatCovEpsX`), spectral truncation `truncationParam`, PVE truncation `pveTruncation`, single-truncated FPCA estimator `hatRho`, `HilbertSetting`, and integral-kernel Hölder remark (`kernelIntegralOp_holder_remark`) |
| [`HilbertOperatorConsistency.lean`](Papers/arxiv_2105_01412/HilbertOperatorConsistency.lean) | Population covariance rates, sample-filtration joint measurability via Bernstein functional calculus (`sampleEstimator_hatRho`), and Hilbert-space FPCA consistency (`predictionConsistency_hatRho_hilbert`, `hilbertGaussConsistency_hatRho`) |
| [`ContinuousOperatorEstimator.lean`](Papers/arxiv_2105_01412/ContinuousOperatorEstimator.lean) | Continuous-path Hölder regularity (`ContinuousSetting`), discretized supremum cross-covariance rate (`integral_sup_norm_empEpsX_le`), and `C[0, 1]` prediction consistency (`predictionConsistency_hatRho_continuous`) |
| [`ContinuousOperatorGauss.lean`](Papers/arxiv_2105_01412/ContinuousOperatorGauss.lean) | Uniform covariance-kernel error convergence and empirical Bessel Hölder bound (`continuousGaussConsistency_hatRho`) |
| [`ContinuitySets.lean`](Papers/arxiv_2105_01412/ContinuitySets.lean) | Level, contrast, extremal, excursion, and boundary sets, topological boundary characterizations, and level-set continuity criteria (`tendsto_measureReal_gt_of_tendsto_of_null`, `measure_frontier_levelSet_eq_zero`, `measure_frontier_levelSet_zero_eq_zero`) |
| [`GaussianPathBounds.lean`](Papers/arxiv_2105_01412/GaussianPathBounds.lean) | Pathwise calculus, multivariate Gaussian box bounds, and Bulinskaya close-zeros estimate |
| [`GaussianCrossingGrid.lean`](Papers/arxiv_2105_01412/GaussianCrossingGrid.lean) | Sign-partition linear constraints and `O(n^{k-1})` crossing-grid counting |
| [`GaussianCrossings.lean`](Papers/arxiv_2105_01412/GaussianCrossings.lean) | All three parts of the smooth Gaussian boundary criterion (`measure_volume_eq_alpha_eq_zero`, `measure_volume_gt_alpha_eq_z_eq_zero`, `measure_supVal_eq_alpha_eq_zero`) and level-set boundary corollaries |
| [`Errata.lean`](Papers/arxiv_2105_01412/Errata.lean) | Compiling counterexamples for all five verified mathematical discrepancies in the source text |
| [`Witnesses.lean`](Papers/arxiv_2105_01412/Witnesses.lean) | Joint non-degenerate end-to-end consistency witnesses on `ℓ²(ℕ, ℝ)` and `C(unitInterval, ℝ)` |

## Supporting Reusable Modules (`PaperLib`)

General background theory developed independently of the paper lives in:

- `PaperLib.Analysis.Spectral.PositiveSpectralGap` — ordered positive compact spectral decomposition, Weyl eigenvalue perturbation, and Davis–Kahan eigenspace gap stability.
- `PaperLib.Probability.FunctionalLimit.HilbertTightness` — Suquet tightness characterization in separable Hilbert spaces (including the incomplete orthonormal system counterexample), Prokhorov–Bosq weak convergence criterion, and trace-norm empirical covariance LLN.
- `PaperLib.Statistics.TimeSeries.MApproximability` — causal functional processes, `Lᵖ`-`m`-approximability (Hörmann–Kokoszka 2010), ergodicity of bilateral Bernoulli shifts, covariance convergence rates, and a maximal ergodic square-root bound.

## Formalization Notes

This document records verified mathematical statement discrepancies in the compiled source
`ConditionalDistribution.tex` (`arXiv:2105.01412v1`, 2021-05-04),
together with compiling counterexamples (under all standing assumptions of the paper) and the
corresponding repaired statements used in the Lean 4 formalization.

### 1. Strict Inequalities on the Diagonal `t = s` in `C[0, 1]` Hölder Conditions

- **Source location**: `ConditionalDistribution.tex` Assumption `a:consist2C`(b) (L283),
  Assumption `a:continuoussetting`(a) / `\eqref{e:holdercondition}` (L453), and the
  Integral-Kernel Remark (L480).
- **Discrepancy**: Each display writes strict `<` (`V_n^2(t, s) < M_V^2 |t - s|^{2\alpha}`,
  `|\varepsilon_k(t) - \varepsilon_k(s)| < M_k |t - s|^\alpha`, and
  `|\rho(t, u) - \rho(s, u)| < a(u) |t - s|^\alpha`) while quantifying over all
  `t, s \in [0, 1]`. At `t = s`, both sides equal `0`, making `0 < 0` false for every process and
  kernel.
- **Counterexamples**: [`erratum_strict_varDiffHatGammaC_false`](Papers/arxiv_2105_01412/Errata.lean),
  [`erratum_strict_holder_error_false`](Papers/arxiv_2105_01412/Errata.lean), and
  [`erratum_strict_holder_kernel_false`](Papers/arxiv_2105_01412/Errata.lean).
- **Formalized repair**: Replaced strict `<` with non-strict `≤` in
  `ContinuousGaussConsistency` (`Model.lean`), `ContinuousErrorHolder`
  (`ContinuousOperatorEstimator.lean`), and `kernelIntegralOp_holder_remark` (`OperatorEstimator.lean`).

### 2. Incomplete Orthonormal Systems in the Hilbert Tightness Criterion (`l:tightness`)

- **Source location**: `ConditionalDistribution.tex` Appendix A, Lemma `l:tightness` (L1280–1293,
  proof L1347–1356 and `\eqref{e:tightnessb}`).
- **Discrepancy**: Lemma `l:tightness` assumes `(v_l)_{l \ge 1}` is merely an *orthonormal
  system* in a separable Hilbert space `H`, omitting completeness (total orthonormal basis). Without
  completeness:
  1. **Necessity (`tight ⇒ (b)`) fails literally**: projections onto an incomplete orthonormal
     system do not recover all mass in `H`, so a tight sequence concentrated in `(span(v_l))^\perp`
     violates condition (b) for `ε = 1/2`.
  2. **Sufficiency fails under the Parseval tail substitution `\eqref{e:tightnessb}` (L1350–1354)**:
     the proof rewrites the residual tail `‖x - \Pi_k x‖^2` as the Parseval series
     `\sum_{l=k+1}^\infty \langle v_l, x \rangle^2` (`\eqref{e:tightnessb}`). Without
     completeness, `\eqref{e:tightnessb}` and bounded norm do not control the orthogonal
     complement and therefore do not imply tightness.
- **Counterexamples**: [`erratum_tightness_necessity_incomplete_ons`](Papers/arxiv_2105_01412/Errata.lean) (taking
  `H = ℓ²(ℕ, ℝ)`, `v_l = e_{l+1}`, and the tight constant family `μ_n = δ_{e_0}`, for which
  `‖x - \Pi_k x‖ = 1 > 1/2` identically) and [`erratum_tightness_incomplete_ons`](Papers/arxiv_2105_01412/Errata.lean)
  (via `MeasureTheory.exists_incomplete_orthonormal_not_isTightMeasureSet_l2Nat` in
  `PaperLib.Probability.FunctionalLimit.HilbertTightness`, taking `v_l = e_{2l+1}` and
  `μ_n = δ_{e_{2n}}`, which satisfies literal projection tightness (a), uniform boundedness
  `‖x‖ \le 2`, and the Parseval tail condition `\eqref{e:tightnessb}`, yet `{μ_n}` is not tight).
- **Formalized repair**: Added completeness (`b : HilbertBasis ℕ ℝ H`) in
  `isTightMeasureSet_hilbert_iff_nat` (`HilbertTightness.lean`).

### 3. Missing Endpoint Crossing Hypotheses in Conditional Quantile Consistency (`cor:unif`)

- **Source location**: `ConditionalDistribution.tex` Section 2.1, Corollary `cor:unif` (L380–385).
- **Discrepancy**: On a bounded interval `[a, b] \subset \mathbb{R}`, Corollary `cor:unif` asserts
  `P(Y \in A_{\hat\xi_p(X)} \mid X) \to^P p` (and `\hat\xi_p(X) \to^P \xi_p(X)` when strictly
  increasing) under Proposition `p:uniformconv` for `p \in (0, 1)`, without requiring that `p` lies
  strictly between the endpoint conditional probabilities `P(Y \in A_a \mid X) < p < P(Y \in A_b \mid X)`.
  When `W(b) < p`, `\{ \xi \in [a, b] : \hat P_n(\xi) \ge p \}` is empty; when `W(a) > p`,
  `\hat\xi_p(X) = a` identically, yielding `P(Y \in A_{\hat\xi_p(X)} \mid X) = W(a) \ne p`.
- **Counterexamples**: [`erratum_cor_unif_missing_upper_crossing`](Papers/arxiv_2105_01412/Errata.lean)
  (`W(\xi) = \hat P_n(\xi) = \xi / 2` on `[0, 1]` with `p = 3 / 4 > 1 / 2 = W(1)`) and
  [`erratum_cor_unif_missing_lower_crossing`](Papers/arxiv_2105_01412/Errata.lean)
  (`W(\xi) = \hat P_n(\xi) = 3 / 4 + \xi / 4` on `[0, 1]` with `p = 1 / 2 < 3 / 4 = W(0)`,
  where `\{ \xi \in [0, 1] : 1 / 2 \le 3 / 4 + \xi / 4 \} = [0, 1]` is nonempty with infimum `0`
  and `W(0) = 3 / 4 \ne 1 / 2`).
- **Formalized repair**: Added `∀ᵐ ω ∂P, condProb ... (A a) ... < p ∧ p < condProb ... (A b) ...`
  in `tendstoInMeasure_eval_hatXiP`, `tendstoInMeasure_hatXiP`, and their process and `boot`/`Gauss`
  specializations in `ConditionalQuantile.lean` and compact `[a, b]` scalar quantile theorems in
  `ScalarQuantile.lean` (while showing that on `[-\infty, +\infty]`, i.e. `[⊥, ⊤] ⊆ EReal`, the
  endpoint crossing `0 < p < 1` holds automatically without extra hypotheses).

### 4. Boundary Formulas for Contrast Sets and Boundary Sets `B_{\alpha,\beta}` (`s:partialA`)

- **Source location**: `ConditionalDistribution.tex` Section 4 (L587–592).
- **Discrepancies**:
  1. For contrast sets `A = \{y \in H_2 : \langle y, \gamma \rangle > c\}`, the text states
     `\partial A = \{y \in H_2 : \langle y, \gamma \rangle = c\}` without assuming `\gamma \ne 0`.
     At `\gamma = 0` and `c = 0`, `A = \emptyset` has `\partial A = \emptyset \ne H_2`.
  2. For boundary sets `B_{\alpha,\beta} = \{y \in C[0, 1] : y([0, 1]) \subseteq [\alpha, \beta]\}`,
     the text writes `\partial B_{\alpha,\beta} = \{y \in C[0, 1] : \sup_t y(t) = \beta \lor \inf_t y(t) = \alpha\}`,
     omitting the membership requirement `y \in B_{\alpha,\beta}` (and `\alpha \le \beta`).
- **Counterexamples**: [`erratum_contrastSet_zero_ne`](Papers/arxiv_2105_01412/Errata.lean),
  [`erratum_contrastSetC_zero_ne`](Papers/arxiv_2105_01412/Errata.lean), and
  [`erratum_boundarySet_frontier_ne`](Papers/arxiv_2105_01412/Errata.lean) (using `y(t) = 2t` on `[0, 1]` for
  `B_{0,1}`, where `\inf_t y(t) = 0` yet `y(1) = 2 > 1` so `y \notin B_{0,1} = \overline{B_{0,1}}`).
- **Formalized repair**: Added `γ ≠ 0` in `frontier_contrastSet` / `frontier_contrastSetC` and
  `y ∈ boundarySet α β` plus `α ≤ β` in `frontier_boundarySet` (`ContinuitySets.lean`).

### 5. Pairwise vs. Joint Causal Error Independence in Assumption `a:errorind`

- **Source location**: `ConditionalDistribution.tex` Assumption `a:errorind` (L153–154) and
  Section 3 proofs (`p:main1`, `p:main2`, `p:mainc1`, `p:mainc2`, L1068–1075, L1197–1205,
  L1217–1222).
- **Discrepancy**: Assumption `a:errorind` literally writes that `E \varepsilon_k = 0` and
  `\varepsilon_k` is independent from `(X_j)_{j \le k}`. Even together with `(\varepsilon_k)` i.i.d.
  and `(X_k)` stationary `L^4`-`m`-approximable, individual-index independence
  `\varepsilon_k \perp (X_j)_{j \in \mathbb{Z}}` does not force cross-products
  `E[\langle \varepsilon_k, \varepsilon_l \rangle \langle X_k, X_l \rangle]` to vanish for
  `k \ne l`, as required in the Hilbert and `C[0, 1]` cross-covariance convergence arguments.
- **Counterexample**: [`erratum_errorind_literal_insufficient`](Papers/arxiv_2105_01412/Errata.lean) constructs
  a valid `RegressionModel` on `H_1 = H_2 = ℝ` with `\varrho = 0`, i.i.d. Rademacher covariates
  `(X_k)`, an independent fair sign `S \in \{\pm 1\}`, and `\varepsilon_k = S X_k`: each
  `\varepsilon_k` has mean zero and is independent of the entire covariate sequence
  `(X_j)_{j \in \mathbb{Z}}`, yet `‖\hat\varrho_n(X^*) - \varrho(X^*)‖ = 1` for every `n \ge 1`
  and `m_n \ge 1`, refuting `OutOfSampleConsistent` (`p:main1`).
- **Formalized repair**: Formalized causal filtration independence `IsErrorIndep` in `Model.lean`
  (requiring `\varepsilon_k` to be independent of the joint past `((X_j)_{j \le k}, (\varepsilon_i)_{i < k})`),
  matching the cross-moment vanishing step in the proofs.

### Additional Proof-Step Notes

- In Section 3 (`ContinuousOperatorGauss.lean`, `varDiffHatGammaC_hatRho_le` / `L1545–1560`), the
  source proof bounds the third residual-increment term via `m_n ‖n⁻¹ ∑ (ε_i(t) - ε_i(s)) X_i‖^2`
  to obtain `O(m_n / n) |t - s|^{2\alpha}` in expectation; the formalization instead proves the
  pointwise empirical Bessel inequality `n⁻¹ ∑_k ⟪C_X^\dagger v, X_k⟫^2 ≤ n⁻¹ ∑_k (ε_k(t) - ε_k(s))^2`
  (where `v = n⁻¹ ∑_i (ε_i(t) - ε_i(s)) X_i`), directly yielding a uniformly `L^1`-bounded
  Hölder envelope `M_V` with full exponent `2\alpha` and no `m_n` factor.
- In Appendix A (`GaussianCrossings.lean` / `GaussianCrossingGrid.lean`, `L1632`), the minimal
  spacing between grid approximations `z_i(n)` within `2/n` of points separated by at least
  `\ell_\varepsilon` is bounded below by `\ell_\varepsilon - 4/n` (rather than
  `\ell_\varepsilon + 2/n`), which suffices once `n > 8 / \ell_\varepsilon`.

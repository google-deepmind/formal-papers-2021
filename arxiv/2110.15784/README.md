# Convergence of Uncertainty Sampling for Active Learning (`arXiv:2110.15784v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies observed in the compiled TeX source of Anant Raj and Francis Bach, *Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`, files `main_arxiv.tex` and `appendix.tex`). Each item below is backed by a compiling counterexample under all standing paper assumptions on genuine `EuclideanSpace ℝ (Fin 2)` / `MultiClassWeight 3 (EuclideanSpace ℝ (Fin 2))` and `MeasureTheory.Measure.infinitePi` (`streamMeasure`) probability spaces, together with the sharp amended formulation proved in this formalization.

---

### 1. Non-Strict Top-Class Surrogate Inequality in Section 2.2 (`main_arxiv.tex` L259–263)

- **Compiled statement**: In `main_arxiv.tex` (Section 2.2, L259–263), the multi-class misclassification probability bounds are written as
  $$\mathbb{P}\!\left(\theta^\top \phi(x, y) - \theta^\top \phi(x, z^\star) \le 0\right) \le \mathbb{E}[\hat{\ell}(x, y, \theta)] \quad\text{and}\quad \le \mathbb{E}[\hat{\ell}(x, y, \theta)^2]$$
  with $z^\star = \arg\max_{z \in \mathcal{Y}} \theta^\top \phi(x, z)$.
- **Note**: Whenever $y = z^\star$, $\theta^\top \phi(x, y) - \theta^\top \phi(x, z^\star) = 0 \le 0$ holds automatically, whereas the Crammer–Singer hinge loss $\hat{\ell}(x, y, \theta)$ vanishes whenever the runner-up margin is at least $1$. Thus $\mathbb{P}(\le 0) = 1$ can exceed $\mathbb{E}[\hat{\ell}] = \mathbb{E}[\hat{\ell}^2] = 0$.
- **Compiling counterexample**: `erratum_sec2_2_non_strict_top_class_counterexample` ([BinaryAndCoreErrata.lean](Papers/arxiv_2110_15784/BinaryAndCoreErrata.lean)) constructs $k = 3$, $\theta = [2 e_0; 0; 0]$, deterministic $(x, y) = (e_0, 0)$ with $\mathbb{P}(\theta_y^\top x - \theta_{z^\star}^\top x \le 0) = 1$ and $\mathbb{E}[\hat{\ell}] = \mathbb{E}[\hat{\ell}^2] = 0$.
- **Formalization**: Replace $\le 0$ by strict $< 0$ when comparing against $z^\star = \mathrm{multiClassTopClass}\ \theta\ x$ (`measureReal_multiClassMisclassify_le_integral_hinge`, `measureReal_multiClassMisclassify_le_integral_hinge_sq` in [MultiClassLossAndSampling.lean](Papers/arxiv_2110_15784/MultiClassLossAndSampling.lean)), or keep non-strict $\le 0$ against the competitor $y^\star(\theta, x, y) \ne y$ (`measureReal_multiClassCompetitorMisclassify_le_integral_hinge`).

---

### 2. Self-Referential Running Average in Algorithms 1 and 2 (`main_arxiv.tex` L281, L309)

- **Compiled statement**: Both `Algorithm 1` (`main_arxiv.tex` L281) and `Algorithm 2` (`main_arxiv.tex` L309) write the online running average update as
  $$\bar{\theta}_{t+1} \gets \left(1 - \frac{1}{t+1}\right)\bar{\theta}_{t+1} + \frac{1}{t+1}\theta_{t+1}.$$
- **Note**: Solving $\bar{\theta}_{t+1} = (1 - \frac{1}{t+1})\bar{\theta}_{t+1} + \frac{1}{t+1}\theta_{t+1}$ for $\bar{\theta}_{t+1}$ forces $\bar{\theta}_{t+1} = \theta_{t+1}$ identically, erasing the Cesàro averaging used throughout the convergence proofs.
- **Compiling counterexample**: `erratum_sec3_alg_self_referential_average` ([BinaryAndCoreErrata.lean](Papers/arxiv_2110_15784/BinaryAndCoreErrata.lean)) proves the algebraic equivalence $\bar{\theta}' = (1 - \frac{1}{t+1})\bar{\theta}' + \frac{1}{t+1}\theta' \iff \bar{\theta}' = \theta'$ and separates $\theta_1$ from `averagedIterate θ 2`.
- **Formalization**: Update from the previous average $\bar{\theta}_t$ (`averagedIterate_succ` in [StochasticProcess.lean](Papers/arxiv_2110_15784/StochasticProcess.lean)).

---

### 3. Unaveraged Iterate Displayed in Theorem 1 (`main_arxiv.tex` Eq. (5), L360; `appendix.tex` Eqs. (20), (26))

- **Compiled statement**: `Theorem 1` (`thm:no_noise_binary`, `main_arxiv.tex` Eq. (5) at L337; proof sketch L360; `appendix.tex` Eq. (20) at L5, Eq. (26) at L60) states the bound with the unaveraged iterate $\mathbb{E}(1 - y \theta_t^\top x)_+$, while the mistake bound (`main_arxiv.tex` Eq. (9) at L366) and the proof (`main_arxiv.tex` L358, `appendix.tex` L58) apply Jensen's inequality to the Cesàro average $\bar{\theta}_n$.
- **Note**: The displayed bound does not hold for the unaveraged iterate $\theta_t$ (at $t = 0$, or even at $t = 1$ for $n = 50$): on independent 2D points $e_0, e_1$ with $y = 1$, $\mu = 1$, $\rho^\star = 2$, $R = 1$, $\gamma = 1/2$, $\theta_1 = 0$, $\theta_\star = 2 e_0 + 2 e_1$, and $n = 50$, the Theorem 1 RHS is $16/25$, whereas $\mathbb{E}(1 - y \theta_0^\top x)_+ = 1$ and $\mathbb{E}(1 - y \theta_1^\top x)_+ \ge 3/4$.
- **Compiling counterexample**: `erratum_sec3_1_thm1_unaveraged_counterexample` ([BinaryAndCoreErrata.lean](Papers/arxiv_2110_15784/BinaryAndCoreErrata.lean)).
- **Formalization**: State `Theorem 1` for `averagedIterate θ n` (`binary_separable_convergence` in [BinarySeparable.lean](Papers/arxiv_2110_15784/BinarySeparable.lean)).

---

### 4. Impossible All-Pairs Margin Condition in Section 3.2 (`main_arxiv.tex` Eq. (10))

- **Compiled statement**: `main_arxiv.tex` Eq. (10) (L382) writes $(\theta_\star(i) - \theta_\star(j))^\top x \ge \rho^\star > 1$ for all $i \ne j \in [k]$.
- **Note**: Swapping $i$ and $j$ sums the two inequalities to $0 \ge 2\rho^\star$, which is impossible whenever $k \ge 2$ and $\rho^\star > 0$.
- **Compiling counterexample**: `erratum_sec3_2_eq382_contradiction` ([MultiClassErrata.lean](Papers/arxiv_2110_15784/MultiClassErrata.lean)).
- **Formalization**: Use the class-margin condition stated in `Theorem 2` (`main_arxiv.tex` L404) and `Lemma 2` (`appendix.tex` L179): $\theta_\star^\top \delta_x(y, y^\star(\theta_\star, x, y)) \ge \rho^\star$ (`multiClass_separable_convergence` in [MultiClassSeparable.lean](Papers/arxiv_2110_15784/MultiClassSeparable.lean)).

---

### 5. Omitted $1/\mu$ Factor in Section 3.2 Proof Sketch & Mistake Bounds (`main_arxiv.tex` L429–440; cf. Step Size at L408 vs. `appendix.tex` L106)

- **Compiled statement**: In the proof sketch of `Theorem 2` (`main_arxiv.tex` L429, L431, L438–439), the factor $c_2 = \min\left\{\frac{1}{\mu}, \frac{\rho^\star - 1}{1 + \mu}\right\}$ is shortened to $\frac{\rho^\star - 1}{1 + \mu}$, dropping $\frac{1}{\mu}$. In addition, `main_arxiv.tex` L408 sets $\gamma = c_2 / (2 R^2 (1 + B R))$ (yielding a $4/3$ constant factor), whereas `appendix.tex` L106, L166 use $\gamma = c_2 / (R^2 (1 + B R))$ (yielding constant $1$).
- **Note**: When $\mu > \frac{1 + \mu}{\rho^\star - 1}$ (so $c_2 = 1/\mu < \frac{\rho^\star - 1}{1 + \mu}$), both the `Lemma 2` lower bound (`main_arxiv.tex` L429) and the `Theorem 2` convergence/mistake bounds (`main_arxiv.tex` L431, L438–439) fail even for arbitrarily large $n$ and every admissible step size $0 \le \gamma \le c_2 / (R^2 (1 + B R))$.
- **Compiling counterexamples**: `erratum_sec3_2_c2_eq429_counterexample` ($k = 3, \mu = 2, \rho^\star = 3$) and `erratum_sec3_2_thm2_eq431_438_439_counterexample` ($k = 3, \mu = 10000, \rho^\star = 10001, R = 2, B = 40000, n = 2.4 \times 10^{15}$, valid for all $0 \le \gamma \le c_2 / (R^2(1 + B R))$) in [MultiClassErrata.lean](Papers/arxiv_2110_15784/MultiClassErrata.lean).
- **Formalization**: Retain $c_2 = \min\{1/\mu, (\rho^\star - 1)/(1 + \mu)\}$ throughout (`multiClass_separable_convergence`, `multiClass_separable_mistake_bound`, `multiClass_separable_competitor_mistake_bound` in [MultiClassSeparable.lean](Papers/arxiv_2110_15784/MultiClassSeparable.lean)), and formalize both the Appendix optimal step size (`multiClass_separable_convergence`) and the main-text half step size with constant $4/3$ (`multiClass_separable_convergence_half_step`).

---

### 6. Conditioning & Missing $O(\eta)$ Floor in Binary Noisy Bounds (`main_arxiv.tex` L469, L473; `appendix.tex` `lem:noisy_inter_bin` & `thm:noisy_binary`)

- **Compiled statements & discrepancies**:
  1. **Conditioning error in `Lemma 3` (`appendix.tex` L224–227, L246) and missing $O(\eta)$ floor in `Theorem 3` Part 1 (`main_arxiv.tex` L469; `appendix.tex` Eqs. (49), (51) at L282, L309)**: Conditioning on $(\theta_t, x_t, y_t)$ fixes $y_t$ and treats the noise event $\{y \theta_\star^\top x \le \rho^\star\}$ as conditionally independent of $\hat{\ell}(x, y, \theta_t)$ with probability $\eta$, yielding a multiplicative error term $\eta M_{\mathrm{noise}} \mathbb{E}[\hat{\ell}]$ and predicting a noise-floor-free $O(1/n)$ convergence rate in Part 1 even for unprojected SGD (`Eq. (4)`). Under a small-noise distribution ($\eta = 1/14 < 1/7$, $P(x=e_0, y=-1) = 1/14$, $\theta_\star = 3 e_0$, $\theta_1 = \theta_\star$), `Lemma 3` fails on step $1$ ($1/56 > -(1/56)$ for both unprojected and projected SGD), and from $\theta_1 = 0$ at $n = 1100$, the `main_arxiv.tex` L469 RHS is $144/1100 < 1/7$ while the true expected hinge loss is at least $2\eta = 1/7$.
  2. **`+` typos in binary noise thresholds (`main_arxiv.tex` L473; `appendix.tex` L280, L285, L300–301, L313)**: `+` replaces `,` inside `min{...}` (in `main_arxiv.tex` L473) and inside both `min{...}` and `max{...}` (in `appendix.tex` L280, L285, L300, L313), corrupting the threshold partition so that $\eta = 1/5$ satisfies the literal Appendix Part 1 hypothesis while making $\Gamma < 0$, and $\eta' = 1/8$ satisfies both Parts 1 and 2 of `main_arxiv.tex` simultaneously.
- **Compiling counterexamples**: `erratum_sec3_3_lemma3_bin_counterexample`, `erratum_sec3_3_thm3_eq469_counterexample`, and `erratum_sec3_3_plus_typo_bin` in [BinaryAndCoreErrata.lean](Papers/arxiv_2110_15784/BinaryAndCoreErrata.lean).
- **Formalization**: Analyze ball-projected SGD (`Eq. (19)`) via pointwise clean/noisy event splitting and $\hat{\ell} \le 1 + B R$: `binary_noisy_one_step_bound`, `binary_noisy_convergence_all_eta`, `binary_noisy_convergence_small_eta_step` (with additive $O(\eta)$ floor), `binary_noisy_convergence_large_eta` (exact `appendix.tex` Eq. (52) at L335), and `binary_noisy_mistake_bound` ([BinaryNoisy.lean](Papers/arxiv_2110_15784/BinaryNoisy.lean)).

---

### 7. Multi-Class Noise Definition, Conditioning Error in `Lemma 4`, and Missing $O(\eta)$ Floor in `Theorem 4` Part 1 (`main_arxiv.tex` Eq. (18), L488; `appendix.tex` `lem:noisy_inter_multi` & `thm:noisy_multi`)

- **Compiled statements & discrepancies**:
  1. **Iterate-dependent competitor in `Eq. (18)` (`main_arxiv.tex` L456)**: `Eq. (18)` writes $y^\star(\theta, x, y)$ instead of $y^\star(\theta_\star, x, y)$ inside $\mathbb{P}(\theta_\star^\top \delta_x(y, y^\star(\theta, x, y)) \le \rho^\star) \le \eta$, which can hold with $\eta = 0$ even when $\theta_\star$ fails the true margin condition deterministically ($\mathbb{P} = 1$).
  2. **Conditioning error in `Lemma 4` (`appendix.tex` L346–347, L375) and missing $O(\eta)$ floor in `Theorem 4` Part 1 (`main_arxiv.tex` L488; `appendix.tex` Eq. (62) at L433)**: Pulls $\eta$ outside $\mathbb{E}[\hat{\ell}(x, y, \theta_t)]$ by conditioning on $(\theta_t, x_t, y_t)$ (while `main_arxiv.tex` L488, L493 and `appendix.tex` Eqs. (59)–(60) at L406, L411 also print binary hinge loss $(1 - y \bar{\theta}_n^\top x)_+$ instead of multi-class hinge loss $\hat{\ell}(x, y, \bar{\theta}_n)$ before reverting to $\hat{\ell}$ in `appendix.tex` Eqs. (62), (64) at L433, L460). At $\eta = 1/30 < 1/15$, $k = 3$, $\theta_\star = [3 e_0; 0; 0]$, `Lemma 4` fails at step $1$ ($1/47040 > -(1/3360)$) and `Theorem 4` Part 1 at $n = 70000$ claims $4032/70000 < 1/15$ while true expected multi-class hinge loss is at least $1/15$.
- **Compiling counterexamples**: `erratum_sec3_3_eq456_wrong_weight_counterexample`, `erratum_sec3_3_lemma4_multi_counterexample`, and `erratum_sec3_3_thm4_eq433_counterexample` in [MultiClassErrata.lean](Papers/arxiv_2110_15784/MultiClassErrata.lean).
- **Formalization**: State the noise condition using $y^\star(\theta_\star, x, y)$ and bound the noisy residual via $\hat{\ell} \le 1 + B R$ under projection: `multiClass_noisy_one_step_bound`, `multiClass_noisy_convergence_all_eta`, `multiClass_noisy_convergence_small_eta_step`, `multiClass_noisy_convergence_large_eta` (exact `appendix.tex` L459 / Eq. (64) at L460), `multiClass_noisy_mistake_bound`, and `multiClass_noisy_competitor_mistake_bound` ([MultiClassNoisy.lean](Papers/arxiv_2110_15784/MultiClassNoisy.lean)).

## Source & Attribution

- **Title**: *Convergence of Uncertainty Sampling for Active Learning*
- **Author(s)**: Anant Raj, Francis Bach
- **Copyright**: Copyright © 2021 Anant Raj, Francis Bach (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.15784 (`arXiv:2110.15784v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a `sorry`-free Lean 4 formalization of the mathematical theory (Sections 2–3 and Appendices A–D) in Raj and Bach (2021), *Convergence of Uncertainty Sampling for Active Learning* (`arXiv:2110.15784v1`), covering all definitions, surrogate misclassification bounds, sampling-probability inequalities, algorithms, convergence theorems, mistake bounds, and expected query-count identities across those sections of `main_arxiv.tex` and `appendix.tex` (`notation.tex` supplies macros only). Every declaration resides in `namespace Papers.arxiv_2110_15784` and is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or conjectures.

The formalization reuses canonical shared mathematical carriers:
- `EuclideanSpace ℝ (Fin d)` and `PiLp 2 (fun _ : Fin k => E)` from `Mathlib` for finite-dimensional and multi-class weight inner-product spaces,
- `MeasureTheory.Measure.infinitePi`, `PMF`, `IdentDistrib`, conditional expectation `P[· | m]`, and Bochner integrals from `Mathlib`,
- Hilbert-space `gradient` from `TauCeti.Analysis.Calculus.Gradient`, and
- Euclidean closed-ball projection `Optimization.metricProj` from `PaperLib.Optimization.TrustRegion.ProjectedGradient`.

### Scope Notes & Empirical Figures

- **Source discrepancies repaired**: Several compiled statements in `arXiv:2110.15784v1` require amended formulations (including Cesàro iterate averaging in Theorem 1, retaining $1/\mu$ inside $c_2$ in Section 3.2, and an additive $O(\eta)$ noise floor in the small-noise regime of Theorems 3 and 4). Every discrepancy is documented alongside a compiling counterexample and a sharp amended theorem in `## Formalization Notes`.
- **Empirical experiments omitted**: Section 4 (`main_arxiv.tex`, lines 501–571, Figures 1–2) evaluates synthetic and benchmark datasets (`Covertype`, `letter-binary` with random Fourier features) via plots rather than mathematical definitions or theorem proofs, and is not formalized.

## Paper-to-Lean Correspondence

| Source Reference (`arXiv:2110.15784v1`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.2 (`main_arxiv.tex` L235–246) | Binary hinge / squared hinge losses & mistake surrogate bounds | `BinaryLossAndSampling.lean`: `binaryHingeLoss`, `binarySqHingeLoss`, `hasGradientAt_binarySqHingeLoss`, `measureReal_misclassify_le_integral_binaryHingeLoss`, `measureReal_misclassify_le_integral_binaryHingeLoss_sq` |
| Sec. 2.2 (`main_arxiv.tex` L249–263, `Eq. (1)`) | Structured Crammer–Singer feature map $\phi$, $\delta_x$, hinge & squared hinge losses, repaired mistake bounds | `MultiClassFeatures.lean` & `MultiClassLossAndSampling.lean`: `MultiClassWeight`, `multiClassFeature`, `multiClassDelta`, `multiClassCompetitor`, `multiClassTopClass`, `multiClassSecondClass`, `multiClassHingeLoss_eq_sup'_delta`, `hasGradientAt_multiClassSqHingeLoss_of_strict`, `measureReal_multiClassMisclassify_le_integral_hinge`, `measureReal_multiClassCompetitorMisclassify_le_integral_hinge` |
| Sec. 3 (`Alg. 1`, `Alg. 2`, L267–312) | Cesàro running iterate average $\bar{\theta}_n$ (repaired from self-referential update) | `StochasticProcess.lean`: `averagedIterate`, `averagedIterate_zero`, `averagedIterate_succ`, `norm_averagedIterate_le`, `jensen_averagedIterate_integral_le` |
| Sec. 3.1, App. A (`Eq. (4)`, `Lemma 1`, `Theorem 1`, `Eq. (9)`, `#_n`) | Binary unprojected SGD, margin sampling $\sigma(\theta,x)$, $O(1/n)$ convergence, mistake bound, expected query count | `BinaryLossAndSampling.lean`, `BinaryUpdates.lean`, `BinarySeparable.lean`: `binarySamplingProb`, `binarySamplingProb_le_div_hinge`, `div_le_binarySamplingProb`, `binaryActiveStep`, `binaryActiveIterate`, `binary_separable_convergence_general_step`, `binary_separable_convergence`, `binary_separable_mistake_bound`, `sum_integral_z_eq_integral_binaryExpectedQueryCount` |
| Sec. 3.2, App. B (`Eq. (11)`, `Lemma 2`, `Theorem 2`, `main_arxiv.tex` L438–439, `#_n`) | Multi-class ball-projected SGD via `Optimization.metricProj`, top-two gap, $O(1/n)$ convergence (both Appendix and half step sizes), mistake bounds, query count | `MultiClassLossAndSampling.lean`, `MultiClassUpdates.lean`, `MultiClassSeparable.lean`: `abs_top_sub_second_le_abs_delta`, `multiClassSamplingProb`, `multiClassSamplingProb_le_div_hinge`, `div_le_multiClassSamplingProb`, `multiClassProjectedActiveStep`, `multiClassProjectedActiveIterate`, `multiClass_separable_convergence_general_step`, `multiClass_separable_convergence`, `multiClass_separable_convergence_half_step`, `multiClass_separable_mistake_bound`, `multiClass_separable_competitor_mistake_bound`, `sum_integral_z_eq_integral_multiClassExpectedQueryCount` |
| Sec. 3.3, App. C (`Eq. (19)`, `Lemma 3`, `Theorem 3`) | Projected noisy binary SGD, repaired one-step Lyapunov drift, unified / small-$\eta$ / large-$\eta$ convergence, mistake bound | `BinaryUpdates.lean`, `BinaryNoisy.lean`: `binaryProjectedActiveStep`, `binaryProjectedActiveIterate`, `binary_noisy_one_step_bound`, `binary_noisy_convergence_all_eta`, `binary_noisy_convergence_small_eta_step`, `binary_noisy_convergence_large_eta`, `binary_noisy_mistake_bound` |
| Sec. 3.3, App. D (`Lemma 4`, `Theorem 4`) | Projected noisy multi-class SGD, repaired one-step drift, unified / small-$\eta$ / large-$\eta$ convergence, mistake bounds | `MultiClassUpdates.lean`, `MultiClassNoisy.lean`: `multiClass_noisy_one_step_bound`, `multiClass_noisy_convergence_all_eta`, `multiClass_noisy_convergence_small_eta_step`, `multiClass_noisy_convergence_large_eta`, `multiClass_noisy_mistake_bound`, `multiClass_noisy_competitor_mistake_bound` |
| All 4 main regimes (`Measure.infinitePi`) | Joint non-vacuity witnesses satisfying all standing measurability, independence, conditional Bernoulli, and margin hypotheses simultaneously | `StreamEngine.lean`, `BinaryWitnesses.lean`, `MultiClassWitnesses.lean`: `streamMeasure`, `streamIter`, `streamZ`, `indepFun_averagedIterate_streamIter_test`, `binary_separable_joint_witness`, `binary_noisy_joint_witness`, `multiClass_separable_joint_witness`, `multiClass_noisy_joint_witness` |
| Compiled-source discrepancies | Compiling counterexamples on `d = 2` / `k = 3` stream spaces | `BinaryAndCoreErrata.lean`, `MultiClassErrata.lean` (details in `## Formalization Notes`) |

## Module Structure

- [Papers/arxiv_2110_15784.lean](Papers/arxiv_2110_15784/) — root umbrella re-exporting all 15 modules.
- [StochasticProcess.lean](Papers/arxiv_2110_15784/StochasticProcess.lean) — Cesàro iterate averaging, closed-ball `Optimization.metricProj` specialization, conditional Bernoulli expectations, independence/Fubini identities, Jensen, and telescoping convergence bounds.
- [BinaryLossAndSampling.lean](Papers/arxiv_2110_15784/BinaryLossAndSampling.lean) — binary hinge and squared-hinge losses, gradient, misclassification surrogates, `binarySamplingProb`, `Lemma 1`, and clean/noisy drift inequalities.
- [MultiClassFeatures.lean](Papers/arxiv_2110_15784/MultiClassFeatures.lean) — `MultiClassWeight`, structured feature maps $\phi$ and $\delta$, `argmaxFin`, competitor/top-two selectors, top-two gap inequality, and Borel measurability.
- [MultiClassLossAndSampling.lean](Papers/arxiv_2110_15784/MultiClassLossAndSampling.lean) — Crammer–Singer $\Delta$-equivalence, squared-hinge gradient, corrected mistake surrogates, `multiClassSamplingProb`, `Lemma 2`, and drift inequalities.
- [BinaryUpdates.lean](Papers/arxiv_2110_15784/BinaryUpdates.lean) — unprojected and closed-ball projected binary SGD updates, expected query count `#_n` (`sum_integral_z_eq_integral_binaryExpectedQueryCount`), and shared Lyapunov drift machinery.
- [BinarySeparable.lean](Papers/arxiv_2110_15784/BinarySeparable.lean) — `Theorem 1` (`binary_separable_convergence`), general step-size convergence, and mistake bound (`Eq. (9)`).
- [BinaryNoisy.lean](Papers/arxiv_2110_15784/BinaryNoisy.lean) — repaired `Lemma 3` (`binary_noisy_one_step_bound`), unified `O(1/n) + O(η)` rate, repaired `Theorem 3` Part 1, exact `appendix.tex` `Eq. (52)` Part 2, and noisy mistake bound.
- [MultiClassUpdates.lean](Papers/arxiv_2110_15784/MultiClassUpdates.lean) — blockwise `Algorithm 2` update (`multiClassActiveStep_apply`), projected SGD, `#_n` expectation identity, measurability, and shared multi-class drift/telescoping machinery.
- [MultiClassSeparable.lean](Papers/arxiv_2110_15784/MultiClassSeparable.lean) — `Theorem 2` for both Appendix and main-text half step sizes (`multiClass_separable_convergence`, `multiClass_separable_convergence_half_step`) and both mistake bounds.
- [MultiClassNoisy.lean](Papers/arxiv_2110_15784/MultiClassNoisy.lean) — repaired `Lemma 4` (`multiClass_noisy_one_step_bound`), unified `O(1/n) + O(η)` rate, repaired `Theorem 4` Part 1, exact `appendix.tex` `L459` / `Eq. (64)` Part 2, and mistake bounds.
- [StreamEngine.lean](Papers/arxiv_2110_15784/StreamEngine.lean) — infinite-product stream and `[0, 1]`-coin probability model (`Measure.infinitePi`) proving independence (including `indepFun_averagedIterate_streamIter_test`), identical distribution, and conditional Bernoulli identities.
- [BinaryWitnesses.lean](Papers/arxiv_2110_15784/BinaryWitnesses.lean) — non-degenerate $d = 2$ `streamMeasure` joint witnesses for binary separable (`Theorem 1`, `#_n`) and noisy (`Theorem 3`, small/large noise, `#_n`) convergence.
- [MultiClassWitnesses.lean](Papers/arxiv_2110_15784/MultiClassWitnesses.lean) — non-degenerate $d = 2, k = 3$ `streamMeasure` joint witnesses for multi-class separable (`Theorem 2`, `#_n`) and noisy (`Theorem 4`, small/large noise, `#_n`) convergence.
- [BinaryAndCoreErrata.lean](Papers/arxiv_2110_15784/BinaryAndCoreErrata.lean) — compiling counterexamples for Sections 2.2, 3, 3.1, and 3.3 (binary) / Appendix C.
- [MultiClassErrata.lean](Papers/arxiv_2110_15784/MultiClassErrata.lean) — compiling counterexamples for Sections 3.2 and 3.3 (multi-class) / Appendix D.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2110_15784'
```

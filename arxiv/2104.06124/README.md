# Confidence disc and square for Cauchy distributions (`arXiv:2104.06124`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yuichi Akaoka, Kazuki Okamura, and Yoshiki Otobe, *"Confidence disc and square for Cauchy distributions"*, `arXiv:2104.06124v4` (DOI `10.37863/umzh.v75i3.6797`, *Ukrains'kyi Matematychnyi Zhurnal*, Vol. 75, no. 3, (2023) pp. 305–318), from compiled source `3-confidence_disc-revised.tex` and `integral1.tex`.

## Formalization Notes

Compiled source checked: `3-confidence_disc-revised.tex` (and `integral1.tex`), `arXiv:2104.06124v4` (Yuichi Akaoka, Kazuki Okamura, Yoshiki Otobe, *"Confidence disc and square for Cauchy distributions"*, *Ukrains'kyi Matematychnyi Zhurnal*, Vol. 75, no. 3, (2023) pp. 305–318).

All counterexamples and amended statements below are formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2104_06124/Errata.lean`.

### 1. Finite-Sample Bias of `V_N` (Lemma 3.4, Eq. (3), lines 518–520)

- **Compiled statement**: Lemma 3.4 defines
  `V_N := \frac{1}{N-1} \sum_{j=1}^N |\log X_j|^2 - |\frac{1}{N} \sum_{j=1}^N \log X_j|^2`
  and describes it as *"an unbiased and consistent estimator for $v := \mathrm{Var}(\log X_1) = 2 \arg \gamma (\pi - \arg \gamma)$"*.
- **Note**: While `V_N` is consistent (`V_N \to v` almost surely and in probability), the second term lacks the factor `N / (N - 1)` from the standard unbiased sample variance formula
  `V_N^* := \frac{1}{N-1} \sum_{j=1}^N |\log X_j - \frac{1}{N}\sum_{l=1}^N \log X_l|^2`.
  Taking expectations gives
  $$\mathbb{E}[V_N] = v + \frac{v + N |\log \gamma|^2}{N(N-1)} > v$$
  for every `N \ge 2`, `0 < \sigma`, and branch `k \in \mathbb{Z}` (since `0 < v`).
- **Counterexample**: On any i.i.d. standard Cauchy `C(0, 1)` sample at `N = 2` on the primary branch `k = 0` (`exists_iid_cauchy_sampleLogVar_not_unbiased`), `v = \pi^2 / 2` (`cauchyLogVar_zero_one`) whereas `\mathbb{E}[V_2] = \pi^2 = 2v` (`cauchySampleLogVar_expectation_std_two`).
- **Formalization**: `cauchySampleLogVar_expectation` gives the exact biased expectation of `V_N`; `cauchySampleLogVarCorrected_expectation` proves `\mathbb{E}[V_N^*] = v` for all `N \ge 2`; and Lemma 3.4, Theorem 3.5, and Corollaries 3.6–3.7 are formalized for both `V_N` and `V_N^*`.

### 2. Missing Sample-Containment Guard in Interval Supremum Lower Bound (Section 4.6, line 1147)

- **Compiled statement**: Let `I` be a closed interval containing `\mu` in its interior. Line 1147 writes unconditionally:
  $$\sup_{\theta \in I} \left| \theta + \prod_{j=1}^N (X_j - \theta)^{1/N} - \gamma \right| \ge \sigma.$$
- **Note**: The argument in lines 1139–1141 uses `\theta = Y_N \in I` where `Y_N = X^{(\lfloor N/2 \rfloor + 1)}`, which forces one factor `X_j - \theta` to vanish and the geometric mean to equal `\theta \in \mathbb{R}`. When no sample point `X_j` (`j < N`) lies in `I`, all factors `X_j - \theta` can be bounded away from `0` on `I` with balanced positive and negative signs, keeping the product close to `i\sigma` across all `\theta \in I`.
- **Counterexample**: At `\mu = 0, \sigma = 1, N = 2, k = 0` with `I = [-1/10, 1/10]` (`0 \in \mathrm{int}(I)`), whenever `X_0 \in [9/10, 11/10]` and `X_1 \in [-11/10, -9/10]`, every `\theta \in I` satisfies `\theta + (X_0 - \theta)^{1/2}(X_1 - \theta)^{1/2} = \theta + i\sqrt{(X_0 - \theta)(\theta - X_1)}` with distance to `i` at most `3/10 < 1` (`sup_shiftedGeometricMean_lt_one_at_two`). Under an i.i.d. `C(0, 1)` sample (`exists_iid_cauchy_pos_prob_sup_shiftedGeometricMean_lt_scale`), this event has strictly positive probability.
- **Formalization**: `sup_shiftedGeometricMean_ge_scale_of_exists_mem` proves the `\ge \sigma` bound under the explicit hypothesis `\exists j < N, X_j \in I` (satisfied with probability tending to `1` when `\mu \in \mathrm{int}(I)`, yielding `tendsto_measureReal_sup_shiftedGeometricMean_ge_scale`).

### 3. Non-Integrability at `N = 1` in Proposition 4.1 (lines 1156–1173)

- **Compiled statement**: Proposition 4.1 states that for a closed interval `I`, the sequence
  `(\sup_{\theta \in I} | \theta + \prod_{j=1}^N (X_j - \theta)^{1/N} - \gamma |)_N`
  is uniformly integrable, without explicitly restricting to `N \ge 2`.
- **Note**: At `N = 1`, the `\theta` terms cancel identically:
  `\theta + (X_0 - \theta)^1 = X_0`, so the supremum over any nonempty compact interval `[a, b]` equals `|X_0 - \gamma|`, which is not integrable under `C(\mu, \sigma)` (`0 < \sigma`). Consequently, uniform integrability fails over `N \in \mathbb{N}` and `N \in \mathbb{N}^+`.
- **Counterexample**: `shiftedGeometricMean_one_eq` and `not_integrable_sup_shiftedGeometricMean_one` prove non-integrability at `N = 1`, and `not_uniformIntegrable_sup_shiftedGeometricMean_pnat` / `not_uniformIntegrable_sup_shiftedGeometricMean_nat` (witnessed on `C(0, 1)` in `exists_iid_cauchy_not_uniformIntegrable_pnat`) prove that uniform integrability fails whenever `N = 1` is included.
- **Formalization**: `uniformIntegrable_sup_shiftedGeometricMean` proves `L¹` uniform integrability over `{N : \mathbb{N} // 2 \le N}` (and similarly `uniformIntegrable_sup_shiftedImGeometricMean` in Proposition 4.2).

### 4. Branch-Dependent Phase Factor in Proposition 2.4(1)–(2) (lines 309–313 vs. Remark 2.1, line 230)

- **Compiled statement**: Section 2 allows choosing any branch `k \in \mathbb{Z}` of `\log` (`Remark 2.1`, lines 229–231: *"It does not affect any result while we keep arbitrariness to choose a branch"*), and Proposition 2.4 writes (1) `\mathbb{E}[X^p, X > 0] = \frac{\gamma^p - \bar{\gamma}^p}{1 - e^{2p\pi i}} = |\gamma|^p \frac{\sin p(\pi - \arg \gamma)}{\sin p\pi}` and (2) `\mathbb{E}[|X|^p] = \frac{\gamma^p + (-\bar{\gamma})^p}{1 + e^{p\pi i}}`.
- **Note**: On branch `k \in \mathbb{Z}`, switching from the primary branch `k = 0` multiplies every `z^p` by `e^{2k p \pi i}`, so the left-hand side of (1) and the right-hand side complex ratio of (2) scale by `e^{2k p \pi i}` whereas the real-valued expressions `|\gamma|^p \frac{\sin p(\pi - \arg \gamma)}{\sin p\pi}` and `\mathbb{E}[|X|^p]` do not. Thus the complex-ratio vs. real-trigonometric equality in (1)–(2) holds on the primary branch `k = 0` (and when `kp \in \mathbb{Z}`), but fails for general branches `k \neq 0`.
- **Counterexample**: At `\mu = 0, \sigma = 1, k = 1, p = 1/2` (`exists_cauchy_branchPow_discrepancy_branch_one`), `e^{2 \cdot 1 \cdot (1/2) \pi i} = -1`, so `\mathbb{E}[X^{1/2}, X > 0] = -\sqrt{2}/2 \neq \sqrt{2}/2` (`cauchy_branchPow_pos_expectation_ne_trig_branch_one`) and `\mathbb{E}[|X|^{1/2}] = \sqrt{2} \neq -\sqrt{2}` (`cauchy_abs_rpow_ne_branchPow_ratio_branch_one`).
- **Formalization**: `cauchy_branchPow_pos_expectation` holds for all `k` with the complex ratio (`p ≠ 0`), `cauchy_rpow_pos_expectation` (`p ≠ 0`) and `cauchy_abs_rpow_expectation` hold for all branches via real powers, `measureReal_Ioi_zero_cauchy` covers the `p = 0` case `\mathbb{P}(X > 0) = 1 - \arg\gamma / \pi`, and `cauchy_branchPow_pos_expectation_trig` and `cauchy_abs_rpow_expectation_branchPow` supply the general-branch identities including the explicit `e^{2k p \pi i}` factor.

### 5. Minor Guards & Typographical Notes (Formalized Directly in Lean)

- In Proposition 2.4(1) (`lines 307–309`), `|p| < 1` requires `p ≠ 0` because both `1 - e^{2p\pi i}` and `\sin(p\pi)` vanish at `p = 0` (where `\mathbb{E}[X^0, X > 0] = \mathbb{P}(X > 0) = 1 - \arg\gamma / \pi`, formalized as `measureReal_Ioi_zero_cauchy`).
- In Corollary 3.6 (`lines 635–637`), the square `Q(p, r)` is described in prose as having center `r` and coordinate intervals `[p-r, p+r] \times i[p-r, p+r]` (an obvious slip for center `p` and `[\mathrm{Re}(p)-r, \mathrm{Re}(p)+r] \times i[\mathrm{Im}(p)-r, \mathrm{Im}(p)+r]`), and `V_N` in Lemma 3.4 is positive a.s. only for `N \ge 2` (while the asymptotic limit as `N \to \infty` holds regardless of finite-`N` values). Both are handled transparently in `Defs.lean` (`confidenceSquare`) and `ConfidenceRegions.lean`.

## Source & Attribution

- **Title**: *Confidence disc and square for Cauchy distributions*
- **Author(s)**: Yuichi Akaoka, Kazuki Okamura, Yoshiki Otobe
- **Copyright**: Copyright © 2021 Yuichi Akaoka, Kazuki Okamura, Yoshiki Otobe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06124 (`arXiv:2104.06124v4`); DOI: https://doi.org/10.37863/umzh.v75i3.6797; Ukrains'kyi Matematychnyi Zhurnal, Vol. 75, no. 3, (2023) pp. 305-318
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- Every formalizable mathematical definition, remark, lemma, proposition, theorem, and corollary in Sections 2, 3, and 4.6 of `3-confidence_disc-revised.tex` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero extra axioms (`#print axioms`).
- The formalization uses canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers: `ProbabilityTheory.cauchyMeasure`, `ProbabilityTheory.HasLaw`, `ProbabilityTheory.iIndepFun`, `MeasureTheory.TendstoInDistribution`, `MeasureTheory.UniformIntegrable`, `TauCeti.Probability.properComplexGaussianMeasure`, `ProbabilityTheory.stdComplexGaussianMeasure`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.stdNormalUpperQuantile`, `MeasureTheory.Measure.quantile`, and `TauCeti.orderStatistic`.
- Four statement discrepancies found during formalization (finite-sample bias of `V_N`, the unguarded `I`-containment assumption in Section 4.6, `N = 1` non-integrability in Proposition 4.1, and the branch phase factor `e^{2k p \pi i}` in Proposition 2.4(1)–(2)) are documented with verified counterexamples on `cauchyMeasure` and sharp amended statements in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2104_06124/Errata.lean).
- **Out of scope (numerical Monte Carlo simulations)**: Sections 4.1–4.5 report floating-point Monte Carlo simulation tables and plots (`Figures 2–6`, `Tables 1–2`) generated externally and omitted from theorem statements; the conjecture on even-sample average-median subtraction in Section 4.6 is explicitly left unproved by the paper and not asserted.

## Module Map

- [`BranchLog.lean`](Papers/arxiv_2104_06124/BranchLog.lean): `[0, 2π)` argument branch `cauchyBranchArg`, indexed logarithms `cauchyBranchLog k`, complex fractional powers `cauchyBranchPow k`, holomorphicity on `ℂ \ [0, ∞)` and the open upper half-plane, and Section 2 branch remarks (`remark_branch_one_third_table`, `remark_branch_one_third_not_simul`, `remark_geometricMean_ne_pow_prod`).
- [`Defs.lean`](Papers/arxiv_2104_06124/Defs.lean): complex parameter `cauchyComplexParam`, log-variance `cauchyLogVar`, estimators `cauchyGeometricMean`, `cauchySampleLogVar`, `cauchySampleLogVarCorrected`, complex variance/pseudo-variance/properness (`IsProperComplexRV`), standard complex normal equivalence (`IsStdComplexNormal`) and rotation invariance for `ProbabilityTheory.stdComplexGaussianMeasure`, `confidenceSquare`, and `orderStatMedian`.
- [`CauchyContourExpectations.lean`](Papers/arxiv_2104_06124/CauchyContourExpectations.lean): Cauchy density partial-fraction formula, fractional-power and log `MemLp` integrability, upper-half-plane and punctured-plane contour expectation theorems (Proposition 2.1), unbiasedness of the geometric mean (Corollary 2.2), properness of `X^p - γ^p` and `log X - log γ` (Corollary 2.3), and shifted upper-half-plane expectations.
- [`CauchyLogMoments.lean`](Papers/arxiv_2104_06124/CauchyLogMoments.lean): Cauchy half-line probabilities, positive-half-line and absolute fractional moments, `log |X|` and `(log |X|)^2` expectations and variances, `V(log X) = 2 V(log |X|)` (Proposition 2.4), and real/imaginary variances and zero covariance of the `n`-fold geometric mean for `n ≥ 3` (Proposition 2.5).
- [`ComplexDeltaCLT.lean`](Papers/arxiv_2104_06124/ComplexDeltaCLT.lean): characteristic function of `ProbabilityTheory.stdComplexGaussianMeasure`, complex i.i.d. central limit theorem, complex holomorphic delta method (Lemma 3.2), integral characterization of `ProbabilityTheory.stdNormalUpperQuantile`, and Portmanteau coverage lemmas for closed balls, squares, and coordinate strips.
- [`ConfidenceRegions.lean`](Papers/arxiv_2104_06124/ConfidenceRegions.lean): CLTs for `log X` (Lemma 3.1) and the geometric mean (Lemma 3.3), consistency and Studentized CLTs (Lemma 3.4), asymptotic confidence disc (Theorem 3.5), confidence square (Corollary 3.6), coordinate confidence intervals for `\mu` and `\sigma` (Corollary 3.7), and an inhabited i.i.d. Cauchy sample witness on `Measure.infinitePi`.
- [`Subtraction.lean`](Papers/arxiv_2104_06124/Subtraction.lean): Section 4.6 median-shift collapse and non-convergence (`orderStatMedian_tendsto_ae`, `shiftedGeometricMean_orderStatMedian_eq`, `not_tendstoInMeasure_shiftedGeometricMean_orderStatMedian`), interval supremum lower bound (`sup_shiftedGeometricMean_ge_scale_of_exists_mem`, `tendsto_measureReal_sup_shiftedGeometricMean_ge_scale`), `L¹` uniform integrability for `N ≥ 2` (Proposition 4.1), unbiasedness of `shiftedImGeometricMean`, and uniform a.s. and `L¹` convergence (Proposition 4.2).
- [`Errata.lean`](Papers/arxiv_2104_06124/Errata.lean): verified counterexamples on genuine `cauchyMeasure` probability spaces and sharp amended theorems for all four statement discrepancies.

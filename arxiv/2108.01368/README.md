# Robust Compressed Sensing MRI with Deep Generative Priors (`arXiv:2108.01368v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and theorems in Ajil Jalal, Marius
Arvinte, Giannis Daras, Eric Price, Alexandros G. Dimakis, and Jonathan I. Tamir, *Robust
Compressed Sensing MRI with Deep Generative Priors* (`arXiv:2108.01368v2`).

## Source & Attribution

- **Title**: *Robust Compressed Sensing MRI with Deep Generative Priors*
- **Author(s)**: Ajil Jalal, Marius Arvinte, Giannis Daras, Eric Price, Alexandros G. Dimakis, Jonathan I. Tamir
- **Copyright**: Copyright © 2021 Ajil Jalal, Marius Arvinte, Giannis Daras, Eric Price, Alexandros G. Dimakis, Jonathan I. Tamir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01368 (`arXiv:2108.01368v2`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, intermediate lemmas, main theorems, counterexamples, and repaired
statements are proved **unconditionally under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

- **Sections 2–3 & Appendix B (Theory)**: Every compiled mathematical definition and claim
  (`mriCoilForward`, `rssEstimate`, `annealedLangevinDrift`, Definition 3.1, Definition 3.2,
  Theorem 3.3, Theorem 3.4, and Appendix Lemmas B.1–B.4—including all cited supporting lemmas from
  prior work) is formalized in full on canonical `Mathlib` and `TauCeti` measure, Markov-kernel,
  multivariate Gaussian, and Wasserstein-distance carriers.
- **Theorem 3.3 Statement Discrepancies & Repairs**: As detailed in [Formalization Notes](#formalization-notes), the
  literal statement of Theorem 3.3 (`main.tex:631-650`) differs from its proof (`main.tex:991-1111`)
  in using uncalibrated `Cov_{σ, δ}(μ)` / `Cov_{σ, δ}(ν)` covering numbers and a `δ + exp(-Ω(M))`
  tail bound. We formalize the proof-faithful inlier-covering theorem (`Robustness.lean`), sharp
  counterexamples refuting the literal uncalibrated branches (`Counterexamples.lean`), and repaired
  original-measure theorems (`RepairedRobustness.lean`).
- **Experimental, Discussion & Clinical Sections (Sections 4–7, Appendices A & C–H)**: Experimental
  fastMRI and Stanford MRI benchmarks, NCSNv2 neural network training details, the radiologist
  assessment study (`app:radiologist`, Appendix H), and discussion/acknowledgements contain no
  formal mathematical theorems.

## Module Map & Source Correspondence

| Module | Source Reference | Key Declarations |
| :--- | :--- | :--- |
| `Defs.lean` | Section 2 (`main.tex:492-568`), Defs 3.1–3.2 (`main.tex:592-619`) | `mriCoilForward`, `mriCoilMeasurement`, `mriMultiCoilForward`, `mriAccelerationFactor`, `rssEstimate`, `annealedLangevinDrift`, `tvDistHalf`, `approxCoveringNumber`, `deltaAlphaWassersteinInf`, `gaussianMatrixMeasure`, `gaussianNoiseMeasure`, `gaussianMeasKernel` |
| `Divergence.lean` | Lemma B.1 (`\label{lemma:winf}`, Appendix B, `main.tex:868-933`) | `approxCoveringNumber_mono_*`, `deltaAlphaWassersteinInf_{self,comm}`, `wassersteinEDist_le_imp_deltaAlphaWassersteinInf`, `exists_deltaAlphaWassersteinInf_le_and_wassersteinEDist_eq_top` |
| `Optimality.lean` | Theorem 3.4 (`\label{thm:optimal}`, `main.tex:657-668, 1114-1132`) | `posteriorSampling_nearOptimal_kernel`, `posteriorSampling_nearOptimal` |
| `MixtureTV.lean` | Lemma B.2 (`\label{lemma: ajil1}`, Appendix B.1, `main.tex:937-950`) & $\chi^2_m$ tails | `posteriorBernoulliProb`, `bernoulli_mixture_posterior_error_le`, `bernoulli_mixture_posterior_error_le_general`, `stdGaussian_norm_sq_{upper,lower}_tail`, `gaussianMatrixMeasure_mulVec_law` |
| `GaussianSeparation.lean` | Lemma B.3 (`\label{lemma: ajil2}`, Appendix B.1, `main.tex:952-972`) | `mixtureMeasDensity`, `bind_gaussianMeasKernel_eq_withDensity`, `gaussian_measurement_tv_separation` |
| `PosteriorTransfer.lean` | Lemma B.4 (`\label{lemma: ajil3}`, Appendix B.1, `main.tex:974-989`) | `exists_isCoupling_ae_dist_le_of_wassersteinEDist_top_le`, `gaussianPosteriorKernel`, `gaussianPosteriorKernelAt_ae_eq_posterior`, `posteriorFailureProbAt`, `wassersteinInf_posterior_transfer_kernel`, `wassersteinInf_posterior_transfer` |
| `CoveringDecomp.lean` | Appendix B.1 (`main.tex:1018-1035`) | `posteriorFailureProbAt_{antitone_radius,add_smul}`, `integral_posteriorFailureProbAt_finsetSum`, `covering_coupling_mixture_decomp` |
| `ComponentBound.lean` | Appendix B.1 (`main.tex:1037-1080`) | `component_posterior_failure_expectation_le` |
| `Robustness.lean` | Theorem 3.3 (`\label{thm: main}`, `main.tex:631-650, 991-1111`, inlier cover) | `main_theorem_inlier_covering`, `main_theorem_inlier_covering_posterior` |
| `RepairedRobustness.lean` | Repaired Theorem 3.3 (`\label{thm: main}`) | `main_theorem_repaired`, `main_theorem_repaired_delta_le_third` |
| `Counterexamples.lean` | Literal Theorem 3.3 counterexamples & non-vacuity | `main_covNu_literal_counterexample`, `main_covMu_literal_counterexample`, `main_covNu_literal_asymptotic_counterexample`, `main_covMu_literal_asymptotic_counterexample`, `main_theorem_repaired_nonvacuous` |

## Formalization Notes

### Statement Notes & Errata (`arXiv:2108.01368v2`)

The entries below record discrepancies between the literal statement of Theorem 3.3 in Ajil Jalal,
Marius Arvinte, Giannis Daras, Eric Price, Alexandros G. Dimakis, and Jonathan I. Tamir, *Robust
Compressed Sensing MRI with Deep Generative Priors* (`arXiv:2108.01368v2`, `main.tex`), and the
actual mathematical hypotheses and bounds supported by its proof (`main.tex:991-1111`), together
with formal counterexamples and repaired formulations proved under standard Lean axioms.

### 1. Uncalibrated `Cov_{σ, δ}(ν)` Hypothesis in Theorem 3.3 (`\label{thm: main}`, `main.tex:642`)

- **Literal statement**: Theorem 3.3 assumes
  $M \ge O\!\left(\log\left(\frac{1}{1-\alpha}\right) + \min\bigl(\log \operatorname{Cov}_{\sigma,\delta}(\mu),\, \log \operatorname{Cov}_{\sigma,\delta}(\nu)\bigr)\right)$.
- **Discrepancy**: When $\alpha \ge 1 - \delta$ (for instance $\delta = 1/4$, $\alpha = 3/4$), a
  mixture $\nu = (1-\alpha)\nu' + \alpha\nu''$ can place at least $1 - \delta$ mass on an
  outlier component $\nu'' = \delta_0$ supported inside a single $\sigma$-ball. Then
  $\operatorname{Cov}_{\sigma,\delta}(\nu) = 1$ and $\log \operatorname{Cov}_{\sigma,\delta}(\nu) = 0$
  regardless of the dimension $N$ or the complexity of $\nu'$, reducing the literal condition on
  $M$ to $M \ge O(\log(1/(1-\alpha)))$ while posterior sampling fails with probability $> 61/64$.
- **Lean refutation**:
  - `Papers.arxiv_2108_01368.main_covNu_literal_counterexample` (`Counterexamples.lean`)
  - `Papers.arxiv_2108_01368.main_covNu_literal_asymptotic_counterexample` (`Counterexamples.lean`)
- **Resolution / repair**: The proof in `main.tex:1018-1035` assumes a $(1 - 0)$-cover of the
  inlier component (`Cov_{σ, 0}(ν')` or `Cov_{σ, 0}(μ')`), formalized in
  `Papers.arxiv_2108_01368.main_theorem_inlier_covering` (`Robustness.lean`). On the original
  prior $\nu$, replacing $\operatorname{Cov}_{\sigma,\delta}(\nu)$ with the inlier-calibrated
  covering number $\operatorname{Cov}_{\sigma, (1-\alpha)\delta'}(\nu)$ restores soundness, proved
  in `Papers.arxiv_2108_01368.main_theorem_repaired` (`RepairedRobustness.lean`).

### 2. Failure Probability Bound `δ + exp(-Ω(M))` Under `Cov_{σ, δ}(μ)` (`\label{thm: main}`, `main.tex:642, 647`)

- **Literal statement**: Under the $\operatorname{Cov}_{\sigma,\delta}(\mu)$ branch of the
  measurement lower bound (`main.tex:642`), Theorem 3.3 asserts failure probability at most
  $\delta + e^{-\Omega(M)}$ (`main.tex:647`).
- **Discrepancy**: Even when $\alpha = 0$ ($\nu = \nu'$), a $(\sigma, \delta)$-approximate cover
  of $\mu = (1-\delta)\mu' + \delta\mu''$ can cover the $\delta$ outlier component $\mu''$ and
  leave up to a $\delta$ fraction of the inlier distribution $\mu'$ uncovered. When $\mu'$ spreads
  a $\delta$ fraction (or $(1-\delta)/3$ fraction) of its mass over well-separated high-dimensional
  atoms while $\mu''$ is supported outside $\operatorname{supp}(\nu)$, we have
  $\operatorname{Cov}_{\sigma,\delta}(\mu) \le 2$ and $(\delta, 0)\text{-}\mathcal{W}_\infty(\mu,\nu) = 0$,
  yet Bayesian posterior sampling with respect to $\nu$ has expected failure probability strictly
  exceeding $125/256 > 1/4$ (and fails to satisfy $\le \delta + e^{-\Omega(M)}$ with probability
  $1 - e^{-\Omega(M)}$).
- **Lean refutation**:
  - `Papers.arxiv_2108_01368.main_covMu_literal_counterexample` (`Counterexamples.lean`)
  - `Papers.arxiv_2108_01368.main_covMu_literal_asymptotic_counterexample` (`Counterexamples.lean`)
- **Resolution / repair**: Replacing $\operatorname{Cov}_{\sigma,\delta}(\mu)$ by
  $\operatorname{Cov}_{\sigma,\delta'}(\mu)$ with $\delta + \delta' < 1$ yields the valid failure
  bound $\delta + \delta' + e^{-M/16}$ (under $M \ge 16(1 + \log(1/(1-\alpha)) + \log((1-\delta)/(1-\delta-\delta')) + \log k)$),
  proved in `Papers.arxiv_2108_01368.main_theorem_repaired` (`RepairedRobustness.lean`).
  Specializing to $\delta' = \delta \le 1/3$ gives $2\delta + e^{-M/16}$ (`main_theorem_repaired_delta_le_third`),
  matching the informal $1 - O(\delta)$ phrasing at `main.tex:629`.

### 3. Parameter Domain Hypotheses (`\label{thm: main}`, `main.tex:632, 638, 641`)

- **Statement notes**:
  - `main.tex:632` allows $\alpha \in [0, 1]$, whereas $\log(1/(1-\alpha))$ at `main.tex:641` is
    only defined for $\alpha < 1$; the formalized theorems require `α < 1`.
  - `main.tex:638` states $\sigma \gtrsim \varepsilon$ alongside a "universal constant $c > 0$" at
    `main.tex:643`, whereas the proof (`main.tex:1090`) bounds $c$ exponentially in
    $\varepsilon(\varepsilon + 2\sigma)/\sigma^2$. The formalization makes the ratio explicit via
    `0 ≤ ε ≤ κ σ` (`κ ≥ 0`), yielding the explicit radius factor `c(κ)`.

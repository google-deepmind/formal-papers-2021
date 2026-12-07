# Formalization of `arXiv:2101.07323v1`: Non-local in time telegraph equations and very slowly growing variances

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document logs discrepancies identified in the compiled LaTeX source
`Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex` (`arXiv:2101.07323v1`,
Francisco Alegría and Juan C. Pozo, *Non-local in time telegraph equations and very slowly growing
variances*). Each mathematical discrepancy is witnessed by an explicit refutation theorem and
paired with an amended theorem proved in `Papers/arxiv_2101_07323/` under standard Lean axioms.

### 1. Theorem 3.2 (``, ``, lines 248–251)

- **Printed statement**: If $(k, \ell) \in (\mathcal{PC})$ and $t \mapsto \widehat{\ell}(t^{-1})$ is
  regularly varying of index $\varrho_2 > -1$, then
  $\mathrm{Var}[X(t)] \sim \frac{2\nu}{\eta\,\Gamma(1 + \varrho_2)}\,\widehat{\ell}(t^{-1})$ as
  $t \to \infty$.
- **Note**: The proof replaces $1 + \eta\,\widehat{\ell}(\lambda)$ by
  $\eta\,\widehat{\ell}(\lambda)$ as $\lambda \to 0^+$ (line 277), which requires
  $\lim_{\lambda \to 0^+} \widehat{\ell}(\lambda) = \infty$ (equivalently
  $\ell \notin L^1(0, \infty)$). When $\varrho_2 \le 0$ and $\ell \in L^1(0, \infty)$,
  $1 + \eta\,\widehat{\ell}(0^+) = 1 + \eta \int_0^\infty \ell$ remains finite and positive.
- **Refutation (`TelegraphVariance.lean`)**:
  `Papers.arxiv_2101_07323.exists_pcKernelPair_regularlyVarying_zero_not_tendsto_telegraphVariance`
  constructs, for any $\eta, \nu > 0$, the $(\mathcal{PC})$ pair $(k, \ell) = (g_{1/2} + 1, r_1(g_{1/2}))$,
  where $t \mapsto \widehat{\ell}(t^{-1}) = (1 + t^{-1/2})^{-1}$ is slowly varying ($\varrho_2 = 0 > -1$)
  with limit $1$, yet $\lim_{t \to \infty} \mathrm{Var}[X(t)] = \frac{2\nu}{1 + \eta} \ne \frac{2\nu}{\eta}$.
- **Repair (`TelegraphVariance.lean`)**: `IsPCKernelPair.telegraphVariance_asymp_atTop` adds the
  hypothesis $\ell \notin L^1(0, \infty)$ (proved equivalent to
  $\lim_{t \to \infty} \widehat{\ell}(t^{-1}) = \infty$ in
  `IsPCKernelPair.not_integrableOn_right_iff_tendsto_laplace_inv_atTop`), while
  `IsPCKernelPair.telegraphVariance_asymp_atTop_of_pos_index` shows that $\varrho_2 > 0$ already
  implies $\ell \notin L^1(0, \infty)$.

### 2. Example 3.5 (``, lines 312 and 318)

- **Printed statement (a, line 312)**: $k(t) = t^{\beta - 1} E_{\alpha, \beta}(-\omega t^\alpha)$
  with $0 < \alpha, \beta < 1$ and $\omega > 0$ is presented as a $(\mathcal{PC})$ kernel.
- **Discrepancy (a)**: Because $\widehat{k}(s) = s^{\alpha - \beta}/(s^\alpha + \omega)$, when
  $\beta < \alpha$ one has $\lim_{s \to 0^+} \widehat{k}(s) = 0$ whereas $\widehat{k}(1) = (1 + \omega)^{-1} > 0$,
  so $\widehat{k}$ is not decreasing and $k$ cannot be nonnegative on $(0, \infty)$, failing $(\mathcal{PC})$.
- **Refutation (a, `ClassicalKernels.lean`)**:
  `Papers.arxiv_2101_07323.not_isPCKernel_mlWeightKernel_of_lt` proves $\neg \mathrm{IsPCKernel}(k)$ for
  all $0 < \beta < \alpha < 1$, $\omega > 0$, instantiated at $(\alpha, \beta, \omega) = (1/2, 1/4, 1)$
  in `not_isPCKernel_mlWeightKernel_counterexample`.
- **Repair (a, `ClassicalKernels.lean`)**: `isPCKernelPair_mlWeightKernel` adds the sharp hypothesis
  $\alpha \le \beta$.
- **Printed statement (b, line 318)**: $\mathrm{Var}[X(t)] \sim 2\nu \frac{t^{2 - 2\beta}}{\Gamma(2 + \alpha - \beta)}$
  as $t \to 0^+$.
- **Discrepancy (b)**: $\widehat{\ell}(\lambda) = \lambda^{\beta - 1} + \omega \lambda^{\beta - \alpha - 1}$
  has regular variation index $\varrho_1 = \beta - 1$ at $\lambda \to \infty$, so Theorem 3.2 gives
  denominator $\Gamma(1 - 2\varrho_1) = \Gamma(3 - 2\beta)$ rather than $\Gamma(2 + \alpha - \beta)$.
- **Refutation (b, `ClassicalExamples.lean`)**:
  `Papers.arxiv_2101_07323.telegraphVariance_mlWeightConj_not_asymp_zero_printed` refutes line 318
  whenever $\Gamma(3 - 2\beta) \ne \Gamma(2 + \alpha - \beta)$, witnessed at
  $(\alpha, \beta, \omega) = (1/4, 1/4, 1)$ in `exists_mlWeightConj_not_asymp_zero_printed`
  (where $\Gamma(5/2) = \frac{3}{4}\sqrt{\pi} > 1 = \Gamma(2)$).
- **Repair (b, `ClassicalExamples.lean`)**: `telegraphVariance_mlWeightConj_asymp_zero` proves
  $\mathrm{Var}[X(t)] \sim 2\nu \frac{t^{2 - 2\beta}}{\Gamma(3 - 2\beta)}$ as $t \to 0^+$.

### 3. Example 3.6 (``, line 330)

- **Printed statement**: For $k(t) = \int_a^b g_\alpha(t)\,\mathrm{d}\alpha$ ($0 \le a < b \le 1$),
  line 330 prints $\mathrm{Var}[X(t)] \sim 2\nu\,\frac{t^{1 + b - 2a}(\log t)^2}{\Gamma(2 - b)}$
  as $t \to 0^+$.
- **Note**: At $\lambda \to \infty$, $\widehat{\ell}(\lambda) \sim \lambda^{a - 1} \log \lambda$
  has regular variation index $\varrho_1 = a - 1$, so Theorem 3.2 gives
  $\mathrm{Var}[X(t)] \sim 2\nu\,\frac{t^{2 - 2a}(\log t)^2}{\Gamma(3 - 2a)}$ as $t \to 0^+$.
- **Refutation (`ClassicalExamples.lean`)**:
  `Papers.arxiv_2101_07323.telegraphVariance_distOrderConj_not_asymp_zero_printed` refutes line 330
  whenever $b < 1$ or $\Gamma(3 - 2a) \ne \Gamma(2 - b)$, witnessed at $(a, b) = (0, 1)$ in
  `exists_distOrderConj_not_asymp_zero_printed` (where $\Gamma(3) = 2 \ne 1 = \Gamma(1)$).
- **Repair (`ClassicalExamples.lean`)**: `telegraphVariance_distOrderConj_asymp_zero` proves the
  corrected short-time asymptotic with $t^{2 - 2a} (\log t)^2 / \Gamma(3 - 2a)$.

### 4. Lemma 3.9 (``, lines 409–426)

- **Printed statement**: For any $f, g \in (\mathcal{CM}) \cap L^1_{\mathrm{loc}}(\mathbb{R}_+)$,
  there exists $h \in (\mathcal{CM})$ such that
  $\widehat{h}(\lambda) = \widehat{f}(\lambda)\,\widehat{g}(\widehat{f}(\lambda))$ for $\lambda > 0$.
- **Note**: When $\lim_{t \to \infty} g(t) = c > 0$, $c = 1 * g$ has positive linear growth,
  and the subordinated Bernstein function $e$ acquires a nonzero drift term; hence $\mathrm{d}e$
  carries a point mass at $0$ not captured by a density $h(t) = e'(t)$ on $(0, \infty)$.
- **Refutation (`CompletelyMonotoneKernels.lean`)**:
  `Papers.arxiv_2101_07323.not_exists_laplace_comp_exp_const_one` shows that for
  $f(t) = \mathrm{e}^{-t}$ and $g(t) = 1$, both in $(\mathcal{CM}) \cap L^1_{\mathrm{loc}}([0, \infty))$,
  $\widehat{f}(\lambda)\,\widehat{g}(\widehat{f}(\lambda)) = 1$ for all $\lambda > 0$, which cannot
  equal $\widehat{h}(\lambda)$ for any $h \colon \mathbb{R} \to \mathbb{R}$.
- **Repair (`CompletelyMonotoneKernels.lean`)**: `exists_cm_laplace_comp_of_tendsto_zero` adds
  $\lim_{t \to \infty} g(t) = 0$, which holds for every application in the paper
  ($g = g_{1 - \delta}$, $\delta \in (0, 1)$).

### Minor Notational Typos (Non-Substantive)

- **Corollary 3.10 (``, lines 456, 473–478)**: In the proof, $h_{1\delta}$ and
  $h_{2\delta}$ on line 456 are swapped relative to lines 448, 452, and 460; lines 473 and 477
  write $\psi_\delta$ for $\psi_1^\delta$.
- **Corollary 3.13 (``, line 552)**: Equation `` prints
  $\psi_{n+1} * \varphi_{n+1} = 1$ in place of $\psi_{n+1} * \phi_{n+1} = 1$.
- **Corollary 3.16 (``, lines 643, 658, 662)**: Line 643 prints
  $\widehat{\psi_n}(t^{-1})$ for $\widehat{\psi_n^\delta}(t^{-1})$, line 658 swaps $h_{1n}^\delta$
  and $h_{2n}^\delta$ relative to lines 650–654, and line 662 prints
  $\lambda^{-1}(\widehat{\phi_n}(\lambda))^\delta$ for $\lambda^{\delta - 1}(\widehat{\phi_n}(\lambda))^\delta$
  (matching the Sonine product $\widehat{\phi_n^\delta}(\lambda)\,\widehat{\psi_n^\delta}(\lambda) = \lambda^{-1}$).
- **Example 3.17 (``, line 669)**: Prints $(\phi_n, \psi_n)$ in place of
  $(\phi_n^\delta, \psi_n^\delta)$.

## Source & Attribution

- **Title**: *Non-local in time telegraph equations and very slowly growing variances*
- **Author(s)**: Francisco Alegría, Juan C. Pozo
- **Copyright**: Copyright © 2021 Francisco Alegría, Juan C. Pozo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.07323 (`arXiv:2101.07323v1`); DOI: https://doi.org/10.1090/proc/15390; *Proceedings of the American Mathematical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The formalization covers the entire mathematical content of `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex` (`arXiv:2101.07323v1`), including the supporting Karamata–Feller Tauberian module `PaperLib/Analysis/Asymptotics/Tauberian/KaramataFeller.lean`:

- **Section 1 (Introduction)**: $(\mathcal{PC})$ Sonine kernel pairs (`IsPCKernelPair`), the Riemann–Liouville power kernel $g_\beta$, exact Mittag-Leffler fractional telegraph variance formula (`telegraphVariance_rlKernel`), Kochubei distributed-order kernel pair (`kochubeiPair`, `kochubeiConj_eq_integral`), and affirmative answer to the main question via existence of $(\mathcal{PC})$ pairs with sublogarithmic variance growth $\mathrm{Var}[X(t)] = o(\log t)$ (`exists_pcKernelPair_telegraphVariance_isLittleO_log`).
- **Section 2 (Preliminaries)**: completely monotone and open-half-line Bernstein functions, real and complex integral scalar Volterra resolvents $r_\eta$, Prüss positivity theorem (`ae_nonneg_right`, `ae_nonneg_scalarResolvent`), complete monotonicity of $r_\eta$ (`exists_cm_scalarResolvent_of_cm`), regular variation, and the Karamata–Feller Tauberian theorem (`karamata_feller_telegraph_atTop_iff`, `karamata_feller_telegraph_nhdsGT_zero_iff`).
- **Section 3 (Very slowly growing variances)**: subordinated fundamental solution law `telegraphFundamentalLaw`, spatial Fourier-mode non-local telegraph PDE (`isTelegraphFundamentalCharFun_telegraphFundamentalLaw`), genuine variance identity `Var[X(t)] = 2\nu(1 * \ell * r_\eta)(t)` and Volterra equation, short-time and repaired long-time variance asymptotics (`telegraphVariance_asymp_zero`, `telegraphVariance_asymp_atTop`), classical and distributed-order Examples 3.3–3.8 (`Example-1`–`Example-5`), repaired Laplace composition lemma (`exists_cm_laplace_comp_of_tendsto_zero`), and iterated-logarithm and fractional-logarithmic ultraslow pairs (`Coro-phi-delta`, `Example-6`, `Coro-phi-psi-n`, `Example-7`, `Coro-phi-psi-n-delta`, `Example-8`).
- **Section 4 (Application to ultra slow diffusion equations)**: $d$-dimensional subordinated subdiffusion fundamental law `subdiffusionFundamentalLaw`, spatial Fourier-mode subdiffusion equation (`isSubdiffusionFundamentalCharFun_subdiffusionFundamentalLaw`), genuine mean square displacement `subdiffusionMSD`, identity $M(t) = 2d(1 * \ell)(t)$, weighted distributed-order $(\mathcal{PC})$ kernel criterion (`isPCKernel_weightedDistOrderKernel`), and ultraslow subdiffusion growth rates relative to $\log t$ (`subdiffusionMSD_ultraslowConj_isLittleO_log`, `subdiffusionMSD_ultraslowBaseConj_isLittleO_log`, `subdiffusionMSD_ultraslowPowerConj_isLittleO_log`).

Four source discrepancies in `arXiv:2101.07323v1` (Theorem 3.2, Example 3.5, Example 3.6, and Lemma 3.9) are formalized with explicit standard-axioms refutation theorems and adjusted formulations; see [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2101_07323.lean` — Root umbrella re-exporting all paper modules.
- `Papers/arxiv_2101_07323/Defs.lean` — Core $(\mathcal{PC})$, resolvent, Goldstein–Kac, subordinator, telegraph, and subdiffusion definitions.
- `Papers/arxiv_2101_07323/VolterraResolvent.lean` — Real integral scalar Volterra resolvents, uniqueness, and Hilbert resolvent identity.
- `Papers/arxiv_2101_07323/ComplexVolterraResolvent.lean` — Complex integral scalar Volterra resolvent existence and local integrability.
- `Papers/arxiv_2101_07323/PCKernelPositivity.lean` — Prüss positivity theorem for $(\mathcal{PC})$ pairs and resolvents $r_\eta$.
- `Papers/arxiv_2101_07323/PCKernelLaplace.lean` — Shifted $(\mathcal{PC})$ closure and Laplace transform identities for $r_\eta$ and $(1 * r_\eta)$.
- `Papers/arxiv_2101_07323/PCSubordinator.lean` — Hausdorff–Bernstein–Widder operational-time subordinator measure `pcSubordinatorLaw`, weak continuity, and moments.
- `Papers/arxiv_2101_07323/CompletelyMonotoneKernels.lean` — Completely monotone Sonine existence, resolvent monotonicity, fractional kernels $g_\beta$, and repaired Laplace composition lemma.
- `Papers/arxiv_2101_07323/UltraslowKernels.lean` — Kochubei pair, fractional-logarithmic pairs $(\phi_1^\delta, \psi_1^\delta)$, iterated-logarithm pairs $(\phi_n, \psi_n)$, and fractional iterated-logarithm pairs $(\phi_n^\delta, \psi_n^\delta)$.
- `Papers/arxiv_2101_07323/KacTelegraph.lean` — Classical Goldstein–Kac interior Bessel kernel, symmetry, probability law, and exact variance.
- `Papers/arxiv_2101_07323/KacTelegraphCharFun.lean` — Fourier characteristic function and Laplace transform of the classical Goldstein–Kac telegraph law.
- `Papers/arxiv_2101_07323/TelegraphProcess.lean` — Subordinated non-local telegraph law, genuine variance convolution/Volterra identities, and Fourier-mode PDE.
- `Papers/arxiv_2101_07323/TelegraphVariance.lean` — Karamata–Feller bridges, Theorem 3.2 variance asymptotics, and $\varrho_2 = 0$ sharpness witness.
- `Papers/arxiv_2101_07323/Subdiffusion.lean` — Section 4 $d$-dimensional subdiffusion law, Fourier-mode PDE, mean square displacement, weighted distributed-order kernels, and ultraslow regimes.
- `Papers/arxiv_2101_07323/ClassicalKernels.lean` — Exact Mittag-Leffler convolution identity, Kochubei Stieltjes integral, Example 3.4 two-term kernel, and Example 3.5 Mittag-Leffler weighted kernel with $\alpha \le \beta$ necessity witness.
- `Papers/arxiv_2101_07323/DistributedOrderKernels.lean` — Example 3.6 distributed-order kernels and Example 3.8 iterated distributed-order kernels $(\theta_n, \zeta_n)$.
- `Papers/arxiv_2101_07323/ClassicalExamples.lean` — Section 1 Mittag-Leffler telegraph variance and Examples 3.3–3.8 variance asymptotics, repairs, and refutations.
- `Papers/arxiv_2101_07323/IteratedLogExamples.lean` — Examples 3.12, 3.15, and 3.17 ultraslow variance asymptotics and main introduction synthesis theorems.
- `PaperLib/Analysis/Asymptotics/Tauberian/KaramataFeller.lean` — Reusable Karamata–Feller Tauberian and monotone density theorems on $(0, \infty)$.

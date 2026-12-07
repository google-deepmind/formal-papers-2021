# New Proofs of the Basel Problem using Stochastic Processes (`arXiv:2103.13249v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Uwe Hassler and Mehdi Hosseinkouchack, *New Proofs of the Basel Problem
using Stochastic Processes* (`arXiv:2103.13249v1`).

## Source & Attribution

* **Title**: New Proofs of the Basel Problem using Stochastic Processes
* **Authors**: Uwe Hassler (Goethe University Frankfurt) and Mehdi Hosseinkouchack (University of
  Mannheim)
* **Copyright**: Copyright © 2021 Uwe Hassler and Mehdi Hosseinkouchack (retained under the
  Creative Commons Attribution 4.0 International license)
* **Source**: <https://arxiv.org/abs/2103.13249> (formalized version: `arXiv:2103.13249v1`,
  2021-03-24)
* **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Disclaimer of Warranties**: The original paper is provided on an "as-is" and "as-available"
  basis without representations or warranties of any kind, as set forth in Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
* **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2103_13249/`,
  `Papers/arxiv_2103_13249.lean`, and `README.md` are an AI-generated formalization adapted from
  `arXiv:2103.13249v1` by translating and proving its mathematical definitions, lemmas, and
  theorems in Lean 4 (including the typographical repair and hypothesis clarifications documented
  under `## Formalization Notes` below). No endorsement by or affiliation with Uwe Hassler, Mehdi
  Hosseinkouchack, or their institutions is implied.

## Mathematical Scope & Non-Circularity

* **Strict independence from pre-existing $\zeta(2)$ evaluations**: Neither
  `Mathlib.NumberTheory.ZetaValues` nor any pre-existing evaluation of $\sum_{k=1}^\infty k^{-2}$
  or $\zeta(2)$ is imported anywhere in the transitive dependency cone of
  `Papers.arxiv_2103_13249`. All five proofs of $\sum_{k=1}^\infty k^{-2} = \frac{\pi^2}{6}$ and
  `riemannZeta 2 = (π : ℂ) ^ 2 / 6` (Estermann's elementary proof in Section 3, Proofs 1–3 via
  Wiener, demeaned Wiener, and detrended Wiener Karhunen–Loève expansions in Section 4, and the
  Brownian bridge proof in Section 5) derive $\zeta(2) = \frac{\pi^2}{6}$ from first principles.
* **Convergence modes in Section 4**: For a general centered quadratic-mean continuous Gaussian
  process $X$ on $[0, 1]$ (`Basel13.tex`, lines 119–143), the Karhunen–Loève series
  $X(t) = \sum_{j=1}^\infty \lambda_j^{-1/2} f_j(t) Z_j$ is proved in quadratic mean (`Lp ℝ 2 P`)
  uniformly in $t \in [0, 1]$ (`Papers.arxiv_2103_13249.hasSum_karhunenLoeve` and
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve`), the diagonal variance expansion
  $k(t, t) = \sum_{j=1}^\infty f_j^2(t) / \lambda_j$ is proved uniformly on $[0, 1]$
  (`Papers.arxiv_2103_13249.hasSum_karhunenLoeve_var` and
  `Papers.arxiv_2103_13249.tendstoUniformly_karhunenLoeve_var`), and Itô and Nisio's (1968)
  almost-sure uniform sample-path convergence (`Basel13.tex`, lines 137–139) is proved for
  continuous-path Gaussian processes (`ProbabilityTheory.ae_tendstoUniformly_pnat_of_indepFun_isGaussianProcess`
  in `PaperLib/Probability/Gaussian/ItoNisioConvergence.lean`,
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve`, and the concrete instantiations
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve_unitWiener`,
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve_unitDemeanedWiener`,
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve_unitDetrendedWiener`, and
  `Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve_unitBrownianBridge`).

## Section-to-Module Mapping

| Paper section (`Basel13.tex`) | Lean module | Main formalized results (`Papers.arxiv_2103_13249.*`) |
| :--- | :--- | :--- |
| Section 2 (`lines 69–80`): Mengoli's telescoping series, Jakob Bernoulli's Propositions XV–XVI, and Euler's theorem | [`HistoricalSeries.lean`](Papers/arxiv_2103_13249/HistoricalSeries.lean) | `mengoliPartialSum_eq`, `tendsto_mengoliPartialSum`, `hasSum_mengoli`, `summable_one_div_nat_add_one_sq`, `tsum_one_div_nat_add_one_sq_le_two`, `riemannZeta_two_re_le_two`, `tendsto_harmonicPartialSum_atTop`, `not_summable_one_div_nat_add_one` |
| Section 3 (`lines 85–116`): Nicolaus Bernoulli (1738), Estermann (1947), Eq. (1), and Eq. (2) | [`HistoricalSeries.lean`](Papers/arxiv_2103_13249/HistoricalSeries.lean) | `tendsto_leibnizPartialSum`, `abs_estermannRemainder_le`, `tendsto_estermannRemainder`, `hasSum_one_div_odd_sq`, `tendsto_bernoulliRemainder`, `tsum_one_div_nat_add_one_sq_sub_quarter`, `hasSum_basel_of_hasSum_odd_sq`, `riemannZeta_two_of_hasSum_basel`, `riemannZeta_two_estermann` |
| Section 4 (`lines 119–143`): Karhunen–Loève (Eq. (3)), Itô–Nisio a.s. uniform convergence, and Mercer variance (Eq. (4)) expansions | [`KarhunenLoeveExpansion.lean`](Papers/arxiv_2103_13249/KarhunenLoeveExpansion.lean) | `processCovKernel`, `posSemidef_processCovKernel`, `klCoord`, `hasLaw_klCoord`, `iIndepFun_klCoord`, `hasSum_karhunenLoeve`, `tendstoUniformly_karhunenLoeve`, `ae_tendstoUniformly_karhunenLoeve`, `hasSum_karhunenLoeve_var`, `tendstoUniformly_karhunenLoeve_var`, `exists_karhunenLoeve_expansion` |
| Section 4 (`lines 145–159`) & Section 5 (`lines 199–200`): $W$, $W^\mu$, $W^\tau$, Brownian bridge, and kernels $k$, $k^\mu$, $k^\tau$, $k^{\mathrm{br}}$ | [`KarhunenLoeveProcesses.lean`](Papers/arxiv_2103_13249/KarhunenLoeveProcesses.lean) | `unitWiener`, `unitDemeanedWiener`, `unitDetrendedWiener`, `unitBrownianBridge`, `IsBrownianReal.processCovKernel_unitDemeanedWiener`, `IsBrownianReal.processCovKernel_unitDetrendedWiener`, `IsBrownianReal.ae_continuous_unitWiener`, `IsBrownianReal.ae_continuous_unitDemeanedWiener`, `IsBrownianReal.ae_continuous_unitDetrendedWiener`, `IsBrownianReal.ae_continuous_unitBrownianBridge`, `exists_wiener_karhunenLoeve_processes_witness` |
| Section 4 Lemma (`lines 164–178`) & Section 5 (`lines 199–200`): $J_{3/2}$ roots $z_{3/2, n}$, eigenvalues, eigenfunctions, and orthonormality | [`Eigenmodes.lean`](Papers/arxiv_2103_13249/Eigenmodes.lean) | `besselJ_three_halves_eq`, `besselRoot32`, `sin_eq_mul_cos_iff_exists_besselRoot32`, `orthonormal_wienerEigenfunMap`, `orthonormal_demeanedEigenfunMap`, `orthonormal_detrendedEigenfunMap`, `orthonormal_bridgeEigenfunMap` |
| Section 4 (`lines 132–137`, `164–178`) & Section 5 (`lines 199–200`): Fredholm equations, spectral completeness, `L²` bases, and $j = 2$ note | [`FredholmCompleteness.lean`](Papers/arxiv_2103_13249/FredholmCompleteness.lean) | `fredholm_wienerEigenfun`, `fredholm_demeanedEigenfun`, `fredholm_detrendedEigenfun`, `fredholm_bridgeEigenfun`, `wienerHilbertBasis`, `demeanedCosineHilbertBasis`, `detrendedLegendreHilbertBasis`, `bridgeHilbertBasis`, `not_fredholm_literalDetrendedModeTwo` |
| Section 4 (`lines 185–195`) & Section 5 (`lines 199–200`): Concrete Karhunen–Loève expansions and four stochastic Basel proofs | [`BaselProofs.lean`](Papers/arxiv_2103_13249/BaselProofs.lean) | `ae_tendstoUniformly_karhunenLoeve_unitWiener`, `ae_tendstoUniformly_karhunenLoeve_unitDemeanedWiener`, `ae_tendstoUniformly_karhunenLoeve_unitDetrendedWiener`, `ae_tendstoUniformly_karhunenLoeve_unitBrownianBridge`, `riemannZeta_two_wienerKL`, `riemannZeta_two_demeanedWienerKL`, `riemannZeta_two_detrendedWienerKL`, `riemannZeta_two_brownianBridgeKL` |

## Formalization Notes

### 1. Omitted superscript $\tau$ on $\lambda_j^\tau$ in the even-index detrended Wiener eigenfunctions

* **Compiled source location (`arXiv:2103.13249v1`)**: Section 4, Lemma (`Basel13.tex`, lines
  174–177).
* **Statement in `arXiv:2103.13249v1`**: After defining the standard Wiener eigenvalues
  $\lambda_j = (j - 1/2)^2 \pi^2$ and the detrended Wiener eigenvalues
  $\lambda_j^\tau = 4 z_{3/2, j/2}^2$ for even $j = 2n$ (`Basel13.tex`, lines 166–167), lines
  174–177 state for even $j = 2n$:
  $$f_j^\tau(t) = (-1)^{(j+2)/2} \sqrt{\Lambda_j} \sin\!\left(\sqrt{\lambda_j}(t - 1/2)\right),
    \qquad \Lambda_j = 2 \left(\sin \frac{\sqrt{\lambda_j}}{2}\right)^{-2},$$
  writing $\lambda_j$ without the superscript $\tau$ (citing Hosseinkouchack and Hassler, 2016,
  eq. (22) and Remark 2).
* **Mathematical observation**: For the detrended Wiener kernel $k^\tau(s, t)$ (`Basel13.tex`,
  line 157), $\int_0^1 t \, k^\tau(s, t) \, \mathrm{d}t = 0$ for every $s \in [0, 1]$, so every
  continuous solution of the Fredholm equation
  $f(t) = \lambda \int_0^1 k^\tau(s, t) f(s) \, \mathrm{d}s$ on $[0, 1]$ is orthogonal to linear
  trends ($\int_0^1 t f(t) \, \mathrm{d}t = 0$). Under the literal reading with unsuperscripted
  $\lambda_2 = \frac{9}{4}\pi^2$ ($\sqrt{\lambda_2} = \frac{3\pi}{2}$ and $\Lambda_2 = 4$), the
  resulting function at $j = 2$ is
  $$f_{\mathrm{lit}}(t) = 2 \sin\!\left(\frac{3\pi}{2}\left(t - \frac{1}{2}\right)\right).$$
  Direct integration on $[0, 1]$ gives
  $$\int_0^1 t \, f_{\mathrm{lit}}(t) \, \mathrm{d}t
    = \frac{2\sqrt{2}\,(4 + 3\pi)}{9\pi^2} > 0 \quad \text{and} \quad
    \int_0^1 f_{\mathrm{lit}}(t)^2 \, \mathrm{d}t = 2 + \frac{4}{3\pi} \neq 1,$$
  so $f_{\mathrm{lit}}$ neither satisfies the Fredholm integral equation of $k^\tau$ for any
  $\lambda \in \mathbb{R}$ nor has unit $L^2([0, 1])$ norm. Notice that Proof 3 (`Basel13.tex`,
  lines 194–195) only uses $f_{2n}^\tau(1/2) = 0$, which holds because $\sin(0) = 0$.
* **Lean counterexample on `detrendedWienerKernel`**:
  * [`Papers.arxiv_2103_13249.literalDetrendedModeTwo`](Papers/arxiv_2103_13249/FredholmCompleteness.lean) and
    [`Papers.arxiv_2103_13249.literalDetrendedModeTwo_eq`](Papers/arxiv_2103_13249/FredholmCompleteness.lean): literal
    $j = 2$ function using `wienerEigenvalue 2`.
  * [`Papers.arxiv_2103_13249.integral_eq_zero_and_integral_mul_eq_zero_of_fredholm_detrendedWienerKernel`](Papers/arxiv_2103_13249/FredholmCompleteness.lean):
    every continuous Fredholm solution for `detrendedWienerKernel` on $[0, 1]$ satisfies
    $\int_0^1 f(t) \, \mathrm{d}t = 0$ and $\int_0^1 t f(t) \, \mathrm{d}t = 0$.
  * [`Papers.arxiv_2103_13249.integral_mul_literalDetrendedModeTwo_ne_zero`](Papers/arxiv_2103_13249/FredholmCompleteness.lean),
    [`Papers.arxiv_2103_13249.not_fredholm_literalDetrendedModeTwo`](Papers/arxiv_2103_13249/FredholmCompleteness.lean),
    and
    [`Papers.arxiv_2103_13249.integral_sq_literalDetrendedModeTwo_ne_one`](Papers/arxiv_2103_13249/FredholmCompleteness.lean):
    proof that `literalDetrendedModeTwo` is not orthogonal to $t$, satisfies the Fredholm equation
    for no $\lambda \in \mathbb{R}$, and fails unit $L^2([0, 1])$ normalization.
* **Repaired statement and downstream proofs in Lean**: Restoring the superscript $\tau$ so that
  $\Lambda_j = 2 \left(\sin \frac{\sqrt{\lambda_j^\tau}}{2}\right)^{-2}$ and
  $f_j^\tau(t) = (-1)^{(j+2)/2} \sqrt{\Lambda_j} \sin\!\left(\sqrt{\lambda_j^\tau}(t - 1/2)\right)$
  for even $j = 2n$ (`Papers.arxiv_2103_13249.detrendedNormFactor` and
  `Papers.arxiv_2103_13249.detrendedEigenfun` in [`Eigenmodes.lean`](Papers/arxiv_2103_13249/Eigenmodes.lean)), the
  family $(f_j^\tau)_{j \in \mathbb{N}_+}$ is $L^2([0, 1])$-orthonormal
  ([`Papers.arxiv_2103_13249.orthonormal_detrendedEigenfunMap`](Papers/arxiv_2103_13249/Eigenmodes.lean)), satisfies the
  Fredholm equation $f_j^\tau(t) = \lambda_j^\tau \int_0^1 k^\tau(s, t) f_j^\tau(s) \, \mathrm{d}s$
  on $[0, 1]$
  ([`Papers.arxiv_2103_13249.fredholm_detrendedEigenfun`](Papers/arxiv_2103_13249/FredholmCompleteness.lean)), spans
  $(\ker T_{k^\tau})^\perp$
  ([`Papers.arxiv_2103_13249.hilbertSchmidtIntegralCLM_detrendedWienerKernelMap_eq_zero_of_ortho`](Papers/arxiv_2103_13249/FredholmCompleteness.lean)
  and [`Papers.arxiv_2103_13249.detrendedLegendreHilbertBasis`](Papers/arxiv_2103_13249/FredholmCompleteness.lean)), and
  yields the Karhunen–Loève expansions and Proof 3 evaluation of $\zeta(2)$ in
  [`BaselProofs.lean`](Papers/arxiv_2103_13249/BaselProofs.lean).

### 2. Orthonormal $L^2([0, 1])$-basis remark for positive semidefinite kernels

* **Compiled source location (`arXiv:2103.13249v1`)**: Section 4 (`Basel13.tex`, lines 120,
  135–137).
* **Context & mathematical observation**: Section 4 assumes a positive definite covariance kernel
  $k$ and remarks that the Fredholm eigenfunctions $\{f_j\}_{j \in \mathbb{N}}$ form an
  orthonormal basis of $L^2([0, 1])$. While this holds for the strictly positive definite Wiener
  and Brownian bridge kernels $k$ and $k^{\mathrm{br}}$, the demeaned and detrended Wiener kernels
  $k^\mu$ and $k^\tau$ treated later in Section 4 are only positive semidefinite, with nontrivial
  integral-operator kernels $\ker T_{k^\mu} = \operatorname{span}\{1\}$ and
  $\ker T_{k^\tau} = \operatorname{span}\{1, t\}$. Consequently, $\{f_j^\mu\}$ and $\{f_j^\tau\}$
  span $(\ker T_{k^\mu})^\perp$ and $(\ker T_{k^\tau})^\perp$ rather than all of $L^2([0, 1])$.
* **Formalization in Lean**: The general Karhunen–Loève and Mercer theorems in
  [`KarhunenLoeveExpansion.lean`](Papers/arxiv_2103_13249/KarhunenLoeveExpansion.lean) are proved for arbitrary continuous
  positive semidefinite kernels, directly covering $k^\mu$ and $k^\tau$. Full $L^2([0, 1])$
  completeness is proved under the sharp injectivity condition $\ker T_k = \{0\}$ in
  [`Papers.arxiv_2103_13249.exists_karhunenLoeve_hilbertBasis_of_ker_eq_bot`](Papers/arxiv_2103_13249/KarhunenLoeveExpansion.lean),
  while [`FredholmCompleteness.lean`](Papers/arxiv_2103_13249/FredholmCompleteness.lean) proves the exact orthogonal
  complements (`orthogonal_range_demeanedEigenfunMap`, `orthogonal_range_detrendedEigenfunMap`)
  and constructs the completed $L^2([0, 1])$ Hilbert bases (`demeanedCosineHilbertBasis`,
  `detrendedLegendreHilbertBasis`).

### 3. Sample-path continuity hypothesis for Itô–Nisio almost-sure uniform convergence

* **Compiled source location (`arXiv:2103.13249v1`)**: Section 4 (`Basel13.tex`, lines 119–120,
  137–139).
* **Context & mathematical observation**: Section 4 states quadratic-mean continuity of the
  centered Gaussian process $X$ on $[0, 1]$ before citing Itô and Nisio (1968) for almost-sure
  uniform convergence of the Karhunen–Loève partial sums $\sum_{j=1}^N \lambda_j^{-1/2} f_j(t) Z_j$
  to $X(t)$. Because quadratic-mean continuity alone does not ensure that a given version of $X$
  has continuous sample paths (and pathwise uniform convergence in $C([0, 1], \mathbb{R})$
  requires almost surely continuous trajectories), an explicit sample-path continuity hypothesis
  is needed for the general theorem.
* **Formalization in Lean**:
  [`Papers.arxiv_2103_13249.ae_tendstoUniformly_karhunenLoeve`](Papers/arxiv_2103_13249/KarhunenLoeveExpansion.lean) takes
  the explicit almost-sure sample-path continuity hypothesis `hpath`, which is discharged for all
  four concrete processes ($W$, $W^\mu$, $W^\tau$, and the Brownian bridge) via `IsBrownianReal`
  in [`KarhunenLoeveProcesses.lean`](Papers/arxiv_2103_13249/KarhunenLoeveProcesses.lean) and
  [`BaselProofs.lean`](Papers/arxiv_2103_13249/BaselProofs.lean) (`ae_tendstoUniformly_karhunenLoeve_unitWiener`,
  `ae_tendstoUniformly_karhunenLoeve_unitDemeanedWiener`,
  `ae_tendstoUniformly_karhunenLoeve_unitDetrendedWiener`, and
  `ae_tendstoUniformly_karhunenLoeve_unitBrownianBridge`).

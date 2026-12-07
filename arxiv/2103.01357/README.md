# Posterior Consistency for the Spectral Density of Non-Gaussian Stationary Time Series

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yifu Tang, Claudia Kirch, Jeong Eun Lee, and Renate Meyer**,
*"Posterior consistency for the spectral density of non-Gaussian stationary time series"*
(`arXiv:2103.01357v3`).

## Scope & Foundations

All mathematical definitions, propositions, lemmas, and theorems in `arXiv:2103.01357v3`
(`JTSA_arxiv.tex`) are formalized and proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General posterior consistency (`Section 2` & `Appendix A`)**: pseudo-posterior ratio and
  normalized posterior measure (`(2.1)`), `Assumptions21`--`Assumptions23`, `lemma_A1`--`lemma_A4`,
  and `thm_2_1_posteriorProb` / `thm_2_1_posteriorMeasure` (`Theorem 2.1`).
- **Corrected Whittle proxy likelihood & regularity (`Sections 3.1--3.2`)**: remote-past
  ergodicity (`IsRegularProcess`, `(3.1)`), strict positivity of $\varphi_0$ (`(3.2)`), stationary
  autocovariance Toeplitz matrices, frequency-grid correction matrices $C_n(\varphi)$, the
  corrected Whittle likelihood (`(3.3)`), and the classical Whittle specialization when
  $\varphi_{\mathrm{par}}$ is constant.
- **Lipschitz parameter space & Bernstein--Kantorovich theory (`Section 3.3` & `Appendix B`)**:
  extended and real-valued Lipschitz constants and norms on $C([0, 1], \mathbb{R})$, compactness of
  `ParamSpace m M` (`(3.4)`) under the supremum metric (`Proposition 3.1`),
  reciprocal/fractional-power/product Lipschitz calculus (`Proposition B.1`), Bernstein--Beta
  uniform and Lipschitz bounds (`Proposition B.2`), and $O(n^{-1/2})$ uniform as well as $C^1$
  Lipschitz-norm convergence of Kantorovich--Bernstein approximations (`Proposition B.3`).
- **Bernstein--Dirichlet process prior positivity (`Section 3.4` & `Appendix C`)**:
  partition weights on $[0, 1]$, pre-smoothed spectral density prior
  $\varphi(x) = \tau b(x; K, G)\varphi_{\mathrm{par}}^\delta(x)$ (`(3.5)`--`(3.6)`),
  `Assumption31` (`Assumption 3.1`), `remark_3_1_a` (unnumbered `Remark (a)` in Section 3.4),
  `proposition_3_2` (`Proposition 3.2`, `(3.7)`), and the continuously differentiable variant
  `proposition_3_2_of_C1` (unnumbered `Remark (b)` in Section 3.4).
- **Main posterior consistency theorem (`Section 3.5` & `Section 5`)**:
  verification of `Assumptions21`--`Assumptions23` for the corrected Whittle proxy model via
  Szegő's limit theorem (`(5.1)`--`(5.2)`), Yaskov's quadratic-form law of large numbers, and
  Davidson's uniform law of large numbers (`(5.3)`), culminating in `thm_3_1_posteriorProb` and
  `thm_3_1_posteriorMeasure` (`Theorem 3.1`).
- **Time-series examples (`Section 4`)**:
  strong mixing implies regularity (`isRegularProcess_of_isStrongMixing`, Bradley Theorem 2.14),
  the Cantor-innovation MA(1) spectral density (`Section 4.1`), and the piecewise-linear
  spectral density $\varphi(x) = \pi |x| + \pi / 2$ (`Section 4.2`, `(4.1)`) with its exact cosine
  Fourier series, autocovariances, and divergence
  $\sum_{h \in \mathbb{Z}} |h|^\alpha |\gamma_0(h)| = \infty$ for all $\alpha > 1$.

Empirical simulation plots and MCMC software benchmarks in Section 4 (`Figures 1--4`) are
numerical illustrations rather than mathematical theorems and are outside the formal theorem
statements.

## Module Map

| Module | Paper Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2103_01357.GeneralConsistency` | Section 2, Appendix A | `posteriorProb`, `posteriorMeasure`, `Assumptions21`--`Assumptions23`, `lemma_A1`--`lemma_A4`, `thm_2_1_posteriorProb`, `thm_2_1_posteriorMeasure` |
| `Papers.arxiv_2103_01357.ParameterSpace` | Section 3.3, Appendix B | `lipNorm`, `ParamSpace`, `proposition_3_1`, `proposition_B_1_a_inv`, `proposition_B_1_a_rpow`, `proposition_B_1_b`, `proposition_B_2_a`, `proposition_B_2_b`, `proposition_B_3_a`, `proposition_B_3_b`, `proposition_B_3_c` |
| `Papers.arxiv_2103_01357.CorrectedWhittle` | Sections 3.1--3.2, Section 5 | `autocovSeq`, `autocovMat`, `TimeSeriesAssumptions`, `WorkingModelAssumptions`, `workingCovMat`, `correctionMat`, `correctedWhittleDensity`, `logCorrectedWhittle_eq`, `correctedWhittleProxy`, `limitRateH` |
| `Papers.arxiv_2103_01357.WhittleAssumptions` | Section 5 | `tendsto_neg_div_card_expect_logCorrectedWhittle`, `assumptions21_correctedWhittle`, `assumptions22_correctedWhittle`, `assumptions23_correctedWhittle` |
| `Papers.arxiv_2103_01357.PriorPositivity` | Section 3.4, Appendix C | `bernsteinDirichletSpectral`, `implicitSpectralPrior`, `restrictedSpectralPrior`, `BernsteinDirichletPrior`, `Assumption31`, `remark_3_1_a`, `proposition_3_2`, `proposition_3_2_of_C1` |
| `Papers.arxiv_2103_01357.PosteriorConsistency` | Sections 3.5, 4, 5 | `thm_3_1_posteriorProb`, `thm_3_1_posteriorMeasure`, `IsStrongMixing`, `isRegularProcess_of_isStrongMixing`, `cantorMA1SpectralDensity`, `piecewiseLinearSpectralDensity`, `piecewiseLinearAutocov`, `not_summable_rpow_mul_piecewiseLinearAutocov` |

Supporting reusable prerequisites in `PaperLib/`:

- `PaperLib.Analysis.Fourier.BernsteinSeries` — cosine Fourier series on $[0, 1]$ and
  even-reflection Wiener algebra membership for Lipschitz functions.
- `PaperLib.Analysis.Toeplitz.{RealDFT,WienerSzego,SzegoLimit}` — real discrete Fourier
  transform, circulant approximations, Wiener--Szegő positivity, and Szegő trace and
  log-determinant limit theorems.
- `PaperLib.Statistics.TimeSeries.{WeightedLLN,SchurMasks,QuadraticFormBilinear,YaskovQuadraticLLN}`
  — stationary processes, past tail $\sigma$-algebras, and Yaskov's in-probability law of large
  numbers for quadratic forms.

## Formalization Notes

- **Dirichlet-process full-support condition (`BernsteinDirichletPrior.base_bin_pos`)**:
  Section 3.4 specifies only that the base measure $G_0$ of the Dirichlet process is a probability
  distribution function on $[0, 1]$, while the proof of Proposition 3.2 in Appendix C invokes full
  support of the Dirichlet process across all partition bins so that every open neighborhood of
  positive Bernstein weight vectors receives positive prior probability. The formalization makes
  this standard regularity assumption explicit via the field
  `BernsteinDirichletPrior.base_bin_pos : ∀ k ≥ 1, ∀ i : Fin k, 0 < α_base.real (dpBin k i)`
  (inherited by `proposition_3_2`, `proposition_3_2_of_C1`, and `thm_3_1_posteriorProb` /
  `thm_3_1_posteriorMeasure`), which holds for every full-support base measure on $[0, 1]$ and is
  necessary for Proposition 3.2.
- **Left-endpoint bin convention (`dpBin k 0 = [0, 1/k]`)**:
  Section 3.4 writes the partition weights as $w_{j,K}(G) = G\left(\frac{j-1}{K}, \frac{j}{K}\right]$
  for $j = 1, \dots, K$, which omits the endpoint $0$ if $G$ has an atom there. To ensure the $k$
  bins always partition $[0, 1]$ with weights summing to $1$, the formalization defines
  `dpBin k 0 = [0, 1/k]` and `dpBin k i = (i/k, (i+1)/k]` for $i \ge 1$.
- **Minor notation and algebraic adjustments in Theorem 3.1 and Section 5**:
  In Theorem 3.1, the limit index written as $t \to \infty$ is formalized as $n \to \infty$. In
  Section 5, several local intermediate constants are tightened to exact values in the Lean proofs
  without affecting any theorem statement: the determinant upper bound in the verification of
  Assumption 2.1 carries the dimension exponent $m^{-n}$ (rather than $m^{-1}$); in the
  verification of Assumption 2.3, the Lipschitz constant for $l_n^{(1)}(\varphi)$ is $1/m$ (rather
  than $1/(2m)$, accounting for all $n$ frequency-grid entries), the Toeplitz inverse spectral norm
  bound reflects the $2\pi$ rescaling factor as $\|\Gamma_{\mathrm{par}}^{-1}\|_s \le
  (2\pi\beta_{\mathrm{par}})^{-1}$, and $\|C_n(\varphi)\|_s \le
  m^{-1/2}\|\varphi_{\mathrm{par}}^{1/2}\|_\infty$ (rather than $m^{-1}$), yielding the
  corresponding $m^{-2}$ factor in the Lipschitz bound for $l_n^{(2)}$.

## Source & Attribution

- **Title**: *Posterior consistency for the spectral density of non-Gaussian stationary time series*
- **Authors / Creators**: Yifu Tang, Claudia Kirch, Jeong Eun Lee, Renate Meyer
- **Copyright Notice**: Copyright © 2021 Yifu Tang, Claudia Kirch, Jeong Eun Lee, Renate Meyer.
- **Source & Identifier**: https://arxiv.org/abs/2103.01357 (`arXiv:2103.01357v3`)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind in accordance with
  Section 5 of the Creative Commons Attribution 4.0 International Public License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: This Lean 4 formalization and accompanying documentation
  are an AI-generated adaptation translated and formalized from the original preprint
  (`arXiv:2103.01357v3`), with no prior modifications recorded.
- **Non-Endorsement Notice**: No endorsement by the original authors or licensors is implied.

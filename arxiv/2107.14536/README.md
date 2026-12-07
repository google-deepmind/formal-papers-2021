# Diophantine Inequalities of Fractional Degree (`arXiv:2107.14536v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Constantinos Poulias, *Diophantine Inequalities of Fractional
Degree*, *Mathematika* (2021), `arXiv:2107.14536v1`, exported from
[Papers/arxiv_2107_14536.lean](Papers/arxiv_2107_14536/) strictly inside
`namespace Papers.arxiv_2107_14536` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record mathematical claims in the compiled source preprint Constantinos Poulias,
*Diophantine Inequalities of Fractional Degree*, `arXiv:2107.14536v1`
(`main.tex`), that do not hold as stated under the paper's
standing assumptions, together with compiling Lean 4 counterexamples on genuine carriers and sharp
amended theorems proved in `Papers.arxiv_2107_14536`.

### 1. Minor-Arc Supremum Exponent in Lemma 4.2 / Equation `(4.3)`

- **Source location**: `main.tex`, lines 919–924 (Lemma 4.2, eq. `(4.3)`, `arXiv:2107.14536v1`).
- **Source claim**: Under $\theta > 2$ non-integral and $\lambda_i \ne 0$, Lemma 4.2 asserts that for
  every fixed $\varepsilon > 0$,
  $$\sup_{\alpha \in \mathfrak{m}^+} |f_i(\alpha)| \ll P^{1 - 4^{-\theta} + \varepsilon},$$
  where $\mathfrak{m}^+ = [P^{-\theta + \delta_0}, P^\omega)$ and $\delta_0 = 4^{-\theta}$.
- **Note**: In van der Corput's higher-derivative test (`Lemma 4.1`), on a
  dyadic block $(X, 2X] \subseteq [1, P]$ at the lower endpoint $\alpha = P^{-\theta + \delta_0}$,
  the second term $F^{-1} X = (|\lambda_i| \alpha)^{-1} X^{1 - \theta}$ dominates near $X \asymp
  P^{1 - \delta_0 / \theta}$, not $X \asymp P^{1 - \delta_0}$ (an omitted $1/\theta$ factor when
  solving $X^\theta \alpha \asymp 1$). By Euler–Maclaurin comparison with the oscillatory integral
  $\upsilon(\lambda_i \alpha; P) = \int_0^P e(\lambda_i \alpha \gamma^\theta)\,d\gamma$,
  $|f(\lambda_i \alpha; P)|$ is actually of exact order $P^{1 - 4^{-\theta}/\theta}$ at $\alpha =
  P^{-\theta + 4^{-\theta}} \in \mathfrak{m}^+$, exceeding $P^{1 - 4^{-\theta} + \varepsilon}$
  whenever $\varepsilon < 4^{-\theta}(1 - 1/\theta)$.
- **Formal refutation (`Papers/arxiv_2107_14536/MinorArcCounterexample.lean`)**:
  - `exists_minorArcsPos_gt_delta0_bound` and `not_fracExpSum_minorArcs_delta0_bound`: for every
    $\theta > 2$, $\lambda \ne 0$, and $\varepsilon < 4^{-\theta}(1 - 1/\theta)$, no constant $C$
    satisfies $|f(\lambda \alpha; P)| \le C P^{1 - 4^{-\theta} + \varepsilon}$ for all $P \ge 1$
    and $\alpha \in \mathfrak{m}^+$.
  - `not_fracExpSum_minorArcs_delta0_bound_five_halves`: concrete refutation at $\theta = 5/2$,
    $\lambda = 1$, and $\varepsilon = 1/160 < 3/160 = 4^{-5/2}(1 - 2/5)$.
- **Adjusted formulation (`Papers/arxiv_2107_14536/MinorArcBounds.lean`)**:
  - `norm_fracExpSum_minorArcsPos_le_log`: proves the sharp bound
    $|f(\lambda \alpha; P)| \le C (1 + \log P) P^{1 - 4^{-\theta}/\theta}$ uniformly on
    $\mathfrak{m}^+$ for $P \ge 1$.
  - `norm_fracExpSum_minorArcsPos_le` and `norm_fracExpSum_minorArcs_le`: deduce the power-saving
    bounds $O_\varepsilon(P^{1 - 4^{-\theta}/\theta + \varepsilon})$ on $\mathfrak{m}^+$ and
    $\mathfrak{m}$, which suffice unchanged for Lemma 4.3 (`MinorArcIntegrals.lean`) and Theorems
    1.1–1.3 and 1.5.

### 2. `[0, |\lambda_s|]` Truncation of the Slice Integral in `(6.9)` vs. Lemma 6.1

- **Source location**: `main.tex`, lines 1116–1123 (eq. `(6.9)`)
  and lines 1156–1161 (Lemma 6.1, `arXiv:2107.14536v1`).
- **Source claim**: Equation `(6.9)` defines
  $$\Psi(\widetilde{\beta}) = \begin{cases} \Psi_0(\widetilde{\beta}) & \text{if } \widetilde{\beta} \in [0, |\lambda_s|], \\ 0 & \text{otherwise}, \end{cases}$$
  (explicitly remarking at `main.tex:1123` that $\Psi$ is discontinuous at $\widetilde{\beta} = 0$
  and $|\lambda_s|$), while `(6.10)`–`(6.11)` treat $\Psi$ as the Fourier transform partner of
  $\Phi$ everywhere on $\mathbb{R}$ and **Lemma 6.1** asserts $\Psi(\widetilde{\beta}) - \Psi(0)
  \ll \tau P^{-\theta}$ for all $|\widetilde{\beta}| < \tau P^{-\theta}$.
- **Note**: Because $\beta_s = \widetilde{\beta} - \sum_{i=1}^{s-1} \sigma_s
  \sigma_i \beta_i$ ranges over $[0, |\lambda_s|]$, the variable $\widetilde{\beta} = \beta_s +
  \sum_{i=1}^{s-1} \sigma_s \sigma_i \beta_i$ naturally takes both positive and negative values across
  $[-\sum_{i=1}^s |\lambda_i|, \sum_{i=1}^s |\lambda_i|]$. Artificially truncating $\Psi_0$ outside
  $[0, |\lambda_s|]$ forces $\Psi(\widetilde{\beta}) = 0$ for all $\widetilde{\beta} < 0$, creating a
  fixed jump discontinuity of height $\Psi_0(0) = C(s, \theta; \boldsymbol{\lambda}) > 0$ at
  $\widetilde{\beta} = 0$, so `(6.10)`–`(6.11)` and Lemma 6.1 do not hold as written for every
  $\widetilde{\beta} \in (-\tau P^{-\theta}, 0)$.
- **Formal refutation (`Papers/arxiv_2107_14536/SingularSliceFourier.lean`)**:
  - `not_truncatedSingularSlice_lipschitz`: under all standing assumptions ($\theta > 2$,
    $s > 2\theta$, $\lambda_i \ne 0$ indefinite, $\tau > 0$), proves that `truncatedSingularSlice`
    violates Lemma 6.1 at $\widetilde{\beta} = -(\tau/2) P^{-\theta}$.
  - `truncatedSingularSlice_counterexample_concrete`: concrete witness at $\theta = 5/2$, $s = 6$,
    $\boldsymbol{\lambda} = (1, -1, -1, -1, -1, -1)$, $\tau = 1$, proving
    $C(5/2, 6; \boldsymbol{\lambda}) > 0$ while the Lipschitz bound fails.
- **Adjusted formulation (`Papers/arxiv_2107_14536/SingularSlice.lean`,
  `Papers/arxiv_2107_14536/SingularSliceFourier.lean`)**:
  - Replacing the truncated `(6.9)` definition by the untruncated slice integral
    `singularSliceIntegral` ($\Psi_0$ over $\mathcal{U}(\widetilde{\beta})$) makes $\Psi_0$ globally
    continuous (`continuous_singularSliceIntegral`), compactly supported in
    $[-\sum_{i=1}^s |\lambda_i|, \sum_{i=1}^s |\lambda_i|]$ (`singularSliceIntegral_eq_zero_of_abs_gt`),
    and exact for Fubini slicing `(6.10)` (`prod_oscApprox_eq_fourier_singularSliceIntegral`),
    Fourier inversion `(6.11)` (`singularSliceIntegral_eq_fourierInv`), and Lemma 6.1
    (`abs_singularSliceIntegral_sub_zero_le`, `abs_singularSliceIntegral_sub_zero_lt_bound`),
    preserving Theorems 1.1 and 1.2 cleanly.

## Source & Attribution

- **Title**: *Diophantine inequalities of fractional degree*
- **Author(s)**: Constantinos Poulias
- **Copyright**: Copyright © 2021 Constantinos Poulias (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.14536 (`arXiv:2107.14536v1`); DOI: https://doi.org/10.1112/mtk.12112; *Mathematika* (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Target source version: `arXiv:2107.14536v1`, `main.tex`.)*

## Theorem-to-Lean Correspondence

| Paper Result | Reference | Lean 4 Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| **Theorem 1.1** (Homogeneous indefinite asymptotic) | Theorem 1.1, (1.3) | `diophantineBoxCount_asymptotic`, `tendsto_diophantineBoxCount_div_pow`, `exists_diophantineBoxCount_ge_mul_pow`, `infinite_fracPoly_abs_lt`, `exists_fracPoly_abs_lt` | `IndefiniteAsymptotics.lean` |
| **Theorem 1.2** (Inhomogeneous indefinite asymptotic) | Theorem 1.2 | `inhomogBoxCount_asymptotic`, `tendsto_inhomogBoxCount_div_pow`, `exists_inhomogBoxCount_ge_mul_pow`, `infinite_inhomog_fracPoly_abs_lt`, `exists_inhomog_fracPoly_abs_lt` | `IndefiniteAsymptotics.lean` |
| **Theorem 1.3** (Positive-definite representation asymptotic) | Theorem 1.3 | `definiteRepCount_asymptotic`, `tendsto_definiteRepCount_div_rpow`, `exists_definiteRepCount_ge_mul_rpow`, `exists_definite_fracPoly_abs_lt` | `DefiniteAsymptotics.lean` |
| **Theorem 1.4** (Mean value estimate for $f(\alpha; P)$) | Theorem 1.4 | `fracExpSum_meanValue_le`, `fracExpSum_intervalIntegral_meanValue_le`, `fracExpSum_meanValue_le_zero_eps`, `fracExpSum_intervalIntegral_meanValue_le_zero_eps`, `fracExpSum_meanValue_dichotomy` | `MeanValueBounds.lean`, `SupercriticalVinogradov.lean`, `MainTheorems.lean` |
| **Theorem 1.5** (Discrete $L^{2s}$ restriction estimate) | Theorem 1.5 | `weightedFracExpSum_restriction_le`, `exists_inhomogBoxCount_one_le`, `integral_weightedFracExpSum_pow_mul_fejerSincKernel_le` | `RestrictionEstimate.lean`, `WeightedRestriction.lean` |
| **Lemma 2.1** (Freeman smooth box kernels) | Lemma 2.1, (2.1)–(2.7) | `exists_freemanKernel`, `freemanKernel`, `freemanFourier`, `freemanLowerUpperFourier_sandwich` | `FreemanKernel.lean` |
| **Theorem 3.1** (Vinogradov mean value estimate, $\varepsilon > 0$ & supercritical $\varepsilon = 0$) | Theorem 3.1 | `vinogradovCount_critical_or_supercritical_le`, `vinogradovCount_critical_or_supercritical_nat_le`, `vinogradovCount_supercritical_le` | `SupercriticalVinogradov.lean` |
| **Lemma 3.2** (Watt's fractional-difference lemma) | Lemma 3.2, (3.2)–(3.3) | `pairFracDiffCount_le_integral`, `fracDiffCount_le_integral`, `integral_le_fracDiffCount` | `Kernels.lean` |
| **Lemma 3.3** (Arkhipov–Zhitkov linear Taylor box count) | Lemma 3.3, (3.4) | `linearTaylorBoxCount_le` | `LinearFormCount.lean` |
| **Theorem 3.4** (Mean value estimate for dyadic sum $g(\alpha; P)$) | Theorem 3.4 | `dyadicFracExpSum_meanValue_le`, `dyadicFracExpSum_intervalIntegral_meanValue_le`, `dyadicFracExpSum_meanValue_le_zero_eps`, `dyadicFracExpSum_intervalIntegral_meanValue_le_zero_eps` | `MeanValueBounds.lean`, `SupercriticalVinogradov.lean`, `MainTheorems.lean` |
| **Corollary 3.5** (Scaled mean value estimate for $f(\lambda\alpha; P)$) | Corollary 3.5 | `scaled_fracExpSum_meanValue_le`, `scaled_fracExpSum_intervalIntegral_meanValue_le`, `scaled_fracExpSum_meanValue_le_zero_eps`, `scaled_fracExpSum_intervalIntegral_meanValue_le_zero_eps` | `MeanValueBounds.lean`, `SupercriticalVinogradov.lean`, `MainTheorems.lean` |
| **Lemma 4.1** (Higher-derivative van der Corput test) | Lemma 4.1, (4.2) | `exists_higher_deriv_stdExp_bound_within`, `exists_higher_deriv_stdExp_bound`, `exists_higher_deriv_stdExp_bound_uniform` | `HigherDerivativeTest.lean` |
| **Lemma 4.2** (Minor-arc supremum bound — repaired; see `## Formalization Notes`) | Lemma 4.2, (4.3) | `norm_fracExpSum_minorArcsPos_le_log`, `norm_fracExpSum_minorArcsPos_le`, `norm_fracExpSum_minorArcs_le`; counterexamples `exists_minorArcsPos_gt_delta0_bound`, `not_fracExpSum_minorArcs_delta0_bound`, `not_fracExpSum_minorArcs_delta0_bound_five_halves` | `MinorArcBounds.lean`, `MinorArcCounterexample.lean` |
| **Lemma 4.3** (Minor-arc integral bound) | Lemma 4.3 | `norm_setIntegral_prod_fracExpSum_minorArcs_le`, `norm_setIntegral_minorArcs_stdExp_le`, `norm_setIntegral_minorArcs_le`, `tendsto_minorArcs_integral_div_pow_zero` | `MinorArcIntegrals.lean` |
| **Lemma 5.1** (Trivial-arc integral bound) | Lemma 5.1 | `norm_setIntegral_trivialArcs_stdExp_le`, `norm_setIntegral_trivialArcs_le`, `tendsto_trivialArcs_integral_div_pow_zero` | `TrivialArcs.lean` |
| **Lemma 6.1** (Singular slice Lipschitz estimate — untruncated repair; see `## Formalization Notes`) | Lemma 6.1, (6.9) | `abs_singularSliceIntegral_sub_zero_le`, `abs_singularSliceIntegral_sub_zero_lt_bound`; counterexamples `not_truncatedSingularSlice_lipschitz`, `truncatedSingularSlice_counterexample_concrete` | `SingularSlice.lean`, `SingularSliceFourier.lean` |
| **Lemma 8.1** (Positive-definite major-arc asymptotic) | Lemma 8.1, (8.6)–(8.8) | `norm_definiteMajorIntegral_sub_le`, `norm_definiteMajorIntegral_sub_le_of_le_one`, `tendsto_definiteMajorIntegral_div_rpow`, `definiteSingularIntegral_eq_gamma_integral` | `DefiniteMajorArc.lean` |
| **Joint non-vacuity** (All theorems instantiated jointly at $\theta = 5/2$) | Theorems 1.1–1.5, 3.1, 3.4, Cor. 3.5 | `joint_nonvacuity_witness_five_halves` | `MainTheorems.lean` |

## Module Structure

All 26 submodules under `Papers/arxiv_2107_14536/` are re-exported by
[`Papers/arxiv_2107_14536.lean`](Papers/arxiv_2107_14536/):

- `Defs.lean`: fractional diagonal polynomials, box/representation counts, exponential sums,
  Fejér–sinc and tent kernels, Davenport–Heilbronn–Freeman arc dissection, Watt difference counts,
  Taylor linear forms, and singular slice integrals.
- `FreemanKernel.lean`: explicit $(h+1)$-fold box-convolution construction of Freeman's kernels and
  Fourier plateau comparisons (Lemma 2.1).
- `Kernels.lean`: Fejér–sinc / tent Fourier pair, Freeman box-count sandwiches, arc-dissection
  additivity, and Watt's fractional-difference inequalities (Lemma 3.2).
- `LinearFormCount.lean`: Arkhipov–Zhitkov box-counting bound for $|\mathcal{H}(\mathbf{h})| \le
  2t$ (Lemma 3.3).
- `HigherDerivativeTest.lean`: van der Corput $(q+2)$-th derivative exponential sum test
  (Lemma 4.1).
- `VinogradovSingular.lean`, `VinogradovCompleteSum.lean`, `SupercriticalBounds.lean`,
  `SupercriticalMajorBoxes.lean`: archimedean oscillatory integral decay, complete polynomial
  exponential sum bounds (Stečkin–Hua), Weyl–Dirichlet major-box dichotomy, and major-box
  $L^{2t}$ bounds supporting Theorem 3.1.
- `MeanValueReduction.lean`, `MeanValueBounds.lean`, `SupercriticalVinogradov.lean`: mean-value
  reduction, geometric dyadic assembly without logarithmic loss, critical/supercritical
  Vinogradov bounds (Theorem 3.1), and both $\varepsilon > 0$ and supercritical $\varepsilon = 0$
  mean-value theorems (Theorems 1.4 and 3.4, Corollary 3.5).
- `MinorArcBounds.lean`, `MinorArcCounterexample.lean`, `MinorArcIntegrals.lean`: sharp repaired
  minor-arc supremum bound (Lemma 4.2), refutation of literal `(4.3)`, and minor-arc integral
  estimates (Lemma 4.3).
- `TrivialArcs.lean`: global kernel product integrability and trivial-arc slab decay (Lemma 5.1).
- `SingularSlice.lean`, `MajorArcAnalysis.lean`, `SingularSliceFourier.lean`,
  `MajorArcSingularIntegral.lean`: continuity and compact support of the untruncated slice
  integral, Fubini slicing `(6.10)`, Fourier inversion `(6.11)`, Lemma 6.1, positivity `(6.16)`,
  truncation refutation of `(6.9)`, and major-arc singular-integral asymptotics (Sections 6–7).
- `IndefiniteAsymptotics.lean`: homogeneous and inhomogeneous indefinite asymptotics and positive
  integer solubility (Theorems 1.1 and 1.2).
- `DefiniteMajorArc.lean`, `DefiniteAsymptotics.lean`: height cutoff `(8.1)`, trapezoid sandwich
  `(8.4)`, orthant Beta/Gamma identity `(8.7)`–`(8.8)`, Lemma 8.1, and positive-definite
  asymptotics (Theorem 1.3).
- `WeightedRestriction.lean`, `RestrictionEstimate.lean`: uniform unit-width inhomogeneous bound
  `exists_inhomogBoxCount_one_le` and discrete $L^{2s}$ restriction estimate (Theorem 1.5).
- `MainTheorems.lean`: interval-integral $\varepsilon > 0$ forms of Theorems 1.4/3.4 and Corollary
  3.5, the full Theorem 1.4 dichotomy, and the concrete joint non-vacuity witness at $\theta = 5/2$.

## Canonical Upstream Carriers

- `PaperLib.NumberTheory.Analytic.FareyArcs.{Defs,Basic}` (`CircleMethod.stdExp`, major-box
  Diophantine approximation)
- `PaperLib.Analysis.Fourier.BlockConvolution` (`Real.realFourier`, `Real.realConv`)
- `PaperLib.Analysis.SpecialFunctions.Sinc` (`Real.sinc`, `Real.abs_sinc_le_one`)
- `PaperLib.Analysis.NonlinearKineticDecoupling.VinogradovMeanValue`
  (`MeasureTheory.vinogradovCount`, Bourgain–Demeter–Guth critical and supercritical Vinogradov
  bounds under standard Lean axioms)
- `PaperLib.NumberTheory.ExponentialSum.{KusminLandau,VanDerCorput,LaurentPolyPrime,WeylInequality}`
- `PaperLib.NumberTheory.SmoothNumbers.DivisorTotient`, `PaperLib.Data.ZMod.CongruenceRootBound`
- `TauCeti.Algebra.Polynomial.Roots`, `TauCeti.Data.Nat.Factorization.Basic`
- `Mathlib.Analysis.SpecialFunctions.Gamma.Beta` (`Complex.betaIntegral_scaled`, `Real.Gamma`)

# Formalization of arXiv:2105.06595 (`arXiv:2105.06595v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes record mathematical boundary hypotheses and minor typographical discrepancies observed in the compiled TeX source (`lanczos_spec_body.tex` and `lanczos_spec_appendix.tex` of `arXiv:2105.06595v2`) together with how they are handled in the Lean formalization.

1. **Boundary cases of the Beta law for the weighted CESM (``, `lanczos_spec_body.tex:392-399`, `arXiv:2105.06595v2`)**
   - *Discrepancy*: The lemma states $\Psi[\mathbf{A}, \mathbf{v}](x) \sim \mathrm{Beta}(m/2, (n - m)/2)$ for $m = n \Phi[\mathbf{A}](x)$ without restricting $x$ so that $0 < m < n$. When $m = 0$ (i.e., $x < \lambda_{\min}[\mathbf{A}]$) or $m = n$ (i.e., $x \ge \lambda_{\max}[\mathbf{A}]$), one shape parameter vanishes and the Beta density is undefined, whereas $\Psi[\mathbf{A}, \mathbf{v}](x)$ is deterministically $0$ or $1$.
   - *Formalization & witnesses*: `hasLaw_weightedCesm_betaMeasure` in [`WeightedCesmConcentration.lean`](Papers/arxiv_2105_06595/WeightedCesmConcentration.lean) assumes `0 < m` and `m < n`, while `hasLaw_weightedCesm_dirac_zero` and `hasLaw_weightedCesm_dirac_one` cover the deterministic endpoints, `not_hasLaw_weightedCesm_betaMeasure_of_card_eq_zero` and `not_hasLaw_weightedCesm_betaMeasure_of_card_eq_dim` verify failure of the degenerate Beta parameters, and `integral_weightedCesm_eq_cesm` establishes unbiasedness for all $x \in \mathbb{R}$.

2. **Simple-spectrum hypothesis for exact $n$-step Lanczos (``, `lanczos_spec_body.tex:264-268`, `arXiv:2105.06595v2`)**
   - *Discrepancy*: The remark states that running the Lanczos algorithm for $k = n$ iterations on any vector having nonzero projection onto each eigenvector yields an $n \times n$ tridiagonal matrix with the same eigenvalues as $\mathbf{A}$. When $\mathbf{A}$ has repeated eigenvalues, an invariant subspace breakdown can occur at step $1$ even when the starting vector has nonzero inner product with every vector in an orthonormal eigenbasis.
   - *Formalization & witness*: `exists_not_exact_lanczos_of_repeated_eigenvalues` in [`KarlinShapleyAndInterlacing.lean`](Papers/arxiv_2105_06595/KarlinShapleyAndInterlacing.lean) exhibits $\mathbf{A} = I_2$ and a unit vector having nonzero projection onto both eigenvectors for which the $2 \times 2$ Lanczos matrix has characteristic polynomial and CESM distinct from $\mathbf{A}$. Theorem `exact_lanczos_charpoly_and_cesm` adds the missing simple-spectrum hypothesis `Function.Injective hA.eigenvalues`.

3. **Non-degeneracy hypotheses in the moment-matching Wasserstein bound (``, `lanczos_spec_body.tex:329-338`, `arXiv:2105.06595v2`)**
   - *Discrepancy*: The proposition writes $d_{\mathrm{W}}(\mu, \nu) \le 2(b - a)(1 + \pi^2/2) s^{-1} < 12(b - a) s^{-1}$ without explicitly requiring $a < b$ (for the strict inequality) and positive moment degree $s \ge 1$. When $a = b$, $12(b - a) s^{-1} = 0$, so strict inequality fails; when $s = 0$, $s^{-1}$ is undefined and degree-$0$ moment matching only equates total mass.
   - *Formalization & witnesses*: `wassersteinDist_le_of_momentsEqualUpTo` in [`WassersteinBounds.lean`](Papers/arxiv_2105_06595/WassersteinBounds.lean) assumes `1 ≤ s`, and `wassersteinDist_lt_of_momentsEqualUpTo` assumes both `1 ≤ s` and `a < b`. Both hypotheses are verified necessary by `not_wassersteinDist_lt_of_eq` and `not_wassersteinDist_le_of_s_zero`.

4. **Added-point normalization and tail exponent (``, `lanczos_spec_appendix.tex:367-421`, `arXiv:2105.06595v2`)**
   - *Discrepancy*: First, line 367 sets $\bar{\mathbf{v}}_i = [\mathbf{v}_i; z]$ without normalizing, so $\|\bar{\mathbf{v}}_i\|^2 = 1 + z^2$ and $\Psi[\bar{\mathbf{A}}, \bar{\mathbf{v}}_i]$ has total mass $1 + z^2 \ne 1$ when $z \ne 0$. Second, line 398 writes the tail probability $1 - 2\exp(-n_{\mathrm{v}}(n+2)t^{-2})$ with $t^{-2}$ in the exponent instead of $t^2$.
   - *Formalization*: [`WeightedCesmConcentration.lean`](Papers/arxiv_2105_06595/WeightedCesmConcentration.lean) defines both the unnormalized decomposition (`weightedCesm_augmentedVec_eq`) and the unit-normalized vector $(1 + z^2)^{-1/2} \bar{\mathbf{v}}_i$ (`weightedCesm_augmented_eq`, `integral_weightedCesm_augmented_eq`), proving concentration with the corrected exponent $-n_{\mathrm{v}}(n+2)t^2$ (`augmented_weightedCesm_normalized_concentration`), combined with Gaussian quadrature interlacing in `added_points_interlace_and_full_bound` in [`WassersteinBounds.lean`](Papers/arxiv_2105_06595/WassersteinBounds.lean).

5. **Smooth Gaussian quadrature remainder integrand (``, `lanczos_spec_appendix.tex:479`, `arXiv:2105.06595v2`)**
   - *Discrepancy*: Line 479 writes the error formula with $\int \prod_{i=1}^k p_k(s)^2\,\mathrm{d}\mu(s)$ (giving $p_k(s)^{2k}$ inside the integral) instead of $\int p_k(s)^2\,\mathrm{d}\mu(s)$ (or $\int \prod_{i=1}^k (s - \theta_i)^2\,\mathrm{d}\mu(s)$).
   - *Formalization & witness*: `not_gaussQuad_smooth_error_prod_typo` in [`SmoothAnalyticBounds.lean`](Papers/arxiv_2105_06595/SmoothAnalyticBounds.lean) constructs an explicit $k = 2$ example on $\{-1, 0, 1\}$ with $f(s) = s^4$ where the true quadrature error is $2/9$ whereas the literal $k$-fold product gives $2/27$ for every $\xi \in [-1, 1]$. Theorem `gaussQuad_smooth_error` formalizes the corrected remainder $\frac{f^{(2k)}(\xi)}{(2k)!} \int p_k(s)^2\,\mathrm{d}\mu(s)$.

6. **Indexing and notation slips in supporting statements (`arXiv:2105.06595v2`)**
   - *`` (`lanczos_spec_body.tex:354,359`)*: Writes upper summation index $n$ and $[\theta_i]_{n+1}, [d_i]_{n+1}$ rather than $k$ and $k + 1$ (matching `lanczos_spec_body.tex:608,857`); formalized with $k$ in `slq_apost_wassersteinDist` in [`KarlinShapleyAndInterlacing.lean`](Papers/arxiv_2105_06595/KarlinShapleyAndInterlacing.lean).
   - *`` (`lanczos_spec_body.tex:535`)*: Writes codomain $[0, 1]$ instead of $[-1, 1]$ for $\gamma = \mu - \nu$, with sign changes occurring on $(a, b)$; formalized in `karlin_shapley_moments_cdf` in [`KarlinShapleyAndInterlacing.lean`](Papers/arxiv_2105_06595/KarlinShapleyAndInterlacing.lean).
   - *`` (`lanczos_spec_appendix.tex:494,512`)*: Describes the Bernstein ellipse parameter $\rho > 1$ as the sum of major and minor axes rather than semi-axes, and line 512 writes $i(\rho + \rho^{-1})/2$ instead of $i(\rho - \rho^{-1})/2$ for the uppermost imaginary vertex; formalized using `Complex.bernsteinEllipse ρ` (whose semi-axes $(\rho + \rho^{-1})/2$ and $(\rho - \rho^{-1})/2$ sum to $\rho$) in `lanczos_quadrature_analytic_bound` in [`SmoothAnalyticBounds.lean`](Papers/arxiv_2105_06595/SmoothAnalyticBounds.lean).

## Source & Attribution

- **Title**: *Analysis of stochastic Lanczos quadrature for spectrum approximation*
- **Author(s)**: Tyler Chen, Thomas Trogdon, Shashanka Ubaru
- **Copyright**: Copyright © 2021 Tyler Chen, Thomas Trogdon, Shashanka Ubaru (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.06595 (`arXiv:2105.06595v2`); arXiv cs.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, and corollaries of `arXiv:2105.06595v2` (`lanczos_spec.tex`, `lanczos_spec_body.tex`, and `lanczos_spec_appendix.tex`, strictly up to `\end{document}`) are formalized in `Papers/arxiv_2105_06595/` under `namespace Papers.arxiv_2105_06595` and proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and zero megatheorems.

Notes on scope:
- The Beta law of the weighted CESM (`thm:psi_beta`) is proved directly on `TauCeti.Probability.uniformSphereMeasure` via orthogonal invariance and Dirichlet coordinate projections (`TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet`); the auxiliary chi-square density formula in Appendix B (`lanczos_spec_appendix.tex:159-165`) is background motivation for that proof and is subsumed by the direct spherical Beta proof.
- Empirical benchmark experiments, runtime remarks, and finite-precision numerical plots (`Section 5`, `Appendix C` smoothing heuristics, and `Appendix D`) are outside formal theorem scope, while the mathematical bounds presented in Appendix B.1 (`sec:added_points`) and Appendix C (`thm:gq_smooth`, `thm:gq_analytic`) are fully formalized.
- Discrepancies and missing boundary hypotheses in the source statements (documented with Lean counterexamples where applicable) are collected in `## Formalization Notes`.

## Module Structure

### Paper Formalization (`Papers/arxiv_2105_06595/`)

- [`Papers/arxiv_2105_06595.lean`](Papers/arxiv_2105_06595/): root module exporting all seven components below.
- [`Defs.lean`](Papers/arxiv_2105_06595/Defs.lean): `cesm`, `weightedCesm`, basis-invariance, `maxEig`, `minEig`, `spectralDiameter`, `sampleAvg`, `stepCdf`, `measureOfCdf`, `ConstantOffIcc`, `MomentsEqualUpTo`, `ksDist`, `wassersteinDist`, and metric/convexity lemmas.
- [`GaussQuadDefs.lean`](Papers/arxiv_2105_06595/GaussQuadDefs.lean): `IsGaussQuadRuleWith`, `IsGaussQuadRule`, `IsGaussQuadRule.unique`, `gaussQuadRule`, `gaussQuadLowerRules`, `gaussQuadUpperRules`, `HasSignChange`, `HasSignChangeOn`, `signChangeCountOn`, and `weak_sign_iff`.
- [`LanczosDefs.lean`](Papers/arxiv_2105_06595/LanczosDefs.lean): `LanczosStep`, `lanczosStep`, `lanczosVec`, `lanczosTilde`, `lanczosAlpha`, `lanczosBeta`, `lanczosMatrix`, equivalence with Arnoldi (`lanczosMatrix_eq_arnoldiH`), `eHat`, `ritzValues`, `ritzWeights`, and `slqEstimate`.
- [`WeightedCesmConcentration.lean`](Papers/arxiv_2105_06595/WeightedCesmConcentration.lean): Beta distribution and boundary laws of `weightedCesm`, unbiasedness, `IsSubgaussianRV`, sample-average Chernoff bounds, Marchal–Arbel Beta concentration, pointwise and KS CESM tail bounds, and added-point matrix/vector augmentation.
- [`KarlinShapleyAndInterlacing.lean`](Papers/arxiv_2105_06595/KarlinShapleyAndInterlacing.lean): Karlin–Shapley moment–CDF sign-change theorem, Gaussian quadrature interlacing, a posteriori KS and Wasserstein bounds, Lanczos–Gaussian quadrature equivalence (both non-breakdown and breakdown), SLQ a posteriori guarantees, and exact $n$-step Lanczos.
- [`WassersteinBounds.lean`](Papers/arxiv_2105_06595/WassersteinBounds.lean): moment-matching Wasserstein bound via Jackson's algebraic theorem, a priori SLQ Wasserstein guarantee, $1/(4K)$ Wasserstein lower bound, and combined added-point interlacing and concentration bounds.
- [`SmoothAnalyticBounds.lean`](Papers/arxiv_2105_06595/SmoothAnalyticBounds.lean): smooth Gaussian quadrature error via Hermite interpolation, generalized Rolle, and Darboux's theorem, plus Bernstein-ellipse analytic quadrature bounds via Blaschke–Chebyshev approximation.

### Shared Library Prerequisites (`PaperLib/`)

- `PaperLib/Analysis/Approximation/Jackson/Algebraic.lean`: algebraic Jackson Lipschitz polynomial approximation theorem (`Polynomial.exists_degreeLE_abs_eval_sub_le_of_lipschitzOn` and strict `< 6(b-a)L/s` variant) with equioscillation sharpness witnesses on `|x|`.
- `PaperLib/Probability/Distributions/BetaMarchalArbel.lean`: Marchal–Arbel optimal Beta sub-Gaussian MGF bound (`ProbabilityTheory.hasSubgaussianMGF_betaMeasure`) and symmetry optimality (`ProbabilityTheory.betaSubgaussianProxy_le_of_hasSubgaussianMGF_symm`).

## Statement Correspondence

| Compiled Source Item (`arXiv:2105.06595v2`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| CESM $\Phi[\mathbf{A}]$, weighted CESM $\Psi[\mathbf{A}, \mathbf{v}]$, `I[A]`, `sampleAvg` | `cesm`, `weightedCesm`, `maxEig`, `minEig`, `spectralDiameter`, `sampleAvg` | `Defs.lean` |
| Equal moments up to degree $s$ (`body:192-199`) | `MomentsEqualUpTo`, `momentsEqualUpTo_iff` | `Defs.lean` |
| Kolmogorov–Smirnov distance (`body:202-208`) | `ksDist`, `ksDist_triangle_of_isCdf` | `Defs.lean` |
| $1$-Wasserstein distance (``, `body:209-216`) | `wassersteinDist`, `wassersteinDist_le_mul_ksDist` | `Defs.lean` |
| Algorithm 1 (``, `body:94-106`) | `slqEstimate`, `isCdf_slqEstimate` | `LanczosDefs.lean` |
| Algorithm 2 (``, `body:238-262`) | `lanczosStep`, `lanczosVec`, `lanczosTilde`, `lanczosAlpha`, `lanczosBeta`, `lanczosMatrix`, `lanczosMatrix_eq_arnoldiH` | `LanczosDefs.lean` |
| Exact $n$-step Lanczos (``, `body:264-268`) | `exact_lanczos_charpoly_and_cesm`, `exists_not_exact_lanczos_of_repeated_eigenvalues` | `KarlinShapleyAndInterlacing.lean` |
| SLQ a priori Wasserstein bound (``, `body:296-305`) | `slq_wasserstein_apriori` | `WassersteinBounds.lean` |
| Weighted CESM concentration & intro rate (``, ``, `body:129-133, 314-327`) | `cesm_sampleAvg_weightedCesm_pointwise_tail`, `cesm_sampleAvg_weightedCesm_pointwise_prob_lt`, `cesm_sampleAvg_weightedCesm_ksDist_tail`, `cesm_sampleAvg_weightedCesm_ksDist_prob_lt` | `WeightedCesmConcentration.lean` |
| Moment-matching Wasserstein bound (``, `body:329-338`) | `wassersteinDist_le_of_momentsEqualUpTo`, `wassersteinDist_lt_of_momentsEqualUpTo` | `WassersteinBounds.lean` |
| SLQ a posteriori bounds (``, `body:342-360`) | `slq_apost_ksDist`, `slq_apost_wassersteinDist`, `slq_apost_distances` | `KarlinShapleyAndInterlacing.lean` |
| SLQ Wasserstein lower bound (``, `body:368-374`) | `one_div_four_mul_le_wassersteinDist_uniform_stepCdf`, `slq_wasserstein_lower_bound` | `WassersteinBounds.lean` |
| Weighted CESM Beta law & unbiasedness (``, `body:77, 392-399`) | `hasLaw_weightedCesm_betaMeasure`, `hasLaw_weightedCesm_dirac_zero`, `hasLaw_weightedCesm_dirac_one`, `integral_weightedCesm_eq_cesm` | `WeightedCesmConcentration.lean` |
| Sub-Gaussian RV & sample average (``, `body:448-467`) | `IsSubgaussianRV`, `isSubgaussianRV_sampleAvg`, `measureReal_abs_sampleAvg_sub_mean_gt_le` | `WeightedCesmConcentration.lean` |
| Beta sub-Gaussian tails (``, `body:469-474`) | `integral_eq_of_hasLaw_betaMeasure`, `isSubgaussianRV_of_hasLaw_betaMeasure`, `beta_subgaussian_optimal_symm` | `WeightedCesmConcentration.lean` |
| Gaussian quadrature & interlacing envelopes (`body:502-510, 542-561`) | `IsGaussQuadRuleWith`, `IsGaussQuadRule`, `IsGaussQuadRule.unique`, `gaussQuadRule`, `gaussQuadLowerRules`, `gaussQuadUpperRules` | `GaussQuadDefs.lean` |
| Sign changes & weak sign lemma (``, `body:520-529`) | `HasSignChange`, `HasSignChangeOn`, `signChangeCountOn`, `weak_sign_iff` | `GaussQuadDefs.lean` |
| Karlin–Shapley moments–CDF theorem (``, `body:532-537`) | `karlin_shapley_moments_cdf` | `KarlinShapleyAndInterlacing.lean` |
| Gaussian quadrature interlacing (``, `body:542-561`) | `gaussQuad_interlace` | `KarlinShapleyAndInterlacing.lean` |
| Gaussian quadrature a posteriori bounds (``, `body:598-611`) | `gqApostWassersteinBound`, `gaussQuad_apost_ksDist`, `gaussQuad_apost_wassersteinDist`, `gaussQuad_apost` | `KarlinShapleyAndInterlacing.lean` |
| Lanczos as Gaussian quadrature (``, `body:687-692`) | `isGaussQuadRuleWith_lanczos`, `isGaussQuadRule_lanczos`, `gaussQuadRule_weightedCesm_eq_lanczos` | `KarlinShapleyAndInterlacing.lean` |
| Added-point augmentation (``, `appendix:361-422`) | `augmentedMatrix`, `augmentedVec`, `weightedCesm_augmented_eq`, `integral_weightedCesm_augmented_eq`, `augmented_weightedCesm_normalized_concentration`, `added_points_interlace_and_full_bound` | `WeightedCesmConcentration.lean`, `WassersteinBounds.lean` |
| Smooth Gaussian quadrature error (``, `appendix:473-481`) | `IsMonicOrthogonalPoly`, `gaussQuad_smooth_error`, `gaussQuad_smooth_error_of_contDiff` | `SmoothAnalyticBounds.lean` |
| Analytic Bernstein-ellipse quadrature bound (``, `appendix:492-501`) | `exists_degreeLE_abs_sub_le_of_differentiableOn_bernsteinEllipse`, `abs_integral_sub_le_of_momentsEqualUpTo_analytic`, `lanczos_quadrature_analytic_bound` | `SmoothAnalyticBounds.lean` |

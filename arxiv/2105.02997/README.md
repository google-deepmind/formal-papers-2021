# A Note on the Convolution of Circle Impulses (`arXiv:2105.02997v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Brad Osgood, *A Note on the Convolution of Circle Impulses* (`arXiv:2105.02997v1`), inside `namespace Papers.arxiv_2105_02997`.

## Formalization Notes

Source: Brad Osgood, *A Note on the Convolution of Circle Impulses*, `arXiv:2105.02997v1` (`circle_convolution.tex`).

### 1. Equal-Radii Corner Non-Differentiability at $\theta = 0, 2\pi$ in Equation (8) (``)

- **Location**: `circle_convolution.tex`, Section III.A (*$\delta$ and Zeros*), lines 160–164, Equation `(8)` (``), in conjunction with Section I, lines 52–59 (``).
- **Source statement**: For $\Psi(\theta) = (R_1^2 + R_2^2 - 2 R_1 R_2 \cos\theta)^{1/2}$ and $\Phi(\theta) = \rho - \Psi(\theta)$, Section III.A writes
  $$\Phi'(\theta) = -\frac{R_1 R_2 \sin\theta}{(R_1^2 + R_2^2 - 2 R_1 R_2 \cos\theta)^{1/2}}$$
  and remarks: *"This is zero at $\theta = 0, \pi$ and $2\pi$, and only there, and we will exclude these points by restricting $\rho$."*
- **Note**: Section I states the convolution formula for arbitrary positive radii $R_1, R_2 > 0$, including the equal-radii case $R_1 = R_2 = R > 0$ (where the inner annulus bound is $|R_1 - R_2| = 0$). When $R_1 = R_2 = R > 0$, the half-angle identity gives $\Psi(\theta) = 2 R |\sin(\theta / 2)|$, so $\Phi(\theta) = \rho - 2 R |\sin(\theta / 2)|$ has right-hand derivative $-R \neq 0$ and left-hand derivative $+R \neq 0$ at $\theta = 0$ (and likewise at $\theta = 2\pi$ by $2\pi$-periodicity). Thus, when $R_1 = R_2 > 0$, $\Phi$ has corners and is not differentiable at $\theta = 0$ or $\theta = 2\pi$ (where the quotient in `\eqref{eq:dervative_of_f}` has the indeterminate form $0 / 0$ with one-sided limits $\mp R \neq 0$ rather than $0$).
- **Counterexample & sharp formalization (`Papers/arxiv_2105_02997/CircleChord.lean`)**:
  - **Counterexample**: `Papers.arxiv_2105_02997.hasDerivWithinAt_circleChordZeroFun_same_Ici_zero`, `Papers.arxiv_2105_02997.hasDerivWithinAt_circleChordZeroFun_same_Iic_zero`, `Papers.arxiv_2105_02997.not_differentiableAt_circleChordZeroFun_same_zero`, and `Papers.arxiv_2105_02997.not_differentiableAt_circleChordZeroFun_same_two_pi` prove that for every $R > 0$ and $\rho \in \mathbb{R}$, $\Phi$ fails to be differentiable at $\theta = 0$ and $\theta = 2\pi$ (instantiated concretely at $R_1 = R_2 = \rho = 1$ in `Papers.arxiv_2105_02997.not_differentiableAt_circleChordZeroFun_one`).
  - **Amended statements**:
    1. For distinct positive radii $R_1 \neq R_2$, $\Phi$ is differentiable at every $\theta \in \mathbb{R}$ with derivative `\eqref{eq:dervative_of_f}`, and $\Phi'(\theta) = 0 \iff \theta \in \{0, \pi, 2\pi\}$ on $[0, 2\pi]$ (`Papers.arxiv_2105_02997.hasDerivAt_circleChordZeroFun_of_ne`, `Papers.arxiv_2105_02997.deriv_circleChordZeroFun_eq_zero_iff_of_ne`).
    2. For all positive radii $R_1, R_2 > 0$ (including $R_1 = R_2$) and $\theta \in (0, 2\pi)$, $\Phi$ is differentiable at $\theta$ with derivative `\eqref{eq:dervative_of_f}`, and $\Phi'(\theta) = 0 \iff \theta = \pi$ (`Papers.arxiv_2105_02997.hasDerivAt_circleChordZeroFun_of_mem_Ioo`, `Papers.arxiv_2105_02997.deriv_circleChordZeroFun_eq_zero_iff_of_mem_Ioo`). Because the open-annulus restriction $|R_1 - R_2| < \rho < R_1 + R_2$ (`\eqref{eq:range_of_rho}`) already excludes $\theta = 0$ and $\theta = 2\pi$, all subsequent root, distributional pullback, and convolution formulas hold verbatim for all $R_1, R_2 > 0$.

## Source & Attribution

- **Title**: *A Note on the Convolution of Circle Impulses*
- **Author(s)**: Brad Osgood
- **Copyright**: Copyright © 2021 Brad Osgood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.02997 (`arXiv:2105.02997v1` / `arXiv:2105.02997`); arXiv math.CA (submitted 2021-05-06)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, intermediate derivations, and main formulas in `arXiv:2105.02997v1` (`circle_convolution.tex`) are formalized in `Papers/arxiv_2105_02997/` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no conditional conjecture hypotheses.

- **Carriers**: Planar geometry is modeled on `EuclideanSpace ℝ (Fin 2)` with `1`-dimensional Hausdorff arclength measure `(μHE[1]).restrict (Metric.sphere b R)`, real distributions `𝓓'(⊤, ℝ)`, Schwartz test functions `𝓢(EuclideanSpace ℝ (Fin 2), ℂ)`, tempered distributions `𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)`, measure convolution `μ ∗ ν`, characteristic functions `MeasureTheory.charFun`, and Bessel/Hankel transforms `Real.besselJ 0` and `MeasureTheory.hankelTransform 0`.
- **Non-theorem graphics boundary**: Section III.B (*Sample Plots*) references two illustrative plot graphics (`Concentric_circles` and `Concentric_circles_profile`, omitted from the arXiv TeX source bundle) for concentric circles of radii $R_1 = 2$ and $R_2 = 3$. The analytical convolution profile and total mass for $R_1 = 2, R_2 = 3$ are proved in `circleConvKernel_two_three` and `integral_circleConvKernel_two_three`.

## Module Map & Source Correspondence

| Module | Source section & labels | Key formalized results |
|:--- |:--- |:--- |
| `Papers/arxiv_2105_02997/NeumannBessel.lean` | Sec. II.B, Sec. III (``) | `hankelTransform2Pi`, `fourier_eq_hankelTransform2Pi`, `hankelTransform2Pi_involutive_schwartz`, `integral_besselJ_zero_closure`, `integral_besselJ_zero_two_pi_closure`, `besselJ_zero_mul_besselJ_zero`, `besselJ_zero_two_pi_mul_eq_integral` |
| `Papers/arxiv_2105_02997/DeltaZeros.lean` | Sec. III, Sec. III.A (``) | `pullbackDiracZero1D`, `pullbackDiracZero1D_eq_sum_delta`, `pullbackDiracZero1D_eq_zero_of_forall_ne_zero`, `pullbackDiracZero1D_const_mul`, `tendsto_approxIdentity_comp_pullbackDiracZero1D` |
| `Papers/arxiv_2105_02997/CircleChord.lean` | Sec. III.A (``, ``, ``) | `circleChordDist`, `circleChordZeroFun`, `hasDerivAt_circleChordZeroFun_of_ne`, `hasDerivAt_circleChordZeroFun_of_mem_Ioo`, `not_differentiableAt_circleChordZeroFun_same_zero`, `setOf_mem_Ioo_circleChordZeroFun_eq_zero`, `sq_deriv_circleChordZeroFun_of_eq_zero`, `pullbackDiracZero1D_circleChordZeroFun_annulus`, `integral_circleChordDist_zero_two_pi` |
| `Papers/arxiv_2105_02997/CircleImpulse.lean` | Sec. II (``), Sec. II.A (``) | `circleMeasure`, `circleImpulse`, `circleImpulse_apply`, `circleImpulseTempered`, `shiftPullback`, `shiftPullback_circleImpulse`, `shiftMeasure_conv_circleMeasure`, `shiftPullbackTempered_conv`, `tendsto_approxIdentity_circleDist`, `tendsto_approxIdentity_circleDistSq` |
| `Papers/arxiv_2105_02997/CircleFourier.lean` | Sec. II.B | `polarPullback`, `IsRadialFun`, `fourier_polarPullback_eq_hankelTransform2Pi`, `orthogonalPullback_circleImpulse_zero`, `circleMeasure_conv_map_linearIsometryEquiv`, `fourier_circleImpulseTempered_zero`, `fourier_circleImpulseTempered` |
| `Papers/arxiv_2105_02997/CircleConvolution.lean` | Sec. I (``), Sec. III (``, ``), Sec. III.B | `circleConvMeasure`, `circleConvImpulse`, `fourier_circleConvTempered_zero`, `circleConvImpulse_radialDivTestFunction2D`, `circleConvKernel`, `circleConvMeasure_eq_withDensity`, `circleConvImpulse_eq_ofFun`, `circleConvImpulse_apply_eq_zero_of_tsupport_disjoint`, `circleConvKernel_two_three` |
| `Papers/arxiv_2105_02997/CircleOperations.lean` | Sec. IV (``, ``) | `circleRadialEval`, `circleRadialEvalCutoff`, `smulLeftCLM_circleImpulse_zero_eq_circleRadialEvalCutoff`, `ofFun_circleMeasure_eq_circleRadialEval`, `smulLeftCLM_circleImpulse_zero_of_isRadialFun`, `convCircleImpulseFun`, `convCircleImpulseFun_zero_eq_coord`, `convCircleImpulseFun_zero_congrOn_sphere`, `convCircleImpulseFun_zero_circleAverage` |

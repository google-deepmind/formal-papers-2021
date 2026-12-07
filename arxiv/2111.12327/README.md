# Formalization of `arXiv:2111.12327v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Group Action Method and Radial Projection*
- **Author(s)**: Guo-Dong Hong, Chun-Yen Shen
- **Copyright**: Copyright © 2021 Guo-Dong Hong, Chun-Yen Shen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.12327v1 (`arXiv:2111.12327v1`); arXiv math.CA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the definitions, intermediate lemmas, propositions, main theorems (Proposition 1.3, Theorem 1.4, Theorem 1.5, Proposition 3.1, and Lemma 4.1), and proofs from Guo-Dong Hong and Chun-Yen Shen, *The Group Action Method and Radial Projection* (`arXiv:2111.12327v1`), on canonical Euclidean, measure-theoretic, Hausdorff-dimension, Frostman-measure, Riesz-energy, radial-projection, Fourier-measure, and Schwartz-space carriers from `Mathlib`, `TauCeti`, and `PaperLib`.

All declarations live inside `namespace Papers.arxiv_2111_12327` and are re-exported by [`Papers/arxiv_2111_12327.lean`](Papers/arxiv_2111_12327/).

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2111_12327/Basic.lean) | Section 1 & 2.1 (`lines 175–261`) | `radialProj_eq_iff_exists_translate_dilate`, `lipschitzWith_radialProj_on_separated`, `unitVectorSet`, `triangleAngle`, `angleSet`, `IsSalemSet`, `le_dimH_closedBall`, `isSalemSet_closedBall` |
| [`SplittingLemma.lean`](Papers/arxiv_2111_12327/SplittingLemma.lean) | Section 4 & 4.1 (`lines 849–860`) | `measure_singleton_eq_zero_of_isFrostmanMeasure`, `exists_compact_subsets_pos_dist_of_isFrostmanMeasure` (Lemma 4.1), `exists_compact_subsets_pos_dist_and_dimH_ge`, `not_subset_subspace_of_ofReal_lt_dimH`, `hausdorffMeasure_angleSet_pos_of_pos_radialProj` |
| [`AngleSetBound.lean`](Papers/arxiv_2111_12327/AngleSetBound.lean) | Section 1 & 4.2 (`lines 212–216`, `862–864`) | `exists_center_hausdorffMeasure_radialProj_pos_of_isCompact`, `hausdorffMeasure_unitVectorSet_pos_of_isCompact_of_one_lt_dimH`, `proposition_1_3` (Proposition 1.3), `proposition_1_3_nonvacuous` |
| [`GroupActionBound.lean`](Papers/arxiv_2111_12327/GroupActionBound.lean) | Section 2.1 (`lines 265–331`) | `groupActionCorr`, `groupActionCorr_eq_integral_fourier`, `integral_prod_groupActionCorr_eq`, `proposition_2_3_bound` (Proposition 2.3) |
| [`SalemGroupActionBound.lean`](Papers/arxiv_2111_12327/SalemGroupActionBound.lean) | Section 2.1 & 2.2 (`lines 246`, `333–362`) | `mollifiedMeasureDensity`, `norm_fourier_mollifiedMeasureDensity_le`, `uniform_groupAction_bound_of_salemDecay` |
| [`SalemMultiplierDecay.lean`](Papers/arxiv_2111_12327/SalemMultiplierDecay.lean) | Section 3.2 (`lines 726–842`) | `salemDecay_mul_schwartz`, `salemDecay_withDensity_schwartz`, `exists_compactSupport_mollifier`, `mollifiedSchwartz`, `uniform_salemDecay_mollified_and_coord` |
| [`LiuRadialIdentity.lean`](Papers/arxiv_2111_12327/LiuRadialIdentity.lean) | Section 2.1 (`lines 245–261`, Theorem 2.1 & Remark 2.2) | `mollifiedRadialPushforward`, `integral_mollifiedMeasureDensity_eq`, `integral_toSphere_mollifiedRadialPushforward_eq`, `liu_radial_l2_bounds`, `liu_radialProj_hausdorffMeasure_pos` |
| [`Theorem14.lean`](Papers/arxiv_2111_12327/Theorem14.lean) | Section 1 & 2.2 (`lines 225–228`, `333–363`) | `theorem_1_4` (Theorem 1.4), `theorem_1_4_nonvacuous` |
| [`RieszEnergyBound.lean`](Papers/arxiv_2111_12327/RieszEnergyBound.lean) | Section 3.2 (`lines 726–776`, `832–841`) | `integral_norm_fourierMeasure_sq_mul_gaussian_eq`, `integrable_norm_fourierMeasure_sq_mul_rpow_of_frostman`, `integral_norm_fourier_mollified_sq_mul_rpow_le` |
| [`RadialSliceIdentity.lean`](Papers/arxiv_2111_12327/RadialSliceIdentity.lean) | Section 3.1 (`lines 389–517`) | `radialRadonTransform`, `contDiffOn_norm_rpow_compl_zero`, `norm_iteratedFDeriv_norm_rpow_le`, `spatial_weight_eq_spherical_plancherel` |
| [`PlanarRadialSlice.lean`](Papers/arxiv_2111_12327/PlanarRadialSlice.lean) | Section 3.1 (`lines 519–586`) | `spatial_weight_eq_spherical_plancherel_of_schwartz`, `planar_radialRadonTransform_sq_eq_sum_coord` (Remark 3.2), `integral_fourier_line_eq_two_mul_re_Ioi` (Remark 3.3), `fourier_mul_coord_eq_fderiv` |
| [`Conv1DBound.lean`](Papers/arxiv_2111_12327/Conv1DBound.lean) | Section 3.2 (`lines 782–809`) | `norm_conv1d_le_of_decay`, `integral_conv1d_sq_mul_rpow_le` |
| [`PlanarSalemRadial.lean`](Papers/arxiv_2111_12327/PlanarSalemRadial.lean) | Section 1 & 3.2 (`lines 229–236`, `725–845`) | `theorem_1_5` (Theorem 1.5), `theorem_1_5_image`, `theorem_1_5_corollary`, `theorem_1_5_corollary_image`, `theorem_1_5_nonvacuous` |
| [`Proposition31.lean`](Papers/arxiv_2111_12327/Proposition31.lean) | Section 3.1 (`lines 400–517`) | `proposition_3_1` (Proposition 3.1) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2111_12327/ErrataCounterexamples.lean) | Section 3 (`lines 402–829`) | `erratum_prop_3_1_real_square_and_reflection`, `erratum_remark_3_2_coord_sum_ratio`, `erratum_remark_3_3_gaussian_vanishing`, `erratum_line_592_missing_t`, `erratum_holder_young_subunity`, `erratum_line_824_ray_ibp` |

## Scope

- **Source discrepancies and repairs**: Four local technical discrepancies in Section 3 of `arXiv:2111.12327v1` are formally disproved by explicit counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2111_12327/ErrataCounterexamples.lean) and documented in [Formalization Notes](#formalization-notes), with repaired statements proved in [`RadialSliceIdentity.lean`](Papers/arxiv_2111_12327/RadialSliceIdentity.lean), [`Proposition31.lean`](Papers/arxiv_2111_12327/Proposition31.lean), [`PlanarRadialSlice.lean`](Papers/arxiv_2111_12327/PlanarRadialSlice.lean), [`Conv1DBound.lean`](Papers/arxiv_2111_12327/Conv1DBound.lean), [`SalemMultiplierDecay.lean`](Papers/arxiv_2111_12327/SalemMultiplierDecay.lean), and [`PlanarSalemRadial.lean`](Papers/arxiv_2111_12327/PlanarSalemRadial.lean).

## Formalization Notes

- **Source**: Guo-Dong Hong, Chun-Yen Shen, *The Group Action Method and Radial Projection*, `arXiv:2111.12327v1` (`https://arxiv.org/abs/2111.12327v1`, CC BY 4.0).

This section documents four local technical discrepancies identified in Section 3 of `main.tex`, together with formal counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2111_12327/ErrataCounterexamples.lean) and the sharp repaired statements formalized for Theorem 1.5.

### 1. Proposition 3.1: Missing Squared Norm and Unconjugated Reflection (`main.tex:402-406, 508`)

- **Compiled claim**: Proposition 3.1 writes the right-hand side as
  $$\int_{\mathbb{S}^{d-1}} \Bigl(\int_0^\infty \widehat{g_x(\cdot)|\cdot|^{d/2}}(t\omega)\, t^{d/2 - 1}\, dt\Bigr)^2 d\omega$$
  without taking the squared modulus $|\cdot|^2$ on the complex-valued Fourier integral, and the proof at `main.tex:508` replaces $-s\omega$ by $s\omega$ inside $\widehat{g_x(\cdot)|\cdot|^{d-\alpha}}$ without complex conjugation.
- **Formal counterexample**: [`Papers.arxiv_2111_12327.erratum_prop_3_1_real_square_and_reflection`](Papers/arxiv_2111_12327/ErrataCounterexamples.lean) constructs an explicit odd smooth compactly supported $g \in \mathcal{S}(\mathbb{R}^2, \mathbb{R})$ supported away from $0$ whose real radial Radon transform squared has strictly positive integral over $\mathbb{S}^1$, while the unnormed complex square has nonpositive real part (violating equality) and $\widehat{g_x(\cdot)|\cdot|}(-e_0) \neq \widehat{g_x(\cdot)|\cdot|}(e_0)$.
- **Repaired formalization**: [`Papers.arxiv_2111_12327.spatial_weight_eq_spherical_plancherel`](Papers/arxiv_2111_12327/RadialSliceIdentity.lean) and [`Papers.arxiv_2111_12327.proposition_3_1`](Papers/arxiv_2111_12327/Proposition31.lean) retain the squared modulus $\|\cdot\|^2$ and conjugate via $\overline{\widehat{h}(s\omega)} = \widehat{h}(-s\omega)$ for real-valued $h$.

### 2. Remark 3.2: Coordinate-Sum Weight Cancellation (`main.tex:521-528`)

- **Compiled claim**: Remark 3.2 states that for even $d$, $|y|^d \thicksim (\sum_{j=1}^d y_j)^{d/2} (\sum_{j=1}^d y_j)^{d/2}$, and replaces $|y|^{d/2}$ by $(y_1 + \dots + y_d)^{d/2}$ inside the spherical Plancherel control of the radial Radon transform.
- **Formal counterexample**: [`Papers.arxiv_2111_12327.erratum_remark_3_2_coord_sum_ratio`](Papers/arxiv_2111_12327/ErrataCounterexamples.lean) shows that for $d = 2$ at $v = (1, -1)$, $\|v\|^2 = 2$ while $(v_0 + v_1)^2 = 0$, and exhibits nonnegative Schwartz functions $g \in \mathcal{S}(\mathbb{R}^2, \mathbb{R})$ concentrated near $-v$ for which the ratio between $\int_{\mathbb{S}^1} (\int_0^\infty g(-t\omega) t\, dt)^2\, d\omega$ and the $(y_0 + y_1)$-weighted Fourier slice integral exceeds any $C > 0$.
- **Repaired formalization**: [`Papers.arxiv_2111_12327.planar_radialRadonTransform_sq_eq_sum_coord`](Papers/arxiv_2111_12327/PlanarRadialSlice.lean) expands $|y|^2 = y_0^2 + y_1^2$ and splits into the sum of the two individual coordinate weights $y_0$ and $y_1$.

### 3. Remark 3.3 & Section 3.1: Two-Sided Line Integral and Missing `t` Weight (`main.tex:532-561, 592, 595-600`)

- **Compiled claim**: Remark 3.3 replaces $\int_0^\infty$ inside the squared integral by the two-sided integral $\int_{-\infty}^\infty$ (as used at `main.tex:595-600`), and the specialized $d = 2$ display at `main.tex:592` omits the Jacobian factor $t = t^{d-1}$ inside $(\int_0^\infty g(x - t\omega)\, dt)^2$.
- **Formal counterexamples**:
  - [`Papers.arxiv_2111_12327.erratum_remark_3_3_gaussian_vanishing`](Papers/arxiv_2111_12327/ErrataCounterexamples.lean) exhibits the positive radial Gaussian $g(y) = e^{-\pi\|y\|^2}$, for which the two-sided line integral $\int_{-\infty}^\infty \widehat{g_0(\cdot)((\cdot)_0 + (\cdot)_1)}(t\omega)\, dt$ vanishes identically on $\mathbb{S}^1$ while the radial Radon $L^2$ integral is strictly positive (since $2\operatorname{Re}\int_0^\infty = \int_{-\infty}^\infty$ drops the imaginary part).
  - [`Papers.arxiv_2111_12327.erratum_line_592_missing_t`](Papers/arxiv_2111_12327/ErrataCounterexamples.lean) shows that omitting the radial factor $t$ inside $\int_0^\infty g(x - t\omega)\, dt$ violates comparability by arbitrarily large factors for nonnegative bumps supported far from the origin.
- **Repaired formalization**: [`Papers.arxiv_2111_12327.integral_fourier_line_eq_two_mul_re_Ioi`](Papers/arxiv_2111_12327/PlanarRadialSlice.lean) proves the exact $2\operatorname{Re}\int_0^\infty = \int_{-\infty}^\infty$ identity, while [`PlanarSalemRadial.lean`](Papers/arxiv_2111_12327/PlanarSalemRadial.lean) retains `radialRadonTransform` with weight $t$ and bounds the complex half-line integral $\|\int_0^\infty \cdot\, dt\|^2$ directly via `lineFourierIntegral` and Plancherel in the radial line variable.

### 4. Section 3.2: Sub-Unity Hölder/Young Exponents and Orthogonal Ray Derivatives (`main.tex:795-809, 824-829`)

- **Compiled claim**: In the convolution estimate (`main.tex:795-809`), choosing $p = (2 - s - \delta)^{-1}$ (and $(2 - s + \delta)^{-1}$) for $0 < s < 2$ is combined with Hölder's inequality and Young's convolution inequality $\||f * f|^2\|_p \le \|f\|_{4p/(2p+1)}^4$; later (`main.tex:824-829`), partial derivatives $\partial_{\xi_j}$ in ambient $\mathbb{R}^2$ are integrated by parts along the one-dimensional ray $t \mapsto t\omega$.
- **Formal counterexamples**:
  - [`Papers.arxiv_2111_12327.erratum_holder_young_subunity`](Papers/arxiv_2111_12327/ErrataCounterexamples.lean) verifies that when $s = 3/4$ and $\delta \in (0, 1/4)$, both $p, q \in (0, 1)$ lie strictly below $1$ (admitting no positive Hölder conjugate and violating the $L^p$ triangle inequality on disjoint unit intervals).
  - [`Papers.arxiv_2111_12327.erratum_line_824_ray_ibp`](Papers/arxiv_2111_12327/ErrataCounterexamples.lean) shows for radial Gaussians along $\omega = e_0$ that the $e_1$-derivative convolution integral at `main.tex:821` vanishes identically while the differentiated ray integral at `main.tex:828-829` is strictly negative.
- **Repaired formalization**: [`Conv1DBound.lean`](Papers/arxiv_2111_12327/Conv1DBound.lean) proves the weighted $L^2$ 1D convolution bound directly across the full parameter range $0 < s < 2$ and $2\alpha + s > 4$, while [`SalemMultiplierDecay.lean`](Papers/arxiv_2111_12327/SalemMultiplierDecay.lean) handles the spatial coordinate weight $y_j \mu^\varepsilon(y)$ via Schwartz multipliers prior to Fourier transformation so [`theorem_1_5`](Papers/arxiv_2111_12327/PlanarSalemRadial.lean) bounds both terms uniformly without raywise integration by parts.

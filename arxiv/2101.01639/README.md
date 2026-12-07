# 3D Orientation Estimation with Multiple 5G mmWave Base Stations (`arXiv:2101.01639v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical system model, Fisher information analysis, Orientation Error Bound (OEB), and $\mathrm{SO}(3)$ manifold optimization theory in:

> Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, Henk Wymeersch, *3D Orientation Estimation with Multiple 5G mmWave Base Stations*, `arXiv:2101.01639v1` (2021).

All formal results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, and Henk Wymeersch, *3D Orientation Estimation with Multiple 5G mmWave Base Stations* (`arXiv:2101.01639v1`), along with their formal repairs and counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2101_01639/ErrataCounterexamples.lean).

1. **Orthonormality normalization factor on the $\mathrm{O}(3)$ constraint null-space basis $\mathbf{M}$ (Section III-A prose before eq. (14), line 273, and Section III-C eq. (20), lines 328–335 of `3D_orientation_estimation.tex`)**:
   - **Compiled claim**: Section III-A requires $\mathbf{M}^\top \mathbf{M} = \mathbf{I}_{N-K}$ (for $N = 9$, $K = 6$, i.e. $\mathbf{I}_3$), and Section III-C eq. (20) defines
     $$\mathbf{M} = \begin{bmatrix} -\mathbf{r}_3 & \mathbf{0}_{3\times 1} & \mathbf{r}_2 \\ \mathbf{0}_{3\times 1} & -\mathbf{r}_3 & -\mathbf{r}_1 \\ \mathbf{r}_1 & \mathbf{r}_2 & \mathbf{0}_{3\times 1} \end{bmatrix}$$
     as an orthonormal basis for the null space of $\partial \mathbf{h}(\mathbf{r}) / \partial \mathbf{r}^\top$.
   - **Note**: For any $\mathbf{R} \in \mathrm{SO}(3)$, each column of $\mathbf{M}$ consists of two mutually orthogonal unit vectors ($\Vert \mathbf{r}_i \Vert = 1$), so $\mathbf{M}^\top \mathbf{M} = 2\mathbf{I}_3$ rather than $\mathbf{I}_3$ (missing a $1/\sqrt{2}$ normalization factor). Because $\mathbf{M}(\mathbf{M}^\top \mathcal{I}(\mathbf{r}) \mathbf{M})^{-1}\mathbf{M}^\top$ is invariant under nonzero scalar rescaling of $\mathbf{M}$ (proved in `constrained_crlb_smul_invariant` and `constrainedOrientationFIMInv_eq_normalized`), the resulting constrained Cramér–Rao inverse and OEB are unaffected, whereas the direct $\mathbf{M}^\top \mathbf{M} = \mathbf{I}_3$ claim in Section III-A (line 273) does not hold for the unnormalized matrix of eq. (20).
   - **Formal counterexample & repair**: Theorem `erratum_nullSpaceBasis_not_orthonormal` in `ErrataCounterexamples.lean` proves that at $\mathbf{R} = \mathbf{I}_3 \in \mathrm{SO}(3)$, `nullSpaceBasisMat R` satisfies $\mathbf{M}^\top \mathbf{M} = 2\mathbf{I}_3 \neq \mathbf{I}_3$. In `OrientationFIM.lean`, `transpose_mul_nullSpaceBasisMat` proves $\mathbf{M}^\top \mathbf{M} = 2\mathbf{I}_3$ and `normalizedNullSpaceBasisMat R := (Real.sqrt 2)⁻¹ • nullSpaceBasisMat R` restores $\tilde{\mathbf{M}}^\top \tilde{\mathbf{M}} = \mathbf{I}_3$ (`transpose_mul_normalizedNullSpaceBasisMat`).

2. **Missing square on the Euclidean error norm in the OEB inequality (Section III-C eqs. (21)–(22), line 341 of `3D_orientation_estimation.tex`)**:
   - **Compiled claim**: Equations (21)–(22) write
     $$\mathrm{OEB} = \sqrt{\mathrm{tr}(\mathcal{I}_{\mathrm{const}}^{-1}(\mathbf{r}))} \le \sqrt{\mathbb{E}\{\Vert \mathbf{r} - \hat{\mathbf{r}} \Vert\}} = \sqrt{\mathbb{E}\{\Vert \mathbf{R} - \hat{\mathbf{R}} \Vert_F^2\}}.$$
   - **Note**: Because $\mathrm{vec}(\mathbf{R})$ stacks the entries of $\mathbf{R}$, $\Vert \mathbf{r} - \hat{\mathbf{r}} \Vert_2^2 = \Vert \mathbf{R} - \hat{\mathbf{R}} \Vert_F^2$; the middle expression omits the exponent $2$ on $\Vert \mathbf{r} - \hat{\mathbf{r}} \Vert$.
   - **Formal counterexample & repair**: Theorem `erratum_oeb_missing_square` in `ErrataCounterexamples.lean` proves that for deterministic $\mathbf{R} = \mathbf{I}_3 \in \mathrm{SO}(3)$ and $\hat{\mathbf{R}} = -\mathbf{I}_3$, $\Vert \mathbf{r} - \hat{\mathbf{r}} \Vert = \sqrt{12}$ while $\Vert \mathbf{R} - \hat{\mathbf{R}} \Vert_F^2 = 12$, so $\sqrt{\Vert \mathbf{r} - \hat{\mathbf{r}} \Vert} = \sqrt{\sqrt{12}} \neq \sqrt{12}$. Theorem `trace_errorCovariance_vecMat3_frobenius` and `orientationErrorBound_le_sqrt_frobenius_mse` in `OrientationFIM.lean` establish the sharp bound $\mathrm{OEB} \le \sqrt{\mathbb{E}[\Vert \hat{\mathbf{R}} - \mathbf{R} \Vert_F^2]}$.

3. **Scalar Frobenius norm factor in place of matrix residual in the LS gradient (Section IV-B eq. (31), line 394 of `3D_orientation_estimation.tex`)**:
   - **Compiled claim**: Equation (31) writes
     $$\frac{\partial \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F^2}{\partial \mathbf{R}} = -2 \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F \mathbf{Q}^\top.$$
   - **Note**: For $\mathbf{U}, \mathbf{Q} \in \mathbb{R}^{3 \times |\mathcal{M}|}$, the gradient with respect to $\mathbf{R} \in \mathbb{R}^{3 \times 3}$ is $-2(\mathbf{U} - \mathbf{R}\mathbf{Q})\mathbf{Q}^\top \in \mathbb{R}^{3 \times 3}$ rather than $-2 \Vert \mathbf{U} - \mathbf{R}\mathbf{Q} \Vert_F \mathbf{Q}^\top$ (which has dimension $|\mathcal{M}| \times 3$ and differs even when $|\mathcal{M}| = 3$).
   - **Formal counterexample & repair**: Theorem `erratum_ls_gradient_norm_typo` in `ErrataCounterexamples.lean` instantiates the square case $|\mathcal{M}| = 3$ with $\mathbf{Q} = \mathbf{I}_3$, $\mathbf{R} = \mathbf{I}_3 \in \mathrm{SO}(3)$, and $\mathbf{U} = 2\mathbf{I}_3$, proving that $-2\sqrt{3}\,\mathbf{I}_3 \neq -2\,\mathbf{I}_3$. Theorem `hasFDerivAt_lsObjective` in `ManifoldEstimation.lean` proves that `lsObjectiveGrad U Q R = (-2 : ℝ) • ((U - R * Q) * Qᵀ)` is the exact Euclidean matrix gradient of `lsObjective U Q`.

## Source & Attribution

- **Title**: *3D Orientation Estimation with Multiple 5G mmWave Base Stations*
- **Author(s)**: Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, Henk Wymeersch
- **Copyright**: Copyright © 2021 Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, Henk Wymeersch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01639 (`arXiv:2101.01639v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, derivations, bounds, gradients, geometric identifiability properties, and the simulation geometry in `arXiv:2101.01639v1` (Sections I–V and Appendices A–B). Monte Carlo root-mean-square error curves and contour plots in Section V (computed empirically in Manopt and plotted in Figures 2–4) are empirical numerical experiments rather than mathematical theorems; the simulation configuration, benchmark orientation, and non-collinearity geometry of Section V are formally verified, while the empirical plots themselves are outside the mathematical theorem scope.

## Module Structure

- [`Papers/arxiv-2101.01639.lean`](Papers/arxiv_2101_01639/): umbrella module re-exporting all six submodules.
- [`SystemModel.lean`](Papers/arxiv_2101_01639/SystemModel.lean): Tait–Bryan $Z$–$Y'$–$X''$ rotation parameterization, $\mathrm{SO}(3)$ orthogonality, local frame relative vectors $\mathbf{q}_m$, elevation/azimuth AoAs, unit-direction reformulations, exact spherical-to-Cartesian inversion, downlink MIMO signal and SNR definitions, and single-BS non-identifiability vs. two-noncollinear-BS unique $\mathrm{SO}(3)$ identifiability.
- [`VonMisesFIM.lean`](Papers/arxiv_2101_01639/VonMisesFIM.lean): circular von Mises probability density, scalar and joint log-likelihood derivatives, step-by-step integral proof of $\mathcal{I}(\theta) = \kappa I_1(\kappa)/I_0(\kappa)$, and positive (semi)definiteness of the diagonal measurement FIM.
- [`OrientationFIM.lean`](Papers/arxiv_2101_01639/OrientationFIM.lean): column-major matrix vectorization, general constrained and unconstrained Cramér–Rao lower bounds, $\mathrm{O}(3)$ orthogonality constraints and $6 \times 9$ Jacobian, null-space basis matrix $\mathbf{M}$ and normalized counterpart $\tilde{\mathbf{M}} = 2^{-1/2}\mathbf{M}$, tangent-space skew-symmetry, and the Orientation Error Bound inequality $\mathrm{OEB} \le \sqrt{\mathbb{E}[\Vert \hat{\mathbf{R}} - \mathbf{R} \Vert_F^2]}$.
- [`ManifoldEstimation.lean`](Papers/arxiv_2101_01639/ManifoldEstimation.lean): Frobenius inner product, $\mathrm{SO}(3)$ tangent-space projection and polar retraction invariance, Riemannian gradient descent invariance on $\mathrm{SO}(3)$, least-squares objective and exact Euclidean gradient $-2(\mathbf{U} - \mathbf{R}\mathbf{Q})\mathbf{Q}^\top$, matrix calculus chain rules, elevation/azimuth AoA gradients, and maximum-likelihood cost gradient.
- [`ScenarioAndWitnesses.lean`](Papers/arxiv_2101_01639/ScenarioAndWitnesses.lean): Section V 2-BS and 3-BS geometry, benchmark rotation, and joint satisfiability / tightness witnesses.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2101_01639/ErrataCounterexamples.lean): formal counterexamples documenting compiled typographical/normalization discrepancies in `## Formalization Notes`.

## Verification

Verified on the frozen `HEAD` commit with scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2101_01639'`, and `lake exe axioms --module 'Papers.arxiv_2101_01639'` (all declarations depend solely on standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`).

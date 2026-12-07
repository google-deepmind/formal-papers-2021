# Accelerated Derivative-Free Nonlinear Least-Squares Applied to the Estimation of Manning Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors**: E. G. Birgin and J. M. Martínez  
**Publication**: *Computational Optimization and Applications* **81** (2022), 689–715, DOI `10.1007/s10589-021-00344-w`  
**arXiv Version**: `arXiv:2104.02823v1` (dated April 6, 2021)  
**Umbrella Module**: `Papers/arxiv_2104_02823.lean` (`Papers.arxiv_2104_02823`)

## Formalization Notes

**Paper**: E. G. Birgin and J. M. Martínez, *Accelerated derivative-free nonlinear least-squares applied to the estimation of Manning coefficients*, *Computational Optimization and Applications* **81** (2022), 689–715 (`arXiv:2104.02823v1`, DOI `10.1007/s10589-021-00344-w`).

None.

## Source & Attribution

- **Title**: *Accelerated derivative-free nonlinear least-squares applied to the estimation of Manning coefficients*
- **Author(s)**: E. G. Birgin, J. M. Martínez
- **Copyright**: Copyright © 2021 E. G. Birgin, J. M. Martínez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02823 (`arXiv:2104.02823`); DOI: https://doi.org/10.1007/s10589-021-00344-w; Computational Optimization and Applications 81, pp. 689-715, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized in full**:
  - **Section 1 (`Introduction`)**: the nonlinear least-squares problem (``), the
    pure Sequential Secant Method (``) defined via the Moore–Penrose pseudoinverse
    $Y_k^\dagger$, its global confinement to the affine subspace through $x^0$ spanned by
    $\{s^{-1}, \dots, s^{-p}\}$, and proper-subspace trapping whenever $p < n$ or the secant step
    increments become linearly dependent.
  - **Section 2 (`General optimization framework`, ``)**: constrained minimization
    $\min_{x \in \Omega} f(x)$ (``) on a closed convex set $\Omega \subseteq \mathbb{R}^n$
    equipped with the Euclidean inner product $\langle \cdot, \cdot \rangle$ and an arbitrary
    vector-space norm $\|\cdot\|$ (`Seminorm ℝ (EuclideanSpace ℝ (Fin n))`), Algorithm 2.1
    (``, ``, ``, ``), Lemma 2.1
    (``), Lemma 2.2 (``, ``, ``,
    ``), Lemma 2.3 (``, ``), Lemma 2.4
    (``, ``), Theorem 2.1 (``), the almost-sure
    subsequence alignment property for independent uniform spherical directions (`Remark`, lines
    574–582), and a two-dimensional constrained closed-ball trajectory witness.
  - **Section 3 (`Practical algorithm for nonlinear least-squares`, ``)**: the
    least-squares objective $f(x) = \frac{1}{2}\|F(x)\|_2^2$ (``, ``)
    and its Fréchet/gradient calculus $\nabla f(x) = DF(x)^* F(x)$; Algorithm 3.1
    (``, ``) and the complete transfer of Lemmas 2.1–2.4 and
    Theorem 2.1 (lines 645–647), including exact first-order stationarity $\nabla f(x_*) = 0$;
    Subsection 3.1's affine-subspace reduction $\mathcal{T}_k(d) = x^k + M_k d$ (``,
    ``); Subsection 3.2's variable-node piecewise-linear spline reduction
    $\mathcal{S}_k(v, p) = x^k + d(v, p)$ with repeated-node deduplication and coincident-node
    value averaging (``, ``); and Subsection 3.3's trial-augmented
    Sequential Secant Acceleration Algorithm (``) together with its minimum-norm
    secant least-squares characterization, affine-model exactness, and subspace-escape witness.
  - **Section 4 (`Estimation of Manning coefficients in the Saint-Venant equation`,
    ``)**: the one-dimensional Saint-Venant conservation of mass
    (``) and momentum (``) PDEs, steady uniform rectangular-channel
    equilibria, explicit Lax–Friedrichs finite-difference time stepping with artificial diffusion,
    full and subsampled space-time observation least-squares objectives (``,
    ``), the relative stopping tolerance (``), the out-of-sample
    prediction acceptability criterion (``), the end-to-end global convergence bridge
    from Lax–Friedrichs channel residuals to Algorithm 3.1, and a concrete multi-dimensional
    ($n_x = 2$, $|S| = 3$) Lax–Friedrichs Manning-estimation trajectory witness.
- **Outside formal theorem scope**:
  - **Section 4.1 (`Numerical results`, Subsections 4.1.1–4.1.5, ``–``)**:
    empirical Fortran 90 benchmark runs, CPU timings, iteration/evaluation counts, boxplots
    (Figures 1–6), and empirical solver comparison tables against BOBYQA and DFBOLS (Tables 1–2)
    are computational experiments rather than mathematical theorems. The mathematical stopping
    condition (``) and prediction acceptability definition (``)
    introduced in Section 4.1.1 are formalized in `SaintVenantModel.lean` and
    `PracticalAlgorithm.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Contents |
|:--- |:--- |:--- |
| Section 1 (``, ``) | `Papers/arxiv_2104_02823/SecantAcceleration.lean` | Pure Sequential Secant iteration $x^{k+1} = x^k - S_k Y_k^\dagger F(x^k)$, global affine-subspace confinement, and proper-subspace trapping under $p < n$ or linear dependence |
| Section 2 (``, Algorithm 2.1, Lemmas 2.1–2.4, Theorem 2.1) | `Papers/arxiv_2104_02823/GeneralFramework.lean` | Arbitrary norms on $\mathbb{R}^n$, linearized trust-region subproblem, target-relative nonmonotone Armijo backtracking, Lemmas 2.1–2.4, and Theorem 2.1 |
| Section 2 Remark (`` spherical plausibility) & 2D constrained witness | `Papers/arxiv_2104_02823/GeneralFrameworkWitness.lean` | Almost-sure spherical subsequence alignment and two-dimensional constrained closed-ball trajectory witness |
| Section 3 (``, ``), Subsections 3.1–3.2 (``, ``) | `Papers/arxiv_2104_02823/DimensionReduction.lean` | Least-squares objective $f(x) = \frac{1}{2}\|F(x)\|_2^2$ and gradient calculus, affine-subspace reduction $\mathcal{T}_k$, variable-node linear-spline reduction $\mathcal{S}_k$ with node deduplication and averaging |
| Subsection 3.3 (``) | `Papers/arxiv_2104_02823/SecantAcceleration.lean` | Trial-augmented Sequential Secant Acceleration $x^k_{\mathrm{accel}} = x^k - S_k Y_k^\dagger F(x^k)$, unconditional descent, minimum-norm secant optimality, affine exactness, and subspace-escape witness |
| Section 3 (Algorithm 3.1, lines 604–647) & transfer of Lemmas 2.1–2.4 and Theorem 2.1 | `Papers/arxiv_2104_02823/PracticalAlgorithm.lean` | Algorithm 3.1 step/run predicates, integration of $\mathcal{T}_k$, $\mathcal{S}_k$, and secant acceleration, eventual fallback under positive residual gap, and Lemmas 2.1–2.4 and Theorem 2.1 for Algorithm 3.1 |
| Section 4 convergence bridge (``–``) & multi-dimensional witness | `Papers/arxiv_2104_02823/ManningEstimation.lean` | End-to-end Algorithm 3.1 global convergence on Lax–Friedrichs channel residuals and multi-dimensional ($n_x = 2$, $|S| = 3$) Manning-estimation trajectory witness |
| Section 4 (``, ``–``) | `Papers/arxiv_2104_02823/SaintVenantModel.lean` | 1D Saint-Venant mass/momentum PDEs, rectangular steady uniform equilibrium, Lax–Friedrichs time stepping, Manning least-squares residual vector, stopping tolerance, and prediction acceptability |

## Theorem and Formula Correspondence

| Source Item (`bmsesem.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, eq. `` & affine confinement (lines 192–205) | `Papers.arxiv_2104_02823.pureSecantNext`, `Papers.arxiv_2104_02823.pureSecantIter_mem_affineSubspace`, `Papers.arxiv_2104_02823.exists_affineSubspace_finrank_lt_of_lt`, `Papers.arxiv_2104_02823.exists_affineSubspace_finrank_lt_of_not_linearIndependent` |
| Section 2, Algorithm 2.1 (``, ``, ``, ``) | `Papers.arxiv_2104_02823.IsSubproblemDirection`, `Papers.arxiv_2104_02823.IsTargetArmijoDescent`, `Papers.arxiv_2104_02823.IsBacktrackingStep`, `Papers.arxiv_2104_02823.IsAlg21Step`, `Papers.arxiv_2104_02823.IsAlg21Run` |
| Lemma 2.1 (``) | `Papers.arxiv_2104_02823.alg21_trial_and_next_wellDefined`, `Papers.arxiv_2104_02823.alg21_wellDefined`, `Papers.arxiv_2104_02823.exists_isAlg21Run` |
| Lemma 2.2 (``, ``, ``, ``) | `Papers.arxiv_2104_02823.alg21_summable_stepsize_sq_mul_sub`, `Papers.arxiv_2104_02823.alg21_tendsto_stepsize_sq_mul_sub_zero`, `Papers.arxiv_2104_02823.alg21_tendsto_stepsize_zero_or_subseq_tendsto`, `Papers.arxiv_2104_02823.alg21_stepsize_dichotomy` |
| Lemma 2.3 (``, ``) | `Papers.arxiv_2104_02823.alg21_exists_clusterPt_and_inner_gradient_nonneg` |
| Lemma 2.4 (``, ``) | `Papers.arxiv_2104_02823.alg21_inner_gradient_nonneg_of_norm_le` |
| Theorem 2.1 (``) | `Papers.arxiv_2104_02823.alg21_global_convergence`, `Papers.arxiv_2104_02823.alg21_global_convergence_of_sublevel_bounded`, `Papers.arxiv_2104_02823.alg21_global_convergence_euclidean` |
| Section 2 Remark (lines 574–582) | `Papers.arxiv_2104_02823.ae_exists_infinite_subseq_tendsto_sphere` |
| Section 3, eqs. `` & `` | `Papers.arxiv_2104_02823.nonlinearLeastSquaresObj`, `Papers.arxiv_2104_02823.gradient_nonlinearLeastSquaresObj` |
| Section 3, Algorithm 3.1 (``, ``) & convergence transfer (lines 645–647) | `Papers.arxiv_2104_02823.IsAlg31Step`, `Papers.arxiv_2104_02823.IsAlg31Run`, `Papers.arxiv_2104_02823.alg31_wellDefined`, `Papers.arxiv_2104_02823.alg31_stepsize_dichotomy`, `Papers.arxiv_2104_02823.alg31_eventually_isAlg21Step_of_boundedAway`, `Papers.arxiv_2104_02823.alg31_exists_clusterPt_and_inner_gradient_nonneg`, `Papers.arxiv_2104_02823.alg31_inner_gradient_nonneg_of_norm_le`, `Papers.arxiv_2104_02823.alg31_gradient_eq_zero_of_boundedAway`, `Papers.arxiv_2104_02823.alg31_adjoint_fderiv_eq_zero_of_boundedAway`, `Papers.arxiv_2104_02823.alg31_global_convergence`, `Papers.arxiv_2104_02823.alg31_global_convergence_of_contDiff` |
| Subsection 3.1 (``, ``) | `Papers.arxiv_2104_02823.affineReductionMap`, `Papers.arxiv_2104_02823.affineReducedObj`, `Papers.arxiv_2104_02823.range_affineReductionMap`, `Papers.arxiv_2104_02823.finrank_direction_affineReductionMap_le` |
| Subsection 3.2 (``, ``) | `Papers.arxiv_2104_02823.splineSubdivision`, `Papers.arxiv_2104_02823.splineAvgVal`, `Papers.arxiv_2104_02823.splineInterp`, `Papers.arxiv_2104_02823.splineInterp_perm`, `Papers.arxiv_2104_02823.splineReductionMap`, `Papers.arxiv_2104_02823.splineReducedObj` |
| Subsection 3.3 (``) | `Papers.arxiv_2104_02823.accelCandidate`, `Papers.arxiv_2104_02823.accelNextIter`, `Papers.arxiv_2104_02823.half_norm_sq_accelNextIter_le`, `Papers.arxiv_2104_02823.existsUnique_minNorm_secant_weights`, `Papers.arxiv_2104_02823.accelNextIter_eq_accelCandidate_of_affine`, `Papers.arxiv_2104_02823.exists_secant_subspace_escape_witness` |
| Section 4, eqs. `` & `` | `Papers.arxiv_2104_02823.saintVenantMassResidual`, `Papers.arxiv_2104_02823.saintVenantMomentumResidual`, `Papers.arxiv_2104_02823.IsSaintVenantClassicalSolOn`, `Papers.arxiv_2104_02823.isSaintVenantClassicalSolOn_steady_uniform` |
| Section 4, eqs. ``, ``, ``, `` | `Papers.arxiv_2104_02823.laxFriedrichsForwardObs`, `Papers.arxiv_2104_02823.manningSumSq`, `Papers.arxiv_2104_02823.manningResidualVec`, `Papers.arxiv_2104_02823.MeetsStoppingTolerance`, `Papers.arxiv_2104_02823.predictionRelError`, `Papers.arxiv_2104_02823.IsAcceptablePrediction`, `Papers.arxiv_2104_02823.manning_laxFriedrichs_alg31_global_convergence`, `Papers.arxiv_2104_02823.exists_manning_laxFriedrichs_alg31_witness` |

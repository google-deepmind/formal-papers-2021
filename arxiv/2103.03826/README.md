# Entropy-Stable Discontinuous Galerkin Difference Methods for Hyperbolic Conservation Laws

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, theorems, lemmas, remarks, analytical benchmarks, and
discretization identities from Ge Yan, Sharanjeet Kaur, Jeffery W. Banks, and Jason E. Hicken,
*"Entropy-stable discontinuous Galerkin difference methods for hyperbolic conservation laws"*
(`arXiv:2103.03826v1`).

## Source & Attribution

- **Title**: *Entropy-stable discontinuous Galerkin difference methods for hyperbolic conservation laws*
- **Author(s)**: Ge Yan, Sharanjeet Kaur, Jeffery W. Banks, Jason E. Hicken
- **Copyright**: Copyright © 2021 Ge Yan, Sharanjeet Kaur, Jeffery W. Banks, Jason E. Hicken (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03826 (`arXiv:2103.03826v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All Lean declarations in `Papers/arxiv-2103.03826/` and its reusable prerequisite
  `PaperLib.NumericalAnalysis.SummationByParts.Multidimensional` are formalized under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom
  axioms, and zero external megatheorem axioms.
- Every mathematical claim, theorem, lemma, definition, and analytical remark in the compiled body
  of `template.tex` (Sections 2–5 and Appendix A) is proved on
  canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`, together with joint
  non-vacuity instantiations on a 4-triangle mesh of $(0, 1)^2$ and the 2D compressible Euler
  system with Ismail–Roe two-point fluxes.
- Two statement discrepancies in the printed LaTeX source (Eq. (36) at line 751
  and Eq. (37) at lines 828–836) are formalized with constructive disproofs
  of the literal printed expressions alongside the repaired formulations and full downstream proofs;
  see [Formalization Notes](#formalization-notes).
- Numerical simulation runs, curved mesh generation, and empirical plots/tables in Section 5
  (MFEM/Newton/secant solver runs, curved quarter-annulus mesh and density plots `fig:mesh1`–`fig:density1`,
  empirical $L^2$ error and drag convergence plots `fig:solution_l2_results`, `fig:dofs`,
  `fig:l2_results`, unsteady vortex simulation plots `fig:unsteady_sample`,
  `fig:entropy_conservative_change`, `fig:entropy_stable_change`, 1152-element numerical spectrum
  plots and tables `fig:entropy_conservative_eigen`, `fig:entropy_stable_eigen`, `tab:max_real`,
  and 200–800-element shock-tube simulation profiles/$L^1$ table `tab:sodshock_error`,
  `fig:sod_shock`), as well as the prose-only conclusion section (Section 6), are empirical/prose
  experiments rather than formal theorems; their underlying mathematical definitions, error norms,
  exact solutions, Jacobian eigenvalue equivalences, and initial data are formalized.

## Module Map

### Reusable Library Prerequisite (`PaperLib`)

- `PaperLib.NumericalAnalysis.SummationByParts.Multidimensional`: paper-independent
  multidimensional diagonal-norm summation-by-parts (SBP) framework on bounded finite-perimeter
  domains in $\mathbb{R}^d$ (building on `PaperLib.Analysis.ConvexPolyhedronSobolev`,
  `PaperLib.NumericalAnalysis.Quadrature.SimplexPrism`, and `TauCeti.Analysis.BoundedVariation`):
  - Multivariate polynomial evaluation `evalMvPoly`, $C^\infty$ smoothness, directional Fréchet
    derivatives, and open-set polynomial rigidity.
  - Reduced-boundary Gauss–Green formula `integral_evalMvPoly_pderiv_eq_boundaryNormalIntegral`,
    bounded open polyhedra (`isFinitePerimeterDomain_openPolyhedron`,
    `boundaryNormalIntegral_openPolyhedron`), and tessellation interior-face cancellation
    (`sum_boundaryNormalIntegral_tessellation`).
  - Generalized multivariate Vandermonde injectivity and Gram positive-definiteness
    (`posDef_transpose_mul_mvVandermonde`).
  - `IsMultidimSBPOperator`, exactness necessity (`isExactMvQuadrature_of_diag_isMultidimSBPOperator`,
    $2p - 1$), constructive existence from $2p$-exact positive-weight quadrature
    (`exists_diag_isMultidimSBPOperator_of_isExactMvQuadrature`), and 2D unit-triangle Stroud rules.

### Paper Formalization (`Papers.arxiv_2103_03826`)

- [`Papers/arxiv-2103.03826.lean`](Papers/arxiv_2103_03826/): top-level export module importing all
  modules below.
- [`Defs.lean`](Papers/arxiv_2103_03826/Defs.lean) (§2.1–2.3, §3.2–3.3, §4, §5.1, §5.5): DGD stencil extraction
  `stencilExtract`, centroid Vandermonde `centroidVandermonde`, coefficient matrix `dgdCoeffMatrix`,
  basis/interpolation polynomials `dgdStencilBasisPoly` / `dgdLocalBasisPoly` /
  `dgdLocalInterpPoly`, prolongation matrix `prolongationMatrix`, Frobenius norm `frobeniusNormSq`,
  global matrices `dgdMassMatrix`, `dgdStiffnessMatrix`, `dgdBoundaryMatrix`, `dgdSkewMatrix`,
  `dgdDerivMatrix`, weak/strong advection operators, entropy symmetrization and flux predicates
  `IsEntropySymmetrized` / `IsEntropyFlux`, Kronecker system operators `sysProlongation` /
  `sysNormMatrix`, SBP entropy predicates `IsEntropyConservativeSBP` / `IsEntropyStableSBP`,
  semi-discrete DGD residual, midpoint and RRK operators (`rrkUpdate`, `rrkResidual`), forward-Euler
  residual and linearized Jacobians (`dgdMassJacobian`, `dgdSpatialJacobian`,
  `dgdLinearizedMatrix`), and graph stencil construction `graphStencilFinset`.
- [`SBPRelation.lean`](Papers/arxiv_2103_03826/SBPRelation.lean) (§3.1–3.3, Lemma 1, Theorems 1–2, Appendix A):
  prolongation exactness on $\mathbb{P}_p(\mathbb{R}^d)$, DGD-from-SBP matrix assembly identities
  (`dgd_sbp_matrices`), equivalence between prolonged diagonal-norm SBP and DGD weak discretizations
  for 2D linear advection (`forall_sbpAdvectionWeakTerm2D_prolonged_hasDerivAt_iff`, Theorem 1),
  mass positive definiteness (`posDef_dgdMassMatrix`), and dense-norm multidimensional SBP structure
  of global DGD derivative operators (`isMultidimSBPOperator_dgdDerivMatrix`, Theorem 2).
- [`BasisProlongation.lean`](Papers/arxiv_2103_03826/BasisProlongation.lean) (§2.1–2.3, §5.1, Figures 1–2): stencil
  interpolation and least-squares polynomial exactness, 1D odd/even symmetric-stencil benchmarks
  ($p = 1$ non-interpolatory `evalMvPoly_dgdStencilBasisPoly_sym1D_deg1_center_ne_one` vs. $p = 2$
  interpolatory `evalMvPoly_dgdStencilBasisPoly_sym1D_deg2`, `fig:dgd_basis`),
  minimum-Frobenius-norm prolongation uniqueness (`eq_prolongationMatrix_iff_frobeniusNormSq_le`,
  Remark 1), integral-to-matrix advection equivalence
  (`dgdAdvectionIntegralWeakTerm2D_eq_dgdAdvectionWeakTerm2D`), common-stencil sparsity and nonzero
  off-diagonal mass coupling (§2.3 remarks), and monotonicity, stabilization, and Figure 2
  triangular-patch benchmarks (`fig2PatchGraph`, `graphStencilFinset_fig2Patch_deg0`,
  `card_graphStencilFinset_fig2Patch_deg1`, `card_graphStencilFinset_fig2Patch_deg2`).
- [`SquareMesh.lean`](Papers/arxiv_2103_03826/SquareMesh.lean): explicit 4-triangle diagonal tessellation `squareTriElem`
  of $(0, 1)^2$, degree-2 edge-midpoint quadrature exactness, dual-graph stencils, stacked
  prolongation full rank (`rank_stackedProlongationTranspose_squareTri`), and unconditional
  instantiations of Theorem 1 (`squareTri_thm1_advection_equiv`), Theorem 2
  (`squareTri_thm2_dgd_isMultidimSBP`), and off-diagonal mass coupling
  (`dgdMassMatrix_squareTri_offDiag_ne_zero`).
- [`SquareSBP7.lean`](Papers/arxiv_2103_03826/SquareSBP7.lean) (§5.3, 7-node SBP-$\Gamma$): quarter-annulus domain
  `quarterAnnulus`, discrete $L^2$ error norm `discreteL2Error`, and a 7-node diagonal-norm,
  diagonal-boundary SBP-$\Gamma$ operator on `squareTriElem` satisfying `IsMultidimSBPOperator`
  and Theorem 2 (`squareTri7_thm2_dgd_isMultidimSBP`).
- [`EntropyStable.lean`](Papers/arxiv_2103_03826/EntropyStable.lean) (§4.1–4.4, §5.5, Theorem 3):
  symmetrization / entropy-flux equivalence (`isEntropySymmetrized_of_isEntropyFlux`,
  `exists_contDiffOn_isEntropyFlux_of_isEntropySymmetrized`), continuous 2D entropy conservation,
  SBP and DGD semi-discrete entropy stability and conservation (`dgd_semidiscrete_entropy_stable`,
  `dgd_semidiscrete_entropy_conservative`, Theorem 3), prolongation non-commutativity
  (`exists_prolongation_entropyVar_noncommute`, §4.3 remark), conservative-variable conversion
  (`dgd_semidiscrete_entropy_stable_of_consState`, §4.3 remark), midpoint non-conservation witness
  (`exists_midpoint_entropy_mismatch`), RRK single- and multi-step entropy conservation and
  dissipation (`dgdGlobalEntropy_rrk_trajectory_eq`, `dgdGlobalEntropy_rrk_trajectory_le`),
  forward-Euler nonlinear Jacobian coupling (`exists_dgdForwardEulerResidual_nonconstant_jacobian`,
  Remark 7), positive-definite mass Jacobian `posDef_dgdMassJacobian`, generalized
  eigenvalue equivalence `dgdLinearizedMatrix_mulVec_eq_neg_smul_iff`, and nonlinear entropy
  stability coexisting with linear instability
  (`exists_entropyStable_dgd_linearly_unstable_at_nonzero`, §5.5 remark).
- [`EulerModels.lean`](Papers/arxiv_2103_03826/EulerModels.lean) (§5.2): canonical 2D compressible Euler fluxes,
  thermodynamic entropy pair, strict convexity (`strictConvexOn_euler2DEntropy`), entropy-variable
  inverse mapping `euler2DConsOfEntropyVar`, and disproofs of symmetrizability and entropy-flux
  existence for the literal printed $y$-flux (`not_isEntropySymmetrized_euler2DFluxYPrinted`,
  `not_exists_isEntropyFlux_euler2DFluxYPrinted`).
- [`IsmailRoeFlux.lean`](Papers/arxiv_2103_03826/IsmailRoeFlux.lean) (§5.2): Ismail–Roe parameter vector and two-point
  2D Euler fluxes (`ismailRoe2DFluxX`, `ismailRoe2DFluxY`), symmetry, consistency, entropy
  conservation (`isEntropyConservativeFlux_ismailRoe2DFluxX`,
  `isEntropyConservativeFlux_ismailRoe2DFluxY`), and scalar-dissipation entropy stability
  using `PaperLib.Analysis.Real.LogarithmicMean` and
  `PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux`.
- [`VortexAndShockTube.lean`](Papers/arxiv_2103_03826/VortexAndShockTube.lean) (§5.4, §5.6): mass-residual counterexamples
  for the literal printed unsteady vortex (`printedVortex_massResidual_momentum_ne_zero`,
  `printedVortex_massResidual_velocity_ne_zero`), repaired exact periodic isentropic 2D Euler
  vortex (`unsteadyVortexCons_mem_admissible`, `unsteadyVortexCons_periodic_shift`,
  `euler2DThermoEntropy_unsteadyVortexCons`, `unsteadyVortexCons_euler2D_pde`), and modified Sod
  shock-tube initial data (`sodModifiedInit1D`, `sodModifiedInit2D`, admissibility, and
  $\mathcal{W}_1$ jump $\ln 10 \ne 0$).
- [`IntendedDomain.lean`](Papers/arxiv_2103_03826/IntendedDomain.lean): centroid-ball stencil remark
  (`ballStencil_squareTri_eq_squareStencil`, §5.1), positive definiteness of
  $\partial \bm{\mathcal{U}} / \partial \bm{\mathcal{W}}$
  (`posDef_vecJacobian_euler2DConsOfEntropyVar`), concrete 2D Euler Ismail–Roe SBP residual
  `euler2DSBPResidual`, and joint non-constant instantiations of Theorem 3, §4.3
  conservative-variable conversion (Remark 6), Remark 7, RRK steps, and §5.5 Jacobians on the
  4-triangle mesh (`euler2DLineSol_isDGDSemidiscreteSol`, `squareTri7_euler2D_thm3_conservative`,
  `squareTri7_euler2D_thm3_stable_strict`, `squareTri7_euler2D_rmk5_stable`,
  `squareTri7_euler2D_rrk_step_strict`, `squareTri7_euler2D_posDef_massJacobian`,
  `isDGDSemidiscreteSol_const`, `periodic2Elem_isDGDSemidiscreteSol`).

## Formalization Notes

During formalization of Ge Yan, Sharanjeet Kaur, Jeffery W. Banks, and Jason E. Hicken,
*"Entropy-stable discontinuous Galerkin difference methods for hyperbolic conservation laws"*
(`arXiv:2103.03826v1`), two local formula discrepancies were identified in the compiled LaTeX
source (`template.tex`). In both cases, the formalization provides
constructive counterexample theorems for the literal printed expressions under standard Lean axioms
alongside the repaired definitions and all downstream proofs:

1. **Fourth component of the $y$-direction Euler flux** (Eq. (36),
   `template.tex:751`):
   - **Printed formula**: The energy flux in $\bm{\mathcal{F}}_y$ is printed as $(e + p) u$ instead
     of $(e + p) v$.
   - **Discrepancy & disproof**: Under the printed formula (`euler2DFluxYPrinted`), the
     symmetrizability condition $\nabla^2 \mathcal{S}\, (D\bm{\mathcal{F}}_y) =
     [\nabla^2 \mathcal{S}\, (D\bm{\mathcal{F}}_y)]^\top$ (Eq. (21)) and the
     existence of an entropy flux $\nabla \mathcal{G}_y = (D\bm{\mathcal{F}}_y)^\top
     \bm{\mathcal{W}}$ (Eq. (22)) fail at the admissible air state
     $[1, 0, 1, 3]^\top$ ($\gamma = 7/5$). This is proved by
     `Papers.arxiv_2103_03826.not_isEntropySymmetrized_euler2DFluxYPrinted` and
     `Papers.arxiv_2103_03826.not_exists_isEntropyFlux_euler2DFluxYPrinted`.
   - **Repair**: Replacing the fourth entry of $\bm{\mathcal{F}}_y$ with $(e + p) v$ yields
     `Papers.arxiv_2103_03826.euler2DFluxY`, which is proved entropy-symmetrized and compatible
     with `euler2DEntropyFluxY` (`isEntropyFlux_euler2DFluxY`, `isEntropySymmetrized_euler2DFluxY`)
     and consistent with the Ismail–Roe two-point flux `ismailRoe2DFluxY`
     (`isEntropyConservativeFlux_ismailRoe2DFluxY`).

2. **Two-dimensional unsteady isentropic vortex formulas** (Eq. (37),
   `template.tex:828-836`):
   - **Printed formula**: The printed expressions contain an extra factor of $\rho$ in $u$ and $v$,
     omit the scaling factor $k^2$ and $-k t$ in $f(x, y, t)$ (writing
     $1 - ((x - x_0 - t)^2 + (y - y_0)^2)$) and $-k t$ in $v$, and print $k^2 p / (\gamma - 1)$
     instead of $p / (\gamma - 1)$ in $e$.
   - **Discrepancy & disproof**: At the paper's benchmark parameters
     $(\gamma, M, \epsilon, k, x_0, y_0) = (7/5, 1/2, 1, 15, 1/2, 1/2)$ and evaluation point
     $(x, y, t) = (3/2, 1/2, 0)$, the printed formulas fail the 2D mass-conservation equation under
     both momentum and velocity interpretations, as proved by
     `Papers.arxiv_2103_03826.printedVortex_massResidual_momentum_ne_zero` and
     `Papers.arxiv_2103_03826.printedVortex_massResidual_velocity_ne_zero`.
   - **Repair**: Removing the extra factor of $\rho$, restoring $f(x, y, t) = 1 - k^2 ((x - x_0 - k
     t)^2 + (y - y_0)^2)$ and $x - x_0 - k t$ in $v$, and setting $e = p / (\gamma - 1) +
     \frac{1}{2} \rho (u^2 + v^2)$ with $p = (k^2 / (\gamma M^2)) \rho^\gamma$ gives
     `Papers.arxiv_2103_03826.unsteadyVortexCons`, which is proved globally admissible on
     $\mathbb{R} \times \mathbb{R}^2$, advectively periodic of period $T = 1 / k$, isentropic,
     and an exact solution to the full 2D compressible Euler system
     (`unsteadyVortexCons_mem_admissible`, `unsteadyVortexCons_periodic_shift`,
     `euler2DThermoEntropy_unsteadyVortexCons`, `unsteadyVortexCons_euler2D_pde`).

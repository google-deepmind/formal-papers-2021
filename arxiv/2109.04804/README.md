# Two-Derivative Deferred Correction Time Discretization for the Discontinuous Galerkin Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of **Jonas Zeifang** and **Jochen Schuetz**,
*Two-derivative deferred correction time discretization for the discontinuous Galerkin method*,
`arXiv:2109.04804v1` (published in *Journal of Computational Physics* 464 (2022), 111353).

All definitions, lemmas, propositions, theorems, and counterexamples are proved unconditionally
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no incomplete
proofs and zero external theorem assumptions.

## Source & Attribution

- **Title**: *Two-derivative deferred correction time discretization for the discontinuous Galerkin method*
- **Author(s)**: Jonas Zeifang, Jochen Schuetz
- **Copyright**: Copyright © 2021 Jonas Zeifang, Jochen Schuetz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.04804 (`arXiv:2109.04804`, version `arXiv:2109.04804v1`); DOI: https://doi.org/10.1016/j.jcp.2022.111353; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Zeifang and Schuetz couple implicit Hermite–Birkhoff predictor–corrector (`HBPC(q, k_max)`)
two-derivative deferred correction time integration with the collocated Gauss–Legendre nodal
discontinuous Galerkin spectral element method (DGSEM) for nonlinear hyperbolic conservation laws
and compressible Navier–Stokes equations:

1. **Continuous Two-Derivative Formulation (Section 1)**: For a smooth conservation law
   `w_t + ∇_x · F(w) = 0`, differentiating in time and substituting `w_t = R^(1)(w) := -∇_x · F(w)`
   yields `w_{tt} = R^(2)(w, R^(1)(w)) := -∇_x · (DF(w)[R^(1)(w)])`.
2. **Hermite–Birkhoff Deferred Correction `HBPC(q, k_max)` (Section 2 & Appendix)**: Starting from
   a fourth-order two-point implicit Hermite–Taylor predictor across adjacent stage abscissae
   `[c_{l-1}, c_l]` (local Peano-5 defect `O(Δt^5)`), `k_max` implicit deferred correction sweeps
   paired with an `s`-stage two-derivative Hermite–Birkhoff quadrature rule of order `q` gain one
   order per sweep up to the quadrature ceiling, achieving global accuracy `O(Δt^{min(4 + k_max, q)})`
   (specifically `q ∈ {4, 6, 8}` for `s ∈ {2, 3, 4}`).
3. **Two-Derivative Gauss–Legendre DGSEM & Extended Linear Algebra (Section 3)**: Discretizing
   `R^(1)_h(w)` and `R^(2)_h(w, σ)` on curvilinear quadrilateral Gauss–Legendre tensor-product
   elements introduces the auxiliary stage variable `σ = R^(1)_h(w)` to avoid squaring the element
   communication stencil. Because `∂R^(2)_h/∂σ = ∂R^(1)_h/∂w` identically (and `∂R^(2)_h/∂w = 0` for
   linear fluxes), the `2 × 2` block Newton Jacobian `𝒥` reuses `∂R^(1)_h/∂w` across three blocks,
   admits an exact `O(Δt^2)` Schur complement factorization, and supports element-local block-Jacobi
   preconditioners `BJ_ext` and `BJ^H_ext` inverted via `2 × 2` block Schur elimination.
4. **Matrix-Free Action & Compressible Navier–Stokes BR2 Lifting (Sections 4–5)**: Approximating
   `𝒥 ΔX` by directional finite differences is exact for linear fluxes and accurate to `O(ε_FD)` for
   Lipschitz-Fréchet nonlinear operators. Extending DGSEM to compressible Navier–Stokes via global
   and edge-local Bassi–Rebay 2 (BR2) lifting introduces `d = L_lift(w_grad(w))` and
   `η = L_lift((∂w_grad/∂w) σ)`, preserving the structural identity
   `(∂R^(1)_h/∂d)(∂d/∂w) = (∂R^(2)_h/∂η)(∂η/∂σ)` and total `σ`- vs `w`-Jacobian equality.

## Module Structure

### Paper Formalization (`Papers/arxiv_2109_04804*`)

| File | Scope | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2109_04804.lean` | Root aggregator | Re-exports all seven paper modules |
| `Papers/arxiv_2109_04804/ButcherTableaus.lean` | Appendix (`Appendix.tex`) | `butcher4`, `butcher6`, `butcher8`, exact quadrature orders `4, 6, 8`, sharpness (`¬ 5, ¬ 7, ¬ 9`), `butcher_eq_hermiteBirkhoff` uniqueness |
| `Papers/arxiv_2109_04804/HbpcTimeDiscretization.lean` | Sections 1–2 (`introduction.tex`, `HBPC_Method.tex`) | `spatialDiv`, `pdeFirstDerivOp`, `pdeSecondDerivOp`, `second_time_deriv_eq_pdeSecondDerivOp`, `hbpcTimeLevel`, `hbpcStage`, `hbpc_algorithm_spec`, `hbpcTimeLevel_global_error_le`, `hbpc4_global_error_le`, `hbpc6_global_error_le`, `hbpc8_global_error_le`, `witness_hbpc8_nonlinear_sin_ode` |
| `Papers/arxiv_2109_04804/DgsemOperators.lean` | Section 3.1 (`MD-DGSEM.tex`) | `CurvilinearQuadMesh2D`, `cartesianQuadMesh2D`, `dgsemLaxFriedrichs`, `dgsemLinearizedFlux`, `dgsemR1`, `dgsemR2`, `eq_dgsemR1_iff_forall_dgsemWeakResidual_eq_zero`, `eq_dgsemR2_iff_forall_dgsemWeakResidual2_eq_zero`, `dgsemR1_cartesian_const_eq_zero`, `fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1`, `fderiv_dgsemR2_w_eq_zero_of_linear` |
| `Papers/arxiv_2109_04804/ExtendedSystemAndPreconditioners.lean` | Section 3.2 (`MD-DGSEM.tex`) & §4.1–4.2 (`numres.tex`) | `extendedResidual`, `hasFDerivAt_extendedResidual`, `dgsemHessianOp`, `fderiv_dgsemR2_w_eq_dgsemHessianOp`, `schurJacobian`, `schurComplement_extendedJacobian_eq`, `det_extendedJacobian_eq_det_schur`, `precondBJ`, `precondBJInv`, `precondBJ_mul_inv`, `precondBJH`, `precondBJHInv`, `precondBJH_mul_inv`, `witness_bjh_noncommuting_hessian` |
| `Papers/arxiv_2109_04804/MatrixFreeAndNavierStokes.lean` | Sections 4.1–4.2 (`numres.tex`) & 5.1 (`applications.tex`) | `epsFDChoice`, `matrixFreeAction`, `matrixFreeAction_linear_eq`, `matrixFreeAction_nonlinear_error_le`, `matrixFreeAction_epsFDChoice_error_le`, `linAdvWave_solves_pde`, `eulerEntropyWave_solves_pde`, `contDiffAt_eulerFlux`, `eulerEntropyWave_second_time_deriv`, `fderiv_dgsemR2_sigma_eq_fderiv_dgsemR1_euler`, `fderiv_dgsemR2_w_eq_dgsemHessianOp_euler`, `differentiableAt_uncurry_nsViscousFlux2D`, `nsViscousFlux2DCLM`, `br2GlobalLiftingCLM`, `br2LocalLiftingCLM`, `br2FullLiftingCLM`, `br2GlobalLiftingCLM_eq_strong_add_jumps`, `fderiv_liftedGrad_eq_fderiv_liftedGradDeriv_sigma` |
| `Papers/arxiv_2109_04804/NavierStokesOperators.lean` | Sections 5.1.1–5.1.3 (`applications.tex`) | `viscousNumFlux`, `dgsemViscousDivCLM`, `nsDgsemR1`, `nsDgsemR2`, `nsDgsemR1_cartesian_const_eq_zero`, `ns_lifting_jacobian_identity`, `ns_lifting_jacobian_identity_navierStokes`, `fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w`, `fderiv_nsTotalR2_sigma_eq_fderiv_nsTotalR1_w_navierStokes`, `hasFDerivAt_nsExtendedResidual`, `hasFDerivAt_nsExtendedResidual_navierStokes` |
| `Papers/arxiv_2109_04804/Errata.lean` | Compiled-TeX errata counterexamples | `erratum_literal_corrector_eq_fails`, `erratum_literal_colloc_breaks_freestream`, `erratum_literal_laxFriedrichs_not_conservative`, `erratum_literal_extendedG1_cancels_w` |

### Reusable Background Library (`PaperLib/`)

| File | Mathematical Content |
| :--- | :--- |
| `PaperLib/NumericalAnalysis/DiscontinuousGalerkin/SpectralElement.lean` | 1D Gauss–Legendre collocation differentiation matrix `collocDiffMatrix`, discrete integration-by-parts identity `sum_weights_mul_collocDiffMatrix`, constant free-stream preservation `sum_collocDiffMatrix_add_boundary_gl`, and transposed-ratio counterexample `witness_not_freeStream_transposedRatio_gl_two` |
| `PaperLib/NumericalAnalysis/TimeIntegration/HermiteBirkhoff/Basic.lean` | `TwoDerivTableau`, `ofButcherTableau` bridge to `TwoDerivativeButcherTableau`, Banach-space Peano-5 defect `hermiteTwoPointDefect_eq_peano_five` and `norm_hermiteTwoPointDefect_le`, and smooth stage quadrature truncation bound `norm_quadEval_sub_exact_le` |
| `PaperLib/NumericalAnalysis/TimeIntegration/HermiteBirkhoff/Scheme.lean` | Contractive implicit two-derivative stage solver, `IsHbpcPredictor`, `IsHbpcCorrectorStep`, `resolvedPredictor`, `resolvedCorrectorIter`, `resolvedStep`, Lipschitz stability, and convergence to the underlying collocation fixed point |
| `PaperLib/NumericalAnalysis/TimeIntegration/HermiteBirkhoff/Convergence.lean` | Local predictor `O(|Δt|^5)` bound, inductive deferred-correction order-gain `O(|Δt|^{min(5 + k, q + 1)})`, and global Grönwall convergence `O(Δt^{min(4 + k, q)})` along `TauCeti.flowOfLipschitz` |

## Section-by-Section Source Coverage & Empirical Simulation Scope

- **Section 1 (`introduction.tex`)**: Eqs. `(1)–(4)` (`eq:hyperbolic`–`eq:second_derivative`)
  formalized in `HbpcTimeDiscretization.lean` (`second_time_deriv_eq_pdeSecondDerivOp`).
- **Section 2 (`HBPC_Method.tex`)**: ODE formulation, `HBPC(q, k_max)` predictor–corrector
  recurrence, Algorithm 1, global order `min(4 + k_max, q)` theorem, and generalized Newton stage
  residual formalized in `HbpcTimeDiscretization.lean` (with full proofs under standard Lean axioms,
  requiring zero external preprint assumptions).
- **Section 3 (`MD-DGSEM.tex`)**: Weak and collocated strong 2D Gauss–Legendre DGSEM operators for
  `w_t` and `w_{tt}`, Lax–Friedrichs numerical fluxes, extended `(w, σ)` system, Hessian structure,
  `BJ_ext` / `BJ^H_ext` preconditioners, and Schur complement reduction formalized in
  `DgsemOperators.lean` and `ExtendedSystemAndPreconditioners.lean`.
- **Section 4 (`numres.tex`)**: All analytical formulas and PDE test models — predictor/Schur
  matrices (`predictor_extendedJacobian_and_schur`), 2D linear advection wave
  (`linAdvWave_solves_pde`), 2D compressible Euler equations and exact entropy-wave test
  (`eulerEntropyWave_solves_pde`), matrix-free operator exactness and finite-difference error bounds
  (`matrixFreeAction_linear_eq`, `matrixFreeAction_nonlinear_error_le`,
  `matrixFreeAction_epsFDChoice_error_le`), and decoupled parallel preconditioner evaluation
  (`precondBJInv_mulVec_apply`) — are formalized. Purely empirical numerical benchmark plots and
  wall-clock timing curves (GMRES iteration histograms, CPU timing tables, and CFL comparison plots
  against RK4 / SDIRK / ESDIRK in Figures 1–10) report floating-point CFD experiments rather than
  mathematical theorems.
- **Section 5 (`applications.tex`)**: All analytical formulations and Jacobian identities of
  Section 5.1 (compressible Navier–Stokes viscous stress/heat flux, global and edge-local BR2
  lifting, `R^(1)_h` and `R^(2)_h` viscous operators, block Newton Jacobian, and
  `(∂R^(1)_h/∂d)(∂d/∂w) = (∂R^(2)_h/∂η)(∂η/∂σ)`) are formalized in
  `MatrixFreeAndNavierStokes.lean` and `NavierStokesOperators.lean`. Sections 5.2 and 5.3 report
  empirical CFD validation plots
  (lid-driven cavity velocity profiles against Ghia et al., vortex-shedding Strouhal numbers for
  flow past a cylinder, and 3D Taylor–Green vortex kinetic energy dissipation curves).
- **Appendix (`Appendix.tex`)**: All three Butcher tableaus (`eq:butcher4`, `eq:butcher6`,
  `eq:butcher8`) and their exact quadrature orders, sharpness, and collocation uniqueness are
  formalized in `ButcherTableaus.lean`.

## Formalization Notes

During line-by-line formalization of Jonas Zeifang and Jochen Schuetz, *"Two-derivative deferred
correction time discretization for the discontinuous Galerkin method"* (`arXiv:2109.04804v1`), four
typographical formula discrepancies were identified in the compiled LaTeX equations. In each case,
the intended mathematical definition is unambiguous from adjacent equations in the paper and
standard DGSEM / deferred-correction theory; both a machine-checked counterexample to the literal
typeset expression (`Papers/arxiv_2109_04804/Errata.lean`) and the repaired definition and theorems
are proved under standard Lean axioms.

---

### 1. Omitted Quadrature Sum $+\mathcal{I}_l$ in Eq. (9) (`HBPC_Method.tex:71`)

- **Compiled TeX (`HBPC_Method.tex:71`, Eq. `(9)`)**: When rewriting the corrector step
  Eq. `(6)` (`HBPC_Method.tex:41`) in the generalized stage-residual form
  $\mathbf{G}(\mathbf{W}) = \mathbf{g}(\mathbf{W}) - \mathbf{b} = 0$, Eq. `(9)`
  sets
  $$\mathbf{b} := \mathbf{w}^{n-1,[k_{\max}],s} - \Delta t\,\mathbf{R}^{(1)}\left(\mathbf{W}^{n,[k],l}\right) + \frac{\Delta t^2}{2}\mathbf{R}^{(2)}\left(\mathbf{W}^{n,[k],l}\right),$$
  omitting the two-derivative stage quadrature integral $+\mathcal{I}_l$ that appears explicitly in
  Eq. `(6)` (`HBPC_Method.tex:41`) and Algorithm 1 (`HBPC_Method.tex:20-47`).
- **Formal Counterexample**: `Papers.arxiv_2109_04804.erratum_literal_corrector_eq_fails`
  (`Errata.lean`) shows on `y' = 1`, `y(0) = 0`, `Δt = 1` with `butcher4` that the exact solution
  `w = ![0, 1]` satisfies `IsHbpcCorrectorStep`, whereas the stage residual evaluated with the
  literal `b` (`literalCorrectorRhs`) equals `+1 ≠ 0`.
- **Formalized Repair**: `Papers.arxiv_2109_04804.correctorRhs` (`HbpcTimeDiscretization.lean`)
  retains `+ HermiteBirkhoff.quadEval T dt ... l`, and
  `Papers.arxiv_2109_04804.isHbpcCorrectorStep_iff_newtonStageResidual` proves exact equivalence
  with `IsHbpcCorrectorStep`.

---

### 2. Inverted Quadrature-Weight Ratio in $\hat{D}_{ij}$ (`MD-DGSEM.tex:42`)

- **Compiled TeX (`MD-DGSEM.tex:42`)**: Defines the weak-form collocation differentiation matrix as
  $$\hat{D}_{ij} := -\frac{\omega_i}{\omega_j}\,\partial_\xi\ell_i(\xi_j).$$
  Dividing the collocated weak volume integral $\sum_l \omega_l F_l \partial_\xi \ell_i(\xi_l)$ by
  the diagonal mass entry $\omega_i$ produces $-(\omega_l / \omega_i) \partial_\xi \ell_i(\xi_l)$,
  i.e. $-\frac{\omega_j}{\omega_i}\partial_\xi\ell_i(\xi_j)$.
- **Formal Counterexample**: `Papers.arxiv_2109_04804.erratum_literal_colloc_breaks_freestream`
  (`Errata.lean`, building on
  `NumericalAnalysis.DiscontinuousGalerkin.witness_not_freeStream_transposedRatio_gl_two` in
  `SpectralElement.lean`) proves that at polynomial degree `N = 2` on the periodic Gauss–Legendre
  Cartesian mesh, the literal ratio `-(\omega_i / \omega_j)` fails constant free-stream preservation
  (`literalCollocDgsemR1` is nonzero on constant `w = 1`, `F = (1, 0)`).
- **Formalized Repair**: `NumericalAnalysis.DiscontinuousGalerkin.collocDiffMatrix`
  (`SpectralElement.lean`) uses `-(w j / w i) * ℓ'_i(ξ_j)`, establishing discrete summation by
  parts (`sum_weights_mul_collocDiffMatrix`), weak-to-strong equivalence
  (`eq_dgsemR1_iff_forall_dgsemWeakResidual_eq_zero`), and Cartesian free-stream preservation
  (`dgsemR1_cartesian_const_eq_zero`, `nsDgsemR1_cartesian_const_eq_zero`).

---

### 3. Normal Dot Product Placed Outside Lax–Friedrichs Jump Dissipation (`MD-DGSEM.tex:51,87`)

- **Compiled TeX (`MD-DGSEM.tex:51`, Eq. `(13)`, and `MD-DGSEM.tex:87`)**: Typesets the
  global Lax–Friedrichs surface numerical flux in Eq. `(12)` as
  $[\mathbf{f}^* \hat{s}]$ while defining
  $$\mathbf{f}^*(\mathbf{w}^L, \mathbf{w}^R, \mathbf{n}) := \left(\frac{1}{2}\left(\mathbf{F}(\mathbf{w}^L) + \mathbf{F}(\mathbf{w}^R)\right) + \lambda\left(\mathbf{w}^L - \mathbf{w}^R\right)\right) \cdot \mathbf{n},$$
  and similarly for $\widetilde{\mathbf{f}}^*$ at `MD-DGSEM.tex:87` (where scalar/matrix $\lambda(\mathbf{w}^L - \mathbf{w}^R)$
  is added to a spatial vector flux before dotting with $\mathbf{n}$). If interpreted literally per
  spatial direction and dotted with $\mathbf{n}$, the jump term is multiplied by $n_1 + n_2$, which is
  invariant rather than odd under $\mathbf{n} \mapsto -\mathbf{n}$ and flips sign on $-\xi$ faces.
- **Formal Counterexample**: `Papers.arxiv_2109_04804.erratum_literal_laxFriedrichs_not_conservative`
  (`Errata.lean`) proves that `literalLaxFriedrichs` violates interface conservation
  `f^*(w^L, w^R, n) + f^*(w^R, w^L, -n) = 0` and has negative jump sign on `n = (-1, 0)`.
- **Formalized Repair**: `Papers.arxiv_2109_04804.dgsemLaxFriedrichs` and
  `Papers.arxiv_2109_04804.dgsemLinearizedFlux` (`DgsemOperators.lean`) evaluate
  `(1/2)(F(w^L) + F(w^R)) · n + λ(n)(w^L - w^R)`, satisfying exact normal-flip conservation
  (`dgsemLaxFriedrichs_conservative`) and consistency (`dgsemLaxFriedrichs_consistent`).

---

### 4. Sign/Term Duplication in $\boldsymbol{\mathcal{G}}_1(\boldsymbol{X})$ (`MD-DGSEM.tex:96`)

- **Compiled TeX (`MD-DGSEM.tex:96`)**: Writes
  $$\boldsymbol{\mathcal{G}}_1(\boldsymbol{X}) := \mathbf{W} - \mathbf{b} - \mathbf{g}(\mathbf{W}),$$
  whereas $\mathbf{g}(\mathbf{W})$ was already defined in `HBPC_Method.tex:61` (Eq. `(7)`, with Eqs. `(8)–(9)` at `HBPC_Method.tex:70–71`) as
  $\mathbf{g}(\mathbf{W}) = \mathbf{W} - \alpha_1 \Delta t\,\mathbf{R}^{(1)}(\mathbf{W}) + \frac{\alpha_2 \Delta t^2}{2} \mathbf{R}^{(2)}(\mathbf{W})$
  with $\mathbf{G}(\mathbf{W}) = \mathbf{g}(\mathbf{W}) - \mathbf{b}$. Subtracting $\mathbf{g}(\mathbf{W})$ from
  $\mathbf{W} - \mathbf{b}$ cancels $\mathbf{W}$ identically and contradicts the $\operatorname{Id}$ diagonal block of
  the Newton Jacobian $\boldsymbol{\mathcal{J}}$ in Eq. `(18)` (`MD-DGSEM.tex:110`).
- **Formal Counterexample**: `Papers.arxiv_2109_04804.erratum_literal_extendedG1_cancels_w`
  (`Errata.lean`) proves that `literalExtendedG1` cancels `w` identically and has zero `w`-derivative
  at `Δt = 0`.
- **Formalized Repair**: `Papers.arxiv_2109_04804.extendedResidual`
  (`ExtendedSystemAndPreconditioners.lean`) defines the first block as `g(W, σ) - b`, matching both
  `newtonStageResidual` (`extendedResidual_eq_zero_iff`) and the exact block Jacobian
  Eq. `(18)` (`hasFDerivAt_extendedResidual`).

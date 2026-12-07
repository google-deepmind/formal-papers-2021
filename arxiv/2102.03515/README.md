# Robust Discretization and Solvers for Elliptic Optimal Control Problems with Energy Regularization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ulrich Langer, Olaf Steinbach, and Huidong Yang, *Robust discretization and solvers for elliptic optimal control problems with energy regularization* (`arXiv:2102.03515v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Robust discretization and solvers for elliptic optimal control problems with energy regularization*
- **Author(s)**: Ulrich Langer, Olaf Steinbach, Huidong Yang
- **Copyright**: Copyright © 2021 Ulrich Langer, Olaf Steinbach, Huidong Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.03515 (`arXiv:2102.03515v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2102_03515.lean`](Papers/arxiv_2102_03515/): Root umbrella re-exporting all submodules under `Papers.arxiv_2102_03515`.
- [`OptimalControl.lean`](Papers/arxiv_2102_03515/OptimalControl.lean) (Section 1, `\section{Introduction}`):
  - `dirichletInner`, `dirichletNorm`, `hMinusOneNorm`: the $H^1_0(\Omega)$ Dirichlet inner product and norm, and the induced dual norm on $H^{-1}(\Omega) = (H^1_0(\Omega))^*$.
  - `weakNegLaplacian`, `hMinusOneNorm_weakNegLaplacian_eq`: the weak negative Dirichlet Laplacian $-\Delta : H^1_0(\Omega) \to H^{-1}(\Omega)$ and the isometric identity $\|-\Delta u\|_{H^{-1}(\Omega)} = \|\nabla u\|_{L^2(\Omega)}$.
  - `costFunctional`, `reducedCostFunctional`, `costFunctional_eq_reducedCostFunctional_of_state`: the energy-regularized tracking cost functional $\mathcal{J}(u_\varrho, z_\varrho)$ and its reduction along $-\Delta u_\varrho = z_\varrho$.
  - `reactionDiffusionForm`, `isCoercive_reactionDiffusionForm`, `continuousState`, `continuousAdjoint`, `continuousControl`, `optimalitySystem_iff_isWeakReactionDiffusion`, `continuousState_isUniqueGlobalMinimizer`: coercivity of the singularly perturbed reaction-diffusion form $a_\varrho(u, v) = \varrho \int_\Omega \nabla u \cdot \nabla v + \int_\Omega u v$, equivalence with the first-order optimality system, and unique global minimality of $u_\varrho$.
  - `regularization_energy_identity`, `norm_sub_continuousState_le`, `norm_gradient_sub_continuousState_le`: Green's first identity and the $L^2(\Omega)$ and $H^1(\Omega)$ regularization error bounds for $\overline{u} \in H^1_0(\Omega) \cap H^2(\Omega)$.
- [`Discretization.lean`](Papers/arxiv_2102_03515/Discretization.lean) (Section 2, `\section{Discretization}`):
  - `discreteState`, `isGalerkinReactionDiffusion_discreteState`, `reactionDiffusionForm_discreteState_eq_continuousState`: conforming Galerkin approximation $u_{\varrho h} \in V_h \subseteq H^1_0(\Omega)$.
  - `galerkin_orthogonality`, `cea_energy_estimate`, `discrete_energy_error_le`: Galerkin orthogonality, Céa's energy estimate, and the interpolation energy error bound.
  - `theorem_one_error_estimates`, `theorem_one_optimal_choice`, `theorem_one_polyhedronBox`, `theorem_one_refSimplex3_nonvacuity_witness`: unconditional **Theorem 1** (``) coupled $(\varrho, h)$ error estimates in $L^2(\Omega)$ and $H^1(\Omega)$ on any bounded open convex $\Omega \subseteq \mathbb{R}^3$ and conforming $P_1$ finite element space $V_h = S_h^1(\Omega_h) \cap H^1_0(\Omega)$ (via global convex-domain $H^2$ regularity and $P_1$ nodal Lagrange interpolation bounds in `PaperLib.NumericalAnalysis.FiniteElement.LagrangeInterpolation`), the optimal scaling $\varrho = h^2$ yielding $O(h^2)$ in $L^2(\Omega)$ and $O(h)$ in $H^1(\Omega)$, box-uniform specialization to orthogonal polyhedral boxes, and a concrete 3D simplex non-vacuity witness.
  - `feStiffnessMatrix`, `feMassMatrix`, `feLoadVector`, `isGalerkinSolution_span_iff_matrix_eq`, `p1Dirichlet_linearSystem_equiv`: symmetry and positive semidefiniteness/definiteness of $K$ and $M$, equivalence of the discrete variational problem on $\mathrm{span}\{\varphi_i\}$ with $(\varrho K + M)\underline{u} = \underline{f}$, and direct instantiation on the conforming $P_1$ nodal Courant basis.
- [`Preconditioners.lean`](Papers/arxiv_2102_03515/Preconditioners.lean) (Section 3, `\section{AMG and BDDC Preconditioners}`):
  - `amgCoarseOperator`, `amgTwoGridIteration`, `amgPreconditionerInv`, `isSymm_amgPreconditionerInv`, `posSemidef_amgPreconditionerInv`, `dotProduct_mulVec_amgPreconditionerInv_pos`: Galerkin coarse operator $A_c = P^\top A P$, symmetrized two-grid AMG iteration, symmetric preconditioner $P_{\mathrm{AMG}}^{-1} = \mathcal{S} P A_c^{-1} P^\top \mathcal{S}$, and spectral conditioning bounds (`reactionDiffusionMatrix_rayleigh_quotient_bounds`) for $\varrho K + M$ across $\varrho \in (0, 1]$.
  - `reorderedBlockMatrix`, `blockDiagInterior`, `interfaceSchurComplement`, `interfaceSchurRhs`, `reorderedBlockSystem_iff_schurComplement`, `posDef_interfaceSchurComplement`: reordered interior/interface system, subdomain block-diagonal inverse, and SPD interface Schur complement $S_C$.
  - `bddcLocalSaddleMatrix`, `isUnit_bddcLocalSaddleMatrix_of_posDef`, `bddcCoarseBasis_augmented_iff`, `bddcCoarseBasis_energy_eq`, `bddcCoarseCorrection`, `bddcSubdomainCorrection`, `bddcPreconditionerInv`, `isSymm_and_posSemidef_bddcPreconditionerInv_twoLevel`, `exists_reactionDiffusion_amg_bddc_witness`: local saddle-point coarse-basis system and invertibility, coarse energy identity $(\Phi^i)^\top S_C^i \Phi^i = -(R_\Pi^i)^\top \Lambda^i$, coarse correction $T_0$, subdomain correction $T_{\mathrm{sub}}$, symmetry and positive semidefiniteness of $P_{\mathrm{BDDC}}^{-1} = R_C^\top (T_{\mathrm{sub}} + T_0) R_C$, and a non-degenerate `Fin 2` and coupled `4 × 4` block non-vacuity witness.
- [`Benchmarks.lean`](Papers/arxiv_2102_03515/Benchmarks.lean) (Section 4, `\section{Numerical experiments}`):
  - `unitCube`: computational domain $\Omega = (0, 1)^3$.
  - `smoothTarget`, `smoothState`, `smoothAdjoint`, `smoothControl`, `smoothStateW1p0_eq_continuousState`, `weakNegLaplacian_continuousState_smoothTarget`, `continuousControl_smoothTarget`: manufactured trigonometric family of Subsection 4.1, strong PDE identities, and Sobolev realizations matching `continuousState` and `continuousControl`.
  - `displayedAdjointFirst`, `displayedAdjoint`, `smoothAdjoint_displayed_formula_erratum_counterexample`: counterexample and repaired statement for the Subsection 4.1 displayed adjoint-state formula (see `## Formalization Notes` below).
  - `discontinuousTarget`, `not_exists_wkp_two_discontinuousTarget`, `nonHomogTarget`, `nonHomogTargetWkp`, `nonHomogTargetW1p_notMem_w1p0`: the discontinuous interior-box target of Subsection 4.2 (proved not to lie in $H^2(\Omega)$) and the smooth non-homogeneous Dirichlet boundary target of Subsection 4.3 (proved to lie in $H^2(\Omega)$ but not in $H^1_0(\Omega)$).
  - `exists_intendedDomain_unitCube_joint_witness`: joint satisfiability witness on $\Omega = (0, 1)^3$ with genuine `Fin 2` Galerkin stiffness and mass matrices from linearly independent $H^1_0(\Omega)$ modes.

## Formalization Notes

- **Subsection 4.1 Adjoint-State Formula (`precondreactiondiff.tex:666–670`, `arXiv:2102.03515v1`)**:
  In Subsection 4.1 (``), the manufactured target and optimal state on $\Omega = (0, 1)^3$ are $\overline{u}(x_1, x_2, x_3) = \sin(\pi x_1)\sin(\pi x_2)\sin(\pi x_3)$ and $u_\varrho(x_1, x_2, x_3) = (3\varrho\pi^2 + 1)^{-1}\sin(\pi x_1)\sin(\pi x_2)\sin(\pi x_3)$ solving $-\varrho\Delta u_\varrho + u_\varrho = \overline{u}$ (`\eqref{eq:sigular}`). Lines 666–670 then display
  $$p_\varrho(x_1, x_2, x_3) = -\frac{u_\varrho(x_1, x_2, x_3)}{\varrho(3\varrho\pi^2 + 1)} = -\frac{1}{\varrho(3\varrho\pi^2 + 1)}\sin(\pi x_1)\sin(\pi x_2)\sin(\pi x_3)$$
  as resulting from the gradient optimality condition $p_\varrho + \varrho u_\varrho = 0$ (`\eqref{eq:grad}`, line 136). However, `\eqref{eq:grad}` yields
  $$p_\varrho(x_1, x_2, x_3) = -\varrho u_\varrho(x_1, x_2, x_3) = -\frac{\varrho}{3\varrho\pi^2 + 1}\sin(\pi x_1)\sin(\pi x_2)\sin(\pi x_3),$$
  which also satisfies the adjoint equation $-\Delta p_\varrho = u_\varrho - \overline{u}$ (`\eqref{eq:adjoint}`). Both printed expressions in lines 667–669 divide by $\varrho(3\varrho\pi^2 + 1)$ instead of multiplying by $\varrho$ (differing from $-\varrho u_\varrho$ whenever $\varrho \neq 1$, and disagreeing with each other whenever $\varrho \neq 0$ since $u_\varrho$ already carries the factor $(3\varrho\pi^2 + 1)^{-1}$).
  In [`Benchmarks.lean`](Papers/arxiv_2102_03515/Benchmarks.lean), `Papers.arxiv_2102_03515.displayedAdjointFirst` and `Papers.arxiv_2102_03515.displayedAdjoint` formalize the two displayed expressions, `Papers.arxiv_2102_03515.smoothAdjoint` formalizes the repaired formula $-\varrho(3\varrho\pi^2 + 1)^{-1}\sin(\pi x_1)\sin(\pi x_2)\sin(\pi x_3)$, and `Papers.arxiv_2102_03515.smoothAdjoint_displayed_formula_erratum_counterexample` proves at $\varrho = 2 > 0$ and $x_0 = (\tfrac{1}{2}, \tfrac{1}{2}, \tfrac{1}{2}) \in (0, 1)^3$ that `displayedAdjoint 2 x₀ + 2 * smoothState 2 x₀ = 3 / (2 * (6 * π² + 1)) > 0` and `displayedAdjointFirst 2 x₀ ≠ displayedAdjoint 2 x₀`, while `smoothAdjoint` satisfies `neg_laplacian_smoothAdjoint`, `smoothAdjoint_add_mul_smoothState`, and agrees almost everywhere on $(0, 1)^3$ with the variational adjoint state $(-\varrho) \cdot u_\varrho$.

## Scope & Notes

- Every mathematical definition, variational formulation, error estimate (including unconditional Theorem 1), matrix-vector equivalence, algebraic preconditioner formulation, and benchmark target characterization in `arXiv:2102.03515v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Empirical hardware timings, PCG iteration counts on MACH-2 and RADON-1, and experimental order-of-convergence tables in Section 4 are numerical measurements rather than mathematical theorems and are not formalized as theorem claims.

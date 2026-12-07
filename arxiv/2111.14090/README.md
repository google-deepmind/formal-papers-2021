# Numerical Solution of the Heat Conduction Problem with Memory (`arXiv:2111.14090v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Petr N. Vabishchevich, *"Numerical solution of the heat conduction problem with memory"*, `arXiv:2111.14090v1` (`arXiv:2111.14090`, submitted 2021-11-28).

## Formalization Notes

The notes below record two discrepancies identified while formalizing Petr N. Vabishchevich, *"Numerical solution of the heat conduction problem with memory"*, `arXiv:2111.14090v1` (submitted 2021-11-28).

---

### 1. Lower Summation Index in Theorem 2, Equation (4.5)

- **Source location**: `arxiv.tex`, Section 4, Theorem 2, Equation (4.5), lines 313–324 of `arXiv:2111.14090v1`.
- **Printed statement**: Under (3.7) ($\alpha_i, \mu_i, \beta_j, \nu_j > 0$) and $\sigma \ge 0.5$, for the two-level scheme (4.1)–(4.4) ($n = 0, 1, \dots$), Equation (4.5) is written as
  $$\|y^{n+1}\|_* \le \|u_0\| + 2\sigma \sum_{k=1}^{n} \tau \|\varphi^{k+\sigma}\|, \quad n = 0, 1, \dots$$
- **Note**: Step $n = 0$ of the scheme (4.1)–(4.3) advances from initial data (4.4) ($(u^0, v^0, w^0) = (u_0, 0, 0)$, so $\|y^0\|_* = \|u_0\|$) to $(u^1, v^1, w^1)$ using the forcing term $\varphi^{0+\sigma}$. In the proof of Theorem 2 (`arxiv.tex`, line 352), the paper derives the one-step estimate
  $$\|y^{k+1}\|_* \le \|y^k\|_* + 2\sigma\tau \|\varphi^{k+\sigma}\| \quad (k = 0, 1, \dots).$$
  Summing this inequality over $k = 0, 1, \dots, n$ yields the lower summation index $k = 0$ (`Finset.range (n + 1)`), whereas Equation (4.5) omits the $k = 0$ term by starting at $k = 1$. When $\varphi^{0+\sigma} \ne 0$, the printed $k = 1 \dots n$ inequality fails not only at $n = 0$, but also at $n = 1$ (where $\sum_{k=1}^{1} \tau \|\varphi^{k+\sigma}\| = \tau \|\varphi^{1+\sigma}\|$ is a nonempty one-term sum).
- **Lean counterexample under all standing assumptions**: `Papers.arxiv_2111_14090.printed_twoLevel_bound_false_on_dirichlet1D` in `Papers/arxiv_2111_14090/TwoLevelScheme.lean` instantiates the two-dimensional real Hilbert space $H = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`), the 2-node 1D finite-difference Dirichlet Laplacian $A = L_{2, 1/3}$ (`IsStrictlyPositive A`), $m = l = 1$, $\alpha_1 = \mu_1 = \beta_1 = \nu_1 = 1 > 0$, $\tau = 1 > 0$, $\sigma = 1 \in [0.5, 1]$, nonzero initial datum $u_0 = (1, 1)$, and continuous forcing $f(t) = \max(0, 2 - t) \cdot 1499\,u_0$ with $\varphi^{k+\sigma} = f(t^{k+\sigma})$, and refutes the $k \in \{1, \dots, n\}$ bound at both $n = 0$ and $n = 1$ for both $\|y^{n+1}\|_*$ and $\|u^{n+1}\|$.
- **Amended Lean statement**: `Papers.arxiv_2111_14090.twoLevel_scheme_unconditional_stability` in `Papers/arxiv_2111_14090/TwoLevelScheme.lean` proves the sharp bound summing over `k ∈ Finset.range (n + 1)` ($k = 0, \dots, n$):
  $$\|y^{n+1}\|_* \le \|u_0\| + 2\sigma \sum_{k=0}^{n} \tau \|\varphi^{k+\sigma}\|, \quad n = 0, 1, \dots$$
  For homogeneous right-hand sides ($\varphi \equiv 0$), the $k = 0$ term vanishes and the bound $\|y^{n+1}\|_* \le \|u_0\|$ holds identically (`Papers.arxiv_2111_14090.twoLevel_scheme_homogeneous_stability`).

---

### 2. Initial Condition Domain in Section 2, Equation (2.15)

- **Source location**: `arxiv.tex`, Section 2, Equation (2.15) of `arXiv:2111.14090v1`.
- **Printed statement**: Following the homogeneous Dirichlet boundary condition $T(\mathbf{x}, t) = 0$, $\mathbf{x} \in \partial\Omega$ in Equation (2.14), the initial condition in Equation (2.15) is printed as
  $$T(\mathbf{x}, 0) = T_0(\mathbf{x}), \quad \mathbf{x} \in \partial\Omega.$$
- **Note**: The domain $\mathbf{x} \in \partial\Omega$ in Equation (2.15) is a copy-paste typographical slip from Equation (2.14); the initial thermal state of the initial-boundary value problem (2.13)–(2.15) is prescribed on the spatial domain $\Omega$ rather than only on its boundary $\partial\Omega$.
- **Amended Lean statement**: `Papers.arxiv_2111_14090.IsDirichletMemoryIBVPSolution` in `Papers/arxiv_2111_14090/NonlocalModels.lean` specifies the initial condition over the domain (`∀ x ∈ Ω, T x 0 = T₀ x`), and `Papers.arxiv_2111_14090.radialUnitBall_isDirichletMemoryIBVPSolution` provides a non-vacuous radial unit-ball solution witness.

## Source & Attribution

- **Title**: *Numerical solution of the heat conduction problem with memory*
- **Author(s)**: Petr N. Vabishchevich
- **Copyright**: Copyright © 2021 Petr N. Vabishchevich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.14090 (`arXiv:2111.14090v1`, `arXiv:2111.14090`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Namespace**: All paper-specific definitions, lemmas, theorems, and local instances reside inside `namespace Papers.arxiv_2111_14090`.
- **Coverage & Section 5 Figure Assets**: Every mathematical definition, equation, transformation, and stability theorem in Sections 2–5 of `arXiv:2111.14090v1` is formalized on Hilbert-space and vector-calculus carriers (without imposing finite-dimensional restrictions on the abstract operator theory in Sections 3–5). The `arXiv:2111.14090v1` source archive omits the six figure plot files referenced in Section 5 (Figures 1–6); all equations, grid and scheme parameters ($N = 499$, $h = 2 \times 10^{-3}$, $\tau = 5 \times 10^{-5}$, $\sigma = 1$, $T = 0.1$), and qualitative phenomena stated in Section 5 (nonnegativity preservation for classical and heat-capacity memory models versus oscillatory sign reversal at $t = 0.1$, $\alpha = 10$, $\mu = 1$ for heat-flux memory) are proved analytically.
- **Statement Discrepancy Note**: In Theorem 2 (Equation (4.5)), the printed lower summation limit is $k = 1$ rather than $k = 0$; both the sharp $k = 0 \dots n$ stability theorem and a counterexample to the $k = 1 \dots n$ bound at $n = 0$ and $n = 1$ on the 1D finite-difference Dirichlet Laplacian are formalized (see `## Formalization Notes`). In Section 2 (Equation (2.15)), the initial condition domain is printed as $\mathbf{x} \in \partial\Omega$ rather than $\mathbf{x} \in \Omega$ and is formalized over $\Omega$ (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content |
|:--- |:--- |:--- |
| Section 2 (Eqs. (2.1)–(2.15)) | `Papers/arxiv_2111_14090/NonlocalModels.lean` | Coordinate-free spatial divergence and $\mathrm{div}(\mathrm{grad}\,g) = \Delta g$ on finite-dimensional real Hilbert spaces; classical Fourier heat conduction (`fourier_heat_conduction_eq`); Gurtin–Pipkin Volterra flux memory (`gurtin_pipkin_heat_eq`); two-way Maxwell–Cattaneo differential equivalence (`maxwell_cattaneo_flux_iff`) and hyperbolic heat conduction (`hyperbolic_heat_conduction_eq`); Nunziato heat-flux and heat-capacity memory equation (`nunziato_heat_memory_eq`), homogeneous Dirichlet IBVP, and radial unit-ball exact solution (`radialUnitBall_isDirichletMemoryIBVPSolution`). |
| Section 2 (Eq. (2.16)) & Section 3 (Eqs. (3.1)–(3.9), Theorem 1) | `Papers/arxiv_2111_14090/LocalEvolution.lean` | Operator-weighted Hilbert space $H_D$ (`OperatorHilbertSpace`); sum-of-exponentials relaxation kernels (`expSumKernel`); exponential history integrals (`expHistoryIntegral`) and two-way equivalence between the nonlocal Volterra Cauchy problem and the local first-order Cauchy system (`isVolterraCauchySolution_expSumKernel_iff`); composite energy norm $\|y\|_*$ (`memoryEnergyNorm`), differential energy identity (3.9) (`hasDerivAt_half_memoryEnergyNormSq`), Theorem 1 a priori estimate (3.8) (`local_cauchy_stability`), component bound (`norm_solution_le_initial_add_integral`), uniqueness, and global existence/uniqueness (`existsUnique_global_local_system`). |
| Section 4 (Eqs. (4.1)–(4.10), Theorem 2) | `Papers/arxiv_2111_14090/TwoLevelScheme.lean` | Uniform time grid and $\sigma$-weighted states (`timeGridNode`, `weightedTimeNode`, `weightedState`); two-level operator-difference scheme (`IsTwoLevelStep`, `IsTwoLevelSchemeSolution`); exact discrete energy identity, intermediate bounds (4.6)–(4.7), one-step stability (`twoLevelStep_memoryEnergyNorm_le`), Theorem 2 unconditional stability for $\sigma \ge 1/2$ (`twoLevel_scheme_unconditional_stability`), counterexample to the $k = 1$ lower summation index (`printed_twoLevel_bound_false_on_dirichlet1D`), instability sharpness for $\sigma \in [0, 1/2)$ (`twoLevel_explicit_unstable_of_sigma_lt_half`), and Schur-complement algorithmic realization (4.8)–(4.10) (`isTwoLevelStep_iff_schur`, `isStrictlyPositive_schurStepOp`, `twoLevelRollout`, `existsUnique_twoLevelSchemeSolution`). |
| Section 5 (Eqs. (5.1)–(5.4), Models 1–4) | `Papers/arxiv_2111_14090/SingleModeHierarchy.lean` | Single-exponential specialization $m = l = 1$ (`IsSingleModeCauchySolution`, `IsGlobalSingleModeSolution`, $C^k$ regularity bootstrap) and two-way higher-order Cauchy equivalences for Model 1 classical conduction (`singleMode_classical_iff`), Model 2 heat-flux memory telegraph equation (`fluxMemory_telegraph_iff`), Model 3 heat-capacity memory telegraph equation (`capacityMemory_telegraph_iff`), and Model 4 general third-order evolution equation (`generalMemory_thirdOrder_iff`). |
| Section 5 (1D Spatial Grid & Operator) | `Papers/arxiv_2111_14090/SpatialOperator1D.lean` | Uniform mesh $h = 1/(N+1)$ on $[0, 1]$, weighted discrete $L_2$ Hilbert space `GridSpace1D N`, equivalence between `Matrix.dirichletLaplacian1D` and the zero-extended three-point stencil `centeredSecondDiff1DApply`, bounded self-adjoint strictly positive operator `dirichletLaplacian1DCLM N`, discrete sine eigenpairs, and piecewise-linear test initial profile `benchmarkInitial1D`. |
| Section 5 (Figures 1–6 Qualitative Analysis & Benchmark) | `Papers/arxiv_2111_14090/SpatialBenchmark1D.lean` | Discrete positivity preservation for the classical implicit scheme (`classical_implicit_nonneg_1D`); continuous and discrete sign-reversal theorems for Model 2 heat-flux memory (`fluxMemory_sign_reversal_1D`, `fluxMemory_499_negative_at_tenth` at $N = 499$, $\mu = 1$, $\alpha = 10$, $t = 0.1$, and `implicit_fluxMemory_negative_value_1D`); overdamped real modal decay and discrete positivity preservation for Model 3 heat-capacity memory (`capacityMemory_overdamped_no_oscillation`, `capacityMemory_implicit_nonneg_1D`); and joint 499-node benchmark instantiation (`vabishchevich_benchmark_499_instantiation`). |
| Umbrella | `Papers/arxiv_2111_14090.lean` | Top-level public re-export of all six modules for `arXiv:2111.14090v1`. |

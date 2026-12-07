# NH-PINN: Neural Homogenization Based Physics-Informed Neural Network for Multiscale Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical homogenization theory, periodic oversampling collocation stencils, relative error bounds, and exact multiscale benchmarks in Wing Tat Leung, Guang Lin, and Zecheng Zhang, *NH-PINN: Neural homogenization based physics-informed neural network for multiscale problems* (titled *Neural homogenization and the physics-informed neural network for the multiscale problems* in `main9.tex`, `arXiv:2108.12942v1`).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source `main9.tex` (`arXiv:2108.12942v1`) during formalization, together with compiling Lean counterexamples on admissible inputs and repaired formal statements in `namespace Papers.arxiv_2108_12942`.

### 1. Section 3, Line 325: Reversed Sign in the $O(\varepsilon^0)$ Expansion Rearrangement

- **Source location**: `main9.tex` (`arXiv:2108.12942v1`), Section 3, line 325.
- **Note**: In Eq. (8) (line 294), the $O(\varepsilon^0)$ equation in the two-scale asymptotic expansion is written as
  $$A_1 u_2 + A_2 u_1 + A_3 u_0 = f.$$
  When isolating $A_1 u_2$ on line 325, the right-hand side is printed with reversed signs:
  $$-\frac{\partial}{\partial y_i}\left(a_{ij}(y)\frac{\partial}{\partial y_j}\right) u_2 = A_2 u_1 + A_3 u_0 - f$$
  instead of $f - A_2 u_1 - A_3 u_0$. Because line 329 immediately equates the unit-cell integral of the right-hand side to $0$, the resulting solvability condition and homogenized equation (Eq. (11), lines 333–336) are unaffected.
- **Lean counterexample**: `Papers.arxiv_2108_12942.sec3_line325_sign_discrepancy_counterexample` in [`EllipticHomogenization.lean`](Papers/arxiv_2108_12942/EllipticHomogenization.lean), instantiated on the smooth $1$-periodic uniformly elliptic conductivity $a(y) = (1 + \frac{1}{2}\cos(2\pi y))^{-1}$ ($\lambda = 2/3, \Lambda = 2$), its exact mean-zero periodic cell corrector $\chi(y) = \sin(2\pi y)/(4\pi)$, $u_0(x) = -\frac{1}{2}x^2$, and $f(x) = 1$ solving $-a^* u_0'' = f$, where $f(0) - (A_2 u_1)(0, 0) - (A_3 u_0)(0, 0) \neq (A_2 u_1)(0, 0) + (A_3 u_0)(0, 0) - f(0)$.
- **Formalized statement**: `Papers.arxiv_2108_12942.twoScaleOpA1_eq_of_orderZero` (`A₁ u₂ + A₂ u₁ + A₃ u₀ = f ↔ A₁ u₂ = f - A₂ u₁ - A₃ u₀`) and `Papers.arxiv_2108_12942.integral_unitCube_twoScaleOrderZero_eq_zero_iff` in [`EllipticHomogenization.lean`](Papers/arxiv_2108_12942/EllipticHomogenization.lean).

### 2. Section 4.1, Line 410: Unscaled Mesh Spacing $\Delta x = 1 / (N_f - 1)$ on General Periodic Intervals $[x_0, x_t]$

- **Source location**: `main9.tex` (`arXiv:2108.12942v1`), Section 4.1, lines 403, 410, and 419.
- **Note**: Line 403 introduces a general periodic interval $\Omega = [x_0, x_t]$, and line 419 states that the period-shifted exterior oversampling nodes $q_i^{\mathrm{left}} + x_t - x_0$ and $q_i^{\mathrm{right}} - x_t + x_0$ lie in the uniform interior mesh $\{p_j\}_{j=1}^{N_f}$ on $[x_0, x_t]$ for all $i = 1, \dots, N_o$. However, line 410 defines $\Delta x = 1 / (N_f - 1)$ without scaling by the interval length $x_t - x_0$. Whenever $x_t - x_0 \neq 1$ (for example on $\Omega = [-\pi, \pi]$ in Section 5.4, line 734, with $N_f = 101$ on line 755), $q_1^{\mathrm{right}} - (x_t - x_0) = x_0 + 1 / (N_f - 1)$ does not equal the first interior mesh node $p_2 = x_0 + (x_t - x_0) / (N_f - 1)$ (in 1-based indexing $\{p_j\}_{j=1}^{N_f}$ with $p_1 = x_0$, corresponding to `uniformMeshNode x₀ x_t N_f 1` in 0-based `Fin N_f` indexing) and does not belong to $\{p_j\}$.
- **Lean counterexample**: `Papers.arxiv_2108_12942.unscaledRightWrappedZero_eq_node_one_iff` (proving $x_0 + 1/(N_f - 1) = \mathrm{uniformMeshNode}\,x_0\,x_t\,N_f\,1 \iff x_t - x_0 = 1$ for $N_f \ge 3$) and `Papers.arxiv_2108_12942.sec41_line410_unscaled_step_notMem_mesh` (proving $-\pi + 1/100 \notin \mathrm{range}(\mathrm{uniformMeshNode}\,(-\pi)\,\pi\,101)$) in [`OversamplingPINN.lean`](Papers/arxiv_2108_12942/OversamplingPINN.lean).
- **Formalized statement**: `Papers.arxiv_2108_12942.oversampleLeftInterior_mem_range` and `Papers.arxiv_2108_12942.oversampleRightInterior_mem_range` in [`OversamplingPINN.lean`](Papers/arxiv_2108_12942/OversamplingPINN.lean), using the domain-scaled mesh spacing `uniformMeshStep x₀ x_t N_f = (x_t - x₀) / (N_f - 1)`.

## Source & Attribution

- **Title**: *NH-PINN: Neural homogenization based physics-informed neural network for multiscale problems* (manuscript title in `main9.tex`: *Neural homogenization and the physics-informed neural network for the multiscale problems*)
- **Author(s)**: Wing Tat Leung, Guang Lin, Zecheng Zhang
- **Copyright**: Copyright © 2021 Wing Tat Leung, Guang Lin, and Zecheng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.12942 (`arXiv:2108.12942v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical PDE derivations, asymptotic two-scale expansions, periodic cell problems, homogenized operator properties (symmetry, coercivity, positive definiteness, Voigt bounds), quantitative 1D convergence and remainder estimates, coarse-FEM averaging limits, PINN collocation loss structures, periodic oversampling stencils, relative error decomposition bounds, and exact closed-form multiscale benchmarks across Sections 1–5 and Appendix A of `main9.tex` (`arXiv:2108.12942v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical neural-network training runs, Adam optimization trajectories, and finite-element numerical tables reported in Section 5 figures and tables are experimental observations and are outside the scope of deductive formal proof.

## Module Structure

All public declarations live inside `namespace Papers.arxiv_2108_12942`:

| Module | Source sections (`main9.tex`) | Mathematical contents |
|:--- |:--- |:--- |
| [`OversamplingPINN.lean`](Papers/arxiv_2108_12942/OversamplingPINN.lean) | Section 2 (Eq. 3), Section 4, Section 4.1 (Eq. 12), Sections 5.2–5.4 | Four-layer `Real.tanh` feedforward architectures (`[1, 64, 64, 64, 1]` and `[2, 64, 64, 64, 1]`) and `C^k` scalar smoothness; space-time initial-boundary PINN loss; endpoint-only periodic PINN loss and derivative-mismatch counterexample; domain-scaled uniform mesh, periodic oversampling collars, centered-difference endpoint slope matching, `O(Δx)` endpoint-derivative bounds, and 2D tensor-grid oversampling on `[0, 1]^2`. |
| [`EllipticHomogenization.lean`](Papers/arxiv_2108_12942/EllipticHomogenization.lean) | Section 1 (Eqs. 1–2), Section 3 (Eqs. 4–11, slow-variable Remark) | Unit cell `[0, 1]^d` and `ℤ^d`-periodicity on `CoordinateSpace d`; divergence-form multiscale elliptic operator, weak Dirichlet solvability, and `ε`-independent `H¹` bounds; two-scale operator expansion `A^ε = ε⁻² A₁ + ε⁻¹ A₂ + A₃`; cascade equations and mean-zero cell corrector uniqueness; homogenized matrix `a*` symmetry, coercivity, positive definiteness, and Voigt arithmetic-mean bounds; slow-variable extension `a*(x)`; explicit multidimensional periodic witness and Section 3 line 325 sign-discrepancy counterexample. |
| [`OneDimQuantitative.lean`](Papers/arxiv_2108_12942/OneDimQuantitative.lean) | Section 1 (lines 111–120), Section 2.2, Section 3 (lines 308–358) | Explicit 1D periodic cell corrector `oneDimCellCorrector` and flux identity `a(y)(1 + χ'(y)) = a*`; exact 1D homogeneous-Dirichlet BVP solver and uniqueness; quantitative oscillatory integral bound; uniform `L^∞` and `L^2` convergence `u_ε → u₀`; first-order corrector `L^∞` and weighted energy remainder estimates; coarse-FEM periodic averaging limit and relative `L^2` error limit `1 - a* / ā`. |
| [`OneDimBenchmarks.lean`](Papers/arxiv_2108_12942/OneDimBenchmarks.lean) | Sections 2.1, 2.2, and 5.3 | Exact closed-form evaluations for `a(x) = 15 sin² x + 1` (`ā = 17/2`, `a* = 4`, relative `L^2` error limit `9/17 > 1/2`), `y ↦ A + B sin(2π y)` (`a* = √(A² - B²)`), `κ(y) = 0.5 sin(2π y) + 2` (`a* = √15 / 2 < 2`), and the slowly varying coefficient `a(x, y) = 0.5 sin(2π y) + sin x + 2` (`a*(x) = √((sin x + 2)² - 1/4)` and its `x`-derivative). |
| [`ReactionDiffusionHomogenization.lean`](Papers/arxiv_2108_12942/ReactionDiffusionHomogenization.lean) | Sections 5.1 (Eqs. 13–15), 5.2 (Eqs. 16–17), 5.4 (Eqs. 20–21), Appendix A (Eqs. 22–24) | Relative error indicators `e₁, e₂, e₃, e₄` and decomposition inequality `e₁ ≤ e₂ + (1 + e₂) e₃`; Section 5.2 2D elliptic permeability `(2 + sin(2π y₀) cos(2π y₁)) I₂`, uniform ellipticity (`λ = 1, Λ = 3`), and weak Dirichlet solvability; multidimensional diffusion–reaction two-scale expansion, fast-variable independence at `O(ε⁻²)`, periodic zero-mean cell problem `-D Δ_y N = -r(y)`, Fredholm solvability `∫_Y r(y) dy = 0`, uniqueness of `N`, `O(ε⁰)` homogenized equation `∂_t u₀ - D Δ_x u₀ + r* u₀ = f` with `r* = ∫_Y r(y) N(y) dy = -D ∫_Y |∇_y N|² dy`, and the exact Section 5.4 solution `N(y) = -(1 / D) cos y` and `r* = -1 / (2 D)` (`-1/4` at `D = 2`). |

# A Generalized Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, numerical schemes, stability and equivalence theorems, discrete geometric conservation law (DGCL), maximum principle preserving (MPP) limiters, and analytical PDE test problems in Xue Hong and Jing-Mei Qiu, *A Generalized Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems* (`arXiv:2102.11383v1`).

## Formalization Notes

The notes below record three mathematical discrepancies identified in the compiled LaTeX source of Xue Hong and Jing-Mei Qiu, *A Generalized Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems* (`arXiv:2102.11383v1`), together with the corresponding Lean counterexamples and amended statements in `Papers/arxiv_2102_11383/DGCLAndLimiters.lean`.

### 1. Table 4.2, Row 2: Forward Euler RHS for the Linear Test Function

- **Source location**: `algorithm_Q1.tex`, line 1168 (Table 4.2, row 2).
- **Note**: For the constant-coefficient transport equation $u_t + a u_x = 0$ with initial datum $u_j^n \equiv 1$ and normalized linear test function $\Psi_1(x) = (x - x_j)/\Delta x$, printed Table 4.2 lists the Forward Euler right-hand side as
  $$\frac{\Delta t}{\Delta x}(\nu_{j-1/2} - \nu_{j+1/2}) + \frac{\Delta t^2}{\Delta x}(\nu_{j-1/2} - \nu_{j+1/2})\left(\frac{\nu_{j-1/2} + \nu_{j+1/2}}{2} - \alpha_j\right),$$
  which contains an extraneous first-order term $\frac{\Delta t}{\Delta x}(\nu_{j-1/2} - \nu_{j+1/2})$. Direct evaluation of the space-time integral and boundary fluxes yields
  $$\mathrm{RHS}(\Psi_1) = \frac{\Delta t^2}{\Delta x}(\nu_{j-1/2} - \nu_{j+1/2})\left(\frac{\nu_{j-1/2} + \nu_{j+1/2}}{2} - \alpha_j\right),$$
  which vanishes when $\nu_{j+1/2} = \nu_{j-1/2}$, matching the third column of Table 4.2.
- **Lean verification**:
  - Exact identity: `Papers.arxiv_2102_11383.dgclForwardEulerRHS_centered1`
  - Counterexample to printed formula: `Papers.arxiv_2102_11383.erratum1_table2_linear_rhs_disproof` ($\Delta x = 1$, $\Delta t = 1/10$, $\nu_{j-1/2} = 1$, $\nu_{j+1/2} = 0$, $\alpha_j = 1/2$, where the actual RHS is $0$ while the printed formula evaluates to $1/10$).

### 2. Proposition 4.2: First-Order Moving-Mesh CFL Condition for MPP

- **Source location**: `algorithm_Q1.tex`, lines 1284 and 1305–1310 (Proposition 4.2).
- **Note**: The proof expands the first-order GEL DG cell-average update
  $$\bar{u}_j^{n+1} = \frac{\Delta x_j^*}{\Delta x}\bar{\tilde{u}}_j^n - \lambda\left(\hat{h}_{j+1/2} - \hat{h}_{j-1/2}\right)$$
  with diagonal coefficient $1 - \lambda \alpha_1$ and concludes that $\bar{u}_j^{n+1} \in [u_m, u_M]$ under the fixed-mesh CFL condition $\Delta t \le \Delta x / \alpha_1$, where $\alpha_1 = \max_j |a - \nu_{j+1/2}|$ and $\lambda = \Delta t / \Delta x$. Because the upstream cell width is $\Delta x_j^* = \Delta x + (\nu_{j-1/2} - \nu_{j+1/2})\Delta t$, the exact three-point combination is
  $$\bar{u}_j^{n+1} = \left(1 - \lambda\left(\alpha_1 + \frac{\nu_{j+1/2} - \nu_{j-1/2}}{2}\right)\right)\bar{\tilde{u}}_j^n + \lambda\frac{\alpha_1 - (a - \nu_{j+1/2})}{2}\bar{\tilde{u}}_{j+1}^n + \lambda\frac{(a - \nu_{j-1/2}) + \alpha_1}{2}\bar{\tilde{u}}_{j-1}^n.$$
  On an expanding cell ($\nu_{j+1/2} > \nu_{j-1/2}$), the condition $\Delta t \le \Delta x / \alpha_1$ permits the diagonal weight to become negative and violate the maximum principle. Including the mesh-expansion rate gives the sharp sufficient CFL condition
  $$\Delta t \left(\alpha_1 + \frac{\nu_{j+1/2} - \nu_{j-1/2}}{2}\right) \le \Delta x.$$
- **Lean verification**:
  - Exact combination identity: `Papers.arxiv_2102_11383.firstOrderGELDGStep_eq_comb`
  - Counterexample under $\Delta t \le \Delta x / \alpha_1$: `Papers.arxiv_2102_11383.erratum2_prop42_printed_cfl_counterexample` ($a = 1$, $\Delta x = 1$, $\nu_{j-1/2} = 0$, $\nu_{j+1/2} = 1/2$, $\alpha_1 = 1$, $\Delta t = 1 \le \Delta x/\alpha_1$, producing $\bar{u}_j^{n+1} = -1/4 \notin [0, 1]$ from data in $[0, 1]$).
  - Repaired MPP theorem: `Papers.arxiv_2102_11383.prop_mpp_firstOrder_sharp`

### 3. Moving-Mesh Flux-Limiter Headroom Equation (Following (4.3)–(4.4)): Upstream Cell Average

- **Source location**: `algorithm_Q1.tex`, line 1386 (unnumbered display equation immediately following `(4.3)–(4.4)`).
- **Note**: The unnumbered display equation immediately following `(4.3)–(4.4)` writes the moving-mesh flux-limiter headroom bounds $\Gamma_j^M, \Gamma_j^m$ using the background Eulerian cell average $\bar{u}_j^n$:
  $$\Gamma_j^M = u_M - \frac{\Delta x_j^*}{\Delta x}\bar{u}_j^n + \lambda(\hat{h}_{j+1/2} - \hat{h}_{j-1/2}), \qquad \Gamma_j^m = u_m - \frac{\Delta x_j^*}{\Delta x}\bar{u}_j^n + \lambda(\hat{h}_{j+1/2} - \hat{h}_{j-1/2}).$$
  Because the first-order reference update $\bar{u}_j^{n+1,\mathrm{low}} = \frac{\Delta x_j^*}{\Delta x}\bar{\tilde{u}}_j^n - \lambda(\hat{h}_{j+1/2} - \hat{h}_{j-1/2})$ evolves from the upstream cell average $\bar{\tilde{u}}_j^n$ on $I_j^*$, replacing $\bar{\tilde{u}}_j^n$ with $\bar{u}_j^n$ when $\Delta x_j^* > \Delta x$ can make $\Gamma_j^M < 0$, so the flux-limiter inequalities `(4.3)–(4.4)` have no solution $\theta_{j\pm 1/2} \in [0, 1]$ (even at $\theta \equiv 0$). Replacing $\bar{u}_j^n$ by $\bar{\tilde{u}}_j^n$ gives $\tilde{\Gamma}_j^M = u_M - \bar{u}_j^{n+1,\mathrm{low}} \ge 0$ and $\tilde{\Gamma}_j^m = u_m - \bar{u}_j^{n+1,\mathrm{low}} \le 0$ whenever the first-order scheme is MPP.
- **Lean verification**:
  - Counterexample with $\bar{u}_j^n$: `Papers.arxiv_2102_11383.erratum3_untilded_gamma_counterexample` ($\Delta x = 1$, $\Delta t = 1/2$, $\nu_{j-1/2} = 1$, $\nu_{j+1/2} = 0$, $\Delta x_j^* = 3/2$, $\bar{u}_j^n = 1$, $\bar{\tilde{u}}_j^n = 1/2$, giving printed $\Gamma_j^M = -1/8 < 0$ whereas repaired $\tilde{\Gamma}_j^M = 5/8 \ge 0$).
  - Repaired combined `GELDGMPPlimiter` theorem: `Papers.arxiv_2102_11383.geldgMPPLimiterStep_mpp_mass_dgcl`

## Source & Attribution

- **Title**: *A Generalized Eulerian-Lagrangian Discontinuous Galerkin Method for Transport Problems*
- **Author(s)**: Xue Hong, Jing-Mei Qiu
- **Copyright**: Copyright © 2021 Xue Hong, Jing-Mei Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.11383 (`arXiv:2102.11383v1`); DOI: https://doi.org/10.1016/j.jcp.2022.111160
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every theorem in `Papers/arxiv_2102_11383/` is proved in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and existing `PaperLib` moving-boundary Leibniz and Gauss–Legendre quadrature modules.
- **Mathematical scope**: All definitions, weak formulations, semi-discrete and Shu–Osher Runge–Kutta fully discrete schemes, 1D and 2D periodic mass conservation theorems, semi-discrete and fully discrete equivalence and $L^2$ stability theorems (including counterexamples for $P^2$ Forward Euler and the ALE RK decomposition of EL RK DG), DGCL and MPP/PP analyses, Zhang–Shu and Xiong–Qiu–Xu moving-mesh limiters, and the analytical PDE solutions, velocity fields, symmetries, and initial profiles of Section 5 are formalized. Empirical floating-point error tables and plots in Section 5 are experimental measurements outside the scope of formal proof.
- **Statement discrepancies**: Three minor formula discrepancies in Section 4 of `arXiv:2102.11383v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| [`Papers/arxiv_2102_11383.lean`](Papers/arxiv_2102_11383/) | Umbrella | Re-exports all ten formalization modules. |
| [`DynamicMesh.lean`](Papers/arxiv_2102_11383/DynamicMesh.lean) | §§1–2.2 | 1D partitions (`MeshPartition1D`), dynamic space-time trapezoids (`DynamicMesh1D`), extended adjoint intervals $I_j^{**}$, frozen-velocity adjoint PDE, relative Lax–Friedrichs flux, weak moving-boundary GEL DG identities, and the inflow ghost-cell characteristic Green formula (`eq. (2.25)`). |
| [`ModalBasisAndRK.lean`](Papers/arxiv_2102_11383/ModalBasisAndRK.lean) | §§2.1, 3.1, 4.1 | Cell-normalized shifted Legendre orthonormal basis (`cellLegendrePoly`), $L^2$ modal projection and Bessel contractivity, Petrov–Galerkin shifted Gram matrix $A_j(t)$ invertibility and basis transmission, and Shu–Osher RK tableaus (`forwardEulerShuOsher`, `sspRK2ShuOsher`, `sspRK3ShuOsher`, `rk4ShuOsher`). |
| [`SchemeAndConservation.lean`](Papers/arxiv_2102_11383/SchemeAndConservation.lean) | §2.1 | Semi-discrete and fully discrete 1D GEL DG, EL DG, and SL DG schemes, unconditional stage solvability, periodic broken-polynomial extension, upstream integral conservation, and periodic mass conservation (Theorem 2.1). |
| [`TwoDimSplitting.lean`](Papers/arxiv_2102_11383/TwoDimSplitting.lean) | §§2.3, 5.3 | 2D rectangular partitions (`MeshPartition2D`), tensor-product $Q^k$ modal spaces, exact $(k + 1)$-point and $(k + 1)^2$-point Gauss–Legendre modal–nodal bijections, Strang-split 2D GEL RK DG evolution, 2D periodic mass conservation, and a $Q^1$ swirling deformation flow witness. |
| [`ConstantCoeffStability.lean`](Papers/arxiv_2102_11383/ConstantCoeffStability.lean) | §3.1 | Semi-discrete equivalence of GEL DG and SL DG (Theorem 3.1) and fully discrete equivalence and unconditional $L^2$ stability for $P^0$ and $P^1$ (Theorem 3.2). |
| [`QuadraticRKStability.lean`](Papers/arxiv_2102_11383/QuadraticRKStability.lean) | §3.1 | Fully discrete equivalence and unconditional $L^2$ stability for quadratic ($P^2$) GEL RK DG with SSP-RK2 and SSP-RK3 time discretizations (Remark 3.3), plus $P^2$ Forward Euler non-equivalence and instability counterexamples. |
| [`EquivalenceAndStability.lean`](Papers/arxiv_2102_11383/EquivalenceAndStability.lean) | §3.2 | Semi-discrete equivalence of GEL DG and EL DG for variable-coefficient linear transport (Theorem 3.4) and general nonlinear conservation laws (Remark 3.5). |
| [`ALEDecomposition.lean`](Papers/arxiv_2102_11383/ALEDecomposition.lean) | §3.2 | Decomposition of fully discrete EL RK DG (`eldgRKStep`) into the upstream $L^2$ projection step (`eldgStageZero`) followed by a moving-mesh ALE RK DG evolution step (`aleRKStep`), together with upstream $L^2$ contractivity (Remark 3.6). |
| [`DGCLAndLimiters.lean`](Papers/arxiv_2102_11383/DGCLAndLimiters.lean) | §4 | DGCL, `mpp_implies_dgcl`, Table 4.2 & Proposition 4.1 (`prop_dgcl_p0`, `prop_dgcl_p1`, `prop_dgcl_p2`), Proposition 4.2 (`prop_mpp_firstOrder_sharp`), Remark 4.3 (`remark43_varCoeff_mpp_loss_and_pp`), Zhang–Shu polynomial rescaling limiter, Xiong–Qiu–Xu moving-mesh flux limiter, combined `GELDGMPPlimiter` theorem (`geldgMPPLimiterStep_mpp_mass_dgcl`), and Formalization notes 1–3. |
| [`AnalyticalBenchmarks.lean`](Papers/arxiv_2102_11383/AnalyticalBenchmarks.lean) | §5 | Exact solutions, velocity perturbations, inflow traces, divergence-free swirling deformation flow, full-period return symmetry, and cosine bell initial datum for Examples 5.1–5.3. |

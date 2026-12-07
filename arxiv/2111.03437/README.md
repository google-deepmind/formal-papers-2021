# Agent-based modelling of sports riots (`arXiv:2111.03437v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, steady-state stability
results, Bernstein polynomial inverse-problem correspondence, and cross-diffusion PDE
identities in Clements and Fadai (`arXiv:2111.03437v1`).

## Formalization Notes

1. **Section 2.4.1, unnumbered display equation for `\lambda_{d3}` following eq. (30) (`Riots_art.tex`, line 393, `arXiv:2111.03437v1`)**:
   - **Compiled statement**: In the four-parameter decomposition of the logistic rioter growth rate `\mathrm{d}r/\mathrm{d}t = r(K - r)` (eqs. (29)–(30)), the defection rate for three neighbouring bystanders is printed as
     $$\lambda_{d3} = \frac{3A}{4} + \frac{B(3K - 2)}{4} - \frac{C(1 - K)(1 - 3K)}{4} + \frac{3K(1 - K)^2 D}{4}.$$
   - **Note**: Expanding the defection polynomial `A b + B (K - b) b + C (K - b)^2 b + D (K - b)^3 b` in powers of `b = K - r` gives `\delta_1 = A + K B + K^2 C + K^3 D`, `\delta_2 = -(B + 2 K C + 3 K^2 D)`, `\delta_3 = C + 3 K D`, `\delta_4 = -D`. Applying the Bernstein transformation `\lambda_{d3} = \frac{3}{4}\delta_1 + \frac{1}{2}\delta_2 + \frac{1}{4}\delta_3` yields a `+` sign on the `C` term:
     $$\lambda_{d3} = \frac{3A}{4} + \frac{B(3K - 2)}{4} + \frac{C(1 - K)(1 - 3K)}{4} + \frac{3K(1 - K)^2 D}{4}.$$
     With the printed `-` sign, the continuum growth rate differs from `r(K - r)` by `2 C (1 - K)(1 - 3K) r (K - r)^3 (1 - K + r)`, which is nonzero whenever `C \neq 0`, `K \notin \{1, 1/3\}`, and `r \notin \{0, K, K - 1\}`.
   - **Counterexample and formalization**: `Papers.arxiv_2111_03437.printedLogisticDefectionRates_erratum_counterexample` (`Papers/arxiv_2111_03437/BernsteinInverse.lean`) exhibits the discrepancy at `K = 3 / 10`, `(A, B, C, D) = (0, 0, 1, 0)`, and `r = 1 / 10`, while `Papers.arxiv_2111_03437.logisticInverse_exact` proves that the corrected formula with `+ C * (1 - K) * (1 - 3 * K) / 4` reproduces `r * (K - r)` identically for all `K, A, B, C, D, r \in \mathbb{R}`.

## Source & Attribution

- **Title**: *Agent-based modelling of sports riots*
- **Author(s)**: Alastair J. Clements, Nabil T. Fadai
- **Copyright**: Copyright © 2021 Alastair J. Clements, Nabil T. Fadai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.03437 (`arXiv:2111.03437v1`); DOI: https://doi.org/10.1016/j.physa.2022.127279; arXiv physics.soc-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are placed inside `namespace Papers.arxiv_2111_03437` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - Discrete lattice exclusion-process ABM, von Neumann neighbourhood bounds, Algorithm 1 transitions (`move`, `recruit`, `defect`), exact multi-step population conservation, Gillespie propensity and positive waiting time, ensemble and `y`-averaged spatial densities, Mild/Moderate/Severe unrest rate profiles, and street block initial density profiles.
  - Spatially uniform continuum limit ODE system, conservation `r(t) + b(t) = K`, quintic ODE reduction, inward-drift boundary conditions on `[0, K]`, exact polynomial reductions for Mild, Moderate, and Severe Unrest, and complete classification and linear stability of all steady states in `[0, K]`.
  - Degree-4 Bernstein basis change-of-basis matrix (`det M = 1 / 96`), invertible linear bijection between macroscale polynomial coefficients and microscale transition rates, boundary constraints for net quintic growth, and the 4-parameter non-identifiability family for logistic growth `r(K - r)` (including an amended sign in `\lambda_{d3}`; see `## Formalization Notes`).
  - Coupled 2D nonlinear reaction-cross-diffusion PDE system, exact cancellation of cross-diffusion fluxes and reaction terms to yield the linear diffusion equation `\partial_t (r + b) = D \nabla^2 (r + b)`, spatial integral conservation under zero-flux Neumann boundary conditions, and single-species and dimensional reductions.
- **Outside mathematical theorem scope**: Monte Carlo trajectory plots and numerical ODE/PDE solver illustrations (`ode45` / `pdepe`, Figures 1–8) are computational visualizations rather than analytical theorems.

## Module Map

- [`Papers.arxiv_2111_03437`](Papers/arxiv_2111_03437/): Top-level import module.
- [`Papers/arxiv_2111_03437/Model.lean`](Papers/arxiv_2111_03437/Model.lean): Discrete exclusion ABM, Algorithm 1 transitions, Gillespie step, ensemble/spatial averages, unrest rate profiles, and street block initial conditions (`Riots_art.tex` Section 2, Algorithm 1, Sections 2.1–2.2, Section 2.5 initial conditions).
- [`Papers/arxiv_2111_03437/ContinuumODE.lean`](Papers/arxiv_2111_03437/ContinuumODE.lean): Spatially uniform continuum limit ODE system, conservation laws, polynomial reductions for the three unrest regimes, and steady-state / linear stability classification (`Riots_art.tex` Section 2.3 & Section 2.3.1).
- [`Papers/arxiv_2111_03437/BernsteinInverse.lean`](Papers/arxiv_2111_03437/BernsteinInverse.lean): Fourth-degree Bernstein basis matrix, invertible forward/inverse parameter correspondence, net-growth boundary constraints, 4-parameter logistic inverse family, and `\lambda_{d3}` formalization note counterexample (`Riots_art.tex` Section 2.4 & Section 2.4.1).
- [`Papers/arxiv_2111_03437/CrossDiffusionPDE.lean`](Papers/arxiv_2111_03437/CrossDiffusionPDE.lean): Coupled 2D nonlinear reaction-cross-diffusion PDE system, linear diffusion equation for `T = r + b`, zero-flux Neumann conservation, and single-species / uniform reductions (`Riots_art.tex` Section 2.5).

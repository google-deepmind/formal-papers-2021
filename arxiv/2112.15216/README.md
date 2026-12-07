# Bayesian Inference for Fluid Dynamics: A Case Study for the Stochastic Rotating Shallow Water Model (`arXiv:2112.15216v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical models, nonlinear Bayesian filtering recursions, adaptive
tempering and jittering Metropolis–Hastings particle algorithms, Lorenz 1963 dynamical and
posterior symmetry theory, and Stochastic Advection by Lie Transport (SALT) rotating shallow water
and spectral random-field constructions from **Peter Jan van Leeuwen, Dan Crisan, Oana Lang, and
Roland Potthast**, *Bayesian Inference for Fluid Dynamics: A Case Study for the Stochastic
Rotating Shallow Water Model* (`arXiv:2112.15216v1`).

## Source & Attribution

- **Title**: *Bayesian Inference for Fluid Dynamics: A Case Study for the Stochastic Rotating Shallow Water Model*
- **Authors**: Peter Jan van Leeuwen, Dan Crisan, Oana Lang, and Roland Potthast
- **Source**: [https://arxiv.org/abs/2112.15216](https://arxiv.org/abs/2112.15216) (`arXiv:2112.15216v1`, 2021-12-30)
- **Copyright**: Copyright © 2021 Peter Jan van Leeuwen, Dan Crisan, Oana Lang, and Roland Potthast, retained under the Creative Commons Attribution 4.0 International license.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties (Section 5 Disclaimer of Warranties and Limitation of Liability of `CC BY 4.0`).
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2112_15216.lean` and `Papers/arxiv_2112_15216/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2112.15216v1`.
- **Non-Endorsement Notice**: Nothing in this formalization implies endorsement by the original authors or licensors.

## Mathematical Scope

All declarations in this formalization compile with zero `sorry`s in **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with **zero** external `megatheorem` axioms and
**zero** open-conjecture hypotheses:

- **Formalized mathematical content (Sections 1, 2, 3.1, 4.1, and analytical mechanisms in Sections 3.2, 4.2, and 5)**:
  - **Nonlinear Bayesian filtering and ensemble diagnostics** (`BayesianFiltering.lean`): additive Gaussian observation model $Z_t = \mathscr{H}(X_t) + V_t$, standard and isotropic Euclidean Gaussian observation densities, conditional probability integral representation of $g_t^{z_t}(x) = g(z_t - \mathscr{H}(x))$, projective-product forecast-and-assimilation recursion $\pi_t = g_t \star (\pi_{t-1}\mathcal{K}_t)$ and bridge to Del Moral's Feynman–Kac step, empirical weighted and uniform Dirac particle measures with model pushforward and importance-weight normalization, and Euclidean ensemble mean, root mean square error ($\mathrm{RMSE}$), and ensemble spread ($\mathrm{ES}$) with the exact orthogonal error decomposition $\frac{1}{N}\sum_{\ell=1}^N \|x^\ell - x^{\mathrm{truth}}\|^2 = \mathrm{RMSE}^2 + \mathrm{ES}^2$.
  - **Adaptive sequential tempering, multinomial resampling, and jittering Metropolis–Hastings regeneration** (`TemperingJittering.lean`): measure-level incremental Boltzmann–Gibbs tempering bridge $\pi_t^r \propto (g_t^{z_t})^{\phi_r} p_t$ along arbitrary tempering schedules $0 = \phi_0 < \phi_1 < \dots < \phi_R = 1$, incremental normalized particle weights, Kong's Effective Sample Size ($\mathrm{ess}(w) = (\sum_{\ell=1}^N (w^\ell)^2)^{-1} = \|w\|_{\ell^2}^{-2}$; see Formalization Notes below), Intermediate Value Theorem existence of an adaptive intermediate temperature $\phi' \in (1 - \phi, 1)$ achieving any target threshold $N_{\mathrm{threshold}} \in (\mathrm{ess}(\phi), N)$, unbiased expectation identity for multinomial resampling, Banach-space Gaussian reversibility and law preservation of the orthogonal noise jittering map $\tilde{W} = \rho W + \sqrt{1 - \rho^2}\,Z$ (Section 2, Eq. (20)), detailed balance and stationarity of the tempered jittering Metropolis–Hastings kernel, and coordinate subgrid observation projections modeling $d_Z \in \{1, 5, 100\}$ grid-point observations.
  - **Lorenz 1963 ODE, RK4 stochastic kernel, and nonlinear observation symmetry** (`Lorenz63.lean`): three-dimensional Lorenz '63 vector field (Section 3.1, Eqs. (22a)–(22c)), constant phase-space volume contraction $-(\alpha + 1 + \gamma)$ ($-41/3$ at Lorenz's classical parameters $\alpha = 10, \beta = 28, \gamma = 8/3$), complete equilibrium classification ($0$ for $\beta \le 1$; $0$ and the symmetric butterfly-wing equilibria $C_\pm = (\pm\sqrt{\gamma(\beta - 1)}, \pm\sqrt{\gamma(\beta - 1)}, \beta - 1)$ for $\beta > 1$), quadratic Lyapunov function and compact absorbing ellipsoid, fourth-order Runge–Kutta (`rk4Step`) and additive Gaussian Markov transition kernel, butterfly wing-flip orthogonal involution $S(x, y, z) = (-x, -y, z)$, exact wing-flip invariance (bimodal symmetry) of all filtering and tempered posteriors under the fully quadratic observation operator $\mathscr{H}(x, y, z) = (x^2, y^2, z^2)$ alongside unambiguous $z \ge 0$ recovery, and strict likelihood wing discrimination under the partially nonlinear operator $\mathscr{H}(x, y, z) = (x^2, y, z)$.
  - **SALT stochastic rotating shallow water equations, geostrophic balance, and spectral random fields** (`ShallowWater.lean`): planar curl, SALT Lie directional advection $\mathcal{L}_\xi v = (\xi \cdot \nabla)v$, transpose stretching $\mathcal{A}_\xi v = \sum_j v_j \nabla \xi^j$, Cartan's planar SALT identity $(\mathcal{L}_\xi + \mathcal{A}_\xi)v = \nabla\langle \xi, v\rangle + (\mathrm{curl}\,v)\,J\xi$, curl–divergence commutation $\mathrm{curl}((\mathcal{L}_\xi + \mathcal{A}_\xi)v) = \mathrm{div}((\mathrm{curl}\,v)\,\xi)$, material advection of SALT potential vorticity $q = (\mathrm{curl}\,v)/h$, geostrophic random velocity $R^v = (-(g/f)\partial_y R^p, (g/f)\partial_x R^p)$ (Section 4.1.1, Eqs. (35a)–(35b)) with Coriolis–pressure force cancellation, force orthogonality, $f$-plane solenoidality, and $\beta$-plane Sverdrup vorticity balance, 2D FFT spectral random-field generator (Section 4.1.1, Eqs. (29) and (33)) with uniform phase shifts on $[0, 1]$, zero mean, mode orthogonality, and discrete inverse-Fourier spatial covariance identity, and the unitary isomorphism between orthonormal Hilbert bases of stochastic transport modes.
- **Empirical simulation scope boundary (Sections 3.2, 4.2, and 5, Figures 1–11)**:
  The numerical simulation trajectories and empirical time-series plots (500-step Lorenz '63 runs and 50/100-step Arakawa C-grid SRSW data assimilation experiments) are computational case-study illustrations rather than formal theorems and are not re-executed as numerical traces inside Lean; all mathematical equations, operators, stochastic forcing laws, and structural properties underlying those experiments are proved in the modules below, together with concrete 50-particle non-vacuity instantiations on the paper's parameter regimes.

## Formalization Notes

- **Section 2, Eq. (17) (ESS $\ell^2$-norm summary formula)**: In Section 2 of `arXiv:2112.15216v1`, Kong's Effective Sample Size is defined in Eq. (13) as $\mathrm{ess}(\mathrm{w}) = (\sum_{\ell=1}^N (\mathrm{w}^\ell)^2)^{-1} = \|\mathrm{w}\|_{\ell^2}^{-2}$, while the summary line Eq. (17) later in Section 2 writes $\|\mathrm{w}_{t_i}(\phi_r, \mathbf{x})\|_{\ell^2}^{-1}$ (which equals $\sqrt{\mathrm{ess}(\mathrm{w})}$). `TemperingJittering.lean` follows the standard definition $\mathrm{ess}(\mathrm{w}) = \|\mathrm{w}\|_{\ell^2}^{-2}$ (`effectiveSampleSize_eq_inv_norm_sq`) and also proves the bridge identity $\|\mathrm{w}\|_{\ell^2}^{-1} = \sqrt{\mathrm{ess}(\mathrm{w})}$ (`inv_norm_toLp_eq_sqrt_effectiveSampleSize`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2112.15216v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Introduction & filtering recursion) & Diagnostics | `Papers/arxiv_2112_15216/BayesianFiltering.lean` | Gaussian observation likelihood & conditional law integral, Bayesian prediction–assimilation recursion, Feynman–Kac bridge, weighted Dirac particle measures, RMSE & Ensemble Spread orthogonal decomposition |
| Section 2 (Algorithm & jittering) & Sections 4.2 / 5 (subgrid observations) | `Papers/arxiv_2112_15216/TemperingJittering.lean` | Incremental Boltzmann–Gibbs tempering flow, adaptive ESS temperature selection via IVT, multinomial resampling unbiasedness, Banach-space Gaussian jittering reversibility & Metropolis–Hastings regeneration, subgrid observation projections |
| Section 3 (Lorenz 1963 model) & Section 5 | `Papers/arxiv_2112_15216/Lorenz63.lean` | Lorenz '63 vector field, $-(\alpha+1+\gamma)$ divergence, equilibria & Lyapunov trapping ellipsoid, RK4 & Gaussian Markov kernel, wing-flip posterior bimodality under $(x^2,y^2,z^2)$ vs. wing discrimination under $(x^2,y,z)$ |
| Section 4 (SRSW model, spectral random fields & geostrophic balance) | `Papers/arxiv_2112_15216/ShallowWater.lean` | SALT SRSW differential operators, Cartan identity & potential vorticity advection, geostrophic random forcing balance & solenoidality, 2D spectral random fields & inverse-Fourier spatial covariance, Hilbert basis isometry |
| Umbrella export | `Papers/arxiv_2112_15216.lean` | Re-exports all four paper modules |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2112_15216
lake exe module-system PaperLib Papers
```

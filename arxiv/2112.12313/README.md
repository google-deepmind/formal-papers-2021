# Mean Field Game for Modeling of COVID-19 Spread

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Viktoriya Petrakova and Olga Krivorotko, *Mean field game for modeling of COVID-19 spread* (`arXiv:2112.12313v1`, *Journal of Mathematical Analysis and Applications*, DOI `10.1016/j.jmaa.2022.126271`).

## Formalization Notes

During the formalization of Viktoriya Petrakova and Olga Krivorotko, *Mean field game for modeling of COVID-19 spread* (`arXiv:2112.12313v1`, `ArticleMFG_COVID.tex`), six localized discrepancies in the compiled discrete-scheme formulas and propositions were identified, paired with counterexamples and amended formulations in `Papers/arxiv_2112_12313/DiscreteFPK.lean` and `Papers/arxiv_2112_12313/DiscreteHJB.lean`.

### 1. Spurious `= 0` in the Operator-Split Right-Hand Side (Eq. (32), line 410)

- **Compiled statement (`ArticleMFG_COVID.tex`, line 410)**: The fourth equation of Eq. (32) writes
  $$f^C_1 = \delta m_R - \beta m_C m_I - \mu m_C + \sigma_C^2 \Delta m_C / 2 = 0.$$
- **Note**: The trailing `= 0` is incompatible with the operator-split identity $f^C_1(t, x) + f^C_2(t, x) = 0$ (line 466) and with the cross-immune PDE in Eq. (8) (line 187), where $\partial_t m_C + \nabla(m_C \alpha_C) = f^C_1 \ne 0$.
- **Formalization**: `advectionSplitRHS` (`DiscreteFPK.lean`) defines $f^C_1 = \delta m_R - \beta m_C m_I - \mu m_C + \sigma_C^2 \Delta m_C / 2$, satisfying `advectionSplitRHS_add_diffusionSplitRHS` and `advectionSplit_eq_iff_mfgSIRCPDEResidual_eq_zero`.

### 2. Unshifted Spatial Cell Index in the Weight Sum Identity (Eq. (45), lines 568–572)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 568–572)**: Remark 2 states
  $$\gamma^{i,1}_{k,j+1/2} + \gamma^{i,2}_{k,j+1/2} + \gamma^{i,3}_{k,j+1/2} = 1/\tau.$$
- **Note**: In Eq. (35) (lines 435–437), $\gamma^{i,1}_{k,j+1/2}$ depends on $\alpha^i_{k,j}$ whereas $\gamma^{i,3}_{k,j+1/2}$ depends on $\alpha^i_{k,j+1}$. Consequently, the same-cell sum equals $\frac{1}{\tau} + \frac{1}{h}(\alpha^i_{k,j} - \alpha^i_{k,j+1})$, which equals $1/\tau$ only when $\alpha^i_{k,j} = \alpha^i_{k,j+1}$. Mass conservation across cells instead relies on the shifted column sum of the matrix $\mathbb{B}^i_k$,
  $$\gamma^{i,1}_{k,j+3/2} + \gamma^{i,2}_{k,j+1/2} + \gamma^{i,3}_{k,j-1/2} = 1/\tau,$$
  together with homogeneous boundary drift $\alpha^i_{k,0} = \alpha^i_{k,N} = 0$ (Eq. (20)) at the boundary cells $j = 0, N - 1$.
- **Counterexample and formalization**:
  - `exists_shaydurovGamma_cell_sum_ne_inv_tau` (`DiscreteFPK.lean`) exhibits CFL-admissible parameters ($\tau = 1$, $h = 4$, $\alpha_L = 1$, $\alpha_R = 0$) where the same-cell sum is $5/4 \ne 1$, while the shifted sum equals $1$.
  - `shaydurovGamma_shifted_sum` and `colSum_shaydurovB_of_zero_boundary` (`ShaydurovMatrix.lean`) formalize the shifted identity and discrete mass conservation (`IsDiscFPKSIRCSolution.sum_totalMass_eq_initial` in `DiscreteFPK.lean`).

### 3. Omitted Reaction Time-Step Restriction in Discrete Nonnegativity (`Proposition 1`, lines 554–556)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 554–556)**: Proposition 1 asserts that $m^i_{k,j+1/2} \ge 0$ for all $i \in \{S,I,R,C\}$, $k = 1,\dots,M$, and $j = 1,\dots,N-1$ whenever $m^i_0(x_{j+1/2}) \ge 0$ and the Courant–Friedrichs–Lewy (CFL) conditions in Eq. (43) ($h^2 \le 4\tau\sigma_i^2$ and $\tau|\alpha^i_{k,j}| \le h/4$) hold.
- **Note**: In the explicit-reaction scheme Eqs. (38)–(40), the forward-Euler sink terms $-\beta m^S m^I - \mu m^S$, $-\gamma m^I$, $-\delta m^R$, and $-\beta m^C m^I - \mu m^C$ are subtracted at step $k-1$. Under Eq. (43), the diagonal advection-diffusion weight satisfies $\gamma^{i,2}_{k,j+1/2} \ge \frac{1}{2\tau}$, so nonnegativity of the right-hand side $\mathbb{B}^i_k m^i_{k-1} + f^{i,h}_{k-1}$ requires $\tau$ to satisfy the explicit reaction step-size conditions $2\tau\gamma \le 1$, $2\tau\delta \le 1$, and $2\tau(\beta m^I_{k-1,j+1/2} + \mu) \le 1$. In addition, the continuous intermediate-value argument in the proof (choosing $\zeta \in [(k_0-1)\tau, k_0\tau]$ with $m^{i_0,h}(\zeta, x_{j_0+1/2}) = 0$) does not restrict the jump across a single discrete time step of size $\tau$.
- **Counterexample and formalization**:
  - `exists_discFPKSIRC_neg_of_cfl_only` (`DiscreteFPK.lean`) constructs a strictly positive initial condition ($m^i_0 \equiv 1/10 > 0$), positive epidemiological parameters ($\beta = \mu = \gamma = \delta = 1$, $\varepsilon = 1/2$, $\sigma_i = 1$), and zero drift ($\alpha \equiv 0$, satisfying `SatisfiesDiscCFL` and `SatisfiesDiscZeroBoundaryControl` on $T = 10$, $M = 1$, $N = 2$) whose exact discrete solution has $m^I_{1, 1/2} = -3/4 < 0$.
  - `IsDiscFPKSIRCSolution.nonneg_succ_of_step_bound` and `IsDiscFPKSIRCSolution.nonneg_of_apriori_cfl` (`DiscreteFPK.lean`) prove nonnegativity under Eq. (43), zero boundary drift, $2\tau\gamma \le 1$, $2\tau\delta \le 1$, and the *a priori* mass-controlled bound $2\tau(\beta \|m_0\|_{1,h}/h + \mu) \le 1$.

### 4. Omitted CFL and Zero-Boundary-Drift Hypotheses in Discrete $L^1$ Stability (`Proposition 2`, lines 575–594)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 575–594)**: Proposition 2 states
  $$\max_{0 \le k \le M} \|m^{i,h}(t_k,\cdot)\|_{1,h} \le \|m^i_0(\cdot)\|_{1,h} + T \max_{0 \le k \le M} \|f^{i,h}(t_k,\cdot)\|_{1,h}$$
  for Eqs. (38)–(40) with initial condition Eq. (41) and boundary condition Eq. (30), without restating Eq. (43) or the zero boundary drift condition Eq. (20) ($\alpha^i_{k,0} = \alpha^i_{k,N} = 0$) in the proposition statement.
- **Note**: Both Eq. (43) (ensuring $\mathbb{A}$ is an M-matrix and $\mathbb{B}^i_k \ge 0$) and $\alpha^i_{k,0} = \alpha^i_{k,N} = 0$ (ensuring the column sums of $\mathbb{B}^i_k$ equal $1/\tau$ at the boundary cells $j = 0, N - 1$) are necessary for the discrete $L^1$ contraction bound.
- **Counterexample and formalization**:
  - `exists_discFPKSIRC_violates_L1_bound_without_cfl` and `exists_discFPKSIRC_violates_L1_bound_without_zero_boundary` (`DiscreteFPK.lean`) construct exact discrete solutions with $f^{i,h} \equiv 0$ on $(T, M, N) = (1, 1, 2)$ where $\|m^S(t_1,\cdot)\|_{1,h} > \|m^S_0\|_{1,h}$ when either Eq. (43) or $\alpha^i_{k,0} = \alpha^i_{k,N} = 0$ is omitted.
  - `IsDiscFPKSIRCSolution.sup_gridL1Norm_le` and `IsDiscFPKSIRCSolution.sup_gridL1Norm_le_all` (`DiscreteFPK.lean`) establish the sharp discrete $L^1(0,1)$ bound under `SatisfiesDiscCFL` and `SatisfiesDiscZeroBoundaryControl`.

### 5. Missing $\tau$ Scaling in the Discrete Infected Terminal Condition (Eq. (57), lines 669–676)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 669–676)**: Eq. (57) writes $\mathbb{A} v^{I,h}_{M,\cdot} = m^{I,h}_{M,\cdot}$ for $i = I$.
- **Note**: In the discrete Lagrangian Eqs. (51)–(52) (lines 629–641), the FPK constraint inner products carry a factor of $\tau$, so the terminal boundary term is $\tau \langle m^{I,h}_{M,\cdot}, \mathbb{A} v^{I,h}_{M,\cdot} \rangle$, whereas the terminal cost in Eq. (47) (line 602) is $\frac{h}{2} \sum_{j=0}^{N-1} (m^{I,h}_{M,j+1/2})^2 = \frac{1}{2} \langle m^{I,h}_{M,\cdot}, m^{I,h}_{M,\cdot} \rangle$. Differentiating Eq. (52) with respect to $m^{I,h}_{M,\cdot}$ therefore gives
  $$\tau \mathbb{A} v^{I,h}_{M,\cdot} = m^{I,h}_{M,\cdot}.$$
- **Formalization**: `hasDerivAt_discMfgLagrangian_m_last_I` (`DiscreteHJB.lean`) proves that stationarity of `discMfgLagrangian` in $m^I_M$ is equivalent to $\tau \mathbb{A} v^I_M = m^I_M$ (`IsDiscHJBScaledSolution`), alongside `IsDiscHJBSolution` for the unscaled equation Eq. (57).

### 6. Omitted Zero-Boundary-Drift Hypothesis and $\tau$ Factor in Discrete $L^\infty$ Stability (`Proposition 3`, lines 678–705)

- **Compiled statement (`ArticleMFG_COVID.tex`, lines 678–705)**: Proposition 3 states under Eq. (43) that
  $$\max_{0 \le k \le M} \|v^{i,h}(t_k,\cdot)\|_{\infty,h} \le T \max_{0 \le k \le M} \|z^{i,h}(t_k,\cdot)\|_{\infty,h} \quad (i \in \{S,R,C\}),$$
  $$\max_{0 \le k \le M} \|v^{I,h}(t_k,\cdot)\|_{\infty,h} \le \|m^I(t_M,\cdot)\|_{\infty,h} + T \max_{0 \le k \le M} \|z^{I,h}(t_k,\cdot)\|_{\infty,h}.$$
- **Discrepancies**:
  1. Backward $\ell_\infty$ stability of Eq. (54) requires $\alpha^i_{k,0} = \alpha^i_{k,N} = 0$ (Eq. (20)) so that the row sums of $(\mathbb{B}^i_{k+1})^T$ equal $1/\tau$ at boundary cells $j = 0, N - 1$.
  2. Under unscaled Eq. (57) ($\mathbb{A} v^I_M = m^I_M$), the proof's own estimate Eq. (59) (line 703) gives $\|v^{I,h}(t_k,\cdot)\|_{\infty,h} \le \tau \|m^{I,h}(t_M,\cdot)\|_{\infty,h} + (M - k)\tau \|z^{I,h}(t_k,\cdot)\|_{\infty,h}$, which requires $\tau \le 1$ to bound $\tau \|m^{I,h}(t_M,\cdot)\|_{\infty,h}$ by $\|m^{I,h}(t_M,\cdot)\|_{\infty,h}$; under the variationally consistent scaled condition $\tau \mathbb{A} v^I_M = m^I_M$, $\|v^{I,h}(t_M,\cdot)\|_{\infty,h} \le \|m^{I,h}(t_M,\cdot)\|_{\infty,h}$ holds for all $\tau > 0$.
- **Counterexample and formalization**:
  - `exists_discHJB_violates_linfty_bound_without_zero_boundary_S` (`DiscreteHJB.lean`) constructs a solution of `IsDiscHJBSolution` on $(M, N, T) = (2, 2, 2)$ satisfying both CFL conditions Eq. (43) with $\alpha^S_{k,0} = 1/8 \ne 0$ that violates the $S$-compartment bound.
  - `exists_discHJB_violates_linfty_bound_I_of_tau_gt_one` (`DiscreteHJB.lean`) constructs a solution of `IsDiscHJBSolution` on $(M, N, T) = (1, 2, 10)$ ($\tau = 10 > 1$) satisfying Eq. (43) and zero boundary drift that violates the $\tau$-unscaled $I$-compartment bound.
  - `IsDiscHJBSolution.sup_gridLinftyNorm_le_of_ne_I`, `IsDiscHJBSolution.sup_gridLinftyNorm_I_le_tau`, `IsDiscHJBSolution.sup_gridLinftyNorm_I_le_of_timeStep_le_one`, and `IsDiscHJBScaledSolution.sup_gridLinftyNorm_I_le` (`DiscreteHJB.lean`) establish the sharp discrete $L^\infty$ bounds.

## Source & Attribution

- **Title**: *Mean field game for modeling of COVID-19 spread*
- **Author(s)**: Viktoriya Petrakova, Olga Krivorotko
- **Copyright**: Copyright © 2021 Viktoriya Petrakova, Olga Krivorotko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.12313 (`arXiv:2112.12313v1`); DOI: https://doi.org/10.1016/j.jmaa.2022.126271; *Journal of Mathematical Analysis and Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All definitions, analytical results, finite-difference stability/conservation/optimality theorems, counterexamples, and regional parameter benchmarks are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms across the seven submodules under `Papers/arxiv_2112_12313/`. Empirical trajectory plots comparing numerical curves with Novosibirsk epidemiological time series (Figures 2–4) and external inverse-problem parameter fitting procedures lie outside the scope of the formalized mathematical statements; all underlying continuous and discrete models, propositions, and parameter datasets (Tables 1–3, Eqs. (1)–(66)) are covered. See `## Formalization Notes` for localized statement discrepancies in the discrete scheme and Propositions 1–3.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2112_12313`:

- [`Papers/arxiv_2112_12313/ContinuousSIRC.lean`](Papers/arxiv_2112_12313/ContinuousSIRC.lean): macroscopic SIRC compartmental ODE (Eq. (1)), total mass conservation, nonnegativity, reduction to SIRS at $\varepsilon = 1$, piecewise-polynomial strategy cost $F_i$ and unique derivative inverse (Eqs. (12)–(13), (25)), state payment $g_i$ and partial derivatives (Eq. (14)), external corrective control $\rho_i$ (Eqs. (26)–(27)), and smooth Neumann-compatible initial densities (Eqs. (65)–(66)).
- [`Papers/arxiv_2112_12313/ContinuousMFG.lean`](Papers/arxiv_2112_12313/ContinuousMFG.lean): single-population 1D Fokker–Planck PDE (Eqs. (5)–(7)), spatial four-compartment MFG-SIRC PDE system (Eqs. (8)–(10)), reduction of total compartment density to the scalar Fokker–Planck equation, total population mass conservation, objective functional $J$ (Eq. (11)), weak residuals (Eqs. (15)–(18)), and 2D spacetime integration by parts under boundary conditions Eqs. (19)–(20).
- [`Papers/arxiv_2112_12313/OptimalityMFG.lean`](Papers/arxiv_2112_12313/OptimalityMFG.lean): saddle-point Lagrangian $\mathfrak{I}$ (Eqs. (21)–(22)), coupled Hamilton–Jacobi–Bellman system (Eqs. (23)–(24)) via directional first variations in $m_i$, unique optimal feedback control (Eq. (25)), and external corrective control optimality (Eqs. (28)–(29)).
- [`Papers/arxiv_2112_12313/ShaydurovMatrix.lean`](Papers/arxiv_2112_12313/ShaydurovMatrix.lean): uniform space-time grid, homogeneous Neumann ghost extension (Eq. (30)), piecewise-linear spatial reconstruction, discrete $L^1$ and $L^\infty$ grid norms (Eq. (50)), Shaydurov advection-diffusion matrices $\mathbb{A}$, $\mathbb{B}_k^i$, and $\mathfrak{A}^i$ (Eqs. (34)–(43)), M-matrix and inverse $\ell_\infty$ bounds (Remark 1), shifted weight conservation (Eq. (45)), and $O(\tau + h^2)$ Taylor consistency (Remark 3).
- [`Papers/arxiv_2112_12313/DiscreteFPK.lean`](Papers/arxiv_2112_12313/DiscreteFPK.lean): advection-diffusion operator split (Eqs. (31)–(33)), coupled discrete FPK-SIRC scheme (Eqs. (38)–(43)), unique solvability, discrete total mass conservation (Eq. (44), Remark 2), discrete nonnegativity counterexample and sharp repaired step-size bounds (Proposition 1), discrete $L^1(0, 1)$ stability counterexamples and sharp bounds (Proposition 2), and the three-period Novosibirsk dataset and benchmark.
- [`Papers/arxiv_2112_12313/DiscreteHJB.lean`](Papers/arxiv_2112_12313/DiscreteHJB.lean): discrete objective functional $J^h$ (Eqs. (47)–(48)), discrete weak FPK residual and summation by parts (Eq. (51)), discrete saddle-point Lagrangian $\mathfrak{I}^h$ (Eqs. (52)–(53)), backward adjoint HJB system (Eqs. (54)–(57)), discrete $L^\infty$ counterexamples and sharp amended bounds (Proposition 3, Eqs. (58)–(59)), and discrete feedback control optimality (Eq. (60)).
- [`Papers/arxiv_2112_12313/DiscreteExternalControl.lean`](Papers/arxiv_2112_12313/DiscreteExternalControl.lean): discrete external corrective control (Eq. (61)), preservation of discrete CFL and zero boundary drift, discrete external objective functional and Lagrangian (Eqs. (62)–(64)), piecewise external optimality characterization, forward-backward policy iteration fixed-point equivalence, second-order spatial gradient/midpoint consistency, and Novosibirsk benchmarks.

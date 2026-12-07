# Semidiscrete Linear Evolution Problems on the Finite Interval via the Unified Transform Method

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jorge Cisneros and Bernard Deconinck, *"The numerical solution of semidiscrete linear evolution problems on the finite interval using the Unified Transform Method"* (`arXiv:2112.01631v1`, 2021-12-02), inside `namespace Papers.arxiv_2112_01631`.

## Formalization Notes

The notes below record mathematical discrepancies and implicit-convention clarifications in compiled statements and displayed formulas of Jorge Cisneros and Bernard Deconinck, *"The numerical solution of semidiscrete linear evolution problems on the finite interval using the Unified Transform Method"* (`arXiv:2112.01631v1`, `main.tex`), along with the corresponding compiling counterexamples and amended statements in `namespace Papers.arxiv_2112_01631`.

### 1. §4.1, Equation (4.13) (`advec1_numerical1_FI`, `main.tex:405`): Inflow Boundary Endpoint

- **Compiled text**: For the rightward-traveling wave speed $c = 1$ in $q_t = q_x$ on $0 < x < 1$, line 405 writes the Dirichlet boundary condition at the left endpoint $x = 0$:
  $$q(0, t) = v^{(0)}(t) = \phi(1 + t), \quad t > 0.$$
- **Mathematical note**: Because characteristics of $q_t = q_x$ travel from right to left ($q(x, t) = \phi(x + t)$), $x = 1$ is the inflow boundary where $q(1, t) = \phi(1 + t)$ continues the initial profile $\phi$ from outside $(0, 1)$, as formulated in Equation (4.1) (`advec1_prob`, `main.tex:211`). Evaluating the exact traveling-wave continuation $q(x, t) = \phi(x + t)$ for the two-peak hyperbolic-secant profile $\phi$ at $x = 0$ does not equal $\phi(1 + t)$ (for instance at $t = 0$ and at $t = 1 > 0$).
- **Counterexample and formalization**: `Papers.arxiv_2112_01631.erratum_advec1_benchmark_left_bc` and `Papers.arxiv_2112_01631.advec1BenchmarkExact_right_bc` (`Papers/arxiv_2112_01631/AdvectionRemarks.lean`).

### 2. §4.2, Equation (4.23) (`IC_soln_advec_forward2`, `main.tex:562`): Exponent of $cT / (2h)$

- **Compiled text**: Line 562 writes the initial-condition integral for the second-order forward advection scheme as
  $$e^{-3cT/(2h)} \sum_{m=0}^{N-n} \sum_{k=0}^{\lfloor m/2 \rfloor} \frac{4^{m-2k}(-1)^k}{(m-2k)!\,k!} \left(\frac{cT}{2h}\right)^{m-2k} \phi_{m+n}.$$
- **Mathematical note**: In the unit-circle residue expansion of $z^{-m-1}\exp((cT/(2h))(4z - z^2)) = z^{-m-1} e^{4Cz} e^{-Cz^2}$ with $C = cT/(2h)$, pairing the $z^{m-2k}$ term of $e^{4Cz}$ with the $z^{2k}$ term $(-C)^k / k!$ of $e^{-Cz^2}$ gives $C^{(m-2k)+k} = C^{m-k}$ rather than $C^{m-2k}$. At $c = 2, h = 1, N = 2, T = 2, n = 0$ (`C = 2`) and $\phi_m = \delta_{m,2}$, the exact integral equals $30 e^{-6}$ whereas the printed exponent gives $31 e^{-6}$.
- **Counterexample and formalization**: `Papers.arxiv_2112_01631.erratum_IC_soln_advec_forward2`, `Papers.arxiv_2112_01631.advec2SeriesIC`, and `Papers.arxiv_2112_01631.advec1Forward2SDUTM_ic_eq_series` (`Papers/arxiv_2112_01631/AdvectionHigherOrder.lean`).

### 3. §4.2, Equation (4.24) (`BC_soln_advec_forward2`, `main.tex:573`): Prefactor and Exponent in $B_j(n, T, v)$

- **Compiled text**: Line 572 defines $B_j(n, T, v) = \frac{c}{4\pi}\int_{-\pi/h}^{\pi/h} e^{ik(nh - L + h + jh)} e^{-WT} V(W, T)\,dk$, and line 573 expands it as
  $$\frac{a c}{2h} \sum_{k=0}^{\lfloor (N - j - n)/2 \rfloor} \frac{4^{N-j-n-2k}(-1)^k}{(N-j-n-2k)!\,k!} \int_0^T e^{-3c(T-t)/(2h)} \left(\frac{c(T-t)}{2h}\right)^{N-j-n-2k} v(t)\,dt.$$
- **Mathematical note**: First, the factor $a$ in $ac / (2h)$ is unbound in the definition of $B_j(n, T, v)$ on line 572 (which already absorbed the weights $3, -1, -h/c, -h^2/(2c^2)$ in line 568, so the prefactor is $c / (2h)$). Second, by the same Cauchy-product residue calculation as in Equation (4.23) (`IC_soln_advec_forward2`), the power of $c(T-t)/(2h)$ is $N - j - n - k$ (for $n + j \le N$, and $0$ when $n + j > N$, e.g. $n = N, j = 1$) rather than $N - j - n - 2k$. Even after setting $a = 1$, at $c = 2, L = 3, N = 2$ ($h = 1$), $T = 2, n = 0, j = 0$, and $v(t) = 1$, the printed formula disagrees with $B_0(0, 2, 1)$.
- **Counterexample and formalization**: `Papers.arxiv_2112_01631.erratum_BC_soln_advec_forward2`, `Papers.arxiv_2112_01631.advec2BoundaryB`, `Papers.arxiv_2112_01631.advec2BoundaryB_eq_integral`, and `Papers.arxiv_2112_01631.advec1Forward2SDUTM_eq_series` (`Papers/arxiv_2112_01631/AdvectionHigherOrder.lean`).

### 4. §4, Remark 4.1 (`main.tex:650`): Modified Boundary Equation for First-Order Forward Neumann Closure

- **Compiled text**: Discussing the first-order forward discretization $(q_{N+2}(t) - q_{N+1}(t))/h = \dot{v}(t)/c$ of Equation (4.20a) (`advec1_neumann_bc`), line 650 states that the modified boundary condition is $p_x(L, t) = \dot{v}(t) + (h/2) p_{xx}(L, t)$.
- **Mathematical note**: Taylor expanding a smooth profile $p$ at $x = L$ gives $(p(L + h, t) - p(L, t))/h = p_x(L, t) + (h/2) p_{xx}(L, t) + \mathcal{O}(h^2)$. Equating this quotient to $\dot{v}(t)/c$ and solving for $p_x(L, t)$ yields
  $$p_x(L, t) = \frac{\dot{v}(t)}{c} - \frac{h}{2} p_{xx}(L, t) + \mathcal{O}(h^2),$$
  recovering the wave-speed factor $1/c$ and reversing the sign of $(h/2) p_{xx}(L, t)$.
- **Counterexample and formalization**: `Papers.arxiv_2112_01631.erratum_advec2_low_modified_bc` and `Papers.arxiv_2112_01631.advec2_low_modified_bc_isBigO` (`Papers/arxiv_2112_01631/AdvectionRemarks.lean`).

### 5. §5.2 (`main.tex:1364`): Signs in the Modified Neumann Boundary Conditions for the Heat Equation

- **Compiled text**: From the first-order Neumann boundary discretizations $(q_0(t) - q_{-1}(t))/h = u^{(1)}(t)$ and $(q_{N+2}(t) - q_{N+1}(t))/h = v^{(1)}(t)$ (`heat_N_stencils`, `main.tex:1260`), line 1364 writes the modified boundary equations as
  $$q_x(0, t) = u^{(1)}(t) - \frac{h}{2} q_{xx}(0, t) \quad \text{and} \quad q_x(L, t) = v^{(1)}(t) + \frac{h}{2} q_{xx}(L, t).$$
- **Mathematical note**: Because $(p(0, t) - p(-h, t))/h = p_x(0, t) - (h/2) p_{xx}(0, t) + \mathcal{O}(h^2)$ and $(p(L + h, t) - p(L, t))/h = p_x(L, t) + (h/2) p_{xx}(L, t) + \mathcal{O}(h^2)$, transposing the $\pm (h/2) p_{xx}$ terms to express $p_x$ in terms of $u^{(1)}$ and $v^{(1)}$ flips both signs:
  $$p_x(0, t) = u^{(1)}(t) + \frac{h}{2} p_{xx}(0, t) + \mathcal{O}(h^2) \quad \text{and} \quad p_x(L, t) = v^{(1)}(t) - \frac{h}{2} p_{xx}(L, t) + \mathcal{O}(h^2).$$
  For the exact heat solution $p(x, t) = x^2 + 2t$ on $[0, L]$ ($L > 0, h > 0$), the printed signs leave nonvanishing $\mathcal{O}(h)$ residuals $2h$ and $-2h$ (which fail to be $\mathcal{O}(h^2)$ as $h \to 0$), whereas the transposed equations hold identically.
- **Counterexample and formalization**: `Papers.arxiv_2112_01631.erratum_heatNeumann_modified_bc_signs`, `Papers.arxiv_2112_01631.heatNeumann_left_modified_bc_transposed`, and `Papers.arxiv_2112_01631.heatNeumann_right_modified_bc_transposed` (`Papers/arxiv_2112_01631/HeatNeumannBenchmark.lean`).

### 6. §5.3, Remark 5.2 (`main.tex:1490`): Right-Boundary Third-Order Neumann Stencil

- **Compiled text**: For the fourth-order centered heat discretization with Neumann boundary conditions, Remark 5.2 notes that the global relation depends on the eight nodal transforms $\{f_{-2}, f_{-1}, f_0, f_1, g_{-1}, g_0, g_1, g_2\}$ (`main.tex:1487`), and line 1490 writes the second pair of boundary equations as
  $$\frac{f_{-2} - 6 f_{-1} + 3 f_0 + 2 f_1}{6h} = U^{(1)}, \qquad \frac{g_{-2} - 6 g_{-1} + 3 g_0 + 2 g_1}{6h} = V^{(1)}.$$
- **Mathematical note**: The right-boundary formula repeats the left-boundary index offsets $(-2, -1, 0, 1)$, introducing a ninth nodal transform $g_{-2}$ (at the interior node $x_{N-1} = L - 2h$ for $N \ge 2$) outside the eight global-relation unknowns and leaving $g_2$ unconstrained outside the global relation. Consequently, the resulting $8 \times 9$ homogeneous system has a nontrivial kernel at every spectral parameter $k \in \mathbb{C}$. Reflecting the left-boundary $\mathcal{O}(h^3)$ stencil across $x = L$ yields
  $$\frac{-2 g_{-1} - 3 g_0 + 6 g_1 - g_2}{6h} = V^{(1)},$$
  which involves only $\{g_{-1}, g_0, g_1, g_2\}$, achieves $\mathcal{O}(h^3)$ accuracy, and closes the $8 \times 8$ boundary-and-symmetry system uniquely (with `heat4_neumann_reflected_homog_eq_zero` certifying invertibility at the deformed-contour witness point $k = -i \log(64)/h$).
- **Counterexample and formalization**: `Papers.arxiv_2112_01631.erratum_heat4_neumann_right_stencil_unclosed`, `Papers.arxiv_2112_01631.heat4_neumann_reflected_stencils_solve`, and `Papers.arxiv_2112_01631.heat4_neumann_reflected_homog_eq_zero` (`Papers/arxiv_2112_01631/HeatHigherOrderRemarks.lean`).

### 7. §7 (`main.tex:1802`): Undamped vs. Damped Right-Boundary Time Transform $g_0(W_\ell, T)$

- **Compiled text**: When evaluating the Dirichlet Schrödinger series (`class_soln_LS_centered_FI`, `main.tex:1641`) for the benchmark problem (`LS_numerical1_FI`) with $u^{(0)}(t) = 0$ and $v^{(0)}(t) = 2$, line 1802 writes $f_0(W_\ell, T) = 0$ and $g_0(W_\ell, T) = 2(1 - e^{-W_\ell T}) / W_\ell$.
- **Mathematical note**: By the nodal time-transform definition (3.3) (`G`, `main.tex:177`, reiterated in `main.tex:1645`), $g_0(W_\ell, T) = \int_0^T e^{W_\ell t} \cdot 2\,dt = 2(e^{W_\ell T} - 1) / W_\ell$ for $W_\ell \ne 0$. The expression $2(1 - e^{-W_\ell T}) / W_\ell$ is instead the damped product $e^{-W_\ell T} g_0(W_\ell, T)$ after multiplying by the outer factor $e^{-W_\ell T}$ in `class_soln_LS_centered_FI`. On the benchmark grid ($L = 1, N = 1, \ell = 1$, where $W_1 = 4i \ne 0$) at $T = \pi / 4 \in [10^{-2}, 10^1]$, $g_0(W_1, T) = i$ whereas $2(1 - e^{-W_1 T}) / W_1 = -i$.
- **Counterexample and formalization**: `Papers.arxiv_2112_01631.erratum_ls_sec7_g0_factor`, `Papers.arxiv_2112_01631.erratum_ls_sec7_g0_factor_lsMode`, `Papers.arxiv_2112_01631.timeTransform_two_profile`, `Papers.arxiv_2112_01631.exp_neg_mul_timeTransform_two_profile`, and `Papers.arxiv_2112_01631.lsSeriesSol_dirichletBenchmark_bc` (`Papers/arxiv_2112_01631/SchrodingerBenchmark.lean`).

### 8. §8 (`main.tex:1866` and `main.tex:1870`): Alternating Sign in Small-Time Boundary Coefficients $K_\ell(n)$

- **Compiled text**: Line 1866 expresses the small-time Taylor coefficient $K_\ell(n)$ of `soln_advec_forward_splitstep` in terms of the spectral moments $I_m(n) = \int_{-\pi/h}^{\pi/h} e^{ik(n-N)h} W^m\,dk$ as
  $$K_\ell(n) = \frac{c}{2\pi \cdot \ell!} \sum_{j=0}^{\ell-1} I_{\ell-1-j}(n) \left.\frac{d^j v^{(0)}(t)}{dt^j}\right|_{t=t_0},$$
  and line 1870 substitutes the closed-form evaluation of $I_{\ell-1-j}(n)$ to write
  $$K_\ell(n) = \frac{(-1)^{N-n}}{(N-n)!\,\ell!} \sum_{j=0}^{\ell-1} \frac{(-1)^j (\ell-1-j)!}{(\ell-1-j-N+n)!} \left(\frac{c}{h}\right)^{\ell-j} \left.\frac{d^j v^{(0)}(t)}{dt^j}\right|_{t=t_0}.$$
- **Mathematical note**: Expanding $e^{-W(\tau - s)}$ in powers of $\tau - s$ contributes $(-W)^{\ell-1-j} = (-1)^{\ell-1-j} W^{\ell-1-j}$ (matching the explicit $-W v^{(0)}(t_0)$ term in $K_2(n)$ on line 1860 and the alternating signs in $K_3(n)$ on line 1861). Omitting $(-1)^{\ell-1-j}$ in line 1866, or replacing $(-1)^{\ell-1-j}$ by $(-1)^j = (-1)^{\ell-1}(-1)^{\ell-1-j}$ in line 1870, negates $K_\ell(n)$ for every positive even order $\ell$ (such as $\ell = 2$) while agreeing for odd $\ell$ ($\ell = 1, 3$). At $c = 1, L = 2, N = 1$ ($h = 1$), $n = 1, t_0 = 0$, and $v^{(0)}(t) = 1$, $K_2(1) = -1/2$, whereas both line 1866 and line 1870 give $+1/2$ and reduce the small-time expansion error from $\mathcal{O}(\tau^4)$ to $\mathcal{O}(\tau^2)$.
- **Counterexample and formalization**: `Papers.arxiv_2112_01631.erratum_smallTime_line1866_missing_sign`, `Papers.arxiv_2112_01631.erratum_smallTime_line1870_even_ell_sign`, `Papers.arxiv_2112_01631.advec1SmallTimeKIntegral_eq_sum_momentI`, `Papers.arxiv_2112_01631.advec1SmallTimeK`, `Papers.arxiv_2112_01631.advec1SmallTimeKIntegral_eq_advec1SmallTimeK`, and `Papers.arxiv_2112_01631.soln_splitstep1_isBigO` (`Papers/arxiv_2112_01631/SmallTime.lean`).

### 9. §4, Remark 4.3 (`main.tex:868`): Underdetermined Non-Uniqueness for Centered Advection

- **Compiled text**: For the centered semidiscretization of $q_t = -c q_x$ ($c > 0$) on $(0, L)$ with initial condition $\phi$ and left Dirichlet condition $q(0, t) = u^{(0)}(t)$ (Equation (4.29), `advec2_prob`), line 868 concludes that a solution to the centered-discretized IBVP "does not exist" because the global relation (Equation (4.30), `GR_advec2_centered`) contains three unknown boundary transforms ($f_1, g_0, g_1$) while the dispersion symmetry $\nu_1(k) = -k - \pi/h$ provides only two equations.
- **Mathematical note**: Because the centered stencil at $n = N + 1$ depends on the unprescribed ghost trajectory $q_{N+2}(t)$, the resulting finite-dimensional linear ODE system on $1 \le n \le N + 1$ is underdetermined rather than inconsistent: solutions exist for any smooth choice of $q_{N+2}(t)$, but they are not uniquely determined by $(\phi, u^{(0)})$ alone, so no closed SD-UTM formula depending solely on $(\phi, u^{(0)})$ can represent all solutions.
- **Counterexample and formalization**: `Papers.arxiv_2112_01631.advecCentered_ibvp_nonunique` exhibits two distinct solutions of `Papers.arxiv_2112_01631.IsAdvecCenteredIBVPSol` for zero data ($\phi = 0$, $u^{(0)} = 0$) that differ at $n = N + 1$ for any $c, h, T > 0$ (`Papers/arxiv_2112_01631/AdvectionRemarks.lean`).

## Source & Attribution

- **Title**: *The numerical solution of semidiscrete linear evolution problems on the finite interval using the Unified Transform Method*
- **Author(s)**: Jorge Cisneros, Bernard Deconinck
- **Copyright**: Copyright © 2021 Jorge Cisneros, Bernard Deconinck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.01631 (`arXiv:2112.01631v1`, 2021-12-02); arXiv `math.NA` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled mathematical scope**: Covers all compiled mathematical definitions, semidiscrete initial-boundary value problems, local divergence relations, global relations, dispersion symmetries, contour deformations and remainder-vanishing arguments, semidiscrete Unified Transform Method (SD-UTM) integral representations, discrete Fourier and residue series representations, finite-dimensional ODE existence and uniqueness results, continuum limits as $h \to 0$, modified PDE and boundary-stencil asymptotic truncation estimates, analytical benchmark solutions and compatibility identities, and small-time split-step expansions across §§1–9 of `main.tex` (`arXiv:2112.01631v1`). Draft passages commented out with `%` in `main.tex` are excluded, and empirical MATLAB error and wall-clock runtime plots in §§4–7 lie outside mathematical theorem scope.
- **Formalization notes**: Statement discrepancies identified in the compiled `arXiv:2112.01631v1` text, together with compiling counterexamples on genuine carriers and the corresponding repaired Lean statements, are documented in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2112_01631.lean`: Top-level umbrella re-exporting all 15 formalization modules.
- `Papers/arxiv_2112_01631/SemidiscreteUTM.lean` (§3): Spatial forward difference operator `shiftOp`, uniform mesh step `meshStep`, semidiscrete Fourier transform pair `sdFourier` and `sdInvFourier`, left/right nodal time transforms, periodic horizontal contour shifting and exponential-decay vanishing lemmas, rectangle simple-pole residue evaluation, linear ODE uniqueness, and the local-to-global relation bridge.
- `Papers/arxiv_2112_01631/AdvectionForward.lean` (§4.1): First-order forward semidiscretization of $q_t = c q_x$ ($c > 0$) on $(0, L)$, upper-half-plane elimination of $f_0$, SD-UTM integral representation, exact factorial and log-Gamma series representations, existence and uniqueness, continuum limits, and $\mathcal{O}(h^2)$ modified advection-diffusion PDE truncation error.
- `Papers/arxiv_2112_01631/AdvectionHigherOrder.lean` (§4.2): Second-order one-sided forward semidiscretization of $q_t = c q_x$, general upper-half-plane forward-boundary elimination, nontrivial symmetry $\nu_1(k)$, centered first- and second-derivative ghost-node closure, SD-UTM integral formula, ODE uniqueness, $\mathcal{O}(h^3)$ dispersive modified PDE error, and repaired Cauchy-product series representation.
- `Papers/arxiv_2112_01631/AdvectionRemarks.lean` (§4.1 benchmark & §4 Remarks 4.1–4.3): Two-peak hyperbolic-secant benchmark problem, Remark 4.1 one-sided forward boundary stencils and lower-order first-derivative Neumann closure, Remark 4.2 spatial grid reflection equivalence between forward $q_t = c q_x$ and backward $q_t = -c q_x$, and Remark 4.3 centered advection bidirectional half-plane growth and non-uniqueness without outflow closure.
- `Papers/arxiv_2112_01631/HeatDirichlet.lean` (§5.1): Centered second-order semidiscretization of $q_t = q_{xx}$ with Dirichlet boundary conditions, decay sector characterization, shifted-contour SD-UTM integral formula, classical discrete sine series, existence and uniqueness, continuum limit, $\mathcal{O}(h^4)$ dissipative modified PDE, and exact continuous benchmark solution.
- `Papers/arxiv_2112_01631/HeatNeumann.lean` (§5.2): Centered second-order semidiscretization of $q_t = q_{xx}$ with first-order Neumann boundary stencils, $4 \times 4$ boundary elimination, shifted-contour SD-UTM integral representation, and $h \to 0$ continuum limits.
- `Papers/arxiv_2112_01631/HeatNeumannSeries.lean` (§5.2): Half-shifted discrete cosine series representation via rectangle residues, exact discrete cosine orthogonality, direct IBVP verification, and ODE uniqueness.
- `Papers/arxiv_2112_01631/HeatNeumannBenchmark.lean` (§5.2): Taylor asymptotics for the modified Neumann boundary conditions, sign-reversal counterexample, and exact continuous Fourier cosine series solution of the inhomogeneous Neumann benchmark IBVP on $[0, 1]$.
- `Papers/arxiv_2112_01631/HeatHigherOrder.lean` (§5.3): Fourth-order centered Dirichlet semidiscretization of $q_t = q_{xx}$, quartic dispersion relation and symmetries $\nu_1, \nu_2, \nu_3$, paired fourth-order even-derivative boundary stencils, $8 \times 8$ boundary elimination independent of $\nu_2, \nu_3$, SD-UTM integral formula, and ODE uniqueness.
- `Papers/arxiv_2112_01631/HeatHigherOrderRemarks.lean` (§5.3): Continuum limits as $h \to 0$ (including $\mathcal{O}(h^2)$ and $\mathcal{O}(h^4)$ vanishing of higher-derivative boundary terms), $\mathcal{O}(h^4)$ stencil accuracy and linear independence, Remark 5.1 second-order centered boundary closure, and Remark 5.2 fourth-order Neumann global relation, $\mathcal{O}(h^4)$/$\mathcal{O}(h^3)$ truncation bounds, and reflected right-boundary closure.
- `Papers/arxiv_2112_01631/SchrodingerDirichlet.lean` (§6.1): Centered second-order Dirichlet semidiscretization of $q_t = (i/2) q_{xx}$, quadrant decay geometry, shifted-contour SD-UTM integral representation, discrete sine series, uniqueness, $P_6^+$ ray decay as $R \to \infty$, continuum limit, and $\mathcal{O}(h^4)$ dispersive modified PDE.
- `Papers/arxiv_2112_01631/SchrodingerNeumann.lean` (§6.2): Centered second-order Neumann semidiscretization of $q_t = (i/2) q_{xx}$ with first-order flux stencils, $4 \times 4$ boundary system, shifted-contour SD-UTM integral formula, and continuum limits.
- `Papers/arxiv_2112_01631/SchrodingerNeumannSeries.lean` (§6.2): Half-shifted discrete cosine series via residue evaluation, discrete Schrödinger eigenvalue relation, direct IBVP verification, and ODE uniqueness.
- `Papers/arxiv_2112_01631/SchrodingerBenchmark.lean` (§§6.1–6.2, §7): Dirichlet and Neumann linear Schrödinger benchmark initial profiles, corner and boundary-derivative compatibility, and closed-form evaluation of the constant-boundary time transforms in §7.
- `Papers/arxiv_2112_01631/SmallTime.lean` (§§8–9): Shifted-time forward advection split-step IBVP on $[t_0, t_0 + \tau]$, closed-form spectral moment integrals $I_m(n)$, small-time boundary Taylor coefficients $K_\ell(n)$, general $\mathcal{O}(\tau^{M+1})$ and third-order $\mathcal{O}(\tau^4)$ asymptotic approximations, and parity/sign analysis of the printed $K_\ell(n)$ formulas.

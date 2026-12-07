# Numerical Methods for the Hyperbolic Monge-Ampère Equation Based on the Method of Characteristics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Maikel W. M. C. Bertens, Ellen M. T. Vugts, Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, and Wilbert L. IJzerman**, *"Numerical Methods for the Hyperbolic Monge-Ampère Equation Based on the Method of Characteristics"*, `arXiv:2104.11659v1` (2021; *Partial Differential Equations and Applications*, 2022), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Numerical Methods for the Hyperbolic Monge-Ampère Equation Based on the Method of Characteristics*
- **Author(s)**: Maikel W. M. C. Bertens, Ellen M. T. Vugts, Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman
- **Copyright**: Copyright © 2021 Maikel W. M. C. Bertens, Ellen M. T. Vugts, Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.11659 (`arXiv:2104.11659v1`); DOI: https://doi.org/10.1007/s42985-022-00181-4; Partial Differential Equations and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every mathematical definition, characteristic strip derivation, coordinate-invariance identity, compatibility determinant, coupled ODE reduction, boundary-value reconstruction, numerical integration scheme, dynamic step-size bound, spline/quadrature error bound, and analytical test solution across Sections 1–5 and Appendices A–B of `arXiv:2104.11659v1` is formalized and proved under standard Lean axioms:

- **Sections 1 & 2.1 (`Defs.lean`)**: Bivariate partial derivatives, $2 \times 2$ Hessian determinant, Schwarz mixed-partial symmetry, general nonlinear second-order PDEs $F(x, y, u, p, q, r, s, t) = 0$ and the hyperbolic Monge–Ampère operator $r t - s^2 + f^2 = 0$, first-, second-, and third-order strip conditions, free vs characteristic vs integral strips, vertical-curve freeness, and the Strip Inclusion Theorem (`strip1_lies_on_integral_surface`).
- **Sections 2.2–2.4 (`Characteristics.lean`)**: Equivalence of the three derivations of the characteristic condition $F_r y_\xi^2 - F_s x_\xi y_\xi + F_t x_\xi^2 = 0$ — (i) the $3 \times 3$ Jacobian determinant and local $C^1$ existence/uniqueness of $(r, s, t)$ on free strips via the Banach-space Implicit Function Theorem (`exists_local_implicit_secondOrder_branch`), (ii) second-order chain rule under invertible coordinate transformations $(\xi, \eta)$ (`coordTransform_charCond_iff_charDet`), and (iii) rank-2 minor nonvanishing and augmented determinant compatibility $D^x_{134} = D^y_{134} = 0$ (`rank_charJacobianMatrix_eq_two`, `compatibility_detAug_eq_zero`) — together with characteristic quadratic roots, Vieta relations, $\kappa$-scaling, and general hyperbolic ODE relations.
- **Section 3, Section 3.1 & Appendix B (`MongeAmpereODE.lean`)**: Specialization to $u_{xx} u_{yy} - u_{xy}^2 + f(x, y)^2 = 0$ ($\Delta = 4 f^2 > 0$), characteristic slopes $a = (-s + f)/t$ and $b = (-s - f)/t$, exact cancellation of the undetermined parameter $\theta^\alpha$ in $b_\alpha$, rigorous verification of the coupled $6 + 6$ ODE systems $\frac{d\mathbf{v}^\alpha}{d\alpha} = \mathbf{g}^\alpha(\mathbf{v}^\alpha, a)$ and $\frac{d\mathbf{v}^\beta}{d\beta} = \mathbf{g}^\beta(\mathbf{v}^\beta, b)$ on $C^3$ integral surfaces (`hma_reduced_alpha_ode`, `hma_reduced_beta_ode`), boundary characteristic classification and algebraic reconstructions on rectangular domains (Cases 1, 2, and 3), and the complex-analytic solution generator $u = \mathrm{Re}(w(x + i y))$, $f = \|w''(x + i y)\|$ plus sign/imaginary-part variants (`holomorphic_re_solves_hma`, `holomorphic_variants_solve_hma`).
- **Section 4.5 & Appendix A (`SplinesAndQuadrature.lean`)**: Cox–de Boor B-spline recursion bridge, Schoenberg–Whitney collocation invertibility, uniform $\mathcal{O}(h^{p+1})$ collocation error bounds (orders 2, 3, and 5), clamped running-average knot generation (`clampedAvgKnots`), symplectic divergence reformulations $\nabla \cdot (p \mathbf{J} \nabla q) = -f^2$ and $\nabla \cdot (q \mathbf{J} \nabla p) = f^2$, rectangular Green/Stokes flux identities, $(M+1)$-point Gauss–Legendre quadrature with $\mathcal{O}((z_2 - z_1)^{2n+1})$ error (`gaussLegendre3_error_le`), and order-$r$ convergence of the area-normalized control-volume residuals $\epsilon_1, \epsilon_2$ (`normalizedCellResidual_le_of_flux_approx`).
- **Sections 4.1–4.4 & 5.1 (`NumericalSchemes.lean`, `ConvergenceRates.lean`, `OrderReduction.lean`)**: Equidistant $y$-grids and normalized grid-line error $E[\cdot]$, coupled Forward Euler, explicit 2-stage Modified Euler (`modifiedEulerTableau`), and 4-stage Classic Runge–Kutta (`hmaClassicRK4Alpha_eq_rk4Step`) characteristic integrators, Approach 1 family averaging vs Approach 2 combined-set B-spline interpolation, dynamic step-size control $(h_x)_i = \gamma h_y \min_j \{1, |1/a_{i,j}|, |1/b_{i,j}|\}$ with strict $h_x < h_y$ ($\gamma \in (0, 1)$) and adjacent-cell CFL enclosure, $\mathcal{O}(h_x^2)$ and $\mathcal{O}(h_x^3)$ Banach-space local truncation bounds, discrete Grönwall coupled global convergence of order $\min(q_{\mathrm{ODE}}, k_{\mathrm{spl}} - 1)$, the coupled grid-line ODE + clamped B-spline collocation operator (`coupledOdeSplineStep`) wired across all five pairings `(EE+2, ME+2, ME+3, ME+5, RK4+5)` (`coupled_convergence_rates_table` — a conditional Grönwall bound assuming step stability and RK4 local error, accompanied by the minimal constant-field identity-grid non-vacuity witness `coupled_convergence_rates_table_nonvacuous`) yielding global rates $(1, 1, 2, 2, 4)$, and an exact hyperbolic Monge–Ampère saddle witness $u(x, y) = y^2 - x^2$, $f \equiv 2$ proving zero ODE error for `hmaModifiedEulerStepAlpha` / `modifiedEulerStep` yet exact first-order global error $(1 - \gamma) h_y$ under order-2 linear B-spline collocation (`modifiedEuler_order2_spline_order_reduction`).
- **Sections 5.1–5.5 (`TestCases.lean`)**: Analytical verification of all five test cases — default $u = \cos(y)\cosh(x)$ on $[0, 1] \times [-0.5, 0.5]$, aggregated $u = e^x \cos(y)$ on $[0, 2] \times [-1/3, 2/3]$, two-edge initial strip $u = x^3 y^2 + 1$ on $[1, 2]^2$, spatially varying boundary conditions $u = 1 + e^{2y/x}$ on $[1, 2.5] \times [-2, -1.5]$ (all 6 boundary-table segments), and nonsmooth Southern boundary data $a(x, -0.5) = -e^{-3x/2}(x^2 + 1)$ ($C^0$ corner continuity, $C^1$ upper-left matching, and $C^1$ lower-left jump discontinuity).

Empirical finite-grid convergence plots, heatmaps, floating-point round-off plateau observations near $h_y \approx 10^{-3}$ in Section 5, and qualitative concluding/future-work remarks in Section 6 are numerical illustrations and prose commentary rather than additional theorem statements; their underlying analytical error rates, residual identities, and exact benchmark solutions are formalized in `NumericalSchemes.lean`, `ConvergenceRates.lean`, `OrderReduction.lean`, `SplinesAndQuadrature.lean`, and `TestCases.lean`. Four minor local formula/indexing discrepancies in `arXiv:2104.11659v1` are documented with machine-checked counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| File | Paper Sections | Highlights |
| :--- | :--- | :--- |
| `Papers/arxiv_2104_11659/Defs.lean` | §1, §2.1 | Partial derivatives, Hessian/MA determinant, strips, `strip1_lies_on_integral_surface` |
| `Papers/arxiv_2104_11659/Characteristics.lean` | §2.2–§2.4 | Local $C^1$ IFT branch existence, coordinate invariance, rank-2 minors, general characteristic ODEs |
| `Papers/arxiv_2104_11659/MongeAmpereODE.lean` | §3, §3.1, App. B | Coupled $6+6$ HMA ODEs, Cases 1–3 boundary reconstructions, holomorphic generator |
| `Papers/arxiv_2104_11659/SplinesAndQuadrature.lean` | §4.5, App. A | Clamped B-spline collocation & error bounds, `clampedAvgKnots`, Gauss–Legendre residuals |
| `Papers/arxiv_2104_11659/NumericalSchemes.lean` | §4.1–§4.4, §5.1 | EE / ME / RK4 schemes, Approaches 1 & 2, `adaptiveStepX`, local truncation & Grönwall bounds |
| `Papers/arxiv_2104_11659/ConvergenceRates.lean` | §5.1 | `coupledOdeSplineStep`, 5-regime `coupled_convergence_rates_table` |
| `Papers/arxiv_2104_11659/OrderReduction.lean` | §5.1.2 | Degree-1 collocation formula, HMA Modified Euler linear-spline order reduction |
| `Papers/arxiv_2104_11659/TestCases.lean` | §5.1–§5.5 | All 5 benchmark PDE pairs, boundary tables, initial strips, nonsmooth corner jump |
| `Papers/arxiv_2104_11659.lean` | All | Public umbrella module re-exporting all eight submodules |

## Formalization Notes

**Paper**: Maikel W. M. C. Bertens, Ellen M. T. Vugts, Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, and Wilbert L. IJzerman, *"Numerical Methods for the Hyperbolic Monge-Ampère Equation Based on the Method of Characteristics"*, `arXiv:2104.11659v1` (`https://arxiv.org/abs/2104.11659`), DOI `https://doi.org/10.1007/s42985-022-00181-4`.

While formalizing `arXiv:2104.11659v1` under standard Lean axioms, we recorded four minor local typographical/indexing discrepancies in displayed equations. None affects the mathematical validity of the characteristic reduction, numerical schemes, or downstream results; each is paired in `namespace Papers.arxiv_2104_11659` with a machine-checked counterexample to the literal printed formula, a joint non-vacuity witness, and the sharp repaired theorem.

---

### 1. Repeated `1 / a` Factor in the General `t_β` Evolution (`ms.tex:843`)

- **Location**: Section 2.4, Equation (40) (`ms.tex:843`, `arXiv:2104.11659v1`).
- **Literal statement**: Solving $a s_\beta + a b t_\beta + \frac{b}{\kappa^\beta} F^y = 0$ with $s_\beta = -\theta^\beta$ for $t_\beta$ is written on `ms.tex:843` as
  $$t_\beta = \frac{1}{a}\left(\theta^\beta - \frac{1}{a \kappa^\beta} F^y\right),$$
  whereas the symmetric $t_\alpha$ equation on the same line reads $t_\alpha = \frac{1}{b}\left(\theta^\alpha - \frac{1}{\kappa^\alpha} F^y\right)$.
- **Discrepancy and repair**: From Equation (29b) ($F_r y_\beta s_\beta + F_t x_\beta t_\beta + y_\beta F^y = 0$) with $x_\beta = F_r / \kappa^\beta$, $y_\beta = b F_r / \kappa^\beta$, $F_t / F_r = a b$, and $s_\beta = -\theta^\beta$, cancelling $b F_r / \kappa^\beta \neq 0$ yields $-\theta^\beta + a t_\beta + \frac{1}{\kappa^\beta} F^y = 0$, and dividing by $a \neq 0$ gives
  $$t_\beta = \frac{1}{a}\left(\theta^\beta - \frac{1}{\kappa^\beta} F^y\right),$$
  without the extra $\frac{1}{a}$ inside the parentheses. In Section 3 (`ms.tex:965–995`), the authors use this un-repeated expression when specializing to the hyperbolic Monge–Ampère equation.
- **Lean declarations** (`Characteristics.lean`):
  - Counterexample: `Papers.arxiv_2104_11659.counterexample_general_t_beta_literal`
  - Non-vacuity witness: `Papers.arxiv_2104_11659.general_t_beta_nonvacuous`
  - Sharp repair: `Papers.arxiv_2104_11659.general_t_beta_repaired`

---

### 2. Swapped Northern and Eastern Normal Subscripts in Section 5.3 (`ms.tex:2230–2231`)

- **Location**: Section 5.3 (unnumbered display at `ms.tex:2228–2232`, lines `2230–2231`, `arXiv:2104.11659v1`).
- **Literal statement**: For $u(x, y) = x^3 y^2 + 1$, $f(x, y) = 2\sqrt{6}\, x^2 y$ on $\Omega = [1, 2]^2$ (where $a(x, y) < 0$ and $b(x, y) < 0$), lines `2230–2231` write
  $$\mathbf{x}_\alpha(2, y) \cdot \hat{\mathbf{n}}_{\mathrm{N}} > 0, \quad \mathbf{x}_\beta(2, y) \cdot \hat{\mathbf{n}}_{\mathrm{N}} > 0, \qquad \mathbf{x}_\alpha(x, 2) \cdot \hat{\mathbf{n}}_{\mathrm{E}} < 0, \quad \mathbf{x}_\beta(x, 2) \cdot \hat{\mathbf{n}}_{\mathrm{E}} < 0.$$
- **Discrepancy and repair**: On $\Omega = [1, 2]^2$, $(2, y)$ lies on the Eastern boundary ($\hat{\mathbf{n}}_{\mathrm{E}} = (1, 0)$) and $(x, 2)$ lies on the Northern boundary ($\hat{\mathbf{n}}_{\mathrm{N}} = (0, 1)$). With the printed subscripts, $\mathbf{x}_{\alpha,\beta}(2, y) \cdot \hat{\mathbf{n}}_{\mathrm{N}} = a(2, y), b(2, y) < 0$ and $\mathbf{x}_{\alpha,\beta}(x, 2) \cdot \hat{\mathbf{n}}_{\mathrm{E}} = 1 > 0$. Restoring $\hat{\mathbf{n}}_{\mathrm{E}}$ at $(2, y)$ and $\hat{\mathbf{n}}_{\mathrm{N}}$ at $(x, 2)$ gives $\mathbf{x}_{\alpha,\beta}(2, y) \cdot \hat{\mathbf{n}}_{\mathrm{E}} = 1 > 0$ (Eastern leaving) and $\mathbf{x}_{\alpha,\beta}(x, 2) \cdot \hat{\mathbf{n}}_{\mathrm{N}} < 0$ (Northern entering), matching the prose conclusion immediately following on `ms.tex:2234–2243`.
- **Lean declarations** (`TestCases.lean`):
  - Counterexample: `Papers.arxiv_2104_11659.counterexample_twoEdge_swapped_NE_normals`
  - Non-vacuity witness: `Papers.arxiv_2104_11659.twoEdge_domain_nonvacuous`
  - Sharp repair: `Papers.arxiv_2104_11659.twoEdge_boundary_classification_repaired`

---

### 3. Corner Derivative Notation and Value in Section 5.5 (`ms.tex:2388, 2396`)

- **Location**: Section 5.5 (`ms.tex:2388` and `ms.tex:2396`, `arXiv:2104.11659v1`).
- **Literal statement**:
  1. Line `2388` states smoothness of the prescribed Northern boundary slope $b(x, 0.5)$ at $(0, 0.5)$ via $\left.\frac{d b(x, 0.5)}{dx}\right|_{x=0} = \left.\frac{d b(0, y)}{dy}\right|_{y = -0.5}$.
  2. Line `2396` states that for $a(x, -0.5) = -e^{-3x/2}(x^2 + 1)$, the derivative at $x = 0$ is $a_x(0, -0.5) \approx -0.878$.
- **Discrepancy and repair**:
  1. Along the Western initial strip $x = 0$, $b(0, y) \equiv 1$ (`ms.tex:2052`), so $\frac{d b(0, y)}{dy} = 0$, whereas $\left.\frac{d b(x, 0.5)}{dx}\right|_{x=0} = -\tan(0.5) \approx -0.5463 \neq 0$; the matching quantity at $(0, 0.5)$ is the interior $x$-derivative $b_x^{\mathrm{default}}(0, 0.5) = -\tan(0.5)$ induced by the initial strip.
  2. Differentiating $a(x, -0.5) = -e^{-3x/2}(x^2 + 1)$ with respect to $x$ at $x = 0$ gives $\frac{3}{2} = 1.5$ (note $-\cos(0.5) \approx -0.8776$). Because $1.5 \neq \tan(0.5) \approx 0.5463$, the $C^1$ jump discontinuity of $a$ at $(0, -0.5)$ holds as intended.
- **Lean declarations** (`TestCases.lean`):
  - Counterexample: `Papers.arxiv_2104_11659.counterexample_nonsmooth_eq53_and_deriv`
  - Non-vacuity witness: `Papers.arxiv_2104_11659.nonsmooth_corner_continuity`
  - Sharp repair: `Papers.arxiv_2104_11659.nonsmooth_corner_c1_matching_and_jump_repaired`

---

### 4. Order Symbol and Branch Index Shift in Clamped Knot Averaging (`ms.tex:3220–3225`)

- **Location**: Appendix A (clamped knot-averaging display, `ms.tex:3220–3225`, `arXiv:2104.11659v1`).
- **Literal statement**: For $m$ strictly increasing data sites $t_0 < \dots < t_{m-1}$, the displayed knot-averaging formula writes
  $$\xi_i = \begin{cases} t_0, & i = 0, \dots, n - 1, \\ \frac{1}{n - 1} \sum_{j=1}^{n-1} t_{i - n + j}, & i = n, \dots, m, \\ t_m, & i = m + 1, \dots, m + n - 1. \end{cases}$$
- **Discrepancy and repair**: Earlier in Appendix A (`ms.tex:3181`), $n$ denotes spline degree, whereas in the knot-averaging display (`ms.tex:3220–3225`) and the worked example on `ms.tex:3229` ($t = \{1, 2, 4, 5, 7, 10\}$, $m = 6$, $n = 3$), $n$ denotes spline *order* $k = p + 1$. Moreover, for $0$-indexed sites $t_0, \dots, t_{m-1}$ ($m + k$ knots $\xi_0, \dots, \xi_{m + k - 1}$), the middle branch applies to $i = k, \dots, m - 1$ and the right clamped branch equals $t_{m-1}$ for $i = m, \dots, m + k - 1$: at $i = m = 6$ in the worked example, the printed middle formula evaluates to $(t_4 + t_5)/2 = (7 + 10)/2 = 8.5 \neq 10$, whereas the repaired formula reproduces $\{1, 1, 1, 3, 4.5, 6, 10, 10, 10\}$ (`ms.tex:3229`) and satisfies clamped Schoenberg–Whitney collocation nonsingularity for all $1 \le p \le s$.
- **Lean declarations** (`SplinesAndQuadrature.lean`):
  - Counterexample: `Papers.arxiv_2104_11659.counterexample_aptknt_middle_at_m`
  - Non-vacuity / worked-example witness: `Papers.arxiv_2104_11659.clampedAvgKnots_paper_example`
  - Sharp repair: `Papers.arxiv_2104_11659.clampedAvgKnots`, `Papers.arxiv_2104_11659.det_finCollocationMatrix_clampedAvgKnots_pos`

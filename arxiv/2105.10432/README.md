# Some Methods for Solving Equations with an Operator Function and Applications for Problems with a Fractional Power of an Operator (`arXiv:2105.10432v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Petr N. Vabishchevich's preprint [*Some methods for solving equations with an operator function and applications for problems with a fractional power of an operator*](https://arxiv.org/abs/2105.10432) (`apprOper.tex`, `arXiv:2105.10432v1`).

## Formalization Notes

This document records statement discrepancies identified while formalizing Petr N. Vabishchevich, *Some methods for solving equations with an operator function and applications for problems with a fractional power of an operator* (`apprOper.tex`, `arXiv:2105.10432v1`, 2021-05-21). Each item below is backed by a compiling counterexample on the genuine non-scalar self-adjoint positive definite operator `ContinuousLinearMap.diagFinTwo 1 4` (with spectrum $\{1, 4\}$ and $\delta = 1 > 0$, satisfying all standing assumptions of the paper) in [`ErrataAndWitnesses.lean`](Papers/arxiv_2105_10432/ErrataAndWitnesses.lean), together with a sharp amended statement proved in Lean.

### Note

### 1. Substitution exponent and prefactor in ``–`` (Section 5.1, lines 664–701)

- **Source location**: `apprOper.tex`, Section 5.1, lines 664–701 (``, ``, ``, and the rectangle-quadrature coefficients on lines 697–699), `arXiv:2105.10432v1`.
- **Note**: Beginning from the Balakrishnan representation ``, the paper proposes the substitution $t \to t^{1+\alpha}$ (line 664) and writes
  $$A^{-\alpha} = \frac{\sin(\alpha\pi)}{\pi} \int_0^\infty (\theta^{\frac{1}{1+\alpha}} I + A)^{-1} \, d\theta, \qquad \bigl(t^{\frac{1}{1+\alpha}} I + A\bigr) \frac{dv}{dt} = \frac{\sin(\alpha\pi)}{\pi} \varphi$$
  together with the corresponding rectangle scheme ``. Under the change of variable $\theta = s^p$ in $\int_0^\infty \theta^{-\alpha} (\theta I + A)^{-1} d\theta$, removing the factor $\theta^{-\alpha}$ requires $p(1-\alpha) = 1$, i.e. $p = \frac{1}{1-\alpha}$ rather than $\frac{1}{1+\alpha}$, and produces the Jacobian factor $\frac{1}{1-\alpha}$. Because $\frac{1}{1+\alpha} < 1$ for every $0 < \alpha < 1$, the printed integrand $(\theta^{\frac{1}{1+\alpha}} I + A)^{-1}$ is not integrable on $(0, \infty)$, the solution of printed `` with $v(0) = 0$ diverges in norm as $t \to \infty$, and the uniform-grid rectangle scheme `` diverges as $m \to \infty$.
- **Lean counterexamples (`ErrataAndWitnesses.lean`)**:
  - `Papers.arxiv_2105_10432.counterexample_eq61_not_integrable` shows that for every $0 < \alpha < 1$ and $A = \mathrm{diagFinTwo}\ 1\ 4$, the printed integrand is not Bochner integrable on $(0, \infty)$.
  - `Papers.arxiv_2105_10432.counterexample_eq62_diverges` shows that for $\alpha = 1/2$ and $\varphi = (1, 0)$, the solution of printed `` with $v(0) = 0$ satisfies $\lVert v(t) \rVert \to \infty$ as $t \to \infty$ rather than converging to $A^{-1/2}\varphi$.
  - `Papers.arxiv_2105_10432.counterexample_eq63_diverges` shows that on the uniform grid $t_n = n$, the printed two-level scheme `` satisfies $\lVert v_m \rVert \to \infty$ as $m \to \infty$.
- **Amended statements (`CauchyMethods.lean`)**: Using $\theta \to \theta^{\frac{1}{1-\alpha}}$ and prefactor $\frac{\sin(\alpha\pi)}{(1-\alpha)\pi}$, `integrableOn_balakrishnan_desing`, `rpow_neg_eq_balakrishnan_desing`, `balakrishnanDesingCauchy_ode`, `eq_balakrishnanDesingCauchy_of_ode`, `tendsto_balakrishnanDesingCauchy`, and `balakrishnanDesing_midpoint_eq_rationalApproxOp` establish integrability, exact convergence to $A^{-\alpha}\varphi$, ODE uniqueness, and discrete equivalence to `rationalApproxOp`.

### 2. Missing factor $1/\alpha$ in `` (Section 5.2, line 772)

- **Source location**: `apprOper.tex`, Section 5.2, lines 770–773 (``), `arXiv:2105.10432v1`.
- **Note**: Differentiating ``,
  $$\frac{dv}{dt} = \frac{1}{\alpha \Gamma(\alpha)} \exp\bigl(-t^{\frac{1}{\alpha}} A\bigr) \varphi,$$
  with respect to $t > 0$ yields $\frac{d}{dt}(t^{1/\alpha}) = \frac{1}{\alpha} t^{(1-\alpha)/\alpha}$, so ``–`` satisfies
  $$\frac{d^2 v}{dt^2} + \frac{1}{\alpha} t^{\frac{1-\alpha}{\alpha}} A \frac{dv}{dt} = 0.$$
  Printed `` omits the factor $1/\alpha$ in front of $t^{\frac{1-\alpha}{\alpha}} A \frac{dv}{dt}$. With initial conditions ``, solutions of printed ``–`` converge to $\alpha^{-\alpha} A^{-\alpha}\varphi$ instead of $A^{-\alpha}\varphi$.
- **Lean counterexamples (`ErrataAndWitnesses.lean`)**:
  - `Papers.arxiv_2105_10432.counterexample_eq70_fails_on_eq68` shows that for $A = \mathrm{diagFinTwo}\ 1\ 4$, $\alpha = 1/2$, and $\varphi = (1, 0)$, the integral `` violates printed `` at $t = 1$, while restoring $\alpha^{-1} = 2$ gives $0$.
  - `Papers.arxiv_2105_10432.counterexample_eq70_wrong_limit` exhibits an explicit smooth solution $v_{\mathrm{bad}}$ of printed ``–`` converging to $\sqrt{2}\, A^{-1/2}\varphi \ne A^{-1/2}\varphi$.
- **Amended statements (`CauchyMethods.lean`)**: `hasDerivAt_deriv_semigroupPowerCauchy`, `semigroupPowerCauchy_second_order_ode`, and `eq_semigroupPowerCauchy_of_ode` establish existence and uniqueness for the repaired second-order ODE with $\alpha^{-1}$ restored, matching `tendsto_semigroupPowerCauchy`.

### 3. Sign discrepancy in EP coefficient positivity condition `` (Section 3.3, lines 394–396 vs. Section 4.3, lines 630–635)

- **Source location**: `apprOper.tex`, Section 3.3, lines 392–397 (``), compared with Section 4.3, lines 628–637, `arXiv:2105.10432v1`.
- **Note**: For $A \ge \delta I$ ($\delta > 0$), Section 3.3 states the coefficient conditions `` as $a_i - \delta b_i \ge 0$ and $c_i - \delta d_i > 0$ and deduces $a_i I + b_i A \ge 0$ and $c_i I + d_i A > 0$ (lines 413–416). In Section 4.3 (lines 630–635), the quadrature coefficients for $\log(A^\alpha)$ are $a_i = -\alpha w_i \delta < 0$, $b_i = \alpha w_i > 0$, $c_i = \delta(1 - \theta_i)$, $d_i = \theta_i$. For these coefficients, $a_i - \delta b_i = -2\alpha w_i \delta < 0$, and $c_i - \delta d_i = \delta(1 - 2\theta_i) \le 0$ whenever $\theta_i \ge 1/2$, violating printed `` even though $a_i I + b_i A = \alpha w_i (A - \delta I) \ge 0$ and $c_i I + d_i A = \delta(1 - \theta_i)I + \theta_i A > 0$ both hold. Conversely, without $b_i \ge 0, d_i \ge 0$, signed coefficients satisfying $a_i - \delta b_i \ge 0$ and $c_i - \delta d_i > 0$ need not make $a_i I + b_i A \ge 0$ or $c_i I + d_i A > 0$.
- **Lean counterexamples (`ErrataAndWitnesses.lean`)**:
  - `Papers.arxiv_2105_10432.counterexample_eq35_quadrature_violates_printed` verifies on $A = \mathrm{diagFinTwo}\ 1\ 4$ ($\delta = 1$) at the Section 4.3 midpoint rule ($\alpha = 1/2$, $w = 1$, $\theta = 1/2$) that printed `` fails while $a_i I + b_i A \ge 0$ and $c_i I + d_i A > 0$ hold.
  - `Papers.arxiv_2105_10432.counterexample_eq35_printed_allows_nonpositive` verifies on $A = \mathrm{diagFinTwo}\ 1\ 4$ ($\delta = 1$) with $(a, b, c, d) = (2, -1, 0, -1)$ that printed `` holds while neither operator positivity bound holds.
- **Amended statements (`ExponentialProducts.lean`)**: `smul_one_add_smul_nonneg_of_bounds`, `isStrictlyPositive_smul_one_add_smul_of_bounds`, `add_mul_nonneg_and_pos_of_sub_bounds`, and `ep_positivity_and_norm_approx_sub_exact_le` prove that the sharp condition $b_i \ge 0, d_i \ge 0, a_i + \delta b_i \ge 0, c_i + \delta d_i > 0$ implies $a_i I + b_i A \ge 0$ and $c_i I + d_i A > 0$ under $A \ge \delta I$.

### 4. Variable typo $\theta$ vs. $t$ in `` (Section 5.3, line 791)

- **Source location**: `apprOper.tex`, Section 5.3, lines 789–792 (``), `arXiv:2105.10432v1`.
- **Note**: Differentiating `` with respect to $t$ yields the differential equation
  $$\bigl(t (A - \delta I) + \delta I\bigr) \frac{dv}{dt} + \alpha (A - \delta I) v = 0,$$
  whereas printed `` retains the dummy integration variable $\theta$ in place of $t$ in the leading coefficient $\bigl(\theta(A - \delta I) + \delta I\bigr) \frac{dv}{dt}$.
- **Lean counterexample (`ErrataAndWitnesses.lean`)**: `Papers.arxiv_2105_10432.counterexample_eq73_theta_vs_t` evaluates `` on $A = \mathrm{diagFinTwo}\ 1\ 4$ with $\delta = 1$, $\alpha = 1/2$, $\varphi = (0, 1)$, and $t = 1/2$, proving that the printed residual vanishes if and only if $\theta = t$ (and in particular is nonzero at $\theta = 0$).
- **Amended statements (`CauchyMethods.lean`)**: `epCauchy_ode` and `eq_epCauchy_of_ode` formalize the equation with $t(A - \delta I) + \delta I$ and establish existence, uniqueness on $[0, 1]$, and exact evaluation $v(1) = A^{-\alpha}\varphi$.

### Formalization and Editorial Notes

The following routine conventions and minor typographical cross-references in `apprOper.tex` (`arXiv:2105.10432v1`) are handled directly in the formalization without affecting mathematical validity:

- Standing assumptions made explicit in Lean types and hypotheses: `[Nontrivial H]` wherever extreme eigenvalues or `spectralMin` are formed, `[NeZero m]` for nonempty index sums and $T = \max_{1 \le i \le m} b_i$, and continuity up to $t = 0$ (`ContinuousOn`) for uniqueness of initial-value problems posed on $(0, T]$ or $(0, \infty)$.
- Minor editorial typos in prose/displays: line 106 prints $\|u\|_D = (u, v)_D^{1/2}$ instead of $(u, u)_D^{1/2}$; line 267 prints an extra closing parenthesis in $(b_i (g_2 I + g_3 A)) + (I + g_1 A)) w_i$; line 587 writes $\eta = 0$ and large $\eta$ where the integration variable in `` is $\theta$; line 599 cites `(28)` where the direct ES form `(25)` matches the displayed coefficients; and lines 752 and 755 cite `` where the semigroup representation `` is intended.

## Source & Attribution

- **Title**: Some methods for solving equations with an operator function and applications for problems with a fractional power of an operator
- **Author**: Petr N. Vabishchevich (Nuclear Safety Institute, Russian Academy of Sciences; North-Eastern Federal University)
- **Copyright**: Copyright © 2021 Petr N. Vabishchevich (retained by the author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2105.10432](https://arxiv.org/abs/2105.10432) (`arXiv:2105.10432v1`, 2021-05-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Both the original preprint and this adapted formalization are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2105_10432.lean` and `Papers/arxiv_2105_10432/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated into Lean 4, with routine formalization hypotheses made explicit and four source statement discrepancies repaired as documented in [Formalization Notes](#formalization-notes). No endorsement by or affiliation with the original author or institutions is implied.

## Scope & Coverage

- **Namespace & verification**: All formalized declarations reside in `namespace Papers.arxiv_2105_10432`, proved with zero `sorry`s and no additional axioms.
- **Coverage**: All mathematical definitions, spectral estimates, approximation theorems (``–``), integral representations (``–``), and auxiliary Cauchy problem characterizations (``–``) in Sections 2–5 of `apprOper.tex` (`arXiv:2105.10432v1`) are formalized. Sections 1 and 6 consist of introductory and concluding prose, and references to space-time FEM experiments or higher-order schemes in Sections 3.2 and 5.3 are bibliographic remarks rather than formal theorems. Four statement discrepancies (``–``, ``, ``, ``) are amended in the formalization and paired with compiling counterexamples on `ContinuousLinearMap.diagFinTwo 1 4`; see [Formalization Notes](#formalization-notes).

## Source-to-Module Map

| Source section (`apprOper.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Section 2 (``) & spectral calculus | [`Defs.lean`](Papers/arxiv_2105_10432/Defs.lean) | Weighted inner products `weightedInner` and norms `weightedNorm`, extreme eigenvalues `minEigenvalue` / `maxEigenvalue`, rank-one spectral decomposition, integral commutation, derivatives, exponentials, resolvents |
| Section 2 (``–``) & Section 3.0 (``–``) | [`GeneralEstimates.lean`](Papers/arxiv_2105_10432/GeneralEstimates.lean) | Spectral minimum `spectralMin`, linear auxiliary solvability, exact solution characterization, a priori energy and Hilbert-norm bounds (``–``), fractional-power specialization, general absolute/relative error estimates |
| Sections 3.1–3.2 (``–``, Theorems ``, ``) | [`RationalAndExpSums.lean`](Papers/arxiv_2105_10432/RationalAndExpSums.lean) | Rational approximations `rationalApproxOp`, auxiliary operator `rationalAuxOp`, exponential-sum approximations `expSumOp`, Cauchy problem existence/uniqueness, shifted Cauchy representation, intermediate perturbation bound `norm_approx_expSum_sub_expSumOp_le_expSumFun`, total error theorems `norm_approx_rational_sub_sol_le` and `norm_approx_expSum_sub_sol_le` |
| Section 3.3 (``–``, Theorem ``) | [`ExponentialProducts.lean`](Papers/arxiv_2105_10432/ExponentialProducts.lean) | Exponential-product (EP) log and operator approximations `epLogApproxOp` / `epApproxOp`, sharp `` positivity bounds, sequential and piecewise-constant Cauchy problems (`epSeqSolution`, `epPiecewiseSolution`), relative error bounds, Theorem `` (`norm_approx_ep_sub_sol_le`, `ep_positivity_and_norm_approx_sub_exact_le`) |
| Section 4 (``–``) | [`IntegralRepresentations.lean`](Papers/arxiv_2105_10432/IntegralRepresentations.lean) | Balakrishnan representation ``, rational quadrature ``, exponential, Cayley, and smooth bounded-interval `` substitutions, semigroup and shifted semigroup representations ``–``, logarithm representation ``–``, and EP quadrature identifications |
| Section 5 (``–``) | [`CauchyMethods.lean`](Papers/arxiv_2105_10432/CauchyMethods.lean) | Variable-upper-limit Balakrishnan, desingularized (repaired ``–``), and smooth bounded-interval Cauchy problems; semigroup, shifted semigroup, partial discretization, and second-order power-time Cauchy problems (repaired ``); and EP Cauchy problem (repaired ``–``) |
| Non-vacuity & `## Formalization Notes` counterexamples | [`ErrataAndWitnesses.lean`](Papers/arxiv_2105_10432/ErrataAndWitnesses.lean) | Spectral helpers on `diagFinTwo 1 4`, joint non-vacuity witnesses for Theorems ``–``, and counterexamples on `diagFinTwo 1 4` for the four source discrepancies |

Umbrella import: [`../arxiv-2105.10432.lean`](Papers/arxiv_2105_10432/).

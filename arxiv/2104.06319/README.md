# Integrable Modulation, Curl Forces, and Parametric Kapitza Equation with Trapping and Escaping

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Partha Guha, Sudip Garai
- **Title**: *Integrable modulation, curl forces and parametric Kapitza equation with trapping and escaping*
- **Source**: `arXiv:2104.06319v1` (https://arxiv.org/abs/2104.06319)

All definitions, propositions, theorems, and counterexamples are proved inside
`namespace Papers.arxiv_2104_06319` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Figures 1–3 (`fig1.eps`–`fig8.eps` in Section 4) are illustrative numerical trajectory and
phase-space plots ($x$ vs. $t$, $\dot{x}$ vs. $x$, $y$ vs. $t$, and $\dot{y}$ vs. $y$) for the
modulated Mathieu and Mathieu–Kapitza ODEs, and Section 5 (*Outlook*) is a concluding discussion
without additional theorem obligations.

This section records source statement discrepancies and routine typographic clarifications
identified while formalizing Partha Guha and Sudip Garai, *"Integrable modulation, curl forces and
parametric Kapitza equation with trapping and escaping"*, `arXiv:2104.06319v1`
(`parametric_curl_force_v9.tex`).

### 1. Inline Factor of $1/2$ in the Modulated Nonlinear Hamiltonian (Section 2, line 226)

- **Source location**: `parametric_curl_force_v9.tex`,
  Section 2, Eq. (2.7) and inline formula below Eq. (2.7), lines 223–228
  (`arXiv:2104.06319v1`).
- **Source statement**: The inline formula writes
  $H = \frac{1}{2}\omega(t)\bigl(p^2 + U(x)\bigr)$, whereas Eq. (2.7) writes
  $\dot{x} = \frac{\partial H}{\partial p} = \omega(t)p$ and
  $\dot{p} = -\frac{\partial H}{\partial x} = -\omega(t)\frac{\partial U}{\partial x}$, and the
  first integral Eq. (2.8) is $I = \frac{1}{2}(\dot{x}/\omega(t))^2 + U(x)$.
- **Mathematical analysis**: Differentiating the printed inline Hamiltonian with respect to $x$
  yields $-\frac{\partial H}{\partial x} = -\frac{1}{2}\omega(t)U'(x)$, which disagrees with
  Eq. (2.7) whenever $\omega(t) \neq 0$ and $U'(x) = F(x) \neq 0$. The consistent Hamiltonian is
  $H = \omega(t)\bigl(\frac{1}{2}p^2 + U(x)\bigr)$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2104_06319/IntegrableModulation.lean`):
  - Counterexample:
    `Papers.arxiv_2104_06319.neg_deriv_paperInlineModulatedHamiltonian_x_eq_iff` proves that
    $-\partial_x H_{\mathrm{inline}} = -\omega(t)F(x)$ holds if and only if $F(x) = 0$ (when
    $\omega(t) \neq 0$).
  - Amended statements:
    `Papers.arxiv_2104_06319.modulatedNonlinearHamiltonian` and
    `Papers.arxiv_2104_06319.isModulatedNonlinearSolution_of_hamiltonEquations`.

### 2. Missing Derivative and $\dot{\omega}$ Factor in the Adaptive Hopf Limit-Cycle ODE (Section 2, Eq. (2.11))

- **Source location**: `parametric_curl_force_v9.tex`,
  Section 2, Eqs. (2.10)–(2.11), lines 259–268 (`arXiv:2104.06319v1`).
- **Source statement**: On the limit cycle $x^2 + y^2 = \mu$, Eq. (2.11) writes
  $$\frac{\dot{x}}{\omega} + \omega x = -\frac{\epsilon F(t)}{\omega^2} + \frac{\epsilon \dot{F}(t)}{\omega}.$$
- **Mathematical analysis**: On $x^2 + y^2 = \mu$, Eq. (2.10) reduces to
  $\dot{x}/\omega = -y + \epsilon F(t)/\omega$ and $\dot{y} = \omega x$. Differentiating
  $\dot{x}/\omega$ with respect to $t$ yields
  $$\frac{d}{dt}\left(\frac{\dot{x}}{\omega}\right) + \omega x = -\frac{\epsilon F(t)\dot{\omega}}{\omega^2} + \frac{\epsilon \dot{F}(t)}{\omega}.$$
  Eq. (2.11) omits both the outer $\frac{d}{dt}$ on the left-hand side and the factor
  $\dot{\omega}$ on the right-hand side.
- **Lean counterexample & amended statements** (`Papers/arxiv_2104_06319/IntegrableModulation.lean`):
  - Counterexample: `Papers.arxiv_2104_06319.hopf_limitCycle_eq_2_11_counterexample` exhibits a
    smooth limit-cycle trajectory ($x(s) = \sin s$, $y(s) = \cos s$, $\omega(s) = 1 - 2s$,
    $F(s) = (2 - 2s)\cos s$, $\mu = \epsilon = 1$) satisfying all three adaptive Hopf equations
    (2.10) at $t = 0$ for which both the literal left-hand side $\dot{x}/\omega + \omega x = 1$ and
    the differentiated left-hand side $\frac{d}{dt}(\dot{x}/\omega) + \omega x = 2$ disagree with
    the printed right-hand side $-\epsilon F/\omega^2 + \epsilon \dot{F}/\omega = -4$.
  - Amended statement: `Papers.arxiv_2104_06319.hopf_limitCycle_forced_modulated_ode`.

### 3. Parameter Swap $a \leftrightarrow b$ in the Constant-Coefficient Kapitza Saddle Lagrangian (Section 3, Eqs. (3.1)–(3.3))

- **Source location**: `parametric_curl_force_v9.tex`,
  Section 3, Eqs. (3.1)–(3.3), lines 343–364 (`arXiv:2104.06319v1`).
- **Source statement**: Eq. (3.1) states
  $\ddot{x} + ay + bx = 0$, $\ddot{y} - ax + by = 0$, and lines 359–362 claim that the Lagrangian
  $L = \frac{1}{2}(\dot{x}^2 - \dot{y}^2) - \frac{1}{2}a(x^2 - y^2) - bxy$ yields Eq. (3.1).
- **Mathematical analysis**: The Euler–Lagrange equations of Eq. (3.2) are
  $\ddot{x} + by + ax = 0$ and $\ddot{y} - bx + ay = 0$, with the parameters $a$ and $b$ interchanged
  relative to Eq. (3.1); the two systems agree only when $a = b$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2104_06319/ParametricKapitza.lean`):
  - Counterexample:
    `Papers.arxiv_2104_06319.kapitzaSaddleLagrangian_eulerLagrange_ne_eq_3_1_counterexample`
    verifies at $a = 1, b = 0$ that $x(s) = 1 - \frac{1}{2}s^2$, $y(s) = 0$ satisfies the
    Euler–Lagrange equations of Eq. (3.2) at $t = 0$ while violating Eq. (3.1).
  - Amended statement:
    `Papers.arxiv_2104_06319.kapitzaSaddleLagrangian_eulerLagrange_iff`.

### 4. Sign of $-\partial\mathcal{H}/\partial y$ in Proposition 3.4, Eq. (3.17)

- **Source location**: `parametric_curl_force_v9.tex`,
  Section 3.2, Proposition 3.4, Eq. (3.17), lines 493–505 (`arXiv:2104.06319v1`).
- **Source statement**: For the modulated Kapitza Hamiltonian
  $\mathcal{H} = \omega(t)\bigl(\frac{1}{2}(p_x^2 - p_y^2) + \frac{1}{2}(x^2 - y^2) + xy\bigr)$,
  Eq. (3.17) writes $\dot{p}_y = -\frac{\partial\mathcal{H}}{\partial y} = -\omega(t)(y - x)$.
- **Mathematical analysis**: Since $\frac{\partial\mathcal{H}}{\partial y} = \omega(t)(x - y)$,
  the canonical equation is $-\frac{\partial\mathcal{H}}{\partial y} = \omega(t)(y - x)$, which
  under $p_y = -\dot{y}/\omega(t)$ recovers
  $\frac{d}{dt}(\dot{y}/\omega(t)) + \omega(t)y - \omega(t)x = 0$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2104_06319/ParametricKapitza.lean`):
  - Counterexample:
    `Papers.arxiv_2104_06319.neg_deriv_parametricKapitzaHamiltonian_y_ne_paper_rhs`.
  - Amended statements:
    `Papers.arxiv_2104_06319.neg_deriv_parametricKapitzaHamiltonian_y` and
    `Papers.arxiv_2104_06319.prop_3_4_hamilton_iff_isParametricKapitzaSolution`.

### 5. Sign of the Kinetic Term in the Monkey-Saddle Second Modulated Integral, Eq. (3.19)

- **Source location**: `parametric_curl_force_v9.tex`,
  Section 3.2, Eq. (3.19), lines 535–540 (`arXiv:2104.06319v1`).
- **Source statement**: Eq. (3.19) writes
  $\mathcal{H}_2 = \omega(t)\bigl(p_x p_y + (x^2 y - \frac{1}{3}y^3) - (\frac{1}{3}x^3 - xy^2)\bigr)$.
- **Mathematical analysis**: Under the Legendre map $p_x = \dot{x}/\omega(t)$,
  $p_y = -\dot{y}/\omega(t)$ of Eq. (3.13), the velocity product
  $(\dot{x}/\omega(t))(\dot{y}/\omega(t))$ in Eq. (3.12) pulls back to $-p_x p_y$. With $+p_x p_y$,
  Eq. (3.19) neither pulls back to $I_2$ nor Poisson-commutes with $\mathcal{H}_{\mathrm{MS}}$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2104_06319/ParametricKapitza.lean`):
  - Counterexample:
    `Papers.arxiv_2104_06319.paperMonkeySaddlePhaseIntegral2_counterexample`.
  - Amended statements:
    `Papers.arxiv_2104_06319.monkeySaddlePhaseIntegral2_pullback`,
    `Papers.arxiv_2104_06319.canonicalPoissonBracket2D_monkeySaddlePhaseIntegrals`, and
    `Papers.arxiv_2104_06319.canonicalPoissonBracket2D_monkeySaddleModulatedHamiltonians`.

### 6. Purely Imaginary vs. Real Characteristic Exponent $\mu$ in Floquet Stability (Section 4, line 561)

- **Source location**: `parametric_curl_force_v9.tex`,
  Section 4, lines 559–563 (`arXiv:2104.06319v1`).
- **Source statement**: After writing $X_1(t) = e^{i\mu t}p(t)$ and $\mu = k + il$, line 561 states
  that "for purely imaginary values of $\mu$ one obtains real, bounded, oscillatory solutions for
  $x(t)$."
- **Mathematical analysis**: For $\mu = k + il$, $\|X_1(t)\| = e^{-lt}\|p(t)\|$ and
  $\|X_2(t)\| = e^{lt}\|p(-t)\|$. Bounded oscillatory modes occur for **real** $\mu$ ($l = 0$),
  whereas purely imaginary $\mu = il$ ($l \neq 0$) produces exponentially unbounded modes.
- **Lean counterexample & amended statements** (`Papers/arxiv_2104_06319/MathieuModulation.lean`):
  - Counterexample: `Papers.arxiv_2104_06319.floquetMode1_purely_imaginary_unbounded`.
  - Amended statements: `Papers.arxiv_2104_06319.norm_floquetMode1_complex_char`,
    `Papers.arxiv_2104_06319.norm_floquetMode2_complex_char`,
    `Papers.arxiv_2104_06319.norm_floquetMode1_real_char`, and
    `Papers.arxiv_2104_06319.norm_floquetMode2_real_char`.

### 7. Mixed Modulation Exponents in the Damped Nonlinear Mathieu System (Section 4.1, Eqs. (4.9) & (4.11))

- **Source location**: `parametric_curl_force_v9.tex`,
  Section 4.1, Eq. (4.9) and Eq. (4.11), lines 650–670
  (`arXiv:2104.06319v1`).
- **Source statement**: Eq. (4.9) writes
  $\ddot{x} + \frac{2q\sin 2t}{a + 2q\cos 2t}\dot{x} + (a + 2q\cos 2t)^2(x + \alpha_1 x^2 + \alpha_2 x^3) = 0$,
  sets $\omega(t) = a + 2q\cos 2t$ at line 657, and then states first integral Eq. (4.11) with
  $\omega(t) = \sqrt{a + 2q\cos 2t}$ at line 669.
- **Mathematical analysis**: The damping coefficient $\frac{2q\sin 2t}{a + 2q\cos 2t}$ corresponds to
  $\omega_2(t) = \sqrt{a + 2q\cos 2t}$ (which requires restoring prefactor $a + 2q\cos 2t$), while
  the restoring prefactor $(a + 2q\cos 2t)^2$ corresponds to $\omega_1(t) = a + 2q\cos 2t$ (which
  requires damping coefficient $\frac{4q\sin 2t}{a + 2q\cos 2t}$). Consequently, Eq. (4.11) is not
  conserved along solutions of literal Eq. (4.9) for either $\omega_1$ or $\omega_2$ when $q \neq 0$.
- **Lean counterexample & amended statements** (`Papers/arxiv_2104_06319/MathieuModulation.lean`):
  - Counterexample:
    `Papers.arxiv_2104_06319.paperDampedNonlinearMathieu_eq_4_9_counterexample` proves for $a = 2$,
    $q = 1/2$ ($2|q| < a$), $\alpha_1 = \alpha_2 = 0$, $t = \pi/4$ that a smooth solution of literal
    Eq. (4.9) has nonzero time derivative for Eq. (4.11) under both $\omega_1$ and $\omega_2$.
  - Amended statements:
    `Papers.arxiv_2104_06319.deriv_nonlinearMathieuFirstIntegral_modulation1_of_solution` (for
    `dampedNonlinearMathieuResidual1` and $\omega_1$) and
    `Papers.arxiv_2104_06319.deriv_nonlinearMathieuFirstIntegral_modulation2_of_solution` (for
    `dampedNonlinearMathieuResidual2` and $\omega_2$).

### 8. Modulation Mismatch and Mixed Exponents in the Mathieu–Kapitza Systems (Section 4.2, Eqs. (4.12)–(4.17))

- **Source location**: `parametric_curl_force_v9.tex`,
  Section 4.2, Eqs. (4.12)–(4.15) (lines 712–735) and
  Eqs. (4.16)–(4.17) (lines 738–746) (`arXiv:2104.06319v1`).
- **Source statement**:
  1. Eqs. (4.12)–(4.13) use the $\omega_1(t) = a + 2q\cos 2t$ coefficients (damping
     $\frac{4q\sin 2t}{a + 2q\cos 2t}$, restoring prefactor $(a + 2q\cos 2t)^2$, after fixing the
     printed $\dot{x}$ typo to $\dot{y}$ in Eq. (4.13)), whereas Eqs. (4.14)–(4.15) give first
     integrals $\mathcal{I}_1, \mathcal{I}_2$ with first-power denominator $a + 2q\cos 2t$
     (matching $\omega_2(t) = \sqrt{a + 2q\cos 2t}$).
  2. Eqs. (4.16)–(4.17) (after fixing the printed $\ddot{x}, \dot{x}$ typos to $\ddot{y}, \dot{y}$
     in Eq. (4.17)) mix the $\frac{2q\sin 2t}{a + 2q\cos 2t}$ damping of $\omega_2$ with the
     $(a + 2q\cos 2t)^2$ restoring prefactor of $\omega_1$.
- **Mathematical analysis**: When $q \neq 0$, Eqs. (4.12)–(4.13) conserve the squared-denominator
  integrals (`mathieuKapitzaSqIntegral1/2`) rather than Eqs. (4.14)–(4.15), while the literal mixed
  nonlinear Eqs. (4.16)–(4.17) conserve neither the unsquared nor the squared monkey-saddle
  integrals.
- **Lean counterexamples & amended statements** (`Papers/arxiv_2104_06319/MathieuKapitza.lean`):
  - Counterexamples:
    `Papers.arxiv_2104_06319.paperLinearMathieuKapitza_eq_4_12_4_15_counterexample` and
    `Papers.arxiv_2104_06319.paperNonlinearMathieuKapitza_eq_4_16_4_17_counterexample`.
  - Amended statements (all eight consistent ODE–integral pairs for both $\omega_1$ and $\omega_2$):
    `Papers.arxiv_2104_06319.deriv_mathieuKapitzaIntegral1_of_solution`,
    `Papers.arxiv_2104_06319.deriv_mathieuKapitzaIntegral2_of_solution`,
    `Papers.arxiv_2104_06319.deriv_mathieuKapitzaSqIntegral1_of_solution`,
    `Papers.arxiv_2104_06319.deriv_mathieuKapitzaSqIntegral2_of_solution`,
    `Papers.arxiv_2104_06319.deriv_mathieuKapitzaNonlinearIntegral1_of_solution`,
    `Papers.arxiv_2104_06319.deriv_mathieuKapitzaNonlinearIntegral2_of_solution`,
    `Papers.arxiv_2104_06319.deriv_mathieuKapitzaNonlinearSqIntegral1_of_solution`, and
    `Papers.arxiv_2104_06319.deriv_mathieuKapitzaNonlinearSqIntegral2_of_solution`.

### 9. Routine Printing Typos Clarified in Formalization (`arXiv:2104.06319v1`)

- Section 2.1, line 293: the transformed metric line element prints $\frac{my^2}{\omega^2}\tilde{q}^2$
  instead of $m y^2 d\tilde{q}^2$ (fixed by direct expansion of Eq. (2.18),
  `eisenhartLineElement_transformed`), and line 334 prints $dt^2$ instead of $dt$ in the 1-form
  $\Lambda$ (`eisenhartBigLambdaForm`).
- Section 3.1, line 377: constant $\omega$ reduces Eq. (3.4) to Eq. (3.1) with $a = b = \omega^2$
  rather than $a = b = \omega$ (`isParametricKapitzaSolution_const_iff`).
- Section 3.1, line 435: prose writes $g_2(x, y) = x^3 - \frac{1}{3}xy^2$ whereas Proposition 3.3
  Eq. (3.11) correctly uses $\frac{1}{3}x^3 - xy^2$ (`monkeySaddlePotential`).
- Coupled second-component derivative labels: printed $\ddot{x}$ / $\dot{x}$ denote $\ddot{y}$ /
  $\dot{y}$ in Eq. (3.9) (line 439), Eq. (4.13) (line 720), and Eq. (4.17) (line 744).

## Source & Attribution

- **Title**: *Integrable modulation, curl forces and parametric Kapitza equation with trapping and escaping*
- **Author(s)**: Partha Guha, Sudip Garai
- **Copyright**: Copyright © 2021 Partha Guha, Sudip Garai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.06319 (`arXiv:2104.06319v1`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2104_06319/IntegrableModulation.lean`: Formalizes Sections 1 and 2
  (`parametric_curl_force_v9.tex:86-269`):
  - Planar curl forces (`planarCurl`, `IsCurlForce`), vanishing phase-space divergence of the
    Newtonian flow (`phaseSpaceDiv_curlPhaseVectorField`), non-existence of a $C^2$ scalar
    potential on an open planar domain (`not_exists_potential_of_isCurlForce`,
    `not_exists_neg_potential_of_isCurlForce`), and a rotational witness
    (`isCurlForce_rotational_witness`).
  - Veselov's modulated Euler rigid-body Lax pair $L(t) = M(t) + \lambda J_0(t)^2$,
    $P(t) = \Omega(t) + \lambda J(t)$ (Eq. (1.3)) and conservation of the spectral trace
    invariants $\mathrm{Tr}(L(t))$ and $\mathrm{Tr}(L(t)^2)$ (`hasDerivAt_trace_veselovLaxL`,
    `hasDerivAt_trace_sq_veselovLaxL`).
  - Standard harmonic oscillator and Bartuccelli–Gentile integrable modulated linear oscillator
    $\frac{d}{dt}(\dot{x}/\omega(t)) + \omega(t)x = 0$ (Eqs. (2.1)–(2.5)), Sundman-time solution
    $x(t) = A\cos(\Phi(t) + \varphi)$ with $\dot{\Phi}(t) = \omega(t)$
    (`modulatedOscillatorSolution_isSolution`), and conservation of
    $E = \frac{1}{2}((\dot{x}/\omega(t))^2 + x^2)$ (`deriv_modulatedLinearFirstIntegral`).
  - Nonlinear integrable modulated oscillator $\frac{d}{dt}(\dot{x}/\omega(t)) + \omega(t)F(x) = 0$
    (Eqs. (2.6)–(2.9)), canonical Hamiltonian system for
    $H = \omega(t)(\frac{1}{2}p^2 + U(x))$ (`isModulatedNonlinearSolution_of_hamiltonEquations`,
    with inline factor-of-$1/2$ discrepancy characterized by
    `neg_deriv_paperInlineModulatedHamiltonian_x_eq_iff`), conservation of the first integral
    $I = \frac{1}{2}(\dot{x}/\omega(t))^2 + U(x)$ (`deriv_modulatedNonlinearFirstIntegral`), and
    level-surface velocity quadrature (`deriv_sq_of_modulatedNonlinearFirstIntegral_eq`,
    `abs_deriv_of_modulatedNonlinearFirstIntegral_eq`).
  - Adaptive frequency Hopf oscillator limit-cycle reduction (Eqs. (2.10)–(2.11),
    `hopfDx_on_limitCycle`, `hopfDy_on_limitCycle`, `hopf_limitCycle_forced_modulated_ode`, and
    the Eq. (2.11) discrepancy counterexample `hopf_limitCycle_eq_2_11_counterexample`).
- `Papers/arxiv_2104_06319/EisenhartDuval.lean`: Formalizes Section 2.1
  (`parametric_curl_force_v9.tex:270-339`):
  - Time-dependent oscillator Hamiltonian and null Eisenhart–Duval lift on extended phase space
    (`timeDepOscillatorHamiltonian`, `extendedPhaseHamiltonian`, `extendedPhaseHamiltonian_pv_one`),
    together with the $3 \times 3$ covariant and contravariant Lorentzian metric matrices
    (`eisenhartCovariantMetric`, `eisenhartContravariantMetric`,
    `eisenhartCovariantMetric_mul_contravariant`, `det_eisenhartCovariantMetric`).
  - Coordinate scaling $q = \tilde{q} y(t)$, transformed line element decomposition
    (`eisenhartLineElement_transformed`), differential 1-form $\lambda$ (`eisenhartLambdaForm`),
    Proposition 2.1 characterizing closedness $d\lambda = 0$ via the Sturm–Liouville equation
    $\frac{d}{dt}(m(t)\dot{y}(t)) + m(t)\omega(t)^2 y(t) = 0$ (`prop_2_1_curl_eq_zero_iff`,
    `prop_2_1_extDeriv_eq_zero_iff`), reduction to the Bartuccelli–Gentile equation for
    $m(t) = 1/\omega(t)$ (`sturmLiouville_inv_omega_iff`), and non-vacuity harmonic witness
    (`extDeriv_eisenhartLambdaForm_cos_eq_zero`).
  - Generalized coordinate scaling $q = Q F(y(t))$, 1-form $\Lambda$ (`eisenhartBigLambdaForm`),
    transformed line element (`eisenhartLineElement_nonlinear_transformed`), and closedness
    characterization (`extDeriv_eisenhartBigLambdaForm_eq_zero_iff_comp`).
- `Papers/arxiv_2104_06319/ParametricKapitza.lean`: Formalizes Section 3
  (`parametric_curl_force_v9.tex:340-542`):
  - Constant-coefficient Kapitza rotating shaft system (Eqs. (3.1)–(3.3)), symmetric potential and
    skew-symmetric curl-force matrices, characteristic determinant
    $\det((\lambda^2 + b)I + A) = (\lambda^2 + b)^2 + a^2$ (`det_kapitzaCurlMatrix_charPoly`),
    Merkin instability theorem showing every characteristic root satisfies
    $\mathrm{Re}(\lambda) \neq 0 \wedge \mathrm{Im}(\lambda) \neq 0$ when $a \neq 0$
    (`kapitza_charPoly_instability`), and saddle Lagrangian Euler–Lagrange equivalence with the
    $a \leftrightarrow b$ swap counterexample (`kapitzaSaddleLagrangian_eulerLagrange_iff`,
    `kapitzaSaddleLagrangian_eulerLagrange_ne_eq_3_1_counterexample`).
  - Parametric Kapitza equation with simple-saddle and rotated-saddle potentials: Proposition 3.1
    Euler–Lagrange derivation (`prop_3_1_eulerLagrange_parametricKapitza`,
    `prop_3_1_eulerLagrange1D_parametricKapitza`) and Proposition 3.2 conservation of the two first
    integrals $I_1, I_2$ (`deriv_parametricKapitzaFirstIntegral1_eq_zero`,
    `deriv_parametricKapitzaFirstIntegral2_eq_zero`).
  - Generalized parametric Kapitza equation for the monkey-saddle potential and its rotated
    companion: Proposition 3.3 conservation of the two cubic first integrals $I_1, I_2$
    (`deriv_generalizedKapitzaFirstIntegral1_eq_zero`,
    `deriv_generalizedKapitzaFirstIntegral2_eq_zero`).
  - Legendre transformation (Eq. (3.13)), Proposition 3.4 and Proposition 3.5 canonical Hamiltonian
    formulations (`prop_3_4_hamilton_iff_isParametricKapitzaSolution`,
    `prop_3_5_hamilton_iff_isGeneralizedParametricKapitzaSolution`), canonical 2-DOF Poisson
    bracket involution $\{\tilde{I}_1, \tilde{I}_2\} = 0$ and $\{\mathcal{H}_1, \mathcal{H}_2\} = 0$
    for both the simple-saddle and monkey-saddle systems
    (`canonicalPoissonBracket2D_kapitzaPhaseIntegrals`,
    `canonicalPoissonBracket2D_modulatedKapitzaHamiltonians`,
    `canonicalPoissonBracket2D_monkeySaddlePhaseIntegrals`,
    `canonicalPoissonBracket2D_monkeySaddleModulatedHamiltonians`), and counterexamples documenting
    the sign discrepancies in Eq. (3.17) and Eq. (3.19)
    (`neg_deriv_parametricKapitzaHamiltonian_y_ne_paper_rhs`,
    `paperMonkeySaddlePhaseIntegral2_counterexample`).
- `Papers/arxiv_2104_06319/MathieuModulation.lean`: Formalizes Sections 4 and 4.1
  (`parametric_curl_force_v9.tex:543-670`):
  - Standard Mathieu equation (Eqs. (4.1)–(4.2)), Floquet modes $X_1(t) = e^{i\mu t}p(t)$ and
    $X_2(t) = e^{-i\mu t}p(-t)$, quasi-periodicity under $t \mapsto t + k\pi$
    (`floquetMode1_add_int_mul_pi`, `floquetMode2_add_int_mul_pi`), linear superposition
    (`standardMathieuResidual_floquetGeneralSolution`), exponential modulus dichotomy for
    $\mu = k + i l$ (`norm_floquetMode1_complex_char`, `norm_floquetMode1_real_char`), and
    unboundedness witness for purely imaginary $\mu = i l$
    (`floquetMode1_purely_imaginary_unbounded`).
  - Integrable modulated linear Mathieu equation (Eqs. (4.3)–(4.7)), conservation of the first
    integral $I(x, \dot{x}, t) = \frac{1}{2}(\dot{x}^2/(a + b\cos(\Omega t)) + x^2)$
    (`deriv_modulatedMathieuFirstIntegral_of_solution`), and verification that the explicit
    solution $x(t) = \sqrt{2C_1}\sin(\pm \Phi(t) + C_2)$ lies on the level surface $I = C_1$ and
    solves the modulated Mathieu ODE (`modulatedMathieuFirstIntegral_explicitSolution`,
    `modulatedMathieuResidual_explicitSolution`).
  - Damped extension of the weakly nonlinear Mathieu equation (Section 4.1, Eqs. (4.8)–(4.11)),
    conservation of its quartic first integral for general modulation
    (`deriv_nonlinearMathieuFirstIntegral_of_solution`) and instantiated for both modulation
    conventions (`deriv_nonlinearMathieuFirstIntegral_modulation1_of_solution`,
    `deriv_nonlinearMathieuFirstIntegral_modulation2_of_solution`), plus the counterexample showing
    literal Eq. (4.9) fails to conserve Eq. (4.11) for both modulations when $q \neq 0$
    (`paperDampedNonlinearMathieu_eq_4_9_counterexample`).
- `Papers/arxiv_2104_06319/MathieuKapitza.lean`: Formalizes Section 4.2
  (`parametric_curl_force_v9.tex:671-752`):
  - Coupled linear and nonlinear (monkey-saddle) Mathieu–Kapitza systems (Eqs. (4.12)–(4.17)) and
    conservation of their two first integrals $\mathcal{I}_1, \mathcal{I}_2$ under both modulation
    conventions (`deriv_mathieuKapitzaIntegral1_of_solution`,
    `deriv_mathieuKapitzaIntegral2_of_solution`, `deriv_mathieuKapitzaSqIntegral1_of_solution`,
    `deriv_mathieuKapitzaSqIntegral2_of_solution`,
    `deriv_mathieuKapitzaNonlinearIntegral1_of_solution`,
    `deriv_mathieuKapitzaNonlinearIntegral2_of_solution`,
    `deriv_mathieuKapitzaNonlinearSqIntegral1_of_solution`,
    `deriv_mathieuKapitzaNonlinearSqIntegral2_of_solution`), together with discrepancy
    counterexamples for Eqs. (4.12)–(4.15) and Eqs. (4.16)–(4.17)
    (`paperLinearMathieuKapitza_eq_4_12_4_15_counterexample`,
    `paperNonlinearMathieuKapitza_eq_4_16_4_17_counterexample`).

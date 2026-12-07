# An Explanation of Mellin's 1921 Paper (`arXiv:2110.00281v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wayne M. Lawton, *"An Explanation of Mellin's 1921 Paper"*,
`arXiv:2110.00281v1`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record four minor statement discrepancies encountered while formalizing Wayne M.
Lawton, *"An Explanation of Mellin's 1921 Paper"*, `arXiv:2110.00281v1` (`main.tex`), together with
the repaired Lean 4 statements and compiling counterexamples to the literal printed wording under
the paper's standing assumptions.

---

### 1. Codomain of the Principal Solution in Lemma 3

- **Source location**: `arXiv:2110.00281v1`, Section 1, Lemma 3 (``,
  `main.tex` line 240).
- **Printed statement**:
  > "The principal solution of (1) is $Z := W^{-\frac{1}{n}} \circ \Psi^{-1} : [0, \infty)^p \to [1, \infty)$."
- **Mathematical note**:
  For $\xi \in [0, \infty)^p$, $W(\xi) = 1 + \xi_1 + \cdots + \xi_p \ge 1$, with $W(\xi) = 1$ if
  and only if $\xi = 0$. Consequently $W(\xi)^{1/n} \in [1, \infty)$, whereas its reciprocal
  $Z = W^{-1/n} \circ \Psi^{-1}$ takes values in $(0, 1]$, satisfying $Z(0) = 1$ and $0 < Z(x) < 1$
  for every nonzero $x \in [0, \infty)^p$ (as also follows directly from Equation (1),
  $Z^n + \sum_{i=1}^p x_i Z^{n_i} = 1$, for $x \in [0, \infty)^p \setminus \{0\}$ and $Z > 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2110_00281.mellinPrincipalSolution_not_mem_Ici_one_of_ne_zero`
    ([`PrincipalSolution.lean`](Papers/arxiv_2110_00281/PrincipalSolution.lean)): for any $p \ge 1$, $0 < n_i < n$, and
    nonzero $x \in [0, \infty)^p$, `mellinPrincipalSolution n nSeq x ∉ Set.Ici 1`.
  - `Papers.arxiv_2110_00281.mellinPrincipalSolution_quad_three_halves`
    ([`PrincipalSolution.lean`](Papers/arxiv_2110_00281/PrincipalSolution.lean)): for the quadratic parameters
    $n = 2, p = 1, n_1 = 1$ at $x_1 = 3/2$ (corresponding to $\xi_1 = 3$, $W(\xi) = 4$),
    `mellinPrincipalSolution 2 ![1] ![3 / 2] = 1 / 2 ∉ Set.Ici 1`.
- **Amended Lean theorems**:
  - `Papers.arxiv_2110_00281.isMellinPrincipalSolution_mellinPrincipalSolution` and
    `Papers.arxiv_2110_00281.image_mellinPrincipalSolution_Ici_eq_Ioc`
    ([`PrincipalSolution.lean`](Papers/arxiv_2110_00281/PrincipalSolution.lean)), proving that the exact image of
    $[0, \infty)^p$ under `mellinPrincipalSolution n nSeq` is `Set.Ioc 0 1` ($(0, 1]$).

---

### 2. Convergence Hypothesis in Appendix Proposition 3 and Remark 5

- **Source location**: `arXiv:2110.00281v1`, Section 4 (Appendix), Remark 5 (`main.tex`
  line 562) and Proposition 3 (``, `main.tex` line 574).
- **Printed statements**:
  - Proposition 3 (`main.tex` line 574): *"For every positive integer $p$, complex $u_1, \dots, u_p$
    satisfying $\mathrm{Re}\,u_i > 0$, and $\omega > \max\{\mathrm{Re}\,u_i\}$ the integral below
    converges and satisfies the stated identity"*
    $$\int_0^\infty \cdots \int_0^\infty \frac{\xi_1^{u_1 - 1} \cdots \xi_p^{u_p - 1}}{(1 + \xi_1 + \cdots + \xi_p)^\omega}\,d\xi_1 \cdots d\xi_p = \frac{\Gamma(u_1) \cdots \Gamma(u_p)\,\Gamma(\omega - u_1 - \cdots - u_p)}{\Gamma(\omega)}.$$
  - Remark 5 (`main.tex` line 562): states the $p = 2, \omega = 1$ case under
    $\mathrm{Re}\,u_i \in (0, 1)$, $i = 1, 2$.
- **Mathematical note**:
  For $p \ge 2$, under radial scaling $\xi = r\theta$ ($r \to \infty$), the volume element
  $\xi_1^{u_1 - 1} \cdots \xi_p^{u_p - 1}\,d\xi_1 \cdots d\xi_p$ has homogeneity
  $r^{\sum_{i=1}^p u_i - 1}\,dr$ while $(1 + \sum \xi_i)^{-\omega} \sim r^{-\omega}$. Absolute
  convergence on $(0, \infty)^p$ therefore requires the sum bound
  $$\sum_{i=1}^p \mathrm{Re}\,u_i < \mathrm{Re}\,\omega$$
  (which becomes $\mathrm{Re}\,u_1 + \mathrm{Re}\,u_2 < 1$ when $p = 2, \omega = 1$), matching the
  positivity of the real part of the argument of $\Gamma(\omega - u_1 - \cdots - u_p)$ in line 607
  of the paper's own exterior-calculus proof. Note that Section 1 Lemma 4 (``) is
  unaffected because it invokes Proposition 3 with $\omega = u + u_1 + \cdots + u_p + 1$ and
  $\mathrm{Re}\,u > 0$, where $\omega - \sum_{i=1}^p u_i = u + 1$ (and $u$ for the shifted terms)
  automatically has positive real part.
- **Lean counterexamples** ([`SimplexIntegral.lean`](Papers/arxiv_2110_00281/SimplexIntegral.lean)):
  - `Papers.arxiv_2110_00281.not_integrableOn_mellinProp3_counterexample` and
    `Papers.arxiv_2110_00281.not_integrableOn_mellinProp3_counterexample_Ici`: at $p = 2$,
    $u = (1, 1)$, and $\omega = 3/2$ (satisfying $\mathrm{Re}\,u_i = 1 > 0$ and
    $\omega = 3/2 > 1 = \max_i \mathrm{Re}\,u_i$), the integrand $(1 + \xi_1 + \xi_2)^{-3/2}$ is
    not integrable on $(0, \infty)^2$ or $[0, \infty)^2$.
  - `Papers.arxiv_2110_00281.lintegral_mellinProp3_counterexample_eq_top` and
    `Papers.arxiv_2110_00281.mellinProp3_rhs_counterexample`: at the same parameters, the nonnegative
    Lebesgue integral over $(0, \infty)^2$ equals $+\infty$, whereas the formal right-hand Gamma
    quotient $\Gamma(1)\Gamma(1)\Gamma(-1/2)/\Gamma(3/2)$ evaluates to $-4$.
  - `Papers.arxiv_2110_00281.not_integrableOn_remark5_counterexample`: at $p = 2$, $u = (3/4, 3/4)$
    (satisfying $\mathrm{Re}\,u_i = 3/4 \in (0, 1)$), and $\omega = 1$, the integrand is not
    integrable on $(0, \infty)^2$.
- **Repaired Lean theorems** ([`SimplexIntegral.lean`](Papers/arxiv_2110_00281/SimplexIntegral.lean)):
  - `Papers.arxiv_2110_00281.integrableOn_mellinProp3Integrand`,
    `Papers.arxiv_2110_00281.integral_mellinProp3Integrand`,
    `Papers.arxiv_2110_00281.integral_mellinProp3Integrand_Ici`, and
    `Papers.arxiv_2110_00281.integral_mellinProp3Integrand_ofReal` (under $\sum_i \mathrm{Re}\,u_i < \mathrm{Re}\,\omega$),
    and `Papers.arxiv_2110_00281.integrableOn_mellinProp3Integrand_remark5`,
    `Papers.arxiv_2110_00281.integral_mellinProp3Integrand_remark5` (under $\mathrm{Re}\,u_1 + \mathrm{Re}\,u_2 < 1$).

---

### 3. Right-Hand Coordinate Multiplier in Equation (7)

- **Source location**: `arXiv:2110.00281v1`, Section 3, Equation (7) (``,
  `main.tex` line 428).
- **Printed statement**:
  $$f_s\left(-x_1\frac{\partial}{\partial x_1}, \dots, -x_p\frac{\partial}{\partial x_p}\right) y = g_s\left(-x_1\frac{\partial}{\partial x_1}, \dots, -x_p\frac{\partial}{\partial x_p}\right) s_s^n\, y, \quad s = 1, \dots, p.$$
- **Mathematical note**:
  The symbol $s_s^n$ on the right-hand side is a typographical slip for the $s$-th coordinate power
  $x_s^n$: under the contour shift $u_s \mapsto u_s + n$ in the Mellin–Barnes integral
  $y(x) = (2\pi i)^{-p} \int F(u)\,x_1^{-u_1} \cdots x_p^{-u_p}\,du$, the monomial factor
  transforms as $x_s^{-(u_s + n)} = x_s^{-n} x_s^{-u_s}$, so multiplying by $x_s^n$ yields
  $g_s(-x\partial_x)(x_s^n y) = f_s(-x\partial_x) y$.
- **Lean counterexample** ([`QuadraticHypergeometric.lean`](Papers/arxiv_2110_00281/QuadraticHypergeometric.lean)):
  - `Papers.arxiv_2110_00281.exists_ne_hypergeometric_pde_const_multiplier`: for $p = 1, n = 2, n_1 = 1$,
    and $\alpha = 3 > 2 = n_1 n$ (where the 1-based index $s = 1$ satisfies $1^2 = 1$), replacing
    the coordinate multiplier $x_1^2$ by the constant $1$ on the right-hand side of Equation (7)
    fails on $(0, \infty)$.
- **Repaired Lean theorems** ([`HypergeometricSystem.lean`](Papers/arxiv_2110_00281/HypergeometricSystem.lean)):
  - `Papers.arxiv_2110_00281.evalNegPartialEuler_mvMellinInv_system`,
    `Papers.arxiv_2110_00281.evalNegPartialEuler_mvMellinInv_system_div`, and
    `Papers.arxiv_2110_00281.mellinPrincipalSolution_rpow_hypergeometric_pde`.

---

### 4. Degree Parameter and Mellin–Barnes Integrand in Question 2

- **Source location**: `arXiv:2110.00281v1`, Section 3, Question 2 (`main.tex` lines
  457–463).
- **Printed text**:
  > "The condition $\alpha > n n_1$ is sufficient but not necessary because for $n = 1, p = 1$ the
  > root $Z(x_1) := -\frac{x_1}{2} + \sqrt{1 + (x_1/2)^2}$ is of hypergeometric type. Semusheva and
  > Tsikh [8] proved this fact directly by deriving the following Mellin–Barnes integral
  > representation
  > $$Z(x_1) = \frac{1}{4\pi i} \int_{\mathrm{Re}\,z = \frac{1}{2}} \frac{\Gamma(z)\,\Gamma((1+z)/2)}{\Gamma((3+z)/2)}\,x_1^z\,dz.$$"
- **Mathematical note**:
  1. On line 457, $n = 1, p = 1$ is a slip for $n = 2, p = 1$ (with $n_1 = 1$): under Section 1's
     standing condition $0 < n_1 < n$, $n = 1$ admits no integer $n_1$, and
     $Z(x_1) = -\frac{x_1}{2} + \sqrt{1 + (x_1/2)^2}$ is the principal root of the quadratic
     equation $Z^2 + x_1 Z - 1 = 0$ ($n = 2, p = 1, n_1 = 1$) at $\alpha = 1 \le 2 = n n_1$.
  2. In lines 461–462, specializing Equation (5) to $n = 2, p = 1, n_1 = 1, \alpha = 1, a_1 = 1/2$
     gives $u = (1 - z)/2$ and $u + z + 1 = (3 + z)/2$, so the representation along
     $\mathrm{Re}\,z = 1/2$ is
     $$Z(x_1) = \frac{1}{4\pi i} \int_{\mathrm{Re}\,z = \frac{1}{2}} \frac{\Gamma(z)\,\Gamma((1-z)/2)}{\Gamma((3+z)/2)}\,x_1^{-z}\,dz$$
     (or, substituting $z \mapsto -z$, $\frac{1}{4\pi i} \int_{\mathrm{Re}\,z = -1/2} \frac{\Gamma(-z)\,\Gamma((1+z)/2)}{\Gamma((3-z)/2)}\,x_1^z\,dz$).
     In the printed formula along $\mathrm{Re}\,z = 1/2$, $\Gamma((3+z)/2) = \frac{1+z}{2}\Gamma((1+z)/2)$
     cancels $\Gamma((1+z)/2)$ and $|x_1^z| = \sqrt{x_1}$, so the printed integral converges
     absolutely for all $x_1 > 0$ with norm $O(\sqrt{x_1}) \to 0$ as $x_1 \to 0^+$, whereas
     $Z(x_1) \to 1$.
- **Lean counterexample** ([`QuadraticHypergeometric.lean`](Papers/arxiv_2110_00281/QuadraticHypergeometric.lean)):
  - `Papers.arxiv_2110_00281.integrable_question2_printed_integrand` and
    `Papers.arxiv_2110_00281.exists_ne_question2_printed_mellinBarnes`, establishing Bochner integrability
    of the printed integrand for all $x_1 > 0$ and proving that there exists $x_1 > 0$ where
    `mellinPrincipalSolution 2 ![1] ![x₁]` differs from the printed contour integral.
- **Repaired Lean theorems** ([`QuadraticHypergeometric.lean`](Papers/arxiv_2110_00281/QuadraticHypergeometric.lean)):
  - `Papers.arxiv_2110_00281.mellinPrincipalSolution_quad_eq`,
    `Papers.arxiv_2110_00281.mellinPrincipalSolution_quad_mellinBarnes`,
    `Papers.arxiv_2110_00281.mellinPrincipalSolution_quad_contour_eq`, and
    `Papers.arxiv_2110_00281.mellinPrincipalSolution_quad_hypergeometric_pde` (confirming directly that at
    $n = 2, p = 1, n_1 = 1, \alpha = 1 \le n n_1$, $Z(x_1)$ satisfies Mellin's hypergeometric
    differential equation on $(0, \infty)$).

## Source & Attribution

- **Title**: *An Explanation of Mellin's 1921 Paper*
- **Author / Creator**: Wayne M. Lawton (Department of the Theory of Functions, Institute of
  Mathematics and Computer Science, Siberian Federal University, Krasnoyarsk, Russian Federation)
- **Source**: `arXiv:2110.00281v1` — https://arxiv.org/abs/2110.00281 (submitted 2021-10-01)
- **Copyright**: Copyright © 2021 Wayne M. Lawton, retained under the license below
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided under `CC BY 4.0` without warranties
  of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International
  Public License.
- **Adaptation / Modification Notice**: The Lean 4 modules (`Papers/arxiv_2110_00281.lean` and
  `Papers/arxiv_2110_00281/*.lean`), together with `README.md`, constitute an
  AI-generated formal mathematical adaptation of `arXiv:2110.00281v1` into Lean 4, including
  repaired statements and counterexamples for four minor statement discrepancies documented in
  `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by Wayne M.
  Lawton or any institution affiliated with the original preprint.

## Mathematical Scope

This directory formalizes every theorem, lemma, proposition, numbered equation (Equations (1)–(7)),
and mathematical remark of `arXiv:2110.00281v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no custom axioms or unproved assumptions:

1. **Principal Solution and Mellin Coordinate Parametrization (Section 1 & Appendix Propositions 1–2)**:
   For integers $p \ge 1$ and $0 < n_i < n$, we formalize Mellin's reduced polynomial equation
   $$Z^n + x_1 Z^{n_1} + \cdots + x_p Z^{n_p} - 1 = 0$$
   (Equation (1)), prove uniqueness of real- and complex-valued principal solutions on
   $[0, \infty)^p$ (Lemma 1), define the cut locus $\Xi$, affine form $W(\xi) = 1 + \sum \xi_i$,
   and coordinate map $\Psi_i(\xi) = \xi_i W(\xi)^{n_i / n - 1}$ (Equation (2)), verify the
   algebraic substitution identity $Z = W^{-1/n}$ (Lemma 2), prove bijectivity of $\Psi$ on
   $[0, \infty)^p$ via the simplex-slice decomposition $H_s \to K_s$ (Appendix Proposition 1),
   evaluate $\det(I + y \mathbf{1}^\top) = 1 + \sum y_i$ (Appendix Proposition 2) and the Jacobian
   determinant of $\Psi$ (Equation (3)), establish real analyticity of $\Psi^{-1}$ via the analytic
   inverse function theorem, construct $Z = W^{-1/n} \circ \Psi^{-1}$ with exact range $(0, 1]$
   (Lemma 3), and prove the conformal bijection and hyperbola foliation for $n = 2, p = 1$
   (Remark 1).
2. **Simplex Beta Integral and Multivariate Mellin Transform of $Z^\alpha$ (Appendix Proposition 3, Remark 5 & Lemma 4)**:
   We prove the multivariate simplex Beta integral identity over $(0, \infty)^p$ and $[0, \infty)^p$
   under the sharp convergence condition $\sum_{i=1}^p \mathrm{Re}\,u_i < \mathrm{Re}\,\omega$
   (repaired Appendix Proposition 3 and Remark 5), and apply the multivariate Jacobian change-of-variables
   formula along $\Psi$ to evaluate the Mellin transform of $Z(x)^\alpha$ as Mellin's Gamma quotient
   $$\int_{[0,\infty)^p} Z(x)^\alpha \prod_{i=1}^p x_i^{u_i - 1}\,dx = \frac{\alpha}{n}\,\frac{\Gamma(u)\prod_{i=1}^p \Gamma(u_i)}{\Gamma(u + \sum_{i=1}^p u_i + 1)}, \qquad u := \frac{\alpha}{n} - \sum_{i=1}^p \frac{n_i}{n} u_i$$
   (Equation (4), Lemma 4).
3. **Multivariate Mellin Inversion and Sectorial Holomorphic Continuation (Section 2, Equation (5))**:
   Combining vertical-line Stirling bounds for $\Gamma(\sigma + i b)$ with Euclidean Fourier
   inversion under logarithmic coordinates, we prove sub-sectorial exponential decay of Mellin's
   Gamma kernel, recover $Z(x)^\alpha$ on $(0, \infty)^p$ by Mellin–Barnes contour integration
   (Equation (5)), and prove joint complex analyticity (`AnalyticOnNhd ℂ`) of its holomorphic
   extension throughout Mellin's polysector $|\arg(z_s)| < \frac{n_s \pi}{2n}$, where it satisfies
   Equation (1) identically when $\alpha = 1$.
4. **Generalized Hypergeometric PDE System and Quadratic Case (Section 3, Equations (6)–(7), Remarks 2–3 & Question 2)**:
   Using commuting partial Euler operators $-x_j \partial_{x_j}$ and single-coordinate Cauchy
   contour shifting, we formalize the Mellin–Barnes differential system (Equations (6)–(7)),
   characterize finite-order Euler systems via multivariate polynomials (Remark 2), prove the
   falling-factorial operator identity $\prod_{k=0}^{m-1}(x\frac{d}{dx} - k) = x^m \frac{d^m}{dx^m}$
   and polynomial annihilation (Remark 3), establish rational-affine factorization of Mellin's
   numerator and denominator polynomials, prove that $Z(x)^\alpha$ satisfies Mellin's
   hypergeometric PDE system on $(0, \infty)^p$ whenever $0 < n_p < \cdots < n_1 < n$ and
   $\alpha > n_1 n$, and verify the quadratic case $Z(x_1) = -\frac{x_1}{2} + \sqrt{1 + (x_1/2)^2}$
   ($n = 2, p = 1, n_1 = 1$) at $\alpha = 1 \le n_1 n$ together with its Mellin–Barnes contour
   representation (Question 2).

Open Question 1 (global injectivity and image of $\Psi$ on $\mathbb{C}^p \setminus \Xi$ for
$n \ge 3$) and the general minimal-$\alpha$ threshold part of Question 2 are open research
questions posed in the paper rather than theorem claims. Four minor statement discrepancies in
`arXiv:2110.00281v1` (the codomain $[1, \infty)$ vs $(0, 1]$ in Lemma 3, the convergence bound in
Proposition 3 and Remark 5, the typographical multiplier $s_s^n$ for $x_s^n$ in Equation (7), and
the parameter/sign conventions in Question 2's displayed integral) are documented with compiling
counterexamples in `## Formalization Notes`.

## Module Layout

- [`Papers/arxiv_2110_00281.lean`](Papers/arxiv_2110_00281/) — top-level umbrella re-exporting all
  modules for `arXiv:2110.00281v1`.
- [`PrincipalBase.lean`](Papers/arxiv_2110_00281/PrincipalBase.lean) — Equation (1), Lemma 1 (`eqOn_of_isMellinPrincipalSolution`,
  `eqOn_of_isComplexMellinPrincipalSolution`), Equation (2), Lemma 2
  (`mellinReducedPoly_complexMellinPsi_eq_zero`), Appendix Proposition 1 (`bijOn_realMellinPsi_Ici`,
  `realMellinPsiInv`), and Appendix Proposition 2 (`det_mellinRankOneMatrix`).
- [`PrincipalSolution.lean`](Papers/arxiv_2110_00281/PrincipalSolution.lean) — Equation (3)
  (`det_jacobian_complexMellinPsi`, `det_fderiv_complexMellinPsi`, `det_fderiv_realMellinPsi`),
  Lemma 3 (`analyticOn_realMellinPsiInv_Ici`, `mellinPrincipalSolution`,
  `isMellinPrincipalSolution_mellinPrincipalSolution`, `image_mellinPrincipalSolution_Ici_eq_Ioc`),
  Lemma 3 codomain counterexamples, and Remark 1 (`bijOn_quadMellinPsi`,
  `quadMellinPsi_neg_one_add_exp`, `quadMellinPsi_hyperbola`).
- [`SimplexIntegral.lean`](Papers/arxiv_2110_00281/SimplexIntegral.lean) — Repaired Appendix Proposition 3 and Remark 5
  (`integrableOn_mellinProp3Integrand`, `integral_mellinProp3Integrand`,
  `integral_mellinProp3Integrand_ofReal`, `integral_mellinProp3Integrand_remark5`), divergence
  counterexamples, and Section 1 Lemma 4 / Equation (4) (`hasMvMellin_mellinPrincipalSolution_rpow`,
  `mvMellin_mellinPrincipalSolution_rpow`, `setIntegral_Ici_mellinPrincipalSolution_rpow`).
- [`MellinInversion.lean`](Papers/arxiv_2110_00281/MellinInversion.lean) — Global vertical Stirling bounds, sub-sectorial
  decay of `mellinGammaKernel`, Section 2 Equation (5) (`mvMellinInv_mellinGammaKernel_eq`,
  `mellinPrincipalSolution_rpow_eq_contour_prefactor`), and sectorial holomorphic continuation
  (`analyticOnNhd_holomorphicMvMellinInv_mellinGammaKernel`,
  `mellinReducedPoly_holomorphicMvMellinInv_eq_zero`).
- [`HypergeometricSystem.lean`](Papers/arxiv_2110_00281/HypergeometricSystem.lean) — Section 3 Equations (6)–(7)
  (`evalNegPartialEuler_mvMellinInv_system`, `evalNegPartialEuler_mvMellinInv_system_div`),
  Remark 2 (`exists_finite_multiEulerIter_symbol_iff_exists_mvPolynomial`), Remark 3
  (`fallingEulerOp_complex_eq_pow_mul_iteratedDeriv`, `fallingEulerOp_aeval_polynomial_eq_zero`),
  rational-affine hypergeometric polynomials, contour-shift invariance, and main PDE theorem
  `mellinPrincipalSolution_rpow_hypergeometric_pde`.
- [`QuadraticHypergeometric.lean`](Papers/arxiv_2110_00281/QuadraticHypergeometric.lean) — Question 2 quadratic root
  formula, Mellin–Barnes contour representation, and $\alpha = 1$ hypergeometric PDE
  (`mellinPrincipalSolution_quad_eq`, `mellinPrincipalSolution_quad_contour_eq`,
  `mellinPrincipalSolution_quad_hypergeometric_pde`), Equation (7) and Question 2 counterexamples,
  and the bivariate quartic joint non-vacuity witness `quartic_bivariate_joint_nonvacuity`.

General multivariate Mellin transform, Euclidean Fourier inversion, coordinate Cauchy contour
shifting, and commuting partial Euler operator infrastructure developed for this formalization is
located in `PaperLib/Analysis/MellinTransform/Multivariate.lean` and
`PaperLib/Analysis/MellinTransform/EulerSystem.lean`.

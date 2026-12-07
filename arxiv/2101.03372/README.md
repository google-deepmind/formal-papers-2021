# On the Numerical Solution of Stochastic Oscillators Driven by Time-Varying and Random Forces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raffaele D'Ambrosio and Carmela Scalone, *On the numerical solution of
stochastic oscillators driven by time-varying and random forces* (`arXiv:2101.03372v1`).

## Source & Attribution

- **Title**: *On the numerical solution of stochastic oscillators driven by time-varying and random forces*
- **Author(s)**: Raffaele D'Ambrosio, Carmela Scalone
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2101.03372v1 (`arXiv:2101.03372v1`); arXiv math.NA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all analytical definitions, constructions, lemmas, propositions, theorems,
remarks, and physical oscillator test models in `arXiv:2101.03372v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- **Variation-of-constants propagator & deterministic forcing (Section 2)**: Exact matrix
  exponential identity $\exp(t A_\omega) = R(t\omega)$, symplecticity $\det R(t\omega) = 1$,
  semigroup and power laws, deterministic variation-of-constants trajectories $(X^{\mathrm{det}}_t,
  V^{\mathrm{det}}_t)$, exact ODE verification, and subinterval trigonometric decompositions
  (`Propagator.lean`).
- **Composite Filon quadrature & error analysis (Section 3 & Remark 4.0.3)**: Classical Filon
  trigonometric weights $\alpha(\theta), \beta(\theta), \gamma(\theta)$, shifted sine and cosine
  composite rules, exact equivalence with panel-wise quadratic Lagrange interpolation, Lebesgue
  constant stability bound $\Lambda_2 = 5/4$, frequency-independent piecewise-quadratic error
  bound $\frac{9}{4}(b - a)\delta$, and unconditional $O(h_1^3)$ error bounds for $C^3$
  integrands (`Filon.lean`, `FilonError.lean`).
- **Stochastic variation-of-constants solution & scheme unrolling (Section 2)**: Paley–Wiener–Zygmund
  $L^2(P)$ stochastic integrals $\varepsilon\omega^{-1}\int_0^t \sin((t-s)\omega)\,\mathrm{d}W_s$
  and $\varepsilon\int_0^t \cos((t-s)\omega)\,\mathrm{d}W_s$, integration-by-parts identities,
  exact $L^2(P)$ solution $(X_t, V_t)$ with integrated $L^2(P)$ SDE verification (Eq. (3)),
  semi-discretized and fully discretized stochastic trigonometric schemes (Eq. (5)), and closed-form
  unrolling (`StochasticOscillator.lean`).
- **Mean-square convergence analysis (Section 4)**: $L^2(P)$ Pythagorean decomposition, exact
  stochastic increment discretization errors, Proposition 4.0.1 (mean-square convergence of the
  linear stochastic trigonometric scheme, Eq. (10)), Theorem 4.0.2 (frequency-uniform mean-square
  convergence of the Filon–trigonometric scheme in position and velocity, Eqs. (11)–(13)), and
  Remark 4.0.3 ($O(h_1^6)$ bound for $C^3$ forcing) (`Convergence.lean`, `FilonConvergence.lean`).
- **Physical oscillator models & joint domain witness (Section 5)**: Smoothness and sharp
  third-derivative bounds for the single-frequency cosine-driven oscillator (Eq. (14),
  $\ddot{x} = -\omega^2 x - Q\cos(\Omega t) + \varepsilon\xi(t)$) and bi-frequency
  cosine–sine oscillator (Eq. (15), $\ddot{x} = -\omega^2 x - Q\cos(\Omega t) - R\sin(\Theta t) +
  \varepsilon\xi(t)$), specialized convergence bounds, and simultaneous instantiation on
  canonical infinite-dimensional Brownian motion (`Experiments.lean`).
- **Compiled-source discrepancy counterexamples**: Formal counterexamples witnessing typographical
  and algebraic discrepancies in Sections 3 and 4, paired with the repaired results
  (`FilonErrata.lean`, summarized under `## Formalization Notes` below).

Section 5's empirical strong-error simulation plots (Figures 1–3) illustrate numerical experiments
rather than theorem statements; the two analytical oscillator models defining those experiments and
their convergence bounds are formalized in `Experiments.lean`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2101_03372.lean` | Top-level export umbrella importing all modules below |
| `Papers/arxiv_2101_03372/Propagator.lean` | Generator matrix, exponential propagator $R(t\omega)$, and deterministic variation-of-constants ODE verification |
| `Papers/arxiv_2101_03372/Filon.lean` | Composite Filon quadrature formulas, panel sum decomposition, and quadratic Lagrange exactness |
| `Papers/arxiv_2101_03372/FilonError.lean` | Quadratic Lagrange Lebesgue bound, piecewise-quadratic Filon error bound, and $C^3$ Filon error bound |
| `Papers/arxiv_2101_03372/StochasticOscillator.lean` | $L^2(P)$ Paley–Wiener–Zygmund stochastic integrals, exact solution, integrated $L^2(P)$ SDE verification, semi-discretization, and unrolled state |
| `Papers/arxiv_2101_03372/Convergence.lean` | Pythagorean $L^2(P)$ identity, stochastic increment error bounds, and Proposition 4.0.1 |
| `Papers/arxiv_2101_03372/FilonConvergence.lean` | Full Filon–trigonometric scheme convergence (Theorem 4.0.2) and $C^3$ forcing bound (Remark 4.0.3) |
| `Papers/arxiv_2101_03372/Experiments.lean` | Section 5 physical oscillator models, third-derivative bounds, and joint canonical Brownian motion witness |
| `Papers/arxiv_2101_03372/FilonErrata.lean` | Counterexamples for compiled typographical and algebraic discrepancies in Sections 3 and 4 |

## Formalization Notes

The following typographical and algebraic discrepancies were observed in the compiled LaTeX
source (`oscill_arxiv.tex`, `arXiv:2101.03372v1`). Each is accompanied by a formal counterexample
in `Papers/arxiv_2101_03372/FilonErrata.lean` (under standard Lean axioms) together with the
repaired statement and full downstream proofs:

1. **Composite Filon even and odd sums (Section 3, Eq. (7), `oscill_arxiv.tex:255–264`,
   `arXiv:2101.03372v1`)**: The displayed expressions for $S_{2r}$ and $S_{2r+1}$ omit the
   frequency factor $k$ inside $\sin(x_{2r})$ and $\sin(x_{2r-1})$, carry a leading factor $2$ in
   $S_{2r}$ instead of the standard trapezoidal endpoint weight $1/2$, and label the odd sum
   $S_{2r+1}$ on the left-hand side despite indexing $x_{2r-1}$ and writing $S_{2r-1}$ in Eq. (7).
   On $\psi \equiv 1$, $[0, \pi]$, $n = 1$, $h = \pi/2$, $k = 3$, the printed display gives
   $2/3 - 32/(27\pi^2) \ne 2/3 = \int_0^\pi \sin(3x)\,\mathrm{d}x$
   (`Papers.arxiv_2101_03372.printedFilonSinQuad_counterexample`). The standard trapezoidal even
   sum and frequency argument $k x_m + z$ are formalized in `Papers.arxiv_2101_03372.filonEvenSum`,
   `Papers.arxiv_2101_03372.filonOddSum`, and `Papers.arxiv_2101_03372.filonShiftQuad`,
   restoring exactness on quadratic polynomials
   (`Papers.arxiv_2101_03372.filonShiftQuad_eq_integral_of_quad`).
2. **Constant in the piecewise-quadratic Filon error bound (Section 3, unnumbered display before
   Eq. (9), `oscill_arxiv.tex:277`, `arXiv:2101.03372v1`)**: Section 3 states the uniform Filon
   error bound as $(b - a)\delta$ when $\max_{x \in [a, b]} |f(x) - p(x)| \le \delta$ for a
   piecewise quadratic $p$. Because the Filon operator integrates the piecewise quadratic Lagrange
   interpolant (whose Lebesgue constant on $[-1, 1]$ is $\Lambda_2 = 5/4$), the error can exceed
   $(b - a)\delta$: on $[0, \pi]$ with $n = 1$, $h = \pi/2$, $k = 1$, $p \equiv 0$, $\delta = 1$,
   the continuous function $f(x) = 1 - 2\max(0, 1 - 200|x - \pi/2|)$ satisfies $|f(x)| \le 1$
   while its Filon error strictly exceeds $\pi$
   (`Papers.arxiv_2101_03372.printedFilonBound_counterexample`). The universal
   frequency-independent bound $\frac{9}{4}(b - a)\delta$ (following from $1 + \Lambda_2 = 9/4$
   via the triangle inequality) is proved in
   `Papers.arxiv_2101_03372.abs_filonShiftQuad_sub_integral_le`.
3. **Asymptotic coefficient $H(\theta)$ (Section 3, Eq. (9), `oscill_arxiv.tex:280`, and
   Section 4, Remark 4.0.3, `oscill_arxiv.tex:396–408`, `arXiv:2101.03372v1`)**: The printed
   expression
   $H(\theta) = \left|\frac{\sin\theta}{3\theta^2} + \frac{\sin\theta}{\theta^3} -
   \frac{\cos\theta}{\theta^4}\right|$ is nonnegative and diverges as $+\theta^{-4}$ (from the
   $-\cos\theta/\theta^4$ term inside the absolute value) when $\theta \to 0^+$ rather than
   remaining bounded on $(0, 1)$ (`Papers.arxiv_2101_03372.filonH_unbounded_near_zero`). The
   formalization proves an unconditional frequency-uniform $O(h_1^3)$ quadrature error bound
   $\frac{3}{2} M (b - a) h_1^3$ for $C^3$ integrands on an $r$-panel ($2r$-subinterval) composite
   Filon grid with node spacing $h_1 = (b - a)/(2r)$
   (`Papers.arxiv_2101_03372.abs_filonOscSinQuad_sub_integral_of_contDiff_three`,
   `Papers.arxiv_2101_03372.abs_filonOscCosQuad_sub_integral_of_contDiff_three`) and the resulting
   $O(h_1^6)$ mean-square position bound in
   `Papers.arxiv_2101_03372.remark1_smooth_filon_convergence`. Note that on each time step of
   length $h$, the Lean formalization's quadrature node spacing $h_1 = h/(2r)$ is half the
   $h_1 = h/r$ written in Remark 4.0.3.
4. **Spurious $\varepsilon$ factor, signs, and scaling in Theorem 4.0.2 (Eqs. (12)–(13)) and
   Remark 4.0.3 (Section 4, `oscill_arxiv.tex:326, 331, 341–391, 399–405`,
   `arXiv:2101.03372v1`)**:
   - Inside the proofs of Theorem 4.0.2 and Remark 4.0.3 (`oscill_arxiv.tex:341–359, 399–405`), the
     deterministic forcing sums $d_1, d_2, \hat{d}_1, \hat{d}_2$ carry a spurious factor
     $\varepsilon$ (causing the deterministic error to vanish erroneously at $\varepsilon = 0$;
     witnessed in `Papers.arxiv_2101_03372.printedDetForcing_spurious_eps_counterexample`), and
     the stochastic unrolling coefficients contain typographical signs/arguments in $s_1, s_2,
     \hat{s}_2$ (witnessed for $s_2$ in
     `Papers.arxiv_2101_03372.printedStochVelCoeff_sign_counterexample`; exact unrolling proved
     in `Papers.arxiv_2101_03372.detPositionForce_eq_sum_subintervals`,
     `Papers.arxiv_2101_03372.detVelocityForce_eq_sum_subintervals`, and
     `Papers.arxiv_2101_03372.fullyDiscrStateL2_eq_unrolled`).
   - In the statement of Theorem 4.0.2 (Eqs. (12)–(13), `oscill_arxiv.tex:326, 331`), the literal
     position bound $\mathbb{E}|X_n - X_{t_n}|^2 \le C h^2 + D \omega^{-2} h^4$ (with $D$
     independent of $h$) and velocity bound $\mathbb{E}|V_n - V_{t_n}|^2 \le (C + \delta^2 h^2)
     T^2$ (printed with a double plus sign `+ +`) fail when $\delta$ is held independent of $h$:
     on canonical Brownian motion (`stdWienerInfinitePi`),
     `Papers.arxiv_2101_03372.printedTheorem1_posBound_counterexample` and
     `Papers.arxiv_2101_03372.printedTheorem1_velBound_counterexample` refute both literal printed
     bounds for every step-size threshold $h_0 > 0$ and every choice of constants $C, D$.
   - The unconditional mean-square bounds
     $\mathbb{E}|X_n - X_{t_n}|^2 \le 8\omega^{-2} T\varepsilon^2 + \frac{81}{2}\omega^{-2}
     T^2\delta^2$ and $\mathbb{E}|V_n - V_{t_n}|^2 \le 8 T\varepsilon^2 + \frac{81}{2} T^2\delta^2$
     (obtained via the triangle inequality; $L^2$ orthogonality between the deterministic and
     centered stochastic error components would further halve both constants) are proved in
     `Papers.arxiv_2101_03372.theorem1_filon_ms_error`, and adding the natural mesh-refinement
     scaling $\delta \le K h^2$ recovers the $C h^2 + D\omega^{-2} h^4$ position rate in
     `Papers.arxiv_2101_03372.theorem1_filon_convergence`.

# Numerical Stability of Tangents and Adjoints of Implicit Functions (`arXiv:2106.08714v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Uwe Naumann, *Numerical Stability of Tangents and Adjoints of Implicit
Functions* (`arXiv:2106.08714v2`).

## Formalization Notes

The notes below record mathematical discrepancies and formalization scope restrictions
identified in the compiled LaTeX source of Uwe Naumann, *Numerical Stability of Tangents and
Adjoints of Implicit Functions* (`arXiv:2106.08714v2`, `paper.tex`, lines 1–544 up to
`\end{document}`), together with machine-checked counterexamples and formalizations in
`Papers.arxiv_2106_08714`.

### 1. Scalar Multiplication First-Order Relative Error Equality (Section 2.1, line 176)

- **Compiled claim (`arXiv:2106.08714v2`, `paper.tex` line 176)**: For scalar multiplication
  $z = x_1 \cdot x_2$, the paper writes the first-order relative error norm as an equality
  $$|\delta z| = \frac{|\Delta x_1 \cdot x_2 + x_1 \cdot \Delta x_2|}{|x_1 \cdot x_2|} = |\delta x_1| + |\delta x_2|.$$
- **Mathematical issue**: By the triangle inequality, $|\delta x_1 + \delta x_2| \le |\delta x_1| + |\delta x_2|$,
  with strict inequality whenever $\delta x_1$ and $\delta x_2$ are nonzero and have opposite signs.
- **Counterexample**: Formalized in
  [`Papers.arxiv_2106_08714.erratum1_scalarMul_eq_counterexample`](Papers/arxiv_2106_08714/Prerequisites.lean) with
  $x_1 = 1$, $x_2 = 1$, $\Delta x_1 = 1$, and $\Delta x_2 = -1$, where
  $|\delta z| = |1 + (-1)| = 0 \ne 2 = |\delta x_1| + |\delta x_2|$.
- **Formalization**: Formalized in
  [`Papers.arxiv_2106_08714.scalarMul_relErrorNorm_le`](Papers/arxiv_2106_08714/Prerequisites.lean), proving the sharp
  upper bound $|\delta z| \le |\delta x_1| + |\delta x_2|$ for all $x_1, x_2 \ne 0$.

### 2. Omitted Minus Signs in Nonlinear State-Perturbation Equations (Section 3.2, lines 387, 398, 419, and 435–436)

- **Compiled claim (`arXiv:2106.08714v2`, `paper.tex` lines 387, 398, 419, and 435–436)**:
  Differentiating the tangent equation $R_x \dot{x} + R_p \dot{p} = 0$ and the adjoint equations
  $R_x^T z = -\bar{x}$, $\bar{p} = R_p^T z$ with respect to the primal state $x$ at fixed
  $(p, \dot{p}, \bar{x})$, the paper writes:
  - Line 387: $\Delta \dot{x} = R_x^{-1} \cdot (\Delta R_x \cdot \dot{x} + \Delta R_p \cdot \dot{p})$
  - Line 398: $\Delta \dot{x} \approx R_x^{-1} \cdot (\Delta \dot{R}_x + \Delta \dot{R}_p) \cdot \Delta x$
  - Line 419: $\Delta z = R_x^{-T} \cdot \Delta R_x^T \cdot z$
  - Lines 435–436: $\Delta \bar{p} = \Delta R_p^T \cdot z + R_p^T \cdot R_x^{-T} \cdot \Delta R_x^T \cdot z$ (yielding $(\Delta \bar{R}_p + R_p^T \cdot R_x^{-T} \cdot \Delta \bar{R}_x) \cdot \Delta x$)
- **Mathematical issue**: Differentiating $R_x(x, p)\,\dot{x}(x) + R_p(x, p)\,\dot{p} = 0$ with
  respect to $x$ gives
  $$(R_{x,x} \cdot \Delta x)\,\dot{x} + R_x\,\Delta \dot{x} + (R_{p,x} \cdot \Delta x)\,\dot{p} = 0,$$
  so moving the second-derivative contraction terms of the residual $R$ to the right-hand side
  introduces a minus sign:
  $$R_x\,\Delta \dot{x} = -(\Delta \dot{R}_x + \Delta \dot{R}_p)\,\Delta x, \qquad \Delta \dot{x} = -R_x^{-1}\,(\Delta \dot{R}_x + \Delta \dot{R}_p)\,\Delta x.$$
  Likewise, differentiating $R_x(x, p)^T z(x) = -\bar{x}$ and $\bar{p}(x) = R_p(x, p)^T z(x)$ with
  respect to $x$ yields
  $$\Delta z = -R_x^{-T}\,\Delta \bar{R}_x\,\Delta x, \qquad \Delta \bar{p} = (\Delta \bar{R}_p - R_p^T R_x^{-T}\,\Delta \bar{R}_x)\,\Delta x.$$
  In $\Delta \dot{x}$ and $\Delta z$ this is a global sign, whereas in $\Delta \bar{p}$ it is a
  relative sign between $\Delta \bar{R}_p$ and $R_p^T R_x^{-T} \Delta \bar{R}_x$, which changes the
  actual norm $\|\Delta \bar{p}\|$ (for instance, $|1/2| \ne |3/2|$ in the witness below) while
  leaving the triangle-inequality upper bound in Equations `(3.10)` and `(3.11)` unchanged.
- **Counterexample**: Formalized in
  [`Papers.arxiv_2106_08714.erratum2_nonlinear_sign_counterexample`](Papers/arxiv_2106_08714/StatePerturbation.lean) on
  $\mathbb{R}^2 \times \mathbb{R}^2$ using the smooth residual
  $R(x, p) = (\tfrac{1}{2} x_0^2 + x_0 p_0 - \tfrac{3}{2},\; x_1)$ at the primal root
  $x = (1, 0)$, $p = (1, 0)$ (so $R(x, p) = 0$ and $\det R_x(x, p) = 2 \ne 0$) with
  $\dot{p} = (1, 0)$, $\bar{x} = (-2, 0)$, and $\Delta x = (1, 0)$, where the exact first-order
  tangent perturbation has first coordinate $-1/4 \ne 1/4$ (refuting lines 387/398), the auxiliary
  adjoint perturbation has first coordinate $-1/2 \ne 1/2$ (refuting line 419), and the adjoint
  perturbation has first coordinate $1/2 \ne 3/2$ and norm $1/2 \ne 3/2$ (refuting lines 435–436).
- **Formalization**: Formalized in
  [`Papers.arxiv_2106_08714.hasFDerivAt_symTangent_state`](Papers/arxiv_2106_08714/StatePerturbation.lean),
  [`Papers.arxiv_2106_08714.hasFDerivAt_symAdjointAux_state`](Papers/arxiv_2106_08714/StatePerturbation.lean), and
  [`Papers.arxiv_2106_08714.hasFDerivAt_symAdjoint_state`](Papers/arxiv_2106_08714/StatePerturbation.lean), and paired with
  the linear perturbation operators
  [`Papers.arxiv_2106_08714.symTangentStateLinearDelta_eq_fderiv`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
  [`Papers.arxiv_2106_08714.symAdjointAuxStateLinearDelta_eq_fderiv`](Papers/arxiv_2106_08714/NonlinearSystems.lean), and
  [`Papers.arxiv_2106_08714.symAdjointStateLinearDelta_eq_fderiv`](Papers/arxiv_2106_08714/NonlinearSystems.lean).

### 3. Full Linear Tangent Relative Error Identity Requires $\dot{b} = 0$ (Section 3.1, lines 337 and 352–353)

- **Compiled claim (`arXiv:2106.08714v2`, `paper.tex` lines 337 and 352–353)**: For error-free
  $A$ and $\dot{b}$, the paper deduces from $\Delta \dot{x} = \Delta \dot{x}_A$ that the relative
  errors satisfy $\delta \dot{x} = \delta \dot{x}_A$, and concludes from Eq. `(3.7)` that low
  condition numbers $\kappa(A)$ and $\kappa(\dot{A})$ ensure stability of tangent linear systems.
- **Mathematical issue**: While the absolute perturbations agree ($\Delta \dot{x} = \Delta \dot{x}_A$),
  the denominators differ when $\dot{b} \ne 0$: $\|\dot{x}\| = \|\dot{x}_A + \dot{x}_b\|$ whereas
  $\|\dot{x}_A\|$ appears in $\|\delta \dot{x}_A\|$. Whenever $\dot{x}_A + \dot{x}_b$ suffers
  cancellation (even with $A = \dot{A} = I$, so $\kappa_2(A) = \kappa_2(\dot{A}) = 1$), $\|\delta \dot{x}\|$
  can be arbitrarily large while $\|\delta \dot{x}_A\| = \|\delta x\|$.
- **Formalization**: Formalized in
  [`Papers.arxiv_2106_08714.linSysTangent_sub_eq`](Papers/arxiv_2106_08714/LinearSystems.lean) (unconditional absolute
  identity $\Delta \dot{x} = \Delta \dot{x}_A$),
  [`Papers.arxiv_2106_08714.linSysTangent_relErrorNorm_le`](Papers/arxiv_2106_08714/LinearSystems.lean) and
  [`Papers.arxiv_2106_08714.linSysTangent_relErrorWith_le`](Papers/arxiv_2106_08714/LinearSystems.lean) (unconditional
  relative error bounds retaining the exact scale ratio $\|\dot{x}_A\| / \|\dot{x}\|$), and rescued
  for exact $\delta \dot{x} = \delta \dot{x}_A$ in
  [`Papers.arxiv_2106_08714.linSysTangent_relErrorNorm_eq_of_bdot_eq_zero`](Papers/arxiv_2106_08714/LinearSystems.lean),
  [`Papers.arxiv_2106_08714.linSysTangent_relErrorNorm_le_of_bdot_eq_zero`](Papers/arxiv_2106_08714/LinearSystems.lean), and
  the arbitrary-submultiplicative-norm theorem
  [`Papers.arxiv_2106_08714.linSysTangent_relErrorWith_le_of_bdot_eq_zero`](Papers/arxiv_2106_08714/LinearSystems.lean)
  under the explicit restriction $\dot{b} = 0$.
- **Counterexample**: Formalized in
  [`Papers.arxiv_2106_08714.erratum_linSysTangent_bdot_ne_zero_counterexample`](Papers/arxiv_2106_08714/LinearSystems.lean):
  for any target amplification $M > 1$ on $\mathbb{R}^1$ with $A = \dot{A} = [[1]]$
  ($\kappa_2(A) = \kappa_2(\dot{A}) = 1$), $x = 1$, $\Delta x = 1$, and $\dot{b} = 1 + M^{-1}$,
  we have $\delta \dot{x} \ne \delta \dot{x}_A$ and
  $\|\delta \dot{x}\| = M > 1 = \kappa_2(A)\,\kappa_2(\dot{A})\,\|\delta x\|$.

### 4. Scale-Coupling and Square-Dimension Restrictions in Nonlinear and Convex Condition-Number Bounds (Sections 3.2–3.3, Eqs. (3.10)–(3.13) and line 423)

- **Compiled claim (`arXiv:2106.08714v2`, `paper.tex` Eqs. `(3.10)`, `(3.11)`, `(3.12)`, `(3.13)`, and line 423)**:
  The paper states condition-number product bounds for nonlinear tangents `(3.10)`, auxiliary
  adjoints (line 423), nonlinear adjoints `(3.11)`, convex objective tangents `(3.12)`, and convex
  objective adjoints `(3.13)` solely in terms of matrix condition numbers $\kappa(\cdot)$ and
  $\|\delta x\|$, concluding that low condition numbers of the first, second, and (for objectives)
  third derivatives ensure numerical stability.
- **Mathematical issue**:
  1. *Missing scale ratios*: Converting absolute perturbation bounds in $\|\Delta x\| = \|x\|\,\|\delta x\|$
     into relative error bounds in $\|\delta \dot{x}\| = \|\Delta \dot{x}\| / \|\dot{x}\|$,
     $\|\delta z\| = \|\Delta z\| / \|z\|$, and $\|\delta \bar{p}\| = \|\Delta \bar{p}\| / \|\bar{p}\|$
     introduces the primal-to-derivative scale ratios $\|x\|/\|\dot{x}\|$, $\|x\|/\|z\|$, and
     $\|x\|/\|\bar{p}\|$. Without scale-coupling hypotheses, all five bounds fail simultaneously even
     in 1D ($n = m = 1$) on a globally strictly convex objective with all relevant condition numbers
     equal to $1$.
  2. *Square dimension for adjoints*: Equations `(3.11)` and `(3.13)` write $\kappa(R_p)$,
     $\kappa(f_{x,p})$, $\kappa(\Delta \bar{R}_p)$, and $\kappa(\Delta \bar{f}_{x,p})$, which
     with the square-matrix condition number $\kappa(M) = \|M\|\,\|M^{-1}\|$ are only defined when
     $m = n$.
- **Counterexample**: Formalized in
  [`Papers.arxiv_2106_08714.erratum_nonlinear_cond_counterexample`](Papers/arxiv_2106_08714/NonlinearCounterexample.lean)
  on $\mathbb{R}^1 \times \mathbb{R}^1$ using the globally strictly convex polynomial objective
  $f(x, p) = \tfrac{1}{12}(x - 9)^4 + \tfrac{1}{2} p (x - 9)^2 - \tfrac{7}{3} x$ at
  $(x_0, p_0) = (10, 2)$ with $\dot{p} = 1$, $\bar{x} = 1$, and $\Delta x = 1$. Every first-,
  second-, and third-derivative matrix equals a nonzero $1 \times 1$ matrix with condition number
  $\kappa_2 = 1$, yet all five unguarded condition-number bounds fail strictly
  ($\tfrac{1}{10} < \tfrac{1}{3}$ for `(3.10)`/`(3.12)`, $\tfrac{1}{10} < \tfrac{2}{3}$ for line
  423, and $\tfrac{1}{5} < \tfrac{1}{3}$ for `(3.11)`/`(3.13)`).
- **Formalization**:
  - Unconditional operator-norm bounds retaining the exact scale factors are proved both for the
    $L^2$ norm (`*_relErrorNorm_le`) and for arbitrary submultiplicative norms (`*_relErrorWith_le`) in
    [`Papers.arxiv_2106_08714.symTangentStateLinearDelta_relErrorNorm_le`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
    [`Papers.arxiv_2106_08714.symAdjointAuxStateLinearDelta_relErrorNorm_le`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
    [`Papers.arxiv_2106_08714.symAdjointStateLinearDelta_relErrorNorm_le`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
    [`Papers.arxiv_2106_08714.objSymTangentStateLinearDelta_relErrorNorm_le`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
    [`Papers.arxiv_2106_08714.objSymAdjointStateLinearDelta_relErrorNorm_le`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
    and their `*_relErrorWith_le` counterparts in
    [`Papers/arxiv_2106_08714/NonlinearSystems.lean`](Papers/arxiv_2106_08714/NonlinearSystems.lean).
  - The condition-number product bounds `(3.10)`, line 423, `(3.11)`, `(3.12)`, and `(3.13)` are
    rescued both in `Matrix.l2CondNumber` (`*_relErrorNorm_le_cond`) and for arbitrary
    submultiplicative norms (`*_relErrorWith_le_cond`) in
    [`Papers.arxiv_2106_08714.symTangentStateLinearDelta_relErrorNorm_le_cond`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
    [`Papers.arxiv_2106_08714.symAdjointAuxStateLinearDelta_relErrorNorm_le_cond`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
    [`Papers.arxiv_2106_08714.symAdjointStateLinearDelta_relErrorNorm_le_cond`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
    [`Papers.arxiv_2106_08714.objSymTangentStateLinearDelta_relErrorNorm_le_cond`](Papers/arxiv_2106_08714/NonlinearSystems.lean),
    and
    [`Papers.arxiv_2106_08714.objSymAdjointStateLinearDelta_relErrorNorm_le_cond`](Papers/arxiv_2106_08714/NonlinearSystems.lean)
    under explicit scale-coupling hypotheses (`hscale`, `hscaleP`, `hscaleX`) and, for `(3.11)`
    and `(3.13)`, the square-dimension restriction $m = n$.

## Source & Attribution

- **Title**: *Numerical Stability of Tangents and Adjoints of Implicit Functions*
- **Author(s)**: Uwe Naumann
- **Copyright**: Copyright © 2021 Uwe Naumann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.08714 (`arXiv:2106.08714v2`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

When an implicit function $F : \mathbb{R}^m \to \mathbb{R}^n$ defined by a residual equation
$R(F(p), p) = 0$ is evaluated approximately by a numerical solver $S(p) = x + \Delta x$, symbolic
tangents $\dot{x} = -R_x^{-1} R_p \dot{p}$ and symbolic adjoints $\bar{p} = -R_p^T R_x^{-T} \bar{x}$
evaluated at the approximate primal state $x + \Delta x$ inherit perturbations from $\Delta x$.

This formalization covers all mathematical definitions, derivations, relative error bounds, and
sharpness witnesses in `paper.tex` (`arXiv:2106.08714v2`, lines
1–544 up to `\end{document}`):

1. **First-Order Error Analysis & Linear Conditioning (Sections 1–2)**: Relative error norms
   $\|\delta x\| = \|\Delta x\| / \|x\|$ (and general `relErrorWith`, `condWith`), Fréchet
   first-order Taylor models with $O(\|\Delta p\|^2)$ $C^2$ remainders, stability of
   scalar/Hadamard/outer products, cancellation instability of addition, subtraction, and inner
   products, and condition-number relative error bounds
   $\|\delta y\| \le \kappa(M)\,\|\delta x\|$ and $\|\delta x\| \le \kappa(A)\,\|\delta b\|$
   for matrix-vector products and linear systems in arbitrary submultiplicative norms, $L^\infty$,
   and $L^2$.
2. **Implicit Function Differential Calculus & State Perturbations (Sections 1 & 3.2)**: Jacobian
   blocks $R_x, R_p$, $C^2$ implicit function existence, symbolic tangent and adjoint equations,
   second-derivative tensor contractions $\Delta \dot{R}_x, \Delta \dot{R}_p, \Delta \bar{R}_x,
   \Delta \bar{R}_p$, and exact Fréchet derivatives of symbolic tangents and adjoints with respect
   to the primal state $x$.
3. **Systems of Linear Equations (Section 3.1)**: Tangent linear systems $A \dot{x}_b = \dot{b}$
   and $A \dot{x}_A = -\dot{A} x$, the condition-number product bound
   $\|\delta \dot{x}_A\| \le \kappa(A)\,\kappa(\dot{A})\,\|\delta x\|$ in arbitrary
   submultiplicative norms and $L^2$ with an explicit `Fin 2` sharpness realization, and the
   **unconditional stability** of adjoint linear systems $A^T \bar{b} = \bar{x}$,
   $\bar{A} = -\bar{b} x^T$, where $\|\delta \bar{A}\| = \|\delta x\|$ with amplification factor $1$
   independent of $\kappa(A)$ in $L^2$ and any outer-product-compatible norm.
4. **Systems of Nonlinear Equations & Convex Unconstrained Objectives (Sections 3.2–3.3)**:
   First-order state-perturbation linear operators and $C^2$ solver perturbation bounds for
   symbolic tangents and adjoints, condition-number product bounds under scale normalization in
   arbitrary submultiplicative norms and $L^2$, specialization to the optimality residual
   $R_{\mathrm{obj}}(x, p) = \nabla_x f(x, p)$ with Hessian symmetry and third-derivative
   contraction identity $\Delta \bar{f}_{x,x} = \Delta \dot{f}_{x,x}$, a globally convex `Fin 2`
   witness, and a `Fin 1` counterexample demonstrating necessity of scale normalization.

## Module Map

All declarations live in `namespace Papers.arxiv_2106_08714` across the following modules under
[`Papers/arxiv_2106_08714/`](Papers/arxiv_2106_08714/):

- [`Papers/arxiv_2106_08714/Prerequisites.lean`](Papers/arxiv_2106_08714/Prerequisites.lean): Relative error norms,
  first-order Taylor models, elementary operation stability/instability, and general-norm,
  `Matrix.linftyCondNumber`, and `Matrix.l2CondNumber` bounds for matrix-vector multiplication and
  linear solves (Sections 1–2).
- [`Papers/arxiv_2106_08714/ImplicitCalculus.lean`](Papers/arxiv_2106_08714/ImplicitCalculus.lean): Residual Jacobians,
  $C^2$ implicit differentiation, symbolic tangents and adjoints, and second-derivative contraction
  matrices (Sections 1 & 3.2).
- [`Papers/arxiv_2106_08714/StatePerturbation.lean`](Papers/arxiv_2106_08714/StatePerturbation.lean): Matrix representations
  and Fréchet derivatives with respect to the primal state $x$ for symbolic tangents and adjoints
  (Section 3.2).
- [`Papers/arxiv_2106_08714/ConvexObjectiveCalculus.lean`](Papers/arxiv_2106_08714/ConvexObjectiveCalculus.lean): Partial
  gradients, Hessian blocks, convex global optimality equivalence, Hessian symmetry, and
  third-derivative Hessian contractions (Section 3.3).
- [`Papers/arxiv_2106_08714/LinearSystems.lean`](Papers/arxiv_2106_08714/LinearSystems.lean): Tangent linear system
  conditioning bounds (general-norm and $L^2$) with `Fin 2` sharpness, $\dot{b} \ne 0$
  counterexample, and unconditional stability of adjoint linear systems (Section 3.1).
- [`Papers/arxiv_2106_08714/NonlinearSystems.lean`](Papers/arxiv_2106_08714/NonlinearSystems.lean): Nonlinear tangent and
  adjoint error bounds (general-norm and $L^2$), $C^2$ solver remainder bounds, convex objective
  specialization, and a globally convex `Fin 2` witness (Sections 3.2–3.3).
- [`Papers/arxiv_2106_08714/NonlinearCounterexample.lean`](Papers/arxiv_2106_08714/NonlinearCounterexample.lean): Concrete
  `Fin 1` globally strictly convex counterexample showing necessity of the scale-coupling
  hypotheses in Eqs. `(3.10)`–`(3.13)` and line 423 (Sections 3.2–3.3).

## Scope

- **Scope**: Covers the complete compiled paper (`paper.tex` lines
  1–544 up to `\end{document}`). Uncompiled draft notes after `\end{document}` (lines 545–1672) are
  excluded. Compiled mathematical discrepancies in `arXiv:2106.08714v2` (sign omissions, equality
  vs. triangle inequality, and unguarded $\dot{b} = 0$, scale-ratio, and square-dimension
  assumptions) are documented with formal counterexamples and amended theorems in
  `## Formalization Notes`.

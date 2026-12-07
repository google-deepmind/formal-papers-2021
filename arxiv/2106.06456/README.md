# Limit Cycle Analysis of 3-D Nonlinear Systems (`arXiv:2106.06456v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Limit Cycle Analysis of 3-D Nonlinear systems* by Souma Mazumdar, Premashis
Kumar, and Gautam Gangopadhyay (`arXiv:2106.06456v1`).

## Formalization Notes

Source audited: Souma Mazumdar, Premashis Kumar, and Gautam Gangopadhyay, *"Limit Cycle Analysis of
3-D Nonlinear systems"*, `arXiv:2106.06456v1` (`Limit_Cycle_Analysis_of_3-D_Nonlinear_Systems.tex`,
submitted 2021-06-11).

Three localized typographical discrepancies in displayed equations of `arXiv:2106.06456v1` were
identified during formalization. Each item below cites the compiled source location in
`arXiv:2106.06456v1`, explains the mathematical discrepancy, points to a compiling counterexample on
genuine parameters satisfying the paper's standing assumptions, and cites the amended theorem.

---

### 1. Subsection 2.1, Equations (5) and (8): Omitted Velocity Factor $y$ on $-F(x, y)y$

- **Compiled source location (`arXiv:2106.06456v1`)**: Subsection 2.1 (*Limit Cycle Manifold*),
  `Limit_Cycle_Analysis_of_3-D_Nonlinear_Systems.tex`, lines 146–158 (Equation (5)) and
  lines 172–176 (Equation (8), immediately after Equation (7), $\dot{z} - \frac{\partial h}{\partial
  x}\dot{x} - \frac{\partial h}{\partial y}\dot{y} = 0$).
- **Note**: Equation (4) (lines 138–144) introduces the three-dimensional Liénard system with
  second component $\dot{y} = ky - x - F(x, y)y$ and standing condition $F(0, 0) = 0$ (line 135). In
  rewriting this system in matrix form in Equation (5) (line 155) and substituting $\dot{y}$ into
  Equation (7) to obtain Equation (8) (line 174), the nonlinear damping term is written $-F(x, y)$
  rather than $-F(x, y)y$. If $-F(x, y)$ were used without the factor $y$, a smooth damping
  function satisfying all six Burton--Graef conditions of Section 2 and $F(0, 0) = 0$ with nonzero
  linear term (such as $F(x, y) = x^2 + x$ at $k = 1$, where $F_{\mathrm{tot}}(x, y) = x^2 + x -
  1$) would contribute nonvanishing quadratic terms $-(2a_2 y + a_1 x) F(x, y)$ at $(0, 0)$,
  affecting the passage to Equation (9) (``, lines 178–182). Retaining
  the true Liénard damping term $-F(x, y)y$ from Equation (4) makes $(2a_2 y + a_1 x)(-F(x, y)y) =
  \mathcal{O}(\|(x, y)\|^3)$ automatically for every differentiable $F$ satisfying $F(0, 0) = 0$.
- **Counterexample in Lean**: `Papers.arxiv_2106_06456.not_isBigO_cube_omitted_y_factor_lienard` in
  `Papers/arxiv_2106_06456/LienardManifold.lean` (at $k = 1 > 0$, $\lambda = 1 > 0$,
  $F(x, y) = x^2 + x$ with $F(0, 0) = 0$ and `IsBurtonGraefLienard (fun p ↦ (p.1^2 + p.1) - 1) id`
  verified with $x_0 = 2, M = 2, x_1 = 6$, $f_1 = f_2 = 0$, and $f_3(x, y, z) = xy$).
- **Amended statement in Lean**: `Papers.arxiv_2106_06456.coupledLienardField`,
  `Papers.arxiv_2106_06456.lienardInvarianceResidual_sub_zero_damping_isBigO_cube`,
  `Papers.arxiv_2106_06456.lienardInvarianceResidual_isBigO_cube_iff`, and
  `Papers.arxiv_2106_06456.isBigO_cube_repaired_lienard_special` in
  `Papers/arxiv_2106_06456/LienardManifold.lean`.

---

### 2. Section 3, Equation (32): Subscript Typo $-e_0$ for $-e_3$ in the Numerator of $a_0$

- **Compiled source location (`arXiv:2106.06456v1`)**: Section 3 (*Limit Cycle Manifold Analysis*),
  `Limit_Cycle_Analysis_of_3-D_Nonlinear_Systems.tex`, lines 349–355 (first line of Equation (32),
  line 351).
- **Note**: Solving the $3 \times 3$ quadratic jet system on lines 342–347 (Equation (31))
  yields
  \[
    a_0 = \frac{e_0(\lambda + 2\gamma) + \frac{2(e_0 + e_1)}{\lambda + 2\gamma} - e_3}
      {\lambda(\lambda + 2\gamma) + 2\gamma(\lambda + 2\gamma) + 4}.
  \]
  On line 351, the final term in the numerator is printed as $-e_0$ instead of $-e_3$. Under the
  paper's immediately following specialization $e_0 = e_1 = 0, e_3 = 1$ (line 356), the printed
  $-e_0$ expression gives $a_0 = 0$, which neither satisfies Equation (31) nor agrees with the
  paper's own Equation (33) on line 359 ($a_0 = -1 / [\lambda(\lambda + 2\gamma) +
  2\gamma(\lambda + 2\gamma) + 4]$).
- **Counterexample in Lean**: `Papers.arxiv_2106_06456.not_exists_coupledJet_of_sub_e0_zero_zero_one` in
  `Papers/arxiv_2106_06456/LambdaOmegaManifold.lean` (at $\gamma = 1 > 0$, $\lambda = 1 > 0$,
  $e_0 = 0$, $e_1 = 0$, $e_3 = 1$, where the printed formula evaluates to $0$ while the unique
  solution of Equation (31) has $a_0 = -1/13$).
- **Amended statement in Lean**: `Papers.arxiv_2106_06456.coupledCoeffA0`, `Papers.arxiv_2106_06456.coupledJet_eq_iff_coeffs`,
  and `Papers.arxiv_2106_06456.coupledCoeffA0_zero_zero_one` in
  `Papers/arxiv_2106_06456/LambdaOmegaManifold.lean`.

---

### 3. Section 3, Equation (37): Extraneous Factor of $2$ in the Denominator of the $4\theta$ Form

- **Compiled source location (`arXiv:2106.06456v1`)**: Section 3 (*Limit Cycle Manifold Analysis*),
  `Limit_Cycle_Analysis_of_3-D_Nonlinear_Systems.tex`, lines 386–391 (second line of Equation (37),
  line 389).
- **Note**: Expanding the double-angle radial velocity on line 388,
  \[
    \dot{R} = (\gamma - R^2)R + R\sin 2\theta \left[
      \frac{-R^2 \cos 2\theta + (\lambda + 2\gamma)\frac{R^2 \sin 2\theta}{2}}
        {\lambda(\lambda + 2\gamma) + 2\gamma(\lambda + 2\gamma) + 4}
    \right],
  \]
  via $\sin 2\theta \cos 2\theta = \frac{1}{2}\sin 4\theta$ and
  $\sin^2 2\theta = \frac{1 - \cos 4\theta}{2}$ gives the numerator
  $-\frac{\sin 4\theta}{2} - \frac{\lambda + 2\gamma}{4}\cos 4\theta + \frac{\lambda + 2\gamma}{4}$
  over the unchanged denominator $\lambda(\lambda + 2\gamma) + 2\gamma(\lambda + 2\gamma) + 4$. On
  line 389, an extraneous factor of $2$ is printed in the denominator
  $2[\lambda(\lambda + 2\gamma) + 2\gamma(\lambda + 2\gamma) + 4]$; the paper subsequently drops
  this extraneous factor in Equation (39) (``, line 409) and all downstream
  formulas.
- **Counterexample in Lean**: `Papers.arxiv_2106_06456.reducedRadialVel_pi_div_four_ne_two_mul_coupledDenom` in
  `Papers/arxiv_2106_06456/LambdaOmegaManifold.lean` (at $\gamma = 1 > 0$, $\lambda = 1 > 0$,
  $R = 1 > 0$, $\theta = \pi / 4$, where the polar radial velocity equals $3/26$ while the line 389
  expression with $2[\cdots]$ in the denominator equals $3/52$).
- **Amended statement in Lean**: `Papers.arxiv_2106_06456.reducedRadialVel_eq_four_theta` in
  `Papers/arxiv_2106_06456/LambdaOmegaManifold.lean`.

## Source & Attribution

- **Title**: *Limit Cycle Analysis of 3-D Nonlinear systems*
- **Authors**: Souma Mazumdar, Premashis Kumar, and Gautam Gangopadhyay (S. N. Bose National
  Centre for Basic Sciences, Kolkata)
- **Source**: [https://arxiv.org/abs/2106.06456](https://arxiv.org/abs/2106.06456) — formalized
  from version `arXiv:2106.06456v1` (submitted 2021-06-11)
- **Copyright**: Copyright © 2021 Souma Mazumdar, Premashis Kumar, and Gautam Gangopadhyay
  (retained under the Creative Commons Attribution 4.0 International license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work is licensed "as-is" and provided without
  warranties of any kind, as set forth in Section 5 of `CC BY 4.0`
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2106_06456.lean` and
  `Papers/arxiv_2106_06456/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from `arXiv:2106.06456v1`, translating its mathematical
  definitions, derivations, and equations into machine-checked Lean 4 statements and proofs. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2106_06456` and its supporting
`PaperLib.Dynamics.LimitCycle.{Polar,Lienard,QuadraticManifold}` foundations are proved **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero megatheorems** and
**zero open-conjecture hypotheses**:

- **Invariant-manifold jet calculus**: Following the paper's quadratic expansion
  $z = h(x, y) = a_0 x^2 + a_1 xy + a_2 y^2 + \mathcal{O}(3)$ along the invariance partial
  differential equation $\dot{z} - \frac{\partial h}{\partial x}\dot{x} -
  \frac{\partial h}{\partial y}\dot{y} = 0$, both three-dimensional systems (coupled Liénard in
  Section 2.1 and coupled $\lambda\text{--}\omega$ in Section 3) are modeled on genuine autonomous
  vector fields over `(ℝ × ℝ) × ℝ`, and cubic-order tangency
  `invarianceDefect = O(‖(x, y)‖ ^ 3)` at the origin is proved equivalent to the paper's $3 \times
  3$ algebraic jet equations and their closed-form solutions.
- **Polar kinematics and first-order angular averaging**: On the reduced planar vector field
  `Papers.arxiv_2106_06456.reducedLimitCycleField` and on the planar Van der Pol vector field
  `Dynamics.vanDerPolField`, radial and angular velocities are defined as genuine orthogonal polar
  projections along $(R\cos\theta, R\sin\theta)$, and the mean limit-cycle amplitude $R'_0$,
  asymptotic angular velocity $\dot{\bar{\theta}}$, rotation period $T = 2\pi / \dot{\bar{\theta}}$,
  and Van der Pol amplitude $R_0 = 2$ are derived via $2\pi$-phase Lebesgue interval integration
  `(2π)⁻¹ ∫₀^{2π} ... dθ` (as well as quarter-turn opposite-extremum symmetry for $R'_0$).
- **Numerical plot properties proved analytically**: For Figures 2 and 3 (Section 3.3), the
  uncoupled benchmark radii $\gamma \in \{4, 9, 16, 25\} \mapsto R_0 \in \{2, 3, 4, 5\}$, the
  second-decimal-place increment bound $2 < R'_0(4, \lambda) < 2 + 4/100$ for $\lambda > 0$, and
  strict monotone decrease of $R'_0(\gamma, \lambda)$ with respect to $\lambda$ on
  $[2 - 2\gamma, \infty)$ (hence on $(0, \infty)$ at $\gamma = 4$) are established analytically.

## Section-to-Module Mapping

| Paper section (`arXiv:2106.06456v1`) | Lean module | Key formalized results |
|:--- |:--- |:--- |
| Reusable foundations | `PaperLib/Dynamics/LimitCycle/{Polar,Lienard,QuadraticManifold}.lean` | Polar--Cartesian ODE equivalence, $\lambda\text{--}\omega$ and Stuart--Landau global radial attraction, harmonic $2\pi$-phase averages, generalized Liénard & Burton--Graef conditions, Van der Pol verification, general $3 \times 3$ Sylvester quadratic manifold jet calculus |
| Section 2 & Subsection 2.1 (Eqs. (1)–(17)) | `Papers/arxiv_2106_06456/LienardManifold.lean` | Planar/second-order Liénard equivalence, conservative center (`k = 0`) vs. Lyapunov-unstable origin (`k > 0`) dichotomy, 3-D coupled Liénard invariance residual, `O(‖p‖^3)` equivalence under `F(0, 0) = 0`, closed-form coefficients `(a₀, a₁, a₂)`, center-manifold limit as `k → 0⁺`, strict separation for `k > 0` |
| Section 3 (Eqs. (18)–(42)) | `Papers/arxiv_2106_06456/LambdaOmegaManifold.lean` | Uncoupled radius $R_0 = \sqrt{\gamma}$, 3-D coupled $\lambda\text{--}\omega$ quadratic manifold over $(\lambda + 2\gamma)^2 + 4$, reduced planar field and polar $(\dot{R}, \dot{\theta})$ reductions, $\pi/4$ harmonic negation, cubic radial balance equivalences, modified radius $R'_0$, strict increment $\sqrt{\gamma} < R'_0$ (`γ > 0, λ > 0`), decoupling limit $R'_0 \to \sqrt{\gamma}$ as $\lambda \to +\infty$ |
| Subsections 3.1–3.3 & Section 4 (Eqs. (43)–(52)) | `Papers/arxiv_2106_06456/AsymptoticsExamples.lean` | Phase-averaged angular velocity $\dot{\bar{\theta}} \in (0, 1)$, elongated rotation period $T = 2\pi / \dot{\bar{\theta}} > 2\pi$, minimal angular period $\pi/2$ and $4$ radial oscillations per $2\pi$ cycle, Van der Pol polar radial velocity and averaged amplitude $\bar{r} = 2$ ($\gamma = 4$), coupled $\gamma = 4$ bounds and strict $\lambda$-antotonicity, joint synthesis `Papers.arxiv_2106_06456.coupledVanDerPol_intended_domain_synthesis` |
| Paper root module | `Papers/arxiv_2106_06456.lean` | Re-exports all three paper modules |

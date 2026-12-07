# Formalization of `arXiv:2101.09519v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dang Quang A and Dang Quang Long, *"A unified approach to study the existence and numerical solution of functional differential equation"* (`arXiv:2101.09519v1`).

## Formalization Notes

The following discrepancies in the compiled LaTeX source (`Preprint_Paper2.tex`, `arXiv:2101.09519v1`) were identified during formalization:

1. **Section 1 (`\eqref{eq:3}`–`\eqref{eq:4}`, lines 108–132): Rank-3 coefficient condition vs. non-resonance**
   - **Source statement**: The preprint states the well-posedness condition on the two-point boundary conditions $B_1[u] = b_1, B_2[u] = b_2, B_3[u] = b_3$ solely as $\mathrm{Rank}(M_{\mathrm{coeff}}) = 3$, where $M_{\mathrm{coeff}}$ is the $3 \times 6$ matrix of boundary coefficients at $0$ and the right endpoint.
   - **Note**: Full row rank $3$ of the $3 \times 6$ coefficient matrix is necessary (`ODE.ThirdOrderBVP.rank_coeffMatrix_eq_three_of_isNonresonant`) but not sufficient for invertibility of the $3 \times 3$ collocation matrix on quadratic polynomials $\mathrm{span}\{1, t, t^2/2\}$ or uniqueness of the homogeneous BVP $u''' = 0$, $B[u] = 0$. For example, the boundary conditions $u'(0) = 0, u''(0) = 0, u'(1) = 0$ on $[0, 1]$ have $\mathrm{Rank}(M_{\mathrm{coeff}}) = 3$, yet every constant function $u(t) = c$ solves the homogeneous BVP (`Papers.arxiv_2101_09519.rank_coeffMatrix_bcTypeOne_resonant` and `Papers.arxiv_2101_09519.infinite_solutions_resonantRankThreeBC` in [Defs.lean](Papers/arxiv_2101_09519/Defs.lean)).
   - **Formalization resolution**: Theorems in the formalization assume `ODE.ThirdOrderBVP.IsNonresonant B a` (invertibility of the $3 \times 3$ collocation matrix on $[0, a]$).

2. **Sections 1–3 (`\eqref{eq:3}`–`\eqref{eq:4}`, `\eqref{eq:6}`, `\eqref{eq:10}`, `\eqref{iter2c}`, lines 112–254): Right endpoint `1` vs. general `a`**
   - **Source statement**: While the differential equation is posed on $[0, a]$ (`\eqref{eq:2}`, `\eqref{eq:8}`, `\eqref{eq:11}`), several displayed formulas (`\eqref{eq:3}`–`\eqref{eq:4}`, `\eqref{eq:6}`, `\eqref{eq:10}`, and the second line of `\eqref{iter2c}`) write endpoint or upper integration limit `1` in place of `a`.
   - **Formalization resolution**: All definitions and theorems use the general interval $[0, a]$ consistently.

3. **Section 4, Example 1 (lines 506 and 510): Numerical values of $M_0$, $\|g\|$, and $L_2$**
   - **Source statement**: For Example 1 ($u(0) = 1, u'(0) = 1, u'(1) = e$ on $[0, 1]$), line 506 writes $M_0 = \max_{0 \le t \le 1} \int_0^1 |G(t, s)|\,ds = \frac{1}{2}$, and line 510 writes $\|g\| = 2 + \frac{e - 1}{2} = 2.7183$, followed by $M = 6.5$, $L_1 = \frac{1}{4}$, $L_2 = 1.7004$, and $q = (L_1 + L_2) M_0 = 0.16$.
   - **Note**: Direct integration of the exact Green's kernel on $[0, 1]$ gives $\int_0^1 |G(t, s)|\,ds = \frac{t^2}{4} - \frac{t^3}{6}$, whose maximum on $[0, 1]$ is $\frac{1}{12}$ at $t = 1$ rather than $\frac{1}{2}$ (`ODE.ThirdOrderBVP.greenL1Bound_mixedDirichletNeumannBC`). Similarly, for $g(t) = 1 + t + \frac{e - 1}{2} t^2$, the exact maximum on $[0, 1]$ is $g(1) = \frac{e + 3}{2} \approx 2.85914$, whereas $2.7183 \approx e$. Using $M_0 = \frac{1}{12}$ and $\|g\| = \frac{e + 3}{2}$, the radius of $\mathcal{D}_{6.5}$ is $R = \frac{e + 3}{2} + \frac{13}{24} \approx 3.40080758$, so the exact $v$-Lipschitz constant of $\frac{1}{4} v^2$ on $|v| \le R$ is $\frac{R}{2} \approx 1.70040379 > 1.7004$; hence the rounded value $L_2 = 1.7004$ slightly violates the Lipschitz inequality near $|v| = R$ in $\mathcal{D}_{6.5}$ (with $(L_1 + L_2) M_0 \approx 0.16253 \approx 0.16$). All three discrepancies, including an explicit witness pair in $\mathcal{D}_{6.5}$ violating $L_2 = 1.7004$, are proved in `Papers.arxiv_2101_09519.example1_numerical_discrepancies` ([Example1.lean](Papers/arxiv_2101_09519/Example1.lean)).
   - **Formalization resolution**: Example 1 is verified in [Example1.lean](Papers/arxiv_2101_09519/Example1.lean) using the exact values $M_0 = \frac{1}{12}$, $\|g\| = \frac{e + 3}{2}$, and the sound upper bound $L_2 = \frac{171}{100} = 1.71$ ($q = \frac{49}{300} < 1$), under which all hypotheses of Theorems 1–3 hold for $M = 6.5$.

4. **Section 3, Proposition 4 and Theorem 3 (``, ``, lines 389–474): Implicit $C^2$ hypotheses and discrete iterates exiting $\mathcal{D}_M$**
   - **Source statement**: Proposition 4 and Theorem 3 are stated "Under the assumptions of Theorem 1", yet their proofs apply Proposition 2 (`C^2` regularity of $f$ and $\varphi$), Proposition 3 ($O(h^2)$ trapezoidal quadrature error), and the Lipschitz bound for $f$ on $\mathcal{D}_M$ directly at discrete iterate points $(t_i, U_k(t_i), V_k(t_i))$ (`\eqref{eq:35}`).
   - **Note**: Theorem 1 only assumes continuity of $f$ and $\varphi$, not $C^2$ regularity. Moreover, even when $f \equiv 1$ satisfies all hypotheses of Theorem 1 on $\mathcal{D}_1$ (with $M = 1$, $L_1 = L_2 = 0$, $u(0) = u'(0) = u''(0) = 0$ on $[0, 1]$, where $M_0 = \frac{1}{6}$ and $R = \frac{1}{6}$), the exact solution $u(t) = t^3 / 6$ stays inside $\mathcal{D}_1$, whereas for every grid size $N \ge 1$ the discrete iterate satisfies $U_0(1) = T_N((1 - \cdot)^2 / 2; 0, 1) = \frac{1}{6} + \frac{1}{12 N^2} > \frac{1}{6}$, so $(t_N, U_0(t_N), V_0(t_N)) \notin \mathcal{D}_1$ (`Papers.arxiv_2101_09519.discrete_iterate_exits_domainDM` in [Convergence.lean](Papers/arxiv_2101_09519/Convergence.lean)).
   - **Formalization resolution**: In [Convergence.lean](Papers/arxiv_2101_09519/Convergence.lean), `prop4_discrete_error` and `thm3_total_error` explicitly assume $C^2$ regularity of $\varphi$ on $[0, a]$ and of $f$ on the slightly enlarged compact strip $\mathcal{D}_{M + 1}$ (`domainDM B a b (M + 1)`), which both repairs the omitted regularity assumptions and supplies the required local Lipschitz property on $\mathcal{D}_{M + 1}$ containing the discrete iterates for all sufficiently large $N$.

## Source & Attribution

- **Title**: *A unified approach to study the existence and numerical solution of functional differential equation*
- **Author(s)**: Dang Quang A, Dang Quang Long
- **Copyright**: Copyright © 2021 Dang Quang A, Dang Quang Long (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09519 (`arXiv:2101.09519v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and analytical example verifications in Sections 1–4 of `arXiv:2101.09519v1` are formalized inside `namespace Papers.arxiv_2101_09519` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **General theory (Sections 1–3)**:
  - Two-point third-order boundary value problem $u'''(t) = f(t, u(t), u(\varphi(t)))$ on $[0, a]$ under non-resonant linear boundary conditions $B[u] = b$, reformulated via the boundary polynomial $g$ and Green's integral operator $G$ as the fixed-point equation $A\psi = \psi$ in $C([0, a])$ (`Proposition 1`).
  - Existence and uniqueness of a $C^3([0, a])$ solution in the strip $|u(t)| \le \|g\| + M_0 M$ via Banach's contraction mapping theorem on $B[0, M] \subset C([0, a])$ (`Theorem 1`), and geometric convergence $\|u_k - u\| \le M_0 (q^k / (1 - q)) d$ of the continuous iterative method (`Theorem 2`).
  - Preservation of $C^2([0, a])$ regularity along the continuous iterates when $f$ and $\varphi$ are $C^2$ (`Proposition 2`), uniform $O(h^2)$ composite trapezoidal quadrature error bounds for $G(t, s)\psi(s)$ and $|G(t, s)|\psi(s)$ at grid nodes $t_i$ and delayed nodes $\xi_i = \varphi(t_i)$ (`Proposition 3` and Remark), $O(h^2)$ error bounds between the discrete trapezoidal iterates and continuous iterates (`Proposition 4`), and the combined total error estimate $\|U_k - u\|_{\bar{\omega}_h} \le M_0 p_k d + O(h^2)$ (`Theorem 3`).
- **Analytical examples (Section 4)**:
  - **Example 1**: exact Green's kernel (`greenKernel_example1`), boundary polynomial $g(t) = 1 + t + \frac{e - 1}{2} t^2$, exact solution $u(t) = e^t$, verification of all contraction and regularity hypotheses for $M = 6.5$, uniqueness in the strip, and iterative convergence.
  - **Example 2**: exact boundary polynomial $g(t) = \pi t(1 - t)$, verification of all contraction and regularity hypotheses for $M = 2$, existence/uniqueness of a $C^3([0, 1])$ solution, and continuous/discrete iterative convergence.
  - **Example 3**: explicit Green's kernel on $[0, \pi]$, exact $L^1$ Green's bound $M_0 = 2\pi^3 / 81$, exact solution $u(t) = \sin t$, and proof that no radius $M > 0$ satisfies Theorem 1's global contraction threshold on $\mathcal{D}_M$.
  - Floating-point iteration counts and numerical tables (`Table 1`, `Table 2`, and `Figure 1`) are empirical experiments and are not formalized as theorems; minor typographical and numerical discrepancies in the compiled source are documented with Lean proofs in `## Formalization Notes`.

## Section-to-Module Map

| Source section (`Preprint_Paper2.tex`, `arXiv:2101.09519v1`) | Lean module | Key declarations (`Papers.arxiv_2101_09519`) |
|:--- |:--- |:--- |
| Sections 1–3 (`\eqref{eq:2}`–`\eqref{eq:11}`, `\eqref{iter1c}`–`\eqref{iter3d}`) | [Defs.lean](Papers/arxiv_2101_09519/Defs.lean) | `bcTypeOne`, `bcTypeTwo`, `IsBVPSolution`, `supNormOn`, `stripRadius`, `domainDM`, `bvpSolution`, `fdeOp`, `contPsi`, `contU`, `contV`, `discGreenOp`, `discPsi`, `discU`, `discV`, `gridMaxNorm` |
| Section 2 (``, ``) & Section 3 (``) | [OperatorExistence.lean](Papers/arxiv_2101_09519/OperatorExistence.lean) | `prop1_forward`, `prop1_backward`, `prop1_iff`, `fdeOp_maps_ball`, `fdeOp_contraction`, `thm1_existence_uniqueness`, `thm2_continuous_convergence`, `thm2_defaultPsi0_convergence` |
| Section 3 (``, ``, `\eqref{eq:p3.1a}`–`\eqref{eq:p3.2a}`) | [QuadratureAndRegularity.lean](Papers/arxiv_2101_09519/QuadratureAndRegularity.lean) | `prop2_contDiffOn_iterates`, `prop2_contDiffOn_iterates_of_contDiff`, `prop3_greenOp_grid_and_delay`, `prop3_greenOp_uniform`, `remark_prop3_absGreen_mul`, `remark_prop3_trapSum_absGreen_le` |
| Section 3 (``, ``) | [Convergence.lean](Papers/arxiv_2101_09519/Convergence.lean) | `prop4_discrete_error`, `thm3_total_error`, `discrete_iterate_exits_domainDM` |
| Section 4, Example 1 (`\eqref{eq:exam1}`) | [Example1.lean](Papers/arxiv_2101_09519/Example1.lean) | `example1RHS`, `greenKernel_example1`, `boundaryPoly_example1`, `supNormOn_boundaryPoly_example1`, `example1_exact_solution`, `example1_domainDM_bounds`, `example1_unique_solution_and_convergence` |
| Section 4, Example 2 (`\eqref{eq:exam2}`) | [Example2.lean](Papers/arxiv_2101_09519/Example2.lean) | `example2RHS`, `boundaryPoly_example2`, `supNormOn_boundaryPoly_example2`, `example2_domainDM_bounds`, `example2_existence_uniqueness`, `example2_convergence` |
| Section 4, Example 3 (`\eqref{eq:exam3}`) | [Example3.lean](Papers/arxiv_2101_09519/Example3.lean) | `example3BC`, `example3RHS`, `greenKernel_example3BC`, `greenL1Bound_example3BC`, `example3_exact_solution`, `example3_not_contraction_on_domainDM` |

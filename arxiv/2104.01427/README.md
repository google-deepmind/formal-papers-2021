# Group Invariant Solutions and Conservation Laws of the Nonlinear Gardner–Kawahara Equation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Group invariant solutions and Conservation laws of the nonlinear Gardner-Kawahara equation*
- **Author(s)**: Sradharam Swain, Bikash Sahoo, Manjit Singh
- **Copyright**: Copyright © 2021 Sradharam Swain, Bikash Sahoo, Manjit Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.01427 (`arXiv:2104.01427v2`); arXiv math.AP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This folder contains a formalization in Lean 4 (`namespace Papers.arxiv_2104_01427`, verified under standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`) of all mathematical definitions, symmetry classifications, exact analytical solutions, and local conservation laws in `mat-template.tex` (`arXiv:2104.01427v2`).

Specifically, the formalization covers:

1. **PDE Hierarchy & Traveling-Wave Reduction ([`Equation.lean`](Papers/arxiv_2104_01427/Equation.lean))**:
   - The extended Korteweg–de Vries equation (`Eq. (1.1)`), its nonlinear Gardner–Kawahara (NLGK) specialization $\gamma_1 = \gamma_2 = 0$ (`Eq. (1.2)`), and its Kawahara specialization $\alpha = \gamma_1 = \gamma_2 = 0$.
   - Classical solution predicates (`IsExtKdvSolutionOn`, `IsNlgkSolutionOn`, `IsKawaharaSolutionOn`, `IsNlgkOdeSolutionOn` and global counterparts), spacetime translation invariance (`isNlgkSolution_translate`), and the exact equivalence between traveling-wave solutions $u(x, t) = U(x - c t)$ of the NLGK PDE and solutions of the fifth-order nonlinear ODE (`Eq. (2.17)`, `isNlgkSolutionOn_comp_sub_iff`, `isNlgkSolution_comp_sub_iff`).
2. **Fifth-Order Jet Calculus & Lie Point Symmetries ([`JetCalculus.lean`](Papers/arxiv_2104_01427/JetCalculus.lean), [`SymmetryClassification.lean`](Papers/arxiv_2104_01427/SymmetryClassification.lean), [`Symmetry.lean`](Papers/arxiv_2104_01427/Symmetry.lean))**:
   - Fifth-order jet residual `nlgkJetResidual` and symmetry predicate `IsNlgkJetSymmetry` built directly on the canonical `(1+1)`-dimensional Lie point symmetry carriers `EvolutionSymmetry.PointVectorField2D`, `EvolutionSymmetry.Jet5Pt2D`, `EvolutionSymmetry.partialX`/`partialT`/`partialU`, `PointVectorField2D.lieBracket`, `PointVectorField2D.adjointAction`, `PointVectorField2D.IsInfinitesimalFlowAt`, and `IsFifthOrderEvolutionSymmetryOn` (`Eqs. (2.1)–(2.10)`).
   - Full completeness classification of Lie point symmetries (`Eq. (2.12)`, `nlgkSymmetry_classify`, `isNlgkJetSymmetry_iff_nlgkGenVf`): for $\alpha \mu \beta \neq 0$, every smooth point symmetry of the NLGK equation is a constant linear combination $V = c_1 X_1 + c_2 X_2 = c_1 \partial_t + c_2 \partial_x$ (`Eqs. (2.13)–(2.14)`), forming an abelian two-dimensional Lie algebra (`lieBracket_timeTransVf_spaceTransVf`, `lieBracket_nlgkGenVf`) with trivial adjoint action (`adjointAction_nlgkGenVf`). Additional degenerate symmetries are also formalized for $\lambda = \mu = 0$ (`scalingGardnerVf`) and $\alpha = 0$ (`kawaharaBoostVf`).
   - Characteristic Lagrange invariants for $X = X_1 + c X_2$ (`Eqs. (2.15)–(2.16)`, `hasDerivAt_charLine`, `actionBase_nlgkGenVf_z_eq_zero`, `invariant_factor_through_sub`).
3. **Convergent Power Series Solutions ([`PowerSeries.lean`](Papers/arxiv_2104_01427/PowerSeries.lean))**:
   - Explicit Taylor coefficient recurrence (`Eqs. (3.1)–(3.9)`, `nlgkSeriesStep`, `nlgkSeriesCoeff`, `nlgkSeriesCoeff_five`, `nlgkSeriesCoeff_add_five`) for arbitrary $\beta \neq 0$ and initial data $(c_0, c_1, c_2, c_3, c_4)$, together with the explicit sixth-order split expansions (`nlgkSeriesProfile_eq_split`, `nlgkSeriesWave_eq_split`).
   - Proof of a positive radius of convergence $R = \rho^{-1} > 0$ (`pos_nlgkSeriesRadius`, `abs_nlgkSeriesCoeff_le`) via a geometric majorant bound, real-analyticity (`analyticAt_nlgkSeriesProfile`), local satisfaction of the reduced fifth-order ODE on $(-R, R)$ (`isNlgkOdeSolutionOn_nlgkSeriesProfile`) and of the NLGK PDE on $\{|x - c t| < R\}$ (`isNlgkSolutionOn_nlgkSeriesWave`), and uniqueness among real-analytic solutions (`eqOn_nlgkSeriesProfile_of_analytic`).
4. **Tanh Method & Exact Solitary-Wave Families ([`TanhSolutions.lean`](Papers/arxiv_2104_01427/TanhSolutions.lean))**:
   - Polynomial $\tanh$-differentiation algebra $P(Y) \mapsto (1 - Y^2) P'(Y)$ (`Eqs. (4.1)–(4.5)`, `tanhDeriv`, `iteratedDeriv_tanhPolyFun`) and homogeneous degree balancing $M = 2$ (`tanh_balance_degree_eq_two`).
   - Repaired fourth-order integrated traveling-wave ODE (`Eq. (4.6)`, `nlgkIntegratedOdeResidual`), algebraic classification of quadratic $\tanh$-ansatz solutions (`tanh_quad_classify`), and global classical NLGK solution proofs for all three exact solitary-wave families: Set 1 (`Eq. (4.8)`, `isNlgkSolution_tanhSet1`), Set 2 (`Eq. (4.9)`, `isNlgkSolution_tanhSet2`), and Set 3 (`Eq. (4.10)`, `isNlgkSolution_tanhSet3`).
   - Exact parameter specializations for Figures 1–6 (`fig1Wave` through `fig6Profile`), global amplitude bounds (`fig1Wave_bounds`, `fig3Wave_bounds`, `fig5Wave_bounds`), and asymptotic decay $\lim_{z \to \pm\infty} U(z) = 0$ for Set 3 (`tendsto_tanhSet3Profile_atTop`, `tendsto_tanhSet3Profile_atBot`). Note: the EPS plot files `Fig_1.eps`–`Fig_6.eps` referenced in `mat-template.tex:303–332` are absent from the arXiv source archive and depict 2D/3D numerical plots of the closed-form solutions `(4.8)`–`(4.10)`; all mathematical parameter choices and profile bounds in their captions are formalized.
5. **Variational Calculus & Multiplier Conservation Laws ([`VariationalCalculus.lean`](Papers/arxiv_2104_01427/VariationalCalculus.lean), [`ConservationLaws.lean`](Papers/arxiv_2104_01427/ConservationLaws.lean))**:
   - Total differential operators $D_x, D_t$ (`Definition 2`, `Eq. (5.2)`), fifth-order Euler–Lagrange operator $E_u$ (`Definition 1`, `Eq. (5.1)`), and the null-Lagrangian theorem $E_u[D_x \Psi_1 + D_t \Psi_2] = 0$ (`eulerOp5_divLagrangian_eq_zero`), instantiated directly from `PaperLib.Analysis.Variational.BivariateEulerLagrange`.
   - Expansion of $E_u[\Lambda \Delta_1]$ (`Eq. (5.3)`, `eulerNlgkMult_eq`), equivalence with the zero-order multiplier determining system for $\beta \neq 0$ (`Eq. (5.4)`, `IsNlgkMultiplierDetSystem`), and completeness classification $\Lambda(x, t, u) = c_1 \Lambda_1 + c_2 \Lambda_2 = c_1 + c_2 u$ for $\alpha \neq 0$ (`Eq. (5.5)`, `nlgkMultiplier_classify`).
   - Off-shell characteristic divergence identities (`Eq. (5.7)`, `nlgkFlux1_divergence_eq`, `nlgkFlux2_divergence_eq`), explicit conserved currents (`Eq. (5.8)`), on-shell local conservation laws (`Eq. (5.6)`, `isLocalConservationLaw_nlgk1`, `isLocalConservationLaw_nlgk2`) for $\Lambda_1 = 1$ and $\Lambda_2 = u$, non-triviality on the Figure 1 solitary wave (`fig1Wave_nontrivial_conservation_laws`), and linear independence of the conserved densities on the NLGK solution space (`nlgkConservedDensities_linearIndependent`).

## Module Map

| Module | Role |
| :--- | :--- |
| [`Papers/arxiv_2104_01427.lean`](Papers/arxiv_2104_01427/) | Root umbrella module `Papers.arxiv_2104_01427` re-exporting all submodules |
| [`Equation.lean`](Papers/arxiv_2104_01427/Equation.lean) | Extended KdV, NLGK, and Kawahara equations; traveling-wave ODE reduction |
| [`JetCalculus.lean`](Papers/arxiv_2104_01427/JetCalculus.lean) | Fifth-order NLGK jet residual, prolongation formulas, and `EvolutionSymmetry` bridges |
| [`SymmetryClassification.lean`](Papers/arxiv_2104_01427/SymmetryClassification.lean) | Completeness classification of Lie point symmetries for $\alpha \mu \beta \neq 0$ |
| [`Symmetry.lean`](Papers/arxiv_2104_01427/Symmetry.lean) | Translation Lie algebra, degenerate symmetries, Lagrange invariants, Section 2 notes |
| [`PowerSeries.lean`](Papers/arxiv_2104_01427/PowerSeries.lean) | Power series recurrence, geometric majorant convergence, uniqueness, Section 3 notes |
| [`TanhSolutions.lean`](Papers/arxiv_2104_01427/TanhSolutions.lean) | Tanh calculus, degree balancing, Sets 1–3 solutions, Figures 1–6 bounds, Section 4 notes |
| [`VariationalCalculus.lean`](Papers/arxiv_2104_01427/VariationalCalculus.lean) | Total derivatives $D_x, D_t$, Euler–Lagrange operator $E_u$, null-Lagrangian theorem |
| [`ConservationLaws.lean`](Papers/arxiv_2104_01427/ConservationLaws.lean) | Multiplier determining system, classification $\Lambda = c_1 + c_2 u$, conserved currents, Section 5 notes |

## Formalization Notes

### Generic Nondegeneracy Hypotheses

Two classification theorems in the source preprint treat the PDE coefficients as arbitrary constants without stating the generic nonvanishing conditions needed to exclude degenerate parameter regimes:

1. **Section 2, Eqs. `(2.12)`–`(2.14)` — Lie point symmetry classification ($\alpha \neq 0$, $\mu \neq 0$, $\beta \neq 0$)**:
   - The completeness classification showing that every smooth Lie point symmetry of the NLGK equation lies in $\mathrm{span}\{\partial_t, \partial_x\}$ ([`nlgkSymmetry_classify`](Papers/arxiv_2104_01427/SymmetryClassification.lean), [`isNlgkJetSymmetry_iff_nlgkGenVf`](Papers/arxiv_2104_01427/Symmetry.lean)) is formalized under the sharp generic guards $\alpha \neq 0$, $\mu \neq 0$, and $\beta \neq 0$.
   - When these nondegeneracy conditions are dropped, extra symmetries outside $\mathrm{span}\{\partial_t, \partial_x\}$ arise: [`isNlgkJetSymmetry_kawaharaBoostVf`](Papers/arxiv_2104_01427/Symmetry.lean) verifies the Galilean boost symmetry [`kawaharaBoostVf`](Papers/arxiv_2104_01427/Symmetry.lean) when $\alpha = 0$ (the Kawahara limit), and [`isNlgkJetSymmetry_scalingGardnerVf`](Papers/arxiv_2104_01427/Symmetry.lean) verifies the scaling symmetry [`scalingGardnerVf`](Papers/arxiv_2104_01427/Symmetry.lean) when $\lambda = \mu = 0$.

2. **Section 5, Eqs. `(5.4)`–`(5.5)` — zero-order multiplier necessity and classification ($\beta \neq 0$, $\alpha \neq 0$)**:
   - Sufficiency of the multiplier determining system `Eq. (5.4)` holds for all real parameter values ([`eulerNlgkMult_eq_zero_of_isNlgkMultiplierDetSystem`](Papers/arxiv_2104_01427/ConservationLaws.lean)), whereas necessity of `Eq. (5.4)` ([`isNlgkMultiplierDetSystem_of_eulerNlgkMult_eq_zero`](Papers/arxiv_2104_01427/ConservationLaws.lean)) requires $\beta \neq 0$, and the completeness classification $\Lambda(x, t, u) = c_1 + c_2 u$ (`Eq. (5.5)`, [`nlgkMultiplier_classify`](Papers/arxiv_2104_01427/ConservationLaws.lean)) additionally requires the generic guard $\alpha \neq 0$.
   - The guard $\alpha \neq 0$ is sharp: when $\alpha = 0$, the function $\Lambda(x, t, u) = x - a t - \lambda t u$ satisfies `Eq. (5.4)` (and hence $E_u[\Lambda \Delta_1] = 0$), giving a third zero-order multiplier outside $\mathrm{span}\{1, u\}$.

### Typographical Discrepancies Resolved

Six typographical or algebraic discrepancies in the compiled source `mat-template.tex` (`arXiv:2104.01427v2`, using `\numberwithin{equation}{section}` from `math.tex`) are resolved cleanly in the formalization, with the intended mathematical statements and all downstream results proved alongside concrete standard-Lean-axioms counterexamples to the literal printed expressions:

1. **Section 2, Eq. `(2.11)` (`mat-template.tex:151`, `arXiv:2104.01427v2`) — fifth-order prolongation determining equation**:
   - The printed text writes $\eta_t + a \eta_x + \lambda \eta \eta_x - a \eta^2 \eta^x + \mu \eta^{xxx} + \beta \eta^{xxxxx} = 0$, applying nonlinear terms directly to $\eta$ with $a$ in place of $\alpha$.
   - The true invariance condition $\mathrm{Pr}^{(5)} V(\Delta_1)\big|_{\Delta_1 = 0} = 0$ (`Eq. (2.3)`) is formalized in [`prolong5Nlgk`](Papers/arxiv_2104_01427/JetCalculus.lean) and [`IsNlgkJetSymmetry`](Papers/arxiv_2104_01427/JetCalculus.lean) (linear in $(\eta^t, \eta^x, \eta^{xxx}, \eta^{xxxxx})$ with $(\lambda - 2\alpha u)u_x \eta$). In [`Symmetry.lean`](Papers/arxiv_2104_01427/Symmetry.lean), `Papers.arxiv_2104_01427.paperLiteralEq211_constU_ne_true` proves that $V = \partial_u$ satisfies literal Eq. `(2.11)` identically while failing $\mathrm{Pr}^{(5)} V(\Delta_1) = 0$ on the Figure 1 NLGK solution at $(x, t) = (\mathrm{artanh}(1/2), 0)$.

2. **Section 2, Eq. `(2.15)` (`mat-template.tex:170`, `arXiv:2104.01427v2`) — characteristic Lagrange system for $X = X_1 + c X_2$**:
   - For $X = X_1 + c X_2 = \partial_t + c \partial_x$, the printed equation swaps the $x$- and $t$-denominators as $\frac{dx}{1} = \frac{dt}{c} = \frac{du}{0}$, whereas the generator has components $(c, 1, 0)$ yielding the invariant $z = x - c t$ (`Eq. (2.16)`).
   - [`Symmetry.lean`](Papers/arxiv_2104_01427/Symmetry.lean) formalizes the invariant flow (`hasDerivAt_charLine`, `actionBase_nlgkGenVf_z_eq_zero`, `invariant_factor_through_sub`) and proves in `Papers.arxiv_2104_01427.actionBase_paperLiteralEq215Vf_z` and `Papers.arxiv_2104_01427.actionBase_paperLiteralEq215Vf_z_fig1` that the swapped vector field evaluates on $z = x - c t$ to $1 - c^2$, which equals $-24/25 \neq 0$ at $c = 7/5$.

3. **Section 3, Eq. `(3.6)` (`mat-template.tex:220`, and constant terms in Eqs. `(3.3)`–`(3.5)` and Eq. `(3.9)`, `arXiv:2104.01427v2`) — formula for $c_5$**:
   - The printed numerator $c c_0 - a c_1 - \lambda c_0 c_1 - 6 \mu c_3 - \alpha c_0^2 c_1$ prints $c c_0$ instead of $c c_1$ and $-\alpha c_0^2 c_1$ instead of $+\alpha c_0^2 c_1$.
   - [`nlgkSeriesCoeff_five`](Papers/arxiv_2104_01427/PowerSeries.lean) formalizes the repaired formula, while `Papers.arxiv_2104_01427.paperLiteralEq25_ne_true_const` and `Papers.arxiv_2104_01427.paperLiteralEq25_ne_true_generic` exhibit explicit counterexamples ($1/60 \neq 0$ and $-1/40 \neq 1/120$).

4. **Section 3, Eq. `(3.7)` (`mat-template.tex:224`, also Eq. `(3.5)` and Eq. `(3.9)`, `arXiv:2104.01427v2`) — recurrence for $c_{n+5}$**:
   - The printed recurrence omits the factor $\alpha$ multiplying the cubic double sum $\sum_{k=0}^n \sum_{i=0}^k (n-k+1) c_{n-k+1} c_i c_{k-i}$ (which appears with $+\alpha$ in Eq. `(3.4)`, line 207).
   - [`nlgkSeriesStep`](Papers/arxiv_2104_01427/PowerSeries.lean) and [`nlgkSeriesCoeff_add_five`](Papers/arxiv_2104_01427/PowerSeries.lean) include $\alpha$, and `Papers.arxiv_2104_01427.paperLiteralEq26Step_ne_true` proves that for $\alpha = 2$, $c = 2$, and initial data $(1, 1, 0, 0, 0)$ the true Taylor coefficient $c_6 = 1/240$ differs from the $\alpha$-omitted value $1/720$.

5. **Section 4.2, Eq. `(4.6)` (`mat-template.tex:272`, `arXiv:2104.01427v2`) — once-integrated traveling-wave ODE**:
   - The printed equation writes $(a - c) U + \frac{\lambda}{2} U^2 - \frac{\alpha}{3} U^3 + \mu U''' + \beta U''''' = 0$, retaining derivative orders $3$ and $5$ instead of $2$ and $4$ after integrating Eq. `(2.17)` once (all downstream algebraic derivations in Eqs. `(4.8)`–`(4.10)` use the fourth-order integrated ODE with zero integration constant).
   - [`nlgkIntegratedOdeResidual`](Papers/arxiv_2104_01427/TanhSolutions.lean) formalizes the fourth-order integrated equation, and `Papers.arxiv_2104_01427.paperLiteralEq34Residual_set1_fig1_ne_zero` proves that the Set 1 / Figure 1 profile evaluates to $-1/20 \neq 0$ in the literal Eq. `(4.6)` expression at $z = \mathrm{artanh}(1/2)$.

6. **Section 5, Eq. `(5.8)` (`mat-template.tex:376–379`, `arXiv:2104.01427v2`) — conserved spatial flux $\psi_1$ for $\Lambda_2 = u$**:
   - The printed formula has $+\mu u u_x$ instead of $+\mu u u_{xx}$ when integrating $\mu u u_{xxx} = D_x(\mu u u_{xx} - \frac{1}{2}\mu u_x^2)$ by parts.
   - [`nlgkFlux2`](Papers/arxiv_2104_01427/ConservationLaws.lean) and [`nlgkFlux2_divergence_eq`](Papers/arxiv_2104_01427/ConservationLaws.lean) use $+\mu u u_{xx}$, [`paperLiteralEq46_divergence_eq`](Papers/arxiv_2104_01427/ConservationLaws.lean) isolates the residual $\mu(u_x^2 + u u_{xx} - u_x u_{xx} - u u_{xxx})$, and `Papers.arxiv_2104_01427.paperLiteralEq46_fig1_ne_zero` evaluates the literal flux divergence on `fig1Wave` at $(\mathrm{artanh}(1/2), 0)$ to $7/120 \neq 0$.

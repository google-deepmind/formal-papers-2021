# Integrable Abel Equation and Asymptotics of Symmetry Solutions of Korteweg–de Vries Equation (`arXiv:2109.06512v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in B. I. Suleimanov and A. M. Shavlukov, *"Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries equation"* (`arXiv:2109.06512v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

This formalization covers all analytical equations, reductions, symmetry ODEs, algebraic identities, closed-form hypergeometric first-integral proofs, reality properties, and Implicit Function Theorem local general solutions in `arXiv:2109.06512v1`:

- **Section 1 (Integrable PDEs, chains, and asymptotic reductions)**: Formalizes the Volterra and Toda lattice chains, the small-dispersion KdV equation and its dispersionless Hopf limit (together with implicit general solutions), the Cole–Hopf linearization from the Burgers equation to the heat equation, the Madelung transformation from the small-dispersion nonlinear Schrödinger equation to the dispersionless hydrodynamic system, the generalized hodograph linearization, the Kadomtsev–Petviashvili equation, the fourth-order Painlevé I analogue $P_1^2$, and the linearized KdV symmetry relation.
- **Section 2 (Kudashev's ODE, Abel's equation, and the closed-form hypergeometric first integral)**: Formalizes the cubic fold equation and its self-similar reduction, Kudashev's ODE Eq. (2.5), the equivalent Abel equation of the second kind Eq. (2.6), the generalized Kudashev ODE Eq. (2.7) and its scaling symmetries (Remark 2.1), all auxiliary algebraic functions $a_1,\dots,a_{11}$, $b_1,\dots,b_9$, $c_1, c_2$, and the closed-form hypergeometric first integral $I(R, z)$ in terms of Gauss hypergeometric functions ${}_2F_1(-7/6, -1/6; 2/3; c_1)$ and $c_1^{1/3}\,{}_2F_1(-5/6, 1/6; 4/3; c_1)$.
- **First-integral PDE, reality, and Implicit Function Theorem local general solutions**: Proves that $I(R, z)$ satisfies the first-integral partial differential equation $(486 R^4 - 171 R^2 + 9 z R + 5)\,\partial_R I + 9(54 R^3 - 9 R + z)(2 R + 3 z)\,\partial_z I = 0$ on the open nondegenerate analytic domain, is conserved along complex and real trajectories of Eq. (2.6) and Eq. (2.5), satisfies the Pfaff conjugation symmetry $\overline{I(R, z)} = e^{-2\sigma i\pi/3} I(R, z)$ ($\sigma \in \{1, -1\}$) for real $(R, z)$ with $1/3 < R^2$ and $|c_1| < 1$, yields a real-valued rotated invariant $\operatorname{Re}(e^{-\sigma i\pi/3} I(R, z))$, and locally determines 1-parameter families of smooth solutions $z(R; c)$ of Eq. (2.6) and $R(z; c)$ of Eq. (2.5) via the Implicit Function Theorem. Verifies joint non-vacuity and constructs explicit local trajectory families passing through the Table 1 initial datum $z(1) = 0$ ($(R_0, z_0) = (1, 0)$).
- **Section 3 (Concluding remarks and open conjectures)**: Formalizes the fifth-order symmetry ODE and the two non-autonomous ODE systems Eq. (3.1) and Eq. (3.2) studied by R. N. Garifullin as explicit solution predicates.

Floating-point decimal tables (Table 1 numerical approximations for $z(0)=0$, $z(1)=0$, $z(5)=7$, $z(50)=75$, and $z(-0.57735)=0.3849$) and the open conjectures in Section 3 regarding hypergeometric first integrals for Eqs. (3.1)–(3.2) are documented as conjectural/numerical rather than asserted as unconditional theorems.

## Module Structure

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| [`PaperLib.Analysis.SpecialFunctions.Hypergeometric.Wronskian`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/Hypergeometric/Wronskian.lean) | Gauss hypergeometric background | Contiguous derivative identities, second canonical solution $w^{1-c}\,{}_2F_1(a-c+1, b-c+1; 2-c; w)$ on `Complex.slitPlane ∩ Metric.ball 0 1`, exact Wronskian $(1-c)\,w^{-c}(1-w)^{c-a-b-1}$, and linear independence |
| [`Papers.arxiv_2109_06512.Preliminaries`](Papers/arxiv_2109_06512/Preliminaries.lean) | Sections 1 & 3 | Lattice chains, small-dispersion KdV/Hopf, Cole–Hopf, Madelung/hydrodynamic/hodograph, KP/KdV, $P_1^2$, linearized KdV symmetry, and Section 3 symmetry ODEs |
| [`Papers.arxiv_2109_06512.KudashevAbel`](Papers/arxiv_2109_06512/KudashevAbel.lean) | Section 2 | Cubic fold equation, Kudashev ODE Eq. (2.5), Abel ODE Eq. (2.6), generalized Kudashev ODE Eq. (2.7) & Remark 2.1, coefficients $a_1$–$c_2$, first integral $I(R, z)$, and polynomial identities |
| [`Papers.arxiv_2109_06512.HypergeometricCore`](Papers/arxiv_2109_06512/HypergeometricCore.lean) | Section 2 | Linearly independent hypergeometric basis `hgSol1`, `hgSol2`, reduction $I(R, z) = \frac{1}{2} L_1 / L_2$, open domains `abDomainℂ` and `abDomainℝ`, and joint analyticity |
| [`Papers.arxiv_2109_06512.FirstIntegralPDE`](Papers/arxiv_2109_06512/FirstIntegralPDE.lean) | Section 2 | Partial derivatives $\partial_R I$, $\partial_z I$, nonvanishing characterization via `partialZCoeffPoly`, first-integral PDE, and conservation along Eq. (2.6) and Eq. (2.5) solutions |
| [`Papers.arxiv_2109_06512.RealityAndSolutions`](Papers/arxiv_2109_06512/RealityAndSolutions.lean) | Section 2 | Pfaff conjugation symmetry on `abDomainℝ`, real-valued rotated invariant `suleimanovRealFirstIntegral`, and Implicit Function Theorem local solutions $z(R; C)$ and $z(R; c)$ of Eq. (2.6) |
| [`Papers.arxiv_2109_06512.TrajectoryWitness`](Papers/arxiv_2109_06512/TrajectoryWitness.lean) | Section 2 & Table 1 | Implicit Function Theorem local solutions $R(z; c)$ of Eq. (2.5) and explicit trajectory witness at $(R_0, z_0) = (1, 0)$ ($z(1) = 0$) |
| [`Papers.arxiv_2109_06512.ErrataCounterexamples`](Papers/arxiv_2109_06512/ErrataCounterexamples.lean) | `## Formalization Notes` | Compiling Lean counterexamples on genuine solutions for the three printed discrepancies in `arXiv:2109.06512v1` |

## Formalization Notes

All items below refer strictly to the compiled TeX source `main.tex` of `arXiv:2109.06512v1`.

### 1. Toda Chain Right-Hand Side (`main.tex`, line 51)

- **Printed statement (`arXiv:2109.06512v1`, `main.tex`, line 51)**:
  $$(z_n)''_{tt} = e^{z_{n+1}-z_n} - e^{z_{n+1}-z_n}$$
- **Note**: The second exponential repeats the exponent $z_{n+1} - z_n$ instead of $z_n - z_{n-1}$, making the printed right-hand side identically zero.
- **Counterexample (`ErrataCounterexamples.lean`)**: `todaSoliton` ($z_n(t) = \log((1 + e^{2(n+1) - 2\sinh(1)\,t})/(1 + e^{2n - 2\sinh(1)\,t}))$) solves the standard Toda lattice `IsTodaChainSol todaSoliton Set.univ`, and `todaSoliton_printed_rhs_counterexample` proves that at $(n, t) = (0, 0)$ the printed right-hand side equals $0$ whereas $(z_0)''_{tt}(0) \ne 0$.
- **Amended form (`Preliminaries.lean`)**: `IsTodaChainSol` uses $(z_n)''_{tt} = e^{z_{n+1}-z_n} - e^{z_n-z_{n-1}}$.

### 2. Stray `= 0` in the Small-Dispersion Nonlinear Schrödinger Equation (`main.tex`, line 83, Eq. (1.1))

- **Printed statement (`arXiv:2109.06512v1`, `main.tex`, line 83)**:
  $$-i\varepsilon q'_t = \varepsilon^2 q''_{xx} + 2\delta |q|^2 q = 0 \qquad (\varepsilon \ll 1)$$
- **Note**: The equation has an extra trailing `= 0`, which forces both $-i\varepsilon q'_t = 0$ and $\varepsilon^2 q''_{xx} + 2\delta |q|^2 q = 0$ separately rather than equating the two sides.
- **Counterexample (`ErrataCounterexamples.lean`)**: For $\varepsilon = 1, \delta = 1$, the plane wave `nlsPlaneWave t x = exp(i (x + t))` satisfies `IsSemiclassicalNLSSol 1 1 nlsPlaneWave Set.univ` (and the Madelung system `IsMadelungSystemSol 1 1` with $h \equiv 1 > 0$, $\varphi(t, x) = x + t$), while `nlsPlaneWave_printed_trailing_zero_counterexample` proves $\varepsilon^2 q''_{xx}(0, 0) + 2\delta |q(0, 0)|^2 q(0, 0) = 1 \ne 0$.
- **Amended form (`Preliminaries.lean`)**: `IsSemiclassicalNLSSol` uses $-i\varepsilon q'_t = \varepsilon^2 q''_{xx} + 2\delta |q|^2 q$.

### 3. Omitted $z$-Argument in $a_3$ Inside $b_6$ and $b_7$ (`main.tex`, lines 231 and 237)

- **Printed statement (`arXiv:2109.06512v1`, `main.tex`, lines 220, 231, 237)**: Line 220 defines $a_3(R, z) = R^3 - \frac{2R}{7} + \frac{z}{14}$, whereas line 231 writes $b_6(R)$ with $a_3(R)$ and line 237 writes the final term of $b_7(R, z)$ as $7\sqrt{21}\,a_3(R)\,a_5(R)\,a_8(R)$, omitting the second argument $z$ in both places.
- **Note**: Evaluating $a_3$ at $z = 0$ instead of $z$ breaks the algebraic operator-alignment identities (`coreCNum_mul_den_eq`, `suleimanovANum_mul_coreB0_eq`) and the first-integral PDE (`suleimanovFirstIntegral_pde_of_mem_abDomainℂ`).
- **Counterexample (`ErrataCounterexamples.lean`)**: `coeffB6With_printed_ne_corrected` and `coeffB7With_printed_ne_corrected` prove that substituting $a_3(R, 0)$ for $a_3(R, z)$ changes the values of $b_6$ and $b_7$ at $(R, z) = (1, 1)$.
- **Amended form (`KudashevAbel.lean`)**: `coeffB6` and `coeffB7` pass `coeffA3 R z` throughout (while `suleimanovFirstIntegralPrinted` records the verbatim printed expression for comparison).

## Source & Attribution

- **Title**: *Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries equation*
- **Authors**: B. I. Suleimanov, A. M. Shavlukov
- **arXiv**: [https://arxiv.org/abs/2109.06512](https://arxiv.org/abs/2109.06512) (`arXiv:2109.06512v1`, submitted 2021-09-14)
- **Journal reference**: *Ufimskji Matem. Zhurn.* **13**:3, 104–111 (2021) [*Ufa Math. J.* **13**:3, 99–106 (2021)], DOI [https://doi.org/10.13108/2021-13-2-99](https://doi.org/10.13108/2021-13-2-99)
- **Original copyright & license**: Original paper copyright (c) 2021 the author(s), licensed under the Creative Commons Attribution 4.0 International License ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), provided without warranties.
- **Adaptation notice**: This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, equations, and proofs of `arXiv:2109.06512v1` into Lean 4. No endorsement by the original authors is implied.

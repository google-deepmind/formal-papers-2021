# Numerical Viscosity Solutions to Hamilton--Jacobi Equations via a Carleman Estimate and the Convexification Method (`arXiv:2104.05870v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Numerical viscosity solutions to Hamilton-Jacobi equations via a Carleman estimate and the convexification method*
- **Author(s)**: Michael Klibanov, Loc H. Nguyen, Hung V. Tran
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2104.05870v2 (`arXiv:2104.05870v2`); DOI: https://doi.org/10.1016/j.jcp.2021.110828; Journal of Computational Physics, 451 (2022), 110828
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, positive theorems, repaired claims, and counterexamples live in
`namespace Papers.arxiv_2104_05870` and are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`):

- **Section 1 (`DomainAndViscosity.lean`)**: hypercube geometry $\Omega = (-R, R)^d$, boundary faces
  $\Gamma^+, \Gamma^-$, and the localized eikonal boundary normal derivative identity $u_z = -1/c$
  on $\Gamma^+$ (Eq. (1.4), with standing-hypothesis non-vacuity witness
  `eikonal_normal_deriv_nonvacuous`).
- **Section 2 (`DomainAndViscosity.lean`, `ViscosityCounterexamples.lean`)**: Definition 2.1
  (continuous and Barles--Perthame discontinuous viscosity solutions with Dirichlet boundary
  condition), Assumption 2.1 (`VanishingViscosityAssumptions`), standing-hypothesis non-vacuity
  witness (`vanishingViscosityAssumptions_nonvacuous`), and formal standard-Lean-axioms refutations
  of the compiled statements of Theorem 2.1 and Remark 2.1
  (Assumption 2.1(2) noncoercivity, $C^\infty$ closed-form nonconvergence for $F(x,s,p) =
  s - 1$, and $d \ge 2$ cube corner obstruction in $C^2(\overline{\Omega})$).
- **Section 3 (`CarlemanEstimate.lean`)**: Theorem 3.1 (the global $L^2$
  Carleman estimate on $(-R, R)^d$, Eq. (3.2)).
- **Section 4 (`SobolevCubeEmbedding.lean`, `ConvexificationFunctional.lean`,
  `ConvexificationTheorem.lean`, `GradientDescentAndStability.lean`)**:
  $H^p(\Omega) \hookrightarrow C^2(\overline{\Omega})$ Sobolev embedding for
  $p > \lceil d/2 \rceil + 2$, closed affine admissible set $H$ and Hilbert test subspace $H_0$,
  cost functional $J_{\lambda,\beta,\eta}$, Fréchet derivative $DJ_{\lambda,\beta,\eta}$, Riesz
  gradient $J'_{\lambda,\beta,\eta}$ (Remark 4.2), Theorem 4.1 (differentiability, strong
  convexity, unique minimizer), Remark 4.1 (Dirichlet eigenvalue nonuniqueness), Theorem 4.2
  (geometric convergence of gradient descent, repaired for $(\eta, F)$-dependence on $\kappa_0$ with
  counterexample to the omitted-$\eta$ claim), Theorem 4.3 (noise stability in $H^1(\Omega)$), and
  the combined noisy gradient-descent convergence bound.
- **Section 5 (`NumericalDiscretizationAndTests.lean`)**: 2D finite-difference convexification
  functional (`discreteCostFunctional`), analytical viscosity solution proofs for Tests 1--4, and
  Test 5 counterexamples (Eq. (5.14): literal `F_test5` via `test5_literal_counterexample` and
  squared-cosine `F_test5_sq` via `test5_counterexample`) with repaired Hamiltonian
  (`F_test5_repaired`). Experimental timings, MATLAB `fmincon` runs, and empirical error
  plots/tables (Figures 1--6, Tables 1--5) lie outside formal mathematical theorems.

## Module Map

| Module | Contents |
| :--- | :--- |
| [DomainAndViscosity.lean](Papers/arxiv_2104_05870/DomainAndViscosity.lean) | Hypercube domain $\Omega = (-R, R)^d$, boundary faces $\Gamma^{\pm}$, eikonal normal derivative, viscosity solutions, Assumption 2.1 |
| [ViscosityCounterexamples.lean](Papers/arxiv_2104_05870/ViscosityCounterexamples.lean) | Standing-hypothesis non-vacuity witness (`vanishingViscosityAssumptions_nonvacuous`), Theorem 2.1 & Remark 2.1 counterexamples |
| [CarlemanEstimate.lean](Papers/arxiv_2104_05870/CarlemanEstimate.lean) | Weight $e^{2\lambda((z+r)/b)^\beta}$ and Theorem 3.1 ($L^2$ Carleman estimate) |
| [SobolevCubeEmbedding.lean](Papers/arxiv_2104_05870/SobolevCubeEmbedding.lean) | $H^p(\Omega) = W^{p,2}(\Omega)$, Morrey $C^2(\overline{\Omega})$ embedding, admissible set $H$, test subspace $H_0$ |
| [ConvexificationFunctional.lean](Papers/arxiv_2104_05870/ConvexificationFunctional.lean) | Cost functional $J_{\lambda,\beta,\eta}$, PDE residual, Fréchet derivative $DJ_{\lambda,\beta,\eta}$, Riesz gradient $J'_{\lambda,\beta,\eta}$ |
| [ConvexificationTheorem.lean](Papers/arxiv_2104_05870/ConvexificationTheorem.lean) | Theorem 4.1 (Fréchet differentiability, strong convexity, unique minimizer, variational optimality) |
| [GradientDescentAndStability.lean](Papers/arxiv_2104_05870/GradientDescentAndStability.lean) | Remark 4.1, Lipschitz Riesz gradient, Theorem 4.2 (with counterexample), Theorem 4.3, combined noisy bound |
| [NumericalDiscretizationAndTests.lean](Papers/arxiv_2104_05870/NumericalDiscretizationAndTests.lean) | Finite-difference functional Eq. (5.1), Tests 1--4 viscosity proofs, Test 5 counterexample & repair |

## Formalization Notes

This file records mathematically verified discrepancies found in the compiled TeX of Michael Klibanov, Loc H. Nguyen, and Hung V. Tran, *"Numerical viscosity solutions to Hamilton-Jacobi equations via a Carleman estimate and the convexification method"* (`arXiv:2104.05870v2`, `paper-revision-no_color.tex`), together with compiling counterexamples and repaired formulations under all standing assumptions.

### 1. Theorem 2.1, Remark 2.1, & Assumption 2.1: Noncoercivity and Cube-Corner Regularity

- **Source location**: `paper-revision-no_color.tex`, Assumption 2.1 (`paper-revision-no_color.tex:370`, lines 370--384), Theorem 2.1 (`paper-revision-no_color.tex:386`, lines 386--406), and Remark 2.1 (`paper-revision-no_color.tex:414`, lines 414--420). Literal Theorem 2.1 and Remark 2.1 of `arXiv:2104.05870v2` do not hold as stated under the paper's standing hypotheses (`VanishingViscosityAssumptions` and $\Omega = (-R, R)^d$).
- **Discrepancy (1a -- Noncoercive / $\mathbf{p}$-independent Hamiltonians in Theorem 2.1 and Remark 2.1)**: Assumption 2.1(2) requires
  $$\lim_{|\mathbf{p}| \to \infty} \inf_{(\mathbf{x}, s) \in \overline{\Omega} \times \mathbb{R}} \big(F(\mathbf{x}, s, \mathbf{p})^2 + \partial_s F(\mathbf{x}, s, \mathbf{p}) |\mathbf{p}|^2 + \nabla_{\mathbf{x}} F(\mathbf{x}, s, \mathbf{p}) \cdot \mathbf{p}\big) = +\infty$$
  rather than genuine coercivity $\lim_{|\mathbf{p}| \to \infty} \inf_{(\mathbf{x}, s)} F(\mathbf{x}, s, \mathbf{p}) = +\infty$. For $\Omega = (-1, 1) \subset \mathbb{R}^1$ and $f \equiv 0$, both the $C^\infty$ Hamiltonian
  $$F_1(x, s, p) = s - |p|^2 - 1$$
  and the $\mathbf{p}$-independent $C^\infty$ Hamiltonian
  $$F_2(x, s, p) = s - 1$$
  satisfy all three parts of Assumption 2.1 (with $\alpha = 1$, $\partial_s F \equiv 1$, and strict $C^2$ subsolution $\phi \equiv 0$ since $F(x, 0, 0) = -1 < 0$). Their unique viscosity solution on $[-1, 1]$ under Definition 2.1 is $u \equiv 1$ (which satisfies the boundary viscosity condition since $F(\pm 1, 1, p) \le 0$ for subsolutions and $u(\pm 1) - f(\pm 1) = 1 \ge 0$ for supersolutions). For $F_2$, the viscous Dirichlet problem (Eq. (2.1) of Theorem 2.1) has the unique $C^\infty([-1, 1])$ solution
  $$u^\epsilon(x) = 1 - \frac{\cosh(x / \sqrt{\epsilon})}{\cosh(1 / \sqrt{\epsilon})},$$
  and for both $F_1$ and $F_2$ every continuous family $v^\epsilon \in C([-1, 1])$ solving the classical Dirichlet condition $v^\epsilon(\pm 1) = 0$ satisfies $\|v^\epsilon - u\|_{L^\infty(\Omega)} \ge 1$ for all $\epsilon > 0$. This contradicts both $\lim_{\epsilon \to 0^+} \|u^\epsilon - u\|_{L^\infty(\Omega)} = 0$ (Theorem 2.1) and $\|u^\epsilon - u\|_{L^\infty(\Omega)} \le C \epsilon^{1/2}$ for $\epsilon \in (0, 1)$ (Remark 2.1).
- **Discrepancy (1b -- $C^2(\overline{\Omega})$ corner regularity for $d \ge 2$)**: On the hypercube $\Omega = (-R, R)^d$ with $d \ge 2$, even for the strictly monotone, genuinely coercive $C^\infty$ Hamiltonian
  $$F(\mathbf{x}, s, \mathbf{p}) = s + |\mathbf{p}|^2 - 1$$
  with boundary datum $f \equiv 0$ (which satisfies both Assumption 2.1 with $\phi \equiv 0$ and $\lim_{|\mathbf{p}| \to \infty} F(\mathbf{x}, s, \mathbf{p}) = +\infty$), the viscous Dirichlet problem $-\epsilon \Delta u^\epsilon + F(\mathbf{x}, u^\epsilon, \nabla u^\epsilon) = 0$ in $\Omega$, $u^\epsilon|_{\partial\Omega} = 0$ has **no** solution $u^\epsilon \in C^2(\overline{\Omega})$ for any $\epsilon \in \mathbb{R}$. Vanishing along every boundary edge meeting at the corner $\mathbf{c} = (R, \dots, R) \in \partial\Omega$ forces $u^\epsilon(\mathbf{c}) = 0$, $\nabla u^\epsilon(\mathbf{c}) = 0$, and $\partial_{x_i}^2 u^\epsilon(\mathbf{c}) = 0$ for every $i = 1, \dots, d$, giving the contradictory interior corner limit $-\epsilon \Delta u^\epsilon + F = -1 \neq 0$.
- **Formalized counterexamples & non-vacuity witness**: `Papers.arxiv_2104_05870.theorem2_1_noncoercive_counterexample`, `Papers.arxiv_2104_05870.theorem2_1_corner_counterexample`, `Papers.arxiv_2104_05870.remark2_1_counterexample`, and `Papers.arxiv_2104_05870.vanishingViscosityAssumptions_nonvacuous` in [ViscosityCounterexamples.lean](Papers/arxiv_2104_05870/ViscosityCounterexamples.lean) (proved under standard Lean axioms; `vanishingViscosityAssumptions_nonvacuous` constructs an explicit smooth strictly monotone coercive pair $(F, f)$ satisfying all standing hypotheses of Sections 1--2, including `VanishingViscosityAssumptions d R F f`, with both viscosity and $C^\infty$ viscous solutions for every $d \ge 1$ and $R > 0$).
- **Repair & downstream results**: Replace Assumption 2.1(2) with genuine coercivity of $F$ in $\mathbf{p}$ (or restrict to comparison-principle-compatible Hamiltonians) and relax the viscous regularity claim on a hypercube from $C^2(\overline{\Omega})$ to $C^2(\Omega) \cap C(\overline{\Omega})$ (unless boundary corner compatibility holds). Downstream results not formalized (depend on Theorem 2.1 / Remark 2.1): None. All theorems in Sections 1, 3, 4, and 5 (including Theorem 3.1, Theorem 4.1, Theorem 4.2 repaired, Theorem 4.3, the combined noisy gradient-descent bound, and Section 5 Tests 1--5) hold independently on their own explicit hypotheses (`HpSpace`, viscous PDE assumption on $u^{\epsilon_0}$) and are formalized in full.

### 2. Theorem 4.2: Dependence of $\kappa_0$ on $\eta$ and $F$

- **Source location**: `paper-revision-no_color.tex`, Theorem 4.2 (lines 952--968, especially line 960; also the unnumbered Section 1 overview display at line 289).
- **Discrepancy**: Theorem 4.2 states that the gradient-descent step-size threshold $\kappa_0 \in (0, 1)$ depends only on $(\lambda, \beta, R, r, b, d, M, \epsilon_0)$, omitting $\eta$ (and $F$). However, the proof (line 1013) explicitly chooses $\kappa_0 = \eta L^{-2}$, where $L$ is the Lipschitz constant of $J'_{\lambda,\beta,\eta}$ on $H \cap \overline{B(M)}$. Likewise, the literal dependency list for $\theta \in (0, 1)$ (lines 294 and 962) omits $\eta$, whereas the proof (line 1013) defines $\theta = 1 - 2\kappa\eta + \kappa^2 L^2$ (already captured in `gradientDescent_converges`, where $\theta$ is chosen inside `∀ eta > 0`).
- **Counterexample**: Fix admissible parameters $d = 1, R = 1, p = 4, \beta = 2, r = 3, b = 5, \epsilon_0 = 1, M = 3, F \equiv 0, f \equiv 0, g \equiv 0$ and $\lambda > \lambda_0$. For any proposed threshold $\kappa > 0$, choosing $\eta = 2 / \kappa > 0$ gives unique minimizer $u_{\min} = 0 \in H_0 \cap B(M/3)$ and a nonzero initial function $u^{(0)} \in H_0 \cap B(M/3)$ with $\|u^{(0)}\|_{H^p} = 1/2$ whose first iterate satisfies
  $$\|u^{(1)} - u_{\min}\|_{H^p(\Omega)} \ge 3 \|u^{(0)} - u_{\min}\|_{H^p(\Omega)} > \theta^{1/2} \|u^{(0)} - u_{\min}\|_{H^p(\Omega)}$$
  for every $\theta \in (0, 1)$.
- **Formalized counterexample & repair**: `theorem4_2_step_size_depends_on_eta_counterexample` (witness) and `gradientDescent_converges` (repaired theorem allowing $\kappa_0$ and $\theta$ to depend on $\eta$ and $F$) in [GradientDescentAndStability.lean](Papers/arxiv_2104_05870/GradientDescentAndStability.lean).

### 3. Section 5, Test 5 (Eq. (5.14)): Radicand, Sign of $G$, and Non-Monotone Branch

- **Source location**: `paper-revision-no_color.tex`, Section 5 Test 5 (lines 1529--1582, Eq. (5.14)).
- **Discrepancies**: The paper claims $u_{\mathrm{true}}(x, z) = -|x| + \sin(2\pi(x + z))$ is a discontinuous viscosity solution of $F(\mathbf{x}, u, \nabla u) = 0$ for Eq. (5.14):
  1. In Eq. (5.14) (line 1546), the radicand $|G(x,z)|^2 + 4\pi^2 \cos(2\pi(x+z))$ omits the square on $\cos(2\pi(x+z))$ (so it can become negative when $|G(x,z)|$ is small and $\cos(2\pi(x+z)) < 0$).
  2. Even with $\cos^2(2\pi(x+z))$ restored (`F_test5_sq`), the signs in $G(x, z)$ ($+1$ for $x > 0$ and $-1$ for $x < 0$) are reversed relative to $\partial_x(-|x|) = -x/|x|$.
  3. On line 1573, the bound $|\nabla \phi(0,z)|^2 \le 1 + 4\pi + 4\pi^2$ omits the second $4\pi^2 \cos^2$ term from $\phi_z = 2\pi\cos(2\pi z)$ (the actual maximum norm on $x = 0$ is $\sqrt{(1 + 2\pi)^2 + 4\pi^2} \approx 9.61 > 8$). More fundamentally, at smooth interior points such as $\mathbf{x}_0 = (R/2, -R/2)$ where $\cos(2\pi(x_0 + z_0)) = 1$ (so the unsquared and squared cosine terms agree), both $|\nabla u_{\mathrm{true}}(\mathbf{x}_0)| = \sqrt{(2\pi - 1)^2 + 4\pi^2} \approx 8.21$ and $\sqrt{(2\pi + 1)^2 + 4\pi^2} \approx 9.61$ lie in $(8, 10)$, inside the *decreasing* branch of $r \mapsto \min\{r, |r - 10| + 6\} = 16 - r$. Consequently $F_*(\mathbf{x}_0, u_{\mathrm{true}}(\mathbf{x}_0), \nabla u_{\mathrm{true}}(\mathbf{x}_0)) > 0$, refuting the viscosity subsolution condition for every $R > 0$. (Line 1577 also writes $10\sin(2\pi z)$ in place of $15\sin(2\pi z)$ and $|G|^*(0,z)$ without squaring.)
- **Formalized counterexamples & repair**: `test5_literal_counterexample` (proving `¬ IsDiscontinuousViscositySolution 2 R F_test5 f_test5 u_test5` for literal Eq. (5.14) with unsquared cosine, for all $R > 0$), `test5_counterexample` (proving `¬ IsDiscontinuousViscositySolution 2 R F_test5_sq f_test5 u_test5` for all $R > 0$), and `F_test5_repaired` / `test5_repaired_isDiscontinuousViscositySolution` (squaring $\cos$, aligning the sign of $\pm 1$ in $G$ with $-x/|x|$, and adjusting thresholds $(10, 6)$ to $(12, 8)$ so $r \mapsto \min\{r, |r - 12| + 8\} = r$ on $[0, 10]$ while remaining nonconvex) in [NumericalDiscretizationAndTests.lean](Papers/arxiv_2104_05870/NumericalDiscretizationAndTests.lean).

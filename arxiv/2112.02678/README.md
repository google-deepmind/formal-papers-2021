# Spacecraft Relative Motion Dynamics and Control Using Fundamental Solution Constants

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below are verified against `arXiv:2112.02678v1`. Each discrepancy is accompanied by a compiling Lean 4 counterexample on canonical carriers satisfying the standing hypotheses of the paper, together with the amended formulation proved under standard Lean axioms.

### 1. Initial-Radius Subscript in `c₁` (Section 2.1, Eq. (25a))

- **Source statement** (Section 2.1, Eq. (25a)):
  $$c_1 = -\frac{v_{t,0}}{v_{r,0} r} \delta r_0 + \theta_{r,0}.$$
- **Note**: The denominator uses the unsubscripted running radius $r = r(\theta)$ instead of the initial chief radius $r_0 = r(\theta_0)$ (unlike $v_{t,0}$, $v_{r,0}$, and the remaining initial-condition constants $c_3, c_5, c_6$ in Eqs. (25c), (25e)–(25f)). Because $c = [V_{R_{x_s}}]^{-1} \bm{x}_{s,0}$ is a constant transformation evaluated at epoch $\theta = \theta_0$, the formula requires $r_0$; on any non-circular orbit with $r(\theta) \neq r_0$, evaluating with $r(\theta)$ fails to invert $[V_{R_{x_s}}]$ (Eq. (23)).
- **Formalization and counterexample** (`Papers/arxiv_2112_02678/KeplerianModes.lean`):
  - `KeplerChiefOrbit.keplerSphericalConstants` uses `o.r0`, under which `KeplerChiefOrbit.Vmat_mulVec_keplerSphericalConstants` and `KeplerChiefOrbit.keplerSphericalConstants_Vmat_mulVec` prove exact mutual inversion whenever $v_{r,0} \neq 0$.
  - `KeplerChiefOrbit.Vmat_mulVec_keplerSphericalConstantsTypo_ne` proves the failure for any $r \notin \{0, r_0\}$ when $\delta r_0 \neq 0$, and `counterexample_kepler_c1_typo` exhibits an explicit counterexample on `eccentricInclinedWitness` at $\theta = \pi$ and $\bm{x}_{s,0} = (1, 0, 0, 0, 0, 0)^T$.

### 2. Drift-Mode Time Normalization in the CR3BP (Section 2.3, Eqs. (37)–(38))

- **Source statement** (Section 2.3, Eqs. (35)–(38)): Eqs. (35), (36), and (37) define $(M - I)\bm{v}_2 = \bm{v}_1$ and $[\Lambda] = \frac{1}{T} [V_m] \ln(J_m) [V_m]^{-1}$ (with superdiagonal $1$ in $\ln(J_m)$), and Eq. (38) writes the resulting drift mode as
  $$c_2 [P(\tau)] (\bm{v}_1 \tau + \bm{v}_2).$$
- **Note**: From $[\Lambda] \bm{v}_1 = \bm{0}$ and $[\Lambda] \bm{v}_2 = \frac{1}{T}\bm{v}_1$, exact matrix exponentiation gives $\exp(\tau [\Lambda]) \bm{v}_2 = \frac{\tau}{T}\bm{v}_1 + \bm{v}_2$ rather than $\tau \bm{v}_1 + \bm{v}_2$ unless $T = 1$ or the generalized eigenvector is rescaled to $(M - I)\bm{v}_2 = T \bm{v}_1$ (equivalently $[\Lambda]\bm{v}_2 = \bm{v}_1$).
- **Formalization and counterexample** (`Papers/arxiv_2112_02678/CR3BPModes.lean`):
  - `exp_monodromy_jordan` proves $\exp(\tau [\Lambda]) \bm{v}_2 = (\tau / T) \bm{v}_1 + \bm{v}_2$ under $(M - I)\bm{v}_2 = \bm{v}_1$, while `exp_smul_drift_of_normalized` proves $\exp(\tau [\Lambda]) \bm{v}_2 = \tau \bm{v}_1 + \bm{v}_2$ under the normalized generalized eigenvector condition $[\Lambda]\bm{v}_2 = \bm{v}_1$.
  - `exp_smul_drift_ne_unscaled` proves that $\tau \mapsto \tau \bm{v}_1 + \bm{v}_2$ fails $\bm{z}'(\tau) = [\Lambda] \bm{z}(\tau)$ everywhere and $\exp(\tau [\Lambda]) \bm{v}_2 \neq \tau \bm{v}_1 + \bm{v}_2$ for all $\tau \neq 0$ whenever $[\Lambda]\bm{v}_1 = \bm{0}$, $[\Lambda]\bm{v}_2 = T^{-1}\bm{v}_1$, $T \notin \{0, 1\}$, and $\bm{v}_1 \neq \bm{0}$, while `counterexample_cr3bp_drift_scaling` exhibits a concrete $6 \times 6$ witness at $T = 2$ (evaluating the inequality at $\tau = 1$).

### 3. Vector Index Typo in Case 2 CR3BP Unstable Mode `η₆` (Section 2.3, Eq. (45f))

- **Source statement** (Section 2.3, Eq. (45f)):
  $$\bm{\eta}_6(\tau) = \bm{v}_5 e^{\lambda_6 \tau}.$$
- **Note**: Mode 6 corresponds to the unstable eigenvalue $\lambda_6$ and the sixth column $\bm{v}_6$ of $[\overline{V}]$ in Eq. (46), whereas Eq. (45f) repeats $\bm{v}_5$. Using $\bm{v}_5$ instead of $\bm{v}_6$ makes $\bm{\eta}_6$ linearly dependent on $\bm{\eta}_5$ and violates $\bm{\eta}_6'(\tau) = [\Lambda] \bm{\eta}_6(\tau)$ whenever $\lambda_5 \neq \lambda_6$ and $\bm{v}_5 \neq \bm{0}$.
- **Formalization and counterexample** (`Papers/arxiv_2112_02678/CR3BPModes.lean`):
  - `cr3bpUnstableEta` uses $\bm{v}_6 e^{\lambda_6 \tau}$ for index $5$, and `hasDerivAt_cr3bpUnstableEta` plus `cr3bpUnstableEta_zero_eq_Vbar` verify $\bm{\eta}_i'(\tau) = [\Lambda] \bm{\eta}_i(\tau)$ and $[\overline{V}] = [\bm{\eta}_i(0)]$.
  - `not_hasDerivAt_cr3bp_eta6_typo` proves that $\tau \mapsto e^{\lambda_6 \tau} \bm{v}_5$ fails the LTI ODE $\bm{\eta}'(\tau) = [\Lambda] \bm{\eta}(\tau)$ at every $\tau$ whenever $[\Lambda]\bm{v}_5 = \lambda_5 \bm{v}_5$, $\lambda_5 \neq \lambda_6$, and $\bm{v}_5 \neq \bm{0}$, while `counterexample_cr3bp_eta6_typo` exhibits a concrete $6 \times 6$ witness with $\lambda_5 = -1$, $\lambda_6 = 1$, $\bm{v}_5 = \bm{e}_4$, and $\bm{v}_6 = \bm{e}_5$ (showing both ODE failure for all $\tau$ and $\bm{\eta}_6(0) \neq \bm{v}_6$).

### 4. Omitted Two-Body Gravity-Gradient Term in `∇_r r̈` under `J₂` (Section 4.2, Eq. (65))

- **Source statement** (Section 4.2, Eqs. (64)–(66)): Eq. (64) gives the total $J_2$-perturbed acceleration $\ddot{\bm{r}} = -\frac{\mu}{r^3}\bm{r} + \bm{a}_{J_2}(\bm{r})$, Eq. (65) writes $\nabla_{\bm{r}}\ddot{\bm{r}}$ equal purely to the $J_2$ perturbation Jacobian $\nabla_{\bm{r}}\bm{a}_{J_2}(\bm{r})$, and Eq. (66) writes $\dddot{\bm{r}} = (\nabla_{\bm{r}}\ddot{\bm{r}})\dot{\bm{r}}$.
- **Note**: For the full acceleration Eq. (64), the spatial Jacobian $\nabla_{\bm{r}}\ddot{\bm{r}}$ is the sum of the Newtonian two-body gravity-gradient matrix $\frac{\mu}{r^5}(3 \bm{r}\bm{r}^T - r^2 I_3)$ and the $J_2$ perturbation gravity-gradient matrix Eq. (65); Eq. (65) omits the Keplerian term (both `j2PerturbGradMat` and `keplerGradMat` are trace-free away from the origin).
- **Formalization and counterexample** (`Papers/arxiv_2112_02678/J2Perturbation.lean`):
  - `hasFDerivAt_j2PerturbAccel` establishes Eq. (65) as the exact Fréchet derivative of `j2PerturbAccel`, while `hasFDerivAt_j2TotalAccel` and `hasDerivAt_j2TotalAccel_comp` prove the exact Jacobian and jerk identity for the full acceleration `j2TotalAccel = keplerAccel + j2PerturbAccel`.
  - `not_hasFDerivAt_j2TotalAccel_j2PerturbGradMat` proves that `j2PerturbGradMat` is not the Fréchet derivative of `j2TotalAccel` for any $\mu \neq 0$ and $\bm{r} \neq \bm{0}$.

### 5. Principal-Branch Domain Condition in `𝔽₂₁(θ)` (Section 2.1, Eq. (20b))

- **Source statement** (Section 2.1, Eq. (20b)): The closed-form antiderivative $\mathbb{F}_{21}(\theta)$ in $P_{21}(\theta)$ contains $\tan^{-1}\!\left(\frac{q_2 + (1 - q_1)\tan(\theta/2)}{\sqrt{1 - q_1^2 - q_2^2}}\right) - \frac{\theta}{2}$.
- **Note**: Under the principal branch $\tan^{-1} : \mathbb{R} \to (-\pi/2, \pi/2)$, the literal $\tan(\theta/2)$ formula is singular (and jumps across branches) at odd multiples of $\pi$ ($\cos(\theta/2) = 0$). Accordingly, the differentiation theorems covering the drifting mode (`hasDerivAt_F21`, `hasDerivAt_Pdoe`, `hasDerivAt_FmatInv_mul_Pxs`, `hasDerivAt_keplerMode`, and `hasDerivAt_keplerModalState`) carry the explicit principal-branch guard $\cos(\theta/2) \neq 0$, whereas `hasDerivAt_keplerMode_of_lt_five` and `hasDerivAt_keplerModalState_of_drift_eq_zero` prove global-in-$\theta$ smoothness (for every $\theta \in \mathbb{R}$ without branch-cut restrictions) for all five non-drifting modes and all drift-free trajectories ($c_6 = 0$).

## Source & Attribution

- **Title**: *Spacecraft Relative Motion Dynamics and Control Using Fundamental Solution Constants*
- **Author(s)**: Ethan R. Burnett and Hanspeter Schaub
- **Copyright**: Copyright © 2021 Ethan R. Burnett and Hanspeter Schaub (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2112.02678 (`arXiv:2112.02678v1`, submitted 2021-12-05)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, modal decompositions, variational differential equations, geometric mode properties, stability/instability characterizations, and continuous/impulsive optimal control theorems in the compiled LaTeX source (`Burnett_JGCD_arXiv_winter2021.tex`, `arXiv:2112.02678v1`). All theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Numerical orbit integrations, simulation tables (`Table 1`–`Table 4`), and `cvxpy` trajectory plots (Figures 1–16) in Sections 4–5 are outside the scope of symbolic theorem proving; the underlying analytical phenomena—linearized no-drift conditions versus nonlinear specific energy, Keplerian mode shapes and along-track shift invariance, $J_2$ gravitational gradient and jerk identities, and CR3BP defective/unstable subspace dynamics—are formalized symbolically alongside concrete witnesses. Four minor statement discrepancies (each with a compiling counterexample and amended formulation) and one principal-branch domain restriction in `arXiv:2112.02678v1` are documented in `## Formalization Notes`.

## Module Overview

- `Papers/arxiv_2112_02678/LyapunovFloquet.lean`: General epoch-shifted Lyapunov–Floquet (LF) transformations (`TauCeti.linearPropagator`, `TauCeti.monodromyOp`), realification of conjugate mode pairs, coordinate-map conjugacy (`[P_x(t)]`, `[Λ_x]`), the LVLH orthonormal triad, nonlinear/linear variation-of-parameters (VOP) modal equations with slow–fast splitting, first-order `O(ε²)` Gronwall perturbative error bounds, and mode normalization invariance (Sections 2, 2.1, 2.2, 3.1).
- `Papers/arxiv_2112_02678/ClohessyWiltshireModes.lean`: Real-valued Clohessy–Wiltshire (CW) fundamental modal matrix `Ψ_CW(n, t)` built on `Dynamics.cwGenerator`, `Dynamics.cwSTM`, and `Dynamics.cwThrustInputMat`, explicit inverse `Ψ_CW(t)⁻¹`, determinant `4 / (3 n²)`, periodicity vs. the linearized no-drift condition `ẏ₀ + 2 n x₀ = 0`, nonlinear specific-energy discrepancy, and modal control input matrix `B_c(t)` (Sections 2.1, 2.2, 3.2, 4.1).
- `Papers/arxiv_2112_02678/KeplerianOrbit.lean`: Eccentric Keplerian chief-orbit structure `KeplerChiefOrbit`, auxiliary orbital parameters (`q₁`, `q₂`, `η`, `p`, `h`, `n`, `κ`, `r`, `v_r`, `v_t`, `θ̇`, `R₂₁`, `A`, `B`, `γ`, `C`), positivity/nonvanishing invariants for `0 ≤ e < 1`, and kinematic derivatives in argument of latitude `θ` (Section 2.1).
- `Papers/arxiv_2112_02678/KeplerianQNS.lean`: Quasi-nonsingular (QNS) orbital-element LF matrix `[P_{δoe}(θ)]`, explicit inverse, matrix differential equation `P_{δoe}'(θ) = A_{δoe}(θ) P_{δoe}(θ) - P_{δoe}(θ) Λ_{δoe}`, Cartesian/spherical/QNS Jacobians `[F(θ)]` and `[G_s(θ)]`, and mapped spherical LF matrices `[P_{x_s}(θ)]` and `[Λ_{x_s}]` (Section 2.1).
- `Papers/arxiv_2112_02678/KeplerianModes.lean`: Jordan eigenvector matrix `[V_{R_{x_s}}]` and inverse realizing `keplerSphericalConstants`, linearized `c₆ = 0 ↔ δa₀ = 0` no-drift equivalence, initial-state recovery, rectilinear mode 1, decoupled out-of-plane modes 2 and 4, exact offset-circle mode 5 with radius-to-center ratio `e`, `c₁` radial-invariance / along-track shift laws, `2π`-periodicity and global-in-`θ` ODE smoothness of the 5 non-drifting modes, full linearized LVLH ODE verification, concrete witness, and `c₁` subscript counterexample (Sections 2.1, 4.1).
- `Papers/arxiv_2112_02678/CR3BPVariational.lean`: Rotating-frame CR3BP equations of motion, Jacobi integral conservation, exact Fréchet derivative and trace-free variational Jacobian, autonomous periodic-orbit tangent `+1`-eigenvector theorem, CR3BP symplectic invariance (`DFᵀ J + J DF = 0`, `Mᵀ J M = J`), palindromic characteristic polynomial identity, and algebraic multiplicity `≥ 2` at `+1` (Section 2.3).
- `Papers/arxiv_2112_02678/CR3BPModes.lean`: Defective `2 × 2` Jordan-block monodromy logarithms, stable-orbit Case 1 modal decomposition with LTV modal ODE and uniform boundedness under `c₂ = 0`, unstable-orbit Case 2 modal decomposition with LTV modal ODE, `atTop` blow-up under `c₆ ≠ 0` vs. `[0, ∞)` boundedness in the non-unstable subspace, concrete `6 × 6` witnesses, and compiling counterexamples for the drift scaling and `η₆` index discrepancies (Sections 2.3, 5).
- `Papers/arxiv_2112_02678/ContinuousControl.lean`: Continuous-time Linear Quadratic Tracking (LQT) reduction to zero-drift Linear Quadratic Regulator (LQR) control in fundamental solution constant space, Riccati completion of squares (`Matrix.lqGameCost_eq_completion_of_squares`), global lower bound, exact feedback attainment, and solved `Fin 2` witness (Section 3.2).
- `Papers/arxiv_2112_02678/ImpulsiveControl.lean`: Impulsive maneuver updates in fundamental solution constant space, reachable-set compactness, convexity, and linear scaling, second-order cone program (SOCP) weak and strong duality, primer-vector complementary slackness, Carathéodory maneuver cardinality bound `N ≤ n`, two-burn modal/STM equivalence, and solved `Fin 2` witness (Section 3.3).
- `Papers/arxiv_2112_02678/J2Perturbation.lean`: $J_2$-perturbed Keplerian gravitational potential, acceleration, exact Fréchet gravity-gradient matrices, symmetry and harmonicity identities, jerk chain-rule identity, specific mechanical energy conservation, Earth-orbit witness, and compiling counterexample to the omitted two-body gravity-gradient term in Eq. (65) (Section 4.2).

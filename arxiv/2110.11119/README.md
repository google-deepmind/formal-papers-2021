# Formalization of `arXiv:2110.11119v1`: *On the Burgers Dynamical System with an External Force and its Koopman Decomposition*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and typographical notes encountered when formalizing Mikhael Balabane, *On the Burgers dynamical system with an external force and its Koopman decomposition*, `arXiv:2110.11119v1` (2021-10-21, `main.tex`).

Throughout the paper (`main.tex` §1, §4.1), $V \in C^\infty([0, 1])$ is a regular, strictly positive potential on $[0, 1]$, $(e_n)_{n \in \mathbb{N}}$ is an $L^2(0, 1)$-orthonormal eigenbasis of $A = -\partial_{xx}^2 + V(x)$ with homogeneous Neumann boundary conditions and increasing positive eigenvalues $0 < \mu_0 < \mu_1 \le \mu_2 \le \cdots$, $e_0(x) > 0$ on $[0, 1]$, $m_0 = \inf_{x \in [0, 1]} e_0(x) > 0$, and $c_n(v_0) = \int_0^1 e_n(x) v_0(x)\,dx$. Both counterexamples below satisfy all standing and local assumptions of `arXiv:2110.11119v1`.

---

### 1. Section 4.1.3, Equation (17) (`main.tex`, lines 260–264): Inequality $c_0(v_0) \ge m_0 \int_0^1 v_0(x)\,dx$

#### Compiled source statement (`arXiv:2110.11119v1`)

Following $m_0 = \inf_{[0, 1]} e_0(x) > 0$ in Equation (16), Section 4.1.3, Equation (17) writes:

$$\forall v_0 \in \mathcal{P}_+ \quad c_0(v_0) = m_0 \int_0^1 v_0(x)\,dx > 0.$$

#### Note

Since $e_0(x) \ge m_0 > 0$ and $v_0(x) > 0$ on $[0, 1]$, integrating $e_0(x) v_0(x) \ge m_0 v_0(x)$ yields the lower bound

$$c_0(v_0) = \int_0^1 e_0(x) v_0(x)\,dx \ge m_0 \int_0^1 v_0(x)\,dx > 0,$$

which is the exact inequality later stated and used in Section 6.7, Equation (63) (`main.tex`, line 843). Equality holds if and only if $e_0(x) \equiv m_0$ is constant on $[0, 1]$, i.e., if and only if $V(x) \equiv \mu_0$ is constant. Whenever $V$ is nonconstant on $[0, 1]$, $e_0$ is nonconstant and $c_0(v_0) > m_0 \int_0^1 v_0(x)\,dx$ for every $v_0 \in \mathcal{P}_+$.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2110_11119/SturmLiouvilleGroundState.lean`)**:
  - `fourierCoeff_zero_ne_groundMin_mul_spatialMean_one_add_sq` constructs the smooth strictly positive potential $V(x) = 1 + x^2$ (`IsRegularPosPotential V`) and initial profile $v_0(x) \equiv 1 \in \mathcal{P}_1 \subset \mathcal{P}_+$ (`TauCeti.W1p.const 1`), and proves `fourierCoeff V 0 (TauCeti.W1p.const 1) ≠ groundMin V * spatialMean (TauCeti.W1p.const 1)` (if equality held, continuity and $e_0(x) \ge m_0$ would force $e_0(x) \equiv m_0$, whence $-\partial_{xx}^2 e_0 + V e_0 = \mu_0 e_0$ gives $V(0) = \mu_0 = V(1)$, contradicting $1 \ne 2$).
- **Amended statements (`Papers/arxiv_2110_11119/SturmLiouvilleGroundState.lean`)**:
  - `groundMin_mul_spatialMean_le_fourierCoeff_zero` proves $m_0 \int_0^1 v_0(x)\,dx \le c_0(v_0)$ for all $v_0 \in \mathcal{P}_+$.
  - `fourierCoeff_zero_pos_of_mem_posH1Set` proves $0 < c_0(v_0)$ for all $v_0 \in \mathcal{P}_+$, and `groundMin_le_fourierCoeff_zero_of_mem_unitMeanPosH1Set` proves $m_0 \le c_0(v_0)$ for all $v_0 \in \mathcal{P}_1$.

---

### 2. Section 5.5, Equation (55) (`main.tex`, lines 630–643): Product Lower Index $i = 0$ in Burgers Koopman Eigen-Observables

#### Compiled source statement (`arXiv:2110.11119v1`)

In Section 5.5, for $m \in \mathbb{N}$ and $\nu = (q_0, \ldots, q_m)$, Equation (54) and Equation (55) state that $e^{-\lambda_\nu t}$ is an eigenvalue of $\mathcal{K}_{\mathcal{B}}^t$ with associated eigen-observable

$$\varphi_\nu = \prod_{i=1}^k \frac{c_{q_i} \circ H}{c_0 \circ H},$$

following line 630 which writes $\nu = (q_0, \ldots, q_m) \in (\mathbb{N} \setminus \{0\})^{m+1}$.

#### Note

In Equation (55), the lower product index is printed as $i = 1$ (with dummy upper limit $k$) instead of $i = 0$ up to $m$, whereas Section 5.3, Equation (49) (`main.tex`, line 570) defines

$$\varphi_\nu(u_0) = \prod_{i=0}^m \frac{c_{q_i}(H(u_0))}{c_0(H(u_0))}$$

with $\nu = (q_0, q_1, \ldots, q_m) \in \mathbb{N} \times (\mathbb{N} \setminus \{0\})^m$ and $\lambda_\nu = \sum_{i=0}^m (\mu_{q_i} - \mu_0)$ (matching Section 4.2.7, Equations (39)–(40)). Omitting the $i = 0$ factor collapses $m = 0$ ($k = 0$) to the empty product $\varphi_{(q_0)} = 1$, which satisfies $\mathcal{K}_{\mathcal{B}}^t(1) = 1 \ne e^{-(\mu_{q_0} - \mu_0)t} \cdot 1$ whenever $q_0 \ge 1$ and $t > 0$ (since $\mu_{q_0} \ge \mu_1 > \mu_0$). In addition, allowing $q_0 = 0$ in $\mathbb{N} \times (\mathbb{N} \setminus \{0\})^m$ includes the stationary $(0, 0)$ sink mode $\varphi_{(0)} = 1$ with $\lambda_{(0)} = 0$, whereas restricting $q_0 \in \mathbb{N} \setminus \{0\}$ covers the strictly decaying non-stationary eigen-observables.

#### Counterexample and amended statements

- **Counterexample (`Papers/arxiv_2110_11119/BurgersKoopman.lean`)**:
  - `not_burgersKoopman_one_eq_exp_eigenval_one` takes the constant potential $V(x) \equiv 1$ (`IsRegularPosPotential V`), $t = 1 > 0$, and $q_0 = 1$, and proves `burgersKoopman V hV 1 1 ≠ Real.exp (-(eigenval V 1 - eigenval V 0) * 1) • (1 : C(L2UnitInterval, ℝ))` because $\mathcal{K}_{\mathcal{B}}^1(1)(0) = 1 > e^{-(\mu_1 - \mu_0)}$.
- **Amended statements (`Papers/arxiv_2110_11119/BurgersKoopman.lean`)**:
  - `burgersKoopman_phiObservableCont` proves $\mathcal{K}_{\mathcal{B}}^t(\varphi_\nu) = e^{-\lambda_\nu t} \varphi_\nu$ for all $t \ge 0$ and all $\nu = (q_0, q_1, \ldots, q_m) \in \mathbb{N} \times (\mathbb{N} \setminus \{0\})^m$ using the full product $\varphi_\nu(u_0) = \prod_{i=0}^m \frac{c_{q_i}(H(u_0))}{c_0(H(u_0))}$ from Equation (49).

---

### 3. Minor Typographical Notes in `arXiv:2110.11119v1`

For completeness, the following self-evident printing typos in `main.tex` are resolved transparently in the formalization:

- **Section 1, Equation (2) (`main.tex`, line 96)**: the spatial integral is printed as $\int_0^t V(x)\tilde{v}(t, x)\,dx$ instead of $\int_0^1 V(x)\tilde{v}(t, x)\,dx$ (as written in Section 3.1 line 160 and Section 4.2.1, Equation (25) line 321).
- **Section 4.2.7, Equation (40) (`main.tex`, line 456)**: the upper summation limit in $\lambda_\nu = \sum_{i=0}^k (\mu_{q_i} - \mu_0)$ is printed as $k$ instead of $m$.
- **Section 6.8, Equation (67) and $h_4(t)$ (`main.tex`, lines 903 and 916)**: the exponent index is printed as $\mu_{q_0} - \mu_0$ inside the $q$-sum of $h_3(t, u_0)$ (instead of $\mu_q - \mu_0$, as in line 899) and as $\mu_{q_0 - \mu_0}$ in $h_4(t)$ (instead of $\mu_q - \mu_0$, as in line 910).

## Source & Attribution

- **Title**: *On the Burgers dynamical system with an external force and its Koopman decomposition*
- **Author(s)**: Mikhael Balabane
- **Copyright**: Copyright © 2021 Mikhael Balabane (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2110.11119 (`arXiv:2110.11119v1`, submitted 2021-10-21)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2110_11119.lean` and `Papers/arxiv_2110_11119/*.lean`) together with `README.md` are an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its definitions, differential equations, spectral theory, and Koopman decompositions in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2110.11119v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Formalized under standard Lean axioms**:
  - Canonical function spaces $L^2(0, 1)$, $H^1(0, 1)$, and $H^s(0, 1)$ on the unit interval, the positive cone $\mathcal{P}_+ \subset H^1(0, 1)$, the unit-mean positive manifold $\mathcal{P}_1 \subset H^1(0, 1)$, regular strictly positive forcing potentials $V \in C^\infty([0, 1])$, and the Koopman multi-index set $\mathcal{B} = \bigsqcup_{m \in \mathbb{N}} \mathbb{N} \times (\mathbb{N} \setminus \{0\})^m$ (Sections 1, 2, 4.2.7, 4.2.9).
  - The Cole–Hopf transformation $C : \mathcal{P}_+ \to L^2(0, 1)$ and inverse Hopf transformation $H : L^2(0, 1) \to \mathcal{P}_1$, homeomorphism $L^2(0, 1) \simeq_t \mathcal{P}_1$, positive scalar invariance $C(\delta v) = C(v)$, and $C^k$ smoothness transfer (Section 2).
  - Spectral theory of the Neumann Sturm–Liouville operator $A = -\partial_{xx}^2 + V(x)$ on $[0, 1]$: coercive symmetric quadratic form on $H^1(0, 1)$, Rellich compact embedding $H^1(0, 1) \hookrightarrow L^2(0, 1)$, $C^\infty([0, 1])$ classical regularity and Neumann boundary conditions of eigenfunctions $(e_n)_{n \in \mathbb{N}}$, strict positivity and simplicity of the ground state $e_0(x) \ge m_0 > 0$ ($\mu_0 < \mu_1$), Weyl lower bound $n^2 \pi^2 + \inf V \le \mu_n$, reciprocal summability $\sum_{n=0}^\infty \mu_n^{-1} < \infty$, and uniform bounds on $\|e_n\|_{H^1}$, $\sup |e_q|$, $|c_q(w)|$, and $\sup |e_q'|$ (Sections 4.1.3, 6.2, 6.4, 6.8).
  - The linear Neumann heat semiflow $\Phi_{\mathcal{H}}^t$, energy uniqueness, arbitrary-order $L^2 \to H^s$ smoothing $\|v(t)\|_{H^s} \le (C_s / \sqrt{t^s}) \|v_0\|_{L^2}$, spatial-temporal $C^\infty$ regularity for $t > 0$, parabolic minoration $v(t, x) \ge e^{-t \sup V} \inf v_0$, invariance of $\mathcal{P}_+$, spatial mean lower bound $g(t) \ge e^{-t \sup V} \int_0^1 v_0$, asymptotic mean and uniform estimates (Equations (20), (21)) with explicit decreasing function $h_1(t)$, and the linear Koopman semigroup $\mathcal{K}_{\mathcal{H}}^t$ (Sections 4.1, 6.1, 6.2).
  - The nonlocal nonlinear Neumann heat flow $\Phi_{\mathcal{N}}^t$ for $\partial_t \tilde{v} = \partial_{xx}^2 \tilde{v} - V \tilde{v} + (\int_0^1 V \tilde{v})\tilde{v}$, Grönwall link $D(t)\tilde{v}(t) = \Phi_{\mathcal{H}}^t(v_0)$ (reducing to $g(t)\tilde{v}(t) = v(t)$ on $\mathcal{P}_1$), Duhamel minoration and positivity invariance of $\mathcal{P}_+$, spatial mean ODE $\tilde{g}'(t) = (\int_0^1 V \tilde{v})(\tilde{g}(t) - 1)$ and trichotomy ($\tilde{g}_0 < 1$, $\tilde{g}_0 = 1$, $\tilde{g}_0 > 1$), global existence for $\tilde{g}_0 \le 1$, $C^\infty([0, 1])$ regularity for $\tilde{g}_0 = 1$, finite-time simultaneous blow-up via Riccati inequality and rescaled profile $\tilde{z} = \tilde{v}/\tilde{g}$ for $\tilde{g}_0 > 1$, unique steady state $\tilde{f}_0 = e_0 / \int_0^1 e_0$ and global sink convergence on $\mathcal{P}_1$, multiplicative Koopman semigroup $\mathcal{K}_{\mathcal{N}}^t$, ordered Koopman expansion (Equation (42)) on $\Omega_{\mathcal{N}}$, and $\sup$-norm absolute convergence (Equation (46)) on $\tilde{\Omega}_{\mathcal{N}}$ (Sections 3.2, 4.2, 6.3, 6.4).
  - The forced viscous Burgers dynamical system $\partial_t u + u\partial_x u = \partial_{xx}^2 u + 2\partial_x V$ with homogeneous Dirichlet boundary conditions on $[0, 1]$, bidirectional Cole–Hopf differential equivalence with the linear and nonlinear heat equations, global semiflow $\Phi_{\mathcal{B}}^t$ on $L^2(0, 1)$, spatial $C^\infty([0, 1])$ regularity for $t > 0$, unique steady state $s_0 = -2\partial_x e_0 / e_0$ and global sink convergence in $L^2(0, 1)$ and uniformly on $[0, 1]$, multiplicative Koopman semigroup $\mathcal{K}_{\mathcal{B}}^t$ and eigen-observables $\varphi_\nu$, ordered Koopman expansion (Equation (50)) for $t > \tau_{\mathcal{B}}(u_0)$ and on $\Omega_{\mathcal{B}}(\theta_0)$, and $\sup$-norm absolute convergence (Equation (64)) for $t > \tilde{\tau}_{\mathcal{B}}(u_0)$ and on $\tilde{\Omega}_{\mathcal{B}}(\theta_0)$, plus a joint non-vacuity witness on $V(x) = 1 + x^2$ (Sections 3.1, 5, 6.5–6.8).

## Module Mapping

| Source Section (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1, §2, §4.2.7, §4.2.9 | $L^2(0, 1)$, $H^1(0, 1)$, $H^s(0, 1)$, cones $\mathcal{P}_+, \mathcal{P}_1$, regular positive potentials $V$, Koopman multi-indices $\mathcal{B}$ | [`Basic.lean`](Papers/arxiv_2110_11119/Basic.lean) |
| §2 (Eqs. (4), (5)) | Cole–Hopf transforms $C, H$, homeomorphism $L^2(0, 1) \simeq_t \mathcal{P}_1$, scaling invariance, $C^k$ regularity | [`ColeHopf.lean`](Papers/arxiv_2110_11119/ColeHopf.lean) |
| §4.1.3 | Variational quadratic form for $-\partial_{xx}^2 + V$, coercivity, Rellich compactness $H^1 \hookrightarrow L^2$, raw eigenbasis | [`SturmLiouvilleForm.lean`](Papers/arxiv_2110_11119/SturmLiouvilleForm.lean) |
| §4.1.3 (Eqs. (13), (16)) | $C^\infty([0, 1])$ regularity, Neumann boundary conditions, strict positivity of $e_0$ on $[0, 1]$ | [`SturmLiouvilleRegularity.lean`](Papers/arxiv_2110_11119/SturmLiouvilleRegularity.lean) |
| §4.1.3 (Eqs. (14), (15)) | Canonical Sturm–Liouville eigenbasis `(e_n)`, eigenvalues `(μ_n)`, Fourier coefficients `c_n`, Parseval identities | [`SturmLiouvilleBasis.lean`](Papers/arxiv_2110_11119/SturmLiouvilleBasis.lean) |
| §4.1.3 (Eqs. (16), (17)), §6.7 (Eq. (63)) | Ground-state minimum $m_0 > 0$, simplicity $\mu_0 < \mu_1$, lower bound $c_0(v_0) \ge m_0 \int_0^1 v_0$, counterexample to equality | [`SturmLiouvilleGroundState.lean`](Papers/arxiv_2110_11119/SturmLiouvilleGroundState.lean) |
| §6.2, §6.4, §6.8 | Weyl bound $n^2\pi^2 + \inf V \le \mu_n$, $\sum \mu_n^{-1} < \infty$, bounds on $\|e_n\|_{H^1}$, $\sup |e_q|$, $|c_q|$, $\sup |e_q'|$ | [`SturmLiouvilleEstimates.lean`](Papers/arxiv_2110_11119/SturmLiouvilleEstimates.lean) |
| §4.1.1, §4.1.3, §4.1.6 | Linear Neumann heat semiflow $\Phi_{\mathcal{H}}^t$, energy uniqueness, $H^1$ estimates, $C^\infty$ regularity, linear Koopman flow $\mathcal{K}_{\mathcal{H}}^t$ | [`LinearHeatFlow.lean`](Papers/arxiv_2110_11119/LinearHeatFlow.lean) |
| §4.1.1 (line 221) | Arbitrary-order Sobolev smoothing $\|v(t)\|_{H^s} \le (C_s / \sqrt{t^s}) \|v_0\|_{L^2}$ for $t > 0$ | [`LinearHeatHsSmoothing.lean`](Papers/arxiv_2110_11119/LinearHeatHsSmoothing.lean) |
| §4.1.2 (Eq. (12)), §4.1.4 (Eq. (19)), §4.1.5 (Eqs. (20), (21)), §6.1–§6.2 | Parabolic minoration, invariance of $\mathcal{P}_+$, mean bound $g(t)$, asymptotic estimates with $h_1(t)$ and $h_1^{-1}$ | [`LinearHeatEstimates.lean`](Papers/arxiv_2110_11119/LinearHeatEstimates.lean) |
| §3.2 (Eqs. (7), (8)), §4.2 (Eq. (25)) | Nonlocal nonlinear heat solutions, denominator $D(t)$, Grönwall rescaling $D(t)\tilde{v} = v$, uniqueness & semiflow $\Phi_{\mathcal{N}}^t$ | [`NonlinearHeatFlow.lean`](Papers/arxiv_2110_11119/NonlinearHeatFlow.lean) |
| §4.2.1–§4.2.6 (Eqs. (26), (29), (31), (35)) | Duhamel positivity, mean ODE & trichotomy, global existence ($\tilde{g}_0 \le 1$), $C^\infty$ regularity ($\tilde{g}_0 = 1$), blow-up ($\tilde{g}_0 > 1$), steady state $\tilde{f}_0$ & sink | [`NonlinearHeatDynamics.lean`](Papers/arxiv_2110_11119/NonlinearHeatDynamics.lean) |
| §4.2.7–§4.2.9, §6.3–§6.4 (Eqs. (42), (46), (47)) | Nonlinear heat Koopman observables $\psi_\nu$, modes $b_\nu$, $h_2(t)$, $\tau_{\mathcal{N}}, \tilde{\tau}_{\mathcal{N}}$, basins $\Omega_{\mathcal{N}}, \tilde{\Omega}_{\mathcal{N}}$, series convergence | [`NonlinearHeatSpectral.lean`](Papers/arxiv_2110_11119/NonlinearHeatSpectral.lean) |
| §4.2.7–§4.2.9 (Eqs. (36), (38)–(40), (42), (46)) | Nonlinear heat Koopman operator $\mathcal{K}_{\mathcal{N}}^t$ on $C(\mathcal{P}_1, \mathbb{R})$, eigen-observables, ordered & unconditional decompositions | [`NonlinearHeatKoopman.lean`](Papers/arxiv_2110_11119/NonlinearHeatKoopman.lean) |
| §1 (Eq. (1)), §3.1, §3.2 (Eq. (9)), §5.1 | Forced viscous Burgers PDE, bidirectional Cole–Hopf equivalence, global semiflow $\Phi_{\mathcal{B}}^t$, $C^\infty$ spatial regularity | [`BurgersFlow.lean`](Papers/arxiv_2110_11119/BurgersFlow.lean) |
| §5.2 (Eq. (48)), §6.5 | Unique Burgers steady state $s_0 = -2\partial_x e_0 / e_0$ and global sink convergence in $L^2(0, 1)$ and uniformly on $[0, 1]$ | [`BurgersSink.lean`](Papers/arxiv_2110_11119/BurgersSink.lean) |
| §5.3–§5.5, §6.5–§6.8 (Eqs. (49), (64)) | Burgers Koopman observables $\varphi_\nu$, modes $a_\nu$, $h_3, h_4, h_5$, $\tilde{\tau}_{\mathcal{B}}$, $\tilde{\Omega}_{\mathcal{B}}(\theta_0)$, ordered & unconditional series | [`BurgersSpectral.lean`](Papers/arxiv_2110_11119/BurgersSpectral.lean) |
| §5.3–§5.5, §6.5–§6.8 (Eqs. (50), (52), (55), (56), (64)) | Burgers Koopman operator $\mathcal{K}_{\mathcal{B}}^t$, eigen-observables, $\tau_{\mathcal{B}}$, $\Omega_{\mathcal{B}}(\theta_0)$, Koopman decompositions & non-vacuity witness | [`BurgersKoopman.lean`](Papers/arxiv_2110_11119/BurgersKoopman.lean) |
| Umbrella re-export | Re-exports all eighteen modules under `namespace Papers.arxiv_2110_11119` | [`Papers/arxiv_2110_11119.lean`](Papers/arxiv_2110_11119/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2110_11119
lake exe module-system Papers.arxiv_2110_11119
```

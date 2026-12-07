# Advances in Trajectory Optimization for Space Vehicle Control (`arXiv:2108.02335v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four items record mathematical discrepancies observed in Malyuta, Yu, Elango, and Açıkmeşe, *Advances in Trajectory Optimization for Space Vehicle Control* (`arXiv:2108.02335v2`, 2021-08-04). Each discrepancy is verified by a compiling Lean 4 counterexample on canonical carriers satisfying the paper's standing assumptions, paired with a proved amended theorem in [`Papers/arxiv_2108_02335/Errata.lean`](Papers/arxiv_2108_02335/Errata.lean). All paper declarations live inside `namespace Papers.arxiv_2108_02335`.

### 1. Sign Discrepancy in the ZOH Initial-Value Solution (Section 2.2.2)

- **Source location (`arXiv:2108.02335v2`)**: Section 2.2.2 (*Zeroth-Order Hold Discretization*), displayed left-pseudoinverse initial-value solution for `X_{2:}`.
- **Note**: From `F X = G U` and the column partition `F X = F₁ x₁ + F_{2:} X_{2:}`, isolating the tail blocks gives `F_{2:} X_{2:} = G U - F₁ x₁`, so left-pseudoinverting yields `X_{2:} = F_{2:}⁺ (G U - F₁ x₁)`. The displayed initial-value formula in Section 2.2.2 writes `X_{2:} = F_{2:}⁺ (F₁ x₁ + G U)`, reversing the sign of the unforced initial-state response.
- **Counterexample (`Papers.arxiv_2108_02335.Dynamics.erratum_zoh_solution_sign_counterexample` in `Papers/arxiv_2108_02335/Errata.lean`)**: On a `1`-step (`2`-node) uniform grid over `[0, 1]` for the scalar continuous-time LTI system `x'(t) = -x(t) + u(t)` (`Ã = [[-1]]`, `B̃ = [[1]]`, `h = 1`) with `x₁ = ![1]` and `U = 0`, the exact continuous-time solution `x(t) = e^{-t}` gives `zohInitState X = x₁`, `F X = G U`, and `zohTailState X (0, 0) = e⁻¹`, whereas `((F₂ᵀ F₂)⁻¹ F₂ᵀ) (F₁ x₁ + G U)` evaluates to `-e⁻¹ ≠ e⁻¹`.
- **Amended statement (`Papers.arxiv_2108_02335.Dynamics.erratum_zoh_solution_repaired` in `Papers/arxiv_2108_02335/Errata.lean`; `Papers.arxiv_2108_02335.Dynamics.zoh_ivp_repaired_solution` in `Papers/arxiv_2108_02335/Discretization.lean`)**: For any matrices `A, B`, grid horizon `M`, initial state `x₁`, and stacked `(X, U)` with `zohInitState X = x₁`, `F X = G U` holds if and only if `zohTailState X = ((F₂ᵀ F₂)⁻¹ F₂ᵀ) (G U - F₁ x₁)`.

### 2. Missing Boundary Factor at `τ = -1` in the CGL Root Polynomial (Section 2.2.4)

- **Source location (`arXiv:2108.02335v2`)**: Section 2.2.4 (*Pseudospectral Discretization*), prose immediately preceding the Chebyshev–Gauss–Lobatto (CGL) temporal grid definition.
- **Note**: The text describes CGL nodes as the roots of `(1 - τ)^2 c'_{N-1}(τ) = 0` rather than `(1 - τ^2) T'_{N-1}(τ) = 0`. Because `(1 - τ)^2` vanishes only at `τ = +1`, the polynomial `(1 - τ)^2 T'_{N-1}(τ)` fails to vanish at the left CGL boundary node `τ = -1`.
- **Counterexample (`Papers.arxiv_2108_02335.Polynomial.Chebyshev.erratum_cgl_root_poly_counterexample` in `Papers/arxiv_2108_02335/Errata.lean`)**: For every `N ≥ 2`, the initial CGL node `τ = cglNode N ⟨0, _⟩ = -1 ∈ [-1, 1]` satisfies `((1 - X)^2 * (T ℝ (N - 1)).derivative).eval (-1) = 4 * (-1)^N * (N - 1)^2 ≠ 0`, so `-1` is not a root of `(1 - X)^2 * T'_{N-1}(X)`.
- **Amended statement (`Papers.arxiv_2108_02335.Polynomial.Chebyshev.erratum_cgl_root_poly_repaired` in `Papers/arxiv_2108_02335/Errata.lean`; `Papers.arxiv_2108_02335.Dynamics.cgl_grid_and_root_characterization` in `Papers/arxiv_2108_02335/Discretization.lean`)**: For every `N ≥ 2` and `τ : ℝ`, `τ` is a root of `(1 - X^2) * (T ℝ (N - 1)).derivative` if and only if `τ = cglNode N k` for some `k : Fin N`.

### 3. Sign and Missing `Ã = 0` Hypothesis in the LGR Integral Form (Section 2.2.4)

- **Source location (`arXiv:2108.02335v2`)**: Section 2.2.4 (*Pseudospectral Discretization*), Legendre–Gauss–Radau (LGR) integral-form display for `F_{2:}⁻¹ F₁` and `X_{2:}`.
- **Note**: For LG/LGR collocation with global dynamics matrix `F = 2 t_f⁻¹ D ⊗ I_{n_x} - I_{|C|} ⊗ Ã`, the text states `F_{2:}⁻¹ F₁ = 1 ⊗ I_{n_x}` and `X_{2:} = -(1 ⊗ I_{n_x}) x₁ + F_{2:}⁻¹ G U`. Two issues arise:
  1. Even for the pure integrator (`Ã = 0`), since constant trajectories lie in `ker D`, the differentiation matrix obeys `D_{2:}⁻¹ D₁ = -1` (hence `F_{2:}⁻¹ F₁ = -(1 ⊗ I_{n_x})`), so solving `F₁ x₁ + F_{2:} X_{2:} = G U` yields `X_{2:} = +(1 ⊗ I_{n_x}) x₁ + F_{2:}⁻¹ G U` with a `+` sign rather than `-(1 ⊗ I_{n_x}) x₁`.
  2. When `Ã ≠ 0`, `F_{2:}⁻¹ F₁` depends on `Ã` and generally differs from `±(1 ⊗ I_{n_x})`.
- **Counterexamples (`Papers/arxiv_2108_02335/Errata.lean`)**:
  - `Papers.arxiv_2108_02335.Dynamics.erratum_lgr_integral_form_sign_counterexample` (`Ã = 0`, 2-node LGR grid `τ = Quadrature.lgrNode 2 = ![-1, 1/3]`, `c = ![τ 1]`, `t_f = 2`, `n_x = 1`, `B̃ = 1`): `IsUnit F₂` holds and `F₂⁻¹ F₁ = -(1 ⊗ I) ≠ 1 ⊗ I`; for `x₁ = ![1]` and `U = 0`, the true solution `X_{2:} = ![1]` satisfies `F X = G U`, whereas `-(1 ⊗ I) x₁ + F₂⁻¹ G U` evaluates to `![-1] ≠ ![1]`.
  - `Papers.arxiv_2108_02335.Dynamics.erratum_lgr_integral_form_nonzero_A_counterexample` (`Ã = [[1]]`, same 2-node LGR grid): `IsUnit F₂` holds, `(F₂⁻¹ F₁) (0, 0) 0 = 3`, so `F₂⁻¹ F₁` equals neither `1 ⊗ I` nor `-(1 ⊗ I)`, and the unique solution for `x₁ = ![1], U = 0` is `X_{2:} = ![-3]`.
- **Amended statement (`Papers.arxiv_2108_02335.Dynamics.erratum_lgr_integral_form_repaired` in `Papers/arxiv_2108_02335/Errata.lean`; `Papers.arxiv_2108_02335.Dynamics.lgr_integral_form_zero_A` and `Papers.arxiv_2108_02335.Dynamics.pseudo_ivp_general_A` in `Papers/arxiv_2108_02335/Discretization.lean`)**: For `Ã = 0` and invertible `D_{2:}`, `F_{2:}⁻¹ F₁ = -(1 ⊗ I)` and `X_{2:} = +(1 ⊗ I) x₁ + F_{2:}⁻¹ G U`; for general `Ã` with invertible `F_{2:}`, `X_{2:} = -F_{2:}⁻¹ F₁ x₁ + F_{2:}⁻¹ G U`.

### 4. Terminal Velocity Typo in the Rendezvous Problem (Section 3.2)

- **Source location (`arXiv:2108.02335v2`)**: Section 3.2 (*Rendezvous and Proximity Operations*), final terminal boundary constraint of the rendezvous optimal control problem.
- **Note**: The terminal boundary line writes `r(t_f) = r̂(t_f), ṙ(t_f) = r̂(t_f)`, equating the chaser's terminal velocity `ṙ(t_f)` to the target spacecraft's terminal position `r̂(t_f)` rather than the target spacecraft's terminal velocity `r̂̇(t_f)`.
- **Counterexample (`Papers.arxiv_2108_02335.Dynamics.erratum_rendezvous_terminal_vel_counterexample` in `Papers/arxiv_2108_02335/Errata.lean`)**: For any circular Keplerian target orbit `r̂(t) = (R cos(ω t), R sin(ω t), 0)` with `R > 0`, `ω > 0`, and any `t_f ≥ 0`, the exact zero-thrust rendezvous trajectory `r = r̂`, `T = 0`, `m = 1` satisfies all dynamics, control, and cone constraints together with `r(t_f) = r̂(t_f)` and `r'(t_f) = r̂'(t_f)`, yet `r'(t_f) ≠ r̂(t_f)` because `r̂(t_f) · r̂'(t_f) = 0 ≠ R² = r̂(t_f) · r̂(t_f)`.
- **Amended statement (`Papers.arxiv_2108_02335.Dynamics.erratum_rendezvous_terminal_vel_repaired` in `Papers/arxiv_2108_02335/Errata.lean`; `Papers.arxiv_2108_02335.Dynamics.IsRendezvousFeasible` in `Papers/arxiv_2108_02335/LandingAndRendezvous.lean`)**: Replacing the terminal velocity constraint by `HasDerivAt r (rHat' tf) tf` recovers physical docking along arbitrary time-varying target orbits.

## Source & Attribution

- **Title**: *Advances in Trajectory Optimization for Space Vehicle Control*
- **Authors**: Danylo Malyuta, Yue Yu, Purnanand Elango, Behçet Açıkmeşe
- **Copyright**: Copyright © 2021 the authors (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2108.02335v2](https://arxiv.org/abs/2108.02335v2) (`arXiv:2108.02335v2`, 2021-08-04; *Annual Reviews in Control* survey preprint)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source material and adapted work are provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (all `.lean` modules under `Papers/arxiv_2108_02335/`, exposing `Papers.arxiv_2108_02335.*`, as well as `README.md`) is an AI-generated adapted work formalizing mathematical definitions, problem formulations, theorems, and proofs from `arXiv:2108.02335v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, optimal control problem formulations, discretization equivalences, convexification and switching results, guidance laws, conservation laws, and linear-algebraic reductions across Sections 1–3 (`1`, `2.1`–`2.6`, `3.1`–`3.6`) of `arXiv:2108.02335v2`. Section 4 (*Outlook*, covering a summary software tooling table and narrative perspectives on guaranteed performance and reinforcement learning) contains no formal mathematical theorems and is omitted from formalization.

Every theorem and counterexample across the paper modules is proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms. Four statement discrepancies in `arXiv:2108.02335v2` are formally shown not to hold as stated via counterexample and paired with sharp amended theorems (summarized in `## Formalization Notes` and proved in `Papers.arxiv_2108_02335.Errata`).

## Module Map

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2108_02335.OptimalControlAndHomotopy`](Papers/arxiv_2108_02335/OptimalControlAndHomotopy.lean) | Sec. 1, 2.1, 2.3, 2.4, 2.6 | General optimization local-to-global optimality, MIP/NLP nonconvexity equivalence, continuous-time Bolza OCP, mixed continuous-binary control lifting, linear/Newton/fixed-point homotopy zero curves and failure phenomena, convex set/function segment characterizations and discrete convex OCP, SCP/PTR subproblems and zero-tolerance fixed-point soundness, and MPC strict convexity, uniqueness, and Riccati LQR equivalence. |
| [`Papers.arxiv_2108_02335.Discretization`](Papers/arxiv_2108_02335/Discretization.lean) | Sec. 2.2 (`2.2.1`–`2.2.4`) | LTI/linearized ODEs and mass–spring–damper equivalence, exact uniform-grid ZOH discretization vs. Forward Euler truncation and stacked IVP, explicit 4-stage RK4 matrix update equivalence, $O(h^5)$ matrix-exponential error, and column-sharing shift matrix, and global/adaptive pseudospectral collocation, Weierstrass approximation, CGL root characterization, LGR integral form (`Ã = 0`), and quadrature convergence. |
| [`Papers.arxiv_2108_02335.ConvexificationAndSwitching`](Papers/arxiv_2108_02335/ConvexificationAndSwitching.lean) | Sec. 2.3, 2.5 | 3D thrust-annulus to second-order cone lossless convexification (LTI, Bolza, Pontryagin, and double-integrator witness), unit-quaternion quadratic keep-out diagonal-shift convexification, Big-$M$ and scalar/compound Boolean state-triggered constraints vs. bidirectional LCP, $\mathcal{S}$-procedure / Yakubovich $\mathcal{S}$-lemma / SOS nonnegativity certificates, and RASHS/CSC sigmoid homotopy convergence. |
| [`Papers.arxiv_2108_02335.LandingAndRendezvous`](Papers/arxiv_2108_02335/LandingAndRendezvous.lean) | Sec. 3.1–3.3 | D'Souza minimum-energy problem, ZEM/ZEV, global optimality of E-Guidance, and Apollo guidance law, 2007 log-mass PDG convexification and glideslope SOC bridge, spacecraft rendezvous with Clohessy–Wiltshire ZOH link, supporting/external ellipsoidal halfspace separation, and minimum-impulse-bit MILP/NLP equivalence, and rotating-frame Coriolis/centrifugal derivation for small-body landing. |
| [`Papers.arxiv_2108_02335.AttitudeEndoAndOrbit`](Papers/arxiv_2108_02335/AttitudeEndoAndOrbit.lean) | Sec. 3.4–3.6 | Quaternion kinematics, Euler rigid-body energy/angular-momentum conservation, and celestial boresight keep-out, Goddard rocket and exact rank-nullity reduced transversality equivalence, two-stage ascent AoA convexification, exponential density, orthogonal lift/drag load, Detra–Kemp–Riddell peak-heating epigraph reduction, and bank-angle convexification, and Keplerian angular momentum, mechanical energy, and Laplace–Runge–Lenz eccentricity conservation. |
| [`Papers.arxiv_2108_02335.Errata`](Papers/arxiv_2108_02335/Errata.lean) | Sec. 2.2.2, 2.2.4, 3.2 | Machine-checked counterexamples on canonical carriers satisfying the paper's standing assumptions alongside the corresponding amended theorems for the four statement discrepancies in `arXiv:2108.02335v2`. |

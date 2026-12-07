# Reduced Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations (`arXiv:2111.00597`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical theory, algorithms, and PDE model formulations from
Saskia Dietze and Martin A. Grepl, *"Reduced Order Model Predictive Control for Parametrized
Parabolic Partial Differential Equations"* (`arXiv:2111.00597v2`, updated `2022-10-25`, compiled
source `rb_mpc_arxiv.tex` and included proof fragments). All declarations live inside
`namespace Papers.arxiv_2111_00597`, and every proof depends solely on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom or external axioms.

## Formalization Notes

The notes below record statement-level discrepancies and explicit formalization hypotheses
identified during formal verification of Saskia Dietze and Martin A. Grepl, *"Reduced Order Model
Predictive Control for Parametrized Parabolic Partial Differential Equations"* (`arXiv:2111.00597v2`,
updated `2022-10-25`, compiled source `rb_mpc_arxiv.tex` and included proof fragments). Every
discrepancy below holds under all standing assumptions of the paper and is accompanied by a
machine-checked counterexample on genuine carriers in `Papers/arxiv_2111_00597/Errata.lean`
together with its adjusted formulation in the main formalization.

### 1. Missing Factor of `2` on the Terminal Observation Weight `σ₂²` in Lemma 2.6 and Proposition 2.7

- **Compiled locations (`arXiv:2111.00597v2`)**:
  - `rb_mpc_arxiv.tex`, Section 2.2.2, Lemma 2.6, eq. (56) (line 774), and consequently
    Proposition 2.7, eqs. (57) and (59) (lines 786–805).
  - Source proof fragment `AuxLem_OptErrAdj_Proof.tex`, eq. (118) (lines 36–39; unnumbered summary
    inequality at lines 52–55).
- **Note**:
  In eq. (56) (`rb_mpc_arxiv.tex`, line 774), the terminal state-error contribution inside
  `Δ_N^{p,*,k}(μ)` is stated with coefficient `σ₂² / 2`:
  $$\Delta^{p,\ast,k}_N(\mu) = \left(\frac{2\tau}{\alpha_{\mathrm{LB}}}\sum_{k'=k}^K \|r_p^{k'}\|_{Y'}^2 + \left(\frac{2C_D^4 \sigma_1^2}{\alpha_{\mathrm{LB}}^2} + \frac{\sigma_2^2}{2}\right)\left(\Delta_N^{y,\ast,K}(\mu)\right)^2\right)^{1/2}.$$
  However, in the proof (`AuxLem_OptErrAdj_Proof.tex`, eq. (118), lines 37–38), Young's
  inequality on `2 σ₂ (e_y^K, e_p^K)_D` yields `σ₂² |e_y^K|_D² + |e_p^K|_D²`, and absorbing
  `|e_p^K|_D² ≤ m(e_p^K, e_p^K)` cancels only the coefficient `1` on the left-hand side of
  `2 m(e_p^K, e_p^K)` (leaving `m(e_p^1, e_p^1)` unhalved), so the coefficient of `(e_y^K, e_y^K)_D`
  in line 54 is already `σ₂²` (not `σ₂² / 2`). Equivalently, setting `c = 1/2` in Young's inequality
  gives `2 σ₂² |e_y^K|_D² + (1/2) |e_p^K|_D²`, which after scaling by `2` still never drops below
  `σ₂²`. Under `0 < σ₂`, `paperDeltaOptAdjoint` and `paperDeltaOptCostUnconstrained` /
  `paperDeltaOptCostConstrained` with `σ₂² / 2` strictly underestimate the true adjoint energy error
  and cost error.
- **Counterexamples (`Papers/arxiv_2111_00597/Errata.lean`)**:
  On the 2D Hilbert-space instance `adjointErrataOcp` (`dim Y = 2`, `Y_N = ℝ ∙ e₀`, `τ = 1/10`,
  `σ₁ = 1/10`, `σ₂ = 4`, `λ = 1`, `y₀ = e₁ ∉ Y_N`):
  - `counterexample_paperDeltaOptAdjoint` proves `paperDeltaOptAdjoint < ⫼p* - p_N*⫼_p`.
  - `counterexample_paperDeltaOptCostConstrained` proves `paperDeltaOptCostConstrained < J* - J_N*`
    on box `[-1, 1]`.
  - `counterexample_paperDeltaOptCostUnconstrained` proves `paperDeltaOptCostUnconstrained < |J* - J_N*|`
    on `Set.univ`.
- **Formalized statement**:
  Replacing `σ₂² / 2` by `σ₂²` in `deltaOptAdjoint` and `tvDeltaOptAdjoint` validates all bounds
  (proved in `CostErrorBounds.lean`: `adjointEnergyNorm_error_le_deltaOptAdjoint`,
  `costFunctional_sub_le_deltaOptCostConstrained`, `abs_costFunctional_sub_le_deltaOptCostUnconstrained`,
  and their `TimeVaryingErrorBounds.lean` / `ZeroInit` counterparts).

### 2. Backward Euler Time-Stepping Does Not Commute with Exponential Time-Scaling in Section 4.2

- **Compiled locations (`arXiv:2111.00597v2`)**:
  `rb_mpc_arxiv.tex`, Section 4.2, Proposition 4.1 (eq. (83)), cost identity eq. (87), and
  Proposition 4.2 (eqs. (88)–(89)) (lines 1223–1282).
- **Note**:
  In continuous time (Section 4.1), substituting `ŷ_e(t) = e^{-δ t} y_e(t)` transforms
  `(d/dt) m(y_e, v) + a(y_e, v) = b(u_e, v)` into `(d/dt) m(ŷ_e, v) + (a + δ m)(ŷ_e, v) = b(û_e, v)`.
  In discrete time (Section 4.2), however, standard Backward Euler on the untransformed problem `(P)`
  uses `(m(y^k - y^{k-1}, v))/τ + a(y^k, v) = b(u^k, v)`, whereas Backward Euler on the transformed
  problem `(\hat{P})` uses `(m(ŷ^k - ŷ^{k-1}, v))/τ + (a + δ m)(ŷ^k, v) = b(û^k, v)`. Expanding
  `ŷ^k = e^{-δ k τ} y^k` yields `e^{-δ τ} m(y^k, v) - m(y^{k-1}, v) + τ e^{-δ τ} (a + δ m)(y^k, v) = τ e^{-δ τ} b(u^k, v)`,
  which differs from standard Backward Euler for `(P)` whenever `δ > 0` and `τ > 0` (since
  `e^{δ τ} ≠ 1 + δ τ`). Consequently, when `(y*, u*)` and `(y_N*, u_N*)` denote solutions of the
  untransformed Backward Euler problems `(P)` and `(P_N)` rather than exponential reconstructions
  from `(\hat{P})` and `(\hat{P}_N)`, eqs. (83), (87), (88), and (89) fail even when all transformed
  reduced residuals vanish.
- **Counterexamples (`Papers/arxiv_2111_00597/Errata.lean`)**:
  On the 2D Gårding-coercive instance (`δ = 1`, `τ = 1`, `K = 1`, `Y_N = ℝ ∙ e₀`, `y₀ = 0 ∈ Y_N`,
  `u_d^1 = 1`) where the transformed system is decoupled diagonal so all transformed reduced
  residuals vanish (`\hat{Δ}_N^{u,*} = 0`, `\hat{Δ}_N^{J,*} = 0`), yet the untransformed system
  couples `e₀` and `e₁`:
  - `counterexample_section42_controlErrorBound`: `‖u* - u_N*‖_U = 1888 / 3437 > 0 = e^1 \hat{Δ}_N^{u,*}`.
  - `counterexample_section42_costIdentity`: `J(y*, u*) = 205 / 491 ≠ 1 / 22 = \hat{J}(\hat{y}*, \hat{u}*)`,
    and `k ↦ e^{-δ k τ} y*^k` does not satisfy the transformed Backward Euler equation.
  - `counterexample_section42_costErrorBoundConstrained` and
    `counterexample_section42_costErrorBoundUnconstrained`:
    `J(y*, u*) - J(y_N*, u_N*) = 944 / 3437 > 0 = \hat{Δ}_N^{J,*}`.
- **Formalized statement**:
  Defining `(y*, u*)` and `(y_N*, u_N*)` by exponential reconstruction from `(\hat{P})` and
  `(\hat{P}_N)` (satisfying the rescaled Backward Euler scheme `rescaled_stateSolution_iff`) restores
  exact equality `J(y*, u*) = \hat{J}(\hat{y}*, \hat{u}*)` and all error bounds in Proposition 4.1
  and Proposition 4.2, eqs. (88)–(89) (`DiscreteWeaklyCoercive.lean`:
  `weakCostFunctional_expScale_eq_tvCostFunctional`, `expControlError_le_deltaControl`,
  `reconstructedOptimalValue_sub_le_tvDeltaOptCostConstrained`,
  `abs_reconstructedOptimalValue_sub_le_tvDeltaOptCostUnconstrained`).

### 3. Convective Velocity Sign vs. Boundary Conditions in the Section 5.2 Welding Process

- **Compiled locations (`arXiv:2111.00597v2`)**:
  `rb_mpc_arxiv.tex`, Section 5.2, eq. (97), eq. (99), and the welding plate sketch (lines 1563–1635).
- **Note**:
  In Section 5.2, the domain is `Ω = (0, 5) × (0, 1)` with homogeneous Dirichlet boundary condition on
  `Γ_D = {5} × (0, 1)`, homogeneous Neumann boundary condition on the remaining three sides `Γ_N`
  (including the outflow boundary `{0} × (0, 1)`), and convective velocity `w = [Pe, 0]^T` with
  `Pe = 3.65 > 0` (`u(5, x₂) = 0`, `w_1 = +Pe`). Integrating `(v ∂_{x₁} v)` along `x₁ ∈ (0, 5)` gives
  `∫_0^5 Pe v ∂_{x₁} v dx₁ = -(Pe / 2) v(0, x₂)² ≤ 0`. Thus `(1/2)(a(u, v; 1) + a(v, u; 1))` can be
  strictly negative on nonzero functions vanishing on `Γ_D`, violating both positive-definiteness of
  `(·, ·)_Y` and the coercivity lower bound `α_LB = min(μ₁, 1)` (line 1576). (Notice that in the
  plate-fixed coordinates of the welding plate domain, a laser moving right at `+Pe` corresponds to
  material flowing left through the frame at `w = [-Pe, 0]^T`, or else homogeneous Dirichlet BCs on
  the inflow boundary `{0} × (0, 1)`.)
- **Counterexample (`Papers/arxiv_2111_00597/Errata.lean`)**:
  `weldingAffineElement_bc_and_l2Norm` and `counterexample_weldingPaperForm_neg` verify that the
  non-zero affine linear finite element `u(x₁, x₂) = 5 - x₁` satisfies `u(5, x₂) = 0` for all `x₂`
  and `∫_Ω u² dx = 125 / 3 > 0`, yet `weldingPaperForm μ₁ u u = 5 μ₁ - 365 / 8 < 0` for every
  `μ₁ ∈ [0.5, 2]` (in particular `-325 / 8 = -40.625 < 0` at the reference parameter `μ₁ = 1`).
- **Formalized statement**:
  In `Papers/arxiv_2111_00597/Examples.lean`, using the physically consistent inflow velocity
  `w = [-Pe, 0]^T` yields `∫_0^5 u (-Pe ∂_{x₁} u) dx₁ = (Pe / 2) u(0, x₂)² ≥ 0`
  (`welding_convective_slice_eq`) and restores the exact coercivity lower bound
  `min(μ₁, 1) * a(u, u; 1) ≤ a(u, u; μ₁)` (`weldingForm_coercive_min`).

### 4. Horizon-Switching Lyapunov Compatibility and Loop Guard in Algorithm 3

- **Compiled locations (`arXiv:2111.00597v2`)**:
  `rb_mpc_arxiv.tex`, Section 3.3, Algorithm 3 (lines 956–958 and 1001–1040; `AdaptiveRbMpc.lean`,
  `Errata.lean`).
- **Note**:
  When the prediction horizon $K_i$ selected by Algorithm 3 varies across closed-loop MPC steps $i$,
  telescoping the one-step relaxed dynamic programming inequality from Proposition 3.3 or
  Proposition 3.4 along the closed-loop trajectory requires comparing the finite-horizon optimal
  value $J_{K_{i+1}}^\ast(y_{i+1})$ at step $i+1$ with $J_{K_i}^\ast(y_{i+1})$ at step $i$. In
  `adaptiveRbMpcUC_trajectory_stability` and `adaptiveRbMpcC_trajectory_stability`, this requirement
  is stated explicitly as the horizon-switching Lyapunov compatibility hypothesis `hcompat`.
  Additionally, `adaptiveWhileLoop_eq` models the literal `while K <= K_max` loop guard written in
  Algorithm 3 (which increments `K` up to `K_max + 1` if no horizon in `{1, ..., K_max}` meets
  the threshold, whereas `adaptiveHorizonOrMax` caps the fallback at `K_max`).
- **Counterexample (`Papers/arxiv_2111_00597/Errata.lean`)**:
  `counterexample_adaptiveHorizon_without_hcompat` shows that `hcompat` cannot be removed in general:
  on the non-degenerate 1D coercive instance `adaptiveErrataOcp` (`τ = 1`, `σ₁ = 2`, `σ₂ = 0`,
  `λ = 1`, `ω_min = 1 / 25`, `K_max = 2`, `y₀ = 1`, `y_d(3) = 5`), `adaptiveHorizon` selects
  $K_0 = 1$, $K_1 = 2$, and $K_i = 1$ ($i \ge 2$), all other hypotheses of
  `adaptiveRbMpcUC_trajectory_stability` hold, yet `hcompat` fails at step $i = 0$
  ($J_{K_0}^\ast(y_1) < J_{K_1}^\ast(y_1)$) and the trajectory suboptimality inequality
  $\omega J_\infty \le V_0$ fails strictly (`ENNReal.ofReal V₀ < ENNReal.ofReal ω * infiniteCost`).
- **Formalized `hcompat`-free specializations (`Papers/arxiv_2111_00597/AdaptiveRbMpc.lean`)**:
  In the two regimes where horizon switching is compatible automatically, `hcompat` is discharged and
  omitted:
  - Constant selected horizon: `adaptiveRbMpcC_trajectory_stability_constHorizon` and
    `adaptiveRbMpcUC_trajectory_stability_constHorizon`.
  - Non-increasing selected horizon with $\sigma_2 = 0$:
    `adaptiveRbMpcC_trajectory_stability_nonincreasing_of_sigma2_zero` and
    `adaptiveRbMpcUC_trajectory_stability_nonincreasing_of_sigma2_zero` (via
    `optimalValue_mono_horizon_of_sigma2_zero`).

## Source & Attribution

- **Title**: *Reduced Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations*
- **Author(s)**: Saskia Dietze, Martin A. Grepl
- **Copyright**: Copyright © 2021 Saskia Dietze, Martin A. Grepl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.00597 (`arXiv:2111.00597v2`, submitted `2021-10-31`, updated `2022-10-25`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Continuous and discrete theories covered**:
  - Sections 1.1–1.3 (`ContinuousCoercive`, `ExponentialTransform`): continuous space-time
    parabolic optimal control problem $(P_e)$ on `TauCeti.EvolutionSpace` and `Lp`, affine parameter
    decompositions, Lagrangian and first-order KKT necessity/sufficiency, and Section 4.1
    exponential time-scaling equivalence $(P_e) \leftrightarrow (\hat{P}_e)$ for weakly coercive
    Gårding operators ($\delta \ge 0$).
  - Sections 1.4–2.1 (`Defs`, `Residuals`, `Trajectories`, `ReducedTrajectories`, `WellPosedness`,
    `ReducedWellPosedness`, `MatrixRep`): Backward Euler / Galerkin finite-element truth problem
    $(P)$ and reduced basis problem $(P_N)$, discrete summation by parts, existence and uniqueness
    of truth and reduced optimality triples via strongly monotone variational inequalities on
    `PiLp 2`, matrix-vector system (eqs. (36a)–(36e) & (37)), and offline-online affine forms.
  - Section 2.2 (`ErrorBounds`, `CostErrorBounds`): auxiliary state/adjoint bounds, Proposition 2.4
    for optimal control, Remark 2.8 on zero initial error ($y_0 \in Y_N$), Lemma 2.5, amended
    Lemma 2.6 (with exact terminal weight $\sigma_2^2$), and amended Proposition 2.7.
  - Sections 1.5, 3, and 5.1.3 (`MpcStability`, `AdaptiveRbMpc`): infinite-horizon cost
    $J_\infty$ valued in `ℝ≥0∞`, Proposition 1.8 suboptimality and global asymptotic stability,
    multi-step relaxed DPP stability, exponential controllability bounds, Propositions 3.3 & 3.4
    suboptimality degree bounds, and Algorithm 3 adaptive horizon search and trajectory stability
    (including `hcompat`-free constant-horizon and non-increasing $\sigma_2 = 0$ specializations).
  - Section 4.2 (`TimeVaryingOcp`, `TimeVaryingErrorBounds`, `DiscreteWeaklyCoercive`): time-varying
    coercive problem $(\hat{P})$ and $(\hat{P}_N)$, a posteriori optimal control/state/adjoint/cost
    error bounds, discrete exponential transformations, eq. (82), exact cost identity eq. (87),
    and reconstructed optimal control and cost error bounds (Proposition 4.1 and Proposition 4.2,
    eqs. (88)–(89)).
  - Section 5 (`Examples`) & Formalization notes (`Errata`, `## Formalization Notes`): relative error and effectivity
    metrics, 1D reaction–diffusion variational setup and unstable mode criterion ($\mu_1 \ge \pi^2/4$),
    2D welding convection–diffusion variational setup (with repaired inflow sign $w = [-\mathrm{Pe}, 0]^T$
    coercive with constant $\min(\mu_1, 1)$), explicit zero-hypothesis joint witnesses of the
    continuous and weakly coercive Section 4 formulations and all main MPC and adaptive RB-MPC
    stability theorems, and genuine-carrier counterexamples for three statement discrepancies and
    unguarded horizon switching in `arXiv:2111.00597v2`.
- **Non-theorem empirical content**: MATLAB tables, CPU timings, and finite-element simulation plots
  in Sections 5.1 and 5.2 report floating-point benchmark measurements rather than mathematical
  theorems and are out of scope aside from their underlying variational PDE models and metric
  definitions.

## Module Map

| Module | Paper Coverage | Main Contents |
| --- | --- | --- |
| `Defs.lean` | §§1.4, 2.1 | `controlInner`/`controlNorm`, `admissibleSet`, `ParabolicOcp`, truth & RB optimality predicates |
| `Residuals.lean` | §2.2 | `stateResidual`, `adjointResidual`, `controlResidualCoeff`, energy norms, `deltaState`, `deltaAdjoint` |
| `Trajectories.lean` | §§1.4–1.5, 2.2 | Forward/infinite/closed-loop Euler trajectories (`Dynamics.stateRollout`), adjoint solver, energy estimates |
| `ReducedTrajectories.lean` | §2.1 | Mass coercivity on finite-dim `Y_N`, $L^2$-orthogonal `reducedInitProj`, RB state/adjoint solvers |
| `WellPosedness.lean` | §§1.4–1.5 | Summation by parts, KKT iff, unique `(y*, p*, u*)`, `optimalValue`, `optimalFeedback` ($\kappa$) |
| `ReducedWellPosedness.lean` | §§2.1, 3 | KKT iff and unique `(y_N*, p_N*, u_N*)`, `reducedOptimalValue`, `reducedOptimalFeedback` ($\kappa_N$) |
| `MatrixRep.lean` | §2.1.1 | `rbExpand`, RB stiffness/mass/control matrices, eqs. (36a)–(36e) & (37), affine cost decomposition |
| `ErrorBounds.lean` | §2.2.1 | Auxiliary error bounds, Prop. 2.4, zero-initial-error control bound |
| `CostErrorBounds.lean` | §2.2.2 | `deltaOptState`, repaired `deltaOptAdjoint` ($\sigma_2^2$), DWR bounds (Prop. 2.7), zero-init sharpenings |
| `MpcStability.lean` | §§1.5, 5.1.3 | `infiniteCost` (`ENNReal`), Prop. 1.8, multi-step DPP, exponential controllability, `feSuboptimalityDegree` |
| `AdaptiveRbMpc.lean` | §§3.1–3.3, 5.2.1 | `rbSuboptimalityDegreeUC`/`C` (Props. 3.3–3.4), `adaptiveHorizon`, `adaptiveWhileLoop`, trajectory GAS (`hcompat` & `hcompat`-free specializations) |
| `ContinuousCoercive.lean` | §§1.1–1.3 | `ContinuousParabolicOcp` on `TauCeti.EvolutionSpace`, continuous KKT iff, coercive uniqueness |
| `ExponentialTransform.lean` | §§1.3, 4.1 | `expScaleEvolution` via weak Leibniz rule, $(P_e) \leftrightarrow (\hat{P}_e)$ equivalence, general Gårding uniqueness |
| `TimeVaryingOcp.lean` | §4.2 | `TimeVaryingParabolicOcp` $(\hat{P})/(\hat{P}_N)$ with step weights $\hat{\sigma}_1^k, \hat{\lambda}^k$, well-posedness |
| `TimeVaryingErrorBounds.lean` | §4.2 | Optimal control, state, repaired adjoint, and DWR cost error bounds for $(\hat{P})/(\hat{P}_N)$ |
| `DiscreteWeaklyCoercive.lean` | §4.2 | `WeaklyCoerciveParabolicOcp`, `expScaleControl`/`State`, eq. (82), eq. (87), Prop. 4.1, Prop. 4.2 (eqs. (88)–(89)) |
| `Examples.lean` | §§5.1–5.2 | Relative/effectivity metrics, 1D reaction–diffusion & repaired 2D welding PDE forms, 6 joint non-vacuity witnesses |
| `Errata.lean` | §§2.2.2, 3.3, 4.2, 5.2 | Genuine-carrier counterexamples for all three discrepancies and unguarded horizon switching in `## Formalization Notes` |

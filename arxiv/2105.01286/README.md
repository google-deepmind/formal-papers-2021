# Operator Splitting for Adaptive Radiation Therapy with Nonlinear Health Dynamics (`arXiv:2105.01286v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of the mathematical models, convexity and relaxation theorems, sequential convex programming (concave–convex procedure) algorithm, soft-constrained model predictive control (MPC) framework, distributed ADMM operator-splitting algorithm, initialization heuristic, and clinical/illustrative benchmark instances from:

> Anqi Fu, Lei Xing, and Stephen Boyd,
> *"Operator Splitting for Adaptive Radiation Therapy with Nonlinear Health Dynamics"*,
> [`arXiv:2105.01286v2`](https://arxiv.org/abs/2105.01286) (2021).

All declarations live inside `namespace Papers.arxiv_2105_01286` and are verified with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Sections | Core Formalized Content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2105_01286/Defs.lean`](Papers/arxiv_2105_01286/Defs.lean) | Section 2 (``) | Linear dose deposition `doseMap`, quadratic dose penalty `quadDosePenalty`, extended-real `totalDosePenalty`, recursive health trajectories `rolloutHealth` bridged to `Dynamics.stateRollout`, and linear-quadratic (LQ) step `lqHealthStep` (concavity for $\beta_{t,i} \ge 0$, affinity at $\beta_{t,i} = 0$). |
| [`Papers/arxiv_2105_01286/Penalties.lean`](Papers/arxiv_2105_01286/Penalties.lean) | Section 2 (``) | Weak and strict coordinatewise health monotonicity (`IsCoordHealthMonotone`, `IsStrictCoordHealthMonotone`; Condition (3), ``), piecewise-linear hinge penalty `hingeHealthPenalty`, hard bounds `IsHealthBounded`, `IsDoseBounded`, `IsBeamBounded`, and epigraph convexity of `totalObjective`. |
| [`Papers/arxiv_2105_01286/ProblemFormulation.lean`](Papers/arxiv_2105_01286/ProblemFormulation.lean) | Sections 2–3 (``, ``) | Exact optimal control Problem (4) (`IsOptimalControlSolution`), OAR-relaxed Problem (5) (`IsRelaxedSolution`), Proposition 1 equivalence (`isRelaxedSolution_iff_isOptimalControlSolution` under strict monotonicity and `rolloutHealth_optimal_of_isRelaxedSolution_of_mono` under weak monotonicity), hinge-penalty counterexample `exists_hinge_relaxedSolution_not_tight`, and non-degenerate witness `exists_nondegenerate_optimalControlSolution`. |
| [`Papers/arxiv_2105_01286/SequentialConvex.lean`](Papers/arxiv_2105_01286/SequentialConvex.lean) | Section 4 (``, ``, ``) | Nonconvexity of target LQ constraints when $\beta_{t,i} > 0$, CCP majorization `linTargetStep`, slack-penalized subproblem (Algorithm 4.1, `IsCcpSlackSolution`), objective descent (`ccpTrajectory_obj_antitone`), finite-step stopping (`exists_ccpStopping_of_bddBelow`), and the Section 4.2 5-structure, 20-session, 1,000-beam illustrative example (`example1*`). |
| [`Papers/arxiv_2105_01286/ModelPredictiveControl.lean`](Papers/arxiv_2105_01286/ModelPredictiveControl.lean) | Section 5 (``) | Soft-constrained MPC Problem (11) (`IsMpcSolution`), exact equivalence with Problems (4) and (5) on the remaining horizon under augmented health penalty $\psi_\tau + \eta c_\tau$ and unconstrained health bounds (`unconstrainedHealthBounds`), feasibility without hard health bounds (`zero_isMpcFeasible`, `exists_hardConstrained_infeasible_mpc_feasible`), closed-loop replanning trajectories (Section 5.1, ``, `IsClosedLoopMpcExecution`), and perturbed health dynamics `mpcPerturbedHealthStep`. |
| [`Papers/arxiv_2105_01286/OperatorSplitting.lean`](Papers/arxiv_2105_01286/OperatorSplitting.lean) | Sections 6.1–6.2 (``, ``) | Consensus reformulation Problem (12) (`IsConsensusSolution`), distributed sessionwise beam and health trajectory subproblems (Algorithm 6.1, `IsAdaRadAdmmTraj`), bridges to `ADMM.IsAdmmSaddlePoint`, `ADMM.IsAdmmZMin`, and `ADMM.admmDualUpdate`, and $O(1/N)$ ergodic convergence rate (`adaRadAdmm_ergodic_rate_zero_beta`) under affine LQ dynamics ($\beta_t = 0$). |
| [`Papers/arxiv_2105_01286/AdmmStoppingAndInit.lean`](Papers/arxiv_2105_01286/AdmmStoppingAndInit.lean) | Sections 6.2–6.3 (``, ``) | Primal-dual residuals and stopping criterion (Eqs. (15)–(17), `IsAdmmStopping`), fixed-point saddle-point optimality (`isConsensusSolution_of_zero_residuals`), two-stage initialization heuristic (Problems (13)–(14)), and the Section 6.3 Table 1 7-structure, 45-session, 34,848-beam prostate IMRT instance (`prostate*`). |
| [`Papers/arxiv_2105_01286.lean`](Papers/arxiv_2105_01286/) | All | Root umbrella module re-exporting all seven submodules. |

## Mathematical Scope & Verification

- **Scope**: Formalizes all mathematical definitions, formulations (Problems (4), (5), (11), (12), (13), (14)), algorithmic iterations (Algorithms 4.1 and 6.1, and Section 5.1 receding-horizon MPC), theoretical propositions and convergence guarantees, and numerical problem instances (Section 4.2 and Section 6.3 Table 1) from `arXiv:2105.01286v2`. Numerical solver timings, empirical trajectory plots, and Python package API usage in Section 7 (``) are outside the mathematical theorem scope.
- **Axioms**: Every theorem and lemma is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom or megatheorem axioms (see `## Axioms`).
- **Formalization notes**: Three minor mathematical discrepancies identified in `arXiv:2105.01286v2`—together with formal counterexamples and adjusted formulations—are documented in `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical discrepancies identified in Anqi Fu, Lei Xing, and Stephen Boyd, *"Operator Splitting for Adaptive Radiation Therapy with Nonlinear Health Dynamics"* (`arXiv:2105.01286v2`), along with their formal counterexamples and adjusted formulations in `Papers.arxiv_2105_01286`.

---

### 1. Section 3, Proposition 1 (``): Weak vs. Strict Monotonicity of the Hinge Health Penalty

- **Compiled Location**: Section 2, Condition (3) (``) and the unnumbered hinge penalty display following it, and Section 3, Proposition 1 (``).
- **Statement in Source**: Condition (3) (``) requires that $\psi_t(h_t) = \psi_t(h_{t,1}, \ldots, h_{t,K})$ be monotonically increasing in $h_{t,i}$ for $i \in \mathcal{T}$ and decreasing in $h_{t,i}$ for $i \notin \mathcal{T}$, and Section 2 gives the piecewise-linear hinge penalty as an example satisfying Condition (3):
  $$\psi_t(h_t) = \overline{w}^T(h_t - h_t^{\text{goal}})_+ + \underline{w}^T(h_t - h_t^{\text{goal}})_-,$$
  with $\underline{w}_i = 0$ for $i \in \mathcal{T}$ and $\overline{w}_i = 0$ for $i \notin \mathcal{T}$. Section 3, Proposition 1 (``) then states that if conditions (2) (``) and (3) (``) hold, any solution $(b^\star, d^\star, h^\star)$ to the relaxed problem (5) (``) satisfies $h_t^\star = f_t(h_{t-1}^\star, d_t^\star)$ for $t = 1, \ldots, T$, deducing in its proof that shifting $h_{t,i}^\star$ to $\hat{h}_{t,i} = h_{t,i}^\star - \epsilon$ (for $i \in \mathcal{T}$ with $h_{t,i}^\star > f_{t,i}(h_{t-1}^\star, d_t^\star)$) yields strict inequality $\psi_t(\hat{h}_t) < \psi_t(h_t^\star)$.
- **Note**:
  1. Because $(x)_+ = \max(x, 0)$ is identically $0$ for $x \le 0$ and $(x)_- = -\min(x, 0)$ is identically $0$ for $x \ge 0$, the hinge penalty $\psi_t$ satisfies only **weak** coordinate monotonicity (``) rather than strict coordinate monotonicity (`not_isStrictCoordHealthMonotone_hingeHealthPenalty` in [`Penalties.lean`](Papers/arxiv_2105_01286/Penalties.lean)).
  2. Under weak monotonicity alone, a minimizer $(b^\star, d^\star, h^\star)$ of the relaxed problem (5) need not satisfy $h_t^\star = f_t(h_{t-1}^\star, d_t^\star)$: whenever $f_{t,i}(h_{t-1}^\star, d_t^\star) < h_{t,i}^{\text{goal}}$ for a target $i \in \mathcal{T}$ (or $f_{t,i}(h_{t-1}^\star, d_t^\star) > h_{t,i}^{\text{goal}}$ for an OAR $i \notin \mathcal{T}$), choosing $h_{t,i}^\star \in (f_{t,i}(h_{t-1}^\star, d_t^\star), h_{t,i}^{\text{goal}}]$ strictly violates the dynamics while incurring the same zero penalty $\psi_t(h_t^\star) = 0$.
- **Formal Counterexample & Adjusted formulation**:
  - **Counterexample**: `exists_hinge_relaxedSolution_not_tight` in [`ProblemFormulation.lean`](Papers/arxiv_2105_01286/ProblemFormulation.lean) constructs a 1-session, 1-target, 1-beam instance ($T = 1, K = 1, n = 1, \mathcal{T} = \{0\}$) with $h_0 = 1$, $\alpha_1 = 1$, $\beta_1 = 1$, $\gamma_1 = 0$, $A_1 = 1$, $\phi_1(d_1) = -2 d_{1,0} + d_{1,0}^2$, and $\psi_1(h_1) = (h_{1,0})_+$, where $(b^\star, d^\star, h^\star) = (1, 1, 0)$ solves Problem (5) globally yet $h_1^\star = 0 \ne -1 = f_1(h_0, d_1^\star)$.
  - **Formalization**: `isRelaxedSolution_iff_isOptimalControlSolution` in [`ProblemFormulation.lean`](Papers/arxiv_2105_01286/ProblemFormulation.lean) proves exact solution-set equivalence when $\psi_t$ satisfies strict coordinate monotonicity (`IsStrictCoordHealthMonotone`), while `rolloutHealth_optimal_of_isRelaxedSolution_of_mono` proves that under weak monotonicity (`IsCoordHealthMonotone`, satisfied by `hingeHealthPenalty` via `isCoordHealthMonotone_hingeHealthPenalty`), forward rollout $h^{\mathrm{exact}} := \mathrm{rolloutHealth}\ h_0\ f\ d^\star$ maps any relaxed minimizer $(b^\star, d^\star, h^\star)$ to an exact minimizer $(b^\star, d^\star, h^{\mathrm{exact}})$ of Problem (4) with identical objective value.

---

### 2. Section 6.2, Problem (13) (``): Nonconvexity Under Quadratic LQ Health Dynamics ($\beta_{1,i} > 0$)

- **Compiled Location**: Section 6.2 (``), Paragraph *Initialization*, Problem (13) (``).
- **Statement in Source**: Following Problem (13), which imposes the single-session equality constraint $h_1 = f_1(h_0, d_1)$ without relaxing the OAR inequalities, the text states unconditionally: *"Problem (13) is convex and can be easily handled on a single machine (\eg, via interior-point methods) for up to $10^5$ beams."*
- **Note**: Under the linear-quadratic (LQ) model $f_{1,i}(h_0, d_1) = h_{0,i} - \alpha_{1,i} d_{1,i} - \beta_{1,i} d_{1,i}^2 + \gamma_{1,i}$, whenever $\beta_{1,i} > 0$ (as in every structure of Section 4.2 and Section 6.3 Table 1), the graph $\{(d_1, h_1) : h_1 = f_1(h_0, d_1)\}$ of a strictly concave quadratic function is nonconvex, so the feasible set of Problem (13) is nonconvex.
- **Formal Counterexample & Adjusted formulation**:
  - **Counterexample**: `exists_staticInitFeasible_not_convex_pos_beta` in [`AdmmStoppingAndInit.lean`](Papers/arxiv_2105_01286/AdmmStoppingAndInit.lean) constructs a 1-session, 1-OAR, 1-beam instance ($T = K = n = 1, \mathcal{T} = \emptyset, \alpha_1 = 0, \beta_1 = 1, \gamma_1 = 0, h_0 = 0, A_1 = I_1$) where $b^{(0)} = 0$ and $b^{(1)} = 1$ are both feasible with $\zeta = 0$, whereas their midpoint $(1/2)b^{(0)} + (1/2)b^{(1)} = 1/2$ fails $h_1 = f_1(h_0, d_1)$ because $-1/4 \ne -1/2$.
  - **Formalization**: `convex_setOf_isStaticInitFeasible_zero_beta` in [`AdmmStoppingAndInit.lean`](Papers/arxiv_2105_01286/AdmmStoppingAndInit.lean) proves convexity of Problem (13)'s feasible set when $\beta_{1,i} = 0$ (affine LQ dynamics); for $\beta_{1,i} \ge 0$, relaxing the OAR equality $h_{1,i} = f_{1,i}(h_0, d_1)$ to $h_{1,i} \le f_{1,i}(h_0, d_1)$ for $i \notin \mathcal{T}$ makes the OAR constraint convex (`convex_setOf_oarRelaxedConstraint`), restoring convexity of Problem (13) when $\mathcal{T} = \emptyset$ or $\beta_{1,i} = 0$ on targets $i \in \mathcal{T}$, whereas targets with $\beta_{1,i} > 0$ remain nonconvex even under relaxation (`not_convex_setOf_targetRelaxedConstraint_of_beta_pos`) and require CCP linearization as in Section 4.1.

---

### 3. Section 6.2, Problem (14) (``): Omission of the Dose-Deposition Matrix $A_t$ in $d_t = \nu_t b^{\text{stat}}$

- **Compiled Location**: Section 6.2 (``), Paragraph *Initialization*, Problem (14) (``) and the following paragraph ($\tilde d_t^0 = \nu_t^\star b^{\text{stat}}$).
- **Statement in Source**: Problem (14) introduces $b^{\text{stat}} \in \mathbb{R}^n$ as the optimal beam intensity vector from Problem (13) and $d_t \in \mathbb{R}^K$ as the session-$t$ structure dose vector, but writes the coupling constraint as $d_t = \nu_t b^{\text{stat}}$ (and $\tilde d_t^0 = \nu_t^\star b^{\text{stat}}$) without multiplying by the dose-deposition matrix $A_t \in \mathbb{R}^{K \times n}$.
- **Note**: Because $b^{\text{stat}} \in \mathbb{R}^n$ and $d_t \in \mathbb{R}^K$ lie in spaces of different dimensions whenever $n \ne K$ (for example, $n = 1{,}000, K = 5$ in Section 4.2 and $n = 34{,}848, K = 7$ in Section 6.3), the literal equation $d_t = \nu_t b^{\text{stat}}$ is only well-typed when $n = K$; physically, rescaling the static beam intensities by $\nu_t \ge 0$ produces session dose $d_t = A_t(\nu_t b^{\text{stat}}) = \nu_t (A_t b^{\text{stat}})$.
- **Formal Reconciliation**: `IsStaticInitFeasible` formalizes Problem (13) (``, with $b_1 \in \mathbb{R}^n$), while `IsScaledInitFeasible` in [`AdmmStoppingAndInit.lean`](Papers/arxiv_2105_01286/AdmmStoppingAndInit.lean) formalizes Equation (14) faithfully as written ($b^{\text{stat}} \in \mathbb{R}^K$, $d_t = \nu_t b^{\text{stat}}$); `scaledInit_dose_eq_doseMap_smul_of_one` together with `IsScaledInitFeasible.toIsOptimalControlFeasible_of_zero_slack` verify that when $n = K$ and $A_t = I_K$, Equation (14) coincides with $d_t = \nu_t (A_t b^{\text{stat}})$ and embeds directly into the feasible set of Problem (4) when $\zeta = 0$ and $\nu_t b^{\text{stat}} \le B_t$.

## Source & Attribution

- **Title**: *Operator Splitting for Adaptive Radiation Therapy with Nonlinear Health Dynamics*
- **Creators / Authors**: Anqi Fu, Lei Xing, Stephen Boyd
- **Copyright**: Copyright © 2021 Anqi Fu, Lei Xing, Stephen Boyd
- **Source Identifier & URL**: `arXiv:2105.01286v2` — <https://arxiv.org/abs/2105.01286>
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to CC BY 4.0 §5 (<https://creativecommons.org/licenses/by/4.0/legalcode#s5>), the source material and this adaptation are provided as-is without warranties of any kind.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation derived from `arXiv:2105.01286v2` in which the paper's definitions, theorems, algorithms, and examples were translated into formal Lean 4 specifications and machine-checked proofs.
- **Non-Endorsement**: No endorsement of this adaptation by Anqi Fu, Lei Xing, Stephen Boyd, or any affiliated institution is implied.

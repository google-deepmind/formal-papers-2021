# Optimal Control for Linear Networked Control Systems with Information Transmission Constraints (`arXiv:2109.10666`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results in Antoine Aspeel, Kwesi Rutledge,
Raphaël M. Jungers, Benoit Macq, and Necmiye Özay, *Optimal Control for Linear Networked Control
Systems with Information Transmission Constraints* (`arXiv:2109.10666v1`, 2021-09-22).

## Formalization Notes

All section, lemma, theorem, problem, and equation references below follow the compiled
`ieeeconf` numbering of `arXiv:2109.10666v1` (2021-09-22).

### 1. Missing nonemptiness hypotheses on polyhedral uncertainty sets (Lemmas 2–4, Theorem 1, and Section II-A horizon monotonicity)

- **Source locations**:
  - Section III-C (`sections/handlingRobustness.tex`), Lemma 2 (lines 2–9)
  - Section III-C (`sections/handlingRobustness.tex`), Lemma 3 (lines 13–23)
  - Section III-C (`sections/handlingRobustness.tex`), Lemma 4 (lines 42–52)
  - Section III-E (`sections/thm_control_ASAP.tex`), Theorem 1 (lines 3–22)
  - Section II-A (`sections/related_problems.tex`), downward horizon monotonicity (line 74)
- **Note**:
  1. Lemma 2 states $\mathcal{A} \subseteq \mathcal{B} \iff
     \exists \Lambda \ge 0,\; \Lambda H_{\mathcal{A}} = H_{\mathcal{B}},\;
     \Lambda h_{\mathcal{A}} \le h_{\mathcal{B}}$ without assuming $\mathcal{A} \neq \emptyset$.
     When $\mathcal{A} = \emptyset$, the inclusion $\mathcal{A} \subseteq \mathcal{B}$ holds
     vacuously for every polyhedron $\mathcal{B}$, while the dual equation
     $\Lambda H_{\mathcal{A}} = H_{\mathcal{B}}$ can have no solution. The same missing
     nonemptiness condition propagates to Lemmas 3 and 4 and Theorem 1 when any of
     $\mathcal{X}_0, \mathcal{W}, \mathcal{V}$ is empty.
  2. In Section II-A (`sections/related_problems.tex:74`), downward monotonicity (*"if Problem 1
     is feasible for some $T'$, then it is also feasible for all $T \le T'"*) is stated without
     requiring $\mathcal{W} \neq \emptyset$ and $\mathcal{V} \neq \emptyset$. When
     $\mathcal{W} = \emptyset$ (or $\mathcal{V} = \emptyset$), Problem 1 at $T' = 1$ holds
     vacuously (there is no sequence $\{w_t\}_{t=0}^0$ in $\mathcal{W}^1$), whereas at $T = 0$ the
     disturbance sequence is empty and Problem 1 requires
     $\forall x_0 \in \mathcal{X}_0,\; D x_0 + d \in \mathcal{Z}$, which can fail.
- **Lean counterexamples**:
  - `Papers.arxiv_2109_10666.counterexample_hpoly_empty_inner` in
    [`Papers/arxiv_2109_10666/ExamplesAndErrata.lean`](Papers/arxiv_2109_10666/ExamplesAndErrata.lean)
    (and `Matrix.exists_matrixPolyhedron_subset_not_exists_lambda` in
    `PaperLib.Optimization.Control.QParameterization`): exhibits
    $\mathcal{A} = \{x \in \mathbb{R}^2 \mid x_0 \le 0,\; -x_0 \le -1\} = \emptyset \subseteq
    \mathcal{B} = \{x \in \mathbb{R}^2 \mid x_1 \le 0\}$ with no nonnegative $\Lambda$ satisfying
    $\Lambda H_{\mathcal{A}} = H_{\mathcal{B}}$.
  - `Papers.arxiv_2109_10666.counterexample_safety_empty_uncertainty` in
    [`Papers/arxiv_2109_10666/ExamplesAndErrata.lean`](Papers/arxiv_2109_10666/ExamplesAndErrata.lean):
    exhibits a concrete `PolyhedralSystem` with $\mathcal{X}_0 = \emptyset$ and nonempty
    $\mathcal{W}, \mathcal{V}, \mathcal{U}, \mathcal{Z}$ where Problem 1 is feasible
    (`SafetyProblemFeasible`) but the MILP is infeasible (`¬ MilpFeasible`).
  - `Papers.arxiv_2109_10666.counterexample_horizon_monotonicity_empty_disturbance` in
    [`Papers/arxiv_2109_10666/ExamplesAndErrata.lean`](Papers/arxiv_2109_10666/ExamplesAndErrata.lean):
    exhibits a concrete `PolyhedralSystem` with $\mathcal{W} = \emptyset$ and nonempty
    $\mathcal{X}_0, \mathcal{V}, \mathcal{U}, \mathcal{Z}$ where
    `SafetyProblemFeasible sys 1 1 1` holds while `¬ SafetyProblemFeasible sys 0 1 1`.
- **Amended statements**: `Papers.arxiv_2109_10666.hpoly_in_hpoly_iff`,
  `Papers.arxiv_2109_10666.safety_constraint_iff_exists_lambda`,
  `Papers.arxiv_2109_10666.bounded_inputs_iff_exists_gamma`,
  `Papers.arxiv_2109_10666.safetyProblem_milp_correspondence`,
  `Papers.arxiv_2109_10666.safetyProblemFeasible_iff_milpFeasible`,
  `Papers.arxiv_2109_10666.isOptimalAlapHorizon_iff_isGreatest_milp`,
  `Papers.arxiv_2109_10666.binarySearchMax_milp_optimal`,
  `Papers.arxiv_2109_10666.safetyProblemFeasible_of_le`,
  `Papers.arxiv_2109_10666.safetyAlapCandidateFeasible_iff_le_optimal`, and
  `Papers.arxiv_2109_10666.binarySearchMax_safetyProblem_optimal` add the explicit nonemptiness
  hypothesis $\mathcal{A} \neq \emptyset$ (respectively `sys.UncertaintyNonempty` or
  `sys.setW.Nonempty` / `sys.setV.Nonempty`).

### 2. Boundary index transposition $F_{(t, t-1)} = 0$ in Lemma 1 (Section III-A)

- **Source location**: Section III-A (`main.tex`), Lemma 1 (line 256).
- **Note**: In Eq. (6), the case $\sigma^c_t = 0$ imposes $F_{(t, \tau)} = F_{(t-1, \tau)}$ for
  $\tau = 0, \dots, t$, and the boundary convention is printed as $f_{-1} = 0$ and
  $F_{(-1, \tau)} = F_{(t, t-1)} = 0$. The intended upper-triangular boundary condition (used in
  the proof in Appendix A, `appendices/appendix_proofs.tex`, lines 12–13, to drop the $\tau = t$
  term $F_{(t-1, t)} y_t$ from $\sum_{\tau \le t} F_{(t-1, \tau)} y_\tau$) is $F_{(t-1, t)} = 0$
  (which forces $F_{(t, t)} = 0$ whenever $\sigma^c_t = 0$), rather than $F_{(t, t-1)} = 0$.
- **Lean counterexample**: `Papers.arxiv_2109_10666.counterexample_boundary_index_typo` in
  [`Papers/arxiv_2109_10666/ExamplesAndErrata.lean`](Papers/arxiv_2109_10666/ExamplesAndErrata.lean)
  exhibits a 1-dimensional horizon-$2$ system with $\sigma^m = (1, 1)$, $\sigma^c = (1, 0)$,
  $f_0 = f_1 = [1]$, $F_{(0, 0)} = F_{(1, 0)} = [0]$, and $F_{(0, 1)} = F_{(1, 1)} = [1]$. This
  satisfies every literal printed hypothesis of Lemma 1 (`MeasCompatibilityF`, $f_1 = f_0$,
  $F_{(1, \tau)} = F_{(0, \tau)}$ for all $\tau \in \{0, 1\}$, and the printed
  $F_{(1, 0)} = 0$), yet the zero-order-hold dynamics give $u_1 = [1]$ while the prohibited
  dynamics give $u_1 = [3] \neq [1]$.
- **Formalized statement**: `Papers.arxiv_2109_10666.CtrlCompatibilityF` and
  `Papers.arxiv_2109_10666.prohibited_trajectories_eq` in
  [`Papers/arxiv_2109_10666/SystemSetup.lean`](Papers/arxiv_2109_10666/SystemSetup.lean) impose
  $F_{(t, t)} = 0$ (corresponding to $F_{(t-1, t)} = 0$) whenever $\sigma^c_t = 0$ and $t > 0$.

### 3. Block row dimension $n_x \times n_y$ vs. $n_u \times n_y$ for $Q$

- **Source locations**:
  - Section III-B (`sections/trajectories_Q_parametrization.tex`, line 75): "gives a
    $n_x \times n_y$ block lower triangular matrix $Q$. Conversely, if $Q$ is $n_x \times n_y$
    block lower triangular..."
  - Section III-E (`sections/thm_control_ASAP.tex`), Theorem 1 (line 14): "Matrix $Q$ is
    $n_x \times n_y$ block lower triangular".
- **Note**: Because $F \in \mathbb{R}^{T n_u \times T n_y}$ has blocks
  $F_{(t, \tau)} \in \mathbb{R}^{n_u \times n_y}$ and $I - \bar{C} S F \in
  \mathbb{R}^{T n_y \times T n_y}$, the product $Q = F (I - \bar{C} S F)^{-1}$ has dimension
  $T n_u \times T n_y$ with $n_u \times n_y$ blocks (consistent with the lifted input map
  $u = Q v + \dots$, the disturbance-map submatrices in Section III-B, and Lemma 6 in
  Section III-D). Writing $n_x \times n_y$ is a typographical slip whenever $n_u \neq n_x$.
- **Formalization**: `Q` is typed throughout as `Matrix (Fin T × Fin n_u) (Fin T × Fin n_y) ℝ`
  with $n_u \times n_y$ blocks (`Matrix.IsBlockLowerTriangular`).

### 4. Measurement/output symbol swap in Section IV-B LIPM

- **Source location**: Section IV-B (`main.tex`, line 404).
- **Note**: The text states "$y_t = x_t$ and $z_t = x_t + v_t$", reversing the roles of the
  noisy measurement $y_t = C x_t + v_t$ (when $\sigma^m_t = 1$) and the noise-free performance
  output $z_t = D x_t + d$ defined in Eq. (1) (compare Section IV-A, `main.tex:338`, where
  $z_t = [p^x_t \;\; p^y_t]^\top$ and $y_t = z_t + v_t$).
- **Formalization**: `Papers.arxiv_2109_10666.lipmSystem` in
  [`Papers/arxiv_2109_10666/ExamplesAndErrata.lean`](Papers/arxiv_2109_10666/ExamplesAndErrata.lean)
  sets `C = I₂`, `D = I₂`, `d = 0`, matching the standard system equations in Eq. (1)
  ($y_t = x_t + v_t$ when $\sigma^m_t = 1$ and $z_t = x_t$).

## Source & Attribution

- **Title**: Optimal Control for Linear Networked Control Systems with Information Transmission
  Constraints
- **Author(s)**: Antoine Aspeel, Kwesi Rutledge, Raphaël M. Jungers, Benoit Macq, Necmiye Özay
- **Copyright**: Copyright © 2021 Antoine Aspeel, Kwesi Rutledge, Raphaël M. Jungers, Benoit Macq,
  and Necmiye Özay (retained under the Creative Commons license below).
- **Source**: [https://arxiv.org/abs/2109.10666](https://arxiv.org/abs/2109.10666)
  (`arXiv:2109.10666v1`, dated 2021-09-22).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source material is licensed as-is and without warranties, as
  stated in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an
  AI-generated formalization adapted from the source preprint (translating and formalizing the
  mathematical statements and proofs into Lean 4 under standard Lean axioms, with explicit
  nonemptiness, boundary-index, and notational clarifications documented in
  `## Formalization Notes`). No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Formalized scope**: All mathematical definitions, problems, lemmas, and theorems in Sections II
  and III and Appendix A of `arXiv:2109.10666v1` (Problem 1; Problem 2 including its maximization
  objective, MILP reduction, downward horizon monotonicity, and exact $O(\log_2 \bar{T})$ binary
  search; Lemmas 1–6; Theorem 1; and the Big-$M$ indicator linearization) are formalized in full
  generality over finite dimensions. In Section IV, both continuous-time plant ODEs and their exact
  zero-order-hold discretizations (the 4-state double-integrator drone in Section IV-A and the
  2-state planar linear inverted pendulum in Section IV-B) are formalized and verified via
  `HasDerivAt`, together with `PolyhedralSystem` models (`droneSystem` parameterizes a constant
  box safety set $[\ell_z, u_z]$, while the numerical Gurobi script in Figure 2 uses a 3-stage
  time-varying safety set). The external Gurobi MILP solver experiments, runtimes (Table I), and
  Monte Carlo plots (Figures 2–4) are numerical experiments outside formal scope.

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2109_10666`.

| Source section (`arXiv:2109.10666v1`) | Module | Key declarations |
|:--- |:--- |:--- |
| Section II (`problems_statement.tex`), Section III-A (`main.tex`, Lemma 1) | [`Papers/arxiv_2109_10666/SystemSetup.lean`](Papers/arxiv_2109_10666/SystemSetup.lean) | `PolyhedralSystem`, `IsBinarySchedule`, `SatisfiesBudget`, `scheduledState`, `scheduledInput`, `scheduledOutput`, `prohibitedState`, `prohibitedInput`, `prohibitedOutput`, `MeasCompatibilityF`, `CtrlCompatibilityF`, `prohibited_trajectories_eq`, `IsSafetySolution`, `SafetyProblemFeasible` |
| Reusable finite-horizon Q-parameterization, block lower-triangular nilpotency, Hennet containment, and Big-$M$ zero indicators | `PaperLib.Optimization.Control.QParameterization` | `Matrix.IsBlockLowerTriangular`, `Matrix.IsStrictBlockLowerTriangular`, `Matrix.statePropMatrix`, `Matrix.disturbanceToeplitzMatrix`, `Matrix.inputToeplitzMatrix`, `Matrix.outputLiftMatrix`, `Matrix.perfLiftMatrix`, `Matrix.qParamGain`, `Matrix.qParamOffset`, `Matrix.qParamInvGain`, `Matrix.qParamInvOffset`, `Matrix.closedLoopInput_eq_qParam`, `Matrix.closedLoopState_eq_qParam`, `Matrix.matrixPolyhedron_subset_iff`, `Matrix.indicator_zero_iff_exists_bigM` |
| Sections III-B–III-E (`trajectories_Q_parametrization.tex`, `handlingRobustness.tex`, `binaryVariables.tex`, `thm_control_ASAP.tex`; Lemmas 2–6 and Theorem 1) | [`Papers/arxiv_2109_10666/MilpEquivalence.lean`](Papers/arxiv_2109_10666/MilpEquivalence.lean) | `Pzw`, `Pzv`, `Pzx0`, `Puw`, `Puv`, `Pux0`, `zTilde`, `uTilde`, `stackVec_prohibitedOutput_eq_PzAll`, `stackVec_prohibitedInput_eq_PuAll`, `hpoly_in_hpoly_iff`, `safety_constraint_iff_exists_lambda`, `bounded_inputs_iff_exists_gamma`, `measCompatibilityF_iff_measCompatibilityQ`, `ctrlCompatibilityF_iff_ctrlCompatibilityQ`, `IsMilpSolution`, `MilpFeasible`, `safetyProblem_milp_correspondence`, `safetyProblemFeasible_iff_milpFeasible`, `isSafetySolution_of_isMilpSolution`, `indicator_constraints_iff_exists_bigM` |
| Section II-A (`related_problems.tex`, Problem 2, monotonicity, and binary search) | [`Papers/arxiv_2109_10666/AlapOptimization.lean`](Papers/arxiv_2109_10666/AlapOptimization.lean) | `SafetyAlapCandidateFeasible`, `IsOptimalAlapHorizon`, `safetyProblemFeasible_of_le`, `safetyAlapCandidateFeasible_iff_safetyProblemFeasible`, `isOptimalAlapHorizon_iff_isGreatest_safetyProblem`, `isOptimalAlapHorizon_iff_isGreatest_milp`, `existsUnique_isOptimalAlapHorizon_of_zero_feasible`, `safetyAlapCandidateFeasible_iff_le_optimal`, `binarySearchMax`, `binarySearchMax_spec`, `binarySearchMax_safetyProblem_optimal`, `binarySearchMax_milp_optimal` |
| Section IV (`main.tex`, Sections IV-A–IV-B), ZOH ODE verification, non-vacuity witness, and `## Formalization Notes` counterexamples | [`Papers/arxiv_2109_10666/ExamplesAndErrata.lean`](Papers/arxiv_2109_10666/ExamplesAndErrata.lean) | `droneContA`, `droneContB`, `droneDiscreteA`, `droneDiscreteB`, `hasDerivAt_droneZOH_solution`, `droneSystem`, `lipmContA`, `lipmContB`, `lipmDiscreteA`, `lipmDiscreteB`, `hasDerivAt_lipmZOH_solution`, `lipmSystem`, `unstableWitnessSystem`, `exists_nontrivial_safety_and_milp_witness`, `counterexample_hpoly_empty_inner`, `counterexample_safety_empty_uncertainty`, `counterexample_horizon_monotonicity_empty_disturbance`, `counterexample_boundary_index_typo` |

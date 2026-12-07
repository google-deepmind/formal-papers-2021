# A Platoon Formation Framework in a Mixed Traffic Environment

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of A M Ishtiaque Mahbub and Andreas A. Malikopoulos, *"A Platoon Formation Framework in a Mixed Traffic Environment"* (`arXiv:2103.03393v2`, submitted `2021-03-04`, revised `2021-06-21`, source `LCSS_revision_FINAL.tex`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified in the compiled LaTeX source of A M Ishtiaque Mahbub and Andreas A. Malikopoulos, *"A Platoon Formation Framework in a Mixed Traffic Environment"* (`arXiv:2103.03393v2`, `LCSS_revision_FINAL.tex`). Each item is verified by a compiling Lean 4 counterexample on canonical corridor and trajectory carriers satisfying all standing assumptions of the paper and is paired with an amended theorem.

---

### 1. Buffer-zone entry speed under delayed OVM vs. two-mode car-following (Lemma 1)

- **Source location**: Section II, Lemma 1 (lines 267–275) in `LCSS_revision_FINAL.tex` (`arXiv:2103.03393v2`).
- **Source statement**: *"For each vehicle $i \in \mathcal{N}$, $v_i(t^c) = v_{\max}$."*
- **Note**: Under Assumption 1 and Definition 4 (steady-state traffic flow on $[t^b, t^c]$, where $\delta_i(t) = c_i$ and $\Delta v_i(t) = v_i(t) - v_{i-1}(t) = 0$), if vehicles obey the exact delayed optimal-velocity car-following law (5)–(6) with $\rho_i > 0$ and $0 \le \eta_i < t^c - t^b$, steady-state flow forces $v_i$ and $\delta_i$ to remain constant on $[t^b, t^c]$. Consequently $\dot{v}_i(t_0) = u_i(t_0) = 0$ on $(t^b, t^c)$, so $v_i(t^c) = V_i(c_i, s_i(t^c)) = \frac{v_{\max}}{2}(\tanh(c_i) + \tanh(s_i(t^c))) < v_{\max}$ strictly whenever $v_{\max} > 0$, because $\tanh(x) < 1$ for every finite $x \in \mathbb{R}$. In the paper's proof of Lemma 1, the authors appeal instead to the two-mode abstraction of Remark 1, where decoupled free-flow mode directly sets $v_i(t) = v_{\max}$ and coupled steady-state mode sets $v_i(t) = v_{i-1}(t)$.
- **Lean refutation and counterexample** ([`TwoVehiclePlatoon.lean`](Papers/arxiv_2103_03393/TwoVehiclePlatoon.lean)):
  - `Papers.arxiv_2103_03393.ovmSteadyStateSpeed_lt_vMax`: proves `v_curr c.entryControlTime < c.vMax` and `v_curr c.entryControlTime = ovmEquilibriumSpeed c.vMax c_gap (dynamicSpacing ρ c.standstillGap v_curr c.entryControlTime)` for every corridor `c`, `0 < ρ`, `0 ≤ η < t^c - t^b`, `DoubleIntegratorOn`, `OVMFollowingOn`, and `SteadyStateFlowOn`.
  - `Papers.arxiv_2103_03393.lemma1_ovm_counterexample`: constructs an explicit two-vehicle steady-state trajectory on `[t^b, t^c] = [0, 2]` (`t^f = 10`, `v_min = 10`, `v_max = 40 / (1 + tanh 22) > 20`, `u_min = -3`, `u_max = 2`, `l_c = 4`, `s_0 = 2`, `α = 1`, `η_1 = η_2 = 1`, `ρ_1 = 1`, `ρ_2 = 2`) with constant speeds `v_1(t) = v_2(t) = 20 < v_max`, `u_1(t) = u_2(t) = 0`, and positive steady-state platoon gap `δ_2(t) = c_gap > 0` (`tanh c_gap = 1 + tanh 22 - tanh 42 ∈ (0, 1)`), satisfying `DoubleIntegratorOn`, `StateControlBoundsOn`, `OVMFreeFlowOn` for CAV 1, `OVMFollowingOn` for HDV 2, `SteadyStateFlowOn`, `δ_2(t^c) > 0`, and both `v_1(t^c) < v_max` and `v_2(t^c) < v_max`.
- **Amended theorems** ([`TwoVehiclePlatoon.lean`](Papers/arxiv_2103_03393/TwoVehiclePlatoon.lean)):
  - `Papers.arxiv_2103_03393.entrySpeed_eq_vMax_of_twoMode`: proves by induction on `i ∈ {1, ..., N}` that `v_i(t^c) = v_max` under the two-mode car-following model `TwoModeFollowingOn` (Remark 1) when `v_1(t^c) = v_max` and each follower `i ∈ {2, ..., N}` travels in either decoupled free-flow mode (`δ_i(t) > 0` on `[t^b, t^c]`) or coupled following mode (`δ_i(t) ≤ 0` on `[t^b, t^c]`).
  - `Papers.arxiv_2103_03393.entrySpeed_eq_vMax_of_steadyState_twoMode`: deduces `v_i(t^c) = v_max` directly from `SteadyStateFlowOn` (Assumption 1) and `TwoModeFollowingOn` (Remark 1) on `[t^b, t^c]`.

---

### 2. Sufficiency of negative CAV control on `[t^c, t^a]` for platoon formation (Lemma 2 Part (ii))

- **Source location**: Section III-A, Lemma 2 Part (ii) (lines 285–297) in `LCSS_revision_FINAL.tex` (`arXiv:2103.03393v2`).
- **Source statement**: *"For a CAV $1 \in \mathcal{N}$ travelling with a trailing HDV $2 \in \mathcal{N}_{\text{HDV}}$, ... (ii) a platoon formation occurs with an appropriate control zone of length $L_c$ when $u_1(t) < 0$ for all $t \in [t^c, t^a],~ t^c < t^a < t^f$."*
- **Note**: The literal statement restricts $u_1(t) < 0$ only on $[t^c, t^a]$ without constraining $u_1(t)$ on $(t^a, t^f]$, requiring $v_1(t^a) \ge v_{\min}$, or allowing $t^f$ to exceed the transition and stabilization times. If CAV 1 re-accelerates on $(t^a, t^f]$ within admissible bounds $u_1(t) \in [u_{\min}, u_{\max}]$, $\delta_2(t)$ can remain strictly positive throughout $[t^c, t^f]$ regardless of how large $L_c > 0$ is chosen, so no platoon formation occurs. In the paper's proof, the authors tacitly assume CAV 1 coasts at $u_1(t) = 0$ for $t > t^a$ (matching (10)), satisfies $v_1(t^a) \ge v_{\min}$, and has a sufficiently large horizon $t^f$.
- **Lean counterexample** ([`TwoVehiclePlatoon.lean`](Papers/arxiv_2103_03393/TwoVehiclePlatoon.lean)):
  - `Papers.arxiv_2103_03393.lemma2_part2_counterexample`: constructs a base corridor (`t^b = 0`, `t^c = 1`, `t^a = 2`, `v_min = 20`, `v_max = 30`, `u_min = -2`, `u_max = 2`, `l_c = 4`, `s_0 = 2`, `ρ_2 = 1`) and two-vehicle trajectory where HDV 2 cruises at `v_2(t) = 30` from `p_2(1) = 50` (`δ_2(1) = 14 > 0`) while CAV 1 starts at `p_1(1) = 100, v_1(1) = 30`, applies `u_1(t) = -1 < 0` on `[1, 2]`, re-accelerates with `u_1(t) = 1 ∈ [u_min, u_max]` on `(2, 3]` back to `v_max = 30`, and coasts at `u_1(t) = 0` for `t > 3`. It proves `δ_2(t) > 0` for all `t ≥ 1`, verifies `DoubleIntegratorOn`, `StateControlBoundsOn`, and `TwoModeFollowingOn` on `[t^c, t^f]` for every `t^f > t^a`, and proves that for every control-zone length `L_c > p_1(t^a) - p_1(t^c)` there is a coupled exit time `t^f > t^a` with `p_1(t^f) - p_1(t^c) = L_c` on which all dynamics/bounds/two-mode hypotheses hold, `δ_2(t) > 0` on `[t^c, t^f]`, and `¬ PlatoonFormation` holds for every `t^p`.
- **Amended theorem** ([`TwoVehiclePlatoon.lean`](Papers/arxiv_2103_03393/TwoVehiclePlatoon.lean)):
  - `Papers.arxiv_2103_03393.platoonTransition_of_neg_control`: proves that when `u_1(t) ∈ [u_min, 0)` on `[t^c, t^a]` (`t^c < t^a`) with `v_1(t^a) ≥ v_min` followed by zero-acceleration coasting `u_1(t) = 0` for `t > t^a` while HDV 2 cruises at `v_max`, one obtains `v_1(t^a) < v_max`, a unique transition instant `t^s > t^c` where `δ_2(t^s) = 0` (with `δ_2(t) > 0` on `[t^c, t^s)`), and full admissibility on `[t^c, t^f]` whenever `L_c` and `t^f` accommodate the realized travel distance and completion time.

---

### 3. Transition-duration lower bound `τ^t > 2 C_1` in the multi-vehicle control law (Theorem 3)

- **Source location**: Section III-C, Theorem 3 (lines 422–434) in `LCSS_revision_FINAL.tex` (`arXiv:2103.03393v2`).
- **Source statement**: *"For a CAV $1 \in \mathcal{N}$ followed by $N$ HDVs $j \in \mathcal{N}_{\text{HDV}}$, there exists an unconstrained control input parameter $u_p$ in (10) such that a vehicle platoon can be formed with HDVs $j \in \mathcal{N}$ at time $t = t^p$ according to the following relation, $2\Delta(t^c) + u_p \cdot (\tau^t)^2 - 2 u_p \tau^t \sum_{j=2}^{N-1} \rho_j = 0$."*
- **Note**: In the CAV control law (10), the transition parameter satisfies $u_p \in [u_{\min}, 0)$ (strictly negative deceleration). Writing $C_1 := \sum_{j=2}^{N-1} \rho_j$, whenever $\Delta(t^c) > 0$ and $0 < \tau^t \le 2 C_1$, no negative parameter $u_p < 0$ satisfies $2\Delta(t^c) + u_p (\tau^t)^2 - 2 u_p \tau^t C_1 = 0$: at $\tau^t = 2 C_1$ the left-hand side equals $2\Delta(t^c) > 0$, while for $0 < \tau^t < 2 C_1$ the unique algebraic root $u_p = -2\Delta(t^c) / (\tau^t (\tau^t - 2 C_1))$ is strictly positive, contradicting $u_p < 0$. (Theorem 4 later incorporates the lower bound $\tau^t \ge 2 C_1 + \frac{2\Delta(t^c)}{v_1(t^c) - v_{\min}} > 2 C_1$; in addition, the index set $\mathcal{N}_{\text{HDV}} = \{2, \dots, N\}$ contains $N - 1$ HDVs rather than $N$ HDVs, and (17) governs the transition time $t^s = t^c + \tau^t$ at which intermediate HDVs $j \in \{2, \dots, N-1\}$ match $v_1(t^s)$.)
- **Lean counterexample** ([`MultiVehiclePlatoon.lean`](Papers/arxiv_2103_03393/MultiVehiclePlatoon.lean)):
  - `Papers.arxiv_2103_03393.theorem3_short_duration_counterexample`: proves that for any `0 < Δ_tc`, `0 < τ_t`, and `τ_t ≤ 2 * C₁`, `¬ ∃ u_p : ℝ, u_p < 0 ∧ 2 * Δ_tc + u_p * τ_t ^ 2 - 2 * u_p * τ_t * C₁ = 0`.
- **Amended theorems** ([`MultiVehiclePlatoon.lean`](Papers/arxiv_2103_03393/MultiVehiclePlatoon.lean)):
  - `Papers.arxiv_2103_03393.cumulativePlatoonGap_at_transition` and `Papers.arxiv_2103_03393.existsUnique_transitionInput_multiVehicle`: under the explicit duration condition `τ^t > max(0, 2 C_1)` (for `N > 2`, `Δ(t^c) > 0`, and `t^c + τ^t ≤ t^f`), proves existence and uniqueness of `u_p = -2 Δ(t^c) / (τ^t (τ^t - 2 C_1))`, verifies `u_p < 0`, proves the converse parameterization `τ^t = C_1 + √(C_1^2 - 2 Δ(t^c) / u_p) > 2 C_1` for every `u_p < 0`, and constructs an explicit `N`-vehicle double-integrator trajectory with uniform positive initial consecutive platoon gaps `δ_i(t^c) = Δ(t^c) / (N - 1)` achieving `Δ(t^s) = 0`.

## Source & Attribution

- **Title**: *A Platoon Formation Framework in a Mixed Traffic Environment*
- **Author(s)**: A M Ishtiaque Mahbub, Andreas A. Malikopoulos
- **Copyright**: Copyright © 2021 A M Ishtiaque Mahbub, Andreas A. Malikopoulos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03393 (`arXiv:2103.03393`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the roadway corridor formulation, piecewise-smooth double-integrator longitudinal dynamics, bang-coast CAV control structure, optimal-velocity and two-mode car-following models, buffer-zone entry speed analysis, control-sign necessity and sufficiency, analytical CAV deceleration laws, and exact state, acceleration, and control-zone length feasibility intervals across Sections II, III-A–III-C, and IV:

- **Corridor and vehicle dynamics** (`Corridor.lean`):
  - Corridor geometry (`MixedTrafficCorridor`), longitudinal state vectors in `EuclideanSpace ℝ (Fin 2)` (`VehicleState`, `stateVec`), and piecewise-smooth double-integrator calculus (`DoubleIntegratorOn`, constant-acceleration velocity and position integration, monotonicity).
  - Dynamic following spacing (Definition 1, (3)), platoon gap (Definition 2, (4)), optimal-velocity car-following and free-flow equilibrium laws ((5)–(6)), two-mode abstraction (Remark 1), information set (Definition 3), steady-state flow (Definition 4), and platoon formation problem (Problem 1, (9)).
  - Post-transition stabilization duration $\tau^s = \bar{\eta} + \tau^r$ (Definition 5, Remark 5, with $\tau^r$ given a priori per Remark 5), focusing the analytical synthesis on the transition duration $\tau^t$.
- **Two-vehicle and multi-vehicle analytical framework** (`TwoVehiclePlatoon.lean`, `MultiVehiclePlatoon.lean`):
  - Entry-speed analysis (Lemma 1), CAV control sign characterization (Lemma 2), unconstrained two-vehicle transition law (Theorem 1, (11)), and exact equivalence (`↔`) characterizations of the state, acceleration, and control-zone length feasibility bounds (Lemma 3, Lemma 4, Theorem 2).
  - Cumulative platoon gap (Definition 6, (16)) and telescoping identity, unconstrained multi-vehicle (`N > 2`) CAV transition law (Theorem 3, (17)), exact multi-vehicle transition-duration feasibility equivalence (Theorem 4, (19)), discriminant positivity when $\phi_4 < 0$, reduction to $N = 2$ at $C_1 = 0$, and concrete non-degenerate $N = 2$ and $N = 3$ corridor witnesses (`twoVehicle_nonvacuity_witness`, `sectionFour_threeVehicle_witness`, verifying the Section IV $N = 3$ parameters $v_{\max} = 30$, $v_{\min} = 24$, $u_{\min} = -3$, $u_{\max} = 2$, $l_c = 4$, $s_0 = 2$, $\tau^s = 5$, $\tau^t = 42.2$, $C_1 = 1$, $C_2 = 1150$, $\phi_3 = 44.1$, $\phi_4 = -39 < 0$).

## Module Organization & Source Mapping

All declarations are in `namespace Papers.arxiv_2103_03393` across the modules under [`Papers/arxiv_2103_03393/`](Papers/arxiv_2103_03393/).

| Module | Source sections & labels | Summary of formalized content |
|:--- |:--- |:--- |
| [`Corridor.lean`](Papers/arxiv_2103_03393/Corridor.lean) | Sec. II ((1), (2), Def. 1, (3), Def. 2, (4), (5)–(6), Rem. 1, Def. 3, Def. 4, Prob. 1, (9)); Sec. III-A (Def. 5, Rem. 5, (10)) | `MixedTrafficCorridor`, `twoVehicleCorridor`, `sectionFourCorridor`, `VehicleState`, `DoubleIntegratorOn` integration/monotonicity, `bangCoastControl`/`Vel`/`Pos`, `dynamicSpacing`, `platoonGap`, `OVMFollowingOn`, `OVMFreeFlowOn`, `SteadyStateFlowOn`, `TwoModeFollowingOn`, `cavInformationSet`, `StateControlBoundsOn`, `PlatoonFormation` |
| [`TwoVehiclePlatoon.lean`](Papers/arxiv_2103_03393/TwoVehiclePlatoon.lean) | Sec. II (Lem. 1); Sec. III-A (Lem. 2, Thm. 1, (11)); Sec. III-B (Lem. 3, (12), Lem. 4, (13), Thm. 2, (15)) | Delayed OVM steady-state speed bound & counterexample, two-mode entry-speed induction, nonnegative-control impossibility, re-acceleration counterexample & coasting transition theorem, two-vehicle unconstrained `u_p` existence/uniqueness, exact `↔` feasibility bounds, and `twoVehicleCorridor` witness |
| [`MultiVehiclePlatoon.lean`](Papers/arxiv_2103_03393/MultiVehiclePlatoon.lean) | Sec. III-C (Def. 6, (16), Thm. 3, (17), Thm. 4, (19)); Sec. IV | `cumulativePlatoonGap` telescoping sum, `multiCumulativeTimeGap`, `multiCavTransitionInput`, `τ^t ≤ 2 C_1` counterexample, multi-vehicle existence/uniqueness & trajectory realization, exact `↔` feasibility interval, discriminant positivity, `N = 2` reduction, and `N = 2`, `N = 3` witnesses |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2103_03393.Corridor Papers.arxiv_2103_03393.TwoVehiclePlatoon Papers.arxiv_2103_03393.MultiVehiclePlatoon
lake exe module-system Papers.arxiv_2103_03393.Corridor Papers.arxiv_2103_03393.TwoVehiclePlatoon Papers.arxiv_2103_03393.MultiVehiclePlatoon
```

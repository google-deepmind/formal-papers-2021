# Discrete Two-Contour System with Co-Directional Movement (`arXiv:2104.09544v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of M. V. Yashina, A. G. Tatashev, and M. J. Fomina,
*"Discrete two-contour system with co-directional movement"* (`arXiv:2104.09544v1`, source file
`archiv-2-CM.tex`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Discrete two-contour system with co-directional movement*
- **Creators**: M. V. Yashina, A. G. Tatashev, M. J. Fomina
- **Source identifier & URL**: `arXiv:2104.09544v1` (latest arXiv version), <https://arxiv.org/abs/2104.09544>
- **Copyright notice**: Copyright (c) 2021 the author(s)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranties**: Provided by the original authors without warranties of any kind (see <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Modifications / adaptation notice**: This formalization is an AI-generated Lean 4 translation and formalization of the mathematical definitions, lemmas, and theorems in `archiv-2-CM.tex`, including explicit boundary-condition repairs documented below under `## Formalization Notes` and verified in `Papers/arxiv-2104.09544/ErrataCounterexamples.lean`.
- **Endorsement disclaimer**: No endorsement of this formalization by the original authors is implied.

## Overview

The paper studies a deterministic discrete-time two-contour traffic/cellular-automaton system on two
directed rings of $n \ge 2$ cells each (represented canonically on `ZMod n × ZMod n`). Contour 1
contains a cluster of $l_1$ consecutive particles, Contour 2 contains a cluster of $l_2$
consecutive particles ($0 < l_1 \le l_2 < n$), and the two rings share two common nodes at distance
$d$ ($0 < d \le n - d$), corresponding to transitions $n - 1 \to 0$ and $d - 1 \to d$ on both
rings. Each cluster advances one cell per unit time unless its leading particle is at a common node
strictly occupied by the other cluster, in which case it yields (remains stationary) for that step.

All declarations live inside `namespace Papers.arxiv_2104_09544` and are exported through
`Papers/arxiv-2104.09544.lean`.

## Formalization Notes

Every statement discrepancy documented below for `arXiv:2104.09544v1` (`archiv-2-CM.tex`) is backed
by a constructive, kernel-verified counterexample and sharp repair under standard Lean axioms in
`Papers/arxiv-2104.09544/ErrataCounterexamples.lean` and the main modules:

1. **Necessity boundary in Lemma 3 and Theorem 3 (`l₁ > n - d` vs. `d < l₁ ∧ n - d < l₂`)**:
   - **Location**: `arXiv:2104.09544v1`, Section 4 Lemma 3 (`archiv-2-CM.tex:99-104`) and Section 7
     Theorem 3 (`archiv-2-CM.tex:217-218`, referencing Equation `(3)`, `l₁ > n - d`).
   - **Discrepancy**: Under $0 < d \le n - d$ and $0 < l_1 \le l_2 < n$, the condition $l_1 > n - d$
     implies $d < l_1$ and $n - d < l_2$, so $l_1 > n - d$ is sufficient for the existence of an
     admissible collapse state and universal collapse (formalized verbatim in
     `lemma3_exists_isCollapseState_of_gt_sub` and `theorem3_of_gt_sub`). However, $l_1 > n - d$ is
     not necessary: whenever $d < l_1 \le n - d < l_2$, the state $(d - 1, -1)$ is an admissible
     collapse state and every admissible trajectory collapses. For $(n, d, l_1, l_2) = (5, 2, 3, 4)$,
     $l_1 = 3 \le 3 = n - d$, yet $(1, 4) = (d - 1, -1)$ is an admissible collapse state and $(0, 3)$
     transitions $(0, 3) \to (1, 4)$ in one step and remains collapsed forever
     (`erratum_collapse_criterion_counterexample`, `not_lemma3_literal_necessity`,
     `not_theorem3_literal`).
   - **Sharp repair**: `lemma3_exists_isCollapseState_iff` and `theorem3_collapse_criterion` prove
     the exact necessary and sufficient condition $d < l_1 \land n - d < l_2$.

2. **Collapse-state coordinates `(0, d)` and `(d, 0)` in proofs of Lemma 3 and Theorem 3**:
   - **Location**: `arXiv:2104.09544v1`, Section 4 proof of Lemma 3 (`archiv-2-CM.tex:103`) and
     Section 7 proof of Theorem 3 (`archiv-2-CM.tex:224-228`).
   - **Discrepancy**: In the 0-indexed convention where node 1 lies between cells $n - 1 \equiv -1$
     and $0$ and node 2 lies between cells $d - 1$ and $d$, a cluster is at node 1 when its leading
     particle is at $-1$ and at node 2 when its leading particle is at $d - 1$. The proof text
     instead writes $(0, d)$ and $(d, 0)$. For $(n, d, l_1, l_2) = (5, 2, 4, 4)$, neither $(0, 2)$ nor
     $(2, 0)$ is admissible or a collapse state, whereas $(-1, d - 1) = (4, 1)$ and
     $(d - 1, -1) = (1, 4)$ are admissible collapse states
     (`erratum_collapse_coordinates_counterexample`).
   - **Sharp repair**: `isCollapseState_iff`, `lemma3_exists_isCollapseState_iff`, and
     `theorem3_collapse_criterion` use the exact 0-indexed coordinates $(-1, d - 1)$ and $(d - 1, -1)$.

3. **Upper bound on `l₂` in Theorem 2 (`l₁ ≤ n - d` vs. `l₂ ≤ n - d`)**:
   - **Location**: `arXiv:2104.09544v1`, Section 6 Theorem 2 (`archiv-2-CM.tex:174`, `184-209`).
   - **Discrepancy**: Theorem 2 states its hypothesis as $l_1 \le n - d$ and $l_1 + l_2 > n$. When
     $l_2 > n - d$, two cases arise: (i) if $d < l_1 \le n - d < l_2$ (Case 3 in
     `archiv-2-CM.tex:200`), e.g. $(n, d, l_1, l_2) = (5, 2, 3, 4)$, the system collapses with
     $v_1 = v_2 = 0 \ne n / (l_1 + l_2)$ (`erratum_theorem2_case3_collapse_counterexample`);
     (ii) if $l_1 \le d$ and $l_2 > n - d$ with $l_1 + l_2 > n$ (a subcase of Case 1 in
     `archiv-2-CM.tex:184`), e.g. $(n, d, l_1, l_2) = (4, 2, 2, 3)$, the admissible state $(0, 3)$
     lies on the 6-cycle $(0, 3) \to (1, 3) \to (1, 0) \to (2, 1) \to (3, 1) \to (3, 2) \to (0, 3)$
     of minimal period $T = 6 \ne 5 = l_1 + l_2$ and average velocities
     $v_1 = v_2 = 2 / 3 \ne 4 / 5 = n / (l_1 + l_2)$ (`erratum_theorem2_case1_period_counterexample`,
     `not_theorem2_literal`, `not_theorem2_literal_velocity`).
   - **Sharp repair**: `theorem2_intermediate_cycle` and `theorem2_minimal_period` establish the
     exact regime hypothesis $n < l_1 + l_2 \land l_2 \le n - d$, under which $T = l_1 + l_2$ and
     $v_1 = v_2 = n / (l_1 + l_2)$ hold universally across all admissible initial states.

4. **Intermediate proof waypoint `(d + l₁, d)` at the boundary `l₁ = l₂ = n - d`**:
   - **Location**: `arXiv:2104.09544v1`, Section 6 proof of Theorem 2 (`archiv-2-CM.tex:193`).
   - **Discrepancy**: Along the cycle starting at $(l_1, 0)$, the proof writes
     $A(t_0 + d) = (d + l_1, d)$. When $l_1 = l_2 = n - d$ and $2d < n$, Cluster 1 reaches
     $n - 1 \equiv -1$ at step $d - 1$ while Cluster 2 is at $d - 1 < l_2$, so Cluster 1 is delayed
     at step $d - 1$ and $(l_1, 0)$ transitions directly to $(0, l_2)$ in $l_2$ steps without
     visiting $(d + l_1, d)$. For $(n, d, l_1, l_2) = (5, 2, 3, 3)$, $(3, 0)$ lies on a 6-cycle with
     $T = 6 = l_1 + l_2$ and $v_1 = v_2 = 5 / 6$, yet never visits $(d + l_1, d) = (0, 2)$
     (`erratum_theorem2_boundary_waypoint_counterexample`).
   - **Sharp repair**: `theorem2_intermediate_cycle` establishes the cycle through $(l_1, 0)$ and
     $(0, l_2)$ for all $n < l_1 + l_2$ and $l_2 \le n - d$, including the boundary $l_1 = l_2 = n - d$.

5. **Three-mode velocity completeness in Section 8 Conclusion (`{0, n/(l₁ + l₂), 1}` vs. fourth regime `n/(2(l₁ + l₂) - n)`)**:
   - **Location**: `arXiv:2104.09544v1`, Section 8 Conclusion (`archiv-2-CM.tex:235-240`).
   - **Discrepancy**: Following the `l₁ ≤ n - d` vs. `l₁ > n - d` split between Theorems 2 and 3,
     Section 8 states that across all parameters the equal asymptotic average velocity `v₁ = v₂` can
     only take the three values `0`, `n / (l₁ + l₂)`, or `1`. In the fourth parameter regime
     `l₁ ≤ d`, `n - d < l₂`, and `n < l₁ + l₂`, both clusters experience delays and the limit cycle
     has minimal period `T = 2 * (l₁ + l₂) - n` with average velocity
     `v₁ = v₂ = n / (2 * (l₁ + l₂) - n)`. For `(n, d, l₁, l₂) = (4, 2, 2, 3)`, `(0, 3)` is
     admissible and has velocity `2 / 3 ∉ {1, 4 / 5, 0}`
     (`erratum_conclusion_three_modes_counterexample`, `not_conclusion_three_modes_literal`).
   - **Sharp repair**: `fourth_regime_double_delay_cycle` and `fourth_regime_minimal_period` prove
     the exact cycle and velocity in the fourth regime, `conclusion_velocity_modes_three_regimes`
     establishes the three-value conclusion on the union of the three regimes covered by Theorems
     1–3, and `conclusion_velocity_spectrum` proves the unconditional four-regime velocity spectrum
     across all `ValidParams n d l₁ l₂`.

## Formalization Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Sec. 2 (`archiv-2-CM.tex:54-71`) | `State`, `ValidParams`, `IsAdmissible`, `clusterCell`, `occupiesNode1_iff_exists_adjacent`, `occupiesNode2_iff_exists_adjacent`, `step`, `traj`, `dist1`, `dist2`, `isAdmissible_step`, `isAdmissible_traj` | `0 < d`, `2 * d ≤ n`, `0 < l₁ ≤ l₂ < n`; initial state `x₀` admissible | Well-defined deterministic trajectory `x(t)`, adjacent-cell node occupation geometry, and cumulative distances `H₁(t), H₂(t)` | `ZMod n × ZMod n`, `Finset.range` | Canonical `ZMod n` ring arithmetic; `isAdmissible_step` proves admissibility invariance | `FAITHFUL` |
| Sec. 3 (`archiv-2-CM.tex:72-92`) | `IsLimitCycle`, `InFreeMovementFrom`, `ResultsInFreeMovement`, `InCollapseFrom`, `ResultsInCollapse`, `IsCollapseState`, `exists_limitCycle`, `isLimitCycle_iff_isPeriodicPt`, `exists_avgVelocity_of_traj`, `tendsto_avgVelocity1_of_isLimitCycle`, `tendsto_avgVelocity2_of_isLimitCycle`, `tendsto_avgVelocity_of_resultsInFreeMovement`, `tendsto_avgVelocity_of_resultsInCollapse` | `ValidParams n d l₁ l₂` (or `0 < n`), arbitrary `x₀ : State n` | Every trajectory enters a periodic limit cycle and has an asymptotic velocity; on any limit cycle of period `T`, `vᵢ = Aᵢ / T`; free movement yields `1` and collapse yields `0` | `Filter.Tendsto` (`atTop`, `nhds`) on `ℝ`, `Function.IsPeriodicPt` | Real division limits match `lim_{t → ∞} Hᵢ(t) / t`; finite state space pigeonhole gives `exists_limitCycle` | `FAITHFUL` |
| **Lemma 1** (`archiv-2-CM.tex:93-94`) | `lemma1_not_free_movement_of_add_gt`, `nonvacuity_lemma1` | `ValidParams n d l₁ l₂`, `n < l₁ + l₂`, `IsAdmissible d l₁ l₂ x₀` | `¬ResultsInFreeMovement d l₁ l₂ x₀` | `ZMod n × ZMod n` | Exact match; proved by pigeonhole on `ZMod n` cells; joint-hypothesis witness verified | `FAITHFUL` |
| **Lemma 2** (`archiv-2-CM.tex:95-97`) | `lemma2_canonical_states_on_limit_cycle`, `nonvacuity_lemma2` | `ValidParams n d l₁ l₂`, `IsLimitCycle d l₁ l₂ x₀ t₀ T`, `¬InFreeMovementFrom ...`, `¬InCollapseFrom ...` | Exists `t₁ ≥ t₀` with `traj d l₁ l₂ x₀ t₁` in `{(l₁, 0), (0, l₂), (d + l₁, d), (d, d + l₂)}` | `ZMod n × ZMod n` | Exact match; handles simultaneous node arrival and delay-release boundary subcases | `FAITHFUL` |
| **Lemma 3** (`archiv-2-CM.tex:99-104`) | `lemma3_exists_isCollapseState_iff`, `lemma3_exists_resultsInCollapse_iff`, `lemma3_exists_isCollapseState_of_gt_sub`, `isCollapseState_iff`, `not_lemma3_literal_necessity`, `nonvacuity_lemma3_gt_sub` | `ValidParams n d l₁ l₂` (and `n - d < l₁` in sufficiency corollary) | Existence of an admissible collapse state (and reachable collapse) `↔ d < l₁ ∧ n - d < l₂` | `ZMod n × ZMod n`, `IsCollapseState` | Repairs `l₁ > n - d` necessity boundary and `(0, d)`/`(d, 0)` typo (`README.md ## Formalization Notes` Items 1–2) | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| **Theorem 1**, Eqs. (1)–(2), (4) (`archiv-2-CM.tex:105-166`) | `theorem1_free_movement`, `theorem1_minimal_period`, `free_movement_criterion_iff`, `nonvacuity_theorem1_free_movement` | `ValidParams n d l₁ l₂`, `l₁ + l₂ ≤ n` (or iff criterion), `IsAdmissible d l₁ l₂ x₀` | `ResultsInFreeMovement ↔ l₁ + l₂ ≤ n`, eventual minimal period `T = n`, and `v₁ = v₂ = 1` | `ZMod n × ZMod n`, `Tendsto` on `ℝ`, `Function.minimalPeriod` | Exact match across all admissible initial states `x₀` | `FAITHFUL` |
| **Theorem 2**, Eqs. (5)–(6) (`archiv-2-CM.tex:168-210`) | `theorem2_intermediate_cycle`, `theorem2_minimal_period`, `theorem2_minimalPeriod_eq`, `theorem2_same_periodicOrbit`, `not_theorem2_literal`, `not_theorem2_literal_velocity`, `nonvacuity_theorem2_intermediate_cycle` | `ValidParams n d l₁ l₂`, `n < l₁ + l₂`, `l₂ ≤ n - d`, `IsAdmissible d l₁ l₂ x₀` | Every admissible `x₀` enters the same `(l₁ + l₂)`-cycle through `(l₁, 0)` and `(0, l₂)` of minimal period `T = l₁ + l₂` with `v₁ = v₂ = n / (l₁ + l₂)` | `ZMod n × ZMod n`, `Tendsto` on `ℝ`, `Function.minimalPeriod`, `Function.periodicOrbit` | Repairs `l₁ ≤ n - d` hypothesis to `l₂ ≤ n - d` and handles `l₁ = l₂ = n - d` (`README.md ## Formalization Notes` Items 3–4) | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| **Theorem 3**, Eq. (3) (`archiv-2-CM.tex:212-229`) | `theorem3_collapse_criterion`, `theorem3_of_gt_sub`, `not_theorem3_literal`, `nonvacuity_theorem3_collapse_criterion` | `ValidParams n d l₁ l₂` (and `n - d < l₁` in `theorem3_of_gt_sub`) | Universal `ResultsInCollapse` and `v₁ = v₂ = 0` iff `d < l₁ ∧ n - d < l₂` | `ZMod n × ZMod n`, `Tendsto` on `ℝ` | Repairs `l₁ > n - d` necessity boundary and collapse coordinates (`README.md ## Formalization Notes` Items 1–2) | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| **Conclusion** (`archiv-2-CM.tex:235-240`) | `conclusion_velocity_spectrum`, `fourth_regime_double_delay_cycle`, `fourth_regime_minimal_period`, `conclusion_velocity_modes_three_regimes`, `not_conclusion_three_modes_literal`, `nonvacuity_fourth_regime` | Unconditional `ValidParams n d l₁ l₂` (plus 3-regime restriction and 4th-regime specialization) | Equality `v₁ = v₂ = v` independent of admissible `x₀` with `v ∈ {1, n / (l₁ + l₂), 0, n / (2 * (l₁ + l₂) - n)}` | `ZMod n × ZMod n`, `Tendsto` on `ℝ`, `Function.minimalPeriod` | Repairs omission of the fourth parameter regime `l₁ ≤ d ∧ n - d < l₂ ∧ n < l₁ + l₂` (`README.md ## Formalization Notes` Item 5) | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |

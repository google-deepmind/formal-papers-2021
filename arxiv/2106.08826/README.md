# Formalization of `arXiv:2106.08826v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `report.tex` (`arXiv:2106.08826v3`, June 2021, rev. September 2021).

---

### 1. Big-$M$ Bound in Eq. (18) Under Zero-Cost Agents

- **Source location**: Section 4.3, line 1042 (Eq. (18), line 1013).
- **Statement in source**: When setting the Big-$M$ constant in
  $$\lambda_{st} \geq \frac{1}{M}\sum_{j=1}^N K_{sj}\sum_{a=1}^A \sum_{\tau=\max(1, t-\Delta_a)}^t \alpha_{aj\tau},$$
  the source writes that *"Considering Equation (16) a suitable value for $M$ here is $M = B/\min [C_a \mid C_a > 0 ~ a=1,\ldots,A]$."*
- **Note**: While this bound holds whenever every agent has strictly positive knockout cost (`∀ a, 0 < C a`, proved in `Papers.arxiv_2106_08826.knockoutWindowCount_le_budget_div_min` in [Knockout.lean](Papers/arxiv_2106_08826/Knockout.lean)), taking the minimum only over `{a | C_a > 0}` fails when at least one agent has $C_a = 0$ and another agent has $C_{a'} > 0$. An agent with $C_a = 0$ can initiate arbitrarily many knockouts without consuming budget $B$, causing the numerator of Eq. (18) to exceed $B/\min_{C_a > 0} C_a$ and forcing $\lambda_{st} > 1$, which makes Eq. (18) infeasible for binary $\lambda_{st} \in \{0, 1\}$.
- **Lean counterexample**: `Papers.arxiv_2106_08826.paperBigM_zero_cost_counterexample` ([Knockout.lean](Papers/arxiv_2106_08826/Knockout.lean)) constructs a concrete two-agent instance on `SimpleGraph.pathGraph 2` (`target = 1`, `γ = 0`, `T = 3`, two sensors covering `v = 0` with `Ω = 2`, `C = ![0, 1]`, `B = 1`, `M = 1`) satisfying `∀ s, d s target = false`, `∀ a, γ a ≠ target`, `IsMovementFeasible`, `SatisfiesFixedTarget`, `SatisfiesHorizonTarget`, `SatisfiesTargetExit`, `SatisfiesExcessAgentsKnockout`, and every knockout/detection constraint except `SatisfiesSensorDisabledLower`, where `knockoutWindowCount = 2 > 1 = M` and no binary `lam` satisfies `SatisfiesSensorDisabledLower`.
- **Amended statements**:
  - Under the positivity assumption `∀ a, 0 < C a` (with `[Nonempty α]`), `M = B / min_a C a` is valid (`knockoutWindowCount_le_budget_div_min` in [Knockout.lean](Papers/arxiv_2106_08826/Knockout.lean)).
  - Without positivity assumptions on `C`, `M = (Fintype.card α : ℝ) * T` is unconditionally valid whenever each agent can occupy at most one vertex per time step (`knockoutWindowCount_le_card_mul` in [Knockout.lean](Papers/arxiv_2106_08826/Knockout.lean)).

---

### 2. Variable Reduction Eq. (12) in Multi-Agent Formulations with Knockout or Confusion

- **Source location**: Section 3.3, lines 891–895 (Eq. (12)), combined with Section 4.3, lines 1077–1081 (Eq. (21)), and Section 6, lines 1497–1501 (Eq. (28)).
- **Statement in source**: Eq. (12) sets
  $$x_{avt} = 0 \quad\text{whenever } D_{\gamma(a)v} \leq t \text{ and } t + D_{vN} > T$$
  (for $a = 1,\dots,A$, $v = 1,\dots,N$, $t = 1,\dots,T$).
- **Note**: In the movement-only model with Eq. (13) (`x_{a01} ≥ 1 - ∑_{t=1}^T x_{aNt}`) and target-exit forcing Eq. (9), every agent staying active at any $t \geq 1$ must subsequently visit target $N$, so Eq. (12) holds unconditionally (`eq_zero_of_add_edist_gt` in [Movement.lean](Papers/arxiv_2106_08826/Movement.lean)). Likewise, in a single-agent problem (`Subsingleton α`), the sole agent must reach $N$, so Eq. (12) holds even with knockout or confusion actions (`eq_zero_of_add_edist_gt_of_horizon_subsingleton` in [MultiAgentReduction.lean](Papers/arxiv_2106_08826/MultiAgentReduction.lean)).
  However, in multi-agent formulations ($A \geq 2$), Eq. (13) is relaxed to Eq. (21) (knockout) and Eq. (28) (knockout or confusion) precisely so that a supporting agent $a$ can remain active solely to execute a knockout or confusion action before transitioning to absorbing vertex $0$ without ever visiting target $N$ (as noted on line 1084). Such a supporting agent can legitimately occupy a vertex $v$ at $t \geq 1$ with $t + D_{vN} > T$ while satisfying all movement, target-arrival, target-exit, excess-agent, and knockout/confusion constraints.
- **Lean counterexamples**: Both on `SimpleGraph.pathGraph 4` with two agents starting at `0`, target `3`, and horizon `T = 3` (`1 + edist 0 3 = 4 > 3 = T`, `x 1 1 (some 0) = 1`):
  - `Papers.arxiv_2106_08826.reduction2_multiagent_knockout_counterexample` ([MultiAgentReduction.lean](Papers/arxiv_2106_08826/MultiAgentReduction.lean)) has two sensors covering `v = 1` (`Ω = 2`, `d s 3 = false`, `M = 1`, `B = 1`) and satisfies `IsMovementFeasible`, `SatisfiesHorizonTarget`, `SatisfiesTargetExit`, `SatisfiesExcessAgentsKnockout` (Eq. (21)), and `IsKnockoutFeasible`, with agent `1` disabling the sensors at `(t = 1, v = 0)` so agent `0` passes safely to `target`.
  - `Papers.arxiv_2106_08826.reduction2_multiagent_confusion_counterexample` ([MultiAgentReduction.lean](Papers/arxiv_2106_08826/MultiAgentReduction.lean)) has confusion costs `Cc = ![2, 1]`, `B = 1`, `Q 1 = 1/2 < 3/4 ≤ 9/10 = Qc 1` and satisfies `IsMovementFeasible`, `SatisfiesHorizonTarget`, `SatisfiesTargetExit`, `SatisfiesExcessAgentsAction` (Eq. (28)), `IsConfusionFeasible`, and `SatisfiesRequiredPED Q Qc 3 (3 / 4) x z`.
- **Amended statements**: In multi-agent knockout/confusion formulations, Eq. (12) holds unconditionally for any individual agent $a$ that initiates no knockout or confusion actions at times $t \geq 1$ (`eq_zero_of_add_edist_gt_of_no_action` and `eq_zero_of_add_edist_gt_of_no_knockout` in [MultiAgentReduction.lean](Papers/arxiv_2106_08826/MultiAgentReduction.lean)), and holds for all agents whenever `Subsingleton α` (`eq_zero_of_add_edist_gt_of_horizon_subsingleton`).

## Source & Attribution

- **Title**: *A discrete optimisation approach for target path planning whilst evading sensors*
- **Author(s)**: J. E. Beasley
- **Copyright**: Copyright © 2021 J. E. Beasley (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.08826v3 (`arXiv:2106.08826v3`, June 2021, rev. September 2021); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical formulations, algebraic linearisations, graph-theoretic reductions, monotonicity/optimality properties, and heuristic soundness/suboptimality results in **Sections 3–7** of `report.tex` (`arXiv:2106.08826v3`, June 2021, rev. September 2021).

- **Empirical and narrative sections**: Sections 1–2 (introduction and literature survey), the Section 5.1 remark leaving combined knockout-and-probability models to future work, Section 8 (empirical CPLEX runtime benchmarks on randomly generated Euclidean test instances), and Section 9 (conclusions) consist of narrative exposition and computational experiments rather than mathematical theorems; the Section 6.3 successive shortest path suboptimality phenomenon (`Tables 1–2`) is realized abstractly in `sspHeuristic_suboptimal_witness`.
- **Statement discrepancies**: Two technical discrepancies identified during formalization (the Big-$M$ formula in Eq. (18) when some agent has zero knockout cost $C_a = 0$, and the multi-agent applicability of Eq. (12) under Eqs. (21) and (28)) are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`report.tex`) | Lean Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 3 (Eqs. (1)–(13)) | [Movement.lean](Papers/arxiv_2106_08826/Movement.lean) | Movement MILP constraints (Eqs. (1)–(10)), absorbing-walk equivalence, shortest-path reductions (Eqs. (11)–(12)), minimum-time arrival uniqueness, excess agents (Eq. (13)), exit strategy |
| Section 4.1–4.3 (Eqs. (14)–(21)) | [Knockout.lean](Papers/arxiv_2106_08826/Knockout.lean) | Vulnerable/safe vertices, knockout & detection constraints (Eqs. (14)–(21)), Big-$M$ exactness (Eq. (18)), `C_a = 0` counterexample, post-processing normalization, zero-budget vanishing |
| Section 4.4 (`B = 0`) | [KnockoutZeroBudget.lean](Papers/arxiv_2106_08826/KnockoutZeroBudget.lean) | Reduction of `B = 0` knockout problems to shortest paths on `safeGraph`, fixed-target/horizon equivalences, minimum-time equality |
| Section 5 (Eq. (22)) & Section 6 (`Q^c`) | [EvasionProb.lean](Papers/arxiv_2106_08826/EvasionProb.lean) | Sensor miss probabilities $q_{sv}$, $Q_v(\Omega)$ (Eq. (22)) bridged to `TauCeti.Probability.poissonBinomialMeasure`, closed forms (`Ω = 0, 1, 2`), monotonicity in `Ω` and `q`, walk log-linearisation |
| Section 5 (Eqs. (23)–(24)) | [DetectionProb.lean](Papers/arxiv_2106_08826/DetectionProb.lean) | Path `PED` and `logPathPED`, exponential/logarithmic equivalence, unit-`PED` bounds, horizon monotonicity in `T`, minimum-time/required-`PED` trade-off |
| Section 6–6.1 (Eqs. (25)–(38)) | [Confusion.lean](Papers/arxiv_2106_08826/Confusion.lean) | Confusion window activation, combined budget, excess-agent action constraint (Eq. (28)), Fortet conjunction linearisation, log `PED` (Eqs. (25)–(34)), required-`PED` log equivalence and valid cuts (Eqs. (35)–(38)) |
| Section 6.2 (Biobjective) | [Biobjective.lean](Papers/arxiv_2106_08826/Biobjective.lean) | Biobjective time-vs-`PED` vector `timePEDBiobjective`, Pareto efficiency and weak efficiency, fixed-path non-separability witness, Pareto frontier witness |
| Section 6.3 (Supporting BFS) | [ActiveWalkBFS.lean](Papers/arxiv_2106_08826/ActiveWalkBFS.lean) | Greedy max-coverage vertex selection `maxSensorVertex` and breadth-first shortest active-subgraph walk `shortestActiveWalk` with optimality and completeness |
| Section 6.3 (Walk Action Schedules) | [SSPWalkSchedule.lean](Papers/arxiv_2106_08826/SSPWalkSchedule.lean) | Walk-level knockout and confusion schedule enumeration (`walkHasKnockoutSchedule`, `walkConfusionPED`, `walkHasConfusionSchedule`) and single-agent / `α`-indexed heterogeneous multi-agent MIP soundness |
| Section 6.3 (`SSP` Heuristic) | [SSPHeuristic.lean](Papers/arxiv_2106_08826/SSPHeuristic.lean) | `sspAgentLoop` and `sspMultiAgent` with knockout and confusion MIP soundness, concrete suboptimality witness (`sspHeuristic_suboptimal_witness`), and 2-agent heterogeneous confusion witness |
| Section 7 (Eqs. (39)–(42)) | [Restrictions.lean](Papers/arxiv_2106_08826/Restrictions.lean) | Cooldown restrictions (Eqs. (39)–(40)) and hold/stationarity restrictions (Eqs. (41)–(42)), monotonicity and characterization lemmas |
| Sections 3.3, 4.3, 6 (Eq. (12)) | [MultiAgentReduction.lean](Papers/arxiv_2106_08826/MultiAgentReduction.lean) | Multi-agent knockout/confusion counterexamples to Eq. (12) under Eqs. (21) and (28) and repaired action-free / single-agent reductions |

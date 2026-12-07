# Decentralized Sliding-Mode Control Laws for the Bearing-Based Formation Tracking Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dung Van Vu and Minh Hoang Trinh, *"Decentralized sliding-mode control laws
for the bearing-based formation tracking problem"* (`arXiv:2110.05153v1`).

## Formalization Notes

The notes below record localized sign and specification discrepancies identified while formalizing
Dung Van Vu and Minh Hoang Trinh, *"Decentralized sliding-mode control laws for the bearing-based
formation tracking problem"* (`arXiv:2110.05153v1`, `main.tex`).

### 1. Sign of Relative Position and Velocity Terms in the Consensus Observer (Section 3.2.1, Eq. (15))

- **Source location**: `main.tex`, Section 3.2.1, Eq. (15) (lines 173–174).
- **Source statement**: The consensus observer acceleration update is written as
  $$\dot{\hat{\mathbf{v}}}_i = \mathbf{u}_i + k_3 \sum_{j \in \mathcal{N}_i} (\hat{\mathbf{p}}_j - \hat{\mathbf{p}}_i + \mathbf{p}_j - \mathbf{p}_i) + k_6 \sum_{j \in \mathcal{N}_i} (\hat{\mathbf{v}}_j - \hat{\mathbf{v}}_i + \mathbf{v}_j - \mathbf{v}_i).$$
- **Note**: Because the sensed relative measurements are $\mathbf{p}_j - \mathbf{p}_i$ and
  $\mathbf{v}_j - \mathbf{v}_i$, the estimation error differences are
  $(\hat{\mathbf{p}}_j - \mathbf{p}_j) - (\hat{\mathbf{p}}_i - \mathbf{p}_i) = (\hat{\mathbf{p}}_j - \hat{\mathbf{p}}_i) - (\mathbf{p}_j - \mathbf{p}_i)$
  and
  $(\hat{\mathbf{v}}_j - \mathbf{v}_j) - (\hat{\mathbf{v}}_i - \mathbf{v}_i) = (\hat{\mathbf{v}}_j - \hat{\mathbf{v}}_i) - (\mathbf{v}_j - \mathbf{v}_i)$.
  With the printed plus signs, $\hat{\mathbf{p}}_i = \mathbf{p}_i$, $\hat{\mathbf{v}}_i = \mathbf{v}_i$
  is not an equilibrium whenever neighbors have distinct positions ($\mathbf{p}_j \ne \mathbf{p}_i$),
  and the stacked observer equation in lines 196 and 201–202 would acquire a non-vanishing forcing
  term $+2 k_3 \mathbf{A} \mathbf{p}_F + \cdots$ rather than $\dot{\boldsymbol{\delta}} = -k_3 \mathbf{A}\boldsymbol{\gamma} - k_6 \mathbf{A}\boldsymbol{\delta}$.
- **Formalization**: Replace $+ (\mathbf{p}_j - \mathbf{p}_i)$ and $+ (\mathbf{v}_j - \mathbf{v}_i)$ in
  Eq. (15) with $- (\mathbf{p}_j - \mathbf{p}_i)$ and $- (\mathbf{v}_j - \mathbf{v}_i)$, matching
  Eqs. (20)–(21) and Theorem 2 (`IsClosedLoopControl2.coupled_acc` and
  `theorem2_control_with_estimators` in [`MainTheorems.lean`](Papers/arxiv_2110_05153/MainTheorems.lean)).

### 2. Omitted Seventh Bearing Constraint in the Five-Agent Simulation Example (Section 4, Eq. (24))

- **Source location**: `main.tex`, Section 4, lines 260–269 (Eq. (24))
  and `Fig/network.png`.
- **Source statement**: Line 260 states that the five-agent desired formation ($l = 2$ leaders
  $1, 2$ and $f = 3$ followers $3, 4, 5$ in $\mathbb{R}^2$) is specified by *"seven desired
  bearing vectors"*, and `Fig/network.png` depicts six solid sensing edges $(3,1), (3,2), (4,2)$
  and $\{3,4\}, \{4,5\}, \{3,5\}$ together with a dotted line between leaders $1$ and $2$.
  However, Eq. (24) lists only the six desired bearing vectors
  $\mathbf{g}_{31}^* = \mathbf{g}_{42}^* = [1, 0]^\top$,
  $\mathbf{g}_{32}^* = \mathbf{g}_{54}^* = \frac{1}{\sqrt{2}}[1, 1]^\top$,
  $\mathbf{g}_{34}^* = [0, 1]^\top$, and
  $\mathbf{g}_{35}^* = \frac{1}{\sqrt{2}}[-1, 1]^\top$, omitting the seventh leader-leader bearing
  $\mathbf{g}_{12}^* = [0, 1]^\top$.
- **Counterexample and formalization**:
  - On the six-edge leader-follower graph `simGraph` alone (without the leader-leader bearing
    constraint $\mathbf{g}_{12}^* = [0, 1]^\top$), the desired configuration `simDesiredPos t`
    is **not** infinitesimally bearing rigid: the non-trivial infinitesimal displacement
    $\delta \mathbf{p}_1 = [0, 0]^\top$,
    $\delta \mathbf{p}_2 = \delta \mathbf{p}_3 = \delta \mathbf{p}_4 = \delta \mathbf{p}_5 = [1, 0]^\top$
    preserves all six edge bearings without being a uniform translation plus scaling
    (`simDesiredFormation_not_isInfinitesimallyBearingRigid` in
    [`SimulationExample.lean`](Papers/arxiv_2110_05153/SimulationExample.lean)). (Note that $\mathcal{B}_{ff} > 0$ already
    holds on `simGraph` via `sim_followerBearingLaplacian_posDef` because the leaders' positions are
    pinned in Lemma 1.)
  - Including the seventh leader-leader bearing constraint $\mathbf{g}_{12}^* = [0, 1]^\top$
    (`simDesiredFormation_rigid_with_leader_bearing`) or adding a single follower-leader edge such
    as $(4, 1)$ with $\mathbf{g}_{41}^* = \frac{1}{\sqrt{2}}[1, -1]^\top$ (`simRepairedGraph`,
    `simRepairedFormation_isInfinitesimallyBearingRigid`) makes the desired formation
    unconditionally infinitesimally bearing rigid and satisfies all hypotheses of Assumptions 1–2
    (`simRepaired_assumption1`, `sim_assumption2`).

### 3. Distinct-Leaders Side Condition in Lemma 1 and Assumption 1 (Section 2, Lemma 1)

- **Source location**: `main.tex`, Section 2, Assumption 1 and Lemma 1.
- **Note**: Lemma 1 concludes that $\mathcal{B}_{ff}$ is positive definite from infinitesimal bearing
  rigidity of $(\mathcal{G}, \mathbf{p}^*)$ and $l \ge 2$. In the proof, an infinitesimal bearing
  motion $\delta \mathbf{p}$ vanishing on all leaders ($\delta \mathbf{p}_k = \mathbf{0}$ for
  $k \in \mathcal{L}$) has the trivial form $\delta \mathbf{p}_i = c \mathbf{p}_i^* + \mathbf{t}$;
  deducing $c = 0$ and $\mathbf{t} = \mathbf{0}$ requires at least two leaders to occupy distinct
  positions. If all leaders coincide at a common point $\mathbf{p}_0$, the pure scaling mode
  $\delta \mathbf{p}_i = \mathbf{p}_i^* - \mathbf{p}_0$ vanishes on all leaders and preserves every
  edge bearing, yielding a nontrivial vector in $\ker(\mathcal{B}_{ff})$ whenever some follower lies
  away from $\mathbf{p}_0$.
- **Formalization**: `followerBearingLaplacian_posDef` (Lemma 1) includes the explicit distinct-leaders
  hypothesis `hlead_distinct`, and `Assumption1` records the corresponding field `leaders_distinct`
  (inherited by Theorems 1 and 2 in [`ControlWithoutEstimators.lean`](Papers/arxiv_2110_05153/ControlWithoutEstimators.lean)
  and [`MainTheorems.lean`](Papers/arxiv_2110_05153/MainTheorems.lean)).

## Source & Attribution

- **Title**: *Decentralized sliding-mode control laws for the bearing-based formation tracking problem*
- **Author(s)**: Dung Van Vu, Minh Hoang Trinh
- **Copyright**: Copyright © 2021 Dung Van Vu, Minh Hoang Trinh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.05153 (`arXiv:2110.05153v1`); arXiv cs.MA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, theorems, and the Section 4 planar formation witness from `arXiv:2110.05153v1`
(`main.tex` and `Fig/network.png`) are formalized in
`namespace Papers.arxiv_2110_05153` with zero `sorry`s and proved unconditionally **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Localized sign/specification discrepancies and the distinct-leaders side condition in
`arXiv:2110.05153v1` (the sign of the relative position/velocity consensus terms in Eq. (15), the
omitted seventh leader-leader bearing `g_{12}^* = [0, 1]ᵀ` in Section 4 Eq. (24), and distinct
leader desired positions in Lemma 1) are documented in `## Formalization Notes`. Numerical
integration plots (`Figs. 2–7`) are outside the scope of formal theorem proving, while the exact
five-agent formation geometry, leader trajectory, standing assumptions, and gain conditions from
Section 4 are formally verified.

## Module Map

All declarations live in `namespace Papers.arxiv_2110_05153` and are re-exported by
[`Papers/arxiv_2110_05153.lean`](Papers/arxiv_2110_05153/):

- **[`Defs.lean`](Papers/arxiv_2110_05153/Defs.lean)** (Section 2):
  - Vector inner product, Euclidean/1/∞-norms, and `1_f ⊗ v` (`vecDot`, `euclidNorm`, `l1Norm`,
    `linftyNorm`, `kroneckerOneVec`).
  - Bearing vectors `g_{ij}` and orthogonal projection matrices `P_g = I_d - g gᵀ`
    (`bearingVec`, `bearingProj`).
  - Leader-follower sensing/communication digraphs (`LeaderFollowerGraph l f`), graph Laplacian
    block `L_{ff}`, directed reachability (`EveryFollowerReachesLeader`), and positive definiteness
    of `L_{ff}` (`followerLaplacian_posDef`, Eq. (3)).
  - Bearing Laplacian block `ℬ_{ff}`, infinitesimal bearing motions, infinitesimal bearing
    rigidity (`IsInfinitesimalBearingMotion`, `IsInfinitesimallyBearingRigid`), and **Lemma 1**
    (`followerBearingLaplacian_posDef`).
  - Standing **Assumption 1** (`Assumption1`), **Assumption 2** (`Assumption2`), and **Problem 1**
    (`SolvesProblem1`).
- **[`StabilityTools.lean`](Papers/arxiv_2110_05153/StabilityTools.lean)** (Section 3.1.2, Section 3.2.2 & Appendix A):
  - **Lemma 3 (Appendix A)**: Bhat–Bernstein finite-time convergence for
    absolutely continuous Lyapunov functions (`finiteTime_settlement_of_ae_deriv_le_rpow`,
    `bhatBernstein_finiteTime_stability`).
  - **Lemma 2**: Filippov differential-inclusion formulation of
    `ẋ = -A (k sign(x) + 1_n ⊗ d)` (Eq. (6)) and finite-time convergence to zero
    (`filippovSignumField`, `filippovSignumSystem_finiteTime_zero`).
  - Kronecker positive definiteness `L_{ff} ⊗ I_d > 0` (`kronecker_posDef_one`), Hurwitz stability
    of second-order block companion matrices (`blockCompanionMatrix`,
    `blockCompanionMatrix_isHurwitzStable`, Eqs. (20)–(21)), and ISS vanishing-input convergence
    (`hurwitz_exp_input_tendsto_zero`, Eqs. (22)–(23)).
- **[`ControlWithoutEstimators.lean`](Papers/arxiv_2110_05153/ControlWithoutEstimators.lean)** (Section 3.1):
  - Invariance of desired relative positions (`desired_rel_pos_const`) and reduction of Problem 1
    to follower convergence (`solvesProblem1_of_follower_tendsto`).
  - Sliding variable `s_i` (`slidingVar1`, Eq. (5)), Filippov closed-loop Control Law 1
    (`IsClosedLoopControl1`, Eqs. (4)–(5)), and algebraic identity
    `s_F = ℬ_{ff} (v_F - 1_f ⊗ v_c + k_1 (p_F - p_F^*))`
    (`slidingVar1_eq_followerBearingLaplacian_mulVec`, Eqs. (10)–(11)).
  - Finite-time convergence of `s_F` (`slidingVar1_finiteTime_zero`, Eq. (12)) and **Theorem 1**
    (`theorem1_control_without_estimators`).
- **[`MainTheorems.lean`](Papers/arxiv_2110_05153/MainTheorems.lean)** (Section 3.2):
  - Virtual sliding variable `s_i` (`slidingVar2`, Eq. (18)) and closed-loop Control Law 2 with
    consensus observers and sliding-mode desired-trajectory estimators
    (`IsClosedLoopControl2`, Eqs. (13)–(18)).
  - **Theorem 2** (`theorem2_control_with_estimators`): exponential convergence of `(p̄_F, v̄_F)`
    (Eq. (19)) and observer error `(γ, δ)` (Eqs. (20)–(21)), ISS convergence of the tracking error
    system (Eqs. (22)–(23)), and `SolvesProblem1`.
- **[`SimulationExample.lean`](Papers/arxiv_2110_05153/SimulationExample.lean)** (Section 4):
  - Five-agent planar formation (`l = 2`, `f = 3`, `d = 2`) from `Fig/network.png` and Eq. (24)
    (`simGraph`, `simDesiredBearing`, `simLeaderVel`, `simDesiredPos`), verifying `L_{ff} > 0`,
    `ℬ_{ff} > 0`, joint satisfiability of `Assumption1` and `Assumption2` on `simRepairedGraph`
    (`simRepaired_assumption1`, `sim_assumption2`), gain inequalities (`sim1_gains_valid`,
    `sim2_gains_valid`), and the Section 4 bearing-rigidity edge count (`## Formalization Notes`).

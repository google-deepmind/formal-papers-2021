# Planning for Package Deliveries in Risky Environments Over Multiple Epochs (`arXiv:2110.09917v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled theorems, algorithms, and Markov decision process isomorphism
in *Planning for Package Deliveries in Risky Environments Over Multiple Epochs* by Blake Wilson,
Jeffrey Hudack, and Shreyas Sundaram (`arXiv:2110.09917v1`).

## Formalization Notes

The notes below record statement discrepancies encountered when formalizing the compiled text of
Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram, *Planning for Package Deliveries in Risky
Environments Over Multiple Epochs* (`arXiv:2110.09917v1`, 2021-10-19). Every entry cites the
compiled LaTeX location, exhibits a Lean counterexample satisfying all standing assumptions of the
paper, and points to the amended theorem proved under standard Lean axioms.

---

### 1. Lemma 4 (`lem:IHRSPD_finite_expected_reward`, `variants.tex` lines 121–140)

- **Source statement (`arXiv:2110.09917v1`)**: Claims unconditionally that *"Every instance of
  IHRSPD has a finite expected reward."*
- **Note**: Section II (`1_package_delivery_formulation.tex` line 3) defines each package
  reward $r_i \in \mathbb{R}_+$ ($r_i > 0$) and each single-leg survival probability
  $\rho_i \in [0, 1]$, allowing $\rho_i = 1$. The proof of Lemma 4 on line 134 of `variants.tex`
  assumes that the maximum epoch survival probability $\rho'$ satisfies $\rho' < 1$, omitting the
  risk-free boundary case $\rho_i = 1$. When any package satisfies $\rho_i = 1$, repeating that
  singleton plan every epoch keeps $P(\alpha_h = 1) = 1$ forever and yields constant positive epoch
  expected reward $r_i > 0$, so the infinite-horizon expected reward series diverges to $+\infty$.
- **Lean counterexample**: `Papers.arxiv_2110_09917.ihrExpectedReward_not_summable_of_survProb_one`
  in [`InfiniteHorizonFormulation.lean`](Papers/arxiv_2110_09917/InfiniteHorizonFormulation.lean),
  constructed on `Fin 1` with $r_0 = 1$, $\rho_0 = 1$, $\theta = 0$, and stationary singleton plan
  `fun _ ↦ singletonEpochPlan 0`.
- **Amended formalization**: `Papers.arxiv_2110_09917.ihrExpectedReward_summable` and
  `Papers.arxiv_2110_09917.ihrExpectedReward_le_bound` in
  [`InfiniteHorizonFormulation.lean`](Papers/arxiv_2110_09917/InfiniteHorizonFormulation.lean),
  adding the strict riskiness hypothesis `P.IsStrictlyRisky` ($\forall i,\, \rho_i < 1$). Downstream
  Lemma 5 (`mihrspd_optimal_stationary_policy`) and Corollary 4
  (`exists_stationary_optimal_ihrPlan`) inherit this condition for uniform stage-reward summability.

---

### 2. Definitions 3–4 & Cited External Theorem 1 (`thm:stationary_policy`, `variants.tex` lines 143–155, 213–222)

- **Source statement (`arXiv:2110.09917v1`)**: Citing Cavazos-Cadena, Feinberg, and
  Montes-De-Oca (*Mathematics of Operations Research* 25(4), 2000, pp. 657–666) after Definition 3
  (which allows a denumerable state space $S$ at most bijective to $\mathbb{N}$), states that any
  MDP with compact state-dependent action sets $A(x) \subset A$ in a metric space $A$, continuous
  transition probabilities $a \mapsto p_{xy}(a)$, upper semicontinuous rewards
  $a \mapsto R(x, a) \in [-\infty, \infty)$, and continuous number of positive recurrent classes
  $\mathbf{N}^\tau$ admits an optimal stationary policy maximizing the expected total reward
  $V(x, \pi) = \mathbb{E}_x^\pi[\sum_{h=1}^\infty R(X_h, A_h)]$ (Eq. (20)).
- **Notes**:
  1. **Omitted finite-state and positive-summability hypotheses**: Theorem 1 omits both a **finite
     state space** requirement and a **positive stage-reward summability** requirement. (Indeed, the
     cited paper by Cavazos-Cadena et al. establishes its existence theorem for finite state spaces
     and itself provides a counterexample showing failure on denumerable state spaces.) Even when
     all total rewards are summable and uniformly bounded strictly below $1$, a denumerable-state
     unichain MDP with compact metric action space `Bool`, continuous transition probabilities and
     rewards, and constant $\mathbf{N}^\tau \equiv 1$ can have no optimal stationary policy.
  2. **Literal $h = 1$ index typo in Eq. (20)**: Eq. (20) (`variants.tex` line 152) sums
     $\sum_{h=1}^\infty R(X_h, A_h)$ starting at $h = 1$ instead of $h = 0$. When $R(X_0, \cdot) \ne
     0$, maximizing $\mathbb{E}_x^\pi[\sum_{h=1}^\infty R(X_h, A_h)]$ can make the optimal action at
     future visits depend on whether $t = 0$ has passed, admitting a 2-state, 2-action compact-action
     MDP where no (even randomized) stationary policy is optimal for Eq. (20) indexed from $h = 1$
     (though every state with $R(x, \cdot) \equiv 0$—including `.alive` in `MIHRSPD`—gives $V_{h=1} =
     V_{t=0}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2110_09917.exists_countable_unichain_no_optimal_stationary_policy` in
    [`InfiniteHorizonFormulation.lean`](Papers/arxiv_2110_09917/InfiniteHorizonFormulation.lean), on
    denumerable state space `Option ℕ` and compact discrete action space `Bool`, where `none` is
    absorbing ($\mathbf{N}^\tau \equiv 1$ and every `some n` has return probability $0$ at all
    $t \ge 1$ under all policies), stopping from `some n` earns $1 - 2^{-(n+1)}$, and stationary
    policies achieve $1 - 2^{-(m+1)} \to 1$ while every policy has total reward strictly less
    than $1$.
  - `Papers.arxiv_2110_09917.exists_finite_compact_no_optimal_stationary_from_one` in
    [`CompactActionMdp.lean`](Papers/arxiv_2110_09917/CompactActionMdp.lean), on a 2-state,
    2-action MDP (`Fin 2` states and 2 discrete metric actions) showing literal $h = 1$ indexing
    lacks an optimal (even randomized) stationary policy when $R(X_0, \cdot) \ne 0$.
- **Amended formalization**:
  `Papers.arxiv_2110_09917.compactAction_stationary_optimal_totalReward` in
  [`CompactActionTheorem1.lean`](Papers/arxiv_2110_09917/CompactActionTheorem1.lean), proving cited
  external Theorem 1 of Cavazos-Cadena–Feinberg–Montes-De-Oca (2000) in full finite-state,
  compact-metric state-dependent action-set $A(x) \subseteq A$, continuous transition kernel,
  extended-real upper-semicontinuous reward $R(x, a) \in [-\infty, \infty)$, continuous positive
  recurrent class count $\mathbf{N}^\tau$ (via Schweitzer's projection continuity in
  [`MarkovProjection.lean`](Papers/arxiv_2110_09917/MarkovProjection.lean)), and finite total
  expected positive reward $\sum_{t=0}^\infty \mathbb{E}_x^\pi[R(X_t, A_t)^+] < \infty$
  generality under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with
  the literal $h = 1$ corollary
  `Papers.arxiv_2110_09917.compactAction_stationary_optimal_totalReward_from_one` (for initial
  states with $R(x, \cdot) \equiv 0$) and the discontinuous `EReal` non-vacuity witness
  `Papers.arxiv_2110_09917.exists_compactAction_usc_ereal_witness`. Downstream
  `mihrspd_optimal_stationary_policy` in
  [`MarkovIsomorphism.lean`](Papers/arxiv_2110_09917/MarkovIsomorphism.lean) derives directly from
  `compactAction_stationary_optimal_totalReward`.

---

### 3. Corollary 5 (`cor:optimal_IHRSPD`, `variants.tex` lines 284–289)

- **Source statement (`arXiv:2110.09917v1`)**: Claims unconditionally that the optimal stationary
  package delivery plan solving `IHRSPD` is $\mathcal{C}_h = \{W_{\max}\}$ for every epoch $h$,
  where $W_{\max}$ maximizes the single-package reward-to-risk ratio $\gamma_i$.
- **Note**: Lemma 7 (`lem:optimal_package_delivery_horizon`) shows that $[W_{\max}]$ maximizes
  the epoch risk ratio $\epsilon(C) = E(C \mid \alpha = 1) / (1 - \bar{\rho}(C))$ over all
  **nonempty** epoch plans, where $\epsilon([W_{\max}]) = \gamma_{\max} - \theta$. When
  $\gamma_{\max} < \theta$, this value is strictly negative, whereas the empty stationary plan
  (delivering no packages in each epoch) achieves expected total reward $0 > \gamma_{\max} - \theta$.
- **Lean counterexample**:
  `Papers.arxiv_2110_09917.not_optimal_singleton_of_maxR2R_lt_failureCost` in
  [`InfiniteHorizonOptimal.lean`](Papers/arxiv_2110_09917/InfiniteHorizonOptimal.lean), constructed
  on `Fin 1` with $r_0 = 1$, $\rho_0 = 1/2$, and $\theta = 2$ ($\gamma_{\max} = 2/3 < 2$), where
  repeating `[0]` yields $-4/3 < 0$ (and complemented on `Fin 3` by `finThree_idle_ihr_optimal`).
- **Amended formalization**: `Papers.arxiv_2110_09917.solveIHRSPD`,
  `Papers.arxiv_2110_09917.ihrExpectedReward_solveIHRSPD`, and
  `Papers.arxiv_2110_09917.solveIHRSPD_optimal` in
  [`InfiniteHorizonOptimal.lean`](Papers/arxiv_2110_09917/InfiniteHorizonOptimal.lean), selecting
  `singletonEpochPlan (maxR2RPackage P)` when $\gamma_{\max} > \theta$ and `emptyEpochPlan ι` when
  $\gamma_{\max} \le \theta$, and proving global optimality with value
  $\max(0, \gamma_{\max} - \theta)$ across all (possibly non-stationary) infinite-horizon plans.

---

### Proof-Step Note on Lemma 5 (`lem:MIHRSPD_optimal_stationary_policy`, `variants.tex` lines 163–179 and 224–231)

- In Definition 5 (`variants.tex` lines 163–179), $x_d \in S$ is treated as an absorbing failure
  state (`variants.tex` line 230), tacitly setting $p_{x_d, x_d}(\mathbf{a}) = 1$ (formalized as
  `mihrspdKernel_dead` and `mihrspd_historyPMF_dead` in
  [`MarkovIsomorphism.lean`](Papers/arxiv_2110_09917/MarkovIsomorphism.lean)).
- In the proof of Lemma 5 (`variants.tex` lines 224 and 230), the source writes that
  $\mathbf{N}^\tau = 1$ for every stationary policy $\tau$. However, under the stationary policy
  $\mathbf{a} = \mathbf{0}$ (and likewise under any nonempty $\mathbf{a}$ selecting only packages
  with $\rho_i = 1$), the chain stays forever inside $\{x_s, x_{1,\mathbf{a}}\}$ when started at
  $x_s$ and inside $\{x_d\}$ when started at $x_d$, giving two positive recurrent classes
  ($\mathbf{N}^\tau = 2$ rather than $1$). Lemma 5's conclusion remains valid under
  `P.IsStrictlyRisky`: because `A = Finset ι` is finite (discrete), $\mathbf{N}^\tau$ is
  continuous regardless of taking values $1$ and $2$, so `mihrspd_optimal_stationary_policy` derives
  Lemma 5 directly from `compactAction_stationary_optimal_totalReward`.

### Proof-Step Note on Algorithm 1 Runtime Bound (`main.tex` line 64, `variants.tex` lines 73 and 88)

- The abstract (`main.tex` line 64) states $O(K n \log n)$ and `variants.tex` line 73 writes
  $O(n \log n)$ for Algorithm 1 without explicitly counting the $K$ iterations of the outer
  backward loop (`while h ≠ 0`, `variants.tex` line 88). In
  [`TimedAlgorithms.lean`](Papers/arxiv_2110_09917/TimedAlgorithms.lean),
  `solveRSPDTimed_costIsBigO` formalizes the exact unconditional joint bound $O(K + n \log n)$
  while `solveRSPDTimed_fixedK_costIsBigO` recovers $O(n \log n)$ for every fixed $K$.

## Source & Attribution

- **Title**: Planning for Package Deliveries in Risky Environments Over Multiple Epochs
- **Authors / Creators**: Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram
- **Copyright Notice**: Copyright © 2021 Blake Wilson, Jeffrey Hudack, and Shreyas Sundaram
  (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2110.09917](https://arxiv.org/abs/2110.09917)
  (`arXiv:2110.09917v1`, 2021-10-19)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0, the source work is provided as-is
  without warranties of any kind.
- **Adaptation Notice**: This Lean 4 formalization and the accompanying `README.md`
  are an AI-generated adapted work derived from the source preprint, including explicit hypotheses
  and repaired theorem statements documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: Neither the original authors nor arXiv endorse this adapted work.

## Formalization Scope

- **Compiled TeX scope**: Formalizes the complete single-agent RSPD, IHRSPD, and compact-action
  total-reward MDP theory (Problems 1–2, Definitions 1–8, Lemmas 1–7, Corollaries 1–5, Algorithm 1,
  cited external Theorem 1, and `MIHRSPD` continuity/isomorphism) in the compiled LaTeX source
  reachable from `main.tex` prior to `\end{document}` (`0_introduction.tex`,
  `1_package_delivery_formulation.tex`, `2_single_agent_optimal_walks.tex`, `variants.tex`).
  Commented-out and un-`\input`ed multi-agent draft files are excluded.
- **Compact-action Theorem 1 generality**: Formalizes Definitions 3–4 and cited external Theorem 1
  (`variants.tex` lines 143–155, 213–222) in full finite-state, metric action-space `A`, compact
  state-dependent action-set $A(x) \subseteq A$, extended-real upper-semicontinuous reward
  $R(x, a) \in [-\infty, \infty)$, continuous positive-recurrent-class count $\mathbf{N}^\tau$, and
  finite total expected positive reward generality in
  [`CompactActionMdp.lean`](Papers/arxiv_2110_09917/CompactActionMdp.lean),
  [`CompactActionBellman.lean`](Papers/arxiv_2110_09917/CompactActionBellman.lean), and
  [`CompactActionTheorem1.lean`](Papers/arxiv_2110_09917/CompactActionTheorem1.lean), disproving
  both the unguarded denumerable-state claim and literal $h = 1$ indexing when $R(X_0, \cdot) \ne 0$.
- **Model & runtime complexity**: Problem parameters, expected rewards, and thresholds are
  formulated over `noncomputable ℝ`. Alongside the abstract optimality solvers (`solveRSPD`,
  `solveHetRSPD`, `solveIHRSPD`), operation-counted `TimeM ℕ` implementations
  (`Cslib.Algorithms.Lean.TimeM`) formalize the unit-cost operation counts (one tick per element
  map, comparison, stack scan/pop, and outer epoch iteration) and Guéneau–Charguéraud–Pottier
  asymptotic bounds (`Cslib.CostIsBigO`) across all three algorithmic claims:
  - **Algorithm 1 (`solveRSPDTimed`)**: Comparison-counted `mergeSortTimed` (at most
    $n \lceil \log_2 n \rceil$ comparisons), one linear forward prefix-stack pass, and a
    monotonic-stack $K$-epoch backward loop returning a `PrefixSchedule` without copying epoch
    lists, bounded by at most $K + 3n + n \lceil \log_2 n \rceil$ operations
    (`solveRSPDTimed_time_le`), unconditional joint complexity $O(K + n \log n)$ over `RSPDInput`
    (`solveRSPDTimed_costIsBigO`), and fixed-horizon complexity $O(n \log n)$ for every fixed
    $K$ (`solveRSPDTimed_fixedK_costIsBigO`)—accounting for the $K$ loop iterations of
    `variants.tex` line 88 while remaining strictly tighter than the $O(K n \log n)$ bound in the
    abstract (`main.tex` line 64).
  - **Corollary 3 (`solveHetRSPDTimed`)**: Sorts all $n$ packages once with `mergeSortTimed` and
    scans the sorted list once per epoch (`hetBackwardPass`), taking `0` operations when $n = 0$
    and at most $Kn + K + n + n \lceil \log_2 n \rceil$ operations in general
    (`solveHetRSPDTimed_time_le`), with asymptotic complexity $O(Kn + n \log n)$ over
    `HetRSPDInput` (`solveHetRSPDTimed_costIsBigO`).
  - **Corollary 5 / `IHRSPD` (`solveIHRSPDTimed`)**: Single-pass maximum-ratio scan plus
    failure-cost threshold gate taking at most $n + 1$ operations (`solveIHRSPDTimed_time_le`) and
    asymptotic complexity $O(n)$ over `IHRSPDInput` (`solveIHRSPDTimed_costIsBigO`).
- **Axioms**: Verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`
  only), with zero `sorry`s and no custom axioms.
- **Formalization notes**: Discrepancies in `arXiv:2110.09917v1` (Lemma 4 at $\rho_i = 1$, Theorem 1
  on denumerable state spaces and positive summability, literal $h = 1$ Eq. (20) indexing when
  $R(X_0, \cdot) \ne 0$, and Corollary 5 when $\gamma_{\max} < \theta$) are disproved by compiling
  Lean counterexamples in `## Formalization Notes`, alongside a proof-step note on Lemma 5's
  $\mathbf{N}^\tau = 1$ remark.

## Module Structure

| Module | Paper section | Key formalizations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2110_09917.ProblemFormulation`](Papers/arxiv_2110_09917/ProblemFormulation.lean) | Section II (`1_package_delivery_formulation.tex`) | `PackageDeliveryProblem`, `EpochPlan`, `epochExecPMF`, `planExecPMF`, `totalExpectedReward`, `inductiveExpectedReward`, `remainingBellmanValue`, `epochBellmanValue` |
| [`Papers.arxiv_2110_09917.FiniteHorizonOptimal`](Papers/arxiv_2110_09917/FiniteHorizonOptimal.lean) | Section III & Subsection III-A (`2_single_agent_optimal_walks.tex`, `variants.tex`) | `rewardToRiskRatio` (`WithTop ℝ`), `ordering_of_cycles` (Lemma 1), threshold lemmas (Lemmas 2–3, Corollary 1), subset monotonicity (Corollary 2), `solveRSPD` (Algorithm 1), `solveHetRSPD` (Corollary 3) |
| [`Papers.arxiv_2110_09917.TotalRewardMdp`](Papers/arxiv_2110_09917/TotalRewardMdp.lean) | Subsection III-B (`variants.tex` lines 143–157, 211–222) | `historyPMF`, `stageExpectedReward`, `discountedTotalReward`, `totalReward`, `discountedTotalReward_le_optValue`, `exists_detStationary_optimal_totalReward` (uniform finite-action Blackwell optimality) |
| [`Papers.arxiv_2110_09917.InfiniteHorizonFormulation`](Papers/arxiv_2110_09917/InfiniteHorizonFormulation.lean) | Subsection III-B (`variants.tex` lines 104–157, 211–222) | `ihrReachProb`, `ihrExpectedReward`, Lemma 4 counterexample & repair, `countableTotalReward`, countable unichain counterexample, `finite_action_stationary_optimal_totalReward` |
| [`Papers.arxiv_2110_09917.MarkovProjection`](Papers/arxiv_2110_09917/MarkovProjection.lean) | Subsection III-B (`variants.tex` lines 143–145, 213–222) | `closedCommClasses`, `numPosRecurrentClasses` ($\mathbf{N}^P$), trace identity $\operatorname{tr}(P^*) = \mathbf{N}^P$, Schweitzer Cesàro-projection continuity `tendsto_cesaroLimit_of_tendsto_numPosRecurrentClasses` |
| [`Papers.arxiv_2110_09917.CompactActionMdp`](Papers/arxiv_2110_09917/CompactActionMdp.lean) | Subsection III-B (`variants.tex` lines 143–155) | `CompactActionMDP`, `StationaryPolicy`, `AdmissiblePolicy`, `compactTotalRewardFromZero`, `compactTotalReward` (Eq. (20)), literal $h = 1$ counterexample `exists_finite_compact_no_optimal_stationary_from_one` |
| [`Papers.arxiv_2110_09917.CompactActionBellman`](Papers/arxiv_2110_09917/CompactActionBellman.lean) | Subsection III-B (`variants.tex` lines 213–222) | Invariant subspace `SFin`, closed-support compact `availSFin`, discounted optimality operator & fixed point `optValSFin`, `greedyStationaryPolicy`, `discounted_tsum_le_optValSFin` |
| [`Papers.arxiv_2110_09917.CompactActionTheorem1`](Papers/arxiv_2110_09917/CompactActionTheorem1.lean) | Subsection III-B (`variants.tex` lines 213–222) | Cited external Theorem 1 `compactAction_stationary_optimal_totalReward`, literal $h = 1$ corollary `compactAction_stationary_optimal_totalReward_from_one`, discontinuous USC `EReal` witness `exists_compactAction_usc_ereal_witness` |
| [`Papers.arxiv_2110_09917.MarkovIsomorphism`](Papers/arxiv_2110_09917/MarkovIsomorphism.lean) | Subsection III-B (`variants.tex` lines 158–210, 223–239) | `MIHRSPDState`, `mihrspdKernel`, `mihrspdReward`, uniform stage-reward summability, exact total-reward correspondence, Lemma 5 via `compactAction_stationary_optimal_totalReward`, dead absorption, Corollary 4 |
| [`Papers.arxiv_2110_09917.InfiniteHorizonOptimal`](Papers/arxiv_2110_09917/InfiniteHorizonOptimal.lean) | Subsection III-B (`variants.tex` lines 240–289) | `epochRiskRatio` (Definition 8), Lemma 6, `maxR2RPackage` & Lemma 7, Corollary 5 counterexample & threshold-gated solver `solveIHRSPD`, `Fin 3` benchmark checks |
| [`Papers.arxiv_2110_09917.TimedAlgorithms`](Papers/arxiv_2110_09917/TimedAlgorithms.lean) | Subsection III-A (`variants.tex` lines 73–95) | `mergeSortTimed` ($\le n \lceil \log_2 n \rceil$ comparisons), index-based `solveRSPDTimed`, optimality, sublist monotonicity, `solveRSPDTimed_time_le`, $O(K + n \log n)$ & fixed-$K$ $O(n \log n)$ `CostIsBigO` bounds |
| [`Papers.arxiv_2110_09917.AlgorithmComplexity`](Papers/arxiv_2110_09917/AlgorithmComplexity.lean) | Subsections III-A & III-B (`variants.tex` lines 97–102, 284–289) | `solveHetRSPDTimed` (Corollary 3 optimality & $Kn + O(n \log n)$ `CostIsBigO`), `solveIHRSPDTimed` (Corollary 5 linear-scan optimality & $O(n)$ `CostIsBigO`) |

## Verification

```bash
lake build \
  Papers.arxiv_2110_09917.ProblemFormulation \
  Papers.arxiv_2110_09917.FiniteHorizonOptimal \
  Papers.arxiv_2110_09917.TotalRewardMdp \
  Papers.arxiv_2110_09917.InfiniteHorizonFormulation \
  Papers.arxiv_2110_09917.MarkovProjection \
  Papers.arxiv_2110_09917.CompactActionMdp \
  Papers.arxiv_2110_09917.CompactActionBellman \
  Papers.arxiv_2110_09917.CompactActionTheorem1 \
  Papers.arxiv_2110_09917.MarkovIsomorphism \
  Papers.arxiv_2110_09917.InfiniteHorizonOptimal \
  Papers.arxiv_2110_09917.TimedAlgorithms \
  Papers.arxiv_2110_09917.AlgorithmComplexity
lake exe runLinter --no-build
lake exe module-system
for mod in ProblemFormulation FiniteHorizonOptimal TotalRewardMdp InfiniteHorizonFormulation \
  MarkovProjection CompactActionMdp CompactActionBellman CompactActionTheorem1 \
  MarkovIsomorphism InfiniteHorizonOptimal TimedAlgorithms AlgorithmComplexity; do
  lake exe axioms --module "Papers.arxiv_2110_09917.$mod"
done
```

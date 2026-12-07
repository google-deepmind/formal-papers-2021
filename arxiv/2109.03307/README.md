# Safe Dynamic Programming (`arXiv:2109.03307v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafal Wisniewski and Manuela L. Bujorianu, *Safe Dynamic Programming*,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Safe Dynamic Programming*
- **Author(s)**: Rafal Wisniewski, Manuela L. Bujorianu
- **Copyright**: Copyright © 2021 Rafal Wisniewski, Manuela L. Bujorianu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03307 (`arXiv:2109.03307v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0;
  see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this README (including
  [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization
  adapted from the source preprint. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Formalization Scope

All declarations live in `namespace Papers.arxiv_2109_03307` and are proved without `sorry`,
custom axioms, or external theorem axioms (only the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`).

- **Countable vs. finite state and action spaces**: Across `MarkovEvolution.lean`,
  `CountableMarkov.lean`, `MDPFoundations.lean`, `CountableBellman.lean`, `StoppingSafety.lean`,
  `ConstrainedProblem.lean`, `ConstrainedDuality.lean`, `PolicySelection.lean`, and
  `RelativeSafety.lean`, every measure-theoretic and series-based construction and identity that
  holds beyond finite spaces is formalized on arbitrary countable discrete spaces (`[Countable X]`,
  `[Countable U]`): path laws (`chainLaw`, `mdpPathLaw`), stopping times (`firstHitTime`),
  occupation measures and hitting distributions, countable evolution equations
  (`evolution_equation_countable`, `evolution_equation_tsum_pairing`), `tabooKernelPow`,
  `greenKernel`, `mdpGreenKernel`, `stageCostKernel`, countable Proposition 1
  (`prop_relationGreenAndValue_countable` under uniform boundedness and finite expected exit time),
  countable Lemma 3 (`lemma_matrixSafety_countable`, `tendsto_safetyIter_countable_of_bounded` for
  bounded initial iterates), countable Dirichlet generator and uniqueness, countable bounded
  nonnegative slack characterization (`mem_safePolicies_iff_exists_bounded_nonneg_slack_countable`),
  countable constant-multiplier Green representation and bounded-`l` LP weak duality, countable
  local expansion (`safetyFun_local_expansion_countable`), countable `S_π + T_π = 1`, and countable
  repaired Lemma 5 (`lemma_safe_of_isRelativelySafe`). The matrix-operator dynamic programming,
  pure-policy attainment, Hahn–Banach / compact occupation-polytope strong duality, and finite
  `PointedCone.hull` span results require finite state and action spaces (`[Finite X]` /
  `[Fintype X]`, `[Fintype U]`, `[Nonempty U]`), and matching infinite-carrier counterexamples on
  `ℕ`, `Bool × ℕ`, and `Fin 3 × ℕ` are proved in `BellmanCounterexamples.lean`,
  `StoppingCounterexamples.lean`, `ConstrainedDualityCounterexamples.lean`, `PolicySelection.lean`,
  and `RelativeSafety.lean`.
- **Statement discrepancies and sharp repairs**: Five compiled claims in `arXiv:2109.03307v1` fail
  literally under the paper's stated hypotheses (single-policy transience in Lemmas 1–2; multi-state
  uniform Hadamard duality/LP/Bellman in Theorem 1, Corollary 1, and Section IX.A; non-rectangularity
  of $\Pi_p$ in Section IX.B; `"only if"` vs. `"if"` in Lemma 5; and a sign typo in Section XI).
  For each item, the formalization provides both a verified counterexample satisfying all standing
  paper assumptions and a proved sharp theorem covering the valid regime; see
  [Formalization Notes](#formalization-notes).
- **Non-vacuity**: `example_joint_nonvacuity` in `IllustrativeExample.lean` instantiates the
  paper's main theorems (`prop_relationGreenAndValue`, `lemma_rlAlgorithms`,
  `lemma_supremumValueFunction`, `lemma_matrixSafety`, `lemma_safe_of_isRelativelySafe`, and
  `relSafeBellman_spec`) jointly on the 5-state, 2-action Section XI MDP with explicit rational
  parameters.

## Module Overview

| Module | Paper Section(s) | Key Formalized Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2109_03307.lean](Papers/arxiv_2109_03307/) | All | Root module importing and re-exporting all 17 submodules |
| [MatrixNotation.lean](Papers/arxiv_2109_03307/MatrixNotation.lean) | Section II | Multilinear/diagonal/Hadamard operators (`onesVec`, `hadamardProd`, `matrixDiag`, `matrixTensor21`, `tensorContract22`, `tensorContract23`, `diag3_1`) |
| [MarkovEvolution.lean](Papers/arxiv_2109_03307/MarkovEvolution.lean) | Sections III–IV | `chainLaw` via `TauCeti.Probability.markovChainLaw`, `chainPointLaw`, `tabooMatrix`, `greenOp`, `IsTransientOn`, `IsTabooTransientOn`, `occupationMeasure`, `hittingDist`, countable and finite evolution equations (`evolution_equation_countable`, `evolution_equation_tsum_pairing`, `evolution_equation_vec`, `evolution_equation_dotProduct`) |
| [CountableMarkov.lean](Papers/arxiv_2109_03307/CountableMarkov.lean) | Sections III–IV (countable) | Multi-step path shifts, `transitionKernelPow`, `tabooKernelPow`, `greenKernel`, countable generator identities (`greenKernel_eq_one_add_tsum_left`, `greenKernel_eq_one_add_tsum_right`), countable reach-avoid series (`reachAvoid_eq_tsum_greenKernel`, `reachAvoid_eq_add_tsum_taboo`) |
| [MDPFoundations.lean](Papers/arxiv_2109_03307/MDPFoundations.lean) | Section V | `Policy`, `purePolicy`, `policyMatrix`, `pmfEquivStdSimplex`; `inducedTransition`, `mdpTransitionMatrix`, `mdpTransitionLinearMap`; `mdpPathLaw`, Markov and stationarity properties; `mdpTabooMatrix`, `mdpLaplacian`, `mdpGreenOp`, `mdpGreenKernel`, countable row sums |
| [BellmanValue.lean](Papers/arxiv_2109_03307/BellmanValue.lean) | Section VI (part 1) | `rewardProcess`, `stoppedCost`, `stageCostVec`; Proposition 1 (`prop_relationGreenAndValue`); Dirichlet uniqueness (`stoppedCost_eq_of_dirichlet`); `policyValueIter`, `tendsto_policyValueIter` |
| [RectBellman.lean](Papers/arxiv_2109_03307/RectBellman.lean) | Section VI engine | Uniform Lyapunov contraction (`exists_lyapunov_weight_of_forall_pure`, `forall_policy_isTabooTransientOn_iff_forall_pure`) and rectangular Bellman contraction engine (`rectPolicySet`, `rectBellmanOp_spec`) |
| [BellmanOptimality.lean](Papers/arxiv_2109_03307/BellmanOptimality.lean) | Section VI (part 2) | `optimalValue`, `bellmanOp`; repaired Lemmas 1–2 (`lemma_rlAlgorithms`, `lemma_supremumValueFunction`) and `discrepancy_lemma1_lemma2_single_transient_counterexample` |
| [CountableBellman.lean](Papers/arxiv_2109_03307/CountableBellman.lean) | Section VI (countable) | `stageCostKernel`, `summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime`, countable Proposition 1 (`stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt`, `prop_relationGreenAndValue_countable`), countable policy Bellman equation |
| [BellmanCounterexamples.lean](Papers/arxiv_2109_03307/BellmanCounterexamples.lean) | Section VI boundaries | Infinite-state (`ℕ`) and infinite-action (`Bool × ℕ`) Proposition 1 counterexamples (`discrepancy_prop1_infinite_counterexample`) |
| [StoppingSafety.lean](Papers/arxiv_2109_03307/StoppingSafety.lean) | Section VII | `safetyFun`, `forbiddenStepVec`, finite and countable Dirichlet identities (`safetyFun_dirichlet_generator_eq_zero*`, `safetyFun_eq_of_dirichlet*`), finite and countable Lemma 3 (`lemma_matrixSafety`, `lemma_matrixSafety_countable`, `tendsto_safetyIter_countable_of_bounded`), `subsetSafety`, `minSafetyFun_bellman` |
| [StoppingCounterexamples.lean](Papers/arxiv_2109_03307/StoppingCounterexamples.lean) | Sections VI–VII boundaries | Infinite-carrier counterexamples for Lemmas 1–3 and `minSafetyFun` attainment (`discrepancy_lemma1_infinite_counterexample`, `discrepancy_lemma2_infinite_counterexample`, `discrepancy_lemma3_infinite_counterexample`, `discrepancy_minSafetyFun_infinite_counterexample`) |
| [ConstrainedProblem.lean](Papers/arxiv_2109_03307/ConstrainedProblem.lean) | Sections VIII–IX setup | `reachAvoidCost`, equivalence with target `stoppedCost` for absorbing $U_{\mathrm{forb}}$; `safePolicies`, `pureSafePolicies`, `singleStateSafePolicies`, `constrainedOptimalValue`, `pureConstrainedOptimalValue`, `singleStateConstrainedValue` |
| [ConstrainedDuality.lean](Papers/arxiv_2109_03307/ConstrainedDuality.lean) | Sections VIII & IX.A | `hadamardLagrangian`, `hadamardDualFun`, `hadamardDualOpt`, `constDualBellmanOp`, `hadamardDualFun_const_bellman`, `thm_singleState_strongDuality`, `thm_constraintOptimisation_subsingleton`, `thm_scalarPureLP_strongDuality`, countable `hadamardLagrangian_const_eq_tsum_mdpGreenKernel_sub` and `scalarPureLP_le_singleStateConstrainedValue_countable` |
| [ConstrainedDualityCounterexamples.lean](Papers/arxiv_2109_03307/ConstrainedDualityCounterexamples.lean) | Sections VIII & IX.A counterexamples | Multi-state uniform duality gap / Bellman / LP counterexample (`discrepancy_thm1_cor1_lp_hadamard_counterexample`) and infinite-carrier duality / LP counterexamples (`discrepancy_duality_infinite_counterexample`) |
| [PolicySelection.lean](Papers/arxiv_2109_03307/PolicySelection.lean) | Section IX.B | Finite and countable bounded nonnegative slack characterizations (`mem_safePolicies_iff_exists_bounded_nonneg_slack_countable`), `PointedCone.hull` characterization (Lemma 4: `lemma_policySelection_cone`, `lemma_policySelection_pure_cone`), rectangular safe DP (`rectSafeBellman_spec`, `rectPureSafeBellman_spec`, `pureSafeBellmanOp_spec_of_eq_rectPurePolicies`), `discrepancy_policySelection_nonrectangular`, `discrepancy_lemma4_infinite_counterexample` |
| [RelativeSafety.lean](Papers/arxiv_2109_03307/RelativeSafety.lean) | Section X | Finite and countable local expansion (`safetyFun_local_expansion`, `safetyFun_local_expansion_countable`), `targetStepVec`, `IsRelativelySafe`, `relativelySafePolicies_eq_rectPolicySet`, `targetHitFun`, countable `S_π + T_π = 1`, repaired Lemma 5 (`lemma_safe_of_isRelativelySafe`, `isRelativelySafe_iff_mem_safePolicies_of_subsingleton`), `discrepancy_lemma5_only_if_counterexample`, `relSafeBellman_spec`, `discrepancy_relSafeBellman_infinite_counterexample` |
| [IllustrativeExample.lean](Papers/arxiv_2109_03307/IllustrativeExample.lean) | Section XI | 5-state, 2-action reach-avoid MDP (`ExampleState`, `ExampleAction`, `exampleKernel`), $Q(\pi)^3 = 0$, $G(\pi)$, `example_isRelativelySafe_two_iff_linear`, `discrepancy_example_relSafety_sign_typo`, `example_mem_safePolicies_two_thirds_of_u1`, `example_optimal_reachAvoidCost`, `example_bellman_iterates`, `example_joint_nonvacuity` |

## Notational and Typographical Observations

Beyond the five statement discrepancies documented in [Formalization Notes](#formalization-notes), the formalization
accounts for several minor notational and typographical conventions in `SafeDPArxive.tex`
(`arXiv:2109.03307v1`):

- **Conditional bar notation for event conjunction**: Equations (3) (Section III), (6) (Section IV.A),
  and (8) (Section IV.B) write $\mathbb{P}[\dots \mid X_t \in D]$ or
  $\mathbb{P}[X_t = j \mid X_0 = i, X_0, \dots, X_{t-1} \in H]$
  to denote joint event probabilities $\mathbb{P}[\dots \wedge X_t \in D]$ and
  $\mathbb{P}[X_t = j,\, X_0,\dots,X_{t-1} \in H \mid X_0 = i]$, respectively.
- **Tensor contraction index in Eq. (15)**: Section V indexes
  $P_c = (p_{iuj})$ over $\mathcal{X} \times \mathcal{U} \times \mathcal{X}$ while Eq. (15) writes
  $P(\pi) = \mathrm{diag}_1(\pi \otimes_{(2,3)} P_c)$. Contracting the action index $u$ of $\pi$
  against slot 2 of $P_c$ corresponds to `tensorContract22` (`mdpTransitionMatrix_eq_diag3_1_tensorContract22`),
  while `tensorContract23` matches the swapped order $(i, j, u)$ (`mdpTransitionMatrix_eq_diag3_1_tensorContract23`).
- **Minor proof-text slips**: In Proposition 1, "$R_\pi(i) = r_\pi(i)$ for $i \in E$" means
  $i \in H$; in Section VI before Lemma 2, $V : E \to \mathbb{R}$ means $V : H \to \mathbb{R}$
  and the inequality in Lemma 2's proof should be $\Delta(\pi) V^*|_H \le R_\pi$; in Theorem 1,
  the labels on Eqs. (39a) and (39b) are swapped; in Lemma 4's proof, $\mathrm{conv}\{\cdot\}$
  denotes the conic hull `PointedCone.hull`; and in Section XI, the third component of the
  intermediate vector in $V^3$ is printed as $1$ instead of $3 + V^2(a) = 4$ (matching the stated
  equality $[1, 3 + 3 p_{bc}(u_2), 4]^{\mathrm{T}}$, verified by `example_bellman_iterates`).

## Formalization Notes

This note documents mathematical discrepancies identified between the literal compiled text of
Rafal Wisniewski and Manuela L. Bujorianu, *Safe Dynamic Programming* (`arXiv:2109.03307v1`,
`SafeDPArxive.tex`) and the theorems established under standard Lean
axioms in `Papers/arxiv_2109_03307/`, together with verified infinite-carrier boundary examples
showing where finiteness, boundedness, or Green-summability assumptions are essential. Each
discrepancy entry cites the exact compiled location, supplies a verified counterexample on genuine
Markov decision process carriers satisfying all standing paper assumptions, and records the
corresponding repaired theorem proved in Lean.

### 1. Single-Policy vs. All-Policy Transience in Section VI (Lemmas 1 and 2)

- **Compiled source location**: `SafeDPArxive.tex`, Section VI, Lemma 1
  (Eqs. (26)–(27)) and Lemma 2 (Eq. (28)).
- **Discrepancy**: Lemma 1 assumes only that *"there is at least one policy $\pi$ that the premises
  of Proposition 1 are satisfied"* (namely, transience on $H = E^c$ and
  $\rho(u, e) = 0$ on $E$), and Lemma 2 relies on Lemma 1 under the same standing assumptions. When
  another policy fails to be transient on $H$, it can stay in $H$ indefinitely at zero stage cost,
  so $V^*$ need not coincide with the limit of value iteration from $V^0 \ge 0$ or the greatest
  subsolution of $\Delta(\pi) V \le R_\pi$, and Bellman fixed points need not be unique.
- **Counterexample (`discrepancy_lemma1_lemma2_single_transient_counterexample`,
  `BellmanOptimality.lean`)**: On the 2-state, 2-action MDP over `Bool` with $E = \{\mathrm{true}\}$,
  $H = \{\mathrm{false}\}$, nonnegative stage costs $\rho(u, e) = 0$ on $E$, and a transient
  policy $\pi_1 \equiv \mathrm{true}$:
  1. `optimalValue` at $\mathrm{false}$ is $0$ (attained by the non-transient policy staying at
     $\mathrm{false}$ with zero cost);
  2. starting from $V^0 \equiv 2 \ge 0$, every value iterate $(T^n V^0)(\mathrm{false})$ for
     $n \ge 1$ equals $1 \ne 0$;
  3. every constant vector $c \le 1$ is a fixed point of `bellmanOp`;
  4. the supremum over $\{V \mid \forall \pi,\; \Delta(\pi) V \le R_\pi\}$ at $\mathrm{false}$ is
     $1 \ne 0$.
- **Repaired formulation**: `lemma_rlAlgorithms` and `lemma_supremumValueFunction` (and their
  taboo-transient versions `lemma_rlAlgorithms_of_isTabooTransientOn`,
  `lemma_supremumValueFunction_of_isTabooTransientOn` in `BellmanOptimality.lean`) hold when every
  policy (equivalently, every pure stationary policy, by
  `forall_policy_isTabooTransientOn_iff_forall_pure` in `RectBellman.lean`) is transient on $H$.

### 2. Multi-State Uniform Constraints in Section VIII and IX.A (Theorem 1, Corollary 1, and Vector-$\lambda$ LP)

- **Compiled source location**: `SafeDPArxive.tex`, Section VIII, Theorem 1 (Eq. (40)),
  Corollary 1 (Eq. (41)), and Section IX.A (Linear Programming for Pure Policies).
- **Discrepancy**: In Eq. (40), the Hadamard Lagrangian is defined componentwise by
  $L(\pi, \lambda)(i) = V_\pi(i) + \lambda(i)(S_\pi(i) - p)$, so $L(\pi, \lambda)(i)$ depends
  only on the single coordinate $\lambda(i)$ (`hadamardDualFun_eq_const`). Consequently,
  $q^*(i) = \sup_{\lambda \ge 0} \inf_\pi L(\pi, \lambda)(i)$ equals the *single-initial-state*
  constrained optimum $\inf\{V_\pi(i) \mid S_\pi(i) \le p\}$ rather than the uniform optimum
  $V^*(i) = \inf\{V_\pi(i) \mid \forall j \in H,\; S_\pi(j) \le p\}$ whenever $|H| \ge 2$.
  Furthermore, the proof step $\Delta(\pi)(L(\pi, \lambda) + p\lambda) = R_\pi + K_\pi \circ \lambda$
  in Theorem 1's proof implicitly equates $G(\pi)(K_\pi \circ \lambda)$ with $\lambda \circ (G(\pi) K_\pi)$,
  which holds when $\lambda$ is constant across $H$ or $|H| \le 1$, but fails for general vectors
  $\lambda \in \mathbb{R}_{\ge 0}^H$ when $|H| \ge 2$. As a result, when $|H| \ge 2$:
  1. a strict duality gap $q^*(i) < V^*(i)$ can occur under uniform safety;
  2. the vector-$\lambda$ Bellman expression in Eq. (41) can be unbounded above as
     $\lambda$ varies over $\mathbb{R}_{\ge 0}^H$;
  3. the vector-$\lambda$ LP supremum over $\Delta(\pi) l \le R_\pi + K_\pi \circ \lambda$ can
     differ from both $q^*(i)$ and $V^*(i)$.
- **Counterexample (`discrepancy_thm1_cor1_lp_hadamard_counterexample`,
  `ConstrainedDualityCounterexamples.lean`)**: On a 4-state (`Fin 4`), 2-action (`Bool`)
  reach-avoid MDP with disjoint absorbing sets $U_{\mathrm{forb}} = \{2\}$, $E = \{3\}$,
  $H = \{0, 1\}$, nonnegative rewards vanishing on $U_{\mathrm{forb}} \cup E$, all policies
  transient on $H$, and feasible safety threshold $p = 1/2$:
  1. `constrainedOptimalValue` at state $0$ is $5/2$, whereas `hadamardDualOpt` at state $0$ is
     $0 < 5/2$;
  2. for every $V \in \mathbb{R}^H$, the vector-$\lambda$ Bellman objective in
     Eq. (41) at state $0$ is unbounded above over $\lambda \ge 0$ (and strictly
     exceeds $V^*(0) = 5/2$ already at $\lambda = (0, 12)$);
  3. both the stationary-policy and pure-policy vector-$\lambda$ LP suprema of $l(0) - p\lambda(0)$
     equal $5 \ne 5/2$.
- **Repaired formulations (`ConstrainedDuality.lean`)**:
  - `thm_singleState_strongDuality`: exact strong duality $q^*(i) = \inf\{V_\pi(i) \mid S_\pi(i) \le p\}$
    for the single-initial-state safety constraint at any fixed $i \in H$.
  - `thm_constraintOptimisation_subsingleton`: exact uniform strong duality
    `hadamardDualOpt = constrainedOptimalValue` when $|H| \le 1$.
  - `hadamardDualFun_const_bellman`: Bellman fixed-point uniqueness, pure-policy attainment,
    value-iteration convergence, and LP characterization for constant multipliers $\lambda = c \mathbf{1}_H$.
  - `thm_scalarPureLP_strongDuality`: exact strong duality for the scalar-multiplier ($\mu \in \mathbb{R}_{\ge 0}$)
    pure-policy LP formulation matching the single-state constrained value.

### 3. Non-Rectangularity of Global Pure Safe Policies in Section IX.B

- **Compiled source location**: `SafeDPArxive.tex`, Section IX.B, Eqs. (42), (43), and (44).
- **Discrepancy**: Section IX.B applies Lemmas 1 and 2 directly to the globally $p$-safe pure policy
  class $\Pi_p = \{d \in \mathcal{U}^H \mid \forall j \in H,\; S_d(j) \le p\}$. Because a safety
  constraint at state $i$ restricts future action choices at downstream states $j \in H$, $\Pi_p$
  is generally not a Cartesian product $\prod_{i \in H} A_i$ over states. When $\Pi_p$ fails to be
  rectangular, minimizing state-by-state inside `pureSafeBellmanOp` can combine actions from
  incompatible policies in $\Pi_p$, breaking the Bellman equation, value iteration, and the LP
  greatest-subsolution formula for $V^*$.
- **Counterexample (`discrepancy_policySelection_nonrectangular`, `PolicySelection.lean`)**: On a
  4-state (`Fin 4`), 2-action (`Bool`) reach-avoid MDP with disjoint absorbing terminals
  $U_{\mathrm{forb}} = \{2\}$, $E = \{3\}$, $H = \{0, 1\}$, nonnegative costs vanishing on
  $U_{\mathrm{forb}} \cup E$, all policies transient on $H$, nonempty $\Pi_p$ at $p = 1/2$:
  1. `pureConstrainedOptimalValue` on $H$ equals $(5, 0)$ (and equals `constrainedOptimalValue` at
     state $0$);
  2. applying `pureSafeBellmanOp` to `pureConstrainedOptimalValue` at state $0$ yields $0 \ne 5$;
  3. value iteration `(pureSafeBellmanOp)^[n] 0` stays identically $0$ for all $n \in \mathbb{N}$;
  4. the LP supremum over $\{V \mid \forall d \in \Pi_p,\; \Delta(d) V \le R_d\}$ at state $0$ is
     $0 \ne 5$.
- **Repaired formulations (`PolicySelection.lean`)**: `rectPureSafeBellman_spec`,
  `rectSafeBellman_spec`, and `pureSafeBellmanOp_spec_of_eq_rectPurePolicies` establish the Bellman
  fixed-point equation, attainment, value-iteration convergence, and LP greatest-subsolution
  characterization whenever the admissible policy set is rectangular.

### 4. Direction of Implication in Section X (Lemma 5)

- **Compiled source location**: `SafeDPArxive.tex`, Section X, Lemma 5 (lines 974–976 and proof on
  lines 980–1000).
- **Discrepancy**: The statement of Lemma 5 reads *"A Markov chain is $p$-safe only if it is
  $q$-relatively safe with $q = \frac{p}{1-p}$"*, whereas its proof argues the converse (*"if"*):
  $K_\pi \le q L_\pi \implies S_\pi \le q T_\pi \iff S_\pi \le p \mathbf{1}_H$. On multi-state taboo
  sets $|H| \ge 2$, global $p$-safety does not imply $q$-relative safety because a state $i \in H$
  can have $L_\pi(i) = 0$ and $K_\pi(i) > 0$ (hence fail $K_\pi(i) \le q L_\pi(i)$ for every
  $q \ge 0$) while still satisfying $S_\pi \le p \mathbf{1}_H$ via safe transitions from other
  states.
- **Counterexample (`discrepancy_lemma5_only_if_counterexample`, `RelativeSafety.lean`)**: On a
  4-state (`Fin 4`), 1-action Markov chain with $U_{\mathrm{forb}} = \{2\}$, $E = \{3\}$,
  $H = \{0, 1\}$, $0 \to 3$ with probability $1$, and $1 \to \frac{3}{4}\delta_0 + \frac{1}{4}\delta_2$:
  the chain is transient on $H$ and $(1/2)$-safe ($S_\pi = (0, 1/4) \le 1/2$), yet
  $K_\pi(1) = 1/4 > 0 = q L_\pi(1)$ for $q = (1/2)/(1 - 1/2) = 1$ and for all $q \ge 0$.
- **Repaired formulations (`RelativeSafety.lean`)**: `lemma_safe_of_isRelativelySafe` (and
  `mem_safePolicies_of_isRelativelySafe_div`, `mem_safePolicies_div_of_isRelativelySafe`) prove the
  repaired `"if"` implication for $p < 1$; `isRelativelySafe_iff_mem_safePolicies_of_subsingleton`
  establishes both directions when $|H| \le 1$.

### 5. Sign Typo in the Section XI $q$-Relative Safety Inequality

- **Compiled source location**: `SafeDPArxive.tex`, Section XI (Illustrative Example).
- **Discrepancy**: Substituting $\pi_{a u_2} = 1 - \pi_{a u_1}$ and $p_{ad}(u) = 1 - p_{ae}(u)$
  into the expanded $2$-relative safety inequality
  $p_{ad}(u_1) \pi_{a u_1} + p_{ad}(u_2) \pi_{a u_2} \le 2(p_{ae}(u_1)\pi_{a u_1} + p_{ae}(u_2)\pi_{a u_2})$
  on line 1045 yields
  $$(p_{ae}(u_1) - p_{ae}(u_2))\,\pi_{a u_1} \ge \frac{1}{3} - p_{ae}(u_2)$$
  (`example_isRelativelySafe_two_iff_linear` in `IllustrativeExample.lean`), whereas line 1049
  prints $(p_{ae}(u_1) + p_{ae}(u_2))\,\pi_{a u_1} \ge p_{ae}(u_2) + \frac{1}{3}$.
- **Counterexample (`discrepancy_example_relSafety_sign_typo`, `IllustrativeExample.lean`)**: Taking
  valid Section XI parameters $p_{ae}(u_1) = p_{ae}(u_2) = 1/2 \ge 1/3$ and
  $p_{bc}(u_1) = 3/4 > 1/4 = p_{bc}(u_2)$ with the pure policy choosing $u_2$ at state $a$
  ($\pi_{a u_1} = 0$), the chain is $2$-relatively safe ($p_{ad}(\pi) = 1/2 \le 1 = 2 p_{ae}(\pi)$),
  yet $(p_{ae}(u_1) + p_{ae}(u_2))\,\pi_{a u_1} = 0 < 5/6 = p_{ae}(u_2) + 1/3$.
- **Repaired formulation (`IllustrativeExample.lean`)**: `example_isRelativelySafe_two_iff_linear`
  gives the exact equivalence for $q = 2$, and `example_isRelativelySafe_two_of_u1` confirms that
  $\pi_{a u_1} = 1$ with $p_{ae}(u_1) \ge 1/3$ remains sufficient for $2$-relative safety and
  $(2/3)$-safety (`example_mem_safePolicies_two_thirds_of_u1`).

### Formalization Notes on Countable Generalizations and Finite-Space Boundaries

`SafeDPArxive.tex` declares countable state and action spaces $\mathcal{X}$ and $\mathcal{U}$ in
Sections III and V (allowing possibly infinite-dimensional policy matrices in Eq. (12)), while
subsequent matrix, duality, and conic arguments implicitly rely on finite-dimensional hypotheses.
The formalization generalizes all measure-theoretic, series, Dirichlet, safety-partition, and
weak-duality results that remain valid on arbitrary countable spaces (`[Countable X] [Countable U]`)
and pairs every retained `[Finite X]` / `[Finite U]` or boundedness / Green-summability hypothesis
with verified infinite-carrier counterexamples:

- **Proposition 1 (`discrepancy_prop1_infinite_counterexample`, `BellmanCounterexamples.lean`)**:
  On `X = ℕ, U = Unit`, transience alone permits infinite expected exit time (non-summable Green
  kernel), where bounded nonnegative costs give infinite Bochner expectation (`lintegral = ⊤`,
  non-integrable stopped sum, divergent Green series) and bounded alternating costs yield an
  integrable stopped sum with divergent unconditional Green series `stoppedCost ≠ ∑' j, G(1, j) R(j)`.
  On `X = Bool, U = ℕ` with 1-step absorption, unbounded nonnegative stage costs `ρ₃(u, false) = 2^{u+1}`
  break `stageCostKernel` summability and integrability. Conversely,
  `prop_relationGreenAndValue_countable` (`CountableBellman.lean`) holds on `[Countable X] [Countable U]`
  under uniform boundedness of `ρ` and finite expected exit time.
- **Lemmas 1–3 and minimal safety DP (`StoppingCounterexamples.lean`)**:
  - `discrepancy_lemma1_infinite_counterexample` (`X = Bool, U = ℕ`): with 1-step absorption and
    bounded nonnegative costs, `optimalValue = 0` is unattained by any stationary policy.
  - `discrepancy_lemma2_infinite_counterexample` (`X = ℕ, U = Unit`): with transience, summable
    Green kernels, and bounded costs, the countable Bellman equation admits infinitely many
    unbounded fixed points `V_C(j) = 2 + C 2^{j-1}` (`C > 0`) above `optimalValue = 2`, breaking
    Lemma 1 uniqueness and Lemma 2's unbounded LP bound.
  - `discrepancy_lemma3_infinite_counterexample` (`X = ℕ, U = Unit`): with transience and summable
    Green kernels, iterating `safetyStepCountable` from the unbounded vector `S₀(j) = 4^{j-2}`
    diverges (`≥ 2^m → +∞`), showing boundedness of `S₀` in
    `tendsto_safetyIter_countable_of_bounded` (`StoppingSafety.lean`) is indispensable.
  - `discrepancy_minSafetyFun_infinite_counterexample` (`X = Fin 3, U = ℕ`): with 1-step
    absorption, `minSafetyFun(0) = 0` is unattained.
- **Duality, Bellman uniqueness, and scalar LP (`discrepancy_duality_infinite_counterexample`,
  `ConstrainedDualityCounterexamples.lean`)**:
  On `X = Fin 3, U = ℕ` (`Subsingleton ↥H`), `hadamardDualOpt = 0 < 1 = singleStateConstrainedValue`
  at `p = 1/2` and `singleStateConstrainedValue = 0` at `p = 1` is unattained. On `X = ℕ, U = Unit`,
  bounded costs and summable Green kernels retain bounded-`l` LP weak duality
  (`scalarPureLP_le_singleStateConstrainedValue_countable` in `ConstrainedDuality.lean`), whereas
  unbounded `l_C(j) = 2 + C 2^{j-1}` (`C > 0`, `μ = 0`) satisfies both the countable LP inequality
  and the `c = 0` countable Bellman equation strictly above `singleStateConstrainedValue = 2`.
- **Policy selection (`discrepancy_lemma4_infinite_counterexample`, `PolicySelection.lean`)**:
  On `X = ℕ, U = Unit`, an unbounded nonnegative slack `x(j) = (1/4)(2^{j-2} - 1)` solves the
  countable slack equation for an unsafe policy (`p = 1/4 < 1/2 = S_π(2)`), showing boundedness in
  `mem_safePolicies_iff_exists_bounded_nonneg_slack_countable` is essential; for `p = 1`, the
  margin `M ≡ 1/4` does not lie in the finite algebraic conic hull `PointedCone.hull ℝ (Set.range basisVec)`;
  and on `X = Fin 3, U = ℕ` (`p = 1/2`), `pureSafePolicies = Set.univ` is rectangular and `V^* = 0`
  is unattained.
- **Relative-safe DP (`discrepancy_relSafeBellman_infinite_counterexample`,
  `RelativeSafety.lean`)**:
  While local expansion, `S_π + T_π = 1`, and repaired Lemma 5 hold on arbitrary countable
  `[Countable X] [Countable U]`, `relSafeOptimalValue = 0` can be unattained on `X = Fin 3, U = ℕ`,
  and unbounded `V_C(j) = 2 + C 2^{j-1}` (`C > 0`) solves both the countable relative-safe Bellman
  equation and LP inequality strictly above `relSafeOptimalValue = 2` on `X = ℕ, U = Unit`.

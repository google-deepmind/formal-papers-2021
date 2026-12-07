# Scaling Power Management in Cloud Data Centers: A Multi-Level Continuous-Time MDP Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2108.01292v2` (`ArXiv_TSC_submission.tex`), inside
`namespace Papers.arxiv_2108_01292`.

## Formalization Notes

All three numbered lemmas (`Lemma 1`, `Lemma 2`, `Lemma 3`) of Behzad Chitsaz, Ahmad Khonsari,
Masoumeh Moradian, Aresh Dadlani, and Mohammad Sadegh Talebi, *"Scaling Power Management in Cloud
Data Centers: A Multi-Level Continuous-Time MDP Approach"* (`arXiv:2108.01292v2`, compiled from
`ArXiv_TSC_submission.tex`) hold as stated. During formalization on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers, five minor algebraic or boundary-indexing discrepancies in intermediate
proof steps and auxiliary display equations of `ArXiv_TSC_submission.tex` were identified,
accompanied by compiling counterexamples and adjusted formulations inside
`namespace Papers.arxiv_2108_01292`.

### 1. Boundary Collision in Intermediate Action-Count Sums of Lemma 1 (`ArXiv_TSC_submission.tex:282-283`)

- **Source location**: Proof of Lemma 1 (``), `ArXiv_TSC_submission.tex`,
  lines 282–283 (`arXiv:2108.01292v2`).
- **Observation**: Under the bulk-setup action space
  $\mathcal{A}_s = \{-i^+, \ldots, 0\} \cup \{C - b - i^+\}$ (`ArXiv_TSC_submission.tex:180`),
  whenever $b = C - i^+$ (zero `Off` servers), the bulk-setup action $C - b - i^+ = 0$ coincides
  with $0 \in \{-i^+, \ldots, 0\}$. Thus $|\mathcal{A}_s| = 1$ (rather than $2$) at the $Q + 1$
  states $(C, i) \in \mathcal{S}_-$, and $|\mathcal{A}_s| = i + 1$ (rather than $i + 2$) at the
  $C$ states $(C - i, i) \in \mathcal{S}_+$. Consequently,
  $\sum_{s \in \mathcal{S}_-} |\mathcal{A}_s| = (Q + 1)(2C + 1) = 2(Q + 1)(C + 1) - (Q + 1)$ and
  $\sum_{s \in \mathcal{S}_+} |\mathcal{A}_s| = C(C + 1)(C/6 + 4/3) - C$.
- **Lean counterexamples and repairs** (`Papers/arxiv_2108_01292/BasicCTMDP.lean`):
  `sum_card_basicActionSet_neg_ne_paper_at_two_one` and
  `sum_card_basicActionSet_pos_ne_paper_at_two_one` verify the strict inequality at $(C, Q) = (2, 1)$;
  `sum_card_basicActionSet_neg` and `six_mul_sum_card_basicActionSet_pos` establish the exact
  identities for all $(C, Q)$; and `basicBellmanSweepOps_le_poly` and `basicBellmanSweepOps_isBigO`
  confirm that the proof's polynomial upper bound and Lemma 1's $O(C^2(Q + C^2)(Q + C))$ conclusion
  remain valid without modification.

### 2. Outer Minus Sign in the Busy-Level Width Formula `\eqref{eq5}` (`ArXiv_TSC_submission.tex:427`)

- **Source location**: Section 4.2 (``), equation `\eqref{eq5}`,
  `ArXiv_TSC_submission.tex`, line 427, compared with lines 420 and 812 (`arXiv:2108.01292v1`).
- **Observation**: Equation `\eqref{eq5}` writes
  $K_{\mathrm{B}} = -\lceil (F^{-1}(\epsilon/2; \rho) - F^{-1}(1 - \epsilon/2; \rho)) / L \rceil$,
  which by $-\lceil -x \rceil = \lfloor x \rfloor$ equals
  $\lfloor (F^{-1}(1 - \epsilon/2; \rho) - F^{-1}(\epsilon/2; \rho)) / L \rfloor$ rather than
  rounding non-integer positive quotients upward. Whenever the $(1 - \epsilon)$-confidence-interval
  width is strictly smaller than $L$—including the validation regime $C = L = 100$, $\lambda = 30$,
  $\mu = 1$ ($\rho = 30$), $\epsilon = 0.01$ of Section 6 (`ArXiv_TSC_submission.tex:812`, where the
  text states $K_{\mathrm{B}} = 1$)—the verbatim expression evaluates to $K_{\mathrm{B}} = 0$,
  which would collapse $U_1 = \cdots = U_{L-1}$ (`ArXiv_TSC_submission.tex:420`).
- **Lean counterexample and repair** (`Papers/arxiv_2108_01292/LevelProbabilities.lean`):
  `busyLevelSizePaper_eq_floor` proves the floor identity, `busyLevelSizePaper_thirty_counterexample`
  proves on the canonical `Mathlib` Poisson measure `Po(ℝ, 30)` that
  `busyLevelSizePaper 30 (1 / 100) 100 = 0` whereas `busyLevelSizeCeil 30 (1 / 100) 100 = 1`, and
  Section 5 is parameterized over any valid partition `IsValidBusyPartition C L U` (instantiated via
  `isValidBusyPartition_busyEndpoint` for $K_{\mathrm{B}} \ge 1$).

### 3. I/W Block Shift and Waiting-Level Action Guard (`ArXiv_TSC_submission.tex:448, 468`)

- **Source location**: Section 4.2 (``), `ArXiv_TSC_submission.tex`, lines 448 and
  468, compared with Section 5 (`ArXiv_TSC_submission.tex:551, 574-596, 779`, `arXiv:2108.01292v1`).
- **Observation**:
  1. Line 448 writes the $I$-th I/W block as $\{I K_{\mathrm{I}} + 1, \ldots, (I + 1)K_{\mathrm{I}}\}$
     (which places $i = 0$ inside waiting level $I = -1$), whereas the meta-state birth-death
     derivation (`ArXiv_TSC_submission.tex:551, 574-596`) and Figures 2–3 use
     $\{I K_{\mathrm{I}}, \ldots, (I + 1)K_{\mathrm{I}} - 1\}$ so that $i \ge 0 \iff I \ge 0$ and
     $i < 0 \iff I < 0$.
  2. Line 468 writes $\mathcal{A}_S^{\mathrm{ml}} = \{-I, \ldots, 0\} \cup
     \{(C - U_B - I^+ K_{\mathrm{I}})/K_{\mathrm{I}}\}$ without the positive-part superscript on
     $-I$. For every waiting level $I \le -1$, the integer interval $\{-I, \ldots, 0\}$ is empty,
     leaving a single action rather than the two actions ($0$ and $(C - U_B)/K_{\mathrm{I}}$) used
     in the proof of Lemma 3 (`ArXiv_TSC_submission.tex:779`) and analogous to
     $\{-i^+, \ldots, 0\}$ in $M$ (`ArXiv_TSC_submission.tex:180`).
- **Lean counterexamples and repairs** (`Papers/arxiv_2108_01292/LevelProbabilities.lean`,
  `Papers/arxiv_2108_01292/MultiLevelComplexity.lean`):
  `zero_mem_iwLevelSetShifted_neg_one_and_iwLevelSet_neg` contrasts `iwLevelSetShifted` with
  `iwLevelSet` at $I = -1$; `card_mlActionSetPaper_of_neg` and
  `card_mlActionSetPaper_busyEndpoint_ne_two` verify on $(C, Q, L, K_{\mathrm{I}}) = (100, 100, 20, 5)$
  at $S = (0, -1)$ that `mlActionSetPaper` has cardinality $1$ while `mlActionSet` (using $-I^+$)
  has cardinality $2$ (`card_mlActionSet_eq_two_of_neg`), and Lemma 3 is proved for `mlActionSet`
  under both ceiling (`mlStateSpace`) and floor (`mlStateSpaceFloor`) negative-level indexing.

### 4. Intermediate Upper-Boundary Display in the Proof of Lemma 2 (`ArXiv_TSC_submission.tex:583-586`)

- **Source location**: Proof of Lemma 2 (``), `ArXiv_TSC_submission.tex`,
  lines 583–586 (`arXiv:2108.01292v2`).
- **Observation**: While the statement of Lemma 2 (`ArXiv_TSC_submission.tex:538-547`) accurately
  gives $\overline{u}(S, A) = \eta(S, A)^{K_{\mathrm{I}} - 1} \underline{u}(S, A)$ for
  $\eta(S, A) \neq 1$ and $\overline{u}(S, A) = K_{\mathrm{I}}^{-1}$ for $\eta(S, A) = 1$, the
  intermediate display at the end of the proof writes
  $P((I + 1)K_{\mathrm{I}} - 1 \mid S, A) = P(I K_{\mathrm{I}} \mid S, A) K_{\mathrm{I}}$ (when
  $\eta = 1$) and $P(I K_{\mathrm{I}} \mid S, A) \frac{1 - \eta^{K_{\mathrm{I}}}}{1 - \eta}$ (when
  $\eta \neq 1$), multiplying by the normalization sum $\sum_{k=0}^{K_{\mathrm{I}}-1} \eta^k$
  (yielding $1$) instead of $\eta^{K_{\mathrm{I}} - 1}$.
- **Lean counterexample and repair** (`Papers/arxiv_2108_01292/LevelProbabilities.lean`):
  `iwLowerBoundaryProb_mul_normFactor_ne_iwUpperBoundaryProb` exhibits the discrepancy on the
  benchmark data center $(C, Q, L, K_{\mathrm{I}}, \lambda, \mu, \rho) = (100, 100, 20, 5, 30, 1, 30)$
  at $S = (0, 0) \in \mathcal{S}^{\mathrm{ml}}$ and feasible action
  $A = 20 \in \mathcal{A}_S^{\mathrm{ml}}$ across both $\eta = 1$ ($\gamma_1 = (30 - N_0)/100 > 0$)
  and $\eta \neq 1$ ($\gamma_2 = 2 > 0$), while
  `eq_iwLowerBoundaryProb_and_iwUpperBoundaryProb_of_balance` and
  `iwUpperBoundaryProb_eq_pow_mul_iwLowerBoundaryProb` prove Lemma 2's stated boundary formulas from
  global balance of the finite meta-state birth-death chain.

### 5. Piecewise Guard Conditions in Fixed-Threshold Benchmark Policies (`ArXiv_TSC_submission.tex:819-828`)

- **Source location**: Section 6 (``), equation `\eqref{31}` and line 828,
  `ArXiv_TSC_submission.tex`, lines 819–828 (`arXiv:2108.01292v2`).
- **Observation**:
  1. At $k = 1$ (the threshold chosen on line 828), the three guards $b + i^+ \le C_{\mathrm{s}}$,
     $(b + i > C_{\mathrm{s}} \wedge i > -k)$, and $(b > C_{\mathrm{s}} \wedge i \le -k)$ of
     `\eqref{31}` are exhaustive (`bulkCases_exhaustive_one`), whereas for general $k \ge 2$ they
     omit waiting states with $-k < i < 0$ and $C_{\mathrm{s}} < b \le C_{\mathrm{s}} - i$ (where
     $b + i^+ = b > C_{\mathrm{s}}$ yet $b + i \le C_{\mathrm{s}}$).
  2. Line 828 writes $\pi_{\mathrm{stag}}(b, i) = |i|$ when $b + i > C_{\mathrm{s}}$ and $i \ge 0$
     (idle servers) rather than on waiting states ($i < 0$); for $(b, i) \in \mathcal{S}$ with
     $i > 0$ and $b + i = C$, action $|i| = i > 0 = C - b - i^+$ lies outside the feasible action
     set $\mathcal{A}_{(b, i)}$.
- **Lean counterexamples and repairs** (`Papers/arxiv_2108_01292/MultiLevelComplexity.lean`):
  `not_bulkCases_exhaustive_counterexample` proves the $k \ge 2$ guard gap at
  $(C, Q, C_{\mathrm{s}}, k, s) = (100, 100, 35, 2, (36, -1))$;
  `stagPaper_infeasible_counterexample` proves infeasibility of $|i|$ at
  $(C, Q, C_{\mathrm{s}}, s) = (100, 100, 35, (90, 10))$; `bulkSetupPolicy` agrees with all three
  branches of `\eqref{31}` at $k = 1$ (`bulkSetupPolicy_of_case1`, `bulkSetupPolicy_of_case2_one`,
  `bulkSetupPolicy_of_case3`) and satisfies `bulkSetupPolicy_mem_basicFullActionSet` for all $k$;
  and `staggeredThresholdPolicy` maintains the static-on floor $C_{\mathrm{s}}$ while satisfying
  `staggeredThresholdPolicy_mem_basicFullActionSet` and `staggeredThresholdPolicy_of_neg`.

## Source & Attribution

- **Title**: *Scaling Power Management in Cloud Data Centers: A Multi-Level Continuous-Time MDP Approach*
- **Author(s)**: Behzad Chitsaz, Ahmad Khonsari, Masoumeh Moradian, Aresh Dadlani, Mohammad Sadegh Talebi
- **Copyright**: Copyright © 2023 Behzad Chitsaz, Ahmad Khonsari, Masoumeh Moradian, Aresh Dadlani, Mohammad Sadegh Talebi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.01292 (`arXiv:2108.01292v2`); DOI: https://doi.org/10.1109/TSC.2024.3354202; IEEE Transactions on Services Computing, Vol. 17, No. 4 (2024), pp. 1753-1765
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled mathematical definition, construction, intermediate algebraic/probabilistic identity,
and numbered lemma in `ArXiv_TSC_submission.tex` (`arXiv:2108.01292v2`) is formalized and verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
megatheorems and no unproved conjecture hypotheses:

- **Section 2 (``, Figure 1)**: four-state single-server power automaton (`Off`,
  `Setup`, `Idle`, `Busy`) and event transition dynamics (`ServerPowerState`, `ServerEvent`,
  `serverNextState`).
- **Section 3 (``, Lemma 1 ``)**: basic CTMDP
  $M = (\mathcal{S}, \mathcal{A}, q, r)$, state-space invariance under positive-rate transitions,
  exact output-rate conservation $\sum_{s' \in \mathcal{S}} q(s' \mid s, a) = \Psi(s, a)$,
  Puterman uniformization into a row-stochastic discrete-time MDP, tabular Bellman value-iteration
  sweep count $|\mathcal{S}| \sum_{s \in \mathcal{S}} |\mathcal{A}_s|$, exact partition counts on
  $\mathcal{S}_-$ and $\mathcal{S}_+$, and asymptotic per-step value-iteration complexity
  $O(C^2(Q + C^2)(Q + C))$ (`basicBellmanSweepOps_isBigO`), specializing to $O(C^5)$ for moderate
  queue capacity $Q = O(C)$ (`basicBellmanSweepOps_isBigO_pow_five`).
- **Section 4 (``, ``)**: zero-setup-delay $M/M/\infty$ steady-state
  $\mathrm{Poisson}(\lambda/\mu)$ invariance via `ProbabilityTheory.mmInfKernel` and
  `ProbabilityTheory.poissonMeasure`, staggered-action feasibility under Assumptions 1–2, Poisson
  CDF and quantile confidence-interval busy-level partitions (`poissonCdf`, `poissonQuantile`,
  `busyEndpoint`, `IsValidBusyPartition`), and multi-level state and action spaces
  $\mathcal{S}^{\mathrm{ml}}$ and $\mathcal{A}^{\mathrm{ml}}$.
- **Section 5 (``, ``, ``, ``,
  Lemma 2 ``, Lemma 3 ``)**:
  busy-level boundary probabilities $\underline{p}(B), \overline{p}(B)$ and conditional expectations
  $N_B, N_B^-$; conditional Poisson rate aggregation and global-balance uniqueness of the finite
  reflecting meta-state birth-death chain deriving $\underline{u}(S, A)$ and $\overline{u}(S, A)$
  (`eq_iwLowerBoundaryProb_and_iwUpperBoundaryProb_of_balance`); conditional expected I/W value
  $\overline{I}(S, A)$ (`iwMeanValue_eq_lowerBoundaryProb_mul_sum`); all seven directional level
  transition rates $h_{*,*}$, aggregated kernel $q^{\mathrm{ml}}$, strict output-rate positivity
  $\Psi^{\mathrm{ml}}(S, A) > 0$ (`mlOutRate_pos`), reward $r^{\mathrm{ml}}$, uniformization of
  $M^{\mathrm{ml}}$, and per-step value-iteration complexity
  $O(L^2(Q/K_{\mathrm{I}} + L^2)(Q/K_{\mathrm{I}} + L))$ (`mlBellmanSweepOps_isBigO`,
  `mlBellmanSweepOps_isBigO_atTop`).
- **Section 6 (``)**: analytical validation at unit level sizes
  $K_{\mathrm{B}} = K_{\mathrm{I}} = 1$ recovering the exact output rates and rewards of $M$ across
  all states and actions (`mlOutRate_unit_eq_basicOutRate`, `mlReward_unit_eq_basicReward`) and the
  exact transition rates of $M$ on interior state-action pairs (`mlRate_unit_eq_basicRate`),
  uniform state-aggregation transition rate (`uniformAggRate`), fixed-threshold benchmark policies
  $\pi_{\mathrm{bulk}}$ and $\pi_{\mathrm{stag}}$ (`bulkSetupPolicy`, `staggeredThresholdPolicy`),
  and joint non-vacuity on the benchmark data-center parameters (`benchmarkDataCenter_joint_nonvacuity`).
  Empirical linear-programming simulation curves plotted in Figures 5–7 are numerical evaluations
  rather than mathematical theorems and lie outside deductive formalization scope.

## Module Map

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2108_01292/Defs.lean` | Single-server automaton, basic CTMDP $M$, Poisson CDF/quantile wrappers, and multi-level partition/state/action definitions |
| `Papers/arxiv_2108_01292/BasicCTMDP.lean` | Rate conservation, uniformized discrete-time MDP, Bellman sweep counts, and Lemma 1 (`basicBellmanSweepOps_isBigO`) |
| `Papers/arxiv_2108_01292/LevelProbabilities.lean` | $M/M/\infty$ Poisson invariance bridge, busy-level boundary probabilities, meta-state birth-death chain, Lemma 2, and $\overline{I}(S, A)$ |
| `Papers/arxiv_2108_01292/MultiLevelRates.lean` | Directional transition rates $h_{*,*}$, $q^{\mathrm{ml}}$, $\Psi^{\mathrm{ml}} > 0$, $r^{\mathrm{ml}}$, unit-level $K_{\mathrm{B}} = K_{\mathrm{I}} = 1$ recovery, uniform aggregation, and joint non-vacuity |
| `Papers/arxiv_2108_01292/MultiLevelComplexity.lean` | Multi-level state/action counts, Lemma 3 (`mlBellmanSweepOps_isBigO`, `mlBellmanSweepOps_isBigO_atTop`), scaling ratios, and benchmark policies $\pi_{\mathrm{bulk}}, \pi_{\mathrm{stag}}$ |
| `Papers/arxiv_2108_01292.lean` | Top-level umbrella re-exporting all five modules |
| `## Formalization Notes` | Formalization notes and minor statement discrepancies in `arXiv:2108.01292v2` with Lean counterexamples and repairs |

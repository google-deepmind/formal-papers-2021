# A Recursive Algorithm for Solving Simple Stochastic Games (`arXiv:2110.01030v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Xavier Badin de Montjoye, *A Recursive Algorithm for Solving
Simple Stochastic Games* (`arXiv:2110.01030v1`). Every compiled definition, lemma, proposition,
theorem, corollary, and algorithm in `main.tex` (`arXiv:2110.01030v1`) is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for
arbitrary finite Simple Stochastic Games (without requiring any stopping assumption), including a
concrete counterexample and sharp repair for Theorem 1 (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *A Recursive Algorithm for Solving Simple Stochastic Games*
- **Author(s)**: Xavier Badin de Montjoye
- **Copyright**: Copyright © 2021 Xavier Badin de Montjoye
- **Source**: https://arxiv.org/abs/2110.01030v1 (`arXiv:2110.01030v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture and Upstream Reuse

All declarations live in `namespace Papers.arxiv_2110_01030` and are exported through the root
module `Papers/arxiv_2110_01030.lean`:

- **`Papers/arxiv_2110_01030/Defs.lean`**: finite SSGs (`SSG`), binary and degree-`d` SSGs
  (`IsBinary`, `HasDegreeLe`), positional MAX/MIN strategies (`MaxStrategy`, `MinStrategy`),
  induced Markov chains built directly on upstream `Cslib.Probability.MarkovChain`, sink-reaching
  probabilities via `CslibFrontier.Probability.MarkovChain.HittingTime` (`firstHit`,
  `sum_firstHit_add_survival`, `tsum_firstHit_le_one`), value vectors (`strategyValue`), optimal
  strategies, and fixed-vertex subgames (`fixVertices`).
- **`Papers/arxiv_2110_01030/Foundations.lean`**: unconditional finite-SSG Bellman optimality
  theory (handling arbitrary non-stopping games via monotone value iteration), best-response MIN
  strategies, local optimality (Proposition 2), switches and strict value improvement
  (Proposition 3), optimal switch-set characterization (Corollary 1), and subgame
  invariance.
- **`Papers/arxiv_2110_01030/LinearProgram.lean`**: 1-player linear-programming feasibility and
  optimality characterization of `v_σ` via the computable positive-reachability attractor
  `posReachSet`.
- **`Papers/arxiv_2110_01030/SwitchTheory.lean`**: switch-set monotonicity on binary SSGs
  (Lemma 1, Proposition 4, Lemma 2), super-switches (`IsSuperSwitch`), strict
  monotonicity of super-switches (Lemma 3), the sharp repaired counting theorem
  (`exists_superSwitches_of_switchSet_subset`), and its `T = V_MAX` specialization
  (`tripathi_valkanova_kumar_switches`).
- **`Papers/arxiv_2110_01030/Counterexample.lean`**: concrete 6-vertex stopping binary SSG
  (`tripathiCounterexampleGame`) and disproof `tripathi_super_switch_counterexample` establishing
  the necessity of `S_σ ⊆ T` in Theorem 1.
- **`Papers/arxiv_2110_01030/RecursivePair.lean`**: Algorithm 1 (`recursivePair`), execution trace
  analysis (`RecursivePairTrace`, Lemma 4), exact degree-`d` evaluation/call bounds
  `√2 · (⌊(d + 1)² / 2⌋ - 1)^(n / 2)` and `2 · (⌊(d + 1)² / 2⌋ - 1)^(n / 2)`, binary
  specialization `√2 · (√3)^n`, and `Asymptotics.IsBigO` time complexity (Proposition 5).
- **`Papers/arxiv_2110_01030/DecreasingFixedSet.lean`**: Algorithm 2 (`decreasingFixedSet`) for
  binary SSGs, trace analysis (`DecreasingFixedSetTrace`), Propositions 6 and
  7, exact recurrence `C(n, k) = F_{n+2} · C(0, k)` using `Nat.fib` and
  `Mathlib.NumberTheory.Real.GoldenRatio` (`Real.goldenRatio`), exact bounds `F_{n+2} ≤ φ · φ^n`
  and `F_{n+1} ≤ φ^n`, and `Asymptotics.IsBigO` complexity `O(φ^n · Poly(|G|))` (Theorem 2).
- **`Papers/arxiv_2110_01030/Witnesses.lean`**: concrete non-degenerate intended-domain witnesses
  covering a 7-vertex binary SSG with MAX/MIN/random/sink vertices and a `loopIters = 1`
  `DecreasingFixedSetTrace`, a 4-vertex non-stopping cyclic binary SSG, and a 4-vertex non-binary
  degree-`3` SSG.

## Theorem Correspondence

| Paper item (`main.tex`, `arXiv:2110.01030v1`) | Lean declaration (`Papers.arxiv_2110_01030.*`) | Notes |
| :--- | :--- | :--- |
| Def. SSG, binary, degree-`d` (`main.tex:121-130`) | `SSG`, `SSG.IsBinary`, `SSG.HasDegreeLe` | `Defs.lean` |
| Def. MAX/MIN strategies (`main.tex:192-196`) | `MaxStrategy`, `MinStrategy` | `Defs.lean` |
| Def. value vector `v_{σ,τ}` (`main.tex:200-204`) | `SSG.inducedChain`, `SSG.reachSinkProb`, `SSG.strategyValue` | via `Cslib.Probability.MarkovChain` |
| Def. optimal strategies (`main.tex:210-224`) | `SSG.IsBestResponseMin`, `SSG.IsBestResponseMax`, `SSG.IsOptimalPair`, `SSG.IsOptimalMax` | `Defs.lean` |
| Proposition 1: unique `v_σ` & best response (`main.tex:212-214`) | `SSG.maxValue`, `SSG.exists_bestResponseMin`, `SSG.isBestResponseMin_iff_eq_maxValue`, `SSG.maxValue_isLPFeasibleForMax`, `SSG.le_maxValue_of_isLPFeasibleForMax` | Unconditional (non-stopping) |
| Def. `v_σ = v_{σ,τ(σ)}` (`main.tex:218-220`) | `SSG.maxValue`, `SSG.strategyValue_eq_maxValue_of_bestResponse` | `Foundations.lean` |
| Proposition 2: local optimality (`main.tex:226-232`) | `SSG.isOptimalPair_iff_localOptimality` | Unconditional (non-stopping) |
| Def. switch set, `IS_σ(x)`, switch, `bar σ` (`main.tex:243-261`) | `SSG.switchSet`, `SSG.improvementSet`, `SSG.IsSwitch`, `SSG.totalSwitch` | `Foundations.lean` |
| Proposition 3: switch value improvement (`main.tex:263-267`) | `SSG.maxValue_lt_of_isSwitch` | Unconditional (non-stopping) |
| Corollary 1: optimal iff `S_σ = ∅` (`main.tex:271-273`) | `SSG.isOptimalMax_iff_switchSet_eq_empty` | `Foundations.lean` |
| Def. subgame `G_{|T[σ]}` (`main.tex:374`) | `SSG.fixVertices`, `SSG.strategyValue_fixVertices`, `SSG.maxValue_fixVertices` | `Defs.lean`, `Foundations.lean` |
| Lemma 1: optimality in `G_{|S_σ[σ]}` (`main.tex:376-378`) | `SSG.isOptimalMax_fixVertices_switchSet` | `SwitchTheory.lean` |
| Proposition 4: switch-set strict inclusion (`main.tex:387-389`) | `SSG.maxValue_lt_of_switchSet_ssubset` | `SwitchTheory.lean` |
| Lemma 2: equal switch sets (`main.tex:397-399`) | `SSG.maxValue_eq_and_agreesOn_of_switchSet_eq` | `SwitchTheory.lean` |
| Def. `(σ, T)`-super-switch (`main.tex:411`) | `SSG.IsSuperSwitch`, `SSG.isSuperSwitch_iff` | `SwitchTheory.lean` |
| Lemma 3: super-switch monotonicity (`main.tex:551-553`) | `SSG.maxValue_lt_of_isSuperSwitch` | `SwitchTheory.lean` |
| Theorem 1: super-switch counting (`main.tex:563-565`) | `tripathi_super_switch_counterexample`, `SSG.exists_superSwitches_of_switchSet_subset`, `SSG.tripathi_valkanova_kumar_switches` | Repaired with sharp hypothesis `S_σ ⊆ T`; see Formalization Notes |
| Algorithm 1 `RecursivePair` (`main.tex:590-609`) | `SSG.recursivePair`, `SSG.recursivePair_isOptimalMax`, `SSG.recursivePair_value_eq` | `RecursivePair.lean` |
| Lemma 4: switch-set size counts (`main.tex:615-617`) | `SSG.RecursivePairTrace.switchSet_card_ne_zero`, `SSG.RecursivePairTrace.card_switchSet_eq_one_le` | `RecursivePair.lean` |
| Proposition 5: `RecursivePair` complexity (`main.tex:625-640`) | `SSG.RecursivePairTrace.calls_le_pairBranchBound`, `SSG.recursivePair_baseEvaluations_le`, `SSG.recursivePair_recursiveCalls_le`, `SSG.recursivePair_binary_baseEvaluations_le`, `recursivePair_time_isBigO` | `RecursivePair.lean` |
| Algorithm 2 `DecreasingFixedSet` (`main.tex:648-668`) | `SSG.decreasingFixedSet` | `DecreasingFixedSet.lean` |
| Lemma 5: Algorithm 2 termination & optimality (`main.tex:672-674`) | `SSG.decreasingFixedSet_isOptimalMax`, `SSG.decreasingFixedSet_value_eq` | `DecreasingFixedSet.lean` |
| Proposition 6: `S_{i-1} \ S_i ≠ ∅` (`main.tex:684-686`) | `SSG.sdiff_switchSet_nonempty_of_maxValue_lt`, `SSG.DecreasingFixedSetTrace.sdiff_switchSet_nonempty`, `SSG.DecreasingFixedSetTrace.two_le_card_fixedSet` | `DecreasingFixedSet.lean` |
| Proposition 7: `T_{i+1} ⊂ T_i` (`main.tex:694-696`) | `SSG.union_switchSet_ssubset`, `SSG.DecreasingFixedSetTrace.fixedSet_ssubset`, `SSG.DecreasingFixedSetTrace.strictAnti_card_fixedSet` | `DecreasingFixedSet.lean` |
| Theorem 2: `DecreasingFixedSet` `O(φ^n · Poly(|G|))` (`main.tex:804-815`) | `decreasingFixedSetRecurrence`, `decreasingFixedSetRecurrence_eq_sum_three`, `decreasingFixedSetRecurrence_sub`, `SSG.decreasingFixedSet_baseEvaluations_le_goldenRatio`, `SSG.decreasingFixedSet_recursiveCalls_le_goldenRatio`, `decreasingFixedSet_time_isBigO` | `DecreasingFixedSet.lean` |

## Formalization Notes

### Missing hypothesis `S_σ ⊆ T` in Theorem 1 (`main.tex:563-577`, `arXiv:2110.01030v1`)

In `main.tex` (lines 563–565), Theorem 1
is stated for an arbitrary non-optimal MAX strategy `σ`, a subset `T ⊆ V_MAX` with
`T ∩ S_σ ≠ ∅`, and a `(σ, T)`-super-switch `σ'`, concluding that there exist at least
`|D_{σ,σ'}| - 1` other `(σ, T)`-super-switches `σ'' ≠ σ'` with `v_σ < v_{σ''} ≤ v_{σ'}`. However,
the proof at `main.tex:568` assumes that in the auxiliary binary game `G'` the switch set of `σ`
equals `D_{σ,σ'}`, which requires `S_σ ⊆ T` (equivalently, that `σ` is already optimal in
`G_{|T[σ]}`). Without `S_σ ⊆ T`, the literal statement is false even on a 6-vertex stopping binary
SSG:

- **Counterexample (`Papers.arxiv_2110_01030.tripathi_super_switch_counterexample` in
  `Papers/arxiv_2110_01030/Counterexample.lean`)**: On `tripathiCounterexampleGame : SSG (Fin 6)`
  (a stopping binary SSG with MAX vertices `{0, 1, 2}` and sinks `{3, 4, 5}` of payoffs
  `0, 1/2, 1`, edges `0 → {2, 4}`, `1 → {2, 4}`, `2 → {3, 5}`), take `T = {0, 1}`,
  `σ = (2, 2, 3)` (so `S_σ = {0, 1, 2} ⊈ T` and `v_σ = 0` on MAX vertices), and
  `σ' = (4, 4, 5)` (so `v_{σ'} = (1/2, 1/2, 1)` on MAX vertices). Then `σ'` is a valid
  `(σ, T)`-super-switch with `D_{σ,σ'} = {0, 1}` (`|D_{σ,σ'}| - 1 = 1`), yet every
  `(σ, T)`-super-switch `σ'' ≠ σ'` fails `v_{σ''} ≤ v_{σ'}` (the two partial switches
  `(4, 2, 5)` and `(2, 4, 5)` have values `(1/2, 1, 1)` and `(1, 1/2, 1)`, neither bounded above
  by `v_{σ'}`), yielding `0` other valid `(σ, T)`-super-switches instead of at least `1`.
- **Sharp Repair (`Papers.arxiv_2110_01030.SSG.exists_superSwitches_of_switchSet_subset` in
  `Papers/arxiv_2110_01030/SwitchTheory.lean`)**: Adding the sharp hypothesis `G.switchSet σ ⊆ T`
  makes the theorem true unconditionally for all finite SSGs (even non-stopping and arbitrary
  degree). This hypothesis holds at every call site in the paper: in Section 4 (`RecursivePair`,
  where every loop strategy satisfies `S_{σ_i} ⊆ {x, y}`) and in the `T = V_MAX` corollary
  (`Papers.arxiv_2110_01030.SSG.tripathi_valkanova_kumar_switches`, `main.tex:579`).

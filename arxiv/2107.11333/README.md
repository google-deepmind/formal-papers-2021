# Robust Adaptive Submodular Maximization (`arXiv:2107.11333v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below concern compiled text in `FINAL.tex` (`arXiv:2107.11333v4`).

### 1. Partition Matroid Ground-Set Coverage in Section 5.2 (`FINAL.tex:628–648`)

#### Compiled source statement
In Section 5.2 (`FINAL.tex:628`), a partition matroid constraint `(E, \mathcal{I})` is introduced via disjoint subsets `E_1, E_2, \dots, E_b` of `E` and capacities `k_z` (`z \in [b]`), defining `\mathcal{I}` as those subsets `I` satisfying `|E_z \cap I| \leq k_z` for all `z \in [b]` without explicitly stating either `I \subseteq \bigcup_{z \in [b]} E_z` or `\bigcup_{z \in [b]} E_z = E`.

#### Discrepancy and counterexample
If `E_1, \dots, E_b` do not cover `E` and items outside `\bigcup_{z \in [b]} E_z` are allowed in `I \in \mathcal{I}`, then the hybrid policy `\pi^m` (Algorithms 6–8, which only selects from each `E_z`) never selects items in `E \setminus \bigcup_{z \in [b]} E_z`, whereas `\pi^*_{wc}` and `\pi^*_{avg}` can select items outside `\bigcup_{z \in [b]} E_z`.
In `Papers.arxiv_2107_11333.counterexample_noncovering_partitionMatroid` (`Papers/arxiv_2107_11333/RobustPartitionMatroid.lean`), on `E = Fin 2`, `O = Bool`, `b = 1`, `part 0 = {0}`, `cap 0 = 2`, the utility `f S φ = 1` if `1 ∈ S` else `0` satisfies nonnegativity, `IsWorstCaseMonotone`, `IsWorstCaseSubmodular`, `IsAdaptiveSubmodular`, and `IsMinimalDependent`, yet:
- `worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) = 0`,
- `(hybridPartMatroidPolicy f p part cap).expectedUtility f p = 0`,
- `worstCaseOpt {I | ∀ z, (I ∩ part z).card ≤ cap z} f p = 1`, and
- `avgCaseOpt {I | ∀ z, (I ∩ part z).card ≤ cap z} f p = 1`.

#### Amended statement
Requiring `I ⊆ \bigcup_{z \in [b]} E_z` in `partitionMatroidFamily` (matching standard partition matroids `Matroid.partitionMatroid`, proved in `isKIndepFamily_partitionMatroidFamily`) — or assuming `\bigcup_{z \in [b]} E_z = E` (`partitionMatroidFamily_eq_of_cover`) — restores Lemma 1, Lemma 2, and Theorem 5 (`hybridPartMatroidPolicy_robustnessRatio`, `hybridPartMatroidPolicy_robustnessRatio_of_cover`).

### 2. Capacity Assumption `k_z \geq 2` in Lemma 1 and Theorem 5 (`FINAL.tex:639–648`)

#### Compiled source statement
Theorem 5 (`FINAL.tex:639–642`) defines `\gamma = \min_{z \in [b]} \lfloor k_z / 2 \rfloor / k_z` and Lemma 1 (`FINAL.tex:646–648`) asserts `f_{wc}(\pi^*_{wc}) \leq (1 + 1 / \gamma) f_{wc}(\pi^m)` without explicitly imposing `k_z \geq 2` for all `z \in [b]`.

#### Discrepancy and counterexample
When `k_z = 1` for some `z \in [b]`, `\lfloor k_z / 2 \rfloor = 0`, so `\gamma = 0` and Algorithm 7 (`\pi^{mw}`, `wcPartMatroidGreedyDet`) selects zero items from `E_z`. Thus `\pi^{mw}` need not have positive worst-case utility, and the `1 + 1 / \gamma` bound fails in `ℝ` (even under totalized `1 / 0 = 0`, `1 + 1 / 0 = 1`, which fails whenever `worstCaseOpt > worstCaseUtility`).
In `Papers.arxiv_2107_11333.counterexample_lemma_one_unit_capacity` (`Papers/arxiv_2107_11333/RobustPartitionMatroid.lean`), on the covering partition matroid `E = Fin 2`, `O = Bool`, `b = 1`, `part 0 = Finset.univ`, `cap 0 = 1` with the uniform prior on `Fin 2 → Bool` and `f S φ = (if 0 ∈ S ∧ φ 0 = true then 1 else 0) + (if 1 ∈ S then 1 / 5 else 0)`:
- `f` satisfies nonnegativity, `IsWorstCaseMonotone`, `IsWorstCaseSubmodular`, `IsAdaptiveSubmodular`, and `IsMinimalDependent`,
- `wcPartMatroidGreedyDet` selects `∅` and `avgPartMatroidGreedyDet` selects `{0}` (since item `0` has expected marginal `1 / 2 > 1 / 5`),
- `worstCaseUtility f p (hybridPartMatroidPolicy f p part cap) = 0`, while
- `worstCaseOpt (partitionMatroidFamily part cap) f p = 1 / 5 > 0`, so no constant `C : ℝ` satisfies `worstCaseOpt ≤ C * worstCaseUtility`.

#### Amended statement
Assuming `∀ z : Fin b, 2 ≤ cap z` (equivalently `0 < partitionGamma hb cap` via `partitionGamma_pos_iff`) makes `1 + 1 / partitionGamma hb cap` well-defined and positive, under which Lemma 1 (`worstCaseOpt_le_hybridPartMatroidPolicy`) holds. For Theorem 5, writing the approximation factor as `\gamma / (\gamma + 1)` (`hybridPartMatroidPolicy_div_free_bound`, `hybridPartMatroidPolicy_robustnessRatio`) holds unconditionally for all `cap : Fin b → ℕ` (collapsing cleanly to `0` when some `cap z ≤ 1`).

## Source & Attribution

- **Title**: *Robust Adaptive Submodular Maximization*
- **Author(s)**: Shaojie Tang
- **Copyright**: Copyright © 2021 Shaojie Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11333 (`arXiv:2107.11333v4`); arXiv cs.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, algorithms, lemmas, propositions, and
theorems in `FINAL.tex` (v1, lines 1–974 up to `\end{document}`),
stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`AdaptiveSubmodular.PartialRealization`, `AdaptiveSubmodular.DetPolicy`,
`AdaptiveSubmodular.AdaptivePolicy`, `AdaptiveSubmodular.IsKIndepFamily`,
`Matroid.partitionMatroid`, and `ProbabilityTheory.prodPMF`) inside `namespace Papers.arxiv_2107_11333`.

Every module in `Papers/arxiv_2107_11333/` and its supporting `PaperLib/Optimization/AdaptiveSubmodular/`
prerequisites compiles under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero external axioms.

Two statement discrepancies in Section 5.2 of `arXiv:2107.11333v4` (non-covering partition blocks
and unit capacities `k_z = 1` in Lemma 1) are documented with concrete compiling counterexamples
and amended hypotheses in `## Formalization Notes`. Section 6 (`Performance Evaluation`,
Figures 1–3) reports empirical simulations and is outside the deductive theorem inventory.

## Module Map

- `Papers/arxiv_2107_11333/Defs.lean`: Sections 3.2–3.3, 4.1, and 5.3 definitions (`posSupport`,
  `condOutcomeSet`, `condOutcomes`, `condUtility`, `IsMinimalDependent`, `worstCaseMarginal`,
  `IsWorstCaseSubmodular`, `IsWorstCaseMonotone`, `detWorstCaseUtility`, `worstCaseUtility`,
  `worstCaseOpt`, `avgCaseOpt`, `robustnessRatio`, `weightedRobustnessRatio`) and monotonicity
  bridges.
- `Papers/arxiv_2107_11333/Adversarial.lean`: policy execution traces, worst-case telescoping,
  adversarial realization construction, and submodular marginal bounds.
- `Papers/arxiv_2107_11333/WorstCaseGreedy.lean`: Section 4 Algorithm 1 (`wcPSystemGreedyDet`)
  and Theorem 1 (`1 / (p + 1)` on `p`-systems), plus Section 4.1 Algorithm 2 (`wcCardGreedyDet`)
  and Theorem 2 (`1 - 1 / e` on cardinality constraints).
- `Papers/arxiv_2107_11333/StochasticWorstCaseGreedy.lean`: Section 4.1 Algorithm 3
  (`wcStochGreedyPolicy`), Appendix A.1 hitting-probability and symmetry bounds, Theorem 3
  (`1 - 1 / e - ε` expected worst-case utility), and `O(n log (1 / ε))` oracle-call bound.
- `Papers/arxiv_2107_11333/Counterexample.lean`: Section 4.2 Table 1 separation (`tableOneUtility`,
  `tableOnePrior`, arbitrary greedy gap `ε`) and Section 4.4 deterministic reduction via `PMF.pure`.
- `Papers/arxiv_2107_11333/ActiveLearning.lean`: Section 4.3.1 (`activeLearningUtility`),
  Proposition 1, Appendix A.2, and Section 5.4 Proposition 4.
- `Papers/arxiv_2107_11333/StateIndependence.lean`: Section 4.3.2 (`IsOutcomeInvariant`,
  Proposition 2), Section 5.4 Proposition 5 (`IsStateIndependent`, `ProbabilityTheory.prodPMF`),
  unreliable sensor selection, stochastic maximum `k`-cover, and adaptive match-making.
- `Papers/arxiv_2107_11333/ViralMarketing.lean`: Section 4.3.3 Independent Cascade model,
  Proposition 3, Appendix A.4, and Section 5.4 Proposition 6 for both standard reachability
  (`viralMarketingUtility`) and literal positive-walk reachability (`viralMarketingLiteralUtility`).
- `Papers/arxiv_2107_11333/RobustCardinality.lean`: Section 5.1 Algorithms 4–5, Theorem 4
  (`1 - exp (-⌊k / 2⌋ / k)` robustness ratio), and `1 - e^{-1/2}` asymptotic limit.
- `Papers/arxiv_2107_11333/RobustPartitionMatroid.lean`: Section 5.2 Algorithms 6–8, Lemmas 1–2,
  Theorem 5 (`γ / (γ + 1)` robustness ratio), `1 / 3` limit, and Section 5.2 counterexamples.
- `Papers/arxiv_2107_11333/WeightedRobust.lean`: Section 5.3 weighted hybrid policies
  (`weightedHybridCardPolicy`, `weightedHybridPartMatroidPolicy`), closed-form asymptotic
  optimizers (`optCardWeight`, `optPartMatroidWeight`), global optimality, and finite-budget
  antitonicity in `β`.
- `## Formalization Notes`: statement discrepancies and repairs for `arXiv:2107.11333v4`.

Reusable Golovin–Krause (2011) and Calinescu–Chekuri–Pál–Vondrák (2007) prerequisites were added
in `PaperLib/Optimization/AdaptiveSubmodular/{Partition,Truncation,CardinalityGreedy}.lean`.

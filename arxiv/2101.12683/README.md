# Inductive Synthesis for Probabilistic Programs Reaches New Horizons (`arXiv:2101.12683`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations, counterexample constructions, quotient-MDP abstractions, synthesis algorithms, extensions, and worked examples from *"Inductive Synthesis for Probabilistic Programs Reaches New Horizons"* (`arXiv:2101.12683`).

## Source & Attribution

- **Title**: *Inductive Synthesis for Probabilistic Programs Reaches New Horizons*
- **Author(s)**: Roman Andriushchenko, Milan Ceska, Sebastian Junges, Joost-Pieter Katoen
- **Copyright**: Copyright © 2021 Roman Andriushchenko, Milan Ceska, Sebastian Junges, Joost-Pieter Katoen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.12683 (`arXiv:2101.12683v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Library Reuse

Rather than re-defining discrete-time Markov processes or measure-theoretic infrastructure from scratch, this formalization directly builds on:

- `Cslib.Probability.MarkovChain` (`CslibFrontier.Probability.MarkovChain.Basic`) as the underlying transition kernel of `MC`.
- `TauCeti.Probability.markovChainLaw` (`TauCeti.Probability.Process.MarkovChain`), `ProbabilityTheory.Kernel.ofPMF` (`TauCeti.Probability.Kernel.PMF`), and `Measure.markovChainLaw_map_shift_iterate` (`TauCeti.Probability.MarkovChain.MarkovProperty`) for the genuine cylinder-measure path semantics `pathMeasure` and reachability probability `reachProb`.
- `ENNReal.tsum_iSup_of_monotone` (`CslibFrontier.Foundations.Analysis.ENNRealTsum`) for monotone convergence of the Bellman operators.
- Mathlib's `PMF`, `unitInterval`, `OrderHom.lfp`, and `Finset` infrastructure.

## Module Overview

- `Papers/arxiv_2101_12683.lean`: umbrella entry point re-exporting all submodules.
- `Papers/arxiv_2101_12683/Defs.lean`: Markov chains (Def. 1), path measures, reachability probabilities, reachability specifications, families of Markov chains (Def. 2), realizations and induced chains (Def. 3), feasibility and optimal synthesis problems, conflicts (Def. 5), sub-MC counterexamples (Def. 4), rerouting counterexamples (Def. 6), MDPs, and quotient MDPs.
- `Papers/arxiv_2101_12683/Reachability.lean`: finite-horizon and least-fixed-point Bellman characterizations of `reachProb`, superharmonic upper bounds, closed-set and reachable-set invariance, realization cardinality product formula, and existence of optimal solutions on finite feasible families.
- `Papers/arxiv_2101_12683/Counterexample.lean`: soundness of sub-MC and rerouting counterexamples for safety and liveness, conflict generalization, monotonicity in `γ`, maximum-principle expansion monotonicity under Bellman subharmonicity/superharmonicity, and the counterexample `not_reroute_mono_of_pointwise_lowerBound` documenting the monotonicity condition for `main.tex:563, 595`.
- `Papers/arxiv_2101_12683/QuotientMDP.lean`: min/max Bellman fixed points for MDPs, soundness and refinement monotonicity of quotient-MDP bounds (`quotientLB`/`quotientUB`), singleton exactness, automatic Bellman subharmonicity/superharmonicity of quotient bounds, and the 3-way quotient verdict (`allSat`, `allUnsat`, `undecided`).
- `Papers/arxiv_2101_12683/Synthesis.lean`: Algorithm 1 (`greedyCE`), Figure 1 oracle-guided inductive synthesis (`cegisLoop`), Algorithm 2 (`hybridSynthesis`), and pure abstraction-refinement (`arSynthesis`), with termination, soundness, completeness, and worst-case iteration bounds.
- `Papers/arxiv_2101_12683/OptimalSynthesis.lean`: Section 5 Remark 1 extensions — multi-property quotient checking and CEGIS conflict unions, exact maximal and minimal synthesis via iterative threshold tightening, and relaxed `ε`-optimal maximal synthesis.
- `Papers/arxiv_2101_12683/Examples.lean`: complete verification of Figure 3 and Example 1 (all four realizations, quotient-MDP lower bounds, naive vs. rerouted CEs, Algorithm 1 trace), the Figure 2 inclusion-minimal counterexample vs. conflict-size separation, and an unconditional joint non-vacuity witness exercising all headline synthesis procedures.

## Source-to-Lean Correspondence

All Lean identifiers live in `namespace Papers.arxiv_2101_12683`.

| Paper Item (`main.tex`) | Lean Declaration(s) | Module |
|---|---|---|
| Def. 1: Markov chain, reachability, `φ` (`main.tex:293-312`) | `MC`, `pathMeasure`, `reachProb`, `reachProbReal`, `ReachProp`, `MC.Satisfies`, `MC.SatisfiesSpec`, `reachProb_eq_lfp` | `Defs.lean`, `Reachability.lean` |
| Def. 2: Family of MCs (`main.tex:314-319`) | `MCFamily` | `Defs.lean` |
| Def. 3: Realization, induced MC, `|ℛ| = ∏ |K_k|` (`main.tex:322-335`) | `MCFamily.IsRealization`, `MCFamily.realizations`, `MCFamily.induce`, `MCFamily.induce_trans_eq_sum`, `MCFamily.card_realizations_eq_prod` | `Defs.lean`, `Reachability.lean` |
| Feasibility & optimal synthesis problems (`main.tex:345-359`) | `MCFamily.Feasible`, `MCFamily.IsMaximalSolution`, `MCFamily.IsMinimalSolution`, `MCFamily.exists_maximal_and_minimal_of_feasible` | `Defs.lean`, `Reachability.lean` |
| Figure 1: Inductive synthesis / CEGIS loop (`main.tex:391-399`) | `PruningOracle`, `smartCEGISOracle`, `cegisLoop`, `cegisLoop_sound`, `cegisLoop_complete`, `cegisLoop_queries_le` | `Synthesis.lean` |
| Def. 4: Sub-MC & sub-MC counterexample (`main.tex:449-457`) | `MC.subMC`, `MC.IsSubMCCounterexample`, `subMC_reachProb_le`, `subMC_counterexample_implies_violates` | `Defs.lean`, `Counterexample.lean` |
| Def. 5: Conflict & generalization (`main.tex:460-477`) | `MCFamily.conflict`, `MCFamily.generalize`, `subMC_counterexample_sound`, `generalize_eq_generalize_nontrivial` | `Defs.lean`, `Counterexample.lean` |
| Figure 2: Smaller CE vs. smaller conflict (`main.tex:497-501`) | `smaller_ce_larger_conflict_example` | `Examples.lean` |
| Figure 3: 5-state, 4-realization family (`main.tex:504-555`) | `exampleFamily`, `exR0`–`exR3`, `examplePhi`, `example_reachProbReal_r0`–`r3`, `example_unique_solution`, `example_naive_subMC_ce` | `Examples.lean` |
| Def. 6: Rerouting MC & CE modulo `ℛ` (`main.tex:561-597`) | `RerouteState`, `MC.reroute`, `MC.IsRerouteCounterexample`, `reroute_reachProb_le_of_lowerBound`, `reachProb_le_reroute_of_upperBound`, `reroute_counterexample_sound_safety`, `reroute_counterexample_sound_liveness`, `reroute_reachProb_mono_gamma`, `subMC_reachProb_le_reroute_zero` | `Defs.lean`, `Counterexample.lean` |
| Rerouting expansion monotonicity (`main.tex:595`) | `MC.IsSubharmonic`, `MC.IsSuperharmonic`, `reroute_reachProb_mono_set_of_subharmonic`, `reroute_reachProb_anti_set_of_superharmonic`, `not_reroute_mono_of_pointwise_lowerBound` | `Counterexample.lean` |
| Example 1: Rerouting CE & conflict `{X}` (`main.tex:613-626`) | `example_quotientLB_eq`, `example1_step0_not_ce`, `example1_step1_is_ce`, `example1_greedyCE_eq_X` | `Examples.lean` |
| Algorithm 1: Greedy state-expansion CE (`main.tex:634-666, 862`) | `IsAllowed`, `allowedReachable`, `horizon`, `chooseToExpand`, `greedyCE`, `greedyCEExpansions`, `greedyCE_isRerouteCE`, `greedyCE_sound`, `greedyCE_expansions_le_card` | `Synthesis.lean` |
| Quotient MDP, `lb^ℛ`/`ub^ℛ`, refinement & singleton properties (`main.tex:675-691`) | `MDP`, `MCFamily.quotientMDP`, `mdpMinReachProb`, `mdpMaxReachProb`, `quotientLB`, `quotientUB`, `quotientBounds_sound`, `quotientBounds_min_max`, `quotientBounds_mono_refinement`, `quotientBounds_singleton`, `quotientLB_subharmonic`, `quotientUB_superharmonic`, `reroute_reachProb_mono_set_quotientLB`, `reroute_reachProb_anti_set_quotientUB`, `quotientCheck`, `quotientCheck_allSat_sound`, `quotientCheck_allUnsat_sound`, `quotientCheck_undecided_nontrivial` | `Defs.lean`, `QuotientMDP.lean` |
| Algorithm 2: Hybrid dual-oracle synthesis & pure AR (`main.tex:684, 691, 730-760`) | `SubfamilySplitter`, `defaultSplitter`, `arStep`, `cegisStep`, `cegisPhase`, `updateDelta`, `hybridSynthesis`, `arSynthesis`, `hybridSynthesis_sound`, `hybridSynthesis_complete`, `hybridSynthesis_steps_le`, `ar_worst_case_bound` | `Synthesis.lean` |
| Remark 1: Multi-property, optimal & `ε`-optimal synthesis (`main.tex:763-769, 910`) | `multiProp_quotient_allSat_sound`, `multiProp_quotient_prune_sound`, `multiProp_cegis_union_prune_sound`, `optimalMaxSynthesis`, `optimalMaxSynthesis_sound`, `optimalMaxSynthesis_complete`, `optimalMinSynthesis`, `optimalMinSynthesis_sound`, `optimalMinSynthesis_complete`, `epsOptimalMaxSynthesis`, `epsOptimalMaxSynthesis_sound`, `epsOptimalMaxSynthesis_complete` | `OptimalSynthesis.lean` |
| Joint non-vacuity witness | `nonvacuity_all_synthesis_frameworks` | `Examples.lean` |

## Formalization Notes

### Expansion monotonicity of rerouted Markov chains (`main.tex:563, 595`, `arXiv:2101.12683`)

In Section 4.1 (`main.tex:563`), the vector `lb^ℛ : S → [0, 1]` is introduced abstractly as any pointwise lower bound on reachability probabilities across the subfamily `ℛ` (`∀ r ∈ ℛ, ∀ s, lb^ℛ(s) ≤ ℙ[𝒟_r, s ⊨ ♢T]`), and `main.tex:595` states that *"Expanding a state cannot decrease the induced reachability probability as `lb^ℛ` is a valid lower bound."*

Formalizing this statement revealed that pointwise validity alone is not sufficient for expansion monotonicity, even when `γ` is the exact pointwise minimum `γ(s) = min_{r ∈ ℛ} ℙ[𝒟_r, s ⊨ ♢T]` over `ℛ`:

- **Counterexample (`Papers.arxiv_2101_12683.not_reroute_mono_of_pointwise_lowerBound`, proved under standard Lean axioms):** On a 4-state family (`0 = s₀, 1 = s₁, 2 = s₂, 3 = t`, target `T = {t}`) with two realizations `r₀` (`s₀ → s₁ → t`, `s₂ → t`) and `r₁` (`s₀ → s₂ → t`, `s₁ → s₁`), the exact pointwise minimum over `ℛ = {r₀, r₁}` is `γ = [s₀ ↦ 1, s₁ ↦ 0, s₂ ↦ 1, t ↦ 1]`, yet expanding `C₁ = ∅` to `C₂ = {s₀}` in `𝒟_{r₀}` strictly decreases the rerouted initial reachability probability from `1` to `0`.
- **Sharp sufficient condition (`reroute_reachProb_mono_set_of_subharmonic` and `reroute_reachProb_anti_set_of_superharmonic`):** Expansion monotonicity holds for any Bellman-subharmonic lower bound (`∀ s ∉ T, γ(s) ≤ ∑_t P(s, t) · γ(t)`), and dually expansion anti-monotonicity holds for any Bellman-superharmonic upper bound (`∀ s ∉ T, ∑_t P(s, t) · γ(t) ≤ γ(s)`).
- **Automatic satisfaction for the paper's quotient-MDP bounds (`quotientLB_subharmonic`, `quotientUB_superharmonic`, `reroute_reachProb_mono_set_quotientLB`, `reroute_reachProb_anti_set_quotientUB`):** Because the quotient-MDP lower and upper bounds `lb^ℛ = quotientLB` and `ub^ℛ = quotientUB` satisfy the MDP Bellman equations, they are automatically Bellman-subharmonic (resp. superharmonic) for every induced chain `𝒟_r` (`r ∈ ℛ`). Thus expansion monotonicity holds unconditionally for the quotient-MDP bounds actually computed and used throughout Sections 4–5 (as well as for the trivial bound `γ = 0`).

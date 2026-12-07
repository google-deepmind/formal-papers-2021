# A Branch-and-Cut Algorithm for Submodular Interdiction Games (`arXiv:2103.15788`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical theory in
*A branch-and-cut algorithm for submodular interdiction games* by Kübra Tanınmış and Markus Sinnl.

## Source & Attribution

- **Title**: A branch-and-cut algorithm for submodular interdiction games
- **Authors**: Kübra Tanınmış, Markus Sinnl
- **Copyright**: Copyright © 2021 Kübra Tanınmış and Markus Sinnl (retained by the authors under
  the license below)
- **Source**: `arXiv:2103.15788v1` (<https://arxiv.org/abs/2103.15788>), published in *INFORMS
  Journal on Computing* (DOI: `10.1287/ijoc.2022.1196`); compiled LaTeX source staged at
  `Submodular_Interdiction_Arxiv.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 without warranties of
  any kind (see Section 5 of the CC BY 4.0 legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2103_15788.lean`,
  `Papers/arxiv_2103_15788/*.lean`, and `README.md`) is an AI-generated adaptation
  translating and formalizing the mathematical definitions, theorems, proofs, and worked examples
  from the source preprint into Lean 4. It includes four explicit statement repairs documented in
  `## Formalization Notes` below. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Conditional Hypotheses

- **Conditional conjecture / preprint axioms**: `None.`

## Mathematical Scope

This formalization covers all formal mathematical results in Sections 1--4 and Appendix A of
`arXiv:2103.15788` inside `namespace Papers.arxiv_2103_15788`:

- Nemhauser--Wolsey--Fisher submodular inequalities and monotone diminishing returns
  (Propositions 1--2).
- Bilevel submodular interdiction game formulation, existence of optimal binary interdiction
  strategies, single-level epigraph reformulation, and big-M cut equivalence (Section 1.1 and
  Section 2.2).
- Basic, improved, lifted, special lifted, and alternative submodular interdiction cuts (SICs),
  together with their validity and dominance relations (Theorems 1--4 and Remarks 1--3).
- Leader dominance inequalities (single inequality and repaired acyclic multi-inequality families),
  marginal-return dominance criteria, and basic/improved cut comparisons on nested/maximal follower
  solutions (Theorems 5--7 and Proposition 3).
- Exact separation MIP `(SEP)` equivalence with the follower value function, precomputed
  approximation validity, fractional-`y*` heuristic, exact integer separation, greedy and enhanced
  integer separation algorithms (Algorithms 1--2), fractional separation heuristics `S1`, `S2`, and
  `S3` (Algorithms 3--5), incremental lifted and alternative pair-selection procedures, and integer
  alternative-cut nonpositivity (Sections 4.3--4.4).
- Both exemplary problem classes—the Weighted Maximal Coverage Interdiction Game (WMCIG) and the
  Bipartite Inference Interdiction Game (BIIG)—including monotonicity, submodularity, dominance and
  exchange conditions (Proposition 4 and Remark 2), and both the inner follower and outer bilevel
  compact MIBLP equivalences for WMCIG (Section 2.3, Section 4.1, Appendix A).
- All three worked numerical examples (Examples 1--3), intended-domain joint non-vacuity checks,
  and compiling counterexamples for the four compiled-source statement discrepancies, Remark 1,
  and the arbitrary-ordering remark after Theorem 7.

Empirical computational benchmarks, CPLEX 12.10 / MIX++ runtime experiments, and tables of solver
performance in Section 5 and Appendix B are outside the scope of formal proof.

## Module Structure & Section Correspondence

| Module | Paper Sections / Items | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2103_15788/Preliminaries.lean` | Sections 1.1, 2.1, 2.2; Propositions 1--2; Eqs. `(1)`, `(6)`--`(10)`, `(13)` | `submodular_nemhauser_upper`, `submodular_nemhauser_lower`, `marginalReturn_antitone_and_nonneg`, `submodular_le_add_sum_marginalReturn`, `orderedPrefix`, `submodular_sdiff_ge_orderedPrefix`, `followerValue`, `IsSingleLevelFeasible`, `IsLeaderOptimal`, `exists_isLeaderOptimal`, `isGreatest_bigM_followerValue`, `isSingleLevelFeasible_iff_forall_bigM`, `isLeast_singleLevel_iff` |
| `Papers/arxiv_2103_15788/Cuts.lean` | Section 2.2, Section 3; Theorems 1--4; Remarks 1--3 | `basicSIC_valid`, `isSingleLevelFeasible_iff_forall_basicSIC`, `improvedSIC_valid`, `improvedSIC_dominates_basicSIC`, `LiftingExchangeCond`, `liftedSIC_valid`, `liftedSIC_dominates_improvedSIC_of_nonneg`, `specialLiftedSIC_valid`, `specialLiftedSIC_dominates_improvedSIC`, `liftedBasicSIC_valid`, `alternativeSIC_valid`, `alternativeBasicSIC_valid` |
| `Papers/arxiv_2103_15788/Dominance.lean` | Sections 4.1--4.2; Theorems 5--7; Proposition 3 | `ItemDominates`, `swap_dominance_optimal`, `dominance_ineq_preserves_optimal`, `acyclic_dominance_ineqs_preserve_optimal`, `marginalReturn_ge_of_marginalReturn_singleton_eq_zero`, `marginalReturn_ge_of_pair_eq_marginalReturn_empty`, `basicSIC_dominates_of_modular`, `basicSIC_not_dominates_of_strict_diminishing`, `basicSIC_not_dominates_of_strict_marginalReturn`, `basicSIC_dominates_iff_of_indicator_mem`, `improvedSIC_prefix_dominates` |
| `Papers/arxiv_2103_15788/Separation.lean` | Section 4.3.1; `(SEP)`, Exact Integer Separation, Algorithms 1--2 | `IsSepMipFeasible`, `sepCut1_valid`, `sepCut1_le_sepCut1Approx`, `sepCut2_valid`, `isGreatest_sepMip_eq_followerValue`, `isGreatest_sepMipApprox_eq_followerValue`, `sepFracHeur`, `exists_violated_basicSIC_iff_lt_followerValue`, `exists_violated_improvedSIC_iff_lt_followerValue`, `greedyFollowerList`, `greedyFollowerList_maximal_on`, `enhancedIntSeparation`, `enhancedIntSeparation_spec`, `exists_sepMip_gt_iff_enhancedIntSeparation` |
| `Papers/arxiv_2103_15788/FractionalSeparation.lean` | Sections 4.3.2--4.4; Algorithms 3--5 (`S1`, `S2`, `S3`), Lifted & Alternative Pair Selection | `basicCutViolation_insert`, `improvedCutViolation_snoc`, `marginalReturnEmptyOrder`, `fracSepS1`, `fracSepS1_true_isMaximalFollowerSolution`, `fracSepS1_stage2_dominates`, `fracSepS1_improvedSIC_valid`, `greedyRoundLeaderVec`, `fracSepS2`, `fracSepS3Basic`, `fracSepS3Improved`, `fracSepS3Improved_isMaximalFollowerSolution`, `heuristicLiftPairs`, `heuristicLiftPairs_valid`, `heuristicLiftPairs_special_valid`, `heuristicAltPairs`, `heuristicAltPairs_valid`, `heuristicAltPairs_eq_nil_of_integer`, `alternativeCutGain_nonpos_of_integer` |
| `Papers/arxiv_2103_15788/Applications.lean` | Section 2.3 (Defs. 1--2), Section 4.1 (Prop. 4), Remark 2, Appendix A | `wmcigObj`, `wmcigObj_monotone`, `wmcigObj_submodular`, `wmcig_marginalReturn_singleton_eq_zero_iff`, `wmcigObj_le_exchange`, `wmcig_liftingExchangeCond`, `exists_isFollowerFeasible_card_eq_followerValue`, `IsWmcigMiblpFollowerFeasible`, `isGreatest_wmcigMiblp_eq_followerValue`, `isLeast_wmcigMiblp_iff`, `isWmcigMiblpLeaderOptimal_iff_isLeaderOptimal`, `biigObj`, `biig_marginalReturn_eq`, `biigObj_monotone`, `biigObj_submodular`, `biig_marginalReturn_ge_of_subset_of_le`, `biigObj_le_exchange`, `biig_exchange_marginalReturn_le`, `biig_liftingExchangeCond` |
| `Papers/arxiv_2103_15788/Examples.lean` | Section 3 (Examples 1--3) and intended-domain non-vacuity checks | `example1_liftedSICRhs`, `example1_nonvacuity`, `example2_specialLiftedSICRhs_zero_one`, `example3_alternativeSICRhs`, `example2_nonvacuity`, `example2_miblp_nonvacuity`, `example2_sepMip_nonvacuity`, `example2_acyclic_dominance_nonvacuity`, `example2_fracSep_nonvacuity`, `example1_heuristicLiftPairs_nonvacuity`, `example2_heuristicAltPairs_nonvacuity` |
| `Papers/arxiv_2103_15788/Counterexamples.lean` | Sections 3--4; counterexamples and Remarks 1 & 7 witnesses | `counterexample_theorem3_literal_cond_ii`, `remark1_negative_lifting_coeff_and_nondominance`, `counterexample_prop3_without_submodularity`, `counterexample_prop3_without_normalization`, `counterexample_theorem6_modular`, `improvedSIC_arbitrary_ordering_not_dominates`, `counterexample_theorem5_three_cycle` |
| `Papers/arxiv_2103_15788.lean` | Paper umbrella re-exporting all eight modules | Public re-export of all `Papers.arxiv_2103_15788.*` modules |

## Formalization Notes

Four compiled statement discrepancies in `Submodular_Interdiction_Arxiv.tex`
(`arXiv:2103.15788`) were identified during formalization. Each is backed by a standard-Lean-axioms
counterexample on a genuine instance satisfying all standing assumptions of the paper in
`Papers/arxiv_2103_15788/Counterexamples.lean`, together with a sharp repaired statement in
`Papers/arxiv_2103_15788/Cuts.lean` or `Papers/arxiv_2103_15788/Dominance.lean`.

### 1. Theorem 3 (``): Lower Inclusion Bound in Condition `(ii)`

- **Source location**: Section 3, Theorem 3 (``), statement at
  `Submodular_Interdiction_Arxiv.tex:342-360` (proof lines 362--409, specifically line 399;
  Example 1 at line 486).
- **Statement discrepancy**: Condition `(ii)` requires
  `ρ_i(S ∪ {b_k} \ {a_k}) ≤ ρ_i(S)` only for subsets `S` satisfying
  `(S_hat \ A) ∪ {a_k} ⊆ S ⊆ (S_hat ∪ B) \ {b_k}` and `i ∈ S_hat \ (S ∪ {b_k})`. When `K = 1`
  with `A = {a_1}` and `B = {b_1}`, the lower and upper bounds collapse to `S = S_hat`, making
  `S_hat \ (S ∪ {b_1}) = ∅`, so literal condition `(ii)` holds vacuously for every pair
  `(a_1, b_1)`. However, the proof (line 399) applies condition `(ii)` to strict prefix subsets
  `S''_{(t)}` that need not contain `S_hat \ A`, and Example 1 (line 486) checks `ρ_2({3}) ≤ ρ_2({1})`
  at `S = {1}`, which omits `2 ∈ S_hat \ A`.
- **Formal counterexample**: `Papers.arxiv_2103_15788.counterexample_theorem3_literal_cond_ii`
  constructs a 3-item, 5-customer WMCIG instance with profits `(10, 2, 6, 1, 1)`, coverage sets
  `{2, 3, 4}`, `{0, 4}`, `{1, 2, 3}`, knapsack weights `(2, 1, 2)`, capacity `3`, `S_hat = {0, 1}`,
  `A = {0}`, `B = {2}`, and positive lifting coefficient `2 > 0`, where literal condition `(ii)`
  holds yet at `x = ![0, 1, 0]` the follower value is `9` while the lifted cut evaluates to `10 > 9`.
- **Repaired statement**: Relax the lower inclusion bound to `a_k ∈ U` (with `b_k ∉ U`,
  `U ⊆ S_hat ∪ B`, and `i ∈ S_hat \ U`), formalized as `Papers.arxiv_2103_15788.LiftingExchangeCond`
  and proved in `Papers.arxiv_2103_15788.liftedSIC_valid`. (The proof display at
  `Submodular_Interdiction_Arxiv.tex:389,405` also writes `(1 - x_k)` as a typographical shorthand
  for `(1 - x_{b_k})`; the cut statement itself at line 356 uses `(1 - x_{b_k})`.)

### 2. Proposition 3 (``): Submodularity and Normalization

- **Source location**: Section 4.1, Proposition 3 (``), statement at
  `Submodular_Interdiction_Arxiv.tex:601-604` (proof lines 606--616).
- **Statement discrepancy**: The compiled statement reads "Given a non-decreasing and monotone
  function `z`, ... if `z({i, j}) = ρ_i(∅)`, then `ρ_i(S) ≥ ρ_j(S)`", repeating monotonicity while
  omitting submodularity (invoked via Eq. `(2)` at line 608) and implicitly taking `z(∅) = 0` at
  line 606 ("Given that `z` is monotone, i.e., `z(∅) = 0`").
- **Formal counterexamples**: `Papers.arxiv_2103_15788.counterexample_prop3_without_submodularity`
  (monotone, `z ∅ = 0`, non-submodular) and
  `Papers.arxiv_2103_15788.counterexample_prop3_without_normalization` (monotone and submodular,
  `z ∅ = -1`).
- **Repaired statements**: `Papers.arxiv_2103_15788.marginalReturn_ge_of_marginalReturn_singleton_eq_zero`
  (unnormalized sharp form assuming `marginalReturn z j {i} = 0`) and
  `Papers.arxiv_2103_15788.marginalReturn_ge_of_pair_eq_marginalReturn_empty` (assuming
  `Monotone z`, `TauCeti.IsSubmodular z`, and `z ∅ = 0`).

### 3. Theorem 6 (``): Modular Boundary Case and Interdictability

- **Source location**: Section 4.2, Theorem 6 (``), statement at
  `Submodular_Interdiction_Arxiv.tex:643-646` (proof lines 648--659).
- **Statement discrepancy**: The statement asserts unconditionally that the basic SIC for a maximal
  follower solution `S_hat` does not dominate that for `S' ⊂ S_hat`. In the proof (line 657),
  evaluating at `x_i = 1` for `i ∈ S_hat \ S'` yields a non-positive difference (`≤ 0`), which only
  contradicts dominance when it is strictly negative (`< 0`), and implicitly requires a
  leader-feasible vector interdicting `S_hat \ S'`. When `z` is modular across `S_hat \ S'`, the
  basic SIC for `S_hat` dominates that for `S'`.
- **Formal counterexample**: `Papers.arxiv_2103_15788.counterexample_theorem6_modular` constructs
  a 2-facility, 2-customer WMCIG instance with disjoint coverage `{0}`, `{1}`, profits `(5, 7)`,
  `B = 2`, `k = 1`, `S_hat = {0, 1}`, and `S' = {0}`, where `S_hat \ S' = {1}` is interdictable
  yet the basic SIC for `S_hat` dominates that for `S'` over all leader-feasible strategies.
- **Repaired statements**: `Papers.arxiv_2103_15788.basicSIC_not_dominates_of_strict_diminishing`,
  `Papers.arxiv_2103_15788.basicSIC_not_dominates_of_strict_marginalReturn`,
  `Papers.arxiv_2103_15788.basicSIC_dominates_of_modular`, and
  `Papers.arxiv_2103_15788.basicSIC_dominates_iff_of_indicator_mem`.

### 4. Theorem 5 (``): Directed Cycles of Length `≥ 3`

- **Source location**: Section 4.1, Theorem 5 (``), statement at
  `Submodular_Interdiction_Arxiv.tex:581-585` (proof lines 586--596).
- **Statement discrepancy**: For a single dominance inequality `x_i ≥ x_j`, optimal solution
  preservation holds unconditionally (`Papers.arxiv_2103_15788.dominance_ineq_preserves_optimal`).
  For `n > 1` inequalities added simultaneously, ruling out only direct reverse 2-cycles permits
  directed cycles of length `≥ 3` among mutually substituting items (such as
  `x_0 ≥ x_1 ≥ x_2 ≥ x_0`), forcing equality across the cycle and potentially cutting off all
  optimal leader solutions.
- **Formal counterexample**: `Papers.arxiv_2103_15788.counterexample_theorem5_three_cycle`
  constructs a 3-item symmetric WMCIG instance with disjoint unit-profit customers, `B = 2`,
  `k = 2`, and `D = {(0, 1), (1, 2), (2, 0)}`, which has no 2-cycles yet eliminates every optimal
  leader strategy.
- **Repaired statement**: `Papers.arxiv_2103_15788.acyclic_dominance_ineqs_preserve_optimal`,
  explicitly requiring acyclicity via `∀ a, ¬ Relation.TransGen (fun u v ↦ (u, v) ∈ D) a a`.

### Minor Typographical Index Note

- In Algorithm 4 (`S2`, `Submodular_Interdiction_Arxiv.tex:826`), line 7 prints `x'_i ← 1` where
  `x'_{i'} ← 1` is intended for the argmax item `i'` chosen in line 6; formalized faithfully in
  `Papers.arxiv_2103_15788.greedyRoundLeaderLoop`.

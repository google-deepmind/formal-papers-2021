# Formalization of *On Solving the Minimum Common String Partition Problem by Decision Diagrams*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of the mathematical definitions, dynamic programming model, exact and restricted decision diagram constructions, complexity analysis, and concrete examples from Miloš Chromý and Markus Sinnl, *On Solving the Minimum Common String Partition Problem by Decision Diagrams* (`arXiv:2110.05168`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On Solving the Minimum Common String Partition Problem by Decision Diagrams*
- **Author(s)**: Miloš Chromý, Markus Sinnl
- **Copyright**: Copyright © 2021 Miloš Chromý, Markus Sinnl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.05168 (`arXiv:2110.05168v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Module Map

All declarations live inside `namespace Papers.arxiv_2110_05168` and are exported by `Papers/arxiv_2110_05168.lean`. Upstream reuse includes `Cslib.BitString` (`Cslib.Foundations.Data.BitString`) for fixed-length bitstring decision vectors and states, and `List.Perm.exists_equiv_ofFn` (`CslibFrontier.Computability.Circuit.Boolean.MassProduction.Scheduler.Basic`) for relating multiset equality of substring partitions to index bijections.

| Module | Paper Section | Contents |
| --- | --- | --- |
| `Papers/arxiv_2110_05168/DecisionDiagram.lean` | §2.1–2.3 (`main.tex:110–150`) | Boolean `MinimizationProblem`, stage-partitioned `DynamicProgram`, weighted `DecisionDiagram`, `DynamicProgram.toDD`, `IsExactFor`, `IsExactWeightedFor`, `IsRestrictedFor`, and `DecisionDiagram.restrict`. |
| `Papers/arxiv_2110_05168/MCSP.lean` | §2.4 & §3.1 (`main.tex:151–177`) | `substring`, `StringsRelated`, `StringPartition`, `CommonStringPartition`, `mcspOptVal`, `BlockSpec`, `IsValidBlock`, `BlocksOverlap`, computable `allBlocksGeTwo` with pyramidal and `n³` cardinality bounds, and the block–partition soundness/completeness bridge. |
| `Papers/arxiv_2110_05168/ExactDD.lean` | §3.1–3.2 (`main.tex:176–227`) | `MCSPState`, `mcspBoolProblem`, `mcspDP`, `mcspExactDD`, partial-path bitstring/weight invariants, and **Theorem 1** (`mcspExactDD_isExactWeightedFor`, `mcspExactDD_path_equiv_sol`, `mcspExactDD_path_to_partition`, `mcspExactDD_partition_to_path`, `mcspExactDD_opt_iff_mcspOptVal`). |
| `Papers/arxiv_2110_05168/RestrictedDD.lean` | §3.3 & §4 (`main.tex:229–285, 487`) | `sortBlocksDesc`, computable Algorithm 1 (`alg1UpperBound`, `alg1Exact`), induced `mcspRestrictedDD`, full loop invariant and correctness (`runAlg1OnBlocks_eq_minPathWeight`, `alg1UpperBound_valid_upper_bound`, `alg1Exact_eq_mcspOptVal`), width-1 greedy equivalence (`layerAt_width_one_eq_greedy`), and `O(W n⁴)` bounds (`alg1_total_transitions_le`, `alg1_total_bit_work_le`, `alg1_complexity_dominance`). |
| `Papers/arxiv_2110_05168/Examples.lean` | §1, §3.1, §3.2, §4 (`main.tex:80–83, 172–174`) | Example 1 optimality (`ex1_mcspOptVal`), Example 2 disproof (`ex2_printed_bi_invalid`) and repaired overlap verification, Theorem 1 unmatched-multiset non-uniqueness witness (`theorem1_multiset_nonuniqueness_witness`), greedy-suboptimality sharpness witness (`sharp_width_separation`), and joint non-vacuity (`main_theorems_nonvacuous`). |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2110_05168.*`) |
| --- | --- |
| Example 1 (``, `main.tex:80–83`) | `ex1_s₁`, `ex1_s₂`, `ex1_related`, `ex1_symbol_counts`, `ex1_trivial_size`, `ex1_opt_partition`, `ex1_mcspOptVal`, `ex1_opt_partition_isOptimal`, `ex1_alg1_exact`, `ex1_alg1_width_one` |
| §2.1 Boolean minimization problem (`main.tex:114–117`) | `MinimizationProblem`, `MinimizationProblem.sol`, `MinimizationProblem.opt` |
| §2.2 Dynamic programming model (`main.tex:118–138`) | `DynamicProgram`, `DynamicProgram.IsValidFor`, `DynamicProgram.evalTrajectory` |
| §2.3 Decision diagrams (`main.tex:139–150`) | `DecisionDiagram`, `DecisionDiagram.Path`, `DecisionDiagram.sol`, `DecisionDiagram.opt`, `DecisionDiagram.IsExactFor`, `DecisionDiagram.IsExactWeightedFor`, `DecisionDiagram.IsRestrictedFor`, `DynamicProgram.toDD`, `DecisionDiagram.restrict` |
| §2.4 Minimum Common String Partition (`main.tex:151–157`) | `substring`, `StringsRelated`, `StringPartition`, `CommonStringPartition`, `CommonStringPartition.trivial`, `mcspOptVal`, `CommonStringPartition.IsOptimal` |
| §3.1 Blocks, overlap, `|B| = O(n³)` (`main.tex:163–177`) | `BlockSpec`, `IsValidBlock`, `BlocksOverlap`, `blocksOverlap_iff_exists_pos`, `allBlocksGeTwo`, `six_mul_allBlocksGeTwo_length_le`, `allBlocksGeTwo_length_le_cube`, `commonStringPartitionOfBlocks_exists`, `exists_blocks_of_commonStringPartition` |
| Example 2 (`main.tex:172–174`) | `ex2_printed_bi_invalid` (disproof of printed `b_i = (2,5,2)`), `ex2_repaired_valid`, `ex2_overlap_bi_bj`, `ex2_overlap_bi_bl`, `ex2_not_overlap_bj_bl` |
| §3.1–3.2 DP & exact DD for MCSP (`main.tex:176–207`) | `MCSPState`, `blockUncovered`, `clearBlock`, `mcspBoolProblem`, `mcspDP`, `mcspExactDD`, `mcspExactDD_partialPath_bits_invariant`, `mcspExactDD_partialPath_weight_and_ones` |
| **Theorem 1** (`main.tex:208–227`) | `mcspExactDD_isExactWeightedFor`, `mcspExactDD_path_equiv_sol`, `mcspExactDD_path_to_partition`, `mcspExactDD_partition_to_path`, `mcspExactDD_opt_iff_mcspOptVal`, `mcspExactDD_exists_opt_path` |
| §3.3 Restricted DD & **Algorithm 1** (``, `main.tex:229–277`) | `sortBlocksDesc`, `layerAt`, `alg1UpperBound`, `alg1Exact`, `mcspRestrictedDD`, `mcspRestrictedDD_isRestrictedFor`, `layerAt_minPathWeight_invariant`, `runAlg1OnBlocks_eq_minPathWeight`, `alg1UpperBound_valid_upper_bound`, `alg1Exact_eq_mcspOptVal` |
| §3.3 Runtime / transition / width bounds (`main.tex:277–282`) | `layerAt_width_le`, `expandedLayer_width_le`, `alg1_total_transitions_le`, `alg1_total_bit_work_le`, `alg1_complexity_dominance` |
| §4 Width-1 greedy equivalence (`main.tex:487`) | `greedyStepState`, `layerAt_width_one_eq_greedy`, `sharp_width_separation` |

## Formalization Notes

1. **Example 2 block index (`main.tex:172–174`, `arXiv:2110.05168`)**: In Example 2 on `s₁ = GAGACTA` and `s₂ = AACTGAG` (0-indexed), the text prints `b_i = (2, 5, 2)` for the substring `GA` and states that `b_i` and `b_ℓ = (0, 4, 3)` overlap in `s₂[5:7]`. However, `s₂[5:7] = AG ≠ GA = s₁[2:4]`, whereas the underlined `GA` inside `s₂` occurs at `s₂[4:6]`. The Lean module `Examples.lean` formally establishes that the printed tuple is not a valid block (`Papers.arxiv_2110_05168.ex2_printed_bi_invalid`, `ex2_printed_bi_substrings_ne`) and proves all validity and overlap claims of Example 2 for the repaired tuple `b_i = (2, 4, 2)` (`ex2_repaired_valid`, `ex2_overlap_bi_bj`, `ex2_overlap_bi_bl`, `ex2_not_overlap_bj_bl`).
2. **Theorem 1 path uniqueness (`main.tex:208–227`, `arXiv:2110.05168`)**: At the Boolean / matched-block level (`mcspBoolProblem`, where each valid block of length `≥ 2` has a distinct Boolean variable and `x_λ = 1`), the mapping `p ↦ p.assignment` is an exact weight-preserving bijection between `r`-`T` paths of `mcspExactDD` and feasible solutions (`mcspExactDD_path_equiv_sol`), and `mcspExactDD` is an exact weighted decision diagram (`mcspExactDD_isExactWeightedFor`). At the unmatched substring-multiset level (§2.4 `CommonStringPartition`), soundness (`mcspExactDD_path_to_partition`), completeness (`mcspExactDD_partition_to_path`), and optimality equivalence (`mcspExactDD_opt_iff_mcspOptVal`) hold unconditionally; however, duplicate substrings of length `≥ 2` allow multiple `r`-`T` paths to induce the same multiset partition, as witnessed on `s₁ = s₂ = AGAG` by `Papers.arxiv_2110_05168.theorem1_multiset_nonuniqueness_witness`.
3. **Experimental section scope (`main.tex:286–502`)**: Section 4 presents C++ runtime benchmarks and empirical solution-quality comparisons (Tables 1–6 and Figures 1–2), which are empirical evaluations rather than mathematical propositions. The mathematical remark at `main.tex:487` that the width-1 restricted DD `DD₁` coincides with the greedy heuristic is formally proved in `layerAt_width_one_eq_greedy`, and its strict suboptimality relative to `W = 2` is witnessed on a 6-symbol instance in `sharp_width_separation`.

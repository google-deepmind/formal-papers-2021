# Blockchain Privacy Through Merge Avoidance and Mixing Services: a Hardness and an Impossibility Result

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jefferson E. Simoes, Eduardo Ferreira, Daniel S. Menasche, and
Carlos A. V. Campos, *"Blockchain Privacy Through Merge Avoidance and Mixing Services: a Hardness
and an Impossibility Result"* (`arXiv:2101.00851`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Blockchain Privacy Through Merge Avoidance and Mixing Services: a Hardness and an Impossibility Result*
- **Author(s)**: Jefferson E. Simoes, Eduardo Ferreira, Daniel S. Menasche, Carlos A. V. Campos
- **Copyright**: Copyright © 2021 Jefferson E. Simoes, Eduardo Ferreira, Daniel S. Menasche, Carlos A. V. Campos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00851 (`arXiv:2101.00851v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper establishes two fundamental limits on transaction-graph privacy mechanisms for
blockchain-based cryptocurrencies:

1. **Merge Avoidance (Section 2)**: Splitting a multi-input, multi-output transaction into the
   minimum number of single-input, single-output transactions (multi-target merge avoidance) is
   NP-hard by polynomial-time reduction from `Partition`, whereas the single-target variant
   (change transactions) is solved optimally in polynomial time by a descending-order greedy
   algorithm.
2. **Mixing Services (Section 3)**: In an identity concealment process with a reward scheme
   satisfying Zero-sum, Length-dependency, and Uniformity, no nontrivial scheme (paying strictly
   positive rewards) can simultaneously prevent edge insertion (Sybil) attacks by concealer nodes
   and by the applicant node.

Complexity-theoretic definitions (`NPHard`, `P`, `PolyTimeReducible`, `ComputableInPolyTime`) and
the NP-completeness of `Partition` are imported directly from `CslibFrontier`.

## Main Results

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Definition 2.1 (`main.tex:514-522`, ) | `Papers.arxiv_2101_00851.MultiTargetInstance`, `.IsValidRouting`, `transactionCount`, `.minTransactions` | Balance-preserving nonnegative integer routing matrices and transaction-count objective |
| Transaction-count bounds (`main.tex:535-536`) | `Papers.arxiv_2101_00851.exists_validRouting_of_isBalanced`, `inputs_length_le_transactionCount`, `transactionCount_le_mul`, `minTransactions_bounds` | Every balanced positive instance admits a routing and satisfies `ℓ ≤ minTransactions ≤ ℓ * r` |
| Theorem 2.1 (`main.tex:530-532`, proof `578-580`) | `Papers.arxiv_2101_00851.multiTarget_twoEqualOutputs_iff_partition`, `polyTimeReducible_partition_multiTarget`, `multiTargetMergeAvoidance_npHard`, `no_polyTime_minTransactions_unless_P_eq_NP` | Polynomial-time reduction from `Cslib.Complexity.Partition` proving `NPHard` (and optimization hardness unless `P = NP`) |
| Definition 2.2 & greedy algorithm (`main.tex:617-625`) | `Papers.arxiv_2101_00851.SingleTargetInstance`, `greedyCount`, `greedyIndices`, `greedyFinset`, `greedyFinset_isOptimal`, `computableInPolyTime_greedyIndices`, `singleTargetMergeAvoidance_mem_P` | Exact optimality and polynomial-time computability (`P`) of the descending-order greedy algorithm |
| Definitions 3.1–3.2 (`main.tex:662-672`) | `Papers.arxiv_2101_00851.ConcealmentRoute`, `RewardScheme`, `concealerBogusRoute`, `applicantBogusRoute`, `concealerAttackReward`, `applicantAttackCost` | Concealment routes, reward schemes, and concealer/applicant Sybil edge insertion attacks |
| Theorem 3.1 (`main.tex:686-716`, , ) | `Papers.arxiv_2101_00851.mixing_impossibility`, `preventsBoth_imp_nonpos`, `preventsBoth_iff_zero_of_nonneg`, `mixing_impossibility_fresh_sybils` | Impossibility of jointly preventing concealer and applicant edge insertion attacks under Zero-sum, Length-dependency, Uniformity, and positive reward |
| Constraint-relaxation discussion (`main.tex:724`) | `Papers.arxiv_2101_00851.relaxZeroSumScheme_preventsBoth`, `lastConcealerScheme_preventsBoth` | Sharpness witnesses showing that relaxing Zero-sum or Uniformity enables strictly positive schemes preventing both attacks |

## Formalization Notes

- **Clarified positivity hypothesis in Theorem 3.1 (`main.tex:686-716`, `arXiv:2101.00851`)**:
  The statement of Theorem 3.1 lists Zero-sum, Length-dependency, and
  Uniformity without explicitly requiring rewards to be strictly positive, while the final line of
  the proof (`main.tex:715`) deduces a contradiction from `R(l) / (k + 1) ≥ R(l)` for `k > 0`.
  Under the non-strict prevention inequalities `CR(l, k) ≤ CR(l, 0)` and `AC(l, k) ≥ AC(l, 0)`
  (`main.tex:712-714`), this inequality holds whenever `R(l) ≤ 0`; in particular, the identically
  zero reward scheme (`C(R) = 0`, `Rᵢ = 0`) satisfies all three stated guidelines and both
  prevention inequalities (`Papers.arxiv_2101_00851.zeroRewardScheme_preventsBoth`).
  We formalize Theorem 3.1 (`Papers.arxiv_2101_00851.mixing_impossibility`) with the minimal
  nontriviality hypothesis `∃ R, 0 < R.length ∧ 0 < S.cost R` (accompanied by the concrete
  joint-hypothesis witness `Papers.arxiv_2101_00851.positiveUniformZeroSumScheme_witness`), and
  additionally prove the exact boundary characterization (`preventsBoth_imp_nonpos` and
  `preventsBoth_iff_zero_of_nonneg`): among nonnegative schemes, joint attack prevention holds if
  and only if every positive-length route has zero cost and reward.

## Module Structure

- `Papers/arxiv_2101_00851.lean`: top-level umbrella re-exporting all formalization modules.
- `Papers/arxiv_2101_00851/MergeAvoidance/MultiTarget.lean`: Definition 2.1, bounds, `Partition`
  reduction, and Theorem 2.1 (`NPHard`).
- `Papers/arxiv_2101_00851/MergeAvoidance/SingleTarget.lean`: Definition 2.2, greedy optimality,
  and `P` membership.
- `Papers/arxiv_2101_00851/MixingServices.lean`: Definitions 3.1–3.2, Theorem 3.1, fresh-Sybil and
  characterization corollaries, formalization-note counterexample, and sharpness witnesses.

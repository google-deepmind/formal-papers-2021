# Quasi-Strongly Regular Graphs of Grade Three with Diameter Two (`arXiv:2105.11787v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Songpon Sriwongsa** and **Pawaton Kaemawichanurat**, *Quasi-strongly regular graphs of grade three with diameter two* (`arXiv:2105.11787v1`).

## Source & Attribution

- **Title**: *Quasi-strongly regular graphs of grade three with diameter two*
- **Authors**: Songpon Sriwongsa and Pawaton Kaemawichanurat (Department of Mathematics, Faculty of Science, King Mongkut's University of Technology Thonburi (KMUTT), Bangkok, Thailand)
- **Copyright**: Copyright © 2021 Songpon Sriwongsa and Pawaton Kaemawichanurat, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: [https://arxiv.org/abs/2105.11787](https://arxiv.org/abs/2105.11787) (formalized version: `arXiv:2105.11787v1`, May 25, 2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — summary at [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2105_11787.lean`, `Papers/arxiv_2105_11787/*.lean`), together with `README.md`, constitute an AI-generated formalization adapted from the preprint `arXiv:2105.11787v1` by translating its definitions, lemmas, propositions, theorems, corollaries, and proofs into formal Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, proposition, lemma, theorem, and corollary in `arXiv:2105.11787v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, megatheorems, or conditional open-conjecture hypotheses are used.

## Mathematical Summary

An `(n, k, a; c₁, …, cₚ)`-quasi-strongly regular graph (`SimpleGraph.IsQSRWith`) is a finite `k`-regular simple graph on `n` vertices in which every adjacent pair shares `a` common neighbors and every distinct non-adjacent pair shares `cᵢ` common neighbors for some `i`. Such a graph is *proper* (`SimpleGraph.IsProperQSRWith`) if every `cᵢ` is realized by at least one non-adjacent pair, and *strictly quasi-strongly regular* (`SimpleGraph.IsSQSRWith`) if in addition `a, c₁, …, cₚ` are pairwise distinct.

Sriwongsa and Kaemawichanurat classify the extremal orders and graphs for grade-`3` triangle-free strictly quasi-strongly regular graphs `SQSR(n, k, 0; k - 1, k - 2, k - 3)` when `k ≥ 4`:

1. **Main Theorem (`Papers.arxiv_2105_11787.sqsrGradeThree_main`)**: Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 4` satisfies
   \[
     2k + 3 \le n \le k^2 - 4.
   \]
   Moreover:
   - `n = k^2 - 4` holds if and only if `G` is isomorphic to the 12-vertex graph `G₂` (`Papers.arxiv_2105_11787.sqsrG2`);
   - `n = 2k + 3` holds if and only if `G` is isomorphic to the 11-vertex graph `G₁` (`Papers.arxiv_2105_11787.sqsrG1`, isomorphic to the circulant graph `Circ(11; {1, 3})`).
2. **Corollary 1 (`Papers.arxiv_2105_11787.sqsrGradeThree_iso_sqsrG1_or_sqsrG2_of_eq_four`)**: Every `SQSR(n, 4, 0; 3, 2, 1)` graph is isomorphic to either `G₁` or `G₂`.
3. **Corollary 2 (`Papers.arxiv_2105_11787.sqsrGradeThree_bounds_of_ge_five`)**: Every `SQSR(n, k, 0; k - 1, k - 2, k - 3)` graph with `k ≥ 5` satisfies `2k + 4 ≤ n ≤ k^2 - 5`.

## Module Mapping

| Source Section / Item | Module | Key Declarations |
|:--- |:--- |:--- |
| General QSR / Proper QSR / SQSR definitions & Goldberg equations (Section 1) | `PaperLib/Combinatorics/SimpleGraph/QuasiStronglyRegular.lean` | `SimpleGraph.IsQSRWith`, `SimpleGraph.qsrGrade`, `SimpleGraph.IsProperQSRWith`, `SimpleGraph.IsSQSRWith`, `SimpleGraph.IsQSRWith.sum_nonNeighborCommonCount`, `SimpleGraph.IsQSRWith.sum_mul_nonNeighborCommonCount`, `SimpleGraph.IsQSRWith.card_le_sq_add_one` |
| Extremal graphs `G₁`, `G₂` (Figures 1–2), diameter `2`, Proposition 1 (``, ``), Lemma `` | `Papers/arxiv_2105_11787/Defs.lean` | `Papers.arxiv_2105_11787.sqsrGradeThreeTuple`, `Papers.arxiv_2105_11787.sqsrG1`, `Papers.arxiv_2105_11787.isSQSRWith_sqsrG1`, `Papers.arxiv_2105_11787.sqsrG1IsoCirculant`, `Papers.arxiv_2105_11787.sqsrG2`, `Papers.arxiv_2105_11787.isSQSRWith_sqsrG2`, `Papers.arxiv_2105_11787.sqsrGradeThree_ediam_eq_two`, `Papers.arxiv_2105_11787.sqsrGradeThree_sum_counts`, `Papers.arxiv_2105_11787.sqsrGradeThree_sum_weighted_counts`, `Papers.arxiv_2105_11787.sqsrGradeThree_sum_edges_neighbor_nonNeighbor` |
| Subsection 3.1: Lemma `` (`k² - 4 ≤ n ≤ k² + 1 → k = 4`) & `k = 4` decomposition | `Papers/arxiv_2105_11787/UpperBound.lean` | `Papers.arxiv_2105_11787.sqsrGradeThree_eq_four_of_upper_band`, `Papers.arxiv_2105_11787.sqsrGradeThree_four_decomp`, `Papers.arxiv_2105_11787.sqsrGradeThree_four_degZ_ge_one` |
| Subsection 3.1: Lemma `` (`k = 4 → n ≤ 12`) & upper bound `n ≤ k² - 4` | `Papers/arxiv_2105_11787/UpperFour.lean` | `Papers.arxiv_2105_11787.sqsrGradeThree_le_sub_four_of_eq_four`, `Papers.arxiv_2105_11787.sqsrGradeThree_le_sq_sub_four` |
| Subsection 3.1: Lemmas `` and `` (`n = 12` split-neighbor `G₂` identification) | `Papers/arxiv_2105_11787/UpperSplit.lean` | `Papers.arxiv_2105_11787.sqsrGradeThree_twelve_iso_sqsrG2_of_split`, `Papers.arxiv_2105_11787.sqsrGradeThree_twelve_adj_Z_nonempty` |
| Subsection 3.1: Cases 1–2 (`n = 12` non-split exclusions, internal proof module) | `Papers/arxiv_2105_11787/UpperCases.lean` | `Papers.arxiv_2105_11787.sqsrGradeThree_twelve_case1_contra`, `Papers.arxiv_2105_11787.sqsrGradeThree_twelve_case2_contra` |
| Subsection 3.1: Upper extremal characterization (`n = k² - 4 → G ≃g G₂`) | `Papers/arxiv_2105_11787/UpperExtremal.lean` | `Papers.arxiv_2105_11787.sqsrGradeThree_iso_sqsrG2_of_eq_sq_sub_four` |
| Subsection 3.2: Lemmas ``, ``, ``, ``, and lower bound `2k + 3 ≤ n` | `Papers/arxiv_2105_11787/LowerBound.lean` | `Papers.arxiv_2105_11787.sqsrGradeThree_le_nonNeighborFinset`, `Papers.arxiv_2105_11787.sqsrGradeThree_add_one_le_nonNeighborFinset`, `Papers.arxiv_2105_11787.sqsrGradeThree_add_two_le_nonNeighborFinset`, `Papers.arxiv_2105_11787.sqsrGradeThree_two_mul_add_three_le_n`, `Papers.arxiv_2105_11787.sqsrGradeThree_eq_four_of_eq_two_mul_add_three` |
| Subsection 3.2: Lemma `` (`N(x) ∩ N(y) = {u} → G ≃g G₁`) | `Papers/arxiv_2105_11787/LowerSingle.lean` | `Papers.arxiv_2105_11787.sqsrGradeThree_eleven_iso_sqsrG1_of_common_singleton` |
| Subsection 3.2: Lower extremal characterization (`n = 2k + 3 → G ≃g G₁`) | `Papers/arxiv_2105_11787/LowerExtremal.lean` | `Papers.arxiv_2105_11787.sqsrGradeThree_iso_sqsrG1_of_eq_two_mul_add_three` |
| Section 2: Main Theorem (``), Corollary 1, Corollary 2 | `Papers/arxiv_2105_11787/Main.lean` | `Papers.arxiv_2105_11787.sqsrGradeThree_bounds`, `Papers.arxiv_2105_11787.sqsrGradeThree_eq_sq_sub_four_iff`, `Papers.arxiv_2105_11787.sqsrGradeThree_eq_two_mul_add_three_iff`, `Papers.arxiv_2105_11787.sqsrGradeThree_main`, `Papers.arxiv_2105_11787.sqsrGradeThree_iso_sqsrG1_or_sqsrG2_of_eq_four`, `Papers.arxiv_2105_11787.sqsrGradeThree_bounds_of_ge_five` |
| Paper umbrella export | `Papers/arxiv_2105_11787.lean` | Re-exports all paper modules |

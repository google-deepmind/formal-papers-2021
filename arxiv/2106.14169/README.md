# Formalization of arXiv:2106.14169

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory and algorithms in:

> Fredrik Manne, Geevarghese Philip, Saket Saurabh, and Prafullkumar Tale,
> *$\alpha$-approximate Reductions: a Novel Source of Heuristics for Better Approximation Algorithms*,
> `arXiv:2106.14169`.

All formal definitions, lemmas, Word-RAM running-time bounds, and polynomial-time approximate reduction rules from Sections 2–3 (together with the approximation-ratio composition guarantees for the three-stage `Exp-AA` and `Exp-LA` pipelines in Section 5) are formalized and verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2106_14169`. Sections 4–5 of the source paper additionally report empirical C++ benchmark measurements on real-world and synthetic graphs, which are empirical experiments rather than mathematical theorems.

## Source & Attribution

- **Title**: *$\alpha$-approximate Reductions: a Novel Source of Heuristics for Better Approximation Algorithms*
- **Author(s)**: Fredrik Manne, Geevarghese Philip, Saket Saurabh, Prafullkumar Tale
- **Copyright**: \Copyright{Fredrik Manne, Geevarghese Philip, Saket Saurabh, and Prafullkumar Tale}
- **Source**: https://arxiv.org/abs/2106.14169 (`arXiv:2106.14169v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2106_14169.lean`: root umbrella exporting all submodules.
- `Papers/arxiv_2106_14169/Preliminaries.lean`: mediant inequalities, `approxRatio`, graph preliminaries (`BlueRedGraph`, `IsPendant`, `averageDegree`, degeneracy edge bounds reusing `SimpleGraph.IsDominatingSet` and `SimpleGraph.IsDegenerate`), and Definitions 2.1–2.5 (`ParameterizedOptProblem`, `ParameterizedMinProblem`, `ApproxReductionRule`, `StrictApproxReductionRule`, `ApproxKernel`, `ClassicalKernelization`).
- `Papers/arxiv_2106_14169/ReductionRules.lean`: Generalized Dominating Set objectives (`dsValue`, `dsOpt`, `dsValueCapped`, `dsOptCapped`), Reduction Rules & Solution Lifting Algorithms 3.1–3.3, Lemmas 3.1, 3.2, and 3.4, second-neighborhood sums, and Section 5 pipeline approximation bounds (`expAA_approx`, `expLA_approx`).
- `Papers/arxiv_2106_14169/WordRAMGraph.lean`: Compressed Sparse Row (`CSRBlueRedGraph`) Word-RAM encoding and amortized potential loop rule (`execWithin_loop_potential`).
- `Papers/arxiv_2106_14169/IsolatedPendantAlg.lean`: deterministic `O(n + m)` Word-RAM algorithm (`isolatedPendantProgram`, `≤ 50 * (n + m + 1)` instructions) and Lemma 3.3 (`lemma_isolated_pendant_time`).
- `Papers/arxiv_2106_14169/DDegSpec.lean`: pure functional specification, invariants (`DDegInv`), and termination proof (`dDegFinal_inv_and_done`) for the greedy Reduction Rule 3.3 algorithm.
- `Papers/arxiv_2106_14169/DDegSubroutines.lean`: `44`-register `.standard` Word-RAM memory layout, representation invariants (`ZChainAt`, `PoolListAt`, `BucketsAt`, `DDegMemAt`), and verified Phases 0–3 reusing `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`.
- `Papers/arxiv_2106_14169/DDegPhase4.lean`: verified Phase 4 inner subroutines (`dDegMarkNxCode`, `dDegFindZCode`, `dDegCommitXCode`, `dDegCommitZCode`).
- `Papers/arxiv_2106_14169/DDegAlg.lean`: Phase 4 outer lazy-bucket loop, witness validity/maximality/non-emptiness/`2`-approximation corollaries, end-to-end `O(n log n + m)` Word-RAM program (`dDegProgram`, `≤ 420 * (n * Nat.clog 2 n + n + m + 1)` instructions), and Lemma 3.5 (`lemma_dDeg_time`).
- `Papers/arxiv_2106_14169/LossyDomSet.lean`: Word-RAM-to-Turing polynomial-time transport (`isolatedPendantWords_polyTime`, `dDegWords_polyTime`), instantiated reduction rules (`isolatedPendantRule`, `dDegRule`, `combinedDSReductionRule`), and concrete 7-vertex joint non-vacuity certificate (`witnessGraph7_nonvacuous`).

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2106_14169`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §2.1 Graph theory, `BlueRedGraph`, `Dominates`, `IsPendant`, `avg_deg`, `d`-degeneracy (`main.tex:498-540`) | `BlueRedGraph`, `Dominates`, `dominates_univ_iff_isDominatingSet`, `IsPendant`, `averageDegree_eq_two_mul_card_edges_div`, `card_edgeFinset_le_of_isDegenerate` | `Preliminaries.lean` |
| §2.2 Definition 2.1: Parameterized optimization / minimization problem (`main.tex:552-568`) | `ParameterizedOptProblem`, `ParameterizedMinProblem`, `ParameterizedMinProblem.opt`, `ParameterizedMinProblem.IsApproxSolution` | `Preliminaries.lean` |
| §2.2 Definition 2.2: `α`-approximate reduction rule (`main.tex:571-580`) | `ApproxReductionRule`, `ApproxReductionRule.isApproxSolution_lift`, `ApproxReductionRule.comp` | `Preliminaries.lean` |
| §2.2 Definition 2.3: Strict `α`-approximate reduction rule (`main.tex:595-602`) | `StrictApproxReductionRule`, `StrictApproxReductionRule.toApproxReductionRule`, `StrictApproxReductionRule.comp` | `Preliminaries.lean` |
| §2.2 Definition 2.4: `α`-approximate kernel (`main.tex:625-630`) | `ApproxKernel` | `Preliminaries.lean` |
| §2.2 Definition 2.5: Classical kernelization (`main.tex:635-642`) | `ClassicalKernelization`, `ClassicalKernelization.toCslibIsKernelization` | `Preliminaries.lean` |
| §3 Reduction Rule 3.1 (`rr:isolated`) & Solution Lifting 3.1 (`sl:isolated`, `main.tex:692-700`) | `isolatedBlue`, `reduceIsolated`, `liftIsolated` | `ReductionRules.lean` |
| §3 Lemma 3.1 (`lemma:pendant-safe` [1st], `main.tex:702-721`): RR 3.1 + SL 3.1 is strict `1`-approximate | `lemma_isolated_strict_one_approx`, `lemma_isolated_strict_one_approx_real`, `lemma_isolated_strict_one_approx_capped` | `ReductionRules.lean` |
| §3 Reduction Rule 3.2 (`rr:pendant`) & Solution Lifting 3.2 (`sl:pendant`, `main.tex:724-734`) | `reducePendant`, `liftPendant`, `IsPendantChain` | `ReductionRules.lean` |
| §3 Lemma 3.2 (`lemma:pendant-safe` [2nd], `main.tex:737-757`): RR 3.2 + SL 3.2 is strict `1`-approximate | `lemma_pendant_strict_one_approx`, `lemma_pendant_strict_one_approx_real`, `lemma_pendant_strict_one_approx_capped`, `isolated_then_pendant_strict_one_approx` | `ReductionRules.lean` |
| §3 Lemma 3.3 (`lemma:rr-time` [1st], `main.tex:766-769`): `O(n + m)` exhaustive application of RR 3.1 & RR 3.2 | `isolatedPendantProgram`, `computesListInTime_isolatedPendantProgram`, `lemma_isolated_pendant_time`, `isolatedPendantRule` | `IsolatedPendantAlg.lean`, `LossyDomSet.lean` |
| §3 Reduction Rule 3.3 (`rr:d-deg`) & Solution Lifting 3.3 (`sl:d-deg`, `main.tex:776-790`) | `IsValidDDegWitness`, `reduceDDeg`, `liftDDeg` | `ReductionRules.lean` |
| §3 Lemma 3.4 (`lemma:d-deg-safe`, `main.tex:792-819`): RR 3.3 + SL 3.3 is `2`-approximate | `lemma_dDeg_two_approx`, `lemma_dDeg_two_approx_real`, `lemma_dDeg_two_approx_capped` | `ReductionRules.lean` |
| §3 Lemma 3.5 (`lemma:rr-time` [2nd], `main.tex:823-851`): `O(n log n + m)` greedy algorithm for RR 3.3 | `dDegProgram`, `computesListInTime_dDegProgram`, `lemma_dDeg_time`, `dDegRule`, `combinedDSReductionRule` | `DDegSpec.lean`, `DDegSubroutines.lean`, `DDegPhase4.lean`, `DDegAlg.lean`, `LossyDomSet.lean` |
| §5 Three-stage `Exp-AA` / `Exp-LA` approximation guarantees (`main.tex:1002-1023`) | `expAA_approx`, `expLA_approx` | `ReductionRules.lean` |

## Upstream Reuse

This formalization builds directly on canonical upstream libraries rather than duplicating them:

- `Mathlib`: finite graphs (`SimpleGraph`, `SimpleGraph.IsIsolated`, `SimpleGraph.degree`), `Finset`, `ENNReal`, `EReal`, `List.mergeSort`.
- `PaperLib`: `PaperLib.SimpleGraph.IsDegenerate`, `SimpleGraph.IsDegenerate.card_edgeFinset_le`, `PaperLib.SimpleGraph.IsSubgraphDegenerate`.
- `CslibFrontier`: `SimpleGraph.IsDominatingSet`, `Cslib.Complexity.IsKernelization`, `Turing.MultiTapeTM.ComputableInPolyTime`, `Cslib.WordRAM` (`Program`, `Code`, `ExecWithin`, `Program.ComputesListInTime`, `Program.ComputesListInTime.turingComputableInPolyTime`, `checkedOp_polyTime`), `Cslib.Algorithms.WordRAM.DFS.CSRAt`, and `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`.

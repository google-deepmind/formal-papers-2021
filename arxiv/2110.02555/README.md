# Profile-based Optimal Stable Matchings in the Roommates Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sofia Simola and David Manlove, *"Profile-based optimal stable matchings in
the Roommates problem"* (`arXiv:2110.02555`). Every mathematical theorem, claim, optimization model
characterization, and worked example in the paper is formalized without `sorry` under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero custom
axioms.

## Source & Attribution

- **Title**: *Profile-based optimal stable matchings in the Roommates problem*
- **Author(s)**: Sofia Simola, David Manlove
- **Copyright**: Copyright © 2021 Sofia Simola, David Manlove (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.02555 (`arXiv:2110.02555v1`); arXiv:2110.02555
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2110_02555` and are exported by
`Papers/arxiv_2110_02555.lean`.

| Paper Reference | Summary | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| Table 1 (`main.tex:71-84`) | 4-agent SR instance with no stable matching for any preference order of `a₄` | `galeShapleyNoStable_isSR`, `galeShapleyNoStable_not_admits` | `ExamplesAndWitnesses` |
| Section 2 (`main.tex:83-178`) | SRI/SR definitions, profiles, regret, optimality criteria, Irving's polytime algorithm, Gusfield–Irving Thm 4.5.2, and minimum-regret algorithm | `SRIInstance`, `SRIMatching`, `irving_sound`, `irving_complete`, `computableInPolyTime_irving`, `matchedSet_eq_of_isStable`, `minRegretMatching_sound`, `minRegretMatching_complete`, `minRegretInstance_isStable_iff` | `Defs`, `Irving`, `IrvingPhase2`, `IrvingPolyTime`, `ForcedEdges`, `MinRegret` |
| Prelim. (`main.tex:189`) | NP-completeness of Vertex Cover on cubic (3-regular) graphs | `CubicVertexCover_npComplete`, `polyTimeReducible_VertexCover_CubicVertexCover` | `SubcubicVertexCover`, `CubicVertexCover` |
| Section 3.1, Claims 1–2 (`main.tex:442-498`) | Forward and backward correspondence between cubic vertex covers and 3-FC-SRI matchings | `claim1_threeFC_forward`, `claim2_threeFC_backward` | `ShortListHardness` |
| Section 3.1, Theorem 1 (`main.tex:191`) | 3-FC-DEC-SRI (and FC-DEC-SRI) is NP-complete | `ThreeFCDecSRI_npComplete`, `FCDecSRI_npComplete` | `ShortListHardness` |
| Section 3.1, Theorem 2 (`main.tex:499`) | 3-RM-DEC-SRI is NP-complete; polytime 3-RM-SRI solver implies 3-FC-DEC-SRI ∈ P | `ThreeRMDecSRI_npComplete`, `threeFC_mem_P_of_polyTime_threeRM_solver` | `ShortListHardness` |
| Section 3.2, Theorem 3 (`main.tex:514`) | First proof (via 3-FC-SRI profile identity) and second direct proof of NP-completeness of 3-GEN-DEC-SRI | `firstProof_generous_profile_identity`, `ThreeGenDecSRI_npComplete`, `threeLC_mem_P_of_polyTime_threeGen_solver` | `ShortListHardness` |
| Section 3.2, Claims 3–4 & Theorem 4 (`main.tex:561-607`) | 3-LC-DEC-SRI (and LC-DEC-SRI) is NP-complete | `claim3_threeLC_forward`, `claim4_threeLC_backward`, `ThreeLCDecSRI_npComplete`, `LCDecSRI_npComplete` | `ShortListHardness` |
| Section 3.3, Claims 5–6 & Theorem 5 (`main.tex:610-661`) | 3-EGAL-DEC-SRI (and EGAL-DEC-SRI) is NP-complete | `claim5_threeEgal_forward`, `claim6_threeEgal_backward`, `ThreeEgalDecSRI_npComplete`, `EgalDecSRI_npComplete` | `ShortListHardness` |
| Section 4.1, Claims 7–8 (`main.tex:760-812`) | Independent-set-to-FC-SRI reduction preserving exact first-choice counts | `claim7_indep_forward`, `claim8_indep_backward`, `maxFirstChoices_indepToFCSRI` | `InapproxAndParameterized` |
| Section 4.1, Theorem 6 (`main.tex:813`) | `GapFCSRI` is NP-hard; no polynomial-time `n^(1-ε)`- or constant-factor approximation unless P = NP | `GapFCSRI_npHard`, `GapFCSRI_notMem_PromiseP`, `no_polyTime_constApprox_FCSRI` | `InapproxAndParameterized` |
| Section 4.1, Theorem 7 (`main.tex:828`) | FC-DEC-SRI parameterized by `k` is W[1]-hard | `FCDecSRI_wHard` | `InapproxAndParameterized` |
| Section 4.1, Theorem 8 (`main.tex:838`) | FC-DEC-SRI parameterized by `k` lies in XP via `O(n^(2k))` forced-edge search | `FCDecSRI_mem_XP`, `fcForcedSearch_calls_bound` | `ParameterizedXP` |
| Section 4.2, Theorem 9 (`main.tex:853-886`) | Polynomial-time 2-approximation algorithm for LC-SRI via `minRegretInstance` and Teo–Sethuraman U-shaped optimal SRI (with Picard min-cut solver) | `uShapedTwoApprox_spec`, `lcSriTwoApprox_spec`, `lcSriTwoApprox_eq_none_of_not_admits`, `computableInPolyTime_lcSriTwoApprox` | `BipartiteLattice`, `ConstrainedGS`, `BipartiteMinCut`, `BipartitePolyTime`, `PicardPolyTime`, `TwoApproxLCSRI` |
| Section 5.1 & App. B (`main.tex:891-933, 1442-1461`) | Correctness of IP formulations (matching, stability, egalitarian, `δ^r`, FC, iterative RM, iterative generous, almost-stable) | `ipFeasible_of_isStable`, `isStable_of_ipFeasible`, `ipEgalObj_eq_matchingCost`, `ipDeltaObj_eq_countRank`, `ipFCObj_eq_firstChoiceCount`, `ipRankMaximalIter_iff_isRankMaximal`, `ipGenerousIter_iff_isGenerous`, `ipAlmostStable_min_eq_blockingPairCount` | `IPCPModels` |
| Section 5.2 (`main.tex:971-1016`) | Correctness of Prosser's CP formulations (matching, stability, shifted egalitarian cost via invariant `\|A*\|`, exact profile array, almost-stable) | `cpStableFeasible_of_isStable`, `isStable_of_cpStableFeasible`, `cpEgalCost_add_matched`, `cpEgalCost_le_iff`, `cpProfile_eq_countRank`, `cpAlmostStable_min_eq_two_mul_blockingPairCount` | `IPCPModels` |
| Appendix A, Tables 8–11 (`main.tex:1362-1440`) | Complete classification of all 7 stable matchings, profiles, costs, and optimal matchings for the 10-agent SR example | `appAInstance_isSR`, `appA_stable_classification`, `appA_profiles`, `appA_costs`, `appA_isEgalitarian_iff`, `appA_isFirstChoiceMaximal_iff`, `appA_isRankMaximal_iff`, `appA_isMinRegret_iff`, `appA_isGenerous_iff` | `ExamplesAndWitnesses` |

## Upstream Dependencies

The formalization builds directly on canonical `Mathlib` and `CslibFrontier` definitions and
theorems:

- **Complexity classes & reductions (`CslibFrontier.Computability.Complexity.*`)**: `P`, `NP`,
  `NPComplete`, `NPHard`, `PolyTimeReducible`, `PromiseP`, `PromisePolyTimeReducible`,
  `VertexCover`, `VertexCover_npComplete`, `XP`, `WHard`, `FptReducible`, `IndependentSet_wHard`.
- **PCP hardness of approximation (`CslibFrontier.Computability.PCP.Approximation.IndependentSet`)**:
  `GapIS`, `GapIS_npHard`, `maxIS`.
- **Multi-tape Turing machine polynomial-time computability (`CslibFrontier.Computability.Machines.Turing.MultiTape.*`)**:
  `Turing.MultiTapeTM.ComputableInPolyTime`, canonical encodings (`encNat`, `encList`, `encOption`,
  `encPair`, `encUnary`), and bounded-growth iteration certificates.
- **Maximum flow (`CslibFrontier.Algorithms.Lean.MaxFlow.Basic`)**: flow/cut interfaces used in
  Picard's minimum-weight closure reduction for doubled-bipartite U-shaped cost minimization.

## Formalization Notes

- **Section 4.2 (`main.tex:858`, `arXiv:2110.02555`) — Raw rank truncation on incomplete lists**:
  In the proof of Theorem 9, the paper constructs an auxiliary instance `I'` from `I` (with minimum
  regret `R = r(I)`) by deleting from each agent's preference list every agent ranked worse than
  `R`, and states that every stable matching of `I'` is a minimum-regret stable matching of `I`. On
  incomplete preference lists, raw truncation to rank `≤ R` (whether asymmetric or mutually
  symmetrized) can admit spurious stable matchings that are not stable in `I`: an agent `u` who is
  unmatched in every stable matching of `I` may become unable to block a matching of `I'` against an
  acceptable partner `v` whose list dropped `u` solely because `rank_I(v, u) > R`.
  - **Counterexample (`TwoApproxLCSRI.lean`)**: `Papers.arxiv_2110_02555.rawTruncateCounterexample`
    is a well-formed 13-agent SRI instance with unique stable matching
    `rawTruncateUniqMatching` of minimum regret `3`, while `rawTruncateBadMatching` is stable in
    both the symmetrized raw truncation (`truncateAtRegret I I 3`) and the asymmetric raw
    truncation (`rawTruncateAsymm I 3`) yet is unstable in `I` (proved unconditionally in
    `Papers.arxiv_2110_02555.rawTruncate_counterexample_disproof` under standard Lean axioms).
  - **Repair (`MinRegret.lean`, `TwoApproxLCSRI.lean`)**: Using Gusfield–Irving Theorem 4.5.2 (the
    matched-agent set `A*` is invariant across all stable matchings), we first apply
    `cleanUnmatched I M₀` (for any stable matching `M₀` returned by Irving's algorithm) to empty the
    preference lists of all unmatched agents and delete any pair `{a, b}` of matched agents for
    which an unmatched agent `u` is preferred by `a` over `b` or by `b` over `a`, before truncating
    mutually to pairs with original rank `≤ R` via `truncateAtRegret`. The resulting polynomial-time
    construction `Papers.arxiv_2110_02555.minRegretInstance` satisfies the exact equivalence
    `Papers.arxiv_2110_02555.minRegretInstance_isStable_iff` (`M` is stable in
    `minRegretInstance I` iff `M` is a minimum-regret stable matching of `I`), and Theorem 9 is
    proved unconditionally in `Papers.arxiv_2110_02555.lcSriTwoApprox_spec` and
    `Papers.arxiv_2110_02555.computableInPolyTime_lcSriTwoApprox` using original-instance costs
    `lcCostMat I R`.

## Building and Verifying

```bash
lake build
lake exe module-system Papers.arxiv_2110_02555
lake exe axioms --module Papers.arxiv_2110_02555
lake exe runLinter --no-build
```

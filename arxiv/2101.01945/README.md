# Fine-Grained Complexity of Regular Path Queries (`arXiv:2101.01945`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Katrin Casel and Markus L. Schmid, *"Fine-Grained Complexity of Regular Path Queries"* (Logical Methods in Computer Science, Vol. 19, Issue 4, 2023).

## Source & Attribution

- **Title**: *Fine-Grained Complexity of Regular Path Queries*
- **Author(s)**: Katrin Casel, Markus L. Schmid
- **Copyright**: Copyright © 2023 Katrin Casel, Markus L. Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01945 (`arXiv:2101.01945v3`); DOI: https://doi.org/10.46298/lmcs-19(4:15)2023; Logical Methods in Computer Science, Volume 19, Issue 4 (November 27, 2023) lmcs:8625
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization models all algorithms, reductions, and enumerators on an explicit, deterministic Word-RAM model (`RAM.lean`, `RAMCompose.lean`, `RAMEnum.lean`, `RAMUndoLog.lean`, `WellFormedRAM.lean`) with logarithmic word-size bounds (`WordRAM.WordBounded`), concrete adjacency-list / CSR graph encodings (`Defs.lean`, `CSRHelpers.lean`), and explicit fine-grained complexity hypotheses (`FineGrained.lean`: `ComBMMHypothesis`, `TriangleHypothesis`, `BMMHypothesis`, `SBMMHypothesis`, `OVHypothesis`, `OMvHypothesis`). All 82 submodules are exported through the umbrella module `Papers/arxiv-2101.01945.lean` under `namespace Papers.arxiv_2101_01945`.

## Theorem Inventory

| Paper Reference | Formalized Declaration (`Papers.arxiv_2101_01945.*`) | Module | Summary |
| --- | --- | --- | --- |
| Lemma 1 | `reversalLemma` | `GraphTraversal.lean` | `O(|G|)` Word-RAM reversal of an adjacency-list `Σ`-graph (`reverseGraphRAM`). |
| Proposition 1 | `constructNFAProposition` | `ThompsonRAMSpec.lean` | `O(|q|)` Thompson NFA construction from a regular expression `q` with `≤ 2|q|` states and out-degree `≤ 2`. |
| Lemma 2 | `WellFormedRAM.makeWellFormedLemma` | `WellFormedRAM.lean` | `O(|D|)` Word-RAM construction of an isomorphic well-formed `AdjGraphDB` from a `LabeledGraphDB`. |
| Williams–Williams equivalence | `combBMM_iff_triangle` | `WilliamsWilliamsEq.lean` | Equivalence between combinatorial BMM (`ComBMMHypothesis`) and Triangle Detection (`TriangleHypothesis`) via `bmmOfTriangle` and `triangleOfBMM`. |
| Lemma 3 | `crossProductSizeLemma` | `ProductGraphRAMSpec.lean` | Product graph `G_{D, q}` has `O(|V_D| |q|)` vertices, `O(|D| |q|)` edges, and is constructed in `O(|D| |q|)` Word-RAM time. |
| Lemma 4 | `ProductGraph.reduceEvalToSTTCLemma` | `ProductGraph.lean` | Proves `(u, v) ∈ q(D)` if and only if `((u, p₀), (v, p_f))` is reachable in the product graph `G_{D, q}`. |
| Lemma 5 | `booleToCheckReduction` | `NonEnumCheckEquivSpec.lean` | `O(|D| + |q|)` Word-RAM reduction `RPQ-Boole → RPQ-Test`. |
| Lemma 6 | `checkToBooleReduction` | `NonEnumCheckEquivSpec.lean` | `O(|D| + |q|)` Word-RAM reduction `RPQ-Test → RPQ-Boole`. |
| Theorem 1 | `checkAndBooleEquivalentTheorem` | `NonEnumCheckEquivSpec.lean` | Equivalence of `RPQ-Test` and `RPQ-Boole` up to poly-linear time bounds (`PolyLinearBound`), and reduction from `RPQ-Witness`. |
| Theorem 2 | `ccCheckUpperBoundsTheorem` | `NonEnumCheckEquivSpec.lean` | `O(|D| |q|)` Word-RAM upper bounds for `RPQ-Test`, `RPQ-Boole`, and `RPQ-Witness`. |
| Theorem 3 | `ccCheckLowerOVBoundsTheorem` | `NonEnumCheckLowerOV.lean` | Conditional `OV` lower bounds (`|D|^{2 - ε} + |q|^2` and `|D|^2 + |q|^{2 - ε}`) for `RPQ-Test`, `RPQ-Boole`, and `RPQ-Witness` on sparse databases (`|E| ≤ 2|V|`). |
| Theorem 4 | `ccCheckLowerTriangleBoundsTheorem` | `NonEnumCheckLowerTri.lean` | Conditional `ComBMM` lower bounds (`|V_D|^{3 - ε} + |q|^{3 - ε}`) for `RPQ-Boole`, `RPQ-Test`, and `RPQ-Witness`. |
| Theorem 5 | `NonEnumEvalUpper.crossProductUpperBoundEvalTheorem` | `NonEnumEvalUpper.lean` | `O(|V_D| |D| |q|)` Word-RAM upper bounds for `RPQ-Eval` and `RPQ-Count`. |
| Theorem 6 | `NonEnumEvalBMM.bmmUpperBoundEvalTheorem` | `NonEnumEvalBMM.lean` | `O((|V_D| |q|)^ω)` Word-RAM upper bound for `RPQ-Eval` via recursive BMM-based transitive closure (`BMM` exponent `ω`). |
| Lemma 7 | `NonEnumEvalLowerBMM.bmmLowerBoundEvalLemma` | `NonEnumEvalLowerBMM.lean` | `O(|V_D|^ω f(|q|))` for `RPQ-Eval` implies `O(n^ω)` for `BMM`. |
| Theorem 7 | `NonEnumEvalLowerBMM.bmmLowerBoundEvalTheorem` | `NonEnumEvalLowerBMM.lean` | Conditional `ComBMM` lower bound `(|V_D| |D|)^{1 - ε} f(|q|)` for `RPQ-Eval`. |
| Lemma 8 | `NonEnumEvalLowerSBMM.sbmmLowerBoundEvalLemma` | `NonEnumEvalLowerSBMM.lean` | `O((|q(D)| + |D|)^ω f(|q|))` for `RPQ-Eval` implies `O((|A·B| + |A| + |B|)^ω)` for sparse BMM (`SBMM`). |
| Theorem 8 | `NonEnumEvalLowerSBMM.sbmmLowerBoundEvalTheorem` | `NonEnumEvalLowerSBMM.lean` | Conditional `SBMM` lower bound `(|q(D)| + |D|) f(|q|)` for `RPQ-Eval`. |
| Theorem 9 | `NonEnumEvalLowerBMM.ovLowerBoundCountTheorem` | `NonEnumEvalLowerBMM.lean` | Conditional `OV` lower bound `|D|^{2 - ε} f(|q|)` for `RPQ-Count`. |
| Theorem 10 | `crossProductEnumTheorem` | `EnumUpperDynamic.lean` | Dynamic sorted `RPQ-Enum` with `O(|D₀|)` preprocessing, `O(1)` worst-case updates, and `O(|D'| |q|)` delay (`crossProductDynEnum`). |
| Theorem 11 | `simpleEnumLowerBounds` | `EnumLowerSimple.lean` | Static conditional lower bounds (`OV`, `ComBMM`, `SBMM`) for `RPQ-Enum` preprocessing and delay trade-offs. |
| Theorem 12 | `enumOMvTriangleLowerBoundTheorem` | `EnumLowerDynamic.lean` | Dynamic conditional `OMv` and `ComBMM` lower bounds for exact `RPQ-Enum`. |
| Theorem 13 | `crossProductEnumSuperlinearPreprocTheorem` | `SuperlinearPreproc.lean` | Sorted `RPQ-Enum` with `O(|q|² Δ̄(D) log(Δ̄(D) |q|) |D|)` preprocessing and `O(|V_D|)` delay via Kosaraju SCC + capped heap DP + paced BFS. |
| Corollary 1 | `crossProductEnumSuperlinearPreprocCorollary` | `SuperlinearPreproc.lean` | Unsorted `RPQ-Enum` with `O(|q|² Δ̄(D) |D|)` preprocessing and `O(|V_D|)` delay. |
| Lemma 9 | `computeAppLemma` | `ApproxEnum.lean` | `O(|D| |q|)` Word-RAM algorithm computing a `q(D)`-approximation (`computeAppRAM`). |
| Theorem 14 | `apprEnumTheorem` | `ApproxEnum.lean` | Static `RPQ-ApprEnum` with `O(|D| |q|)` preprocessing and `O(1)` delay. |
| Theorem 15 | `simpleApprLowerBounds` | `EnumLowerDynamic.lean` | Dynamic conditional `OMv` and `ComBMM` lower bounds for `RPQ-ApprEnum`. |
| Lemma 10 | `RestrictedRPQAlt.alternationConstructionLemma` | `RestrictedRPQAlt.lean` | Closure of semi-sorted `RPQ-Enum` under finite alternation (`altJoinRAM`). |
| Theorem 16 | `RestrictedRPQBTRPQ.btrpqStarTheorem`, `RestrictedRPQBTRPQ.btrpqTheorem`, `RestrictedRPQBTRPQ.not_btrpqPlus_without_preproc` | `RestrictedRPQBTRPQ.lean` | Semi-sorted `RPQ-Enum(BTRPQ)` with `O(|V_D| + |q|)` preprocessing and `O(Δ(D))` delay (`O(|q|)` preprocessing for `BTRPQ*`), while `not_btrpqPlus_without_preproc` refutes Theorem 16's zero-preprocessing claim for `BTRPQ+`. |
| Theorem 17 | `RestrictedRPQSRPQ.srpqTheorem` | `RestrictedRPQSRPQ.lean` | Semi-sorted `RPQ-Enum(SRPQ)` with `O(|D| + |q|)` preprocessing and `O(Δ(D))` delay. |
| Theorem 18 | `RestrictedRPQEnum.restrictedRPQEnumTheorem`, `RestrictedRPQEnum.restrictedRPQEnumTheorem_paperBounds` | `RestrictedRPQEnum.lean` | Semi-sorted `RPQ-Enum(⋁(SRPQ ∪ BTRPQ))` with `O(|q|² |D|)` preprocessing and `O(|q|² Δ(D))` delay. |
| Theorem 19 | `RestrictedRPQSRPQ.shortRPQLowerBoundTheorem` | `RestrictedRPQSRPQ.lean` | Conditional `ComBMM` lower bound for `RPQ-Enum(SRPQ)` (via `qTwoA ∈ SRPQ`). |

## Formalization Notes

- **Triangle gadget boundary case (`n = 1`)**: In the Theorem 4 (`\label{CCCheckLowerTriangleBoundsTheorem}`) Triangle-to-`RPQ-Boole` construction (`NonEnumCheckLowerTriGadget.lean`), the arcs `(s', #, s_1)` and `(t_n, #, t')` are needed for all `n ≥ 1` (including `n = 1`, where the index range `1 ≤ i ≤ n - 1` is empty). Our definition `triDB` includes both boundary arcs unconditionally for every `n ≥ 1`, so `triDB_boole_iff` holds uniformly for all `n ≥ 1`.
- **Strict positivity of `ε > 0` in conditional lower bounds**: The lower-bound theorems (e.g., Theorems 3, 4, 7, 9, 11, 12, 15, 19) require strict `ε > 0`. The compiling witness `eps_zero_boundary_witness` in `EnumLowerSimple.lean` records the boundary behavior at `ε = 0`, where `|D| |q| ≤ |D|^2 + |q|^2` and `|V|^2 |q| ≤ |V|^3 + |q|^3` already hold unconditionally.
- **Refutation of zero-preprocessing for `BTRPQ+` (Theorem 16)**: In `RestrictedRPQBTRPQ.lean`, `not_btrpqPlus_without_preproc` refutes Theorem 16's zero-preprocessing claim for `BTRPQ+` in the CSR Word-RAM model, proving that no `RAMEnumerator` can enumerate `BTRPQ+` with `O(|q|)` preprocessing (independent of `|V_D|`) and `O(Δ(D))` delay. Meanwhile, `btrpqStarTheorem` proves `O(|q|)` preprocessing and `O(Δ(D))` delay for `BTRPQ*`, and `btrpqTheorem` proves `O(|V_D| + |q|)` preprocessing and `O(Δ(D))` delay for full `BTRPQ`.
- **Combinatorial algorithm classes**: Following the paper's formulation of combinatorial BMM and Triangle Detection hypotheses, theorems involving `ComBMMHypothesis 𝒞` are parameterized by an abstract class `𝒞 : Set WordRAM` explicitly closed under the concrete Word-RAM reduction wrappers used in each proof.
- **Library reuse**: All definitions, reductions, and proofs are self-contained inside `Papers/arxiv-2101.01945/` building directly on `Mathlib`.

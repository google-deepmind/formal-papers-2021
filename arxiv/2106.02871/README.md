# Discrete Fréchet Distance for Closed Curves (`arXiv:2106.02871`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Evgeniy Vodolazskiy, *Discrete Frechet distance for closed curves* (`arXiv:2106.02871`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Overview

For two finite sequences $U = (u_1, \dots, u_m)$ and $V = (v_1, \dots, v_n)$ in a pseudo-metric space $(M, d)$, the closed discrete Fréchet distance $\delta_{dcF}(U, V)$ is the minimum open discrete Fréchet distance $\delta_{dF}(S(U, s_u), S(V, s_v))$ over all cyclic shifts of $U$ and $V$. This package formalizes:

- Definitions of open discrete Fréchet distance (Definition 1), cyclic shifts (Definition 2), and closed discrete Fréchet distance (Definition 3) in an arbitrary pseudo-metric space.
- The doubled free-space diagram $D = \{0, \dots, 2m-1\} \times \{0, \dots, n-1\}$ (0-indexed), the directional step relation (`up`, `right`, `upright`) with modular wrap-around, and the exact bridge equivalence between $\delta_{dcF}(U, V) \le \delta$ and existence of an admissible monotone closed path.
- Dead-end cascade deletion (`delete` / `test`, Algorithm 1) tracked in `Cslib.Algorithms.Lean.TimeM`, its amortized $O(mn)$ cost bound, and Lemma 1 (`count > 0` iff a disjoint monotone closed path exists).
- The $O(mn \log mn)$ sorting-and-deletion algorithm (Algorithm 2, Theorem 1) reusing `Cslib.Algorithms.Lean.TimeM.mergeSort`, and the partition localization lemma (Lemma 2).
- $k$-chunk sorting (Definition 4) and its $O(n \log k)$ comparison and step-complexity bounds (Theorem 2), reusing deterministic linear-time selection (`Cslib.Query.select`) from `CslibFrontier`.
- The iterated-epoch $O(mn \log^* mn)$ algorithm (Algorithm 3), per-epoch $O(mn)$ bound (Lemma 3), total correctness and $O(mn \log^* mn)$ complexity (Theorem 3) reusing `Nat.logStar` / `Nat.twoTower` from `CslibFrontier`, plus the Section 5 two-epoch $O(mn \log \log mn)$ variant and concrete ground witnesses.

## Module Structure

All declarations live in `namespace Papers.arxiv_2106_02871` and are re-exported by `Papers/arxiv_2106_02871.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2106_02871/Defs.lean` | Couplings, open discrete Fréchet distance (Def. 1), cyclic shifts (Def. 2), closed discrete Fréchet distance (Def. 3), basic metric/invariance properties. |
| `Papers/arxiv_2106_02871/FreeSpace.lean` | Doubled grid `GridPt m n`, `upMove`/`rightMove`/`uprightMove`, exact partial inverses `downMove`/`leftMove`/`downleftMove`, `MonotoneClosedPath`, and the path-characterization bridge. |
| `Papers/arxiv_2106_02871/DeadEndDelete.lean` | `GridState`, Algorithm 1 (`delete`, `testAux`, `deleteList`), amortized $O(mn)$ cost, Lemma 1 (`pathExists_of_count_pos`, `count_pos_iff_exists_disjoint_path`), and Formalization Note 1 counterexample. |
| `Papers/arxiv_2106_02871/SimpleAlg.lean` | Grid enumeration `allGridPts`, descending entries `GridEntry`, Algorithm 2 (`mnlogmnAlg`), Theorem 1 (`mnlogmnAlg_correct`, `mnlogmnAlg_time_le`, `mnlogmnAlg_isBigO`), and Lemma 2 (`lrLemma_pos`, `lrLemma_zero`). |
| `Papers/arxiv_2106_02871/ChunkSort.lean` | Definition 4 (`IsKChunkSort`), query-complexity `kChunkSortQuery` and step-counted `kChunkSortTimeM` via BFPRT `select`, Theorem 2 (`kChunkSortTimeM_time_le`, `kChunkSortTimeM_time_le_mul_clog`, `kChunkSort_isBigO`). |
| `Papers/arxiv_2106_02871/OptimalAlg.lean` | `logStar`, Algorithm 3 (`logstarEpoch`, `logstarLoop`, `logstarAlg`), Lemma 3 (`logstarEpoch_time_le`), Theorem 3 (`logstarAlg_correct`, `logstarAlg_time_le`, `logstarAlg_time_le_logStar_mn`, `logstarAlg_isBigO`), Formalization Note 2 counterexamples, Section 5 `twoEpochAlg`, and concrete witnesses. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex` / `arXiv:2106.02871`) | Lean Declaration (`Papers.arxiv_2106_02871.*`) |
| :--- | :--- |
| Iterated logarithm $\log^*$ (`main.tex:176-182`) | `logStar` (`abbrev` for `Nat.logStar`), `logStar_two_mul_le`, `logStar_two_mul_le_two_mul` |
| Definition 1 (`main.tex:200-205`): Open discrete Fréchet distance $\delta_{dF}$ | `Coupling`, `couplingCost`, `discreteFrechetDist`, `isLeast_discreteFrechetDist`, `discreteFrechetDist_le_iff` |
| Definition 2 (`main.tex:212-216`): Cyclic shift $S(U, s)$ | `cyclicShift`, `cyclicShift_apply`, `cyclicShift_apply_eq_ite` |
| Definition 3 (`main.tex:221-227`): Closed discrete Fréchet distance $\delta_{dcF}$ | `closedDiscreteFrechetDist`, `isLeast_closedDiscreteFrechetDist`, `closedDiscreteFrechetDist_le_iff` |
| Section 3 (`main.tex:233-273`): Doubled free space & path characterization | `GridPt`, `upMove`, `rightMove`, `uprightMove`, `downMove`, `leftMove`, `downleftMove`, `MonotoneClosedPath`, `closedDiscreteFrechetDist_le_iff_exists_path`, `isLeast_closedDiscreteFrechetDist_pathCost` |
| Algorithm 1 (`algTestDelete`, `main.tex:410-430`): `delete` and `test` | `GridState`, `isDeadEnd`, `deleteAux`, `testAux`, `delete`, `deleteList`, `delete_spec`, `deleteList_spec` |
| Lemma 1 (`pathExistsLemma`, `main.tex:442-555`) | `pathExists_of_count_pos`, `count_pos_iff_exists_disjoint_path` |
| Algorithm 2 (`mnlogmnAlg`, `main.tex:559-576`) | `mnlogmnLoop`, `mnlogmnAlg`, `mnlogmnAlg_correct` |
| Theorem 1 (`mnlogmnTheorem`, `main.tex:578-588`): $O(mn \log mn)$ | `mnlogmnAlg_time_le`, `mnlogmnAlg_isBigO` |
| Lemma 2 (`LRLemma`, `main.tex:599-635`): Partition localization | `lrLemma_pos`, `lrLemma_zero` |
| Definition 4 (`kChunkSortDef`, `main.tex:638-650`): $k$-chunk-sort | `IsKChunkSort`, `isKChunkSort_one_of_perm`, `isKChunkSort_length_sorted` |
| Theorem 2 (`main.tex:669-686`): $O(n \log k)$ $k$-chunk-sort | `kChunkSortQuery`, `kChunkSortQuery_countQueries_le`, `kChunkSortTimeM`, `isKChunkSort_kChunkSortTimeM`, `kChunkSortTimeM_time_le`, `kChunkSortTimeM_time_le_mul_clog`, `kChunkSort_isBigO` |
| Algorithm 3 (`logstarAlg`, `main.tex:688-721`) | `ScanResult`, `deleteChunkUntilZero`, `scanChunks`, `logstarEpoch`, `logstarLoop`, `logstarAlg`, `EpochInv`, `logstarEpoch_spec` |
| Lemma 3 (`mnEpochLemma`, `main.tex:810-823`): $O(mn)$ per epoch | `logstarEpoch_time_le` |
| Theorem 3 (`main.tex:825-833`): $O(mn \log^* mn)$ | `logstarAlg_correct`, `logstarAlg_time_le`, `logstarAlg_time_le_logStar_mn`, `logstarAlg_isBigO` |
| Section 5 (`main.tex:840-843`): Two-epoch $O(mn \log \log mn)$ variant | `twoEpochAlg`, `twoEpochAlg_correct`, `twoEpochAlg_time_le` |
| Concrete ground witnesses | `witness_shifted_curves`, `witness_nontrivial_closed_dist` |

### Upstream Library Dependencies

- `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`)
- `Cslib.Algorithms.Lean.MergeSort.MergeSort` (`TimeM.mergeSort`, `TimeM.mergeSort_perm`, `TimeM.mergeSort_sorted`, `TimeM.mergeSort_time`)
- `Cslib.Algorithms.Lean.Query.{FreeM,Bounds,Sort.LEQuery}` (`FreeM`, `LEQuery`, `UpperBound`)
- `CslibFrontier.Foundations.Data.Nat.LogStar` (`Nat.logStar`, `Nat.twoTower`, `Nat.logStar_le_iff`, `Nat.logStar_of_two_le`)
- `CslibFrontier.Foundations.Data.Nat.CeilDiv` (`Nat.ceilDiv_le_iff`, `Nat.le_ceilDiv_mul`, `Nat.ceilDiv_mul_lt`)
- `CslibFrontier.Algorithms.Lean.Query.Select.{Defs,Correctness,Cost}` (`Cslib.Query.select`, `Cslib.Query.partition3`, `Cslib.Query.select_isOrderStatistic`, `Cslib.Query.select_countQueries_le`)

## Formalization Notes

During formalization of `arXiv:2106.02871`, three discrepancies in the displayed pseudocode / piecewise formulas were encountered: two edge-case boundary conditions required slight tightening to make the stated lemmas and algorithms hold unconditionally (both documented with compiling Lean counterexamples for the literal text and full proofs of the repaired versions), and one unread ghost variable convention was tracked explicitly:

1. **Boundary guard in `upright(i, j)` (`main.tex:263` vs. `main.tex:270-273`, `arXiv:2106.02871`)**:
   In the displayed piecewise formula at `main.tex:263`, the second branch of `upright(i, j)` is written as `(i - m + 1, 1)` for `i ≥ m, j = n` without the upper bound `i < 2m` (whereas the accompanying prose at `main.tex:270-273` clarifies that wrap-around applies only to destinations `(i', n+1)` with `m+1 ≤ i' ≤ 2m`, i.e., `i < 2m` before the diagonal step). Taking `main.tex:263` literally gives `upright(2m, n) = (m+1, 1)`, which creates a closed cycle inside `{m+1, ..., 2m} × {1, ..., n}` disjoint from `{1, ..., m} × {1}` and causes Lemma 1 (`pathExistsLemma`) to fail when `{1, ..., m} × {1}` is deleted. We formalize this counterexample on `m = 2, n = 2` in `Papers.arxiv_2106_02871.pathExistsLemma_false_for_literalUprightMove` (`DeadEndDelete.lean`) and adopt the intended guard `m ≤ i + 1 < 2m` (0-indexed) in `uprightMove` (`FreeSpace.lean`), under which Lemma 1 (`pathExists_of_count_pos`, `count_pos_iff_exists_disjoint_path`) and all downstream results hold unconditionally.

2. **Loop guard of Algorithm 3 (`main.tex:694` vs. `main.tex:805`, `arXiv:2106.02871`)**:
   Line 7 of Algorithm 3 (`main.tex:694`) writes the outer loop guard as `while (k < 2mn)` starting from `k ← 2` with update `k ← 2^k`. When `m = 1, n = 1` (`2mn = 2`), the guard `2 < 2` is false immediately; more generally, whenever `2mn` lies strictly above `k₁ ··· k_t` and at most `k_{t+1}` (for instance `m = 4, n = 2`, `2mn = 16`, where Epoch 1 with `k = 2` reduces `|B|` from `16` to `8`, Epoch 2 with `k = 4` reduces `|B|` from `8` to `2`, and then `k ← 2^4 = 16` fails `k < 16`), the loop terminates without ever reaching `|B_s| = 1` and returns no value. We formalize both counterexamples for arbitrary curves in any pseudo-metric space in `Papers.arxiv_2106_02871.literalLogstarAlg_none_of_one_one` and `Papers.arxiv_2106_02871.literalLogstarAlg_none_of_four_two` (`OptimalAlg.lean`). Continuing epochs until `|B_s| = 1` (matching `main.tex:805`, with `k` capped at `2mn` via `cappedTwoPow`) finishes within at most `Nat.logStar (2 * m * n)` epochs while preserving the exact per-epoch budget `|B| · ⌈log₂ k⌉ ≤ 4mn` (Lemma 3) and total $O(mn \log^* mn)$ complexity (Theorem 3).

3. **Ghost variable `R` in Algorithm 3 (`main.tex:711` vs. `main.tex:785`, `arXiv:2106.02871`)**:
   In Algorithm 3, `main.tex:711` writes `R ← B_{s+1} ... B_l` whereas the invariant proof at `main.tex:785` writes `R^{t+1} = B_{s+1} ... B_l R`. Because `R` is never read by the algorithm, `logstarEpoch` emits `newR = rest.flatten` and the proof tracks the full right suffix `newR ++ R` in `EpochInv`.

## Source & Attribution

- **Title**: *Discrete Frechet distance for closed curves*
- **Author(s)**: Evgeniy Vodolazskiy
- **Copyright**: Copyright © 2021 Evgeniy Vodolazskiy (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.02871 (`arXiv:2106.02871v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

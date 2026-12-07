# Boosting the Search Performance of B+-tree for Non-volatile Memory with Sentinels

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chongnan Ye and Chundong Wang, *Boosting the Search Performance of
B+-tree for Non-volatile Memory with Sentinels* (`arXiv:2106.00323`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Boosting the Search Performance of B+-tree for Non-volatile Memory with Sentinels*
- **Author(s)**: Chongnan Ye, Chundong Wang
- **Copyright**: Copyright © 2021 Chongnan Ye, Chundong Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00323 (`arXiv:2106.00323v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the Sentinel Array data structure, Algorithm 1 (*Search With Sentinel
Array*), its cache-line / read-amplification complexity analysis, crash-recovery reconstructability,
and integration into B+-tree search, insertion, deletion, and in-place value update operations from
Sections 1–3 and Section 4.3 of `arXiv:2106.00323`. Empirical hardware latency measurements
(FAST-FAIR, Circle-Tree, FP-Tree, and YCSB benchmarks in Section 4) and OS-level multi-threaded
locking experiments (Sections 3.3 and 4.2) are experimental evaluations outside the scope of
mathematical proof.

The formalization builds directly on upstream `CslibFrontier` carriers:

- `Cslib.DataStructure.BPlusTree` (`CslibFrontier.DataStructure.BPlusTree.{Basic,Lookup,Insert,Erase.Basic,Height}`)
  for well-formed B+-trees (`IsWF`, `SearchInvariant`, `lookup`, `insert`, `erase`, `height_le_log`);
- `List.IsSortedAssoc` and `Cslib.SortedAssoc` (`CslibFrontier.Foundations.Data.List.SortedAssoc{,.Scan}`)
  for strictly sorted KV-pair arrays and sorted linear scan;
- `Cslib.DataStructure.Paging.problem` (`CslibFrontier.DataStructure.Paging.Basic`) for cold-cache
  paging schedules and exact cache-miss cost accounting.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2106_00323/Defs.lean` | Cache-line count `⌈n / c⌉`, contiguous cache-line partitioning, minimum- and maximum-key Sentinel Arrays, strict monotonicity, and key-range bracketing. |
| `Papers/arxiv_2106_00323/Search.lean` | Literal Algorithm 1 (`alg:search`) loop, exact cache-line localization, single-line / sorted-scan / suffix search soundness and completeness, and dual max-sentinel search. |
| `Papers/arxiv_2106_00323/CacheModel.lean` | Disjoint sentinel/data cache-line address space, cold-cache paging optimality and compulsory-miss lower bound, trace-instrumented linear and sentinel searches, exact worst-case miss reduction, and concrete 512B, 2KB, and key-140 realizations. |
| `Papers/arxiv_2106_00323/BPlusTreeSentinel.lean` | `SentinelBPlusTree` augmenting `Cslib.DataStructure.BPlusTree` leaves, crash-recovery uniqueness, end-to-end search correctness and leaf miss bounds, prefix-invariant insert/erase maintenance, zero-write value updates, and a height-2 multi-leaf witness. |
| `Papers/arxiv_2106_00323.lean` | Umbrella module exporting all four components. |

## Correspondence to Source (`main.tex`, `arXiv:2106.00323`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2106_00323` |
| :--- | :--- |
| Monotonic cache-line key ranges & min/max sentinels (§1 L110–112, §3 L165) | `cacheLines_strictly_increasing`, `sentinelArray_isMin_of_cacheLine`, `maxSentinelArray_isMax_of_cacheLine`, `sentinelArray_pairwise_lt`, `maxSentinelArray_pairwise_lt`, `cacheLine_key_bounds`, `maxSentinel_lt_next_sentinel` |
| Algorithm 1: *Search With Sentinel Array* (`alg:search`, §3.1 L228–244) | `alg1Loop`, `alg1BeginIndex`, `alg1BeginIndex_eq`, `sentinelSearchLine`, `sentinelSearchLineSorted`, `sentinelSearchSuffix`, `alg1_locates_cacheLine`, `alg1_search_eq_lookup`, `alg1_search_eq_some_iff`, `alg1_searchSorted_eq_lookup`, `alg1_suffix_search_eq_lookup` |
| Dual maximum-key sentinel search (§1 L111) | `maxSentinelProbeLine`, `maxSentinelSearchLine`, `maxSentinel_locates_cacheLine`, `maxSentinelSearch_eq_lookup` |
| Cold-cache paging cost & compulsory-miss optimality (§1 L100–117, §3 L165) | `NodeCacheLine`, `coldCacheStates_valid`, `coldCacheStates_cost`, `le_scheduleCost_of_validSchedule`, `linearSearchWithTrace_fst`, `sentinelSearchWithTrace_fst_eq_lookup` |
| Cache-miss bounds & strict worst-case reduction (§3 L165) | `linearSearch_misses_of_getElem`, `linearSearch_worst_case_misses`, `sentinelSearch_misses_le`, `sentinelSearch_worst_case_misses`, `sentinelSearch_misses_eq_two_of_le_s`, `lineCount_add_one_lt_iff`, `sentinel_reduces_worst_case_misses` |
| 512B node (1 sentinel line), 2KB node (32 vs. 5 misses), Fig. 4 key 140 (4 vs. 2 misses) (§3 L165, §3.1 L226) | `paper_512B_node_analysis`, `paper_2KB_node_analysis`, `paper_fig4_example_key_140` |
| Crash-recovery reconstructability without flush/fence (§3 L167, §3.2 L248) | `SentinelBPlusTree.toBPlusTree_ofBPlusTree`, `SentinelBPlusTree.ofBPlusTree_consistent`, `SentinelBPlusTree.ofBPlusTree_toBPlusTree_eq`, `SentinelBPlusTree.crash_recovery_exact`, `SentinelBPlusTree.SentinelConsistent.eq_of_toBPlusTree_eq` |
| B+-tree leaf sentinel search & end-to-end miss/height bounds (§3.1 L226) | `SentinelBPlusTree.lookup_eq_bPlusTree_lookup`, `SentinelBPlusTree.lookup_eq_list_lookup`, `SentinelBPlusTree.lookup_eq_some_iff`, `SentinelBPlusTree.leafSearchTrace_misses_le` |
| Insert/erase maintenance & prefix invariance (§3.2 L248) | `SentinelBPlusTree.insert_isWF`, `SentinelBPlusTree.lookup_insert_self`, `SentinelBPlusTree.lookup_insert_of_ne`, `SentinelBPlusTree.erase_isWF`, `SentinelBPlusTree.lookup_erase_self`, `SentinelBPlusTree.lookup_erase_of_ne`, `sentinelArray_insert_prefix_eq`, `sentinelArray_erase_prefix_eq` |
| In-place value update leaves sentinels unchanged (§4.3 L356) | `SentinelBPlusTree.sentinelArray_updateLeafValue_eq`, `SentinelBPlusTree.updateValue_consistent` |
| Non-degenerate height-2 multi-leaf B+-tree witness | `nonvacuity_sentinelBPlusTree` |

## Formalization Notes

- **Loop upper bound in Algorithm 1 (`main.tex:235`)**: Algorithm 1 writes the loop bound as
  `i < n / count_in_line`. Interpreted mathematically over real numbers, `i < n / c` is equivalent
  to `i * c < n`, i.e., `i < ⌈n / c⌉ = lineCount c n`, which covers partially filled trailing cache
  lines and coincides with integer division `n / c` whenever `c ∣ n` (proved in
  `lineCount_eq_div_of_dvd`).
- **Scope boundary for empirical and systems sections**: The hardware performance measurements in
  Section 4 (FAST-FAIR, Circle-Tree, FP-Tree, and YCSB latency charts) and the OS-level shared
  node lock discussion in Section 3.3 are empirical/architectural evaluations rather than
  mathematical theorems; only their underlying algorithmic properties (e.g., that in-place value
  updates in Section 4.3 do not shift keys or alter sentinels) are formalized.

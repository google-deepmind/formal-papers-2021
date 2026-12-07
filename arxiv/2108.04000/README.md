# Efficient Algorithms for Collecting the Statistics of Large-Scale IP Address Data (`arXiv:2108.04000v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, data structures, sorting baselines,
sparse-matrix IPv4 memory-mapping algorithms (`TLMB` and `SSMB`), multi-computer parallelization
schemes, correctness theorems, and memory/time complexity bounds from Hui Liu, Yi Cao, Zehan Cai,
Hua Mao, and Jie Chen, *"Efficient algorithms for collecting the statistics of large-scale IP
address data"* (`arXiv:2108.04000v3`, *Computer Science and Information Systems*, Vol. 22, No. 3,
pp. 927–944, 2025).

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source of Hui Liu,
Yi Cao, Zehan Cai, Hua Mao, and Jie Chen, *"Efficient algorithms for collecting the statistics of
large-scale IP address data"*, `arXiv:2108.04000v3` (`ess.tex`), together with the corresponding
Lean 4 counterexample witnesses and amended theorems in `namespace Papers.arxiv_2108_04000`.

---

### 1. Base-255 vs. Base-256 Radix Coefficients in Algorithms 1 and 2

#### Source location

- **Algorithm 1 (TLMB, `ess.tex` line 179, Section 3.3.1)**:
  $$p = a \times 255 \times 255 + b \times 255$$
- **Algorithm 2 (SSMB, `ess.tex` line 231, Section 3.3.2)**:
  $$p = b \times 255 \times 255 + c \times 255 + d$$

#### Description of discrepancy

Each octet $a, b, c, d$ of an IPv4 address takes $256$ values in $\{0, 1, \dots, 255\}$
(`ess.tex` Section 3.2, line 164), and each memory block has length $256$ (`ess.tex` Section 3.3,
line 195). In Algorithms 1 and 2, the radix multipliers are printed as $255$ rather than $256$:

1. In Algorithm 1, $a \cdot 255^2 + b \cdot 255$ maps distinct leading-octet pairs
   $(a, b) = (0, 255)$ and $(a, b) = (1, 0)$ to the same index $65025$, and maps $(a, b) = (1, 3)$
   to $65025 + 765 = 65790 \ge 256 \times 256 = 65536$, exceeding the $256 \times 256$ first-layer
   block array (`ess.tex` line 176). Moreover, multiplying $b$ by $255$ leaves $254$ out of every
   $255$ indices unused when $a = 0$.
2. In Algorithm 2, $b \cdot 255^2 + c \cdot 255 + d$ maps $(b, c, d) = (0, 0, 255)$ and
   $(0, 1, 0)$ to the same slot $255$, and maps $(0, 255, 0)$ and $(1, 0, 0)$ to the same slot
   $65025$.

#### Lean 4 counterexample witnesses and repaired bijections

In `Papers.arxiv_2108_04000.IPv4AndMemory`:

- **Discrepancy witnesses**:
  - `tlmbPrintedBlockIdx` (`a.val * 255 * 255 + b.val * 255`),
    `tlmbPrintedBlockIdx_collision`, `not_injective_tlmbPrintedBlockIdx`, and
    `tlmbPrintedBlockIdx_exceeds_layer1`.
  - `ssmbPrintedSlotIdx` (`b.val * 255 * 255 + c.val * 255 + d.val`),
    `ssmbPrintedSlotIdx_collision_low`, `ssmbPrintedSlotIdx_collision_high`, and
    `not_injective_ssmbPrintedSlotIdx`.
- **Amended radix-256 index maps**:
  - `tlmbBlockIdx` ($a \cdot 256 + b \in \mathrm{Fin}\,(256 \cdot 256)$),
    `tlmbBlockIdx_injective`, `tlmbLayer1Equiv`, and `IPv4.equivBlockSlotLast`.
  - `ssmbSlotIdx` ($b \cdot 256^2 + c \cdot 256 + d \in \mathrm{Fin}\,(256^3)$),
    `ssmbSlotIdx_injective`, `ssmbSlotEquiv`, and `IPv4.equivFirstTail`.

---

### 2. Subset Filtering and Shared-Block Re-Initialization in Algorithm 2 (`SSMB`)

#### Source location

- **Algorithm 2 (SSMB, `ess.tex` lines 225–236, Section 3.3.2)**:
  Lines 227–236 nest `for j = 1 : q` with `if j == q` inside `for i = 1 : n`, incrementing the
  shared memory block at slot $p$ for every record $x_i$ without testing whether the first octet
  $a$ of $x_i$ belongs to the current subset $j$ and without re-zeroing the shared $128\text{ MiB}$
  memory block between subsets.

#### Description of discrepancy

The prose in Section 3.3.2 (`ess.tex` lines 213 and 242) explains that SSMB partitions IPv4
addresses into at most $256$ subsets according to the first octet $a$, re-initializes the single
$256^3$-slot shared memory block at the start of each subset's pass, counts the trailing three
octets $(b, c, d)$ for records in that subset, and updates the size-$k$ minimum heap after each
subset round traversal. Under the literal loop nesting printed in Algorithm 2, records from
different first-octet subsets accumulate into the same shared-block slot in a single pass: for
example, on the two-record stream $P = [1.0.0.0,\, 2.0.0.0]$ ($q = 2$), both distinct IPv4
addresses increment slot $0$ to count $2$ rather than $1$ each.

#### Lean 4 counterexample witness and repaired algorithm

In `Papers.arxiv_2108_04000.SSMB`:

- **Discrepancy witness**:
  - `ssmbPrintedInnerStep`, `ssmbPrintedPass`, and `ssmbPrintedPass_collision`.
- **Amended algorithm and correctness theorems**:
  - `ssmbCountStep`, `ssmbCountPass`, `ssmbCountPass_read`, `ssmbExtractPass`,
    `ssmbExtractAll_perm`, `ssmbRun`, `ssmbRun_correct`, and `ssmbRunSorted_correct`.

---

### 3. Section 3.4 Memory Formulas and Two-Variable Heap Complexity Bound

#### Source location

- **Section 3.4 (`ess.tex` lines 245 and 247, "Memory Use and Complexity Analysis")**:
  1. Line 245: *"The size of each memory block is $256 \times 8$ bytes... Assume that the number of
     the distinct first three parts of the IP addresses is $s$... Moreover, the memory size of the
     minimum heap is $(k + 8)$ bytes, where each tree node contains two attributes, that is, an IP
     address and the number of occurrences. The total size of the memory of the proposed method is
     approximately the sum of the three parts, that is, 128 MB, $s$ KB, and $(k + 8)$ bytes."*
  2. Lines 245 and 247: *"In addition, the computational complexity of constructing a minimum heap
     of size $k$ is $O(k \log k)$, where $k$ is the number of tree nodes in the heap. Consequently,
     the overall computational complexity of the proposed algorithm is $O(k \log k + n)$"* (and
     similarly $O(q(k \log k + n))$ for SSMB on line 247).

#### Description of discrepancies

1. **Second-layer block memory ($2s\text{ KiB}$ vs. $s\text{ KB}$)**:
   Each second-layer memory block contains $256$ elements of $8$ bytes each, i.e.,
   $256 \times 8 = 2048\text{ bytes} = 2\text{ KiB}$ (`blockBytes_eq`, `blockBytes_eq_two_kib`).
   Therefore, $s$ allocated second-layer memory blocks occupy $2048s\text{ bytes} = 2s\text{ KiB}$
   rather than $1024s\text{ bytes}$ ($s\text{ KiB}$).
2. **Minimum-heap byte size ($\ge 12k$ bytes vs. $k + 8$ bytes)**:
   Each of the $k$ nodes in the minimum heap stores an IPv4 address ($4$ bytes) and a $64$-bit
   occurrence count ($8$ bytes), requiring at least $12$ bytes per node ($16$ bytes with $64$-bit
   alignment), so $k$ nodes require at least $12k$ bytes ($16k$ bytes aligned), which strictly
   exceeds $k + 8$ for all $k \ge 2$.
3. **Heap maintenance cost across $m$ nonzero entries ($O(n + m \log k)$ vs. $O(k \log k + n)$)**:
   Constructing or extracting an initial size-$k$ binary heap of $k$ elements takes $O(k \log k)$
   operations (`heapBuildBy_steps_le`, `heapExtractDescBy_steps_le`), and for any fixed $k$ the
   overall TLMB pipeline runs in $O(n)$ steps (`tlmbTopK_isBigO_fixed_k`,
   `tlmbTopK_isBigO_k_log_k_add_n`). However, streaming $m = |\mathrm{distinctIPs}(P)|$ nonzero
   second-layer entries through a size-$k$ minimum heap takes $O(m \log k)$ comparison/swap steps
   in the worst case (`topKHeapRun_cost_le`, `tlmbTopK_steps_le`). When $k$ grows with $n$ while
   satisfying $k \ll n$ (for instance $k = \lfloor\sqrt{n}\rfloor$ with $m = n$ distinct IP
   addresses), $n \log \lfloor\sqrt{n}\rfloor$ is not $O(\lfloor\sqrt{n}\rfloor \log \lfloor\sqrt{n}\rfloor + n)$.

#### Lean 4 witnesses and amended statements

- **Second-layer memory (`Papers.arxiv_2108_04000.TLMB`)**:
  - Discrepancy witness: `tlmbLayer2PrintedBytes`, `tlmbLayer2_bytes_ne_printed`, and
    `tlmbLayer2_bytes_eq_two_mul_printed`.
  - Amended statement: `tlmbTableBytes_build` (`128 * 1024 ^ 2 + (distinctPrefixes P).card * 2048`)
    and `tlmbTableBytes_worst_case_le` (`≤ 128 * 1024 ^ 2 + 32 * 1024 ^ 3`).
- **Minimum-heap memory (`Papers.arxiv_2108_04000.MinHeap`)**:
  - Discrepancy witness and lower bound: `heapNodeMinBytes`, `heapNodeAlignedBytes`, and
    `heapBytes_gt_printed_of_two_le` (`k + 8 < 12 * k ∧ k + 8 < 16 * k` for all `k ≥ 2`).
- **Two-variable heap complexity (`Papers.arxiv_2108_04000.TLMB` and `Papers.arxiv_2108_04000.SSMB`)**:
  - Discrepancy witness: `tlmb_erratum_heap_not_isBigO`.
  - Amended bounds: `tlmbTopK_steps_le`, `tlmbTopK_steps_le_min`, `tlmbTopK_isBigO_fixed_k`,
    `tlmbTopK_isBigO_k_log_k_add_n`, `ssmbRun_steps_le`, `ssmbRun_isBigO_linear`, and
    `ssmbRun_isBigO_bounded`.

## Source & Attribution

- **Title**: *Efficient algorithms for collecting the statistics of large-scale IP address data*
- **Author(s)**: Hui Liu, Yi Cao, Zehan Cai, Hua Mao, and Jie Chen (`arXiv:2108.04000v3`;
  published in *Computer Science and Information Systems*, Vol. 22, No. 3, pp. 927–944, 2025)
- **Copyright**: Copyright © 2021–2025 Hui Liu, Yi Cao, Zehan Cai, Hua Mao, and Jie Chen,
  retained under the Creative Commons Attribution 4.0 International License (`CC BY 4.0`)
- **Source**: https://arxiv.org/abs/2108.04000 (`arXiv:2108.04000v3`); published article DOI:
  https://doi.org/10.2298/CSIS241201033L
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided
  "as-is" and "as-available" without representations or warranties of any kind, as set forth in
  Section 5 of the Creative Commons Attribution 4.0 International Public License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2108_04000.lean` and
  `Papers/arxiv_2108_04000/*.lean`) and companion documentation (`Papers/arxiv_2108_04000/README.md`)
  are an AI-generated mathematical adaptation and formal verification of the source paper
  `arXiv:2108.04000v3`. No endorsement by, or affiliation with, the original authors or copyright
  holders is implied.

## Mathematical Scope

All declarations in this formalization are placed in `namespace Papers.arxiv_2108_04000` and are
proved in standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems and zero open-conjecture assumptions.

The formalization covers Sections 1–4 of `ess.tex`:

1. **Classical comparison-sorting baselines (Section 2.1 and Table 1)**:
   - Executable comparison-counted Bubble Sort (unoptimized $(n - 1)$ passes and $n(n - 1)/2$
     comparisons, plus early-exit Bubble Sort), Insertion Sort, and Selection Sort, with sorting
     correctness (`List.Perm` and `List.Pairwise (· ≤ ·)`), inversion lower bounds, uniform
     permutation-average identities, and best-, average-, and worst-case `Asymptotics.IsTheta`
     bounds (`Θ(n)` best case for early-exit Bubble Sort and Insertion Sort; `Θ(n^2)` best case for
     Selection Sort and average/worst case for all three quadratic sorts).
   - Executable comparison- and step-counted Merge Sort, Heap Sort, and Quick Sort, with sorting
     correctness, Quick Sort's exact average-case recurrence and harmonic-number closed form, and
     best-, average-, and worst-case `Asymptotics.IsTheta` / `Asymptotics.IsBigO` bounds (`Θ(n log n)`
     best/average/worst for Merge Sort, `O(n log n)` best/average/worst for Heap Sort, `Θ(n log n)`
     best/average and `Θ(n^2)` worst for Quick Sort).
2. **IPv4 address space, 64-bit memory-block geometry, and top-$k$ specification (Sections 3.1, 3.2,
   and 3.3 intro)**:
   - 32-bit IPv4 carrier `IPv4` of four dotted-decimal octets in `Fin 256` (`card_ipv4 : Fintype.card IPv4 = 256 ^ 4`,
     `card_ipv4_eq_pow : Fintype.card IPv4 = 2 ^ 32`, `IPv4.equivProd`, `IPv4.equivFin32`,
     `IPv4.equivBitVec32`).
   - Collision-free radix-256 index bijections (`tlmbBlockIdx`, `tlmbLayer1Equiv`,
     `IPv4.equivBlockSlotLast`, `ssmbSlotIdx`, `ssmbSlotEquiv`, `IPv4.equivFirstTail`).
   - 64-bit memory block geometry (`wordBytes = 8`, `blockElems = 256`, `blockBytes = 2048 = 2 KiB`,
     `counterCapacity = 2 ^ 64`, `tlmbLayer1Bytes = 128 MiB`, `ssmbBlockBytes = 128 MiB`,
     `dense4DBytes = 32 GiB`, `fourLayerPreallocBytes`,
     `dense4DBytes_lt_fourLayerPreallocBytes`).
   - IP flow records (`IPFlowRecord`, `flowAddresses`), distinct IP and prefix sets (`distinctIPs`,
     `distinctPrefixes`, `distinctFirstOctets`, `ipCountPairs`), and top-$k$ specifications
     (`IsTopKIPs`, `IsSortedTopKIPs`, `exists_isSortedTopKIPs`).
3. **Array-backed binary minimum heap and bounded top-$k$ streaming (Sections 3.3.1, 3.3.2, 3.4,
   and 4.1)**:
   - Generic binary min-heap predicate `IsMinHeapBy`, root-minimum theorem `isMinHeapBy_root_le`,
     executable step-counted `siftUpBy`, `siftDownBy`, `heapPushBy`, `heapReplaceRootBy`,
     `heapPopMinBy`, `heapExtractAscBy`, `heapExtractDescBy`, and `heapBuildBy` with logarithmic
     and $O(n \log n)$ step bounds.
   - Bounded size-$k$ streaming selection `topKStep`, `topKHeapRun`, and `topKExtractSorted` with
     full correctness (`topKHeapRun_correct`, `topKHeapRun_one_eq_max`,
     `topKExtractSorted_correct`), $O(n \log k)$ step bound (`topKHeapRun_cost_le`), and two-stage
     partition-merge top-$k$ preservation (`isTopKPairs_partition_merge`).
4. **Two-Layer Memory Block (`TLMB`) algorithm, correctness, memory, and complexity (Sections 3.3.1
   and 3.4, Algorithm 1)**:
   - `TLMBTable`, `tlmbInit`, `tlmbRead`, `TLMBTable.IsWellFormed`, `tlmbStep`, `tlmbBuild`,
     `tlmbNonzeroEntries`, `tlmbTopK`, and `tlmbTopKSorted`.
   - Exact counting and top-$k$ correctness (`tlmbBuild_read_eq_count`, `tlmbBuild_layer2_length`,
     `tlmbNonzeroEntries_perm`, `tlmbTopK_correct`, `tlmbTopK_one_eq_max`,
     `tlmbTopKSorted_correct`).
   - Exact memory usage `128 MiB + 2s KiB` (`tlmbTableBytes_build`), worst-case bound
     `128 MiB + 32 GiB` (`tlmbTableBytes_worst_case_le`), linear counting complexity
     (`tlmbBuild_isBigO`, `tlmbBuild_scan_isBigO`), and overall operation bounds
     (`tlmbTopK_steps_le`, `tlmbTopK_steps_le_min`, `tlmbTopK_isBigO_fixed_k`,
     `tlmbTopK_isBigO_k_log_k_add_n`).
5. **Single Shared Memory Block (`SSMB`) and `IP Mapping` baseline (Sections 3.3.2, 3.4, and 4.1,
   Algorithm 2)**:
   - `SSMBBlock`, `ssmbZeroBlock`, `ssmbCountStep`, `ssmbCountPass`, `ssmbExtractPass`,
     `activeOctetsList`, `ssmbRun`, `ssmbRunSorted`, and `ipMappingRun`.
   - Exact counting and top-$k$ correctness (`ssmbCountPass_read`, `ssmbExtractPass_perm`,
     `ssmbExtractAll_perm`, `ssmbRun_correct`, `ssmbRunSorted_correct`, `ipMappingRun_correct`).
   - Constant `128 MiB` shared-block memory (`ssmbSharedBytes_eq`, `ssmbSharedBytes_isBigO_const`),
     counting complexity `q * n + q * 256^3` (`ssmbCountTotalSteps_eq`,
     `ssmbCountTotalSteps_isBigO_bounded`, `ssmbCountTotalSteps_isBigO_linear`), and overall SSMB
     step bounds (`ssmbRun_steps_le`, `ssmbRun_isBigO_linear`, `ssmbRun_isBigO_bounded`).
6. **Parallel TLMB/SSMB schemes, `Hash Mapping` baseline, and Table 2–4 benchmark bounds
   (Sections 1, 3.5, and 4)**:
   - Parallel TLMB across $2^r$ computers partitioning by the leading $r$ bits of the first octet
     (`tlmbNodeIdx`, `tlmbParallelLayer1Blocks_mul`, `tlmbParallelLayer1Blocks_two`,
     `tlmbParallelLayer2MaxBytes_mul`, `tlmbParallelLayer2MaxBytes_two`,
     `tlmbParallelMergedEntries_perm`, `tlmbParallelRun_correct`,
     `tlmbParallelTopKSorted_correct`).
   - Parallel SSMB across $q$ computers partitioning by active first octets
     (`ssmbCountTotalSteps_eq_mul_parallel`, `ssmbCountPass_filter_eq`, `ssmbParallelRun_correct`).
   - Collision-chained `Hash Mapping` baseline (`hashMappingRun`, `hashMappingRun_correct`,
     `hashMappingRunSorted_correct`), pigeonhole hash-collision theorems
     (`exists_hash_collision_of_lt_card`, `exists_hash_collision_ipv4`), worst-case quadratic
     single-bucket chaining cost (`chainBuildDistinct_steps`), and collision-free bijectivity of
     TLMB and SSMB indexing (`tlmb_indexing_collision_free`, `ssmb_indexing_collision_free`).
   - Table 2 synthetic dataset parameters (`SyntheticDatasetSpec`, `dataset1Spec`, `dataset2Spec`,
     `dataset3Spec`, `datasetSpecs_consistent`) and the theoretical memory ordering
     `SSMB ≤ TLMB < dense 4D preallocation` across all three synthetic datasets
     (`ssmb_le_tlmb_lt_dense4D_of_card_le`).

## Section-to-Module Mapping

| Paper Section (`ess.tex`) | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1 & Table 1 (quadratic sorts) | `Papers.arxiv_2108_04000.QuadraticSorts` | `bubbleSortUnopt`, `bubbleSortEarlyExit`, `insertionSortCounted`, `selectionSortCounted`, `bubbleSortUnopt_passes`, `bubbleSortUnopt_comparisons`, `bubbleSortEarlyExit_best_isTheta`, `bubbleSortEarlyExit_worst_isTheta`, `bubbleSortEarlyExit_avg_isTheta_sq`, `insertionSortCounted_best_isTheta`, `insertionSortCounted_worst_isTheta`, `insertionSortCounted_avg_isTheta_sq`, `selectionSortCounted_isTheta_sq` |
| Section 2.1 & Table 1 (log-linear sorts) | `Papers.arxiv_2108_04000.LogLinearSorts` | `mergeSortCounted`, `heapSortCounted`, `quickSortCounted`, `mergeSortCounted_isTheta`, `mergeSortCounted_avg_isTheta`, `heapSortCounted_isBigO`, `heapSortCounted_avg_isBigO`, `quickSortCounted_best_isTheta`, `quickSortCounted_avg_isTheta`, `quickSortCounted_worst_isTheta` |
| Sections 3.1, 3.2, and 3.3 intro | `Papers.arxiv_2108_04000.IPv4AndMemory` | `IPv4`, `card_ipv4`, `tlmbBlockIdx`, `tlmbLayer1Equiv`, `IPv4.equivBlockSlotLast`, `ssmbSlotIdx`, `ssmbSlotEquiv`, `IPv4.equivFirstTail`, `blockBytes_eq`, `tlmbLayer1Bytes_eq`, `ssmbBlockBytes_eq`, `dense4DBytes_eq`, `IsTopKIPs`, `IsSortedTopKIPs`, `exists_isSortedTopKIPs` |
| Sections 3.3.1, 3.3.2, 3.4, and 4.1 (binary min-heap & top-$k$ selection) | `Papers.arxiv_2108_04000.MinHeap` | `IsMinHeapBy`, `siftUpBy`, `siftDownBy`, `heapPushBy`, `heapReplaceRootBy`, `heapPopMinBy`, `heapExtractDescBy`, `topKStep`, `topKHeapRun`, `topKHeapRun_correct`, `topKHeapRun_one_eq_max`, `topKHeapRun_cost_le`, `isTopKPairs_partition_merge` |
| Sections 3.3.1 and 3.4 (`TLMB`, Algorithm 1) | `Papers.arxiv_2108_04000.TLMB` | `TLMBTable`, `tlmbBuild`, `tlmbBuild_read_eq_count`, `tlmbBuild_layer2_length`, `tlmbTopK`, `tlmbTopK_correct`, `tlmbTopK_one_eq_max`, `tlmbTopKSorted_correct`, `tlmbTableBytes_build`, `tlmbTableBytes_worst_case_le`, `tlmbTopK_steps_le`, `tlmbTopK_isBigO_fixed_k` |
| Sections 3.3.2, 3.4, and 4.1 (`SSMB`, Algorithm 2, `IP Mapping`) | `Papers.arxiv_2108_04000.SSMB` | `SSMBBlock`, `ssmbCountPass`, `ssmbCountPass_read`, `ssmbExtractPass_perm`, `ssmbRun`, `ssmbRun_correct`, `ssmbRunSorted_correct`, `ipMappingRun`, `ipMappingRun_correct`, `ssmbSharedBytes_eq`, `ssmbCountTotalSteps_eq`, `ssmbRun_steps_le`, `ssmbRun_isBigO_bounded` |
| Sections 1, 3.5, and 4 (parallel TLMB/SSMB, `Hash Mapping`, Tables 2–4) | `Papers.arxiv_2108_04000.ParallelAndBaselines` | `tlmbNodeIdx`, `tlmbParallelLayer1Blocks_two`, `tlmbParallelLayer2MaxBytes_two`, `tlmbParallelRun_correct`, `ssmbCountTotalSteps_eq_mul_parallel`, `ssmbParallelRun_correct`, `hashMappingRun_correct`, `exists_hash_collision_ipv4`, `chainBuildDistinct_steps`, `datasetSpecs_consistent`, `ssmb_le_tlmb_lt_dense4D_of_card_le` |
| Paper umbrella | `Papers.arxiv_2108_04000` | Re-exports all seven submodules |

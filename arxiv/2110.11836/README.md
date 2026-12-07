# The Geometry of Tree-Based Sorting (`arXiv:2110.11836`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Guy E. Blelloch and Magdalen Dobson, *The Geometry of Tree-Based Sorting* (`arXiv:2110.11836`). All declarations live inside `namespace Papers.arxiv_2110_11836` and are re-exported from `Papers.arxiv_2110_11836`.

## Source & Attribution

- **Title**: *The Geometry of Tree-Based Sorting*
- **Author(s)**: Guy Blelloch, Magdalen Dobson
- **Copyright**: Copyright (c) 2021 Guy E. Blelloch and Magdalen Dobson (`\Copyright{Guy E. Blelloch and Magdalen Dobson}`)
- **Source**: https://arxiv.org/abs/2110.11836 (`arXiv:2110.11836v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Declarations Reused

- **`Mathlib`**: `BinaryTree` (`Mathlib.Data.Tree.Basic`), `Equiv.Perm` (`Mathlib.GroupTheory.Perm.Basic`), `Real.logb`, `strictConcaveOn_log_Ioi` (`Mathlib.Analysis.SpecialFunctions.Log.Base`, `Mathlib.Analysis.Convex.SpecificFunctions.Basic`), `Finset.sort` (`Mathlib.Data.Finset.Sort`), `Nat.log`, `Nat.clog` (`Mathlib.Data.Nat.Log`).
- **`CslibFrontier`**: `Cslib.DataStructure.SearchTree.elements`, `Cslib.DataStructure.SearchTree.Ordered`, `Cslib.DataStructure.SearchTree.mem_elements_node`, `Cslib.DataStructure.SearchTree.card_elements` (`CslibFrontier.DataStructure.SearchTree.Basic`), and zipper/rotation frames `Cslib.DataStructure.SplayTree.Frame`, `plug`, `Focus`, `elements_plug_congr`, `ordered_plug_congr` (`CslibFrontier.DataStructure.SplayTree.Basic`).

## Module Organization

| Module | Summary |
| :--- | :--- |
| `Papers/arxiv_2110_11836.lean` | Public umbrella re-exporting all 19 submodules |
| `Papers/arxiv_2110_11836/TopTree.lean` | In-order traversal, ancestors, LCAs, top trees, hanging subtrees, `TopTreeTransform` |
| `Papers/arxiv_2110_11836/BSTModel.lean` | Unit-cost pointer BST model, `BSTExecution`, `optBSTCost`, linear top-tree reconfiguration |
| `Papers/arxiv_2110_11836/Arboral.lean` | Arborally satisfied sets, treaps, multi-treap congruence, `observation`, Demaine et al. BST simulation |
| `Papers/arxiv_2110_11836/TreeBasedSorting.lean` | BST mergesort, arboral mergesort (`thm: offlinealg`), BT partition sort, duality (`lem: btpartition`), `thm: offlineps`, `thm: dualoffline` |
| `Papers/arxiv_2110_11836/LogInterleave.lean` | Wilber's `ib`, log-interleave bound `lib`, `lem: equalsize`, `lem: ibcompare`, `thm: lib` |
| `Papers/arxiv_2110_11836/BitReversal.lean` | Block bit-reversal permutations and tight `Θ(lg lg n)` separation (`lem: regandlib`) |
| `Papers/arxiv_2110_11836/SplitJoinTree.lean` | Binary fork-join cost model (`ForkJoinCost`), order-independent split/join bound (`lem: mergesort`), median/span log bounds |
| `Papers/arxiv_2110_11836/FingerTree.lean` | Heterogeneous finger search tree core (`Tree23`, `NEFinger`), `minKey?`, `maxKey?`, `kth`, `TopTreeTransform` combinators |
| `Papers/arxiv_2110_11836/FingerTreePush.lean` | `O(1)` amortized / `O(lg n)` worst-case `pushLeft` and `pushRight` with top-tree tracking |
| `Papers/arxiv_2110_11836/FingerTreePop.lean` | `O(1)` amortized / `O(lg n)` worst-case `popLeft` and `popRight` with top-tree tracking |
| `Papers/arxiv_2110_11836/FingerTreeDemote.lean` | `demoteRight` and safe-digit promotion invariants for heterogeneous splits |
| `Papers/arxiv_2110_11836/FingerTreeRem.lean` | `demoteLeft`, `buildRightOfRem`, `buildLeftOfRem` |
| `Papers/arxiv_2110_11836/FingerTreeJoin.lean` | `app3` and rank-0 `NEFinger.join` (`O(lg(min + 1))` amortized, `O(lg(max + 1))` worst-case, top-tree witness) |
| `Papers/arxiv_2110_11836/FingerTreeSplitAux.lean` | Digit and `Tree23` split routines and split-result assembly |
| `Papers/arxiv_2110_11836/FingerTreeSplitStep.lean` | Inductive split-step invariant and frame `TopTreeTransform` lemmas |
| `Papers/arxiv_2110_11836/FingerTreeSplit.lean` | Rank-0 `NEFinger.split` (`O(lg(min + 1))` amortized, `O(lg n)` worst-case, top-tree witness) |
| `Papers/arxiv_2110_11836/SeqMergesort.lean` | Algorithm 2 (`seqMerge`), `lem: seqmerge`, `seqMergesort`, `lem: seqmergesort` |
| `Papers/arxiv_2110_11836/AdaptiveMerge.lean` | Algorithm 3 (`mergeHT`), `lem: mergecorrect`, `O(lg^2 n)` merge span, `mergeHT_bstMerge` |
| `Papers/arxiv_2110_11836/AdaptiveMergesort.lean` | `parallelMergesort`, `lem: mergespan`, `thm: mergesort`, `cor: offlinelib`, non-vacuity `Fin 4` witness |

## Paper-to-Lean Declaration Map

Every compiled definition, observation, lemma, theorem, corollary, and algorithm in `main.tex` is formalized 1:1 under `namespace Papers.arxiv_2110_11836`:

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2110_11836.*`) | Module |
| :--- | :--- | :--- |
| `thm: dualoffline` (`main.tex:228-230, 506`) | `TreeBasedSort`, `thm_dualoffline` (`≤ 136 * A.cost`) | `TreeBasedSorting.lean` |
| `thm: lib` (`main.tex:236-238, 538, 593-601`) | `thm_lib` (`ib π ≤ lib π ≤ 12 * log₂(log₂ n) * ib π`, `n ≥ 4`) | `LogInterleave.lean` |
| `thm: mergesort` (`main.tex:242-244, 743, 818-820`) | `parallelMergesort`, `thm_mergesort` (`work ≤ 202 * lib π`, `span ≤ 12330 * (log₂ n)^3`) | `AdaptiveMergesort.lean` |
| `cor: offlinelib` (`main.tex:248-250, 824-828`) | `cor_offlinelib` (`optBSTCost t₀ π ≤ 2197760 * lib π`, `n ≥ 2`) | `AdaptiveMergesort.lean` |
| `def: arborallysatisfiedset` (`main.tex:287-289`) | `inRect`, `IsArborallySatisfied` | `Arboral.lean` |
| `def: arboralalg` (`main.tex:295-297`) | `permGraph`, `OfflineArboralSat`, `OnlineArboralSat` | `Arboral.lean` |
| `def: bstmerge` (`main.tex:312-314`) | `IsBlockBoundary`, `BSTMerge`, `BSTMerge.cost` | `TreeBasedSorting.lean` |
| `def: bstmergesort` (`main.tex:316`) | `BSTMergesortSlice`, `BSTMergesort`, `BSTMergesortSlice.cost` | `TreeBasedSorting.lean` |
| `thm: offlinealg` (`main.tex:319-321, 458-460`) | `thm_offlinealg` (`optBSTCost t₀ π ≤ 136 * m.cost`, `n ≥ 2`) | `TreeBasedSorting.lean` |
| `algo: arboralmerge` (`main.tex:329-349`) | `arboralMerge`, `arboralMergesort` | `TreeBasedSorting.lean` |
| `def: treap` (`main.tex:379-381`) | `IsTreap`, `exists_treap_of_finset` | `Arboral.lean` |
| Left/right multi-treap priority (`main.tex:385-387`) | `minX`, `maxX`, `leftPriority`, `rightPriority` | `Arboral.lean` |
| `def: congruence` (`main.tex:391-393`) | `IsLeftCongruent`, `IsRightCongruent`, `IsDoublyCongruent` | `Arboral.lean` |
| `observation` (`main.tex:401-409`) | `observation`, `observation_addColumn_left`, `observation_addColumn_right` | `Arboral.lean` |
| `lem: arboralcorrectness` (`main.tex:413-454`) | `arboralMerge_correct`, `arboralMergesort_correct` | `TreeBasedSorting.lean` |
| `def: btpartition` (`main.tex:470-474`) | `TimeOrdered`, `IsTimeBlockBoundary`, `BTPartition`, `BTPartition.cost` | `TreeBasedSorting.lean` |
| `def: btpartitionsort` (`main.tex:476-479`) | `BTPartitionSortSlice`, `BTPartitionSort`, `BTPartitionSortSlice.cost` | `TreeBasedSorting.lean` |
| `thm: offlineps` (`main.tex:483-485, 501-505`) | `thm_offlineps` (`optBSTCost t₀ π ≤ 136 * p.cost`, `n ≥ 2`) | `TreeBasedSorting.lean` |
| `lem: btpartition` (`main.tex:489-499`) | `lem_btpartition` | `TreeBasedSorting.lean` |
| `def: lib` (`main.tex:529-531`) | `runLengths`, `libCost`, `libVertex`, `libTree`, `lib` | `LogInterleave.lean` |
| `lem: regandlib` (`main.tex:542-552`) | `bitRevPerm`, `blockBitReversalPerm`, `lem_regandlib` | `BitReversal.lean` |
| `lem: equalsize` (`main.tex:558-560`) | `sum_logb_le_equal_runs`, `sum_logb_eq_equal_runs_iff`, `libCost_le_equal_runs` | `LogInterleave.lean` |
| `lem: ibcompare` (`main.tex:565-589`) | `lem_ibcompare`, `ibcompare_general` | `LogInterleave.lean` |
| `algo: seqmerge` (`main.tex:613-641`) | `seqMergeLoop`, `seqMerge` | `SeqMergesort.lean` |
| `lem: seqmerge` (`main.tex:643-658`) | `lem_seqmerge` (`work + 2 Φ_out ≤ 2 Φ₁ + 2 Φ₂ + 76 * libCost`) | `SeqMergesort.lean` |
| `lem: seqmergesort` (`main.tex:662-676`) | `seqMergesort`, `lem_seqmergesort` (`≤ 76 * lib π`) | `SeqMergesort.lean` |
| `algo: merge` (`main.tex:709-738`) | `mergeHT` | `AdaptiveMerge.lean` |
| `lem: mergesort` (`main.tex:763-787`) | `SplitTree`, `JoinTree`, `lem_mergesort`, `lem_mergesort_potential`, `lem_mergesort_nat` | `SplitJoinTree.lean` |
| `lem: mergecorrect` (`main.tex:791-799`) | `lem_mergecorrect`, `mergeHT_bstMerge` | `AdaptiveMerge.lean` |
| `lem: mergespan` (`main.tex:806-814`) | `lem_mergespan` (`≤ 12330 * (log₂ n)^3`, `n ≥ 2`) | `AdaptiveMergesort.lean` |

## Modeling Conventions

- **Canonical static tree for `ib` and `lib`**: Following the paper's mergesort correspondence (`main.tex:515, 597, 669`), `ib π` and `lib π` are defined on the canonical balanced static binary tree `staticTreeOfPerm` built by recursively splitting `List.ofFn π` at `len / 2`. All general tree-level inequalities (`ibTree_le_libTree`, `libTree_le_of_threshold`, `seqMergesortTree_spec`, `parallelMergesortTree_spec`) are proved for arbitrary `StaticTree α` with distinct leaves.
- **Exact run count vs. switch count**: A non-empty labeled sequence with `S = switches l` switches consists of `S + 1` contiguous runs (`length_runLengths`). Accordingly, `libCost_le_equal_runs` (`lem: equalsize`) bounds `libCost l` by `(S + 1) * log₂(|l| / (S + 1) + 1)` with exact equality iff all runs have equal length, while `thm_lib` bounds `lib π ≤ 12 * log₂(log₂ n) * ib π` for all `n ≥ 4` (where `log₂(log₂ n) ≥ 1`).
- **Self-contained Demaine et al. simulation and heterogeneous finger search trees**: Rather than axiomatizing Demaine–Harmon–Iacono–Pătraşcu's arboral-to-BST theorem (`demaine_bst_of_arboral`, `Arboral.lean`) or Tarjan–Van Wyk's heterogeneous finger search tree (`FingerTree*.lean`), both are proved unconditionally from scratch under standard Lean axioms, with explicit concrete constants throughout and a non-degenerate `Fin 4` witness (`witness_main_theorems_fin4`) instantiating the main theorems jointly.
- **Empty-side guards in Algorithm 3 (`mergeHT`)**: When splitting `T₂` at the median `k` of `T₁` (`main.tex:801`) yields an empty `L₂` or `R₂`, `mergeSplitLeft` / `mergeSplitRight` skip the corresponding split of `T₁` / `I` (returning `(∅, T₁, 0)` or `(I, ∅, 0)`), realizing the implicit boundary conventions of `main.tex:726-729`.

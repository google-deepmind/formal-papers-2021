# Formalization of "A Linear Time Algorithm for Constructing Hierarchical Overlap Graphs"

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`) formalization of **A Linear Time Algorithm for Constructing
Hierarchical Overlap Graphs** (`arXiv:2102.12824`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, and zero `native_decide`. All
declarations reside in `namespace Papers.arxiv_2102_12824` and are exported via
`Papers/arxiv-2102.12824.lean`.

## Source & Attribution

- **Title**: *A Linear Time Algorithm for Constructing Hierarchical Overlap Graphs*
- **Author(s)**: Sangsoo Park, Sung Gwan Park, Bastien Cazaux, Kunsoo Park, Eric Rivals
- **Copyright**: Copyright (c) 2021 Sangsoo Park, Sung Gwan Park, Bastien Cazaux, Kunsoo Park, and Eric Rivals
- **Source**: https://arxiv.org/abs/2102.12824v2 (`arXiv:2102.12824v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Summary of Formalized Results

Every definition, equation, lemma, theorem, algorithm, and worked figure example in
`main.tex` is formalized 1-to-1:

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2102_12824` | Module |
| :--- | :--- | :--- |
| §2.1 Basic notation (`main.tex:120-121`) | `IsProperPrefix`, `IsProperSuffix`, `IsOverlap`, `IsLongestOverlap`, `totalLen`, `IsPrefixFree`, `IsSubstringFree` | `Defs.lean` |
| Definition 1: `Ov(P)` & `HOG(P)` (`main.tex:127-130`) | `ovSet`, `hogVertices`, `HierarchicalOverlapGraph`, `mkHierarchicalOverlapGraph`, `hog`, `hog_vertices`, `hog_treeGraph_adj`, `hog_failGraph_adj`, `hog_digraph_adj` | `Defs.lean` |
| Definition 2: `Ov^+(P)` & `EHOG(P)` (`main.tex:132-135`) | `ovPlusSet`, `ehogVertices`, `ehog`, `ehog_vertices`, `ehog_treeGraph_adj`, `ehog_failGraph_adj`, `hogVertices_subset_ehogVertices` | `Defs.lean` |
| Equation (1): `R(u)` (`main.tex:152-154`) | `properPrefixSet`, `mem_properPrefixSet_iff`, `properPrefixSet_eq_empty_of_isSubstringFree` | `FailurePath.lean` |
| Failure path `(v_0, …, v_l)` (`main.tex:157-159`) | `failurePath`, `failurePath_getElem_zero`, `failurePath_getElem_succ`, `failurePath_getLast`, `failurePath_length_strictAnti` | `FailurePath.lean` |
| Lemma 1 (`lem:overlapcondition`, `main.tex:161-164`) | `lemma_overlapCondition`, `lemma_overlapCondition_of_isSubstringFree`, `auxSet_zero_nonempty_iff_exists_longestOverlap` | `FailurePath.lean` |
| Auxiliary sets `I_k(m)` & Equation (2) (`eq:Ik`, `main.tex:168-180`) | `auxSet`, `card_auxSet_add_sum_inter`, `card_auxSet_zero_eq` | `FailurePath.lean` |
| Definition 3: `up(u)` (`main.tex:184-187`) | `up`, `up_nil`, `up_isSome_of_ne_nil`, `up_failurePath_eq_some_iff` | `FailurePath.lean` |
| Lemma 2 (`lem:caseanalysis`, `main.tex:198-201`) | `lemma_caseAnalysis` | `FailurePath.lean` |
| Theorem 1 (`thm:Ik`, `main.tex:234-237`) | `theorem_Ik`, `card_auxSet_zero_add_sum_up` | `FailurePath.lean` |
| Equation (3) (`eq:upborder`, `main.tex:243-246`) | `up_eq_take_maxBorderLen`, `up_take_eq_borderLen` | `FailurePath.lean` |
| Algorithm 1 (`alg:computehog`, `main.tex:251-280`) | `Alg1State`, `alg1WhileStep`, `alg1WhileLoop`, `alg1ForStep`, `alg1Run`, `buildHOGVertices`, `buildHOGVertices_eq_hogVertices`, `nearestMarkedPrefix`, `nearestMarkedSuffix`, `contractedHOG`, `contractedHOG_eq`, `buildHOG`, `buildHOG_eq_hog` | `Algorithm.lean` |
| Figure 1 worked example (`fig:hog`, `main.tex:96-101, 137`) | `fig1Patterns`, `fig1_witness` | `Algorithm.lean` |
| Figure 2 worked example (`fig:vpic`, `main.tex:189-194, 249, 284-294`) | `fig2Patterns`, `fig2_witness`, `fig2_wordram_witness` | `Algorithm.lean`, `Main.lean` |
| Theorem 2 (`main.tex:298-300`): `O(‖P‖)` time & space | `buildHOGCode`, `buildHOGProgram`, `encodeHOG`, `decodeHOG`, `length_encodeHOG_le`, `decodeHOG_encodeHOG`, `buildHOGCode_exec`, `buildHOGProgram_computesListInTime`, `buildHOGProgram_executesList`, `theorem_buildHOG_linear_time_space` | `WordRAM/*.lean`, `Main.lean` |

## Module Overview

- `Papers/arxiv-2102.12824.lean`: Top-level umbrella re-exporting all submodules.
- `Papers/arxiv-2102.12824/Defs.lean`: Strings, proper prefixes/suffixes, overlaps, longest overlaps,
  `Ov(P)`, `Ov^+(P)`, `HierarchicalOverlapGraph`, `hog` (Definition 1), and `ehog` (Definition 2).
- `Papers/arxiv-2102.12824/FailurePath.lean`: `R(u)` (Eq. 1), Aho–Corasick failure paths, Lemma 1,
  `I_k(m)` and Eq. (2), `up(u)` (Definition 3), Lemma 2, Theorem 1, and Eq. (3) connecting `up` to
  the KMP border array.
- `Papers/arxiv-2102.12824/Algorithm.lean`: Pure functional formalization of Algorithm 1 (`Build-HOG`)
  using explicit `Child(u)` finite sets, single-pass trie contraction (`contractedHOG_eq`),
  correctness (`buildHOG_eq_hog`), and concrete witnesses for Figures 1 and 2.
- `Papers/arxiv-2102.12824/WordRAM/Model.lean`: Word-RAM input instance `HOGInput`, contiguous
  linear-size workspace layout (`spaceBound`, `wordBound`, `buildHOGTime`), extended trie model
  `HTrie`, BFS queue specification (`bfs_queue_spec`), bottom-up `|R(u)|` model (`rCardModel_spec`),
  and state-level `up(u)` characterization (`stateUp_eq_of_borderLen`).
- `Papers/arxiv-2102.12824/WordRAM/Codec.lean`: Phase 6 BFS contraction model (`ContractState`,
  `contractStep`, `contractLoop`), flat output encoding `encodeHOG` (`≤ 4‖P‖ + 5` words), and
  lossless decoder `decodeHOG` (`decodeHOG_encodeHOG`).
- `Papers/arxiv-2102.12824/WordRAM/Code.lean`: Concrete 36-register Word-RAM implementation
  `buildHOGCode` and halted program `buildHOGProgram` across all 6 phases (setup/clear, trie build,
  BFS failure links, bottom-up `|R(u)|` + KMP `up(u)`, Algorithm 1 marking, BFS contraction/emit).
- `Papers/arxiv-2102.12824/WordRAM/Mem.lean`: Unified workspace memory invariant `HOGMem`,
  region-disjointness helpers (`HOGInput.regBase`, `HOGInput.reg_ne`), single-cell framing lemmas,
  and Phase 1 execution proof (`exec_hogSetupAndClear`).
- `Papers/arxiv-2102.12824/WordRAM/Proof1.lean`: Machine-checked execution proofs for Phase 2
  (`exec_hogBuildTrie`) and Phase 3 (`exec_hogBfsBuild`).
- `Papers/arxiv-2102.12824/WordRAM/Proof2.lean`: Machine-checked execution proofs for Phase 4a
  (`exec_hogComputeRCard`) and Phase 4b (`exec_hogComputeUp`, with amortized KMP potential `10 * k`).
- `Papers/arxiv-2102.12824/WordRAM/Proof3.lean`: Machine-checked execution proofs for Phase 5
  (`exec_hogMark`) and Phase 6 (`exec_hogContractAndEmit`).
- `Papers/arxiv-2102.12824/Main.lean`: End-to-end composition proving `buildHOGCode_exec`,
  `buildHOGProgram_computesListInTime`, `buildHOGProgram_executesList`, Theorem 2
  (`theorem_buildHOG_linear_time_space`, with explicit constants `C_time = 160 * σ + 1060` and
  `C_space = 4 * σ + 46`), and concrete Word-RAM witness `fig2_wordram_witness` (`σ = 4`, `w = 16`).

## Reused Upstream Declarations

This formalization builds directly on canonical `Mathlib` and `CslibFrontier` libraries without
duplicating upstream machinery:

- **`CslibFrontier.Algorithms.Lean.AhoCorasick.Basic`**: `IsNode`, `isNode_nil`, `isNode_of_mem`,
  `isNode_take`, `failure`, `failure_spec`, `length_failure_lt`, `eq_failure_iff`.
- **`CslibFrontier.Algorithms.Lean.KMP.{Basic,Search}`**: `borderLen`, `borderLen_one`,
  `borderLen_lt`, `borderLen_succ`, `IsBorder`, `IsPrefixTableFor`, `IsDecreasingTable`, `advance`,
  `advance_eq_nextLen`.
- **`CslibFrontier.Algorithms.WordRAM.AhoCorasick.{TrieModel,BFSCorrect}`**: `PTrie`, `PBFS`,
  `TreeInv`, `RootLoopInv`, `InnerLoopInv`, `BFSInv`, `encodePatterns`, `length_encodePatterns`,
  `build_trie_spec`, `trie_char_pos_iff`, `stepChar_spec`, `insertChars_spec`, `build_bfs_spec`,
  `rootStep_spec`, `innerStep_spec`, `outerStep_spec`, `bfsInv_rootLoop`, `qTail_lt_numStates`,
  `depth_le_self`.
- **`CslibFrontier.Computability.WordRAM.*`**: `Code`, `Program`, `Data`, `State`, `Fits`, `Exec`,
  `ExecWithin`, `Runs`, `Runs.exists_footprints`, `Modifies`, `Block`, `Block.HoldsList`,
  `outputList`, `ComputesListInTime`, `zeroFill_exec`, `WP.exists_execWithin`, `wram_exec`,
  `wram_simp`.
- **`Mathlib`**: `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), `Finset`, `List`, and standard
  big-operator / arithmetic APIs.

## Implementation Notes

- **Standing substring-free hypothesis (Section 3, `main.tex:148`)**: Lemma 1 (`lem:overlapcondition`)
  holds under Section 3's standing assumption that no string in `P` is a substring of another
  (`lemma_overlapCondition_of_isSubstringFree`), and in fact under the weaker prefix-free hypothesis
  `IsPrefixFree P` (`lemma_overlapCondition`). Every subsequent result — the existential overlap
  criterion `auxSet_zero_nonempty_iff_exists_longestOverlap`, Lemma 2, Theorem 1, Algorithm 1
  (`buildHOG_eq_hog`), and Theorem 2 (`theorem_buildHOG_linear_time_space`) — is proved
  unconditionally for arbitrary finite collections `P` (including collections with proper prefixes,
  substrings, or duplicate strings).
- **Word-RAM `childSum` accumulator & lossless `HOG(P)` encoding**: In `Algorithm.lean`, Algorithm 1
  is formalized verbatim with explicit `Child(u)` finite sets; in `WordRAM/`, Phase 5 implements the
  exact same recurrence in `O(1)` time per failure-path step via an integer accumulator `childSum[u]`
  cleared as each node is visited. Phase 6 contracts unmarked trie states in a single BFS pass and
  emits a compact `1 + 4|V| ≤ 4‖P‖ + 5` word array (`encodeHOG`) storing `(parentId, failId, patIdx,
  depth)` per marked vertex, proved losslessly decodable (`decodeHOG_encodeHOG`) to the exact graph
  `hog P` from Definition 1.
- **No source discrepancies**: Every compiled statement in `main.tex`
  matches its formal statement verbatim.

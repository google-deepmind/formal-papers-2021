# `arxiv-2104.02999`: A Cycle Joining Construction of the Prefer-Max De Bruijn Sequence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record two minor typographical length discrepancies noted during the Lean 4
formalization of Gal Amram, Amir Rubin, and Gera Weiss, *"A Cycle Joining Construction of the
Prefer-Max De Bruijn Sequence"* (`arXiv:2104.02999v1`).

### 1. Exponent in Corollary 9 (`cor:Dnk-ends-in-k-1`)

- **Source location**: `Cycle-joining.tex`, line 685 (Corollary 9, `arXiv:2104.02999v1`).
- **Source statement**: "$D(n,k)$ ends in $(k-1)0^n$."
- **Note**: The word $(k-1)0^n$ has length $n + 1$, whereas every element of $D(n, k)$ is
  an $n$-word in $[k]^n$. As the proof on line 688 states, the final word of $D(n, k)$ is
  $(k-1)0^{n-1}$ (length $n$).
- **Formalization & counterexample**:
  - Counterexample at $n = 3, k = 3$: `Papers.arxiv_2104_02999.erratum_cor_Dnk_ends_in_k_1`
    (in `Papers/arxiv_2104_02999/FKMWordCombinatorics.lean`) proves that `[2] ++ replicate 3 0`
    has length `4 ≠ 3`, while the final vertex of `cycleJoiningSeq 3 3` is `[2, 0, 0]`.
  - Amended statement: `Papers.arxiv_2104_02999.cycleJoiningSeq_getLast` (in
    `Papers/arxiv_2104_02999/CycleJoining.lean`) proves that the final vertex of
    `cycleJoiningSeq n k hn hk` is `(k - 1) :: replicate (n - 1) 0` for all $1 \le n$ and
    $1 \le k$.

### 2. Exponent in the Domain of $\mathit{next}$ in Section 4.3

- **Source location**: `Cycle-joining.tex`, line 1107 (Section 4.3, `arXiv:2104.02999v1`).
- **Source statement**: "For $n,k>0$, let $\mathit{next}:[k]^n\setminus \{0(k{-}1)^n\}\rightarrow[k]^n$..."
- **Note**: The word $0(k-1)^n$ has length $n + 1$ and is not in $[k]^n$; the terminal word
  of $\mathsf{rev\_Pmin}(n, k)$ (the symbol-wise complement of $(k-1)0^{n-1}$) is
  $0(k-1)^{n-1} \in [k]^n$, where the shift rule for $\mathsf{rev\_Pmin}(n, k)$ terminates.
- **Formalization & counterexample**:
  - Counterexample at $n = 3, k = 3$: `Papers.arxiv_2104_02999.erratum_fkm_next_domain` (in
    `Papers/arxiv_2104_02999/FKMWordCombinatorics.lean`) proves that `0 :: replicate 3 2` has
    length `4 ≠ 3`, while the final vertex of `revPrefMin 3 3` is `[0, 2, 2]`.
  - Amended definition and statement: `Papers.arxiv_2104_02999.revPrefMinNext` and
    `Papers.arxiv_2104_02999.revPrefMinNext_shift_rule` (in
    `Papers/arxiv_2104_02999/FKMTheorem.lean`) formalize $\mathit{next}$ as a shift rule on all
    vertices except `0 :: replicate (n - 1) (k - 1)`.

## Source & Attribution

- **Title**: *A Cycle Joining Construction of the Prefer-Max De Bruijn Sequence*
- **Author(s)**: Gal Amram, Amir Rubin, Gera Weiss
- **Copyright**: Copyright © 2021 Gal Amram, Amir Rubin, Gera Weiss (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.02999 (`arXiv:2104.02999v1`); arXiv cs.DM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers Sections 2–4 of `arXiv:2104.02999v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- greedy prefer-max (`Pmax`), prefer-min (`Pmin`), and their reversals (`rev_Pmax`, `rev_Pmin`),
  together with complementation and reversal dualities, uniqueness characterizations, and
  Examples 1–2;
- co-lexicographic key-words, cycle decomposition (Definition 4, Example 5), the cycle-joining
  construction `D(n, k)` (Definition 6, Theorem 8), its terminal word (Corollary 9), and the
  `n = 1` natural-order characterization;
- the progression property (Proposition 11, Lemmas 12–14), alphabet-extension prefix stability,
  and the infinite De Bruijn sequence `D(n)` (Theorem 10);
- the parenthesis property (Corollary 15) and `t`-embedding nesting structure (Section 3.3:
  Definition 16, Lemmas 17–18, Corollary 19);
- reverse ordering (Proposition 21), equivalence `D(n, k) = rev_Pmax(n, k)` (Theorem 20), and
  Figure 1 / Example 7 (`D(3, 2)` and `D(3, 3)`);
- the onion theorem (Theorem 22), finite and infinite `rev_Pmax` shift rules (Theorems 23–24),
  and the shift-rule proof of the FKM theorem (Theorem 3) equating `Pmin(n, k)` with the
  concatenation of dividing Lyndon words.

Two minor exponent discrepancies in `arXiv:2104.02999v1` are documented with compiling
`(n = 3, k = 3)` counterexamples and amended statements in `## Formalization Notes`.

## Module Structure

| Paper Section | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (Preliminaries, Examples 1–2) | `Papers/arxiv_2104_02999/Preliminaries.lean` | `prefMax`, `prefMin`, `revPrefMax`, `revPrefMin`, `eq_revPrefMax_of_isDeBruijnSeq`, `exmpPrefMax_3_3`, `exmpPrefMin_3_3`, `exmpRevPrefMax_3_3`, `exmpRevPrefMin_3_3` |
| Section 4.3 (Lyndon roots & repetition order) | `Papers/arxiv_2104_02999/LyndonRoots.lean` | `repeatList`, `existsUnique_lyndon_rotate_repeatList`, `repeatList_lt_repeatList_of_isLyndon` |
| Sections 3.1–3.2 (Key-words, Definition 4, Example 5, Lemma 12) | `Papers/arxiv_2104_02999/KeyWordsAndCycles.lean` | `IsKeyWord`, `isKeyWord_decrease_by_one`, `firstOfKey`, `lastOfKey`, `cycleOfKey`, `keyWordList`, `keyAt`, `cycleAt`, `exmpCycle_002012` |
| Sections 3.1–3.2 (Definition 6, Theorem 8, Corollary 9, `n = 1` order) | `Papers/arxiv_2104_02999/CycleJoining.lean` | `insertAfter`, `predOfKey`, `cycleJoiningStage`, `cycleJoiningSeq`, `cycleJoiningSeq_isDeBruijnSeq`, `cycleJoiningSeq_getLast`, `listLt_cycleJoiningSeq_one_iff`, `cycleJoiningSeq_one` |
| Section 3.2 (Proposition 11, Lemmas 13–14, Theorem 10) | `Papers/arxiv_2104_02999/InfiniteCycleJoining.lean` | `listLt_suffix_zeros`, `cycleAt_lt_of_suffix_eq`, `firstOfKey_strictMono`, `map_castSuccVertex_cycleJoiningSeq_prefix`, `infCycleJoining`, `infCycleJoining_isInfDeBruijnSeq` |
| Section 3.3 (Corollary 15, Definition 16, Lemmas 17–18, Corollary 19) | `Papers/arxiv_2104_02999/NestingStructure.lean` | `parenthesis_property`, `IsCycleEmbedded`, `IsImmediatelyEmbedded`, `IsTEmbedded`, `keyAt_of_listSucc_last_first`, `keyAt_and_suffix_of_immediatelyEmbedded`, `keyAt_of_isTEmbedded` |
| Section 3.4 (Theorem 20, Proposition 21, Figure 1, Example 7) | `Papers/arxiv_2104_02999/PreferMaxCorrectness.lean` | `reverse_rule`, `cycleJoiningSeq_eq_revPrefMax`, `exmpConstruction_3_3`, `exmpConstruction_3_2`, `exmpConstruction_3_2_prefix` |
| Section 4.2 (Shift rule on cycle joining & infinite sequence) | `Papers/arxiv_2104_02999/CycleJoiningShiftRule.lean` | `IsLastOfCycle`, `cycleJoiningSucc`, `infCycleJoiningSucc`, `listSucc_cycleJoiningSeq_cycleJoiningSucc`, `infCycleJoining_succ` |
| Sections 4.1–4.2 (Theorem 22 & Theorems 23–24) | `Papers/arxiv_2104_02999/OnionAndShiftRule.lean` | `infRevPrefMax`, `infRevPrefMax_eq_infCycleJoining`, `infRevPrefMax_isInfDeBruijnSeq`, `revPrefMaxSucc`, `revPrefMax_shift_rule`, `listSucc_revPrefMax_iff`, `infRevPrefMax_succ` |
| Section 4.3 (Dividing Lyndon words & formalization notes witnesses) | `Papers/arxiv_2104_02999/FKMWordCombinatorics.lean` | `lyndonDividingList`, `fkmWord`, `fkmCycleVertices`, `fkmCycleVertices_isDeBruijnSeq`, `erratum_cor_Dnk_ends_in_k_1`, `erratum_fkm_next_domain` |
| Section 4.3 (Theorem 3 FKM theorem via shift rule) | `Papers/arxiv_2104_02999/FKMTheorem.lean` | `revPrefMinNext`, `prefMinNextInv`, `prefMin_eq_fkmCycleVertices`, `map_getLast_prefMin_eq_fkmWord`, `prefMin_deBruijnVerticesToWord_eq_fkmWord` |
| Entrypoint | `Papers/arxiv_2104_02999.lean` | Re-exports all formalized modules for `arXiv:2104.02999v1` |

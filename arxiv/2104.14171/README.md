# Parameterized String Equations (`arXiv:2104.14171`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Parameterized String Equations* by Laurent Bulteau,
Michael R. Fellows, Christian Komusiewicz, and Frances Rosamond (`arXiv:2104.14171`).

## Source & Attribution

- **Title**: *Parameterized String Equations*
- **Author(s)**: Laurent Bulteau, Michael R. Fellows, Christian Komusiewicz, Frances Rosamond
- **Copyright**: Copyright (c) 2021 Laurent Bulteau, Michael R. Fellows, Christian Komusiewicz, Frances Rosamond
- **Source**: https://arxiv.org/abs/2104.14171 (`arXiv:2104.14171v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

Entrypoint: [`Papers/arxiv_2104_14171.lean`](Papers/arxiv_2104_14171/) (`namespace Papers.arxiv_2104_14171`).

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2104_14171.Defs` | Core types (`StringEquation`, `StringEquationsSystem`, `StringEquationsWithDeletionsInstance`), canonical binary encodings, parameters (`t`, `r`, `c`, `k`, `d`), satisfaction semantics (`StringEquations`, `StringEquationsEmptyBlocks`, `StringEquationsWithDeletions`), structural predicates (`IsDuplicateFree`, `HasNoJokers`, `HasUniqueTarget`, `HasOnlyBorderBlocks`, `HasWeakOnlyBorderBlocks`, `IsAllButOneSize2`), subtype-to-ambient hardness transfer, `NP` membership, and Figure 1 witness. |
| `Papers.arxiv_2104_14171.ConstantBlocks` | Proposition 1 (`prop:XP`) and Proposition 2 (`prop:del+k-XP`). |
| `Papers.arxiv_2104_14171.ConstantBlocksHardness` | Theorem 3 (`prop:del-hard-k=1`, all three parts) via reductions from `LongestCommonSubsequence`. |
| `Papers.arxiv_2104_14171.ConstantBlocksRC` | Proposition 4 (`prop:del-rc-XP`). |
| `Papers.arxiv_2104_14171.CliqueHelpers` | Shared `Clique` normalization helpers and Theorem 5 (`prop:W-hard-1eq`). |
| `Papers.arxiv_2104_14171.ConstantEquations` | Theorem 6 (`prop:W-hard-2eq`). |
| `Papers.arxiv_2104_14171.ConstantEquationsEmptyPoly`, `ConstantEquationsEmptyWall`, `ConstantEquationsEmpty` | Counterexample to the literal 2-block `Φ₁ Φ₂` gadget (`main.tex:454-482`) and Theorem 7 (`prop:W-hard-2eq-emptyBlocks`) via the repaired reversal-wall reduction. |
| `Papers.arxiv_2104_14171.ConstantSizesBorderPoly`, `ConstantSizesBorder` | Counterexample to the weak reading of `main.tex:514` (`weakBorderBlocks_counterexample`) and Proposition 8 (`prop:P-border-blocks`, `prop:P-size2`) via polynomial-time reduction to `2-SAT`. |
| `Papers.arxiv_2104_14171.ConstantSizesThm9` | Theorem 9 (`prop:W-hard-size3`) via reduction from `MulticoloredClique`. |
| `Papers.arxiv_2104_14171.ConstantSizesThm10` | Claim 11 (`claim:leftrightparts`), Theorem 10 (`prop:W-hard-all-but-one-size2`), and the `weakBorderBlocks_wHard` corollary. |

## Formalized Results

Every compiled mathematical claim in `arXiv:2104.14171` is formalized below:

| Paper Reference | Formalized Declaration(s) | Summary |
| --- | --- | --- |
| §1–§2 (`NP`, `k ≤ r c`, Fig. 1) | `StringEquations_mem_NP`, `StringEquationsEmptyBlocks_mem_NP`, `StringEquationsWithDeletions_mem_NP`, `StringEquationsSystem.numBlocks_le_mul`, `fig1System_mem_StringEquations` | `NP` membership of all three problem variants, parameter inequality `k ≤ r · c`, and Figure 1 example witness. |
| Proposition 1 (`prop:XP`) | `prop_1_StringEquations_mem_XP`, `prop_1_StringEquations_time_t_pow_2k` | `StringEquations` is solvable in `O*(t^{2k})` time and lies in `XP` parameterized by `k`. |
| Proposition 2 (`prop:del+k-XP`) | `prop_2_StringEquationsWithDeletions_mem_XP_numBlocks_add_deletions` | `StringEquationsWithDeletions` lies in `XP` parameterized by `k + d`. |
| Theorem 3 (`prop:del-hard-k=1`) | `thm_3a_StringEquationsWithDeletions_k1_npHard`, `thm_3b_StringEquationsWithDeletions_kc1_wTwoHard`, `thm_3c_StringEquationsWithDeletions_kr1_wTwoHard` | `StringEquationsWithDeletions` is `NP`-hard for `k = 1`, `W[2]`-hard for `r` at `k = c = 1`, and `W[2]`-hard for `c` at `k = r = 1`. |
| Proposition 4 (`prop:del-rc-XP`) | `prop_4_StringEquationsWithDeletions_mem_XP_numEquations_add_maxEqSize` | `StringEquationsWithDeletions` lies in `XP` parameterized by `r + c`. |
| Theorem 5 (`prop:W-hard-1eq`) | `thm_5_StringEquations_r1_wOneHard` | `StringEquations` with `r = 1` equation is `W[1]`-hard for `c` (and `k`). |
| Theorem 6 (`prop:W-hard-2eq`) | `thm_6_StringEquations_r2_dupFree_uniqueTarget_wOneHard` | `StringEquations` with `r = 2` duplicate-free equations and a unique target is `W[1]`-hard for `c` (and `k`). |
| Theorem 7 (`prop:W-hard-2eq-emptyBlocks`) | `thm_7_StringEquationsEmptyBlocks_r2_dupFree_noJokers_wOneHard`, `thm_7_paper_gadget_counterexample` | `StringEquationsEmptyBlocks` with `r = 2` duplicate-free (and joker-free) equations is `W[1]`-hard for `c` (and `k`), proved via a repaired reversal-wall construction. |
| Proposition 8 (`prop:P-border-blocks`, `prop:P-size2`) | `prop_8_StringEquations_onlyBorderBlocks_mem_P`, `prop_8_StringEquations_size2_mem_P`, `weakBorderBlocks_counterexample` | `StringEquations` with only border blocks (`HasOnlyBorderBlocks`), and in particular with `c ≤ 2`, is in `P`. |
| Theorem 9 (`prop:W-hard-size3`) | `thm_9_StringEquations_dupFree_size3_wOneHard` | `StringEquations` with duplicate-free equations of size `c = 3` is `W[1]`-hard for `r` (and `k`). |
| Claim 11 (`claim:leftrightparts`) | `claim_11_leftPart_rightPart_inj` | Injectivity of `left(v_i) · right(v_j)` for `i < j`. |
| Theorem 10 (`prop:W-hard-all-but-one-size2`) | `thm_10_StringEquations_allButOneSize2_wOneHard`, `weakBorderBlocks_wHard` | `StringEquations` with `r - 1` size-`2` equations and one size-`c` duplicate-free equation is `W[1]`-hard for `r + c` (and `k`), and its outputs witness `W[1]`-hardness of `HasWeakOnlyBorderBlocks`. |

### Reusable `PaperLib` Prerequisites Added

To support Theorem 3 and Theorem 9 without duplicating textbook complexity theory in `Papers/`,
two general-purpose `PaperLib` families were formalized under `namespace PaperLib.Complexity`:

* `PaperLib.Computability.ParameterizedComplexity.MulticoloredClique`: `MulticoloredClique`,
  `mem_MulticoloredClique_iff_exists_choice`, `MulticoloredClique_mem_NP`,
  `MulticoloredClique_wHard`, `MulticoloredClique_npComplete`.
* `PaperLib.Computability.ParameterizedComplexity.LongestCommonSubsequence.{Basic,DynamicProgramming,PinchedGadget,WHardness}`:
  `LongestCommonSubsequence`, `LongestCommonSubsequence_npHard`, and
  `LongestCommonSubsequence_wTwoHard` (Bodlaender–Downey–Fellows–Wareham `W[2]`-hardness for the
  number of strings `r`, via direct pinched-gadget reduction from `DominatingSet`).

## Formalization Notes

During formalization of `arXiv:2104.14171`, three local issues in the source preprint were
identified and cleanly resolved while preserving all headline results:

1. **Definition of "only border blocks" (`main.tex:514`, Proposition 8)**:
   In `main.tex:514`, the text defines a system border block as a block appearing as first or last
   block of *at least one* equation, and then states in a parenthetical remark that *"a border
   block of E is a border block of any equation in which it occurs"*. Under the literal weak
   definition (`HasWeakOnlyBorderBlocks`: every block that is not a border block of at least one
   equation is a joker), that parenthetical implication does not hold:
   - `Papers.arxiv_2104_14171.weakBorderBlocks_counterexample` constructs an explicit 2-equation
     system satisfying `HasWeakOnlyBorderBlocks` in which a border block of equation 1 occurs in
     the interior of equation 2.
   - Moreover, every instance produced by Theorem 10's reduction (`cliqueToAllButOneSize2`)
     satisfies `HasWeakOnlyBorderBlocks`, yielding `Papers.arxiv_2104_14171.weakBorderBlocks_wHard`
     (`W[1]`-hardness for `r + c`).
   - Formalizing the sharp intended condition `HasOnlyBorderBlocks` (every interior occurrence
     `0 < q < |X_i| - 1` in every equation is a joker) validates both the parenthetical property
     and Proposition 8 (`prop_8_StringEquations_onlyBorderBlocks_mem_P`), as well as the `c ≤ 2`
     special case (`prop_8_StringEquations_size2_mem_P`).

2. **Empty-blocks inversion gadget (`main.tex:454-482`, Theorem 7)**:
   Theorem 7 itself is true, but the specific 2-block inversion gadget `Φ₁ Φ₂` / `Φ₂ Φ₁` in
   `main.tex:454-482` admits a spurious satisfying empty-block assignment for every graph `G`
   (including graphs without a `κ`-clique): setting `σ(Φ₁) = γ^{2κ+1}`, `σ(Z) = [φ₁]`,
   `σ(Z') = [φ₂]`, `σ(B₀)` equal to the entire post-`φ` suffix of `T`, and `σ(b) = []` for all
   other blocks satisfies both equations because `Φ₁, Z, Z', B₀` occurs as a subsequence of `X`
   and `Φ₁, Z', Z, B₀` occurs as a subsequence of `X'`.
   - `Papers.arxiv_2104_14171.thm_7_paper_gadget_counterexample` verifies this spurious empty-block
     solution on the 3-vertex, 1-edge graph `G = ({0, 1, 2}, {(0, 1)})` with `κ = 3`.
   - To prove Theorem 7 (`thm_7_StringEquationsEmptyBlocks_r2_dupFree_noJokers_wOneHard`), we
     replace the 2-block gadget `Φ₁ Φ₂` / `Φ₂ Φ₁` by a single pigeonhole reversal wall
     `Φ₀ … Φ_{K-1}` / `Φ_{K-1} … Φ₀` of length `K = 3κ² + 5κ + 7 = O(κ²)` (strictly exceeding the
     number of non-wall blocks). This preserves `r = 2`, duplicate-freeness, joker-freeness, and
     `c = O(κ²)`, while forcing `σ(Φ_t) = [φ_t]` for all `t` (`reversal_wall_extract`) and thereby
     restoring the exact equivalence with `Clique`.

3. **Separator typo in `T_{1,i}` (`main.tex:603`, Theorem 9)**:
   The displayed equation `main.tex:603` writes `T_{1,i} := x ∏_{v_j ∈ V_i} (v_i y)` with a
   typographical `y` instead of `x` (and index `v_i` instead of `v_j`), whereas Figure 6
   (`fig:W-hard-size3`, `main.tex:570`) uses the intended separator `x` throughout `T_{1,i}` so
   that `T_{1,i}` shares no separator with `T_2` or `T_3`. Our formalization (`mkT1`) follows
   Figure 6 (`T_{1,i} = x ∏_{v ∈ V_i} (v x)`).

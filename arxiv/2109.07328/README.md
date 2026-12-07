# Optimal Pebbling of Complete Binary Trees and a Meta-Fibonacci Sequence

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Thomas M. Lewis and Fabian Salinas, *Optimal Pebbling of Complete Binary Trees and a Meta-Fibonacci Sequence* (`arXiv:2109.07328`, version `v1`, 2021-09-15).

## Formalization Notes

The notes below record mathematical discrepancies identified while formalizing Thomas M. Lewis and Fabian Salinas, *Optimal Pebbling of Complete Binary Trees and a Meta-Fibonacci Sequence* (`arXiv:2109.07328`, version `v1`, 2021-09-15; source `Paper.tex`).

### 1. Pointwise lower bound `-1 ≤ α(h)` in §5 (`Paper.tex`, lines 907–910)

#### Compiled claim

The unnumbered theorem in Section 5 (`Paper.tex`, lines 907–910 of `arXiv:2109.07328v1`) states:

> For $h \ge 2$, $-1 \le \alpha(h) \le 1$. In addition, $\liminf_{h \to \infty} \alpha(h) = -1$ and $\limsup_{h \to \infty} \alpha(h) = 1$.

where $\alpha(h) = (2\phi(2^h) - (h + 2)) / \log_2(h + 2)$ (`alphaSeq h` in [Asymptotics.lean](Papers/arxiv_2109_07328/Asymptotics.lean)).

#### Discrepancy and cause

While $\alpha(h) \le 1$ holds for every $h \ge 2$ (`alphaSeq_le_one`), and both $\liminf_{h \to \infty} \alpha(h) = -1$ and $\limsup_{h \to \infty} \alpha(h) = 1$ hold (`liminf_alphaSeq_eq_neg_one`, `limsup_alphaSeq_eq_one`), the lower bound $-1 \le \alpha(h)$ fails for $h \in \{2, 3, 5\}$.

In the source proof (`Paper.tex`, lines 929–934), after $j^* = j^*(h)$ subtractions of $\mu_{h - 2i}$, the argument subtracts $\mu_{h - 2j^* - 1}$ and deduces $\phi(2^h) = j^* + 1 + \phi(A)$. This step implicitly assumes $h - 2j^* - 1 \ge 1$ so that $\mu_{h - 2j^* - 1}$ is a valid $\mu$-index. However, $h - 2j^* - 1 = -1$ at $h = 2$, $h - 2j^* - 1 = 0$ at $h \in \{3, 5, 7\}$, and $h - 2j^* - 1 \ge 1$ holds in general starting at $h \ge 8$ (`one_le_bottomIndex`).

#### Verified counterexamples (`Asymptotics.lean`)

- **`h = 2`**: $2^2 = 4 < 5 = \mu_1$, so $\phi(4) = 0$ and $\alpha(2) = (0 - 4)/\log_2 4 = -2 < -1$ (`alphaSeq_two`, `alphaSeq_two_lt_neg_one`).
- **`h = 3`**: $2^3 = 8 = 3 + \mu_1$, so $\phi(8) = 1$ and $\alpha(3) = (2 - 5)/\log_2 5 = -3/\log_2 5 < -1$ (`alphaSeq_three_lt_neg_one`).
- **`h = 5`**: $2^5 = 32 = 4 + \mu_1 + \mu_3$, so $\phi(32) = 2$ and $\alpha(5) = (4 - 7)/\log_2 7 = -3/\log_2 7 < -1$ (`alphaSeq_five_lt_neg_one`).

#### Adjusted formulation

For $h \ge 2$, the inequality $-1 \le \alpha(h)$ holds if and only if $h = 4$ or $h \ge 6$:

- `neg_one_le_alphaSeq_four`: `-1 ≤ alphaSeq 4` (since $\phi(16) = 2$ gives $\alpha(4) = -2 / \log_2 6 > -1$).
- `neg_one_le_alphaSeq`: `6 ≤ h → -1 ≤ alphaSeq h`.
- `neg_one_le_alphaSeq_iff`: `2 ≤ h → (-1 ≤ alphaSeq h ↔ h = 4 ∨ 6 ≤ h)`.

## Source & Attribution

- **Title**: *Optimal pebbling of complete binary trees and a meta-Fibonacci sequence*
- **Author(s)**: Thomas M. Lewis, Fabian Salinas
- **Copyright**: Copyright © 2021 Thomas M. Lewis, Fabian Salinas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.07328 (`arXiv:2109.07328`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, intermediate lemma, proposition, theorem, corollary, and proof argument across Sections 1–6 of `Paper.tex` (`arXiv:2109.07328v1`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with one verified statement discrepancy in Section 5 repaired sharply in `## Formalization Notes`:

- **Exact optimal pebbling number of complete binary trees**:
  `optimalPebblingNumber_perfectBinaryTree` proves `(SimpleGraph.perfectBinaryTree h).optimalPebblingNumber = 2 ^ h - kMax h` for all `h : ℕ` (combining `optimalPebblingNumber_perfectBinaryTree_le` and `le_optimalPebblingNumber_perfectBinaryTree`), realized explicitly by `symmConfig h (kMax h)` (`isOptimalPebbling_symmConfig_kMax`). In Section 4, rather than assuming Fu–Shiue's symmetric-even reduction (Lemma 3.3 and Theorem 3.4 of [Fu–Shiue 2000]), the formalization proves both the unrestricted lower bound (`two_pow_succ_le_three_mul_pebblingSize_sub_configCapacity`, `two_pow_succ_le_tSeq_pebblingSize`) and Fu–Shiue's symmetric-even optimality criterion (`exists_isSymmetric_isEven_isOptimalPebbling`, `isOptimalPebbling_of_forall_isSymmetric_isEven_le`) directly. (The background literature summary in §1.3 concerning complete $m$-ary trees for $m \ge 3$ is not part of the paper's proved results.)
- **Asymptotics of `kMax`**:
  `kMax_asymptotic_isBigO` proves the three-term asymptotic expansion `kMax h = (1/3) * 2^h - (1/3) * (h + 2) - (1/3) * alphaSeq h * logb 2 (h + 2) + O(1)`, together with `liminf_alphaSeq_eq_neg_one`, `limsup_alphaSeq_eq_one`, `alphaSeq_le_one` (`h ≥ 2`), and `tendsto_bottomLevel_div_logb`. For the pointwise lower bound `-1 ≤ alphaSeq h`, the paper's statement for all `h ≥ 2` fails at `h ∈ {2, 3, 5}` and holds if and only if `h = 4` or `h ≥ 6`; see `## Formalization Notes`.
- **Conolly–Fox meta-Fibonacci sequence**:
  `partialSumS_eq_four_mul_conollyFox_add_self` proves `s_n = 4 * c_n + n` for all positive integers `n` (and `n = 0` in `partialSumS_eq_four_mul_conollyFox_add_self_all`), together with the nested recurrence `conollyFox_recurrence` for `n ≥ 3` (matching the domain where `n - 1 - c(n - 2)` avoids `c(0)` when 1-indexed, and `conollyFox_recurrence_of_two_le` for `n ≥ 2` under `c(0) = 0`) and uniqueness `eq_conollyFox_of_recurrence`.

## Module Map

- [Papers/arxiv_2109_07328.lean](Papers/arxiv_2109_07328/) — Umbrella module re-exporting all paper modules.
- [Sequences.lean](Papers/arxiv_2109_07328/Sequences.lean) — Concatenation `join`, recursive `{1, 5}`-lists `listA` ($A_k$), limit sequence `seqA` ($a_n$), partial sums `partialSumS` ($s_n$), threshold `kMax` ($k(h)$), `muNum` ($\mu_i = 3 M_i + 2$ using Mathlib's `mersenne`), and list operators `listProj`, `listSum`, `listShift`, `padRight`.
- [MExpansions.lean](Papers/arxiv_2109_07328/MExpansions.lean) — Weighted sums `sumWeighted`, greedy `M`-expansion `mDigits` ($\langle n \rangle_M$), `evalM`, `IsValidMDigits`, existence, and uniqueness (`mDigits_unique`).
- [MuExpansions.lean](Papers/arxiv_2109_07328/MuExpansions.lean) — Greedy $\mu$-expansion `(muRem n, muDigits n)`, `evalMu`, `IsValidMuExpansion`, uniqueness (`muExpansion_unique`), Lemma `ExpandS` (`muDigits_partialSumS`), and Lemma `SFormula` (`partialSumS_eq_three_mul_add_two_mul_listSum`).
- [Reduction.lean](Papers/arxiv_2109_07328/Reduction.lean) — Inverse characterization `sSup_partialSumS_le_eq_evalM_muDigits`, integer reduction `natReduce` ($r(n)$), Lemma `SReductionFormula` (`partialSumS_natReduce_eq`, `partialSumS_natReduce_rat`), Corollary `ReduceUpperBound`, Lemma `UpperBound` (`lt_mersenne_of_partialSumS_le_two_pow`), and subadditivity `partialSumS_add_le`.
- [UpperBound.lean](Papers/arxiv_2109_07328/UpperBound.lean) — Symmetric and even pebbling configurations on `SimpleGraph.perfectBinaryTree h`, `configCapacity`, `configReduce`, Lemma `Reduction` (`isPebblingSolvable_perfectBinaryTree_succ_iff_configReduce`), canonical family `symmConfig` ($f_{h,k}$), Lemma `NumF`, Lemma `BigReduce`, and Theorem `MainUpperResult` (`optimalPebblingNumber_perfectBinaryTree_le`).
- [LowerBound.lean](Papers/arxiv_2109_07328/LowerBound.lean) — Leftmost-spine and remainder dyadic liquid weight decomposition, Lemma `lem:necessary` (`two_pow_succ_le_three_mul_pebblingSize_sub_configCapacity`), sequence `cSeq`, Lemma `subadditive` (`three_mul_cSeq_one_add_sum_Icc`), binary configurations `psiConfig`, sequence `tSeq`, unrestricted tree-reduction bounds, Theorem `MainLowerResult` (`le_optimalPebblingNumber_perfectBinaryTree`), optimal configurations (`IsOptimalPebbling`), and exact formula `optimalPebblingNumber_perfectBinaryTree`.
- [Asymptotics.lean](Papers/arxiv_2109_07328/Asymptotics.lean) — Inverse `sInverse`, digit-sum `phiSeq`, Theorem `sInverse`, root `xStar` and discrete threshold `jStar` (`natCeil_xStar_eq_jStar`), oscillatory sequence `alphaSeq`, bounds/counterexamples (`neg_one_le_alphaSeq_iff`, `alphaSeq_le_one`), `liminf`/`limsup`, `kMax_asymptotic_isBigO`, and `tendsto_bottomLevel_div_logb`.
- [ConollyFox.lean](Papers/arxiv_2109_07328/ConollyFox.lean) — Recursively doubled `{0, 1}`-lists `listD` ($D_k$), difference sequence `seqD` ($d_n$, OEIS A079559), Conolly–Fox sequence `conollyFox` ($c_n$), nested recurrence and uniqueness, and Theorem `StoC` (`partialSumS_eq_four_mul_conollyFox_add_self`).

## Shared Upstream Foundations

- `PaperLib.Combinatorics.GraphPebbling.Defs` (`SimpleGraph.pebblingSize`, `SimpleGraph.PebblingStep`, `SimpleGraph.PebblingSteps`, `SimpleGraph.CanReachTarget`, `SimpleGraph.PebblingReachable`, `SimpleGraph.IsPebblingSolvable`, `SimpleGraph.optimalPebblingNumber`)
- `PaperLib.Combinatorics.GraphPebbling.WeightBound` (`SimpleGraph.pebblingWeight`, `SimpleGraph.PebblingReachable.one_le_pebblingWeight`, `SimpleGraph.optimalPebblingNumber_top_of_nontrivial`)
- `PaperLib.Combinatorics.GraphPebbling.Tree` (`SimpleGraph.IsTree.treeMaxPebbles`, `SimpleGraph.IsTree.pebblingReachable_iff_one_le_treeMaxPebbles`, `SimpleGraph.IsTree.isPebblingSolvable_iff_forall_one_le_treeMaxPebbles`)
- `PaperLib.Combinatorics.VertexSpan.PerfectBinaryTree` (`SimpleGraph.perfectBinaryTree`, `SimpleGraph.PerfectBinaryTreeVertex`, `SimpleGraph.swapBranchesIso`, `SimpleGraph.connected_perfectBinaryTree`, `SimpleGraph.isTree_perfectBinaryTree`)
- `Mathlib.NumberTheory.LucasLehmer` (`mersenne`)

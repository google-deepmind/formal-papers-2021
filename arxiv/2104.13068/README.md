# Formalization of *Optimal conditions for $(L_1;L_2)$ to be forcibly bigraphic*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

See `## Formalization Notes` for mathematical notes on Theorem 1.4 and Section 3.

Source: Jiyun Guo and Yuqin Zhang, *Optimal conditions for $(L_1;L_2)$ to be forcibly bigraphic*, `main.tex` (`arXiv:2104.13068`; the staged source metadata does not record an explicit `vN` version suffix).

## Source & Attribution

- **Title**: Optimal conditions for $(L_1;L_2)$ to be forcibly bigraphic
- **Authors**: Jiyun Guo, Yuqin Zhang
- **Source**: https://arxiv.org/abs/2104.13068 (`arXiv:2104.13068v1`, `math.CO`, dated 2021-04-27; the staged source in the source archive does not record an explicit `vN` version tag)
- **Copyright**: Copyright © 2021 Jiyun Guo and Yuqin Zhang (retained under the Creative Commons Attribution 4.0 International license; no explicit copyright notice line appears in `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal text: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source preprint and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2104_13068/` and `Papers/arxiv_2104_13068.lean`, together with `README.md`, and supporting general bigraphic theory in `PaperLib/Combinatorics/Bigraphic/`, are an AI-generated formalization adapted from the preprint, translating its mathematical definitions, theorems, counterexamples, and proofs into Lean 4 (with one-sided generalizations of Theorem 1.3 and repaired sum-compatibility hypotheses for Theorem 1.4). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Compiled TeX scope**: Covers all definitions, numbered theorems, and counterexamples in the compiled body of `main.tex` (lines 53–417, before `\end{document}` and excluding the commented-out block at lines 443–460).
- **Key formalization notes**:
  - **Theorems 1.1 and 1.2** (Gale–Ryser and Garg–Goel–Tripathi) are formalized in full generality in `PaperLib.Combinatorics.Bigraphic` (with Theorem 1.2 proved constructively via an integral max-flow/min-cut circulation network) and recalled 1-to-1 in `Papers.arxiv_2104_13068.Basic` as `Papers.arxiv_2104_13068.theorem_1_1_gale_ryser` and `Papers.arxiv_2104_13068.theorem_1_2_tripathi`.
  - **Theorem 1.3** is formalized both in its two-sided form (`Papers.arxiv_2104_13068.theorem_1_3`) and in sharp one-sided generalizations (`Papers.arxiv_2104_13068.isForciblyBigraphic_of_antitone_right_sum_le_sum_min` and `Papers.arxiv_2104_13068.isForciblyBigraphic_of_antitone_left_sum_le_sum_min`), each requiring antitonicity and the prefix-sum condition on only one side.
  - **Theorem 1.4** is formalized in amended form (`Papers.arxiv_2104_13068.sum_le_sum_min_add_abs_of_isForciblyBigraphic`) by adding the sum-compatibility hypotheses $\sum_{i=1}^m a_i \le \sum_{j=1}^n d_j$ and $\sum_{j=1}^n c_j \le \sum_{i=1}^m b_i$ needed to ensure that at least one proper pair $(P; Q)$ exists; see `## Formalization Notes` and `Errata.lean`. Notice also that the amended statement holds without assuming $b$ or $d$ is nonincreasing.
  - **Theorem 1.6** (`Papers.arxiv_2104_13068.isForciblyBigraphic_iff_of_sum_eq`) is formalized faithfully with all six hypotheses. Under the assumptions $a_i \le b_i$, $c_j \le d_j$, $\sum d_j = \sum a_i$, and $\sum c_j = \sum b_i$, the chain $\sum a_i \le \sum b_i = \sum c_j \le \sum d_j = \sum a_i$ forces $a_i = b_i$ and $c_j = d_j$ everywhere, so Theorem 1.6 is non-vacuously inhabited precisely on singleton-interval sequences (recovering Theorem 1.1).

## Section-to-Module Mapping

| Source Item (`main.tex`) | Module | Lean Declarations |
|:--- |:--- |:--- |
| Section 1: Bigraphic pair `(P_m; Q_n)` & Theorem 1.1 (Gale–Ryser) | `PaperLib.Combinatorics.Bigraphic.Basic`, `Papers.arxiv_2104_13068.Basic` | `SimpleGraph.IsBigraphic`, `Papers.arxiv_2104_13068.theorem_1_1_gale_ryser` |
| Section 1: Interval bigraphic pair `(L_1; L_2)` & Theorem 1.2 (Tripathi et al.) | `PaperLib.Combinatorics.Bigraphic.Interval`, `Papers.arxiv_2104_13068.Basic` | `SimpleGraph.IsIntervalBigraphic`, `Papers.arxiv_2104_13068.theorem_1_2_tripathi` |
| Definition 1.5 (`(L_1; L_2)` forcibly bigraphic) & tail bounds | `Papers.arxiv_2104_13068.Basic` | `Papers.arxiv_2104_13068.IsForciblyBigraphic`, `Papers.arxiv_2104_13068.exists_proper_pair_of_sum_le`, `Papers.arxiv_2104_13068.prefixSum_le_sum_min_add_abs_right_of_isBigraphic`, `Papers.arxiv_2104_13068.prefixSum_le_sum_min_add_abs_left_of_isBigraphic` |
| Theorem 1.3 & Section 2 (optimal sufficient conditions) | `Papers.arxiv_2104_13068.OptimalConditions` | `Papers.arxiv_2104_13068.theorem_1_3`, `Papers.arxiv_2104_13068.isForciblyBigraphic_of_antitone_right_sum_le_sum_min`, `Papers.arxiv_2104_13068.isForciblyBigraphic_of_antitone_left_sum_le_sum_min` |
| Counterexample 1 | `Papers.arxiv_2104_13068.OptimalConditions` | `Papers.arxiv_2104_13068.counterexample_one` |
| Theorem 1.4 (repaired optimal necessary conditions) & Section 3 | `Papers.arxiv_2104_13068.OptimalConditions` | `Papers.arxiv_2104_13068.sum_le_sum_min_add_abs_of_isForciblyBigraphic` |
| Counterexample 2 | `Papers.arxiv_2104_13068.OptimalConditions` | `Papers.arxiv_2104_13068.counterexample_two` |
| Theorem 1.6 (characterization under extremal sum equality) | `Papers.arxiv_2104_13068.OptimalConditions` | `Papers.arxiv_2104_13068.isForciblyBigraphic_iff_of_sum_eq` |
| Theorem 1.4 counterexamples & Section 3 Subcase 1.3 witness | `Papers.arxiv_2104_13068.Errata` | `Papers.arxiv_2104_13068.theorem_1_4_counterexample_five`, `Papers.arxiv_2104_13068.theorem_1_4_counterexample_four`, `Papers.arxiv_2104_13068.theorem_1_4_counterexample_four_of_sum_cb_le`, `Papers.arxiv_2104_13068.section_3_improper_Qj_witness` |

## 1. Missing Sum-Compatibility Hypotheses in Theorem 1.4 (`main.tex`, lines 130–145)

### Statement Discrepancy

Theorem 1.4 states that if $L_1 = ([a_1, b_1], \ldots, [a_m, b_m])$ and $L_2 = ([c_1, d_1], \ldots, [c_n, d_n])$ are sequences of intervals of nonnegative integers ($0 \le a_i \le b_i$, $0 \le c_j \le d_j$) with $b_1 \ge \cdots \ge b_m$ and $d_1 \ge \cdots \ge d_n$, and every proper pair $(P; Q)$ satisfying $a_i \le p_i \le b_i$, $c_j \le q_j \le d_j$, and $\sum_{i=1}^m p_i = \sum_{j=1}^n q_j$ is bigraphic, then inequalities `(4)` and `(5)` hold:
$$\sum_{i=1}^k b_i \le \sum_{j=1}^n \min\{c_j, k\} + \left|\sum_{i=1}^m b_i - \sum_{j=1}^n c_j\right| \quad (1 \le k \le m),$$
$$\sum_{j=1}^l d_j \le \sum_{i=1}^m \min\{a_i, l\} + \left|\sum_{j=1}^n d_j - \sum_{i=1}^m a_i\right| \quad (1 \le l \le n).$$

Without assuming that at least one proper pair $(P; Q)$ exists—equivalently, that the sum-compatibility inequalities
$$\sum_{i=1}^m a_i \le \sum_{j=1}^n d_j \qquad \text{and} \qquad \sum_{j=1}^n c_j \le \sum_{i=1}^m b_i$$
both hold—no pair $(P; Q)$ can satisfy $\sum_{i=1}^m p_i = \sum_{j=1}^n q_j$. In that case, the antecedent of Theorem 1.4 holds vacuously, while `(4)` or `(5)` can fail. Moreover, either one of the two sum inequalities alone does not suffice to prevent failure of `(4)` or `(5)`.

### Compiling Lean Counterexamples

All three examples below satisfy $0 \le a_i \le b_i$, $0 \le c_j \le d_j$, $b_1 \ge b_2$, $d_1 \ge d_2$, and `Papers.arxiv_2104_13068.IsForciblyBigraphic a b c d` in `Papers/arxiv_2104_13068/Errata.lean`:

1. **`Papers.arxiv_2104_13068.theorem_1_4_counterexample_five`** (`m = 2, n = 2`, $L_1 = ([4, 5], [4, 5])$, $L_2 = ([1, 5], [1, 2])$):
   Here $a_i < b_i$, $c_j < d_j$, $\sum a_i = 8 > 7 = \sum d_j$, every proper pair is vacuously bigraphic, and inequality `(5)` fails at $l = 1$:
   $$d_1 = 5 > \min\{4, 1\} + \min\{4, 1\} + |7 - 8| = 3.$$
2. **`Papers.arxiv_2104_13068.theorem_1_4_counterexample_four`** (`m = 2, n = 2`, $L_1 = ([1, 5], [1, 2])$, $L_2 = ([4, 5], [4, 5])$):
   Here $a_i < b_i$, $c_j < d_j$, $\sum a_i = 2 \le 10 = \sum d_j$ holds, yet $\sum c_j = 8 > 7 = \sum b_i$, every proper pair is vacuously bigraphic, and inequality `(4)` fails at $k = 1$:
   $$b_1 = 5 > \min\{4, 1\} + \min\{4, 1\} + |7 - 8| = 3.$$
3. **`Papers.arxiv_2104_13068.theorem_1_4_counterexample_four_of_sum_cb_le`** (`m = 2, n = 2`, $L_1 = ([5, 6], [5, 5])$, $L_2 = ([4, 5], [4, 4])$):
   Here $\sum c_j = 8 \le 11 = \sum b_i$ holds, yet $\sum a_i = 10 > 9 = \sum d_j$, so every proper pair is still vacuously bigraphic and inequality `(4)` fails at $k = 1$:
   $$b_1 = 6 > \min\{4, 1\} + \min\{4, 1\} + |11 - 8| = 5.$$

### Sharp Amended Statement

In `Papers/arxiv_2104_13068/OptimalConditions.lean`, `Papers.arxiv_2104_13068.sum_le_sum_min_add_abs_of_isForciblyBigraphic` adds the hypotheses `∑ i, a i ≤ ∑ j, d j` and `∑ j, c j ≤ ∑ i, b i` (alongside interval nonemptiness `a i ≤ b i`, `c j ≤ d j`). Under these hypotheses, a proper pair exists by discrete intermediate value (`Papers.arxiv_2104_13068.exists_proper_pair_of_sum_le`), and both `(4)` and `(5)` follow unconditionally by direct edge counting (`Papers.arxiv_2104_13068.prefixSum_le_sum_min_add_abs_left_of_isBigraphic`, `Papers.arxiv_2104_13068.prefixSum_le_sum_min_add_abs_right_of_isBigraphic`), even without assuming `Antitone b` or `Antitone d`.

## 2. Proof Discrepancies in Section 3 (`main.tex`, lines 243–247 and 311–326)

1. **Line 245 ("Without loss of generality" reductions)**: The proof of Theorem 1.4 writes: *"Without loss of generality, we may assume that $n \ge m$, $b_i > a_i$ for all $i \le m$, $d_i > c_i$ for all $i \le n$, $\sum_{i=1}^n d_i \ge \sum_{i=1}^m a_i$."* As shown above, $\sum_{i=1}^n d_i \ge \sum_{i=1}^m a_i$ cannot be assumed without loss of generality (Theorem 1.4 fails when it is violated), and $b_i = a_i$ or $d_j = c_j$ cannot be excluded without altering the problem (while Subcases 1.1–1.2 directly increment $a'_i$ to $a'_i + 1 \le b'_i$ and decrement $d_j$ to $d_j - 1 \ge c_j$).
2. **Lines 323–325 (Subcase 1.3 termination on improper $(P_1; Q_j)$)**: In Subcase 1.3 ($t = \sum_{j=1}^n d_j - \sum_{i=1}^m a_i > n$), the proof sets $P_1 = (a'_1, \ldots, a'_m)$ and iteratively decrements entries of $d$ to obtain $Q_j$, writing: *"If $(P_1; Q_j)$ is improper, then the proof is complete."* However, $(P_1; Q_j)$ can become improper because $q^j_i < c_i$ without establishing `(5)`. In `Papers/arxiv_2104_13068/Errata.lean`, `Papers.arxiv_2104_13068.section_3_improper_Qj_witness` constructs a forcibly bigraphic instance on `Fin 4 × Fin 3` ($L_1 = ([0, 1]^4)$, $L_2 = ([4, 4], [0, 1], [0, 1])$) satisfying $a_i < b_i$, $c_j \le d_j$, both sum-compatibility bounds, $0 < d_j$ for all $j$, and $t = 6 > 3 = n$, where the very first sequence $Q_1 = (d_1 - 1, d_2 - 1, d_3 - 1) = (3, 0, 0)$ already violates $c_1 \le q^1_1$ (indeed, no $q$ balancing $\sum a_i = 0$ satisfies $c_j \le q_j \le d_j$). The direct edge-counting proof in `Papers.arxiv_2104_13068.sum_le_sum_min_add_abs_of_isForciblyBigraphic` bypasses all subcases of Section 3.

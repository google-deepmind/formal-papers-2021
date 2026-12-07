# New Upper Bounds for the Forgotten Index Among Bicyclic Graphs (`arXiv:2102.02415v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: `main.tex` (`arXiv:2102.02415v1`, dated `2021-02-04`). Because `main.tex` lines 31–34 declare `\newtheorem{corollary}[theorem]{Corollary}` and `\newtheorem{remark}[theorem]{Remark}` sharing the `theorem` counter, Section 2 compiles as **Corollary 1** (lines 176–181), **Remark 2** (lines 183–187), **Theorem 3** (lines 189–193), **Theorem 4** (lines 319–323), and **Theorem 5** (lines 467–471). All Lean declarations below reside in `namespace Papers.arxiv_2102_02415`.

### 1. Eqs. (2)–(4) and Corollary 1 (Section 2, `main.tex` lines 161–181)

- **Note**:
  1. For a connected bicyclic graph of order $n$ and size $m = n + 1$, the handshaking identity gives $\sum_{i=1}^{\Delta} i\,n_i = 2m = 2n + 2$, so subtracting $\sum_{i=1}^{\Delta} n_i = n$ yields $\sum_{i=2}^{\Delta} (i - 1)n_i = n + 2$. Eqs. (2)–(4) (`main.tex` lines 161–172) omit the $+2$ term and write $2n$ and $n$ instead of $2n + 2$ and $n + 2$ (whereas the proofs of Theorems 3–5 on lines 197, 327, and 475 use $n + 2$).
  2. Corollary 1 (`main.tex` lines 176–181) states that for any bicyclic graph $B$ of order $n$ and maximum degree $\Delta$, $F(B)$ is maximum if and only if the $(\Delta - 1)$-partition (4) of $n$ (intended $n + 2$) is $(\Delta - 1)$-dominant. While a $(\Delta - 1)$-dominant degree-excess partition of $n + 2$ always attains the partition upper bound, the $(\Delta - 1)$-dominant partition of $n + 2$ need not correspond to a graphical degree sequence among connected bicyclic graphs of order $n$ and maximum degree $\Delta$. When it is non-graphical, the maximum of $F(B)$ over connected bicyclic graphs of order $n$ and maximum degree $\Delta$ is attained by a graph whose degree-excess partition is not $(\Delta - 1)$-dominant.
- **Counterexamples (`DegreeExcess.lean`, `Counterexamples.lean`)**:
  - `Papers.arxiv_2102_02415.sum_pred_mul_degreeCount_ne_card` shows that for every connected bicyclic graph, $\sum_{i=2}^{\Delta} (i - 1)n_i = n + 2 \ne n$.
  - `Papers.arxiv_2102_02415.forgottenIndex_le_146_of_card_six_maxDegree_four` and `Papers.arxiv_2102_02415.exists_bicyclic_maxDegree_four_card_six_nonDominant_maximizer` show that at $(n, \Delta) = (6, 4)$ ($n + 2 = 8$), the $3$-dominant partition $(3, 3, 2)$ corresponds to the non-graphical degree sequence $(4, 4, 3, 1, 1, 1)$ (partition bound $158$): every connected bicyclic graph $G$ on $6$ vertices with $\Delta(G) = 4$ satisfies $F(G) \le 146$ and has a non-$3$-dominant degree-excess partition, while an explicit connected bicyclic graph (with degree sequence $(4, 4, 2, 2, 1, 1)$) attains the maximum $F = 146$.
- **Amended formalization (`Partitions.lean`, `DegreeExcess.lean`)**: `Papers.arxiv_2102_02415.degreeExcessPartition` models the $(\Delta - 1)$-bounded partition of $n + 2$, and `Papers.arxiv_2102_02415.forgottenIndex_le_dominantPartition` together with `Papers.arxiv_2102_02415.forgottenIndex_eq_dominantPartition_iff` establish the upper bound and exact equality characterization against the $(\Delta - 1)$-dominant partition bound of $n + 2$.

### 2. Theorem 4 (`main.tex` lines 319–343)

- **Note**: Compiled Theorem 4 (`main.tex` lines 319–323) states that for a bicyclic graph $B$ of order $n$ and maximum degree $\Delta$ with $n \equiv 1 \pmod{\Delta - 1}$,
  $$F(B) \le (\Delta^2 + \Delta + 2)n - (\Delta^2 + \Delta - 6).$$
  In Case 1 of the proof (`main.tex` line 338), the degree-$4$ contribution $4^3 n_4 = 64$ is evaluated as $8$ ($2^3$), shifting the constant term by $64 - 8 = 56$ and producing $-(\Delta^2 + \Delta - 6)$ instead of $-(\Delta^2 + \Delta - 62)$.
- **Counterexamples (`Counterexamples.lean`)**:
  - `Papers.arxiv_2102_02415.exists_counterexample_literal_modEq_one_maxDegree_three` exhibits a connected bicyclic graph on $5$ vertices with $\Delta = 3$ ($5 \equiv 1 \pmod 2$) and $F = 90 > 64 = (3^2 + 3 + 2)\cdot 5 - (3^2 + 3 - 6)$.
  - `Papers.arxiv_2102_02415.exists_counterexample_literal_modEq_one_maxDegree_five` exhibits a connected bicyclic graph on $13$ vertices with $\Delta = 5$ ($13 \equiv 1 \pmod 4$) and $F = 448 > 392 = (5^2 + 5 + 2)\cdot 13 - (5^2 + 5 - 6)$.
- **Amended formalization (`Bounds.lean`, `Sharpness.lean`)**: `Papers.arxiv_2102_02415.forgottenIndex_le_of_modEq_one` proves the sharp bound
  $$F(G) \le (\Delta^2 + \Delta + 2)n - (\Delta^2 + \Delta - 62)$$
  for all connected bicyclic graphs with $n \equiv 1 \pmod{\Delta - 1}$, and `Papers.arxiv_2102_02415.exists_sharp_modEq_one` realizes equality for all $\Delta \ge 4$ and $k \ge 3$ ($n = (\Delta - 1)k + 1$).

### 3. Theorem 5 (`main.tex` lines 467–471)

- **Note**: The displayed inequality in compiled Theorem 5 (`main.tex` line 469) omits the factor $n$ on the leading coefficient $(\Delta^2 + \Delta + 2)$, reading
  $$F(B) \le (\Delta^2 + \Delta + 2) - p(\Delta^2 + \Delta + 2) + p^3 + 9p^2 + 28p + 26$$
  instead of $(\Delta^2 + \Delta + 2)n - p(\Delta^2 + \Delta + 2) + p^3 + 9p^2 + 28p + 26$ (the factor $n$ appears on line 497 of the proof).
- **Counterexample (`Counterexamples.lean`)**: `Papers.arxiv_2102_02415.exists_counterexample_literal_modEq` exhibits a connected bicyclic graph of order $n = 17$ and maximum degree $\Delta = 6$ with $p = 2$ ($2 \le p < \Delta - 3$ and $17 \equiv 2 \pmod 5$), attaining $F = 786 > 82 = (6^2 + 6 + 2) - 2(6^2 + 6 + 2) + 2^3 + 9\cdot 2^2 + 28\cdot 2 + 26$.
- **Amended formalization (`Bounds.lean`, `Sharpness.lean`)**: `Papers.arxiv_2102_02415.forgottenIndex_le_of_modEq` proves the bound with the restored leading term $(\Delta^2 + \Delta + 2)n$ for all $p < \Delta - 3$ (including $2 \le p < \Delta - 3$), and `Papers.arxiv_2102_02415.exists_sharp_modEq` realizes equality for all $p < \Delta - 3$ and $k \ge 3$ ($n = (\Delta - 1)k + p$).

## Source & Attribution

- **Title**: *New upper bounds for the forgotten index among bicyclic graphs*
- **Author(s)**: A. Jahanbani, L. Shahbazi, S. M. Sheikholeslami, R. Rasi, and J. Rodríguez
- **Copyright**: Copyright © 2021 A. Jahanbani, L. Shahbazi, S. M. Sheikholeslami, R. Rasi, and J. Rodríguez (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2102.02415 (`arXiv:2102.02415v1`, `arXiv:2102.02415`; arXiv math.CO, dated 2021-02-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2102.02415.lean` and `Papers/arxiv-2102.02415/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all compiled mathematical definitions, remarks, corollaries, and theorems of `arXiv:2102.02415v1` (`main.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external megatheorems. All declarations live inside `namespace Papers.arxiv_2102_02415` on canonical `SimpleGraph`, `SimpleGraph.IsBicyclic`, `SimpleGraph.forgottenIndex`, and `Nat.Partition` carriers.

Because `main.tex` lines 31–34 declare `\newtheorem{corollary}[theorem]{Corollary}` and `\newtheorem{remark}[theorem]{Remark}` sharing the `theorem` counter, Section 2 compiles as **Corollary 1** (lines 176–181), **Remark 2** (lines 183–187), **Theorem 3** (lines 189–193), **Theorem 4** (lines 319–323), and **Theorem 5** (lines 467–471). Three statement discrepancies in `arXiv:2102.02415v1`—affecting Eqs. (2)–(4) and Corollary 1, Theorem 4, and Theorem 5—are documented in `## Formalization Notes` alongside compiling connected bicyclic counterexamples and sharp amended bounds.

## Modules

| Source Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 (`main.tex` lines 150–153, 176–181) | Bounded $M$-partitions, $M$-dominant sequences, and strict maximization of shifted cubic excess | [`Partitions.lean`](Papers/arxiv_2102_02415/Partitions.lean) |
| Section 2 (`main.tex` lines 155–187) | Vertex-degree counts $n_i$, Eq. (1), repaired Eqs. (2)–(4), `degreeExcessPartition` of $n+2$, Remark 2 major sequences, and amended Corollary 1 | [`DegreeExcess.lean`](Papers/arxiv_2102_02415/DegreeExcess.lean) |
| Section 2 (`main.tex` lines 189–607) | Deficiency decomposition $r = k - n_\Delta$, Case 0 bound $n_\Delta \le k$, strict suboptimality for $r \ge 1$, Theorem 3, amended Theorem 4, and amended Theorem 5 | [`Bounds.lean`](Papers/arxiv_2102_02415/Bounds.lean) |
| Section 2 (Case 1 sharpness) | Chorded-cycle pendant family `sharpBicyclicGraph` realizing equality in Theorem 3 ($\Delta \ge 3$), amended Theorem 4 ($\Delta \ge 4$), and amended Theorem 5 ($2 \le p < \Delta - 3$) | [`Sharpness.lean`](Papers/arxiv_2102_02415/Sharpness.lean) |
| Section 2 (`## Formalization Notes` items 1–3) | Connected bicyclic counterexamples at $(n,\Delta) = (6,4)$ (Corollary 1), $(5,3)$ and $(13,5)$ (Theorem 4), and $(n,\Delta,p) = (17,6,2)$ (Theorem 5) | [`Counterexamples.lean`](Papers/arxiv_2102_02415/Counterexamples.lean) |
| Umbrella re-export | Public import of `Partitions`, `DegreeExcess`, `Bounds`, `Sharpness`, and `Counterexamples` | [`../arxiv-2102.02415.lean`](Papers/arxiv_2102_02415/) |

## Key Results (`namespace Papers.arxiv_2102_02415`)

- **Partition maximization (`Partitions.lean`)**: `shiftedCubeExcess_lt_of_ne_dominant`, `shiftedCubeExcess_le_dominantPartition`, and `shiftedCubeExcess_eq_dominantPartition_iff` prove that $\sum_j ((x_j + 1)^3 - 1)$ over $M$-bounded partitions of $m$ is uniquely maximized by `dominantPartition M m hM`.
- **Degree-excess partition and amended Corollary 1 (`DegreeExcess.lean`)**: `sum_degreeCount_eq_card` (Eq. 1), `sum_mul_degreeCount_eq_two_mul_card_add_two` (repaired Eq. 2), `sum_pred_mul_degreeCount_eq_card_add_two` (repaired Eq. 3), `degreeExcessPartition` (Eq. 4), `IsMajorDegreeSequence` (Remark 2), `forgottenIndex_le_dominantPartition`, and `forgottenIndex_eq_dominantPartition_iff`.
- **Main upper bounds (`Bounds.lean`)**:
  - `forgottenIndex_le_of_modEq_zero` (Theorem 3): $F(G) \le (\Delta^2 + \Delta + 2)n + 26$ when $n \equiv 0 \pmod{\Delta - 1}$.
  - `forgottenIndex_le_of_modEq_one` (amended Theorem 4): $F(G) \le (\Delta^2 + \Delta + 2)n - (\Delta^2 + \Delta - 62)$ when $n \equiv 1 \pmod{\Delta - 1}$.
  - `forgottenIndex_le_of_modEq` (amended Theorem 5): $F(G) \le (\Delta^2 + \Delta + 2)n - p(\Delta^2 + \Delta + 2) + p^3 + 9p^2 + 28p + 26$ when $n \equiv p \pmod{\Delta - 1}$ and $p < \Delta - 3$.
- **Sharpness and counterexamples (`Sharpness.lean`, `Counterexamples.lean`)**: `exists_sharp_modEq_zero`, `exists_sharp_modEq_one`, and `exists_sharp_modEq` realize equality for every $k \ge 3$; `exists_bicyclic_maxDegree_four_card_six_nonDominant_maximizer`, `exists_counterexample_literal_modEq_one_maxDegree_three`, `exists_counterexample_literal_modEq_one_maxDegree_five`, and `exists_counterexample_literal_modEq` verify all items in `## Formalization Notes`.

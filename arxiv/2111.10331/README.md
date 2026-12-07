# Maximum Arrangements of Nonattacking Kings on the $2n \times 2n$ Chessboard (`arXiv:2111.10331v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tricia Muldoon Brown, *"Maximum arrangements of nonattacking kings on the
$2n\times 2n$ chessboard"*, [arXiv:2111.10331](https://arxiv.org/abs/2111.10331)
(`arXiv:2111.10331v1`, 2021-11-19).

## Source & Attribution

- **Title**: *Maximum arrangements of nonattacking kings on the $2n\times 2n$ chessboard*
- **Author(s)**: Tricia Muldoon Brown
- **Copyright**: Copyright © 2021 Tricia Muldoon Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.10331 (`arXiv:2111.10331`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The formalization covers every mathematical definition, construction, lemma, proposition, theorem,
corollary, algorithm, worked example, complexity identity, and symmetry observation in
`KingsProblem.tex` (`arXiv:2111.10331v1`):

- **Section 1 (Board bounds and odd-board uniqueness):** $2 \times 2$ clique upper bounds,
  exact independence numbers $\lceil p / 2 \rceil \lceil q / 2 \rceil$ on `rectBoard p q` and
  $\lceil N / 2 \rceil^2$ on `squareBoard N` via alternating odd-coordinate king placements,
  uniqueness of the maximum arrangement on odd-length square boards (`indepSetCount = 1`),
  and concrete $6 \times 6$, $7 \times 7$, and $8 \times 8$ witnesses (Figures 1 and 2). Table 1 in
  Section 1 also cites known counts for queens, bishops, knights, rooks, and pawns from external
  survey literature as introductory context; all king-graph entries of Table 1 and all results of
  Sections 1–2 are formalized in full.
- **Section 2 (Strip bijection, concatenation bounds, and recursive enumeration):** the
  $2^n \times (n + 1)$ matrix $M_{2n}$ of $n$-king arrangements on `rectBoard (2 * n) 2`
  (Lemma 1, Figure 3), necessity of $B \subseteq A$ for independent vertical concatenation and the
  $n = 3$ counterexample $(\{2\}, 2)$ below $(\{1, 2\}, 4)$ (Lemma 2), column bound functions
  $p(A, B, k)$ and $q(A, B, k)$ (Definition 1), exact characterization of independent two-strip
  concatenation via $B \subseteq A \wedge p(A, B, k) \le i \le q(A, B, k)$ (Proposition 1, Figure 4),
  worked bound evaluations (Example 1, Figure 5), recursive counting matrices $M^\ell$ and exact
  counts $K(n)$ and $K(n, m)$ on even square and rectangular boards (Theorem 1 and Corollary 1,
  proved for all $m \ge 1$ and $K(n, 0) = 1$, generalizing the paper's $m \le n$ assumption),
  exact $M^2$ and $M^3$ matrices and $K(1) = 4$, $K(2) = 79$, $K(3) = 3600$ (Example 2),
  correctness of the dynamic-programming procedure (Algorithm 1), the subset-pair count
  $\sum_{i=0}^n \binom{n}{i} 2^i = 3^n$ and $\mathcal{O}(3^n n^3)$ work bound, and horizontal
  reflection symmetry $(A, k) \mapsto (\mathrm{refl}_n(A), n + 2 - k)$.

## Formalization Notes

1. **Board parameter $n = 8$ vs. $n = 7$ in Example 1 (`KingsProblem.tex:439-447`, ``, `arXiv:2111.10331v1`):**
   Line 440 writes $n = 7$ while taking $A = \{1, 2, 5, 7, 8\} \not\subseteq [7]$ (verified in
   `Papers.arxiv_2111_10331.example1_subset_mem_powerset_iff`), whereas Figure 5 (`KP_Figure5.png`)
   depicts $16 \times 2$ strips corresponding to $n = 8$. Because $8 > k = 4$ and $8 \notin B =
   \{1, 2, 5, 7\}$, the element $8$ does not affect either bound filter in Definition 1: both
   $n = 8$ and $n = 7$ (with either raw $A$ or $A \cap [7]$) yield $p = 3$, $q = 5$, and valid
   column indices $\{3, 4, 5\}$, proved in `Papers.arxiv_2111_10331.example1_bounds_eval`,
   `Papers.arxiv_2111_10331.example1_valid_cols_eight`,
   `Papers.arxiv_2111_10331.example1_valid_cols_seven`, and
   `Papers.arxiv_2111_10331.example1_valid_cols_seven_raw`.
2. **Column reflection symmetry (`KingsProblem.tex:564`, `arXiv:2111.10331v1`):**
   Line 564 remarks that "columns indexed by $i$ and $n + 2 - i$ are equal". Within a fixed
   asymmetric row $A \ne \mathrm{refl}_n(A)$, columns $i$ and $n + 2 - i$ can differ—for instance,
   at $n = 3$ and $A = \{2, 3\}$, $m^2_{\{2,3\}, 1} = 12 \ne 16 = m^2_{\{2,3\}, 4}$
   (`Papers.arxiv_2111_10331.kingCountMatrix_col_one_ne_col_four_row_two_three`). The exact
   horizontal reflection invariance pairs row reflection with column reflection:
   $m^\ell_{\mathrm{refl}_n(A),\, n + 2 - k} = m^\ell_{A, k}$
   (`Papers.arxiv_2111_10331.kingCountMatrix_reflect`), which implies entrywise equality on
   palindromic rows (`Papers.arxiv_2111_10331.kingCountMatrix_reflectCol_of_self_reflect`) and
   equality of column sums (`Papers.arxiv_2111_10331.sum_kingCountMatrix_reflectCol`).

## Module Map

| Module / File | Contents |
| :--- | :--- |
| [`Papers/arxiv_2111_10331.lean`](Papers/arxiv_2111_10331/) | Root export module re-exporting all formalization submodules. |
| [`Defs.lean`](Papers/arxiv_2111_10331/Defs.lean) | Index types `TopRowSubset` and `ColIndex`, strip matrix $M_{2n}$, vertical strip shifts/concatenation, bounds $p(A, B, k)$ and $q(A, B, k)$, matrices $M^\ell$, counts $K(n)$ and $K(n, m)$, and `kingCountAlgorithm`. |
| [`BoardMax.lean`](Papers/arxiv_2111_10331/BoardMax.lean) | $2 \times 2$ clique upper bounds, independence numbers of `kingGraph` on rectangular and square boards, odd-board uniqueness, and concrete $6 \times 6$, $7 \times 7$, and $8 \times 8$ arrangements. |
| [`StripConcatenation.lean`](Papers/arxiv_2111_10331/StripConcatenation.lean) | Bijection `stripMatrixEquiv` (Lemma 1), subset containment `subset_of_isIndepSet_concatTwoStrips` and counterexample (Lemma 2), exact concatenation bounds (Proposition 1), and Example 1 evaluations. |
| [`Enumeration.lean`](Papers/arxiv_2111_10331/Enumeration.lean) | Multi-strip decomposition, exact board counts $K(n)$ and $K(n, m)$ (Theorem 1 and Corollary 1), small-board evaluations, `kingCountAlgorithm` correctness (Algorithm 1), $3^n$ complexity identities, and horizontal reflection symmetry. |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (`v0.4`). |

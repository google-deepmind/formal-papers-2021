# On Sombor Coindex of Graphs (`arXiv:2109.03108v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Phanjoubam Chinglensana and Sainkupar Mn Mawiong,
*On Sombor coindex of graphs* (`arXiv:2109.03108v2`), built on canonical `SimpleGraph` carriers
from `Mathlib` and reusable topological-coindex foundations in
`PaperLib.Combinatorics.TopologicalIndex.Coindex`.

## Scope

- Every compiled definition, example, remark, lemma, theorem, and corollary in Sections 2–5 of
  `main.tex` (`arXiv:2109.03108v2`) is formalized and proved with
  zero `sorry` solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
  with zero custom axioms or megatheorems. Section 6 (*Conclusion*) consists solely of prose
  summary and future directions.
- Five local mathematical discrepancies in the source preprint (Example 2.2(iii), Remark 3.1,
  Theorem 3.8, Lemma 4.1's equality characterization, and Corollary 5.8) are formally disproved on
  concrete finite simple graphs or sequences and accompanied by sharp repaired statements; see
  [Formalization Notes](#formalization-notes) for exact citations and theorem names.

## Module Map

- **Reusable library module**:
  - `PaperLib.Combinatorics.TopologicalIndex.Coindex`: complement degree/edge-count/regularity
    identities, general first Zagreb index $M_1^p$, general additive degree-based coindex
    $\overline{X}_w$, classical coindices ($\overline{M}_1$, $\overline{M}_2$, $\overline{F}$,
    $\overline{SO}$), Ashrafi–Došlić–Hamzeh and De–Nayeem–Pal identities, $[\delta, \Delta]$ bounds,
    regular-graph and isomorphism invariance, and concrete $K_3$/$\overline{K_3}$/$C_4$ witnesses.
- **Paper modules** (all declarations live in `namespace Papers.arxiv_2109_03108`, re-exported by
  `Papers/arxiv_2109_03108.lean`):
  - `Papers/arxiv_2109_03108/Examples.lean` (Section 2): Sombor index and Sombor coindex examples
    for $K_n$, $\overline{K_n}$, $C_n$, and $P_n$ (Examples 2.1–2.2), Definition 2.1 and Remark 2.1
    reformulations, the $C_4$ separation $\overline{SO}(C_4) \neq SO(\overline{C_4})$, and the
    $(2, 2)$-edge count disproof and repair in $\overline{P_n}$.
  - `Papers/arxiv_2109_03108/Bounds.lean` (Section 3): counterexamples and sharp repairs for
    Remark 3.1 (edge deletion/addition), Theorem 3.2 ($[\delta, \Delta]$ bounds), Corollary 3.3
    ($r$-regular graphs), Remark 3.4, Theorem 3.5 (``), Corollary 3.6,
    Theorem 3.7(i)–(ii), and counterexamples plus sharp repairs for Theorem 3.8
    ($\overline{SO}(G) + \overline{SO}(\overline{G})$).
  - `Papers/arxiv_2109_03108/Relations.lean` (Section 4): Pólya–Szegő inequality (``),
    counterexample and repaired `iff` equality characterization, Remark 4.2 (Cauchy–Schwarz upper
    bound via $\overline{F}$), Theorem 4.3 (lower bound via $\overline{F}$), Theorem 4.4 (lower
    bound via $\overline{M}_1$), and Theorem 4.5 (upper bound via $\overline{M}_2$).
  - `Papers/arxiv_2109_03108/Operations.lean` (Section 5): bounds and regular-graph equalities for
    disjoint union `⊕g` (Theorem 5.1), join `join` (Theorem 5.2), Cartesian product `□`
    (Theorem 5.5, ``), and lexicographic product `lexProd` (Theorem 5.7); exact
    evaluations for $K_{p,q}$ (Corollary 5.3, ``), $S_n$ (Remark 5.4), the
    $C_4$ nanotorus $C_p \square C_q$ (Corollary 5.6), and the disproof and repaired formula for
    closed fences $C_n[K_2]$ (Corollary 5.8).

## Source & Attribution

- **Title**: *On Sombor coindex of graphs*
- **Author(s)**: Phanjoubam Chinglensana, Sainkupar Mn Mawiong
- **Copyright**: Copyright © 2021 Phanjoubam Chinglensana, Sainkupar Mn Mawiong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.03108 (`arXiv:2109.03108v2`); DOI: https://doi.org/10.22049/CCO.2022.27751.1343; *Communications in Combinatorics and Optimization*, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following five mathematical discrepancies were identified in the compiled LaTeX source
(`main.tex`, `arXiv:2109.03108v2`) by Phanjoubam Chinglensana and
Sainkupar Mn Mawiong. Each discrepancy is local and repairable; every disproof and repaired
statement is proved under standard Lean axioms inside `namespace Papers.arxiv_2109_03108`.

1. **Example 2.2(iii) — $(2, 2)$-edge count in $\overline{P_n}$**
   (`main.tex:131`, `arXiv:2109.03108v2`)
   - **Statement in source**: For $n \ge 3$, the complement of the path graph $P_n$ has
     $\binom{n - 4}{2}$ edges of type $(2, 2)$.
   - **Discrepancy**: For $n \ge 3$, $P_n$ has $n - 2$ interior vertices of degree $2$ forming a
     path $P_{n - 2}$ of $n - 3$ edges, so the number of non-adjacent pairs of degree-$2$ vertices
     in $P_n$ is $\binom{n - 2}{2} - (n - 3) = \binom{n - 3}{2}$, not $\binom{n - 4}{2}$. On
     $P_5$, $\overline{P_5}$ has $1$ edge of type $(2, 2)$ whereas $\binom{5 - 4}{2} = 0$. Note
     that the subsequent formula
     $\overline{SO}(P_n) = [(n - 4)(n - 3) + 1]\sqrt{2} + 2(n - 3)\sqrt{5}$ in Example 2.2(iii)
     uses the true count $\binom{n - 3}{2}$ and is valid as stated.
   - **Formalization**:
     - Disproofs: `Papers.arxiv_2109_03108.pathGraph_five_degTwo_compl_count_ne`,
       `Papers.arxiv_2109_03108.not_forall_degPairEdges_pathGraph_two_two_eq_sub_four`
     - Repaired count & formula: `Papers.arxiv_2109_03108.card_degPairEdges_pathGraph_two_two`,
       `Papers.arxiv_2109_03108.somborCoindex_pathGraph`

2. **Remark 3.1(i)–(ii) — Monotonicity of $\overline{SO}(G)$ under edge deletion and addition**
   (`main.tex:136–142`, `arXiv:2109.03108v2`)
   - **Statement in source**: For any graph $G$, (i) $\overline{SO}(G - e) > \overline{SO}(G)$ for
     every edge $e \in E(G)$, and (ii) $\overline{SO}(G + e) < \overline{SO}(G)$ for every non-edge
     $e = uv \notin E(G)$.
   - **Discrepancy**: Deleting an edge $e = uv$ adds $uv$ to $E(\overline{G})$ (contributing
     $\sqrt{(d_G(u) - 1)^2 + (d_G(v) - 1)^2}$), but simultaneously decreases $d_G(u)$ and $d_G(v)$
     by $1$ across all pre-existing non-edges incident to $u$ or $v$, which can outweigh the new
     term. In particular, deleting any edge from $C_5$ yields $P_5$ with
     $\overline{SO}(C_5 - e) = 3\sqrt{2} + 4\sqrt{5} < 10\sqrt{2} = \overline{SO}(C_5)$, and
     reversing the operation by adding the non-edge $s(0, 4)$ to $P_5$ yields $C_5$ with
     $\overline{SO}(P_5 + e) = 10\sqrt{2} > 3\sqrt{2} + 4\sqrt{5} = \overline{SO}(P_5)$. Thus both
     (i) and (ii) fail even weakly.
   - **Formalization**:
     - Disproofs: `Papers.arxiv_2109_03108.remark_3_1_i_counterexample_cycleGraph_five`,
       `Papers.arxiv_2109_03108.not_remark_3_1_i`,
       `Papers.arxiv_2109_03108.remark_3_1_ii_counterexample_pathGraph_five`,
       `Papers.arxiv_2109_03108.not_remark_3_1_ii`
     - Sharp repaired two-sided bounds and exact/strict universal-endpoint monotonicity:
       `Papers.arxiv_2109_03108.somborCoindex_deleteEdge_le`,
       `Papers.arxiv_2109_03108.somborCoindex_le_deleteEdge_add_compl_degrees`,
       `Papers.arxiv_2109_03108.somborCoindex_deleteEdge_of_universal`,
       `Papers.arxiv_2109_03108.somborCoindex_lt_deleteEdge_of_universal`,
       `Papers.arxiv_2109_03108.somborCoindex_sup_fromEdgeSet_of_almost_universal`,
       `Papers.arxiv_2109_03108.somborCoindex_sup_fromEdgeSet_lt_of_almost_universal`

3. **Theorem 3.8 — Upper bound and equality case for $\overline{SO}(G) + \overline{SO}(\overline{G})$**
   (`main.tex:212–227`, `arXiv:2109.03108v2`)
   - **Statement in source**:
     $\overline{SO}(G) + \overline{SO}(\overline{G}) \le 2\overline{M}_1(G) - (2 - \sqrt{2})\delta \binom{n}{2}$,
     with equality if $G$ is regular.
   - **Discrepancy**: In the proof (`main.tex:218`), applying Theorem 3.5 to $\overline{G}$ uses
     $\delta(G)$ in place of $\delta(\overline{G}) = n - 1 - \Delta(G)$. Consequently:
     - For the $3$-regular graph $G = \overline{C_6}$ ($n = 6$, $m = 9$, $\overline{m} = 6$,
       $\delta = 3$), the claimed inequality fails strictly:
       $\overline{SO}(\overline{C_6}) + \overline{SO}(C_6) = 36\sqrt{2} > 45\sqrt{2} - 18 = 2\overline{M}_1(\overline{C_6}) - (2 - \sqrt{2})\cdot 3 \cdot \binom{6}{2}$.
     - For the $2$-regular graph $G = C_6$ ($n = 6$, $m = 6$, $\overline{m} = 9$, $\delta = 2$),
       the claimed equality for regular graphs fails strictly:
       $\overline{SO}(C_6) + \overline{SO}(\overline{C_6}) = 36\sqrt{2} < 12 + 30\sqrt{2} = 2\overline{M}_1(C_6) - (2 - \sqrt{2})\cdot 2 \cdot \binom{6}{2}$.
   - **Repaired bound**: Using $\delta(\overline{G}) = n - 1 - \Delta(G)$ yields
     $\overline{SO}(G) + \overline{SO}(\overline{G}) \le 2\overline{M}_1(G) - (2 - \sqrt{2})\big(\delta(G)\overline{m} + \delta(\overline{G})m\big)$
     with equality whenever $G$ is regular, as well as the binomial corollary with
     $\min(\delta(G), \delta(\overline{G}))$ and conditional recovery of the printed inequality
     when $\delta(G) \le \delta(\overline{G})$.
   - **Formalization**:
     - Disproofs: `Papers.arxiv_2109_03108.theorem_3_8_counterexample_compl_cycleGraph_six`,
       `Papers.arxiv_2109_03108.not_theorem_3_8_literal`,
       `Papers.arxiv_2109_03108.theorem_3_8_regular_equality_counterexample_cycleGraph_six`
     - Repaired bounds & equality: `Papers.arxiv_2109_03108.theorem_3_8_repaired`,
       `Papers.arxiv_2109_03108.theorem_3_8_repaired_eq_of_isRegular`,
       `Papers.arxiv_2109_03108.theorem_3_8_repaired_maxDegree`,
       `Papers.arxiv_2109_03108.theorem_3_8_repaired_maxDegree_eq_of_isRegular`,
       `Papers.arxiv_2109_03108.theorem_3_8_repaired_min_choose_two`,
       `Papers.arxiv_2109_03108.theorem_3_8_of_minDegree_le_compl`

4. **Lemma 4.1 (``) — Equality characterization in the Pólya–Szegő inequality**
   (`main.tex:230–233`, `arXiv:2109.03108v2`)
   - **Statement in source**: Equality holds in the Pólya–Szegő inequality if and only if
     $p = m\frac{A}{a} / (\frac{A}{a} + \frac{B}{b})$ and
     $q = m\frac{B}{b} / (\frac{A}{a} + \frac{B}{b})$ are integers and $p$ terms satisfy
     $(a_k, b_k) = (a, B)$ while $q$ terms satisfy $(a_k, b_k) = (A, b)$.
   - **Discrepancy**: The `iff` omits the degenerate constant-bound case $a = A$ and $b = B$ with
     odd $m$. For $m = 1$ and $a_1 = b_1 = a = A = b = B = 1$, equality holds ($1 = 1$), yet
     $p = 1/2 \notin \mathbb{N}$.
   - **Formalization**:
     - Disproofs: `Papers.arxiv_2109_03108.polyaSzego_const_one_witness`,
       `Papers.arxiv_2109_03108.polyaSzego_literal_iff_false`
     - Repaired `iff`: `Papers.arxiv_2109_03108.polyaSzego_eq_iff`

5. **Corollary 5.8 — Sombor coindex of closed fences $C_n[K_2]$**
   (`main.tex:356–358`, `arXiv:2109.03108v2`)
   - **Statement in source**: $\overline{SO}(C_n[K_2]) = 5[2n(n - 3) + 4]\sqrt{2}$.
   - **Discrepancy**: Since $C_n[K_2]$ is $5$-regular on $2n$ vertices with
     $m = n \cdot 1 + n \cdot 2^2 = 5n$ edges, its complement has
     $\overline{m} = \binom{2n}{2} - 5n = 2n(n - 3)$ edges, so Theorem 5.7 gives
     $\overline{SO}(C_n[K_2]) = 5\overline{m}\sqrt{2} = 10n(n - 3)\sqrt{2}$ for all $n \ge 3$.
     The printed formula adds a spurious $+ 20\sqrt{2}$ term; in particular, $C_3[K_2] \cong K_6$
     has $\overline{SO}(C_3[K_2]) = 0 \neq 20\sqrt{2}$.
   - **Formalization**:
     - Disproofs: `Papers.arxiv_2109_03108.somborCoindex_closedFence_disproof`,
       `Papers.arxiv_2109_03108.not_forall_somborCoindex_closedFence_paper`
     - Repaired formula: `Papers.arxiv_2109_03108.somborCoindex_closedFence`

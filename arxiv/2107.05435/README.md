# Freiman $t$-Spread Principal Borel Ideals (`arXiv:2107.05435v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Guangjun Zhu, Yakun Zhao, and Yijun Cui**, *"Freiman $t$-spread principal
Borel ideals"* (`arXiv:2107.05435v1`).

## Formalization Notes

The notes below record statement discrepancies noted while formalizing Guangjun Zhu, Yakun Zhao, and
Yijun Cui, *"Freiman $t$-spread principal Borel ideals"* (`arXiv:2107.05435v1`).

### 1. Omitted $t \ge 2$ Condition in Introduction Summary Theorem, Item `(2)`

- **Source location**: `main.tex` (`arXiv:2107.05435v1`),
  Introduction, unnumbered/summary `Theorem` (``, lines 345–366), item `(2)` at
  line 349.
- **Statement in the Introduction**: For a $t$-spread monomial $u = \prod_{j=1}^d x_{i_j}$ of
  degree $d$ in $S = K[x_1, \dots, x_n]$ (under the paper's standing scope $t \ge 1$, lines 339 and
  342), item `(2)` states:
  > If $d = 2$, then $B_t(u)$ is Freiman if and only if $i_1 \le 2$, or $i_1 = 3$ and $i_2 = t + 3$.
- **Note**: Unlike items `(3)` and `(4)` of the same summary theorem (which separate $t = 1$
  from $t \ge 2$), item `(2)` omits the condition $t \ge 2$ on the disjunct "$i_1 = 3$ and
  $i_2 = t + 3$". In Section 2, the main degree-$2$ theorem (Theorem 2.2, lines 439–444, which
  carries the duplicate LaTeX label ``) states the sharp split accurately:
  - `(a)` if $t = 1$, $B_t(u)$ is Freiman if and only if $i_1 \le 2$;
  - `(b)` if $t \ge 2$, $B_t(u)$ is Freiman if and only if $i_1 \le 2$, or $i_1 = 3$ and
    $i_2 = t + 3$.

  When $t = 1$, $n = 4$, and $u = x_3 x_4 \in K[x_1, x_2, x_3, x_4]$, the monomial $u$ is
  $1$-spread of degree $2$ and satisfies $i_1 = 3$ and $i_2 = t + 3 = 4$. However, as shown in Case
  `(3)` of the authors' own proof of Theorem 2.2 (`main.tex`, lines 472–474),
  $\mathcal{G}(B_1(x_3 x_4)) = \{x_1 x_2, x_1 x_3, x_1 x_4, x_2 x_3, x_2 x_4, x_3 x_4\}$ has sorted
  graph containing the induced $4$-cycle $x_1 x_2 - x_2 x_3 - x_3 x_4 - x_1 x_4$ (equivalently,
  $\mu(I) = 6$, $\ell(I) = 4$, $\ell(I)\mu(I) - \binom{\ell(I)}{2} = 18$, whereas
  $\mu(I^2) = 19 \neq 18$), so $B_1(x_3 x_4)$ is not a Freiman ideal.
- **Formalized counterexample**: Over any field `K`, with $0$-based variable tuple
  `![2, 3] : Fin 2 → Fin 4` corresponding to $u = x_3 x_4$ ($i_1 = 3$, $i_2 = 4$),
  `Papers.arxiv_2107_05435.not_isFreimanIdeal_tSpreadBorel_intro_degTwo_counterexample` and
  `Papers.arxiv_2107_05435.not_forall_intro_degTwo_unrepaired` in
  `Papers/arxiv_2107_05435/Classification.lean` (together with the rational specialization
  `MvPolynomial.not_isFreimanIdeal_tSpreadBorel_fin_four` in
  `PaperLib/RingTheory/SortableIdeal/Freiman.lean` and explicit $4$-cycle embedding
  `Papers.arxiv_2107_05435.cycleFourEmbeddingTSpreadBorelDegTwoOne` in
  `Papers/arxiv_2107_05435/BorelSortedGraph.lean`) verify that all standing and local hypotheses
  hold while
  `¬ MvPolynomial.IsFreimanIdeal (MvPolynomial.tSpreadBorel 1 (MvPolynomial.tupleMonomial K (![2, 3] : Fin 2 → Fin 4)))`.
- **Formalized statement**: Restoring $t \ge 2$ (`2 ≤ t`) on the second disjunct — matching Theorem
  2.2 `(a)` and `(b)` — yields the exact characterization proved over every field `K` in
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_iff`,
  `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_deg_eq_two_iff`, and the unified
  classification `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_tupleMonomial_iff` in
  `Papers/arxiv_2107_05435/Classification.lean`.

## Source & Attribution

- **Title**: *Freiman $t$-spread principal Borel ideals*
- **Authors / Creators**: Guangjun Zhu, Yakun Zhao, and Yijun Cui
- **Source**: [https://arxiv.org/abs/2107.05435](https://arxiv.org/abs/2107.05435) (formalized
  version: `arXiv:2107.05435v1`, 2021)
- **Copyright**: Copyright © 2021 Guangjun Zhu, Yakun Zhao, and Yijun Cui. Retained under the
  Creative Commons Attribution 4.0 International license.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work and this adaptation are provided "as-is", without
  warranties or representations of any kind, as set forth in Section 5 of `CC BY 4.0`.
- **Modification / Adaptation Notice**: The Lean 4 formalization in `Papers/arxiv_2107_05435.lean`
  and `Papers/arxiv_2107_05435/*.lean`, together with `README.md`, is an
  AI-generated formal mathematical adaptation modified from the `arXiv:2107.05435v1` preprint.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by
  Guangjun Zhu, Yakun Zhao, and Yijun Cui, or any licensor.

## Mathematical Scope

All compiled definitions, lemmas, and theorems of `arXiv:2107.05435v1` (Introduction and Sections
1–2) are formalized unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproven conjecture hypotheses.

### Canonical Algebraic and Combinatorial Carriers

Let $K$ be a field (`[Field K]`) and $S = K[x_1, \dots, x_n]$ be modeled as the multivariate
polynomial ring `MvPolynomial (Fin n) K`, where $1$-based variable indices
$i_{k+1} \in \{1, \dots, n\}$ correspond to $0$-based finite ordinals `(idx k).val + 1` for
`idx : Fin d → Fin n`:

- **Equigenerated monomial ideals, fiber cones, analytic spread, and Freiman ideals**
  (`PaperLib/RingTheory/SortableIdeal/Equigenerated.lean`,
  `PaperLib/RingTheory/SortableIdeal/FiberCone.lean`,
  `PaperLib/RingTheory/SortableIdeal/AnalyticSpread.lean`,
  `PaperLib/RingTheory/SortableIdeal/FreimanInequality.lean`):
  - `MvPolynomial.monomialGenCount I`: cardinality $\mu(I) = |\mathcal{G}(I)|$ of the Dickson
    minimal monomial generating set `MvPolynomial.minimalMonomialFinset I`.
  - `MvPolynomial.gradedFiberCone I` and `MvPolynomial.gradedAnalyticSpread I`: the fiber cone
    $\mathcal{F}(I) = \bigoplus_{k \ge 0} I^k / \mathfrak{m} I^k$ over the homogeneous maximal
    ideal $\mathfrak{m} = (x_0, \dots, x_{n-1})$ and its Krull dimension $\ell(I)$, together with
    its monomial-subalgebra and toric-quotient presentations, rational linear/affine rank formulas,
    and the Herzog–Mohammadi Saem–Zamani Freiman inequality
    $\mu(I^2) \ge \ell(I)\mu(I) - \binom{\ell(I)}{2}$ (`MvPolynomial.freiman_inequality`).
  - `MvPolynomial.IsFreimanIdeal I`: an equigenerated monomial ideal attaining equality
    $\mu(I^2) = \ell(I)\mu(I) - \binom{\ell(I)}{2}$.
- **Sturmfels's sorting operator, sortable ideals, and sorted graphs**
  (`PaperLib/RingTheory/SortableIdeal/PrefixSum.lean`,
  `PaperLib/RingTheory/SortableIdeal/Sorting.lean`,
  `PaperLib/RingTheory/SortableIdeal/CliqueWeight.lean`,
  `PaperLib/RingTheory/SortableIdeal/CliqueBasis.lean`,
  `PaperLib/RingTheory/SortableIdeal/ShellingOrder.lean`,
  `PaperLib/RingTheory/SortableIdeal/Shelling.lean`,
  `PaperLib/RingTheory/SortableIdeal/Freiman.lean`):
  - `Finsupp.sortExpPair` and `MvPolynomial.sortMonomialPair`: parity-alternating sorting of
    exponent vectors and monic monomials, `MvPolynomial.IsSortableIdeal`, and the sorted simple
    graph `MvPolynomial.sortedGraph I` ($G_{I,s}$).
  - `MvPolynomial.IsSortableIdeal.isFreimanIdeal_iff_isChordal_sortedGraph` and
    `MvPolynomial.IsSortableIdeal.not_isFreimanIdeal_of_cycleGraph_embedding`: Herzog–Zhu's theorem
    that a sortable monomial ideal over a field is Freiman if and only if $G_{I,s}$ is chordal,
    proved via Brugesser–Mani lower-hull shelling of maximal cliques of $G_{I,s}$.
- **$t$-spread monomials, strongly stable ideals, and principal Borel ideals**
  (`PaperLib/RingTheory/SortableIdeal/TSpread.lean`,
  `PaperLib/RingTheory/SortableIdeal/PrincipalBorel.lean`,
  `PaperLib/RingTheory/SortableIdeal/Freiman.lean`):
  - `Fin.IsTSpreadTuple t idx`, `MvPolynomial.tupleMonomial R idx`,
    `MvPolynomial.IsTSpreadStronglyStable t I`, and `MvPolynomial.tSpreadBorel t u` ($B_t(u)$, the
    least $t$-spread strongly stable ideal containing $u$), together with Ene–Herzog–Qureshi
    sortability (`MvPolynomial.isSortableIdeal_tSpreadBorel_tupleMonomial`).

## Module & Theorem Mapping

Umbrella entry point: `Papers/arxiv_2107_05435.lean`.

| Paper item (`arXiv:2107.05435v1`) | Module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Intro Theorem `(1)`–`(6)` (``, lines 345–366) | `Papers/arxiv_2107_05435/Classification.lean` | `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_deg_eq_one`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_deg_eq_two_iff` (repaired `(2)`), `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_two_le_iff`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_one_iff`, `Papers.arxiv_2107_05435.not_isFreimanIdeal_tSpreadBorel_of_two_le_zero`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_tupleMonomial_iff` |
| Section 1, [EHQ, Prop. 3.1] & Theorem 1.1 (``, lines 404–415) | `PaperLib/RingTheory/SortableIdeal/Freiman.lean`, `Papers/arxiv_2107_05435/Classification.lean` | `MvPolynomial.isSortableIdeal_tSpreadBorel_tupleMonomial`, `MvPolynomial.IsSortableIdeal.isFreimanIdeal_iff_isChordal_sortedGraph`, `MvPolynomial.IsSortableIdeal.not_isFreimanIdeal_of_cycleGraph_embedding`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_iff_isChordal_sortedGraph` |
| Graph-theoretic chordality & sorted-graph transport tools | `Papers/arxiv_2107_05435/CycleObstruction.lean` | `Papers.arxiv_2107_05435.cycleGraphFourEmbedding`, `Papers.arxiv_2107_05435.not_isChordal_of_cycleFour`, `Papers.arxiv_2107_05435.isChordal_of_universal_clique_chain`, `Papers.arxiv_2107_05435.tSpreadBorelSortedGraphIso`, `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_iff` |
| Section 2, degree-$1$ case (`main.tex`, line 426) | `Papers/arxiv_2107_05435/BorelSortedGraph.lean`, `Papers/arxiv_2107_05435/Classification.lean` | `Papers.arxiv_2107_05435.sortedGraph_tSpreadBorel_tupleMonomial_fin_one_eq_top`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_X`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_fin_one` |
| Section 2, Lemma 2.1 (``, line 431) | `Papers/arxiv_2107_05435/BorelSortedGraph.lean`, `Papers/arxiv_2107_05435/Classification.lean` | `Papers.arxiv_2107_05435.sortedGraph_tSpreadBorel_eq_top_of_init_eq_mul`, `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_init_eq_mul`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_init_eq_mul` |
| Section 2, Theorem 2.2 `(a)`, `(b)` (``, line 439) | `Papers/arxiv_2107_05435/BorelSortedGraph.lean`, `Papers/arxiv_2107_05435/Classification.lean` | `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_degTwo_iff`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_one_iff`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_of_two_le_iff`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_degTwo_iff` |
| Section 2, Theorem 2.3 (``, line 486) | `Papers/arxiv_2107_05435/BorelSortedGraph.lean`, `Papers/arxiv_2107_05435/Classification.lean` | `Papers.arxiv_2107_05435.sortedGraph_tSpreadBorel_eq_top_of_eq_mul_add_one`, `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_eq_mul_add_one`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_eq_mul_add_one` |
| Section 2, Theorem 2.4 (``, line 497) | `Papers/arxiv_2107_05435/BorelSortedGraph.lean`, `Papers/arxiv_2107_05435/Classification.lean` | `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_init_add_one_last_add_two`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_init_add_one_last_add_two` |
| Section 2, Theorem 2.5 `(1)`, `(2)` (``, line 538) | `Papers/arxiv_2107_05435/BorelSortedGraph.lean`, `Papers/arxiv_2107_05435/Classification.lean` | `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_one_iff`, `Papers.arxiv_2107_05435.not_isChordal_sortedGraph_tSpreadBorel_of_two_le_zero`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_one_iff`, `Papers.arxiv_2107_05435.not_isFreimanIdeal_tSpreadBorel_of_two_le_zero` |
| Section 2, Lemma 2.6 (``, line 570) | `Papers/arxiv_2107_05435/ShiftMap.lean`, `Papers/arxiv_2107_05435/Classification.lean` | `Papers.arxiv_2107_05435.shiftTSpreadTuple`, `Papers.arxiv_2107_05435.tSpreadShiftAlgHom`, `Papers.arxiv_2107_05435.tSpreadBorelSortedGraphShiftIso`, `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_tSpreadShiftAlgHom_iff`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_tSpreadShiftAlgHom_iff` |
| Section 2, Theorem 2.7 `(1)`, `(2)` (``, line 584) | `Papers/arxiv_2107_05435/ZeroStartChordal.lean`, `Papers/arxiv_2107_05435/Classification.lean` | `Papers.arxiv_2107_05435.isChordal_sortedGraph_tSpreadBorel_of_zero_eq_zero_iff`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_eq_one_iff`, `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_zero_eq_zero_of_two_le_iff` |

### Formalization Notes & Formalization notes

- **Generalization of Lemma 2.1 (``)**: Lemma 2.1 in the paper assumes
  $i_d > (d - 1)t + 1$; `Papers.arxiv_2107_05435.isFreimanIdeal_tSpreadBorel_of_init_eq_mul` drops
  this strict inequality and holds for all $i_d \ge (d - 1)t + 1$, covering the singleton principal
  ideal case $i_d = (d - 1)t + 1$ used in the recursive reductions of Theorems 2.2 and 2.7.
- **Introduction item `(2)` $t \ge 2$ condition**: See `## Formalization Notes` for details on the $t \ge 2$
  hypothesis omitted in item `(2)` of the Introduction summary theorem (and present in Section 2,
  Theorem 2.2), along with its formalized $t = 1$ counterexample $u = x_3 x_4$.

# Ramsey Numbers of Trails (`arXiv:2109.00734v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Masatoshi Osumi, *Ramsey Numbers of Trails*, proving all definitions,
lemmas, figures, computational table entries, lower bounds, upper bounds, and asymptotic
conclusions of `arXiv:2109.00734v1` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), without custom axioms or `sorry`.

## Formalization Notes

All main theorem statements (Theorems 1 and 2, Lemmas 1–4, Figures 1–5, Table 1, and Section 5
conclusions) in Masatoshi Osumi, *Ramsey Numbers of Trails* (`arXiv:2109.00734v1`), hold as
stated and are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). During formalization, three local discrepancies were identified in intermediate proof
steps of `main.tex`; each is accompanied below by a formal
counterexample and a repaired proof step in [`Errata.lean`](Papers/arxiv_2109_00734/Errata.lean).

### 1. Even-$n$ Construction in Case 2-2 of Lemma 3 (`n = 6, k = 9`)

- **Source location (`arXiv:2109.00734v1`)**: `main.tex`, proof of
  Lemma 3 (``), Case 2 (`|E| = 2k - 3`, line 457) and Case 2-2 ($n$ even,
  lines 516–523).
- **Note**: In Case 2, the bound $k \ge 7$ yields $n = (1 + \sqrt{16k - 23}) / 2 > 5$, so
  $n = 6$ (corresponding to $k = 9$, $\binom{6}{2} = 15 = 2 \cdot 9 - 3$) falls within the standing
  assumptions of Case 2-2. The proof defines
  $G = K_n - E_c - \{\{v_i, v_{n/2 + i}\} \mid 1 \le i \le n/2\}$ and states that $G$ is
  connected and Eulerian, containing a trail with $2k - 2 - 3n/2 \ge k + 2 - n$ vertices. At
  $n = 6, k = 9$, however, deleting the 6-cycle and the three antipodal edges from $K_6$ leaves
  two disjoint triangles $C_3 \sqcup C_3$, which is disconnected, not Eulerian, and has maximum
  trail order $4 < 5 = k + 2 - n$.
- **Lean verification and repair**:
  - Counterexample: [`erratum_one_case_2_2_counterexample`](Papers/arxiv_2109_00734/Errata.lean) proves for $n = 6, k = 9$
    that `Even 6`, `5 < 6`, `(⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 2 * 9 - 3`, yet
    `¬ (baseEulerianGraph 6).Connected`, `¬ (baseEulerianGraph 6).IsActiveConnected`, and
    `¬ (baseEulerianGraph 6).HasTrailOfVertices 5`.
  - Repair: [`erratum_one_case_2_2_repaired`](Papers/arxiv_2109_00734/Errata.lean) proves connectedness, active
    connectedness, and even degrees of `baseEulerianGraph n` for all even $n \ge 8$, while
    `LowerBound.lean` (`n6k9AvoidGraph` / `lemma_three_avoid_subgraph`) handles $n = 6, k = 9$ via
    an explicit 6-vertex graph with 8 edges and all 6 degrees odd (whose complement has $7 < 8$
    edges).

### 2. Edge-Count Bound in the Reduction of Theorem 1 ($k \ge 7$)

- **Source location (`arXiv:2109.00734v1`)**: `main.tex`, proof of
  Theorem 1 (``) when $k \ge 7$ (lines 429–441), invoking Lemma 3
  (``, lines 418–424).
- **Note**: Lemma 3 establishes the existence of an avoiding $n$-vertex graph under the
  hypothesis that $K_n$ has **at most $2k - 2$ edges** (lines 420–421). The proof of Theorem 1
  (lines 430–433), however, chooses $n$ to be the number of vertices of a complete graph with at
  most $2k - 1$ edges and cites Lemma 3 to conclude $R(\mathcal{T}_k, \mathcal{T}_k) \ge n$. At
  $k = 8$ and $n = 6$, we have $\binom{6}{2} = 15 = 2 \cdot 8 - 1$, yet $R(\mathcal{T}_8,
  \mathcal{T}_8) = 6$ (Table 1), so no 6-vertex graph avoids $\mathcal{T}_8$ in both itself and
  its complement. (Furthermore, $\lceil (1 + \sqrt{16k - 7}) / 2 \rceil$ is in general strictly
  greater than the integer vertex count of any $K_n$ with $\binom{n}{2} \le 2k - 1$.)
- **Lean verification and repair**:
  - Counterexample: [`erratum_two_edge_bound_counterexample`](Papers/arxiv_2109_00734/Errata.lean) proves `7 ≤ 8` and
    `(⊤ : SimpleGraph (Fin 6)).edgeFinset.card = 2 * 8 - 1`, together with the nonexistence of any
    6-vertex graph avoiding `trailGraphClass 8` in both itself and its complement.
  - Repair: [`erratum_two_theorem_one_deduction_repaired`](Papers/arxiv_2109_00734/Errata.lean) (used in
    `theorem_one_lower_bound_ge_seven`) sets
    $n = \lceil (1 + \sqrt{16k - 7}) / 2 \rceil - 1$; then $n < (1 + \sqrt{16k - 7}) / 2$ implies
    $\binom{n}{2} < 2k - 1$, hence $\binom{n}{2} \le 2k - 2$, so Lemma 3 applies to $K_n$ and gives
    $R(\mathcal{T}_k, \mathcal{T}_k) > n$, i.e.
    $R(\mathcal{T}_k, \mathcal{T}_k) \ge \lceil (1 + \sqrt{16k - 7}) / 2 \rceil$.

### 3. Concatenated Trail Length in Case 3-3-2 of Theorem 2

- **Source location (`arXiv:2109.00734v1`)**: `main.tex`, proof of
  Theorem 2 (``), Case 3-3-2 (lines 885–886).
- **Note**: In Case 3-3-2, $X$ has $2|B| = 2(|U| - 4)$ edges and $T'$ has $|W|$ vertices
  (hence $|W| - 1$ edges). Concatenating $X$, the two bridging edges $\{t, u_1\}$ and $\{u_1, w\}$,
  $T'$, and the final edge $\{x, u_{k-1}\}$ produces
  $Y = X \{t, u_1\} u_1 \{u_1, w\} T' \{x, u_{k-1}\} u_{k-1}$ with
  $2(|U| - 4) + 2 + (|W| - 1) + 1 = 2|U| + |W| - 6$ edges and
  $2|U| + |W| - 5 = k + |U| - 5$ vertices, rather than $2|U| + |W| - 5$ edges and
  $2|U| + |W| - 4 = k + |U| - 4$ vertices as written on lines 885–886. Because $k \ge 11$ and
  $|U| > \lfloor k / 2 \rfloor$, the true vertex count still satisfies
  $k + |U| - 5 \ge k + (\lfloor k / 2 \rfloor + 1) - 5 \ge k + 1 > k$.
- **Lean verification and repair**:
  - Exact length identity & witness: [`erratum_three_concatenated_trail_length`](Papers/arxiv_2109_00734/Errata.lean)
    establishes the exact edge count `2 * U.card + W.card - 6` and vertex-sequence length
    `2 * U.card + W.card - 5`, and [`erratum_three_witness_k11`](Papers/arxiv_2109_00734/Errata.lean) exhibits an
    explicit 11-vertex graph with $|U| = 6$, $|W| = 5$ where the concatenated walk $Y$ is a valid
    trail with $11 \ne 12$ edges and $12 \ne 13$ vertices.
  - Repair: [`erratum_three_case_3_3_2_repaired`](Papers/arxiv_2109_00734/Errata.lean) confirms `k < 2 * u + w - 5` for
    `11 ≤ k`, `k / 2 < u`, and `u + w = k` (matching `upper_bound_case_3_3_2` in `UpperBound.lean`).

## Source & Attribution

- **Title**: *Ramsey Numbers of Trails*
- **Author(s)**: Masatoshi Osumi
- **Copyright**: Copyright © 2021 Masatoshi Osumi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00734 (`arXiv:2109.00734v1`); DOI: https://doi.org/10.1587/transfun.2021DMP0003; arXiv cs.DM (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Scope**: Complete formalization of all mathematical content in `main.tex` (`arXiv:2109.00734v1`). All stated main theorems, lemmas, and Table 1 exact values hold verbatim. Three intermediate proof-step discrepancies discovered during formalization are documented with formal counterexamples and repaired proof steps in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2109_00734/Errata.lean).
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Section-to-Module Map

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1–2: Graph-class Ramsey $R(\mathcal{C}, \mathcal{C}')$, $\mathcal{T}_k$, $R(\mathcal{T}_k, \mathcal{T}_\ell)$ | [`ClassRamsey.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Ramsey/ClassRamsey.lean), [`EulerianTrails.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/EulerianTrails.lean), [`TrailClass.lean`](Papers/arxiv_2109_00734/TrailClass.lean) | `SimpleGraph.classRamseyNumber₂`, `SimpleGraph.IsTrailGraph`, `SimpleGraph.HasTrailOfVertices`, `trailGraphClass`, `trailRamseyNumber` |
| Sec. 2 (``): $P_4, C_3 \in \mathcal{T}_4$ | [`Preliminaries.lean`](Papers/arxiv_2109_00734/Preliminaries.lean) | `trail_figure_one` |
| Sec. 2 (Lemma 1, `\cite{GG}`) & trivial bound | [`Preliminaries.lean`](Papers/arxiv_2109_00734/Preliminaries.lean) | `lemma_one_gerencser_gyarfas`, `trivial_upper_bound_add_div`, `trivial_upper_bound` |
| Sec. 2: Search invariants $\mathrm{t}(G)$, $\mathrm{value}(n)$ | [`Preliminaries.lean`](Papers/arxiv_2109_00734/Preliminaries.lean) | `maxTrailOrder`, `minMaxTrailOrder`, `trailRamseyNumber_eq_of_minMaxTrailOrder_lt_le` |
| Sec. 2 (``): Exact values $2 \le k \le 10$ | [`Preliminaries.lean`](Papers/arxiv_2109_00734/Preliminaries.lean) | `minMaxTrailOrder_one`–`minMaxTrailOrder_seven`, `table_one_values` |
| Sec. 3 (``, ``, ``): Small witnesses | [`LowerBound.lean`](Papers/arxiv_2109_00734/LowerBound.lean) | `k4_figure_two_witness`, `k5_figure_three_witness`, `k6_figure_four_witness` |
| Sec. 3 (Lemma 2, ``) | [`LowerBound.lean`](Papers/arxiv_2109_00734/LowerBound.lean) | `lemma_two_vertices_of_completeGraph` |
| Sec. 3 (Lemma 3, ``) | [`LowerBound.lean`](Papers/arxiv_2109_00734/LowerBound.lean) | `baseEulerianGraph`, `exists_avoid_graph_of_seven_le`, `lemma_three_avoid_subgraph` |
| Sec. 3 (Theorem 1, ``) | [`LowerBound.lean`](Papers/arxiv_2109_00734/LowerBound.lean) | `theorem_one_lower_bound_le_six`, `theorem_one_lower_bound_ge_seven`, `theorem_one_lower_bound` |
| Sec. 4 (Lemma 4, ``) | [`UpperBound.lean`](Papers/arxiv_2109_00734/UpperBound.lean) | `lemma_four_bipartite_trail` |
| Sec. 4 (Figure 5, ``) | [`UpperBound.lean`](Papers/arxiv_2109_00734/UpperBound.lean) | `figure_five_cycle_in_bipartite` |
| Sec. 4 (Theorem 2, ``) | [`UpperBound.lean`](Papers/arxiv_2109_00734/UpperBound.lean) | `theorem_two_upper_bound` |
| Sec. 5 (Conclusion) | [`UpperBound.lean`](Papers/arxiv_2109_00734/UpperBound.lean) | `section_five_exact_small`, `section_five_asymptotic_bounds`, `section_five_sqrt_lower_bound` |
| Proof-step discrepancies & repairs | [`Errata.lean`](Papers/arxiv_2109_00734/Errata.lean) | `erratum_one_*`, `erratum_two_*`, `erratum_three_*` |

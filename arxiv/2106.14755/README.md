# Counting Divisions of a $2 \times n$ Rectangular Grid

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacob Brown, *Counting Divisions of a $2\times n$ Rectangular Grid* (`arXiv:2106.14755`).

## Formalization Notes

All entries below refer to the compiled LaTeX source (`main.tex` and `formula_tables.tex`) of Jacob Brown, *Counting Divisions of a $2\times n$ Rectangular Grid* (`arXiv:2106.14755`). Each entry is accompanied by a compiling Lean 4 counterexample on the canonical grid-graph and `Finpartition` carriers and a proved amended theorem in `namespace Papers.arxiv_2106_14755`.

### 1. Table 1 (`formula_tables.tex:7`, ``): Closed Form for $s_5(n)$

- **Compiled source statement**: Table 1 gives
  $$s_5(n) = \frac{25}{1008}n^7 - \frac{37}{180}n^6 + \frac{71}{72}n^5 - \frac{107}{36}n^4 + \frac{751}{144}n^3 - \frac{217}{45}n^2 + \frac{149}{84}n.$$
- **Note**: This polynomial is the unique degree-$7$ interpolant through $(0, 0)$ and $(n, s_5(n))$ for $n = 1, \dots, 7$, so it agrees with $s_5(n)$ for $1 \le n \le 7$ (`paperSepPoly5_eq_sepDivisionCount_of_le_seven`, with value $0$ at $n = 0$, `paperSepPoly5_eval_zero`). However, the true polynomial matching $s_5(n)$ for all $n \ge 1$ has constant term $-3 \ne 0$, and at $n = 8$ the printed formula evaluates to $20642$ whereas $s_5(8) = 20645$.
- **Lean counterexample**: `Papers.arxiv_2106_14755.paperSepPoly5_ne_sepDivisionCount_eight` (`Papers/arxiv_2106_14755/ClosedForms.lean`).
- **Formalized statement**: `Papers.arxiv_2106_14755.sepDivisionCount_five` and `sepDivisionCount_five_eq_eval` prove for all $n \ge 1$:
  $$s_5(n) = \frac{8}{315}n^7 - \frac{2}{9}n^6 + \frac{53}{45}n^5 - \frac{149}{36}n^4 + \frac{416}{45}n^3 - \frac{455}{36}n^2 + \frac{1003}{105}n - 3.$$

### 2. Table 2 (`formula_tables.tex:19`, ``): Closed Form for $d_5(n)$

- **Compiled source statement**: Table 2 gives
  $$d_5(n) = \frac{2}{315}n^8 + \frac{2}{15}n^6 - \frac{1}{5}n^5 + \frac{49}{120}n^4 - \frac{7}{12}n^3 + \frac{1139}{2520}n^2 - \frac{13}{60}n.$$
- **Note**: This polynomial is shifted by one unit in $n$: it evaluates to $d_5(n + 1)$ rather than $d_5(n)$ for every $n \ge 1$ (`paperDivPoly5_eq_divisionCount_succ`). In particular, at $n = 2$ a $2 \times 2$ board has only $4$ squares so $d_5(2) = 0$, while the printed formula evaluates to $7 = d_5(3)$.
- **Lean counterexample**: `Papers.arxiv_2106_14755.paperDivPoly5_ne_divisionCount_two` (`Papers/arxiv_2106_14755/ClosedForms.lean`).
- **Formalized statement**: `Papers.arxiv_2106_14755.divisionCount_five` and `divisionCount_five_eq_eval` prove for all $n \ge 1$:
  $$d_5(n) = \frac{2}{315}n^8 - \frac{16}{315}n^7 + \frac{14}{45}n^6 - \frac{61}{45}n^5 + \frac{1387}{360}n^4 - \frac{1303}{180}n^3 + \frac{7417}{840}n^2 - \frac{2669}{420}n + 2.$$

### 3. Section 3 (`main.tex:210–228`, ``, ``): Range of $k$ in the Summation Identities

- **Compiled source statement**: Section 3 states Equations (1) and (2),
  $$s_k(n) = \sum_{j=1}^{n-1} \bigl(d_{k-2}(j) + 2 d_{k-1}(j)\bigr), \qquad d_k(n) = \sum_{j=1}^{n-1} \bigl(d_{k-2}(j) + 3 d_{k-1}(j) + 2 s_k(j)\bigr),$$
  by telescoping Theorems 1 and 2 down to $n = 0$ with $d_k(0) = s_k(0) = 0$.
- **Note**: Because Theorems 1 and 2 apply to boards with $n \ge 1$ (where the rightmost squares $x_{2n-2}, x_{2n-1}$ exist), telescoping from $n$ stops at $n = 1$ and leaves initial terms $s_k(1)$ and $d_k(1)$. For $k = 2$, $s_2(1) = d_2(1) = 1 \ne 0$, so both right-hand sides vanish at $n = 1$ while the left-hand sides equal $1$ (similarly $d_1(1) = 1 \ne 0$). For $k \ge 3$—which is the exact range needed for the inductive step of Theorem 3 after base cases $k = 1, 2$—the boundary values $s_k(1) = d_k(1) = 0$ vanish and both equations hold for all $n \ge 1$.
- **Lean counterexamples**: `Papers.arxiv_2106_14755.sep_summation_counterexample_two` and `Papers.arxiv_2106_14755.div_summation_counterexample_two` (`Papers/arxiv_2106_14755/PolynomialForms.lean`).
- **Amended theorems**: `Papers.arxiv_2106_14755.sepDivisionCount_eq_sum_add_init` and `divisionCount_eq_sum_add_init` (for all $k \ge 2$, $n \ge 1$, retaining $s_k(1)$ and $d_k(1)$), and `sepDivisionCount_eq_sum` and `divisionCount_eq_sum` (Equations (1) and (2) for all $k \ge 3$, $n \ge 1$).

### 4. Introduction (`main.tex:42`): Parity Condition in the Index-Based Adjacency Rule

- **Compiled source statement**: After defining two squares to be adjacent if and only if they share an edge and indexing squares column-by-column as $x_0, x_1, \dots, x_{2n-1}$, `main.tex:42` states that $(x_i, x_j)$ is an adjacent pair (for $i < j$) if "$i + 1 = j$ or if $i + 2 = j$".
- **Note**: When $i$ is odd, $x_i$ lies in the bottom row of column $(i - 1)/2$ while $x_{i+1}$ lies in the top row of the next column; these two squares meet only at a corner and do not share an edge (for example, $x_1 = (1, 0)$ and $x_2 = (0, 1)$ on the $2 \times 2$ board).
- **Lean counterexample**: `Papers.arxiv_2106_14755.not_adj_squareEquiv_one_two` (`Papers/arxiv_2106_14755/Defs.lean`).
- **Amended characterization**: `Papers.arxiv_2106_14755.rectGridGraph_adj_squareEquiv_symm_iff` proves that for $i < j$, $x_i$ and $x_j$ are adjacent in `Combinatorics.Grid.rectGridGraph 2 n` if and only if $(i + 1 = j \land \text{Even } i) \lor i + 2 = j$.

### 5. Introduction (`main.tex:51`): Connectedness vs. Absence of Isolated Squares in the Prose Definition of a Piece

- **Compiled source statement**: `main.tex:51` states: "A **piece** is a subset $P \subseteq S$ such that for each square $x_p \in P$, there exists at least one other square $x_q \in P$ such that $x_p$ and $x_q$ are adjacent."
- **Note**: Literally read, this condition excludes singleton pieces $\{x_p\}$ (which are immediately used in `main.tex:54` for $d_{2n}(n) = 1$ and in `main.tex:83` for Case (i) of Theorem 1) and admits disconnected subsets without isolated squares (such as $\{x_0, x_1, x_4, x_5\}$ on the $2 \times 3$ board). Throughout the paper (cf. `main.tex:30` and `main.tex:270`), a piece means a nonempty subset inducing a connected subgraph of the $2 \times n$ grid graph.
- **Lean counterexamples**: `Papers.arxiv_2106_14755.singleton_piece_counterexample` and `Papers.arxiv_2106_14755.disconnected_noIsolated_counterexample` (`Papers/arxiv_2106_14755/Defs.lean`).
- **Amended definition**: `Papers.arxiv_2106_14755.IsPiece` (`Papers/arxiv_2106_14755/Defs.lean`), defined via `SimpleGraph.Connected` of the induced subgraph of `Combinatorics.Grid.rectGridGraph 2 n`.

## Source & Attribution

- **Title**: *Counting Divisions of a $2\times n$ Rectangular Grid*
- **Author(s)**: Jacob Brown
- **Copyright**: Copyright © 2021 Jacob Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14755 (`arXiv:2106.14755v2`); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, base cases, theorems, worked examples, closed-form polynomial tables, and graph-theoretic observations in `main.tex` and `formula_tables.tex` (`arXiv:2106.14755`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Every definition and theorem is stated on canonical shared types: the $2 \times n$ board is modeled by `Combinatorics.Grid.rectGridGraph 2 n : SimpleGraph (Fin 2 × Fin n)` and divisions are modeled by `Finpartition (Finset.univ : Finset (Fin 2 × Fin n))` whose parts induce connected subgraphs. All declarations live in `namespace Papers.arxiv_2106_14755`.

### Standing Conventions and Statement Repairs

- **Positive board width ($n \ge 1$)**: Theorems 1–3, the two-piece and $k = 3, 4, 5$ closed-form polynomials, and the rightmost-square partition $\mathcal{D}_k(n) = \mathcal{S}_k(n) \sqcup \mathcal{T}_k(n)$ are stated for nonempty $2 \times n$ boards ($1 \le n$).
- **Piece-count bounds**: In Theorem 3, $d_k(n)$ is a polynomial of degree $2k - 2$ for every $k \ge 1$, and $s_k(n)$ is a polynomial of degree $2k - 3$ for every $k \ge 2$ (for $k = 1$, $s_1(n) = 0$ identically; for $k = 0$, $d_0(n) = s_0(n) = 0$ for $n \ge 1$).
- **Board-height superscript notation**: In `main.tex:74` and the Section 3 title (`main.tex:190`), the symbols $d_k^2(n)$ and $s_k^2(n)$ denote the height-$2$ grid counts $d_k(n)$ and $s_k(n)$ rather than squares, matching `main.tex:110–112, 151, 179, 217`.
- **Statement discrepancies**: Five discrepancies in `arXiv:2106.14755` (the Table 1 formula for $s_5(n)$, the Table 2 formula for $d_5(n)$, the $k \ge 3$ range of Equations (1) and (2), the index-based adjacency criterion at `main.tex:42`, and the prose piece description at `main.tex:51`) are documented in `## Formalization Notes`, each with a compiling Lean counterexample and a proved amended theorem.
- **Resolution of the Section 4 leading-coefficient conjecture**: In addition to proving Theorem 3's degree bounds, `PolynomialForms.lean` determines the exact leading coefficients $\mathrm{lc}(s_k) = \frac{2^{2k-3}}{(2k-3)!}$ ($k \ge 2$) and $\mathrm{lc}(d_k) = \frac{2^{2k-2}}{(2k-2)!}$ ($k \ge 1$), establishing strict monotonic decrease of $\mathrm{lc}(d_k)$ for all $k \ge 2$ (`leadingCoeff_divPoly_strictAnti`, matching the sequence $2, \frac{2}{3}, \frac{4}{45}, \frac{2}{315}$ listed at `main.tex:274`).

## Section-to-Module Map

| Source section (`main.tex` / `formula_tables.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Introduction & Definitions (`main.tex:42–65`, Figs. 1–2) | `Papers/arxiv_2106_14755/Defs.lean` | `squareEquiv`, `rectGridGraph_adj_squareEquiv_symm_iff`, `IsPiece`, `IsDivision`, `divisions`, `divisionCount`, `sepDivisions`, `togetherDivisions`, `IsCut`, `cutSet`, `divisionCount_zero`, `divisionCount_one`, `sepDivisionCount_one`, `divisionCount_two_mul`, `exampleDivision` |
| Section 1: Recursive Relationships (`main.tex:67–154`, Thms. 1–2) | `Papers/arxiv_2106_14755/Recursion.lean` | `isPiece_restrictSet`, `restrictDiv`, `divisionStepEquiv`, `sepDivisionStepEquiv`, `divisionCount_succ_split`, `divisionCount_succ`, `sepDivisionCount_succ`, `sepDivisionCount_two`, `divisionCount_two` |
| Section 2: Closed Forms for $k = 3, 4, 5$ (`main.tex:156–188`, Tables 1–2) | `Papers/arxiv_2106_14755/ClosedForms.lean` | `sepDivisionCount_three`, `divisionCount_three`, `example_three_step_sep`, `example_three_step_div`, `sepDivisionCount_four`, `divisionCount_four`, `sepDivisionCount_five`, `divisionCount_five`, `paperSepPoly5_ne_sepDivisionCount_eight`, `paperDivPoly5_ne_divisionCount_two`, `paperDivPoly5_eq_divisionCount_succ` |
| Section 3: Functional Forms & Degrees (`main.tex:190–259`, Eqs. (1)–(2), Thm. 3) & Section 4 Conjecture (`main.tex:274`) | `Papers/arxiv_2106_14755/PolynomialForms.lean` | `faulhaber_sum_Icc`, `faulhaberPoly`, `sumPoly`, `sepDivisionCount_eq_sum_add_init`, `divisionCount_eq_sum_add_init`, `sepDivisionCount_eq_sum`, `divisionCount_eq_sum`, `divPoly`, `sepPoly`, `existsUnique_poly_sepDivisionCount`, `existsUnique_poly_divisionCount`, `leadingCoeff_sepPoly`, `leadingCoeff_divPoly`, `eq_of_degree_le_of_eval_eq_on_finset`, `leadingCoeff_divPoly_strictAnti` |
| Section 4: Graph-Theoretic Edge-Removal Equivalence (`main.tex:270–272`) | `Papers/arxiv_2106_14755/EdgeCuts.lean` | `IsValidCutSet`, `validCutSets`, `divisionOfCutSet`, `divisionsEquivValidCutSets`, `divisionCount_eq_card_validCutSets`, `cutSet_exampleDivision_mem` |
| Entry point | `Papers/arxiv_2106_14755.lean` | Re-exports all five modules above |

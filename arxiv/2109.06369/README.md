# Scaffoldings of Totally Positive Matrices and Line Insertion (`arXiv:2109.06369v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Karel Casteels,
*Scaffoldings of Totally Positive Matrices and Line Insertion*, `arXiv:2109.06369v1` (`arXiv
math.RA`, submitted September 13, 2021). Every definition, construction, proposition, lemma,
theorem, corollary, and worked example in the preprint is formalized under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms or conditional
conjecture hypotheses.

## Formalization Notes

All notes below refer to the compiled LaTeX source `casteels1.tex`
of Karel Casteels, *Scaffoldings of Totally Positive Matrices and Line Insertion*,
`arXiv:2109.06369v1` (submitted September 13, 2021). The main theorems of the preprint hold without
modification; the three items below record minor typographical discrepancies in auxiliary notation
and worked examples, each accompanied by a compiling witness on the paper's canonical matrix and
digraph carriers in `Papers/arxiv_2109_06369/InsertionExamples.lean`.

---

### 1. Duplicated Subscript in the First Equation of Example 4.4 (Equation (5), `casteels1.tex:1032`)

- **Source text (`arXiv:2109.06369v1`, `casteels1.tex:1032`)**: In the running $3 \times 3$ row
  insertion example (Example 4.4), matching path-weight sums from row $2'$ to column
  $j = 1$ between $G^\Gamma_{1,3}(T'_2)$ (where $T_2 = \begin{bmatrix} 1 & 1 & 1 \end{bmatrix}$)
  and $G^{\reflectbox{L}}_{2,3}(T'_1)$ is printed as
  $$r_1 + r_2 + r_2 = q_1.$$
- **Intended formula**: Because the paths from row $2'$ to column $1$ in $G^\Gamma_{1,3}(T'_2)$
  with unit weights on row $3$ have weights $r_1$, $r_2 \cdot 1^{-1} \cdot 1 = r_2$, and
  $r_3 \cdot 1^{-1} \cdot 1 = r_3$ (matching Equation (4) at $j = 1$), the
  left-hand side is
  $$r_1 + r_2 + r_3 = q_1.$$
  Indeed, the continuation of the same example (`casteels1.tex:1150–1154`) gives the explicit
  solution $(r_1, r_2, r_3) = (1, 2, 6)$ and $(q_1, q_2, q_3) = (9, 2, 1)$, which satisfies
  $1 + 2 + 6 = 9 = q_1$ rather than $1 + 2 + 2 = 5 \neq 9$.
- **Lean formalization & counterexample**:
  - `Papers.arxiv_2109_06369.borderingTopEntry_botRowsMatrix_insertionExampleX` proves that the
    $j = 0$ (1-indexed $j = 1$) bordering expression equals `r 0 + r 1 + r 2`.
  - `Papers.arxiv_2109_06369.erratum_insertionExampleEqn1` verifies on `insertionExampleX` that
    `insertionExampleR = ![1, 2, 6]`, `insertionExampleQ = ![9, 2, 1]`, and
    `insertionExampleS = ![1, 1, 3]` satisfy `isRowInsertionSolution` and
    `r 0 + r 1 + r 2 = q 0`, while `r 0 + r 1 + r 1 ≠ q 0` (and in general any solution with
    `r 2 ≠ r 1` violates `r 0 + r 1 + r 1 = q 0`).

---

### 2. Second Positive-Turn Subscript in the Alternating Turn-Weight Formula (Notation 3.2(4), `casteels1.tex:140` & `casteels1.tex:471`)

- **Source text (`arXiv:2109.06369v1`, `casteels1.tex:140` and `casteels1.tex:471`)**: For a
  directed path $P \colon i \to j$ whose alternating sequence of turns is written as
  $((i, j_1), (i_2, j_1), (i_2, j_2), (i_3, j_2), \dots, (i_\ell, j))$, the third factor in the
  displayed turn-weight product is printed with subscripts $i_3 j_3$:
  $$w(P) = t_{i j_1} t_{i_2 j_1}^{-1} t_{i_3 j_3} \cdots t_{i_\ell, j_{\ell-1}}^{-1} t_{i_\ell j}.$$
- **Intended formula**: After the first $\Gamma$-turn at $(i, j_1)$ and first
  $\reflectbox{L}$-turn at $(i_2, j_1)$, the path moves horizontally along row $i_2$ to its second
  $\Gamma$-turn $(i_2, j_2)$ (and analogously for $\reflectbox{L}$-paths in $G^{\reflectbox{L}}_{m,n}(T)$),
  so the third factor is $t_{i_2 j_2}$:
  $$w(P) = t_{i j_1} t_{i_2 j_1}^{-1} t_{i_2 j_2} \cdots t_{i_\ell, j_{\ell-1}}^{-1} t_{i_\ell j}.$$
  In particular, for a path with two $\Gamma$-turns and one $\reflectbox{L}$-turn
  ($((i, j_1), (i_2, j_1), (i_2, j))$, $\ell = 2$), no index $i_3$ or $j_3$ exists in the turn
  sequence; this matches the explicit $3 \times 3$ expansions in Example 3.5 (`casteels1.tex:225`)
  and Example 3.14 (`casteels1.tex:479`).
- **Lean formalization & counterexamples**:
  - `Papers.arxiv_2109_06369.gammaTurnWeightFormula` and
    `Papers.arxiv_2109_06369.lTurnWeightFormula` prove that edge-product path weights equal the
    alternating product over the actual turn vertices (`gammaPathTurnWeight` / `lPathTurnWeight`).
  - `Papers.arxiv_2109_06369.erratum_turnWeight_secondGammaTurn_subscript`,
    `Papers.arxiv_2109_06369.erratum_turnWeight_fiveTurn_secondGammaTurn`, and
    `Papers.arxiv_2109_06369.erratum_lTurnWeight_secondLTurn_subscript` exhibit concrete 3-turn
    and 5-turn walks on entrywise positive matrices with distinct entries confirming the factor
    `T i₂ j₂` and giving a counterexample to `T i₃ j₃`.

---

### 3. Loop Condition Symbol and Intermediate Matrix Label in the $\reflectbox{L}$-Cauchon Algorithm (`casteels1.tex:583, 595`)

- **Source text (`arXiv:2109.06369v1`, `casteels1.tex:583` and `casteels1.tex:595`)**:
  1. Line `573` defines the column-major total order $\prec_0$ on $[m] \times [n]$ for the
     $\reflectbox{L}$-version of Cauchon's Algorithm ($(i,j) \prec_0 (k,\ell)$ iff $j < \ell$, or
     $j = \ell$ and $i < k$), whereas Step 2 of Algorithm 3.15 (`casteels1.tex:583`) writes the
     continuation guard as `If $(i,j) \prec (m,n)$, then ...` (without the subscript $0$).
  2. In Example 3.16 (`casteels1.tex:595`) on the $2 \times 3$ matrix
     $X = \begin{bmatrix} 8 & 7/2 & 1 \\ 1 & 1/2 & 1 \end{bmatrix}$, after computing $X^{(2,1)}$
     (from pivot $(1,1)$), the result of pivot $(1,2)$ is labeled $X^{(1,2)}$ rather than
     $X^{(2,2)}$ (in 1-indexed notation where $X^{(i,j)}$ denotes the matrix immediately *before*
     pivot $(i,j)$: pivot $(2,1)$ is a last-row no-op so $X^{(1,2)} = X^{(2,1)}$, and pivot $(1,2)$
     produces $X^{(2,2)}$).
- **Lean formalization & counterexample**:
  - `Papers.arxiv_2109_06369.lCauchonAt`, `Papers.arxiv_2109_06369.lCauchonMatrix`, and
    `Papers.arxiv_2109_06369.lCauchonOutput` step through `lCauchonIdx i j = j * m + i`
    ($\prec_0$), and `lCauchonOutput_example1X` recovers
    $\begin{bmatrix} 8 & 7/2 & 1 \\ 1 & 1/16 & 6/7 \end{bmatrix}$.
  - `Papers.arxiv_2109_06369.erratum_lCauchon_order_and_stepLabel` verifies on `example1X` that
    $(m,n)$ is the minimum of $\prec$ (`cauchonRevIdx`), that componentwise strict inequality fails
    at $(2,1)$ while $\prec_0$ (`lCauchonIdx`) continues to pivot $(1,2)$, and that in 0-indexed
    coordinates `lCauchonMatrix example1X 0 1 = lCauchonMatrix example1X 1 0` (bottom-right entry
    `7/8`) whereas `lCauchonMatrix example1X 1 1 = lCauchonOutput example1X` (bottom-right entry
    `6/7`).

## Source & Attribution

- **Title**: *Scaffoldings of Totally Positive Matrices and Line Insertion*
- **Author(s)**: Karel Casteels
- **Copyright**: Copyright © 2021 Karel Casteels (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.06369 (`arXiv:2109.06369v1`); arXiv math.RA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Upstream Foundations

All paper-specific declarations live inside `namespace Papers.arxiv_2109_06369` and are stated on
canonical shared matrix and network carriers:

- **Totally positive matrices & exchange reflections**: `Matrix.IsTotallyPositive` and
  `Matrix.exchangeMatrix` from `PaperLib.Analysis.TotalPositivity.Basic` and
  `PaperLib.Analysis.SignRegularity.Basic`.
- **Cauchon's deleting derivations & partial total positivity**: `Matrix.cauchonStep`,
  `Matrix.cauchonAt`, `Matrix.cauchonMatrix`, `Matrix.cauchonOutput`, and Adm–Garloff partial total
  positivity (`Matrix.IsTotallyPositive.cauchonMatrix_partialTP`,
  `Matrix.isTotallyPositive_iff_forall_cauchonOutput_pos`) in
  `PaperLib.Analysis.TotalPositivity.Cauchon` and
  `PaperLib.Analysis.TotalPositivity.PartialTotalPositivity`, proved from Mathlib determinant
  and Schur-complement identities under standard Lean axioms.
- **Acyclic networks & Lindström–Gessel–Viennot**: `Digraph`, `TauCeti.ArrowWalk`,
  `TauCeti.pathWeight`, `TauCeti.totalPathWeight`, and
  `TauCeti.det_totalPathWeight_eq_sum_nonIntersecting_id` from
  `PaperLib.Combinatorics.Network.GesselViennot`.

Because Lean indexes `Fin m` and `Fin n` starting at `0` while the preprint indexes $[m] =
\{1,\dots,m\}$ and $[n] = \{1,\dots,n\}$ starting at `1`, 1-indexed row/column coordinates $(i,j)$
correspond to 0-indexed `(i - 1, j - 1)` in Lean, and inserting a new row between 1-indexed rows
$k$ and $k + 1$ ($1 \le k < m$) corresponds to `insertRowMatrix X k hk v` with `0 < k < m` (placing
`v` at 0-indexed row `k`).

## Module Map & Theorem Correspondence

| Module | Source Section | Key Formalized Results |
|:--- |:--- |:--- |
| `Preliminaries.lean` | §2 (`casteels1.tex:82–109`) | `IsPositiveMatrix`, `IsStronglyPositive`, contiguous corner submatrices `suffixSubmatrix`, `extSuffixSubmatrix`, `prefixSubmatrix`, `extPrefixSubmatrix`, and anti-transpose preservation `antitranspose_isTotallyPositive` (Proposition 2.1). |
| `GammaDigraph.lean` | §3.1 (`casteels1.tex:112–160`) | Directed graph `gammaDigraph` ($G^\Gamma_{m,n}(T)$), acyclicity `gammaDigraph_isAcyclic`, edge weights `gammaEdgeWeight`, scaffolding map `gammaScaffoldingMatrix` ($X(T)$), `primaryGammaPath`, and bounded path sums `gammaBoundedTotalWeight`. |
| `GammaTurns.lean` | §3.1 (`casteels1.tex:129–272`) | Alternating $\Gamma$- and $\reflectbox{L}$-turn decompositions, `gammaTurnWeightFormula` (Notation 3.2), unique single-turn characterization `gammaGammaTurnCount_eq_one_iff`, $2 \times 3$ example `example1_isTotallyPositive` (Example 3.4), and $3 \times 3$ closed form `gammaScaffoldingMatrix_finThree_formula`. |
| `GammaMinors.lean` | §3.2 (`casteels1.tex:274–378`) | Topological non-crossing `gammaDigraph_no_crossing`, LGV minor expansion `det_finset_gammaScaffoldingMatrix_eq_sum_nonIntersecting` (Lemma 3.6), $3 \times 3$ minor checks, `isTotallyPositive_gammaScaffoldingMatrix` (Corollary 3.8), suffix minor ratios `gammaBoundedTotalWeight_eq_div_det` (Corollary 3.9), and scaffolding recovery `gammaScaffolding_entry_eq_div_det`. |
| `GammaCauchon.lean` | §3.3 (`casteels1.tex:380–462`) | Worked $2 \times 3$ Cauchon example `cauchonOutput_example1X`, partial total positivity `cauchonMatrix_partialTP_revIdx` (Theorem 3.12), path-deletion invariant `cauchonAt_gammaScaffoldingMatrix_eq_sum`, and scaffolding bijection `gammaScaffoldingMatrix_bijOn` / `isTotallyPositive_iff_exists_gammaScaffolding`. |
| `LScaffolding.lean` | §3.4 (`casteels1.tex:464–625`) | Direct $\reflectbox{L}$-digraph `lDigraph` ($G^{\reflectbox{L}}_{m,n}(T)$), anti-transpose duality `lScaffoldingMatrix_eq_antitranspose`, $3 \times 3$ closed form `lScaffoldingMatrix_finThree_formula`, direct $\reflectbox{L}$-Cauchon algorithm `lCauchonOutput` and $2 \times 3$ example (Example 3.16), bijection `lScaffoldingMatrix_bijOn`, and prefix minor ratios `lBoundedTotalWeight_div_eq_div_det`, `lScaffolding_entry_eq_div_det`. |
| `Bordering.lean` | §4.1 (`casteels1.tex:626–768`) | Top row bordering (`borderTopMatrix`, `borderingTop_of_isTotallyPositive`, `isTotallyPositive_borderTopMatrix_of_stronglyPositive`, `borderingTop_bijOn`, `isTotallyPositive_borderTopMatrix_iff`, Theorem 4.1), $3 \times 3$ top-bordering example `borderingTop_example`, and bottom row bordering (`borderBotMatrix`, `borderingBot_of_isTotallyPositive`, `borderingBot_bijOn`, `isTotallyPositive_borderBotMatrix_iff`, Theorem 4.3). |
| `ColumnBordering.lean` | §2 & §4.1 (`casteels1.tex:104, 757`) | Transposition of $\Gamma$- and $\reflectbox{L}$-scaffoldings (`gammaScaffoldingMatrix_transpose`, `lScaffoldingMatrix_transpose`), left column bordering (`borderingLeft_bijOn`, `isTotallyPositive_borderLeftMatrix_iff`), and right column bordering (`borderingRight_bijOn`, `isTotallyPositive_borderRightMatrix_iff`). |
| `RowInsertion.lean` | §4.2 (`casteels1.tex:771–1207`) | Row insertion `insertRowMatrix`, truncated matrix `rowInsertionTruncatedMatrix` ($\hat{X}$), Cauchon block decomposition `cauchonAt_insertRowMatrix_blocks`, homogeneous $2n \times 3n$ linear system `isRowInsertionSolution`, bijection `insertionTheorem_of_isTotallyPositive` / `isTotallyPositive_insertRowMatrix_of_solution` / `rowInsertion_bijOn` / `isTotallyPositive_insertRowMatrix_iff` (Theorem 4.6), and constructive existence `existenceTheorem` / `exists_isTotallyPositive_insertRowMatrix` (Theorem 4.7). |
| `ColumnInsertion.lean` | §2 & §4.2 (`casteels1.tex:104, 1163–1186`) | Column insertion `insertColMatrix` via transpose and anti-transpose (`insertColMatrix_transpose`, `insertColMatrix_antitranspose`), linear-system characterization `colInsertion_bijOn` / `isTotallyPositive_insertColMatrix_iff`, and existence `colExistenceTheorem` / `exists_isTotallyPositive_insertColMatrix`. |
| `InsertionExamples.lean` | §4.2 (`casteels1.tex:784–1159`) | Running $3 \times 3$ Pascal row-insertion example (`insertionExampleX`, `insertionExample_isRowInsertionSolution`, `insertRowMatrix_insertionExampleR_isTotallyPositive`, Example 4.4), insufficiency of the first $n$ equations alone (`insufficiency_firstBorderingEquations_insertionExampleX`), and compiling counterexamples for `## Formalization Notes`. |

See `## Formalization Notes` for formalization notes on three typographical discrepancies in the
compiled `arXiv:2109.06369v1` source.

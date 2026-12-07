# The Search of Type I Codes (`arXiv:2110.09244v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Carolin Hannusch and Roland S. Major, *"The search of Type I codes"*
(`arXiv:2110.09244v1`).

## Formalization Notes

The notes below record four source discrepancies in Carolin Hannusch and Roland S. Major,
*"The search of Type I codes"*, `arXiv:2110.09244v1` (`hm_type1codes_arxiv.tex` and `graph.jpg`),
together with two formalization scope notes on Proposition 2 and Section 2.3, all established
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Corollary 2.1 (Section 2.1, `hm_type1codes_arxiv.tex`, lines 81–83)

- **Source Location**: `arXiv:2110.09244v1`, Section 2.1, Corollary 2.1
  (`hm_type1codes_arxiv.tex:81–83`), immediately following Proposition 1 (lines 69–79).
- **Source Statement**:
  > *"Let $G$ be a generator matrix of a Type I code in standard form. Then $G$ has at least two
  > singly-even rows."*
- **Mathematical Discussion**:
  In Proposition 1 immediately preceding Corollary 2.1, the authors assume $n \equiv 0 \pmod{4}$
  and use the identity $\mathbf{1} = \sum_{i=1}^k g_i$ for a standard-form generator matrix
  $G = (I_k \mid A)$ of a binary self-dual code $C$ to prove that the number of rows of $G$ with
  singly-even weight ($w(g_i) \equiv 2 \pmod{4}$) is even. Because a Type I code is not
  doubly-even, $G$ cannot have zero singly-even rows; when $n \equiv 0 \pmod{4}$, the number of
  singly-even rows is both positive and even, hence at least two.

  When $n \equiv 2 \pmod{4}$, however, the all-ones codeword $\mathbf{1} = \sum_{i=1}^k g_i$ has
  Hamming weight $w(\mathbf{1}) = n \equiv 2 \pmod{4}$ (singly-even). By linearity of the
  half-weight parity functional $c \mapsto (w(c)/2 \bmod 2)$ on the self-orthogonal code $C$, the
  number of singly-even rows of $G = (I_k \mid A)$ is always **odd** when $n \equiv 2 \pmod{4}$
  (`Papers.arxiv_2110_09244.odd_card_singlyEvenRows_of_mod_four_eq_two`). In particular, when
  $n \equiv 2 \pmod{4}$, a standard-form generator matrix of a Type I self-dual code can have
  exactly **one** singly-even row (and $k - 1$ doubly-even rows).
- **Lean Universal Disproof & Counterexamples (`Papers/arxiv_2110_09244/Properties.lean`)**:
  - **Universal disproof of unguarded Corollary 2.1** (standard Lean axioms only):
    - `Papers.arxiv_2110_09244.not_forall_two_le_card_singlyEvenRows_of_isTypeI`
  - **Length $n = 10$ ($(10, 5, 2)$ Type I self-dual code $C_2 \oplus E_8$)**:
    - `Papers.arxiv_2110_09244.counterexampleMatrixA10`
    - `Papers.arxiv_2110_09244.counterexampleCode10`
    - `Papers.arxiv_2110_09244.isTypeI_counterexampleCode10`
    - `Papers.arxiv_2110_09244.isBinaryNKDCode_counterexampleCode10`
    - `Papers.arxiv_2110_09244.isStandardGeneratorMatrix_counterexampleCode10`
    - `Papers.arxiv_2110_09244.card_singlyEvenRows_counterexampleMatrixA10` (row $0$ has weight
      $2$ and rows $1, 2, 3, 4$ have weight $4$, so the standard generator matrix has $1$
      singly-even row)
    - `Papers.arxiv_2110_09244.not_two_le_card_singlyEvenRows_counterexampleMatrixA10`
  - **Length $n = 2$ ($(2, 1, 2)$ Type I self-dual code $C_2$)**:
    - `Papers.arxiv_2110_09244.counterexampleCode2`
    - `Papers.arxiv_2110_09244.isTypeI_counterexampleCode2`
    - `Papers.arxiv_2110_09244.isBinaryNKDCode_counterexampleCode2`
    - `Papers.arxiv_2110_09244.card_singlyEvenRows_counterexampleMatrixA2`
    - `Papers.arxiv_2110_09244.not_two_le_card_singlyEvenRows_counterexampleMatrixA2`
- **Amended Statements (`Papers/arxiv_2110_09244/Properties.lean`)**:
  - Carrying over $4 \mid n$ from Proposition 1:
    `Papers.arxiv_2110_09244.two_le_card_singlyEvenRows_of_isTypeI` proves that any
    standard-form generator matrix of a Type I code of length divisible by $4$ has at least two
    singly-even rows.
  - Unconditionally for all lengths:
    `Papers.arxiv_2110_09244.one_le_card_singlyEvenRows_of_isTypeI` proves that any generator
    matrix of a Type I code has at least one singly-even row.

---

### 2. Figure `graph.jpg` Edge Label in Example 1 (Section 2.2, `hm_type1codes_arxiv.tex`, lines 94–108)

- **Source Location**: `arXiv:2110.09244v1`, Section 2.2, Example 1 and Figure
  `graph.jpg` (`hm_type1codes_arxiv.tex:94–108`).
- **Mathematical Discussion**:
  Row 6 (0-based index `5`) of the $6 \times 6$ binary matrix $A$ in Example 1 is
  $(0, 0, 0, 1, 0, 1)$, so $A_{6,6} = 1$ (in 0-based Lean indexing, `example1Matrix 5 5 = 1`).
  At level 5 of $\Gamma(A)$, the node $\{6\}$ (0-based `{5}`) therefore transitions to level 6
  via its **$1$-child** $\{6\}$ (and its $0$-child is empty). All vertex subsets across levels
  0–6 in `graph.jpg` match `example1Matrix`, while the bottom-right edge `{6} → {6}` from level 5
  to level 6 is drawn in `graph.jpg` with edge label `0` instead of `1`.
- **Lean Verification (`Papers/arxiv_2110_09244/GeneratorGraph.lean`)**:
  - `Papers.arxiv_2110_09244.treeLevelNodes_example1Matrix_four` and
    `Papers.arxiv_2110_09244.treeLevelNodes_example1Matrix_five`: verify levels 4 and 5 match
    `graph.jpg`.
  - `Papers.arxiv_2110_09244.oneChild_example1Matrix_five_singleton_five`: proves
    `oneChild example1Matrix 5 {5} = {5}`.
  - `Papers.arxiv_2110_09244.zeroChild_example1Matrix_five_singleton_five`: proves
    `zeroChild example1Matrix 5 {5} = ∅`.

---

### 3. Theorem 3.1 (Section 3, `hm_type1codes_arxiv.tex`, lines 176–182)

- **Source Location**: `arXiv:2110.09244v1`, Section 3, Theorem 3.1
  (`hm_type1codes_arxiv.tex:176–182`).
- **Source Statement and Proof Excerpt**:
  > *"Let $C$ be a self-dual code of Type I. Then $C$ has either two doubly-even neighbors or two
  > singly-even neighbors."*
  >
  > *"Proof. We know that $C$ has a maximal doubly-even subcode $C_{\max} \subset C$. Then there
  > exists $\gamma_1 \in C_{\max}^\bot$ such that $C = \langle C_{\max}, \gamma_1\rangle$, i.e.
  > $w(\gamma_1) \equiv 2 \pmod{4}$. Let $\gamma_2 \in C_{\max}^\bot$. Since $C$ is self-dual we
  > have $\gamma_1 \not\perp \gamma_2$ and $C_1 = \langle C_{\max}, \gamma_2\rangle$ and
  > $C_2 = \langle C_{\max}, \gamma_1 + \gamma_2\rangle$ are neighbors of $C$. Since
  > $\gamma_1 + \gamma_2 \in C_{\max}^\bot$ and $\mathbf{1} \in C_{\max}$ we have on the one hand
  > $w(\gamma_1 + \gamma_2) \equiv 0 \pmod{2}$..."*
- **Mathematical Discussion**:
  1. In the proof of Theorem 3.1, the authors use $\mathbf{1} \in C_{\max}$ (where $C_{\max}$ is
     the maximal doubly-even subcode of $C$) to conclude that vectors in $C_{\max}^\bot$ have even
     weight and therefore that $C_1 = \langle C_{\max}, \gamma_2\rangle$ and
     $C_2 = \langle C_{\max}, \gamma_1 + \gamma_2\rangle$ are self-dual neighbors of $C$. Because
     $w(\mathbf{1}) = n$, the all-ones vector $\mathbf{1}$ belongs to $C_{\max}$ if and only if
     $4 \mid n$. When $n \equiv 2 \pmod{4}$, $\mathbf{1} \in C \setminus C_{\max}$, so any vector
     $\gamma_2 \in C_{\max}^\bot \setminus C$ satisfies $\gamma_2 \cdot \mathbf{1} = 1$, which
     means $w(\gamma_2)$ is **odd**, $\gamma_2 \cdot \gamma_2 = 1 \neq 0$, and
     $C_1 = \langle C_{\max}, \gamma_2\rangle$ is not self-orthogonal (and hence not a self-dual
     neighbor of $C$).
  2. Furthermore, when $n = 2$ ($k = 1$), the repetition code $C_2 = \{00, 11\}$ is a Type I
     self-dual $(2, 1, 2)$-code and is the unique self-dual code in $\mathbb{F}_2^2$, so it has
     **zero** self-dual neighbors.
  3. When $4 \mid n$, $\mathbf{1} \in C_{\max}$ holds and the paper's proof constructs the two
     distinct self-dual neighbors $C_1, C_2$ of $C$ sharing $C_{\max}$, which are either both
     doubly-even or both Type I. More generally, for any length $n \ge 4$ (including
     $n \equiv 2 \pmod{4}$ with $n \ge 6$), choosing any codimension-$1$ subcode $C_0 \subset C$
     with $\mathbf{1} \in C_0$ yields two distinct self-dual neighbors $C_1, C_2$ of $C$ with
     $C \cap C_1 = C \cap C_2 = C_0$ that are either both doubly-even or both Type I.
- **Lean Universal Disproof & Counterexamples (`Papers/arxiv_2110_09244/Neighbors.lean`)**:
  - `Papers.arxiv_2110_09244.not_forall_exists_two_neighbors_of_isTypeI`: universal disproof of
    the unguarded Theorem 3.1 statement (standard Lean axioms only).
  - `Papers.arxiv_2110_09244.not_one_mem_doublyEvenSubcode_of_mod_four_eq_two`: when
    $n \equiv 2 \pmod{4}$, $\mathbf{1} \notin C_{\max}$.
  - `Papers.arxiv_2110_09244.odd_hammingNorm_and_not_isSelfDual_neighborSubcode_of_mod_four_eq_two`:
    when $n \equiv 2 \pmod{4}$, for every $\gamma_2 \in C_{\max}^\bot \setminus C$, $w(\gamma_2)$ is
    odd and $\langle C_{\max}, \gamma_2\rangle$ is not self-dual.
  - `Papers.arxiv_2110_09244.not_isSelfDual_neighborSubcode_counterexampleCode10`: concrete
    instantiation on the $(10, 5, 2)$ Type I code `counterexampleCode10`.
  - `Papers.arxiv_2110_09244.not_exists_areNeighbors_counterexampleCode2`: at length $n = 2$, the
    Type I $(2, 1, 2)$-code `counterexampleCode2` has no self-dual neighbors.
- **Amended Statements (`Papers/arxiv_2110_09244/Neighbors.lean`)**:
  - `Papers.arxiv_2110_09244.exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd`: when
    $4 \mid n$, every Type I code $C$ has two distinct self-dual neighbors $C_1, C_2$ sharing
    $C_{\max}$ that are either both doubly-even or both Type I.
  - `Papers.arxiv_2110_09244.exists_two_doublyEven_or_singlyEven_neighbors_of_four_le`: for every
    length $n \ge 4$, every Type I code $C$ has two distinct self-dual neighbors $C_1, C_2$ that are
    either both doubly-even or both Type I.

---

### 4. Table 2 Row 8 Typo `(28, 12, 6)` (Section 5, `hm_type1codes_arxiv.tex`, lines 243–273)

- **Source Location**: `arXiv:2110.09244v1`, Section 5, Table 2
  (`hm_type1codes_arxiv.tex:243–273`, row 8).
- **Mathematical Discussion**:
  Row 8 of Table 2 prints code parameters `(28, 12, 6)` alongside lengths `12..30`. Since every
  binary self-dual $(n, k, d)$-code satisfies $2k = n$, a binary self-dual code of length $n = 28$
  has dimension $k = 14$ rather than $k = 12$ (a typographical misprint for `(28, 14, 6)`).
- **Lean Proof (`Papers/arxiv_2110_09244/Neighbors.lean`)**:
  - `Papers.arxiv_2110_09244.not_exists_selfDual_28_12_6`: proves under standard Lean axioms that
    no binary self-dual $(28, 12, 6)$-code exists (`¬ (C.IsSelfDual ∧ IsBinaryNKDCode C 28 12 6)`).

---

### 5. Proposition 2 Scope: Arbitrary $k \times k$ Binary Matrices vs. `IsOrderedPrefixMatrix` (Section 2.2, `hm_type1codes_arxiv.tex`, lines 114–122)

- **Source Location**: `arXiv:2110.09244v1`, Section 2.2, Proposition 2
  (`hm_type1codes_arxiv.tex:114–122`).
- **Mathematical Discussion**:
  Proposition 2 characterizes when a $k \times k$ binary matrix $A$ exists realizing a candidate
  level-branch tree $\Gamma$. As reflected in the paper's proof (which constructs $A$ row by row
  from the level subsets without imposing row-weight ordering or a leading-ones prefix), the
  formalization `Papers.arxiv_2110_09244.exists_matrix_realizesLevelBranchTree_iff` characterizes
  arbitrary binary $k \times k$ matrices `A : Matrix (Fin k) (Fin k) (ZMod 2)` satisfying
  `RealizesLevelBranchTree`, rather than restricting `A` to `IsOrderedPrefixMatrix A`. In fact,
  the converse for `IsOrderedPrefixMatrix A` fails without additional ordering and cardinality
  hypotheses on the level data `(numLevels, L, c₁, c₀)`.

---

### 6. Section 2.3 Overlap Bounds Domain Conditions (Section 2.3, `hm_type1codes_arxiv.tex`, lines 126–128)

- **Source Location**: `arXiv:2110.09244v1`, Section 2.3
  (`hm_type1codes_arxiv.tex:126–128`).
- **Mathematical Discussion**:
  When stating $d \le w(x + y) \le n - d$ for $x, y \in C$ and applying this to two rows
  $r_1, r_2$ of $A$ in $G = (I_k \mid A)$, the source text tacitly excludes the degenerate cases
  $x = y$ (where $x + y = \mathbf{0}$ has weight $0 < d$) and $x + y = \mathbf{1}$ (where
  $w(x + y) = n > n - d$). For two distinct rows $i \neq j$ of $G = (I_k \mid A)$, the left
  identity block $I_k$ ensures $G_i + G_j \neq \mathbf{1}$ whenever $k \ge 3$ (whereas at $k = 2$,
  e.g. for $G = (I_2 \mid I_2)$, the two rows sum to $\mathbf{1}$ of weight $4 > 4 - 2$).
  Accordingly, `Papers.arxiv_2110_09244.hammingNorm_add_bounds_of_isSelfDual` and
  `Papers.arxiv_2110_09244.overlapMu_bounds_of_isSelfDual` explicitly take `x ≠ y` and
  `x + y ≠ 1`, and `Papers.arxiv_2110_09244.overlapMu_row_mem_allowedRowOverlaps` explicitly
  takes `3 ≤ k` and `i ≠ j`.

## Source & Attribution

- **Title**: *The search of Type I codes*
- **Author(s)**: Carolin Hannusch, Roland S. Major
- **Copyright**: Copyright © 2021 Carolin Hannusch, Roland S. Major (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09244 (`arXiv:2110.09244v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every definition, proposition, corollary, theorem, remark, example, and overlap table in the
compiled source `arXiv:2110.09244v1` (`hm_type1codes_arxiv.tex` and `graph.jpg`) is formalized in
`Papers/arxiv_2110_09244/` on top of reusable `PaperLib` coding-theory modules
(`PaperLib.InformationTheory.Coding.SystematicStandardForm`,
`PaperLib.InformationTheory.Coding.RainsShadowBound`, and
`PaperLib.InformationTheory.Coding.SelfDualNeighbors`); the Section 1 recalls of Rains' shadow
upper bound (`hammingMinDist_le_rainsUpperBound`,
`hammingMinDist_le_rainsUpperBound_of_isBinaryNKDCode`, and
`hammingMinDist_le_rainsUpperBound_of_isTypeII`) instantiate Rains' published theorem
`Coding.hammingMinDist_le_rainsUpperBound` (E. M. Rains, 1998, *IEEE Trans. Inform. Theory*
**44**(1), 134–139, Theorem 9).

- **Section 1 (Preliminaries and Motivation)**:
  Binary linear codes (`TauCeti.LinearCode (ZMod 2) ι`), $(n, k, d)$-parameters
  (`IsBinaryNKDCode`), Euclidean duals and self-duality (`Submodule.euclideanDual`,
  `Submodule.IsSelfDual`), singly-even and doubly-even codewords (`IsSinglyEvenWord`,
  `IsDoublyEvenWord`), Type I codes (`IsTypeI`) and Type II codes (`TauCeti.BinaryCode.IsTypeII`),
  Rains' shadow bound (`rainsUpperBound`, `hammingMinDist_le_rainsUpperBound`,
  `hammingMinDist_le_rainsUpperBound_of_isBinaryNKDCode`,
  `hammingMinDist_le_rainsUpperBound_of_isTypeII`), and systematic standard-form generator matrices
  $G = (I_k \mid A)$ (`standardGeneratorMatrix`, `IsStandardGeneratorMatrix`,
  `exists_isPermutationEquivalent_standardGeneratorMatrix_of_isSelfDual`,
  `isSelfDual_generatedBy_standardGeneratorMatrix_iff`).
- **Section 2.1 (General properties)**:
  - **Proposition 1** (`even_card_singlyEvenRows_of_four_dvd`): when $4 \mid n$, any standard-form
    generator matrix $G = (I_k \mid A)$ of a binary self-dual code has an even number of rows with
    singly-even Hamming weight (whereas when $n \equiv 2 \pmod{4}$ the count of singly-even rows is
    odd, `odd_card_singlyEvenRows_of_mod_four_eq_two`).
  - **Corollary 2.1** (`two_le_card_singlyEvenRows_of_isTypeI`,
    `one_le_card_singlyEvenRows_of_isTypeI`,
    `not_forall_two_le_card_singlyEvenRows_of_isTypeI`): when $4 \mid n$, any standard-form
    generator matrix of a Type I code has at least two singly-even rows; for general lengths it has
    at least one singly-even row. A universal disproof of the unguarded statement without $4 \mid n$
    and compiling counterexamples at $n = 2$ (`counterexampleCode2`, $(2, 1, 2)$) and $n = 10$
    (`counterexampleCode10`, $(10, 5, 2)$) are recorded in `## Formalization Notes`.
- **Section 2.2 (Graph of a generator matrix)**:
  - **Definition 1** (`HasDecreasingRowWeights`, `HasLeadingOnesFirstRow`,
    `IsOrderedPrefixMatrix`, `oneChild`, `zeroChild`, `treeLevelNodes`, `treeLeafNodes`,
    `generatorTreeGraph`, `connected_generatorTreeGraph`): the $(k + 1)$-level subset-partition tree
    graph $\Gamma(A)$ associated to a $k \times k$ binary matrix $A \in \mathcal{M}_{k \times
    k}(\mathbb{F}_2)$.
  - **Example 1 and Figure `graph.jpg`** (`example1Matrix`,
    `isOrderedPrefixMatrix_example1Matrix`, `treeLevelNodes_example1Matrix_zero` through
    `treeLevelNodes_example1Matrix_five`, `treeLeafNodes_example1Matrix`,
    `card_treeLeafNodes_example1Matrix`, `oneChild_example1Matrix_five_singleton_five`,
    `zeroChild_example1Matrix_five_singleton_five`): exact verification of the $6 \times 6$ matrix
    $A$, all tree levels $0$ through $6$, its $5 \le 6$ leaf nodes
    $\{\{1\}, \{2, 3\}, \{4\}, \{5\}, \{6\}\}$, and the `graph.jpg` level-5 edge-labeling
    discrepancy on `{6}` (`## Formalization Notes`).
  - **Remark 1** (`card_treeLeafNodes_le`, `card_treeLevelNodes_le`): $\Gamma(A)$ has at most $k$
    leaf nodes.
  - **Proposition 2** (`LevelBranchVertex`, `levelBranchGraph`, `IsBinarySubsetLevelData`,
    `RealizesLevelBranchTree`, `isBinarySubsetLevelData_of_matrix`,
    `realizesLevelBranchTree_of_matrix`, `exists_matrix_realizesLevelBranchTree_iff`): non-circular
    characterization proving that well-formed binary subset level data `(numLevels, L, c₁, c₀)` is
    realized by a $k \times k$ binary matrix $A$ if and only if `numLevels = k + 1`,
    `levelBranchGraph numLevels L c₁ c₀` is connected (for $k \ge 1$), and the union of its bottom
    level nodes `(L (numLevels - 1)).biUnion id` equals $\{1, \ldots, k\}$.
- **Section 2.3 (The $\mu$ table and subcode chains)**:
  - Coordinate overlap $\mu(x, y)$ (`overlapMu`), the weight-overlap identity
    $w(x + y) + 2\mu(x, y) = w(x) + w(y)$ (`hammingNorm_add_add_two_mul_overlapMu`), the minimum
    distance bounds $d \le w(x + y) \le n - d$ (`hammingNorm_add_bounds_of_isSelfDual`,
    `overlapMu_bounds_of_isSelfDual`), the row-overlap constraints for $G = (I_k \mid A)$
    (`allowedRowOverlaps`, `allowedRowOverlaps_comm`, `overlapMu_row_mem_allowedRowOverlaps`), and
    verification of Table 1 for $(n, k, d) = (56, 28, 12)$ (`table1_allowedRowOverlaps_56_28_12`).
  - **Proposition 3** (`exists_doublyEven_selfOrthogonal_subcode_chain`): every
    Type I code $C$ of length divisible by $4$ admits a strictly increasing chain of subcodes
    $\langle \mathbf{1}\rangle = C_1 \subset C_2 \subset \dots \subset C_{k-1} \subset C$ in which
    each $C_i$ ($1 \le i \le k - 1$) has dimension $i$ and is doubly-even and self-orthogonal.
- **Section 3 (Neighbors)**:
  - **Definition 2** (`AreNeighbors`): two binary self-dual codes $C_1, C_2$ of length $n$ are
    neighbors if $\dim_{\mathbb{F}_2}(C_1 \cap C_2) = n/2 - 1$.
  - **Theorem 3.1**
    (`exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd`,
    `exists_two_doublyEven_or_singlyEven_neighbors_of_four_le`,
    `not_forall_exists_two_neighbors_of_isTypeI`): when $4 \mid n$, the two other dimension-$k$
    subspaces $C_1 = \langle C_{\max}, \gamma_2\rangle$ and
    $C_2 = \langle C_{\max}, \gamma_1 + \gamma_2\rangle$ of $C_{\max}^\bot$ containing the maximal
    doubly-even subcode $C_{\max} \subset C$ are distinct self-dual neighbors of $C$ that are either
    both doubly-even or both Type I; for any $n \ge 4$, $C$ has two distinct self-dual neighbors
    that are either both doubly-even or both Type I. When $n \equiv 2 \pmod{4}$, $\mathbf{1} \notin
    C_{\max}$ and $\langle C_{\max}, \gamma_2\rangle$ is not self-dual, and at $n = 2$ no
    self-dual neighbor exists (universal disproof and counterexamples in `## Formalization Notes`).
  - **Theorem 3.2 and Remark**
    (`inf_eq_doublyEvenSubcode_of_areNeighbors`, `isDoublyEvenWord_of_mem_dual_inf_of_not_mem`,
    `mem_left_of_mem_dual_inf_of_isSinglyEvenWord`,
    `hammingNorm_bounds_of_mem_dual_inf_of_isSinglyEvenWord`,
    `hammingNorm_bounds_of_mem_dual_doublyEvenSubcode_of_isSinglyEvenWord`,
    `not_exists_isSinglyEvenWord_lt_of_mem_dual_doublyEvenSubcode`): if a Type I $(n, k, d)$-code
    $C_1$ and a doubly-even self-dual code $C_2$ are neighbors with common maximal doubly-even
    subcode $C_{k-1} = C_1 \cap C_2$, then every singly-even word in $C_{k-1}^\bot$ belongs to
    $C_1 \setminus C_{k-1}$ and has Hamming weight $w$ satisfying $d \le w \le n - d$ (in
    particular, no singly-even word in $C_{k-1}^\bot$ has weight strictly less than $d$).
- **Sections 4–5 (Search operators and small-length benchmarks)**:
  Row-by-row generator matrix extension operators (`extendMatrixRow`, `starterMatrices`,
  `childrenMatrices`, `descendantsMatrices`), an explicit length-$8$ neighbor pair
  (`witnessCode8TypeI` of parameters $(8, 4, 2)$ and `witnessCode8TypeII` of parameters $(8, 4, 4)$,
  `areNeighbors_witnessCode8`) jointly inhabiting Theorem 3.2, an explicit Type I $(12, 6, 4)$-code
  in standard form (`witnessMatrixA12`, `witnessCode12`) matching Table 2
  row 1 (`isOrderedPrefixMatrix_witnessMatrixA12`, `card_singlyEvenRows_witnessMatrixA12`), and the
  verification that Table 2 row 8's printed `(28, 12, 6)` parameters cannot belong to any self-dual
  binary code (`not_exists_selfDual_28_12_6`; see `## Formalization Notes`). Section 6 consists of concluding
  remarks with no formal mathematical claims.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 | `Papers/arxiv_2110_09244/Properties.lean` | `IsBinaryNKDCode`, `IsSinglyEvenWord`, `IsDoublyEvenWord`, `IsTypeI`, `rainsUpperBound`, `hammingMinDist_le_rainsUpperBound`, `standardGeneratorMatrix`, `IsStandardGeneratorMatrix`, `exists_isPermutationEquivalent_standardGeneratorMatrix_of_isSelfDual` |
| Section 2.1 | `Papers/arxiv_2110_09244/Properties.lean` | `singlyEvenRows`, `four_dvd_hammingNorm_add_iff_mod_four_eq`, `even_card_singlyEvenRows_of_four_dvd`, `odd_card_singlyEvenRows_of_mod_four_eq_two`, `one_le_card_singlyEvenRows_of_isTypeI`, `two_le_card_singlyEvenRows_of_isTypeI`, `not_forall_two_le_card_singlyEvenRows_of_isTypeI`, `counterexampleCode2`, `counterexampleCode10` |
| Section 2.2 | `Papers/arxiv_2110_09244/GeneratorGraph.lean` | `HasDecreasingRowWeights`, `HasLeadingOnesFirstRow`, `IsOrderedPrefixMatrix`, `oneChild`, `zeroChild`, `treeLevelNodes`, `treeLeafNodes`, `generatorTreeGraph`, `connected_generatorTreeGraph`, `card_treeLeafNodes_le`, `example1Matrix`, `oneChild_example1Matrix_five_singleton_five`, `levelBranchGraph`, `IsBinarySubsetLevelData`, `RealizesLevelBranchTree`, `exists_matrix_realizesLevelBranchTree_iff` |
| Section 2.3 | `Papers/arxiv_2110_09244/Properties.lean` | `overlapMu`, `hammingNorm_add_bounds_of_isSelfDual`, `overlapMu_bounds_of_isSelfDual`, `allowedRowOverlaps`, `allowedRowOverlaps_comm`, `overlapMu_row_mem_allowedRowOverlaps`, `table1_allowedRowOverlaps_56_28_12`, `exists_doublyEven_selfOrthogonal_subcode_chain` |
| Section 3 | `Papers/arxiv_2110_09244/Neighbors.lean` | `AreNeighbors`, `neighborSubcode`, `exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd`, `exists_two_doublyEven_or_singlyEven_neighbors_of_four_le`, `not_forall_exists_two_neighbors_of_isTypeI`, `inf_eq_doublyEvenSubcode_of_areNeighbors`, `hammingNorm_bounds_of_mem_dual_inf_of_isSinglyEvenWord`, `hammingNorm_bounds_of_mem_dual_doublyEvenSubcode_of_isSinglyEvenWord`, `not_exists_isSinglyEvenWord_lt_of_mem_dual_doublyEvenSubcode` |
| Sections 4–5 | `Papers/arxiv_2110_09244/Neighbors.lean` | `extendMatrixRow`, `starterMatrices`, `childrenMatrices`, `descendantsMatrices`, `witnessCode8TypeI`, `witnessCode8TypeII`, `areNeighbors_witnessCode8`, `witnessMatrixA12`, `witnessCode12`, `not_exists_selfDual_28_12_6` |
| Shared coding theory | `PaperLib/InformationTheory/Coding/` | `SystematicStandardForm.lean`, `RainsShadowBound.lean`, `SelfDualNeighbors.lean` |

# Hill Representations for `*`-Linear Matrix Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sanne ter Horst and Alma Naudé, *Hill representations for `*`-linear matrix
maps* (`arXiv:2103.14500v1`). All definitions, intermediate lemmas, propositions, theorems,
corollaries, and examples of the preprint are formalized inside `namespace Papers.arxiv_2103_14500`
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external `megatheorem` axioms and no unproved conjecture or preprint hypotheses.

## Formalization Notes

Source: Sanne ter Horst and Alma Naudé, *Hill representations for \*-linear matrix maps*,
`arXiv:2103.14500v1` (`main.tex`).

All declarations referenced below live in `namespace Papers.arxiv_2103_14500` and are proved under
standard Lean axioms. None of the items below affect the main results of the paper (Theorems 1.1,
1.2, 4.2, 5.1, 5.8, and 5.9).

---

### 1. Missing right row-unit factor in Equation `(2.1)`

- **Location**: Section 2 (*Preliminaries*), Equation `(2.1)`, `main.tex`
  line 411.
- **Printed statement**: For $x \in \mathbb{F}^{nm}$,
  $$\mathrm{vec}_{n \times m}^{-1}(x) = \sum_{j=1}^m \left(e_j^{(m)T} \otimes I_n\right) x.$$
- **Analysis**: For each $j \in \{1, \dots, m\}$, the $(n \times nm)$ matrix $e_j^{(m)T} \otimes I_n$
  maps $x \in \mathbb{F}^{nm}$ to the $j$-th column of $\mathrm{vec}_{n \times m}^{-1}(x)$ in
  $\mathbb{F}^n$ (`transpose_vecKroneckerId_single_mulVec`). Summing over $j$ without post-multiplying
  by the row vector $e_j^{(m)T}$ therefore produces the sum of columns in $\mathbb{F}^n$ rather than
  an $n \times m$ matrix, and fails to be injective whenever $n \ge 1$ and $m \ge 2$.
- **Formal counterexample**: `not_injective_sum_transpose_vecKroneckerId_single_mulVec`
  (`Preliminaries.lean`), proved over any nontrivial ring $R$ (in particular $\mathbb{R}$ and
  $\mathbb{C}$) for $n = 1$, $m = 2$ via $T = E_{11} - E_{12} \in R^{1 \times 2}$.
- **Formalized statement**: Restoring the right outer-product factor $e_j^{(m)T}$ gives
  $$\mathrm{vec}_{n \times m}^{-1}(x) = \sum_{j=1}^m \left(\left(e_j^{(m)T} \otimes I_n\right) x\right) e_j^{(m)T},$$
  formalized as `vecLinearEquiv_symm_eq_sum_vecMulVec` (`Preliminaries.lean`).

---

### 2. Kronecker factor order in Lemma 3.6

- **Location**: Section 3 (*A matrix reordering*), Lemma 3.6, `main.tex`
  lines 639–645.
- **Printed statement**: For $S \in \mathbb{F}^{np \times qr}$ and $1 \le i_1, i_2 \le n$,
  $1 \le j_1, j_2 \le q$, $1 \le k_1, k_2 \le p$, $1 \le l_1, l_2 \le r$,
  $$\Lambda_{(n,q)}^{(p,r)}\!\left(\left(P_{i_1,i_2} \otimes P_{k_1,k_2}\right) S \left(P_{j_1,j_2} \otimes P_{l_1,l_2}\right)\right) = \left(P_{i_1,i_2} \otimes P_{j_1,j_2}\right) \Lambda_{(n,q)}^{(p,r)}(S) \left(P_{k_1,k_2} \otimes P_{l_1,l_2}\right).$$
- **Analysis**: In Section 3 (`main.tex` lines 476–482), $S \in \mathbb{F}^{np \times qr}$ is
  partitioned as a $p \times r$ block matrix $[S_{kl}]$ with $n \times q$ blocks
  $S_{kl} \in \mathbb{F}^{n \times q}$ ($1 \le k \le p$, $1 \le l \le r$), while
  $\Lambda_{(n,q)}^{(p,r)}(S) \in \mathbb{F}^{nq \times pr}$ has $(j, i)$-column
  $\mathrm{vec}_{n \times q}(S_{ij})$ ($1 \le j \le r$, $1 \le i \le p$). Under the Kronecker
  product convention $A \otimes B = [a_{uv} B]$ (`main.tex` line 419), the left Kronecker factor
  acts on the outer (block) index and the right Kronecker factor acts on the inner (within-block)
  index: $(p, n)$ and $(r, q)$ for $S$, and $(q, n)$ and $(r, p)$ for
  $\Lambda_{(n,q)}^{(p,r)}(S)$. The printed formula reverses each Kronecker pair on both sides.
- **Formal counterexamples**: `exists_counterexample_blockPerms_literal_complex` (over
  $\mathbb{C}$) and `exists_counterexample_blockPerms_literal_real` (over $\mathbb{R}$) in
  `Reordering.lean`, using $n = p = q = r = 2$.
- **Formalized statement**: Reversing each Kronecker pair yields
  $$\Lambda_{(n,q)}^{(p,r)}\!\left(\left(P_{k_1,k_2} \otimes P_{i_1,i_2}\right) S \left(P_{l_1,l_2} \otimes P_{j_1,j_2}\right)\right) = \left(P_{j_1,j_2} \otimes P_{i_1,i_2}\right) \Lambda_{(n,q)}^{(p,r)}(S) \left(P_{l_1,l_2} \otimes P_{k_1,k_2}\right),$$
  proved for swap matrices in `matrixReorder_swap_kronecker_mul` and for arbitrary matrices in
  `matrixReorder_kronecker_mul_kronecker` (`Reordering.lean`). Corollary 3.7
  specializes to $p = n$, $r = q$, $k_s = i_s$, and $l_s = j_s$, where each
  Kronecker pair has equal factors, and therefore holds verbatim (`isHermitian_matrixReorder_swap_iff`,
  `posSemidef_matrixReorder_swap_iff`).

---

### 3. Missing complex conjugation in Proposition 5.10 over $\mathbb{C}$

- **Location**: Section 5 (*Hill representations*), Proposition 5.10,
  `main.tex` lines 1129–1135.
- **Printed statement**: Given a $*$-linear map $\mathcal{L}: \mathbb{F}^{q \times q} \to
  \mathbb{F}^{n \times n}$ whose Choi matrix $\mathbb{L}$ has rank $m$, and $\widehat{A} \in
  \mathbb{F}^{m \times nq}$ with $\ker \widehat{A} = \ker \mathbb{L}$, line 1134 concludes that
  $\mathcal{L}$ admits a minimal Hill representation with
  $A_k = \mathrm{vec}_{n \times q}^{-1}(\widehat{a}_k^T)$ ($k = 1, \dots, m$), where $\widehat{a}_k$
  is the $k$-th row of $\widehat{A}$, alongside the Choi factorization $\mathbb{L} = \widehat{A}^*
  \mathbb{H}^T \widehat{A}$ with $\mathbb{H}^T = (\widehat{A}\widehat{A}^*)^{-1} \widehat{A}
  \mathbb{L} \widehat{A}^* (\widehat{A}\widehat{A}^*)^{-1}$.
- **Analysis**: In Section 5 (`main.tex` lines 825 and 928), the matrix $\widehat{A}$ associated
  with a family $A_1, \dots, A_m \in \mathbb{F}^{n \times q}$ has $k$-th row
  $\widehat{a}_k = \mathrm{vec}_{n \times q}(\overline{A}_k)^T$, which is why Theorem 5.1, Eq. `(5.8)`
  gives $\mathbb{L} = \widehat{A}^* \mathbb{H}^T \widehat{A}$. Recovering $A_k$ from $\widehat{a}_k$
  when $\mathbb{F} = \mathbb{C}$ therefore requires conjugating $\widehat{a}_k$:
  $A_k = \mathrm{vec}_{n \times q}^{-1}(\widehat{a}_k^*)$. Over $\mathbb{F} = \mathbb{R}$,
  $\widehat{a}_k^* = \widehat{a}_k^T$, so the printed formula holds unchanged over $\mathbb{R}$.
- **Formal counterexample**: `exists_counterexample_prop_whatAchar_unconjugated_complex`
  (`MinimalRelations.lean`), exhibiting a rank-$1$ $*$-linear map $\mathcal{L}:
  \mathbb{C}^{2 \times 2} \to \mathbb{C}^{2 \times 2}$ ($A_1 = \begin{bsmallmatrix} 1 & 0 \\ i & 0 \end{bsmallmatrix}$,
  $\mathbb{H} = [1]$) and $\widehat{A} \in \mathbb{C}^{1 \times 4}$ with $\ker \widehat{A} =
  \ker \mathbb{L}$ for which the unconjugated matrix $\mathrm{vec}_{2 \times 2}^{-1}(\widehat{a}_1^T)$
  fails to give a Hill representation of $\mathcal{L}$ for any $1 \times 1$ matrix $H'$.
- **Formalized statement**: Defining $A_k = \mathrm{vec}_{n \times q}^{-1}(\widehat{a}_k^*)$ yields a
  minimal Hill representation $(A, \mathbb{H})$ of $\mathcal{L}$ with $\mathbb{H}^T =
  (\widehat{A}\widehat{A}^*)^{-1} \widehat{A} \mathbb{L} \widehat{A}^*
  (\widehat{A}\widehat{A}^*)^{-1}$, proved in `isMinimalHillRep_of_ker_eq_ker_choiMatrix` and
  `isMinimalHillRep_of_ker_eq_ker_choiMatrix_rclike` (`MinimalRelations.lean`), with the literal
  unconjugated specialization over $\mathbb{R}$ proved in
  `isMinimalHillRep_of_ker_eq_ker_choiMatrix_real`.

## Source & Attribution

- **Title**: *Hill representations for \*-linear matrix maps*
- **Author(s)**: Sanne ter Horst, Alma Naudé
- **Copyright**: Copyright © 2021 Sanne ter Horst, Alma Naudé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.14500 (`arXiv:2103.14500v1`); arXiv `math.FA` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Mathematical Overview & Module Map

The umbrella module `Papers/arxiv_2103_14500.lean` exports six modules organized along the sections
of `arXiv:2103.14500v1`:

1. **`Papers/arxiv_2103_14500/Preliminaries.lean`** (Section 2, *Preliminaries*):
   - Pure tensor vectors `kroneckerVec`, block extraction `kroneckerBlock` on `Matrix (p × n) (r × q) R`,
     and operator-block compressions `vecKroneckerId` ($z \otimes I_n$), `idKroneckerVec`
     ($I_r \otimes x$), and `oneVecKroneckerId` ($\mathbf{1}_m \otimes I_r$).
   - Column-stacking vectorization and inverse-vectorization expansions, trace inner-product and
     Hadamard-product identities (`kronecker_hadamard_kronecker`,
     `trace_mul_conjTranspose_eq_vec_dotProduct_star`,
     `trace_mul_conjTranspose_eq_star_one_vecMul_hadamard`), Hadamard block-compression identities
     (`sum_smul_eq_conjTranspose_oneVecKroneckerId_mul_hadamard_sq`), and unitarity/Hermiticity of
     the canonical shuffle `Matrix.kroneckerComm`.

2. **`Papers/arxiv_2103_14500/Reordering.lean`** (Section 3, *A matrix reordering*):
   - The rectangular Poluikis–Hill / Oxenrider–Hill reordering operator `matrixReorder`
     ($\Lambda_{(n,q)}^{(p,r)}$) and linear equivalence `matrixReorderLinearEquiv`, with inverse
     and involution laws (Proposition 3.1).
   - Rank-one vectorization / Kronecker duality (`matrixReorder_vecMulVec_vec`,
     `matrixReorder_kronecker`, Lemma 3.2), bilinear pure-tensor and block-compression exchange
     identities (Lemma 3.3, Corollary 3.4), canonical-shuffle characterizations of Hermitian
     reorderings (`isHermitian_matrixReorder_tfae`, Proposition 3.5), and row/column swap
     intertwining and positivity/Hermiticity invariance (Lemma 3.6, Corollary 3.7).

3. **`Papers/arxiv_2103_14500/StarLinear.lean`** (Section 4, *Linear and `*`-linear matrix maps*):
   - Matricizations `matricization` / `matricizationLinearEquiv` and Choi matrices `choiMatrix` /
     `choiMatrixLinearEquiv` for rectangular linear maps `Matrix q r R →ₗ[R] Matrix n p R`, and
     their reordering duality `choiMatrix_eq_matrixReorder_matricization` (Proposition 4.1).
   - `*`-linear maps `IsStarLinearMatrixMap` and Hermitian-preserving maps
     `IsHermitianPreservingMatrixMap`, their four-way characterization via Choi Hermiticity and
     canonical-shuffle conjugation (`isStarLinearMatrixMap_tfae`, Theorem 4.2), equivalence with
     Hermitian preservation over `ℂ` (`isHermitianPreservingMatrixMap_complex_tfae`), and the
     concrete `ℝ^{2×2} → ℝ^{3×3}` symmetric-preserving non-`*`-linear map
     `symmetricPreservingCounterexampleMap` (Example 4.3).

4. **`Papers/arxiv_2103_14500/HillRepresentation.lean`** (Section 5, first half, *Hill
   representations*):
   - Hill representation operators `hillMap`, predicates `IsHillRep` and `IsMinimalHillRep`, stacked
     column block matrix `tildeMatrix` ($\widetilde{K}$) and conjugate vectorized row matrix
     `hatMatrix` ($\widehat{K}$), and block-span equality
     `rank_choiMatrix_eq_finrank_matricizationBlockSpan`.
   - Hadamard-trace Gram matrix `traceInnerMatrix` (bridged to matrix trace and Frobenius inner
     products), biorthogonality of `blockCoeffMatrix` and `dualBlockMatrix` (Lemma 5.2), three-way
     `*`-linearity characterization (Proposition 5.3), span preservation (Corollary 5.4),
     intertwining and full row rank of `hatMatrix` (Lemma 5.5), main Hill representation existence,
     Hermiticity, invertibility, and Hadamard block-compression formulas (Theorem 5.1), minimality
     characterization `isLeast_hillRep_card` / `isMinimalHillRep_iff_eq_rank` (Corollary 5.6), and
     Choi kernel equality `ker_hatMatrix_eq_ker_choiMatrix` (Corollary 5.7).

5. **`Papers/arxiv_2103_14500/MinimalRelations.lean`** (Section 1 and Section 5, second half):
   - Complete characterization of spanning families and minimal Hill representations
     (`minimalHillRep_characterization`, `exists_isMinimalHillRep_iff_span_eq`, Theorems 1.1 and
     5.8), including `dualBlockMatrix_dualBlockMatrix` involutivity.
   - Transition matrix `hillTransitionMatrix` ($\Phi$) and cross matrix `hillCrossMatrix` ($\Xi$)
     intertwining any two minimal Hill representations (`minimalHillRep_transition_relations`,
     `exists_isUnit_tildeMatrix_hillMatrix_rel`, Theorems 1.2 and 5.9).
   - Choi-kernel projection characterization of minimal Hill representations
     (`isMinimalHillRep_of_ker_eq_ker_choiMatrix`, Proposition 5.10), plus a concrete rank-2
     complex witness `exists_rank_two_minimalHillRep_witness` jointly instantiating the main
     theorems.

6. **`Papers/arxiv_2103_14500/BlockStructure.lean`** (Section 6, *More on the matricization $L$ and
   the Hill matrix $\mathbb{H}$*):
   - Block-entry conjugate reciprocity `IsStarLinearMatrixMap.kroneckerBlock_matricization_apply`,
     zero-block equivalences (Lemma 6.1: diagonal, lower/upper triangular, $d$-band, hollow),
     repeated-block equivalences (Lemma 6.2: Toeplitz, Hankel, circulant, centrosymmetric,
     symmetric, Hermitian), and trace/Frobenius block orthogonality (Lemma 6.3).
   - Selection of a block basis directly from the $(i, j)$-blocks of `matricization cL`, explicit
     entry formula `hillMatrix_blockSelection_apply` (Lemma 6.4), entry-retention theorems for zero
     and repeated non-selected blocks (Examples 6.5 and 6.6), and concrete rank-2 complex witnesses.

## Source Notes

Three localized typographical discrepancies in `arXiv:2103.14500v1` (Equation `(2.1)`, Lemma 3.6,
and Proposition 5.10 over $\mathbb{C}$) are documented with formal counterexamples and repaired
statements in `## Formalization Notes`; none affect the main theorems (Theorems 1.1, 1.2, 4.2, 5.1,
5.8, and 5.9).

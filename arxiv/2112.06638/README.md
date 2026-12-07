# Formalization of *On the Column and Row Ranks of a Matrix* (`arXiv:2112.06638v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Block Dimensions of $\mathbf{R}_0$ in the Full QR Decomposition (Section 3.1.1)

- **Source location**: `arXiv:2112.06638v1`, `matrixRank.tex`, Section 3.1.1 (*QR Decomposition*),
  lines 502–509.
- **Note**: For an $m \times n$ matrix $\mathbf{A}$ with $m \ge n$, item 2 of the QR
  Decomposition theorem states that the full QR decomposition may be written as
  $$\mathbf{A} = \mathbf{Q} \begin{bmatrix} \mathbf{R}_0 \\ \mathbf{0} \end{bmatrix},$$
  and describes $\mathbf{R}_0$ as "an $m \times m$ upper triangular matrix". When $m > n$, the
  matrix $\mathbf{A}$ has $n$ columns rather than $m$, so the upper-triangular top block
  $\mathbf{R}_0$ in $\begin{bmatrix} \mathbf{R}_0 \\ \mathbf{0} \end{bmatrix} \in
  \mathbb{R}^{m \times n}$ must be an $n \times n$ upper-triangular matrix (padded below by
  $(m - n) \times n$ zeros), matching Figure 2(b) (line 622). An
  $m \times m$ block $\mathbf{R}_0$ has $m$ columns (and stacking an $m \times m$ block above
  $(m - n)$ zero rows yields $2m - n$ rows), which cannot multiply $\mathbf{Q} \in
  \mathbb{R}^{m \times m}$ to equal an $m \times n$ matrix whenever $m > n$.
- **Lean counterexample**:
  `Papers.arxiv_2112_06638.full_qr_m_by_m_block_counterexample` in
  [`Papers/arxiv_2112_06638/GramSchmidtQR.lean`](Papers/arxiv_2112_06638/GramSchmidtQR.lean) verifies for $m = 2$,
  $n = 1$ ($n \le m$) that $m + (m - n) \neq m$ and $m \neq n$.
- **Amended formalization**:
  `Papers.arxiv_2112_06638.exists_full_qr` in
  [`Papers/arxiv_2112_06638/GramSchmidtQR.lean`](Papers/arxiv_2112_06638/GramSchmidtQR.lean) proves the full QR
  decomposition with $\mathbf{Q} \in O(m)$, upper-trapezoidal $\mathbf{R} \in
  \mathbb{R}^{m \times n}$, upper-triangular $\mathbf{R}_0 \in \mathbb{R}^{n \times n}$, and
  $\mathbf{R} = \begin{bmatrix} \mathbf{R}_0 \\ \mathbf{0} \end{bmatrix}$
  (`blockPadRows hmn R₀`).

## Source & Attribution

- **Title**: *On the Column and Row Ranks of a Matrix*
- **Author(s)**: Jun Lu
- **Copyright**: Copyright © 2021 Jun Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.06638 (`arXiv:2112.06638v1`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the mathematical definitions, lemmas, propositions, theorems,
corollaries, and proofs across Sections 1–5 of Jun Lu, *On the Column and Row Ranks of a Matrix*
(`arXiv:2112.06638v1`). Every declaration resides in the `Papers.arxiv_2112_06638` namespace
and is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms or unproved conjectures assumed.

Specifically, the formalization establishes:
1. The four fundamental subspaces of an $m \times n$ real matrix $\mathbf{A}$, column and row
   ranks, full-rank characterizations, rank-one outer products, the elementary proof that
   $\mathrm{rowRank}(\mathbf{A}) = \mathrm{colRank}(\mathbf{A})$, basis-transfer properties
   between column and row spaces, and the Fundamental Theorem of Linear Algebra (orthogonality and
   dimension decompositions of the four fundamental subspaces).
2. Orthogonal projections onto vectors and subspaces, the least-squares normal equation, the
   Gram-Schmidt orthogonalization and orthonormalization processes, reduced and full QR
   decompositions, and reduced and full LQ decompositions.
3. Full and reduced ULV and URV decompositions, orthogonal invariance of row and column ranks,
   and the second proof that $\mathrm{rowRank}(\mathbf{A}) = \mathrm{colRank}(\mathbf{A})$ via
   ULV decomposition.
4. The CR decomposition $\mathbf{A} = \mathbf{C}\mathbf{R}$ and block-permutation form of the
   reduced row echelon form, the third proof that
   $\mathrm{rowRank}(\mathbf{A}) = \mathrm{colRank}(\mathbf{A})$ via Gaussian elimination / CR
   sandwiching, rank decomposition $\mathbf{A} = \mathbf{D}\mathbf{F}$ and the invertible
   change-of-basis relation between any two rank decompositions, and the invertible equivalence
   normal form $\mathbf{A} = \mathbf{E}_1 \begin{bmatrix} \mathbf{I}_r & \mathbf{0} \\
   \mathbf{0} & \mathbf{0} \end{bmatrix} \mathbf{E}_2$.
5. The Skeleton / CUR decomposition $\mathbf{A} = \mathbf{C}\mathbf{U}^{-1}\mathbf{R}$,
   invertibility of the $r \times r$ intersection submatrix $\mathbf{U} = \mathbf{A}[I, J]$ for
   any selection of $r$ linearly independent columns and $r$ linearly independent rows, and
   explicit rank-2 rectangular witnesses and sharpness counterexamples.

One minor dimension typo in Section 3.1.1 of the source preprint (writing $m \times m$ instead of
$n \times n$ for the upper-triangular block $\mathbf{R}_0$ in full QR when $m > n$) is
documented with a counterexample and amended statement in
`## Formalization Notes`.

## Module Structure & Source Correspondence

| Source Section (`matrixRank.tex`, `arXiv:2112.06638v1`) | Lean Module | Key Declarations in `Papers.arxiv_2112_06638` |
| --- | --- | --- |
| Entrypoint umbrella | [`Papers/arxiv_2112_06638.lean`](Papers/arxiv_2112_06638/) | Re-exports all five submodules |
| Sections 1 & 2 (`Introduction`, `Elementary Way`) | [`ElementaryRankNullity.lean`](Papers/arxiv_2112_06638/ElementaryRankNullity.lean) | `colSpace`, `rowSpace`, `nullSpace`, `leftNullSpace`, `colRank`, `rowRank`, `IsFullRank`, `isFullRank_iff_col_or_row_linearIndependent`, `rank_vecMulVec_eq_one`, `rowRank_eq_colRank_elementary`, `basis_colSpace_of_basis_rowSpace`, `basis_rowSpace_of_basis_colSpace`, `basis_rowSpace_of_isUnit_of_basis_colSpace`, `fundamental_theorem_of_linear_algebra` |
| Subsections 3.1.1–3.1.4 (`QR Decomposition`, `Gram-Schmidt Process`, `LQ Decomposition`) | [`GramSchmidtQR.lean`](Papers/arxiv_2112_06638/GramSchmidtQR.lean) | `projCoeff`, `projOntoVec`, `projOntoVec_eq_outerProduct_mulVec`, `sub_projOntoVec_dotProduct_eq_zero`, `norm_sub_projOntoVec_le`, `normal_equation_least_squares`, `gsOrthogonalCols`, `gsOrthonormalCols`, `gsOrthogonalCols_eq_sub_proj`, `gsOrthogonalCols_orthogonal`, `span_gsOrthogonalCols_Iic`, `span_gsOrthonormalCols_Iic`, `exists_reduced_qr_gramSchmidt_of_fullColRank`, `exists_reduced_qr`, `exists_full_qr`, `full_qr_m_by_m_block_counterexample`, `exists_reduced_lq`, `exists_full_lq` |
| Section 3 & Subsection 3.1.5 (`Orthogonal Matrix Way`, `UTV Decomposition`, `URV Decomposition`) | [`UTVDecomposition.lean`](Papers/arxiv_2112_06638/UTVDecomposition.lean) | `exists_full_ulv_decomposition`, `exists_reduced_ulv_decomposition`, `colRank_orthogonal_mul`, `rowRank_orthogonal_mul`, `colRank_mul_orthogonal`, `rowRank_mul_orthogonal`, `rowRank_eq_colRank_of_blockDiagZero`, `rowRank_eq_colRank_via_ulv`, `exists_full_urv_decomposition`, `exists_reduced_urv_decomposition` |
| Section 4 (`Gaussian Elimination Way`, `Rank Decomposition`, `Beyond UTV Decomposition`) | [`CRAndRankDecomposition.lean`](Papers/arxiv_2112_06638/CRAndRankDecomposition.lean) | `rrefRank`, `rrefPivotCols`, `strictMono_rrefPivotCols`, `crColMatrix`, `crRowMatrix`, `cr_decomposition_eq`, `colRank_eq_rrefRank`, `rrefFullMatrix`, `isReducedRowEchelon_rrefFullMatrix`, `rrefFullMatrix_eq_block_mul_perm`, `exists_cr_decomposition`, `isUnit_transpose_mul_self_of_linearIndependent_col`, `rowRank_eq_colRank_via_cr`, `exists_rank_decomposition_via_ulv`, `exists_rank_decomposition_via_ulv_alt`, `exists_invertible_between_rank_decompositions`, `exists_invertible_equivalence_normal_form`, `rowRank_eq_colRank_via_equivalence` |
| Section 5 (`Skeleton/CUR Decomposition`) | [`SkeletonDecomposition.lean`](Papers/arxiv_2112_06638/SkeletonDecomposition.lean) | `exists_skeleton_decomposition`, `skeleton_decomposition_of_isUnit`, `linearIndependent_intersection_col`, `isUnit_intersection_of_independent_cols_and_rows`, `witnessMatrix`, `witnessMatrix_rank_eq_two`, `witnessMatrix_skeleton_decomposition`, `witnessMatrix_joint_decompositions`, `exists_singular_intersection_of_dependent_cols` |

# Formalization of `arXiv:2112.10856`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Patricia Mariela Morillas, *"Expressions and characterizations for the Moore–Penrose inverse of operators and matrices"* (`arXiv:2112.10856`; *Electronic Journal of Linear Algebra* 29:214–241, 2023; DOI `10.13001/ela.2023.7315`).

## Source & Attribution

- **Title**: *Expressions and characterizations for the Moore–Penrose inverse of operators and matrices*
- **Author(s)**: Patricia Mariela Morillas
- **Copyright**: Copyright © 2021 Patricia Mariela Morillas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.10856 (`arXiv:2112.10856v2`); DOI: https://doi.org/10.13001/ela.2023.7315; Electronic Journal of Linear Algebra 29:214-241, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All modules under `Papers/arxiv_2112_10856/` place every declaration inside `namespace Papers.arxiv_2112_10856` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` or extra axioms.
- Every reference to results and equations in `main.tex` cites the rendered paper theorem/equation number alongside its canonical LaTeX label and `main.tex` line range. The staged `main.tex` is the post-review *Electronic Journal of Linear Algebra* 2023 manuscript (`DOI: 10.13001/ela.2023.7315`, citing 2022–2023 references); local source provenance records bare `arXiv:2112.10856` without a `vN` revision suffix.
- Five statement or prose discrepancies in the source text (Proposition 3(ii) [`P MPI circulant dos`], Theorem 13 [`T MPI expression sum circulant`], Eqs. (5.1)–(5.2) [`E MPI D wtree L tau u`, `E MPI D wtree u`] citing Kurata–Bapat 2016 Thm 11, the `{1, 3, 4}`-inverse prose remark at `main.tex:1309-1310`, and the $D^{\dag}$ formula [`E MPI dmwgo expression with A z`] in Theorem 15 [`T MPI dmwgo`]) are explicitly refuted by counterexample theorems and proved in sharply repaired form, together with standing-hypothesis non-vacuity checks and all downstream results; see [Formalization Notes](#formalization-notes).
- Positive semidefiniteness, rank $n - 2$, and $\widetilde{L}e = 0$ for the generalized Laplacian $\widetilde{L}$ of odd wheel graphs in Section 5.2 (Proposition 8 [`P MPI dmwgo properties 123D`], citing Balaji–Bapat–Goel 2020 Theorem 2) are proved directly from first principles under standard Lean axioms.

## Module Architecture

- [`Papers/arxiv_2112_10856.lean`](Papers/arxiv_2112_10856/): Top-level export module importing all ten leaf modules.
- [`OperatorsCore.lean`](Papers/arxiv_2112_10856/OperatorsCore.lean): Section 1 (Definition 1 [`D MPI`], Theorem 1 [`T MPI caracterizacion` (i)–(vi)], Proposition 1 [`P MPI usando adjunta` (i)–(iii)]) and core Section 2 sum results (Theorem 2 [`T MPI expression sum` (i)–(iv)], Corollary 1 [`C 134 inverse`]).
- [`OperatorSums.lean`](Papers/arxiv_2112_10856/OperatorSums.lean): Section 2 finite-sum expressions and single-equation characterizations (Theorem 3 [`T MPI expression sum injective`], Corollary 2 [`C MPI expression sum injective`], Theorem 4 [`T MPI expression sum surjective`], Corollary 3 [`C MPI expression sum surjective`], Theorem 5 [`T MPI expression sum invertible`]) and norm-convergent infinite series (Proposition 2 at `main.tex:631-643`, Eq. (2.3) [`E MPI series N 2`] at `main.tex:663-666`).
- [`Matrices.lean`](Papers/arxiv_2112_10856/Matrices.lean): Section 3 rank-1 pseudoinverses, finite-matrix sum bridge, Theorem 6 [`T MPI expression`], Corollary 4 [`C MPI expression full rank`], Remark 7 [`R results literature`] (Ben-Israel–Greville, Bell 1981, Plonka–Hoffmanny–Weickertz 2016), Theorem 8 [`T MPI expression full rank comp1`], and Remark 9 (the `Ji (2005)` remark).
- [`MatricesSVD.lean`](Papers/arxiv_2112_10856/MatricesSVD.lean): Section 3 SVD pseudoinverse formula (Eq. (3.3) [`E Sigma`]) and necessity counterexamples (Remark 10 [`R Theorem 3.2 Sivakumar (2020) conditions not necessary`] and Remark 11 [`R Theorem T MPI expression sum conditions not necessary`], `main.tex:893-957`).
- [`CirculantTwoTerm.lean`](Papers/arxiv_2112_10856/CirculantTwoTerm.lean): Section 4 cyclic shift algebra, reverse-order law (Remark 12 [`R MPI rol`]), Lemma 1 [`L circ 2,0,1, ...,1`], and Proposition 3 [`P MPI circulant dos`] (including Formalization Note 1 disproof and sharp repair).
- [`Circulant.lean`](Papers/arxiv_2112_10856/Circulant.lean): Section 4 Fourier diagonalization (Eq. (4.2) [`E MPI circulant lambda c`]), Theorem 13 [`T MPI expression sum circulant`] (including Formalization Note 2 disproof, sharp pairwise-support repair, real case, and full-union complex case), Example 14 [`Ex MPI circulant mas menos`], Proposition 4 [`P MPI circulant suma cero`], and Proposition 5 [`P MPI circulant abbb`].
- [`WeightedTrees.lean`](Papers/arxiv_2112_10856/WeightedTrees.lean): Section 5.1 weighted tree distance matrix $D$, reciprocal-weight Laplacian $L$, Kurata–Bapat Lemma 9, null space $\mathrm{span}\{\tau\}$, perturbation formulas (Eqs. (5.3)–(5.5) [`E MPI D wtree 1`, `E MPI D wtree 2`, `E MPI D wtree Ddage`], `main.tex:1300-1317`), and `{1, 3, 4}`-inverse property of $(D + \alpha\tau\tau^t)^{-1}$.
- [`WeightedTreesLaplacian.lean`](Papers/arxiv_2112_10856/WeightedTreesLaplacian.lean): Section 5.1 explicit Laplacian formula for $D^{\dag}e$, literal Proposition 6 [`P MPI D wtree u Ldelta`] (Eq. (5.6) [`E MPI D wtree u e`], `main.tex:1328-1346`), repaired Kurata–Bapat Theorem 11 (Eqs. (5.1)–(5.2) [`E MPI D wtree L tau u`, `E MPI D wtree u`], `main.tex:1290-1296`), $P_4$ non-vacuity witness, and Formalization Note 3 / Note 4 disproofs.
- [`WheelGraphsSums.lean`](Papers/arxiv_2112_10856/WheelGraphsSums.lean): Section 5.2 combinatorial summation identities (Lemma 2 [`L MPI dmwgo sums`]), entries and identities of $z$ (Lemma 3 [`L MPI dmwgo z1`]), and circulant block identities (Lemma 4 [`L MPI dmwgo z2`]).
- [`WheelGraphs.lean`](Papers/arxiv_2112_10856/WheelGraphs.lean): Section 5.2 distance matrix of odd wheel graphs $W(n)$, Proposition 7 [`P MPI dmwgo null space`], Theorem 15 [`T MPI dmwgo`] (including Formalization Note 5 disproof and sharp repair), and Proposition 8 [`P MPI dmwgo properties 123D`].

## Source-to-Lean Correspondence (`main.tex`)

| Source item (`main.tex`) | Module | Key Lean 4 declaration(s) |
| :--- | :--- | :--- |
| §1 Definition 1 (`D MPI`, `147-159`) | `OperatorsCore` | `isMoorePenroseInverse_iff_penrose`, `IsOneThreeFourInverse`, `isOneThreeFourInverse_moorePenrose`, `isClosed_range_iff_exists_moorePenrose`, `moorePenrose_eq_inverse_of_isInvertible` |
| §1 Theorem 1 (`T MPI caracterizacion`, `180-197`) | `OperatorsCore` | `eq_moorePenrose_iff_comp_eq_starProjection_range_and_ker_adjoint`, `_and_outer`, `_comp_self_adjoint_eq_adjoint`, `_comp_starProjection_range_adjoint`, `_comp_adjoint_eq_starProjection_and_ker`, `_range_and_self`, `tfae_eq_moorePenrose` |
| §1 Proposition 1 (`P MPI usando adjunta`, `214-224`) | `OperatorsCore` | `moorePenrose_eq_moorePenrose_adjoint_comp_self_comp_adjoint`, `moorePenrose_eq_adjoint_comp_moorePenrose_self_comp_adjoint`, `isInvertible_adjoint_comp_self_and_moorePenrose_of_ker_eq_bot`, `isInvertible_self_comp_adjoint_and_moorePenrose_of_range_eq_top` |
| §2 Theorem 2 (`T MPI expression sum`, `362-376`) | `OperatorsCore` | `comp_moorePenrose_eq_zero_of_ne`, `moorePenrose_comp_eq_zero_of_ne`, `range_sum_eq_iSup`, `isClosed_range_sum`, `ker_sum_eq_iInf`, `moorePenrose_sum_eq_sum_moorePenrose`, `starProjection_range_sum_eq_sum` |
| §2 Corollary 1 (`C 134 inverse`, `435-443`) | `OperatorsCore` | `isOneThreeFourInverse_moorePenrose_sum` |
| §2 Remark (`449-454`) | `OperatorSums` | `range_adjoint_le_ker_sum_erase`, `range_sum_erase_le_ker_adjoint`, `isClosed_range_sum_erase` |
| §2 Theorem 3 & Corollary 2 (`T`/`C MPI expression sum injective`, `456-539`) | `OperatorSums` | `moorePenrose_eq_moorePenrose_sum_normalGram_comp_sum_adjoint_sub`, `sum_normalGram_comp_moorePenrose`, `moorePenrose_eq_moorePenrose_sum_normalGram_comp_adjoint`, `ker_sum_eq_bot_iff_range_adjoint_eq_ker_sum_erase`, `isInvertible_sum_normalGram_of_ker_eq_bot`, `isInvertible_sum_normalGram_and_comp_eq_adjoint_iff_of_injective` |
| §2 Theorem 4 & Corollary 3 (`T`/`C MPI expression sum surjective`, `546-574`) | `OperatorSums` | `moorePenrose_eq_sum_adjoint_comp_moorePenrose_sum_self_comp_adjoint_sub`, `moorePenrose_comp_sum_self_comp_adjoint`, `moorePenrose_eq_adjoint_comp_moorePenrose_sum_self_comp_adjoint`, `range_sum_eq_top_iff_range_sum_erase_eq_ker_adjoint`, `isInvertible_sum_self_comp_adjoint_of_range_eq_top`, `isInvertible_sum_self_comp_adjoint_and_comp_eq_adjoint_iff_of_surjective` |
| §2 Theorem 5 (`T MPI expression sum invertible`, `578-589`) | `OperatorSums` | `sum_comp_eq_starProjection_ker_sum_erase_adjoint_iff_of_isInvertible`, `comp_sum_eq_starProjection_ker_sum_erase_iff_of_isInvertible`, `eq_moorePenrose_iff_sum_comp_and_comp_sum_of_isInvertible` |
| §2 Proposition 2 & Eq. (2.3) (`E MPI series N 2`, `631-686`) | `OperatorSums` | `range_tail_le_range`, `eventually_eq_zero_of_tendsto_of_injective_or_surjective`, `eventually_eq_zero_of_hasSum_of_injective_or_surjective`, `sum_finset_eq_of_eventually_zero` |
| §3 Rank-1 & Theorem 6 (`T MPI expression`, `702-769`) | `Matrices` | `pinv_vecMulVec_star`, `pinv_sum_eq_sum_pinv`, `pinv_sum_smul_vecMulVec_star`, `pinv_eq_pinv_add_sum_vecMulVec_sub_of_orthonormal`, `pinv_eq_pinv_add_sum_vecMulVec_sub` |
| §3 Corollary 4 (`C MPI expression full rank`, `775-786`) | `Matrices` | `pinv_eq_conjTranspose_mul_add_sum_sq_vecMulVec_inv_mul`, `pinv_eq_mul_conjTranspose_add_sum_sq_vecMulVec_inv`, `pinv_eq_add_sum_vecMulVec_inv_sub`, `c_mpi_expression_full_rank` |
| §3 Remark 7 (`R results literature`, `788-813`) | `Matrices` | `mul_add_sum_vecMulVec_eq_one`, `bell_pinv_eq_of_isStarNormal`, `plonka_hoffmanny_weickertz_pinv_eq` |
| §3 Theorem 8 (`T MPI expression full rank comp1`) & Remark 9 (`Ji`, `819-869`) | `Matrices` | `pinv_unique_eq_conjTranspose_mul_add`, `pinv_unique_eq_mul_conjTranspose_add`, `isUnit_add_and_pinv_sub_of_range_ker`, `pinv_add_sub_of_range_ker_of_card_eq`, `ji_2005_pinv_eq` |
| §3 SVD Eq. (3.3) (`E Sigma`) & Remarks 10–11 (`876-957`) | `MatricesSVD` | `pinv_eq_of_isUnitarySVD`, `pinv_fromBlocks_diagonal_zero`, `sivakumar_ne_zero_and_pinv_add_of_ortho`, `sivakumar_svd_block_witness`, `exists_pinv_add_eq_and_sivakumar_ne_zero_fin_two`, `pinv_add_three_smul_eq_sum_pinv_of_inv_add`, `pinv_add_three_svd_neg_witness`, `inv_add_eq_add_inv_iff_sq_add_mul_add_sq`, `sq_add_mul_add_sq_eq_zero_iff`, `inv_add_ne_add_inv_of_real` |
| §4 Shifts, Remark 12 (`R MPI rol`), Lemma 1 (`L circ 2,0,1, ...,1`, `980-1045`) | `CirculantTwoTerm` | `circShift`, `circRho`, `rowCirculant_mul_split`, `pinv_circShift_pow_mul_rowCirculant`, `isUnit_circOneOne_add_alt`, `inv_circOneOne_add_alt`, `isUnit_circOneNegOne_add_allOnes`, `inv_circOneNegOne_add_allOnes` |
| §4 Proposition 3 (`P MPI circulant dos`, `1083-1104`) | `CirculantTwoTerm` | `not_isUnit_smul_one_add_smul_circShift_iff`, `pinv_smul_one_add_smul_circShift_of_even`, `pinv_smul_one_add_smul_circShift_of_neg`, `pinv_sub_shift_eq_rowCirculant_arith`, `refuted_circulant_sub_shift_pinv_eq_two_sub_n` |
| §4 DFT Eq. (4.2) & Theorem 13 (`T MPI expression sum circulant`, `1134-1163`) | `Circulant` | `morillasEig`, `pinv_diagonal`, `pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal`, `pinv_rowCirculant_eq_map_star_dftMatrix_mul_diagonal_ite`, `refuted_circulant_sum_pinv_of_disjoint_eig_rho`, `pinv_rowCirculant_sum_of_pairwise_disjoint_support`, `isUnit_rowCirculant_sum_of_pairwise_disjoint_support`, `pinv_rowCirculant_sum_ofReal_of_disjoint_eig_rho`, `pinv_rowCirculant_sum_of_disjoint_eig_rho_of_iUnion_univ` |
| §4 Example 14 (`Ex MPI circulant mas menos`), Propositions 4–5 (`P MPI circulant suma cero`, `P MPI circulant abbb`, `1165-1238`) | `Circulant` | `ex_mpi_circulant_mas_menos`, `pinv_rowCirculant_eq_sub_mean_add_allOnes`, `pinv_rowCirculant_eq_add_const_sub_allOnes`, `circAbbb_mul_self`, `pinv_circAbbb_unit`, `pinv_circAbbbPat_alpha_beta`, `pinv_circAbbbPat` |
| §5.1 Weighted trees & Eqs. (5.3)–(5.5) (`E MPI D wtree 1`–`E MPI D wtree Ddage`, `1271-1326`) | `WeightedTrees` | `weightedTreeLap_mul_weightedTreeDistMatrix`, `ker_weightedTreeDistMatrix_eq_span_treeTau`, `weightedTreeDistMatrix_pinv_eq_add_inv_sub`, `weightedTreeDistMatrix_pinv_unique_of_mul_eq`, `isOneThreeFourInverse_matrix_weightedTreeDistMatrix_add_inv`, `isOneThreeFourInverse_clm_weightedTreeDistMatrix_add_inv`, `weightedTreeDistMatrix_pinv_mulVec_one`, `weightedTreeDistMatrix_pinv_mulVec_one_unique` |
| §5.1 Eqs. (5.1)–(5.2) (`E MPI D wtree L tau u`, `E MPI D wtree u`), Eq. (5.6) (`E MPI D wtree u e`) & Proposition 6 (`P MPI D wtree u Ldelta`, `1290-1346`) | `WeightedTreesLaplacian` | `weightedTreeDistMatrix_pinv_mulVec_one_eq_lap`, `treeU_eq_lap_mulVec_tau`, `treeUCorrected_eq_lap_mulVec_tau`, `weightedTreeDistMatrix_pinv_eq_laplacian_sub`, `pathFourWeights_kurataBapat_standing`, `refuted_kurataBapat_thm11_plus`, `not_forall_weightedTree_pinv_eq_laplacian_add_treeU`, `refuted_weightedTree_add_oneInverse` |
| §5.2 Lemmas 2–4 (`L MPI dmwgo sums`, `L MPI dmwgo z1`, `L MPI dmwgo z2`, `1428-1815`) | `WheelGraphsSums` | `wheelSums_of_five_add_four_mul`, `wheelSums_of_seven_add_four_mul`, `wheelZNat`, `wheelZ`, `sum_wheelZNat_even`, `sum_wheelZNat_odd`, `vecMul_rowCirculant_wheelZ`, `rowCirculant_wheelUV_mul_rowCirculant_wheelZ` |
| §5.2 Proposition 7 (`P MPI dmwgo null space`), Theorem 15 (`T MPI dmwgo`), Proposition 8 (`P MPI dmwgo properties 123D`, `1352-1427`, `1820-1922`) | `WheelGraphs` | `dist_wheelGraph`, `wheelDistMatrix`, `ker_wheelDistMatrix_mulVecLin`, `p_mpi_dmwgo_null_space`, `wheelDistMatrix_add_vecMulVec_inv`, `wheelDistMatrix_pinv_eq_sub_alt`, `refuted_wheelDistMatrix_pinv_add_alt_of_odd`, `refuted_wheelDistMatrix_pinv_add_alt`, `wheelGenLap`, `posSemidef_wheelGenLap`, `p_mpi_dmwgo_properties` |

## Formalization Notes

This section documents statement and prose discrepancies identified during the Lean 4 formalization of Patricia Mariela Morillas, *"Expressions and characterizations for the Moore–Penrose inverse of operators and matrices"* (`arXiv:2112.10856`, `main.tex`; *Electronic Journal of Linear Algebra* 29:214–241, 2023, DOI `10.13001/ela.2023.7315`). Every counterexample and repaired theorem below is proved under standard Lean axioms.

---

### 1. Proposition 3(ii) (`P MPI circulant dos`, `main.tex:1101`)

- **Source statement (`arXiv:2112.10856`, `main.tex:1098-1102`)**: For $C = \alpha I + \beta \Pi$ with $\alpha, \beta \in \mathbb{C} \setminus \{0\}$ and $\alpha = -\beta$, the first expression (`main.tex:1099-1100`),
  $$C^{\dag} = \frac{1}{2\alpha}\!\left(-\frac{1}{n}\mathrm{circ}(1, 3, 5, \ldots, 2n - 1) + ee^t\right),$$
  is exact, whereas the rewritten expression on line 1101,
  $$C^{\dag} = \frac{1}{2nc_1}\mathrm{circ}(n - 1, n - 3, n - 5, \ldots, 2 - n, 1 - n),$$
  uses the undefined symbol $c_1$ (intended to be $\alpha$) and prints the penultimate entry as $2 - n$ rather than $3 - n$. For $k = 0, 1, \ldots, n - 1$, the exact generating vector is $n - 1 - 2k$, whose last two entries are $n - 1 - 2(n - 2) = 3 - n$ and $n - 1 - 2(n - 1) = 1 - n$.
- **Disproof (`Papers/arxiv_2112_10856/CirculantTwoTerm.lean`)**:
  `Papers.arxiv_2112_10856.refuted_circulant_sub_shift_pinv_eq_two_sub_n` proves that for $n = 3$, $\alpha = 1$, $\beta = -1$, and every scalar $c_1 \in \mathbb{C}$, `(1 • 1 + (-1) • circShift ℂ 3).pinv` does not equal `(2 * 3 * c₁)⁻¹ • Matrix.rowCirculant ![3 - 1, 2 - 3, 1 - 3]`.
- **Sharp repair (`Papers/arxiv_2112_10856/CirculantTwoTerm.lean`)**:
  `Papers.arxiv_2112_10856.pinv_smul_one_add_smul_circShift_of_neg` proves the exact first expression (`main.tex:1099-1100`), and `Papers.arxiv_2112_10856.pinv_sub_shift_eq_rowCirculant_arith` proves
  $$(\alpha I - \alpha \Pi)^{\dag} = \frac{1}{2\alpha n}\mathrm{circ}(n - 1, n - 3, \ldots, 3 - n, 1 - n)$$
  for all $n \ge 2$ and $\alpha \in \mathbb{C} \setminus \{0\}$.

---

### 2. Theorem 13 (`T MPI expression sum circulant`, `main.tex:1151-1163`)

- **Source statement (`arXiv:2112.10856`, `main.tex:1151-1163`)**: For $\{c_k\}_{k=1}^K \subseteq \mathbb{C}^n$, $\lambda_k = \sqrt{n}\overline{F}c_k$, and $\widetilde{\lambda_k} = \sqrt{n}\overline{F}\rho(c_k)$, the theorem assumes $\mathrm{supp}(\lambda_k) \cap \mathrm{supp}(\widetilde{\lambda_{k'}}) = \emptyset$ for all $k \neq k'$ and concludes $(\mathrm{circ}(\sum_{k=1}^K c_k))^{\dag} = \sum_{k=1}^K \mathrm{circ}(c_k)^{\dag}$ (and invertibility of $\mathrm{circ}(\sum_k c_k)$ when $\bigcup_{k=1}^K \mathrm{supp}(\lambda_k) = \{1, \ldots, n\}$).
- **Why it fails**: Because $\widetilde{\lambda_k}(r) = \lambda_k(-r)$ (`morillasEig_circRho`), requiring $\mathrm{supp}(\lambda_k) \cap \mathrm{supp}(\widetilde{\lambda_{k'}}) = \emptyset$ only prevents index $r$ from appearing in $\mathrm{supp}(\lambda_k)$ while $-r$ appears in $\mathrm{supp}(\lambda_{k'})$. Over $\mathbb{C}$ for $n \ge 3$, distinct summands can share a non-self-opposite frequency support $\mathrm{supp}(\lambda_k) \cap \mathrm{supp}(\lambda_{k'}) \neq \emptyset$. Concretely, for $n = 3$ and $K = 2$, taking $c_1 = c_2 = (\sqrt{3})^{-1} F (0, 1, 0)^T$ yields $\lambda_1 = \lambda_2 = (0, 1, 0)^T$ and $\widetilde{\lambda_1} = \widetilde{\lambda_2} = (0, 0, 1)^T$, so $\mathrm{supp}(\lambda_k) \cap \mathrm{supp}(\widetilde{\lambda_{k'}}) = \emptyset$ for $k \neq k'$, yet $(\mathrm{circ}(c_1 + c_2))^{\dag} = \frac{1}{2}\mathrm{circ}(c_1)^{\dag} \neq 2\,\mathrm{circ}(c_1)^{\dag}$.
- **Disproof (`Papers/arxiv_2112_10856/Circulant.lean`)**:
  `Papers.arxiv_2112_10856.refuted_circulant_sum_pinv_of_disjoint_eig_rho` exhibits $c : \mathrm{Fin}\,2 \to \mathrm{Fin}\,3 \to \mathbb{C}$ satisfying the literal support-disjointness condition for which `(Matrix.rowCirculant (∑ k, c k)).pinv ≠ ∑ k, (Matrix.rowCirculant (c k)).pinv`.
- **Sharp repair and true special cases (`Papers/arxiv_2112_10856/Circulant.lean`)**:
  - Under the sharp hypothesis $\mathrm{supp}(\lambda_k) \cap \mathrm{supp}(\lambda_{k'}) = \emptyset$ for $k \neq k'$, `pinv_rowCirculant_sum_of_pairwise_disjoint_support`, `isUnit_rowCirculant_sum_of_pairwise_disjoint_support`, and `inv_rowCirculant_sum_of_pairwise_disjoint_support` prove pseudoinverse additivity, invertibility, and the inverse formula.
  - Whenever all $c_k \in \mathbb{R}^n$ (where $\widetilde{\lambda_k} = \overline{\lambda_k}$ has the same support as $\lambda_k$), the literal $\rho$-disjointness hypothesis is sufficient (`pinv_rowCirculant_sum_ofReal_of_disjoint_eig_rho`, `isUnit_rowCirculant_sum_ofReal_of_disjoint_eig_rho`).
  - Whenever $\bigcup_{k=1}^K \mathrm{supp}(\lambda_k) = \mathrm{Fin}\,n$, the literal $\rho$-disjointness hypothesis also implies pairwise disjointness of $\mathrm{supp}(\lambda_k)$, so both the pseudoinverse additivity and invertibility claims hold over $\mathbb{C}$ (`pinv_rowCirculant_sum_of_disjoint_eig_rho_of_iUnion_univ`, `isUnit_rowCirculant_sum_of_disjoint_eig_rho_of_iUnion_univ`), validating Example 14 (`Ex MPI circulant mas menos`, `main.tex:1165-1188`, `ex_mpi_circulant_mas_menos`) and Proposition 4 (`P MPI circulant suma cero`, `main.tex:1195-1207`, `pinv_rowCirculant_eq_sub_mean_add_allOnes`, `pinv_rowCirculant_eq_add_const_sub_allOnes`).

---

### 3. Equations (5.1)–(5.2) (`E MPI D wtree L tau u`, `E MPI D wtree u`, `main.tex:1290-1296`)

- **Source statement (`arXiv:2112.10856`, `main.tex:1288-1296`, citing Kurata–Bapat 2016 Theorem 11)**: For a weighted tree $T$ with distance matrix $D$, reciprocal-weight Laplacian $L$, degree-defect vector $\tau = 2e - \delta$, nonzero edge weights, and $\sum_{e \in E(T)} w_e = 0$, the text reproduces:
  $$D^{\dag} = -\frac{1}{2} L + u\tau^t + \tau u^t, \qquad u = \frac{1}{2}\!\left(D^{\dag} e + \frac{e^t D^{\dag} e}{4} \tau\right).$$
- **Why it fails**: Because $DL = e\tau^t - 2I$ (`weightedTreeDistMatrix_mul_weightedTreeLap`) and $D^{\dag} D = I - \frac{1}{\|\tau\|^2}\tau\tau^t$, multiplying on the left by $D^{\dag}$ gives $D^{\dag} = -\frac{1}{2}L + u_{\mathrm{corr}}\tau^t + \tau u_{\mathrm{corr}}^t$ with a minus sign in $u_{\mathrm{corr}}$:
  $$u_{\mathrm{corr}} = \frac{1}{2}\!\left(D^{\dag} e - \frac{e^t D^{\dag} e}{4} \tau\right).$$
  The `+` formula fails whenever $e^t D^{\dag} e \neq 0$ (equivalently $\tau^t L \tau \neq 0$, since $e^t D^{\dag} e = -2 \tau^t L \tau / \|\tau\|^4$). Note that in Proposition 6 (`P MPI D wtree u Ldelta`, `main.tex:1328-1346`), substituting $D^{\dag}e = \|\tau\|^{-2} L\tau - \frac{\tau^t L\tau}{\|\tau\|^4}\tau$ and $e^t D^{\dag}e = -2\frac{\tau^t L\tau}{\|\tau\|^4}$ into the literal `+` definition `treeU` reproduces Eq. (5.6) (`E MPI D wtree u e`, `main.tex:1334-1335`) with coefficient $-\frac{3\tau^t L\tau}{2\|\tau\|^4}$, while substituting into the corrected $u_{\mathrm{corr}}$ (`treeUCorrected`) yields coefficient $-\frac{\tau^t L\tau}{2\|\tau\|^4}$.
- **Standing-hypothesis non-vacuity and disproofs (`Papers/arxiv_2112_10856/WeightedTreesLaplacian.lean`)**:
  - `Papers.arxiv_2112_10856.pathFourWeights_kurataBapat_standing` verifies that the 4-vertex path $P_4$ with edge weights $(1, 1, -2)$ satisfies every standing assumption (tree, symmetry, nonzero edge weights, zero non-edge weights, total weight $0$, and $\tau^t L \tau = 1/2 \neq 0$).
  - `Papers.arxiv_2112_10856.refuted_kurataBapat_thm11_plus` and `Papers.arxiv_2112_10856.not_forall_weightedTree_pinv_eq_laplacian_add_treeU` prove that the `+` formula fails on this weighted tree.
- **Sharp repair (`Papers/arxiv_2112_10856/WeightedTreesLaplacian.lean`)**:
  `Papers.arxiv_2112_10856.weightedTreeDistMatrix_pinv_eq_laplacian_sub` proves $D^{\dag} = -\frac{1}{2} L + u_{\mathrm{corr}}\tau^t + \tau u_{\mathrm{corr}}^t$ for every weighted tree with nonzero edge weights summing to $0$ (including when $\tau^t L \tau = 0$), `treeUCorrected_eq_lap_mulVec_tau` proves its Laplacian formula, and `treeU_eq_lap_mulVec_tau` proves literal Proposition 6 (`P MPI D wtree u Ldelta`, Eq. (5.6) [`E MPI D wtree u e`], `main.tex:1328-1346`) for `treeU`.

---

### 4. Prose Reference to $D + \alpha\tau\tau^t$ as a $\{1, 3, 4\}$-Inverse (`main.tex:1309-1310`)

- **Source statement (`arXiv:2112.10856`, `main.tex:1309-1310`)**: *"By Corollary 1, the invertible matrix $D + \alpha\tau\tau^t$ is a $\{1, 3, 4\}$-inverse of $D$."*
- **Why it needs qualification**: Corollary 1 (`C 134 inverse`, `main.tex:435-443`) applies to the Moore–Penrose inverse $(A_1 + A_2)^{\dag}$; for $A_1 = D$ and $A_2 = \alpha\tau\tau^t$ (with $D + \alpha\tau\tau^t$ invertible), it shows that $(D + \alpha\tau\tau^t)^{\dag} = (D + \alpha\tau\tau^t)^{-1}$ — not $D + \alpha\tau\tau^t$ itself — is a $\{1, 3, 4\}$-inverse of $D$. Indeed, $D(D + \alpha\tau\tau^t)D = D^3$, which need not equal $D$.
- **Disproof and positive theorems (`Papers/arxiv_2112_10856/WeightedTrees.lean`, `Papers/arxiv_2112_10856/WeightedTreesLaplacian.lean`)**:
  - `Papers.arxiv_2112_10856.isOneThreeFourInverse_matrix_weightedTreeDistMatrix_add_inv` and `isOneThreeFourInverse_clm_weightedTreeDistMatrix_add_inv` prove that `(D + α τ τᵀ)⁻¹` is a `{1, 3, 4}`-inverse of `D`.
  - `Papers.arxiv_2112_10856.refuted_weightedTree_add_oneInverse` proves on $P_4$ with weights $(1, 1, -2)$ that `D * (D + α τ τᵀ) * D ≠ D` for every $\alpha \in \mathbb{R}$, so $D + \alpha\tau\tau^t$ fails `{1}`-inversion.

---

### 5. Theorem 15 (`T MPI dmwgo`, `E MPI dmwgo expression with A z`, `main.tex:1820-1842`)

- **Source statement (`arXiv:2112.10856`, `main.tex:1820-1842`)**: For an odd wheel graph $W(n)$ ($n \ge 5$ odd), $a = (0, -1, 1, \ldots, -1, 1)^t$, and $v = (1, -1, \ldots, 1, -1)^t \in \mathbb{R}^{n-1}$, the first displayed equation of Theorem 15 (`E T MPI dmwgo D+aat inv`, `main.tex:1825-1832`) gives $(D + aa^t)^{-1}$ with lower-right block $\mathrm{circ}(z)$, the proof identity (`E T MPI dmwgo aat`, `main.tex:1845-1851`) gives $aa^t = \mathrm{diag}(0, \mathrm{circ}(v))$, and the second displayed equation (`E MPI dmwgo expression with A z`, `main.tex:1834-1841`) prints the lower-right block of $D^{\dag} = (D + aa^t)^{-1} - \frac{1}{(n-1)^2} aa^t$ as $\mathrm{circ}(z + v)$ rather than $\mathrm{circ}(z - v)$.
- **Disproof (`Papers/arxiv_2112_10856/WheelGraphs.lean`)**:
  `Papers.arxiv_2112_10856.refuted_wheelDistMatrix_pinv_add_alt_of_odd` disproves the second displayed equation of Theorem 15 (`E MPI dmwgo expression with A z`, `main.tex:1834-1841`) with `circ(z + v)` for every odd $n \ge 5$ (and `refuted_wheelDistMatrix_pinv_add_alt` gives the explicit $n = 5$ instance), showing the $(1, 1)$-entry differs by $2 / (n - 1)^2$.
- **Sharp repair (`Papers/arxiv_2112_10856/WheelGraphs.lean`)**:
  `Papers.arxiv_2112_10856.wheelDistMatrix_pinv_eq_sub_alt` (and `wheelDistMatrix_pinv_reindex`) proves the $D^{\dag}$ formula (`E MPI dmwgo expression with A z`, `main.tex:1834-1841`) with lower-right block $\mathrm{circ}(z - v)$ (`wheelPinvBlock`) for every odd $n \ge 5$, while `wheelDistMatrix_add_vecMulVec_inv` proves the $(D + aa^t)^{-1}$ formula (`E T MPI dmwgo D+aat inv`, `main.tex:1825-1832`) verbatim.

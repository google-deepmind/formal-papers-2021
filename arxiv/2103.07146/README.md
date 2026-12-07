# Formalization of *An efficient, memory-saving approach for the Loewner framework* (`arXiv:2103.07146v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Davide Palitta and Sanda Lefteriu
* **Source**: `main.tex` (`arXiv:2103.07146v1`; published in *Journal of Scientific Computing*, 2022, DOI: https://doi.org/10.1007/s10915-022-01800-3)
* **Lean Modules**: `Papers/arxiv_2103_07146/*.lean` (`Papers.arxiv_2103_07146`)

## Source & Attribution

- **Title**: *An efficient, memory-saving approach for the Loewner framework*
- **Author(s)**: Davide Palitta, Sanda Lefteriu
- **Copyright**: Copyright © 2021 Davide Palitta, Sanda Lefteriu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.07146 (`arXiv:2103.07146v1`); arXiv math.NA (2021); published version DOI https://doi.org/10.1007/s10915-022-01800-3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

### Shared `PaperLib/` Dependencies

* `PaperLib.NumericalAnalysis.LinearAlgebra.HSSMatrix`:
  * Hadamard rank submultiplicativity (`Matrix.rank_hadamard_le`), rank-one outer-product diagonal scaling (`Matrix.hadamard_vecMulVec_eq_diagonal_mul_diagonal`), fast pointwise `mulVec`, and Euclidean spectral-norm bounds (`Matrix.l2_opNorm_diagonal_mul_diagonal_le`).
  * Fiedler–Markham complementary off-diagonal kernel equivalence (`Matrix.kerSubmatrixInvEquiv`) and block rank invariance under matrix inversion.
  * Sequential block $(\alpha, \beta)$-HSS generators (`Matrix.HSSGen`), off-diagonal cut-rank predicate (`Matrix.IsHSSBlockRankLe`), bidirectional cut-rank/generator equivalence (`Matrix.isHSSBlockRankLe_iff_exists_hssGen`), HSS inverse preservation (`Matrix.IsHSSBlockRankLe.inv`, `Matrix.HSSGen.exists_inv`), two-pass linear-complexity matrix-vector multiplication (`Matrix.HSSGen.fastMulVec`, `Matrix.HSSGen.fastMulVecFlops_le`), and constructive HSS closure operations (`diagScale`, `add`, `sub`, `finSum`, `hadamardSumOuter`).
* `PaperLib.LinearAlgebra.Determinant.Cauchy`, `PaperLib.LinearAlgebra.Matrix.Kronecker`, `PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov`, `PaperLib.Analysis.Matrix.HadamardProduct`, and `TauCeti.LinearAlgebra.Matrix.Rank`.

### Paper Formalization (`Papers/arxiv_2103_07146/`, `namespace Papers.arxiv_2103_07146`)

1. **`Papers/arxiv_2103_07146/Defs.lean`** (core definitions):
   * `cauchyDiffMatrix`, `loewnerMatrix`, `shiftedLoewnerMatrix`, `pairPerm`, `halfHalfRightFreq`, `halfHalfLeftFreq`, `oddEvenRightFreq`, `oddEvenLeftFreq`, `rightTangentialVal`, `leftTangentialVal`, `loewnerTransfer`, and `reducedLoewnerTransfer` with `_def` and `@[simp] _apply` API.
2. **`Papers/arxiv_2103_07146/Basic.lean`** (Section 2 & Subsection 3.1 algebra):
   * Hadamard factorizations (`loewnerMatrix_eq_cauchy_hadamard`, `shiftedLoewnerMatrix_eq_cauchy_hadamard`) and Cauchy determinant/invertibility bridges (`det_cauchyDiffMatrix`, `isUnit_cauchyDiffMatrix_iff`).
   * Complex-conjugate frequency partition properties (`Half&Half`, `Odd&Even`), tangential measurement equivariance under $\mathbf{H}(\bar{s}) = \overline{\mathbf{H}(s)}$, and Section 2 Remarks 1–2 specializations (`loewnerMatrix_siso_apply`, `shiftedLoewnerMatrix_siso_apply`, `loewnerMatrix_block_apply`, `shiftedLoewnerMatrix_block_apply`).
   * Diagonal Sylvester equations with uniqueness (`sylvester_loewnerMatrix`, `existsUnique_sylvester_loewnerMatrix`, `sylvester_shiftedLoewnerMatrix`, `existsUnique_sylvester_shiftedLoewnerMatrix`) and shift relations (`shiftedLoewnerMatrix_sub_mul_diagonal`, `shiftedLoewnerMatrix_sub_diagonal_mul`, `shiftedLoewnerMatrix_sub_smul_loewnerMatrix`, `sub_smul_eq_of_sylvester`).
3. **`Papers/arxiv_2103_07146/Transfer.lean`** (Section 2 realization, interpolation & SVD reduction):
   * Bridges to `Matrix.pencilTransfer` (`loewnerTransfer_eq_pencilTransfer`, `reducedLoewnerTransfer_eq_pencilTransfer`), exact right and left tangential interpolation (`loewnerTransfer_mulVec_col`, `row_vecMul_loewnerTransfer`), Petrov–Galerkin interpolation inheritance (`reducedLoewnerTransfer_mulVec_col`, `row_vecMul_reducedLoewnerTransfer`), and SVD-projected pencil invertibility (`projected_pencil_eq_of_svd`, `projected_pencil_eq_of_truncated_svd`, `isUnit_projected_pencil_of_svd`).
   * Non-vacuity witnesses `siso_fin_two_bitangential_interp_rat` and `conj_partition_fin_four_witness`.
4. **`Papers/arxiv_2103_07146/RealTransform.lean`** (Section 2 real basis, squared Sylvester equations & Table 1 rank halving):
   * Unitary $2 \times 2$ and $2m \times 2m$ change-of-basis matrices (`piBlock`, `realBasisMatrix`), entrywise reality of all eight transformed Loewner matrices (`realConjRe`, `realLeftRe`, `realRightRe`, `real_entries_all_eight_loewner_matrices`), real-extracted Sylvester and shift equations, invertibility preservation (`isUnit_realConj_iff`, `isUnit_realConjRe_iff`), and transfer-function invariance (`loewnerTransfer_realConj`, `map_ofReal_loewnerTransfer_realConjRe`).
   * Non-diagonality of $\bm{\Lambda}_r$ (`exists_offDiag_ne_zero_realConj_oddEvenRightFreq`) versus diagonality of $\bm{\Lambda}_r^2, \bm{M}_r^2$ (`oddEvenRealRightSq`, `oddEvenRealLeftSq`, `realConjRe_diagonal_oddEvenRightFreq_sq`, `realConjRe_diagonal_oddEvenLeftFreq_sq`), squared Sylvester equations with unique solvability (`existsUnique_sylvester_sq_realConjRe_loewnerMatrix_oddEven`, `existsUnique_sylvester_sq_realConjRe_shiftedLoewnerMatrix_oddEven`), and exact Cauchy rank halving (`rank_cauchyDiffMatrix_oddEvenFreq_eq` $= 2m$ vs `rank_cauchyDiffMatrix_oddEvenRealSq_eq` $= m$).
5. **`Papers/arxiv_2103_07146/RealHSS.lean`** (real Cauchy–Hadamard, rank bounds & HSS theory):
   * $2(p + q)$-term diagonal–Cauchy expansions (`eq_sum_diagonal_cauchy_of_sq_sylvester`, `eq_sum_diagonal_cauchy_shifted_of_sq_sylvester`), exact real matrix-vector product (`sub_smul_mulVec_eq_of_sq_sylvester`), and $4(p + q)\,\mathrm{rank}(\mathcal{C})$ pencil rank bound (`rank_sub_smul_le_of_sq_sylvester`).
   * Real HSS inexact matrix-vector products (`realApproxPencilMulVec`, `realHssApproxPencilMulVec`, `realInexactErrorMatrix`) with spectral error bounds (`l2_opNorm_realInexactErrorMatrix_le`, `l2_opNorm_realInexactErrorMatrix_le_of_entry_bound`), linear $O((p + q)(\alpha + β + 1)N)$ FLOP bound (`realHssApproxPencilMulVecFlops_le`), real $(2(p+q)\alpha, 2(p+q)\beta)$-HSS Loewner closure and inverse preservation (`realLoewnerHSSGen`, `exists_inv_realLoewnerHSSGen`), and joint witnesses `oddEven_real_fin_four_witness` and `oddEven_real_fin_four_nonsingular_witness`.
6. **`Papers/arxiv_2103_07146/CauchyHSS.lean`** (Subsection 3.1 Theorem 1, Corollary 1, transpose-vs-conjugate-transpose disproofs & Remarks 3–4):
   * Repaired Theorem 1 diagonal–Cauchy decompositions (`loewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix`, `shiftedLoewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix`), repaired Corollary 1 matrix-free pencil product (`shiftedLoewnerMatrix_sub_smul_mulVec`), self-conjugate recovery lemmas, and Section 2–compliant `ℂ` disproofs of the literal `*`-formulas.
   * Remarks 3 & 4 Hadamard rank and spectral/Frobenius norm bounds (`rank_loewnerMatrix_le`, `rank_shiftedLoewnerMatrix_sub_smul_le`, `l2_opNorm_loewnerMatrix_le_frobenius`, `l2_opNorm_loewnerMatrix_le_sqrt_sum`, `l2_opNorm_shiftedLoewnerMatrix_le_frobenius`, `l2_opNorm_shiftedLoewnerMatrix_le_sqrt_sum`).
7. **`Papers/arxiv_2103_07146/InexactHSS.lean`** (Subsections 3.2–3.3 Proposition 1, Remark 7 & Section 4 metrics):
   * Repaired Proposition 1 two-pass HSS inexact matrix-vector products (`approxPencilMulVec`, `hssApproxPencilMulVec`, `inexactErrorMatrix`, `shiftedLoewnerMatrix_sub_smul_mulVec_eq_hssApprox_add_error`), Section 2–compliant `ℂ` disproof of the literal `*` inexact formula (`exists_inexact_mulVec_ne_star_formula_complex`), spectral error bounds in vector $\ell_\infty$, entrywise max, and canonical `Matrix.linftyOpSeminormedAddCommGroup` $L^\infty$ operator norms (`l2_opNorm_inexactErrorMatrix_le_sum`, `l2_opNorm_inexactErrorMatrix_le_max_sup_sq`, `l2_opNorm_inexactErrorMatrix_le_max_linftyOpNorm_sq`), linear $O((p + q)(\alpha + \beta + 1)N)$ FLOP bound (`hssApproxPencilMulVecFlops_le`), and Table 2 $O((\alpha + \beta + p + q + 1)N)$ storage bound (`hssApproxStorageCount_le`).
   * Remark 7 HSS Loewner generator closure, inverse preservation, and inverse matvec FLOP bound (`loewnerHSSGen`, `isHSSBlockRankLe_loewnerHSSGen`, `exists_inv_loewnerHSSGen`, `exists_inv_loewnerHSSGen_flops_le`).
   * Section 4 normalized frequency-response error (`normalizedResponseError`) and Galerkin–ADI Sylvester residual (`galerkinSylvesterResidual`, `norm_sub_loewnerMatrix_apply_eq_div`), plus joint witness `mimo_fin_four_hss_loewner_witness`.

## Empirical Numerical Experiments Note

Examples 1–3 in Sections 3.2 and 4 (`main.tex`) report MATLAB R2020b / `hm-toolbox` runtime, memory, and floating-point benchmark tables and plots (Figures 1–6) on the Flexible Aircraft dataset and randomly generated synthetic systems. All underlying mathematical formulas, rank-halving phenomena, error metrics, and Sylvester residuals used in Examples 1–3 are formally verified in Lean (`RealTransform`, `RealHSS`, `InexactHSS`), while machine-specific MATLAB timings and benchmark plots are empirical measurements outside formal proof scope.

## Intended-Domain Non-Vacuity Witnesses

* `Papers.arxiv_2103_07146.siso_fin_two_bitangential_interp_rat` (`Transfer.lean`): concrete `Fin 2` rational transfer interpolation witness with invertible Loewner matrix and exact left/right bitangential matching.
* `Papers.arxiv_2103_07146.conj_partition_fin_four_witness` (`Transfer.lean`): `m = 2` (`N = 4`) `Half&Half` and `Odd&Even` complex-conjugate frequency partition witness.
* `Papers.arxiv_2103_07146.oddEven_real_fin_four_witness` (`RealHSS.lean`): `m = 2` (`N = 4`) `Odd&Even (Real)` witness on $H(s) = [(s + 1)^{-1}]$ over `ℂ` and `ℝ`, jointly verifying unitarity, reality of all 8 transformed matrices, non-diagonality of $\bm{\Lambda}_r$ vs diagonality of $\bm{\Lambda}_r^2$, unique squared Sylvester solvability, exact rank halving ($4$ vs $2$), and transfer invariance.
* `Papers.arxiv_2103_07146.oddEven_real_fin_four_nonsingular_witness` (`RealHSS.lean`): `m = 2` (`N = 4`) `Odd&Even (Real)` witness on the McMillan degree-4 transfer function $H(s) = [\sum_{a=1}^4 (s + a)^{-1}]$, jointly verifying invertibility of $\mathbb{L}$, $\mathbb{S}$, $\mathbb{L}_r$, and $\mathbb{S}_r$, nonzero transfer evaluation at $s = 0$, and non-degenerate real-basis transfer invariance over `ℂ` and `ℝ`.
* `Papers.arxiv_2103_07146.mimo_fin_four_hss_loewner_witness` (`InexactHSS.lean`): MIMO (`p = q = 2`, `N = 4`) witness over `ℂ` with conjugate-paired imaginary frequencies and a genuine $(1, 1)$-HSS generator of off-diagonal cut rank $1$, jointly verifying invertible Loewner matrices, HSS inexact pencil products, rank bounds, linear FLOP complexity, and $(4, 4)$-HSS Loewner inverse closure.

## Formalization Notes

### Conjugate-Transpose vs. Unconjugated-Transpose Repair (Theorem 1, Corollary 1, Proposition 1)

In `main.tex` (`arXiv:2103.07146v1`), line 290 defines $\mathbf{P}^*$ as the complex conjugate transpose. In Theorem 1 (Eqs. (31)–(32), `main.tex:371-430`), Corollary 1 (`main.tex:432-449`), and Proposition 1 (Eqs. (35)–(36), `main.tex:604-640`), the row vectors $\widetilde{\mathbf{r}}_j, \widetilde{\mathbf{w}}_j \in \mathbb{C}^{1 \times N}$ of $\mathbf{R}, \mathbf{W}$ and $\bm{\Lambda}$ in Eq. (32) are written with conjugate transpose `*` rather than unconjugated transpose `ᵀ`. Because $\mathbf{V}\mathbf{R}$ and $\mathbf{L}\mathbf{W}\bm{\Lambda}$ are unconjugated bilinear products, applying `*` conjugates complex entries of $\mathbf{R}$, $\mathbf{W}$, and $\bm{\Lambda}$ and fails over `ℂ` under all standing hypotheses of Section 2.

* **Compiling `ℂ` counterexamples** (standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`, explicitly enforcing `mu = oddEvenLeftFreq ω`, `lam = oddEvenRightFreq ω`, and purely imaginary nodes on `Fin (2 * 1)` with `ω 0 = 1 < ω 1 = 2`, invertible Cauchy matrix, and exact Sylvester equations):
  * `Papers.arxiv_2103_07146.exists_loewner_sylvester_ne_star_diag_sum_complex` (`CauchyHSS.lean`, Eq. (31), with `H(s) = [(s + 1)⁻¹]`, `R = [1, 1]`, `L = [1, 1]ᵀ`)
  * `Papers.arxiv_2103_07146.exists_shiftedLoewner_sylvester_ne_star_diag_sum_complex` (`CauchyHSS.lean`, Eq. (32), with `H(s) = [(s + 1)⁻¹]`, `R = [1, 1]`, `L = [1, 1]ᵀ`)
  * `Papers.arxiv_2103_07146.exists_shiftedLoewner_ne_star_diag_sum_real_data` (`CauchyHSS.lean`, Eq. (32), with purely real tangential blocks `V = L = [1, 1]ᵀ` and `R = W = [1, 1]` arising from constant `H(s) = [1]`)
  * `Papers.arxiv_2103_07146.exists_pencil_mulVec_ne_star_formula_complex` (`CauchyHSS.lean`, Corollary 1, with `H(s) = [(s + 1)⁻¹]`, `R = [1, 1]`, `L = [1, 1]ᵀ`, real frequency shift `x = ω 0 / (2 * π)`, and `y = [1, 1]ᵀ`)
  * `Papers.arxiv_2103_07146.exists_inexact_mulVec_ne_star_formula_complex` (`InexactHSS.lean`, Proposition 1 / Eq. (35), with `H(s) = [(s + 1)⁻¹]`, `R = [1, 1]`, `L = [1, 1]ᵀ`, real frequency shift `x = ω 0 / (2 * π)`, `y = [1, 1]ᵀ`, and exact `(0, 0)`-HSS `G.toMatrix = cauchyDiffMatrix mu lam`)
* **Sharp repaired theorems** (replacing `*` with unconjugated `ᵀ`, i.e., `R.row j`, `W.row j`, and `Matrix.diagonal lam *ᵥ W.row j`, plus self-conjugate recovery lemmas):
  * Theorem 1 (`CauchyHSS.lean`): `Papers.arxiv_2103_07146.loewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix`, `Papers.arxiv_2103_07146.eq_sum_diagonal_cauchyDiffMatrix_of_sylvester_loewner`, `Papers.arxiv_2103_07146.shiftedLoewnerMatrix_eq_sum_diagonal_cauchyDiffMatrix`, `Papers.arxiv_2103_07146.shiftedLoewnerMatrix_eq_sum_diagonal_mul_cauchyDiffMatrix`, `Papers.arxiv_2103_07146.eq_sum_diagonal_cauchyDiffMatrix_of_sylvester_shiftedLoewner`.
  * Corollary 1 (`CauchyHSS.lean`): `Papers.arxiv_2103_07146.shiftedLoewnerMatrix_sub_smul_mulVec`, `Papers.arxiv_2103_07146.sub_smul_mulVec_of_sylvester`.
  * Proposition 1 (`InexactHSS.lean`): `Papers.arxiv_2103_07146.shiftedLoewnerMatrix_sub_smul_mulVec_eq_approx_add_error`, `Papers.arxiv_2103_07146.sub_smul_mulVec_eq_approx_add_error_of_sylvester`, `Papers.arxiv_2103_07146.shiftedLoewnerMatrix_sub_smul_mulVec_eq_hssApprox_add_error`, `Papers.arxiv_2103_07146.sub_smul_mulVec_eq_hssApprox_add_error_of_sylvester`.
  * Self-conjugate recovery (`CauchyHSS.lean`): `Papers.arxiv_2103_07146.loewnerMatrix_eq_sum_diagonal_star_of_selfConj`, `Papers.arxiv_2103_07146.shiftedLoewnerMatrix_eq_sum_diagonal_star_of_selfConj`, `Papers.arxiv_2103_07146.shiftedLoewnerMatrix_sub_smul_mulVec_star_of_selfConj`.

### Display Typographical Harmonizations (`main.tex`, `arXiv:2103.07146v1`)

1. **Block display of $\mathbb{S}$ (Eq. (15), `main.tex:260-262`)**: The defining formula Eq. (9) (`main.tex:223`) and Sylvester identity Eq. (20) (`main.tex:269`) include the factors $\mu_h$ and $\lambda_k$ in $\mathbb{S}_{hk} = \frac{\mu_h \mathbf{v}_h \mathbf{r}_k - \lambda_k \ell_h \mathbf{w}_k}{\mu_h - \lambda_k}$, whereas Eq. (15) repeats the unshifted numerator of $\mathbb{L}$. Formalized from Eq. (9) in `Papers.arxiv_2103_07146.shiftedLoewnerMatrix` and `Papers.arxiv_2103_07146.shiftedLoewnerMatrix_tangentialVal_apply`.
2. **Channel index $q$ vs. $p$ in Theorem 1 (`main.tex:398, 410`)**: Section 2 (`main.tex:212, 245`) and Eqs. (31)–(32) (`main.tex:376, 381`) use $p$ channels for $\mathbf{L}, \mathbf{W}$, whereas `main.tex:398, 410` write $\widetilde{\ell}_q, \widetilde{\mathbf{w}}_q$. Formalized polymorphically with independent index types `κ_q` and `κ_p`.
3. **Omitted exponent `2` in Example 1 (`main.tex:542-543`)**: Eq. (23) (`main.tex:314-324`) establishes that $\bm{\Lambda}_r^2, \bm{M}_r^2$ are diagonal while $\bm{\Lambda}_r, \bm{M}_r$ are block skew-symmetric; Example 1 bullet 3 (`main.tex:542-543`) omits the exponent `2` when recalling the diagonal squared-frequency matrices. Formalized in `oddEvenRealRightSq`, `oddEvenRealLeftSq`, `realConjRe_diagonal_oddEvenRightFreq_sq`, and `realConjRe_diagonal_oddEvenLeftFreq_sq`.

### Explicit HSS Block-Balance and Non-Empty Channel Hypotheses (Proposition 1, Table 2, Remark 7)

In `InexactHSS.lean` (`hssApproxPencilMulVecFlops_le`, `hssApproxStorageCount_le`, `exists_inv_loewnerHSSGen_flops_le`) and `RealHSS.lean` (`realHssApproxPencilMulVecFlops_le`), the asymptotic $\mathcal{O}((\alpha + \beta + 1)N)$ diagonal-block storage condition of Definition 1 (`main.tex:514-517`) and the single-level block-partition scaling of `Matrix.HSSGen` are made explicit as hypotheses: bounded block fiber sizes (`|{i // grp i = s}| ≤ c * (α + β + 1)`, or `|{i // grp i = s}| ≤ c * ((p + q) * (α + β) + 1)` for the `((p + q) * α, (p + q) * β)`-HSS approximation `loewnerHSSGen`), partition-count scaling (`m * (α + β) ≤ C * N`, or `m * ((p + q) * (α + β)) ≤ C * N` for `loewnerHSSGen`), and non-empty I/O channels (`1 ≤ p + q`) for the multiplicative FLOP bounds in Proposition 1 (`main.tex:618`) and Remark 7 (`main.tex:665`).

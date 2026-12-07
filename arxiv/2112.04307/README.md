# Physics-Informed Dynamic Mode Decomposition (piDMD) — Lean 4 Formalization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records concrete mathematical discrepancies encountered in the compiled LaTeX source of
Peter J. Baddoo, Benjamin Herrmann, Beverley J. McKeon, J. Nathan Kutz, and Steven L. Brunton,
*"Physics-informed dynamic mode decomposition (piDMD)"*, `arXiv:2112.04307v1`.
Each item below is a repairable discrepancy for which the formalization commits both a
zero-`sorry`, standard-Lean-axioms counterexample theorem to the literal printed formula and a
complete proof of the sharp amended statement.

### 1. Low-rank circulant mode-reduction formula (Appendix A.2, `Ap:circulantLowRank`)

- **Location**: `sections/appendices.tex:134-137` (`arXiv:2112.04307v1`).
- **Note**: The printed residual reduction formula writes
  $\rho_j = \sqrt{\|\tilde{\mathbf{y}}_j\|_2^2 - \|\tilde{\mathbf{x}}_j - \hat{a}_j \tilde{\mathbf{x}}_j\|_2^2} = \operatorname{Re}[\tilde{\mathbf{y}}_j \tilde{\mathbf{x}}_j^*] / \|\tilde{\mathbf{x}}_j\|_2$.
  First, the inner residual norm prints $\tilde{\mathbf{x}}_j - \hat{a}_j \tilde{\mathbf{x}}_j$
  instead of $\tilde{\mathbf{y}}_j - \hat{a}_j \tilde{\mathbf{x}}_j$. Second, taking
  $\operatorname{Re}[\tilde{\mathbf{y}}_j \tilde{\mathbf{x}}_j^*]$ rather than the modulus
  $|\tilde{\mathbf{y}}_j \tilde{\mathbf{x}}_j^*|$ fails whenever the inner product is non-positive
  or non-real (for instance $\tilde{\mathbf{x}}_j = (1)$ and $\tilde{\mathbf{y}}_j = (i)$, where the
  literal expression evaluates to $0$ even though the true squared residual reduction is $1$).
- **Formalized counterexample**:
  `Papers.arxiv_2112_04307.erratum_circulantLowRank_literal_counterexample`
  (`Papers/arxiv_2112_04307/ShiftInvariant.lean`).
- **Formalization**: Replacing the numerator with the complex modulus,
  $\rho_j = |\tilde{\mathbf{y}}_j \tilde{\mathbf{x}}_j^*| / \|\tilde{\mathbf{x}}_j\|_2$ (with
  $\rho_j = 0$ if $\tilde{\mathbf{x}}_j = 0$), restores the exact reduction identity
  `Papers.arxiv_2112_04307.row_opt_residual_eq_sub_modeReduction_sq` and the best rank-$\le r$
  circulant optimality theorem `Papers.arxiv_2112_04307.isPiDMDMin_circulantLowRankPiDMD`.

### 2. Continuous Fourier integral limits and normalization factor (Appendix A.3, `Ap:nufft`)

- **Location**: `sections/appendices.tex:159`, `176-177`
  (`Eq:fourier`), and `185-190` (`Eq:rep2`) (`arXiv:2112.04307v1`).
- **Note**: Line 159 prints the $L^2$ norm integral limits as $\int_{1}^{1} |f(\xi)|^2 d\xi$
  (which vanishes identically) instead of $\int_{-1}^{1} |f(\xi)|^2 d\xi$. Moreover, `Eq:fourier`
  defines $\hat{f}(k) = \int_{-1}^{1} f(\eta) e^{-i\pi k \eta}\,d\eta$ without the factor $1/2$,
  which is incompatible with the inversion formula `Eq:rep2`
  $f(\xi) = \sum_k \hat{f}(k) e^{i\pi k \xi}$: for $f \equiv 1$, the literal formula gives
  $\hat{f}(0) = 2 \neq 1 = f(0)$ and $|\hat{f}(0)|^2 = 4 \neq 2 = \int_{-1}^1 |f(\xi)|^2\,d\xi$.
- **Formalized counterexample**:
  `Papers.arxiv_2112_04307.erratum_nufft_fourier_normalization_counterexample`
  (`Papers/arxiv_2112_04307/CirculantFourierTLS.lean`).
- **Formalization**: Integrating over $[-1, 1]$ and using the canonical normalized Fourier
  coefficients $\hat{f}(k) = \frac{1}{2} \int_{-1}^{1} f(\eta) e^{-i\pi k \eta}\,d\eta$
  (`fourierCoeffOn_neg_one_one_eq`) on $L^2(\mathbb{R}/2\mathbb{Z})$ yields exact Parseval with
  factor $2$ (`parseval_circleTwoL2`, `parseval_interval_neg_one_one`), wavenumber decoupling
  (`contPiDMD_residual_decouple`), and exact continuous-space optimality
  (`contPiDMD_optMultiplier_minimizes`, `contPiDMD_optMultiplier_minimizes_shiftInvariant`,
  `contPiDMD_optMultiplier_minNorm_pointwise`).

### 3. Scope of Lemma `NoiseLemma` for rank-deficient untruncated symmetric piDMD (Appendix B.2)

- **Location**: `sections/appendices.tex:496-501` (`Eq:symmetricVar`)
  and `514-552` (Lemma `NoiseLemma`) (`arXiv:2112.04307v1`).
- **Note**: `Eq:symmetricVar` and the proof of Lemma `NoiseLemma` sum exclusively over the
  $r = \operatorname{rank}(\mathbf{X})$ positive singular values, which corresponds to the
  rank-$r$ truncated symmetric piDMD estimator $\mathbf{A}^s_r = \mathbf{U}_r \mathbf{L}_r \mathbf{U}_r^T$
  (or the full symmetric piDMD estimator when $\operatorname{rank}(\mathbf{X}) = n$). If
  $\operatorname{rank}(\mathbf{X}) < n$ and the full untruncated minimum-norm symmetric piDMD
  estimator $\mathbf{A}^s = \mathbf{U} \mathbf{L} \mathbf{U}^T$ of `Eq:sym1` is used without
  truncating the left nullspace of $\mathbf{X}$, cross terms between the active singular space and
  the nullspace add a strictly nonnegative contribution to $\operatorname{Var}(A^s_{i,j})$ that can
  exceed $\operatorname{Var}(A^e_{i,j})$. For example, with $n = m = 2$,
  $\mathbf{X} = \operatorname{diag}(1, 0)$, and i.i.d. $\mathcal{N}(0, 1)$ noise $\mathbf{E}$,
  $\operatorname{Var}(A^e_{0,1}) = 0$ while $\operatorname{Var}(A^s_{0,1}) = 1$.
- **Formalized counterexample**:
  `Papers.arxiv_2112_04307.counterexample_untruncated_hermitianPiDMD_variance_gt_exactDMD`
  (`Papers/arxiv_2112_04307/NoiseLemma.lean`).
- **Formalization**: Lemma `NoiseLemma` holds verbatim for the rank-$r$ truncated symmetric piDMD
  estimator (`Papers.arxiv_2112_04307.variance_truncatedHermitianPiDMD_le_exactDMD`) and for full
  untruncated symmetric piDMD whenever $\mathbf{X}$ has full row rank
  (`Papers.arxiv_2112_04307.variance_hermitianPiDMD_le_exactDMD_of_fullRowRank`), while the
  exact untruncated variance decomposes as `Eq:symmetricVar` plus the explicit nullspace cross term
  (`Papers.arxiv_2112_04307.variance_hermitianPiDMD_eq_truncated_add_nullspace`).

### 4. Printed block entries in the symmetric tridiagonal normal system (Appendix C.3, `Ap:localSym`)

- **Location**: `sections/appendices.tex:703-724` (`Eq:symtrisys`)
  (`arXiv:2112.04307v1`).
- **Note**: In the displayed block matrix $\mathbf{T} = \begin{bmatrix}\mathbf{T}_1 & \mathbf{T}_2 \\ \mathbf{T}_2^* & \mathbf{T}_3\end{bmatrix}$:
  1. Line 707 prints the $(3, 2)$ entry of $\mathbf{T}_2$ as $\tilde{\mathbf{x}}_4^* \tilde{\mathbf{x}}_3$
     instead of $\tilde{\mathbf{x}}_3^* \tilde{\mathbf{x}}_2$.
  2. Lines 721–722 print the $(n-2, n-1)$ and $(n-1, n-2)$ off-diagonal entries of $\mathbf{T}_3$ as
     $\tilde{\mathbf{x}}_n^* \tilde{\mathbf{x}}_{n-1}$ instead of
     $\tilde{\mathbf{x}}_n^* \tilde{\mathbf{x}}_{n-2}$, and print the bottom-right diagonal entry
     $(n-1, n-1)$ of $\mathbf{T}_3$ as $\tilde{\mathbf{x}}_n^* \tilde{\mathbf{x}}_{n-1}$ instead of
     $\tilde{\mathbf{x}}_n^* \tilde{\mathbf{x}}_n + \tilde{\mathbf{x}}_{n-1}^* \tilde{\mathbf{x}}_{n-1}$.
  For $n = 4$ and a concrete real matrix $\mathbf{X}$, the printed matrix fails positive
  semidefiniteness and violates $\mathbf{T} \mathbf{c} = \mathbf{d}$ at the exact minimizer.
- **Formalized counterexample**:
  `Papers.arxiv_2112_04307.erratum_symTridiag_printed_blocks_counterexample`
  (`Papers/arxiv_2112_04307/LocalSymTridiag.lean`).
- **Formalization**: With the corrected blocks `symTridiagBlock₂` and `symTridiagBlock₃`, the Gram
  matrix `symTridiagGram X` is symmetric and positive semidefinite (`symTridiagGram_posSemidef`),
  and `symTridiag a b` minimizes the symmetric tridiagonal piDMD objective if and only if
  `symTridiagGram X *ᵥ Sum.elim a b = symTridiagRHS X Y` (`isPiDMDMin_symTridiag_iff`,
  `isPiDMDMin_symTridiagPiDMD`).

### 5. Unsquared norms and missing weights in weaker spatial locality (Appendix C.5, `Ap:localGen`)

- **Location**: `sections/appendices.tex:821-824` (`Eq:localWeak`) and
  `839-846` (`Eq:weakSol`) (`arXiv:2112.04307v1`).
- **Note**: `Eq:localWeak` omits the squares on both Frobenius norms, printing
  $\|\mathbf{Y} - \mathbf{A}\mathbf{X}\|_F + \lambda \|\mathbf{H} \odot \mathbf{A}\|_F$ instead of
  $\|\mathbf{Y} - \mathbf{A}\mathbf{X}\|_F^2 + \lambda \|\mathbf{H} \odot \mathbf{A}\|_F^2$.
  Furthermore, `Eq:weakSol` prints
  $\tilde{\mathbf{A}}_i = \tilde{\mathbf{y}}_i \mathbf{X}^* (\mathbf{X}\mathbf{X}^* + \operatorname{diag}(\tilde{\mathbf{h}}_i))^{-1}$,
  omitting both the regularization weight $\lambda$ and the entrywise squares $|H_{i,j}|^2$. On
  $1 \times 1$ real data $X = 1, Y = 1, H = 2, \lambda = 3$, the printed formula $1/3$ fails to
  minimize both the literal unsquared objective and the squared Tikhonov objective.
- **Formalized counterexample**:
  `Papers.arxiv_2112_04307.erratum_weakLocal_counterexample`
  (`Papers/arxiv_2112_04307/Local.lean`).
- **Formalization**: For the squared objective `weakLocalCost X Y H lam A` ($\lambda \ge 0$),
  optimality holds if and only if every row satisfies the normal equation
  `A i ᵥ* weakLocalGram X H lam i = (Y * Xᴴ) i` with
  `weakLocalGram X H lam i = X * Xᴴ + lam • diagonal (fun j ↦ ‖H i j‖ ^ 2)`
  (`isMin_weakLocalCost_iff`, `existsUnique_isMin_weakLocalCost`,
  `weakLocalPiDMD_isMin_unique_of_ne_zero`).

### 6. Upper-triangular pseudoinverse updates and diagonal eigenvalue formula (Appendix D.2, `Ap:triangularStable`)

- **Location**: `sections/appendices.tex:987-1014` (`Eq:utCase1`,
  `Eq:utCase2`) and `1019-1023` (`arXiv:2112.04307v1`).
- **Note**:
  1. In `Eq:utCase1` (line 992), the $(1, 2)$ block is printed with a positive sign and conjugate
     transpose as $+\mathbf{R}_{i,i:n}^* \mathbf{R}_{i+1}^\dagger / R_{i,i}$ instead of
     $-\mathbf{R}_{i,i+1:n} \mathbf{R}_{i+1}^\dagger / R_{i,i}$.
  2. Even after correcting the sign and removing the conjugate transpose, both `Eq:utCase1` and the
     diagonal eigenvalue claim $A_{i,i} = (\mathbf{Y}\mathbf{Q}^*)_{i,i} / R_{i,i}$ (lines
     1020–1021) require the row-space compatibility condition
     $\mathbf{r}_{\mathrm{row}} (I - \mathbf{R}_{i+1}^\dagger \mathbf{R}_{i+1}) = 0$ (which holds
     automatically when $\mathbf{R}_{i+1}$ is invertible, but fails when $\mathbf{R}_{i+1}$ is
     singular, e.g. $\mathbf{R} = \begin{bmatrix} 1 & 1 \\ 0 & 0 \end{bmatrix}$).
  3. Similarly, `Eq:utCase2` (lines 1001–1014) requires the same row-space condition
     $\mathbf{r}_{\mathrm{row}} (I - \mathbf{R}_{i+1}^\dagger \mathbf{R}_{i+1}) = 0$; when $r = 0$
     and $\mathbf{r}_{\mathrm{row}}$ is not in the row space of $\mathbf{R}_{i+1}$ (e.g.
     $\mathbf{R} = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$), the printed formula yields $0$
     rather than $\mathbf{R}^\dagger = \begin{bmatrix} 0 & 0 \\ 1 & 0 \end{bmatrix}$.
- **Formalized counterexamples**:
  - `Papers.arxiv_2112_04307.counterexample_utCase1_sign_typo`
  - `Papers.arxiv_2112_04307.counterexample_utCase1_conj_typo`
  - `Papers.arxiv_2112_04307.counterexample_utCase1_singular_subblock`
  - `Papers.arxiv_2112_04307.counterexample_ut_diag_formula_singular`
  - `Papers.arxiv_2112_04307.counterexample_utCase2_outside_rowspace`
  (all in `Papers/arxiv_2112_04307/Causal.lean`).
- **Adjusted formulations**:
  - Necessary and sufficient condition for the sign-corrected `Eq:utCase1` formula:
    `Papers.arxiv_2112_04307.pinv_fromBlocks_upperTriangular_eq_iff` (and invertible corollary
    `pinv_fromBlocks_upperTriangular_of_isUnit`).
  - Repaired `Eq:utCase2` under `r = 0` and row-space compatibility:
    `Papers.arxiv_2112_04307.pinv_fromBlocks_upperTriangular_of_zero` (with the completely
    unconditional Greville/Meyer rank-1 row updates proved in `pinv_fromRows_of_proj_ne_zero` and
    `pinv_fromRows_of_proj_eq_zero`).
  - Repaired diagonal eigenvalue formula when $\mathbf{R}$ is nonsingular:
    `Papers.arxiv_2112_04307.upperTriangularPiDMD_rq_diag_of_isUnit` and
    `Papers.arxiv_2112_04307.charpoly_upperTriangularPiDMD_rq_of_isUnit`.

### Minor Typographical Notes (Handled Directly in Formalization)

- `sections/appendices.tex:578-582` (`Ap:localVar`): the row vector
  entries of row $i$ are printed with transposed indices $A_{i-l(i), i}, \dots, A_{i+u(i), i}$
  instead of $A_{i, i-l(i)}, \dots, A_{i, i+u(i)}$; formalized directly with row index $i$ in
  `Papers.arxiv_2112_04307.varLocalPiDMD`.
- `sections/appendices.tex:878` (`Ap:triangularUpdate`): the prose
  introducing `Eq:update1` omits the word "not" ("if $\hat{\mathbf{x}}$ does [not] vanish");
  `Eq:update1` applies when $\hat{\mathbf{x}} \neq 0$ (`pinv_fromRows_of_proj_ne_zero`) and
  `Eq:update2` applies when $\hat{\mathbf{x}} = 0$ (`pinv_fromRows_of_proj_eq_zero`).

## Source & Attribution

- **Title**: *Physics-informed dynamic mode decomposition (piDMD)*
- **Author(s)**: Peter J. Baddoo, Benjamin Herrmann, Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton
- **Copyright**: Copyright © 2021 Peter J. Baddoo, Benjamin Herrmann, Beverley J. McKeon, J. Nathan Kutz, Steven L. Brunton (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.04307 (`arXiv:2112.04307v1`); arXiv math.DS (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the mathematical framework, optimization theorems, matrix-manifold
solutions, statistical noise-sensitivity analysis, and appendix derivations of Baddoo, Herrmann,
McKeon, Kutz, and Brunton (`arXiv:2112.04307v1`). Every formal declaration lives in
`namespace Papers.arxiv_2112_04307` and is exported through `Papers/arxiv_2112_04307.lean`.

- **Axioms**: Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`) with zero external axiomatic pillars.
- **Formalization notes**: Six minor repairable discrepancies were identified in the compiled appendices of
  `arXiv:2112.04307v1` (low-rank circulant reduction formula, continuous Fourier normalization,
  scope of Lemma `NoiseLemma` for untruncated rank-deficient symmetric piDMD, printed block entries
  in symmetric tridiagonal normal equations, unsquared norms / missing weights in weaker spatial
  locality, and upper-triangular pseudoinverse update edge cases). For each discrepancy, the
  formalization proves both a concrete counterexample to the literal printed formula and the sharp
  amended theorem; full details are recorded in `## Formalization Notes`.
- **Empirical & computational content**: Numerical PDE simulations, benchmark plots, and MATLAB/CVX
  implementation remarks in Sections 4–5 are descriptive/empirical and are not formalized as
  theorems; all mathematical definitions, optimization characterizations, spectral properties,
  normal-equation reductions, and Lemma `NoiseLemma` are formalized in full.

## Module Structure

| Module | Paper Coverage | Key Formalized Results |
| --- | --- | --- |
| `Papers/arxiv_2112_04307/Defs.lean` | §2.1, §3, §5.1 | `IsPiDMDMin`, `IsMinNormPiDMDMin`, `IsNearestMatrixMin`, `isNearestMatrixMin_iff_isPiDMDMin_one`, `exactDMD`, `existsUnique_isMinNormPiDMDMin_univ`, `exactDMD_eq_svd`, `rowMinNormSol` |
| `Papers/arxiv_2112_04307/Orthogonal.lean` | §2.2, §4.2 | Energy preservation (`norm_mulVec_eq_iff_mem_unitaryGroup`), unitary & real orthogonal Procrustes (`isPiDMDMin_unitaryGroup_of_svd`, `existsUnique_isPiDMDMin_orthogonalGroup_iff_det_ne_zero`), unitary TLS equivalence (`isUnitaryTLSMin_iff_isPiDMDMin`), unit-circle spectrum (`norm_eigenvalue_eq_one_of_mem_unitaryGroup`) |
| `Papers/arxiv_2112_04307/ShiftInvariant.lean` | §4.1, App. A.1–A.2 | Continuous shift invariance (`shiftInvariant_exp_eigenfunction`), circulant DFT diagonalization (`mem_range_circulant_iff_fourier_diagonal`), circulant piDMD (`isMinNormPiDMDMin_circulantPiDMD`), Hermitian/skew/unitary circulant piDMD, rank-`r` circulant piDMD (`isPiDMDMin_circulantLowRankPiDMD`), Note 1 (`erratum_circulantLowRank_literal_counterexample`) |
| `Papers/arxiv_2112_04307/CirculantFourierTLS.lean` | App. A.3–A.4 | Note 2 (`erratum_nufft_fourier_normalization_counterexample`), continuous `L²(ℝ/2ℤ)` Parseval & wavenumber decoupling (`parseval_circleTwoL2`, `parseval_interval_neg_one_one`, `contPiDMD_residual_decouple`, `contPiDMD_optMultiplier_minimizes_shiftInvariant`), circulant TLS decoupling (`circulant_tls_min_cost`), DFT noise-covariance invariance (`dft_circulantTLS_noise_invariance`, `dft_real_whiteNoise_re_im_split`, `unitary_circular_whiteNoise_invariance`) |
| `Papers/arxiv_2112_04307/ToeplitzHankel.lean` | App. A.5 | Circulant embedding of Toeplitz (`isToeplitz_iff_exists_circulant`, `isToeplitz_iff_exists_fourier`), Hadamard Gram matrix PSD & normal equations (`posSemidef_toeplitzGram`, `toeplitzEval_isMin_iff_normalEq`, `isPiDMDMin_toeplitzPiDMDSol`), Hankel exchange reduction (`isPiDMDMin_hankel_iff_toeplitz`, `isPiDMDMin_hankelPiDMDSol`) |
| `Papers/arxiv_2112_04307/SelfAdjoint.lean` | §4.3, App. B.1 | Hermitian/symmetric (`isMinNormPiDMDMin_hermitianPiDMD`, `existsUnique_isMinNormPiDMDMin_isHermitian`) and skew-Hermitian/skew-symmetric (`isMinNormPiDMDMin_skewHermitianPiDMD`) piDMD, rank-`r` truncated Hermitian spectral theorem (`spectral_theorem_truncatedHermitianPiDMD`) |
| `Papers/arxiv_2112_04307/NoiseLemma.lean` | §4.3, App. B.2 | Unbiasedness, exact variances (`variance_exactDMD_noise`, `variance_truncatedHermitianPiDMD_noise`), Sedrakyan's inequality (`sedrakyan_two`), Lemma `NoiseLemma` (`variance_truncatedHermitianPiDMD_le_exactDMD`, `variance_hermitianPiDMD_le_exactDMD_of_fullRowRank`), full-SVD decomposition (`variance_hermitianPiDMD_eq_truncated_add_nullspace`), Note 3 (`counterexample_untruncated_hermitianPiDMD_variance_gt_exactDMD`), i.i.d. Gaussian witness (`isUncorrelatedNoise_iidGaussian`) |
| `Papers/arxiv_2112_04307/Local.lean` | §4.4, App. C.1–C.2, C.4–C.5 | Masked-sparsity piDMD (`isMinNormPiDMDMin_sparsePiDMDSol`), tridiagonal (`isMinNormPiDMDMin_tridiagonalPiDMD`), variable local support (`isMinNormPiDMDMin_varLocalPiDMD`), periodic tridiagonal (`isMinNormPiDMDMin_periodicTridiagPiDMD`), local unbiasedness & row-decoupled TLS (`integral_sparsePiDMDSol_add_noise`, `sparse_mul_add_eq_iff`, `localTLS_row_lower_bound`, `exists_localTLS_row_attains`), weaker spatial locality Tikhonov (`isMin_weakLocalCost_iff`, `weakLocalPiDMD_isMin_unique_of_ne_zero`), Note 5 (`erratum_weakLocal_counterexample`) |
| `Papers/arxiv_2112_04307/LocalSymTridiag.lean` | App. C.3–C.4 | Symmetric tridiagonal parameterization (`isSymm_and_isTridiagonal_iff_exists_symTridiag`), block-tridiagonal PSD Gram matrix & normal equations (`symTridiagGram_posSemidef`, `isPiDMDMin_symTridiag_iff`, `isPiDMDMin_symTridiagPiDMD`), symmetric-tridiagonal unbiasedness (`integral_symTridiagPiDMD_add_noise`), Note 4 (`erratum_symTridiag_printed_blocks_counterexample`) |
| `Papers/arxiv_2112_04307/Causal.lean` | §4.5, App. D.1–D.2 | Upper-triangular piDMD (`isMinNormPiDMDMin_upperTriangularPiDMD`), Greville/Meyer rank-1 row updates (`pinv_fromRows_of_proj_ne_zero`, `pinv_fromRows_of_proj_eq_zero`), RQ reduction (`isMinNormPiDMDMin_rq_iff`, `upperTriangularPiDMD_rq_apply_of_le`), Note 6 counterexamples (`counterexample_utCase1_*`, `counterexample_ut_diag_formula_singular`, `counterexample_utCase2_outside_rowspace`) and adjusted formulations (`pinv_fromBlocks_upperTriangular_eq_iff`, `pinv_fromBlocks_upperTriangular_of_zero`, `upperTriangularPiDMD_rq_diag_of_isUnit`) |
| `Papers/arxiv_2112_04307.lean` | Umbrella | Publicly re-exports all ten modules above |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2112_04307
lake exe axioms --module Papers.arxiv_2112_04307
```

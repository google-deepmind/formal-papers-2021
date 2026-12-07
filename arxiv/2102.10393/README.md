# Tensor Nuclear Norm and Total Variation Regularization for Image and Video Completion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in A. H. Bentbib, A. El Hachimi, K. Jbilou, and
A. Ratnani, *"On the tensor nuclear norm and the total variation regularization for image and
video completion"* (`arXiv:2102.10393v1`, `2021-02-20`, `math.NA`), located in
`Tensor-completion.tex`.

## Source & Attribution

- **Title**: *On the tensor nuclear norm and the total variation regularization for image and video completion*
- **Author(s)**: A. H. Bentbib, A. El Hachimi, K. Jbilou, A. Ratnani
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2102.10393 (`arXiv:2102.10393v1`); arXiv math.NA (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Coverage

All mathematical definitions, lemmas, propositions, theorems, and algorithmic optimality
derivations in Sections 1–4 of `Tensor-completion.tex` are
formalized inside `namespace Papers.arxiv_2102_10393` and exported via
`Papers/arxiv_2102_10393.lean`:

- Third-order tensor DFT, circulant diagonalization, and block-circulant diagonalization
  (Section 1 & Section 2.1, Lemma 1).
- Tensor t-product, Fourier-domain product algorithm, tensor transpose/conjugate transpose,
  orthogonal tensors, T-SVD, tubal rank with T-SVD invariance, and average rank
  (Sections 2.2–2.3, Definitions 1, 3, and 4, Algorithms 1–2, Theorem 2).
- Tensor spectral and nuclear norms, Hölder trace duality, Fourier-domain and first-slice T-SVD
  formulas, convex envelope of average rank, and T-SVT proximal characterization
  (Sections 2.4–2.5, Definitions 5, 6, and 8, Algorithm 3, Theorems 7 and 9).
- First-order (`TV₁`) and second-order (`TV₂`) directional tensor difference operators, 2D
  shrinkage proximal minimizers, and exact circulant Sylvester DFT solvers for the `A`-subproblems
  (Section 3, Algorithms 4–5, Eq. (34), Eq. (45)).
- Solvability of the TNN-TV$_1$ problem (`Tensor-completion.tex:745`), equivalence between
  unaugmented and augmented Lagrangian saddle points, saddle-point optimality characterization
  (Section 4, Theorem 10), and global ADMM convergence for Algorithm 4 (Section 4, Theorem 11),
  accompanied by a concrete nonzero `2 × 2 × 2` intended-domain witness.
- As noted at `Tensor-completion.tex:744`, Section 4 states theoretical convergence only for
  Algorithm 4 (TNN-TV$_1$), while for TNN-TV$_2$ (Algorithm 5) the formalization covers the
  augmented Lagrangian Eq. (40), 2D shrinkage Eq. (47), and exact DFT circulant Sylvester
  solver Eq. (45); Section 5 (`Numerical experiments`) reports empirical image and video
  restoration experiments.

## Formalization Notes

Four source discrepancies in `Tensor-completion.tex`
(`arXiv:2102.10393v1`) were identified during formalization, verified with concrete counterexamples
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and proved in repaired
form:

1. **Omitted `1 / 2` scaling factor in Theorem 9 (`Tensor-completion.tex:399–404`, `arXiv:2102.10393v1`)**:
   Theorem 9 states `D_τ(A) = argmin_X (τ ‖X‖_* + ‖A - X‖_F^2)` for all `τ > 0`, omitting the
   standard `1 / 2` factor on the squared Frobenius fidelity term (which is used in Eq. (35)
   in Section 3). Without the `1 / 2` factor, the optimality condition corresponds to thresholding
   at `τ / 2` rather than `τ`.
   - **Counterexample**: `Papers.arxiv_2102_10393.tsvt_unscaled_counterexample` (`TSVT.lean`)
     exhibits a `1 × 1 × 1` tensor `A` with entry `2` and `τ = 1`, where `X` with entry `3 / 2`
     strictly improves on `tsvt 1 A` (`7 / 4 < 2`).
   - **Repaired theorem**: `Papers.arxiv_2102_10393.tsvt_proximal_unique_min` (`TSVT.lean`) proves
     that for all `τ > 0` and `A : Tensor3 n₁ n₂ n₃ ℝ`, `tsvt τ A` is the unique global minimizer
     of `X ↦ τ * tensorNuclearNorm X + (1 / 2) * tensorFrobNorm (A - X) ^ 2`.

2. **Unstarred eigenvalue squares `Λ₁²`, `Λ₂²` before Eq. (34) (`Tensor-completion.tex:552`, `arXiv:2102.10393v1`)**:
   Given circulant diagonalizations `C_{n_1}^2 = F_{n_1}^* Λ_1 F_{n_1}` and
   `C_{n_2}^1 = F_{n_2}^* Λ_2 F_{n_2}`, line 552 writes
   `(C_{n_1}^2)^T C_{n_1}^2 = F_{n_1}^* Λ_1^2 F_{n_1}` and
   `(C_{n_2}^1)^T C_{n_2}^1 = F_{n_2}^* Λ_2^2 F_{n_2}`. Because the first-order periodic
   difference matrices `C_{n_1}^2` and `C_{n_2}^1` are non-symmetric real circulant matrices with
   non-real DFT eigenvalues, `(C_{n_1}^2)^T C_{n_1}^2 = F_{n_1}^* Λ_1^* Λ_1 F_{n_1} =
   F_{n_1}^* |Λ_1|^2 F_{n_1}` rather than `F_{n_1}^* Λ_1^2 F_{n_1}`.
   - **Counterexample**: `Papers.arxiv_2102_10393.diffMat1Left_sq_eigenvalue_counterexample`
     (`TotalVariation.lean`) proves for `n₁ = 3` that
     `F_3 * ((C_3^2)^T C_3^2) * F_3^{-1} ≠ diag(λ_i^2)`.
   - **Repaired theorems**: `Papers.arxiv_2102_10393.dft_circulant_transpose_mul_self` and
     `Papers.arxiv_2102_10393.solveASubproblem1_spec` (`TotalVariation.lean`) use the Hermitian
     modulus squared `‖λ_i‖^2` and establish existence and uniqueness of the closed-form 2D-DFT
     Sylvester solver for all `β₁ > 0` and `β₂ ≥ 0`.

3. **Observation-subspace restriction in Theorem 10 (`Tensor-completion.tex:746–754`, Eq. (48), `arXiv:2102.10393v1`)**:
   Line 746 defines the ambient space `𝔼 = ℝ^{n₁ × n₂ × n₃} × ...` without restricting `A` to the
   observation affine subspace `{A | P_Ω(A) = P_Ω(M)}` from Eq. (26), and Theorem 10
   (Eq. (48)) quantifies over all `(A, Z, W, Q, B) ∈ 𝔼`. Without this restriction, the
   saddle-point equivalence fails because evaluating the primal inequality at `(0, 0, 0, 0)` drives
   the Lagrangian below any nonzero feasible optimum.
   - **Counterexample**: `Papers.arxiv_2102_10393.unconstrained_saddlePoint_counterexample`
     (`SaddlePoint.lean`) exhibits `1 × 1 × 1` tensors with `Ω = Set.univ`, `M = 1`, `λ = 1`, where
     `A* = 1` uniquely solves Eq. (24) yet no unconstrained saddle point of `lagrangian1`
     exists.
   - **Repaired theorem**: `Papers.arxiv_2102_10393.tnnTv1_optimal_iff_exists_saddlePoint`
     (`SaddlePoint.lean`) restricts `A` in `IsTnnTv1SaddlePoint` to
     `{A | sampleProj Ω A = sampleProj Ω M}` and establishes the full equivalence.

4. **Constrained `A`-update repair in Algorithm 4 (TNN-TV$_1$) / Theorem 11 (`Tensor-completion.tex:524–559, 606–619, 756–841`, `arXiv:2102.10393v1`)**:
   Literal Algorithm 4 (TNN-TV$_1$) updates `A^k` via the unconstrained Sylvester solver
   Eq. (34) (`solveASubproblem1`) without enforcing `P_Ω(A^k) = P_Ω(M)`, so the iterates
   need not remain feasible or converge to the constrained optimum in Theorem 11. In addition, the
   proof sketch at `Tensor-completion.tex:778–818` tracks only the dual terms
   `β₂ ‖Q^k - Q*‖_F^2 + β₁ ‖B^k - B*‖_F^2` and omits the primal ADMM Lyapunov terms
   `β₁² β₂ ‖Z^k - Z*‖_F^2 + β₁ β₂² ‖W^k - W*‖_F^2`.
   - **Counterexample**: `Papers.arxiv_2102_10393.alg6_unconstrained_A_update_counterexample`
     (`Convergence.lean`) shows on `1 × 1 × 1` with `Ω = Set.univ`, `M = 1`, `λ = β₁ = β₂ = 1`
     that `(M, M, 0, 0, M, 0, 0)` is a saddle point with objective `1`, yet unconstrained
     Eq. (34) maps it to `0 ≠ M` and the all-zero trajectory satisfies literal Algorithm 4
     with constant objective `0 ≠ 1`.
   - **Repaired theorem**: `Papers.arxiv_2102_10393.tnnTv1_admm_convergence` (`Convergence.lean`)
     enforces the constrained `A`-subproblem `sampleProj Ω (A k) = sampleProj Ω M` in
     `IsTnnTv1AdmmTraj` and proves all convergence conclusions of Theorem 11 using the full ADMM
     Lyapunov energy.

## Section-to-Module Mapping

| Source Location (`Tensor-completion.tex`) | Mathematical Content | Lean Module & Key Declarations |
| :--- | :--- | :--- |
| Section 1 (sampling projection `P_Ω`) | Third-order tensors, Frobenius norm/inner product, sampling projection `P_Ω` | `Basic.lean`: `Tensor3`, `tensorInner`, `tensorFrobNorm`, `sampleProj` |
| Section 2.1 (Eq. (4), Lemma 1, Eq. (5)–(9)) | Unnormalized DFT `F_n`, circulant diagonalization, conjugate symmetry, tube DFT Parseval identities, `bcirc` diagonalization | `Basic.lean`: `unnormDftMatrix`, `dft_real_conj_symm`, `exists_real_circulant_of_conj_symm`, `tensorDFT`, `tensorDFT_inner`, `bdiag`, `bcirc`, `bcirc_dft_diagonalize`, `bcirc_unitary_dft_diagonalize` |
| Section 2.2 (Definition 1, Eq. (10), Algorithm 1) | `unfold`/`fold`, t-product `A * B`, associativity, Fourier-domain decoupling, conjugate transpose, identity & orthogonal tensors | `TProduct.lean`: `unfoldTensor`, `foldTensor`, `tprod`, `tprod_assoc`, `alg1_half_spectrum`, `tensorTranspose`, `tensorEye`, `IsOrthogonalTensor` |
| Section 2.3 (Theorem 2, Algorithm 2, Definitions 3–4, Eq. (11)–(12)) | Tensor SVD (T-SVD), tubal rank with T-SVD invariance, average rank, `averageRank ≤ tubalRank` | `TProduct.lean`: `exists_tsvd`, `tubalRank`, `tubalRank_eq_card_nonzero_tubes`, `averageRank`, `averageRank_le_tubalRank` |
| Section 2.4 (Definitions 5–6, Eq. (15)–(19), Theorem 7) | Tensor spectral and nuclear norms, Hölder trace duality, Fourier & first-slice T-SVD formulas, convex envelope of average rank | `NuclearNorm.lean`: `tensorSpectralNorm`, `tensorNuclearNorm`, `tensorNuclearNorm_eq_sSup_inner`, `tensorNuclearNorm_eq_bdiag_dft`, `tensorNuclearNorm_eq_sum_tsvd_first_slice`; `ConvexEnvelope.lean`: `tensorNuclearNorm_convexEnvelope` |
| Section 2.5 (Definition 8, Eq. (20)–(21), Algorithm 3, Theorem 9) | Tensor singular value thresholding (`tsvt`), T-SVD choice invariance, unique proximal optimality (repaired `1 / 2`-scaled objective), unscaled counterexample | `TSVT.lean`: `tsvt`, `tsvt_eq_of_tsvd`, `tsvt_proximal_unique_min`, `tsvt_unscaled_counterexample` |
| Section 3 (Eq. (24), Eq. (31), Eq. (34), Eq. (36), Eq. (37), Eq. (45), Eq. (47)) | First- and second-order tensor difference operators, 2D shrinkage proximal minimizers, normal equations, exact DFT circulant Sylvester solvers, `Λ₁²` counterexample | `TotalVariation.lean`: `tensorD1_1`, `tensorD1_2`, `tensorD2_1`, `tensorD2_2`, `tv1`, `tv2`, `wShrinkUpdate`, `wShrinkUpdate_unique_min`, `solveASubproblem1_spec`, `solveASubproblem2_spec`, `diffMat1Left_sq_eigenvalue_counterexample` |
| Section 3 & Section 4 (Eq. (27), Eq. (40), Eq. (48), Theorem 10, `Tensor-completion.tex:745–754`) | Lagrangians & augmented Lagrangians, equivalence of unaugmented/augmented saddle points, bridge to `ADMM.IsAdmmSaddlePoint`, existence of minimizers & saddle points, saddle-point optimality equivalence (Theorem 10), unconstrained counterexample | `SaddlePoint.lean`: `lagrangian1`, `augLagrangian1`, `augLagrangian2`, `IsTnnTv1SaddlePoint`, `isTnnTv1SaddlePoint_iff_augLagrangian1`, `tnnTv1_optimal_iff_exists_saddlePoint`, `exists_tnnTv1_optimal`, `exists_tnnTv1_saddlePoint`, `unconstrained_saddlePoint_counterexample` |
| Section 3 & Section 4 (Algorithms 4–5, Theorem 11, `Tensor-completion.tex:756–841`) | Global ADMM convergence (Theorem 11), nonzero `2 × 2 × 2` intended-domain witness, unconstrained `A`-update counterexample | `Convergence.lean`: `IsTnnTv1AdmmTraj`, `tnnTv1_admm_convergence`, `tnnTv1_nontrivial_domain_witness`, `alg6_unconstrained_A_update_counterexample` |

# On Koopman Mode Decomposition and Tensor Component Analysis (`arXiv:2101.00555`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of William T. Redman's paper *On Koopman Mode Decomposition and Tensor Component Analysis* (`arXiv:2101.00555`, DOI [`10.1063/5.0046325`](https://doi.org/10.1063/5.0046325)), proving every formalizable theorem, equation, and synthetic-system construction from `CHAOS_revision_1.tex` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound` — no custom axioms or megatheorems).

## Formalization Notes

All line numbers and equation labels below refer to the compiled source of William T. Redman, *On Koopman Mode Decomposition and Tensor Component Analysis* (`arXiv:2101.00555`, DOI `10.1063/5.0046325`), at `CHAOS_revision_1.tex`. Each discrepancy listed below has a compiling Lean 4 counterexample satisfying all standing and local assumptions of the paper alongside a proved adjusted formulation. All paper-specific declarations live in `namespace Papers.arxiv_2101_00555`.

### 1. Matrix Rank vs. Kruskal Rank in Kruskal Uniqueness and Lemma 3

- **Source location**: `CHAOS_revision_1.tex`, Eq. (15) (`line 219`) and Lemma 3 (`line 253`).
- **Note**: Both statements formulate Kruskal's 1977 uniqueness condition using ordinary matrix rank:
  $$\mathrm{rank}(\mathbf{A}) + \mathrm{rank}(\mathbf{B}) + \mathrm{rank}(\mathbf{C}) \ge 2 R^*(\pmb{\mathscr{Y}}) + 2, \qquad \mathrm{rank}(\bm{\Phi}) + \mathrm{rank}(\mathbf{V}) + \mathrm{rank}(\mathbf{S}) \ge 2R + 2.$$
  Kruskal's theorem actually requires the *Kruskal rank* ($k$-rank, the largest $k$ such that every $k$ columns are linearly independent), which can be strictly smaller than ordinary matrix rank when two columns are collinear.
- **Counterexamples**:
  - `Papers.arxiv_2101_00555.kruskal_errata_counterexample` (`Papers/arxiv_2101_00555/Errata.lean`): constructs a sequential linear dynamical system on $\mathbb{R}^3$ (`kruskalErrOp = diagonal ![1, 2, 3]`) with $q = 2$ trajectories (`z₀ 0 = ![1, 1, 0]`, `z₀ 1 = ![0, 0, 1]`, $m = 3$ steps, $R = 3$) satisfying every Section II.A and Section IV hypothesis—linear consistency (both slicewise and stacked), `exactDMD` recovery of `kruskalErrOp`, full eigenbasis, `reducedDMD` rank $3$, tensor CP rank `cpRank = 3`, and $\mathrm{rank}(\bm{\Phi}) + \mathrm{rank}(\mathbf{V}) + \mathrm{rank}(\mathbf{S}) = 2 + 3 + 3 = 8 \ge 2 \cdot 3 + 2$. Because the first two columns of $\bm{\Phi}$ are identical, $\bm{\Phi}.\mathrm{kRank} = 1$ (Kruskal-rank sum $7 < 8$), and the distinct factorization `(kruskalErrAltA, kruskalErrAltB, kruskalErrPhi)` reconstructs the exact same tensor `stackFrontalSlices kruskalErrY` (`kruskalErrAlt_not_perm_scale`, `kruskalErr_not_isUniqueTensorRankDecomp`).
  - `Papers.arxiv_2101_00555.exists_dmd_tca_not_unique_of_rank_bound` and `Papers.arxiv_2101_00555.exists_tca_not_unique_of_rank_bound` (`Papers/arxiv_2101_00555/Correspondence.lean`): analogous complex counterexamples showing non-uniqueness in both general TCA and linearly consistent Exact DMD trajectories under the ordinary-rank inequality.
- **Repairs**:
  - Replacing ordinary `rank` by `Matrix.kRank` yields the sharp Kruskal uniqueness theorem `Papers.arxiv_2101_00555.tca_uniqueness_of_kRank` (`Papers/arxiv_2101_00555/Correspondence.lean`), proved from the general-field theorem `PiTensorProduct.isUniqueTensorRankDecomp_of_kruskal` (`PaperLib/LinearAlgebra/PiTensorProduct/KruskalTheorem.lean`), and the amended Lemma 3 formulations `lemma3_dmd_tca_exact_of_kRank`, `lemma3_dmd_tca_exact_of_cpRank_kRank` (`Correspondence.lean`), `lemma3_repaired_of_kRank`, and `lemma3_repaired_of_vandermonde` (`Errata.lean`), verified positively on `kruskalRepair_uniqueness` (`z₀ 0 = ![1, 0, 1]`, `z₀ 1 = ![0, 1, 1]`).

### 2. Initial-State Expansion at Rank $R = \mathrm{rank}(\tilde{\mathbf{A}})$

- **Source location**: `CHAOS_revision_1.tex`, Eq. (8) (`line 145`) and surrounding lines `142–150`.
- **Note**: Line 142 assumes only that $\mathbf{A}$ has a full set of eigenvectors and line 147 specifies $R = \mathrm{rank}(\tilde{\mathbf{A}})$. When $\mathbf{A}$ is diagonalizable with eigenvalue $0$, $R = \mathrm{rank}(\mathbf{A}) < n$, and $\mathbf{x}_0$ can have a nonzero component in $\ker(\mathbf{A})$ ($\mathbf{x}_0 \notin \mathrm{range}(\mathbf{A})$), in which case $\mathbf{x}_0$ cannot be expanded as a linear combination of the $R$ nonzero-eigenvalue eigenvectors alone. (By contrast, Eqs. (10) and (11) for $\mathbf{A}\mathbf{X} = \mathbf{Y}$ still hold at rank $R$, since $\mathbf{A}$ annihilates the kernel component.)
- **Counterexamples**:
  - `Papers.arxiv_2101_00555.first_col_errata_counterexample` (`Papers/arxiv_2101_00555/Errata.lean`): on a $2 \times 2$ sequential trajectory (`firstColErrOp = diagonal ![2, 0]`, `z₀ = ![1, 1]`, $m = 2$), `firstColErrX` is invertible ($\det = -2$, hence linearly consistent), `exactDMD firstColErrX firstColErrY = firstColErrOp` is diagonalizable with $\mathrm{rank}(\mathbf{A}) = \mathrm{rank}(\tilde{\mathbf{A}}) = 1$, yet `firstColErrX.col 0 ∉ range(A)` and admits no $R = 1$ eigenvector expansion (`firstColErr_not_exists_rank_one_eigensum`).
  - `Papers.arxiv_2101_00555.exists_counterexample_first_col_outside_range` (`Papers/arxiv_2101_00555/DMD.lean`): a $2 \times 1$ linearly consistent counterexample exhibiting the same obstruction.
- **Repairs**:
  - `mem_range_mulVecLin_iff_exists_eigensum` and `first_col_repaired_of_mem_range` (`Errata.lean`): prove that for a diagonalizable matrix $\mathbf{A}$ of rank $R$ with $R$ nonzero-eigenvalue eigenvectors and $k$ kernel eigenvectors ($R + k = n$), $\mathbf{x}_0$ admits an $R$-eigenvector expansion if and only if $\mathbf{x}_0 \in \mathrm{range}(\mathbf{A})$ (verified positively on `firstColErrRepair_repaired`).
  - `dmd_single_kernel_decoupled_repair`, `firstColErr_kernel_decoupled` (`Errata.lean`), and `dmd_single_eq_sum_of_eigenbasis` / `dmd_multiple_eq_sum_of_eigenbasis` (`DMD.lean`): unconditional kernel-decoupled form expanding $\mathbf{x}_0$ over all $n = R + k$ eigenvectors while representing $\mathbf{x}_t$ ($t > 0$) and $\mathbf{Y} = \mathbf{A}\mathbf{X}$ solely via the $R$ active modes.

### 3. Minimum Attainment vs. Infimum in TCA Rank Definition

- **Source location**: `CHAOS_revision_1.tex`, Eq. (14) (`line 195`) and the rank definition (`line 201`).
- **Note**: Line 195 writes Eq. (14) as a minimum $\min_{\mathbf{A}, \mathbf{B}, \mathbf{C}} \| \pmb{\mathscr{Y}} - \sum_{r=0}^{R-1} \mathbf{a}_r \otimes \mathbf{b}_r \otimes \mathbf{c}_r \|$, and line 201 defines the tensor rank $R^*(\pmb{\mathscr{Y}})$ as the minimum $R$ for which the optimal objective value is zero. Because the set of tensors of CP rank at most $R$ is not closed in norm when $R \ge 2$ (the border-rank phenomenon), the infimum `tcaMinError Y R` need not be attained, and `tcaMinError Y R = 0` can hold even when `cpRank Y > R`.
- **Counterexamples**:
  - `exists_tcaMinError_eq_zero_and_not_cpRank_le` and `exists_not_exists_isOptimalTCADecomp` (`Papers/arxiv_2101_00555/TCA.lean`): on the $2 \times 2 \times 2$ real $W$-state tensor at $R = 2$, `tcaMinError wState3Tensor 2 = 0` whereas `cpRank wState3Tensor = 3`, and no $2$-optimal TCA decomposition exists.
- **Repairs**:
  - `exists_tcaError_eq_zero_iff_cpRank_le`, `cpRank_eq_sInf_tcaError_eq_zero`, `tcaMinError_eq_zero_iff_of_exists_optimal`, and `exists_isOptimalTCADecomp_and_tcaError_eq_zero_iff` (`TCA.lean`): establish exact rank characterization via zero *attained* error (`∃ A B C, tcaError Y A B C = 0`) and show that `tcaMinError Y R = 0 ↔ cpRank Y ≤ R` holds whenever an $R$-optimal decomposition exists.

### 4. Section V Synthetic Time Vector Exponent

- **Source location**: `CHAOS_revision_1.tex`, Section V (`line 267`, cf. `lines 269, 276, 280`).
- **Note**: Line 267 prints the $t$-th entry ($1 \le t \le N$) of the synthetic time vector $\bar{\mathbf{s}}_r$ as $\exp(2\pi i t \alpha_r / 10 + \beta_r / 10)$, omitting the factor $t$ on $\beta_r / 10$. With an unscaled $\beta_r / 10$, every entry has constant modulus $\exp(\beta_r / 10)$ across time (preventing the growth/decay behavior described on line 280), and the time-shift relation $\bar{\mathbf{s}}'_r = \exp(2\pi i \alpha_r / 10 + \beta_r / 10)\,\bar{\mathbf{s}}_r$ (`line 269`) fails to agree with shifting the time index $t \mapsto t + 1$ whenever $\beta_r \neq 0$.
- **Counterexample**:
  - `syntheticLiteralTime_const_norm_and_shift_ne` (`Papers/arxiv_2101_00555/Errata.lean`): proves `‖syntheticLiteralTimeEntry α β t‖ = Real.exp (β / 10)` for all `t : ℕ` and `syntheticEigval α β * syntheticLiteralTimeEntry α β t ≠ syntheticLiteralTimeEntry α β (t + 1)` for every `β ≠ 0` (including the Section V parameters `β₀ = 0.322`, `β₁ = -0.7883`).
- **Formalization**:
  - `syntheticTimeMatrix_shift_and_monotone` (`Errata.lean`) and `sectionV_joint_witness` (`Correspondence.lean`): using geometric powers $\lambda_r^{t+1} = \exp\bigl((t+1)(2\pi i \alpha_r / 10 + \beta_r / 10)\bigr)$ (`syntheticTimeMatrix`), shifting by $\lambda_r$ matches `syntheticShiftTimeMatrix`, mode `0` strictly grows in modulus, and mode `1` strictly decays.

### 5. Joint Stacked Linear Consistency and Lemma 2 Rank Ordering

- **Source location**: `CHAOS_revision_1.tex`, Eq. (12) (`line 180`), Lemma 2 (`line 237`), and Lemma 3 (`line 253`).
- **Note**:
  - At `line 180`, `CHAOS_revision_1.tex` states Eq. (12) assuming slicewise linear consistency (`∀ j, IsLinearlyConsistent (X j) (Y j)`), whereas Exact DMD over $q$ trajectories requires a common operator $\mathbf{A} = \mathrm{exactDMD}(\mathrm{hcatSlices}\;\mathbf{X},\, \mathrm{hcatSlices}\;\mathbf{Y})$ satisfying $\mathbf{A}\mathbf{X}_j = \mathbf{Y}_j$ simultaneously for all $j$. Slicewise linear consistency does not imply joint stacked linear consistency (for instance, nonlinear $T(x) = x^2$ on distinct trajectories can be slicewise consistent without admitting a single linear operator). Accordingly, `dmd_multiple_of_isLinearlyConsistent`, `lemma2_dmd_isOptimalTCADecomp`, `general_tca_kmd_comp`, and `lemma3_dmd_tca_exact_of_kRank` use the joint stacked hypothesis `IsLinearlyConsistent (hcatSlices X) (hcatSlices Y)`.
  - At `line 237`, Lemma 2 is phrased for $R > R^*(\pmb{\mathscr{Y}})$, while `line 230` states $R \ge R^*(\pmb{\mathscr{Y}})$ and `exactDMD` satisfies `rank (exactDMD (hcatSlices X) (hcatSlices Y)) ≤ cpRank (stackFrontalSlices Y)` is not the direction implied by Eq. (12)—rather, Eq. (12) gives `cpRank (stackFrontalSlices Y) ≤ R` unconditionally, so Lemma 2 (`lemma2_dmd_isOptimalTCADecomp`) holds for all $R \ge R^*(\pmb{\mathscr{Y}})$ without requiring strict inequality $R > R^*(\pmb{\mathscr{Y}})$.

## Source & Attribution

- **Title**: On Koopman Mode Decomposition and Tensor Component Analysis
- **Author**: William T. Redman (University of California Santa Barbara)
- **Copyright**: Copyright © 2021 William T. Redman (retained by the original author under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2101.00555](https://arxiv.org/abs/2101.00555) (`arXiv:2101.00555v3`, compiled source `CHAOS_revision_1.tex`, DOI [`10.1063/5.0046325`](https://doi.org/10.1063/5.0046325))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint. Mathematical statements and proofs were translated into Lean 4, with four compiled-source statements paired with Lean counterexamples and repaired formulations as detailed in `## Formalization Notes`. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Formalized mathematical content**: All definitions, equations, lemmas, and synthetic-system guarantees from Sections II, II.A, III, IV, and V (`CHAOS_revision_1.tex`, lines 86–289) are formalized, including point-spectrum discrete/continuous/`L²` KMD, Exact DMD least-squares and reduced SVD theory, third-order tensor CP rank and `$R$-optimal` TCA decompositions, Kruskal uniqueness (repaired via `Matrix.kRank`), the DMD–TCA equivalence (Lemmas 2 and 3), and the Section V concrete instance (`Matrix.sectionV_joint_witness`).
- **Non-formalized sections & conventions**:
  - Sections I (`lines 73–85`) and VI (`lines 290–314`) are expository overview and discussion prose with no formal mathematical claims.
  - In Section V (`lines 278–282`), the MATLAB Tensorlab 3.0 nonlinear least squares experiments across 100 random trials and empirical convergence comparisons are external numerical experiments outside formal scope.
  - `Matrix.sectionV_joint_witness` instantiates the `R = 2, n = 2, N = 100, q = 10` Section V system with exact parameters `α₀ = 0.7418, α₁ = -0.2043, β₀ = 0.322, β₁ = -0.7883, γ₀ = 0.3217, γ₁ = 1.4534` from `line 280` and exact orthonormal eigenvectors `(-4/5, 3/5)` and `(3/5, 4/5)` matching the orthonormal construction on `line 267` (note that the 4-decimal printed vectors on `line 280` are rescaled and rounded with inner product `≈ 1.68 × 10⁻⁵`).
  - Routine index, dimension, and edge conventions in `CHAOS_revision_1.tex` (vector length `c ∈ ℝ^m` on `line 138`, index bound `k < m` on `line 152`, complex norm `‖Y θ‖²` on `line 199`, zero-tensor base case in Lemma 1 on `line 205`, and `R ≥ R*(Y)` in Lemma 2 on `line 237`) are incorporated directly into the formal signatures; the four substantive statement discrepancies are documented with counterexamples and repairs in `## Formalization Notes`.

## Section-to-Module Mapping

| Source (`CHAOS_revision_1.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. II (`lines 86–122`, Eq. (1)–Eq. (5)) | `Papers.arxiv_2101_00555.Koopman` | `koopmanOp`, `koopmanLM`, `IsSemiflow`, `koopmanFlow`, `koopmanL2`, `kmd_step`, `kmd_time`, `kmd_ae_time`, `kmd_l2_time`, `kmd_cont`, `kmdFiniteApprox`, `kmd_finite_exact`, `norm_kmd_sub_finiteApprox_le`, 2D/`L²` witnesses |
| Sec. II.A (`lines 123–183`, Eq. (6)–Eq. (12)) | `Papers.arxiv_2101_00555.DMD` | `snapshotMatrixX`, `snapshotMatrixY`, `stackFrontalSlices`, `hcatSlices`, `exactDMD`, `exactDMD_frobenius_norm_sub_le`, `IsLinearlyConsistent`, `IsReducedSVD`, `reducedDMD`, `rank_reducedDMD_eq_of_diagonalizable`, `dmd_single_eq_sum_of_eigenbasis`, `dmd_multiple_eq_sum_of_eigenbasis` |
| Sec. III (`lines 184–225`, Eq. (13), Eq. (14), Lemma 1) | `Papers.arxiv_2101_00555.TCA` | `tensorFrobNorm`, `tcaReconstruct`, `tcaError`, `tcaMinError`, `exists_tcaError_eq_zero_iff_cpRank_le`, `IsOptimalTCADecomp`, `splitRankDecomp`, `lemma1_optimalTCADecomp_reconstruct`, `infinite_optimalTCADecomp_of_cpRank_lt`, `tcaReconstruct_scale_cols`, `tcaReconstruct_permute_cols`, `tcaWitnessFinTwo`, `exists_not_exists_isOptimalTCADecomp` |
| Sec. III–V (`lines 217–289`, Eq. (15)–Eq. (17), Lemmas 2–3, synthetic witness) | `Papers.arxiv_2101_00555.Correspondence` | `tca_uniqueness_of_kRank`, `lemma2_dmd_isOptimalTCADecomp`, `general_tca_kmd_comp`, `lemma3_dmd_tca_exact_of_kRank`, `tca_time_mode_exponential_of_kRank`, `exists_dmd_tca_not_unique_of_rank_bound`, `syntheticEigval`–`syntheticOperator`, `exactDMD_synthetic_eq_syntheticOperator`, `sectionV_joint_witness` |
| Statement discrepancies & adjusted formulations | `Papers.arxiv_2101_00555.Errata` | `kruskal_errata_counterexample`, `lemma3_repaired_of_kRank`, `lemma3_repaired_of_vandermonde`, `kruskalRepair_uniqueness`, `first_col_errata_counterexample`, `mem_range_mulVecLin_iff_exists_eigensum`, `first_col_repaired_of_mem_range`, `dmd_single_kernel_decoupled_repair`, `syntheticLiteralTime_const_norm_and_shift_ne` |
| Reusable supporting infrastructure | `PaperLib.*` | `PaperLib.LinearAlgebra.PiTensorProduct.KruskalTheorem` (`PiTensorProduct.isUniqueTensorRankDecomp_of_kruskal`, `Matrix.kRank`, `Matrix.kruskal_uniqueness_cpDecomp`), `PaperLib.Dynamics.Semigroup.Koopman`, `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`, `PaperLib.LinearAlgebra.TensorProduct.{Rank,WStateRank}`, `PaperLib.Analysis.Matrix.CompactSVD`, `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares` |
| Umbrella entry point | `Papers.arxiv_2101_00555` | Re-exports all five formalization modules |

## Verification

- `lake build PaperLib.LinearAlgebra.PiTensorProduct`
- `lake exe runLinter --no-build PaperLib.LinearAlgebra.PiTensorProduct`
- `lake exe axioms --module 'Papers.arxiv_2101_00555'`
- `lake exe axioms --module PaperLib.LinearAlgebra.PiTensorProduct`

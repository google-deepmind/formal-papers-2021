# Distributed Algorithms for the Least Square Solution of Linear Equations (`arXiv:2105.09298`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yi Huang and Ziyang Meng, *"Distributed algorithms for the least square solution of linear equations"* (`arXiv:2105.09298`, source file `distributed_solver_TAC_v4.tex`).

## Source & Attribution

- **Title**: *Distributed algorithms for the least square solution of linear equations*
- **Author(s)**: Yi Huang, Ziyang Meng
- **Copyright**: Copyright © 2021 Yi Huang, Ziyang Meng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.09298 (`arXiv:2105.09298v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, assumptions, lemmas, and convergence theorems compiled in `distributed_solver_TAC_v4.tex` — **Lemma 1**, **Assumption 1**, **Lemma 2**, **Theorem 1**, **Assumption 2**, **Theorem 2**, **Lemma 3**, and **Theorem 3**, together with the `4 × 3` simulation system `\eqref{s1}`, exact uniqueness of `simXStar`, Remark 3 uniform-weight reduction, and joint non-vacuity witnesses — are formalized and verified with zero `sorry`s using shared canonical carriers (`PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`, `PaperLib.Analysis.ODE.SemistableLinear`, `SimpleGraph.lapMatrix`, and `Matrix.kronecker`).

Several typographical and formulation discrepancies in the source preprint (notably missing symmetry / superfluous `Y` PSD wording in Lemma 2, misprinted blocks in `\eqref{11}`, `\eqref{b8}`, and `\eqref{a8}`, and the Appendix B reduction assumption) are resolved directly in the main modules and documented with explicit verified counterexamples in [Formalization Notes](#formalization-notes).

## Module Overview

### Shared Prerequisite (`PaperLib`)

- `PaperLib.Analysis.ODE.SemistableLinear` (`PaperLib/Analysis/ODE/SemistableLinear.lean`):
  Defines `Matrix.IsSemistableNondefectiveZero` (nonzero eigenvalues in the open left half-plane and $\ker(A^2) = \ker(A)$), establishes equivalence with complex/real generalized eigenvectors, idempotent spectral projections, and algebraic/geometric multiplicity equality at $0$, and derives exponential convergence for homogeneous and affine linear ODE systems (`IsSemistableNondefectiveZero.tendsto_atTop_ker`, `IsSemistableNondefectiveZero.exists_exp_decay_affine`).

### Paper Formalization (`Papers.arxiv_2105_09298`)

- `Papers/arxiv_2105_09298.lean`: Root umbrella exporting all submodules below.
- `Papers/arxiv_2105_09298/Defs.lean`:
  - `IsLeastSquaresVector`, `lemma1_isLeastSquaresVector_iff_normal_eq` (Lemma 1), `exists_isLeastSquaresVector`, `isLeastSquaresVector_exact_iff_exists`, `isLeastSquaresVector_unique_of_ker_eq_bot`.
  - Shared double-layered connectivity `HetAssumption2` (Assumption 2), connected simple graph Laplacian kernel/image (`lapMatrix_mulVec_eq_zero_iff_const`, `exists_lapMatrix_mulVec_eq_of_sum_eq_zero`), Kronecker extensions `L_G ⊗ₖ 1`, `blockDiagonal'_posSemidef`, and row-selection matrices `rowSelectMatrix` (`E_{ij}`, including matrix identity-partition reconstruction `sum_transpose_mul_rowSelectMatrix`).
- `Papers/arxiv_2105_09298/BlockSpectrum.lean`:
  - `weightedBlockStabilizerMatrix` (`L₁, L₂, Y, Γ`) and `blockStabilizerMatrix` (`Γ = 1`, `\eqref{12}`).
  - `weightedBlockStabilizerMatrix_isSemistableNondefectiveZero`, `weightedBlockStabilizerMatrix_charpoly_root_re_neg`, `weightedBlockStabilizerMatrix_rootMultiplicity_zero_eq_finrank_ker`, and Lemma 2 counterparts (`lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero`, `lemma2_blockStabilizerMatrix_charpoly_root_re_neg`, `lemma2_blockStabilizerMatrix_rootMultiplicity_zero_eq_finrank_ker`).
- `Papers/arxiv_2105_09298/Homogeneous.lean`:
  - `HomogAssumption1` (Assumption 1), `homogOutput`, `IsHomogSol` (`\eqref{6}`), compact matrix form `homogSystemMatrix` (`\eqref{10}`), permutation intertwining `homogPermMatrix_mulVec_tildeL_c` (`\eqref{9a}`), `isHomogSol_iff_compactODE`, `exists_homogSol_of_init`.
  - `homogSystemMatrix_isSemistableNondefectiveZero`, `exists_homog_equilibrium`, and `thm1_homogeneous_convergence` (Theorem 1, proved directly for arbitrary connected row/column graphs).
- `Papers/arxiv_2105_09298/HeterogeneousCase1.lean`:
  - Column-then-row partition (`hetCase1ClusterA`, `hetCase1GlobalA`, `hetCase1ClusterB`, `hetCase1GlobalB`), `IsHetCase1Sol` (`\eqref{b5}`), `hetCase1SystemMatrix` (`\eqref{b7}`), `isHetCase1Sol_iff_compactODE`, `exists_hetCase1Sol_of_init`.
  - `hetCase1SystemMatrix_isSemistableNondefectiveZero`, `hetCase1SystemMatrix_equilibrium_of_isLeastSquaresVector`, and `thm2_hetCase1_convergence` (Theorem 2 under `HetAssumption2`).
- `Papers/arxiv_2105_09298/HeterogeneousCase2.lean`:
  - Row-then-column partition (`hetCase2ClusterA`, `hetCase2GlobalA`, `hetCase2ClusterB`, `hetCase2GlobalB`), cluster weights `hetCase2Gamma` (`Γ`), `IsHetCase2Sol` (`\eqref{a5}`), `hetCase2SystemMatrix` (`\eqref{a7}`), `isHetCase2Sol_iff_compactODE`, `exists_hetCase2Sol_of_init`.
  - `lemma3_hetCase2_spectrum` (Lemma 3) and `thm3_hetCase2_convergence` (Theorem 3 under `HetAssumption2`).
- `Papers/arxiv_2105_09298/ErrataAndExamples.lean`:
  - Simulation matrix and RHS `simA`, `simB` (`\eqref{s1}`), unsolvability `simA_mulVec_ne_simB`, full-column-rank kernel triviality `simA_ker_eq_bot`, exact rational least-squares minimizer `simXStar = [449/397, 982/1985, 594/1985]ᵀ` (`simXStar_isLeastSquares`, `simXStar_unique`, `simXStar_approx`), Remark 3 uniform-weight reduction `hetCase2Gamma_uniform_weights`, and joint non-vacuity witnesses `homog_sim_joint_nonvacuity`, `hetCase1_sim_joint_nonvacuity`, `hetCase2_sim_joint_nonvacuity` confirming convergence to `simXStar`.
  - Verified counterexamples (`erratum_*`) for all statement and display discrepancies listed in [Formalization Notes](#formalization-notes).

## Formalization Notes

This file records mathematical and typographical discrepancies observed in Yi Huang and Ziyang Meng, *"Distributed algorithms for the least square solution of linear equations"* (`arXiv:2105.09298`, compiled source `distributed_solver_TAC_v4.tex`), together with the corresponding repairs and verified counterexamples proved under standard Lean axioms in `Papers/arxiv_2105_09298/ErrataAndExamples.lean`.

### 1. Homogeneous Compact System Matrix `\eqref{11}` (`distributed_solver_TAC_v4.tex:386`, `arXiv:2105.09298`)

- **Source statement**: Display `\eqref{11}` (`distributed_solver_TAC_v4.tex:386`) prints the $(3,3)$ block of the compact homogeneous system matrix as $-\hat{A}\tilde{L}_c$.
- **Discrepancy**: In the immediately preceding equation `\eqref{10}` (`L379`), $\dot{\hat{z}} = \hat{A}\hat{y} - \tilde{L}_c \hat{z}$, so the $(3,3)$ block is $-\tilde{L}_c$, matching Lemma 2 (`\eqref{12}`). With $-\hat{A}\tilde{L}_c$ in the $(3,3)$ block, the matrix need not be semistable even under Assumption 1.
- **Formalization & counterexample**: `Papers.arxiv_2105_09298.homogSystemMatrix` (`Homogeneous.lean`) uses $-\tilde{L}_c$ matching `\eqref{10}`. On the valid Assumption 1 instance $m = 2$, $n = 1$, $A = \begin{bmatrix} -3 \\ -3 \end{bmatrix}$, $\mathcal{G}_i^R = K_1$, $\mathcal{G}_1^c = K_2$, `Papers.arxiv_2105_09298.erratum_eq11_misprint_unstable` proves that the literal matrix `homogSystemMatrixMisprint11` differs from `homogSystemMatrix`, fails `Matrix.IsSemistableNondefectiveZero`, and has real positive eigenvalue $7 > 0$.

### 2. Hypotheses of Lemma 2 (`distributed_solver_TAC_v4.tex:394`, `arXiv:2105.09298`)

- **Source statement**: Line 394 reads: *"where $L_1, L_2, Y$ are real and positive semi-definite, $Y$ is a real matrix with appropriate dimension."*
- **Discrepancy**:
  1. **Symmetry of $L_1, L_2$**: Dropping symmetry while retaining $v^T L_i v \ge 0$ makes Lemma 2(i) false; the proof in Appendix A (`L654–L729`) uses $L_1^T = L_1$ and $L_2^T = L_2$.
  2. **Unnecessary PSD assumption on $Y$**: The proof (`L654`) uses only $Y^T = Y^H$ (i.e., $Y$ is an arbitrary real rectangular matrix); in the applications (`\eqref{10}` and `\eqref{b7}`), $Y$ is diagonal with arbitrary real entries or rectangular $\hat{A}^T$, which need not be square or positive semidefinite.
- **Formalization & counterexamples**: `Papers.arxiv_2105_09298.lemma2_blockStabilizerMatrix_isSemistableNondefectiveZero` (`BlockSpectrum.lean`) assumes symmetric positive semidefiniteness `L₁.PosSemidef`, `L₂.PosSemidef` and arbitrary real rectangular `Y : Matrix α β ℝ`.
  - `Papers.arxiv_2105_09298.erratum_lemma2_asymmetric_counterexample` exhibits skew-symmetric $L_1 = \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ (with $v^T L_1 v = 0 \ge 0$ for all $v$), $L_2 = 0$, $Y = 0$, giving purely imaginary nonzero eigenvalue $i$.
  - `Papers.arxiv_2105_09298.erratum_lemma2_non_psd_Y_still_stable` exhibits a non-PSD square matrix $Y = \begin{bmatrix} -1 & 0 \\ 0 & 0 \end{bmatrix}$ for which `blockStabilizerMatrix L₁ L₂ Y` satisfies `Matrix.IsSemistableNondefectiveZero`.

### 3. Case 1 System Matrix `\eqref{b8}` and Appendix C (`distributed_solver_TAC_v4.tex:504, 513-516, 744, 746`, `arXiv:2105.09298`)

- **Source statement**:
  - Line 504 defines $\hat{L}_{\mathbb{G}} = L_{\mathbb{G}} \otimes I_n$.
  - Display `\eqref{b8}` (`L513–516`) prints $-\hat{L}_{\mathbb{G}}$ in blocks $(1,1)$ and $(3,3)$, $\pm \hat{A}\hat{L}_{\mathbb{G}}$ in blocks $(2,1)$ and $(2,3)$, and $-(\hat{L} + \hat{A}\hat{A}^T)$ in block $(2,2)$.
  - Appendix C writes $A_i \tilde{y}_i^* = 0$ (`L744`) and $(1_{c_i}^T \otimes I_{m_i}) \bar{A}_i^T \tilde{y}_i^* = 0$ (`L746`).
- **Discrepancy**:
  1. In `\eqref{b6}` (`L496–502`), $\bar{y}_i \in \mathbb{R}^m$ and $\bar{L}_{\mathbb{G}_i} = L_{\mathbb{G}_i} \otimes I_{n_i}$, so $\hat{L}_{\mathbb{G}} = L_{\mathbb{G}} \otimes I_m$ (not $I_n$), and `\eqref{b7}` (`L507–509`) places $-\hat{L}$ on $\hat{x}, \hat{z}$ and $-\hat{L}_{\mathbb{G}}$ on $\hat{y}$; `\eqref{b8}` swaps $\hat{L}$ and $\hat{L}_{\mathbb{G}}$, which does not even typecheck dimensionally when $\sum_i c_i n_i \ne cm$ and fails to annihilate cluster-consensus vectors even when dimensions coincide.
  2. In `\eqref{C1}` (`L738`), optimality gives $A_i^T \tilde{y}_i^* = 0$ (not $A_i \tilde{y}_i^* = 0$), and because $\bar{A}_i^T \tilde{y}_i^* \in \mathbb{R}^{c_i n_i}$, the projection matrix in `L746` is $(1_{c_i}^T \otimes I_{n_i})$ (not $I_{m_i}$).
- **Formalization & counterexample**: `HeterogeneousCase1.lean` uses $\hat{L}_{\mathbb{G}} = L_{\mathbb{G}} \otimes I_m$ (`hetCase1HatLG`), the `\eqref{b7}` system matrix (`hetCase1SystemMatrix`), and `(hetCase1ClusterA ...)ᵀ *ᵥ y`. On a matching-dimension Case 1 instance ($c = 2$, $m = 2$, $c_{\mathrm{sub}} = (2,2)$, $n_{\mathrm{blk}} = (1,1)$), `Papers.arxiv_2105_09298.erratum_case1_b8_swap_and_appendixC_transpose` proves that the literal swapped matrix `err3SwappedB8` differs from `hetCase1SystemMatrix` and fails to annihilate cluster-consensus vectors $u_{\mathrm{cons}}$ in $\ker(\mathrm{hetCase1SystemMatrix})$, and exhibits $(A_0, y)$ with $A_0^T y = 0$ and $A_0 y \ne 0$.

### 4. Case 2 System Matrix `\eqref{a8}` and Appendix D (`distributed_solver_TAC_v4.tex:594, 815, 831`, `arXiv:2105.09298`)

- **Source statement**: Display `\eqref{a8}` (`L594`) prints the $(3,2)$ block as $\Gamma \hat{A}$. Appendix D (`L815, L831`) writes *"show that $\lambda_m = 0$ of $Q$ is defective"* and *"conclude that $\lambda_m = 0$ is defective"*.
- **Discrepancy**: In `\eqref{a7}` (`L587`), $\dot{\hat{z}} = \Gamma \hat{A}^T \hat{y} - \hat{L}_{\mathbb{G}} \hat{z}$, and Appendix D (`\eqref{B1.3}`, `L788`, using $T$ for $\Gamma$) uses $\Gamma \hat{A}^T$ in the $(3,2)$ block; $\Gamma \hat{A}$ is only dimensionally compatible if $m_i c_i = n$ for all $i$, and even then disagrees with `\eqref{a7}` and `\eqref{B1.3}` when $\hat{A}$ is non-symmetric. Likewise, Lemma 3 (`L598`) asserts that $0$ is *non-defective*, and the proof by contradiction in Appendix D establishes non-defectiveness (with minor typographical slips `L798` $\bar{u}_{2i}^T$ for $\bar{u}_{2i}^H$ and `L815` $\hat{L}_G, \hat{L}_{\mathbb{G}} u_1$ for $\hat{L}_{\mathbb{G}}, \hat{L}_{\mathbb{G}} u_3$).
- **Formalization & counterexample**: `HeterogeneousCase2.lean` uses $(3,2)$ block $\Gamma \hat{A}^T$ (`hetCase2SystemMatrix`). On a square $1 \times (2 \times 2)$ block instance, `Papers.arxiv_2105_09298.erratum_case2_a8_block32_differs` proves that the literal `\eqref{a8}` matrix `err4SystemMatrixMisprintA8` differs from `hetCase2SystemMatrix`.

### 5. Appendix B Reduction of Theorem 1 to Case 1 (`distributed_solver_TAC_v4.tex:732-734`, `arXiv:2105.09298`)

- **Source statement**: Appendix B (`distributed_solver_TAC_v4.tex:732-734`) derives Theorem 1 by viewing the homogeneous partition `\eqref{3}` as the $c = n$, $c_i = m$ specialization of Case 1 (`\eqref{b5}`).
- **Discrepancy**: Under heterogeneous Case 1 (`L464, L489`), all $c$ clusters share a single outer communication graph $\mathbb{G}$, so specializing Case 1 with $c = n$ clusters forces the $m$ row graphs $\mathcal{G}_1^R, \dots, \mathcal{G}_m^R$ to be identical. Homogeneous Assumption 1 (`L321-323`) allows arbitrary independent connected row graphs $\mathcal{G}_i^R$.
- **Formalization & counterexample**: `Papers.arxiv_2105_09298.thm1_homogeneous_convergence` (`Homogeneous.lean`) proves Theorem 1 directly from Lemma 2 without assuming identical row graphs. `Papers.arxiv_2105_09298.erratum_appendixB_distinct_row_graphs` constructs an Assumption 1 configuration with $m = 2$, $n = 3$, $\mathcal{G}_0^R = K_3$, and $\mathcal{G}_1^R = P_3$, proving that `HomogAssumption1 G_R G_c` holds while no single outer graph $G_{\mathrm{outer}}$ satisfies $\mathcal{G}_i^R = G_{\mathrm{outer}}$ for all $i$.

### 6. Case 1 Simulation Subblock Entry Typo (`distributed_solver_TAC_v4.tex:617`, `arXiv:2105.09298`)

- **Source statement**: Section IV.B (`distributed_solver_TAC_v4.tex:617`) states that the simulation solves the linear equation $Ax = b$ of `\eqref{s1}` (`A_{4,3} = -2`), while listing $A_{33} = -3$ in the Case 1 subblock list.
- **Formalization**: `simCase1ABlk` (`ErrataAndExamples.lean`) partitions `simA` directly (`A_{33} = [-2]`), so `hetCase1GlobalA simCase1ABlk simCase1ColEquiv simCase1RowEquiv = simA` holds (`hetCase1_sim_joint_nonvacuity`).

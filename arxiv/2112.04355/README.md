# COSMIC: Fast Closed-Form Identification from Large-Scale Data for LTV Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical mathematical results in **Maria Carvalho, Claudia Soares, Pedro Lourenço, and Rodrigo Ventura**, *COSMIC: fast closed-form identification from large-scale data for LTV systems* (`arXiv:2112.04355v2`).

## Formalization Notes

The following minor statement and notation discrepancies were noted in the compiled LaTeX source (`autosam.tex`) of Maria Carvalho, Claudia Soares, Pedro Lourenço, and Rodrigo Ventura, *COSMIC: fast closed-form identification from large-scale data for LTV systems* (`arXiv:2112.04355v2`, 2021-12-08). None affects the validity of the COSMIC closed-form algorithm or the main qualitative conclusions of the paper.

### 1. Ambient Positive Semidefiniteness in Lemma 2

- **Source location**: `arXiv:2112.04355v2`, Section 2, Lemma 2 (`autosam.tex`, lines 327–360).
- **Note**: Lemma 2 states an unconditional equivalence between `(i)` `(A ⪰ 0, B ⪰ 0, and ∀ v ∈ Ker(B) \ {0}, vᵀ A v > 0)` and `(ii)` `A + B ≻ 0`. In the proof (line 339), the `(ii) ⇒ (i)` direction explicitly assumes that both `A` and `B` are already positive semidefinite. Without ambient `A ⪰ 0` and `B ⪰ 0`, `(ii) ⇒ (i)(a)` does not hold: taking symmetric matrices $A = 2 I_2$ and $B = -I_2$ on $\mathbb{R}^2$ gives $A + B = I_2 \succ 0$ while $B$ is negative definite.
- **Lean witness**: `lemma_a_add_b_literal_counterexample` (`Papers/arxiv_2112_04355/LeastSquares.lean`).
- **Amended statements**: `posDef_add_of_posSemidef_of_pos_on_ker` (unconditional sufficiency `(i) ⇒ (ii)`) and `pos_on_ker_iff_posDef_add` (sharp equivalence under ambient `A.PosSemidef` and `B.PosSemidef`).

### 2. Summation Index Bounds in the Empirical Covariance ( and Theorem 1)

- **Source location**: `arXiv:2112.04355v2`, Section 2, Eq. `\eqref{eq:cov}` (`autosam.tex`, line 370) and proof of Theorem 1 (lines 412, 417, and 422).
- **Note**:
  1. Line 366 defines the dataset over $k \in \{0, \dots, N-1\}$ (since control inputs $\mathbf{u}_\ell(k)$ are only defined for $k = 0, \dots, N-1$), whereas Eq. `\eqref{eq:cov}` (line 370) prints the upper summation index as $k = 0 \dots N$. Including a hypothetical step $k = N$ in the covariance sum can make the $k = 0 \dots N$ sum positive definite even when the actual $k = 0 \dots N-1$ regression dataset fails to determine a unique minimizer.
  2. Lines 412, 417, and 422 in the proof of Theorem 1 print the lower summation bound as $k = 1 \dots N-1$ rather than $k = 0 \dots N-1$. Omitting $k = 0$ can leave $\sum_{k=1}^{N-1} \mathbf{D}^T(k)\mathbf{D}(k)$ singular (even zero) on a trajectory dataset whose full $k = 0 \dots N-1$ problem admits a unique minimizer.
- **Lean witnesses**: `empiricalCov_upper_index_N_counterexample` and `empiricalCov_lower_index_one_counterexample` (`Papers/arxiv_2112_04355/Identifiability.lean`).
- **Amended statements**: `trajEmpiricalCov`, `empiricalCov`, and `existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov` (`Papers/arxiv_2112_04355/Identifiability.lean`), summing over `k : Fin N` ($k = 0, \dots, N-1$).

### 3. Trajectory-Count (`L`) Dependence and Boundary Step Counts in Theorem 3

- **Source location**: `arXiv:2112.04355v2`, Section 3, Theorem 3 (`autosam.tex`, lines 649–726) and Algorithm 1 (lines 603–645).
- **Note**:
  1. Theorem 3 (lines 652–657) states that the total number of multiplications performed by Algorithm 1 is $c = N\bigl((p+q)^3 + (2p+3)(p+q)^2\bigr)$ and does not depend on the number of trajectories $L$. In Algorithm 1, lines 1–8 construct the Gram blocks $\mathbf{D}^T(k)\mathbf{D}(k)$ and right-hand sides $\mathbf{D}^T(k)\mathbf{X'}^T(k)$ from the $L$-trajectory data matrices, taking $N\bigl(L(p+q)^2 + L(p+q)p\bigr)$ scalar multiplications (`cosmicDataPrepMulCount`), which is strictly increasing in $L$ whenever $N > 0$ and $p + q > 0$. Moreover, `cosmicAlg` on raw `(D, X')` depends nontrivially on trajectories $\ell \ge 1$. Only the post-aggregation block-$LU$ sweep (lines 9–17) starting from $(\mathbf{D}^T(k)\mathbf{D}(k), \mathbf{\Theta}_k)$ is independent of $L$.
  2. In the proof of Theorem 3 (lines 719–726), the displayed forward and backward pass counts $c_{\mathrm{fwd}} = N\bigl((p+q)^3 + (p+2)(p+q)^2\bigr)$ and $c_{\mathrm{bwd}} = N\bigl((p+1)(p+q)^2\bigr)$ multiply the inter-step coupling operations by $N$ rather than $N - 1$ (overcounting the boundary steps $k = 0$ and $k = N-1$, where $\mathbf{C}(N-1) \gets \mathbf{Y}_{N-1}$ uses zero multiplications) and approximate the $1 + (p+q)^2 + p(p+q)$ scalar multiplications of each interior forward step by $2(p+q)^2$. Whenever $N > 0$ and $q \ge 1$, the exact sweep count satisfies `cosmicSweepMulCount N p q < paperCosmicMulCount N p q`, making `paperCosmicMulCount N p q` a strict linear-in-$N$ upper bound on the sweep.
- **Lean witnesses**: `cosmicTotalMulCount_strictMono_L`, `cosmicAlg_trajectory_sensitivity_counterexample`, and `cosmicSweepMulCount_lt_paperCosmicMulCount` (`Papers/arxiv_2112_04355/Complexity.lean`).
- **Amended statements**: `cosmicDataPrepMulCount`, `cosmicSweepMulCount`, `cosmicTotalMulCount`, `cosmicSweepMulCount_lt_paperCosmicMulCount`, `cosmicTotalMulCount_linear_upper_bound`, and `cosmicAlg_congr_of_stepGram_and_stepRHS` (`Papers/arxiv_2112_04355/Complexity.lean` and `Papers/arxiv_2112_04355/Preconditioning.lean`).

### 4. Typographical Notations in the SBCD Pseudocode

- **Source location**: `arXiv:2112.04355v2`, Section 3.3, Algorithm 2 (`autosam.tex`, lines 776–848).
- **Note**: Relative to Eq. `\eqref{eq:grad_h}` (line 521) and lines 786–795 of Algorithm 2, the pseudocode contains three typographical notations:
  1. Line 796 prints $\mathbf{D}^T(k)\bigl(\mathbf{D}(k)^T \mathbf{C}_0(k) - \mathbf{X'}^T(k)\bigr)$ with an extra transpose on the inner $\mathbf{D}(k)$ instead of $\mathbf{D}^T(k)\bigl(\mathbf{D}(k)\mathbf{C}_0(k) - \mathbf{X'}^T(k)\bigr)$. When $L \ne p + q$, the inner product $\mathbf{D}(k)^T \mathbf{C}_0(k)$ is dimensionally non-conformable, and even when $L = p + q$ makes the matrices square, the transposed formula disagrees with the true block fidelity gradient `stepGradFidelity` on noiseless LTV trajectories.
  2. Lines 811, 813, and 815 print $\mathbf{\Theta}_{ii}^{-1}$ for the inverse diagonal Hessian block, whereas lines 786–791 define the square $(p+q) \times (p+q)$ blocks $\mathbf{S}_{ii}$ (`cosmicDiagBlock`) and line 795 defines $\mathbf{\Theta}_k = \mathbf{D}^T(k)\mathbf{X'}^T(k)$ (`stepRHS`) of shape $(p+q) \times p$ (non-square whenever $q > 0$).
  3. Line 823 prints $\nabla h_{t+1}(i) \gets \nabla h_t + \mathbf{D}^T(i)\mathbf{D}(i)\boldsymbol{\delta}(i)$, omitting the block index $(i)$ on $\nabla h_t(i)$.
- **Lean witness**: `sbcd_pseudocode_transpose_counterexample` (`Papers/arxiv_2112_04355/Preconditioning.lean`).
- **Amended statements**: `stepGradFidelity`, `cosmicDiagBlock`, `bcdBlockUpdate`, `stepGradFidelity_replaceBlock`, and `forall_bcdBlockUpdate_eq_iff_eq_cosmicAlg` (`Papers/arxiv_2112_04355/BlockTridiagonalLU.lean` and `Papers/arxiv_2112_04355/Preconditioning.lean`).

## Source & Attribution

- **Title**: *COSMIC: fast closed-form identification from large-scale data for LTV systems*
- **Authors / Creators**: Maria Carvalho (GMV; Instituto Superior Técnico, U. de Lisboa), Claudia Soares (NOVA LINCS, FCT, U. Nova de Lisboa), Pedro Lourenço (GMV), and Rodrigo Ventura (Institute for Systems and Robotics - Lisboa)
- **Source**: [https://arxiv.org/abs/2112.04355](https://arxiv.org/abs/2112.04355) (`arXiv:2112.04355v2`, submitted 2021-12-08; `arXiv math.OC`)
- **Copyright**: Copyright © 2021 Maria Carvalho, Claudia Soares, Pedro Lourenço, Rodrigo Ventura (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is licensed on an "as-is" basis without warranties or conditions of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2112_04355.lean` and `Papers/arxiv_2112_04355/*.lean`, together with this `README.md`, constitute an AI-generated mathematical formalization adapted from `arXiv:2112.04355v2`.
- **Non-Endorsement Notice**: Nothing in this formalization implies that the original authors or their institutions endorse this adaptation or its use.

## Mathematical Scope

All formalized definitions and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses.

- **Formalized analytical content**:
  - Discrete-time linear time-variant (LTV) transition equations `x(k + 1) = A(k) x(k) + B(k) u(k)` and multi-step rollout; stacked multi-trajectory state-control and next-state matrices; equivalence between the stepwise regularized least-squares objective `costWithSum` and the compact Frobenius formulation `costCompact`; Fréchet differentiability, convexity, and normal-equation optimality `(Vᵀ V + Fᵀ Υ F) C = Vᵀ X'`; and positive-definite sum criteria for positive-semidefinite matrices (Section 2).
  - Per-trajectory and total empirical sample covariances `trajEmpiricalCov` and `empiricalCov`; nullspace characterization of the temporal difference matrix `diffMat` and weighted graph Laplacian `Fᵀ Υ F`; Kronecker-product vectorization of the objective and Hessian; unconditional existence of global minimizers for nonnegative regularization weights; exact equivalence between unique global solvability / invertibility of `systemMat` and positive definiteness of `empiricalCov`; and the full-rank sample condition requiring `p + q` linearly independent joint state-control sample vectors (Section 2).
  - Stepwise decomposition of the objective and gradient; equivalence between the reindexed system matrix and `Matrix.blockTridiag`; forward Schur-complement recursion and backward substitution defining Algorithm 1 (`cosmicAlg`); unconditional positive definiteness of all forward block pivots `cosmicLambda k` under positive regularization and invertible `systemMat`; exact block $L U$ factorization; and closed-form global optimality (Section 3).
  - End-to-end closed-form optimality and uniqueness directly from `empiricalCov.PosDef` or `p + q` linearly independent samples; extraction of estimated matrices `(cosmicEstA, cosmicEstB)` and exact noiseless recovery of time-invariant systems; dense scalar-multiplication operation-count models proving `O(N (p + q)^3)` linear-in-`N` scaling; Frobenius estimation-error and Euclidean `ℓ_2` prediction-error metrics with Cauchy–Schwarz error propagation; and a non-degenerate multi-step controlled LTV intended-domain witness (Section 3 & Section 3.2).
  - General `Fin N` block-tridiagonal $L U$ sweep and sufficient-statistics congruence (`cosmicAlg_congr_sufficientStats`); block-diagonal preconditioning (`precondAlg`) and telescopic invariance `precondAlg = cosmicAlg` (Section 3.1); and the block coordinate descent benchmark algorithm (`bcdBlockUpdate`) with exact single-block optimality, strict coordinate descent, incremental three-block gradient maintenance, and global fixed-point equivalence with `cosmicAlg` (Section 3.3).
- **Empirical / numerical material outside formal theorem scope**:
  - Simulink and Python Monte Carlo validation sweeps over noise variance $\sigma^2$ and $\lambda$ on the spring-mass-damper benchmark (Section 3.2, Figure 2).
  - Google Colab runtime comparisons (`cvxpy`/ECOS vs. SBCD vs. COSMIC in Table 1) and randomized permutation sampling in SBCD (Section 3.3).
  - Discrete-time LQR gain synthesis and statistical tracking-error comparisons for the spring-mass-damper simulation (Section 4, Figure 3, Table 2) and Comet Interceptor Low Fidelity / Functional Engineering Simulator case studies (Section 5, Figures 4–6).

## Section-to-Module Mapping

| Paper Section (`arXiv:2112.04355v2`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2112_04355.lean` | Re-exports all five modules below |
| §2 Problem Statement (`eq:sys_def`, `prob:prob-with-sum`, `eq:dif_equation`, `prob:RLS`, `eq:cond`, `eq:solution`, `lemma:im(b)`, `lemma:a+b`) | `Papers/arxiv_2112_04355/LeastSquares.lean` | `ltvStep`, `IsLTVTrajectory`, `ltvRollout`, `stepDataMat`, `blockDataMat`, `diffMat`, `regWeightMat`, `costWithSum`, `costCompact`, `costWithSum_eq_costCompact`, `normalMat`, `systemMat`, `convexOn_costWithSum`, `isMinOn_costWithSum_univ_iff_normalMat_mul_eq`, `posDef_add_of_posSemidef_of_pos_on_ker`, `pos_on_ker_iff_posDef_add` |
| §2 Identifiability & Rank Conditions (`theor:unique`, `eq:cov`, `theor:invert`, Remark 2) | `Papers/arxiv_2112_04355/Identifiability.lean` | `trajEmpiricalCov`, `empiricalCov`, `diffMat_mulVec_eq_zero_iff_exists_const`, `ker_regLaplacian_iff_exists_const`, `posDef_systemMat_iff_posDef_empiricalCov`, `vectorizedHessian`, `exists_isMinOn_costWithSum_univ`, `existsUnique_isMinOn_costWithSum_iff_posDef_empiricalCov`, `posDef_empiricalCov_iff_exists_linearIndependent_pairs`, `isUnit_systemMat_of_exists_linearIndependent_pairs` |
| §3 Closed-form discrete LTV system identification (`eq:prob`, `eq:SumGradF`, `rem:tridiag`, `eq:aux-defs`, `eq:forw`, `eq:back`, `alg:closed`, `eq:lmc=q`, `eq:defLM`) | `Papers/arxiv_2112_04355/BlockTridiagonalLU.lean` | `costFidelity`, `costSmoothness`, `cosmicDiagBlock`, `cosmicOffDiagBlock`, `reindex_systemMat_eq_blockTridiag`, `cosmicLambda`, `cosmicY`, `cosmicBlock`, `cosmicAlg`, `posSemidef_cosmicLambda_sub_smul_one_and_posDef`, `cosmicLowerMat_mul_cosmicUpperMat`, `systemMat_mul_cosmicAlg`, `isMinOn_costWithSum_univ_iff_eq_cosmicAlg` |
| §3 Theorem 3 synthesis & complexity (`alg:closed`, `theor:teorema2`), §3.1 preconditioning complexity (`eq:aux-precond`), & §3.2 validation metrics | `Papers/arxiv_2112_04355/Complexity.lean` | `cosmicAlg_isMinOn_iff_of_posDef_empiricalCov`, `existsUnique_cosmicAlg_of_posDef_empiricalCov`, `cosmicEstA`, `cosmicEstB`, `cosmicAlg_eq_paramBlock_of_timeInvariant`, `paperCosmicMulCount`, `cosmicDataPrepMulCount`, `cosmicSweepMulCount`, `cosmicTotalMulCount`, `cosmicTotalMulCount_linear_upper_bound`, `estimationError`, `predictionError`, `predictionError_le_stepEstimationError_mul`, `cosmic_multistep_ltv_nonvacuity` |
| §3.1 Preconditioning invariance (`eq:aux-precond`) & §3.3 Benchmark (`alg:SBCD`) | `Papers/arxiv_2112_04355/Preconditioning.lean` | `generalTridiagAlg`, `cosmicAlg_congr_sufficientStats`, `precondAlg`, `precondAlg_eq_cosmicAlg`, `isMinOn_costWithSum_univ_iff_eq_precondAlg`, `replaceBlock`, `bcdBlockUpdate`, `isMinOn_costWithSum_replaceBlock_iff`, `costWithSum_replaceBlock_bcdBlockUpdate_lt`, `forall_bcdBlockUpdate_eq_iff_eq_cosmicAlg` |

See `## Formalization Notes` for four groups of minor statement and notation discrepancies noted during formalization of `arXiv:2112.04355v2`.

# Efficient Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, preconditioner constructions, spectral clustering
and preconditioned conjugate gradient (PCG) finite-termination theorems, sparse-kernel flop models,
and conditioning/speedup summary metrics of **Karim and Solomonik (2022)** (`arXiv:2104.12916`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source formalized: Samah Karim and Edgar Solomonik, *"Efficient Preconditioners for Interior Point
Methods via a New Schur Complement-Based Strategy"*, `arXiv:2104.12916` (DOI:
`10.1137/21m1416552`, *SIAM Journal on Matrix Analysis and Applications*, 2022; staged source in
the source archive).

During formalization, four minor sign, residual-notation, and boundary-hypothesis discrepancies
were identified in the compiled LaTeX source of `arXiv:2104.12916`. None of these affect the
paper's core algorithmic conclusions for primal-dual interior point methods (where $D^{(k)} =
V^{-1} S$ has strictly positive diagonal entries and Corollaries 4.4 and 4.6 rely only on upper
bounds on the number of non-unit eigenvalues). Each item below cites the compiled source location,
records a compiling Lean 4 counterexample on genuine interior-point data satisfying the paper's
standing assumptions, and identifies the repaired Lean theorem.

---

### 1. Sign of the $(1,1)$ Primal Block $G^{(k)}$ in Section 3 (`other-preconditioners.tex`, lines 19--22)

- **Source location**: `other-preconditioners.tex`,
  Section 3.1, equation `` and lines 19--22 (`arXiv:2104.12916`).
- **Statement in source**: After writing the saddle-point system
  $\mathcal{A} = \begin{bmatrix} G^{(k)} & A^\top \\ A & 0 \end{bmatrix}$ with the assumption that
  "$G^{(k)} \in \mathbb{R}^{n \times n}$ is symmetric positive semi-definite", line 22 sets
  $G^{(k)} = -\bigl(H + C^\top (D^{(k)})^{-1} C\bigr)$, and Section 3.2 (equation
  ``, lines 78--86) forms the Rees--Greif augmented Lagrangian preconditioner
  $P_{\mathrm{RG}} = \mathrm{diag}(G^{(k)} + A^\top W^{-1} A, W)$ and states that $P_{\mathrm{RG}}$
  is symmetric positive definite.
- **Note**: Under the paper's standing assumptions $H \succ 0$ and $D^{(k)} \succ 0$,
  $H + C^\top (D^{(k)})^{-1} C$ is symmetric positive definite, so
  $-\bigl(H + C^\top (D^{(k)})^{-1} C\bigr)$ is negative definite rather than positive
  semidefinite, and $-(H + C^\top (D^{(k)})^{-1} C) + A^\top W^{-1} A$ can be singular for a valid
  SPD weight matrix $W \succ 0$. Negating the first block row of `augMatrix` (replacing
  $\Delta \lambda$ by $-\Delta \lambda$) yields the positive-definite $(1,1)$ block
  $G^{(k)} = H + C^\top (D^{(k)})^{-1} C \succ 0$, matching the convention used later in
  `introduction.tex` (line 149) and `performance-analysis.tex` (line 137).
- **Lean counterexample**:
  `Papers.arxiv_2104_12916.exists_other_preconditioners_sign_counterexample`
  (`Papers/arxiv_2104_12916/InequalityReducedSystem.lean`) exhibits `H : Matrix (Fin 2) (Fin 2) ℝ`
  with `H.PosDef`, `A : Matrix (Fin 1) (Fin 2) ℝ` with `A.HasFullRowRank`, `C = 1`, strictly
  positive interior-point vectors `s, nu > 0`, and `W : Matrix (Fin 1) (Fin 1) ℝ` with `W.PosDef`
  such that `-(H + Cᵀ * (ipmDiagMatrix s nu)⁻¹ * C)` is not positive semidefinite and
  `Matrix.blockDiagALPrecond (-(H + Cᵀ * (ipmDiagMatrix s nu)⁻¹ * C)) A W` is not invertible.
- **Amended Lean statements**:
  `Papers.arxiv_2104_12916.ipmAugPosBlock`,
  `Papers.arxiv_2104_12916.posDef_ipmAugPosBlock`,
  `Papers.arxiv_2104_12916.augMatrix_mulVec_iff_posBlock_saddlePoint`,
  `Papers.arxiv_2104_12916.posDef_ipmReesGreifPrecond`, and
  `Papers.arxiv_2104_12916.eigenvalue_ipmReesGreifPrecond_mem`
  (`Papers/arxiv_2104_12916/InequalityReducedSystem.lean`).

---

### 2. Diagonal-Matrix Hypothesis $d_i \ne 0$ vs. $d_i > 0$ in Theorems 4.3 and 4.5 (`spectral-analysis.tex`, lines 92, 161, 168)

- **Source location**: `spectral-analysis.tex`,
  Theorem 4.3 (``, line 92) and Theorem 4.5 (``, lines 161 and 168)
  (`arXiv:2104.12916`).
- **Statement in source**: Both theorems state "Let $D \in \mathbb{R}^{m_2 \times m_2}$ be a
  diagonal matrix, $D = \mathrm{diag}(d_1, \dots, d_{m_2})$, where $d_i \ne 0$ for
  $i = 1, \dots, m_2$", and then form the real symmetric split-preconditioned matrices
  $P_L^{-1/2} K_F P_L^{-1/2}$ (with $P_L = D$) and $P_H^{-1/2} K_F P_H^{-1/2}$, asserting on line
  168 that $P_H = D + C H^{-1} C^\top$ is symmetric positive definite.
- **Note**: In the interior-point setting of Section 2.1, $D = V^{-1} S$ with $s > 0$ and
  $\nu > 0$, so $d_i = s_i / \nu_i > 0$ automatically holds. Under the standalone hypothesis
  $d_i \ne 0$ alone, however, negative entries $d_i < 0$ make $P_L = D$ indefinite (preventing a
  real symmetric square root $P_L^{-1/2}$) and can cancel $C H^{-1} C^\top$ so that
  $P_H = D + C H^{-1} C^\top$ becomes singular.
- **Lean counterexample**:
  `Papers.arxiv_2104_12916.exists_thm_nonzero_diag_counterexample`
  (`Papers/arxiv_2104_12916/SpectralAnalysis.lean`) constructs `H = 1 : Matrix (Fin 2) (Fin 2) ℝ`
  (`H.PosDef`), full-row-rank `A : Matrix (Fin 1) (Fin 2) ℝ`, `C = 1`, and `d = ![-1, 1]` with
  `∀ i, d i ≠ 0` for which `lowDofPrecond (Matrix.diagonal d)` is not positive semidefinite and
  `highDofPrecond H C (Matrix.diagonal d)` is singular (`¬ IsUnit ...`).
- **Amended Lean statements**:
  `Papers.arxiv_2104_12916.thm_lowDofPrecond_spectrum`,
  `Papers.arxiv_2104_12916.thm_lowDofPrecond_spectrum_diagonal`,
  `Papers.arxiv_2104_12916.thm_highDofPrecond_spectrum`, and
  `Papers.arxiv_2104_12916.thm_highDofPrecond_spectrum_diagonal`
  (`Papers/arxiv_2104_12916/SpectralAnalysis.lean`), formulated for `D.PosDef` (and specialized to
  `D = Matrix.diagonal d` with `∀ i, 0 < d i`).

---

### 3. Unit-Eigenvalue Multiplicity Lower Bound vs. Equality in Theorems 4.3(2) and 4.5(2) (`spectral-analysis.tex`, lines 106, 178)

- **Source location**: `spectral-analysis.tex`,
  Theorem 4.3(2) (``, line 106) and Theorem 4.5(2) (``, line 178)
  (`arXiv:2104.12916`).
- **Statement in source**: For arbitrary $C \in \mathbb{R}^{m_2 \times n}$, Theorem 4.3(2) states
  that $P_L^{-1/2} K_F P_L^{-1/2} = I + X$ has eigenvalue $1$ with multiplicity *equal to*
  $\max(0, m_2 - (n - m_1))$, and Theorem 4.5(2) states that $P_H^{-1/2} K_F P_H^{-1/2} = I - Y$
  has eigenvalue $1$ with multiplicity *equal to* $\max(0, m_2 - m_1)$.
- **Note**: Because $\mathrm{rank}(X) \le n - m_1$ and $\mathrm{rank}(Y) \le m_1$ are upper
  bounds for general $C \in \mathbb{R}^{m_2 \times n}$, the multiplicity of eigenvalue $1$
  ($m_2 - \mathrm{rank}(X)$ and $m_2 - \mathrm{rank}(Y)$ respectively) is in general **at least**
  $\max(0, m_2 - (n - m_1))$ and $\max(0, m_2 - m_1)$; it can be strictly larger when $C$ does not
  have full column rank (even when $C \ne 0$). Equality holds whenever $C$ has full column rank
  (`Function.Injective C.mulVec`, which covers nonnegativity bounds $C = I$ and two-sided box
  bounds $C = [I\;\;-I]^\top$). Because a higher multiplicity of $1$ only reduces the number of
  distinct eigenvalues, Corollaries 4.4 and 4.6 remain valid unconditionally for all $C$.
- **Lean counterexample**:
  `Papers.arxiv_2104_12916.exists_thm_rank_deficient_ineq_multiplicity_counterexample`
  (`Papers/arxiv_2104_12916/SpectralAnalysis.lean`) exhibits `Fin 3` / `Fin 1` / `Fin 3` IPM data
  with `H = 1` (`H.PosDef`), full-row-rank `A`, `s, nu > 0`, and nonzero
  `C = Matrix.diagonal ![0, 1, 0]` for which the unit-eigenvalue multiplicity under $P_L$ is
  $2 > 1 = m_2 - (n - m_1)$ and under $P_H$ is $3 > 2 = m_2 - m_1$.
- **Amended Lean statements**:
  `Papers.arxiv_2104_12916.thm_lowDofPrecond_spectrum` and
  `Papers.arxiv_2104_12916.thm_highDofPrecond_spectrum` establish the sharp lower bounds for
  arbitrary $C$, while
  `Papers.arxiv_2104_12916.thm_lowDofPrecond_unit_multiplicity_eq_of_injective` and
  `Papers.arxiv_2104_12916.thm_highDofPrecond_unit_multiplicity_eq_of_injective` establish exact
  equality whenever `Function.Injective C.mulVec` (`Papers/arxiv_2104_12916/SpectralAnalysis.lean`).

---

### 4. Condensed Residual Notation $r_a = r_i - D r_c$ in Section 5 (`performance-analysis.tex`, lines 91 and 159)

- **Source location**: `performance-analysis.tex`,
  Section 5.1 (line 91) and Section 5.2 (line 159) (`arXiv:2104.12916`).
- **Statement in source**: In discussing negligible diagonal vector operations during right-hand
  side updates, lines 91 and 159 write "$r_a = r_i - D r_c$", whereas Section 2.1
  (`augmented-kkt-preconditioning.tex`, line 36) defines the eliminated inequality residual as
  $r_a = r_i + V^{-1} r_c$ (with $D = V^{-1} S$).
- **Note**: Substituting $\Delta s = -V^{-1}(r_c + S \Delta \nu)$ (``) into
  $C \Delta x - \Delta s = -r_i$ gives $C \Delta x + V^{-1} S \Delta \nu = -(r_i + V^{-1} r_c)$, so
  the exact residual in the $3 \times 3$ first augmented system is $r_a = r_i + V^{-1} r_c$ rather
  than $r_i - D r_c$. (Since both involve only diagonal vector scaling, the flop cost models in
  Section 5 are unaffected because diagonal vector operations are omitted from leading-order sparse
  flop counts.)
- **Lean counterexample**:
  `Papers.arxiv_2104_12916.exists_ipmResidualA_formula_discrepancy_counterexample`
  (`Papers/arxiv_2104_12916/InequalityReducedSystem.lean`) exhibits `Fin 2` / `Fin 1` / `Fin 2` IPM
  data (`H.PosDef`, `A.HasFullRowRank`, `s, nu > 0`) and an exact symmetrized $4 \times 4$ Newton
  step satisfying `IsSymKKTNewtonStep` for which `ri - ipmDiagMatrix s nu *ᵥ rc ≠ ipmResidualA nu ri rc`
  and the $3 \times 3$ system fails when `ipmResidualA` is replaced by `ri - D *ᵥ rc`.
- **Amended Lean statements**:
  `Papers.arxiv_2104_12916.ipmResidualA` and
  `Papers.arxiv_2104_12916.isSymKKTNewtonStep_iff_firstAugMatrix`
  (`Papers/arxiv_2104_12916/KKTSystems.lean`), together with
  `Papers.arxiv_2104_12916.firstAugMatrix_mulVec_iff_ineqReducedMatrix`
  (`Papers/arxiv_2104_12916/InequalityReducedSystem.lean`).

## Source & Attribution

- **Title**: *Efficient Preconditioners for Interior Point Methods via a New Schur Complement-Based Strategy*
- **Author(s)**: Samah Karim, Edgar Solomonik
- **Copyright**: Copyright © 2022 Samah Karim, Edgar Solomonik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12916 (`arXiv:2104.12916v3`); DOI: https://doi.org/10.1137/21m1416552; SIAM Journal on Matrix Analysis and Applications (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical vs. empirical scope**:
  - **Formalized**: All mathematical formulations, block KKT reductions, saddle-point inertia and
    inverse identities, IPM constraint and Rees--Greif augmented Lagrangian preconditioners, the
    inequality-constraint reduced Schur complement $K_F$, low- and high-degree-of-freedom
    preconditioners $P_L$ and $P_H$ (including the diagonal-Hessian variant), Lemmas 4.1--4.2,
    Theorems 4.3 & 4.5, Corollaries 4.4 & 4.6 (both split and one-sided PCG exact termination),
    Table 1 spectral bounds, Figure 1 iteration-bound comparison, Section 5 sparse matrix kernel
    and seven-variant flop models (Tables 2 & 3), crossover inequalities, and Section 6 synthetic
    QP structure, primal regularization $H + \rho I$, geometric-mean conditioning / improvement
    ratios, and $\log_2$ relative speedup formulas.
  - **Empirical (not formalized)**: Floating-point numerical benchmark runs in Section 6 executed
    in Python 3.7 / SciPy 1.3.2 on randomly generated $64 \times 64$ synthetic problems and the
    Maros--Mészáros CUTEst test suite (`cutest-table.tex`, `cutest_cond_table.tex`, violin/heatmap
    plots).

## Section-to-Module Mapping

| Paper Section / Source File | Module | Key Formalized Content |
|:--- |:--- |:--- |
| §1, §2, §6.1 (`introduction.tex`, `quadratic-program.tex`, `results.tex`) | `Papers/arxiv_2104_12916/QPFormulation.lean` | Constrained convex QP (`qpGenObj`, `IsQPGenFeasible`, `IsQPGenOptimal`), unique minimizer under `H.PosDef` (`existsUnique_isQPGenOptimal_of_posDef`), simple & box bounds (`boxBoundMatrix`, `injective_boxBoundMatrix_mulVec`), Lagrangian Fréchet derivative (`hasFDerivAt_qpLagrangian`), KKT & slack equivalences (`IsQPGenKKT`, `IsQPGenSlackKKT`, `isQPGenOptimal_iff_exists_isQPGenKKT`), primal regularization (`posDef_add_smul_one_of_posSemidef`) |
| §2, §2.1, §6.1 (`quadratic-program.tex`, `augmented-kkt-preconditioning.tex`, `results.tex`) | `Papers/arxiv_2104_12916/KKTSystems.lean` | Duality measure (`dualityMeasure`), Newton residuals (`ipmResidualG/E/I/C`), diagonal scaling $D = V^{-1}S$ (`ipmDiagMatrix`, `posDef_ipmDiagMatrix`), $4 \times 4$ Newton step equivalences (`isNonsymKKTNewtonStep_iff_isSymKKTNewtonStep`), reduced KKT matrices $K, K_C, K_H, \hat{K}$ (`firstAugMatrix`, `augMatrix`, `normalEqMatrix`, `scaledFirstAugMatrix`), exact block eliminations and nonsingularity (`isUnit_firstAugMatrix`, `isUnit_augMatrix`, `posDef_normalEqMatrix`), synthetic QP witness |
| §3, §4.0, §4.1, §6.2 (`other-preconditioners.tex`, `schur-complement-preconditioning.tex`, `preconditioners.tex`, `results-cond.tex`) | `Papers/arxiv_2104_12916/InequalityReducedSystem.lean` | IPM constraint and Rees--Greif preconditioners (`ipmConstraintPrecond`, `ipmReesGreifPrecond`, `posDef_ipmReesGreifPrecond`, `eigenvalue_ipmReesGreifPrecond_mem`), invariant KKT subsystem $F$ (`kktSubsystem`, `posInertia_kktSubsystem`, `negInertia_kktSubsystem`, `kktSubsystem_inv_eq`), reduced system $K_F \Delta\nu = r_\nu$ (`ineqReducedMatrix`, `ineqReducedRhs`, `firstAugMatrix_mulVec_iff_ineqReducedMatrix`, `ineqReducedMatrix_eq_add_schurProj`, `posDef_ineqReducedMatrix`), preconditioners $P_L, P_H$ & diagonal-$H$ variant (`lowDofPrecond`, `highDofPrecond`, `highDofDiagPrecond`), conditioning metrics (`geomMeanOver`, `logb_ten_geomMeanOver`, `condImprovementRatio`) |
| §4.2, Table 1, Fig. 1 (`spectral-analysis.tex`, `introduction.tex`, `results.tex`) | `Papers/arxiv_2104_12916/SpectralAnalysis.lean` | Lemma 4.1 (`rank_schurProjHessian_le_card`), Lemma 4.2 (`card_le_finrank_ker_sub_schurProjHessian`, `rank_sub_schurProjHessian_le_dof`), split identities $I + X$ and $I - Y$ (`pcgPrecondMatrix_lowDofPrecond_eq_one_add`, `pcgPrecondMatrix_highDofPrecond_eq_one_sub`), Theorem 4.3 (`thm_lowDofPrecond_spectrum`, `thm_lowDofPrecond_unit_multiplicity_eq_of_injective`), Corollary 4.4 (`cor_pcg_lowDofPrecond_converges`), Theorem 4.5 (`thm_highDofPrecond_spectrum`, `thm_highDofPrecond_unit_multiplicity_eq_of_injective`), Corollary 4.6 (`cor_pcg_highDofPrecond_converges`), one-sided `minpoly` degree bounds, conditioning & Table 1 / Fig. 1 bounds, `Fin 3` IPM witness |
| §5.0 (`performance-analysis.tex`) | `Papers/arxiv_2104_12916/SparseKernelCosts.lean` | Sparse matrix flop kernels (`costFact`, `costTrsv`, `costSpmv`, `costSpmmTransLeft`, `costSpmmTransRight`, `costNorm`) on `Matrix.nnz`/`colNnz`/`rowNnz`, common RHS cost (`costRhs`), transpose symmetries, nonzero/dimension bounds, simple-bound (`C = 1`) evaluations |
| §5.1, §5.2, §6.3 (`performance-analysis.tex`, `results-cutest.tex`) | `Papers/arxiv_2104_12916/IPMVariantCosts.lean` | Seven IPM variant flop models (`costDKC`, `costUKC`, `costCPKC`, `costRGKC`, `costUKF`, `costPLKF`, `costPHKF`) and matrix specializations, Table 3 decompositions (`cost*_eq_table`), Cholesky & block-$LDL^\top$ factors (`IsCholeskyFactor`, `IsBlockLDLTFactor`), PCG bound monotonicity (`costPLKFMatrix_le_dof_bound`, `costPHKFMatrix_le_eqCard_bound`), crossover criteria (`costPHKF_lt_costPLKF_iff`, `costPLKF_lt_costDKC_of_fact_savings`), speedup metrics (`speedupVsDirectUnprecond`, `speedupSingleFactVsAlt`, `logb_two_speedupSingleFactVsAlt`) |

## Shared Mathematical Foundations Added to `PaperLib/`

Reusable, paper-independent numerical linear algebra prerequisites were formalized in five leaf
modules:

- `PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/SpectralTermination.lean`: distinct
  eigenvalue count of Hermitian matrices, minimal-polynomial degree identity, rank-perturbation
  multiplicity formulas, shift identities for $I \pm X$, and exact CG finite termination.
- `PaperLib/NumericalAnalysis/LinearAlgebra/Krylov/PreconditionedCG.lean`: similarity,
  spectrum, minimal-polynomial, Krylov-subspace, Galerkin orthogonality, and energy-norm
  variational equivalence between split ($P^{-1/2} A P^{-1/2}$) and one-sided ($P^{-1} A$) PCG,
  with exact low-rank perturbation termination bounds.
- `PaperLib/NumericalAnalysis/SaddlePoint/SchurProjection.lean`: symmetric indefinite
  $2 \times 2$ saddle-point block LDU inverse, Haynsworth inertia, and Schur-projected Hessian
  $\bar{H}_A = A^\top (A H^{-1} A^\top)^{-1} A$ idempotence, positive semidefiniteness, and exact
  nullspace/rank identities.
- `PaperLib/NumericalAnalysis/SaddlePoint/ConstraintPreconditioner.lean`: Keller--Gould--Wathen
  characteristic polynomial factorization, $2|m|$ unit-eigenvalue multiplicity bound, and reduced
  nullspace generalized eigenproblem for constraint-preconditioned saddle-point matrices.
- `PaperLib/NumericalAnalysis/SaddlePoint/BlockDiagonalPreconditioner.lean`: Rees--Greif
  augmented Lagrangian block-diagonal preconditioner positive definiteness, unit/$ -1$ eigenspace
  dimension bounds, and real/complex spectral enclosure in $\{1, -1\} \cup (-1, 0)$.

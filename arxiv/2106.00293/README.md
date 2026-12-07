# A Non-commutative Extension of Lee-Seung's Algorithm for Positive Semidefinite Factorizations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2106.00293v1` by Yong Sheng Soh and Antonios Varvitsiotis.

## Formalization Notes

**Paper**: Yong Sheng Soh and Antonios Varvitsiotis, *"A Non-commutative Extension of Lee-Seung's Algorithm for Positive Semidefinite Factorizations"*, `arXiv:2106.00293v1` (`https://arxiv.org/abs/2106.00293`).

---

### 1. Zero-Vector Boundary Case in Theorem 1 (``)

- **Source location**: `arXiv:2106.00293v1`, Section 3 (`sec_framework_CURRENT.tex`, Theorem 1 ``, lines 60–68, and proof line 105).
- **Source statement**: For a fixed vector $x \in \mathbb{R}_+^m$ (where $\mathbb{R}_+^m = [0, \infty)^m$ denotes entrywise nonnegative vectors throughout the paper; cf. `writeupv6.tex` line 22, `sec_intro_CURRENT.tex` lines 3, 136, and 156, and `sec_framework_CURRENT.tex` line 105) and fixed $r \times r$ positive definite matrices $A_1, \ldots, A_m$, Theorem 1 states that the objective $\|x - \mathcal{A}(B)\|_2^2$ is non-increasing under
  $$B_{\mathrm{new}} = W (\mathcal{A}^\top x) W, \qquad W = \big([\mathcal{A}^\top \mathcal{A}](B_{\mathrm{old}})\big)^{-1} \# B_{\mathrm{old}},$$
  and that if initialized with a positive definite matrix, the iterates remain positive definite (justified on line 105 by stating that when the $A_i$ and $B_{\mathrm{old}}$ are positive definite, $B_{\mathrm{new}}$ is also positive definite).
- **Boundary-case discrepancy**: At the boundary vector $x = 0 \in \mathbb{R}_+^m$ (for $r \ge 1$), the scaling matrix $W$ is well-defined and positive definite, objective decrease and positive-semidefinite preservation still hold, and the update immediately reaches the exact global minimizer $B_{\mathrm{new}} = 0$; however, $\mathcal{A}^\top 0 = \sum_{i=1}^m 0 \cdot A_i = 0$, so $B_{\mathrm{new}} = W (\mathcal{A}^\top 0) W = 0$ is positive semidefinite rather than positive definite. Conversely, whenever $x \in \mathbb{R}_+^m$ is nonzero ($x \ne 0$), at least one coordinate $x_{i_0} > 0$ contributes a positive definite summand $x_{i_0} A_{i_0}$ to $\mathcal{A}^\top x$, ensuring $\mathcal{A}^\top x \succ 0$ and $B_{\mathrm{new}} \succ 0$.
- **Lean counterexample**: `Papers.arxiv_2106_00293.not_posDef_mmuStep_zero_fin_two` in `Papers/arxiv_2106_00293/MMUAlgorithm.lean` exhibits two non-commuting $2 \times 2$ positive definite matrices `errataA 0`, `errataA 1` and a positive definite initial matrix `errataB` on `Fin 2` ($m = 2$, $r = 2$) with $x = 0 \in \mathbb{R}_+^2$, satisfying all hypotheses of Theorem 1 while `¬ (mmuStep errataA 0 errataB).PosDef`.
- **Amended Lean statements**:
  - Unconditional positive-semidefinite preservation and objective monotonicity for all $x \in \mathbb{R}_+^m$ (including $x = 0$): `Papers.arxiv_2106_00293.posSemidef_and_subproblemLoss_mmuStep_le` and `Papers.arxiv_2106_00293.mmuIter_posSemidef_and_antitone_of_nonneg`.
  - Necessary and sufficient condition for positive-definite preservation ($r \ge 1$): `Papers.arxiv_2106_00293.posDef_mmuStep_iff_ne_zero` (`(mmuStep A x B_old).PosDef ↔ x ≠ 0`).
  - Repaired positive-definite trajectory theorems: `Papers.arxiv_2106_00293.mmuIter_posDef_and_antitone_subproblemLoss` (for $x \in \mathbb{R}_+^m$ with $x \ne 0$, specialized to strictly positive $x$ in `Papers.arxiv_2106_00293.mmuIter_posDef_and_antitone_of_pos`) and, for Algorithm 1 (``), `Papers.arxiv_2106_00293.mmuAltIter_posDef_and_antitone_loss` (for entrywise nonnegative $X$ with no zero rows and no zero columns).

## Source & Attribution

- **Title**: *A Non-commutative Extension of Lee-Seung's Algorithm for Positive Semidefinite Factorizations*
- **Author(s)**: Yong Sheng Soh, Antonios Varvitsiotis
- **Copyright**: Copyright © 2021 Yong Sheng Soh, Antonios Varvitsiotis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.00293 (`arXiv:2106.00293v1`); arXiv `math.OC` (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2106_00293` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero custom axioms, zero external pillar axioms, and zero unproven conjecture hypotheses.

- **Formalized mathematical content**: All mathematical definitions, characterizations, lemmas, theorems, and analytical constructions in `arXiv:2106.00293v1` across Sections 1–5, Appendices A–B, and the analytical squared-distance matrix PSD factorization and spectral rank-one atom decomposition in Section 6.
- **Outside formal theorem scope**: The empirical Python experiments in Section 6 (500-iteration damped trajectories from 50 random normal initializations on a random vector in $\mathbb{R}^{20}$, and qualitative visual feature comparisons on the external $361 \times 2429$ CBCL Face Image Dataset) are numerical illustrations rather than mathematical theorems.

## Section-to-Module Mapping

| Paper Section (`arXiv:2106.00293v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §1 Introduction, §2 Problem Formulation & §6 Distance-Matrix / Spectral-Atom Constructions (`sec_intro_CURRENT.tex`, `sec_numexp.tex`) | `Papers/arxiv_2106_00293/Factorization.lean` | `PSDFactorization`, `psdRank`, `NMFFactorization`, `nmfRank`, `psdRank_le_nmfRank`, simultaneous diagonalization `hasNMFFactorization_of_commute_psdFactorization`, latent-cone equivalences `hasNMFFactorization_iff_exists_latentMap` & `hasPSDFactorization_iff_exists_latentMap`, spectral rank-one atom expansion `col_eq_sum_eigenvalues_smul_traceMeasurementMap_outerSelf`, Gouveia–Parrilo–Thomas PSD-lift construction `hasPSDLift_of_hasPSDFactorization_slackMatrix`, `BlockDiagPSDFactorization` & `blockDiagPSDRank`, `traceMeasurementMap` / `adjointMatrix` / `normalMatrix` / `subproblemLoss` / `psdFactorizationLoss`, and exact distance-matrix ranks `psdRank_sqDistMatrix_eq_two` (`= 2`) vs `nmfRank_sqDistMatrix_fin_three` (`= 3`) |
| §3 MM Framework, Matrix Geometric Mean & Appendix A Lemma 3 (`sec_framework_CURRENT.tex`, `sec_domination.tex` ``) | `Papers/arxiv_2106_00293/Domination.lean` | `IsMajorizerOn` descent & convergence lemmas, real `PosDef` interface around `TauCeti.geometricMean` (`geometricMean_eq_sqrt_sandwich`, Riccati uniqueness `existsUnique_posDef_mul_inv_mul`, `geometricMean_symm`, `inv_geometricMean`, `geometricMean_congruence_symm`, `geometricMean_eq_sqrt_mul_sqrt_of_commute`), von Neumann / Cauchy–Schwarz trace chain `sq_trace_mul_le_trace_sq_mul_trace_sq`, Lieb concavity `concaveOn_trace_mul_sqrt_mul_sqrt`, `domination_identity`, and Lemma 3 `domination_general` |
| §3 Matrix Multiplicative Update Algorithm, Theorem 1 & Algorithm 1 (`sec_framework_CURRENT.tex` ``, ``) | `Papers/arxiv_2106_00293/MMUAlgorithm.lean` | `mmuWeight`, Riccati cancellation `mmuWeight_mul_normalMatrix_mul_mmuWeight`, `mmuStep` & `mmuIter`, Fréchet gradient `hasGradientAt_subproblemLoss` & Taylor identity `subproblemLoss_taylor`, global domination `subproblemLoss_le_mmuAux` & unique symmetric minimization `isMinOn_mmuAux_symm` / `mmuAux_mmuStep_lt_of_ne`, unconditional PSD monotonicity `mmuIter_posSemidef_and_antitone_of_nonneg`, sharp `PosDef` characterization `posDef_mmuStep_iff_ne_zero`, amended Theorem 1 `mmuIter_posDef_and_antitone_subproblemLoss`, and alternating Algorithm 1 `mmuAltIter_posDef_and_antitone_loss` |
| §4 Fixed Points & KKT Conditions, Theorem 2 & Appendix B Lemma 4 (`sec_kkt_CURRENT.tex` ``, `sec_domination.tex` ``) | `Papers/arxiv_2106_00293/KKT.lean` | `IsSubproblemKKT`, `exists_isSubproblemKKT_iff_isMinOn_psdCone`, complementary slackness multiplier vanishing `eq_zero_of_posDef_of_trace_mul_eq_zero`, `IsPSDFactorizationDualKKT` & `IsPSDFactorizationKKT`, Lemma 4 `kkt_actualresult` (and `iff` characterization `mmuStep_eq_self_iff_adjointMatrix_eq_normalMatrix`), Theorem 2 `fixedpointsthm` (and `iff` characterization `mmuAltStep_eq_self_iff_isPSDFactorizationKKT`), and non-commutative $2 \times 2$ fixed-point witness `exists_noncomm_posDef_fixedPoint_and_kkt_fin_two` |
| §5 Block-Diagonal PSD & Lee–Seung NMF Recovery (`sec_nmf.tex` ``) | `Papers/arxiv_2106_00293/BlockDiagonal.lean` | Block-diagonal equivariance (`geometricMean_blockDiagonal`, `geometricMean_blockDiagonal'`, `mmuAltIter_blockDiagonal`, `blockDiagMMUAltIter_posDef_and_antitone_loss`) and diagonal reduction to Lee–Seung's NMF updates (`mmuStep_diagonal_eq_mul_inv_mul`, `mmuAltIter_diag`, `leeSeungAltIter_pos_and_antitone_nmfLoss`, `leeSeungAltIter_denom_pos`) |
| §5 Nonnegative Tensor PSD Factorizations & Intended-Domain Strict-Decrease Benchmark (`sec_nmf.tex` ``, ``, ``, ``) | `Papers/arxiv_2106_00293/Applications.lean` | Schur product closure (`posSemidef_hadamard`, `posDef_hadamard`), `TensorPSDFactorization` on `Hypermatrix n (Fin d) ℝ`, mode-3 slice reduction `tensorSubproblemLoss3_eq_subproblemLoss` & `tensorPSDLoss3_eq_sum_mode3`, 3-mode tensor MMU `tensorMMUAltIter3_posDef_and_antitone_loss`, and non-commutative $2 \times 2$ strict-decrease witness `exists_noncomm_posDef_strictDecrease_mmuAltStep_fin_two` |

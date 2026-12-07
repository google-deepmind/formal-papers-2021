# DN-ADMM: Distributed Newton ADMM for Multi-agent Optimization (`arXiv:2109.14243v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović, *DN-ADMM: Distributed Newton ADMM for Multi-agent Optimization* (`work.tex`, `arXiv:2109.14243v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović, *DN-ADMM: Distributed Newton ADMM for Multi-agent Optimization* (`work.tex`, `arXiv:2109.14243v1`).

### 1. Omitted Local Preconditioner $(D_t^{ii})^{-1}$ in Algorithm 1, Step 10

- **Compiled location**: `work.tex` (`arXiv:2109.14243v1`), Section III-B, Algorithm 1, Step 10 (line 276).
- **Statement in source**: Step 10 writes the inner Taylor-Newton direction recurrence at agent $i$ as
  $$u_t^i(k + 1) = (D_t^{ii})^{-1} h_t^i + \frac{1}{\mu} \sum_{j \in \mathcal{N}^i} \bigl(u_t^i(k) + u_t^j(k)\bigr).$$
- **Note**: Comparing with Eq. (18) (line 260),
  $$u_t(K) = D_t^{-1} \nabla_x \mathcal{L}_\mu + D_t^{-1} N u_t(K - 1),$$
  where $D_t = \mathrm{diag}(D_t^{11}, \dots, D_t^{nn})$ and $(N u)_i = \frac{1}{\mu} \sum_{j \in \mathcal{N}^i} (u^i + u^j)$, the neighbor-sum term in Step 10 must also be multiplied on the left by the local diagonal inverse $(D_t^{ii})^{-1}$. Without $(D_t^{ii})^{-1}$, the distributed update diverges from the compact DN-ADMM($K$) update (17b) (line 251) whenever $K \ge 1$.
- **Lean 4 counterexample**: `Papers.arxiv_2109_14243.counterexample_algorithm1_literal_step10` in [`Algorithm.lean`](Papers/arxiv_2109_14243/Algorithm.lean) constructs a connected 3-agent distributed LASSO instance on $P_3$ ($n = 3$, $d = 2$, $l = 0$, $\mu = 1$, $\varepsilon = 60$, $K = 1$, $m_f = M_f = 1$) satisfying all standing assumptions and proves that the literal Step 10 update (`distStepLiteral`) yields $(x_1^1)_0 = \frac{1}{64}$ whereas the compact update (`dnadmmStep`) yields $(x_1^1)_0 = \frac{1}{4160}$.
- **Formalization**: Restoring $(D_t^{ii})^{-1}$ in front of the neighbor sum (`distDirRepaired` and `distStep` in [`Algorithm.lean`](Papers/arxiv_2109_14243/Algorithm.lean)),
  $$u_t^i(k + 1) = (D_t^{ii})^{-1} \left(h_t^i + \frac{1}{\mu} \sum_{j \in \mathcal{N}^i} \bigl(u_t^i(k) + u_t^j(k)\bigr)\right),$$
  recovers exact algebraic agreement with Eqs. (18) and (17a)–(17d) for every $K \in \mathbb{N}$ and every iteration $t \in \mathbb{N}$ (`Papers.arxiv_2109_14243.distIter_eq_dnadmmIter`, `Papers.arxiv_2109_14243.distIter_zero_matches_dnadmmZeroIter`).

### 2. Omitted $\frac{2(n - 1)}{\mu^2 m_f}$ Term in the Theorem 1 Lower Bound on $\varepsilon$

- **Compiled location**: `work.tex` (`arXiv:2109.14243v1`), Section IV, Theorem 1 (Eq. (26), line 343).
- **Statement in source**: Theorem 1 chooses $\zeta \in \left(\frac{m_f + M_f}{2 m_f M_f}, \frac{\varepsilon}{\gamma^2}\right)$ and prescribes
  $$\varepsilon > \left[2 M_f + \frac{m_f + 2 M_f (n - 1)}{\mu m_f}\right]^2 \frac{m_f + M_f}{2 m_f M_f}.$$
- **Note**: In the error modulus $\gamma = 2 M_f + \frac{1}{\mu} + \left(M_f + \varepsilon + \frac{1 + 2(n - 1)}{\mu}\right) \rho^{K+1}$ (Eq. (24), line 334), upper-bounding the $K = 0$ product $\left(M_f + \varepsilon + \frac{1 + 2(n - 1)}{\mu}\right) \frac{2(n - 1)}{\mu(m_f + \varepsilon) + 2(n - 1)}$ by $\frac{2 M_f(n - 1)}{\mu m_f}$ drops the $+1$ numerator term in $\frac{1 + 2(n - 1)}{\mu}$. While valid when $M_f - m_f$ is sufficiently large, when $m_f = M_f$ that $+1$ contributes an unabsorbed $\frac{2(n - 1)}{\mu^2 m_f}$, so $\varepsilon$ can exceed the stated threshold while $\frac{\varepsilon}{\gamma^2} < \frac{m_f + M_f}{2 m_f M_f}$, leaving no valid choice of $\zeta$. (Theorem 1 itself remains valid as stated because $\zeta \in \left(\frac{m_f + M_f}{2 m_f M_f}, \frac{\varepsilon}{\gamma^2}\right)$ is an explicit hypothesis.)
- **Lean 4 counterexample**: `Papers.arxiv_2109_14243.counterexample_eps_threshold_empty_zeta` in [`LinearConvergence.lean`](Papers/arxiv_2109_14243/LinearConvergence.lean) exhibits a connected 2-agent LASSO instance on $P_2$ ($n = 2$, $d = 1$, $m_f = M_f = 1$, $\mu = 1000$, $K = 0$, $\varepsilon = 4.01201$) satisfying all standing assumptions and $\varepsilon > \mathrm{dnadmmEpsLowerBound}\ 2\ 1000\ 1\ 1 = 4.012009$, yet $\frac{\varepsilon}{\gamma^2} < 1 = \frac{m_f + M_f}{2 m_f M_f}$, so the open interval for $\zeta$ is empty.
- **Formalization**: Including $+\frac{2(n - 1)}{\mu^2 m_f}$ inside the bracket (`Papers.arxiv_2109_14243.dnadmmEpsRepairedLowerBound` in [`LinearConvergence.lean`](Papers/arxiv_2109_14243/LinearConvergence.lean)),
  $$\varepsilon > \left[2 M_f + \frac{m_f + 2 M_f (n - 1)}{\mu m_f} + \frac{2(n - 1)}{\mu^2 m_f}\right]^2 \frac{m_f + M_f}{2 m_f M_f},$$
  guarantees $\gamma^2 \frac{m_f + M_f}{2 m_f M_f} < \varepsilon$ for all $n \ge 1$, $0 < m_f \le M_f$, $\mu > 0$, and $K \ge 0$, ensuring existence of $\zeta$ and $\delta > 0$ (`Papers.arxiv_2109_14243.exists_zeta_and_delta_of_repaired_eps`, `Papers.arxiv_2109_14243.dnadmmZeroIter_lyapunovNormSq_le_of_repaired_eps`).

## Source & Attribution

- **Title**: *DN-ADMM: Distributed Newton ADMM for Multi-agent Optimization*
- **Author(s)**: Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović
- **Copyright**: Copyright © 2021 Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.14243 (`arXiv:2109.14243v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, assumption, lemma, distributed algorithm, and convergence theorem in `work.tex` (`arXiv:2109.14243v1`) is formalized and proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Section V (`work.tex`, lines 479–485) presents empirical simulation plots on the LIBSVM `space_ga` and UCI `CCPP` LASSO datasets; those empirical plots are not mathematical theorems, while the distributed LASSO objective formulation (`lassoLocalCost` and `l1NormEReal`) is formalized and instantiated in concrete Lean witnesses.
- Two mathematical discrepancies identified in the compiled preprint (`Algorithm 1` Step 10 and the Theorem 1 lower threshold on $\varepsilon$) are documented with compiling Lean 4 counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

All declarations live in `namespace Papers.arxiv_2109_14243`:

| Module | Contents |
|:--- |:--- |
| [`ConvexPrelims.lean`](Papers/arxiv_2109_14243/ConvexPrelims.lean) | Second-order Euclidean calculus (`hessianOp`, `hessianMatrix`), bounded-Hessian strongly convex objectives (`HasBoundedHessianSingle`, `IsTwiceDiffBoundedHessian`), quadratic Taylor bounds, Nesterov co-coercivity (`nesterov_cocoercivity`), closed proper convex extended-real functionals (`IsClosedProperConvex`), proximal operator (`proxOp`), Moreau envelope (`moreauEnv`), indicator projection (`indicatorEReal`), $\ell_1$ soft-thresholding (`l1NormEReal`), and LASSO local quadratic objectives (`lassoLocalCost`). |
| [`NetworkModel.lean`](Papers/arxiv_2109_14243/NetworkModel.lean) | Undirected connected communication graph `G : SimpleGraph (Fin n)`, canonical edge orientation (`canonicalSrc`, `canonicalTgt`), signed and augmented incidence matrices (`signedIncMatrix`, `augIncMatrix`), Kronecker constraint matrix $B = [A, E^l]$ (`constraintB`), smallest positive eigenvalue $\lambda_{\min}(B^\top B)$ (`smallestPosEigBTB`), block coordinate projections (`agentBlock`, `edgeConcat`, `anchorBlock`, `embedAnchor`), and dual range characterization (`toEuclideanLin_constraintB_transpose_eq_embedAnchor_iff_of_connected`). |
| [`StackedObjective.lean`](Papers/arxiv_2109_14243/StackedObjective.lean) | Stacked smooth multi-agent objective $F(x) = \sum_{i=1}^n f^i(x^i)$ (`stackedSmoothCost`), global consensus objective (`globalObjective`), stacked nonsmooth regularizer $G(z) = g(\hat{z})$ (`stackedReg`), augmented Lagrangian $\mathcal{L}_\mu(x, z; y)$ (`augLagrangian`), smooth primal part (`augLagSmoothPart`), and anchor proximal characterization (`eq_proxOp_iff_forall_augLagrangian_embedAnchor_le`). |
| [`OptimalityKKT.lean`](Papers/arxiv_2109_14243/OptimalityKKT.lean) | Equivalence of global, consensus, and compact constrained formulations (`consensus_minimizer_iff_global_minimizer`), KKT system (`IsKKTSolution`), uniqueness of primal optima (`IsKKTSolution.primal_unique`), and existence and uniqueness of the canonical primal-dual KKT triple $(x_\star, \hat{z}_\star, y_\star)$ with $y_\star \in \mathrm{range}(B^\top)$ (`existsUnique_kktSolution_mem_range`). |
| [`HessianSplitting.lean`](Papers/arxiv_2109_14243/HessianSplitting.lean) | Regularized quadratic-model Hessian $H_t = \nabla^2 F(x_t) + \mu^{-1} B B^\top + \varepsilon I$ (`hessianH`), diagonal and off-diagonal Laplacian splitting (`lapDiag`, `lapOffDiag`), block-diagonal preconditioner $D_t \succ 0$ (`diagSplitD`), off-diagonal matrix $N \succeq 0$ (`offDiagSplitN`), exact identity $H_t = D_t - N$ (`hessianH_eq_diagSplitD_sub_offDiagSplitN`), and local per-agent diagonal blocks (`localDiagBlock`). |
| [`SpectralContraction.lean`](Papers/arxiv_2109_14243/SpectralContraction.lean) | Normalized splitting matrix $S_t = D_t^{-1/2} N D_t^{-1/2}$ (`normSplitS`), contraction modulus $\rho = \frac{2(n-1)}{\mu(m_f+\varepsilon)+2(n-1)} < 1$ (`splittingContractionBound`), **Lemma 1** (`spectralRadius_normSplitS_lt_one`, `l2_opNorm_normSplitS_le`), Neumann series (`hasSum_pow_normSplitS`), $K$-th order truncated inverse $\widehat{H}_t^{-1}(K)$ (`approxInvHessian`), and approximation error bound (`l2_opNorm_approxHessian_sub_hessianH_le_mul`). |
| [`Algorithm.lean`](Papers/arxiv_2109_14243/Algorithm.lean) | Compact DN-ADMM($K$) updates (`dnadmmThetaHat`, `dnadmmNextX`, `dnadmmNextZHat`, `dnadmmNextY`, `dnadmmStep`, `dnadmmIter`, `dnadmmZeroIter`), inner Taylor-Newton recurrence (`newtonDirSeq`), distributed per-agent **Algorithm 1** (`DistState`, `distGradH`, `distDirRepaired`, `distStep`, `distIter`, `distIter_zero_matches_dnadmmZeroIter`), **Lemma 2** (`dnadmmZeroIter_dual_mem_range`), **Lemma 3** (`anchorBlock_dnadmmIter_succ_mem_subdifferential`), **Lemma 4** (`dnadmmIter_grad_sub_add_dual_add_error_eq_zero`), **Lemma 5** (`dnadmmGamma`, `norm_dnadmmIterError_le`), and the Step 10 discrepancy witness (`counterexample_algorithm1_literal_step10`). |
| [`LinearConvergence.lean`](Papers/arxiv_2109_14243/LinearConvergence.lean) | $\mathcal{H}$-weighted Lyapunov metric (`lyapunovMetricMat`, `lyapunovNormSq`), contraction modulus $\delta$ (`dnadmmContractionDelta`), **Theorem 1** (`dnadmmStep_lyapunovNormSq_le`, `dnadmmIter_lyapunovNormSq_le`, `dnadmmZeroIter_lyapunovNormSq_le`, `distIter_zero_lyapunovNormSq_le`), sharp repaired $\varepsilon$ threshold (`dnadmmEpsRepairedLowerBound`, `dnadmmZeroIter_lyapunovNormSq_le_of_repaired_eps`), the $\varepsilon$-threshold counterexample (`counterexample_eps_threshold_empty_zeta`), and the non-vacuity convergence witness on $P_3$ (`pathGraph_three_convergence_witness`). |

## Paper-to-Lean Correspondence

| Paper Reference (`work.tex`) | Lean 4 Declaration(s) in `Papers.arxiv_2109_14243` |
|:--- |:--- |
| Global, consensus, and compact problems (Eqs. (1)–(3)) | `globalObjective`, `consensusObjective`, `stackedSmoothCost`, `stackedReg`, `constraintB`, `consensus_minimizer_iff_global_minimizer` |
| Assumption 1 (Eq. (4)) & co-coercivity (Eq. (28)) | `IsTwiceDiffBoundedHessian`, `HasBoundedHessianSingle.nesterov_cocoercivity`, `IsTwiceDiffBoundedHessian.hasBoundedHessianSingle_stacked` |
| Proximal operator & Moreau envelope (Eqs. (5)–(6)) | `proxOp`, `moreauEnv`, `eq_proxOp_iff_forall_le`, `lipschitzWith_proxOp`, `ae_differentiableAt_proxOp`, `proxOp_l1NormEReal_eq_sign_mul_max` |
| Augmented Lagrangian (Eqs. (7a)–(7c)) | `augLagrangian`, `augLagSmoothPart`, `augLagGradX`, `eq_proxOp_iff_forall_augLagrangian_embedAnchor_le` |
| Quadratic model, Hessian $H_t$, and splitting $H_t = D_t - N$ (Eqs. (8)–(10)) | `quadModelSmoothX`, `hessianH`, `localDiagBlock`, `diagSplitD`, `offDiagSplitN`, `hessianH_eq_diagSplitD_sub_offDiagSplitN` |
| **Lemma 1** (Eqs. (12)–(14)) | `splittingContractionBound`, `l2_opNorm_normSplitS_le`, `spectralRadius_normSplitS_lt_one` |
| Truncated inverse $\widehat{H}_t^{-1}(K)$ (Eq. (15)) & inner recurrence (Eq. (18)) | `approxInvHessian`, `hasSum_pow_normSplitS`, `newtonDirSeq`, `newtonDirSeq_eq_approxInvHessian` |
| DN-ADMM($K$) updates (Eqs. (17a)–(17d)) | `dnadmmThetaHat`, `dnadmmNextX`, `dnadmmNextZHat`, `dnadmmNextY`, `dnadmmStep`, `dnadmmIter`, `dnadmmZeroIter` |
| **Algorithm 1** (distributed per-agent updates) | `DistState`, `distGradH`, `distDirRepaired`, `distStep`, `distIter`, `distIter_zero_matches_dnadmmZeroIter` |
| KKT conditions (`KKTa`, `KKTb`, `KKTc`) & Assumption 2 (Eq. (19)) | `IsKKTSolution`, `IsClosedProperConvex`, `inner_sub_nonneg_of_mem_subdifferential` |
| **Lemma 2** (dual range invariance & unique $y_\star \in \mathrm{range}(B^\top)$) | `dnadmmZeroIter_dual_mem_range`, `existsUnique_kktSolution_mem_range`, `optimalDualY_spec` |
| **Lemma 3** (Eq. (20)) | `anchorBlock_dnadmmNextY_mem_subdifferential`, `anchorBlock_dnadmmIter_succ_mem_subdifferential` |
| **Lemma 4** (Eqs. (21)–(22)) | `dnadmmError`, `grad_sub_add_dual_add_dnadmmError_eq_zero`, `dnadmmIter_grad_sub_add_dual_add_error_eq_zero` |
| **Lemma 5** (Eqs. (23)–(24)) | `dnadmmGamma`, `dnadmmGamma_pos`, `dnadmmGamma_antitone`, `norm_dnadmmError_le`, `norm_dnadmmIterError_le` |
| **Theorem 1** (Eqs. (25)–(27)) | `lyapunovNormSq`, `dnadmmContractionDelta`, `dnadmmContractionDelta_pos`, `dnadmmStep_lyapunovNormSq_le`, `dnadmmZeroIter_lyapunovNormSq_le`, `distIter_zero_lyapunovNormSq_le` |
| Distributed LASSO formulation (Section V) | `lassoLocalCost`, `isTwiceDiffBoundedHessian_lassoLocalCost`, `l1NormEReal`, `pathGraph_three_convergence_witness` |

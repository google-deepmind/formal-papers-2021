# Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance Constraint (`arXiv:2109.00779v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three discrepancies identified in `arXiv:2109.00779v1` (Xiang Liu, Tianyao Huang,
and Yimin Liu, *Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit
Covariance Constraint*), together with the machine-checked counterexamples and amended statements
in `namespace Papers.arxiv_2109_00779` proved under standard Lean axioms.

---

### 1. Appendix B (Eq. (62)): Weighted Simplex Threshold Formula

- **Compiled source statement (`arXiv:2109.00779v1`, Appendix B, Eqs. (59)–(62))**:
  Appendix B solves the Euclidean projection onto the weighted simplex
  $\Omega_1 = \{\bm{x} \in \mathbb{R}^K \mid \bm{x} \ge 0,\; \bm{s}^T \bm{x} = 1\}$ (Eq. (59)),
  where $s_k = \sqrt{[\bm{H} \bm{R}_o \bm{H}^H]_{k,k} + 1} > 0$. From the KKT system Eqs. (60)–(61),
  Eq. (61) correctly derives $x_k = \max(d_k - v s_k, 0)$ and sorts the ratios
  $d_1 / s_1 \le \cdots \le d_K / s_K$, but Eq. (62) writes the candidate
  multiplier for active tail $\{k, \dots, K\}$ as
  $$v = \frac{\sum_{i = k}^K d_i - 1}{\sum_{i = k}^K s_i},$$
  which omits the weights $s_i$ in $\sum_{i = k}^K s_i x_i = \sum_{i = k}^K s_i d_i - v \sum_{i = k}^K s_i^2 = 1$
  (conflating the weighted constraint $\bm{s}^T \bm{x} = 1$ with the unweighted simplex $\bm{1}^T \bm{x} = 1$).
- **Machine-checked counterexample**:
  `Papers.arxiv_2109_00779.erratum_appendixB_v_counterexample` (`SimplexProjections.lean`)
  instantiates $M = K = 2$, $\bm{H} = \bm{I}_2$, $\bm{R}_o = 3 \bm{I}_2 \succ 0$ (so $s_1 = s_2 = 2$
  satisfies the paper's standing definition $s_k = \sqrt{[\bm{H}\bm{R}_o\bm{H}^H]_{k,k} + 1}$), and
  sorted input $\bm{d} = (1, 2)$ ($d_1 / s_1 = 1 / 2 \le 1 = d_2 / s_2$). Eq. (62)
  (`paperAppendixBV`) gives $v = 1 / 2 \not< d_1 / s_1$ at $k = 1$ and selects $k = 2$ with
  $v = 1 / 2 \in [d_1 / s_1, d_2 / s_2)$, yielding
  $\bm{x} = (0, 1)$ with $\bm{s}^T \bm{x} = 2 \ne 1$, so $\bm{x} \notin \Omega_1(\bm{s})$.
- **Formalized statement**:
  Replacing Eq. (62) by the weighted formula
  $$v_k = \frac{\sum_{i = k}^K s_i d_i - 1}{\sum_{i = k}^K s_i^2}$$
  (`repairedThresholdV`) yields the unique active index and exact Euclidean projection onto
  $\Omega_1(\bm{s})$, proved in `thresholdCand_repairedThresholdV_eq_projOmega1` and
  `existsUnique_repairedThresholdV_projOmega1` (`SimplexProjections.lean`).

---

### 2. Section IV-B.3: Quasiconvexity vs. Convexity of the Inner Optimal Value $\gamma_o(\bm{Y})$

- **Compiled source statement (`arXiv:2109.00779v1`, Section IV-B.3)**:
  Writing $\gamma_o(\bm{Y})$ for the optimal value of the inner problem Eq. (29), Section
  IV-B.3 remarks: *"We observe that, when $\bm{Y} \succ 0$, $\gamma_o(\bm{Y})$ is a
  convex and differential function. Therefore, Eq. (31) can be solved via
  gradient projection."*
- **Machine-checked counterexample**:
  `Papers.arxiv_2109_00779.erratum_sec4_gamma_o_not_convex_counterexample` (`DPCInnerSolver.lean`)
  constructs a $K = 10$, $r = 2$ instance with nonzero effective channel vectors $\bm{u}_1, \dots, \bm{u}_{10} \in \mathbb{C}^2$
  having positive definite Gram matrix $\sum_{k=1}^{10} \bm{u}_k \bm{u}_k^H \succ 0$ and two strictly
  feasible matrices $\bm{Y}_1 = \mathrm{diag}(5/12, 7/12)$ and $\bm{Y}_2 = \mathrm{diag}(5/8, 3/8)$
  in $\Omega_2(2) \cap \{\bm{Y} \succ 0\}$ for which
  $$\frac{1}{2}\gamma_o(\bm{Y}_1) + \frac{1}{2}\gamma_o(\bm{Y}_2) < \frac{7999}{1000} < \gamma_o\!\left(\frac{1}{2}\bm{Y}_1 + \frac{1}{2}\bm{Y}_2\right),$$
  showing that literal midpoint convexity of $\gamma_o(\bm{Y})$ does not hold for general $K$.
- **Amended properties (preserving all algorithmic and optimality results of Section IV-B)**:
  For every $K \ge 1$ and $\bm{Y} \succ 0$:
  1. $\gamma_o(\bm{Y})$ is $C^2$ smooth and Fréchet differentiable with exact gradient Eq. (34)
     (`contDiffAt_dpcInnerOptVal`, `hasFDerivAt_dpcInnerOptVal` in `DPCOuterGradient.lean`).
  2. $\gamma_o(\bm{Y})$ is convex when $K = 1$ (`convexOn_dpcInnerOptVal_posDef_fin_one`) and
     **quasiconvex** on $\{\bm{Y} \succ 0\}$ for every $K \ge 1$ (`quasiconvexOn_dpcInnerOptVal_posDef`
     in `DPCInnerSolver.lean`, deduced from concavity of the forward parameter sum
     `concaveOn_sum_dpcForwardParam_posDef`).
  3. Because $\nabla \gamma_o(\bm{Y}) = -(\sum_k a_k)^{-1} \bm{F}_u \bm{F}_u^H$, every interior
     projected-gradient fixed point $\bm{Y}^* \in \Omega_2(r) \cap \{\bm{Y} \succ 0\}$ of Section
     IV-B.4 is still a **global minimizer** of $\gamma_o$ over $\Omega_2(r)$ and recovers an exact
     globally optimal primal precoder (`isMinOn_dpcInnerOptVal_iff_dpcOuterStep_eq_self` and
     `recover_optimal_dpc_of_dual_min` in `DPCPrimalRecovery.lean`).

---

### 3. Section V-A.2: Swapped Convexity and Concavity of $g(\bm{Y}, \bm{d})$

- **Compiled source statement (`arXiv:2109.00779v1`, Section V-A.2, Eq. (45))**:
  For the dual MAC sum-rate minimax problem Eq. (45),
  $$\min_{\bm{Y} \in \Omega_2,\, \bm{Y} \succ 0}\; \max_{\bm{d} \ge 0,\; \sum_{k=1}^K d_k = 1}\; g(\bm{Y}, \bm{d}), \qquad g(\bm{Y}, \bm{d}) = \log\!\left|\bm{Y} + \sum_{k=1}^K d_k \bm{u}_k \bm{u}_k^H\right| - \log|\bm{Y}|,$$
  Section V-A.2 states that the objective function *"is convex in $\bm{d}$ and is concave in $\bm{Y}$"*,
  inadvertently swapping the two arguments of the $\min_{\bm{Y}} \max_{\bm{d}}$ saddle problem.
- **Machine-checked counterexample**:
  `Papers.arxiv_2109_00779.erratum_sec5_g_convex_concave_counterexample` (`DPCSumRate.lean`)
  exhibits for $r = K = 1$ and $u_1 = 1$ that $d \mapsto g(1, d) = \log(1 + d)$ strictly violates
  convexity between $d_1 = 0$ and $d_2 = 2$, while $Y \mapsto g(Y, 1) = \log(Y + 1) - \log Y$
  strictly violates concavity between $Y_1 = 1$ and $Y_2 = 3$.
- **Formalized statement**:
  For every $\bm{Y} \succ 0$, $\bm{d} \mapsto g(\bm{Y}, \bm{d})$ is **concave** on $\{\bm{d} \ge 0\}$
  (`concaveOn_macRateObj_right`), and for every $\bm{d} \ge 0$, $\bm{Y} \mapsto g(\bm{Y}, \bm{d})$
  is **convex** on $\{\bm{Y} \succ 0\}$ (`convexOn_macRateObj_left` in `DPCSumRate.lean`), matching
  the $\min_{\bm{Y}} \max_{\bm{d}}$ saddle-point structure used in Appendix F
  (`theorem1_appendixF_kkt_and_saddle` and `macRateObj_minimax_eq_satoReducedOpt` in
  `DPCSumRateOpt.lean`).

---

### Typographical Note in Intermediate Derivation

- **Appendix D (Eq. (66b), `arXiv:2109.00779v1`)**:
  The intermediate differential display prints $\sum_{i < k} \mathrm{d} d_i \bm{u}_k \bm{u}_k^H$ in
  place of $\sum_{i < k} \mathrm{d} d_i \bm{u}_i \bm{u}_i^H$, whereas the immediately following
  matrix equation Eq. (67) and outer gradient formula Eq. (34) already use the
  intended $\bm{u}_i$ indices from Eq. (33) (`hasFDerivAt_dpcInnerOptVal` in
  `DPCOuterGradient.lean`).

## Source & Attribution

- **Title**: *Transmit Design for Joint MIMO Radar and Multiuser Communications with Transmit Covariance Constraint*
- **Author(s)**: Xiang Liu, Tianyao Huang, Yimin Liu
- **Copyright**: Copyright © 2021 Xiang Liu, Tianyao Huang, Yimin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00779 (`arXiv:2109.00779v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, optimization formulations, duality theorems,
iterative fixed-point and projected-gradient characterizations, primal waveform recovery formulas,
and Theorem 1 / Sato upper-bound results of `arXiv:2109.00779v1` (Sections II–V and Appendices A–F;
Section VI consists solely of numerical simulation plots).

- **Namespace**: All declarations reside in `namespace Papers.arxiv_2109_00779` across the 11 modules
  in `Papers/arxiv_2109_00779/`.
- **Source notes**: Minor discrepancies in three compiled passages of `arXiv:2109.00779v1`
  (Appendix B Eq. (62), Section IV-B.3, and Section V-A.2) are documented
  with machine-checked counterexamples and amended formulations in `## Formalization Notes`.

## Module Structure

| Module | Paper Section(s) | Summary of Formalized Results |
|:--- |:--- |:--- |
| `SimplexProjections.lean` | Appendices B, E | Weighted simplex $\Omega_1(\bm{s})$ projection `projOmega1`, KKT equivalence, repaired sorting-and-scan threshold `repairedThresholdV` (+ `erratum_appendixB_v_counterexample`), and unit-trace PSD cone $\Omega_2(r)$ spectral Frobenius projection `projOmega2`. |
| `SignalModel.lean` | Section II | Joint MIMO radar–communications signal model (`transmitSignal`, `channelOutput`), sample-covariance expectation identity under independence (`expected_sample_covariance_eq_of_indepFun`), transmit covariance constraint `covConstraint`, Schur-complement waveform recovery (`recoverWc`, `recoverWr`), TBF and DPC SINR/sum-rate reformulations (`sSup_tbf_eq*`, `sSup_dpc_eq*`), `SpectralDecomposition`, and ZF-DPC Cholesky precoding (`zfDpc_cholesky_properties`). |
| `BeamformingSINR.lean` | Sections III-A–III-B, Appendix A | Conic reformulations `tbfP1Feasible`–`tbfP3Feasible`, trace-norm / spectral square-root dual objective `tbfDualObj`, and Sion minimax strong duality (`strong_duality_tbf_endToEnd`). |
| `BeamformingRecovery.lean` | Section III-B | Fréchet derivative `hasFDerivAt_tbfDualObj` (`tbfDualGrad`), projected-gradient iterations (`tbfDualProjIter`, `tbfDualLineIter`), variational fixed-point characterization (`isLeast_tbfDualObj_iff_tbfDualStepDir_eq_self`), primal beamforming recovery (`recover_optimal_tbf_of_dual_min`), and `Fin 2` witness. |
| `DPCSINRBalancing.lean` | Section IV-A | DPC conic power minimization (`dpcPowerPrimalOpt`, `dpcPowerReducedOpt`, `dpcPowerReducedSOCFeasible`), backward interference linear solver (`exists_dpcBackwardCols`), strict monotonicity in target SINR (`strictMonoOn_dpcPowerPrimalOpt`), and bisection attainment (`exists_isGreatest_dpcBalancing`, `sSup_dpc_worstSINR_eq_gammaStar`). |
| `DPCSINRDuality.lean` | Section IV-B.1, Appendix C | Power-minimization Lagrangian `dpcPowerLagrangian`, dual feasibility `dpcDualFeasible`, weak duality (`weakDuality_dpcPower`), and strong duality for both power minimization and DPC SINR balancing (`strongDuality_dpcPower`, `strongDuality_dpcBalancing`). |
| `DPCInnerSolver.lean` | Sections IV-B.2–IV-B.3 (Eqs. (29)–(30)) | Singular-direction index set `dpcSingularIndexSet` ($\mathcal{I}(\bm{Y})$), inner fixed-point map `dpcInnerFixedPointStep`, unique inner optimum `(dpcInnerOptVec, dpcInnerOptVal)` (`existsUnique_dpcInnerSolution`, `isLeast_dpcInnerOptVal`), concavity of forward parameters, quasiconvexity of $\gamma_o(\bm{Y})$ (`quasiconvexOn_dpcInnerOptVal_posDef`), $K = 1$ convexity, and `K = 10` midpoint-convexity counterexample (`erratum_sec4_gamma_o_not_convex_counterexample`). |
| `DPCOuterGradient.lean` | Section IV-B.3 (Eqs. (32)–(34)), Appendix D | Dual filter `dpcDualFilter`, lower-triangular sensitivity matrix `dpcSensitivityMat`, positive weight vector `dpcSensitivityWeight`, Hermitian outer gradient `dpcOuterGrad`, $C^2$ smoothness (`contDiffAt_dpcInnerOptVal`), and implicit-function Fréchet derivative (`hasFDerivAt_dpcInnerOptVal`). |
| `DPCPrimalRecovery.lean` | Sections IV-B.4–IV-B.5 (Eq. (36)) | Variational characterization of `projOmega2`, outer projected-gradient step and line-search iteration (`dpcOuterStep`, `dpcOuterIter`), global optimality of every interior projected-gradient stationary point (`isMinOn_dpcInnerOptVal_iff_dpcOuterStep_eq_self`), backward linear SINR scale recovery (`dpcBalancingRecoverScales_sinr_eq`), end-to-end optimal DPC waveform recovery (`recover_optimal_dpc_of_dual_min`), and `Fin 2` witness. |
| `DPCSumRate.lean` | Section V-A | Dual uplink MAC SINR and MMSE receive filter (`macSINR_le_macMMSESINR`, `macSINR_macMMSEFilter_eq`), telescoping log-determinant identity (`sumRate_macMMSESINR_eq_macRateObj`), curvature (`concaveOn_macRateObj_right`, `convexOn_macRateObj_left`, `erratum_sec5_g_convex_concave_counterexample`), downlink–uplink rate-region duality (`achievable_gbc_iff_achievable_mac`), and KKT primal recovery (`recover_from_dpcSumRateKKT`). |
| `DPCSumRateOpt.lean` | Sections V-B–V-C (Theorem 1, Eq. (54)), Appendix F | Equivalent log-det convex minimization (`exists_isMinOn_satoReduced`), conic-Farkas proof of Theorem 1 (`exists_theorem1KKT_of_isMinOn`), Appendix F saddle-point KKT system and minimax equivalence (`theorem1_appendixF_kkt_and_saddle`, `macRateObj_minimax_eq_satoReducedOpt`), global DPC sum-rate attainment and optimal-value identity (`exists_isGreatest_dpcSumRate`, `dpcSumRatePrimalOpt_eq_satoReducedOpt`), Sato bound equivalence for nonsingular $\bm{R}_h$ (`satoFullEqOpt`, `satoFullOpt_eq_satoReducedOpt`), lower-triangular DoF rank bound (`card_diag_ne_zero_le_rank_of_isLowerTriangular`), and `Fin 2` witness. |

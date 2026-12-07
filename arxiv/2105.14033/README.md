# Formalization of `arXiv:2105.14033` (STRIDE)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *An inexact projected gradient method with rounding and lifting by nonlinear programming for solving rank-one semidefinite relaxation of polynomial optimization* (Yang–Liang–Carlone–Toh).

## Source & Attribution

- **Title**: *An inexact projected gradient method with rounding and lifting by nonlinear programming for solving rank-one semidefinite relaxation of polynomial optimization*
- **Author(s)**: Heng Yang, Ling Liang, Luca Carlone, Kim-Chuan Toh
- **Copyright**: Copyright © 2022 Heng Yang, Ling Liang, Luca Carlone, Kim-Chuan Toh (journal publication in *Mathematical Programming*, 2022-11-29; preprint copyright © 2021 the authors, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.14033 (`arXiv:2105.14033v2`, submitted 2021-05-28); published in *Mathematical Programming* (2022-11-29), DOI: https://doi.org/10.1007/s10107-022-01912-6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` documentation are an AI-generated mathematical formalization adapted from the source article and preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

All definitions, lemmas, propositions, theorems, and mathematical application models across the 8 paper modules in `Papers/arxiv_2105_14033/` and the 5 supporting reusable optimization library modules in `PaperLib/Optimization/` compile with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical coverage**: Sections 1–4, Appendices A–B (`proof-iPGM.tex`, `proof-theorem-lbfgs-new.tex`), and the mathematical formulations, relative suboptimality bounds, moment-matrix liftings, quaternion-to-binary equivalences, and rank-deficiency characterizations in Section 5 (`experiments.tex`).
- **Empirical experiments outside formal proof scope**: Section 5 empirical solver benchmarks (MATLAB R2020a / C implementations, `fmincon`, `Manopt`, `SDPT3`, `MOSEK`, `CDCS`, `SketchyCGAL`, `SDPNAL+`, `GNC` heuristic timings, random Gaussian/chi-square trials, and PASSTA / 3DMatch real-data runs) report runtime/accuracy measurements rather than mathematical theorems.
- **Source statement discrepancies and algorithmic safeguard (see `## Formalization Notes` below)**:
  1. **Dual-feasibility rate under $\sigma_k \ge c\sqrt{k}$** (Theorem 1, Theorem 2; `iPGM.tex:76-83`, `nlpacceleration.tex:54,61`): In general inexact iPGM / STRIDE, substituting $\sigma_k = c\sqrt{k}$ into $O(1/\sqrt{k\sigma_k})$ gives an $O(k^{-3/4})$ dual residual rate rather than $O(1/k)$ (`not_O_inv_k_of_inv_sqrt_mul_sqrt`). We formalize both the $O(1/k)$ primal/objective + $O(k^{-3/4})$ dual rates under $\sigma_k \ge c\sqrt{k}$ and exact $O(1/k)$ combined repairs under linear step-size growth $\sigma_k \ge c k$ or exact projections $\varepsilon_k = 0$.
  2. **Unclipped relative suboptimality lower bound** (Eq. (35); `experiments.tex:27-30`): When $\lambda_{\min}(C - \mathcal{A}^* y) > 0$ and $\mathrm{tr}(X) < M_b$, the unclipped bound $\langle b, y\rangle + M_b \lambda_{\min}(C - \mathcal{A}^* y)$ can strictly exceed the optimal primal value (`eq_relsubopt_lower_bound_counterexample`, `q4s_finTwo_rawSuboptLowerBound_counterexample`). Clipping to $\min\{\lambda_{\min}(C - \mathcal{A}^* y), 0\}$ yields a universally valid lower bound (`repairedSuboptLowerBound_le_inner`), and the unclipped formula holds whenever $\mathrm{tr}(X) = M_b$.
  3. **Curvature-skipping safeguard in modified L-BFGS** (Algorithm 5, Step 3 / Theorem 5; `alg-lbfgs-new.tex:35`): Algorithm 5 writes an unconditional two-loop inverse BFGS update, whereas a $C^{1,1}$ convex objective $\phi$ does not guarantee positive curvature $\langle w^k, u^k \rangle > 0$. The formalization applies the curvature-skipping safeguard $0 < \langle w^k, u^k \rangle$ via `PaperLib.Optimization.FirstOrder.SafeguardedLBFGS.guardedInvBfgsStepOp`, preserving positive semidefiniteness without weakening Theorem 5.

## Formalization Notes

Reference source: Heng Yang, Ling Liang, Luca Carlone, and Kim-Chuan Toh, *An inexact projected gradient method with rounding and lifting by nonlinear programming for solving rank-one semidefinite relaxation of polynomial optimization*, `arXiv:2105.14033` (published in *Mathematical Programming*, 2022; DOI: `https://doi.org/10.1007/s10107-022-01912-6`).

### 1. Statement Discrepancies (Formalized Counterexamples and Sharp Repairs)

#### 1.1 Dual-feasibility rate under $\sigma_k \ge c\sqrt{k}$ (Theorem 1, Theorem 2, Algorithm 2; `iPGM.tex:76-83`, `nlpacceleration.tex:54,61`)

- **Compiled statement**:
  - Theorem 1 (`iPGM.tex:76-83`) establishes
    $$\|\mathcal{A}^* y^k + S^k - C\| \le O\!\left(\frac{1}{\sqrt{k \sigma_k}}\right)$$
    and then states: *"In particular, if one chooses $\sigma_k \ge O(\sqrt{k}) > 0$ for all $k \ge 1$, then we have $\max\{|\langle C, X^k - X^\star\rangle|, \|\mathcal{A}(X^k) - b\|, \|\mathcal{A}^* y^k + S^k - C\|\} \le O(1/k)$."*
  - Theorem 2 (`nlpacceleration.tex:54,61`) likewise states $O(1/k)$ convergence for Algorithm 2 under $\sigma_k \ge O(\sqrt{k})$ by invoking Theorem 1.
- **Discrepancy**: Substituting $\sigma_k = c \sqrt{k}$ directly into $1 / \sqrt{k \sigma_k}$ yields $(c k^{3/2})^{-1/2} = c^{-1/2} k^{-3/4}$, which decays as $O(k^{-3/4})$ rather than $O(1/k)$. Proved under standard Lean axioms in `Papers.arxiv_2105_14033.not_O_inv_k_of_inv_sqrt_mul_sqrt` (`Papers/arxiv_2105_14033/IPGM.lean`).
- **Formalized repairs**:
  1. **Exact rates under $\sigma_k \ge c \sqrt{k}$ (`c > 0`)**: Objective gap and primal feasibility decay at rate $O(1/k)$ while the dual residual decays at rate $O(k^{-3/4})$, formalized in `Papers.arxiv_2105_14033.thm_iPGM_sqrt_stepsize_rates` (`IPGM.lean`) and `Papers.arxiv_2105_14033.thm_ipgmnlp_sqrt_stepsize` (`STRIDE.lean`).
  2. **Combined $O(1/k)$ rate under linear step-size growth $\sigma_k \ge c k$ (`c > 0`)**: The $O(1/\sqrt{k \sigma_k})$ bound directly yields $O(1/k)$ for all three residuals, formalized in `Papers.arxiv_2105_14033.thm_iPGM_linear_stepsize_O_inv_k` (`IPGM.lean`) and `Papers.arxiv_2105_14033.thm_ipgmnlp_linear_stepsize_O_inv_k` (`STRIDE.lean`).
  3. **Combined $O(1/k)$ rate under $\sigma_k \ge c \sqrt{k}$ with exact projections ($\varepsilon_k = 0$)**: Weighting the descent/optimality telescoping sum by $\sum_{j=1}^k \sigma_j$ yields $O(k^{-3/2})$ objective decay and an $O(1/k)$ dual residual rate without bounded dual iterates, formalized in `Papers.arxiv_2105_14033.thm_iPGM_sqrt_stepsize_exact_O_inv_k` (`IPGM.lean`) and `Papers.arxiv_2105_14033.thm_ipgmnlp_sqrt_stepsize_exact_O_inv_k` (`STRIDE.lean`).

#### 1.2 Unclipped eigenvalue lower bound in Eq. (35) (`experiments.tex:27-30`, `98-104`)

- **Compiled statement**: Eq. (35) (`experiments.tex:27-30`) defines the relative suboptimality gap using $\langle b, y\rangle + M_b \lambda_{\min}(C - \mathcal{A}^* y)$ where $M_b \ge \mathrm{tr}(X)$, and writes $p(\hat{x}) \ge p^\star \ge \langle b, y\rangle + M_b \lambda_{\min}(C - \mathcal{A}^* y)$.
- **Discrepancy**: While $\lambda_{\min}(C - \mathcal{A}^* y)\,\mathrm{tr}(X) \le \langle C - \mathcal{A}^* y, X\rangle = \langle C, X\rangle - \langle b, y\rangle$ holds for every $X \in \mathcal{F}_{\mathrm{P}}$, replacing $\mathrm{tr}(X)$ by the upper bound $M_b \ge \mathrm{tr}(X)$ reverses the inequality whenever $\lambda_{\min}(C - \mathcal{A}^* y) > 0$ and $\mathrm{tr}(X) < M_b$. Even under surjective $\mathcal{A}$, primal and dual Slater conditions, dual feasibility of $y$, and exact KKT optimality, the unclipped expression $\langle b, y\rangle + M_b \lambda_{\min}(C - \mathcal{A}^* y)$ can strictly exceed $\langle C, X^\star\rangle = p^\star$. Counterexamples under standard Lean axioms are proved in:
  - `Papers.arxiv_2105_14033.eq_relsubopt_lower_bound_counterexample` (`Papers/arxiv_2105_14033/Applications.lean`: standard-form `Fin 2` SDP with $\mathrm{tr}(X^\star) = 1 < M_b = 3$ and $\lambda_{\min}(C - \mathcal{A}^* y) = 1 > 0$).
  - `Papers.arxiv_2105_14033.q4s_finTwo_rawSuboptLowerBound_counterexample` (`Papers/arxiv_2105_14033/Applications.lean`: `d = 2` Q4S moment space `Deg2Idx 2` with trace bound $M_b = 3$ from `experiments.tex:98-104`, where $x = (1/\sqrt{2}, 1/\sqrt{2}) \in \mathbb{S}^1$ has $\mathrm{tr}(X) = 11/4 < 3$).
- **Formalized repairs**:
  1. **Clipped eigenvalue bound (universal for $\mathrm{tr}(X) \le M_b$)**: Using $\langle b, y\rangle + M_b \min\{\lambda_{\min}(C - \mathcal{A}^* y), 0\}$ yields a valid lower bound for all primal-feasible $X$ with $\mathrm{tr}(X) \le M_b$ (`Papers.arxiv_2105_14033.repairedSuboptLowerBound_le_inner`) and certifies global POP optimality from $\eta_s = 0$ (`Papers.arxiv_2105_14033.isMinOn_of_repairedRelSuboptGap_eq_zero`).
  2. **Exact-trace specialization ($\mathrm{tr}(X) = M_b$)**: When every feasible lift has constant trace $M_b$ (as in BQP with $M_b = n$ and Wahba with $M_b = N + 1$, whereas Q4S and STLS only supply upper bounds), the unclipped formula remains valid (`Papers.arxiv_2105_14033.rawSuboptLowerBound_le_inner_of_trace_eq`, `Papers.arxiv_2105_14033.isMinOn_of_rawRelSuboptGap_eq_zero_of_trace_eq`).

### 2. Algorithmic Safeguard in Algorithm 5, Step 3 / Theorem 5 (`alg-lbfgs-new.tex:35`)

- **Compiled algorithm**: Algorithm 5, Step 3 (`alg-lbfgs-new.tex:35`) writes an unconditional two-loop L-BFGS update for the inverse Hessian approximation $Q_k$.
- **Mathematical note**: Because the Moreau-reduced dual objective $\phi$ is convex and $C^{1,1}$ (without strict convexity or $C^2$ regularity), a displacement-gradient pair $(u^k, w^k)$ can fail to satisfy strict positive curvature $0 < \langle w^k, u^k \rangle$. Without skipping non-positive curvature pairs, an unguarded inverse BFGS update does not preserve positive semidefiniteness of $Q_k$.
- **Formalized safeguard**: In `Papers/arxiv_2105_14033/ProjectionLbfgs.lean`, the L-BFGS operator (`Papers.arxiv_2105_14033.sdpProjLbfgsOp`, `Papers.arxiv_2105_14033.sdpProjLbfgsIter`) uses `PaperLib.Optimization.FirstOrder.SafeguardedLBFGS.guardedInvBfgsStepOp`, which applies the standard curvature-skipping condition $0 < \langle w^k, u^k \rangle$ (skipping the update whenever $\langle w^k, u^k \rangle \le 0$). This safeguard preserves positive semidefiniteness of $Q_k$ and establishes Theorem 5 (`Papers.arxiv_2105_14033.thm_convergence_lbfgs`, `Papers.arxiv_2105_14033.thm_convergence_lbfgs_iter`) without weakening its statement.

### 3. Minor Compiled Typographical and Notational Notes

- **Algorithm 5, Step 2 (`alg-lbfgs-new.tex:32`)**: The Armijo line-search display prints $\phi(\xi^k + \rho^k d^k)$ on the left-hand side, whereas the surrounding text defines $m_k$ as the smallest nonnegative integer $m$ (`\rho^m` appears on the right-hand side and `\rho^{m_{k_j}-1}` appears in `proof-theorem-lbfgs-new.tex:33`). Formalized with exponent $m$.
- **Theorem 3 / Eq. (25) (`apgsubproblem.tex:141`)**: The third sGS sweep equation prints $y^+$ instead of $\xi^+$ (written $(W^+, \xi^+)$ in line 133). Formalized as `sgsProjStepXi`.
- **Section 5 introduction (`experiments.tex:4`)**: The introductory summary writes *"over the unit square"* for Section 5.2, whereas Section 5.2 (`experiments.tex:81-84`) states the $d$-dimensional unit sphere $\mathcal{S}^{d-1}$. Formalized on the Euclidean unit sphere $\lVert x \rVert = 1$.
- **Section 1 notation (`introduction.tex:116`)**: The notation paragraph writes $\mathfrak{t}(n) := d(d+1)/2$ and $\bar{d}_\kappa := \binom{n+\kappa}{\kappa}$, mixing $n$ and $d$ (whereas line 45 defines $n := \bar{d}_\kappa := \binom{d+\kappa}{\kappa}$). Formalized with `triNum n = n * (n + 1) / 2` and `Fintype.card (Deg2Idx d) = Nat.choose (d + 2) 2`.
- **Appendix B (`proof-theorem-lbfgs-new.tex:6,25`)**: Line 6 writes $d^k = (-\beta_k I + Q_k)\nabla\phi(\xi^k)$ in the opening sentence before using $-(\beta_k I + Q_k)\nabla\phi(\xi^k)$ on the same line (consistent with `alg-lbfgs-new.tex:29`); line 25 omits the exponent $\tau_2$ on $\lVert \nabla\phi(\xi^{k_j}) \rVert$ in the denominator of $\frac{1}{\tau_1 \lVert \nabla\phi(\xi^{k_j}) \rVert^{\tau_2}} \lVert d^{k_j} \rVert$. Formalized directly via Cauchy–Schwarz (`Optimization.mul_norm_rpow_le_norm_lbfgsSafeguardDir`) with exponent $1 + \tau_2$ for all $\tau_2 \ge 0$.

## Module Inventory

### Paper Modules (`Papers.arxiv_2105_14033`)

| Module | File | Paper Scope & Main Results |
| :--- | :--- | :--- |
| `Papers.arxiv_2105_14033.Basic` | [Basic.lean](Papers/arxiv_2105_14033/Basic.lean) | Standard-form SDP over `Matrix.SymmFrobenius n` and `ProperCone.psdCone n`, `sdpConstraintOp`, `IsSdpKKT`, Slater characterizations, `approxPrimalFeasible` (Jiang–Sun–Toh lower bound), `sdpRelKKTRes` |
| `Papers.arxiv_2105_14033.SimpleExample` | [SimpleExample.lean](Papers/arxiv_2105_14033/SimpleExample.lean) | Section 1.1 univariate quartic POP, spurious strict isolated local min at $x = -2$, exact 2nd-order Lasserre SDP relaxation, SOS dual certificate, PGD escape and certification |
| `Papers.arxiv_2105_14033.Initialization` | [Initialization.lean](Papers/arxiv_2105_14033/Initialization.lean) | Section 3.1 `sPADMM` dual initialization (Algorithm 3: `spadmmStep`, `tendsto_spadmmIter` for $\gamma \in (0, 2)$), PSD warm-start projection, and `rankOneLiftInit` |
| `Papers.arxiv_2105_14033.IPGM` | [IPGM.lean](Papers/arxiv_2105_14033/IPGM.lean) | Section 2 & Appendix A (Algorithm 1, Lemma 1, Theorem 1: `thm_iPGM`, $O(1/k)$ vs. $O(k^{-3/4})$ step-size rate theorems, sharpness counterexample, `Fin 2` witness) |
| `Papers.arxiv_2105_14033.ProjectionSgsApg` | [ProjectionSgsApg.lean](Papers/arxiv_2105_14033/ProjectionSgsApg.lean) | Section 4 projection SDP, `sdpProjRelRes`, Phase-One sGS decomposition (Theorem 3, Eq. (25): `thm_sGS`), and `sGS-APG` $O(1/(k+1)^2)$ convergence (Theorem 4: `thm_converg_sgs_apg`) |
| `Papers.arxiv_2105_14033.ProjectionLbfgs` | [ProjectionLbfgs.lean](Papers/arxiv_2105_14033/ProjectionLbfgs.lean) | Section 4.2–4.3 Moreau-reduced dual $\phi(\xi)$, Phase-Two curvature-safeguarded modified L-BFGS (Algorithm 5, Theorem 5: `thm_convergence_lbfgs`, `thm_convergence_lbfgs_iter`), and iPGM bridge (`isIpgmStep_of_projDual_grad_le`, `exists_lbfgs_iterate_isIpgmStep`) |
| `Papers.arxiv_2105_14033.STRIDE` | [STRIDE.lean](Papers/arxiv_2105_14033/STRIDE.lean) | Section 3 `STRIDE` (Algorithm 2, Theorem 2), spectral rounding, best-hypothesis NLP refinement, rank-one lifting, vertex-set acceptance invariants and finiteness, tail iPGM reduction, `thm_ipgmnlp`, `Fin 2` witnesses |
| `Papers.arxiv_2105_14033.Applications` | [Applications.lean](Papers/arxiv_2105_14033/Applications.lean) | Section 5 Eq. (35) counterexamples & clipped repair, BQP, Q4S, outlier-robust Wahba (`quatMul`, `Quaternion ℝ`, `wahba_tls_eq_binary_min`, binary-cloning lift), and STLS (`stls_rank_lt_iff_exists_unit_left_kernel`, sparse lift) |

### Supporting Reusable Library Modules (`PaperLib.Optimization`)

| Module | File | Reusable Theory |
| :--- | :--- | :--- |
| `PaperLib.Optimization.Conic.DualProjection` | [DualProjection.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/DualProjection.lean) | Hilbert-space conic best approximation, two-block smooth dual, Moreau-reduced dual $\Phi$, Lipschitz gradient, coercivity, sublevel compactness, strong duality |
| `PaperLib.Optimization.Conic.SymmetricADMM.Basic` | [Basic.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/SymmetricADMM/Basic.lean) | Conic support/indicator duality, augmented Lagrangian saddle characterization, range-adjoint projection, closed-form symmetric two-step conic ADMM |
| `PaperLib.Optimization.Conic.SymmetricADMM.Convergence` | [Convergence.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Conic/SymmetricADMM/Convergence.lean) | Lyapunov contraction and global convergence for $\gamma \in (0, 2)$ with $\gamma = 2$ sharpness counterexample |
| `PaperLib.Optimization.FirstOrder.SafeguardedLBFGS` | [SafeguardedLBFGS.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/SafeguardedLBFGS.lean) | Curvature-guarded inverse BFGS operator, Nocedal–Wright two-loop equivalence, safeguarded L-BFGS Armijo descent and non-$C^2$ global convergence |
| `PaperLib.Optimization.FirstOrder.VariableMetricAccelerated` | [VariableMetricAccelerated.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/FirstOrder/VariableMetricAccelerated.lean) | PSD variable-metric Nesterov APG (`O(1/(k+2)^2)`), left sGS composite Cholesky factorization, and constructive `sGS-APG` convergence |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2105_14033
```

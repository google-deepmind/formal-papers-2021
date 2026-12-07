# L-DQN: An Asynchronous Limited-Memory Distributed Quasi-Newton Method

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the theoretical results in Bugra Can, Saeed Soori, Maryam Mehri Dehnavi, and Mert Gürbüzbalaban, *L-DQN: An Asynchronous Limited-Memory Distributed Quasi-Newton Method* (`arXiv:2108.09365`).

## Formalization Notes

The notes below record eight statement and proof-step discrepancies observed when formalizing Bugra Can, Saeed Soori, Maryam Mehri Dehnavi, and Mert Gürbüzbalaban, *L-DQN: An Asynchronous Limited-Memory Distributed Quasi-Newton Method* (`arXiv:2108.09365`, https://arxiv.org/abs/2108.09365). Every item below is accompanied by a compiling Lean 4 counterexample (and amended statement where applicable) in `Papers/arxiv_2108_09365/Errata.lean` and `Papers/arxiv_2108_09365/Convergence.lean`.

### 1. Hessian-Difference Characterization of Smoothness and Strong Convexity (`Introduction.tex:24`)

- **Source statement**: `Introduction.tex:24` defines $f : \mathbb{R}^d \to \mathbb{R}$ to be $L$-smooth and $\mu$-strongly convex if $\mu \|x - \hat{x}\| \le \|\nabla^2 f(x) - \nabla^2 f(\hat{x})\| \le L \|x - \hat{x}\|$ for all $x, \hat{x} \in \mathbb{R}^d$.
- **Note**: For any strictly convex quadratic $f(x) = \frac{1}{2} x^\top Q x$ with $\mu I_d \preceq Q \preceq L I_d$ ($0 < \mu < L$), the Hessian $\nabla^2 f(x) = Q$ is constant, so $\|\nabla^2 f(x) - \nabla^2 f(\hat{x})\| = 0 < \mu \|x - \hat{x}\|$ whenever $x \ne \hat{x}$. The standard characterization bounds the gradient difference $\mu \|x - \hat{x}\|^2 \le (\nabla f(x) - \nabla f(\hat{x}))^\top (x - \hat{x}) \le L \|x - \hat{x}\|^2$ (as stated in Assumption 1, `LDQN.tex:248`).
- **Lean formalization**: `Papers.arxiv_2108_09365.erratum_intro_hessian_difference_counterexample` (`Errata.lean`).

### 2. Printed Inverse BFGS Update Formula (`LDQN.tex:29`)

- **Source statement**: `LDQN.tex:29` writes the inverse BFGS update as
  $$H^{t+1} = \left(I - \frac{s^{t+1}(y^{t+1})^\top}{(y^{t+1})^\top s^{t+1}}\right) H^t \left(I - \frac{s^{t+1}(y^{t+1})^\top}{(y^{t+1})^\top s^{t+1}}\right) + \frac{s^{t+1}(s^{t+1})^\top}{(y^{t+1})^\top s^{t+1}}.$$
- **Note**: The right-hand factor repeats $s^{t+1}(y^{t+1})^\top$ instead of its transpose $y^{t+1}(s^{t+1})^\top$. For $H^t = I_2$, $s = (1, 0)^\top$, and $y = (1, 1)^\top$ ($y^\top s = 1 > 0$), the displayed matrix has $(0,1)$-entry $-1$ and $(1,0)$-entry $0$ (failing symmetry) and satisfies $H^{t+1} y \ne s$ (failing the secant equation).
- **Lean formalization**: `Papers.arxiv_2108_09365.erratum_ldqn_printed_inv_bfgs_counterexample` (`Errata.lean`) and `Papers.arxiv_2108_09365.ldqnLBFGSMatrix_ldqnMemoryFrom_posDef_and_inv` (`QuasiNewtonUpdates.lean`).

### 3. Double-Delay Numerical Example (`LDQN.tex:94`)

- **Source statement**: `LDQN.tex:94` defines $D_i^t = d_i^t + d_i^{t - d_i^t - 1} + 1$ and states that if worker $i$ communicates at $t \in \{1, 5, 7\}$, then $d_i^4 = 3, d_i^5 = 0, d_i^6 = 1, d_i^7 = 0, d_i^8 = 1$ and $D_i^6 = 6, D_i^7 = 2, D_i^8 = 3$.
- **Note**: Substituting $t = 6$ and $d_i^6 = 1$ into the formula gives $D_i^6 = d_i^6 + d_i^{6 - 1 - 1} + 1 = d_i^6 + d_i^4 + 1 = 1 + 3 + 1 = 5 \ne 6$ (while $D_i^7 = 2$ and $D_i^8 = 3$ hold). In addition, `LDQN.tex:240` states $\bar{d}^t \ge (n - 1)/2$ without noting the initial transient before at least $n - 1$ workers have communicated at positive steps (at $t = 0$, $\bar{d}^0 = 0$), and writes $N$ for $n$ and $4n(d + 1)m$ for $4n(\bar{d} + 1)m$.
- **Lean formalization**: `Papers.arxiv_2108_09365.erratum_ldqn_double_delay_example` (`Errata.lean`) and `Papers.arxiv_2108_09365.half_sub_one_le_avgDelay_of_ge_epoch_two`, `Papers.arxiv_2108_09365.epoch_le_of_avgDelay_le` (`EpochsAndDelays.lean`).

### 4. Per-Step $\gamma$-Rescaling in Algorithm 1 and Master SMW Updates (`LDQN.tex:105, 119–132, 155–165, 186–194`)

- **Source statement**: In Algorithm 1 (``) and Algorithm 2 (``), each worker recomputes $\gamma_i = \frac{y_i^\top y_i}{s_i^\top y_i}$ at each communication while keeping stored tuples $(y^j, \tilde{q}^j, \alpha^j, \tilde{\beta}^j)$ computed under earlier $\gamma$-scalings, and the master maintains $(\tilde{B}^t)^{-1}$ via two rank-one Sherman–Morrison–Woodbury (SMW) updates (`\eqref{master: update1}`–`\eqref{master: update2}`).
- **Note**: Even on strictly convex quadratic objectives with full memory ($m \ge 2$, no eviction), recomputing $\gamma$ across steps can yield $\tilde{\beta}_2 < 0$ (for $Q = \operatorname{diag}(1, 5)$, $s_1 = (1, 1)^\top$, $s_2 = (1, 0)^\top$, giving $\tilde{\beta}_2 = -1$), can produce an indefinite matrix $\tilde{B}_i^2$ even when every scalar $\gamma_j, \alpha_j, \tilde{\beta}_j > 0$ (for $Q = \operatorname{diag}(1, 100)$, $s_1 = (1, 1)^\top$, $s_2 = (8, 1)^\top$, giving $(\tilde{B}_i^2)_{00} < 0$), and causes the master's rank-two SMW update to differ from $(\tilde{B}^2)^{-1}$ because $\tilde{B}_{i_t}^{t+1} - \tilde{B}_{i_t}^t$ is no longer a pure rank-two update when $\gamma$ changes. Holding $\gamma$ fixed without eviction restores positive definiteness and the exact SMW inverse identity.
- **Lean formalization**: `Papers.arxiv_2108_09365.erratum_ldqn_alg1_negative_beta_counterexample`, `Papers.arxiv_2108_09365.erratum_ldqn_alg1_indefinite_counterexample`, `Papers.arxiv_2108_09365.erratum_ldqn_master_smw_mismatch` (`Errata.lean`), and `Papers.arxiv_2108_09365.inv_ldqn_rankTwo_eq_smwStepTwo` (`QuasiNewtonUpdates.lean`).

### 5. Missing Factor of $n$ in `\eqref{Ineq: Iterate}` (`Appendix.tex:7`)

- **Source statement**: `Appendix.tex:7` writes
  $$\Vert x^t - x^* \Vert^2 \le \sum_{i=1}^n \Vert \Gamma^t (\tilde{B}_i^t - \eta \bar{G}_i^t) \Vert_2^2 \max_{i=1,\dots,n} \Vert z_i^t - x^* \Vert^2.$$
- **Note**: Applying Cauchy–Schwarz to $\left\Vert \sum_{i=1}^n v_i \right\Vert^2$ introduces a factor of $n$: $\left\Vert \sum_{i=1}^n v_i \right\Vert^2 \le n \sum_{i=1}^n \Vert v_i \Vert^2$. For $n = 2$, $Q = \operatorname{diag}(1, 2)$, $B_i = Q$, $\eta = 3/4$, and $z_i = e_1$, the left-hand side equals $1/16$ while the printed right-hand side equals $1/32$.
- **Lean formalization**: `Papers.arxiv_2108_09365.erratum_appendix_iterate_ineq_counterexample` and the repaired Cauchy–Schwarz inequality `Papers.arxiv_2108_09365.repaired_appendix_iterate_ineq` (`Errata.lean`).

### 6. Loewner-Interval Supremum Bound for $A \mapsto A (\Gamma^t)^2 A$ (`Appendix.tex:17`)

- **Source statement**: `Appendix.tex:17` (`\eqref{eq-mat-cvx-bounds}`) claims that for symmetric positive-definite matrices $L_A \preceq A \preceq U_A$ and $\Psi(A) := A (\Gamma^t)^2 A$, $\sup_{L_A \preceq A \preceq U_A} \Psi(A) \preceq \max(\Psi(L_A), \Psi(U_A))$.
- **Note**: While $\Psi$ is matrix-convex, a Loewner interval $[L_A, U_A]$ in dimension $d \ge 2$ is not the convex hull of $\{L_A, U_A\}$. For $B = \operatorname{diag}(1, 100)$, $\Gamma = (2B)^{-1}$, $L_A = B$, $U_A = 2B$, and $A = \begin{pmatrix} 3/2 & 4 \\ 4 & 150 \end{pmatrix}$, one has $L_A \preceq A \preceq U_A$ and $\Psi(L_A) = \frac{1}{4} I_2 \preceq I_2 = \Psi(U_A)$, yet $\Psi(A)_{11} = 73/16 > 1$, so $\Psi(A) \not\preceq \Psi(U_A)$ and $\Psi(A) \not\preceq \Psi(L_A)$.
- **Lean formalization**: `Papers.arxiv_2108_09365.erratum_appendix_matrix_convexity_interval_counterexample` (`Errata.lean`).

### 7. Non-Commuting Product Eigenvalue Bound (`Appendix.tex:27, 32`)

- **Source statement**: `Appendix.tex:27, 32` (`\eqref{ineq-lambda-max}`) asserts that $\lambda_d I_d \preceq \tilde{B}_j^t \preceq \lambda_u I_d$ implies $\lambda_{\max}([\tilde{B}_i^t (\Gamma^t)^2 \tilde{B}_i^t]) \le \frac{\lambda_u^2}{(\lambda_u + (n - 1)\lambda_d)^2}$.
- **Note**: Because $\tilde{B}_1^t$ and $\tilde{B}_2^t$ need not commute, $(\tilde{B}_1^t)^{-1}\tilde{B}_2^t$ need not be symmetric or bounded below by $(\lambda_d / \lambda_u) I_d$ in quadratic form. For $n = 2$, $B_1 = \operatorname{diag}(1, 100)$, and $B_2 = \begin{pmatrix} 50 & 49 \\ 49 & 50 \end{pmatrix}$ (both having eigenvalues in $[1, 100]$), $(B_1 \Gamma^2 B_1)_{11} = \frac{50020000}{27552001} > 1 > \left(\frac{100}{101}\right)^2$.
- **Lean formalization**: `Papers.arxiv_2108_09365.erratum_appendix_lambda_max_counterexample` (`Errata.lean`).

### 8. Printed Contraction Rate Expression (`Appendix.tex:47`) and $t = 0$ Boundary (`LDQN.tex:252`)

- **Source statement**: `Appendix.tex:47` (`\eqref{ineq:rate}`) states $\sum_{i=1}^n \Vert \Gamma^t (\tilde{B}_i - \eta \bar{G}_i^t) \Vert_2^2 \le \frac{n \tilde{\kappa}^2}{(\tilde{\kappa} + n - 1)^2} \max\left\{\left(1 - \eta \frac{L}{\lambda_d}\right)^2, \left(1 - \eta \frac{\mu}{\lambda_d}\right)^2\right\}$, and `LDQN.tex:252` states Assumption 2 for $t > 0$ only.
- **Note**: `Appendix.tex:47` introduces undefined constants $\lambda_d, \lambda_u, \tilde{\kappa}$ in place of $\epsilon_d, \epsilon_u, \epsilon$ and writes $\lambda_d$ instead of $\lambda_u$ in the second denominator; for $n = 2$, $Q = B_i = \operatorname{diag}(1, 10)$, $\epsilon_d = 0.99$, $\epsilon_u = 1.01$, and $\eta = 0.98$, all assumptions of Theorem 1 hold, yet the printed right-hand side evaluates to $128 > 1$. Moreover, because Theorem 1 applies on $[E_1, E_2)$ starting at $E_1 = 0$, Assumption 2 must also hold at $t = 0$ (otherwise $B_i^0 = \frac{1}{100} I_2$ satisfies all $t > 0$ bounds while expanding the $t = 0$ error by $99\times$). Theorem 1 is proved cleanly via the symmetric square-root factorization $\tilde{B}_i^t - \eta \bar{G}_i^t = (\tilde{B}_i^t)^{1/2} (I_d - \eta H_i^t) (\tilde{B}_i^t)^{1/2}$ with contraction factor $\rho = \frac{\epsilon_u}{\epsilon_d} \frac{L}{\mu} (1 - \eta \epsilon_d) < 1$.
- **Lean formalization**: `Papers.arxiv_2108_09365.erratum_appendix_rate_bound_counterexample`, `Papers.arxiv_2108_09365.erratum_assump2_t_zero_counterexample` (`Errata.lean`), and `Papers.arxiv_2108_09365.ldqn_linear_convergence_explicit`, `Papers.arxiv_2108_09365.ldqn_linear_convergence` (`Convergence.lean`).

## Source & Attribution

- **Title**: *L-DQN: An Asynchronous Limited-Memory Distributed Quasi-Newton Method*
- **Author(s)**: Bugra Can, Saeed Soori, Maryam Mehri Dehnavi, Mert Gürbüzbalaban
- **Copyright**: Copyright © 2021 Bugra Can, Saeed Soori, Maryam Mehri Dehnavi, Mert Gürbüzbalaban (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.09365 (`arXiv:2108.09365v2`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, algorithmic identities, asynchronous delay and epoch bounds, and global linear convergence theory in Sections 1–3 and the Appendix of `arXiv:2108.09365` (`Introduction.tex`, `LDQN.tex` §§2.1–2.2 and §3, and `Appendix.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Finite-sum empirical risk minimization & Hessian calculus (`QuasiNewtonUpdates.lean`)**: Finite-sum objective `avgObjective`, first-order optimality at global minimizers (`sum_gradient_eq_zero_of_isMinOn`), Euclidean Hessian and segment-averaged Hessian (`hessianMatrix`, `avgHessian`), fundamental-theorem secant identity (`gradient_sub_eq_toEuclideanCLM_avgHessian`), rank-two BFGS/L-DQN updates (`ldqnPairUpdate`), matrix-free L-BFGS loop (`ldqnLBFGS`, Algorithm 1) and its equivalence to dense limited-memory updates (`ldqnLBFGS_eq_ldqnLBFGSMatrix_mulVec`), positive definiteness and inverse L-BFGS bridge (`ldqnLBFGSMatrix_ldqnMemoryFrom_posDef_and_inv`), master Sherman–Morrison–Woodbury inverse updates (`smwStepOne`, `smwStepTwo`, `inv_ldqn_rankTwo_eq_smwStepTwo`), and the master iterate residual identity (`ldqnMasterStep_sub_eq`, `ldqnMasterStep_sub_eq_of_isMinOn`).
- **Asynchronous delays, double delays, and epochs (`EpochsAndDelays.lean`)**: Historical communication timestamps `lastComm` ($T_i(t)$) and `iterLastComm` ($T_i^j(t)$), communication delays `delay` ($d_i^t$), penultimate double delays `doubleDelay` ($D_i^t = d_i^t + d_i^{t - d_i^t - 1} + 1$), two-update interval characterization (`hasTwoUpdatesIn_iff_lastComm`, `hasTwoUpdatesIn_iff_sub_doubleDelay`), recursive epoch sequence `epoch` ($E_m$), interval containment $t - D_i^t \in [E_m, t)$ (`sub_doubleDelay_mem_Ico`), uniform delay epoch bounds $E_{m+1} - E_m \le 2d + 1$ and $E_m \le (2d + 1)m$ (`epoch_succ_sub_epoch_le`, `epoch_le_mul`), and average delay lower and upper bounds (`half_sub_one_le_avgDelay_of_ge_epoch_two`, `epoch_le_of_avgDelay_le`).
- **Global linear convergence (`Convergence.lean`)**: Smooth strong convexity (`IsSmoothStronglyConvex`, Assumption 1), preconditioned Hessian spectral bounds (`HasPreconditionedHessianBounds`, Assumption 2), exact equivalence between the Hessian-accuracy threshold and nonemptiness of the stepsize interval (`cond_epsilon_wo_n_iff_interval_nonempty`), symmetric square-root preconditioned contraction bounds (`l2_opNorm_inv_sum_mul_sub_smul_avgHessian_le`, `ldqn_step_norm_le`), global linear convergence across epochs under both single delays `delay` (`ldqn_linear_convergence_explicit`, `ldqn_linear_convergence`, Theorem 1) and penultimate double delays `doubleDelay` (`ldqn_linear_convergence_doubleDelay`), and an explicit non-commuting $n = 2, d = 2$ intended-domain witness (`ldqn_nonvacuity_witness`).
- **Statement discrepancies and amended bounds (`Errata.lean`, `## Formalization Notes`)**: Formal Lean 4 counterexamples and amended bounds for eight statement and proof-step discrepancies identified in `arXiv:2108.09365`.

The empirical logistic regression experiments in Section 4 (`Numerical Experiments`) are computational benchmarks and are outside the scope of this formalization.

## Module Overview

| Source Section (`arXiv:2108.09365`) | Lean Module | Key Declarations (`Papers.arxiv_2108_09365.*`) |
|:--- |:--- |:--- |
| Section 1 (`Introduction.tex`, `\eqref{eq:orig_problem}`) | `Papers/arxiv_2108_09365/QuasiNewtonUpdates.lean` | `avgObjective`, `sum_gradient_eq_zero_of_isMinOn` |
| Section 2.1–2.2 (`LDQN.tex`, Alg. 1 & master SMW) | `Papers/arxiv_2108_09365/QuasiNewtonUpdates.lean` | `hessianMatrix`, `avgHessian`, `ldqnPairUpdate`, `ldqnLBFGS`, `ldqnLBFGSMatrix`, `smwStepOne`, `smwStepTwo`, `inv_ldqn_rankTwo_eq_smwStepTwo`, `ldqnMasterStep`, `ldqnMasterStep_sub_eq` |
| Section 2.2 (`LDQN.tex`, delays, double delays & epochs) | `Papers/arxiv_2108_09365/EpochsAndDelays.lean` | `lastComm`, `iterLastComm`, `delay`, `doubleDelay`, `HasTwoUpdatesIn`, `HasInfiniteComm`, `epoch`, `sub_doubleDelay_mem_Ico`, `epoch_succ_sub_epoch_le`, `epoch_le_mul`, `avgDelay`, `half_sub_one_le_avgDelay_of_ge_epoch_two`, `epoch_le_of_avgDelay_le` |
| Section 3 & Appendix (`LDQN.tex` Thm. 1, `Appendix.tex`) | `Papers/arxiv_2108_09365/Convergence.lean` | `IsSmoothStronglyConvex`, `HasPreconditionedHessianBounds`, `preconditioner_mem_Icc`, `l2_opNorm_inv_sum_mul_sub_smul_avgHessian_le`, `ldqn_step_norm_le`, `cond_epsilon_wo_n_iff_interval_nonempty`, `ldqn_linear_convergence_explicit`, `ldqn_linear_convergence`, `ldqn_linear_convergence_doubleDelay`, `ldqn_nonvacuity_witness` |
| Statement discrepancies & repairs | `Papers/arxiv_2108_09365/Errata.lean` | `erratum_intro_hessian_difference_counterexample`, `erratum_ldqn_printed_inv_bfgs_counterexample`, `erratum_ldqn_double_delay_example`, `erratum_ldqn_alg1_negative_beta_counterexample`, `erratum_ldqn_alg1_indefinite_counterexample`, `erratum_ldqn_master_smw_mismatch`, `erratum_appendix_iterate_ineq_counterexample`, `repaired_appendix_iterate_ineq`, `erratum_appendix_matrix_convexity_interval_counterexample`, `erratum_appendix_lambda_max_counterexample`, `erratum_appendix_rate_bound_counterexample`, `erratum_assump2_t_zero_counterexample` |

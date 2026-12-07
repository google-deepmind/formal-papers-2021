# Efficient and Robust High-Dimensional Sparse Logistic Regression via Nonlinear Primal-Dual Hybrid Gradient Algorithms (`arXiv:2111.15426v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, and convergence guarantees in Jérôme Darbon and Gabriel P. Langlois, *Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual hybrid gradient algorithms* (`arXiv:2111.15426v2`, 2021-11-30).

## Formalization Notes

All items below refer to the compiled LaTeX source of Jérôme Darbon and Gabriel P. Langlois, *Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual hybrid gradient algorithms* (`arXiv:2111.15426v2`, 2021-11-30; `main.tex`, `2_methodology.tex`). Every statement discrepancy has an explicit compiling Lean counterexample on genuine problem carriers in [`Counterexamples.lean`](Papers/arxiv_2111_15426/Counterexamples.lean) and a proved amended theorem in the main development.

---

### 1. Strong-Convexity Modulus of $D_H$ with Respect to $\|\cdot\|_1$

- **Source location**: `arXiv:2111.15426v2`, Section 3 (`2_methodology.tex`, lines 47–53).
- **Statement in source**: Claims that the $m$-dimensional binary KL divergence $D_H(s, s') = \sum_{i=1}^m \bigl(s_i \log(s_i / s_i') + (1 - s_i)\log((1 - s_i)/(1 - s_i'))\bigr)$ satisfies
  $$D_H(s, s') \ge \frac{1}{2}\|s - s'\|_1^2 \quad \text{for all } s, s' \in [0, 1]^m,$$
  and therefore that the dual subproblem in Eq. (6) is $1$-strongly concave with respect to $\|\cdot\|_1$.
- **Note**: Summing the coordinatewise Pinsker bound $d_{\mathrm{KL}}(s_i, s_i') \ge 2(s_i - s_i')^2$ yields $D_H(s, s') \ge 2\|s - s'\|_2^2$ on $[0, 1]^m$. Converting from $\|\cdot\|_2$ to $\|\cdot\|_1$ via Cauchy–Schwarz ($\|u\|_1^2 \le m\|u\|_2^2$) introduces a factor of $1/m$, so the sharp $\ell_1$-Pinsker bound is
  $$D_H(s, s') \ge \frac{2}{m}\|s - s'\|_1^2,$$
  corresponding to strong-convexity modulus $4/m$ rather than $1$. For any $m > 4$, the unscaled constant $1/2$ exceeds $D_H(s, s') / \|s - s'\|_1^2$ along constant vectors.
- **Lean counterexample**: `counterexample_pinsker_l1_m5` in [`Counterexamples.lean`](Papers/arxiv_2111_15426/Counterexamples.lean) takes $m = 5$, $s = (3/4, \dots, 3/4) \in [0, 1]^5$, and $s' = (1/2, \dots, 1/2) \in (0, 1)^5$, and proves
  $$D_H(s, s') = 5\left(\frac{3}{4}\log\frac{3}{2} + \frac{1}{4}\log\frac{1}{2}\right) < \frac{25}{32} = \frac{1}{2}\|s - s'\|_1^2.$$
- **Amended theorems**: `two_mul_norm_sq_le_klBregmanDivReal`, `two_div_m_mul_l1Norm_sq_le_klBregmanDivReal`, and `isStronglyConvexWrt_psiFunReal` (`4 / m`-strong convexity of $\psi$ with respect to `l1Norm` on $[0, 1]^m$) in [`Problem.lean`](Papers/arxiv_2111_15426/Problem.lean).

---

### 2. Elastic-Net Step-Size Scaling and Linear Convergence Eq. (9)

- **Source location**: `arXiv:2111.15426v2`, Section 3 (`2_methodology.tex`, lines 59–66 and Eq. (9)).
- **Statement in source**: Chooses
  $$\rho = 1 - \frac{\lambda_2}{2\|A\|_{\mathrm{op}}^2}\left(\sqrt{1 + \frac{4\|A\|_{\mathrm{op}}^2}{\lambda_2}} - 1\right), \quad \sigma = \frac{1-\rho}{\rho}, \quad \tau = \frac{1-\rho}{\lambda_2 \rho}$$
  with $\lambda_2 = m\lambda(1 - \alpha)$, and asserts the linear rate Eq. (9):
  $$\frac{1}{2}\|\theta^* - \theta^{(k)}\|_2^2 \le \rho^k \left(\frac{1}{2}\|\theta^* - \theta^{(0)}\|_2^2 + \frac{1}{\lambda_2}D_H(s^*, s^{(0)})\right).$$
- **Note**: In Eq. (6), the dual step uses the unscaled divergence $D_H$ (which has strong-convexity modulus $4/m$ with respect to $\|\cdot\|_1$ by Item 1) against the unscaled matrix $A$ (with coupling norm $\|A\|_{\mathrm{op}}$). Balancing the cross term $\langle s^{(k+1)} - s^{(k)}, A(\theta^{(k)} - \theta^{(k-1)})\rangle$ against $\frac{1}{\sigma} D_H(s^{(k+1)}, s^{(k)}) \ge \frac{2}{m\sigma}\|s^{(k+1)} - s^{(k)}\|_1^2$ and $\frac{\rho}{2\tau}\|\theta^{(k)} - \theta^{(k-1)}\|_2^2$ requires $\rho \|A\|_{\mathrm{op}}^2 \le \frac{4}{m\sigma\tau}$, which substitutes into $\sigma = (1-\rho)/\rho$, $\tau = (1-\rho)/(\lambda_2\rho)$ as
  $$(1 - \rho)^2 \left(\frac{m}{4}\|A\|_{\mathrm{op}}^2\right) \le \lambda_2 \rho.$$
  Thus the sharp effective squared Lipschitz parameter is $L_{\mathrm{eff}}^2 = \frac{m}{4}\|A\|_{\mathrm{op}}^2$ rather than $\|A\|_{\mathrm{op}}^2$ (agreeing with the paper's formula at $m = 4$ and remaining valid for $1 \le m \le 4$). Dropping the factor $m/4$ makes the step sizes $\sigma, \tau$ too large whenever $m > 4$, breaking both the contraction inequality Eq. (9) and iterate convergence.
- **Lean counterexamples**:
  - `counterexample_elasticNet_rate_m20` in [`Counterexamples.lean`](Papers/arxiv_2111_15426/Counterexamples.lean): for $m = 20, n = 1$, $A = (1, \dots, 1)^T$ ($\|A\|_{\mathrm{op}} = 1$), alternating $y = (1, 0, \dots)^T$, $\lambda = 1/20$, $\alpha = 1/2$ ($\lambda_1 = \lambda_2 = 1/2$), the unscaled formula gives $\rho = 1/2$, $\sigma = 1$, $\tau = 2$, and starting from $\theta^{(0)} = 1$, $s^{(0)} = s^* = (1/2, \dots, 1/2)$ with saddle point $\theta^* = 0$, the iterate at $k = 1$ strictly violates Eq. (9).
  - `counterexample_elasticNet_nonconvergence_m100` in [`Counterexamples.lean`](Papers/arxiv_2111_15426/Counterexamples.lean): for $m = 100, n = 1$, $\lambda = 1/100$, $\alpha = 1/2$ (again giving $\lambda_1 = \lambda_2 = 1/2$, $\rho = 1/2$, $\sigma = 1$, $\tau = 2$), the iterates satisfy $\|\theta^{(k)} - \theta^*\|_2 \ge 26$ for every $k \ge 2$ and never converge to the unique saddle point $\theta^* = 0$.
- **Amended theorems**: `elasticNetContractRho`, `elasticNet_linear_convergence`, `elasticNet_linear_convergence_canonical`, and `elasticNet_complexity_log` in [`Convergence.lean`](Papers/arxiv_2111_15426/Convergence.lean), together with their general strongly convex and group elastic-net counterparts in [`GeneralStrongPenalty.lean`](Papers/arxiv_2111_15426/GeneralStrongPenalty.lean), [`GeneralStrongEReal.lean`](Papers/arxiv_2111_15426/GeneralStrongEReal.lean), and [`GroupLasso.lean`](Papers/arxiv_2111_15426/GroupLasso.lean).

---

### 3. Adaptive Lasso Initial Dual Step Size $\sigma^{(0)}$

- **Source location**: `arXiv:2111.15426v2`, Section 3 (`2_methodology.tex`, line 115).
- **Statement in source**: Initializes Eq. (13) / Eq. (14) with $\rho^{(0)} \in (0, 1)$, $\tau^{(0)} > 0$, and $\sigma^{(0)} = 1 / (\tau^{(0)}\|A\|_{\mathrm{op}}^2)$.
- **Note**: Because $D_H$ has modulus $4/m$ with respect to $\|\cdot\|_1$, the adaptive Lyapunov contraction requires $\tau^{(0)}\sigma^{(0)}\|A\|_{\mathrm{op}}^2 \le 4/m$ (with strict inequality $< 4/m$ for dual rate and primal–dual iterate convergence, canonically $\sigma^{(0)} = 2 / (m \tau^{(0)}\|A\|_{\mathrm{op}}^2)$). With the unscaled choice $\sigma^{(0)} = 1/(\tau^{(0)}\|A\|_{\mathrm{op}}^2)$, the step-size product exceeds $4/m$ for all $m > 4$ and breaks the weighted ergodic saddle-point gap bound already at $N = 1$.
- **Lean counterexample**: `counterexample_lasso_nonconvergence_m100` in [`Counterexamples.lean`](Papers/arxiv_2111_15426/Counterexamples.lean) constructs $m = 100, n = 1$, $A = (1, \dots, 1)^T$, alternating $y = (1, 0, \dots)^T$, $\lambda = 1/100$, $\tau^{(0)} = 1/2$, $\rho^{(0)} = 1/2$, $\theta^{(0)} = 1$, $s^{(0)} = s^* = (1/2, \dots, 1/2)$, and $\theta^* = 0$, proving that $\sigma^{(0)} = 1/(\tau^{(0)}\|A\|_{\mathrm{op}}^2) = 2$ violates the $N = 1$ ergodic inequality
  $$m w_0 \bigl(L(\theta^{(1)}, s^*) - L(\theta^*, s^{(1)})\bigr) \le \frac{1}{2\tau^{(0)}}\|\theta^* - \theta^{(0)}\|_2^2 + \frac{1}{\sigma^{(0)}}D_H(s^*, s^{(0)}).$$
- **Amended theorems**: `lassoSigma0` ($\sigma^{(0)} = 2/(m\tau^{(0)}\|A\|_{\mathrm{op}}^2)$) and `lasso_sublinear_rate_bound` in [`LassoConvergence.lean`](Papers/arxiv_2111_15426/LassoConvergence.lean), `lasso_tendsto_saddlePoint` and `lasso_tendsto_saddlePoint_canonical` in [`LassoIterateConvergence.lean`](Papers/arxiv_2111_15426/LassoIterateConvergence.lean), and the general convex and group lasso theorems in [`GeneralConvexConvergence.lean`](Papers/arxiv_2111_15426/GeneralConvexConvergence.lean) and [`GroupLasso.lean`](Papers/arxiv_2111_15426/GroupLasso.lean).

---

### 4. Lasso Sublinear Ergodic Rate Formula

- **Source location**: `arXiv:2111.15426v2`, Section 3 (`2_methodology.tex`, lines 132–136).
- **Statement in source**: States that the $O(1/k^2)$ convergence rate for Eq. (14) satisfies the lower-bound expression
  $$\frac{2\tau^{(0)}\|A\|_{\mathrm{op}}^2}{1 + 2\tau^{(0)}\|A\|_{\mathrm{op}}^2}k + \frac{2\tau^{(0)}}{(1 + 2\tau^{(0)}\|A\|_{\mathrm{op}}^2)^2}k^2,$$
  and remarks that the $k^2$ coefficient is maximized at $\tau^{(0)} = 1/(2\|A\|_{\mathrm{op}}^2)$.
- **Note**: In the adaptive recurrence $\rho^{(j+1)} = 1/\sqrt{1+\sigma^{(j)}}$, $\sigma^{(j+1)} = \rho^{(j+1)}\sigma^{(j)}$, $\tau^{(j+1)} = \tau^{(j)}/\rho^{(j+1)}$ with weights $w_0 = 1$, $w_{j+1} = w_j / \rho^{(j+1)}$, the weights satisfy $w_j \ge 1 + (\sqrt{1+\sigma^{(0)}} - 1)j$ and sum to
  $$\sum_{j=0}^{N-1} w_j \ge N + \frac{\sqrt{1+\sigma^{(0)}} - 1}{2} N(N - 1),$$
  yielding the ergodic saddle-gap denominator $m \bigl(N + \frac{\sqrt{1+\sigma^{(0)}} - 1}{2} N(N - 1)\bigr)$ (with $\sigma^{(0)} \le 4/(m\tau^{(0)}\|A\|_{\mathrm{op}}^2)$). In contrast, the source expression omits the dependence on $\sigma^{(0)}$ / $m$ and multiplies the quadratic term by $\tau^{(0)}$; consequently it is not bounded above by $\sum_{j=0}^{N-1} w_j$ and can exceed $w_0 = 1$ even at $N = 1$ when $\tau^{(0)}$ is large, violating the ergodic saddle-point inequality even under the repaired step size $\sigma^{(0)} = 2/(m\tau^{(0)}\|A\|_{\mathrm{op}}^2)$.
- **Lean counterexample**: `counterexample_lasso_rate_formula` in [`Counterexamples.lean`](Papers/arxiv_2111_15426/Counterexamples.lean) sets $m = 2, n = 1$, $A = (1/10, 1/10)^T$ ($\|A\|_{\mathrm{op}} = 1/10$), $y = (1, 0)^T$, $\lambda = 1/20$, $\tau^{(0)} = 1/(2\|A\|_{\mathrm{op}}^2) = 50$, and repaired $\sigma^{(0)} = 2/(m\tau^{(0)}\|A\|_{\mathrm{op}}^2) = 2$, proving that at $N = 1$ the source polynomial evaluates to $51/2 > 1 = w_0$ and strictly violates the $N = 1$ ergodic saddle-gap inequality.
- **Amended theorems**: `lassoWeight_ge_linear`, `sum_lassoWeight_ge`, and `lasso_sublinear_rate_bound` in [`LassoConvergence.lean`](Papers/arxiv_2111_15426/LassoConvergence.lean), and `genConvex_sublinear_rate_bound` / `groupLasso_sublinear_rate_bound` in [`GeneralConvexConvergence.lean`](Papers/arxiv_2111_15426/GeneralConvexConvergence.lean) / [`GroupLasso.lean`](Papers/arxiv_2111_15426/GroupLasso.lean).

## Source & Attribution

- **Title**: *Efficient and robust high-dimensional sparse logistic regression via nonlinear primal-dual hybrid gradient algorithms*
- **Author(s)**: Jérôme Darbon, Gabriel P. Langlois
- **Copyright**: Copyright © 2021 Jérôme Darbon, Gabriel P. Langlois (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.15426 (`arXiv:2111.15426v2`, 2021-11-30); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX coverage**: Covers the full compiled preprint defined by `main.tex` (`1_introduction.tex` Sections 1–2, `2_methodology.tex` Section 3, and `5_Material-and-Methods.tex` Section 5; the `\input{3_examples.tex}` and `\input{4_conclusions.tex}` placeholders are commented out in `main.tex` and absent from the source archive).
- **Statement discrepancies & repairs**: Four scaling/rate discrepancies in `2_methodology.tex` are documented in `## Formalization Notes`, proved not holding as written via explicit compiling counterexamples in `Counterexamples.lean`, and proved in amended form in the convergence modules.
- **Parameter notation note (`2_methodology.tex` line 9 vs. line 97)**: In Eq. (1) (`1_introduction.tex`, line 38), `α = 0` corresponds to ridge regularization and `α = 1` corresponds to lasso regularization; `2_methodology.tex` line 97 uses `α = 1` for lasso (matching Eq. (1) and Eq. (11)), whereas `2_methodology.tex` line 9 briefly writes `(\alpha = 0)` for lasso. The formalization follows Eq. (1) and line 97 uniformly (`α = 1` for lasso, `α ∈ (0, 1)` for elastic net, `α = 0` for ridge).
- **Complexity & hardware remarks**: The asymptotic arithmetic complexity $O(T(m, n)\log(1/\varepsilon))$ and FPGA parallelism discussion are represented formally by exact iteration-count bounds (`elasticNet_complexity_log`, `elasticNet_objective_complexity_log_canonical`, `genStrong_complexity_log_canonical`, `genStrongEReal_complexity_log_canonical`, `groupElasticNet_complexity_log_canonical`) together with the closed-form $\ell_1 \to \ell_2$ operator norm identity `sSup_norm_adjoint_eq_matOpNorm` ($\|A\|_{\mathrm{op}} = \max_i \|x_i\|_2$); informal runtime hardware/circuit operation models are outside scope.

## Section-to-Module Mapping

| Source Section / Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 3: KL divergence Eq. (2), binary entropy conjugate Eq. (3), Bregman identity Eq. (7), Pinsker bounds, matrix operator norm Eq. (8) | [`Problem.lean`](Papers/arxiv_2111_15426/Problem.lean) | `l1Norm`, `logisticLoss1D`, `binaryNegEntropy1D`, `psiFun`, `gradPsi`, `fenchelConjugate_sum_logisticLoss`, `sum_logisticLoss_eq_sSup`, `klBregmanDiv`, `klBregmanDivReal_eq_bregman`, `two_mul_norm_sq_le_klBregmanDivReal`, `two_div_m_mul_l1Norm_sq_le_klBregmanDivReal`, `isStronglyConvexWrt_psiFunReal`, `matOpNorm`, `sSup_norm_adjoint_eq_matOpNorm` |
| Section 2 (Eq. (1)) & Section 3 (Eq. (4), Eq. (5), Eq. (11), Eq. (12)): primal & saddle-point existence/uniqueness | [`SaddlePoint.lean`](Papers/arxiv_2111_15426/SaddlePoint.lean) | `elasticNetPenalty`, `logisticObjective`, `existsUnique_isMinOn_logisticObjective`, `exists_isMinOn_lassoObjective`, `saddleLagrangian`, `IsSaddlePoint`, `isSaddlePoint_iff_optCond`, `existsUnique_isSaddlePoint_elasticNet`, `exists_isSaddlePoint_lasso` |
| Section 3 (Eq. (6), Eq. (10), Eq. (13), Eq. (14)) & Section 5: proximal subproblem derivations and explicit steps | [`ExplicitAlgorithm.lean`](Papers/arxiv_2111_15426/ExplicitAlgorithm.lean) | `dualProxObj`, `explicitDualNext`, `explicitDualLogit_eq_aux`, `isMaxOn_Ioo_dualProxObj_iff_eq_explicitDualNext`, `primalProxObj`, `explicitPrimalNext`, `isMinOn_primalProxObj_iff_eq_explicitPrimalNext`, `elasticNetSeq`, `lassoStepParams`, `lassoSeq`, `oneStep_saddle_gap_le` |
| Section 2 (lines 44–47) & Section 3 (lines 59–89, Eq. (9) repaired): elastic-net linear convergence, $O(\log(1/\varepsilon))$ complexity, iterate convergence, and residual limit | [`Convergence.lean`](Papers/arxiv_2111_15426/Convergence.lean) | `elasticNetContractRho`, `elasticNetSigma`, `elasticNetTau`, `elasticNet_linear_convergence`, `elasticNet_linear_convergence_canonical`, `elasticNet_complexity_log`, `elasticNet_objective_complexity_log_canonical`, `elasticNet_tendsto_residual_zero` |
| Section 3 (lines 107–136, Eq. (14) repaired): adaptive Lasso step-size invariants and $O(1/k^2)$ ergodic saddle-gap bound | [`LassoConvergence.lean`](Papers/arxiv_2111_15426/LassoConvergence.lean) | `lassoSigma0`, `lassoWeight`, `lassoWeight_ge_linear`, `sum_lassoWeight_ge`, `lasso_ergodic_gap_le`, `lasso_sublinear_rate_bound` |
| Section 3 (lines 128–136): Lasso dual $O(1/k^2)$ KL rate, residual limit, full primal–dual iterate convergence, and $m=6, n=2$ witness | [`LassoIterateConvergence.lean`](Papers/arxiv_2111_15426/LassoIterateConvergence.lean) | `lasso_dual_kl_rate_le`, `lasso_tendsto_dual`, `lasso_tendsto_residual_zero`, `lasso_tendsto_saddlePoint`, `lasso_tendsto_saddlePoint_canonical`, `nonVacuity_witness_elasticNet_and_lasso` |
| Section 3 (line 94): extension of Eq. (10) to finite-valued $\mu$-strongly convex penalties $R : \mathbb{R}^n \to \mathbb{R}$ | [`GeneralStrongPenalty.lean`](Papers/arxiv_2111_15426/GeneralStrongPenalty.lean) | `genStrongObjective`, `genStrongLagrangian`, `IsGenStrongSaddlePoint`, `existsUnique_isGenStrongSaddlePoint`, `genStrongPrimalNext`, `genStrongSeq`, `genStrong_linear_convergence_canonical`, `genStrong_complexity_log_canonical`, `genStrong_tendsto_residual_zero_canonical`, `genStrongSeq_eq_elasticNetSeq` |
| Section 3 (line 94): extension of Eq. (10) to general proper, LSC, $\mu$-strongly convex extended-real penalties $R : \mathbb{R}^n \to \overline{\mathbb{R}}$ | [`GeneralStrongEReal.lean`](Papers/arxiv_2111_15426/GeneralStrongEReal.lean) | `quadSub`, `strongConvexEReal_of_strongConvexOn`, `existsUnique_isMinOn_genObjective_of_strongConvex`, `existsUnique_isGenSaddlePoint_of_strongConvex`, `genStrongERealPrimalStep_variational_real`, `genStrongERealSeq`, `genStrongEReal_linear_convergence_canonical`, `genStrongEReal_complexity_log_canonical`, `genStrongEReal_tendsto_residual_zero_canonical`, `nonVacuity_witness_genStrongEReal` |
| Section 3 (line 138): extension of Eq. (14) to general proper, LSC, convex penalties $R : \mathbb{R}^n \to \overline{\mathbb{R}}$ | [`GeneralConvexPenalty.lean`](Papers/arxiv_2111_15426/GeneralConvexPenalty.lean) & [`GeneralConvexConvergence.lean`](Papers/arxiv_2111_15426/GeneralConvexConvergence.lean) | `genObjective`, `genLagrangianReal`, `IsGenSaddlePoint`, `genConvexPrimalNext`, `genConvexSeq`, `genConvexSeq_eq_lassoSeq`, `genConvex_sublinear_rate_bound`, `genConvex_dual_kl_rate_le`, `genConvex_tendsto_residual_zero`, `genConvex_tendsto_saddlePoint_of_exists_isMinOn` |
| Sections 2 & 3 (group lasso / group elastic-net specialization and $m=6, n=4$ witness) | [`GroupLasso.lean`](Papers/arxiv_2111_15426/GroupLasso.lean) | `groupPartitionEquiv`, `groupEquiv`, `groupL21Norm`, `groupLassoPenalty`, `groupElasticNetPenalty`, `groupPrimalNext`, `groupLassoSeq`, `groupElasticNetSeq`, `groupLasso_tendsto_saddlePoint_canonical`, `groupElasticNet_linear_convergence_canonical`, `nonVacuity_witness_groupLasso_and_groupElasticNet` |
| Section 3 formalization notes counterexamples | [`Counterexamples.lean`](Papers/arxiv_2111_15426/Counterexamples.lean) | `counterexample_pinsker_l1_m5`, `counterexample_elasticNet_rate_m20`, `counterexample_elasticNet_nonconvergence_m100`, `counterexample_lasso_nonconvergence_m100`, `counterexample_lasso_rate_formula` |

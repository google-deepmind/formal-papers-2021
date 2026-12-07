# Iteration Complexity Analysis of a Partial LQP-Based ADMM (`arXiv:2103.16752`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Jianchao Bai, Yuxue Ma, Hao Sun, and Miao Zhang, *Iteration complexity analysis of a partial LQP-based alternating direction method of multipliers* (`arXiv:2103.16752`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero megatheorems.

## Formalization Notes

### Statement Discrepancies & Formalization Notes (`arXiv:2103.16752`)

All references below are to `main.tex` (`arXiv:2103.16752`). Every discrepancy documented here is paired in `Papers/arxiv_2103_16752/Counterexamples.lean` with a machine-checked counterexample to the literal statement and a sharp repaired theorem in the main formalization modules.

### 1. Iteration Index Lower Bound ($k \ge 1$ / $\kappa \ge 1$) in Lemma 7, Theorems 3 and 5, and Corollary 3.1

- **Compiled locations**:
  - `main.tex` lines 824–833 (Lemma 7, Eq. (40)) and lines 887–901 (Theorem 3)
  - `main.tex` lines 936–955 (Corollary 3.1, Eqs. (46)–(47)) and lines 1033–1039 (Theorem 5, Eq. (52))
- **Discrepancy**:
  The statements do not restrict the iteration index to $k \ge 1$ (and Theorem 5 explicitly states $\kappa \ge 0, T > 0$). In the proof of Lemma 7 (`main.tex` lines 845–868), the argument invokes the first-order optimality condition of the $y$-subproblem at the previous iteration $k - 1$ together with the dual update $\lambda^k = \lambda^{k-1/2} - \tau\beta\mathbf{E}^k$, which are not available at $k = 0$ because $(x^0, y^0, \lambda^0)$ is an arbitrary initialization. At $k = 0$ (and $\kappa = 0, T > 0$ in Theorem 5), all terms in these inequalities are well-defined yet fail for valid initializations. (In Section 4, Lemma 8 and the repaired Theorem 8 explicitly contain $\mathbf{E}_y^k = y^k - y^{k-1}$, so $k \ge 1$ is required there for index well-definedness.)
- **Counterexamples & Sharp Repairs**:
  - In `Papers/arxiv_2103_16752/Counterexamples.lean` (`ceIter`), taking $p = 1$, $m_0 = n = d = 1$, $A_0 = [1]$, $B = [1]$, $b = [0]$, $f_0(x) = 0$, $g(y) = |y_0|$, $\mathcal{Y} = \mathbb{R}$, $\mu = \frac{1}{2}$, $\beta = 1$, $\alpha = 0$, $\tau = \frac{3}{2} \in \mathcal{K}$, $r_0 = 2$, and $(x^0, y^0, \lambda^0) = (1, -1, 0)$ satisfies all standing hypotheses (`ceIter_standing_hypotheses`), yet violates Lemma 7 (Eq. (40)) at $k = 0$ (`lemma7_k0_counterexample`), Theorem 3 at $k = 0$ (`theorem3_k0_counterexample`), and both parts of Corollary 3.1 (Eqs. (46)–(47)) at $k = 0$ (`corollary31_contraction_k0_counterexample`, `corollary31_vi_k0_counterexample`).
  - For Theorem 5 (Eq. (52)) with its explicit $T > 0$ requirement, `thm5CeIter` in `Papers/arxiv_2103_16752/Counterexamples.lean` takes $p = 1$, $m_0 = n = d = 1$, $A_0 = [1]$, $B = [1]$, $b = [0]$, $f_0(x) = 0$, $g(y) = 0$, $\mathcal{Y} = \mathbb{R}$, $\mu = \frac{1}{2}$, $\beta = 1$, $\alpha = 0$, $\tau = \frac{3}{2} \in \mathcal{K}$, $r_0 = \frac{7000}{54107}$ (with $\gamma = \frac{1}{10} > \frac{p-1}{1-\mu} = 0$), and $(x^0, y^0, \lambda^0) = \left(1, -1, -\frac{40699593}{5410700}\right)$ (so $\mathbf{E}^0 = 0$). It satisfies all standing hypotheses (`thm5CeIter_standing_hypotheses`), yet violates Theorem 5 at $\kappa = 0, T = 1 > 0$ tested at $w = (0, -6, -2) \in \mathcal{W}$ for all $\xi_3 \ge 0$ (`theorem5_kappa0_counterexample`).
  - Requiring `1 ≤ k` (and `1 ≤ κ` in Theorem 5 and Remark 2) restores exact validity (`y_subproblem_cross_bound`, `quadFormG_lower_bound`, `lyapunov_contraction_and_telescoping`, `ergodic_convergence_rate`, `ergodic_obj_feasibility_rate_xi`, `ergodic_obj_feasibility_rate`, `eadmm_y_subproblem_cross_bound`, `eadmm_quadFormG_lower_bound`, `eadmm_lyapunov_contraction_and_telescoping`, `eadmm_ergodic_convergence_rate`, `eadmm_ergodic_obj_feasibility_rate`).

### 2. Telescoping `y`-Step Term in Theorem 8

- **Compiled locations**:
  - `main.tex` lines 1347–1359 (Theorem 8) and lines 1378–1397
- **Discrepancy**:
  In the proof of Theorem 8 (`main.tex` lines 1384–1385), the remainder term is expanded as
  $$R_{xy} = \frac{2}{1+\alpha}\|\mathbf{E}_y^{k+1}\|_{D - L_g I}^2 - \frac{1-\alpha}{1+\alpha}\|\mathbf{E}_y^k\|_{D + L_g I}^2,$$
  and line 1389 concludes $R_{xy} \ge 0$ from $D \succeq \frac{3-\alpha}{1+\alpha}L_g I$. Because the two norms are evaluated at consecutive steps $\mathbf{E}_y^{k+1}$ and $\mathbf{E}_y^k$, the operator inequality $\frac{2}{1+\alpha}(D - L_g I) \succeq \frac{1-\alpha}{1+\alpha}(D + L_g I)$ instead yields
  $$R_{xy} \ge \xi_4\left(\|\mathbf{E}_y^{k+1}\|_{D + L_g I}^2 - \|\mathbf{E}_y^k\|_{D + L_g I}^2\right), \qquad \xi_4 := \frac{1-\alpha}{1+\alpha} > 0,$$
  which can be strictly negative at a single step $k \ge 1$ when $\|\mathbf{E}_y^{k+1}\| \ll \|\mathbf{E}_y^k\|$.
- **Counterexample & Sharp Repair**:
  - In `Papers/arxiv_2103_16752/Counterexamples.lean` (`eadmmCeIter`), taking $p = 1$, $m_0 = n = d = 1$, $A_0 = [1]$, $B = [1]$, $b = [1]$, $f_0(x) = 20|x_0 - 1|$, $g(y) = 0$, $h(y) = 0$, $L_g = \frac{1}{10}$, $\mu = \frac{1}{2}$, $\beta = 1$, $\alpha = 0$, $\tau = \frac{3}{2} \in \mathcal{K}$, $r_0 = 2$, $\sigma = \frac{13}{10}$, $D = \sigma I - \beta B^\top B = \frac{3}{10} I$, and $(x^0, y^0, \lambda^0) = \left(1, -\frac{26}{3}, \frac{13}{5}\right)$ (giving $(x^1, y^1, \lambda^1) = \left(1, 0, \frac{13}{5}\right)$ and $(x^2, y^2, \lambda^2) = \left(1, 2, -\frac{2}{5}\right)$) satisfies all standing hypotheses (`eadmmCeIter_standing_hypotheses`), yet at $k = 1$ (where $k \ge 1$ holds) gives $\|\mathbf{w}^1 - \tilde{\mathbf{w}}^1\|_{G_{\mathrm{ext}}}^2 = -\frac{6}{5} < 0$ while $\mathbf{E}^1 = 0$ and $\|\mathbf{E}^2\|^2 = 4$, refuting $4\xi_2 + 4\xi_3 \le -\frac{6}{5}$ for all $\xi_1, \xi_2 > 0$ and $\xi_3 \ge 0$ (`theorem8_missing_telescoping_counterexample`).
  - In `Papers/arxiv_2103_16752/ExtendedAdmmLowerBound.lean` (`eadmm_quadFormG_lower_bound`), including $\xi_4\left(\|\mathbf{E}_y^{k+1}\|_{D + L_g I}^2 - \|\mathbf{E}_y^k\|_{D + L_g I}^2\right)$ with $\xi_4 = \frac{1-\alpha}{1+\alpha} > 0$ makes Theorem 8 hold for all $k \ge 1$ and directly supplies the extended Lyapunov function in `ExtendedAdmmErgodic.lean` (`eadmm_lyapunov_contraction_and_telescoping`, `eadmm_ergodic_convergence_rate`, `eadmm_ergodic_obj_feasibility_rate`) and `ExtendedAdmmConvergence.lean` (`eadmm_global_convergence`, `eadmm_nonergodic_convergence_rate`).

### 3. Value-Lipschitz vs. Gradient-Lipschitz Formula in Section 4 (Eq. (57))

- **Compiled location**:
  - `main.tex` line 1154 (Eq. (57))
- **Discrepancy**:
  The prose states "the gradient of $g$ satisfies the Lipschitz condition, i.e., for any $y, \bar{y} \in \mathbb{R}^d$, there exists a constant $L_g > 0$ such that $\|g(y) - g(\bar{y})\| \le L_g \|y - \bar{y}\|$", writing $g$ instead of $\nabla g$ in the displayed norm bound before deducing the quadratic upper bound Eq. (57) via Taylor expansion.
- **Counterexample & Sharp Repair**:
  - `lipschitz_value_not_grad_counterexample` in `Papers/arxiv_2103_16752/Counterexamples.lean` proves that the smooth convex function $g(y) = \sqrt{y_0^2 + 1/16}$ satisfies the literal value-Lipschitz bound $|g(y) - g(\bar{y})| \le \|y - \bar{y}\|$ ($L_g = 1$) globally, yet violates $g(y) \le g(\bar{y}) + \langle \nabla g(\bar{y}), y - \bar{y}\rangle + \frac{L_g}{2}\|y - \bar{y}\|^2$ at $\bar{y} = 0, y = \frac{1}{4}$.
  - `lipschitz_grad_descent` and `smooth_convex_linearized_bound` in `Papers/arxiv_2103_16752/ExtendedAdmm.lean` state the intended gradient-Lipschitz hypothesis $\|\nabla g(y) - \nabla g(\bar{y})\| \le L_g \|y - \bar{y}\|$.

### 4. Omitted Convexity of $\theta$ and Continuity of $q$ in Lemma 1

- **Compiled location**:
  - `main.tex` lines 257–270 (Lemma 1)
- **Discrepancy**:
  Lemma 1 (cited from Lemma 2.1 of Li & Yuan 2015) asserts existence and uniqueness of a solution $z \in \mathbb{R}_{++}^n$ to the LQP variational inequality assuming $q$ is monotone and $\theta$ is closed and proper, omitting convexity of $\theta$ and continuity of $q$ (which are standing assumptions on the ambient problem in Li & Yuan 2015 and hold for all `ADMM-LQP` and `eADMM-LQP` subproblems in Sections 2–4).
- **Counterexample & Sharp Repair**:
  - `lemma1_nonconvex_theta_counterexample` in `Papers/arxiv_2103_16752/Counterexamples.lean` proves that for $d = 1$, $P = I$, $\mu = 1$, $\bar{z} = 1 \in \mathbb{R}_{++}^1$, $q = 0$, and the continuous proper nonconvex function $\theta(v) = -v_0^2$, the LQP variational inequality admits no solution in $\mathbb{R}_{++}^1$.
  - `existsUnique_posOrthant_lqp_vi` in `Papers/arxiv_2103_16752/LqpRegularizer.lean` adds `ConvexOn ℝ Set.univ θ` and `ContinuousOn q (nonnegOrthant d)` for existence and uniqueness, while `lqp_vi_unique` and `lqp_vi_fundamental_ineq` establish uniqueness and the fundamental LQP variational inequality of Lemma 1 without requiring convexity of $\theta$ or continuity of $q$.

## Source & Attribution

- **Title**: *Iteration complexity analysis of a partial LQP-based alternating direction method of multipliers*
- **Author(s)**: Jianchao Bai, Yuxue Ma, Hao Sun, Miao Zhang
- **Copyright**: Copyright © 2021 Jianchao Bai, Yuxue Ma, Hao Sun, Miao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.16752 (`arXiv:2103.16752v1`); arXiv math.NA (2021). Extracted source file: `main.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers 100% of the mathematical definitions, variational inequality characterizations, subproblem minimization-to-VI bridges, metric operator identities, lower-bound estimates, global iterate convergence proofs, and $O(1/T)$ ergodic / $O(1/k)$ nonergodic iteration complexity bounds for both `ADMM-LQP` (Sections 1–3) and the linearized proximal composite extension `eADMM-LQP` (Section 4) from `main.tex` under standard Lean axioms.

The three introductory motivating examples in Section 1 (traffic network equilibrium, sparse signal processing, and box-constrained linear programming) are motivating problem instances rather than formal theorems, and Section 5 consists of concluding remarks. All four literal statement discrepancies identified during line-by-line audit are documented in `## Formalization Notes` above and paired in `Papers/arxiv_2103_16752/Counterexamples.lean` with machine-checked counterexamples, while multi-block (`p = 2`) non-stationary joint non-vacuity witnesses are proved in `Papers/arxiv_2103_16752/NonVacuity.lean`.

## Module Map

| Module | Source Section | Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2103_16752.lean` | Umbrella | Re-exports all modules in `namespace Papers.arxiv_2103_16752`. |
| `Papers/arxiv_2103_16752/Defs.lean` | §1–§2 | Orthants, LQP regularizer $d(v,z)$ (`lqpRegVal`, `lqpReg`) and gradient $\phi'(\bar{z},z)$ (`lqpGrad`), problem carriers (`PrimalX`, `VarW`, `feasibleSet`, `primalObj`, `thetaObj`, `lagrangian`, `augLag`), $\mathrm{VI}(\Theta,\mathcal{J},\mathcal{W})$, dual stepsize region $\mathcal{K}$ (`stepsizeRegionK`), operators $N,Q,M,H,G$, and `AdmmLqpIterates`. |
| `Papers/arxiv_2103_16752/LqpRegularizer.lean` | §2 | Nonnegativity, strict definiteness, lower semicontinuity, gradient, and convexity of $d(\cdot,z)$ (Definition 1), composite first-order optimality (Lemma 2), and existence, uniqueness, and fundamental variational inequality for LQP subproblems (Lemma 1). |
| `Papers/arxiv_2103_16752/Preliminaries.lean` | §1–§2 | Skew-symmetry of $\mathcal{J}$ (Eq. (13)), saddle-point / componentwise VI / Minty / structured-gradient VI equivalences and closedness/convexity of $\mathcal{W}^*$ (Remark 1), subproblem minimization-to-VI bridges (`admm_y_subproblem_min_iff_vi`, `admm_x_subproblem_min_iff_vi`), prediction step VI (Lemma 3, Eq. (16)), and correction step identity (Lemma 4, Eq. (26)). |
| `Papers/arxiv_2103_16752/Contraction.lean` | §3.1 | Algebraic identities $HM = Q$ and $G = Q^\top + Q - M^\top HM - 2N$, symmetry and coercivity/positive-definiteness of $H$ (Lemma 5), variational descent (Theorem 1, Eq. (32)), and Fejér contraction (Theorem 2, Eq. (36)). |
| `Papers/arxiv_2103_16752/LowerBound.lean` | §3.2 | Block lower bound (Lemma 6, Eq. (39)), consecutive $y$-subproblem cross-term bound (Lemma 7, Eq. (40)), and complete lower bound on $\|\mathbf{w}^k - \tilde{\mathbf{w}}^k\|_G^2$ (Theorem 3). |
| `Papers/arxiv_2103_16752/Convergence.lean` | §3.3 | Lyapunov contraction (Corollary 3.1, Eqs. (46)–(47)), global iterate convergence (Theorem 4), ergodic $O(1/T)$ VI rate (Theorem 5, Eq. (52)), ergodic objective/feasibility rate (Remark 2, Eq. (54)), and nonergodic $O(1/k)$ rate (Theorem 6, Eq. (55)). |
| `Papers/arxiv_2103_16752/ExtendedAdmm.lean` | §4 | Lipschitz-gradient descent (Eq. (57)), linearized convex bound, proximal reformulation (Eq. (58), `eadmm_y_subproblem_prox_equiv`, `eadmm_y_subproblem_isMinOn_iff_prox`), `EAdmmLqpIterates`, extended operators $N_{\mathrm{ext}}, Q_{\mathrm{ext}}, H_{\mathrm{ext}}, G_{\mathrm{ext}}$, and descent/contraction (Theorem 7, Eq. (63)). |
| `Papers/arxiv_2103_16752/ExtendedAdmmLowerBound.lean` | §4 | Extended block/cross lower bounds (Eq. (64), Lemma 8, Theorem 8) for `eADMM-LQP`. |
| `Papers/arxiv_2103_16752/ExtendedAdmmErgodic.lean` | §4 | Extended Lyapunov contraction and $O(1/T)$ ergodic VI and objective/feasibility rates for `eADMM-LQP`. |
| `Papers/arxiv_2103_16752/ExtendedAdmmConvergence.lean` | §4 | Global iterate convergence and $O(1/k)$ nonergodic rate for `eADMM-LQP`. |
| `Papers/arxiv_2103_16752/Counterexamples.lean` | §2–§4 | Machine-checked counterexamples for all 4 statement discrepancies (`## Formalization Notes`). |
| `Papers/arxiv_2103_16752/NonVacuity.lean` | §3–§4 | Concrete two-block (`p = 2`) non-stationary joint non-vacuity witnesses for `ADMM-LQP` and `eADMM-LQP`. |

## Complete TeX-to-Lean Mapping

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Separable problem (Eq. (1)), augmented Lagrangian $\mathcal{L}_\beta$ (Eqs. (3)–(4)) | `feasibleSet`, `primalObj`, `thetaObj`, `lagrangian`, `augLag` | `Defs.lean` |
| LQP regularizer $d(v,z)$ (Definition 1) & gradient $\phi'(\bar{z},z)$ (Lemma 1) | `lqpRegVal`, `lqpReg`, `lqpGrad`, `lqpRegVal_nonneg`, `lqpRegVal_eq_zero_iff`, `lqpReg_nonneg`, `lqpReg_eq_zero_iff`, `lowerSemicontinuous_lqpReg`, `hasGradientAt_lqpRegVal`, `convexOn_lqpRegVal` | `Defs.lean`, `LqpRegularizer.lean` |
| Algorithm `ADMM-LQP` (Section 1) & stepsize region $\mathcal{K}$ (Eq. (7)) | `stepsizeRegionK`, `AdmmLqpIterates`, `wTilde`, `resE`, `resExSucc`, `resEySucc`, `admm_y_subproblem_min_iff_vi`, `admm_x_subproblem_min_iff_vi` | `Defs.lean`, `Preliminaries.lean` |
| Lemma 1 | `existsUnique_posOrthant_lqp_vi`, `lqp_vi_unique`, `lqp_vi_fundamental_ineq` | `LqpRegularizer.lean` |
| Lemma 2 | `isMinOn_add_iff_vi` | `LqpRegularizer.lean` |
| Saddle-point & VI formulation (Eqs. (8)–(9), (13)) | `viOp`, `IsSaddlePoint`, `IsVISol`, `viOp_skew`, `isSaddlePoint_iff_isVISol`, `isVISol_iff_components` | `Defs.lean`, `Preliminaries.lean` |
| Remark 1 (Eqs. (10)–(12), closed convex $\mathcal{W}^*$) | `isVISol_iff_structured_grad_vi`, `isVISol_iff_minty`, `convex_isVISol`, `isClosed_isVISol`, `lowerSemicontinuousOn_thetaObj` | `Preliminaries.lean` |
| Operators $N, Q, M, H, G$ (Eqs. (17)–(18), (26), (29), (33), (37)) | `opN`, `opQ`, `opM`, `opH`, `opG`, `opH_comp_opM`, `inner_opG_eq` | `Defs.lean`, `Contraction.lean` |
| Lemma 3 (Eq. (16)) | `prediction_step_vi` | `Preliminaries.lean` |
| Lemma 4 (Eq. (26)) | `correction_step_eq` | `Preliminaries.lean` |
| Lemma 5 (Eq. (30)) | `opH_isSymmetric`, `opG_isSymmetric`, `opH_coercive`, `opH_posDef` | `Contraction.lean` |
| Theorem 1 (Eq. (32)) | `basic_descent_ineq` | `Contraction.lean` |
| Theorem 2 (Eq. (36)) | `contraction_ineq` | `Contraction.lean` |
| Lemma 6 (Eq. (39)) | `quadFormG_lower_bound_step1` | `LowerBound.lean` |
| Lemma 7 (Eq. (40), $k \ge 1$) | `y_subproblem_cross_bound` | `LowerBound.lean` |
| Theorem 3 ($k \ge 1$) | `quadFormG_lower_bound` | `LowerBound.lean` |
| Corollary 3.1 (Eqs. (46)–(47), $k \ge 1$) | `lyapunov_contraction_and_telescoping` | `Convergence.lean` |
| Theorem 4 | `global_convergence` | `Convergence.lean` |
| Theorem 5 (Eq. (52), $\kappa \ge 1$) | `ergodicAvg`, `ergodic_convergence_rate` | `Convergence.lean` |
| Remark 2 (Eq. (54), $\kappa \ge 1$) | `ergodic_obj_feasibility_rate_xi`, `ergodic_obj_feasibility_rate` | `Convergence.lean` |
| Theorem 6 (Eq. (55)) | `nonergodic_convergence_rate` | `Convergence.lean` |
| Section 4 Lipschitz descent (Eq. (57)) & proximal step (Eq. (58)) | `lipschitz_grad_descent`, `smooth_convex_linearized_bound`, `eadmm_y_subproblem_prox_equiv`, `eadmm_y_subproblem_isMinOn_iff_prox` | `ExtendedAdmm.lean` |
| Algorithm `eADMM-LQP` & extended operators (Eqs. (59)–(62)) | `EAdmmLqpIterates`, `extOpN`, `extOpQ`, `extOpH`, `extOpG`, `extOpH_comp_opM`, `extOpH_isSymmetric`, `inner_extOpG_eq`, `extOpH_coercive` | `ExtendedAdmm.lean` |
| Theorem 7 (Eq. (63)) | `eadmm_prediction_step_vi`, `eadmm_descent_ineq`, `eadmm_contraction_ineq` | `ExtendedAdmm.lean` |
| Eq. (64) & Lemma 8 ($k \ge 1$) | `eadmm_quadFormG_lower_bound_step1`, `eadmm_y_subproblem_cross_bound` | `ExtendedAdmmLowerBound.lean` |
| Theorem 8 ($k \ge 1$) | `eadmm_quadFormG_lower_bound`, `eadmm_lyapunov_contraction_and_telescoping` | `ExtendedAdmmLowerBound.lean`, `ExtendedAdmmErgodic.lean` |
| Section 4 `eADMM-LQP` global, ergodic, and nonergodic convergence (lines 1400–1402) | `eadmm_ergodic_convergence_rate`, `eadmm_ergodic_obj_feasibility_rate`, `eadmm_global_convergence`, `eadmm_nonergodic_convergence_rate` | `ExtendedAdmmErgodic.lean`, `ExtendedAdmmConvergence.lean` |
| Formalization Notes counterexamples (`## Formalization Notes` §§1–4) | `lemma1_nonconvex_theta_counterexample`, `ceIter_standing_hypotheses`, `lemma7_k0_counterexample`, `theorem3_k0_counterexample`, `corollary31_contraction_k0_counterexample`, `corollary31_vi_k0_counterexample`, `thm5CeIter_standing_hypotheses`, `theorem5_kappa0_counterexample`, `lipschitz_value_not_grad_counterexample`, `eadmmCeIter_standing_hypotheses`, `theorem8_missing_telescoping_counterexample` | `Counterexamples.lean` |
| Multi-block ($p = 2$) joint non-vacuity witnesses | `twoBlockAdmmIter`, `twoBlock_admm_joint_nonvacuity`, `twoBlockEAdmmIter`, `twoBlock_eadmm_joint_nonvacuity` | `NonVacuity.lean` |

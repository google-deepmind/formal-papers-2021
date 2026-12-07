# Explicit Continuation Methods with L-BFGS Updating Formulas for Linearly Constrained Optimization Problems (`arXiv:2101.07055v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint `arXiv:2101.07055v1`, verified under standard Lean axioms
(`propext`, `Classical.choice`, and `Quot.sound`) and zero custom axioms or `sorry` placeholders.

## Source & Attribution

- **Title**: *Explicit continuation methods with L-BFGS updating formulas for linearly constrained optimization problems*
- **Authors / Creators**: Xin-long Luo, Jia-hui Lv, and Hang Xiao
- **Source**: `arXiv:2101.07055v1` (submitted January 18, 2021), https://arxiv.org/abs/2101.07055v1
- **Copyright**: Copyright © 2021 Xin-long Luo, Jia-hui Lv, Hang Xiao (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of
  Liability*) of CC BY 4.0, the licensed work and this adaptation are provided on an "as-is" and
  "as-available" basis, without warranties of any kind, express, implied, statutory, or otherwise.
- **Adaptation / Modification Notice**: The Lean 4 source files (`Papers/arxiv_2101_07055.lean` and
  `Papers/arxiv_2101_07055/*.lean`) together with `README.md` constitute an AI-generated
  formalization adapted and modified from the `arXiv:2101.07055v1` LaTeX preprint.
- **Non-Endorsement Notice**: Nothing in this formalization or documentation constitutes or implies
  permission to assert, or suggests, any endorsement, sponsorship, or approval by the original
  authors or licensors.

## Mathematical Scope

This formalization covers all analytical definitions, remarks, lemmas, convergence theorems,
stopping criteria, and Appendix A benchmark optimization problems in `arXiv:2101.07055v1` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no megatheorems or unproved
hypotheses. Empirical runtime timings and memory measurements from MATLAB experiments in Section 4
(Table 1 and Figure 1, `CnmTime.pdf`) are hardware-dependent empirical benchmarks rather than
mathematical propositions; the mathematical Stopping Criteria (54)–(55) of Section 4 and all ten test problems of
Appendix A (at arbitrary block multiplicity $d \ge 1$ as well as the specific large-scale dimensions
$n = 5000$ and $n = 4800$ of Table 1) are formalized and proved to satisfy global convergence and
finite-step $\ell^\infty$ KKT termination.

## Module Structure & Section Mapping

| Module | Paper Sections | Mathematical Content |
| :--- | :--- | :--- |
| `Papers/arxiv_2101_07055.lean` | Umbrella | Re-exports all 14 modules and summarizes source correspondence for `arXiv:2101.07055v1`. |
| `Papers/arxiv_2101_07055/Defs.lean` | Sections 1, 2.1–2.5 | Core definitions for constrained problem (1), KKT system (2)–(4), projector $P$, projected gradient flow, explicit continuation step, L-BFGS update, trust-region models, and Algorithm 1 state/parameters. |
| `Papers/arxiv_2101_07055/AlgorithmDefs.lean` | Sections 2.5, 3 | Adaptive time-step rule `eptctrNextDt`, step transition `eptctrStep`, iteration sequence `eptctrIter` / `eptctrSeq`, and constrained level set `constrainedLevelSet`. |
| `Papers/arxiv_2101_07055/ProjectedFlow.lean` | Sections 1, 2.1 | KKT optimality, DAE reduction (5)–(9), null-space orthogonal projector $P = I - A^\top (A A^\top)^{-1} A$ (10)–(12), reverse-order Moore–Penrose analysis and counterexample for (13), and generalized projected gradient flow (14) with Remarks 1–2. |
| `Papers/arxiv_2101_07055/GradientFlowQR.lean` | Sections 2.2, 2.4 | Explicit continuation update (18)–(19) with Remark 3, minimum-distance feasibility projection (32), and partitioned QR factorization formulas (28)–(32). |
| `Papers/arxiv_2101_07055/QuasiNewton.lean` | Section 2.3 | Safeguarded scaled memoryless L-BFGS matrix $H_{k+1}$ (20), scaling secant property, closed-form Sherman–Morrison–Woodbury inverse $B_{k+1} = H_{k+1}^{-1}$, Lemma 1 (positive definiteness and eigenvalues $> 1 / 2$), and matrix-free search direction (26)–(27). |
| `Papers/arxiv_2101_07055/QuasiNewtonBounds.lean` | Sections 2.3, 3 | Lipschitz secant eigenvalue and operator-norm upper bounds (42)–(45) and scalar L-BFGS curvature/norm estimates. |
| `Papers/arxiv_2101_07055/StepBounds.lean` | Section 3 | Cauchy-type model reduction (Lemma 2), non-convex exit-time segment bootstrap, inductive secant bounds, and uniform positive step-size lower bound (Lemma 3). |
| `Papers/arxiv_2101_07055/Convergence.lean` | Sections 3, 4 | Global stationarity convergence $\liminf_{k \to \infty} \|P \nabla f(x_k)\|_2 = 0$ (Theorem 1), subsequence extraction, and finite-step $\ell^\infty$ KKT/feasibility termination (54)–(55). |
| `Papers/arxiv_2101_07055/SecantCounterexample.lean` | Sections 2.5, 3 | Concrete counterexample proving that omitting $s_k = s_{k-1}$ upon trial-step rejection in Algorithm 1 line 17 violates the secant Lipschitz and eigenvalue bounds (43)–(44). |
| `Papers/arxiv_2101_07055/BenchmarkHelpers.lean` | Appendix A | Hessian-bound Lipschitz gradient lemma and blockwise smoothness/coercivity utilities for Appendix A problems. |
| `Papers/arxiv_2101_07055/Benchmarks.lean` | Appendix A | Definitions, full-row-rank proofs, $C^\infty$ smoothness, feasibility, lower bounds, and sublevel boundedness for Examples 1–5, plus the closed-form global minimum $(160 / 11) d$ for Example 1. |
| `Papers/arxiv_2101_07055/BenchmarksPart2.lean` | Appendix A | Definitions, full-row-rank proofs, $C^\infty$ smoothness, feasibility, lower bounds, and sublevel boundedness for Examples 6–10, plus strict non-convexity of Example 8. |
| `Papers/arxiv_2101_07055/Examples.lean` | Section 4 & Appendix A | Direct unconditional instantiation of Lemma 3, Theorem 1, and finite-step $\ell^\infty$ KKT stopping on Examples 1–10 for all block counts $d \ge 1$. |
| `Papers/arxiv_2101_07055/Table1Examples.lean` | Section 4 (Table 1) | Unconditional convergence instantiation at the Table 1 large-scale dimensions ($n = 5000$ and $n = 4800$), including the non-convex joint witness `Papers.arxiv_2101_07055.example8_table1_nonconvex_joint_witness`. |

## Key Formalized Results

- **Null-Space Projector & Generalized Projected Gradient Flow** (`ProjectedFlow.lean` & `GradientFlowQR.lean`):
  - `Papers.arxiv_2101_07055.projMatrix_eq_kerProjector`,
    `Papers.arxiv_2101_07055.l2_opNorm_projMatrix_eq_one`,
    `Papers.arxiv_2101_07055.pinv_projMatrix`: for full-row-rank $A \in \mathbb{R}^{m \times n}$,
    $P = I - A^\top (A A^\top)^{-1} A$ is the orthogonal projector onto $\ker A$, satisfies
    $P^+ = P$, and has Euclidean operator norm $\|P\|_2 = 1$ whenever $m < n$.
  - `Papers.arxiv_2101_07055.genProjGradFlow_preserves_constraint` and
    `Papers.arxiv_2101_07055.genProjGradFlow_antitoneOn_obj`: trajectories of
    $\dot{x}(t) = -P H(x(t)) P \nabla f(x(t))$ preserve $A x(t) = b$ and decrease $f(x(t))$
    monotonically, with equilibria on $\{A x = b\}$ and asymptotic trajectory limits coinciding with
    KKT points (`Papers.arxiv_2101_07055.isLinearKKT_of_genProjGradVec_eq_zero`,
    `Papers.arxiv_2101_07055.isLinearKKT_of_genProjGradFlow_tendsto`, and the non-degenerate flow
    witness `Papers.arxiv_2101_07055.genProjGradFlow_nondegenerate_witness`).
  - `Papers.arxiv_2101_07055.exists_partitioned_qr_transpose`,
    `Papers.arxiv_2101_07055.qrProjGrad_eq_projMatrix_toEuclideanLin`, and
    `Papers.arxiv_2101_07055.qrFeasibleInit_eq_feasibleInit`: partitioned QR identities for $P g_k$ and the
    unique minimum-norm feasible projection $x_0^F$.
- **Scaled Memoryless L-BFGS Matrix** (`QuasiNewton.lean` & `QuasiNewtonBounds.lean`):
  - `Papers.arxiv_2101_07055.inv_lbfgsMatrix`,
    `Papers.arxiv_2101_07055.posDef_lbfgsMatrix`, and
    `Papers.arxiv_2101_07055.half_lt_eigenvalues_lbfgsMatrix` (Lemma 1): $H_{k+1}$ has exact inverse
    $I - s_k s_k^\top / \|s_k\|_2^2 + y_k y_k^\top / \|y_k\|_2^2$ on the active curvature branch, is
    symmetric positive definite, and has all eigenvalues strictly greater than $1 / 2$.
  - `Papers.arxiv_2101_07055.eigenvalues_lbfgsMatrix_le_of_norm_le` and
    `Papers.arxiv_2101_07055.norm_toEuclideanLin_lbfgsMatrix_le`: under $\|y_k\|_2 \le L_c \|s_k\|_2$, all
    eigenvalues and the Euclidean operator norm of $H_{k+1}$ are bounded above by
    $\max\{1, 2 L_c^2 / \theta^2\}$.
- **Global Convergence Analysis** (`StepBounds.lean`, `Convergence.lean`, `SecantCounterexample.lean`, `Examples.lean`, `Table1Examples.lean`):
  - `Papers.arxiv_2101_07055.modelReduction_explicitContStep_ge` and
    `Papers.arxiv_2101_07055.modelReduction_eptctrIter_ge` (Lemma 2): predicted reduction satisfies
    $m_k(0) - m_k(s_k) \ge \frac{\Delta t_k}{4 (1 + \Delta t_k)} \|P \nabla f(x_k)\|_2^2$.
  - `Papers.arxiv_2101_07055.exists_eptctr_dt_lower_bound` (Lemma 3): using an exit-time bootstrap on
    $[0, 1]$ requiring Lipschitz continuity of $\nabla f$ only on the constrained level set $S_f$
    (without assuming convexity of $f$ or $S_f$), the adaptive time-steps satisfy
    $\Delta t_k \ge \gamma_2 \delta_{\Delta t} > 0$ for all $k \ge 1$.
  - `Papers.arxiv_2101_07055.eptctr_liminf_projGrad_eq_zero` (Theorem 1) and
    `Papers.arxiv_2101_07055.eptctr_exists_step_linf_tol`: when $f$ is bounded below on $S_f$,
    $\liminf_{k \to \infty} \|P \nabla f(x_k)\|_2 = 0$ and Algorithm 1 reaches the $\ell^\infty$
    KKT and feasibility tolerances (54)–(55) in finitely many steps for every $\varepsilon > 0$.

## Formalization Notes

Two statement discrepancies in `arXiv:2101.07055v1` (`ptctrlbfgs.tex`) are
documented with standard-Lean-axiom counterexamples on canonical Euclidean and matrix carriers together
with sharp repaired characterizations and downstream proofs:

1. **Reverse-order formula for the Moore–Penrose generalized inverse (Section 2.1, Eq. (13), `ptctrlbfgs.tex:303–307`)**:
   - *Source statement*: For the symmetric orthogonal projector $P = I - A^\top (A A^\top)^{-1} A$
     (with $P^+ = P$, Eq. (12)) and a full-rank matrix $B \in \mathbb{R}^{n \times n}$, Equation (13)
     states $(P B)^+ = B^+ P^+ = B^{-1} P$.
   - *Analysis and repair*: Because $P^\top = P$ and $P^2 = P$, $G = B^{-1} P$ always satisfies the
     first three Penrose conditions (`Papers.arxiv_2101_07055.isReflexiveInverse_projMatrix_mul_inv_mul`
     and `Papers.arxiv_2101_07055.isLeastSquaresInverse_projMatrix_mul_inv_mul`), i.e., $B^{-1} P$ is a
     Penrose $\{1, 2, 3\}$-inverse of $P B$. The fourth Penrose condition requires $G (P B) = B^{-1} P B$
     to be symmetric; even for full-row-rank $A$ ($0 < m < n$, $\|P\|_2 = 1$) and symmetric
     positive-definite $B$, $(P B)^+ = B^{-1} P$ holds if and only if $B^{-1} P B$ is symmetric
     (`Papers.arxiv_2101_07055.pinv_projMatrix_mul_eq_inv_mul_iff`), equivalently $B P = P B$ when
     $B \succ 0$ (`Papers.arxiv_2101_07055.pinv_projMatrix_mul_eq_inv_mul_iff_comm_of_posDef`).
     Taking $A = \begin{bmatrix} 1 & 0 \end{bmatrix}$ and $B = \begin{bmatrix} 2 & 1 \\ 1 & 1 \end{bmatrix} \succ 0$
     yields $(P B)^+ = \begin{bmatrix} 0 & 1/2 \\ 0 & 1/2 \end{bmatrix} \neq \begin{bmatrix} 0 & -1 \\ 0 & 2 \end{bmatrix} = B^{-1} P$,
     verified in `Papers.arxiv_2101_07055.pinv_projMatrix_mul_ne_inv_mul_projMatrix_counterexample`.
     Section 2.2 only invokes $(P \nabla^2 f(x_k))^+$ heuristically (`\approx` in Eq. (17)) to motivate
     the explicit continuation step (18), so downstream convergence proofs are unaffected.

2. **Retention of the secant displacement on rejected steps in Algorithm 1 (Section 2.5, `ptctrlbfgs.tex:768–789`; Lemma 3, Eqs. (43)–(44), `ptctrlbfgs.tex:903–911`)**:
   - *Source statement*: When a trial step is accepted ($\rho_k > \eta_a$), line 20 of Algorithm 1 sets
     $y_k = p_{g_{k+1}} - p_{g_k}$ and $s_k = x_{k+1} - x_k$. When a trial step is rejected
     ($\rho_k \le \eta_a$), line 17 writes $x_{k+1} = x_k$, $f_{k+1} = f_k$, $p_{g_{k+1}} = p_{g_k}$,
     $g_{k+1} = g_k$, and $y_k = y_{k-1}$ without explicitly resetting $s_k = s_{k-1}$.
   - *Analysis and repair*: If $s_k$ retains the rejected trial displacement while $y_k = y_{k-1}$ is
     kept from an earlier accepted step, then on the strongly convex quadratic
     $f(x_1, x_2, x_3) = \frac{101}{2} x_1^2 + \frac{303}{2} x_2^2 + \frac{1}{2} x_3^2$ subject to
     $x_3 = 0$ ($L_c = 303$, $A = \begin{bmatrix} 0 & 0 & 1 \end{bmatrix}$) with Algorithm 1's default
     parameters ($\eta_a = 10^{-6}$, $\eta_1 = 0.25$, $\gamma_1 = 2$, $\eta_2 = 0.75$, $\gamma_2 = 0.5$,
     $\theta = 10^{-6}$, $\Delta t_0 = 10^{-2}$) and feasible start $x_0 = (10^{12}, 1, 0)^\top$,
     step $0$ is accepted and step $1$ is rejected, violating both $\|y_1\|_2 \le L_c \|s_1\|_2$ (Eq. (43))
     and $\lambda_{\max}(H_2) \le \max\{1, 2 L_c^2 / \theta^2\}$ (Eq. (44)), verified in
     `Papers.arxiv_2101_07055.literal_unreset_step_violates_secant_and_eigenvalue_bounds`.
     Retaining both components $(s_k, y_k) = (s_{k-1}, y_{k-1})$ of the last accepted secant pair on
     rejected steps (`Papers.arxiv_2101_07055.eptctrStep`) preserves $\|y_k\|_2 \le L_c \|s_k\|_2$
     inductively (`Papers.arxiv_2101_07055.norm_eptctrIter_y_le`) and establishes Lemma 3
     (`Papers.arxiv_2101_07055.exists_eptctr_dt_lower_bound`) and Theorem 1
     (`Papers.arxiv_2101_07055.eptctr_liminf_projGrad_eq_zero`) in full.

3. **Additional clarifications and typographical notes in `arXiv:2101.07055v1`**:
   - In Section 2.1 Eq. (11) (`ptctrlbfgs.tex:296`), $\|P\|_2 = 1$ requires $m < n$
     (`Fintype.card m < Fintype.card n`, `Papers.arxiv_2101_07055.l2_opNorm_projMatrix_eq_one`),
     whereas for square full-rank $A$ ($m = n$), $P = 0$ and $\|P\|_2 = 0$
     (`Papers.arxiv_2101_07055.l2_opNorm_projMatrix_eq_zero_of_card_eq`); in general $\|P\|_2 \le 1$
     (`Papers.arxiv_2101_07055.l2_opNorm_projMatrix_le_one`).
   - In Section 2.3 prose (`ptctrlbfgs.tex:478,485`), the curvature safeguard is written
     $|s_k^\top y_k| \ge \theta \|s_k\|_2^2$, whereas Eq. (20) (`ptctrlbfgs.tex:466`) and Algorithm 1 line 9
     (`ptctrlbfgs.tex:768`) specify strict inequality $|s_k^\top y_k| > \theta \|s_k\|_2^2$ (matching Eq. (20)
     and Algorithm 1 in `Papers.arxiv_2101_07055.lbfgsMatrix`, where the safeguard is $|s_k^\top y_k| > \theta \|s_k\|_2^2$
     and $P s_k = s_k$, $P y_k = y_k$).
   - In Lemma 3 Eq. (44) (`ptctrlbfgs.tex:910`), the strict inequality $\mu_i^k < 2 L_c^2 / \theta^2$
     holds on the active curvature branch; across both branches of Eq. (20) (including $H_k = I$), the
     sharp uniform bound is $\mu_i^k \le \max\{1, 2 L_c^2 / \theta^2\}$
     (`Papers.arxiv_2101_07055.eigenvalues_lbfgsMatrix_le_of_norm_le`).
   - In Theorem 1 Eqs. (52)–(53) (`ptctrlbfgs.tex:1011,1023`), the exponent $2$ on $\|P g_{k_i}\|$ is
     omitted when substituting Lemma 2; using $\|P g_{k_i}\|_2^2$ establishes the stated conclusion
     $\liminf_{k \to \infty} \|P g_k\|_2 = 0$ unchanged.
   - In Section 4 Table 1 (`ptctrlbfgs.tex:1101`), Example 2 is listed with $m = n / 2$ in the table row
     whereas Appendix A (`ptctrlbfgs.tex:1208`) defines Example 2 with $m = n / 3$; our formalization
     follows Appendix A (`m = 2 * d`, `n = 6 * d`, e.g., $d = 800$, $n = 4800$, where $m = 1600 = n / 3$).
   - In Section 4 Table 1 (`ptctrlbfgs.tex:1111`), Example 7 initializes $x_0 = (2, 2, 0, \dots, 0)^\top$,
     which is already feasible when $d = 1$ ($n = 2$, $m = 1$) and infeasible for $d \ge 2$ ($n \ge 4$,
     verified in `Papers.arxiv_2101_07055.example7Init_not_mem_linearFeasibleSet`). Similarly,
     Example 8 initializes $x_0 = (3/2, 0, \dots, 0)^\top$, which is already feasible when $d = 1$
     ($n = 3$, $m = 1$) and infeasible for $d \ge 2$ (`Papers.arxiv_2101_07055.example8Init_not_mem_linearFeasibleSet`).
     Both are infeasible at the Table 1 dimensions $n = 5000$ ($d = 2500$) and $n = 4800$ ($d = 1600$).

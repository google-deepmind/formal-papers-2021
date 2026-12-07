# Stream Distributed Coded Computing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alejandro Cohen, Guillaume Thiran, Homa Esfahanizadeh, and Muriel Médard,
*Stream Distributed Coded Computing* (`arXiv:2103.01921v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Seven statement discrepancies (covering ten individual failure modes) identified in
`arXiv:2103.01921v1` are documented with compiling Lean counterexamples and amended theorems in
`## Formalization Notes`.

All citations below refer to the compiled LaTeX source `main.tex`
of Alejandro Cohen, Guillaume Thiran, Homa Esfahanizadeh, and Muriel Médard, *Stream Distributed
Coded Computing* (`arXiv:2103.01921v1`). Every item is backed by a compiling Lean 4
counterexample on canonical model carriers and a amended theorem proved in
`Papers.arxiv_2103_01921`.

### 1. Execution Delay Formula (`\eqref{equ:Dexe}`, Section 4.1, line 427)

- **Source statement**: Line 423 defines $E[T_{\mathrm{enc}}]$ and $E[T_{\mathrm{dec}}]$ as the
  average master encoding time and fusion decoding time per job, respectively, and line 427 prints
  $$D_{\mathrm{exe}} = D_{\mathrm{comp}} + D_{\mathrm{comm}} + E[T_{\mathrm{enc}}] + E[T_{\mathrm{enc}}],$$
  repeating $E[T_{\mathrm{enc}}]$ in place of $E[T_{\mathrm{dec}}]$.
- **Lean witness**: `printedAvgExecDelay_ne_clusterAvgExecDelay_witness` in
  `Papers/arxiv_2103_01921/SystemModel.lean` instantiates admissible $M/M/1$ workers (`mm1Worker 2 400`,
  `mm1Worker 1 400`) and a PolyDot job specification `polyDotJobSpec 1 1 1 1 100 400`
  ($E[T_{\mathrm{enc}}] = 1/100$, $E[T_{\mathrm{dec}}] = 1/200$) satisfying `NoBottleneck`,
  `IsSystemStable`, and `IsWorkerStable`, showing `printedAvgExecDelay - clusterAvgExecDelay = 1 / 200`.
- **Formalized statement**: `clusterAvgExecDelay` (`D_comp + D_comm + E[T_enc] + E[T_dec]`),
  verified in `clusterAvgExecDelay_eq_avgExecDelay` and `existsUnique_min_clusterAvgExecDelay`.

### 2. Zero-Communication $M/M/1$ Cutoff Theorem (``, Section 4.1, lines 477–489, and Appendix C)

Theorem `` assumes $r_1^{\mathrm{comp}} \ge r_2^{\mathrm{comp}} \ge \dots \ge r_P^{\mathrm{comp}}$ and states that the zero-communication optimal split has the prefix form $\phi_p = r_p^{\mathrm{comp}}(1 - 1/\sqrt{\eta r_p^{\mathrm{comp}}})$ for $p \le p^*$ and $\phi_p = \underline{\phi}_p$ otherwise, where $p^* \in \{1, \dots, P\}$ satisfies
$$\frac{r_{p^*}^{\mathrm{comp}}}{(r_{p^*}^{\mathrm{comp}} - \underline{\phi}_{p^*})^2} < \eta(p^*) \le \frac{r_{p^*+1}^{\mathrm{comp}}}{(r_{p^*+1}^{\mathrm{comp}} - \underline{\phi}_{p^*+1})^2}, \qquad \eta(p^+) \triangleq \left(\frac{\sum_{p=1}^{p^+} \sqrt{r_p^{\mathrm{comp}}}}{\sum_{p=1}^{p^+} r_p^{\mathrm{comp}} + \sum_{p=p^++1}^P \underline{\phi}_p - 1}\right)^2.$$
Four distinct boundary/hypothesis conditions are needed for this characterization to hold:

1. **Heterogeneous lower bounds $\underline{\phi}_p$**: Sorting $r_p^{\mathrm{comp}}$ in non-increasing
   order does not sort the activation threshold $\theta_p = r_p^{\mathrm{comp}} / (r_p^{\mathrm{comp}} - \underline{\phi}_p)^2$ when $\underline{\phi}_p$ varies with $p$. In `counterexample_heterogeneous_phiLo` (`Papers/arxiv_2103_01921/OptimalSplit.lean`), with $P = 2$, $r = (2, 1)$, and $\underline{\phi} = (9/10, 0)$, we have $\theta_1 = 200/121 > 1 = \theta_2$; the unique optimal split is $\phi^* = (9/10, 1/10)$ (inactive at worker $1$ and active at worker $2$), which cannot be written as an active prefix $\{1, \dots, p^*\}$ for any $p^* \in \{1, 2\}$ and $\eta > 0$.
2. **Upper boundary $p^* = P$**: When all workers are active ($p^* = P$), the upper inequality $\eta(p^*) \le \theta_{p^*+1}$ references an out-of-range worker $P + 1$. In `counterexample_missing_pStar_eq_P` (`Papers/arxiv_2103_01921/OptimalSplit.lean`), with $P = 2$, $r = (2, 2)$, and $\underline{\phi} = (0, 0)$, the unique optimal split is $(1/2, 1/2)$ ($p^* = 2 = P$), while $p^* = 1$ fails $\eta(1) \le \theta_2$ ($\eta(1) = 2 > 1/2 = \theta_2$).
3. **Boundary $\sum_{p=1}^P \underline{\phi}_p = 1$**: Appendix C assumes $\sum_{p=1}^P \underline{\phi}_p < 1$; when $\sum_{p=1}^P \underline{\phi}_p = 1$, the unique feasible split is $\phi = \underline{\phi}$, and no $p^* \in \{1, \dots, P\}$ satisfies $\theta_{p^*} < \eta(p^*)$. In `counterexample_sum_phiLo_eq_one` (`Papers/arxiv_2103_01921/OptimalSplit.lean`), with $P = 2$, $r = (2, 1)$, and $\underline{\phi} = (1/2, 1/2)$, $\eta(1) = 8/9 = \theta_1$ and $\eta(2) = ((1 + \sqrt{2})/2)^2 < 4 = \theta_2$.
4. **Nonpositive prefix denominator in $\eta(p^+)$**: Deriving $\eta(p^+)$ by squaring $\sum_{p=1}^{p^+} \sqrt{r_p^{\mathrm{comp}} / \eta} = \sum_{p=1}^{p^+} r_p^{\mathrm{comp}} + \sum_{p=p^++1}^P \underline{\phi}_p - 1$ requires the right-hand side to be strictly positive. Without that guard, a cutoff $p^*$ with nonpositive denominator can satisfy $\theta_{p^*} < \eta(p^*) \le \theta_{p^*+1}$ yet produce a vector whose coordinates do not sum to $1$. In `counterexample_negative_denom_cutoff` (`Papers/arxiv_2103_01921/OptimalSplit.lean`), with $P = 3$, $r = (11/20, 1/4, 1/4)$, and $\underline{\phi} = (0, 0, 0)$, $p^* = 1$ gives denominator $-9/20 < 0$ and $\eta(1) = 220/81 \in (20/11, 4]$, while the resulting vector $(1/10, 0, 0)$ sums to $1/10 \ne 1$.

- **Amended theorems**: `optSplitNoComm_mm1_repaired_general` (ordering workers by $\theta_p = r_p^{\mathrm{comp}} / (r_p^{\mathrm{comp}} - \underline{\phi}_p)^2$ with $\sum_p \underline{\phi}_p < 1$, positive denominator, and $p^* = P$ disjunction) and `optSplitNoComm_mm1_repaired_const` / `optSplitNoComm_mm1Worker_repaired_const` (for uniform $\underline{\phi}_p \equiv \underline{\phi}$ with $P\underline{\phi} < 1$, where $r_1^{\mathrm{comp}} \ge \dots \ge r_P^{\mathrm{comp}}$ implies $\theta_1 \le \dots \le \theta_P$).

### 3. $\Lambda$-Step Batch EWMA Weights (Section 5.1, lines 558–559)

- **Source statement**: Iterating the one-step EWMA recurrences $E_p(l) := (1-\alpha)E_p(l-1) + \alpha u_p(l)$ and $S_p(l) := (1-\beta)S_p(l-1) + \beta u_p^2(l)$ (lines 551–552, where the left-hand side prints index $t$ for $l$) across $\Lambda$ steps is written on lines 558–559 as
  $$E_p(l) := (1-\alpha)^\Lambda E_p(l-\Lambda) + \sum_{i=1}^{\Lambda} (1-\alpha)^{\Lambda-i}\alpha^i u_p(l-i+1),$$
  and analogously for $S_p(l)$ (with $t$ printed on the left-hand side).
- **Discrepancy & Lean witness**: Unrolling the one-step linear recurrence $\Lambda$ times yields geometric weights $(1-\alpha)^{i-1}\alpha$ on $u_p(l-i+1)$ (`ewmaConst_add_eq`), whose weights $(1-\alpha)^\Lambda + \sum_{i=1}^\Lambda (1-\alpha)^{i-1}\alpha$ sum to $1$. In the printed formula, replacing $\alpha$ by $\alpha^i$ and $(1-\alpha)^{i-1}$ by $(1-\alpha)^{\Lambda-i}$ produces weights summing to strictly less than $1$ for every $\Lambda \ge 2$ and $\alpha \in (0, 1)$ (`printedBatchEwma_weights_lt_one` in `Papers/arxiv_2103_01921/Feedback.lean`). In `printedBatchEwma_ne_ewmaConst_witness`, for $\Lambda = 2$, $\alpha = 1/2$, initial estimate $1$, and constant task realizations $u_p \equiv 1$, the printed formula evaluates to $3/4 \ne 1$.
- **Formalized statement**: `ewmaConst_add_eq` and `ewmaConst_add_const_signal`.

### 4. Task-to-Job Moment Scaling in Equation (4) (Section 5.1, line 564)

- **Source statement**: With $U_p$ denoting the single-task service time and $T_p$ the full-job service time across $K\Omega$ tasks, the numbered equation at line 564 prints
  $$E[T_p] = \frac{E_P(l)}{K\Omega}, \qquad E[T_p^2] \simeq \frac{S_P(l)}{K^2\Omega^2},$$
  dividing the task-moment estimates by $K\Omega$ and $K^2\Omega^2$ (with capital subscript $P$ in place of $p$).
- **Discrepancy & Lean witness**: Because each unpurged job comprises $K\Omega$ tasks, the full-job service time scales linearly with $K\Omega$, not inversely—as confirmed five lines later in Example 3 (line 571), where $E[U_p] = C / (K\Omega\tilde{\mu}_p)$ and $E[T_p(1)] = C / \tilde{\mu}_p = K\Omega \cdot E[U_p]$. In `printedJobMeanFromTask_ne_jobMeanFromTask_witness` (`Papers/arxiv_2103_01921/Feedback.lean`), for $K = 2$, $\Omega = 3/2$ ($K\Omega = 3$), $\tilde{\mu}_p = 1$, and $C = 6$, the task moments are $E[U_p] = 2$ and $E[U_p^2] = 8$, so `printedJobMeanFromTask` gives $2/3$ (vs. `jobMeanFromTask` and `integral_gammaWorkerServiceLaw` at $\phi_p = 1$ giving $6$) and `printedJobSecondFromTask` gives $8/9$ (vs. `jobSecondMomentFromTasks` and `integral_sq_gammaWorkerServiceLaw` at $\phi_p = 1$ giving $48$).
- **Formalized statement**: `jobMeanFromTask` ($K\Omega \cdot E_p(l)$) and `jobSecondMomentFromTasks` ($K\Omega \cdot S_p(l) + K\Omega(K\Omega - 1)E_p(l)^2$, with proportional approximation $(K\Omega)^2 S_p(l)$ in `jobSecondMomentProportional`), proved in `integral_sum_tasks_eq_jobMeanFromTask`, `integral_sq_sum_tasks_eq_jobSecondMomentFromTasks`, and `jobMoments_from_gammaTaskLaw_eq_fullJob`.

### 5. Reinforcement Task Budget Scaling (Section 5.2, Algorithm 2, lines 602–603 and 626–628)

- **Source statement**: Algorithm 2 defines
  $$M_j \triangleq \max\{(K(\Omega - 1) - \mathcal{A}_j(l))\mu_N^j, 0\}$$
  (lines 602, 626), refers to $M_j$ as "the number of reinforcing tasks for the $j$-th job" (line 628), and assigns $\lceil M_j / (\mu_N^j E_l[T_p]) \rceil$ tasks to each backup worker $p \in \mathcal{P}_j$ (line 603), where $\mu_N^j = \sum_{p \in \mathcal{P}_j} (1 / E_l[T_p])$.
- **Discrepancy & Lean witness**: Because $M_j$ is multiplied by $\mu_N^j$, the factor $\mu_N^j$ cancels inside $M_j / (\mu_N^j E_l[T_p]) = (K(\Omega - 1) - \mathcal{A}_j(l)) / E_l[T_p]$, so summing the unrounded assignments over $p \in \mathcal{P}_j$ yields $(K(\Omega - 1) - \mathcal{A}_j(l))\mu_N^j$ (`sum_reinforceTask_unrounded_eq`) rather than the remaining supportive task count $K(\Omega - 1) - \mathcal{A}_j(l)$ whenever $\mu_N^j \ne 1$. In `printedReinforceBudget_ne_taskBudget_witness` (`Papers/arxiv_2103_01921/Feedback.lean`), for $K = 2$, $\Omega = 2$, $\mathcal{A}_j(l) = 1$, and a single backup worker with $E_l[T_p] = 1/2$ ($\mu_N^j = 2$), the printed rule assigns $2$ tasks rather than $K(\Omega - 1) - \mathcal{A}_j(l) = 1$.
- **Formalized statement**: `reinforceTaskBudget` ($\max\{K(\Omega - 1) - \mathcal{A}_j(l), 0\}$), whose rate-proportional shares $\lceil M_j^{\mathrm{task}} / (\mu_N^j E_l[T_p]) \rceil$ sum unrounded to $K(\Omega - 1) - \mathcal{A}_j(l)$ (`sum_reinforceTask_normalized_unrounded_eq`) and rounded to $[K(\Omega - 1) - \mathcal{A}_j(l), K(\Omega - 1) - \mathcal{A}_j(l) + |\mathcal{P}_j|)$ (`sum_reinforceTaskCount_normalized_bounds`).

### 6. Algorithm 2 Deficit Update Sign (Section 5.2, lines 597 and 615)

- **Source statement**: Algorithm 2 computes the missing service rate for job $j$ as
  $$\mu_{\Delta(j)} = \mu_E^j(l) + \mu_{FB}^j - \mu_R^j(l)$$
  (lines 597, 615), where $\mu_E^j(l)$ is the expected rate, $\mu_R^j(l)$ is the realized rate, and $\mu_{FB}^j$ accumulates the backup service rate $\mu_N^j$ already assigned via $\mu_{FB}^j := \mu_{FB}^j + \mu_N^j$ (lines 604, 630).
- **Discrepancy & Lean witness**: Since $\mu_{FB}^j \ge 0$ records the computation rate already compensated by prior feedback rounds, adding $+\mu_{FB}^j$ instead of subtracting $-\mu_{FB}^j$ increases $\mu_{\Delta(j)}$ by $+\mu_N^j$ after each reinforcement step (`printedRateDeficit_update`). In `printedRateDeficit_amplification_witness` (`Papers/arxiv_2103_01921/Feedback.lean`), with $\mu_E^j = 3/2$, $\mu_R^j = 5/8$ (deficit $7/8$), and backup rate $\mu_N^j = 1/2$, updating $\mu_{FB}^j := 0 + 1/2$ increases `printedRateDeficit` from $7/8$ to $11/8$, whereas `repairedRateDeficit` ($\mu_E^j(l) - \mu_R^j(l) - \mu_{FB}^j$) decreases from $7/8$ to $3/8$.
- **Formalized statement**: `repairedRateDeficit` (`repairedRateDeficit_update_bounds` and multi-round invariant `repairedRateDeficit_cumRate_nonneg`).

### 7. PolyDot Target Coefficient Exponent (Appendix A, ``, line 793)

- **Source statement**: With $0$-based block indices $i, l \in \{0, \dots, t - 1\}$, line 793 states that the fusion node extracts the coefficient of
  $$x^{t(2s-1)(l-1) + t(s-1) + i - 1}$$
  in $\mathcal{P}_{\mathbf{C}}(x)$ to recover block $(i, l)$ of $\mathbf{C} = \mathbf{A}\mathbf{B}$.
- **Discrepancy & Lean witness**: Expanding $\mathcal{P}_{\mathbf{C}}(x) = \mathcal{P}_{\mathbf{A}}(x)\mathcal{P}_{\mathbf{B}}(x)$ on line 795 at $j - k = 0$ shows that the coefficient of $\sum_{k=0}^{s-1} \mathbf{A}_{i,k}\mathbf{B}_{k,l}$ sits at exponent $t(2s-1)l + t(s-1) + i$ (`polyDotTargetExp`). For all integers $s, t \ge 1$, the line-793 exponent `polyDotLine793IntExp` evaluates at $(i, l) = (0, 0)$ to $-(ts + 1) < 0$ (`polyDotLine793IntExp_neg_at_zero`, specifically $-5$ at $s = t = 2$). Moreover, in `polyDotLine793_mismatch_witness` (`Papers/arxiv_2103_01921/PolyDot.lean`), for $s = t = 2$ over $\mathbb{Q}$ at $(i, l) = (1, 1)$, the line-793 exponent evaluates to $2$, extracting block $(0, 0)$ (entry $1$) instead of block $(1, 1)$ (entry $2$), whereas the unshifted exponent $9$ recovers block $(1, 1)$.
- **Formalized statement**: `polyDotTargetExp`, proved in `coeffMatrixPoly_polyDotC_target` and `polyDotDecode_eq_mul`.

## Source & Attribution

- **Title**: *Stream Distributed Coded Computing*
- **Author(s)**: Alejandro Cohen, Guillaume Thiran, Homa Esfahanizadeh, Muriel Médard
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2103.01921 (`arXiv:2103.01921v1`); arXiv cs.IT (2021)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, optimization problems, theorems,
corollaries, examples, algorithms, and proofs in `arXiv:2103.01921v1` (Sections 3–5 and
Appendices A–C), built on stationary $M/G/1$ Pollaczek–Khinchin queueing theory in
`PaperLib.Probability.Queueing.PollaczekKhinchin` and exported through the umbrella module
`Papers.arxiv_2103_01921`:

- **Stationary $M/G/1$ queueing foundation (`PaperLib.Probability.Queueing.PollaczekKhinchin`)**:
  Loynes stationary waiting-time law `mg1StationaryWait`, Laplace–Stieltjes transform
  `mg1WaitLaplace_eq`, finite-mean integrability under $L^2$ service times, exact
  Pollaczek–Khinchin mean waiting and response time formulas (`integral_id_mg1StationaryWait`,
  `integral_id_add_mg1StationaryWait`), and closed-form $M/M/1$, $M/D/1$, and $M/\Gamma/1$
  specializations.
- **System model & queueing-to-optimization bridge (`Papers.arxiv_2103_01921.SystemModel`)**:
  homogeneous Poisson job arrival process `arrivalCount` via `IsPoissonRandomMeasure`,
  heterogeneous worker nodes `WorkerNode` and job specifications `JobSpec`, scaled service
  distributions `WorkerNode.scaledServiceLaw`, task generation and admissibility/stability
  conditions (`IsAdmissibleWorker`, `NoBottleneck`, `IsSystemStable`, `IsWorkerStable`), and
  exact identification of the cluster-averaged $M/G/1$ response time with the convex optimization
  objective (`clusterAvgCompDelay_eq_integral_mg1StationaryWait`, `clusterAvgExecDelay`).
- **Convex load-splitting optimization (`Papers.arxiv_2103_01921.OptimalSplit`)**:
  strict convexity of the queueing delay objective (`strictConvexOn_splitObj_univ`), existence
  and uniqueness of the water-filling optimal load split (`optSplitCoord`,
  `existsUnique_min_splitObj`), zero-communication limit as transmission rates $c_p \to \infty$
  (`tendsto_optSplit_noComm`), repaired $M/M/1$ prefix characterization
  (`optSplitNoComm_mm1_repaired_general`, `optSplitNoComm_mm1_repaired_const`), and four
  counterexamples for boundary and heterogeneity hypotheses in the zero-communication theorem.
- **Worker selection, joint scheduling & PolyDot integration (`Papers.arxiv_2103_01921.Scheduling`)**:
  valid-worker prefix selection (`selectedWorkerCount`, `selectedWorkers`,
  `existsUnique_min_workerPrefix`), cardinality optimality among all admissible worker subsets
  (`selectedWorkerCount_le_card_of_valid_subset`), stability and admissibility guarantees,
  two-stage joint code-and-split optimality (`exists_alg1_optCode`, `alg1_joint_optimality`), and
  end-to-end PolyDot matrix-multiplication witnesses (`polyDot_scheduling_end_to_end_witness`).
- **Feedback tracking & posteriori job reinforcement (`Papers.arxiv_2103_01921.Feedback`)**:
  one-step and $\Lambda$-step EWMA moment estimators (`ewmaSeq`, `ewmaConst`,
  `ewmaSeq_inv_step_eq_avg` at $\alpha = \beta = 1/l$), task-to-job moment scaling, Gamma
  task/job service-time moments and $1/(K\Omega\underline{\phi}_p)$ relative-error asymptotics
  (`gammaTaskLaw`, `gammaWorkerServiceLaw`), backup-worker subset-sum selection
  (`exists_optimal_backup_subset`), ceiling task allocation bounds
  (`sum_reinforceTaskCount_normalized_bounds`), and repaired deficit tracking
  (`repairedRateDeficit_cumRate_nonneg`).
- **PolyDot coded matrix multiplication (`Papers.arxiv_2103_01921.PolyDot`)**:
  block-matrix assembly and multiplication (`assembleBlockMatrix_mul`), coded matrix polynomials
  (`polyDotA`, `polyDotB`, `polyDotC`), degree bound `polyDotC_degree_lt`, target coefficient
  recovery `coeffMatrixPoly_polyDotC_target`, Lagrange interpolation decoding over arbitrary fields
  (`polyDotDecode_eq_mul`, `polyDotDecode_square_eq_mul`), and PolyDot complexity parameters.

The empirical MATLAB/PGFPlots numerical plots in Section 6 (which evaluate these closed-form
expressions across synthetic worker configurations) are outside the formal scope; exact
rational and $M/M/1$ analytical instances are verified in `SystemModel.lean` and
`Scheduling.lean`.

## Section-to-Module Mapping

| Source Location (`arXiv:2103.01921v1`) | Mathematical Content | Lean Module & Key Declarations |
|:--- |:--- |:--- |
| Sec. 3 (``, Table 1) | Poisson arrivals, heterogeneous workers, scaled service laws, job delay bound | `SystemModel`: `arrivalCount`, `WorkerNode`, `JobSpec`, `WorkerNode.scaledServiceLaw`, `avgJobCompTime_le_inv_rate` |
| Sec. 4 preamble (``–``) | Task generation rate $K\Omega$, bottleneck admissibility, system and worker stability | `SystemModel`: `JobSpec.taskGenRate`, `IsAdmissibleWorker`, `NoBottleneck`, `IsSystemStable`, `IsWorkerStable`, `isSystemStable_of_isWorkerStable` |
| Sec. 4.1 (`\eqref{equ:Dexe}`, ``, ``, App. B) | Pollaczek–Khinchin delay bridge, execution delay, strict convexity, uniqueness | `PollaczekKhinchin` & `SystemModel` & `OptimalSplit`: `integral_id_add_mg1StationaryWait`, `clusterAvgExecDelay`, `strictConvexOn_splitObj_univ` |
| Sec. 4.1 (``, Ex. 1, ``, ``, App. C) | Water-filling KKT solution, $M/M/1$ specialization, $c_p \to \infty$ limit, repaired $M/M/1$ prefix theorem | `OptimalSplit` & `SystemModel`: `optSplitCoord`, `existsUnique_min_splitObj`, `tendsto_optSplit_noComm`, `optSplitNoComm_mm1_repaired_const`, `optSplitNoComm_mm1Worker_repaired_const` |
| Sec. 4.2 (``, ``) | Valid-worker prefix selection, cardinality optimality, two-stage joint code-and-split optimization | `Scheduling`: `selectedWorkerCount`, `selectedWorkers`, `selectedWorkerCount_le_card_of_valid_subset`, `alg1_joint_optimality` |
| Sec. 4.2 (``) & App. A (``) | PolyDot block polynomials, degree bound, Lagrange decoding, code parameters, end-to-end integration | `PolyDot` & `Scheduling`: `polyDotC_eq_sum`, `polyDotC_degree_lt`, `polyDotDecode_square_eq_mul`, `polyDotJobSpec`, `polyDot_scheduling_end_to_end_witness` |
| Sec. 5.1 (``, ``) | Adaptive EWMA estimators, $\alpha = \beta = 1/l$ sample averages, $\Lambda$-step batch unrolling, Gamma task/job moments | `Feedback`: `ewmaSeq_inv_step_eq_avg`, `ewmaConst_add_eq`, `jobMeanFromTask`, `gammaTaskLaw`, `gammaWorkerServiceLaw`, `gammaWorkerServiceLaw_relError_le` |
| Sec. 5.2 (``, ``) | Expected vs. realized rates, backup-worker subset-sum optimization, ceiling task counts, deficit tracking | `Feedback`: `expectedJobCompRate`, `realizedJobCompRate`, `backupWorkers`, `exists_optimal_backup_subset`, `sum_reinforceTaskCount_normalized_bounds`, `repairedRateDeficit_cumRate_nonneg` |

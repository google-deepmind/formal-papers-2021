# Multi-rate Control Design under Input Constraints via Fixed-Time Barrier Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the multi-rate control design framework and closed-loop periodic safety
theory of Kunal Garg, Ryan K. Cosner, Ugo Rosolia, Aaron D. Ames, and Dimitra Panagou,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multi-rate Control Design under Input Constraints via Fixed-Time Barrier Functions*
- **Author(s)**: Kunal Garg, Ryan K. Cosner, Ugo Rosolia, Aaron D. Ames, Dimitra Panagou
- **Copyright**: Copyright © 2021 Kunal Garg, Ryan K. Cosner, Ugo Rosolia, Aaron D. Ames, Dimitra Panagou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.03695 (`arXiv:2103.03695v1`); DOI: https://doi.org/10.1109/LCSYS.2021.3084322; IEEE Control Systems Letters, vol. 6, pp. 608-613, 2022
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All citations below refer to the compiled LaTeX source (`main.tex`,
lines 110–700) of `arXiv:2103.03695v1` (*Multi-rate Control Design under Input Constraints via
Fixed-Time Barrier Functions*, by Kunal Garg, Ryan K. Cosner, Ugo Rosolia, Aaron D. Ames, and
Dimitra Panagou). Each note is accompanied by compiling Lean 4 counterexamples in
[`Papers/arxiv_2103_03695/ErrataCounterexamples.lean`](Papers/arxiv_2103_03695/ErrataCounterexamples.lean) on genuine
`ControlAffinePlant` and `MpcProblem` instances, together with amended statements proved in
[`Papers/arxiv_2103_03695/Controllers.lean`](Papers/arxiv_2103_03695/Controllers.lean) and
[`Papers/arxiv_2103_03695/MainTheorem.lean`](Papers/arxiv_2103_03695/MainTheorem.lean).

---

### 1. Fixed-Time Barrier Right-Hand Side Sign, Settling-Time Branch, and QP Slack Sign (`Definition 3`, Eq. (6), Eq. (17b), Eq. (18))

#### Source discrepancy (`arXiv:2103.03695v1`, Section II, lines 236–267; Section III-B, lines 421–434)

Three related sign and branch conventions appear in the formulation of the fixed-time barrier
condition and low-level QP:

1. **Barrier right-hand side sign when $h(x) < 0$ (Eq. (6), line 238)**:
   Definition 3 requires
   $$\dot{h}(x) \ge -\delta h(x) + \alpha \min\{0, h(x)\}^{\gamma_1} + \alpha \min\{0, h(x)\}^{\gamma_2}$$
   with $\gamma_1 = 1 + 1/\mu$ and $\gamma_2 = 1 - 1/\mu$ ($\mu > 1$). Outside the safe set
   $\mathcal{S} = \{x \mid h(x) \ge 0\}$, we have $h(x) < 0$ and $\min\{0, h(x)\} = h(x) < 0$.
   First, for non-integer exponents $1 \pm 1/\mu$, real powers of a negative base $h(x) < 0$ require
   taking the nonnegative magnitude $\max\{0, -h(x)\}$. Second, even with the positive power base
   $\max\{0, -h(x)\}$, the linear term $-\delta h(x)$ has the opposite sign outside $\mathcal{S}$
   compared to the Lyapunov inequality
   $\dot{V}(x) \le -\alpha V(x)^{\gamma_1} - \alpha V(x)^{\gamma_2} + \delta V(x)$ for
   $V(x) = -h(x) > 0$: choosing $\delta < 0$ makes $-\delta h(x) = \delta V(x) < 0$, which allows
   $\dot{h} = 0$ at an equilibrium strictly inside $\{h < 0\}$.
2. **Piecewise settling-time branch and $\sqrt{1 - r^2}$ factor in $\alpha$ (lines 262–265, 434, 481)**:
   The piecewise settling-time expression following Definition 3 sets
   $$T_{\mathcal{S}} = \begin{cases} \frac{\mu \pi}{\alpha \sqrt{1 - \texttt{r}^2}}, & r < \texttt{r}, \\ \frac{\mu k}{\alpha (1 - k)}, & r \ge \texttt{r}, \end{cases}$$
   with $0 < \texttt{r}, k < 1$, while Assumption 2 (line 481) writes
   $\alpha = \max\{\frac{\mu k}{(1 - k)T}, \frac{\mu \pi}{T}\}$ without the $\sqrt{1 - \texttt{r}^2}$
   factor. When $\texttt{r} \le r < 1$, the domain of attraction $D_{\mathcal{S}}$ is the whole
   space $\mathbb{R}^{n_x}$, so trajectories starting outside $\{h \ge -k^\mu\}$ can take longer
   than $\frac{\mu k}{\alpha (1 - k)}$ to reach $\mathcal{S}$; when $r < 1$, the subcritical
   settling bound derived from $\int_0^\infty (\alpha V^{1+1/\mu} + \alpha V^{1-1/\mu} - 2\alpha r V)^{-1} dV$
   is $\frac{\mu}{\alpha \sqrt{1 - r^2}}\bigl(\frac{\pi}{2} - \arctan\frac{-r}{\sqrt{1 - r^2}}\bigr)$,
   which can exceed $T$ if $\alpha = 2\pi$ (e.g. at $r = 4/5 < \texttt{r} = 9/10$).
3. **Slack term sign in QP constraint (17b) (line 425)**:
   Constraint (17b) places $-\delta h_i(x)$ on the right-hand side instead of $-\delta |h_i(x)|$
   (equivalently $+\delta h_i(x)$ when $h_i(x) < 0$). Even with the nonnegative power base
   $\max\{0, -h_i(x)\}$, when $h_i(x) < 0$ we have $-\delta h_i(x) = +\delta |h_i(x)|$, so choosing
   a negative slack $\delta < 0$ relaxes the constraint instead of penalizing linear instability,
   permitting $(u_l^\star, \delta^\star) = (0, -17/2)$ to be the unique global minimizer while the
   state stays on a circle outside $\mathcal{C}_i$.

#### Counterexamples and repair

- **Counterexamples**:
  - `Papers.arxiv_2103_03695.erratum1_literal_fxtBarrier_sign_fails` constructs a smooth
    `ControlAffinePlant 2 2` satisfying `IsSignedLiteralFxtBarrier` globally on $\mathbb{R}^2$
    (with positive power base $\max\{0, -h\}$ and literal linear term $-\delta h$, $\delta = -10$)
    whose equilibrium trajectory $x(t) = 0$ starts in `literalFxtDoA` and remains strictly in
    $\{h < 0\}$ for all $t \ge 0$.
  - `Papers.arxiv_2103_03695.erratum1_literal_settling_branch_fails` constructs a smooth
    `ControlAffinePlant 2 2` satisfying `IsRepairedFxtBarrier` with $r = 3/4 \in [\texttt{r}, 1)$
    ($\texttt{r} = 1/2$) where the $\frac{\mu k}{\alpha(1 - k)}$ branch fails for an initial state
    outside $\{h \ge -k^\mu\}$.
  - `Papers.arxiv_2103_03695.erratum1_literal_qp_negative_slack_fails` constructs a smooth
    `ControlAffinePlant 2 2` with $c = c_{\mathrm{pen}} = 7/16$, $d = 9/16$, $\alpha = 2$,
    $\mu = 2$, $k = 1/2$, $T = \pi$ satisfying `AssumQPFeasBd`, `AssumLowLevelLiteral`, and
    $(d^2 - c^2)/2 = 1/16 \le 1/4 = k^\mu$, where the literal-sign QP
    (`IsSignedLiteralLowLevelQPFeasible`) admits $(u_l^\star, \delta^\star) = (0, -17/2)$ as
    unique global minimizer along a circular trajectory of radius $d = 9/16 > 7/16 = c$ that
    never enters $\mathcal{C}_i$.
  - `Papers.arxiv_2103_03695.erratum1_literal_alpha_missing_sqrt` verifies that
    $\alpha = \max\{\frac{\mu k}{(1 - k)T}, \frac{\mu \pi}{T}\} = 2\pi$ yields a subcritical
    settling bound strictly greater than $T = 1$ at $r = 4/5 < \texttt{r} = 9/10$, $\mu = 2$,
    $k = 1/10$.
- **Formalized statement**: `ODE.fxtBarrierRHS` uses
  $-\delta |h| + \alpha \max\{0, -h\}^{1 + 1/\mu} + \alpha \max\{0, -h\}^{1 - 1/\mu}$, the low-level
  QP (`IsLowLevelQPFeasible`) uses $-\delta |h_i(x)|$, and `ODE.fxtSettlingSubcritical` /
  `ODE.fxtSettlingSublevel` record the exact subcritical and sublevel settling bounds (`IsRepairedFxtBarrier`).

---

### 2. Sublevel Cap $(d^2 - c^2)/2 \le k^\mu$ in `Assumption 2` and `Lemma 1`

#### Source discrepancy (`arXiv:2103.03695v1`, Section IV-A, lines 471–538)

In the proof of Lemma 1 (eqs. (22)–(23), lines 529–535), the bound
$$r_M \le \bar{r} \triangleq \frac{\bigl(\frac{d^2 - c^2}{2}\bigr)^{1/\mu}}{2k} + \frac{k}{2\bigl(\frac{d^2 - c^2}{2}\bigr)^{1/\mu}}$$
from Assumption 2 is rearranged into
$$\frac{1}{2} d^2 \le k^\mu \bigl(r_M - \sqrt{r_M^2 - 1}\bigr)^\mu + \frac{1}{2} c^2,$$
which is equivalent to $\mathcal{D}_i \subseteq D_{\mathcal{C}_i}$ when $r_M \ge 1$. For $v = (d^2 - c^2)/2 > 0$,
setting $t = v^{1/\mu}/k > 0$ and $u = r_M - \sqrt{r_M^2 - 1} \in (0, 1]$ gives
$$\bar{r} - r_M = \frac{(u - t)(1 - tu)}{2tu}.$$
This difference is nonnegative with $t \le u$ if and only if $t \le 1$, i.e.,
$\frac{d^2 - c^2}{2} \le k^\mu$ (`ODE.le_fxtBarR_iff_le_fxtDoaRadius`). Whenever
$\frac{d^2 - c^2}{2} > k^\mu$, we have $t > 1$, so $\bar{r} > 1$ while
$k^\mu (r_M - \sqrt{r_M^2 - 1})^\mu \le k^\mu < \frac{d^2 - c^2}{2}$ for every $r_M \ge 1$.

#### Counterexample and Formalization

- **Counterexample**: `Papers.arxiv_2103_03695.erratum2_lemma1_fails_above_k_pow_mu` exhibits a
  smooth `ControlAffinePlant 2 2` with $d = 3$, $c = 1$, $k = 1/2$, $\mu = 2$ (so
  $(d^2 - c^2)/2 = 4 > 1/4 = k^\mu$), $T = \pi$, and $\alpha = 2$ satisfying `AssumQPFeasBd`,
  `AssumLowLevelLiteral`, and the slack ratio bound $\delta^\star/(2\alpha) = 5/4 \le 17/8 = \bar{r}$,
  where the unique optimal low-level QP solution $(0, 5)$ leaves a trajectory on the circle
  $\|x(t)\| = 3$ that never reaches $\mathcal{C}_i = \overline{B}(0, 1)$.
- **Formalized statement**: `AssumLowLevelRepaired` includes $(d^2 - c^2)/2 \le k^\mu$, under which
  `lemma_doa_rM` and `lemma_doa_rM_of_assumLowLevelRepaired` hold unconditionally.

---

### 3. Terminal Set Erosion $\mathcal{X}_F \subseteq \mathcal{X}_T \ominus \mathcal{C}$ and Zero Input Feasibility $0 \in \mathcal{U}_m$ in `Assumption 3` and `Theorem 1`

#### Source discrepancy (`arXiv:2103.03695v1`, Section IV-B, lines 563–615)

In the inductive step of Theorem 1 (eqs. (26)–(27), lines 598–613), shifting the optimal MPC state
and input plans at $t_{i+1} = (i + 1)T$ appends the autonomous terminal state $\bar{A} z_{i+N|i}^{d,*}$
and zero input $u_{i+N-1|i+1}^d = 0$:

1. **Terminal set tightening $\mathcal{X}_F \subseteq \mathcal{X}_T \ominus \mathcal{C}$**:
   In the shifted state sequence $[z_{i+1|i}^{d,*}, \dots, z_{i+N|i}^{d,*}, \bar{A} z_{i+N|i}^{d,*}]$,
   the $(N - 1)$-th stage state is $z_{i+N|i}^{d,*} \in \mathcal{X}_F$, which must satisfy the stage
   constraint $z_{i+N|i}^{d,*} \in \mathcal{X}_T \ominus \mathcal{C}$ (eq. (11d)). Section III-A
   (line 370) states only $\mathcal{X}_F \subset \mathcal{X}_T$ and Assumption 3 (lines 563–565)
   states only forward invariance of $\mathcal{X}_F$ under $\bar{A}$ and $\|z^d - \bar{A} z^d\| \le d - c$.
   If $\mathcal{X}_F$ is not contained in $\mathcal{X}_T \ominus \mathcal{C}$, a feasible trajectory
   can reach a point $z_{i+1|i}^{d,*} \in \partial \mathcal{X}_T$, allowing
   $x((i+1)T) \in z_{i+1|i}^{d,*} + \mathcal{C}$ to exit $\mathcal{X}_T$.
2. **Zero input membership $0 \in \mathcal{U}_m$**:
   In the shifted input sequence $[u_{i+1|i}^{d,*}, \dots, u_{i+N-1|i}^{d,*}, 0]$ (eq. (26), line 599),
   feasibility of the final stage input constraint $v_{i+N-1|i+1}^d \in \mathcal{U}_m$ (eq. (11d))
   requires $0 \in \mathcal{U}_m$.

#### Counterexamples and repair

- **Counterexamples**:
  - `Papers.arxiv_2103_03695.erratum3_theorem1_terminal_erosion_fails` constructs a smooth
    `ControlAffinePlant 2 2` and horizon-$1$ `MpcProblem 2 2 1` with $\mathcal{X}_F = \mathcal{X}_T = \overline{B}((3, 0), 2)$
    (violating $\mathcal{X}_F \subseteq \mathcal{X}_T \ominus \mathcal{C}$), where every hypothesis of
    Theorem 1 and `AssumInvarianceLiteral` holds at $t = 0$, yet $x(T) = (10/11, 0) \notin \mathcal{X}_T$.
  - `Papers.arxiv_2103_03695.erratum3_theorem1_zero_not_in_Um_fails` constructs a smooth
    `ControlAffinePlant 2 2` and horizon-$1$ `MpcProblem 2 2 1` with $\mathcal{X}_F = \{0\} \subseteq \mathcal{X}_T \ominus \mathcal{C}$
    and $\mathcal{U}_m = [7/20, 11/20] \times [-1/10, 1/10]$ ($0 \notin \mathcal{U}_m$), where every
    other hypothesis holds at $t = 0$, yet the MPC problem becomes infeasible at $t = T$.
- **Formalized statement**: `AssumInvarianceRepaired` requires positive invariance of $\mathcal{X}_F$
  inside $\mathcal{X}_T \ominus \mathcal{C}$ under $\bar{A}$, $\|z - \bar{A} z\| \le d - c$ on
  $\mathcal{X}_F$, and $0 \in \mathcal{U}_m$, under which recursive MPC feasibility and periodic
  safety are proved in `theorem_main_result_step`, `theorem_main_result_canonical`, and
  `theorem_main_result`.

## Mathematical Scope

This formalization covers all definitions, standing assumptions, intermediate lemmas, and the main
closed-loop periodic safety theorem in Sections II–IV of `arXiv:2103.03695v1`, together with an
unconditional non-degenerate witness instantiating `theorem_main_result`, an analytical
instantiation of the Section V Segway parameter configuration, and compiling counterexamples
for literal statement discrepancies:

- **Problem Formulation & Periodic Safety (Section II)**: Nonlinear control-affine plants
  (`ControlAffinePlant`), polytopic input sets (`polytopicInputSet`), periodic safety
  (`IsPeriodicallySafe`, Definition 1), conditional flow-invariance (`IsConditionallyInvariant`,
  and implication `IsPeriodicallySafe.isConditionallyInvariant`), fixed-time domains of attraction
  (`IsFxTDoA`, Definition 2), and fixed-time barrier functions (`IsRepairedFxtBarrier`,
  Definition 3, building on `PaperLib.Analysis.ODE.FixedTimeBarrier`).
- **Multi-Rate Planner & Low-Level QP Synthesis (Section III)**: Piecewise LTI reference model and
  exact zero-order hold discretization (`zohA`, `zohB`, `zohB_eq_integral_sub`,
  `eq_zoh_of_isRefSegment`), finite-horizon discrete-time MPC optimal control problem (`MpcProblem`,
  `IsMpcFeasible`, `IsMpcOptimal`, `mpc_exists_optimal`, `mpc_shifted_feasible`), tube balls
  (`tubeD`, `tubeC`), candidate quadratic barrier function (`candidateBarrierH`), and low-level
  quadratic program feasibility and unique optimizer selection (`IsLowLevelQPFeasible`,
  `IsLowLevelQPOpt`, `lowLevelQP_feasible`, `lowLevelQP_existsUnique_pair`).
- **Closed-Loop Properties (Section IV)**:
  - `Lemma 1` (`lemma_doa_rM`, `lemma_doa_rM_of_assumLowLevelRepaired`): Fixed-time domain of
    attraction invariance and finite-time target ball entry on each sampling interval.
  - `Lemma 2` (`lemma_mpc_feasibility_implications`,
    `lemma_mpc_feasibility_implications_of_isRefSegment`): MPC feasibility at $t_i = iT$ implies
    $x(iT) \in \mathcal{D}_{i+1}$, including the continuous-time reference bridge via exact ZOH
    discretization.
  - `Theorem 1` (`isMultiRateClosedLoop_canonical`, `theorem_main_result_step`,
    `theorem_main_result_canonical`, `theorem_main_result`, `theorem_main_result_feasibleSet`,
    `theorem_main_result_conditionallyInvariant`): Non-circular recursive feasibility of the
    high-level MPC FTOCP by induction, closed-loop input constraint satisfaction
    $u(t) \in \mathcal{U}$, continuous-time safety $x(t) \in \mathcal{X}$, periodic target
    visitation $x(iT) \in \mathcal{X}_T$, periodic safety of $\mathcal{X}_T$ with respect to
    $\mathcal{X}$ with period $T$, conditional flow-invariance of $\mathcal{X}$, and an
    unconditional non-degenerate joint-hypothesis witness (`theorem_main_result_nonvacuous`).
- **Section V Segway Case Study & Scope Boundaries**: Numerical ODE simulation plots in Section V
  are outside the symbolic scope of the formalization; instead,
  `segway_periodic_safety_instantiation` analytically instantiates the 4-state Segway parameter
  regime (`nx = 4`, `nu = 1`, $T = 0.2$, $c = 0.005$, $d = 0.6$, $x_0 = (-1, 0, 0.1, 0.3)^\top$) and
  verifies joint satisfiability of the tube, invariance, gain, and initial MPC feasibility
  hypotheses. Closed-loop trajectory existence under piecewise-continuous sampled-data feedback is
  parameterized via `IsClosedLoopSol` rather than derived from Carathéodory ODE existence theory.
- **Discrepancy Notes & Counterexamples**: Three literal sign/branch and boundary conditions in
  `Definition 3`, `Assumption 2`/`Lemma 1`, and `Assumption 3`/`Theorem 1` are documented in
  `## Formalization Notes` and disproved via concrete `ControlAffinePlant` and `MpcProblem`
  counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2103_03695/ErrataCounterexamples.lean).

## Module Structure

| Source Section | Lean File | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | [`Papers/arxiv_2103_03695.lean`](Papers/arxiv_2103_03695/) | Re-exports all paper modules under `Papers.arxiv_2103_03695` |
| Sections II–V (Definitions & Assumptions) | [`Defs.lean`](Papers/arxiv_2103_03695/Defs.lean) | `ControlAffinePlant`, `IsPeriodicallySafe`, `IsConditionallyInvariant`, `IsFxTDoA`, `IsRepairedFxtBarrier`, `MpcProblem`, `IsMpcFeasible`, `IsMpcOptimal`, `candidateBarrierH`, `IsLowLevelQPFeasible`, `IsLowLevelQPOpt`, `AssumQPFeasBd`, `AssumLowLevelRepaired`, `AssumInvarianceRepaired`, `segwayTargetSet` |
| Sections III–IV (Controllers & Lemmas 1–2) | [`Controllers.lean`](Papers/arxiv_2103_03695/Controllers.lean) | `eq_zoh_of_isRefSegment`, `fxtDoA_of_isRepairedFxtBarrier_sublevel`, `lowLevelQP_feasible`, `lowLevelQP_existsUnique_pair`, `mpc_exists_optimal`, `mpc_shifted_feasible`, `lemma_doa_rM`, `lemma_doa_rM_of_assumLowLevelRepaired`, `lemma_mpc_feasibility_implications`, `lemma_mpc_feasibility_implications_of_isRefSegment` |
| Sections IV–V (Theorem 1 & Segway Instantiation) | [`MainTheorem.lean`](Papers/arxiv_2103_03695/MainTheorem.lean) | `IsMultiRateClosedLoop`, `isMultiRateClosedLoop_canonical`, `theorem_main_result_step`, `theorem_main_result_canonical`, `theorem_main_result`, `theorem_main_result_feasibleSet`, `theorem_main_result_conditionallyInvariant`, `theorem_main_result_nonvacuous`, `segway_periodic_safety_instantiation` |
| Sections II–IV (Discrepancy Counterexamples) | [`ErrataCounterexamples.lean`](Papers/arxiv_2103_03695/ErrataCounterexamples.lean) | `erratum1_literal_fxtBarrier_sign_fails`, `erratum1_literal_settling_branch_fails`, `erratum1_literal_qp_negative_slack_fails`, `erratum1_literal_alpha_missing_sqrt`, `erratum2_lemma1_fails_above_k_pow_mu`, `erratum3_theorem1_terminal_erosion_fails`, `erratum3_theorem1_zero_not_in_Um_fails` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2103_03695'
```

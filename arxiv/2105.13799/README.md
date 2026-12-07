# `arXiv:2105.13799v1`: Inaccuracy Matters — Accounting for Solution Accuracy in Event-Triggered Nonlinear Model Predictive Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Omar J. Faqir and Eric C. Kerrigan, *"Inaccuracy matters: accounting for
solution accuracy in event-triggered nonlinear model predictive control"* (`arXiv:2105.13799v1`).

All definitions, theorems, corollaries, lemmas, examples, non-vacuity witnesses, and formalization
notes counterexamples are formalized and verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

## Formalization Notes

Several repairable sign, scaling, norm, and domain-guard discrepancies in the compiled preprint
`arXiv:2105.13799v1` (`main.tex`) were identified and formally resolved. Every mathematical
discrepancy below (Items 1–8 and 10–11) has a formally verified counterexample to the literal
printed formula under standard Lean axioms, together with the amended theorem proved in
`Papers/arxiv_2105_13799/`; Item 9 documents two typographical oversights in the Section VII
simulation equations (`main.tex:980, 985`), and Items 12–14 document the remaining structural
adjustments between the informal preprint and the mechanized statements.

1. **Sign of the measurement-noise term in Theorem 1 (eq. (14)) and Corollary 1 (eq. (19))**
   - **Location**: `main.tex:400`, `main.tex:487`, `main.tex:530` (`arXiv:2105.13799v1`).
   - **Issue**: Solving the inequality
     $(t/(\sigma h) + 1)\|(\hat{w}+1)\hat{\epsilon}\|_M + \|M\|(2\hat{\theta} + t(L_x\Delta + \hat{v})) \le \Delta$
     for $t$ yields numerator $\Delta - \|(\hat{w}+1)\hat{\epsilon}\|_M - 2\|M\|\hat{\theta}$
     (as printed in the positivity condition on `main.tex:402`, `main.tex:489`, and in the
     maximum-relative-error specialization eq. (16) on `main.tex:499`). The displayed formulas on
     lines 400, 487, and 530 instead print $+ \|M\| 2\hat{\theta}$ in the numerator, which allows
     the printed formula to exceed the true first triggering time when $\hat{\theta} > 0$.
   - **Formalization**: Counterexample in
     `Papers.arxiv_2105_13799.counterexample_literal_th1_cor1_numerator_sign`; repaired
     definitions and guarantees in `Papers.arxiv_2105_13799.minIUTRel`,
     `Papers.arxiv_2105_13799.minIUTAbs`,
     `Papers.arxiv_2105_13799.weightedNorm_measuredPredictionError_le_of_le_minIUTRel`,
     `Papers.arxiv_2105_13799.minIUTRel_le_etcNextUpdateTime`, and
     `Papers.arxiv_2105_13799.minIUTAbs_spec`.

2. **Weighted-norm conversion factor and anisotropic weight ratio in Section III (Theorem 1 and Corollary 1)**
   - **Location**: Section III, `main.tex:452`, `main.tex:472`, `main.tex:478` (`arXiv:2105.13799v1`).
   - **Issue**: For $\|x\|_M = (\sum_i M_i |x_i|^p)^{1/p}$ with positive diagonal weights $M_i$,
     the sharp conversion from the unweighted $\ell^p$ norm is
     $\|x\|_M \le (\max_i M_i^{1/p}) \|x\|_p$ rather than $(\max_i M_i) \|x\|_p$ when $p > 1$ and
     $\max_i M_i < 1$. Furthermore, converting an unweighted $\ell^p$ Lipschitz bound on $f$ into
     an $M$-weighted norm bound introduces the weight-ratio factor
     $(\max_i M_i^{1/p}) / (\min_i M_i^{1/p})$ in the $L_x$ term (reducing to $\max_i M_i^{1/p}$
     as an upper bound whenever $1 \le M_i$ for all $i$). Omitting the denominator factor
     $\min_i M_i^{1/p}$ breaks the guarantee for anisotropic weights with $\min_i M_i < 1$.
   - **Formalization**: Counterexamples in
     `Papers.arxiv_2105_13799.exists_weightedLpNorm_gt_diagMax_mul_lpNorm`
     and `Papers.arxiv_2105_13799.counterexample_th1_denominator_minRootWeight`; amended bounds
     in `Papers.arxiv_2105_13799.weightedNorm_le_diagRootInducedNorm_mul`,
     `Papers.arxiv_2105_13799.weightedNorm_diff_lipschitz`,
     `Papers.arxiv_2105_13799.minIUTRel`, and `Papers.arxiv_2105_13799.minIUTRel_one_le`.

3. **Dimensional factor $n^{1/p}$ in the equilibrium scaling-weight bound (Section III, eq. (18))**
   - **Location**: `main.tex:522` (`arXiv:2105.13799v1`).
   - **Issue**: Bounding $\|\tilde{x}(t_j)\|_p$ from coordinatewise box bounds
     $\underline{x} \le \tilde{x}_i(t_j) \le \overline{x}$ in $\mathbb{R}^n$ introduces a factor
     $n^{1/p}$ (equal to $1$ when $n = 1$, but strictly greater than $1$ for $n \ge 2$).
   - **Formalization**: Counterexample in
     `Papers.arxiv_2105_13799.counterexample_maxScaling2_missing_dim_factor`; repaired general
     and scalar statements in
     `Papers.arxiv_2105_13799.relErrorScale_le_of_state_bounds_of_equilibrium` and
     `Papers.arxiv_2105_13799.relErrorScale_le_of_state_bounds_of_equilibrium_dim_one`.

4. **Missing $(w_i + 1)$ scaling factor in Theorem 2 (eq. (20)) and Theorem 3 (eq. (28))**
   - **Location**: `main.tex:553`, `main.tex:581`, `main.tex:589`, `main.tex:598`, `main.tex:610`
     (`arXiv:2105.13799v1`).
   - **Issue**: Because $\epsilon_{k,i} = \eta_{k,i} / (w_i + 1)$, substituting into the
     prediction-error inequality requires multiplying $\epsilon_{k,i}$ back by $(w_i + 1)$ (as
     written in the proof on `main.tex:630`), or equivalently omitting the division by $(w_i + 1)$
     in Theorem 2. Keeping $1/(w_i + 1)$ in Theorem 2 or omitting $(w_i + 1)$ in Theorem 3 yields
     a triggering time that can strictly exceed the true safe horizon when $w_i > 0$.
   - **Formalization**: Counterexamples in
     `Papers.arxiv_2105_13799.counterexample_th2_missing_w_plus_one` and
     `Papers.arxiv_2105_13799.counterexample_th3_missing_w_plus_one`; amended definitions and
     theorems in `Papers.arxiv_2105_13799.collocationTriggerIUT`,
     `Papers.arxiv_2105_13799.measuredPredictionError_le_delta_of_le_collocationTriggerIUT`,
     `Papers.arxiv_2105_13799.qetIUT`,
     `Papers.arxiv_2105_13799.measuredPredictionError_le_delta_of_le_qetIUT`, and
     `Papers.arxiv_2105_13799.minIUTRel_le_qetIUT`.

5. **Coordinatewise vs. vector Lipschitz norm, missing segmentwise time/input invariance, and derivative Lipschitz constant in Theorem 2 (eq. (20))**
   - **Location**: `main.tex:549`, `main.tex:553`, `main.tex:575` (`arXiv:2105.13799v1`).
   - **Issue**: Bounding $|f_i(t_k^{\mathrm{col}}, \tilde{x}(t_k^{\mathrm{col}}), u(t_k^{\mathrm{col}})) - f_i(\tau, \tilde{x}(\tau), u(\tau))|$
     requires (a) the full state-vector difference norm $L_x \|\tilde{x}(t_k^{\mathrm{col}}) - \tilde{x}(\tau)\|_p$
     rather than the single coordinate difference $L_x |\tilde{x}_i(t_k^{\mathrm{col}}) - \tilde{x}_i(\tau)|$
     (since component $f_i$ may depend on coordinates $j \ne i$), (b) segmentwise time and
     input invariance (`hdyn_seg`) unless an explicit $(t, u)$-variation bound is added (explicitly
     time-varying $f$ or non-constant $u$ on a mesh segment is not controlled by the state-only Lipschitz
     estimate), and (c) a derivative Lipschitz constant $L_{\mathrm{deriv},k}$ for $\dot{\tilde{x}}_i$
     on segment $T_k$.
   - **Formalization**: Counterexamples in
     `Papers.arxiv_2105_13799.counterexample_th2_coord_vs_vector_lipschitz` and
     `Papers.arxiv_2105_13799.counterexample_th2_time_and_input_variation`; amended theorems
     in `Papers.arxiv_2105_13799.measuredPredictionError_weightedNorm_le_collocationTriggerRHS`
     and `Papers.arxiv_2105_13799.measuredPredictionError_le_delta_of_le_collocationTriggerIUT`.

6. **Missing norm around $x$ in Assumption 1**
   - **Location**: `main.tex:661` (`arXiv:2105.13799v1`).
   - **Issue**: The displayed Pontryagin difference
     $\mathbb{X} \ominus \{x \in \mathbb{R}^n \mid x \le \Delta\}$ omits the weighted norm
     $\|x\|_M \le \Delta$ around $x$. Under the literal coordinatewise inequality $x \le \Delta$,
     the erosion set is unbounded below and renders the Pontryagin difference empty for every
     lower-bounded set $\mathbb{X}$ (such as a compact interval).
   - **Formalization**: Counterexample in
     `Papers.arxiv_2105_13799.counterexample_ass1_coordinate_order`; amended assumption in
     `Papers.arxiv_2105_13799.ConstraintAssumption` and
     `Papers.arxiv_2105_13799.ConstraintAssumptionNoiseless`.

7. **Constant-$\beta$ omission of the active-segment jump in Theorem 4**
   - **Location**: `main.tex:757`–`764` (`arXiv:2105.13799v1`).
   - **Issue**: In the proof of Theorem 4, $g(s, t_k^m)$ is written with a single fixed $\beta$
     using $\mathcal{T}_{k+1}^m$ for both $s$ and $t_k^m$. At the left endpoint $t_k^m$ the
     active-segment set contains strictly fewer segments than for $s \in (t_k^m, t_{k+1}^m]$, so
     the exact radius increment $r(s) - r(t_k^m)$ includes the jump in the active-segment sum
     when $\hat{\xi} > 0$; using constant $\beta$ understates the required margin $\alpha_k$.
   - **Formalization**: Counterexample in
     `Papers.arxiv_2105_13799.counterexample_th4_constant_beta_jump`; repaired increment and
     theorems in `Papers.arxiv_2105_13799.exactTighteningIncrement`,
     `Papers.arxiv_2105_13799.meshNode_tightened_implies_segment`, and
     `Papers.arxiv_2105_13799.meshNodes_tightened_implies_actualState`.

8. **Missing minus sign on $\Upsilon(\tilde{x}, T_k)$ in the Section V iterative tightening conditions and Algorithm 1**
   - **Location**: `main.tex:824`, `main.tex:829`, `main.tex:872` (`arXiv:2105.13799v1`).
   - **Issue**: Because signed distance $d_{\mathbb{X}_s}(\cdot)$ is negative inside the interior
     of $\mathbb{X}_s$ and positive outside, ensuring $d_{\mathbb{X}_{t_{k+1}^m}}(\tilde{x}(t_{k+1}^m)) \le 0$
     from $|d_{\mathbb{X}_s}(\tilde{x}(s)) - d_{\mathbb{X}_{t_k^m}}(\tilde{x}(t_k^m))| \le \Upsilon(\tilde{x}, T_k)$
     requires $d_{\mathbb{X}_{t_k^m}}(\tilde{x}(t_k^m)) \le -\Upsilon(\tilde{x}, T_k)$ (not
     $\le +\Upsilon(\tilde{x}, T_k)$). Under the literal positive right-hand side, an infeasible
     point with $0 < d \le \Upsilon$ satisfies the printed condition while violating the constraint.
   - **Formalization**: Counterexample in
     `Papers.arxiv_2105_13799.counterexample_eq49_50_missing_minus_sign`; repaired forward,
     backward, and Algorithm 1 theorems in
     `Papers.arxiv_2105_13799.forwardIterativeTightening`,
     `Papers.arxiv_2105_13799.backwardIterativeTightening`,
     `Papers.arxiv_2105_13799.alg1_nested_ball_step`, and
     `Papers.arxiv_2105_13799.alg1_meshNode_nested_ball_step`.

9. **Typographical oversights in Section VII (robotic arm dynamics)**
   - **Location**: `main.tex:980`, `main.tex:985` (`arXiv:2105.13799v1`).
   - **Issue**: Line 980 prints $\dot{\omega}_\alpha(t)$ a second time on the left-hand side of
     the second joint dynamics equation instead of $\dot{\omega}_\beta(t)$, and line 985 prints
     $\|v(t)\| \le 5 \times 10^3$ instead of $5 \times 10^{-3}$ relative to the triggering
     threshold $\Delta = 7 \times 10^{-3}$.
   - **Formalization**: `Papers.arxiv_2105_13799.robotDynamics` formalizes coordinate `1` as
     $\dot{\omega}_\beta(t)$, and `Papers.arxiv_2105_13799.witness_section7_robotArm` verifies
     the two-link robot arm setup with $\Delta = 7 / 1000$.

10. **Trigger cap $\Delta$ vs. $\Delta + \|M\|_{\mathrm{root}}\hat{\theta}$ in Lemma 1 and Theorem 4**
    - **Location**: `main.tex:680`–`681`, `main.tex:695`–`696`, `main.tex:759` (`arXiv:2105.13799v1`).
    - **Issue**: Line 378 defines the monitored prediction error against the measured state
      $y(t) = x(t) + \theta(t)$, so the triggering condition $\|\tilde{x}(t) - y(t)\|_M \le \Delta$
      yields $\|\tilde{x}(t) - x(t)\|_M \le \Delta + (\max_i M_i^{1/p})\hat{\theta}$ by the
      triangle inequality rather than $\Delta$. Capping $\mathcal{B}_s$ and $g(s, t_k^m)$ by $\Delta$
      when $\hat{\theta} > 0$ fails when measurement noise shifts the true state across the
      boundary of $\mathbb{X}$ (and likewise requires the noiseless-cap variant
      `tighteningRadiusNoiseless` only when $\hat{\theta} = 0$).
    - **Formalization**: Counterexample in
      `Papers.arxiv_2105_13799.counterexample_lemma1_trigger_cap_theta`; repaired radii,
      assumption, and guarantees in `Papers.arxiv_2105_13799.tighteningRadius`,
      `Papers.arxiv_2105_13799.tighteningRadiusNoiseless`,
      `Papers.arxiv_2105_13799.ConstraintAssumption`,
      `Papers.arxiv_2105_13799.ConstraintAssumptionNoiseless`,
      `Papers.arxiv_2105_13799.actualState_mem_of_mem_tightenedConstraintSet`, and
      `Papers.arxiv_2105_13799.actualState_mem_of_mem_tightenedConstraintSet_noiseless`.

11. **Unweighted $\|\hat{\xi}\|$, missing $\|M\|_{\mathrm{root}}$ on $L_f|T_k|$, and reversed $g(t_k^m, t_{k+1}^m)$ arguments in Theorem 4**
    - **Location**: Section V, `main.tex:730`, `main.tex:778`, `main.tex:784`, `main.tex:789`, `main.tex:799`
      (`arXiv:2105.13799v1`).
    - **Issue**: Lines 730, 778, 784, 789, and 799 omit the $M$-weight subscript on
      $\|\hat{\xi}\|_M$ and omit the conversion factor $\|M\|_{\mathrm{root}} = \max_i M_i^{1/p}$
      on $L_f|T_k|$ when converting from the unweighted $\ell^p$ dynamics bound $\|f\|_p \le L_f$
      (understating $\alpha_k$ whenever weights satisfy $M_i > 1$). In addition, lines 730 and 799
      write $g(t_k^m, t_{k+1}^m)$ with reversed arguments relative to $g(s, t_k^m)$ on line 758
      and $g(t_{k+1}^m, t_k^m)$ on line 824, turning a positive radius increment into a negative
      quantity whenever $r$ increases over $T_k$.
    - **Formalization**: Counterexamples in
      `Papers.arxiv_2105_13799.counterexample_th4_unweighted_xiHat`,
      `Papers.arxiv_2105_13799.counterexample_th4_missing_M_Lf`, and
      `Papers.arxiv_2105_13799.counterexample_th4_swapped_g_args`; repaired increment and
      theorems in `Papers.arxiv_2105_13799.exactTighteningIncrement`,
      `Papers.arxiv_2105_13799.meshNode_tightened_implies_segment`, and
      `Papers.arxiv_2105_13799.meshNodes_tightened_implies_actualState`.

12. **Anisotropic weight scaling in Section IV (Theorems 2–3) and weighted Lipschitz premise in Section V (Lemma 1 and Theorem 4)**
    - **Location**: `main.tex:549`–`642` (Section IV) and `main.tex:666`–`814` (Section V).
    - **Issue**: Just as in Section III (Item 2), converting an unweighted $\ell^p$ state Lipschitz
      constant $L_x$ of $f$ to the $M$-weighted norm introduces the anisotropic weight ratio
      `diagRootInducedNorm p M / minRootWeight p M` in the exponential Grönwall rate of
      `collocationTriggerRHS`, `collocationTriggerIUT`, `qetRHS`, and `qetIUT` (reducing to
      `diagRootInducedNorm p M * L_x` when $\forall i, 1 \le M_i$ in `collocationTriggerRHS_one_le`).
      Similarly, Lemma 1 (`actualState_mem_of_mem_tightenedConstraintSet`) and Theorem 4
      (`meshNodes_tightened_implies_actualState`) take the $M$-weighted Lipschitz bound `hf_lip`
      with constant $L_x$, with `actualState_mem_of_mem_tightenedConstraintSet_stateLipschitz`
      explicitly scaling an unweighted `IsStateLipschitz p Lx f t₀ t_f` by
      `diagRootInducedNorm p M * Lx` when $\forall i, 1 \le M_i$.

13. **$M$-weighted signed distance in Section V (Theorem 4)**
    - **Location**: `main.tex:717` (`arXiv:2105.13799v1`).
    - **Issue**: Because the constraint-tightening balls $\mathcal{B}_s$ (`weightedZeroBall p M r`)
      and ball-erosion margin checks in Theorem 4 use the $M$-weighted $\ell^p$ norm $\|\cdot\|_M$,
      the signed distance operator $d_{\mathcal{A}}(x)$ must likewise be measured in the same
      $M$-weighted norm (`weightedSignedDist p M A x`) so that $d_{\mathbb{X}_{t_k^m}}(\tilde{x}(t_k^m)) \le -\alpha_k$
      implies `weightedClosedBall p M (xTilde (t_k^m)) α_k ⊆ tightenedConstraintSet X p M r`.
      When $p = 2$ and $M = \mathbf{1}$, `weightedSignedDist_two_ones_eq_euclidean` shows that this
      agrees with the standard Euclidean `Metric.orientedDist`.

14. **Finite-horizon, trigger-existence, non-degeneracy, and endpoint guards in Sections III–V**
    - **Location**: Theorems 1–3, Corollary 1, Lemma 1, and Theorem 4 (`main.tex:397`–`814`).
    - **Formalization**:
      - **Finite horizon**: Because trajectories and meshes are defined on $[t_0, t_f]$, `minIUTRel`,
        `minIUTAbs`, `collocationTriggerIUT`, and `qetIUT` are compared against `t_f - t₀`
        (`min (t_f - t₀) (minIUTRel ...)` in `min_sub_minIUTRel_le_etcNextUpdateTime` and
        `min_sub_minIUTRel_le_qetIUT`, and `τ ∈ Icc 0 (t_f - t₀)` in `collocationTriggerIUT` and
        `qetIUT`), while Lemma 1 and Theorem 4 include `t₀ + s ∈ Icc t₀ t_f`.
      - **Trigger existence and non-degeneracy**: `minIUTRel_pos` and `minIUTAbs_pos` require
        `0 < W ∨ 0 < L_x * Δ + vHat` to prevent $0/0$ division, and `minIUTRel_le_etcNextUpdateTime`
        / `min_sub_minIUTRel_le_etcNextUpdateTime` require nonemptiness of the triggering set
        (`t_upd ∈ Ioc t₀ t_f` or `hne`) since `sInf ∅ = 0` in Lean.
      - **Endpoint and ETC guards**: `measuredPredictionError_le_delta_of_le_collocationTriggerIUT`
        and `measuredPredictionError_le_delta_of_le_qetIUT` include `2 * diagRootInducedNorm p M * thetaHat ≤ Δ`
        so the feasible `sSup` set at $\tau = 0$ is nonempty, and Lemma 1 and Theorem 4 include the
        explicit ETC monitoring guard `hΔ : weightedNorm p M (measuredPredictionError ...) ≤ Δ`.

## Source & Attribution

- **Title**: *Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model predictive control*
- **Author(s)**: Omar J. Faqir, Eric C. Kerrigan
- **Copyright**: Copyright © 2021 Omar J. Faqir, Eric C. Kerrigan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.13799 (`arXiv:2105.13799v1`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Map

Every compiled mathematical definition, problem statement, assumption, lemma, theorem, corollary,
algorithm step, and dynamical system model in `main.tex`
(`arXiv:2105.13799v1`) is formalized under `namespace Papers.arxiv_2105_13799` and re-exported by
`Papers/arxiv_2105_13799.lean`. Pure MATLAB/`ICLOCS2` numerical simulation plots and computation-time
benchmarks in Sections VI–VII are not separate proof obligations; the underlying 2-state linear and
4-state nonlinear robotic arm models, analytical/collocation trajectories, Lipschitz constants,
constraint sets, and tightening guarantees are formalized in full.

| Module | Paper Section | Key Formalized Contents |
| --- | --- | --- |
| `Papers/arxiv_2105_13799.lean` | Umbrella | Re-exports all nine paper modules |
| `Papers/arxiv_2105_13799/MeshAndNorms.lean` | §II–III infrastructure | Weighted $\ell^p$ norms on `Fin n → ℝ`, `Mesh` wrapper on `Order.IsStrictIntervalSubdivision`, and collocation ODE residual / relative local error metrics |
| `Papers/arxiv_2105_13799/Preliminaries.lean` | §II–III setup | Plant dynamics, weighted $\ell^p$ induced norms, Problems 1–2 (`ProblemETC`, `ProblemSTC`), Bolza NMPC (Problem (P)), piecewise-polynomial collocation (Definition 1), and Grönwall prediction-error bounds |
| `Papers/arxiv_2105_13799/MinimumIUT.lean` | §III | Offline minimum IUT (Theorem 1, eq. (14), eq. (16), Corollary 1, eq. (19)), nodal scaling bounds (eq. (17)–(18)), positivity/triggering guarantees, witnesses, and formalization notes counterexamples |
| `Papers/arxiv_2105_13799/OnlineTriggering.lean` | §IV | Online Collocation Triggering (Theorem 2, eq. (20)) and Quadrature Error Triggering (Theorem 3, eq. (28), absolute variant on `main.tex:642`), and comparison `minIUTRel_le_qetIUT` / `minIUTAbs_le_qetAbsIUT` |
| `Papers/arxiv_2105_13799/OnlineTriggeringExamples.lean` | §IV | Non-vacuity witness (`witness_onlineTriggering`) and formalization notes counterexamples for Theorems 2–3 |
| `Papers/arxiv_2105_13799/ConstraintTightening.lean` | §V (`main.tex:648–814`) | Assumption 1, continuous-time tightening (Lemma 1), weighted signed distance, and nodal mesh tightening (Theorem 4) |
| `Papers/arxiv_2105_13799/IterativeTightening.lean` | §V (`main.tex:815–882`) | Forward/backward iterative tightening, Algorithm 1 nested ball-erosion step, witnesses, and Section V formalization notes counterexamples |
| `Papers/arxiv_2105_13799/LinearExample.lean` | §VI | 2-state LTI system, exact analytical solution, Forward Euler collocation and error bounds, box-localized nodal tightening, and joint non-vacuity witnesses for Problems 1–2 |
| `Papers/arxiv_2105_13799/RobotArmExample.lean` | §VII | 4-state nonlinear two-link robotic arm, quadratic stage cost, explicit local $\ell^1$ Lipschitz constant, joint-1 velocity constraint tightening, and joint non-vacuity witness |

Reusable `PaperLib/` carriers authored for or reused by this formalization live in:

- `PaperLib/Optimization/Control/EventTriggered.lean` (authored for this formalization:
  monotone-forcing integral Grönwall–Bellman inequalities wrapping `TauCeti.Analysis.ODE.Gronwall`,
  `Order.uniformGrid`, `Order.IsQuasiUniformSubdivision`, and active-segment cardinality and
  interval-integral prefix bounds on `Order.IsStrictIntervalSubdivision`)
- `PaperLib/Order/Interval/Subdivision.lean` (`Order.IsStrictIntervalSubdivision`)
- `PaperLib/Optimization/Control/PontryaginDifference.lean` (`Set.pontryaginDiff` and its
  closedness, convexity, and additive composition API)
- `PaperLib/Analysis/Convex/OrientedDistance.lean` (`Metric.orientedDist`)
- `PaperLib/Optimization/Control/MaximumPrinciple/Basic.lean`
  (`intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset`)

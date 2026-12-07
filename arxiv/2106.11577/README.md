# Solving Stochastic Optimization with Expectation Constraints Efficiently by a Stochastic Augmented Lagrangian-Type Algorithm

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **Liwei Zhang, Yule Zhang, Jia Wu, and Xiantao Xiao**,
*Solving Stochastic Optimization with Expectation Constraints Efficiently by a Stochastic
Augmented Lagrangian-Type Algorithm*, `arXiv:2106.11577v3` (2021), verified under **standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
megatheorems.

## Formalization Notes

Source file inspected: `SLPMM_ZZWX_r2.tex` (`arXiv:2106.11577v3`,
2021-06-22, lines 1–1411).

### 1. Missing `t = 0` Base Step in Lemma 5 (``, Equations `(14)`–`(15)`, lines 554–584)

- **Location in `arXiv:2106.11577v3`**: Section 2, Lemma 5 (``, equations `(14)`–`(15)`
  ``–``, lines 554–584), reproduced from Yu, Neely, and Wei (2017,
  Lemma 5).
- **Issue**: Lemma 5 assumes `Z_0 = 0` and `ℱ_0 = {∅, Ω}`, and then requires the one-step jump
  bound `|Z_{t+1} - Z_t| ≤ δ_max` and `t_0`-step conditional drift bound only for
  `t ∈ {1, 2, …}` (`1 ≤ t`), omitting `t = 0`. Without the `t = 0` hypothesis, `Z_1 - Z_0` is
  unconstrained by `δ_max` (and the `t_0`-step drift from `t = 0` is unconstrained), so both
  conclusions `(i)` (equation `(14)`, `\eqref{eq:aux1}`) and `(ii)` (equation `(15)`,
  `\eqref{eq:aux2}`) fail already at `t = 1`.
- **Formal Counterexample**: Proven in
  `ProbabilityTheory.exists_nontrivial_one_le_piecewise_drift_counterexample`
  (`PaperLib/Probability/Martingale/LightTailDrift.lean`) and specialized in
  `Papers.arxiv_2106_11577.exists_lemma5_one_le_counterexample`
  (`Papers/arxiv_2106_11577/Witnesses.lean`): on a fair coin space with `t_0 = 1`,
  `θ = δ_max = ζ = 1`, `Z_0 = 0`, `Z_1(true) = 100`, `Z_1(false) = 101`, and
  `Z_{t+1} = max(Z_t - 1, 0)` for all `t ≥ 1`, every hypothesis for `t ≥ 1` holds while both the
  expectation bound `(14)` and high-probability bound `(15)` (`μ = 1 / 2`) are violated at `t = 1`.
- **Resolution**: In SLPMM, Lemma 4 (``, equations `(11)`–`(13)`, lines 454–475)
  holds for **all** `k ≥ 0` (including `k = 0`, where `λ^0 = 0`). The reusable drift theorems
  `ProbabilityTheory.integral_le_of_piecewise_drift` and
  `ProbabilityTheory.measureReal_ge_le_of_piecewise_drift`
  (`PaperLib/Probability/Martingale/LightTailDrift.lean`) require the step and drift bounds
  for all `t : ℕ` (`0 ≤ t`), and `integral_norm_slpmmDual_le_psi` /
  `measureReal_norm_slpmmDual_ge_le` (`Papers/arxiv_2106_11577/BasicProperties.lean`) supply
  Lemma 4 for all `k : ℕ`, establishing Lemma 6 (``, equations `(17)`–`(18)`)
  for every `k ≥ 0` with no weakening of the paper's results.

## Source & Attribution

- **Title**: *Solving Stochastic Optimization with Expectation Constraints Efficiently by a
  Stochastic Augmented Lagrangian-Type Algorithm*
- **Authors**: Liwei Zhang, Yule Zhang, Jia Wu, Xiantao Xiao
- **Source**: `arXiv:2106.11577v3` (`math.OC`, submitted 2021-06-22),
  https://arxiv.org/abs/2106.11577
- **Copyright**: Copyright (c) 2021 Liwei Zhang, Yule Zhang, Jia Wu, and Xiantao Xiao.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code and warranty disclaimer in Section 5 of
  `CC BY 4.0`: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation & Non-Endorsement Notice**: This directory and `Papers/arxiv_2106_11577.lean`
  constitute an adapted work (an AI-generated Lean 4 translation and formalization of the
  mathematical definitions, lemmas, theorems, and proofs from the source archive).
  In accordance with Section 5 of `CC BY 4.0`, the original work is provided without warranties of
  any kind, and no endorsement of this adaptation by the original authors is implied.

## Mathematical Scope & Verification Summary

- **Axiom profile**: Verified strictly under standard Lean axioms (`propext`, `Classical.choice`,
  `Quot.sound`); zero custom axioms and zero `megatheorem` axioms are used.
- **Shared mathematical foundations**:
  - `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin p)` (`Mathlib.Analysis.InnerProductSpace.PiL2`),
  - `ProperCone.nonnegOrthant (Fin p)` and `ProperCone.proj` (`PaperLib.Optimization.Conic.ProperCone`),
  - `StrongConvexOn` (`Mathlib.Analysis.Convex.Strong`, `TauCeti.Analysis.Convex.Strong`),
  - `ProbabilityTheory.prefixFiltration` (`PaperLib.Statistics.Sequential.WaldIdentity`) and
    conditional expectation freezing under independence
    (`TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`),
  - Multi-step conditional Azuma–Hoeffding MGF bounds
    (`PaperLib.Probability.Martingale.QueueDrift`),
  - Lan's (2020, Lemma 4.1) light-tail martingale-difference concentration, Yu–Neely–Wei's (2017,
    Lemma 5) piecewise queue drift moments/tails (repaired to `0 ≤ t`), and Yu–Neely–Wei's (2017,
    Lemma 9) supermartingale bad-event concentration
    (`PaperLib.Probability.Martingale.LightTailDrift`).
- **Formalization notes**: The `t ≥ 1` vs. `t ≥ 0` index-range omission in cited Lemma 5 (``,
  equations `(14)`–`(15)`) and its compiling counterexample are documented in
  `## Formalization Notes`.

## Proof Notes & Generalizations

- **Direct variational-inequality proof of Lemma 2 (``)**: `norm_slpmmStep_sub_le`
  proves the exact bound of Lemma 2 directly from the first-order optimality variational inequality
  of `(3)` without requiring the step-size condition `2 α - p κ_g^2 σ > 0` (avoiding line 412 of
  `SLPMM_ZZWX_r2.tex`, where `2 / (2 α - p κ_g^2 σ) > 1 / α`); consequently Lemma 7
  (`integral_gVec_slpmmAvg_le`), Theorem 1(i) (`expected_constraint_rate`), and Theorem 2
  (`high_prob_constraint_rate`) hold for all `1 ≤ K` rather than only `K > max(1, p κ_g^2 / 2)`.
- **Exact printed constants `θ₁, θ₃` in Theorem 2 (``)**: At equation `(29)`
  (`\eqref{eq:a5}`, line 880), substituting `s = ⌈√K⌉` and `μ = exp(-ρ) / (K + 1)` into
  `φ(σ, α, s, μ)` yields `16 β_0^2 / ε_0`, whereas Theorem 2's printed constants `θ₁` and `θ₃`
  (lines 844, 848, 886) have linear `16 β_0 / ε_0`. Rather than inflating `θ₁` and `θ₃` to `β_0^2`,
  `high_prob_constraint_rate` proves the **exact printed statement** of Theorem 2 via a
  simultaneous last-exit / first-hit crossing-interval concentration bound
  (`measureReal_exists_le_norm_slpmmDual_ge_le`) combining multi-step Azuma–Hoeffding and
  light-tail MGF bounds along the Slater drift inequality.
- **Minor notation alignment in Theorem 3 (``)**: Theorem 3 (lines 969, 1022)
  typesets `2 σ_0 ρ / √K` for the Assumption 6 objective light-tail parameter `σ_o > 0` (equations
  `(30)`–`(31)`); `high_prob_objective_rate` uses `σo` consistently.

## Module Layout

| File | Paper Sections | Description |
|:--- |:--- |:--- |
| `Papers/arxiv_2106_11577.lean` | All | Top-level entry module exporting the full formalization. |
| `Papers/arxiv_2106_11577/Defs.lean` | §1, §2, §3, §4 | Problem `(1)`, feasible set `Φ` `(2)`, linearized augmented Lagrangian `(4)`, unique primal-dual SLPMM updates `(3)`–`(6)`, adapted stochastic process `(x^k, λ^k)` and Cesàro average `x̂^K`, and constants `β₀, ϑ, κ₀..κ₃, κ̄, ψ, φ, θ₁..θ₅`. |
| `Papers/arxiv_2106_11577/BasicProperties.lean` | §2 (`lem:opt-x`–`lem:lambda`) | Subproblem variational inequalities `(7)`–`(8)` (`eq:opt-x-1`, `eq:opt-x-2`), primal step norm bound (`lem:aux3`), Slater conditional inner-product inequality (`lem:aux4`), piecewise `s`-step drift `(11)`–`(13)` (`lem:aux5`), and dual multiplier expectation and tail bounds `(16)`–`(18)` (`lem:lambda`). |
| `Papers/arxiv_2106_11577/ExpectedRates.lean` | §3 (`lem:cons`, `lem:obj`, `th:rate`) | Expected constraint violation `(19)` (`lem:cons`), expected objective suboptimality `(20)`–`(23)` (`lem:obj`), and `O(1 / √K)` expected convergence rates (`th:rate (i)` and `(ii)`). |
| `Papers/arxiv_2106_11577/HighProbConstraints.lean` | §4 (`eq:a3`, `th:cons-pr`) | Light-tail constraint martingale concentration `(27)` (`eq:a3`), simultaneous crossing-interval maximum-norm bound on `‖λ^k‖`, and `O(log K / √K)` high-probability constraint violation bound (`th:cons-pr`). |
| `Papers/arxiv_2106_11577/HighProbObjective.lean` | §4 (`eq:a6`, `eq:a7`, `lem:Yu2`, `lem:l13`, `th:obj-pr`) | Light-tail objective martingale concentration `(30)`–`(31)` (`eq:a6`, `eq:a7`), supermartingale bad-event concentration (`lem:l13`), and `O((log K)^{3/2} / √K)` high-probability objective suboptimality bound (`th:obj-pr`). |
| `Papers/arxiv_2106_11577/Subproblem.lean` | §5.1 (`eq:general-subp`) | Normalized `1`-strongly convex subproblem `φ` `(34)`, Lipschitz continuity of `∇φ`, convex QP reformulation, and closed-form stationary point `x̃` for `p = 1`. |
| `Papers/arxiv_2106_11577/Witnesses.lean` | §5.3 & §2 (`lem:Yu1`) | Multi-dimensional (`n = 2, p = 2`) joint stochastic QCQP non-vacuity witness simultaneously satisfying Assumptions 1–6 and instantiating Theorems 1–3, `n = 2, p = 1` closed-form subproblem specialization, and fair-coin counterexample to the `t ≥ 1` index-range omission in Lemma 5. |

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2106_11577` unless explicitly prefixed
by `ProbabilityTheory.` or `MeasureTheory.` (`PaperLib/Probability/Martingale/LightTailDrift.lean`).

| Source Reference (`SLPMM_ZZWX_r2.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Problem `(1)`–`(2)` (``, ``) | `fObj`, `gVec`, `feasibleSet`, `IsOptimal`, `convexOn_fObj`, `convexOn_gVec_ofLp` |
| Algorithm 1 `(3)`–`(6)` (``, ``, ``, ``) | `augLagrangian`, `slpmmSubObj`, `existsUnique_isMinOn_slpmmSubObj`, `slpmmStep`, `slpmmDualStep`, `slpmmPrimal`, `slpmmDual`, `slpmmAvg`, `measurable_slpmmState` |
| Lemma 1 (``, `(7)`–`(8)`) | `opt_x_step_le`, `opt_x_step_self_le` |
| Lemma 2 (``) | `norm_slpmmStep_sub_le` |
| Lemma 3 (``) | `condExp_inner_slpmmDual_G_le` |
| Lemma 4 (``, `(11)`–`(13)`) | `beta0`, `vartheta`, `abs_norm_slpmmDual_succ_sub_le`, `condExp_norm_slpmmDual_add_sub_le` |
| Lemma 5 (``, `(14)`–`(15)`) | `ProbabilityTheory.integral_le_of_piecewise_drift`, `ProbabilityTheory.measureReal_ge_le_of_piecewise_drift`, `exists_lemma5_one_le_counterexample` |
| Lemma 6 (``, `(16)`–`(18)`) | `kappa0`, `kappa1`, `kappa2`, `kappa3`, `psi`, `phi`, `piecewise_drift_bound_eq_psi`, `piecewise_drift_tail_eq_phi`, `integral_norm_slpmmDual_le_psi`, `measureReal_norm_slpmmDual_ge_le` |
| Lemma 7 (``, `(19)`) | `gVec_ofLp_le_of_slpmmStep`, `integral_gVec_slpmmAvg_le` |
| Lemma 8 (``, `(20)`–`(23)`) | `F_slpmmStep_le`, `integral_fObj_slpmmAvg_sub_le` |
| Theorem 1 (`` `(i)` & `(ii)`) | `kappaBar`, `expected_constraint_rate`, `expected_objective_rate` |
| Light-tail constraint bound `(27)` (``) | `ProbabilityTheory.measureReal_inv_mul_sum_range_ge_le_exp_of_lightTail`, `measureReal_avg_gVec_sub_G_ge_le_exp` |
| Theorem 2 (``) | `theta1`, `theta2`, `theta3`, `theta4`, `measureReal_exists_le_norm_slpmmDual_ge_le`, `high_prob_constraint_rate` |
| Light-tail objective bounds `(30)`–`(31)` (``, ``) | `measureReal_avg_fObj_sub_F_ge_le_exp`, `measureReal_avg_F_sub_fObj_ge_le_exp` |
| Lemma 9 (``) & Lemma 10 (``) | `MeasureTheory.Supermartingale.measureReal_ge_le_exp_add_sum_bad`, `dualInnerProcess`, `measureReal_dualInnerProcess_ge_le` |
| Theorem 3 (``) | `theta5`, `high_prob_objective_rate` |
| Subproblem `(34)` (``, ``) | `phiSubp`, `slpmmSubObj_eq_alpha_mul_phiSubp_add`, `strongConvexOn_phiSubp`, `lipschitzWith_phiSubpGrad`, `phiSubp_eq_sInf_qp`, `phiSubpStationaryOne`, `phiSubpGrad_phiSubpStationaryOne_eq_zero`, `isMinOn_phiSubp_one_of_mem_interior`, `slpmmStep_eq_phiSubpStationaryOne_of_mem` |
| Joint `n = 2, p = 2` Stochastic QCQP Non-Vacuity (§5.3) | `qcqp_joint_convergence_rates`, `exists_qcqp_joint_convergence_witness`, `qcqp_slpmmStep_zero_eq_phiSubpStationaryOne` |

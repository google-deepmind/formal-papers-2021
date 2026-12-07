# Formalization of `arXiv:2104.12328`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of E. Flayac and I. Shames, *Non-uniform Observability for Moving Horizon
Estimation and stability with respect to additive perturbation* (`arXiv:2104.12328`, 2023 SICON
revision, DOI `10.1137/22m1475132`, submitted `2023-10-17`). All declarations reside under
`Papers.arxiv_2104_12328.MHE` and are exported by `Papers/arxiv_2104_12328.lean`.

## Source & Attribution

- **Title**: *Nonuniform Observability for Moving Horizon Estimation and Stability with Respect to Additive Perturbation*
- **Author(s)**: Emilien Flayac, Iman Shames
- **Copyright**: Copyright © 2023 Emilien Flayac, Iman Shames (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.12328 (`arXiv:2104.12328v5`); DOI: https://doi.org/10.1137/22m1475132; SIAM Journal on Control and Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every** compiled definition, assumption, lemma, proposition, theorem,
corollary, and mathematical remark in the paper (Sections 2–5 and Appendices A–J), proved **under
standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero
external megatheorem axioms.

Eight mathematical statement discrepancies identified in the compiled LaTeX source are documented in
[Formalization Notes](#formalization-notes); each is accompanied by a compiling counterexample/disproof theorem under
standard Lean axioms and a sharp repaired characterization used downstream (with all proofs
completed end-to-end).

## Canonical Carriers and Reused Infrastructure

- **Finite-dimensional state, input, and output spaces**: `EuclideanSpace ℝ (Fin n_x)`,
  `EuclideanSpace ℝ (Fin n_u)`, `EuclideanSpace ℝ (Fin n_y)` (`PiLp 2`).
- **Continuous path and Banach disturbance spaces**: `C(Icc a b, E)` with the supremum norm, and
  essential-supremum disturbance spaces `Lp E ∞ (volume.restrict S)` (`MeasNoiseLp`, `ProcNoiseLp`,
  `WindowNoiseSpace`, `GlobalMeasNoiseLp`, `GlobalProcNoiseLp`, `GlobalNoiseSpace`).
- **Shared mathematical prerequisites**:
  - Class-$\mathcal{K}$ functions (`ODE.IsClassK`) from `PaperLib.Analysis.ODE.ControlBarrier`.
  - Second-order Taylor remainder and local-minimum Hessian bounds from
    `PaperLib.Analysis.Calculus.SecondOrderTaylor` and `PaperLib.Analysis.Convex.HessianTaylor`.
  - Quantitative Banach uniform implicit function theorem (`ContDiffOn.exists_uniform_implicit_function`,
    `ContDiffOn.exists_uniform_implicit_function_ball`, range left-inverse / coercivity bounds)
    in `PaperLib.Analysis.Calculus.UniformImplicit`.
  - Carathéodory ODE integration, Grönwall estimates, implicit function theorem, Arzelà–Ascoli
    compactness, `Lp` zero-extension, and absolute continuity from `TauCeti`.

## Module Overview

- Umbrella module: [Papers/arxiv_2104_12328.lean](Papers/arxiv_2104_12328/) (`Papers.arxiv_2104_12328`)
- **Paper modules (`Papers/arxiv_2104_12328/`)**:
  1. `ControlFlow.lean`: piecewise-continuous admissible inputs (`IsPiecewiseContinuousInput`),
     controlled ODE trajectories (`IsControlSol`, `HasGlobalControlFlow`, `HasGlobalSystemFlow`),
     uniqueness via Grönwall (`IsControlSol.unique`), flow semigroup law (`controlFlow_trans`), and
     joint/Lipschitz continuity (`continuousOn_controlFlow`, `lipschitzOn_controlFlow_closedBall`).
  2. `Observability.lean`: classical observability hierarchy (`IsDistinguishableUsing`,
     `IsObservable`, `IsWeaklyObservable`, `IsLocallyWeaklyObservable`, `IsUniversalInput`,
     `IsUniformlyObservable`), cumulative output error (`cumOutputError`), persistence
     (`IsPersistentInput`, `IsRegularlyPersistentInput`), compact-ball and global class-$\mathcal{K}$
     minorants, and counterexamples for Proposition 2.7 and Lemma 2.10
     (`prop_universal_input_counterexample`, `kappa_cont_pos_def_counterexample`).
  3. `Persistence.lean`: FIE and MHE global/local optimality (`IsGlobalMinSol`, `IsLocalMinSol`,
     `IsStrictLocalMinSol`), FIE/MHE characterizations and counterexamples for Propositions 3.3–3.4
     (`global_solution_universal_input_zero_counterexample`,
     `global_solution_universal_input_right_jump_counterexample`,
     `global_solution_pers_input_counterexample`), weak and weakly regular persistence
     (`IsWeaklyPersistentAt`, `IsWeaklyRegularlyPersistentAt`, `IsWeaklyRegularlyPersistentOn`),
     local optimality (`isStrictLocalMinSol_mhe_of_isWeaklyPersistentAt`), and finite sensitivity
     (`HasFiniteSensitivity`).
  4. `PicardOperators.lean`: Banach `Lp ∞` primitive (`primCLM`), path-evaluation (`evalPathCLM`),
     `C^m` Nemytskii composition (`nemLp`, `contDiff_nemLp`), and linear Carathéodory Picard
     invertibility (`picardLinearEquiv`, `norm_picardLinearEquiv_symm_apply_le`).
  5. `VariationalFlow.lean`: smooth flow path `controlFlowPath`, variational fundamental operator
     `flowDeriv` (`Φ_f`), regular boundedness (`IsRegularlyBoundedAt`), uniform `C²`/`C³` tube
     bounds (Lemma 4.13 / Appendix C), and positive/negative witnesses (`regularlyBoundedAt_witnesses`).
  6. `ProcessNoiseFlow.lean`: `Lp ∞` measurement/process noise spaces, restriction/zero-extension
     CLMs (`restrictLpCLM`, `extendZeroLpCLM`), perturbed Carathéodory flow (`perturbedControlFlow`,
     `perturbedRefTraj`), `C^m` process-noise Fréchet derivatives (Lemmas 4.19–4.20), uniform
     derivative stability (`HasUniformBoundedProcessNoiseDeriv`, Hypothesis 4.21, Lemma 4.22), and
     Remark 5.3 witnesses (`processNoiseDeriv_witnesses`).
  7. `Gramian.lean`: `Lp ∞` inner-product calculus, first and second Fréchet derivatives of
     `cumOutputError` (Lemma 3.2 & Appendix A), nonlinear observability Gramian (`obsGramian`), and
     weak-persistence Hessian/Gramian characterizations (Proposition 4.5, Lemma 4.7, Corollary 4.8).
  8. `RegularGramian.lean`: weak regular persistence with finite sensitivity
     (`IsWeaklyRegularlyPersistentWithFiniteSensitivityAt`), uniform moving-horizon tube bounds,
     uniform Hessian/Gramian equivalence (Proposition 4.9, Lemma 4.14, Proposition 4.15,
     Corollary 4.16, Appendices D–E).
  9. `PerturbedObjective.lean`: perturbed MHE cost (`perturbedCumError`,
     `globalPerturbedCumError`), joint `C^1`/`C^2`/`C^3` Fréchet derivatives and cross-derivative
     integrals (Appendix F), oscillation bounds, and `(F.5)`–`(F.6)` sign counterexample
     (`fderiv_eta_fderiv_perturbedCumError_xi_sign_counterexample`).
  10. `Robustness.lean`: Lemma H.1 (`inverse_operator_norm_le_iff`), Proposition 4.24
      (`uniform_implicit_function_banach`, `uniform_implicit_function_banach_ball`) and
      sharpness bridges (`uniform_implicit_boundary_attainment`,
      `uniform_implicit_minus_sign_witness`), Theorem 4.23 (`weak_persistence_perturbed_mhe_robustness`),
      Theorem 4.25 & Remark 4.27 (`weak_regular_persistence_perturbed_mhe_robustness`), active
      non-vacuity witness (`weak_reg_per_robustness_witness`), and `g₃(0, 0) = 0`
      counterexample (`weak_reg_per_robustness_g3_zero_counterexample`).
  11. `BearingLocalization.lean`: 2D bearing-only localization system (`bearingDyn`,
      `bearingOutput`), smooth core regularization (`bearingOutputSmooth`), Gramian eigenvalues,
      Proposition 5.1 classification of radial constant, circular, and outward spiral trajectories,
      Remark 5.2 non-uniform observability (`not_isUniformlyObservable_bearingDyn`), and `(5.7)`–`(5.8)`
      counterexamples (`circularInput_free_radius_beacon_collision`,
      `outwardSpiralInput_factored_omega_mismatch`).

## Source-to-Lean Correspondence

| Paper Reference | Formalized Declaration(s) |
| :--- | :--- |
| §2, `(2.1)`–`(2.2)` | `MHE.IsPiecewiseContinuousInput`, `MHE.IsControlSol`, `MHE.controlFlow`, `MHE.refTraj` |
| §2, Defs. `2.1`–`2.6`, `2.8`–`2.9`, `2.11` | `MHE.IsDistinguishableUsing`, `MHE.IsObservable`, `MHE.IsWeaklyObservable`, `MHE.IsLocallyWeaklyObservable`, `MHE.IsUniversalInput`, `MHE.IsUniformlyObservable`, `MHE.cumOutputError`, `MHE.IsPersistentInput`, `MHE.IsRegularlyPersistentInput` |
| §2, Prop. `2.7`, Lem. `2.10` | `MHE.isUniversalInput_iff_exists_forall_cumOutputError_pos`, `MHE.prop_universal_input_counterexample`, `MHE.exists_isClassK_le_on_closedBall`, `MHE.exists_isClassK_le_iff`, `MHE.kappa_cont_pos_def_counterexample` |
| §3, Def. `3.1`, Lem. `3.2` | `MHE.IsGlobalMinSol`, `MHE.IsLocalMinSol`, `MHE.IsStrictLocalMinSol`, `MHE.isGlobalMinSol_cumOutputError`, `MHE.contDiff_two_cumOutputError_right`, `MHE.fderiv_cumOutputError_self` |
| §3, Prop. `3.3`, Prop. `3.4` | `MHE.isUniversalInputOn_iff_unique_globalMinSol`, `MHE.global_solution_universal_input_zero_counterexample`, `MHE.global_solution_universal_input_right_jump_counterexample`, `MHE.IsPersistentInput.exists_unique_globalMinSol_mhe`, `MHE.isPersistentInput_iff_uniform_cumOutputError_sep`, `MHE.global_solution_pers_input_counterexample` |
| §4.1, Defs. `4.1`–`4.2`, Prop. `4.3`, Def. `4.4` | `MHE.IsWeaklyPersistentAt`, `MHE.IsWeaklyRegularlyPersistentAt`, `MHE.IsWeaklyRegularlyPersistentOn`, `MHE.isStrictLocalMinSol_mhe_of_isWeaklyPersistentAt`, `MHE.HasFiniteSensitivity` |
| §4.2, Prop. `4.5`, Def. `4.6`, Lem. `4.7`, Cor. `4.8`, App. A–B | `MHE.obsGramian`, `MHE.fderiv_cumOutputError_eq_integral`, `MHE.fderiv_two_cumOutputError_eq_integral`, `MHE.isWeaklyPersistentWithFiniteSensitivityAt_iff_hessian_pos`, `MHE.obsGramian_pos_iff_exists_ball_hessian_pos`, `MHE.isWeaklyPersistentWithFiniteSensitivityAt_iff_exists_obsGramian_pos` |
| §4.3, Prop. `4.9`, Hyps. `4.10`–`4.11`, Def. `4.12`, Lems. `4.13`–`4.14`, Prop. `4.15`, Cor. `4.16`, App. C–E | `MHE.IsRegularlyBoundedAt`, `MHE.IsRegularlyBoundedAt.exists_bound_flowDeriv_three`, `MHE.obsGramian_lower_bound_iff_hessian_lower_bound`, `MHE.exists_hessian_lower_bound_of_isWeaklyRegularlyPersistentWithFiniteSensitivityAt`, `MHE.isWeaklyRegularlyPersistentWithFiniteSensitivityAt_iff_obsGramian_lower_bound` |
| §4.4, Perturbed Flow & Bounds (Lems. `4.19`–`4.20`, Hyp. `4.21`, Lem. `4.22`) | `MHE.WindowNoiseSpace`, `MHE.GlobalNoiseSpace`, `MHE.perturbedControlFlow`, `MHE.perturbedRefTraj`, `MHE.exists_bound_perturbedRefTraj_window`, `MHE.contDiff_perturbedRefTraj_w`, `MHE.HasUniformBoundedProcessNoiseDeriv`, `MHE.exists_uniform_bound_perturbedRefTraj` |
| §4.4, App. F (Lem. `F.1`) | `MHE.perturbedCumError`, `MHE.globalPerturbedCumError`, `MHE.fderiv_perturbedCumError_xi_eq_integral`, `MHE.fderiv_two_perturbedCumError_xi_eq_integral`, `MHE.fderiv_v_fderiv_perturbedCumError_xi_eq_integral`, `MHE.fderiv_w_fderiv_perturbedCumError_xi_eq_integral`, `MHE.fderiv_eta_fderiv_perturbedCumError_xi_sign_counterexample` |
| §4.4, Thm. `4.23`, Prop. `4.24`, Thm. `4.25`, Rem. `4.27`, App. G–I | `MHE.weak_persistence_perturbed_mhe_robustness`, `MHE.inverse_operator_norm_le_iff`, `MHE.uniform_implicit_function_banach`, `MHE.uniform_implicit_function_banach_ball`, `MHE.weak_regular_persistence_perturbed_mhe_robustness`, `MHE.weak_reg_per_robustness_witness`, `MHE.weak_reg_per_robustness_g3_zero_counterexample` |
| §5, Prop. `5.1`, Rems. `5.2`–`5.3`, App. J | `MHE.bearingDyn`, `MHE.bearingOutput`, `MHE.bearingOutputSmooth`, `MHE.not_isWeaklyPersistentAt_radialConstInput`, `MHE.not_isUniformlyObservable_bearingDyn`, `MHE.isWeaklyRegularlyPersistentAt_circularInput`, `MHE.isWeaklyPersistentAt_outwardSpiralInput`, `MHE.tendsto_norm_obsGramian_outwardSpiralInput`, `MHE.processNoiseDeriv_witnesses`, `MHE.circularInput_free_radius_beacon_collision`, `MHE.outwardSpiralInput_factored_omega_mismatch` |

## Formalization Notes

This section records mathematical statement discrepancies identified while formalizing E. Flayac and
I. Shames, *Non-uniform Observability for Moving Horizon Estimation and stability with respect to
additive perturbation* (`arXiv:2104.12328`, 2023 SICON revision, DOI
`10.1137/22m1475132`, compiled from `ex_article.tex`). Each entry
below cites the compiled source label and line numbers under the standing hypotheses of the paper,
points to a compiling counterexample theorem in `Papers.arxiv_2104_12328.MHE` proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and records the corresponding
repaired theorem used downstream.

---

### 1. Pointwise vs. Uniform Horizon in Proposition 2.7 (`prop_universal_input`)

- **Compiled source**: `ex_article.tex:186–192` (labels `prop_universal_input`,
  `eq:integral_universal_input`).
- **Statement discrepancy**: Definition 2.5 (`def:universal_input`, `ex_article.tex:167–174`)
  defines an input trajectory `u` to be universal if there exists a **single** time horizon
  `t ≥ 0` distinguishing every pair `ξ₁ ≠ ξ₂` on `[0, t]`. Proposition 2.7 swaps the quantifiers
  and asserts that `u` is universal if and only if for every `ξ₁ ≠ ξ₂`, there exists `t ≥ 0` (which
  may depend on `(ξ₁, ξ₂)`) such that `l(0, t, ξ₁, ξ₂, u) > 0`. That weaker pointwise-horizon
  condition characterizes pointwise distinguishability (`IsDistinguishableUsing`) rather than
  universality.
- **Disproof theorem**: `Papers.arxiv_2104_12328.MHE.prop_universal_input_counterexample`
  (`Observability.lean`) constructs a `C²` system on `ℝ` (`f(x, u) = -1`, `h(x, u) = (min x 0)³`,
  `u = 0`) satisfying every standing hypothesis where every distinct pair `(ξ₁, ξ₂)` eventually
  achieves `l(0, t, ξ₁, ξ₂, u) > 0`, yet no uniform horizon `t ≥ 0` distinguishes all pairs.
- **Repaired theorems**:
  - `Papers.arxiv_2104_12328.MHE.isUniversalInput_iff_exists_forall_cumOutputError_pos`
    (uniform `∃ t ≥ 0, ∀ ξ₁ ≠ ξ₂, ...` characterization of universality).
  - `Papers.arxiv_2104_12328.MHE.forall_isDistinguishableUsing_iff_cumOutputError_pos`
    (pointwise `∀ ξ₁ ≠ ξ₂, ∃ t ≥ 0, ...` characterization of global distinguishability).

---

### 2. Global Class-$\mathcal{K}$ Minorant Without Coercivity in Lemma 2.10 (`lem:kappa_cont_pos_def`)

- **Compiled source**: `ex_article.tex:216–221` (label `lem:kappa_cont_pos_def`, citing Lemma 4.3
  of Khalil, *Nonlinear Systems*, 2002).
- **Statement discrepancy**: The lemma claims that any continuous function `F : ℝⁿ → ℝ` satisfying
  `F(0) = 0` and `F(ξ) > 0` for all `ξ ≠ 0` admits a global class-$\mathcal{K}$ minorant
  `κ(‖ξ‖) ≤ F(ξ)` on all of `ℝⁿ`. Because a class-$\mathcal{K}$ function is strictly increasing on
  `[0, ∞)`, `κ(‖ξ‖)` cannot decay to `0` as `‖ξ‖ → ∞`; thus a global class-$\mathcal{K}$ minorant
  exists if and only if `F` is additionally bounded away from `0` outside every ball around the
  origin (for example, radially unbounded, or locally on any compact ball `closedBall 0 R`).
- **Disproof theorem**: `Papers.arxiv_2104_12328.MHE.kappa_cont_pos_def_counterexample`
  (`Observability.lean`) verifies that `F(ξ) = ‖ξ‖² / (1 + ‖ξ‖⁴)` on `ℝ` is `C^∞`, satisfies
  `F(0) = 0` and `F(ξ) > 0` for all `ξ ≠ 0`, yet admits no global class-$\mathcal{K}$ radial
  lower bound.
- **Repaired theorems**:
  - `Papers.arxiv_2104_12328.MHE.exists_isClassK_le_on_closedBall` and
    `Papers.arxiv_2104_12328.MHE.exists_isClassK_le_on_closedBall_pair` (compact-ball version
    used in Sections 4.1–4.3).
  - `Papers.arxiv_2104_12328.MHE.exists_isClassK_le_iff` (exact global characterization via
    uniform positivity outside every ball).

---

### 3. Full Information Estimation at $t = 0$ and Endpoint Jumps in Proposition 3.3 (`prop:global_solution_universal_input`)

- **Compiled source**: `ex_article.tex:408–410` (label `prop:global_solution_universal_input`).
- **Statement discrepancy**: The proposition claims that for any `t ≥ 0`, `u` is universal on
  `[0, t]` if and only if for every `x₀ ∈ ℝ^{n_x}`, `x₀` is the unique global minimizer of
  `ξ ↦ l(0, t, x₀, ξ, u)`. Two boundary conditions prevent equivalence without extra hypotheses:
  1. At `t = 0`, `l(0, 0, x₀, ξ, u) = 0` identically, so no point is a unique global minimizer when
     `n_x ≥ 1`, whereas any `u` is universal on `[0, 0]` whenever `ξ ↦ h(ξ, u(0))` is injective.
  2. Even for `t > 0`, a piecewise-continuous (in fact right-continuous) input `u` jumping at the
     right endpoint `s = t` can distinguish all states solely at the single point `s = t` while
     leaving `l(0, t, x₀, ξ, u) = 0` identically as a Lebesgue integral.
- **Disproof theorems**:
  - `Papers.arxiv_2104_12328.MHE.global_solution_universal_input_zero_counterexample`
    (`Persistence.lean`, `t = 0`, `f = 0`, `h(x, u) = x`, `u = 0`).
  - `Papers.arxiv_2104_12328.MHE.global_solution_universal_input_right_jump_counterexample`
    (`Persistence.lean`, `t = 1`, `f = 0`, `h(x, u) = u · x`, `u = 1_{[1, ∞)}`).
- **Repaired theorems**: `Papers.arxiv_2104_12328.MHE.isUniversalInputOn_iff_unique_globalMinSol`
  (requiring `0 < t` and left-continuity of `u` at `t`) and
  `Papers.arxiv_2104_12328.MHE.isUniversalInputOn_iff_unique_globalMinSol_of_continuousOn`.

---

### 4. Global MHE Uniqueness vs. Persistence Without Uniform Separation in Proposition 3.4 (`prop:global_solution_pers_input`)

- **Compiled source**: `ex_article.tex:430–433` (label `prop:global_solution_pers_input`).
- **Statement discrepancy**: The converse direction asserts that unique global minimality of
  `x(t - T)` for `ξ ↦ l(t - T, t, x(t - T), ξ, u)` across all `t ≥ T` and `x₀ ∈ ℝ^{n_x}` implies
  persistence of `u` (Definition 2.9, `def:persistent_input`). As in Item 2, uniqueness only implies
  `l(t - T, t, ξ₁, ξ₂, u) > 0` for `ξ₁ ≠ ξ₂`, which fails to produce a global class-$\mathcal{K}$
  minorant `κ_t(‖ξ₁ - ξ₂‖)` when output differences saturate at infinity.
- **Disproof theorem**: `Papers.arxiv_2104_12328.MHE.global_solution_pers_input_counterexample`
  (`Persistence.lean`, `f = 0`, `h(x, u) = arctan x`, `u = 0`), where `x(t - T)` is the unique
  global minimizer for every `T > 0`, `t ≥ T`, and `x₀`, yet `u` is not persistent.
- **Repaired theorems**:
  - `Papers.arxiv_2104_12328.MHE.IsPersistentInput.exists_unique_globalMinSol_mhe` (unconditional
    forward implication).
  - `Papers.arxiv_2104_12328.MHE.isPersistentInput_iff_uniform_cumOutputError_sep` (exact
    equivalence using uniform off-diagonal separation on `{‖ξ₁ - ξ₂‖ ≥ r}`).

---

### 5. Quantitative Uniform Implicit Function Theorem in Proposition 4.24 (`prop:uni_implicit_function_th`)

- **Compiled source**: `ex_article.tex:1007–1044` (labels `prop:uni_implicit_function_th`,
  `eq:diff_phi`; see also `ex_article.tex:1500`).
- **Statement discrepancies**:
  1. **Closed vs. open target ball** (`ex_article.tex:1026, 1030`): Under the non-strict condition
     `L · g₂(δ) ≤ ε · (1 - α)` in hypothesis `(vii)`, the contraction self-map preserves the
     **closed** ball `closedBall (y_{0,t}) ε` (as used in the paper's own proof at
     `ex_article.tex:1590`), whereas the proposition statement writes `ϕ_t : B(x_{0,t}, δ) →
     B(y_{0,t}, ε)`. When `L · g₂(δ) = ε · (1 - α)`, `ϕ_t(x)` can attain the sphere
     `‖ϕ_t(x) - y_{0,t}‖ = ε`. Strict inequality `L · g₂(δ) < ε · (1 - α)` is needed for open-ball
     containment.
  2. **Omitted minus sign in `dϕ_t`** (`ex_article.tex:1038`): Differentiating `F(t, x, ϕ_t(x)) = 0`
     yields `dϕ_t(x) = -(d_y F(t, x, ϕ_t(x)))⁻¹ ∘ d_x F(t, x, ϕ_t(x))`; the displayed equation in
     `(c)` omits the leading minus sign (the same minus sign is omitted in proof display `(G.5)` at
     `ex_article.tex:1500`). Minor notation typos in the same statement also occur at line 1008
     (`δ>`), lines 1035/1038/1041 (`x_`), and line 1041 (codomain `X` vs. `Y`).
- **Disproof / witness theorems**:
  - `Papers.arxiv_2104_12328.MHE.uniform_implicit_boundary_attainment` (`Robustness.lean`, via
    `ContDiffOn.exists_uniform_implicit_boundary_attainment`) exhibits an explicit smooth family
    satisfying all hypotheses `(i)`–`(vii)` with equality `L · g₂(δ) = ε · (1 - α)` where
    `ϕ(1) = 1 ∉ ball 0 1`.
  - `Papers.arxiv_2104_12328.MHE.uniform_implicit_minus_sign_witness` (`Robustness.lean`, via
    `ContDiffOn.exists_uniform_implicit_minus_sign_witness`) exhibits `F(x, y) = x + y` where
    `dϕ(0) ≠ (d_y F)⁻¹ ∘ d_x F`.
- **Repaired theorems**: `Papers.arxiv_2104_12328.MHE.uniform_implicit_function_banach` (closed
  target ball with the minus sign) and
  `Papers.arxiv_2104_12328.MHE.uniform_implicit_function_banach_ball` (strict inequality for the
  open ball).

---

### 6. Non-Vanishing Gain $g_3$ at $(0, 0)$ in Theorem 4.25 (`th_weak_reg_per_robustness`)

- **Compiled source**: `ex_article.tex:1052–1061` (labels `th_weak_reg_per_robustness`,
  `eq:error_solution_perturbed_weak_reg_per`) and proof line `1706–1708`.
- **Statement discrepancy**: Theorem 4.25 asserts the existence of three functions `g₁`, `g₂`, `g₃`
  "vanishing at `0`" satisfying `(4.28)`–`(4.29)`, including
  `‖ξ^*_t(η) - x(t - T)‖ ≤ (g₃(ν, R) / (μ - g₁(ν, R))) · ‖η‖`. In the paper's proof
  (`ex_article.tex:1706–1708`), `g₃(ν, R)` is a bound on `‖d_η d_ξ l̃‖` whose limit as
  `(ν, R) → (0, 0)` is strictly positive (in Remark 4.27 and the proof it is constant `a₂(ν)` or
  uniformly bounded above by a positive constant `a₂ > 0`). Requiring `g₃(ν, R) → 0` as
  `(ν, R) → (0, 0)` makes `(4.28)`–`(4.29)` unsatisfiable even for linear exponentially stable
  systems. (Line 1710 in the proof also prints `g_3(R)` for `g_3(ν, R)`.)
- **Disproof theorem**:
  `Papers.arxiv_2104_12328.MHE.weak_reg_per_robustness_g3_zero_counterexample` (`Robustness.lean`)
  verifies that on `f(x, u) = -x + u`, `h(x, u) = x`, `U = closedBall 0 1`, `u = 0`, `x₀ = 0`,
  `T = 1`, all hypotheses of Theorem 4.25 hold, yet under constant measurement noise `v ≡ c · e₀`
  the unique minimizer satisfies `‖ξ^*_t(η)‖ = (2 / (1 + e⁻¹)) ‖η‖ > ‖η‖`, refuting the existence
  of any triple `(g₁, g₂, g₃)` all tending to `0` at the origin.
- **Repaired theorem & non-vacuity witness**:
  `Papers.arxiv_2104_12328.MHE.weak_regular_persistence_perturbed_mhe_robustness` establishes
  Theorem 4.25 and Remark 4.27 with `g₁, g₂` vanishing at `0` and `g₃` nonnegative and variable-wise
  non-decreasing (explicitly `g₃(ν, R) = a₂ > 0`), paired with the non-vacuity witness
  `Papers.arxiv_2104_12328.MHE.weak_reg_per_robustness_witness`.

---

### 7. Circular and Outward-Spiral Input Definitions in Section 5 (`eq:ex_input_circ`, `eq:ex_input_spi`, Proposition 5.1 `prop:ex_per`)

- **Compiled source**: `ex_article.tex:1153–1187` (labels `eq:ex_input_circ`,
  `eq:ex_input_spi`, `prop:ex_per`) vs. Appendix J (`ex_article.tex:1728–1746`).
- **Statement discrepancies**:
  1. **Free radius and `atan2` arguments in `(5.7)`** (`ex_article.tex:1153–1161, 1184`): Equation
     `(5.7)` and Proposition 5.1 (`prop:ex_per`) quantify over an arbitrary `r₀ > 0` before setting
     `r₀ = ‖ℓ - x₀‖` and `ψ₀ = atan2(ℓ₁ - x_{0,1}, ℓ₂ - x_{0,2})`. If `r₀` is free (`r₀ ≠ ‖ℓ - x₀‖`),
     the trajectory can pass directly through the beacon `ℓ` where `h` is singular; additionally,
     under the standard convention `atan2(y, x)`, `atan2(ℓ₁ - x_{0,1}, ℓ₂ - x_{0,2})` transposes the
     coordinates and points from `x₀` toward `ℓ` rather than using the polar angle of `x₀ - ℓ`,
     breaking constant distance from `ℓ`. The formula matching `(J.2)` (`ex_article.tex:1731–1735`)
     uses `r₀ = ‖ℓ - x₀‖` and `ψ₀ = atan2(x_{0,2} - ℓ₂, x_{0,1} - ℓ₁)`.
  2. **Factored `ω` in `(5.8)`** (`ex_article.tex:1167–1174`): Differentiating the spiral state
     trajectory `(J.3)` (`ex_article.tex:1742–1745`) produces `r₀ exp(α s) (ω [-sin, cos]^T +
     α [cos, sin]^T)`, whereas `(5.8)` factors `ω` outside the entire sum, creating an extra `ω`
     factor on the radial term `α [cos, sin]^T`.
- **Disproof theorems**:
  - `Papers.arxiv_2104_12328.MHE.circularInput_free_radius_beacon_collision`
    (`BearingLocalization.lean`, Part 1 shows beacon collision at `s = π` when `r₀ = 1` and
    `x₀ = (2, 0)`, `ℓ = 0`; Part 2 shows non-constant beacon distance under swapped
    `atan2(ℓ₁ - x_{0,1}, ℓ₂ - x_{0,2})`).
  - `Papers.arxiv_2104_12328.MHE.outwardSpiralInput_factored_omega_mismatch`
    (`BearingLocalization.lean`, shows the trajectory driven by literal `(5.8)` at `ω = 2, α = 1`
    differs from `(J.3)` at `s = π / 2`).
- **Repaired definitions and theorems**:
  `Papers.arxiv_2104_12328.MHE.circularInput`, `Papers.arxiv_2104_12328.MHE.refTraj_circularInput`,
  `Papers.arxiv_2104_12328.MHE.outwardSpiralInput`,
  `Papers.arxiv_2104_12328.MHE.refTraj_outwardSpiralInput`,
  `Papers.arxiv_2104_12328.MHE.isWeaklyRegularlyPersistentAt_circularInput`, and
  `Papers.arxiv_2104_12328.MHE.isWeaklyPersistentAt_outwardSpiralInput`.

---

### 8. Leading Minus Sign in Appendix F Cross-Derivatives `(F.5)`–`(F.6)` in Lemma F.1 (`lem:xi_v_diff_l_perturbed`)

- **Compiled source**: `ex_article.tex:1397–1399` (labels `lem:xi_v_diff_l_perturbed`,
  `eq:2_v_xi_diff_l_perturbed`, `eq:2_w_xi_diff_l_perturbed`).
- **Statement discrepancy**: In `(F.1)` (`ex_article.tex:1376`), the perturbed output and noise enter
  as `h(x̂(s, ξ), u(s)) - h(x̃(s, w), u(s)) - v(s)`. Differentiating with respect to `v` and `w`
  therefore carries a leading `-2` factor in both `(F.5)` and `(F.6)`, whereas the displayed
  formulas print `+2`. (The norm bounds `(F.7)` and `(F.9)` are unaffected; line 1372 also has a
  minor domain typo `ξ ∈ ℝ^{n_y}` for `ℝ^{n_x}`.)
- **Disproof theorem**:
  `Papers.arxiv_2104_12328.MHE.fderiv_eta_fderiv_perturbedCumError_xi_sign_counterexample`
  (`PerturbedObjective.lean`) evaluates both cross-derivatives on `f = 0`, `h(x, u) = x`, `u = 0`,
  `x₀ = 0`, `T = 1`, `t = 1` with constant perturbations `Δv ≡ e₀` and `Δw ≡ e₀`, obtaining `-2 ≠ 2`
  and `-1 ≠ 1`.
- **Repaired theorems**:
  `Papers.arxiv_2104_12328.MHE.fderiv_v_fderiv_perturbedCumError_xi_eq_integral` and
  `Papers.arxiv_2104_12328.MHE.fderiv_w_fderiv_perturbedCumError_xi_eq_integral`.

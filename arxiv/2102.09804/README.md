# Local Convergence of Adaptive Gradient Descent Optimizers (`arXiv:2102.09804v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Sebastian Bock and Martin Georg Weiß, *"Local Convergence of Adaptive Gradient Descent Optimizers"* (`arXiv:2102.09804v1`). All declarations in `Papers.arxiv_2102_09804` and the supporting library module [`PaperLib.Dynamics.DiscreteStability.Linearization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DiscreteStability/Linearization.lean) are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero megatheorems.

## Source & Attribution

- **Title**: *Local Convergence of Adaptive Gradient Descent Optimizers*
- **Author(s)**: Sebastian Bock, Martin Georg Weiß
- **Copyright**: Copyright © 2021 Sebastian Bock, Martin Georg Weiß (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09804 (`arXiv:2102.09804v1`); arXiv cs.LG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Compiled TeX scope**: Formalizes every mathematical definition, algorithm, lemma, theorem, corollary, analytical test problem, and proof in the compiled preprint `Local_Convergence_of_Adaptive_Gradient_Descent_Optimizers.tex` (up to `\end{document}`), excluding TeX-commented drafts and the conditional `\Deeinbindenfalse`-disabled global Basu corollary (L47, L636–688).
- **Empirical plots vs. mathematical claims**: Empirical training/parameter-sweep plots (Section V.A–B figures and Appendix A Fashion-MNIST experiments) are not numerical simulation scripts; every analytical objective, hyperparameter bound, threshold calculation, and convergence/instability assertion from Section V is formally proved in `Section4Optimizers.lean` and `NonVacuityWitnesses.lean`.
- **Source repairs and counterexamples**: Compiled statement and proof discrepancies resolved during formalization (such as requiring `0 < ε`, the uncentered norm in Eq. (14), and the `o(‖x - x_*‖)` estimate replacing the coarse global-perturbation step in Corollaries III.5–III.6) are documented with formal counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

- **Root module**: [`Papers/arxiv_2102_09804.lean`](Papers/arxiv_2102_09804/)
- **Reusable discrete linearization library**: [`PaperLib/Dynamics/DiscreteStability/Linearization.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Dynamics/DiscreteStability/Linearization.lean) — non-autonomous orbits and stability predicates (`Dynamics.nonautoOrbit`, `Dynamics.IsLocallyExpStablePt`, `Dynamics.IsNonautoLocallyExpStablePt`), operator-norm contraction linearization, and finite-dimensional discrete-time Lyapunov linearization via Stein renorming (`Dynamics.IsDiscreteAttractingPt.isLocallyExpStablePt`, `Dynamics.IsDiscreteAttractingPt.isAsymptoticallyStablePt`), plus non-normal and nonhyperbolic witnesses.
- [`StateSpaces.lean`](Papers/arxiv_2102_09804/StateSpaces.lean) — Euclidean block spaces `TwoBlockSpace n` (`ℝ^{2n}`) and `ThreeBlockSpace n` (`ℝ^{3n}`), coordinatewise vector operators, `hessianMatrix` (representing `TauCeti.hessianOperator`), and `SatisfiesAdamBound`.
- [`AdamSystems.lean`](Papers/arxiv_2102_09804/AdamSystems.lean) — Smoothed ADAM (`adamSystem`, `adamAutonomous`, `adamBiasPerturbation`, `adamOrbit`, `adamInitOrbit`), original Kingma–Ba ADAM (`origAdamSystem`, `origAdamAutonomous`, `origAdamDisturbance`, `origAdamBiasPerturbation`, `origAdamOrbit`, `origAdamInitOrbit`), second-moment nonnegativity invariants, critical-point fixed-point equivalences (`isFixedPt_threeBlock_zero_adamAutonomous_iff`, `forall_adamSystem_eq_threeBlock_zero_iff`), and `Optimization.adamStep` coordinate agreement.
- [`GamsDefs.lean`](Papers/arxiv_2102_09804/GamsDefs.lean) — Generic Adaptive Method Setup (`gamsStep`), full-batch SGD (`sgdStep`), RMSProp (`rmsPropStep`), AdaGrad (`adaGradStep`), AdaDelta (`adaDeltaStep`), critical-point fixed-point theorems, and exact Table I specializations (`gamsStep_sgd`, `gamsStep_rmsProp`, `gamsStep_adaGrad`, `gamsStep_adaDelta`, `gamsStep_adamAutonomous`).
- [`AppendixPillars.lean`](Papers/arxiv_2102_09804/AppendixPillars.lean) — Theorem II.1 (`linearized_stability_norm_lt_one`, `linearized_stability_attracting`), Theorem B.1 (`convergence_with_perturbation`, `convergence_with_perturbation_stein`), Theorem B.2 (`silvester_block_det`), Lemma B.3 (`gradient_lower_bound_near_nondegenerate_of_posDef`), Theorem B.4 (`converse_lyapunov_of_exp_stable`, plus `eq14_literal_false_of_nonzero_eq` and `eq14_concrete_counterexample`), and Theorem B.5 (`global_exp_stability_under_disturbances`, `local_exp_stability_under_disturbances`, `local_exp_stability_under_littleO_disturbance`, `local_nonauto_exp_stability_under_littleO_and_decay`).
- [`AdamJacobian.lean`](Papers/arxiv_2102_09804/AdamJacobian.lean) — `C¹` differentiability and exact Fréchet derivatives of `adamAutonomous` (`hasFDerivAt_adamAutonomous_of_pos`, `hasFDerivAt_adamAutonomous_zero_zero`), Theorem III.2 characteristic polynomial and eigenvalue roots (`charpoly_adamEqJacobianMatrix`, `complexifiedSpectrum_adamAutonomous_zero_zero`, `adamEqJacobian_eigenvalue_quadratic_roots`), Theorem III.3 open-unit-disk attractivity (`isDiscreteAttractingPt_adamAutonomous`, `spectralRadius_adamEqJacobian_lt_one`), and the negative-`ε` disproof (`adam_neg_eps_counterexample`).
- [`Section4Optimizers.lean`](Papers/arxiv_2102_09804/Section4Optimizers.lean) — Section IV, Table II, and Section V.C local convergence and obstruction theorems:
  - SGD (`isLocallyExpStablePt_sgdStep`, `tendsto_sgdStep_of_near`)
  - RMSProp (`isLocallyExpStablePt_rmsPropStep`, `tendsto_rmsPropStep_of_near`)
  - AdaGrad (`one_mem_complexifiedSpectrum_adaGradStep_zero`, `isDiscreteNonhyperbolicPt_adaGradStep_zero`, `not_isDiscreteAttractingPt_adaGradStep_zero`, `not_isLocallyAttractivePt_adaGradStep_zero`, `not_isLocallyExpStablePt_adaGradStep_zero`)
  - AdaDelta (`fderiv_adaDeltaStep_zero_zero_eq_of_ne_zero`, `isLocallyExpStablePt_adaDeltaStep`, `tendsto_adaDeltaStep_of_near`) and Zeiler `α = 1` quadratic dichotomy (`adaDelta_zeiler_converges_of_c_lt_two`, `adaDelta_zeiler_19_10_converges`, `adaDelta_zeiler_unstable_of_c_gt_two`, `adaDelta_zeiler_21_10_unstable`).
- [`AdamConvergence.lean`](Papers/arxiv_2102_09804/AdamConvergence.lean) — Corollary III.4 (`isNonautoLocallyExpStablePt_adamSystem`, `tendsto_adamOrbit_of_near`, `tendsto_adamInitOrbit_of_near`), Corollary III.5 (`origAdamDisturbance_littleO`, `isLocallyExpStablePt_origAdamAutonomous`, `isLocallyExpStablePt_origAdamAutonomous_of_strictConvexOn`, `tendsto_origAdamAutonomous_of_near`), Corollary III.6 (`isNonautoLocallyExpStablePt_origAdamSystem`, `isNonautoLocallyExpStablePt_origAdamSystem_of_strictConvexOn`, `tendsto_origAdamOrbit_of_near`, `tendsto_origAdamInitOrbit_of_near`), and the upstream `Optimization.adamFeedback` bridge (`adamFeedbackSystem`, `adamFeedback_eq_toAdamState_nonautoOrbit`, `tendsto_adamFeedback_of_near`).
- [`NonVacuityWitnesses.lean`](Papers/arxiv_2102_09804/NonVacuityWitnesses.lean) — Section V analytical objectives and joint non-vacuity:
  - Section V.A `quadTenObj w = (w 0)^2 / 2 + 10` (`strictConvexOn_quadTenObj`, `satisfiesAdamBound_quadTenObj_iff`, `not_satisfiesAdamBound_quadTenObj_eps_1e_8`, `not_satisfiesAdamBound_quadTenObj_eps_near`, `quadTenObj_converges_witness`)
  - Section V.B Exp 1–2 `quarticObj w = (w 0)^4 + (w 0)^3` (`isMinOn_quarticObj`, `not_convexOn_quarticObj`, `quarticObj_converges_exp1_witness`)
  - Section V.B Exp 3 `twoDimExpObj` on `ℝ²` (`isMinOn_twoDimExpObj`, `sup'_eigenvalues_hessianMatrix_twoDimExpObj_minPt`, `twoDimExpObj_joint_nonvacuity`).

## Correspondence to `arXiv:2102.09804v1`

| Paper Item | Lean Declaration(s) |
| :--- | :--- |
| Theorem II.1 (`th:Eigenvalues-Convergence`) | `linearized_stability_norm_lt_one`, `linearized_stability_attracting` |
| Algorithm 1 & Eq. (1) (`alg:ADAM`, `eq:Our_Inequality`) | `adamSystem`, `adamOrbit`, `adamInitOrbit`, `SatisfiesAdamBound`, `adam_neg_eps_counterexample` |
| Lemma III.1 (`eq:CriticalMeansFixedPoint`) | `critical_imp_fixedPt_adamAutonomous`, `isFixedPt_threeBlock_zero_adamAutonomous_iff`, `forall_adamSystem_eq_threeBlock_zero_iff` |
| Theorem III.2 (`th:Eigenvalues`) | `charpoly_adamEqJacobianMatrix`, `complexifiedSpectrum_adamAutonomous_zero_zero`, `adamEqJacobian_eigenvalue_quadratic_roots` |
| Theorem III.3 (`th:Spectral-radius-Jacobian`) | `isDiscreteAttractingPt_adamAutonomous`, `spectralRadius_adamEqJacobian_lt_one` |
| Corollary III.4 (`cor:Convergence`) | `abs_one_sub_adamBiasFactor_le`, `exists_norm_adamBiasPerturbation_le`, `isNonautoLocallyExpStablePt_adamSystem`, `tendsto_adamInitOrbit_of_near` |
| Corollary III.5 (`cor:ConvergenceAdamWithoutBias`) | `origAdamDisturbance_littleO`, `isLocallyExpStablePt_origAdamAutonomous`, `isLocallyExpStablePt_origAdamAutonomous_of_strictConvexOn`, `tendsto_origAdamAutonomous_of_near` |
| Corollary III.6 (Section III.A, `eq:OriginalAdam`) | `isNonautoLocallyExpStablePt_origAdamSystem`, `isNonautoLocallyExpStablePt_origAdamSystem_of_strictConvexOn`, `tendsto_origAdamInitOrbit_of_near`, `tendsto_adamFeedback_of_near` |
| Algorithm 2 & Table I (`alg:GAMS`, `tab:optimizer extension`) | `gamsStep`, `sgdStep`, `rmsPropStep`, `adaGradStep`, `adaDeltaStep`, `gamsStep_{sgd,rmsProp,adaGrad,adaDelta,adamAutonomous}` |
| Section IV & Table II (`tab:optimizer extension hyperparameter bounding`) | `isLocallyExpStablePt_{sgdStep,rmsPropStep,adaDeltaStep}`, `not_isLocallyAttractivePt_adaGradStep_zero`, `fderiv_adaDeltaStep_zero_zero_eq_of_ne_zero` |
| Section V.A–C objectives & Zeiler `α = 1` dichotomy | `quadTenObj_converges_witness`, `satisfiesAdamBound_quadTenObj_iff`, `quarticObj_converges_exp1_witness`, `twoDimExpObj_joint_nonvacuity`, `adaDelta_zeiler_converges_of_c_lt_two`, `adaDelta_zeiler_unstable_of_c_gt_two` |
| Theorem B.1 (`th:ConvergencePerturbation`) | `convergence_with_perturbation`, `convergence_with_perturbation_stein` |
| Theorem B.2 (`th:Silvester-Theorem`) | `silvester_block_det`, `silvester_block_det_real` |
| Lemma B.3 (`lemmaGradientToF`) | `posDef_hessian_isInvertible`, `gradient_lower_bound_near_nondegenerate`, `gradient_lower_bound_near_nondegenerate_of_posDef` |
| Theorem B.4 (`th:Bof_27xstar`) | `converse_lyapunov_of_exp_stable`, `eq14_literal_false_of_nonzero_eq`, `eq14_concrete_counterexample` |
| Theorem B.5 (`th:ExponentialConvergenceUnderDisturbances`) | `global_exp_stability_under_disturbances`, `local_exp_stability_under_disturbances`, `local_exp_stability_under_littleO_disturbance`, `local_nonauto_exp_stability_under_littleO_and_decay` |

## Formalization Notes

All entries below document mathematical and typographical discrepancies observed in the compiled LaTeX source `Local_Convergence_of_Adaptive_Gradient_Descent_Optimizers.tex` (`arXiv:2102.09804v1`), together with their formal counterexamples and repairs in `Papers.arxiv_2102_09804`.

1. **Positivity of `ε` in Algorithm 1, Eq. (1), Theorems III.2–III.3, and Corollary III.4 (`alg:ADAM`, L245; `eq:Our_Inequality`, L291; `th:Eigenvalues`, L527; `th:Spectral-radius-Jacobian`, L541; `cor:Convergence`, L548)**:
   Algorithm 1 specifies `\epsilon \in \R`, permitting negative values `ε < 0`. Because `√(v' + ε^2)` evaluates to `|ε| = -ε > 0` at `v' = 0` whereas Eq. (1) writes `(α / ε) μ_i (1 - β₁) < 2 β₁ + 2` without absolute value, choosing `ε < 0` makes the left-hand side negative (so Eq. (1) holds automatically for all `α > 0` and `β₁ ∈ [0, 1)`) while the actual Jacobian `J_{\bar{T}}(0, 0, w_*)` depends on `|ε|` and can have eigenvalues outside the open unit disk.
   - **Formal counterexample**: [`Papers.arxiv_2102_09804.adam_neg_eps_counterexample`](Papers/arxiv_2102_09804/AdamJacobian.lean) proves under standard Lean axioms that on `f(w) = (w 0)^2 / 2` with `α = 1`, `ε = -1/10 < 0`, `β₁ = 1/2`, `β₂ = 1/2`, every literal hypothesis of Algorithm 1 and Theorem III.3 is satisfied yet `fderiv ℝ (adamAutonomous α ε β₁ β₂ f) (threeBlock 0 0 0)` has an eigenvalue `< -1` and is neither `IsDiscreteAttracting` nor `IsDiscreteAttractingPt`.
   - **Repair**: The stability theorems (`isDiscreteAttractingPt_adamAutonomous`, `spectralRadius_adamEqJacobian_lt_one`, and Corollaries III.4–III.6) assume `0 < ε`, while the `C¹` derivative and spectrum formulas hold for all `ε ≠ 0` with `|ε|` (`hasFDerivAt_adamAutonomous_zero_zero`, `complexifiedSpectrum_adamAutonomous_zero_zero`).

2. **Uncentered norm in Equation (14) and proof typos in Theorem B.4 (`th:Bof_27xstar`, L1736–1812; `eq:exponential_stability_xstar`, L1745)**:
   Equation (14) prints `‖x(t, x_0)‖ ≤ k ‖x_0 - x_*‖ e^{-λ t}`, omitting `- x_*` on the left-hand side. Whenever `x_* ≠ 0`, setting `x_0 = x_*` and `t = 0` yields `‖x_*‖ ≤ 0`, contradicting `x_* ≠ 0`. In the same proof, L1789 omits the exponent `2` on `‖x_0 - x_*‖` and L1810 prints lowercase `n` instead of `N` in `e^{-2 λ n}`.
   - **Formal counterexamples**: [`Papers.arxiv_2102_09804.eq14_literal_false_of_nonzero_eq`](Papers/arxiv_2102_09804/AppendixPillars.lean) refutes the literal inequality for any nonzero equilibrium `x_* ≠ 0`, and [`Papers.arxiv_2102_09804.eq14_concrete_counterexample`](Papers/arxiv_2102_09804/AppendixPillars.lean) gives an explicit affine contraction `f(x) = x / 2 + 1 / 2` around `x_* = 1` satisfying every hypothesis of Theorem B.4 and the centered exponential bound while failing Eq. (14).
   - **Repair**: [`Papers.arxiv_2102_09804.converse_lyapunov_of_exp_stable`](Papers/arxiv_2102_09804/AppendixPillars.lean) proves the full converse Lyapunov theorem using the centered hypothesis `‖f^[t] x_0 - x_*‖ ≤ k * ‖x_0 - x_*‖ * Real.exp (-λ * t)`.

3. **Coarse perturbation bound and dropped gradient term in Corollaries III.5–III.6 (`cor:ConvergenceAdamWithoutBias`, L886–916; `eq:OriginalAdam`, L935–950)**:
   In the proof of Corollary III.5, L912 bounds `(α / ε)(β₁ ‖m_t - m_*‖ + (1 - β₁) L ‖w_t - w_*‖)` above by `(α / ε) β₁ ‖m_t - m_*‖`, dropping the positive term `(1 - β₁) L ‖w_t - w_*‖`. More substantively, L915–916 pairs the coarse uniform bound `‖h(x_t)‖ ≤ (α / ε) ‖x_t - x_*‖` with the global perturbation theorem (`th:ExponentialConvergenceUnderDisturbances`), which requires `α / ε` to lie below the converse-Lyapunov threshold `δ₀` and claims global exponential stability of `x_*`.
   - **Repair**: The conclusions of Corollaries III.5 and III.6 hold locally without extra smallness on `α / ε` and without global convexity because `|1/(√v' + ε) - 1/√(v' + ε^2)| → 0` as `(v, w) → (0, w_*)`, making the disturbance strictly `o(‖x - x_*‖)` (`Papers.arxiv_2102_09804.origAdamDisturbance_littleO`). Combining this with `local_exp_stability_under_littleO_disturbance` and `local_nonauto_exp_stability_under_littleO_and_decay` proves both local stability theorems (`isLocallyExpStablePt_origAdamAutonomous`, `isNonautoLocallyExpStablePt_origAdamSystem`) as well as the strict-convexity forms (`_of_strictConvexOn`).

4. **Opposite sign and missing parentheses in `h(x_t)` (`eq:DisturbanceToAdam`, L881; L895)**:
   Equation `` (L881) displays `h(x_t) = α m_{t+1} (1 / (√v_{t+1} + ε) - 1 / √(v_{t+1} + ε^2))`, which has the opposite sign from `\tilde{x}_{t+1} = \bar{T}(x_t) + h(x_t)` (``, L873) because the weight step subtracts the scaled momentum. In L895, `(\sqrt{v+\epsilon^2}-\sqrt{v}+\epsilon)` also omits parentheses around `(\sqrt{v}+\epsilon)`.
   - **Repair**: [`Papers.arxiv_2102_09804.origAdamDisturbance`](Papers/arxiv_2102_09804/AdamSystems.lean) defines the residual using `(1 / √(v' + ε^2) - 1 / (√v' + ε))`, giving exact equality `origAdamAutonomous = adamAutonomous + origAdamDisturbance` (`origAdamAutonomous_eq_add_disturbance`).

5. **Missing `v_{t+1}` argument in Algorithm 2 (`alg:GAMS`, L967; `tab:optimizer extension`, L988–989)**:
   Line 4 of Algorithm 2 writes `m_{t+1} = φ(m_t, w_t)`, omitting the dependency on `v_{t+1}` that is explicitly used in the AdaDelta row of Table I (`φ(m_t, w_t) = β m_t + (1 - β) g(w_t)^2 (m_t + ε^2)/(v_{t+1} + ε^2)`).
   - **Repair**: [`Papers.arxiv_2102_09804.gamsStep`](Papers/arxiv_2102_09804/GamsDefs.lean) parameterizes `φ` as a function of `(m_t, w_t, v_{t+1})`, yielding exact specializations for all five rows of Table I (`gamsStep_sgd`, `gamsStep_rmsProp`, `gamsStep_adaGrad`, `gamsStep_adaDelta`, `gamsStep_adamAutonomous`).

6. **Reversed threshold inequality in Section V.A (L1184)**:
   For `f(w) = w^2 / 2 + 10`, `α = 0.01`, and `β₁ = 0.9`, Eq. (1) reads `(0.01 / ε) · 1 · (1 - 0.9) < 2 · 0.9 + 2`, i.e. `1 / 3800 < ε` (`ε > 2.63158 · 10^{-4}`), whereas L1184 prints the reversed sign `ε < 2.63158 · 10^{-4}`.
   - **Formal proof and witnesses**: [`Papers.arxiv_2102_09804.satisfiesAdamBound_quadTenObj_iff`](Papers/arxiv_2102_09804/NonVacuityWitnesses.lean) proves `SatisfiesAdamBound (1/100) ε (9/10) ... ↔ 1 / 3800 < ε`, accompanied by [`not_satisfiesAdamBound_quadTenObj_eps_1e_8`](Papers/arxiv_2102_09804/NonVacuityWitnesses.lean) (`ε = 10^{-8}`) and [`not_satisfiesAdamBound_quadTenObj_eps_near`](Papers/arxiv_2102_09804/NonVacuityWitnesses.lean) (`ε = 2.62936 · 10^{-4}`).

7. **Minor display and index typos in Jacobian and proof formulas (compiled `.tex`)**:
   - *Section III general Jacobian (L490)*: the second term in `∂w_{t+1}/∂w_t` omits the factor `(1 - β₂)` coming from `∂v_{t+1}/∂w_t` (included in `adamJacobianCLM` and `hasFDerivAt_adamAutonomous_of_pos`; it vanishes at `(0, 0, w_*)`).
   - *Proof of Corollary III.4 (L575)*: expands `(1 - β₂^{t+1}) - (1 - β₁^{t+1})^2` as `-β₂^{t+1} - 2 β₁^{t+1} + β₁^{2(t+1)}` instead of `-β₂^{t+1} + 2 β₁^{t+1} - β₁^{2(t+1)}` (`abs_one_sub_adamBiasFactor_le` uses the exact identity).
   - *Section IV RMSProp Jacobian (L1009, L1021)*: L1009 writes `β₂ I` instead of `β I` in block `(1, 1)` (correct in L1027), and L1021 repeats `g(w_t)` around `(v_{t+1} + ε^2)^{-3/2}` while omitting `(1 - β)` (`hasFDerivAt_rmsPropStep_zero` evaluates the equilibrium Jacobian directly).
   - *Section IV AdaGrad Jacobian (L1048)*: block `(2, 1)` omits the factor `α`, and block `(2, 2)` writes `ε` in the denominator for general `(v_t, w_t)` instead of `√(v_{t+1} + ε^2)` (`hasFDerivAt_adaGradStep_zero` verifies the exact equilibrium derivative at `(0, w_*)`).
   - *Proof of Theorem B.1 (`th:ConvergencePerturbation`, L1574)*: starts the pre-threshold finite product at `k = 1` instead of `k = 0` and omits clamping factors `< 1` to `1`; [`convergence_with_perturbation`](Papers/arxiv_2102_09804/AppendixPillars.lean) defines `C̃ = ∏_{k=0}^{N-1} max 1 (L + C β^k) ≥ 1`.

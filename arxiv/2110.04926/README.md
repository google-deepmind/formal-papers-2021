# Convergence of Random Reshuffling Under The Kurdyka–Łojasiewicz Inequality

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- **Theorem 3.6 (explicit uniformized KL parameters)**: The Lean statements (`rr_strong_convergence_kl`, `rr_strong_convergence_kl_eventually`, `ig_strong_convergence_kl`) make explicit the manuscript's standing convention that `ϱ ∈ Q_η` is the uniformized desingularizing function on the accumulation point set `accumPointSet`, threading `(δ, η_kl, ϱ, hUniKL)` directly into the step-size summability hypothesis.
- **Lemma 3.7 (step-size parameter domain)**: `polyStepSchedule_tail_rpow_summable_and_bounds` uses `θ ∈ Set.Ioc 0 1` (`0 < θ ≤ 1`) rather than `θ ∈ [0, 1)` in the TeX, avoiding the vacuous `θ = 0` case (where `γ ∈ (1, 1]` is empty) while also covering `θ = 1`.
- **Theorem 3.10, Theorem 3.11, and Corollary 4.2 (sharpened step-size threshold and `γ = 1` branch)**: The formalization (`rr_convergence_rate_polyStepSchedule`, `ig_convergence_rate_polyStepSchedule`, `rr_sto_convergence_rate`, `ppm_sto_convergence_rate`) generalizes the TeX by dropping the `γ < 1` restriction in the `θ < γ / (3γ - 1)` regime and sharpening the `γ = 1, θ = 1/2` step-size threshold from `8 c² / N < α` (`8 C² / N < α` in Theorem 3.11) to `2 c² / N < α` (`2 C² / N < α`).
- **Appendix C Lemma C.1 (omitted via `auxTail`)**: Appendix C's restatement of Bertsekas's supermartingale convergence lemma is omitted; `tendsto_obj_of_approx_descent` in `WeakConvergence.lean` establishes objective convergence directly by shifting the objective with the monotone tail `auxTail`.

## Source & Attribution

- **Title**: *Convergence of Random Reshuffling Under The Kurdyka-{\L}ojasiewicz Inequality*
- **Author(s)**: Xiao Li, Andre Milzarek, Junwen Qiu
- **Copyright**: Copyright © 2021 Xiao Li, Andre Milzarek, Junwen Qiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04926 (`arXiv:2110.04926v4`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory formalizes the compiled mathematical content of
`shuffling_kl_arXiv_v3.tex` (`arXiv:2110.04926v4`, through
`\end{document}`) in Lean 4, exported by
[`Papers.arxiv_2110_04926`](Papers/arxiv_2110_04926/).

- **Axioms**: Every theorem and lemma is proved **under standard Lean axioms** (`propext`,
  `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- **Carriers and algorithms**: Objective functions and iterates live on `EuclideanSpace ℝ (Fin n)`
  with componentwise `L`-smoothness (`SatisfiesAssumptionA1`), explicit `Equiv.Perm (Fin N)` epochs
  for Random Reshuffling (`RR`), Incremental Gradient (`IG`), and the Shuffled Proximal Point Method
  (`PPM`), and the infinite product probability space `(RRSampleSpace N, rrUniformMeasure N)` via
  `Measure.infinitePi` of uniform distributions on `Equiv.Perm (Fin N)`.
- **Analytical counterpart to Figure 1**: The two external `.eps` plot files referenced in
  Figure 1 are not distributed in the arXiv LaTeX source bundle and serve as graphical
  illustrations of the rate exponent function; all analytical continuity, monotonicity,
  antitonicity, and peak-value properties of `ratePsi` are proved in `StepSizeRate.lean`.
- **Non-vacuity witness**: `Stochastic.lean` constructs an explicit 2-dimensional, 2-component
  nonconvex finite-sum objective (`nonconvexWitnessComp`) and verifies that it simultaneously
  satisfies `(A.1)`, nonconvexity of both the full objective and components, unique criticality at
  `0` with Łojasiewicz exponent `1 / 2`, almost sure boundedness `(C.1)`, and almost sure KL
  `(C.2)` for both `rrIter` and `shuffledPPMIter`.

## Section-to-Module Mapping

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1 (`eq:problem`, `algo:gm-shuff`) | [`Defs.lean`](Papers/arxiv_2110_04926/Defs.lean) | `finiteSumObj`, `rrEpochInner`, `rrEpoch`, `rrIter`, `rrInner`, `igIter` |
| §2.1 (`Def:KL-property`, `eq:qrho`, `eq:Lojasiewicz function`) | [`Defs.lean`](Papers/arxiv_2110_04926/Defs.lean) | `DesingularizingClass`, `QuasiAdditiveClass`, `LojasiewiczClass`, `SatisfiesKLWithFunAt`, `SatisfiesKLAt`, `HasKLExponentWithConstAt`, `HasKLExponentAt`, `log_one_add_mem_quasiAdditiveClass_and_not_mem_lojasiewiczClass` |
| §2.2 (`Assumption:1`, `A1`, `Assumption:2`, `B1`–`B3`, `eq:limit point set`) | [`Defs.lean`](Papers/arxiv_2110_04926/Defs.lean) | `SatisfiesAssumptionA1`, `descent_comp`, `descent_finiteSumObj`, `norm_gradient_comp_sq_le`, `accumPointSet`, `critSet`, `SatisfiesAssumptionB1`–`SatisfiesAssumptionB3` |
| §3.1 (`lemma:descent`, `lemma:approx descent`, `Prop:convergence`) | [`WeakConvergence.lean`](Papers/arxiv_2110_04926/WeakConvergence.lean) | `rr_descent_recursion`, `rrConstG`, `rr_approx_descent`, `rr_norm_iter_sub_le`, `rr_weak_convergence`, `ig_weak_convergence` |
| §3.2 (`lemma:limit point set`, `lemma:uniform KL`, App. A `app:sec-unikl`) | [`LimitPointKL.lean`](Papers/arxiv_2110_04926/LimitPointKL.lean) | `accumPointSet_properties`, `rr_limit_point_set`, `exists_uniform_kl_quasiAdditive`, `exists_uniform_kl_lojasiewicz`, `rr_uniform_kl_quasiAdditive`, `rr_uniform_kl_lojasiewicz` |
| §3.2–3.3 (`thm:finite sum`, `eq:kl-step`, `cor:conv`) | [`StrongConvergence.lean`](Papers/arxiv_2110_04926/StrongConvergence.lean) | `rr_strong_convergence_of_uniform_kl`, `rr_strong_convergence_kl`, `ig_strong_convergence_kl`, `rr_convergence_polyStepSchedule`, `ig_convergence_polyStepSchedule` |
| §3.3–3.4 (`eq:step size`, `lemma:step size`, App. B `app:sec-pf-step`, `lemma:rate`, `fig:rate`) | [`StepSizeRate.lean`](Papers/arxiv_2110_04926/StepSizeRate.lean) | `polyStepSchedule`, `polyStepSchedule_tail_rpow_summable_and_bounds`, `rate_lemma_part_a`, `rate_lemma_part_b`, `ratePsi`, `gamma_bigO_of_kl_recursion`, `norm_sub_bigO_of_gamma_bigO` |
| §3.4 (`thm:convergence rate`) | [`StrongConvergence.lean`](Papers/arxiv_2110_04926/StrongConvergence.lean) | `rr_convergence_rate_polyStepSchedule`, `ig_convergence_rate_polyStepSchedule` |
| §3.5 (`sec:sto-sure`, `Assumption:3`, `C1`–`C2`, `thm:sto-rate`, `eq:psi`) | [`Stochastic.lean`](Papers/arxiv_2110_04926/Stochastic.lean) | `RRSampleSpace`, `rrUniformMeasure`, `rrUniformMeasure_coord_hasLaw`, `rrUniformMeasure_coord_iIndepFun`, `AlmostSureBounded`, `AlmostSureKL`, `stoRatePsi`, `stoRateEvent`, `rr_sure_weak_convergence`, `rr_sto_convergence_rate` |
| §4.1 (`sec:framework` `(A)`–`(C)`) | [`WeakConvergence.lean`](Papers/arxiv_2110_04926/WeakConvergence.lean), [`StrongConvergence.lean`](Papers/arxiv_2110_04926/StrongConvergence.lean) | `auxTail`, `tendsto_obj_of_approx_descent`, `tendsto_norm_gradient_zero_of_approx_descent`, `approx_descent_strong_convergence_of_uniform_kl`, `approx_descent_convergence_and_rate_polyStepSchedule` |
| §4.2 (`algo:proxpoint-shuff`, `eq:prox point update`, `eq:interpret PPM update`, `lemma:approx descent PPM`) | [`ProximalPoint.lean`](Papers/arxiv_2110_04926/ProximalPoint.lean) | `ppmObj`, `exists_isMinOn_ppmObj`, `eq_sub_smul_gradient_of_isMinOn_ppmObj`, `IsShuffledPPMTrajectory`, `shuffledPPMIter`, `incPPMIter`, `ppmConstG`, `ppm_descent_recursion`, `ppm_approx_descent`, `ppm_norm_iter_sub_le` |
| §4.2 (`coro:PPM`) & 2D witness | [`StrongConvergence.lean`](Papers/arxiv_2110_04926/StrongConvergence.lean), [`Stochastic.lean`](Papers/arxiv_2110_04926/Stochastic.lean) | `ppm_convergence_and_rate_polyStepSchedule`, `ppm_weak_convergence`, `ppm_sto_convergence_rate`, `ppm_sto_convergence_rate_canonical`, `nonconvexWitnessComp_rr_joint_witness`, `nonconvexWitnessComp_ppm_joint_witness` |

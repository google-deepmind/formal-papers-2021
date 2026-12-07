# Stochastic Optimization under Distributional Drift (`arXiv:2108.07356`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Joshua Cutler, Dmitriy Drusvyatskiy, and Zaid Harchaoui, *"Stochastic Optimization under Distributional Drift"*. All definitions, assumptions, algorithms, intermediate lemmas, propositions, corollaries, theorems, worked examples, and Section 7 problem formulations are formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2108_07356`.

## Source & Attribution

- **Title**: *Stochastic Optimization under Distributional Drift*
- **Author(s)**: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid Harchaoui
- **Copyright**: Copyright © 2021 Joshua Cutler, Dmitriy Drusvyatskiy, Zaid Harchaoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.07356 (`arXiv:2108.07356v4`); Journal of Machine Learning Research, 24(147):1-56, 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiom profile**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `sorry`, no custom axioms, and no megatheorem axioms.
- **Canonical carriers**: Real Hilbert spaces `H` (`NormedAddCommGroup`, `InnerProductSpace ℝ H`, `CompleteSpace H`), `StrongConvexOn Set.univ μ f` (`Mathlib.Analysis.Convex.Strong`), `TauCeti.HasLipschitzGrad` (`PaperLib.Optimization.FirstOrder.Smoothness`), extended-real regularizers `TauCeti.IsProper` and proximal operators `TauCeti.proximalMap` (`TauCeti.Analysis.Convex.EffectiveDomain`, `PaperLib.Analysis.Variational.MoreauDecomposition`), `MeasureTheory.IsMartingaleDifference` (`PaperLib.Probability.StochasticApproximation.MartingaleDifference`), conditional sub-Weibull tails `ProbabilityTheory.HasCondSubWeibullTail` (`PaperLib.Probability.Concentration.SubWeibullBernstein`), and Wasserstein-1 performative sensitivity (`PaperLib.Optimization.Performative.Sensitivity`).
- **Numerical illustrations (Section 7)**: Figures 1–7 (`fig:fig1`–`fig:fig7`) in Section 7 of the paper are empirical Monte-Carlo simulation plots and are out of scope as synthetic data visualizations; all underlying mathematical problem formulations, smoothness/strong-convexity constants, drift estimates, and sample-gradient variance bounds from Section 7.1–7.3 are formalized in [`Examples.lean`](Papers/arxiv_2108_07356/Examples.lean) and [`ConcreteModels.lean`](Papers/arxiv_2108_07356/ConcreteModels.lean).
- **Non-vacuity**: [`ConcreteModels.lean`](Papers/arxiv_2108_07356/ConcreteModels.lean) constructs an explicit non-degenerate stochastic decision-dependent system on `EuclideanSpace ℝ (Fin 2)` (with `0 < γ < μ / 2`, unit Rademacher gradient noise `‖z_t‖ = 1`, positive equilibrium drift `‖xBar_t - xBar_{t+1}‖ = 1 / 100`, initial squared error `1`, and initial gap `2`), and [`HighProbSpecializations.lean`](Papers/arxiv_2108_07356/HighProbSpecializations.lean) (`joint_model_instantiates_all_main_theorems`) simultaneously instantiates all eight main tracking theorems on this concrete model.

## Module Map

- [`../arxiv_2108_07356.lean`](Papers/arxiv_2108_07356/): Root umbrella re-exporting all 17 leaf modules.
- [`Defs.lean`](Papers/arxiv_2108_07356/Defs.lean): Standing regularity (`VariationalAnalysis.InGamma0`, `isProper_of_inGamma0`, `IsSmoothStronglyConvex`), composite minimizers (`compMinimizer`, `compMinVal`), Lemma 1 (`lem:grad_vs_dist`), Assumption 6 and Lemma 12 (`eqMap`, `eqPoint`, `lem:eqpoint`), Lemma 13 (`gradDrift`, `lem:funcgap`), Algorithms 1–4 (`IsPSGRun`, `IsAvgPSGRun`), Assumptions 1–5 and 7–11 (`IsStochasticFramework`, second-moment and conditional sub-Gaussian assumptions), and one-step descent Lemmas 2, 14, 23, 24.
- [`Averaging.lean`](Papers/arxiv_2108_07356/Averaging.lean): Appendix A iterate averaging weights, convex-combination identity, and averaging inequality (Lemma 42 / `lem:avg`).
- [`DistanceTracking.lean`](Papers/arxiv_2108_07356/DistanceTracking.lean): Pointwise equilibrium distance recursion (Lemma 25 / `lem:distrecur`, Proposition 26 / `distbound`), constant-step expected distance tracking (Corollary 27 / `cor1`, Theorem 15 / `thm:exp_dist_dec`), asymptotic error optimization (`asympDistError`, `optStepSizeDist`), and low/high drift-to-noise dichotomy.
- [`DistanceEpochSchedule.lean`](Papers/arxiv_2108_07356/DistanceEpochSchedule.lean): Geometrically decaying step-size epoch schedule and expected distance time-to-track bound (Theorem 28 / `thm:time_to_track`).
- [`ValueTracking.lean`](Papers/arxiv_2108_07356/ValueTracking.lean): Equilibrium value one-step improvement (Lemma 32 / `lem:avgrecdec`), averaged progress (Proposition 33 / `gapbound`), expected function-gap bounds (Corollary 34 / `cor2`, Theorem 19 / `thm:exp_gap_dec`), and asymptotic value error dichotomy (`asympGapError`, `optStepSizeGap`).
- [`ValueEpochSchedule.lean`](Papers/arxiv_2108_07356/ValueEpochSchedule.lean): Restarted step-decay schedule and expected function-gap time-to-track guarantee (Theorem 35 / `thm:time_to_track_gap_exp`, Appendix B.2).
- [`NormSubgaussianCond.lean`](Papers/arxiv_2108_07356/NormSubgaussianCond.lean): Conditional norm-sub-Gaussian calculus, conditional Jin et al. (2019) Lemma 3 with explicit constant `c = 6`, assumption implications (Assumptions 3, 5, 9, 11 to 2, 4, 8, 10), and Remark 5 (`rem:subg`).
- [`Freedman.lean`](Papers/arxiv_2108_07356/Freedman.lean): Generalized Freedman inequality tail consequence (Theorem 37 / `thmfreed`).
- [`HighProbDist.lean`](Papers/arxiv_2108_07356/HighProbDist.lean): Recursive MGF control (Proposition 29 / `proprec`), precise constant-step high-probability distance tracking (Theorem 30 / `HPtrack1`), and consolidated single-constant form (Theorem 17 / `HPtrackdec`).
- [`HighProbDistSchedule.lean`](Papers/arxiv_2108_07356/HighProbDistSchedule.lean): High-probability step-decay distance tracking schedule and horizon bounds (Theorem 31 / `thm:time_to_track2`, Appendix B.1, Theorem 18 / `thm:dist_schedul2_dec`).
- [`SelfRegulation.lean`](Papers/arxiv_2108_07356/SelfRegulation.lean): Self-regulation inequality (Proposition 36 / `prop:avgrec2`, Appendix B.3), sub-exponential weighted sum tails, random-scale Freedman bridge, and noise martingale tail bound (Proposition 38 / `prop:tailbd1`).
- [`HighProbGap.lean`](Papers/arxiv_2108_07356/HighProbGap.lean): Precise and simplified constant-step high-probability function-gap tracking (Theorem 39 / `thm:hpbound2precise`, Remark 40 / `rem:simp2`, Theorem 21 / `thm:hpbound2dec`).
- [`HighProbGapSchedule.lean`](Papers/arxiv_2108_07356/HighProbGapSchedule.lean): Double-logarithmic high-probability restarted step-decay schedule and horizon guarantees (Theorem 41 / `thm:time_to_track_gap_hp2`, Appendix B.4, Theorem 22 / `thm:gap_schedulhp2dec`).
- [`ExpectationSpecializations.lean`](Papers/arxiv_2108_07356/ExpectationSpecializations.lean): Unconditional-regime expected schedules (Theorem 16 / `thm:dist_schedul_dist`, Theorem 20 / `thm:gap_schedul_dec`) and decision-independent (`γ = 0`) expectation specializations (Theorems 3, 4, 8, 9; Assumption 4).
- [`Examples.lean`](Papers/arxiv_2108_07356/Examples.lean): Worked Examples 1–4 (`ex:1`, `ex:2`, `ex:perfpred`, and `γ ≥ μ` regime-optimality counterexamples) plus least-squares and convex-indicator primitives.
- [`ConcreteModels.lean`](Papers/arxiv_2108_07356/ConcreteModels.lean): Section 7 problem setups (`sec:exp`: online least squares, `ℓ₁`-ball sparse least squares, and `ℓ₂²`-regularized logistic regression) and the non-degenerate 2D joint non-vacuity witness (`exists_nondegenerate_joint_model`, `exists_nondegenerate_joint_model_schedules`).
- [`HighProbSpecializations.lean`](Papers/arxiv_2108_07356/HighProbSpecializations.lean): Decision-independent (`γ = 0`) Assumption 5 implications and high-probability specializations (Theorems 6, 7, 10, 11) plus end-to-end joint instantiation (`joint_model_instantiates_all_main_theorems`).

## Formalization Notes

- **Explicit dimension guard in Example 4**: `quadDecObj_no_equilibrium_supercritical` includes the explicit hypothesis `0 < d`, which is mathematically necessary because `0` is an equilibrium point in the degenerate `d = 0` space.
- **Supremum boundedness guards**: `gradDrift` and `staticGradDrift` are paired with `IsGradDriftBdd` and `IsStaticGradDriftBdd` so that the real-valued `iSup` is only applied to bounded-above gradient-difference sets.
- **Generalized Freedman (`freedman_consequence`, Theorem 37)**: omits redundant centering and `δ ∈ [0, 1]` assumptions (unused by the exponential supermartingale proof) while explicitly guarding `MeasureTheory.condExp` with integrability `hMGF_int`.

**Paper**: Joshua Cutler, Dmitriy Drusvyatskiy, and Zaid Harchaoui, *"Stochastic Optimization under Distributional Drift"*, `arXiv:2108.07356` (*Journal of Machine Learning Research*, 24(147):1–56, 2023).

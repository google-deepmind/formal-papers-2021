# Perturbed M-Estimation: A Further Investigation of Robust Statistics for Differential Privacy

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, corollaries, algorithm
properties, and proofs from Aleksandra Slavkovic and Roberto Molinari, *Perturbed M-Estimation:
A Further Investigation of Robust Statistics for Differential Privacy* (`arXiv:2108.08266v1`).

## Formalization Notes

Source paper: Aleksandra Slavkovic and Roberto Molinari, *Perturbed M-Estimation: A Further
Investigation of Robust Statistics for Differential Privacy*, `arXiv:2108.08266v1`
(`main.tex`).

### 1. Small-`k_n` Consistency for Symmetric Score Distributions (Corollary 1 & Appendix A.2)

- **Compiled Location**: Section 3.1, Corollary 1 (lines 324–328) and Appendix A.2
  (lines 699–713) of `main.tex` (`arXiv:2108.08266v1`).
- **Statement in Source**: Corollary 1 claims that if `x_n ∈ ℝ⁺` is a deterministic sequence
  with `x_n → 0` and `√n x_n → ∞`, and `s(θ; d_i)` has a symmetric distribution function, then
  for any `k_n ≥ x_n`, the RobHyt M-estimator `θ̂` minimizing `(1/n) ∑_{i=1}^n ρ_{k_n}(s(θ; d_i))`
  converges in probability to the population `L_2` minimizer `θ₀` (Assumption (A2)).
- **Mathematical Issue**: In Appendix A.2 (line 704), the proof invokes the third-order
  remainder bound from Appendix A.1 (line 691) with the signed average
  `(1/n) ∑_{i=1}^n s_i(θ)^3 = O_p(n^{-1/2})` in place of the absolute third moment
  `(1/n) ∑_{i=1}^n |s_i(θ)|^3` required by the remainder bound `|R_{ρ_k}| ≤ |s_i(θ)|^3 / k`, and
  therefore concludes that `|Q_n(s(θ)) - Q_0(s(θ))| = O_p(max(1, 1/k_n) n^{-1/2}) → 0` whenever
  `√n k_n → ∞`. However, as `k_n → 0⁺`, the rescaled loss `ρ_{k_n}(z) / k_n` satisfies
  `k_n |z| - (k_n^2 / 2) log 2 ≤ ρ_{k_n}(z) ≤ k_n |z|` (`robhytLoss_le_linear`,
  `linear_sub_log_le_robhytLoss`), so `(1 / k_n) Q_n(s(θ))` converges uniformly to the
  population `L_1` risk `E[|s(θ; d)|]` rather than the population `L_2` risk `E[s(θ; d)^2]`.
  Distributional symmetry of `s(θ; d_i)` around `0` does not force `E[|s(θ; d)|]` and
  `E[s(θ; d)^2]` to share the same minimizer.
- **Formal Counterexample**: `Papers.arxiv_2108_08266.corol_sym_counterexample` in
  `Papers/arxiv_2108_08266/SymmetricLocation.lean` constructs the compact domain `CEParam = [0, 1]`,
  observations `d_i = (u_i, sgn_i) ∈ Bool × Bool` with `P(u_i = true) = 1/4` and independent
  fair signs `P(sgn_i = true) = 1/2` (`ceDataMeasure`), and bounded score
  `ceScore θ (u, sgn) = ±((1 - θ) if u else θ)`. For every `θ ∈ [0, 1]`, `ceScore θ d_i` is
  symmetrically distributed around `0` (`ceScore_neg_distrib`), `|ceScore θ d_i| ≤ 1`, and
  `E[ceScore θ d_i^2] = (θ - 1/4)^2 + 3/16` has unique minimizer `θ₀ = 1/4` (`ceTheta0`). Yet for
  `k_n = (n + 1)^{-1/4}` (`ceRateSeq`, which satisfies `k_n → 0` and `√(n + 1) k_n → ∞`), the
  population `L_1` risk `E[|ceScore θ d_i|] = (3/4) θ + (1/4)(1 - θ) = 1/4 + θ / 2` is minimized
  at `θ = 0`, and every RobHyt M-estimator `θ̂_n` satisfies
  `P(|θ̂_n - 1/4| ≥ 1/8) → 1` as `n → ∞`.
- **Adjusted formulations**:
  1. `Papers.arxiv_2108_08266.corol_sym_repaired_of_tendsto_zero_l1_identifiable` proves that
     for any positive sequence `k_n → 0⁺`, `θ̂_n →^P θ₀` whenever `θ₀` uniquely minimizes the
     population `L_1` score risk `populationL1Risk μ s` on a compact metric space `Θ`.
  2. `Papers.arxiv_2108_08266.tendsto_robhytEstimator_symmetricLocation_of_tendsto_zero`
     proves that for symmetric location models `Y_i = θ₀ + ε_i` with `s(θ; y) = y - θ` and
     symmetric noise `ε_i ~ ν` assigning positive probability to every interval `(-r, r)`
     (`r > 0`), `θ₀` uniquely minimizes both `E[|Y - θ|]` and `E[(Y - θ)^2]`, so `θ̂_n →^P θ₀`
     for every positive sequence `k_n → 0⁺` (instantiated for Gaussian noise in
     `gaussianLocation_consistency_witness`).

### 2. Additional Regularity Hypotheses for Proposition 1 (Section 3.1 & Appendix A.1)

- **Compiled Location**: Section 3.1, Proposition 1 (lines 316–320) and Appendix A.1
  (lines 649–697) of `main.tex` (`arXiv:2108.08266v1`).
- **Note**: Direct Newey–McFadden consistency under Assumptions (A1)–(A4) is formalized in
  `Papers.arxiv_2108_08266.tendsto_robhytEstimator_of_assumptions`. In Proposition 1, deriving
  uniform convergence in probability (Assumption (A4)) from Assumptions (A1)–(A3) together with
  `s(θ; d_i) = O_p(1)` requires standard sampling, moment, and equicontinuity conditions in order
  to apply a uniform law of large numbers to the empirical `L_2` risk and to control the cubic
  Taylor remainder uniformly over `Θ`. In `Papers/arxiv_2108_08266/Consistency.lean`, we formalize
  both the modular statement `Papers.arxiv_2108_08266.prop_consistency_of_uniformL2_and_cubicBound`
  and the self-contained theorem `Papers.arxiv_2108_08266.prop_consistency_of_iid`, which makes
  sufficient conditions explicit: i.i.d. observations, an integrable 4th-moment envelope, and an
  `L_2`-Lipschitz score function on a compact metric space `Θ`.

### 3. Minor Derivative Prefactor and Factorial Typos in Appendix A.1 (Conclusions Valid)

- **Compiled Location**: Appendix A.1 (lines 675–689) of `main.tex` (`arXiv:2108.08266v1`).
- **Note**: Line 687 writes `(∂³/∂s³) ρ_k(s) = (6/k) tanh(2s/k) sech(2s/k)` instead of the exact
  third derivative `-(8/k) tanh(2s/k) sech²(2s/k)` (`deriv_robhytSecondDeriv` in
  `Papers/arxiv_2108_08266/RobHytCalculus.lean`), and lines 675–679 omit the `1 / 2!` factorial
  in the second-order Taylor term of `ρ_k(s)` and `s²`. Neither slip affects the final bounds in
  lines 688–691: since `|t|(1 - t²) ≤ 3/4` for `|t| ≤ 1`, `|ρ_k'''(z)| ≤ (8/k)(3/4) = 6/k`
  (`abs_robhytThirdDeriv_le_six`), and `0 ≤ z² - ρ_k(z) ≤ |z|³ / k` holds verbatim
  (`sq_sub_robhytLoss_nonneg`, `sq_sub_robhytLoss_le_cube`).

### 4. Convexity Hypothesis for Logistic Regression in Algorithm 1 (Section 4.2 & Remark 3)

- **Compiled Location**: Section 4, Remark 3 (lines 404–406) and Section 4.2 (lines 537–560) of
  `main.tex` (`arXiv:2108.08266v1`).
- **Note**: In `Papers/arxiv_2108_08266/ObjectivePerturbation.lean`, the gradient and Hessian
  operator-norm sensitivity bounds for the logistic RobHyt loss
  (`norm_fderiv_robhytLoss_logisticScore_le` and `norm_fderiv_fderiv_robhytLoss_logisticScore_le`)
  hold unconditionally for bounded covariates `‖x‖ ≤ R`. However, because `logisticScore` is
  nonlinear in the regression parameter `β`, the composite loss `β ↦ ρ_k(y - η(x^T β))` is not
  globally convex on `ℝ^p` even for binary responses `y ∈ {0, 1}`. Accordingly,
  `Papers.arxiv_2108_08266.logisticRegressionPerturbedSetup` restricts responses to binary values
  `y ∈ {0, 1}` (`{d : EuclideanSpace ℝ (Fin p) × ℝ // ‖d.1‖ ≤ R ∧ (d.2 = 0 ∨ d.2 = 1)}`) as in
  Section 4.2 (lines 545–549) and makes component-loss convexity on `Θ_set` explicit via `hconv`,
  consistent with the optimization-convergence caveat noted in Remark 3. Local convexity is proved
  unconditionally on `closedBall 0 (logisticRegressionConvexRadius R k)` in
  `convexOn_robhytLoss_logisticScore_closedBall`, yielding the non-singleton instantiation
  `logisticRegressionClosedBallSetup` and non-vacuity witness
  `logisticRegressionClosedBallSetup_nonvacuous`.

## Source & Attribution

- **Title**: *Perturbed M-Estimation: A Further Investigation of Robust Statistics for Differential Privacy*
- **Author(s)**: Aleksandra Slavkovic, Roberto Molinari
- **Copyright**: Copyright © 2021 Aleksandra Slavkovic, Roberto Molinari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.08266 (`arXiv:2108.08266v1`); arXiv cs.CR (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, analytic bounds, asymptotic consistency theorems, sensitivity
derivations, strong-convexity and unique-existence guarantees for Algorithm 1, and regression
instantiations in Sections 2–4 and Appendix A of `arXiv:2108.08266v1` are formalized inside
`namespace Papers.arxiv_2108_08266` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`).

- **Theory & Regression Models**: Every formal definition, remark, proposition, corollary, and
  algorithmic optimization property in Sections 2–4 and Appendix A is proved directly on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Measure`, `PMF`, `ConvexOn`, `StrongConvexOn`,
  `EuclideanSpace ℝ (Fin p)`, `gaussianReal`, `IsApproxMaximizer`, `IsWellSeparatedMaximizer`,
  `multipleOlsEstimate`).
- **Empirical / Simulation Plots**: Figures 1 and 2 in Section 4 (Figure 1 on the Attitude
  and San Francisco housing datasets, and Figure 2 on simulated logistic regression data)
  display numerical plots rather than mathematical theorem claims; the underlying linear and
  logistic score functions, derivative sensitivity bounds, and `PerturbedMEstimationSetup`
  constructions are formalized in `Papers/arxiv_2108_08266/ObjectivePerturbation.lean`.
- **Formalization notes**: Corollary 1 (Section 3.1 and Appendix A.2) is false as literally
  stated when `k_n → 0`; `Papers/arxiv_2108_08266/SymmetricLocation.lean` formalizes both a
  concrete counterexample (`corol_sym_counterexample`) and sharp repaired consistency theorems
  (`corol_sym_repaired_of_tendsto_zero_l1_identifiable` and
  `tendsto_robhytEstimator_symmetricLocation_of_tendsto_zero`). See
  `## Formalization Notes` for full details on Corollary 1, Proposition 1, Appendix A.1, and
  Section 4.2.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2108_08266/Defs.lean) | Sections 2, 3.1, 3.2; Definitions 1–2; Algorithm 1 | `AreNeighboringDatabases`, `IsApproxDiffPrivate`, `IsPureDiffPrivate`, `globalSensitivity`, `localSensitivity`, `contaminationModel`, `HasInfluenceFunction`, `grossErrorSensitivity`, `robhytLoss`, `robhytPsi`, `robhytSecondDeriv`, `robhytThirdDeriv`, `IsRobhytEstimator`, `perturbedRobhytObjective`, `IsPerturbedMEstimator`, `PerturbedMEstimationSetup` |
| [`RobHytCalculus.lean`](Papers/arxiv_2108_08266/RobHytCalculus.lean) | Section 3.1 (Definition 1, Remark 1) & Appendix A.1 | `hasDerivAt_robhytLoss`, `hasDerivAt_robhytPsi`, `hasDerivAt_robhytSecondDeriv`, `contDiff_robhytLoss`, `abs_robhytPsi_lt`, `robhytSecondDeriv_pos`, `robhytSecondDeriv_le_two`, `abs_robhytThirdDeriv_le_six`, `strictConvexOn_robhytLoss`, `sq_sub_robhytLoss_nonneg`, `sq_sub_robhytLoss_le_cube`, `robhytLoss_le_linear`, `linear_sub_log_le_robhytLoss`, `tendsto_robhytLoss_atTop`, `tendsto_robhytLoss_div_nhdsGT_zero` |
| [`Consistency.lean`](Papers/arxiv_2108_08266/Consistency.lean) | Section 3.1 (Assumptions A1–A4, Proposition 1) & Appendix A.1 | `populationL2Risk`, `populationRobhytRisk`, `populationL1Risk`, `HasUniformCriterionConvergence`, `HasUniformRiskConvergence`, `isWellSeparatedMaximizer_neg_populationL2Risk`, `tendsto_robhytEstimator_of_assumptions`, `abs_robhytEmpiricalRisk_sub_l2EmpiricalRisk_le`, `prop_consistency_of_uniformL2_and_cubicBound`, `prop_consistency_of_iid` |
| [`SymmetricLocation.lean`](Papers/arxiv_2108_08266/SymmetricLocation.lean) | Section 3.1 (Corollary 1) & Appendix A.2 | `ceScore`, `ceDataMeasure`, `ceRateSeq`, `corol_sym_counterexample`, `l1EmpiricalRisk`, `abs_robhytEmpiricalRisk_div_sub_l1EmpiricalRisk_le`, `corol_sym_repaired_of_tendsto_zero_l1_identifiable`, `tendsto_robhytEstimator_symmetricLocation_of_tendsto_zero`, `populationRobhytRisk_symmetricLocation_lt`, `tendsto_robhytEstimator_symmetricLocation_of_atTop`, `gaussianLocation_consistency_witness` |
| [`ObjectivePerturbation.lean`](Papers/arxiv_2108_08266/ObjectivePerturbation.lean) | Sections 2, 3.2 (Algorithm 1), & 4 | `isPureDiffPrivate_const`, `localSensitivity_le_globalSensitivity`, `globalSensitivity_empiricalMean_le`, `globalSensitivity_empiricalMean_robhytPsi_le`, `scalarMEstimatorIF`, `grossErrorSensitivity_scalarMEstimatorIF_robhyt_le`, `norm_fderiv_robhytLoss_comp_le`, `norm_fderiv_fderiv_robhytLoss_comp_le`, `strongConvexOn_perturbedRobhytObjective`, `PerturbedMEstimationSetup.existsUnique_isPerturbedMEstimator`, `linearRegressionPerturbedSetup`, `isL2Estimator_linearScore_iff_eq_multipleOlsEstimate`, `convexOn_robhytLoss_logisticScore_closedBall`, `logisticRegressionPerturbedSetup`, `logisticRegressionClosedBallSetup`, `logisticRegressionClosedBallSetup_nonvacuous` |

# Formalization of `arXiv:2102.09128v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified in `stochastic_submit.tex` (`arXiv:2102.09128v1`, Jin Cheng, Jiantang Zhang, Min Zhong, *"Extract the information from the big data with randomly distributed noise"*), together with the corresponding compiling counterexamples and amended theorems in `Papers/arxiv-2102.09128/`.

1. **Fine-mesh constant `h` in place of coarse-mesh `h_M` in Lemma 3.3 (lines 368–373)**
   - **Source statement**: Lemma 3.3 states that the `L^2(0, 1)` orthogonal projection `Q_{h_M}` onto step functions over the coarse partition `Δ` of mesh size `h_M = 1 / M` satisfies `‖g - Q_{h_M} g‖_{L^2(0, 1)} ≤ h ‖g'‖_{L^2(0, 1)}`, where `h = 1 / L = 1 / (M N)` is the fine sampling mesh.
   - **Note**: Because `Q_{h_M}` projects onto piecewise constants on intervals of length `h_M = 1 / M` independently of the subgroup size `N`, the sharp Poincaré constant is `h_M = 1 / M`, not `h = 1 / (M N)`.
   - **Counterexample and formalization**: In [StepProjection.lean](Papers/arxiv_2102_09128/StepProjection.lean), `counterexample_stepProj_fineMesh_id` and `exists_counterexample_stepProj_fineMesh` construct `g(x) = x` in `H^2(0, 1)` at `k = 2, M = 3, N = 4` (satisfying `1 < k < M < N`), where `‖g - Q_{h_3} g‖_{L^2(0, 1)} = 1 / √108 > 1 / 12 = h ‖g'‖_{L^2(0, 1)}`. The amended estimate `‖g - Q_{h_M} g‖_{L^2(0, 1)} ≤ h_M ‖g'‖_{L^2(0, 1)}` is proved in `norm_sub_stepProjL_le_coarseMesh` and `norm_sub_stepProjL_wkp_le_coarseMesh`.

2. **Global uniform gradient bound `Q` across all of `H^k(0, 1)` in Lemma 3.4 (line 388)**
   - **Source statement**: Lemma 3.4 writes `‖f'‖_{L^2(0, 1)} ≤ Q` for *all* `f ∈ H^k(0, 1)`.
   - **Note**: The Sobolev space `H^k(0, 1)` is unbounded in the `H^1` seminorm, so no single finite constant `Q` bounds `‖f'‖_{L^2(0, 1)}` for every `f ∈ H^k(0, 1)`. In the proof (Eq. (3.12), lines 405–407), `Q` is applied exclusively to the target function `y`, i.e., `‖y'‖_{L^2(0, 1)} ≤ Q`.
   - **Counterexample and formalization**: `not_exists_uniform_firstDeriv_bound_wkp` in [ErrorEstimates.lean](Papers/arxiv_2102_09128/ErrorEstimates.lean) proves `¬ ∃ Q : ℝ, ∀ f : TauCeti.Wkp volume unitIntervalOpen 2 k, ‖weakDerivLpL 1 k hk f‖ ≤ Q` for every `1 ≤ k`. The amended hypotheses in [ErrorEstimates.lean](Papers/arxiv_2102_09128/ErrorEstimates.lean) and [Convergence.lean](Papers/arxiv_2102_09128/Convergence.lean) assume `‖y'‖_{L^2(0, 1)} ≤ Q` on the target function `y`.

3. **Fine-mesh constant `h` in place of coarse-mesh `h_M` in Lemma 3.4 (Eq. (3.11), line 386) and Theorem 3.8 (Eq. (3.20), line 540)**
   - **Source statement**: Both Eq. (3.11) in Lemma 3.4 and Eq. (3.20) in Theorem 3.8 bound `‖e‖_{L^2(0, 1)}` by `h ‖e'‖_{L^2(0, 1)} + √(...)` using the fine mesh `h = 1 / (M N)`.
   - **Note**: Inheriting the mesh typo from Lemma 3.3 (Eq. (3.11) is obtained from `‖e‖ ≤ ‖e - Q_{h_M} e‖ + ‖Q_{h_M} e‖`), the coefficient multiplying `‖e'‖_{L^2(0, 1)}` is the coarse mesh `h_M = 1 / M`, not `h = 1 / (M N)`.
   - **Counterexample and formalization**: `counterexample_literal_estimate2` in [ErrorEstimates.lean](Papers/arxiv_2102_09128/ErrorEstimates.lean) evaluates `k = 2, M = 3, N = 1000000, α = 10^{-12}`, and `y(x) = d/dx [x^2 (1 - x)^2 (3x - 1)(3x - 2)]` (`Q = 2000`) with zero observed data (`yTilde = 0`), showing that `‖e‖_{L^2(0, 1)}` strictly exceeds the right-hand side with `h = 1 / 3000000`. The amended estimates with `h_M = coarseMesh M` are proved in `norm_error_value_le_coarseMesh` ([ErrorEstimates.lean](Papers/arxiv_2102_09128/ErrorEstimates.lean)) and `norm_error_value_le_of_noise_le` ([Convergence.lean](Papers/arxiv_2102_09128/Convergence.lean)).

4. **Unproved bounded-error step in Theorem 3.8 (line 557) for `k ≥ 3`**
   - **Source statement**: In the proof of Theorem 3.8 (line 557), the paper substitutes `ε = ‖e‖_{L^2(0, 1)}^{2(k-1)/k}` into Lemma 3.7 with `ε₀ = 1`, assuming `‖e‖_{L^2(0, 1)}^{2(k-1)/k} ≤ ε₀ = 1` without justification.
   - **Note**: For `k = 2`, the Dirichlet endpoint conditions `e(0) = e(1) = 0` yield a uniform Poincaré/Rolle bound `‖e‖_{L^2(0, 1)} ≤ ‖e''‖_{L^2(0, 1)}`, so `‖e‖_{L^2(0, 1)}` is bounded independently of `σ^2 / N` and the convergence bound holds unconditionally for all `σ^2 > h_M^2 / N` (`norm_error_weakDeriv_le_k2_unconditional` in [Convergence.lean](Papers/arxiv_2102_09128/Convergence.lean)). When `k ≥ 3`, quadratic functions such as `x(1 - x)` lie in `ker(D^k) ∩ H_0^1(0, 1)`, so if `σ^2 / N` is allowed to grow without an upper bound, `‖e‖_{L^2(0, 1)}` can grow linearly in `σ` while the claimed bound `(σ^2 / N)^{(k - j)/(2k)}` grows only as `O(σ^{(k - j)/k})`.
   - **Counterexample and formalization**: `counterexample_k3_unbounded_noise` in [Convergence.lean](Papers/arxiv_2102_09128/Convergence.lean) exhibits `k = 3`, `M = 4`, `N = 4` (satisfying `1 < k < M, N`), `y = 0`, and noisy data `yTilde_i = σ M_i(x(1 - x))`, for which the quadratic function `σ x(1 - x)` has vanishing third derivative (hence zero Tikhonov penalty) and grows linearly in `σ` as `σ → ∞`, violating any `O((σ^2 / N)^{1/3})` bound without an upper bound on `σ^2 / N`. Under the bounded-noise-ratio regime `σ^2 / N ≤ S₀`, `norm_error_weakDeriv_le_of_noise_le` and `prob_error_weakDeriv_convergence` prove the full Theorem 3.8 rate for all `k > 1`.

5. **Misprinted mesh exponent and boundary scaling in Section 4, Eq. (4.5) (line 671)**
   - **Source statement**: Eq. (4.5) prints `A₁ a = h_M^2 P c + h_M^3 Q d + h_M^3 R e - (1 / h_M) v₁`.
   - **Note**: Eliminating `b` between the `C^0` interior-knot equation `a_{i+1} - a_i = h_M b_i + h_M^2 c_i + h_M^3 d_i + h_M^4 e_i` and the `C^1` interior-knot equation `b_{i+1} - b_i = 2 h_M c_i + 3 h_M^2 d_i + 4 h_M^3 e_i` (line 667) produces `A₁ a = h_M^2 P c + h_M^3 Q d + h_M^4 R e - v₁`, with exponent `4` (not `3`) on `h_M` multiplying `R e` and unit coefficient `-1` (not `-1 / h_M`) multiplying `v₁`.
   - **Counterexample and formalization**: `counterexample_literal_eq_a` in [Algorithm.lean](Papers/arxiv_2102_09128/Algorithm.lean) verifies both discrepancies at `M = 3`: on the constant target `y ≡ 1` (`e = 0`), the true interior values `a = (1, 1)^T` satisfy `A₁ a = -v₁` whereas `-(1 / h_M) v₁` yields `(3, 3)^T ≠ a`; and for `e = (1, 1, 1)^T` with `y₀ = y₁ = 0`, `A₁ a` matches `h_M^4 R e` and differs from `h_M^3 R e`. The corrected identity is proved in `algMatA1_mulVec_eq_repaired` ([Algorithm.lean](Papers/arxiv_2102_09128/Algorithm.lean)).

## Source & Attribution

- **Title**: *Extract the information from the big data with randomly distributed noise*
- **Author(s)**: Jin Cheng, Jiantang Zhang, Min Zhong
- **Copyright**: Copyright © 2021 Jin Cheng, Jiantang Zhang, Min Zhong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.09128v1 (`arXiv:2102.09128v1`, 2021-02-17); arXiv `math.NA`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2102_09128` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

- **Covered mathematical content**: Every compiled definition, lemma, proposition, theorem, and remark in `stochastic_submit.tex` (`arXiv:2102.09128v1`, Sections 2–5) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including:
  - Section 2.1: uniform fine and coarse grids (`L = M * N`), grouped sample averages, admissible Sobolev spaces `H^k(0, 1)` with Dirichlet endpoint constraints, cell-average operators, and the higher-order Tikhonov functional.
  - Section 2.2: elementary probability spaces and Borel random variables (Definitions 2.2–2.3), the Lindeberg–Lévy central limit theorem (Theorem 2.4), Markov's inequality and monotone composition bounds (Theorem 2.5), and Gamma and chi-squared distributions (Definition 2.6, Proposition 2.7).
  - Section 3: existence, uniqueness, and piecewise degree-`2k` polynomial spline characterization of the Tikhonov minimizer in both Taylor and monomial bases (Theorem 3.1, Remark 3.2), the coarse-grid step-projection Poincaré estimate (Lemma 3.3), discrete-versus-integral cell-mean estimates and a priori energy/value error bounds (Lemma 3.4), the Chernoff–Markov upper bound `\bar{z}_{M,p}` for normalized `\chi^2(M)` quantiles and Gaussian group-noise tail bounds (Lemma 3.5, Remark 3.6), one-dimensional Sobolev interpolation on `(0, 1)` (Lemma 3.7), and high-probability `L^2` convergence rates for derivatives `0 ≤ j ≤ k - 1` together with optimal `k = 2` group scaling (Theorem 3.8, Remark 3.9).
  - Section 4: quartic (`k = 2`) spline reduction to an `M × M` linear system, invertibility of `A₁` and the reduced system matrix, and exact equality between the reduced algorithm output and `tikhonovMinimizer`.
  - Section 5: joint non-vacuity of all standing hypotheses on both exact polynomial test functions (`benchmark1_joint_nonvacuity`, `benchmark2_joint_nonvacuity`). Empirical MATLAB simulations, timing tables, and plots in Section 5 are non-theorem numerical experiments outside the formal theorem scope.

## Module Map

- [Papers/arxiv-2102.09128.lean](Papers/arxiv_2102_09128/): Root export module re-exporting all 11 sub-modules.
- [Setup.lean](Papers/arxiv_2102_09128/Setup.lean): Uniform grids, `M × N` sample grouping, grouped averages, higher-order weak derivatives on `TauCeti.Wkp volume unitIntervalOpen 2 k`, continuous representatives `contRep1DL`, and `admissibleSet`.
- [StepProjection.lean](Papers/arxiv_2102_09128/StepProjection.lean): Cell-average operators, Tikhonov functional, orthogonal step-function projection `stepProjL` (Lemma 3.3), and counterexample to the literal fine-mesh constant.
- [Statistics.lean](Papers/arxiv_2102_09128/Statistics.lean): Definitions 2.2–2.3, Theorem 2.4 (CLT), Theorem 2.5 (Markov), Definition 2.6 & Proposition 2.7 (Gamma / `\chi^2`), Lemma 3.5 (`chiSqZBar`), and Remark 3.6 (`prob_groupNoiseSq_le_chiSqZBar`).
- [SplineSpace.lean](Papers/arxiv_2102_09128/SplineSpace.lean): Piecewise degree-`2k` polynomial splines on the coarse grid and their `C^{2k-1}` Sobolev lift `splineToWkp`.
- [ExistenceUniqueness.lean](Papers/arxiv_2102_09128/ExistenceUniqueness.lean): Quadratic excess identity, invertibility of the `(2k + 1) M` linear system, and Theorem 3.1 / Remark 3.2 (`existsUnique_tikhonovMinimizer`, `tikhonovMinimizer_eq_spline`).
- [SobolevInterpolation.lean](Papers/arxiv_2102_09128/SobolevInterpolation.lean): One-dimensional Sobolev interpolation on `(0, 1)` (Lemma 3.7), uniform coarse-grid cell-average polynomial bounds, and `k = 2` endpoint Poincaré/Rolle bounds.
- [ErrorEstimates.lean](Papers/arxiv_2102_09128/ErrorEstimates.lean): Discrete-versus-integral cell-mean estimates and deterministic a priori bounds (Lemma 3.4), plus counterexamples for uniform `H^k` gradient bounds and literal Eq. (3.11).
- [MonomialSpline.lean](Papers/arxiv_2102_09128/MonomialSpline.lean): Taylor-to-monomial linear equivalence and unique solvability of the monomial collocation system in Theorem 3.1.
- [AlgorithmMatrices.lean](Papers/arxiv_2102_09128/AlgorithmMatrices.lean): Quartic (`k = 2`) spline parameterization, canonical Section 4 banded matrices, and negative definiteness / invertibility of `A₁`.
- [Algorithm.lean](Papers/arxiv_2102_09128/Algorithm.lean): Section 4 elimination reduction (`splineSystemMap_k2_iff`), invertibility of `algReducedMatrix`, reconstruction equivalence `reconstructQuarticWkp_eq_tikhonovMinimizer`, and counterexample to literal Eq. (4.5).
- [Convergence.lean](Papers/arxiv_2102_09128/Convergence.lean): High-probability `L^2` convergence rates (Theorem 3.8), optimal `k = 2` group scaling (Remark 3.9), `k = 3` unbounded-noise sharpness, and Section 5 benchmark non-vacuity.

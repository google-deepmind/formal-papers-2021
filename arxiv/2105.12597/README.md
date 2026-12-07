# Distributed Zeroth-Order Stochastic Optimization in Time-varying Networks (`arXiv:2105.12597v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wenjie Li and Mohamad Assaad, *"Distributed Zeroth-Order Stochastic Optimization in Time-varying Networks"* (`arXiv:2105.12597v1`, 2021-05-26), inside namespace `Papers.arxiv_2105_12597`.

## Formalization Notes

The notes below record statement discrepancies identified during the Lean 4 formalization of Wenjie Li and Mohamad Assaad, *"Distributed Zeroth-Order Stochastic Optimization in Time-varying Networks"*, `arXiv:2105.12597v1` (2021-05-26), under standard Lean axioms. Each item corresponds to a compiled statement or proof step in `arxiv_siam.tex` and is accompanied by a compiling genuine-carrier witness in `Papers/arxiv_2105_12597/Counterexamples.lean`.

### 1. Positive Self-Loops in Assumption A1 (`arxiv_siam.tex`, Section II.B, lines 270–276; Lemma 3, lines 451–469; Appendix B, lines 861–868)

- **Source statement**: Assumption A1 stipulates that (i) each `A(t)` is doubly stochastic, (ii) every nonzero entry of `A(t)` is at least `a > 0` (with `A_{i,j}(t) ∈ (0, 1)` on edges, line 226), and (iii) the union graph over every `τ` consecutive slots is strongly connected. Appendix B (lines 861–868) invokes Proposition 1 of Nedić and Ozdaglar (*IEEE Trans. Autom. Control* 54(1), 2009, pp. 48–61) to conclude geometric mixing `|[Φ(t, s)]_{i,j} - 1/N| ≤ ρ η^{t-s}` and the consensus disagreement bounds of Lemma 3.
- **Note**: Proposition 1 (Assumption 2(a)) of Nedić and Ozdaglar (2009) additionally requires positive diagonal entries `A_{i,i}(t) > 0` (self-loops at every node). Without positive self-loops, periodic bipartite graphs satisfy A1(i)–(iii) with `τ = 1` while failing both geometric transition mixing and the constant-step consensus bound of Lemma 3.
- **Counterexample and formalization**: `Papers.arxiv_2105_12597.counterexample_assumptionA1_without_selfLoops` (`Papers/arxiv_2105_12597/Counterexamples.lean`) constructs the `N = 4` complete bipartite communication matrix on `{0, 1} ↔ {2, 3}` with entries `1/2 ∈ (0, 1)` across parts and `0` within parts, verifying double stochasticity, threshold `a = 1/2`, and slot-wise strong connectivity (`τ = 1`), while proving both `nedicRho 4 1 (1/2) * nedicEta 4 1 (1/2) ^ 60 < |[Φ(61, 1)]_{0,0} - 1/4|` and `disagreementBoundConst 4 1 (1/2) 1 1 1 < ‖θ_0(260) - θ̄(260)‖` along a `dzoscoBallIter` trajectory on `closedBall 0 300 ⊆ ℝ²`. Adding `∀ t i, 0 < A t i i` restores both Nedić–Ozdaglar mixing (`abs_timeVaryingTransition_sub_inv_le_nedic`) and Lemma 3 (`norm_dzoscoBoxIter_sub_nodeAvg_le_vanishing`, `norm_dzoscoBallIter_sub_nodeAvg_le_const`).

### 2. Eroded Feasible Set `K_t` for Box Perturbations (`arxiv_siam.tex`, Section III.B, line 398; Appendix B, line 829)

- **Source statement**: Section III.B (line 398) defines `K_t = {x ∈ ℝ^M : x + β_t V 1 ∈ K}` in order to ensure `θ_i(t) + β_t ν_{i,t} ∈ K` for perturbations `ν_{i,t} ∈ [-V, V]^M`, and Appendix B (line 829) uses `K_t ⊆ K_{t+1}` for vanishing `β_t`.
- **Note**: Shifting along the single all-ones ray `V 1` neither keeps `x + β_t ν` inside `K` for general `ν ∈ [-V, V]^M` (even when `x ∈ K`) nor satisfies `K_t ⊆ K_{t+1}` as `β_t` decreases (Compare with Section V, line 627, where the unit-sphere eroded set `K̃` quantifies universally over all unit directions).
- **Counterexample and formalization**: `Papers.arxiv_2105_12597.counterexample_singleRaySet_query_and_monotonicity` (`Papers/arxiv_2105_12597/Counterexamples.lean`) shows on `K = closedBall 0 2 ⊆ ℝ²` with `V = 1`, `β₁ = 1`, `β₂ = 1/2` that `x = (-3/2, 0) ∈ K` satisfies `x + β₁ V (1, 1) ∈ K` while `x + β₁ (-1, 0) ∉ K`, and `y = (-2, -2)` lies in `{z | z + β₁ V (1, 1) ∈ K}` but not `{z | z + β₂ V (1, 1) ∈ K}`. Defining `erodedSet K V β_t = {x ∈ K | ∀ ν ∈ [-V, V]^M, x + β_t • ν ∈ K}` (`Papers/arxiv_2105_12597/Defs.lean`) guarantees both query feasibility (`add_smul_mem_of_mem_erodedSet`) and antitonicity `erodedSet K V β₂ ⊆ erodedSet K V β₁` (`erodedSet_antitone_beta`).

### 3. Uniform Spherical Law in S2 and `1 / β` Scaling in Lemma 2 (`arxiv_siam.tex`, Section III.A, lines 334–336 and 371–382)

- **Source statement**: Setting S2 (lines 334–336) requires only that `ν_{i,t}` is a zero-mean unit vector (`E[ν_{i,t}] = 0` and `‖ν_{i,t}‖ = 1`), and Lemma 2 (line 380) writes `(β / M) ∇f̃_i(θ) = E_{‖ν‖=1}[f_i(θ + β ν) ν] = E[ĝ_i(t) | θ]`, citing Flaxman, Kalai, and McMahan (*Proc. 16th ACM-SIAM SODA*, 2005, pp. 385–394).
- **Note**: (a) In dimension `M ≥ 2`, zero-mean unit vectors concentrated on a proper subspace cannot recover directional derivatives orthogonal to that subspace; the Flaxman–Kalai–McMahan identity requires `ν_{i,t}` to follow the uniform probability measure on the unit sphere. (b) Because `ĝ_i(t) = (F_i(θ + β ν; ξ) / β) ν` divides by `β` (line 322), `E[ĝ_i(t) | θ]` equals `(1 / M) ∇f̃_i(θ) = (1 / β) E_{‖ν‖=1}[f_i(θ + β ν) ν]`, as correctly used in Appendix H (lines 1225–1226), rather than `(β / M) ∇f̃_i(θ)` when `β ≠ 1`.
- **Counterexample and formalization**: `Papers.arxiv_2105_12597.counterexample_spherical_smoothing_S2_and_beta_factor` (`Papers/arxiv_2105_12597/Counterexamples.lean`) exhibits both discrepancies on `K = closedBall 0 2 ⊆ ℝ²` for the convex `1`-Lipschitz linear objective `f_i(θ) = θ_1`. `Papers/arxiv_2105_12597/Estimator.lean` proves both `(β / M) • ∇f̃_i(θ) = ∫ u, f_i(θ + β • u) • u ∂uniformSphereMeasure` (`sphere_integral_eq_beta_div_dim_gradient_smoothedLocalCost`) and `μ[ĝ_i(t) | m] =ᵐ (1 / M) • ∇f̃_i(X)` (`condExp_singlePointGradEst_eq_inv_dim_gradient_smoothedLocalCost`).

### 4. Exponent Range `c₃ ≤ 1` in Vanishing-Step Disagreement (`arxiv_siam.tex`, Lemma 3, lines 451–462; Appendix B, lines 891–892)

- **Source statement**: Lemma 3 (lines 451–462) states the vanishing-step consensus bound `‖θ_i(t) - θ̄(t)‖ ≤ δ_t` for `α_t = α₀ t^{-c₁}`, `β_t = β₀ t^{-c₂}`, and `α_t / β_t = (α₀ / β₀) t^{-c₃}` without bounding `c₃` in the lemma statement, whereas its proof in Appendix B (lines 891–892) explicitly invokes Bernoulli's inequality `(1 + x)^{c₃} ≤ 1 + c₃ x` for `x > 0` and `c₃ < 1` (valid for `0 ≤ c₃ ≤ 1`).
- **Note**: When `c₃ > 1`, `δ_t ∝ t^{-c₃}` decays faster than early consensus discrepancies damped geometrically at rate `η ∈ (0, 1)`, so `‖θ_i(t) - θ̄(t)‖` can exceed `δ_t`.
- **Counterexample and formalization**: `Papers.arxiv_2105_12597.counterexample_vanishing_disagreement_gt_for_c3_gt_one` (`Papers/arxiv_2105_12597/Counterexamples.lean`) constructs a two-node D-ZOSCO trajectory on `closedBall 0 2 ⊆ ℝ²` satisfying A1 (with positive self-loops `3/4 > 0`), A2, A3, and `ν ∈ [-1, 1]²` with `c₁ = 20, c₂ = 0, c₃ = 20`, where `δ_3 < 1/2 = ‖θ_0(3) - θ̄(3)‖`. Including `0 ≤ c₂` and `0 ≤ c₃ ≤ 1` (`c₃ = c₁ - c₂`, which equals `3/4 ∈ [0, 1]` in Section IV) yields `norm_dzoscoBoxIter_sub_nodeAvg_le_vanishing` (`Papers/arxiv_2105_12597/Mixing.lean`).

### 5. Normalization Factor `1 / N` in `θ̄^{(T)}` (`arxiv_siam.tex`, Section IV.A, line 479 vs. lines 514, 907, 1150)

- **Source statement**: Line 479 writes `θ̄^{(T)} = ∑_{t=1}^T ∑_{i=1}^N θ_i(t) / T` without dividing by `N`, whereas Appendices C and G (lines 907 and 1150) define `θ̄^{(T)} = (1 / (N T)) ∑_{t=1}^T ∑_{i=1}^N θ_i(t)`.
- **Note**: Without the `1 / N` factor, the unnormalized temporal sum scales iterates by `N` and violates Inequality (13) (line 514) even when `θ_raw ∈ K`.
- **Counterexample and formalization**: `Papers.arxiv_2105_12597.counterexample_unnormalized_timeAvg_divergence_bound` (`Papers/arxiv_2105_12597/Counterexamples.lean`) exhibits a four-node `1`-strongly convex, `1`-smooth quadratic D-ZOSCO trajectory on `closedBall 0 2 ⊆ ℝ²` at `T = 2` where the unnormalized vector lies in `K` and yields `f(θ_raw) - f(θ^*) = 1/8 > 1/16`, while `timeNodeAvg` (`(N * T)⁻¹ • ∑_{t=1}^T ∑_{i=1}^N θ_i(t)`, `Papers/arxiv_2105_12597/Algorithm.lean`) satisfies `1/32 ≤ 1/16`.

## Source & Attribution

- **Title**: *Distributed Zeroth-Order Stochastic Optimization in Time-varying Networks*
- **Author(s)**: Wenjie Li, Mohamad Assaad
- **Copyright**: Copyright © 2021 Wenjie Li, Mohamad Assaad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.12597 (`arXiv:2105.12597`, version `arXiv:2105.12597v1`); arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, lemma, witness, and counterexample in `Papers.arxiv_2105_12597` is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. The two cited external ingredients—Proposition 1 of Nedić and Ozdaglar (*IEEE Trans. Autom. Control*, 2009) and the spherical smoothing identity of Flaxman, Kalai, and McMahan (*SODA*, 2005)—are derived inside the formalization over `Mathlib`, `TauCeti`, and `PaperLib`.
- **Compiled source coverage**: The source file `arxiv_siam.tex` (`\end{document}` at line 1257) contains 11 formalizable items (Algorithm 1, Lemmas 1–3, Theorem 4, Lemmas 5–7, Theorem 8, Lemmas 9–10) together with Eq. (13) and both Theorem 4 displays Eq. (12) and Eq. (18); it contains no figures or empirical benchmark sections.
- **Statement repairs disclosed upfront**: As detailed in `## Formalization Notes` and witnessed by compiling genuine-carrier counterexamples in `Papers/arxiv_2105_12597/Counterexamples.lean`, five statements in `arxiv_siam.tex` require minor hypothesis or constant corrections to hold in general:
  1. Assumption A1 (`arxiv_siam.tex`, lines 270–276) requires positive self-loops `0 < A t i i` to rule out periodic bipartite graphs in Nedić–Ozdaglar mixing and constant-step Lemma 3.
  2. The box-eroded feasible set `K_t` (line 398) requires universal quantification over `ν ∈ [-V, V]^M` (`erodedSet K V (β t)`) rather than the single all-ones shift `x + β_t V 1 ∈ K`, ensuring both query feasibility and `K_t ⊆ K_{t+1}` (line 829).
  3. Setting S2 and Lemma 2 (lines 334–336, 380) require `ν_{i,t}` to be uniformly distributed on the Euclidean unit sphere (`uniformSphereMeasure`) rather than an arbitrary zero-mean unit vector, and `E[ĝ_i(t) | θ]` scales as `(1 / M) ∇f̃_i(θ) = (1 / β) E[f_i(θ + β ν) ν]` (matching Appendix H, lines 1225–1226) rather than `(β / M) ∇f̃_i(θ)`.
  4. Vanishing-step Lemma 3 (lines 451–462) requires `0 ≤ c₂` and `0 ≤ c₃ ≤ 1` (`c₃ = c₁ - c₂`, satisfied by Section IV's `c₁ = 1, c₂ = 1/4, c₃ = 3/4`) for `K_t ⊆ K_{t+1}` and Bernoulli's inequality in Appendix B (line 892).
  5. The inline definition of `θ̄^(T)` in Section IV.A (line 479) omits the node-count factor `1 / N` present in Appendices C and G (lines 907, 1150); `timeNodeAvg` uses `(N * T)⁻¹ • ∑_{t=1}^T ∑_{i=1}^N θ_i(t)`.

## Shared Carriers Reused

- `Mathlib`: `EuclideanSpace ℝ (Fin M)`, `doublyStochastic ℝ (Fin N)`, `StrongConvexOn`, `LipschitzOnWith`, `IsMinOn`, `Measure.infinitePi`.
- `TauCeti`: `TauCeti.Probability.uniformBallMeasure`, `TauCeti.Probability.uniformSphereMeasure`, `TauCeti.Probability.Independence.{DisjointBlocks,CondExp,InfinitePi}`.
- `PaperLib`: `PaperLib.LinearAlgebra.TimeVaryingStochastic.Basic` (`Matrix.IsPeriodicStronglyConnected`, `Matrix.timeVaryingTransition`, `Matrix.transitionProd`), `PaperLib.Optimization.TrustRegion.ProjectedGradient` (`Optimization.metricProj`), and `PaperLib.Optimization.NonsmoothOptimization.{RandomizedSmoothing,VectorBallSmoothing}` (`NonsmoothOptimization.ballSmoothedFun`, `gradient_ballSmoothedFun_onePoint_of_continuous`, `abs_ballSmoothedFun_sub_le`, `convexOn_ballSmoothedFun_add_half_norm_sq`).

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2105_12597.lean` | Public module exports for `Papers.arxiv_2105_12597`. |
| `Papers/arxiv_2105_12597/Defs.lean` | Local/global and ball-smoothed objectives, optimality conditions, Nedić–Ozdaglar constants (`nedicRho`, `nedicEta`), Minkowski box/sphere eroded sets (`erodedSet`, `ballErodedSet`), and `singlePointGradEst`. |
| `Papers/arxiv_2105_12597/Algorithm.lean` | D-ZOSCO iterations (`dzoscoIter`, `dzoscoBoxIter`, `dzoscoBallIter`), feasibility and query-safety lemmas, `nodeAvg`, `timeNodeAvg`, and `iterHistorySigma` filtration independence. |
| `Papers/arxiv_2105_12597/Estimator.lean` | Martingale conditional expectations, S1 coordinate covariance identities, Lemma 1, Pasch–Hausdorff convex Lipschitz extension, and Lemma 2. |
| `Papers/arxiv_2105_12597/Mixing.lean` | Nedić–Ozdaglar Proposition 1 geometric mixing (`abs_timeVaryingTransition_sub_inv_le_nedic`), unrolled consensus residuals, and Lemma 3 (vanishing and constant step-sizes). |
| `Papers/arxiv_2105_12597/SmoothStronglyConvex.lean` | Smooth strongly convex constants, Eq. (13) error reduction (`expected_globalCost_timeNodeAvg_sub_le_sum_iterDivergence`), Lemma 5 (`iterDivergence_succ_le_strong`), and Lemma 6 (`iterDivergence_le_strongPsi`). |
| `Papers/arxiv_2105_12597/SmoothStronglyConvexRate.lean` | Lemma 7 (`step_const_lower_bound`, `step_const_eq_at_opt`), `strongPsi_le_strongPsiStar_at_opt`, inverse-power sum bounds, and Theorem 4 (`expected_globalCost_sub_le_strong_rate` for Eq. (12) and `expected_globalCost_sub_le_strong_rate_sketch` for Eq. (18)). |
| `Papers/arxiv_2105_12597/SmoothStronglyConvexWitness.lean` | Concrete `N = 4, M = 2, τ = 2` intended-domain joint satisfiability witness (`exists_intended_domain_smoothStronglyConvex`). |
| `Papers/arxiv_2105_12597/LipschitzConvex.lean` | `avgLipschitz`, `lipschitzNetQuad`, `optStepAlpha`, `optStepBeta`, Lemma 9 (`expected_globalCost_sub_le_smoothed_regret`), Lemma 10 (`smoothed_regret_le_const_step`), Theorem 8 (`expected_globalCost_sub_le_lipschitz_rate`), and `exists_intended_domain_lipschitzConvex`. |
| `Papers/arxiv_2105_12597/Counterexamples.lean` | Compiling genuine-carrier counterexamples for all five `## Formalization Notes` discrepancies. |
| `## Formalization Notes` | Statement discrepancy notes citing exact compiled source lines in `arXiv:2105.12597v1`. |

## Correspondence with `arxiv_siam.tex` (`arXiv:2105.12597v1`)

| Source Item (`arxiv_siam.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Lemma 1 (lines 350–362, 767–821) | `perturbationS1_of_iid_coords`, `norm_integral_singlePoint_sub_gradient_le`, `condExp_singlePointGradEst_sub_gradient_norm_le` | `Estimator.lean` |
| Lemma 2 (lines 371–382, 1225–1226) | `sphere_integral_eq_beta_div_dim_gradient_smoothedLocalCost`, `sphere_integral_eq_beta_div_dim_gradient_smoothedLocalCost_of_nhds`, `condExp_singlePointGradEst_eq_inv_dim_gradient_ballSmoothedFun_extend`, `condExp_singlePointGradEst_eq_inv_dim_gradient_smoothedLocalCost` | `Estimator.lean` |
| Algorithm 1 (lines 421–436) | `dzoscoIter`, `dzoscoBoxIter`, `dzoscoBallIter`, `dzoscoBoxIter_mem_and_query_mem`, `dzoscoBallIter_mem_and_query_mem`, `nodeAvg`, `timeNodeAvg` | `Algorithm.lean` |
| Lemma 3 (lines 451–469, 822–901) | `abs_timeVaryingTransition_sub_inv_le_nedic`, `disagreementBoundVanishing`, `disagreementBoundConst`, `norm_dzoscoBoxIter_sub_nodeAvg_le_vanishing`, `norm_dzoscoBallIter_sub_nodeAvg_le_const` | `Mixing.lean` |
| Theorem 4 (Eqs. (12) and (18), lines 482–503, 586) | `expected_globalCost_sub_le_strong_rate`, `expected_globalCost_sub_le_strong_rate_sketch` | `SmoothStronglyConvexRate.lean` |
| Inequality (13) (lines 514, 903–919) | `expected_globalCost_timeNodeAvg_sub_le_sum_iterDivergence` | `SmoothStronglyConvex.lean` |
| Lemma 5 (lines 524–535, 920–1027) | `iterDivergence_succ_le_strong` | `SmoothStronglyConvex.lean` |
| Lemma 6 (lines 544–556, 1028–1110) | `strongPsi`, `iterDivergence_le_strongPsi` | `SmoothStronglyConvex.lean` |
| Lemma 7 (lines 564–571, 1111–1143) | `step_const_lower_bound`, `step_const_eq_at_opt`, `strongPsi_le_strongPsiStar_at_opt` | `SmoothStronglyConvexRate.lean` |
| Theorem 8 (lines 616–635, 709–736) | `optStepAlpha`, `optStepBeta`, `expected_globalCost_sub_le_lipschitz_parametric`, `optStep_pos_and_amgm`, `optStep_residual_eq_and_le`, `expected_globalCost_sub_le_lipschitz_rate` | `LipschitzConvex.lean` |
| Lemma 9 (lines 661–671, 1144–1191) | `abs_smoothedLocalCost_sub_le`, `expected_globalCost_sub_le_smoothed_regret` | `LipschitzConvex.lean` |
| Lemma 10 (lines 680–686, 1192–1251) | `smoothed_regret_le_const_step` | `LipschitzConvex.lean` |
| Non-vacuity witnesses (intended domains, `N = 4, M = 2, τ = 2`) | `exists_intended_domain_smoothStronglyConvex`, `exists_intended_domain_lipschitzConvex` | `SmoothStronglyConvexWitness.lean`, `LipschitzConvex.lean` |

## Statement Repairs

See `## Formalization Notes` for detailed notes citing exact locations in `arXiv:2105.12597v1`, and `Papers/arxiv_2105_12597/Counterexamples.lean` for the corresponding compiling proofs:

- `Papers.arxiv_2105_12597.counterexample_assumptionA1_without_selfLoops`
- `Papers.arxiv_2105_12597.counterexample_singleRaySet_query_and_monotonicity`
- `Papers.arxiv_2105_12597.counterexample_spherical_smoothing_S2_and_beta_factor`
- `Papers.arxiv_2105_12597.counterexample_vanishing_disagreement_gt_for_c3_gt_one`
- `Papers.arxiv_2105_12597.counterexample_unnormalized_timeAvg_divergence_bound`

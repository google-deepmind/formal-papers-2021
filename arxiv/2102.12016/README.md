# Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization (`arXiv:2102.12016v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization*
- **Author(s)**: Coralia Cartis, Lindon Roberts
- **Copyright**: Copyright © 2022 Coralia Cartis, Lindon Roberts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.12016 (`arXiv:2102.12016v1`); DOI: https://doi.org/10.1007/s10107-022-01836-1; Mathematical Programming
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory formalizes the mathematical definitions, algorithms, assumptions, lemmas, propositions, theorems, and corollaries of Cartis and Roberts (`dfbgn.tex`) in Lean 4 inside `namespace Papers.arxiv_2102_12016`, built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `Matrix (Fin n) (Fin p) ℝ`, `Optimization.cauchyPoint`, sequential Chernoff, Johnson–Lindenstrauss, Hanson–Wright, Gaussian log-Sobolev/comparison, orthogonal Haar measure, and data/performance log-profiles). All theorems are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatic pillars.

- **Sections 2.1–2.3 (RSDFO Framework & Complexity)**: Reduced quadratic models, `Q`-full linearity, Algorithm 1 (`alg_rsdfo`), iteration-set counting lemmas (`lem_success` through `lem_aligned_bound`), small-`ε` asymptotics of `ψ(ε)`, sequential Chernoff concentration (`lem_chernoff`), high-probability bounds (`thm_high_prob_complexity`, `cor_high_prob_complexity`), expected complexity bounds, almost-sure stationarity (`thm_almost_sure`), and the certified lifting used by `RSDFO-GN`.
- **Section 2.4 (Achieving the Sketching Condition)**: Dimension bounds for random orthogonal bases via orthogonal Haar measure (`eq_orthogonal_Q_sketch_dimension`, `eq_orthogonal_Q_sketch_dimension_aligned`, `haarOrthogonalCols_strict_lt_zero_counterexample`), `(ε, δ)`-JLT framework, Gaussian JLT with rejection-sampled operator-norm conditioning, and Kane–Nelson `$s$-hashing` JLT without-replacement and Rademacher decoupling bounds.
- **Section 3 (RSDFO-GN for Nonlinear Least Squares)**: Subspace Gauss–Newton interpolation models, Lagrange poisedness (`def_lambda_poised`), `Q`-full linearity (`lem_ls_interp_fully_linear`) across global, local convex, and contractive regimes, Algorithm 2 (`alg_dfbgn_theory`), evaluation bounds (`p + 1` per iteration), high-probability/expected/almost-sure complexity (`eq_high_prob3_ls`, `eq_high_prob4_ls`), and a constructive `1 ≤ p < n` stochastic witness on an infinite product probability space (`intended_domain_rsdfogn_complexity_holds`).
- **Sections 4–5.1 (DFBGN Implementation & Solver Profiles)**: QR subspace interpolation and minimal Frobenius-norm characterization, geometry-aware point removal scores, adaptive `p` stopping, probability-1 full-rank orthogonal direction generation (`lem_full_rank_prob1`), and evaluation threshold, data, and performance profiles. (Sections 5.2–6 and the Appendices present empirical numerical benchmarks on CUTEst and Moré–Wild problem collections rather than additional mathematical theorems.)

Several minor statement discrepancies encountered during formalization of the literal source text—each accompanied by a constructive counterexample and a repaired formalization—are documented under `## Formalization Notes` below.

## Module Inventory

| Module | Sections / Topics | Key Declarations |
| :--- | :--- | :--- |
| [`Papers.arxiv_2102_12016`](Papers/arxiv_2102_12016/) | Entry module | Re-exports all 30 leaf modules |
| [`ModelAndParams`](Papers/arxiv_2102_12016/ModelAndParams.lean) | Sec. 2.1–2.2 models, parameters, Cauchy decrease | `ReducedQuadModel`, `IsQFullyLinear`, `RSDFOParams`, `IsSmoothObjective`, `IsCauchyStep`, `IsWellAligned`, `isCauchyStep_cauchyPoint` |
| [`RSDFOAlgorithm`](Papers/arxiv_2102_12016/RSDFOAlgorithm.lean) | Sec. 2.1–2.2 Algorithm 1, step & gradient bounds | `RSDFOState`, `IsLiteralRSDFOStep`, `IsRSDFOStep`, `step_lower_bound`, `eventually_successful`, `norm_gradHat_ge_epsG` |
| [`IterationSets`](Papers/arxiv_2102_12016/IterationSets.lean) | Sec. 2.3 iteration classification sets & partitions | `critSet`, `safetySet`, `verySuccSet`, `succSet`, `unsuccSet`, `alignedSet`, `resampleSet`, `reuseSet` |
| [`ComplexityConstants`](Papers/arxiv_2102_12016/ComplexityConstants.lean) | Sec. 2.3 constants `φ`, `C₁`–`C₄`, `Δ_min`, `ψ` | `phiConst`, `C1Const`–`C4Const`, `deltaMin`, `psiConst`, `exists_admissible_rsdfoParams` |
| [`CountingLemmas`](Papers/arxiv_2102_12016/CountingLemmas.lean) | Sec. 2.3 counting bounds (`lem_success`–`lem_check_model_bound`) | `card_aligned_inter_largeDelta_inter_succ_le`, `card_largeDelta_sdiff_succ_le`, `card_smallDelta_inter_verySucc_le` |
| [`IterationCounting`](Papers/arxiv_2102_12016/IterationCounting.lean) | Sec. 2.3 aligned iteration bound (`lem_aligned_bound`) | `card_alignedSet_le` |
| [`SmallEpsAsymptotics`](Papers/arxiv_2102_12016/SmallEpsAsymptotics.lean) | Sec. 2.3.1 small-`ε` growth of `ψ(ε)` | `exists_psiConst_eq_quadratic_add_log`, `psiConst_le_quadratic`, `exists_psiConst_theta`, `not_exists_psiConst_eq_quadratic` |
| [`CertifiedCountingLemmas`](Papers/arxiv_2102_12016/CertifiedCountingLemmas.lean) | Certified trajectory sets & counting lemmas | `IsCertifiedRSDFOTrajectory` invariants, `cert_card_*` |
| [`CertifiedComplexity`](Papers/arxiv_2102_12016/CertifiedComplexity.lean) | Certified `lem_aligned_bound` & `RSDFO-GN` lift | `cert_card_alignedSet_le`, `rsdfogn_card_alignedSet_le*`, `exists_rsdfogn_card_alignedSet_witness` |
| [`ChernoffConcentration`](Papers/arxiv_2102_12016/ChernoffConcentration.lean) | Sec. 2.3.1 Chung–Lu inequality & sequential Chernoff | `chung_lu_exp_ineq`, `lem_chernoff_certified`, `lem_chernoff` |
| [`HighProbComplexity`](Papers/arxiv_2102_12016/HighProbComplexity.lean) | Sec. 2.3.1 high-probability complexity | `rsdfoSketchGap`, `minGradNorm`, `hittingIter`, `thm_high_prob_complexity`, `cor_high_prob_complexity` |
| [`ExpectedAndAlmostSure`](Papers/arxiv_2102_12016/ExpectedAndAlmostSure.lean) | Sec. 2.3.2 expectation & a.s. convergence | `thm_expected_complexity`, `thm_expected_complexity_coupled`, `thm_almost_sure`, `thm_almost_sure_liminf`, `exists_rsdfo_complexity_witness` |
| [`RandomOrthogonalBasis`](Papers/arxiv_2102_12016/RandomOrthogonalBasis.lean) | Sec. 2.4.1 Haar orthogonal subspace dimension | `haarOrthogonalCols`, `eq_orthogonal_Q_sketch_dimension`, `eq_orthogonal_Q_sketch_dimension_aligned`, `haarOrthogonalCols_strict_lt_zero_counterexample`, `orthogonal_Q_min_dimension` |
| [`GaussianJLT`](Papers/arxiv_2102_12016/GaussianJLT.lean) | Sec. 2.4.2 JLT definition & conditioned Gaussian sketch | `IsJLT`, `gaussianJLTMatrix`, `isJLT_gaussianJLTMatrix`, `conditioned_gaussianJLTMatrix_sketch` |
| [`HashingMatrices`](Papers/arxiv_2102_12016/HashingMatrices.lean) | Sec. 2.4.2 `$s$-hashing` matrix & norm bounds | `IsHashingMatrix`, `hashingMatrixOf`, `hashingMatrixMeasure`, `integral_uniformOn_hashingSubsets_exp_le` |
| [`HashingSupportOverlap`](Papers/arxiv_2102_12016/HashingSupportOverlap.lean) | Sec. 2.4.2 column support-overlap MGF bound | `hashingSupportOverlap`, `integral_exp_hashingSupportOverlap_le`, `measureReal_hashingSupportOverlap_gt_le` |
| [`HashingJLT`](Papers/arxiv_2102_12016/HashingJLT.lean) | Sec. 2.4.2 Kane–Nelson `$s$-hashing` JLT | `isJLT_hashingMatrixMeasure`, `exists_hashingMatrixMeasure_sketch_achieved`, `exists_isJLT_hashingMatrixMeasure_witness` |
| [`GaussNewtonModel`](Papers/arxiv_2102_12016/GaussNewtonModel.lean) | Sec. 3.1 least-squares model & Lagrange poisedness | `lsObjective`, `IsSmoothResidual`, `gnSubspaceJacobian`, `gnReducedModel`, `IsLambdaPoised`, `IsPoisedInBall` |
| [`GaussNewtonFullLinearity`](Papers/arxiv_2102_12016/GaussNewtonFullLinearity.lean) | Sec. 3.1 `lem_ls_interp_fully_linear` | `gnKappaEf`, `gnKappaEg`, `gnKappaH`, `lem_ls_interp_fully_linear`, `lem_ls_interp_fully_linear_local` |
| [`RSDFOGNTrajectories`](Papers/arxiv_2102_12016/RSDFOGNTrajectories.lean) | Sec. 3.1 Algorithm 2, evals & certified embedding | `RSDFOGNState`, `IsCertifiedRSDFOStep`, `IsRSDFOGNTrajectory`, `rsdfognStepEvals_le`, `exists_isRSDFOGNTrajectory_not_isRSDFOTrajectory` |
| [`IntendedDomainWitness`](Papers/arxiv_2102_12016/IntendedDomainWitness.lean) | Sec. 2.3–3.2 joint `1 ≤ p < n` stochastic witness | `exists_joint_intended_domain_stochastic_witness` |
| [`RSDFOGNComplexity`](Papers/arxiv_2102_12016/RSDFOGNComplexity.lean) | Sec. 3.2 `RSDFO-GN` complexity & `(p + 1)` evals | `rsdfogn_complexity_of_sound`, `cor_rsdfogn_complexity`, `cor_rsdfogn_complexity_local`, `cor_rsdfogn_complexity_of_norm_le_one`, `intended_domain_rsdfogn_complexity_holds` |
| [`DFBGNInterpolation`](Papers/arxiv_2102_12016/DFBGNInterpolation.lean) | Sec. 4.1 QR interpolation & minimal Frobenius norm | `dispMatrix`, `subspaceInterpJacobian`, `exists_subspaceInterp_qr`, `subspaceInterp_minimal_frobenius`, `subspaceInterp_minimal_frobenius_model` |
| [`DFBGNManagement`](Papers/arxiv_2102_12016/DFBGNManagement.lean) | Sec. 4.2–4.4 drop rules, adaptive `p`, Alg. 5 | `dfbgnDropScore`, `IsAdaptiveStop`, `dfbgnDropCount`, `dfbgnDefaultDrop`, `projCompl`, `ae_rank_projCompl_eq`, `ae_exists_orthogonal_thin_qr_projCompl` |
| [`DFBGNProfiles`](Papers/arxiv_2102_12016/DFBGNProfiles.lean) | Sec. 5.1 normalized objective & solver profiles | `normalizedObjective`, `evalThresholdCount`, `dfbgnSolves`, `dfbgnDataProfile`, `dfbgnPerfProfile` |
| [`ErrataHelpers`](Papers/arxiv_2102_12016/ErrataHelpers.lean) | Shared quadratic/coordinate test helpers for errata | `quadObj`, `unitCol`, `isLiteralRSDFOStep_crit_zero`, `errataParams1` |
| [`ErratumCriticality`](Papers/arxiv_2102_12016/ErratumCriticality.lean) | Counterexamples to literal Alg. 1 criticality flag | `exists_literal_checkModel_chain_counterexample`, `exists_literal_alg_rsdfo_stagnation_prob_counterexample` |
| [`ErratumInaccurateStep`](Papers/arxiv_2102_12016/ErratumInaccurateStep.lean) | Counterexample to literal Alg. 1 inaccurate acceptance | `exists_literal_accepted_inaccurate_step_breaks_alignment` |
| [`ChernoffErrataSim`](Papers/arxiv_2102_12016/ChernoffErrataSim.lean) | Algebraic `α` identity check & simulation trajectory | `chernoff_alpha_typo_counterexample`, `simStep`, `simRun`, `chernoffTraj_isRSDFOTrajectory` |
| [`ChernoffErrata`](Papers/arxiv_2102_12016/ChernoffErrata.lean) | Counterexample to literal `lem_chernoff` threshold | `exists_literal_lem_chernoff_counterexample` |

## Formalization Notes

The following mathematical statement discrepancies and precision clarifications were identified while formalizing Coralia Cartis and Lindon Roberts, *"Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization"* (`arXiv:2102.12016v1`, `dfbgn.tex`). Each item below is paired with both a formal repair in the main proof chain and, where a literal source reading admits a counterexample, a verified witness on standard Euclidean/product-measure carriers.

### 1. Criticality Flag Update in Algorithm 1 (``, `dfbgn.tex:339`)

- **Source statement (`dfbgn.tex:338–339`)**: When the criticality condition holds (`‖ĝ_k‖ < ε_C` and either `‖ĝ_k‖ < μ⁻¹ Δ_k` or `m̂_k` is not `Q_k`-fully linear), literal Algorithm 1 sets `CHECK_MODEL = TRUE` unconditionally (`x_{k+1} = x_k`, `Δ_{k+1} = γ_C Δ_k`).
- **Discrepancy**: If `m̂_k` is already `Q_k`-fully linear while `‖ĝ_k‖ < min(ε_C, μ⁻¹ Δ_k)`, setting `CHECK_MODEL = TRUE` causes the next iteration `k + 1` to reuse `Q_{k+1} = Q_k` (`k + 1 ∈ K₁ᶜ`) even though step `k` had a fully linear model. Two consecutive criticality steps then yield consecutive elements in `K₁ᶜ` (`dfbgn.tex:765`, violating `#(K₁ᶜ) ≤ #(K₁) + 1`) and allow a trajectory satisfying Assumption `` (`δ_S = 1/100 < 1/(1 + C₄)`) to freeze permanently in an orthogonal subspace at a non-stationary point `‖∇f(x₀)‖ = 1` with positive probability (`1/100`), preventing `` and ``.
- **Counterexamples**:
  - `Papers.arxiv_2102_12016.exists_literal_checkModel_chain_counterexample` (`ErratumCriticality.lean`): 2D quadratic objective with consecutive `checkModel = true` steps violating `(resampleSet traj 3).card + 1 < (reuseSet traj 3).card`.
  - `Papers.arxiv_2102_12016.exists_literal_alg_rsdfo_stagnation_prob_counterexample` (`ErratumCriticality.lean`): uniform probability space `Fin 100` where `IsLiteralRSDFOTrajectory` satisfies all admissible parameter, smoothness, subspace-boundedness, and conditional independence/well-alignment hypotheses, yet `P(inf_k ‖∇f(x_k)‖ = 0) ≤ 99/100`.
- **Formalization repair**: In `IsRSDFOStep` (`RSDFOAlgorithm.lean`), the criticality branch sets `stNext.checkModel = true ↔ ¬ fullyLin` (leaving `stNext.checkModel = false` when `m̂_k` is already `Q_k`-fully linear).

### 2. Accepting Inaccurate Models with `η₁ ≤ ρ_k < η₂` (``, `dfbgn.tex:349–350`)

- **Source statement (`dfbgn.tex:348–350`)**: After computing `ρ_k`, literal Algorithm 1 accepts the step `x_{k+1} = x_k + s_k` and sets `Δ_{k+1} = max(γ_dec Δ_k, ‖ŝ_k‖)` whenever `η₁ ≤ ρ_k`, and sets `CHECK_MODEL = TRUE` (`Q_{k+1} = Q_k`) when `ρ_k < η₂` and `k ∈ Lᶜ`.
- **Discrepancy**: When `η₁ ≤ ρ_k < η₂` and `m̂_k` is not `Q_k`-fully linear (`k ∈ Lᶜ`), literal Algorithm 1 simultaneously moves `x_{k+1} = x_k + s_k ≠ x_k` and sets `CHECK_MODEL = TRUE` (`Q_{k+1} = Q_k`). Although `‖ŝ_k‖ ≤ Δ_k` ensures `Δ_{k+1} = max(γ_dec Δ_k, ‖ŝ_k‖) ≤ Δ_k`, changing `x_k` to `x_{k+1}` alters `∇f(x_{k+1})`, so `k + 1 ∈ A ↔ k ∈ A` (`dfbgn.tex:610–612`, `762`) need not hold, allowing `#((A ∩ Dᶜ(Δ) ∩ Lᶜ) \ VS) > #(A ∩ Dᶜ(Δ) ∩ L) + 1`, contrary to `` (`dfbgn.tex:603–613`).
- **Counterexample**:
  - `Papers.arxiv_2102_12016.exists_literal_accepted_inaccurate_step_breaks_alignment` (`ErratumInaccurateStep.lean`): explicit 3D quadratic trajectory on `EuclideanSpace ℝ (Fin 3)` that never enters criticality (hence satisfies the repaired criticality rule) and exhibits two `k ∈ (A ∩ Dᶜ(Δ) ∩ Lᶜ) \ VS` iterations with `A ∩ Dᶜ(Δ) ∩ L = ∅`.
- **Formalization repair**: In `IsRSDFOStep` (`RSDFOAlgorithm.lean`), step acceptance requires `η₂ ≤ ρ_k ∨ (η₁ ≤ ρ_k ∧ fullyLin)`, rejecting inaccurate `η₁ ≤ ρ_k < η₂` steps (`x_{k+1} = x_k`, `Δ_{k+1} = min(γ_dec Δ_k, ‖ŝ_k‖)`, `checkModelNext = true`), which matches standard model-based trust-region practice (`\cite{Conn2009}`).

### 3. Logarithmic Growth of `ψ(ε)` (`` and ``, `dfbgn.tex:625–627`, `845–849`)

- **Source statement (`dfbgn.tex:625–627`, `845–849`)**: In ``, `C₂` is evaluated at radius `γ̄_inc Δ_min(ε)` (`C₂ = log(Δ₀ / (γ̄_inc Δ_min(ε))) / log(1 / γ_max)`), and the proof of `` writes `ψ(ε) = α₁ ε⁻² + α₂ = Θ(ε⁻²)` for small `ε > 0`.
- **Discrepancy**: Because `Δ_min(ε) = Θ(ε)` as `ε → 0⁺`, `C₂(γ̄_inc Δ_min(ε))` grows as `Θ(log(1/ε))`. Consequently, `ψ(ε)` expands as `α₁ ε⁻² + α_log log(1/ε) + α₂` (`exists_psiConst_eq_quadratic_add_log`), and cannot literally equal `α₁ ε⁻² + α₂` on any interval `(0, ε₀]`.
- **Counterexample**:
  - `Papers.arxiv_2102_12016.not_exists_psiConst_eq_quadratic` (`SmallEpsAsymptotics.lean`): proves `¬ ∃ ε₀ > 0, α₁ α₂, ∀ ε ∈ (0, ε₀], psiConst P f₀ flow ε = α₁ / ε² + α₂` for every admissible `P : RSDFOParams`.
- **Formalization repair**: `SmallEpsAsymptotics.lean` derives the exact expansion with the `log(1/ε)` term (`exists_psiConst_eq_quadratic_add_log`), and bounds `log(1/ε) ≤ ε⁻²` for small `ε` to recover the quadratic upper bound `psiConst_le_quadratic` and two-sided `Θ(ε⁻²)` bounds `exists_psiConst_theta`, leaving all stated asymptotic rates in `` intact.

### 4. Sequential Chernoff Factor and Sketching Margin (``, ``, `dfbgn.tex:716–793`, `870–894`, `1081–1089`)

- **Source statement (`dfbgn.tex:719`, `769`, `777–778`, `785–792`)**: Line 769 defines `α := δ + δ_S + δ δ_S` for `1 - α = (1 - δ)(1 - δ_S)`. Lines 777–778 then relax `#(A) + (1 - α)/(1 + α) ≤ ((1 - α)/(1 + α))(K + 1)` to `#(A) + 1 ≤ (1 - α)(K + 1)` (``, line 719), and `` (line 785) assumes `δ_S < 1 / (1 + C₄)` with horizon threshold `k ≥ 2(ψ(ε) + 1) / (1 - δ_S - C₄ / (1 + C₄))` (``).
- **Discrepancies**:
  1. Expanding `(1 - δ)(1 - δ_S)` gives `1 - (δ + δ_S - δ δ_S)`, so `α = δ + δ_S - δ δ_S` rather than `δ + δ_S + δ δ_S`.
  2. For `0 < α < 1`, `(1 - α)/(1 + α) < 1 - α`, so replacing `(1 - α)/(1 + α)` by `1 - α` enlarges the right-hand side of the failure event (`#(A) ≤ ...`), weakening the event in the wrong direction and rendering the literal bound in line 719 false even for valid trajectories satisfying Assumption `` and the repaired Algorithm 1 rules.
- **Counterexamples**:
  - `Papers.arxiv_2102_12016.chernoff_alpha_typo_counterexample` (`ChernoffErrataSim.lean`): explicit witness `(1 - δ)(1 - δ_S) ≠ 1 - (δ + δ_S + δ δ_S)`.
  - `Papers.arxiv_2102_12016.exists_literal_lem_chernoff_counterexample` (`ChernoffErrata.lean`): explicit product Bernoulli space `Fin 29000 → Bool` (`δ = 1/10`, `δ_S = 1/2`, `K = 28999`) where every realization is a valid repaired `IsRSDFOTrajectory` satisfying `` (`‖Q_k‖ ≤ 1`, conditional alignment probability `≥ 1 - δ_S` and `= 1 - δ_S` for `k ≤ K`), yet `P(#(A) + 1 ≤ (1 - δ_S)(1 - δ)(K + 1)) > exp(-δ² (1 - δ_S) K / 4)`.
- **Formalization repair**: `ChernoffConcentration.lean` proves the sound sequential Chernoff inequality (`lem_chernoff_certified`, `lem_chernoff`) with threshold `((1 - α)/(1 + α))(K + 1)` and `α = δ + δ_S - δ δ_S`. Propagating `(1 - α)/(1 + α) ≥ (1 - α)/2` through `` (`HighProbComplexity.lean`), the expectation theorem (`ExpectedAndAlmostSure.lean`), and Section 3.2 (`RSDFOGNComplexity.lean`) sharpens the sketching requirement from `δ_S < 1/(1 + C₄)` to `δ_S < 1/(1 + 2 C₄)` (`rsdfoSketchGap P δ_S := 1 - δ_S - 2 C₄ / (1 + 2 C₄) > 0`), replaces the factor `2` in `` by `4` (and adjusts the exponential tail exponent accordingly), and handles the boundary case `f(x₀) = f_low` directly (`gradient_eq_zero_of_eq_flow`, avoiding any extra `f_low < f(x₀)` hypothesis).

### 5. Strict Inequality at `v = 0` in the Random Orthogonal Basis Theorem (`sec_achieving_sketch`, `dfbgn.tex:924–936`)

- **Source statement (`dfbgn.tex:924–936`)**: The theorem in Section 2.4.1 states that for "any fixed vector `v`" and `θ ∈ (0, 1)`, `P(‖Q_kᵀ v‖ > (p/n - θ √(p/n)) ‖v‖) > 1 - 3 exp(-p θ² / 64)`, and line 934 applies this to `∇f(x_k)` to claim `P(‖Q_kᵀ ∇f(x_k)‖ > ...) > 1 - δ_S` in order to satisfy Assumption ``.
- **Discrepancy**: At `v = 0` (which occurs whenever `∇f(x_k) = 0`), the strict inequality `‖Q_kᵀ 0‖ > c ‖0‖` becomes `0 > 0`, which is empty (probability `0`), falsifying both `P > 1 - 3 exp(-p θ² / 64)` (when `1 - 3 exp(-p θ² / 64) ≥ 0`) and `P > 1 - δ_S` (for any `δ_S ∈ (0, 1)`). By contrast, Assumption `` (`IsWellAligned`) only requires the non-strict inequality `‖Q_kᵀ v‖ ≥ α_Q ‖v‖`, which holds deterministically (`0 ≤ 0`) with probability `1 > 1 - δ_S` at `v = 0`.
- **Counterexample**:
  - `Papers.arxiv_2102_12016.haarOrthogonalCols_strict_lt_zero_counterexample` (`RandomOrthogonalBasis.lean`): exhibits `p = 512`, `n = 1024`, `θ = 1/2`, `α_Q = 1/8`, and `δ_S = 3 exp(-2) < 1` satisfying `α_Q n + √(64 log(3/δ_S) n) ≤ p`, where both literal strict-inequality events at `v = 0` under `orthogonalHaarProbMeasure 1024` have probability `0 < 1 - δ_S = 1 - 3 exp(-p θ² / 64)`.
- **Formalization repair**: `RandomOrthogonalBasis.lean` retains `v ≠ 0` on the strict `>` statements (`measureReal_transpose_toEuclideanLin_gt_of_orthInvariant`, `measureReal_haarOrthogonalCols_gt`, `eq_orthogonal_Q_sketch_dimension`) and supplies the unconditional `∀ v` non-strict alignment theorems (`measureReal_transpose_toEuclideanLin_ge_of_orthInvariant`, `measureReal_haarOrthogonalCols_ge`, `eq_orthogonal_Q_sketch_dimension_aligned`, `haarOrthogonalCols_sketch_achieved`).

### 6. Section 3 Domain Bounds and Poisedness Certification (``, ``, ``, `dfbgn.tex:1023–1095`)

- **Source statements (`dfbgn.tex:1023–1035`, `1063`, `1075–1077`, `1091–1094`)**:
  1. `` bounds `r` and `J` on `∪_k B(x_k, Δmax)` and assumes `‖Q_k‖ ≤ Qmax` (``), while `` assumes `J` is Lipschitz on the extended level set `L := {y : ∃ x, f(x) ≤ f(x₀) ∧ ‖y - x‖ ≤ Δmax}`. When `Qmax > 1` (e.g., Gaussian or hashing JLT sketches), `x_k + Q_k(B(0, Δ_k))` has radius `Qmax Δ_k`, which need not lie inside `B(x_k, Δmax)` or `L`. In addition, `L` need not be convex when passing from Lipschitzness of `r` and `J` to Lipschitzness of `∇f = Jᵀ r` via the mean-value / segment bound.
  2. `` (line 1063) replaces checks of `Q_k`-full linearity in Algorithm 1 with checks of `Y_k ⊂ B(x_k, Δ_k) ∩ Y_k` and `Λ`-poisedness, and lines 1091–1094 treat this as verifying `Q_k`-full linearity. While poisedness implies `Q_k`-full linearity (`IsPoisedInBall → IsQFullyLinear`), the converse can fail (e.g. a linear model with initial nodes outside `B(x₀, Δ₀)` is already `Q`-fully linear without being poised in the ball).
- **Counterexample**:
  - `Papers.arxiv_2102_12016.exists_isRSDFOGNTrajectory_not_isRSDFOTrajectory` (`RSDFOGNTrajectories.lean`): a 1D affine trajectory (`r = id`) satisfying `IsRSDFOGNTrajectory` that sets `checkModel = true` at `k = 1` despite `m̂₀` already being `Q`-fully linear, violating literal `IsRSDFOTrajectory`.
- **Formalization repair**:
  1. `GaussNewtonModel.lean`, `GaussNewtonFullLinearity.lean`, and `RSDFOGNComplexity.lean` separate the three exact geometric regimes—global Lipschitz `fderiv ℝ r` (`lem_ls_interp_fully_linear`, `cor_rsdfogn_complexity`), local convex domain `Ωdom ⊇ B(x_k, max 1 Qmax * Δ_k)` (`lem_ls_interp_fully_linear_local`, `cor_rsdfogn_complexity_local`), and contractive sketches `‖Q_k‖ ≤ Qmax ≤ 1` under `IsSmoothResidual` alone (`cor_rsdfogn_complexity_of_norm_le_one`)—and prove `IsSmoothResidual.to_isSmoothObjective` using an ambient ball bound `JBall`.
  2. `RSDFOGNTrajectories.lean`, `CertifiedCountingLemmas.lean`, and `CertifiedComplexity.lean` formalize `IsCertifiedRSDFOTrajectory` (requiring only one-way soundness `cert k → IsQFullyLinear`), into which `IsRSDFOGNTrajectory` embeds unconditionally (`IsRSDFOGNTrajectory.to_isCertifiedRSDFOTrajectory`), recovering all Section 3.2 complexity bounds via `rsdfogn_complexity_of_sound`.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2102_12016'
```

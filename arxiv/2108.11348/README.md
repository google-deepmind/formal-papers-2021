# Non-Parametric Quickest Mean Change Detection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuchen Liang and Venugopal V. Veeravalli, *Non-Parametric Quickest Mean Change Detection* (`arXiv:2108.11348v1`, `amain.tex`), proven entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All formalizable definitions, lemmas, theorems, and remarks in Sections II–IV and the Appendix of `arXiv:2108.11348v1` are proved on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Three literal statement discrepancies identified during formalization (unshifted `o(n)` variance growth in Lemma 2.1 / Theorem 2.3, omitted tilt-root and post-change variance/KL hypotheses in Theorem 3.1, and `o(Δ²)` vs `O(Δ²)` pointwise LLR remainder in Section III-B) are accompanied by formal counterexamples under standard Lean axioms and sharp repaired theorems proving all downstream results; see [Formalization Notes](#formalization-notes). Figures 1–4 (`cusum_mct.png`, `mct_non_stat.png`, `scan.png`, `covid.png`) in Section IV are empirical simulation and COVID-19 case-monitoring plots; the theoretical claims in Section IV (`ν = 1` worst-case shift reduction and the scan statistic stopping rule) are formalized.

## Source & Attribution

- **Title**: *Non-Parametric Quickest Mean Change Detection*
- **Author(s)**: Yuchen Liang, Venugopal V. Veeravalli
- **Copyright**: Copyright © 2021 Yuchen Liang, Venugopal V. Veeravalli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.11348 (`arXiv:2108.11348v1`); arXiv eess.SP (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

Root umbrella: `Papers/arxiv_2108_11348.lean` (exports all eight submodules inside `namespace Papers.arxiv_2108_11348`):

1. **`Papers/arxiv_2108_11348/Defs.lean`** — Observation filtration (`obsFiltration`), change-point product probability measures (`preChangeMeasure`, `changePointMeasure`), average run length (`arl`), false alarm rate (`far`), Lorden worst-case delay (`postChangeDelay`, `condDelayEssSup`, `wadd`), feasible stopping rules (`feasibleStoppingTimes`), CuSum statistic and rule (`cusumStat`, `cusumRule`), JS- and WS-boundedness (`IsJSBounded`, `IsWSBounded`), mean-threshold classes (`meanThresholdClass`, `boundedMeanThresholdClass`), Mean-Change Test (`deltaGap`, `mctIncrement`, `mctProcess`, `mctRule`, `mctPartialSum`, `twoSidedExitTime`, `r0Param`, `mctThresholdApprox`, `mctThresholdEq`), and scan statistic (`scanMean`, `scanRule`).
2. **`Papers/arxiv_2108_11348/NonstationaryQCD.lean`** — Lemma 0.1 non-stationary weak law of large numbers (`wlln_non_stat`, `wlln_non_stat_real`, `wlln_uniform_var_shift`), Lemma 2.2 non-stationary WS-bounded false-alarm / ARL lower bound (`molloy_fa_ext`), counterexample showing `sup_{t < n} Var(ln L) = o(n)` can yield `WADD = ⊤` (`molloy_delay_ext_counterexample`), and repaired Lemma 2.1 under uniform post-change LLR variance (`molloy_delay_ext`).
3. **`Papers/arxiv_2108_11348/LaiLowerBound.lean`** — Lai's finite-KL WADD lower bound (`lai_wadd_lower_bound`), repaired Theorem 2.3 establishing simultaneous minimax and maximin asymptotic optimality (`asymp_opt_non_stat`), and joint non-vacuity witness with non-singleton `𝒫₁` (`exists_nonstationaryQCD_witness`).
4. **`Papers/arxiv_2108_11348/KnownPreChange.lean`** — Pre-change CGF (`knownPreCgf`) and exponentially tilted post-change law (`tiltedPostMeasure`), explicit affine CuSum rule (`cusumStat_tiltedPostMeasure_ae_eq`, `cusumRule_tiltedPostMeasure_ae_eq`), strict monotonicity of `κ₀'` and sharp existence/uniqueness of `λ^* > 0` (`strictMonoOn_deriv_cgf_interior`, `exists_deriv_cgf_gt_of_measure_Ioi_pos`, `existsUnique_tilted_param_of_gt`, `existsUnique_tilted_param`), Bregman KL optimality over `ℳ₁` (`klDiv_tiltedPostMeasure`, `tilted_min_klDiv`), WS-boundedness (`isWSBounded_knownPre`), repaired Theorem 3.1 (`known_pre_asymp_opt`, `known_pre_asymp_opt_bounded`), Case 1 counterexamples (`tilted_opt_kl_counterexample_no_root`, `known_pre_literal_counterexample`), and joint witness (`exists_knownPreChange_witness`).
5. **`Papers/arxiv_2108_11348/SmallDeltaApprox.lean`** — Existence and Taylor expansion of `λ^*(Δ) = 2 Δ / σ₀² + O(Δ²)` (`existsUnique_smallDeltaTiltParam`, `smallDeltaTiltParam`, `smallDeltaTiltParam_sub_isBigO`, `smallDeltaTiltParam_sub_isLittleO`, `tendsto_smallDeltaTiltParam_div`), second-order CGF Taylor expansion (`cgf_taylor_zero_isLittleO`, `cgf_taylor_smallDelta_isLittleO`), repaired Section III-B pointwise LLR remainder (`approx_llr_smallDelta_isBigO`, `approx_llr_smallDelta_isLittleO`) with `Exp(1)` counterexample to `o(Δ²)` (`knownPre_approx_llr_oDeltaSq_counterexample`), small-`Δ` KL expansion (`tendsto_klDiv_tiltedPostMeasure_smallDelta`, `klDiv_tiltedPostMeasure_smallDelta_isLittleO`), threshold equivalence and exact MCT rule identification (`mctThresholdApprox_iff`, `cusumRule_smallDeltaApprox_eq_mctRule`), asymptotic small-`Δ` delay rate (`est_opt_delay_smallDelta`, `est_opt_delay_smallDelta_bounded`), and the equal-variance Gaussian CuSum remark (`llr_gaussianReal_ae_volume`, `cusumStat_gaussianReal_ae_eq`, `cusumRule_gaussianReal_ae_eq`).
6. **`Papers/arxiv_2108_11348/MCTFalseAlarm.lean`** — Lemma 0.2 modified Bessel integral (`int_bessel`) and `exp(-z) < z K_1(z)` (`exp_neg_lt_mul_besselK_one`), Lemma 3.2 non-asymptotic and asymptotic MCT pre-change boundary upcrossing bounds (`mct_cross_fa_exp_le`, `mct_cross_fa`, `mct_cross_fa_asymp`), and Theorem 3.3 threshold calibration, Siegmund excursion ARL lower bound, asymptotic FAR control, threshold rate, and closed-form approximation (`mct_threshold_exists`, `arl_mctRule_ge_inv_upcross`, `far_mctRule_le_upcross`, `mct_fa`, `thr_set2`, `thrsh_set_3`).
7. **`Papers/arxiv_2108_11348/MCTDelayLemmas.lean`** — Worst-case `ν = 1` shift-dominance reduction (`postChangeDelay_cusumStoppingTime_le_shift`, `wadd_stationary_cusumRule_eq_arl_one`, `wadd_stationary_mctRule_eq_arl_one`), Lemma 3.4 finite expected MCT post-change stopping time (`sprt_finite_oneSidedExitTime`, `sprt_finite`), and Lemma 3.5 non-stationary Wald lower bound (`walds_non_stat`).
8. **`Papers/arxiv_2108_11348/MCTDelay.lean`** — Non-asymptotic MCT WADD upper bound (`mct_wadd_le`), direct Hoeffding stationary delay lower bound (`mct_wadd_ge_of_stationary_eq`), Theorem 3.6 asymptotic worst-case delay optimality of the MCT (`mct_delay`), and the small-`Δ` matching remark (`mct_delay_remark_smallDelta`).

## Source Correspondence

| Source item (`amain.tex`) | Lines | Lean declaration(s) |
| :--- | :--- | :--- |
| Section II setup (Eqs. (1)–(8)) | 128–199 | `obsFiltration`, `preChangeMeasure`, `changePointMeasure`, `arl`, `far`, `wadd`, `feasibleStoppingTimes`, `cusumStat`, `cusumRule` |
| Definition 2.1 (JS-boundedness) | 202–208 | `IsJSBounded`, `isJSBounded_iff` |
| Definition 2.2 (WS-boundedness) | 212–227 | `IsWSBounded`, `isWSBounded_iff` |
| Lemma 0.1 (Appendix) | 849–870 | `wlln_non_stat`, `wlln_non_stat_real`, `wlln_uniform_var_shift` |
| Lemma 2.1 | 235–246, 872–935 | `molloy_delay_ext_counterexample` (erratum), `molloy_delay_ext` (repaired) |
| Lemma 2.2 | 248–255, 948–985 | `molloy_fa_ext` |
| Theorem 2.3 | 257–264, 987–1022 | `lai_wadd_lower_bound`, `asymp_opt_non_stat`, `exists_nonstationaryQCD_witness` |
| Section III problem (Eqs. (20)–(22)) | 268–291 | `meanThresholdClass`, `boundedMeanThresholdClass`, `deltaGap` |
| Section III-A Theorem 3.1 | 332–415 | `knownPreCgf`, `tiltedPostMeasure`, `existsUnique_tilted_param`, `tilted_min_klDiv`, `isWSBounded_knownPre`, `known_pre_asymp_opt`, `known_pre_asymp_opt_bounded`, `tilted_opt_kl_counterexample_no_root`, `known_pre_literal_counterexample`, `exists_knownPreChange_witness` |
| Section III-B small-`Δ` | 423–468 | `smallDeltaTiltParam`, `smallDeltaTiltParam_sub_isBigO`, `cgf_taylor_zero_isLittleO`, `approx_llr_smallDelta_isBigO`, `knownPre_approx_llr_oDeltaSq_counterexample`, `tendsto_klDiv_tiltedPostMeasure_smallDelta`, `mctThresholdApprox_iff`, `cusumRule_smallDeltaApprox_eq_mctRule`, `est_opt_delay_smallDelta`, `est_opt_delay_smallDelta_bounded` |
| Section III-B Gaussian Remark | 474–476 | `llr_gaussianReal_ae_volume`, `cusumStat_gaussianReal_ae_eq`, `cusumRule_gaussianReal_ae_eq` |
| Lemma 0.2 (Appendix) | 1025–1044 | `integrableOn_exp_neg_add_div`, `int_bessel` |
| Section III-C.1 Lemma 3.2 | 561–599 | `mctUpcrossEvent`, `mct_cross_fa_exp_le`, `mct_cross_fa`, `mct_cross_fa_asymp` |
| Section III-C.1 Theorem 3.3 & Remark | 606–678 | `mct_threshold_exists`, `arl_mctRule_ge_inv_upcross`, `far_mctRule_le_upcross`, `mct_fa`, `thr_set2`, `thrsh_set_3` |
| Section III-C.2 Lemma 3.4 | 683–686, 1046–1072 | `oneSidedExitTime`, `sprt_finite_oneSidedExitTime`, `sprt_finite` |
| Section III-C.2 Lemma 3.5 | 688–694, 1074–1089 | `walds_non_stat` |
| Section III-C.2 Theorem 3.6 & Remark | 697–758 | `mct_wadd_le`, `mct_wadd_ge_of_stationary_eq`, `mct_delay`, `mct_delay_remark_smallDelta` |
| Section IV `ν = 1` shift reduction & scan statistic (Eq. (67)) | 781, 807–815 | `wadd_stationary_cusumRule_eq_arl_one`, `wadd_stationary_mctRule_eq_arl_one`, `scanMean`, `scanRule` |

## Formalization Notes

This document records verified statement discrepancies identified during the Lean 4 formalization of Yuchen Liang and Venugopal V. Veeravalli, *Non-Parametric Quickest Mean Change Detection* (`arXiv:2108.11348v1`, `amain.tex`), together with the compiling counterexamples and sharp repaired formulations proved under standard Lean axioms in `Papers/arxiv_2108_11348/`.

### 1. Lemma 2.1 and Theorem 2.3: Unshifted `o(n)` Variance Growth Hypothesis (`amain.tex:235–264`)

- **Compiled claim (`amain.tex:237–245, 257–264`)**: Lemma 2.1 assumes WS-boundedness `(𝒫₀, 𝒫₁)` by `(tP₀, tP₁)` together with the prefix variance growth rate
  `sup_{1 ≤ t ≤ n} Var^{P_{1,t}}(ln L^{tP₀, tP₁}(X_t)) = o(n)` as `n → ∞`, and concludes `WADD^{P₀, P₁}(τ(Λ^{tP₀, tP₁}, b)) ≤ (1 + o(1)) b / D(tP₁ ‖ tP₀)` as `b → ∞`. Theorem 2.3 invokes Lemma 2.1 under the same hypothesis.
- **Discrepancy**: Because Lorden's `WADD` takes a supremum over all change-points `ν ≥ 1`, an unshifted growth bound `o(n)` indexed from `t = 1` places no uniform control on the conditional variances `Var^{P_{1,t}}(ln L)` for `t ≥ ν` when `ν` is chosen arbitrarily large relative to the block length `n_c` in the proof.
- **Formal counterexample**: `Papers.arxiv_2108_11348.molloy_delay_ext_counterexample` (`Papers/arxiv_2108_11348/NonstationaryQCD.lean`) constructs `tP₀ = gaussianReal 0 1`, `tP₁ = gaussianReal 1 1`, `𝒫₀ = {tP₀}`, and an explicit sequence `P₁ : ℕ → Measure ℝ` with `𝒫₁ = Set.range P₁ ∪ {tP₁}` satisfying `IsWSBounded 𝒫₀ 𝒫₁ tP₀ tP₁`, `tP₀ ≪ tP₁`, `0 < D(tP₁ ‖ tP₀) < ∞`, `MemLp (llr tP₁ tP₀) 2 (P₁ t)` for all `t`, and `(⨆ t : Fin n, variance (llr tP₁ tP₀) (P₁ t)) / n → 0` (in fact `Var(P₁ t) = O(√t)`), yet `wadd P₀ P₁ (cusumRule tP₀ tP₁ b) = ⊤` for every threshold `b > 0`.
- **Sharp repair**: Replacing the `o(n)` prefix variance bound with a uniform post-change LLR variance bound `∃ V : ℝ, ∀ P₁ ∈ 𝒫₁, MemLp (llr tP₁ tP₀) 2 P₁ ∧ variance (llr tP₁ tP₀) P₁ ≤ V` yields the delay upper bound in `Papers.arxiv_2108_11348.molloy_delay_ext` (`NonstationaryQCD.lean`) and simultaneous asymptotic minimax and maximin optimality in `Papers.arxiv_2108_11348.asymp_opt_non_stat` (`LaiLowerBound.lean`). Joint satisfiability on non-singleton `𝒫₁` is verified by `Papers.arxiv_2108_11348.exists_nonstationaryQCD_witness`.

### 2. Theorem 3.1: Tilt-Root Existence and Unbounded Post-Change Class `ℳ₁` (`amain.tex:339–412`)

Two separate hypotheses are omitted or too broad in the compiled statement of Theorem 3.1:

#### 2.1 Existence of `λ^*` Solving `κ₀'(λ^*) = η` (`amain.tex:345–349`)

- **Compiled claim**: Theorem 3.1 assumes `P₀` has Lebesgue density `p₀` (and `μ₀ < η`, with bounded `p₀` used in the proof), and defines `λ^*` by `κ₀'(λ^*) = η`.
- **Discrepancy**: Even when `P₀` has bounded density, compact support in `[0, 1]`, everywhere finite CGF (`integrableExpSet id P₀ = Set.univ`), mean `μ₀ < η`, and positive variance, no solution `λ^*` exists if `P₀` places zero mass above `η` (since `sup_λ κ₀'(λ) = ess sup_{P₀} X ≤ η`).
- **Formal counterexample**: `Papers.arxiv_2108_11348.tilted_opt_kl_counterexample_no_root` (`Papers/arxiv_2108_11348/KnownPreChange.lean`) takes `P₀ = Unif([0, 1/2])` and `η = 1` (`μ₀ = 1/4 < 1`), showing `deriv (cgf id P₀) lam ≠ 1` for all `lam ∈ ℝ`.
- **Sharp repair**: Adding `Set.Ici 0 ⊆ interior (integrableExpSet id P₀)` and `0 < P₀ (Set.Ioi η)` (or `∃ u > 0, u ∈ interior (integrableExpSet id P₀) ∧ η ≤ deriv (cgf id P₀) u` together with `0 < variance id P₀`) gives unique existence of `λ^* > 0` in `Papers.arxiv_2108_11348.existsUnique_tilted_param` and `Papers.arxiv_2108_11348.existsUnique_tilted_param_of_gt`.

#### 2.2 WS-Boundedness and Finite Delay Over Literal `ℳ₁` (`amain.tex:276–279, 340, 357`)

- **Compiled claim**: Theorem 3.1 asserts asymptotic minimax optimality of the tilted CuSum test `τ(Λ^{P₀, tP₁}, |ln α|)` over `{P₀} × ℳ₁`, where `ℳ₁ = {P : 𝔼^P[X] ≥ η > μ₀}`.
- **Discrepancy**: First, `ℳ₁` contains distributions not absolutely continuous with respect to `P₀` (such as `Measure.dirac η`), for which `D(P ‖ P₀) = ∞`, violating WS-boundedness. Second, even among distributions in `ℳ₁` that have Lebesgue densities, finite KL divergence relative to `P₀`, and finite second moments, unbounded post-change variances across `t → ∞` allow non-stationary sequences with `WADD = ∞` at every threshold `b > 0`.
- **Formal counterexample**: `Papers.arxiv_2108_11348.known_pre_literal_counterexample` (`Papers/arxiv_2108_11348/KnownPreChange.lean`) takes `P₀ = gaussianReal 0 1` and `η = 1` (`λ^* = 1`, `tP₁ = gaussianReal 1 1`), proving both `¬ IsWSBounded {P₀} (meanThresholdClass 1) P₀ tP₁` and the existence of a non-stationary sequence `P₁ : ℕ → Measure ℝ` of finite-KL, `L²`, Lebesgue-density measures in `meanThresholdClass 1` with `wadd (fun _ ↦ P₀) P₁ (cusumRule P₀ tP₁ b) = ⊤` for every `b > 0`.
- **Sharp repair**: Restricting to `{P₁ ∈ meanThresholdClass η | klDiv P₁ P₀ ≠ ⊤ ∧ MemLp id 2 P₁ ∧ variance id P₁ ≤ V}` (with `variance id tP₁ ≤ V`) gives `Papers.arxiv_2108_11348.known_pre_asymp_opt`, and on `[0, 1]`-bounded laws `{P₁ ∈ boundedMeanThresholdClass η | klDiv P₁ P₀ ≠ ⊤}` (where `L²` and `Var ≤ 1/4` hold automatically) gives `Papers.arxiv_2108_11348.known_pre_asymp_opt_bounded`. Joint satisfiability is verified by `Papers.arxiv_2108_11348.exists_knownPreChange_witness`.

### 3. Section III-B: Remainder Order in Small-`Δ` Pointwise LLR Approximation (`amain.tex:437–441`)

- **Compiled claim (`amain.tex:438–440`)**: Substituting `λ^* = 2 Δ / σ₀² + o(Δ)` and `κ₀(λ^*) = μ₀ λ^* + (σ₀² / 2)(λ^*)² + o((λ^*)²)` into `λ^* X_t - κ₀(λ^*)`, line 440 writes
  `λ^* X_t - κ₀(λ^*) = (2 Δ / σ₀²)(X_t - (μ₀ + η)/2) + o(Δ²)`.
- **Discrepancy**: In `λ^*(X_t - μ₀)`, the error term `(λ^* - 2 Δ / σ₀²)(X_t - μ₀)` is of order `Θ(Δ²)` whenever `κ₀'''(0) ≠ 0` and `X_t ≠ μ₀`, so the pointwise remainder is `O(Δ²)` (hence `o(Δ)`), not `o(Δ²)`. (The subsequent KL-divergence expansion `D(tP₁ ‖ P₀) = 2 Δ² / σ₀² + o(Δ²)` in Eq. (38) at `amain.tex:444–446` remains valid as `o(Δ²)`.)
- **Formal counterexample**: `Papers.arxiv_2108_11348.knownPre_approx_llr_oDeltaSq_counterexample` (`Papers/arxiv_2108_11348/SmallDeltaApprox.lean`) uses the unit exponential distribution `P₀ = ProbabilityTheory.expMeasure 1` (`μ₀ = 1`, `σ₀² = 1`, `λ^*(Δ) = 2 Δ / (1 + 2 Δ)`) at `x = 2`, proving that `error(Δ) / Δ² → -4 ≠ 0` as `Δ → 0+` and hence refuting `o(Δ²)`.
- **Sharp repair**: `Papers.arxiv_2108_11348.approx_llr_smallDelta_isBigO` and `approx_llr_smallDelta_isLittleO` prove the true `O(Δ²)` and `o(Δ)` pointwise remainder rates for every `x : ℝ`.

### 4. Lemma 3.5: Uniform `L¹` Bound in Non-Stationary Wald Inequality (`amain.tex:688–694`)

- **Compiled claim (`amain.tex:688–694`)**: Lemma 3.5 states that for independent variables `Z_t ~ P_t` with `𝔼^{P_t}[Z_t] ≥ Δ` and a stopping time `T` with `𝔼[T] < ∞`, `𝔼[∑_{t=1}^T Z_t] ≥ 𝔼[T] Δ`, decomposing `Z_t = Z_t^+ - Z_t^-` and subtracting the two expectations.
- **Clarification**: Without a uniform `L¹` bound `∃ C : ℝ, ∀ k, ∫ ω, |Z k ω| ∂P ≤ C` (or uniform integrability), `𝔼[∑_{t=1}^T Z_t^+]` and `𝔼[∑_{t=1}^T Z_t^-]` can both diverge to `+∞`, making the subtraction `∞ - ∞` ill-defined even when `𝔼[T] < ∞`. In the paper's application (Theorem 3.6), `Z_t ∈ [-1, 1]` holds by Section III-C's `[0, 1]` standing support assumption, so this uniform `L¹` bound is satisfied automatically. `Papers.arxiv_2108_11348.walds_non_stat` (`Papers/arxiv_2108_11348/MCTDelayLemmas.lean`) makes `∃ C : ℝ, ∀ k, ∫ ω, |Z k ω| ∂P ≤ C` explicit.

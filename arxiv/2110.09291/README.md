# Reconfigurable Intelligent Surface-Enhanced OFDM Communications via Delay Adjustable Metasurface

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical system model, optimization algorithms, and theoretical rate and coherent-superposition results from Jiancheng An, Chao Xu, Derrick Wing Kwan Ng, Chau Yuen, Lu Gan, and Lajos Hanzo, *"Reconfigurable Intelligent Surface-Enhanced OFDM Communications via Delay Adjustable Metasurface"* (`arXiv:2110.09291v1`).

## Formalization Notes

The notes below record verified mathematical and editorial discrepancies identified while formalizing Jiancheng An, Chao Xu, Derrick Wing Kwan Ng, Chau Yuen, Lu Gan, and Lajos Hanzo, *"Reconfigurable Intelligent Surface-Enhanced OFDM Communications via Delay Adjustable Metasurface"* (`arXiv:2110.09291v1`, `bare_jrnl_comsoc.tex`).

1. **Constraint cross-reference typo in Problem `(P2)` (`bare_jrnl_comsoc.tex`, Section IV-A, Eq. `(10b)`, line 132)**
   - **Source text**: Eq. `(10b)` states the constraints of `(P2)` as `s.t. (13a), (13b)` (hardcoding the uncompiled source labels of Problem `(P1)`, compiled as Eqs. `(9a)`–`(9f)`), where the first reference points to the objective function `(9a)` of `(P1)` rather than a constraint.
   - **Correction & formalization**: The intended transmit power constraints of `(P1)` are Eqs. `(9b)` and `(9c)` (`∑_{n=0}^{N-1} p_n ≤ P` and `0 ≤ p_n` for all `n ∈ {0, ..., N - 1}`), formalized as `PowerFeasible P p` in [`SystemModel.lean`](Papers/arxiv_2110_09291/SystemModel.lean) and used in `isMaxOn_achievableRate_waterfilling` in [`WaterfillingAndSDR.lean`](Papers/arxiv_2110_09291/WaterfillingAndSDR.lean).

2. **Non-universality of no-DAM lower-bound claim for Strongest Tap Alignment (`bare_jrnl_comsoc.tex`, Section V-A, line 223)**
   - **Source text**: Comparing STA (`Algorithm 2`, Eqs. `(20)`–`(22)`) with the no-DAM strongest-sum-tap baseline (`l̃ = argmax_l |∑_{k,m} |h_{k,m}(l)||²`, `τ̄ = 0`), Section V-A states that the no-DAM baseline *"serves as a lower bound of our STA method due to the fact that the sum of the maximum is greater than the maximum of the sum"*.
   - **Correction & formalization**: While the scalar peak-tap inequality `max_l (∑_{k,m} |h_{k,m}(l)|)² ≤ (∑_{k,m} max_l |h_{k,m}(l)|)²` holds (`norm_sum_norm_le_sum_max_sq` in [`StrongestTapAlignment.lean`](Papers/arxiv_2110_09291/StrongestTapAlignment.lean)), the delay-domain objective Eq. `(19a)` sums squared magnitudes over all `N` taps (`‖g̃‖₂²`). Shifting channels relative to one another to align their strongest taps can separate secondary multipath taps that added constructively when `τ̄ = 0` (and restricting `l_{k,m}` to `ℒ_k` can exclude taps when `τ̄'_k < l̂_max`).
   - **Formal counterexample**: In [`StrongestTapAlignment.lean`](Papers/arxiv_2110_09291/StrongestTapAlignment.lean) (`counterL`, `counterH`, `counterH_sta_energy`, `counterH_noDam_energy`, `not_noDam_le_sta_energy`), for `K = 2, M = 1, N = 4, N_CP = 4, τ̄_max = 4` with `h_{0,0} = [10, 9]` and `h_{1,0} = [9, 10]`, the no-DAM baseline yields `g̃^{noDAM} = [19, 19, 0, 0]` with delay-domain energy `722`, whereas STA selects `τ̄^o = [1, 0]` and yields `g̃^{STA} = [9, 20, 9, 0]` with strictly smaller delay-domain energy `562 < 722` (and CFR energy `2248 < 2888` in `not_noDam_le_sta_cfr_energy`).

3. **Asymptotic vs. finite-`M` equality in Lemma 2 (`bare_jrnl_comsoc.tex`, Section V-B, Eq. `(25)`)**
   - **Source text**: Lemma 2 writes `𝔼(R) = (N / (N + N_CP)) log₂(1 + (π M² (∑_{k=1}^K ρ_k)² + (4 - π) M ∑_{k=1}^K ρ_k²) P / (4 N Γ σ²))` *"As M → ∞"*.
   - **Correction & formalization**: Because `u ↦ log₂(1 + c u)` is strictly concave on `(0, ∞)` and `d_M = ∑_{k=1}^K ∑_{m=1}^M |h_{k,m}|` has strictly positive variance `((4 - π) / 4) M ∑_{k=1}^K ρ_k² > 0` for every finite `M ≥ 1` (`K ≥ 1`, `ρ_k > 0`), Jensen's inequality yields a strict inequality `𝔼(R_M) < R_Lemma2(M)` at every finite `M ≥ 1` (`integral_instFlatRate_lt_lemma2ClosedFormRate` in [`ErgodicRate.lean`](Papers/arxiv_2110_09291/ErgodicRate.lean)), while the difference `𝔼(R_M) - R_Lemma2(M)` converges to `0` as `M → ∞` (`tendsto_integral_instFlatRate_sub_lemma2ClosedFormRate`).

4. **Leading-term approximation in square RIS array delay tolerance (`bare_jrnl_comsoc.tex`, Section V-B, lines 256–262)**
   - **Source text**: From `2√2 (√M - 1) d < c / (2 f_s)`, the text deduces `M < (c / (4√2 f_s d) + 1)² ≈ c² / (32 f_s² d²)` and reports `M_max = 450` at `f_c = 3 GHz`, `f_s = 50 MHz`, and `d = λ/2 = 0.05 m`.
   - **Clarification & formalization**: Dropping `+ 1` yields the leading-term estimate `c² / (32 f_s² d²) = 450`, whereas the exact equivalence `2√2 (√M - 1) d < c / (2 f_s) ↔ M < (c / (4√2 f_s d) + 1)²` (`squareRIS_delayTolerance_iff` in [`CoherentSuperposition.lean`](Papers/arxiv_2110_09291/CoherentSuperposition.lean)) evaluates to `M < (15√2 + 1)² = 451 + 30√2 ∈ (493, 494)` (`squareRIS_delayTolerance_example`), so `M = 450` (and every integer `M ≤ 493`) satisfies the delay-spread condition.

5. **Unit-modulus normalization and Gaussian randomization (`bare_jrnl_comsoc.tex`, Section IV-B, lines 196–198)**
   - **Source text**: Section IV-B (lines 196–198) generates candidate reflection vectors via `φ_q = U diag(Λ^{1/2}) δ` with `δ ~ 𝒞𝒩(0, I_{KM})` and selects the candidate maximizing Eq. `(16a)` subject to Eq. `(9d)` (`|φ_{q,i}| = 1`).
   - **Clarification & formalization**: Modeling `δ ~ 𝒞𝒩(0, I)` via Bochner integration against `TauCeti.Probability.properComplexGaussianMeasure 0 1`, the unnormalized Gaussian vector `v = U diag(Λ^{1/2}) δ` satisfies `𝔼[v vᴴ] = Ψ^o` and `𝔼[vᴴ R v] = tr(R Ψ^o)` (`gaussianRandomization_entrywise_expectation` and `gaussianRandomization_quadForm_expectation` in [`WaterfillingAndSDR.lean`](Papers/arxiv_2110_09291/WaterfillingAndSDR.lean)), whereas satisfying the deterministic unit-modulus constraint Eq. `(9d)` requires elementwise modulus normalization `φ_{q,i} / |φ_{q,i}|` (`unitModulusNormalize`, `norm_unitModulusNormalize`).

6. **Explicit non-degeneracy and delay-margin hypotheses (`bare_jrnl_comsoc.tex`, Sections IV-A, V-A, V-B)**
   - **Water-filling (`(P2)`, Section IV-A, Eq. `(11)`)**: Theorems `existsUnique_waterfillingThreshold`, `isMaxOn_achievableRate_waterfilling`, and `eq_of_isMaxOn_achievableRate_waterfilling` in [`WaterfillingAndSDR.lean`](Papers/arxiv_2110_09291/WaterfillingAndSDR.lean) explicitly assume `∀ n, subcarrierCFR L h φ τ n ≠ 0` (`d_n ≠ 0`), which is implicitly assumed in `Γ σ² / |d_n|²` (without it, division by `0` in Lean would allocate positive power to dead subcarriers).
   - **STA feasible tap scope (Section V-A, Eq. `(21)`)**: Theorems in [`StrongestTapAlignment.lean`](Papers/arxiv_2110_09291/StrongestTapAlignment.lean) explicitly require `(feasibleTapScope τMax Ncp L (maxStrongestTap h hL) k).Nonempty`, equivalently `l̂_max - τ̄'_k < L_k` (`feasibleTapScope_nonempty_iff`).
   - **Lemma 1 delay margin (Section V-B, lines 244–255)**: `lemma1Delay_feasible` and `lemma1_coherent_superposition` in [`CoherentSuperposition.lean`](Papers/arxiv_2110_09291/CoherentSuperposition.lean) state the sharp delay-range hypothesis `∀ k, Finset.univ.sup tap - tap k ≤ τMax` (`L_K - L_k ≤ τ̄_max`), matching Eq. `(9e)`.

## Source & Attribution

- **Title**: *Reconfigurable Intelligent Surface-Enhanced OFDM Communications via Delay Adjustable Metasurface*
- **Author(s)**: Jiancheng An, Chao Xu, Derrick Wing Kwan Ng, Chau Yuen, Lu Gan, Lajos Hanzo
- **Copyright**: Copyright © 2021 Jiancheng An, Chao Xu, Derrick Wing Kwan Ng, Chau Yuen, Lu Gan, Lajos Hanzo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.09291 (`arXiv:2110.09291v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

All declarations live in `namespace Papers.arxiv_2110_09291` across the modules in [`Papers/arxiv_2110_09291/`](Papers/arxiv_2110_09291/):

- [`SystemModel.lean`](Papers/arxiv_2110_09291/SystemModel.lean) (Sections II–III, Eqs. `(1)`–`(9f)`): Discrete linear convolution (`linearConv`), DAM element impulse response (`damFilter`), zero-padded CIRs (`zeroPad`), unitary cyclic shift matrices (`cyclicShiftMatrix`), unnormalized `N × N` DFT matrix (`dftMatrix`) and Parseval scaling (`sum_norm_sq_dftMatrix_mulVec`), composite RIS and superimposed CIRs (`compositeElementCIR`, `risCompositeCIR`, `compositeCIR`) with Kronecker-product and block-shift matrix factorizations, subcarrier channel frequency response (`subcarrierCFR`), achievable OFDM rate (`achievableRate`), and feasibility predicates for joint problem `(P1)` (`PowerFeasible`, `ReflectionFeasible`, `DelayFeasible`, `ProblemP1Feasible`).
- [`WaterfillingAndSDR.lean`](Papers/arxiv_2110_09291/WaterfillingAndSDR.lean) (Section IV, Eqs. `(10a)`–`(18b)`, Algorithm 1):
  - Optimal water-filling power allocation `(P2)` (`subcarrierWaterfillingAlloc`), existence and uniqueness of the positive cut-off threshold (`existsUnique_waterfillingThreshold`), and global optimality/uniqueness (`isMaxOn_achievableRate_waterfilling`, `eq_of_isMaxOn_achievableRate_waterfilling`).
  - Jensen upper bound Eq. `(13)` (`achievableRate_le_jensenUpperBound`) and equivalence with `(P3-UB)` (`isMaxOn_jensenRateUpperBound_iff_weightedCFRObj`).
  - Matrix quadratic form `(P4-E)` (`sdrSystemMatrix`, `weightedCFRObj_eq_quadForm`), semidefinite relaxation `(P4-SDR)` (`SDRFeasible`, `weightedCFRObj_le_sdrObj`, `weightedCFRObj_le_sSup_sdrObj`), exactness when `rank(Ψ^o) ≤ 1` (`rankOne_sdr_tight`), Gaussian randomization covariance and quadratic-form expectation identities (`gaussianRandomization_entrywise_expectation`, `gaussianRandomization_quadForm_expectation`), and unit-modulus normalization (`unitModulusNormalize`).
  - Finite delay search `(P5)` (`DelaySearchSpace`, `exists_isMaxOn_delaySearchSpace`) and single-iteration feasibility/monotonicity of Algorithm 1 (`ao_step_feasible_and_monotone`).
- [`StrongestTapAlignment.lean`](Papers/arxiv_2110_09291/StrongestTapAlignment.lean) (Section V-A, Eqs. `(19a)`–`(22)`, Algorithm 2):
  - Delay-domain energy equivalence `(P6)` via Parseval (`sum_norm_sq_subcarrierCFR_eq_mul_delayDomainEnergy`).
  - Unconstrained strongest taps (`unconstrainedStrongestTap`), CP-constrained feasible tap scopes (`feasibleTapScope`), scoped strongest taps (`scopedStrongestTap`), and STA reflection/delay assignments (`staReflection`, `staDelay`).
  - Unit-modulus and cyclic-prefix feasibility (`reflectionFeasible_staReflection`, `delayFeasible_staDelay`), constructive in-phase superposition at tap `l̃_max` (`compositeCIR_sta_aligned_tap`), and delay-domain energy lower bound (`delayDomainEnergy_sta_ge_aligned_sq`).
  - Scalar "sum of maxima ≥ maximum of sum" inequalities (`norm_sum_norm_le_sum_max_sq`, `sum_norm_le_scoped_sq`) and an explicit two-RIS counterexample (`counterH`, `not_noDam_le_sta_energy`) showing why the full multi-tap delay-domain energy under no-DAM does not universally lower-bound STA.
- [`CoherentSuperposition.lean`](Papers/arxiv_2110_09291/CoherentSuperposition.lean) (Section V-B Lemma 1, Eqs. `(23)`–`(24)`, lines 256–263, and Section VI-D `p_decay = η^{τ̄}`):
  - Single-RIS one-tap CFR (`singleRISOneTapCFR_eq`), subcarrier-dependent alignment ratio `κ_{n,k}` (`alignmentRatio_eq`), and characterization that `κ_{n,k}` is subcarrier-independent if and only if all taps coincide (`alignmentRatio_indep_iff_tap_eq`).
  - **Lemma 1** (`lemma1_coherent_superposition`, `subcarrierCFR_oneTap_norm_le_sum_amp`): proof that `φ_k = e^{-j ∠h_k}` and `τ̄_k = L_K - L_k` achieve perfect frequency-flat coherent superposition `‖d_n‖ = ∑_{k=1}^K |h_k|` simultaneously on all `N` subcarriers, attaining the global upper bound.
  - Square RIS array delay tolerance equivalence (`squareRIS_delayTolerance_iff`) and the `f_c = 3 GHz, f_s = 50 MHz, d = λ/2` numerical instantiation (`squareRIS_delayTolerance_example`, `M_max = 450` vs. exact upper threshold `451 + 30√2 ∈ (493, 494)`).
  - Three-RIS `N = 256` example from Fig. 2 (`fig2_dam_coherent_superposition`, `fig2_noDAM_alignedAtZero_subcarrier128`) and practical DAM exponential power decay `η^{τ̄}` (`damDecayFactor`, `lemma1_subcarrierCFR_attenuated_eq`, `fig2_attenuated_eta_four_fifths`).
- [`ErgodicRate.lean`](Papers/arxiv_2110_09291/ErgodicRate.lean) (Section V-B Lemma 2, Eqs. `(25)`–`(28)`):
  - Transfer from `h_{k,m} ~ 𝒞𝒩(0, ρ_k²)` to Rayleigh magnitudes `|h_{k,m}| ~ Rayleigh(ρ_k / √2)` (`hasLaw_norm_eval_properComplexGaussianMeasure`) with exact mean `(√π / 2) ρ_k`, second moment `ρ_k²`, and variance `((4 - π) / 4) ρ_k²`.
  - Equal power allocation optimality `p_n = P / N` on frequency-flat aligned CFRs (`achievableRate_equalPowerAlloc_of_flatCFR`, `equalPowerAlloc_isMaxOn_flatCFR`).
  - Exact finite-`M` moments of `d_M = ∑_{k=1}^K ∑_{m=1}^M |h_{k,m}|` (`integral_coherentAmplitudeSum`, `variance_coherentAmplitudeSum`, `integral_sq_coherentAmplitudeSum`).
  - **Lemma 2** (`lemma2ClosedFormRate`): strict finite-`M` Jensen inequality `𝔼[R_M] < R_Lemma2(M)` for every finite `M ≥ 1` (`integral_instFlatRate_lt_lemma2ClosedFormRate`) and asymptotic convergence `𝔼[R_M] - R_Lemma2(M) → 0` as `M → ∞` (`tendsto_integral_instFlatRate_sub_lemma2ClosedFormRate`).

## Scope

- **Scope**: Formalizes all mathematical definitions, optimization problems `(P1)`–`(P6)`, Algorithms 1–2, Lemmas 1–2, the square-array delay tolerance analysis, the three-RIS numerical example, and the Section VI-D exponential DAM power-decay model from `arXiv:2110.09291v1`. Empirical Monte Carlo simulation plots in Section VI (`Figs. 5–11`) are outside the theorem scope.
- **Axioms**: Every declaration is proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`). See `## Formalization Notes` for verified mathematical clarifications in the source preprint.

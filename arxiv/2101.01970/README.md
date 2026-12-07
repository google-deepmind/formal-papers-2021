# Moment-Driven Predictive Control of Mean-Field Collective Dynamics (`arXiv:2101.01970v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giacomo Albi, Michael Herty, Dante Kalise, and Chiara Segala, *"Moment-Driven Predictive Control of Mean-Field Collective Dynamics"* (`arXiv:2101.01970v2`, SIAM J. Control Optim. 2022, DOI: `https://doi.org/10.1137/21m1391559`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Moment-Driven Predictive Control of Mean-Field Collective Dynamics*
- **Author(s)**: Giacomo Albi, Michael Herty, Dante Kalise, Chiara Segala
- **Copyright**: Copyright © 2022 Giacomo Albi, Michael Herty, Dante Kalise, Chiara Segala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.01970 (`arXiv:2101.01970v2`); DOI: https://doi.org/10.1137/21m1391559; SIAM Journal on Control and Optimization
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, analytical results, discretization properties, and formalization-note counterexamples are exported under `namespace Papers.arxiv_2101_01970` by [Papers/arxiv_2101_01970.lean](Papers/arxiv_2101_01970/) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero open-conjecture hypotheses.

- **Formalized mathematical scope**:
  - **Interaction kernels & non-trivial regimes** ([InteractionKernels.lean](Papers/arxiv_2101_01970/InteractionKernels.lean)): Cucker–Smale (`cuckerSmaleKernel`), Hegselmann–Krause (`hegselmannKrauseKernel`), and power-law aggregation (`aggregationKernel`) kernels on `EuclideanSpace ℝ (Fin d)`, global Lipschitz bounds, `Set.Icc` range bounds, multi-cluster equilibria, and center-of-mass conservation.
  - **Measures, moments & continuity calculus** ([MeasureMoments.lean](Papers/arxiv_2101_01970/MeasureMoments.lean), [ContinuityMoments.lean](Papers/arxiv_2101_01970/ContinuityMoments.lean)): compact ball support (`IsSupportedInBall`), first/second moments, variance, joint covariance/correlation, conditional first moments via `Measure.condKernel`, empirical particle measures (`TauCeti.Probability.empiricalMeasureOfFintype`), Liouville differentiation, and continuity-equation (`TauCeti.IsContinuityEquation`) moment ODEs.
  - **Finite-agent Riccati reduction & mean-field limit** ([RiccatiReduction.lean](Papers/arxiv_2101_01970/RiccatiReduction.lean), [MicroscopicControl.lean](Papers/arxiv_2101_01970/MicroscopicControl.lean)): consensus Laplacian linearization, matrix Differential Riccati Equations (`IsMatrixRiccatiSol`), closed-form finite-$N$ solutions (`scaledRiccatiKd`, `unscaledRiccatiKd`, `unscaledRiccatiKo`, `riccatiMatrixSol`) with unconditional existence (`isScaledRiccatiPairSol_scaledRiccati`, `isUnscaledRiccatiPairSol_unscaledRiccati`, `isMatrixRiccatiSol_riccatiMatrixSol`, `isSecondOrderMatrixRiccatiSol_fromBlocks_riccatiMatrixSol`) and backward uniqueness forcing any solution of `IsMatrixRiccatiSol` into the symmetric ansatz form (`IsMatrixRiccatiSol.eqOn`, `IsMatrixRiccatiSol.isSymm_on`, `IsMatrixRiccatiSol.eqOn_riccatiAnsatzMatrix`, `IsMatrixRiccatiSol.eqOn_entry_ansatz`, `IsScaledRiccatiPairSol.eqOn`, `IsUnscaledRiccatiPairSol.eqOn`, `IsSecondOrderMatrixRiccatiSol.eqOn`), hyperbolic weighted-sum profile (`riccatiSumProfile`), $N \to \infty$ limit (`IsMeanFieldRiccatiSol`, `meanFieldKd`, `meanFieldKo`), variance envelope integrands (`riccatiBeta`, `riccatiEnvelopeBPlus`/`Minus`, `inexactEnvelopeBPlus`/`Minus`, `closedLoopFactorC`), and the repaired second-order block DRE (`IsSecondOrderMatrixRiccatiSol`).
  - **Mean-field PDEs & bilateral moment/variance bounds** ([MeanFieldSystems.lean](Papers/arxiv_2101_01970/MeanFieldSystems.lean), [VarianceBounds.lean](Papers/arxiv_2101_01970/VarianceBounds.lean), [ClosedLoopBounds.lean](Papers/arxiv_2101_01970/ClosedLoopBounds.lean)): open-loop, inexact open-loop, closed-loop, and second-order kinetic continuity equations with empirical particle realizations, Lemma 3.1 / Proposition 3.2 open-loop bounds, Remark 3.2 inexact open-loop bounds, Lemma 3.3 / Proposition 3.4 closed-loop bounds, and Section 5.2 kinetic second-order velocity variance bounds using Petrovitsch differential comparison ([PetrovitschComparison.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/PetrovitschComparison.lean)).
  - **Hyperbolic decay, comparisons & Cucker–Smale verification** ([ConsensusDynamics.lean](Papers/arxiv_2101_01970/ConsensusDynamics.lean)): closed-form `cosh`-ratio first-moment decay, closed-loop vs. open-loop/inexact variance envelope domination, and end-to-end Cucker–Smale attractive and attraction–repulsion trajectories.
  - **Moment-Driven Predictive Control & MFMC scheme** ([MonteCarloScheme.lean](Papers/arxiv_2101_01970/MonteCarloScheme.lean), [PredictiveControl.lean](Papers/arxiv_2101_01970/PredictiveControl.lean)): joint continuity of `mdpcVarianceGap`, `mdpcInexactVarianceGap`, and `mdpcMeanDeviation`; uniform positive dwell times and finite-step termination for Algorithm 4.1 (`MdPC(σ²)`) and Algorithm 4.2 (`MdPC(m₁, σ²)`); MFMC particle subsampling/control equivalence; and Remark 4.1 continuous-time diagonal reset recovery.
- **Boundary of empirical/computational content**: The paper's 4 parameter/cost tables (`Tables 5.1–5.4`, `AHKS21.tex` lines 730, 787, 854, 913), conceptual control-loop flowchart (`Figure 1.1`, line 73), and 8 numerical simulation plots (`Figures 3.1–3.2` and `5.1–5.6`, lines 497, 584, 758, 780, 825, 842, 888, 905) are computational illustrations rather than deductive theorems and are not executed as numeric PDE solves; instead, the discrete MFMC scheme, discrete cost, second-order kinetic moment/variance bounds, and analytical Cucker–Smale theorems from Section 5 are proved.

## Module Architecture

| File | Contents & Paper Correspondence |
| :--- | :--- |
| [Papers/arxiv_2101_01970.lean](Papers/arxiv_2101_01970/) | Root aggregator importing all 11 modules |
| [InteractionKernels.lean](Papers/arxiv_2101_01970/InteractionKernels.lean) | Cucker–Smale, Hegselmann–Krause, and aggregation kernels (Eq. (3.19), Sec. 5) |
| [MeasureMoments.lean](Papers/arxiv_2101_01970/MeasureMoments.lean) | Compact ball support, moments, correlation, disintegration, nonlocal drift (Sec. 3, 5.2) |
| [ContinuityMoments.lean](Papers/arxiv_2101_01970/ContinuityMoments.lean) | Empirical measures, Liouville identity, `IsContinuityEquation` moment ODEs |
| [RiccatiReduction.lean](Papers/arxiv_2101_01970/RiccatiReduction.lean) | Linearized DRE, finite-$N$ Riccati existence/uniqueness & ansatz reduction, `riccatiSumProfile`, second-order DRE (Sec. 2.1, Prop. 2.1, Rem. 2.1) |
| [MicroscopicControl.lean](Papers/arxiv_2101_01970/MicroscopicControl.lean) | Microscopic ODE trajectories, `N → ∞` Riccati limit, variance envelopes (Sec. 2.2, 3) |
| [MonteCarloScheme.lean](Papers/arxiv_2101_01970/MonteCarloScheme.lean) | MFMC subsampling discretization, Section 4/5 control laws, sign-convention repair, discrete cost (Sec. 4–5) |
| [MeanFieldSystems.lean](Papers/arxiv_2101_01970/MeanFieldSystems.lean) | Open-loop, inexact, closed-loop, and kinetic mean-field PDEs & empirical solutions |
| [VarianceBounds.lean](Papers/arxiv_2101_01970/VarianceBounds.lean) | Lemma 3.1 ODEs and Proposition 3.2 open-loop bilateral variance bounds (Sec. 3.1) |
| [ClosedLoopBounds.lean](Papers/arxiv_2101_01970/ClosedLoopBounds.lean) | Remark 3.2, Lemma 3.3, Proposition 3.4, and Section 5.2 kinetic variance bounds |
| [ConsensusDynamics.lean](Papers/arxiv_2101_01970/ConsensusDynamics.lean) | `cosh`-ratio decay, closed-loop envelope superiority, Cucker–Smale models, variance/envelope counterexamples |
| [PredictiveControl.lean](Papers/arxiv_2101_01970/PredictiveControl.lean) | `MdPC(σ²)` & `MdPC(m₁, σ²)` dwell-time/termination, mean-indicator counterexamples, Remark 4.1 (Sec. 4) |

## Formalization Notes

Several minor typographic, sign-convention, and lower-bound truncation discrepancies in `arXiv:2101.01970v2` (`AHKS21.tex`) were identified during formalization and repaired across `Papers/arxiv_2101_01970/`, with each analytical discrepancy accompanied by a compiling Lean 4 counterexample theorem and its repaired statement below:

- Second-order block Riccati equation sign, `(1,2)` block, and `(2,2)` `N⁻¹ Id` scaling in Remark 2.1, Eq. (2.22) (`AHKS21.tex:217–225`).
- Factor `2 p̄` vs `p̄` in Lemma 3.1, Eq. (3.12) (`AHKS21.tex:360`).
- Envelope integral upper limit `t - t₀` and `β` exponent `-2 p̄` in Eqs. (3.15) and (4.6) (`AHKS21.tex:422–423, 646`), plus missing `max 0` truncation on `(1 - B⁺)` in Eqs. (3.14), (3.23), and (4.3) (`AHKS21.tex:412, 523, 615, 644`).
- Printed first-moment indicator `Δ_m(t₀, t)` in Algorithm 4.2, Eq. (4.7) (`AHKS21.tex:650`), causing Zeno collapse (`nextTime = 0` at `t₀ = 0` for `τ < 1`, trigger on `(t₀, min T (2 t₀))` for `t₀ > 0` and `τ ≤ 1`).
- Control sign double-negation between Eq. (5.1) (`-Δt u_i^n`) and Eqs. (5.2)–(5.4) (`u_i^n = -ν⁻¹(...)`) (`AHKS21.tex:699–719`), which strictly amplifies the discrete sample mean instead of contracting it (repaired via the Section 4 / Remark 4.1 `+ν⁻¹` controls).

---

### 1. Second-Order Block Differential Riccati Equation (Section 2.1, Remark 2.1)

- **Source location**: `AHKS21.tex`, lines 217–225 (Remark 2.1, Eq. (2.22)).
- **Printed claim**: The second-order linearized block matrix Differential Riccati Equation writes `+\dot{K}_{ij}` instead of `-\dot{K}_{ij}`, prints `0` in the `(1, 2)` block of `K A_2` instead of `K_{11} + K_{12} A`, and uses unscaled `Id` rather than `(1/N) Id` in the `(2, 2)` state-cost block.
- **Disproofs**:
  - `Papers.arxiv_2101_01970.mul_secondOrderDriftMatrix_toBlocks₁₂_ne_zero` (`RiccatiReduction.lean`): for any `N ≥ 1`, `(fromBlocks 1 0 0 0 * secondOrderDriftMatrix N pbar).toBlocks₁₂ ≠ 0`.
  - `Papers.arxiv_2101_01970.positiveSign_secondOrder_riccati_counterexample` (`RiccatiReduction.lean`): for every `N ≥ 1`, constructs an explicit `K₂₂ : ℝ → Matrix (Fin N) (Fin N) ℝ` satisfying the positive-sign equation `+\dot{K}_{22} = ...` with `K₂₂(1) = 0` that becomes strictly negative on `[0, 1)` and fails `IsMatrixRiccatiSol`.
  - `Papers.arxiv_2101_01970.unscaledStateCost_secondOrder_riccati_counterexample` (`RiccatiReduction.lean`): for every `N ≥ 2`, shows the solution with unscaled `Id` state cost fails `IsMatrixRiccatiSol` (which carries the `N⁻¹ • 1` running-cost scaling).
- **Repaired formulation**: `Papers.arxiv_2101_01970.IsSecondOrderMatrixRiccatiSol` and `Papers.arxiv_2101_01970.isSecondOrderMatrixRiccatiSol_fromBlocks_zero_iff` (`RiccatiReduction.lean`) verify the exact `-\dot{K}` block DRE reduction `K = fromBlocks 0 0 0 K₂₂`.

---

### 2. Linearized Variance ODE Factor `2 p̄` vs `p̄` (Section 3.1, Lemma 3.1)

- **Source location**: `AHKS21.tex`, lines 359–361 (Lemma 3.1, Eq. (3.12)).
- **Printed claim**:
  $$\frac{d}{dt}\sigma^2[f] = -2\left(2\bar{p} + \frac{k_d}{\nu}\right)\sigma^2[f].$$
- **Mathematical cause**: In the proof (`AHKS21.tex`, lines 389–392), substituting $\int |w - w_*|^2 f f_* \, dw \, dw_* = 2 \sigma^2[f]$ into the nonlinear variance identity with constant kernel $P = \bar{p}$ multiplies $2$ once (already included in the outer factor $-2$), whereas Eq. (3.12) prints $-2(2\bar{p} + k_d/\nu)\sigma^2[f]$ instead of $-2(\bar{p} + k_d/\nu)\sigma^2[f]$.
- **Disproof**: `Papers.arxiv_2101_01970.erratum1_linear_variance_ode_false` (`ConsensusDynamics.lean`) exhibits an empirical open-loop solution with `P ≡ 1` (`p̄ = 1`), `k_d = k_o = 0`, `ν = 1` where `σ²[f](1/2) > 0` and `(d/dt) σ²[f](1/2) ≠ -2(2 p̄ + k_d/ν) σ²[f](1/2)`.
- **Repaired formulation**: `Papers.arxiv_2101_01970.hasDerivAt_measureVariance_snd_openLoop` and `Papers.arxiv_2101_01970.measureVariance_snd_openLoop_eq` (`VarianceBounds.lean`) prove `(d/dt) σ²[f] = -2(p̄ + k_d/ν) σ²[f]` and `σ²[f](t) = σ²[g₀] β(t)²` with `riccatiBeta pbar ν kd t₀ t = exp (-pbar * (t - t₀) - ν⁻¹ * ∫ s in t₀..t, kd s)`.

---

### 3. Envelope Integrals & Lower-Bound Positive-Part Guard (Section 3.1–3.2, 4)

### 3a. Upper Integration Limit `t - t₀` and Factor `-2 p̄` in `β`
- **Source location**: `AHKS21.tex`, lines 422–423 (Proposition 3.2, Eq. (3.15)) and line 646 (Section 4, Eq. (4.6)).
- **Printed claim**: Writes $B_c^\pm(t_0, t) = \nu^{-1} \int_{t_0}^{t - t_0} \beta(s - t_0) k_d(s) e^{\pm c (s - t_0)} \, ds$ with $\beta(t - t_0) = \exp(-2\bar{p}(t - t_0) - \nu^{-1}\int_{t_0}^{t - t_0} k_d(r) \, dr)$. For $t_0 > 0$, integrating from $t_0$ to $t - t_0$ integrates backward when $t - t_0 < t_0$, making $B_c^\pm(t_0, t) < 0$.
- **Disproof**: `Papers.arxiv_2101_01970.erratum2a_printed_envelope_negative_and_upper_false` (`ConsensusDynamics.lean`) exhibits a valid open-loop solution on `[2, 3]` (`t₀ = 2, T = 3, P ≡ 0, k_d ≡ 1/2, ν = 1`) for which `printedBMinus < 0` and the true variance `σ²[g](3) = e⁻¹` strictly exceeds both `(1 + printedBMinus)²` and `(max 0 (1 + printedBMinus))²`.
- **Repaired formulation**: `riccatiBeta`, `riccatiEnvelopeBPlus`, `riccatiEnvelopeBMinus`, `inexactEnvelopeBPlus`, `inexactEnvelopeBMinus` (`MicroscopicControl.lean`) use upper integration limit `t` and rate `-p̄` in `β`.

### 3b. Missing `max 0` in Open-Loop, Inexact, and MdPC Lower Variance Bounds
- **Source location**: `AHKS21.tex`, line 412 (Proposition 3.2, Eq. (3.14)), line 523 (Remark 3.2, Eq. (3.23)), and lines 615, 644 (Section 4, Eq. (4.3)).
- **Printed claim**: Writes $\sigma^2[g^0] e^{-2bt}(1 - B_b^+(0, t))^2 \le \sigma^2[g](t)$ and $\Delta_\sigma(t_0, t) = \sigma^2[g(v, t_0)][e^{2a(t-t_0)}(1+B_a^-)^2 - e^{-2b(t-t_0)}(1-B_b^+)^2]$ without truncating $1 - B_b^+$ at $0$. Once $B_b^+ > 1$, $(1 - B_b^+)^2$ becomes strictly positive while $\sigma^2[g](t)$ can vanish in finite time under Petrovitsch comparison.
- **Disproofs**:
  - `Papers.arxiv_2101_01970.erratum2b_openLoop_lower_bound_false` (`ConsensusDynamics.lean`): constructs a two-point open-loop solution (`P ≡ 1, p̄ = 0, b = 3, k_d ≡ 2, ν = 1`) where at `t = log 2 ∈ [0, 1]`, `σ²[g](t) = 0` while `B⁺ = 2` makes the unguarded lower bound `exp(-6 log 2) * (1 - 2)² = 1/64 > 0`.
  - `Papers.arxiv_2101_01970.erratum2b_inexact_lower_bound_false` (`ConsensusDynamics.lean`): constructs a two-point inexact open-loop solution (`P ≡ 1, b = 2, k_d ≡ 1, ν = 1`) where at `t = log 2 ∈ [0, 1]`, `σ²[g](t) = 0` while `B⁺ = 3/2` makes the unguarded lower bound `exp(-4 log 2) * (1 - 3/2)² = 1/64 > 0`.
- **Repaired formulation**: `VarianceBounds.measureVariance_fst_openLoop_bounds`, `ClosedLoopBounds.measureVariance_fst_inexact_bounds`, `PredictiveControl.mdpcVarianceGap`, and `PredictiveControl.mdpcInexactVarianceGap` use `(max 0 (1 - B⁺))²` via `ODE.max_zero_sq_le_of_hasDerivAt_ge` (`PaperLib/Analysis/ODE/PetrovitschComparison.lean`).

---

### 4. Moment-Recalibration Indicator Upper Limit `t - t₀` (Section 4, Algorithm 4.2, Eq. (4.7))

- **Source location**: `AHKS21.tex`, line 650 (Section 4, Algorithm 4.2 `MdPC(m₁, σ²)`, Eq. (4.7)).
- **Printed claim**:
  $$\Delta_m(t_0, t) = \left|1 - \frac{1}{\nu}\int_{t_0}^{t - t_0}(k_d(s) + k_o(s))\,ds\right|, \qquad 0 < \tau \leq 1.$$
- **Mathematical cause**: Using upper limit $t - t_0$ instead of $t$ together with $|1 - \cdots|$ instead of $|\nu^{-1} \int_{t_0}^t (k_d + k_o)|$ causes `printedMdpcMeanIndicator` to fail to vanish at $t = t_0$: at $t_0 = 0$, it approaches $1$ as $t \to 0^+$ (triggering $> \tau$ immediately whenever $\tau < 1$), and at any $t_0 > 0$ with $k_d + k_o > 0$, integrating backward from $t_0$ to $t - t_0 < t_0$ makes $1 - \nu^{-1}\int_{t_0}^{t-t_0}(k_d + k_o) > 1 \ge \tau$ on $(t_0, \min(T, 2t_0))$ for every $\tau \le 1$ (including $\tau = 1$).
- **Disproofs** (`PredictiveControl.lean`):
  - `Papers.arxiv_2101_01970.erratum3_printedMeanIndicator_zeno_at_zero` and `erratum3_printedMeanIndicator_nextTime_zero`: at `t₀ = 0` for any `τ < 1`, `mdpcNextTime` collapses to `0`.
  - `Papers.arxiv_2101_01970.erratum3_printedMeanIndicator_zeno_at_positive_recal`: at any `t₀ > 0` and any `τ ≤ 1` (when `k_d + k_o > 0`), `printedMdpcMeanIndicator > τ` on all of `(t₀, min T (2 * t₀))`, causing immediate Zeno recalibration.
  - `Papers.arxiv_2101_01970.erratum3_printedMeanIndicator_wrong_limit_example`: at `t₀ = 2, t = 3, ν = 1, k_d = k_o ≡ 1`, `printedMdpcMeanIndicator` evaluates to `3` while `mdpcMeanDeviation` evaluates to `2`.
- **Repaired formulation**: `Papers.arxiv_2101_01970.mdpcMeanDeviation` (`|ν⁻¹ * ∫ s in t₀..t, (kd s + ko s)|`, measuring the relative first-moment deviation `‖m₁[g(t)] - m₁[g(t₀)]‖ / ‖m₁[g(t₀)]‖` in `norm_firstMoment_sub_fst_inexact_eq` and guaranteeing contraction `‖m₁[g(t)]‖ ≤ ‖m₁[g(t₀)]‖` when `≤ τ ≤ 1` in `norm_firstMoment_fst_inexact_le_of_mdpcMeanDeviation_le_one`), together with `mdpcMeanVarStep` and `mdpcMeanVar_dwellTime_and_termination`, proves uniform positive dwell times and finite-step termination.

---

### 5. Control Sign Contradiction & Summation Index Typo in Section 5 MFMC Scheme

- **Source location**: `AHKS21.tex`, lines 699–719 (Eqs. (5.1)–(5.4), compared with Section 4 Eq. (4.2) at line 611, Eq. (4.5) at line 642, and Remark 4.1 Eq. (4.9) at line 684).
- **Printed claim**: Eq. (5.1) writes the forward updates with `-Δt u_i^n`, matching the positive-sign Section 4 control definitions $u = +\nu^{-1}(k_d w + k_o m_1)$ in Eqs. (4.2), (4.5), and Remark 4.1 (Eq. (4.9)). However, Eqs. (5.2)–(5.4) re-introduce a leading minus sign $u_i^n = -\nu^{-1}(k_d^n w_i^n + k_o^n \hat m_1^n)$, double-negating the control inside Eq. (5.1) so that the sample mean evolves as $(1 + \Delta t \, \nu^{-1}(k_d^n + k_o^n)) \hat m_1^n$ and strictly amplifies instead of contracting.
- **Disproof**: `Papers.arxiv_2101_01970.erratum5_printedMFMC_signFlip_amplification` (`MonteCarloScheme.lean`) proves that for every `d ≥ 1`, `N_s ≥ 1`, `Δt > 0`, `ν > 0`, and `k_d^n + k_o^n > 0`, pairing Eq. (5.1) (`mfmcLinearStep` and full-sample constant-kernel `mfmcNonlinearStep`) with the printed `-ν⁻¹` controls (`mfmcOpenLoopCtrl` / `mfmcClosedLoopCtrl`) strictly increases the sample-mean norm (`‖m̂₁(w^n)‖ < ‖m̂₁(w^{n+1})‖`).
- **Repaired formulation**: `Papers.arxiv_2101_01970.mfmcStabilizingOpenLoopCtrl`, `mfmcStabilizingClosedLoopCtrl`, and `mfmcStabilizingInexactCtrl` (`MonteCarloScheme.lean`) implement the stabilizing `+ν⁻¹` Section 4 / Remark 4.1 control laws, with exact contraction proved in `mfmcSampleMean_mfmcLinearStep_stabilizingOpenLoopCtrl` and `norm_mfmcSampleMean_mfmcLinearStep_stabilizingOpenLoopCtrl_lt`, and Remark 4.1 every-step reset equivalence proved in `PredictiveControl.lean`.
- **Additional index typo**: Eqs. (5.2), (5.3), and (5.4) (lines 709, 714, 718) also print $\hat m_1^n = \frac{1}{N_s}\sum_{j=1}^{N_s} w_i^n$ (similarly $v_i^n$, $v_i^0$) with free subscript $i$ inside the sum over $j$; `mfmcSampleMean` sums over the bound index `j`.

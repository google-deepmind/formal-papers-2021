# Scalable Channel Estimation and Reflection Optimization for Reconfigurable Intelligent Surface-Enhanced OFDM Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Jiancheng An, Qingqing Wu, and Chau Yuen,
*"Scalable Channel Estimation and Reflection Optimization for Reconfigurable Intelligent
Surface-Enhanced OFDM Systems"* (`arXiv:2110.12799v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Source & Attribution

- **Title**: *Scalable Channel Estimation and Reflection Optimization for Reconfigurable Intelligent Surface-Enhanced OFDM Systems*
- **Author(s)**: Jiancheng An, Qingqing Wu, Chau Yuen
- **Copyright**: Copyright © 2021 Jiancheng An, Qingqing Wu, Chau Yuen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.12799 (`arXiv:2110.12799v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Formalized version**: `arXiv:2110.12799v1` (`bare_jrnl_comsoc.tex`, compiled text and Figs. 1–4; numerical simulation plots in Figs. 3–4 are empirical and all analytical expressions in Section V are formalized).
- **Formalization notes**: Three verified analytical discrepancies in Section IV-B (compiled Eq. (9), Proposition 1 / compiled Eq. (10), and compiled Eqs. (14)–(15) / ``) are documented in [`## Formalization Notes`](#formalization-notes) below with compiling standard-Lean-axioms counterexamples in [`WitnessesAndErrata.lean`](Papers/arxiv_2110_12799/WitnessesAndErrata.lean) and repaired formal theorems in [`ErgodicRateBounds.lean`](Papers/arxiv_2110_12799/ErgodicRateBounds.lean) and [`ErgodicRateAsymptotics.lean`](Papers/arxiv_2110_12799/ErgodicRateAsymptotics.lean).
- **Reusable library modules added**:
  - `PaperLib.InformationTheory.ChannelCapacity.ParallelGaussianWaterfilling`: parallel Gaussian channel water-filling allocation, threshold existence/uniqueness, KKT optimality, strict uniqueness on positive-gain channels, equal-power Parseval–Jensen bound, and high-SNR convergence.
  - `PaperLib.Probability.ExtremeValue.ExponentialMaxima`: maxima of i.i.d. exponential random variables (`ProbabilityTheory.finFamilyMax`), Rényi spacing representation, exact harmonic-number expectation, strict finite-sample gap against $\log Q + \gamma$, and asymptotic logarithmic scaling.

## Paper Modules (`namespace Papers.arxiv_2110_12799`)

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2110_12799.lean`](Papers/arxiv_2110_12799/) | Root export | Re-exports all six paper modules. |
| [`SystemModel.lean`](Papers/arxiv_2110_12799/SystemModel.lean) | Section II (``, Eqs. (1)–(2), ``, Figs. 1–2) | Baseband linear convolution, zero-padded direct/reflected channels via `Pi.zeroPadLinearMap`, unit-modulus RIS phase vectors, unnormalized DFT matrix bridged to `Matrix.dftMatrix` and `ZMod.dft`, Parseval identity, achievable spectral efficiency, compactness and global maximizer existence for the joint power-and-reflection optimization problem. |
| [`ChannelEstimation.lean`](Papers/arxiv_2110_12799/ChannelEstimation.lean) | Section III-A (``, Eqs. (3)–(4), ``) | Frequency-domain uplink pilot signal, unit-energy pilots and DFT pilots, unconstrained LS estimator (`Matrix.IsLeastSquaresSol`) and $L_r$-tap truncated estimator, noiseless recovery, Pythagorean MSE reduction, affine proper complex Gaussian error law, unbiasedness, Cauchy–Schwarz MSE lower bound, and DFT pilot optimality. |
| [`PowerAndReflectionOpt.lean`](Papers/arxiv_2110_12799/PowerAndReflectionOpt.lean) | Sections III-B, III-C, IV-A, V (``, ``, ``, Eqs. (5)–(8), ``, Figs. 2, 4) | Subcarrier water-filling power allocation, optimality and uniqueness, candidate-slot reflection selection, joint feasibility, training-set optimality, prefix monotonicity, degeneration to random phase shift at $Q = 1$, computational complexity reductions vs. conventional estimation and AO, overhead-adjusted effective achievable rate, Rician LoS proportion, and distance-dependent path loss. |
| [`ErgodicRateBounds.lean`](Papers/arxiv_2110_12799/ErgodicRateBounds.lean) | Section IV-B (``, Eq. (9) ``) | Uniform random RIS phase shifts on $(0, 2\pi]$, exact finite-$M$ first and second composite channel moments, ergodic achievable rate, general multi-tap equal-power Parseval–Jensen bounds, high-SNR and pure-LoS equal-power reductions, and the Eq. (9) concavity upper bound. |
| [`ErgodicRateAsymptotics.lean`](Papers/arxiv_2110_12799/ErgodicRateAsymptotics.lean) | Section IV-B & Section V (``, ``, Eqs. (10)–(15), Prop. 1, Fig. 3(a)) | Multivariate Lindeberg–Lévy CLT for proper complex RIS-reflected vectors, multi-path Rician covariance model, Rényi order-statistics representation for tap-0 power, non-asymptotic channel energy sandwich bounds, fixed-$Q$ harmonic ratio convergence (`tendsto_propOne_harmonicDiv_atTop`), repaired joint $(M, Q) \to (\infty, \infty)$ Proposition 1 ratio limit, and Fig. 3(a) ergodic rate upper bounds. |
| [`WitnessesAndErrata.lean`](Papers/arxiv_2110_12799/WitnessesAndErrata.lean) | Non-vacuity & Formalization Notes | Non-degenerate intended-domain deterministic and `Measure.pi` stochastic joint witnesses, plus compiling counterexamples backing `## Formalization Notes` below. |

## Formalization Notes

Three analytical steps in Section IV-B of `bare_jrnl_comsoc.tex` (`arXiv:2110.12799v1`) require sharpened hypotheses or corrected coefficients as stated; each has a compiling standard-Lean-axioms counterexample in [`WitnessesAndErrata.lean`](Papers/arxiv_2110_12799/WitnessesAndErrata.lean) under all standing assumptions of the paper, together with the repaired theorems proved in [`ErgodicRateBounds.lean`](Papers/arxiv_2110_12799/ErgodicRateBounds.lean) and [`ErgodicRateAsymptotics.lean`](Papers/arxiv_2110_12799/ErgodicRateAsymptotics.lean).

### 1. Compiled Eq. (9) (``, `bare_jrnl_comsoc.tex:111-115`, `arXiv:2110.12799v1`): multi-tap water-filling vs. Parseval–Jensen upper bound

- **Source statement**: Prior to introducing the pure-LoS limit $\kappa_r \to 1$ on line 115, Eq. (9) chains the water-filling ergodic achievable rate $\mathbb{E}(R)$ via an $M \to \infty$ approximation to the equal-power Parseval–Jensen expression and then to the concavity upper bound $\frac{N}{N + N_{\mathrm{CP}}} \log_2\bigl(1 + \frac{P_{\mathrm{DL}}}{N\sigma_w^2}\mathbb{E}[\max_q \|\mathbf{h}_q\|^2]\bigr)$.
- **Counterexample**: On frequency-selective multi-tap channels ($L_r > 1$) with unequal subcarrier gains at finite $M$ and low/moderate SNR, water-filling concentrates power on stronger subcarriers and can strictly exceed the equal-power Parseval–Jensen upper bound (`jensenUpperBoundRate`). In `Papers.arxiv_2110_12799.erratum_eq9_multitap_waterfill_gt_jensen`, the 2-subcarrier, 2-tap system ($N = 2$, $N_{\mathrm{CP}} = 2 \ge L_r$, $L_d = 2$, $L_u = 2$, $L_v = 1$, $L_r = 2 \ge L_d$, $M = 1$, $Q = 1$, $\tilde{\mathbf{d}} = [1, 1]^T$, $\mathbf{u}_1 = [1/10, 1/10]^T$, $\mathbf{v}_1 = [1]$, $\sigma_w^2 = 1$, $P_{\mathrm{DL}} = 1/3$, and uniform phase $\theta_1 \sim \mathcal{U}(0, 2\pi]$) satisfies all standing assumptions yet gives `jensenUpperBoundRate` $= \frac{1}{2}\log_2(401/300) < \frac{1}{4}\log_2(52/25) \le$ `ergodicAchievableRate`.
- **Repaired theorems**:
  - For arbitrary multi-tap channels under equal-power allocation, `Papers.arxiv_2110_12799.ergodicEqualPowerRate_le_equalPowerApproxMaxRate` and `Papers.arxiv_2110_12799.ergodicEqualPowerRate_le_jensenUpperBoundRate` prove `ergodicEqualPowerRate ≤ equalPowerApproxMaxRate ≤ jensenUpperBoundRate` unconditionally (together with `ergodicEqualPowerRate_le_ergodicAchievableRate` and `equalPowerApproxMaxRate_le_jensenUpperBoundRate`).
  - For water-filling on flat / single-tap pure-LoS channels, `Papers.arxiv_2110_12799.ergodicAchievableRate_le_jensenUpperBoundRate_of_pureLos` proves `ergodicAchievableRate ≤ jensenUpperBoundRate` (using `subcarrierGain_const_of_singleTap`).
  - At high SNR, `Papers.arxiv_2110_12799.tendsto_slotWaterfillRate_sub_equalPower_atTop` proves the water-filling vs. equal-power rate difference vanishes as $P_{\mathrm{DL}} \to \infty$ for any strictly positive subcarrier gain profile.

### 2. Proposition 1 / compiled Eq. (10) (`bare_jrnl_comsoc.tex:117-120`, `arXiv:2110.12799v1`): fixed-$Q$ harmonic limit vs. joint $(M, Q)$ logarithmic limit

- **Source statement**: Proposition 1 states that as $M \to \infty$ and $\kappa_r \to 1$ (holding $Q$ fixed),
  $$\mathbb{E}\left[\max_{q = 1, \dots, Q} \|\mathbf{h}_q\|^2\right] \to (\kappa_d \rho_d^2 + M \kappa_r \rho_r^2)(\log Q + C) + (1 - \kappa_d)\rho_d^2 + M(1 - \kappa_r)\rho_r^2,$$
  where $C$ is the Euler–Mascheroni constant.
- **Counterexample**: Under the proper complex Gaussian Rician model of Eqs. (12)–(13) (lines 125–126) in the pure-LoS regime $\kappa_d = \kappa_r = 1$ ($\rho_r^2 > 0$, $L_r > 1$), the exact expectation for any fixed $Q \ge 1$ is $(\rho_d^2 + M \rho_r^2) H_Q$ with $H_Q = \sum_{j=1}^Q j^{-1} > \log Q + C$. Consequently, as $M \to \infty$ at fixed $Q$, the absolute difference diverges to $+\infty$ (`Papers.arxiv_2110_12799.erratum_propOne_fixedQ_sub_tendsto_atTop`) and the ratio equals the constant $H_Q / (\log Q + C) > 1$ rather than converging to $1$ (`Papers.arxiv_2110_12799.erratum_propOne_fixedQ_div_tendsto`, `Papers.arxiv_2110_12799.erratum_propOne_fixedQ_div_not_tendsto_one`, and concrete $Q = 1$ witness `Papers.arxiv_2110_12799.erratum_propOne_fixedQ_concrete_Q1`).
- **Repaired theorems**:
  - Non-asymptotic finite-$(M, Q)$ sandwich bounds: `Papers.arxiv_2110_12799.integral_finFamilyMax_norm_sq_sandwich` establishes `propOneHarmonicFormula M Q κ_d κ_r ρ_dSq ρ_rSq ≤ E[max_q ‖h_q‖^2] ≤ (ρ_dSq + M * ρ_rSq) * H_Q` with exact equality at $\kappa_d = \kappa_r = 1$ (`Papers.arxiv_2110_12799.integral_finFamilyMax_norm_sq_pureLos`).
  - Fixed-$Q$ asymptotic convergence retaining $H_Q$: `Papers.arxiv_2110_12799.tendsto_propOne_harmonicDiv_atTop` proves that for every fixed $Q \ge 1$, the ratio of $\mathbb{E}[\max_q \|\mathbf{h}_q\|^2]$ to `propOneHarmonicFormula` converges to $1$ as $M \to \infty$ with $\kappa_r(M) \to 1$.
  - Joint $(M, Q) \to (\infty, \infty)$ logarithmic ratio convergence: `Papers.arxiv_2110_12799.tendsto_propOne_jointDiv_of_tendsto_atTop` and `Papers.arxiv_2110_12799.tendsto_propOne_jointDiv_atTop` prove that the ratio of $\mathbb{E}[\max_q \|\mathbf{h}_q\|^2]$ to Proposition 1's logarithmic right-hand side `propOneLogFormula` converges to $1$ as $(M, Q) \to (\infty, \infty)$ with $\kappa_r(M) \to 1$.

### 3. Proof of Proposition 1, compiled Eqs. (14)–(15) (``, `bare_jrnl_comsoc.tex:130, 132-134`, `arXiv:2110.12799v1`): squared vs. linear LoS proportions $\kappa_d^2, \kappa_r^2$

- **Source statement**: After stating $h_{q,1} \sim \mathcal{CN}(0, \kappa_d \rho_d^2 + M \kappa_r \rho_r^2)$ in compiled Eq. (12) (line 125), compiled Eqs. (14)–(15) write the Rényi order-statistics representation and expectation of $\max_q |h_{q,1}|^2$ with squared factors $\kappa_d^2 \rho_d^2 + M \kappa_r^2 \rho_r^2$ before Proposition 1 (line 118) reverts to the linear factor $\kappa_d \rho_d^2 + M \kappa_r \rho_r^2$.
- **Counterexample**: For $h_{q,1} \sim \mathcal{CN}(0, v)$ with $v = \kappa_d \rho_d^2 + M \kappa_r \rho_r^2$, $|h_{q,1}|^2 \sim \mathrm{Exp}(v^{-1})$ has mean $v$ rather than $\kappa_d^2 \rho_d^2 + M \kappa_r^2 \rho_r^2$. Whenever $0 < \kappa_d < 1$ and $\rho_d^2 > 0$ (or $M \ge 1$, $0 < \kappa_r < 1$, $\rho_r^2 > 0$), the exact expectation strictly exceeds the squared-factor expression (`Papers.arxiv_2110_12799.erratum_eq14_15_squaredKappa_expectation_ne`), so the squared-factor Rényi law equivalence fails (`Papers.arxiv_2110_12799.erratum_eq14_squaredKappa_not_hasLaw`), witnessed concretely at $M = 2, L_r = 3, Q = 2, \kappa_d = \kappa_r = 1/2, \rho_d^2 = \rho_r^2 = 1$ (`9/4` vs. `9/8`, `Papers.arxiv_2110_12799.erratum_eq14_15_concrete_witness`).
- **Repaired theorems**: `Papers.arxiv_2110_12799.hasLaw_finFamilyMax_tapZero_eq_renyiExpSumRev` and `Papers.arxiv_2110_12799.integral_finFamilyMax_tapZero_eq` establish the exact Rényi order-statistics representation and harmonic expectation with the linear tap-0 variance $\kappa_d \rho_d^2 + M \kappa_r \rho_r^2$, consistent with Eq. (12) and Proposition 1.

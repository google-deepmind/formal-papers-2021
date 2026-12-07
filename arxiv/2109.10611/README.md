# Model Reference Adaptive Control with Linear-like Closed-loop Behavior (`arXiv:2109.10611v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Mohamad T. Shahab and Daniel E. Miller, *"Model Reference Adaptive Control with Linear-like Closed-loop Behavior"*, `arXiv:2109.10611v2` (compiled source: `MRAC_cdc_vARXIV_upload.tex`).

All declarations live in `namespace Papers.arxiv_2109_10611` under `Papers/arxiv_2109_10611/`, and every proof uses only **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external `megatheorem` axioms, and zero open-conjecture axioms.

## Scope

- **Formalized claims**: All standing definitions and Assumption 1 (`IsAdmissiblePlantSet`, `IsAdmissiblePredictorSet`, `HasRootsInOpenUnitDisk`), Section II (initialization, shifted predictor representation, ideal projection optimality, deadzone-projected estimator, Proposition 1, certainty-equivalence MRAC law, Remarks 1–2, causal forward rollout), Section III (good model `goodModelMat` / `augGoodModelMat`, spectral radius threshold $\underline{\lambda}$ and uniform Schur power decay, crude model and Proposition 2, better model and Proposition 3, Proposition 4), Section IV (exogenous convolution bounds, good/bad interval analysis, interval gluing, causal truncation, Theorem 1 (Eqs. (34)–(35)), Remark 3 $\ell_\infty$ gain bound, Remark 4 $\ell_2$ tracking bound, and noise-free asymptotic tracking), and Section VI (exact second-order benchmark parameters, standing-assumption verification, and closed-loop non-vacuity witness).
- **Non-theorem prose / empirical plots**: Section V (*Robustness*) is informal discussion citing external works without formal theorem statements in this paper; Section VI trajectory plots (`mrac_ex1a.eps.png`, `mrac_ex1b_v2.eps.png`) display empirical MATLAB simulation traces while all mathematical objects and Theorem 1 witnesses of the Section VI benchmark are formalized; Section VII (*Conclusion*) notes the open problem of relaxing known sign of $b_0$.

## Module Map

| Module | Contents & Source Correspondence |
| :--- | :--- |
| [`Setup.lean`](Papers/arxiv_2109_10611/Setup.lean) | Discrete-time plant & reference models, Assumption 1, Remark 1, Diophantine long division and predictor form (Eqs. (5), (8)), $\ell_\infty$ sequence API, Hilbert projection onto closed convex sets |
| [`Perturbation.lean`](Papers/arxiv_2109_10611/Perturbation.lean) | Discrete LTV Duhamel formula, uniform Schur power decay on compact sets via Stein's lemma, and Proposition 4 (Kreisselmeier's LTV perturbation theorem `norm_stateTransitionMatrix_add_le_of_sum_bound`) |
| [`EstimatorControl.lean`](Papers/arxiv_2109_10611/EstimatorControl.lean) | Initialization $x_0$, prediction/parameter error, ideal projection optimality, deadzone-projected estimator, Proposition 1 + $d=2$ incompatible-init counterexample, MRAC control law, and closed-loop error identities |
| [`CausalRollout.lean`](Papers/arxiv_2109_10611/CausalRollout.lean) | Causal reference trajectory `closedLoopYStar`, forward closed-loop rollout `closedLoopRollout`, and causal truncation agreement (`closedLoopRollout_eq_of_eq_le`) |
| [`Simulation.lean`](Papers/arxiv_2109_10611/Simulation.lean) | Section VI benchmark reference model `simRefModel`, plant set `simPlantSet`, predictor box `simPredictorSet`, time-varying parameters, disturbance, and unit square-wave reference |
| [`GoodModel.lean`](Papers/arxiv_2109_10611/GoodModel.lean) | Auxiliary tracking filter $A_l$, lifted error filter $\widetilde{A}_l$, good model matrices $A_g(\theta)$ and $\widetilde{A}_g(\theta)$, and exact state recursion |
| [`SpectralBounds.lean`](Papers/arxiv_2109_10611/SpectralBounds.lean) | Complex eigenvalue inclusion for $\widetilde{A}_g(\theta)$, spectral threshold $\underline{\lambda} \in [0, 1)$, and uniform Schur power bound |
| [`CrudeModel.lean`](Papers/arxiv_2109_10611/CrudeModel.lean) | Crude closed-loop state models for $\phi$ and $\overline{\phi}$ and Proposition 2 |
| [`BetterModel.lean`](Papers/arxiv_2109_10611/BetterModel.lean) | Better closed-loop model ($\tilde{\Delta}$, $\Delta$, $\bar{\eta}$) and Proposition 3 |
| [`ExogConvolution.lean`](Papers/arxiv_2109_10611/ExogConvolution.lean) | Discounted exogenous convolution `exogConvSum` and uniform causal exogenous bounds (`exists_uniform_exog_conv_bounds`) |
| [`GoodRunHelpers.lean`](Papers/arxiv_2109_10611/GoodRunHelpers.lean) | One-step shifted good-model update, weighted parameter-error telescoping sum, and small-$\eta$ threshold selection |
| [`GoodRunBound.lean`](Papers/arxiv_2109_10611/GoodRunBound.lean) | Good/bad index partition ($S_{\mathrm{good}}, S_{\mathrm{bad}}$), good-run interval bounds, and bad-point norm bounds |
| [`Gluing.lean`](Papers/arxiv_2109_10611/Gluing.lean) | Interval gluing across $S_{\mathrm{bad}}$ and $S_{\mathrm{good}}$, causal truncation removal of $y^*$ rest assumption, Theorem 1 (Eq. (34)), and Remark 3 |
| [`MainResult.lean`](Papers/arxiv_2109_10611/MainResult.lean) | Noise-free $\ell_2$ tracking bound (Eq. (35), Remark 4), asymptotic tracking $\varepsilon(t_0 + d + k) \to 0$, and full combined Theorem 1 |
| [`BenchmarkWitness.lean`](Papers/arxiv_2109_10611/BenchmarkWitness.lean) | Instantiation of Theorem 1, Remark 3, Remark 4, and standing-hypothesis non-vacuity (infinite and finite deadzones) on the Section VI benchmark |

## Key Formalized Results

| Paper Item (`MRAC_cdc_vARXIV_upload.tex`) | Lean Declaration (`Papers.arxiv_2109_10611`) |
| :--- | :--- |
| Assumption 1 (Section II) | `IsAdmissiblePlantSet`, `IsAdmissiblePredictorSet`, `HasRootsInOpenUnitDisk` |
| Proposition 1 (Section II.B) | `norm_thetaHat_add_one_sub_le`, `norm_paramError_sq_le`, `sum_norm_estimatorUpdateVec_sq_le` |
| Proposition 2 (Section III.B) | `exists_crudeModel_norm_bound`, `augRegressorVec_add_one_crude` |
| Proposition 3 (Section III.C) | `exists_betterModel_bound`, `augRegressorVec_add_one_better` |
| Proposition 4 (Section III.C) | `norm_stateTransitionMatrix_add_le_of_sum_bound` |
| Theorem 1, Part 1 (Eq. (34), Section IV) | `theorem1_exp_conv_bound`, `theorem1_mrac_linear_like_bound` |
| Remark 3 ($\ell_\infty$ gain bound, Section IV) | `linfty_bound_of_exp_conv`, `remark3_linfty_bound` |
| Theorem 1, Part 2 & Remark 4 (Eq. (35), Section IV) | `theorem1_noise_free_l2_tracking_bound`, `theorem1_noise_free_asymptotic_tracking` |
| Section VI benchmark example | `simRefModel`, `simPlantSet`, `simPredictorSet`, `benchmarkNoisyRollout_theorem1`, `benchmarkNoiseFreeRollout_theorem1`, `benchmarkStandingNonvacuity` |

## Formalization Notes

1. **Implicit order bounds ($1 \le n$, $1 \le d$, $1 \le n' \le n$)**: Theorem 1 and Remark 3 (`theorem1_exp_conv_bound`, `remark3_linfty_bound`, `theorem1_noise_free_l2_tracking_bound`, `theorem1_noise_free_asymptotic_tracking`, and `theorem1_mrac_linear_like_bound`) explicitly assume `1 ≤ n`, `1 ≤ d`, `1 ≤ n'`, and `n' ≤ n`. In `MRAC_cdc_vARXIV_upload.tex`, $n' \le n$ is stated explicitly in Section II (lines 461, 609), while $1 \le d$, $1 \le n$, and $1 \le n'$ are implicit in the setup definitions of $\mathbf{F}(z^{-1}) = \sum_{i=0}^{d-1} f_i z^{-i}$, $\theta = [a_1, \dots, a_n, b_0, \dots, b_m]$, $\mathbf{L}(z^{-1}) = 1 + \sum_{i=1}^{n'} l_i z^{-i}$, $\phi(t) = [y(t), \dots, y(t-n+1), \dots]^\top$, and $\zeta(t) = [\varepsilon(t), \dots, \varepsilon(t-n'+1)]^\top$.
2. **Causal zero pre-initial reference signals**: Both Eq. (34) and Eq. (35) of Theorem 1 rely on the paper's causal initialization convention $r(s) = 0$ for $s < t_0$ (and additionally $y^*(s) = 0$ for $s < t_0 + d$ in Eq. (35)), so filtered exogenous combinations vanish prior to $t_0$. These mathematically necessary assumptions are made explicit in `theorem1_exp_conv_bound`, `remark3_linfty_bound`, `theorem1_noise_free_l2_tracking_bound`, `theorem1_noise_free_asymptotic_tracking`, and `theorem1_mrac_linear_like_bound`, and realized canonically by `closedLoopYStar`.
3. **Pre-initial plant compatibility for $d > 1$ in Proposition 1**: When $d > 1$, Proposition 1 requires the plant difference equation on $[t_0 - d + 2, t_0]$ in addition to $t \ge t_0 + 1$ (automatically vacuous when $d = 1$ since the interval is empty). `exists_prop1_counterexample_of_incompatible_init` proves that Proposition 1 fails for $d = 2$ without this pre-initial plant equation.
4. **Uniform deadzone convention**: `deadzoneVal` implements both finite $\delta \in (0, \infty)$ (`(δ₀ : WithTop ℝ)`) and $\delta = \infty$ (`⊤`) with the paper's convention $\infty \cdot 0 = 0$, allowing Theorem 1's constant $c > 0$ to be proved uniformly over all valid $\delta$.
5. **Section III.C spectral-threshold disjunction typo (`and` vs. `or`)**: In Section III.C (`MRAC_cdc_vARXIV_upload.tex:1345`), the display formula for $\underline{\lambda}$ writes `$\mathbf{B}(\lambda^{-1}) = 0$ and $\mathbf{L}(\lambda^{-1}) = 0$`, whereas lines 1329–1331 explicitly state that the eigenvalues of $\widetilde{A}_g$ are $0$, the roots of $\mathbf{L}(z^{-1})$, and the roots of $\mathbf{B}(z^{-1})$. Accordingly, `spectralRadiusBound` uses disjunction (`∨`) rather than conjunction (`∧`) so that $\underline{\lambda}$ bounds the full spectrum of $\widetilde{A}_g(\theta)$ across $\theta \in \mathcal{S}_{ab}$ even when $\mathbf{B}$ and $\mathbf{L}$ share no common nonzero roots (as in the Section VI benchmark, where `plantPolyB simNominalPlant` vanishes only at $0$ while `refPolyL simRefModel` has roots $\pm 1/\sqrt{2}$).
6. **Section VI predictor-coefficient sign typo**: In Section VI (`MRAC_cdc_vARXIV_upload.tex`, `arXiv:2109.10611v2`), the display text prints $\alpha_0(t) = a_1(t) - l_1$ and $\alpha_1(t) = a_2(t) - l_2$, whereas long division (Eq. (5)) gives $\alpha_i = l_{i+1} - a_{i+1}$ ($\alpha_0 = -a_1$, $\alpha_1 = -\tfrac{1}{2} - a_2$), which is the formula the paper itself uses to obtain $\mathcal{S} = [-2, 2] \times [-\tfrac{5}{2}, \tfrac{3}{2}] \times [\tfrac{3}{2}, 5] \times [-1, 1]$. `Papers.arxiv_2109_10611.sim_alphaCoeff_sign_counterexample` proves that at $a_2 = 2$, $a_2 - l_2 = \tfrac{5}{2} \notin [-\tfrac{5}{2}, \tfrac{3}{2}]$ while `alphaCoeff θ simRefModel 1 = -5/2` lies in $[-\tfrac{5}{2}, \tfrac{3}{2}]$.

## Source & Attribution

- **Title**: *Model Reference Adaptive Control with Linear-like Closed-loop Behavior*
- **Author(s)**: Mohamad T. Shahab, Daniel E. Miller
- **Copyright**: Copyright © 2021 Mohamad T. Shahab, Daniel E. Miller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10611 (`arXiv:2109.10611v2`); arXiv eess.SY (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

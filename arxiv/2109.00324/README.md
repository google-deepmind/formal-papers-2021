# Covert Beamforming Design for Intelligent Reflecting Surface Assisted IoT Networks (`arXiv:2109.00324v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shuai Ma, Yunqi Zhang, Hang Li, Junchang Sun, Jia Shi, Han Zhang, Chao Shen, and Shiyin Li, *Covert Beamforming Design for Intelligent Reflecting Surface Assisted IoT Networks* (`arXiv:2109.00324v1`), built on canonical complex Gaussian channel, Pinsker/total-variation, Hermitian semidefinite, rank-one projection, and complex inhomogeneous $\mathcal{S}$-lemma infrastructure from `Mathlib`, `TauCeti`, and `PaperLib`.

All declarations live strictly inside `namespace Papers.arxiv_2109_00324` and compile with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Shuai Ma et al., *Covert Beamforming Design for Intelligent Reflecting Surface Assisted IoT Networks* (`arXiv:2109.00324v1`) against the compiled source `Covert_Beamforming_Design_for_Intelligent_Reflecting_Surface_Assisted_IoT_Networks.tex`. Every mathematical discrepancy below is backed by a compiling counterexample theorem proved under standard Lean axioms in `namespace Papers.arxiv_2109_00324` together with an adjusted formulation used in all downstream results.

---

### 1. Rician Fading Normalization Denominator (`L315–316`, eqs. `(1a)–(1b)`)

- **Compiled source**: Equations `(1a)` and `(1b)` write $\sqrt{K_{\mathrm{A}} / (1 + K)}$ and $\sqrt{K_{\mathrm{j}} / (1 + K)}$ with an unsubscripted denominator $K$ in the line-of-sight coefficient while writing $1 + K_{\mathrm{A}}$ and $1 + K_{\mathrm{j}}$ in the non-line-of-sight coefficient.
- **Formalization repair**: `ricianChannel K hLOS hNLOS` in [`SystemModel.lean`](./Papers/arxiv_2109_00324/SystemModel.lean) uses the matching factor $\sqrt{K / (1 + K)}$ and $\sqrt{1 / (1 + K)}$ for the same Rician factor $K$, proved normalized by `ricianChannel_weights_sq_sum`.

### 2. Half-Wavelength ULA Element Spacing (`L328`)

- **Compiled source**: The prose following eq. `(2b)` writes $\lambda = d_r / 2 = d_t / 2$ rather than $d_r = d_t = \lambda / 2$ for half-wavelength antenna spacing.
- **Formalization repair**: `ulaSteeringVector d lam φ N` in [`SystemModel.lean`](./Papers/arxiv_2109_00324/SystemModel.lean) parameterizes element spacing `d` and wavelength `lam` explicitly and verifies `norm_sq_ulaSteeringVector`.

### 3. Proposition 1 & Algorithm 1 Nonzero Signal-Power Hypothesis (`L542–570`, Appendix A `L1335–1408`)

- **Compiled source**: Proposition 1 and Algorithm 1 assert that whenever an optimal solution $\mathbf{W}_{\mathrm{b}}^*$ of the SDP relaxation `(18)` satisfies $\mathrm{rank}(\mathbf{W}_{\mathrm{b}}^*) > 1$, the projection formula $\mathbf{P} = \frac{\mathbf{W}_{\mathrm{b}}^{1/2} \mathbf{t}_{\mathrm{B}}^H (\mathbf{W}_{\mathrm{b}}^{1/2} \mathbf{t}_{\mathrm{B}}^H)^H}{\|\mathbf{t}_{\mathrm{B}}^H \mathbf{W}_{\mathrm{b}}^{1/2}\|^2}$ yields a rank-one feasible matrix $\bar{\mathbf{W}}_{\mathrm{b}} = \mathbf{W}_{\mathrm{b}}^{1/2} \mathbf{P} \mathbf{W}_{\mathrm{b}}^{1/2}$. The hypothesis $\mathbf{t}_{\mathrm{B}} \mathbf{W}_{\mathrm{b}} \mathbf{t}_{\mathrm{B}}^H \neq 0$ is omitted (and Algorithm 1 / Appendix A contain minor subscript and transpose typos `t_b` vs. `t_B` and `t_b^H W_b^{1/2}` at `L555, 558, 560, 1341, 1345, 1347`).
- **Counterexample (`prop1_literal_counterexample`, [`ContinuousBeamforming.lean`](./Papers/arxiv_2109_00324/ContinuousBeamforming.lean))**: For `N = 3, M = 1` with `h_AB = h_AW = ![1, 0, 0]` and `H_AI = 0`, `W_b = Matrix.diagonal ![0, 1, 1]` is feasible and optimal for `(18)` with `rank = 2`, yet `alg1Projection net q W_b = 0` has rank `0 ≠ 1`.
- **Adjusted formulation (`prop1_projection_repair`, [`ContinuousBeamforming.lean`](./Papers/arxiv_2109_00324/ContinuousBeamforming.lean))**: Adding `Matrix.hermTraceInner (effectiveBobOuter net q) W_b ≠ 0` restores exact rank `1`, feasibility, Loewner dominance `W_bar ≤ W_b`, objective equality, and rank-one vector extraction (`prop1_repair_nonvacuity_witness` in [`Witnesses.lean`](./Papers/arxiv_2109_00324/Witnesses.lean)).

### 4. Sub-Problem 2 Quadratic Matrix Formulations (`L585–651`, eqs. `(20)–(27)`)

- **Compiled source**:
  1. Eq. `(20)` (`L587–588`) writes $\mathbf{q}^H \mathrm{diag}(\mathbf{h}_{\mathrm{IB}}^H) \mathbf{H}_{\mathrm{AI}}$ instead of $\mathbf{q}^T \mathrm{diag}(\mathbf{h}_{\mathrm{IB}}^H) \mathbf{H}_{\mathrm{AI}}$ (for diagonal $\mathbf{Q} = \mathrm{diag}(\mathbf{q})$).
  2. Eqs. `(23)` and `(24)` (`L600–613`) place $\mathrm{diag}(\mathbf{h}_{\mathrm{IB}}^H)$ (resp. $\mathrm{diag}(\mathbf{h}_{\mathrm{IW}}^H)$) on both sides of the top-left block and unmatched conjugates on the off-diagonal blocks, while eqs. `(21)–(22)` (`L593, 596, 598`) contract with $\bar{\mathbf{q}} = [\mathbf{q}^H, 1]^H = [\mathbf{q}; 1]$ rather than $[\mathbf{q}^*; 1]$.
  3. Line `L617` states that $\mathbf{G}_{\mathrm{W}} \succeq \mathbf{0}$, and eqs. `(25)` and `(27)` (`L623, 647`) drop the constant term $+ h_{\mathrm{W}}$ (`+ ‖willieDirectGain net w_b‖ ^ 2`).
  4. Eqs. `(25)` and `(27)` (`L624, 648`) omit the $(M+1)$-st unit-diagonal condition $[\bar{\mathbf{Q}}]_{M+1, M+1} = 1$.
- **Counterexamples ([`ContinuousBeamforming.lean`](./Papers/arxiv_2109_00324/ContinuousBeamforming.lean))**:
  - `subProblem2_c16_literal_counterexample`: refutes `(20)` on a 1×1 network with `q = ![I]`.
  - `subProblem2_c17_literal_gb_counterexample`: proves `literalBobQuadMatrix` can fail to be Hermitian and that contracting either `literalBobQuadMatrix` or the corrected `bobPhaseQuadMatrix` against `[q; 1]` disagrees with `‖effectiveBobGain net q w_b‖ ^ 2`.
  - `subProblem2_gw_indefinite_and_drop_hw_counterexample`: proves `williePhaseQuadMatrix` can be indefinite (`¬ PosSemidef`), and dropping `+ h_W` admits a rank-1 unit-modulus solution with zero trace pairing while `‖effectiveWillieGain net q w_b‖ ^ 2 ≠ 0`.
- **Adjusted formulation ([`ContinuousBeamforming.lean`](./Papers/arxiv_2109_00324/ContinuousBeamforming.lean))**: Defining `qLift q = [star q; 1]`, Hermitian `bobPhaseQuadMatrix` / `williePhaseQuadMatrix`, the shifted Willie constraint `+ ‖willieDirectGain net w_b‖ ^ 2 = 0`, and unit diagonal constraints over all `Fin M ⊕ Unit` gives exact rank-one lifting (`subProblem2_rankOneLift`) and rank-one recovery (`subProblem2_rankOne_recover`).

### 5. Algorithm 2 and Algorithm 3 Initialization Dimension (`L682`, `L1074`)

- **Compiled source**: Line 1 of Algorithm 2 (`L682`) and line 1 of Algorithm 3 (`L1074`) both initialize $\mathbf{q}^{(0)} = \mathbf{1}_N$ (using Alice's antenna count $N$) instead of $\mathbf{1}_M$ (the IRS element count $M$).
- **Formalization repair**: `alg2Init` ([`ContinuousBeamforming.lean`](./Papers/arxiv_2109_00324/ContinuousBeamforming.lean)) and `alg3Init` ([`RobustBeamforming.lean`](./Papers/arxiv_2109_00324/RobustBeamforming.lean)) initialize $\mathbf{q}^{(0)}$ in `Fin M → ℂ` as `fun _ ↦ 1`, satisfying `unitModulusPhase_alg2Init` and `unitModulusPhase_alg3Init`.

### 6. Sub-Problem 4 Discrete Phase Quantization (`L761`, eq. `(32)`, and `L776–777`)

- **Compiled source**: Equation `(32)` and the initialization rule at `L776–777` select $\theta_m^* = \arg\min_{\theta \in \mathcal{F}} |\theta - \varphi_m|$ over $\mathcal{F} = \{0, \Delta\theta, \dots, \Delta\theta(2^L - 1)\} \subset [0, 2\pi)$ where $\varsigma_m = |\varsigma_m| e^{-j\varphi_m}$. Because $\mathcal{F}$ omits $2\pi$, linear Euclidean distance fails to maximize $\mathrm{Re}(e^{j\theta}\varsigma_m) = |\varsigma_m|\cos(\theta - \varphi_m)$ near $\varphi_m \approx 2\pi$.
- **Counterexamples ([`DiscretePhase.lean`](./Papers/arxiv_2109_00324/DiscretePhase.lean))**: `subProblem4_linearDist_counterexample` and `not_subProblem4_linearDist_optimal` show that for $L = 2$ ($\mathcal{F}_2 = \{0, \pi/2, \pi, 3\pi/2\}$) and $\varphi_0 = 15\pi/8 \in [0, 2\pi)$, $\theta^* = 3\pi/2$ uniquely minimizes $|\theta - \varphi_0|$ over $\mathcal{F}_2$, yet $\theta = 0 \in \mathcal{F}_2$ remains primal feasible while achieving strictly greater Bob rate and squared channel gain.
- **Adjusted formulation (`subProblem4_coordUpdate_optimal_iff`, `subProblem4_polar_cos_optimal_iff`, `exists_discreteCoordMax`, [`DiscretePhase.lean`](./Papers/arxiv_2109_00324/DiscretePhase.lean))**: Maximizing $\mathrm{Re}(e^{j\theta}\varsigma_m)$, equivalently $\cos(\theta - \varphi_m)$ over $\mathcal{F}$, gives the exact optimality characterization and monotone coordinate improvement.

### 7. Lemma 1 Complex Inhomogeneous $\mathcal{S}$-Lemma (`L974–990`, eq. `(49)`)

- **Compiled source**: Lemma 1 states that $f_1(x) \le 0 \Rightarrow f_2(x) \le 0$ for all $x \in \mathbb{C}^N$ is equivalent to the existence of $\eta \ge 0$ satisfying `(49)`, without Slater's strict feasibility hypothesis $\exists x_0,\, f_1(x_0) < 0$.
- **Counterexample (`lemma1_noSlater_counterexample`, [`RobustBeamforming.lean`](./Papers/arxiv_2109_00324/RobustBeamforming.lean))**: Even in dimension `1`, omitting $\exists x_0,\, f_1(x_0) < 0$ renders the implication-to-LMI equivalence false.
- **Adjusted formulation (`lemma1_sLemma_iff`, `lemma1_sLemma_ge_iff`, [`RobustBeamforming.lean`](./Papers/arxiv_2109_00324/RobustBeamforming.lean))**: Under `∃ x₀, Matrix.complexInhomogQuad A₁ b₁ c₁ x₀ < 0`, the exact $\mathcal{S}$-lemma equivalence holds (instantiated in `subProblem5_directJointLMI_rankOne_iff` using $x_0 = 0$, since $v_{\mathrm{IW}} + v_{\mathrm{AW}} > 0$).

### 8. Sub-Problem 5 Power Constraint, Missing Real Part, Block Consistency, and Undefined $\mathbf{C}_{\mathrm{W}}$ (`L926–1005`)

- **Compiled source**:
  1. Eqs. `(45)` and `(47b)` (`L930, 934, 958`) write $\mathbf{e}_1 = [1,\dots,1,0,\dots,0]$ and enforce $\|\mathbf{e}_1 \hat{\mathbf{w}}_{\mathrm{b}}\|^2 \le P_{\mathrm{total}}$, which bounds $|\sum_i w_{\mathrm{b},i}|^2$ rather than $\|\mathbf{w}_{\mathrm{b}}\|^2$.
  2. Eqs. `(46a)–(46b)` (`L941–942`) omit $\mathrm{Re}\{\cdot\}$ on the cross term $2 \Delta\mathbf{g}_{\mathrm{W}}^H \widehat{\mathbf{W}}_{\mathrm{b}} \hat{\mathbf{g}}_{\mathrm{W}}$, leaving the expression potentially non-real.
  3. Eqs. `(47)` and `(51)` drop the equality constraints forcing the four $N \times N$ blocks of $\widehat{\mathbf{W}}_{\mathrm{b}}$ to agree when relaxing $\hat{\mathbf{w}}_{\mathrm{b}} \hat{\mathbf{w}}_{\mathrm{b}}^H$, leave $\mathbf{C}_{\mathrm{W}}$ (`C_w` in `(50a)–(50b)`) undefined after defining only $\mathbf{C}_{\mathrm{AW}}, \mathbf{C}_{\mathrm{IW}}$, and merge two separate ellipsoids `(35)–(36)` into a summed bound $v_{\mathrm{W}} = v_{\mathrm{AW}} + v_{\mathrm{IW}}$ over $\Delta\mathbf{g}_{\mathrm{W}}$.
- **Counterexamples ([`RobustBeamforming.lean`](./Papers/arxiv_2109_00324/RobustBeamforming.lean))**:
  - `subProblem5_e1_counterexample`: constructs `w_b = ![2, -2]` with `‖literalE1Vec 2 ⬝ᵥ wHat w_b‖^2 = 0 ≤ 1` while `‖w_b‖^2 = 8 > 1`.
  - `subProblem5_missing_re_counterexample`: exhibits nonzero imaginary part `-2` in `(46a)–(46b)` when $\mathrm{Re}\{\cdot\}$ is omitted.
- **Adjusted formulation ([`RobustBeamforming.lean`](./Papers/arxiv_2109_00324/RobustBeamforming.lean))**: Enforcing `W_hat.toBlocks₁₁.trace.re ≤ net.P_total` and equality of the four $N \times N$ blocks restores rank-one recovery (`subProblem5_rankOne_recover`); restoring $\mathrm{Re}\{\cdot\}$ via `re_quad_add_eq_complexInhomogQuad` proves soundness of the repaired LMIs (`subProblem5_repaired_lmi_sound`) and of the direct joint error-space LMI `SubProblem5DirectJointFeasible` over `(δIW, δAW) ∈ Fin M ⊕ Fin N` (`subProblem5_directJointLMI_sound`, `subProblem5_directJointLMI_rankOne_iff`), which eliminates the undefined `C_W` entirely.

### 9. Sub-Problem 6 Uncertainty Constraints in Algorithm 3 (`L1026–1044`, `L1033`)

- **Compiled source**: Line `L1033` drops the CSI error constraints `(42e)–(42f)` in Sub-Problem 6 (eqs. `(52)` and `(53)`), optimizing $\mathbf{q}$ against only the nominal estimated channels $\hat{\mathbf{h}}_{\mathrm{IW}}, \hat{\mathbf{h}}_{\mathrm{AW}}$.
- **Counterexample (`subProblem6_nominal_loses_robustness_counterexample`, [`RobustBeamforming.lean`](./Papers/arxiv_2109_00324/RobustBeamforming.lean))**: For every $\varepsilon > 0$, exhibits a nominal Sub-Problem 6 solution `q₁` that violates `RobustPrimalFeasible` even when `(q₀, w_b)` is robustly feasible.
- **Adjusted formulation (`alg3_step_feasible_and_monotone`, [`RobustBeamforming.lean`](./Papers/arxiv_2109_00324/RobustBeamforming.lean))**: Enforcing Sub-Problem 6 uniformly across `ellipsoidSet u.C_IW u.v_IW × ellipsoidSet u.C_AW u.v_AW` guarantees `RobustPrimalFeasible` preservation and monotone `bobRate` improvement at each Algorithm 3 iteration.

### 10. Minor Notation Notes in Section IV-C and Figure 4 (`L1090`, `L1236`)

- **Compiled source**: Equation `(54)` (`L1090`) writes $R_{\mathrm{b}}(\mathbf{w}_{\mathrm{c},1}, \mathbf{w}_{\mathrm{b}})$ with an extraneous argument $\mathbf{w}_{\mathrm{c},1}$, and the caption of Fig. 4 (`L1236`) prints $D(p_0 \| p_1)$ for both subfigures `(a)` and `(b)` even though `(b)` evaluates $D(p_1 \| p_0)$ (`L1240`).
- **Verification note**: Equation `(55)` (`L1112`, $\bar{c} \le \lambda_0 / \lambda_1 \le \bar{d}$ with $\bar{c} = \bar{a}$ and $\bar{d} = \bar{b}$) is exact as stated in the preprint (`klAltNull_le_iff_bounds`, `robustReverseKLFeasible_iff_bounds`).

## Source & Attribution

- **Title**: *Covert Beamforming Design for Intelligent Reflecting Surface Assisted IoT Networks*
- **Author(s)**: Shuai Ma, Yunqi Zhang, Hang Li, Junchang Sun, Jia Shi, Han Zhang, Chao Shen, Shiyin Li
- **Copyright**: Copyright © 2021 Shuai Ma, Yunqi Zhang, Hang Li, Junchang Sun, Jia Shi, Han Zhang, Chao Shen, Shiyin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.00324 (`arXiv:2109.00324v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- **Mathematical scope**: Every mathematical model, analytical theorem, optimization reformulation, semidefinite relaxation (SDR) equivalence, likelihood-ratio detection characterization, Kullback–Leibler (KL) level-set result, robust linear matrix inequality (LMI) reformulation, and Section V network geometry/parameter setup in the compiled preprint is formalized under standard Lean axioms. For Section V's empirical Monte Carlo / interior-point simulation figures (Figs. 2–7), the formalization proves the exact Section V network instantiation (`sectionFiveNet`), the qualitative analytical theorems cited to explain the numerical trends (`willieFalseAlarm_lt_willieMissDetection`, `klDiv_null_alt_le_alt_null`, `klDiv_null_alt_lt_alt_null`, `inv_klLowerBound_lt_klUpperBound`, `klBounds_strictMono_eps`), and concrete intended-domain non-vacuity witnesses (`Witnesses.lean`), rather than numeric solver plots.
- **Discrepancy repairs**: Several local statement discrepancies in the source preprint (notably in Proposition 1, Sub-Problem 2, Sub-Problem 4, Lemma 1, Sub-Problem 5, and Sub-Problem 6) are documented in `## Formalization Notes` with explicit compiling counterexamples and sharp mathematical repairs on which all downstream formulations are proved.

## Module Structure

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2109_00324.lean`](Papers/arxiv_2109_00324/) | Umbrella re-export | Publicly imports all six submodules |
| [`SystemModel.lean`](./Papers/arxiv_2109_00324/SystemModel.lean) | Section II (eqs. `(5)`–`(14b)`) | `IRSNetwork`, `bobRate`, `willieLawNull`, `willieLawAlt`, `detectionErrorProb`, `covertTV`, `iInf_detectionErrorProb_eq_one_sub_covertTV`, `covertTV_le_sqrt_half_klDiv_left`, `toReal_klDiv_willieLawNull_willieLawAlt`, `one_sub_eps_le_detectionErrorProb_of_kl_null_alt` |
| [`ContinuousBeamforming.lean`](./Papers/arxiv_2109_00324/ContinuousBeamforming.lean) | Section III-A & Appendix A (eqs. `(15)`–`(27)`, Alg. 1–2) | `perfectWCSIPrimalFeasible_iff_reform`, `subProblem1Feasible_of_rank_le_one`, `prop1_literal_counterexample`, `prop1_projection_repair`, `bobPhaseQuadMatrix`, `williePhaseQuadMatrix`, `subProblem2_c16_literal_counterexample`, `subProblem2_c17_literal_gb_counterexample`, `subProblem2_gw_indefinite_and_drop_hw_counterexample`, `subProblem2_rankOneLift`, `subProblem2_rankOne_recover`, `alg2_step_monotone` |
| [`DiscretePhase.lean`](./Papers/arxiv_2109_00324/DiscretePhase.lean) | Section III-B (eqs. `(28)`–`(32)`) | `discretePhaseSet`, `discretePrimalFeasible_iff_willieGain_sq_eq_zero`, `norm_sq_effectiveBobGain_eq_coordExpansion`, `subProblem4_coordUpdate_optimal_iff`, `subProblem4_polar_cos_optimal_iff`, `exists_discreteCoordMax`, `subProblem4_linearDist_counterexample`, `not_subProblem4_linearDist_optimal` |
| [`WillieDetection.lean`](./Papers/arxiv_2109_00324/WillieDetection.lean) | Section IV-A (eqs. `(37)`–`(41b)`), KL level sets (eqs. `(43)`, `(44)`, `(55)`), Sec. V trends | `willieOptThreshold`, `willieLRTRegion`, `willieFalseAlarm`, `willieMissDetection`, `willieLRT_optimality`, `willieLRT_achieves_covertTV`, `willieFalseAlarm_lt_willieMissDetection`, `klLowerBound`, `klUpperBound`, `klUnitRatio_le_iff`, `klNullAlt_le_iff_bounds`, `klAltNull_le_iff_bounds`, `klDiv_null_alt_lt_alt_null`, `inv_klLowerBound_lt_klUpperBound`, `klBounds_strictMono_eps` |
| [`RobustBeamforming.lean`](./Papers/arxiv_2109_00324/RobustBeamforming.lean) | Section IV-B/C (eqs. `(35)`–`(54)`, Lemma 1, Alg. 3) | `ellipsoidSet`, `WCSIUncertainty`, `lemma1_noSlater_counterexample`, `lemma1_sLemma_iff`, `subProblem5_e1_counterexample`, `subProblem5_missing_re_counterexample`, `subProblem5_repaired_lmi_sound`, `SubProblem5DirectJointFeasible`, `subProblem5_directJointLMI_sound`, `subProblem5_directJointLMI_rankOne_iff`, `subProblem6_rankOneLift`, `subProblem6_rankOne_recover`, `alg3_step_feasible_and_monotone`, `subProblem6_nominal_loses_robustness_counterexample`, `robustReverseKLFeasible_iff_bounds`, `robustPrimalFeasible_of_robustReverseKLFeasible` |
| [`Witnesses.lean`](./Papers/arxiv_2109_00324/Witnesses.lean) | Section V parameters (`L1133–1145`) & non-vacuity | `sectionFiveNet`, `sectionFiveNet_standing_nonvacuity`, `perfectWCSI_positive_rate_witness`, `prop1_repair_nonvacuity_witness`, `robustCovert_nonvacuity_witness`, `willieLRT_nonvacuity_witness` |

## Upstream Carrier Dependencies

- `PaperLib.InformationTheory.GaussianChannel`: `complexGaussian1D`, `complexAWGNKernel`, `complexAWGNCapacityBits`, exact KL divergence and mutual information identities.
- `TauCeti.InformationTheory.KullbackLeibler.Pinsker` & `TauCeti.Probability.Distributions.Gaussian.Density`: Pinsker's inequality (`etvDist_sq_le_two_mul_klDiv`) and multivariate Gaussian Lebesgue density bridge.
- `PaperLib.Analysis.Matrix.RankOneProjection` & `PaperLib.Optimization.Conic.HermitianSemidefinite`: rank-one compression (`Matrix.rankOneCompress`) and Hermitian trace inner product (`Matrix.hermTraceInner`).
- `PaperLib.Optimization.Conic.ComplexSLemma`: complex inhomogeneous $\mathcal{S}$-lemma (`Matrix.complex_sLemma_inhomog_lmi_iff`, `Matrix.complex_sLemma_inhomog_ge_lmi_iff`, `Matrix.exists_complex_sLemma_inhomog_slater_sharpness_fin_one`).

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2109_00324
lake exe axioms --module Papers.arxiv_2109_00324
```

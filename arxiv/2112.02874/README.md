# Parametric Channel Estimation for LoS Dominated Holographic Massive MIMO Systems (`arXiv:2112.02874v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Parametric Channel Estimation for LoS Dominated Holographic Massive MIMO Systems*
- **Author(s)**: Mojtaba Ghermezcheshmeh, Vahid Jamali, Haris Gacanin, Nikola Zlatanov
- **Copyright**: Copyright © 2021 Mojtaba Ghermezcheshmeh, Vahid Jamali, Haris Gacanin, Nikola Zlatanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2112.02874 (`arXiv:2112.02874v2`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical system models, geometric derivations, far-field and near-field channel approximations, Lemma 1 and Appendix A, the five-pilot noiseless estimator (Section 4.1, Remark 2), Algorithm 1 iterative estimation (Section 4.2), three-pilot active-element initialization (Section 4.3), near-field per-tile extension (Section 4.4), Table I parameters, and the achievable rate formula (Equation (55)) from `main.tex` (`arXiv:2112.02874v2`). All declarations and proofs reside inside `namespace Papers.arxiv_2112_02874` and verify under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s.

- **Empirical simulation section**: Section 5 (Figures 5–10) presents Monte Carlo simulation plots over 1,000 random LoS/NLoS AWGN realizations comparing the proposed algorithm with benchmark schemes; those empirical plots are outside the analytical theorems formalized here, while Table I (`table1Array`) and Equation (55) (`achievableRate`, `achievableRate_le_optimal`) are formalized.
- **Repaired source discrepancies**: Several minor typographical and phase-wrapping discrepancies in `arXiv:2112.02874v2` (notably Equation (39)'s `+w` denominator typo, Equation (26)'s omitted $d_r$ factor, Equations (53)–(54)'s unwrapped principal argument, Section 4.1's odd-shift sine sign, and Remark 2's $q \ge 1$ null indexing) are accompanied by formal counterexamples and repaired recovery theorems; see [Formalization Notes](#formalization-notes).
- **Joint hypothesis non-vacuity**: `Papers.arxiv_2112_02874.joint_paper_hypotheses_inhabited` (`Papers/arxiv-2112.02874/IterativeAndInit.lean`) witnesses that all standing geometry, Fraunhofer far-field, active-element initialization ($4 d_r \le d_0$, $d_r < \lambda / 2$), and five-pilot estimation hypotheses are jointly satisfiable on a non-degenerate $15 \times 15$ array, with `algorithm1` recovering $(\alpha_1, \alpha_2) = (0, 3/8)$ in $\le 2$ iterations.

## Module Inventory

- `Papers/arxiv-2112.02874.lean`: Root module exporting all five formalization submodules.
- `Papers/arxiv-2112.02874/SystemModel.lean` (Sections 2 and 5, Equations (1)–(10), (55), Table I):
  - `LisbtArray`, `table1Array`, `alpha1`, `alpha2`, `elementPos`, `userPos`, `elementDist`, `cos_angle_userPos_elementPos`, `elementDist_eq_cosine_rule`, `elementDist_eq_alpha`, `modTwoPi`, `elementChannel`, `arrayChannel`, `receivedPower`, `achievableRate`, `optimalNearPhase`, `optimalNearPhaseParam`, `receivedPower_le_optimal`, `receivedPower_le_optimal_param`, `achievableRate_le_optimal`.
- `Papers/arxiv-2112.02874/FarField.lean` (Section 3.1, Appendix A, Lemma 1, Equations (11)–(22), (56)–(59)):
  - `elementDist_eq_scaled_sqrt`, `farFieldApproxDist`, `abs_elementDist_sub_farFieldApproxDist_le`, `quadPhaseError`, `fraunhofer_condition_iff`, `farFieldChannel`, `optimalFarPhase`, `norm_farFieldChannel_le_optimal`, `norm_arrayChannel_sub_farFieldChannel_le`, `linearPhase`, `sum_Icc_exp_mul_I_eq_div`, `farFieldChannel_linearPhase_eq`, `arrayFactor`, `tendsto_arrayFactor_sinc`, `farFieldSincChannel`, `norm_farFieldSincChannel_le`, `norm_farFieldSincChannel_eq_max_iff`.
- `Papers/arxiv-2112.02874/NearFieldTiles.lean` (Section 3.2, Equations (23)–(28), Remark 1):
  - `TileGrid`, `sampleTileGrid`, `tileCenterPos`, `elementPos_tile_decompose`, `elementDist_tile_decompose`, `arrayChannel_eq_sum_tiles`, `tile_fraunhofer_condition_iff`, `tileLinearPhase`, `tileLinearPhaseLiteral`, `tileLinearPhaseLiteral_eq_scaled`, `tileLinearPhaseLiteral_mismatch`, `tileFarFieldChannel_eq_exp_mul`, `tileFarFieldChannel_linearPhase_eq`, `tileSincChannel`, `tileSincChannel_eq`, `norm_tileSincChannel_le`, `norm_tileSincChannel_eq_max_iff`, `nearFieldSincChannel`, `coherentTilePhase`, `nearFieldSincChannel_optimal_eq`, `norm_nearFieldSincChannel_le_coherent`, `norm_nearFieldSincChannel_eq_coherent_iff`.
- `Papers/arxiv-2112.02874/ChannelEstimation.lean` (Section 4.1, Equations (29)–(40), Remark 2):
  - `noiselessPilot`, `norm_noiselessPilot_eq`, `sin_sub_nat_mul_pi_discrepancy`, `pilotMag_ratio_shift_x`, `pilotMag_ratio_shift_x_neg`, `pilotMag_ratio_shift_y`, `pilotMag_ratio_shift_y_neg`, `candPos1`, `candNeg1`, `candPos2`, `candNeg2`, `cand2LiteralPos`, `cand2LiteralNeg`, `minGapAvg`, `noiseless_recover_alpha1`, `noiseless_recover_alpha1_midpoint`, `noiseless_recover_at_exact`, `noiseless_recover_alpha2_repaired`, `noiseless_five_pilot_recovery`, `literal_eq39_fails_to_recover_alpha2`, `noiselessPilot_eq_zero_iff`, `abs_sin_half_bin_shift_eq_one`.
- `Papers/arxiv-2112.02874/IterativeAndInit.lean` (Sections 4.2–4.4, Algorithm 1, Equations (41)–(54)):
  - `noisyPilot`, `iterativeStep`, `algorithm1TraceAux`, `algorithm1Trace`, `algorithm1`, `algorithm1_iter_le`, `algorithm1_stopping_criterion`, `algorithm1_noiseless_recovers`, `activeElemDist1`, `activeElemDist2`, `activeElemDist3`, `activeElemDist1_eq`, `abs_activeElemDist2_sub_linear_le`, `abs_activeElemDist3_sub_linear_le`, `activePilotSignal`, `initAlpha1Literal`, `initAlpha2Literal`, `initAlpha1Wrapped`, `initAlpha2Wrapped`, `initAlpha_wrapped_linear_eq`, `abs_initAlpha_wrapped_exactDist_sub_le`, `initAlpha_literal_linear_eq_of_branch`, `initAlpha1Literal_branch_cut_jump`, `nearField_algorithm1_coherent_optimal`, `joint_paper_hypotheses_inhabited`.

## Formalization Notes

This section records mathematical and notational discrepancies identified between the compiled LaTeX source (`main.tex`, `arXiv:2112.02874v2`) and the formalized results in `Papers/arxiv-2112.02874/`, together with formal standard-Lean-axioms counterexamples and repaired formulations.

### 1. Typographical `+w` in Equation (39)

- **Source statement**: In Section 4.1 (`main.tex`), the negative-shift candidate roots $\alpha_2^{(3)/(4)}$ for $\alpha_2$ are written as
  $$\alpha_2^{(3)/(4)} = \hat{\beta}_2 + \frac{\lvert y(\hat{\beta}_1, \hat{\beta}_2 - w)\rvert}{-\lvert y(\hat{\beta}_1, \hat{\beta}_2 + w)\rvert \pm \lvert y(\hat{\beta}_1, \hat{\beta}_2)\rvert} w,$$
  with $\hat{\beta}_2 + w$ in the denominator instead of $\hat{\beta}_2 - w$ (compare Equation (36) for $\alpha_1^{(3)/(4)}$ and Equation (46) for the noisy iteration of $\alpha_2^{(3)/(4)}$, both of which use the negative shift).
- **Discrepancy & formal counterexample**: Under valid Fraunhofer far-field, integer-wavelength ($K_x = K_y = 4$), unit-interval, and non-null hypotheses ($v = w = 1/4$, $\theta = \arcsin(3/8)$, $\phi = \pi/2$, $\alpha_1 = 0$, $\alpha_2 = 3/8$, $\hat{\beta}_1 = 1/8$, $\hat{\beta}_2 = 0$), the literal formula in Equation (39) combined with Equation (40) fails to recover $\alpha_2 = 3/8$, as proved in `Papers.arxiv_2112_02874.literal_eq39_fails_to_recover_alpha2` (`Papers/arxiv-2112.02874/ChannelEstimation.lean`).
- **Repaired formalization**: Replacing $\hat{\beta}_2 + w$ with $\hat{\beta}_2 - w$ in the denominator (`candPos2` / `candNeg2`) yields exact noiseless recovery of $\alpha_2$ and of $(\alpha_1, \alpha_2)$ jointly in `Papers.arxiv_2112_02874.noiseless_recover_alpha2_repaired` and `Papers.arxiv_2112_02874.noiseless_five_pilot_recovery`.

### 2. Omitted Element Spacing `d_r` in Equation (26)

- **Source statement**: In Section 3.2 (`main.tex`), the per-tile linear phase shift is printed as
  $$\beta_{m_x m_y}^{n_x n_y} = -\mathrm{mod}\big(k_0 (m_x \beta_{1_{n_x n_y}} + m_y \beta_{2_{n_x n_y}}) + \beta_{0_{n_x n_y}}, 2\pi\big),$$
  omitting the element spacing factor $d_r$ that appears in Equations (19) and (20) and is required for the continuous-aperture sinc expression in Equation (27).
- **Discrepancy & formal counterexample**: Omitting $d_r$ rescales $(\beta_1, \beta_2)$ by $1 / d_r$ (`Papers.arxiv_2112_02874.tileLinearPhaseLiteral_eq_scaled`). On `sampleTileGrid` at $d_T = 25\,\mathrm{m}$ (satisfying the tile Fraunhofer condition $2 D_{\mathrm{T}}^2 / \lambda = 18.0625 \le 25$ and the full-array near-field condition $25 \le 162.5625 = 2 D^2 / \lambda$), $(\alpha_1, \alpha_2) = (1, 0)$, and $(\beta_0, \beta_1, \beta_2) = (0, 1, 0)$, the literal expression `tileLinearPhaseLiteral` does not achieve coherent alignment and yields $1/85$ of (strictly smaller than) the channel gain of the spacing-consistent formula `tileLinearPhase`, as proved in `Papers.arxiv_2112_02874.tileLinearPhaseLiteral_mismatch` (`Papers/arxiv-2112.02874/NearFieldTiles.lean`).
- **Repaired formalization**: Including $d_r$ (`tileLinearPhase`) recovers the expected per-tile channel factor (`tileFarFieldChannel_linearPhase_eq`), sinc limit (`tileSincChannel`), and coherent near-field optimality (`norm_nearFieldSincChannel_le_coherent`).

### 3. Unwrapped Phase Difference in Equations (53)–(54)

- **Source statement**: Section 4.3 (`main.tex`) defines initial estimates $\hat{\alpha}_1 = (\measuredangle y_2 - \measuredangle y_1) / (k_0 d_r)$ and $\hat{\alpha}_2 = (\measuredangle y_3 - \measuredangle y_1) / (k_0 d_r)$ directly from individual received pilot phases.
- **Discrepancy & formal counterexample**: Because the principal complex argument `Complex.arg` takes values in $(-\pi, \pi]$, subtracting principal arguments without wrapping modulo $2\pi$ coincides with the physical phase difference when $-k_0 d_1$ and $-k_0 d_i$ share a $2\pi$-branch (`Papers.arxiv_2112_02874.initAlpha_literal_linear_eq_of_branch`), but produces a $2\pi / (k_0 d_r)$ jump whenever $-k_0 d_1$ and $-k_0 d_i$ cross the branch cut. `Papers.arxiv_2112_02874.initAlpha1Literal_branch_cut_jump` (`Papers/arxiv-2112.02874/IterativeAndInit.lean`) exhibits valid parameters on `table1Array` at $d_0 = 200 + \lambda / 2 = 200.005\,\mathrm{m}$ (satisfying both $4 d_r = 0.01 \le d_0$ and Fraunhofer $2 D^2 / \lambda = 165.1225 \le d_0$) where $\alpha_1 = 1/2$, yet literal Equation (53) returns $< -7/2$ on exact distances `(activeElemDist1, activeElemDist2)` and $-7/2$ on linearized distances $d_0 - d_r \alpha_1$.
- **Repaired formalization**: Wrapping the phase difference via $\mathrm{arg}(y_{i+1} \overline{y_1})$ (`initAlpha1Wrapped`, `initAlpha2Wrapped`) yields exact noiseless recovery on the linearized distances whenever $d_r < \lambda / 2$ (`initAlpha_wrapped_linear_eq`) and an explicit $113 d_r / (64 d_0)$ error bound on true 3D distances (`abs_initAlpha_wrapped_exactDist_sub_le`).

### 4. Odd-Shift Sine Sign in Section 4.1

- **Source statement**: Section 4.1 (`main.tex`) writes that if $K_x v \in \mathbb{N}$, then $\sin(K_x \pi (\alpha_1 - \hat{\beta}_1 - v)) = \sin(K_x \pi (\alpha_1 - \hat{\beta}_1))$.
- **Discrepancy & formal counterexample**: For an odd integer $n = K_x v$, the sine negates ($\sin(x - n\pi) = (-1)^n \sin(x)$), as witnessed at $x = \pi/2, n = 1$ in `Papers.arxiv_2112_02874.sin_sub_nat_mul_pi_discrepancy` (`Papers/arxiv-2112.02874/ChannelEstimation.lean`). However, only the absolute value identity $\lvert\sin(x - n\pi)\rvert = \lvert\sin(x)\rvert$ is used in Equation (34), and that magnitude identity holds unconditionally for all $n \in \mathbb{N}$.

### 5. Additional Notational Notes

- **Remark 2 null index range**: Remark 2 (`main.tex`) writes $\hat{\beta}_1 = \alpha_1 \pm q / K_x$ with $q \in \mathbb{N}$ (whereas Section 4.1 uses $0 \in \mathbb{N}$ or positive integers); $q = 0$ corresponds to the main-lobe peak $\mathrm{sinc}(0) = 1$, and the exact vanishing locus is integers $q \ge 1$ (`Papers.arxiv_2112_02874.noiselessPilot_eq_zero_iff`).

# Comparing Classes of Estimators: When Does Gradient Descent Beat Ridge Regression in Linear Models?

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dominic Richards, Edgar Dobriban, and Patrick Rebeschini, *"Comparing Classes of Estimators: When Does Gradient Descent Beat Ridge Regression in Linear Models?"* (`arXiv:2108.11872v2`).

## Source & Attribution

- **Title**: *Comparing Classes of Estimators: When does Gradient Descent Beat Ridge Regression in Linear Models?*
- **Author(s)**: Dominic Richards, Edgar Dobriban, Patrick Rebeschini
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2108.11872 (`arXiv:2108.11872v2`); arXiv math.ST
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms**: Every theorem, proposition, lemma, corollary, and counterexample in this formalization is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical coverage**: All compiled definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2108.11872v2` (`main.tex` and its `\input`ted sections and appendices) are formalized inside `namespace Papers.arxiv_2108_11872`.
  - Section 1.2 (Definition 1, Definition 2, Lemma 1, Definition 3), Section 2 (`uniformRidgeGrid`, `gdGrid`, `scaledDist`), and Appendix B.1 (`Sections_app_tex/ProofOfFirstLemma.tex`, included via `Proof_GDvsRR.tex`) in [`Setup.lean`](Papers/arxiv_2108_11872/Setup.lean).
  - Section 2.4, Appendix A.5, and Appendix B.6–B.9 individual-class bounds (Propositions 1, 2, 5–10, Lemma 2, Theorem 8, and uniform risk-inflation suprema).
  - Section 2.2–2.3 and Appendix B.2–B.3, B.5, B.8–B.9 comparison theorems (Theorems 1–5, Corollary 1, and Theorem 7) and Appendix B.4 iterated risk limits (Corollaries 2 and 3).
  - Section 3 and Appendix A.6, C.1–C.3 orthogonal-design minimax optimality (Theorem 6), discrete convexity/concavity and decreasing-stepsize gradient descent matching, and exact max-min excess risk characterizations (Propositions 3 and 4).
- **Source discrepancies & domain guards**: Nine compiled statements/displays require refined hypotheses or constants to hold without counterexamples; each discrepancy is documented with machine-checked counterexamples on genuine Gaussian linear regression models and sharp repaired theorems under `## Formalization Notes` below. In [`FastDecayBounds.lean`](Papers/arxiv_2108_11872/FastDecayBounds.lean), `fastDecayUMin` is formalized via `sInf` with explicit nonemptiness hypotheses on `{u > 2 * λ_★ : fastDecayDenom M u > 0 ∧ fastDecayA M u η ≤ 1 - exp (-1/64)}` so that the infimum is never taken over an empty set.
- **Empirical figures and simulations**: Sections 2.1 and 3.2 present Monte Carlo simulations and figures for empirical illustration.

## Module Map

- [`Papers/arxiv_2108_11872.lean`](Papers/arxiv_2108_11872/) — root export module importing all 21 submodules.
- [`Setup.lean`](Papers/arxiv_2108_11872/Setup.lean) — `LinearRegressionModel`, concrete `gaussianLinearModel` witness, empirical covariance `sampleCov`, sorted eigenvalues and `spectralMeasure`, `ridgeEstimator`, `gdIterate`, excess-risk decomposition (Lemma 1), `classExcessRisk`, estimator grids (`uniformRidgeGrid`, `coarseRidgeGrid`, `logRidgeGrid`, `gdGrid`), `relSuboptimality`, and `scaledDist`.
- [`IndividualRidge.lean`](Papers/arxiv_2108_11872/IndividualRidge.lean) — fine uniform (Proposition 1), coarse uniform (Proposition 5), and logarithmic (Proposition 6) ridge excess risk bounds, uniform risk-inflation suprema, `log_ridge_linear_upper_bound`, and counterexamples `log_ridge_lower_bound_counterexample` and `log_ridge_upper_bound_counterexample`.
- [`IndividualGD.lean`](Papers/arxiv_2108_11872/IndividualGD.lean) — matching iteration count `optIterCount` (Proposition 8), fine-discretization upper/lower bounds (Proposition 2), and coarse-discretization upper bound (Proposition 7).
- [`OrthogonalMinimax.lean`](Papers/arxiv_2108_11872/OrthogonalMinimax.lean) — `IsOrthogonalDesign`, `orthogonalGaussianModel`, minimax-optimal estimator class (Theorem 6), `IsDiscreteConvex`/`IsDiscreteConcave`, and decreasing-stepsize GD matching the minimax grid (`decreasingGD_matches_minimaxFilter`).
- [`OrthogonalRidge.lean`](Papers/arxiv_2108_11872/OrthogonalRidge.lean) — repaired max-min excess risk `ortho_ridge_maxmin_excessRisk` and full `classExcessRisk` bridge `ortho_ridge_classExcessRisk_maxmin` (Proposition 3), plus three boundary counterexamples (`ortho_ridge_counterexample_psiMin_lt_one`, `ortho_ridge_counterexample_psiMax_gt_k`, `ortho_ridge_counterexample_phi_neg`).
- [`OrthogonalGD.lean`](Papers/arxiv_2108_11872/OrthogonalGD.lean) — repaired max-min excess risk `ortho_gd_maxmin_excessRisk` / `ortho_gd_maxmin_excessRisk_of_tau_le` and full `classExcessRisk` bridges `ortho_gd_classExcessRisk_maxmin` / `ortho_gd_classExcessRisk_maxmin_of_tau_le` (Proposition 4), plus counterexamples (`ortho_gd_counterexample_missing_inv_s`, `ortho_gd_counterexample_tau_minus_gt_tau_star`).
- [`SlowDecay.lean`](Papers/arxiv_2108_11872/SlowDecay.lean) — slow power-law ($s_i = i^{-\alpha}$, $\alpha \in (0, 1)$) upper and lower bounds `relSuboptimality_slow_decay_upper` and `relSuboptimality_slow_decay_lower` (Theorems 2 and 3).
- [`LowDimAndLogGrid.lean`](Papers/arxiv_2108_11872/LowDimAndLogGrid.lean) — low-dimensional scaling bounds `relSuboptimality_low_dim_upper` and `relSuboptimality_low_dim_lower` (Corollary 1).
- [`LogGridComparison.lean`](Papers/arxiv_2108_11872/LogGridComparison.lean) — logarithmic-grid ridge vs. GD bounds across all interior intervals `log_ridge_discretization_bounds_two_le` and `relSuboptimality_slow_decay_log_grid` (Theorem 7).
- [`LogGridCounterexample.lean`](Papers/arxiv_2108_11872/LogGridCounterexample.lean) — diagonal Gaussian counterexample `log_grid_uniform_lower_counterexample` showing the necessity of $\min\{1 - \kappa, \kappa\}^2$ in Theorem 7.
- [`FastDecayBounds.lean`](Papers/arxiv_2108_11872/FastDecayBounds.lean) — decreasing-error threshold `fastDecayUMin`, decreasing GD lemma (Lemma 2), and fast-decay GD lower bound `gd_fast_decay_lower` (Theorem 8).
- [`FastDecayExpSpectrum.lean`](Papers/arxiv_2108_11872/FastDecayExpSpectrum.lean) — exponential-decay threshold `exp_decay_uMin_bound` (Proposition 9) and counterexamples `exp_decay_uMin_counterexample_large_rho`, `exp_decay_uMin_counterexample_small_rank`, `exp_decay_uMin_counterexample_lam_near_one`.
- [`FastDecayPolySpectrum.lean`](Papers/arxiv_2108_11872/FastDecayPolySpectrum.lean) — fast power-law threshold `fast_poly_uMin_bound` (Proposition 10), tight $1/16$ bound `fast_poly_uMinWith_tight_bound`, and counterexample `fast_poly_uMin_counterexample_small_rank`.
- [`FastDecayComparison.lean`](Papers/arxiv_2108_11872/FastDecayComparison.lean) — `expComparisonConst`, `polyComparisonConst`, and exponential-decay comparison theorem `relSuboptimality_exp_decay_lower` (Theorem 4) for all $\rho > 0$.
- [`FastDecayPolyComparison.lean`](Papers/arxiv_2108_11872/FastDecayPolyComparison.lean) — fast power-law comparison theorem `relSuboptimality_poly_decay_lower` (Theorem 5) for all $\alpha > 1$ with the exact printed constant `polyComparisonConst α`.
- [`RiskLimits.lean`](Papers/arxiv_2108_11872/RiskLimits.lean) — iterated asymptotic risk limits `slow_decay_riskLimit_combined` (Corollary 2), endpoint violation proofs (`slow_decay_riskLimit_endpoint_violation`, `slow_decay_delta_one_floor_le_one`), `fast_decay_riskLimit_exp`, and `fast_decay_riskLimit_poly` (Corollary 3).
- [`InformalSummary.lean`](Papers/arxiv_2108_11872/InformalSummary.lean) — summary comparison results `informal_slow_decay_upper`, `informal_slow_decay_lower`, `informal_slow_decay`, `informal_fast_decay_exp`, and `informal_fast_decay_poly` (Theorem 1).
- [`SlowDecayCounterexample.lean`](Papers/arxiv_2108_11872/SlowDecayCounterexample.lean) — diagonal Gaussian counterexample `informal_slow_decay_uniform_lower_counterexample` showing the necessity of $\min\{1 - \kappa, \kappa\}^2$ in Theorem 1.
- [`LowDimCounterexample.lean`](Papers/arxiv_2108_11872/LowDimCounterexample.lean) — rectangular diagonal Gaussian counterexample `low_dim_lbcor_counterexample` to the unguarded lower-bound display in Corollary 1.
- [`NonVacuity.lean`](Papers/arxiv_2108_11872/NonVacuity.lean) — explicit joint non-vacuity witnesses (`nonvacuity_exp_decay_comparison`, `nonvacuity_poly_decay_comparison`, `nonvacuity_slow_decay_log_grid`) verifying joint satisfiability of the hypotheses of the fast-decay and logarithmic-grid comparison theorems on genuine diagonal Gaussian models.
- [`NonVacuityRiskLimits.lean`](Papers/arxiv_2108_11872/NonVacuityRiskLimits.lean) — explicit sequence witness (`nonvacuity_risk_limits`) verifying joint satisfiability of all hypotheses of `slow_decay_riskLimit_combined`, `fast_decay_riskLimit_exp`, and `fast_decay_riskLimit_poly`.

## Formalization Notes

Every statement discrepancy below is accompanied by a machine-checked counterexample on genuine Gaussian linear regression models satisfying all standing and stated local hypotheses, together with a proved repaired formulation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Logarithmic-Grid Ridge Discretization (Proposition 6)

- **Compiled location**: Appendix A.5.1 (`Sections_app_tex/Additional_Results_Discussion.tex:188-203`) and Appendix B.9.2 (`Sections_app_tex/log_grid.tex:186-231`, `arXiv:2108.11872v2`).
- **Discrepancy**:
  1. The lower bound states a prefactor of $\min\{\varepsilon, 1 - \varepsilon\} / 12$, omitting the square on $\min\{\varepsilon, 1 - \varepsilon\}$ arising from $(\lambda_j - \lambda_{\star})^2$.
  2. The appendix proof derives a quadratic upper bound with prefactor $1$ on $\min\{\varepsilon, 1 - \varepsilon\}^2 \lambda_{\star} \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s)$, which requires a constant $> 1$ (e.g., $2$ or $4$), whereas the stated linear upper bound $\min\{\varepsilon, 1 - \varepsilon\} \lambda_{\star} \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s)$ does hold.
- **Counterexamples** ([`IndividualRidge.lean`](Papers/arxiv_2108_11872/IndividualRidge.lean)):
  - `Papers.arxiv_2108_11872.log_ridge_lower_bound_counterexample`: on the unit-variance 1D Gaussian linear regression model ($n = d = 1$, $X = 1$, $\sigma = e^{-21/160}$, $\psi = 1$) with $\lambda_{\min} = e^{-1}$, $k = 5$, $j_{\star} = 3$, and $\varepsilon = 1/20$, all hypotheses hold yet $\mathcal{E}(\mathcal{C}^{\log\text{-Ridge}}(\lambda_{\min}, k)) < (\min\{\varepsilon, 1 - \varepsilon\}/12) \lambda_{\star} \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s)$.
  - `Papers.arxiv_2108_11872.log_ridge_upper_bound_counterexample`: on the unit-variance 1D Gaussian model with $\lambda_{\min} = 10^{-4}$, $k = 29$, $j_{\star} = 3$, and $\varepsilon = 1/13$, all hypotheses hold yet $\min\{\varepsilon, 1 - \varepsilon\}^2 \lambda_{\star} \int G^{\log\text{-Ridge}}(s)\, d\widehat{H}(s) < \mathcal{E}(\mathcal{C}^{\log\text{-Ridge}}(\lambda_{\min}, k))$.
- **Repaired theorems**:
  - `Papers.arxiv_2108_11872.log_ridge_discretization_bounds` ([`IndividualRidge.lean`](Papers/arxiv_2108_11872/IndividualRidge.lean)) proves the quadratic two-sided discretization bounds with prefactors $1/36$ and $4$.
  - `Papers.arxiv_2108_11872.log_ridge_discretization_bounds_two_le` ([`LogGridComparison.lean`](Papers/arxiv_2108_11872/LogGridComparison.lean)) tightens the upper prefactor to $2$ across all interior intervals $2 \le j_{\star} \le k$ ($0 \le j \le k - 2$).
  - `Papers.arxiv_2108_11872.log_ridge_linear_upper_bound` ([`IndividualRidge.lean`](Papers/arxiv_2108_11872/IndividualRidge.lean)) verifies the printed unsquared upper bound with constant $1$ since $2 \min\{\varepsilon, 1 - \varepsilon\}^2 \le \min\{\varepsilon, 1 - \varepsilon\}$ for $\varepsilon \in (0, 1)$.

### 2. Orthogonal-Design Ridge Max-Min Excess Risk (Proposition 3)

- **Compiled location**: Section 3.1 (`Sections_tex/minmax.tex:66-89`) and Appendix C.2 (`Sections_app_tex/OrthogonalDesign.tex`, `arXiv:2108.11872v2`).
- **Discrepancy**: Proposition 3 states $\psi_- > k / (k + 1)$ instead of $1 \le \psi_-$, omits the upper signal-strength bound $\psi_+ \le k$, and omits $\phi = k / \psi_- - (\lfloor k / \psi_+ \rfloor + 1) \ge 0$ from the proposition hypotheses (only noting $\lfloor k / \psi_+ \rfloor + 1 \le k / \psi_-$ in prose on line 89).
- **Counterexamples** ([`OrthogonalRidge.lean`](Papers/arxiv_2108_11872/OrthogonalRidge.lean)):
  - `Papers.arxiv_2108_11872.ortho_ridge_counterexample_psiMin_lt_one`: with $k = 6$, $\psi_- = 9/10 \in (6/7, 1)$, $\psi_+ = 19/18$, and $s = 2$, the stated expression equals $1/2280$ while the true best-in-class excess risk at $\psi = \psi_-$ equals $1/1260$.
  - `Papers.arxiv_2108_11872.ortho_ridge_counterexample_psiMax_gt_k`: with $k = 2$, $s = 1$, $\psi_- = 1$, and $\psi_+ = 10$, the stated expression equals $1/6$ while the true class excess risk at $\psi = \psi_+$ equals $64/99$.
  - `Papers.arxiv_2108_11872.ortho_ridge_counterexample_phi_neg`: with $k = 2$, $s = 1$, $\psi_- = 3/2$, and $\psi_+ = 8/5$ ($\phi = -2/3 < 0$), the stated expression equals $1/40$ while the true class excess risk is at most $1/90$ on $[\psi_-, \psi_+]$ and equals $1/90$ at $\psi = \psi_-$.
- **Repaired theorems**: `Papers.arxiv_2108_11872.ortho_ridge_maxmin_excessRisk` and `Papers.arxiv_2108_11872.ortho_ridge_classExcessRisk_maxmin` ([`OrthogonalRidge.lean`](Papers/arxiv_2108_11872/OrthogonalRidge.lean)) prove the exact max-min excess risk identity under $1 \le \psi_- \le \psi_+ \le k$ and $\lfloor k / \psi_+ \rfloor + 1 \le k / \psi_-$.

### 3. Orthogonal-Design Gradient Descent Max-Min Excess Risk (Proposition 4)

- **Compiled location**: Section 3.1 (`Sections_tex/minmax.tex:108-128`) and Appendix C.3 (`Sections_app_tex/OrthogonalDesign.tex`, `arXiv:2108.11872v2`).
- **Discrepancy**:
  1. The displayed formula omits the $s^{-1}$ scaling factor when $s \ne 1$.
  2. The simplified two-piece expression centered at $j_- = \lfloor \log_{1/b}(1 + s\psi_-) \rfloor$ also relies on $\tau_- \le \tau^{\star}$ and $y_+ \ge j_- + 2$.
- **Counterexamples** ([`OrthogonalGD.lean`](Papers/arxiv_2108_11872/OrthogonalGD.lean)):
  - `Papers.arxiv_2108_11872.ortho_gd_counterexample_missing_inv_s`: with $s = 2$, $k = 8$, $\eta = 1/4$, $\psi_- = 3/2$, and $\psi_+ = 8$ (satisfying all hypotheses of Theorem 6, Proposition 3, and Proposition 4, with $\tau_- = 0 \le \tau^{\star}$ and $y_+ > j_- + 2 = 4$), the unscaled formula evaluates to $1/48$ while the true max-min excess risk is $1/96$ (attained at $\psi = 13/6$).
  - `Papers.arxiv_2108_11872.ortho_gd_counterexample_tau_minus_gt_tau_star`: even at $s = 1$ with $k = 5$, $\eta = 1/2$, $\psi_- = 7/3$, and $\psi_+ = 7/2$ (satisfying all hypotheses of Theorem 6, Proposition 3, and Proposition 4, with $\tau_- > \tau^{\star}$), the printed formula evaluates to $1/48$ while the true max-min excess risk on $[\psi_-, \psi_+]$ is $1/120$ (attained at $\psi = \psi_-$).
- **Repaired theorems**: `Papers.arxiv_2108_11872.ortho_gd_maxmin_excessRisk` and `Papers.arxiv_2108_11872.ortho_gd_classExcessRisk_maxmin` (exact piecewise supremum over arbitrary intervals $[\psi_-, \psi_+]$ with $s^{-1}$ scaling), plus `Papers.arxiv_2108_11872.ortho_gd_maxmin_excessRisk_of_tau_le` and `Papers.arxiv_2108_11872.ortho_gd_classExcessRisk_maxmin_of_tau_le` (two-term specialization under $\tau_- \le \tau^{\star}$ and $y_+ \ge j_- + 2$) in [`OrthogonalGD.lean`](Papers/arxiv_2108_11872/OrthogonalGD.lean).

### 4. Exponential-Decay Spectral Threshold (Proposition 9)

- **Compiled location**: Appendix B.8 (`Sections_app_tex/Proof_Lower_FastEigenvalues.tex:38-50` and lines `473-549`, `arXiv:2108.11872v2`).
- **Discrepancy**:
  1. In the geometric-series bound on lines 506–549, the leading $i = 1$ term ($s_1 = 1$) is omitted from $\sum_{i=1}^r s_i \le 1 + \rho^{-1}$, which fails for large $\rho$ and leaves the feasible set $\{u > 2\lambda_{\star} : \mathrm{denom}(u) > 0, A(u, \eta) \le 1 - e^{-1/64}\}$ empty.
  2. The proposition statement omits the rank lower bound $1 + \rho^{-1}\log(1/\lambda_{\star}) \le r$.
  3. The proposition statement also omits a boundedness assumption keeping $\lambda_{\star}$ bounded away from $1$ (e.g., $\lambda_{\star} \le 1/2$, analogous to $\lambda_{\star} \le 2^{-\alpha}$ in Proposition 10): as $\lambda_{\star} \to 1^{-}$, only $s_1 = 1$ exceeds $\lambda_{\star}$ while the remaining spectrum still contributes to the quadratic numerator, emptying the feasible set.
- **Counterexamples** ([`FastDecayExpSpectrum.lean`](Papers/arxiv_2108_11872/FastDecayExpSpectrum.lean)):
  - `Papers.arxiv_2108_11872.exp_decay_uMin_counterexample_large_rho`: on a $4 \times 4$ diagonal Gaussian model with $\rho = 10$, $\lambda_{\star} = e^{-29}$, and $\eta = (\lambda_{\star}/(8e)) (e^{10}/(1 + e^{10})) (1 - e^{-1/64})$, all printed hypotheses plus $1 + \rho^{-1}\log(1/\lambda_{\star}) \le r$ and $\lambda_{\star} \le 1/2$ hold, yet the feasible set defining $u_{\min}(\eta)$ is empty.
  - `Papers.arxiv_2108_11872.exp_decay_uMin_counterexample_small_rank`: on a $2 \times 2$ diagonal Gaussian model with $\rho = 1$, $\lambda_{\star} = 10^{-4}$, and $\eta = \lambda_{\star}^3$, all printed hypotheses and $\lambda_{\star} \le 1/2$ hold and the feasible set below $s_1$ is nonempty, yet $C_1 \lambda_{\star} < u_{\min}(\eta)$.
  - `Papers.arxiv_2108_11872.exp_decay_uMin_counterexample_lam_near_one`: on a $500 \times 500$ diagonal Gaussian model with $\rho = 1/100$, $\lambda_{\star} = 999/1000 < 1$, and $\eta = (\lambda_{\star}/(8e)) (e^{\rho}/(1 + e^{\rho})) (1 - e^{-1/64})$, all printed hypotheses plus $0 < \rho \le 2$ and $1 + \rho^{-1}\log(1/\lambda_{\star}) \le r$ hold, yet the feasible set defining $u_{\min}(\eta)$ is empty.
- **Repaired theorems**: `Papers.arxiv_2108_11872.exp_decay_uMin_bound` (and `Papers.arxiv_2108_11872.exp_decay_uMinWith_bound` in [`FastDecayExpSpectrum.lean`](Papers/arxiv_2108_11872/FastDecayExpSpectrum.lean)) prove Proposition 9 under $0 < \rho \le 2$, $1 + \rho^{-1}\log(1/\lambda_{\star}) \le r$, and $\lambda_{\star} \le 1/2$. Furthermore, `Papers.arxiv_2108_11872.relSuboptimality_exp_decay_lower` ([`FastDecayComparison.lean`](Papers/arxiv_2108_11872/FastDecayComparison.lean)) establishes Theorem 4 for **all** $\rho > 0$ directly without invoking Proposition 9.

### 5. Fast Power-Law Spectral Threshold (Proposition 10)

- **Compiled location**: Appendix B.8 (`Sections_app_tex/Proof_Lower_FastEigenvalues.tex:52-68` and lines `551-632`, `arXiv:2108.11872v2`).
- **Discrepancy**: Proposition 10 omits the rank lower bound $\lambda_{\star}^{-1/\alpha} \le r$ (which is present in Theorem 5).
- **Counterexample** ([`FastDecayPolySpectrum.lean`](Papers/arxiv_2108_11872/FastDecayPolySpectrum.lean)):
  - `Papers.arxiv_2108_11872.fast_poly_uMin_counterexample_small_rank`: on a $2 \times 2$ diagonal Gaussian model with $\alpha = 2$, $\lambda_{\star} = 1/65536$, and $\eta = \lambda_{\star}^3$, all stated hypotheses hold and the feasible set below $s_1$ is nonempty, yet $B_2 \lambda_{\star} < u_{\min}(\eta)$.
- **Repaired theorem**: `Papers.arxiv_2108_11872.fast_poly_uMin_bound` ([`FastDecayPolySpectrum.lean`](Papers/arxiv_2108_11872/FastDecayPolySpectrum.lean)) proves the bound under $\lambda_{\star}^{-1/\alpha} \le r$.
- **Remark on Theorem 5** (`Sections_tex/GradientDescentVsRidge.tex:331-353`): The definition of $C_{\alpha}$ on line 352 prints $(1 - e^{-1/64})$ rather than $(1 - e^{-1/64})^{-1}$ inside the denominator; since $0 < 1 - e^{-1/64} < 1$, this produces a strictly larger (stronger) positive prefactor $C_{\alpha}$ than the constant directly yielded by Proposition 10's $1/64$ threshold. Nevertheless, Theorem 5 (`Papers.arxiv_2108_11872.relSuboptimality_poly_decay_lower` in [`FastDecayPolyComparison.lean`](Papers/arxiv_2108_11872/FastDecayPolyComparison.lean)) still holds verbatim with the printed `polyComparisonConst α` for all $\alpha > 1$, proved via the tightened $1/16$ threshold bound `fast_poly_uMinWith_tight_bound`.

### 6. Low-Dimensional Scaling Lower Bound (Corollary 1)

- **Compiled location**: Section 2.2 (`Sections_tex/GradientDescentVsRidge.tex:262-293`) and Appendix B.5 (`Sections_app_tex/Proof_GDvsRR.tex:589-703`, `arXiv:2108.11872v2`).
- **Discrepancy**:
  1. The statement writes $q \in (1/(\alpha + 1), 1]$ alongside $\sigma_{\min}^{2/(1 - q)}$ in the sample-size condition, dividing by zero at $q = 1$.
  2. The lower-bound display of Corollary 1 uses $\gtrsim$ (which `GradientDescentVsRidge.tex:36` defines as holding with a constant independent of $d, n, \sigma, k$) while omitting the fractional-part factor $\min\{1 - \kappa, \kappa\}^2$ from Theorem 3 (as well as the $2 / (1 - \alpha)$ factor inside the remainder numerator relative to Appendix B.5).
- **Counterexample** ([`LowDimCounterexample.lean`](Papers/arxiv_2108_11872/LowDimCounterexample.lean)):
  - `Papers.arxiv_2108_11872.low_dim_lbcor_counterexample`: for every constant $C > 0$, constructs a rectangular diagonal Gaussian model ($n = m^{10}$, $d = r = m^9$, $q = 9/10$, $\alpha = 1/2$) satisfying all standing and local hypotheses of Corollary 1 and Theorem 3 (including positivity of the printed remainder factor) whose relative sub-optimality is strictly less than the printed lower bound of Corollary 1 with constant $C$.
- **Repaired theorems**: `Papers.arxiv_2108_11872.relSuboptimality_low_dim_upper` and `Papers.arxiv_2108_11872.relSuboptimality_low_dim_lower` ([`LowDimAndLogGrid.lean`](Papers/arxiv_2108_11872/LowDimAndLogGrid.lean)) guard $q < 1$ and retain $\min\{1 - \kappa, \kappa\}^2$ and $2 / (1 - \alpha)$ in the lower bound.

### 7. Slow-Decay Iterated Risk Limit (Corollary 2)

- **Compiled location**: Appendix B.4 (`Sections_app_tex/Proof_GDvsRR.tex:457-468, 486-517`, `arXiv:2108.11872v2`).
- **Discrepancy**: Corollary 2 permits $\delta \in (0, 1]$ and $j_k \in \{0, 1, \dots, \lfloor (k - 1)^{1 - \delta} \rfloor\}$ (line 497 also writes $\lceil (k - 1)^{1 - \delta} \rceil$) with $\lambda_{\star, k} = 2(\varepsilon + j_k)/(k - 1 + \varepsilon + j_k)$ and $\lambda_{\min, k} = \lambda_{\star, k} / 2$. Whenever $j_k \in \{0, 1\}$ — including every admissible $j_k$ when $\delta = 1$, since $\lfloor (k - 1)^0 \rfloor = 1$ — we have $\lambda_{\min, k} < 2 / k$, violating Theorem 2's hypothesis $2 / k < \lambda_{\min}$ (and at $j_k = 0$ also yielding $\eta = (k \lambda_{\min, k})^{-1} > 1$).
- **Formal verification** ([`RiskLimits.lean`](Papers/arxiv_2108_11872/RiskLimits.lean)):
  - `Papers.arxiv_2108_11872.slow_decay_riskLimit_endpoint_violation` proves $\lambda_{\min} < 2 / k$ for every $k \ge 2$, $\varepsilon \in (0, 1)$, and $j \le 1$ (plus $\lambda_{\min} < 1/k$ and $1 < (k \lambda_{\min})^{-1}$ at $j = 0$).
  - `Papers.arxiv_2108_11872.slow_decay_delta_one_floor_le_one` verifies $\lfloor (k - 1)^{1 - 1} \rfloor \le 1$ for all $k \ge 2$.
- **Repaired theorem**: `Papers.arxiv_2108_11872.slow_decay_riskLimit_combined` ([`RiskLimits.lean`](Papers/arxiv_2108_11872/RiskLimits.lean)) proves the vanishing iterated limit $\lim_{k \to \infty} \limsup_{d, n \to \infty,\, d/n = \gamma} \mathcal{S} = 0$ under $\delta \in (0, 1)$ and eventually $2 \le j_k \le \lfloor (k - 1)^{1 - \delta} \rfloor$.

### 8. Slow-Decay Lower Bound in Theorem 1

- **Compiled location**: Section 2 (`Sections_tex/GradientDescentVsRidge.tex:52-82`) and Appendix B.2 (`Sections_app_tex/Proof_GDvsRR.tex`, `arXiv:2108.11872v2`).
- **Discrepancy**: For slow power-law decay ($s_i = i^{-\alpha}$, $\alpha \in (0, 1)$), Theorem 1 asserts $\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k), \mathcal{C}^{\mathrm{Ridge}}(\lambda_{\min}, k)) \simeq \mathrm{Dist}_{\delta}(\lambda_{\star}, \Gamma)^{-2} (d/n)^2 (\sigma^2 / \sigma_{\min})^4$, where $\simeq$ denotes two-sided bounds up to constants independent of $d, n, \sigma, k$ (`GradientDescentVsRidge.tex:36-38`). However, the lower bound requires retaining the fractional-part factor $\min\{1 - \kappa, \kappa\}^2$ for $\kappa = (\eta \lambda_{\star})^{-1} - \lfloor (\eta \lambda_{\star})^{-1} \rfloor$, which cannot be absorbed into a constant independent of $d, n, \sigma, k$.
- **Counterexample** ([`SlowDecayCounterexample.lean`](Papers/arxiv_2108_11872/SlowDecayCounterexample.lean)):
  - `Papers.arxiv_2108_11872.informal_slow_decay_uniform_lower_counterexample`: for every $K, C, r_0 > 0$, constructs a diagonal Gaussian model with $s_i = i^{-1/2}$ satisfying all hypotheses of Theorem 1 (including $k \ge K \lambda_{\star}^{-1} \max\{1, \lambda_{\min}^{-1}\log(1 + 1/\lambda_{\star})\}$ and $r \ge r_0$) whose relative sub-optimality is strictly below $(C / \mathrm{Dist}_{\delta}(\lambda_{\star}, \Gamma)^2) (d/n)^2 (\sigma^2 / \sigma_{\min})^4$.
- **Repaired theorems**: `Papers.arxiv_2108_11872.informal_slow_decay_lower` and `Papers.arxiv_2108_11872.informal_slow_decay` ([`InformalSummary.lean`](Papers/arxiv_2108_11872/InformalSummary.lean)) prove the upper bound directly as stated and the lower bound with the explicit $\min\{1 - \kappa, \kappa\}^2$ factor.

### 9. Slow-Decay Logarithmic-Grid Lower Bound (Theorem 7)

- **Compiled location**: Appendix A.2 (`Sections_app_tex/Additional_Results_Discussion.tex:45-55`) and Appendix B.9 (`Sections_app_tex/log_grid.tex`, `arXiv:2108.11872v2`).
- **Discrepancy**: For slow power-law decay ($s_i = i^{-\alpha}$, $\alpha \in (0, 1)$) against a logarithmic ridge grid, Theorem 7 writes $\mathcal{S}(\mathcal{C}^{\mathrm{GD}}(\eta, k), \mathcal{C}^{\log\text{-Ridge}}(\lambda_{\min}, k)) \simeq \mathrm{Dist}_{\delta}(\log \lambda_{\star}, \log \Gamma)^{-2} \log^{-2}(n / (d \sigma_{\min}^2)) (\sigma / \sigma_{\min})^4$ with $\simeq$ denoting two-sided constants independent of $d, n, \sigma, k$. As in Theorem 1, the lower bound requires retaining $\min\{1 - \kappa, \kappa\}^2$ for $\kappa = (\eta \lambda_{\star})^{-1} - \lfloor (\eta \lambda_{\star})^{-1} \rfloor$, which cannot be absorbed into a constant independent of $d, n, \sigma, k$.
- **Counterexample** ([`LogGridCounterexample.lean`](Papers/arxiv_2108_11872/LogGridCounterexample.lean)):
  - `Papers.arxiv_2108_11872.log_grid_uniform_lower_counterexample`: for every $C, r_0 > 0$, constructs a diagonal Gaussian model with $s_i = i^{-1/2}$ satisfying all hypotheses of Theorem 7 (including $r \ge r_0$ and the explicit rank threshold $r \ge r_{\alpha, \lambda_{\star}, k, \lambda_{\min}, \kappa}$) whose relative sub-optimality is strictly below $(C / (\mathrm{Dist}_{\delta}(\log \lambda_{\star}, \log \Gamma)^2 \log^2(n / (d \sigma_{\min}^2)))) (\sigma / \sigma_{\min})^4$.
- **Repaired theorems**: `Papers.arxiv_2108_11872.relSuboptimality_slow_decay_log_grid_lower`, `Papers.arxiv_2108_11872.relSuboptimality_slow_decay_log_grid`, and `Papers.arxiv_2108_11872.relSuboptimality_slow_decay_log_grid_of_not_mem` ([`LogGridComparison.lean`](Papers/arxiv_2108_11872/LogGridComparison.lean)) prove the upper bound directly and the lower bound with the explicit $\min\{1 - \kappa, \kappa\}^2$ factor.

# Geometric Insights into Robust Portfolio Construction (`arxiv-2107.06194`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

`0`-`sorry` Lean 4 (`v4.36.0`, `module` system) formalization under standard Lean axioms of:

> Lara Dalmeyer and Tim Gebbie,
> *Geometric insights into robust portfolio construction*, `arXiv:2107.06194v5` (2021; updated 2024),
> *International Journal of Theoretical and Applied Finance* (2024), DOI: `10.1142/S0219024924500249`.

## Formalization Notes

The following discrepancies and domain side conditions were identified when formalizing `LDTG-RPC-007-arxiv.tex` (`arXiv:2107.06194v5`). Each entry cites the exact compiled location, summarizes the mathematical issue, and points to a compiling `Fin 2` witness/counterexample and sharp amended theorem on canonical Euclidean-space and matrix carriers.

### 1. Variance–Return Prefactor and Sign Condition in Optimal Risky Portfolios (Table 1 IV and Appendix H)

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Section 1.2, Table 1, line 218:
     > *"$\mbox{soln:}~\ve \theta_4^* = \left({\frac{\sigma_p}{\alpha_p}}\right) \Sigma^{-1} \ve \alpha = \left({\frac{g_0}{B}}\right) \Sigma^{-1} \ve \alpha = g_0 \ve \theta_{\alpha}$"*
   - `LDTG-RPC-007-arxiv.tex`, Table 2, lines 446–447, and Appendix H, lines 1290–1298:
     > *"$\ve \theta^*_8 = \left({\frac{\ve \theta' \ve \alpha}{\sqrt{\ve \theta' \Sigma \ve \theta}}}\right)^{-1} \Sigma^{-1} \ve \alpha$ ... $g_{0} = \left({\frac{\ve \theta' \ve \alpha}{\sqrt{\ve \theta' \Sigma \ve \theta}}}\right)^{-1} {\vec 1' \Sigma^{-1} \ve \alpha}$ ... $\ve \theta^*_8 = g_0 \frac{\Sigma^{-1} \ve \alpha}{\vec 1 \Sigma^{-1} \ve \alpha} = g_0 \ve \theta_{\alpha}$."*

2. **Mathematical explanation**:
   - In the first-order stationarity equation of Appendix H (`-\alpha / \sigma_p + (\alpha_p / \sigma_p^3) \Sigma \theta = 0` at `\lambda = 0`), solving for `\theta` multiplies `\Sigma^{-1} \alpha` by `\sigma_p^2 / \alpha_p` rather than `\sigma_p / \alpha_p` (`(\alpha_p / \sigma_p)^{-1}`). Using `\sigma_p / \alpha_p` fixes unit variance `\sigma_p = 1` instead of arbitrary gearing `g_0`.
   - Moreover, since `sharpeRatio S α (c • S⁻¹ α)` equals `+√C` for `c > 0` and `-√C` for `c < 0`, the portfolio `θ*_8 = (g_0 / B) S⁻¹ α` maximizes the Sharpe ratio subject to `1' θ = g_0` only under the sign condition `0 < g_0 / B`; when `g_0 / B < 0`, it attains the global minimum `-√C`.

3. **Compiling counterexamples in Lean** (`Papers/arxiv_2107_06194/ConstrainedExtensions.lean`):
   - `Papers.arxiv_2107_06194.erratum_eq_risky5_exponent_counterexample`: on `S = I₂`, `α = (2, 1)ᵀ`, and `g_0 = 1`, `θ*_8 = (2/3, 1/3)ᵀ` satisfies `0 < g_0 / B` yet `θ*_8 ≠ (σ_p / α_p) S⁻¹ α` and `1 ≠ (σ_p / α_p) B`. Since `optPortfolioIV` and `optPortfolioVIII` both equal `g_0 • optimalRiskyPortfolio S α` (`optPortfolioIV_eq_smul_optimalRisky` and `optPortfolioVIII_def`), the same witness refutes Table 1 IV (line 218).
   - `Papers.arxiv_2107_06194.erratum_optPortfolioVIII_neg_B_suboptimal`: on `S = I₂`, `α = (1, -3)ᵀ`, and `g_0 = 1` (so `B = -2 < 0`), `optPortfolioVIII I₂ α 1` has negative Sharpe ratio while the feasible portfolio `θ_alt = (2, -1)ᵀ` achieves positive Sharpe ratio.

4. **Sharp amended theorems in Lean** (`Papers/arxiv_2107_06194/ConstrainedExtensions.lean`):
   - `Papers.arxiv_2107_06194.optPortfolioVIII_variance_return_scaling` proves `θ*_8 = (σ_p^2 / α_p) S⁻¹ α` and `g_0 = (σ_p^2 / α_p) B`.
   - `Papers.arxiv_2107_06194.isMaxOn_optPortfolioVIII` proves global Sharpe maximization and strict uniqueness under `0 < g_0 / B`.

### 2. Sign Reversal in the Two-Fund Weight $\omega$ and Identity-Covariance Formula (Section 3.1 and Section 4.2)

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Section 3.1, lines 486–488:
     > *"$\ve \theta^*_6 = g_0 \ve \theta_{0} + \left[{\frac{B}{D} \left( {g_0 B - \alpha_p A} \right)}\right] (\ve \theta_0 - \ve \theta_{\alpha})$ ... With some weight $\omega = \frac{B}{D}(g_0 B - \alpha_p A)$ this can be written as: $\ve \theta^* = (g_0  - \omega) \ve \theta_0 + \omega \ve \theta_{\alpha}$."*
   - `LDTG-RPC-007-arxiv.tex`, Section 4.2, lines 675–685:
     > *"Here the weight is: $\tilde \omega = (g_0 (\ve \alpha' \vec 1)^2- n \alpha_0 (\ve \alpha' \vec 1))/\tilde D$ ... ${\tilde {\ve \theta}}^*_7= g_0 \unitv + \frac{1}{\sigma^2_{\alpha}} \left({g_0 \bar \alpha^2 - \alpha_0 \bar \alpha}\right) (\hat{\ve \alpha}-\unitv)$."*

2. **Mathematical explanation**:
   - Equation (26) writes `g_0 θ_0 + (B/D)(g_0 B - α_p A)(θ_0 - θ_α) = (g_0 - ω) θ_0 + ω θ_α`, which holds for `ω = (B/D)(α_p A - g_0 B)` (as printed in Table 2 VI at line 444), not `(B/D)(g_0 B - α_p A)`. The prose at line 488 retains the negated sign on `ω`, violating the target return constraint `α' θ* = α_p` whenever `ω ≠ 0`.
   - Section 4.2 (lines 675–685) carries this same inverted sign into the `Σ = I` specialization, yielding `(g_0 ᾱ² - α_0 ᾱ) / σ_α²` in Equation (55) instead of `(α_0 ᾱ - g_0 ᾱ²) / σ_α²` (and swaps subscripts `θ̃*_6` and `θ̃*_7` relative to Table 2).

3. **Compiling counterexamples in Lean** (`Papers/arxiv_2107_06194/ConstrainedAngle.lean` and `Papers/arxiv_2107_06194/RobustShrinkage.lean`):
   - `Papers.arxiv_2107_06194.erratum_L432_omega_sign_counterexample`: on `S = I₂`, `α = (3, 1)ᵀ`, `g_0 = 1`, `α_p = 3`, using `ω_bad = (B/D)(g_0 B - α_p A)` gives return `1 ≠ 3` and differs from `optPortfolioVI I₂ α 1 3`.
   - `Papers.arxiv_2107_06194.erratum_eq_uncertain1_sign_counterexample`: on `S = I₂`, `α = (3, 1)ᵀ`, `g_0 = 1`, `α_0 = 3`, the printed formula in Equation (55) achieves return `1` rather than the target `3` attained by `optPortfolioVI I₂ α 1 3`.

4. **Sharp amended theorems in Lean** (`Papers/arxiv_2107_06194/Defs.lean`, `Papers/arxiv_2107_06194/ConstrainedAngle.lean`, and `Papers/arxiv_2107_06194/RobustShrinkage.lean`):
   - `Papers.arxiv_2107_06194.optPortfolioVI_eq_gmv_optimalRisky` and `Papers.arxiv_2107_06194.optPortfolioVI_eq_gmv_sub_cashNeutral` establish the exact decomposition with `optWeightOmega = (B/D)(α_p A - g_0 B)`.
   - `Papers.arxiv_2107_06194.optPortfolioVI_one_eq_meanReturn` proves the `S = I` formula `g_0 ê + ((α_0 ᾱ - g_0 ᾱ²) / σ_α²)(α̂₁ - ê)`.

### 3. Extraneous $1/\gamma$ Prefactor in Section 3.2, Equation (38)

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Section 3.2, lines 557–559 (Equation (38)):
     > *"$\ve \theta^*_7 = \frac{1}{\gamma} \Sigma^{-1} \vec w ~\mbox{where}~ \vec w = \left[ { \left({g_0 - \frac{1}{\gamma} B}\right) \frac{\vec 1}{A} + \frac{1}{\gamma} \ve \alpha} \right]$"*

2. **Mathematical explanation**:
   Comparing with Equation (35) (line 541), `\theta^*_7 = (g_0 - B / \gamma) \Sigma^{-1} \vec 1 / A + \gamma^{-1} \Sigma^{-1} \ve \alpha = \Sigma^{-1} \vec w`. The factor `1 / \gamma` is already present inside `\vec w`, so the outer prefactor `\frac{1}{\gamma}` in Equation (38) scales the portfolio by an extra `1 / \gamma` and breaks both the solution identity and the gearing constraint `1' θ*_7 = g_0` when `γ ≠ 1`.

3. **Compiling counterexample in Lean** (`Papers/arxiv_2107_06194/ConstrainedAngle.lean`):
   - `Papers.arxiv_2107_06194.optPortfolioVII_ne_smul_inv_gearingVecW_fin2`: for `S = I₂`, `α = (3, 1)ᵀ`, `γ = 2`, `g_0 = 1`, `optPortfolioVII 1 α 2 1 ≠ (2 : ℝ)⁻¹ • (1⁻¹.toEuclideanLin (gearingVecW 1 α 2 1))`.

4. **Sharp amended theorem in Lean** (`Papers/arxiv_2107_06194/Defs.lean`):
   - `Papers.arxiv_2107_06194.optPortfolioVII_eq_inv_gearingVecW` proves `optPortfolioVII S α γ g_0 = S⁻¹.toEuclideanLin (gearingVecW S α γ g_0)`.

### 4. Missing Square Root in the Robust Sharpe Ratio Denominator (Section 4.1, Table 3)

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Section 4.1, Table 3, lines 617–621:
     > *"IV,VIII & $\arg\displaystyle\max_{\ve \theta} \left\{ \frac{\displaystyle\min_{U_{\alpha}} \alpha_p}{\ve \theta' \Sigma \ve \theta} \right\}$"*
     (Rows II and VI in Table 3 also write `\min_{U_\alpha} \alpha_p = \theta' \alpha \ge \alpha_0` without the uncertainty penalty `- k |\alpha| |\theta|`.)

2. **Mathematical explanation**:
   Without the square root in the denominator (`θ' Σ θ = σ_p²` instead of `√(θ' Σ θ) = σ_p`), scaling a vector `θ` with positive worst-case return by `c > 0` scales the ratio by `c⁻¹`, making the unconstrained objective unbounded above as `c → 0⁺` so no maximizer exists. With `portStdDev S θ = √(θ' Σ θ)`, the ratio is positively homogeneous of degree `0` and bounded above by `√C` for `0 ≤ k`.

3. **Compiling counterexample in Lean** (`Papers/arxiv_2107_06194/RobustShrinkage.lean`):
   - `Papers.arxiv_2107_06194.erratum_tab3_IV_variance_unbounded`: on `S = I₂`, `α = (3, 1)ᵀ`, `k = 1/2`, for every `M : ℝ` there exists `c > 0` with `c • α ≠ 0` and `M < robustReturn α (c • α) k / portVariance I₂ (c • α)`.

4. **Sharp amended theorems in Lean** (`Papers/arxiv_2107_06194/RobustShrinkage.lean`):
   - `Papers.arxiv_2107_06194.robustReturn_div_portStdDev_smul_of_pos` proves scale invariance along positive rays and `Papers.arxiv_2107_06194.robustSharpe_le_sqrt_invQuadC` proves `robustReturn α θ k / portStdDev S θ ≤ √(invQuadC S α)` for `S.PosDef`, `0 ≤ k`, `θ ≠ 0`.

### 5. Conflation of $\|\boldsymbol{\alpha}\|_2$ with $\boldsymbol{\alpha}^\top \mathbf{1} = n \bar{\alpha}$ in Identity-Covariance Shrinkage (Section 4.2)

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Section 4.2, lines 654–667:
     > *"Here $\hat {\ve \alpha}' \vec 1 = 1$ and $\ve \alpha' \vec 1 = n \bar \alpha = |\ve \alpha|$ for the average alpha $\bar \alpha$."*
     > *"$|\ve \alpha| = n \bar \alpha$ where $\ve \alpha = |\ve \alpha|\hat{\ve \alpha}$ and using this we can write Equation (50) as: ${\tilde {\ve \theta}}^*_6 = g_0 \unitv + \frac{|\ve \alpha|}{\gamma} \left( {\hat {\ve \alpha} - \unitv} \right)$."*

2. **Mathematical explanation**:
   The vector `\hat{\alpha} = \alpha / (\alpha' 1)` satisfies `\hat{\alpha}' 1 = 1`, so its normalizing scalar is `\alpha' 1 = n \bar{\alpha}`, not the Euclidean norm `\|\alpha\|_2` (and `\|\alpha\|_2 ≠ \alpha' 1` even for strictly positive non-scalar vectors, nor do unit vectors `l2UnitVec α` and `sumNormalizedVec α` agree). Additionally, lines 658–667 label the mean-variance problem (VII) as `\tilde{\theta}^*_6`.

3. **Compiling counterexample in Lean** (`Papers/arxiv_2107_06194/RobustShrinkage.lean`):
   - `Papers.arxiv_2107_06194.erratum_L686_norm_vs_sum_counterexample`: on `S = I₂`, `α = (3, 1)ᵀ`, `γ = 1`, `g_0 = 1`, we have `α₀, α₁ > 0`, `‖α‖ ≠ ⟪α, 1⃗⟫`, and `optPortfolioVII I₂ α 1 1` differs from `g_0 ê + (‖α‖ / γ)(u - ê)` for both `u = l2UnitVec α` and `u = sumNormalizedVec α`.

4. **Sharp amended theorem in Lean** (`Papers/arxiv_2107_06194/RobustShrinkage.lean`):
   - `Papers.arxiv_2107_06194.optPortfolioVII_one_eq_sumNormalizedVec` proves `optPortfolioVII I α γ g_0 = g_0 ê + (⟪α, 1⃗⟫ / γ)(sumNormalizedVec α - ê) = g_0 ê + (n ᾱ / γ)(sumNormalizedVec α - ê)`.

### 6. Tangency Condition for Problem V and Optimal-Risky-to-GMV Variance Ratio (Table 2 V and Appendix E)

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Table 2, lines 440–441, and Appendix E, lines 1136–1192 (specifically lines 1140 and 1186–1192):
     > *"$\arg \max_{\ve\theta} \left\{ {\ve \theta' \ve \alpha} \right\} ~\mathrm{s.t.}~\sigma_p^2 = \ve \theta' \Sigma \ve \theta \le \sigma_0 \mbox{ and } \vec 1' \ve \theta = g_0$" ... "$\ve \theta^*_5 = g_0 \frac{1}{B} \Sigma^{-1} \ve \alpha = g_0 \ve \theta_{\alpha}$. ... The ratio $B/A$ is just the ratio of the variance of optimal risky portfolio to the variance of global minimum variance portfolio."*

2. **Mathematical explanation**:
   - Maximizing `\alpha' \theta` over `\theta' \Sigma \theta \le \sigma_0^2` and `1' \theta = g_0` agrees with `g_0 \theta_\alpha` (`optPortfolioV`) only when `(σ_0, g_0)` satisfies the tangency coupling `g_0 = σ_0 B / √C` (at which the gearing constraint is tangent to the unconstrained Problem I solution). When `(σ_0, g_0)` is feasible (`g_0^2 / A ≤ σ_0^2`) but uncoupled, `g_0 θ_α` can even have variance exceeding `σ_0^2` or achieve strictly suboptimal expected return compared to `optPortfolioVI S α g_0 α_max`.
   - Furthermore, `\mathrm{Var}(\theta_\alpha) / \mathrm{Var}(\theta_0) = (C / B^2) / (1 / A) = A C / B^2`, whereas `B / A = \alpha' \theta_0` is the expected return of the global minimum-variance portfolio rather than the variance ratio `A C / B^2`.

3. **Compiling counterexample in Lean** (`Papers/arxiv_2107_06194/ConstrainedExtensions.lean`):
   - `Papers.arxiv_2107_06194.erratum_optPortfolioV_uncoupled_suboptimal`: for `S = I₂`, `α = (3, 1)ᵀ`, `σ_0 = 1`, `g_0 = 1`, both `optPortfolioV I₂ α 1` and `θ_alt = (1, 0)ᵀ` satisfy `σ_p^2 ≤ 1` and `1' θ = 1`, yet `portReturn α (optPortfolioV I₂ α 1) < portReturn α θ_alt`, and `Var(θ_α) / Var(θ_0) = 5/4 ≠ 2 = B / A`.

4. **Sharp amended theorems in Lean** (`Papers/arxiv_2107_06194/ConstrainedExtensions.lean`):
   - `Papers.arxiv_2107_06194.isMaxOn_optPortfolioV_tangency` proves tangency optimality when `g_0 = σ_0 B / √C`.
   - `Papers.arxiv_2107_06194.isMaxOn_optPortfolioVI_maxReturn` solves the general feasible `(σ_0, g_0)` problem (`g_0^2 / A ≤ σ_0^2`) uniquely via `optPortfolioVI S α g_0 α_max`.
   - `Papers.arxiv_2107_06194.portVariance_optimalRisky_div_gmv` proves `Var(θ_α) / Var(θ_0) = A C / B^2` and `B / A = portReturn α θ_0`.

### 7. Repeated Multiplier Formula for $\lambda_2$ in Appendix F

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Appendix F, line 1238:
     > *"$\lambda_2 = \frac{\alpha_p A - g_0 B}{D}$"*

2. **Mathematical explanation**:
   Line 1238 repeats the right-hand side of the preceding equation (`\lambda_1 = (\alpha_p A - g_0 B) / D`) for `\lambda_2`. Solving the linear system `g_0 = \lambda_1 B + \lambda_2 A` and `\alpha_p = \lambda_1 C + \lambda_2 B` gives `\lambda_2 = (g_0 C - \alpha_p B) / D` (which is the formula actually used in the subsequent equation in Appendix F).

3. **Compiling counterexample in Lean** (`Papers/arxiv_2107_06194/ConstrainedAngle.lean`):
   - `Papers.arxiv_2107_06194.erratum_eq_24_multiplier_counterexample`: on `S = I₂`, `α = (3, 1)ᵀ`, `g_0 = 1`, `α_p = 3`, setting `l_2 = l_1 = (\alpha_p A - g_0 B) / D` fails `l_1 B + l_2 A = g_0` (`3 ≠ 1`) and differs from `(g_0 C - α_p B) / D`.

4. **Sharp amended theorem in Lean** (`Papers/arxiv_2107_06194/ConstrainedAngle.lean`):
   - `Papers.arxiv_2107_06194.lagrangeMultipliers_optPortfolioVI_unique` proves the unique multiplier solution `l_1 = (\alpha_p A - g_0 B) / D` and `l_2 = (g_0 C - α_p B) / D` whenever `D ≠ 0`.

### 8. Multiplier Identity and Second-Order Inequality Direction in Diversity-Constrained Optimization (Appendix I)

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Appendix I, lines 1317 and 1321:
     > *"By multiplying the first-order equation by $\ve \theta$ and using the constraints we find that: $\lambda_2 = \alpha_p - \frac{1}{\gamma} \sigma^2_p - \frac{\lambda_1}{n_0}$."*
     > *"$L_{\ve \theta \ve \theta} = {\gamma} \Sigma \vec 1 - \lambda_1 \vec 1 \ge \vec 0 \implies \lambda_1 \ge \frac{\gamma}{n} \vec 1' \Sigma \vec 1$."*

2. **Mathematical explanation**:
   - Contracting the first-order system (`-\alpha + \gamma \Sigma \theta - \lambda_1 \theta - \lambda_2 \vec 1 = 0`, or with sign convention `(\lambda_1 I + \gamma \Sigma)\theta = \alpha + \lambda_2 \vec 1` matching the final solution at line 1326) with `\theta` yields `g_0 \lambda_2 = \gamma \sigma_p^2 + \lambda_1 / n_0 - \alpha_p` (under the line 1326 sign convention) rather than `\lambda_2 = \alpha_p - \gamma^{-1} \sigma_p^2 - \lambda_1 / n_0` (missing `g_0`, inverted `\gamma`, and negated signs).
   - At line 1321, contracting entrywise nonnegativity `\gamma \Sigma \vec 1 - \lambda_1 \vec 1 \ge \vec 0` with `\vec 1'` gives `\gamma \vec 1' \Sigma \vec 1 - n \lambda_1 \ge 0`, i.e., `\lambda_1 \le \frac{\gamma}{n} \vec 1' \Sigma \vec 1` (the inequality direction is reversed relative to the printed `\ge`).

3. **Compiling counterexamples in Lean** (`Papers/arxiv_2107_06194/ConstrainedExtensions.lean`):
   - `Papers.arxiv_2107_06194.erratum_appG_L1097_counterexample`: on `S = I₂`, `α = (2, 0)ᵀ`, `γ = 2`, `l_1 = 1`, `l_2 = 1/2`, `diversityOptPortfolio` satisfies `portGearing = 1` and `‖θ*‖² = 13/18`, yet `1/2 ≠ α_p - 2⁻¹ σ_p² - l_1 ‖θ*‖²`.
   - `Papers.arxiv_2107_06194.erratum_appG_eq_C3_2_counterexample`: on `S = I₂`, `γ = 1`, `l_1 = 2 ≥ (γ/2) ⟪1⃗, S 1⃗⟫ = 1` violates entrywise nonnegativity of `γ S 1⃗ - l_1 1⃗`, whereas `l_1 = 0 < 1` satisfies it.

4. **Sharp amended theorems in Lean** (`Papers/arxiv_2107_06194/ConstrainedExtensions.lean`):
   - `Papers.arxiv_2107_06194.diversityOptPortfolio_multiplier_identity` proves `g_0 l_2 = γ σ_p^2 + l_1 / n_0 - α_p`.
   - `Papers.arxiv_2107_06194.diversity_entrywise_nonneg_imp_le` proves `∀ i, 0 ≤ (γ • S 1⃗ - l_1 • 1⃗) i → l_1 ≤ (γ / n) ⟪1⃗, S 1⃗⟫`.

### 9. Whitened-Angle Hypothesis in the Constrained $\alpha$-Angle Bound (Section 2.2, Equations (17)–(18))

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Section 2.2, lines 351–354 (Equations (17)–(18)):
     > *"If, for some angle $\psi$, where $\psi \in[0,\frac{\pi}{2}]$ and $\psi<\varphi$: $\cos^2(\varphi) \ge \frac{4 \kappa_{\psi}}{(\kappa_{\psi} + 1)^2}$."*

2. **Mathematical explanation**:
   - Equation (17) applies Theorem 2 (the Bauer–Householder inequality, Equation (13)) to the whitened vectors `x = S⁻¹/² α` and `y = S⁻¹/² z`, which requires the whitened-angle hypothesis `cos ψ ≤ ⟪S⁻¹/² α, S⁻¹/² z⟫ / (‖S⁻¹/² α‖ ‖S⁻¹/² z‖)` (`0 ≤ ψ < π / 2`).
   - The printed unwhitened condition `ψ < φ` (comparing `ψ` directly to the `α`-weight angle `φ` between `α` and `S⁻¹ z`) is false as a hypothesis for the bound: for `S = diag(4, 1)`, `α = (1, 0)ᵀ`, `z = (0, 1)ᵀ`, we have `φ = π / 2 > 0` while `cos φ = 0`, violating any positive lower bound.

3. **Sharp amended theorems in Lean** (`Papers/arxiv_2107_06194/ConstrainedAngle.lean` and `PaperLib/Analysis/Matrix/BauerHouseholder.lean`):
   - `Papers.arxiv_2107_06194.alphaCos_sq_inv_ge_tiltedCondNumber`, `Papers.arxiv_2107_06194.alphaCos_inv_ge_sqrt_tiltedCondNumber`, `Papers.arxiv_2107_06194.alphaCos_optPortfolioVI_ge`, and `Papers.arxiv_2107_06194.alphaCos_optPortfolioVII_ge` formalize the exact whitened-angle guard `cos ψ ≤ ⟪(CFC.sqrt S⁻¹) α, (CFC.sqrt S⁻¹) z⟫ / (‖(CFC.sqrt S⁻¹) α‖ * ‖(CFC.sqrt S⁻¹) z‖)`.

### 10. Nonnegativity Guard $0 \le \alpha_0$ for Problem II (Table 1 II)

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Section 1.2, Table 1, row II, lines 210–211:
     > *"$\arg \displaystyle\min_{\ve \theta} \left\{ { \frac{1}{2} \ve \theta' \Sigma \ve \theta} \right\} \quad \alpha_p = \ve \theta' \ve \alpha \ge \alpha_0 \quad \mbox{soln:}~\ve \theta_2^* = \left({\frac{\alpha_0}{C}}\right) \Sigma^{-1} \ve \alpha$"*

2. **Mathematical explanation**:
   - When `α₀ < 0`, the zero portfolio `θ = 0` is feasible (`0 ≥ α₀`) and achieves strictly smaller variance (`0 < α₀² / C`) than `optPortfolioII S α α₀`, so the inequality constraint `α' θ ≥ α₀` does not bind at `optPortfolioII`.

3. **Sharp amended theorems in Lean** (`Papers/arxiv_2107_06194/UnconstrainedAngle.lean`):
   - `Papers.arxiv_2107_06194.isMinOn_optPortfolioII_ge`, `Papers.arxiv_2107_06194.eq_optPortfolioII_of_portReturn_ge_of_le`, and `Papers.arxiv_2107_06194.portReturn_optPortfolioII_eq_cml` include the sharp guard `0 ≤ α₀`, while `Papers.arxiv_2107_06194.isMinOn_optPortfolioII_eq` handles arbitrary `α_p : ℝ` under the equality constraint `portReturn α θ = α_p`.

### 11. Return-Floor Guard $g_0 B / A \le \alpha_0$ for Problem VI (Table 2 VI)

1. **Source location**:
   - `LDTG-RPC-007-arxiv.tex`, Section 3.1, Table 2, row VI, lines 443–444:
     > *"$\arg\displaystyle\min_{\ve\theta} \Bigg\{ {\frac{1}{2}\ve \theta'\Sigma\ve \theta} \Bigg\} \quad \alpha_p = \ve \alpha' \ve \theta \ge \alpha_0,~\vec 1' \ve \theta = g_0 \quad \mbox{soln:}~\ve \theta_6^* = (g_0 - \omega) \ve \theta_0 + \omega \ve\theta_{\alpha}$"*

2. **Mathematical explanation**:
   - On the gearing hyperplane `1' θ = g₀`, the unconstrained-return minimum variance is attained at the geared GMV portfolio `g₀ • θ₀`, which has expected return `g₀ B / A`. When `α₀ < g₀ B / A`, the return floor `α' θ ≥ α₀` is inactive and `g₀ • θ₀` achieves strictly smaller variance than `optPortfolioVI S α g₀ α₀`.

3. **Sharp amended theorems in Lean** (`Papers/arxiv_2107_06194/ConstrainedAngle.lean`):
   - `Papers.arxiv_2107_06194.isMinOn_optPortfolioVI_le` and `Papers.arxiv_2107_06194.optPortfolioVI_le_strict_min` include the sharp guard `g₀ * (invQuadB S α / invQuadA S) ≤ α₀`, while `Papers.arxiv_2107_06194.isMinOn_optPortfolioVI_eq` handles arbitrary `α_p : ℝ` under the equality constraint `portReturn α θ = α_p`.

## Source & Attribution

- **Title**: *Geometric insights into robust portfolio construction*
- **Author(s)**: Lara Dalmeyer, Tim Gebbie
- **Copyright**: Copyright © 2021 Lara Dalmeyer, Tim Gebbie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.06194 (`arXiv:2107.06194v5`); DOI: https://doi.org/10.1142/S0219024924500249; International Journal of Theoretical and Applied Finance, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled-TeX scope**: Formalizes every compiled mathematical definition, proposition, theorem, table entry (Tables 1–3), geometric construction (Figures 1–4), and appendix derivation (Appendices A–I) in `LDTG-RPC-007-arxiv.tex` (`arXiv:2107.06194v5`), plus the Black–Litterman strategic/tactical equilibrium split (`optPortfolioVII_strategic_tactical_split`, `equilibriumPortfolio_implied_views`, `portGearing_tactical_leg`) from `arXiv:2107.06194v1` Section 3.5 as an extra preserved result. Empirical/Monte Carlo simulation sections (Section 5.2–5.3, Figures 3 and 5, Tables 4–5) are excluded, while the Pareto frontier and tangency geometry of Figure 3 is formally proved (`cml_tangent_optPortfolioVI`).
- **Notation conventions**:
  - In Theorem 2, lines 324, 339, and Appendix B print `$0 \ge \psi \ge \frac{\pi}{2}$`; the formalization uses the intended acute-angle interval `0 ≤ ψ < π / 2` (and in `PaperLib.Analysis.Matrix.BauerHouseholder`, also establishes the smooth trigonometric bound on closed `0 ≤ ψ ≤ π / 2`).
  - For Section 4.2, Equation (45) (which folds in `arXiv:2107.06194v1` Appendix H), the first denominator uses `portStdDev S θ = √(θ' S θ)` matching `appendixHShrunkPortfolio`.
  - For Section 4.1 (line 589), unconstrained portfolios I–III are positive scalar multiples `c • θ_α` (`robustReturn_smul_optimalRiskyPortfolio`, matching in robust Sharpe ratio `robustReturn_div_portStdDev_smul_of_pos`), while gearing-constrained portfolios VI and VII differ in robust return from `θ_α` even at `g₀ = 1` (`erratum_L606_constrained_robustReturn_ne_fin2`).
- **Canonical upstream carrier reuse**: Built on `Mathlib` (`EuclideanSpace ℝ ι`, `Matrix ι ι ℝ`, `Matrix.PosDef`, `Matrix.PosSemidef`, `Matrix.toEuclideanLin`, `InnerProductGeometry.angle`, `CFC.sqrt`, `IsMinOn`, `IsMaxOn`, `HasDerivAt`, `Filter.Tendsto`), `TauCeti` (`TauCeti.Analysis.Matrix.Sqrt`, `TauCeti.Analysis.InnerProductSpace.CourantFischer`), and `PaperLib` (`PaperLib.Analysis.Matrix.HermitianInverse`, `PaperLib.Analysis.Matrix.Perturbation`, and `PaperLib.Analysis.Matrix.BauerHouseholder`).

## Module Architecture

| Module | Scope |
|:--- |:--- |
| `PaperLib/Analysis/Matrix/BauerHouseholder.lean` | Paper-independent finite-dimensional Hermitian/positive-definite spectral condition number, tilted condition number, minimax degeneracy, Kantorovich and Bauer–Householder inequalities, `CFC.sqrt T⁻¹` whitening angle lower bounds, extremal eigenvector attainment, and `2 × 2` diagonal witness. |
| `Papers/arxiv_2107_06194.lean` | Public re-export umbrella for the paper formalization. |
| `Papers/arxiv_2107_06194/Defs.lean` | Canonical portfolio primitives, cross-sectional statistics, Markowitz–Merton invariants `A, B, C, D`, canonical portfolios (`gmvPortfolio`, `optimalRiskyPortfolio`, `equilibriumPortfolio`), optimal controls I–VIII, two-fund and relative-alpha operators, diversity regularization, and uncertainty-ball / shrinkage constructions. |
| `Papers/arxiv_2107_06194/UnconstrainedAngle.lean` | Global optimality, strict uniqueness, moments, Lagrange stationarity, and Capital Market Line identities for unconstrained problems I–IV, Kantorovich `α`-weight angle derivation, identity-covariance alignment, and Appendix C unconstrained minimax attainment. |
| `Papers/arxiv_2107_06194/ConstrainedAngle.lean` | Bauer–Householder constrained `α`-weight angle bounds and attainment, geared GMV, constrained minimum-variance (VI) and mean-variance (VII) optimality, frontier parabola and Capital Market plane tangency (Figure 3), two-fund separation, two-angle decomposition, v1 Section 3.5 equilibrium views, and formalization notes counterexamples. |
| `Papers/arxiv_2107_06194/ConstrainedExtensions.lean` | Gearing-constrained maximum return (V) and Sharpe ratio (VIII), diversity-constrained optimization (Appendix I) with Bauer–Householder angle bound, formalization notes counterexamples (Appendices E, H, I), and joint two-asset intended-domain non-vacuity witness. |
| `Papers/arxiv_2107_06194/RobustShrinkage.lean` | Spherical return uncertainty ball worst-case return, ray vs. two-fund scaling, Table 3 robust Sharpe upper bound, shrinkage eigenvalue and condition-number monotonicity, Section 4.2 `angleShrunkCov` zero-uncertainty and full-shrinkage limits, identity-covariance specializations, and Section 4 formalization notes counterexamples. |

## Source-to-Lean Correspondence

| Source item (`LDTG-RPC-007-arxiv.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1.2 (Equations (1)–(4), Table 1 I–IV): unconstrained portfolio optimizations, moments, Capital Market Line, and `α`-weight angle (see `## Formalization Notes` #1, #10) | `Defs.lean`, `UnconstrainedAngle.lean` | `portReturn`, `portVariance`, `portStdDev`, `sharpeRatio`, `alphaAngle`, `alphaCos`, `optPortfolioI`–`optPortfolioIV`, `portReturn_sq_le_invQuadC_mul_portVariance`, `isMaxOn_optPortfolioI`, `eq_optPortfolioI_of_portVariance_le_of_le`, `isMinOn_optPortfolioII_eq`, `isMinOn_optPortfolioII_ge`, `eq_optPortfolioII_of_portReturn_ge_of_le`, `isMaxOn_optPortfolioIII`, `eq_optPortfolioIII_of_le`, `isMaxOn_optPortfolioIV`, `sharpeRatio_eq_sqrt_invQuadC_iff`, `portReturn_optPortfolioI_eq_cml`–`IV`, `alphaCos_smul_inv_ge_goltsJones` |
| Section 1.3 & Appendix A (Theorem 1, Equations (5)–(12), Figure 1): Kantorovich inequality, `CFC.sqrt S⁻¹` whitening, and identity alignment | `BauerHouseholder.lean`, `UnconstrainedAngle.lean` | `Matrix.PosDef.kantorovich_inequality`, `Matrix.PosDef.kantorovich_dotProduct_inequality`, `Matrix.PosDef.minimaxDegeneracy_le_cos_angle_toEuclideanLin_inv`, `kantorovich_quadratic_ratio_ge`, `kantorovich_dotProduct_ratio_ge`, `alphaCos_smul_inv_eq_quad_ratio`, `alphaCos_smul_inv_eq_sqrt_whitened_ratio`, `alphaCos_sq_smul_inv_ge_eigenvalues`, `alphaCos_sq_smul_inv_ge_condNumber`, `alphaCos_smul_inv_ge_minimaxDegeneracy`, `alphaAngle_smul_inv_le_arccos_minimaxDegeneracy`, `alphaCos_smul_one_inv`, `alphaAngle_smul_one_inv` |
| Section 2 & Appendix B (Theorem 2, Equations (13)–(18), Figure 2): Bauer–Householder inequality and constrained `α`-weight angle lower bounds (see `## Formalization Notes` #9) | `BauerHouseholder.lean`, `ConstrainedAngle.lean` | `Matrix.IsHermitian.tiltedCondNumber`, `Matrix.PosDef.bauer_householder_inequality`, `Matrix.PosDef.bauer_householder_cos_inequality`, `Matrix.PosDef.cos_angle_toEuclideanLin_inv_ge_of_cos_le`, `bauer_householder_quadratic_ratio_ge`, `tiltedCondNumber_ge_and_bound_le`, `alphaCos_inv_eq_whitened_ratio`, `alphaCos_sq_inv_ge_tiltedCondNumber`, `alphaCos_inv_ge_sqrt_tiltedCondNumber`, `alphaAngle_inv_lt_pi_div_two`, `alphaCos_optPortfolioVI_ge`, `alphaCos_optPortfolioVII_ge` |
| Section 3.1 (Equations (19)–(33), Table 2 VI) & Appendix F: gearing-constrained minimum-variance portfolio, KKT uniqueness, frontier parabola, and GMV vertex (see `## Formalization Notes` #2, #7, #11) | `Defs.lean`, `ConstrainedAngle.lean` | `portGearing`, `portLeverage`, `abs_portGearing_le_portLeverage`, `invQuadA`–`invQuadD`, `gmvPortfolio`, `optimalRiskyPortfolio`, `gearingVecZ`, `optWeightOmega`, `optPortfolioVI`, `isMinOn_half_portVariance_gmvPortfolio`, `lagrangeMultipliers_optPortfolioVI_unique`, `kkt_stationarity_optPortfolioVI`, `isMinOn_optPortfolioVI_eq`, `optPortfolioVI_eq_strict_min`, `isMinOn_optPortfolioVI_le`, `optPortfolioVI_le_strict_min`, `optPortfolioVI_eq_gmv_sub_cashNeutral`, `portVariance_optPortfolioVI_eq_lagrange`, `portVariance_optPortfolioVI_eq`, `portVariance_optPortfolioVI_eq_completed_sq`, `hasDerivAt_portVariance_optPortfolioVI`, `deriv_portVariance_optPortfolioVI_eq_zero_iff`, `optPortfolioVI_at_gmv_return` |
| Section 3.2 (Equations (34)–(38), Table 2 VII) & Appendix G: gearing-constrained mean-variance portfolio, relative-alpha operator, and `γ → ∞` limit (see `## Formalization Notes` #3) | `Defs.lean`, `ConstrainedAngle.lean` | `relAlphaMatrix`, `optWeightMu`, `gearingVecW`, `optPortfolioVII`, `kkt_stationarity_optPortfolioVII`, `isMaxOn_optPortfolioVII`, `optPortfolioVII_strict_max`, `optPortfolioVII_eq_optPortfolioVI_portReturn`, `optPortfolioVII_eq_gmv_add_relAlpha`, `portGearing_inv_relAlpha_gmvPortfolio`, `tendsto_optPortfolioVII_atTop`, `optPortfolioVII_eq_inv_gearingVecW` |
| Section 3.3 (Equations (39)–(40)), Section 5.1 & Figure 3, plus `arXiv:2107.06194v1` Section 3.5 (extra v1 result): two-angle decomposition, level-set derivative, Pareto surface / CML tangency, and Black–Litterman equilibrium split | `Defs.lean`, `ConstrainedAngle.lean`, `UnconstrainedAngle.lean` | `portReturn_eq_norm_mul_alphaCos`, `portReturn_gmv_optimalRisky_comb`, `alphaCos_gmv_optimalRisky_comb`, `levelSet_deriv_two_angle`, `cml_tangent_optPortfolioVI`, `portReturn_optPortfolioI_eq_cml`–`IV`, `portVariance_gmvPortfolio`, `portReturn_gmvPortfolio`, `portVariance_optimalRiskyPortfolio`, `portReturn_optimalRiskyPortfolio`, `equilibriumPortfolio`, `equilibriumPortfolio_implied_views`, `optPortfolioVII_strategic_tactical_split`, `portGearing_tactical_leg` |
| Section 4.1 (Equations (41)–(44), Table 3): spherical uncertainty ball worst-case return, ray/two-fund scaling, and robust Sharpe bound (see `## Formalization Notes` #4) | `Defs.lean`, `RobustShrinkage.lean` | `uncertaintyRadius`, `uncertaintyBall`, `robustReturn`, `isLeast_image_portReturn_uncertaintyBall`, `csInf_image_portReturn_uncertaintyBall`, `robustReturn_smul_optimalRiskyPortfolio`, `robustReturn_le_twoFund_sum`, `robustReturn_div_portStdDev_smul_of_pos`, `robustSharpe_le_sqrt_invQuadC`, `portGearing_and_return_optPortfolioVI_shrunkCov`, `portGearing_optPortfolioVII_shrunkCov`, `erratum_L606_constrained_robustReturn_ne_fin2` |
| Section 4.2 (Equations (45)–(55), Figure 4; folds in v1 Appendix H): covariance shrinkage, eigenvalue/condition-number monotonicity, `k → 0`, `S → I`, and `k → cos φ` limits, and `S = I` portfolios (see `## Formalization Notes` #2, #5) | `Defs.lean`, `RobustShrinkage.lean` | `shrunkCov`, `angleShrunkCov`, `appendixHShrunkPortfolio`, `robustShrunkMatrix_eq_smul_angleShrunkCov`, `appendixHShrunkPortfolio_eq_inv_robustMatrix`, `angleShrunkCov_portfolios_at_zero`, `appendixHShrunkPortfolio_one_smul`, `angleShrunkCov_portfolios_at_alphaCos`, `tendsto_appendixHShrunkPortfolio_zero`, `tendsto_appendixHShrunkPortfolio_alphaCos`, `tendsto_l2UnitVec_appendixHShrunkPortfolio_alphaCos`, `tendsto_appendixHShrunkPortfolio_one`, `tendsto_appendixHShrunkPortfolio_one_smul`, `tendsto_l2UnitVec_appendixHShrunkPortfolio_one`, `tendsto_optimalRiskyPortfolio_one`, `tendsto_optimalRiskyPortfolio_angleShrunkCov_one`, `tendsto_optimalRiskyPortfolio_angleShrunkCov_zero`, `tendsto_gmvPortfolio_angleShrunkCov_alphaCos`, `tendsto_optimalRiskyPortfolio_angleShrunkCov_alphaCos`, `maxEigenvalue_shrunkCov`, `minEigenvalue_shrunkCov`, `spectralCondNumber_shrunkCov_strictAnti`, `minimaxDegeneracy_shrunkCov_mono`, `optPortfolioVII_one_eq_sumNormalizedVec`, `optPortfolioVI_one_eq_meanReturn`, `optPortfolioVI_one_of_inner_equalWeight_eq_zero` |
| Appendix C: extremal eigenvector attainment for unconstrained and constrained bounds | `BauerHouseholder.lean`, `UnconstrainedAngle.lean`, `ConstrainedAngle.lean` | `Matrix.PosDef.exists_kantorovich_angle_attainment`, `Matrix.PosDef.exists_bauer_householder_angle_attainment`, `Matrix.bauerHouseholder_diagonal_four_one_witness`, `unconstrained_minimax_angle_attainment_signed`, `exists_unconstrained_minimax_angle_attainment`, `constrained_alphaCos_attainment` |
| Appendix D: Markowitz two-fund separation theorem | `Defs.lean`, `ConstrainedAngle.lean` | `twoFundA`, `twoFundB`, `optPortfolioVI_eq_twoFund`, `optPortfolioVI_one_eq_twoFund_affine`, `twoFund_frontier_spanning` |
| Appendix E & Table 2 V: tangency vs. general feasible `(σ₀, g₀)` maximum-return optimization and variance ratio (see `## Formalization Notes` #6) | `Defs.lean`, `ConstrainedExtensions.lean` | `optPortfolioV`, `maxReturn_hessian_allOnes_nonneg_imp`, `isMaxOn_optPortfolioV_tangency`, `alphaCos_optPortfolioV_ge_minimaxDegeneracy`, `portVariance_optimalRisky_div_gmv`, `isMaxOn_optPortfolioVI_maxReturn` |
| Appendix H & Table 2 VIII: gearing-constrained Sharpe ratio maximization (see `## Formalization Notes` #1) | `Defs.lean`, `ConstrainedExtensions.lean` | `optPortfolioVIII`, `sharpe_kkt_multiplier_mul_gearing_eq_zero`, `kkt_stationarity_optPortfolioVIII`, `optPortfolioVIII_variance_return_scaling`, `isMaxOn_optPortfolioVIII`, `alphaCos_optPortfolioVIII_ge_minimaxDegeneracy` |
| Appendix I: quadratic diversity constraint, regularized Bauer–Householder bound, and joint non-vacuity benchmark (see `## Formalization Notes` #8) | `Defs.lean`, `ConstrainedExtensions.lean` | `diversityRegCov`, `diversityOptPortfolio`, `kkt_stationarity_diversityOptPortfolio`, `diversityOptPortfolio_multiplier_identity`, `isMaxOn_diversityOptPortfolio_le`, `isMaxOn_diversityOptPortfolio_eq`, `alphaCos_sq_diversityOptPortfolio_ge`, `diversity_entrywise_nonneg_imp_le`, `intended_domain_joint_nonvacuity` |
